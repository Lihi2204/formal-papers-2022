module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
George A. Anastassiou, "Algebraic function based Banach space valued ordinary and fractional
neural network approximations", arXiv:2202.07425 (v1), https://arxiv.org/abs/2202.07425.
Original paper copyright (c) 2022 the author, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2202_07425.CaputoRegularity
public import Papers.arxiv_2202_07425.Operators

/-!
# Real-Power Tail Moments for Algebraic Neural Network Operators

Formalizes the unified real-exponent tail-moment inequality `sum_tail_rpow_le` for all real
exponents $p > 0$ on the integer lattice weights $\Phi_m(nx - k)$ of George A. Anastassiou,
*"Algebraic function based Banach space valued ordinary and fractional neural network
approximations"* (`arXiv:2202.07425v1`).

## Main declarations

- `Papers.arxiv_2202_07425.sum_tail_rpow_le`: unified real-exponent tail-moment bound for all
  real $p > 0$, used in high-order smooth (`SmoothApprox`) and iterated fractional
  (`IteratedFractional`) approximation theorems.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set Topology
open scoped BigOperators

namespace Papers.arxiv_2202_07425

/-! ### Elementary Real-Power Inequalities and Unified Tail-Moment Bound -/

section TailMoments

private lemma rpow_add_rpow_le_add_rpow {L R p : ℝ} (hL : 0 ≤ L) (hR : 0 ≤ R) (hp : 1 ≤ p) :
    L ^ p + R ^ p ≤ (L + R) ^ p := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  rcases eq_or_lt_of_le hL with rfl | hL_pos
  · rw [Real.zero_rpow hp_pos.ne', zero_add, zero_add]
  rcases eq_or_lt_of_le hR with rfl | hR_pos
  · rw [Real.zero_rpow hp_pos.ne', add_zero, add_zero]
  have hsum_pos : 0 < L + R := add_pos hL_pos hR_pos
  have hL1 : L / (L + R) ≤ 1 := (div_le_one hsum_pos).mpr (by linarith)
  have hR1 : R / (L + R) ≤ 1 := (div_le_one hsum_pos).mpr (by linarith)
  have hLp : (L / (L + R)) ^ p ≤ L / (L + R) := by
    simpa using Real.rpow_le_rpow_of_exponent_ge (div_pos hL_pos hsum_pos) hL1 hp
  have hRp : (R / (L + R)) ^ p ≤ R / (L + R) := by
    simpa using Real.rpow_le_rpow_of_exponent_ge (div_pos hR_pos hsum_pos) hR1 hp
  have hdiv : (L ^ p + R ^ p) / (L + R) ^ p ≤ 1 := by
    rw [add_div, ← Real.div_rpow hL hsum_pos.le, ← Real.div_rpow hR hsum_pos.le]
    linarith [add_div L R (L + R), div_self hsum_pos.ne']
  exact (div_le_one (Real.rpow_pos_of_pos hsum_pos p)).mp hdiv

private lemma rpow_le_one_add_mul_sub {u p : ℝ} (hu : 0 ≤ u) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    u ^ p ≤ 1 + p * (u - 1) := by
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · rw [Real.zero_rpow hp0.ne']
    linarith
  · have hup_pos : 0 < u ^ p := Real.rpow_pos_of_pos hu_pos p
    have h1 : Real.log (u / u ^ p) ≤ u / u ^ p - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hu_pos hup_pos)
    have h2 : Real.log (1 / u ^ p) ≤ 1 / u ^ p - 1 :=
      Real.log_le_sub_one_of_pos (one_div_pos.mpr hup_pos)
    rw [Real.log_div hu_pos.ne' hup_pos.ne', Real.log_rpow hu_pos] at h1
    rw [one_div, Real.log_inv, Real.log_rpow hu_pos, ← one_div] at h2
    have hcomb : 0 ≤ p * (u / u ^ p - 1) + (1 - p) * (1 / u ^ p - 1) := by
      have hmul1 : p * (Real.log u - p * Real.log u) ≤ p * (u / u ^ p - 1) :=
        mul_le_mul_of_nonneg_left h1 hp0.le
      have hmul2 : (1 - p) * -(p * Real.log u) ≤ (1 - p) * (1 / u ^ p - 1) :=
        mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hp1)
      linarith
    have hid : p * (u / u ^ p - 1) + (1 - p) * (1 / u ^ p - 1) =
        (1 + p * (u - 1)) / u ^ p - 1 := by
      field_simp [hup_pos.ne']
      ring
    rw [hid] at hcomb
    exact (one_le_div hup_pos).mp (by linarith)

private lemma concave_rpow_two {x y w p : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    (1 - w) * x ^ p + w * y ^ p ≤ ((1 - w) * x + w * y) ^ p := by
  set m : ℝ := (1 - w) * x + w * y
  have hm_nn : 0 ≤ m := add_nonneg (mul_nonneg (sub_nonneg.mpr hw1) hx) (mul_nonneg hw0 hy)
  rcases eq_or_lt_of_le hm_nn with hm0 | hm_pos
  · have h1 : (1 - w) * x = 0 := by nlinarith
    have h2 : w * y = 0 := by nlinarith
    rcases mul_eq_zero.mp h1 with h1w | h1x <;> rcases mul_eq_zero.mp h2 with h2w | h2y
    · linarith
    · simp [h1w, h2y, ← hm0, Real.zero_rpow hp0.ne']
    · simp [h1x, h2w, ← hm0, Real.zero_rpow hp0.ne']
    · simp [h1x, h2y, ← hm0, Real.zero_rpow hp0.ne']
  · have hmp_pos : 0 < m ^ p := Real.rpow_pos_of_pos hm_pos p
    have h1 := rpow_le_one_add_mul_sub (div_nonneg hx hm_pos.le) hp0 hp1
    have h2 := rpow_le_one_add_mul_sub (div_nonneg hy hm_pos.le) hp0 hp1
    rw [Real.div_rpow hx hm_pos.le] at h1
    rw [Real.div_rpow hy hm_pos.le] at h2
    have hcomb : (1 - w) * (x ^ p / m ^ p) + w * (y ^ p / m ^ p) ≤ 1 := by
      have hm1 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hw1)
      have hm2 := mul_le_mul_of_nonneg_left h2 hw0
      have hlin : (1 - w) * (1 + p * (x / m - 1)) + w * (1 + p * (y / m - 1)) = 1 := by
        have hm_ne : m ≠ 0 := hm_pos.ne'
        field_simp [hm_ne]
        dsimp [m]
        ring
      linarith
    have hdiv : ((1 - w) * x ^ p + w * y ^ p) / m ^ p ≤ 1 := by
      rw [add_div, mul_div_assoc, mul_div_assoc]
      exact hcomb
    exact (div_le_one hmp_pos).mp hdiv

private lemma three_mul_le_four_rpow {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    3 * p ≤ (4 : ℝ) ^ p := by
  rcases le_total p (1 / 3) with hp_lo | hp_mid
  · calc 3 * p ≤ 1 := by linarith
      _ = (4 : ℝ) ^ (0 : ℝ) := (Real.rpow_zero 4).symm
      _ ≤ (4 : ℝ) ^ p := Real.rpow_le_rpow_of_exponent_le (by norm_num) hp0
  · have hlog2_ge_half : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have h1 : Real.log (2 / 3 : ℝ) ≤ (2 / 3 : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos (by norm_num)
      have h2 : Real.log (3 / 4 : ℝ) ≤ (3 / 4 : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos (by norm_num)
      have hmul : (2 : ℝ) = (3 / 2 : ℝ) * (4 / 3 : ℝ) := by norm_num
      rw [hmul, Real.log_mul (by norm_num) (by norm_num),
        show (3 / 2 : ℝ) = (2 / 3 : ℝ)⁻¹ by norm_num, Real.log_inv,
        show (4 / 3 : ℝ) = (3 / 4 : ℝ)⁻¹ by norm_num, Real.log_inv]
      linarith
    rcases le_total (1 / 2) p with hp_hi | hp_mid2
    · have hexp : 1 + (2 * p - 1) * Real.log 2 ≤ Real.exp ((2 * p - 1) * Real.log 2) :=
        (add_comm 1 _).trans_le (Real.add_one_le_exp _)
      have hrw : (4 : ℝ) ^ p = 2 * Real.exp ((2 * p - 1) * Real.log 2) := by
        rw [mul_comm (2 * p - 1) (Real.log 2), Real.exp_mul,
          Real.exp_log (by norm_num : (0 : ℝ) < 2),
          show (2 : ℝ) * (2 : ℝ) ^ (2 * p - 1) = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (2 * p - 1) by
            rw [Real.rpow_one],
          ← Real.rpow_add (by norm_num), show (1 : ℝ) + (2 * p - 1) = 2 * p by ring,
          show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num,
          ← Real.rpow_mul (by norm_num), mul_comm 2 p]
      have hmul : (2 * p - 1) * (1 / 2 : ℝ) ≤ (2 * p - 1) * Real.log 2 :=
        mul_le_mul_of_nonneg_left hlog2_ge_half (by linarith)
      linarith
    · have hlog2_ge : (3 / 5 : ℝ) ≤ Real.log 2 := by
        have h1 : Real.log (3 / 4 : ℝ) ≤ (3 / 4 : ℝ) - 1 :=
          Real.log_le_sub_one_of_pos (by norm_num)
        have h2 : Real.log (4 / 5 : ℝ) ≤ (4 / 5 : ℝ) - 1 :=
          Real.log_le_sub_one_of_pos (by norm_num)
        have h3 : Real.log (5 / 6 : ℝ) ≤ (5 / 6 : ℝ) - 1 :=
          Real.log_le_sub_one_of_pos (by norm_num)
        have hmul : (2 : ℝ) = (4 / 3 : ℝ) * ((5 / 4 : ℝ) * (6 / 5 : ℝ)) := by norm_num
        rw [hmul, Real.log_mul (by norm_num) (by norm_num),
          Real.log_mul (by norm_num) (by norm_num),
          show (4 / 3 : ℝ) = (3 / 4 : ℝ)⁻¹ by norm_num, Real.log_inv,
          show (5 / 4 : ℝ) = (4 / 5 : ℝ)⁻¹ by norm_num, Real.log_inv,
          show (6 / 5 : ℝ) = (5 / 6 : ℝ)⁻¹ by norm_num, Real.log_inv]
        linarith
      have hlog4 : (6 / 5 : ℝ) ≤ Real.log 4 := by
        rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
        linarith
      have hexp : 1 + p * Real.log 4 ≤ (4 : ℝ) ^ p := by
        rw [Real.rpow_def_of_pos (by norm_num), mul_comm]
        exact (add_comm 1 _).trans_le (Real.add_one_le_exp _)
      have hmul : p * (6 / 5 : ℝ) ≤ p * Real.log 4 := mul_le_mul_of_nonneg_left hlog4 hp0
      linarith

private lemma mul_sub_one_le_rpow {s p : ℝ} (hs1 : 1 ≤ s) (hs4 : s ≤ 4)
    (hp0 : 0 < p) (hp1 : p ≤ 1) :
    p * (s - 1) ≤ s ^ p := by
  set w : ℝ := (s - 1) / 3
  have hw0 : 0 ≤ w := by dsimp [w]; linarith
  have hw1 : w ≤ 1 := by dsimp [w]; linarith
  have hconc := concave_rpow_two (x := (1 : ℝ)) (y := (4 : ℝ))
    zero_le_one (by norm_num) hw0 hw1 hp0 hp1
  have hm : (1 - w) * (1 : ℝ) + w * (4 : ℝ) = s := by dsimp [w]; ring
  rw [hm, Real.one_rpow] at hconc
  have h3p := three_mul_le_four_rpow hp0.le hp1
  have h1 : p * (s - 1) = w * (3 * p) := by dsimp [w]; ring
  have h2 : w * (3 * p) ≤ (1 - w) * 1 + w * (4 : ℝ) ^ p := by
    have hmul : w * (3 * p) ≤ w * (4 : ℝ) ^ p := mul_le_mul_of_nonneg_left h3p hw0
    linarith
  exact (h1.trans_le h2).trans hconc

private lemma rpow_four_mul_le_quarter {m : ℕ} (hm : 1 ≤ m) {r : ℝ} (hr : 2 < r) :
    1 / (4 * (m : ℝ) * (2 * r - 2) ^ (2 * m)) ≤
      (1 / 4 : ℝ) * (1 / (4 * (m : ℝ) * (r - 2) ^ (2 * m))) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hr2 : 0 < r - 2 := sub_pos.mpr hr
  have h1 : 2 * (r - 2) ≤ 2 * r - 2 := by linarith
  have hpow1 : (2 * (r - 2)) ^ (2 * m) ≤ (2 * r - 2) ^ (2 * m) :=
    pow_le_pow_left₀ (by positivity) h1 (2 * m)
  have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ (2 * m) := by
    calc (4 : ℝ) = 4 ^ 1 := (pow_one 4).symm
      _ ≤ 4 ^ m := pow_le_pow_right₀ (by norm_num) hm
      _ = (2 : ℝ) ^ (2 * m) := by rw [pow_mul]; norm_num
  have hden : 4 * (4 * (m : ℝ) * (r - 2) ^ (2 * m)) ≤
      4 * (m : ℝ) * (2 * r - 2) ^ (2 * m) := by
    calc 4 * (4 * (m : ℝ) * (r - 2) ^ (2 * m))
        ≤ (2 : ℝ) ^ (2 * m) * (4 * (m : ℝ) * (r - 2) ^ (2 * m)) := by gcongr
      _ = 4 * (m : ℝ) * (2 * (r - 2)) ^ (2 * m) := by rw [mul_pow]; ring
      _ ≤ 4 * (m : ℝ) * (2 * r - 2) ^ (2 * m) := by gcongr
  rw [one_div_mul_one_div]
  exact one_div_le_one_div_of_le (by positivity) hden

private lemma sum_three_shell {n : ℕ} (S : Finset ℤ) {d : ℝ} (hd : 0 ≤ d) (x : ℝ) (g : ℤ → ℝ) :
    ∑ k ∈ S, g k =
      (∑ k ∈ S.filter (fun k : ℤ ↦ |(k : ℝ) / (n : ℝ) - x| ≤ d), g k) +
      (∑ k ∈ S.filter (fun k : ℤ ↦ d < (k : ℝ) / (n : ℝ) - x), g k) +
      (∑ k ∈ S.filter (fun k : ℤ ↦ d < x - (k : ℝ) / (n : ℝ)), g k) := by
  simp_rw [Finset.sum_filter]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rcases le_or_gt |(k : ℝ) / (n : ℝ) - x| d with hle | hgt
  · have hpair := abs_le.mp hle
    have hR_not : ¬ (d < (k : ℝ) / (n : ℝ) - x) := by linarith
    have hL_not : ¬ (d < x - (k : ℝ) / (n : ℝ)) := by linarith
    simp [hle, hR_not, hL_not]
  · have hle_not : ¬ (|(k : ℝ) / (n : ℝ) - x| ≤ d) := not_le.mpr hgt
    rcases lt_abs.mp hgt with hpos | hneg
    · have hL_not : ¬ (d < x - (k : ℝ) / (n : ℝ)) := by linarith
      simp [hle_not, hpos, hL_not]
    · have hR_gt : d < x - (k : ℝ) / (n : ℝ) := by linarith
      have hR_not : ¬ (d < (k : ℝ) / (n : ℝ) - x) := by linarith
      simp [hle_not, hR_not, hR_gt]

private lemma sum_four_shell {n : ℕ} (S : Finset ℤ) {d : ℝ} (hd : 0 ≤ d) (x : ℝ) (g : ℤ → ℝ) :
    ∑ k ∈ S, g k =
      (∑ k ∈ S.filter (fun k : ℤ ↦ |(k : ℝ) / (n : ℝ) - x| ≤ d), g k) +
      (∑ k ∈ S.filter (fun k : ℤ ↦
        d < |(k : ℝ) / (n : ℝ) - x| ∧ |(k : ℝ) / (n : ℝ) - x| ≤ 2 * d), g k) +
      (∑ k ∈ S.filter (fun k : ℤ ↦ 2 * d < (k : ℝ) / (n : ℝ) - x), g k) +
      (∑ k ∈ S.filter (fun k : ℤ ↦ 2 * d < x - (k : ℝ) / (n : ℝ)), g k) := by
  simp_rw [Finset.sum_filter]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rcases le_or_gt |(k : ℝ) / (n : ℝ) - x| d with h1 | h1
  · have hpair := abs_le.mp h1
    have h2 : ¬ (2 * d < (k : ℝ) / (n : ℝ) - x) := by linarith
    have h3 : ¬ (2 * d < x - (k : ℝ) / (n : ℝ)) := by linarith
    simp [h1, not_lt.mpr h1, h2, h3]
  · rcases le_or_gt |(k : ℝ) / (n : ℝ) - x| (2 * d) with h2 | h2
    · have hpair := abs_le.mp h2
      have h2R : ¬ (2 * d < (k : ℝ) / (n : ℝ) - x) := by linarith
      have h2L : ¬ (2 * d < x - (k : ℝ) / (n : ℝ)) := by linarith
      simp [not_le.mpr h1, h1, h2, h2R, h2L]
    · have h2not : ¬ (|(k : ℝ) / (n : ℝ) - x| ≤ 2 * d) := not_le.mpr h2
      rcases lt_abs.mp h2 with hpos | hneg
      · have h2L : ¬ (2 * d < x - (k : ℝ) / (n : ℝ)) := by linarith
        simp [not_le.mpr h1, h1, h2not, hpos, h2L]
      · have h2L : 2 * d < x - (k : ℝ) / (n : ℝ) := by linarith
        have h2R : ¬ (2 * d < (k : ℝ) / (n : ℝ) - x) := by linarith
        simp [not_le.mpr h1, h1, h2not, h2R, h2L]

/-- Unified power/monomial tail-moment bound: for $m \ge 1$, $n \ge 1$, $d > 0$ with $nd > 2$,
real exponent $p > 0$, and $x \in [a, b]$,
$\sum_{k = \lceil na \rceil}^{\lfloor nb \rfloor} \Phi_m(nx - k) \left|\frac{k}{n} - x\right|^p \le
d^p + \frac{(b - a)^p}{4 m (nd - 2)^{2m}}$. -/
theorem sum_tail_rpow_le {m n : ℕ} (hm : 1 ≤ m) (hn_pos : 0 < n)
    {a b d p x : ℝ} (hd : 0 < d) (hnd : 2 < (n : ℝ) * d) (hp : 0 < p) (hx : x ∈ Icc a b) :
    ∑ k ∈ Finset.Icc (Int.ceil ((n : ℝ) * a)) (Int.floor ((n : ℝ) * b)),
      algebraicActivation m ((n : ℝ) * x - k) * |(k : ℝ) / (n : ℝ) - x| ^ p ≤
      d ^ p + (b - a) ^ p / (4 * (m : ℝ) * ((n : ℝ) * d - 2) ^ (2 * m)) := by
  have hn_rpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  let S : Finset ℤ := Finset.Icc (Int.ceil ((n : ℝ) * a)) (Int.floor ((n : ℝ) * b))
  let Q1 : ℝ := 1 / (4 * (m : ℝ) * ((n : ℝ) * d - 2) ^ (2 * m))
  have hQ1_nn : 0 ≤ Q1 := by dsimp [Q1]; positivity
  let L : ℝ := x - a
  let R : ℝ := b - x
  have hL_nn : 0 ≤ L := sub_nonneg.mpr hx.1
  have hR_nn : 0 ≤ R := sub_nonneg.mpr hx.2
  have hLR : L + R = b - a := by dsimp [L, R]; ring
  have hba_nn : 0 ≤ b - a := by linarith
  have hk_bounds : ∀ k ∈ S, a ≤ (k : ℝ) / (n : ℝ) ∧ (k : ℝ) / (n : ℝ) ≤ b := fun k hk ↦
    (div_mem_Icc_iff_mem_Icc hn_pos k).mpr hk
  have hk_abs_le : ∀ k ∈ S, |(k : ℝ) / (n : ℝ) - x| ≤ b - a := fun k hk ↦ by
    obtain ⟨hak, hkb⟩ := hk_bounds k hk
    rw [abs_le]
    constructor <;> linarith
  have hW_sub_le : ∀ A : Finset ℤ, A ⊆ S →
      ∑ k ∈ A, algebraicActivation m ((n : ℝ) * x - k) ≤ 1 := by
    intro A hA
    calc ∑ k ∈ A, algebraicActivation m ((n : ℝ) * x - k)
        ≤ ∑ k ∈ S, algebraicActivation m ((n : ℝ) * x - k) :=
            Finset.sum_le_sum_of_subset_of_nonneg hA
              fun _ _ _ ↦ algebraicActivation_nonneg hm _
      _ ≤ ∑' k : ℤ, algebraicActivation m ((n : ℝ) * x - k) :=
            (summable_algebraicActivation_sub hm ((n : ℝ) * x)).sum_le_tsum S
              fun _ _ ↦ algebraicActivation_nonneg hm _
      _ = 1 := tsum_algebraicActivation_sub hm ((n : ℝ) * x)
  have hright_tail : ∀ {u : ℝ}, 2 < (n : ℝ) * u →
      ∑ k ∈ S.filter (fun k : ℤ ↦ u < (k : ℝ) / (n : ℝ) - x),
        algebraicActivation m ((n : ℝ) * x - k) ≤
        1 / (4 * (m : ℝ) * ((n : ℝ) * u - 2) ^ (2 * m)) := by
    intro u hu
    let fR : ℤ → ℝ := fun k ↦
      if (n : ℝ) * u ≤ (k : ℝ) - (n : ℝ) * x then algebraicActivation m ((n : ℝ) * x - k) else 0
    have hfR_sum : Summable fR :=
      (summable_algebraicActivation_sub hm ((n : ℝ) * x)).of_nonneg_of_le
        (fun k ↦ by dsimp [fR]; split_ifs <;> simp [algebraicActivation_nonneg hm])
        (fun k ↦ by dsimp [fR]; split_ifs <;> simp [algebraicActivation_nonneg hm])
    have hle1 : ∑ k ∈ S.filter (fun k : ℤ ↦ u < (k : ℝ) / (n : ℝ) - x),
        algebraicActivation m ((n : ℝ) * x - k) ≤ ∑ k ∈ S, fR k := by
      rw [Finset.sum_filter]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      dsimp [fR]
      split_ifs with h1 h2 h2
      · exact le_rfl
      · exfalso; apply h2
        have hmul := mul_lt_mul_of_pos_left h1 hn_rpos
        rw [mul_sub, mul_div_cancel₀ _ hn_rpos.ne'] at hmul
        exact hmul.le
      · exact algebraicActivation_nonneg hm _
      · exact le_rfl
    exact hle1.trans ((hfR_sum.sum_le_tsum S fun k _ ↦ by
      dsimp [fR]; split_ifs <;> simp [algebraicActivation_nonneg hm]).trans
      (tsum_algebraicActivation_tail_one_sided_right hm hu ((n : ℝ) * x)).le)
  have hleft_tail : ∀ {u : ℝ}, 2 < (n : ℝ) * u →
      ∑ k ∈ S.filter (fun k : ℤ ↦ u < x - (k : ℝ) / (n : ℝ)),
        algebraicActivation m ((n : ℝ) * x - k) ≤
        1 / (4 * (m : ℝ) * ((n : ℝ) * u - 2) ^ (2 * m)) := by
    intro u hu
    let fL : ℤ → ℝ := fun k ↦
      if (n : ℝ) * u ≤ (n : ℝ) * x - (k : ℝ) then algebraicActivation m ((n : ℝ) * x - k) else 0
    have hfL_sum : Summable fL :=
      (summable_algebraicActivation_sub hm ((n : ℝ) * x)).of_nonneg_of_le
        (fun k ↦ by dsimp [fL]; split_ifs <;> simp [algebraicActivation_nonneg hm])
        (fun k ↦ by dsimp [fL]; split_ifs <;> simp [algebraicActivation_nonneg hm])
    have hle1 : ∑ k ∈ S.filter (fun k : ℤ ↦ u < x - (k : ℝ) / (n : ℝ)),
        algebraicActivation m ((n : ℝ) * x - k) ≤ ∑ k ∈ S, fL k := by
      rw [Finset.sum_filter]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      dsimp [fL]
      split_ifs with h1 h2 h2
      · exact le_rfl
      · exfalso; apply h2
        have hmul := mul_lt_mul_of_pos_left h1 hn_rpos
        rw [mul_sub, mul_div_cancel₀ _ hn_rpos.ne'] at hmul
        exact hmul.le
      · exact algebraicActivation_nonneg hm _
      · exact le_rfl
    exact hle1.trans ((hfL_sum.sum_le_tsum S fun k _ ↦ by
      dsimp [fL]; split_ifs <;> simp [algebraicActivation_nonneg hm]).trans
      (tsum_algebraicActivation_tail_one_sided_left hm hu ((n : ℝ) * x)).le)
  rw [div_eq_mul_one_div ((b - a) ^ p) _]
  change ∑ k ∈ S, algebraicActivation m ((n : ℝ) * x - k) * |(k : ℝ) / (n : ℝ) - x| ^ p ≤
    d ^ p + (b - a) ^ p * Q1
  let S0 : Finset ℤ := S.filter fun k : ℤ ↦ |(k : ℝ) / (n : ℝ) - x| ≤ d
  let SR : Finset ℤ := S.filter fun k : ℤ ↦ d < (k : ℝ) / (n : ℝ) - x
  let SL : Finset ℤ := S.filter fun k : ℤ ↦ d < x - (k : ℝ) / (n : ℝ)
  have hsplit3 : ∑ k ∈ S, algebraicActivation m ((n : ℝ) * x - k) * |(k : ℝ) / (n : ℝ) - x| ^ p =
      (∑ k ∈ S0, algebraicActivation m ((n : ℝ) * x - k) * |(k : ℝ) / (n : ℝ) - x| ^ p) +
      (∑ k ∈ SR, algebraicActivation m ((n : ℝ) * x - k) * |(k : ℝ) / (n : ℝ) - x| ^ p) +
      (∑ k ∈ SL, algebraicActivation m ((n : ℝ) * x - k) * |(k : ℝ) / (n : ℝ) - x| ^ p) :=
    sum_three_shell (n := n) S hd.le x _
  have hB0 : ∑ k ∈ S0, algebraicActivation m ((n : ℝ) * x - k) * |(k : ℝ) / (n : ℝ) - x| ^ p ≤
      d ^ p * ∑ k ∈ S0, algebraicActivation m ((n : ℝ) * x - k) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    rw [Finset.mem_filter] at hk
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (abs_nonneg _) hk.2 hp.le) (algebraicActivation_nonneg hm _)
  rcases le_total 1 p with hp1 | hp1
  · have hW0 : ∑ k ∈ S0, algebraicActivation m ((n : ℝ) * x - k) ≤ 1 :=
      hW_sub_le S0 (Finset.filter_subset _ S)
    have hBR : ∑ k ∈ SR, algebraicActivation m ((n : ℝ) * x - k) * |(k : ℝ) / (n : ℝ) - x| ^ p ≤
        R ^ p * Q1 := by
      calc ∑ k ∈ SR, algebraicActivation m ((n : ℝ) * x - k) * |(k : ℝ) / (n : ℝ) - x| ^ p
          ≤ ∑ k ∈ SR, algebraicActivation m ((n : ℝ) * x - k) * R ^ p := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            rw [Finset.mem_filter] at hk
            have hmem := hk_bounds k hk.1
            have hleR : |(k : ℝ) / (n : ℝ) - x| ≤ R := by
              rw [abs_of_pos (hd.trans hk.2)]
              exact sub_le_sub_right hmem.2 x
            exact mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (abs_nonneg _) hleR hp.le) (algebraicActivation_nonneg hm _)
        _ = R ^ p * ∑ k ∈ SR, algebraicActivation m ((n : ℝ) * x - k) := by
            rw [← Finset.sum_mul, mul_comm]
        _ ≤ R ^ p * Q1 := mul_le_mul_of_nonneg_left (hright_tail hnd) (Real.rpow_nonneg hR_nn p)
    have hBL : ∑ k ∈ SL, algebraicActivation m ((n : ℝ) * x - k) * |(k : ℝ) / (n : ℝ) - x| ^ p ≤
        L ^ p * Q1 := by
      calc ∑ k ∈ SL, algebraicActivation m ((n : ℝ) * x - k) * |(k : ℝ) / (n : ℝ) - x| ^ p
          ≤ ∑ k ∈ SL, algebraicActivation m ((n : ℝ) * x - k) * L ^ p := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            rw [Finset.mem_filter] at hk
            have hmem := hk_bounds k hk.1
            have hleL : |(k : ℝ) / (n : ℝ) - x| ≤ L := by
              rw [abs_of_neg (by linarith), neg_sub]
              exact sub_le_sub_left hmem.1 x
            exact mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (abs_nonneg _) hleL hp.le) (algebraicActivation_nonneg hm _)
        _ = L ^ p * ∑ k ∈ SL, algebraicActivation m ((n : ℝ) * x - k) := by
            rw [← Finset.sum_mul, mul_comm]
        _ ≤ L ^ p * Q1 := mul_le_mul_of_nonneg_left (hleft_tail hnd) (Real.rpow_nonneg hL_nn p)
    have hpow_sum : L ^ p + R ^ p ≤ (b - a) ^ p :=
      hLR ▸ rpow_add_rpow_le_add_rpow hL_nn hR_nn hp1
    calc ∑ k ∈ S, algebraicActivation m ((n : ℝ) * x - k) * |(k : ℝ) / (n : ℝ) - x| ^ p
        ≤ d ^ p * 1 + R ^ p * Q1 + L ^ p * Q1 := by
          have hd_nn : 0 ≤ d ^ p := Real.rpow_nonneg hd.le p
          linarith [mul_le_mul_of_nonneg_left hW0 hd_nn]
      _ = d ^ p + (L ^ p + R ^ p) * Q1 := by ring
      _ ≤ d ^ p + (b - a) ^ p * Q1 := by gcongr
  · rcases le_total (b - a) d with hba_d | hba_d
    · calc ∑ k ∈ S, algebraicActivation m ((n : ℝ) * x - k) * |(k : ℝ) / (n : ℝ) - x| ^ p
          ≤ ∑ k ∈ S, algebraicActivation m ((n : ℝ) * x - k) * d ^ p := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            exact mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (abs_nonneg _) ((hk_abs_le k hk).trans hba_d) hp.le)
              (algebraicActivation_nonneg hm _)
        _ = d ^ p * ∑ k ∈ S, algebraicActivation m ((n : ℝ) * x - k) := by
            rw [← Finset.sum_mul, mul_comm]
        _ ≤ d ^ p * 1 := mul_le_mul_of_nonneg_left (hW_sub_le S Subset.rfl)
            (Real.rpow_nonneg hd.le p)
        _ ≤ d ^ p + (b - a) ^ p * Q1 := by
            have h0 : 0 ≤ (b - a) ^ p * Q1 := mul_nonneg (Real.rpow_nonneg hba_nn p) hQ1_nn
            linarith
    · rcases le_total (b - a) (4 * d) with hba_4d | hba_4d
      · have htan : ∀ t : ℝ, d ≤ t → t ^ p ≤ d ^ p + p * d ^ (p - 1) * (t - d) := by
          intro t ht
          have h1 := rpow_le_one_add_mul_sub (div_nonneg (hd.le.trans ht) hd.le) hp hp1
          rw [Real.div_rpow (hd.le.trans ht) hd.le] at h1
          have hdp_pos : 0 < d ^ p := Real.rpow_pos_of_pos hd p
          have hmul := (div_le_iff₀ hdp_pos).mp h1
          refine hmul.trans_eq ?_
          rw [Real.rpow_sub hd, Real.rpow_one]
          field_simp [hd.ne']
        have hBR : ∑ k ∈ SR, algebraicActivation m ((n : ℝ) * x - k) * |(k : ℝ) / (n : ℝ) - x| ^ p ≤
            (d ^ p + p * d ^ (p - 1) * max (R - d) 0) *
              ∑ k ∈ SR, algebraicActivation m ((n : ℝ) * x - k) := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun k hk ↦ ?_
          rw [Finset.mem_filter] at hk
          rw [mul_comm]
          refine mul_le_mul_of_nonneg_right ?_ (algebraicActivation_nonneg hm _)
          have hmem := hk_bounds k hk.1
          have habs_eq : |(k : ℝ) / (n : ℝ) - x| = (k : ℝ) / (n : ℝ) - x :=
            abs_of_pos (hd.trans hk.2)
          rw [habs_eq]
          refine (htan _ hk.2.le).trans ?_
          have hsub_le : (k : ℝ) / (n : ℝ) - x - d ≤ max (R - d) 0 :=
            (sub_le_sub_right (sub_le_sub_right hmem.2 x) d).trans (le_max_left _ _)
          have hcoef_nn : 0 ≤ p * d ^ (p - 1) :=
            mul_nonneg hp.le (Real.rpow_nonneg hd.le _)
          gcongr
        have hBL : ∑ k ∈ SL, algebraicActivation m ((n : ℝ) * x - k) * |(k : ℝ) / (n : ℝ) - x| ^ p ≤
            (d ^ p + p * d ^ (p - 1) * max (L - d) 0) *
              ∑ k ∈ SL, algebraicActivation m ((n : ℝ) * x - k) := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun k hk ↦ ?_
          rw [Finset.mem_filter] at hk
          rw [mul_comm]
          refine mul_le_mul_of_nonneg_right ?_ (algebraicActivation_nonneg hm _)
          have hmem := hk_bounds k hk.1
          have habs_eq : |(k : ℝ) / (n : ℝ) - x| = x - (k : ℝ) / (n : ℝ) := by
            rw [abs_of_neg (by linarith), neg_sub]
          rw [habs_eq]
          refine (htan _ hk.2.le).trans ?_
          have hsub_le : x - (k : ℝ) / (n : ℝ) - d ≤ max (L - d) 0 :=
            (sub_le_sub_right (sub_le_sub_left hmem.1 x) d).trans (le_max_left _ _)
          have hcoef_nn : 0 ≤ p * d ^ (p - 1) :=
            mul_nonneg hp.le (Real.rpow_nonneg hd.le _)
          gcongr
        have hmax_sum : max (R - d) 0 + max (L - d) 0 ≤ b - a - d := by
          rw [← hLR]
          rcases le_total R d with hRd | hRd <;> rcases le_total L d with hLd | hLd
          · rw [max_eq_right (sub_nonpos.mpr hRd), max_eq_right (sub_nonpos.mpr hLd)]
            linarith
          · rw [max_eq_right (sub_nonpos.mpr hRd), max_eq_left (sub_nonneg.mpr hLd)]
            linarith
          · rw [max_eq_left (sub_nonneg.mpr hRd), max_eq_right (sub_nonpos.mpr hLd)]
            linarith
          · rw [max_eq_left (sub_nonneg.mpr hRd), max_eq_left (sub_nonneg.mpr hLd)]
            linarith
        have hW_all : (∑ k ∈ S0, algebraicActivation m ((n : ℝ) * x - k)) +
            (∑ k ∈ SR, algebraicActivation m ((n : ℝ) * x - k)) +
            (∑ k ∈ SL, algebraicActivation m ((n : ℝ) * x - k)) ≤ 1 := by
          rw [← sum_three_shell (n := n) S hd.le x _]
          exact hW_sub_le S Subset.rfl
        have hlin_bd : p * d ^ (p - 1) * (b - a - d) ≤ (b - a) ^ p := by
          have hs1 : 1 ≤ (b - a) / d := (one_le_div hd).mpr hba_d
          have hs4 : (b - a) / d ≤ 4 := (div_le_iff₀ hd).mpr (by linarith)
          have hsp := mul_sub_one_le_rpow hs1 hs4 hp hp1
          rw [Real.div_rpow hba_nn hd.le] at hsp
          have hmul := (le_div_iff₀ (Real.rpow_pos_of_pos hd p)).mp hsp
          refine (le_of_eq ?_).trans hmul
          rw [Real.rpow_sub hd, Real.rpow_one]
          field_simp [hd.ne']
        have hcoef_nn : 0 ≤ p * d ^ (p - 1) := mul_nonneg hp.le (Real.rpow_nonneg hd.le _)
        have hSR_nn : 0 ≤ ∑ k ∈ SR, algebraicActivation m ((n : ℝ) * x - k) :=
          Finset.sum_nonneg fun _ _ ↦ algebraicActivation_nonneg hm _
        have hSL_nn : 0 ≤ ∑ k ∈ SL, algebraicActivation m ((n : ℝ) * x - k) :=
          Finset.sum_nonneg fun _ _ ↦ algebraicActivation_nonneg hm _
        calc ∑ k ∈ S, algebraicActivation m ((n : ℝ) * x - k) * |(k : ℝ) / (n : ℝ) - x| ^ p
            ≤ d ^ p * ((∑ k ∈ S0, algebraicActivation m ((n : ℝ) * x - k)) +
                (∑ k ∈ SR, algebraicActivation m ((n : ℝ) * x - k)) +
                (∑ k ∈ SL, algebraicActivation m ((n : ℝ) * x - k))) +
              p * d ^ (p - 1) * (max (R - d) 0 *
                (∑ k ∈ SR, algebraicActivation m ((n : ℝ) * x - k)) +
                max (L - d) 0 * (∑ k ∈ SL, algebraicActivation m ((n : ℝ) * x - k))) := by
              linarith
          _ ≤ d ^ p * 1 + p * d ^ (p - 1) * (max (R - d) 0 * Q1 + max (L - d) 0 * Q1) := by
              have h1 : d ^ p * ((∑ k ∈ S0, algebraicActivation m ((n : ℝ) * x - k)) +
                  (∑ k ∈ SR, algebraicActivation m ((n : ℝ) * x - k)) +
                  (∑ k ∈ SL, algebraicActivation m ((n : ℝ) * x - k))) ≤ d ^ p * 1 :=
                mul_le_mul_of_nonneg_left hW_all (Real.rpow_nonneg hd.le p)
              have h2 : max (R - d) 0 * (∑ k ∈ SR, algebraicActivation m ((n : ℝ) * x - k)) ≤
                  max (R - d) 0 * Q1 :=
                mul_le_mul_of_nonneg_left (hright_tail hnd) (le_max_right _ _)
              have h3 : max (L - d) 0 * (∑ k ∈ SL, algebraicActivation m ((n : ℝ) * x - k)) ≤
                  max (L - d) 0 * Q1 :=
                mul_le_mul_of_nonneg_left (hleft_tail hnd) (le_max_right _ _)
              linarith [mul_le_mul_of_nonneg_left (add_le_add h2 h3) hcoef_nn]
          _ = d ^ p + (p * d ^ (p - 1) * (max (R - d) 0 + max (L - d) 0)) * Q1 := by ring
          _ ≤ d ^ p + (b - a) ^ p * Q1 := by
              have h4 : p * d ^ (p - 1) * (max (R - d) 0 + max (L - d) 0) ≤
                  p * d ^ (p - 1) * (b - a - d) :=
                mul_le_mul_of_nonneg_left hmax_sum hcoef_nn
              gcongr
              exact h4.trans hlin_bd
      · let S1 : Finset ℤ := S.filter fun k : ℤ ↦
          d < |(k : ℝ) / (n : ℝ) - x| ∧ |(k : ℝ) / (n : ℝ) - x| ≤ 2 * d
        let S2R : Finset ℤ := S.filter fun k : ℤ ↦ 2 * d < (k : ℝ) / (n : ℝ) - x
        let S2L : Finset ℤ := S.filter fun k : ℤ ↦ 2 * d < x - (k : ℝ) / (n : ℝ)
        let W0 : ℝ := ∑ k ∈ S0, algebraicActivation m ((n : ℝ) * x - k)
        let T1 : ℝ := ∑ k ∈ S1, algebraicActivation m ((n : ℝ) * x - k)
        let T2R : ℝ := ∑ k ∈ S2R, algebraicActivation m ((n : ℝ) * x - k)
        let T2L : ℝ := ∑ k ∈ S2L, algebraicActivation m ((n : ℝ) * x - k)
        have hT1_nn : 0 ≤ T1 := Finset.sum_nonneg fun _ _ ↦ algebraicActivation_nonneg hm _
        have hT2R_nn : 0 ≤ T2R := Finset.sum_nonneg fun _ _ ↦ algebraicActivation_nonneg hm _
        have hT2L_nn : 0 ≤ T2L := Finset.sum_nonneg fun _ _ ↦ algebraicActivation_nonneg hm _
        have hW4 : W0 + T1 + T2R + T2L ≤ 1 := by
          have hsum_eq : W0 + T1 + T2R + T2L =
              ∑ k ∈ S, algebraicActivation m ((n : ℝ) * x - k) :=
            (sum_four_shell (n := n) S hd.le x _).symm
          exact hsum_eq.trans_le (hW_sub_le S Subset.rfl)
        have hW0_le : W0 ≤ 1 - T1 := by linarith
        have hT1_le : T1 ≤ 2 * Q1 := by
          have hsub : T1 ≤ ∑ k ∈ S.filter (fun k : ℤ ↦ d < |(k : ℝ) / (n : ℝ) - x|),
              algebraicActivation m ((n : ℝ) * x - k) :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (fun k hk ↦ by rw [Finset.mem_filter] at hk ⊢; exact ⟨hk.1, hk.2.1⟩)
              fun _ _ _ ↦ algebraicActivation_nonneg hm _
          have htwo : ∑ k ∈ S.filter (fun k : ℤ ↦ d < |(k : ℝ) / (n : ℝ) - x|),
              algebraicActivation m ((n : ℝ) * x - k) ≤ 2 * Q1 := by
            let fgt : ℤ → ℝ := fun k ↦
              if (n : ℝ) * d < |(n : ℝ) * x - (k : ℝ)| then algebraicActivation m ((n : ℝ) * x - k)
              else 0
            have hfgt_sum : Summable fgt :=
              (summable_algebraicActivation_sub hm ((n : ℝ) * x)).of_nonneg_of_le
                (fun k ↦ by dsimp [fgt]; split_ifs <;> simp [algebraicActivation_nonneg hm])
                (fun k ↦ by dsimp [fgt]; split_ifs <;> simp [algebraicActivation_nonneg hm])
            have hle1 : ∑ k ∈ S.filter (fun k : ℤ ↦ d < |(k : ℝ) / (n : ℝ) - x|),
                algebraicActivation m ((n : ℝ) * x - k) ≤ ∑ k ∈ S, fgt k := by
              rw [Finset.sum_filter]
              refine Finset.sum_le_sum fun k _ ↦ ?_
              dsimp [fgt]
              split_ifs with h1 h2 h2
              · exact le_rfl
              · exfalso; apply h2
                have habs : |(n : ℝ) * x - (k : ℝ)| = (n : ℝ) * |(k : ℝ) / (n : ℝ) - x| := by
                  rw [show (n : ℝ) * x - (k : ℝ) = -((n : ℝ) * ((k : ℝ) / (n : ℝ) - x)) by
                    field_simp [hn_rpos.ne']; ring, abs_neg, abs_mul, abs_of_pos hn_rpos]
                rw [habs]
                exact mul_lt_mul_of_pos_left h1 hn_rpos
              · exact algebraicActivation_nonneg hm _
              · exact le_rfl
            have htail := tsum_algebraicActivation_tail_two_sided_gt_repaired hm hnd ((n : ℝ) * x)
            have htwo_eq : 1 / (2 * (m : ℝ) * ((n : ℝ) * d - 2) ^ (2 * m)) = 2 * Q1 := by
              dsimp [Q1]; ring
            exact hle1.trans ((hfgt_sum.sum_le_tsum S fun k _ ↦ by
              dsimp [fgt]; split_ifs <;> simp [algebraicActivation_nonneg hm]).trans
              (htail.le.trans_eq htwo_eq))
          exact hsub.trans htwo
        have hT2R_le : T2R ≤ (1 / 4 : ℝ) * Q1 := by
          have hnd2 : 2 < (n : ℝ) * (2 * d) := by linarith
          refine (hright_tail hnd2).trans ?_
          rw [show (n : ℝ) * (2 * d) = 2 * ((n : ℝ) * d) by ring]
          exact rpow_four_mul_le_quarter hm hnd
        have hT2L_le : T2L ≤ (1 / 4 : ℝ) * Q1 := by
          have hnd2 : 2 < (n : ℝ) * (2 * d) := by linarith
          refine (hleft_tail hnd2).trans ?_
          rw [show (n : ℝ) * (2 * d) = 2 * ((n : ℝ) * d) by ring]
          exact rpow_four_mul_le_quarter hm hnd
        have hsplit4 : ∑ k ∈ S, algebraicActivation m ((n : ℝ) * x - k) *
            |(k : ℝ) / (n : ℝ) - x| ^ p =
            (∑ k ∈ S0, algebraicActivation m ((n : ℝ) * x - k) * |(k : ℝ) / (n : ℝ) - x| ^ p) +
            (∑ k ∈ S1, algebraicActivation m ((n : ℝ) * x - k) * |(k : ℝ) / (n : ℝ) - x| ^ p) +
            (∑ k ∈ S2R, algebraicActivation m ((n : ℝ) * x - k) * |(k : ℝ) / (n : ℝ) - x| ^ p) +
            (∑ k ∈ S2L, algebraicActivation m ((n : ℝ) * x - k) *
              |(k : ℝ) / (n : ℝ) - x| ^ p) :=
          sum_four_shell (n := n) S hd.le x _
        have hB1 : ∑ k ∈ S1, algebraicActivation m ((n : ℝ) * x - k) *
            |(k : ℝ) / (n : ℝ) - x| ^ p ≤ (2 : ℝ) ^ p * d ^ p * T1 := by
          dsimp [T1]
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun k hk ↦ ?_
          rw [Finset.mem_filter] at hk
          rw [mul_comm, ← Real.mul_rpow zero_le_two hd.le]
          exact mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow (abs_nonneg _) hk.2.2 hp.le) (algebraicActivation_nonneg hm _)
        have hB2R : ∑ k ∈ S2R, algebraicActivation m ((n : ℝ) * x - k) *
            |(k : ℝ) / (n : ℝ) - x| ^ p ≤ R ^ p * T2R := by
          dsimp [T2R]
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun k hk ↦ ?_
          rw [Finset.mem_filter] at hk
          have hmem := hk_bounds k hk.1
          have hleR : |(k : ℝ) / (n : ℝ) - x| ≤ R := by
            rw [abs_of_pos (by linarith)]
            exact sub_le_sub_right hmem.2 x
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow (abs_nonneg _) hleR hp.le) (algebraicActivation_nonneg hm _)
        have hB2L : ∑ k ∈ S2L, algebraicActivation m ((n : ℝ) * x - k) *
            |(k : ℝ) / (n : ℝ) - x| ^ p ≤ L ^ p * T2L := by
          dsimp [T2L]
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun k hk ↦ ?_
          rw [Finset.mem_filter] at hk
          have hmem := hk_bounds k hk.1
          have hleL : |(k : ℝ) / (n : ℝ) - x| ≤ L := by
            rw [abs_of_neg (by linarith), neg_sub]
            exact sub_le_sub_left hmem.1 x
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow (abs_nonneg _) hleL hp.le) (algebraicActivation_nonneg hm _)
        have hconc_LR : R ^ p + L ^ p ≤ 2 * (1 / 2 : ℝ) ^ p * (b - a) ^ p := by
          have hc := concave_rpow_two (w := (1 / 2 : ℝ)) hR_nn hL_nn
            (by norm_num) (by norm_num) hp hp1
          have h12 : (1 - (1 / 2 : ℝ)) * R + (1 / 2 : ℝ) * L = (1 / 2 : ℝ) * (b - a) := by
            rw [← hLR]; ring
          rw [h12, Real.mul_rpow (by norm_num) hba_nn] at hc
          linarith
        have hdp_le : d ^ p ≤ (1 / 4 : ℝ) ^ p * (b - a) ^ p := by
          rw [← Real.mul_rpow (by norm_num) hba_nn]
          exact Real.rpow_le_rpow hd.le (by linarith) hp.le
        set u : ℝ := (1 / 2 : ℝ) ^ p
        have hu_pos : 0 < u := Real.rpow_pos_of_pos (by norm_num) p
        have h2p : (2 : ℝ) ^ p = u⁻¹ := by
          dsimp [u]; rw [one_div, Real.inv_rpow (by norm_num), inv_inv]
        have h14p : (1 / 4 : ℝ) ^ p = u ^ 2 := by
          dsimp [u]
          rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ (2 : ℝ) by norm_num,
            ← Real.rpow_mul (by norm_num), mul_comm 2 p, Real.rpow_mul (by norm_num),
            Real.rpow_two]
        have h2p_ge1 : 0 ≤ (2 : ℝ) ^ p - 1 :=
          sub_nonneg.mpr (Real.one_le_rpow one_le_two hp.le)
        have hcomb1 : d ^ p * W0 + (2 : ℝ) ^ p * d ^ p * T1 ≤
            d ^ p + 2 * ((2 : ℝ) ^ p - 1) * d ^ p * Q1 := by
          calc d ^ p * W0 + (2 : ℝ) ^ p * d ^ p * T1
              ≤ d ^ p * (1 - T1) + (2 : ℝ) ^ p * d ^ p * T1 := by
                have hd_nn : 0 ≤ d ^ p := Real.rpow_nonneg hd.le p
                gcongr
            _ = d ^ p + ((2 : ℝ) ^ p - 1) * d ^ p * T1 := by ring
            _ ≤ d ^ p + ((2 : ℝ) ^ p - 1) * d ^ p * (2 * Q1) := by
                have hd_nn : 0 ≤ d ^ p := Real.rpow_nonneg hd.le p
                gcongr
            _ = d ^ p + 2 * ((2 : ℝ) ^ p - 1) * d ^ p * Q1 := by ring
        have hcomb2 : R ^ p * T2R + L ^ p * T2L ≤
            ((1 / 2 : ℝ) * u * (b - a) ^ p) * Q1 := by
          calc R ^ p * T2R + L ^ p * T2L
              ≤ R ^ p * ((1 / 4 : ℝ) * Q1) + L ^ p * ((1 / 4 : ℝ) * Q1) := by
                have hRp_nn : 0 ≤ R ^ p := Real.rpow_nonneg hR_nn p
                have hLp_nn : 0 ≤ L ^ p := Real.rpow_nonneg hL_nn p
                gcongr
            _ = ((1 / 4 : ℝ) * (R ^ p + L ^ p)) * Q1 := by ring
            _ ≤ ((1 / 4 : ℝ) * (2 * u * (b - a) ^ p)) * Q1 := by gcongr
            _ = ((1 / 2 : ℝ) * u * (b - a) ^ p) * Q1 := by ring
        have hpoly : 2 * ((2 : ℝ) ^ p - 1) * d ^ p + (1 / 2 : ℝ) * u * (b - a) ^ p ≤
            (b - a) ^ p := by
          have hmul1 : 2 * ((2 : ℝ) ^ p - 1) * d ^ p ≤
              2 * (u⁻¹ - 1) * (u ^ 2 * (b - a) ^ p) := by
            calc 2 * ((2 : ℝ) ^ p - 1) * d ^ p
                ≤ 2 * ((2 : ℝ) ^ p - 1) * ((1 / 4 : ℝ) ^ p * (b - a) ^ p) := by gcongr
              _ = 2 * (u⁻¹ - 1) * (u ^ 2 * (b - a) ^ p) := by
                  rw [h2p, ← h14p]
          have hpoly_u : 2 * (u⁻¹ - 1) * u ^ 2 + (1 / 2 : ℝ) * u ≤ 1 := by
            have hid : 2 * (u⁻¹ - 1) * u ^ 2 + (1 / 2 : ℝ) * u =
                1 - 2 * (u - 5 / 8) ^ 2 - 7 / 32 := by
              field_simp [hu_pos.ne']
              ring
            rw [hid]
            nlinarith [sq_nonneg (u - 5 / 8)]
          have hbap_nn : 0 ≤ (b - a) ^ p := Real.rpow_nonneg hba_nn p
          calc 2 * ((2 : ℝ) ^ p - 1) * d ^ p + (1 / 2 : ℝ) * u * (b - a) ^ p
              ≤ 2 * (u⁻¹ - 1) * (u ^ 2 * (b - a) ^ p) + (1 / 2 : ℝ) * u * (b - a) ^ p := by
                linarith
            _ = (2 * (u⁻¹ - 1) * u ^ 2 + (1 / 2 : ℝ) * u) * (b - a) ^ p := by ring
            _ ≤ 1 * (b - a) ^ p := mul_le_mul_of_nonneg_right hpoly_u hbap_nn
            _ = (b - a) ^ p := one_mul _
        calc ∑ k ∈ S, algebraicActivation m ((n : ℝ) * x - k) * |(k : ℝ) / (n : ℝ) - x| ^ p
            = (∑ k ∈ S0, algebraicActivation m ((n : ℝ) * x - k) * |(k : ℝ) / (n : ℝ) - x| ^ p) +
              (∑ k ∈ S1, algebraicActivation m ((n : ℝ) * x - k) * |(k : ℝ) / (n : ℝ) - x| ^ p) +
              (∑ k ∈ S2R, algebraicActivation m ((n : ℝ) * x - k) * |(k : ℝ) / (n : ℝ) - x| ^ p) +
              (∑ k ∈ S2L, algebraicActivation m ((n : ℝ) * x - k) *
                |(k : ℝ) / (n : ℝ) - x| ^ p) := hsplit4
          _ ≤ (d ^ p * W0 + (2 : ℝ) ^ p * d ^ p * T1) + (R ^ p * T2R + L ^ p * T2L) := by
              linarith
          _ ≤ d ^ p + (2 * ((2 : ℝ) ^ p - 1) * d ^ p + (1 / 2 : ℝ) * u * (b - a) ^ p) * Q1 := by
              linarith
          _ ≤ d ^ p + (b - a) ^ p * Q1 := by gcongr

end TailMoments

end Papers.arxiv_2202_07425
