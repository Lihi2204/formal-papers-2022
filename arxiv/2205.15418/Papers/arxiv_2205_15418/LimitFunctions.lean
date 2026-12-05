module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Geoffrey Pritchard, Mark C. Wilson,
   "Asymptotic welfare performance of Boston assignment algorithms", arXiv:2205.15418 (v1),
   https://arxiv.org/abs/2205.15418. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Papers.arxiv_2205_15418.UrnDistributions
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Deterministic Limit Functions and Recurrences for Naive and Adaptive Boston

This module formalizes the deterministic limit sequences, differential-integral recurrences,
asymptotic bounds, auxiliary urn distributions, and geometric convolution distributions for the
Naive Boston and Adaptive Boston assignment algorithms studied by Pritchard and Wilson
(`arXiv:2205.15418v1`, Sections 3 and 4).

## Main declarations

* `Papers.arxiv_2205_15418.omegaSeq`: the sequence $\omega_r$ with $\omega_1 = 1$ and
  $\omega_{r+1} = \omega_r e^{-\omega_r}$, together with the sharp two-sided bounds
  $\frac{1}{r + \log r} < \omega_r < \frac{1}{r}$ for $r \ge 3$ (`omegaSeq_bounds`).
* `Papers.arxiv_2205_15418.naiveZ`, `naiveF`, `naiveZPrime`, `naiveQ`: the Naive Boston limiting
  survival and matching functions $z_r(\theta)$, $f_r(\theta)$, $z'_r(\theta)$, and $q_s(\theta)$,
  their derivative-integral identity (`hasDerivAt_naiveZ`, `naiveZ_eq_integral_naiveZPrime`),
  two-sided exponential bounds (`naiveZPrime_bounds`, `naiveZ_bounds`), and unit total mass
  (`hasSum_naiveQ`, `tsum_naiveQ`).
* `Papers.arxiv_2205_15418.adaptiveY`, `adaptiveG`, `adaptiveYPrime`: the Adaptive Boston
  limiting survival functions $y_r(\theta)$, $g_r(\theta)$, and $y'_r(\theta)$, their
  derivative-integral identity (`hasDerivAt_adaptiveY`, `adaptiveY_eq_integral_adaptiveYPrime`),
  and endpoint values (`adaptiveY_one_right`, `adaptiveG_one_right`, `adaptiveYPrime_one_right`).
* `Papers.arxiv_2205_15418.adaptiveQ`: the Adaptive Boston limiting rank distribution
  $q_s(\theta) = \sum_{r=1}^s u_{rs} (y'_r(\theta) - y'_{r+1}(\theta))$ (built on
  `UrnDistributions`), its integral identity (`integral_adaptiveQ`), and unit total mass
  (`hasSum_adaptiveQ`, `tsum_adaptiveQ`, `hasSum_integral_adaptiveQ`).

## Source correspondence

* `arxiv.tex`, Definition 3.1 and Lemma 3.2: `omegaSeq`, `inv_add_log_lt_omegaSeq`,
  `omegaSeq_lt_inv`,
  `omegaSeq_bounds`.
* `arxiv.tex`, Theorems 3.3, 3.4, 3.5, Table 1, Corollary 3.6, and Remark 3.8: `naiveZ`,
  `naiveF`, `naiveZPrime`, `naiveQ`, `naiveZ_one_right`,
  `naiveZ_{one,two,three}_left`, `naiveZPrime_{one,two,three}_left`, `naiveF_{one,two,three}_left`,
  `hasDerivAt_naiveZ`, `naiveZ_eq_integral_naiveZPrime`, `naiveZPrime_bounds`, `naiveZ_bounds`,
  `hasSum_naiveQ`, `tsum_naiveQ`.
* `arxiv.tex`, Theorems 4.1, 4.2, and
  Remark 4.3: `adaptiveY`, `adaptiveG`, `adaptiveYPrime`,
  `adaptiveY_one_right`, `hasDerivAt_adaptiveY`, `adaptiveY_eq_integral_adaptiveYPrime`,
  `adaptiveG_one_right`, `adaptiveYPrime_one_right`.
* `arxiv.tex`, Corollary 4.11 and Remark 4.12: `adaptiveQ`, `adaptiveQ_eq_sum_exp`,
  `adaptiveQ_nonneg`,
  `integral_adaptiveQ`, `hasSum_adaptiveQ`, `tsum_adaptiveQ`, `hasSum_integral_adaptiveQ`
  (while the auxiliary urn and geometric convolution results of Lemmas 4.4–4.8 and Remark 4.9
  reside in `Papers.arxiv_2205_15418.UrnDistributions`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2205_15418

open Filter Topology MeasureTheory
open scoped BigOperators

/-! ### Shared helpers -/

private theorem mono_sub_one_sub_exp {c α a b : ℝ} (hc : 0 ≤ c) (hα : 0 ≤ α)
    (hαc : α * c ≤ 1) (ha : 0 ≤ a) (hab : a ≤ b) :
    a - α * (1 - Real.exp (-c * a)) ≤ b - α * (1 - Real.exp (-c * b)) := by
  have hexp1 : -c * (b - a) + 1 ≤ Real.exp (-c * (b - a)) := Real.add_one_le_exp (-c * (b - a))
  have hexp2 : 1 - Real.exp (c * (a - b)) ≤ c * (b - a) := by
    have heq : Real.exp (-c * (b - a)) = Real.exp (c * (a - b)) := by ring_nf
    linarith
  have hpos1 : 0 ≤ 1 - Real.exp (c * (a - b)) := by
    have : Real.exp (c * (a - b)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hc (by linarith))
    linarith
  have hea : Real.exp (-c * a) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) ha)
  have hprod : Real.exp (-c * a) * (1 - Real.exp (c * (a - b))) ≤ 1 * (c * (b - a)) :=
    mul_le_mul hea hexp2 hpos1 zero_le_one
  have hid : Real.exp (-c * a) * (1 - Real.exp (c * (a - b))) =
      Real.exp (-c * a) - Real.exp (-c * b) := by
    have heq : Real.exp (-c * a) * Real.exp (c * (a - b)) = Real.exp (-c * b) := by
      rw [← Real.exp_add]; ring_nf
    linarith
  have hmul := mul_le_mul_of_nonneg_left (hid ▸ hprod) hα
  nlinarith

private theorem hasSum_telescoping {f : ℕ → ℝ} {L : ℝ}
    (hdec : ∀ n : ℕ, f (n + 1) ≤ f n) (hlim : Tendsto f atTop (nhds 0)) (hf0 : f 0 = L) :
    HasSum (fun n : ℕ ↦ f n - f (n + 1)) L := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun n ↦ sub_nonneg.mpr (hdec n))]
  have htele : ∀ n : ℕ, (∑ i ∈ Finset.range n, (f i - f (i + 1))) = L - f n := by
    intro n; induction n with
    | zero => simp [hf0]
    | succ k ih => rw [Finset.sum_range_succ, ih]; ring
  simp_rw [htele]; simpa using tendsto_const_nhds.sub hlim

private theorem continuous_sum_finset {α : Type*} {s : Finset α} {f : α → ℝ → ℝ}
    (h : ∀ a ∈ s, Continuous (f a)) :
    Continuous (fun θ ↦ ∑ a ∈ s, f a θ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun b hb ↦ h b (Finset.mem_insert_of_mem hb))

/-! ### Part 1: Naive Boston limit sequence $\omega_r$ and functions $z_r, z'_r, f_r, q_s$ -/

/-- The Naive Boston round-survival sequence $\omega_r$, defined (1-indexed, with $\omega_0 = 0$)
by $\omega_1 = 1$ and $\omega_{r+1} = \omega_r e^{-\omega_r}$ for $r \ge 1$. -/
noncomputable def omegaSeq : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | r + 2 => omegaSeq (r + 1) * Real.exp (-omegaSeq (r + 1))

/-- The dummy zero-th index of `omegaSeq` is `0`. -/
@[simp] theorem omegaSeq_zero : omegaSeq 0 = 0 := rfl

/-- Initial condition $\omega_1 = 1$. -/
@[simp] theorem omegaSeq_one : omegaSeq 1 = 1 := rfl

/-- Defining recursion $\omega_{r+1} = \omega_r e^{-\omega_r}$ for all $r \ge 1$. -/
theorem omegaSeq_succ {r : ℕ} (hr : 1 ≤ r) :
    omegaSeq (r + 1) = omegaSeq r * Real.exp (-omegaSeq r) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr; rfl

/-- Explicit value $\omega_2 = e^{-1}$. -/
theorem omegaSeq_two : omegaSeq 2 = Real.exp (-1) := by
  rw [omegaSeq_succ le_rfl, omegaSeq_one, one_mul]

/-- Explicit value $\omega_3 = \exp(-1 - e^{-1})$. -/
theorem omegaSeq_three : omegaSeq 3 = Real.exp (-1 - Real.exp (-1)) := by
  rw [omegaSeq_succ (by omega : 1 ≤ 2), omegaSeq_two, ← Real.exp_add, sub_eq_add_neg]

/-- Every term $\omega_r$ for $r \ge 1$ is strictly positive. -/
theorem omegaSeq_pos {r : ℕ} (hr : 1 ≤ r) : 0 < omegaSeq r := by
  induction r, hr using Nat.le_induction with
  | base => simp
  | succ k hk ih => rw [omegaSeq_succ hk]; exact mul_pos ih (Real.exp_pos _)

/-- Every term $\omega_r$ is nonnegative. -/
theorem omegaSeq_nonneg (r : ℕ) : 0 ≤ omegaSeq r := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  · exact le_of_lt (omegaSeq_pos (Nat.one_le_iff_ne_zero.mpr hr))

/-- Every term $\omega_r$ obeys $\omega_r \le 1$ for $r \ge 1$. -/
theorem omegaSeq_le_one {r : ℕ} (hr : 1 ≤ r) : omegaSeq r ≤ 1 := by
  induction r, hr using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [omegaSeq_succ hk]
    have hpos : 0 ≤ omegaSeq k := le_of_lt (omegaSeq_pos hk)
    have hexp : Real.exp (-omegaSeq k) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hpos)
    nlinarith [Real.exp_pos (-omegaSeq k)]

/-- The sequence $\omega_r$ is strictly decreasing for $r \ge 1$. -/
theorem omegaSeq_succ_lt {r : ℕ} (hr : 1 ≤ r) : omegaSeq (r + 1) < omegaSeq r := by
  rw [omegaSeq_succ hr]
  have hpos : 0 < omegaSeq r := omegaSeq_pos hr
  exact mul_lt_of_lt_one_right hpos (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hpos))

/-- Weak monotonicity $\omega_{r+1} \le \omega_r$ for $r \ge 1$. -/
theorem omegaSeq_succ_le {r : ℕ} (hr : 1 ≤ r) : omegaSeq (r + 1) ≤ omegaSeq r :=
  le_of_lt (omegaSeq_succ_lt hr)

/-- The sequence $\omega_r$ is strictly antitone on $\{r \in \mathbb{N} \mid 1 \le r\}$. -/
theorem omegaSeq_strictAntiOn : StrictAntiOn omegaSeq (Set.Ici 1) := by
  intro a ha b hb hab; clear hb
  induction b, hab using Nat.le_induction with
  | base => exact omegaSeq_succ_lt ha
  | succ k hak ih => exact lt_trans (omegaSeq_succ_lt (le_trans ha (le_of_lt hak))) ih

/-- The map $x \mapsto x e^{-x}$ is strictly increasing on $[0, 1]$. -/
theorem strictMonoOn_mul_exp_neg :
    StrictMonoOn (fun x : ℝ ↦ x * Real.exp (-x)) (Set.Icc 0 1) := by
  intro x hx y hy hxy
  rcases eq_or_lt_of_le hx.1 with rfl | hxpos
  · simp only [zero_mul]; exact mul_pos (by linarith) (Real.exp_pos _)
  · have hypos : 0 < y := lt_trans hxpos hxy
    have hexp : -(y - x) + 1 < Real.exp (-(y - x)) :=
      Real.add_one_lt_exp (neg_ne_zero.mpr (sub_ne_zero.mpr (ne_of_gt hxy)))
    have hdiv : x / y ≤ -(y - x) + 1 := by rw [div_le_iff₀ hypos]; nlinarith [hy.2]
    have hlt : x / y < Real.exp (x - y) := by
      have h1 : Real.exp (-(y - x)) = Real.exp (x - y) := by ring_nf
      linarith
    rw [div_lt_iff₀ hypos, sub_eq_add_neg, Real.exp_add] at hlt
    have hmul := mul_lt_mul_of_pos_right hlt (Real.exp_pos (-x))
    calc
      x * Real.exp (-x) < Real.exp x * Real.exp (-y) * y * Real.exp (-x) := hmul
      _ = y * Real.exp (-y) * (Real.exp x * Real.exp (-x)) := by ring
      _ = y * Real.exp (-y) := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

/-- Upper bound $\omega_r < 1 / r$ for all $r \ge 2$. -/
theorem omegaSeq_lt_inv {r : ℕ} (hr : 2 ≤ r) : omegaSeq r < 1 / (r : ℝ) := by
  induction r, hr using Nat.le_induction with
  | base =>
    rw [omegaSeq_two, Real.exp_neg, inv_eq_one_div]
    have he : ((2 : ℕ) : ℝ) < Real.exp 1 := by push_cast; linarith [Real.exp_one_gt_d9]
    exact one_div_lt_one_div_of_lt (by norm_num) he
  | succ k hk ih =>
    have hk1 : 1 ≤ k := by omega
    have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
    rw [omegaSeq_succ hk1]
    have hmono : omegaSeq k * Real.exp (-omegaSeq k) <
        (1 / (k : ℝ)) * Real.exp (-(1 / (k : ℝ))) :=
      strictMonoOn_mul_exp_neg ⟨le_of_lt (omegaSeq_pos hk1), omegaSeq_le_one hk1⟩
        ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast hk1) (by positivity)⟩ ih
    have hexp : (1 / (k : ℝ)) * Real.exp (-(1 / (k : ℝ))) ≤ 1 / ((k : ℝ) + 1) := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
      have h1 : 1 / (k : ℝ) + 1 ≤ Real.exp (1 / (k : ℝ)) := Real.add_one_le_exp (1 / (k : ℝ))
      have h2 : (1 : ℝ) / (k : ℝ) * ((k : ℝ) + 1) = 1 / (k : ℝ) + 1 := by field_simp; ring
      linarith
    push_cast; exact lt_of_lt_of_le hmono hexp

private theorem sq_sub_half_le_exp_neg {x : ℝ} (hx2 : x ≤ 2) :
    (1 - x / 2) ^ 2 ≤ Real.exp (-x) := by
  have h1 : -(x / 2) + 1 ≤ Real.exp (-(x / 2)) := Real.add_one_le_exp (-(x / 2))
  have hnonneg : 0 ≤ 1 - x / 2 := by linarith
  have hsq : (1 - x / 2) ^ 2 ≤ Real.exp (-(x / 2)) ^ 2 := by
    have h1' : 1 - x / 2 ≤ Real.exp (-(x / 2)) := by linarith
    nlinarith
  have hexp : Real.exp (-(x / 2)) ^ 2 = Real.exp (-x) := by rw [sq, ← Real.exp_add]; ring_nf
  linarith

private theorem one_sub_inv_le_log {t : ℝ} (ht : 0 < t) : 1 - 1 / t ≤ Real.log t := by
  have h1 : 1 / t ≤ Real.exp (1 / t - 1) := by linarith [Real.add_one_le_exp (1 / t - 1)]
  have h2 := Real.log_le_log (by positivity) h1
  rw [one_div, Real.log_inv, Real.log_exp] at h2
  rw [one_div]; linarith

/-- Lower bound $1 / (r + \log r) < \omega_r$ for all $r \ge 3$. -/
theorem inv_add_log_lt_omegaSeq {r : ℕ} (hr : 3 ≤ r) :
    1 / ((r : ℝ) + Real.log (r : ℝ)) < omegaSeq r := by
  induction r, hr using Nat.le_induction with
  | base =>
    push_cast
    have he_gt : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
    have he_lt : Real.exp 1 < (2.7182818286 : ℝ) := Real.exp_one_lt_d9
    have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
    have hlog3 : 1 - Real.exp 1 / 3 ≤ Real.log 3 - 1 := by
      have h := one_sub_inv_le_log (by positivity : 0 < (3 : ℝ) / Real.exp 1)
      rw [Real.log_div (by norm_num) (ne_of_gt he_pos), Real.log_exp, one_div_div] at h; exact h
    have hlhs : 1 / (3 + Real.log 3) < (0.2444 : ℝ) := by rw [div_lt_iff₀ (by linarith)]; linarith
    have hw2_0 : 0 ≤ Real.exp (-1) := le_of_lt (Real.exp_pos _)
    have hw2_2 : Real.exp (-1) ≤ 2 := by
      have : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num); linarith
    have hw3 : Real.exp (-1) * (1 - Real.exp (-1) / 2) ^ 2 ≤ omegaSeq 3 := by
      rw [omegaSeq_succ (by omega : 1 ≤ 2), omegaSeq_two]
      exact mul_le_mul_of_nonneg_left (sq_sub_half_le_exp_neg hw2_2) hw2_0
    have hw2_bounds : (0.3678 : ℝ) < Real.exp (-1) ∧ Real.exp (-1) < (0.3680 : ℝ) := by
      rw [Real.exp_neg]
      exact ⟨by rw [lt_inv_comm₀ (by norm_num) he_pos]; linarith,
        by rw [inv_lt_comm₀ he_pos (by norm_num)]; linarith⟩
    have hrhs : (0.2444 : ℝ) < Real.exp (-1) * (1 - Real.exp (-1) / 2) ^ 2 := by
      nlinarith [hw2_bounds.1, hw2_bounds.2]
    linarith
  | succ k hk ih =>
    have hk1 : 1 ≤ k := by omega
    have hk_real : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hlog_gt_one : 1 < Real.log (k : ℝ) := by
      rw [← Real.log_exp 1]
      exact Real.log_lt_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
    set u : ℝ := (k : ℝ) + Real.log (k : ℝ)
    have hu_gt : (k : ℝ) + 1 < u := by dsimp [u]; linarith
    have hu_pos : 0 < u := by linarith
    rw [omegaSeq_succ hk1]
    have hmono : (1 / u) * Real.exp (-(1 / u)) < omegaSeq k * Real.exp (-omegaSeq k) :=
      strictMonoOn_mul_exp_neg ⟨by positivity, div_le_one_of_le₀ (by linarith) (by positivity)⟩
        ⟨le_of_lt (omegaSeq_pos hk1), omegaSeq_le_one hk1⟩ ih
    have hstep1 : (u - 1 / 2) ^ 2 / u ^ 3 ≤ (1 / u) * Real.exp (-(1 / u)) := by
      have heq : (u - 1 / 2) ^ 2 / u ^ 3 = (1 / u) * (1 - (1 / u) / 2) ^ 2 := by field_simp
      rw [heq]
      have hu2 : 1 / u ≤ 2 := div_le_of_le_mul₀ (by positivity) (by norm_num) (by linarith)
      exact mul_le_mul_of_nonneg_left (sq_sub_half_le_exp_neg hu2) (by positivity)
    have hlog_diff : 1 / ((k : ℝ) + 1) ≤ Real.log ((k : ℝ) + 1) - Real.log (k : ℝ) := by
      have h := one_sub_inv_le_log (by positivity : 0 < ((k : ℝ) + 1) / (k : ℝ))
      rw [Real.log_div (by positivity) (by positivity)] at h
      have heq : 1 - 1 / (((k : ℝ) + 1) / (k : ℝ)) = 1 / ((k : ℝ) + 1) := by field_simp; ring
      linarith
    have hdenom : u + 1 + 1 / ((k : ℝ) + 1) ≤ (k : ℝ) + 1 + Real.log ((k : ℝ) + 1) := by
      dsimp [u]; linarith
    have hpoly :
        u ^ 3 * ((k : ℝ) + 1) < (u - 1 / 2) ^ 2 * (u * ((k : ℝ) + 1) + (k : ℝ) + 2) := by
      have hsq_nonneg : 0 ≤ (u - (k : ℝ) - 1) ^ 2 := sq_nonneg _
      have hmul_pos : 0 < (5 * (k : ℝ) + 1) * (u - (k : ℝ) - 1) :=
        mul_pos (by linarith) (by linarith)
      nlinarith
    have hstep2 : 1 / ((k : ℝ) + 1 + Real.log ((k : ℝ) + 1)) < (u - 1 / 2) ^ 2 / u ^ 3 := by
      have hlt1 : 1 / (u + 1 + 1 / ((k : ℝ) + 1)) < (u - 1 / 2) ^ 2 / u ^ 3 := by
        have heq : 1 / (u + 1 + 1 / ((k : ℝ) + 1)) =
            ((k : ℝ) + 1) / (u * ((k : ℝ) + 1) + (k : ℝ) + 2) := by field_simp; ring
        rw [heq, div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
      exact lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) hdenom) hlt1
    push_cast; linarith

/-- Two-sided asymptotic bounds $1 / (r + \log r) < \omega_r < 1 / r$ for all $r \ge 3$. -/
theorem omegaSeq_bounds {r : ℕ} (hr : 3 ≤ r) :
    1 / ((r : ℝ) + Real.log (r : ℝ)) < omegaSeq r ∧ omegaSeq r < 1 / (r : ℝ) :=
  ⟨inv_add_log_lt_omegaSeq hr, omegaSeq_lt_inv (by omega)⟩

/-- As $r \to \infty$, $\omega_r \to 0$. -/
theorem tendsto_omegaSeq_atTop : Tendsto omegaSeq atTop (nhds 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  · exact Eventually.of_forall omegaSeq_nonneg
  · filter_upwards [eventually_ge_atTop 2] with r hr; exact le_of_lt (omegaSeq_lt_inv hr)

/-- The Naive Boston limiting survival fraction $z_r(\theta)$ of agents with initial relative
position at most $\theta$ remaining at round $r$ (1-indexed, with $z_0(\theta) = 0$). -/
noncomputable def naiveZ : ℕ → ℝ → ℝ
  | 0, _ => 0
  | 1, θ => θ
  | r + 2, θ => naiveZ (r + 1) θ - (1 - Real.exp (-naiveZ (r + 1) θ)) * omegaSeq (r + 1)

/-- At index $0$, `naiveZ 0 θ = 0`. -/
@[simp] theorem naiveZ_zero_left (θ : ℝ) : naiveZ 0 θ = 0 := rfl

/-- At round $1$, $z_1(\theta) = \theta$. -/
@[simp] theorem naiveZ_one_left (θ : ℝ) : naiveZ 1 θ = θ := rfl

/-- Defining recursion $z_{r+1}(\theta) = z_r(\theta) - (1 - e^{-z_r(\theta)}) \omega_r$ for
$r \ge 1$. -/
theorem naiveZ_succ {r : ℕ} (hr : 1 ≤ r) (θ : ℝ) :
    naiveZ (r + 1) θ = naiveZ r θ - (1 - Real.exp (-naiveZ r θ)) * omegaSeq r := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr; rfl

/-- At $\theta = 0$, $z_r(0) = 0$ for all $r$. -/
@[simp] theorem naiveZ_zero_right (r : ℕ) : naiveZ r 0 = 0 := by
  induction r with
  | zero => rfl
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk
    · rfl
    · rw [naiveZ_succ (Nat.one_le_iff_ne_zero.mpr hk), ih]; simp

/-- At $\theta = 1$, $z_r(1) = \omega_r$ for all $r \ge 1$. -/
@[simp] theorem naiveZ_one_right {r : ℕ} (hr : 1 ≤ r) : naiveZ r 1 = omegaSeq r := by
  induction r, hr using Nat.le_induction with
  | base => rfl
  | succ k hk ih => rw [naiveZ_succ hk, ih, omegaSeq_succ hk]; ring

/-- The Naive Boston limiting conditional probability $f_r(\theta) = 1 - \omega_r e^{-z_r(\theta)}$
that an agent at relative position $\theta$, if present at round $r$, remains unmatched at round
$r$. -/
noncomputable def naiveF (r : ℕ) (θ : ℝ) : ℝ :=
  1 - omegaSeq r * Real.exp (-naiveZ r θ)

/-- At $\theta = 1$, $f_r(1) = 1 - \omega_{r+1}$ for all $r \ge 1$. -/
theorem naiveF_one_right {r : ℕ} (hr : 1 ≤ r) : naiveF r 1 = 1 - omegaSeq (r + 1) := by
  rw [naiveF, naiveZ_one_right hr, ← omegaSeq_succ hr]

/-- At round $1$, $f_1(\theta) = 1 - e^{-\theta}$. -/
@[simp] theorem naiveF_one_left (θ : ℝ) : naiveF 1 θ = 1 - Real.exp (-θ) := by simp [naiveF]

/-- At $\theta = 0$, $f_r(0) = 1 - \omega_r$. -/
@[simp] theorem naiveF_zero_right (r : ℕ) : naiveF r 0 = 1 - omegaSeq r := by simp [naiveF]

/-- The Naive Boston limiting probability $z'_r(\theta) = \prod_{k=1}^{r-1} f_k(\theta)$ that an
agent at relative position $\theta$ is still present at the beginning of round $r$. -/
noncomputable def naiveZPrime (r : ℕ) (θ : ℝ) : ℝ :=
  ∏ k ∈ Finset.Ico 1 r, naiveF k θ

/-- At round $1$, $z'_1(\theta) = 1$. -/
@[simp] theorem naiveZPrime_one_left (θ : ℝ) : naiveZPrime 1 θ = 1 := by simp [naiveZPrime]

/-- Multiplicative recursion $z'_{r+1}(\theta) = z'_r(\theta) f_r(\theta)$ for $r \ge 1$. -/
theorem naiveZPrime_succ {r : ℕ} (hr : 1 ≤ r) (θ : ℝ) :
    naiveZPrime (r + 1) θ = naiveZPrime r θ * naiveF r θ := by
  simp [naiveZPrime, Finset.prod_Ico_succ_top hr]

/-- At round $2$, $z'_2(\theta) = 1 - e^{-\theta}$. -/
theorem naiveZPrime_two_left (θ : ℝ) : naiveZPrime 2 θ = 1 - Real.exp (-θ) := by
  rw [naiveZPrime_succ le_rfl, naiveZPrime_one_left, one_mul, naiveF_one_left]

/-- At $\theta = 0$, $z'_r(0) = 0$ for all $r \ge 2$. -/
theorem naiveZPrime_zero_right {r : ℕ} (hr : 2 ≤ r) : naiveZPrime r 0 = 0 := by
  induction r, hr using Nat.le_induction with
  | base => simp [naiveZPrime_two_left]
  | succ k hk ih => rw [naiveZPrime_succ (by omega : 1 ≤ k), ih, zero_mul]

/-! ### Table 1 (`t:naive_limits`) closed forms for Naive Boston -/

/-- Table 1, round $2$: $z_2(\theta) = \theta + e^{-\theta} - 1$. -/
theorem naiveZ_two_left (θ : ℝ) : naiveZ 2 θ = θ + Real.exp (-θ) - 1 := by
  rw [naiveZ_succ le_rfl, naiveZ_one_left, omegaSeq_one]
  ring

/-- Table 1, round $2$:
$f_2(\theta) = 1 - \exp(-\theta - e^{-\theta})$. -/
theorem naiveF_two_left (θ : ℝ) :
    naiveF 2 θ = 1 - Real.exp (-θ - Real.exp (-θ)) := by
  rw [naiveF, omegaSeq_two, naiveZ_two_left, ← Real.exp_add]
  congr 2; ring

/-- Table 1, round $3$:
$z_3(\theta) = \theta + e^{-\theta} - 1 - e^{-1} + \exp(-\theta - e^{-\theta})$. -/
theorem naiveZ_three_left (θ : ℝ) :
    naiveZ 3 θ =
      θ + Real.exp (-θ) - 1 - Real.exp (-1) + Real.exp (-θ - Real.exp (-θ)) := by
  rw [naiveZ_succ (by omega : 1 ≤ 2), naiveZ_two_left, omegaSeq_two]
  have hexp : Real.exp (-(θ + Real.exp (-θ) - 1)) * Real.exp (-1) =
      Real.exp (-θ - Real.exp (-θ)) := by
    rw [← Real.exp_add]; congr 1; ring
  linarith [hexp]

/-- Table 1, round $3$:
$z'_3(\theta) = (1 - e^{-\theta})(1 - \exp(-\theta - e^{-\theta}))$. -/
theorem naiveZPrime_three_left (θ : ℝ) :
    naiveZPrime 3 θ =
      (1 - Real.exp (-θ)) * (1 - Real.exp (-θ - Real.exp (-θ))) := by
  rw [naiveZPrime_succ (by omega : 1 ≤ 2), naiveZPrime_two_left, naiveF_two_left]

/-- Table 1, round $3$:
$f_3(\theta) = 1 - \exp(-\theta - e^{-\theta} - \exp(-\theta - e^{-\theta}))$. -/
theorem naiveF_three_left (θ : ℝ) :
    naiveF 3 θ =
      1 - Real.exp (-θ - Real.exp (-θ) - Real.exp (-θ - Real.exp (-θ))) := by
  rw [naiveF, omegaSeq_three, naiveZ_three_left, ← Real.exp_add]
  congr 2; ring

/-- The derivative of $z_r(\theta)$ with respect to $\theta$ is $z'_r(\theta)$ for all $r \ge 1$. -/
theorem hasDerivAt_naiveZ {r : ℕ} (hr : 1 ≤ r) (θ : ℝ) :
    HasDerivAt (naiveZ r) (naiveZPrime r θ) θ := by
  induction r, hr using Nat.le_induction generalizing θ with
  | base => rw [naiveZPrime_one_left]; exact hasDerivAt_id θ
  | succ k hk ih =>
    have hfun : naiveZ (k + 1) =
        fun φ ↦ naiveZ k φ - (1 - Real.exp (-naiveZ k φ)) * omegaSeq k := by
      ext φ; exact naiveZ_succ hk φ
    rw [hfun, naiveZPrime_succ hk, naiveF]
    have h1 := ih θ
    have h2 : HasDerivAt (fun φ ↦ Real.exp (-naiveZ k φ))
        (Real.exp (-naiveZ k θ) * (-naiveZPrime k θ)) θ := HasDerivAt.exp h1.neg
    have h3 := ((hasDerivAt_const θ (1 : ℝ)).sub h2).mul_const (omegaSeq k)
    convert h1.sub h3 using 1; ring

/-- The function $z_r$ is continuous for every $r$. -/
theorem continuous_naiveZ (r : ℕ) : Continuous (naiveZ r) := by
  induction r with
  | zero => exact continuous_const
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk
    · exact continuous_id
    · have hfun : naiveZ (k + 1) =
          fun φ ↦ naiveZ k φ - (1 - Real.exp (-naiveZ k φ)) * omegaSeq k := by
        ext φ; exact naiveZ_succ (Nat.one_le_iff_ne_zero.mpr hk) φ
      rw [hfun]
      exact ih.sub ((continuous_const.sub (Real.continuous_exp.comp ih.neg)).mul continuous_const)

/-- The function $f_r$ is continuous for every $r$. -/
theorem continuous_naiveF (r : ℕ) : Continuous (naiveF r) := by
  unfold naiveF
  exact continuous_const.sub
    (continuous_const.mul (Real.continuous_exp.comp (continuous_naiveZ r).neg))

/-- The function $z'_r$ is continuous for every $r$. -/
theorem continuous_naiveZPrime (r : ℕ) : Continuous (naiveZPrime r) := by
  induction r with
  | zero =>
    have h0 : naiveZPrime 0 = fun _ ↦ 1 := by ext; simp [naiveZPrime]
    rw [h0]; exact continuous_const
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk
    · have h1 : naiveZPrime 1 = fun _ ↦ 1 := by ext; simp
      rw [h1]; exact continuous_const
    · have hfun : naiveZPrime (k + 1) = fun θ ↦ naiveZPrime k θ * naiveF k θ := by
        ext θ; exact naiveZPrime_succ (Nat.one_le_iff_ne_zero.mpr hk) θ
      rw [hfun]; exact ih.mul (continuous_naiveF k)

/-- Integral representation $z_r(\theta) = \int_0^\theta z'_r(\phi)\,d\phi$ for all $r \ge 1$. -/
theorem naiveZ_eq_integral_naiveZPrime {r : ℕ} (hr : 1 ≤ r) (θ : ℝ) :
    naiveZ r θ = ∫ φ in (0 : ℝ)..θ, naiveZPrime r φ := by
  have hint : IntervalIntegrable (naiveZPrime r) volume 0 θ :=
    (continuous_naiveZPrime r).intervalIntegrable 0 θ
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun φ _ ↦ hasDerivAt_naiveZ hr φ) hint, naiveZ_zero_right, sub_zero]

/-- Monotonicity and nonnegativity of $z_r$ on $[0, \infty)$: for $0 \le \theta_1 \le \theta_2$,
$0 \le z_r(\theta_1) \le z_r(\theta_2)$. -/
theorem naiveZ_mono_nonneg (r : ℕ) {θ₁ θ₂ : ℝ} (h0 : 0 ≤ θ₁) (h12 : θ₁ ≤ θ₂) :
    0 ≤ naiveZ r θ₁ ∧ naiveZ r θ₁ ≤ naiveZ r θ₂ := by
  induction r with
  | zero => simp
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk
    · exact ⟨h0, h12⟩
    · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
      have hc : (0 : ℝ) ≤ 1 := zero_le_one
      have hα : 0 ≤ omegaSeq k := omegaSeq_nonneg k
      have hαc : omegaSeq k * 1 ≤ 1 := by rw [mul_one]; exact omegaSeq_le_one hk1
      refine ⟨?_, ?_⟩
      · have h := mono_sub_one_sub_exp hc hα hαc le_rfl ih.1
        rw [naiveZ_succ hk1]
        simpa [mul_comm] using h
      · have h := mono_sub_one_sub_exp hc hα hαc ih.1 ih.2
        rw [naiveZ_succ hk1, naiveZ_succ hk1]
        simpa [mul_comm] using h

/-- The function $z_r$ is monotone on $[0, \infty)$. -/
theorem monotoneOn_naiveZ (r : ℕ) : MonotoneOn (naiveZ r) (Set.Ici 0) :=
  fun _ h₁ _ _ h₁₂ ↦ (naiveZ_mono_nonneg r h₁ h₁₂).2

/-- On $[0, 1]$, $0 \le z_r(\theta) \le \omega_r$ for all $r \ge 1$. -/
theorem naiveZ_mem_Icc {r : ℕ} (hr : 1 ≤ r) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    0 ≤ naiveZ r θ ∧ naiveZ r θ ≤ omegaSeq r := by
  refine ⟨(naiveZ_mono_nonneg r h0 h1).1, ?_⟩
  rw [← naiveZ_one_right hr]; exact (naiveZ_mono_nonneg r h0 h1).2

/-- On $[0, \infty)$, $0 \le f_r(\theta) \le 1$ for all $r \ge 1$. -/
theorem naiveF_mem_Icc {r : ℕ} (hr : 1 ≤ r) {θ : ℝ} (h0 : 0 ≤ θ) :
    0 ≤ naiveF r θ ∧ naiveF r θ ≤ 1 := by
  unfold naiveF
  have hz : 0 ≤ naiveZ r θ := (naiveZ_mono_nonneg r h0 le_rfl).1
  have hw0 : 0 ≤ omegaSeq r := omegaSeq_nonneg r
  have hw1 : omegaSeq r ≤ 1 := omegaSeq_le_one hr
  have hexp : Real.exp (-naiveZ r θ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  exact ⟨by nlinarith [Real.exp_pos (-naiveZ r θ)],
    by linarith [mul_nonneg hw0 (le_of_lt (Real.exp_pos (-naiveZ r θ)))]⟩

/-- For $r \ge 1$ and $\theta \in [0, 1]$, $1 - \omega_r \le f_r(\theta) \le 1 - \omega_{r+1}$. -/
theorem naiveF_bounds_on_Icc {r : ℕ} (hr : 1 ≤ r) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    1 - omegaSeq r ≤ naiveF r θ ∧ naiveF r θ ≤ 1 - omegaSeq (r + 1) := by
  have hz := naiveZ_mem_Icc hr h0 h1
  have hw : 0 ≤ omegaSeq r := omegaSeq_nonneg r
  rw [omegaSeq_succ hr]; unfold naiveF
  refine ⟨?_, ?_⟩
  · have hexp : Real.exp (-naiveZ r θ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left hexp hw]
  · have hexp : Real.exp (-omegaSeq r) ≤ Real.exp (-naiveZ r θ) :=
      Real.exp_le_exp.mpr (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left hexp hw]

/-- On $[0, \infty)$, $0 \le z'_r(\theta) \le 1$ for all $r$. -/
theorem naiveZPrime_mem_Icc (r : ℕ) {θ : ℝ} (h0 : 0 ≤ θ) :
    0 ≤ naiveZPrime r θ ∧ naiveZPrime r θ ≤ 1 := by
  induction r with
  | zero => simp [naiveZPrime]
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
      rw [naiveZPrime_succ hk1]; have hf := naiveF_mem_Icc hk1 h0
      exact ⟨mul_nonneg ih.1 hf.1, by nlinarith⟩

/-- For $r \ge 1$ and $\theta \ge 0$, $z'_{r+1}(\theta) \le z'_r(\theta)$. -/
theorem naiveZPrime_succ_le {r : ℕ} (hr : 1 ≤ r) {θ : ℝ} (h0 : 0 ≤ θ) :
    naiveZPrime (r + 1) θ ≤ naiveZPrime r θ := by
  rw [naiveZPrime_succ hr]
  exact mul_le_of_le_one_right (naiveZPrime_mem_Icc r h0).1 (naiveF_mem_Icc hr h0).2

/-- Lower-bound constant $c_1 = e - 1 \approx 1.718$ for the Naive Boston survival bounds. -/
noncomputable def naiveBoundC1 : ℝ := Real.exp 1 - 1

/-- Upper-bound constant $c_2 = \exp(1 + e^{-1}) \approx 2.927$ for the Naive Boston survival
bounds. -/
noncomputable def naiveBoundC2 : ℝ := Real.exp (1 + Real.exp (-1))

private theorem prod_one_sub_omegaSeq_ge {m : ℕ} (hm : 2 ≤ m) :
    naiveBoundC1 * omegaSeq m ≤ ∏ k ∈ Finset.Ico 2 (m + 1), (1 - omegaSeq k) := by
  induction m, hm using Nat.le_induction with
  | base =>
    rw [Finset.prod_Ico_succ_top le_rfl, Finset.Ico_self, Finset.prod_empty, one_mul,
      naiveBoundC1, omegaSeq_two]
    have : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    linarith
  | succ k hk ih =>
    rw [Finset.prod_Ico_succ_top (by omega : 2 ≤ k + 1)]
    have hpos : 0 ≤ 1 - omegaSeq (k + 1) := by
      have := omegaSeq_le_one (by omega : 1 ≤ k + 1); linarith
    have hstep1 := mul_le_mul_of_nonneg_right ih hpos
    have hstep2 : omegaSeq (k + 1) ≤ omegaSeq k * (1 - omegaSeq (k + 1)) := by
      rw [omegaSeq_succ (by omega : 1 ≤ k)]
      have hexp : omegaSeq k + 1 ≤ Real.exp (omegaSeq k) := Real.add_one_le_exp (omegaSeq k)
      have hmul := mul_le_mul_of_nonneg_left hexp
        (mul_nonneg (omegaSeq_nonneg k) (le_of_lt (Real.exp_pos (-omegaSeq k))))
      have hid : omegaSeq k * Real.exp (-omegaSeq k) * Real.exp (omegaSeq k) = omegaSeq k := by
        rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      linarith
    have hc1 : 0 ≤ naiveBoundC1 := by unfold naiveBoundC1; linarith [Real.add_one_le_exp (1 : ℝ)]
    nlinarith

private theorem prod_one_sub_omegaSeq_succ_le {r : ℕ} (hr : 2 ≤ r) :
    (∏ k ∈ Finset.Ico 2 r, (1 - omegaSeq (k + 1))) ≤ naiveBoundC2 * omegaSeq (r + 1) := by
  induction r, hr using Nat.le_induction with
  | base =>
    change (∏ k ∈ Finset.Ico 2 2, (1 - omegaSeq (k + 1))) ≤ naiveBoundC2 * omegaSeq 3
    rw [Finset.Ico_self, Finset.prod_empty, naiveBoundC2, omegaSeq_three]
    have : Real.exp (1 + Real.exp (-1)) * Real.exp (-1 - Real.exp (-1)) = 1 := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    linarith
  | succ k hk ih =>
    rw [Finset.prod_Ico_succ_top hk]
    have hpos : 0 ≤ 1 - omegaSeq (k + 1) := by
      have := omegaSeq_le_one (by omega : 1 ≤ k + 1); linarith
    have hstep1 := mul_le_mul_of_nonneg_right ih hpos
    have hstep2 : omegaSeq (k + 1) * (1 - omegaSeq (k + 1)) ≤ omegaSeq (k + 2) := by
      rw [omegaSeq_succ (by omega : 1 ≤ k + 1)]
      have hexp : 1 - omegaSeq (k + 1) ≤ Real.exp (-omegaSeq (k + 1)) := by
        linarith [Real.add_one_le_exp (-omegaSeq (k + 1))]
      exact mul_le_mul_of_nonneg_left hexp (omegaSeq_nonneg (k + 1))
    have hc2 : 0 ≤ naiveBoundC2 := le_of_lt (Real.exp_pos _)
    nlinarith

private theorem prod_Ico_le_prod_Ico {a b : ℕ} {f g : ℕ → ℝ}
    (hf : ∀ k ∈ Finset.Ico a b, 0 ≤ f k) (hfg : ∀ k ∈ Finset.Ico a b, f k ≤ g k) :
    (∏ k ∈ Finset.Ico a b, f k) ≤ ∏ k ∈ Finset.Ico a b, g k := by
  induction b with
  | zero => simp
  | succ k ih =>
    rcases le_or_gt a k with hak | hak
    · rw [Finset.prod_Ico_succ_top hak, Finset.prod_Ico_succ_top hak]
      have hmem : k ∈ Finset.Ico a (k + 1) := Finset.mem_Ico.mpr ⟨hak, by omega⟩
      have hsub : ∀ j ∈ Finset.Ico a k, j ∈ Finset.Ico a (k + 1) := fun j hj ↦
        Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hj).1, by have := (Finset.mem_Ico.mp hj).2; omega⟩
      have hih := ih (fun j hj ↦ hf j (hsub j hj)) (fun j hj ↦ hfg j (hsub j hj))
      have hf0 : 0 ≤ ∏ j ∈ Finset.Ico a k, f j :=
        Finset.prod_nonneg fun j hj ↦ hf j (hsub j hj)
      exact mul_le_mul hih (hfg k hmem) (hf k hmem) (le_trans hf0 hih)
    · simp [Finset.Ico_eq_empty_of_le (by omega : k + 1 ≤ a)]

/-- Two-sided bounds on $z'_r(\theta)$ for $r \ge 2$ and $\theta \in [0, 1]$:
$c_1 \omega_r (1 - e^{-\theta}) \le z'_r(\theta) \le c_2 \omega_r (1 - e^{-\theta})$. -/
theorem naiveZPrime_bounds {r : ℕ} (hr : 2 ≤ r) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    naiveBoundC1 * omegaSeq r * (1 - Real.exp (-θ)) ≤ naiveZPrime r θ ∧
      naiveZPrime r θ ≤ naiveBoundC2 * omegaSeq r * (1 - Real.exp (-θ)) := by
  have hsplit : naiveZPrime r θ =
      (1 - Real.exp (-θ)) * ∏ k ∈ Finset.Ico 2 r, naiveF k θ := by
    unfold naiveZPrime
    rw [← Finset.mul_prod_erase (Finset.Ico 1 r) (fun k ↦ naiveF k θ)
      (Finset.mem_Ico.mpr ⟨le_rfl, hr⟩)]
    have herase : (Finset.Ico 1 r).erase 1 = Finset.Ico 2 r := by
      ext k; simp only [Finset.mem_erase, Finset.mem_Ico]; omega
    rw [herase, naiveF_one_left]
  have hfactor : 0 ≤ 1 - Real.exp (-θ) := by
    have : Real.exp (-θ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith); linarith
  rw [hsplit]
  constructor
  · rcases eq_or_lt_of_le hr with rfl | hr3
    · simp only [Finset.Ico_self, Finset.prod_empty, mul_one, naiveBoundC1, omegaSeq_two]
      have h1 : Real.exp 1 * Real.exp (-1) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have h2 : 0 ≤ Real.exp (-1) := le_of_lt (Real.exp_pos _)
      nlinarith
    · obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
      have hm : 2 ≤ m := by omega
      have hprod_ge : (∏ k ∈ Finset.Ico 2 (m + 1), (1 - omegaSeq k)) ≤
          ∏ k ∈ Finset.Ico 2 (m + 1), naiveF k θ := by
        apply prod_Ico_le_prod_Ico
        · intro k hk
          have hk1 : 1 ≤ k := by rw [Finset.mem_Ico] at hk; omega
          linarith [omegaSeq_le_one hk1]
        · intro k hk
          exact (naiveF_bounds_on_Icc (by rw [Finset.mem_Ico] at hk; omega) h0 h1).1
      have h1_ge := prod_one_sub_omegaSeq_ge hm
      have hc1 : 0 ≤ naiveBoundC1 := by unfold naiveBoundC1; linarith [Real.add_one_le_exp (1 : ℝ)]
      have h2_ge := mul_le_mul_of_nonneg_left (omegaSeq_succ_le (by omega : 1 ≤ m)) hc1
      nlinarith
  · have hprod_le : (∏ k ∈ Finset.Ico 2 r, naiveF k θ) ≤
        ∏ k ∈ Finset.Ico 2 r, (1 - omegaSeq (k + 1)) := by
      apply prod_Ico_le_prod_Ico
      · intro k hk; exact (naiveF_mem_Icc (by rw [Finset.mem_Ico] at hk; omega) h0).1
      · intro k hk; exact (naiveF_bounds_on_Icc (by rw [Finset.mem_Ico] at hk; omega) h0 h1).2
    have h1_le := prod_one_sub_omegaSeq_succ_le hr
    have h2_le : naiveBoundC2 * omegaSeq (r + 1) ≤ naiveBoundC2 * omegaSeq r :=
      mul_le_mul_of_nonneg_left (omegaSeq_succ_le (by omega)) (le_of_lt (Real.exp_pos _))
    nlinarith

private theorem integral_one_sub_exp_neg (θ : ℝ) :
    (∫ φ in (0 : ℝ)..θ, (1 - Real.exp (-φ))) = θ + Real.exp (-θ) - 1 := by
  have hd : ∀ φ : ℝ, HasDerivAt (fun x : ℝ ↦ x + Real.exp (-x) - 1) (1 - Real.exp (-φ)) φ := by
    intro φ
    have h1 : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (Real.exp (-φ) * (-1)) φ :=
      HasDerivAt.exp (hasDerivAt_id' φ).neg
    have h2 := ((hasDerivAt_id' φ).add h1).sub_const 1
    have heq : 1 + Real.exp (-φ) * (-1) = 1 - Real.exp (-φ) := by ring
    rwa [heq] at h2
  have hint : IntervalIntegrable (fun φ : ℝ ↦ 1 - Real.exp (-φ)) volume 0 θ :=
    (continuous_const.sub (Real.continuous_exp.comp continuous_neg)).intervalIntegrable 0 θ
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun φ _ ↦ hd φ) hint]; simp

/-- Two-sided bounds on $z_r(\theta)$ for $r \ge 2$ and $\theta \in [0, 1]$:
$c_1 \omega_r (\theta + e^{-\theta} - 1) \le z_r(\theta) \le
c_2 \omega_r (\theta + e^{-\theta} - 1)$. -/
theorem naiveZ_bounds {r : ℕ} (hr : 2 ≤ r) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    naiveBoundC1 * omegaSeq r * (θ + Real.exp (-θ) - 1) ≤ naiveZ r θ ∧
      naiveZ r θ ≤ naiveBoundC2 * omegaSeq r * (θ + Real.exp (-θ) - 1) := by
  rw [naiveZ_eq_integral_naiveZPrime (by omega : 1 ≤ r) θ, ← integral_one_sub_exp_neg θ]
  have hint_base : IntervalIntegrable (fun φ : ℝ ↦ 1 - Real.exp (-φ)) volume 0 θ :=
    (continuous_const.sub (Real.continuous_exp.comp continuous_neg)).intervalIntegrable 0 θ
  have hint_z : IntervalIntegrable (naiveZPrime r) volume 0 θ :=
    (continuous_naiveZPrime r).intervalIntegrable 0 θ
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  exact ⟨intervalIntegral.integral_mono_on h0 (hint_base.const_mul _) hint_z
      fun φ hφ ↦ (naiveZPrime_bounds hr hφ.1 (le_trans hφ.2 h1)).1,
    intervalIntegral.integral_mono_on h0 hint_z (hint_base.const_mul _)
      fun φ hφ ↦ (naiveZPrime_bounds hr hφ.1 (le_trans hφ.2 h1)).2⟩

/-- The Naive Boston limiting probability $q_s(\theta) = z'_s(\theta) - z'_{s+1}(\theta)$ that an
agent at relative position $\theta$ is matched to his $s$-th preference. -/
noncomputable def naiveQ (s : ℕ) (θ : ℝ) : ℝ :=
  naiveZPrime s θ - naiveZPrime (s + 1) θ

/-- Product formula $q_s(\theta) = z'_s(\theta) \omega_s e^{-z_s(\theta)}$ for all $s \ge 1$. -/
theorem naiveQ_eq {s : ℕ} (hs : 1 ≤ s) (θ : ℝ) :
    naiveQ s θ = naiveZPrime s θ * omegaSeq s * Real.exp (-naiveZ s θ) := by
  rw [naiveQ, naiveZPrime_succ hs, naiveF]; ring

/-- Nonnegativity $0 \le q_s(\theta)$ for $s \ge 1$ and $\theta \ge 0$. -/
theorem naiveQ_nonneg {s : ℕ} (hs : 1 ≤ s) {θ : ℝ} (h0 : 0 ≤ θ) :
    0 ≤ naiveQ s θ := by
  rw [naiveQ_eq hs]
  exact mul_nonneg (mul_nonneg (naiveZPrime_mem_Icc s h0).1 (omegaSeq_nonneg s))
    (le_of_lt (Real.exp_pos _))

/-- Integral identity $\int_0^\theta q_s(\phi)\,d\phi = z_s(\theta) - z_{s+1}(\theta)$ for
$s \ge 1$. -/
theorem integral_naiveQ {s : ℕ} (hs : 1 ≤ s) (θ : ℝ) :
    (∫ φ in (0 : ℝ)..θ, naiveQ s φ) = naiveZ s θ - naiveZ (s + 1) θ := by
  unfold naiveQ
  rw [intervalIntegral.integral_sub ((continuous_naiveZPrime s).intervalIntegrable 0 θ)
    ((continuous_naiveZPrime (s + 1)).intervalIntegrable 0 θ),
    ← naiveZ_eq_integral_naiveZPrime hs,
    ← naiveZ_eq_integral_naiveZPrime (by omega : 1 ≤ s + 1)]

/-- As $r \to \infty$, $z'_r(\theta) \to 0$ for every $\theta \in [0, 1]$. -/
theorem tendsto_naiveZPrime_atTop {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    Tendsto (fun r : ℕ ↦ naiveZPrime r θ) atTop (nhds 0) := by
  have hzero : (0 : ℝ) = naiveBoundC2 * 0 * (1 - Real.exp (-θ)) := by ring
  rw [hzero]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by rw [← hzero]; exact tendsto_const_nhds)
    ((tendsto_omegaSeq_atTop.const_mul naiveBoundC2).mul_const (1 - Real.exp (-θ)))
  · exact Eventually.of_forall fun r ↦ (naiveZPrime_mem_Icc r h0).1
  · filter_upwards [eventually_ge_atTop 2] with r hr; exact (naiveZPrime_bounds hr h0 h1).2

/-- As $r \to \infty$, $z_r(\theta) \to 0$ for every $\theta \in [0, 1]$. -/
theorem tendsto_naiveZ_atTop {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    Tendsto (fun r : ℕ ↦ naiveZ r θ) atTop (nhds 0) := by
  have hzero : 0 = naiveBoundC2 * 0 * (θ + Real.exp (-θ) - 1) := by ring
  rw [hzero]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by rw [← hzero]; exact tendsto_const_nhds)
    ((tendsto_omegaSeq_atTop.const_mul naiveBoundC2).mul_const (θ + Real.exp (-θ) - 1))
  · filter_upwards [eventually_ge_atTop 1] with r hr; exact (naiveZ_mem_Icc hr h0 h1).1
  · filter_upwards [eventually_ge_atTop 2] with r hr; exact (naiveZ_bounds hr h0 h1).2

/-- The Naive Boston rank probabilities $q_s(\theta)$ sum to $1$:
$\sum_{s=1}^\infty q_s(\theta) = 1$ for all $\theta \in [0, 1]$. -/
theorem hasSum_naiveQ {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    HasSum (fun s : ℕ ↦ naiveQ (s + 1) θ) 1 :=
  hasSum_telescoping (fun r ↦ naiveZPrime_succ_le (by omega) h0)
    (tendsto_naiveZPrime_atTop h0 h1 |>.comp (tendsto_add_atTop_nat 1))
    (naiveZPrime_one_left θ)

/-- The `tsum` of the Naive Boston rank probabilities $\sum_{s=1}^\infty q_s(\theta)$ equals $1$
for all $\theta \in [0, 1]$. -/
theorem tsum_naiveQ {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    (∑' s : ℕ, naiveQ (s + 1) θ) = 1 :=
  (hasSum_naiveQ h0 h1).tsum_eq

/-- The integrated Naive Boston rank probabilities $\int_0^\theta q_s(\phi)\,d\phi$ sum to
$\theta$ for all $\theta \in [0, 1]$. -/
theorem hasSum_integral_naiveQ {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    HasSum (fun s : ℕ ↦ ∫ φ in (0 : ℝ)..θ, naiveQ (s + 1) φ) θ := by
  have hdec : ∀ r : ℕ, naiveZ (r + 2) θ ≤ naiveZ (r + 1) θ := fun r ↦ by
    rw [naiveZ_eq_integral_naiveZPrime (by omega) θ,
      naiveZ_eq_integral_naiveZPrime (by omega) θ]
    exact intervalIntegral.integral_mono_on h0
      ((continuous_naiveZPrime (r + 2)).intervalIntegrable 0 θ)
      ((continuous_naiveZPrime (r + 1)).intervalIntegrable 0 θ)
      (fun φ hφ ↦ naiveZPrime_succ_le (by omega) hφ.1)
  have h := hasSum_telescoping (f := fun r ↦ naiveZ (r + 1) θ) hdec
    (tendsto_naiveZ_atTop h0 h1 |>.comp (tendsto_add_atTop_nat 1))
    (naiveZ_one_left θ)
  exact h.congr_fun fun s ↦ integral_naiveQ (by omega : 1 ≤ s + 1) θ

/-! ### Part 2: Adaptive Boston limit functions $y_r, y'_r, g_r, q_s$ -/

/-- The Adaptive Boston limiting survival fraction $y_r(\theta)$ of agents with initial relative
position at most $\theta$ remaining at round $r$ (1-indexed, with $y_0(\theta) = 0$). -/
noncomputable def adaptiveY : ℕ → ℝ → ℝ
  | 0, _ => 0
  | 1, θ => θ
  | r + 2, θ =>
    adaptiveY (r + 1) θ -
      Real.exp (1 - ((r + 1 : ℕ) : ℝ)) *
        (1 - Real.exp (-Real.exp (((r + 1 : ℕ) : ℝ) - 1) * adaptiveY (r + 1) θ))

/-- At index $0$, `adaptiveY 0 θ = 0`. -/
@[simp] theorem adaptiveY_zero_left (θ : ℝ) : adaptiveY 0 θ = 0 := rfl

/-- At round $1$, $y_1(\theta) = \theta$. -/
@[simp] theorem adaptiveY_one_left (θ : ℝ) : adaptiveY 1 θ = θ := rfl

/-- Defining recursion
$y_{r+1}(\theta) = y_r(\theta) - e^{1-r} (1 - \exp(-e^{r-1} y_r(\theta)))$ for $r \ge 1$. -/
theorem adaptiveY_succ {r : ℕ} (hr : 1 ≤ r) (θ : ℝ) :
    adaptiveY (r + 1) θ =
      adaptiveY r θ -
        Real.exp (1 - (r : ℝ)) *
          (1 - Real.exp (-Real.exp ((r : ℝ) - 1) * adaptiveY r θ)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr; rfl

/-- At $\theta = 0$, $y_r(0) = 0$ for all $r$. -/
@[simp] theorem adaptiveY_zero_right (r : ℕ) : adaptiveY r 0 = 0 := by
  induction r with
  | zero => rfl
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk
    · rfl
    · rw [adaptiveY_succ (Nat.one_le_iff_ne_zero.mpr hk), ih]; simp

/-- At $\theta = 1$, $y_r(1) = e^{1-r}$ for all $r \ge 1$. -/
@[simp] theorem adaptiveY_one_right {r : ℕ} (hr : 1 ≤ r) :
    adaptiveY r 1 = Real.exp (1 - (r : ℝ)) := by
  induction r, hr using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [adaptiveY_succ hk, ih]
    have h1 : -Real.exp ((k : ℝ) - 1) * Real.exp (1 - (k : ℝ)) = -1 := by
      rw [neg_mul, ← Real.exp_add]; ring_nf; simp
    rw [h1]; push_cast
    have h2 : 1 - ((k : ℝ) + 1) = (1 - (k : ℝ)) + (-1) := by ring
    rw [h2, Real.exp_add]; ring

/-- The Adaptive Boston limiting conditional probability
$g_r(\theta) = 1 - \exp(-e^{r-1} y_r(\theta))$ that an agent at relative position $\theta$, if
present at round $r$, remains unmatched at round $r$. -/
noncomputable def adaptiveG (r : ℕ) (θ : ℝ) : ℝ :=
  1 - Real.exp (-Real.exp ((r : ℝ) - 1) * adaptiveY r θ)

/-- At $\theta = 0$, $g_r(0) = 0$ for all $r$. -/
@[simp] theorem adaptiveG_zero_right (r : ℕ) : adaptiveG r 0 = 0 := by simp [adaptiveG]

/-- At $\theta = 1$, $g_r(1) = 1 - e^{-1}$ for all $r \ge 1$. -/
@[simp] theorem adaptiveG_one_right {r : ℕ} (hr : 1 ≤ r) :
    adaptiveG r 1 = 1 - Real.exp (-1) := by
  unfold adaptiveG
  rw [adaptiveY_one_right hr, neg_mul, ← Real.exp_add]
  have heq : (r : ℝ) - 1 + (1 - (r : ℝ)) = 0 := by ring
  rw [heq, Real.exp_zero, Real.exp_neg]

/-- The Adaptive Boston limiting probability $y'_r(\theta) = \prod_{k=1}^{r-1} g_k(\theta)$ that
an agent at relative position $\theta$ is still present at the beginning of round $r$. -/
noncomputable def adaptiveYPrime (r : ℕ) (θ : ℝ) : ℝ :=
  ∏ k ∈ Finset.Ico 1 r, adaptiveG k θ

/-- At round $1$, $y'_1(\theta) = 1$. -/
@[simp] theorem adaptiveYPrime_one_left (θ : ℝ) : adaptiveYPrime 1 θ = 1 := by simp [adaptiveYPrime]

/-- Multiplicative recursion $y'_{r+1}(\theta) = y'_r(\theta) g_r(\theta)$ for $r \ge 1$. -/
theorem adaptiveYPrime_succ {r : ℕ} (hr : 1 ≤ r) (θ : ℝ) :
    adaptiveYPrime (r + 1) θ = adaptiveYPrime r θ * adaptiveG r θ := by
  simp [adaptiveYPrime, Finset.prod_Ico_succ_top hr]

/-- At $\theta = 1$, $y'_r(1) = (1 - e^{-1})^{r-1}$ for all $r \ge 1$. -/
@[simp] theorem adaptiveYPrime_one_right {r : ℕ} (hr : 1 ≤ r) :
    adaptiveYPrime r 1 = (1 - Real.exp (-1)) ^ (r - 1) := by
  induction r, hr using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [adaptiveYPrime_succ hk, ih, adaptiveG_one_right hk]
    have heq : k + 1 - 1 = (k - 1) + 1 := by omega
    rw [heq, pow_succ]

/-- The derivative of $y_r(\theta)$ with respect to $\theta$ is $y'_r(\theta)$ for all $r \ge 1$. -/
theorem hasDerivAt_adaptiveY {r : ℕ} (hr : 1 ≤ r) (θ : ℝ) :
    HasDerivAt (adaptiveY r) (adaptiveYPrime r θ) θ := by
  induction r, hr using Nat.le_induction generalizing θ with
  | base => rw [adaptiveYPrime_one_left]; exact hasDerivAt_id θ
  | succ k hk ih =>
    have hfun : adaptiveY (k + 1) = fun φ ↦
        adaptiveY k φ - Real.exp (1 - (k : ℝ)) *
          (1 - Real.exp (-Real.exp ((k : ℝ) - 1) * adaptiveY k φ)) := by
      ext φ; exact adaptiveY_succ hk φ
    rw [hfun, adaptiveYPrime_succ hk, adaptiveG]
    have h1 := ih θ
    have h2 := h1.const_mul (-Real.exp ((k : ℝ) - 1))
    have h3 := HasDerivAt.exp h2
    have h4 := ((hasDerivAt_const θ (1 : ℝ)).sub h3).const_mul (Real.exp (1 - (k : ℝ)))
    convert h1.sub h4 using 1
    have hexp : Real.exp (1 - (k : ℝ)) * Real.exp ((k : ℝ) - 1) = 1 := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    calc
      adaptiveYPrime k θ * (1 - Real.exp (-Real.exp ((k : ℝ) - 1) * adaptiveY k θ))
          = adaptiveYPrime k θ -
            (Real.exp (1 - (k : ℝ)) * Real.exp ((k : ℝ) - 1)) *
              Real.exp (-Real.exp ((k : ℝ) - 1) * adaptiveY k θ) * adaptiveYPrime k θ := by
            rw [hexp]; ring
      _ = adaptiveYPrime k θ -
            Real.exp (1 - (k : ℝ)) *
              (0 - Real.exp (-Real.exp ((k : ℝ) - 1) * adaptiveY k θ) *
                (-Real.exp ((k : ℝ) - 1) * adaptiveYPrime k θ)) := by ring

/-- The function $y_r$ is continuous for every $r$. -/
theorem continuous_adaptiveY (r : ℕ) : Continuous (adaptiveY r) := by
  induction r with
  | zero => exact continuous_const
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk
    · exact continuous_id
    · have hfun : adaptiveY (k + 1) = fun φ ↦
          adaptiveY k φ - Real.exp (1 - (k : ℝ)) *
            (1 - Real.exp (-Real.exp ((k : ℝ) - 1) * adaptiveY k φ)) := by
        ext φ; exact adaptiveY_succ (Nat.one_le_iff_ne_zero.mpr hk) φ
      rw [hfun]
      exact ih.sub (continuous_const.mul
        (continuous_const.sub (Real.continuous_exp.comp (continuous_const.mul ih))))

/-- The function $g_r$ is continuous for every $r$. -/
theorem continuous_adaptiveG (r : ℕ) : Continuous (adaptiveG r) := by
  unfold adaptiveG
  exact continuous_const.sub
    (Real.continuous_exp.comp (continuous_const.mul (continuous_adaptiveY r)))

/-- The function $y'_r$ is continuous for every $r$. -/
theorem continuous_adaptiveYPrime (r : ℕ) : Continuous (adaptiveYPrime r) := by
  induction r with
  | zero =>
    have h0 : adaptiveYPrime 0 = fun _ ↦ 1 := by ext; simp [adaptiveYPrime]
    rw [h0]; exact continuous_const
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk
    · have h1 : adaptiveYPrime 1 = fun _ ↦ 1 := by ext; simp
      rw [h1]; exact continuous_const
    · have hfun : adaptiveYPrime (k + 1) = fun θ ↦ adaptiveYPrime k θ * adaptiveG k θ := by
        ext θ; exact adaptiveYPrime_succ (Nat.one_le_iff_ne_zero.mpr hk) θ
      rw [hfun]; exact ih.mul (continuous_adaptiveG k)

/-- Integral representation $y_r(\theta) = \int_0^\theta y'_r(\phi)\,d\phi$ for all $r \ge 1$. -/
theorem adaptiveY_eq_integral_adaptiveYPrime {r : ℕ} (hr : 1 ≤ r) (θ : ℝ) :
    adaptiveY r θ = ∫ φ in (0 : ℝ)..θ, adaptiveYPrime r φ := by
  have hint : IntervalIntegrable (adaptiveYPrime r) volume 0 θ :=
    (continuous_adaptiveYPrime r).intervalIntegrable 0 θ
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun φ _ ↦ hasDerivAt_adaptiveY hr φ) hint, adaptiveY_zero_right, sub_zero]

/-- Monotonicity and nonnegativity of $y_r$ on $[0, \infty)$: for $0 \le \theta_1 \le \theta_2$,
$0 \le y_r(\theta_1) \le y_r(\theta_2)$. -/
theorem adaptiveY_mono_nonneg (r : ℕ) {θ₁ θ₂ : ℝ} (h0 : 0 ≤ θ₁) (h12 : θ₁ ≤ θ₂) :
    0 ≤ adaptiveY r θ₁ ∧ adaptiveY r θ₁ ≤ adaptiveY r θ₂ := by
  induction r with
  | zero => simp
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk
    · exact ⟨h0, h12⟩
    · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
      have hc : 0 ≤ Real.exp ((k : ℝ) - 1) := le_of_lt (Real.exp_pos _)
      have hα : 0 ≤ Real.exp (1 - (k : ℝ)) := le_of_lt (Real.exp_pos _)
      have hαc : Real.exp (1 - (k : ℝ)) * Real.exp ((k : ℝ) - 1) ≤ 1 := by
        rw [← Real.exp_add]; ring_nf; rw [Real.exp_zero]
      refine ⟨?_, ?_⟩
      · have h := mono_sub_one_sub_exp hc hα hαc le_rfl ih.1
        simpa [adaptiveY_succ hk1] using h
      · have h := mono_sub_one_sub_exp hc hα hαc ih.1 ih.2
        simpa [adaptiveY_succ hk1] using h

/-- On $[0, 1]$, $0 \le y_r(\theta) \le e^{1-r}$ for all $r \ge 1$. -/
theorem adaptiveY_mem_Icc {r : ℕ} (hr : 1 ≤ r) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    0 ≤ adaptiveY r θ ∧ adaptiveY r θ ≤ Real.exp (1 - (r : ℝ)) := by
  refine ⟨(adaptiveY_mono_nonneg r h0 h1).1, ?_⟩
  rw [← adaptiveY_one_right hr]; exact (adaptiveY_mono_nonneg r h0 h1).2

/-- On $[0, 1]$, $0 \le g_r(\theta) \le 1 - e^{-1}$ for all $r \ge 1$. -/
theorem adaptiveG_bounds_on_Icc {r : ℕ} (hr : 1 ≤ r) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    0 ≤ adaptiveG r θ ∧ adaptiveG r θ ≤ 1 - Real.exp (-1) := by
  have hy := adaptiveY_mem_Icc hr h0 h1
  have hc : 0 < Real.exp ((r : ℝ) - 1) := Real.exp_pos _
  unfold adaptiveG
  refine ⟨?_, ?_⟩
  · have : Real.exp (-Real.exp ((r : ℝ) - 1) * adaptiveY r θ) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) hy.1)
    linarith
  · rw [← adaptiveG_one_right hr]; unfold adaptiveG
    have hle : Real.exp (-Real.exp ((r : ℝ) - 1) * adaptiveY r 1) ≤
        Real.exp (-Real.exp ((r : ℝ) - 1) * adaptiveY r θ) := by
      apply Real.exp_le_exp.mpr; have := (adaptiveY_mono_nonneg r h0 h1).2; nlinarith
    linarith

/-- On $[0, 1]$, $0 \le y'_r(\theta) \le (1 - e^{-1})^{r-1}$ for all $r \ge 1$. -/
theorem adaptiveYPrime_bounds_on_Icc {r : ℕ} (hr : 1 ≤ r) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    0 ≤ adaptiveYPrime r θ ∧ adaptiveYPrime r θ ≤ (1 - Real.exp (-1)) ^ (r - 1) := by
  induction r, hr using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [adaptiveYPrime_succ hk]
    have hg := adaptiveG_bounds_on_Icc hk h0 h1
    have heq : k + 1 - 1 = (k - 1) + 1 := by omega
    rw [heq, pow_succ]
    exact ⟨mul_nonneg ih.1 hg.1, mul_le_mul ih.2 hg.2 hg.1
      (pow_nonneg (by linarith [Real.exp_le_one_iff.mpr (by norm_num : (-1 : ℝ) ≤ 0)]) _)⟩

/-- For $r \ge 1$ and $\theta \in [0, 1]$, $y'_{r+1}(\theta) \le y'_r(\theta)$. -/
theorem adaptiveYPrime_succ_le {r : ℕ} (hr : 1 ≤ r) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    adaptiveYPrime (r + 1) θ ≤ adaptiveYPrime r θ := by
  rw [adaptiveYPrime_succ hr]
  have hg := adaptiveG_bounds_on_Icc hr h0 h1
  exact mul_le_of_le_one_right (adaptiveYPrime_bounds_on_Icc hr h0 h1).1
    (by linarith [Real.exp_pos (-1)])

/-- For $r \ge 1$ and $\theta \in [0, 1]$, $y_{r+1}(\theta) \le y_r(\theta)$. -/
theorem adaptiveY_succ_le {r : ℕ} (hr : 1 ≤ r) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    adaptiveY (r + 1) θ ≤ adaptiveY r θ := by
  rw [adaptiveY_eq_integral_adaptiveYPrime (by omega) θ,
    adaptiveY_eq_integral_adaptiveYPrime hr θ]
  exact intervalIntegral.integral_mono_on h0
    ((continuous_adaptiveYPrime (r + 1)).intervalIntegrable 0 θ)
    ((continuous_adaptiveYPrime r).intervalIntegrable 0 θ)
    (fun φ hφ ↦ adaptiveYPrime_succ_le hr hφ.1 (le_trans hφ.2 h1))

/-- As $r \to \infty$, $y'_r(\theta) \to 0$ for every $\theta \in [0, 1]$. -/
theorem tendsto_adaptiveYPrime_atTop {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    Tendsto (fun r : ℕ ↦ adaptiveYPrime r θ) atTop (nhds 0) := by
  have hbase_nonneg : 0 ≤ 1 - Real.exp (-1) := by
    have : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num); linarith
  have hbase_lt_one : 1 - Real.exp (-1) < 1 := by linarith [Real.exp_pos (-1)]
  have hpow : Tendsto (fun r : ℕ ↦ (1 - Real.exp (-1)) ^ (r - 1)) atTop (nhds 0) := by
    have h1 := tendsto_pow_atTop_nhds_zero_of_lt_one hbase_nonneg hbase_lt_one
    have h2 : Tendsto (fun r : ℕ ↦ r - 1) atTop atTop :=
      Filter.tendsto_atTop_atTop_of_monotone (fun _ _ h ↦ Nat.sub_le_sub_right h 1)
        (fun b ↦ ⟨b + 1, by omega⟩)
    exact h1.comp h2
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpow
  · filter_upwards [eventually_ge_atTop 1] with r hr
    exact (adaptiveYPrime_bounds_on_Icc hr h0 h1).1
  · filter_upwards [eventually_ge_atTop 1] with r hr
    exact (adaptiveYPrime_bounds_on_Icc hr h0 h1).2

/-- As $r \to \infty$, $y_r(\theta) \to 0$ for every $\theta \in [0, 1]$. -/
theorem tendsto_adaptiveY_atTop {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    Tendsto (fun r : ℕ ↦ adaptiveY r θ) atTop (nhds 0) := by
  have hbase_lt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hexp : Tendsto (fun r : ℕ ↦ Real.exp (1 - (r : ℝ))) atTop (nhds 0) := by
    have hpow := (tendsto_pow_atTop_nhds_zero_of_lt_one (le_of_lt (Real.exp_pos (-1))) hbase_lt)
      |>.const_mul (Real.exp 1)
    rw [mul_zero] at hpow
    refine hpow.congr fun r ↦ ?_
    rw [← Real.exp_nat_mul, ← Real.exp_add]; ring_nf
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp
  · filter_upwards [eventually_ge_atTop 1] with r hr; exact (adaptiveY_mem_Icc hr h0 h1).1
  · filter_upwards [eventually_ge_atTop 1] with r hr; exact (adaptiveY_mem_Icc hr h0 h1).2

/-- The telescoping differences $y'_r(\theta) - y'_{r+1}(\theta)$ sum to $1$ for
$\theta \in [0, 1]$. -/
theorem hasSum_adaptiveYPrime_sub {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    HasSum (fun r : ℕ ↦ adaptiveYPrime (r + 1) θ - adaptiveYPrime (r + 2) θ) 1 :=
  hasSum_telescoping (fun r ↦ adaptiveYPrime_succ_le (by omega) h0 h1)
    (tendsto_adaptiveYPrime_atTop h0 h1 |>.comp (tendsto_add_atTop_nat 1))
    (adaptiveYPrime_one_left θ)

/-- The Adaptive Boston limiting probability
$q_s(\theta) = \sum_{r=1}^s u_{rs} (y'_r(\theta) - y'_{r+1}(\theta))$ that an agent at relative
position $\theta$ is matched to his $s$-th preference. -/
noncomputable def adaptiveQ (s : ℕ) (θ : ℝ) : ℝ :=
  ∑ r ∈ Finset.Icc 1 s, adaptiveU r s * (adaptiveYPrime r θ - adaptiveYPrime (r + 1) θ)

/-- Equivalent exponential representation
$q_s(\theta) = \sum_{r=1}^s u_{rs} y'_r(\theta) \exp(-e^{r-1} y_r(\theta))$. -/
theorem adaptiveQ_eq_sum_exp (s : ℕ) (θ : ℝ) :
    adaptiveQ s θ =
      ∑ r ∈ Finset.Icc 1 s,
        adaptiveU r s * adaptiveYPrime r θ *
          Real.exp (-Real.exp ((r : ℝ) - 1) * adaptiveY r θ) := by
  unfold adaptiveQ
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  rw [Finset.mem_Icc] at hr; rw [adaptiveYPrime_succ hr.1, adaptiveG]; ring

/-- Nonnegativity $0 \le q_s(\theta)$ for $\theta \in [0, 1]$. -/
theorem adaptiveQ_nonneg (s : ℕ) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    0 ≤ adaptiveQ s θ := by
  rw [adaptiveQ_eq_sum_exp]
  refine Finset.sum_nonneg fun r hr ↦ ?_
  rw [Finset.mem_Icc] at hr
  exact mul_nonneg (mul_nonneg (adaptiveU_nonneg r s) (adaptiveYPrime_bounds_on_Icc hr.1 h0 h1).1)
    (le_of_lt (Real.exp_pos _))

/-- The function `adaptiveQ s` is continuous for every $s$. -/
theorem continuous_adaptiveQ (s : ℕ) : Continuous (adaptiveQ s) := by
  unfold adaptiveQ
  exact continuous_sum_finset fun r _ ↦
    continuous_const.mul ((continuous_adaptiveYPrime r).sub (continuous_adaptiveYPrime (r + 1)))

/-- Integral identity
$\int_0^\theta q_s(\phi)\,d\phi = \sum_{r=1}^s u_{rs} (y_r(\theta) - y_{r+1}(\theta))$. -/
theorem integral_adaptiveQ (s : ℕ) (θ : ℝ) :
    (∫ φ in (0 : ℝ)..θ, adaptiveQ s φ) =
      ∑ r ∈ Finset.Icc 1 s, adaptiveU r s * (adaptiveY r θ - adaptiveY (r + 1) θ) := by
  unfold adaptiveQ
  rw [intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [Finset.mem_Icc] at hr
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub ((continuous_adaptiveYPrime r).intervalIntegrable 0 θ)
        ((continuous_adaptiveYPrime (r + 1)).intervalIntegrable 0 θ),
      ← adaptiveY_eq_integral_adaptiveYPrime hr.1,
      ← adaptiveY_eq_integral_adaptiveYPrime (by omega : 1 ≤ r + 1)]
  · intro r _
    exact (((continuous_adaptiveYPrime r).sub
      (continuous_adaptiveYPrime (r + 1))).const_mul _).intervalIntegrable 0 θ

private theorem sum_Icc_adaptiveU_eq_range (δ : ℕ → ℝ) (s S : ℕ) (hs : s < S) :
    (∑ r ∈ Finset.Icc 1 (s + 1), adaptiveU r (s + 1) * δ (r - 1)) =
      ∑ r ∈ Finset.range S, adaptiveU (r + 1) (s + 1) * δ r := by
  have h1 : ∀ m : ℕ, (∑ r ∈ Finset.Icc 1 m, adaptiveU r (s + 1) * δ (r - 1)) =
      ∑ r ∈ Finset.range m, adaptiveU (r + 1) (s + 1) * δ r := by
    intro m; induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1), Finset.sum_range_succ, ih,
        Nat.add_sub_cancel]
  rw [h1 (s + 1), ← Finset.sum_range_add_sum_Ico _ (by omega : s + 1 ≤ S)]
  have hzero : (∑ r ∈ Finset.Ico (s + 1) S, adaptiveU (r + 1) (s + 1) * δ r) = 0 := by
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    rw [Finset.mem_Ico] at hr
    rw [adaptiveU_of_lt (by omega : s + 1 < r + 1), zero_mul]
  rw [hzero, add_zero]

private theorem hasSum_weighted_adaptiveU {δ : ℕ → ℝ} {L : ℝ}
    (hδ_nonneg : ∀ r : ℕ, 0 ≤ δ r) (hδ_sum : HasSum δ L) :
    HasSum (fun s : ℕ ↦ ∑ r ∈ Finset.Icc 1 (s + 1), adaptiveU r (s + 1) * δ (r - 1)) L := by
  have hterm_nonneg :
      ∀ s : ℕ, 0 ≤ ∑ r ∈ Finset.Icc 1 (s + 1), adaptiveU r (s + 1) * δ (r - 1) :=
    fun s ↦ Finset.sum_nonneg fun r _ ↦ mul_nonneg (adaptiveU_nonneg r (s + 1)) (hδ_nonneg (r - 1))
  rw [hasSum_iff_tendsto_nat_of_nonneg hterm_nonneg]
  have hswap : ∀ S : ℕ,
      (∑ s ∈ Finset.range S, ∑ r ∈ Finset.Icc 1 (s + 1), adaptiveU r (s + 1) * δ (r - 1)) =
        ∑ r ∈ Finset.range S, δ r * (∑ s ∈ Finset.range S, adaptiveU (r + 1) (s + 1)) := by
    intro S
    calc
      (∑ s ∈ Finset.range S, ∑ r ∈ Finset.Icc 1 (s + 1), adaptiveU r (s + 1) * δ (r - 1))
          = ∑ s ∈ Finset.range S, ∑ r ∈ Finset.range S, adaptiveU (r + 1) (s + 1) * δ r :=
            Finset.sum_congr rfl fun s hs ↦
              sum_Icc_adaptiveU_eq_range δ s S (Finset.mem_range.mp hs)
      _ = ∑ r ∈ Finset.range S, ∑ s ∈ Finset.range S, adaptiveU (r + 1) (s + 1) * δ r :=
            Finset.sum_comm
      _ = ∑ r ∈ Finset.range S, δ r * (∑ s ∈ Finset.range S, adaptiveU (r + 1) (s + 1)) := by
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ ↦ mul_comm _ _
  simp_rw [hswap]
  have hU_le_one : ∀ r S : ℕ, (∑ s ∈ Finset.range S, adaptiveU (r + 1) (s + 1)) ≤ 1 :=
    fun r S ↦ sum_le_hasSum (Finset.range S) (fun s _ ↦ adaptiveU_nonneg (r + 1) (s + 1))
      (hasSum_adaptiveU (by omega : 1 ≤ r + 1))
  have hδ_tendsto : Tendsto (fun S : ℕ ↦ ∑ r ∈ Finset.range S, δ r) atTop (nhds L) :=
    (hasSum_iff_tendsto_nat_of_nonneg hδ_nonneg L).mp hδ_sum
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨R, hR⟩ := Metric.tendsto_atTop.mp hδ_tendsto (ε / 2) (half_pos hε)
  have hfin : Tendsto
      (fun S : ℕ ↦ ∑ r ∈ Finset.range R,
        δ r * (1 - ∑ s ∈ Finset.range S, adaptiveU (r + 1) (s + 1)))
      atTop (nhds (∑ r ∈ Finset.range R, δ r * (1 - 1))) := by
    clear hR
    induction R with
    | zero => simp
    | succ k ih =>
      simp_rw [Finset.sum_range_succ]
      have hUr : Tendsto (fun S : ℕ ↦ ∑ s ∈ Finset.range S, adaptiveU (k + 1) (s + 1))
          atTop (nhds 1) :=
        (hasSum_iff_tendsto_nat_of_nonneg (fun s ↦ adaptiveU_nonneg (k + 1) (s + 1)) 1).mp
          (hasSum_adaptiveU (by omega))
      exact ih.add ((tendsto_const_nhds.sub hUr).const_mul (δ k))
  simp only [sub_self, mul_zero, Finset.sum_const_zero] at hfin
  obtain ⟨S₀, hS₀⟩ := Metric.tendsto_atTop.mp hfin (ε / 2) (half_pos hε)
  refine ⟨max R S₀, fun S hS ↦ ?_⟩
  have hRS : R ≤ S := le_of_max_le_left hS
  have hS0S : S₀ ≤ S := le_of_max_le_right hS
  have h1 := hR R le_rfl; have h2 := hS₀ S hS0S
  rw [Real.dist_eq] at h1 h2 ⊢
  have hsum_R_le_L := sum_le_hasSum (Finset.range R) (fun r _ ↦ hδ_nonneg r) hδ_sum
  have hsum_S_le_L := sum_le_hasSum (Finset.range S) (fun r _ ↦ hδ_nonneg r) hδ_sum
  have hW_le_S :
      (∑ r ∈ Finset.range S, δ r * (∑ s ∈ Finset.range S, adaptiveU (r + 1) (s + 1))) ≤
        ∑ r ∈ Finset.range S, δ r :=
    Finset.sum_le_sum fun r _ ↦ mul_le_of_le_one_right (hδ_nonneg r) (hU_le_one r S)
  have hR_le_W :
      (∑ r ∈ Finset.range R, δ r * (∑ s ∈ Finset.range S, adaptiveU (r + 1) (s + 1))) ≤
        ∑ r ∈ Finset.range S, δ r * (∑ s ∈ Finset.range S, adaptiveU (r + 1) (s + 1)) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hRS) fun r _ _ ↦
      mul_nonneg (hδ_nonneg r) (Finset.sum_nonneg fun s _ ↦ adaptiveU_nonneg _ _)
  have hdiff_R :
      (∑ r ∈ Finset.range R, δ r) -
        (∑ r ∈ Finset.range R, δ r * (∑ s ∈ Finset.range S, adaptiveU (r + 1) (s + 1))) =
      ∑ r ∈ Finset.range R, δ r * (1 - ∑ s ∈ Finset.range S, adaptiveU (r + 1) (s + 1)) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun r _ ↦ by ring
  have hnonneg_diff :
      0 ≤ ∑ r ∈ Finset.range R, δ r * (1 - ∑ s ∈ Finset.range S, adaptiveU (r + 1) (s + 1)) :=
    Finset.sum_nonneg fun r _ ↦ mul_nonneg (hδ_nonneg r) (by linarith [hU_le_one r S])
  rw [sub_zero, abs_of_nonneg hnonneg_diff, ← hdiff_R] at h2
  rw [abs_of_nonpos (by linarith)] at h1 ⊢; linarith

/-- The Adaptive Boston limiting preference-rank probabilities $q_s(\theta)$ sum to $1$:
$\sum_{s=1}^\infty q_s(\theta) = 1$ for all $\theta \in [0, 1]$. -/
theorem hasSum_adaptiveQ {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    HasSum (fun s : ℕ ↦ adaptiveQ (s + 1) θ) 1 := by
  have h := hasSum_weighted_adaptiveU
    (fun r ↦ sub_nonneg.mpr (adaptiveYPrime_succ_le (by omega : 1 ≤ r + 1) h0 h1))
    (hasSum_adaptiveYPrime_sub h0 h1)
  refine h.congr_fun fun s ↦ ?_; unfold adaptiveQ
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  rw [Finset.mem_Icc] at hr
  have hr1 : r - 1 + 1 = r := by omega
  rw [hr1]

/-- For every $\theta \in [0, 1]$, `(∑' s : ℕ, adaptiveQ (s + 1) θ) = 1`. -/
theorem tsum_adaptiveQ {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    (∑' s : ℕ, adaptiveQ (s + 1) θ) = 1 :=
  (hasSum_adaptiveQ h0 h1).tsum_eq

/-- The integrated Adaptive Boston preference-rank probabilities $\int_0^\theta q_s(\phi)\,d\phi$
sum to $\theta$ for all $\theta \in [0, 1]$. -/
theorem hasSum_integral_adaptiveQ {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    HasSum (fun s : ℕ ↦ ∫ φ in (0 : ℝ)..θ, adaptiveQ (s + 1) φ) θ := by
  have hY_sub := hasSum_telescoping
    (fun r ↦ adaptiveY_succ_le (by omega : 1 ≤ r + 1) h0 h1)
    (tendsto_adaptiveY_atTop h0 h1 |>.comp (tendsto_add_atTop_nat 1))
    (adaptiveY_one_left θ)
  have h := hasSum_weighted_adaptiveU
    (fun r ↦ sub_nonneg.mpr (adaptiveY_succ_le (by omega : 1 ≤ r + 1) h0 h1)) hY_sub
  refine h.congr_fun fun s ↦ ?_; rw [integral_adaptiveQ (s + 1) θ]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  rw [Finset.mem_Icc] at hr
  have hr1 : r - 1 + 1 = r := by omega
  rw [hr1]

end Papers.arxiv_2205_15418
