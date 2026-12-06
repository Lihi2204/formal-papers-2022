module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
André Pedroso Kowacs, "Exponential Taylor Series", arXiv:2212.03171 (v5),
https://arxiv.org/abs/2212.03171. Original paper copyright (c) 2022 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.Combinatorics.Enumerative.Stirling
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Signed Stirling Number Series and Alternating-Sign Disproof (`arXiv:2212.03171v5`)

This module formalizes the infinite series identities involving signed Stirling numbers of the
first kind $s(j, k)$ obtained from powers of $\log(1 + u)$ at $u = 1$ and $u = -1 / 2$ in
`arXiv:2212.03171v5` (Example 3), including both the convergent identity at $u = 1$ and the
disproof of the alternating-sign variant written in the source preprint (`main.tex`, line 194).

## Main declarations

- `hasSum_alternating_signedStirlingFirst_div_two_pow_factorial`,
  `tsum_alternating_signedStirlingFirst_div_two_pow_factorial`,
  `hasSum_alternating_signedStirlingFirst_two_div_two_pow_factorial`,
  `tsum_alternating_signedStirlingFirst_two_div_two_pow_factorial`: convergence of
  $\sum_{m=0}^{\infty} \frac{(-1)^{m+k} s(m + k, k)}{2^{m+k} (m + k)!} =
  (-1)^k \frac{(\log 2)^k}{k!}$ for all $k \in \mathbb{N}$ and at $k = 2$.
- `tendsto_sum_signedStirlingFirst_div_factorial`,
  `tendsto_sum_signedStirlingFirst_two_div_factorial`: convergence of the ordered partial sums
  $\sum_{j=k}^{N} \frac{s(j, k)}{j!} \to \frac{(\log 2)^k}{k!}$ for all $k \in \mathbb{N}$ and
  at $k = 2$.
- `not_tendsto_alternating_signedStirlingFirst_div_factorial`: disproof showing that inserting
  $(-1)^j$ into $\sum_{j=k}^{\infty} \frac{s(j, k)}{j!}$ causes divergence for every $k \ge 1$.

## Source correspondence

- `main.tex` (`arXiv:2212.03171v5`):
  - Example 3, Stirling-number series (lines 190–196; line 194 for the $(-1)^j$ variant):
    `tendsto_sum_signedStirlingFirst_two_div_factorial`,
    `hasSum_alternating_signedStirlingFirst_two_div_two_pow_factorial`,
    `tsum_alternating_signedStirlingFirst_two_div_two_pow_factorial`,
    `tendsto_sum_signedStirlingFirst_div_factorial`,
    `hasSum_alternating_signedStirlingFirst_div_two_pow_factorial`,
    `tsum_alternating_signedStirlingFirst_div_two_pow_factorial`,
    `not_tendsto_alternating_signedStirlingFirst_div_factorial`.
-/

namespace Papers.arxiv_2212_03171

public section

open Filter Finset Function Set
open scoped Topology

noncomputable section

private def stirlingPoly (k N : ℕ) (u : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (N + 1), (Nat.signedStirlingFirst j k : ℝ) / (j.factorial : ℝ) * u ^ j

private lemma stirlingPoly_zero_left (N : ℕ) (u : ℝ) : stirlingPoly 0 N u = 1 := by
  rw [stirlingPoly, Finset.sum_range_succ']
  simp

private lemma stirlingPoly_succ_zero_eval (k N : ℕ) : stirlingPoly (k + 1) N 0 = 0 := by
  rw [stirlingPoly, Finset.sum_range_succ']
  simp

private lemma hasDerivAt_stirlingPoly_succ (k N : ℕ) (u : ℝ) :
    HasDerivAt (stirlingPoly (k + 1) (N + 1))
      (∑ j ∈ Finset.range (N + 1),
        ((Nat.signedStirlingFirst (j + 1) (k + 1) : ℝ) / (j.factorial : ℝ)) * u ^ j) u := by
  have hfun :
      stirlingPoly (k + 1) (N + 1) =
        fun v : ℝ ↦
          ∑ j ∈ Finset.range (N + 1),
            ((Nat.signedStirlingFirst (j + 1) (k + 1) : ℝ) / ((j + 1).factorial : ℝ)) *
              v ^ (j + 1) := by
    ext v
    rw [stirlingPoly, Finset.sum_range_succ']
    simp
  rw [hfun]
  refine HasDerivAt.fun_sum fun j _ ↦ ?_
  have hp := (hasDerivAt_pow (j + 1) u).const_mul
    ((Nat.signedStirlingFirst (j + 1) (k + 1) : ℝ) / ((j + 1).factorial : ℝ))
  refine hp.congr_deriv ?_
  rw [Nat.add_sub_cancel, Nat.factorial_succ]
  have hj1 : (((j + 1 : ℕ) : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
  have hj_fac : ((j.factorial : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  push_cast
  field_simp [hj1, hj_fac]

private lemma one_add_mul_deriv_stirlingPoly_succ (k N : ℕ) (u : ℝ) :
    (1 + u) * deriv (stirlingPoly (k + 1) (N + 1)) u =
      stirlingPoly k N u +
        ((Nat.signedStirlingFirst (N + 1) (k + 1) : ℝ) / (N.factorial : ℝ)) * u ^ (N + 1) := by
  rw [(hasDerivAt_stirlingPoly_succ k N u).deriv]
  set d := ∑ j ∈ Finset.range (N + 1),
    ((Nat.signedStirlingFirst (j + 1) (k + 1) : ℝ) / (j.factorial : ℝ)) * u ^ j
  have hd_split :
      d = stirlingPoly k N u -
        ∑ m ∈ Finset.range N,
          ((Nat.signedStirlingFirst (m + 1) (k + 1) : ℝ) / (m.factorial : ℝ)) * u ^ (m + 1) := by
    have hrec :
        d = ∑ j ∈ Finset.range (N + 1),
              ((Nat.signedStirlingFirst j k : ℝ) / (j.factorial : ℝ) * u ^ j -
                ((j : ℝ) * (Nat.signedStirlingFirst j (k + 1) : ℝ) / (j.factorial : ℝ)) *
                  u ^ j) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Nat.signedStirlingFirst_succ_succ]
      push_cast
      ring
    rw [hrec, Finset.sum_sub_distrib]
    congr 1
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, zero_div, add_zero]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Nat.factorial_succ]
    have hm1 : (((m + 1 : ℕ) : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    have hm_fac : ((m.factorial : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    push_cast
    field_simp [hm1, hm_fac]
  have hud_split :
      u * d =
        (∑ m ∈ Finset.range N,
          ((Nat.signedStirlingFirst (m + 1) (k + 1) : ℝ) / (m.factorial : ℝ)) * u ^ (m + 1)) +
        ((Nat.signedStirlingFirst (N + 1) (k + 1) : ℝ) / (N.factorial : ℝ)) * u ^ (N + 1) := by
    have hmul :
        u * d = ∑ m ∈ Finset.range (N + 1),
          ((Nat.signedStirlingFirst (m + 1) (k + 1) : ℝ) / (m.factorial : ℝ)) * u ^ (m + 1) := by
      dsimp [d]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [pow_succ]
      ring
    rw [hmul, Finset.sum_range_succ]
  calc
    (1 + u) * d = d + u * d := by ring
    _ = stirlingPoly k N u +
          ((Nat.signedStirlingFirst (N + 1) (k + 1) : ℝ) / (N.factorial : ℝ)) * u ^ (N + 1) := by
      rw [hud_split, hd_split]
      ring

private lemma stirlingFirst_le_factorial (n k : ℕ) : Nat.stirlingFirst n k ≤ n.factorial := by
  by_cases hnk : k ≤ n
  · rw [← Nat.sum_stirlingFirst n]
    exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (by omega))
  · rw [Nat.stirlingFirst_eq_zero_of_lt (by omega : n < k)]
    exact Nat.zero_le _

private lemma stirlingFirst_div_factorial_le_four_pow_div_sqrt {k n : ℕ} (hk : 1 ≤ k)
    (hn : 1 ≤ n) :
    (Nat.stirlingFirst n k : ℝ) / (n.factorial : ℝ) ≤ (4 : ℝ) ^ (k - 1) / Real.sqrt n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction m generalizing n with
  | zero =>
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [Nat.zero_add, Nat.sub_self, pow_zero, Nat.stirlingFirst_one_right, Nat.factorial_succ]
    have hr1 : (1 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le r)
    have hsqrt_pos : 0 < Real.sqrt ((r + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by linarith)
    have hsqrt_le : Real.sqrt ((r + 1 : ℕ) : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by
      have hge1 : 1 ≤ Real.sqrt ((r + 1 : ℕ) : ℝ) := by rwa [Real.one_le_sqrt]
      nlinarith [Real.mul_self_sqrt (by linarith : (0 : ℝ) ≤ ((r + 1 : ℕ) : ℝ))]
    have hr_fac : ((r.factorial : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
    have hsimp :
        ((r.factorial : ℕ) : ℝ) / (((r + 1) * r.factorial : ℕ) : ℝ) =
          1 / ((r + 1 : ℕ) : ℝ) := by
      push_cast
      field_simp [hr_fac]
    rw [hsimp]
    exact one_div_le_one_div_of_le hsqrt_pos hsqrt_le
  | succ m ihm =>
    have houter : ∀ r : ℕ, 1 ≤ r →
        (Nat.stirlingFirst r (m + 1) : ℝ) / (r.factorial : ℝ) ≤
          (4 : ℝ) ^ m / Real.sqrt r := fun r hr ↦ by
      simpa using ihm hr
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' hn
    induction t with
    | zero =>
      rw [Nat.zero_add, Nat.stirlingFirst_eq_zero_of_lt (by omega : 1 < m + 1 + 1)]
      simp only [Nat.cast_zero, zero_div]
      positivity
    | succ t iht =>
      have ht1 : 1 ≤ t + 1 := Nat.le_add_left 1 t
      have ih_inner := iht ht1
      have ih_outer := houter (t + 1) ht1
      simp only [Nat.add_sub_cancel] at ih_inner ⊢
      set N : ℕ := t + 1
      have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      have hN1_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N + 1)
      have hrec :
          (Nat.stirlingFirst (N + 1) (m + 1 + 1) : ℝ) / ((N + 1).factorial : ℝ) =
            ((N : ℝ) / ((N + 1 : ℕ) : ℝ)) *
              ((Nat.stirlingFirst N (m + 1 + 1) : ℝ) / (N.factorial : ℝ)) +
            (1 / ((N + 1 : ℕ) : ℝ)) *
              ((Nat.stirlingFirst N (m + 1) : ℝ) / (N.factorial : ℝ)) := by
        rw [Nat.stirlingFirst_succ_succ, Nat.factorial_succ]
        have hfac : ((N.factorial : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
        push_cast
        field_simp [hfac, hN1_pos.ne']
      have hsqrtN : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN_pos
      have hsqrtN1 : 0 < Real.sqrt ((N + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hN1_pos
      have hrad :
          (4 * (N : ℝ) + 1) / (((N + 1 : ℕ) : ℝ) * Real.sqrt N) ≤
            4 / Real.sqrt ((N + 1 : ℕ) : ℝ) := by
        rw [div_le_div_iff₀ (mul_pos hN1_pos hsqrtN) hsqrtN1]
        have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast ht1
        have hN1_cast : ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := by push_cast; ring
        have hsq_le :
            ((4 * (N : ℝ) + 1) * Real.sqrt ((N + 1 : ℕ) : ℝ)) ^ 2 ≤
              (4 * (((N + 1 : ℕ) : ℝ) * Real.sqrt N)) ^ 2 := by
          rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hN1_pos.le, Real.sq_sqrt hN_pos.le,
            hN1_cast]
          nlinarith
        exact le_of_sq_le_sq hsq_le (by positivity)
      have h4m : (0 : ℝ) ≤ (4 : ℝ) ^ m := by positivity
      calc
        (Nat.stirlingFirst (N + 1) (m + 1 + 1) : ℝ) / ((N + 1).factorial : ℝ)
            = ((N : ℝ) / ((N + 1 : ℕ) : ℝ)) *
                ((Nat.stirlingFirst N (m + 1 + 1) : ℝ) / (N.factorial : ℝ)) +
              (1 / ((N + 1 : ℕ) : ℝ)) *
                ((Nat.stirlingFirst N (m + 1) : ℝ) / (N.factorial : ℝ)) := hrec
        _ ≤ ((N : ℝ) / ((N + 1 : ℕ) : ℝ)) * ((4 : ℝ) ^ (m + 1) / Real.sqrt N) +
              (1 / ((N + 1 : ℕ) : ℝ)) * ((4 : ℝ) ^ m / Real.sqrt N) := by gcongr
        _ = (4 : ℝ) ^ m * ((4 * (N : ℝ) + 1) / (((N + 1 : ℕ) : ℝ) * Real.sqrt N)) := by
              rw [pow_succ]; ring
        _ ≤ (4 : ℝ) ^ m * (4 / Real.sqrt ((N + 1 : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_left hrad h4m
        _ = (4 : ℝ) ^ (m + 1) / Real.sqrt ((N + 1 : ℕ) : ℝ) := by rw [pow_succ]; ring

private lemma abs_signedStirlingFirst_eq (n k : ℕ) :
    |(Nat.signedStirlingFirst n k : ℝ)| = (Nat.stirlingFirst n k : ℝ) := by
  rw [Nat.signedStirlingFirst_def]
  push_cast
  rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (Nat.cast_nonneg _)]

private lemma hasDerivAt_log_pow_div_factorial (k : ℕ) {u : ℝ} (hu : 0 < 1 + u) :
    HasDerivAt (fun v : ℝ ↦ Real.log (1 + v) ^ (k + 1) / ((k + 1).factorial : ℝ))
      ((Real.log (1 + u) ^ k / (k.factorial : ℝ)) / (1 + u)) u := by
  have hlog : HasDerivAt (fun v : ℝ ↦ Real.log (1 + v)) ((1 + u)⁻¹) u := by
    simpa using ((hasDerivAt_id u).const_add (1 : ℝ)).log hu.ne'
  have hpow := (hlog.pow (k + 1)).div_const (((k + 1).factorial : ℝ))
  refine hpow.congr_deriv ?_
  rw [Nat.add_sub_cancel, Nat.factorial_succ]
  have hk1 : (((k + 1 : ℕ) : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  have hk_fac : ((k.factorial : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  push_cast
  field_simp [hk1, hk_fac, hu.ne']

private lemma stirlingPoly_error_integral_eq (k N : ℕ) {x : ℝ}
    (hx : ∀ u ∈ Set.uIcc (0 : ℝ) x, 0 < 1 + u) :
    stirlingPoly (k + 1) (N + 1) x - Real.log (1 + x) ^ (k + 1) / ((k + 1).factorial : ℝ) =
      (∫ u in (0 : ℝ)..x,
        (stirlingPoly k N u - Real.log (1 + u) ^ k / (k.factorial : ℝ)) / (1 + u)) +
      ((Nat.signedStirlingFirst (N + 1) (k + 1) : ℝ) / (N.factorial : ℝ)) *
        ∫ u in (0 : ℝ)..x, u ^ (N + 1) / (1 + u) := by
  let E : ℝ → ℝ := fun u ↦
    stirlingPoly (k + 1) (N + 1) u - Real.log (1 + u) ^ (k + 1) / ((k + 1).factorial : ℝ)
  let f₁ : ℝ → ℝ := fun u ↦
    (stirlingPoly k N u - Real.log (1 + u) ^ k / (k.factorial : ℝ)) / (1 + u)
  let f₂ : ℝ → ℝ := fun u ↦ u ^ (N + 1) / (1 + u)
  set c : ℝ := (Nat.signedStirlingFirst (N + 1) (k + 1) : ℝ) / (N.factorial : ℝ)
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) x, HasDerivAt E (f₁ u + c * f₂ u) u := by
    intro u hu
    have hu_pos : 0 < 1 + u := hx u hu
    have hp := hasDerivAt_stirlingPoly_succ k N u
    have hg := hasDerivAt_log_pow_div_factorial k hu_pos
    refine (hp.sub hg).congr_deriv ?_
    have hid := one_add_mul_deriv_stirlingPoly_succ k N u
    rw [hp.deriv] at hid
    have hp_val :
        (∑ j ∈ Finset.range (N + 1),
          ((Nat.signedStirlingFirst (j + 1) (k + 1) : ℝ) / (j.factorial : ℝ)) * u ^ j) =
          (stirlingPoly k N u + c * u ^ (N + 1)) / (1 + u) :=
      (eq_div_iff hu_pos.ne').2 (by rw [mul_comm, hid])
    rw [hp_val]
    dsimp [f₁, f₂]
    ring
  have hf₁_cont : ContinuousOn f₁ (Set.uIcc (0 : ℝ) x) := by
    have hnum : ContinuousOn
        (fun u : ℝ ↦ stirlingPoly k N u - Real.log (1 + u) ^ k / (k.factorial : ℝ))
        (Set.uIcc (0 : ℝ) x) := by
      refine ContinuousOn.sub ?_ ?_
      · refine ContinuousOn.congr (Continuous.continuousOn (by fun_prop : Continuous fun u : ℝ ↦
          ∑ j ∈ Finset.range (N + 1),
            (Nat.signedStirlingFirst j k : ℝ) / (j.factorial : ℝ) * u ^ j)) fun u _ ↦ ?_
        rw [stirlingPoly]
      · refine ContinuousOn.div_const (ContinuousOn.pow ?_ k) _
        exact ContinuousOn.log (by fun_prop) fun u hu ↦ (hx u hu).ne'
    exact hnum.div (by fun_prop) fun u hu ↦ (hx u hu).ne'
  have hf₂_cont : ContinuousOn f₂ (Set.uIcc (0 : ℝ) x) :=
    (Continuous.continuousOn (by fun_prop)).div (by fun_prop) fun u hu ↦ (hx u hu).ne'
  have hf₁_int : IntervalIntegrable f₁ MeasureTheory.volume 0 x := hf₁_cont.intervalIntegrable
  have hf₂_int : IntervalIntegrable f₂ MeasureTheory.volume 0 x := hf₂_cont.intervalIntegrable
  have hftc :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hf₁_int.add (hf₂_int.const_mul c))
  have hE0 : E 0 = 0 := by simp [E, stirlingPoly_succ_zero_eval]
  rw [hE0, sub_zero] at hftc
  dsimp [E] at hftc
  rw [← hftc, intervalIntegral.integral_add hf₁_int (hf₂_int.const_mul c),
    intervalIntegral.integral_const_mul]

private lemma tendstoUniformlyOn_of_shift_one {F : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {s : Set ℝ}
    (h : TendstoUniformlyOn (fun N ↦ F (N + 1)) g atTop s) :
    TendstoUniformlyOn F g atTop s := by
  rw [Metric.tendstoUniformlyOn_iff] at h ⊢
  intro ε hε
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (h ε hε)
  refine Filter.eventually_atTop.mpr ⟨M + 1, fun n hn x hx ↦ ?_⟩
  have hsub : n = (n - 1) + 1 := (Nat.sub_add_cancel (by omega : 1 ≤ n)).symm
  rw [hsub]
  exact hM (n - 1) (by omega) x hx

private lemma tendstoUniformlyOn_stirlingPoly_Icc_zero_one (k : ℕ) :
    TendstoUniformlyOn (stirlingPoly k)
      (fun x ↦ Real.log (1 + x) ^ k / (k.factorial : ℝ)) atTop (Set.Icc 0 1) := by
  induction k with
  | zero =>
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    exact Filter.Eventually.of_forall fun N x _ ↦ by simp [stirlingPoly_zero_left, hε]
  | succ k ih =>
    refine tendstoUniformlyOn_of_shift_one ?_
    rw [Metric.tendstoUniformlyOn_iff] at ih ⊢
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (ih (ε / 2) (half_pos hε))
    have hsqrt_tendsto :
        Tendsto (fun N : ℕ ↦ (4 : ℝ) ^ k / Real.sqrt ((N + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
      have hcast : Tendsto (fun N : ℕ ↦ ((N + 1 : ℕ) : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
      exact tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp hcast)
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hsqrt_tendsto (ε / 2) (half_pos hε)
    refine Filter.eventually_atTop.mpr ⟨max N₁ N₂, fun N hN x hx ↦ ?_⟩
    have hx_pos : ∀ u ∈ Set.uIcc (0 : ℝ) x, 0 < 1 + u := by
      intro u hu
      rw [Set.uIcc_of_le hx.1] at hu
      linarith [hu.1]
    rw [Real.dist_eq, abs_sub_comm, stirlingPoly_error_integral_eq k N hx_pos]
    have hb1 :
        |∫ u in (0 : ℝ)..x,
          (stirlingPoly k N u - Real.log (1 + u) ^ k / (k.factorial : ℝ)) / (1 + u)| ≤
          ε / 2 := by
      have hle : ∀ u ∈ Set.uIoc (0 : ℝ) x,
          ‖(stirlingPoly k N u - Real.log (1 + u) ^ k / (k.factorial : ℝ)) / (1 + u)‖ ≤
            ε / 2 := by
        intro u hu
        rw [Set.uIoc_of_le hx.1] at hu
        have hdist := hN₁ N (le_of_max_le_left hN) u ⟨hu.1.le, hu.2.trans hx.2⟩
        rw [Real.dist_eq, abs_sub_comm] at hdist
        rw [Real.norm_eq_abs, abs_div, abs_of_pos (by linarith [hu.1] : 0 < 1 + u)]
        exact (div_le_div_of_nonneg_left (abs_nonneg _) zero_lt_one
          (by linarith [hu.1])).trans (by linarith)
      have hint := intervalIntegral.norm_integral_le_of_norm_le_const hle
      rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hx.1] at hint
      exact hint.trans (mul_le_of_le_one_right (by positivity) hx.2)
    have hint_pow :
        |∫ u in (0 : ℝ)..x, u ^ (N + 1) / (1 + u)| ≤ 1 / ((N + 1 : ℕ) : ℝ) := by
      have hpow_int :
          ∫ u in (0 : ℝ)..x, u ^ (N + 1) = x ^ (N + 2) / ((N + 2 : ℕ) : ℝ) := by
        have hd : ∀ u ∈ Set.uIcc (0 : ℝ) x,
            HasDerivAt (fun v : ℝ ↦ v ^ (N + 2) / ((N + 2 : ℕ) : ℝ)) (u ^ (N + 1)) u := by
          intro u _
          have hp := (hasDerivAt_pow (N + 2) u).div_const (((N + 2 : ℕ) : ℝ))
          refine hp.congr_deriv ?_
          have hN2 : (((N + 2 : ℕ) : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hsub : N + 2 - 1 = N + 1 := by omega
          rw [hsub]
          field_simp [hN2]
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          ((Continuous.continuousOn (by fun_prop)).intervalIntegrable)]
        simp [zero_pow (by omega : N + 2 ≠ 0)]
      have hle : ∀ u ∈ Set.uIoc (0 : ℝ) x, ‖u ^ (N + 1) / (1 + u)‖ ≤ u ^ (N + 1) := by
        intro u hu
        rw [Set.uIoc_of_le hx.1] at hu
        have hu0 : 0 ≤ u := hu.1.le
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact (div_le_div_of_nonneg_left (pow_nonneg hu0 _) zero_lt_one
          (by linarith)).trans_eq (div_one _)
      have hg_int : IntervalIntegrable (fun u : ℝ ↦ u ^ (N + 1)) MeasureTheory.volume 0 x :=
        (by fun_prop : Continuous _).intervalIntegrable 0 x
      have hnorm_le := intervalIntegral.norm_integral_le_of_norm_le hx.1
        (Filter.Eventually.of_forall fun u hu ↦ hle u (by rwa [Set.uIoc_of_le hx.1])) hg_int
      rw [Real.norm_eq_abs, hpow_int] at hnorm_le
      refine hnorm_le.trans ?_
      have hxpow : x ^ (N + 2) ≤ 1 := pow_le_one₀ hx.1 hx.2
      have hN1_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
      have hN2_ge : ((N + 1 : ℕ) : ℝ) ≤ ((N + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega)
      calc
        x ^ (N + 2) / ((N + 2 : ℕ) : ℝ) ≤ 1 / ((N + 2 : ℕ) : ℝ) := by gcongr
        _ ≤ 1 / ((N + 1 : ℕ) : ℝ) := one_div_le_one_div_of_le hN1_pos hN2_ge
    have hb2 :
        |((Nat.signedStirlingFirst (N + 1) (k + 1) : ℝ) / (N.factorial : ℝ)) *
          ∫ u in (0 : ℝ)..x, u ^ (N + 1) / (1 + u)| < ε / 2 := by
      rw [abs_mul, abs_div, abs_signedStirlingFirst_eq,
        abs_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos N))]
      have hprod :
          ((Nat.stirlingFirst (N + 1) (k + 1) : ℝ) / (N.factorial : ℝ)) *
              |∫ u in (0 : ℝ)..x, u ^ (N + 1) / (1 + u)| ≤
            (Nat.stirlingFirst (N + 1) (k + 1) : ℝ) / ((N + 1).factorial : ℝ) := by
        have hmul_le :
            ((Nat.stirlingFirst (N + 1) (k + 1) : ℝ) / (N.factorial : ℝ)) *
                |∫ u in (0 : ℝ)..x, u ^ (N + 1) / (1 + u)| ≤
              ((Nat.stirlingFirst (N + 1) (k + 1) : ℝ) / (N.factorial : ℝ)) *
                (1 / ((N + 1 : ℕ) : ℝ)) := by gcongr
        refine hmul_le.trans_eq ?_
        have hfac : ((N.factorial : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
        have hN1 : (((N + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
        rw [Nat.factorial_succ]
        push_cast
        field_simp [hfac, hN1]
      have hstirl := stirlingFirst_div_factorial_le_four_pow_div_sqrt
        (Nat.le_add_left 1 k) (Nat.le_add_left 1 N)
      simp only [Nat.add_sub_cancel] at hstirl
      have hlt := hN₂ N (le_of_max_le_right hN)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
      linarith
    exact (abs_add_le _ _).trans_lt (by linarith)

private lemma tendstoUniformlyOn_stirlingPoly_Icc_neg_zero (k : ℕ) {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r < 1) :
    TendstoUniformlyOn (stirlingPoly k)
      (fun x ↦ Real.log (1 + x) ^ k / (k.factorial : ℝ)) atTop (Set.Icc (-r) 0) := by
  have h1mr : 0 < 1 - r := by linarith
  induction k with
  | zero =>
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    exact Filter.Eventually.of_forall fun N x _ ↦ by simp [stirlingPoly_zero_left, hε]
  | succ k ih =>
    refine tendstoUniformlyOn_of_shift_one ?_
    rw [Metric.tendstoUniformlyOn_iff] at ih ⊢
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp
      (ih ((ε / 2) * (1 - r)) (mul_pos (half_pos hε) h1mr))
    have hgeom :
        Tendsto (fun N : ℕ ↦ (((N + 1 : ℕ) : ℝ) * r ^ (N + 1)) / (1 - r)) atTop (𝓝 0) := by
      simpa using ((tendsto_self_mul_const_pow_of_lt_one hr0 hr1).comp
        (tendsto_add_atTop_nat 1)).div_const (1 - r)
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hgeom (ε / 2) (half_pos hε)
    refine Filter.eventually_atTop.mpr ⟨max N₁ N₂, fun N hN x hx ↦ ?_⟩
    have hx_pos : ∀ u ∈ Set.uIcc (0 : ℝ) x, 0 < 1 + u := by
      intro u hu
      rw [Set.uIcc_of_ge hx.2] at hu
      linarith [hu.1, hx.1]
    rw [Real.dist_eq, abs_sub_comm, stirlingPoly_error_integral_eq k N hx_pos]
    have hb1 :
        |∫ u in (0 : ℝ)..x,
          (stirlingPoly k N u - Real.log (1 + u) ^ k / (k.factorial : ℝ)) / (1 + u)| ≤
          ε / 2 := by
      have hle : ∀ u ∈ Set.uIoc (0 : ℝ) x,
          ‖(stirlingPoly k N u - Real.log (1 + u) ^ k / (k.factorial : ℝ)) / (1 + u)‖ ≤
            ε / 2 := by
        intro u hu
        rw [Set.uIoc_of_ge hx.2] at hu
        have huIcc : u ∈ Set.Icc (-r) 0 := ⟨hx.1.trans hu.1.le, hu.2⟩
        have hdist := hN₁ N (le_of_max_le_left hN) u huIcc
        rw [Real.dist_eq, abs_sub_comm] at hdist
        rw [Real.norm_eq_abs, abs_div, abs_of_pos (by linarith [huIcc.1] : 0 < 1 + u)]
        calc
          |stirlingPoly k N u - Real.log (1 + u) ^ k / (k.factorial : ℝ)| / (1 + u)
              ≤ ((ε / 2) * (1 - r)) / (1 - r) :=
            div_le_div₀ (by positivity) hdist.le h1mr (by linarith [huIcc.1])
          _ = ε / 2 := mul_div_cancel_right₀ (ε / 2) h1mr.ne'
      have hint := intervalIntegral.norm_integral_le_of_norm_le_const hle
      rw [Real.norm_eq_abs, sub_zero, abs_of_nonpos hx.2] at hint
      exact hint.trans (mul_le_of_le_one_right (by positivity) (by linarith [hx.1]))
    have hb2 :
        |((Nat.signedStirlingFirst (N + 1) (k + 1) : ℝ) / (N.factorial : ℝ)) *
          ∫ u in (0 : ℝ)..x, u ^ (N + 1) / (1 + u)| < ε / 2 := by
      have hc_le :
          |(Nat.signedStirlingFirst (N + 1) (k + 1) : ℝ) / (N.factorial : ℝ)| ≤
            ((N + 1 : ℕ) : ℝ) := by
        rw [abs_div, abs_signedStirlingFirst_eq,
          abs_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos N))]
        have hst : (Nat.stirlingFirst (N + 1) (k + 1) : ℝ) ≤ ((N + 1).factorial : ℝ) := by
          exact_mod_cast stirlingFirst_le_factorial (N + 1) (k + 1)
        have hfac : ((N.factorial : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
        calc
          (Nat.stirlingFirst (N + 1) (k + 1) : ℝ) / (N.factorial : ℝ)
              ≤ ((N + 1).factorial : ℝ) / (N.factorial : ℝ) := by gcongr
          _ = ((N + 1 : ℕ) : ℝ) := by
            rw [Nat.factorial_succ]
            push_cast
            field_simp [hfac]
      have hint_le : |∫ u in (0 : ℝ)..x, u ^ (N + 1) / (1 + u)| ≤ r ^ (N + 1) / (1 - r) := by
        have hle : ∀ u ∈ Set.uIoc (0 : ℝ) x, ‖u ^ (N + 1) / (1 + u)‖ ≤ r ^ (N + 1) / (1 - r) := by
          intro u hu
          rw [Set.uIoc_of_ge hx.2] at hu
          have hu_abs : |u| ≤ r := abs_le.mpr ⟨hx.1.trans hu.1.le, hu.2.trans hr0⟩
          rw [Real.norm_eq_abs, abs_div, abs_pow,
            abs_of_pos (by linarith [hx.1, hu.1] : 0 < 1 + u)]
          exact div_le_div₀ (pow_nonneg hr0 _) (pow_le_pow_left₀ (abs_nonneg u) hu_abs _)
            h1mr (by linarith [hx.1, hu.1])
        have hint := intervalIntegral.norm_integral_le_of_norm_le_const hle
        rw [Real.norm_eq_abs, sub_zero, abs_of_nonpos hx.2] at hint
        exact hint.trans (mul_le_of_le_one_right (by positivity) (by linarith [hx.1]))
      have hlt := hN₂ N (le_of_max_le_right hN)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
      rw [abs_mul]
      have hmul := mul_le_mul hc_le hint_le (abs_nonneg _) (by positivity)
      exact hmul.trans_lt (by simpa only [mul_div_assoc'] using hlt)
    exact (abs_add_le _ _).trans_lt (by linarith)

private lemma sum_range_succ_eq_sum_Icc_of_vanish {α : Type*} [AddCommMonoid α] {k N : ℕ}
    (hkN : k ≤ N) {f : ℕ → α} (hvanish : ∀ j < k, f j = 0) :
    ∑ j ∈ Finset.range (N + 1), f j = ∑ j ∈ Finset.Icc k N, f j := by
  have hunion : Finset.range (N + 1) = Finset.range k ∪ Finset.Icc k N := by
    ext j
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]
    omega
  have hdisj : Disjoint (Finset.range k) (Finset.Icc k N) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    simp only [Finset.mem_range, Finset.mem_Icc] at hj1 hj2
    omega
  rw [hunion, Finset.sum_union hdisj,
    Finset.sum_eq_zero fun j hj ↦ hvanish j (Finset.mem_range.mp hj), zero_add]

/-- For every $k \in \mathbb{N}$, the signed Stirling series
$\sum_{m=0}^{\infty} \frac{(-1)^{m+k} s(m + k, k)}{2^{m+k} (m + k)!}$ sums (`HasSum`) to
$(-1)^k \frac{(\log 2)^k}{k!}$. -/
theorem hasSum_alternating_signedStirlingFirst_div_two_pow_factorial (k : ℕ) :
    HasSum
      (fun m : ℕ ↦
        ((-1 : ℝ) ^ (m + k) * (Nat.signedStirlingFirst (m + k) k : ℝ)) /
          ((2 : ℝ) ^ (m + k) * ((m + k).factorial : ℝ)))
      ((-1 : ℝ) ^ k * Real.log 2 ^ k / (k.factorial : ℝ)) := by
  let g : ℕ → ℝ := fun j ↦
    ((-1 : ℝ) ^ j * (Nat.signedStirlingFirst j k : ℝ)) / ((2 : ℝ) ^ j * (j.factorial : ℝ))
  have hg_sum : Summable g := by
    refine Summable.of_norm_bounded
      (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)) fun j ↦ ?_
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_signedStirlingFirst_eq, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ j),
      abs_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos j))]
    have hst : (Nat.stirlingFirst j k : ℝ) ≤ (j.factorial : ℝ) := by
      exact_mod_cast stirlingFirst_le_factorial j k
    have hfac : ((j.factorial : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    calc
      (Nat.stirlingFirst j k : ℝ) / ((2 : ℝ) ^ j * (j.factorial : ℝ))
          ≤ (j.factorial : ℝ) / ((2 : ℝ) ^ j * (j.factorial : ℝ)) := by gcongr
      _ = (1 / 2 : ℝ) ^ j := by
        rw [one_div_pow]
        field_simp [hfac]
  have hpt := (tendstoUniformlyOn_stirlingPoly_Icc_neg_zero k
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).tendsto_at
    (by constructor <;> norm_num : (-1 / 2 : ℝ) ∈ Set.Icc (-(1 / 2 : ℝ)) 0)
  have hlim_eq :
      Real.log (1 + (-1 / 2 : ℝ)) ^ k / (k.factorial : ℝ) =
        (-1 : ℝ) ^ k * Real.log 2 ^ k / (k.factorial : ℝ) := by
    have hhalf : (1 : ℝ) + (-1 / 2 : ℝ) = (2 : ℝ)⁻¹ := by norm_num
    have hneg_log : -Real.log 2 = (-1 : ℝ) * Real.log 2 := by ring
    rw [hhalf, Real.log_inv, hneg_log, mul_pow]
  rw [hlim_eq] at hpt
  have hg_poly : ∀ N : ℕ, ∑ j ∈ Finset.range (N + 1), g j = stirlingPoly k N (-1 / 2) := by
    intro N
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp [g]
    rw [div_pow]
    ring
  have hg_tendsto_succ :
      Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.range (N + 1), g j) atTop
        (𝓝 ((-1 : ℝ) ^ k * Real.log 2 ^ k / (k.factorial : ℝ))) := by
    simpa only [hg_poly] using hpt
  have hg_hasSum : HasSum g ((-1 : ℝ) ^ k * Real.log 2 ^ k / (k.factorial : ℝ)) := by
    have ht := hg_sum.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    exact (tendsto_nhds_unique ht hg_tendsto_succ) ▸ hg_sum.hasSum
  rw [← hasSum_nat_add_iff' k] at hg_hasSum
  have hinit : ∑ j ∈ Finset.range k, g j = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      simp [g, Nat.signedStirlingFirst_eq_zero_of_lt (Finset.mem_range.mp hj)]
  simpa [g, hinit] using hg_hasSum

/-- `tsum` formulation of `hasSum_alternating_signedStirlingFirst_div_two_pow_factorial`. -/
theorem tsum_alternating_signedStirlingFirst_div_two_pow_factorial (k : ℕ) :
    (∑' m : ℕ,
      ((-1 : ℝ) ^ (m + k) * (Nat.signedStirlingFirst (m + k) k : ℝ)) /
        ((2 : ℝ) ^ (m + k) * ((m + k).factorial : ℝ))) =
      (-1 : ℝ) ^ k * Real.log 2 ^ k / (k.factorial : ℝ) :=
  (hasSum_alternating_signedStirlingFirst_div_two_pow_factorial k).tsum_eq

/-- Specialization of `hasSum_alternating_signedStirlingFirst_div_two_pow_factorial` at $k = 2$:
$\sum_{m=0}^{\infty} \frac{(-1)^{m+2} s(m + 2, 2)}{2^{m+2} (m + 2)!} = \frac{(\log 2)^2}{2}$. -/
theorem hasSum_alternating_signedStirlingFirst_two_div_two_pow_factorial :
    HasSum
      (fun m : ℕ ↦
        ((-1 : ℝ) ^ (m + 2) * (Nat.signedStirlingFirst (m + 2) 2 : ℝ)) /
          ((2 : ℝ) ^ (m + 2) * ((m + 2).factorial : ℝ)))
      (Real.log 2 ^ 2 / 2) := by
  simpa [Nat.factorial] using hasSum_alternating_signedStirlingFirst_div_two_pow_factorial 2

/-- `tsum` formulation of `hasSum_alternating_signedStirlingFirst_two_div_two_pow_factorial`. -/
theorem tsum_alternating_signedStirlingFirst_two_div_two_pow_factorial :
    (∑' m : ℕ,
      ((-1 : ℝ) ^ (m + 2) * (Nat.signedStirlingFirst (m + 2) 2 : ℝ)) /
        ((2 : ℝ) ^ (m + 2) * ((m + 2).factorial : ℝ))) =
      Real.log 2 ^ 2 / 2 :=
  hasSum_alternating_signedStirlingFirst_two_div_two_pow_factorial.tsum_eq

/-- For every $k \in \mathbb{N}$, the ordered partial sums
$\sum_{j=k}^{N} \frac{s(j, k)}{j!}$ converge as $N \to \infty$ to $\frac{(\log 2)^k}{k!}$. -/
theorem tendsto_sum_signedStirlingFirst_div_factorial (k : ℕ) :
    Tendsto
      (fun N : ℕ ↦ ∑ j ∈ Finset.Icc k N, (Nat.signedStirlingFirst j k : ℝ) / (j.factorial : ℝ))
      atTop (𝓝 (Real.log 2 ^ k / (k.factorial : ℝ))) := by
  have hpt := (tendstoUniformlyOn_stirlingPoly_Icc_zero_one k).tendsto_at
    (by norm_num : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1)
  have htwo : (1 : ℝ) + 1 = 2 := by norm_num
  rw [htwo] at hpt
  refine hpt.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop k] with N hkN
  rw [stirlingPoly]
  simp only [one_pow, mul_one]
  exact sum_range_succ_eq_sum_Icc_of_vanish hkN fun j hj ↦ by
    simp [Nat.signedStirlingFirst_eq_zero_of_lt hj]

/-- Specialization of `tendsto_sum_signedStirlingFirst_div_factorial` at $k = 2$:
$\lim_{N \to \infty} \sum_{j=2}^{N} \frac{s(j, 2)}{j!} = \frac{(\log 2)^2}{2}$. -/
theorem tendsto_sum_signedStirlingFirst_two_div_factorial :
    Tendsto
      (fun N : ℕ ↦ ∑ j ∈ Finset.Icc 2 N, (Nat.signedStirlingFirst j 2 : ℝ) / (j.factorial : ℝ))
      atTop (𝓝 (Real.log 2 ^ 2 / 2)) := by
  simpa [Nat.factorial] using tendsto_sum_signedStirlingFirst_div_factorial 2

private lemma neg_one_pow_mul_signedStirlingFirst_of_le {j k : ℕ} (hkj : k ≤ j) :
    (-1 : ℝ) ^ j * (Nat.signedStirlingFirst j k : ℝ) =
      (-1 : ℝ) ^ k * (Nat.stirlingFirst j k : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hkj
  rw [Nat.signedStirlingFirst_def, Nat.add_sub_cancel]
  push_cast
  have hpow : (-1 : ℝ) ^ (m + k) * (-1 : ℝ) ^ m = (-1 : ℝ) ^ k := by
    rw [pow_add, mul_right_comm, ← mul_pow]
    norm_num
  linear_combination (Nat.stirlingFirst (m + k) k : ℝ) * hpow

private lemma neg_one_pow_mul_signedStirlingFirst_div_factorial {j k : ℕ} (hkj : k ≤ j) :
    (-1 : ℝ) ^ k * (((-1 : ℝ) ^ j * (Nat.signedStirlingFirst j k : ℝ)) / (j.factorial : ℝ)) =
      (Nat.stirlingFirst j k : ℝ) / (j.factorial : ℝ) := by
  have hsq : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
  rw [neg_one_pow_mul_signedStirlingFirst_of_le hkj]
  linear_combination ((Nat.stirlingFirst j k : ℝ) / (j.factorial : ℝ)) * hsq

private lemma tendsto_sum_stirlingFirst_div_factorial_atTop {k : ℕ} (hk : 1 ≤ k) :
    Tendsto
      (fun N : ℕ ↦ ∑ j ∈ Finset.Icc k N, (Nat.stirlingFirst j k : ℝ) / (j.factorial : ℝ))
      atTop atTop := by
  rw [Filter.tendsto_atTop]
  intro B
  have hk_fac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  set M : ℝ := max 1 ((k.factorial : ℝ) * (|B| + 1))
  have hM_ge1 : 1 ≤ M := le_max_left _ _
  have hM_pos : 0 < M := by linarith
  set u : ℝ := 1 - Real.exp (-M)
  have hexp_pos : 0 < Real.exp (-M) := Real.exp_pos (-M)
  have hexp_lt1 : Real.exp (-M) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : u < 1 := by dsimp [u]; linarith
  have hpt := (tendstoUniformlyOn_stirlingPoly_Icc_neg_zero k hu0 hu1).tendsto_at
    (by constructor <;> linarith : -u ∈ Set.Icc (-u) 0)
  have hmul := hpt.const_mul ((-1 : ℝ) ^ k)
  have hlim :
      (-1 : ℝ) ^ k * (Real.log (1 + -u) ^ k / (k.factorial : ℝ)) =
        M ^ k / (k.factorial : ℝ) := by
    have h1mu : 1 + -u = Real.exp (-M) := by dsimp [u]; ring
    have hnegM : -M = (-1 : ℝ) * M := by ring
    have hsq : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
    rw [h1mu, Real.log_exp, hnegM, mul_pow, ← mul_div_assoc, ← mul_assoc, hsq, one_mul]
  rw [hlim] at hmul
  have hMk_ge : B + 1 / 2 < M ^ k / (k.factorial : ℝ) := by
    have hMk : M ≤ M ^ k := le_self_pow₀ hM_ge1 (by omega : k ≠ 0)
    have hdiv : |B| + 1 ≤ M ^ k / (k.factorial : ℝ) := by
      rw [le_div_iff₀ hk_fac_pos]
      have hM_bound : (k.factorial : ℝ) * (|B| + 1) ≤ M := le_max_right _ _
      linarith
    linarith [le_abs_self B]
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hmul (1 / 2) (by norm_num)
  refine Filter.eventually_atTop.mpr ⟨max k N₀, fun N hN ↦ ?_⟩
  have hkN : k ≤ N := le_of_max_le_left hN
  have hpoly_le :
      (-1 : ℝ) ^ k * stirlingPoly k N (-u) ≤
        ∑ j ∈ Finset.Icc k N, (Nat.stirlingFirst j k : ℝ) / (j.factorial : ℝ) := by
    rw [stirlingPoly,
      sum_range_succ_eq_sum_Icc_of_vanish hkN fun j hj ↦ by
        simp [Nat.signedStirlingFirst_eq_zero_of_lt hj],
      Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hkj : k ≤ j := (Finset.mem_Icc.mp hj).1
    have hnegu : (-u) ^ j = (-1 : ℝ) ^ j * u ^ j := neg_eq_neg_one_mul u ▸ mul_pow (-1) u j
    have hterm :
        (-1 : ℝ) ^ k * ((Nat.signedStirlingFirst j k : ℝ) / (j.factorial : ℝ) * (-u) ^ j) =
          ((Nat.stirlingFirst j k : ℝ) / (j.factorial : ℝ)) * u ^ j := by
      rw [hnegu, ← neg_one_pow_mul_signedStirlingFirst_div_factorial hkj]
      ring
    rw [hterm]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hu0 hu1.le)
  have hclose := hN₀ N (le_of_max_le_right hN)
  rw [Real.dist_eq] at hclose
  exact (by linarith [(abs_lt.mp hclose).1] : B ≤ (-1 : ℝ) ^ k * stirlingPoly k N (-u)).trans
    hpoly_le

/-- For every $k \ge 1$, inserting the alternating sign $(-1)^j$ into
$\sum_{j=k}^{\infty} \frac{s(j, k)}{j!}$ destroys convergence: the ordered partial sums
$\sum_{j=k}^{N} \frac{(-1)^j s(j, k)}{j!}$ admit no finite limit in $\mathbb{R}$, and the shifted
series $m \mapsto \frac{(-1)^{m+k} s(m + k, k)}{(m + k)!}$ is not summable. -/
theorem not_tendsto_alternating_signedStirlingFirst_div_factorial {k : ℕ} (hk : 1 ≤ k) :
    (¬ ∃ L : ℝ,
      Tendsto
        (fun N : ℕ ↦
          ∑ j ∈ Finset.Icc k N,
            ((-1 : ℝ) ^ j * (Nat.signedStirlingFirst j k : ℝ)) / (j.factorial : ℝ))
        atTop (𝓝 L)) ∧
    ¬ Summable
      (fun m : ℕ ↦
        ((-1 : ℝ) ^ (m + k) * (Nat.signedStirlingFirst (m + k) k : ℝ)) /
          (((m + k).factorial : ℝ))) := by
  have hnottendsto :
      ¬ ∃ L : ℝ,
        Tendsto
          (fun N : ℕ ↦
            ∑ j ∈ Finset.Icc k N,
              ((-1 : ℝ) ^ j * (Nat.signedStirlingFirst j k : ℝ)) / (j.factorial : ℝ))
          atTop (𝓝 L) := by
    rintro ⟨L, hL⟩
    have hmul := hL.const_mul ((-1 : ℝ) ^ k)
    have heq :
        (fun N : ℕ ↦
          (-1 : ℝ) ^ k *
            ∑ j ∈ Finset.Icc k N,
              ((-1 : ℝ) ^ j * (Nat.signedStirlingFirst j k : ℝ)) / (j.factorial : ℝ)) =
        fun N : ℕ ↦ ∑ j ∈ Finset.Icc k N, (Nat.stirlingFirst j k : ℝ) / (j.factorial : ℝ) := by
      ext N
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j hj ↦
        neg_one_pow_mul_signedStirlingFirst_div_factorial (Finset.mem_Icc.mp hj).1
    rw [heq] at hmul
    exact not_tendsto_nhds_of_tendsto_atTop
      (tendsto_sum_stirlingFirst_div_factorial_atTop hk) _ hmul
  refine ⟨hnottendsto, fun hsum ↦ hnottendsto ?_⟩
  refine ⟨∑' m : ℕ,
    ((-1 : ℝ) ^ (m + k) * (Nat.signedStirlingFirst (m + k) k : ℝ)) /
      (((m + k).factorial : ℝ)), ?_⟩
  have hshift : Tendsto (fun N : ℕ ↦ N + 1 - k) atTop atTop :=
    Filter.tendsto_atTop.mpr fun M ↦ Filter.eventually_atTop.mpr ⟨M + k, fun N hN ↦ by omega⟩
  refine (hsum.hasSum.tendsto_sum_nat.comp hshift).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop k] with N hkN
  dsimp [Function.comp]
  have hIco : Finset.Icc k N = Finset.Ico k (N + 1) := by ext; simp
  rw [hIco, Finset.sum_Ico_eq_sum_range]
  exact Finset.sum_congr rfl fun m _ ↦ by rw [add_comm k m]

end

end

end Papers.arxiv_2212_03171
