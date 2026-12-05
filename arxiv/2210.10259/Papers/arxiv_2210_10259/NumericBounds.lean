module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Enrico Celestino Colón, John Urschel, "Hamilton Powers of Eulerian Digraphs",
   arXiv:2210.10259, https://arxiv.org/abs/2210.10259, DOI: https://doi.org/10.37236/11905.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Convex.Deriv

/-!
# Numeric, Asymptotic, and Recursive Bounds for Hamilton Powers of Eulerian Digraphs

This module establishes the real-analytic, logarithmic, asymptotic, and recursive numeric
estimates used in the main dipath-decomposition and size-bound theorems for Eulerian digraphs:

1. **Acyclic size estimate helper**: monotonicity and endpoint evaluation of the convex quadratic
   giving `((k - 1)^2 / (k * √((k - 1).choose 2))) ≤ √2` for `k ≥ 3`.
2. **Small-`n` threshold (`n ≤ 6387`)**: proof that `n - 1 ≤ Nat.ceil (0.5 * √n * (logb 2 n)^2)`
   for every `2 ≤ n ≤ 6387`, combining elementary dyadic estimates on `[2, 15]` with a single
   second-derivative concavity proof on `[16, 6387]`.
3. **Asymptotic upper factor `colonUrschelFactor`**: explicit definition of the factor `f(n)`,
   proving under standard Lean axioms:
   - `colonUrschelFactor n ≤ (1 / 2) * (logb 2 n) ^ 2` for all `2 ≤ n`;
   - `colonUrschelFactor n ≤ 0.46 * (logb 2 n) ^ (1.9995 : ℝ)` for all `6388 ≤ n`;
   - `Tendsto (fun n : ℕ ↦ Real.log (colonUrschelFactor n) / Real.log (Real.logb 2 n)) atTop`
     `(nhds (Real.logb (3 / 2) 2))`, giving `f(n) = (log_2 n)^(log_{3/2} 2 + o(1))`;
   - recursion unrolling and contradiction for `n ≥ 6388` when a longest dipath satisfies
     `m₀ > colonUrschelFactor n * √n`.

## Main declarations

- `nat_sub_one_le_ceil_half_sqrt_logb_sq`
- `colonUrschelFactor`, `colonUrschelFactor_def`, `colonUrschelFactor_of_lt`,
  `colonUrschelFactor_of_ge`, `colonUrschelFactor_le_pt46`, `colonUrschelFactor_le_half_sq`,
  `quarter_rpow_le_colonUrschelFactor`, `colonUrschelFactor_pos`,
  `tendsto_log_colonUrschelFactor_div_log_logb`
- `acyclic_coeff_le_sqrt_two`
- `mul_sqrt_ge_1500_of_ge`, `recursion_step_lower_bound`, `recursion_unroll_lower_bound`,
  `contradiction_of_colonUrschelFactor_lt`

## Source correspondence

- `main.tex` (`arXiv:2210.10259`):
  -  (endpoint quadratic step, line 126): `acyclic_coeff_le_sqrt_two`.
  -  (small-`n` bound, factor `f(n)`, Inequalities
    and , and logarithm unrolling, lines 147–190):
    `nat_sub_one_le_ceil_half_sqrt_logb_sq`, `colonUrschelFactor`,
    `colonUrschelFactor_le_pt46`, `colonUrschelFactor_le_half_sq`,
    `tendsto_log_colonUrschelFactor_div_log_logb`, `mul_sqrt_ge_1500_of_ge`,
    `recursion_step_lower_bound`, `recursion_unroll_lower_bound`,
    `contradiction_of_colonUrschelFactor_lt`.

## Formalization Notes

None.
-/

public section

open Filter Topology

namespace Papers.arxiv_2210_10259

section Helpers

private lemma log_two_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

private lemma log_three_halves_pos : 0 < Real.log (3 / 2 : ℝ) := Real.log_pos (by norm_num)

private lemma logb_two_three_halves_gt_one_half : (1 / 2 : ℝ) < Real.logb (3 / 2) 2 := by
  rw [Real.logb, lt_div_iff₀ log_three_halves_pos]
  have h1 : (3 / 2 : ℝ) ^ (1 / 2 : ℝ) < 2 := by
    calc
      (3 / 2 : ℝ) ^ (1 / 2 : ℝ) = Real.sqrt (3 / 2) := (Real.sqrt_eq_rpow _).symm
      _ < Real.sqrt 4 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hlog : Real.log ((3 / 2 : ℝ) ^ (1 / 2 : ℝ)) < Real.log 2 :=
    Real.log_lt_log (by positivity) h1
  rwa [Real.log_rpow (by norm_num)] at hlog

private lemma log_two_pos_of_two_le {n : ℕ} (hn : 2 ≤ n) : 0 < Real.log (n : ℝ) :=
  Real.log_pos (by exact_mod_cast (by omega : 1 < n))

private lemma one_le_logb_two_of_two_le {n : ℕ} (hn : 2 ≤ n) : 1 ≤ Real.logb 2 (n : ℝ) := by
  rw [Real.logb, le_div_iff₀ log_two_pos, one_mul]
  exact Real.log_le_log (by norm_num) (by exact_mod_cast hn)

private lemma log_eleven_gt : 3.29 * Real.log 2 < Real.log 11 ∧
    2 * Real.log 2 + 2 * Real.log 5 - 2 * Real.log 3 - 1 / 99 ≤ Real.log 11 := by
  have h11 : (11 : ℝ) = (100 / 9 : ℝ) * (1 - 1 / 100)⁻¹⁻¹ := by norm_num
  have hpos : (0 : ℝ) < 99 / 100 := by norm_num
  have hlog_inv : -(1 / 99 : ℝ) ≤ Real.log (99 / 100 : ℝ) := by
    have h := Real.one_sub_inv_le_log_of_pos hpos
    linarith [show (1 - (99 / 100 : ℝ)⁻¹ : ℝ) = -(1 / 99 : ℝ) by norm_num]
  have hprod : Real.log (11 : ℝ) =
      2 * Real.log 2 + 2 * Real.log 5 - 2 * Real.log 3 + Real.log (99 / 100 : ℝ) := by
    have h11' : (11 : ℝ) = ((2 : ℝ) ^ 2 * (5 : ℝ) ^ 2 / (3 : ℝ) ^ 2) * (99 / 100 : ℝ) := by
      norm_num
    rw [h11', Real.log_mul (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast
    ring
  refine ⟨?_, by linarith⟩
  have h2 := Real.log_two_lt_d9
  have h2' := Real.log_two_gt_d9
  have h3 := Real.log_three_lt_d9
  have h5 := Real.log_five_gt_d9
  linarith

private lemma logb_two_6388_gt :
    (8 * Real.log 2 + 2 * Real.log 5 - 3 / 1597) / Real.log 2 ≤ Real.logb 2 6388 ∧
      (12.641 : ℝ) < Real.logb 2 6388 := by
  have h6388 : (6388 : ℝ) = (2 : ℝ) ^ 8 * (5 : ℝ) ^ 2 * (1597 / 1600 : ℝ) := by norm_num
  have hlog : Real.log (6388 : ℝ) =
      8 * Real.log 2 + 2 * Real.log 5 + Real.log (1597 / 1600 : ℝ) := by
    rw [h6388, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow, Real.log_pow]
    push_cast
    ring
  have hsub : -(3 / 1597 : ℝ) ≤ Real.log (1597 / 1600 : ℝ) := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 1597 / 1600)
    linarith [show (1 - (1597 / 1600 : ℝ)⁻¹ : ℝ) = -(3 / 1597 : ℝ) by norm_num]
  have h1 : 8 * Real.log 2 + 2 * Real.log 5 - 3 / 1597 ≤ Real.log 6388 := by linarith
  have hdiv : (8 * Real.log 2 + 2 * Real.log 5 - 3 / 1597) / Real.log 2 ≤ Real.logb 2 6388 := by
    rw [Real.logb]
    exact div_le_div_of_nonneg_right h1 log_two_pos.le
  refine ⟨hdiv, lt_of_lt_of_le ?_ hdiv⟩
  rw [lt_div_iff₀ log_two_pos]
  have h2_lo := Real.log_two_gt_d9
  have h2_hi := Real.log_two_lt_d9
  have h5_lo := Real.log_five_gt_d9
  linarith

end Helpers

section SmallNBound

private lemma nat_sub_one_le_ceil_of_sub_two_lt {n : ℕ} {A : ℝ} (hn : 1 ≤ n)
    (hlt : (n : ℝ) - 2 < A) : n - 1 ≤ Nat.ceil A := by
  by_contra h
  have hlt' : Nat.ceil A + 1 ≤ n - 1 := by omega
  have hle : (Nat.ceil A : ℝ) ≤ (n : ℝ) - 2 := by
    have h' : Nat.ceil A ≤ n - 2 := by omega
    have hn2 : (2 : ℕ) ≤ n := by omega
    calc
      (Nat.ceil A : ℝ) ≤ ((n - 2 : ℕ) : ℝ) := by exact_mod_cast h'
      _ = (n : ℝ) - 2 := by rw [Nat.cast_sub hn2]; norm_num
  exact not_lt_of_ge (Nat.le_ceil A |>.trans hle) hlt

private lemma small_two_pow_bound (n : ℕ) (hn2 : 2 ≤ n) (hn15 : n ≤ 15) :
    n - 1 ≤ Nat.ceil ((1 / 2 : ℝ) * Real.sqrt n * (Real.logb 2 n) ^ 2) := by
  have hpow : ∀ {m : ℕ} {a b : ℕ}, m ≤ n → (2 : ℝ) ^ a ≤ (m : ℝ) ^ b →
      (a : ℝ) / b ≤ Real.logb 2 n := by
    intro m a b hm h2
    rcases Nat.eq_zero_or_pos b with rfl | hpos
    · simp only [Nat.cast_zero, div_zero]
      exact zero_le_one.trans (one_le_logb_two_of_two_le hn2)
    have hbpos : (0 : ℝ) < b := by exact_mod_cast hpos
    have hm_nat : 0 < m := by
      rcases Nat.eq_zero_or_pos m with rfl | hm0
      · exfalso
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ a := one_le_pow₀ (by norm_num)
        have h0 : ((0 : ℕ) : ℝ) ^ b = 0 := by simp [hpos.ne']
        linarith
      · exact hm0
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm_nat
    have hle_mn : (m : ℝ) ≤ n := by exact_mod_cast hm
    have hlog2_m : (a : ℝ) / b ≤ Real.logb 2 m := by
      rw [div_le_iff₀ hbpos, Real.logb, div_mul_eq_mul_div, le_div_iff₀ log_two_pos]
      have hlog := Real.log_le_log (by positivity) h2
      rwa [Real.log_pow, Real.log_pow, mul_comm (b : ℝ)] at hlog
    exact hlog2_m.trans (Real.logb_le_logb_of_le (by norm_num) hm_pos hle_mn)
  have hsqrt : ∀ {m : ℕ} {r : ℝ}, 0 ≤ r → m ≤ n → r ^ 2 ≤ m → r ≤ Real.sqrt n := by
    intro m r hr hm hrs
    calc
      r = Real.sqrt (r ^ 2) := (Real.sqrt_sq hr).symm
      _ ≤ Real.sqrt n := Real.sqrt_le_sqrt (hrs.trans (by exact_mod_cast hm))
  by_cases h2 : n = 2
  · subst h2
    refine nat_sub_one_le_ceil_of_sub_two_lt (by omega) ?_
    rw [show ((2 : ℕ) : ℝ) = 2 by norm_num, Real.logb_self_eq_one (by norm_num)]
    have hsq : 0 < Real.sqrt 2 := by positivity
    linarith
  by_cases h3 : n = 3
  · subst h3
    refine nat_sub_one_le_ceil_of_sub_two_lt (by omega) ?_
    have hl : (3 : ℝ) / 2 ≤ Real.logb 2 (3 : ℕ) :=
      hpow le_rfl (by norm_num : (2 : ℝ) ^ 3 ≤ (3 : ℕ) ^ 2)
    have hs : (1.7 : ℝ) ≤ Real.sqrt (3 : ℕ) := hsqrt (by norm_num) le_rfl (by norm_num)
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num) (Real.sqrt_nonneg (3 : ℕ))]
  by_cases h4 : n = 4
  · subst h4
    refine nat_sub_one_le_ceil_of_sub_two_lt (by omega) ?_
    have hl : Real.logb 2 (4 : ℕ) = 2 := by
      rw [show ((4 : ℕ) : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow]
      simp
    have hs : Real.sqrt (4 : ℕ) = 2 := by
      rw [show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hl, hs]
    norm_num
  by_cases h6 : n ≤ 6
  · have hn5 : 5 ≤ n := by omega
    refine nat_sub_one_le_ceil_of_sub_two_lt (by omega) ?_
    have hl : (9 : ℝ) / 4 ≤ Real.logb 2 n :=
      hpow hn5 (by norm_num : (2 : ℝ) ^ 9 ≤ (5 : ℕ) ^ 4)
    have hs : (2.2 : ℝ) ≤ Real.sqrt n := hsqrt (by norm_num) hn5 (by norm_num)
    have hn_le : (n : ℝ) ≤ 6 := by exact_mod_cast h6
    nlinarith
  by_cases h7 : n = 7
  · subst h7
    refine nat_sub_one_le_ceil_of_sub_two_lt (by omega) ?_
    have hl : (5 : ℝ) / 2 ≤ Real.logb 2 (7 : ℕ) :=
      hpow le_rfl (by norm_num : (2 : ℝ) ^ 5 ≤ (7 : ℕ) ^ 2)
    have hs : (2.6 : ℝ) ≤ Real.sqrt (7 : ℕ) := hsqrt (by norm_num) le_rfl (by norm_num)
    nlinarith
  by_cases h11 : n ≤ 11
  · have hn8 : 8 ≤ n := by omega
    refine nat_sub_one_le_ceil_of_sub_two_lt (by omega) ?_
    have hl : (3 : ℝ) ≤ Real.logb 2 n := by
      simpa using hpow hn8 (by norm_num : (2 : ℝ) ^ 3 ≤ (8 : ℕ) ^ 1)
    have hs : (2.8 : ℝ) ≤ Real.sqrt n := hsqrt (by norm_num) hn8 (by norm_num)
    have hn_le : (n : ℝ) ≤ 11 := by exact_mod_cast h11
    nlinarith
  · have hn12 : 12 ≤ n := by omega
    refine nat_sub_one_le_ceil_of_sub_two_lt (by omega) ?_
    have hl : (7 : ℝ) / 2 ≤ Real.logb 2 n :=
      hpow hn12 (by norm_num : (2 : ℝ) ^ 7 ≤ (12 : ℕ) ^ 2)
    have hs : (3.4 : ℝ) ≤ Real.sqrt n := hsqrt (by norm_num) hn12 (by norm_num)
    have hn_le : (n : ℝ) ≤ 15 := by exact_mod_cast hn15
    nlinarith

private noncomputable def smallGapFn (t : ℝ) : ℝ :=
  2 * (Real.logb 2 t) ^ 2 - t + 2 * t⁻¹

private lemma smallGapFn_eq_log (t : ℝ) :
    smallGapFn t = (2 / (Real.log 2) ^ 2) * (Real.log t) ^ 2 - t + 2 * t⁻¹ := by
  simp only [smallGapFn, Real.logb]
  ring

private lemma smallGapFn_concaveOn :
    ConcaveOn ℝ (Set.Icc (4 : ℝ) (79.92 : ℝ)) smallGapFn := by
  have hc_pos : 0 < Real.log 2 := log_two_pos
  have hc_ne : Real.log 2 ≠ 0 := hc_pos.ne'
  let A : ℝ := 2 / (Real.log 2) ^ 2
  let f₁ : ℝ → ℝ := fun t ↦ A * (2 * Real.log t * t⁻¹) - 1 - 2 * (t ^ 2)⁻¹
  let f₂ : ℝ → ℝ := fun t ↦ A * (2 * (1 - Real.log t) * (t ^ 2)⁻¹) + 4 * (t ^ 3)⁻¹
  have hd1_pos : ∀ {t : ℝ}, 0 < t → HasDerivAt smallGapFn (f₁ t) t := by
    intro t ht_pos
    have ht0 : t ≠ 0 := ht_pos.ne'
    have hlog := (Real.hasDerivAt_log ht0).pow 2
    have hid := hasDerivAt_id t
    have hinv := hasDerivAt_inv ht0
    have hfull := ((hlog.const_mul A).sub hid).add (hinv.const_mul 2)
    have hfull' : HasDerivAt smallGapFn
        (A * (2 * Real.log t ^ (2 - 1) * t⁻¹) - 1 + 2 * -(t ^ 2)⁻¹) t := by
      refine hfull.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)
      simp only [Pi.add_apply, Pi.sub_apply, Pi.pow_apply, id_eq, smallGapFn_eq_log y, A]
    refine hfull'.congr_deriv ?_
    simp only [f₁]
    ring
  have hd2 : ∀ {t : ℝ}, 0 < t → HasDerivAt f₁ (f₂ t) t := by
    intro t ht_pos
    have ht0 : t ≠ 0 := ht_pos.ne'
    have hlog_inv : HasDerivAt (fun y ↦ Real.log y * y⁻¹) ((1 - Real.log t) * (t ^ 2)⁻¹) t := by
      have h := (Real.hasDerivAt_log ht0).mul (hasDerivAt_inv ht0)
      refine h.congr_deriv ?_
      field_simp
      ring
    have hinv2 : HasDerivAt (fun y ↦ (y ^ 2)⁻¹) (-2 * (t ^ 3)⁻¹) t := by
      have hpow : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * t) t := by
        simpa using (hasDerivAt_pow 2 t)
      have h := hpow.inv (pow_ne_zero 2 ht0)
      refine h.congr_deriv ?_
      field_simp
    have hpart1 : HasDerivAt (fun y ↦ A * (2 * Real.log y * y⁻¹) - 1)
        (A * (2 * ((1 - Real.log t) * (t ^ 2)⁻¹))) t := by
      have h2 := hlog_inv.const_mul 2
      have hA := h2.const_mul A
      have hsub := hA.sub_const 1
      refine hsub.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)
      ring
    have hfull := hpart1.sub (hinv2.const_mul 2)
    refine hfull.congr_deriv ?_
    simp only [f₂]
    ring
  refine concaveOn_of_deriv2_nonpos' (convex_Icc _ _) ?_ ?_ ?_
  · exact fun t ht ↦ (hd1_pos (by linarith [ht.1] : 0 < t)).differentiableAt.differentiableWithinAt
  · intro t ht
    have ht_pos : 0 < t := by linarith [ht.1]
    have h_deriv1 : deriv smallGapFn =ᶠ[𝓝 t] f₁ := by
      filter_upwards [IsOpen.mem_nhds isOpen_Ioi ht_pos] with y hy
      exact (hd1_pos hy).deriv
    exact ((hd2 ht_pos).congr_of_eventuallyEq h_deriv1).differentiableAt.differentiableWithinAt
  · intro t ht
    have ht4 : (4 : ℝ) ≤ t := ht.1
    have ht_pos : 0 < t := by linarith
    have h_deriv1 : deriv smallGapFn =ᶠ[𝓝 t] f₁ := by
      filter_upwards [IsOpen.mem_nhds isOpen_Ioi ht_pos] with y hy
      exact (hd1_pos hy).deriv
    have h_deriv2 : (deriv^[2] smallGapFn) t = f₂ t := by
      change deriv (deriv smallGapFn) t = f₂ t
      rw [h_deriv1.deriv_eq, (hd2 ht_pos).deriv]
    rw [h_deriv2]
    have hlog4 : 1.386 ≤ Real.log t := by
      have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
      have hl4 : 1.386 ≤ Real.log 4 := by
        rw [h4, Real.log_pow]
        push_cast
        linarith [Real.log_two_gt_d9]
      exact hl4.trans (Real.log_le_log (by norm_num) ht4)
    have hlog2_sq : (Real.log 2) ^ 2 ≤ (0.7 : ℝ) ^ 2 := by
      have hlo : 0 ≤ Real.log 2 := log_two_pos.le
      have hhi : Real.log 2 ≤ 0.7 := by linarith [Real.log_two_lt_d9]
      nlinarith
    have hA_ge : (4.08 : ℝ) ≤ A := by
      rw [show A = 2 / (Real.log 2) ^ 2 from rfl, le_div_iff₀ (sq_pos_of_pos hc_pos)]
      nlinarith
    have h1_neg : 1 - Real.log t ≤ -0.386 := by linarith
    have hnum_le : A * (2 * (1 - Real.log t)) ≤ -3.14 := by nlinarith
    have ht2_pos : 0 < t ^ 2 := pow_pos ht_pos 2
    have hf2_eq : f₂ t = (A * (2 * (1 - Real.log t)) + 4 * t⁻¹) * (t ^ 2)⁻¹ := by
      simp only [f₂]
      field_simp
    rw [hf2_eq]
    have hinv_le : t⁻¹ ≤ 1 / 4 := (inv_anti₀ (by norm_num) ht4).trans_eq (by norm_num)
    have hbracket : A * (2 * (1 - Real.log t)) + 4 * t⁻¹ ≤ 0 := by linarith
    exact mul_nonpos_of_nonpos_of_nonneg hbracket (inv_nonneg.mpr ht2_pos.le)

private lemma smallGapFn_four_gt : 0 < smallGapFn 4 := by
  have hl : Real.logb 2 4 = 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow]
    simp
  rw [smallGapFn, hl]
  norm_num

private lemma smallGapFn_endpoint_gt : 0 < smallGapFn 79.92 := by
  have hlog : Real.log (79.92 : ℝ) =
      4 * Real.log 2 + Real.log 5 + Real.log (999 / 1000 : ℝ) := by
    have h7992 : (79.92 : ℝ) = (2 : ℝ) ^ 4 * 5 * (999 / 1000 : ℝ) := by norm_num
    rw [h7992, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow]
    push_cast
    ring
  have hsub : -(1 / 999 : ℝ) ≤ Real.log (999 / 1000 : ℝ) := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 999 / 1000)
    linarith [show (1 - (999 / 1000 : ℝ)⁻¹ : ℝ) = -(1 / 999 : ℝ) by norm_num]
  have h2_lo := Real.log_two_gt_d9
  have h2_hi := Real.log_two_lt_d9
  have h5_lo := Real.log_five_gt_d9
  have hlogb_gt : (6.32048 : ℝ) < Real.logb 2 79.92 := by
    rw [Real.logb, lt_div_iff₀ log_two_pos, hlog]
    linarith
  have hsq : (6.32048 : ℝ) ^ 2 < (Real.logb 2 79.92) ^ 2 := by nlinarith
  rw [smallGapFn]
  linarith [show (2 * (6.32048 : ℝ) ^ 2 - 79.92 + 2 * (79.92 : ℝ)⁻¹ : ℝ) > 0 by norm_num]

/-- For every `2 ≤ n ≤ 6387`, `n - 1 ≤ Nat.ceil ((1 / 2) * √n * (logb 2 n) ^ 2)`. -/
theorem nat_sub_one_le_ceil_half_sqrt_logb_sq {n : ℕ} (hn2 : 2 ≤ n) (hn6387 : n ≤ 6387) :
    n - 1 ≤ Nat.ceil ((1 / 2 : ℝ) * Real.sqrt n * (Real.logb 2 n) ^ 2) := by
  by_cases hn15 : n ≤ 15
  · exact small_two_pow_bound n hn2 hn15
  · have hn16 : 16 ≤ n := by omega
    let t : ℝ := Real.sqrt n
    have ht_lo : (4 : ℝ) ≤ t := by
      have h4 : (4 : ℝ) = Real.sqrt (4 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      rw [h4]
      exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 4 ^ 2 ≤ n))
    have ht_hi : t ≤ 79.92 := by
      have h7992 : Real.sqrt (79.92 ^ 2) = 79.92 := Real.sqrt_sq (by norm_num)
      refine (Real.sqrt_le_sqrt ?_).trans_eq h7992
      have : (n : ℝ) ≤ 6387 := by exact_mod_cast hn6387
      linarith
    have ht_pos : 0 < t := by linarith
    have hconc := smallGapFn_concaveOn
    have ha_mem : (4 : ℝ) ∈ Set.Icc (4 : ℝ) (79.92 : ℝ) := by norm_num
    have hb_mem : (79.92 : ℝ) ∈ Set.Icc (4 : ℝ) (79.92 : ℝ) := by norm_num
    let d : ℝ := 79.92 - 4
    have hd_pos : 0 < d := by norm_num
    let a : ℝ := (79.92 - t) / d
    let b : ℝ := (t - 4) / d
    have ha0 : 0 ≤ a := div_nonneg (by linarith) hd_pos.le
    have hb0 : 0 ≤ b := div_nonneg (by linarith) hd_pos.le
    have hab : a + b = 1 := by simp only [a, b, d]; field_simp; ring
    have ht_comb : a * 4 + b * 79.92 = t := by simp only [a, b, d]; field_simp; ring
    have hgap_pos : 0 < smallGapFn t := by
      have hineq := hconc.2 ha_mem hb_mem ha0 hb0 hab
      simp only [smul_eq_mul, ht_comb] at hineq
      have h4 := smallGapFn_four_gt
      have h79 := smallGapFn_endpoint_gt
      have hcomb_pos : 0 < a * smallGapFn 4 + b * smallGapFn 79.92 := by
        rcases eq_or_lt_of_le ha0 with ha_eq | ha_pos
        · have hb1 : b = 1 := by linarith
          rw [← ha_eq, hb1, zero_mul, one_mul, zero_add]
          exact h79
        · have h1 : 0 < a * smallGapFn 4 := mul_pos ha_pos h4
          have h2 : 0 ≤ b * smallGapFn 79.92 := mul_nonneg hb0 h79.le
          linarith
      exact hcomb_pos.trans_le hineq
    have hgap_mul : 0 < t * smallGapFn t := mul_pos ht_pos hgap_pos
    have hsq : t ^ 2 = n := Real.sq_sqrt (Nat.cast_nonneg n)
    have hlogb_sq : Real.logb 2 (n : ℝ) = 2 * Real.logb 2 t := by
      have ht2 : (n : ℝ) = t ^ 2 := hsq.symm
      rw [ht2, Real.logb_pow]
      norm_num
    have heq : t * smallGapFn t = (1 / 2 : ℝ) * Real.sqrt n * (Real.logb 2 n) ^ 2 - (n - 2) := by
      rw [smallGapFn, hlogb_sq]
      change t * (2 * Real.logb 2 t ^ 2 - t + 2 * t⁻¹) =
        (1 / 2 : ℝ) * t * (2 * Real.logb 2 t) ^ 2 - (n - 2)
      calc
        t * (2 * (Real.logb 2 t) ^ 2 - t + 2 * t⁻¹)
            = 2 * t * (Real.logb 2 t) ^ 2 - t ^ 2 + 2 * (t * t⁻¹) := by ring
        _ = (1 / 2 : ℝ) * t * (2 * Real.logb 2 t) ^ 2 - n + 2 := by
            rw [mul_inv_cancel₀ ht_pos.ne', hsq]
            ring
        _ = (1 / 2 : ℝ) * t * (2 * Real.logb 2 t) ^ 2 - (n - 2) := by ring
    rw [heq, sub_pos] at hgap_mul
    exact nat_sub_one_le_ceil_of_sub_two_lt (by omega) hgap_mul

end SmallNBound

section AsymptoticFactor

/-- The explicit upper-bound factor `colonUrschelFactor n`: equals `(1 / 2) * (log_2 n)^2` for
`n < 6388`, and for `n ≥ 6388` equals `max ((1 / 4) * (log_2 n)^(log_{3/2} 2))`
`(2^((log_2(5/2) + log_{3/2}(3/11 * log_2 n) + 11/12) / (1 - 11/(6 * log_2 n))))`. -/
noncomputable def colonUrschelFactor (n : ℕ) : ℝ :=
  if n < 6388 then (1 / 2 : ℝ) * (Real.logb 2 n) ^ 2
  else
    let L : ℝ := Real.logb 2 n
    max ((1 / 4 : ℝ) * L ^ (Real.logb (3 / 2) 2))
      ((2 : ℝ) ^ ((Real.logb 2 (5 / 2) + Real.logb (3 / 2) ((3 / 11 : ℝ) * L) + 11 / 12) /
        (1 - 11 / (6 * L))))

/-- Definitional unfolding of `colonUrschelFactor`. -/
lemma colonUrschelFactor_def (n : ℕ) :
    colonUrschelFactor n =
      if n < 6388 then (1 / 2 : ℝ) * (Real.logb 2 n) ^ 2
      else
        let L : ℝ := Real.logb 2 n
        max ((1 / 4 : ℝ) * L ^ (Real.logb (3 / 2) 2))
          ((2 : ℝ) ^ ((Real.logb 2 (5 / 2) + Real.logb (3 / 2) ((3 / 11 : ℝ) * L) + 11 / 12) /
            (1 - 11 / (6 * L)))) := by rfl

/-- Evaluation of `colonUrschelFactor n` in the small regime `n < 6388`. -/
lemma colonUrschelFactor_of_lt {n : ℕ} (hn : n < 6388) :
    colonUrschelFactor n = (1 / 2 : ℝ) * (Real.logb 2 n) ^ 2 := by
  rw [colonUrschelFactor_def]
  split_ifs
  rfl

/-- Evaluation of `colonUrschelFactor n` in the asymptotic regime `6388 ≤ n`. -/
lemma colonUrschelFactor_of_ge {n : ℕ} (hn : 6388 ≤ n) :
    colonUrschelFactor n =
      max ((1 / 4 : ℝ) * (Real.logb 2 n) ^ (Real.logb (3 / 2) 2))
        ((2 : ℝ) ^ ((Real.logb 2 (5 / 2) +
          Real.logb (3 / 2) ((3 / 11 : ℝ) * Real.logb 2 n) + 11 / 12) /
          (1 - 11 / (6 * Real.logb 2 n)))) := by
  rw [colonUrschelFactor_def]
  split_ifs
  · omega
  · rfl

private lemma num_eq_c_add {L : ℝ} (hL : 0 < L) :
    Real.logb 2 (5 / 2) + Real.logb (3 / 2) ((3 / 11 : ℝ) * L) + 11 / 12 =
      (Real.logb 2 (5 / 2) - Real.logb (3 / 2) (11 / 3) + 11 / 12) +
        Real.logb (3 / 2) 2 * Real.logb 2 L := by
  have hmul : (3 / 11 : ℝ) * L = L / (11 / 3) := by ring
  rw [hmul, Real.logb_div hL.ne' (by norm_num)]
  have hchain : Real.logb (3 / 2) L = Real.logb (3 / 2) 2 * Real.logb 2 L := by
    simp only [Real.logb]
    field_simp [log_two_pos.ne', log_three_halves_pos.ne']
  rw [hchain]
  ring

private lemma logb_two_ratio_antitone_margin :
    let hfun : ℝ → ℝ := fun x ↦ (Real.logb 2 0.46 + 1.9995 * Real.logb 2 x) / x
    AntitoneOn hfun (Set.Ici (12.64 : ℝ)) := by
  intro hfun
  have hcont : ContinuousOn hfun (Set.Ici (12.64 : ℝ)) := by
    refine ContinuousOn.div ?_ continuousOn_id fun x hx ↦
      (by linarith [Set.mem_Ici.mp hx] : 0 < x).ne'
    exact continuousOn_const.add ((continuousOn_const).mul
      ((Real.continuousOn_log.mono fun x hx ↦
        (by linarith [Set.mem_Ici.mp hx] : 0 < x).ne').div_const _))
  refine antitoneOn_of_deriv_nonpos (convex_Ici _) hcont ?_ ?_
  · exact fun x hx ↦
      (((hasDerivAt_const x (Real.logb 2 0.46)).add
        (((Real.hasDerivAt_log
          (by linarith [show (12.64 : ℝ) ≤ x from interior_subset hx] : 0 < x).ne').div_const
          _).const_mul 1.9995)).div (hasDerivAt_id x)
        (by linarith [show (12.64 : ℝ) ≤ x from interior_subset hx] : 0 < x).ne'
      ).differentiableAt.differentiableWithinAt
  · intro x hx
    have hx_gt : (12.64 : ℝ) < x := by simpa [interior_Ici] using hx
    have hx_pos : 0 < x := by linarith
    have hderiv : HasDerivAt hfun
        ((1.9995 / Real.log 2 - (Real.logb 2 0.46 + 1.9995 * Real.logb 2 x)) / x ^ 2) x := by
      have hlog : HasDerivAt (fun y ↦ Real.logb 2 y) (1 / (x * Real.log 2)) x := by
        refine ((Real.hasDerivAt_log hx_pos.ne').div_const (Real.log 2)).congr_deriv ?_
        field_simp [hx_pos.ne', log_two_pos.ne']
      have hnum := (hasDerivAt_const x (Real.logb 2 0.46)).add (hlog.const_mul 1.9995)
      have hq := hnum.div (hasDerivAt_id x) hx_pos.ne'
      refine hq.congr_deriv ?_
      simp only [id_eq, Pi.add_apply]
      have hne : x * Real.log 2 ≠ 0 := mul_ne_zero hx_pos.ne' log_two_pos.ne'
      field_simp [hx_pos.ne', log_two_pos.ne']
      ring
    rw [hderiv.deriv]
    have hlogb_1264 : (3.65 : ℝ) ≤ Real.logb 2 x := by
      have h1264_le : (12.64 : ℝ) ≤ x := hx_gt.le
      have hp : (2 : ℝ) ^ (73 : ℕ) ≤ (12.64 : ℝ) ^ (20 : ℕ) := by norm_num
      have hlog_ge : (3.65 : ℝ) ≤ Real.logb 2 12.64 := by
        rw [Real.logb, le_div_iff₀ log_two_pos]
        have hl := Real.log_le_log (by positivity) hp
        rw [Real.log_pow, Real.log_pow] at hl
        push_cast at hl
        linarith
      exact hlog_ge.trans (Real.logb_le_logb_of_le (by norm_num) (by norm_num) h1264_le)
    have hlogb_046 : -(1.121 : ℝ) ≤ Real.logb 2 0.46 := by
      have h046 : (0.46 : ℝ) = ((3 : ℝ) ^ 2 / ((2 : ℝ) ^ 2 * 5)) * (46 / 45 : ℝ) := by norm_num
      have hlog46 : Real.log (0.46 : ℝ) =
          2 * Real.log 3 - 2 * Real.log 2 - Real.log 5 + Real.log (46 / 45 : ℝ) := by
        rw [h046, Real.log_mul (by norm_num) (by norm_num),
          Real.log_div (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
          Real.log_pow, Real.log_pow]
        push_cast
        ring
      have h46_lo : (1 / 46 : ℝ) ≤ Real.log (46 / 45 : ℝ) := by
        have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 46 / 45)
        linarith [show (1 - (46 / 45 : ℝ)⁻¹ : ℝ) = 1 / 46 by norm_num]
      rw [Real.logb, le_div_iff₀ log_two_pos, hlog46]
      have h2_lo := Real.log_two_gt_d9
      have h2_hi := Real.log_two_lt_d9
      have h3_lo := Real.log_three_gt_d9
      have h5_hi := Real.log_five_lt_d9
      linarith
    have hnum_neg : 1.9995 / Real.log 2 - (Real.logb 2 0.46 + 1.9995 * Real.logb 2 x) ≤ 0 := by
      have hinv_le : 1.9995 / Real.log 2 ≤ 1.9995 / 0.6931471803 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) Real.log_two_gt_d9.le
      linarith
    exact div_nonpos_of_nonpos_of_nonneg hnum_neg (sq_nonneg x)

private lemma logb_two_exponent_le_of_ge {n : ℕ} (hn : 6388 ≤ n) :
    let L : ℝ := Real.logb 2 n
    (Real.logb 2 (5 / 2) + Real.logb (3 / 2) ((3 / 11 : ℝ) * L) + 11 / 12) /
        (1 - 11 / (6 * L)) ≤
      Real.logb 2 0.46 + 1.9995 * Real.logb 2 L := by
  intro L
  have hL6388 : (12.64 : ℝ) ≤ L := by
    have h6388 : (6388 : ℝ) ≤ n := by exact_mod_cast hn
    have hb := logb_two_6388_gt.2
    exact le_trans (by norm_num)
      (hb.le.trans (Real.logb_le_logb_of_le (by norm_num) (by norm_num) h6388))
  have hL_pos : 0 < L := by linarith
  have hden_pos : 0 < 1 - 11 / (6 * L) := by
    have h11 : 11 / (6 * L) ≤ 11 / (6 * 12.64) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    linarith
  rw [div_le_iff₀ hden_pos, num_eq_c_add hL_pos]
  let C : ℝ := Real.logb 2 (5 / 2) - Real.logb (3 / 2) (11 / 3) + 11 / 12
  have heq :
      (Real.logb 2 0.46 + 1.9995 * Real.logb 2 L) * (1 - 11 / (6 * L)) -
        (C + Real.logb (3 / 2) 2 * Real.logb 2 L) =
      -(C - Real.logb 2 0.46) - (Real.logb (3 / 2) 2 - 1.9995) * Real.logb 2 L -
        (11 / 6 : ℝ) * ((Real.logb 2 0.46 + 1.9995 * Real.logb 2 L) / L) := by
    ring
  rw [← sub_nonneg, heq]
  have hlog11 := log_eleven_gt
  have h2_lo := Real.log_two_gt_d9
  have h2_hi := Real.log_two_lt_d9
  have h3_lo := Real.log_three_gt_d9
  have h3_hi := Real.log_three_lt_d9
  have h5_lo := Real.log_five_gt_d9
  have h5_hi := Real.log_five_lt_d9
  have hc_hi : C ≤ -0.9656 := by
    have h52 : Real.logb 2 (5 / 2 : ℝ) ≤ (Real.log 5 - Real.log 2) / 0.6931471803 := by
      rw [Real.logb, Real.log_div (by norm_num) (by norm_num)]
      exact div_le_div_of_nonneg_left (by linarith) (by norm_num) h2_lo.le
    have h113_lo :
        (2 * Real.log 2 + 2 * Real.log 5 - 2 * Real.log 3 - 1 / 99 - Real.log 3) /
          (Real.log 3 - Real.log 2) ≤ Real.logb (3 / 2) (11 / 3 : ℝ) := by
      rw [Real.logb, show (3 / 2 : ℝ) = 3 / 2 from rfl,
        Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num)]
      exact div_le_div_of_nonneg_right (by linarith [hlog11.2]) (by linarith)
    have h113_lo' : (3.20429 : ℝ) ≤ Real.logb (3 / 2) (11 / 3 : ℝ) := by
      refine le_trans ?_ h113_lo
      rw [le_div_iff₀ (by linarith)]
      linarith
    have h52' : Real.logb 2 (5 / 2 : ℝ) ≤ 1.32193 := by
      refine h52.trans ?_
      rw [div_le_iff₀ (by norm_num)]
      linarith
    linarith [show C = Real.logb 2 (5 / 2) - Real.logb (3 / 2) (11 / 3) + 11 / 12 from rfl]
  have h046_bounds : -(1.12065 : ℝ) ≤ Real.logb 2 0.46 ∧ Real.logb 2 0.46 ≤ -(1.11994 : ℝ) := by
    have h046 : (0.46 : ℝ) = ((3 : ℝ) ^ 2 / ((2 : ℝ) ^ 2 * 5)) * (46 / 45 : ℝ) := by norm_num
    have hlog46 : Real.log (0.46 : ℝ) =
        2 * Real.log 3 - 2 * Real.log 2 - Real.log 5 + Real.log (46 / 45 : ℝ) := by
      rw [h046, Real.log_mul (by norm_num) (by norm_num),
        Real.log_div (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
        Real.log_pow, Real.log_pow]
      push_cast
      ring
    have h46_lo : (1 / 46 : ℝ) ≤ Real.log (46 / 45 : ℝ) := by
      have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 46 / 45)
      linarith [show (1 - (46 / 45 : ℝ)⁻¹ : ℝ) = 1 / 46 by norm_num]
    have h46_hi : Real.log (46 / 45 : ℝ) ≤ (1 / 45 : ℝ) := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 46 / 45)
      linarith [show (46 / 45 : ℝ) - 1 = 1 / 45 by norm_num]
    constructor
    · rw [Real.logb, le_div_iff₀ log_two_pos, hlog46]
      linarith
    · rw [Real.logb, div_le_iff₀ log_two_pos, hlog46]
      linarith
  have hlog32_2_hi : Real.logb (3 / 2) 2 ≤ 1.70952 := by
    rw [Real.logb, show (3 / 2 : ℝ) = 3 / 2 from rfl,
      Real.log_div (by norm_num) (by norm_num), div_le_iff₀ (by linarith)]
    linarith
  have h1264_bounds :
      (3.65983 : ℝ) ≤ Real.logb 2 12.64 ∧ Real.logb 2 12.64 ≤ (3.66002 : ℝ) := by
    have h1264 : (12.64 : ℝ) = ((5 : ℝ) ^ 2 / 2) * (632 / 625 : ℝ) := by norm_num
    have hlog1264 : Real.log (12.64 : ℝ) =
        2 * Real.log 5 - Real.log 2 + Real.log (632 / 625 : ℝ) := by
      rw [h1264, Real.log_mul (by norm_num) (by norm_num),
        Real.log_div (by norm_num) (by norm_num), Real.log_pow]
      push_cast
      ring
    have h_lo : (7 / 632 : ℝ) ≤ Real.log (632 / 625 : ℝ) := by
      have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 632 / 625)
      linarith [show (1 - (632 / 625 : ℝ)⁻¹ : ℝ) = 7 / 632 by norm_num]
    have h_hi : Real.log (632 / 625 : ℝ) ≤ (7 / 625 : ℝ) := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 632 / 625)
      linarith [show (632 / 625 : ℝ) - 1 = 7 / 625 by norm_num]
    constructor
    · rw [Real.logb, le_div_iff₀ log_two_pos, hlog1264]; linarith
    · rw [Real.logb, div_le_iff₀ log_two_pos, hlog1264]; linarith
  have hL_logb : (3.65983 : ℝ) ≤ Real.logb 2 L :=
    h1264_bounds.1.trans (Real.logb_le_logb_of_le (by norm_num) (by norm_num) hL6388)
  have hanti := logb_two_ratio_antitone_margin (Set.mem_Ici.mpr le_rfl)
    (Set.mem_Ici.mpr hL6388) hL6388
  have hratio_le : (Real.logb 2 0.46 + 1.9995 * Real.logb 2 L) / L ≤
      (Real.logb 2 0.46 + 1.9995 * Real.logb 2 12.64) / 12.64 := hanti
  have hratio_num : (Real.logb 2 0.46 + 1.9995 * Real.logb 2 12.64) / 12.64 ≤ 0.49037 := by
    rw [div_le_iff₀ (by norm_num)]
    linarith [h046_bounds.2, h1264_bounds.2]
  have hmid : (Real.logb (3 / 2) 2 - 1.9995) * Real.logb 2 L ≤
      (1.70952 - 1.9995) * 3.65983 := by
    have h1 : Real.logb (3 / 2) 2 - 1.9995 ≤ 1.70952 - 1.9995 := by linarith
    have h2 : (1.70952 - 1.9995 : ℝ) ≤ 0 := by norm_num
    nlinarith
  linarith [h046_bounds.1, hratio_le.trans hratio_num]

/-- For all `6388 ≤ n`, `colonUrschelFactor n ≤ 0.46 * (log_2 n)^1.9995`. -/
theorem colonUrschelFactor_le_pt46 {n : ℕ} (hn : 6388 ≤ n) :
    colonUrschelFactor n ≤ (0.46 : ℝ) * (Real.logb 2 n) ^ (1.9995 : ℝ) := by
  rw [colonUrschelFactor_of_ge hn]
  have hn6388 : (6388 : ℝ) ≤ n := by exact_mod_cast hn
  have hL6388 : (12.641 : ℝ) ≤ Real.logb 2 n :=
    logb_two_6388_gt.2.le.trans (Real.logb_le_logb_of_le (by norm_num) (by norm_num) hn6388)
  have hL_pos : 0 < Real.logb 2 n := by linarith
  have h1 : (1 / 4 : ℝ) * (Real.logb 2 n) ^ (Real.logb (3 / 2) 2) ≤
      (0.46 : ℝ) * (Real.logb 2 n) ^ (1.9995 : ℝ) := by
    have h2_lo := Real.log_two_gt_d9
    have h2_hi := Real.log_two_lt_d9
    have h3_lo := Real.log_three_gt_d9
    have hexp : Real.logb (3 / 2) 2 ≤ 1.9995 := by
      rw [Real.logb, show (3 / 2 : ℝ) = 3 / 2 from rfl,
        Real.log_div (by norm_num) (by norm_num), div_le_iff₀ (by linarith)]
      linarith
    have hpow : (Real.logb 2 n) ^ (Real.logb (3 / 2) 2) ≤ (Real.logb 2 n) ^ (1.9995 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) hexp
    nlinarith [Real.rpow_nonneg hL_pos.le (1.9995 : ℝ)]
  have h2 : (2 : ℝ) ^ ((Real.logb 2 (5 / 2) +
      Real.logb (3 / 2) ((3 / 11 : ℝ) * Real.logb 2 n) + 11 / 12) /
      (1 - 11 / (6 * Real.logb 2 n))) ≤ (0.46 : ℝ) * (Real.logb 2 n) ^ (1.9995 : ℝ) := by
    have hexp := logb_two_exponent_le_of_ge hn
    have hrpow : (2 : ℝ) ^ (Real.logb 2 0.46 + 1.9995 * Real.logb 2 (Real.logb 2 n)) =
        (0.46 : ℝ) * (Real.logb 2 n) ^ (1.9995 : ℝ) := by
      rw [Real.rpow_add (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) (by norm_num),
        mul_comm (1.9995 : ℝ), Real.rpow_mul (by norm_num),
        Real.rpow_logb (by norm_num) (by norm_num) hL_pos]
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp).trans_eq hrpow
  exact max_le h1 h2

/-- For all `n ≥ 2`, `colonUrschelFactor n ≤ (1 / 2) * (log_2 n)^2`. -/
theorem colonUrschelFactor_le_half_sq {n : ℕ} (hn : 2 ≤ n) :
    colonUrschelFactor n ≤ (1 / 2 : ℝ) * (Real.logb 2 n) ^ 2 := by
  by_cases h : n < 6388
  · rw [colonUrschelFactor_of_lt h]
  · have hge : 6388 ≤ n := by omega
    refine (colonUrschelFactor_le_pt46 hge).trans ?_
    have hL : 1 ≤ Real.logb 2 n := one_le_logb_two_of_two_le hn
    have hpow : (Real.logb 2 n) ^ (1.9995 : ℝ) ≤ (Real.logb 2 n) ^ (2 : ℕ) := by
      rw [← Real.rpow_natCast (Real.logb 2 n) 2]
      exact Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
    nlinarith [Real.rpow_nonneg (zero_le_one.trans hL) (1.9995 : ℝ)]

/-- For all `6388 ≤ n`, `(1 / 4) * (log_2 n)^(log_{3/2} 2) ≤ colonUrschelFactor n`. -/
theorem quarter_rpow_le_colonUrschelFactor {n : ℕ} (hn : 6388 ≤ n) :
    (1 / 4 : ℝ) * (Real.logb 2 n) ^ (Real.logb (3 / 2) 2) ≤ colonUrschelFactor n := by
  rw [colonUrschelFactor_of_ge hn]
  exact le_max_left _ _

/-- For all `n ≥ 2`, `0 < colonUrschelFactor n`. -/
theorem colonUrschelFactor_pos {n : ℕ} (hn : 2 ≤ n) : 0 < colonUrschelFactor n := by
  by_cases h : n < 6388
  · rw [colonUrschelFactor_of_lt h]
    have hL : 1 ≤ Real.logb 2 n := one_le_logb_two_of_two_le hn
    positivity
  · have hge : 6388 ≤ n := by omega
    have hL : 1 ≤ Real.logb 2 n := one_le_logb_two_of_two_le hn
    have hpos : 0 < (1 / 4 : ℝ) * (Real.logb 2 n) ^ (Real.logb (3 / 2) 2) := by
      positivity
    exact hpos.trans_le (quarter_rpow_le_colonUrschelFactor hge)

private lemma tendsto_colonUrschelFactor_log_ratio_num :
    Tendsto (fun n : ℕ ↦
      Real.logb 2 (5 / 2) + Real.logb (3 / 2) ((3 / 11 : ℝ) * Real.logb 2 n) + 11 / 12)
      atTop atTop := by
  have hlog2n : Tendsto (fun n : ℕ ↦ Real.logb 2 n) atTop atTop := by
    have hlog : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    simpa [Real.logb, div_eq_mul_inv] using hlog.atTop_mul_const (inv_pos.mpr log_two_pos)
  have hscaled : Tendsto (fun n : ℕ ↦ (3 / 11 : ℝ) * Real.logb 2 n) atTop atTop :=
    hlog2n.const_mul_atTop (by norm_num)
  have hlog32 : Tendsto (fun n : ℕ ↦ Real.logb (3 / 2) ((3 / 11 : ℝ) * Real.logb 2 n))
      atTop atTop := by
    have h := Real.tendsto_log_atTop.comp hscaled
    simpa [Real.logb, div_eq_mul_inv] using h.atTop_mul_const (inv_pos.mpr log_three_halves_pos)
  exact (tendsto_const_nhds.add_atTop hlog32).atTop_add tendsto_const_nhds

/-- Asymptotic exponent limit for `colonUrschelFactor`:
`Real.log (colonUrschelFactor n) / Real.log (Real.logb 2 n) → Real.logb (3 / 2) 2` as `n → ∞`. -/
theorem tendsto_log_colonUrschelFactor_div_log_logb :
    Tendsto (fun n : ℕ ↦ Real.log (colonUrschelFactor n) / Real.log (Real.logb 2 n))
      atTop (nhds (Real.logb (3 / 2) 2)) := by
  let L : ℕ → ℝ := fun n ↦ Real.logb 2 n
  have hL_atTop : Tendsto L atTop atTop := by
    have hlog : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    simpa [L, Real.logb, div_eq_mul_inv] using hlog.atTop_mul_const (inv_pos.mpr log_two_pos)
  have hlogL_atTop : Tendsto (fun n ↦ Real.log (L n)) atTop atTop :=
    Real.tendsto_log_atTop.comp hL_atTop
  let g₁ : ℕ → ℝ := fun n ↦
    (Real.log (1 / 4 : ℝ) + Real.logb (3 / 2) 2 * Real.log (L n)) / Real.log (L n)
  let g₂ : ℕ → ℝ := fun n ↦
    ((Real.logb 2 (5 / 2) + Real.logb (3 / 2) ((3 / 11 : ℝ) * L n) + 11 / 12) /
      (1 - 11 / (6 * L n)) * Real.log 2) / Real.log (L n)
  have hg₁ : Tendsto g₁ atTop (nhds (Real.logb (3 / 2) 2)) := by
    have hsplit : ∀ᶠ n in atTop,
        g₁ n = Real.log (1 / 4 : ℝ) / Real.log (L n) + Real.logb (3 / 2) 2 := by
      filter_upwards [hlogL_atTop.eventually_gt_atTop 0] with n hn
      simp only [g₁]
      field_simp [hn.ne']
    refine Tendsto.congr' (hsplit.mono fun _ h ↦ h.symm) ?_
    simpa using (tendsto_const_nhds.div_atTop hlogL_atTop).add tendsto_const_nhds
  have hg₂ : Tendsto g₂ atTop (nhds (Real.logb (3 / 2) 2)) := by
    let c : ℝ := Real.logb 2 (5 / 2) - Real.logb (3 / 2) (11 / 3) + 11 / 12
    have hden : Tendsto (fun n : ℕ ↦ 1 - 11 / (6 * L n)) atTop (nhds 1) := by
      have h6L : Tendsto (fun n : ℕ ↦ 6 * L n) atTop atTop :=
        hL_atTop.const_mul_atTop (by norm_num)
      simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop h6L)
    have hlog2_L : Tendsto (fun n : ℕ ↦ Real.logb 2 (L n) / Real.log (L n))
        atTop (nhds (Real.log 2)⁻¹) := by
      have hcon : ∀ᶠ n in atTop, Real.logb 2 (L n) / Real.log (L n) = (Real.log 2)⁻¹ := by
        filter_upwards [hlogL_atTop.eventually_gt_atTop 0] with n hn
        rw [Real.logb]
        field_simp [hn.ne', log_two_pos.ne']
      exact tendsto_const_nhds.congr' (hcon.mono fun _ h ↦ h.symm)
    have hnum_div : Tendsto (fun n : ℕ ↦
        (Real.logb 2 (5 / 2) + Real.logb (3 / 2) ((3 / 11 : ℝ) * L n) + 11 / 12) /
          Real.log (L n)) atTop (nhds (Real.logb (3 / 2) 2 * (Real.log 2)⁻¹)) := by
      have hcon : ∀ᶠ n in atTop,
          (Real.logb 2 (5 / 2) + Real.logb (3 / 2) ((3 / 11 : ℝ) * L n) + 11 / 12) /
            Real.log (L n) =
          c / Real.log (L n) + Real.logb (3 / 2) 2 * (Real.logb 2 (L n) / Real.log (L n)) := by
        filter_upwards [hL_atTop.eventually_gt_atTop 0] with n hn
        rw [num_eq_c_add hn]
        ring
      refine Tendsto.congr' (hcon.mono fun _ h ↦ h.symm) ?_
      simpa using (tendsto_const_nhds.div_atTop hlogL_atTop).add
        (tendsto_const_nhds.mul hlog2_L)
    have hprod : Tendsto (fun n : ℕ ↦
        ((Real.logb 2 (5 / 2) + Real.logb (3 / 2) ((3 / 11 : ℝ) * L n) + 11 / 12) /
          Real.log (L n)) * (Real.log 2 / (1 - 11 / (6 * L n))))
        atTop (nhds (Real.logb (3 / 2) 2 * (Real.log 2)⁻¹ * (Real.log 2 / 1))) :=
      hnum_div.mul (tendsto_const_nhds.div hden one_ne_zero)
    have hlim : Real.logb (3 / 2) 2 * (Real.log 2)⁻¹ * (Real.log 2 / 1) = Real.logb (3 / 2) 2 := by
      field_simp [log_two_pos.ne']
    rw [hlim] at hprod
    refine hprod.congr' ?_
    filter_upwards with n
    simp only [g₂]
    ring
  have hlower : ∀ᶠ n in atTop, g₁ n ≤ Real.log (colonUrschelFactor n) / Real.log (L n) := by
    filter_upwards [eventually_ge_atTop 6388, hL_atTop.eventually_gt_atTop 1,
      hlogL_atTop.eventually_gt_atTop 0] with n hn hL1 hlogL
    have hge : (1 / 4 : ℝ) * (L n) ^ (Real.logb (3 / 2) 2) ≤ colonUrschelFactor n :=
      quarter_rpow_le_colonUrschelFactor hn
    have hlog_le : Real.log ((1 / 4 : ℝ) * (L n) ^ (Real.logb (3 / 2) 2)) ≤
        Real.log (colonUrschelFactor n) :=
      Real.log_le_log (by positivity) hge
    have hrew : Real.log ((1 / 4 : ℝ) * (L n) ^ (Real.logb (3 / 2) 2)) =
        Real.log (1 / 4 : ℝ) + Real.logb (3 / 2) 2 * Real.log (L n) := by
      rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos (by linarith) _).ne',
        Real.log_rpow (by linarith)]
    simp only [g₁]
    rw [← hrew]
    exact div_le_div_of_nonneg_right hlog_le hlogL.le
  have hupper : ∀ᶠ n in atTop,
      Real.log (colonUrschelFactor n) / Real.log (L n) ≤ max (g₁ n) (g₂ n) := by
    filter_upwards [eventually_ge_atTop 6388, hL_atTop.eventually_gt_atTop 2,
      hlogL_atTop.eventually_gt_atTop 0] with n hn hL2 hlogL
    rw [colonUrschelFactor_of_ge hn]
    have hden_pos : 0 < 1 - 11 / (6 * L n) := by
      have : 11 / (6 * L n) < 1 := by rw [div_lt_one (by linarith)]; linarith
      linarith
    have hcpos : 0 < max ((1 / 4 : ℝ) * (L n) ^ (Real.logb (3 / 2) 2))
        ((2 : ℝ) ^ ((Real.logb 2 (5 / 2) + Real.logb (3 / 2) ((3 / 11 : ℝ) * L n) + 11 / 12) /
          (1 - 11 / (6 * L n)))) := by positivity
    rcases le_total
        ((1 / 4 : ℝ) * (L n) ^ (Real.logb (3 / 2) 2))
        ((2 : ℝ) ^ ((Real.logb 2 (5 / 2) + Real.logb (3 / 2) ((3 / 11 : ℝ) * L n) + 11 / 12) /
          (1 - 11 / (6 * L n)))) with hle | hge
    · rw [max_eq_right hle, Real.log_rpow (by norm_num)]
      exact le_max_right _ _
    · rw [max_eq_left hge, Real.log_mul (by norm_num) (Real.rpow_pos_of_pos (by linarith) _).ne',
        Real.log_rpow (by linarith)]
      exact le_max_left _ _
  have hmax_lim : Tendsto (fun n ↦ max (g₁ n) (g₂ n)) atTop (nhds (Real.logb (3 / 2) 2)) := by
    simpa [max_self] using hg₁.max hg₂
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hg₁ hmax_lim hlower hupper

end AsymptoticFactor

section AcyclicQuadratic

/-- Endpoint coefficient bound `((k - 1 : ℝ) ^ 2) / (k * √((k - 1).choose 2)) ≤ √2` for all
`3 ≤ k`. -/
theorem acyclic_coeff_le_sqrt_two {k : ℕ} (hk : 3 ≤ k) :
    ((k - 1 : ℝ) ^ 2) / ((k : ℝ) * Real.sqrt (((k - 1).choose 2 : ℕ) : ℝ)) ≤ Real.sqrt 2 := by
  have hk_real : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hchoose_pos : 0 < (k - 1).choose 2 := by
    rw [Nat.choose_two_right, show k - 1 - 1 = k - 2 by omega]
    have hk1 : 2 ≤ k - 1 := by omega
    have hk2 : 1 ≤ k - 2 := by omega
    have hmul : 2 ≤ (k - 1) * (k - 2) := by nlinarith
    omega
  have hchoose_eq : (((k - 1).choose 2 : ℕ) : ℝ) = ((k : ℝ) - 1) * ((k : ℝ) - 2) / 2 := by
    rw [Nat.choose_two_right, show k - 1 - 1 = k - 2 by omega]
    have hdiv : 2 ∣ (k - 1) * (k - 2) := (Nat.even_mul_pred_self (k - 1)).two_dvd
    rw [Nat.cast_div hdiv (by norm_num)]
    have hk1 : (1 : ℕ) ≤ k := by omega
    have hk2 : (2 : ℕ) ≤ k := by omega
    rw [Nat.cast_mul, Nat.cast_sub hk1, Nat.cast_sub hk2]
    norm_num
  have hsq_pos : 0 < Real.sqrt (((k - 1).choose 2 : ℕ) : ℝ) :=
    Real.sqrt_pos.mpr (by exact_mod_cast hchoose_pos)
  rw [div_le_iff₀ (mul_pos (by linarith) hsq_pos)]
  have hsq_both :
      ((k - 1 : ℝ) ^ 2) ^ 2 ≤
        ((Real.sqrt 2 * ((k : ℝ) * Real.sqrt (((k - 1).choose 2 : ℕ) : ℝ)))) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num), mul_pow,
      Real.sq_sqrt (Nat.cast_nonneg _), hchoose_eq]
    have hfact : 2 * ((k : ℝ) ^ 2 * (((k : ℝ) - 1) * ((k : ℝ) - 2) / 2)) - ((k : ℝ) - 1) ^ 4 =
        ((k : ℝ) - 1) * ((k : ℝ) * ((k : ℝ) - 3) + 1) := by ring
    have hsub : 0 ≤ ((k : ℝ) - 1) * ((k : ℝ) * ((k : ℝ) - 3) + 1) := by
      nlinarith
    linarith
  have hlhs : 0 ≤ (k - 1 : ℝ) ^ 2 := sq_nonneg _
  have hrhs : 0 ≤ Real.sqrt 2 * ((k : ℝ) * Real.sqrt (((k - 1).choose 2 : ℕ) : ℝ)) := by
    positivity
  nlinarith

end AcyclicQuadratic

section RecursionUnrolling

/-- For `6388 ≤ n` and `(1 / 4) * (log_2 n)^(log_{3/2} 2) ≤ α`, the initial path length lower
bound satisfies `1500 ≤ α * √n`. -/
theorem mul_sqrt_ge_1500_of_ge {n : ℕ} (hn : 6388 ≤ n) {α : ℝ}
    (hα : (1 / 4 : ℝ) * (Real.logb 2 n) ^ (Real.logb (3 / 2) 2) ≤ α) :
    1500 ≤ α * Real.sqrt n := by
  have hn_real : (6388 : ℝ) ≤ n := by exact_mod_cast hn
  have hL : (316 / 25 : ℝ) ≤ Real.logb 2 n :=
    le_trans (by norm_num) (logb_two_6388_gt.2.le.trans
      (Real.logb_le_logb_of_le (by norm_num) (by norm_num) hn_real))
  have hexp : (29 / 17 : ℝ) ≤ Real.logb (3 / 2) 2 := by
    rw [Real.logb, show (3 / 2 : ℝ) = 3 / 2 from rfl,
      Real.log_div (by norm_num) (by norm_num), le_div_iff₀ (by linarith [Real.log_two_lt_d9,
        Real.log_three_gt_d9])]
    linarith [Real.log_two_gt_d9, Real.log_three_lt_d9]
  have hrpow : (316 / 25 : ℝ) ^ (29 / 17 : ℝ) ≤ (Real.logb 2 n) ^ (Real.logb (3 / 2) 2) :=
    (Real.rpow_le_rpow (by norm_num) hL (by norm_num)).trans
      (Real.rpow_le_rpow_of_exponent_le (by linarith) hexp)
  have h755 : (151 / 2 : ℝ) ≤ (316 / 25 : ℝ) ^ (29 / 17 : ℝ) := by
    have hp : (151 / 2 : ℝ) ^ (17 : ℕ) ≤ (316 / 25 : ℝ) ^ (29 : ℕ) := by norm_num
    have h1 := Real.rpow_le_rpow (by norm_num) hp (by norm_num : (0 : ℝ) ≤ 1 / 17)
    rw [← Real.rpow_natCast (151 / 2 : ℝ) 17, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_natCast (316 / 25 : ℝ) 29, ← Real.rpow_mul (by norm_num)] at h1
    norm_num at h1
    exact h1
  have hsqrt : (1998 / 25 : ℝ) ≤ Real.sqrt n := by
    rw [show (1998 / 25 : ℝ) = Real.sqrt ((1998 / 25 : ℝ) ^ 2) from
      (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_le_sqrt (by linarith)
  have hα_lo : (151 / 8 : ℝ) ≤ α := by linarith
  nlinarith [Real.sqrt_nonneg n]

/-- One recursive lower-bound step: if `nprev ≤ nl ≤ n`, `m₀ = α * √n`, `1500 ≤ nprev`,
`(1/4) * (log_2 n)^(log_{3/2} 2) ≤ α`, `l ≤ log_2(25 * α)`, and
`k * m₀ / 2^l ≤ √(2k) * nl + √(2(nl - 1)) * nl + (nl - 1)` for some `nprev / 2 ≤ k`, then
`(nprev * m₀ / (5 * 2^l))^(2/3) ≤ nl`. -/
theorem recursion_step_lower_bound {n : ℕ} (hn : 6388 ≤ n) {m0 α : ℝ}
    (hm0 : m0 = α * Real.sqrt n) (hα : (1 / 4 : ℝ) * (Real.logb 2 n) ^ (Real.logb (3 / 2) 2) ≤ α)
    {l : ℕ} {nl nprev : ℝ} (hnprev_pos : 0 < nprev) (hnprev_le_nl : nprev ≤ nl)
    (hnl_le_n : nl ≤ n) (hn0_ge : 1500 ≤ nprev) (hl_le : (l : ℝ) ≤ Real.logb 2 (25 * α))
    {k : ℝ} (hk_ge : nprev / 2 ≤ k)
    (hk_ineq : k * m0 / (2 : ℝ) ^ l ≤
      Real.sqrt (2 * k) * nl + Real.sqrt (2 * (nl - 1)) * nl + (nl - 1)) :
    (nprev * m0 / (5 * (2 : ℝ) ^ l)) ^ (2 / 3 : ℝ) ≤ nl := by
  have hn_real : (6388 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := by linarith
  have hnl_pos : 0 < nl := by linarith
  have hL6388 : (12.64 : ℝ) ≤ Real.logb 2 n :=
    le_trans (by norm_num) (logb_two_6388_gt.2.le.trans
      (Real.logb_le_logb_of_le (by norm_num) (by norm_num) hn_real))
  have hα_pos : 0 < α :=
    lt_of_lt_of_le (by positivity) hα
  have hm0_pos : 0 < m0 := hm0 ▸ mul_pos hα_pos (Real.sqrt_pos.mpr hn_pos)
  have h2l_pos : (0 : ℝ) < (2 : ℝ) ^ l := by positivity
  have h25α : (2 : ℝ) ^ l ≤ 25 * α := by
    rw [← Real.rpow_natCast (2 : ℝ) l]
    have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hl_le
    rwa [Real.rpow_logb (by norm_num) (by norm_num) (by positivity)] at h
  by_cases hbig : Real.sqrt nprev * m0 / (2 : ℝ) ^ l ≤ nl
  · have hnp_le_n : nprev ≤ n := hnprev_le_nl.trans hnl_le_n
    have hcubed : (nprev * m0 / (5 * (2 : ℝ) ^ l)) ^ 2 ≤ nl ^ 3 := by
      have hrhs : (nprev * m0 / (5 * (2 : ℝ) ^ l)) ^ 2 *
          (Real.sqrt n / Real.sqrt nprev) * (25 * α / (2 : ℝ) ^ l) =
          (Real.sqrt nprev * m0 / (2 : ℝ) ^ l) ^ 3 := by
        have hsq_np : Real.sqrt nprev ^ 2 = nprev := Real.sq_sqrt hnprev_pos.le
        have hsq_m0 : Real.sqrt n * α = m0 := by linarith [hm0]
        have h4 : nprev ^ 2 = Real.sqrt nprev ^ 3 * Real.sqrt nprev := by
          calc
            nprev ^ 2 = (Real.sqrt nprev ^ 2) ^ 2 := by rw [hsq_np]
            _ = Real.sqrt nprev ^ 3 * Real.sqrt nprev := by ring
        field_simp [h2l_pos.ne', (Real.sqrt_pos.mpr hnprev_pos).ne']
        calc
          nprev ^ 2 * Real.sqrt n * 25 * α
              = nprev ^ 2 * (Real.sqrt n * α) * 25 := by ring
          _ = (Real.sqrt nprev ^ 3 * Real.sqrt nprev) * m0 * 25 := by rw [hsq_m0, h4]
          _ = m0 * 5 ^ 2 * Real.sqrt nprev ^ 4 := by ring
      have hfactor1 : 1 ≤ Real.sqrt n / Real.sqrt nprev := by
        rw [one_le_div (Real.sqrt_pos.mpr hnprev_pos)]
        exact Real.sqrt_le_sqrt hnp_le_n
      have hfactor2 : 1 ≤ 25 * α / (2 : ℝ) ^ l := by
        rw [one_le_div h2l_pos]; exact h25α
      have hbase_nn : 0 ≤ (nprev * m0 / (5 * (2 : ℝ) ^ l)) ^ 2 := sq_nonneg _
      have h1 : (nprev * m0 / (5 * (2 : ℝ) ^ l)) ^ 2 ≤
          (Real.sqrt nprev * m0 / (2 : ℝ) ^ l) ^ 3 := by
        calc
          (nprev * m0 / (5 * (2 : ℝ) ^ l)) ^ 2
              ≤ (nprev * m0 / (5 * (2 : ℝ) ^ l)) ^ 2 * (Real.sqrt n / Real.sqrt nprev) :=
            le_mul_of_one_le_right hbase_nn hfactor1
          _ ≤ (nprev * m0 / (5 * (2 : ℝ) ^ l)) ^ 2 *
              (Real.sqrt n / Real.sqrt nprev) * (25 * α / (2 : ℝ) ^ l) :=
            le_mul_of_one_le_right (mul_nonneg hbase_nn (by positivity)) hfactor2
          _ = (Real.sqrt nprev * m0 / (2 : ℝ) ^ l) ^ 3 := hrhs
      exact h1.trans (pow_le_pow_left₀ (by positivity) hbig 3)
    have hrpow := Real.rpow_le_rpow (sq_nonneg _) hcubed (by norm_num : (0 : ℝ) ≤ 1 / 3)
    have hlhs_rpow : ((nprev * m0 / (5 * (2 : ℝ) ^ l)) ^ 2) ^ (1 / 3 : ℝ) =
        (nprev * m0 / (5 * (2 : ℝ) ^ l)) ^ (2 / 3 : ℝ) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]
      norm_num
    have hrhs_rpow : (nl ^ 3) ^ (1 / 3 : ℝ) = nl := by
      rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hnl_pos.le]
      norm_num
    rwa [hlhs_rpow, hrhs_rpow] at hrpow
  · have hsmall : nl ≤ Real.sqrt nprev * m0 / (2 : ℝ) ^ l := le_of_not_ge hbig
    have h2k_ge : nprev ≤ 2 * k := by linarith
    have hsq_2k_ge : Real.sqrt nprev ≤ Real.sqrt (2 * k) := Real.sqrt_le_sqrt h2k_ge
    have hsq_2k_pos : 0 < Real.sqrt (2 * k) :=
      (Real.sqrt_pos.mpr hnprev_pos).trans_le hsq_2k_ge
    have hsq_np_pos : 0 < Real.sqrt nprev := Real.sqrt_pos.mpr hnprev_pos
    have hmon : (nprev / 2) * m0 / (2 : ℝ) ^ l - Real.sqrt nprev * nl ≤
        k * m0 / (2 : ℝ) ^ l - Real.sqrt (2 * k) * nl := by
      have hconj : Real.sqrt (2 * k) - Real.sqrt nprev =
          (2 * k - nprev) / (Real.sqrt (2 * k) + Real.sqrt nprev) := by
        have hne : Real.sqrt (2 * k) + Real.sqrt nprev ≠ 0 := by positivity
        rw [eq_div_iff hne]
        nlinarith [Real.sq_sqrt (by linarith : 0 ≤ 2 * k), Real.sq_sqrt hnprev_pos.le]
      have hdiff :
          (k * m0 / (2 : ℝ) ^ l - Real.sqrt (2 * k) * nl) -
            ((nprev / 2) * m0 / (2 : ℝ) ^ l - Real.sqrt nprev * nl) =
          (k - nprev / 2) *
            (m0 / (2 : ℝ) ^ l - 2 * nl / (Real.sqrt (2 * k) + Real.sqrt nprev)) := by
        have h1 : Real.sqrt (2 * k) * nl - Real.sqrt nprev * nl =
            (Real.sqrt (2 * k) - Real.sqrt nprev) * nl := by ring
        rw [sub_sub_sub_comm, show k * m0 / (2 : ℝ) ^ l - nprev / 2 * m0 / (2 : ℝ) ^ l =
          (k - nprev / 2) * (m0 / (2 : ℝ) ^ l) by ring, h1, hconj]
        ring
      have hbracket : 0 ≤ m0 / (2 : ℝ) ^ l - 2 * nl / (Real.sqrt (2 * k) + Real.sqrt nprev) := by
        rw [sub_nonneg, div_le_div_iff₀ (by positivity) h2l_pos]
        have h2nl : 2 * nl ≤ 2 * (Real.sqrt nprev * m0 / (2 : ℝ) ^ l) := by linarith
        have h2nl' : 2 * nl * (2 : ℝ) ^ l ≤ 2 * Real.sqrt nprev * m0 := by
          calc
            2 * nl * (2 : ℝ) ^ l ≤ 2 * (Real.sqrt nprev * m0 / (2 : ℝ) ^ l) * (2 : ℝ) ^ l := by
              gcongr
            _ = 2 * Real.sqrt nprev * m0 := by field_simp [h2l_pos.ne']
        have hmul_sum : 2 * Real.sqrt nprev * m0 ≤
            m0 * (Real.sqrt (2 * k) + Real.sqrt nprev) := by nlinarith
        exact h2nl'.trans hmul_sum
      linarith [mul_nonneg (by linarith : 0 ≤ k - nprev / 2) hbracket]
    have hk_comb : (nprev / 2) * m0 / (2 : ℝ) ^ l ≤
        Real.sqrt (2 * (nl - 1)) * nl + Real.sqrt nprev * nl + (nl - 1) := by linarith
    have hnl1500 : 1500 ≤ nl := hn0_ge.trans hnprev_le_nl
    have h_sqrt2 : Real.sqrt (2 * (nl - 1)) ≤ Real.sqrt 2 * Real.sqrt nl := by
      rw [← Real.sqrt_mul (by norm_num)]
      exact Real.sqrt_le_sqrt (by linarith)
    have h_sqrtnp : Real.sqrt nprev ≤ Real.sqrt nl := Real.sqrt_le_sqrt hnprev_le_nl
    have h_nl_half : nl - 1 ≤ (0.03 : ℝ) * (nl * Real.sqrt nl) := by
      have hsq : 35 ≤ Real.sqrt nl := by
        have : (35 : ℝ) = Real.sqrt (35 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        rw [this]
        exact Real.sqrt_le_sqrt (by linarith)
      nlinarith
    have h2_bound : Real.sqrt 2 ≤ 1.42 := by
      have hsq : (2 : ℝ) ≤ 1.42 ^ 2 := by norm_num
      calc
        Real.sqrt 2 ≤ Real.sqrt (1.42 ^ 2) := Real.sqrt_le_sqrt hsq
        _ = 1.42 := Real.sqrt_sq (by norm_num)
    have hrhs_lt : Real.sqrt (2 * (nl - 1)) * nl + Real.sqrt nprev * nl + (nl - 1) ≤
        (5 / 2 : ℝ) * (nl * Real.sqrt nl) := by
      have hterm1 : Real.sqrt (2 * (nl - 1)) * nl ≤ 1.42 * (nl * Real.sqrt nl) := by
        have h1 : Real.sqrt (2 * (nl - 1)) ≤ 1.42 * Real.sqrt nl :=
          h_sqrt2.trans (mul_le_mul_of_nonneg_right h2_bound (Real.sqrt_nonneg nl))
        exact (mul_le_mul_of_nonneg_right h1 hnl_pos.le).trans_eq (by ring)
      have hterm2 : Real.sqrt nprev * nl ≤ nl * Real.sqrt nl :=
        (mul_le_mul_of_nonneg_right h_sqrtnp hnl_pos.le).trans_eq (by ring)
      have hprod_nonneg : 0 ≤ nl * Real.sqrt nl := mul_nonneg hnl_pos.le (Real.sqrt_nonneg nl)
      linarith
    have hnl32_eq : nl * Real.sqrt nl = nl ^ (3 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hnl_pos.le (by norm_num)]
      norm_num
    have hmain : nprev * m0 / (5 * (2 : ℝ) ^ l) ≤ nl ^ (3 / 2 : ℝ) := by
      have h52 : (nprev / 2) * m0 / (2 : ℝ) ^ l ≤ (5 / 2 : ℝ) * nl ^ (3 / 2 : ℝ) := by
        calc
          (nprev / 2) * m0 / (2 : ℝ) ^ l
              ≤ Real.sqrt (2 * (nl - 1)) * nl + Real.sqrt nprev * nl + (nl - 1) := hk_comb
          _ ≤ (5 / 2 : ℝ) * (nl * Real.sqrt nl) := hrhs_lt
          _ = (5 / 2 : ℝ) * nl ^ (3 / 2 : ℝ) := by rw [hnl32_eq]
      have heq : nprev * m0 / (5 * (2 : ℝ) ^ l) = ((nprev / 2) * m0 / (2 : ℝ) ^ l) / (5 / 2 : ℝ) :=
        by ring
      rw [heq, div_le_iff₀ (by norm_num)]
      linarith
    have hrpow := Real.rpow_le_rpow (by positivity) hmain (by norm_num : (0 : ℝ) ≤ 2 / 3)
    have hrhs_clean : (nl ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) = nl := by
      rw [← Real.rpow_mul hnl_pos.le]
      norm_num
    exact hrhs_clean ▸ hrpow

/-- Unrolled lower bound from the recursion `seq (l + 1) ≥ (seq l * m₀ / (5 * 2^(l + 1)))^(2/3)`
with `m₀ < seq 0`. -/
theorem recursion_unroll_lower_bound {m0 : ℝ} (hm0 : 0 < m0) (seq : ℕ → ℝ) (h0 : m0 < seq 0)
    {L : ℕ} (hstep : ∀ l : ℕ, l < L →
      (seq l * m0 / (5 * (2 : ℝ) ^ (l + 1))) ^ (2 / 3 : ℝ) ≤ seq (l + 1)) :
    (16 / 25 : ℝ) ^ (1 - (2 / 3 : ℝ) ^ L) * m0 ^ (2 - (2 / 3 : ℝ) ^ L) / (2 : ℝ) ^ (2 * L) <
      seq L := by
  induction L with
  | zero =>
    have hpow1 : (16 / 25 : ℝ) ^ (1 - (2 / 3 : ℝ) ^ 0) = 1 := by simp
    have hpow2 : m0 ^ (2 - (2 / 3 : ℝ) ^ 0) = m0 := by
      rw [pow_zero, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
    rw [hpow1, hpow2]
    simpa using h0
  | succ L ih =>
    have hL : (16 / 25 : ℝ) ^ (1 - (2 / 3 : ℝ) ^ L) * m0 ^ (2 - (2 / 3 : ℝ) ^ L) /
        (2 : ℝ) ^ (2 * L) < seq L :=
      ih (fun l hl ↦ hstep l (Nat.lt_succ_of_lt hl))
    have hmul :
        ((16 / 25 : ℝ) ^ (1 - (2 / 3 : ℝ) ^ L) * m0 ^ (2 - (2 / 3 : ℝ) ^ L) /
          (2 : ℝ) ^ (2 * L)) * m0 / (5 * (2 : ℝ) ^ (L + 1)) <
        seq L * m0 / (5 * (2 : ℝ) ^ (L + 1)) := by
      have hden : 0 < 5 * (2 : ℝ) ^ (L + 1) := by positivity
      exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hL hm0) hden
    have hlhs_pos : 0 < ((16 / 25 : ℝ) ^ (1 - (2 / 3 : ℝ) ^ L) * m0 ^ (2 - (2 / 3 : ℝ) ^ L) /
        (2 : ℝ) ^ (2 * L)) * m0 / (5 * (2 : ℝ) ^ (L + 1)) := by positivity
    have hrpow :
        (((16 / 25 : ℝ) ^ (1 - (2 / 3 : ℝ) ^ L) * m0 ^ (2 - (2 / 3 : ℝ) ^ L) /
          (2 : ℝ) ^ (2 * L)) * m0 / (5 * (2 : ℝ) ^ (L + 1))) ^ (2 / 3 : ℝ) <
        (seq L * m0 / (5 * (2 : ℝ) ^ (L + 1))) ^ (2 / 3 : ℝ) :=
      Real.rpow_lt_rpow hlhs_pos.le hmul (by norm_num)
    refine lt_of_eq_of_lt ?_ (hrpow.trans_le (hstep L (Nat.lt_succ_self L)))
    have hexp_1625 :
        (1 - (2 / 3 : ℝ) ^ L) * (2 / 3 : ℝ) + (1 / 3 : ℝ) = 1 - (2 / 3 : ℝ) ^ (L + 1) := by
      rw [pow_succ]; ring
    have hexp_m0 :
        ((2 - (2 / 3 : ℝ) ^ L) + 1) * (2 / 3 : ℝ) = 2 - (2 / 3 : ℝ) ^ (L + 1) := by
      rw [pow_succ]; ring
    have h2_id : ((2 : ℝ) ^ (2 * (L + 1))) = (16 : ℝ) ^ (1 / 3 : ℝ) *
        ((2 : ℝ) ^ (2 * L) * (2 : ℝ) ^ (L + 1)) ^ (2 / 3 : ℝ) := by
      have h16 : (16 : ℝ) ^ (1 / 3 : ℝ) = (2 : ℝ) ^ (4 / 3 : ℝ) := by
        rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast _ 4,
          ← Real.rpow_mul (by norm_num)]
        norm_num
      have hpow_l : ((2 : ℝ) ^ (2 * L) * (2 : ℝ) ^ (L + 1)) ^ (2 / 3 : ℝ) =
          (2 : ℝ) ^ (((2 * L + (L + 1) : ℕ) : ℝ) * (2 / 3 : ℝ)) := by
        rw [← pow_add, ← Real.rpow_natCast _ (2 * L + (L + 1)), ← Real.rpow_mul (by norm_num)]
      rw [h16, hpow_l, ← Real.rpow_add (by norm_num), ← Real.rpow_natCast _ (2 * (L + 1))]
      congr 1
      push_cast
      ring
    have h5_id : ((1 / 5 : ℝ)) ^ (2 / 3 : ℝ) = (1 / 25 : ℝ) ^ (1 / 3 : ℝ) := by
      rw [show (1 / 25 : ℝ) = (1 / 5 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast _ 2,
        ← Real.rpow_mul (by norm_num)]
      norm_num
    have hsplit :
        ((16 / 25 : ℝ) ^ (1 - (2 / 3 : ℝ) ^ L) * m0 ^ (2 - (2 / 3 : ℝ) ^ L) /
          (2 : ℝ) ^ (2 * L)) * m0 / (5 * (2 : ℝ) ^ (L + 1)) =
        ((16 / 25 : ℝ) ^ (1 - (2 / 3 : ℝ) ^ L) * (1 / 5 : ℝ)) *
          (m0 ^ (2 - (2 / 3 : ℝ) ^ L) * m0) *
          (((2 : ℝ) ^ (2 * L) * (2 : ℝ) ^ (L + 1))⁻¹) := by ring
    rw [hsplit, Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul (by norm_num), h5_id,
      show m0 ^ (2 - (2 / 3 : ℝ) ^ L) * m0 = m0 ^ ((2 - (2 / 3 : ℝ) ^ L) + 1) by
        rw [Real.rpow_add hm0, Real.rpow_one],
      ← Real.rpow_mul hm0.le, hexp_m0, Real.inv_rpow (by positivity)]
    have h16_split :
        (16 / 25 : ℝ) ^ (1 / 3 : ℝ) = (16 : ℝ) ^ (1 / 3 : ℝ) * (1 / 25 : ℝ) ^ (1 / 3 : ℝ) := by
      rw [show (16 / 25 : ℝ) = (16 : ℝ) * (1 / 25 : ℝ) by norm_num,
        Real.mul_rpow (by norm_num) (by norm_num)]
    have h16_ne : (16 : ℝ) ^ (1 / 3 : ℝ) ≠ 0 := by positivity
    have h2L_ne : ((2 : ℝ) ^ (2 * L) * (2 : ℝ) ^ (L + 1)) ^ (2 / 3 : ℝ) ≠ 0 := by positivity
    have h1625_comb :
        (16 / 25 : ℝ) ^ ((1 - (2 / 3 : ℝ) ^ L) * (2 / 3 : ℝ)) * (1 / 25 : ℝ) ^ (1 / 3 : ℝ) *
          m0 ^ (2 - (2 / 3 : ℝ) ^ (L + 1)) *
          (((2 : ℝ) ^ (2 * L) * (2 : ℝ) ^ (L + 1)) ^ (2 / 3 : ℝ))⁻¹ =
        (16 / 25 : ℝ) ^ ((1 - (2 / 3 : ℝ) ^ L) * (2 / 3 : ℝ) + (1 / 3 : ℝ)) *
          m0 ^ (2 - (2 / 3 : ℝ) ^ (L + 1)) /
          ((16 : ℝ) ^ (1 / 3 : ℝ) * ((2 : ℝ) ^ (2 * L) * (2 : ℝ) ^ (L + 1)) ^ (2 / 3 : ℝ)) := by
      rw [Real.rpow_add (by norm_num), h16_split]
      field_simp [h16_ne, h2L_ne]
    rw [h1625_comb, hexp_1625, h2_id]

/-- Contradiction at the final depth `ℓ₀ = Nat.ceil (log_{3/2} (3 / 11 * log_2 n))` when
`α > colonUrschelFactor n` for `n ≥ 6388`: the unrolled lower bound strictly exceeds `n`. -/
theorem contradiction_of_colonUrschelFactor_lt {n : ℕ} (hn : 6388 ≤ n) {α : ℝ}
    (hα_gt : colonUrschelFactor n < α) :
    let l0 : ℕ := Nat.ceil (Real.logb (3 / 2) ((3 / 11 : ℝ) * Real.logb 2 n))
    (l0 : ℝ) ≤ Real.logb 2 (25 * α) ∧
      (n : ℝ) < (16 / 25 : ℝ) ^ (1 - (2 / 3 : ℝ) ^ l0) *
        (α * Real.sqrt n) ^ (2 - (2 / 3 : ℝ) ^ l0) / (2 : ℝ) ^ (2 * l0) := by
  intro l0
  let L : ℝ := Real.logb 2 n
  have hn_real : (6388 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := by linarith
  have hL6388 : (12.641 : ℝ) < L :=
    logb_two_6388_gt.2.trans_le (Real.logb_le_logb_of_le (by norm_num) (by norm_num) hn_real)
  have hL_pos : 0 < L := by linarith
  have hα_ge : (1 / 4 : ℝ) * L ^ (Real.logb (3 / 2) 2) < α :=
    (quarter_rpow_le_colonUrschelFactor hn).trans_lt hα_gt
  have hα2 :
      (2 : ℝ) ^ ((Real.logb 2 (5 / 2) + Real.logb (3 / 2) ((3 / 11 : ℝ) * L) + 11 / 12) /
        (1 - 11 / (6 * L))) < α := by
    rw [colonUrschelFactor_of_ge hn] at hα_gt
    exact (le_max_right _ _).trans_lt hα_gt
  have hα_pos : 0 < α := by
    have hp : 0 < (1 / 4 : ℝ) * L ^ (Real.logb (3 / 2) 2) := by positivity
    exact hp.trans hα_ge
  have hx_gt : (1 : ℝ) < (3 / 11 : ℝ) * L := by linarith
  have hl0_pos_real : 0 < Real.logb (3 / 2) ((3 / 11 : ℝ) * L) :=
    Real.logb_pos (by norm_num) hx_gt
  have hl0_le : (l0 : ℝ) ≤ Real.logb (3 / 2) ((3 / 11 : ℝ) * L) + 1 := by
    by_cases heq : (l0 : ℝ) = 0
    · linarith
    · exact (Nat.ceil_lt_add_one hl0_pos_real.le).le
  have hl0_le_bound : (l0 : ℝ) ≤ Real.logb 2 (25 * α) := by
    have hlog2_254 : (2.64 : ℝ) < Real.logb 2 (25 / 4 : ℝ) := by
      have hp : (2 : ℝ) ^ (66 : ℕ) < (25 / 4 : ℝ) ^ (25 : ℕ) := by norm_num
      have hlog : Real.log ((2 : ℝ) ^ (66 : ℕ)) < Real.log ((25 / 4 : ℝ) ^ (25 : ℕ)) :=
        Real.log_lt_log (by positivity) hp
      rw [Real.log_pow, Real.log_pow] at hlog
      rw [Real.logb, lt_div_iff₀ log_two_pos]
      push_cast at hlog
      linarith
    have hlog32_113 : (3.2 : ℝ) < Real.logb (3 / 2) (11 / 3 : ℝ) := by
      have hp : (3 / 2 : ℝ) ^ (16 : ℕ) < (11 / 3 : ℝ) ^ (5 : ℕ) := by norm_num
      have hlog : Real.log ((3 / 2 : ℝ) ^ (16 : ℕ)) < Real.log ((11 / 3 : ℝ) ^ (5 : ℕ)) :=
        Real.log_lt_log (by positivity) hp
      rw [Real.log_pow, Real.log_pow] at hlog
      rw [Real.logb, lt_div_iff₀ log_three_halves_pos]
      push_cast at hlog
      linarith
    have hchain : Real.logb (3 / 2) ((3 / 11 : ℝ) * L) =
        Real.logb (3 / 2) 2 * Real.logb 2 L - Real.logb (3 / 2) (11 / 3 : ℝ) := by
      rw [show (3 / 11 : ℝ) * L = L / (11 / 3) by ring, Real.logb_div hL_pos.ne' (by norm_num)]
      have hcl : Real.logb (3 / 2) L = Real.logb (3 / 2) 2 * Real.logb 2 L := by
        simp only [Real.logb]
        field_simp [log_two_pos.ne', log_three_halves_pos.ne']
      rw [hcl]
    have h254_le :
        Real.logb 2 ((25 / 4 : ℝ) * L ^ (Real.logb (3 / 2) 2)) ≤ Real.logb 2 (25 * α) := by
      apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
      linarith [hα_ge]
    have h254_eq : Real.logb 2 ((25 / 4 : ℝ) * L ^ (Real.logb (3 / 2) 2)) =
        Real.logb 2 (25 / 4 : ℝ) + Real.logb (3 / 2) 2 * Real.logb 2 L := by
      rw [Real.logb_mul (by norm_num) (Real.rpow_pos_of_pos hL_pos _).ne']
      congr 1
      simp only [Real.logb, Real.log_rpow hL_pos]
      ring
    linarith
  refine ⟨hl0_le_bound, ?_⟩
  have h1625_ge : (16 / 25 : ℝ) ≤ (16 / 25 : ℝ) ^ (1 - (2 / 3 : ℝ) ^ l0) := by
    conv_lhs => rw [← Real.rpow_one (16 / 25 : ℝ)]
    refine Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) ?_
    have hp : (0 : ℝ) ≤ (2 / 3 : ℝ) ^ l0 := by positivity
    linarith
  have h23_le : (2 / 3 : ℝ) ^ l0 ≤ 11 / (3 * L) := by
    have hx_pos : (0 : ℝ) < (3 / 11 : ℝ) * L := by linarith
    have hl0_ge : Real.logb (3 / 2) ((3 / 11 : ℝ) * L) ≤ (l0 : ℝ) := Nat.le_ceil _
    have hpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3 / 2) hl0_ge
    rw [Real.rpow_logb (by norm_num) (by norm_num) hx_pos, Real.rpow_natCast] at hpow
    have hinv : ((3 / 2 : ℝ) ^ l0)⁻¹ ≤ ((3 / 11 : ℝ) * L)⁻¹ := inv_anti₀ hx_pos hpow
    have heq : (2 / 3 : ℝ) ^ l0 = ((3 / 2 : ℝ) ^ l0)⁻¹ := by
      rw [← inv_pow]
      norm_num
    rw [heq]
    refine hinv.trans_eq ?_
    ring
  have h2l0_le : (l0 : ℝ) ≤ Real.logb (3 / 2) ((3 / 11 : ℝ) * L) + 1 := hl0_le
  have hden_pos : 0 < 1 - 11 / (6 * L) := by
    have : 11 / (6 * L) ≤ 11 / (6 * 12.641) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    linarith
  have h2_alpha_lower : (2 : ℝ) ^ (Real.logb 2 (25 / 16 : ℝ) + 2 * (l0 : ℝ)) <
      α ^ (2 - (2 / 3 : ℝ) ^ l0) * (n : ℝ) ^ (-(1 / 2 : ℝ) * (2 / 3 : ℝ) ^ l0) := by
    have hlog_alpha :
        (Real.logb 2 (5 / 2) + Real.logb (3 / 2) ((3 / 11 : ℝ) * L) + 11 / 12) /
          (1 - 11 / (6 * L)) < Real.logb 2 α := by
      have hlog_lt := Real.log_lt_log (by positivity) hα2
      rw [Real.log_rpow (by norm_num)] at hlog_lt
      rw [show Real.logb 2 α = Real.log α / Real.log 2 from rfl]
      exact (lt_div_iff₀ log_two_pos).mpr hlog_lt
    have h2516 : Real.logb 2 (25 / 16 : ℝ) = 2 * Real.logb 2 (5 / 2 : ℝ) - 2 := by
      have h : (25 / 16 : ℝ) = (5 / 2 : ℝ) ^ (2 : ℕ) / (2 : ℝ) ^ (2 : ℕ) := by norm_num
      rw [h, Real.logb_div (by norm_num) (by norm_num), Real.logb_pow, Real.logb_pow,
        Real.logb_self_eq_one (by norm_num)]
      norm_num
    have hstep_div :
        Real.logb 2 (25 / 16 : ℝ) + 2 * (l0 : ℝ) + (1 / 2 : ℝ) * (2 / 3 : ℝ) ^ l0 * L <
        (2 - (2 / 3 : ℝ) ^ l0) * Real.logb 2 α := by
      have h1 : Real.logb 2 (25 / 16 : ℝ) + 2 * (l0 : ℝ) + (1 / 2 : ℝ) * (2 / 3 : ℝ) ^ l0 * L ≤
          2 * Real.logb 2 (5 / 2 : ℝ) + 2 * Real.logb (3 / 2) ((3 / 11 : ℝ) * L) + 11 / 6 := by
        rw [h2516]
        have h3 : (1 / 2 : ℝ) * (2 / 3 : ℝ) ^ l0 * L ≤ 11 / 6 := by
          calc
            (1 / 2 : ℝ) * (2 / 3 : ℝ) ^ l0 * L ≤ (1 / 2 : ℝ) * (11 / (3 * L)) * L := by
              gcongr
            _ = 11 / 6 := by field_simp [hL_pos.ne']; ring
        linarith [h2l0_le]
      have h2 : 2 - (2 / 3 : ℝ) ^ l0 ≥ 2 * (1 - 11 / (6 * L)) := by
        have : (2 / 3 : ℝ) ^ l0 ≤ 11 / (3 * L) := h23_le
        linarith [show 2 * (1 - 11 / (6 * L)) = 2 - 11 / (3 * L) by ring]
      have h3 : 2 * (Real.logb 2 (5 / 2) + Real.logb (3 / 2) ((3 / 11 : ℝ) * L) + 11 / 12) <
          (2 - (2 / 3 : ℝ) ^ l0) * Real.logb 2 α := by
        have hpos_rhs : 0 < 2 * (1 - 11 / (6 * L)) := by linarith
        have hpos_logα : 0 < Real.logb 2 α := by
          have hnum :
              0 < Real.logb 2 (5 / 2) + Real.logb (3 / 2) ((3 / 11 : ℝ) * L) + 11 / 12 := by
            have h52 : 0 < Real.logb 2 (5 / 2 : ℝ) := Real.logb_pos (by norm_num) (by norm_num)
            linarith
          exact (div_pos hnum hden_pos).trans hlog_alpha
        calc
          2 * (Real.logb 2 (5 / 2) + Real.logb (3 / 2) ((3 / 11 : ℝ) * L) + 11 / 12)
              < 2 * ((1 - 11 / (6 * L)) * Real.logb 2 α) := by
            refine mul_lt_mul_of_pos_left ?_ (by norm_num)
            rwa [← div_lt_iff₀' hden_pos]
          _ ≤ (2 - (2 / 3 : ℝ) ^ l0) * Real.logb 2 α := by
            nlinarith [h2, hpos_logα]
      linarith
    have hrpow_lt := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
      (show Real.logb 2 (25 / 16 : ℝ) + 2 * (l0 : ℝ) <
        (2 - (2 / 3 : ℝ) ^ l0) * Real.logb 2 α - (1 / 2 : ℝ) * (2 / 3 : ℝ) ^ l0 * L by linarith)
    have hrhs_rpow : (2 : ℝ) ^ ((2 - (2 / 3 : ℝ) ^ l0) * Real.logb 2 α -
        (1 / 2 : ℝ) * (2 / 3 : ℝ) ^ l0 * L) =
        α ^ (2 - (2 / 3 : ℝ) ^ l0) * (n : ℝ) ^ (-(1 / 2 : ℝ) * (2 / 3 : ℝ) ^ l0) := by
      have h1 :
          (2 : ℝ) ^ ((2 - (2 / 3 : ℝ) ^ l0) * Real.logb 2 α) = α ^ (2 - (2 / 3 : ℝ) ^ l0) := by
        rw [mul_comm, Real.rpow_mul (by norm_num),
          Real.rpow_logb (by norm_num) (by norm_num) hα_pos]
      have h2 : (2 : ℝ) ^ (-((1 / 2 : ℝ) * (2 / 3 : ℝ) ^ l0 * L)) =
          (n : ℝ) ^ (-(1 / 2 : ℝ) * (2 / 3 : ℝ) ^ l0) := by
        rw [show -((1 / 2 : ℝ) * (2 / 3 : ℝ) ^ l0 * L) = L * (-(1 / 2 : ℝ) * (2 / 3 : ℝ) ^ l0) by
              ring,
          Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hn_pos]
      rw [sub_eq_add_neg, Real.rpow_add (by norm_num), h1, h2]
    exact hrpow_lt.trans_eq hrhs_rpow
  have hlhs_eq : (2 : ℝ) ^ (Real.logb 2 (25 / 16 : ℝ) + 2 * (l0 : ℝ)) =
      (25 / 16 : ℝ) * (2 : ℝ) ^ (2 * l0) := by
    rw [Real.rpow_add (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) (by norm_num),
      show (2 : ℝ) * (l0 : ℝ) = ((2 * l0 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
  rw [hlhs_eq] at h2_alpha_lower
  have hmid : (n : ℝ) < (16 / 25 : ℝ) * (α * Real.sqrt n) ^ (2 - (2 / 3 : ℝ) ^ l0) /
      (2 : ℝ) ^ (2 * l0) := by
    have hpow_split : (α * Real.sqrt n) ^ (2 - (2 / 3 : ℝ) ^ l0) =
        α ^ (2 - (2 / 3 : ℝ) ^ l0) * (n : ℝ) ^ (1 - (1 / 2 : ℝ) * (2 / 3 : ℝ) ^ l0) := by
      rw [Real.mul_rpow hα_pos.le (Real.sqrt_nonneg n), Real.sqrt_eq_rpow,
        ← Real.rpow_mul hn_pos.le]
      rw [show (1 / 2 : ℝ) * (2 - (2 / 3 : ℝ) ^ l0) = 1 - (1 / 2 : ℝ) * (2 / 3 : ℝ) ^ l0 by ring]
    have hn_split : (n : ℝ) ^ (1 - (1 / 2 : ℝ) * (2 / 3 : ℝ) ^ l0) =
        (n : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ) * (2 / 3 : ℝ) ^ l0) := by
      rw [sub_eq_add_neg, Real.rpow_add hn_pos, Real.rpow_one, neg_mul]
    rw [hpow_split, hn_split, lt_div_iff₀ (by positivity)]
    calc
      (n : ℝ) * (2 : ℝ) ^ (2 * l0)
          = (16 / 25 : ℝ) * (n : ℝ) * ((25 / 16 : ℝ) * (2 : ℝ) ^ (2 * l0)) := by ring
      _ < (16 / 25 : ℝ) * (n : ℝ) *
            (α ^ (2 - (2 / 3 : ℝ) ^ l0) * (n : ℝ) ^ (-(1 / 2 : ℝ) * (2 / 3 : ℝ) ^ l0)) := by
          gcongr
      _ = (16 / 25 : ℝ) * (α ^ (2 - (2 / 3 : ℝ) ^ l0) *
            ((n : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ) * (2 / 3 : ℝ) ^ l0))) := by ring
  refine hmid.trans_le ?_
  gcongr

end RecursionUnrolling

end Papers.arxiv_2210_10259
