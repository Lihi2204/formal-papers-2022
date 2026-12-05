module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prashanth Amireddy, Ankit Garg, Neeraj
   Kayal, Chandan Saha, Bhargav Thankey, "Low-depth arithmetic circuit lower bounds via shifted
   partials", arXiv:2211.07691, https://arxiv.org/abs/2211.07691. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_07691.Prelims
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Bertrand

/-!
# Quantitative Parameter Bounds and Explicit Hard `NW` Polynomial

Formalization of Claim `clm: bounds on ell` and Lemma 4.8 (`lemma:NW_hard_poly`,
`sec_low_depth_lb.tex:244-247`, `app_low_depth_lb.tex:111-208`) of `arXiv:2211.07691`:

- `exists_bertrand_prime_in_range`: Bertrand's postulate prime `q ∈ [⌊n / (2d)⌋, ⌊n / d⌋]` with
  `q * d ≥ n / 4` and `d ≤ q`.
- `nw_param_bounds` (Claim `clm: bounds on ell`): quantitative bounds `n₀ ≤ N / (32768 * d)`,
  `32000 * d^2 ≤ ℓ`, and `ℓ ≤ N / 1000` for `120 ≤ d ≤ (1/150) * (log₂ n / log₂ log₂ n)²` and
  `k ∈ [d / 30, d / 2 - √d / 8]`.
- `nwPoly_hard_sp` (Lemma 4.8, `lemma:NW_hard_poly`): for any prime `q ∈ [⌊n/(2d)⌋, ⌊n/d⌋]` and
  any variable numbering `e : Fin d × Fin q ≃ Fin (q * d)`,
  `SP_{k, ℓ}(rename e (nwPoly K q d k)) ≥ 360^(-d) * M(q * d, k) * M(q * d, ℓ)`.
-/

public section

namespace Papers.arxiv_2211_07691

open MvPolynomial

variable {K : Type*} [Field K]

/-! ### Quantitative parameter bounds (Claim `clm: bounds on ell`) -/

section ParamBounds

/-- Under `120 ≤ d ≤ (1/150) * (log₂ n / log₂ log₂ n)²`, we necessarily have
`1000 ≤ log₂ n` (and hence `2 ^ 1000 ≤ n`). -/
theorem logb_two_ge_1000_of_deg_bound {n d : ℕ} (hd_lo : 120 ≤ d)
    (hd_hi : (d : ℝ) ≤ (1 / 150 : ℝ) * (Real.logb 2 n / Real.logb 2 (Real.logb 2 n)) ^ 2) :
    (1000 : ℝ) ≤ Real.logb 2 n := by
  have h120 : (120 : ℝ) ≤ d := by exact_mod_cast hd_lo
  have hsq : (18000 : ℝ) ≤ (Real.logb 2 n / Real.logb 2 (Real.logb 2 n)) ^ 2 := by linarith
  by_contra hlt
  push Not at hlt
  by_cases hn2 : n ≤ 2
  · have hlog0 : Real.logb 2 (Real.logb 2 n) = 0 := by
      interval_cases n <;> simp [Real.logb_zero, Real.logb_one, Real.logb_self_eq_one]
    rw [hlog0, div_zero] at hsq
    norm_num at hsq
  · by_cases hn3 : n = 3
    · subst hn3
      have hl_lo : (3 / 2 : ℝ) ≤ Real.logb 2 (3 : ℝ) := by
        rw [Real.le_logb_iff_rpow_le (by norm_num) (by norm_num)]
        have h1 : ((2 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = 8 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          norm_num
        nlinarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (3 / 2 : ℝ)]
      have hl_hi : Real.logb 2 (3 : ℝ) ≤ 2 := by
        rw [Real.logb_le_iff_le_rpow (by norm_num) (by norm_num)]
        norm_num
      have hll_lo : (1 / 2 : ℝ) ≤ Real.logb 2 (Real.logb 2 (3 : ℝ)) := by
        have h1 : (1 / 2 : ℝ) ≤ Real.logb 2 (3 / 2 : ℝ) := by
          rw [Real.le_logb_iff_rpow_le (by norm_num) (by norm_num)]
          have h2 : ((2 : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = 2 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
            norm_num
          nlinarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (1 / 2 : ℝ)]
        exact h1.trans (Real.logb_le_logb_of_le (by norm_num) (by norm_num) hl_lo)
      have hdiv : Real.logb 2 (3 : ℝ) / Real.logb 2 (Real.logb 2 (3 : ℝ)) ≤ 4 := by
        rw [div_le_iff₀ (by linarith)]
        linarith
      have hdiv_nn : 0 ≤ Real.logb 2 (3 : ℝ) / Real.logb 2 (Real.logb 2 (3 : ℝ)) :=
        div_nonneg (by linarith) (by linarith)
      have hsq2 : (Real.logb 2 (3 : ℝ) / Real.logb 2 (Real.logb 2 (3 : ℝ))) ^ 2 ≤ 16 := by
        nlinarith
      push_cast at hsq
      linarith
    · have hn4 : 4 ≤ n := by omega
      have hL2 : (2 : ℝ) ≤ Real.logb 2 n := by
        have h1 : (2 : ℝ) = Real.logb 2 (4 : ℝ) := by
          rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
            Real.logb_self_eq_one (by norm_num)]
          ring
        calc (2 : ℝ) = Real.logb 2 (4 : ℝ) := h1
          _ ≤ Real.logb 2 n :=
              Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num : (0 : ℝ) < 4)
                (show (4 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn4)
      set L := Real.logb 2 n
      have hL_pos : 0 < L := by linarith
      have hLL1 : (1 : ℝ) ≤ Real.logb 2 L := by
        have h1 : (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
        rw [h1]
        exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) hL2
      have hratio_le : L / Real.logb 2 L ≤ 125 := by
        by_cases h16 : L < 16
        · rw [div_le_iff₀ (by linarith)]; linarith
        · push Not at h16
          by_cases h256 : L < 256
          · have hLL4 : (4 : ℝ) ≤ Real.logb 2 L := by
              have h1 : (4 : ℝ) = Real.logb 2 (16 : ℝ) := by
                rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.logb_pow,
                  Real.logb_self_eq_one (by norm_num)]
                ring
              rw [h1]
              exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) h16
            rw [div_le_iff₀ (by linarith)]; linarith
          · push Not at h256
            have hLL8 : (8 : ℝ) ≤ Real.logb 2 L := by
              have h1 : (8 : ℝ) = Real.logb 2 (256 : ℝ) := by
                rw [show (256 : ℝ) = (2 : ℝ) ^ (8 : ℕ) by norm_num, Real.logb_pow,
                  Real.logb_self_eq_one (by norm_num)]
                ring
              rw [h1]
              exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) h256
            rw [div_le_iff₀ (by linarith)]; linarith
      have hnn : 0 ≤ L / Real.logb 2 L := div_nonneg (by linarith) (by linarith)
      have hsq2 : (L / Real.logb 2 L) ^ 2 ≤ 125 ^ 2 := by nlinarith
      linarith

/-- Helper: `100 * x ≤ 2 ^ x` for all `x ≥ 10` (so `log₂ L ≤ L / 100` for `L ≥ 1000`). -/
private theorem mul_100_le_rpow_two {x : ℝ} (hx : (10 : ℝ) ≤ x) :
    100 * x ≤ (2 : ℝ) ^ x := by
  have h2_10 : (2 : ℝ) ^ (10 : ℝ) = 1024 := by
    rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
  have hsub : 0 ≤ x - 10 := by linarith
  have hlog2 : (69 / 100 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hstep : 1 + (x - 10) * Real.log 2 ≤ (2 : ℝ) ^ (x - 10) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [Real.add_one_le_exp (Real.log 2 * (x - 10))]
  have hpow : (2 : ℝ) ^ x = (2 : ℝ) ^ (10 : ℝ) * (2 : ℝ) ^ (x - 10) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1; ring
  rw [hpow, h2_10]
  nlinarith

/-- Helper: `log₂ L ≤ L / 100` for `L ≥ 1000`. -/
theorem logb_two_le_div_hundred {L : ℝ} (hL : (1000 : ℝ) ≤ L) :
    Real.logb 2 L ≤ L / 100 := by
  rw [Real.logb_le_iff_le_rpow (by norm_num) (by linarith)]
  have h := mul_100_le_rpow_two (show (10 : ℝ) ≤ L / 100 by linarith)
  linarith

/-- Helper: under `120 ≤ d ≤ (1/150) * (log₂ n / log₂ log₂ n)²`, we have `d ^ 4 ≤ n`. -/
theorem deg_pow_four_le_n {n d : ℕ} (hd_lo : 120 ≤ d)
    (hd_hi : (d : ℝ) ≤ (1 / 150 : ℝ) * (Real.logb 2 n / Real.logb 2 (Real.logb 2 n)) ^ 2) :
    d ^ 4 ≤ n := by
  set L := Real.logb 2 n
  have hL : (1000 : ℝ) ≤ L := logb_two_ge_1000_of_deg_bound hd_lo hd_hi
  have hLL : (1 : ℝ) ≤ Real.logb 2 L := by
    rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by linarith)
  have hd_le_L2 : (d : ℝ) ≤ L ^ 2 := by
    have hdiv : L / Real.logb 2 L ≤ L := div_le_self (by linarith) hLL
    have hsq : (L / Real.logb 2 L) ^ 2 ≤ L ^ 2 :=
      pow_le_pow_left₀ (div_nonneg (by linarith) (by linarith)) hdiv 2
    linarith
  have hd4_le_L8 : (d : ℝ) ^ 4 ≤ L ^ 8 :=
    pow_le_pow_left₀ (Nat.cast_nonneg d) hd_le_L2 4 |>.trans (by ring_nf; rfl)
  have hL_le_2 : L ≤ (2 : ℝ) ^ (L / 8) := by
    have h := mul_100_le_rpow_two (show (10 : ℝ) ≤ L / 8 by linarith)
    linarith
  have hL8_le : L ^ 8 ≤ (2 : ℝ) ^ L := by
    calc L ^ 8 ≤ ((2 : ℝ) ^ (L / 8)) ^ 8 := pow_le_pow_left₀ (by linarith) hL_le_2 8
      _ = (2 : ℝ) ^ L := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          congr 1; ring
  have hn_pos : (0 : ℝ) < n := by
    by_contra h
    push Not at h
    have hn0 : n = 0 := by exact_mod_cast le_antisymm h (Nat.cast_nonneg n)
    subst hn0
    simp [L, Real.logb_zero] at hL
    norm_num at hL
  have h2L : (2 : ℝ) ^ L = (n : ℝ) := Real.rpow_logb (by norm_num) (by norm_num) hn_pos
  have hd4R : ((d ^ 4 : ℕ) : ℝ) ≤ (n : ℝ) := by
    push_cast
    exact (hd4_le_L8.trans hL8_le).trans_eq h2L
  exact_mod_cast hd4R

/-- Helper: `100 * d ^ 2 ≤ d ^ 4` whenever `120 ≤ d`. -/
theorem mul_100_sq_le_pow_four {d : ℕ} (hd : 120 ≤ d) : 100 * d ^ 2 ≤ d ^ 4 := by
  have h1 : 100 ≤ d ^ 2 := by nlinarith
  calc 100 * d ^ 2 ≤ d ^ 2 * d ^ 2 := Nat.mul_le_mul_right (d ^ 2) h1
    _ = d ^ 4 := by ring

/-- Existence of a prime `q ∈ [⌊n / (2d)⌋, ⌊n / d⌋]` via Bertrand's postulate
(`sec_low_depth_lb.tex:245`), satisfying `n / 4 ≤ q * d ≤ n` and `d ≤ q`. -/
theorem exists_bertrand_prime_in_range {n d : ℕ} (hd_lo : 120 ≤ d)
    (hd_hi : (d : ℝ) ≤ (1 / 150 : ℝ) * (Real.logb 2 n / Real.logb 2 (Real.logb 2 n)) ^ 2) :
    ∃ q : ℕ, q.Prime ∧ n / (2 * d) ≤ q ∧ q ≤ n / d ∧ n ≤ 4 * (q * d) ∧ d ≤ q := by
  have hd4 : d ^ 4 ≤ n := deg_pow_four_le_n hd_lo hd_hi
  have h100d2 : 100 * d ^ 2 ≤ n := (mul_100_sq_le_pow_four hd_lo).trans hd4
  have hm_pos : 1 ≤ n / (2 * d) := Nat.div_pos (by nlinarith) (by omega)
  obtain ⟨q, hqp, hq_gt, hq_le⟩ := Nat.exists_prime_lt_and_le_two_mul (n / (2 * d)) (by omega)
  have hq_le_nd : q ≤ n / d := by
    have h1 : 2 * (n / (2 * d)) ≤ n / d := by
      rw [Nat.le_div_iff_mul_le (by omega)]
      have h2 := Nat.mul_div_le n (2 * d)
      linarith
    exact hq_le.trans h1
  have h4qd : n ≤ 4 * (q * d) := by
    have h1 : n < (2 * d) * (n / (2 * d) + 1) := by
      have := Nat.div_add_mod n (2 * d)
      have := Nat.mod_lt n (show 0 < 2 * d by omega)
      nlinarith
    have h2 : n / (2 * d) + 1 ≤ q := hq_gt
    nlinarith
  have hd_le_q : d ≤ q := by
    have h1 : 2 * d ≤ n / (2 * d) := by
      rw [Nat.le_div_iff_mul_le (by omega)]
      nlinarith
    omega
  exact ⟨q, hqp, hq_gt.le, hq_le_nd, h4qd, hd_le_q⟩

/-- **Claim `clm: bounds on ell`** (`app_low_depth_lb.tex:115-136`) in explicit quantitative form:
for `120 ≤ d ≤ (1/150) * (log₂ n / log₂ log₂ n)²`, `n / 4 ≤ N ≤ n`, `d ≤ 30 * k`, and
`k ≤ d / 2 - √d / 8`, letting `n₀_real = 2 * (d - k) * (N / k) ^ (k / (d - k))` and
`ℓ = ⌊N * d / n₀_real⌋.toNat`:
1. `n₀_real ≤ N / (32768 * d)` (so `n₀_real ≤ q / 32768` when `N = q * d` and `n₀_real ≤ n / 2`
   when `N = n`);
2. `32000 * d ^ 2 ≤ ℓ`;
3. `(ℓ : ℝ) ≤ N / 1000`. -/
theorem nw_param_bounds {n N d k : ℕ} (hd_lo : 120 ≤ d)
    (hd_hi : (d : ℝ) ≤ (1 / 150 : ℝ) * (Real.logb 2 n / Real.logb 2 (Real.logb 2 n)) ^ 2)
    (hN_lo : n ≤ 4 * N) (hN_hi : N ≤ n)
    (hk_lo : d ≤ 30 * k) (hk_hi : (k : ℝ) ≤ (d : ℝ) / 2 - Real.sqrt d / 8) :
    let n₀ : ℝ := 2 * ((d - k : ℕ) : ℝ) * ((N : ℝ) / (k : ℝ)) ^ ((k : ℝ) / ((d - k : ℕ) : ℝ))
    let ℓ : ℕ := ⌊(N : ℝ) * (d : ℝ) / n₀⌋.toNat
    0 < n₀ ∧ n₀ ≤ (N : ℝ) / (32768 * (d : ℝ)) ∧
    32000 * d ^ 2 ≤ ℓ ∧ (ℓ : ℝ) ≤ (N : ℝ) / 1000 := by
  dsimp only
  set L := Real.logb 2 n
  have hL : (1000 : ℝ) ≤ L := logb_two_ge_1000_of_deg_bound hd_lo hd_hi
  have hd4 : d ^ 4 ≤ n := deg_pow_four_le_n hd_lo hd_hi
  have h100d2 : 100 * d ^ 2 ≤ n := (mul_100_sq_le_pow_four hd_lo).trans hd4
  have hk_pos : 4 ≤ k := by omega
  have hsq_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr (by positivity)
  have h2k_le : 2 * k ≤ d := by
    have : (2 * k : ℝ) ≤ d := by linarith
    exact_mod_cast this
  have hdk_pos : 0 < d - k := by omega
  have hN_pos : 0 < N := by nlinarith
  have hN_ge_d : d ≤ N := by nlinarith
  have hk_le_N : k ≤ N := by omega
  have hNk_ge1 : (1 : ℝ) ≤ (N : ℝ) / (k : ℝ) := by
    rw [one_le_div (by exact_mod_cast (show 0 < k by omega))]
    exact_mod_cast hk_le_N
  set n₀ : ℝ := 2 * ((d - k : ℕ) : ℝ) * ((N : ℝ) / (k : ℝ)) ^ ((k : ℝ) / ((d - k : ℕ) : ℝ))
  have hn₀_pos : 0 < n₀ := by positivity
  -- Lower bound `log₂ (N / k) ≥ 0.97 * L`.
  have hlogNk : (97 / 100 : ℝ) * L ≤ Real.logb 2 ((N : ℝ) / (k : ℝ)) := by
    have hNR_pos : (0 : ℝ) < N := by exact_mod_cast hN_pos
    have hkR_pos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    have hnR_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hlogN : L - 2 ≤ Real.logb 2 N := by
      have h1 : (n : ℝ) / 4 ≤ (N : ℝ) := by
        have hN_loR : (n : ℝ) ≤ 4 * (N : ℝ) := by exact_mod_cast hN_lo
        linarith
      have h2 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) h1
      rw [Real.logb_div hnR_pos.ne' (by norm_num),
        show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
        Real.logb_self_eq_one (by norm_num)] at h2
      push_cast at h2
      linarith
    have hlogk : Real.logb 2 k ≤ 2 * Real.logb 2 L := by
      have hLL1 : (1 : ℝ) ≤ Real.logb 2 L := by
        rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
        exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by linarith)
      have hk_le_L2 : (k : ℝ) ≤ L ^ 2 := by
        have h1 : (k : ℝ) ≤ d := by exact_mod_cast (show k ≤ d by omega)
        have hdiv : L / Real.logb 2 L ≤ L := div_le_self (by linarith) hLL1
        have hsq : (L / Real.logb 2 L) ^ 2 ≤ L ^ 2 :=
          pow_le_pow_left₀ (div_nonneg (by linarith) (by linarith)) hdiv 2
        linarith
      calc Real.logb 2 k ≤ Real.logb 2 (L ^ 2) :=
            Real.logb_le_logb_of_le (by norm_num) hkR_pos hk_le_L2
        _ = 2 * Real.logb 2 L := by rw [Real.logb_pow]; ring
    have hLL_small : Real.logb 2 L ≤ L / 100 := logb_two_le_div_hundred hL
    rw [Real.logb_div hNR_pos.ne' hkR_pos.ne']
    linarith
  -- Upper bound `n₀ ≤ N / (32768 * d)`.
  have hn₀_ub : n₀ ≤ (N : ℝ) / (32768 * (d : ℝ)) := by
    have hLL_pos : 0 < Real.logb 2 L := Real.logb_pos (by norm_num) (by linarith)
    have hsqd_ge10 : (10 : ℝ) ≤ Real.sqrt d := by
      have : (10 : ℝ) ^ 2 ≤ d := by norm_num; exact_mod_cast (show 100 ≤ d by omega)
      calc (10 : ℝ) = Real.sqrt ((10 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ ≤ Real.sqrt d := Real.sqrt_le_sqrt this
    have hgap : (1 : ℝ) / ((5 / 2 : ℝ) * Real.sqrt d) ≤ 1 - (k : ℝ) / ((d - k : ℕ) : ℝ) := by
      have hdkR : ((d - k : ℕ) : ℝ) = (d : ℝ) - (k : ℝ) := Nat.cast_sub (by omega)
      have hdkR_pos : 0 < (d : ℝ) - (k : ℝ) := by rw [← hdkR]; exact_mod_cast hdk_pos
      rw [hdkR, one_sub_div hdkR_pos.ne', div_le_div_iff₀ (by positivity) hdkR_pos]
      have hd2k : Real.sqrt d / 4 ≤ (d : ℝ) - 2 * (k : ℝ) := by linarith
      have hsq2 : Real.sqrt d * Real.sqrt d = (d : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg d)
      have h1 : (5 / 2 : ℝ) * Real.sqrt d - 1 / 2 ≥ 0 := by linarith
      have h2 : ((5 / 2 : ℝ) * Real.sqrt d - 1 / 2) * (Real.sqrt d / 4) ≤
          ((5 / 2 : ℝ) * Real.sqrt d - 1 / 2) * ((d : ℝ) - 2 * (k : ℝ)) :=
        mul_le_mul_of_nonneg_left hd2k h1
      nlinarith
    have hsqd_ub : Real.sqrt d ≤ (1 / 12 : ℝ) * (L / Real.logb 2 L) := by
      have h1 : (d : ℝ) ≤ ((1 / 12 : ℝ) * (L / Real.logb 2 L)) ^ 2 := by
        have hsq_nn : 0 ≤ (L / Real.logb 2 L) ^ 2 := sq_nonneg _
        have hcoeff : (1 / 150 : ℝ) ≤ (1 / 12 : ℝ) ^ 2 := by norm_num
        nlinarith
      calc Real.sqrt d ≤ Real.sqrt (((1 / 12 : ℝ) * (L / Real.logb 2 L)) ^ 2) :=
            Real.sqrt_le_sqrt h1
        _ = (1 / 12 : ℝ) * (L / Real.logb 2 L) :=
            Real.sqrt_sq (by positivity)
    have hexp_lb : (9 / 2 : ℝ) * Real.logb 2 L ≤
        Real.logb 2 ((N : ℝ) / (k : ℝ)) * (1 - (k : ℝ) / ((d - k : ℕ) : ℝ)) := by
      have h1 : (9 / 2 : ℝ) * Real.logb 2 L ≤
          (97 / 100 : ℝ) * L / ((5 / 2 : ℝ) * Real.sqrt d) := by
        rw [le_div_iff₀ (by positivity)]
        have hmul := mul_le_mul_of_nonneg_left hsqd_ub
          (show (0 : ℝ) ≤ (9 / 2 : ℝ) * Real.logb 2 L * (5 / 2 : ℝ) by positivity)
        have hsimpl : (9 / 2 : ℝ) * Real.logb 2 L * (5 / 2 : ℝ) *
            ((1 / 12 : ℝ) * (L / Real.logb 2 L)) = (15 / 16 : ℝ) * L := by
          field_simp [hLL_pos.ne']
          ring
        linarith
      have h2 : (97 / 100 : ℝ) * L / ((5 / 2 : ℝ) * Real.sqrt d) ≤
          Real.logb 2 ((N : ℝ) / (k : ℝ)) * (1 / ((5 / 2 : ℝ) * Real.sqrt d)) := by
        rw [div_eq_mul_inv, one_div]
        exact mul_le_mul_of_nonneg_right hlogNk (by positivity)
      have h3 : Real.logb 2 ((N : ℝ) / (k : ℝ)) * (1 / ((5 / 2 : ℝ) * Real.sqrt d)) ≤
          Real.logb 2 ((N : ℝ) / (k : ℝ)) * (1 - (k : ℝ) / ((d - k : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left hgap (by linarith)
      linarith
    have hpow_lb : 58 * 32768 * (d : ℝ) ≤
        ((N : ℝ) / (k : ℝ)) ^ (1 - (k : ℝ) / ((d - k : ℕ) : ℝ)) := by
      have hL_pow : (2 : ℝ) ^ ((9 / 2 : ℝ) * Real.logb 2 L) = L ^ (9 / 2 : ℝ) := by
        rw [mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          Real.rpow_logb (by norm_num) (by norm_num) (by linarith)]
      have hNk_pow : (2 : ℝ) ^ (Real.logb 2 ((N : ℝ) / (k : ℝ)) *
          (1 - (k : ℝ) / ((d - k : ℕ) : ℝ))) =
          ((N : ℝ) / (k : ℝ)) ^ (1 - (k : ℝ) / ((d - k : ℕ) : ℝ)) := by
        rw [Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          Real.rpow_logb (by norm_num) (by norm_num) (by positivity)]
      have hL92 : L ^ (4 : ℕ) ≤ L ^ (9 / 2 : ℝ) := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      have hd_le_L2 : (d : ℝ) ≤ L ^ 2 / 150 := by
        have hLL1 : (1 : ℝ) ≤ Real.logb 2 L := by
          rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
          exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by linarith)
        have hdiv : L / Real.logb 2 L ≤ L := div_le_self (by linarith) hLL1
        have hsq : (L / Real.logb 2 L) ^ 2 ≤ L ^ 2 :=
          pow_le_pow_left₀ (div_nonneg (by linarith) (by linarith)) hdiv 2
        linarith
      have hconst : 58 * 32768 * (d : ℝ) ≤ L ^ (4 : ℕ) := by
        have hL2_ge : (1000000 : ℝ) ≤ L ^ 2 := by nlinarith
        have hL4 : L ^ (4 : ℕ) = L ^ 2 * L ^ 2 := by ring
        rw [hL4]
        nlinarith
      calc 58 * 32768 * (d : ℝ) ≤ L ^ (4 : ℕ) := hconst
        _ ≤ L ^ (9 / 2 : ℝ) := hL92
        _ = (2 : ℝ) ^ ((9 / 2 : ℝ) * Real.logb 2 L) := hL_pow.symm
        _ ≤ (2 : ℝ) ^ (Real.logb 2 ((N : ℝ) / (k : ℝ)) *
            (1 - (k : ℝ) / ((d - k : ℕ) : ℝ))) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_lb
        _ = ((N : ℝ) / (k : ℝ)) ^ (1 - (k : ℝ) / ((d - k : ℕ) : ℝ)) := hNk_pow
    have hsplit : ((N : ℝ) / (k : ℝ)) ^ ((k : ℝ) / ((d - k : ℕ) : ℝ)) *
        ((N : ℝ) / (k : ℝ)) ^ (1 - (k : ℝ) / ((d - k : ℕ) : ℝ)) = (N : ℝ) / (k : ℝ) := by
      rw [← Real.rpow_add (by positivity)]
      simp
    have h2dk : 2 * ((d - k : ℕ) : ℝ) * ((N : ℝ) / (k : ℝ)) ≤ 58 * (N : ℝ) := by
      have hdk29 : d - k ≤ 29 * k := by omega
      have hdk29R : ((d - k : ℕ) : ℝ) ≤ 29 * (k : ℝ) := by exact_mod_cast hdk29
      have hkR_pos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
      have h1 : 2 * ((d - k : ℕ) : ℝ) * ((N : ℝ) / (k : ℝ)) =
          (2 * ((d - k : ℕ) : ℝ) / (k : ℝ)) * (N : ℝ) := by ring
      rw [h1]
      have h2 : 2 * ((d - k : ℕ) : ℝ) / (k : ℝ) ≤ 58 := by
        rw [div_le_iff₀ hkR_pos]; linarith
      exact mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg N)
    rw [le_div_iff₀ (by positivity)]
    have hmul : n₀ * (58 * 32768 * (d : ℝ)) ≤ 58 * (N : ℝ) := by
      calc n₀ * (58 * 32768 * (d : ℝ))
          ≤ n₀ * ((N : ℝ) / (k : ℝ)) ^ (1 - (k : ℝ) / ((d - k : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left hpow_lb hn₀_pos.le
        _ = 2 * ((d - k : ℕ) : ℝ) * (((N : ℝ) / (k : ℝ)) ^ ((k : ℝ) / ((d - k : ℕ) : ℝ)) *
            ((N : ℝ) / (k : ℝ)) ^ (1 - (k : ℝ) / ((d - k : ℕ) : ℝ))) := by dsimp only [n₀]; ring
        _ = 2 * ((d - k : ℕ) : ℝ) * ((N : ℝ) / (k : ℝ)) := by rw [hsplit]
        _ ≤ 58 * (N : ℝ) := h2dk
    linarith
  set ℓ : ℕ := ⌊(N : ℝ) * (d : ℝ) / n₀⌋.toNat
  have hℓ_ge : 32000 * d ^ 2 ≤ ℓ := by
    have hratio : (32768 : ℝ) * (d : ℝ) ^ 2 ≤ (N : ℝ) * (d : ℝ) / n₀ := by
      rw [le_div_iff₀ hn₀_pos]
      have h1 := (le_div_iff₀ (show (0 : ℝ) < 32768 * d by positivity)).mp hn₀_ub
      have h2 := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α := ℝ) d)
      linarith
    have hfloor : ((32000 * d ^ 2 : ℕ) : ℤ) ≤ ⌊(N : ℝ) * (d : ℝ) / n₀⌋ := by
      rw [Int.le_floor]
      push_cast
      have : (d : ℝ) ^ 2 ≥ 0 := sq_nonneg _
      linarith
    omega
  have hℓ_le : (ℓ : ℝ) ≤ (N : ℝ) / 1000 := by
    have hℓ_le_real : (ℓ : ℝ) ≤ (N : ℝ) * (d : ℝ) / n₀ := by
      have hnn : 0 ≤ (N : ℝ) * (d : ℝ) / n₀ := by positivity
      have hcast : (ℓ : ℝ) = (⌊(N : ℝ) * (d : ℝ) / n₀⌋ : ℝ) := by
        dsimp only [ℓ]
        exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.mpr hnn)
      rw [hcast]
      exact Int.floor_le _
    refine hℓ_le_real.trans ?_
    rw [div_le_div_iff₀ hn₀_pos (by norm_num : (0 : ℝ) < 1000)]
    have h2dk : (d : ℝ) ≤ 2 * ((d - k : ℕ) : ℝ) := by exact_mod_cast (show d ≤ 2 * (d - k) by omega)
    have hexp29 : (1 / 29 : ℝ) ≤ (k : ℝ) / ((d - k : ℕ) : ℝ) := by
      rw [div_le_div_iff₀ (by norm_num) (by exact_mod_cast hdk_pos)]
      have h1 : ((d - k : ℕ) : ℝ) ≤ 29 * (k : ℝ) := by
        exact_mod_cast (show d - k ≤ 29 * k by omega)
      linarith
    have hpow29 : (1000 : ℝ) ≤ ((N : ℝ) / (k : ℝ)) ^ ((k : ℝ) / ((d - k : ℕ) : ℝ)) := by
      have h1 : (10 : ℝ) ≤ Real.logb 2 ((N : ℝ) / (k : ℝ)) * (1 / 29 : ℝ) := by linarith
      have h2 : (1000 : ℝ) ≤ (2 : ℝ) ^ (10 : ℝ) := by
        rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
      have h3 : (2 : ℝ) ^ (Real.logb 2 ((N : ℝ) / (k : ℝ)) * (1 / 29 : ℝ)) =
          ((N : ℝ) / (k : ℝ)) ^ (1 / 29 : ℝ) := by
        rw [Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          Real.rpow_logb (by norm_num) (by norm_num) (by positivity)]
      calc (1000 : ℝ) ≤ (2 : ℝ) ^ (10 : ℝ) := h2
        _ ≤ (2 : ℝ) ^ (Real.logb 2 ((N : ℝ) / (k : ℝ)) * (1 / 29 : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
        _ = ((N : ℝ) / (k : ℝ)) ^ (1 / 29 : ℝ) := h3
        _ ≤ ((N : ℝ) / (k : ℝ)) ^ ((k : ℝ) / ((d - k : ℕ) : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le hNk_ge1 hexp29
    have hn₀_ge : 1000 * (d : ℝ) ≤ n₀ := by dsimp only [n₀]; nlinarith
    nlinarith [Nat.cast_nonneg (α := ℝ) N]
  exact ⟨hn₀_pos, hn₀_ub, hℓ_ge, hℓ_le⟩

end ParamBounds

/-! ### Lemma 4.8: `NW_{q, d, k}` as a hard polynomial for `SP` -/

section NWHardPoly

/-- Finset Bonferroni lower bound:
`∑ a ∈ s, (f a).card ≤ (s.biUnion f).card + ∑ a ∈ s, ∑ b ∈ s.erase a, (f a ∩ f b).card`. -/
private theorem card_biUnion_bonferroni {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset α) (f : α → Finset β) :
    ∑ a ∈ s, (f a).card ≤
      (s.biUnion f).card + ∑ a ∈ s, ∑ b ∈ s.erase a, (f a ∩ f b).card := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.biUnion_insert]
    have hunion : (f a ∪ s.biUnion f).card + (f a ∩ s.biUnion f).card =
        (f a).card + (s.biUnion f).card := Finset.card_union_add_card_inter _ _
    have hinter : (f a ∩ s.biUnion f).card ≤ ∑ b ∈ s, (f a ∩ f b).card := by
      have heq : f a ∩ s.biUnion f = s.biUnion fun b => f a ∩ f b := by
        ext x
        simp only [Finset.mem_inter, Finset.mem_biUnion]
        constructor
        · rintro ⟨hx, b, hb, hxb⟩; exact ⟨b, hb, hx, hxb⟩
        · rintro ⟨b, hb, hx, hxb⟩; exact ⟨hx, b, hb, hxb⟩
      rw [heq]
      exact Finset.card_biUnion_le
    have hsum_er :
        ∑ x ∈ insert a s, ∑ y ∈ (insert a s).erase x, (f x ∩ f y).card =
        ∑ b ∈ s, (f a ∩ f b).card +
          ∑ x ∈ s, ((f x ∩ f a).card + ∑ y ∈ s.erase x, (f x ∩ f y).card) := by
      rw [Finset.sum_insert ha, Finset.erase_insert ha]
      congr 1
      refine Finset.sum_congr rfl fun x hx => ?_
      have hne : a ≠ x := fun h => ha (h ▸ hx)
      have her : (insert a s).erase x = insert a (s.erase x) := Finset.erase_insert_of_ne hne
      rw [her, Finset.sum_insert (fun h => ha (Finset.mem_of_mem_erase h))]
    rw [hsum_er, Finset.sum_add_distrib]
    omega

/-- Convert a coefficient vector `c : Fin k → ZMod q` to the corresponding univariate polynomial
of degree `< k`. -/
private noncomputable def coeffToPoly {q k : ℕ} (c : Fin k → ZMod q) : Polynomial (ZMod q) :=
  ∑ j : Fin k, Polynomial.C (c j) * Polynomial.X ^ (j : ℕ)

private theorem coeff_coeffToPoly {q k : ℕ} (c : Fin k → ZMod q) (m : ℕ) :
    (coeffToPoly c).coeff m = if h : m < k then c ⟨m, h⟩ else 0 := by
  rw [← Polynomial.lcoeff_apply, coeffToPoly, map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨m, h⟩]
    · simp
    · intro j _ hne
      have hval : m ≠ (j : ℕ) := fun heq => hne (Fin.ext heq.symm)
      simp [hval]
    · simp
  · refine Finset.sum_eq_zero fun j _ => ?_
    have hval : m ≠ (j : ℕ) := by omega
    simp [hval]

private theorem eval_coeffToPoly {q k : ℕ} (c : Fin k → ZMod q) (x : ZMod q) :
    (coeffToPoly c).eval x = ∑ j : Fin k, c j * x ^ (j : ℕ) := by
  change (Polynomial.evalRingHom x) (coeffToPoly c) = _
  rw [coeffToPoly, map_sum]
  simp

private theorem natDegree_coeffToPoly_lt {q k : ℕ} (hk : 0 < k) (c : Fin k → ZMod q) :
    (coeffToPoly c).natDegree < k := by
  by_cases h0 : coeffToPoly c = 0
  · rw [h0, Polynomial.natDegree_zero]; exact hk
  · rw [Polynomial.natDegree_lt_iff_degree_lt h0, Polynomial.degree_lt_iff_coeff_zero]
    intro m hm
    rw [coeff_coeffToPoly]
    have hnot : ¬ (m < k) := not_lt.mpr hm
    simp [hnot]

private theorem coeffToPoly_injective {q k : ℕ} :
    Function.Injective (coeffToPoly (q := q) (k := k)) := by
  intro c₁ c₂ h
  funext j
  have hc := congrArg (fun p : Polynomial (ZMod q) => p.coeff j.1) h
  simpa [coeff_coeffToPoly, j.isLt] using hc

/-- Helper: `M(N, ℓ - m) / M(N, ℓ) ≤ (ℓ / (N - 1)) ^ m` for `N ≥ 2` and `m ≤ ℓ`. -/
private theorem monomialCount_sub_div_le {N ℓ m : ℕ} (hN : 2 ≤ N) (hm : m ≤ ℓ) :
    (monomialCount N (ℓ - m) : ℝ) / (monomialCount N ℓ : ℝ) ≤
      ((ℓ : ℝ) / ((N - 1 : ℕ) : ℝ)) ^ m := by
  have hN_pos : 0 < N := by omega
  induction m with
  | zero =>
    have hpos : (0 : ℝ) < monomialCount N ℓ := by exact_mod_cast monomialCount_pos hN_pos ℓ
    simp [div_self hpos.ne']
  | succ m ih =>
    have hstep : (monomialCount N (ℓ - (m + 1)) : ℝ) / (monomialCount N (ℓ - m) : ℝ) ≤
        (ℓ : ℝ) / ((N - 1 : ℕ) : ℝ) := by
      have hsub : ℓ - m = (ℓ - (m + 1)) + 1 := by omega
      have hM_id : ((ℓ - (m + 1)) + 1) * monomialCount N ((ℓ - (m + 1)) + 1) =
          (N + (ℓ - (m + 1))) * monomialCount N (ℓ - (m + 1)) := by
        rw [monomialCount_eq_choose, monomialCount_eq_choose]
        have h1 : N + ((ℓ - (m + 1)) + 1) - 1 = (N + (ℓ - (m + 1)) - 1) + 1 := by omega
        rw [h1, mul_comm, ← Nat.add_one_mul_choose_eq]
        have h2 : N + (ℓ - (m + 1)) - 1 + 1 = N + (ℓ - (m + 1)) := by omega
        rw [h2]
      have hM_idR : (((ℓ - m : ℕ) : ℝ)) * (monomialCount N (ℓ - m) : ℝ) =
          ((N + (ℓ - (m + 1)) : ℕ) : ℝ) * (monomialCount N (ℓ - (m + 1)) : ℝ) := by
        rw [hsub]; exact_mod_cast hM_id
      have hNm1_pos : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < N - 1 by omega)
      have hMpos : (0 : ℝ) < (monomialCount N (ℓ - m) : ℝ) := by
        exact_mod_cast monomialCount_pos hN_pos (ℓ - m)
      rw [div_le_div_iff₀ hMpos hNm1_pos]
      have hle1R : ((N - 1 : ℕ) : ℝ) ≤ ((N + (ℓ - (m + 1)) : ℕ) : ℝ) := by
        exact_mod_cast (show N - 1 ≤ N + (ℓ - (m + 1)) by omega)
      have hle2R : ((ℓ - m : ℕ) : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast Nat.sub_le ℓ m
      nlinarith [Nat.cast_nonneg (α := ℝ) (monomialCount N (ℓ - (m + 1)))]
    have hM_pos1 : (0 : ℝ) < monomialCount N (ℓ - m) := by
      exact_mod_cast monomialCount_pos hN_pos (ℓ - m)
    have hM_pos2 : (0 : ℝ) < monomialCount N ℓ := by
      exact_mod_cast monomialCount_pos hN_pos ℓ
    have hsplit : (monomialCount N (ℓ - (m + 1)) : ℝ) / (monomialCount N ℓ : ℝ) =
        ((monomialCount N (ℓ - (m + 1)) : ℝ) / (monomialCount N (ℓ - m) : ℝ)) *
        ((monomialCount N (ℓ - m) : ℝ) / (monomialCount N ℓ : ℝ)) := by
      field_simp [hM_pos1.ne', hM_pos2.ne']
    rw [hsplit, pow_succ']
    exact mul_le_mul hstep (ih (by omega)) (by positivity) (by positivity)

/-- Helper: `(N / (N - 1)) ^ m ≤ 5 / 4` whenever `10 * m ≤ N` and `2 ≤ N`. -/
private theorem div_sub_one_pow_le_five_fourths {N m : ℕ} (hN : 2 ≤ N) (hNm : 5 * m + 1 ≤ N) :
    ((N : ℝ) / ((N - 1 : ℕ) : ℝ)) ^ m ≤ (5 / 4 : ℝ) := by
  have hNm1_pos : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < N - 1 by omega)
  have h1 : (N : ℝ) / ((N - 1 : ℕ) : ℝ) = 1 + 1 / ((N - 1 : ℕ) : ℝ) := by
    have hNsub : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
      simpa using Nat.cast_sub (R := ℝ) (show 1 ≤ N by omega)
    field_simp [hNm1_pos.ne']
    linarith
  rw [h1]
  have hexp : 1 + 1 / ((N - 1 : ℕ) : ℝ) ≤ Real.exp (1 / ((N - 1 : ℕ) : ℝ)) := by
    linarith [Real.add_one_le_exp (1 / ((N - 1 : ℕ) : ℝ))]
  calc (1 + 1 / ((N - 1 : ℕ) : ℝ)) ^ m
      ≤ (Real.exp (1 / ((N - 1 : ℕ) : ℝ))) ^ m := pow_le_pow_left₀ (by positivity) hexp m
    _ = Real.exp ((m : ℝ) / ((N - 1 : ℕ) : ℝ)) := by rw [← Real.exp_nat_mul, mul_one_div]
    _ ≤ Real.exp (1 / 5 : ℝ) := by
        refine Real.exp_le_exp.mpr ?_
        rw [div_le_div_iff₀ hNm1_pos (by norm_num)]
        have h1 : 5 * m ≤ N - 1 := by omega
        have h1R : 5 * (m : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by exact_mod_cast h1
        linarith
    _ ≤ 5 / 4 := by
        have h := Real.exp_one_lt_d9
        have h5 : Real.exp 1 ≤ (5 / 4 : ℝ) ^ 5 := by norm_num; linarith
        have heq : (Real.exp (1 / 5 : ℝ)) ^ (5 : ℕ) = Real.exp 1 := by
          rw [← Real.exp_nat_mul]; norm_num
        by_contra hgt
        push Not at hgt
        have hpow5 : (5 / 4 : ℝ) ^ 5 < (Real.exp (1 / 5 : ℝ)) ^ 5 :=
          pow_lt_pow_left₀ hgt (by norm_num) (by norm_num)
        linarith

private theorem four_mul_le_two_pow {k : ℕ} (hk : 4 ≤ k) : 4 * k ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    rw [pow_succ]
    have : 4 ≤ 2 ^ m := by omega
    omega

/-- Helper: `2 * k * (q^(2k) * M(N, ℓ - (d - k))) ≤ q^k * M(N, ℓ)` under NW parameters. -/
private theorem nw_bonferroni_half_bound {q d k ℓ : ℕ} (hd10 : 10 ≤ d) (hk4 : 4 ≤ k)
    (h2k : 2 * k ≤ d) (hdk_le_ℓ : d - k ≤ ℓ) (hd_le_q : d ≤ q)
    (hℓ_le_real :
      let N := q * d
      let n₀ : ℝ := 2 * ((d - k : ℕ) : ℝ) * ((N : ℝ) / (k : ℝ)) ^ ((k : ℝ) / ((d - k : ℕ) : ℝ))
      (ℓ : ℝ) ≤ (N : ℝ) * (d : ℝ) / n₀) :
    2 * (k * (q ^ (2 * k) * monomialCount (q * d) (ℓ - (d - k)))) ≤
      q ^ k * monomialCount (q * d) ℓ := by
  dsimp only at hℓ_le_real
  set N := q * d
  set n₀ : ℝ := 2 * ((d - k : ℕ) : ℝ) * ((N : ℝ) / (k : ℝ)) ^ ((k : ℝ) / ((d - k : ℕ) : ℝ))
  have hq : 10 ≤ q := hd10.trans hd_le_q
  have hN_ge : 10 * d ≤ N := Nat.mul_le_mul_right d hq
  have hN2 : 2 ≤ N := by omega
  have hN_pos : 0 < N := by omega
  have hdk_pos : 0 < d - k := by omega
  have hn₀_pos : 0 < n₀ := by positivity
  have hM_ratio := monomialCount_sub_div_le (N := N) (ℓ := ℓ) (m := d - k) hN2 hdk_le_ℓ
  have hNm1_pow := div_sub_one_pow_le_five_fourths (N := N) (m := d - k) hN2 (by omega)
  have hℓN_pow : ((ℓ : ℝ) / (N : ℝ)) ^ (d - k) ≤ ((q : ℝ) ^ k)⁻¹ * (1 / 2 : ℝ) ^ k := by
    have hℓ_div : (ℓ : ℝ) / (N : ℝ) ≤ (d : ℝ) / n₀ := by
      rw [div_le_div_iff₀ (by exact_mod_cast hN_pos) hn₀_pos]
      have := (le_div_iff₀ hn₀_pos).mp hℓ_le_real
      linarith
    have hpow_n₀ : n₀ ^ (d - k) =
        (2 * ((d - k : ℕ) : ℝ)) ^ (d - k) * ((N : ℝ) / (k : ℝ)) ^ k := by
      dsimp only [n₀]
      rw [mul_pow, ← Real.rpow_natCast (((N : ℝ) / (k : ℝ)) ^ _), ← Real.rpow_mul (by positivity)]
      have hdk_ne : ((d - k : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hdk_pos.ne'
      rw [div_mul_cancel₀ _ hdk_ne, Real.rpow_natCast]
    have hd_le_2dk : (d : ℝ) ≤ 2 * ((d - k : ℕ) : ℝ) := by
      exact_mod_cast (show d ≤ 2 * (d - k) by omega)
    have hk_div : (k : ℝ) / (N : ℝ) ≤ (q : ℝ)⁻¹ * (1 / 2 : ℝ) := by
      have hq_pos : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
      have hd_pos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
      have hN_eq : (N : ℝ) = (q : ℝ) * (d : ℝ) := by exact_mod_cast rfl
      rw [hN_eq, div_le_iff₀ (mul_pos hq_pos hd_pos)]
      have h1 : (q : ℝ)⁻¹ * (1 / 2 : ℝ) * ((q : ℝ) * (d : ℝ)) = (d : ℝ) / 2 := by
        field_simp [hq_pos.ne']
      rw [h1]
      have : 2 * (k : ℝ) ≤ (d : ℝ) := by exact_mod_cast h2k
      linarith
    calc ((ℓ : ℝ) / (N : ℝ)) ^ (d - k)
        ≤ ((d : ℝ) / n₀) ^ (d - k) := pow_le_pow_left₀ (by positivity) hℓ_div _
      _ = (d : ℝ) ^ (d - k) / n₀ ^ (d - k) := div_pow _ _ _
      _ = ((d : ℝ) / (2 * ((d - k : ℕ) : ℝ))) ^ (d - k) * ((k : ℝ) / (N : ℝ)) ^ k := by
          rw [hpow_n₀, div_pow, div_pow, div_pow]
          field_simp [show (k : ℝ) ≠ 0 by positivity, show ((d - k : ℕ) : ℝ) ≠ 0 by positivity,
            show (N : ℝ) ≠ 0 by positivity]
      _ ≤ 1 ^ (d - k) * ((q : ℝ)⁻¹ * (1 / 2 : ℝ)) ^ k := by
          refine mul_le_mul (pow_le_pow_left₀ (by positivity) ?_ _)
            (pow_le_pow_left₀ (by positivity) hk_div _) (by positivity) (by positivity)
          rw [div_le_one (by positivity)]
          exact hd_le_2dk
      _ = ((q : ℝ) ^ k)⁻¹ * (1 / 2 : ℝ) ^ k := by
          rw [one_pow, one_mul, mul_pow, inv_pow]
  have h2k_pow : 2 * (k : ℝ) * (5 / 4 : ℝ) * (1 / 2 : ℝ) ^ k ≤ 1 := by
    have h4kR : 4 * (k : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast four_mul_le_two_pow hk4
    rw [one_div, inv_pow]
    have hpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    calc 2 * (k : ℝ) * (5 / 4 : ℝ) * ((2 : ℝ) ^ k)⁻¹
        = (5 / 8 : ℝ) * (4 * (k : ℝ)) * ((2 : ℝ) ^ k)⁻¹ := by ring
      _ ≤ (5 / 8 : ℝ) * (2 : ℝ) ^ k * ((2 : ℝ) ^ k)⁻¹ := by gcongr
      _ = 5 / 8 := by field_simp [hpos.ne']
      _ ≤ 1 := by norm_num
  have hMpos : (0 : ℝ) < monomialCount N ℓ := by exact_mod_cast monomialCount_pos hN_pos ℓ
  have hsplit_rat : ((ℓ : ℝ) / ((N - 1 : ℕ) : ℝ)) ^ (d - k) =
      ((N : ℝ) / ((N - 1 : ℕ) : ℝ)) ^ (d - k) * ((ℓ : ℝ) / (N : ℝ)) ^ (d - k) := by
    rw [← mul_pow]; congr 1
    have hN_ne : (N : ℝ) ≠ 0 := by positivity
    field_simp [hN_ne]
  have hM_bound : (monomialCount N (ℓ - (d - k)) : ℝ) ≤
      (5 / 4 : ℝ) * ((q : ℝ) ^ k)⁻¹ * (1 / 2 : ℝ) ^ k * (monomialCount N ℓ : ℝ) := by
    rw [← div_le_iff₀ hMpos]
    calc (monomialCount N (ℓ - (d - k)) : ℝ) / (monomialCount N ℓ : ℝ)
        ≤ ((ℓ : ℝ) / ((N - 1 : ℕ) : ℝ)) ^ (d - k) := hM_ratio
      _ = ((N : ℝ) / ((N - 1 : ℕ) : ℝ)) ^ (d - k) * ((ℓ : ℝ) / (N : ℝ)) ^ (d - k) := hsplit_rat
      _ ≤ (5 / 4 : ℝ) * (((q : ℝ) ^ k)⁻¹ * (1 / 2 : ℝ) ^ k) :=
          mul_le_mul hNm1_pow hℓN_pow (by positivity) (by positivity)
      _ = (5 / 4 : ℝ) * ((q : ℝ) ^ k)⁻¹ * (1 / 2 : ℝ) ^ k := by ring
  have hq2k : ((q : ℝ) ^ (2 * k)) = (q : ℝ) ^ k * (q : ℝ) ^ k := by rw [two_mul, pow_add]
  have hqk_pos : (0 : ℝ) < (q : ℝ) ^ k := by positivity
  have hreal : (2 * (k * (q ^ (2 * k) * monomialCount N (ℓ - (d - k)))) : ℝ) ≤
      (q ^ k * monomialCount N ℓ : ℝ) := by
    calc (2 * (k * (q ^ (2 * k) * monomialCount N (ℓ - (d - k)))) : ℝ)
        = 2 * (k : ℝ) * ((q : ℝ) ^ k * (q : ℝ) ^ k) * (monomialCount N (ℓ - (d - k)) : ℝ) := by
          rw [hq2k]; ring
      _ ≤ 2 * (k : ℝ) * ((q : ℝ) ^ k * (q : ℝ) ^ k) *
            ((5 / 4 : ℝ) * ((q : ℝ) ^ k)⁻¹ * (1 / 2 : ℝ) ^ k * (monomialCount N ℓ : ℝ)) := by
          gcongr
      _ = (2 * (k : ℝ) * (5 / 4 : ℝ) * (1 / 2 : ℝ) ^ k) * ((q : ℝ) ^ k * (monomialCount N ℓ : ℝ))
        := by
          field_simp [hqk_pos.ne']
      _ ≤ 1 * ((q : ℝ) ^ k * (monomialCount N ℓ : ℝ)) := by gcongr
      _ = (q ^ k * monomialCount N ℓ : ℝ) := by ring
  exact_mod_cast hreal

/-- Differentiating `nwPoly K q d k` along the first `k` coordinates of a fixed polynomial `c`
isolates its trailing `(d - k)`-variable monomial whenever `q` is prime and `k < d ≤ q`. -/
theorem nwPoly_tail_mem_pderivSet {q d k : ℕ} [Fact q.Prime] (hk : 0 < k) (hkd : k < d)
    (hdq : d ≤ q) (e : Fin d × Fin q ≃ Fin (q * d)) (c : Fin k → ZMod q) :
    (∏ i : { i : Fin d // k ≤ (i : ℕ) },
        (X (e (i.1, ⟨(∑ j : Fin k, c j * ((i.1 : ℕ) : ZMod q) ^ (j : ℕ)).val, ZMod.val_lt _⟩)) :
          MvPolynomial (Fin (q * d)) K)) ∈
      pderivSet k (rename e (nwPoly K q d k)) := by
  classical
  have : NeZero q := ⟨(Fact.out : q.Prime).ne_zero⟩
  let valOf (c' : Fin k → ZMod q) (i : Fin d) : Fin q :=
    ⟨(∑ j : Fin k, c' j * ((i : ℕ) : ZMod q) ^ (j : ℕ)).val, ZMod.val_lt _⟩
  let PrefI : Finset (Fin d) := Finset.univ.filter fun i : Fin d => (i : ℕ) < k
  have hPrefI_card : PrefI.card = k := by
    have heq : PrefI = (Finset.univ : Finset (Fin k)).image (Fin.castLE hkd.le) := by
      ext i
      simp only [PrefI, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hi; exact ⟨⟨i.1, hi⟩, Fin.ext rfl⟩
      · rintro ⟨j, rfl⟩; exact j.isLt
    rw [heq, Finset.card_image_of_injective _ (Fin.castLE_injective hkd.le), Finset.card_univ,
      Fintype.card_fin]
  let M : Multiset (Fin d × Fin q) := PrefI.val.map fun i => (i, valOf c i)
  rw [mem_pderivSet_iff]
  refine ⟨M.map e,
    by rw [Multiset.card_map, Multiset.card_map, ← Finset.card_def]; exact hPrefI_card, ?_⟩
  rw [pderivMultiset_rename e.injective, nwPoly_eq_sum, map_sum, map_sum]
  have hderiv_mono : ∀ c' : Fin k → ZMod q,
      pderivMultiset M (∏ i : Fin d, (X (i, valOf c' i) : MvPolynomial (Fin d × Fin q) K)) =
        if ∀ i ∈ PrefI, valOf c' i = valOf c i then
          ∏ i ∈ PrefIᶜ, (X (i, valOf c' i) : MvPolynomial (Fin d × Fin q) K)
        else 0 := by
    intro c'
    suffices ∀ S : Finset (Fin d),
        pderivMultiset (S.val.map fun i => (i, valOf c i))
          (∏ i : Fin d, (X (i, valOf c' i) : MvPolynomial (Fin d × Fin q) K)) =
        if ∀ i ∈ S, valOf c' i = valOf c i then
          ∏ i ∈ Sᶜ, (X (i, valOf c' i) : MvPolynomial (Fin d × Fin q) K)
        else 0 from this PrefI
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih =>
      have hval : (insert a S).val.map (fun i => (i, valOf c i)) =
          (a, valOf c a) ::ₘ S.val.map (fun i => (i, valOf c i)) := by
        rw [Finset.insert_val, Multiset.ndinsert_of_notMem ha, Multiset.map_cons]
      rw [hval, pderivMultiset_cons_apply, ih]
      split_ifs with h1 h2 h3
      · have haSc : a ∈ Sᶜ := Finset.mem_compl.mpr ha
        have hxa : valOf c' a = valOf c a := h2 a (Finset.mem_insert_self a S)
        rw [← Finset.prod_erase_mul Sᶜ _ haSc, pderiv_mul, hxa, pderiv_X_self, mul_one,
          pderiv_eq_zero_of_notMem_vars, zero_mul, zero_add]
        · congr 1
          ext u
          simp only [Finset.mem_erase, Finset.mem_compl, Finset.mem_insert, not_or]
        · intro hmem
          have hm := vars_prod (s := Sᶜ.erase a)
            (fun i => (X (i, valOf c' i) : MvPolynomial (Fin d × Fin q) K)) hmem
          rw [Finset.mem_biUnion] at hm
          obtain ⟨u, hu, hvu⟩ := hm
          rw [vars_X, Finset.mem_singleton] at hvu
          exact (Finset.mem_erase.mp hu).1 (congrArg Prod.fst hvu.symm)
      · have hne : valOf c' a ≠ valOf c a := by
          intro heq
          apply h2
          intro i hi
          rcases Finset.mem_insert.mp hi with rfl | hiS
          · exact heq
          · exact h1 i hiS
        rw [pderiv_eq_zero_of_notMem_vars]
        intro hmem
        have hm := vars_prod (s := Sᶜ)
          (fun i => (X (i, valOf c' i) : MvPolynomial (Fin d × Fin q) K)) hmem
        rw [Finset.mem_biUnion] at hm
        obtain ⟨u, hu, hvu⟩ := hm
        rw [vars_X, Finset.mem_singleton] at hvu
        have hua : u = a := congrArg Prod.fst hvu.symm
        subst hua
        exact hne (congrArg Prod.snd hvu.symm)
      · exfalso
        exact h1 fun i hi => h3 i (Finset.mem_insert_of_mem hi)
      · rw [map_zero]
  have huniq : ∀ c' : Fin k → ZMod q, (∀ i ∈ PrefI, valOf c' i = valOf c i) → c' = c := by
    intro c' hagree
    by_contra hne
    set g : Polynomial (ZMod q) := coeffToPoly c' - coeffToPoly c
    have hg0 : g ≠ 0 := sub_ne_zero.mpr (fun h => hne (coeffToPoly_injective h))
    have hdeg : g.natDegree < k := by
      have h1 := Polynomial.natDegree_sub_le (coeffToPoly c') (coeffToPoly c)
      exact lt_of_le_of_lt h1
        (max_lt (natDegree_coeffToPoly_lt hk c') (natDegree_coeffToPoly_lt hk c))
    let pts : Finset (ZMod q) := PrefI.image fun i : Fin d => ((i : ℕ) : ZMod q)
    have hpts_card : pts.card = k := by
      rw [Finset.card_image_of_injOn, hPrefI_card]
      intro i _ j _ hij
      have h1 : (i : ℕ) % q = (j : ℕ) % q := by
        simpa [ZMod.val_natCast] using congrArg ZMod.val hij
      rw [Nat.mod_eq_of_lt (lt_of_lt_of_le i.isLt hdq),
        Nat.mod_eq_of_lt (lt_of_lt_of_le j.isLt hdq)] at h1
      exact Fin.ext h1
    have hsub : pts.val ≤ g.roots := by
      rw [Multiset.le_iff_subset pts.nodup]
      intro a ha
      rw [Finset.mem_val, Finset.mem_image] at ha
      obtain ⟨i, hi, rfl⟩ := ha
      rw [Polynomial.mem_roots hg0, Polynomial.IsRoot, Polynomial.eval_sub, eval_coeffToPoly,
        eval_coeffToPoly, sub_eq_zero]
      have hv := congrArg Fin.val (hagree i hi)
      dsimp only [valOf] at hv
      exact ZMod.val_injective q hv
    have hcard_le : k ≤ g.natDegree := by
      calc k = pts.card := hpts_card.symm
        _ = pts.val.card := rfl
        _ ≤ g.roots.card := Multiset.card_le_card hsub
        _ ≤ g.natDegree := Polynomial.card_roots' g
    omega
  rw [Finset.sum_eq_single c]
  · change rename e (pderivMultiset M (∏ i : Fin d, X (i, valOf c i))) = _
    rw [hderiv_mono c]
    simp only [implies_true, ↓reduceIte, map_prod, rename_X]
    have hcompl : PrefIᶜ = Finset.univ.filter (fun i : Fin d => k ≤ (i : ℕ)) := by
      ext i
      simp only [PrefI, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
    rw [hcompl, Finset.prod_subtype (Finset.univ.filter fun i : Fin d => k ≤ (i : ℕ))
      (p := fun i : Fin d => k ≤ (i : ℕ)) (fun i => by simp)
      (fun i => (X (e (i, valOf c i)) : MvPolynomial (Fin (q * d)) K))]
  · intro c' _ hcne
    change rename e (pderivMultiset M (∏ i : Fin d, X (i, valOf c' i))) = 0
    rw [hderiv_mono c']
    split_ifs with hagree
    · exact absurd (huniq c' hagree) hcne
    · rw [map_zero]
  · simp

/-- Upper bound on the number of pairs `(c₁, c₂)` with `c₁ ≠ c₂` whose polynomials agree on
exactly `r` coordinates in `{k, …, d - 1}` (`app_low_depth_lb.tex:157-159`). -/
private theorem card_nw_pairs_with_inter_le {q d k r : ℕ} [Fact q.Prime] (hk : 0 < k) (hkd : k < d)
    (hdq : d ≤ q) (hr : r < k) :
    let evalAt (c : Fin k → ZMod q) (i : Fin d) : ZMod q :=
      ∑ j : Fin k, c j * ((i : ℕ) : ZMod q) ^ (j : ℕ)
    let TailI : Finset (Fin d) := Finset.univ.filter fun i : Fin d => k ≤ (i : ℕ)
    let pairs := ((Finset.univ : Finset (Fin k → ZMod q)) ×ˢ Finset.univ).filter fun p =>
      p.1 ≠ p.2 ∧ (TailI.filter fun i => evalAt p.1 i = evalAt p.2 i).card = r
    pairs.card ≤ q ^ (2 * k - r) * (d - k).choose r := by
  classical
  have : NeZero q := ⟨(Fact.out : q.Prime).ne_zero⟩
  dsimp only
  let evalAt (c : Fin k → ZMod q) (i : Fin d) : ZMod q :=
    ∑ j : Fin k, c j * ((i : ℕ) : ZMod q) ^ (j : ℕ)
  let TailI : Finset (Fin d) := Finset.univ.filter fun i : Fin d => k ≤ (i : ℕ)
  have hTailI_card : TailI.card = d - k := by
    have hcomp : TailI = (Finset.univ.filter fun i : Fin d => (i : ℕ) < k)ᶜ := by
      ext i; simp [TailI, not_lt]
    have hpref : (Finset.univ.filter fun i : Fin d => (i : ℕ) < k).card = k := by
      have heq : (Finset.univ.filter fun i : Fin d => (i : ℕ) < k) =
          (Finset.univ : Finset (Fin k)).image (Fin.castLE hkd.le) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        exact ⟨fun hi => ⟨⟨i.1, hi⟩, Fin.ext rfl⟩, fun ⟨j, hj⟩ => hj ▸ j.isLt⟩
      rw [heq, Finset.card_image_of_injective _ (Fin.castLE_injective hkd.le), Finset.card_univ,
        Fintype.card_fin]
    rw [hcomp, Finset.card_compl, Fintype.card_fin, hpref]
  let Img := (Finset.univ : Finset (Fin k → ZMod q)) ×ˢ
    ((TailI.powersetCard r) ×ˢ (Finset.univ : Finset (Fin (k - r) → ZMod q)))
  let mkPair : ((Fin k → ZMod q) × (Finset (Fin d) × (Fin (k - r) → ZMod q))) →
      (Fin k → ZMod q) × (Fin k → ZMod q) :=
    fun t =>
      let g : Polynomial (ZMod q) :=
        coeffToPoly t.1 + (∏ i ∈ t.2.1, (Polynomial.X - Polynomial.C ((i : ℕ) : ZMod q))) *
          coeffToPoly t.2.2
      (t.1, fun j => g.coeff j.1)
  have hsub : (((Finset.univ : Finset (Fin k → ZMod q)) ×ˢ Finset.univ).filter fun p =>
      p.1 ≠ p.2 ∧ (TailI.filter fun i => evalAt p.1 i = evalAt p.2 i).card = r) ⊆
      Img.image mkPair := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp
    obtain ⟨hne, hrcard⟩ := hp
    set R : Finset (Fin d) := TailI.filter fun i => evalAt p.1 i = evalAt p.2 i
    set diffP : Polynomial (ZMod q) := coeffToPoly p.2 - coeffToPoly p.1
    have hdiff0 : diffP ≠ 0 := sub_ne_zero.mpr (fun h => hne (coeffToPoly_injective h).symm)
    have hprod_dvd : (∏ i ∈ R, (Polynomial.X - Polynomial.C ((i : ℕ) : ZMod q))) ∣ diffP := by
      have hpts_inj : Set.InjOn (fun i : Fin d => ((i : ℕ) : ZMod q)) (R : Set (Fin d)) := by
        intro i _ j _ hij
        have h1 : (i : ℕ) % q = (j : ℕ) % q := by
          simpa [ZMod.val_natCast] using congrArg ZMod.val hij
        rw [Nat.mod_eq_of_lt (lt_of_lt_of_le i.isLt hdq),
          Nat.mod_eq_of_lt (lt_of_lt_of_le j.isLt hdq)] at h1
        exact Fin.ext h1
      have hsub_roots : (R.image fun i : Fin d => ((i : ℕ) : ZMod q)).val ≤ diffP.roots := by
        rw [Multiset.le_iff_subset (Finset.nodup _)]
        intro a ha
        rw [Finset.mem_val, Finset.mem_image] at ha
        obtain ⟨i, hi, rfl⟩ := ha
        rw [Polynomial.mem_roots hdiff0, Polynomial.IsRoot, Polynomial.eval_sub, eval_coeffToPoly,
          eval_coeffToPoly, sub_eq_zero]
        exact (Finset.mem_filter.mp hi).2.symm
      have hdvd1 :
          ((R.image fun i : Fin d => ((i : ℕ) : ZMod q)).val.map
            fun a => Polynomial.X - Polynomial.C a).prod ∣ diffP :=
        (Multiset.prod_dvd_prod_of_le (Multiset.map_le_map hsub_roots)).trans
          (Polynomial.prod_multiset_X_sub_C_dvd diffP)
      have hprod_eq : (∏ i ∈ R, (Polynomial.X - Polynomial.C ((i : ℕ) : ZMod q))) =
          ((R.image fun i : Fin d => ((i : ℕ) : ZMod q)).val.map
            fun a => Polynomial.X - Polynomial.C a).prod := by
        rw [← Finset.prod_eq_multiset_prod, Finset.prod_image hpts_inj]
      rwa [hprod_eq]
    obtain ⟨qPoly, hqPoly⟩ := hprod_dvd
    have hprod_monic : (∏ i ∈ R, (Polynomial.X - Polynomial.C ((i : ℕ) : ZMod q))).Monic :=
      Polynomial.monic_prod_of_monic R _ fun _ _ => Polynomial.monic_X_sub_C _
    have hprod_deg : (∏ i ∈ R, (Polynomial.X - Polynomial.C ((i : ℕ) : ZMod q))).natDegree = r := by
      rw [Polynomial.natDegree_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_sub_C _)]
      simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one, hrcard]
    have hq0 : qPoly ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hqPoly; exact hdiff0 hqPoly
    have hdiff_deg : diffP.natDegree < k := by
      have h1 := Polynomial.natDegree_sub_le (coeffToPoly p.2) (coeffToPoly p.1)
      exact lt_of_le_of_lt h1
        (max_lt (natDegree_coeffToPoly_lt hk p.2) (natDegree_coeffToPoly_lt hk p.1))
    have hq_deg : qPoly.natDegree < k - r := by
      have hmul_deg :
          ((∏ i ∈ R, (Polynomial.X - Polynomial.C ((i : ℕ) : ZMod q))) * qPoly).natDegree =
          (∏ i ∈ R, (Polynomial.X - Polynomial.C ((i : ℕ) : ZMod q))).natDegree +
            qPoly.natDegree :=
        Polynomial.natDegree_mul'
          (show (∏ i ∈ R, (Polynomial.X - Polynomial.C ((i : ℕ) : ZMod q))).leadingCoeff *
            qPoly.leadingCoeff ≠ 0 by
              rw [hprod_monic.leadingCoeff, one_mul]
              exact Polynomial.leadingCoeff_ne_zero.mpr hq0)
      rw [← hqPoly, hprod_deg] at hmul_deg
      omega
    let u : Fin (k - r) → ZMod q := fun j => qPoly.coeff j.1
    have hu_eq : coeffToPoly u = qPoly := by
      ext m
      rw [coeff_coeffToPoly]
      split_ifs with hm
      · rfl
      · exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
    rw [Finset.mem_image]
    refine ⟨(p.1, R, u), ?_, ?_⟩
    · simp only [Img, Finset.mem_product, Finset.mem_univ, true_and, and_true,
        Finset.mem_powersetCard]
      exact ⟨Finset.filter_subset _ TailI, hrcard⟩
    · refine Prod.ext rfl ?_
      funext j
      dsimp only [mkPair]
      rw [hu_eq, ← hqPoly, add_sub_cancel, coeff_coeffToPoly, dite_eq_left j.isLt]
  calc _ ≤ (Img.image mkPair).card := Finset.card_le_card hsub
    _ ≤ Img.card := Finset.card_image_le
    _ = q ^ k * ((d - k).choose r * q ^ (k - r)) := by
        simp only [Img, Finset.card_product, Finset.card_univ, Fintype.card_pi, Fintype.card_fin,
          ZMod.card, Finset.prod_const, Finset.card_powersetCard, hTailI_card]
    _ = q ^ (2 * k - r) * (d - k).choose r := by
        have hexp : k + (k - r) = 2 * k - r := by omega
        calc q ^ k * ((d - k).choose r * q ^ (k - r))
            = (q ^ k * q ^ (k - r)) * (d - k).choose r := by ring
          _ = q ^ (k + (k - r)) * (d - k).choose r := by rw [← pow_add]
          _ = q ^ (2 * k - r) * (d - k).choose r := by rw [hexp]

/-- **Lemma 4.8 (`NW` as a hard polynomial)** (`lemma:NW_hard_poly`, `sec_low_depth_lb.tex:244-247`,
`app_low_depth_lb.tex:111-208`): for `120 ≤ d ≤ (1/150) * (log₂ n / log₂ log₂ n)²`, any prime
`q ∈ [⌊n / (2d)⌋, ⌊n / d⌋]`, `d ≤ 30 * k`, `k ≤ d / 2 - √d / 8`,
`n₀ = 2 (d - k) (qd / k)^{k / (d - k)}`, `ℓ = ⌊q d² / n₀⌋`, and any variable numbering
`e : Fin d × Fin q ≃ Fin (q * d)`,
`((360 : ℝ) ^ d)⁻¹ * M(q * d, k) * M(q * d, ℓ) ≤ SP_{k, ℓ}(rename e (nwPoly K q d k))`. -/
theorem nwPoly_hard_sp {n q d k : ℕ} (hd_lo : 120 ≤ d)
    (hd_hi : (d : ℝ) ≤ (1 / 150 : ℝ) * (Real.logb 2 n / Real.logb 2 (Real.logb 2 n)) ^ 2)
    (hq_prime : q.Prime) (hq_lo : n / (2 * d) ≤ q) (hq_hi : q ≤ n / d)
    (hk_lo : d ≤ 30 * k) (hk_hi : (k : ℝ) ≤ (d : ℝ) / 2 - Real.sqrt d / 8)
    (e : Fin d × Fin q ≃ Fin (q * d)) :
    let n₀ : ℝ :=
      2 * ((d - k : ℕ) : ℝ) * (((q * d : ℕ) : ℝ) / (k : ℝ)) ^ ((k : ℝ) / ((d - k : ℕ) : ℝ))
    let ℓ : ℕ := ⌊((q * d : ℕ) : ℝ) * (d : ℝ) / n₀⌋.toNat
    ((360 : ℝ) ^ d)⁻¹ * (monomialCount (q * d) k : ℝ) * (monomialCount (q * d) ℓ : ℝ) ≤
      (shiftedPartialDim k ℓ
        (rename e (@nwPoly K _ q d k ⟨hq_prime.ne_zero⟩)) : ℝ) := by
  classical
  have : Fact q.Prime := ⟨hq_prime⟩
  have : NeZero q := ⟨hq_prime.ne_zero⟩
  dsimp only
  have hd4 : d ^ 4 ≤ n := deg_pow_four_le_n hd_lo hd_hi
  have h100d2 : 100 * d ^ 2 ≤ n := (mul_100_sq_le_pow_four hd_lo).trans hd4
  have hqd_lo : n ≤ 4 * (q * d) := by
    have h1 : n < (2 * d) * (n / (2 * d) + 1) := by
      have := Nat.div_add_mod n (2 * d)
      have := Nat.mod_lt n (show 0 < 2 * d by omega)
      nlinarith
    have hm_pos : 1 ≤ n / (2 * d) := Nat.div_pos (by nlinarith) (by omega)
    nlinarith
  have hqd_hi : q * d ≤ n := (Nat.mul_le_mul_right d hq_hi).trans (Nat.div_mul_le_self n d)
  have hd_le_q : d ≤ q := by
    have h1 : 2 * d ≤ n / (2 * d) := by rw [Nat.le_div_iff_mul_le (by omega)]; nlinarith
    omega
  have hk_ge4 : 4 ≤ k := by omega
  have h2k_le : 2 * k ≤ d := by
    have : (2 * k : ℝ) ≤ d := by linarith [Real.sqrt_nonneg d]
    exact_mod_cast this
  have hkd : k < d := by omega
  obtain ⟨hn₀_pos, hn₀_ub, hℓ_ge, hℓ_le⟩ :=
    nw_param_bounds hd_lo hd_hi hqd_lo hqd_hi hk_lo hk_hi
  let N := q * d
  set n₀ : ℝ :=
    2 * ((d - k : ℕ) : ℝ) * ((N : ℝ) / (k : ℝ)) ^ ((k : ℝ) / ((d - k : ℕ) : ℝ))
  set ℓ : ℕ := ⌊(N : ℝ) * (d : ℝ) / n₀⌋.toNat
  have hN_pos : 0 < N := Nat.mul_pos hq_prime.pos (by omega)
  have hd_le_d2 : d ≤ d ^ 2 := by nlinarith
  have h4d2_le_ℓ : 4 * d ^ 2 ≤ ℓ := by omega
  have hd_le_ℓ : 2 * d ≤ ℓ := by omega
  let evalAt (c : Fin k → ZMod q) (i : Fin d) : ZMod q :=
    ∑ j : Fin k, c j * ((i : ℕ) : ZMod q) ^ (j : ℕ)
  let expC (c : Fin k → ZMod q) : Fin N →₀ ℕ :=
    ∑ i : { i : Fin d // k ≤ (i : ℕ) },
      Finsupp.single (e (i.1, ⟨(evalAt c i.1).val, ZMod.val_lt _⟩)) 1
  have hmono_eq (c : Fin k → ZMod q) :
      (∏ i : { i : Fin d // k ≤ (i : ℕ) },
          (X (e (i.1, ⟨(evalAt c i.1).val, ZMod.val_lt _⟩)) : MvPolynomial (Fin N) K)) =
        monomial (expC c) 1 := by
    simp only [expC, X]
    induction (Finset.univ : Finset { i : Fin d // k ≤ (i : ℕ) }) using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, monomial_mul_monomial, one_mul]
  let T_c (c : Fin k → ZMod q) : Finset (Fin N →₀ ℕ) :=
    (expSet N ℓ).image fun e₁ => e₁ + expC c
  let T : Finset (Fin N →₀ ℕ) := Finset.univ.biUnion T_c
  have hT_mem : ∀ m ∈ T,
      monomial m (1 : K) ∈ shiftedPartialSpace k ℓ (rename e (nwPoly K q d k)) := by
    intro m hm
    rw [Finset.mem_biUnion] at hm
    obtain ⟨c, _, hmc⟩ := hm
    rw [Finset.mem_image] at hmc
    obtain ⟨e₁, he₁, rfl⟩ := hmc
    rw [shiftedPartialSpace_eq_span]
    refine Submodule.subset_span (Finset.mem_coe.mpr (mem_polySetMul_iff.mpr ?_))
    refine ⟨monomial e₁ 1, mem_monomialSet_iff.mpr ⟨e₁, mem_expSet_iff.mp he₁, rfl⟩,
      monomial (expC c) 1, ?_, by rw [monomial_mul_monomial, one_mul]⟩
    rw [← hmono_eq c]
    exact nwPoly_tail_mem_pderivSet (by omega) hkd hd_le_q e c
  have hsp_ge_T : T.card ≤ shiftedPartialDim k ℓ (rename e (nwPoly K q d k)) := by
    have hlin : LinearIndependent K (fun m : T =>
        (⟨monomial m.1 (1 : K), hT_mem m.1 m.2⟩ :
          shiftedPartialSpace k ℓ (rename e (nwPoly K q d k)))) := by
      have hbase : LinearIndependent K
          (fun m : T => (monomial m.1 (1 : K) : MvPolynomial (Fin N) K)) :=
        (MvPolynomial.basisMonomials (Fin N) K).linearIndependent.comp Subtype.val
          Subtype.val_injective
      exact hbase.of_comp (shiftedPartialSpace k ℓ (rename e (nwPoly K q d k))).subtype
    have : FiniteDimensional K (shiftedPartialSpace k ℓ (rename e (nwPoly K q d k))) :=
      finiteDimensional_shiftedPartialSpace k ℓ _
    rw [shiftedPartialDim_eq_finrank, ← Fintype.card_coe]
    exact hlin.fintype_card_le_finrank
  have hTc_card (c : Fin k → ZMod q) : (T_c c).card = monomialCount N ℓ := by
    rw [Finset.card_image_of_injective _ (fun _ _ h => add_right_cancel h), card_expSet]
  let TailI : Finset (Fin d) := Finset.univ.filter fun i : Fin d => k ≤ (i : ℕ)
  have hinter_le (c₁ c₂ : Fin k → ZMod q) :
      let r := (TailI.filter fun i => evalAt c₁ i = evalAt c₂ i).card
      (T_c c₁ ∩ T_c c₂).card ≤ monomialCount N (ℓ - (d - k - r)) := by
    dsimp only
    set r := (TailI.filter fun i => evalAt c₁ i = evalAt c₂ i).card
    set DiffI : Finset (Fin d) := TailI.filter fun i => evalAt c₁ i ≠ evalAt c₂ i
    have hTail_card : TailI.card = d - k := by
      have hcomp : TailI = (Finset.univ.filter fun i : Fin d => (i : ℕ) < k)ᶜ := by
        ext i; simp [TailI, not_lt]
      have hpref : (Finset.univ.filter fun i : Fin d => (i : ℕ) < k).card = k := by
        have heq : (Finset.univ.filter fun i : Fin d => (i : ℕ) < k) =
            (Finset.univ : Finset (Fin k)).image (Fin.castLE hkd.le) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          exact ⟨fun hi => ⟨⟨i.1, hi⟩, Fin.ext rfl⟩, fun ⟨j, hj⟩ => hj ▸ j.isLt⟩
        rw [heq, Finset.card_image_of_injective _ (Fin.castLE_injective hkd.le), Finset.card_univ,
          Fintype.card_fin]
      rw [hcomp, Finset.card_compl, Fintype.card_fin, hpref]
    have hDiff_card : DiffI.card = d - k - r := by
      have hpart : (TailI.filter fun i => evalAt c₁ i = evalAt c₂ i).card + DiffI.card =
          TailI.card := by
        rw [← Finset.card_union_of_disjoint
          (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
        congr 1
        ext i
        simp only [Finset.mem_union, Finset.mem_filter]
        exact ⟨fun h => by rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h,
          fun h => (em (evalAt c₁ i = evalAt c₂ i)).elim (fun he => Or.inl ⟨h, he⟩)
            (fun hne => Or.inr ⟨h, hne⟩)⟩
      omega
    let shift : Fin N →₀ ℕ :=
      ∑ i ∈ DiffI, Finsupp.single (e (i, ⟨(evalAt c₂ i).val, ZMod.val_lt _⟩)) 1
    have hshift_deg : shift.degree = d - k - r := by
      rw [map_sum]
      simp [Finsupp.degree_single, hDiff_card]
    have hge_shift : ∀ m ∈ T_c c₁ ∩ T_c c₂, expC c₁ + shift ≤ m := by
      intro m hm
      rw [Finset.mem_inter, Finset.mem_image, Finset.mem_image] at hm
      obtain ⟨⟨e₁, _, rfl⟩, ⟨e₂, _, heq⟩⟩ := hm
      intro u
      simp only [Finsupp.add_apply]
      by_cases hu : shift u = 0
      · rw [hu, add_zero]; omega
      · have hshift_u : ∃ i ∈ DiffI, u = e (i, ⟨(evalAt c₂ i).val, ZMod.val_lt _⟩) := by
          by_contra hnone
          push Not at hnone
          apply hu
          simp only [shift, Finsupp.finsetSum_apply]
          refine Finset.sum_eq_zero fun i hi => ?_
          rw [Finsupp.single_apply]
          simp [Ne.symm (hnone i hi)]
        obtain ⟨i₀, hi₀, rfl⟩ := hshift_u
        have hshift1 : shift (e (i₀, ⟨(evalAt c₂ i₀).val, ZMod.val_lt _⟩)) = 1 := by
          simp only [shift, Finsupp.finsetSum_apply]
          rw [Finset.sum_eq_single i₀]
          · simp
          · intro j _ hji
            rw [Finsupp.single_apply]
            have hne : e (j, ⟨(evalAt c₂ j).val, ZMod.val_lt _⟩) ≠
                e (i₀, ⟨(evalAt c₂ i₀).val, ZMod.val_lt _⟩) := fun h =>
              hji (congrArg Prod.fst (e.injective h))
            simp [hne]
          · intro h; exact absurd hi₀ h
        have hexp1_0 : expC c₁ (e (i₀, ⟨(evalAt c₂ i₀).val, ZMod.val_lt _⟩)) = 0 := by
          simp only [expC, Finsupp.finsetSum_apply]
          refine Finset.sum_eq_zero fun j _ => ?_
          rw [Finsupp.single_apply]
          have hne : e (j.1, ⟨(evalAt c₁ j.1).val, ZMod.val_lt _⟩) ≠
              e (i₀, ⟨(evalAt c₂ i₀).val, ZMod.val_lt _⟩) := by
            intro h
            have hp := e.injective h
            have hji : j.1 = i₀ := congrArg Prod.fst hp
            subst hji
            have hv := congrArg (fun p => p.2.val) hp
            have hval := ZMod.val_injective q hv
            exact (Finset.mem_filter.mp hi₀).2 hval
          simp [hne]
        have hexp2_1 : expC c₂ (e (i₀, ⟨(evalAt c₂ i₀).val, ZMod.val_lt _⟩)) = 1 := by
          have hi₀_tail : k ≤ (i₀ : ℕ) := (Finset.mem_filter.mp (Finset.mem_filter.mp hi₀).1).2
          simp only [expC, Finsupp.finsetSum_apply]
          rw [Finset.sum_eq_single ⟨i₀, hi₀_tail⟩]
          · simp
          · intro j _ hji
            rw [Finsupp.single_apply]
            have hne : e (j.1, ⟨(evalAt c₂ j.1).val, ZMod.val_lt _⟩) ≠
                e (i₀, ⟨(evalAt c₂ i₀).val, ZMod.val_lt _⟩) := fun h =>
              hji (Subtype.ext (congrArg Prod.fst (e.injective h)))
            simp [hne]
          · simp
        have hu_eq := congrArg (fun f : Fin N →₀ ℕ => f (e (i₀, ⟨(evalAt c₂ i₀).val,
          ZMod.val_lt _⟩)))
          heq
        simp only [Finsupp.add_apply, hexp1_0, hexp2_1, add_zero] at hu_eq
        rw [hshift1, hexp1_0, zero_add, add_zero]
        omega
    let subMap (m : Fin N →₀ ℕ) : Fin N →₀ ℕ := m - (expC c₁ + shift)
    have hmaps : ∀ m ∈ T_c c₁ ∩ T_c c₂, subMap m ∈ expSet N (ℓ - (d - k - r)) := by
      intro m hm
      have hle := hge_shift m hm
      have hadd : subMap m + (expC c₁ + shift) = m := tsub_add_cancel_of_le hle
      have hm1 := (Finset.mem_inter.mp hm).1
      rw [Finset.mem_image] at hm1
      obtain ⟨e₁, he₁, rfl⟩ := hm1
      have hdeg := congrArg Finsupp.degree hadd
      rw [map_add, map_add, map_add, mem_expSet_iff.mp he₁, hshift_deg] at hdeg
      rw [mem_expSet_iff]
      omega
    have hinj : Set.InjOn subMap ((T_c c₁ ∩ T_c c₂ : Finset _) : Set _) := by
      intro m₁ hm₁ m₂ hm₂ heq
      have h1 := tsub_add_cancel_of_le (hge_shift m₁ hm₁)
      have h2 := tsub_add_cancel_of_le (hge_shift m₂ hm₂)
      dsimp only [subMap] at heq
      rw [← h1, ← h2, heq]
    calc (T_c c₁ ∩ T_c c₂).card
        = ((T_c c₁ ∩ T_c c₂).image subMap).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (expSet N (ℓ - (d - k - r))).card := Finset.card_le_card fun x hx => by
            obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hx; exact hmaps m hm
      _ = monomialCount N (ℓ - (d - k - r)) := card_expSet N _
  let χ (r : ℕ) : ℕ := q ^ (2 * k - r) * (d - k).choose r * monomialCount N (ℓ - d + k + r)
  have hχ_mono : ∀ r < k, χ r ≤ χ 0 := by
    have hstep : ∀ r, r + 1 < k → χ (r + 1) ≤ χ r := by
      intro r hr1
      have hsub1 : ℓ - d + k + (r + 1) = (ℓ - d + k + r) + 1 := by omega
      have hsub2 : 2 * k - r = (2 * k - (r + 1)) + 1 := by omega
      have hchoose_id : (r + 1) * (d - k).choose (r + 1) = (d - k - r) * (d - k).choose r := by
        have h := Nat.choose_succ_right_eq (d - k) r
        linarith
      have hM_id : ((ℓ - d + k + r) + 1) * monomialCount N ((ℓ - d + k + r) + 1) =
          (N + (ℓ - d + k + r)) * monomialCount N (ℓ - d + k + r) := by
        rw [monomialCount_eq_choose, monomialCount_eq_choose]
        have h1 : N + ((ℓ - d + k + r) + 1) - 1 = (N + (ℓ - d + k + r) - 1) + 1 := by omega
        rw [h1, mul_comm, ← Nat.add_one_mul_choose_eq]
        have h2 : N + (ℓ - d + k + r) - 1 + 1 = N + (ℓ - d + k + r) := by omega
        rw [h2]
      have hmul : q * (r + 1) * (ℓ - d + k + r + 1) * χ (r + 1) =
          (d - k - r) * (N + (ℓ - d + k + r)) * χ r := by
        dsimp only [χ]
        rw [hsub1, hsub2, pow_succ]
        calc q * (r + 1) * (ℓ - d + k + r + 1) *
              (q ^ (2 * k - (r + 1)) * (d - k).choose (r + 1) *
                monomialCount N (ℓ - d + k + r + 1))
            = (q ^ (2 * k - (r + 1)) * q) * ((r + 1) * (d - k).choose (r + 1)) *
                ((ℓ - d + k + r + 1) * monomialCount N (ℓ - d + k + r + 1)) := by ring
          _ = (q ^ (2 * k - (r + 1)) * q) * ((d - k - r) * (d - k).choose r) *
                ((N + (ℓ - d + k + r)) * monomialCount N (ℓ - d + k + r)) := by
              rw [hchoose_id, hM_id]
          _ = (d - k - r) * (N + (ℓ - d + k + r)) *
                (q ^ (2 * k - (r + 1)) * q * (d - k).choose r *
                  monomialCount N (ℓ - d + k + r)) := by ring
      have hcoeff : (d - k - r) * (N + (ℓ - d + k + r)) ≤ q * (r + 1) * (ℓ - d + k + r + 1) := by
        have hN_ℓ : N + (ℓ - d + k + r) ≤ 2 * (q * d) := by
          have hℓ_le_N : ℓ ≤ N := by
            have : (ℓ : ℝ) ≤ (N : ℝ) := hℓ_le.trans (by linarith [Nat.cast_nonneg (α := ℝ) N])
            exact_mod_cast this
          omega
        have hℓ_half : ℓ ≤ 2 * (ℓ - d + k + r + 1) := by omega
        calc (d - k - r) * (N + (ℓ - d + k + r))
            ≤ d * (2 * (q * d)) := Nat.mul_le_mul (by omega) hN_ℓ
          _ = q * (2 * d ^ 2) := by ring
          _ ≤ q * (ℓ / 2) := Nat.mul_le_mul_left q (by omega)
          _ ≤ q * (ℓ - d + k + r + 1) := Nat.mul_le_mul_left q (by omega)
          _ ≤ q * ((r + 1) * (ℓ - d + k + r + 1)) :=
              Nat.mul_le_mul_left q (Nat.le_mul_of_pos_left _ (Nat.succ_pos r))
          _ = q * (r + 1) * (ℓ - d + k + r + 1) := by ring
      have hpos : 0 < q * (r + 1) * (ℓ - d + k + r + 1) :=
        Nat.mul_pos (Nat.mul_pos hq_prime.pos (Nat.succ_pos r)) (Nat.succ_pos _)
      exact Nat.le_of_mul_le_mul_left (hmul.trans_le (Nat.mul_le_mul_right _ hcoeff)) hpos
    intro r
    induction r with
    | zero => intro _; exact le_rfl
    | succ r ih => intro hr; exact (hstep r hr).trans (ih (by omega))
  have hoff_le : ∑ c₁ : Fin k → ZMod q, ∑ c₂ ∈ Finset.univ.erase c₁, (T_c c₁ ∩ T_c c₂).card ≤
      k * χ 0 := by
    let offPairs := ((Finset.univ : Finset (Fin k → ZMod q)) ×ˢ Finset.univ).filter fun p =>
      p.1 ≠ p.2
    have hsum_eq :
        ∑ c₁ : Fin k → ZMod q, ∑ c₂ ∈ Finset.univ.erase c₁, (T_c c₁ ∩ T_c c₂).card =
        ∑ p ∈ offPairs, (T_c p.1 ∩ T_c p.2).card := by
      have h1 : ∑ c₁ : Fin k → ZMod q, ∑ c₂ ∈ Finset.univ.filter (fun c₂ => c₁ ≠ c₂),
          (T_c c₁ ∩ T_c c₂).card = ∑ p ∈ offPairs, (T_c p.1 ∩ T_c p.2).card := by
        rw [Finset.sum_filter, Finset.sum_product]
        refine Finset.sum_congr rfl fun c₁ _ => by rw [Finset.sum_filter]
      rw [← h1]
      refine Finset.sum_congr rfl fun c₁ _ => ?_
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext c₂; simp [ne_comm]
    rw [hsum_eq]
    have hmaps : ∀ p ∈ offPairs,
        (TailI.filter fun i => evalAt p.1 i = evalAt p.2 i).card ∈ Finset.range k := by
      intro p hp
      rw [Finset.mem_filter] at hp
      rw [Finset.mem_range]
      by_contra hge
      push Not at hge
      set g : Polynomial (ZMod q) := coeffToPoly p.1 - coeffToPoly p.2
      have hg0 : g ≠ 0 := sub_ne_zero.mpr (fun h => hp.2 (coeffToPoly_injective h))
      have hdeg : g.natDegree < k := by
        have h1 := Polynomial.natDegree_sub_le (coeffToPoly p.1) (coeffToPoly p.2)
        exact lt_of_le_of_lt h1
          (max_lt (natDegree_coeffToPoly_lt (by omega) p.1)
            (natDegree_coeffToPoly_lt (by omega) p.2))
      set R := TailI.filter fun i => evalAt p.1 i = evalAt p.2 i
      have hpts_card : (R.image fun i : Fin d => ((i : ℕ) : ZMod q)).card = R.card := by
        refine Finset.card_image_of_injOn fun i _ j _ hij => ?_
        have h1 : (i : ℕ) % q = (j : ℕ) % q := by
          simpa [ZMod.val_natCast] using congrArg ZMod.val hij
        rw [Nat.mod_eq_of_lt (lt_of_lt_of_le i.isLt hd_le_q),
          Nat.mod_eq_of_lt (lt_of_lt_of_le j.isLt hd_le_q)] at h1
        exact Fin.ext h1
      have hsub : (R.image fun i : Fin d => ((i : ℕ) : ZMod q)).val ≤ g.roots := by
        rw [Multiset.le_iff_subset (Finset.nodup _)]
        intro a ha
        rw [Finset.mem_val, Finset.mem_image] at ha
        obtain ⟨i, hi, rfl⟩ := ha
        rw [Polynomial.mem_roots hg0, Polynomial.IsRoot, Polynomial.eval_sub, eval_coeffToPoly,
          eval_coeffToPoly, sub_eq_zero]
        exact (Finset.mem_filter.mp hi).2
      have hle : R.card ≤ g.natDegree := by
        calc R.card = (R.image fun i : Fin d => ((i : ℕ) : ZMod q)).val.card := hpts_card.symm
          _ ≤ g.roots.card := Multiset.card_le_card hsub
          _ ≤ g.natDegree := Polynomial.card_roots' g
      omega
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    calc ∑ r ∈ Finset.range k,
          ∑ p ∈ offPairs.filter
              (fun p => (TailI.filter fun i => evalAt p.1 i = evalAt p.2 i).card = r),
            (T_c p.1 ∩ T_c p.2).card
        ≤ ∑ r ∈ Finset.range k, χ r := by
          refine Finset.sum_le_sum fun r hr => ?_
          have hrk : r < k := Finset.mem_range.mp hr
          have hsub_eq : ℓ - (d - k - r) = ℓ - d + k + r := by omega
          calc ∑ p ∈ offPairs.filter
                (fun p => (TailI.filter fun i => evalAt p.1 i = evalAt p.2 i).card = r),
                (T_c p.1 ∩ T_c p.2).card
              ≤ ∑ _p ∈ offPairs.filter
                (fun p => (TailI.filter fun i => evalAt p.1 i = evalAt p.2 i).card = r),
                monomialCount N (ℓ - d + k + r) := by
                  refine Finset.sum_le_sum fun p hp => ?_
                  have hreq := (Finset.mem_filter.mp hp).2
                  have hb := hinter_le p.1 p.2
                  dsimp only at hb
                  rw [hreq, hsub_eq] at hb
                  exact hb
            _ = (offPairs.filter
                (fun p => (TailI.filter fun i => evalAt p.1 i = evalAt p.2 i).card = r)).card *
                monomialCount N (ℓ - d + k + r) := by simp
            _ ≤ (q ^ (2 * k - r) * (d - k).choose r) * monomialCount N (ℓ - d + k + r) := by
                refine Nat.mul_le_mul_right _ ?_
                have hfilt : offPairs.filter
                    (fun p => (TailI.filter fun i => evalAt p.1 i = evalAt p.2 i).card = r) =
                    ((Finset.univ : Finset (Fin k → ZMod q)) ×ˢ Finset.univ).filter fun p =>
                      p.1 ≠ p.2 ∧ (TailI.filter fun i => evalAt p.1 i = evalAt p.2 i).card = r := by
                  ext p; simp [offPairs]
                rw [hfilt]
                exact card_nw_pairs_with_inter_le (by omega) hkd hd_le_q hrk
      _ ≤ ∑ _r ∈ Finset.range k, χ 0 :=
          Finset.sum_le_sum fun r hr => hχ_mono r (Finset.mem_range.mp hr)
      _ = k * χ 0 := by simp
  have hhalf : 2 * (k * χ 0) ≤ q ^ k * monomialCount N ℓ := by
    have hχ0 : χ 0 = q ^ (2 * k) * monomialCount N (ℓ - (d - k)) := by
      dsimp only [χ]
      have : ℓ - d + k + 0 = ℓ - (d - k) := by omega
      simp [this]
    rw [hχ0]
    have hℓ_le_real : (ℓ : ℝ) ≤ (N : ℝ) * (d : ℝ) / n₀ := by
      have hnn : 0 ≤ (N : ℝ) * (d : ℝ) / n₀ := by positivity
      have hcast : (ℓ : ℝ) = (⌊(N : ℝ) * (d : ℝ) / n₀⌋ : ℝ) := by
        dsimp only [ℓ]; exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.mpr hnn)
      rw [hcast]; exact Int.floor_le _
    exact nw_bonferroni_half_bound (by omega) hk_ge4 h2k_le (by omega) hd_le_q hℓ_le_real
  have hT_ge : q ^ k * monomialCount N ℓ ≤ 2 * T.card := by
    have hbonf := card_biUnion_bonferroni (Finset.univ : Finset (Fin k → ZMod q)) T_c
    have hsum_Tc : ∑ c : Fin k → ZMod q, (T_c c).card = q ^ k * monomialCount N ℓ := by
      simp [hTc_card, Fintype.card_pi, ZMod.card]
    rw [hsum_Tc] at hbonf
    change q ^ k * monomialCount N ℓ ≤ T.card + _ at hbonf
    omega
  have hqk_ge_Mk : ((180 : ℝ) ^ d)⁻¹ * (monomialCount N k : ℝ) ≤ ((q ^ k : ℕ) : ℝ) := by
    have hk_le_N : k ≤ N := hkd.le.trans (Nat.le_mul_of_pos_left d hq_prime.pos)
    have hMk := (monomialCount_bounds hN_pos (by omega) hk_le_N).2
    have h6N : 6 * (N : ℝ) / (k : ℝ) ≤ 180 * (q : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      have : 6 * N ≤ 180 * q * k := by
        calc 6 * N = 6 * q * d := by dsimp only [N]; ring
          _ ≤ 6 * q * (30 * k) := Nat.mul_le_mul_left _ hk_lo
          _ = 180 * q * k := by ring
      exact_mod_cast this
    have hMk2 : (monomialCount N k : ℝ) ≤ (180 : ℝ) ^ d * ((q ^ k : ℕ) : ℝ) := by
      calc (monomialCount N k : ℝ)
          ≤ (6 * (N : ℝ) / (k : ℝ)) ^ k := hMk
        _ ≤ (180 * (q : ℝ)) ^ k := pow_le_pow_left₀ (by positivity) h6N k
        _ = (180 : ℝ) ^ k * ((q ^ k : ℕ) : ℝ) := by rw [mul_pow, Nat.cast_pow]
        _ ≤ (180 : ℝ) ^ d * ((q ^ k : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hkd.le) (by positivity)
    rw [inv_mul_le_iff₀ (by positivity)]
    exact hMk2
  have hT_geR : ((q ^ k : ℕ) : ℝ) * (monomialCount N ℓ : ℝ) ≤ 2 * (T.card : ℝ) := by
    exact_mod_cast hT_ge
  have hsp_R : (T.card : ℝ) ≤ (shiftedPartialDim k ℓ (rename e (nwPoly K q d k)) : ℝ) := by
    exact_mod_cast hsp_ge_T
  have h360 : (2 : ℝ) * (180 : ℝ) ^ d ≤ (360 : ℝ) ^ d := by
    have h1 : (2 : ℝ) ≤ (2 : ℝ) ^ d := by
      calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
        _ ≤ (2 : ℝ) ^ d := pow_le_pow_right₀ (by norm_num) (by omega)
    calc (2 : ℝ) * (180 : ℝ) ^ d ≤ (2 : ℝ) ^ d * (180 : ℝ) ^ d := by gcongr
      _ = (360 : ℝ) ^ d := by rw [← mul_pow]; norm_num
  have h360_inv : ((360 : ℝ) ^ d)⁻¹ ≤ (2 : ℝ)⁻¹ * ((180 : ℝ) ^ d)⁻¹ := by
    rw [← mul_inv]
    exact inv_anti₀ (by positivity) h360
  calc ((360 : ℝ) ^ d)⁻¹ * (monomialCount N k : ℝ) * (monomialCount N ℓ : ℝ)
      ≤ ((2 : ℝ)⁻¹ * ((180 : ℝ) ^ d)⁻¹) * (monomialCount N k : ℝ) * (monomialCount N ℓ : ℝ) := by
          gcongr
    _ = (2 : ℝ)⁻¹ * ((((180 : ℝ) ^ d)⁻¹ * (monomialCount N k : ℝ)) * (monomialCount N ℓ : ℝ)) := by
          ring
    _ ≤ (2 : ℝ)⁻¹ * (((q ^ k : ℕ) : ℝ) * (monomialCount N ℓ : ℝ)) := by gcongr
    _ ≤ (2 : ℝ)⁻¹ * (2 * (T.card : ℝ)) := by gcongr
    _ = (T.card : ℝ) := by ring
    _ ≤ (shiftedPartialDim k ℓ (rename e (nwPoly K q d k)) : ℝ) := hsp_R

end NWHardPoly

end Papers.arxiv_2211_07691
