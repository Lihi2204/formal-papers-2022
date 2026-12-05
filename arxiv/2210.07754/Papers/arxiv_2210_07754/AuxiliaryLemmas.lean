module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Resch, Chen Yuan, Yihan Zhang,
   "Zero-Rate Thresholds and New Capacity Bounds for List-Decoding and List-Recovery",
   arXiv:2210.07754, https://arxiv.org/abs/2210.07754, DOI:
   https://doi.org/10.1109/tit.2024.3430842. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Stirling

/-!
# Non-Asymptotic Stirling Binomial Binary-Entropy Bounds (`arxiv-2210.07754`)

Formalization under standard Lean axioms of the non-asymptotic MacWilliams–Sloane binomial
coefficient bounds in terms of binary entropy for
`arXiv:2210.07754`.

## Main declarations

- `choose_le_rpow_binEntropy`: upper bound `(n.choose m : ℝ) ≤ 2 ^ (n * H₂(m / n))` for
  `1 ≤ n` and `m ≤ n`.
- `rpow_binEntropy_div_sqrt_le_choose`: lower bound
  `2 ^ (n * H₂(m / n)) / √(8 * n * (m / n) * (1 - m / n)) ≤ (n.choose m : ℝ)` for `1 ≤ m` and
  `m ≤ n - 1`.

## Source correspondence

- `app-aux-lem.tex`:
  `choose_le_rpow_binEntropy`, `rpow_binEntropy_div_sqrt_le_choose`.

## Formalization Notes

None.
-/

public section

open Filter Real Set
open scoped Topology

namespace Papers.arxiv_2210_07754

section BinomialBounds

private lemma rpow_binEntropy_eq_inv_pow_mul_pow {n m : ℕ} (hm0 : 0 < m) (hmn : m < n) :
    (2 : ℝ) ^ ((n : ℝ) * (Real.binEntropy ((m : ℝ) / n) / Real.log 2)) =
      (((m : ℝ) / n) ^ m * (1 - (m : ℝ) / n) ^ (n - m))⁻¹ := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (hm0.trans hmn)
  have hm_pos : (0 : ℝ) < m := by positivity
  have hnm_pos : (0 : ℝ) < (n - m : ℕ) := by exact_mod_cast Nat.sub_pos_of_lt hmn
  let p : ℝ := (m : ℝ) / n
  have hp0 : 0 < p := div_pos hm_pos hn0
  have h1mp_eq : 1 - p = ((n - m : ℕ) : ℝ) / n := by
    dsimp [p]; rw [Nat.cast_sub hmn.le]; field_simp [hn0.ne']
  have hp1 : 0 < 1 - p := h1mp_eq ▸ div_pos hnm_pos hn0
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have hlog_eq : Real.log ((2 : ℝ) ^ ((n : ℝ) * (Real.binEntropy ((m : ℝ) / n) / Real.log 2))) =
      Real.log ((((m : ℝ) / n) ^ m * (1 - (m : ℝ) / n) ^ (n - m))⁻¹) := by
    rw [Real.log_rpow zero_lt_two, Real.log_inv, Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    simp only [Real.negMulLog_def]
    have hnp : (n : ℝ) * p = m := mul_div_cancel₀ _ hn0.ne'
    have hn1p : (n : ℝ) * (1 - p) = ((n - m : ℕ) : ℝ) := by
      rw [h1mp_eq, mul_div_cancel₀ _ hn0.ne']
    rw [mul_div_assoc', div_mul_cancel₀ _ hlog2]
    dsimp only [p] at hnp hn1p
    linear_combination -Real.log ((m : ℝ) / n) * hnp - Real.log (1 - (m : ℝ) / n) * hn1p
  exact Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity))
    hlog_eq

/-- **Binomial coefficient binary-entropy upper bound**:
for `1 ≤ n` and `m ≤ n`, `n.choose m ≤ 2 ^ (n * (binEntropy (m / n) / log 2))`. -/
theorem choose_le_rpow_binEntropy {n m : ℕ} (hn : 1 ≤ n) (hmn : m ≤ n) :
    (n.choose m : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * (Real.binEntropy ((m : ℝ) / n) / Real.log 2)) := by
  rcases eq_zero_or_pos m with rfl | hm0
  · simp
  rcases hmn.eq_or_lt with rfl | hmn_lt
  · have hm0' : (m : ℝ) ≠ 0 := by positivity
    simp [div_self hm0']
  rw [rpow_binEntropy_eq_inv_pow_mul_pow hm0 hmn_lt]
  let p : ℝ := (m : ℝ) / n
  have hn0 : (0 : ℝ) < n := by positivity
  have hm_pos : (0 : ℝ) < m := by positivity
  have hp0 : 0 < p := div_pos hm_pos hn0
  have hp1 : 0 < 1 - p := by
    dsimp [p]; rw [sub_pos, div_lt_one hn0]; exact_mod_cast hmn_lt
  have hwt_pos : 0 < p ^ m * (1 - p) ^ (n - m) := by positivity
  have hch_pos : 0 < (n.choose m : ℝ) := by
    exact_mod_cast Nat.choose_pos hmn_lt.le
  change (n.choose m : ℝ) ≤ (p ^ m * (1 - p) ^ (n - m))⁻¹
  rw [le_inv_comm₀ hch_pos hwt_pos]
  have hbinom : ∑ k ∈ Finset.range (n + 1), p ^ k * (1 - p) ^ (n - k) * (n.choose k : ℝ) = 1 := by
    rw [← add_pow, add_sub_cancel, one_pow]
  have hterm : p ^ m * (1 - p) ^ (n - m) * (n.choose m : ℝ) ≤
      ∑ k ∈ Finset.range (n + 1), p ^ k * (1 - p) ^ (n - k) * (n.choose k : ℝ) :=
    Finset.single_le_sum (f := fun k ↦ p ^ k * (1 - p) ^ (n - k) * (n.choose k : ℝ))
      (fun k _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_of_lt hmn_lt))
  have hterm' : (n.choose m : ℝ) * (p ^ m * (1 - p) ^ (n - m)) ≤ 1 := by
    linarith [hterm, hbinom]
  rw [← one_div]
  exact (le_div_iff₀' hch_pos).mpr hterm'

private lemma log_stirlingSeq_sub_log_sqrt_pi_le {m : ℕ} (hm : 1 ≤ m) :
    Real.log (Stirling.stirlingSeq m) - Real.log (Real.sqrt Real.pi) ≤ 1 / (12 * (m : ℝ)) := by
  have hstep (N : ℕ) :
      Real.log (Stirling.stirlingSeq m) - Real.log (Stirling.stirlingSeq (m + N)) ≤
        1 / (12 * (m : ℝ)) := by
    let f (k : ℕ) : ℝ := Real.log (Stirling.stirlingSeq (m + k))
    let g (k : ℕ) : ℝ := 1 / (12 * ((m + k : ℕ) : ℝ))
    have hf (k : ℕ) (_ : k ∈ Finset.range N) : f k - f (k + 1) ≤ g k - g (k + 1) := by
      have hm_pos : (0 : ℝ) < ((m + k : ℕ) : ℝ) := by positivity
      have hm1_pos : (0 : ℝ) < ((m + k : ℕ) : ℝ) + 1 := by positivity
      have hsdiff := Stirling.log_stirlingSeq_sdiff_le (m + k)
      refine hsdiff.trans_eq ?_
      dsimp only [g]
      push_cast
      field_simp [hm_pos.ne', hm1_pos.ne']
      ring
    have hsum := Finset.sum_le_sum hf
    rw [Finset.sum_range_sub', Finset.sum_range_sub'] at hsum
    dsimp only [f, g] at hsum
    simp only [Nat.add_zero] at hsum
    have hpos : 0 ≤ 1 / (12 * ((m + N : ℕ) : ℝ)) := by positivity
    linarith
  have hlim : Tendsto (fun N : ℕ ↦
      Real.log (Stirling.stirlingSeq m) - Real.log (Stirling.stirlingSeq (m + N)))
      atTop (𝓝 (Real.log (Stirling.stirlingSeq m) - Real.log (Real.sqrt Real.pi))) := by
    refine tendsto_const_nhds.sub ?_
    have hst :
        Tendsto (fun N : ℕ ↦ Stirling.stirlingSeq (m + N)) atTop (𝓝 (Real.sqrt Real.pi)) := by
      convert Stirling.tendsto_stirlingSeq_sqrt_pi.comp (tendsto_add_atTop_nat m) using 1
      ext N; simp [add_comm]
    exact hst.log (by positivity)
  exact le_of_tendsto hlim (Eventually.of_forall hstep)

private lemma factorial_le_stirling_robbins {m : ℕ} (hm : 1 ≤ m) :
    (m.factorial : ℝ) ≤ Real.sqrt (2 * Real.pi * m) * ((m : ℝ) / Real.exp 1) ^ m *
      Real.exp (1 / (12 * (m : ℝ))) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  have hpos_seq : 0 < Stirling.stirlingSeq (k + 1) := Stirling.stirlingSeq'_pos k
  have hlog := log_stirlingSeq_sub_log_sqrt_pi_le hm
  have hexp : Stirling.stirlingSeq (k + 1) ≤
      Real.sqrt Real.pi * Real.exp (1 / (12 * ((k + 1 : ℕ) : ℝ))) := by
    rw [← Real.log_le_log_iff hpos_seq (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_exp]
    linarith
  rw [Stirling.stirlingSeq, div_le_iff₀ (by positivity)] at hexp
  refine hexp.trans_eq ?_
  have h1 : Real.sqrt Real.pi * Real.sqrt (2 * ((k + 1 : ℕ) : ℝ)) =
      Real.sqrt (2 * Real.pi * ((k + 1 : ℕ) : ℝ)) := by
    rw [← Real.sqrt_mul Real.pi_nonneg]
    congr 1; ring
  calc Real.sqrt Real.pi * Real.exp (1 / (12 * ((k + 1 : ℕ) : ℝ))) *
        (Real.sqrt (2 * ((k + 1 : ℕ) : ℝ)) * (((k + 1 : ℕ) : ℝ) / Real.exp 1) ^ (k + 1))
    _ = (Real.sqrt Real.pi * Real.sqrt (2 * ((k + 1 : ℕ) : ℝ))) *
          (((k + 1 : ℕ) : ℝ) / Real.exp 1) ^ (k + 1) *
          Real.exp (1 / (12 * ((k + 1 : ℕ) : ℝ))) := by ring
    _ = _ := by rw [h1]

private lemma choose_one_entropy_lower {n : ℕ} (hn : 2 ≤ n) :
    (1 / Real.sqrt (8 * (n : ℝ) * ((1 : ℝ) / n) * (1 - (1 : ℝ) / n))) *
      (2 : ℝ) ^ ((n : ℝ) * (Real.binEntropy ((1 : ℝ) / n) / Real.log 2)) ≤
      (n.choose 1 : ℝ) := by
  let k : ℕ := n - 1
  have hk1 : 1 ≤ k := by omega
  have hnk : n = k + 1 := by omega
  have hn_pos : (0 : ℝ) < n := by positivity
  have hk_pos : (0 : ℝ) < k := by positivity
  rw [Nat.choose_one_right,
    show (1 : ℝ) / (n : ℝ) = ((1 : ℕ) : ℝ) / (n : ℝ) by norm_num,
    rpow_binEntropy_eq_inv_pow_mul_pow zero_lt_one (by omega : 1 < n)]
  have h1mn : 1 - (1 : ℝ) / n = (k : ℝ) / n := by
    rw [hnk]; push_cast; field_simp [hn_pos.ne']; ring
  have hwt : (((1 : ℕ) : ℝ) / n) ^ 1 * (1 - ((1 : ℕ) : ℝ) / n) ^ (n - 1) =
      ((n : ℝ) * (1 + 1 / (k : ℝ)) ^ k)⁻¹ := by
    rw [Nat.cast_one, pow_one, h1mn, show n - 1 = k from rfl,
      show (1 : ℝ) + 1 / (k : ℝ) = (n : ℝ) / (k : ℝ) by
        rw [hnk]; push_cast; field_simp [hk_pos.ne']]
    field_simp [hn_pos.ne', hk_pos.ne']
    rw [← mul_pow, mul_comm ((k : ℝ) / n), div_mul_div_cancel₀ hk_pos.ne', div_self hn_pos.ne',
      one_pow]
  have hrad : 8 * (n : ℝ) * (((1 : ℕ) : ℝ) / n) * (1 - ((1 : ℕ) : ℝ) / n) =
      8 * (k : ℝ) / (n : ℝ) := by
    rw [Nat.cast_one, h1mn]; field_simp [hn_pos.ne']
  rw [hwt, inv_inv, hrad]
  suffices hpow : (1 + 1 / (k : ℝ)) ^ k ≤ Real.sqrt (8 * (k : ℝ) / (n : ℝ)) by
    have hsqrt_pos : 0 < Real.sqrt (8 * (k : ℝ) / (n : ℝ)) := by positivity
    calc 1 / Real.sqrt (8 * (k : ℝ) / (n : ℝ)) * ((n : ℝ) * (1 + 1 / (k : ℝ)) ^ k)
      _ = (n : ℝ) * ((1 + 1 / (k : ℝ)) ^ k / Real.sqrt (8 * (k : ℝ) / (n : ℝ))) := by ring
      _ ≤ (n : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left ((div_le_one hsqrt_pos).mpr hpow) hn_pos.le
      _ = (n : ℝ) := mul_one _
  refine Real.le_sqrt_of_sq_le ?_
  by_cases hk12 : k ≤ 12
  · rw [hnk]; push_cast
    interval_cases k <;> norm_num
  · push Not at hk12
    have hexp1 : (1 + 1 / (k : ℝ)) ^ k ≤ Real.exp 1 := by
      have h1 : 1 + 1 / (k : ℝ) ≤ Real.exp (1 / (k : ℝ)) := by
        linarith [Real.add_one_le_exp (1 / (k : ℝ))]
      calc (1 + 1 / (k : ℝ)) ^ k
        _ ≤ (Real.exp (1 / (k : ℝ))) ^ k := pow_le_pow_left₀ (by positivity) h1 k
        _ = Real.exp ((k : ℝ) * (1 / (k : ℝ))) := (Real.exp_nat_mul _ k).symm
        _ = Real.exp 1 := by rw [mul_one_div_cancel hk_pos.ne']
    have he_sq : ((1 + 1 / (k : ℝ)) ^ k) ^ 2 ≤ (2.72 : ℝ) ^ 2 := by
      refine pow_le_pow_left₀ (by positivity) ?_ 2
      exact hexp1.trans (Real.exp_one_lt_d9.le.trans (by norm_num))
    refine he_sq.trans ?_
    rw [hnk]; push_cast
    rw [le_div_iff₀ (by positivity)]
    have hk13 : (13 : ℝ) ≤ k := by exact_mod_cast hk12
    linarith

/-- **Binomial coefficient binary-entropy lower bound**:
for `1 ≤ m` and `m ≤ n - 1`,
`(1 / √(8 * n * (m / n) * (1 - m / n))) * 2 ^ (n * (binEntropy (m / n) / log 2)) ≤ n.choose m`. -/
theorem rpow_binEntropy_div_sqrt_le_choose {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n - 1) :
    (1 / Real.sqrt (8 * (n : ℝ) * ((m : ℝ) / n) * (1 - (m : ℝ) / n))) *
      (2 : ℝ) ^ ((n : ℝ) * (Real.binEntropy ((m : ℝ) / n) / Real.log 2)) ≤
      (n.choose m : ℝ) := by
  have hn2 : 2 ≤ n := by omega
  have hmn_lt : m < n := by omega
  have hnm1 : 1 ≤ n - m := by omega
  rcases eq_or_lt_of_le hm1 with rfl | hm2
  · simpa using choose_one_entropy_lower hn2
  rcases eq_or_lt_of_le hnm1 with hnm_eq | hnm2
  · have hm_eq : m = n - 1 := by omega
    subst hm_eq
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    have h1m : 1 - ((n - 1 : ℕ) : ℝ) / n = (1 : ℝ) / n := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]; field_simp [hn0]; ring
    have hsymm_rad :
        8 * (n : ℝ) * (((n - 1 : ℕ) : ℝ) / n) * (1 - ((n - 1 : ℕ) : ℝ) / n) =
          8 * (n : ℝ) * ((1 : ℝ) / n) * (1 - (1 : ℝ) / n) := by
      rw [h1m, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      field_simp [hn0]
    have hsymm_ent : Real.binEntropy (((n - 1 : ℕ) : ℝ) / n) = Real.binEntropy ((1 : ℝ) / n) := by
      rw [← Real.binEntropy_one_sub, h1m]
    rw [hsymm_rad, hsymm_ent, Nat.choose_symm (by omega : 1 ≤ n)]
    simpa [Nat.sub_sub_self (by omega : 1 ≤ n)] using choose_one_entropy_lower hn2
  · have hn0 : (0 : ℝ) < n := by positivity
    have hm_pos : (0 : ℝ) < m := by positivity
    have hnm_pos : (0 : ℝ) < (n - m : ℕ) := by positivity
    have h1m : 1 - (m : ℝ) / n = ((n - m : ℕ) : ℝ) / n := by
      rw [Nat.cast_sub hmn_lt.le]; field_simp [hn0.ne']
    have hch_eq :
        (n.choose m : ℝ) = (n.factorial : ℝ) / ((m.factorial : ℝ) * ((n - m).factorial : ℝ)) := by
      have h := congrArg (Nat.cast (R := ℝ)) (Nat.choose_mul_factorial_mul_factorial hmn_lt.le)
      push_cast at h; rw [eq_div_iff (by positivity)]; linarith
    have hlow_n := Stirling.le_factorial_stirling n
    have hup_m := factorial_le_stirling_robbins (by omega : 1 ≤ m)
    have hup_nm := factorial_le_stirling_robbins (by omega : 1 ≤ n - m)
    have hdiv :
        (Real.sqrt (2 * Real.pi * n) * ((n : ℝ) / Real.exp 1) ^ n) /
          ((Real.sqrt (2 * Real.pi * m) * ((m : ℝ) / Real.exp 1) ^ m *
              Real.exp (1 / (12 * (m : ℝ)))) *
            (Real.sqrt (2 * Real.pi * (n - m : ℕ)) * (((n - m : ℕ) : ℝ) / Real.exp 1) ^ (n - m) *
              Real.exp (1 / (12 * ((n - m : ℕ) : ℝ))))) ≤
          (n.choose m : ℝ) := by
      rw [hch_eq]
      exact div_le_div₀ (by positivity) hlow_n (by positivity)
        (mul_le_mul hup_m hup_nm (by positivity) (by positivity))
    refine le_trans ?_ hdiv
    rw [rpow_binEntropy_eq_inv_pow_mul_pow (by omega : 0 < m) hmn_lt]
    have hexp_pow : (Real.exp 1) ^ n = (Real.exp 1) ^ m * (Real.exp 1) ^ (n - m) := by
      rw [← pow_add, Nat.add_sub_of_le hmn_lt.le]
    have hn_pow : (n : ℝ) ^ n = (n : ℝ) ^ m * (n : ℝ) ^ (n - m) := by
      rw [← pow_add, Nat.add_sub_of_le hmn_lt.le]
    have hsqrt_prod :
        Real.sqrt (2 * Real.pi * m) * Real.sqrt (2 * Real.pi * (n - m : ℕ)) =
          Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi * n) *
            Real.sqrt ((n : ℝ) * ((m : ℝ) / n) * (1 - (m : ℝ) / n)) := by
      have hprod_eq : (2 * Real.pi * m) * (2 * Real.pi * (n - m : ℕ)) =
          (2 * Real.pi) * (2 * Real.pi * n) *
            ((n : ℝ) * ((m : ℝ) / n) * (((n - m : ℕ) : ℝ) / n)) := by
        field_simp [hn0.ne']
      rw [← Real.sqrt_mul (by positivity), h1m, hprod_eq,
        Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
    have hexp_sum :
        Real.exp (1 / (12 * (m : ℝ))) * Real.exp (1 / (12 * ((n - m : ℕ) : ℝ))) ≤
          Real.exp (1 / 12) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hm2' : (2 : ℝ) ≤ m := by exact_mod_cast hm2
      have hnm2' : (2 : ℝ) ≤ (n - m : ℕ) := by exact_mod_cast hnm2
      have h1 : 1 / (12 * (m : ℝ)) ≤ 1 / 24 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      have h2 : 1 / (12 * ((n - m : ℕ) : ℝ)) ≤ 1 / 24 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      linarith
    have hconst : Real.sqrt (2 * Real.pi) * Real.exp (1 / 12) ≤ Real.sqrt 8 := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.exp_nat_mul]
      have hexp6 : Real.exp ((2 : ℕ) * (1 / 12 : ℝ)) ≤ 6 / 5 := by
        have h := Real.add_one_le_exp (-(1 / 6 : ℝ))
        have hpos : 0 < Real.exp (-(1 / 6 : ℝ)) := exp_pos _
        have hinv : Real.exp ((2 : ℕ) * (1 / 12 : ℝ)) = (Real.exp (-(1 / 6 : ℝ)))⁻¹ := by
          rw [← Real.exp_neg]; congr 1; push_cast; ring
        rw [hinv, inv_le_iff_one_le_mul₀ hpos]
        linarith
      have hpi : Real.pi < 3.15 := Real.pi_lt_d2
      nlinarith [Real.pi_pos, exp_pos ((2 : ℕ) * (1 / 12 : ℝ))]
    have halg :
        (Real.sqrt (2 * Real.pi * n) * ((n : ℝ) / Real.exp 1) ^ n) /
          ((Real.sqrt (2 * Real.pi * m) * ((m : ℝ) / Real.exp 1) ^ m *
              Real.exp (1 / (12 * (m : ℝ)))) *
            (Real.sqrt (2 * Real.pi * (n - m : ℕ)) * (((n - m : ℕ) : ℝ) / Real.exp 1) ^ (n - m) *
              Real.exp (1 / (12 * ((n - m : ℕ) : ℝ))))) =
        (1 / (Real.sqrt (2 * Real.pi) *
            (Real.exp (1 / (12 * (m : ℝ))) * Real.exp (1 / (12 * ((n - m : ℕ) : ℝ)))) *
            Real.sqrt ((n : ℝ) * ((m : ℝ) / n) * (1 - (m : ℝ) / n)))) *
          (((m : ℝ) / n) ^ m * (1 - (m : ℝ) / n) ^ (n - m))⁻¹ := by
      have hrearr :
          (Real.sqrt (2 * Real.pi * m) * ((m : ℝ) / Real.exp 1) ^ m *
              Real.exp (1 / (12 * (m : ℝ)))) *
            (Real.sqrt (2 * Real.pi * (n - m : ℕ)) * (((n - m : ℕ) : ℝ) / Real.exp 1) ^ (n - m) *
              Real.exp (1 / (12 * ((n - m : ℕ) : ℝ)))) =
          (Real.sqrt (2 * Real.pi * m) * Real.sqrt (2 * Real.pi * (n - m : ℕ))) *
            (((m : ℝ) / Real.exp 1) ^ m * (((n - m : ℕ) : ℝ) / Real.exp 1) ^ (n - m)) *
            (Real.exp (1 / (12 * (m : ℝ))) * Real.exp (1 / (12 * ((n - m : ℕ) : ℝ)))) := by ring
      rw [hrearr, hsqrt_prod, h1m, div_pow, div_pow, div_pow, div_pow, div_pow, hexp_pow, hn_pow]
      have hpi_ne : Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
      have hpiN_ne : Real.sqrt (2 * Real.pi * n) ≠ 0 := by positivity
      have hrad_ne : Real.sqrt ((n : ℝ) * ((m : ℝ) / n) * (((n - m : ℕ) : ℝ) / n)) ≠ 0 := by
        positivity
      have hexp_m : Real.exp 1 ^ m ≠ 0 := by positivity
      have hexp_nm : Real.exp 1 ^ (n - m) ≠ 0 := by positivity
      have hm_pow : (m : ℝ) ^ m ≠ 0 := by positivity
      have hnm_pow : ((n - m : ℕ) : ℝ) ^ (n - m) ≠ 0 := by positivity
      have hn_pow_m : (n : ℝ) ^ m ≠ 0 := by positivity
      have hn_pow_nm : (n : ℝ) ^ (n - m) ≠ 0 := by positivity
      have he1 : Real.exp (1 / (12 * (m : ℝ))) ≠ 0 := by positivity
      have he2 : Real.exp (1 / (12 * ((n - m : ℕ) : ℝ))) ≠ 0 := by positivity
      field_simp [hpi_ne, hpiN_ne, hrad_ne, hexp_m, hexp_nm, hm_pow, hnm_pow, hn_pow_m,
        hn_pow_nm, he1, he2]
    have h1mp_pos : 0 < 1 - (m : ℝ) / n := by
      rw [h1m]; positivity
    have hrad_pos : 0 < (n : ℝ) * ((m : ℝ) / n) * (1 - (m : ℝ) / n) := by positivity
    rw [halg]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have hsqrt8 :
        Real.sqrt (8 * (n : ℝ) * ((m : ℝ) / n) * (1 - (m : ℝ) / n)) =
          Real.sqrt 8 * Real.sqrt ((n : ℝ) * ((m : ℝ) / n) * (1 - (m : ℝ) / n)) := by
      rw [show 8 * (n : ℝ) * ((m : ℝ) / n) * (1 - (m : ℝ) / n) =
        8 * ((n : ℝ) * ((m : ℝ) / n) * (1 - (m : ℝ) / n)) by ring,
        Real.sqrt_mul (by norm_num)]
    rw [hsqrt8]
    refine one_div_le_one_div_of_le (by positivity) ?_
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact (mul_le_mul_of_nonneg_left hexp_sum (by positivity)).trans hconst

end BinomialBounds

end Papers.arxiv_2210_07754
