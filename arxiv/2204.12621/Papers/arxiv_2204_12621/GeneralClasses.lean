module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthieu Dolbeault, David Krieg, Mario
   Ullrich, "A sharp upper bound for sampling numbers in $L_{2}$", arXiv:2204.12621,
   https://arxiv.org/abs/2204.12621, DOI: https://doi.org/10.1016/j.acha.2022.12.001. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_12621.HilbertCorollaries
public import Papers.arxiv_2204_12621.NonHilbertTheorems
public import Papers.arxiv_2204_12621.DyadicExamples

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries

/-!
# General-Class Polynomial-Decay Corollaries, Sharpness, and Unbounded Counterexample

Formalization of Corollary `\ref{cor:non-Hilbert}` (`main.tex` L407--438, proved Section 6.3
L1584--1592) of Dolbeault, Krieg, and Ullrich (`arXiv:2204.12621v2`), together with sharpness
witnesses across all three parameter regimes and a counterexample (Item 2 in `README.md`
`## Formalization Notes`) showing that the `otherwise` branch (`0 < α < 1/2` or `α = 1/2, β ≤ 1`)
requires an $L^2$-boundedness hypothesis on $F$.

## Main declarations

* `cor_non_Hilbert_gt`, `cor_non_Hilbert_eq`, `cor_non_Hilbert_otherwise`, `cor_non_Hilbert`:
  repaired Corollary `\ref{cor:non-Hilbert}` (`\eqref{eq:UBg2}`) under standard Lean axioms.
* `cor_non_Hilbert_sharp_gt`, `cor_non_Hilbert_sharp_eq`, `cor_non_Hilbert_sharp_otherwise`,
  `cor_non_Hilbert_sharp`: matching sharpness witnesses (`walshRKHS`, `dyadicClass`,
  `logLogDyadicClass`) in all three parameter regimes.
* `unboundedLogLogDyadicClass`, `not_cor_non_Hilbert_without_bounded`: standard-Lean-axioms
  counterexample refuting literal `\eqref{eq:UBg2}` in the `otherwise` regime when
  $L^2$-boundedness of $F$ is omitted.

## Source correspondence

* `main.tex` (`arXiv:2204.12621v2`):
  Corollary `\ref{cor:non-Hilbert}` (L407--438) and Section 6.3 (L1584--1592).

## Formalization Notes

* `main.tex` L407--428 omits an $L^2$-boundedness hypothesis in the `otherwise` branch of
  `\eqref{eq:UBg2}` (`0 < α < 1/2` or `α = 1/2, β ≤ 1`), where asymptotic control
  `d_n(F) ≤ C₀ n^{-α} (log n)^{-β}` for large `n` leaves `d_0(F)` and `g_n(F)` unbounded
  (`not_cor_non_Hilbert_without_bounded`).
-/

public section

namespace Papers.arxiv_2204_12621

open Filter InnerProductSpace MeasureTheory Set TopologicalSpace
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace NNReal Topology

/-! ### 1. Repaired Corollary `\ref{cor:non-Hilbert}` (`\eqref{eq:UBg2}`) -/

section CorNonHilbert

private lemma log_div_le_log_of_ge {n m c : ℕ} (hc : 1 ≤ c)
    (h4c2 : 4 * c ^ 2 ≤ n) (hmn : n < c * (m + 1)) :
    (1 / 2 : ℝ) * Real.log (n : ℝ) ≤ Real.log (m : ℝ) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by nlinarith : 0 < n)
  have hm_ge_div : (n : ℝ) / (2 * (c : ℝ)) ≤ (m : ℝ) :=
    (div_le_iff₀ (by positivity)).mpr (by
      have hm1 : 1 ≤ m := by
        by_contra! hm0
        have hm_eq : m = 0 := by omega
        subst hm_eq
        nlinarith
      have hle : n ≤ m * (2 * c) := by
        have : c * (m + 1) ≤ m * (2 * c) := by nlinarith
        omega
      exact_mod_cast hle)
  have h2c_le : 2 * (c : ℝ) ≤ Real.sqrt (n : ℝ) :=
    Real.le_sqrt_of_sq_le (by exact_mod_cast (by nlinarith : (2 * c) ^ 2 ≤ n))
  have hsqrt_le : Real.sqrt (n : ℝ) ≤ (m : ℝ) :=
    ((le_div_iff₀ (by positivity)).mpr ((mul_le_mul_of_nonneg_left h2c_le
      (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt hn_pos.le))).trans hm_ge_div
  have h1 := Real.log_le_log (Real.sqrt_pos.mpr hn_pos) hsqrt_le
  rwa [Real.sqrt_eq_rpow, Real.log_rpow hn_pos] at h1

private lemma rpow_neg_div_le {n m c : ℕ} {γ : ℝ} (hγ : 0 ≤ γ) (hc : 1 ≤ c)
    (h4c2 : 4 * c ^ 2 ≤ n) (hmn : n < c * (m + 1)) :
    (m : ℝ) ^ (-γ) ≤ (2 * (c : ℝ)) ^ γ * (n : ℝ) ^ (-γ) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by nlinarith : 0 < n)
  have hm_ge_div : (n : ℝ) / (2 * (c : ℝ)) ≤ (m : ℝ) :=
    (div_le_iff₀ (by positivity)).mpr (by
      have hm1 : 1 ≤ m := by
        by_contra! hm0
        have hm_eq : m = 0 := by omega
        subst hm_eq
        nlinarith
      have hle : n ≤ m * (2 * c) := by
        have : c * (m + 1) ≤ m * (2 * c) := by nlinarith
        omega
      exact_mod_cast hle)
  have h1 := Real.rpow_le_rpow_of_nonpos (div_pos hn_pos (by positivity)) hm_ge_div
    (neg_nonpos.mpr hγ)
  rw [Real.div_rpow hn_pos.le (by positivity), div_eq_mul_inv,
    ← Real.rpow_neg (by positivity : (0 : ℝ) ≤ 2 * c), neg_neg] at h1
  exact h1.trans_eq (mul_comm _ _)

private lemma log_rpow_div_le {n m : ℕ} (hm2 : 2 ≤ m) (hmn : m ≤ n)
    (hhalf : (1 / 2 : ℝ) * Real.log (n : ℝ) ≤ Real.log (m : ℝ)) (γ : ℝ) :
    (Real.log (m : ℝ)) ^ γ ≤ (2 : ℝ) ^ |γ| * (Real.log (n : ℝ)) ^ γ := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlogm_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  by_cases hγ : 0 ≤ γ
  · exact (Real.rpow_le_rpow hlogm_pos.le (Real.log_le_log hm_pos (by exact_mod_cast hmn))
      hγ).trans (le_mul_of_one_le_left (Real.rpow_nonneg hlogn_pos.le _)
      (Real.one_le_rpow one_le_two (abs_nonneg γ)))
  · have h1 := Real.rpow_le_rpow_of_nonpos (by positivity) hhalf (by linarith : γ ≤ 0)
    rw [Real.mul_rpow (by positivity) hlogn_pos.le, one_div, Real.inv_rpow zero_le_two,
      ← Real.rpow_neg zero_le_two] at h1
    rwa [abs_of_neg (not_le.mp hγ)]

/-- Case 1 of Corollary `\ref{cor:non-Hilbert}` (`1/2 < α`): if `F` and `μ` satisfy Assumption A
and $d_n(F) \le C_0 n^{-\alpha} (\log n)^{-\beta}$ for all $n \ge N_0$, then
$g_n(F) \le C_0 K n^{-\alpha} (\log n)^{-\beta}$ for all large $n$. -/
theorem cor_non_Hilbert_gt (α β : ℝ) (hα : 1 / 2 < α) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {D : Type*} {_mD : MeasurableSpace D} {μ : Measure D} [Nonempty D]
        (F : Set (D → ℂ)) (hA : Function.IsAssumptionA μ F) {C₀ : ℝ}, 0 ≤ C₀ → ∀ {N₀ : ℕ},
        (∀ n ≥ N₀, Metric.kolmogorovWidthE ℂ
            (Set.range fun f : F ↦ (hA.memLp f.1 f.2).toLp f.1) n ≤
          ENNReal.ofReal (C₀ * (n : ℝ) ^ (-α) * (Real.log n) ^ (-β))) →
        ∃ N₁ : ℕ, ∀ n ≥ N₁,
          MeasureTheory.samplingNumberE ℂ μ F n ≤
            ENNReal.ofReal (C₀ * K * (n : ℝ) ^ (-α) * (Real.log n) ^ (-β)) := by
  have hα_pos : 0 < α := by linarith
  have hinv_lt2 : 1 / α < 2 := (div_lt_iff₀ hα_pos).mpr (by linarith)
  let p : ℝ := (1 / α + 2) / 2
  have hp_gt : 1 / α < p := by dsimp [p]; linarith
  have hp0 : 0 < p := (one_div_pos.mpr hα_pos).trans hp_gt
  have hp2 : p < 2 := by dsimp [p]; linarith
  have hpa : 1 < p * α := by
    calc 1 = (1 / α) * α := by field_simp [hα_pos.ne']
      _ < p * α := mul_lt_mul_of_pos_right hp_gt hα_pos
  obtain ⟨K_tail, hK_tail, htail⟩ := tail_rpow_log_bound (p * α) (p * β) (Or.inl hpa)
  obtain ⟨c, hc_pos, hthm⟩ := thm_non_Hilbert p hp0 hp2
  let K : ℝ := K_tail ^ (1 / p) * (2 * (c : ℝ)) ^ α * (2 : ℝ) ^ |β|
  refine ⟨K, by positivity, fun {D _mD μ _} F hA {C₀} hC₀ {N₀} hd ↦ ?_⟩
  let S : Set (Lp ℂ 2 μ) := Set.range fun f : F ↦ (hA.memLp f.1 f.2).toLp f.1
  refine ⟨max (c * max N₀ 2) (4 * c ^ 2), fun n hn ↦ ?_⟩
  let m : ℕ := n / c
  have hm_ge : max N₀ 2 ≤ m :=
    (Nat.le_div_iff_mul_le hc_pos).mpr (by simpa [mul_comm] using le_trans (le_max_left _ _) hn)
  have hm_N₀ : N₀ ≤ m := le_trans (le_max_left _ _) hm_ge
  have hm2 : 2 ≤ m := le_trans (le_max_right _ _) hm_ge
  have hm1 : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm1
  have hn4c2 : 4 * c ^ 2 ≤ n := le_trans (le_max_right _ _) hn
  have hlt : n < c * (m + 1) := Nat.lt_mul_div_succ n hc_pos
  have hmn : m ≤ n := Nat.div_le_self n c
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by have := hc_pos; nlinarith : 0 < n)
  have hlogm_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
  have hlogn_pos : 0 < Real.log (n : ℝ) :=
    Real.log_pos (by exact_mod_cast (by have := hc_pos; nlinarith : 1 < n))
  have hterm (k : {k : ℕ // m ≤ k}) :
      Metric.kolmogorovWidthE ℂ S k.1 ^ p ≤
        ENNReal.ofReal (C₀ ^ p * ((k.1 : ℝ) ^ (-(p * α)) * (Real.log k.1) ^ (-(p * β)))) := by
    have hk2 : 2 ≤ k.1 := hm2.trans k.2
    have hk_pos : (0 : ℝ) < k.1 := by exact_mod_cast (by omega : 0 < k.1)
    have hlogk_pos : 0 < Real.log (k.1 : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < k.1))
    have hdk := ENNReal.rpow_le_rpow (hd k.1 (hm_N₀.trans k.2)) hp0.le
    refine hdk.trans_eq ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0.le, Real.mul_rpow (by positivity)
      (Real.rpow_nonneg hlogk_pos.le _), Real.mul_rpow hC₀ (Real.rpow_nonneg hk_pos.le _),
      ← Real.rpow_mul hk_pos.le, ← Real.rpow_mul hlogk_pos.le, mul_assoc (C₀ ^ p),
      show -α * p = -(p * α) by ring, show -β * p = -(p * β) by ring]
  have htail_m := htail m hm2
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hpa h] at htail_m
  have hsum_bd : ∑' k : {k : ℕ // m ≤ k}, Metric.kolmogorovWidthE ℂ S k.1 ^ p ≤
      ENNReal.ofReal (C₀ ^ p * ∑' k : {k : ℕ // m ≤ k},
        (k.1 : ℝ) ^ (-(p * α)) * (Real.log k.1) ^ (-(p * β))) := by
    have hrhs := ENNReal.ofReal_tsum_of_nonneg
      (f := fun k : {k : ℕ // m ≤ k} ↦
        C₀ ^ p * ((k.1 : ℝ) ^ (-(p * α)) * (Real.log k.1) ^ (-(p * β))))
      (fun k ↦ mul_nonneg (by positivity) (mul_nonneg (by positivity)
        (Real.rpow_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k.1))) _)))
      (htail_m.1.mul_left _)
    rw [tsum_mul_left] at hrhs
    exact (tsum_le_tsum hterm).trans_eq hrhs.symm
  have havg_bd : (ENNReal.ofReal (m : ℝ)⁻¹ * ∑' k : {k : ℕ // m ≤ k},
        Metric.kolmogorovWidthE ℂ S k.1 ^ p) ^ (1 / p) ≤
      ENNReal.ofReal (C₀ * K_tail ^ (1 / p) * (m : ℝ) ^ (-α) * (Real.log m) ^ (-β)) := by
    have h1 : ENNReal.ofReal (m : ℝ)⁻¹ * ∑' k : {k : ℕ // m ≤ k},
          Metric.kolmogorovWidthE ℂ S k.1 ^ p ≤
        ENNReal.ofReal (C₀ ^ p * K_tail * (m : ℝ) ^ (-(p * α)) * (Real.log m) ^ (-(p * β))) := by
      refine (mul_le_mul_right hsum_bd _).trans ?_
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hm_pos.le)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hmul := mul_le_mul_of_nonneg_left htail_m.2 (by positivity : 0 ≤ C₀ ^ p)
      exact (by ring : _ = C₀ ^ p * ((m : ℝ)⁻¹ * ∑' k : {k : ℕ // m ≤ k},
        (k.1 : ℝ) ^ (-(p * α)) * (Real.log k.1) ^ (-(p * β)))).trans_le
        (hmul.trans_eq (by ring))
    refine (ENNReal.rpow_le_rpow h1 (one_div_pos.mpr hp0).le).trans_eq ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (one_div_pos.mpr hp0).le]
    congr 1
    rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hlogm_pos.le _),
      Real.mul_rpow (by positivity) (Real.rpow_nonneg hm_pos.le _),
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul hC₀, ← Real.rpow_mul hm_pos.le, ← Real.rpow_mul hlogm_pos.le,
      show p * (1 / p) = 1 by field_simp [hp0.ne'], Real.rpow_one,
      show -(p * α) * (1 / p) = -α by field_simp [hp0.ne'],
      show -(p * β) * (1 / p) = -β by field_simp [hp0.ne']]
  have hlog_bd := log_div_le_log_of_ge hc_pos hn4c2 hlt
  have hm_rpow := rpow_neg_div_le hα_pos.le hc_pos hn4c2 hlt
  have hlogm_rpow := log_rpow_div_le hm2 hmn hlog_bd (-β)
  rw [abs_neg] at hlogm_rpow
  have hfinal_real : C₀ * K_tail ^ (1 / p) * (m : ℝ) ^ (-α) * (Real.log m) ^ (-β) ≤
      C₀ * K * (n : ℝ) ^ (-α) * (Real.log n) ^ (-β) := by
    have hprod := mul_le_mul hm_rpow hlogm_rpow (by positivity) (by positivity)
    exact ((mul_le_mul_of_nonneg_left hprod (by positivity : 0 ≤ C₀ * K_tail ^ (1 / p))).trans_eq
      (by dsimp [K]; ring)).trans_eq' (by ring)
  exact ((MeasureTheory.samplingNumberE_antitone ℂ μ F (Nat.mul_div_le n c)).trans
    (hthm F hA m hm1)).trans (havg_bd.trans (ENNReal.ofReal_le_ofReal hfinal_real))

/-- Case 2 of Corollary `\ref{cor:non-Hilbert}` (`α = 1/2`, `1 < β`): if `F` and `μ` satisfy
Assumption A and $d_n(F) \le C_0 n^{-1/2} (\log n)^{-\beta}$ for all $n \ge N_0$, then
$g_n(F) \le C_0 K n^{-1/2} (\log n)^{-\beta + 1}$ for all large $n$. -/
theorem cor_non_Hilbert_eq (β : ℝ) (hβ : 1 < β) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {D : Type*} {_mD : MeasurableSpace D} {μ : Measure D} [Nonempty D]
        (F : Set (D → ℂ)) (hA : Function.IsAssumptionA μ F) {C₀ : ℝ}, 0 ≤ C₀ → ∀ {N₀ : ℕ},
        (∀ n ≥ N₀, Metric.kolmogorovWidthE ℂ
            (Set.range fun f : F ↦ (hA.memLp f.1 f.2).toLp f.1) n ≤
          ENNReal.ofReal (C₀ * (n : ℝ) ^ (-(1 / 2 : ℝ)) * (Real.log n) ^ (-β))) →
        ∃ N₁ : ℕ, ∀ n ≥ N₁,
          MeasureTheory.samplingNumberE ℂ μ F n ≤
            ENNReal.ofReal (C₀ * K * (n : ℝ) ^ (-(1 / 2 : ℝ)) * (Real.log n) ^ (-β + 1)) := by
  let s : ℝ := β / 2
  have hs : 1 / 2 < s := by dsimp [s]; linarith
  obtain ⟨c, hc_pos, hbound_all⟩ := thm_non_Hilbert_boundary
  obtain ⟨c_s, hc_s, hthm⟩ := hbound_all s hs
  obtain ⟨K_tail, hK_tail, htail⟩ := tail_rpow_log_bound 1 β (Or.inr ⟨rfl, hβ⟩)
  let K : ℝ := Real.sqrt (c_s * K_tail * (2 * (c : ℝ)) * (2 : ℝ) ^ (2 * β - 2))
  refine ⟨K, Real.sqrt_pos.mpr (by positivity), fun {D _mD μ _} F hA {C₀} hC₀ {N₀} hd ↦ ?_⟩
  let S : Set (Lp ℂ 2 μ) := Set.range fun f : F ↦ (hA.memLp f.1 f.2).toLp f.1
  refine ⟨max (c * max N₀ 2) (4 * c ^ 2), fun n hn ↦ ?_⟩
  let m : ℕ := n / c
  have hm_ge : max N₀ 2 ≤ m :=
    (Nat.le_div_iff_mul_le hc_pos).mpr (by simpa [mul_comm] using le_trans (le_max_left _ _) hn)
  have hm_N₀ : N₀ ≤ m := le_trans (le_max_left _ _) hm_ge
  have hm2 : 2 ≤ m := le_trans (le_max_right _ _) hm_ge
  have hm1 : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm1
  have hn4c2 : 4 * c ^ 2 ≤ n := le_trans (le_max_right _ _) hn
  have hlt : n < c * (m + 1) := Nat.lt_mul_div_succ n hc_pos
  have hmn : m ≤ n := Nat.div_le_self n c
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by have := hc_pos; nlinarith : 0 < n)
  have hlogm_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
  have hlogn_pos : 0 < Real.log (n : ℝ) :=
    Real.log_pos (by exact_mod_cast (by have := hc_pos; nlinarith : 1 < n))
  have hterm (k : {k : ℕ // m ≤ k}) :
      Metric.kolmogorovWidthE ℂ S k.1 ^ 2 * ENNReal.ofReal ((Real.log k.1) ^ (2 * s)) ≤
        ENNReal.ofReal (C₀ ^ 2 * ((k.1 : ℝ) ^ (-1 : ℝ) * (Real.log k.1) ^ (-β))) := by
    have hk2 : 2 ≤ k.1 := hm2.trans k.2
    have hk_pos : (0 : ℝ) < k.1 := by exact_mod_cast (by omega : 0 < k.1)
    have hlogk_pos : 0 < Real.log (k.1 : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < k.1))
    have hdk2 := pow_le_pow_left' (hd k.1 (hm_N₀.trans k.2)) 2
    have hdk2' : Metric.kolmogorovWidthE ℂ S k.1 ^ 2 ≤
        ENNReal.ofReal (C₀ ^ 2 * (k.1 : ℝ) ^ (-1 : ℝ) * (Real.log k.1) ^ (-(2 * β))) := by
      refine hdk2.trans_eq ?_
      rw [← ENNReal.ofReal_pow (by positivity), mul_pow, mul_pow,
        ← Real.rpow_natCast ((k.1 : ℝ) ^ (-(1 / 2 : ℝ))) 2, ← Real.rpow_mul hk_pos.le,
        ← Real.rpow_natCast ((Real.log (k.1 : ℝ)) ^ (-β)) 2, ← Real.rpow_mul hlogk_pos.le]
      congr 1; ring_nf
    refine (mul_le_mul_left hdk2' _).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hlog_add : (Real.log (k.1 : ℝ)) ^ (-(2 * β)) * (Real.log (k.1 : ℝ)) ^ (2 * s) =
        (Real.log (k.1 : ℝ)) ^ (-β) := by
      rw [← Real.rpow_add hlogk_pos]; congr 1; dsimp [s]; ring
    rw [mul_assoc (C₀ ^ 2 * (k.1 : ℝ) ^ (-1 : ℝ)), hlog_add, mul_assoc]
  have htail_m := htail m hm2
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl 1)] at htail_m
  have hsum_tail_le : ∑' k : {k : ℕ // m ≤ k},
        (k.1 : ℝ) ^ (-1 : ℝ) * (Real.log k.1) ^ (-β) ≤
      K_tail * (Real.log m) ^ (-β + 1) := by
    have h1 := mul_le_mul_of_nonneg_left htail_m.2 hm_pos.le
    rw [← mul_assoc, mul_inv_cancel₀ hm_pos.ne', one_mul] at h1
    refine h1.trans_eq ?_
    rw [Real.rpow_neg_one]; field_simp [hm_pos.ne']
  have hsum_bd : ∑' k : {k : ℕ // m ≤ k},
        Metric.kolmogorovWidthE ℂ S k.1 ^ 2 * ENNReal.ofReal ((Real.log k.1) ^ (2 * s)) ≤
      ENNReal.ofReal (C₀ ^ 2 * K_tail * (Real.log m) ^ (-β + 1)) := by
    have hrhs := ENNReal.ofReal_tsum_of_nonneg
      (f := fun k : {k : ℕ // m ≤ k} ↦
        C₀ ^ 2 * ((k.1 : ℝ) ^ (-1 : ℝ) * (Real.log k.1) ^ (-β)))
      (fun k ↦ mul_nonneg (sq_nonneg C₀) (mul_nonneg (by positivity)
        (Real.rpow_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k.1))) _)))
      (htail_m.1.mul_left _)
    rw [tsum_mul_left] at hrhs
    exact (tsum_le_tsum hterm).trans ((hrhs ▸ ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left hsum_tail_le (sq_nonneg C₀))).trans_eq (by ring_nf))
  have hsq_bd : MeasureTheory.samplingNumberE ℂ μ F (c * m) ^ 2 ≤
      ENNReal.ofReal (C₀ * K * (n : ℝ) ^ (-(1 / 2 : ℝ)) * (Real.log n) ^ (-β + 1)) ^ 2 := by
    refine (hthm F hA m hm2).trans ((mul_le_mul_right hsum_bd _).trans ?_)
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_pow (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hlog_exp : (Real.log (m : ℝ)) ^ (-2 * s + 1) * (Real.log (m : ℝ)) ^ (-β + 1) =
        (Real.log (m : ℝ)) ^ (-(2 * β - 2)) := by
      rw [← Real.rpow_add hlogm_pos]; congr 1; dsimp [s]; ring
    have hm_inv_bd : (m : ℝ)⁻¹ ≤ (2 * (c : ℝ)) * (n : ℝ) ^ (-1 : ℝ) := by
      simpa only [Real.rpow_neg_one, Real.rpow_one] using
        rpow_neg_div_le (by norm_num : (0 : ℝ) ≤ 1) hc_pos hn4c2 hlt
    have hlog_bd := log_div_le_log_of_ge hc_pos hn4c2 hlt
    have hlogm_rpow := log_rpow_div_le hm2 hmn hlog_bd (-(2 * β - 2))
    rw [abs_neg, abs_of_pos (by linarith : 0 < 2 * β - 2)] at hlogm_rpow
    have hK_sq : K ^ 2 = c_s * K_tail * (2 * (c : ℝ)) * (2 : ℝ) ^ (2 * β - 2) :=
      Real.sq_sqrt (by positivity)
    calc c_s * (m : ℝ)⁻¹ * (Real.log (m : ℝ)) ^ (-2 * s + 1) *
          (C₀ ^ 2 * K_tail * (Real.log (m : ℝ)) ^ (-β + 1))
        = C₀ ^ 2 * (c_s * K_tail) * (m : ℝ)⁻¹ *
            ((Real.log (m : ℝ)) ^ (-2 * s + 1) * (Real.log (m : ℝ)) ^ (-β + 1)) := by ring
      _ = C₀ ^ 2 * (c_s * K_tail) * (m : ℝ)⁻¹ * (Real.log (m : ℝ)) ^ (-(2 * β - 2)) := by
            rw [hlog_exp]
      _ ≤ C₀ ^ 2 * (c_s * K_tail) * ((2 * (c : ℝ)) * (n : ℝ) ^ (-1 : ℝ)) *
            ((2 : ℝ) ^ (2 * β - 2) * (Real.log (n : ℝ)) ^ (-(2 * β - 2))) := by
            gcongr
      _ = (C₀ * K * (n : ℝ) ^ (-(1 / 2 : ℝ)) * (Real.log (n : ℝ)) ^ (-β + 1)) ^ 2 := by
            rw [mul_pow, mul_pow, mul_pow, hK_sq,
              show ((n : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = (n : ℝ) ^ (-1 : ℝ) by
                rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hn_pos.le]; norm_num,
              show ((Real.log (n : ℝ)) ^ (-β + 1)) ^ 2 = (Real.log (n : ℝ)) ^ (-(2 * β - 2)) by
                rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hlogn_pos.le]
                congr 1; push_cast; ring]
            ring
  refine (MeasureTheory.samplingNumberE_antitone ℂ μ F (Nat.mul_div_le n c)).trans ?_
  by_contra! hgt
  have hlt_sq : ENNReal.ofReal
      (C₀ * K * (n : ℝ) ^ (-(1 / 2 : ℝ)) * (Real.log (n : ℝ)) ^ (-β + 1)) ^ 2 <
      MeasureTheory.samplingNumberE ℂ μ F (c * m) ^ 2 := by
    simp only [← ENNReal.rpow_natCast, Nat.cast_ofNat]
    exact ENNReal.rpow_lt_rpow hgt two_pos
  exact hlt_sq.not_ge hsq_bd

/-- Case 3 (`otherwise`) of Corollary `\ref{cor:non-Hilbert}`: under the repaired $L^2$-boundedness
hypothesis `∀ f ∈ F, eLpNorm f 2 μ ≤ ENNReal.ofReal B`, every sampling number is at most `B`
since `g_n(F) ≤ g_0(F) = sup_{f ∈ F} ‖f‖_{L^2} ≤ B`. -/
theorem cor_non_Hilbert_otherwise {D : Type*} {_mD : MeasurableSpace D} {μ : Measure D}
    [Nonempty D] (F : Set (D → ℂ)) {B : ℝ} (hbdd : ∀ f ∈ F, eLpNorm f 2 μ ≤ ENNReal.ofReal B)
    (n : ℕ) :
    MeasureTheory.samplingNumberE ℂ μ F n ≤ ENNReal.ofReal B := by
  refine (MeasureTheory.samplingNumberE_antitone ℂ μ F (Nat.zero_le n)).trans ?_
  rw [MeasureTheory.samplingNumberE_zero]
  exact iSup_le fun f ↦ hbdd f.1 f.2

/-- **Repaired Corollary `\ref{cor:non-Hilbert}` (`main.tex` L407--438, `\eqref{eq:UBg2}`).**
For any `α > 0` and `β : ℝ`, there exists `K > 0` depending only on `α, β` such that for any
nonempty domain `D`, measure `μ`, class `F` satisfying Assumption A with
$d_n(F) \le C_0 n^{-\alpha} (\log n)^{-\beta}$ for all $n \ge N_0$ (together with an $L^2$ bound
`∀ f ∈ F, eLpNorm f 2 μ ≤ ENNReal.ofReal B` in the `otherwise` regime
`¬ (1/2 < α ∨ (α = 1/2 ∧ 1 < β))`),
$g_n(F)$ satisfies the corresponding bound from `\eqref{eq:UBg2}` (`ENNReal.ofReal B` in the
`otherwise` branch). -/
theorem cor_non_Hilbert (α β : ℝ) (hα : 0 < α) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {D : Type*} {_mD : MeasurableSpace D} {μ : Measure D} [Nonempty D]
        (F : Set (D → ℂ)) (hA : Function.IsAssumptionA μ F) {C₀ : ℝ}, 0 ≤ C₀ → ∀ {N₀ : ℕ},
        (∀ n ≥ N₀, Metric.kolmogorovWidthE ℂ
            (Set.range fun f : F ↦ (hA.memLp f.1 f.2).toLp f.1) n ≤
          ENNReal.ofReal (C₀ * (n : ℝ) ^ (-α) * (Real.log n) ^ (-β))) →
        ∀ {B : ℝ}, 0 ≤ B →
        (¬ (1 / 2 < α ∨ (α = 1 / 2 ∧ 1 < β)) →
          ∀ f ∈ F, eLpNorm f 2 μ ≤ ENNReal.ofReal B) →
        ∃ N₁ : ℕ, ∀ n ≥ N₁,
          MeasureTheory.samplingNumberE ℂ μ F n ≤
            if 1 / 2 < α then
              ENNReal.ofReal (C₀ * K * (n : ℝ) ^ (-α) * (Real.log n) ^ (-β))
            else if α = 1 / 2 ∧ 1 < β then
              ENNReal.ofReal (C₀ * K * (n : ℝ) ^ (-α) * (Real.log n) ^ (-β + 1))
            else
              ENNReal.ofReal B := by
  by_cases hgt : 1 / 2 < α
  · obtain ⟨K, hK, hbd⟩ := cor_non_Hilbert_gt α β hgt
    refine ⟨K, hK, fun {D _mD μ _} F hA {C₀} hC₀ {N₀} hd {B} _ _ ↦ ?_⟩
    obtain ⟨N₁, hN₁⟩ := hbd F hA hC₀ hd
    exact ⟨N₁, fun n hn ↦ by
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hgt h]
      exact hN₁ n hn⟩
  · by_cases heq : α = 1 / 2 ∧ 1 < β
    · rcases heq with ⟨rfl, hβ⟩
      obtain ⟨K, hK, hbd⟩ := cor_non_Hilbert_eq β hβ
      refine ⟨K, hK, fun {D _mD μ _} F hA {C₀} hC₀ {N₀} hd {B} _ _ ↦ ?_⟩
      obtain ⟨N₁, hN₁⟩ := hbd F hA hC₀ hd
      exact ⟨N₁, fun n hn ↦ by
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hgt,
          ite_eq_left_iff.mpr fun h ↦ absurd ⟨rfl, hβ⟩ h]
        exact hN₁ n hn⟩
    · refine ⟨1, zero_lt_one, fun {D _mD μ _} F hA {C₀} _ {N₀} _ {B} _ hbdd ↦ ?_⟩
      have hotherwise : ¬ (1 / 2 < α ∨ (α = 1 / 2 ∧ 1 < β)) := fun h ↦ h.elim hgt heq
      refine ⟨0, fun n _ ↦ ?_⟩
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hgt,
        ite_eq_right_iff.mpr fun h ↦ absurd h heq]
      exact cor_non_Hilbert_otherwise F (hbdd hotherwise) n

end CorNonHilbert

/-! ### 2. Sharpness in All Three Regimes and `otherwise` Unbounded Counterexample -/

section SharpnessAndCounterexample

private noncomputable def logLogCoeffWeight (ℓ : ℕ) : ℝ :=
  ((ℓ : ℝ) + 1) ^ (-1 : ℝ) * (Real.log ((ℓ : ℝ) + Real.exp 1)) ^ (-1 : ℝ)

private lemma log_add_exp_ge_one' (ℓ : ℕ) : 1 ≤ Real.log ((ℓ : ℝ) + Real.exp 1) := by
  simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1)
    (le_add_of_nonneg_left (Nat.cast_nonneg ℓ))

private lemma logLogCoeffWeight_pos (ℓ : ℕ) : 0 < logLogCoeffWeight ℓ := by
  have hlog := log_add_exp_ge_one' ℓ
  dsimp [logLogCoeffWeight]; positivity

private lemma logLogCoeffWeight_le_one (ℓ : ℕ) : logLogCoeffWeight ℓ ≤ 1 := by
  have hlog := log_add_exp_ge_one' ℓ
  dsimp [logLogCoeffWeight]
  rw [Real.rpow_neg_one, Real.rpow_neg_one]
  exact (mul_le_mul (inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) ℓ]))
    (inv_le_one_of_one_le₀ hlog) (inv_nonneg.mpr (by linarith)) zero_le_one).trans_eq (one_mul 1)

private lemma logLogCoeffWeight_sq (ℓ : ℕ) :
    logLogCoeffWeight ℓ ^ 2 =
      ((ℓ : ℝ) + 1) ^ (-2 : ℝ) * (Real.log ((ℓ : ℝ) + Real.exp 1)) ^ (-2 : ℝ) := by
  have hlog := log_add_exp_ge_one' ℓ
  dsimp [logLogCoeffWeight]
  rw [mul_pow, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity),
    ← Real.rpow_natCast (Real.log _ ^ (-1 : ℝ)) 2, ← Real.rpow_mul (by linarith)]
  norm_num

private lemma logLogCoeffWeight_antitone : Antitone logLogCoeffWeight := by
  intro ℓ₁ ℓ₂ hℓ
  have hlog1 : 0 < Real.log ((ℓ₁ : ℝ) + Real.exp 1) := by linarith [log_add_exp_ge_one' ℓ₁]
  have harg1 : (0 : ℝ) < (ℓ₁ : ℝ) + Real.exp 1 := by
    linarith [Real.exp_pos 1, Nat.cast_nonneg (α := ℝ) ℓ₁]
  dsimp [logLogCoeffWeight]
  rw [Real.rpow_neg_one, Real.rpow_neg_one, Real.rpow_neg_one, Real.rpow_neg_one]
  exact mul_le_mul (inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hℓ 1))
    (inv_anti₀ hlog1 (Real.log_le_log harg1 (by gcongr)))
    (inv_nonneg.mpr (by linarith [log_add_exp_ge_one' ℓ₂])) (by positivity)

private lemma not_summable_logLogCoeffWeight : ¬ Summable logLogCoeffWeight := by
  rw [← summable_condensed_iff_of_nonneg (fun ℓ ↦ (logLogCoeffWeight_pos ℓ).le)
    (fun m n _ h ↦ logLogCoeffWeight_antitone h)]
  intro hsum
  have hle : ∀ k : ℕ, (6 : ℝ)⁻¹ * (k : ℝ)⁻¹ ≤ (2 : ℝ) ^ k * logLogCoeffWeight (2 ^ k) := by
    intro k; rcases k with _ | k
    · simp only [Nat.cast_zero, inv_zero, mul_zero, pow_zero, one_mul]
      exact (logLogCoeffWeight_pos 1).le
    · have hk_pos : (0 : ℝ) < (k + 1 : ℕ) := by positivity
      have h2k_ge : (1 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := one_le_pow₀ one_le_two
      have h1 : ((2 ^ (k + 1) : ℕ) : ℝ) + 1 ≤ 2 * (2 : ℝ) ^ (k + 1) := by push_cast; linarith
      have h2 : Real.log (((2 ^ (k + 1) : ℕ) : ℝ) + Real.exp 1) ≤ 3 * ((k + 1 : ℕ) : ℝ) := by
        have hexp : ((2 ^ (k + 1) : ℕ) : ℝ) + Real.exp 1 ≤ (2 : ℝ) ^ (k + 3) := by
          have he3 : Real.exp 1 ≤ 3 := Real.exp_one_lt_three.le
          have hpow3 : (2 : ℝ) ^ (k + 3) = 4 * (2 : ℝ) ^ (k + 1) := by
            rw [show k + 3 = (k + 1) + 2 by ring, pow_add]; ring
          push_cast; linarith
        have hlog1 := Real.log_le_log (by positivity) hexp; rw [Real.log_pow] at hlog1
        exact hlog1.trans ((mul_le_of_le_one_right (by positivity) log_two_lt_one.le).trans
          (by push_cast; linarith))
      have hlog_pos : 0 < Real.log (((2 ^ (k + 1) : ℕ) : ℝ) + Real.exp 1) := by
        linarith [log_add_exp_ge_one' (2 ^ (k + 1))]
      have hprod : (((2 ^ (k + 1) : ℕ) : ℝ) + 1) *
          Real.log (((2 ^ (k + 1) : ℕ) : ℝ) + Real.exp 1) ≤
          6 * (2 : ℝ) ^ (k + 1) * ((k + 1 : ℕ) : ℝ) :=
        (mul_le_mul h1 h2 hlog_pos.le (by positivity)).trans_eq (by ring)
      have hmul := mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity : (0 : ℝ) < _) hprod)
        (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (k + 1))
      dsimp [logLogCoeffWeight]
      rw [Real.rpow_neg_one, Real.rpow_neg_one, ← mul_inv (((2 ^ (k + 1) : ℕ) : ℝ) + 1)]
      refine le_trans ?_ hmul
      have h2ne : (2 : ℝ) ^ (k + 1) ≠ 0 := by positivity
      field_simp; exact le_rfl
  exact Real.not_summable_natCast_inv (by
    simpa using (Summable.of_nonneg_of_le (fun _ ↦ by positivity) hle hsum).mul_left (6 : ℝ))

private lemma logLog_rpow_le_of_otherwise {α β : ℝ}
    (hcase : (0 < α ∧ α < 1 / 2) ∨ (α = 1 / 2 ∧ β ≤ 1)) :
    ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ n ≥ N₀,
      (n : ℝ) ^ (-(1 / 2 : ℝ)) * (Real.log n) ^ (-1 : ℝ) *
          (Real.log (Real.log n)) ^ (-1 : ℝ) ≤
        (n : ℝ) ^ (-α) * (Real.log n) ^ (-β) := by
  have hlog27 : (1 : ℝ) < Real.log (Real.log (27 : ℝ)) := by
    have hexp3 : Real.exp (3 : ℝ) < 27 := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      exact (pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos 1).le (by norm_num)).trans
        (by norm_num)
    have h3 : (3 : ℝ) < Real.log (27 : ℝ) := by
      simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 3) hexp3
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) (Real.exp_one_lt_three.trans h3)
  have hloglog_ge1 (n : ℕ) (hn : 27 ≤ n) : 1 ≤ Real.log (Real.log (n : ℝ)) := by
    have h1 : Real.log (27 : ℝ) ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hn)
    have hlog27_pos : 0 < Real.log (27 : ℝ) := by
      simpa using Real.log_pos (by norm_num : (1 : ℝ) < 27)
    exact hlog27.le.trans (Real.log_le_log hlog27_pos h1)
  have hloglog_le1 (n : ℕ) (hn : 27 ≤ n) : (Real.log (Real.log (n : ℝ))) ^ (-1 : ℝ) ≤ 1 := by
    rw [Real.rpow_neg_one]
    exact inv_le_one_of_one_le₀ (hloglog_ge1 n hn)
  rcases hcase with ⟨_, hα_lt⟩ | ⟨rfl, hβ_le⟩
  · let δ : ℝ := 1 / 2 - α
    have hδ : 0 < δ := sub_pos.mpr hα_lt
    let k : ℕ := Nat.ceil (max (β - 1) 0) + 1
    have hk_pos : 0 < k := by positivity
    have hk_ge : β - 1 ≤ (k : ℝ) :=
      (le_max_left (β - 1) 0).trans ((Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _))
    let M : ℝ := 2 * (k : ℝ) / δ
    let A : ℝ := M ^ k
    have hA_pos : 0 < A := by positivity
    let N₀ : ℕ := max 27 (Nat.ceil (A ^ (2 / δ)) + 1)
    refine ⟨N₀, le_trans (by norm_num) (le_max_left _ _), fun n hn ↦ ?_⟩
    have hn27 : 27 ≤ n := le_trans (le_max_left _ _) hn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hlog_ge1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
      have hexp : Real.exp 1 ≤ (n : ℝ) :=
        Real.exp_one_lt_three.le.trans (by exact_mod_cast by omega)
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hexp
    have hlog_le : Real.log (n : ℝ) ≤ M * (n : ℝ) ^ (δ / (2 * (k : ℝ))) := by
      have hr_pos : 0 < (n : ℝ) ^ (δ / (2 * (k : ℝ))) := Real.rpow_pos_of_pos hn_pos _
      have hmul := Real.log_le_sub_one_of_pos hr_pos
      have hlin : (n : ℝ) ^ (δ / (2 * (k : ℝ))) - 1 ≤ (n : ℝ) ^ (δ / (2 * (k : ℝ))) := by linarith
      have hscaled := mul_le_mul_of_nonneg_left (hmul.trans hlin) (by positivity : 0 ≤ M)
      have hlhs : M * Real.log ((n : ℝ) ^ (δ / (2 * (k : ℝ)))) = Real.log (n : ℝ) := by
        dsimp [M]; rw [Real.log_rpow hn_pos]
        field_simp [hδ.ne', (show (k : ℝ) ≠ 0 by positivity)]
      exact hlhs ▸ hscaled
    have hlog_pow : (Real.log (n : ℝ)) ^ k ≤ A * (n : ℝ) ^ (δ / 2) := by
      have h1 := pow_le_pow_left₀ (by linarith : 0 ≤ Real.log (n : ℝ)) hlog_le k
      rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (δ / (2 * (k : ℝ)))) k,
        ← Real.rpow_mul hn_pos.le] at h1
      have hexp : (δ / (2 * (k : ℝ))) * (k : ℝ) = δ / 2 := by
        field_simp [(show (k : ℝ) ≠ 0 by positivity)]
      simpa only [A, hexp] using h1
    have hA_le : A ≤ (n : ℝ) ^ (δ / 2) := by
      have hn_ge_A : A ^ (2 / δ) ≤ (n : ℝ) :=
        (Nat.le_ceil _).trans (by
          exact_mod_cast (Nat.le_add_right _ 1).trans ((le_max_right _ _).trans hn))
      have h1 := Real.rpow_le_rpow (by positivity) hn_ge_A (by positivity : 0 ≤ δ / 2)
      rw [← Real.rpow_mul hA_pos.le, show (2 / δ) * (δ / 2) = 1 by field_simp [hδ.ne'],
        Real.rpow_one] at h1
      exact h1
    have hlog_delta : (Real.log (n : ℝ)) ^ (β - 1) ≤ (n : ℝ) ^ δ := by
      have hk_rpow : (Real.log (n : ℝ)) ^ (β - 1) ≤ (Real.log (n : ℝ)) ^ k := by
        rw [← Real.rpow_natCast (Real.log (n : ℝ)) k]
        exact Real.rpow_le_rpow_of_exponent_le hlog_ge1 hk_ge
      have hn_delta : (n : ℝ) ^ (δ / 2) * (n : ℝ) ^ (δ / 2) = (n : ℝ) ^ δ := by
        rw [← Real.rpow_add hn_pos]; congr 1; ring
      exact hk_rpow.trans (hlog_pow.trans
        ((mul_le_mul_of_nonneg_right hA_le (by positivity)).trans_eq hn_delta))
    have hlog_n1 : (Real.log (n : ℝ)) ^ (-1 : ℝ) ≤ (n : ℝ) ^ δ * (Real.log (n : ℝ)) ^ (-β) := by
      have hsplit : (Real.log (n : ℝ)) ^ (-1 : ℝ) =
          (Real.log (n : ℝ)) ^ (β - 1) * (Real.log (n : ℝ)) ^ (-β) := by
        rw [← Real.rpow_add (by linarith : 0 < Real.log (n : ℝ))]; congr 1; ring
      rw [hsplit]; exact mul_le_mul_of_nonneg_right hlog_delta (by positivity)
    have hn_exp : (n : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ δ = (n : ℝ) ^ (-α) := by
      rw [← Real.rpow_add hn_pos]; congr 1; dsimp [δ]; ring
    calc (n : ℝ) ^ (-(1 / 2 : ℝ)) * (Real.log (n : ℝ)) ^ (-1 : ℝ) *
          (Real.log (Real.log (n : ℝ))) ^ (-1 : ℝ)
        ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) * ((n : ℝ) ^ δ * (Real.log (n : ℝ)) ^ (-β)) * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hlog_n1 (by positivity))
              (hloglog_le1 n hn27) (Real.rpow_nonneg (by linarith [hloglog_ge1 n hn27]) _)
              (by positivity)
      _ = (n : ℝ) ^ (-α) * (Real.log (n : ℝ)) ^ (-β) := by
            rw [mul_one, ← mul_assoc, hn_exp]
  · refine ⟨27, by norm_num, fun n hn ↦ ?_⟩
    have hlog_ge1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
      have hexp : Real.exp 1 ≤ (n : ℝ) :=
        Real.exp_one_lt_three.le.trans (by exact_mod_cast by omega)
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hexp
    have hlog_bd : (Real.log (n : ℝ)) ^ (-1 : ℝ) ≤ (Real.log (n : ℝ)) ^ (-β) :=
      Real.rpow_le_rpow_of_exponent_le hlog_ge1 (by linarith)
    calc (n : ℝ) ^ (-(1 / 2 : ℝ)) * (Real.log (n : ℝ)) ^ (-1 : ℝ) *
          (Real.log (Real.log (n : ℝ))) ^ (-1 : ℝ)
        ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) * (Real.log (n : ℝ)) ^ (-1 : ℝ) * 1 :=
            mul_le_mul_of_nonneg_left (hloglog_le1 n hn)
              (mul_nonneg (by positivity) (Real.rpow_nonneg (by linarith) _))
      _ ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) * (Real.log (n : ℝ)) ^ (-β) := by
            rw [mul_one]; exact mul_le_mul_of_nonneg_left hlog_bd (by positivity)

private lemma eLpNorm_dyadicSeriesFunc_le_geom {c : (ℓ : ℕ) → Fin (2 ^ ℓ) → ℂ} {a : ℕ → ℝ}
    (ha_sum : Summable a) (hba : ∀ ℓ x, ‖dyadicLevelTerm c ℓ x‖ ≤ a ℓ)
    (hc : ∀ ℓ, ∑ k : Fin (2 ^ ℓ), ‖c ℓ k‖ ^ 2 ≤ 1) :
    eLpNorm (dyadicSeriesFunc c) 2 unitHalfOpenVolume ≤
      ENNReal.ofReal ((1 - (Real.sqrt 2)⁻¹)⁻¹) := by
  let B : ℝ := (1 - (Real.sqrt 2)⁻¹)⁻¹
  have hB : 0 < B := inv_pos.mpr (sub_pos.mpr inv_sqrt_two_lt_one)
  have hf : MemLp (dyadicSeriesFunc c) 2 unitHalfOpenVolume :=
    memLp_dyadicSeriesFunc_of_bound ha_sum hba
  have hnorm_le : ‖hf.toLp (dyadicSeriesFunc c)‖ ≤ B := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp <| Metric.tendstoUniformly_iff.mp
      (tendstoUniformly_dyadicSeriesFunc_of_bound ha_sum hba) ε hε
    let s : Lp ℂ 2 unitHalfOpenVolume := ∑ ℓ ∈ Finset.range N, dyadicLevelTermL2 c ℓ
    have hs_ae : (s : unitHalfOpen → ℂ) =ᵐ[unitHalfOpenVolume]
        fun x ↦ ∑ ℓ ∈ Finset.range N, dyadicLevelTerm c ℓ x := by
      filter_upwards [Lp.coeFn_fun_finsetSum (Finset.range N) (fun ℓ ↦ dyadicLevelTermL2 c ℓ),
        ae_all_iff.mpr (dyadicLevelTermL2_coeFn_ae c)] with x hx hxℓ
      rw [hx]; exact Finset.sum_congr rfl fun ℓ _ ↦ hxℓ ℓ
    have hdiff_ae : ((hf.toLp (dyadicSeriesFunc c) - s :
        Lp ℂ 2 unitHalfOpenVolume) : unitHalfOpen → ℂ) =ᵐ[unitHalfOpenVolume]
        fun x ↦ dyadicSeriesFunc c x - ∑ ℓ ∈ Finset.range N, dyadicLevelTerm c ℓ x := by
      filter_upwards [Lp.coeFn_sub (hf.toLp (dyadicSeriesFunc c)) s, hf.coeFn_toLp, hs_ae] with
        x hsub h1 h2
      rw [hsub, Pi.sub_apply, h1, h2]
    have hdiff_mem : AEStronglyMeasurable
        (fun x ↦ dyadicSeriesFunc c x - ∑ ℓ ∈ Finset.range N, dyadicLevelTerm c ℓ x)
        unitHalfOpenVolume :=
      ((Lp.memLp (hf.toLp (dyadicSeriesFunc c) - s)).aestronglyMeasurable).congr hdiff_ae
    have hdiff_eLp : eLpNorm (hf.toLp (dyadicSeriesFunc c) - s) 2 unitHalfOpenVolume ≤
        ENNReal.ofReal ε := by
      rw [eLpNorm_congr_ae hdiff_ae]
      simpa [measure_univ] using eLpNorm_le_of_ae_bound (p := 2) hdiff_mem
        (Filter.Eventually.of_forall fun x ↦ by
          simpa [dist_eq_norm, norm_sub_rev] using (hN N le_rfl x).le)
    have hdiff_norm : ‖hf.toLp (dyadicSeriesFunc c) - s‖ ≤ ε := by
      rw [Lp.norm_def]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hdiff_eLp).trans_eq
        (ENNReal.toReal_ofReal hε.le)
    have hs_norm : ‖s‖ ≤ B := by
      have hterm_le (ℓ : ℕ) : ‖dyadicLevelTermL2 c ℓ‖ ≤ (Real.sqrt 2)⁻¹ ^ ℓ := by
        simpa using norm_dyadicLevelTermL2_le c zero_le_one (by simpa using hc ℓ)
      have hgeom : Summable fun ℓ : ℕ ↦ (Real.sqrt 2)⁻¹ ^ ℓ :=
        summable_geometric_of_lt_one (by positivity) inv_sqrt_two_lt_one
      calc ‖s‖ ≤ ∑ ℓ ∈ Finset.range N, ‖dyadicLevelTermL2 c ℓ‖ := norm_sum_le _ _
        _ ≤ ∑ ℓ ∈ Finset.range N, (Real.sqrt 2)⁻¹ ^ ℓ := Finset.sum_le_sum fun ℓ _ ↦ hterm_le ℓ
        _ ≤ ∑' ℓ : ℕ, (Real.sqrt 2)⁻¹ ^ ℓ := hgeom.sum_le_tsum _ (fun _ _ ↦ by positivity)
        _ = B := tsum_geometric_of_lt_one (by positivity) inv_sqrt_two_lt_one
    calc ‖hf.toLp (dyadicSeriesFunc c)‖
        = ‖s + (hf.toLp (dyadicSeriesFunc c) - s)‖ := by congr 1; abel
      _ ≤ ‖s‖ + ‖hf.toLp (dyadicSeriesFunc c) - s‖ := norm_add_le _ _
      _ ≤ B + ε := add_le_add hs_norm hdiff_norm
  rw [← eLpNorm_congr_ae hf.coeFn_toLp,
    ← ENNReal.ofReal_toReal ((Lp.memLp (hf.toLp (dyadicSeriesFunc c))).eLpNorm_ne_top),
    ← Lp.norm_def]
  exact ENNReal.ofReal_le_ofReal hnorm_le

/-- Sharpness of `cor_non_Hilbert` in Case 1 (`1/2 < α`): `walshRKHS α β (Or.inl hα)`. -/
theorem cor_non_Hilbert_sharp_gt (α β : ℝ) (hα : 1 / 2 < α) :
    ∃ (D : Type) (_mD : MeasurableSpace D) (μ : Measure D) (_ : Nonempty D)
      (_ : IsProbabilityMeasure μ) (F : Set (D → ℂ)) (hA : Function.IsAssumptionA μ F)
      (B : ℝ), 0 < B ∧ (∀ f ∈ F, eLpNorm f 2 μ ≤ ENNReal.ofReal B) ∧
      ∃ C₁ c₂ : ℝ, 0 < C₁ ∧ 0 < c₂ ∧ ∃ N₂ : ℕ, ∀ n ≥ N₂,
        Metric.kolmogorovWidthE ℂ
          (Set.range fun f : F ↦ (hA.memLp f.1 f.2).toLp f.1) n ≤
          ENNReal.ofReal (C₁ * (n : ℝ) ^ (-α) * (Real.log n) ^ (-β)) ∧
        ENNReal.ofReal (c₂ * (n : ℝ) ^ (-α) * (Real.log n) ^ (-β)) ≤
          MeasureTheory.samplingNumberE ℂ μ F n := by
  let H := walshRKHS α β (Or.inl hα)
  let B : ℝ := max ‖rkhsToLpCLM H walshMeasure walshRKHS_memLp‖ 1
  obtain ⟨C₁, hC₁, hbd⟩ := walshRKHS_kolmogorovWidthE_le (α := α) (β := β) (Or.inl hα)
  obtain ⟨c₂, hc₂, N₂, hge⟩ := walshRKHS_samplingNumberE_ge (α := α) (β := β) (Or.inl hα)
  refine ⟨walshDom, inferInstance, walshMeasure, nonempty_walshDom,
    instIsProbabilityMeasureWalshMeasure, rkhsUnitBall H,
    isAssumptionA_rkhsUnitBall walshMeasure walshRKHS_memLp, B, by positivity, ?_,
    C₁, c₂, hC₁, hc₂, max (max 2 (walshK0 α β)) N₂, fun n hn ↦ ?_⟩
  · intro f hf
    obtain ⟨g, hg, rfl⟩ := (mem_rkhsUnitBall_iff).mp hf
    have hnorm : ‖(walshRKHS_memLp g).toLp (g : walshDom → ℂ)‖ ≤ B :=
      (((rkhsToLpCLM H walshMeasure walshRKHS_memLp).le_opNorm g).trans
        (mul_le_of_le_one_right (norm_nonneg _) hg)).trans (le_max_left _ 1)
    rw [← ENNReal.ofReal_toReal (walshRKHS_memLp g).eLpNorm_ne_top,
      ← eLpNorm_congr_ae (walshRKHS_memLp g).coeFn_toLp, ← Lp.norm_def]
    exact ENNReal.ofReal_le_ofReal hnorm
  · refine ⟨hbd n (le_trans (le_max_left _ _) hn), ?_⟩
    have hge_n := hge n (le_trans (le_max_right _ _) hn)
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hα.ne', add_zero] at hge_n
    exact hge_n

/-- Sharpness of `cor_non_Hilbert` in Case 2 (`α = 1/2`, `1 < β`): `dyadicClass β`. -/
theorem cor_non_Hilbert_sharp_eq (β : ℝ) (hβ : 1 < β) :
    ∃ (D : Type) (_mD : MeasurableSpace D) (μ : Measure D) (_ : Nonempty D)
      (_ : IsProbabilityMeasure μ) (F : Set (D → ℂ)) (hA : Function.IsAssumptionA μ F)
      (B : ℝ), 0 < B ∧ (∀ f ∈ F, eLpNorm f 2 μ ≤ ENNReal.ofReal B) ∧
      ∃ C₁ c₂ : ℝ, 0 < C₁ ∧ 0 < c₂ ∧ ∃ N₂ : ℕ, ∀ n ≥ N₂,
        Metric.kolmogorovWidthE ℂ
          (Set.range fun f : F ↦ (hA.memLp f.1 f.2).toLp f.1) n ≤
          ENNReal.ofReal (C₁ * (n : ℝ) ^ (-(1 / 2 : ℝ)) * (Real.log n) ^ (-β)) ∧
        ENNReal.ofReal (c₂ * (n : ℝ) ^ (-(1 / 2 : ℝ)) * (Real.log n) ^ (-β + 1)) ≤
          MeasureTheory.samplingNumberE ℂ μ F n := by
  let B : ℝ := (1 - (Real.sqrt 2)⁻¹)⁻¹
  have hB : 0 < B := inv_pos.mpr (sub_pos.mpr inv_sqrt_two_lt_one)
  let a : ℕ → ℝ := fun ℓ ↦ ((ℓ : ℝ) + 1) ^ (-β)
  have ha_sum : Summable a := by
    refine ((Real.summable_one_div_nat_add_rpow 1 β).mpr hβ).congr fun ℓ ↦ ?_
    dsimp [a]; rw [abs_of_pos (by positivity : (0 : ℝ) < (ℓ : ℝ) + 1), one_div,
      ← Real.rpow_neg (by positivity)]
  obtain ⟨C₁, hC₁, N₀, hbd⟩ := kolmogorovWidthE_dyadicClass_le hβ
  obtain ⟨c₂, hc₂, N₁, hge⟩ := le_samplingNumberE_dyadicClass hβ
  refine ⟨unitHalfOpen, inferInstance, unitHalfOpenVolume, nonempty_unitHalfOpen,
    instIsProbabilityMeasureUnitHalfOpenVolume, dyadicClass β,
    isAssumptionA_dyadicClass hβ, B, hB, ?_, C₁, c₂, hC₁, hc₂, max N₀ N₁, fun n hn ↦
      ⟨hbd n (le_trans (le_max_left _ _) hn), hge n (le_trans (le_max_right _ _) hn)⟩⟩
  rintro _ ⟨⟨c, hc⟩, rfl⟩
  refine eLpNorm_dyadicSeriesFunc_le_geom ha_sum (fun ℓ x ↦
    norm_dyadicLevelTerm_le_of_sum_sq_le (by positivity) (by
      simpa [show a ℓ ^ 2 = ((ℓ : ℝ) + 1) ^ (-2 * β) by
        dsimp [a]; rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]; congr 1; push_cast
        ring] using hc ℓ) x) fun ℓ ↦ ?_
  refine (hc ℓ).trans ?_
  exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Nat.cast_nonneg (α := ℝ) ℓ])
    (by linarith)

/-- Sharpness of `cor_non_Hilbert` in Case 3 (`otherwise`): `logLogDyadicClass`. -/
theorem cor_non_Hilbert_sharp_otherwise {α β : ℝ}
    (hcase : (0 < α ∧ α < 1 / 2) ∨ (α = 1 / 2 ∧ β ≤ 1)) :
    ∃ (D : Type) (_mD : MeasurableSpace D) (μ : Measure D) (_ : Nonempty D)
      (_ : IsProbabilityMeasure μ) (F : Set (D → ℂ)) (hA : Function.IsAssumptionA μ F)
      (B : ℝ), 0 < B ∧ (∀ f ∈ F, eLpNorm f 2 μ ≤ ENNReal.ofReal B) ∧
      ∃ C₁ c₂ : ℝ, 0 < C₁ ∧ 0 < c₂ ∧ ∃ N₂ : ℕ, ∀ n ≥ N₂,
        Metric.kolmogorovWidthE ℂ
          (Set.range fun f : F ↦ (hA.memLp f.1 f.2).toLp f.1) n ≤
          ENNReal.ofReal (C₁ * (n : ℝ) ^ (-α) * (Real.log n) ^ (-β)) ∧
        ENNReal.ofReal (c₂ * 1) ≤ MeasureTheory.samplingNumberE ℂ μ F n := by
  let B : ℝ := (1 - (Real.sqrt 2)⁻¹)⁻¹
  have hB : 0 < B := inv_pos.mpr (sub_pos.mpr inv_sqrt_two_lt_one)
  obtain ⟨C₁, hC₁, N₀, hbd⟩ := kolmogorovWidthE_logLogDyadicClass_le
  obtain ⟨N₂, _, hN₂⟩ := logLog_rpow_le_of_otherwise hcase
  refine ⟨unitHalfOpen, inferInstance, unitHalfOpenVolume, nonempty_unitHalfOpen,
    instIsProbabilityMeasureUnitHalfOpenVolume, logLogDyadicClass,
    isAssumptionA_logLogDyadicClass, B, hB, ?_, C₁, 1, hC₁, zero_lt_one, max N₀ N₂,
    fun n hn ↦ ⟨?_, ?_⟩⟩
  · rintro _ ⟨⟨c, ⟨M, hM⟩, hc⟩, rfl⟩
    let a : ℕ → ℝ := fun ℓ ↦ if ℓ < M then logLogCoeffWeight ℓ else 0
    have ha_sum : Summable a := summable_of_ne_finset_zero (s := Finset.range M) fun ℓ hℓ ↦ by
      simp [a, show ¬ ℓ < M by simpa [Finset.mem_range] using hℓ]
    have hba (ℓ : ℕ) (x : unitHalfOpen) : ‖dyadicLevelTerm c ℓ x‖ ≤ a ℓ := by
      dsimp only [a]; split_ifs with hℓ
      · exact norm_dyadicLevelTerm_le_of_sum_sq_le (logLogCoeffWeight_pos ℓ).le
          (by simpa [logLogCoeffWeight_sq] using hc ℓ) x
      · simp [dyadicLevelTerm_apply, hM ℓ (Nat.le_of_not_lt hℓ)]
    have hc1 (ℓ : ℕ) : ∑ k : Fin (2 ^ ℓ), ‖c ℓ k‖ ^ 2 ≤ 1 := by
      refine (hc ℓ).trans ?_
      rw [← logLogCoeffWeight_sq]
      exact pow_le_one₀ (n := 2) (logLogCoeffWeight_pos ℓ).le (logLogCoeffWeight_le_one ℓ)
    exact eLpNorm_dyadicSeriesFunc_le_geom ha_sum hba hc1
  · refine (hbd n (le_trans (le_max_left _ _) hn)).trans (ENNReal.ofReal_le_ofReal ?_)
    have hle := mul_le_mul_of_nonneg_left (hN₂ n (le_trans (le_max_right _ _) hn)) hC₁.le
    calc C₁ * (n : ℝ) ^ (-(1 / 2 : ℝ)) * (Real.log n) ^ (-1 : ℝ) *
          (Real.log (Real.log n)) ^ (-1 : ℝ)
        = C₁ * ((n : ℝ) ^ (-(1 / 2 : ℝ)) * (Real.log n) ^ (-1 : ℝ) *
            (Real.log (Real.log n)) ^ (-1 : ℝ)) := by ring
      _ ≤ C₁ * ((n : ℝ) ^ (-α) * (Real.log n) ^ (-β)) := hle
      _ = C₁ * (n : ℝ) ^ (-α) * (Real.log n) ^ (-β) := by ring
  · simpa using one_le_samplingNumberE_logLogDyadicClass n

/-- Combined sharpness statement for Corollary `\ref{cor:non-Hilbert}` (`main.tex` L423). -/
theorem cor_non_Hilbert_sharp (α β : ℝ) (hα : 0 < α) :
    ∃ (D : Type) (_mD : MeasurableSpace D) (μ : Measure D) (_ : Nonempty D)
      (_ : IsProbabilityMeasure μ) (F : Set (D → ℂ)) (hA : Function.IsAssumptionA μ F)
      (B : ℝ), 0 < B ∧ (∀ f ∈ F, eLpNorm f 2 μ ≤ ENNReal.ofReal B) ∧
      ∃ C₁ c₂ : ℝ, 0 < C₁ ∧ 0 < c₂ ∧ ∃ N₂ : ℕ, ∀ n ≥ N₂,
        Metric.kolmogorovWidthE ℂ
          (Set.range fun f : F ↦ (hA.memLp f.1 f.2).toLp f.1) n ≤
          ENNReal.ofReal (C₁ * (n : ℝ) ^ (-α) * (Real.log n) ^ (-β)) ∧
        ENNReal.ofReal (if 1 / 2 < α then
            c₂ * (n : ℝ) ^ (-α) * (Real.log n) ^ (-β)
          else if α = 1 / 2 ∧ 1 < β then
            c₂ * (n : ℝ) ^ (-α) * (Real.log n) ^ (-β + 1)
          else c₂ * 1) ≤
          MeasureTheory.samplingNumberE ℂ μ F n := by
  by_cases hgt : 1 / 2 < α
  · obtain ⟨D, mD, μ, hD, hμ, F, hA, B, hB, hBdd, C₁, c₂, hC₁, hc₂, N₂, hN₂⟩ :=
      cor_non_Hilbert_sharp_gt α β hgt
    exact ⟨D, mD, μ, hD, hμ, F, hA, B, hB, hBdd, C₁, c₂, hC₁, hc₂, N₂, fun n hn ↦ by
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hgt h]; exact hN₂ n hn⟩
  · by_cases heq : α = 1 / 2 ∧ 1 < β
    · rcases heq with ⟨rfl, hβ⟩
      obtain ⟨D, mD, μ, hD, hμ, F, hA, B, hB, hBdd, C₁, c₂, hC₁, hc₂, N₂, hN₂⟩ :=
        cor_non_Hilbert_sharp_eq β hβ
      exact ⟨D, mD, μ, hD, hμ, F, hA, B, hB, hBdd, C₁, c₂, hC₁, hc₂, N₂, fun n hn ↦ by
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hgt,
          ite_eq_left_iff.mpr fun h ↦ absurd ⟨rfl, hβ⟩ h]
        exact hN₂ n hn⟩
    · have hotherwise : (0 < α ∧ α < 1 / 2) ∨ (α = 1 / 2 ∧ β ≤ 1) := by
        rcases lt_or_eq_of_le (not_lt.mp hgt) with hlt | rfl
        · exact Or.inl ⟨hα, hlt⟩
        · exact Or.inr ⟨rfl, not_lt.mp fun h ↦ heq ⟨rfl, h⟩⟩
      obtain ⟨D, mD, μ, hD, hμ, F, hA, B, hB, hBdd, C₁, c₂, hC₁, hc₂, N₂, hN₂⟩ :=
        cor_non_Hilbert_sharp_otherwise hotherwise
      exact ⟨D, mD, μ, hD, hμ, F, hA, B, hB, hBdd, C₁, c₂, hC₁, hc₂, N₂, fun n hn ↦ by
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hgt,
          ite_eq_right_iff.mpr fun h ↦ absurd h heq]
        exact hN₂ n hn⟩

/-- Unbounded dyadic coefficient set (`README.md` `## Formalization Notes` Item 2): identical to
`logLogCoeffSet` at levels `ℓ ≥ 1`, while leaving the constant level `ℓ = 0` unconstrained. -/
def unboundedLogLogCoeffSet : Set ((ℓ : ℕ) → Fin (2 ^ ℓ) → ℂ) :=
  {c | (∃ M : ℕ, ∀ ℓ ≥ M, ∀ k : Fin (2 ^ ℓ), c ℓ k = 0) ∧
    ∀ ℓ : ℕ, 1 ≤ ℓ → ∑ k : Fin (2 ^ ℓ), ‖c ℓ k‖ ^ 2 ≤
      ((ℓ : ℝ) + 1) ^ (-2 : ℝ) * (Real.log ((ℓ : ℝ) + Real.exp 1)) ^ (-2 : ℝ)}

@[simp]
theorem mem_unboundedLogLogCoeffSet_iff {c : (ℓ : ℕ) → Fin (2 ^ ℓ) → ℂ} :
    c ∈ unboundedLogLogCoeffSet ↔
      (∃ M : ℕ, ∀ ℓ ≥ M, ∀ k : Fin (2 ^ ℓ), c ℓ k = 0) ∧
      ∀ ℓ : ℕ, 1 ≤ ℓ → ∑ k : Fin (2 ^ ℓ), ‖c ℓ k‖ ^ 2 ≤
        ((ℓ : ℝ) + 1) ^ (-2 : ℝ) * (Real.log ((ℓ : ℝ) + Real.exp 1)) ^ (-2 : ℝ) := Iff.rfl

/-- Unbounded variant of `Example \ref{ex2}` on `[0, 1)` violating $L^2$-boundedness while
retaining `d_n ≤ C n^{-1/2} (log n)^{-1} (log log n)^{-1}` for all `n ≥ 4`. -/
noncomputable def unboundedLogLogDyadicClass : Set (unitHalfOpen → ℂ) :=
  Set.range fun c : unboundedLogLogCoeffSet ↦ dyadicSeriesFunc c.1

@[simp]
theorem mem_unboundedLogLogDyadicClass_iff {f : unitHalfOpen → ℂ} :
    f ∈ unboundedLogLogDyadicClass ↔ ∃ c ∈ unboundedLogLogCoeffSet, dyadicSeriesFunc c = f :=
  ⟨fun ⟨c, hc⟩ ↦ ⟨c.1, c.2, hc⟩, fun ⟨c, hc, hf⟩ ↦ ⟨⟨c, hc⟩, hf⟩⟩

private noncomputable def unboundedLevelBound (c : (ℓ : ℕ) → Fin (2 ^ ℓ) → ℂ) (M ℓ : ℕ) : ℝ :=
  if ℓ = 0 then ‖c 0 ⟨0, by decide⟩‖ else if ℓ < M then logLogCoeffWeight ℓ else 0

private lemma unboundedLevelBound_nonneg (c : (ℓ : ℕ) → Fin (2 ^ ℓ) → ℂ) (M ℓ : ℕ) :
    0 ≤ unboundedLevelBound c M ℓ := by
  dsimp [unboundedLevelBound]; split_ifs
  · exact norm_nonneg _
  · exact (logLogCoeffWeight_pos ℓ).le
  · exact le_rfl

private lemma summable_unboundedLevelBound (c : (ℓ : ℕ) → Fin (2 ^ ℓ) → ℂ) (M : ℕ) :
    Summable (unboundedLevelBound c M) :=
  summable_of_ne_finset_zero (s := Finset.range (max 1 M)) fun ℓ hℓ ↦ by
    rw [Finset.mem_range, not_lt, max_le_iff] at hℓ
    simp [unboundedLevelBound, show ℓ ≠ 0 by omega, show ¬ ℓ < M by omega]

private lemma norm_dyadicLevelTerm_le_unboundedLevelBound {c : (ℓ : ℕ) → Fin (2 ^ ℓ) → ℂ}
    {M : ℕ} (hM : ∀ ℓ ≥ M, ∀ k : Fin (2 ^ ℓ), c ℓ k = 0)
    (hc : ∀ ℓ, 1 ≤ ℓ → ∑ k : Fin (2 ^ ℓ), ‖c ℓ k‖ ^ 2 ≤ logLogCoeffWeight ℓ ^ 2)
    (ℓ : ℕ) (x : unitHalfOpen) :
    ‖dyadicLevelTerm c ℓ x‖ ≤ unboundedLevelBound c M ℓ := by
  dsimp [unboundedLevelBound]; split_ifs with h0 hℓ
  · subst h0
    have hidx : dyadicIndex 0 x = ⟨0, by decide⟩ :=
      Fin.ext (by have := (dyadicIndex 0 x).isLt; omega)
    rw [dyadicLevelTerm_apply, hidx]
    exact le_rfl
  · exact norm_dyadicLevelTerm_le_of_sum_sq_le (logLogCoeffWeight_pos ℓ).le
      (hc ℓ (Nat.pos_of_ne_zero h0)) x
  · simp [dyadicLevelTerm_apply, hM ℓ (Nat.le_of_not_lt hℓ)]

private lemma sum_sq_le_unboundedLevelBound {c : (ℓ : ℕ) → Fin (2 ^ ℓ) → ℂ} {M : ℕ}
    (hM : ∀ ℓ ≥ M, ∀ k : Fin (2 ^ ℓ), c ℓ k = 0)
    (hc : ∀ ℓ, 1 ≤ ℓ → ∑ k : Fin (2 ^ ℓ), ‖c ℓ k‖ ^ 2 ≤ logLogCoeffWeight ℓ ^ 2) (ℓ : ℕ) :
    ∑ k : Fin (2 ^ ℓ), ‖c ℓ k‖ ^ 2 ≤ (unboundedLevelBound c M ℓ) ^ 2 := by
  dsimp [unboundedLevelBound]; split_ifs with h0 hℓ
  · subst h0; simp
  · exact hc ℓ (Nat.pos_of_ne_zero h0)
  · simp [hM ℓ (Nat.le_of_not_lt hℓ)]

theorem memLp_unboundedLogLogDyadicClass :
    ∀ f ∈ unboundedLogLogDyadicClass, MemLp f 2 unitHalfOpenVolume := by
  rintro _ ⟨⟨c, ⟨M, hM⟩, hc⟩, rfl⟩
  exact memLp_dyadicSeriesFunc_of_bound (summable_unboundedLevelBound c M)
    (norm_dyadicLevelTerm_le_unboundedLevelBound hM
      (fun ℓ hℓ ↦ by simpa [logLogCoeffWeight_sq] using hc ℓ hℓ))

theorem isAssumptionA_unboundedLogLogDyadicClass :
    Function.IsAssumptionA unitHalfOpenVolume unboundedLogLogDyadicClass := by
  refine Function.isAssumptionA_of_separable_supDist unitHalfOpenVolume ?_ ?_ ?_
  · rintro _ ⟨⟨c, ⟨M, hM⟩, hc⟩, rfl⟩
    exact bddAbove_dyadicSeriesFunc_of_bound (summable_unboundedLevelBound c M)
      (norm_dyadicLevelTerm_le_unboundedLevelBound hM
        (fun ℓ hℓ ↦ by simpa [logLogCoeffWeight_sq] using hc ℓ hℓ))
  · exact fun f hf ↦ (memLp_unboundedLogLogDyadicClass f hf).aestronglyMeasurable
  · let S₀ : Set (unitHalfOpen → ℂ) :=
      (Set.range fun p : FinRatCoeffs ↦ dyadicSeriesFunc (finRatCoeff p)) ∩
        unboundedLogLogDyadicClass
    refine ⟨S₀, Set.inter_subset_right, (Set.countable_range _).mono Set.inter_subset_left, ?_⟩
    rintro _ ⟨⟨c, ⟨M, hM⟩, hc⟩, rfl⟩ ε hε
    have hc' : ∀ ℓ, 1 ≤ ℓ → ∑ k : Fin (2 ^ ℓ), ‖c ℓ k‖ ^ 2 ≤ logLogCoeffWeight ℓ ^ 2 :=
      fun ℓ hℓ ↦ by simpa [logLogCoeffWeight_sq] using hc ℓ hℓ
    obtain ⟨p, hp_bd, hp_dist⟩ := exists_finRatCoeff_dist_lt
      (unboundedLevelBound_nonneg c M) (summable_unboundedLevelBound c M)
      (sum_sq_le_unboundedLevelBound hM hc') hε
    have hp_mem : finRatCoeff p ∈ unboundedLogLogCoeffSet := by
      refine ⟨⟨p.1, fun ℓ hℓ k ↦ by simp [Nat.not_lt_of_ge hℓ]⟩, fun ℓ hℓ1 ↦ ?_⟩
      have ha_le : unboundedLevelBound c M ℓ ≤ logLogCoeffWeight ℓ := by
        dsimp [unboundedLevelBound]
        rw [ite_eq_right_iff.mpr (fun h ↦ by omega)]
        split_ifs <;> [exact le_rfl; exact (logLogCoeffWeight_pos ℓ).le]
      rw [← logLogCoeffWeight_sq]
      exact (hp_bd ℓ).trans (pow_le_pow_left₀ (unboundedLevelBound_nonneg c M ℓ) ha_le 2)
    refine ⟨dyadicSeriesFunc (finRatCoeff p),
      ⟨⟨p, rfl⟩, ⟨⟨finRatCoeff p, hp_mem⟩, rfl⟩⟩, hp_dist⟩

theorem kolmogorovWidthE_unboundedLogLogDyadicClass_le :
    ∃ C > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, Metric.kolmogorovWidthE ℂ
        (Set.range fun f : unboundedLogLogDyadicClass ↦
          (memLp_unboundedLogLogDyadicClass f.1 f.2).toLp f.1) n ≤
        ENNReal.ofReal (C * (n : ℝ) ^ (-(1 / 2 : ℝ)) *
          (Real.log n) ^ (-1 : ℝ) * (Real.log (Real.log n)) ^ (-1 : ℝ)) := by
  let C : ℝ := (1 - (Real.sqrt 2)⁻¹)⁻¹
  have hC : 0 < C := inv_pos.mpr (sub_pos.mpr inv_sqrt_two_lt_one)
  refine ⟨C, hC, 4, fun n hn ↦ ?_⟩
  let L : ℕ := Nat.log 2 n
  have hrank : Module.rank ℂ (dyadicSubspace L) ≤ (n : Cardinal) := by
    rw [rank_dyadicSubspace]; exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  refine Metric.kolmogorovWidthE_le_of_forall_infEdist_le hrank ?_
  rintro _ ⟨⟨f, ⟨⟨c, ⟨M, hM⟩, hc⟩, rfl⟩⟩, rfl⟩
  let cTail : (ℓ : ℕ) → Fin (2 ^ ℓ) → ℂ := fun ℓ k ↦ if ℓ = 0 then 0 else c ℓ k
  have hcTail_M : ∀ ℓ ≥ M, ∀ k : Fin (2 ^ ℓ), cTail ℓ k = 0 := fun ℓ hℓ k ↦ by
    dsimp [cTail]; split_ifs <;> [rfl; exact hM ℓ hℓ k]
  have hcTail_bd : ∀ ℓ, ∑ k : Fin (2 ^ ℓ), ‖cTail ℓ k‖ ^ 2 ≤ logLogCoeffWeight ℓ ^ 2 := fun ℓ ↦ by
    rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
    · simp [cTail, sq_nonneg]
    · dsimp [cTail]; simp only [Nat.ne_of_gt hℓ, ↓reduceIte]
      simpa [logLogCoeffWeight_sq] using hc ℓ hℓ
  let aTail : ℕ → ℝ := fun ℓ ↦ if ℓ < M then logLogCoeffWeight ℓ else 0
  have haTail_sum : Summable aTail :=
    summable_of_ne_finset_zero (s := Finset.range M) fun ℓ hℓ ↦ by
      simp [aTail, show ¬ ℓ < M by simpa [Finset.mem_range] using hℓ]
  have hbaTail (ℓ : ℕ) (x : unitHalfOpen) : ‖dyadicLevelTerm cTail ℓ x‖ ≤ aTail ℓ := by
    dsimp [aTail]; split_ifs with hℓ
    · exact norm_dyadicLevelTerm_le_of_sum_sq_le (logLogCoeffWeight_pos ℓ).le (hcTail_bd ℓ) x
    · simp [dyadicLevelTerm_apply, hcTail_M ℓ (Nat.le_of_not_lt hℓ)]
  have hf_tail : MemLp (dyadicSeriesFunc cTail) 2 unitHalfOpenVolume :=
    memLp_dyadicSeriesFunc_of_bound haTail_sum hbaTail
  have hf_c : MemLp (dyadicSeriesFunc c) 2 unitHalfOpenVolume :=
    memLp_unboundedLogLogDyadicClass _ ⟨⟨c, ⟨M, hM⟩, hc⟩, rfl⟩
  have hadd_fun (x : unitHalfOpen) :
      dyadicSeriesFunc c x = dyadicLevelTerm c 0 x + dyadicSeriesFunc cTail x := by
    have hsum_c : Summable fun ℓ ↦ dyadicLevelTerm c ℓ x :=
      Summable.of_norm_bounded (summable_unboundedLevelBound c M)
        (norm_dyadicLevelTerm_le_unboundedLevelBound hM
          (fun ℓ hℓ ↦ by simpa [logLogCoeffWeight_sq] using hc ℓ hℓ) · x)
    rw [dyadicSeriesFunc_def, hsum_c.tsum_eq_zero_add, dyadicSeriesFunc_def,
      (Summable.of_norm_bounded haTail_sum (hbaTail · x)).tsum_eq_zero_add]
    have h0 : dyadicLevelTerm cTail 0 x = 0 := by simp [dyadicLevelTerm_apply, cTail]
    rw [h0, zero_add]
    congr 1
  have htoLp_eq : hf_c.toLp (dyadicSeriesFunc c) =
      dyadicLevelTermL2 c 0 + hf_tail.toLp (dyadicSeriesFunc cTail) := by
    refine Lp.ext ?_
    filter_upwards [hf_c.coeFn_toLp, Lp.coeFn_add (dyadicLevelTermL2 c 0)
      (hf_tail.toLp (dyadicSeriesFunc cTail)), dyadicLevelTermL2_coeFn_ae c 0,
      hf_tail.coeFn_toLp] with x hx1 hadd hx0 hxt
    rw [hx1, hadd, Pi.add_apply, hx0, hxt, hadd_fun x]
  have hinf_eq : Metric.infEDist (hf_c.toLp (dyadicSeriesFunc c))
        (dyadicSubspace L : Set (Lp ℂ 2 unitHalfOpenVolume)) ≤
      Metric.infEDist (hf_tail.toLp (dyadicSeriesFunc cTail))
        (dyadicSubspace L : Set (Lp ℂ 2 unitHalfOpenVolume)) := by
    rw [htoLp_eq]
    refine le_iInf fun v ↦ le_iInf fun hv ↦ ?_
    have hv' : dyadicLevelTermL2 c 0 + v ∈ (dyadicSubspace L : Set (Lp ℂ 2 unitHalfOpenVolume)) :=
      Submodule.add_mem _ (dyadicLevelTermL2_mem_dyadicSubspace c (Nat.zero_le L)) hv
    refine (Metric.infEDist_le_edist_of_mem hv').trans_eq ?_
    rw [eDist_eq_eNorm_sub, eDist_eq_eNorm_sub]
    congr 1; abel
  have hinf := hinf_eq.trans (infEDist_toLp_dyadicSubspace_le_of_antitone
    (fun ℓ ↦ (logLogCoeffWeight_pos ℓ).le) logLogCoeffWeight_antitone haTail_sum hbaTail
    hcTail_bd hf_tail L)
  refine hinf.trans (ENNReal.ofReal_le_ofReal ?_)
  have h1 := inv_sqrt_two_pow_le_rpow_neg_half (by omega) (Nat.lt_pow_succ_log_self one_lt_two n)
  have hlog_gt1 : 1 < Real.log (n : ℝ) := by
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1)
      (Real.exp_one_lt_three.trans (by exact_mod_cast (by omega : 3 < n)))
  have hloglog_pos : 0 < Real.log (Real.log (n : ℝ)) := Real.log_pos hlog_gt1
  have hlog_lt1 := log_lt_natLog_add_one (by omega : 2 ≤ n)
  have hinv1 : ((L : ℝ) + 2)⁻¹ ≤ (Real.log (n : ℝ)) ^ (-1 : ℝ) := by
    rw [Real.rpow_neg_one]; exact inv_anti₀ (by linarith) (by linarith)
  have hinv2 : (Real.log ((L : ℝ) + 1 + Real.exp 1))⁻¹ ≤
      (Real.log (Real.log (n : ℝ))) ^ (-1 : ℝ) := by
    rw [Real.rpow_neg_one]
    exact inv_anti₀ hloglog_pos (Real.log_le_log (by linarith) (by linarith [Real.exp_pos 1]))
  have h2 : logLogCoeffWeight (L + 1) ≤
      (Real.log (n : ℝ)) ^ (-1 : ℝ) * (Real.log (Real.log (n : ℝ))) ^ (-1 : ℝ) := by
    have hlogL1 := log_add_exp_ge_one' (L + 1)
    push_cast at hlogL1
    dsimp [logLogCoeffWeight]; push_cast; rw [Real.rpow_neg_one, Real.rpow_neg_one,
      show (L : ℝ) + 1 + 1 = (L : ℝ) + 2 by ring]
    exact mul_le_mul hinv1 hinv2 (inv_nonneg.mpr (by linarith)) (Real.rpow_nonneg (by linarith) _)
  have h12 := mul_le_mul h1 h2 (logLogCoeffWeight_pos (L + 1)).le (by positivity)
  exact ((mul_le_mul_of_nonneg_left h12 hC.le).trans_eq' (by ring)).trans_eq (by ring)

private lemma dyadicIndex_ne_of_dist_ge {x y : unitHalfOpen} {ℓ : ℕ}
    (hdist : (2⁻¹ : ℝ) ^ ℓ ≤ |(x : ℝ) - (y : ℝ)|) :
    dyadicIndex ℓ x ≠ dyadicIndex ℓ y := by
  intro heq
  have hx := mem_dyadicInterval.mp (mem_dyadicInterval_dyadicIndex ℓ x)
  have hy := mem_dyadicInterval.mp (heq ▸ mem_dyadicInterval_dyadicIndex ℓ y)
  have hdiff : |(x : ℝ) - (y : ℝ)| < (2⁻¹ : ℝ) ^ ℓ :=
    abs_sub_lt_iff.mpr ⟨by linarith [hx.2, hy.1], by linarith [hx.1, hy.2]⟩
  linarith

/-- Every sampling number of `unboundedLogLogDyadicClass` is `⊤`. -/
theorem samplingNumberE_unboundedLogLogDyadicClass_eq_top (n : ℕ) :
    MeasureTheory.samplingNumberE ℂ unitHalfOpenVolume unboundedLogLogDyadicClass n = ⊤ := by
  rw [eq_top_iff, MeasureTheory.samplingNumberE_eq_iInf_memLp]
  refine le_iInf fun x ↦ le_iInf fun ψ ↦ le_iInf fun hψ ↦ ?_
  rw [top_le_iff]
  by_contra hne_top
  let S_sup : ℝ≥0∞ := ⨆ f : unboundedLogLogDyadicClass,
    eLpNorm (fun t ↦ f.1 t - ∑ i, f.1 (x i) * ψ i t) 2 unitHalfOpenVolume
  let R : ℝ := S_sup.toReal + 1
  have hR_gt : S_sup < ENNReal.ofReal R := by
    have h1 : S_sup.toReal < (ENNReal.ofReal R).toReal := by
      rw [ENNReal.toReal_ofReal (by dsimp [R]; linarith [ENNReal.toReal_nonneg (a := S_sup)])]
      dsimp [R]; linarith
    exact (ENNReal.toReal_lt_toReal hne_top ENNReal.ofReal_ne_top).mp h1
  have herr_le (f : unboundedLogLogDyadicClass) :
      eLpNorm (fun t ↦ f.1 t - ∑ i, f.1 (x i) * ψ i t) 2 unitHalfOpenVolume <
        ENNReal.ofReal R :=
    (le_iSup (fun g : unboundedLogLogDyadicClass ↦
      eLpNorm (fun t ↦ g.1 t - ∑ i, g.1 (x i) * ψ i t) 2 unitHalfOpenVolume) f).trans_lt hR_gt
  let e₁ : Lp ℂ 2 unitHalfOpenVolume := (memLp_const (1 : ℂ)).toLp (fun _ ↦ (1 : ℂ))
  let Ψ : Fin n → Lp ℂ 2 unitHalfOpenVolume := fun i ↦ (hψ i).toLp (ψ i)
  have hnorm_eLp (f : unboundedLogLogDyadicClass) :
      eLpNorm (fun t ↦ f.1 t - ∑ i, f.1 (x i) * ψ i t) 2 unitHalfOpenVolume =
        ENNReal.ofReal ‖(memLp_unboundedLogLogDyadicClass f.1 f.2).toLp f.1 -
          ∑ i : Fin n, f.1 (x i) • Ψ i‖ := by
    have hf_m := memLp_unboundedLogLogDyadicClass f.1 f.2
    let g_L2 := hf_m.toLp f.1 - ∑ i : Fin n, f.1 (x i) • Ψ i
    have hcoord (i : Fin n) : ∀ᵐ t ∂unitHalfOpenVolume,
        ((f.1 (x i) • Ψ i : Lp ℂ 2 unitHalfOpenVolume) : unitHalfOpen → ℂ) t =
          f.1 (x i) * ψ i t := by
      filter_upwards [Lp.coeFn_smul (f.1 (x i)) (Ψ i), (hψ i).coeFn_toLp] with t h1 h2
      rw [h1, Pi.smul_apply, h2, smul_eq_mul]
    have hae : (g_L2 : unitHalfOpen → ℂ) =ᵐ[unitHalfOpenVolume]
        fun t ↦ f.1 t - ∑ i, f.1 (x i) * ψ i t := by
      filter_upwards [Lp.coeFn_sub (hf_m.toLp f.1) (∑ i : Fin n, f.1 (x i) • Ψ i),
        hf_m.coeFn_toLp, Lp.coeFn_fun_finsetSum Finset.univ (fun i ↦ f.1 (x i) • Ψ i),
        ae_all_iff.mpr hcoord] with t hsub h1 hsum h2
      rw [hsub, Pi.sub_apply, h1, hsum]; congr 1
      exact Finset.sum_congr rfl fun i _ ↦ h2 i
    rw [← eLpNorm_congr_ae hae,
      ← ENNReal.ofReal_toReal (Lp.memLp g_L2).eLpNorm_ne_top, ← Lp.norm_def]
  by_cases hsum_eq : ∑ i : Fin n, Ψ i = e₁
  · have he₁_norm : ‖e₁‖ = 1 := by
      have hsq : ‖e₁‖ ^ 2 = 1 := by
        rw [← Complex.ofReal_inj, show ((‖e₁‖ ^ 2 : ℝ) : ℂ) = ⟪e₁, e₁⟫_ℂ by
            rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]; norm_cast,
          L2.inner_def, integral_congr_ae (g := fun _ ↦ (1 : ℂ))
            (by filter_upwards [(memLp_const (1 : ℂ)).coeFn_toLp] with t ht; rw [ht]; simp),
          integral_const, measureReal_def, measure_univ, ENNReal.toReal_one]
        simp
      nlinarith [norm_nonneg e₁]
    have hsum_ne : ∑ y ∈ Finset.univ.image x,
        ∑ i ∈ Finset.univ.filter (fun i ↦ x i = y), Ψ i ≠ 0 := by
      rw [Finset.sum_fiberwise_of_maps_to
        (fun i _ ↦ Finset.mem_image_of_mem x (Finset.mem_univ i)) Ψ, hsum_eq]
      intro h0; rw [h0, norm_zero] at he₁_norm; exact zero_ne_one he₁_norm
    obtain ⟨y₀, _, hy₀_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
    let φ₀ : Lp ℂ 2 unitHalfOpenVolume := ∑ i ∈ Finset.univ.filter (fun i ↦ x i = y₀), Ψ i
    have hφ₀_pos : 0 < ‖φ₀‖ := norm_pos_iff.mpr hy₀_ne
    have hsep : ∃ L : ℕ, ∀ i : Fin n, x i ≠ y₀ → (2⁻¹ : ℝ) ^ (L + 1) ≤ |(x i : ℝ) - (y₀ : ℝ)| := by
      have hi_ex : ∀ i : Fin n, ∃ L_i : ℕ, x i ≠ y₀ →
          (2⁻¹ : ℝ) ^ (L_i + 1) ≤ |(x i : ℝ) - (y₀ : ℝ)| := fun i ↦ by
        by_cases hne : x i = y₀
        · exact ⟨0, fun h ↦ absurd hne h⟩
        · have hdiff : 0 < |(x i : ℝ) - (y₀ : ℝ)| := abs_pos.mpr (sub_ne_zero.mpr (by
            exact fun h ↦ hne (Subtype.ext h)))
          obtain ⟨L_i, hL_i⟩ := Metric.tendsto_atTop.mp
            ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
              (by norm_num : (2⁻¹ : ℝ) < 1)).comp
              (tendsto_add_atTop_nat 1)) |(x i : ℝ) - (y₀ : ℝ)| hdiff
          refine ⟨L_i, fun _ ↦ ?_⟩
          have hd := hL_i L_i le_rfl
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg (by norm_num) _)] at hd
          exact hd.le
      choose L_i hL_i using hi_ex
      refine ⟨Finset.univ.sup L_i, fun i hne ↦ ?_⟩
      exact (pow_le_pow_of_le_one (by norm_num) (by norm_num)
        (Nat.add_le_add_right (Finset.le_sup (Finset.mem_univ i)) 1)).trans (hL_i i hne)
    obtain ⟨L, hL⟩ := hsep
    let B : ℝ := (1 - (Real.sqrt 2)⁻¹)⁻¹
    have hB : 0 < B := inv_pos.mpr (sub_pos.mpr inv_sqrt_two_lt_one)
    have htend : Tendsto (fun K ↦ ∑ j ∈ Finset.range K, logLogCoeffWeight (j + (L + 1)))
        atTop atTop := by
      rw [← not_summable_iff_tendsto_nat_atTop_of_nonneg (fun j ↦ (logLogCoeffWeight_pos _).le)]
      exact fun hsum ↦ not_summable_logLogCoeffWeight ((summable_nat_add_iff (L + 1)).mp hsum)
    obtain ⟨K, hK⟩ := Filter.tendsto_atTop_atTop.mp htend ((max R 0 + B + 1) / ‖φ₀‖)
    let N : ℕ := L + 1 + K
    let c : (ℓ : ℕ) → Fin (2 ^ ℓ) → ℂ := fun ℓ k ↦
      if L + 1 ≤ ℓ ∧ ℓ < N ∧ k = dyadicIndex ℓ y₀ then (logLogCoeffWeight ℓ : ℂ) else 0
    have hc_mem : c ∈ unboundedLogLogCoeffSet := by
      refine ⟨⟨N, fun ℓ hℓ k ↦ by simp [c, show ¬ ℓ < N by omega]⟩, fun ℓ _ ↦ ?_⟩
      rw [← logLogCoeffWeight_sq]
      by_cases hcond : L + 1 ≤ ℓ ∧ ℓ < N
      · have hcongr : (fun k : Fin (2 ^ ℓ) ↦ ‖c ℓ k‖ ^ 2) =
            fun k ↦ if k = dyadicIndex ℓ y₀ then logLogCoeffWeight ℓ ^ 2 else 0 := by
          ext k; simp only [c, hcond, true_and]; split_ifs with hk
          · simp [Complex.norm_real, Real.norm_of_nonneg (logLogCoeffWeight_pos ℓ).le]
          · simp
        simp [hcongr]
      · have h0 : ∀ k, c ℓ k = 0 := fun k ↦ by
          simp only [c]; rw [ite_eq_right_iff.mpr fun h ↦ absurd ⟨h.1, h.2.1⟩ hcond]
        simp [h0, sq_nonneg]
    have ha_sum : Summable (fun ℓ ↦ if ℓ < N then logLogCoeffWeight ℓ else 0) :=
      summable_of_ne_finset_zero (s := Finset.range N) fun ℓ hℓ ↦ by
        simp [show ¬ ℓ < N by simpa [Finset.mem_range] using hℓ]
    have hba (ℓ : ℕ) (t : unitHalfOpen) :
        ‖dyadicLevelTerm c ℓ t‖ ≤ if ℓ < N then logLogCoeffWeight ℓ else 0 := by
      split_ifs with hℓN
      · rw [dyadicLevelTerm_apply]
        dsimp [c]; split_ifs
        · simp [Complex.norm_real, Real.norm_of_nonneg (logLogCoeffWeight_pos ℓ).le]
        · simp [(logLogCoeffWeight_pos ℓ).le]
      · simp [dyadicLevelTerm_apply, c, hℓN]
    have hbound_norm :
        ‖(memLp_unboundedLogLogDyadicClass _ ⟨⟨c, hc_mem⟩, rfl⟩).toLp
          (dyadicSeriesFunc c)‖ ≤ B := by
      have heLp := eLpNorm_dyadicSeriesFunc_le_geom ha_sum hba (fun ℓ ↦ by
        by_cases hcond : L + 1 ≤ ℓ ∧ ℓ < N
        · have hcongr : (fun k : Fin (2 ^ ℓ) ↦ ‖c ℓ k‖ ^ 2) =
              fun k ↦ if k = dyadicIndex ℓ y₀ then logLogCoeffWeight ℓ ^ 2 else 0 := by
            ext k; simp only [c, hcond, true_and]; split_ifs with hk
            · simp [Complex.norm_real, Real.norm_of_nonneg (logLogCoeffWeight_pos ℓ).le]
            · simp
          simpa [hcongr] using pow_le_one₀ (n := 2) (logLogCoeffWeight_pos ℓ).le
            (logLogCoeffWeight_le_one ℓ)
        · have h0 : ∀ k, c ℓ k = 0 := fun k ↦ by
            simp only [c]; rw [ite_eq_right_iff.mpr fun h ↦ absurd ⟨h.1, h.2.1⟩ hcond]
          simp [h0])
      rw [Lp.norm_def, eLpNorm_congr_ae
        (memLp_unboundedLogLogDyadicClass _ ⟨⟨c, hc_mem⟩, rfl⟩).coeFn_toLp]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top heLp).trans_eq (ENNReal.toReal_ofReal hB.le)
    let S : ℝ := ∑ j ∈ Finset.range K, logLogCoeffWeight (j + (L + 1))
    have hS_ge : (max R 0 + B + 1) / ‖φ₀‖ ≤ S := hK K le_rfl
    have heval (i : Fin n) :
        dyadicSeriesFunc c (x i) = if x i = y₀ then (S : ℂ) else 0 := by
      rw [dyadicSeriesFunc_def, tsum_eq_sum (s := Finset.Ico (L + 1) N) fun ℓ hℓ ↦ by
        rw [Finset.mem_Ico] at hℓ; simp only [dyadicLevelTerm_apply, c]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd ⟨h.1, h.2.1⟩ hℓ]]
      split_ifs with hxy
      · rw [Finset.sum_Ico_eq_sum_range, show N - (L + 1) = K by dsimp [N]; omega]
        simp only [S, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjK : j < K := Finset.mem_range.mp hj
        rw [dyadicLevelTerm_apply, add_comm (L + 1) j]
        have hcond : L + 1 ≤ j + (L + 1) ∧ j + (L + 1) < N ∧
            dyadicIndex (j + (L + 1)) (x i) = dyadicIndex (j + (L + 1)) y₀ :=
          ⟨Nat.le_add_left _ _, by dsimp [N]; omega, by rw [hxy]⟩
        dsimp only [c]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond h]
      · refine Finset.sum_eq_zero fun ℓ hℓ ↦ ?_
        have hℓ_ge : L + 1 ≤ ℓ := (Finset.mem_Ico.mp hℓ).1
        have hne_idx : dyadicIndex ℓ (x i) ≠ dyadicIndex ℓ y₀ := dyadicIndex_ne_of_dist_ge
          ((pow_le_pow_of_le_one (by norm_num) (by norm_num) hℓ_ge).trans (hL i hxy))
        simp [dyadicLevelTerm_apply, c, hne_idx]
    have hsum_val : ∑ i : Fin n, dyadicSeriesFunc c (x i) • Ψ i = (S : ℂ) • φ₀ := by
      have hcongr (i : Fin n) :
          dyadicSeriesFunc c (x i) • Ψ i = if x i = y₀ then (S : ℂ) • Ψ i else 0 := by
        rw [heval i]; split_ifs <;> simp
      simp_rw [hcongr, ← Finset.sum_filter, φ₀, Finset.smul_sum]
    have hlt := herr_le ⟨dyadicSeriesFunc c, ⟨⟨c, hc_mem⟩, rfl⟩⟩
    have hR_pos : 0 < R := by
      calc 0 < ENNReal.toReal S_sup + 1 := by linarith [ENNReal.toReal_nonneg (a := S_sup)]
        _ = R := rfl
    have hnorm_lt : ‖(memLp_unboundedLogLogDyadicClass _ ⟨⟨c, hc_mem⟩, rfl⟩).toLp
        (dyadicSeriesFunc c) - ∑ i : Fin n, dyadicSeriesFunc c (x i) • Ψ i‖ < R := by
      rw [hnorm_eLp] at hlt
      exact (ENNReal.ofReal_lt_ofReal_iff hR_pos).mp hlt
    have hS_nn : 0 ≤ S := Finset.sum_nonneg fun j _ ↦ (logLogCoeffWeight_pos _).le
    have hrev : S * ‖φ₀‖ - B ≤
        ‖(memLp_unboundedLogLogDyadicClass _ ⟨⟨c, hc_mem⟩, rfl⟩).toLp (dyadicSeriesFunc c) -
          (S : ℂ) • φ₀‖ := by
      have htri : ‖(S : ℂ) • φ₀‖ ≤
          ‖(memLp_unboundedLogLogDyadicClass _ ⟨⟨c, hc_mem⟩, rfl⟩).toLp (dyadicSeriesFunc c) -
            (S : ℂ) • φ₀‖ +
          ‖(memLp_unboundedLogLogDyadicClass _ ⟨⟨c, hc_mem⟩, rfl⟩).toLp (dyadicSeriesFunc c)‖ := by
        calc ‖(S : ℂ) • φ₀‖
            = ‖-((memLp_unboundedLogLogDyadicClass _ ⟨⟨c, hc_mem⟩, rfl⟩).toLp
                (dyadicSeriesFunc c) - (S : ℂ) • φ₀) +
                (memLp_unboundedLogLogDyadicClass _ ⟨⟨c, hc_mem⟩, rfl⟩).toLp
                (dyadicSeriesFunc c)‖ := by congr 1; abel
          _ ≤ ‖-((memLp_unboundedLogLogDyadicClass _ ⟨⟨c, hc_mem⟩, rfl⟩).toLp
                (dyadicSeriesFunc c) - (S : ℂ) • φ₀)‖ +
              ‖(memLp_unboundedLogLogDyadicClass _ ⟨⟨c, hc_mem⟩, rfl⟩).toLp
                (dyadicSeriesFunc c)‖ := norm_add_le _ _
          _ = _ := by rw [norm_neg]
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hS_nn] at htri
      linarith
    have hS_mul : max R 0 + B + 1 ≤ S * ‖φ₀‖ := by
      have := mul_le_mul_of_nonneg_right hS_ge hφ₀_pos.le
      rwa [div_mul_cancel₀ _ hφ₀_pos.ne'] at this
    rw [hsum_val] at hnorm_lt
    linarith [le_max_left R 0]
  · have hδ_pos : 0 < ‖e₁ - ∑ i : Fin n, Ψ i‖ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hsum_eq))
    have hR_pos : 0 < R := by
      calc 0 < S_sup.toReal + 1 := by linarith [ENNReal.toReal_nonneg (a := S_sup)]
        _ = R := rfl
    let r : ℝ := (R + 1) / ‖e₁ - ∑ i : Fin n, Ψ i‖
    let c : (ℓ : ℕ) → Fin (2 ^ ℓ) → ℂ := fun ℓ _ ↦ if ℓ = 0 then (r : ℂ) else 0
    have hc_mem : c ∈ unboundedLogLogCoeffSet := ⟨⟨1, fun ℓ hℓ _ ↦ by
      simp [c, show ℓ ≠ 0 by omega]⟩, fun ℓ hℓ ↦ by
        rw [← logLogCoeffWeight_sq]
        simp [c, show ℓ ≠ 0 by omega, sq_nonneg]⟩
    have hfun : dyadicSeriesFunc c = fun _ ↦ (r : ℂ) := funext fun t ↦ by
      rw [dyadicSeriesFunc_def, tsum_eq_sum (s := Finset.range 1) fun ℓ hℓ ↦ by
        simp [dyadicLevelTerm_apply, c, show ℓ ≠ 0 by simp at hℓ; omega]]
      simp [dyadicLevelTerm_apply, c]
    have hf_toLp : (memLp_unboundedLogLogDyadicClass _ ⟨⟨c, hc_mem⟩, rfl⟩).toLp
        (dyadicSeriesFunc c) = (r : ℂ) • e₁ := by
      refine Lp.ext ?_
      filter_upwards [(memLp_unboundedLogLogDyadicClass _ ⟨⟨c, hc_mem⟩, rfl⟩).coeFn_toLp,
        Lp.coeFn_smul (r : ℂ) e₁, (memLp_const (1 : ℂ)).coeFn_toLp] with t ht hsmul h1
      rw [ht, hfun, hsmul, Pi.smul_apply, h1, smul_eq_mul, mul_one]
    have hnorm_val : ‖(memLp_unboundedLogLogDyadicClass _ ⟨⟨c, hc_mem⟩, rfl⟩).toLp
        (dyadicSeriesFunc c) - ∑ i : Fin n, dyadicSeriesFunc c (x i) • Ψ i‖ = R + 1 := by
      have hr_nn : 0 ≤ r := div_nonneg (by linarith) hδ_pos.le
      rw [hf_toLp]
      simp_rw [hfun, ← Finset.smul_sum, ← smul_sub, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg hr_nn]
      exact div_mul_cancel₀ _ hδ_pos.ne'
    have hlt := herr_le ⟨dyadicSeriesFunc c, ⟨⟨c, hc_mem⟩, rfl⟩⟩
    rw [hnorm_eLp, hnorm_val, ENNReal.ofReal_lt_ofReal_iff hR_pos] at hlt
    linarith

/-- **Counterexample to literal `cor:non-Hilbert` (`main.tex` L407--428) without $L^2$-boundedness
(`README.md` `## Formalization Notes` Item 2).** In the `otherwise` branch (`0 < α < 1/2` or
`α = 1/2, β ≤ 1`), `unboundedLogLogDyadicClass` satisfies Assumption A and
$d_n(F) \le C_0 n^{-\alpha} (\log n)^{-\beta}$ for all large $n$, yet $g_n(F) = \top$ for
every $n \in \mathbb{N}$ (so no constant bound $g_n(F) \lesssim 1$ holds). -/
theorem not_cor_non_Hilbert_without_bounded {α β : ℝ}
    (hcase : (0 < α ∧ α < 1 / 2) ∨ (α = 1 / 2 ∧ β ≤ 1)) :
    ¬ (∀ {D : Type} {_mD : MeasurableSpace D} {μ : Measure D} [Nonempty D]
        (F : Set (D → ℂ)) (hA : Function.IsAssumptionA μ F) {C₀ : ℝ}, 0 ≤ C₀ → ∀ {N₀ : ℕ},
        (∀ n ≥ N₀, Metric.kolmogorovWidthE ℂ
            (Set.range fun f : F ↦ (hA.memLp f.1 f.2).toLp f.1) n ≤
          ENNReal.ofReal (C₀ * (n : ℝ) ^ (-α) * (Real.log n) ^ (-β))) →
        ∃ C₁ : ℝ, ∃ N₁ : ℕ, ∀ n ≥ N₁,
          MeasureTheory.samplingNumberE ℂ μ F n ≤ ENNReal.ofReal C₁) := by
  intro hlit
  have : Nonempty unitHalfOpen := nonempty_unitHalfOpen
  obtain ⟨C₀, hC₀, N₀, hbd⟩ := kolmogorovWidthE_unboundedLogLogDyadicClass_le
  obtain ⟨N₂, _, hN₂⟩ := logLog_rpow_le_of_otherwise hcase
  obtain ⟨C₁, N₁, hN₁⟩ := hlit (D := unitHalfOpen) unboundedLogLogDyadicClass
    isAssumptionA_unboundedLogLogDyadicClass hC₀.le (N₀ := max N₀ N₂) fun n hn ↦ by
      refine (hbd n (le_trans (le_max_left _ _) hn)).trans (ENNReal.ofReal_le_ofReal ?_)
      have hle := mul_le_mul_of_nonneg_left (hN₂ n (le_trans (le_max_right _ _) hn)) hC₀.le
      calc C₀ * (n : ℝ) ^ (-(1 / 2 : ℝ)) * (Real.log n) ^ (-1 : ℝ) *
            (Real.log (Real.log n)) ^ (-1 : ℝ)
          = C₀ * ((n : ℝ) ^ (-(1 / 2 : ℝ)) * (Real.log n) ^ (-1 : ℝ) *
              (Real.log (Real.log n)) ^ (-1 : ℝ)) := by ring
        _ ≤ C₀ * ((n : ℝ) ^ (-α) * (Real.log n) ^ (-β)) := hle
        _ = C₀ * (n : ℝ) ^ (-α) * (Real.log n) ^ (-β) := by ring
  have htop := hN₁ N₁ le_rfl
  rw [samplingNumberE_unboundedLogLogDyadicClass_eq_top N₁, top_le_iff] at htop
  exact ENNReal.ofReal_ne_top htop

end SharpnessAndCounterexample

end Papers.arxiv_2204_12621
