module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lloyd N. Trefethen, "Spectacularly large
   expansion coefficients in M\"untz's theorem", arXiv:2208.04176 (v1),
   https://arxiv.org/abs/2208.04176. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_04176.CoefficientGrowth

/-!
# Minimal-Degree Expansions and Conjectured Sharper Bounds (`arXiv:2208.04176v1`)

This module proves existence of minimal-degree Problem E solutions and unconditional boundary and
sharpness witnesses for Trefethen's conjectured sharper asymptotic bounds (`Nboundest` and
`cboundest`, `p.tex`, lines 130–140).

## Main declarations

All declarations live in `namespace Papers.arxiv_2208_04176`:

* `exists_isMinimalEvenMuntzApprox`: every $\varepsilon > 0$ admits a minimal-degree even-power
  Müntz approximation.
* `not_trefethenSharpDegreeBoundAt_of_le_zero`, `not_trefethenSharpDegreeBoundAt_of_half_le`,
  `trefethenSharpDegreeBoundAt_of_Ioo`, `isEvenMuntzApprox_one_div_eight`,
  `not_trefethenSharpDegreeBoundAt_one_div_eight`,
  `one_hundred_twenty_five_thousand_lt_of_sharpDegreeConjecture`: domain boundary theorems and
  conditional $\varepsilon = 10^{-6}$ consequence for `TrefethenSharpDegreeConjecture`.
* `not_trefethenSharpCoeffBoundAt_of_le_zero`, `not_trefethenSharpCoeffBoundAt_of_half_le`,
  `trefethenSharpCoeffBoundAt_one_div_eight`, `not_trefethenSharpCoeffBoundAt_nine_twentieths`,
  `coeff_lower_bound_of_sharpCoeffConjecture`,
  `exists_isEvenMuntzApprox_maxAbsCoeff_lt_cboundest`: boundary, base-case, conditional
  consequence, and trailing-zero sharpness theorems for `TrefethenSharpCoeffConjecture`.
-/

public section

namespace Papers.arxiv_2208_04176

open Polynomial
open scoped Polynomial Real

/-! ### Minimal-degree expansions -/

/-- For every $\varepsilon > 0$, there exists a minimal-degree even-power Müntz approximation
satisfying `IsMinimalEvenMuntzApprox ε n c`. -/
theorem exists_isMinimalEvenMuntzApprox {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (c : Fin (n + 1) → ℝ), IsMinimalEvenMuntzApprox ε n c := by
  classical
  have hex : ∃ n : ℕ, ∃ c : Fin (n + 1) → ℝ, IsEvenMuntzApprox ε n c := exists_isEvenMuntzApprox hε
  obtain ⟨c, hc⟩ := Nat.find_spec hex
  exact ⟨Nat.find hex, c, isMinimalEvenMuntzApprox_def .. |>.mpr
    ⟨hc, fun m hm d hd ↦ Nat.find_min hex hm ⟨d, hd⟩⟩⟩

/-! ### Boundary and conditional results for `TrefethenSharpDegreeConjecture` -/

/-- `TrefethenSharpDegreeBoundAt ε` is false for every nonpositive $\varepsilon \le 0$. -/
theorem not_trefethenSharpDegreeBoundAt_of_le_zero {ε : ℝ} (hε : ε ≤ 0) :
    ¬ TrefethenSharpDegreeBoundAt ε :=
  fun h ↦ not_lt_of_ge hε ((trefethenSharpDegreeBoundAt_def ε).mp h).1

/-- `TrefethenSharpDegreeBoundAt ε` is false whenever $\frac{1}{2} \le \varepsilon$, since the
constant polynomial $\frac{1}{2}$ ($n = 0$) solves `IsEvenMuntzApprox ε 0 ![1 / 2]`. -/
theorem not_trefethenSharpDegreeBoundAt_of_half_le {ε : ℝ} (hε : 1 / 2 ≤ ε) :
    ¬ TrefethenSharpDegreeBoundAt ε := by
  intro h
  obtain ⟨hε0, hdeg⟩ := (trefethenSharpDegreeBoundAt_def ε).mp h
  have hc : IsEvenMuntzApprox ε 0 ![1 / 2] :=
    isEvenMuntzApprox_mono hε isEvenMuntzApprox_one_div_two_zero
  have hlt := hdeg ![1 / 2] hc
  have hpos : (0 : ℝ) < 1 / (8 * ε) := by positivity
  linarith

/-- On the open interval $1/8 < \varepsilon < 1/2$, `TrefethenSharpDegreeBoundAt ε` holds
unconditionally since $\frac{1}{8\varepsilon} < 1 \le n$. -/
theorem trefethenSharpDegreeBoundAt_of_Ioo {ε : ℝ} (hlo : 1 / 8 < ε) (hhi : ε < 1 / 2) :
    TrefethenSharpDegreeBoundAt ε :=
  (trefethenSharpDegreeBoundAt_def ε).mpr
    ⟨by linarith, fun n _ hc ↦
      ((div_lt_one (by linarith)).mpr (by linarith)).trans_le
        (by exact_mod_cast one_le_of_isEvenMuntzApprox_of_lt_half hhi hc)⟩

/-- At accuracy $\varepsilon = 1/8$, the quadratic polynomial $\frac{1}{8} + x^2$ ($n = 1$,
$c = (1/8, 1)$) satisfies `IsEvenMuntzApprox (1 / 8) 1 ![1 / 8, 1]`. -/
theorem isEvenMuntzApprox_one_div_eight : IsEvenMuntzApprox (1 / 8) 1 ![1 / 8, 1] := by
  rw [isEvenMuntzApprox_iff_abs_Icc]
  intro x hx
  have hle := ContinuousMap.norm_coe_le_norm (ContinuousMap.absIcc -
    (Polynomial.C (1 / 8 : ℝ) + Polynomial.X ^ 2).toContinuousMapOn (Set.Icc (-1) 1)) ⟨x, hx⟩
  rw [norm_absIcc_sub_quad] at hle
  simpa [Fin.sum_univ_two, Real.norm_eq_abs] using hle

/-- At the threshold $\varepsilon = 1/8$, strict inequality $\frac{1}{8\varepsilon} < n$ fails
because $c = (1/8, 1)$ solves `IsEvenMuntzApprox (1 / 8) 1 c` with
$n = 1 = \frac{1}{8\varepsilon}$, establishing sharpness of $\varepsilon < 1/8$ in
`TrefethenSharpDegreeConjecture`. -/
theorem not_trefethenSharpDegreeBoundAt_one_div_eight : ¬ TrefethenSharpDegreeBoundAt (1 / 8) := by
  intro h
  have hlt := ((trefethenSharpDegreeBoundAt_def (1 / 8)).mp h).2
    ![1 / 8, 1] isEvenMuntzApprox_one_div_eight
  norm_num at hlt

/-- Conditional consequence of `TrefethenSharpDegreeConjecture` at $\varepsilon = 10^{-6}$: every
even-power Müntz approximation within $10^{-6}$ satisfies $125{,}000 < n$ (degree
$2n \ge 250{,}002$). -/
theorem one_hundred_twenty_five_thousand_lt_of_sharpDegreeConjecture
    (hconj : TrefethenSharpDegreeConjecture) {n : ℕ} {c : Fin (n + 1) → ℝ}
    (hc : IsEvenMuntzApprox ((10 : ℝ) ^ (-6 : ℤ)) n c) : 125000 < n := by
  have hbound := (trefethenSharpDegreeConjecture_def.mp hconj)
    (ε := (10 : ℝ) ^ (-6 : ℤ)) (by norm_num) (by norm_num)
  have hlt := ((trefethenSharpDegreeBoundAt_def _).mp hbound).2 c hc
  rw [show 1 / (8 * (10 : ℝ) ^ (-6 : ℤ)) = (125000 : ℝ) by norm_num] at hlt
  exact_mod_cast hlt

/-! ### Boundary and sharpness results for `TrefethenSharpCoeffConjecture` -/

/-- `TrefethenSharpCoeffBoundAt ε` is false for every nonpositive $\varepsilon \le 0$. -/
theorem not_trefethenSharpCoeffBoundAt_of_le_zero {ε : ℝ} (hε : ε ≤ 0) :
    ¬ TrefethenSharpCoeffBoundAt ε :=
  fun h ↦ not_lt_of_ge hε ((trefethenSharpCoeffBoundAt_def ε).mp h).1

/-- `TrefethenSharpCoeffBoundAt ε` is false whenever $\frac{1}{2} \le \varepsilon$, since the
constant polynomial $\frac{1}{2}$ ($n = 0$) is a minimal-degree solution violating $1 \le n$. -/
theorem not_trefethenSharpCoeffBoundAt_of_half_le {ε : ℝ} (hε : 1 / 2 ≤ ε) :
    ¬ TrefethenSharpCoeffBoundAt ε := by
  intro h
  obtain ⟨_, hcoeff⟩ := (trefethenSharpCoeffBoundAt_def ε).mp h
  have hmin : IsMinimalEvenMuntzApprox ε 0 ![1 / 2] :=
    (isMinimalEvenMuntzApprox_def ε 0 ![1 / 2]).mpr
      ⟨isEvenMuntzApprox_mono hε isEvenMuntzApprox_one_div_two_zero,
        fun m hm ↦ (Nat.not_lt_zero m hm).elim⟩
  exact Nat.not_succ_le_zero 0 (hcoeff ![1 / 2] hmin).1

private lemma sqrt_two_lt_three_div_two : √2 < 3 / 2 := by
  by_contra! hle
  have hsq : (9 / 4 : ℝ) ≤ (√2) ^ 2 :=
    (by norm_num : (9 / 4 : ℝ) = (3 / 2 : ℝ) ^ 2).trans_le (pow_le_pow_left₀ (by norm_num) hle 2)
  rw [Real.sq_sqrt zero_le_two] at hsq
  norm_num at hsq

/-- Unconditional proof of `TrefethenSharpCoeffBoundAt (1 / 8)`: at $\varepsilon = 1/8$, the
minimal index is $n = 1$ and every quadratic solution satisfies
$\frac{(1 + \sqrt{2})^2}{16} < \frac{3}{4} \le \max_k |c_k|$. -/
theorem trefethenSharpCoeffBoundAt_one_div_eight : TrefethenSharpCoeffBoundAt (1 / 8) := by
  rw [trefethenSharpCoeffBoundAt_def]
  refine ⟨by norm_num, fun n c hmin ↦ ?_⟩
  obtain ⟨hmin1, hmin2⟩ := (isMinimalEvenMuntzApprox_def _ _ _).mp hmin
  have hn_ge : 1 ≤ n := one_le_of_isEvenMuntzApprox_of_lt_half (by norm_num) hmin1
  refine ⟨hn_ge, ?_⟩
  have hn_le : n ≤ 1 := by
    by_contra! hgt
    exact hmin2 hgt ![1 / 8, 1] isEvenMuntzApprox_one_div_eight
  have hn_eq : n = 1 := le_antisymm hn_le hn_ge
  subst hn_eq
  have h0 := isEvenMuntzApprox_iff.mp hmin1 0 ⟨le_rfl, zero_le_one⟩
  have h1 := isEvenMuntzApprox_iff.mp hmin1 1 ⟨zero_le_one, le_rfl⟩
  rw [Fin.sum_univ_two] at h0 h1
  simp only [Fin.isValue, Fin.val_zero, mul_zero, pow_zero, mul_one, Fin.val_one, one_pow] at h0 h1
  have hc0 : c 0 ≤ 1 / 8 := by linarith [(abs_le.mp h0).1]
  have hc01 : 7 / 8 ≤ c 0 + c 1 := by linarith [(abs_le.mp h1).2]
  have hc1 : (3 / 4 : ℝ) ≤ maxAbsCoeff c :=
    ((by linarith : (3 / 4 : ℝ) ≤ c 1).trans (le_abs_self _)).trans (abs_le_maxAbsCoeff c 1)
  have hlhs : (1 + √2) ^ (2 * 1) / (16 * ((1 : ℕ) : ℝ) ^ (3 / 2 : ℝ)) < 3 / 4 := by
    rw [Nat.cast_one, Real.one_rpow, mul_one, mul_one]
    have hsq : (1 + √2) ^ 2 < 25 / 4 :=
      (pow_lt_pow_left₀ (by linarith [sqrt_two_lt_three_div_two] : 1 + √2 < 5 / 2)
        (by positivity) (by decide : 2 ≠ 0)).trans_eq (by norm_num)
    linarith
  exact hlhs.trans_le hc1

/-- At slack accuracy $\varepsilon = 9/20 < 1/2$, $c = (11/40, 11/40)$ is a minimal-degree solution
($n = 1$) yet $\max_k |c_k| = 11/40 < \frac{(1 + \sqrt{2})^2}{16}$, demonstrating that
`TrefethenSharpCoeffBoundAt` requires the small-$\varepsilon$ regime rather than merely
$\varepsilon < 1/2$. -/
theorem not_trefethenSharpCoeffBoundAt_nine_twentieths :
    ¬ TrefethenSharpCoeffBoundAt (9 / 20) := by
  intro h
  have hmin : IsMinimalEvenMuntzApprox (9 / 20) 1 ![11 / 40, 11 / 40] :=
    (isMinimalEvenMuntzApprox_def _ _ _).mpr
      ⟨isEvenMuntzApprox_nine_twentieths, fun m hm d hd ↦
        by have := one_le_of_isEvenMuntzApprox_of_lt_half (by norm_num) hd; omega⟩
  have hlt := (((trefethenSharpCoeffBoundAt_def _).mp h).2 ![11 / 40, 11 / 40] hmin).2
  have hmax : maxAbsCoeff (![11 / 40, 11 / 40] : Fin 2 → ℝ) ≤ 11 / 40 :=
    maxAbsCoeff_le_iff.mpr fun k ↦ by fin_cases k <;> norm_num
  have hs2 : (7 / 5 : ℝ) ≤ √2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7 / 5)]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hlhs : (11 / 40 : ℝ) < (1 + √2) ^ (2 * 1) / (16 * ((1 : ℕ) : ℝ) ^ (3 / 2 : ℝ)) := by
    rw [Nat.cast_one, Real.one_rpow, mul_one, mul_one]
    linarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 + 7 / 5)
      (by linarith : (1 + 7 / 5 : ℝ) ≤ 1 + √2) 2]
  linarith

/-- Conditional consequence of `TrefethenSharpCoeffConjecture`: for any accuracy
$0 < \varepsilon \le 1/8$, every minimal-degree even-power Müntz approximation satisfies $1 \le n$
and $\frac{(1 + \sqrt{2})^{2n}}{16 n^{3/2}} < \max_k \lvert c_k\rvert$. -/
theorem coeff_lower_bound_of_sharpCoeffConjecture
    (hconj : TrefethenSharpCoeffConjecture) {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 8)
    {n : ℕ} {c : Fin (n + 1) → ℝ} (hc : IsMinimalEvenMuntzApprox ε n c) :
    1 ≤ n ∧ (1 + √2) ^ (2 * n) / (16 * (n : ℝ) ^ (3 / 2 : ℝ)) < maxAbsCoeff c :=
  ((trefethenSharpCoeffBoundAt_def ε).mp
    ((trefethenSharpCoeffConjecture_def.mp hconj) hε0 hε)).2 c hc

/-- Without the minimal-degree restriction (`IsMinimalEvenMuntzApprox`), padding any valid
expansion with trailing zeros makes $(1 + \sqrt{2})^{2n} / (16 n^{3/2})$ arbitrarily large while
leaving $\max_k |c_k|$ unchanged, refuting the unguarded form for every $\varepsilon > 0$. -/
theorem exists_isEvenMuntzApprox_maxAbsCoeff_lt_cboundest {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (c : Fin (n + 1) → ℝ),
      1 ≤ n ∧ IsEvenMuntzApprox ε n c ∧
        maxAbsCoeff c < (1 + √2) ^ (2 * n) / (16 * (n : ℝ) ^ (3 / 2 : ℝ)) := by
  obtain ⟨m, d, hd⟩ := exists_isEvenMuntzApprox hε
  obtain ⟨K, hK⟩ := exists_nat_gt (16 * (maxAbsCoeff d + 1))
  let n : ℕ := m + K + 1
  let c : Fin (n + 1) → ℝ := fun k ↦ if hkm : (k : ℕ) < m + 1 then d ⟨k, hkm⟩ else 0
  refine ⟨n, c, by omega, isEvenMuntzApprox_iff.mpr fun x hx ↦ ?_, ?_⟩
  · have hsum : (∑ k : Fin (n + 1), c k * x ^ (2 * (k : ℕ))) =
        ∑ j : Fin (m + 1), d j * x ^ (2 * (j : ℕ)) := by
      let emb : Fin (m + 1) ↪ Fin (n + 1) :=
        ⟨fun j ↦ ⟨j, by omega⟩, fun i j hij ↦ Fin.ext (Fin.mk.inj hij)⟩
      have hsup : (∑ k : Fin (n + 1), c k * x ^ (2 * (k : ℕ))) =
          ∑ k ∈ Finset.univ.map emb, c k * x ^ (2 * (k : ℕ)) := by
        refine (Finset.sum_subset (Finset.subset_univ _) fun k _ hk_not ↦ ?_).symm
        have hge : ¬ (k : ℕ) < m + 1 := fun hlt ↦
          hk_not (Finset.mem_map.mpr ⟨⟨k, hlt⟩, Finset.mem_univ _, rfl⟩)
        dsimp only [c]; split_ifs; exact zero_mul _
      rw [hsup, Finset.sum_map]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change (if hlt : (j : ℕ) < m + 1 then d ⟨j, hlt⟩ else 0) * x ^ (2 * (j : ℕ)) =
        d j * x ^ (2 * (j : ℕ))
      split_ifs with hlt
      · rfl
      · exact (hlt j.isLt).elim
    exact hsum ▸ isEvenMuntzApprox_iff.mp hd x hx
  · have hmax_le : maxAbsCoeff c ≤ maxAbsCoeff d := maxAbsCoeff_le_iff.mpr fun k ↦ by
      dsimp only [c]; split_ifs with hkm
      · exact abs_le_maxAbsCoeff d ⟨k, hkm⟩
      · rw [abs_zero]; exact maxAbsCoeff_nonneg d
    have hn_pos : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hn_gt_K : 16 * (maxAbsCoeff d + 1) < (n : ℝ) :=
      hK.trans_le (by exact_mod_cast (by omega : K ≤ n))
    have hbase : (2 : ℝ) ^ (2 * n) = (4 : ℝ) ^ n := by rw [pow_mul]; norm_num
    have hcube_le : ∀ j : ℕ, (j : ℝ) ^ 3 ≤ (4 : ℝ) ^ j := fun j ↦ by
      induction j with
      | zero => norm_num
      | succ j ih =>
        by_cases hj3 : j < 3
        · interval_cases j <;> norm_num
        · have hj_ge : (3 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (not_lt.mp hj3)
          have hstep : ((j : ℝ) + 1) ^ 3 ≤ 4 * (j : ℝ) ^ 3 := by
            have hid : 4 * (j : ℝ) ^ 3 - ((j : ℝ) + 1) ^ 3 =
                3 * ((j : ℝ) - 3) * (j : ℝ) ^ 2 + 6 * ((j : ℝ) - 3) * (j : ℝ) +
                  15 * ((j : ℝ) - 3) + 44 := by ring
            nlinarith [sq_nonneg (j : ℝ)]
          calc (((j + 1 : ℕ) : ℝ)) ^ 3 = ((j : ℝ) + 1) ^ 3 := by push_cast; rfl
            _ ≤ 4 * (j : ℝ) ^ 3 := hstep
            _ ≤ 4 * (4 : ℝ) ^ j := by linarith
            _ = (4 : ℝ) ^ (j + 1) := by rw [pow_succ, mul_comm]
    have hrpow_le : (n : ℝ) ^ (3 / 2 : ℝ) ≤ (n : ℝ) ^ 2 :=
      (Real.rpow_le_rpow_of_exponent_le hn_pos (by norm_num : (3 / 2 : ℝ) ≤ (2 : ℕ))).trans_eq
        (Real.rpow_natCast (n : ℝ) 2)
    have hpow_ge : (n : ℝ) ^ 3 ≤ (1 + √2) ^ (2 * n) := by
      have hs1 : (1 : ℝ) ≤ √2 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
      exact (hcube_le n).trans
        (hbase.symm.trans_le (pow_le_pow_left₀ zero_le_two (by linarith) (2 * n)))
    have hdiv_ge : (n : ℝ) / 16 ≤ (1 + √2) ^ (2 * n) / (16 * (n : ℝ) ^ (3 / 2 : ℝ)) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left hrpow_le (by positivity : (0 : ℝ) ≤ 16 * (n : ℝ))]
    linarith

end Papers.arxiv_2208_04176

end
