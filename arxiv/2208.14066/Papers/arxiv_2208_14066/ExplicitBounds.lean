module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Stefano Della Fiore, Marco Dalai, Ugo Vaccaro, "Achievable Rates and Algorithms for Group Testing
with Runlength Constraints", arXiv:2208.14066 (v1), https://arxiv.org/abs/2208.14066. Original
paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2208_14066.SuperimposedBounds

/-!
# Explicit Length Upper Bounds for Superimposed Codes

This module formalizes Corollary 2.9 (Equation (12)), Corollary 2.10, Equation (13), and
Theorem 2.11 from Section II of Della Fiore, Dalai, and Vaccaro, *Achievable Rates and Algorithms
for Group Testing with Runlength Constraints* (`arXiv:2208.14066v1`).

## Main declarations

- `Papers.arxiv_2208_14066.weightedSuperimposedBoundReal`,
  `Papers.arxiv_2208_14066.exists_isWeightedRunlengthSuperimposedCode_ceil_lll`,
  `Papers.arxiv_2208_14066.exists_isWeightedRunlengthSuperimposedCode_of_le_bound`,
  `Papers.arxiv_2208_14066.exists_isWeightedRunlengthSuperimposedCode_of_gt_bound`,
  `Papers.arxiv_2208_14066.exists_isWeightedRunlengthSuperimposedCode_ceil_bound`, and
  `Papers.arxiv_2208_14066.counterexample_cor_impBound_k_one`: Corollary 2.9 (Equation (12))
  and its `k = 1` boundary counterexample.
- `Papers.arxiv_2208_14066.explicitSuperimposedBound`,
  `Papers.arxiv_2208_14066.corImpBound2MainTerm`,
  `Papers.arxiv_2208_14066.olgicaThmMainTerm`,
  `Papers.arxiv_2208_14066.explicitBoundO1Const`,
  `Papers.arxiv_2208_14066.explicitSuperimposedBound_le_corImpBound2MainTerm`,
  `Papers.arxiv_2208_14066.explicitSuperimposedBound_lt_olgicaThmMainTerm`,
  `Papers.arxiv_2208_14066.IsRunlengthSuperimposedCode.mono_rows`,
  `Papers.arxiv_2208_14066.exists_isRunlengthSuperimposedCode_explicitBound`,
  `Papers.arxiv_2208_14066.exists_isRunlengthSuperimposedCode_impBound2`,
  `Papers.arxiv_2208_14066.exists_isRunlengthSuperimposedCode_olgicaThm`,
  `Papers.arxiv_2208_14066.exists_isRunlengthSuperimposedCode_olgicaThm_of_one_le`,
  `Papers.arxiv_2208_14066.exists_isRunlengthSuperimposedCode_explicitBound_O1`,
  `Papers.arxiv_2208_14066.exists_isRunlengthSuperimposedCode_impBound2_O1`,
  `Papers.arxiv_2208_14066.exists_isRunlengthSuperimposedCode_olgicaThm_O1`,
  `Papers.arxiv_2208_14066.not_corImpBound2_at_k_one`, and
  `Papers.arxiv_2208_14066.not_olgicaThm_without_exp_bound`: explicit weight specialization
  around `w ≈ k ln(n / k)` with `+ O(1)` slack (Corollary 2.10, Equation (13), and Theorem 2.11),
  `1 ≤ k` extension of Theorem 2.11, `k = 1` divergence of `corImpBound2MainTerm`, and
  necessity of `e * k ≤ n` in Theorem 2.11.

## Source correspondence

- Section II, Corollary 2.9 (`\label{cor:impBound}`, Equation (12), lines 226–234):
  `Papers.arxiv_2208_14066.weightedSuperimposedBoundReal`,
  `Papers.arxiv_2208_14066.exists_isWeightedRunlengthSuperimposedCode_ceil_lll`,
  `Papers.arxiv_2208_14066.exists_isWeightedRunlengthSuperimposedCode_of_le_bound`,
  `Papers.arxiv_2208_14066.exists_isWeightedRunlengthSuperimposedCode_of_gt_bound`,
  `Papers.arxiv_2208_14066.exists_isWeightedRunlengthSuperimposedCode_ceil_bound`,
  `Papers.arxiv_2208_14066.counterexample_cor_impBound_k_one`.
- Section II, Corollary 2.10 and Theorem 2.11 (`\label{cor:impBound2}`,
  Equation (13), lines 236–272):
  `Papers.arxiv_2208_14066.explicitSuperimposedBound`,
  `Papers.arxiv_2208_14066.corImpBound2MainTerm`,
  `Papers.arxiv_2208_14066.olgicaThmMainTerm`,
  `Papers.arxiv_2208_14066.explicitBoundO1Const`,
  `Papers.arxiv_2208_14066.explicitSuperimposedBound_le_corImpBound2MainTerm`,
  `Papers.arxiv_2208_14066.explicitSuperimposedBound_lt_olgicaThmMainTerm`,
  `Papers.arxiv_2208_14066.exists_isRunlengthSuperimposedCode_explicitBound`,
  `Papers.arxiv_2208_14066.exists_isRunlengthSuperimposedCode_impBound2`,
  `Papers.arxiv_2208_14066.exists_isRunlengthSuperimposedCode_olgicaThm`,
  `Papers.arxiv_2208_14066.exists_isRunlengthSuperimposedCode_olgicaThm_of_one_le`,
  `Papers.arxiv_2208_14066.exists_isRunlengthSuperimposedCode_explicitBound_O1`,
  `Papers.arxiv_2208_14066.exists_isRunlengthSuperimposedCode_impBound2_O1`,
  `Papers.arxiv_2208_14066.exists_isRunlengthSuperimposedCode_olgicaThm_O1`,
  `Papers.arxiv_2208_14066.not_corImpBound2_at_k_one`,
  `Papers.arxiv_2208_14066.not_olgicaThm_without_exp_bound`.
-/

@[expose] public section

namespace Papers.arxiv_2208_14066

/-! ### Corollary 2.9 (`\label{cor:impBound}`, Equation (12) `\label{eq:boundwithW}`) -/

/-- The real length expression inside the ceiling in Corollary 2.9 (Equation (12)):
`(w - 1) * d + (w - 1) / 2 + (w * (k - 1) - (w - 1) / 2) *
  (min (n * (n - 1).choose (k - 1)) (e * k * (n.choose k - (n - k).choose k))) ^ (1 / w)`. -/
noncomputable def weightedSuperimposedBoundReal (k n d w : ℕ) : ℝ :=
  ((w : ℝ) - 1) * (d : ℝ) + ((w : ℝ) - 1) / 2 +
    ((w : ℝ) * ((k : ℝ) - 1) - ((w : ℝ) - 1) / 2) *
      (min ((n : ℝ) * ((n - 1).choose (k - 1) : ℝ))
        (Real.exp 1 * (k : ℝ) * ((n.choose k : ℝ) - ((n - k).choose k : ℝ)))) ^
        (1 / (w : ℝ))

theorem weightedSuperimposedBoundReal_def (k n d w : ℕ) :
    weightedSuperimposedBoundReal k n d w =
      ((w : ℝ) - 1) * (d : ℝ) + ((w : ℝ) - 1) / 2 +
        ((w : ℝ) * ((k : ℝ) - 1) - ((w : ℝ) - 1) / 2) *
          (min ((n : ℝ) * ((n - 1).choose (k - 1) : ℝ))
            (Real.exp 1 * (k : ℝ) * ((n.choose k : ℝ) - ((n - k).choose k : ℝ)))) ^
            (1 / (w : ℝ)) :=
  rfl

/-- **Corollary 2.9 (Lovász Local Lemma branch)**: for `2 ≤ k ≤ n`, `1 ≤ d`, `1 ≤ w`, and any
integer `t` with
`((w : ℝ) - 1) * (d : ℝ) + ((w : ℝ) - 1) / 2 +
  ((w : ℝ) * ((k : ℝ) - 1) - ((w : ℝ) - 1) / 2) *
    (Real.exp 1 * (k : ℝ) * ((n.choose k : ℝ) - ((n - k).choose k : ℝ))) ^ (1 / (w : ℝ)) ≤ t`,
there exists a `(k, n, d, w)`-superimposed code of length `t`. -/
theorem exists_isWeightedRunlengthSuperimposedCode_ceil_lll {k n d w t : ℕ}
    (hk : 2 ≤ k) (hkn : k ≤ n) (hd : 1 ≤ d) (hw : 1 ≤ w)
    (ht :
      ((w : ℝ) - 1) * (d : ℝ) + ((w : ℝ) - 1) / 2 +
        ((w : ℝ) * ((k : ℝ) - 1) - ((w : ℝ) - 1) / 2) *
          (Real.exp 1 * (k : ℝ) * ((n.choose k : ℝ) - ((n - k).choose k : ℝ))) ^
            (1 / (w : ℝ)) ≤ (t : ℝ)) :
    ∃ M : Matrix (Fin t) (Fin n) Bool, IsWeightedRunlengthSuperimposedCode k d w M := by
  have hw_r : (1 : ℝ) ≤ (w : ℝ) := Nat.one_le_cast.mpr hw
  have hk_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hd_r : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
  have hnum_pos : 0 < (w : ℝ) * ((k : ℝ) - 1) - ((w : ℝ) - 1) / 2 := by nlinarith
  have hdiff_pos : 0 < (n.choose k : ℝ) - ((n - k).choose k : ℝ) :=
    sub_pos.mpr (Nat.cast_lt.mpr (choose_sub_lt_choose (by omega) hkn))
  let C : ℝ := Real.exp 1 * (k : ℝ) * ((n.choose k : ℝ) - ((n - k).choose k : ℝ))
  have hC_pos : 0 < C := by positivity
  have hCrpow_pos : 0 < C ^ (1 / (w : ℝ)) := Real.rpow_pos_of_pos hC_pos _
  have hden_ge :
      ((w : ℝ) * ((k : ℝ) - 1) - ((w : ℝ) - 1) / 2) * C ^ (1 / (w : ℝ)) ≤
        (t : ℝ) - ((w : ℝ) - 1) * (d : ℝ) - ((w : ℝ) - 1) / 2 := by nlinarith
  have hden_pos : 0 < (t : ℝ) - ((w : ℝ) - 1) * (d : ℝ) - ((w : ℝ) - 1) / 2 :=
    lt_of_lt_of_le (mul_pos hnum_pos hCrpow_pos) hden_ge
  refine exists_isWeightedRunlengthSuperimposedCode_of_lll_bound hk hkn hw (by linarith) ?_
  have hdiv_le :
      ((w : ℝ) * ((k : ℝ) - 1) - ((w : ℝ) - 1) / 2) /
        ((t : ℝ) - ((w : ℝ) - 1) * (d : ℝ) - ((w : ℝ) - 1) / 2) ≤
        1 / C ^ (1 / (w : ℝ)) := by
    rw [div_le_div_iff₀ hden_pos hCrpow_pos, one_mul]; exact hden_ge
  have hpow_le := pow_le_pow_left₀ (div_nonneg hnum_pos.le hden_pos.le) hdiv_le w
  have hCrpow_w : (C ^ (1 / (w : ℝ))) ^ w = C := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hC_pos.le,
      one_div_mul_cancel (by positivity : (w : ℝ) ≠ 0), Real.rpow_one]
  rw [one_div, inv_pow, hCrpow_w] at hpow_le
  exact (mul_le_mul_of_nonneg_left hpow_le hC_pos.le).trans_eq (mul_inv_cancel₀ hC_pos.ne')

private lemma le_weightedSuperimposedBoundReal_one {k n d : ℕ}
    (hk : 2 ≤ k) (hkn : k ≤ n) :
    (n : ℝ) ≤ weightedSuperimposedBoundReal k n d 1 := by
  have hk_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hch1 : (1 : ℝ) ≤ ((n - 1).choose (k - 1) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : k - 1 ≤ n - 1)
  have hC₁_ge : (n : ℝ) ≤ (n : ℝ) * ((n - 1).choose (k - 1) : ℝ) := by nlinarith
  have hpascal : n.choose k = (n - 1).choose (k - 1) + (n - 1).choose k := by
    conv_lhs =>
      rw [← Nat.sub_add_cancel (by omega : 1 ≤ n),
        ← Nat.sub_add_cancel (by omega : 1 ≤ k),
        Nat.choose_succ_succ', Nat.sub_add_cancel (by omega : 1 ≤ k)]
  have hle_ch : (n - k).choose k ≤ (n - 1).choose k := Nat.choose_le_choose k (by omega)
  have hdiff_nat : (n - 1).choose (k - 1) ≤ n.choose k - (n - k).choose k := by omega
  have hdiff_r :
      ((n - 1).choose (k - 1) : ℝ) ≤ (n.choose k : ℝ) - ((n - k).choose k : ℝ) := by
    have hcast :
        (((n - 1).choose (k - 1) : ℕ) : ℝ) ≤ ((n.choose k - (n - k).choose k : ℕ) : ℝ) :=
      Nat.cast_le.mpr hdiff_nat
    rwa [Nat.cast_sub (choose_sub_lt_choose (by omega) hkn).le] at hcast
  have hmul_id := mul_choose_sub_one_eq_mul_choose (n - 1) (k - 1) (by omega : 1 ≤ k - 1)
  rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one] at hmul_id
  have hch2 : (1 : ℝ) ≤ (((n - 1) - 1).choose ((k - 1) - 1) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : (k - 1) - 1 ≤ (n - 1) - 1)
  have hkn_prod : (n : ℝ) ≤ (k : ℝ) * ((n - 1).choose (k - 1) : ℝ) := by
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
    have hmul_ge := mul_le_mul_of_nonneg_left hch2 (by linarith : (0 : ℝ) ≤ (n : ℝ) - 1)
    linarith
  have hexp1 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have hmul_diff :
      (k : ℝ) * ((n - 1).choose (k - 1) : ℝ) ≤
        (k : ℝ) * ((n.choose k : ℝ) - ((n - k).choose k : ℝ)) :=
    mul_le_mul_of_nonneg_left hdiff_r hk_nonneg
  have hC₂_ge :
      (n : ℝ) ≤ Real.exp 1 * (k : ℝ) * ((n.choose k : ℝ) - ((n - k).choose k : ℝ)) := by
    nlinarith
  have hmin_ge :
      (n : ℝ) ≤ min ((n : ℝ) * ((n - 1).choose (k - 1) : ℝ))
        (Real.exp 1 * (k : ℝ) * ((n.choose k : ℝ) - ((n - k).choose k : ℝ))) :=
    le_min hC₁_ge hC₂_ge
  rw [weightedSuperimposedBoundReal_def]
  simp only [Nat.cast_one, sub_self, zero_mul, zero_div, add_zero, one_mul, sub_zero, div_one,
    Real.rpow_one]
  nlinarith

/-- **Corollary 2.9 (`\label{cor:impBound}`, Equation (12) `\label{eq:boundwithW}`, `main.tex`
lines 226–234)**: for `2 ≤ k ≤ n`, `1 ≤ d`, `1 ≤ w`, and any integer `t` with
`weightedSuperimposedBoundReal k n d w ≤ t`, there exists a `(k, n, d, w)`-superimposed code of
length `t`. -/
theorem exists_isWeightedRunlengthSuperimposedCode_of_le_bound {k n d w t : ℕ}
    (hk : 2 ≤ k) (hkn : k ≤ n) (hd : 1 ≤ d) (hw : 1 ≤ w)
    (ht : weightedSuperimposedBoundReal k n d w ≤ (t : ℝ)) :
    ∃ M : Matrix (Fin t) (Fin n) Bool, IsWeightedRunlengthSuperimposedCode k d w M := by
  rcases eq_or_lt_of_le hw with rfl | hw2
  · have hnt : n ≤ t := Nat.cast_le.mp ((le_weightedSuperimposedBoundReal_one hk hkn).trans ht)
    exact ⟨diagBoolMatrix t n, isWeightedRunlengthSuperimposedCode_diagBoolMatrix hnt⟩
  · have hw_r : (1 : ℝ) ≤ (w : ℝ) := Nat.one_le_cast.mpr hw
    have hk_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hnum_pos : 0 < (w : ℝ) * ((k : ℝ) - 1) - ((w : ℝ) - 1) / 2 := by nlinarith
    let C₁ : ℝ := (n : ℝ) * ((n - 1).choose (k - 1) : ℝ)
    let C₂ : ℝ := Real.exp 1 * (k : ℝ) * ((n.choose k : ℝ) - ((n - k).choose k : ℝ))
    rcases le_total C₂ C₁ with hle | hle
    · apply exists_isWeightedRunlengthSuperimposedCode_ceil_lll hk hkn hd hw
      have hmin : min C₁ C₂ = C₂ := min_eq_right hle
      rw [weightedSuperimposedBoundReal_def] at ht
      change ((w : ℝ) - 1) * (d : ℝ) + ((w : ℝ) - 1) / 2 +
        ((w : ℝ) * ((k : ℝ) - 1) - ((w : ℝ) - 1) / 2) *
          (min C₁ C₂) ^ (1 / (w : ℝ)) ≤ (t : ℝ) at ht
      rwa [hmin] at ht
    · have hmin : min C₁ C₂ = C₁ := min_eq_left hle
      rw [weightedSuperimposedBoundReal_def] at ht
      change ((w : ℝ) - 1) * (d : ℝ) + ((w : ℝ) - 1) / 2 +
        ((w : ℝ) * ((k : ℝ) - 1) - ((w : ℝ) - 1) / 2) *
          (min C₁ C₂) ^ (1 / (w : ℝ)) ≤ (t : ℝ) at ht
      rw [hmin] at ht
      have hC₁_pos : 0 < C₁ := by
        have hn1 : 0 < n := by omega
        have hch : 0 < (n - 1).choose (k - 1) := Nat.choose_pos (by omega)
        positivity
      have hC₁rpow_pos : 0 < C₁ ^ (1 / (w : ℝ)) := Real.rpow_pos_of_pos hC₁_pos _
      have hden_ge :
          ((w : ℝ) * ((k : ℝ) - 1) - ((w : ℝ) - 1) / 2) * C₁ ^ (1 / (w : ℝ)) ≤
            (t : ℝ) - ((w : ℝ) - 1) * (d : ℝ) - ((w : ℝ) - 1) / 2 := by linarith
      have hden_pos : 0 < (t : ℝ) - ((w : ℝ) - 1) * (d : ℝ) - ((w : ℝ) - 1) / 2 :=
        lt_of_lt_of_le (mul_pos hnum_pos hC₁rpow_pos) hden_ge
      refine exists_isWeightedRunlengthSuperimposedCode_of_union_bound_le
        hk hkn hw2 (by linarith) ?_
      have hdiv_le :
          ((w : ℝ) * ((k : ℝ) - 1) - ((w : ℝ) - 1) / 2) /
            ((t : ℝ) - ((w : ℝ) - 1) * (d : ℝ) - ((w : ℝ) - 1) / 2) ≤
            1 / C₁ ^ (1 / (w : ℝ)) := by
        rw [div_le_div_iff₀ hden_pos hC₁rpow_pos, one_mul]; exact hden_ge
      have hpow_le := pow_le_pow_left₀ (div_nonneg hnum_pos.le hden_pos.le) hdiv_le w
      have hC₁rpow_w : (C₁ ^ (1 / (w : ℝ))) ^ w = C₁ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hC₁_pos.le,
          one_div_mul_cancel (by positivity : (w : ℝ) ≠ 0), Real.rpow_one]
      rw [one_div, inv_pow, hC₁rpow_w] at hpow_le
      exact (mul_le_mul_of_nonneg_left hpow_le hC₁_pos.le).trans_eq (mul_inv_cancel₀ hC₁_pos.ne')

/-- Strict-inequality form of Corollary 2.9: for `2 ≤ k ≤ n`, `1 ≤ d`, `1 ≤ w`, and any
integer `t` with `weightedSuperimposedBoundReal k n d w < t`, there exists a
`(k, n, d, w)`-superimposed code of length `t`. -/
theorem exists_isWeightedRunlengthSuperimposedCode_of_gt_bound {k n d w t : ℕ}
    (hk : 2 ≤ k) (hkn : k ≤ n) (hd : 1 ≤ d) (hw : 1 ≤ w)
    (ht : weightedSuperimposedBoundReal k n d w < (t : ℝ)) :
    ∃ M : Matrix (Fin t) (Fin n) Bool, IsWeightedRunlengthSuperimposedCode k d w M :=
  exists_isWeightedRunlengthSuperimposedCode_of_le_bound hk hkn hd hw ht.le

/-- **Corollary 2.9 (`\label{cor:impBound}`, Equation (12) `\label{eq:boundwithW}`, `main.tex`
lines 226–234)**: for `2 ≤ k ≤ n`, `1 ≤ d`, and `1 ≤ w`, there exists a
`(k, n, d, w)`-superimposed code of length `t = Nat.ceil (weightedSuperimposedBoundReal k n d w)`.
-/
theorem exists_isWeightedRunlengthSuperimposedCode_ceil_bound {k n d w : ℕ}
    (hk : 2 ≤ k) (hkn : k ≤ n) (hd : 1 ≤ d) (hw : 1 ≤ w) :
    ∃ M : Matrix (Fin (Nat.ceil (weightedSuperimposedBoundReal k n d w))) (Fin n) Bool,
      IsWeightedRunlengthSuperimposedCode k d w M :=
  exists_isWeightedRunlengthSuperimposedCode_of_le_bound hk hkn hd hw (Nat.le_ceil _)

/-! ### Corollary 2.10, Equation (13), and Theorem 2.11 (`w = ⌈k ln(n / k)⌉`) -/

/-- The main term of Equation (13) (`\label{eq:explicitBound}`, `main.tex` line 248):
`d * (k * ln(n / k) - 1) + (k / 2) * ln(n / k) +
  e * (k * e ^ k) ^ (1 / (k * ln(n / k))) * k * (k - 3 / 2) * ln(n / k)`. -/
noncomputable def explicitSuperimposedBound (k n d : ℕ) : ℝ :=
  (d : ℝ) * ((k : ℝ) * Real.log ((n : ℝ) / (k : ℝ)) - 1) +
    ((k : ℝ) / 2) * Real.log ((n : ℝ) / (k : ℝ)) +
    Real.exp 1 * ((k : ℝ) * Real.exp (k : ℝ)) ^
      (1 / ((k : ℝ) * Real.log ((n : ℝ) / (k : ℝ)))) *
      (k : ℝ) * ((k : ℝ) - 3 / 2) * Real.log ((n : ℝ) / (k : ℝ))

theorem explicitSuperimposedBound_def (k n d : ℕ) :
    explicitSuperimposedBound k n d =
      (d : ℝ) * ((k : ℝ) * Real.log ((n : ℝ) / (k : ℝ)) - 1) +
        ((k : ℝ) / 2) * Real.log ((n : ℝ) / (k : ℝ)) +
        Real.exp 1 * ((k : ℝ) * Real.exp (k : ℝ)) ^
          (1 / ((k : ℝ) * Real.log ((n : ℝ) / (k : ℝ)))) *
          (k : ℝ) * ((k : ℝ) - 3 / 2) * Real.log ((n : ℝ) / (k : ℝ)) :=
  rfl

/-- The main term of Corollary 2.10 (`\label{cor:impBound2}`, `main.tex` line 239):
`ln 2 * d * k * log_2(n / k) + e ^ 2 * k ^ 2 * log_2(n / k) -
  ((3 * e ^ 2 - ln 2) / 2) * k * log_2(n / k) - d`. -/
noncomputable def corImpBound2MainTerm (k n d : ℕ) : ℝ :=
  Real.log 2 * (d : ℝ) * (k : ℝ) * Real.logb 2 ((n : ℝ) / (k : ℝ)) +
    Real.exp 1 ^ 2 * (k : ℝ) ^ 2 * Real.logb 2 ((n : ℝ) / (k : ℝ)) -
    ((3 * Real.exp 1 ^ 2 - Real.log 2) / 2) * (k : ℝ) * Real.logb 2 ((n : ℝ) / (k : ℝ)) -
    (d : ℝ)

theorem corImpBound2MainTerm_def (k n d : ℕ) :
    corImpBound2MainTerm k n d =
      Real.log 2 * (d : ℝ) * (k : ℝ) * Real.logb 2 ((n : ℝ) / (k : ℝ)) +
        Real.exp 1 ^ 2 * (k : ℝ) ^ 2 * Real.logb 2 ((n : ℝ) / (k : ℝ)) -
        ((3 * Real.exp 1 ^ 2 - Real.log 2) / 2) * (k : ℝ) * Real.logb 2 ((n : ℝ) / (k : ℝ)) -
        (d : ℝ) :=
  rfl

/-- The main term of Theorem 2.11 (`\label{th:OlgicaThm}`, `main.tex` line 268):
`2 * d * (k * ln(n / k) - 1) + k * ln(n / k) +
  e * (k * e ^ k) ^ (1 / (k * ln(n / k))) * k * (k - 1) * ln(n / k)`. -/
noncomputable def olgicaThmMainTerm (k n d : ℕ) : ℝ :=
  2 * (d : ℝ) * ((k : ℝ) * Real.log ((n : ℝ) / (k : ℝ)) - 1) +
    (k : ℝ) * Real.log ((n : ℝ) / (k : ℝ)) +
    Real.exp 1 * ((k : ℝ) * Real.exp (k : ℝ)) ^
      (1 / ((k : ℝ) * Real.log ((n : ℝ) / (k : ℝ)))) *
      (k : ℝ) * ((k : ℝ) - 1) * Real.log ((n : ℝ) / (k : ℝ))

theorem olgicaThmMainTerm_def (k n d : ℕ) :
    olgicaThmMainTerm k n d =
      2 * (d : ℝ) * ((k : ℝ) * Real.log ((n : ℝ) / (k : ℝ)) - 1) +
        (k : ℝ) * Real.log ((n : ℝ) / (k : ℝ)) +
        Real.exp 1 * ((k : ℝ) * Real.exp (k : ℝ)) ^
          (1 / ((k : ℝ) * Real.log ((n : ℝ) / (k : ℝ)))) *
          (k : ℝ) * ((k : ℝ) - 1) * Real.log ((n : ℝ) / (k : ℝ)) :=
  rfl

private lemma log_ge_one_and_rpow_le {k n : ℕ}
    (hk : 2 ≤ k) (hkn : Real.exp 1 * (k : ℝ) ≤ (n : ℝ)) :
    1 ≤ Real.log ((n : ℝ) / (k : ℝ)) ∧
    ((k : ℝ) * Real.exp (k : ℝ)) ^
      (1 / ((k : ℝ) * Real.log ((n : ℝ) / (k : ℝ)))) ≤ Real.exp 1 / Real.log 2 := by
  have hk_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hlog_ge_one : 1 ≤ Real.log ((n : ℝ) / (k : ℝ)) := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) ((le_div_iff₀ hk_pos).mpr hkn)
  have hke_ge_one : 1 ≤ (k : ℝ) * Real.exp (k : ℝ) :=
    one_le_mul_of_one_le_of_one_le (by linarith) (Real.one_le_exp (by positivity))
  have hrpow1 :
      ((k : ℝ) * Real.exp (k : ℝ)) ^ (1 / ((k : ℝ) * Real.log ((n : ℝ) / (k : ℝ)))) ≤
        ((k : ℝ) * Real.exp (k : ℝ)) ^ (1 / (k : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hke_ge_one (one_div_le_one_div_of_le hk_pos (by nlinarith))
  have hrpow2 :
      ((k : ℝ) * Real.exp (k : ℝ)) ^ (1 / (k : ℝ)) = (k : ℝ) ^ (1 / (k : ℝ)) * Real.exp 1 := by
    rw [Real.mul_rpow hk_pos.le (Real.exp_pos _).le, ← Real.exp_mul, mul_one_div_cancel hk_pos.ne']
  refine ⟨hlog_ge_one, (hrpow1.trans_eq hrpow2).trans ?_⟩
  simpa [div_eq_inv_mul] using
    mul_le_mul_of_nonneg_right (rpow_inv_nat_le_inv_log_two k (by omega)) (Real.exp_pos 1).le

/-- **Derivation of Corollary 2.10 from Equation (13) (`main.tex` lines 247–251)**: for `2 ≤ k`
and `e * k ≤ n`, `explicitSuperimposedBound k n d ≤ corImpBound2MainTerm k n d`. -/
theorem explicitSuperimposedBound_le_corImpBound2MainTerm {k n d : ℕ}
    (hk : 2 ≤ k) (hkn : Real.exp 1 * (k : ℝ) ≤ (n : ℝ)) :
    explicitSuperimposedBound k n d ≤ corImpBound2MainTerm k n d := by
  have hk_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨hlog_ge_one, hrpow_bound⟩ := log_ge_one_and_rpow_le hk hkn
  have hlogb : Real.log ((n : ℝ) / (k : ℝ)) = Real.log 2 * Real.logb 2 ((n : ℝ) / (k : ℝ)) := by
    rw [Real.logb, mul_div_cancel₀ _ hlog2_pos.ne']
  rw [explicitSuperimposedBound_def, corImpBound2MainTerm_def]
  have hmul :
      Real.exp 1 * ((k : ℝ) * Real.exp (k : ℝ)) ^
        (1 / ((k : ℝ) * Real.log ((n : ℝ) / (k : ℝ)))) *
        (k : ℝ) * ((k : ℝ) - 3 / 2) * Real.log ((n : ℝ) / (k : ℝ)) ≤
      Real.exp 1 * (Real.exp 1 / Real.log 2) *
        (k : ℝ) * ((k : ℝ) - 3 / 2) * Real.log ((n : ℝ) / (k : ℝ)) := by
    have hnonneg : 0 ≤ (k : ℝ) * ((k : ℝ) - 3 / 2) * Real.log ((n : ℝ) / (k : ℝ)) :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
    nlinarith [mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hrpow_bound (Real.exp_pos 1).le) hnonneg]
  have hid :
      (d : ℝ) * ((k : ℝ) * Real.log ((n : ℝ) / (k : ℝ)) - 1) +
        ((k : ℝ) / 2) * Real.log ((n : ℝ) / (k : ℝ)) +
        Real.exp 1 * (Real.exp 1 / Real.log 2) *
          (k : ℝ) * ((k : ℝ) - 3 / 2) * Real.log ((n : ℝ) / (k : ℝ)) =
      Real.log 2 * (d : ℝ) * (k : ℝ) * Real.logb 2 ((n : ℝ) / (k : ℝ)) +
        Real.exp 1 ^ 2 * (k : ℝ) ^ 2 * Real.logb 2 ((n : ℝ) / (k : ℝ)) -
        ((3 * Real.exp 1 ^ 2 - Real.log 2) / 2) * (k : ℝ) * Real.logb 2 ((n : ℝ) / (k : ℝ)) -
        (d : ℝ) := by
    rw [hlogb]; field_simp [hlog2_pos.ne']; ring
  linarith [hmul, hid]

/-- **Comparison between Equation (13) and Theorem 2.11 (`main.tex` line 272)**: for `2 ≤ k`,
`1 ≤ d`, and `e * k ≤ n`, `explicitSuperimposedBound k n d < olgicaThmMainTerm k n d`. -/
theorem explicitSuperimposedBound_lt_olgicaThmMainTerm {k n d : ℕ}
    (hk : 2 ≤ k) (hd : 1 ≤ d) (hkn : Real.exp 1 * (k : ℝ) ≤ (n : ℝ)) :
    explicitSuperimposedBound k n d < olgicaThmMainTerm k n d := by
  have hk_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hd_r : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
  have hlog_ge_one := (log_ge_one_and_rpow_le hk hkn).1
  have h1 : 0 < (d : ℝ) * ((k : ℝ) * Real.log ((n : ℝ) / (k : ℝ)) - 1) :=
    mul_pos (by linarith) (by nlinarith)
  have h2 : 0 < ((k : ℝ) / 2) * Real.log ((n : ℝ) / (k : ℝ)) := by positivity
  have h3 :
      0 < Real.exp 1 * ((k : ℝ) * Real.exp (k : ℝ)) ^
        (1 / ((k : ℝ) * Real.log ((n : ℝ) / (k : ℝ)))) *
        (k : ℝ) * Real.log ((n : ℝ) / (k : ℝ)) := by positivity
  rw [explicitSuperimposedBound_def, olgicaThmMainTerm_def]
  linarith

/-- Absolute constant `O(1)` slack (`30000`) for the continuous-to-integer weight rounding
in Equation (13), Corollary 2.10, and Theorem 2.11. -/
def explicitBoundO1Const : ℝ := 30000

theorem explicitBoundO1Const_def : explicitBoundO1Const = 30000 :=
  rfl

private lemma exp_le_one_add_sq {x : ℝ} (hx : x ≤ 1) :
    Real.exp x ≤ 1 + x + x ^ 2 := by
  rcases le_or_gt 0 x with hx0 | hx0
  · have hb := Real.exp_bound' hx0 hx (n := 2) (by decide)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
      Nat.factorial_two, Nat.cast_ofNat] at hb
    nlinarith [sq_nonneg x]
  · set y : ℝ := -x
    have hy0 : 0 ≤ y := by dsimp [y]; linarith
    have hsum := Real.sum_le_exp_of_nonneg hy0 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
      Nat.factorial_two, Nat.cast_ofNat] at hsum
    have hpoly : 1 ≤ (1 - y + y ^ 2) * (1 + y + y ^ 2 / 2) := by
      have hid : (1 - y + y ^ 2) * (1 + y + y ^ 2 / 2) - 1 =
          y ^ 2 / 2 + y ^ 3 / 2 + y ^ 4 / 2 := by ring
      have hpos : 0 ≤ y ^ 2 / 2 + y ^ 3 / 2 + y ^ 4 / 2 := by positivity
      linarith
    have hq_nonneg : 0 ≤ 1 - y + y ^ 2 := by nlinarith [sq_nonneg (y - 1 / 2)]
    have h1 : 1 ≤ (1 - y + y ^ 2) * Real.exp y :=
      hpoly.trans (mul_le_mul_of_nonneg_left hsum hq_nonneg)
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos x).le
    rw [one_mul, mul_assoc, ← Real.exp_add, show y + x = 0 by dsimp [y]; ring,
      Real.exp_zero, mul_one] at h2
    simpa [y] using h2

private lemma exp_three_lt : Real.exp (3 : ℝ) < 21 := by
  have hexp : Real.exp 1 < 272 / 100 := by
    have h := Real.exp_one_lt_d9; norm_num at h; linarith
  have hpow := pow_lt_pow_left₀ hexp (Real.exp_pos 1).le (by norm_num : 3 ≠ 0)
  rw [← Real.exp_nat_mul, mul_one] at hpow
  norm_num at hpow ⊢
  linarith

private lemma exp_fifteen_halves_lt : Real.exp (15 / 2 : ℝ) < 1810 := by
  have hexp : Real.exp 1 < 27183 / 10000 := by
    have h := Real.exp_one_lt_d9; norm_num at h; linarith
  have hpow := pow_lt_pow_left₀ hexp (Real.exp_pos 1).le (by norm_num : 15 ≠ 0)
  have hsq : Real.exp (15 / 2 : ℝ) ^ 2 = Real.exp 1 ^ 15 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; norm_num
  have hnum : (27183 / 10000 : ℝ) ^ 15 < (1810 : ℝ) ^ 2 := by norm_num
  have hlt : Real.exp (15 / 2 : ℝ) ^ 2 < (1810 : ℝ) ^ 2 := by linarith
  nlinarith [Real.exp_pos (15 / 2 : ℝ)]

private lemma explicitSuperimposedBound_nonneg {k n d : ℕ}
    (hk : 2 ≤ k) (hkn : Real.exp 1 * (k : ℝ) ≤ (n : ℝ)) :
    0 ≤ explicitSuperimposedBound k n d := by
  have hk_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hlog_ge_one := (log_ge_one_and_rpow_le hk hkn).1
  have h1 : 0 ≤ (d : ℝ) * ((k : ℝ) * Real.log ((n : ℝ) / (k : ℝ)) - 1) :=
    mul_nonneg (Nat.cast_nonneg d) (by nlinarith)
  have h2 : 0 ≤ ((k : ℝ) / 2) * Real.log ((n : ℝ) / (k : ℝ)) := by positivity
  have h3 :
      0 ≤ Real.exp 1 * ((k : ℝ) * Real.exp (k : ℝ)) ^
        (1 / ((k : ℝ) * Real.log ((n : ℝ) / (k : ℝ)))) *
        (k : ℝ) * ((k : ℝ) - 3 / 2) * Real.log ((n : ℝ) / (k : ℝ)) := by
    have : (0 : ℝ) ≤ (k : ℝ) - 3 / 2 := by linarith
    positivity
  rw [explicitSuperimposedBound_def]
  linarith

private lemma weightedSuperimposedBoundReal_large_L_term {k n d w : ℕ}
    {L C : ℝ} (hk : 2 ≤ k) (hkn_nat : k ≤ n) (hL5 : 5 ≤ L) (hkL : (k : ℝ) ≤ L)
    (hC0 : 0 ≤ C) (hCL : C ≤ 3 * L)
    (hMC :
      min ((n : ℝ) * ((n - 1).choose (k - 1) : ℝ))
        (Real.exp 1 * (k : ℝ) * ((n.choose k : ℝ) - ((n - k).choose k : ℝ))) ≤
        Real.exp C)
    (hw5 : (5 : ℝ) ≤ (w : ℝ)) (hLw : |L - (w : ℝ)| ≤ 1) :
    weightedSuperimposedBoundReal k n d w ≤
      ((w : ℝ) - 1) * (d : ℝ) + ((w : ℝ) - 1) / 2 +
        Real.exp (C / L) *
          (((w : ℝ) * ((k : ℝ) - 3 / 2) + 1 / 2) +
            ((k : ℝ) - 3 / 2) * (C * (L - (w : ℝ)) / L) + 9 / 20 + 81 / 4) := by
  let M_min := min ((n : ℝ) * ((n - 1).choose (k - 1) : ℝ))
    (Real.exp 1 * (k : ℝ) * ((n.choose k : ℝ) - ((n - k).choose k : ℝ)))
  have hM_nonneg : 0 ≤ M_min :=
    le_min (by positivity)
      (mul_nonneg (by positivity)
        (sub_nonneg.mpr (Nat.cast_le.mpr (choose_sub_lt_choose (by omega) hkn_nat).le)))
  have hwL : (2 / 3 : ℝ) * L ≤ (w : ℝ) := by
    have := (abs_le.mp hLw).2
    linarith
  let δ : ℝ := C * (L - (w : ℝ)) / ((w : ℝ) * L)
  have habs_δ : |δ| ≤ 9 / (2 * L) := by
    rw [abs_div, abs_mul, abs_of_nonneg hC0,
      abs_of_pos (mul_pos (by linarith : (0 : ℝ) < (w : ℝ)) (by linarith : (0 : ℝ) < L))]
    have hnum : C * |L - (w : ℝ)| ≤ 3 * L * 1 := mul_le_mul hCL hLw (abs_nonneg _) (by linarith)
    have hden : (2 / 3 : ℝ) * L * L ≤ (w : ℝ) * L :=
      mul_le_mul_of_nonneg_right hwL (by linarith)
    have hdiv := div_le_div₀ (by positivity) hnum (by positivity) hden
    have heq : 3 * L * 1 / ((2 / 3 : ℝ) * L * L) = 9 / (2 * L) := by
      field_simp [(by linarith : L ≠ 0)]; ring
    exact hdiv.trans_eq heq
  have hδ_le_9_10 : δ ≤ 9 / 10 := by
    have h1 : 9 / (2 * L) ≤ 9 / 10 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    exact (le_abs_self δ).trans (habs_δ.trans h1)
  have hexp_δ : Real.exp δ ≤ 1 + δ + δ ^ 2 := exp_le_one_add_sq (by linarith)
  have hδ_sq : δ ^ 2 ≤ 81 / (4 * L ^ 2) := by
    rw [← sq_abs]
    have h1 := pow_le_pow_left₀ (abs_nonneg δ) habs_δ 2
    have heq : (9 / (2 * L)) ^ 2 = 81 / (4 * L ^ 2) := by ring
    exact h1.trans_eq heq
  have hM_rpow : M_min ^ (1 / (w : ℝ)) ≤ Real.exp (C / L) * Real.exp δ := by
    have h1 : M_min ^ (1 / (w : ℝ)) ≤ (Real.exp C) ^ (1 / (w : ℝ)) :=
      Real.rpow_le_rpow hM_nonneg hMC (by positivity)
    rw [← Real.exp_mul, mul_one_div] at h1
    have hsplit : C / (w : ℝ) = C / L + δ := by
      dsimp [δ]; field_simp [(by linarith : (w : ℝ) ≠ 0), (by linarith : L ≠ 0)]; ring
    rwa [hsplit, Real.exp_add] at h1
  have hk_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hcoeff_eq :
      (w : ℝ) * ((k : ℝ) - 1) - ((w : ℝ) - 1) / 2 =
        (w : ℝ) * ((k : ℝ) - 3 / 2) + 1 / 2 := by ring
  have hcoeff_pos : 0 < (w : ℝ) * ((k : ℝ) - 3 / 2) + 1 / 2 := by nlinarith
  have hcoeff_le_L2 : (w : ℝ) * ((k : ℝ) - 3 / 2) + 1 / 2 ≤ L ^ 2 := by
    have hw_le : (w : ℝ) ≤ L + 1 := by
      have := (abs_le.mp hLw).1
      linarith
    have hk_sub_le : (k : ℝ) - 3 / 2 ≤ L - 3 / 2 := by linarith
    have hmul : (w : ℝ) * ((k : ℝ) - 3 / 2) ≤ (L + 1) * (L - 3 / 2) :=
      mul_le_mul hw_le hk_sub_le (by linarith) (by linarith)
    linarith
  have hquad_le : ((w : ℝ) * ((k : ℝ) - 3 / 2) + 1 / 2) * δ ^ 2 ≤ 81 / 4 := by
    have h1 := mul_le_mul hcoeff_le_L2 hδ_sq (sq_nonneg δ) (by positivity)
    have heq : L ^ 2 * (81 / (4 * L ^ 2)) = 81 / 4 := by
      field_simp [(by linarith : L ≠ 0)]
    exact h1.trans_eq heq
  have hlin_δ : (1 / 2 : ℝ) * δ ≤ 9 / 20 := by linarith
  have hwδ_eq : (w : ℝ) * δ = C * (L - (w : ℝ)) / L := by
    dsimp [δ]; field_simp [(by linarith : (w : ℝ) ≠ 0), (by linarith : L ≠ 0)]
  have hpoly_le :
      ((w : ℝ) * ((k : ℝ) - 3 / 2) + 1 / 2) * (1 + δ + δ ^ 2) ≤
        ((w : ℝ) * ((k : ℝ) - 3 / 2) + 1 / 2) +
          ((k : ℝ) - 3 / 2) * (C * (L - (w : ℝ)) / L) + 9 / 20 + 81 / 4 := by
    have hexpand :
        ((w : ℝ) * ((k : ℝ) - 3 / 2) + 1 / 2) * (1 + δ + δ ^ 2) =
          ((w : ℝ) * ((k : ℝ) - 3 / 2) + 1 / 2) +
            ((k : ℝ) - 3 / 2) * ((w : ℝ) * δ) + (1 / 2 : ℝ) * δ +
            ((w : ℝ) * ((k : ℝ) - 3 / 2) + 1 / 2) * δ ^ 2 := by ring
    rw [hexpand, hwδ_eq]
    linarith
  rw [weightedSuperimposedBoundReal_def]
  change ((w : ℝ) - 1) * (d : ℝ) + ((w : ℝ) - 1) / 2 +
    ((w : ℝ) * ((k : ℝ) - 1) - ((w : ℝ) - 1) / 2) * M_min ^ (1 / (w : ℝ)) ≤ _
  rw [hcoeff_eq]
  have hprod1 :
      ((w : ℝ) * ((k : ℝ) - 3 / 2) + 1 / 2) * M_min ^ (1 / (w : ℝ)) ≤
        ((w : ℝ) * ((k : ℝ) - 3 / 2) + 1 / 2) * (Real.exp (C / L) * Real.exp δ) :=
    mul_le_mul_of_nonneg_left hM_rpow hcoeff_pos.le
  have hprod2 :
      ((w : ℝ) * ((k : ℝ) - 3 / 2) + 1 / 2) * (Real.exp (C / L) * Real.exp δ) ≤
        Real.exp (C / L) * (((w : ℝ) * ((k : ℝ) - 3 / 2) + 1 / 2) * (1 + δ + δ ^ 2)) := by
    rw [← mul_assoc, mul_comm _ (Real.exp (C / L)), mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hexp_δ hcoeff_pos.le) (Real.exp_pos _).le
  have hprod3 := mul_le_mul_of_nonneg_left hpoly_le (Real.exp_pos (C / L)).le
  linarith

private lemma exists_weight_weightedSuperimposedBoundReal_le_explicit {k n d : ℕ}
    (hk : 2 ≤ k) (hkn : Real.exp 1 * (k : ℝ) ≤ (n : ℝ)) :
    ∃ w : ℕ, 1 ≤ w ∧
      weightedSuperimposedBoundReal k n d w ≤
        explicitSuperimposedBound k n d + 28960 := by
  have hk_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hexp_ge_two : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hkn_nat : k ≤ n := Nat.cast_le.mp (by nlinarith : (k : ℝ) ≤ (n : ℝ))
  obtain ⟨hlog_ge_one, _⟩ := log_ge_one_and_rpow_le hk hkn
  let L : ℝ := (k : ℝ) * Real.log ((n : ℝ) / (k : ℝ))
  have hkL : (k : ℝ) ≤ L := by dsimp [L]; nlinarith
  have hL2 : 2 ≤ L := by linarith
  let M_min := min ((n : ℝ) * ((n - 1).choose (k - 1) : ℝ))
    (Real.exp 1 * (k : ℝ) * ((n.choose k : ℝ) - ((n - k).choose k : ℝ)))
  have hM_nonneg : 0 ≤ M_min :=
    le_min (by positivity)
      (mul_nonneg (by positivity)
        (sub_nonneg.mpr (Nat.cast_le.mpr (choose_sub_lt_choose (by omega) hkn_nat).le)))
  let C : ℝ := Real.log (k : ℝ) + (k : ℝ) + L
  have hlogk_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by linarith)
  have hlogk_le : Real.log (k : ℝ) ≤ (k : ℝ) := by
    linarith [Real.log_le_sub_one_of_pos hk_pos]
  have hCL_ge : L ≤ C := by dsimp [C]; linarith
  have hCL_le : C ≤ 3 * L := by dsimp [C]; linarith
  have hMC : M_min ≤ Real.exp C := by
    have h1 : M_min ≤ (k : ℝ) * ((Real.exp 1 * (n : ℝ)) / (k : ℝ)) ^ k :=
      (min_le_left _ _).trans (mul_choose_sub_one_le_mul_exp_div_pow n k (by omega))
    have h2 : (k : ℝ) * ((Real.exp 1 * (n : ℝ)) / (k : ℝ)) ^ k = Real.exp C := by
      rw [mul_div_assoc, mul_pow, ← Real.exp_nat_mul, mul_one,
        ← Real.rpow_natCast ((n : ℝ) / (k : ℝ)) k,
        Real.rpow_def_of_pos (by linarith [Real.exp_pos 1, (le_div_iff₀ hk_pos).mpr hkn])]
      dsimp [C, L]
      rw [Real.exp_add, Real.exp_add, Real.exp_log hk_pos, mul_comm (Real.log _)]
      ring
    exact h1.trans_eq h2
  rcases lt_or_ge L 5 with hL5 | hL5
  · let w₀ : ℕ := Nat.floor L
    have hw₀2 : 2 ≤ w₀ := Nat.le_floor (by exact_mod_cast hL2)
    have hw₀1 : 1 ≤ w₀ := by omega
    have hw₀_le_L : (w₀ : ℝ) ≤ L := Nat.floor_le (by linarith)
    have hw₀_lt5 : w₀ < 5 := Nat.cast_lt.mp (lt_of_le_of_lt hw₀_le_L hL5)
    have hw₀_le4 : (w₀ : ℝ) ≤ 4 := by exact_mod_cast (by omega : w₀ ≤ 4)
    have hC15 : C ≤ 15 := by linarith
    have hM_rpow : M_min ^ (1 / (w₀ : ℝ)) ≤ 1810 := by
      have h1 : M_min ^ (1 / (w₀ : ℝ)) ≤ (Real.exp C) ^ (1 / (w₀ : ℝ)) :=
        Real.rpow_le_rpow hM_nonneg hMC (by positivity)
      rw [← Real.exp_mul, mul_one_div] at h1
      have hw₀_r : (2 : ℝ) ≤ (w₀ : ℝ) := by exact_mod_cast hw₀2
      have hdiv : C / (w₀ : ℝ) ≤ 15 / 2 :=
        div_le_div₀ (by norm_num) hC15 (by norm_num) hw₀_r
      exact h1.trans ((Real.exp_le_exp.mpr hdiv).trans exp_fifteen_halves_lt.le)
    have hw₀_r : (1 : ℝ) ≤ (w₀ : ℝ) := by exact_mod_cast hw₀1
    have hcoeff_le : (w₀ : ℝ) * ((k : ℝ) - 1) - ((w₀ : ℝ) - 1) / 2 ≤ 16 := by
      have hk5 : (k : ℝ) ≤ 5 := by linarith
      nlinarith
    have hcoeff_nonneg : 0 ≤ (w₀ : ℝ) * ((k : ℝ) - 1) - ((w₀ : ℝ) - 1) / 2 := by nlinarith
    have hterm3 :
        ((w₀ : ℝ) * ((k : ℝ) - 1) - ((w₀ : ℝ) - 1) / 2) * M_min ^ (1 / (w₀ : ℝ)) ≤ 28960 := by
      have h1 := mul_le_mul hcoeff_le hM_rpow (Real.rpow_nonneg hM_nonneg _) (by norm_num)
      linarith
    have hterm1 : ((w₀ : ℝ) - 1) * (d : ℝ) ≤ (L - 1) * (d : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg d)
    have hterm2 : ((w₀ : ℝ) - 1) / 2 ≤ L / 2 := by linarith
    have hexp_term_nonneg :
        0 ≤ Real.exp 1 * ((k : ℝ) * Real.exp (k : ℝ)) ^ (1 / L) *
          (k : ℝ) * ((k : ℝ) - 3 / 2) * Real.log ((n : ℝ) / (k : ℝ)) := by
      have : (0 : ℝ) ≤ (k : ℝ) - 3 / 2 := by linarith
      positivity
    refine ⟨w₀, hw₀1, ?_⟩
    rw [weightedSuperimposedBoundReal_def, explicitSuperimposedBound_def]
    change ((w₀ : ℝ) - 1) * (d : ℝ) + ((w₀ : ℝ) - 1) / 2 +
      ((w₀ : ℝ) * ((k : ℝ) - 1) - ((w₀ : ℝ) - 1) / 2) * M_min ^ (1 / (w₀ : ℝ)) ≤ _
    dsimp [L] at hterm1 hterm2 hexp_term_nonneg
    linarith
  · let w₀ : ℕ := Nat.floor L
    let w₁ : ℕ := w₀ + 1
    have hw₀5 : 5 ≤ w₀ := Nat.le_floor (by exact_mod_cast hL5)
    have hw₀1 : 1 ≤ w₀ := by omega
    have hw₁1 : 1 ≤ w₁ := by omega
    have hw₀_le_L : (w₀ : ℝ) ≤ L := Nat.floor_le (by linarith)
    have hL_lt_w₁ : L < (w₁ : ℝ) := by
      simpa [w₁, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one L
    let θ : ℝ := L - (w₀ : ℝ)
    have hθ0 : 0 ≤ θ := sub_nonneg.mpr hw₀_le_L
    have hθ1 : θ ≤ 1 := by dsimp [θ]; push_cast [w₁] at hL_lt_w₁; linarith
    have hLw₀_abs : |L - (w₀ : ℝ)| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hLw₁_abs : |L - (w₁ : ℝ)| ≤ 1 := by
      push_cast [w₁]; rw [abs_le]; constructor <;> linarith
    have hw₀_r5 : (5 : ℝ) ≤ (w₀ : ℝ) := by exact_mod_cast hw₀5
    have hw₁_r5 : (5 : ℝ) ≤ (w₁ : ℝ) := by exact_mod_cast (by omega : 5 ≤ w₁)
    have hb₀ := weightedSuperimposedBoundReal_large_L_term (d := d) (L := L) (C := C)
      hk hkn_nat hL5 hkL (by linarith) hCL_le hMC hw₀_r5 hLw₀_abs
    have hb₁ := weightedSuperimposedBoundReal_large_L_term (d := d) (L := L) (C := C)
      hk hkn_nat hL5 hkL (by linarith) hCL_le hMC hw₁_r5 hLw₁_abs
    have hexp_CL_le : Real.exp (C / L) ≤ 21 := by
      have hdiv : C / L ≤ 3 := (div_le_iff₀ (by linarith)).mpr (by linarith)
      exact (Real.exp_le_exp.mpr hdiv).trans exp_three_lt.le
    have hexp_CL_pos : 0 < Real.exp (C / L) := Real.exp_pos _
    have hconv :
        (1 - θ) * weightedSuperimposedBoundReal k n d w₀ +
          θ * weightedSuperimposedBoundReal k n d w₁ ≤
          explicitSuperimposedBound k n d + 28960 := by
      have hcomb := add_le_add
        (mul_le_mul_of_nonneg_left hb₀ (by linarith : 0 ≤ 1 - θ))
        (mul_le_mul_of_nonneg_left hb₁ hθ0)
      have hw₀_sub : L - (w₀ : ℝ) = θ := rfl
      have hw₁_sub : L - (w₁ : ℝ) = -(1 - θ) := by push_cast [w₁]; dsimp [θ]; ring
      have hlin_comb :
          (1 - θ) * (((w₀ : ℝ) - 1) * (d : ℝ) + ((w₀ : ℝ) - 1) / 2) +
            θ * (((w₁ : ℝ) - 1) * (d : ℝ) + ((w₁ : ℝ) - 1) / 2) =
            (L - 1) * (d : ℝ) + (L - 1) / 2 := by
        rw [show (w₀ : ℝ) = L - θ by dsimp [θ]; ring,
          show (w₁ : ℝ) = L + (1 - θ) by push_cast [w₁]; dsimp [θ]; ring]
        ring
      have hexp_comb :
          (1 - θ) * (Real.exp (C / L) *
            (((w₀ : ℝ) * ((k : ℝ) - 3 / 2) + 1 / 2) +
              ((k : ℝ) - 3 / 2) * (C * (L - (w₀ : ℝ)) / L) + 9 / 20 + 81 / 4)) +
          θ * (Real.exp (C / L) *
            (((w₁ : ℝ) * ((k : ℝ) - 3 / 2) + 1 / 2) +
              ((k : ℝ) - 3 / 2) * (C * (L - (w₁ : ℝ)) / L) + 9 / 20 + 81 / 4)) =
            Real.exp (C / L) * L * ((k : ℝ) - 3 / 2) +
              Real.exp (C / L) * (1 / 2 + 9 / 20 + 81 / 4) := by
        rw [hw₀_sub, hw₁_sub,
          show (w₀ : ℝ) = L - θ by dsimp [θ]; ring,
          show (w₁ : ℝ) = L + (1 - θ) by push_cast [w₁]; dsimp [θ]; ring]
        ring
      have hexp_main :
          Real.exp (C / L) * L * ((k : ℝ) - 3 / 2) =
            Real.exp 1 * ((k : ℝ) * Real.exp (k : ℝ)) ^ (1 / L) *
              (k : ℝ) * ((k : ℝ) - 3 / 2) * Real.log ((n : ℝ) / (k : ℝ)) := by
        have hke_pos : 0 < (k : ℝ) * Real.exp (k : ℝ) := by positivity
        rw [Real.rpow_def_of_pos hke_pos, Real.log_mul hk_pos.ne' (Real.exp_pos (k : ℝ)).ne',
          Real.log_exp]
        have hCL_split : C / L = 1 + (Real.log (k : ℝ) + (k : ℝ)) * (1 / L) := by
          dsimp [C]; field_simp [(by linarith : L ≠ 0)]; ring
        rw [hCL_split, Real.exp_add]
        dsimp [L]; ring
      rw [explicitSuperimposedBound_def]
      dsimp [L] at hlin_comb hexp_main
      nlinarith
    have hmin_le :
        min (weightedSuperimposedBoundReal k n d w₀)
          (weightedSuperimposedBoundReal k n d w₁) ≤
          (1 - θ) * weightedSuperimposedBoundReal k n d w₀ +
            θ * weightedSuperimposedBoundReal k n d w₁ := by
      have h0 := mul_le_mul_of_nonneg_left
        (min_le_left (weightedSuperimposedBoundReal k n d w₀)
          (weightedSuperimposedBoundReal k n d w₁))
        (by linarith : 0 ≤ 1 - θ)
      have h1 := mul_le_mul_of_nonneg_left
        (min_le_right (weightedSuperimposedBoundReal k n d w₀)
          (weightedSuperimposedBoundReal k n d w₁))
        hθ0
      linarith
    rcases min_choice (weightedSuperimposedBoundReal k n d w₀)
      (weightedSuperimposedBoundReal k n d w₁) with hmin | hmin
    · exact ⟨w₀, hw₀1, hmin ▸ hmin_le.trans hconv⟩
    · exact ⟨w₁, hw₁1, hmin ▸ hmin_le.trans hconv⟩

/-- Padding a `(k, n, d)`-superimposed code of length `t₁` with `false` rows to length
`t₂ ≥ t₁` preserves the `(k, n, d)`-superimposed code property. -/
theorem IsRunlengthSuperimposedCode.mono_rows {k d t₁ t₂ n : ℕ} (ht : t₁ ≤ t₂)
    {M : Matrix (Fin t₁) (Fin n) Bool} (hM : IsRunlengthSuperimposedCode k d M) :
    ∃ M' : Matrix (Fin t₂) (Fin n) Bool, IsRunlengthSuperimposedCode k d M' := by
  refine ⟨Matrix.of (fun i j ↦ if hi : i.1 < t₁ then M ⟨i.1, hi⟩ j else false), ?_⟩
  rw [isRunlengthSuperimposedCode_iff] at hM ⊢
  refine ⟨fun j ↦ ?_, fun S hS c hc ↦ ?_⟩
  · rw [isRunlengthVector_iff]
    intro i₁ i₂ hlt h1 h2
    simp only [colVec_apply, Matrix.of_apply] at h1 h2
    split_ifs at h1 with hi₁; split_ifs at h2 with hi₂
    exact hM.1 j ⟨i₁.1, hi₁⟩ ⟨i₂.1, hi₂⟩ hlt h1 h2
  · obtain ⟨i, hi1, hi2⟩ := hM.2 S hS c hc
    refine ⟨⟨i.1, lt_of_lt_of_le i.2 ht⟩, by simp [Matrix.of_apply, i.2, hi1], fun c' hc' hne ↦ ?_⟩
    simp [Matrix.of_apply, i.2, hi2 c' hc' hne]

/-- **Existence of `(k, n, d)`-superimposed codes from Equation (13) (`\label{eq:explicitBound}`,
`main.tex` lines 242–251)**: for `2 ≤ k`, `1 ≤ d`, `e * k ≤ n`, and any integer `t` with
`explicitSuperimposedBound k n d + explicitBoundO1Const ≤ t`, choosing an integer weight near
`k * ln(n / k)` yields a `(k, n, d)`-superimposed code of length `t`. -/
theorem exists_isRunlengthSuperimposedCode_explicitBound {k n d t : ℕ}
    (hk : 2 ≤ k) (hd : 1 ≤ d) (hkn : Real.exp 1 * (k : ℝ) ≤ (n : ℝ))
    (ht : explicitSuperimposedBound k n d + explicitBoundO1Const ≤ (t : ℝ)) :
    ∃ M : Matrix (Fin t) (Fin n) Bool, IsRunlengthSuperimposedCode k d M := by
  have hexp_ge_two : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hkn_nat : k ≤ n := Nat.cast_le.mp (by nlinarith : (k : ℝ) ≤ (n : ℝ))
  obtain ⟨w, hw, hwt⟩ := exists_weight_weightedSuperimposedBoundReal_le_explicit (d := d) hk hkn
  have hwt' : weightedSuperimposedBoundReal k n d w ≤ (t : ℝ) := by
    rw [explicitBoundO1Const_def] at ht
    linarith
  obtain ⟨M, hM⟩ := exists_isWeightedRunlengthSuperimposedCode_of_le_bound hk hkn_nat hd hw hwt'
  exact ⟨M, hM.isRunlengthSuperimposedCode⟩

/-- **Corollary 2.10 (`\label{cor:impBound2}`, `main.tex` lines 236–252)**: for `2 ≤ k`, `1 ≤ d`,
`e * k ≤ n`, and any integer `t` with `corImpBound2MainTerm k n d + explicitBoundO1Const ≤ t`,
there exists a `(k, n, d)`-superimposed code of length `t`. -/
theorem exists_isRunlengthSuperimposedCode_impBound2 {k n d t : ℕ}
    (hk : 2 ≤ k) (hd : 1 ≤ d) (hkn : Real.exp 1 * (k : ℝ) ≤ (n : ℝ))
    (ht : corImpBound2MainTerm k n d + explicitBoundO1Const ≤ (t : ℝ)) :
    ∃ M : Matrix (Fin t) (Fin n) Bool, IsRunlengthSuperimposedCode k d M := by
  refine exists_isRunlengthSuperimposedCode_explicitBound hk hd hkn ?_
  linarith [explicitSuperimposedBound_le_corImpBound2MainTerm (d := d) hk hkn]

/-- **Theorem 2.11 (`\label{th:OlgicaThm}`, `main.tex` lines 265–270)**: for `2 ≤ k`, `1 ≤ d`,
`e * k ≤ n`, and any integer `t` with `olgicaThmMainTerm k n d + explicitBoundO1Const ≤ t`,
there exists a `(k, n, d)`-superimposed code of length `t`. -/
theorem exists_isRunlengthSuperimposedCode_olgicaThm {k n d t : ℕ}
    (hk : 2 ≤ k) (hd : 1 ≤ d) (hkn : Real.exp 1 * (k : ℝ) ≤ (n : ℝ))
    (ht : olgicaThmMainTerm k n d + explicitBoundO1Const ≤ (t : ℝ)) :
    ∃ M : Matrix (Fin t) (Fin n) Bool, IsRunlengthSuperimposedCode k d M := by
  refine exists_isRunlengthSuperimposedCode_explicitBound hk hd hkn ?_
  linarith [explicitSuperimposedBound_lt_olgicaThmMainTerm hk hd hkn]

/-- Existential `+ O(1)` form of Equation (13): there exists an
absolute constant `C` such that for all `2 ≤ k`, `1 ≤ d`, and `e * k ≤ n`, there exists a
`(k, n, d)`-superimposed code of length `t ≤ explicitSuperimposedBound k n d + C`. -/
theorem exists_isRunlengthSuperimposedCode_explicitBound_O1 :
    ∃ C : ℝ, ∀ {k n d : ℕ},
      2 ≤ k → 1 ≤ d → Real.exp 1 * (k : ℝ) ≤ (n : ℝ) →
      ∃ t : ℕ, (t : ℝ) ≤ explicitSuperimposedBound k n d + C ∧
        ∃ M : Matrix (Fin t) (Fin n) Bool, IsRunlengthSuperimposedCode k d M := by
  refine ⟨explicitBoundO1Const, fun {k n d} hk hd hkn ↦ ?_⟩
  have hexp_ge_two : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hkn_nat : k ≤ n := Nat.cast_le.mp (by nlinarith : (k : ℝ) ≤ (n : ℝ))
  obtain ⟨w, hw, hwt⟩ := exists_weight_weightedSuperimposedBoundReal_le_explicit (d := d) hk hkn
  let t : ℕ := Nat.ceil (explicitSuperimposedBound k n d + 28960)
  have ht_ge : weightedSuperimposedBoundReal k n d w ≤ (t : ℝ) :=
    hwt.trans (Nat.le_ceil _)
  have ht_le : (t : ℝ) ≤ explicitSuperimposedBound k n d + explicitBoundO1Const := by
    have hnonneg : 0 ≤ explicitSuperimposedBound k n d + 28960 := by
      linarith [explicitSuperimposedBound_nonneg (d := d) hk hkn]
    have hlt := Nat.ceil_lt_add_one hnonneg
    rw [explicitBoundO1Const_def]
    linarith
  obtain ⟨M, hM⟩ := exists_isWeightedRunlengthSuperimposedCode_of_le_bound hk hkn_nat hd hw ht_ge
  exact ⟨t, ht_le, M, hM.isRunlengthSuperimposedCode⟩

/-- Existential `+ O(1)` form of Corollary 2.10: there exists an
absolute constant `C` such that for all `2 ≤ k`, `1 ≤ d`, and `e * k ≤ n`, there exists a
`(k, n, d)`-superimposed code of length `t ≤ corImpBound2MainTerm k n d + C`. -/
theorem exists_isRunlengthSuperimposedCode_impBound2_O1 :
    ∃ C : ℝ, ∀ {k n d : ℕ},
      2 ≤ k → 1 ≤ d → Real.exp 1 * (k : ℝ) ≤ (n : ℝ) →
      ∃ t : ℕ, (t : ℝ) ≤ corImpBound2MainTerm k n d + C ∧
        ∃ M : Matrix (Fin t) (Fin n) Bool, IsRunlengthSuperimposedCode k d M := by
  obtain ⟨C, hC⟩ := exists_isRunlengthSuperimposedCode_explicitBound_O1
  refine ⟨C, fun {k n d} hk hd hkn ↦ ?_⟩
  obtain ⟨t, ht, M, hM⟩ := hC hk hd hkn
  have hle := explicitSuperimposedBound_le_corImpBound2MainTerm (k := k) (n := n) (d := d) hk hkn
  exact ⟨t, by linarith, M, hM⟩

/-- Extension of Theorem 2.11 (`\label{th:OlgicaThm}`, `main.tex` lines 265–270) to `1 ≤ k`:
for `1 ≤ k`, `1 ≤ d`, `e * k ≤ n`, and `olgicaThmMainTerm k n d + explicitBoundO1Const ≤ t`,
there exists a `(k, n, d)`-superimposed code of length `t`. For `k = 1`, `1 ≤ t` follows from
`1 ≤ olgicaThmMainTerm 1 n d`, and the matrix with row `0` all `true` and remaining rows `false`
is a `(1, n, d)`-superimposed code. -/
theorem exists_isRunlengthSuperimposedCode_olgicaThm_of_one_le {k n d t : ℕ}
    (hk : 1 ≤ k) (hd : 1 ≤ d) (hkn : Real.exp 1 * (k : ℝ) ≤ (n : ℝ))
    (ht : olgicaThmMainTerm k n d + explicitBoundO1Const ≤ (t : ℝ)) :
    ∃ M : Matrix (Fin t) (Fin n) Bool, IsRunlengthSuperimposedCode k d M := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · have hn : Real.exp 1 ≤ (n : ℝ) := by simpa using hkn
    have hlog_ge_one : 1 ≤ Real.log (n : ℝ) := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) hn
    have holg_ge_one : 1 ≤ olgicaThmMainTerm 1 n d := by
      rw [olgicaThmMainTerm_def]
      simp only [Nat.cast_one, div_one, one_mul, sub_self, mul_zero, zero_mul, add_zero]
      have hterm1 : 0 ≤ 2 * (d : ℝ) * (Real.log (n : ℝ) - 1) :=
        mul_nonneg (by positivity) (sub_nonneg.mpr hlog_ge_one)
      linarith
    have ht1 : 1 ≤ t := by
      have ht_real : (1 : ℝ) ≤ (t : ℝ) := by
        rw [explicitBoundO1Const_def] at ht
        linarith
      exact Nat.one_le_cast.mp ht_real
    refine ⟨Matrix.of (fun (i : Fin t) (_ : Fin n) ↦ decide (i.1 = 0)), ?_⟩
    rw [isRunlengthSuperimposedCode_iff]
    refine ⟨fun j ↦ ?_, fun S hS c hc ↦ ?_⟩
    · rw [isRunlengthVector_iff]
      intro i₁ i₂ hlt h1 h2
      simp only [colVec_apply, Matrix.of_apply, decide_eq_true_eq] at h1 h2
      have : i₁.1 < i₂.1 := hlt
      omega
    · refine ⟨⟨0, ht1⟩, ?_, fun c' hc' hne ↦ ?_⟩
      · simp [Matrix.of_apply]
      · exact absurd (Finset.card_le_one.mp hS.le c' hc' c hc) hne
  · exact exists_isRunlengthSuperimposedCode_olgicaThm hk2 hd hkn ht

/-- Existential `+ O(1)` form of Theorem 2.11: there exists an
absolute constant `C` such that for all `1 ≤ k`, `1 ≤ d`, and `e * k ≤ n`, there exists a
`(k, n, d)`-superimposed code of length `t ≤ olgicaThmMainTerm k n d + C`. -/
theorem exists_isRunlengthSuperimposedCode_olgicaThm_O1 :
    ∃ C : ℝ, ∀ {k n d : ℕ},
      1 ≤ k → 1 ≤ d → Real.exp 1 * (k : ℝ) ≤ (n : ℝ) →
      ∃ t : ℕ, (t : ℝ) ≤ olgicaThmMainTerm k n d + C ∧
        ∃ M : Matrix (Fin t) (Fin n) Bool, IsRunlengthSuperimposedCode k d M := by
  refine ⟨explicitBoundO1Const + 1, fun {k n d} hk hd hkn ↦ ?_⟩
  let t : ℕ := Nat.ceil (olgicaThmMainTerm k n d + explicitBoundO1Const)
  have ht_nonneg : 0 ≤ olgicaThmMainTerm k n d + explicitBoundO1Const := by
    rcases eq_or_lt_of_le hk with rfl | hk2
    · have hn : Real.exp 1 ≤ (n : ℝ) := by simpa using hkn
      have hlog_ge_one : 1 ≤ Real.log (n : ℝ) := by
        rw [← Real.log_exp 1]
        exact Real.log_le_log (Real.exp_pos 1) hn
      have holg_ge_one : 1 ≤ olgicaThmMainTerm 1 n d := by
        rw [olgicaThmMainTerm_def]
        simp only [Nat.cast_one, div_one, one_mul, sub_self, mul_zero, zero_mul, add_zero]
        have hterm1 : 0 ≤ 2 * (d : ℝ) * (Real.log (n : ℝ) - 1) :=
          mul_nonneg (by positivity) (sub_nonneg.mpr hlog_ge_one)
        linarith
      rw [explicitBoundO1Const_def]
      linarith
    · have h1 := explicitSuperimposedBound_nonneg (d := d) hk2 hkn
      have h2 := explicitSuperimposedBound_lt_olgicaThmMainTerm hk2 hd hkn
      rw [explicitBoundO1Const_def]
      linarith
  have ht_lt : (t : ℝ) < olgicaThmMainTerm k n d + explicitBoundO1Const + 1 :=
    Nat.ceil_lt_add_one ht_nonneg
  exact ⟨t, by linarith,
    exists_isRunlengthSuperimposedCode_olgicaThm_of_one_le hk hd hkn (Nat.le_ceil _)⟩

/-- At `k = 1, d = 1`, `corImpBound2MainTerm 1 n 1 = (3 / 2 - e ^ 2 / (2 * ln 2)) * ln n - 1`
diverges to `-∞` as `n → ∞` (since `e ^ 2 / (2 * ln 2) > 5 > 3 / 2`), whereas any
`(1, n, 1)`-superimposed code with `1 ≤ n` must have length `t ≥ 1`. Hence Corollary 2.10
(`corImpBound2MainTerm`) requires `2 ≤ k`. -/
theorem not_corImpBound2_at_k_one (C : ℝ) :
    ∃ n : ℕ, 1 ≤ n ∧ Real.exp 1 ≤ (n : ℝ) ∧ corImpBound2MainTerm 1 n 1 + C < 1 := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_lt : Real.log 2 < 7 / 10 := by
    have h := Real.log_two_lt_d9
    norm_num at h
    linarith
  have hexp_gt : (271 / 100 : ℝ) < Real.exp 1 := by
    have h := Real.exp_one_gt_d9
    norm_num at h
    linarith
  let α : ℝ := Real.exp 1 ^ 2 / (2 * Real.log 2) - 3 / 2
  have hratio_gt : 5 < Real.exp 1 ^ 2 / (2 * Real.log 2) := by
    rw [lt_div_iff₀ (by positivity)]
    nlinarith
  have hα_pos : 0 < α := by
    dsimp [α]
    linarith
  let M : ℝ := max 1 ((C + 1) / α)
  let n : ℕ := Nat.ceil (Real.exp M) + 1
  have hM1 : 1 ≤ M := le_max_left _ _
  have hexpM_lt_n : Real.exp M < (n : ℝ) := by
    have hceil := Nat.le_ceil (Real.exp M)
    push_cast [n]
    linarith
  have hexp1_le_n : Real.exp 1 ≤ (n : ℝ) :=
    (Real.exp_le_exp.mpr hM1).trans hexpM_lt_n.le
  have hn1 : 1 ≤ n := by
    have hn_gt1 : (1 : ℝ) < (n : ℝ) := by linarith
    exact Nat.one_le_cast.mp hn_gt1.le
  have hlog_gt_M : M < Real.log (n : ℝ) := by
    rw [← Real.log_exp M]
    exact Real.log_lt_log (Real.exp_pos M) hexpM_lt_n
  have hC_bound : C + 1 < α * Real.log (n : ℝ) := by
    have h1 := (div_lt_iff₀ hα_pos).mp (lt_of_le_of_lt (le_max_right _ _) hlog_gt_M)
    linarith
  have hcor_eq : corImpBound2MainTerm 1 n 1 = -α * Real.log (n : ℝ) - 1 := by
    rw [corImpBound2MainTerm_def, Real.logb]
    simp only [Nat.cast_one, div_one, one_pow]
    dsimp [α]
    field_simp [hlog2_pos.ne']
    ring
  refine ⟨n, hn1, hexp1_le_n, ?_⟩
  linarith

/-- Concrete counterexample showing that the `2 ≤ k` hypothesis in Corollary 2.9
(`\label{cor:impBound}`, Equation (12) `\label{eq:boundwithW}`, `main.tex` lines 226–234) is
necessary: at `(k, n, d, w) = (1, 2, 1, 3)`, `1 ≤ k ≤ n`, `1 ≤ d`, `1 ≤ w`, and
`⌈weightedSuperimposedBoundReal 1 2 1 3⌉ = ⌈3 - 2 ^ (1 / 3)⌉ = 2`, yet no
`(1, 2, 1, 3)`-superimposed code of length `2` exists (since column `0` cannot have Hamming
weight `3` in `2` rows). -/
theorem counterexample_cor_impBound_k_one :
    let k : ℕ := 1
    let n : ℕ := 2
    let d : ℕ := 1
    let w : ℕ := 3
    1 ≤ k ∧ k ≤ n ∧ 1 ≤ d ∧ 1 ≤ w ∧
      Nat.ceil (weightedSuperimposedBoundReal k n d w) = 2 ∧
      ¬ ∃ M : Matrix (Fin (Nat.ceil (weightedSuperimposedBoundReal k n d w))) (Fin n) Bool,
        IsWeightedRunlengthSuperimposedCode k d w M := by
  dsimp only
  have hexp_ge2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h10 : (1 : ℕ).choose 0 = 1 := by decide
  have h21 : (2 : ℕ).choose 1 = 2 := by decide
  have h11 : (1 : ℕ).choose 1 = 1 := by decide
  have hmin :
      min (((2 : ℕ) : ℝ) * (((2 - 1 : ℕ).choose (1 - 1) : ℕ) : ℝ))
        (Real.exp 1 * ((1 : ℕ) : ℝ) *
          (((2 : ℕ).choose 1 : ℝ) - (((2 - 1 : ℕ).choose 1 : ℕ) : ℝ))) = 2 := by
    rw [show (2 - 1 : ℕ) = 1 from rfl, show (1 - 1 : ℕ) = 0 from rfl, h10, h21, h11]
    norm_num
    exact hexp_ge2
  have hbound : weightedSuperimposedBoundReal 1 2 1 3 = 3 - (2 : ℝ) ^ (1 / (3 : ℝ)) := by
    rw [weightedSuperimposedBoundReal_def, hmin]
    norm_num [sub_eq_add_neg]
  have hrpow_gt1 : (1 : ℝ) < (2 : ℝ) ^ (1 / (3 : ℝ)) := by
    simpa using Real.rpow_lt_rpow (by norm_num) (by norm_num : (1 : ℝ) < 2)
      (by norm_num : (0 : ℝ) < 1 / 3)
  have hrpow_lt2 : (2 : ℝ) ^ (1 / (3 : ℝ)) < 2 := by
    have hlt := Real.rpow_lt_rpow (by norm_num) (by norm_num : (2 : ℝ) < 8)
      (by norm_num : (0 : ℝ) < 1 / 3)
    have h8 : (8 : ℝ) ^ (1 / (3 : ℝ)) = 2 := by
      rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num)]
      norm_num
    linarith
  have hceil : Nat.ceil (weightedSuperimposedBoundReal 1 2 1 3) = 2 := by
    rw [hbound, Nat.ceil_eq_iff (by norm_num)]
    refine ⟨?_, ?_⟩
    · norm_num; linarith
    · norm_num; linarith
  refine ⟨by decide, by decide, by decide, by decide, hceil, ?_⟩
  rintro ⟨M, hM⟩
  have hwt : hammingWeight (colVec M (0 : Fin 2)) = 3 := hM.2 (0 : Fin 2)
  have hle : hammingWeight (colVec M (0 : Fin 2)) ≤
      Nat.ceil (weightedSuperimposedBoundReal 1 2 1 3) := hammingWeight_le (colVec M (0 : Fin 2))
  omega

/-- Without `e * k ≤ n` (i.e., `k ≤ n / e`), Theorem 2.11 (`olgicaThmMainTerm`) fails: at
`k = 2, n = 2`, `olgicaThmMainTerm 2 2 d = -2 * d → -∞` as `d → ∞`, whereas every
`(2, 2, d)`-superimposed code with `1 ≤ d` must have length `t ≥ 2` by
`cols_le_length_of_isRunlengthSuperimposedCode`. -/
theorem not_olgicaThm_without_exp_bound :
    ∀ C : ℝ, ∃ d : ℕ, 1 ≤ d ∧ olgicaThmMainTerm 2 2 d + C < 2 ∧
      ∀ (t : ℕ) (M : Matrix (Fin t) (Fin 2) Bool),
        IsRunlengthSuperimposedCode 2 d M → 2 ≤ t := by
  intro C
  let d : ℕ := Nat.ceil (max 0 C) + 1
  have hd1 : 1 ≤ d := by omega
  have hd_gt_C : C < (d : ℝ) := by
    have h1 : max 0 C ≤ (Nat.ceil (max 0 C) : ℝ) := Nat.le_ceil _
    have h2 : C ≤ max 0 C := le_max_right 0 C
    push_cast [d]
    linarith
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd1
  have holg_eq : olgicaThmMainTerm 2 2 d = -2 * (d : ℝ) := by
    rw [olgicaThmMainTerm_def]
    simp only [Nat.cast_ofNat, div_self (by norm_num : (2 : ℝ) ≠ 0), Real.log_one, mul_zero,
      zero_sub, mul_neg, mul_one, add_zero]
    ring
  refine ⟨d, hd1, ?_, fun t M hM ↦ ?_⟩
  · rw [holg_eq]
    linarith
  · have hk_bound : ((2 : ℝ) - 1) / ((d : ℝ) + 1) + 1 ≤ (2 : ℝ) := by
      have hdiv : (1 : ℝ) / ((d : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith
      linarith
    exact cols_le_length_of_isRunlengthSuperimposedCode (by decide) (by decide) hk_bound hM

end Papers.arxiv_2208_14066

end
