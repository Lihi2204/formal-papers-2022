module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Sinan Ozkan, İbrahim Adalar, "Inverse
   nodal problems for Sturm-Liouville equation with nonlocal boundary conditions",
   arXiv:2202.03336, https://arxiv.org/abs/2202.03336, DOI:
   https://doi.org/10.1016/j.jmaa.2022.126904. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2202_03336.MeanZeroShift

import PaperLib.Analysis.ODE.SturmAsymptotics.Asymptotics
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Lemma 3: Exact Nodal Zero Counts and Asymptotic Expansions (`arXiv:2202.03336`)

This module formalizes Section 3 Lemma 3 of `main.tex`
(`arXiv:2202.03336`): for `q ∈ C¹([0, 1])` and `ξ₀, ξ₁ ∈ [0, 1]`, the `n`-th eigenfunction
`φ(·, λ_n)` eventually has exactly `n` strictly increasing interior zeros
`nodalZeroSeq q h H γ₀ γ₁ ξ₀ ξ₁ n : Fin n → ℝ` in `(0, 1)` satisfying the uniform `O(n⁻³)`
asymptotic expansions across all three boundary-condition cases (`h, H ∈ ℝ`; `h = ∞, H ∈ ℝ`;
`h ∈ ℝ, H = ∞`).

## Main declarations

* `Papers.arxiv_2202_03336.lemma3_caseOne`: Lemma 3 for finite `h, H ∈ ℝ`.
* `Papers.arxiv_2202_03336.lemma3_caseTwo`: Lemma 3 for `h = ∞, H ∈ ℝ`.
* `Papers.arxiv_2202_03336.lemma3_caseThree`: Lemma 3 for `h ∈ ℝ, H = ∞`.
* `Papers.arxiv_2202_03336.eventually_isNodalZeroSeq`: unified eventual exactness of
  `IsNodalZeroSeq` whenever `h ≠ ⊤ ∨ H ≠ ⊤`.

## Source correspondence

* `main.tex` (`arXiv:2202.03336`), Section 3 Lemma 3
  (`lines 441–543`).

## Formalization Notes

* `main.tex:441` states `n - 1` nodal points (`j = 1, ..., n - 1`), whereas Lemma 2 yields `n`
  interior zeros `Fin n` in `(0, 1)`; `IsNodalZeroSeq` and Lemma 3 record all `n` zeros faithfully.
  Without assuming `∫₀¹ q = 0`, the second-order coefficient carries `-Q(1)` as derived directly
  from Lemma 1 and Lemma 2. See `README.md#formalization-notes`.
-/

@[expose] public section

noncomputable section

open Filter Metric Set Topology
open scoped Real

namespace Papers.arxiv_2202_03336

/-! ### Shared Nodal Zero Inversion Helpers -/

section Helpers

private lemma exists_pot_bound_Icc {q : ℝ → ℝ} (hq : ContinuousOn q (Icc 0 1)) :
    ∃ M₀ : ℝ, 0 ≤ M₀ ∧ ∀ t ∈ Icc (0 : ℝ) 1, |q t| ≤ M₀ := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hq
  exact ⟨M, (norm_nonneg (q 0)).trans (hM 0 ⟨le_rfl, zero_le_one⟩),
    fun t ht ↦ by simpa only [Real.norm_eq_abs] using hM t ht⟩

private lemma sturmHalfInt_abs_le {q : ℝ → ℝ} {M₀ : ℝ} (hM₀_nn : 0 ≤ M₀)
    (hM₀ : ∀ t ∈ Icc (0 : ℝ) 1, |q t| ≤ M₀) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |ODE.sturmHalfInt q x| ≤ M₀ / 2 := by
  rw [ODE.sturmHalfInt_def, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
  have hi : ‖∫ t in (0 : ℝ)..x, q t‖ ≤ M₀ * |x - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ by
      rw [uIoc_of_le hx.1] at ht
      simpa only [Real.norm_eq_abs] using hM₀ t ⟨ht.1.le, ht.2.trans hx.2⟩
  have habs : |x - 0| ≤ 1 := by rw [sub_zero, abs_of_nonneg hx.1]; exact hx.2
  have hi' : |∫ t in (0 : ℝ)..x, q t| ≤ M₀ := by
    simpa only [Real.norm_eq_abs] using hi.trans ((mul_le_mul_of_nonneg_left habs hM₀_nn).trans_eq
      (mul_one M₀))
  linarith

private lemma eventually_eigenFreq_bounds {k k₀ κ : ℕ → ℝ} {c_lo c_hi M Cₖ : ℝ}
    (hc_lo : 0 < c_lo)
    (hk₀_lo : ∀ᶠ n : ℕ in atTop, c_lo * (n : ℝ) ≤ k₀ n)
    (hk₀_hi : ∀ᶠ n : ℕ in atTop, k₀ n ≤ c_hi * (n : ℝ))
    (hκ : ∀ᶠ n : ℕ in atTop, |κ n| ≤ M)
    (hk : ∀ᶠ n : ℕ in atTop, |k n - (k₀ n + κ n / k₀ n)| ≤ Cₖ / (n : ℝ) ^ 2) :
    ∀ᶠ n : ℕ in atTop, (c_lo / 2) * (n : ℝ) ≤ k n ∧ k n ≤ (c_hi + 1) * (n : ℝ) := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hκ
  have hM : 0 ≤ M := (abs_nonneg _).trans (hN₀ N₀ le_rfl)
  let N_cut : ℕ := max 1 (Nat.ceil (max (2 / c_lo) 1 * (M / c_lo + max Cₖ 0) + 1))
  filter_upwards [hk₀_lo, hk₀_hi, hκ, hk, eventually_ge_atTop N_cut] with
      n hk₀l hk₀h hκn hkn hnc
  have hn1 : 1 ≤ n := (le_max_left 1 _).trans hnc
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn1
  have hn1_r : (1 : ℝ) ≤ n := Nat.one_le_cast.2 hn1
  have hceil : max (2 / c_lo) 1 * (M / c_lo + max Cₖ 0) + 1 ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 1 _).trans hnc)
  have hk₀_pos : 0 < k₀ n := lt_of_lt_of_le (mul_pos hc_lo hn_pos) hk₀l
  have hκ_le : |κ n / k₀ n| ≤ M / c_lo := by
    rw [abs_div, abs_of_pos hk₀_pos]
    calc |κ n| / k₀ n ≤ M / (c_lo * (n : ℝ)) := by gcongr
      _ ≤ M / (c_lo * 1) := by gcongr
      _ = M / c_lo := by ring
  have hC_le : Cₖ / (n : ℝ) ^ 2 ≤ max Cₖ 0 :=
    (div_le_div_of_nonneg_right (le_max_left Cₖ 0) (sq_nonneg _)).trans
      ((div_le_div_of_nonneg_left (le_max_right Cₖ 0) zero_lt_one
        (one_le_pow₀ hn1_r)).trans_eq (div_one _))
  have hM_nn : 0 ≤ M / c_lo + max Cₖ 0 :=
    add_nonneg (div_nonneg hM hc_lo.le) (le_max_right _ _)
  have hceil_2 : (2 / c_lo) * (M / c_lo + max Cₖ 0) + 1 ≤ (n : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right (le_max_left (2 / c_lo) 1) hM_nn
    linarith
  have hrem : M / c_lo + max Cₖ 0 ≤ (c_lo / 2) * (n : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hceil_2 (by positivity : 0 ≤ c_lo / 2)
    have hsimp : c_lo / 2 * (2 / c_lo * (M / c_lo + max Cₖ 0) + 1) =
        (M / c_lo + max Cₖ 0) + c_lo / 2 := by field_simp [hc_lo.ne']
    linarith
  have hrem1 : M / c_lo + max Cₖ 0 ≤ (n : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right (le_max_right (2 / c_lo) 1) hM_nn
    linarith
  have hbound : |k n - k₀ n| ≤ M / c_lo + max Cₖ 0 := by
    have hid : k n - k₀ n = (k n - (k₀ n + κ n / k₀ n)) + κ n / k₀ n := by ring
    rw [hid]
    exact (abs_add_le _ _).trans (add_le_add hkn hκ_le |>.trans (by linarith))
  exact ⟨by linarith [(abs_le.1 hbound).1], by linarith [(abs_le.1 hbound).2]⟩

private lemma inv_phase_div_k_asymp {k k₀ κ : ℕ → ℝ} {c_lo c_hi M_κ Cₖ M_α C_d : ℝ}
    {P α d : ∀ n : ℕ, Fin n → ℝ}
    (hc_lo : 0 < c_lo) (hM_α : 0 ≤ M_α) (hC_d : 0 ≤ C_d)
    (hk₀_lo : ∀ᶠ n : ℕ in atTop, c_lo * (n : ℝ) ≤ k₀ n)
    (hk₀_hi : ∀ᶠ n : ℕ in atTop, k₀ n ≤ c_hi * (n : ℝ))
    (hκ : ∀ᶠ n : ℕ in atTop, |κ n| ≤ M_κ)
    (hk : ∀ᶠ n : ℕ in atTop, |k n - (k₀ n + κ n / k₀ n)| ≤ Cₖ / (n : ℝ) ^ 2)
    (hP : ∀ᶠ n : ℕ in atTop, ∀ j : Fin n, 0 ≤ P n j ∧ P n j ≤ k₀ n)
    (hα : ∀ᶠ n : ℕ in atTop, ∀ j : Fin n, |α n j| ≤ M_α)
    (hd : ∀ᶠ n : ℕ in atTop, ∀ j : Fin n,
      |k n * d n j - (P n j + α n j / k n)| ≤ C_d / (n : ℝ) ^ 2) :
    ∃ C ≥ 0, ∀ᶠ n : ℕ in atTop, ∀ j : Fin n,
      |d n j - (P n j / k₀ n - (κ n / (k₀ n) ^ 2) * (P n j / k₀ n) +
        α n j / (k₀ n) ^ 2)| ≤ C / (n : ℝ) ^ 3 := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hκ
  have hM_κ : 0 ≤ M_κ := (abs_nonneg _).trans (hN₀ N₀ le_rfl)
  obtain ⟨C₁, _, hinv1⟩ := ODE.inv_sturmRoot_asymp hc_lo hk₀_lo hκ hk
  obtain ⟨C₂, hC₂, hinv2⟩ := ODE.inv_sq_sturmRoot_asymp hc_lo hk₀_lo hκ hk
  have hk_bd := eventually_eigenFreq_bounds hc_lo hk₀_lo hk₀_hi hκ hk
  let C : ℝ := C_d / (c_lo / 2) + max c_hi 0 * C₁ + M_α * C₂
  refine ⟨C, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 1, hk₀_lo, hk₀_hi, hk_bd, hinv1, hinv2, hP, hα, hd] with
      n hn1 hk₀l hk₀h ⟨hk_lo, _⟩ h1 h2 hPn hαn hdn j
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn1
  have hn1_r : (1 : ℝ) ≤ n := Nat.one_le_cast.2 hn1
  have hk_pos : 0 < k n := lt_of_lt_of_le (mul_pos (half_pos hc_lo) hn_pos) hk_lo
  have hk₀_pos : 0 < k₀ n := lt_of_lt_of_le (mul_pos hc_lo hn_pos) hk₀l
  have hid : d n j - (P n j / k₀ n - (κ n / (k₀ n) ^ 2) * (P n j / k₀ n) +
        α n j / (k₀ n) ^ 2) =
      (k n * d n j - (P n j + α n j / k n)) / k n +
        P n j * (1 / k n - (1 / k₀ n - κ n / (k₀ n) ^ 3)) +
        α n j * (1 / (k n) ^ 2 - 1 / (k₀ n) ^ 2) := by
    field_simp [hk_pos.ne', hk₀_pos.ne']
    ring
  have ht1 : |(k n * d n j - (P n j + α n j / k n)) / k n| ≤
      (C_d / (c_lo / 2)) / (n : ℝ) ^ 3 := by
    rw [abs_div, abs_of_pos hk_pos]
    exact (div_le_div₀ (by positivity) (hdn j) (mul_pos (half_pos hc_lo) hn_pos)
      hk_lo).trans_eq (by ring)
  have ht2 : |P n j * (1 / k n - (1 / k₀ n - κ n / (k₀ n) ^ 3))| ≤
      (max c_hi 0 * C₁) / (n : ℝ) ^ 3 := by
    rw [abs_mul, abs_of_nonneg (hPn j).1]
    have hP_le : P n j ≤ max c_hi 0 * (n : ℝ) :=
      (hPn j).2.trans (hk₀h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hn_pos.le))
    calc P n j * |1 / k n - (1 / k₀ n - κ n / (k₀ n) ^ 3)|
        ≤ (max c_hi 0 * (n : ℝ)) * (C₁ / (n : ℝ) ^ 4) :=
          mul_le_mul hP_le h1 (abs_nonneg _) (by positivity)
      _ = (max c_hi 0 * C₁) / (n : ℝ) ^ 3 := by field_simp [hn_pos.ne']
  have ht3 : |α n j * (1 / (k n) ^ 2 - 1 / (k₀ n) ^ 2)| ≤ (M_α * C₂) / (n : ℝ) ^ 3 := by
    rw [abs_mul]
    calc |α n j| * |1 / (k n) ^ 2 - 1 / (k₀ n) ^ 2|
        ≤ M_α * (C₂ / (n : ℝ) ^ 4) := mul_le_mul (hαn j) h2 (abs_nonneg _) hM_α
      _ ≤ M_α * (C₂ / (n : ℝ) ^ 3) :=
          mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_left hC₂ (pow_pos hn_pos 3)
              (pow_le_pow_right₀ hn1_r (by norm_num))) hM_α
      _ = (M_α * C₂) / (n : ℝ) ^ 3 := by ring
  rw [hid]
  calc |(_ + _) + _| ≤ |_ + _| + |α n j * _| := abs_add_le _ _
    _ ≤ |_| + |P n j * _| + |α n j * _| := add_le_add (abs_add_le _ _) le_rfl
    _ ≤ (C_d / (c_lo / 2)) / (n : ℝ) ^ 3 + (max c_hi 0 * C₁) / (n : ℝ) ^ 3 +
          (M_α * C₂) / (n : ℝ) ^ 3 := by gcongr
    _ = C / (n : ℝ) ^ 3 := by dsimp only [C]; ring

private lemma re_hasDerivWithinAt {f : ℝ → ℂ} {f' : ℂ} {s : Set ℝ} {x : ℝ}
    (hf : HasDerivWithinAt f f' s x) :
    HasDerivWithinAt (fun t ↦ (f t).re) f'.re s x :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt x hf

private lemma neg_re_hasDerivWithinAt {f : ℝ → ℂ} {f' : ℂ} {s : Set ℝ} {x : ℝ}
    (hf : HasDerivWithinAt f f' s x) :
    HasDerivWithinAt (fun t ↦ -(f t).re) (-f'.re) s x :=
  (re_hasDerivWithinAt hf).neg

private lemma abs_cos_sub_cos_mul_le (a b ξ : ℝ) :
    |Real.cos (a * ξ) - Real.cos (b * ξ)| ≤ |a - b| * |ξ| := by
  have hid : Real.cos (a * ξ) - Real.cos (b * ξ) =
      -2 * Real.sin ((a * ξ + b * ξ) / 2) * Real.sin ((a * ξ - b * ξ) / 2) := by
    have h1 : a * ξ = (a * ξ + b * ξ) / 2 + (a * ξ - b * ξ) / 2 := by ring
    have h2 : b * ξ = (a * ξ + b * ξ) / 2 - (a * ξ - b * ξ) / 2 := by ring
    calc Real.cos (a * ξ) - Real.cos (b * ξ)
        = Real.cos ((a * ξ + b * ξ) / 2 + (a * ξ - b * ξ) / 2) -
            Real.cos ((a * ξ + b * ξ) / 2 - (a * ξ - b * ξ) / 2) := by
          conv_lhs => arg 1; rw [h1]
          conv_lhs => arg 2; rw [h2]
      _ = -2 * Real.sin ((a * ξ + b * ξ) / 2) * Real.sin ((a * ξ - b * ξ) / 2) := by
          rw [Real.cos_add, Real.cos_sub]; ring
  rw [hid, abs_mul, abs_mul, abs_neg, abs_two]
  have hs1 : |Real.sin ((a * ξ + b * ξ) / 2)| ≤ 1 := Real.abs_sin_le_one _
  have hs2 : |Real.sin ((a * ξ - b * ξ) / 2)| ≤ |a - b| * |ξ| / 2 := by
    rw [show (a * ξ - b * ξ) / 2 = ((a - b) * ξ) / 2 by ring]
    simpa only [abs_div, abs_two, abs_mul] using
      Real.abs_sin_le_abs (x := ((a - b) * ξ) / 2)
  calc 2 * |Real.sin _| * |Real.sin _| ≤ 2 * 1 * (|a - b| * |ξ| / 2) := by gcongr
    _ = |a - b| * |ξ| := by ring

private lemma complex_inv_k_to_real_mul_k {v v' : ℂ} {k t a K₁ K₂ c_hi : ℝ} {n : ℕ}
    (hn1 : 1 ≤ n) (hk_pos : 0 < k) (hk_le : k ≤ c_hi * (n : ℝ))
    (hvim : v.im = 0) (hv'im : v'.im = 0)
    (hv : ‖v - (Complex.sin ((k : ℂ) * t) / (k : ℂ) +
        (a : ℂ) * Complex.cos ((k : ℂ) * t) / (k : ℂ) ^ 2)‖ ≤ K₁ / (n : ℝ) ^ 3)
    (hv' : ‖v' - Complex.cos ((k : ℂ) * t)‖ ≤ K₂ / (n : ℝ)) :
    |k * v.re - (Real.sin (k * t) + (a / k) * Real.cos (k * t))| ≤ (c_hi * K₁) / (n : ℝ) ^ 2 ∧
      |k * v'.re - k * Real.cos (k * t)| ≤ c_hi * K₂ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn1
  have h1c : ((Real.sin (k * t) / k + a * Real.cos (k * t) / k ^ 2 : ℝ) : ℂ) =
      Complex.sin ((k : ℂ) * t) / (k : ℂ) + (a : ℂ) * Complex.cos ((k : ℂ) * t) / (k : ℂ) ^ 2 := by
    push_cast; simp
  have hv_re :
      |v.re - (Real.sin (k * t) / k + a * Real.cos (k * t) / k ^ 2)| ≤ K₁ / (n : ℝ) ^ 3 := by
    rwa [← Complex.re_add_im v, hvim, Complex.ofReal_zero, zero_mul, add_zero, ← h1c,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hv
  have h2c : ((Real.cos (k * t) : ℝ) : ℂ) = Complex.cos ((k : ℂ) * t) := by
    push_cast; simp
  have hv'_re : |v'.re - Real.cos (k * t)| ≤ K₂ / (n : ℝ) := by
    rwa [← Complex.re_add_im v', hv'im, Complex.ofReal_zero, zero_mul, add_zero, ← h2c,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hv'
  have hc_hi : 0 ≤ c_hi := by
    by_contra! hlt
    have : c_hi * (n : ℝ) < 0 := mul_neg_of_neg_of_pos hlt hn_pos
    linarith
  refine ⟨?_, ?_⟩
  · have hid : k * v.re - (Real.sin (k * t) + (a / k) * Real.cos (k * t)) =
        k * (v.re - (Real.sin (k * t) / k + a * Real.cos (k * t) / k ^ 2)) := by
      field_simp [hk_pos.ne']
    rw [hid, abs_mul, abs_of_pos hk_pos]
    calc k * |v.re - _| ≤ (c_hi * (n : ℝ)) * (K₁ / (n : ℝ) ^ 3) :=
          mul_le_mul hk_le hv_re (abs_nonneg _) (by positivity)
      _ = (c_hi * K₁) / (n : ℝ) ^ 2 := by field_simp [hn_pos.ne']
  · rw [← mul_sub, abs_mul, abs_of_pos hk_pos]
    calc k * |v'.re - Real.cos (k * t)| ≤ (c_hi * (n : ℝ)) * (K₂ / (n : ℝ)) :=
          mul_le_mul hk_le hv'_re (abs_nonneg _) (by positivity)
      _ = c_hi * K₂ := by field_simp [hn_pos.ne']

private lemma half_int_freq_bounds {k κ : ℕ → ℝ} {M C₁ : ℝ} {N₁ : ℕ}
    (hκ : ∀ n, |κ n| ≤ M)
    (hk : ∀ n ≥ N₁, |k n - (((n : ℝ) + 1 / 2) * π + κ n / (((n : ℝ) + 1 / 2) * π))| ≤
      C₁ / (n : ℝ) ^ 2) :
    (∀ᶠ n : ℕ in atTop, π * (n : ℝ) ≤ ((n : ℝ) + 1 / 2) * π) ∧
      (∀ᶠ n : ℕ in atTop, ((n : ℝ) + 1 / 2) * π ≤ (2 * π) * (n : ℝ)) ∧
      (∀ᶠ n : ℕ in atTop, |κ n| ≤ M) ∧
      (∀ᶠ n : ℕ in atTop, |k n - (((n : ℝ) + 1 / 2) * π + κ n / (((n : ℝ) + 1 / 2) * π))| ≤
        C₁ / (n : ℝ) ^ 2) ∧
      (∀ᶠ n : ℕ in atTop, (π / 2) * (n : ℝ) ≤ k n ∧ k n ≤ (2 * π + 1) * (n : ℝ)) := by
  have hk₀_lo : ∀ᶠ n : ℕ in atTop, π * (n : ℝ) ≤ ((n : ℝ) + 1 / 2) * π :=
    Eventually.of_forall fun n ↦ by nlinarith [Real.pi_pos]
  have hk₀_hi : ∀ᶠ n : ℕ in atTop, ((n : ℝ) + 1 / 2) * π ≤ (2 * π) * (n : ℝ) :=
    (eventually_ge_atTop 1).mono fun n hn ↦ by
      have : (1 : ℝ) ≤ n := Nat.one_le_cast.2 hn
      nlinarith [Real.pi_pos]
  have hκ_bd : ∀ᶠ n : ℕ in atTop, |κ n| ≤ M := Eventually.of_forall hκ
  have hk_as : ∀ᶠ n : ℕ in atTop,
      |k n - (((n : ℝ) + 1 / 2) * π + κ n / (((n : ℝ) + 1 / 2) * π))| ≤ C₁ / (n : ℝ) ^ 2 :=
    (eventually_ge_atTop N₁).mono hk
  exact ⟨hk₀_lo, hk₀_hi, hκ_bd, hk_as,
    eventually_eigenFreq_bounds Real.pi_pos hk₀_lo hk₀_hi hκ_bd hk_as⟩

private lemma isNodalZeroSeq_nodalZeroSeq_of_equiv {q : ℝ → ℝ} {h H : WithTop ℝ}
    {γ₀ γ₁ ξ₀ ξ₁ : ℝ} {n : ℕ} {x : Fin n → ℝ} (hx_mono : StrictMono x)
    (hx_ioo : ∀ j, x j ∈ Ioo (0 : ℝ) 1)
    (hx_eqv : ∀ y ∈ Ioo (0 : ℝ) 1,
      eigenfn q h γ₀ ξ₀ y (eigenvalSeq q h H γ₀ γ₁ ξ₀ ξ₁ n) = 0 ↔ ∃ j, x j = y) :
    IsNodalZeroSeq q h H γ₀ γ₁ ξ₀ ξ₁ n (nodalZeroSeq q h H γ₀ γ₁ ξ₀ ξ₁ n) ∧
      x = nodalZeroSeq q h H γ₀ γ₁ ξ₀ ξ₁ n := by
  have hx_nodal : IsNodalZeroSeq q h H γ₀ γ₁ ξ₀ ξ₁ n x := ⟨hx_mono, hx_ioo, hx_eqv⟩
  have heq := nodalZeroSeq_eq_of_isNodalZeroSeq hx_nodal
  exact ⟨heq ▸ hx_nodal, heq⟩

end Helpers

/-! ### Lemma 3: Exact Nodal Zero Count and Asymptotic Expansions -/

section Lemma3

/-- **Lemma 3 (Case (i), `h, H ∈ ℝ`)**: for `q ∈ C¹([0, 1])` and `ξ₀, ξ₁ ∈ [0, 1]`, eventually
`φ(·, λ_n)` has exactly `n` strictly increasing interior zeros `nodalZeroSeq ... n : Fin n → ℝ`
in `(0, 1)`, satisfying the uniform `O(n⁻³)` asymptotic expansion of Section 3. -/
theorem lemma3_caseOne {q : ℝ → ℝ} (hq : ContDiffOn ℝ 1 q (Icc 0 1))
    (h H γ₀ γ₁ : ℝ) {ξ₀ ξ₁ : ℝ} (hξ₀ : ξ₀ ∈ Icc (0 : ℝ) 1) (hξ₁ : ξ₁ ∈ Icc (0 : ℝ) 1) :
    ∃ N₀ : ℕ, ∃ C ≥ 0, ∀ n ≥ N₀,
      IsNodalZeroSeq q (h : WithTop ℝ) (H : WithTop ℝ) γ₀ γ₁ ξ₀ ξ₁ n
        (nodalZeroSeq q (h : WithTop ℝ) (H : WithTop ℝ) γ₀ γ₁ ξ₀ ξ₁ n) ∧
      ∀ j : Fin n,
        let x := nodalZeroSeq q (h : WithTop ℝ) (H : WithTop ℝ) γ₀ γ₁ ξ₀ ξ₁ n j
        |x - (((j : ℝ) + 1 / 2) / (n : ℝ) +
          ((h - H - ODE.sturmHalfInt q 1 + (-1 : ℝ) ^ n *
              (γ₁ * Real.cos ((n : ℝ) * π * ξ₁) - γ₀ * Real.cos ((n : ℝ) * π * (1 - ξ₀)))) /
              ((n : ℝ) ^ 2 * π ^ 2)) * (((j : ℝ) + 1 / 2) / (n : ℝ)) +
          (ODE.sturmHalfInt q x - h + γ₀ * Real.cos ((n : ℝ) * π * ξ₀)) /
            ((n : ℝ) ^ 2 * π ^ 2))| ≤ C / (n : ℝ) ^ 3 := by
  obtain ⟨M₀, hM₀_nn, hM₀⟩ := exists_pot_bound_Icc hq.continuousOn
  obtain ⟨N₁, C₁, _, hL1⟩ := lemma1_caseOne hq h H γ₀ γ₁ hξ₀ hξ₁
  obtain ⟨N₂, C₂, _, hL2⟩ := lemma2_caseOne_factored hq h H γ₀ γ₁ hξ₀ hξ₁
  let k : ℕ → ℝ := eigenFreq q (h : WithTop ℝ) (H : WithTop ℝ) γ₀ γ₁ ξ₀ ξ₁
  let κ : ℕ → ℝ := kappaCaseOne q h H γ₀ γ₁ ξ₀ ξ₁
  let c_n : ℕ → ℝ := fun n ↦ 1 - γ₀ * Real.sin (k n * ξ₀) / k n
  let u : ℕ → ℝ → ℝ := fun n x ↦
    (eigenfn q (h : WithTop ℝ) γ₀ ξ₀ x (eigenvalSeq q (h : WithTop ℝ) (H : WithTop ℝ)
      γ₀ γ₁ ξ₀ ξ₁ n)).re / c_n n
  let u' : ℕ → ℝ → ℝ := fun n x ↦
    (eigenfnDeriv q (h : WithTop ℝ) γ₀ ξ₀ x (eigenvalSeq q (h : WithTop ℝ) (H : WithTop ℝ)
      γ₀ γ₁ ξ₀ ξ₁ n)).re / c_n n
  let α_fn : ℕ → ℝ → ℝ := fun n x ↦ ODE.sturmHalfInt q x - h + γ₀ * Real.cos (k n * ξ₀)
  let r_fn : ℕ → ℝ → ℝ := fun n x ↦
    u n x - (Real.cos (k n * x) + (α_fn n x / k n) * Real.sin (k n * x))
  let e_fn : ℕ → ℝ → ℝ := fun n x ↦ u' n x - (-k n * Real.sin (k n * x))
  let C_bnd : ℝ := max (M₀ / 2 + |h| + |γ₀|) C₂
  have hκ_bd : ∀ᶠ n in atTop, |κ n| ≤ |ODE.sturmHalfInt q 1 + H - h| + |γ₁| + |γ₀| :=
    Eventually.of_forall (abs_kappaCaseOne_le q h H γ₀ γ₁ ξ₀ ξ₁)
  have hk_as : ∀ᶠ n in atTop, |k n - ((n : ℝ) * π + κ n / ((n : ℝ) * π))| ≤ C₁ / (n : ℝ) ^ 2 :=
    (eventually_ge_atTop N₁).mono fun n hn ↦ (hL1 n hn).2.2.2.2
  have hev_deriv : ∀ᶠ n in atTop, ∀ x ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (u n) (u' n x) (Icc 0 1) x :=
    Eventually.of_forall fun n x hx ↦
      (re_hasDerivWithinAt ((isSturmEqOn_eigenfn hq.continuousOn (h : WithTop ℝ) γ₀ ξ₀ _).1 x
        hx)).div_const (c_n n)
  obtain ⟨N_z, C_z, hC_z, hz⟩ := ODE.cosineProfile_nodalZeros (u := u) (u' := u') (α := α_fn)
    (β := fun _ _ ↦ 0) (r := r_fn) (e := e_fn) (k := k) (κ := κ) (C := C_bnd)
    hκ_bd hk_as hev_deriv
    (Eventually.of_forall fun n x _ ↦ by dsimp only [r_fn]; rw [zero_div, add_zero]; ring)
    (Eventually.of_forall fun n x _ ↦ by dsimp only [e_fn]; ring)
    (Eventually.of_forall fun n x hx ↦ by
      have hQ := sturmHalfInt_abs_le hM₀_nn hM₀ hx
      have hc : |γ₀ * Real.cos (k n * ξ₀)| ≤ |γ₀| := by
        rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
      calc |α_fn n x| ≤ |ODE.sturmHalfInt q x - h| + |γ₀ * Real.cos (k n * ξ₀)| := abs_add_le _ _
        _ ≤ (M₀ / 2 + |h|) + |γ₀| := add_le_add ((abs_sub _ _).trans (by linarith)) hc
        _ ≤ C_bnd := le_max_left _ _)
    (Eventually.of_forall fun _ _ _ ↦ by simp only [abs_zero]; positivity)
    ((eventually_ge_atTop (max 1 N₂)).mono fun n hn x hx ↦
      ((hL2 n ((le_max_right 1 _).trans hn)).2 x hx).1.trans
        (div_le_div_of_nonneg_right (le_max_right _ _) (sq_nonneg _)))
    ((eventually_ge_atTop N₂).mono fun n hn x hx ↦
      ((hL2 n hn).2 x hx).2.trans (le_max_right _ _))
  have hN_zero : ∀ᶠ n in atTop,
      IsNodalZeroSeq q (h : WithTop ℝ) (H : WithTop ℝ) γ₀ γ₁ ξ₀ ξ₁ n
        (nodalZeroSeq q (h : WithTop ℝ) (H : WithTop ℝ) γ₀ γ₁ ξ₀ ξ₁ n) ∧
      ∀ j : Fin n,
        |k n * nodalZeroSeq q (h : WithTop ℝ) (H : WithTop ℝ) γ₀ γ₁ ξ₀ ξ₁ n j -
          (((j : ℝ) + 1 / 2) * π + α_fn n (nodalZeroSeq q (h : WithTop ℝ) (H : WithTop ℝ)
            γ₀ γ₁ ξ₀ ξ₁ n j) / k n)| ≤ C_z / (n : ℝ) ^ 2 := by
    refine (eventually_ge_atTop (max N_z (max N₁ N₂))).mono fun n hn ↦ ?_
    obtain ⟨x, hx_mono, hx_ioo, hx_iff, hx_as⟩ := hz n ((le_max_left _ _).trans hn)
    have hL1n := hL1 n ((le_max_left _ _).trans ((le_max_right _ _).trans hn))
    have hc_pos : 0 < c_n n :=
      lt_of_lt_of_le (by norm_num) (hL2 n ((le_max_right _ _).trans
        ((le_max_right _ _).trans hn))).1
    obtain ⟨hnod, heq_seq⟩ := isNodalZeroSeq_nodalZeroSeq_of_equiv hx_mono hx_ioo fun y hy ↦ by
      have him : (eigenfn q (h : WithTop ℝ) γ₀ ξ₀ y (eigenvalSeq q (h : WithTop ℝ)
          (H : WithTop ℝ) γ₀ γ₁ ξ₀ ξ₁ n)).im = 0 := by
        rw [hL1n.2.1, ← Complex.ofReal_pow]
        exact eigenfn_ofReal_im hq.continuousOn _ γ₀ ξ₀ y (k n ^ 2)
      have heq0 : eigenfn q (h : WithTop ℝ) γ₀ ξ₀ y (eigenvalSeq q (h : WithTop ℝ)
          (H : WithTop ℝ) γ₀ γ₁ ξ₀ ξ₁ n) = 0 ↔ u n y = 0 := by
        dsimp only [u]
        rw [div_eq_zero_iff, or_iff_left hc_pos.ne']
        exact ⟨fun h0 ↦ by rw [h0, Complex.zero_re], fun hre ↦ Complex.ext hre him⟩
      rw [heq0]; exact hx_iff y hy
    refine ⟨hnod, fun j ↦ ?_⟩
    simpa only [← heq_seq, mul_zero, add_zero] using hx_as j
  obtain ⟨C_inv, _, hinv⟩ := inv_phase_div_k_asymp (k := k) (k₀ := fun n : ℕ ↦ (n : ℝ) * π)
    (κ := κ) (c_lo := π) (c_hi := π) (P := fun _ j ↦ ((j : ℝ) + 1 / 2) * π)
    (α := fun n j ↦ α_fn n (nodalZeroSeq q (h : WithTop ℝ) (H : WithTop ℝ) γ₀ γ₁ ξ₀ ξ₁ n j))
    (d := nodalZeroSeq q (h : WithTop ℝ) (H : WithTop ℝ) γ₀ γ₁ ξ₀ ξ₁)
    Real.pi_pos (by positivity : 0 ≤ M₀ / 2 + |h| + |γ₀|) hC_z
    (Eventually.of_forall fun n ↦ (mul_comm _ _).le)
    (Eventually.of_forall fun n ↦ (mul_comm _ _).le) hκ_bd hk_as
    (Eventually.of_forall fun n j ↦ ⟨by positivity, by
      have hj : (j : ℝ) + 1 ≤ n := by exact_mod_cast j.isLt
      nlinarith [Real.pi_pos]⟩)
    (hN_zero.mono fun n hn j ↦ by
      have hx_mem : nodalZeroSeq q (h : WithTop ℝ) (H : WithTop ℝ) γ₀ γ₁ ξ₀ ξ₁ n j ∈
          Icc (0 : ℝ) 1 := Ioo_subset_Icc_self (hn.1.2.1 j)
      have hQ := sturmHalfInt_abs_le hM₀_nn hM₀ hx_mem
      have hc : |γ₀ * Real.cos (k n * ξ₀)| ≤ |γ₀| := by
        rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
      exact (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (by linarith)) hc))
    (hN_zero.mono fun _ hn j ↦ hn.2 j)
  let M_κ : ℝ := |ODE.sturmHalfInt q 1 + H - h| + |γ₁| + |γ₀|
  let B_dif : ℝ := M_κ / π + max C₁ 0
  let C_tot : ℝ := C_inv + |γ₀| * B_dif / π ^ 2
  suffices hfin : ∀ᶠ n in atTop, _ from
    let ⟨N₀, hN₀⟩ := eventually_atTop.1 hfin; ⟨N₀, C_tot, by positivity, hN₀⟩
  filter_upwards [eventually_ge_atTop (max 1 N₁), hN_zero, hinv] with n hn ⟨hnod, _⟩ hinvn
  refine ⟨hnod, fun j ↦ ?_⟩
  have hn1 : 1 ≤ n := (le_max_left 1 _).trans hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn1
  have hL1n := hL1 n ((le_max_right 1 _).trans hn)
  have hκn : |κ n / ((n : ℝ) * π)| ≤ (M_κ / π) / (n : ℝ) := by
    rw [abs_div, abs_of_pos (mul_pos hn_pos Real.pi_pos)]
    exact (div_le_div₀ (by positivity) (abs_kappaCaseOne_le q h H γ₀ γ₁ ξ₀ ξ₁ n)
      (mul_pos hn_pos Real.pi_pos) le_rfl).trans_eq (by ring)
  have hC1n : C₁ / (n : ℝ) ^ 2 ≤ max C₁ 0 / (n : ℝ) :=
    (div_le_div_of_nonneg_right (le_max_left C₁ 0) (sq_nonneg _)).trans
      (div_le_div_of_nonneg_left (le_max_right C₁ 0) hn_pos
        (by nlinarith [show (1 : ℝ) ≤ n from Nat.one_le_cast.2 hn1]))
  have hk_dif : |k n - (n : ℝ) * π| ≤ B_dif / (n : ℝ) := by
    rw [show k n - (n : ℝ) * π =
        (k n - ((n : ℝ) * π + κ n / ((n : ℝ) * π))) + κ n / ((n : ℝ) * π) by ring]
    exact (abs_add_le _ _).trans ((add_le_add (hL1n.2.2.2.2.trans hC1n) hκn).trans_eq
      (by dsimp only [B_dif]; ring))
  have hcos_dif : |γ₀ * Real.cos (k n * ξ₀) - γ₀ * Real.cos ((n : ℝ) * π * ξ₀)| /
      ((n : ℝ) ^ 2 * π ^ 2) ≤ (|γ₀| * B_dif / π ^ 2) / (n : ℝ) ^ 3 := by
    rw [← mul_sub, abs_mul]
    have hξ₀_le : |ξ₀| ≤ 1 := abs_le.2 ⟨by linarith [hξ₀.1], hξ₀.2⟩
    have hc1 : |γ₀| * |Real.cos (k n * ξ₀) - Real.cos ((n : ℝ) * π * ξ₀)| ≤
        |γ₀| * (B_dif / (n : ℝ)) :=
      (mul_le_mul_of_nonneg_left (abs_cos_sub_cos_mul_le _ _ _) (abs_nonneg _)).trans <| by
        calc |γ₀| * (|k n - (n : ℝ) * π| * |ξ₀|) ≤ |γ₀| * ((B_dif / (n : ℝ)) * 1) := by gcongr
          _ = |γ₀| * (B_dif / (n : ℝ)) := by ring
    exact (div_le_div_of_nonneg_right hc1 (by positivity)).trans_eq (by ring)
  set x := nodalZeroSeq q (h : WithTop ℝ) (H : WithTop ℝ) γ₀ γ₁ ξ₀ ξ₁ n j
  have h1 := hinvn j
  have hP_id : ((j : ℝ) + 1 / 2) * π / ((n : ℝ) * π) = ((j : ℝ) + 1 / 2) / (n : ℝ) := by
    field_simp [Real.pi_ne_zero]
  have hκ_id : -κ n = h - H - ODE.sturmHalfInt q 1 + (-1 : ℝ) ^ n *
      (γ₁ * Real.cos ((n : ℝ) * π * ξ₁) - γ₀ * Real.cos ((n : ℝ) * π * (1 - ξ₀))) := by
    dsimp only [κ]; rw [kappaCaseOne_def]; ring
  rw [hP_id, show ((n : ℝ) * π) ^ 2 = (n : ℝ) ^ 2 * π ^ 2 by ring] at h1
  have hsplit :
      x - (((j : ℝ) + 1 / 2) / (n : ℝ) +
        ((h - H - ODE.sturmHalfInt q 1 + (-1 : ℝ) ^ n *
            (γ₁ * Real.cos ((n : ℝ) * π * ξ₁) - γ₀ * Real.cos ((n : ℝ) * π * (1 - ξ₀)))) /
            ((n : ℝ) ^ 2 * π ^ 2)) * (((j : ℝ) + 1 / 2) / (n : ℝ)) +
        (ODE.sturmHalfInt q x - h + γ₀ * Real.cos ((n : ℝ) * π * ξ₀)) /
          ((n : ℝ) ^ 2 * π ^ 2)) =
      (x - (((j : ℝ) + 1 / 2) / (n : ℝ) -
        (κ n / ((n : ℝ) ^ 2 * π ^ 2)) * (((j : ℝ) + 1 / 2) / (n : ℝ)) +
        α_fn n x / ((n : ℝ) ^ 2 * π ^ 2))) +
      (γ₀ * Real.cos (k n * ξ₀) - γ₀ * Real.cos ((n : ℝ) * π * ξ₀)) /
        ((n : ℝ) ^ 2 * π ^ 2) := by
    dsimp only [α_fn]; rw [← hκ_id]; ring
  dsimp only
  rw [hsplit]
  calc |(_ + _)| ≤ |x - _| + |(γ₀ * Real.cos (k n * ξ₀) - γ₀ * Real.cos ((n : ℝ) * π * ξ₀)) /
        ((n : ℝ) ^ 2 * π ^ 2)| := abs_add_le _ _
    _ ≤ C_inv / (n : ℝ) ^ 3 + (|γ₀| * B_dif / π ^ 2) / (n : ℝ) ^ 3 := by
        gcongr; rwa [abs_div, abs_of_pos (by positivity : 0 < (n : ℝ) ^ 2 * π ^ 2)]
    _ = C_tot / (n : ℝ) ^ 3 := by dsimp only [C_tot]; ring

/-- **Lemma 3 (Case (ii), `h = ∞`, `H ∈ ℝ`)**: for `q ∈ C¹([0, 1])` and `ξ₁ ∈ [0, 1]`, eventually
`φ(·, λ_n)` has exactly `n` strictly increasing interior zeros `nodalZeroSeq ... n : Fin n → ℝ`
in `(0, 1)`, satisfying the uniform `O(n⁻³)` asymptotic expansion of Section 3. -/
theorem lemma3_caseTwo {q : ℝ → ℝ} (hq : ContDiffOn ℝ 1 q (Icc 0 1))
    (H γ₀ γ₁ ξ₀ : ℝ) {ξ₁ : ℝ} (hξ₁ : ξ₁ ∈ Icc (0 : ℝ) 1) :
    ∃ N₀ : ℕ, ∃ C ≥ 0, ∀ n ≥ N₀,
      IsNodalZeroSeq q ⊤ (H : WithTop ℝ) γ₀ γ₁ ξ₀ ξ₁ n
        (nodalZeroSeq q ⊤ (H : WithTop ℝ) γ₀ γ₁ ξ₀ ξ₁ n) ∧
      ∀ j : Fin n,
        let x := nodalZeroSeq q ⊤ (H : WithTop ℝ) γ₀ γ₁ ξ₀ ξ₁ n j
        |x - (((j : ℝ) + 1) / ((n : ℝ) + 1 / 2) -
          ((H + ODE.sturmHalfInt q 1 -
              (-1 : ℝ) ^ n * γ₁ * Real.sin (((n : ℝ) + 1 / 2) * π * ξ₁)) /
              (((n : ℝ) + 1 / 2) ^ 2 * π ^ 2)) * (((j : ℝ) + 1) / ((n : ℝ) + 1 / 2)) +
          ODE.sturmHalfInt q x / (((n : ℝ) + 1 / 2) ^ 2 * π ^ 2))| ≤ C / (n : ℝ) ^ 3 := by
  obtain ⟨M₀, hM₀_nn, hM₀⟩ := exists_pot_bound_Icc hq.continuousOn
  obtain ⟨N₁, C₁, _, hL1⟩ := lemma1_caseTwo hq H γ₀ γ₁ ξ₀ hξ₁
  obtain ⟨N₂, K₁, _, K₂, _, hL2⟩ := lemma2_caseTwo_neg hq H γ₀ γ₁ ξ₀ hξ₁
  let k : ℕ → ℝ := eigenFreq q ⊤ (H : WithTop ℝ) γ₀ γ₁ ξ₀ ξ₁
  let κ : ℕ → ℝ := kappaCaseTwo q H γ₁ ξ₁
  let k₀ : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1 / 2) * π
  obtain ⟨hk₀_lo, hk₀_hi, hκ_bd, hk_as, hk_bd⟩ := half_int_freq_bounds (k := k) (κ := κ)
    (abs_kappaCaseTwo_le q H γ₁ ξ₁) (fun n hn ↦ (hL1 n hn).2.2.2.2)
  let u : ℕ → ℝ → ℝ := fun n x ↦
    -(eigenfn q ⊤ γ₀ ξ₀ x (eigenvalSeq q ⊤ (H : WithTop ℝ) γ₀ γ₁ ξ₀ ξ₁ n)).re
  let u' : ℕ → ℝ → ℝ := fun n x ↦
    -(eigenfnDeriv q ⊤ γ₀ ξ₀ x (eigenvalSeq q ⊤ (H : WithTop ℝ) γ₀ γ₁ ξ₀ ξ₁ n)).re
  let α_fn : ℕ → ℝ → ℝ := fun _ x ↦ ODE.sturmHalfInt q x
  let r_fn : ℕ → ℝ → ℝ := fun n x ↦
    k n * u n x - (Real.sin (k n * x) - (α_fn n x / k n) * Real.cos (k n * x))
  let e_fn : ℕ → ℝ → ℝ := fun n x ↦ k n * u' n x - k n * Real.cos (k n * x)
  let C_bnd : ℝ := max (M₀ / 2) (max ((2 * π + 1) * K₁) ((2 * π + 1) * K₂))
  have hre_bnd : ∀ᶠ n in atTop, ∀ x ∈ Icc (0 : ℝ) 1,
      |r_fn n x| ≤ C_bnd / (n : ℝ) ^ 2 ∧ |e_fn n x| ≤ C_bnd := by
    filter_upwards [eventually_ge_atTop (max 1 (max N₁ N₂)), hk_bd] with n hn ⟨_, hk_le⟩ x hx
    have hn1 : 1 ≤ n := (le_max_left 1 _).trans hn
    have hL1n := hL1 n ((le_max_left _ _).trans ((le_max_right _ _).trans hn))
    have hL2n := hL2 n ((le_max_right _ _).trans ((le_max_right _ _).trans hn)) x hx
    have hvim : (-eigenfn q ⊤ γ₀ ξ₀ x (eigenvalSeq q ⊤ (H : WithTop ℝ) γ₀ γ₁ ξ₀ ξ₁ n)).im = 0 := by
      rw [Complex.neg_im, hL1n.2.1, ← Complex.ofReal_pow,
        eigenfn_ofReal_im hq.continuousOn ⊤ γ₀ ξ₀ x (k n ^ 2), neg_zero]
    have hv'im : (-eigenfnDeriv q ⊤ γ₀ ξ₀ x
        (eigenvalSeq q ⊤ (H : WithTop ℝ) γ₀ γ₁ ξ₀ ξ₁ n)).im = 0 := by
      rw [Complex.neg_im, hL1n.2.1, ← Complex.ofReal_pow,
        eigenfnDeriv_ofReal_im hq.continuousOn ⊤ γ₀ ξ₀ x (k n ^ 2), neg_zero]
    have hv_eq : -eigenfn q ⊤ γ₀ ξ₀ x (eigenvalSeq q ⊤ (H : WithTop ℝ) γ₀ γ₁ ξ₀ ξ₁ n) -
        (Complex.sin ((k n : ℂ) * x) / (k n : ℂ) + ((-ODE.sturmHalfInt q x : ℝ) : ℂ) *
          Complex.cos ((k n : ℂ) * x) / (k n : ℂ) ^ 2) =
        -eigenfn q ⊤ γ₀ ξ₀ x (eigenvalSeq q ⊤ (H : WithTop ℝ) γ₀ γ₁ ξ₀ ξ₁ n) -
          (Complex.sin ((k n : ℂ) * x) / (k n : ℂ) - (ODE.sturmHalfInt q x : ℂ) *
            Complex.cos ((k n : ℂ) * x) / (k n : ℂ) ^ 2) := by push_cast; ring
    have hscaled := complex_inv_k_to_real_mul_k (a := -ODE.sturmHalfInt q x) (t := x)
      hn1 hL1n.1 hk_le hvim hv'im (hv_eq ▸ hL2n.1) hL2n.2
    refine ⟨?_, ?_⟩
    · have hid : r_fn n x =
          k n * (-eigenfn q ⊤ γ₀ ξ₀ x (eigenvalSeq q ⊤ (H : WithTop ℝ) γ₀ γ₁ ξ₀ ξ₁ n)).re -
            (Real.sin (k n * x) + (-ODE.sturmHalfInt q x / k n) * Real.cos (k n * x)) := by
        dsimp only [r_fn, u, α_fn]; rw [Complex.neg_re]; ring
      rw [hid]
      exact hscaled.1.trans (div_le_div_of_nonneg_right
        ((le_max_left _ _).trans (le_max_right _ _)) (sq_nonneg _))
    · have hid : e_fn n x = k n * (-eigenfnDeriv q ⊤ γ₀ ξ₀ x
          (eigenvalSeq q ⊤ (H : WithTop ℝ) γ₀ γ₁ ξ₀ ξ₁ n)).re - k n * Real.cos (k n * x) := by
        dsimp only [e_fn, u']; rw [Complex.neg_re]
      rw [hid]
      exact hscaled.2.trans ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨N_z, C_z, hC_z, hz⟩ := ODE.sineProfile_nodalZeros (u := u) (u' := u') (α := α_fn)
    (r := r_fn) (e := e_fn) (k := k) (κ := κ) (C := C_bnd) hκ_bd hk_as
    (Eventually.of_forall fun n x hx ↦
      neg_re_hasDerivWithinAt ((isSturmEqOn_eigenfn hq.continuousOn ⊤ γ₀ ξ₀ _).1 x hx))
    (Eventually.of_forall fun n ↦ by simp [u, eigenfn_top, ODE.sturmSin_zero])
    (Eventually.of_forall fun n x _ ↦ by dsimp only [r_fn]; ring)
    (Eventually.of_forall fun n x _ ↦ by dsimp only [e_fn]; ring)
    (Eventually.of_forall fun _ x hx ↦
      (sturmHalfInt_abs_le hM₀_nn hM₀ hx).trans (le_max_left _ _))
    (hre_bnd.mono fun _ hn x hx ↦ (hn x hx).1) (hre_bnd.mono fun _ hn x hx ↦ (hn x hx).2)
  have hN_zero : ∀ᶠ n in atTop,
      IsNodalZeroSeq q ⊤ (H : WithTop ℝ) γ₀ γ₁ ξ₀ ξ₁ n
        (nodalZeroSeq q ⊤ (H : WithTop ℝ) γ₀ γ₁ ξ₀ ξ₁ n) ∧
      ∀ j : Fin n,
        |k n * nodalZeroSeq q ⊤ (H : WithTop ℝ) γ₀ γ₁ ξ₀ ξ₁ n j -
          ((((j : ℕ) + 1 : ℕ) : ℝ) * π + α_fn n (nodalZeroSeq q ⊤ (H : WithTop ℝ)
            γ₀ γ₁ ξ₀ ξ₁ n j) / k n)| ≤ C_z / (n : ℝ) ^ 2 := by
    refine (eventually_ge_atTop (max N_z N₁)).mono fun n hn ↦ ?_
    obtain ⟨x, hx_mono, hx_ioo, hx_iff, hx_as⟩ := hz n ((le_max_left _ _).trans hn)
    have hL1n := hL1 n ((le_max_right _ _).trans hn)
    obtain ⟨hnod, heq_seq⟩ := isNodalZeroSeq_nodalZeroSeq_of_equiv hx_mono hx_ioo fun y hy ↦ by
      have him : (eigenfn q ⊤ γ₀ ξ₀ y (eigenvalSeq q ⊤ (H : WithTop ℝ) γ₀ γ₁ ξ₀ ξ₁ n)).im = 0 := by
        rw [hL1n.2.1, ← Complex.ofReal_pow]
        exact eigenfn_ofReal_im hq.continuousOn ⊤ γ₀ ξ₀ y (k n ^ 2)
      have heq0 : eigenfn q ⊤ γ₀ ξ₀ y (eigenvalSeq q ⊤ (H : WithTop ℝ) γ₀ γ₁ ξ₀ ξ₁ n) = 0 ↔
          u n y = 0 := by
        dsimp only [u]
        exact ⟨fun h0 ↦ by rw [h0, Complex.zero_re, neg_zero],
          fun hre ↦ Complex.ext (neg_eq_zero.1 hre) him⟩
      rw [heq0]; exact hx_iff y hy
    refine ⟨hnod, fun j ↦ ?_⟩
    simpa only [← heq_seq] using hx_as j
  obtain ⟨C_inv, hC_inv, hinv⟩ := inv_phase_div_k_asymp (k := k) (k₀ := k₀) (κ := κ)
    (c_lo := π) (c_hi := 2 * π) (P := fun _ j ↦ (((j : ℕ) + 1 : ℕ) : ℝ) * π)
    (α := fun n j ↦ α_fn n (nodalZeroSeq q ⊤ (H : WithTop ℝ) γ₀ γ₁ ξ₀ ξ₁ n j))
    (d := nodalZeroSeq q ⊤ (H : WithTop ℝ) γ₀ γ₁ ξ₀ ξ₁)
    Real.pi_pos (by positivity : 0 ≤ M₀ / 2) hC_z hk₀_lo hk₀_hi hκ_bd hk_as
    (Eventually.of_forall fun n j ↦ ⟨by positivity, by
      have hj : ((j : ℕ) + 1 : ℝ) ≤ n := by exact_mod_cast j.isLt
      dsimp only [k₀]; push_cast; nlinarith [Real.pi_pos]⟩)
    (hN_zero.mono fun _ hn j ↦
      sturmHalfInt_abs_le hM₀_nn hM₀ (Ioo_subset_Icc_self (hn.1.2.1 j)))
    (hN_zero.mono fun _ hn j ↦ hn.2 j)
  suffices hfin : ∀ᶠ n in atTop, _ from
    let ⟨N₀, hN₀⟩ := eventually_atTop.1 hfin; ⟨N₀, C_inv, hC_inv, hN₀⟩
  filter_upwards [hN_zero, hinv] with n ⟨hnod, _⟩ hinvn
  refine ⟨hnod, fun j ↦ ?_⟩
  have h1 := hinvn j
  have hP_id : (((j : ℕ) + 1 : ℕ) : ℝ) * π / k₀ n = ((j : ℝ) + 1) / ((n : ℝ) + 1 / 2) := by
    dsimp only [k₀]; push_cast; field_simp [Real.pi_ne_zero]
  rw [hP_id, show (k₀ n) ^ 2 = ((n : ℝ) + 1 / 2) ^ 2 * π ^ 2 by dsimp only [k₀]; ring] at h1
  simpa only [κ, kappaCaseTwo_def, α_fn, sub_eq_add_neg, neg_mul] using h1

/-- **Lemma 3 (Case (iii), `h ∈ ℝ`, `H = ∞`)**: for `q ∈ C¹([0, 1])` and `ξ₀ ∈ [0, 1]`, eventually
`φ(·, λ_n)` has exactly `n` strictly increasing interior zeros `nodalZeroSeq ... n : Fin n → ℝ`
in `(0, 1)`, satisfying the uniform `O(n⁻³)` asymptotic expansion of Section 3. -/
theorem lemma3_caseThree {q : ℝ → ℝ} (hq : ContDiffOn ℝ 1 q (Icc 0 1))
    (h γ₀ γ₁ : ℝ) {ξ₀ : ℝ} (hξ₀ : ξ₀ ∈ Icc (0 : ℝ) 1) (ξ₁ : ℝ) :
    ∃ N₀ : ℕ, ∃ C ≥ 0, ∀ n ≥ N₀,
      IsNodalZeroSeq q (h : WithTop ℝ) ⊤ γ₀ γ₁ ξ₀ ξ₁ n
        (nodalZeroSeq q (h : WithTop ℝ) ⊤ γ₀ γ₁ ξ₀ ξ₁ n) ∧
      ∀ j : Fin n,
        let x := nodalZeroSeq q (h : WithTop ℝ) ⊤ γ₀ γ₁ ξ₀ ξ₁ n j
        |x - (((j : ℝ) + 1 / 2) / ((n : ℝ) + 1 / 2) +
          ((h - ODE.sturmHalfInt q 1 - γ₀ * Real.cos (((n : ℝ) + 1 / 2) * π * ξ₀)) /
              (((n : ℝ) + 1 / 2) ^ 2 * π ^ 2)) * (((j : ℝ) + 1 / 2) / ((n : ℝ) + 1 / 2)) +
          (ODE.sturmHalfInt q x - h + γ₀ * Real.cos (((n : ℝ) + 1 / 2) * π * ξ₀)) /
            (((n : ℝ) + 1 / 2) ^ 2 * π ^ 2))| ≤ C / (n : ℝ) ^ 3 := by
  obtain ⟨M₀, hM₀_nn, hM₀⟩ := exists_pot_bound_Icc hq.continuousOn
  obtain ⟨N₁, C₁, _, hL1⟩ := lemma1_caseThree hq h γ₀ γ₁ hξ₀ ξ₁
  obtain ⟨N₂, K₁, _, K₂, _, hL2⟩ := lemma2_caseThree_reflected hq h γ₀ γ₁ hξ₀ ξ₁
  let k : ℕ → ℝ := eigenFreq q (h : WithTop ℝ) ⊤ γ₀ γ₁ ξ₀ ξ₁
  let κ : ℕ → ℝ := kappaCaseThree q h γ₀ ξ₀
  let k₀ : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1 / 2) * π
  obtain ⟨hk₀_lo, hk₀_hi, hκ_bd, hk_as, hk_bd⟩ := half_int_freq_bounds (k := k) (κ := κ)
    (abs_kappaCaseThree_le q h γ₀ ξ₀) (fun n hn ↦ (hL1 n hn).2.2.2.2)
  let u : ℕ → ℝ → ℝ := fun n x ↦
    (ODE.sturmSin (reflectedPot q) (1 - x)
      (eigenvalSeq q (h : WithTop ℝ) ⊤ γ₀ γ₁ ξ₀ ξ₁ n)).re
  let u' : ℕ → ℝ → ℝ := fun n x ↦
    -(ODE.sturmSinDeriv (reflectedPot q) (1 - x)
      (eigenvalSeq q (h : WithTop ℝ) ⊤ γ₀ γ₁ ξ₀ ξ₁ n)).re
  let α_fn : ℕ → ℝ → ℝ := fun _ x ↦ ODE.sturmHalfInt q x - ODE.sturmHalfInt q 1
  let r_fn : ℕ → ℝ → ℝ := fun n x ↦
    k n * u n x - (Real.sin (k n * (1 - x)) + (α_fn n x / k n) * Real.cos (k n * (1 - x)))
  let e_fn : ℕ → ℝ → ℝ := fun n x ↦ k n * u' n x - (-k n * Real.cos (k n * (1 - x)))
  let C_bnd : ℝ := max M₀ (max ((2 * π + 1) * K₁) ((2 * π + 1) * K₂))
  have hmaps : MapsTo (fun t : ℝ ↦ 1 - t) (Icc 0 1) (Icc 0 1) :=
    fun t ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hsub_deriv : ∀ t : ℝ, HasDerivWithinAt (fun s : ℝ ↦ 1 - s) (-1) (Icc 0 1) t := fun t ↦
    ((hasDerivWithinAt_const t (Icc 0 1) (1 : ℝ)).sub (hasDerivWithinAt_id t (Icc 0 1))).congr_deriv
      (by ring)
  have hev_deriv : ∀ᶠ n in atTop, ∀ x ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (u n) (u' n x) (Icc 0 1) x := by
    refine Eventually.of_forall fun n x _ ↦ ?_
    have hS_der := ODE.hasDerivWithinAt_sturmSin (continuousOn_reflectedPot hq.continuousOn)
      (1 - x) (eigenvalSeq q (h : WithTop ℝ) ⊤ γ₀ γ₁ ξ₀ ξ₁ n)
    exact (re_hasDerivWithinAt (hS_der.scomp x (hsub_deriv x) hmaps)).congr_deriv
      (by dsimp only [u']; simp)
  have hre_bnd : ∀ᶠ n in atTop, ∀ x ∈ Icc (0 : ℝ) 1,
      |r_fn n x| ≤ C_bnd / (n : ℝ) ^ 2 ∧ |e_fn n x| ≤ C_bnd := by
    filter_upwards [eventually_ge_atTop (max 1 (max N₁ N₂)), hk_bd] with n hn ⟨_, hk_le⟩ x hx
    have hn1 : 1 ≤ n := (le_max_left 1 _).trans hn
    have hL1n := hL1 n ((le_max_left _ _).trans ((le_max_right _ _).trans hn))
    have hL2n := (hL2 n ((le_max_right _ _).trans ((le_max_right _ _).trans hn))).2 x hx
    have hvim : (ODE.sturmSin (reflectedPot q) (1 - x)
        (eigenvalSeq q (h : WithTop ℝ) ⊤ γ₀ γ₁ ξ₀ ξ₁ n)).im = 0 := by
      rw [hL1n.2.1, ← Complex.ofReal_pow]
      exact ODE.sturmSin_ofReal_im (continuousOn_reflectedPot hq.continuousOn) (1 - x) (k n ^ 2)
    have hv'im : (ODE.sturmSinDeriv (reflectedPot q) (1 - x)
        (eigenvalSeq q (h : WithTop ℝ) ⊤ γ₀ γ₁ ξ₀ ξ₁ n)).im = 0 := by
      rw [hL1n.2.1, ← Complex.ofReal_pow]
      exact ODE.sturmSinDeriv_ofReal_im (continuousOn_reflectedPot hq.continuousOn) (1 - x)
        (k n ^ 2)
    have hscaled := complex_inv_k_to_real_mul_k (a := ODE.sturmHalfInt q x - ODE.sturmHalfInt q 1)
      (t := 1 - x) hn1 hL1n.1 hk_le hvim hv'im
      (by simpa only [Complex.ofReal_sub, Complex.ofReal_one] using hL2n.2.2.1)
      (by simpa only [Complex.ofReal_sub, Complex.ofReal_one] using hL2n.2.2.2)
    refine ⟨?_, ?_⟩
    · exact hscaled.1.trans (div_le_div_of_nonneg_right
        ((le_max_left _ _).trans (le_max_right _ _)) (sq_nonneg _))
    · have hid : e_fn n x = -(k n * (ODE.sturmSinDeriv (reflectedPot q) (1 - x)
          (eigenvalSeq q (h : WithTop ℝ) ⊤ γ₀ γ₁ ξ₀ ξ₁ n)).re -
          k n * Real.cos (k n * (1 - x))) := by
        dsimp only [e_fn, u']; ring
      rw [hid, abs_neg]
      exact hscaled.2.trans ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨N_z, C_z, hC_z, hz⟩ := ODE.reflectedSineProfile_nodalZeros (u := u) (u' := u')
    (α := α_fn) (r := r_fn) (e := e_fn) (k := k) (κ := κ) (C := C_bnd) hκ_bd hk_as hev_deriv
    (Eventually.of_forall fun n ↦ by simp [u, ODE.sturmSin_zero])
    (Eventually.of_forall fun n x _ ↦ by dsimp only [r_fn]; ring)
    (Eventually.of_forall fun n x _ ↦ by dsimp only [e_fn]; ring)
    (Eventually.of_forall fun _ x hx ↦ by
      have hQ1 := sturmHalfInt_abs_le hM₀_nn hM₀ hx
      have hQ2 := sturmHalfInt_abs_le hM₀_nn hM₀ ⟨zero_le_one, le_rfl⟩
      calc |α_fn 0 x| ≤ |ODE.sturmHalfInt q x| + |ODE.sturmHalfInt q 1| := abs_sub _ _
        _ ≤ M₀ / 2 + M₀ / 2 := add_le_add hQ1 hQ2
        _ = M₀ := add_halves M₀
        _ ≤ C_bnd := le_max_left _ _)
    (hre_bnd.mono fun _ hn x hx ↦ (hn x hx).1) (hre_bnd.mono fun _ hn x hx ↦ (hn x hx).2)
  have hN_zero : ∀ᶠ n in atTop,
      IsNodalZeroSeq q (h : WithTop ℝ) ⊤ γ₀ γ₁ ξ₀ ξ₁ n
        (nodalZeroSeq q (h : WithTop ℝ) ⊤ γ₀ γ₁ ξ₀ ξ₁ n) ∧
      ∀ j : Fin n,
        |k n * (1 - nodalZeroSeq q (h : WithTop ℝ) ⊤ γ₀ γ₁ ξ₀ ξ₁ n j) -
          (((n - (j : ℕ) : ℕ) : ℝ) * π + (ODE.sturmHalfInt q 1 -
            ODE.sturmHalfInt q (nodalZeroSeq q (h : WithTop ℝ) ⊤ γ₀ γ₁ ξ₀ ξ₁ n j)) / k n)| ≤
          C_z / (n : ℝ) ^ 2 := by
    refine (eventually_ge_atTop (max 1 (max N_z (max N₁ N₂)))).mono fun n hn ↦ ?_
    have hn1 : 1 ≤ n := (le_max_left 1 _).trans hn
    obtain ⟨x, hx_mono, hx_ioo, hx_iff, hx_as⟩ :=
      hz n ((le_max_left _ _).trans ((le_max_right 1 _).trans hn))
    have hL1n := hL1 n ((le_max_left _ _).trans ((le_max_right _ _).trans
      ((le_max_right 1 _).trans hn)))
    have hL2n := hL2 n ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right 1 _).trans hn)))
    have hder_ne : -eigenfnDeriv q (h : WithTop ℝ) γ₀ ξ₀ 1
        (eigenvalSeq q (h : WithTop ℝ) ⊤ γ₀ γ₁ ξ₀ ξ₁ n) ≠ 0 := by
      intro h0
      have hre0 : (eigenfnDeriv q (h : WithTop ℝ) γ₀ ξ₀ 1
          (eigenvalSeq q (h : WithTop ℝ) ⊤ γ₀ γ₁ ξ₀ ξ₁ n)).re = 0 := by
        simpa using congrArg (fun z : ℂ ↦ (-z).re) h0
      have h1 : (n : ℝ) ≤ 0 := by simpa [hre0] using hL2n.1
      have hpos : (1 : ℝ) ≤ n := Nat.one_le_cast.2 hn1
      linarith
    obtain ⟨hnod, heq_seq⟩ := isNodalZeroSeq_nodalZeroSeq_of_equiv hx_mono hx_ioo fun y hy ↦ by
      have hrep := (hL2n.2 y (Ioo_subset_Icc_self hy)).1
      have him : (ODE.sturmSin (reflectedPot q) (1 - y)
          (eigenvalSeq q (h : WithTop ℝ) ⊤ γ₀ γ₁ ξ₀ ξ₁ n)).im = 0 := by
        rw [hL1n.2.1, ← Complex.ofReal_pow]
        exact ODE.sturmSin_ofReal_im (continuousOn_reflectedPot hq.continuousOn) (1 - y) (k n ^ 2)
      have heq0 : eigenfn q (h : WithTop ℝ) γ₀ ξ₀ y
          (eigenvalSeq q (h : WithTop ℝ) ⊤ γ₀ γ₁ ξ₀ ξ₁ n) = 0 ↔ u n y = 0 := by
        rw [hrep, mul_eq_zero, or_iff_right hder_ne]
        exact ⟨fun h0 ↦ by dsimp only [u]; rw [h0, Complex.zero_re],
          fun hre ↦ Complex.ext hre him⟩
      rw [heq0]; exact hx_iff y hy
    refine ⟨hnod, fun j ↦ ?_⟩
    have hxj := hx_as j
    rw [heq_seq] at hxj
    simpa only [show k n * (1 - nodalZeroSeq q (h : WithTop ℝ) ⊤ γ₀ γ₁ ξ₀ ξ₁ n j) -
        (((n - (j : ℕ) : ℕ) : ℝ) * π + (ODE.sturmHalfInt q 1 -
          ODE.sturmHalfInt q (nodalZeroSeq q (h : WithTop ℝ) ⊤ γ₀ γ₁ ξ₀ ξ₁ n j)) / k n) =
        k n * (1 - nodalZeroSeq q (h : WithTop ℝ) ⊤ γ₀ γ₁ ξ₀ ξ₁ n j) -
          (((n - (j : ℕ) : ℕ) : ℝ) * π -
            α_fn n (nodalZeroSeq q (h : WithTop ℝ) ⊤ γ₀ γ₁ ξ₀ ξ₁ n j) / k n) by
      dsimp only [α_fn]; ring] using hxj
  obtain ⟨C_inv, hC_inv, hinv⟩ := inv_phase_div_k_asymp (k := k) (k₀ := k₀) (κ := κ)
    (c_lo := π) (c_hi := 2 * π) (P := fun n j ↦ ((n - (j : ℕ) : ℕ) : ℝ) * π)
    (α := fun n j ↦ ODE.sturmHalfInt q 1 -
      ODE.sturmHalfInt q (nodalZeroSeq q (h : WithTop ℝ) ⊤ γ₀ γ₁ ξ₀ ξ₁ n j))
    (d := fun n j ↦ 1 - nodalZeroSeq q (h : WithTop ℝ) ⊤ γ₀ γ₁ ξ₀ ξ₁ n j)
    Real.pi_pos (by positivity : 0 ≤ M₀) hC_z hk₀_lo hk₀_hi hκ_bd hk_as
    (Eventually.of_forall fun n j ↦ ⟨by positivity, by
      have hn_le : ((n - (j : ℕ) : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n j
      dsimp only [k₀]; nlinarith [Real.pi_pos]⟩)
    (hN_zero.mono fun _ hn j ↦ by
      have hx_mem := Ioo_subset_Icc_self (hn.1.2.1 j)
      have hQ1 := sturmHalfInt_abs_le hM₀_nn hM₀ ⟨zero_le_one, le_rfl⟩
      have hQx := sturmHalfInt_abs_le hM₀_nn hM₀ hx_mem
      exact (abs_sub _ _).trans (by linarith))
    (hN_zero.mono fun _ hn j ↦ hn.2 j)
  suffices hfin : ∀ᶠ n in atTop, _ from
    let ⟨N₀, hN₀⟩ := eventually_atTop.1 hfin; ⟨N₀, C_inv, hC_inv, hN₀⟩
  filter_upwards [hN_zero, hinv] with n ⟨hnod, _⟩ hinvn
  refine ⟨hnod, fun j ↦ ?_⟩
  have h1 := hinvn j
  have hn_cast : ((n - (j : ℕ) : ℕ) : ℝ) = (n : ℝ) - (j : ℝ) := by
    exact_mod_cast (Nat.cast_sub j.isLt.le : ((n - (j : ℕ) : ℕ) : ℝ) = (n : ℝ) - (j : ℝ))
  have hP_id :
      ((n - (j : ℕ) : ℕ) : ℝ) * π / k₀ n = 1 - ((j : ℝ) + 1 / 2) / ((n : ℝ) + 1 / 2) := by
    dsimp only [k₀]; rw [hn_cast]; field_simp [Real.pi_ne_zero]; ring
  dsimp only [κ] at h1
  rw [hP_id, show (k₀ n) ^ 2 = ((n : ℝ) + 1 / 2) ^ 2 * π ^ 2 by dsimp only [k₀]; ring,
    kappaCaseThree_def q h γ₀ ξ₀ n] at h1
  dsimp only
  rw [← abs_neg]
  simpa only [show (1 - nodalZeroSeq q (h : WithTop ℝ) ⊤ γ₀ γ₁ ξ₀ ξ₁ n j) -
      ((1 - ((j : ℝ) + 1 / 2) / ((n : ℝ) + 1 / 2)) -
        ((ODE.sturmHalfInt q 1 - h + γ₀ * Real.cos (((n : ℝ) + 1 / 2) * π * ξ₀)) /
          (((n : ℝ) + 1 / 2) ^ 2 * π ^ 2)) * (1 - ((j : ℝ) + 1 / 2) / ((n : ℝ) + 1 / 2)) +
        (ODE.sturmHalfInt q 1 - ODE.sturmHalfInt q
          (nodalZeroSeq q (h : WithTop ℝ) ⊤ γ₀ γ₁ ξ₀ ξ₁ n j)) /
          (((n : ℝ) + 1 / 2) ^ 2 * π ^ 2)) =
      -(nodalZeroSeq q (h : WithTop ℝ) ⊤ γ₀ γ₁ ξ₀ ξ₁ n j -
        (((j : ℝ) + 1 / 2) / ((n : ℝ) + 1 / 2) +
        ((h - ODE.sturmHalfInt q 1 - γ₀ * Real.cos (((n : ℝ) + 1 / 2) * π * ξ₀)) /
            (((n : ℝ) + 1 / 2) ^ 2 * π ^ 2)) * (((j : ℝ) + 1 / 2) / ((n : ℝ) + 1 / 2)) +
        (ODE.sturmHalfInt q (nodalZeroSeq q (h : WithTop ℝ) ⊤ γ₀ γ₁ ξ₀ ξ₁ n j) - h +
          γ₀ * Real.cos (((n : ℝ) + 1 / 2) * π * ξ₀)) /
          (((n : ℝ) + 1 / 2) ^ 2 * π ^ 2))) by ring] using h1

/-- Unified eventual satisfaction of `IsNodalZeroSeq` for any boundary case `h ≠ ⊤ ∨ H ≠ ⊤`. -/
theorem eventually_isNodalZeroSeq {q : ℝ → ℝ} (hq : ContDiffOn ℝ 1 q (Icc 0 1))
    (h H : WithTop ℝ) (hCase : h ≠ ⊤ ∨ H ≠ ⊤) (γ₀ γ₁ : ℝ)
    {ξ₀ ξ₁ : ℝ} (hξ₀ : ξ₀ ∈ Icc (0 : ℝ) 1) (hξ₁ : ξ₁ ∈ Icc (0 : ℝ) 1) :
    ∀ᶠ n : ℕ in atTop,
      IsNodalZeroSeq q h H γ₀ γ₁ ξ₀ ξ₁ n (nodalZeroSeq q h H γ₀ γ₁ ξ₀ ξ₁ n) := by
  induction h using WithTop.recTopCoe with
  | top =>
    induction H using WithTop.recTopCoe with
    | top => exact absurd hCase (by simp)
    | coe H₀ =>
      obtain ⟨N₀, _, _, hres⟩ := lemma3_caseTwo hq H₀ γ₀ γ₁ ξ₀ hξ₁
      exact (eventually_ge_atTop N₀).mono fun n hn ↦ (hres n hn).1
  | coe h₀ =>
    induction H using WithTop.recTopCoe with
    | top =>
      obtain ⟨N₀, _, _, hres⟩ := lemma3_caseThree hq h₀ γ₀ γ₁ hξ₀ ξ₁
      exact (eventually_ge_atTop N₀).mono fun n hn ↦ (hres n hn).1
    | coe H₀ =>
      obtain ⟨N₀, _, _, hres⟩ := lemma3_caseOne hq h₀ H₀ γ₀ γ₁ hξ₀ hξ₁
      exact (eventually_ge_atTop N₀).mono fun n hn ↦ (hres n hn).1

end Lemma3

end Papers.arxiv_2202_03336
