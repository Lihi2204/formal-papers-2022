module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renat Gontsov, Irina Goryuchkina, Alberto
   Lastra, "Small divisors in the problem of the convergence of generalized power series
   solutions of $q$-difference equations", arXiv:2209.09365, https://arxiv.org/abs/2209.09365.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_09365.Defs
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Splits

/-!
# Small-Divisor Estimates and Siegel Chain Bounds

This module formalizes the multiplicative small-divisor estimates and Siegel-type chain bounds
for generalized power series solutions of $q$-difference equations:

- Lower bounds for $|e^z - 1|$ near and away from $2\pi i \mathbb{Z}$.
- Lemma 1 (`lemma_l0_root`, `lemma_l0_self`, `lemma_l0`): multiplicative small-divisor bounds
  `SmallDiv1`, `SmallDiv2`, and `SmallDiv3` from the Diophantine condition `DiophantineCond`.
- Lemma 3 (`lemma_l1`, `lemma_l1_uniform`) and Remark 1 (`remark1_l0`, `remark1_l1`): pairwise
  small-divisor bounds `PairEstimate` for nonzero roots and for the root $a = 0$ when all
  $|q_i| \ge 1$.
- Lemma 4 (`lemma_l2`): Siegel-type product estimate along strictly decreasing multi-index
  chains `IsStrictChain`.
- Corollary 1 (`corollary_cor1`, `corollary_cor1_strict`), Remark 2 (`remark2_ge_one`,
  `remark2_le_one`), and the five placement cases of Theorem 1 bis
  (`hasChainEstimate_bis_a` through `hasChainEstimate_bis_e`).
-/

namespace Papers.arxiv_2209_09365

open Complex Polynomial

public section

/-! ### Complex Exponential Lower Bounds -/

/-- Near zero (`‖z‖ ≤ 1 / 2`), the complex exponential satisfies `‖z‖ / 2 ≤ ‖exp z - 1‖`. -/
theorem norm_div_two_le_norm_exp_sub_one {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    ‖z‖ / 2 ≤ ‖Complex.exp z - 1‖ := by
  have h1 : ‖Complex.exp z - 1 - z‖ ≤ ‖z‖ ^ 2 :=
    Complex.norm_exp_sub_one_sub_id_le (by linarith)
  have h2 := norm_sub_norm_le z (Complex.exp z - 1)
  rw [show z - (Complex.exp z - 1) = -(Complex.exp z - 1 - z) by ring, norm_neg] at h2
  nlinarith [norm_nonneg z]

private lemma norm_exp_sub_one_sq (x y : ℝ) :
    ‖Complex.exp ((x : ℂ) + (y : ℂ) * I) - 1‖ ^ 2 =
      (Real.exp x - 1) ^ 2 + 4 * Real.exp x * (Real.sin (y / 2)) ^ 2 := by
  have hexp : Complex.exp ((x : ℂ) + (y : ℂ) * I) - 1 =
      ⟨Real.exp x * Real.cos y - 1, Real.exp x * Real.sin y⟩ := by
    rw [Complex.exp_add, Complex.exp_ofReal_mul_I]
    apply Complex.ext <;> simp [Complex.exp_ofReal_re, Complex.exp_ofReal_im,
      Complex.cos_ofReal_re, Complex.cos_ofReal_im, Complex.sin_ofReal_re, Complex.sin_ofReal_im]
  rw [hexp, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  dsimp only
  have hcos : Real.cos y = 1 - 2 * (Real.sin (y / 2)) ^ 2 := by
    have h := Real.cos_two_mul' (y / 2)
    rw [show 2 * (y / 2) = y by ring] at h
    linarith [Real.sin_sq_add_cos_sq (y / 2)]
  linear_combination (Real.exp x) ^ 2 * Real.sin_sq_add_cos_sq y - 2 * Real.exp x * hcos

/-- Away from `2π i ℤ` by at least `ε > 0`, `‖exp z - 1‖` has a uniform positive lower bound. -/
theorem exists_pos_lt_norm_exp_sub_one {ε : ℝ} (hε : 0 < ε) :
    ∃ c₂ > 0, ∀ z : ℂ, (∀ k : ℤ, ε ≤ ‖z - 2 * Real.pi * (k : ℂ) * I‖) →
      c₂ < ‖Complex.exp z - 1‖ := by
  refine ⟨Real.exp (-ε / 2) * (ε / (4 * Real.pi)), by positivity, fun z hz => ?_⟩
  have hpi : 2 < Real.pi := by linarith [Real.pi_gt_three]
  have h4 : ε / (4 * Real.pi) < ε / 2 := div_lt_div_of_pos_left hε (by positivity) (by linarith)
  by_cases hre : ε / 2 ≤ |z.re|
  · rcases le_or_gt 0 z.re with hx | hx
    · rw [abs_of_nonneg hx] at hre
      have htri := norm_sub_norm_le (Complex.exp z) 1
      rw [Complex.norm_exp, norm_one] at htri
      have hex := Real.exp_le_exp.mpr hre
      have h5 := mul_lt_mul'' (Real.exp_lt_one_iff.mpr (by linarith : -ε / 2 < 0)) h4
        (by positivity) (by positivity)
      linarith [Real.add_one_le_exp (ε / 2)]
    · rw [abs_of_neg hx] at hre
      have htri := norm_sub_norm_le (1 : ℂ) (Complex.exp z)
      rw [norm_one, Complex.norm_exp, norm_sub_rev] at htri
      have hex := Real.exp_le_exp.mpr (show z.re ≤ -ε / 2 by linarith)
      have hmul : Real.exp (-ε / 2) * Real.exp (ε / 2) = 1 := by
        rw [← Real.exp_add, show -ε / 2 + ε / 2 = 0 by ring, Real.exp_zero]
      have h5 := mul_lt_mul_of_pos_left h4 (Real.exp_pos (-ε / 2))
      nlinarith [Real.add_one_le_exp (ε / 2), Real.exp_pos (-ε / 2)]
  · push Not at hre
    let k : ℤ := round (z.im / (2 * Real.pi))
    let y' : ℝ := z.im - 2 * Real.pi * (k : ℝ)
    have hy'_le : |y'| ≤ Real.pi := by
      have hsub := abs_sub_round (z.im / (2 * Real.pi))
      have heq : y' = (z.im / (2 * Real.pi) - (k : ℝ)) * (2 * Real.pi) := by
        simp only [y', k]; field_simp
      rw [heq, abs_mul, abs_of_pos (show (0 : ℝ) < 2 * Real.pi by positivity)]; nlinarith
    let z' : ℂ := z - 2 * Real.pi * (k : ℂ) * I
    have hz'_eq : z' = (z.re : ℂ) + (y' : ℂ) * I := by apply Complex.ext <;> simp [z', y']
    have hy'_gt : ε / 2 < |y'| := by
      have hnorm : ‖z'‖ ≤ |z.re| + |y'| := by
        rw [hz'_eq]
        simpa [Complex.norm_real] using norm_add_le (z.re : ℂ) ((y' : ℂ) * I)
      linarith [hz k]
    have hexp_eq : Complex.exp z = Complex.exp z' := by
      rw [show z = z' + (k : ℂ) * (2 * Real.pi * I) by simp [z']; ring,
        Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    have hsin : ε / (2 * Real.pi) < |Real.sin (y' / 2)| := by
      have h1 := Real.mul_le_sin (x := |y'| / 2) (by positivity) (by linarith)
      have h2 : Real.sin (|y'| / 2) = |Real.sin (y' / 2)| := by
        rcases le_or_gt 0 y' with hy | hy
        · rw [abs_of_nonneg hy, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
            (by linarith [abs_of_nonneg hy]))]
        · rw [abs_of_neg hy, neg_div, Real.sin_neg, abs_of_nonpos]
          have hnn := Real.sin_nonneg_of_nonneg_of_le_pi (x := -y' / 2) (by linarith)
            (by linarith [abs_of_neg hy])
          rw [neg_div, Real.sin_neg] at hnn; linarith
      have h3 : ε / (2 * Real.pi) < 2 / Real.pi * (|y'| / 2) := by
        rw [show 2 / Real.pi * (|y'| / 2) = |y'| / Real.pi by field_simp,
          show ε / (2 * Real.pi) = (ε / 2) / Real.pi by ring]
        exact div_lt_div_of_pos_right hy'_gt Real.pi_pos
      linarith
    have hsq : (Real.exp (-ε / 2) * (ε / (4 * Real.pi))) ^ 2 < ‖Complex.exp z - 1‖ ^ 2 := by
      rw [hexp_eq, hz'_eq, norm_exp_sub_one_sq]
      have hex_gt := Real.exp_lt_exp.mpr (show -ε / 2 < z.re by linarith [(abs_lt.mp hre).1])
      have hsin_sq : (ε / (2 * Real.pi)) ^ 2 < (Real.sin (y' / 2)) ^ 2 := by
        simpa [sq_abs] using pow_lt_pow_left₀ hsin (by positivity) two_ne_zero
      have hterm : 4 * Real.exp (-ε / 2) * (ε / (2 * Real.pi)) ^ 2 <
          4 * Real.exp z.re * (Real.sin (y' / 2)) ^ 2 :=
        lt_trans (mul_lt_mul_of_pos_right (by linarith) (by positivity))
          (mul_lt_mul_of_pos_left hsin_sq (by positivity))
      have hle_exp : Real.exp (-ε / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have hfac : (Real.exp (-ε / 2) * (ε / (4 * Real.pi))) ^ 2 =
          Real.exp (-ε / 2) * Real.exp (-ε / 2) * ((ε / (2 * Real.pi)) ^ 2 / 4) := by ring
      nlinarith [sq_nonneg (Real.exp z.re - 1), Real.exp_pos (-ε / 2),
        sq_nonneg (ε / (2 * Real.pi))]
    exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hsq

/-! ### Multiplicative Small-Divisor Conditions (Lemma 1) -/

/-- First multiplicative small-divisor bound for a root `a` and exponent `ν`:
`|q^\lambda {\bf q}^{\bf m} - a| > 2^{-\nu} |{\bf m}|^{-\nu}` for all `m ≠ 0`. -/
def SmallDiv1 {s : ℕ} (q lam : ℂ) (α : Fin s → ℂ) (a : ℂ) (ν : ℝ) : Prop :=
  0 < ν ∧ ∀ m : Fin s →₀ ℕ, m ≠ 0 →
    (2 : ℝ) ^ (-ν) * (multiDeg m : ℝ) ^ (-ν) < ‖qPow q lam * qProd q α m - a‖

theorem smallDiv1_iff {s : ℕ} (q lam : ℂ) (α : Fin s → ℂ) (a : ℂ) (ν : ℝ) :
    SmallDiv1 q lam α a ν ↔
      0 < ν ∧ ∀ m : Fin s →₀ ℕ, m ≠ 0 →
        (2 : ℝ) ^ (-ν) * (multiDeg m : ℝ) ^ (-ν) < ‖qPow q lam * qProd q α m - a‖ := by rfl

/-- Second multiplicative small-divisor bound for a root `a` and exponent `ν`:
`|a ({\bf q}^{\bf m})^{-1} - q^\lambda| > 2^{-\nu} |{\bf m}|^{-\nu}` for all `m ≠ 0`. -/
def SmallDiv2 {s : ℕ} (q lam : ℂ) (α : Fin s → ℂ) (a : ℂ) (ν : ℝ) : Prop :=
  0 < ν ∧ ∀ m : Fin s →₀ ℕ, m ≠ 0 →
    (2 : ℝ) ^ (-ν) * (multiDeg m : ℝ) ^ (-ν) < ‖a * (qProd q α m)⁻¹ - qPow q lam‖

theorem smallDiv2_iff {s : ℕ} (q lam : ℂ) (α : Fin s → ℂ) (a : ℂ) (ν : ℝ) :
    SmallDiv2 q lam α a ν ↔
      0 < ν ∧ ∀ m : Fin s →₀ ℕ, m ≠ 0 →
        (2 : ℝ) ^ (-ν) * (multiDeg m : ℝ) ^ (-ν) < ‖a * (qProd q α m)⁻¹ - qPow q lam‖ := by rfl

/-- Third multiplicative small-divisor bound for exponent `ν`:
both `|{\bf q}^{\bf m} - 1|` and `|({\bf q}^{\bf m})^{-1} - 1|` exceed
`2^{-\nu} |{\bf m}|^{-\nu}` for all `m ≠ 0`. -/
def SmallDiv3 {s : ℕ} (q : ℂ) (α : Fin s → ℂ) (ν : ℝ) : Prop :=
  0 < ν ∧ ∀ m : Fin s →₀ ℕ, m ≠ 0 →
    (2 : ℝ) ^ (-ν) * (multiDeg m : ℝ) ^ (-ν) < ‖qProd q α m - 1‖ ∧
    (2 : ℝ) ^ (-ν) * (multiDeg m : ℝ) ^ (-ν) < ‖(qProd q α m)⁻¹ - 1‖

theorem smallDiv3_iff {s : ℕ} (q : ℂ) (α : Fin s → ℂ) (ν : ℝ) :
    SmallDiv3 q α ν ↔
      0 < ν ∧ ∀ m : Fin s →₀ ℕ, m ≠ 0 →
        (2 : ℝ) ^ (-ν) * (multiDeg m : ℝ) ^ (-ν) < ‖qProd q α m - 1‖ ∧
        (2 : ℝ) ^ (-ν) * (multiDeg m : ℝ) ^ (-ν) < ‖(qProd q α m)⁻¹ - 1‖ := by rfl

private lemma one_le_multiDeg_real {s : ℕ} {m : Fin s →₀ ℕ} (hm : m ≠ 0) :
    (1 : ℝ) ≤ (multiDeg m : ℝ) := by
  exact_mod_cast (multiDeg_pos_iff.mpr hm)

private lemma smallDiv_rhs_antitone {s : ℕ} {m : Fin s →₀ ℕ} (hm : m ≠ 0)
    {ν₁ ν₂ : ℝ} (hν : ν₁ ≤ ν₂) :
    (2 : ℝ) ^ (-ν₂) * (multiDeg m : ℝ) ^ (-ν₂) ≤ (2 : ℝ) ^ (-ν₁) * (multiDeg m : ℝ) ^ (-ν₁) :=
  mul_le_mul (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
    (Real.rpow_le_rpow_of_exponent_le (one_le_multiDeg_real hm) (by linarith))
    (by positivity) (by positivity)

private lemma exists_rpow_two_neg_le {ν₀ C : ℝ} (hν₀ : 0 < ν₀) (hC : 0 < C) :
    ∃ ν ≥ ν₀, 0 < ν ∧ (2 : ℝ) ^ (-ν) ≤ C := by
  let ν := max ν₀ (-Real.log C / Real.log 2)
  refine ⟨ν, le_max_left _ _, lt_of_lt_of_le hν₀ (le_max_left _ _), ?_⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hmul : -ν * Real.log 2 ≤ Real.log C := by
    linarith [(div_le_iff₀ hlog2).mp (le_max_right ν₀ (-Real.log C / Real.log 2))]
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact le_trans (Real.exp_le_exp.mpr (by linarith)) (Real.exp_log hC).le

private lemma exists_rpow_two_gt {ν₀ C : ℝ} (hν₀ : 0 < ν₀) :
    ∃ ν ≥ ν₀, 0 < ν ∧ C < (2 : ℝ) ^ ν := by
  let B := max C 1
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let ν := max ν₀ (Real.log B / Real.log 2 + 1)
  refine ⟨ν, le_max_left _ _, lt_of_lt_of_le hν₀ (le_max_left _ _), ?_⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlt : Real.log B < ν * Real.log 2 :=
    (div_lt_iff₀ hlog2).mp (lt_of_lt_of_le (by linarith) (le_max_right _ _))
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact lt_of_le_of_lt (le_trans (le_max_left _ _) (Real.exp_log hB).symm.le)
    (Real.exp_lt_exp.mpr (by linarith))

/-- `SmallDiv1` is monotone in the exponent `ν`. -/
theorem SmallDiv1.mono {s : ℕ} {q lam a : ℂ} {α : Fin s → ℂ} {ν₁ ν₂ : ℝ}
    (h : SmallDiv1 q lam α a ν₁) (hν : ν₁ ≤ ν₂) : SmallDiv1 q lam α a ν₂ :=
  ⟨lt_of_lt_of_le h.1 hν, fun m hm => lt_of_le_of_lt (smallDiv_rhs_antitone hm hν) (h.2 m hm)⟩

/-- `SmallDiv2` is monotone in the exponent `ν`. -/
theorem SmallDiv2.mono {s : ℕ} {q lam a : ℂ} {α : Fin s → ℂ} {ν₁ ν₂ : ℝ}
    (h : SmallDiv2 q lam α a ν₁) (hν : ν₁ ≤ ν₂) : SmallDiv2 q lam α a ν₂ :=
  ⟨lt_of_lt_of_le h.1 hν, fun m hm => lt_of_le_of_lt (smallDiv_rhs_antitone hm hν) (h.2 m hm)⟩

/-- `SmallDiv3` is monotone in the exponent `ν`. -/
theorem SmallDiv3.mono {s : ℕ} {q : ℂ} {α : Fin s → ℂ} {ν₁ ν₂ : ℝ}
    (h : SmallDiv3 q α ν₁) (hν : ν₁ ≤ ν₂) : SmallDiv3 q α ν₂ :=
  ⟨lt_of_lt_of_le h.1 hν, fun m hm =>
    ⟨lt_of_le_of_lt (smallDiv_rhs_antitone hm hν) (h.2 m hm).1,
     lt_of_le_of_lt (smallDiv_rhs_antitone hm hν) (h.2 m hm).2⟩⟩

/-- `SmallDiv1` implies `q^\lambda {\bf q}^{\bf m} ≠ a` for every `m ≠ 0`. -/
theorem SmallDiv1.ne_root {s : ℕ} {q lam a : ℂ} {α : Fin s → ℂ} {ν : ℝ}
    (h : SmallDiv1 q lam α a ν) {m : Fin s →₀ ℕ} (hm : m ≠ 0) :
    qPow q lam * qProd q α m ≠ a := by
  intro heq
  have hlt := h.2 m hm
  rw [heq, sub_self, norm_zero] at hlt
  have hm1 : (0 : ℝ) < (multiDeg m : ℝ) := lt_of_lt_of_le zero_lt_one (one_le_multiDeg_real hm)
  linarith [show 0 < (2 : ℝ) ^ (-ν) * (multiDeg m : ℝ) ^ (-ν) by positivity]

/-- Multiplicative small-divisor bounds `SmallDiv1` and `SmallDiv2` for a single nonzero root
`a` satisfying the Diophantine condition. -/
theorem lemma_l0_root {s : ℕ} {q lam a : ℂ} {α : Fin s → ℂ} {c ν₀ : ℝ}
    (ha : a ≠ 0) (hD : DiophantineCond q lam α a c ν₀) :
    ∃ ν > 0, SmallDiv1 q lam α a ν ∧ SmallDiv2 q lam α a ν := by
  rw [diophantineCond_iff] at hD
  obtain ⟨hc, hν₀, hD_all⟩ := hD
  obtain ⟨c₂, hc₂, hexp_far⟩ := exists_pos_lt_norm_exp_sub_one (ε := (1 : ℝ) / 2) (by norm_num)
  have hexp_lb : ∀ (m : Fin s →₀ ℕ), m ≠ 0 → ∀ z : ℂ,
      (∀ k : ℤ, c * (multiDeg m : ℝ) ^ (-ν₀) < ‖z - 2 * Real.pi * (k : ℂ) * I‖) →
      min (c / 2) c₂ * (multiDeg m : ℝ) ^ (-ν₀) < ‖Complex.exp z - 1‖ := by
    intro m hm z hz
    have hm_pos : (0 : ℝ) < (multiDeg m : ℝ) :=
      lt_of_lt_of_le zero_lt_one (one_le_multiDeg_real hm)
    have hpow_le : (multiDeg m : ℝ) ^ (-ν₀) ≤ 1 := by
      simpa using Real.rpow_le_rpow_of_exponent_le (one_le_multiDeg_real hm)
        (show -ν₀ ≤ 0 by linarith)
    have hpow_pos : 0 < (multiDeg m : ℝ) ^ (-ν₀) := Real.rpow_pos_of_pos hm_pos _
    by_cases hex : ∃ k : ℤ, ‖z - 2 * Real.pi * (k : ℂ) * I‖ ≤ 1 / 2
    · obtain ⟨k, hk⟩ := hex
      rw [show Complex.exp z = Complex.exp (z - 2 * Real.pi * (k : ℂ) * I) by
        conv_lhs => rw [show z = (z - 2 * Real.pi * (k : ℂ) * I) +
          (k : ℂ) * (2 * Real.pi * I) by ring]
        rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]]
      have hmul := mul_le_mul_of_nonneg_right (min_le_left (c / 2) c₂) hpow_pos.le
      linarith [norm_div_two_le_norm_exp_sub_one hk, hz k]
    · push Not at hex
      have h1 := mul_le_mul (min_le_right (c / 2) c₂) hpow_le hpow_pos.le hc₂.le
      linarith [hexp_far z (fun k => le_of_lt (hex k))]
  let C₁ := ‖a‖ * min (c / 2) c₂
  let C₂ := ‖qPow q lam‖ * min (c / 2) c₂
  have hC₁ : 0 < C₁ := mul_pos (norm_pos_iff.mpr ha) (lt_min (by linarith) hc₂)
  have hC₂ : 0 < C₂ := mul_pos (norm_pos_iff.mpr (qPow_ne_zero q lam)) (lt_min (by linarith) hc₂)
  obtain ⟨ν, hν_ge, hν_pos, h2ν⟩ := exists_rpow_two_neg_le hν₀ (lt_min hC₁ hC₂)
  refine ⟨ν, hν_pos, ⟨hν_pos, fun m hm => ?_⟩, ⟨hν_pos, fun m hm => ?_⟩⟩
  · have hpow_le := Real.rpow_le_rpow_of_exponent_le (one_le_multiDeg_real hm)
      (show -ν ≤ -ν₀ by linarith)
    rw [show qPow q lam * qProd q α m - a =
      a * (Complex.exp ((lam + multiDot m α) * logBranch q - logBranch a) - 1) by
        rw [Complex.exp_sub, exp_logBranch ha, add_mul, Complex.exp_add, ← qPow_def, ← qPow_def,
          ← qProd_eq_qPow, mul_sub, mul_one, mul_div_cancel₀ _ ha], norm_mul]
    have h2 : C₁ * (multiDeg m : ℝ) ^ (-ν₀) <
        ‖a‖ * ‖Complex.exp ((lam + multiDot m α) * logBranch q - logBranch a) - 1‖ := by
      simpa only [C₁, mul_assoc] using
        mul_lt_mul_of_pos_left (hexp_lb m hm _ (hD_all m hm)) (norm_pos_iff.mpr ha)
    exact lt_of_le_of_lt (mul_le_mul (le_trans h2ν (min_le_left _ _)) hpow_le
      (by positivity) hC₁.le) h2
  · have hpow_le := Real.rpow_le_rpow_of_exponent_le (one_le_multiDeg_real hm)
      (show -ν ≤ -ν₀ by linarith)
    rw [show a * (qProd q α m)⁻¹ - qPow q lam =
      qPow q lam * (Complex.exp (logBranch a - (lam + multiDot m α) * logBranch q) - 1) by
        rw [Complex.exp_sub, exp_logBranch ha, add_mul, Complex.exp_add, ← qPow_def, ← qPow_def,
          ← qProd_eq_qPow, mul_sub, mul_one]
        field_simp [qPow_ne_zero q lam, qProd_ne_zero q α m], norm_mul]
    have h1 := hexp_lb m hm (logBranch a - (lam + multiDot m α) * logBranch q) fun k => by
      rw [show logBranch a - (lam + multiDot m α) * logBranch q - 2 * Real.pi * (k : ℂ) * I =
        -((lam + multiDot m α) * logBranch q - logBranch a -
          2 * Real.pi * ((-k : ℤ) : ℂ) * I) by push_cast; ring, norm_neg]
      exact hD_all m hm (-k)
    have h2 : C₂ * (multiDeg m : ℝ) ^ (-ν₀) < ‖qPow q lam‖ *
        ‖Complex.exp (logBranch a - (lam + multiDot m α) * logBranch q) - 1‖ := by
      simpa only [C₂, mul_assoc] using
        mul_lt_mul_of_pos_left h1 (norm_pos_iff.mpr (qPow_ne_zero q lam))
    exact lt_of_le_of_lt (mul_le_mul (le_trans h2ν (min_le_right _ _)) hpow_le
      (by positivity) hC₂.le) h2

/-- Multiplicative small-divisor bound `SmallDiv3` derived from the Diophantine condition at
`a = q^\lambda`. -/
theorem lemma_l0_self {s : ℕ} {q lam : ℂ} {α : Fin s → ℂ} {c ν₀ : ℝ}
    (hD : DiophantineCond q lam α (qPow q lam) c ν₀) :
    ∃ ν > 0, SmallDiv3 q α ν := by
  obtain ⟨ν₁, hν₁, h1, h2⟩ := lemma_l0_root (qPow_ne_zero q lam) hD
  have hql : 0 < ‖qPow q lam‖ := norm_pos_iff.mpr (qPow_ne_zero q lam)
  let C := (2 : ℝ) ^ (-ν₁) * ‖qPow q lam‖⁻¹
  have hC : 0 < C := by positivity
  obtain ⟨ν, hν_ge, hν_pos, h2ν⟩ := exists_rpow_two_neg_le hν₁ hC
  refine ⟨ν, hν_pos, hν_pos, fun m hm => ?_⟩
  have hstep : (2 : ℝ) ^ (-ν) * (multiDeg m : ℝ) ^ (-ν) ≤ C * (multiDeg m : ℝ) ^ (-ν₁) :=
    mul_le_mul h2ν (Real.rpow_le_rpow_of_exponent_le (one_le_multiDeg_real hm) (by linarith))
      (by positivity) hC.le
  have hdiv : ∀ w : ℂ,
      (2 : ℝ) ^ (-ν₁) * (multiDeg m : ℝ) ^ (-ν₁) < ‖qPow q lam * w - qPow q lam‖ →
      (2 : ℝ) ^ (-ν) * (multiDeg m : ℝ) ^ (-ν) < ‖w - 1‖ := fun w hlt => by
    rw [show qPow q lam * w - qPow q lam = qPow q lam * (w - 1) by ring, norm_mul] at hlt
    have := mul_lt_mul_of_pos_right hlt (inv_pos.mpr hql)
    rw [show ‖qPow q lam‖ * ‖w - 1‖ * ‖qPow q lam‖⁻¹ = ‖w - 1‖ by field_simp [hql.ne']] at this
    exact lt_of_le_of_lt hstep (by simpa only [C, mul_assoc, mul_comm (‖qPow q lam‖⁻¹)] using this)
  exact ⟨hdiv _ (h1.2 m hm), hdiv _ (h2.2 m hm)⟩

private lemma exists_uniform_finset {P : ℂ → ℝ → Prop}
    (hmono : ∀ a ν₁ ν₂, ν₁ ≤ ν₂ → P a ν₁ → P a ν₂)
    (S : Finset ℂ) (hS : ∀ a ∈ S, ∃ ν > 0, P a ν) :
    ∃ ν > 0, ∀ a ∈ S, P a ν := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, zero_lt_one, fun _ ha => by simp at ha⟩
  | @insert x s _ ih =>
    obtain ⟨ν₁, hν₁, hxP⟩ := hS x (Finset.mem_insert_self x s)
    obtain ⟨ν₂, _, hsP⟩ := ih fun a ha => hS a (Finset.mem_insert_of_mem ha)
    refine ⟨max ν₁ ν₂, lt_of_lt_of_le hν₁ (le_max_left _ _), fun a ha => ?_⟩
    rcases Finset.mem_insert.mp ha with rfl | ha'
    · exact hmono a ν₁ _ (le_max_left _ _) hxP
    · exact hmono a ν₂ _ (le_max_right _ _) (hsP a ha')

/-- Combined multiplicative small-divisor estimates for `q^\lambda` and all roots of a polynomial
`L` with `L.eval 0 ≠ 0`. -/
theorem lemma_l0 {s : ℕ} {L : Polynomial ℂ} {q lam : ℂ} {α : Fin s → ℂ} {c ν₀ : ℝ}
    (hL0 : L.eval 0 ≠ 0)
    (hD : ∀ a, (a = qPow q lam ∨ L.eval a = 0) → DiophantineCond q lam α a c ν₀) :
    ∃ ν > 0, SmallDiv3 q α ν ∧
      ∀ a, L.eval a = 0 → SmallDiv1 q lam α a ν ∧ SmallDiv2 q lam α a ν := by
  classical
  have hLne : L ≠ 0 := fun h0 => hL0 (by rw [h0, Polynomial.eval_zero])
  obtain ⟨ν_self, hν_self, h3⟩ := lemma_l0_self (hD _ (Or.inl rfl))
  obtain ⟨ν_r, _, h12⟩ := exists_uniform_finset
    (P := fun a ν => SmallDiv1 q lam α a ν ∧ SmallDiv2 q lam α a ν)
    (fun _ _ _ hle h => ⟨h.1.mono hle, h.2.mono hle⟩) L.roots.toFinset fun a ha => by
      have hev : L.eval a = 0 := (Polynomial.mem_roots hLne).mp (Multiset.mem_toFinset.mp ha)
      exact lemma_l0_root (fun h0 => hL0 (h0 ▸ hev)) (hD a (Or.inr hev))
  refine ⟨max ν_self ν_r, lt_of_lt_of_le hν_self (le_max_left _ _),
    h3.mono (le_max_left _ _), fun a ha => ?_⟩
  have h := h12 a (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hLne).mpr ha))
  exact ⟨h.1.mono (le_max_right _ _), h.2.mono (le_max_right _ _)⟩

/-! ### Pairwise Small-Divisor Bounds (Lemma 3 and Remark 1) -/

/-- Pairwise small-divisor bound for a root `a` and exponent `ν`: `q^\lambda {\bf q}^{\bf m} ≠ a`
for all `m ≠ 0`, and for all `0 < p < m`, both
`s_{\bf m} \min(\varepsilon_{\bf m}(a), \varepsilon_{\bf p}(a))` and
`s_{\bf p} \min(\varepsilon_{\bf m}(a), \varepsilon_{\bf p}(a))` are strictly bounded by
`2^{\nu + 1} (|{\bf m}| - |{\bf p}|)^\nu`. -/
def PairEstimate {s : ℕ} (q lam : ℂ) (α : Fin s → ℂ) (a : ℂ) (ν : ℝ) : Prop :=
  0 < ν ∧
    (∀ m : Fin s →₀ ℕ, m ≠ 0 → qPow q lam * qProd q α m ≠ a) ∧
    ∀ m p : Fin s →₀ ℕ, 0 < p → p < m →
      sWeight q α m * min (epsRoot q lam α a m) (epsRoot q lam α a p) <
        (2 : ℝ) ^ (ν + 1) * ((multiDeg m - multiDeg p : ℕ) : ℝ) ^ ν ∧
      sWeight q α p * min (epsRoot q lam α a m) (epsRoot q lam α a p) <
        (2 : ℝ) ^ (ν + 1) * ((multiDeg m - multiDeg p : ℕ) : ℝ) ^ ν

theorem pairEstimate_iff {s : ℕ} (q lam : ℂ) (α : Fin s → ℂ) (a : ℂ) (ν : ℝ) :
    PairEstimate q lam α a ν ↔
      0 < ν ∧
        (∀ m : Fin s →₀ ℕ, m ≠ 0 → qPow q lam * qProd q α m ≠ a) ∧
        ∀ m p : Fin s →₀ ℕ, 0 < p → p < m →
          sWeight q α m * min (epsRoot q lam α a m) (epsRoot q lam α a p) <
            (2 : ℝ) ^ (ν + 1) * ((multiDeg m - multiDeg p : ℕ) : ℝ) ^ ν ∧
          sWeight q α p * min (epsRoot q lam α a m) (epsRoot q lam α a p) <
            (2 : ℝ) ^ (ν + 1) * ((multiDeg m - multiDeg p : ℕ) : ℝ) ^ ν := by rfl

/-- `PairEstimate` is monotone in the exponent `ν`. -/
theorem PairEstimate.mono {s : ℕ} {q lam a : ℂ} {α : Fin s → ℂ} {ν₁ ν₂ : ℝ}
    (h : PairEstimate q lam α a ν₁) (hν : ν₁ ≤ ν₂) : PairEstimate q lam α a ν₂ := by
  refine ⟨lt_of_lt_of_le h.1 hν, h.2.1, fun m p hp hpm => ?_⟩
  have hdiff : (1 : ℝ) ≤ ((multiDeg m - multiDeg p : ℕ) : ℝ) := by
    have hlt := multiDeg_lt_of_lt hpm
    exact_mod_cast (show 1 ≤ multiDeg m - multiDeg p by omega)
  have hrhs : (2 : ℝ) ^ (ν₁ + 1) * ((multiDeg m - multiDeg p : ℕ) : ℝ) ^ ν₁ ≤
      (2 : ℝ) ^ (ν₂ + 1) * ((multiDeg m - multiDeg p : ℕ) : ℝ) ^ ν₂ :=
    mul_le_mul (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
      (Real.rpow_le_rpow_of_exponent_le hdiff hν) (by positivity) (by positivity)
  exact ⟨lt_of_lt_of_le (h.2.2 m p hp hpm).1 hrhs, lt_of_lt_of_le (h.2.2 m p hp hpm).2 hrhs⟩

/-- Pairwise small-divisor estimate for any nonzero non-resonant `a` under `SmallDiv3`
(Lemma 3). -/
theorem lemma_l1 {s : ℕ} {q lam a : ℂ} {α : Fin s → ℂ} {ν₀ : ℝ}
    (ha : a ≠ 0) (hne : ∀ m : Fin s →₀ ℕ, m ≠ 0 → qPow q lam * qProd q α m ≠ a)
    (h3 : SmallDiv3 q α ν₀) :
    ∃ ν ≥ ν₀, PairEstimate q lam α a ν := by
  have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hql_pos : 0 < ‖qPow q lam‖ := norm_pos_iff.mpr (qPow_ne_zero q lam)
  let C := max (1 / ‖a‖) (1 / ‖qPow q lam‖)
  obtain ⟨δ, _, hδ_pos, h2δ⟩ := exists_rpow_two_gt (ν₀ := 1) (C := C) zero_lt_one
  let ν := ν₀ + δ
  have hC_le : C * (2 : ℝ) ^ (ν₀ + 1) ≤ (2 : ℝ) ^ (ν + 1) := by
    rw [show (2 : ℝ) ^ (ν + 1) = (2 : ℝ) ^ δ * (2 : ℝ) ^ (ν₀ + 1) by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring]
    exact mul_le_mul_of_nonneg_right h2δ.le (by positivity)
  refine ⟨ν, by linarith, by linarith [h3.1], hne, fun m p hp hpm => ?_⟩
  let d : Fin s →₀ ℕ := m - p
  have hd_add : d + p = m := tsub_add_cancel_of_le (le_of_lt hpm)
  have hd_ne : d ≠ 0 := fun h0 => ne_of_lt hpm (by simpa [h0] using hd_add)
  have hd_deg : multiDeg d = multiDeg m - multiDeg p := multiDeg_sub (le_of_lt hpm)
  have hd_deg_ge1 : (1 : ℝ) ≤ (multiDeg d : ℝ) := one_le_multiDeg_real hd_ne
  have hd_deg_pos : (0 : ℝ) < (multiDeg d : ℝ) := lt_of_lt_of_le zero_lt_one hd_deg_ge1
  set M := min (epsRoot q lam α a m) (epsRoot q lam α a p)
  have hp_ne : p ≠ 0 := pos_iff_ne_zero.mp hp
  have hm_ne : m ≠ 0 := pos_iff_ne_zero.mp (lt_trans hp hpm)
  have heps_pos : ∀ {x : Fin s →₀ ℕ}, x ≠ 0 → 0 < epsRoot q lam α a x := fun hx => by
    rw [epsRoot_def, inv_pos, norm_pos_iff, sub_ne_zero]
    exact hne _ hx
  have hM_pos : 0 < M := lt_min (heps_pos hm_ne) (heps_pos hp_ne)
  have hnorm_le : ∀ x, M ≤ epsRoot q lam α a x → ‖qPow q lam * qProd q α x - a‖ ≤ M⁻¹ := by
    intro x hx
    have hx_pos : 0 < ‖qPow q lam * qProd q α x - a‖ := by
      have h1 : 0 < epsRoot q lam α a x := lt_of_lt_of_le hM_pos hx
      rwa [epsRoot_def, inv_pos] at h1
    rw [epsRoot_def] at hx; exact (le_inv_comm₀ hM_pos hx_pos).mp hx
  have hnorm_m_le := hnorm_le m (min_le_left _ _)
  have hnorm_p_le := hnorm_le p (min_le_right _ _)
  have hqprod_m : qProd q α m = qProd q α d * qProd q α p := by rw [← hd_add, qProd_add]
  have hsd3 := h3.2 d hd_ne
  have hdiv : ∀ {X : ℝ} {w : ℂ}, 0 < X →
      (2 : ℝ) ^ (-ν₀) * (multiDeg d : ℝ) ^ (-ν₀) < ‖w‖ → X * ‖w‖ ≤ 2 * M⁻¹ →
      X * M < (2 : ℝ) ^ (ν₀ + 1) * (multiDeg d : ℝ) ^ ν₀ := by
    intro X w hX hsd hle
    have h2 := mul_lt_mul_of_pos_right
      (lt_of_lt_of_le (mul_lt_mul_of_pos_left hsd hX) hle) hM_pos
    rw [show 2 * M⁻¹ * M = 2 by field_simp [hM_pos.ne']] at h2
    have h3' := mul_lt_mul_of_pos_right h2 (show 0 < (2 : ℝ) ^ ν₀ * (multiDeg d : ℝ) ^ ν₀ by
      positivity)
    have h2c : (2 : ℝ) ^ (-ν₀) * (2 : ℝ) ^ ν₀ = 1 := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), neg_add_cancel, Real.rpow_zero]
    have hdc : (multiDeg d : ℝ) ^ (-ν₀) * (multiDeg d : ℝ) ^ ν₀ = 1 := by
      rw [← Real.rpow_add hd_deg_pos, neg_add_cancel, Real.rpow_zero]
    rw [show X * ((2 : ℝ) ^ (-ν₀) * (multiDeg d : ℝ) ^ (-ν₀)) * M *
        ((2 : ℝ) ^ ν₀ * (multiDeg d : ℝ) ^ ν₀) = X * M by
          calc _ = X * M * (((2 : ℝ) ^ (-ν₀) * (2 : ℝ) ^ ν₀) *
                ((multiDeg d : ℝ) ^ (-ν₀) * (multiDeg d : ℝ) ^ ν₀)) := by ring
            _ = X * M := by rw [h2c, hdc]; ring,
      show 2 * ((2 : ℝ) ^ ν₀ * (multiDeg d : ℝ) ^ ν₀) =
        (2 : ℝ) ^ (ν₀ + 1) * (multiDeg d : ℝ) ^ ν₀ by
          rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]; ring] at h3'
    exact h3'
  have hest1 : M < (1 / ‖a‖) * ((2 : ℝ) ^ (ν₀ + 1) * (multiDeg d : ℝ) ^ ν₀) := by
    have haM : ‖a‖ * M < (2 : ℝ) ^ (ν₀ + 1) * (multiDeg d : ℝ) ^ ν₀ := by
      rcases le_or_gt ‖qProd q α d‖ 1 with hqd | hqd
      · refine hdiv ha_pos hsd3.1 ?_
        rw [← norm_mul, show a * (qProd q α d - 1) = (qPow q lam * qProd q α m - a) -
          (qPow q lam * qProd q α p - a) * qProd q α d by rw [hqprod_m]; ring]
        calc _ ≤ ‖qPow q lam * qProd q α m - a‖ +
              ‖qPow q lam * qProd q α p - a‖ * ‖qProd q α d‖ := by
                rw [← norm_mul]; exact norm_sub_le _ _
          _ ≤ M⁻¹ + M⁻¹ * 1 := by gcongr
          _ = 2 * M⁻¹ := by ring
      · refine hdiv ha_pos hsd3.2 ?_
        have hinv_le : ‖(qProd q α d)⁻¹‖ ≤ 1 := by
          rw [norm_inv]; exact inv_le_one_of_one_le₀ hqd.le
        rw [← norm_mul, show a * ((qProd q α d)⁻¹ - 1) = (qPow q lam * qProd q α p - a) -
          (qPow q lam * qProd q α m - a) * (qProd q α d)⁻¹ by
            rw [hqprod_m]; field_simp [qProd_ne_zero q α d]; ring]
        calc _ ≤ ‖qPow q lam * qProd q α p - a‖ +
              ‖qPow q lam * qProd q α m - a‖ * ‖(qProd q α d)⁻¹‖ := by
                rw [← norm_mul]; exact norm_sub_le _ _
          _ ≤ M⁻¹ + M⁻¹ * 1 := by gcongr
          _ = 2 * M⁻¹ := by ring
    have := mul_lt_mul_of_pos_left haM (inv_pos.mpr ha_pos)
    rwa [← mul_assoc, inv_mul_cancel₀ ha_pos.ne', one_mul, ← one_div] at this
  have hest2 : ∀ (x : Fin s →₀ ℕ) (w : ℂ),
      (2 : ℝ) ^ (-ν₀) * (multiDeg d : ℝ) ^ (-ν₀) < ‖w‖ →
      ‖qPow q lam * qProd q α x * w‖ ≤ 2 * M⁻¹ →
      ‖qProd q α x‖ * M < (1 / ‖qPow q lam‖) * ((2 : ℝ) ^ (ν₀ + 1) * (multiDeg d : ℝ) ^ ν₀) := by
    intro x w hsd hle
    have hbd := hdiv (mul_pos hql_pos (norm_pos_iff.mpr (qProd_ne_zero q α x))) hsd
      (by rwa [← norm_mul, ← norm_mul])
    have := mul_lt_mul_of_pos_left hbd (inv_pos.mpr hql_pos)
    rwa [show ‖qPow q lam‖⁻¹ * (‖qPow q lam‖ * ‖qProd q α x‖ * M) = ‖qProd q α x‖ * M by
      field_simp [hql_pos.ne'], ← one_div] at this
  have hest2p := hest2 p (qProd q α d - 1) hsd3.1 (by
    rw [show qPow q lam * qProd q α p * (qProd q α d - 1) =
      (qPow q lam * qProd q α m - a) - (qPow q lam * qProd q α p - a) by rw [hqprod_m]; ring]
    exact le_trans (norm_sub_le _ _) (by linarith))
  have hest2m := hest2 m ((qProd q α d)⁻¹ - 1) hsd3.2 (by
    rw [show qPow q lam * qProd q α m * ((qProd q α d)⁻¹ - 1) =
      (qPow q lam * qProd q α p - a) - (qPow q lam * qProd q α m - a) by
        rw [hqprod_m]; field_simp [qProd_ne_zero q α d]; ring]
    exact le_trans (norm_sub_le _ _) (by linarith))
  have hscale : C * ((2 : ℝ) ^ (ν₀ + 1) * (multiDeg d : ℝ) ^ ν₀) ≤
      (2 : ℝ) ^ (ν + 1) * (multiDeg d : ℝ) ^ ν := by
    rw [← mul_assoc]
    exact mul_le_mul hC_le (Real.rpow_le_rpow_of_exponent_le hd_deg_ge1 (by linarith))
      (by positivity) (by positivity)
  have hbase_nn : 0 ≤ (2 : ℝ) ^ (ν₀ + 1) * (multiDeg d : ℝ) ^ ν₀ := by positivity
  rw [← hd_deg]
  constructor <;>
  · rw [sWeight_def, max_mul_of_nonneg _ _ hM_pos.le, one_mul]
    refine max_lt (lt_of_lt_of_le hest1 (le_trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      hbase_nn) hscale)) ?_
    first
    | exact lt_of_lt_of_le hest2m (le_trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
        hbase_nn) hscale)
    | exact lt_of_lt_of_le hest2p (le_trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
        hbase_nn) hscale)

/-- Uniform version of `lemma_l1` simultaneously upgrading `SmallDiv1`, `SmallDiv2`,
`SmallDiv3`, and `PairEstimate` for all roots of a polynomial `L` with `L.eval 0 ≠ 0`. -/
theorem lemma_l1_uniform {s : ℕ} {L : Polynomial ℂ} {q lam : ℂ} {α : Fin s → ℂ} {ν₀ : ℝ}
    (hL0 : L.eval 0 ≠ 0) (h3 : SmallDiv3 q α ν₀)
    (h12 : ∀ a, L.eval a = 0 → SmallDiv1 q lam α a ν₀ ∧ SmallDiv2 q lam α a ν₀) :
    ∃ ν ≥ ν₀, SmallDiv3 q α ν ∧
      ∀ a, L.eval a = 0 →
        SmallDiv1 q lam α a ν ∧ SmallDiv2 q lam α a ν ∧ PairEstimate q lam α a ν := by
  classical
  have hLne : L ≠ 0 := fun h0 => hL0 (by rw [h0, Polynomial.eval_zero])
  obtain ⟨ν_r, _, hpair_all⟩ := exists_uniform_finset
    (P := fun a ν => PairEstimate q lam α a ν) (fun _ _ _ hle h => h.mono hle) L.roots.toFinset
    fun a ha => by
      have hev : L.eval a = 0 := (Polynomial.mem_roots hLne).mp (Multiset.mem_toFinset.mp ha)
      have hane : a ≠ 0 := fun h0 => hL0 (by rwa [h0] at hev)
      obtain ⟨ν, _, hpair⟩ := lemma_l1 (q := q) (lam := lam) (α := α) hane
        (fun _ hm => (h12 a hev).1.ne_root hm) h3
      exact ⟨ν, hpair.1, hpair⟩
  refine ⟨max ν₀ ν_r, le_max_left _ _, h3.mono (le_max_left _ _), fun a ha => ?_⟩
  have hmem := Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hLne).mpr ha)
  exact ⟨(h12 a ha).1.mono (le_max_left _ _), (h12 a ha).2.mono (le_max_left _ _),
    (hpair_all a hmem).mono (le_max_right _ _)⟩

private lemma one_le_norm_qProd_of_ge_one {s : ℕ} {q : ℂ} {α : Fin s → ℂ}
    (hq : ∀ i : Fin s, 1 ≤ ‖qPow q (α i)‖) (m : Fin s →₀ ℕ) : 1 ≤ ‖qProd q α m‖ := by
  rw [qProd_def, norm_prod]
  exact Finset.one_le_prod₀ fun i _ => by rw [norm_pow]; exact one_le_pow₀ (hq i)

private lemma norm_qProd_le_one_of_le_one {s : ℕ} {q : ℂ} {α : Fin s → ℂ}
    (hq : ∀ i : Fin s, ‖qPow q (α i)‖ ≤ 1) (m : Fin s →₀ ℕ) : ‖qProd q α m‖ ≤ 1 := by
  rw [qProd_def, norm_prod]
  exact Finset.prod_le_one₀ (fun i _ => norm_nonneg _)
    fun i _ => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hq i)

private lemma sWeight_eq_norm_qProd_of_ge_one {s : ℕ} {q : ℂ} {α : Fin s → ℂ}
    (hq : ∀ i : Fin s, 1 ≤ ‖qPow q (α i)‖) (m : Fin s →₀ ℕ) : sWeight q α m = ‖qProd q α m‖ := by
  rw [sWeight_def, max_eq_right (one_le_norm_qProd_of_ge_one hq m)]

private lemma sWeight_eq_one_of_le_one {s : ℕ} {q : ℂ} {α : Fin s → ℂ}
    (hq : ∀ i : Fin s, ‖qPow q (α i)‖ ≤ 1) (m : Fin s →₀ ℕ) : sWeight q α m = 1 := by
  rw [sWeight_def, max_eq_left (norm_qProd_le_one_of_le_one hq m)]

/-- Remark 1 (first part): when all `|q_i| ≥ 1`, the multiplicative bounds `SmallDiv1` and
`SmallDiv2` hold even for the zero root `a = 0`. -/
theorem remark1_l0 {s : ℕ} {q lam : ℂ} {α : Fin s → ℂ}
    (hq : ∀ i : Fin s, 1 ≤ ‖qPow q (α i)‖) :
    ∃ ν > 0, SmallDiv1 q lam α 0 ν ∧ SmallDiv2 q lam α 0 ν := by
  have hql_pos : 0 < ‖qPow q lam‖ := norm_pos_iff.mpr (qPow_ne_zero q lam)
  obtain ⟨ν, _, hν_pos, h2ν⟩ :=
    exists_rpow_two_neg_le (ν₀ := 1) (C := ‖qPow q lam‖ / 2) zero_lt_one (by positivity)
  have hbound : ∀ m : Fin s →₀ ℕ, m ≠ 0 →
      (2 : ℝ) ^ (-ν) * (multiDeg m : ℝ) ^ (-ν) ≤ ‖qPow q lam‖ / 2 := fun m hm => by
    have hpow : (multiDeg m : ℝ) ^ (-ν) ≤ 1 := by
      simpa using Real.rpow_le_rpow_of_exponent_le (one_le_multiDeg_real hm)
        (show -ν ≤ 0 by linarith)
    calc (2 : ℝ) ^ (-ν) * (multiDeg m : ℝ) ^ (-ν) ≤ (2 : ℝ) ^ (-ν) * 1 :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
      _ ≤ ‖qPow q lam‖ / 2 := by simpa using h2ν
  refine ⟨ν, hν_pos, ⟨hν_pos, fun m hm => ?_⟩, ⟨hν_pos, fun m hm => ?_⟩⟩
  · rw [sub_zero, norm_mul]
    linarith [hbound m hm, le_mul_of_one_le_right hql_pos.le (one_le_norm_qProd_of_ge_one hq m)]
  · rw [zero_mul, zero_sub, norm_neg]; linarith [hbound m hm]

/-- Remark 1 (second part): when all `|q_i| ≥ 1`, the pairwise estimate `PairEstimate` holds
for the zero root `a = 0`. -/
theorem remark1_l1 {s : ℕ} {q lam : ℂ} {α : Fin s → ℂ}
    (hq : ∀ i : Fin s, 1 ≤ ‖qPow q (α i)‖) :
    ∃ ν > 0, PairEstimate q lam α 0 ν := by
  have hql_pos : 0 < ‖qPow q lam‖ := norm_pos_iff.mpr (qPow_ne_zero q lam)
  obtain ⟨ν, _, hν_pos, h2ν⟩ :=
    exists_rpow_two_gt (ν₀ := 1) (C := ‖qPow q lam‖⁻¹) zero_lt_one
  refine ⟨ν, hν_pos, hν_pos,
    fun m _ => mul_ne_zero (qPow_ne_zero q lam) (qProd_ne_zero q α m),
    fun m p _ hpm => ?_⟩
  have hqm_ge : ‖qProd q α p‖ ≤ ‖qProd q α m‖ := by
    rw [← tsub_add_cancel_of_le (le_of_lt hpm), qProd_add, norm_mul]
    exact le_mul_of_one_le_left (norm_nonneg _) (one_le_norm_qProd_of_ge_one hq (m - p))
  have heps_le : epsRoot q lam α 0 m ≤ epsRoot q lam α 0 p := by
    rw [epsRoot_def, epsRoot_def, sub_zero, sub_zero, norm_mul, norm_mul]
    exact inv_anti₀ (mul_pos hql_pos (norm_pos_iff.mpr (qProd_ne_zero q α p)))
      (mul_le_mul_of_nonneg_left hqm_ge hql_pos.le)
  have hsm : sWeight q α m * epsRoot q lam α 0 m = ‖qPow q lam‖⁻¹ := by
    rw [sWeight_eq_norm_qProd_of_ge_one hq m, epsRoot_def, sub_zero, norm_mul, mul_inv]
    field_simp [hql_pos.ne', (norm_pos_iff.mpr (qProd_ne_zero q α m)).ne']
  have hsp : sWeight q α p * epsRoot q lam α 0 m ≤ ‖qPow q lam‖⁻¹ := by
    rw [← hsm, sWeight_eq_norm_qProd_of_ge_one hq p, sWeight_eq_norm_qProd_of_ge_one hq m]
    exact mul_le_mul_of_nonneg_right hqm_ge (by rw [epsRoot_def]; positivity)
  have hdiff_ge1 : (1 : ℝ) ≤ ((multiDeg m - multiDeg p : ℕ) : ℝ) := by
    have hlt := multiDeg_lt_of_lt hpm
    exact_mod_cast (show 1 ≤ multiDeg m - multiDeg p by omega)
  have hrhs : ‖qPow q lam‖⁻¹ < (2 : ℝ) ^ (ν + 1) * ((multiDeg m - multiDeg p : ℕ) : ℝ) ^ ν :=
    calc ‖qPow q lam‖⁻¹ < (2 : ℝ) ^ ν := h2ν
      _ ≤ (2 : ℝ) ^ (ν + 1) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hdiff_ge1 hν_pos.le)
  rw [min_eq_left heps_le]
  exact ⟨hsm ▸ hrhs, lt_of_le_of_lt hsp hrhs⟩

/-! ### Siegel-Type Product Estimate Along Strict Chains (Lemma 4) -/

/-- A strictly decreasing chain `{\bf m}^{(0)} > {\bf m}^{(1)} > \dots > {\bf m}^{(r)} > 0`
of nonzero multi-indices. -/
def IsStrictChain {s : ℕ} {r : ℕ} (ms : Fin (r + 1) → (Fin s →₀ ℕ)) : Prop :=
  (∀ i : Fin (r + 1), ms i ≠ 0) ∧ ∀ i : Fin r, ms i.succ < ms i.castSucc

theorem isStrictChain_iff {s : ℕ} {r : ℕ} (ms : Fin (r + 1) → (Fin s →₀ ℕ)) :
    IsStrictChain ms ↔
      (∀ i : Fin (r + 1), ms i ≠ 0) ∧ ∀ i : Fin r, ms i.succ < ms i.castSucc := by rfl

/-- The constant `N_1(\nu) = 2^{2\nu + 1}` in the Siegel-type chain estimate. -/
noncomputable def N1 (ν : ℝ) : ℝ :=
  (2 : ℝ) ^ (2 * ν + 1)

theorem N1_def (ν : ℝ) : N1 ν = (2 : ℝ) ^ (2 * ν + 1) := by rfl

private lemma N1_pos (ν : ℝ) : 0 < N1 ν := by rw [N1_def]; positivity

private lemma IsStrictChain.strictAnti {s r : ℕ} {ms : Fin (r + 1) → (Fin s →₀ ℕ)}
    (hms : IsStrictChain ms) : StrictAnti ms := by
  intro a b hab
  have hstep : ∀ d : ℕ, ∀ x y : Fin (r + 1), x.val + d + 1 = y.val → ms y < ms x := by
    intro d; induction d with
    | zero =>
      intro x y hxy
      let i : Fin r := ⟨x.val, by omega⟩
      rw [show x = i.castSucc from Fin.ext rfl, show y = i.succ from Fin.ext (by simp [i]; omega)]
      exact hms.2 i
    | succ d ih =>
      intro x y hxy
      let z : Fin (r + 1) := ⟨x.val + d + 1, by omega⟩
      let i : Fin r := ⟨z.val, by have hz := z.isLt; simp only [z] at *; omega⟩
      exact lt_trans (by
        rw [show z = i.castSucc from Fin.ext rfl,
          show y = i.succ from Fin.ext (by simp [i, z]; omega)]
        exact hms.2 i) (ih x z rfl)
  exact hstep (b.val - a.val - 1) a b (by omega)

private lemma IsStrictChain.succAbove {s r : ℕ} {ms : Fin (r + 2) → (Fin s →₀ ℕ)}
    (hms : IsStrictChain ms) (h : Fin (r + 2)) : IsStrictChain (ms ∘ h.succAbove) :=
  ⟨fun i => hms.1 (h.succAbove i),
   fun _ => hms.strictAnti (Fin.succAbove_lt_succAbove_iff.mpr Fin.castSucc_lt_succ)⟩

private lemma prod_gap_insert_interior {r : ℕ} {α : Type*} (g : α → α → ℝ)
    (f : Fin (r + 2) → α) (j : Fin r) :
    (∏ i : Fin r, g (f (j.succ.castSucc.succAbove i.castSucc))
        (f (j.succ.castSucc.succAbove i.succ))) *
      (g (f j.castSucc.castSucc) (f j.succ.castSucc) *
        g (f j.succ.castSucc) (f j.succ.succ)) =
    g (f j.castSucc.castSucc) (f j.succ.succ) *
      ∏ i : Fin (r + 1), g (f i.castSucc) (f i.succ) := by
  let h : Fin (r + 2) := j.succ.castSucc
  have h1 : ∏ i : Fin r, g (f (h.succAbove i.castSucc)) (f (h.succAbove i.succ)) =
      g (f j.castSucc.castSucc) (f j.succ.succ) *
        ∏ i ∈ Finset.univ.erase j, g (f (h.succAbove i.castSucc)) (f (h.succAbove i.succ)) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
      Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by simp [h])),
      Fin.succAbove_of_le_castSucc _ _ le_rfl]
  let e1 : Fin (r + 1) := j.castSucc
  let e2 : Fin (r + 1) := j.succ
  have h2 : ∏ i : Fin (r + 1), g (f i.castSucc) (f i.succ) =
      g (f j.castSucc.castSucc) (f j.succ.castSucc) * g (f j.succ.castSucc) (f j.succ.succ) *
        ∏ i ∈ (Finset.univ.erase e1).erase e2, g (f i.castSucc) (f i.succ) := by
    have ha : e2 ∈ (Finset.univ : Finset (Fin (r + 1))).erase e1 :=
      Finset.mem_erase.mpr ⟨(Fin.ne_of_lt Fin.castSucc_lt_succ).symm, Finset.mem_univ e2⟩
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ e1),
      ← Finset.mul_prod_erase _ _ ha, show e1.succ = j.succ.castSucc from Fin.ext rfl]
    ring
  have hprod_eq :
      ∏ i ∈ Finset.univ.erase j, g (f (h.succAbove i.castSucc)) (f (h.succAbove i.succ)) =
      ∏ i ∈ (Finset.univ.erase e1).erase e2, g (f i.castSucc) (f i.succ) := by
    refine Finset.prod_nbij (fun i => if i < j then i.castSucc else i.succ) ?_ ?_ ?_ ?_
    · intro i hi
      have hne := (Finset.mem_erase.mp hi).1
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      split_ifs with hlt
      · exact ⟨Fin.ne_of_lt (Fin.lt_def.mpr (by simp [e2]; omega)),
          Fin.ne_of_lt (Fin.lt_def.mpr (by simp only [e1, Fin.val_castSucc]; exact hlt))⟩
      · have hgt : j < i := lt_of_le_of_ne (le_of_not_gt hlt) hne.symm
        exact ⟨Fin.ne_of_gt (Fin.lt_def.mpr (by simp [e2]; omega)),
          Fin.ne_of_gt (Fin.lt_def.mpr (by simp [e1]; omega))⟩
    · intro a ha b hb hab
      have ha' := (Finset.mem_erase.mp ha).1; have hb' := (Finset.mem_erase.mp hb).1
      dsimp only at hab; split_ifs at hab with h1' h2' h2'
      · exact Fin.ext (by simpa using congr_arg Fin.val hab)
      · exfalso; have : j < b := lt_of_le_of_ne (le_of_not_gt h2') hb'.symm
        have hv := congr_arg Fin.val hab; simp at hv; omega
      · exfalso; have : j < a := lt_of_le_of_ne (le_of_not_gt h1') ha'.symm
        have hv := congr_arg Fin.val hab; simp at hv; omega
      · exact Fin.ext (by have hv := congr_arg Fin.val hab; simp at hv; omega)
    · intro y hy
      have hy1 := (Finset.mem_erase.mp hy).1
      have hy2 := (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).1
      rcases lt_or_gt_of_ne hy2 with hlt | hgt
      · refine ⟨⟨y.val, by omega⟩, Finset.mem_erase.mpr ⟨Fin.ne_of_lt hlt, Finset.mem_univ _⟩, ?_⟩
        dsimp only; split_ifs with h'
        · exact Fin.ext rfl
        · exfalso; exact h' hlt
      · have hy_gt : j.val + 1 < y.val := by
          have : y.val ≠ j.val + 1 := fun hv => hy1 (Fin.ext hv)
          have : j.val < y.val := hgt; omega
        refine ⟨⟨y.val - 1, by omega⟩,
          Finset.mem_erase.mpr ⟨Fin.ne_of_gt (Fin.lt_def.mpr (by simp; omega)), Finset.mem_univ _⟩,
          ?_⟩
        dsimp only; split_ifs with h'
        · exfalso; have : y.val - 1 < j.val := h'; omega
        · exact Fin.ext (by simp; omega)
    · intro i hi
      have hne := (Finset.mem_erase.mp hi).1
      split_ifs with hlt
      · rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by simp [h]; omega)),
          Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by simp [h]; omega))]; rfl
      · have hgt : j < i := lt_of_le_of_ne (le_of_not_gt hlt) hne.symm
        rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by simp [h]; omega)),
          Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by simp [h]; omega))]; rfl
  rw [h1, h2, hprod_eq]; ring

/-- Siegel-type product estimate along a strictly decreasing multi-index chain (Lemma 4). -/
theorem lemma_l2 {s : ℕ} {q lam a : ℂ} {α : Fin s → ℂ} {ν : ℝ}
    (h1 : SmallDiv1 q lam α a ν) (h2 : SmallDiv2 q lam α a ν)
    (hpair : PairEstimate q lam α a ν)
    {r : ℕ} {ms : Fin (r + 1) → (Fin s →₀ ℕ)} (hms : IsStrictChain ms) :
    ∏ i : Fin (r + 1), sWeight q α (ms i) * epsRoot q lam α a (ms i) <
      (N1 ν) ^ (r + 1) * (multiDeg (ms 0) : ℝ) ^ ν *
        ∏ i : Fin r, ((multiDeg (ms i.castSucc) - multiDeg (ms i.succ) : ℕ) : ℝ) ^ ν := by
  have hν : 0 < ν := h1.1
  induction r with
  | zero =>
    rw [Fin.prod_univ_one]
    simp only [Fin.prod_univ_zero, zero_add, pow_one, mul_one]
    have hm := hms.1 0
    have hm_deg_pos : (0 : ℝ) < (multiDeg (ms 0) : ℝ) :=
      lt_of_lt_of_le zero_lt_one (one_le_multiDeg_real hm)
    have hpos1 : 0 < (2 : ℝ) ^ (-ν) * (multiDeg (ms 0) : ℝ) ^ (-ν) := by positivity
    have hinv_eq : ((2 : ℝ) ^ (-ν) * (multiDeg (ms 0) : ℝ) ^ (-ν))⁻¹ =
        (2 : ℝ) ^ ν * (multiDeg (ms 0) : ℝ) ^ ν := by
      rw [mul_inv, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), inv_inv,
        Real.rpow_neg hm_deg_pos.le, inv_inv]
    have heps_lt : epsRoot q lam α a (ms 0) < (2 : ℝ) ^ ν * (multiDeg (ms 0) : ℝ) ^ ν := by
      rw [epsRoot_def, ← hinv_eq]; exact inv_strictAnti₀ hpos1 (h1.2 (ms 0) hm)
    have hqprod_lt : ‖qProd q α (ms 0)‖ * epsRoot q lam α a (ms 0) <
        (2 : ℝ) ^ ν * (multiDeg (ms 0) : ℝ) ^ ν := by
      have hid : ‖a * (qProd q α (ms 0))⁻¹ - qPow q lam‖ =
          ‖qPow q lam * qProd q α (ms 0) - a‖ * ‖qProd q α (ms 0)‖⁻¹ := by
        rw [show a * (qProd q α (ms 0))⁻¹ - qPow q lam =
          -(qPow q lam * qProd q α (ms 0) - a) * (qProd q α (ms 0))⁻¹ by
            field_simp [qProd_ne_zero q α (ms 0)]; ring, norm_mul, norm_neg, norm_inv]
      rw [show ‖qProd q α (ms 0)‖ * epsRoot q lam α a (ms 0) =
        ‖a * (qProd q α (ms 0))⁻¹ - qPow q lam‖⁻¹ by
          rw [hid, mul_inv, inv_inv, epsRoot_def, mul_comm], ← hinv_eq]
      exact inv_strictAnti₀ hpos1 (h2.2 (ms 0) hm)
    have hlt2 : sWeight q α (ms 0) * epsRoot q lam α a (ms 0) <
        (2 : ℝ) ^ ν * (multiDeg (ms 0) : ℝ) ^ ν := by
      rw [sWeight_def, max_mul_of_nonneg _ _ (by rw [epsRoot_def]; positivity), one_mul]
      exact max_lt heps_lt hqprod_lt
    have hN1 : (2 : ℝ) ^ ν ≤ N1 ν := by
      rw [N1_def]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    exact lt_of_lt_of_le hlt2 (mul_le_mul_of_nonneg_right hN1 (by positivity))
  | succ r ih =>
    obtain ⟨h, _, hh_min⟩ := Finset.exists_min_image Finset.univ
      (fun i : Fin (r + 2) => epsRoot q lam α a (ms i)) Finset.univ_nonempty
    have hN1_pos := N1_pos ν
    have hN1_ge : (2 : ℝ) ^ (ν + 1) ≤ N1 ν := by
      rw [N1_def]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hprod_pos_fn : ∀ k : Fin (r + 2), 0 < ∏ i : Fin (r + 1),
        sWeight q α (ms (k.succAbove i)) * epsRoot q lam α a (ms (k.succAbove i)) := fun k =>
      Finset.prod_pos fun i _ => mul_pos (sWeight_pos q α _) (by
        rw [epsRoot_def, inv_pos, norm_pos_iff, sub_ne_zero]
        exact h1.ne_root (hms.1 (k.succAbove i)))
    have hsh_nn : 0 ≤ sWeight q α (ms h) * epsRoot q lam α a (ms h) :=
      mul_nonneg (sWeight_pos q α _).le (by rw [epsRoot_def]; positivity)
    by_cases hh0 : h = 0
    · subst hh0
      have hIH := ih (hms.succAbove 0)
      have h01 : ms 1 < ms 0 := hms.strictAnti (Fin.lt_def.mpr (by simp))
      have hp0 := (hpair.2.2 (ms 0) (ms 1) (pos_iff_ne_zero.mpr (hms.1 1)) h01).1
      rw [min_eq_left (hh_min 1 (Finset.mem_univ _))] at hp0
      have hdeg01 : (multiDeg (ms 1) : ℝ) ^ ν ≤ (multiDeg (ms 0) : ℝ) ^ ν :=
        Real.rpow_le_rpow (Nat.cast_nonneg _)
          (Nat.cast_le.mpr (le_of_lt (multiDeg_lt_of_lt h01))) hν.le
      have hgap : ∏ i : Fin (r + 1),
            ((multiDeg (ms i.castSucc) - multiDeg (ms i.succ) : ℕ) : ℝ) ^ ν =
          ((multiDeg (ms 0) - multiDeg (ms 1) : ℕ) : ℝ) ^ ν * ∏ i : Fin r,
            ((multiDeg (ms ((0 : Fin (r + 2)).succAbove i.castSucc)) -
              multiDeg (ms ((0 : Fin (r + 2)).succAbove i.succ)) : ℕ) : ℝ) ^ ν := by
        rw [Fin.prod_univ_succ]; rfl
      have htail_nn : 0 ≤ ∏ i : Fin r,
          ((multiDeg (ms ((0 : Fin (r + 2)).succAbove i.castSucc)) -
            multiDeg (ms ((0 : Fin (r + 2)).succAbove i.succ)) : ℕ) : ℝ) ^ ν :=
        Finset.prod_nonneg fun _ _ => by positivity
      dsimp only [Function.comp_apply] at hIH
      rw [Fin.prod_univ_succAbove _ 0, hgap]
      calc _ < ((2 : ℝ) ^ (ν + 1) * ((multiDeg (ms 0) - multiDeg (ms 1) : ℕ) : ℝ) ^ ν) *
            ((N1 ν) ^ (r + 1) * (multiDeg (ms 1) : ℝ) ^ ν * ∏ i : Fin r,
              ((multiDeg (ms ((0 : Fin (r + 2)).succAbove i.castSucc)) -
                multiDeg (ms ((0 : Fin (r + 2)).succAbove i.succ)) : ℕ) : ℝ) ^ ν) :=
            mul_lt_mul'' hp0 hIH hsh_nn (hprod_pos_fn 0).le
        _ ≤ (N1 ν * ((multiDeg (ms 0) - multiDeg (ms 1) : ℕ) : ℝ) ^ ν) *
            ((N1 ν) ^ (r + 1) * (multiDeg (ms 0) : ℝ) ^ ν * ∏ i : Fin r,
              ((multiDeg (ms ((0 : Fin (r + 2)).succAbove i.castSucc)) -
                multiDeg (ms ((0 : Fin (r + 2)).succAbove i.succ)) : ℕ) : ℝ) ^ ν) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hN1_ge (by positivity))
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hdeg01 (pow_nonneg hN1_pos.le _)) htail_nn)
              (mul_nonneg (mul_nonneg (pow_nonneg hN1_pos.le _) (by positivity)) htail_nn)
              (mul_nonneg hN1_pos.le (by positivity))
        _ = _ := by rw [pow_succ]; ring
    · by_cases hhL : h = Fin.last (r + 1)
      · subst hhL
        have hIH := ih (hms.succAbove (Fin.last (r + 1)))
        dsimp only [Function.comp_apply] at hIH
        simp only [Fin.succAbove_last, Fin.castSucc_zero] at hIH
        have hpL := (hpair.2.2 (ms (Fin.last r).castSucc) (ms (Fin.last (r + 1)))
          (pos_iff_ne_zero.mpr (hms.1 _)) (hms.2 (Fin.last r))).2
        rw [min_eq_right (hh_min (Fin.last r).castSucc (Finset.mem_univ _))] at hpL
        have hgap : ∏ i : Fin (r + 1),
              ((multiDeg (ms i.castSucc) - multiDeg (ms i.succ) : ℕ) : ℝ) ^ ν =
            (∏ i : Fin r, ((multiDeg (ms i.castSucc.castSucc) -
              multiDeg (ms i.succ.castSucc) : ℕ) : ℝ) ^ ν) *
              ((multiDeg (ms (Fin.last r).castSucc) -
                multiDeg (ms (Fin.last (r + 1))) : ℕ) : ℝ) ^ ν := by
          rw [Fin.prod_univ_castSucc, Fin.succ_last]
          rfl
        have htail_nn : 0 ≤ (N1 ν) ^ (r + 1) * (multiDeg (ms 0) : ℝ) ^ ν *
            ∏ i : Fin r, ((multiDeg (ms i.castSucc.castSucc) -
              multiDeg (ms i.succ.castSucc) : ℕ) : ℝ) ^ ν :=
          mul_nonneg (mul_nonneg (pow_nonneg hN1_pos.le _) (by positivity))
            (Finset.prod_nonneg fun _ _ => by positivity)
        have hprod_posL : 0 < ∏ i : Fin (r + 1),
            sWeight q α (ms i.castSucc) * epsRoot q lam α a (ms i.castSucc) := by
          simpa only [Fin.succAbove_last] using hprod_pos_fn (Fin.last (r + 1))
        rw [Fin.prod_univ_succAbove _ (Fin.last (r + 1)), hgap]
        simp only [Fin.succAbove_last]
        calc _ < ((2 : ℝ) ^ (ν + 1) * ((multiDeg (ms (Fin.last r).castSucc) -
                multiDeg (ms (Fin.last (r + 1))) : ℕ) : ℝ) ^ ν) *
              ((N1 ν) ^ (r + 1) * (multiDeg (ms 0) : ℝ) ^ ν *
                ∏ i : Fin r, ((multiDeg (ms i.castSucc.castSucc) -
                  multiDeg (ms i.succ.castSucc) : ℕ) : ℝ) ^ ν) :=
              mul_lt_mul'' hpL hIH hsh_nn hprod_posL.le
          _ ≤ (N1 ν * ((multiDeg (ms (Fin.last r).castSucc) -
                multiDeg (ms (Fin.last (r + 1))) : ℕ) : ℝ) ^ ν) *
              ((N1 ν) ^ (r + 1) * (multiDeg (ms 0) : ℝ) ^ ν *
                ∏ i : Fin r, ((multiDeg (ms i.castSucc.castSucc) -
                  multiDeg (ms i.succ.castSucc) : ℕ) : ℝ) ^ ν) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hN1_ge (by positivity))
                htail_nn
          _ = _ := by rw [pow_succ]; ring
      · have hh_pos : 0 < h.val := Nat.pos_of_ne_zero fun hv => hh0 (Fin.ext hv)
        have hh_lt : h.val < r + 1 :=
          Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp h.isLt) fun hv => hhL (Fin.ext hv)
        let j : Fin r := ⟨h.val - 1, by omega⟩
        have hh_eq : h = j.succ.castSucc := Fin.ext (by simp [j]; omega)
        rw [hh_eq] at hh_min hsh_nn
        have hIH := ih (hms.succAbove j.succ.castSucc)
        dsimp only [Function.comp_apply] at hIH
        rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by simp)), Fin.castSucc_zero] at hIH
        have hlt1 : ms j.succ.castSucc < ms j.castSucc.castSucc :=
          hms.strictAnti (Fin.lt_def.mpr (by simp))
        have hlt2 : ms j.succ.succ < ms j.succ.castSucc :=
          hms.strictAnti (Fin.lt_def.mpr (by simp))
        have hd1 := multiDeg_lt_of_lt hlt1; have hd2 := multiDeg_lt_of_lt hlt2
        set A : ℝ := ((multiDeg (ms j.castSucc.castSucc) -
          multiDeg (ms j.succ.castSucc) : ℕ) : ℝ)
        set B : ℝ := ((multiDeg (ms j.succ.castSucc) - multiDeg (ms j.succ.succ) : ℕ) : ℝ)
        have hA_pos : 0 < A := Nat.cast_pos.mpr (by omega)
        have hB_pos : 0 < B := Nat.cast_pos.mpr (by omega)
        have hAB : ((multiDeg (ms j.castSucc.castSucc) -
            multiDeg (ms j.succ.succ) : ℕ) : ℝ) = A + B := by
          simp only [A, B, ← Nat.cast_add]
          exact congr_arg Nat.cast (by omega)
        have hpm_min : sWeight q α (ms j.succ.castSucc) * epsRoot q lam α a (ms j.succ.castSucc) <
            (2 : ℝ) ^ (ν + 1) * (min A B) ^ ν := by
          rcases le_total A B with hle | hle
          · rw [min_eq_left hle]
            have := (hpair.2.2 _ _ (pos_iff_ne_zero.mpr (hms.1 _)) hlt1).2
            rwa [min_eq_right (hh_min j.castSucc.castSucc (Finset.mem_univ _))] at this
          · rw [min_eq_right hle]
            have := (hpair.2.2 _ _ (pos_iff_ne_zero.mpr (hms.1 _)) hlt2).1
            rwa [min_eq_left (hh_min j.succ.succ (Finset.mem_univ _))] at this
        have hgap := prod_gap_insert_interior
          (fun x y : ℕ => ((x - y : ℕ) : ℝ) ^ ν) (fun i => multiDeg (ms i)) j
        simp only [hAB] at hgap
        have hAB_rpow : (A + B) ^ ν * (min A B) ^ ν ≤ (2 : ℝ) ^ ν * (A ^ ν * B ^ ν) := by
          have hineq : (A + B) * min A B ≤ 2 * (A * B) := by
            rcases le_total A B with hle | hle
            · rw [min_eq_left hle]; nlinarith
            · rw [min_eq_right hle]; nlinarith
          have h1' := Real.rpow_le_rpow (by positivity) hineq hν.le
          rwa [Real.mul_rpow (by positivity) (by positivity),
            Real.mul_rpow (by norm_num) (by positivity),
            Real.mul_rpow hA_pos.le hB_pos.le] at h1'
        have hstep : (2 : ℝ) ^ (ν + 1) * ((A + B) ^ ν * (min A B) ^ ν) ≤
            N1 ν * (A ^ ν * B ^ ν) := by
          calc _ ≤ (2 : ℝ) ^ (ν + 1) * ((2 : ℝ) ^ ν * (A ^ ν * B ^ ν)) :=
                mul_le_mul_of_nonneg_left hAB_rpow (by positivity)
            _ = N1 ν * (A ^ ν * B ^ ν) := by
                rw [← mul_assoc, N1_def, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
                congr 2; ring
        have hAB_pos : 0 < A ^ ν * B ^ ν := by positivity
        have hmul_AB := mul_lt_mul_of_pos_right
          (mul_lt_mul'' hpm_min hIH hsh_nn (hprod_pos_fn j.succ.castSucc).le) hAB_pos
        have htail_nn : 0 ≤ (N1 ν) ^ (r + 1) * (multiDeg (ms 0) : ℝ) ^ ν *
            ∏ i : Fin (r + 1),
              ((multiDeg (ms i.castSucc) - multiDeg (ms i.succ) : ℕ) : ℝ) ^ ν :=
          mul_nonneg (mul_nonneg (pow_nonneg hN1_pos.le _) (by positivity))
            (Finset.prod_nonneg fun _ _ => by positivity)
        have hrhs_le : ((2 : ℝ) ^ (ν + 1) * (min A B) ^ ν) *
            ((N1 ν) ^ (r + 1) * (multiDeg (ms 0) : ℝ) ^ ν *
              ∏ i : Fin r, ((multiDeg (ms (j.succ.castSucc.succAbove i.castSucc)) -
                multiDeg (ms (j.succ.castSucc.succAbove i.succ)) : ℕ) : ℝ) ^ ν) *
            (A ^ ν * B ^ ν) ≤
            ((N1 ν) ^ (r + 2) * (multiDeg (ms 0) : ℝ) ^ ν *
              ∏ i : Fin (r + 1),
                ((multiDeg (ms i.castSucc) - multiDeg (ms i.succ) : ℕ) : ℝ) ^ ν) *
            (A ^ ν * B ^ ν) := by
          calc _ = ((2 : ℝ) ^ (ν + 1) * (min A B) ^ ν) *
                ((N1 ν) ^ (r + 1) * (multiDeg (ms 0) : ℝ) ^ ν) *
                ((∏ i : Fin r, ((multiDeg (ms (j.succ.castSucc.succAbove i.castSucc)) -
                    multiDeg (ms (j.succ.castSucc.succAbove i.succ)) : ℕ) : ℝ) ^ ν) *
                  (A ^ ν * B ^ ν)) := by ring
            _ = ((2 : ℝ) ^ (ν + 1) * ((A + B) ^ ν * (min A B) ^ ν)) *
                ((N1 ν) ^ (r + 1) * (multiDeg (ms 0) : ℝ) ^ ν * ∏ i : Fin (r + 1),
                  ((multiDeg (ms i.castSucc) - multiDeg (ms i.succ) : ℕ) : ℝ) ^ ν) := by
                rw [hgap]; ring
            _ ≤ (N1 ν * (A ^ ν * B ^ ν)) *
                ((N1 ν) ^ (r + 1) * (multiDeg (ms 0) : ℝ) ^ ν * ∏ i : Fin (r + 1),
                  ((multiDeg (ms i.castSucc) - multiDeg (ms i.succ) : ℕ) : ℝ) ^ ν) :=
                mul_le_mul_of_nonneg_right hstep htail_nn
            _ = _ := by rw [pow_succ]; ring
        rw [Fin.prod_univ_succAbove _ j.succ.castSucc]
        exact lt_of_mul_lt_mul_right (lt_of_lt_of_le hmul_AB hrhs_le) hAB_pos.le

/-! ### Chain Estimates for `L` (Corollary 1, Remark 2, and Theorem 1 bis) -/

/-- The chain estimate for a polynomial `L` of degree at most `n` with exponent `ν > 0`:
`L(q^\lambda {\bf q}^{\bf m}) ≠ 0` for all `m ≠ 0`, and for every strictly decreasing
multi-index chain `ms`,
`\prod_i s_{{\bf m}^{(i)}}^n \epsilon_{{\bf m}^{(i)}} \le
(N_1(\nu)^{r+1} |{\bf m}^{(0)}|^\nu \prod_i (|{\bf m}^{(i-1)}| - |{\bf m}^{(i)}|)^\nu)^n`. -/
def HasChainEstimate {s : ℕ} (L : Polynomial ℂ) (q lam : ℂ) (α : Fin s → ℂ)
    (n : ℕ) (ν : ℝ) : Prop :=
  0 < ν ∧
    (∀ m : Fin s →₀ ℕ, m ≠ 0 → L.eval (qPow q lam * qProd q α m) ≠ 0) ∧
    ∀ (r : ℕ) (ms : Fin (r + 1) → (Fin s →₀ ℕ)), IsStrictChain ms →
      ∏ i : Fin (r + 1), sWeight q α (ms i) ^ n * epsL L q lam α (ms i) ≤
        ((N1 ν) ^ (r + 1) * (multiDeg (ms 0) : ℝ) ^ ν *
          ∏ i : Fin r, ((multiDeg (ms i.castSucc) - multiDeg (ms i.succ) : ℕ) : ℝ) ^ ν) ^ n

theorem hasChainEstimate_iff {s : ℕ} (L : Polynomial ℂ) (q lam : ℂ) (α : Fin s → ℂ)
    (n : ℕ) (ν : ℝ) :
    HasChainEstimate L q lam α n ν ↔
      0 < ν ∧
        (∀ m : Fin s →₀ ℕ, m ≠ 0 → L.eval (qPow q lam * qProd q α m) ≠ 0) ∧
        ∀ (r : ℕ) (ms : Fin (r + 1) → (Fin s →₀ ℕ)), IsStrictChain ms →
          ∏ i : Fin (r + 1), sWeight q α (ms i) ^ n * epsL L q lam α (ms i) ≤
            ((N1 ν) ^ (r + 1) * (multiDeg (ms 0) : ℝ) ^ ν *
              ∏ i : Fin r,
                ((multiDeg (ms i.castSucc) - multiDeg (ms i.succ) : ℕ) : ℝ) ^ ν) ^ n := by rfl

private def RootChainBound {s : ℕ} (q lam a : ℂ) (α : Fin s → ℂ) (ν : ℝ) : Prop :=
  0 < ν ∧
    (∀ m : Fin s →₀ ℕ, m ≠ 0 → qPow q lam * qProd q α m ≠ a) ∧
    ∀ (r : ℕ) (ms : Fin (r + 1) → (Fin s →₀ ℕ)), IsStrictChain ms →
      ∏ i : Fin (r + 1), sWeight q α (ms i) * epsRoot q lam α a (ms i) <
        (N1 ν) ^ (r + 1) * (multiDeg (ms 0) : ℝ) ^ ν *
          ∏ i : Fin r, ((multiDeg (ms i.castSucc) - multiDeg (ms i.succ) : ℕ) : ℝ) ^ ν

private lemma chainRHS_mono {s r : ℕ} {ms : Fin (r + 1) → (Fin s →₀ ℕ)} (hms : IsStrictChain ms)
    {ν₁ ν₂ : ℝ} (hν : ν₁ ≤ ν₂) :
    (N1 ν₁) ^ (r + 1) * (multiDeg (ms 0) : ℝ) ^ ν₁ *
        ∏ i : Fin r, ((multiDeg (ms i.castSucc) - multiDeg (ms i.succ) : ℕ) : ℝ) ^ ν₁ ≤
      (N1 ν₂) ^ (r + 1) * (multiDeg (ms 0) : ℝ) ^ ν₂ *
        ∏ i : Fin r, ((multiDeg (ms i.castSucc) - multiDeg (ms i.succ) : ℕ) : ℝ) ^ ν₂ := by
  have hN1 : N1 ν₁ ≤ N1 ν₂ := by
    rw [N1_def, N1_def]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hprod : ∏ i : Fin r, ((multiDeg (ms i.castSucc) - multiDeg (ms i.succ) : ℕ) : ℝ) ^ ν₁ ≤
      ∏ i : Fin r, ((multiDeg (ms i.castSucc) - multiDeg (ms i.succ) : ℕ) : ℝ) ^ ν₂ :=
    Finset.prod_le_prod₀ (fun _ _ => by positivity) fun i _ => by
      have hlt := multiDeg_lt_of_lt (hms.2 i)
      exact Real.rpow_le_rpow_of_exponent_le
        (by exact_mod_cast (show 1 ≤ multiDeg (ms i.castSucc) - multiDeg (ms i.succ) by omega)) hν
  exact mul_le_mul
    (mul_le_mul (pow_le_pow_left₀ (N1_pos ν₁).le hN1 _)
      (Real.rpow_le_rpow_of_exponent_le (one_le_multiDeg_real (hms.1 0)) hν)
      (by positivity) (pow_nonneg (N1_pos ν₂).le _))
    hprod (Finset.prod_nonneg fun _ _ => by positivity)
    (mul_nonneg (pow_nonneg (N1_pos ν₂).le _) (by positivity))

private lemma chainRHS_gt_one {s r : ℕ} {ms : Fin (r + 1) → (Fin s →₀ ℕ)} (hms : IsStrictChain ms)
    {ν : ℝ} (hν : 0 < ν) :
    1 < (N1 ν) ^ (r + 1) * (multiDeg (ms 0) : ℝ) ^ ν *
      ∏ i : Fin r, ((multiDeg (ms i.castSucc) - multiDeg (ms i.succ) : ℕ) : ℝ) ^ ν := by
  have hN1 : 1 < N1 ν := by rw [N1_def]; exact Real.one_lt_rpow (by norm_num) (by linarith)
  have h1 : 1 < (N1 ν) ^ (r + 1) * (multiDeg (ms 0) : ℝ) ^ ν :=
    lt_of_lt_of_le (one_lt_pow₀ hN1 (Nat.succ_ne_zero r))
      (le_mul_of_one_le_right (pow_nonneg (N1_pos ν).le _)
        (Real.one_le_rpow (one_le_multiDeg_real (hms.1 0)) hν.le))
  have hprod : 1 ≤ ∏ i : Fin r,
      ((multiDeg (ms i.castSucc) - multiDeg (ms i.succ) : ℕ) : ℝ) ^ ν :=
    Finset.one_le_prod₀ fun i _ => by
      have hlt := multiDeg_lt_of_lt (hms.2 i)
      exact Real.one_le_rpow
        (by exact_mod_cast (show 1 ≤ multiDeg (ms i.castSucc) - multiDeg (ms i.succ) by omega))
        hν.le
  exact lt_of_lt_of_le h1 (le_mul_of_one_le_right (by linarith) hprod)

private lemma RootChainBound.mono {s : ℕ} {q lam a : ℂ} {α : Fin s → ℂ} {ν₁ ν₂ : ℝ}
    (h : RootChainBound q lam a α ν₁) (hν : ν₁ ≤ ν₂) : RootChainBound q lam a α ν₂ :=
  ⟨lt_of_lt_of_le h.1 hν, h.2.1,
    fun _ _ hms => lt_of_lt_of_le (h.2.2 _ _ hms) (chainRHS_mono hms hν)⟩

private lemma rootChainBound_of_unif_bound {s : ℕ} {q lam a : ℂ} {α : Fin s → ℂ} {C : ℝ}
    (hC : 0 < C)
    (hne : ∀ m : Fin s →₀ ℕ, m ≠ 0 → qPow q lam * qProd q α m ≠ a)
    (hbd : ∀ m : Fin s →₀ ℕ, m ≠ 0 → sWeight q α m * epsRoot q lam α a m ≤ C) :
    ∃ ν > 0, RootChainBound q lam a α ν := by
  obtain ⟨ν, _, hν_pos, h2ν⟩ := exists_rpow_two_gt (ν₀ := 1) (C := C) zero_lt_one
  refine ⟨ν, hν_pos, hν_pos, hne, fun r ms hms => ?_⟩
  have hCN1 : C < N1 ν := by
    rw [N1_def]
    exact lt_of_lt_of_le h2ν (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
  have hprod_le : ∏ i : Fin (r + 1), sWeight q α (ms i) * epsRoot q lam α a (ms i) ≤
      C ^ (r + 1) := by
    calc _ ≤ ∏ _i : Fin (r + 1), C := Finset.prod_le_prod₀
            (fun i _ => mul_nonneg (sWeight_pos q α _).le (by rw [epsRoot_def]; positivity))
            (fun i _ => hbd (ms i) (hms.1 i))
      _ = C ^ (r + 1) := by simp
  have h1 : (N1 ν) ^ (r + 1) ≤ (N1 ν) ^ (r + 1) * (multiDeg (ms 0) : ℝ) ^ ν :=
    le_mul_of_one_le_right (pow_nonneg (N1_pos ν).le _)
      (Real.one_le_rpow (one_le_multiDeg_real (hms.1 0)) hν_pos.le)
  have hgap : 1 ≤ ∏ i : Fin r,
      ((multiDeg (ms i.castSucc) - multiDeg (ms i.succ) : ℕ) : ℝ) ^ ν :=
    Finset.one_le_prod₀ fun i _ => by
      have hlt := multiDeg_lt_of_lt (hms.2 i)
      exact Real.one_le_rpow
        (by exact_mod_cast (show 1 ≤ multiDeg (ms i.castSucc) - multiDeg (ms i.succ) by omega))
        hν_pos.le
  exact lt_of_le_of_lt hprod_le (lt_of_lt_of_le (pow_lt_pow_left₀ hCN1 hC.le (Nat.succ_ne_zero r))
    (le_trans h1 (le_mul_of_one_le_right (mul_nonneg (pow_nonneg (N1_pos ν).le _) (by positivity))
      hgap)))

private lemma rootChainBound_of_diophantine {s : ℕ} {q lam a : ℂ} {α : Fin s → ℂ} {c ν₀ : ℝ}
    (ha : a ≠ 0) (hD_self : DiophantineCond q lam α (qPow q lam) c ν₀)
    (hD_a : DiophantineCond q lam α a c ν₀) :
    ∃ ν > 0, RootChainBound q lam a α ν := by
  obtain ⟨ν_self, _, h3⟩ := lemma_l0_self hD_self
  obtain ⟨ν_a, _, h1, h2⟩ := lemma_l0_root ha hD_a
  obtain ⟨ν_p, _, hpair⟩ := lemma_l1 (q := q) (lam := lam) (α := α) ha
    (fun _ hm => h1.ne_root hm) h3
  let ν := max (max ν_self ν_a) ν_p
  have hν1 := h1.mono (le_trans (le_max_right ν_self ν_a) (le_max_left _ ν_p))
  have hν2 := h2.mono (le_trans (le_max_right ν_self ν_a) (le_max_left _ ν_p))
  have hνp := hpair.mono (le_max_right (max ν_self ν_a) ν_p)
  exact ⟨ν, hν1.1, hν1.1, fun _ hm => hν1.ne_root hm, fun _ _ hms => lemma_l2 hν1 hν2 hνp hms⟩

private lemma norm_multiset_prod (S : Multiset ℂ) : ‖S.prod‖ = (S.map norm).prod := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons a S ih => simp [ih]

private lemma multiset_prod_finset_prod {ι : Type*} (t : Finset ι) (S : Multiset ℂ)
    (f : ℂ → ι → ℝ) :
    ∏ i ∈ t, (S.map (fun a => f a i)).prod = (S.map (fun a => ∏ i ∈ t, f a i)).prod := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons a S ih => simp only [Multiset.map_cons, Multiset.prod_cons, Finset.prod_mul_distrib, ih]

private lemma multiset_prod_lt_pow {S : Multiset ℂ} {g : ℂ → ℝ} {B : ℝ}
    (hS : S ≠ 0) (hg_nn : ∀ a ∈ S, 0 ≤ g a) (hg_lt : ∀ a ∈ S, g a < B) :
    (S.map g).prod < B ^ S.card := by
  induction S using Multiset.induction_on with
  | empty => exact (hS rfl).elim
  | @cons a S ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ']
    have ha_lt := hg_lt a (Multiset.mem_cons_self a S)
    have ha_nn := hg_nn a (Multiset.mem_cons_self a S)
    by_cases hSe : S = 0
    · subst hSe; simp [ha_lt]
    · exact mul_lt_mul'' ha_lt
        (ih hSe (fun x hx => hg_nn x (Multiset.mem_cons_of_mem hx))
          (fun x hx => hg_lt x (Multiset.mem_cons_of_mem hx)))
        ha_nn (Multiset.prod_nonneg fun r hr => by
          rcases Multiset.mem_map.mp hr with ⟨x, hx, rfl⟩
          exact hg_nn x (Multiset.mem_cons_of_mem hx))

private lemma hasChainEstimate_of_rootChainBound {s : ℕ} {L : Polynomial ℂ} {q lam : ℂ}
    {α : Fin s → ℂ} {n : ℕ}
    (hmonic : L.Monic) (hdeg : L.natDegree ≤ n)
    (hwt : L.natDegree = n ∨ ∀ i : Fin s, ‖qPow q (α i)‖ ≤ 1)
    (hroots : ∀ a, L.eval a = 0 → ∃ ν > 0, RootChainBound q lam a α ν) :
    ∃ ν > 0, HasChainEstimate L q lam α n ν ∧
      (1 ≤ n → ∀ (r : ℕ) (ms : Fin (r + 1) → (Fin s →₀ ℕ)), IsStrictChain ms →
        ∏ i : Fin (r + 1), sWeight q α (ms i) ^ n * epsL L q lam α (ms i) <
          ((N1 ν) ^ (r + 1) * (multiDeg (ms 0) : ℝ) ^ ν *
            ∏ i : Fin r,
              ((multiDeg (ms i.castSucc) - multiDeg (ms i.succ) : ℕ) : ℝ) ^ ν) ^ n) := by
  classical
  have hcard : L.roots.card = L.natDegree := (IsAlgClosed.splits L).natDegree_eq_card_roots.symm
  have hprod_L : L = (L.roots.map fun a => Polynomial.X - Polynomial.C a).prod :=
    (Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmonic hcard).symm
  obtain ⟨ν, hν_pos, hall⟩ := exists_uniform_finset
    (P := fun a ν => RootChainBound q lam a α ν) (fun _ _ _ hle h => h.mono hle) L.roots.toFinset
    fun a ha => hroots a ((Polynomial.mem_roots hmonic.ne_zero).mp (Multiset.mem_toFinset.mp ha))
  have hall_root : ∀ a ∈ L.roots, RootChainBound q lam a α ν :=
    fun a ha => hall a (Multiset.mem_toFinset.mpr ha)
  have heval_prod : ∀ x : ℂ, L.eval x = (L.roots.map fun a => x - a).prod := fun x => by
    conv_lhs => rw [hprod_L]
    rw [Polynomial.eval_multiset_prod, Multiset.map_map]
    exact congr_arg Multiset.prod (Multiset.map_congr rfl fun a _ => by simp)
  have hne_L : ∀ m : Fin s →₀ ℕ, m ≠ 0 → L.eval (qPow q lam * qProd q α m) ≠ 0 := fun m hm => by
    rw [heval_prod]
    exact Multiset.prod_ne_zero fun h0 => by
      rcases Multiset.mem_map.mp h0 with ⟨a, ha, hsub⟩
      exact (hall_root a ha).2.1 m hm (sub_eq_zero.mp hsub)
  have heps_prod : ∀ m : Fin s →₀ ℕ,
      sWeight q α m ^ n * epsL L q lam α m =
        (L.roots.map fun a => sWeight q α m * epsRoot q lam α a m).prod := fun m => by
    have hsw : sWeight q α m ^ n = sWeight q α m ^ L.roots.card := by
      rw [hcard]; rcases hwt with rfl | hle1
      · rfl
      · rw [sWeight_eq_one_of_le_one hle1 m, one_pow, one_pow]
    have hnorm : ‖L.eval (qPow q lam * qProd q α m)‖ =
        (L.roots.map fun a => ‖qPow q lam * qProd q α m - a‖).prod := by
      rw [heval_prod, norm_multiset_prod, Multiset.map_map]; rfl
    have hinv : epsL L q lam α m = (L.roots.map fun a => epsRoot q lam α a m).prod := by
      rw [epsL_def, hnorm]; generalize L.roots = S
      induction S using Multiset.induction_on with
      | empty => simp
      | cons a S ih => simp only [Multiset.map_cons, Multiset.prod_cons, mul_inv, epsRoot_def, ih]
    rw [hsw, hinv]; generalize L.roots = S
    induction S using Multiset.induction_on with
    | empty => simp
    | cons a S ih =>
      simp only [Multiset.card_cons, Multiset.map_cons, Multiset.prod_cons, pow_succ', ← ih]; ring
  have hmain : ∀ (r : ℕ) (ms : Fin (r + 1) → (Fin s →₀ ℕ)), IsStrictChain ms →
      ∏ i : Fin (r + 1), sWeight q α (ms i) ^ n * epsL L q lam α (ms i) ≤
        ((N1 ν) ^ (r + 1) * (multiDeg (ms 0) : ℝ) ^ ν *
          ∏ i : Fin r, ((multiDeg (ms i.castSucc) - multiDeg (ms i.succ) : ℕ) : ℝ) ^ ν) ^ n ∧
      (1 ≤ n → ∏ i : Fin (r + 1), sWeight q α (ms i) ^ n * epsL L q lam α (ms i) <
        ((N1 ν) ^ (r + 1) * (multiDeg (ms 0) : ℝ) ^ ν *
          ∏ i : Fin r, ((multiDeg (ms i.castSucc) - multiDeg (ms i.succ) : ℕ) : ℝ) ^ ν) ^ n) := by
    intro r ms hms
    set B := (N1 ν) ^ (r + 1) * (multiDeg (ms 0) : ℝ) ^ ν *
      ∏ i : Fin r, ((multiDeg (ms i.castSucc) - multiDeg (ms i.succ) : ℕ) : ℝ) ^ ν
    have hB_gt1 : 1 < B := chainRHS_gt_one hms hν_pos
    rw [show ∏ i : Fin (r + 1), sWeight q α (ms i) ^ n * epsL L q lam α (ms i) =
      (L.roots.map fun a => ∏ i : Fin (r + 1), sWeight q α (ms i) * epsRoot q lam α a (ms i)).prod
      by simp_rw [heps_prod]; exact multiset_prod_finset_prod Finset.univ L.roots _]
    by_cases hre : L.roots = 0
    · rw [hre, Multiset.map_zero, Multiset.prod_zero]
      exact ⟨one_le_pow₀ hB_gt1.le, fun hn => one_lt_pow₀ hB_gt1 (by omega)⟩
    · have hlt1 : (L.roots.map fun a =>
          ∏ i : Fin (r + 1), sWeight q α (ms i) * epsRoot q lam α a (ms i)).prod <
          B ^ L.roots.card :=
        multiset_prod_lt_pow hre
          (fun _ _ => Finset.prod_nonneg fun _ _ =>
            mul_nonneg (sWeight_pos q α _).le (by rw [epsRoot_def]; positivity))
          (fun a ha => (hall_root a ha).2.2 r ms hms)
      have hlt2 : B ^ L.roots.card ≤ B ^ n := by
        rw [hcard]; exact pow_le_pow_right₀ hB_gt1.le hdeg
      have hlt : (L.roots.map fun a =>
          ∏ i : Fin (r + 1), sWeight q α (ms i) * epsRoot q lam α a (ms i)).prod < B ^ n :=
        lt_of_lt_of_le hlt1 hlt2
      exact ⟨hlt.le, fun _ => hlt⟩
  exact ⟨ν, hν_pos, ⟨hν_pos, hne_L, fun r ms hms => (hmain r ms hms).1⟩,
    fun hn r ms hms => (hmain r ms hms).2 hn⟩

/-- Corollary 1: for a monic polynomial `L` of degree `n` with `L.eval 0 ≠ 0`, the Diophantine
condition on `q^\lambda` and all roots of `L` yields `HasChainEstimate L q lam α n ν`. -/
theorem corollary_cor1 {s : ℕ} {L : Polynomial ℂ} {q lam : ℂ} {α : Fin s → ℂ}
    {n : ℕ} {c ν₀ : ℝ}
    (hmonic : L.Monic) (hdeg : L.natDegree = n) (hL0 : L.eval 0 ≠ 0)
    (hD : ∀ a, (a = qPow q lam ∨ L.eval a = 0) → DiophantineCond q lam α a c ν₀) :
    ∃ ν > 0, HasChainEstimate L q lam α n ν := by
  obtain ⟨ν, hν, hce, _⟩ := hasChainEstimate_of_rootChainBound (n := n) hmonic hdeg.le
    (Or.inl hdeg) fun a ha =>
      rootChainBound_of_diophantine (fun h0 => hL0 (h0 ▸ ha)) (hD _ (Or.inl rfl)) (hD a (Or.inr ha))
  exact ⟨ν, hν, hce⟩

/-- Strict form of Corollary 1 when `1 ≤ n`. -/
theorem corollary_cor1_strict {s : ℕ} {L : Polynomial ℂ} {q lam : ℂ} {α : Fin s → ℂ}
    {n : ℕ} {c ν₀ : ℝ}
    (hmonic : L.Monic) (hdeg : L.natDegree = n) (hn : 1 ≤ n) (hL0 : L.eval 0 ≠ 0)
    (hD : ∀ a, (a = qPow q lam ∨ L.eval a = 0) → DiophantineCond q lam α a c ν₀) :
    ∃ ν > 0,
      (∀ m : Fin s →₀ ℕ, m ≠ 0 → L.eval (qPow q lam * qProd q α m) ≠ 0) ∧
      ∀ (r : ℕ) (ms : Fin (r + 1) → (Fin s →₀ ℕ)), IsStrictChain ms →
        ∏ i : Fin (r + 1), sWeight q α (ms i) ^ n * epsL L q lam α (ms i) <
          ((N1 ν) ^ (r + 1) * (multiDeg (ms 0) : ℝ) ^ ν *
            ∏ i : Fin r,
              ((multiDeg (ms i.castSucc) - multiDeg (ms i.succ) : ℕ) : ℝ) ^ ν) ^ n := by
  obtain ⟨ν, hν, hce, hstrict⟩ := hasChainEstimate_of_rootChainBound (n := n) hmonic hdeg.le
    (Or.inl hdeg) fun a ha =>
      rootChainBound_of_diophantine (fun h0 => hL0 (h0 ▸ ha)) (hD _ (Or.inl rfl)) (hD a (Or.inr ha))
  exact ⟨ν, hν, hce.2.1, hstrict hn⟩

/-- Remark 2 (first part): when all `|q_i| ≥ 1`, `HasChainEstimate` holds for monic `L` of
degree `n` even when `L.eval 0 = 0`, requiring the Diophantine condition only for `q^\lambda`
and the nonzero roots of `L`. -/
theorem remark2_ge_one {s : ℕ} {L : Polynomial ℂ} {q lam : ℂ} {α : Fin s → ℂ}
    {n : ℕ} {c ν₀ : ℝ}
    (hmonic : L.Monic) (hdeg : L.natDegree = n)
    (hq : ∀ i : Fin s, 1 ≤ ‖qPow q (α i)‖)
    (hD : ∀ a, (a = qPow q lam ∨ (L.eval a = 0 ∧ a ≠ 0)) → DiophantineCond q lam α a c ν₀) :
    ∃ ν > 0, HasChainEstimate L q lam α n ν := by
  obtain ⟨ν, hν, hce, _⟩ := hasChainEstimate_of_rootChainBound (n := n) hmonic hdeg.le
    (Or.inl hdeg) fun a ha => by
      by_cases ha0 : a = 0
      · subst ha0
        obtain ⟨ν₁, _, h1, h2⟩ := remark1_l0 (q := q) (lam := lam) hq
        obtain ⟨ν₂, _, hp⟩ := remark1_l1 (q := q) (lam := lam) hq
        have h1' := h1.mono (le_max_left ν₁ ν₂)
        have h2' := h2.mono (le_max_left ν₁ ν₂)
        have hp' := hp.mono (le_max_right ν₁ ν₂)
        exact ⟨max ν₁ ν₂, h1'.1, h1'.1, fun _ hm => h1'.ne_root hm,
          fun _ _ hms => lemma_l2 h1' h2' hp' hms⟩
      · exact rootChainBound_of_diophantine ha0 (hD _ (Or.inl rfl)) (hD a (Or.inr ⟨ha, ha0⟩))
  exact ⟨ν, hν, hce⟩

/-- Remark 2 (second part): when all `|q_i| ≤ 1`, `HasChainEstimate` holds for monic `L` of
degree `≤ n` with `L.eval 0 ≠ 0`. -/
theorem remark2_le_one {s : ℕ} {L : Polynomial ℂ} {q lam : ℂ} {α : Fin s → ℂ}
    {n : ℕ} {c ν₀ : ℝ}
    (hmonic : L.Monic) (hdeg : L.natDegree ≤ n) (hL0 : L.eval 0 ≠ 0)
    (hq : ∀ i : Fin s, ‖qPow q (α i)‖ ≤ 1)
    (hD : ∀ a, (a = qPow q lam ∨ L.eval a = 0) → DiophantineCond q lam α a c ν₀) :
    ∃ ν > 0, HasChainEstimate L q lam α n ν := by
  obtain ⟨ν, hν, hce, _⟩ := hasChainEstimate_of_rootChainBound (n := n) hmonic hdeg
    (Or.inr hq) fun a ha =>
      rootChainBound_of_diophantine (fun h0 => hL0 (h0 ▸ ha)) (hD _ (Or.inl rfl)) (hD a (Or.inr ha))
  exact ⟨ν, hν, hce⟩

/-! ### Placement Cases for Theorem 1 bis (a)–(e) -/

private lemma exists_pos_lb_of_large_deg {s : ℕ} {f : (Fin s →₀ ℕ) → ℝ} {c : ℝ} {M : ℕ}
    (hc : 0 < c) (hpos : ∀ m ≠ 0, 0 < f m) (hlarge : ∀ m, M ≤ multiDeg m → c ≤ f m) :
    ∃ δ > 0, ∀ m : Fin s →₀ ℕ, m ≠ 0 → δ ≤ f m := by
  have hfin : {m : Fin s →₀ ℕ | multiDeg m < M}.Finite := by
    let S : Set (Fin s → ℕ) := Set.pi Set.univ fun _ => Set.Iio M
    have hS : S.Finite := Set.Finite.pi fun _ => Set.finite_lt_nat M
    refine (hS.preimage (DFunLike.coe_injective.injOn)).subset fun m hm i _ => ?_
    have hle : m i ≤ multiDeg m := by
      rw [multiDeg_eq_sum]
      exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    exact lt_of_le_of_lt hle hm
  let F : Set (Fin s →₀ ℕ) := {m | m ≠ 0 ∧ multiDeg m < M}
  have hF_fin : F.Finite := hfin.subset fun _ hm => hm.2
  by_cases hneF : F.Nonempty
  · obtain ⟨m₀, hm₀, hm₀_min⟩ := Finset.exists_min_image hF_fin.toFinset f
      (by simpa [Set.Finite.toFinset_nonempty] using hneF)
    refine ⟨min c (f m₀), lt_min hc (hpos m₀ (hF_fin.mem_toFinset.mp hm₀).1), fun m hm => ?_⟩
    by_cases hlt : multiDeg m < M
    · exact le_trans (min_le_right _ _) (hm₀_min m (hF_fin.mem_toFinset.mpr ⟨hm, hlt⟩))
    · exact le_trans (min_le_left _ _) (hlarge m (Nat.le_of_not_lt hlt))
  · refine ⟨c, hc, fun m hm => hlarge m ?_⟩
    by_contra hlt; push Not at hlt; exact hneF ⟨m, hm, hlt⟩

private lemma eval_ne_zero_imp_ne_root {L : Polynomial ℂ} {x a : ℂ}
    (hx : L.eval x ≠ 0) (ha : L.eval a = 0) : x ≠ a :=
  fun h => hx (h ▸ ha)

/-- Theorem 1 bis, case (a): `L(0) ≠ 0`, all `|q_i| < 1`, and no resonance
`L(q^\lambda {\bf q}^{\bf m}) = 0` for `m ≠ 0`. -/
theorem hasChainEstimate_bis_a {s : ℕ} {L : Polynomial ℂ} {q lam : ℂ} {α : Fin s → ℂ} {n : ℕ}
    (hmonic : L.Monic) (hdeg : L.natDegree ≤ n) (hL0 : L.eval 0 ≠ 0)
    (hq : ∀ i : Fin s, ‖qPow q (α i)‖ < 1)
    (hnores : ∀ m : Fin s →₀ ℕ, m ≠ 0 → L.eval (qPow q lam * qProd q α m) ≠ 0) :
    ∃ ν > 0, HasChainEstimate L q lam α n ν := by
  have hq_le : ∀ i : Fin s, ‖qPow q (α i)‖ ≤ 1 := fun i => (hq i).le
  cases s with
  | zero =>
    obtain ⟨ν, hν, hce, _⟩ := hasChainEstimate_of_rootChainBound (s := 0) (q := q) (lam := lam)
      (α := α) (n := n) hmonic hdeg (Or.inr hq_le) fun a ha =>
        rootChainBound_of_unif_bound zero_lt_one
          (fun m hm => eval_ne_zero_imp_ne_root (hnores m hm) ha)
          (fun m hm => (hm (Subsingleton.elim m 0)).elim)
    exact ⟨ν, hν, hce⟩
  | succ s' =>
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ
      (fun i : Fin (s' + 1) => ‖qPow q (α i)‖) Finset.univ_nonempty
    let ρ := ‖qPow q (α i₀)‖
    obtain ⟨ν, hν, hce, _⟩ := hasChainEstimate_of_rootChainBound (s := s' + 1) (q := q)
      (lam := lam) (α := α) (n := n) hmonic hdeg (Or.inr hq_le) fun a ha => by
        have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr fun h0 => hL0 (h0 ▸ ha)
        have hne_a : ∀ m : Fin (s' + 1) →₀ ℕ, m ≠ 0 → qPow q lam * qProd q α m ≠ a :=
          fun m hm => eval_ne_zero_imp_ne_root (hnores m hm) ha
        have htend : Filter.Tendsto (fun k : ℕ => ‖qPow q lam‖ * ρ ^ k) Filter.atTop (nhds 0) := by
          simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (hq i₀)).const_mul
            ‖qPow q lam‖
        obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp htend (‖a‖ / 2) (by positivity)
        obtain ⟨δ, hδ_pos, hδ⟩ := exists_pos_lb_of_large_deg (M := M) (c := ‖a‖ / 2)
          (f := fun m => ‖qPow q lam * qProd q α m - a‖) (by positivity)
          (fun m hm => norm_pos_iff.mpr (sub_ne_zero.mpr (hne_a m hm))) fun m hm => by
            have hqprod : ‖qProd q α m‖ ≤ ρ ^ multiDeg m := by
              rw [qProd_def, norm_prod, multiDeg_eq_sum, ← Finset.prod_pow_eq_pow_sum]
              exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => by
                rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hi₀ i (Finset.mem_univ _)) _
            have h2 := hM (multiDeg m) hm
            rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h2
            have h1 : ‖qPow q lam * qProd q α m‖ ≤ ‖qPow q lam‖ * ρ ^ multiDeg m := by
              rw [norm_mul]; exact mul_le_mul_of_nonneg_left hqprod (norm_nonneg _)
            have htri := norm_sub_norm_le a (qPow q lam * qProd q α m)
            rw [norm_sub_rev] at htri; linarith
        exact rootChainBound_of_unif_bound (C := δ⁻¹) (inv_pos.mpr hδ_pos) hne_a fun m hm => by
          rw [sWeight_eq_one_of_le_one hq_le m, one_mul, epsRoot_def]
          exact inv_anti₀ hδ_pos (hδ m hm)
    exact ⟨ν, hν, hce⟩

/-- Theorem 1 bis, case (b): `deg L = n`, all `|q_i| > 1`, and no resonance
`L(q^\lambda {\bf q}^{\bf m}) = 0` for `m ≠ 0`. -/
theorem hasChainEstimate_bis_b {s : ℕ} {L : Polynomial ℂ} {q lam : ℂ} {α : Fin s → ℂ} {n : ℕ}
    (hmonic : L.Monic) (hdeg : L.natDegree = n)
    (hq : ∀ i : Fin s, 1 < ‖qPow q (α i)‖)
    (hnores : ∀ m : Fin s →₀ ℕ, m ≠ 0 → L.eval (qPow q lam * qProd q α m) ≠ 0) :
    ∃ ν > 0, HasChainEstimate L q lam α n ν := by
  have hq_ge : ∀ i : Fin s, 1 ≤ ‖qPow q (α i)‖ := fun i => (hq i).le
  have hql_pos : 0 < ‖qPow q lam‖ := norm_pos_iff.mpr (qPow_ne_zero q lam)
  cases s with
  | zero =>
    obtain ⟨ν, hν, hce, _⟩ := hasChainEstimate_of_rootChainBound (s := 0) (q := q) (lam := lam)
      (α := α) (n := n) hmonic hdeg.le (Or.inl hdeg) fun a ha =>
        rootChainBound_of_unif_bound zero_lt_one
          (fun m hm => eval_ne_zero_imp_ne_root (hnores m hm) ha)
          (fun m hm => (hm (Subsingleton.elim m 0)).elim)
    exact ⟨ν, hν, hce⟩
  | succ s' =>
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_min_image Finset.univ
      (fun i : Fin (s' + 1) => ‖qPow q (α i)‖) Finset.univ_nonempty
    let R := ‖qPow q (α i₀)‖
    have hR_pos : 0 < R := lt_trans zero_lt_one (hq i₀)
    obtain ⟨ν, hν, hce, _⟩ := hasChainEstimate_of_rootChainBound (s := s' + 1) (q := q)
      (lam := lam) (α := α) (n := n) hmonic hdeg.le (Or.inl hdeg) fun a ha => by
        have hne_a : ∀ m : Fin (s' + 1) →₀ ℕ, m ≠ 0 → qPow q lam * qProd q α m ≠ a :=
          fun m hm => eval_ne_zero_imp_ne_root (hnores m hm) ha
        have htend : Filter.Tendsto (fun k : ℕ => ‖a‖ * (R⁻¹) ^ k) Filter.atTop (nhds 0) := by
          simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hR_pos.le)
            (inv_lt_one_of_one_lt₀ (hq i₀))).const_mul ‖a‖
        obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp htend (‖qPow q lam‖ / 2) (by positivity)
        have hid_div : ∀ m : Fin (s' + 1) →₀ ℕ, qPow q lam - a * (qProd q α m)⁻¹ =
            (qPow q lam * qProd q α m - a) * (qProd q α m)⁻¹ := fun m => by
          field_simp [qProd_ne_zero q α m]
        obtain ⟨δ, hδ_pos, hδ⟩ := exists_pos_lb_of_large_deg (M := M) (c := ‖qPow q lam‖ / 2)
          (f := fun m => ‖qPow q lam - a * (qProd q α m)⁻¹‖) (by positivity)
          (fun m hm => by
            rw [hid_div m, norm_mul, norm_inv]
            exact mul_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hne_a m hm)))
              (inv_pos.mpr (norm_pos_iff.mpr (qProd_ne_zero q α m))))
          fun m hm => by
            have hqprod : R ^ multiDeg m ≤ ‖qProd q α m‖ := by
              rw [qProd_def, norm_prod, multiDeg_eq_sum, ← Finset.prod_pow_eq_pow_sum]
              exact Finset.prod_le_prod₀ (fun _ _ => by positivity) fun i _ => by
                rw [norm_pow]; exact pow_le_pow_left₀ hR_pos.le (hi₀ i (Finset.mem_univ _)) _
            have h2 := hM (multiDeg m) hm
            rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h2
            have h1 : ‖a * (qProd q α m)⁻¹‖ ≤ ‖a‖ * (R⁻¹) ^ multiDeg m := by
              rw [norm_mul, norm_inv, inv_pow]
              exact mul_le_mul_of_nonneg_left (inv_anti₀ (pow_pos hR_pos _) hqprod) (norm_nonneg _)
            linarith [norm_sub_norm_le (qPow q lam) (a * (qProd q α m)⁻¹)]
        exact rootChainBound_of_unif_bound (C := δ⁻¹) (inv_pos.mpr hδ_pos) hne_a fun m hm => by
          rw [sWeight_eq_norm_qProd_of_ge_one hq_ge m, epsRoot_def,
            show ‖qProd q α m‖ * ‖qPow q lam * qProd q α m - a‖⁻¹ =
              ‖qPow q lam - a * (qProd q α m)⁻¹‖⁻¹ by
                rw [hid_div m, norm_mul, norm_inv, mul_inv, inv_inv, mul_comm]]
          exact inv_anti₀ hδ_pos (hδ m hm)
    exact ⟨ν, hν, hce⟩

/-- Theorem 1 bis, case (c): all `|q_i| = 1`, and the Diophantine condition holds for `q^\lambda`
and every root `a` of `L` with `|a| = |q^\lambda|`. -/
theorem hasChainEstimate_bis_c {s : ℕ} {L : Polynomial ℂ} {q lam : ℂ} {α : Fin s → ℂ}
    {n : ℕ} {c ν₀ : ℝ}
    (hmonic : L.Monic) (hdeg : L.natDegree ≤ n)
    (hq : ∀ i : Fin s, ‖qPow q (α i)‖ = 1)
    (hD : ∀ a, (a = qPow q lam ∨ (L.eval a = 0 ∧ ‖a‖ = ‖qPow q lam‖)) →
      DiophantineCond q lam α a c ν₀) :
    ∃ ν > 0, HasChainEstimate L q lam α n ν := by
  have hq_le : ∀ i : Fin s, ‖qPow q (α i)‖ ≤ 1 := fun i => (hq i).le
  have hqprod_one : ∀ m : Fin s →₀ ℕ, ‖qProd q α m‖ = 1 := fun m => by
    rw [qProd_def, norm_prod]
    exact Finset.prod_eq_one fun i _ => by rw [norm_pow, hq i, one_pow]
  obtain ⟨ν, hν, hce, _⟩ := hasChainEstimate_of_rootChainBound (n := n) hmonic hdeg
    (Or.inr hq_le) fun a ha => by
      by_cases hnorm : ‖a‖ = ‖qPow q lam‖
      · have hane : a ≠ 0 := fun h0 => by
          rw [h0, norm_zero] at hnorm
          exact (norm_pos_iff.mpr (qPow_ne_zero q lam)).ne' hnorm.symm
        exact rootChainBound_of_diophantine hane (hD _ (Or.inl rfl)) (hD a (Or.inr ⟨ha, hnorm⟩))
      · let δ := |‖qPow q lam‖ - ‖a‖|
        have hδ_pos : 0 < δ := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hnorm))
        have hlb : ∀ m : Fin s →₀ ℕ, δ ≤ ‖qPow q lam * qProd q α m - a‖ := fun m => by
          have h1 := abs_norm_sub_norm_le (qPow q lam * qProd q α m) a
          rwa [norm_mul, hqprod_one m, mul_one] at h1
        exact rootChainBound_of_unif_bound (C := δ⁻¹) (inv_pos.mpr hδ_pos)
          (fun m _ h => by have := hlb m; rw [h, sub_self, norm_zero] at this; linarith)
          fun m _ => by
            rw [sWeight_eq_one_of_le_one hq_le m, one_mul, epsRoot_def]
            exact inv_anti₀ hδ_pos (hlb m)
  exact ⟨ν, hν, hce⟩

/-- Theorem 1 bis, case (d): `L(0) ≠ 0`, all `|q_i| ≤ 1`, and the Diophantine condition holds
for `q^\lambda` and every root `a` of `L` with `|a| ≤ |q^\lambda|`. -/
theorem hasChainEstimate_bis_d {s : ℕ} {L : Polynomial ℂ} {q lam : ℂ} {α : Fin s → ℂ}
    {n : ℕ} {c ν₀ : ℝ}
    (hmonic : L.Monic) (hdeg : L.natDegree ≤ n) (hL0 : L.eval 0 ≠ 0)
    (hq : ∀ i : Fin s, ‖qPow q (α i)‖ ≤ 1)
    (hD : ∀ a, (a = qPow q lam ∨ (L.eval a = 0 ∧ ‖a‖ ≤ ‖qPow q lam‖)) →
      DiophantineCond q lam α a c ν₀) :
    ∃ ν > 0, HasChainEstimate L q lam α n ν := by
  obtain ⟨ν, hν, hce, _⟩ := hasChainEstimate_of_rootChainBound (n := n) hmonic hdeg
    (Or.inr hq) fun a ha => by
      by_cases hnorm : ‖a‖ ≤ ‖qPow q lam‖
      · exact rootChainBound_of_diophantine (fun h0 => hL0 (h0 ▸ ha))
          (hD _ (Or.inl rfl)) (hD a (Or.inr ⟨ha, hnorm⟩))
      · push Not at hnorm
        let δ := ‖a‖ - ‖qPow q lam‖
        have hδ_pos : 0 < δ := sub_pos.mpr hnorm
        have hlb : ∀ m : Fin s →₀ ℕ, δ ≤ ‖qPow q lam * qProd q α m - a‖ := fun m => by
          have h1 : ‖qPow q lam * qProd q α m‖ ≤ ‖qPow q lam‖ := by
            rw [norm_mul]
            exact mul_le_of_le_one_right (norm_nonneg _) (norm_qProd_le_one_of_le_one hq m)
          have htri := norm_sub_norm_le a (qPow q lam * qProd q α m)
          rw [norm_sub_rev] at htri; linarith
        exact rootChainBound_of_unif_bound (C := δ⁻¹) (inv_pos.mpr hδ_pos)
          (fun m _ h => by have := hlb m; rw [h, sub_self, norm_zero] at this; linarith)
          fun m _ => by
            rw [sWeight_eq_one_of_le_one hq m, one_mul, epsRoot_def]
            exact inv_anti₀ hδ_pos (hlb m)
  exact ⟨ν, hν, hce⟩

/-- Theorem 1 bis, case (e): `deg L = n`, all `|q_i| ≥ 1`, and the Diophantine condition holds
for `q^\lambda` and every root `a` of `L` with `|q^\lambda| ≤ |a|`. -/
theorem hasChainEstimate_bis_e {s : ℕ} {L : Polynomial ℂ} {q lam : ℂ} {α : Fin s → ℂ}
    {n : ℕ} {c ν₀ : ℝ}
    (hmonic : L.Monic) (hdeg : L.natDegree = n)
    (hq : ∀ i : Fin s, 1 ≤ ‖qPow q (α i)‖)
    (hD : ∀ a, (a = qPow q lam ∨ (L.eval a = 0 ∧ ‖qPow q lam‖ ≤ ‖a‖)) →
      DiophantineCond q lam α a c ν₀) :
    ∃ ν > 0, HasChainEstimate L q lam α n ν := by
  obtain ⟨ν, hν, hce, _⟩ := hasChainEstimate_of_rootChainBound (n := n) hmonic hdeg.le
    (Or.inl hdeg) fun a ha => by
      by_cases hnorm : ‖qPow q lam‖ ≤ ‖a‖
      · have hane : a ≠ 0 := fun h0 => by
          rw [h0, norm_zero] at hnorm; linarith [norm_pos_iff.mpr (qPow_ne_zero q lam)]
        exact rootChainBound_of_diophantine hane (hD _ (Or.inl rfl)) (hD a (Or.inr ⟨ha, hnorm⟩))
      · push Not at hnorm
        let δ := ‖qPow q lam‖ - ‖a‖
        have hδ_pos : 0 < δ := sub_pos.mpr hnorm
        have hid : ∀ m : Fin s →₀ ℕ, qPow q lam - a * (qProd q α m)⁻¹ =
            (qPow q lam * qProd q α m - a) * (qProd q α m)⁻¹ := fun m => by
          field_simp [qProd_ne_zero q α m]
        have hlb : ∀ m : Fin s →₀ ℕ, δ ≤ ‖qPow q lam - a * (qProd q α m)⁻¹‖ := fun m => by
          have h1 : ‖a * (qProd q α m)⁻¹‖ ≤ ‖a‖ := by
            rw [norm_mul, norm_inv]
            exact mul_le_of_le_one_right (norm_nonneg _)
              (inv_le_one_of_one_le₀ (one_le_norm_qProd_of_ge_one hq m))
          linarith [norm_sub_norm_le (qPow q lam) (a * (qProd q α m)⁻¹)]
        exact rootChainBound_of_unif_bound (C := δ⁻¹) (inv_pos.mpr hδ_pos)
          (fun m _ h => by
            have := hlb m; rw [hid m, h, sub_self, zero_mul, norm_zero] at this; linarith)
          fun m _ => by
            rw [sWeight_eq_norm_qProd_of_ge_one hq m, epsRoot_def,
              show ‖qProd q α m‖ * ‖qPow q lam * qProd q α m - a‖⁻¹ =
                ‖qPow q lam - a * (qProd q α m)⁻¹‖⁻¹ by
                  rw [hid m, norm_mul, norm_inv, mul_inv, inv_inv, mul_comm]]
            exact inv_anti₀ hδ_pos (hlb m)
  exact ⟨ν, hν, hce⟩

end

end Papers.arxiv_2209_09365
