module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melvyn B. Nathanson, "Exponential
   automorphisms and a problem of Mycielski", arXiv:2209.01027,
   https://arxiv.org/abs/2209.01027. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Complex Logarithm Multi-Valued Set and Principal Branch Product Formula

This module formalizes Section 2 of Melvyn B. Nathanson, *Exponential automorphisms and a problem
of Mycielski* (`arXiv:2209.01027`, lines 302–357):

1. **Multi-valued complex logarithm (`complexLogSet`)**: for `z = r * exp (θ * I)` with `r > 0`,
   the set `{ Real.log r + θ * I + 2 * Real.pi * n * I | n : ℤ }`, every element of which
   exponentiates to `z`.
2. **Principal branch (`Complex.log`)**: unique integer shift placing `θ + 2 * Real.pi * n` in
   `(-Real.pi, Real.pi]`, identification of `complexLogSet z` with
   `{ Complex.log z + 2 * Real.pi * n * I | n : ℤ }`, and agreement with `Real.log` on `(0, ∞)`.
3. **Principal logarithm of a product**: for `z₁ ≠ 0` and `z₂ ≠ 0`, there is a unique integer
   `δ ∈ {0, 1, -1}` such that `-Real.pi < z₁.arg + z₂.arg + 2 * Real.pi * δ ≤ Real.pi`, and
   `Complex.log (z₁ * z₂) = Complex.log z₁ + Complex.log z₂ + 2 * Real.pi * δ * Complex.I`.

## Main declarations

- `Papers.arxiv_2209_01027.complexLogSet`: multi-valued complex logarithm set of `z : ℂ`.
- `Papers.arxiv_2209_01027.existsUnique_int_add_two_pi_mul_mem_Ioc`: unique `2π`-shift of a
  real angle into `(-π, π]`.
- `Papers.arxiv_2209_01027.complexLogSet_eq_principal`: characterization of `complexLogSet z`
  via the principal branch `Complex.log z`.
- `Papers.arxiv_2209_01027.existsUnique_delta_of_mem_Ioc`,
  `Papers.arxiv_2209_01027.existsUnique_delta_principal_log_mul`,
  `Papers.arxiv_2209_01027.principal_log_mul_eq_add_delta`: principal logarithm formula for a
  product `z₁ * z₂` of nonzero complex numbers.

## Source correspondence

- Multi-valued complex logarithm (`main.tex:303-315`): `complexLogSet`,
  `exp_eq_of_mem_complexLogSet`, `complexLogSet_neg_one_nontrivial`.
- Principal branch and `\eqref{Myc:logz}` (`main.tex:318-329`):
  `existsUnique_int_add_two_pi_mul_mem_Ioc`, `complexLogSet_eq_principal`,
  `principal_log_ofReal_pos`.
- Product formula `\eqref{Myc:logz1z2}` (`main.tex:332-357`):
  `existsUnique_delta_of_mem_Ioc`, `existsUnique_delta_principal_log_mul`,
  `principal_log_mul_eq_add_delta`, `principal_log_mul_neg_one_shift`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2209_01027

/-- The multi-valued complex logarithm set of `z : ℂ`: all complex numbers of the form
`Real.log r + θ * Complex.I + 2 * Real.pi * n * Complex.I` for a polar representation
`z = r * Complex.exp (θ * Complex.I)` with `0 < r` and `n : ℤ`. -/
def complexLogSet (z : ℂ) : Set ℂ :=
  { w : ℂ | ∃ (r θ : ℝ), 0 < r ∧ z = r * Complex.exp (θ * Complex.I) ∧
      ∃ n : ℤ, w = Real.log r + θ * Complex.I + 2 * Real.pi * n * Complex.I }

/-- Membership characterization for `complexLogSet`. -/
@[simp, grind =]
theorem mem_complexLogSet_iff (z w : ℂ) :
    w ∈ complexLogSet z ↔
      ∃ (r θ : ℝ), 0 < r ∧ z = r * Complex.exp (θ * Complex.I) ∧
        ∃ n : ℤ, w = Real.log r + θ * Complex.I + 2 * Real.pi * n * Complex.I :=
  Iff.rfl

/-- Every element `w ∈ complexLogSet z` satisfies `Complex.exp w = z`. -/
theorem exp_eq_of_mem_complexLogSet {z w : ℂ} (hw : w ∈ complexLogSet z) :
    Complex.exp w = z := by
  obtain ⟨r, θ, hr, hz, n, rfl⟩ := hw
  have h2pi : Complex.exp (2 * Real.pi * (n : ℂ) * Complex.I) = 1 := by
    have hmul : 2 * (Real.pi : ℂ) * (n : ℂ) * Complex.I =
        (n : ℂ) * (2 * Real.pi * Complex.I) := by ring
    rw [hmul, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]
  calc
    Complex.exp ((Real.log r : ℂ) + (θ : ℂ) * Complex.I + 2 * Real.pi * (n : ℂ) * Complex.I) =
        Complex.exp (Real.log r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) *
          Complex.exp (2 * Real.pi * (n : ℂ) * Complex.I) := by
      rw [Complex.exp_add, Complex.exp_add]
    _ = (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) * 1 := by
      rw [← Complex.ofReal_exp, Real.exp_log hr, h2pi]
    _ = z := by rw [mul_one, ← hz]

/-- For every `θ : ℝ`, there is a unique integer `n : ℤ` such that
`-Real.pi < θ + 2 * Real.pi * n` and `θ + 2 * Real.pi * n ≤ Real.pi`. -/
theorem existsUnique_int_add_two_pi_mul_mem_Ioc (θ : ℝ) :
    ∃! n : ℤ, -Real.pi < θ + 2 * Real.pi * n ∧ θ + 2 * Real.pi * n ≤ Real.pi := by
  have h2pi : 0 < 2 * Real.pi := Real.two_pi_pos
  set k : ℤ := ⌈(θ + Real.pi) / (2 * Real.pi)⌉ - 1
  have hk_lt : (k : ℝ) < (θ + Real.pi) / (2 * Real.pi) := by
    simp only [k, Int.cast_sub, Int.cast_one]
    exact sub_lt_iff_lt_add.mpr (Int.ceil_lt_add_one _)
  have hk_le : (θ + Real.pi) / (2 * Real.pi) ≤ (k : ℝ) + 1 := by
    simp only [k, Int.cast_sub, Int.cast_one, sub_add_cancel]
    exact Int.le_ceil _
  refine ⟨-k, ?_, ?_⟩
  · constructor
    · have h1 : (k : ℝ) * (2 * Real.pi) < θ + Real.pi := (lt_div_iff₀ h2pi).mp hk_lt
      push_cast
      linarith
    · have h2 : θ + Real.pi ≤ ((k : ℝ) + 1) * (2 * Real.pi) := (div_le_iff₀ h2pi).mp hk_le
      push_cast
      linarith
  · intro m ⟨hm1, hm2⟩
    have hk1 : -Real.pi < θ + 2 * Real.pi * ((-k : ℤ) : ℝ) := by
      have h1 : (k : ℝ) * (2 * Real.pi) < θ + Real.pi := (lt_div_iff₀ h2pi).mp hk_lt
      push_cast
      linarith
    have hk2 : θ + 2 * Real.pi * ((-k : ℤ) : ℝ) ≤ Real.pi := by
      have h2 : θ + Real.pi ≤ ((k : ℝ) + 1) * (2 * Real.pi) := (div_le_iff₀ h2pi).mp hk_le
      push_cast
      linarith
    push_cast at hm1 hm2 hk1 hk2
    have hdiff1 : 2 * Real.pi * ((m - -k : ℤ) : ℝ) < 2 * Real.pi := by
      push_cast
      linarith
    have hdiff2 : -(2 * Real.pi) < 2 * Real.pi * ((m - -k : ℤ) : ℝ) := by
      push_cast
      linarith
    have hlt1 : ((m - -k : ℤ) : ℝ) < 1 := by nlinarith
    have hgt1 : (-1 : ℝ) < ((m - -k : ℤ) : ℝ) := by nlinarith
    have hint1 : m - -k < 1 := by exact_mod_cast hlt1
    have hint2 : (-1 : ℤ) < m - -k := by exact_mod_cast hgt1
    omega

/-- For every nonzero complex number `z`, its principal logarithm `Complex.log z` belongs to
`complexLogSet z`. -/
theorem principal_log_mem_complexLogSet {z : ℂ} (hz : z ≠ 0) :
    Complex.log z ∈ complexLogSet z := by
  refine ⟨‖z‖, z.arg, norm_pos_iff.mpr hz, ?_, 0, ?_⟩
  · exact (Complex.norm_mul_exp_arg_mul_I z).symm
  · rw [← Complex.log_re, ← Complex.log_im]
    simp only [Int.cast_zero, mul_zero, zero_mul, add_zero]
    exact (Complex.re_add_im (Complex.log z)).symm

/-- Characterization of `complexLogSet z` in terms of the principal logarithm `Complex.log z`
(`\eqref{Myc:logz}`): for `z ≠ 0`, `complexLogSet z` consists of all numbers
`Complex.log z + 2 * Real.pi * n * Complex.I` with `n : ℤ`. -/
theorem complexLogSet_eq_principal {z : ℂ} (hz : z ≠ 0) :
    complexLogSet z = { w : ℂ | ∃ n : ℤ, w = Complex.log z + 2 * Real.pi * n * Complex.I } := by
  ext w
  constructor
  · intro hw
    have hexp : Complex.exp w = Complex.exp (Complex.log z) :=
      (exp_eq_of_mem_complexLogSet hw).trans (Complex.exp_log hz).symm
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
    refine ⟨n, ?_⟩
    rw [hn]
    ring
  · rintro ⟨n, rfl⟩
    obtain ⟨r, θ, hr, hpolar, m, hlog⟩ := principal_log_mem_complexLogSet hz
    refine ⟨r, θ, hr, hpolar, m + n, ?_⟩
    rw [hlog]
    push_cast
    ring

/-- On positive real numbers `r > 0`, the principal complex logarithm agrees with the real
natural logarithm `Real.log r`. -/
theorem principal_log_ofReal_pos {r : ℝ} (hr : 0 < r) :
    Complex.log (r : ℂ) = (Real.log r : ℂ) :=
  (Complex.ofReal_log hr.le).symm

/-- For real angles `θ₁, θ₂ ∈ (-π, π]`, there is a unique integer `δ ∈ {0, 1, -1}` such that
`-Real.pi < θ₁ + θ₂ + 2 * Real.pi * δ ≤ Real.pi`. -/
theorem existsUnique_delta_of_mem_Ioc {θ₁ θ₂ : ℝ}
    (h₁ : -Real.pi < θ₁ ∧ θ₁ ≤ Real.pi) (h₂ : -Real.pi < θ₂ ∧ θ₂ ≤ Real.pi) :
    ∃! δ : ℤ, δ ∈ ({0, 1, -1} : Set ℤ) ∧
      -Real.pi < θ₁ + θ₂ + 2 * Real.pi * δ ∧
        θ₁ + θ₂ + 2 * Real.pi * δ ≤ Real.pi := by
  have huniq := existsUnique_int_add_two_pi_mul_mem_Ioc (θ₁ + θ₂)
  by_cases hlow : θ₁ + θ₂ ≤ -Real.pi
  · refine ⟨1, ⟨by simp, ?_, ?_⟩, ?_⟩
    · push_cast; linarith
    · push_cast; linarith
    · intro δ ⟨_, hδ1, hδ2⟩
      exact huniq.unique ⟨hδ1, hδ2⟩ ⟨by push_cast; linarith, by push_cast; linarith⟩
  · push Not at hlow
    by_cases hmid : θ₁ + θ₂ ≤ Real.pi
    · refine ⟨0, ⟨by simp, ?_, ?_⟩, ?_⟩
      · push_cast; linarith
      · push_cast; linarith
      · intro δ ⟨_, hδ1, hδ2⟩
        exact huniq.unique ⟨hδ1, hδ2⟩ ⟨by push_cast; linarith, by push_cast; linarith⟩
    · push Not at hmid
      refine ⟨-1, ⟨by simp, ?_, ?_⟩, ?_⟩
      · push_cast; linarith
      · push_cast; linarith
      · intro δ ⟨_, hδ1, hδ2⟩
        exact huniq.unique ⟨hδ1, hδ2⟩ ⟨by push_cast; linarith, by push_cast; linarith⟩

/-- For complex numbers `z₁` and `z₂`, there is a unique integer `δ ∈ {0, 1, -1}` such that
`-Real.pi < z₁.arg + z₂.arg + 2 * Real.pi * δ ≤ Real.pi`. -/
theorem existsUnique_delta_principal_log_mul (z₁ z₂ : ℂ) :
    ∃! δ : ℤ, δ ∈ ({0, 1, -1} : Set ℤ) ∧
      -Real.pi < z₁.arg + z₂.arg + 2 * Real.pi * δ ∧
        z₁.arg + z₂.arg + 2 * Real.pi * δ ≤ Real.pi :=
  existsUnique_delta_of_mem_Ioc
    ⟨Complex.neg_pi_lt_arg z₁, Complex.arg_le_pi z₁⟩
    ⟨Complex.neg_pi_lt_arg z₂, Complex.arg_le_pi z₂⟩

/-- Principal logarithm formula for a product of nonzero complex numbers (`\eqref{Myc:logz1z2}`):
for `z₁ ≠ 0` and `z₂ ≠ 0`, there is a unique `δ ∈ {0, 1, -1}` such that
`Complex.log (z₁ * z₂) = Complex.log z₁ + Complex.log z₂ + 2 * Real.pi * δ * Complex.I`. -/
theorem principal_log_mul_eq_add_delta {z₁ z₂ : ℂ} (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) :
    ∃! δ : ℤ, δ ∈ ({0, 1, -1} : Set ℤ) ∧
      Complex.log (z₁ * z₂) =
        Complex.log z₁ + Complex.log z₂ + 2 * Real.pi * δ * Complex.I := by
  obtain ⟨δ, ⟨hδ_mem, hδ_gt, hδ_le⟩, _⟩ := existsUnique_delta_principal_log_mul z₁ z₂
  set w : ℂ := Complex.log z₁ + Complex.log z₂ + 2 * Real.pi * δ * Complex.I
  have h2pi : Complex.exp (2 * Real.pi * (δ : ℂ) * Complex.I) = 1 := by
    have hmul : 2 * (Real.pi : ℂ) * (δ : ℂ) * Complex.I =
        (δ : ℂ) * (2 * Real.pi * Complex.I) := by ring
    rw [hmul, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]
  have hexp : Complex.exp w = z₁ * z₂ := by
    calc
      Complex.exp w =
          Complex.exp (Complex.log z₁) * Complex.exp (Complex.log z₂) *
            Complex.exp (2 * Real.pi * (δ : ℂ) * Complex.I) := by
        simp only [w, Complex.exp_add]
      _ = z₁ * z₂ * 1 := by
        rw [Complex.exp_log hz₁, Complex.exp_log hz₂, h2pi]
      _ = z₁ * z₂ := mul_one _
  have hw_im : w.im = z₁.arg + z₂.arg + 2 * Real.pi * δ := by
    simp [w, Complex.log_im]
  have hlog_w : Complex.log (z₁ * z₂) = w := by
    rw [← hexp]
    exact Complex.log_exp (hw_im ▸ hδ_gt) (hw_im ▸ hδ_le)
  refine ⟨δ, ⟨hδ_mem, hlog_w⟩, ?_⟩
  intro δ' ⟨_, hδ'⟩
  have hsum : Complex.log z₁ + Complex.log z₂ + 2 * Real.pi * (δ' : ℂ) * Complex.I =
      Complex.log z₁ + Complex.log z₂ + 2 * Real.pi * (δ : ℂ) * Complex.I :=
    hδ'.symm.trans hlog_w
  have hmul_eq : (2 * (Real.pi : ℂ) * Complex.I) * (δ' : ℂ) =
      (2 * (Real.pi : ℂ) * Complex.I) * (δ : ℂ) := by
    have hcancel := add_left_cancel hsum
    linear_combination hcancel
  have hcoeff_ne : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hcast : (δ' : ℂ) = (δ : ℂ) := mul_left_cancel₀ hcoeff_ne hmul_eq
  exact_mod_cast hcast

/-- Non-degenerate witness for `complexLogSet`: both `πi` and `-πi` belong to `complexLogSet (-1)`
and are distinct. -/
theorem complexLogSet_neg_one_nontrivial :
    (Real.pi : ℂ) * Complex.I ∈ complexLogSet (-1 : ℂ) ∧
      -((Real.pi : ℂ) * Complex.I) ∈ complexLogSet (-1 : ℂ) ∧
      (Real.pi : ℂ) * Complex.I ≠ -((Real.pi : ℂ) * Complex.I) := by
  have hlog : Complex.log (-1 : ℂ) = (Real.pi : ℂ) * Complex.I := by
    rw [Complex.log, norm_neg, norm_one, Real.log_one, Complex.ofReal_zero, zero_add,
      Complex.arg_neg_one]
  have hset := complexLogSet_eq_principal (by norm_num : (-1 : ℂ) ≠ 0)
  refine ⟨?_, ?_, ?_⟩
  · rw [hset]
    exact ⟨0, by simp [hlog]⟩
  · rw [hset]
    exact ⟨-1, by simp [hlog]; ring⟩
  · intro heq
    have h0 : 2 * ((Real.pi : ℂ) * Complex.I) = 0 := by linear_combination heq
    have hne : 2 * ((Real.pi : ℂ) * Complex.I) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    exact hne h0

/-- Non-degenerate witness for the branch shift in `principal_log_mul_eq_add_delta`:
for `z₁ = z₂ = -1`, the unique shift is `δ = -1`. -/
theorem principal_log_mul_neg_one_shift :
    Complex.log ((-1 : ℂ) * (-1 : ℂ)) =
      Complex.log (-1 : ℂ) + Complex.log (-1 : ℂ) + 2 * Real.pi * ((-1 : ℤ) : ℂ) * Complex.I := by
  have hlog : Complex.log (-1 : ℂ) = (Real.pi : ℂ) * Complex.I := by
    rw [Complex.log, norm_neg, norm_one, Real.log_one, Complex.ofReal_zero, zero_add,
      Complex.arg_neg_one]
  simp [hlog]
  ring

end Papers.arxiv_2209_01027
