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

public import Papers.arxiv_2202_03336.Spectral

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# Eigenfunction Asymptotics: Equation (13) and Lemma 2 (`arXiv:2202.03336`)

This module formalizes Equation (13) and Lemma 2 of `main.tex`
(`arXiv:2202.03336`), together with the factored cosine expansion and spatial derivative
asymptotics needed for nodal zero localization and the uniqueness proof:

* **Case (i) (`h, H ∈ ℝ`)**:
  `φ(x, λ_n) = cos(k_n x) + ((Q(x) - h)/k_n) sin(k_n x) + (γ₀/k_n) sin(k_n(x - ξ₀)) + O(n⁻²)`,
  its factored form
  `φ(x, λ_n) = (1 - γ₀ sin(k_n ξ₀)/k_n)(cos(k_n x) + ((Q(x) - h + γ₀ cos(k_n ξ₀))/k_n) sin(k_n x))`
  `+ O(n⁻²)`,
  and `φ'(x, λ_n) = -k_n sin(k_n x) + (Q(x) - h) cos(k_n x) + γ₀ cos(k_n(x - ξ₀)) + O(n⁻¹)`.
* **Case (ii) (`h = ∞, H ∈ ℝ`)**: `-φ(x, λ_n) = S(x, λ_n)` satisfies
  `-φ(x, λ_n) = sin(k_n x)/k_n - Q(x) cos(k_n x)/k_n² + O(n⁻³)` and
  `-φ'(x, λ_n) = cos(k_n x) + O(n⁻¹)`.
* **Case (iii) (`h ∈ ℝ, H = ∞`)**: `φ(x, λ_n)` satisfies the general finite-`h` expansion while
  the reflected normalization `S_{q_rev}(1 - x)` satisfies
  `φ(x, λ_n) = (-φ'(1, λ_n)) S_{q_rev}(1 - x)`, `|Re (φ'(1, λ_n))| ≥ n` eventually, and
  `S_{q_rev}(1 - x) = sin(k_n(1 - x))/k_n + (Q(x) - Q(1)) cos(k_n(1 - x))/k_n² + O(n⁻³)`.

## Main declarations

* `Papers.arxiv_2202_03336.eigenfn_coe_asymp`: frequency-form Eq. (13) in Case (i) / (iii).
* `Papers.arxiv_2202_03336.eigenfn_coe_factored_asymp`: factored cosine form for `eigenfn`.
* `Papers.arxiv_2202_03336.eigenfnDeriv_coe_asymp`: frequency-form derivative asymptotic.
* `Papers.arxiv_2202_03336.eigenfnDeriv_coe_factored_asymp`: factored derivative bound.
* `Papers.arxiv_2202_03336.lemma2_caseOne`, `Papers.arxiv_2202_03336.lemma2_caseOne_factored`,
  `Papers.arxiv_2202_03336.lemma2_caseTwo_neg`, `Papers.arxiv_2202_03336.lemma2_caseThree`,
  `Papers.arxiv_2202_03336.lemma2_caseThree_reflected`: Lemma 2 across Cases (i)–(iii).

## Source correspondence

* `main.tex` (`arXiv:2202.03336`), Section 2 Eq. (12)–(13)
  (Lemma 2).

## Formalization Notes

* In Case (ii) (`main.tex:417`), Eq. (12) gives `φ(x, λ_n) = -S(x, λ_n)` rather than `+S(x, λ_n)`.
  In Case (iii) (`main.tex:425`), `eigenfn` itself has leading term `cos` (`O(1)`), whereas the
  normalized solution vanishing at `x = 1` is `S_{q_rev}(1 - x)` with
  `φ(x, λ_n) = (-φ'(1, λ_n)) S_{q_rev}(1 - x)` and second term `(Q(x) - Q(1)) cos(k_n(1 - x))
  / k_n²`. See `README.md#formalization-notes`.
-/

@[expose] public section

noncomputable section

open Filter Metric Set Topology
open scoped Real

namespace Papers.arxiv_2202_03336

/-! ### Frequency-Form Eigenfunction and Derivative Asymptotics -/

section FrequencyForm

private lemma ofReal_sin_eq {r : ℝ} : ((Real.sin r : ℝ) : ℂ) = Complex.sin (r : ℂ) := by
  rw [Complex.ofReal_sin]

private lemma ofReal_cos_eq {r : ℝ} : ((Real.cos r : ℝ) : ℂ) = Complex.cos (r : ℂ) := by
  rw [Complex.ofReal_cos]

private lemma exists_pot_bound_Icc {q : ℝ → ℝ} (hq : ContinuousOn q (Icc 0 1)) :
    ∃ M₀ : ℝ, 0 ≤ M₀ ∧ ∀ t ∈ Icc (0 : ℝ) 1, |q t| ≤ M₀ := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hq
  exact ⟨M, (norm_nonneg (q 0)).trans (hM 0 ⟨le_rfl, zero_le_one⟩),
    fun t ht ↦ by simpa only [Real.norm_eq_abs] using hM t ht⟩

private lemma sturmHalfInt_abs_bound {q : ℝ → ℝ} {M₀ : ℝ} (hM₀_nn : 0 ≤ M₀)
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

private lemma complex_norm_real_sin_mul_le (k x : ℝ) : ‖Complex.sin ((k : ℂ) * x)‖ ≤ 1 := by
  rw [← Complex.ofReal_mul, ← ofReal_sin_eq, Complex.norm_real, Real.norm_eq_abs]
  exact Real.abs_sin_le_one _

private lemma complex_norm_real_cos_mul_le (k x : ℝ) : ‖Complex.cos ((k : ℂ) * x)‖ ≤ 1 := by
  rw [← Complex.ofReal_mul, ← ofReal_cos_eq, Complex.norm_real, Real.norm_eq_abs]
  exact Real.abs_cos_le_one _

/-- **Equation (13) Case (i) for `eigenfn` (frequency form)**: uniformly for real `1 ≤ |k|` and
`x, ξ₀ ∈ [0, 1]`,
`φ(x, k²) = cos(kx) + ((Q(x) - h)/k) sin(kx) + (γ₀/k) sin(k(x - ξ₀)) + O(|k|⁻²)`. -/
theorem eigenfn_coe_asymp {q : ℝ → ℝ} (hq : ContDiffOn ℝ 1 q (Icc 0 1))
    (h γ₀ : ℝ) {ξ₀ : ℝ} (hξ₀ : ξ₀ ∈ Icc (0 : ℝ) 1) :
    ∃ K ≥ 0, ∀ k : ℝ, 1 ≤ |k| → ∀ x ∈ Icc (0 : ℝ) 1,
      ‖eigenfn q (h : WithTop ℝ) γ₀ ξ₀ x ((k : ℂ) ^ 2) -
          (Complex.cos ((k : ℂ) * x) +
            ((ODE.sturmHalfInt q x - h : ℝ) : ℂ) / (k : ℂ) * Complex.sin ((k : ℂ) * x) +
            (γ₀ : ℂ) / (k : ℂ) * Complex.sin ((k : ℂ) * (x - ξ₀)))‖ ≤
        K / |k| ^ 2 := by
  have hqc := hq.continuousOn
  obtain ⟨M₀, hM₀_nn, hM₀⟩ := exists_pot_bound_Icc hqc
  obtain ⟨K₁, hK₁, hC⟩ := ODE.norm_sturmCos_sub_le hq
  obtain ⟨K₂, hK₂, hS⟩ := ODE.norm_sturmSin_sub_le hq
  obtain ⟨K₃, hK₃, hC0⟩ := ODE.norm_sturmCos_sub_cos_le hqc
  obtain ⟨K₄, hK₄, hS0⟩ := ODE.norm_sturmSin_sub_sin_div_le hqc
  let M_Q : ℝ := M₀ / 2
  have hMQ : ∀ x ∈ Icc (0 : ℝ) 1, |ODE.sturmHalfInt q x| ≤ M_Q :=
    fun x hx ↦ sturmHalfInt_abs_bound hM₀_nn hM₀ hx
  let K : ℝ := K₁ + |γ₀| * K₄ * (1 + M_Q + K₁) + |γ₀| * K₃ +
    |h| * (K₂ + M_Q) + |γ₀| * K₃ * (1 + M_Q + K₂) + |γ₀| * (K₂ + M_Q)
  refine ⟨K, by positivity, fun k hk x hx ↦ ?_⟩
  have hk_norm : 1 ≤ ‖(k : ℂ)‖ := by simpa only [Complex.norm_real, Real.norm_eq_abs] using hk
  have hk_pos : 0 < |k| := lt_of_lt_of_le zero_lt_one hk
  have him_zero : ∀ r : ℝ, Real.exp (|(k : ℂ).im| * r) = 1 := fun r ↦ by simp
  have hCx := hC (k : ℂ) hk_norm x hx
  have hSx := hS (k : ℂ) hk_norm x hx
  have hC0x := hC0 (k : ℂ) hk_norm x hx
  have hCξ := hC0 (k : ℂ) hk_norm ξ₀ hξ₀
  have hSξ := hS0 (k : ℂ) hk_norm ξ₀ hξ₀
  rw [him_zero, mul_one, Complex.norm_real, Real.norm_eq_abs] at hCx hSx hC0x hCξ hSξ
  have hC_bd : ‖ODE.sturmCos q x ((k : ℂ) ^ 2)‖ ≤ 1 + M_Q / |k| + K₁ / |k| ^ 2 := by
    have h2 : ‖Complex.sin ((k : ℂ) * x) / (k : ℂ) * (ODE.sturmHalfInt q x : ℂ)‖ ≤ M_Q / |k| := by
      rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, Complex.norm_real,
        Real.norm_eq_abs]
      calc ‖Complex.sin ((k : ℂ) * x)‖ / |k| * |ODE.sturmHalfInt q x|
          ≤ (1 / |k|) * M_Q := by
            gcongr
            · exact complex_norm_real_sin_mul_le k x
            · exact hMQ x hx
        _ = M_Q / |k| := by ring
    have hid : ODE.sturmCos q x ((k : ℂ) ^ 2) =
        (ODE.sturmCos q x ((k : ℂ) ^ 2) - Complex.cos ((k : ℂ) * x) -
          Complex.sin ((k : ℂ) * x) / (k : ℂ) * (ODE.sturmHalfInt q x : ℂ)) +
        Complex.cos ((k : ℂ) * x) +
        Complex.sin ((k : ℂ) * x) / (k : ℂ) * (ODE.sturmHalfInt q x : ℂ) := by ring
    rw [hid]
    calc ‖_‖ ≤ ‖_‖ + ‖Complex.sin ((k : ℂ) * x) / (k : ℂ) * (ODE.sturmHalfInt q x : ℂ)‖ :=
          norm_add_le _ _
      _ ≤ (‖_‖ + ‖Complex.cos ((k : ℂ) * x)‖) + _ := add_le_add (norm_add_le _ _) le_rfl
      _ ≤ (K₁ / |k| ^ 2 + 1) + M_Q / |k| := by
          gcongr; exact complex_norm_real_cos_mul_le k x
      _ = 1 + M_Q / |k| + K₁ / |k| ^ 2 := by ring
  have hS_ub : ‖ODE.sturmSin q x ((k : ℂ) ^ 2)‖ ≤ (1 + M_Q + K₂) / |k| := by
    have h1 : ‖Complex.sin ((k : ℂ) * x) / (k : ℂ)‖ ≤ 1 / |k| := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs]
      exact div_le_div_of_nonneg_right (complex_norm_real_sin_mul_le k x) hk_pos.le
    have h2 : ‖Complex.cos ((k : ℂ) * x) / (k : ℂ) ^ 2 * (ODE.sturmHalfInt q x : ℂ)‖ ≤
        M_Q / |k| := by
      rw [norm_mul, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, Complex.norm_real,
        Real.norm_eq_abs]
      calc ‖Complex.cos ((k : ℂ) * x)‖ / |k| ^ 2 * |ODE.sturmHalfInt q x|
          ≤ 1 / |k| ^ 2 * M_Q := by
            gcongr
            · exact complex_norm_real_cos_mul_le k x
            · exact hMQ x hx
        _ = M_Q / |k| ^ 2 := by ring
        _ ≤ M_Q / |k| := by gcongr; exact le_self_pow₀ hk (by norm_num)
    have hK₂_le : K₂ / |k| ^ 3 ≤ K₂ / |k| := by gcongr; exact le_self_pow₀ hk (by norm_num)
    have hid : ODE.sturmSin q x ((k : ℂ) ^ 2) =
        (ODE.sturmSin q x ((k : ℂ) ^ 2) - Complex.sin ((k : ℂ) * x) / (k : ℂ) +
          Complex.cos ((k : ℂ) * x) / (k : ℂ) ^ 2 * (ODE.sturmHalfInt q x : ℂ)) +
        Complex.sin ((k : ℂ) * x) / (k : ℂ) -
        Complex.cos ((k : ℂ) * x) / (k : ℂ) ^ 2 * (ODE.sturmHalfInt q x : ℂ) := by ring
    rw [hid]
    calc ‖_‖ ≤ ‖_‖ + ‖Complex.cos ((k : ℂ) * x) / (k : ℂ) ^ 2 * (ODE.sturmHalfInt q x : ℂ)‖ :=
          norm_sub_le _ _
      _ ≤ (‖_‖ + ‖Complex.sin ((k : ℂ) * x) / (k : ℂ)‖) + _ :=
          add_le_add (norm_add_le _ _) le_rfl
      _ ≤ (K₂ / |k| + 1 / |k|) + M_Q / |k| := by gcongr; exact hSx.trans hK₂_le
      _ = (1 + M_Q + K₂) / |k| := by ring
  have htrig_id :
      Complex.cos ((k : ℂ) * x) +
        ((ODE.sturmHalfInt q x - h : ℝ) : ℂ) / (k : ℂ) * Complex.sin ((k : ℂ) * x) +
        (γ₀ : ℂ) / (k : ℂ) * Complex.sin ((k : ℂ) * (x - ξ₀)) =
      Complex.cos ((k : ℂ) * x) +
        Complex.sin ((k : ℂ) * x) / (k : ℂ) * (ODE.sturmHalfInt q x : ℂ) -
        (γ₀ : ℂ) * (Complex.sin ((k : ℂ) * ξ₀) / (k : ℂ)) * Complex.cos ((k : ℂ) * x) -
        (h : ℂ) * (Complex.sin ((k : ℂ) * x) / (k : ℂ)) +
        (γ₀ : ℂ) * Complex.cos ((k : ℂ) * ξ₀) * (Complex.sin ((k : ℂ) * x) / (k : ℂ)) := by
    have hs : Complex.sin ((k : ℂ) * ((x : ℂ) - ξ₀)) =
        Complex.sin ((k : ℂ) * x) * Complex.cos ((k : ℂ) * ξ₀) -
          Complex.cos ((k : ℂ) * x) * Complex.sin ((k : ℂ) * ξ₀) := by
      rw [mul_sub, Complex.sin_sub]
    rw [hs]; push_cast; ring
  have hid : eigenfn q (h : WithTop ℝ) γ₀ ξ₀ x ((k : ℂ) ^ 2) -
      (Complex.cos ((k : ℂ) * x) +
        ((ODE.sturmHalfInt q x - h : ℝ) : ℂ) / (k : ℂ) * Complex.sin ((k : ℂ) * x) +
        (γ₀ : ℂ) / (k : ℂ) * Complex.sin ((k : ℂ) * (x - ξ₀))) =
      (ODE.sturmCos q x ((k : ℂ) ^ 2) - Complex.cos ((k : ℂ) * x) -
        Complex.sin ((k : ℂ) * x) / (k : ℂ) * (ODE.sturmHalfInt q x : ℂ)) -
      (γ₀ : ℂ) * (ODE.sturmSin q ξ₀ ((k : ℂ) ^ 2) - Complex.sin ((k : ℂ) * ξ₀) / (k : ℂ)) *
        ODE.sturmCos q x ((k : ℂ) ^ 2) -
      (γ₀ : ℂ) * (Complex.sin ((k : ℂ) * ξ₀) / (k : ℂ)) *
        (ODE.sturmCos q x ((k : ℂ) ^ 2) - Complex.cos ((k : ℂ) * x)) -
      (h : ℂ) * (ODE.sturmSin q x ((k : ℂ) ^ 2) - Complex.sin ((k : ℂ) * x) / (k : ℂ)) +
      (γ₀ : ℂ) * (ODE.sturmCos q ξ₀ ((k : ℂ) ^ 2) - Complex.cos ((k : ℂ) * ξ₀)) *
        ODE.sturmSin q x ((k : ℂ) ^ 2) +
      (γ₀ : ℂ) * Complex.cos ((k : ℂ) * ξ₀) *
        (ODE.sturmSin q x ((k : ℂ) ^ 2) - Complex.sin ((k : ℂ) * x) / (k : ℂ)) := by
    rw [eigenfn_coe, htrig_id]; ring
  have e2 : ‖(γ₀ : ℂ) * (ODE.sturmSin q ξ₀ ((k : ℂ) ^ 2) - Complex.sin ((k : ℂ) * ξ₀) / (k : ℂ)) *
      ODE.sturmCos q x ((k : ℂ) ^ 2)‖ ≤ |γ₀| * K₄ * (1 + M_Q + K₁) / |k| ^ 2 := by
    have hC1 : 1 + M_Q / |k| + K₁ / |k| ^ 2 ≤ 1 + M_Q + K₁ := by
      have hm : M_Q / |k| ≤ M_Q := div_le_self (by positivity) hk
      have hk1 : K₁ / |k| ^ 2 ≤ K₁ := div_le_self hK₁ (one_le_pow₀ hk)
      linarith
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc |γ₀| * ‖ODE.sturmSin q ξ₀ ((k : ℂ) ^ 2) - Complex.sin ((k : ℂ) * ξ₀) / (k : ℂ)‖ *
          ‖ODE.sturmCos q x ((k : ℂ) ^ 2)‖
        ≤ |γ₀| * (K₄ / |k| ^ 2) * (1 + M_Q + K₁) := by gcongr; exact hC_bd.trans hC1
      _ = |γ₀| * K₄ * (1 + M_Q + K₁) / |k| ^ 2 := by ring
  have e3 : ‖(γ₀ : ℂ) * (Complex.sin ((k : ℂ) * ξ₀) / (k : ℂ)) *
      (ODE.sturmCos q x ((k : ℂ) ^ 2) - Complex.cos ((k : ℂ) * x))‖ ≤ |γ₀| * K₃ / |k| ^ 2 := by
    have hsin1 : ‖Complex.sin ((k : ℂ) * ξ₀) / (k : ℂ)‖ ≤ 1 / |k| := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs]
      exact div_le_div_of_nonneg_right (complex_norm_real_sin_mul_le k ξ₀) hk_pos.le
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc |γ₀| * ‖Complex.sin ((k : ℂ) * ξ₀) / (k : ℂ)‖ *
          ‖ODE.sturmCos q x ((k : ℂ) ^ 2) - Complex.cos ((k : ℂ) * x)‖
        ≤ |γ₀| * (1 / |k|) * (K₃ / |k|) := by
          gcongr
      _ = |γ₀| * K₃ / |k| ^ 2 := by ring
  have hS_sub_bd : ‖ODE.sturmSin q x ((k : ℂ) ^ 2) - Complex.sin ((k : ℂ) * x) / (k : ℂ)‖ ≤
      (K₂ + M_Q) / |k| ^ 2 := by
    have h1 : ‖Complex.cos ((k : ℂ) * x) / (k : ℂ) ^ 2 * (ODE.sturmHalfInt q x : ℂ)‖ ≤
        M_Q / |k| ^ 2 := by
      rw [norm_mul, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, Complex.norm_real,
        Real.norm_eq_abs]
      calc ‖Complex.cos ((k : ℂ) * x)‖ / |k| ^ 2 * |ODE.sturmHalfInt q x|
          ≤ 1 / |k| ^ 2 * M_Q := by
            gcongr
            · exact complex_norm_real_cos_mul_le k x
            · exact hMQ x hx
        _ = M_Q / |k| ^ 2 := by ring
    have hK₂_le : K₂ / |k| ^ 3 ≤ K₂ / |k| ^ 2 :=
      div_le_div_of_nonneg_left hK₂ (sq_pos_of_pos hk_pos) (by nlinarith [sq_nonneg |k|])
    have hidS : ODE.sturmSin q x ((k : ℂ) ^ 2) - Complex.sin ((k : ℂ) * x) / (k : ℂ) =
        (ODE.sturmSin q x ((k : ℂ) ^ 2) - Complex.sin ((k : ℂ) * x) / (k : ℂ) +
          Complex.cos ((k : ℂ) * x) / (k : ℂ) ^ 2 * (ODE.sturmHalfInt q x : ℂ)) -
        Complex.cos ((k : ℂ) * x) / (k : ℂ) ^ 2 * (ODE.sturmHalfInt q x : ℂ) := by ring
    rw [hidS]
    exact (norm_sub_le _ _).trans ((add_le_add (hSx.trans hK₂_le) h1).trans_eq (by ring))
  have e4 : ‖(h : ℂ) * (ODE.sturmSin q x ((k : ℂ) ^ 2) - Complex.sin ((k : ℂ) * x) / (k : ℂ))‖ ≤
      |h| * (K₂ + M_Q) / |k| ^ 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left hS_sub_bd (abs_nonneg h)).trans_eq (by ring)
  have e5 : ‖(γ₀ : ℂ) * (ODE.sturmCos q ξ₀ ((k : ℂ) ^ 2) - Complex.cos ((k : ℂ) * ξ₀)) *
      ODE.sturmSin q x ((k : ℂ) ^ 2)‖ ≤ |γ₀| * K₃ * (1 + M_Q + K₂) / |k| ^ 2 := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc |γ₀| * ‖ODE.sturmCos q ξ₀ ((k : ℂ) ^ 2) - Complex.cos ((k : ℂ) * ξ₀)‖ *
          ‖ODE.sturmSin q x ((k : ℂ) ^ 2)‖
        ≤ |γ₀| * (K₃ / |k|) * ((1 + M_Q + K₂) / |k|) := by gcongr
      _ = |γ₀| * K₃ * (1 + M_Q + K₂) / |k| ^ 2 := by ring
  have e6 : ‖(γ₀ : ℂ) * Complex.cos ((k : ℂ) * ξ₀) *
      (ODE.sturmSin q x ((k : ℂ) ^ 2) - Complex.sin ((k : ℂ) * x) / (k : ℂ))‖ ≤
      |γ₀| * (K₂ + M_Q) / |k| ^ 2 := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc |γ₀| * ‖Complex.cos ((k : ℂ) * ξ₀)‖ *
          ‖ODE.sturmSin q x ((k : ℂ) ^ 2) - Complex.sin ((k : ℂ) * x) / (k : ℂ)‖
        ≤ |γ₀| * 1 * ((K₂ + M_Q) / |k| ^ 2) := by
          gcongr; exact complex_norm_real_cos_mul_le k ξ₀
      _ = |γ₀| * (K₂ + M_Q) / |k| ^ 2 := by ring
  rw [hid]
  calc ‖_‖ ≤ ‖_‖ + ‖(γ₀ : ℂ) * Complex.cos ((k : ℂ) * ξ₀) *
          (ODE.sturmSin q x ((k : ℂ) ^ 2) - Complex.sin ((k : ℂ) * x) / (k : ℂ))‖ :=
        norm_add_le _ _
    _ ≤ (‖_‖ + ‖(γ₀ : ℂ) * (ODE.sturmCos q ξ₀ ((k : ℂ) ^ 2) - Complex.cos ((k : ℂ) * ξ₀)) *
          ODE.sturmSin q x ((k : ℂ) ^ 2)‖) + _ := add_le_add (norm_add_le _ _) le_rfl
    _ ≤ (‖_‖ + ‖(h : ℂ) * (ODE.sturmSin q x ((k : ℂ) ^ 2) - Complex.sin ((k : ℂ) * x) / (k : ℂ))‖) +
          _ + _ := add_le_add (add_le_add (norm_sub_le _ _) le_rfl) le_rfl
    _ ≤ (‖_‖ + ‖(γ₀ : ℂ) * (Complex.sin ((k : ℂ) * ξ₀) / (k : ℂ)) *
          (ODE.sturmCos q x ((k : ℂ) ^ 2) - Complex.cos ((k : ℂ) * x))‖) +
          _ + _ + _ := add_le_add (add_le_add (add_le_add (norm_sub_le _ _) le_rfl) le_rfl) le_rfl
    _ ≤ (‖ODE.sturmCos q x ((k : ℂ) ^ 2) - Complex.cos ((k : ℂ) * x) -
            Complex.sin ((k : ℂ) * x) / (k : ℂ) * (ODE.sturmHalfInt q x : ℂ)‖ +
          ‖(γ₀ : ℂ) * (ODE.sturmSin q ξ₀ ((k : ℂ) ^ 2) - Complex.sin ((k : ℂ) * ξ₀) / (k : ℂ)) *
            ODE.sturmCos q x ((k : ℂ) ^ 2)‖) +
          _ + _ + _ + _ :=
        add_le_add (add_le_add (add_le_add (add_le_add (norm_sub_le _ _) le_rfl) le_rfl) le_rfl)
          le_rfl
    _ ≤ (K₁ / |k| ^ 2 + |γ₀| * K₄ * (1 + M_Q + K₁) / |k| ^ 2) + |γ₀| * K₃ / |k| ^ 2 +
          |h| * (K₂ + M_Q) / |k| ^ 2 + |γ₀| * K₃ * (1 + M_Q + K₂) / |k| ^ 2 +
          |γ₀| * (K₂ + M_Q) / |k| ^ 2 := by gcongr
    _ = K / |k| ^ 2 := by dsimp only [K]; ring

/-- Factored real cosine expansion for `eigenfn`: uniformly for `1 ≤ |k|` and `x ∈ [0, 1]`,
`(φ(x, k²)).re = (1 - γ₀ sin(k ξ₀)/k) * (cos(kx) + ((Q(x) - h + γ₀ cos(k ξ₀))/k) sin(kx)) +`
`O(|k|⁻²)`. -/
theorem eigenfn_coe_factored_asymp {q : ℝ → ℝ} (hq : ContDiffOn ℝ 1 q (Icc 0 1))
    (h γ₀ : ℝ) {ξ₀ : ℝ} (hξ₀ : ξ₀ ∈ Icc (0 : ℝ) 1) :
    ∃ K ≥ 0, ∀ k : ℝ, 1 ≤ |k| → ∀ x ∈ Icc (0 : ℝ) 1,
      |(eigenfn q (h : WithTop ℝ) γ₀ ξ₀ x ((k : ℂ) ^ 2)).re -
          (1 - γ₀ * Real.sin (k * ξ₀) / k) *
            (Real.cos (k * x) +
              ((ODE.sturmHalfInt q x - h + γ₀ * Real.cos (k * ξ₀)) / k) *
                Real.sin (k * x))| ≤
        K / |k| ^ 2 := by
  obtain ⟨M₀, hM₀_nn, hM₀⟩ := exists_pot_bound_Icc hq.continuousOn
  obtain ⟨K₁, hK₁, hbd⟩ := eigenfn_coe_asymp hq h γ₀ hξ₀
  let M_Q : ℝ := M₀ / 2
  let K : ℝ := K₁ + |γ₀| * (M_Q + |h| + |γ₀|)
  refine ⟨K, by positivity, fun k hk x hx ↦ ?_⟩
  have hk_ne : k ≠ 0 := fun hk0 ↦ by rw [hk0, abs_zero] at hk; linarith
  have him : (eigenfn q (h : WithTop ℝ) γ₀ ξ₀ x ((k : ℂ) ^ 2)).im = 0 := by
    rw [← Complex.ofReal_pow]; exact eigenfn_ofReal_im hq.continuousOn _ γ₀ ξ₀ x (k ^ 2)
  let t : ℝ := Real.cos (k * x) + (ODE.sturmHalfInt q x - h) / k * Real.sin (k * x) +
    γ₀ / k * Real.sin (k * (x - ξ₀))
  have ht_cast : (t : ℂ) = Complex.cos ((k : ℂ) * x) +
      ((ODE.sturmHalfInt q x - h : ℝ) : ℂ) / (k : ℂ) * Complex.sin ((k : ℂ) * x) +
      (γ₀ : ℂ) / (k : ℂ) * Complex.sin ((k : ℂ) * (x - ξ₀)) := by
    dsimp only [t]; push_cast; simp
  have h1 : |(eigenfn q (h : WithTop ℝ) γ₀ ξ₀ x ((k : ℂ) ^ 2)).re - t| ≤ K₁ / |k| ^ 2 := by
    have hnorm := hbd k hk x hx
    rw [← Complex.re_add_im (eigenfn q (h : WithTop ℝ) γ₀ ξ₀ x ((k : ℂ) ^ 2)), him,
      Complex.ofReal_zero, zero_mul, add_zero, ← ht_cast, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs] at hnorm
    exact hnorm
  have hhid : t - (1 - γ₀ * Real.sin (k * ξ₀) / k) *
      (Real.cos (k * x) + ((ODE.sturmHalfInt q x - h + γ₀ * Real.cos (k * ξ₀)) / k) *
        Real.sin (k * x)) =
      γ₀ * Real.sin (k * ξ₀) * (ODE.sturmHalfInt q x - h + γ₀ * Real.cos (k * ξ₀)) *
        Real.sin (k * x) / k ^ 2 := by
    dsimp only [t]
    rw [show k * (x - ξ₀) = k * x - k * ξ₀ by ring, Real.sin_sub]
    field_simp [hk_ne]; ring
  have h2 : |γ₀ * Real.sin (k * ξ₀) * (ODE.sturmHalfInt q x - h + γ₀ * Real.cos (k * ξ₀)) *
      Real.sin (k * x) / k ^ 2| ≤ (|γ₀| * (M_Q + |h| + |γ₀|)) / |k| ^ 2 := by
    have hMQ : |ODE.sturmHalfInt q x| ≤ M_Q := sturmHalfInt_abs_bound hM₀_nn hM₀ hx
    have hA : |ODE.sturmHalfInt q x - h + γ₀ * Real.cos (k * ξ₀)| ≤ M_Q + |h| + |γ₀| := by
      calc |ODE.sturmHalfInt q x - h + γ₀ * Real.cos (k * ξ₀)|
          ≤ |ODE.sturmHalfInt q x - h| + |γ₀ * Real.cos (k * ξ₀)| := abs_add_le _ _
        _ ≤ (|ODE.sturmHalfInt q x| + |h|) + |γ₀| * 1 := by
            gcongr
            · exact abs_sub _ _
            · rw [abs_mul]; gcongr; exact Real.abs_cos_le_one _
        _ ≤ M_Q + |h| + |γ₀| := by linarith
    rw [abs_div, abs_pow, sq_abs]
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg k)
    rw [abs_mul, abs_mul, abs_mul]
    calc |γ₀| * |Real.sin (k * ξ₀)| * |ODE.sturmHalfInt q x - h + γ₀ * Real.cos (k * ξ₀)| *
          |Real.sin (k * x)|
        ≤ |γ₀| * 1 * (M_Q + |h| + |γ₀|) * 1 := by
          gcongr
          · exact Real.abs_sin_le_one _
          · exact Real.abs_sin_le_one _
      _ = |γ₀| * (M_Q + |h| + |γ₀|) := by ring
  rw [show (eigenfn q (h : WithTop ℝ) γ₀ ξ₀ x ((k : ℂ) ^ 2)).re -
      (1 - γ₀ * Real.sin (k * ξ₀) / k) *
        (Real.cos (k * x) +
          ((ODE.sturmHalfInt q x - h + γ₀ * Real.cos (k * ξ₀)) / k) * Real.sin (k * x)) =
      ((eigenfn q (h : WithTop ℝ) γ₀ ξ₀ x ((k : ℂ) ^ 2)).re - t) +
      (t - (1 - γ₀ * Real.sin (k * ξ₀) / k) *
        (Real.cos (k * x) +
          ((ODE.sturmHalfInt q x - h + γ₀ * Real.cos (k * ξ₀)) / k) * Real.sin (k * x))) by
    ring]
  exact (abs_add_le _ _).trans ((add_le_add h1 (hhid ▸ h2)).trans_eq (by dsimp only [K]; ring))

/-- **Derivative asymptotic (frequency form)**: uniformly for real `1 ≤ |k|` and `x, ξ₀ ∈ [0, 1]`,
`φ'(x, k²) = -k sin(kx) + (Q(x) - h) cos(kx) + γ₀ cos(k(x - ξ₀)) + O(|k|⁻¹)`. -/
theorem eigenfnDeriv_coe_asymp {q : ℝ → ℝ} (hq : ContDiffOn ℝ 1 q (Icc 0 1))
    (h γ₀ : ℝ) {ξ₀ : ℝ} (hξ₀ : ξ₀ ∈ Icc (0 : ℝ) 1) :
    ∃ K ≥ 0, ∀ k : ℝ, 1 ≤ |k| → ∀ x ∈ Icc (0 : ℝ) 1,
      ‖eigenfnDeriv q (h : WithTop ℝ) γ₀ ξ₀ x ((k : ℂ) ^ 2) -
          (-(k : ℂ) * Complex.sin ((k : ℂ) * x) +
            ((ODE.sturmHalfInt q x - h : ℝ) : ℂ) * Complex.cos ((k : ℂ) * x) +
            (γ₀ : ℂ) * Complex.cos ((k : ℂ) * (x - ξ₀)))‖ ≤
        K / |k| := by
  have hqc := hq.continuousOn
  obtain ⟨M₀, hM₀_nn, hM₀⟩ := exists_pot_bound_Icc hqc
  obtain ⟨K₁, hK₁, hC'⟩ := ODE.norm_sturmCosDeriv_sub_le hq
  obtain ⟨K₂, hK₂, hS'⟩ := ODE.norm_sturmSinDeriv_sub_cos_le hq
  obtain ⟨K₃, hK₃, hC0⟩ := ODE.norm_sturmCos_sub_cos_le hqc
  obtain ⟨K₄, hK₄, hS0⟩ := ODE.norm_sturmSin_sub_sin_div_le hqc
  let M_Q : ℝ := M₀ / 2
  have hMQ : ∀ x ∈ Icc (0 : ℝ) 1, |ODE.sturmHalfInt q x| ≤ M_Q :=
    fun x hx ↦ sturmHalfInt_abs_bound hM₀_nn hM₀ hx
  let K : ℝ := K₁ + |γ₀| * K₄ * (1 + M_Q + K₁) + |γ₀| * K₁ + |γ₀| * M_Q +
    |h| * K₂ + |γ₀| * K₃ * (1 + K₂) + |γ₀| * K₂
  refine ⟨K, by positivity, fun k hk x hx ↦ ?_⟩
  have hk_norm : 1 ≤ ‖(k : ℂ)‖ := by simpa only [Complex.norm_real, Real.norm_eq_abs] using hk
  have hk_pos : 0 < |k| := lt_of_lt_of_le zero_lt_one hk
  have him_zero : ∀ r : ℝ, Real.exp (|(k : ℂ).im| * r) = 1 := fun r ↦ by simp
  have hC'x := hC' (k : ℂ) hk_norm x hx
  have hS'x := hS' (k : ℂ) hk_norm x hx
  have hCξ := hC0 (k : ℂ) hk_norm ξ₀ hξ₀
  have hSξ := hS0 (k : ℂ) hk_norm ξ₀ hξ₀
  rw [him_zero, mul_one, Complex.norm_real, Real.norm_eq_abs] at hC'x hS'x hCξ hSξ
  have hC'_bd : ‖ODE.sturmCosDeriv q x ((k : ℂ) ^ 2)‖ ≤ (1 + M_Q + K₁) * |k| := by
    have h1 : ‖-(k : ℂ) * Complex.sin ((k : ℂ) * x)‖ ≤ |k| := by
      rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left (complex_norm_real_sin_mul_le k x) hk_pos.le).trans_eq
        (mul_one |k|)
    have h2 : ‖Complex.cos ((k : ℂ) * x) * (ODE.sturmHalfInt q x : ℂ)‖ ≤ M_Q * |k| := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc ‖Complex.cos ((k : ℂ) * x)‖ * |ODE.sturmHalfInt q x|
          ≤ 1 * M_Q := mul_le_mul (complex_norm_real_cos_mul_le k x) (hMQ x hx)
            (abs_nonneg _) zero_le_one
        _ = M_Q := one_mul _
        _ ≤ M_Q * |k| := le_mul_of_one_le_right (by positivity) hk
    have h3 : K₁ / |k| ≤ K₁ * |k| := by
      calc K₁ / |k| ≤ K₁ := div_le_self hK₁ hk
        _ ≤ K₁ * |k| := le_mul_of_one_le_right hK₁ hk
    have hid : ODE.sturmCosDeriv q x ((k : ℂ) ^ 2) =
        (ODE.sturmCosDeriv q x ((k : ℂ) ^ 2) + (k : ℂ) * Complex.sin ((k : ℂ) * x) -
          Complex.cos ((k : ℂ) * x) * (ODE.sturmHalfInt q x : ℂ)) +
        (-(k : ℂ) * Complex.sin ((k : ℂ) * x)) +
        Complex.cos ((k : ℂ) * x) * (ODE.sturmHalfInt q x : ℂ) := by ring
    rw [hid]
    calc ‖_‖ ≤ (‖_‖ + ‖-(k : ℂ) * Complex.sin ((k : ℂ) * x)‖) +
          ‖Complex.cos ((k : ℂ) * x) * (ODE.sturmHalfInt q x : ℂ)‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ (K₁ / |k| + |k|) + M_Q * |k| := by gcongr
      _ ≤ (K₁ * |k| + |k|) + M_Q * |k| := by gcongr
      _ = (1 + M_Q + K₁) * |k| := by ring
  have hS'_bd : ‖ODE.sturmSinDeriv q x ((k : ℂ) ^ 2)‖ ≤ 1 + K₂ := by
    have hid : ODE.sturmSinDeriv q x ((k : ℂ) ^ 2) =
        (ODE.sturmSinDeriv q x ((k : ℂ) ^ 2) - Complex.cos ((k : ℂ) * x)) +
          Complex.cos ((k : ℂ) * x) := by ring
    rw [hid]
    have hK₂_le : K₂ / |k| ≤ K₂ := div_le_self hK₂ hk
    calc ‖_‖ ≤ ‖ODE.sturmSinDeriv q x ((k : ℂ) ^ 2) - Complex.cos ((k : ℂ) * x)‖ +
          ‖Complex.cos ((k : ℂ) * x)‖ := norm_add_le _ _
      _ ≤ K₂ / |k| + 1 := add_le_add hS'x (complex_norm_real_cos_mul_le k x)
      _ ≤ 1 + K₂ := by linarith
  have htrig_id :
      -(k : ℂ) * Complex.sin ((k : ℂ) * x) +
        ((ODE.sturmHalfInt q x - h : ℝ) : ℂ) * Complex.cos ((k : ℂ) * x) +
        (γ₀ : ℂ) * Complex.cos ((k : ℂ) * (x - ξ₀)) =
      (-(k : ℂ) * Complex.sin ((k : ℂ) * x) +
          Complex.cos ((k : ℂ) * x) * (ODE.sturmHalfInt q x : ℂ)) +
        (γ₀ : ℂ) * (Complex.sin ((k : ℂ) * ξ₀) / (k : ℂ)) *
          ((k : ℂ) * Complex.sin ((k : ℂ) * x)) -
        (h : ℂ) * Complex.cos ((k : ℂ) * x) +
        (γ₀ : ℂ) * Complex.cos ((k : ℂ) * ξ₀) * Complex.cos ((k : ℂ) * x) := by
    have hk_ne : (k : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 fun hk0 ↦ by rw [hk0, abs_zero] at hk; linarith
    have hc : Complex.cos ((k : ℂ) * ((x : ℂ) - ξ₀)) =
        Complex.cos ((k : ℂ) * x) * Complex.cos ((k : ℂ) * ξ₀) +
          Complex.sin ((k : ℂ) * x) * Complex.sin ((k : ℂ) * ξ₀) := by
      rw [mul_sub, Complex.cos_sub]
    rw [hc]; push_cast; field_simp [hk_ne]; ring
  have hid : eigenfnDeriv q (h : WithTop ℝ) γ₀ ξ₀ x ((k : ℂ) ^ 2) -
      (-(k : ℂ) * Complex.sin ((k : ℂ) * x) +
        ((ODE.sturmHalfInt q x - h : ℝ) : ℂ) * Complex.cos ((k : ℂ) * x) +
        (γ₀ : ℂ) * Complex.cos ((k : ℂ) * (x - ξ₀))) =
      (ODE.sturmCosDeriv q x ((k : ℂ) ^ 2) + (k : ℂ) * Complex.sin ((k : ℂ) * x) -
        Complex.cos ((k : ℂ) * x) * (ODE.sturmHalfInt q x : ℂ)) -
      (γ₀ : ℂ) * (ODE.sturmSin q ξ₀ ((k : ℂ) ^ 2) - Complex.sin ((k : ℂ) * ξ₀) / (k : ℂ)) *
        ODE.sturmCosDeriv q x ((k : ℂ) ^ 2) -
      (γ₀ : ℂ) * (Complex.sin ((k : ℂ) * ξ₀) / (k : ℂ)) *
        (ODE.sturmCosDeriv q x ((k : ℂ) ^ 2) + (k : ℂ) * Complex.sin ((k : ℂ) * x) -
          Complex.cos ((k : ℂ) * x) * (ODE.sturmHalfInt q x : ℂ)) -
      (γ₀ : ℂ) * (Complex.sin ((k : ℂ) * ξ₀) / (k : ℂ)) *
        (Complex.cos ((k : ℂ) * x) * (ODE.sturmHalfInt q x : ℂ)) -
      (h : ℂ) * (ODE.sturmSinDeriv q x ((k : ℂ) ^ 2) - Complex.cos ((k : ℂ) * x)) +
      (γ₀ : ℂ) * (ODE.sturmCos q ξ₀ ((k : ℂ) ^ 2) - Complex.cos ((k : ℂ) * ξ₀)) *
        ODE.sturmSinDeriv q x ((k : ℂ) ^ 2) +
      (γ₀ : ℂ) * Complex.cos ((k : ℂ) * ξ₀) *
        (ODE.sturmSinDeriv q x ((k : ℂ) ^ 2) - Complex.cos ((k : ℂ) * x)) := by
    rw [eigenfnDeriv_coe, htrig_id]; ring
  have hsin_div : ‖Complex.sin ((k : ℂ) * ξ₀) / (k : ℂ)‖ ≤ 1 / |k| := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs]
    exact div_le_div_of_nonneg_right (complex_norm_real_sin_mul_le k ξ₀) hk_pos.le
  have e2 : ‖(γ₀ : ℂ) * (ODE.sturmSin q ξ₀ ((k : ℂ) ^ 2) - Complex.sin ((k : ℂ) * ξ₀) / (k : ℂ)) *
      ODE.sturmCosDeriv q x ((k : ℂ) ^ 2)‖ ≤ |γ₀| * K₄ * (1 + M_Q + K₁) / |k| := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc |γ₀| * ‖ODE.sturmSin q ξ₀ ((k : ℂ) ^ 2) - Complex.sin ((k : ℂ) * ξ₀) / (k : ℂ)‖ *
          ‖ODE.sturmCosDeriv q x ((k : ℂ) ^ 2)‖
        ≤ |γ₀| * (K₄ / |k| ^ 2) * ((1 + M_Q + K₁) * |k|) := by gcongr
      _ = |γ₀| * K₄ * (1 + M_Q + K₁) / |k| := by field_simp [hk_pos.ne']
  have e3 : ‖(γ₀ : ℂ) * (Complex.sin ((k : ℂ) * ξ₀) / (k : ℂ)) *
      (ODE.sturmCosDeriv q x ((k : ℂ) ^ 2) + (k : ℂ) * Complex.sin ((k : ℂ) * x) -
        Complex.cos ((k : ℂ) * x) * (ODE.sturmHalfInt q x : ℂ))‖ ≤ |γ₀| * K₁ / |k| := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hK₁_le : K₁ / |k| ^ 2 ≤ K₁ / |k| := by gcongr; exact le_self_pow₀ hk (by norm_num)
    calc |γ₀| * ‖Complex.sin ((k : ℂ) * ξ₀) / (k : ℂ)‖ *
          ‖ODE.sturmCosDeriv q x ((k : ℂ) ^ 2) + (k : ℂ) * Complex.sin ((k : ℂ) * x) -
            Complex.cos ((k : ℂ) * x) * (ODE.sturmHalfInt q x : ℂ)‖
        ≤ |γ₀| * (1 / |k|) * (K₁ / |k|) := by gcongr
      _ = |γ₀| * (K₁ / |k| ^ 2) := by ring
      _ ≤ |γ₀| * (K₁ / |k|) := mul_le_mul_of_nonneg_left hK₁_le (abs_nonneg _)
      _ = |γ₀| * K₁ / |k| := by ring
  have e4 : ‖(γ₀ : ℂ) * (Complex.sin ((k : ℂ) * ξ₀) / (k : ℂ)) *
      (Complex.cos ((k : ℂ) * x) * (ODE.sturmHalfInt q x : ℂ))‖ ≤ |γ₀| * M_Q / |k| := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_real,
      Real.norm_eq_abs]
    calc |γ₀| * ‖Complex.sin ((k : ℂ) * ξ₀) / (k : ℂ)‖ *
          (‖Complex.cos ((k : ℂ) * x)‖ * |ODE.sturmHalfInt q x|)
        ≤ |γ₀| * (1 / |k|) * (1 * M_Q) := by
          gcongr
          · exact complex_norm_real_cos_mul_le k x
          · exact hMQ x hx
      _ = |γ₀| * M_Q / |k| := by ring
  have e5 : ‖(h : ℂ) * (ODE.sturmSinDeriv q x ((k : ℂ) ^ 2) - Complex.cos ((k : ℂ) * x))‖ ≤
      |h| * K₂ / |k| := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left hS'x (abs_nonneg h)).trans_eq (by ring)
  have e6 : ‖(γ₀ : ℂ) * (ODE.sturmCos q ξ₀ ((k : ℂ) ^ 2) - Complex.cos ((k : ℂ) * ξ₀)) *
      ODE.sturmSinDeriv q x ((k : ℂ) ^ 2)‖ ≤ |γ₀| * K₃ * (1 + K₂) / |k| := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc |γ₀| * ‖ODE.sturmCos q ξ₀ ((k : ℂ) ^ 2) - Complex.cos ((k : ℂ) * ξ₀)‖ *
          ‖ODE.sturmSinDeriv q x ((k : ℂ) ^ 2)‖
        ≤ |γ₀| * (K₃ / |k|) * (1 + K₂) := by gcongr
      _ = |γ₀| * K₃ * (1 + K₂) / |k| := by ring
  have e7 : ‖(γ₀ : ℂ) * Complex.cos ((k : ℂ) * ξ₀) *
      (ODE.sturmSinDeriv q x ((k : ℂ) ^ 2) - Complex.cos ((k : ℂ) * x))‖ ≤
      |γ₀| * K₂ / |k| := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc |γ₀| * ‖Complex.cos ((k : ℂ) * ξ₀)‖ *
          ‖ODE.sturmSinDeriv q x ((k : ℂ) ^ 2) - Complex.cos ((k : ℂ) * x)‖
        ≤ |γ₀| * 1 * (K₂ / |k|) := by
          gcongr; exact complex_norm_real_cos_mul_le k ξ₀
      _ = |γ₀| * K₂ / |k| := by ring
  rw [hid]
  calc ‖_‖ ≤ ‖_‖ + ‖(γ₀ : ℂ) * Complex.cos ((k : ℂ) * ξ₀) *
          (ODE.sturmSinDeriv q x ((k : ℂ) ^ 2) - Complex.cos ((k : ℂ) * x))‖ := norm_add_le _ _
    _ ≤ (‖_‖ + ‖(γ₀ : ℂ) * (ODE.sturmCos q ξ₀ ((k : ℂ) ^ 2) - Complex.cos ((k : ℂ) * ξ₀)) *
          ODE.sturmSinDeriv q x ((k : ℂ) ^ 2)‖) + _ := add_le_add (norm_add_le _ _) le_rfl
    _ ≤ (‖_‖ + ‖(h : ℂ) * (ODE.sturmSinDeriv q x ((k : ℂ) ^ 2) - Complex.cos ((k : ℂ) * x))‖) +
          _ + _ := add_le_add (add_le_add (norm_sub_le _ _) le_rfl) le_rfl
    _ ≤ (‖_‖ + ‖(γ₀ : ℂ) * (Complex.sin ((k : ℂ) * ξ₀) / (k : ℂ)) *
          (Complex.cos ((k : ℂ) * x) * (ODE.sturmHalfInt q x : ℂ))‖) +
          _ + _ + _ := add_le_add (add_le_add (add_le_add (norm_sub_le _ _) le_rfl) le_rfl) le_rfl
    _ ≤ (‖_‖ + ‖(γ₀ : ℂ) * (Complex.sin ((k : ℂ) * ξ₀) / (k : ℂ)) *
          (ODE.sturmCosDeriv q x ((k : ℂ) ^ 2) + (k : ℂ) * Complex.sin ((k : ℂ) * x) -
            Complex.cos ((k : ℂ) * x) * (ODE.sturmHalfInt q x : ℂ))‖) +
          _ + _ + _ + _ :=
        add_le_add (add_le_add (add_le_add (add_le_add (norm_sub_le _ _) le_rfl) le_rfl) le_rfl)
          le_rfl
    _ ≤ (‖ODE.sturmCosDeriv q x ((k : ℂ) ^ 2) + (k : ℂ) * Complex.sin ((k : ℂ) * x) -
            Complex.cos ((k : ℂ) * x) * (ODE.sturmHalfInt q x : ℂ)‖ +
          ‖(γ₀ : ℂ) * (ODE.sturmSin q ξ₀ ((k : ℂ) ^ 2) - Complex.sin ((k : ℂ) * ξ₀) / (k : ℂ)) *
            ODE.sturmCosDeriv q x ((k : ℂ) ^ 2)‖) +
          _ + _ + _ + _ + _ :=
        add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (norm_sub_le _ _) le_rfl)
          le_rfl) le_rfl) le_rfl) le_rfl
    _ ≤ (K₁ / |k| + |γ₀| * K₄ * (1 + M_Q + K₁) / |k|) + |γ₀| * K₁ / |k| + |γ₀| * M_Q / |k| +
          |h| * K₂ / |k| + |γ₀| * K₃ * (1 + K₂) / |k| + |γ₀| * K₂ / |k| := by gcongr
    _ = K / |k| := by dsimp only [K]; ring

/-- Uniform `O(1)` bound on the factored derivative remainder
`|(φ'(x, k²)).re - (1 - γ₀ sin(k ξ₀) / k) * (-k sin(kx))| ≤ K'` for `1 ≤ |k|`, `x ∈ [0, 1]`. -/
theorem eigenfnDeriv_coe_factored_bound {q : ℝ → ℝ} (hq : ContDiffOn ℝ 1 q (Icc 0 1))
    (h γ₀ : ℝ) {ξ₀ : ℝ} (hξ₀ : ξ₀ ∈ Icc (0 : ℝ) 1) :
    ∃ K ≥ 0, ∀ k : ℝ, 1 ≤ |k| → ∀ x ∈ Icc (0 : ℝ) 1,
      |(eigenfnDeriv q (h : WithTop ℝ) γ₀ ξ₀ x ((k : ℂ) ^ 2)).re -
          (1 - γ₀ * Real.sin (k * ξ₀) / k) * (-k * Real.sin (k * x))| ≤ K := by
  obtain ⟨M₀, hM₀_nn, hM₀⟩ := exists_pot_bound_Icc hq.continuousOn
  obtain ⟨K₁, hK₁, hbd⟩ := eigenfnDeriv_coe_asymp hq h γ₀ hξ₀
  let M_Q : ℝ := M₀ / 2
  let K : ℝ := K₁ + M_Q + |h| + |γ₀|
  refine ⟨K, by positivity, fun k hk x hx ↦ ?_⟩
  have hk_ne : k ≠ 0 := fun hk0 ↦ by rw [hk0, abs_zero] at hk; linarith
  have him : (eigenfnDeriv q (h : WithTop ℝ) γ₀ ξ₀ x ((k : ℂ) ^ 2)).im = 0 := by
    rw [← Complex.ofReal_pow]; exact eigenfnDeriv_ofReal_im hq.continuousOn _ γ₀ ξ₀ x (k ^ 2)
  let t : ℝ := -k * Real.sin (k * x) + (ODE.sturmHalfInt q x - h) * Real.cos (k * x) +
    γ₀ * Real.cos (k * (x - ξ₀))
  have ht_cast : (t : ℂ) = -(k : ℂ) * Complex.sin ((k : ℂ) * x) +
      ((ODE.sturmHalfInt q x - h : ℝ) : ℂ) * Complex.cos ((k : ℂ) * x) +
      (γ₀ : ℂ) * Complex.cos ((k : ℂ) * (x - ξ₀)) := by
    dsimp only [t]; push_cast; simp
  have h1 : |(eigenfnDeriv q (h : WithTop ℝ) γ₀ ξ₀ x ((k : ℂ) ^ 2)).re - t| ≤ K₁ := by
    have hnorm := hbd k hk x hx
    rw [← Complex.re_add_im (eigenfnDeriv q (h : WithTop ℝ) γ₀ ξ₀ x ((k : ℂ) ^ 2)), him,
      Complex.ofReal_zero, zero_mul, add_zero, ← ht_cast, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs] at hnorm
    exact hnorm.trans (div_le_self hK₁ hk)
  have hhid : t - (1 - γ₀ * Real.sin (k * ξ₀) / k) * (-k * Real.sin (k * x)) =
      (ODE.sturmHalfInt q x - h) * Real.cos (k * x) +
        γ₀ * Real.cos (k * x) * Real.cos (k * ξ₀) := by
    dsimp only [t]
    rw [show k * (x - ξ₀) = k * x - k * ξ₀ by ring, Real.cos_sub]
    field_simp [hk_ne]; ring
  have h2 : |(ODE.sturmHalfInt q x - h) * Real.cos (k * x) +
      γ₀ * Real.cos (k * x) * Real.cos (k * ξ₀)| ≤ M_Q + |h| + |γ₀| := by
    have hMQ : |ODE.sturmHalfInt q x| ≤ M_Q := sturmHalfInt_abs_bound hM₀_nn hM₀ hx
    have ha : |(ODE.sturmHalfInt q x - h) * Real.cos (k * x)| ≤ M_Q + |h| := by
      rw [abs_mul]
      calc |ODE.sturmHalfInt q x - h| * |Real.cos (k * x)|
          ≤ (|ODE.sturmHalfInt q x| + |h|) * 1 :=
            mul_le_mul (abs_sub _ _) (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)
        _ ≤ M_Q + |h| := by linarith
    have hb : |γ₀ * Real.cos (k * x) * Real.cos (k * ξ₀)| ≤ |γ₀| := by
      rw [abs_mul, abs_mul]
      calc |γ₀| * |Real.cos (k * x)| * |Real.cos (k * ξ₀)|
          ≤ |γ₀| * 1 * 1 := by
            gcongr
            · exact Real.abs_cos_le_one _
            · exact Real.abs_cos_le_one _
        _ = |γ₀| := by ring
    exact (abs_add_le _ _).trans (by linarith)
  rw [show (eigenfnDeriv q (h : WithTop ℝ) γ₀ ξ₀ x ((k : ℂ) ^ 2)).re -
      (1 - γ₀ * Real.sin (k * ξ₀) / k) * (-k * Real.sin (k * x)) =
      ((eigenfnDeriv q (h : WithTop ℝ) γ₀ ξ₀ x ((k : ℂ) ^ 2)).re - t) +
      (t - (1 - γ₀ * Real.sin (k * ξ₀) / k) * (-k * Real.sin (k * x))) by ring]
  exact (abs_add_le _ _).trans ((add_le_add h1 (hhid ▸ h2)).trans_eq (by dsimp only [K]; ring))

end FrequencyForm

/-! ### Eigenfunction Asymptotics along `eigenvalSeq` (Lemma 2) -/

section Lemma2

private lemma eventually_eigenFreq_ge_nat {k κ : ℕ → ℝ} {k₀ : ℕ → ℝ} {C M : ℝ}
    (hk₀ : ∀ n : ℕ, (n : ℝ) * π ≤ k₀ n) (hκ : ∀ n : ℕ, |κ n| ≤ M)
    (hk : ∀ᶠ n in atTop, |k n - (k₀ n + κ n / k₀ n)| ≤ C / (n : ℝ) ^ 2) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) ≤ k n ∧ 1 ≤ |k n| := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hκ 0)
  let N_cut : ℕ := max 1 (Nat.ceil (M / π + max C 0 + 1))
  refine (hk.and (eventually_ge_atTop N_cut)).mono fun n ⟨hkn, hn⟩ ↦ ?_
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (le_max_left 1 _).trans hn
  have hceil : M / π + max C 0 + 1 ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 1 _).trans hn)
  have hk₀_ge : (n : ℝ) * π ≤ k₀ n := hk₀ n
  have hk₀_pos : 0 < k₀ n := lt_of_lt_of_le (mul_pos (by linarith) Real.pi_pos) hk₀_ge
  have hκ_le : |κ n / k₀ n| ≤ M / π := by
    rw [abs_div, abs_of_pos hk₀_pos]
    calc |κ n| / k₀ n ≤ M / ((n : ℝ) * π) := by gcongr; exact hκ n
      _ ≤ M / (1 * π) := by gcongr
      _ = M / π := by ring
  have hC_le : C / (n : ℝ) ^ 2 ≤ max C 0 := by
    calc C / (n : ℝ) ^ 2 ≤ max C 0 / (n : ℝ) ^ 2 :=
          div_le_div_of_nonneg_right (le_max_left C 0) (sq_nonneg _)
      _ ≤ max C 0 / 1 := div_le_div_of_nonneg_left (le_max_right C 0) zero_lt_one (one_le_pow₀ hn1)
      _ = max C 0 := div_one _
  have hlow : k₀ n + κ n / k₀ n - max C 0 ≤ k n := by linarith [(abs_le.1 hkn).1]
  have hneg : -(M / π) ≤ κ n / k₀ n := by linarith [(abs_le.1 hκ_le).1]
  have hn_le_k : (n : ℝ) ≤ k n := by
    have h2 : 2 * (n : ℝ) ≤ (n : ℝ) * π := by nlinarith [Real.two_le_pi]
    linarith
  exact ⟨hn_le_k, (hn1.trans hn_le_k).trans (le_abs_self _)⟩

private lemma lemma2_coe_uniform_bounds {q : ℝ → ℝ} {h γ₀ ξ₀ : ℝ}
    {K₁ K₂ M₀ : ℝ} (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂) (hM₀_nn : 0 ≤ M₀)
    (hM₀ : ∀ t ∈ Icc (0 : ℝ) 1, |q t| ≤ M₀)
    (hphi : ∀ k : ℝ, 1 ≤ |k| → ∀ x ∈ Icc (0 : ℝ) 1,
      ‖eigenfn q (h : WithTop ℝ) γ₀ ξ₀ x ((k : ℂ) ^ 2) -
          (Complex.cos ((k : ℂ) * x) +
            ((ODE.sturmHalfInt q x - h : ℝ) : ℂ) / (k : ℂ) * Complex.sin ((k : ℂ) * x) +
            (γ₀ : ℂ) / (k : ℂ) * Complex.sin ((k : ℂ) * (x - ξ₀)))‖ ≤
        K₁ / |k| ^ 2)
    (hphi' : ∀ k : ℝ, 1 ≤ |k| → ∀ x ∈ Icc (0 : ℝ) 1,
      ‖eigenfnDeriv q (h : WithTop ℝ) γ₀ ξ₀ x ((k : ℂ) ^ 2) -
          (-(k : ℂ) * Complex.sin ((k : ℂ) * x) +
            ((ODE.sturmHalfInt q x - h : ℝ) : ℂ) * Complex.cos ((k : ℂ) * x) +
            (γ₀ : ℂ) * Complex.cos ((k : ℂ) * (x - ξ₀)))‖ ≤
        K₂ / |k|)
    {n : ℕ} (hn1 : 1 ≤ n) {k_n : ℝ} {lam_n : ℂ} (hk_pos : 0 < k_n)
    (hlam : lam_n = ((k_n : ℝ) : ℂ) ^ 2) (hn_le_k : (n : ℝ) ≤ k_n) (hk_abs1 : 1 ≤ |k_n|)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ‖eigenfn q (h : WithTop ℝ) γ₀ ξ₀ x lam_n‖ ≤ 1 + M₀ / 2 + |h| + |γ₀| + K₁ ∧
    ‖eigenfn q (h : WithTop ℝ) γ₀ ξ₀ x lam_n -
        (Complex.cos ((k_n : ℂ) * x) +
          ((ODE.sturmHalfInt q x - h : ℝ) : ℂ) / (k_n : ℂ) * Complex.sin ((k_n : ℂ) * x) +
          (γ₀ : ℂ) / (k_n : ℂ) * Complex.sin ((k_n : ℂ) * (x - ξ₀)))‖ ≤ K₁ / (n : ℝ) ^ 2 ∧
    ‖eigenfnDeriv q (h : WithTop ℝ) γ₀ ξ₀ x lam_n -
        (-(k_n : ℂ) * Complex.sin ((k_n : ℂ) * x) +
          ((ODE.sturmHalfInt q x - h : ℝ) : ℂ) * Complex.cos ((k_n : ℂ) * x) +
          (γ₀ : ℂ) * Complex.cos ((k_n : ℂ) * (x - ξ₀)))‖ ≤ K₂ / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn1
  have hk_abs : |k_n| = k_n := abs_of_pos hk_pos
  have hk_ge1 : 1 ≤ k_n := by rwa [← hk_abs]
  have hmain_phi : ‖eigenfn q (h : WithTop ℝ) γ₀ ξ₀ x lam_n -
      (Complex.cos ((k_n : ℂ) * x) +
        ((ODE.sturmHalfInt q x - h : ℝ) : ℂ) / (k_n : ℂ) * Complex.sin ((k_n : ℂ) * x) +
        (γ₀ : ℂ) / (k_n : ℂ) * Complex.sin ((k_n : ℂ) * (x - ξ₀)))‖ ≤ K₁ / (n : ℝ) ^ 2 := by
    rw [hlam]
    have hbd := hphi k_n hk_abs1 x hx
    rw [hk_abs] at hbd
    exact hbd.trans (div_le_div_of_nonneg_left hK₁ (sq_pos_of_pos hn_pos)
      (pow_le_pow_left₀ hn_pos.le hn_le_k 2))
  have hmain_phi' : ‖eigenfnDeriv q (h : WithTop ℝ) γ₀ ξ₀ x lam_n -
      (-(k_n : ℂ) * Complex.sin ((k_n : ℂ) * x) +
        ((ODE.sturmHalfInt q x - h : ℝ) : ℂ) * Complex.cos ((k_n : ℂ) * x) +
        (γ₀ : ℂ) * Complex.cos ((k_n : ℂ) * (x - ξ₀)))‖ ≤ K₂ / (n : ℝ) := by
    rw [hlam]
    have hbd := hphi' k_n hk_abs1 x hx
    rw [hk_abs] at hbd
    exact hbd.trans (div_le_div_of_nonneg_left hK₂ hn_pos hn_le_k)
  have hlead_bd : ‖Complex.cos ((k_n : ℂ) * x) +
      ((ODE.sturmHalfInt q x - h : ℝ) : ℂ) / (k_n : ℂ) * Complex.sin ((k_n : ℂ) * x) +
      (γ₀ : ℂ) / (k_n : ℂ) * Complex.sin ((k_n : ℂ) * (x - ξ₀))‖ ≤ 1 + M₀ / 2 + |h| + |γ₀| := by
    have h1 : ‖Complex.cos ((k_n : ℂ) * x)‖ ≤ 1 := complex_norm_real_cos_mul_le k_n x
    have h2 : ‖((ODE.sturmHalfInt q x - h : ℝ) : ℂ) / (k_n : ℂ) *
        Complex.sin ((k_n : ℂ) * x)‖ ≤ M₀ / 2 + |h| := by
      have hMQ := sturmHalfInt_abs_bound hM₀_nn hM₀ hx
      rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, Complex.norm_real,
        Real.norm_eq_abs, hk_abs]
      calc |ODE.sturmHalfInt q x - h| / k_n * ‖Complex.sin ((k_n : ℂ) * x)‖
          ≤ ((|ODE.sturmHalfInt q x| + |h|) / 1) * 1 :=
            mul_le_mul (div_le_div₀ (by positivity) (abs_sub _ _) zero_lt_one hk_ge1)
              (complex_norm_real_sin_mul_le k_n x) (norm_nonneg _) (by positivity)
        _ ≤ M₀ / 2 + |h| := by linarith
    have h3 : ‖(γ₀ : ℂ) / (k_n : ℂ) * Complex.sin ((k_n : ℂ) * (x - ξ₀))‖ ≤ |γ₀| := by
      rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, Complex.norm_real,
        Real.norm_eq_abs, hk_abs]
      have hsin3 : ‖Complex.sin ((k_n : ℂ) * ((x : ℂ) - ξ₀))‖ ≤ 1 := by
        rw [← Complex.ofReal_sub]; exact complex_norm_real_sin_mul_le k_n (x - ξ₀)
      calc |γ₀| / k_n * ‖Complex.sin ((k_n : ℂ) * ((x : ℂ) - ξ₀))‖
          ≤ (|γ₀| / 1) * 1 :=
            mul_le_mul (div_le_div₀ (abs_nonneg _) le_rfl zero_lt_one hk_ge1)
              hsin3 (norm_nonneg _) (by positivity)
        _ = |γ₀| := by ring
    calc ‖Complex.cos ((k_n : ℂ) * x) +
          ((ODE.sturmHalfInt q x - h : ℝ) : ℂ) / (k_n : ℂ) * Complex.sin ((k_n : ℂ) * x) +
          (γ₀ : ℂ) / (k_n : ℂ) * Complex.sin ((k_n : ℂ) * (x - ξ₀))‖
        ≤ ‖Complex.cos ((k_n : ℂ) * x) +
            ((ODE.sturmHalfInt q x - h : ℝ) : ℂ) / (k_n : ℂ) * Complex.sin ((k_n : ℂ) * x)‖ +
          ‖(γ₀ : ℂ) / (k_n : ℂ) * Complex.sin ((k_n : ℂ) * (x - ξ₀))‖ := norm_add_le _ _
      _ ≤ (‖Complex.cos ((k_n : ℂ) * x)‖ +
            ‖((ODE.sturmHalfInt q x - h : ℝ) : ℂ) / (k_n : ℂ) * Complex.sin ((k_n : ℂ) * x)‖) +
          ‖(γ₀ : ℂ) / (k_n : ℂ) * Complex.sin ((k_n : ℂ) * (x - ξ₀))‖ :=
          add_le_add (norm_add_le _ _) le_rfl
      _ ≤ (1 + (M₀ / 2 + |h|)) + |γ₀| := by gcongr
      _ = 1 + M₀ / 2 + |h| + |γ₀| := by ring
  have hphi_ub : ‖eigenfn q (h : WithTop ℝ) γ₀ ξ₀ x lam_n‖ ≤ 1 + M₀ / 2 + |h| + |γ₀| + K₁ := by
    have hK₁_le : K₁ / (n : ℝ) ^ 2 ≤ K₁ := by
      have hn1_r : (1 : ℝ) ≤ (n : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hn1)
      exact div_le_self hK₁ hn1_r
    have htri := norm_add_le
      (eigenfn q (h : WithTop ℝ) γ₀ ξ₀ x lam_n -
        (Complex.cos ((k_n : ℂ) * x) +
          ((ODE.sturmHalfInt q x - h : ℝ) : ℂ) / (k_n : ℂ) * Complex.sin ((k_n : ℂ) * x) +
          (γ₀ : ℂ) / (k_n : ℂ) * Complex.sin ((k_n : ℂ) * (x - ξ₀))))
      (Complex.cos ((k_n : ℂ) * x) +
        ((ODE.sturmHalfInt q x - h : ℝ) : ℂ) / (k_n : ℂ) * Complex.sin ((k_n : ℂ) * x) +
        (γ₀ : ℂ) / (k_n : ℂ) * Complex.sin ((k_n : ℂ) * (x - ξ₀)))
    rw [sub_add_cancel] at htri
    exact htri.trans ((add_le_add hmain_phi hlead_bd).trans (by linarith))
  exact ⟨hphi_ub, hmain_phi, hmain_phi'⟩

/-- **Lemma 2 (Case (i), `h, H ∈ ℝ`)**: for `q ∈ C¹([0, 1])` and `ξ₀, ξ₁ ∈ [0, 1]`, the
eigenfunction `φ(x, λ_n)` and derivative `φ'(x, λ_n)` satisfy Equation (13) uniformly for
`x ∈ [0, 1]`, together with a uniform `O(1)` bound on `φ(x, λ_n)`. -/
theorem lemma2_caseOne {q : ℝ → ℝ} (hq : ContDiffOn ℝ 1 q (Icc 0 1))
    (h H γ₀ γ₁ : ℝ) {ξ₀ ξ₁ : ℝ} (hξ₀ : ξ₀ ∈ Icc (0 : ℝ) 1) (hξ₁ : ξ₁ ∈ Icc (0 : ℝ) 1) :
    ∃ N₀ : ℕ, ∃ K ≥ 0, ∃ K' ≥ 0, ∃ M ≥ 0, ∀ n ≥ N₀, ∀ x ∈ Icc (0 : ℝ) 1,
      let k_n := eigenFreq q (h : WithTop ℝ) (H : WithTop ℝ) γ₀ γ₁ ξ₀ ξ₁ n
      let lam_n := eigenvalSeq q (h : WithTop ℝ) (H : WithTop ℝ) γ₀ γ₁ ξ₀ ξ₁ n
      ‖eigenfn q (h : WithTop ℝ) γ₀ ξ₀ x lam_n‖ ≤ M ∧
      ‖eigenfn q (h : WithTop ℝ) γ₀ ξ₀ x lam_n -
          (Complex.cos ((k_n : ℂ) * x) +
            ((ODE.sturmHalfInt q x - h : ℝ) : ℂ) / (k_n : ℂ) * Complex.sin ((k_n : ℂ) * x) +
            (γ₀ : ℂ) / (k_n : ℂ) * Complex.sin ((k_n : ℂ) * (x - ξ₀)))‖ ≤ K / (n : ℝ) ^ 2 ∧
      ‖eigenfnDeriv q (h : WithTop ℝ) γ₀ ξ₀ x lam_n -
          (-(k_n : ℂ) * Complex.sin ((k_n : ℂ) * x) +
            ((ODE.sturmHalfInt q x - h : ℝ) : ℂ) * Complex.cos ((k_n : ℂ) * x) +
            (γ₀ : ℂ) * Complex.cos ((k_n : ℂ) * (x - ξ₀)))‖ ≤ K' / (n : ℝ) := by
  obtain ⟨M₀, hM₀_nn, hM₀⟩ := exists_pot_bound_Icc hq.continuousOn
  obtain ⟨N₁, C₁, _, hL1⟩ := lemma1_caseOne hq h H γ₀ γ₁ hξ₀ hξ₁
  obtain ⟨K₁, hK₁, hphi⟩ := eigenfn_coe_asymp hq h γ₀ hξ₀
  obtain ⟨K₂, hK₂, hphi'⟩ := eigenfnDeriv_coe_asymp hq h γ₀ hξ₀
  have hge := eventually_eigenFreq_ge_nat
    (k := eigenFreq q (h : WithTop ℝ) (H : WithTop ℝ) γ₀ γ₁ ξ₀ ξ₁)
    (k₀ := fun n ↦ (n : ℝ) * π) (fun _ ↦ le_rfl)
    (abs_kappaCaseOne_le q h H γ₀ γ₁ ξ₀ ξ₁)
    ((eventually_ge_atTop N₁).mono fun n hn ↦ (hL1 n hn).2.2.2.2)
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.1 hge
  let M : ℝ := 1 + M₀ / 2 + |h| + |γ₀| + K₁
  refine ⟨max 1 (max N₁ N₂), K₁, hK₁, K₂, hK₂, M, by positivity, fun n hn x hx ↦ ?_⟩
  have hn1 : 1 ≤ n := (le_max_left _ _).trans hn
  have hL := hL1 n ((le_max_left _ _).trans ((le_max_right _ _).trans hn))
  have ⟨hn_le_k, hk_abs1⟩ := hN₂ n ((le_max_right _ _).trans ((le_max_right _ _).trans hn))
  exact lemma2_coe_uniform_bounds hK₁ hK₂ hM₀_nn hM₀ hphi hphi' hn1 hL.1 hL.2.1 hn_le_k
    hk_abs1 hx

/-- Factored real cosine and derivative form of Lemma 2 in Case (i) (`h, H ∈ ℝ`), directly
matching the hypotheses of `ODE.cosineProfile_nodalZeros`. -/
theorem lemma2_caseOne_factored {q : ℝ → ℝ} (hq : ContDiffOn ℝ 1 q (Icc 0 1))
    (h H γ₀ γ₁ : ℝ) {ξ₀ ξ₁ : ℝ} (hξ₀ : ξ₀ ∈ Icc (0 : ℝ) 1) (hξ₁ : ξ₁ ∈ Icc (0 : ℝ) 1) :
    ∃ N₀ : ℕ, ∃ C ≥ 0, ∀ n ≥ N₀,
      let k_n := eigenFreq q (h : WithTop ℝ) (H : WithTop ℝ) γ₀ γ₁ ξ₀ ξ₁ n
      let lam_n := eigenvalSeq q (h : WithTop ℝ) (H : WithTop ℝ) γ₀ γ₁ ξ₀ ξ₁ n
      let c_n := 1 - γ₀ * Real.sin (k_n * ξ₀) / k_n
      (1 / 2 ≤ c_n) ∧
      ∀ x ∈ Icc (0 : ℝ) 1,
        |(eigenfn q (h : WithTop ℝ) γ₀ ξ₀ x lam_n).re / c_n -
            (Real.cos (k_n * x) +
              ((ODE.sturmHalfInt q x - h + γ₀ * Real.cos (k_n * ξ₀)) / k_n) *
                Real.sin (k_n * x))| ≤ C / (n : ℝ) ^ 2 ∧
        |(eigenfnDeriv q (h : WithTop ℝ) γ₀ ξ₀ x lam_n).re / c_n -
            (-k_n * Real.sin (k_n * x))| ≤ C := by
  obtain ⟨N₁, _, _, hL1⟩ := lemma1_caseOne hq h H γ₀ γ₁ hξ₀ hξ₁
  obtain ⟨K₁, hK₁, hfact⟩ := eigenfn_coe_factored_asymp hq h γ₀ hξ₀
  obtain ⟨K₂, hK₂, hfact'⟩ := eigenfnDeriv_coe_factored_bound hq h γ₀ hξ₀
  have hge := eventually_eigenFreq_ge_nat
    (k := eigenFreq q (h : WithTop ℝ) (H : WithTop ℝ) γ₀ γ₁ ξ₀ ξ₁)
    (k₀ := fun n ↦ (n : ℝ) * π) (fun _ ↦ le_rfl)
    (abs_kappaCaseOne_le q h H γ₀ γ₁ ξ₀ ξ₁)
    ((eventually_ge_atTop N₁).mono fun n hn ↦ (hL1 n hn).2.2.2.2)
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.1 hge
  let N_c : ℕ := max 1 (Nat.ceil (2 * |γ₀|))
  let C : ℝ := max (2 * K₁) (2 * K₂)
  refine ⟨max N_c (max N₁ N₂), C, by positivity, fun n hn ↦ ?_⟩
  have hnc : N_c ≤ n := (le_max_left _ _).trans hn
  have hn1 : 1 ≤ n := (le_max_left 1 _).trans hnc
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn1
  have hL := hL1 n ((le_max_left _ _).trans ((le_max_right _ _).trans hn))
  have ⟨hn_le_k, hk_abs1⟩ := hN₂ n ((le_max_right _ _).trans ((le_max_right _ _).trans hn))
  let k_n := eigenFreq q (h : WithTop ℝ) (H : WithTop ℝ) γ₀ γ₁ ξ₀ ξ₁ n
  have hk_abs : |k_n| = k_n := abs_of_pos hL.1
  have h2g : 2 * |γ₀| ≤ k_n := by
    have hc : 2 * |γ₀| ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 1 _).trans hnc)
    linarith
  have hc_ge : 1 / 2 ≤ 1 - γ₀ * Real.sin (k_n * ξ₀) / k_n := by
    have hbd : |γ₀ * Real.sin (k_n * ξ₀) / k_n| ≤ 1 / 2 := by
      rw [abs_div, abs_mul, hk_abs, div_le_iff₀ hL.1]
      calc |γ₀| * |Real.sin (k_n * ξ₀)| ≤ |γ₀| * 1 :=
            mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _)
        _ ≤ 1 / 2 * k_n := by linarith
    linarith [(abs_le.1 hbd).2]
  have hc_pos : 0 < 1 - γ₀ * Real.sin (k_n * ξ₀) / k_n := by linarith
  refine ⟨hc_ge, fun x hx ↦ ⟨?_, ?_⟩⟩
  · have h1 := hfact k_n hk_abs1 x hx
    rw [← hL.2.1, hk_abs] at h1
    have hdiv : (eigenfn q (h : WithTop ℝ) γ₀ ξ₀ x (eigenvalSeq q (h : WithTop ℝ) (H : WithTop ℝ)
        γ₀ γ₁ ξ₀ ξ₁ n)).re / (1 - γ₀ * Real.sin (k_n * ξ₀) / k_n) -
        (Real.cos (k_n * x) +
          ((ODE.sturmHalfInt q x - h + γ₀ * Real.cos (k_n * ξ₀)) / k_n) *
            Real.sin (k_n * x)) =
        ((eigenfn q (h : WithTop ℝ) γ₀ ξ₀ x (eigenvalSeq q (h : WithTop ℝ) (H : WithTop ℝ)
          γ₀ γ₁ ξ₀ ξ₁ n)).re - (1 - γ₀ * Real.sin (k_n * ξ₀) / k_n) *
            (Real.cos (k_n * x) +
              ((ODE.sturmHalfInt q x - h + γ₀ * Real.cos (k_n * ξ₀)) / k_n) *
                Real.sin (k_n * x))) / (1 - γ₀ * Real.sin (k_n * ξ₀) / k_n) := by
      field_simp [hc_pos.ne']
    rw [hdiv, abs_div, abs_of_pos hc_pos]
    calc |(_)| / (1 - γ₀ * Real.sin (k_n * ξ₀) / k_n)
        ≤ (K₁ / k_n ^ 2) / (1 / 2) :=
          div_le_div₀ (by positivity) h1 (by norm_num) hc_ge
      _ = 2 * K₁ / k_n ^ 2 := by ring
      _ ≤ 2 * K₁ / (n : ℝ) ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hn_pos)
            (pow_le_pow_left₀ hn_pos.le hn_le_k 2)
      _ ≤ C / (n : ℝ) ^ 2 := div_le_div_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
  · have h1 := hfact' k_n hk_abs1 x hx
    rw [← hL.2.1] at h1
    have hdiv : (eigenfnDeriv q (h : WithTop ℝ) γ₀ ξ₀ x
        (eigenvalSeq q (h : WithTop ℝ) (H : WithTop ℝ) γ₀ γ₁ ξ₀ ξ₁ n)).re /
          (1 - γ₀ * Real.sin (k_n * ξ₀) / k_n) - (-k_n * Real.sin (k_n * x)) =
        ((eigenfnDeriv q (h : WithTop ℝ) γ₀ ξ₀ x
          (eigenvalSeq q (h : WithTop ℝ) (H : WithTop ℝ) γ₀ γ₁ ξ₀ ξ₁ n)).re -
          (1 - γ₀ * Real.sin (k_n * ξ₀) / k_n) * (-k_n * Real.sin (k_n * x))) /
          (1 - γ₀ * Real.sin (k_n * ξ₀) / k_n) := by
      field_simp [hc_pos.ne']
    rw [hdiv, abs_div, abs_of_pos hc_pos]
    calc |(_)| / (1 - γ₀ * Real.sin (k_n * ξ₀) / k_n)
        ≤ K₂ / (1 / 2) := div_le_div₀ hK₂ h1 (by norm_num) hc_ge
      _ = 2 * K₂ := by ring
      _ ≤ C := le_max_right _ _

/-- **Lemma 2 (Case (ii), `h = ∞`, `H ∈ ℝ`)**: `-φ(x, λ_n) = S(x, λ_n)` satisfies
`-φ(x, λ_n) = sin(k_n x)/k_n - Q(x) cos(k_n x)/k_n² + O(n⁻³)` and `-φ'(x, λ_n) = cos(k_n x) +
O(n⁻¹)` uniformly for `x ∈ [0, 1]`. -/
theorem lemma2_caseTwo_neg {q : ℝ → ℝ} (hq : ContDiffOn ℝ 1 q (Icc 0 1))
    (H γ₀ γ₁ ξ₀ : ℝ) {ξ₁ : ℝ} (hξ₁ : ξ₁ ∈ Icc (0 : ℝ) 1) :
    ∃ N₀ : ℕ, ∃ K ≥ 0, ∃ K' ≥ 0, ∀ n ≥ N₀, ∀ x ∈ Icc (0 : ℝ) 1,
      let k_n := eigenFreq q ⊤ (H : WithTop ℝ) γ₀ γ₁ ξ₀ ξ₁ n
      let lam_n := eigenvalSeq q ⊤ (H : WithTop ℝ) γ₀ γ₁ ξ₀ ξ₁ n
      ‖-eigenfn q ⊤ γ₀ ξ₀ x lam_n -
          (Complex.sin ((k_n : ℂ) * x) / (k_n : ℂ) -
            (ODE.sturmHalfInt q x : ℂ) * Complex.cos ((k_n : ℂ) * x) / (k_n : ℂ) ^ 2)‖ ≤
          K / (n : ℝ) ^ 3 ∧
      ‖-eigenfnDeriv q ⊤ γ₀ ξ₀ x lam_n - Complex.cos ((k_n : ℂ) * x)‖ ≤ K' / (n : ℝ) := by
  obtain ⟨N₁, _, _, hL1⟩ := lemma1_caseTwo hq H γ₀ γ₁ ξ₀ hξ₁
  obtain ⟨K₁, hK₁, hS⟩ := ODE.norm_sturmSin_sub_le hq
  obtain ⟨K₂, hK₂, hS'⟩ := ODE.norm_sturmSinDeriv_sub_cos_le hq
  have hge := eventually_eigenFreq_ge_nat
    (k := eigenFreq q ⊤ (H : WithTop ℝ) γ₀ γ₁ ξ₀ ξ₁)
    (k₀ := fun n ↦ ((n : ℝ) + 1 / 2) * π) (fun n ↦ by nlinarith [Real.pi_pos])
    (abs_kappaCaseTwo_le q H γ₁ ξ₁)
    ((eventually_ge_atTop N₁).mono fun n hn ↦ (hL1 n hn).2.2.2.2)
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.1 hge
  refine ⟨max 1 (max N₁ N₂), K₁, hK₁, K₂, hK₂, fun n hn x hx ↦ ?_⟩
  have hn1 : 1 ≤ n := (le_max_left _ _).trans hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn1
  have hL := hL1 n ((le_max_left _ _).trans ((le_max_right _ _).trans hn))
  have ⟨hn_le_k, hk_abs1⟩ := hN₂ n ((le_max_right _ _).trans ((le_max_right _ _).trans hn))
  let k_n := eigenFreq q ⊤ (H : WithTop ℝ) γ₀ γ₁ ξ₀ ξ₁ n
  have hk_norm : 1 ≤ ‖(k_n : ℂ)‖ := by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using hk_abs1
  have him_zero : Real.exp (|(k_n : ℂ).im| * x) = 1 := by simp
  have hk_abs : |k_n| = k_n := abs_of_pos hL.1
  constructor
  · have hSx := hS (k_n : ℂ) hk_norm x hx
    rw [him_zero, mul_one, Complex.norm_real, Real.norm_eq_abs, hk_abs] at hSx
    rw [eigenfn_top, neg_neg]
    have hlam_eq : eigenvalSeq q ⊤ (H : WithTop ℝ) γ₀ γ₁ ξ₀ ξ₁ n = ((k_n : ℝ) : ℂ) ^ 2 :=
      hL.2.1
    have heq : ODE.sturmSin q x (eigenvalSeq q ⊤ (H : WithTop ℝ) γ₀ γ₁ ξ₀ ξ₁ n) -
        (Complex.sin ((k_n : ℂ) * x) / (k_n : ℂ) -
          (ODE.sturmHalfInt q x : ℂ) * Complex.cos ((k_n : ℂ) * x) / (k_n : ℂ) ^ 2) =
        ODE.sturmSin q x ((k_n : ℂ) ^ 2) - Complex.sin ((k_n : ℂ) * x) / (k_n : ℂ) +
          Complex.cos ((k_n : ℂ) * x) / (k_n : ℂ) ^ 2 * (ODE.sturmHalfInt q x : ℂ) := by
      rw [hlam_eq]; ring
    rw [heq]
    exact hSx.trans (div_le_div_of_nonneg_left hK₁ (pow_pos hn_pos 3)
      (pow_le_pow_left₀ hn_pos.le hn_le_k 3))
  · have hS'x := hS' (k_n : ℂ) hk_norm x hx
    rw [him_zero, mul_one, Complex.norm_real, Real.norm_eq_abs, hk_abs] at hS'x
    rw [eigenfnDeriv_top, neg_neg]
    have hlam_eq : eigenvalSeq q ⊤ (H : WithTop ℝ) γ₀ γ₁ ξ₀ ξ₁ n = ((k_n : ℝ) : ℂ) ^ 2 :=
      hL.2.1
    change ‖ODE.sturmSinDeriv q x (eigenvalSeq q ⊤ (H : WithTop ℝ) γ₀ γ₁ ξ₀ ξ₁ n) -
      Complex.cos ((k_n : ℂ) * x)‖ ≤ _
    rw [hlam_eq]
    exact hS'x.trans (div_le_div_of_nonneg_left hK₂ hn_pos hn_le_k)

/-- **Lemma 2 (Case (iii), `h ∈ ℝ`, `H = ∞`, `eigenfn` form + nonvanishing `φ'(1, λ_n)`)**:
`φ(x, λ_n)` satisfies Eq. (13) with `O(1)` bound `M`, and `|(φ'(1, λ_n)).re| ≥ n` eventually. -/
theorem lemma2_caseThree {q : ℝ → ℝ} (hq : ContDiffOn ℝ 1 q (Icc 0 1))
    (h γ₀ γ₁ : ℝ) {ξ₀ : ℝ} (hξ₀ : ξ₀ ∈ Icc (0 : ℝ) 1) (ξ₁ : ℝ) :
    ∃ N₀ : ℕ, ∃ K ≥ 0, ∃ K' ≥ 0, ∃ M ≥ 0, ∀ n ≥ N₀,
      let k_n := eigenFreq q (h : WithTop ℝ) ⊤ γ₀ γ₁ ξ₀ ξ₁ n
      let lam_n := eigenvalSeq q (h : WithTop ℝ) ⊤ γ₀ γ₁ ξ₀ ξ₁ n
      (n : ℝ) ≤ |(eigenfnDeriv q (h : WithTop ℝ) γ₀ ξ₀ 1 lam_n).re| ∧
      ∀ x ∈ Icc (0 : ℝ) 1,
        ‖eigenfn q (h : WithTop ℝ) γ₀ ξ₀ x lam_n‖ ≤ M ∧
        ‖eigenfn q (h : WithTop ℝ) γ₀ ξ₀ x lam_n -
            (Complex.cos ((k_n : ℂ) * x) +
              ((ODE.sturmHalfInt q x - h : ℝ) : ℂ) / (k_n : ℂ) * Complex.sin ((k_n : ℂ) * x) +
              (γ₀ : ℂ) / (k_n : ℂ) * Complex.sin ((k_n : ℂ) * (x - ξ₀)))‖ ≤ K / (n : ℝ) ^ 2 ∧
        ‖eigenfnDeriv q (h : WithTop ℝ) γ₀ ξ₀ x lam_n -
            (-(k_n : ℂ) * Complex.sin ((k_n : ℂ) * x) +
              ((ODE.sturmHalfInt q x - h : ℝ) : ℂ) * Complex.cos ((k_n : ℂ) * x) +
              (γ₀ : ℂ) * Complex.cos ((k_n : ℂ) * (x - ξ₀)))‖ ≤ K' / (n : ℝ) := by
  obtain ⟨M₀, hM₀_nn, hM₀⟩ := exists_pot_bound_Icc hq.continuousOn
  obtain ⟨N₁, C₁, _, hL1⟩ := lemma1_caseThree hq h γ₀ γ₁ hξ₀ ξ₁
  obtain ⟨K₁, hK₁, hphi⟩ := eigenfn_coe_asymp hq h γ₀ hξ₀
  obtain ⟨K₂, hK₂, hphi'⟩ := eigenfnDeriv_coe_asymp hq h γ₀ hξ₀
  let M_k : ℝ := |ODE.sturmHalfInt q 1 - h| + |γ₀|
  have hge := eventually_eigenFreq_ge_nat
    (k := eigenFreq q (h : WithTop ℝ) ⊤ γ₀ γ₁ ξ₀ ξ₁)
    (k₀ := fun n ↦ ((n : ℝ) + 1 / 2) * π) (fun n ↦ by nlinarith [Real.pi_pos])
    (abs_kappaCaseThree_le q h γ₀ ξ₀)
    ((eventually_ge_atTop N₁).mono fun n hn ↦ (hL1 n hn).2.2.2.2)
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.1 hge
  let B_lb : ℝ := 4 * (M_k / π + max C₁ 0 + 1 + |ODE.sturmHalfInt q 1 - h| + |γ₀| + K₂)
  let N_lb : ℕ := max 1 (Nat.ceil B_lb)
  let M : ℝ := 1 + M₀ / 2 + |h| + |γ₀| + K₁
  refine ⟨max N_lb (max N₁ N₂), K₁, hK₁, K₂, hK₂, M, by positivity, fun n hn ↦ ?_⟩
  have hnlb : N_lb ≤ n := (le_max_left _ _).trans hn
  have hn1 : 1 ≤ n := (le_max_left 1 _).trans hnlb
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn1
  have hL := hL1 n ((le_max_left _ _).trans ((le_max_right _ _).trans hn))
  have ⟨hn_le_k, hk_abs1⟩ := hN₂ n ((le_max_right _ _).trans ((le_max_right _ _).trans hn))
  let k_n := eigenFreq q (h : WithTop ℝ) ⊤ γ₀ γ₁ ξ₀ ξ₁ n
  have hk_gt : (5 : ℝ) / 2 * (n : ℝ) ≤ k_n := by
    have hceil : B_lb ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 1 _).trans hnlb)
    have hk₀_pos : 0 < ((n : ℝ) + 1 / 2) * π := by positivity
    have hn1r : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have hκ_le : |kappaCaseThree q h γ₀ ξ₀ n / (((n : ℝ) + 1 / 2) * π)| ≤ M_k / π := by
      rw [abs_div, abs_of_pos hk₀_pos]
      calc |kappaCaseThree q h γ₀ ξ₀ n| / (((n : ℝ) + 1 / 2) * π)
          ≤ M_k / (1 * π) := by
            gcongr
            · exact abs_kappaCaseThree_le q h γ₀ ξ₀ n
            · nlinarith [Real.pi_pos, hn1r]
        _ = M_k / π := by ring
    have hC_le : C₁ / (n : ℝ) ^ 2 ≤ max C₁ 0 :=
      (div_le_div_of_nonneg_right (le_max_left C₁ 0) (sq_nonneg _)).trans
        ((div_le_div_of_nonneg_left (le_max_right C₁ 0) zero_lt_one (one_le_pow₀
          (by exact_mod_cast hn1))).trans_eq (div_one _))
    have hlow : ((n : ℝ) + 1 / 2) * π + kappaCaseThree q h γ₀ ξ₀ n / (((n : ℝ) + 1 / 2) * π) -
        max C₁ 0 ≤ k_n := by linarith [(abs_le.1 hL.2.2.2.2).1]
    have hneg : -(M_k / π) ≤ kappaCaseThree q h γ₀ ξ₀ n / (((n : ℝ) + 1 / 2) * π) := by
      linarith [(abs_le.1 hκ_le).1]
    have hπ3 : 3 * (n : ℝ) ≤ ((n : ℝ) + 1 / 2) * π := by nlinarith [Real.pi_gt_three, hn1r]
    have hrem : M_k / π + max C₁ 0 + 1 ≤ (n : ℝ) / 4 := by
      dsimp only [B_lb] at hceil
      linarith [abs_nonneg (ODE.sturmHalfInt q 1 - h), abs_nonneg γ₀]
    linarith
  have h1_mem : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  have hder1 := hphi' k_n hk_abs1 1 h1_mem
  have him1 : (eigenfnDeriv q (h : WithTop ℝ) γ₀ ξ₀ 1
      (eigenvalSeq q (h : WithTop ℝ) ⊤ γ₀ γ₁ ξ₀ ξ₁ n)).im = 0 := by
    rw [hL.2.1, ← Complex.ofReal_pow]
    exact eigenfnDeriv_ofReal_im hq.continuousOn _ γ₀ ξ₀ 1 (k_n ^ 2)
  have hder1_re : |(eigenfnDeriv q (h : WithTop ℝ) γ₀ ξ₀ 1
      (eigenvalSeq q (h : WithTop ℝ) ⊤ γ₀ γ₁ ξ₀ ξ₁ n)).re -
      (-k_n * Real.sin k_n + (ODE.sturmHalfInt q 1 - h) * Real.cos k_n +
        γ₀ * Real.cos (k_n * (1 - ξ₀)))| ≤ K₂ := by
    have hrew : (-(k_n : ℂ) * Complex.sin ((k_n : ℂ) * (1 : ℝ)) +
        ((ODE.sturmHalfInt q 1 - h : ℝ) : ℂ) * Complex.cos ((k_n : ℂ) * (1 : ℝ)) +
        (γ₀ : ℂ) * Complex.cos ((k_n : ℂ) * ((1 : ℝ) - ξ₀))) =
        ((-k_n * Real.sin k_n + (ODE.sturmHalfInt q 1 - h) * Real.cos k_n +
          γ₀ * Real.cos (k_n * (1 - ξ₀)) : ℝ) : ℂ) := by
      push_cast; simp
    rw [← hL.2.1] at hder1
    rw [← Complex.re_add_im (eigenfnDeriv q (h : WithTop ℝ) γ₀ ξ₀ 1 _), him1,
      Complex.ofReal_zero, zero_mul, add_zero, hrew, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs] at hder1
    exact hder1.trans (div_le_self hK₂ hk_abs1)
  have hsin_lb : 1 / 2 ≤ |Real.sin k_n| := by
    have hdiff : |k_n - ((n : ℝ) + 1 / 2) * π| ≤ π / 3 := by
      have hceil : B_lb ≤ (n : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 1 _).trans hnlb)
      have hk₀_pos : 0 < ((n : ℝ) + 1 / 2) * π := by positivity
      have hκ_le : |kappaCaseThree q h γ₀ ξ₀ n / (((n : ℝ) + 1 / 2) * π)| ≤
          (M_k / π) / (n : ℝ) := by
        rw [abs_div, abs_of_pos hk₀_pos]
        calc |kappaCaseThree q h γ₀ ξ₀ n| / (((n : ℝ) + 1 / 2) * π)
            ≤ M_k / ((n : ℝ) * π) := by
              gcongr
              · exact abs_kappaCaseThree_le q h γ₀ ξ₀ n
              · nlinarith [Real.pi_pos]
          _ = (M_k / π) / (n : ℝ) := by ring
      have hC_le : C₁ / (n : ℝ) ^ 2 ≤ max C₁ 0 / (n : ℝ) :=
        (div_le_div_of_nonneg_right (le_max_left C₁ 0) (sq_nonneg _)).trans
          (div_le_div_of_nonneg_left (le_max_right C₁ 0) hn_pos
            (by nlinarith [show (1 : ℝ) ≤ n from by exact_mod_cast hn1]))
      have htri := abs_add_le (k_n - (((n : ℝ) + 1 / 2) * π + kappaCaseThree q h γ₀ ξ₀ n /
          (((n : ℝ) + 1 / 2) * π))) (kappaCaseThree q h γ₀ ξ₀ n / (((n : ℝ) + 1 / 2) * π))
      have h_eq : k_n - ((n : ℝ) + 1 / 2) * π =
          (k_n - (((n : ℝ) + 1 / 2) * π + kappaCaseThree q h γ₀ ξ₀ n / (((n : ℝ) + 1 / 2) * π))) +
          kappaCaseThree q h γ₀ ξ₀ n / (((n : ℝ) + 1 / 2) * π) := by ring
      have hsub_le : |k_n - ((n : ℝ) + 1 / 2) * π| ≤ (max C₁ 0 + M_k / π) / (n : ℝ) := by
        rw [h_eq]
        exact (htri.trans (add_le_add (hL.2.2.2.2.trans hC_le) hκ_le)).trans_eq (by ring)
      have hdiv_le : (max C₁ 0 + M_k / π) / (n : ℝ) ≤ 1 / 4 := by
        have hrem : M_k / π + max C₁ 0 ≤ (n : ℝ) / 4 := by
          dsimp only [B_lb] at hceil
          linarith [abs_nonneg (ODE.sturmHalfInt q 1 - h), abs_nonneg γ₀]
        exact (div_le_iff₀ hn_pos).2 (by linarith)
      exact hsub_le.trans (hdiv_le.trans (by linarith [Real.two_le_pi]))
    set θ : ℝ := k_n - ((n : ℝ) + 1 / 2) * π
    have hsin_eq : Real.sin k_n = (-1 : ℝ) ^ n * Real.cos θ := by
      conv_lhs =>
        rw [show k_n = (θ + π / 2) + (n : ℝ) * π by dsimp only [θ]; ring,
          Real.sin_add_nat_mul_pi, Real.sin_add_pi_div_two]
    have hcos_lb : 1 / 2 ≤ Real.cos θ := by
      have hc := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg θ) (by linarith [Real.pi_pos]) hdiff
      rwa [Real.cos_abs, Real.cos_pi_div_three] at hc
    rw [hsin_eq, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact hcos_lb.trans (le_abs_self _)
  have hder_lb : (n : ℝ) ≤ |(eigenfnDeriv q (h : WithTop ℝ) γ₀ ξ₀ 1
      (eigenvalSeq q (h : WithTop ℝ) ⊤ γ₀ γ₁ ξ₀ ξ₁ n)).re| := by
    have hceil : B_lb ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 1 _).trans hnlb)
    have hrem : |ODE.sturmHalfInt q 1 - h| + |γ₀| + K₂ ≤ (n : ℝ) / 4 := by
      have hM_nn : 0 ≤ M_k := by dsimp only [M_k]; positivity
      have hMk0 : 0 ≤ M_k / π := div_nonneg hM_nn Real.pi_pos.le
      dsimp only [B_lb] at hceil
      linarith [le_max_right C₁ 0, hMk0]
    have hk_half : (5 / 4 : ℝ) * (n : ℝ) ≤ k_n * |Real.sin k_n| := by
      calc (5 / 4 : ℝ) * (n : ℝ) = ((5 / 2 : ℝ) * (n : ℝ)) * (1 / 2) := by ring
        _ ≤ k_n * |Real.sin k_n| := mul_le_mul hk_gt hsin_lb (by positivity) hL.1.le
    have hk_eq_abs : k_n * |Real.sin k_n| = |-k_n * Real.sin k_n| := by
      rw [abs_mul, abs_neg, abs_of_pos hL.1]
    have hc1 : |(ODE.sturmHalfInt q 1 - h) * Real.cos k_n| ≤ |ODE.sturmHalfInt q 1 - h| := by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
    have hc2 : |γ₀ * Real.cos (k_n * (1 - ξ₀))| ≤ |γ₀| := by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
    have htri : |-k_n * Real.sin k_n| ≤
        |(eigenfnDeriv q (h : WithTop ℝ) γ₀ ξ₀ 1
          (eigenvalSeq q (h : WithTop ℝ) ⊤ γ₀ γ₁ ξ₀ ξ₁ n)).re -
          (-k_n * Real.sin k_n + (ODE.sturmHalfInt q 1 - h) * Real.cos k_n +
            γ₀ * Real.cos (k_n * (1 - ξ₀)))| +
        |(eigenfnDeriv q (h : WithTop ℝ) γ₀ ξ₀ 1
          (eigenvalSeq q (h : WithTop ℝ) ⊤ γ₀ γ₁ ξ₀ ξ₁ n)).re| +
        |(ODE.sturmHalfInt q 1 - h) * Real.cos k_n| +
        |γ₀ * Real.cos (k_n * (1 - ξ₀))| := by
      have hid : -k_n * Real.sin k_n =
          ((eigenfnDeriv q (h : WithTop ℝ) γ₀ ξ₀ 1
            (eigenvalSeq q (h : WithTop ℝ) ⊤ γ₀ γ₁ ξ₀ ξ₁ n)).re -
            ((eigenfnDeriv q (h : WithTop ℝ) γ₀ ξ₀ 1
              (eigenvalSeq q (h : WithTop ℝ) ⊤ γ₀ γ₁ ξ₀ ξ₁ n)).re -
              (-k_n * Real.sin k_n + (ODE.sturmHalfInt q 1 - h) * Real.cos k_n +
                γ₀ * Real.cos (k_n * (1 - ξ₀))))) -
            (ODE.sturmHalfInt q 1 - h) * Real.cos k_n -
            γ₀ * Real.cos (k_n * (1 - ξ₀)) := by ring
      conv_lhs => rw [hid]
      calc |(_ - _) - _ - _| ≤ |_ - _ - _| + |γ₀ * Real.cos (k_n * (1 - ξ₀))| := abs_sub _ _
        _ ≤ |_ - _| + |(ODE.sturmHalfInt q 1 - h) * Real.cos k_n| + _ :=
            add_le_add (abs_sub _ _) le_rfl
        _ ≤ |(eigenfnDeriv q (h : WithTop ℝ) γ₀ ξ₀ 1 _).re| +
              |(eigenfnDeriv q (h : WithTop ℝ) γ₀ ξ₀ 1 _).re - _| + _ + _ :=
            add_le_add (add_le_add (abs_sub _ _) le_rfl) le_rfl
        _ = _ := by ring
    linarith
  exact ⟨hder_lb, fun x hx ↦
    lemma2_coe_uniform_bounds hK₁ hK₂ hM₀_nn hM₀ hphi hphi' hn1 hL.1 hL.2.1 hn_le_k hk_abs1 hx⟩

/-- **Lemma 2 (Case (iii), reflected Dirichlet-at-`1` normalization)**: for `q ∈ C¹([0, 1])` and
`ξ₀ ∈ [0, 1]`, `φ(x, λ_n) = (-φ'(1, λ_n)) S_{q_rev}(1 - x, λ_n)` with `|(φ'(1, λ_n)).re| ≥ n`
and `S_{q_rev}(1 - x, λ_n) = sin(k_n(1 - x))/k_n + (Q(x) - Q(1)) cos(k_n(1 - x))/k_n² + O(n⁻³)`
and `S'_{q_rev}(1 - x, λ_n) = cos(k_n(1 - x)) + O(n⁻¹)`. -/
theorem lemma2_caseThree_reflected {q : ℝ → ℝ} (hq : ContDiffOn ℝ 1 q (Icc 0 1))
    (h γ₀ γ₁ : ℝ) {ξ₀ : ℝ} (hξ₀ : ξ₀ ∈ Icc (0 : ℝ) 1) (ξ₁ : ℝ) :
    ∃ N₀ : ℕ, ∃ K ≥ 0, ∃ K' ≥ 0, ∀ n ≥ N₀,
      let k_n := eigenFreq q (h : WithTop ℝ) ⊤ γ₀ γ₁ ξ₀ ξ₁ n
      let lam_n := eigenvalSeq q (h : WithTop ℝ) ⊤ γ₀ γ₁ ξ₀ ξ₁ n
      (n : ℝ) ≤ |(eigenfnDeriv q (h : WithTop ℝ) γ₀ ξ₀ 1 lam_n).re| ∧
      (∀ x ∈ Icc (0 : ℝ) 1,
        eigenfn q (h : WithTop ℝ) γ₀ ξ₀ x lam_n =
          (-eigenfnDeriv q (h : WithTop ℝ) γ₀ ξ₀ 1 lam_n) *
            ODE.sturmSin (reflectedPot q) (1 - x) lam_n ∧
        eigenfnDeriv q (h : WithTop ℝ) γ₀ ξ₀ x lam_n =
          eigenfnDeriv q (h : WithTop ℝ) γ₀ ξ₀ 1 lam_n *
            ODE.sturmSinDeriv (reflectedPot q) (1 - x) lam_n ∧
        ‖ODE.sturmSin (reflectedPot q) (1 - x) lam_n -
            (Complex.sin ((k_n : ℂ) * (1 - x)) / (k_n : ℂ) +
              ((ODE.sturmHalfInt q x - ODE.sturmHalfInt q 1 : ℝ) : ℂ) *
                Complex.cos ((k_n : ℂ) * (1 - x)) / (k_n : ℂ) ^ 2)‖ ≤ K / (n : ℝ) ^ 3 ∧
        ‖ODE.sturmSinDeriv (reflectedPot q) (1 - x) lam_n -
            Complex.cos ((k_n : ℂ) * (1 - x))‖ ≤ K' / (n : ℝ)) := by
  obtain ⟨N₁, C₁, _, hL1⟩ := lemma1_caseThree hq h γ₀ γ₁ hξ₀ ξ₁
  obtain ⟨N₂, _, _, _, _, _, _, hL2⟩ := lemma2_caseThree hq h γ₀ γ₁ hξ₀ ξ₁
  obtain ⟨K₁, hK₁, hS⟩ := ODE.norm_sturmSin_sub_le (contDiffOn_reflectedPot hq)
  obtain ⟨K₂, hK₂, hS'⟩ := ODE.norm_sturmSinDeriv_sub_cos_le (contDiffOn_reflectedPot hq)
  have hge := eventually_eigenFreq_ge_nat
    (k := eigenFreq q (h : WithTop ℝ) ⊤ γ₀ γ₁ ξ₀ ξ₁)
    (k₀ := fun n ↦ ((n : ℝ) + 1 / 2) * π) (fun n ↦ by nlinarith [Real.pi_pos])
    (abs_kappaCaseThree_le q h γ₀ ξ₀)
    ((eventually_ge_atTop N₁).mono fun n hn ↦ (hL1 n hn).2.2.2.2)
  obtain ⟨N₃, hN₃⟩ := eventually_atTop.1 hge
  refine ⟨max 1 (max N₁ (max N₂ N₃)), K₁, hK₁, K₂, hK₂, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := (le_max_left _ _).trans hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn1
  have hL := hL1 n ((le_max_left _ _).trans ((le_max_right _ _).trans hn))
  have hL2n := hL2 n ((le_max_left _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans hn)))
  have ⟨hn_le_k, hk_abs1⟩ := hN₃ n ((le_max_right _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans hn)))
  let k_n := eigenFreq q (h : WithTop ℝ) ⊤ γ₀ γ₁ ξ₀ ξ₁ n
  let lam_n := eigenvalSeq q (h : WithTop ℝ) ⊤ γ₀ γ₁ ξ₀ ξ₁ n
  have hk_norm : 1 ≤ ‖(k_n : ℂ)‖ := by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using hk_abs1
  have hk_abs : |k_n| = k_n := abs_of_pos hL.1
  have hΔ0 : charFun q (h : WithTop ℝ) ⊤ γ₀ γ₁ ξ₀ ξ₁ lam_n = 0 :=
    apply_eq_zero_of_analyticOrderNatAt_ne_zero (by rw [hL.2.2.2.1]; omega)
  have hphi1 : eigenfn q (h : WithTop ℝ) γ₀ ξ₀ 1 lam_n = 0 := by
    have hbr := bdryRight_eigenfn q (h : WithTop ℝ) ⊤ γ₀ γ₁ ξ₀ ξ₁ lam_n
    rw [hΔ0, neg_zero] at hbr
    simpa [bdryRight_top] using hbr
  refine ⟨hL2n.1, fun x hx ↦ ?_⟩
  have hx' : 1 - x ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  obtain ⟨hrep1, hrep2⟩ := eq_mul_sturmSin_reflectedPot hq.continuousOn
    (isSturmEqOn_eigenfn hq.continuousOn (h : WithTop ℝ) γ₀ ξ₀ lam_n) hphi1 hx
  have him_zero : Real.exp (|(k_n : ℂ).im| * (1 - x)) = 1 := by simp
  refine ⟨hrep1, hrep2, ?_, ?_⟩
  · have hSx := hS (k_n : ℂ) hk_norm (1 - x) hx'
    rw [him_zero, mul_one, Complex.norm_real, Real.norm_eq_abs, hk_abs] at hSx
    simp only [Complex.ofReal_sub, Complex.ofReal_one] at hSx
    have hhalf := sturmHalfInt_reflectedPot hq.continuousOn hx
    have hlam_eq : lam_n = ((k_n : ℝ) : ℂ) ^ 2 := hL.2.1
    have heq : ODE.sturmSin (reflectedPot q) (1 - x) lam_n -
        (Complex.sin ((k_n : ℂ) * (1 - x)) / (k_n : ℂ) +
          ((ODE.sturmHalfInt q x - ODE.sturmHalfInt q 1 : ℝ) : ℂ) *
            Complex.cos ((k_n : ℂ) * (1 - x)) / (k_n : ℂ) ^ 2) =
        ODE.sturmSin (reflectedPot q) (1 - x) ((k_n : ℂ) ^ 2) -
          Complex.sin ((k_n : ℂ) * (1 - x)) / (k_n : ℂ) +
          Complex.cos ((k_n : ℂ) * (1 - x)) / (k_n : ℂ) ^ 2 *
            (ODE.sturmHalfInt (reflectedPot q) (1 - x) : ℂ) := by
      rw [hlam_eq, hhalf]; push_cast; ring
    rw [heq]
    exact hSx.trans (div_le_div_of_nonneg_left hK₁ (pow_pos hn_pos 3)
      (pow_le_pow_left₀ hn_pos.le hn_le_k 3))
  · have hS'x := hS' (k_n : ℂ) hk_norm (1 - x) hx'
    rw [him_zero, mul_one, Complex.norm_real, Real.norm_eq_abs, hk_abs] at hS'x
    simp only [Complex.ofReal_sub, Complex.ofReal_one] at hS'x
    have hlam_eq : lam_n = ((k_n : ℝ) : ℂ) ^ 2 := hL.2.1
    change ‖ODE.sturmSinDeriv (reflectedPot q) (1 - x) lam_n -
      Complex.cos ((k_n : ℂ) * (1 - x))‖ ≤ _
    rw [hlam_eq]
    exact hS'x.trans (div_le_div_of_nonneg_left hK₂ hn_pos hn_le_k)

end Lemma2

end Papers.arxiv_2202_03336
