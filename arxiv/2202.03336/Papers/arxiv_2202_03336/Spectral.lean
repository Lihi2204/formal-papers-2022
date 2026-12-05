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

public import Papers.arxiv_2202_03336.SpectralAsymp

import PaperLib.Analysis.ODE.SturmAsymptotics.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# Eigenvalue Asymptotics: Lemma 1 (`arXiv:2202.03336`)

This module formalizes Section 2 Lemma 1 of `main.tex`
(`arXiv:2202.03336`): for `q ∈ C¹([0, 1])` and `ξ₀, ξ₁ ∈ [0, 1]`, the eigenvalues
`λ_n = eigenvalSeq q h H γ₀ γ₁ ξ₀ ξ₁ n` are eventually real, positive, simple, and satisfy
`k_n = √λ_n = k_n⁰ + κ_n / k_n⁰ + O(n⁻²)` in all three boundary-condition cases:

* Case (i) (`h, H ∈ ℝ`): `k_n⁰ = n π`,
  `κ_n = Q(1) + H - h - (-1)^n (γ₁ cos(n π ξ₁) - γ₀ cos(n π (1 - ξ₀)))`.
* Case (ii) (`h = ∞, H ∈ ℝ`): `k_n⁰ = (n + 1/2) π`,
  `κ_n = H + Q(1) - (-1)^n γ₁ sin((n + 1/2) π ξ₁)`.
* Case (iii) (`h ∈ ℝ, H = ∞`): `k_n⁰ = (n + 1/2) π`,
  `κ_n = Q(1) - h + γ₀ cos((n + 1/2) π ξ₀)`.

## Main declarations

* `Papers.arxiv_2202_03336.eigenFreq`: canonical square-root eigenvalue `k_n = √(Re λ_n)`.
* `Papers.arxiv_2202_03336.kappaCaseOne`, `Papers.arxiv_2202_03336.kappaCaseTwo`,
  `Papers.arxiv_2202_03336.kappaCaseThree`, `Papers.arxiv_2202_03336.lemma1BaseFreq`,
  `Papers.arxiv_2202_03336.lemma1Kappa`: asymptotic frequencies and coefficients for Lemma 1.
* `Papers.arxiv_2202_03336.lemma1_caseOne`, `Papers.arxiv_2202_03336.lemma1_caseTwo`,
  `Papers.arxiv_2202_03336.lemma1_caseThree`, `Papers.arxiv_2202_03336.lemma1`: Lemma 1.

## Source correspondence

* `main.tex` (`arXiv:2202.03336`), Section 2 Lemma 1.

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

@[expose] public section

noncomputable section

open Filter Metric Set Topology
open scoped Real

namespace Papers.arxiv_2202_03336

/-! ### Elementary Trigonometric and Bootstrap Helpers -/

section Helpers

private lemma abs_cos_sub_cos_le (x y : ℝ) : |Real.cos x - Real.cos y| ≤ |x - y| := by
  have hid : Real.cos x - Real.cos y = -2 * Real.sin ((x + y) / 2) * Real.sin ((x - y) / 2) := by
    have hx : x = (x + y) / 2 + (x - y) / 2 := by ring
    have hy : y = (x + y) / 2 - (x - y) / 2 := by ring
    calc Real.cos x - Real.cos y
        = Real.cos ((x + y) / 2 + (x - y) / 2) - Real.cos ((x + y) / 2 - (x - y) / 2) := by
          conv_lhs => arg 1; rw [hx]
          conv_lhs => arg 2; rw [hy]
      _ = -2 * Real.sin ((x + y) / 2) * Real.sin ((x - y) / 2) := by
          rw [Real.cos_add, Real.cos_sub]; ring
  rw [hid, abs_mul, abs_mul, abs_neg, abs_two]
  have h1 : |Real.sin ((x + y) / 2)| ≤ 1 := Real.abs_sin_le_one _
  have h2 : |Real.sin ((x - y) / 2)| ≤ |x - y| / 2 := by
    simpa only [abs_div, abs_two] using Real.abs_sin_le_abs (x := (x - y) / 2)
  calc 2 * |Real.sin ((x + y) / 2)| * |Real.sin ((x - y) / 2)|
      ≤ 2 * 1 * (|x - y| / 2) := by gcongr
    _ = |x - y| := by ring

private lemma abs_sin_sub_sin_le (x y : ℝ) : |Real.sin x - Real.sin y| ≤ |x - y| := by
  have hid : Real.sin x - Real.sin y = 2 * Real.cos ((x + y) / 2) * Real.sin ((x - y) / 2) := by
    have hx : x = (x + y) / 2 + (x - y) / 2 := by ring
    have hy : y = (x + y) / 2 - (x - y) / 2 := by ring
    calc Real.sin x - Real.sin y
        = Real.sin ((x + y) / 2 + (x - y) / 2) - Real.sin ((x + y) / 2 - (x - y) / 2) := by
          conv_lhs => arg 1; rw [hx]
          conv_lhs => arg 2; rw [hy]
      _ = 2 * Real.cos ((x + y) / 2) * Real.sin ((x - y) / 2) := by
          rw [Real.sin_add, Real.sin_sub]; ring
  rw [hid, abs_mul, abs_mul, abs_two]
  have h1 : |Real.cos ((x + y) / 2)| ≤ 1 := Real.abs_cos_le_one _
  have h2 : |Real.sin ((x - y) / 2)| ≤ |x - y| / 2 := by
    simpa only [abs_div, abs_two] using Real.abs_sin_le_abs (x := (x - y) / 2)
  calc 2 * |Real.cos ((x + y) / 2)| * |Real.sin ((x - y) / 2)|
      ≤ 2 * 1 * (|x - y| / 2) := by gcongr
    _ = |x - y| := by ring

private lemma trig_bootstrap_bound {k k₀ : ℝ} {n : ℕ} {C : ℝ} (hn : 1 ≤ n)
    (hk₀ : (n : ℝ) * π ≤ k₀) (hclose : |k - k₀| ≤ 1 / 4)
    (hsin : |k * Real.sin (k - k₀)| ≤ C) :
    |k - k₀| ≤ C / (n : ℝ) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := by linarith
  have hk_ge : (π / 2) * (n : ℝ) ≤ k := by
    have hlow : k₀ - 1 / 4 ≤ k := by linarith [(abs_le.1 hclose).1]
    have hquarter : (1 / 4 : ℝ) ≤ (π / 2) * (n : ℝ) := by nlinarith [Real.two_le_pi]
    linarith
  have hk_pos : 0 < k := lt_of_lt_of_le (by positivity) hk_ge
  have hsin_le : |Real.sin (k - k₀)| ≤ C / ((π / 2) * (n : ℝ)) := by
    rw [abs_mul, abs_of_pos hk_pos] at hsin
    have hC0 : 0 ≤ C := (mul_nonneg hk_pos.le (abs_nonneg _)).trans hsin
    exact ((le_div_iff₀' hk_pos).2 hsin).trans
      (div_le_div_of_nonneg_left hC0 (by positivity) hk_ge)
  have hjor := Real.mul_abs_le_abs_sin (hclose.trans (by linarith [Real.two_le_pi]))
  calc |k - k₀| = (π / 2) * (2 / π * |k - k₀|) := by field_simp
    _ ≤ (π / 2) * |Real.sin (k - k₀)| :=
        mul_le_mul_of_nonneg_left hjor (by positivity)
    _ ≤ (π / 2) * (C / ((π / 2) * (n : ℝ))) :=
        mul_le_mul_of_nonneg_left hsin_le (by positivity)
    _ = C / (n : ℝ) := by field_simp [Real.pi_ne_zero, hn_pos.ne']

private lemma abs_cos_sub_neg_one_pow_le {k : ℝ} {n : ℕ} :
    |Real.cos k - (-1 : ℝ) ^ n| ≤ |k - (n : ℝ) * π| := by
  have hcos_n : Real.cos k = (-1 : ℝ) ^ n * Real.cos (k - (n : ℝ) * π) := by
    conv_lhs => rw [show k = (k - (n : ℝ) * π) + (n : ℝ) * π by ring, Real.cos_add_nat_mul_pi]
  rw [hcos_n, show (-1 : ℝ) ^ n * Real.cos (k - (n : ℝ) * π) - (-1 : ℝ) ^ n =
    (-1 : ℝ) ^ n * (Real.cos (k - (n : ℝ) * π) - Real.cos 0) by rw [Real.cos_zero]; ring,
    abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  simpa only [sub_zero] using abs_cos_sub_cos_le (k - (n : ℝ) * π) 0

private lemma abs_sin_sub_neg_one_pow_le {k : ℝ} {n : ℕ} :
    |Real.sin k - (-1 : ℝ) ^ n| ≤ |k - ((n : ℝ) + 1 / 2) * π| := by
  have hsin_n : Real.sin k = (-1 : ℝ) ^ n * Real.cos (k - ((n : ℝ) + 1 / 2) * π) := by
    conv_lhs =>
      rw [show k = ((k - ((n : ℝ) + 1 / 2) * π) + π / 2) + (n : ℝ) * π by ring,
        Real.sin_add_nat_mul_pi, Real.sin_add_pi_div_two]
  rw [hsin_n, show (-1 : ℝ) ^ n * Real.cos (k - ((n : ℝ) + 1 / 2) * π) - (-1 : ℝ) ^ n =
    (-1 : ℝ) ^ n * (Real.cos (k - ((n : ℝ) + 1 / 2) * π) - Real.cos 0) by
    rw [Real.cos_zero]; ring, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  simpa only [sub_zero] using abs_cos_sub_cos_le (k - ((n : ℝ) + 1 / 2) * π) 0

private lemma sin_add_half_mul_pi_one_sub (n : ℕ) (ξ₀ : ℝ) :
    Real.sin (((n : ℝ) + 1 / 2) * π * (1 - ξ₀)) =
      (-1 : ℝ) ^ n * Real.cos (((n : ℝ) + 1 / 2) * π * ξ₀) := by
  have hid : ((n : ℝ) + 1 / 2) * π * (1 - ξ₀) =
      (π / 2 - ((n : ℝ) + 1 / 2) * π * ξ₀) + (n : ℝ) * π := by ring
  rw [hid, Real.sin_add_nat_mul_pi, Real.sin_pi_div_two_sub, mul_comm]

private lemma exists_c1_pot_bound {q : ℝ → ℝ} (hq : ContinuousOn q (Icc 0 1)) :
    ∃ M₀ : ℝ, 0 ≤ M₀ ∧ ∀ t ∈ Icc (0 : ℝ) 1, |q t| ≤ M₀ := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hq
  exact ⟨M, (norm_nonneg (q 0)).trans (hM 0 ⟨le_rfl, zero_le_one⟩),
    fun t ht ↦ by simpa only [Real.norm_eq_abs] using hM t ht⟩

private lemma exists_ne_zero_of_order_one {Δ : ℂ → ℂ} {w : ℂ}
    (hord : analyticOrderNatAt Δ w = 1) : ∃ z : ℂ, Δ z ≠ 0 := by
  by_contra h0; push Not at h0
  have htop : analyticOrderAt Δ w = ⊤ := analyticOrderAt_eq_top.2 (Eventually.of_forall h0)
  simp [analyticOrderNatAt, htop] at hord

end Helpers

/-! ### Canonical Eigenvalue Frequencies and Lemma 1 (`main.tex` Section 2) -/

section Lemma1

/-- Canonical square-root eigenvalue frequency `k_n = √(Re λ_n)` for
`L(q, h, H, γ₀, γ₁, ξ₀, ξ₁)`. -/
def eigenFreq (q : ℝ → ℝ) (h H : WithTop ℝ) (γ₀ γ₁ ξ₀ ξ₁ : ℝ) (n : ℕ) : ℝ :=
  Real.sqrt (eigenvalSeq q h H γ₀ γ₁ ξ₀ ξ₁ n).re

/-- Definitional unfolding of `eigenFreq`. -/
theorem eigenFreq_def (q : ℝ → ℝ) (h H : WithTop ℝ) (γ₀ γ₁ ξ₀ ξ₁ : ℝ) (n : ℕ) :
    eigenFreq q h H γ₀ γ₁ ξ₀ ξ₁ n = Real.sqrt (eigenvalSeq q h H γ₀ γ₁ ξ₀ ξ₁ n).re := rfl

/-- If `eigenvalSeq ... n = ((k : ℝ) : ℂ) ^ 2` with `0 ≤ k`, then `eigenFreq ... n = k`. -/
theorem eigenFreq_eq_of_eq_ofReal_sq {q : ℝ → ℝ} {h H : WithTop ℝ} {γ₀ γ₁ ξ₀ ξ₁ : ℝ} {n : ℕ}
    {k : ℝ} (hk : 0 ≤ k) (heq : eigenvalSeq q h H γ₀ γ₁ ξ₀ ξ₁ n = ((k : ℝ) : ℂ) ^ 2) :
    eigenFreq q h H γ₀ γ₁ ξ₀ ξ₁ n = k := by
  rw [eigenFreq_def, heq, ← Complex.ofReal_pow, Complex.ofReal_re, Real.sqrt_sq hk]

/-- Second-order Lemma 1 coefficient `κ_n` in Case (i) (`h, H ∈ ℝ`):
`Q(1) + H - h - (-1)^n (γ₁ cos(n π ξ₁) - γ₀ cos(n π (1 - ξ₀)))`. -/
def kappaCaseOne (q : ℝ → ℝ) (h H γ₀ γ₁ ξ₀ ξ₁ : ℝ) (n : ℕ) : ℝ :=
  ODE.sturmHalfInt q 1 + H - h -
    (-1 : ℝ) ^ n * (γ₁ * Real.cos ((n : ℝ) * π * ξ₁) - γ₀ * Real.cos ((n : ℝ) * π * (1 - ξ₀)))

/-- Definitional unfolding of `kappaCaseOne`. -/
theorem kappaCaseOne_def (q : ℝ → ℝ) (h H γ₀ γ₁ ξ₀ ξ₁ : ℝ) (n : ℕ) :
    kappaCaseOne q h H γ₀ γ₁ ξ₀ ξ₁ n =
      ODE.sturmHalfInt q 1 + H - h -
        (-1 : ℝ) ^ n *
          (γ₁ * Real.cos ((n : ℝ) * π * ξ₁) - γ₀ * Real.cos ((n : ℝ) * π * (1 - ξ₀))) := rfl

/-- Second-order Lemma 1 coefficient `κ_n` in Case (ii) (`h = ∞, H ∈ ℝ`):
`H + Q(1) - (-1)^n γ₁ sin((n + 1/2) π ξ₁)`. -/
def kappaCaseTwo (q : ℝ → ℝ) (H γ₁ ξ₁ : ℝ) (n : ℕ) : ℝ :=
  H + ODE.sturmHalfInt q 1 - (-1 : ℝ) ^ n * γ₁ * Real.sin (((n : ℝ) + 1 / 2) * π * ξ₁)

/-- Definitional unfolding of `kappaCaseTwo`. -/
theorem kappaCaseTwo_def (q : ℝ → ℝ) (H γ₁ ξ₁ : ℝ) (n : ℕ) :
    kappaCaseTwo q H γ₁ ξ₁ n =
      H + ODE.sturmHalfInt q 1 -
        (-1 : ℝ) ^ n * γ₁ * Real.sin (((n : ℝ) + 1 / 2) * π * ξ₁) := rfl

/-- Second-order Lemma 1 coefficient `κ_n` in Case (iii) (`h ∈ ℝ, H = ∞`):
`Q(1) - h + γ₀ cos((n + 1/2) π ξ₀)`. -/
def kappaCaseThree (q : ℝ → ℝ) (h γ₀ ξ₀ : ℝ) (n : ℕ) : ℝ :=
  ODE.sturmHalfInt q 1 - h + γ₀ * Real.cos (((n : ℝ) + 1 / 2) * π * ξ₀)

/-- Definitional unfolding of `kappaCaseThree`. -/
theorem kappaCaseThree_def (q : ℝ → ℝ) (h γ₀ ξ₀ : ℝ) (n : ℕ) :
    kappaCaseThree q h γ₀ ξ₀ n =
      ODE.sturmHalfInt q 1 - h + γ₀ * Real.cos (((n : ℝ) + 1 / 2) * π * ξ₀) := rfl

/-- Unified leading frequency `k_n⁰` from Lemma 1 (`n π` when `h, H ∈ ℝ`, `(n + 1/2) π` when
exactly one of `h, H` is `∞`). -/
def lemma1BaseFreq (h H : WithTop ℝ) (n : ℕ) : ℝ :=
  WithTop.recTopCoe
    (WithTop.recTopCoe 0 (fun _ ↦ ((n : ℝ) + 1 / 2) * π) H)
    (fun _ ↦ WithTop.recTopCoe (((n : ℝ) + 1 / 2) * π) (fun _ ↦ (n : ℝ) * π) H)
    h

/-- Evaluation of `lemma1BaseFreq` at finite `h, H ∈ ℝ`. -/
@[simp]
theorem lemma1BaseFreq_coe_coe (h H : ℝ) (n : ℕ) :
    lemma1BaseFreq (h : WithTop ℝ) (H : WithTop ℝ) n = (n : ℝ) * π := rfl

/-- Evaluation of `lemma1BaseFreq` at `h = ∞, H ∈ ℝ`. -/
@[simp]
theorem lemma1BaseFreq_top_coe (H : ℝ) (n : ℕ) :
    lemma1BaseFreq ⊤ (H : WithTop ℝ) n = ((n : ℝ) + 1 / 2) * π := rfl

/-- Evaluation of `lemma1BaseFreq` at `h ∈ ℝ, H = ∞`. -/
@[simp]
theorem lemma1BaseFreq_coe_top (h : ℝ) (n : ℕ) :
    lemma1BaseFreq (h : WithTop ℝ) ⊤ n = ((n : ℝ) + 1 / 2) * π := rfl

/-- Unified second-order Lemma 1 coefficient `κ_n` across Cases (i)–(iii). -/
def lemma1Kappa (q : ℝ → ℝ) (h H : WithTop ℝ) (γ₀ γ₁ ξ₀ ξ₁ : ℝ) (n : ℕ) : ℝ :=
  WithTop.recTopCoe
    (WithTop.recTopCoe 0 (fun H₀ ↦ kappaCaseTwo q H₀ γ₁ ξ₁ n) H)
    (fun h₀ ↦ WithTop.recTopCoe (kappaCaseThree q h₀ γ₀ ξ₀ n)
      (fun H₀ ↦ kappaCaseOne q h₀ H₀ γ₀ γ₁ ξ₀ ξ₁ n) H)
    h

/-- Evaluation of `lemma1Kappa` at finite `h, H ∈ ℝ`. -/
@[simp]
theorem lemma1Kappa_coe_coe (q : ℝ → ℝ) (h H γ₀ γ₁ ξ₀ ξ₁ : ℝ) (n : ℕ) :
    lemma1Kappa q (h : WithTop ℝ) (H : WithTop ℝ) γ₀ γ₁ ξ₀ ξ₁ n =
      kappaCaseOne q h H γ₀ γ₁ ξ₀ ξ₁ n := rfl

/-- Evaluation of `lemma1Kappa` at `h = ∞, H ∈ ℝ`. -/
@[simp]
theorem lemma1Kappa_top_coe (q : ℝ → ℝ) (H γ₀ γ₁ ξ₀ ξ₁ : ℝ) (n : ℕ) :
    lemma1Kappa q ⊤ (H : WithTop ℝ) γ₀ γ₁ ξ₀ ξ₁ n = kappaCaseTwo q H γ₁ ξ₁ n := rfl

/-- Evaluation of `lemma1Kappa` at `h ∈ ℝ, H = ∞`. -/
@[simp]
theorem lemma1Kappa_coe_top (q : ℝ → ℝ) (h γ₀ γ₁ ξ₀ ξ₁ : ℝ) (n : ℕ) :
    lemma1Kappa q (h : WithTop ℝ) ⊤ γ₀ γ₁ ξ₀ ξ₁ n = kappaCaseThree q h γ₀ ξ₀ n := rfl

/-- Uniform bound on `|kappaCaseOne q h H γ₀ γ₁ ξ₀ ξ₁ n|`. -/
theorem abs_kappaCaseOne_le (q : ℝ → ℝ) (h H γ₀ γ₁ ξ₀ ξ₁ : ℝ) (n : ℕ) :
    |kappaCaseOne q h H γ₀ γ₁ ξ₀ ξ₁ n| ≤ |ODE.sturmHalfInt q 1 + H - h| + |γ₁| + |γ₀| := by
  rw [kappaCaseOne_def]
  have h2 : |(-1 : ℝ) ^ n * (γ₁ * Real.cos ((n : ℝ) * π * ξ₁) -
      γ₀ * Real.cos ((n : ℝ) * π * (1 - ξ₀)))| ≤ |γ₁| + |γ₀| := by
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    calc |γ₁ * Real.cos ((n : ℝ) * π * ξ₁) - γ₀ * Real.cos ((n : ℝ) * π * (1 - ξ₀))|
        ≤ |γ₁ * Real.cos ((n : ℝ) * π * ξ₁)| + |γ₀ * Real.cos ((n : ℝ) * π * (1 - ξ₀))| :=
          abs_sub _ _
      _ ≤ |γ₁| * 1 + |γ₀| * 1 := by
          rw [abs_mul, abs_mul]
          gcongr
          · exact Real.abs_cos_le_one _
          · exact Real.abs_cos_le_one _
      _ = |γ₁| + |γ₀| := by ring
  linarith [abs_sub (ODE.sturmHalfInt q 1 + H - h)
    ((-1 : ℝ) ^ n * (γ₁ * Real.cos ((n : ℝ) * π * ξ₁) - γ₀ * Real.cos ((n : ℝ) * π * (1 - ξ₀))))]

/-- Uniform bound on `|kappaCaseTwo q H γ₁ ξ₁ n|`. -/
theorem abs_kappaCaseTwo_le (q : ℝ → ℝ) (H γ₁ ξ₁ : ℝ) (n : ℕ) :
    |kappaCaseTwo q H γ₁ ξ₁ n| ≤ |H + ODE.sturmHalfInt q 1| + |γ₁| := by
  rw [kappaCaseTwo_def]
  have h2 : |(-1 : ℝ) ^ n * γ₁ * Real.sin (((n : ℝ) + 1 / 2) * π * ξ₁)| ≤ |γ₁| := by
    rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact mul_le_of_le_one_right (abs_nonneg γ₁) (Real.abs_sin_le_one _)
  linarith [abs_sub (H + ODE.sturmHalfInt q 1)
    ((-1 : ℝ) ^ n * γ₁ * Real.sin (((n : ℝ) + 1 / 2) * π * ξ₁))]

/-- Uniform bound on `|kappaCaseThree q h γ₀ ξ₀ n|`. -/
theorem abs_kappaCaseThree_le (q : ℝ → ℝ) (h γ₀ ξ₀ : ℝ) (n : ℕ) :
    |kappaCaseThree q h γ₀ ξ₀ n| ≤ |ODE.sturmHalfInt q 1 - h| + |γ₀| := by
  rw [kappaCaseThree_def]
  have h2 : |γ₀ * Real.cos (((n : ℝ) + 1 / 2) * π * ξ₀)| ≤ |γ₀| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg γ₀) (Real.abs_cos_le_one _)
  linarith [abs_add_le (ODE.sturmHalfInt q 1 - h)
    (γ₀ * Real.cos (((n : ℝ) + 1 / 2) * π * ξ₀))]

private lemma lemma1_roots {q : ℝ → ℝ} {h H : WithTop ℝ} {γ₀ γ₁ ξ₀ ξ₁ : ℝ}
    {center r : ℕ → ℝ} {N₁ N₂ c₀ : ℕ} (hc0 : c₀ ≤ 1) (hN₂ : 1 ≤ N₂)
    (hΔ : AnalyticOnNhd ℂ (charFun q h H γ₀ γ₁ ξ₀ ξ₁) univ)
    (hcnt : ∀ N ≥ N₁, (∑ᶠ w ∈ ball (0 : ℂ) (r N ^ 2),
      analyticOrderNatAt (charFun q h H γ₀ γ₁ ξ₀ ξ₁) w) = N + c₀)
    (hloc : ∀ n ≥ N₂, ∃ k : ℝ, k ∈ Ioo (center n - 1 / 4) (center n + 1 / 4) ∧
      charFun q h H γ₀ γ₁ ξ₀ ξ₁ ((k : ℂ) ^ 2) = 0 ∧
      (∀ w ∈ ball ((center n : ℝ) : ℂ) (1 / 4),
        charFun q h H γ₀ γ₁ ξ₀ ξ₁ (w ^ 2) = 0 → w = (k : ℂ)) ∧
      analyticOrderNatAt (charFun q h H γ₀ γ₁ ξ₀ ξ₁) ((k : ℂ) ^ 2) = 1)
    (hr_nn : ∀ m, 0 ≤ r m)
    (hk_pos : ∀ n ≥ max N₁ N₂ + c₀, 0 < center n - 1 / 4)
    (hr_lo : ∀ m ≥ max N₁ N₂ + 1, r (m - 1) < center (m - 1 + c₀) - 1 / 4)
    (hr_hi : ∀ m ≥ max N₁ N₂ + 1, center (m - 1 + c₀) + 1 / 4 < r m) :
    ∃ k_raw : ℕ → ℝ,
      (∀ n ≥ N₂,
        k_raw n ∈ Ioo (center n - 1 / 4) (center n + 1 / 4) ∧
        charFun q h H γ₀ γ₁ ξ₀ ξ₁ ((k_raw n : ℂ) ^ 2) = 0 ∧
        analyticOrderNatAt (charFun q h H γ₀ γ₁ ξ₀ ξ₁) ((k_raw n : ℂ) ^ 2) = 1) ∧
      (∀ n ≥ max N₁ N₂ + c₀,
        eigenvalSeq q h H γ₀ γ₁ ξ₀ ξ₁ n = ((k_raw n : ℝ) : ℂ) ^ 2 ∧
        eigenFreq q h H γ₀ γ₁ ξ₀ ξ₁ n = k_raw n ∧
        0 < k_raw n) ∧
      (∀ᶠ n in atTop, |k_raw n - center n| ≤ 1 / 4) := by
  let Δ := charFun q h H γ₀ γ₁ ξ₀ ξ₁
  have hne : ∃ z : ℂ, Δ z ≠ 0 :=
    let ⟨_, _, _, _, hord⟩ := hloc N₂ le_rfl
    exists_ne_zero_of_order_one hord
  let N_loc : ℕ := max N₁ N₂
  let k_raw : ℕ → ℝ := fun n ↦ if hn : n ≥ N₂ then (hloc n hn).choose else 0
  have hk_spec : ∀ n ≥ N₂,
      k_raw n ∈ Ioo (center n - 1 / 4) (center n + 1 / 4) ∧
      Δ ((k_raw n : ℂ) ^ 2) = 0 ∧
      analyticOrderNatAt Δ ((k_raw n : ℂ) ^ 2) = 1 := fun n hn ↦ by
    dsimp only [k_raw]
    simp only [hn, ↓reduceDIte]
    have hs := (hloc n hn).choose_spec
    exact ⟨hs.1, hs.2.1, hs.2.2.2⟩
  have hk_pos' : ∀ n ≥ N_loc + c₀, 0 < k_raw n := fun n hn ↦ by
    have hn2 : n ≥ N₂ := le_trans (le_max_right N₁ N₂) (by dsimp only [N_loc] at hn; omega)
    exact (hk_pos n hn).trans (hk_spec n hn2).1.1
  have hlam : ∀ m ≥ N_loc + 1,
      ((k_raw (m - 1 + c₀) : ℂ) ^ 2) ∈ ball (0 : ℂ) (r m ^ 2) \ ball (0 : ℂ) (r (m - 1) ^ 2) ∧
        Δ ((k_raw (m - 1 + c₀) : ℂ) ^ 2) = 0 := fun m hm ↦ by
    have hidx : N_loc + c₀ ≤ m - 1 + c₀ := by omega
    have hidx2 : N₂ ≤ m - 1 + c₀ :=
      le_trans (le_max_right N₁ N₂) (by dsimp only [N_loc] at hidx; omega)
    obtain ⟨hk_ioo, hk0, _⟩ := hk_spec (m - 1 + c₀) hidx2
    have hkp : 0 < k_raw (m - 1 + c₀) := hk_pos' (m - 1 + c₀) hidx
    have hr_prev : r (m - 1) < k_raw (m - 1 + c₀) := (hr_lo m hm).trans hk_ioo.1
    have hr_next : k_raw (m - 1 + c₀) < r m := hk_ioo.2.trans (hr_hi m hm)
    have hnorm : ‖((k_raw (m - 1 + c₀) : ℂ) ^ 2)‖ = (k_raw (m - 1 + c₀)) ^ 2 := by
      rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hkp]
    refine ⟨⟨?_, ?_⟩, hk0⟩
    · rw [mem_ball_zero_iff, hnorm]
      exact pow_lt_pow_left₀ hr_next hkp.le two_ne_zero
    · rw [mem_ball_zero_iff, hnorm, not_lt]
      exact pow_le_pow_left₀ (hr_nn (m - 1)) hr_prev.le 2
  have hseq := Complex.modulusOrderedZeroSeq_eq_of_ball_count hΔ hne (r := r) (N₀ := N_loc)
    (c₀ := c₀) (fun N hN ↦ hcnt N (le_trans (le_max_left _ _) hN)) hlam
  have hlam_eq : ∀ n ≥ N_loc + c₀,
      eigenvalSeq q h H γ₀ γ₁ ξ₀ ξ₁ n = ((k_raw n : ℝ) : ℂ) ^ 2 := fun n hn ↦ by
    have he := hseq.2 (n + 1 - c₀) (by omega)
    have hid1 : n + 1 - c₀ - 1 + c₀ = n := by omega
    rw [eigenvalSeq_def]
    simpa only [hid1] using he
  have hfreq_eq : ∀ n ≥ N_loc + c₀, eigenFreq q h H γ₀ γ₁ ξ₀ ξ₁ n = k_raw n := fun n hn ↦
    eigenFreq_eq_of_eq_ofReal_sq (hk_pos' n hn).le (hlam_eq n hn)
  have hclose : ∀ᶠ n in atTop, |k_raw n - center n| ≤ 1 / 4 :=
    (eventually_ge_atTop (N_loc + c₀)).mono fun n hn ↦ by
      have hn2 : n ≥ N₂ := le_trans (le_max_right N₁ N₂) (by dsimp only [N_loc] at hn; omega)
      exact abs_le.2 ⟨by linarith [(hk_spec n hn2).1.1], by linarith [(hk_spec n hn2).1.2]⟩
  exact ⟨k_raw, hk_spec, fun n hn ↦ ⟨hlam_eq n hn, hfreq_eq n hn, hk_pos' n hn⟩, hclose⟩

private lemma lemma1_conclude {q : ℝ → ℝ} {h H : WithTop ℝ} {γ₀ γ₁ ξ₀ ξ₁ : ℝ}
    {k₀ κ k_raw : ℕ → ℝ} {N_loc N₂ c₀ : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (hk_spec : ∀ n ≥ N₂,
      k_raw n ∈ Ioo (k₀ n - 1 / 4) (k₀ n + 1 / 4) ∧
      charFun q h H γ₀ γ₁ ξ₀ ξ₁ ((k_raw n : ℂ) ^ 2) = 0 ∧
      analyticOrderNatAt (charFun q h H γ₀ γ₁ ξ₀ ξ₁) ((k_raw n : ℂ) ^ 2) = 1)
    (hseq : ∀ n ≥ N_loc + c₀,
      eigenvalSeq q h H γ₀ γ₁ ξ₀ ξ₁ n = ((k_raw n : ℝ) : ℂ) ^ 2 ∧
      eigenFreq q h H γ₀ γ₁ ξ₀ ξ₁ n = k_raw n ∧
      0 < k_raw n)
    (hN₂_le : N₂ ≤ N_loc + c₀)
    (hasymp_k : ∀ᶠ n in atTop, |k_raw n - (k₀ n + κ n / k₀ n)| ≤ C / (n : ℝ) ^ 2) :
    ∃ N₀ : ℕ, ∃ C' ≥ (0 : ℝ), ∀ n ≥ N₀,
      0 < eigenFreq q h H γ₀ γ₁ ξ₀ ξ₁ n ∧
      eigenvalSeq q h H γ₀ γ₁ ξ₀ ξ₁ n = ((eigenFreq q h H γ₀ γ₁ ξ₀ ξ₁ n : ℝ) : ℂ) ^ 2 ∧
      (eigenvalSeq q h H γ₀ γ₁ ξ₀ ξ₁ n).im = 0 ∧
      analyticOrderNatAt (charFun q h H γ₀ γ₁ ξ₀ ξ₁) (eigenvalSeq q h H γ₀ γ₁ ξ₀ ξ₁ n) = 1 ∧
      |eigenFreq q h H γ₀ γ₁ ξ₀ ξ₁ n - (k₀ n + κ n / k₀ n)| ≤ C' / (n : ℝ) ^ 2 := by
  obtain ⟨N₃, hN₃⟩ := eventually_atTop.1 hasymp_k
  refine ⟨max (N_loc + c₀) N₃, C, hC, fun n hn ↦ ?_⟩
  have hn_loc : n ≥ N_loc + c₀ := (le_max_left _ _).trans hn
  have hn2 : n ≥ N₂ := hN₂_le.trans hn_loc
  obtain ⟨hlam_n, hfreq_n, _⟩ := hseq n hn_loc
  refine ⟨by rwa [hfreq_n], by rw [hfreq_n, hlam_n], ?_, ?_, ?_⟩
  · rw [hlam_n, ← Complex.ofReal_pow, Complex.ofReal_im]
  · rw [hlam_n]; exact (hk_spec n hn2).2.2
  · rw [hfreq_n]; exact hN₃ n ((le_max_right _ _).trans hn)

/-- **Lemma 1 (Case (i), `h, H ∈ ℝ`)**: for `q ∈ C¹([0, 1])` and `ξ₀, ξ₁ ∈ [0, 1]`, the
eigenvalues `λ_n = eigenvalSeq q h H γ₀ γ₁ ξ₀ ξ₁ n` are eventually real, positive, simple, and
satisfy `k_n = √λ_n = n π + κ₁(n) / (n π) + O(n⁻²)`. -/
theorem lemma1_caseOne {q : ℝ → ℝ} (hq : ContDiffOn ℝ 1 q (Icc 0 1))
    (h H γ₀ γ₁ : ℝ) {ξ₀ ξ₁ : ℝ} (hξ₀ : ξ₀ ∈ Icc (0 : ℝ) 1) (hξ₁ : ξ₁ ∈ Icc (0 : ℝ) 1) :
    ∃ N₀ : ℕ, ∃ C ≥ 0, ∀ n ≥ N₀,
      0 < eigenFreq q (h : WithTop ℝ) (H : WithTop ℝ) γ₀ γ₁ ξ₀ ξ₁ n ∧
      eigenvalSeq q (h : WithTop ℝ) (H : WithTop ℝ) γ₀ γ₁ ξ₀ ξ₁ n =
        ((eigenFreq q (h : WithTop ℝ) (H : WithTop ℝ) γ₀ γ₁ ξ₀ ξ₁ n : ℝ) : ℂ) ^ 2 ∧
      (eigenvalSeq q (h : WithTop ℝ) (H : WithTop ℝ) γ₀ γ₁ ξ₀ ξ₁ n).im = 0 ∧
      analyticOrderNatAt (charFun q (h : WithTop ℝ) (H : WithTop ℝ) γ₀ γ₁ ξ₀ ξ₁)
        (eigenvalSeq q (h : WithTop ℝ) (H : WithTop ℝ) γ₀ γ₁ ξ₀ ξ₁ n) = 1 ∧
      |eigenFreq q (h : WithTop ℝ) (H : WithTop ℝ) γ₀ γ₁ ξ₀ ξ₁ n -
          ((n : ℝ) * π + kappaCaseOne q h H γ₀ γ₁ ξ₀ ξ₁ n / ((n : ℝ) * π))| ≤ C / (n : ℝ) ^ 2 := by
  have hqc := hq.continuousOn
  let Δ := charFun q (h : WithTop ℝ) (H : WithTop ℝ) γ₀ γ₁ ξ₀ ξ₁
  have hΔ : AnalyticOnNhd ℂ Δ univ := analyticOnNhd_charFun hqc _ _ _ _ _ _
  have hconj : ∀ z : ℂ, Δ (star z) = star (Δ z) := charFun_conj hqc _ _ _ _ _ _
  obtain ⟨K₀, hK₀, hcoarse⟩ := charFun_coe_coe_sub_mul_sin_le hq h H γ₀ γ₁ hξ₀ hξ₁
  obtain ⟨N₁, hcnt⟩ := rouche_charFun_ball_count_mul_sin hΔ hK₀ hcoarse
  obtain ⟨N₂, hN₂, hloc⟩ :=
    exists_unique_real_root_sq_near_sin hΔ hconj hcoarse (ε := 1 / 4) (by norm_num) le_rfl
  let N_loc : ℕ := max N₁ N₂
  let r : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1 / 2) * π
  obtain ⟨k_raw, hk_spec, hseq, hclose_ev⟩ := lemma1_roots (c₀ := 1) (center := fun n ↦ (n : ℝ) * π)
    (r := r) le_rfl hN₂ hΔ hcnt hloc (fun m ↦ by dsimp only [r]; positivity)
    (fun n hn ↦ by
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
      nlinarith [Real.two_le_pi])
    (fun m hm ↦ by
      have hm1 : 1 ≤ m := by omega
      dsimp only [r]
      rw [Nat.sub_add_cancel hm1, Nat.cast_sub hm1, Nat.cast_one]
      linarith [Real.two_le_pi])
    (fun m hm ↦ by
      have hm1 : 1 ≤ m := by omega
      dsimp only [r]
      rw [Nat.sub_add_cancel hm1]
      linarith [Real.two_le_pi])
  obtain ⟨K₁, hK₁, hasymp⟩ := charFun_coe_coe_asymp hq h H γ₀ γ₁ hξ₀ hξ₁
  let Cb : ℝ := 2 * K₁ / π + |h - H - ODE.sturmHalfInt q 1| + |γ₁| + |γ₀|
  have hK₁_eq : ∀ n ≥ N_loc + 1,
      |k_raw n * Real.sin (k_raw n) + (h - H - ODE.sturmHalfInt q 1) * Real.cos (k_raw n) +
        γ₁ * Real.cos (k_raw n * ξ₁) - γ₀ * Real.cos (k_raw n * (1 - ξ₀))| ≤
        (2 * K₁ / π) / (n : ℝ) := fun n hn ↦ by
    have hn2 : n ≥ N₂ := le_trans (le_max_right _ _) (Nat.le_of_succ_le hn)
    have hn1 : 1 ≤ n := le_trans hN₂ hn2
    obtain ⟨hk_ioo, hk0, _⟩ := hk_spec n hn2
    have hk_ge : (π / 2) * (n : ℝ) ≤ k_raw n := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
      have : (1 / 4 : ℝ) ≤ (π / 2) * (n : ℝ) := by nlinarith [Real.two_le_pi]
      linarith [hk_ioo.1]
    have hk_ge1 : 1 ≤ ‖(k_raw n : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (lt_of_lt_of_le (by positivity) hk_ge)]
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
      nlinarith [Real.two_le_pi]
    have hbd := hasymp (k_raw n : ℂ) hk_ge1
    change ‖Δ ((k_raw n : ℂ) ^ 2) - _‖ ≤ _ at hbd
    dsimp only [Δ] at hbd
    rw [hk0, zero_sub, norm_neg] at hbd
    have hnorm_k : ‖(k_raw n : ℂ)‖ = k_raw n := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (lt_of_lt_of_le (by positivity) hk_ge)]
    have him : |(k_raw n : ℂ).im| = 0 := by simp
    rw [hnorm_k, him, Real.exp_zero, mul_one] at hbd
    have hcast : (k_raw n : ℂ) * Complex.sin (k_raw n : ℂ) +
        ((h - H - ODE.sturmHalfInt q 1 : ℝ) : ℂ) * Complex.cos (k_raw n : ℂ) +
        (γ₁ : ℂ) * Complex.cos ((k_raw n : ℂ) * ξ₁) -
        (γ₀ : ℂ) * Complex.cos ((k_raw n : ℂ) * (1 - ξ₀)) =
        ((k_raw n * Real.sin (k_raw n) + (h - H - ODE.sturmHalfInt q 1) * Real.cos (k_raw n) +
          γ₁ * Real.cos (k_raw n * ξ₁) - γ₀ * Real.cos (k_raw n * (1 - ξ₀)) : ℝ) : ℂ) := by
      push_cast; simp
    rw [hcast, Complex.norm_real, Real.norm_eq_abs] at hbd
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn1
    exact hbd.trans ((div_le_div_of_nonneg_left hK₁ (by positivity) hk_ge).trans_eq (by ring))
  have hboot : ∀ n ≥ N_loc + 1, |k_raw n - (n : ℝ) * π| ≤ Cb / (n : ℝ) := fun n hn ↦ by
    have hn2 : n ≥ N₂ := le_trans (le_max_right _ _) (Nat.le_of_succ_le hn)
    have hn1 : 1 ≤ n := le_trans hN₂ hn2
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn1
    obtain ⟨hk_ioo, _, _⟩ := hk_spec n hn2
    have hclose : |k_raw n - (n : ℝ) * π| ≤ 1 / 4 := abs_le.2 ⟨by linarith [hk_ioo.1],
      by linarith [hk_ioo.2]⟩
    have heq := hK₁_eq n hn
    have h2K : (2 * K₁ / π) / (n : ℝ) ≤ 2 * K₁ / π :=
      div_le_self (by positivity) (Nat.one_le_cast.2 hn1)
    have hsin_cb : |k_raw n * Real.sin (k_raw n - (n : ℝ) * π)| ≤ Cb := by
      have hsin_n : Real.sin (k_raw n) = (-1 : ℝ) ^ n * Real.sin (k_raw n - (n : ℝ) * π) := by
        conv_lhs => rw [show k_raw n = (k_raw n - (n : ℝ) * π) + (n : ℝ) * π by ring,
          Real.sin_add_nat_mul_pi]
      have hsq_pow : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
        rw [← pow_two, ← pow_mul, mul_comm, pow_mul]; norm_num
      have hid_sin : k_raw n * Real.sin (k_raw n - (n : ℝ) * π) =
          (-1 : ℝ) ^ n * (k_raw n * Real.sin (k_raw n)) := by
        rw [hsin_n]
        calc k_raw n * Real.sin (k_raw n - (n : ℝ) * π)
            = 1 * (k_raw n * Real.sin (k_raw n - (n : ℝ) * π)) := by ring
          _ = ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) * (k_raw n * Real.sin (k_raw n - (n : ℝ) * π)) := by
              rw [hsq_pow]
          _ = _ := by ring
      rw [hid_sin, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      have htri : |k_raw n * Real.sin (k_raw n)| ≤
          |k_raw n * Real.sin (k_raw n) + (h - H - ODE.sturmHalfInt q 1) * Real.cos (k_raw n) +
            γ₁ * Real.cos (k_raw n * ξ₁) - γ₀ * Real.cos (k_raw n * (1 - ξ₀))| +
          |(h - H - ODE.sturmHalfInt q 1) * Real.cos (k_raw n)| +
          |γ₁ * Real.cos (k_raw n * ξ₁)| + |γ₀ * Real.cos (k_raw n * (1 - ξ₀))| := by
        have hid : k_raw n * Real.sin (k_raw n) =
            (k_raw n * Real.sin (k_raw n) +
              (h - H - ODE.sturmHalfInt q 1) * Real.cos (k_raw n) +
              γ₁ * Real.cos (k_raw n * ξ₁) - γ₀ * Real.cos (k_raw n * (1 - ξ₀))) -
            (h - H - ODE.sturmHalfInt q 1) * Real.cos (k_raw n) -
            γ₁ * Real.cos (k_raw n * ξ₁) + γ₀ * Real.cos (k_raw n * (1 - ξ₀)) := by ring
        conv_lhs => rw [hid]
        calc |(_ - _) - _ + _| ≤ |_ - _ - _| + |γ₀ * Real.cos (k_raw n * (1 - ξ₀))| :=
              abs_add_le _ _
          _ ≤ |_ - _| + |γ₁ * Real.cos (k_raw n * ξ₁)| + _ :=
              add_le_add (abs_sub _ _) le_rfl
          _ ≤ _ := add_le_add (add_le_add (abs_sub _ _) le_rfl) le_rfl
      have hc1 : |(h - H - ODE.sturmHalfInt q 1) * Real.cos (k_raw n)| ≤
          |h - H - ODE.sturmHalfInt q 1| := by
        rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
      have hc2 : |γ₁ * Real.cos (k_raw n * ξ₁)| ≤ |γ₁| := by
        rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
      have hc3 : |γ₀ * Real.cos (k_raw n * (1 - ξ₀))| ≤ |γ₀| := by
        rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
      dsimp only [Cb]
      linarith
    exact trig_bootstrap_bound hn1 le_rfl hclose hsin_cb
  let C_alt : ℝ := 2 * K₁ / π + (|h - H - ODE.sturmHalfInt q 1| + |γ₁| + |γ₀|) * Cb
  have halt : ∀ᶠ n in atTop,
      |k_raw n * Real.sin (k_raw n) + (-1 : ℝ) ^ n * (-kappaCaseOne q h H γ₀ γ₁ ξ₀ ξ₁ n)| ≤
        C_alt / (n : ℝ) := by
    refine (eventually_ge_atTop (N_loc + 1)).mono fun n hn ↦ ?_
    have h1 := hK₁_eq n hn
    have hb := hboot n hn
    have hsq_pow : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
      rw [← pow_two, ← pow_mul, mul_comm, pow_mul]; norm_num
    have hid : k_raw n * Real.sin (k_raw n) +
        (-1 : ℝ) ^ n * (-kappaCaseOne q h H γ₀ γ₁ ξ₀ ξ₁ n) =
        (k_raw n * Real.sin (k_raw n) + (h - H - ODE.sturmHalfInt q 1) * Real.cos (k_raw n) +
          γ₁ * Real.cos (k_raw n * ξ₁) - γ₀ * Real.cos (k_raw n * (1 - ξ₀))) -
        (h - H - ODE.sturmHalfInt q 1) * (Real.cos (k_raw n) - (-1 : ℝ) ^ n) -
        γ₁ * (Real.cos (k_raw n * ξ₁) - Real.cos ((n : ℝ) * π * ξ₁)) +
        γ₀ * (Real.cos (k_raw n * (1 - ξ₀)) - Real.cos ((n : ℝ) * π * (1 - ξ₀))) := by
      rw [kappaCaseOne_def]
      calc k_raw n * Real.sin (k_raw n) + (-1 : ℝ) ^ n * (-(ODE.sturmHalfInt q 1 + H - h -
            (-1 : ℝ) ^ n * (γ₁ * Real.cos ((n : ℝ) * π * ξ₁) -
              γ₀ * Real.cos ((n : ℝ) * π * (1 - ξ₀)))))
          = k_raw n * Real.sin (k_raw n) + (-1 : ℝ) ^ n * (h - H - ODE.sturmHalfInt q 1) +
              ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) * (γ₁ * Real.cos ((n : ℝ) * π * ξ₁) -
                γ₀ * Real.cos ((n : ℝ) * π * (1 - ξ₀))) := by ring
        _ = _ := by rw [hsq_pow]; ring
    have he1 : |(h - H - ODE.sturmHalfInt q 1) * (Real.cos (k_raw n) - (-1 : ℝ) ^ n)| ≤
        |h - H - ODE.sturmHalfInt q 1| * (Cb / (n : ℝ)) := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_cos_sub_neg_one_pow_le.trans hb) (abs_nonneg _)
    have he2 : |γ₁ * (Real.cos (k_raw n * ξ₁) - Real.cos ((n : ℝ) * π * ξ₁))| ≤
        |γ₁| * (Cb / (n : ℝ)) := by
      rw [abs_mul]
      have hdiff : |Real.cos (k_raw n * ξ₁) - Real.cos ((n : ℝ) * π * ξ₁)| ≤ Cb / (n : ℝ) := by
        calc |Real.cos (k_raw n * ξ₁) - Real.cos ((n : ℝ) * π * ξ₁)|
            ≤ |k_raw n * ξ₁ - (n : ℝ) * π * ξ₁| := abs_cos_sub_cos_le _ _
          _ = |k_raw n - (n : ℝ) * π| * |ξ₁| := by rw [← sub_mul, abs_mul]
          _ ≤ (Cb / (n : ℝ)) * 1 := by
              gcongr
              exact abs_le.2 ⟨by linarith [hξ₁.1], hξ₁.2⟩
          _ = Cb / (n : ℝ) := mul_one _
      exact mul_le_mul_of_nonneg_left hdiff (abs_nonneg _)
    have he3 : |γ₀ * (Real.cos (k_raw n * (1 - ξ₀)) - Real.cos ((n : ℝ) * π * (1 - ξ₀)))| ≤
        |γ₀| * (Cb / (n : ℝ)) := by
      rw [abs_mul]
      have hdiff : |Real.cos (k_raw n * (1 - ξ₀)) - Real.cos ((n : ℝ) * π * (1 - ξ₀))| ≤
          Cb / (n : ℝ) := by
        calc |Real.cos (k_raw n * (1 - ξ₀)) - Real.cos ((n : ℝ) * π * (1 - ξ₀))|
            ≤ |k_raw n * (1 - ξ₀) - (n : ℝ) * π * (1 - ξ₀)| := abs_cos_sub_cos_le _ _
          _ = |k_raw n - (n : ℝ) * π| * |1 - ξ₀| := by rw [← sub_mul, abs_mul]
          _ ≤ (Cb / (n : ℝ)) * 1 := by
              gcongr
              exact abs_le.2 ⟨by linarith [hξ₀.2], by linarith [hξ₀.1]⟩
          _ = Cb / (n : ℝ) := mul_one _
      exact mul_le_mul_of_nonneg_left hdiff (abs_nonneg _)
    rw [hid]
    calc |(_ - _ - _) + _| ≤ |_ - _ - _| + |γ₀ * _| := abs_add_le _ _
      _ ≤ |_ - _| + |γ₁ * _| + |γ₀ * _| := add_le_add (abs_sub _ _) le_rfl
      _ ≤ |_| + |(h - H - ODE.sturmHalfInt q 1) * _| + |γ₁ * _| + |γ₀ * _| :=
          add_le_add (add_le_add (abs_sub _ _) le_rfl) le_rfl
      _ ≤ (2 * K₁ / π) / (n : ℝ) + |h - H - ODE.sturmHalfInt q 1| * (Cb / (n : ℝ)) +
            |γ₁| * (Cb / (n : ℝ)) + |γ₀| * (Cb / (n : ℝ)) := by gcongr
      _ = C_alt / (n : ℝ) := by dsimp only [C_alt]; ring
  obtain ⟨C, hC, hasymp_k⟩ := ODE.trig_sin_root_inversion_of_alternating
    (Eventually.of_forall (abs_kappaCaseOne_le q h H γ₀ γ₁ ξ₀ ξ₁)) hclose_ev halt
  exact lemma1_conclude hC hk_spec hseq (Nat.le_succ_of_le (le_max_right N₁ N₂)) hasymp_k

/-- **Lemma 1 (Case (ii), `h = ∞`, `H ∈ ℝ`)**: for `q ∈ C¹([0, 1])` and `ξ₁ ∈ [0, 1]`, the
eigenvalues `λ_n = eigenvalSeq q ⊤ H γ₀ γ₁ ξ₀ ξ₁ n` are eventually real, positive, simple, and
satisfy `k_n = √λ_n = (n + 1/2) π + κ₂(n) / ((n + 1/2) π) + O(n⁻²)`. -/
theorem lemma1_caseTwo {q : ℝ → ℝ} (hq : ContDiffOn ℝ 1 q (Icc 0 1))
    (H γ₀ γ₁ ξ₀ : ℝ) {ξ₁ : ℝ} (hξ₁ : ξ₁ ∈ Icc (0 : ℝ) 1) :
    ∃ N₀ : ℕ, ∃ C ≥ 0, ∀ n ≥ N₀,
      0 < eigenFreq q ⊤ (H : WithTop ℝ) γ₀ γ₁ ξ₀ ξ₁ n ∧
      eigenvalSeq q ⊤ (H : WithTop ℝ) γ₀ γ₁ ξ₀ ξ₁ n =
        ((eigenFreq q ⊤ (H : WithTop ℝ) γ₀ γ₁ ξ₀ ξ₁ n : ℝ) : ℂ) ^ 2 ∧
      (eigenvalSeq q ⊤ (H : WithTop ℝ) γ₀ γ₁ ξ₀ ξ₁ n).im = 0 ∧
      analyticOrderNatAt (charFun q ⊤ (H : WithTop ℝ) γ₀ γ₁ ξ₀ ξ₁)
        (eigenvalSeq q ⊤ (H : WithTop ℝ) γ₀ γ₁ ξ₀ ξ₁ n) = 1 ∧
      |eigenFreq q ⊤ (H : WithTop ℝ) γ₀ γ₁ ξ₀ ξ₁ n -
          (((n : ℝ) + 1 / 2) * π + kappaCaseTwo q H γ₁ ξ₁ n / (((n : ℝ) + 1 / 2) * π))| ≤
        C / (n : ℝ) ^ 2 := by
  have hqc := hq.continuousOn
  let Δ := charFun q ⊤ (H : WithTop ℝ) γ₀ γ₁ ξ₀ ξ₁
  have hΔ : AnalyticOnNhd ℂ Δ univ := analyticOnNhd_charFun hqc _ _ _ _ _ _
  have hconj : ∀ z : ℂ, Δ (star z) = star (Δ z) := charFun_conj hqc _ _ _ _ _ _
  obtain ⟨K₀, hK₀, hcoarse⟩ := charFun_top_coe_sub_cos_le hq H γ₀ γ₁ ξ₀ hξ₁
  obtain ⟨N₁, hN₁1, hcnt⟩ := rouche_charFun_ball_count_cos hΔ hK₀ hcoarse
  obtain ⟨N₂, hN₂, hloc⟩ :=
    exists_unique_real_root_sq_near_cos hΔ hconj hK₀ hcoarse (ε := 1 / 4) (by norm_num) le_rfl
  let N_loc : ℕ := max N₁ N₂
  let r : ℕ → ℝ := fun m ↦ (m : ℝ) * π
  obtain ⟨k_raw, hk_spec, hseq, hclose_ev⟩ := lemma1_roots (c₀ := 0)
    (center := fun n ↦ ((n : ℝ) + 1 / 2) * π) (r := r) (Nat.zero_le 1) hN₂ hΔ hcnt hloc
    (fun m ↦ by dsimp only [r]; positivity)
    (fun n _ ↦ by
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg _
      nlinarith [Real.two_le_pi])
    (fun m hm ↦ by
      have hm1 : 1 ≤ m := by omega
      dsimp only [r]
      rw [add_zero, Nat.cast_sub hm1, Nat.cast_one]
      nlinarith [Real.two_le_pi])
    (fun m hm ↦ by
      have hm1 : 1 ≤ m := by omega
      dsimp only [r]
      rw [add_zero, Nat.cast_sub hm1, Nat.cast_one]
      nlinarith [Real.two_le_pi])
  obtain ⟨K₁, hK₁, hasymp⟩ := charFun_top_coe_asymp hq H γ₀ γ₁ ξ₀ hξ₁
  let Cb : ℝ := 2 * K₁ / π + |H + ODE.sturmHalfInt q 1| + |γ₁|
  have hK₁_eq : ∀ n ≥ N_loc,
      |k_raw n * Real.cos (k_raw n) + (H + ODE.sturmHalfInt q 1) * Real.sin (k_raw n) -
        γ₁ * Real.sin (k_raw n * ξ₁)| ≤ (2 * K₁ / π) / (n : ℝ) := fun n hn ↦ by
    have hn2 : n ≥ N₂ := (le_max_right _ _).trans hn
    have hn1 : 1 ≤ n := hN₂.trans hn2
    obtain ⟨hk_ioo, hk0, _⟩ := hk_spec n hn2
    have hk_ge : (π / 2) * (n : ℝ) ≤ k_raw n := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
      nlinarith [hk_ioo.1, Real.two_le_pi]
    have hk_pos : 0 < k_raw n := lt_of_lt_of_le (by positivity) hk_ge
    have hk_ge1 : 1 ≤ ‖(k_raw n : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hk_pos]
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
      nlinarith [Real.two_le_pi]
    have hbd := hasymp (k_raw n : ℂ) hk_ge1
    change ‖Δ ((k_raw n : ℂ) ^ 2) - _‖ ≤ _ at hbd
    dsimp only [Δ] at hbd
    rw [hk0, zero_sub, norm_neg] at hbd
    have hnorm_k : ‖(k_raw n : ℂ)‖ = k_raw n := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hk_pos]
    have him : |(k_raw n : ℂ).im| = 0 := by simp
    rw [hnorm_k, him, Real.exp_zero, mul_one] at hbd
    have hcast : Complex.cos (k_raw n : ℂ) +
        (((H + ODE.sturmHalfInt q 1 : ℝ) : ℂ) * Complex.sin (k_raw n : ℂ) -
          (γ₁ : ℂ) * Complex.sin ((k_raw n : ℂ) * ξ₁)) / (k_raw n : ℂ) =
        ((Real.cos (k_raw n) + ((H + ODE.sturmHalfInt q 1) * Real.sin (k_raw n) -
          γ₁ * Real.sin (k_raw n * ξ₁)) / k_raw n : ℝ) : ℂ) := by
      push_cast; simp
    rw [hcast, Complex.norm_real, Real.norm_eq_abs] at hbd
    have hmul : |k_raw n * Real.cos (k_raw n) + (H + ODE.sturmHalfInt q 1) * Real.sin (k_raw n) -
        γ₁ * Real.sin (k_raw n * ξ₁)| ≤ K₁ / k_raw n := by
      have hid : k_raw n * Real.cos (k_raw n) + (H + ODE.sturmHalfInt q 1) * Real.sin (k_raw n) -
          γ₁ * Real.sin (k_raw n * ξ₁) =
          k_raw n * (Real.cos (k_raw n) + ((H + ODE.sturmHalfInt q 1) * Real.sin (k_raw n) -
            γ₁ * Real.sin (k_raw n * ξ₁)) / k_raw n) := by
        rw [mul_add, mul_div_cancel₀ _ hk_pos.ne']; ring
      rw [hid, abs_mul, abs_of_pos hk_pos]
      calc k_raw n * |Real.cos (k_raw n) + ((H + ODE.sturmHalfInt q 1) * Real.sin (k_raw n) -
            γ₁ * Real.sin (k_raw n * ξ₁)) / k_raw n|
          ≤ k_raw n * (K₁ / (k_raw n) ^ 2) := mul_le_mul_of_nonneg_left hbd hk_pos.le
        _ = K₁ / k_raw n := by field_simp [hk_pos.ne']
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn1
    exact hmul.trans ((div_le_div_of_nonneg_left hK₁ (by positivity) hk_ge).trans_eq (by ring))
  have hboot : ∀ n ≥ N_loc, |k_raw n - ((n : ℝ) + 1 / 2) * π| ≤ Cb / (n : ℝ) := fun n hn ↦ by
    have hn2 : n ≥ N₂ := (le_max_right _ _).trans hn
    have hn1 : 1 ≤ n := hN₂.trans hn2
    obtain ⟨hk_ioo, _, _⟩ := hk_spec n hn2
    have hclose : |k_raw n - ((n : ℝ) + 1 / 2) * π| ≤ 1 / 4 :=
      abs_le.2 ⟨by linarith [hk_ioo.1], by linarith [hk_ioo.2]⟩
    have heq := hK₁_eq n hn
    have hsin_cb : |k_raw n * Real.sin (k_raw n - ((n : ℝ) + 1 / 2) * π)| ≤ Cb := by
      have hcos_n : Real.cos (k_raw n) =
          (-1 : ℝ) ^ n * (-Real.sin (k_raw n - ((n : ℝ) + 1 / 2) * π)) := by
        conv_lhs =>
          rw [show k_raw n = ((k_raw n - ((n : ℝ) + 1 / 2) * π) + π / 2) + (n : ℝ) * π by ring,
            Real.cos_add_nat_mul_pi, Real.cos_add_pi_div_two]
      have hsq_pow : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
        rw [← pow_two, ← pow_mul, mul_comm, pow_mul]; norm_num
      have hid_cos : k_raw n * Real.sin (k_raw n - ((n : ℝ) + 1 / 2) * π) =
          -((-1 : ℝ) ^ n * (k_raw n * Real.cos (k_raw n))) := by
        rw [hcos_n]
        calc k_raw n * Real.sin (k_raw n - ((n : ℝ) + 1 / 2) * π)
            = 1 * (k_raw n * Real.sin (k_raw n - ((n : ℝ) + 1 / 2) * π)) := by ring
          _ = ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) *
                (k_raw n * Real.sin (k_raw n - ((n : ℝ) + 1 / 2) * π)) := by rw [hsq_pow]
          _ = _ := by ring
      rw [hid_cos, abs_neg, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      have h2K : (2 * K₁ / π) / (n : ℝ) ≤ 2 * K₁ / π :=
        div_le_self (by positivity) (Nat.one_le_cast.2 hn1)
      have hc1 : |(H + ODE.sturmHalfInt q 1) * Real.sin (k_raw n)| ≤
          |H + ODE.sturmHalfInt q 1| := by
        rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
      have hc2 : |γ₁ * Real.sin (k_raw n * ξ₁)| ≤ |γ₁| := by
        rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
      have htri : |k_raw n * Real.cos (k_raw n)| ≤
          |k_raw n * Real.cos (k_raw n) + (H + ODE.sturmHalfInt q 1) * Real.sin (k_raw n) -
            γ₁ * Real.sin (k_raw n * ξ₁)| +
          |(H + ODE.sturmHalfInt q 1) * Real.sin (k_raw n)| + |γ₁ * Real.sin (k_raw n * ξ₁)| := by
        have hid : k_raw n * Real.cos (k_raw n) =
            ((k_raw n * Real.cos (k_raw n) + (H + ODE.sturmHalfInt q 1) * Real.sin (k_raw n) -
              γ₁ * Real.sin (k_raw n * ξ₁)) -
            (H + ODE.sturmHalfInt q 1) * Real.sin (k_raw n)) + γ₁ * Real.sin (k_raw n * ξ₁) := by
          ring
        conv_lhs => rw [hid]
        calc |((_ - _) + _)| ≤ |_ - _| + |γ₁ * Real.sin (k_raw n * ξ₁)| := abs_add_le _ _
          _ ≤ |_| + |(H + ODE.sturmHalfInt q 1) * Real.sin (k_raw n)| +
                |γ₁ * Real.sin (k_raw n * ξ₁)| := add_le_add (abs_sub _ _) le_rfl
      dsimp only [Cb]
      linarith
    exact trig_bootstrap_bound hn1 (by nlinarith [Real.pi_pos]) hclose hsin_cb
  let C_alt : ℝ := 2 * K₁ / π + (|H + ODE.sturmHalfInt q 1| + |γ₁|) * Cb
  have halt : ∀ᶠ n in atTop,
      |k_raw n * Real.cos (k_raw n) + (-1 : ℝ) ^ n * kappaCaseTwo q H γ₁ ξ₁ n| ≤
        C_alt / (n : ℝ) := by
    refine (eventually_ge_atTop N_loc).mono fun n hn ↦ ?_
    have h1 := hK₁_eq n hn
    have hb := hboot n hn
    have hsq_pow : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
      rw [← pow_two, ← pow_mul, mul_comm, pow_mul]; norm_num
    have hid : k_raw n * Real.cos (k_raw n) + (-1 : ℝ) ^ n * kappaCaseTwo q H γ₁ ξ₁ n =
        (k_raw n * Real.cos (k_raw n) + (H + ODE.sturmHalfInt q 1) * Real.sin (k_raw n) -
          γ₁ * Real.sin (k_raw n * ξ₁)) -
        (H + ODE.sturmHalfInt q 1) * (Real.sin (k_raw n) - (-1 : ℝ) ^ n) +
        γ₁ * (Real.sin (k_raw n * ξ₁) - Real.sin (((n : ℝ) + 1 / 2) * π * ξ₁)) := by
      rw [kappaCaseTwo_def]
      calc k_raw n * Real.cos (k_raw n) + (-1 : ℝ) ^ n * (H + ODE.sturmHalfInt q 1 -
            (-1 : ℝ) ^ n * γ₁ * Real.sin (((n : ℝ) + 1 / 2) * π * ξ₁))
          = k_raw n * Real.cos (k_raw n) + (-1 : ℝ) ^ n * (H + ODE.sturmHalfInt q 1) -
              ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) * (γ₁ * Real.sin (((n : ℝ) + 1 / 2) * π * ξ₁)) := by
            ring
        _ = _ := by rw [hsq_pow]; ring
    have he1 : |(H + ODE.sturmHalfInt q 1) * (Real.sin (k_raw n) - (-1 : ℝ) ^ n)| ≤
        |H + ODE.sturmHalfInt q 1| * (Cb / (n : ℝ)) := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_sin_sub_neg_one_pow_le.trans hb) (abs_nonneg _)
    have he2 : |γ₁ * (Real.sin (k_raw n * ξ₁) - Real.sin (((n : ℝ) + 1 / 2) * π * ξ₁))| ≤
        |γ₁| * (Cb / (n : ℝ)) := by
      rw [abs_mul]
      have hdiff : |Real.sin (k_raw n * ξ₁) - Real.sin (((n : ℝ) + 1 / 2) * π * ξ₁)| ≤
          Cb / (n : ℝ) := by
        calc |Real.sin (k_raw n * ξ₁) - Real.sin (((n : ℝ) + 1 / 2) * π * ξ₁)|
            ≤ |k_raw n * ξ₁ - ((n : ℝ) + 1 / 2) * π * ξ₁| := abs_sin_sub_sin_le _ _
          _ = |k_raw n - ((n : ℝ) + 1 / 2) * π| * |ξ₁| := by rw [← sub_mul, abs_mul]
          _ ≤ (Cb / (n : ℝ)) * 1 := by
              gcongr
              exact abs_le.2 ⟨by linarith [hξ₁.1], hξ₁.2⟩
          _ = Cb / (n : ℝ) := mul_one _
      exact mul_le_mul_of_nonneg_left hdiff (abs_nonneg _)
    rw [hid]
    calc |(_ - _) + _| ≤ |_ - _| + |γ₁ * _| := abs_add_le _ _
      _ ≤ |_| + |(H + ODE.sturmHalfInt q 1) * _| + |γ₁ * _| :=
          add_le_add (abs_sub _ _) le_rfl
      _ ≤ (2 * K₁ / π) / (n : ℝ) + |H + ODE.sturmHalfInt q 1| * (Cb / (n : ℝ)) +
            |γ₁| * (Cb / (n : ℝ)) := by gcongr
      _ = C_alt / (n : ℝ) := by dsimp only [C_alt]; ring
  obtain ⟨C, hC, hasymp_k⟩ := ODE.trig_cos_root_inversion_of_alternating
    (Eventually.of_forall (abs_kappaCaseTwo_le q H γ₁ ξ₁)) hclose_ev halt
  exact lemma1_conclude hC hk_spec hseq (le_max_right N₁ N₂) hasymp_k

/-- **Lemma 1 (Case (iii), `h ∈ ℝ`, `H = ∞`)**: for `q ∈ C¹([0, 1])` and `ξ₀ ∈ [0, 1]`, the
eigenvalues `λ_n = eigenvalSeq q h ⊤ γ₀ γ₁ ξ₀ ξ₁ n` are eventually real, positive, simple, and
satisfy `k_n = √λ_n = (n + 1/2) π + κ₃(n) / ((n + 1/2) π) + O(n⁻²)`. -/
theorem lemma1_caseThree {q : ℝ → ℝ} (hq : ContDiffOn ℝ 1 q (Icc 0 1))
    (h γ₀ γ₁ : ℝ) {ξ₀ : ℝ} (hξ₀ : ξ₀ ∈ Icc (0 : ℝ) 1) (ξ₁ : ℝ) :
    ∃ N₀ : ℕ, ∃ C ≥ 0, ∀ n ≥ N₀,
      0 < eigenFreq q (h : WithTop ℝ) ⊤ γ₀ γ₁ ξ₀ ξ₁ n ∧
      eigenvalSeq q (h : WithTop ℝ) ⊤ γ₀ γ₁ ξ₀ ξ₁ n =
        ((eigenFreq q (h : WithTop ℝ) ⊤ γ₀ γ₁ ξ₀ ξ₁ n : ℝ) : ℂ) ^ 2 ∧
      (eigenvalSeq q (h : WithTop ℝ) ⊤ γ₀ γ₁ ξ₀ ξ₁ n).im = 0 ∧
      analyticOrderNatAt (charFun q (h : WithTop ℝ) ⊤ γ₀ γ₁ ξ₀ ξ₁)
        (eigenvalSeq q (h : WithTop ℝ) ⊤ γ₀ γ₁ ξ₀ ξ₁ n) = 1 ∧
      |eigenFreq q (h : WithTop ℝ) ⊤ γ₀ γ₁ ξ₀ ξ₁ n -
          (((n : ℝ) + 1 / 2) * π + kappaCaseThree q h γ₀ ξ₀ n / (((n : ℝ) + 1 / 2) * π))| ≤
        C / (n : ℝ) ^ 2 := by
  have hqc := hq.continuousOn
  let Δ := charFun q (h : WithTop ℝ) ⊤ γ₀ γ₁ ξ₀ ξ₁
  have hΔ : AnalyticOnNhd ℂ Δ univ := analyticOnNhd_charFun hqc _ _ _ _ _ _
  have hconj : ∀ z : ℂ, Δ (star z) = star (Δ z) := charFun_conj hqc _ _ _ _ _ _
  obtain ⟨K₀, hK₀, hcoarse⟩ := charFun_coe_top_add_cos_le hq h γ₀ γ₁ hξ₀ ξ₁
  obtain ⟨N₁, hN₁1, hcnt⟩ := rouche_charFun_ball_count_neg_cos hΔ hK₀ hcoarse
  obtain ⟨N₂, hN₂, hloc⟩ :=
    exists_unique_real_root_sq_near_neg_cos hΔ hconj hK₀ hcoarse (ε := 1 / 4) (by norm_num) le_rfl
  let N_loc : ℕ := max N₁ N₂
  let r : ℕ → ℝ := fun m ↦ (m : ℝ) * π
  obtain ⟨k_raw, hk_spec, hseq, hclose_ev⟩ := lemma1_roots (c₀ := 0)
    (center := fun n ↦ ((n : ℝ) + 1 / 2) * π) (r := r) (Nat.zero_le 1) hN₂ hΔ hcnt hloc
    (fun m ↦ by dsimp only [r]; positivity)
    (fun n _ ↦ by
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg _
      nlinarith [Real.two_le_pi])
    (fun m hm ↦ by
      have hm1 : 1 ≤ m := by omega
      dsimp only [r]
      rw [add_zero, Nat.cast_sub hm1, Nat.cast_one]
      nlinarith [Real.two_le_pi])
    (fun m hm ↦ by
      have hm1 : 1 ≤ m := by omega
      dsimp only [r]
      rw [add_zero, Nat.cast_sub hm1, Nat.cast_one]
      nlinarith [Real.two_le_pi])
  obtain ⟨K₁, hK₁, hasymp⟩ := charFun_coe_top_asymp hq h γ₀ γ₁ hξ₀ ξ₁
  let Cb : ℝ := 2 * K₁ / π + |ODE.sturmHalfInt q 1 - h| + |γ₀|
  have hK₁_eq : ∀ n ≥ N_loc,
      |k_raw n * Real.cos (k_raw n) + (ODE.sturmHalfInt q 1 - h) * Real.sin (k_raw n) +
        γ₀ * Real.sin (k_raw n * (1 - ξ₀))| ≤ (2 * K₁ / π) / (n : ℝ) := fun n hn ↦ by
    have hn2 : n ≥ N₂ := (le_max_right _ _).trans hn
    have hn1 : 1 ≤ n := hN₂.trans hn2
    obtain ⟨hk_ioo, hk0, _⟩ := hk_spec n hn2
    have hk_ge : (π / 2) * (n : ℝ) ≤ k_raw n := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
      nlinarith [hk_ioo.1, Real.two_le_pi]
    have hk_pos : 0 < k_raw n := lt_of_lt_of_le (by positivity) hk_ge
    have hk_ge1 : 1 ≤ ‖(k_raw n : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hk_pos]
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
      nlinarith [Real.two_le_pi]
    have hbd := hasymp (k_raw n : ℂ) hk_ge1
    change ‖-Δ ((k_raw n : ℂ) ^ 2) - _‖ ≤ _ at hbd
    dsimp only [Δ] at hbd
    rw [hk0, neg_zero, zero_sub, norm_neg] at hbd
    have hnorm_k : ‖(k_raw n : ℂ)‖ = k_raw n := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hk_pos]
    have him : |(k_raw n : ℂ).im| = 0 := by simp
    rw [hnorm_k, him, Real.exp_zero, mul_one] at hbd
    have hcast : Complex.cos (k_raw n : ℂ) +
        (((ODE.sturmHalfInt q 1 - h : ℝ) : ℂ) * Complex.sin (k_raw n : ℂ) +
          (γ₀ : ℂ) * Complex.sin ((k_raw n : ℂ) * (1 - ξ₀))) / (k_raw n : ℂ) =
        ((Real.cos (k_raw n) + ((ODE.sturmHalfInt q 1 - h) * Real.sin (k_raw n) +
          γ₀ * Real.sin (k_raw n * (1 - ξ₀))) / k_raw n : ℝ) : ℂ) := by
      push_cast; simp
    rw [hcast, Complex.norm_real, Real.norm_eq_abs] at hbd
    have hmul : |k_raw n * Real.cos (k_raw n) + (ODE.sturmHalfInt q 1 - h) * Real.sin (k_raw n) +
        γ₀ * Real.sin (k_raw n * (1 - ξ₀))| ≤ K₁ / k_raw n := by
      have hid : k_raw n * Real.cos (k_raw n) + (ODE.sturmHalfInt q 1 - h) * Real.sin (k_raw n) +
          γ₀ * Real.sin (k_raw n * (1 - ξ₀)) =
          k_raw n * (Real.cos (k_raw n) + ((ODE.sturmHalfInt q 1 - h) * Real.sin (k_raw n) +
            γ₀ * Real.sin (k_raw n * (1 - ξ₀))) / k_raw n) := by
        rw [mul_add, mul_div_cancel₀ _ hk_pos.ne']; ring
      rw [hid, abs_mul, abs_of_pos hk_pos]
      calc k_raw n * |Real.cos (k_raw n) + ((ODE.sturmHalfInt q 1 - h) * Real.sin (k_raw n) +
            γ₀ * Real.sin (k_raw n * (1 - ξ₀))) / k_raw n|
          ≤ k_raw n * (K₁ / (k_raw n) ^ 2) := mul_le_mul_of_nonneg_left hbd hk_pos.le
        _ = K₁ / k_raw n := by field_simp [hk_pos.ne']
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn1
    exact hmul.trans ((div_le_div_of_nonneg_left hK₁ (by positivity) hk_ge).trans_eq (by ring))
  have hboot : ∀ n ≥ N_loc, |k_raw n - ((n : ℝ) + 1 / 2) * π| ≤ Cb / (n : ℝ) := fun n hn ↦ by
    have hn2 : n ≥ N₂ := (le_max_right _ _).trans hn
    have hn1 : 1 ≤ n := hN₂.trans hn2
    obtain ⟨hk_ioo, _, _⟩ := hk_spec n hn2
    have hclose : |k_raw n - ((n : ℝ) + 1 / 2) * π| ≤ 1 / 4 :=
      abs_le.2 ⟨by linarith [hk_ioo.1], by linarith [hk_ioo.2]⟩
    have heq := hK₁_eq n hn
    have hsin_cb : |k_raw n * Real.sin (k_raw n - ((n : ℝ) + 1 / 2) * π)| ≤ Cb := by
      have hcos_n : Real.cos (k_raw n) =
          (-1 : ℝ) ^ n * (-Real.sin (k_raw n - ((n : ℝ) + 1 / 2) * π)) := by
        conv_lhs =>
          rw [show k_raw n = ((k_raw n - ((n : ℝ) + 1 / 2) * π) + π / 2) + (n : ℝ) * π by ring,
            Real.cos_add_nat_mul_pi, Real.cos_add_pi_div_two]
      have hsq_pow : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
        rw [← pow_two, ← pow_mul, mul_comm, pow_mul]; norm_num
      have hid_cos : k_raw n * Real.sin (k_raw n - ((n : ℝ) + 1 / 2) * π) =
          -((-1 : ℝ) ^ n * (k_raw n * Real.cos (k_raw n))) := by
        rw [hcos_n]
        calc k_raw n * Real.sin (k_raw n - ((n : ℝ) + 1 / 2) * π)
            = 1 * (k_raw n * Real.sin (k_raw n - ((n : ℝ) + 1 / 2) * π)) := by ring
          _ = ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) *
                (k_raw n * Real.sin (k_raw n - ((n : ℝ) + 1 / 2) * π)) := by rw [hsq_pow]
          _ = _ := by ring
      rw [hid_cos, abs_neg, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      have h2K : (2 * K₁ / π) / (n : ℝ) ≤ 2 * K₁ / π :=
        div_le_self (by positivity) (Nat.one_le_cast.2 hn1)
      have hc1 : |(ODE.sturmHalfInt q 1 - h) * Real.sin (k_raw n)| ≤
          |ODE.sturmHalfInt q 1 - h| := by
        rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
      have hc2 : |γ₀ * Real.sin (k_raw n * (1 - ξ₀))| ≤ |γ₀| := by
        rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
      have htri : |k_raw n * Real.cos (k_raw n)| ≤
          |k_raw n * Real.cos (k_raw n) + (ODE.sturmHalfInt q 1 - h) * Real.sin (k_raw n) +
            γ₀ * Real.sin (k_raw n * (1 - ξ₀))| +
          |(ODE.sturmHalfInt q 1 - h) * Real.sin (k_raw n)| +
          |γ₀ * Real.sin (k_raw n * (1 - ξ₀))| := by
        have hid : k_raw n * Real.cos (k_raw n) =
            ((k_raw n * Real.cos (k_raw n) + (ODE.sturmHalfInt q 1 - h) * Real.sin (k_raw n) +
              γ₀ * Real.sin (k_raw n * (1 - ξ₀))) -
            (ODE.sturmHalfInt q 1 - h) * Real.sin (k_raw n)) -
            γ₀ * Real.sin (k_raw n * (1 - ξ₀)) := by ring
        conv_lhs => rw [hid]
        calc |((_ - _) - _)| ≤ |_ - _| + |γ₀ * Real.sin (k_raw n * (1 - ξ₀))| := abs_sub _ _
          _ ≤ |_| + |(ODE.sturmHalfInt q 1 - h) * Real.sin (k_raw n)| +
                |γ₀ * Real.sin (k_raw n * (1 - ξ₀))| := add_le_add (abs_sub _ _) le_rfl
      dsimp only [Cb]
      linarith
    exact trig_bootstrap_bound hn1 (by nlinarith [Real.pi_pos]) hclose hsin_cb
  let C_alt : ℝ := 2 * K₁ / π + (|ODE.sturmHalfInt q 1 - h| + |γ₀|) * Cb
  have halt : ∀ᶠ n in atTop,
      |k_raw n * Real.cos (k_raw n) + (-1 : ℝ) ^ n * kappaCaseThree q h γ₀ ξ₀ n| ≤
        C_alt / (n : ℝ) := by
    refine (eventually_ge_atTop N_loc).mono fun n hn ↦ ?_
    have h1 := hK₁_eq n hn
    have hb := hboot n hn
    have hid : k_raw n * Real.cos (k_raw n) + (-1 : ℝ) ^ n * kappaCaseThree q h γ₀ ξ₀ n =
        (k_raw n * Real.cos (k_raw n) + (ODE.sturmHalfInt q 1 - h) * Real.sin (k_raw n) +
          γ₀ * Real.sin (k_raw n * (1 - ξ₀))) -
        (ODE.sturmHalfInt q 1 - h) * (Real.sin (k_raw n) - (-1 : ℝ) ^ n) -
        γ₀ * (Real.sin (k_raw n * (1 - ξ₀)) - Real.sin (((n : ℝ) + 1 / 2) * π * (1 - ξ₀))) := by
      rw [kappaCaseThree_def]
      calc k_raw n * Real.cos (k_raw n) + (-1 : ℝ) ^ n * (ODE.sturmHalfInt q 1 - h +
            γ₀ * Real.cos (((n : ℝ) + 1 / 2) * π * ξ₀))
          = k_raw n * Real.cos (k_raw n) + (-1 : ℝ) ^ n * (ODE.sturmHalfInt q 1 - h) +
              γ₀ * ((-1 : ℝ) ^ n * Real.cos (((n : ℝ) + 1 / 2) * π * ξ₀)) := by ring
        _ = k_raw n * Real.cos (k_raw n) + (-1 : ℝ) ^ n * (ODE.sturmHalfInt q 1 - h) +
              γ₀ * Real.sin (((n : ℝ) + 1 / 2) * π * (1 - ξ₀)) := by
            rw [← sin_add_half_mul_pi_one_sub]
        _ = _ := by ring
    have he1 : |(ODE.sturmHalfInt q 1 - h) * (Real.sin (k_raw n) - (-1 : ℝ) ^ n)| ≤
        |ODE.sturmHalfInt q 1 - h| * (Cb / (n : ℝ)) := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_sin_sub_neg_one_pow_le.trans hb) (abs_nonneg _)
    have he2 : |γ₀ * (Real.sin (k_raw n * (1 - ξ₀)) -
        Real.sin (((n : ℝ) + 1 / 2) * π * (1 - ξ₀)))| ≤ |γ₀| * (Cb / (n : ℝ)) := by
      rw [abs_mul]
      have hdiff : |Real.sin (k_raw n * (1 - ξ₀)) -
          Real.sin (((n : ℝ) + 1 / 2) * π * (1 - ξ₀))| ≤ Cb / (n : ℝ) := by
        calc |Real.sin (k_raw n * (1 - ξ₀)) - Real.sin (((n : ℝ) + 1 / 2) * π * (1 - ξ₀))|
            ≤ |k_raw n * (1 - ξ₀) - ((n : ℝ) + 1 / 2) * π * (1 - ξ₀)| := abs_sin_sub_sin_le _ _
          _ = |k_raw n - ((n : ℝ) + 1 / 2) * π| * |1 - ξ₀| := by rw [← sub_mul, abs_mul]
          _ ≤ (Cb / (n : ℝ)) * 1 := by
              gcongr
              exact abs_le.2 ⟨by linarith [hξ₀.2], by linarith [hξ₀.1]⟩
          _ = Cb / (n : ℝ) := mul_one _
      exact mul_le_mul_of_nonneg_left hdiff (abs_nonneg _)
    rw [hid]
    calc |(_ - _) - _| ≤ |_ - _| + |γ₀ * _| := abs_sub _ _
      _ ≤ |_| + |(ODE.sturmHalfInt q 1 - h) * _| + |γ₀ * _| :=
          add_le_add (abs_sub _ _) le_rfl
      _ ≤ (2 * K₁ / π) / (n : ℝ) + |ODE.sturmHalfInt q 1 - h| * (Cb / (n : ℝ)) +
            |γ₀| * (Cb / (n : ℝ)) := by gcongr
      _ = C_alt / (n : ℝ) := by dsimp only [C_alt]; ring
  obtain ⟨C, hC, hasymp_k⟩ := ODE.trig_cos_root_inversion_of_alternating
    (Eventually.of_forall (abs_kappaCaseThree_le q h γ₀ ξ₀)) hclose_ev halt
  exact lemma1_conclude hC hk_spec hseq (le_max_right N₁ N₂) hasymp_k

/-- **Unified Lemma 1 (`main.tex` Section 2)**: combines Cases (i)–(iii) (`h ≠ ⊤ ∨ H ≠ ⊤`) into a
single eigenvalue-realness, simplicity, and asymptotic theorem using `lemma1BaseFreq` and
`lemma1Kappa`. -/
theorem lemma1 {q : ℝ → ℝ} (hq : ContDiffOn ℝ 1 q (Icc 0 1))
    (h H : WithTop ℝ) (hCase : h ≠ ⊤ ∨ H ≠ ⊤) (γ₀ γ₁ : ℝ)
    {ξ₀ ξ₁ : ℝ} (hξ₀ : ξ₀ ∈ Icc (0 : ℝ) 1) (hξ₁ : ξ₁ ∈ Icc (0 : ℝ) 1) :
    ∃ N₀ : ℕ, ∃ C ≥ 0, ∀ n ≥ N₀,
      0 < eigenFreq q h H γ₀ γ₁ ξ₀ ξ₁ n ∧
      eigenvalSeq q h H γ₀ γ₁ ξ₀ ξ₁ n = ((eigenFreq q h H γ₀ γ₁ ξ₀ ξ₁ n : ℝ) : ℂ) ^ 2 ∧
      (eigenvalSeq q h H γ₀ γ₁ ξ₀ ξ₁ n).im = 0 ∧
      analyticOrderNatAt (charFun q h H γ₀ γ₁ ξ₀ ξ₁) (eigenvalSeq q h H γ₀ γ₁ ξ₀ ξ₁ n) = 1 ∧
      |eigenFreq q h H γ₀ γ₁ ξ₀ ξ₁ n -
          (lemma1BaseFreq h H n + lemma1Kappa q h H γ₀ γ₁ ξ₀ ξ₁ n / lemma1BaseFreq h H n)| ≤
        C / (n : ℝ) ^ 2 := by
  induction h using WithTop.recTopCoe with
  | top =>
    induction H using WithTop.recTopCoe with
    | top => exact absurd hCase (by simp)
    | coe H₀ => simpa using lemma1_caseTwo hq H₀ γ₀ γ₁ ξ₀ hξ₁
  | coe h₀ =>
    induction H using WithTop.recTopCoe with
    | top => simpa using lemma1_caseThree hq h₀ γ₀ γ₁ hξ₀ ξ₁
    | coe H₀ => simpa using lemma1_caseOne hq h₀ H₀ γ₀ γ₁ hξ₀ hξ₁

end Lemma1

end Papers.arxiv_2202_03336
