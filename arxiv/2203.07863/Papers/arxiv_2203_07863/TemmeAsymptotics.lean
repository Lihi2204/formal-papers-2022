module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R B Paris, "An asymptotic approximation for
   the Riemann zeta function revisited", arXiv:2203.07863 (v1), https://arxiv.org/abs/2203.07863.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ComplexIncompleteGammaExtra
public import PaperLib.Analysis.SpecialFunctions.CscSeries
public import PaperLib.Analysis.SpecialFunctions.ModifiedErfc
public import Mathlib.Analysis.RCLike.Sqrt

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.Analysis.SpecialFunctions.Pow.Complex

/-!
# Temme Uniform Asymptotic Parameters, Polynomials, and Correction Coefficients

This module formalizes the foundational objects from Sections 1 and 2 of R. B. Paris,
"An asymptotic approximation for the Riemann zeta function revisited" (`arXiv:2203.07863v1`) under
standard Lean axioms, building on `PaperLib.Analysis.SpecialFunctions.ComplexIncompleteGamma`,
`PaperLib.Analysis.SpecialFunctions.CscSeries`, and
`PaperLib.Analysis.SpecialFunctions.ModifiedErfc`.

1. **Riemann--Siegel cutoff and critical-line parameters**: defines `cutOffN` ($N_t$), `critS`
   ($s = 1/2 + it$), `shapeParam` ($a = s/2$), `omega` ($\omega = \sqrt{\pi s / (2i)}$),
   `lambdaParam` ($\lambda_n$), and `muParam` ($\mu_n$), proving positivity/sign bounds,
   pole-free domain membership $\omega / \pi \in \mathbb{C} \setminus \mathbb{Z}$, and the
   large-$t$ factorization of $\omega / \pi$.
2. **Temme branch $\eta(\lambda)$ and the line-134 exponential identity**: defines `temmeEta` via
   the principal complex square root, verifies
   $\frac{1}{2}\eta(\lambda)^2 = \lambda - 1 - \log\lambda$ globally, proves sign and reality
   properties on $(0, \infty)$, establishes $\eta'(\lambda) = 1$ at $\lambda = 1$, proves
   nonvanishing off the real axis ($\mathrm{Im}(\lambda) \neq 0$), and derives the exact
   exponential reduction of $e^{-a \eta_n^2 / 2}$ for $n \ge 1$.
3. **Temme polynomials $W_k$, Stirling specialization, and correction series $A_r$, $B_r$, $T_m$**:
   defines `temmePolyW` and `temmeAlpha` ($\alpha_{r,k}$), proves the degree bound $\le 2k$, the
   boundary identity $W_k(-1) = (-1)^k \gamma_k$, and all 16 explicit coefficients for
   $0 \le k \le 3$; defines `temmeCEtaMu`, `temmeC`, `coeffA`, `coeffB`, and `corrT`, proves
   absolute summability of `coeffA`, equivalence with the unilateral Stirling series and the
   cosecant partial-fraction expansion, and the identity $A_r(s) = 2^{-2r}\omega^{2r+1}B_r(\omega)$.

## Main declarations

* `Papers.arxiv_2203_07863.cutOffN`, `Papers.arxiv_2203_07863.critS`,
  `Papers.arxiv_2203_07863.shapeParam`, `Papers.arxiv_2203_07863.omega`,
  `Papers.arxiv_2203_07863.lambdaParam`, `Papers.arxiv_2203_07863.muParam`:
  Riemann--Siegel cutoff and critical-line parameters with domain, sign, and algebraic lemmas.
* `Papers.arxiv_2203_07863.temmeEta`, `Papers.arxiv_2203_07863.half_sq_temmeEta`,
  `Papers.arxiv_2203_07863.hasDerivAt_temmeEta_one`,
  `Papers.arxiv_2203_07863.temmeEta_ne_zero_of_im_ne_zero`,
  `Papers.arxiv_2203_07863.exp_neg_half_shapeParam_mul_sq_temmeEta`:
  Temme square-root branch, local derivative at `1`, off-real nonvanishing, and exponential
  reduction.
* `Papers.arxiv_2203_07863.temmePolyW`, `Papers.arxiv_2203_07863.temmeAlpha`,
  `Papers.arxiv_2203_07863.temmePolyW_eval_neg_one`, `Papers.arxiv_2203_07863.temmeCEtaMu`,
  `Papers.arxiv_2203_07863.temmeC`: Temme polynomials, explicit table for `0 ≤ k ≤ 3`, and
  asymptotic coefficients `c_k`.
* `Papers.arxiv_2203_07863.coeffA`, `Papers.arxiv_2203_07863.coeffB`,
  `Papers.arxiv_2203_07863.corrT`, `Papers.arxiv_2203_07863.coeffA_eq_coeffB`:
  correction coefficients, absolute summability, cosecant series bridge, and partial sum `T_m`.

## Source correspondence

* `main.tex` (Sections 1 and 2):
  - Eq. `(1.2)`: `cutOffN`, `cutOffN_sq_le`, `lt_cutOffN_add_one_sq`.
  - Eq. `(2.2)`: `temmeEta`, `half_sq_temmeEta`, `temmeEta_ofReal_eq`, `hasDerivAt_temmeEta_one`.
  - Eq. `(2.2a)` and coefficient table: `temmePolyW`, `temmeAlpha`, `temmeCEtaMu`, `temmeC`,
    `temmePolyW_zero`--`temmePolyW_three`, `temmeAlpha_0_0`--`temmeAlpha_6_3`.
  - Eq. `(2.5)` and Section 5 `ω / π` identity: `critS`, `shapeParam`, `omega`, `lambdaParam`,
    `muParam`, `omega_div_pi_eq_of_pos`.
  - Unnumbered exponential identity (Section 2, line 134):
    `exp_neg_half_shapeParam_mul_sq_temmeEta`.
  - Unnumbered `A_r(s)` identities and Eqs. `(2.7)`, `(2.9)`: `coeffA`,
    `coeffA_eq_stirling_sub_two_mul_tsum`, `coeffA_eq_sum_cscSeries_term`, `coeffB`,
    `coeffA_eq_coeffB`, `coeffB_zero`, `corrT`.

## Formalization Notes

* In `main.tex` (Section 2, line 133), the list of reciprocal-Gamma Stirling coefficients prints
  `γ₁ = 1, γ₂ = -1/12, γ₂ = 1/288, γ₃ = 139/51840` (shifted index labels and duplicated `γ₂`),
  whereas the mathematical values are `γ₀ = 1, γ₁ = -1/12, γ₂ = 1/288, γ₃ = 139/51840`
  (`Complex.recipGammaStirlingCoeff 0..3`).
* In `main.tex` (Section 2, line 144 and Eq. `(2.7)` on line 151), `α_{r,k}` appears with swapped
  indices relative to Eq. `(2.2a)` and the coefficient table (`W_r(μ) = ∑_{k=0}^{2r} α_{k,r} μ^k`,
  i.e. `temmeAlpha k r`), as confirmed by the explicit `B_1(ω)` formula in Section 3.
-/

@[expose] public section

noncomputable section

open Complex (I)
open Filter
open scoped Topology

namespace Papers.arxiv_2203_07863

/-! ### 1. Cutoff and critical-line parameters -/

/-- The Riemann--Siegel cutoff integer `N_t = ⌊√(t / (2π))⌋`. -/
def cutOffN (t : ℝ) : ℕ :=
  Nat.floor (Real.sqrt (t / (2 * Real.pi)))

/-- Definitional unfolding lemma for `cutOffN`. -/
theorem cutOffN_def (t : ℝ) :
    cutOffN t = Nat.floor (Real.sqrt (t / (2 * Real.pi))) :=
  rfl

/-- At `t = 0`, the cutoff vanishes: `cutOffN 0 = 0`. -/
@[simp, grind =]
theorem cutOffN_zero : cutOffN 0 = 0 := by
  simp [cutOffN_def]

/-- Lower quadratic bound for the cutoff: `(cutOffN t) ^ 2 ≤ t / (2π)` when `0 ≤ t`. -/
theorem cutOffN_sq_le {t : ℝ} (ht : 0 ≤ t) :
    (cutOffN t : ℝ) ^ 2 ≤ t / (2 * Real.pi) := by
  have hnonneg : 0 ≤ t / (2 * Real.pi) := div_nonneg ht (by positivity)
  have hle : (cutOffN t : ℝ) ≤ Real.sqrt (t / (2 * Real.pi)) :=
    Nat.floor_le (Real.sqrt_nonneg _)
  calc
    (cutOffN t : ℝ) ^ 2 ≤ Real.sqrt (t / (2 * Real.pi)) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hle 2
    _ = t / (2 * Real.pi) := Real.sq_sqrt hnonneg

/-- Strict upper quadratic bound for the cutoff: `t / (2π) < (cutOffN t + 1) ^ 2` when
`0 ≤ t`. -/
theorem lt_cutOffN_add_one_sq {t : ℝ} (ht : 0 ≤ t) :
    t / (2 * Real.pi) < ((cutOffN t : ℝ) + 1) ^ 2 := by
  have hnonneg : 0 ≤ t / (2 * Real.pi) := div_nonneg ht (by positivity)
  have hlt : Real.sqrt (t / (2 * Real.pi)) < (cutOffN t : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  calc
    t / (2 * Real.pi) = Real.sqrt (t / (2 * Real.pi)) ^ 2 := (Real.sq_sqrt hnonneg).symm
    _ < ((cutOffN t : ℝ) + 1) ^ 2 := pow_lt_pow_left₀ hlt (Real.sqrt_nonneg _) (by decide)

/-- The critical-line parameter `s = 1 / 2 + i * t`. -/
def critS (t : ℝ) : ℂ :=
  1 / 2 + (t : ℂ) * I

/-- Definitional unfolding lemma for `critS`. -/
theorem critS_def (t : ℝ) : critS t = 1 / 2 + (t : ℂ) * I :=
  rfl

/-- Real part of `critS t`: `(critS t).re = 1 / 2`. -/
@[simp, grind =]
theorem critS_re (t : ℝ) : (critS t).re = 1 / 2 := by
  simp [critS_def]

/-- Imaginary part of `critS t`: `(critS t).im = t`. -/
@[simp, grind =]
theorem critS_im (t : ℝ) : (critS t).im = t := by
  simp [critS_def]

/-- `critS t` is never zero. -/
theorem critS_ne_zero (t : ℝ) : critS t ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  simp at hre

/-- `critS t` never equals `1`. -/
theorem critS_ne_one (t : ℝ) : critS t ≠ 1 := by
  intro h
  have hre := congrArg Complex.re h
  simp at hre

/-- `critS t` always lies in `Complex.slitPlane`. -/
theorem critS_mem_slitPlane (t : ℝ) : critS t ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff.mpr (Or.inl (by rw [critS_re]; norm_num))

/-- The incomplete-gamma parameter `a = s / 2 = 1 / 4 + i * t / 2`. -/
def shapeParam (t : ℝ) : ℂ :=
  critS t / 2

/-- Definitional unfolding lemma for `shapeParam`. -/
theorem shapeParam_def (t : ℝ) : shapeParam t = critS t / 2 :=
  rfl

/-- Real part of `shapeParam t`: `(shapeParam t).re = 1 / 4`. -/
@[simp, grind =]
theorem shapeParam_re (t : ℝ) : (shapeParam t).re = 1 / 4 := by
  simp [shapeParam_def]
  norm_num

/-- Imaginary part of `shapeParam t`: `(shapeParam t).im = t / 2`. -/
@[simp, grind =]
theorem shapeParam_im (t : ℝ) : (shapeParam t).im = t / 2 := by
  simp [shapeParam_def]

/-- `shapeParam t` is never zero. -/
theorem shapeParam_ne_zero (t : ℝ) : shapeParam t ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  simp at hre

/-- `shapeParam t` always lies in `Complex.slitPlane`. -/
theorem shapeParam_mem_slitPlane (t : ℝ) : shapeParam t ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff.mpr (Or.inl (by rw [shapeParam_re]; norm_num))

/-- The asymptotic frequency parameter `ω = √(π * s / (2 * i))`. -/
def omega (t : ℝ) : ℂ :=
  Complex.sqrt ((Real.pi : ℂ) * critS t / (2 * I))

/-- Definitional unfolding lemma for `omega`. -/
theorem omega_def (t : ℝ) : omega t = Complex.sqrt ((Real.pi : ℂ) * critS t / (2 * I)) :=
  rfl

private lemma pi_mul_critS_div_two_I_eq (t : ℝ) :
    (Real.pi : ℂ) * critS t / (2 * I) =
      ((Real.pi * t / 2 : ℝ) : ℂ) - ((Real.pi / 4 : ℝ) : ℂ) * I := by
  have h2I : (2 * I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  rw [critS_def]
  field_simp [h2I]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

/-- Squaring identity `omega t ^ 2 = π * critS t / (2 * i)`. -/
theorem sq_omega (t : ℝ) : omega t ^ 2 = (Real.pi : ℂ) * critS t / (2 * I) :=
  Complex.sq_sqrt _

/-- Explicit Cartesian form `omega t ^ 2 = π * t / 2 - (π / 4) * i`. -/
theorem sq_omega_eq (t : ℝ) :
    omega t ^ 2 = ((Real.pi * t / 2 : ℝ) : ℂ) - ((Real.pi / 4 : ℝ) : ℂ) * I := by
  rw [sq_omega, pi_mul_critS_div_two_I_eq]

/-- `omega t` lies strictly in the open right half-plane for all `t : ℝ`. -/
theorem re_omega_pos (t : ℝ) : 0 < (omega t).re := by
  have him : ((Real.pi : ℂ) * critS t / (2 * I)).im = -(Real.pi / 4) := by
    rw [pi_mul_critS_div_two_I_eq]
    simp
  have hslit : (Real.pi : ℂ) * critS t / (2 * I) ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inr (by rw [him]; linarith [Real.pi_pos]))
  exact (Complex.sqrt_re_pos_iff _).mpr hslit

/-- `omega t` lies strictly in the open lower half-plane for all `t : ℝ`. -/
theorem im_omega_neg (t : ℝ) : (omega t).im < 0 := by
  let z : ℂ := (Real.pi : ℂ) * critS t / (2 * I)
  have hzim : z.im = -(Real.pi / 4) := by
    dsimp [z]
    rw [pi_mul_critS_div_two_I_eq]
    simp
  have hzim_neg : z.im < 0 := by rw [hzim]; linarith [Real.pi_pos]
  have him_eq : (omega t).im = -Real.sqrt ((‖z‖ - z.re) / 2) := by
    rw [omega_def]
    change (Complex.sqrt z).im = -Real.sqrt ((‖z‖ - z.re) / 2)
    rw [Complex.sqrt_eq_real_add_ite, ite_eq_right_iff.mpr (fun h ↦ absurd h hzim_neg.not_ge)]
    simp
  have hnorm_sq : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, pow_two, pow_two]
  have hrad_pos : 0 < (‖z‖ - z.re) / 2 := by
    have hz_lt : z.re < ‖z‖ := by
      rcases lt_or_ge z.re 0 with hre | hre
      · exact hre.trans_le (norm_nonneg z)
      · have hsq : z.re ^ 2 < ‖z‖ ^ 2 := by
          rw [hnorm_sq]
          linarith [sq_pos_of_ne_zero hzim_neg.ne]
        nlinarith [norm_nonneg z]
    linarith
  rw [him_eq, neg_lt_zero]
  exact Real.sqrt_pos.mpr hrad_pos

/-- `omega t` is never zero. -/
theorem omega_ne_zero (t : ℝ) : omega t ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  rw [Complex.zero_re] at hre
  exact (re_omega_pos t).ne' hre

/-- `omega t / π` never equals an integer, so it belongs to `Complex.integerComplement`. -/
theorem omega_div_pi_mem_integerComplement (t : ℝ) :
    omega t / (Real.pi : ℂ) ∈ Complex.integerComplement := by
  rintro ⟨n, hn⟩
  have him := congrArg Complex.im hn
  have h1 : (omega t / (Real.pi : ℂ)).im = (omega t).im / Real.pi := by
    rw [div_eq_mul_inv, ← Complex.ofReal_inv, mul_comm, Complex.im_ofReal_mul, div_eq_inv_mul]
  rw [Complex.intCast_im, h1] at him
  have hneg : (omega t).im / Real.pi < 0 := div_neg_of_neg_of_pos (im_omega_neg t) Real.pi_pos
  linarith

/-- `Complex.sin (omega t)` is nonzero for every `t : ℝ`. -/
theorem sin_omega_ne_zero (t : ℝ) : Complex.sin (omega t) ≠ 0 :=
  Complex.sin_ne_zero_of_div_pi_mem_integerComplement (omega_div_pi_mem_integerComplement t)

private lemma sqrt_ofReal_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    Complex.sqrt (x : ℂ) = (Real.sqrt x : ℂ) := by
  rw [Complex.sqrt_eq_real_add_ite]
  simp [Real.norm_of_nonneg hx, ← two_mul]

/-- Factorization `ω / π = √(t / (2π)) * √(1 - i / (2t))` for `t > 0`. -/
theorem omega_div_pi_eq_of_pos {t : ℝ} (ht : 0 < t) :
    omega t / (Real.pi : ℂ) =
      (Real.sqrt (t / (2 * Real.pi)) : ℂ) * Complex.sqrt (1 - I / (2 * (t : ℂ))) := by
  let r : ℝ := Real.sqrt (t / (2 * Real.pi))
  let c : ℝ := (Real.pi * r) ^ 2
  let w : ℂ := 1 - I / (2 * (t : ℂ))
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (div_pos ht (by positivity))
  have hc_pos : 0 < c := sq_pos_of_pos (mul_pos Real.pi_pos hr_pos)
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hr_sq : r ^ 2 = t / (2 * Real.pi) := Real.sq_sqrt (div_pos ht (by positivity)).le
  have hc_eq : c = Real.pi * t / 2 := by
    dsimp [c]
    rw [mul_pow, hr_sq]
    field_simp [Real.pi_ne_zero]
  have hprod : (c : ℂ) * w = (Real.pi : ℂ) * critS t / (2 * I) := by
    rw [pi_mul_critS_div_two_I_eq, hc_eq]
    dsimp [w]
    push_cast
    field_simp [ht_ne]
    ring
  have hsqrt_cw : Complex.sqrt ((c : ℂ) * w) =
      Complex.sqrt (c : ℂ) * Complex.sqrt w := by
    change ((c : ℂ) * w) ^ (2⁻¹ : ℂ) = (c : ℂ) ^ (2⁻¹ : ℂ) * w ^ (2⁻¹ : ℂ)
    exact TauCeti.ofReal_mul_cpow hc_pos.le w (2⁻¹ : ℂ)
  have hsqrt_c : Complex.sqrt (c : ℂ) = ((Real.pi * r : ℝ) : ℂ) := by
    rw [sqrt_ofReal_of_nonneg hc_pos.le]
    dsimp [c]
    rw [Real.sqrt_sq (mul_pos Real.pi_pos hr_pos).le]
  rw [omega_def, ← hprod, hsqrt_cw, hsqrt_c]
  push_cast
  rw [mul_assoc, mul_div_cancel_left₀ _ hpi_ne]

/-- The ratio parameter `λ_n = 2π n^2 i / s`. -/
def lambdaParam (t : ℝ) (n : ℕ) : ℂ :=
  2 * (Real.pi : ℂ) * (n : ℂ) ^ 2 * I / critS t

/-- Definitional unfolding lemma for `lambdaParam`. -/
theorem lambdaParam_def (t : ℝ) (n : ℕ) :
    lambdaParam t n = 2 * (Real.pi : ℂ) * (n : ℂ) ^ 2 * I / critS t :=
  rfl

/-- The shifted ratio parameter `μ_n = λ_n - 1`. -/
def muParam (t : ℝ) (n : ℕ) : ℂ :=
  lambdaParam t n - 1

/-- Definitional unfolding lemma for `muParam`. -/
theorem muParam_def (t : ℝ) (n : ℕ) : muParam t n = lambdaParam t n - 1 :=
  rfl

/-- Identification `λ_n = (π * n / ω)^2`. -/
theorem lambdaParam_eq_pi_mul_div_omega_sq (t : ℝ) (n : ℕ) :
    lambdaParam t n = ((Real.pi : ℂ) * (n : ℂ) / omega t) ^ 2 := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hs : critS t ≠ 0 := critS_ne_zero t
  have hω : omega t ≠ 0 := omega_ne_zero t
  have h2I : (2 * I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  rw [lambdaParam_def, div_pow, sq_omega]
  field_simp [hpi, hs, hω, h2I]

/-- Identification `μ_n = (π * n / ω)^2 - 1`. -/
theorem muParam_eq_pi_mul_div_omega_sq_sub_one (t : ℝ) (n : ℕ) :
    muParam t n = ((Real.pi : ℂ) * (n : ℂ) / omega t) ^ 2 - 1 := by
  rw [muParam_def, lambdaParam_eq_pi_mul_div_omega_sq]

private lemma lambdaParam_re_eq (t : ℝ) (n : ℕ) :
    (lambdaParam t n).re = 2 * Real.pi * (n : ℝ) ^ 2 * t / (1 / 4 + t ^ 2) := by
  rw [lambdaParam_def, div_eq_mul_inv, Complex.mul_re, Complex.inv_re, Complex.inv_im]
  have hns : Complex.normSq (critS t) = 1 / 4 + t ^ 2 := by
    rw [Complex.normSq_apply, critS_re, critS_im]
    ring
  have hnum : 2 * (Real.pi : ℂ) * (n : ℂ) ^ 2 * I =
      ((2 * Real.pi * (n : ℝ) ^ 2 : ℝ) : ℂ) * I := by
    push_cast; ring
  have hnum_re : (2 * (Real.pi : ℂ) * (n : ℂ) ^ 2 * I).re = 0 := by
    rw [hnum, Complex.mul_I_re, Complex.ofReal_im, neg_zero]
  have hnum_im : (2 * (Real.pi : ℂ) * (n : ℂ) ^ 2 * I).im = 2 * Real.pi * (n : ℝ) ^ 2 := by
    rw [hnum, Complex.mul_I_im, Complex.ofReal_re]
  rw [hns, hnum_re, hnum_im, critS_im]
  ring

private lemma lambdaParam_im_eq (t : ℝ) (n : ℕ) :
    (lambdaParam t n).im = Real.pi * (n : ℝ) ^ 2 / (1 / 4 + t ^ 2) := by
  rw [lambdaParam_def, div_eq_mul_inv, Complex.mul_im, Complex.inv_re, Complex.inv_im]
  have hns : Complex.normSq (critS t) = 1 / 4 + t ^ 2 := by
    rw [Complex.normSq_apply, critS_re, critS_im]
    ring
  have hnum : 2 * (Real.pi : ℂ) * (n : ℂ) ^ 2 * I =
      ((2 * Real.pi * (n : ℝ) ^ 2 : ℝ) : ℂ) * I := by
    push_cast; ring
  have hnum_re : (2 * (Real.pi : ℂ) * (n : ℂ) ^ 2 * I).re = 0 := by
    rw [hnum, Complex.mul_I_re, Complex.ofReal_im, neg_zero]
  have hnum_im : (2 * (Real.pi : ℂ) * (n : ℂ) ^ 2 * I).im = 2 * Real.pi * (n : ℝ) ^ 2 := by
    rw [hnum, Complex.mul_I_im, Complex.ofReal_re]
  rw [hns, hnum_re, hnum_im, critS_re]
  ring

/-- For `n ≥ 1`, `λ_n` has strictly positive imaginary part. -/
theorem im_lambdaParam_pos (t : ℝ) {n : ℕ} (hn : 1 ≤ n) : 0 < (lambdaParam t n).im := by
  rw [lambdaParam_im_eq]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hden : 0 < 1 / 4 + t ^ 2 := by positivity
  exact div_pos (mul_pos Real.pi_pos (sq_pos_of_pos hn_pos)) hden

/-- For `t ≥ 0`, `λ_n` has nonnegative real part. -/
theorem re_lambdaParam_nonneg {t : ℝ} (ht : 0 ≤ t) (n : ℕ) : 0 ≤ (lambdaParam t n).re := by
  rw [lambdaParam_re_eq]
  have hden : 0 < 1 / 4 + t ^ 2 := by positivity
  exact div_nonneg (by positivity) hden.le

/-- For `n ≥ 1`, `λ_n` lies in `Complex.slitPlane`. -/
theorem lambdaParam_mem_slitPlane (t : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    lambdaParam t n ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff.mpr (Or.inr (im_lambdaParam_pos t hn).ne')

/-- For `n ≥ 1`, `λ_n ≠ 0`. -/
theorem lambdaParam_ne_zero (t : ℝ) {n : ℕ} (hn : 1 ≤ n) : lambdaParam t n ≠ 0 :=
  Complex.slitPlane_ne_zero (lambdaParam_mem_slitPlane t hn)

/-- `λ_n ≠ 1` for every `t : ℝ` and every `n : ℕ`. -/
theorem lambdaParam_ne_one (t : ℝ) (n : ℕ) : lambdaParam t n ≠ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [lambdaParam_def]
  · intro h
    have him := congrArg Complex.im h
    rw [Complex.one_im] at him
    exact (im_lambdaParam_pos t hn).ne' him

/-- `μ_n ≠ 0` for every `t : ℝ` and every `n : ℕ`. -/
theorem muParam_ne_zero (t : ℝ) (n : ℕ) : muParam t n ≠ 0 :=
  sub_ne_zero.mpr (lambdaParam_ne_one t n)

/-- Reciprocal identity `μ_n⁻¹ = -(ω^2 / (ω^2 - (π * n)^2))`. -/
theorem inv_muParam_eq (t : ℝ) (n : ℕ) :
    (muParam t n)⁻¹ = -(omega t ^ 2 / (omega t ^ 2 - ((Real.pi : ℂ) * (n : ℂ)) ^ 2)) := by
  have hden : omega t ^ 2 - ((Real.pi : ℂ) * (n : ℂ)) ^ 2 ≠ 0 :=
    Complex.sq_sub_pi_mul_sq_ne_zero (omega_div_pi_mem_integerComplement t) n
  have hω : omega t ≠ 0 := omega_ne_zero t
  have hω2 : omega t ^ 2 ≠ 0 := pow_ne_zero 2 hω
  rw [muParam_eq_pi_mul_div_omega_sq_sub_one, div_pow, inv_eq_one_div, ← neg_div,
    div_eq_div_iff (sub_ne_zero.mpr (by
      intro h
      apply hden
      have heq := (div_eq_one_iff_eq hω2).mp h
      linear_combination -heq)) hden]
  field_simp [hω2]
  ring

/-! ### 2. Temme branch `temmeEta` and the line-134 exponential identity -/

/-- The Temme square-root branch `η(λ)` equal to `0` at `λ = 1` and
`(λ - 1) * √(2 * (λ - 1 - log λ) / (λ - 1)^2)` for `λ ≠ 1`. -/
def temmeEta (lam : ℂ) : ℂ :=
  if lam = 1 then 0
  else (lam - 1) * Complex.sqrt (2 * (lam - 1 - Complex.log lam) / (lam - 1) ^ 2)

/-- Definitional unfolding lemma for `temmeEta`. -/
theorem temmeEta_def (lam : ℂ) :
    temmeEta lam =
      if lam = 1 then 0
      else (lam - 1) * Complex.sqrt (2 * (lam - 1 - Complex.log lam) / (lam - 1) ^ 2) :=
  rfl

/-- Value at `1`: `temmeEta 1 = 0`. -/
@[simp, grind =]
theorem temmeEta_one : temmeEta 1 = 0 := by
  rw [temmeEta_def, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]

/-- Global quadratic identity `1 / 2 * temmeEta lam ^ 2 = lam - 1 - Complex.log lam`. -/
theorem half_sq_temmeEta (lam : ℂ) :
    1 / 2 * temmeEta lam ^ 2 = lam - 1 - Complex.log lam := by
  by_cases h1 : lam = 1
  · subst h1
    simp
  · rw [temmeEta_def, ite_eq_right_iff.mpr (fun h ↦ absurd h h1), mul_pow, Complex.sq_sqrt]
    have hsub : lam - 1 ≠ 0 := sub_ne_zero.mpr h1
    field_simp [hsub]

/-- Explicit real formula for `temmeEta` on `(0, ∞)` preserving the sign of `x - 1`. -/
theorem temmeEta_ofReal_eq {x : ℝ} (hx : 0 < x) :
    temmeEta (x : ℂ) =
      ((if 1 ≤ x then Real.sqrt (2 * (x - 1 - Real.log x))
        else -Real.sqrt (2 * (x - 1 - Real.log x)) : ℝ) : ℂ) := by
  rcases eq_or_ne x 1 with rfl | hx1
  · simp
  · have hxc : (x : ℂ) ≠ 1 := fun h ↦ hx1 (Complex.ofReal_injective h)
    have hnonneg : 0 ≤ x - 1 - Real.log x := sub_nonneg.mpr (Real.log_le_sub_one_of_pos hx)
    have hq_nn : 0 ≤ 2 * (x - 1 - Real.log x) / (x - 1) ^ 2 := by positivity
    have hlog : Complex.log (x : ℂ) = (Real.log x : ℂ) := (Complex.ofReal_log hx.le).symm
    have hsqrt_c :
        Complex.sqrt (2 * ((x : ℂ) - 1 - Complex.log (x : ℂ)) / ((x : ℂ) - 1) ^ 2) =
          (Real.sqrt (2 * (x - 1 - Real.log x) / (x - 1) ^ 2) : ℂ) := by
      rw [hlog]
      have hcast :
          2 * ((x : ℂ) - 1 - (Real.log x : ℂ)) / ((x : ℂ) - 1) ^ 2 =
            ((2 * (x - 1 - Real.log x) / (x - 1) ^ 2 : ℝ) : ℂ) := by
        push_cast; rfl
      rw [hcast, sqrt_ofReal_of_nonneg hq_nn]
    have hrad : Real.sqrt (2 * (x - 1 - Real.log x) / (x - 1) ^ 2) =
        Real.sqrt (2 * (x - 1 - Real.log x)) / |x - 1| := by
      rw [Real.sqrt_div (by positivity), Real.sqrt_sq_eq_abs]
    rw [temmeEta_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hxc), hsqrt_c, hrad]
    push_cast
    rcases lt_or_gt_of_ne hx1 with hlt | hgt
    · have hnot : ¬ (1 ≤ x) := not_le.mpr hlt
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot), abs_of_neg (sub_neg.mpr hlt)]
      push_cast
      have hne : x - 1 ≠ 0 := sub_ne_zero.mpr hlt.ne
      field_simp [Complex.ofReal_ne_zero.mpr hne]
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hgt.le h), abs_of_pos (sub_pos.mpr hgt)]
      push_cast
      have hne : x - 1 ≠ 0 := sub_ne_zero.mpr hgt.ne'
      field_simp [Complex.ofReal_ne_zero.mpr hne]

/-- For `1 < x`, `(temmeEta x).re > 0`. -/
theorem temmeEta_ofReal_re_pos_of_one_lt {x : ℝ} (hx : 1 < x) :
    0 < (temmeEta (x : ℂ)).re := by
  have hx0 : 0 < x := zero_lt_one.trans hx
  rw [temmeEta_ofReal_eq hx0, Complex.ofReal_re, ite_eq_left_iff.mpr (fun h ↦ absurd hx.le h),
    Real.sqrt_pos]
  have hlog : Real.log x < x - 1 := by
    have h := Real.log_lt_sub_one_of_pos hx0 hx.ne'
    exact h
  linarith

/-- For `0 < x < 1`, `(temmeEta x).re < 0`. -/
theorem temmeEta_ofReal_re_neg_of_lt_one {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    (temmeEta (x : ℂ)).re < 0 := by
  rw [temmeEta_ofReal_eq hx0, Complex.ofReal_re,
    ite_eq_right_iff.mpr (fun h ↦ absurd hx1 (not_lt.mpr h)), neg_lt_zero, Real.sqrt_pos]
  have hlog : Real.log x < x - 1 := Real.log_lt_sub_one_of_pos hx0 hx1.ne
  linarith

/-- For `0 < x`, `temmeEta x` is purely real: `(temmeEta x).im = 0`. -/
theorem temmeEta_ofReal_im_eq_zero {x : ℝ} (hx : 0 < x) :
    (temmeEta (x : ℂ)).im = 0 := by
  rw [temmeEta_ofReal_eq hx, Complex.ofReal_im]

/-- Limit ratio `temmeEta λ / (λ - 1) → 1` as `λ → 1` along `𝓝[≠] 1`. -/
theorem tendsto_temmeEta_div_sub_one :
    Tendsto (fun lam ↦ temmeEta lam / (lam - 1)) (𝓝[≠] 1) (𝓝 1) := by
  let g : ℂ → ℂ := fun w ↦ 2 * (w - Complex.log (1 + w)) / w ^ 2
  have hg : Tendsto g (𝓝[≠] 0) (𝓝 1) := by
    have hlog3 : (fun w : ℂ ↦ Complex.log (1 + w) - (w - w ^ 2 / 2)) =O[𝓝 0] fun w ↦ w ^ 3 := by
      have h := Complex.log_sub_logTaylor_isBigO 2
      have htaylor (w : ℂ) : Complex.logTaylor (2 + 1) w = w - w ^ 2 / 2 := by
        simp only [Complex.logTaylor, Finset.sum_range_succ]
        norm_num
        ring
      simpa [htaylor] using h
    obtain ⟨C, hC⟩ := hlog3.bound
    have hC' : ∀ᶠ w in 𝓝[≠] (0 : ℂ), ‖g w - 1‖ ≤ 2 * C * ‖w‖ := by
      filter_upwards [nhdsWithin_le_nhds hC, self_mem_nhdsWithin] with w hw hw0
      have hw0' : w ≠ 0 := hw0
      have hw2_ne : w ^ 2 ≠ 0 := pow_ne_zero 2 hw0'
      have hdiff : g w - 1 = -2 * (Complex.log (1 + w) - (w - w ^ 2 / 2)) / w ^ 2 := by
        dsimp [g]
        field_simp [hw2_ne]
        ring
      rw [hdiff, norm_div, norm_mul, norm_neg, show ‖(2 : ℂ)‖ = 2 by norm_num, norm_pow]
      have hpow : ‖w ^ 3‖ = ‖w‖ ^ 2 * ‖w‖ := by rw [norm_pow, pow_succ]
      rw [hpow] at hw
      have hdiv := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hw zero_le_two)
        (sq_nonneg ‖w‖)
      have hwn : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw0')
      calc
        2 * ‖Complex.log (1 + w) - (w - w ^ 2 / 2)‖ / ‖w‖ ^ 2
            ≤ 2 * (C * (‖w‖ ^ 2 * ‖w‖)) / ‖w‖ ^ 2 := hdiv
        _ = 2 * C * ‖w‖ := by field_simp [hwn]
    have hzero : Tendsto (fun w : ℂ ↦ 2 * C * ‖w‖) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
      have h : Tendsto (fun w : ℂ ↦ 2 * C * ‖w‖) (𝓝 (0 : ℂ)) (𝓝 (2 * C * ‖(0 : ℂ)‖)) :=
        (continuous_const.mul continuous_norm).tendsto 0
      rw [norm_zero, mul_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    exact tendsto_sub_nhds_zero_iff.mp
      (tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall fun _ ↦
        norm_nonneg _) hC' hzero))
  have hshift : Tendsto (fun lam : ℂ ↦ lam - 1) (𝓝[≠] 1) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h : Tendsto (fun lam : ℂ ↦ lam - 1) (𝓝 1) (𝓝 (1 - 1)) :=
        tendsto_id.sub tendsto_const_nhds
      rw [sub_self] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with lam hlam
      exact sub_ne_zero.mpr hlam
  have hg_lam : Tendsto (fun lam : ℂ ↦ 2 * (lam - 1 - Complex.log lam) / (lam - 1) ^ 2)
      (𝓝[≠] 1) (𝓝 1) := by
    exact (hg.comp hshift).congr fun lam ↦ by simp [g]
  have hsqrt_cont : ContinuousAt Complex.sqrt 1 := by
    change ContinuousAt (fun z : ℂ ↦ z ^ (2⁻¹ : ℂ)) 1
    exact continuousAt_id.cpow continuousAt_const (Or.inl (by simp))
  have hsqrt_tend :
      Tendsto (fun lam : ℂ ↦ Complex.sqrt (2 * (lam - 1 - Complex.log lam) / (lam - 1) ^ 2))
        (𝓝[≠] 1) (𝓝 1) := by
    simpa [Function.comp_def] using hsqrt_cont.tendsto.comp hg_lam
  refine hsqrt_tend.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with lam hlam
  have hlam' : lam ≠ 1 := hlam
  have hsub : lam - 1 ≠ 0 := sub_ne_zero.mpr hlam'
  rw [temmeEta_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hlam'), mul_div_cancel_left₀ _ hsub]

/-- Derivative at `1`: `HasDerivAt temmeEta 1 1`. -/
theorem hasDerivAt_temmeEta_one : HasDerivAt temmeEta 1 1 := by
  rw [hasDerivAt_iff_tendsto_slope]
  refine tendsto_temmeEta_div_sub_one.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with lam _
  rw [slope_def_module, temmeEta_one, sub_zero, smul_eq_mul, mul_comm, div_eq_mul_inv]

private lemma mul_cos_lt_sin_of_mem_Ioo {α : ℝ} (h0 : 0 < α) (hπ : α < Real.pi) :
    α * Real.cos α < Real.sin α := by
  let f : ℝ → ℝ := fun x ↦ Real.sin x - x * Real.cos x
  have hderiv : ∀ x ∈ Set.Icc (0 : ℝ) α, HasDerivAt f (x * Real.sin x) x := by
    intro x _
    have h1 := Real.hasDerivAt_sin x
    have h2 := (hasDerivAt_id x).mul (Real.hasDerivAt_cos x)
    refine (h1.sub h2).congr_deriv ?_
    simp only [id_eq, one_mul]
    ring
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f (fun x ↦ x * Real.sin x) h0
    (Continuous.continuousOn (by fun_prop)) (fun x hx ↦ hderiv x ⟨hx.1.le, hx.2.le⟩)
  have hsin_c : 0 < Real.sin c := Real.sin_pos_of_pos_of_lt_pi hc.1 (hc.2.trans hπ)
  have hc_pos : 0 < c * Real.sin c := mul_pos hc.1 hsin_c
  have hf0 : f 0 = 0 := by simp [f]
  rw [hf0, sub_zero] at hslope
  have hfa : 0 < f α := by
    have heq : f α = α * (c * Real.sin c) := by
      field_simp [h0.ne'] at hslope
      linarith
    rw [heq]
    exact mul_pos h0 hc_pos
  dsimp [f] at hfa
  linarith

/-- Nonvanishing away from the real axis: if `lam.im ≠ 0`, then `temmeEta lam ≠ 0`. -/
theorem temmeEta_ne_zero_of_im_ne_zero {lam : ℂ} (hlam : lam.im ≠ 0) :
    temmeEta lam ≠ 0 := by
  intro h0
  have hsq := half_sq_temmeEta lam
  rw [h0] at hsq
  norm_num at hsq
  replace hsq : Complex.log lam = lam - 1 := (sub_eq_zero.mp hsq.symm).symm
  have hlam0 : lam ≠ 0 := fun h ↦ hlam (by rw [h, Complex.zero_im])
  let θ : ℝ := lam.arg
  have him_eq : θ = ‖lam‖ * Real.sin θ := by
    dsimp [θ]
    have h1 := congrArg Complex.im hsq
    rw [Complex.sub_im, Complex.one_im, sub_zero, Complex.log_im] at h1
    rw [← Complex.norm_mul_sin_arg lam] at h1
    exact h1
  have hre_eq : Real.log ‖lam‖ = ‖lam‖ * Real.cos θ - 1 := by
    dsimp [θ]
    have h1 := congrArg Complex.re hsq
    rw [Complex.sub_re, Complex.one_re, Complex.log_re] at h1
    rw [← Complex.norm_mul_cos_arg lam] at h1
    exact h1
  have hθ_ne_zero : θ ≠ 0 := fun h ↦ hlam ((Complex.arg_eq_zero_iff.mp h).2)
  have hθ_ne_pi : θ ≠ Real.pi := fun h ↦ hlam ((Complex.arg_eq_pi_iff.mp h).2)
  have hθ_lt_pi : θ < Real.pi := lt_of_le_of_ne (Complex.arg_le_pi lam) hθ_ne_pi
  have hpi_lt_θ : -Real.pi < θ := Complex.neg_pi_lt_arg lam
  have hcontra : ∀ α : ℝ, 0 < α → α < Real.pi →
      ‖lam‖ * Real.sin α = α → Real.log ‖lam‖ = ‖lam‖ * Real.cos α - 1 → False := by
    intro α hα0 hαπ hsin_eq hcos_eq
    have hsin_pos : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα0 hαπ
    have hnorm_eq : ‖lam‖ = α / Real.sin α := by
      field_simp [hsin_pos.ne']
      linarith
    have h1_lt_norm : 1 < ‖lam‖ := by
      rw [hnorm_eq, one_lt_div hsin_pos]
      exact Real.sin_lt hα0
    have hlog_pos : 0 < Real.log ‖lam‖ := Real.log_pos h1_lt_norm
    have hcos_lt : ‖lam‖ * Real.cos α < 1 := by
      rw [hnorm_eq, div_mul_eq_mul_div, div_lt_one hsin_pos]
      exact mul_cos_lt_sin_of_mem_Ioo hα0 hαπ
    linarith
  rcases lt_or_gt_of_ne hθ_ne_zero with hneg | hpos
  · exact hcontra (-θ) (neg_pos.mpr hneg) (by linarith)
      (by rw [Real.sin_neg]; linarith) (by rw [Real.cos_neg]; exact hre_eq)
  · exact hcontra θ hpos hθ_lt_pi him_eq.symm hre_eq

/-- For `n ≥ 1`, `temmeEta (lambdaParam t n) ≠ 0`. -/
theorem temmeEta_lambdaParam_ne_zero (t : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    temmeEta (lambdaParam t n) ≠ 0 :=
  temmeEta_ne_zero_of_im_ne_zero (im_lambdaParam_pos t hn).ne'

/-- Exponential reduction identity for `n ≥ 1`:
`exp (-1/2 * (s/2) * η_n^2) = (-1)^n * n^s * exp (π i s / 4) * (2π e / s)^(s / 2)`. -/
theorem exp_neg_half_shapeParam_mul_sq_temmeEta (t : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    Complex.exp (-(1 / 2 : ℂ) * shapeParam t * temmeEta (lambdaParam t n) ^ 2) =
      (-1 : ℂ) ^ n * (n : ℂ) ^ critS t * Complex.exp ((Real.pi : ℂ) * I * critS t / 4) *
        (2 * (Real.pi : ℂ) * Real.exp 1 / critS t) ^ (critS t / 2) := by
  let s : ℂ := critS t
  let lam : ℂ := lambdaParam t n
  have hlam0 : lam ≠ 0 := lambdaParam_ne_zero t hn
  have hs0 : s ≠ 0 := critS_ne_zero t
  have hexp_arg :
      -(1 / 2 : ℂ) * shapeParam t * temmeEta lam ^ 2 =
        -((n ^ 2 : ℕ) : ℂ) * ((Real.pi : ℂ) * I) + s / 2 + Complex.log lam * (s / 2) := by
    have hsq : 1 / 2 * temmeEta lam ^ 2 = lam - 1 - Complex.log lam := half_sq_temmeEta lam
    have h1 : -(1 / 2 : ℂ) * shapeParam t * temmeEta lam ^ 2 =
        -shapeParam t * (1 / 2 * temmeEta lam ^ 2) := by ring
    rw [h1, hsq, shapeParam_def]
    change -(s / 2) * (lam - 1 - Complex.log lam) = _
    have hprod : (s / 2) * lam = ((n ^ 2 : ℕ) : ℂ) * ((Real.pi : ℂ) * I) := by
      dsimp [lam]
      rw [lambdaParam_def]
      change (s / 2) * (2 * (Real.pi : ℂ) * (n : ℂ) ^ 2 * I / s) = _
      field_simp [hs0]
      push_cast
      ring
    linear_combination -hprod
  have hsign : Complex.exp (-((n ^ 2 : ℕ) : ℂ) * ((Real.pi : ℂ) * I)) = (-1 : ℂ) ^ n := by
    rw [neg_mul, Complex.exp_neg, Complex.exp_nat_mul, Complex.exp_pi_mul_I]
    have hpar : (-1 : ℂ) ^ (n ^ 2) = (-1 : ℂ) ^ n := by
      rw [sq, pow_mul]
      rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · simp
      · have h1 : (-1 : ℂ) ^ (2 * k + 1) = -1 := by
          rw [pow_succ, pow_mul]
          norm_num
        rw [h1]
        exact h1
    rw [hpar]
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · simp
    · have h1 : (-1 : ℂ) ^ (2 * k + 1) = -1 := by
        rw [pow_succ, pow_mul]
        norm_num
      rw [h1, inv_neg, inv_one]
  have hcpow_lam : Complex.exp (Complex.log lam * (s / 2)) = lam ^ (s / 2) :=
    (Complex.cpow_def_of_ne_zero hlam0 (s / 2)).symm
  have hlam_split :
      lam ^ (s / 2) =
        (2 * (Real.pi : ℂ)) ^ (s / 2) * (n : ℂ) ^ s * Complex.exp ((Real.pi : ℂ) * I * s / 4) *
          (s⁻¹) ^ (s / 2) := by
    have hlam_eq :
        lam = ((2 * Real.pi * (n : ℝ) ^ 2 : ℝ) : ℂ) * (I * s⁻¹) := by
      dsimp [lam]
      rw [lambdaParam_def, div_eq_mul_inv]
      push_cast
      ring
    have hpos_r : 0 ≤ 2 * Real.pi * (n : ℝ) ^ 2 := by positivity
    have hsplit1 :
        lam ^ (s / 2) =
          ((2 * Real.pi * (n : ℝ) ^ 2 : ℝ) : ℂ) ^ (s / 2) * (I * s⁻¹) ^ (s / 2) := by
      rw [hlam_eq]
      exact TauCeti.ofReal_mul_cpow hpos_r (I * s⁻¹) (s / 2)
    have hsplit2 :
        ((2 * Real.pi * (n : ℝ) ^ 2 : ℝ) : ℂ) ^ (s / 2) =
          (2 * (Real.pi : ℂ)) ^ (s / 2) * (n : ℂ) ^ s := by
      have h2pi_nn : 0 ≤ 2 * Real.pi := by positivity
      rw [show ((2 * Real.pi * (n : ℝ) ^ 2 : ℝ) : ℂ) =
          ((2 * Real.pi : ℝ) : ℂ) * (((n : ℝ) ^ 2 : ℝ) : ℂ) by push_cast; rfl]
      rw [TauCeti.ofReal_mul_cpow h2pi_nn _ (s / 2)]
      have hnsq : (((n : ℝ) ^ 2 : ℝ) : ℂ) = ((n : ℝ) : ℂ) ^ (2 : ℕ) := by push_cast; rfl
      rw [hnsq, TauCeti.ofReal_pow_cpow (Nat.cast_nonneg n) 2 (s / 2),
        show ((2 : ℕ) : ℂ) * (s / 2) = s by push_cast; ring]
      push_cast
      rfl
    have hsplit3 : (I * s⁻¹) ^ (s / 2) = I ^ (s / 2) * (s⁻¹) ^ (s / 2) := by
      have hs_inv_re : 0 < (s⁻¹).re := by
        rw [Complex.inv_re]
        exact div_pos (by simp [s]) (Complex.normSq_pos.mpr hs0)
      have harg_inv := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hs_inv_re))
      refine TauCeti.mul_cpow_of_arg_add_mem ?_ (s / 2)
      rw [Complex.arg_I]
      exact ⟨by linarith, by linarith⟩
    have hI_pow : I ^ (s / 2) = Complex.exp ((Real.pi : ℂ) * I * s / 4) := by
      rw [Complex.cpow_def_of_ne_zero Complex.I_ne_zero, Complex.log_I]
      congr 1
      ring
    rw [hsplit1, hsplit2, hsplit3, hI_pow]
    ring
  have hexp_half : Complex.exp (s / 2) = (Real.exp 1 : ℂ) ^ (s / 2) := by
    rw [TauCeti.ofReal_exp_cpow 1 (s / 2), Complex.ofReal_one, one_mul]
  have hrhs_split :
      (2 * (Real.pi : ℂ) * Real.exp 1 / s) ^ (s / 2) =
        (2 * (Real.pi : ℂ)) ^ (s / 2) * (Real.exp 1 : ℂ) ^ (s / 2) * (s⁻¹) ^ (s / 2) := by
    rw [show 2 * (Real.pi : ℂ) * Real.exp 1 / s =
        ((2 * Real.pi * Real.exp 1 : ℝ) : ℂ) * s⁻¹ by push_cast; rw [div_eq_mul_inv]]
    rw [TauCeti.ofReal_mul_cpow (by positivity) s⁻¹ (s / 2),
      show ((2 * Real.pi * Real.exp 1 : ℝ) : ℂ) = ((2 * Real.pi : ℝ) : ℂ) * (Real.exp 1 : ℂ) by
        push_cast; rfl,
      TauCeti.ofReal_mul_cpow (by positivity) (Real.exp 1 : ℂ) (s / 2)]
    push_cast
    rfl
  rw [hexp_arg, Complex.exp_add, Complex.exp_add, hsign, hexp_half, hcpow_lam, hlam_split,
    hrhs_split]
  ring

/-! ### 3. Temme polynomials `W_k`, coefficients `α_{r,k}`, `c_k`, `A_r`, `B_r`, `T_m` -/

/-- The Temme polynomials `W_k(μ)` in `ℚ[X]`, defined recursively from `W_0 = 1` and
`Complex.recipGammaStirlingCoeff`. -/
def temmePolyW : ℕ → Polynomial ℚ
  | 0 => 1
  | k + 1 =>
    (1 + Polynomial.X) *
        (((2 * k + 1 : ℕ) : Polynomial ℚ) * temmePolyW k -
          Polynomial.X * (temmePolyW k).derivative) +
      Polynomial.C ((-1 : ℚ) ^ (k + 1) * Complex.recipGammaStirlingCoeff (k + 1)) *
        Polynomial.X ^ (2 * k + 2)

/-- Base value `temmePolyW 0 = 1`. -/
@[simp, grind =]
theorem temmePolyW_zero : temmePolyW 0 = 1 :=
  rfl

/-- Successor recurrence for `temmePolyW`. -/
theorem temmePolyW_succ (k : ℕ) :
    temmePolyW (k + 1) =
      (1 + Polynomial.X) *
          (((2 * k + 1 : ℕ) : Polynomial ℚ) * temmePolyW k -
            Polynomial.X * (temmePolyW k).derivative) +
        Polynomial.C ((-1 : ℚ) ^ (k + 1) * Complex.recipGammaStirlingCoeff (k + 1)) *
          Polynomial.X ^ (2 * k + 2) :=
  rfl

/-- The coefficient `α_{r,k}` of `μ^r` in `temmePolyW k`. -/
def temmeAlpha (r k : ℕ) : ℚ :=
  (temmePolyW k).coeff r

/-- Definitional unfolding lemma for `temmeAlpha`. -/
theorem temmeAlpha_def (r k : ℕ) : temmeAlpha r k = (temmePolyW k).coeff r :=
  rfl

/-- Degree bound `(temmePolyW k).natDegree ≤ 2 * k`. -/
theorem temmePolyW_natDegree_le (k : ℕ) : (temmePolyW k).natDegree ≤ 2 * k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [temmePolyW_succ]
    have h1X : (1 + (Polynomial.X : Polynomial ℚ)).natDegree ≤ 1 := by
      refine (Polynomial.natDegree_add_le 1 Polynomial.X).trans ?_
      simp
    have hmul1 : (((2 * k + 1 : ℕ) : Polynomial ℚ) * temmePolyW k).natDegree ≤ 2 * k := by
      refine (Polynomial.natDegree_mul_le).trans ?_
      rw [Polynomial.natDegree_natCast, zero_add]
      exact ih
    have hmul2 : (Polynomial.X * (temmePolyW k).derivative).natDegree ≤ 2 * k := by
      rcases Nat.eq_zero_or_pos (temmePolyW k).natDegree with h0 | hpos
      · rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.derivative_C, mul_zero,
          Polynomial.natDegree_zero]
        omega
      · refine (Polynomial.natDegree_mul_le).trans ?_
        have hd_le := Polynomial.natDegree_derivative_le (p := temmePolyW k)
        rw [Polynomial.natDegree_X]
        omega
    have hsub : (((2 * k + 1 : ℕ) : Polynomial ℚ) * temmePolyW k -
        Polynomial.X * (temmePolyW k).derivative).natDegree ≤ 2 * k :=
      (Polynomial.natDegree_sub_le _ _).trans (max_le hmul1 hmul2)
    have hleft :
        ((1 + Polynomial.X) *
            (((2 * k + 1 : ℕ) : Polynomial ℚ) * temmePolyW k -
              Polynomial.X * (temmePolyW k).derivative)).natDegree ≤ 2 * (k + 1) :=
      (Polynomial.natDegree_mul_le).trans (by omega)
    have hright :
        (Polynomial.C ((-1 : ℚ) ^ (k + 1) * Complex.recipGammaStirlingCoeff (k + 1)) *
            Polynomial.X ^ (2 * k + 2)).natDegree ≤ 2 * (k + 1) := by
      refine (Polynomial.natDegree_mul_le).trans ?_
      rw [Polynomial.natDegree_C, zero_add, Polynomial.natDegree_X_pow]
      omega
    exact (Polynomial.natDegree_add_le _ _).trans (max_le hleft hright)

/-- Vanishing of `temmeAlpha r k` when `2 * k < r`. -/
theorem temmeAlpha_eq_zero_of_lt {r k : ℕ} (h : 2 * k < r) : temmeAlpha r k = 0 :=
  Polynomial.coeff_eq_zero_of_natDegree_lt ((temmePolyW_natDegree_le k).trans_lt h)

/-- Expansion of `temmePolyW k` in powers `X ^ r` with coefficients `temmeAlpha r k`. -/
theorem temmePolyW_eq_sum (k : ℕ) :
    temmePolyW k =
      ∑ r ∈ Finset.range (2 * k + 1), Polynomial.C (temmeAlpha r k) * Polynomial.X ^ r := by
  rw [Polynomial.as_sum_range' (temmePolyW k) (2 * k + 1)
    (Nat.lt_succ_of_le (temmePolyW_natDegree_le k))]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Polynomial.C_mul_X_pow_eq_monomial, temmeAlpha_def]

/-- Boundary evaluation `W_k(-1) = (-1)^k * γ_k`. -/
theorem temmePolyW_eval_neg_one (k : ℕ) :
    (temmePolyW k).eval (-1) = (-1 : ℚ) ^ k * Complex.recipGammaStirlingCoeff k := by
  cases k with
  | zero => simp
  | succ k =>
    rw [temmePolyW_succ]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one, Polynomial.eval_X,
      add_neg_cancel, zero_mul, zero_add, Polynomial.eval_C, Polynomial.eval_pow]
    have heven : (-1 : ℚ) ^ (2 * k + 2) = 1 := by
      rw [show 2 * k + 2 = 2 * (k + 1) by omega, pow_mul]
      norm_num
    rw [heven, mul_one]

private lemma coeff_one_eq (n : ℕ) : (1 : Polynomial ℚ).coeff n = if n = 0 then 1 else 0 := by
  rw [← Polynomial.C_1, Polynomial.coeff_C]

/-- Explicit form of `W_1(μ) = 1 + μ + (1/12) μ^2`. -/
theorem temmePolyW_one :
    temmePolyW 1 =
      1 + Polynomial.X + Polynomial.C (1 / 12 : ℚ) * Polynomial.X ^ 2 := by
  rw [temmePolyW_succ, temmePolyW_zero, Complex.recipGammaStirlingCoeff_one]
  ext i
  rcases i with _ | _ | _ | i <;>
    simp [coeff_one_eq, Polynomial.coeff_X_pow, Polynomial.coeff_X]
  norm_num

/-- Explicit form of `W_2(μ) = 3 + 5 μ + (25/12) μ^2 + (1/12) μ^3 + (1/288) μ^4`. -/
theorem temmePolyW_two :
    temmePolyW 2 =
      Polynomial.C 3 + Polynomial.C 5 * Polynomial.X +
        Polynomial.C (25 / 12 : ℚ) * Polynomial.X ^ 2 +
        Polynomial.C (1 / 12 : ℚ) * Polynomial.X ^ 3 +
        Polynomial.C (1 / 288 : ℚ) * Polynomial.X ^ 4 := by
  rw [temmePolyW_succ, temmePolyW_one, Complex.recipGammaStirlingCoeff_two]
  simp only [Polynomial.derivative_add, Polynomial.derivative_one, Polynomial.derivative_X,
    Polynomial.derivative_C_mul, Polynomial.derivative_pow, one_add_mul, mul_one,
    ← Polynomial.C_eq_natCast]
  ext i
  rcases i with _ | _ | _ | _ | _ | i <;>
    simp [coeff_one_eq, Polynomial.coeff_X_mul, Polynomial.coeff_X_pow, Polynomial.coeff_C,
      Polynomial.coeff_X] <;> norm_num

/-- Explicit form of `W_3(μ)`. -/
theorem temmePolyW_three :
    temmePolyW 3 =
      Polynomial.C 15 + Polynomial.C 35 * Polynomial.X +
        Polynomial.C (105 / 4 : ℚ) * Polynomial.X ^ 2 +
        Polynomial.C (77 / 12 : ℚ) * Polynomial.X ^ 3 +
        Polynomial.C (49 / 288 : ℚ) * Polynomial.X ^ 4 +
        Polynomial.C (1 / 288 : ℚ) * Polynomial.X ^ 5 +
        Polynomial.C (-139 / 51840 : ℚ) * Polynomial.X ^ 6 := by
  ext i
  by_cases hi : i ≤ 6
  · rw [temmePolyW_succ, temmePolyW_two, Complex.recipGammaStirlingCoeff_three]
    simp only [Polynomial.derivative_add, Polynomial.derivative_C_mul,
      Polynomial.derivative_X, Polynomial.derivative_pow, one_add_mul, mul_one,
      ← Polynomial.C_eq_natCast]
    rcases i with _ | _ | _ | _ | _ | _ | _ | i
    case succ.succ.succ.succ.succ.succ.succ => omega
    all_goals
      simp [Polynomial.coeff_X_mul, Polynomial.coeff_X_pow, Polynomial.coeff_C,
        Polynomial.coeff_X]
    all_goals norm_num
  · have hdeg : (temmePolyW 3).natDegree < i :=
      (temmePolyW_natDegree_le 3).trans_lt (by omega)
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hdeg]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_C, Polynomial.coeff_X]
    split_ifs <;> try omega
    norm_num

/-- Explicit coefficient `α_{0,0} = 1`. -/
theorem temmeAlpha_0_0 : temmeAlpha 0 0 = 1 := by
  simp [temmeAlpha_def]

/-- Explicit coefficient `α_{0,1} = 1`. -/
theorem temmeAlpha_0_1 : temmeAlpha 0 1 = 1 := by
  rw [temmeAlpha_def, temmePolyW_one]
  simp [Polynomial.coeff_X, Polynomial.coeff_X_pow]

/-- Explicit coefficient `α_{1,1} = 1`. -/
theorem temmeAlpha_1_1 : temmeAlpha 1 1 = 1 := by
  rw [temmeAlpha_def, temmePolyW_one]
  simp [Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_X_pow]

/-- Explicit coefficient `α_{2,1} = 1 / 12`. -/
theorem temmeAlpha_2_1 : temmeAlpha 2 1 = 1 / 12 := by
  rw [temmeAlpha_def, temmePolyW_one]
  simp [Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_X_pow]

/-- Explicit coefficient `α_{0,2} = 3`. -/
theorem temmeAlpha_0_2 : temmeAlpha 0 2 = 3 := by
  rw [temmeAlpha_def, temmePolyW_two]
  simp [Polynomial.coeff_X_pow]

/-- Explicit coefficient `α_{1,2} = 5`. -/
theorem temmeAlpha_1_2 : temmeAlpha 1 2 = 5 := by
  rw [temmeAlpha_def, temmePolyW_two]
  simp [Polynomial.coeff_X_pow]

/-- Explicit coefficient `α_{2,2} = 25 / 12`. -/
theorem temmeAlpha_2_2 : temmeAlpha 2 2 = 25 / 12 := by
  rw [temmeAlpha_def, temmePolyW_two]
  simp [Polynomial.coeff_X_pow]

/-- Explicit coefficient `α_{3,2} = 1 / 12`. -/
theorem temmeAlpha_3_2 : temmeAlpha 3 2 = 1 / 12 := by
  rw [temmeAlpha_def, temmePolyW_two]
  simp [Polynomial.coeff_X_pow]

/-- Explicit coefficient `α_{4,2} = 1 / 288`. -/
theorem temmeAlpha_4_2 : temmeAlpha 4 2 = 1 / 288 := by
  rw [temmeAlpha_def, temmePolyW_two]
  simp [Polynomial.coeff_X_pow]

/-- Explicit coefficient `α_{0,3} = 15`. -/
theorem temmeAlpha_0_3 : temmeAlpha 0 3 = 15 := by
  rw [temmeAlpha_def, temmePolyW_three]
  simp [Polynomial.coeff_X_pow]

/-- Explicit coefficient `α_{1,3} = 35`. -/
theorem temmeAlpha_1_3 : temmeAlpha 1 3 = 35 := by
  rw [temmeAlpha_def, temmePolyW_three]
  simp [Polynomial.coeff_X_pow]

/-- Explicit coefficient `α_{2,3} = 105 / 4`. -/
theorem temmeAlpha_2_3 : temmeAlpha 2 3 = 105 / 4 := by
  rw [temmeAlpha_def, temmePolyW_three]
  simp [Polynomial.coeff_X_pow]

/-- Explicit coefficient `α_{3,3} = 77 / 12`. -/
theorem temmeAlpha_3_3 : temmeAlpha 3 3 = 77 / 12 := by
  rw [temmeAlpha_def, temmePolyW_three]
  simp [Polynomial.coeff_X_pow]

/-- Explicit coefficient `α_{4,3} = 49 / 288`. -/
theorem temmeAlpha_4_3 : temmeAlpha 4 3 = 49 / 288 := by
  rw [temmeAlpha_def, temmePolyW_three]
  simp [Polynomial.coeff_X_pow]

/-- Explicit coefficient `α_{5,3} = 1 / 288`. -/
theorem temmeAlpha_5_3 : temmeAlpha 5 3 = 1 / 288 := by
  rw [temmeAlpha_def, temmePolyW_three]
  simp [Polynomial.coeff_X_pow]

/-- Explicit coefficient `α_{6,3} = -139 / 51840`. -/
theorem temmeAlpha_6_3 : temmeAlpha 6 3 = -139 / 51840 := by
  rw [temmeAlpha_def, temmePolyW_three]
  simp [Polynomial.coeff_X_pow]

/-- Two-variable Temme incomplete-gamma coefficient
`(-1)^k W_k(μ) / μ^(2k+1) - (-2)^k (1/2)_k / η^(2k+1)`. -/
def temmeCEtaMu (k : ℕ) (η μ : ℂ) : ℂ :=
  (-1 : ℂ) ^ k * ((temmePolyW k).map (algebraMap ℚ ℂ)).eval μ / μ ^ (2 * k + 1) -
    (-2 : ℂ) ^ k * (ascPochhammer ℂ k).eval (1 / 2 : ℂ) / η ^ (2 * k + 1)

/-- Definitional unfolding lemma for `temmeCEtaMu`. -/
theorem temmeCEtaMu_def (k : ℕ) (η μ : ℂ) :
    temmeCEtaMu k η μ =
      (-1 : ℂ) ^ k * ((temmePolyW k).map (algebraMap ℚ ℂ)).eval μ / μ ^ (2 * k + 1) -
        (-2 : ℂ) ^ k * (ascPochhammer ℂ k).eval (1 / 2 : ℂ) / η ^ (2 * k + 1) :=
  rfl

/-- The Temme coefficient `c_k(η(λ))` as a function of `λ`. -/
def temmeC (k : ℕ) (lam : ℂ) : ℂ :=
  temmeCEtaMu k (temmeEta lam) (lam - 1)

/-- Definitional unfolding lemma for `temmeC`. -/
theorem temmeC_def (k : ℕ) (lam : ℂ) :
    temmeC k lam = temmeCEtaMu k (temmeEta lam) (lam - 1) :=
  rfl

private noncomputable def coeffATerm (r : ℕ) (t : ℝ) (n : ℤ) : ℂ :=
  (-1 : ℂ) ^ (n - 1) *
    ((temmePolyW r).map (algebraMap ℚ ℂ)).eval (((Real.pi : ℂ) * (n : ℂ) / omega t) ^ 2 - 1) /
    (((Real.pi : ℂ) * (n : ℂ) / omega t) ^ 2 - 1) ^ (2 * r + 1)

/-- Bilateral correction series `A_r(s)` for the critical-line zeta expansion. -/
def coeffA (r : ℕ) (t : ℝ) : ℂ :=
  ∑' n : ℤ,
    (-1 : ℂ) ^ (n - 1) *
      ((temmePolyW r).map (algebraMap ℚ ℂ)).eval (((Real.pi : ℂ) * (n : ℂ) / omega t) ^ 2 - 1) /
      (((Real.pi : ℂ) * (n : ℂ) / omega t) ^ 2 - 1) ^ (2 * r + 1)

/-- Definitional unfolding lemma for `coeffA`. -/
theorem coeffA_def (r : ℕ) (t : ℝ) :
    coeffA r t =
      ∑' n : ℤ,
        (-1 : ℂ) ^ (n - 1) *
          ((temmePolyW r).map (algebraMap ℚ ℂ)).eval (((Real.pi : ℂ) * (n : ℂ) / omega t) ^ 2 - 1) /
          (((Real.pi : ℂ) * (n : ℂ) / omega t) ^ 2 - 1) ^ (2 * r + 1) :=
  rfl

private lemma muZ_ne_zero (t : ℝ) (n : ℤ) :
    ((Real.pi : ℂ) * (n : ℂ) / omega t) ^ 2 - 1 ≠ 0 := by
  have hden := Complex.sq_sub_pi_mul_sq_ne_zero (omega_div_pi_mem_integerComplement t) n
  have hω2 : omega t ^ 2 ≠ 0 := pow_ne_zero 2 (omega_ne_zero t)
  intro h
  apply hden
  rw [div_pow, sub_eq_zero] at h
  have heq := (div_eq_one_iff_eq hω2).mp h
  linear_combination -heq

private lemma inv_muZ_eq (t : ℝ) (n : ℤ) :
    (((Real.pi : ℂ) * (n : ℂ) / omega t) ^ 2 - 1)⁻¹ =
      -(omega t ^ 2 / (omega t ^ 2 - ((Real.pi : ℂ) * (n : ℂ)) ^ 2)) := by
  have hden := Complex.sq_sub_pi_mul_sq_ne_zero (omega_div_pi_mem_integerComplement t) n
  have hω2 : omega t ^ 2 ≠ 0 := pow_ne_zero 2 (omega_ne_zero t)
  rw [div_pow, inv_eq_one_div, ← neg_div, div_eq_div_iff (sub_ne_zero.mpr (by
    intro h
    apply hden
    have heq := (div_eq_one_iff_eq hω2).mp h
    linear_combination -heq)) hden]
  field_simp [omega_ne_zero t]
  ring

private lemma coeffATerm_eq_sum (r : ℕ) (t : ℝ) (n : ℤ) :
    coeffATerm r t n =
      ∑ k ∈ Finset.range (2 * r + 1),
        (-1 : ℂ) ^ k * (temmeAlpha k r : ℂ) *
          ((-1 : ℂ) ^ n *
            (omega t ^ 2 / (omega t ^ 2 - ((Real.pi : ℂ) * (n : ℂ)) ^ 2)) ^ (2 * r + 1 - k)) := by
  let μ : ℂ := ((Real.pi : ℂ) * (n : ℂ) / omega t) ^ 2 - 1
  have hμ : μ ≠ 0 := muZ_ne_zero t n
  have hW :
      ((temmePolyW r).map (algebraMap ℚ ℂ)).eval μ =
        ∑ k ∈ Finset.range (2 * r + 1), (temmeAlpha k r : ℂ) * μ ^ k := by
    conv_lhs => rw [temmePolyW_eq_sum r]
    simp only [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, eq_ratCast]
  change (-1 : ℂ) ^ (n - 1) * ((temmePolyW r).map (algebraMap ℚ ℂ)).eval μ / μ ^ (2 * r + 1) = _
  rw [hW, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  have hdiv : μ ^ k / μ ^ (2 * r + 1) = μ⁻¹ ^ (2 * r + 1 - k) := by
    rw [inv_pow, ← one_div, div_eq_div_iff (pow_ne_zero _ hμ) (pow_ne_zero _ hμ), one_mul,
      ← pow_add, show k + (2 * r + 1 - k) = 2 * r + 1 by omega]
  have hterm : (-1 : ℂ) ^ (n - 1) * ((temmeAlpha k r : ℂ) * μ ^ k) / μ ^ (2 * r + 1) =
      (-1 : ℂ) ^ (n - 1) * (temmeAlpha k r : ℂ) * μ⁻¹ ^ (2 * r + 1 - k) := by
    rw [← hdiv]
    ring
  rw [hterm]
  dsimp [μ]
  rw [inv_muZ_eq, neg_pow]
  have hsign1 : (-1 : ℂ) ^ (n - 1) = -((-1 : ℂ) ^ n) := by
    rw [sub_eq_add_neg, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_neg_one, inv_neg, inv_one,
      mul_neg, mul_one]
  have hsign2 : (-1 : ℂ) ^ (2 * r + 1 - k) = -((-1 : ℂ) ^ k) := by
    calc
      (-1 : ℂ) ^ (2 * r + 1 - k)
          = (-1 : ℂ) ^ (2 * r + 1 - k) * ((-1 : ℂ) ^ k * (-1 : ℂ) ^ k) := by
            rw [← pow_add, ← two_mul, pow_mul]
            norm_num
      _ = ((-1 : ℂ) ^ (2 * r + 1 - k) * (-1 : ℂ) ^ k) * (-1 : ℂ) ^ k := by ring
      _ = (-1 : ℂ) ^ (2 * r + 1) * (-1 : ℂ) ^ k := by
            rw [← pow_add, show 2 * r + 1 - k + k = 2 * r + 1 by omega]
      _ = -((-1 : ℂ) ^ k) := by
            rw [pow_succ, pow_mul]
            norm_num
  rw [hsign1, hsign2]
  ring

private lemma summable_norm_coeffATerm_piece (r : ℕ) (t : ℝ)
    {k : ℕ} (hk : k ∈ Finset.range (2 * r + 1)) :
    Summable fun n : ℤ ↦
      ‖(-1 : ℂ) ^ k * (temmeAlpha k r : ℂ) *
        ((-1 : ℂ) ^ n *
          (omega t ^ 2 / (omega t ^ 2 - ((Real.pi : ℂ) * (n : ℂ)) ^ 2)) ^ (2 * r + 1 - k))‖ := by
  rw [Finset.mem_range] at hk
  let m : ℕ := 2 * r + 1 - k
  have hm : 1 ≤ m := by omega
  have hbase := (Complex.summable_norm_cscSeries_term hm (omega t)).mul_left
    (‖(-1 : ℂ) ^ k * (temmeAlpha k r : ℂ) * omega t ^ m‖)
  refine hbase.congr fun n ↦ ?_
  have heq :
      (-1 : ℂ) ^ k * (temmeAlpha k r : ℂ) *
          ((-1 : ℂ) ^ n *
            (omega t ^ 2 / (omega t ^ 2 - ((Real.pi : ℂ) * (n : ℂ)) ^ 2)) ^ m) =
        ((-1 : ℂ) ^ k * (temmeAlpha k r : ℂ) * omega t ^ m) *
          ((-1 : ℂ) ^ n * omega t ^ m / (omega t ^ 2 - ((Real.pi : ℂ) * (n : ℂ)) ^ 2) ^ m) := by
    rw [div_pow, ← pow_mul, two_mul, pow_add]
    ring
  rw [heq]
  exact (norm_mul _ _).symm

/-- Absolute summability of the series defining `coeffA r t`. -/
theorem summable_norm_coeffA_term (r : ℕ) (t : ℝ) :
    Summable fun n : ℤ ↦
      ‖(-1 : ℂ) ^ (n - 1) *
        ((temmePolyW r).map (algebraMap ℚ ℂ)).eval (((Real.pi : ℂ) * (n : ℂ) / omega t) ^ 2 - 1) /
        (((Real.pi : ℂ) * (n : ℂ) / omega t) ^ 2 - 1) ^ (2 * r + 1)‖ := by
  have hsum :
      Summable fun n : ℤ ↦ ∑ k ∈ Finset.range (2 * r + 1),
        ‖(-1 : ℂ) ^ k * (temmeAlpha k r : ℂ) *
          ((-1 : ℂ) ^ n *
            (omega t ^ 2 / (omega t ^ 2 - ((Real.pi : ℂ) * (n : ℂ)) ^ 2)) ^ (2 * r + 1 - k))‖ :=
    summable_sum fun k hk ↦ summable_norm_coeffATerm_piece r t hk
  refine hsum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  change ‖coeffATerm r t n‖ ≤ _
  rw [coeffATerm_eq_sum]
  exact norm_sum_le _ _

/-- Summability of the series defining `coeffA r t`. -/
theorem summable_coeffA_term (r : ℕ) (t : ℝ) :
    Summable fun n : ℤ ↦
      (-1 : ℂ) ^ (n - 1) *
        ((temmePolyW r).map (algebraMap ℚ ℂ)).eval (((Real.pi : ℂ) * (n : ℂ) / omega t) ^ 2 - 1) /
        (((Real.pi : ℂ) * (n : ℂ) / omega t) ^ 2 - 1) ^ (2 * r + 1) :=
  (summable_norm_coeffA_term r t).of_norm

/-- Unilateral series representation of `coeffA r t` extracting the `n = 0` Stirling term. -/
theorem coeffA_eq_stirling_sub_two_mul_tsum (r : ℕ) (t : ℝ) :
    coeffA r t =
      (-1 : ℂ) ^ r * (Complex.recipGammaStirlingCoeff r : ℂ) -
        2 * ∑' n : ℕ, (-1 : ℂ) ^ (n + 1) *
          ((temmePolyW r).map (algebraMap ℚ ℂ)).eval (muParam t (n + 1)) /
          muParam t (n + 1) ^ (2 * r + 1) := by
  have heven : Function.Even (coeffATerm r t) := by
    intro n
    dsimp [coeffATerm]
    have hsq : ((Real.pi : ℂ) * ((-n : ℤ) : ℂ) / omega t) ^ 2 =
        ((Real.pi : ℂ) * (n : ℂ) / omega t) ^ 2 := by
      push_cast
      ring
    have hsign : (-1 : ℂ) ^ (-n - 1) = (-1 : ℂ) ^ (n - 1) := by
      have hsub : (-n - 1) = (n - 1) + (-2 * n) := by ring
      rw [hsub, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0),
        show (-2 * n : ℤ) = (2 : ℤ) * (-n) by ring, zpow_mul]
      norm_num
    rw [hsq, hsign]
  have hsum : Summable (coeffATerm r t) := summable_coeffA_term r t
  have hsplit := tsum_int_eq_zero_add_two_mul_tsum_pnat heven hsum
  rw [nsmul_eq_mul, Nat.cast_ofNat] at hsplit
  have hzero : coeffATerm r t 0 = (-1 : ℂ) ^ r * (Complex.recipGammaStirlingCoeff r : ℂ) := by
    dsimp [coeffATerm]
    simp only [Int.cast_zero, mul_zero, zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_sub]
    have hev : ((temmePolyW r).map (algebraMap ℚ ℂ)).eval (-1 : ℂ) =
        (-1 : ℂ) ^ r * (Complex.recipGammaStirlingCoeff r : ℂ) := by
      have h := congrArg (algebraMap ℚ ℂ) (temmePolyW_eval_neg_one r)
      rw [show (-1 : ℂ) = algebraMap ℚ ℂ (-1) by simp, Polynomial.eval_map_apply]
      simpa [eq_ratCast] using h
    have hsign0 : (-1 : ℂ) ^ (-1 : ℤ) = -1 := by norm_num
    have hsign2r1 : (-1 : ℂ) ^ (2 * r + 1) = -1 := by
      rw [pow_succ, pow_mul]
      norm_num
    rw [hev, hsign0, hsign2r1]
    ring
  have hpnat : ∑' n : ℕ+, coeffATerm r t n =
      -∑' n : ℕ, (-1 : ℂ) ^ (n + 1) *
        ((temmePolyW r).map (algebraMap ℚ ℂ)).eval (muParam t (n + 1)) /
        muParam t (n + 1) ^ (2 * r + 1) := by
    rw [tsum_pnat_eq_tsum_succ (f := fun m : ℕ ↦ coeffATerm r t m), ← tsum_neg]
    refine tsum_congr fun n ↦ ?_
    dsimp [coeffATerm]
    rw [show ((n : ℤ) + 1 - 1 : ℤ) = (n : ℤ) by ring,
      show (((n : ℤ) + 1 : ℤ) : ℂ) = ((n + 1 : ℕ) : ℂ) by push_cast; rfl,
      zpow_natCast, ← muParam_eq_pi_mul_div_omega_sq_sub_one t (n + 1),
      pow_succ (-1 : ℂ) n]
    ring
  rw [coeffA_def]
  change ∑' n : ℤ, coeffATerm r t n = _
  rw [hsplit, hzero, hpnat]
  ring

/-- Expansion of `coeffA r t` in terms of `temmeAlpha` and cosecant partial-fraction series. -/
theorem coeffA_eq_sum_cscSeries_term (r : ℕ) (t : ℝ) :
    coeffA r t =
      ∑ k ∈ Finset.range (2 * r + 1), (-1 : ℂ) ^ k * (temmeAlpha k r : ℂ) *
        ∑' n : ℤ, (-1 : ℂ) ^ n *
          (omega t ^ 2 / (omega t ^ 2 - ((Real.pi : ℂ) * (n : ℂ)) ^ 2)) ^ (2 * r + 1 - k) := by
  have hpiece : ∀ k ∈ Finset.range (2 * r + 1), Summable fun n : ℤ ↦
      (-1 : ℂ) ^ k * (temmeAlpha k r : ℂ) *
        ((-1 : ℂ) ^ n *
          (omega t ^ 2 / (omega t ^ 2 - ((Real.pi : ℂ) * (n : ℂ)) ^ 2)) ^ (2 * r + 1 - k)) :=
    fun k hk ↦ (summable_norm_coeffATerm_piece r t hk).of_norm
  rw [coeffA_def]
  calc
    ∑' n : ℤ, coeffATerm r t n
        = ∑' n : ℤ, ∑ k ∈ Finset.range (2 * r + 1),
            (-1 : ℂ) ^ k * (temmeAlpha k r : ℂ) *
              ((-1 : ℂ) ^ n *
                (omega t ^ 2 / (omega t ^ 2 - ((Real.pi : ℂ) * (n : ℂ)) ^ 2)) ^
                  (2 * r + 1 - k)) := by
          refine tsum_congr fun n ↦ coeffATerm_eq_sum r t n
    _ = ∑ k ∈ Finset.range (2 * r + 1), ∑' n : ℤ,
          (-1 : ℂ) ^ k * (temmeAlpha k r : ℂ) *
            ((-1 : ℂ) ^ n *
              (omega t ^ 2 / (omega t ^ 2 - ((Real.pi : ℂ) * (n : ℂ)) ^ 2)) ^
                (2 * r + 1 - k)) :=
          Summable.tsum_finsetSum hpiece
    _ = ∑ k ∈ Finset.range (2 * r + 1), (-1 : ℂ) ^ k * (temmeAlpha k r : ℂ) *
          ∑' n : ℤ, (-1 : ℂ) ^ n *
            (omega t ^ 2 / (omega t ^ 2 - ((Real.pi : ℂ) * (n : ℂ)) ^ 2)) ^ (2 * r + 1 - k) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [tsum_mul_left]

/-- Correction coefficients `B_r(ω)` expressed as finite sums of `Complex.cscSeries`. -/
def coeffB (r : ℕ) (ω : ℂ) : ℂ :=
  ∑ k ∈ Finset.range (2 * r + 1),
    (-1 : ℂ) ^ k * (temmeAlpha k r : ℂ) * Complex.cscSeries (2 * r + 1 - k) ω / (ω / 2) ^ k

/-- Definitional unfolding lemma for `coeffB`. -/
theorem coeffB_def (r : ℕ) (ω : ℂ) :
    coeffB r ω =
      ∑ k ∈ Finset.range (2 * r + 1),
        (-1 : ℂ) ^ k * (temmeAlpha k r : ℂ) * Complex.cscSeries (2 * r + 1 - k) ω / (ω / 2) ^ k :=
  rfl

/-- Bridge identity `A_r(s) = 2^(-2r) * ω^(2r+1) * B_r(ω)`. -/
theorem coeffA_eq_coeffB (r : ℕ) (t : ℝ) :
    coeffA r t = (2 : ℂ) ^ (-(2 * r : ℤ)) * omega t ^ (2 * r + 1) * coeffB r (omega t) := by
  rw [coeffA_eq_sum_cscSeries_term, coeffB_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  let m : ℕ := 2 * r - k
  have hm_eq : 2 * r + 1 - k = m + 1 := by omega
  have htsum :
      ∑' n : ℤ, (-1 : ℂ) ^ n *
          (omega t ^ 2 / (omega t ^ 2 - ((Real.pi : ℂ) * (n : ℂ)) ^ 2)) ^ (2 * r + 1 - k) =
        omega t ^ (m + 1) * (Complex.cscSeries (m + 1) (omega t) / (2 : ℂ) ^ m) := by
    have hcongr :
        ∑' n : ℤ, (-1 : ℂ) ^ n *
            (omega t ^ 2 / (omega t ^ 2 - ((Real.pi : ℂ) * (n : ℂ)) ^ 2)) ^ (m + 1) =
          omega t ^ (m + 1) *
            ∑' n : ℤ, (-1 : ℂ) ^ n * omega t ^ (m + 1) /
              (omega t ^ 2 - ((Real.pi : ℂ) * (n : ℂ)) ^ 2) ^ (m + 1) := by
      rw [← tsum_mul_left]
      refine tsum_congr fun n ↦ ?_
      rw [div_pow, ← pow_mul, two_mul, pow_add]
      ring
    rw [hm_eq, hcongr, Complex.cscSeries_succ m (omega t), mul_div_cancel_left₀ _ (by norm_num)]
  rw [htsum, hm_eq]
  have h2m_ne : (2 : ℂ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
  have h2r_ne : (2 : ℂ) ^ (2 * r) ≠ 0 := pow_ne_zero (2 * r) (by norm_num)
  have hω_ne : omega t ≠ 0 := omega_ne_zero t
  have hωk_ne : omega t ^ k ≠ 0 := pow_ne_zero k hω_ne
  have h2_pow : (2 : ℂ) ^ (2 * r) = (2 : ℂ) ^ m * (2 : ℂ) ^ k := by
    rw [← pow_add, show m + k = 2 * r by omega]
  have hω_pow : omega t ^ (2 * r + 1) = omega t ^ (m + 1) * omega t ^ k := by
    rw [← pow_add, show m + 1 + k = 2 * r + 1 by omega]
  have hzpow : (2 : ℂ) ^ (-(2 * r : ℤ)) = ((2 : ℂ) ^ (2 * r))⁻¹ := by
    rw [zpow_neg, show (2 * r : ℤ) = ((2 * r : ℕ) : ℤ) by push_cast; rfl, zpow_natCast]
  rw [hzpow, div_pow, h2_pow, hω_pow]
  field_simp [h2m_ne, hωk_ne, h2r_ne]

/-- At `r = 0`, `coeffB 0 ω = (Complex.sin ω)⁻¹` on the pole-free domain. -/
theorem coeffB_zero {ω : ℂ} (hω : ω / (Real.pi : ℂ) ∈ Complex.integerComplement) :
    coeffB 0 ω = (Complex.sin ω)⁻¹ := by
  rw [coeffB_def, Finset.range_one, Finset.sum_singleton, temmeAlpha_0_0]
  simp [Complex.cscSeries_one hω]

/-- Finite asymptotic correction sum `T_m(ω) = ∑_{r < m} (π i / 4)^r B_r(ω)`. -/
def corrT (m : ℕ) (ω : ℂ) : ℂ :=
  ∑ r ∈ Finset.range m, ((Real.pi : ℂ) * I / 4) ^ r * coeffB r ω

/-- Definitional unfolding lemma for `corrT`. -/
theorem corrT_def (m : ℕ) (ω : ℂ) :
    corrT m ω = ∑ r ∈ Finset.range m, ((Real.pi : ℂ) * I / 4) ^ r * coeffB r ω :=
  rfl

/-- At `m = 0`, `corrT 0 ω = 0`. -/
@[simp, grind =]
theorem corrT_zero (ω : ℂ) : corrT 0 ω = 0 := by
  simp [corrT_def]

/-- At `m = 1`, `corrT 1 ω = coeffB 0 ω`. -/
theorem corrT_one_eq (ω : ℂ) : corrT 1 ω = coeffB 0 ω := by
  simp [corrT_def]

/-- At `m = 1`, `corrT 1 ω = (Complex.sin ω)⁻¹` on the pole-free domain. -/
theorem corrT_one {ω : ℂ} (hω : ω / (Real.pi : ℂ) ∈ Complex.integerComplement) :
    corrT 1 ω = (Complex.sin ω)⁻¹ := by
  rw [corrT_one_eq, coeffB_zero hω]

/-- Step recurrence `corrT (m + 1) ω = corrT m ω + (π i / 4)^m * coeffB m ω`. -/
theorem corrT_succ (m : ℕ) (ω : ℂ) :
    corrT (m + 1) ω = corrT m ω + ((Real.pi : ℂ) * I / 4) ^ m * coeffB m ω := by
  rw [corrT_def, corrT_def, Finset.sum_range_succ]

end Papers.arxiv_2203_07863

end
