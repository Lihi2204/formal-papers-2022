module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: S. A. Dar, M. Kamarujjama, and R. B. Paris,
"A note on a generalisation of a definite integral involving the Bessel function of the first kind",
arXiv:2205.03161 (v1), https://arxiv.org/abs/2205.03161v1. Original paper copyright (c) 2022 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2205_03161.FoxWrightIntegrals

/-!
# Fourier Cosine and Sine Transform Specializations (Section 4)

This module formalizes Section 4 (`(4.1)`--`(4.6)`) of S. A. Dar, M. Kamarujjama, and
R. B. Paris, `arXiv:2205.03161v1`, specializing $\mu = \eta - 1$, $\xi = 1$, and $\nu = \mp 1/2$
in Theorem 2 and Corollaries 1--2 to obtain Fox--Wright series expansions for the Fourier cosine
and sine transforms $\mathbf{F}_{C,S}^{(1)}$, $\mathbf{F}_{C,S}^{(2)}$, and
$\mathbf{F}_{C,S}^{(3)}$.

## Main declarations

* `fourierCosineSeries1`, `fourierSineSeries1`, `realFourierCosineSeries1`,
  `realFourierSineSeries1`, `fourierCosineSeries1_eq_foxWright`,
  `fourierSineSeries1_eq_foxWright`, `realFourierCosineSeries1_eq_foxWright`,
  `realFourierSineSeries1_eq_foxWright`: equations `(4.1)` and `(4.2)`.
* `fourierCosineFoxWright2`, `fourierSineFoxWright2`, `fourierCosineFoxWright2_eq_foxWright`,
  `fourierSineFoxWright2_eq_foxWright`: equations `(4.3)` and `(4.4)`.
* `fourierCosineHypergeometric3`, `fourierSineHypergeometric3`,
  `fourierCosineHypergeometric3_eq_foxWright`, `fourierSineHypergeometric3_eq_foxWright`:
  equations `(4.5)` and `(4.6)`.
* `counterexample_fourierSineSeries1_sqrt_pi`, `counterexample_fourierSineFoxWright2_sqrt_pi`,
  `counterexample_fourierSineHypergeometric3_sqrt_pi`: counterexamples documenting the
  $y / \sqrt{2}$ vs. printed $y / \sqrt{\pi}$ prefactor typo in `(4.2)`, `(4.4)`, and `(4.6)`.

## Source correspondence

* `main.tex` (`arXiv:2205.03161v1`, Section 4):
  `(4.1)`--`(4.6)` (lines 250--284).

## Formalization Notes

* `arXiv:2205.03161v1`, Section 4, `(4.2)`, `(4.4)`, `(4.6)` (lines 261, 273,
  283): specializing $\nu = 1/2, \xi = 1, \sigma = \eta + 1$ in `(3.1)`--`(3.3)` yields the
  prefactor $y^{\nu + 1/2} / (2^\nu b^\sigma \xi) \cdot ((b/c)_k / (1 + b/c)_k)^\sigma =
  y / (\sqrt{2}\,(b + c k)^{\eta + 1})$, whereas the preprint prints $y / \sqrt{\pi}$ in
  `(4.2)`, `(4.4)`, and `(4.6)` (note that Section 5 subsequently uses the correct $\sqrt{2}$
  factor when forming `(5.2)`, `(5.4)`, and `(5.6)`).
* `arXiv:2205.03161v1`, Section 4, `(4.5)`--`(4.6)` (lines 276, 278, 281, 283): the
  left-hand sides print ${}_rF_s[\dots \mid e^{-c x}]$ in square brackets rather than
  parentheses `( ; )` as in `(1.8)`, `(1.13)`, and `(3.3)`, and the right-hand sides print
  $\Gamma(\alpha_j)_k / \Gamma(\beta_j)_k$ with a spurious $\Gamma$ prefix before the
  Pochhammer symbols $(\alpha_j)_k$ and $(\beta_j)_k$ of `(3.3)` (arising from copy-editing
  $\Gamma(\alpha_j + k A_j)$ in `(4.3)`--`(4.4)`). `fourierCosineHypergeometric3_eq_foxWright`
  and `fourierSineHypergeometric3_eq_foxWright` formalize the true Pochhammer ratio
  $\prod_{j=1}^r (\alpha_j)_k / (k!\,\prod_{j=1}^s (\beta_j)_k)$.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Polynomial Set
open scoped Topology

namespace Papers.arxiv_2205_03161

/-! ### Part 1: Prefactor Simplifications at $\mu = \eta - 1$, $\xi = 1$, $\nu = \mp 1/2$ -/

section PrefactorLemmas

private lemma prefactor_neg_one_half (y : ℝ) :
    (y : ℂ) ^ ((-1 / 2 : ℂ) + 1 / 2) / (2 : ℂ) ^ (-1 / 2 : ℂ) = (Real.sqrt 2 : ℂ) := by
  have h12 : (-1 / 2 : ℂ) + 1 / 2 = 0 := by norm_num
  have hneg : -(1 / 2 : ℂ) = (-1 / 2 : ℂ) := by norm_num
  have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [h12, Complex.cpow_zero, ← hneg, Complex.cpow_neg, div_inv_eq_mul, one_mul, hhalf,
    show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_cpow zero_le_two,
    ← Real.sqrt_eq_rpow]

private lemma prefactor_one_half (y : ℝ) :
    (y : ℂ) ^ ((1 / 2 : ℂ) + 1 / 2) / (2 : ℂ) ^ (1 / 2 : ℂ) =
      (y : ℂ) / (Real.sqrt 2 : ℂ) := by
  have h12 : (1 / 2 : ℂ) + 1 / 2 = 1 := by norm_num
  have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [h12, Complex.cpow_one, hhalf,
    show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_cpow zero_le_two,
    ← Real.sqrt_eq_rpow]

private lemma cpow_neg_eq_one_div (z w : ℂ) : z ^ (-w) = 1 / z ^ w := by
  rw [Complex.cpow_neg, one_div]

private lemma foxWright_one_one_ofReal (a₁ : ℝ) (A₁ : ℝ) (b₁ : ℝ) (B₁ : ℝ) (w : ℝ) :
    Complex.genWright 1 1 ![(a₁ : ℂ)] ![A₁] ![(b₁ : ℂ)] ![B₁] (w : ℂ) =
      ((Real.genWright 1 1 ![a₁] ![A₁] ![b₁] ![B₁] w : ℝ) : ℂ) := by
  rw [Complex.ofReal_genWright 1 1]
  congr 1 <;> (funext i; fin_cases i; rfl)

end PrefactorLemmas

/-! ### Part 2: Weighted Fourier Transform Series $\mathbf{F}_C^{(1)}$ and $\mathbf{F}_S^{(1)}$ -/

section FourierSeries1

/-- First Fourier cosine series transform
$\mathbf{F}_C^{(1)}(\eta, b, c, y) = \sqrt{\frac{2}{\pi}} \sum_{k=0}^\infty \frac{\Theta(k)}{k!}
\int_0^\infty x^{\eta - 1} e^{-(b + c k) x} \cos(x y)\,dx$. -/
def fourierCosineSeries1 (Θ : ℕ → ℂ) (η b c : ℂ) (y : ℝ) : ℂ :=
  (Real.sqrt (2 / Real.pi) : ℂ) *
    ∑' k : ℕ, (Θ k / (k.factorial : ℂ)) *
      fourierCosineTransform (fun x : ℝ ↦ (x : ℂ) ^ (η - 1) *
        Complex.exp (-(b + (k : ℂ) * c) * (x : ℂ))) y

/-- Definitional unfolding of `Papers.arxiv_2205_03161.fourierCosineSeries1`. -/
theorem fourierCosineSeries1_def (Θ : ℕ → ℂ) (η b c : ℂ) (y : ℝ) :
    fourierCosineSeries1 Θ η b c y =
      (Real.sqrt (2 / Real.pi) : ℂ) *
        ∑' k : ℕ, (Θ k / (k.factorial : ℂ)) *
          fourierCosineTransform (fun x : ℝ ↦ (x : ℂ) ^ (η - 1) *
            Complex.exp (-(b + (k : ℂ) * c) * (x : ℂ))) y := by rfl

/-- First Fourier sine series transform
$\mathbf{F}_S^{(1)}(\eta, b, c, y) = \sqrt{\frac{2}{\pi}} \sum_{k=0}^\infty \frac{\Theta(k)}{k!}
\int_0^\infty x^{\eta - 1} e^{-(b + c k) x} \sin(x y)\,dx$. -/
def fourierSineSeries1 (Θ : ℕ → ℂ) (η b c : ℂ) (y : ℝ) : ℂ :=
  (Real.sqrt (2 / Real.pi) : ℂ) *
    ∑' k : ℕ, (Θ k / (k.factorial : ℂ)) *
      fourierSineTransform (fun x : ℝ ↦ (x : ℂ) ^ (η - 1) *
        Complex.exp (-(b + (k : ℂ) * c) * (x : ℂ))) y

/-- Definitional unfolding of `Papers.arxiv_2205_03161.fourierSineSeries1`. -/
theorem fourierSineSeries1_def (Θ : ℕ → ℂ) (η b c : ℂ) (y : ℝ) :
    fourierSineSeries1 Θ η b c y =
      (Real.sqrt (2 / Real.pi) : ℂ) *
        ∑' k : ℕ, (Θ k / (k.factorial : ℂ)) *
          fourierSineTransform (fun x : ℝ ↦ (x : ℂ) ^ (η - 1) *
            Complex.exp (-(b + (k : ℂ) * c) * (x : ℂ))) y := by rfl

/-- Real-valued first Fourier cosine series transform $\mathbf{F}_C^{(1)}(\eta, b, c, y)$. -/
def realFourierCosineSeries1 (Θ : ℕ → ℝ) (η b c y : ℝ) : ℝ :=
  Real.sqrt (2 / Real.pi) *
    ∑' k : ℕ, (Θ k / (k.factorial : ℝ)) *
      realFourierCosineTransform (fun x : ℝ ↦ x ^ (η - 1) * Real.exp (-(b + (k : ℝ) * c) * x)) y

/-- Real-valued first Fourier sine series transform $\mathbf{F}_S^{(1)}(\eta, b, c, y)$. -/
def realFourierSineSeries1 (Θ : ℕ → ℝ) (η b c y : ℝ) : ℝ :=
  Real.sqrt (2 / Real.pi) *
    ∑' k : ℕ, (Θ k / (k.factorial : ℝ)) *
      realFourierSineTransform (fun x : ℝ ↦ x ^ (η - 1) * Real.exp (-(b + (k : ℝ) * c) * x)) y

/-- Bridge identifying $F_2(\eta - 1, 1, b, c, -1/2, y)$ with $\mathbf{F}_C^{(1)}(\eta, b, c, y)$
for $y > 0$. -/
theorem besselFoxWrightIntegral2_neg_one_half_eq_fourierCosineSeries1
    (Θ : ℕ → ℂ) (η b c : ℂ) {y : ℝ} (hy : 0 < y) :
    besselFoxWrightIntegral2 Θ (η - 1) 1 b c (-1 / 2) y =
      fourierCosineSeries1 Θ η b c y := by
  rw [besselFoxWrightIntegral2_def, fourierCosineSeries1_def, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  rw [fourierCosineTransform_def, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
  rw [Complex.ofReal_one, Complex.cpow_one, mul_assoc (_ * _),
    sqrt_mul_besselJ_neg_one_half hx hy, mul_comm y x, Complex.ofReal_cos]; ring

/-- Bridge identifying $F_2(\eta - 1, 1, b, c, 1/2, y)$ with $\mathbf{F}_S^{(1)}(\eta, b, c, y)$
for $y > 0$. -/
theorem besselFoxWrightIntegral2_one_half_eq_fourierSineSeries1
    (Θ : ℕ → ℂ) (η b c : ℂ) {y : ℝ} (hy : 0 < y) :
    besselFoxWrightIntegral2 Θ (η - 1) 1 b c (1 / 2) y =
      fourierSineSeries1 Θ η b c y := by
  rw [besselFoxWrightIntegral2_def, fourierSineSeries1_def, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  rw [fourierSineTransform_def, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
  rw [Complex.ofReal_one, Complex.cpow_one, mul_assoc (_ * _),
    sqrt_mul_besselJ_one_half hx hy, mul_comm y x, Complex.ofReal_sin]; ring

/-- **Equation `(4.1)`**: for $0 < y < \mathrm{Re}(b)$, $\mathrm{Re}(c) > 0$, and
$\mathrm{Re}(\eta) > 0$,
$$\mathbf{F}_C^{(1)}(\eta, b, c, y) = \sqrt{2} \sum_{k=0}^\infty \frac{\Theta(k)}{k!}
  \frac{1}{(b + c k)^\eta} \,{}_1\Psi_1\left[\begin{array}{c}(\eta, 2)\\(1/2, 1)\end{array}
  \middle|-\frac{y^2}{4(b + c k)^2}\right].$$ -/
theorem fourierCosineSeries1_eq_foxWright {Θ : ℕ → ℂ} {η b c : ℂ} {y : ℝ}
    (hy : 0 < y) (hyb : y < b.re) (hc : 0 < c.re) (hη : 0 < η.re)
    (hΘ : Summable fun k : ℕ ↦ ‖Θ k‖ / ((k.factorial : ℝ) * (b.re + (k : ℝ) * c.re) ^ η.re)) :
    fourierCosineSeries1 Θ η b c y =
      (Real.sqrt 2 : ℂ) *
        ∑' k : ℕ, (Θ k / (k.factorial : ℂ)) * (1 / (b + (k : ℂ) * c) ^ η) *
          Complex.genWright 1 1 ![η] ![2] ![1 / 2] ![1]
            (-((y : ℂ) ^ 2) / (4 * (b + (k : ℂ) * c) ^ 2)) := by
  have hμν : -3 / 2 < (η - 1 + (-1 / 2 : ℂ)).re := by
    simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.neg_re,
      Complex.div_ofNat_re]; linarith
  have hsig := foxWrightSigma_sub_one_one_neg_one_half η
  have hΘ' : Summable fun k : ℕ ↦ ‖Θ k‖ /
      ((k.factorial : ℝ) * (b.re + (k : ℝ) * c.re) ^ (foxWrightSigma (η - 1) 1 (-1 / 2)).re) := by
    simpa only [hsig] using hΘ
  obtain ⟨_, _, _, heval⟩ := besselFoxWrightIntegral2_eq_tsum_cpow_one hy hyb hc.le hμν hΘ'
  simp_rw [hsig, show (-1 / 2 : ℂ) + 1 = 1 / 2 by norm_num, prefactor_neg_one_half,
    cpow_neg_eq_one_div] at heval
  rw [← besselFoxWrightIntegral2_neg_one_half_eq_fourierCosineSeries1 Θ η b c hy, heval]

/-- **Equation `(4.2)`**: for $0 < y < \mathrm{Re}(b)$, $\mathrm{Re}(c) > 0$, and
$\mathrm{Re}(\eta) > -1$,
$$\mathbf{F}_S^{(1)}(\eta, b, c, y) = \frac{y}{\sqrt{2}} \sum_{k=0}^\infty \frac{\Theta(k)}{k!}
  \frac{1}{(b + c k)^{\eta + 1}} \,{}_1\Psi_1\left[\begin{array}{c}(\eta + 1, 2)\\(3/2, 1)
  \end{array}\middle|-\frac{y^2}{4(b + c k)^2}\right].$$ -/
theorem fourierSineSeries1_eq_foxWright {Θ : ℕ → ℂ} {η b c : ℂ} {y : ℝ}
    (hy : 0 < y) (hyb : y < b.re) (hc : 0 < c.re) (hη : -1 < η.re)
    (hΘ : Summable fun k : ℕ ↦
      ‖Θ k‖ / ((k.factorial : ℝ) * (b.re + (k : ℝ) * c.re) ^ (η.re + 1))) :
    fourierSineSeries1 Θ η b c y =
      ((y : ℂ) / (Real.sqrt 2 : ℂ)) *
        ∑' k : ℕ, (Θ k / (k.factorial : ℂ)) * (1 / (b + (k : ℂ) * c) ^ (η + 1)) *
          Complex.genWright 1 1 ![η + 1] ![2] ![3 / 2] ![1]
            (-((y : ℂ) ^ 2) / (4 * (b + (k : ℂ) * c) ^ 2)) := by
  have hμν : -3 / 2 < (η - 1 + (1 / 2 : ℂ)).re := by
    simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.div_ofNat_re]; linarith
  have hsig := foxWrightSigma_sub_one_one_one_half η
  have hΘ' : Summable fun k : ℕ ↦ ‖Θ k‖ /
      ((k.factorial : ℝ) * (b.re + (k : ℝ) * c.re) ^ (foxWrightSigma (η - 1) 1 (1 / 2)).re) := by
    simpa only [hsig, Complex.add_re, Complex.one_re] using hΘ
  obtain ⟨_, _, _, heval⟩ := besselFoxWrightIntegral2_eq_tsum_cpow_one hy hyb hc.le hμν hΘ'
  simp_rw [hsig, show (1 / 2 : ℂ) + 1 = 3 / 2 by norm_num, prefactor_one_half,
    cpow_neg_eq_one_div] at heval
  rw [← besselFoxWrightIntegral2_one_half_eq_fourierSineSeries1 Θ η b c hy, heval]

/-- Real version of `(4.1)` for `realFourierCosineSeries1`. -/
theorem realFourierCosineSeries1_eq_foxWright {Θ : ℕ → ℝ} {η b c y : ℝ}
    (hy : 0 < y) (hyb : y < b) (hc : 0 < c) (hη : 0 < η)
    (hΘ : Summable fun k : ℕ ↦ |Θ k| / ((k.factorial : ℝ) * (b + (k : ℝ) * c) ^ η)) :
    realFourierCosineSeries1 Θ η b c y =
      Real.sqrt 2 *
        ∑' k : ℕ, (Θ k / (k.factorial : ℝ)) * (1 / (b + (k : ℝ) * c) ^ η) *
          Real.genWright 1 1 ![η] ![2] ![1 / 2] ![1] (-y ^ 2 / (4 * (b + (k : ℝ) * c) ^ 2)) := by
  have hb : 0 < b := hy.trans hyb
  apply Complex.ofReal_injective
  have hlhs : (realFourierCosineSeries1 Θ η b c y : ℂ) =
      fourierCosineSeries1 (fun k ↦ (Θ k : ℂ)) (η : ℂ) (b : ℂ) (c : ℂ) y := by
    rw [realFourierCosineSeries1, fourierCosineSeries1_def, Complex.ofReal_mul, Complex.ofReal_tsum]
    congr 1; refine tsum_congr fun k ↦ ?_
    rw [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_natCast,
      ofReal_realFourierCosineTransform, fourierCosineTransform_def, fourierCosineTransform_def]
    congr 1; refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
    rw [Complex.ofReal_mul, Complex.ofReal_cpow hx.le, Complex.ofReal_exp]
    push_cast; rfl
  rw [hlhs, fourierCosineSeries1_eq_foxWright hy (by simpa using hyb) (by simpa using hc)
    (by simpa using hη) (by simpa using hΘ), Complex.ofReal_mul, Complex.ofReal_tsum]
  congr 1; refine tsum_congr fun k ↦ ?_
  rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_natCast,
    Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_cpow (by positivity),
    ← foxWright_one_one_ofReal]
  push_cast; rfl

/-- Real version of `(4.2)` for `realFourierSineSeries1`. -/
theorem realFourierSineSeries1_eq_foxWright {Θ : ℕ → ℝ} {η b c y : ℝ}
    (hy : 0 < y) (hyb : y < b) (hc : 0 < c) (hη : -1 < η)
    (hΘ : Summable fun k : ℕ ↦ |Θ k| / ((k.factorial : ℝ) * (b + (k : ℝ) * c) ^ (η + 1))) :
    realFourierSineSeries1 Θ η b c y =
      (y / Real.sqrt 2) *
        ∑' k : ℕ, (Θ k / (k.factorial : ℝ)) * (1 / (b + (k : ℝ) * c) ^ (η + 1)) *
          Real.genWright 1 1 ![η + 1] ![2] ![3 / 2] ![1]
            (-y ^ 2 / (4 * (b + (k : ℝ) * c) ^ 2)) := by
  have hb : 0 < b := hy.trans hyb
  apply Complex.ofReal_injective
  have hlhs : (realFourierSineSeries1 Θ η b c y : ℂ) =
      fourierSineSeries1 (fun k ↦ (Θ k : ℂ)) (η : ℂ) (b : ℂ) (c : ℂ) y := by
    rw [realFourierSineSeries1, fourierSineSeries1_def, Complex.ofReal_mul, Complex.ofReal_tsum]
    congr 1; refine tsum_congr fun k ↦ ?_
    rw [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_natCast,
      ofReal_realFourierSineTransform, fourierSineTransform_def, fourierSineTransform_def]
    congr 1; refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
    rw [Complex.ofReal_mul, Complex.ofReal_cpow hx.le, Complex.ofReal_exp]
    push_cast; rfl
  rw [hlhs, fourierSineSeries1_eq_foxWright hy (by simpa using hyb) (by simpa using hc)
    (by simpa using hη) (by simpa using hΘ), Complex.ofReal_mul, Complex.ofReal_div,
    Complex.ofReal_tsum]
  congr 1; refine tsum_congr fun k ↦ ?_
  rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_natCast,
    Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_cpow (by positivity),
    ← foxWright_one_one_ofReal]
  push_cast; rfl

end FourierSeries1

/-! ### Part 3: Fox--Wright Fourier Transforms $\mathbf{F}_{C,S}^{(2)}$ and
$\mathbf{F}_{C,S}^{(3)}$ -/

section FourierFoxWrightAndHypergeometric

/-- Second Fourier cosine transform
$\mathbf{F}_C^{(2)}(\eta, b, c, y) = \sqrt{\frac{2}{\pi}} \int_0^\infty x^{\eta - 1} e^{-b x}
{}_r\Psi_s[(\alpha_j, A_j)_{1,r}; (\beta_j, B_j)_{1,s} \mid e^{-c x}] \cos(x y)\,dx$. -/
def fourierCosineFoxWright2 {r s : ℕ} (α : Fin r → ℂ) (A : Fin r → ℝ)
    (β : Fin s → ℂ) (B : Fin s → ℝ) (η b c : ℂ) (y : ℝ) : ℂ :=
  (Real.sqrt (2 / Real.pi) : ℂ) *
    fourierCosineTransform (fun x : ℝ ↦ (x : ℂ) ^ (η - 1) * Complex.exp (-b * (x : ℂ)) *
      Complex.genWright r s α A β B (Complex.exp (-c * (x : ℂ)))) y

/-- Definitional unfolding of `Papers.arxiv_2205_03161.fourierCosineFoxWright2`. -/
theorem fourierCosineFoxWright2_def {r s : ℕ} (α : Fin r → ℂ) (A : Fin r → ℝ)
    (β : Fin s → ℂ) (B : Fin s → ℝ) (η b c : ℂ) (y : ℝ) :
    fourierCosineFoxWright2 α A β B η b c y =
      (Real.sqrt (2 / Real.pi) : ℂ) *
        fourierCosineTransform (fun x : ℝ ↦ (x : ℂ) ^ (η - 1) * Complex.exp (-b * (x : ℂ)) *
          Complex.genWright r s α A β B (Complex.exp (-c * (x : ℂ)))) y := by rfl

/-- Second Fourier sine transform
$\mathbf{F}_S^{(2)}(\eta, b, c, y) = \sqrt{\frac{2}{\pi}} \int_0^\infty x^{\eta - 1} e^{-b x}
{}_r\Psi_s[(\alpha_j, A_j)_{1,r}; (\beta_j, B_j)_{1,s} \mid e^{-c x}] \sin(x y)\,dx$. -/
def fourierSineFoxWright2 {r s : ℕ} (α : Fin r → ℂ) (A : Fin r → ℝ)
    (β : Fin s → ℂ) (B : Fin s → ℝ) (η b c : ℂ) (y : ℝ) : ℂ :=
  (Real.sqrt (2 / Real.pi) : ℂ) *
    fourierSineTransform (fun x : ℝ ↦ (x : ℂ) ^ (η - 1) * Complex.exp (-b * (x : ℂ)) *
      Complex.genWright r s α A β B (Complex.exp (-c * (x : ℂ)))) y

/-- Definitional unfolding of `Papers.arxiv_2205_03161.fourierSineFoxWright2`. -/
theorem fourierSineFoxWright2_def {r s : ℕ} (α : Fin r → ℂ) (A : Fin r → ℝ)
    (β : Fin s → ℂ) (B : Fin s → ℝ) (η b c : ℂ) (y : ℝ) :
    fourierSineFoxWright2 α A β B η b c y =
      (Real.sqrt (2 / Real.pi) : ℂ) *
        fourierSineTransform (fun x : ℝ ↦ (x : ℂ) ^ (η - 1) * Complex.exp (-b * (x : ℂ)) *
          Complex.genWright r s α A β B (Complex.exp (-c * (x : ℂ)))) y := by rfl

/-- Bridge identifying $F_3(\eta - 1, 1, b, c, -1/2, y)$ with $\mathbf{F}_C^{(2)}(\eta, b, c, y)$
for $y > 0$. -/
theorem besselFoxWrightIntegral3_neg_one_half_eq_fourierCosineFoxWright2 {r s : ℕ}
    (α : Fin r → ℂ) (A : Fin r → ℝ) (β : Fin s → ℂ) (B : Fin s → ℝ)
    (η b c : ℂ) {y : ℝ} (hy : 0 < y) :
    besselFoxWrightIntegral3 α A β B (η - 1) 1 b c (-1 / 2) y =
      fourierCosineFoxWright2 α A β B η b c y := by
  rw [besselFoxWrightIntegral3_def, fourierCosineFoxWright2, fourierCosineTransform_def,
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
  rw [Complex.ofReal_one, Complex.cpow_one, mul_assoc (_ * _ * _),
    sqrt_mul_besselJ_neg_one_half hx hy, mul_comm y x, Complex.ofReal_cos]; ring

/-- Bridge identifying $F_3(\eta - 1, 1, b, c, 1/2, y)$ with $\mathbf{F}_S^{(2)}(\eta, b, c, y)$
for $y > 0$. -/
theorem besselFoxWrightIntegral3_one_half_eq_fourierSineFoxWright2 {r s : ℕ}
    (α : Fin r → ℂ) (A : Fin r → ℝ) (β : Fin s → ℂ) (B : Fin s → ℝ)
    (η b c : ℂ) {y : ℝ} (hy : 0 < y) :
    besselFoxWrightIntegral3 α A β B (η - 1) 1 b c (1 / 2) y =
      fourierSineFoxWright2 α A β B η b c y := by
  rw [besselFoxWrightIntegral3_def, fourierSineFoxWright2, fourierSineTransform_def,
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
  rw [Complex.ofReal_one, Complex.cpow_one, mul_assoc (_ * _ * _),
    sqrt_mul_besselJ_one_half hx hy, mul_comm y x, Complex.ofReal_sin]; ring

/-- **Equation `(4.3)`**: for $0 < y < \mathrm{Re}(b)$, $\mathrm{Re}(c) > 0$,
$\mathrm{Re}(\eta) > 0$, and admissible Fox--Wright parameters $(\alpha_j, A_j), (\beta_j, B_j)$,
$$\mathbf{F}_C^{(2)}(\eta, b, c, y) = \sqrt{2} \sum_{k=0}^\infty
  \frac{\prod_{j=1}^r \Gamma(\alpha_j + k A_j)}{k! \prod_{j=1}^s \Gamma(\beta_j + k B_j)}
  \frac{1}{(b + c k)^\eta} \,{}_1\Psi_1\left[\begin{array}{c}(\eta, 2)\\(1/2, 1)\end{array}
  \middle|-\frac{y^2}{4(b + c k)^2}\right].$$ -/
theorem fourierCosineFoxWright2_eq_foxWright {r s : ℕ} (α : Fin r → ℂ) {A : Fin r → ℝ}
    (β : Fin s → ℂ) {B : Fin s → ℝ} (hA : ∀ i, 0 ≤ A i) (hB : ∀ j, 0 ≤ B j)
    {η b c : ℂ} {y : ℝ} (hy : 0 < y) (hyb : y < b.re) (hc : 0 < c.re) (hη : 0 < η.re)
    (hconv : -1 < Complex.genWrightDelta A B ∨
      (Complex.genWrightDelta A B = -1 ∧ 1 < Complex.genWrightRadius A B) ∨
      (Complex.genWrightDelta A B = -1 ∧ 1 ≤ Complex.genWrightRadius A B ∧
        (∀ i, 0 < A i) ∧ (∀ j, 0 < B j) ∧
        1 / 2 < (Complex.genWrightExcess α β + η).re)) :
    fourierCosineFoxWright2 α A β B η b c y =
      (Real.sqrt 2 : ℂ) *
        ∑' k : ℕ, (((∏ i, Complex.Gamma (α i + (k : ℂ) * (A i : ℂ))) /
            ((k.factorial : ℂ) * ∏ j, Complex.Gamma (β j + (k : ℂ) * (B j : ℂ)))) *
          (1 / (b + (k : ℂ) * c) ^ η) *
          Complex.genWright 1 1 ![η] ![2] ![1 / 2] ![1]
            (-((y : ℂ) ^ 2) / (4 * (b + (k : ℂ) * c) ^ 2))) := by
  have hμν : -3 / 2 < (η - 1 + (-1 / 2 : ℂ)).re := by
    simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.neg_re,
      Complex.div_ofNat_re]; linarith
  have hsig := foxWrightSigma_sub_one_one_neg_one_half η
  obtain ⟨_, _, heval⟩ := besselFoxWrightIntegral3_eq_tsum_cpow_one α β hA hB hy hyb hc hμν
    (by simpa only [hsig] using hconv)
  simp_rw [hsig, show (-1 / 2 : ℂ) + 1 = 1 / 2 by norm_num, prefactor_neg_one_half,
    cpow_neg_eq_one_div] at heval
  rw [← besselFoxWrightIntegral3_neg_one_half_eq_fourierCosineFoxWright2 α A β B η b c hy, heval]
  congr 1; exact tsum_congr fun _ ↦ by rw [div_div, mul_comm (∏ j, _)]

/-- **Equation `(4.4)`**: for $0 < y < \mathrm{Re}(b)$, $\mathrm{Re}(c) > 0$,
$\mathrm{Re}(\eta) > -1$, and admissible Fox--Wright parameters $(\alpha_j, A_j), (\beta_j, B_j)$,
$$\mathbf{F}_S^{(2)}(\eta, b, c, y) = \frac{y}{\sqrt{2}} \sum_{k=0}^\infty
  \frac{\prod_{j=1}^r \Gamma(\alpha_j + k A_j)}{k! \prod_{j=1}^s \Gamma(\beta_j + k B_j)}
  \frac{1}{(b + c k)^{\eta + 1}} \,{}_1\Psi_1\left[\begin{array}{c}(\eta + 1, 2)\\(3/2, 1)
  \end{array}\middle|-\frac{y^2}{4(b + c k)^2}\right].$$ -/
theorem fourierSineFoxWright2_eq_foxWright {r s : ℕ} (α : Fin r → ℂ) {A : Fin r → ℝ}
    (β : Fin s → ℂ) {B : Fin s → ℝ} (hA : ∀ i, 0 ≤ A i) (hB : ∀ j, 0 ≤ B j)
    {η b c : ℂ} {y : ℝ} (hy : 0 < y) (hyb : y < b.re) (hc : 0 < c.re) (hη : -1 < η.re)
    (hconv : -1 < Complex.genWrightDelta A B ∨
      (Complex.genWrightDelta A B = -1 ∧ 1 < Complex.genWrightRadius A B) ∨
      (Complex.genWrightDelta A B = -1 ∧ 1 ≤ Complex.genWrightRadius A B ∧
        (∀ i, 0 < A i) ∧ (∀ j, 0 < B j) ∧
        1 / 2 < (Complex.genWrightExcess α β + (η + 1)).re)) :
    fourierSineFoxWright2 α A β B η b c y =
      ((y : ℂ) / (Real.sqrt 2 : ℂ)) *
        ∑' k : ℕ, (((∏ i, Complex.Gamma (α i + (k : ℂ) * (A i : ℂ))) /
            ((k.factorial : ℂ) * ∏ j, Complex.Gamma (β j + (k : ℂ) * (B j : ℂ)))) *
          (1 / (b + (k : ℂ) * c) ^ (η + 1)) *
          Complex.genWright 1 1 ![η + 1] ![2] ![3 / 2] ![1]
            (-((y : ℂ) ^ 2) / (4 * (b + (k : ℂ) * c) ^ 2))) := by
  have hμν : -3 / 2 < (η - 1 + (1 / 2 : ℂ)).re := by
    simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.div_ofNat_re]; linarith
  have hsig := foxWrightSigma_sub_one_one_one_half η
  obtain ⟨_, _, heval⟩ := besselFoxWrightIntegral3_eq_tsum_cpow_one α β hA hB hy hyb hc hμν
    (by simpa only [hsig] using hconv)
  simp_rw [hsig, show (1 / 2 : ℂ) + 1 = 3 / 2 by norm_num, prefactor_one_half,
    cpow_neg_eq_one_div] at heval
  rw [← besselFoxWrightIntegral3_one_half_eq_fourierSineFoxWright2 α A β B η b c hy, heval]
  congr 1; exact tsum_congr fun _ ↦ by rw [div_div, mul_comm (∏ j, _)]

/-- Third Fourier cosine transform
$\mathbf{F}_C^{(3)}(\eta, b, c, y) = \sqrt{\frac{2}{\pi}} \int_0^\infty x^{\eta - 1} e^{-b x}
{}_r F_s(\alpha_1, \ldots, \alpha_r; \beta_1, \ldots, \beta_s; e^{-c x}) \cos(x y)\,dx$. -/
def fourierCosineHypergeometric3 {r s : ℕ} (α : Fin r → ℂ) (β : Fin s → ℂ)
    (η b c : ℂ) (y : ℝ) : ℂ :=
  (Real.sqrt (2 / Real.pi) : ℂ) *
    fourierCosineTransform (fun x : ℝ ↦ (x : ℂ) ^ (η - 1) * Complex.exp (-b * (x : ℂ)) *
      Hypergeometric.generalized α β (Complex.exp (-c * (x : ℂ)))) y

/-- Definitional unfolding of `Papers.arxiv_2205_03161.fourierCosineHypergeometric3`. -/
theorem fourierCosineHypergeometric3_def {r s : ℕ} (α : Fin r → ℂ) (β : Fin s → ℂ)
    (η b c : ℂ) (y : ℝ) :
    fourierCosineHypergeometric3 α β η b c y =
      (Real.sqrt (2 / Real.pi) : ℂ) *
        fourierCosineTransform (fun x : ℝ ↦ (x : ℂ) ^ (η - 1) * Complex.exp (-b * (x : ℂ)) *
          Hypergeometric.generalized α β (Complex.exp (-c * (x : ℂ)))) y := by rfl

/-- Third Fourier sine transform
$\mathbf{F}_S^{(3)}(\eta, b, c, y) = \sqrt{\frac{2}{\pi}} \int_0^\infty x^{\eta - 1} e^{-b x}
{}_r F_s(\alpha_1, \ldots, \alpha_r; \beta_1, \ldots, \beta_s; e^{-c x}) \sin(x y)\,dx$. -/
def fourierSineHypergeometric3 {r s : ℕ} (α : Fin r → ℂ) (β : Fin s → ℂ)
    (η b c : ℂ) (y : ℝ) : ℂ :=
  (Real.sqrt (2 / Real.pi) : ℂ) *
    fourierSineTransform (fun x : ℝ ↦ (x : ℂ) ^ (η - 1) * Complex.exp (-b * (x : ℂ)) *
      Hypergeometric.generalized α β (Complex.exp (-c * (x : ℂ)))) y

/-- Definitional unfolding of `Papers.arxiv_2205_03161.fourierSineHypergeometric3`. -/
theorem fourierSineHypergeometric3_def {r s : ℕ} (α : Fin r → ℂ) (β : Fin s → ℂ)
    (η b c : ℂ) (y : ℝ) :
    fourierSineHypergeometric3 α β η b c y =
      (Real.sqrt (2 / Real.pi) : ℂ) *
        fourierSineTransform (fun x : ℝ ↦ (x : ℂ) ^ (η - 1) * Complex.exp (-b * (x : ℂ)) *
          Hypergeometric.generalized α β (Complex.exp (-c * (x : ℂ)))) y := by rfl

/-- Bridge identifying $F_4(\eta - 1, 1, b, c, -1/2, y)$ with $\mathbf{F}_C^{(3)}(\eta, b, c, y)$
for $y > 0$. -/
theorem besselFoxWrightIntegral4_neg_one_half_eq_fourierCosineHypergeometric3 {r s : ℕ}
    (α : Fin r → ℂ) (β : Fin s → ℂ) (η b c : ℂ) {y : ℝ} (hy : 0 < y) :
    besselFoxWrightIntegral4 α β (η - 1) 1 b c (-1 / 2) y =
      fourierCosineHypergeometric3 α β η b c y := by
  rw [besselFoxWrightIntegral4_def, fourierCosineHypergeometric3, fourierCosineTransform_def,
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
  rw [Complex.ofReal_one, Complex.cpow_one, mul_assoc (_ * _ * _),
    sqrt_mul_besselJ_neg_one_half hx hy, mul_comm y x, Complex.ofReal_cos]; ring

/-- Bridge identifying $F_4(\eta - 1, 1, b, c, 1/2, y)$ with $\mathbf{F}_S^{(3)}(\eta, b, c, y)$
for $y > 0$. -/
theorem besselFoxWrightIntegral4_one_half_eq_fourierSineHypergeometric3 {r s : ℕ}
    (α : Fin r → ℂ) (β : Fin s → ℂ) (η b c : ℂ) {y : ℝ} (hy : 0 < y) :
    besselFoxWrightIntegral4 α β (η - 1) 1 b c (1 / 2) y =
      fourierSineHypergeometric3 α β η b c y := by
  rw [besselFoxWrightIntegral4_def, fourierSineHypergeometric3, fourierSineTransform_def,
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
  rw [Complex.ofReal_one, Complex.cpow_one, mul_assoc (_ * _ * _),
    sqrt_mul_besselJ_one_half hx hy, mul_comm y x, Complex.ofReal_sin]; ring

/-- **Equation `(4.5)`**: for $0 < y < \mathrm{Re}(b)$, $\mathrm{Re}(c) > 0$,
$\mathrm{Re}(\eta) > 0$, and $r \le s$ (or $r = s + 1$ with
$\mathrm{Re}(\sum \beta_j - \sum \alpha_i + \eta) > 0$),
$$\mathbf{F}_C^{(3)}(\eta, b, c, y) = \sqrt{2} \sum_{k=0}^\infty
  \frac{\prod_{j=1}^r (\alpha_j)_k}{k! \prod_{j=1}^s (\beta_j)_k}
  \frac{1}{(b + c k)^\eta} \,{}_1\Psi_1\left[\begin{array}{c}(\eta, 2)\\(1/2, 1)\end{array}
  \middle|-\frac{y^2}{4(b + c k)^2}\right].$$ -/
theorem fourierCosineHypergeometric3_eq_foxWright {r s : ℕ} (α : Fin r → ℂ)
    {β : Fin s → ℂ} (hβ : ∀ j (m : ℕ), β j ≠ -(m : ℂ)) {η b c : ℂ} {y : ℝ}
    (hy : 0 < y) (hyb : y < b.re) (hc : 0 < c.re) (hη : 0 < η.re)
    (hconv : r ≤ s ∨ (r = s + 1 ∧ 0 < ((∑ j, β j) - (∑ i, α i) + η).re)) :
    fourierCosineHypergeometric3 α β η b c y =
      (Real.sqrt 2 : ℂ) *
        ∑' k : ℕ, (((∏ i, (ascPochhammer ℂ k).eval (α i)) /
            ((k.factorial : ℂ) * ∏ j, (ascPochhammer ℂ k).eval (β j))) *
          (1 / (b + (k : ℂ) * c) ^ η) *
          Complex.genWright 1 1 ![η] ![2] ![1 / 2] ![1]
            (-((y : ℂ) ^ 2) / (4 * (b + (k : ℂ) * c) ^ 2))) := by
  have hμν : -3 / 2 < (η - 1 + (-1 / 2 : ℂ)).re := by
    simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.neg_re,
      Complex.div_ofNat_re]; linarith
  have hsig := foxWrightSigma_sub_one_one_neg_one_half η
  obtain ⟨_, _, heval⟩ := besselFoxWrightIntegral4_eq_tsum_cpow_one α hβ hy hyb hc hμν
    (by simpa only [hsig] using hconv)
  simp_rw [hsig, show (-1 / 2 : ℂ) + 1 = 1 / 2 by norm_num, prefactor_neg_one_half,
    cpow_neg_eq_one_div] at heval
  rw [← besselFoxWrightIntegral4_neg_one_half_eq_fourierCosineHypergeometric3 α β η b c hy, heval]
  congr 1; exact tsum_congr fun _ ↦ by rw [div_div, mul_comm (∏ j, _)]

/-- **Equation `(4.6)`**: for $0 < y < \mathrm{Re}(b)$, $\mathrm{Re}(c) > 0$,
$\mathrm{Re}(\eta) > -1$, and $r \le s$ (or $r = s + 1$ with
$\mathrm{Re}(\sum \beta_j - \sum \alpha_i + \eta + 1) > 0$),
$$\mathbf{F}_S^{(3)}(\eta, b, c, y) = \frac{y}{\sqrt{2}} \sum_{k=0}^\infty
  \frac{\prod_{j=1}^r (\alpha_j)_k}{k! \prod_{j=1}^s (\beta_j)_k}
  \frac{1}{(b + c k)^{\eta + 1}} \,{}_1\Psi_1\left[\begin{array}{c}(\eta + 1, 2)\\(3/2, 1)
  \end{array}\middle|-\frac{y^2}{4(b + c k)^2}\right].$$ -/
theorem fourierSineHypergeometric3_eq_foxWright {r s : ℕ} (α : Fin r → ℂ)
    {β : Fin s → ℂ} (hβ : ∀ j (m : ℕ), β j ≠ -(m : ℂ)) {η b c : ℂ} {y : ℝ}
    (hy : 0 < y) (hyb : y < b.re) (hc : 0 < c.re) (hη : -1 < η.re)
    (hconv : r ≤ s ∨ (r = s + 1 ∧ 0 < ((∑ j, β j) - (∑ i, α i) + (η + 1)).re)) :
    fourierSineHypergeometric3 α β η b c y =
      ((y : ℂ) / (Real.sqrt 2 : ℂ)) *
        ∑' k : ℕ, (((∏ i, (ascPochhammer ℂ k).eval (α i)) /
            ((k.factorial : ℂ) * ∏ j, (ascPochhammer ℂ k).eval (β j))) *
          (1 / (b + (k : ℂ) * c) ^ (η + 1)) *
          Complex.genWright 1 1 ![η + 1] ![2] ![3 / 2] ![1]
            (-((y : ℂ) ^ 2) / (4 * (b + (k : ℂ) * c) ^ 2))) := by
  have hμν : -3 / 2 < (η - 1 + (1 / 2 : ℂ)).re := by
    simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.div_ofNat_re]; linarith
  have hsig := foxWrightSigma_sub_one_one_one_half η
  obtain ⟨_, _, heval⟩ := besselFoxWrightIntegral4_eq_tsum_cpow_one α hβ hy hyb hc hμν
    (by simpa only [hsig] using hconv)
  simp_rw [hsig, show (1 / 2 : ℂ) + 1 = 3 / 2 by norm_num, prefactor_one_half,
    cpow_neg_eq_one_div] at heval
  rw [← besselFoxWrightIntegral4_one_half_eq_fourierSineHypergeometric3 α β η b c hy, heval]
  congr 1; exact tsum_congr fun _ ↦ by rw [div_div, mul_comm (∏ j, _)]

end FourierFoxWrightAndHypergeometric

/-! ### Part 4: Counterexamples to the Printed $y / \sqrt{\pi}$ Prefactor in `(4.2)`, `(4.4)`,
`(4.6)` -/

section PrefactorCounterexamples

private lemma foxWright_three_halves_pos_of_Ico {w : ℝ} (hw0 : -1 / 16 ≤ w) (hw1 : w < 0) :
    0 < Real.genWright 1 1 ![3 / 2] ![2] ![3 / 2] ![1] w := by
  rw [← Complex.ofReal_re (Real.genWright 1 1 ![3 / 2] ![2] ![3 / 2] ![1] w),
    Complex.ofReal_genWright 1 1, Complex.genWright_eq_tsum_genWrightTerm]
  let a : ℕ → ℝ := fun ℓ ↦
    (Real.Gamma (3 / 2 + (ℓ : ℝ) * 2) / (Real.Gamma (3 / 2 + (ℓ : ℝ)) * (ℓ.factorial : ℝ))) *
      |w| ^ ℓ
  have habs : 0 < |w| := abs_pos.mpr hw1.ne
  have habs_le : |w| ≤ 1 / 16 := by rw [abs_of_neg hw1]; linarith
  have ha_pos : ∀ ℓ : ℕ, 0 < a ℓ := fun ℓ ↦ by
    dsimp [a]
    have hg1 : 0 < Real.Gamma (3 / 2 + (ℓ : ℝ) * 2) := Real.Gamma_pos_of_pos (by positivity)
    have hg2 : 0 < Real.Gamma (3 / 2 + (ℓ : ℝ)) := Real.Gamma_pos_of_pos (by positivity)
    positivity
  have ha_step : ∀ ℓ : ℕ, a (ℓ + 1) ≤ (1 / 4) * a ℓ := fun ℓ ↦ by
    dsimp [a]
    have hx1 : 3 / 2 + ((ℓ + 1 : ℕ) : ℝ) * 2 = (3 / 2 + (ℓ : ℝ) * 2 + 1) + 1 := by
      push_cast; ring
    have hx2 : 3 / 2 + ((ℓ + 1 : ℕ) : ℝ) = (3 / 2 + (ℓ : ℝ)) + 1 := by push_cast; ring
    have hg1 : 0 < Real.Gamma (3 / 2 + (ℓ : ℝ) * 2) := Real.Gamma_pos_of_pos (by positivity)
    have hg2 : 0 < Real.Gamma (3 / 2 + (ℓ : ℝ)) := Real.Gamma_pos_of_pos (by positivity)
    rw [hx1, Real.Gamma_add_one (by positivity), Real.Gamma_add_one (by positivity),
      hx2, Real.Gamma_add_one (by positivity), Nat.factorial_succ, Nat.cast_mul,
      Nat.cast_add, Nat.cast_one, pow_succ']
    have hq : (3 / 2 + (ℓ : ℝ) * 2 + 1) * (3 / 2 + (ℓ : ℝ) * 2) ≤
        4 * ((3 / 2 + (ℓ : ℝ)) * ((ℓ : ℝ) + 1)) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) ℓ]
    have hdiv : ((3 / 2 + (ℓ : ℝ) * 2 + 1) * (3 / 2 + (ℓ : ℝ) * 2)) /
        ((3 / 2 + (ℓ : ℝ)) * ((ℓ : ℝ) + 1)) * |w| ≤ 1 / 4 := by
      calc ((3 / 2 + (ℓ : ℝ) * 2 + 1) * (3 / 2 + (ℓ : ℝ) * 2)) /
            ((3 / 2 + (ℓ : ℝ)) * ((ℓ : ℝ) + 1)) * |w|
          ≤ 4 * (1 / 16) := mul_le_mul ((div_le_iff₀ (by positivity)).mpr hq) habs_le
            habs.le (by norm_num)
        _ = 1 / 4 := by norm_num
    have hrearr :
        (((3 / 2 + (ℓ : ℝ) * 2 + 1) * ((3 / 2 + (ℓ : ℝ) * 2) *
            Real.Gamma (3 / 2 + (ℓ : ℝ) * 2))) /
          (((3 / 2 + (ℓ : ℝ)) * Real.Gamma (3 / 2 + (ℓ : ℝ))) *
            (((ℓ : ℝ) + 1) * (ℓ.factorial : ℝ)))) * (|w| * |w| ^ ℓ) =
        (((3 / 2 + (ℓ : ℝ) * 2 + 1) * (3 / 2 + (ℓ : ℝ) * 2)) /
          ((3 / 2 + (ℓ : ℝ)) * ((ℓ : ℝ) + 1)) * |w|) *
        ((Real.Gamma (3 / 2 + (ℓ : ℝ) * 2) /
          (Real.Gamma (3 / 2 + (ℓ : ℝ)) * (ℓ.factorial : ℝ))) * |w| ^ ℓ) := by
      field_simp [hg2.ne', (Nat.cast_ne_zero.mpr ℓ.factorial_ne_zero : (ℓ.factorial : ℝ) ≠ 0)]
    rw [hrearr]
    exact mul_le_mul_of_nonneg_right hdiv (by positivity)
  have ha_le_geom : ∀ ℓ : ℕ, a ℓ ≤ a 0 * (1 / 4) ^ ℓ := fun ℓ ↦ by
    induction ℓ with
    | zero => simp
    | succ ℓ ih =>
      calc a (ℓ + 1) ≤ (1 / 4) * a ℓ := ha_step ℓ
        _ ≤ (1 / 4) * (a 0 * (1 / 4) ^ ℓ) := mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = a 0 * (1 / 4) ^ (ℓ + 1) := by rw [pow_succ']; ring
  have ha_sum : Summable a :=
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (a 0)).of_nonneg_of_le
      (fun ℓ ↦ (ha_pos ℓ).le) ha_le_geom
  have halt_sum : Summable fun ℓ : ℕ ↦ (-1 : ℝ) ^ ℓ * a ℓ :=
    (ha_sum.norm.congr fun ℓ ↦ by simp [abs_of_pos (ha_pos ℓ)]).of_abs
  have hterm : ∀ ℓ : ℕ,
      Complex.genWrightTerm (fun i : Fin 1 ↦ ((![3 / 2] i : ℝ) : ℂ)) ![2]
        (fun j : Fin 1 ↦ ((![3 / 2] j : ℝ) : ℂ)) ![1] (w : ℂ) ℓ =
      (((-1 : ℝ) ^ ℓ * a ℓ : ℝ) : ℂ) := fun ℓ ↦ by
    rw [Complex.genWrightTerm_def, Fin.prod_univ_one, Fin.prod_univ_one]
    simp only [Matrix.cons_val_zero, Complex.ofReal_one, one_mul, a]
    have hw_pow : w ^ ℓ = (-1 : ℝ) ^ ℓ * |w| ^ ℓ := by
      rw [← mul_pow]; congr 1; rw [abs_of_neg hw1]; ring
    have hg1 : ((3 / 2 : ℝ) : ℂ) + ((2 : ℝ) : ℂ) * (ℓ : ℂ) =
        ((3 / 2 + (ℓ : ℝ) * 2 : ℝ) : ℂ) := by push_cast; ring
    have hg2 : ((3 / 2 : ℝ) : ℂ) + (ℓ : ℂ) = ((3 / 2 + (ℓ : ℝ) : ℝ) : ℂ) := by push_cast; rfl
    rw [hg1, hg2, Complex.Gamma_ofReal, Complex.Gamma_ofReal, ← Complex.ofReal_pow, hw_pow]
    push_cast; ring
  simp_rw [hterm, ← Complex.ofReal_tsum, Complex.ofReal_re]
  have ha0 : a 0 = 1 := by
    dsimp [a]; simp only [Nat.cast_zero, zero_mul, add_zero, Nat.cast_one, mul_one, pow_zero]
    rw [div_self (Real.Gamma_pos_of_pos (by norm_num)).ne']
  have ha1 : a 1 ≤ 5 / 32 := by
    dsimp [a]; simp only [Nat.cast_one, one_mul, mul_one, pow_one]
    have hx1 : (3 / 2 : ℝ) + 2 = (3 / 2 + 1) + 1 := by ring
    have hg : 0 < Real.Gamma (3 / 2) := Real.Gamma_pos_of_pos (by norm_num)
    have hr : ((3 / 2 : ℝ) + 1) * ((3 / 2) * Real.Gamma (3 / 2)) /
        ((3 / 2) * Real.Gamma (3 / 2)) = 5 / 2 := by field_simp [hg.ne']; ring
    rw [hx1, Real.Gamma_add_one (by norm_num), Real.Gamma_add_one (by norm_num), hr]
    linarith
  have hpart : ∀ N : ℕ, 27 / 32 ≤ ∑ ℓ ∈ Finset.range (2 * N + 2), (-1 : ℝ) ^ ℓ * a ℓ := fun N ↦ by
    induction N with
    | zero =>
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      simp only [pow_zero, one_mul, pow_one, neg_one_mul]
      linarith
    | succ N ih =>
      rw [show 2 * (N + 1) + 2 = (2 * N + 2) + 1 + 1 by ring,
        Finset.sum_range_succ, Finset.sum_range_succ]
      have hev : (-1 : ℝ) ^ (2 * N + 2) = 1 := Even.neg_one_pow ⟨N + 1, by ring⟩
      have hodd : (-1 : ℝ) ^ (2 * N + 2 + 1) = -1 := by rw [pow_succ, hev]; ring
      have hdec : a (2 * N + 2 + 1) ≤ a (2 * N + 2) :=
        (ha_step (2 * N + 2)).trans (by linarith [ha_pos (2 * N + 2)])
      rw [hev, hodd]; linarith
  have htend : Tendsto (fun N : ℕ ↦ ∑ ℓ ∈ Finset.range (2 * N + 2), (-1 : ℝ) ^ ℓ * a ℓ)
      atTop (𝓝 (∑' ℓ : ℕ, (-1 : ℝ) ^ ℓ * a ℓ)) :=
    halt_sum.hasSum.tendsto_sum_nat.comp
      (tendsto_atTop_mono (fun N : ℕ ↦ show N ≤ 2 * N + 2 by omega) tendsto_natCast_atTop_atTop)
  exact lt_of_lt_of_le (by norm_num) (ge_of_tendsto' htend hpart)

private lemma one_div_sqrt_two_ne_sqrt_pi :
    (1 : ℂ) / (Real.sqrt 2 : ℂ) ≠ (1 : ℂ) / (Real.sqrt Real.pi : ℂ) := by
  intro h
  have h1 : (1 : ℝ) / Real.sqrt 2 = 1 / Real.sqrt Real.pi := by
    apply Complex.ofReal_injective; push_cast; exact h
  have hsq : Real.sqrt 2 = Real.sqrt Real.pi := by
    have h2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
    have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    field_simp [h2.ne', hpi.ne'] at h1
    exact h1.symm
  have h2pi : (2 : ℝ) = Real.pi := by
    calc (2 : ℝ) = Real.sqrt 2 ^ 2 := (Real.sq_sqrt zero_le_two).symm
      _ = Real.sqrt Real.pi ^ 2 := by rw [hsq]
      _ = Real.pi := Real.sq_sqrt Real.pi_pos.le
  have hsin1_lt : Real.sin 1 < 1 := Real.sin_lt zero_lt_one
  have hsin1_eq : Real.sin 1 = 1 := by
    have h1_eq : (1 : ℝ) = Real.pi / 2 := by linarith
    conv_lhs => rw [h1_eq]
    exact Real.sin_pi_div_two
  linarith

/-- Counterexample for `(4.2)`: at $\Theta_0 = 1$ ($\Theta_k = 0$ for $k \ge 1$),
$\eta = 1/2 > 0$, $b = 2$, $c = 1 > 0$, and $y = 1 \in (0, b)$, $\mathbf{F}_S^{(1)}(1/2, 2, 1, 1)$
equals $(1 / \sqrt{2})\,2^{-3/2}\,{}_1\Psi_1[(3/2, 2); (3/2, 1) \mid -1/16] > 0$, which is strictly
unequal to the preprint's printed $y / \sqrt{\pi}$ prefactor. -/
theorem counterexample_fourierSineSeries1_sqrt_pi :
    let Θ : ℕ → ℂ := fun k ↦ if k = 0 then 1 else 0
    let η : ℂ := 1 / 2; let b : ℂ := 2; let c : ℂ := 1; let y : ℝ := 1
    0 < y ∧ y < b.re ∧ 0 < c.re ∧ 0 < η.re ∧
      fourierSineSeries1 Θ η b c y ≠
        ((y : ℂ) / (Real.sqrt Real.pi : ℂ)) *
          ∑' k : ℕ, (Θ k / (k.factorial : ℂ)) * (1 / (b + (k : ℂ) * c) ^ (η + 1)) *
            Complex.genWright 1 1 ![η + 1] ![2] ![3 / 2] ![1]
              (-((y : ℂ) ^ 2) / (4 * (b + (k : ℂ) * c) ^ 2)) := by
  dsimp only
  refine ⟨zero_lt_one, by norm_num, by norm_num, by norm_num, fun heq ↦ ?_⟩
  have htrue := fourierSineSeries1_eq_foxWright (Θ := fun k ↦ if k = 0 then 1 else 0)
    (η := 1 / 2) (b := 2) (c := 1) (y := 1) zero_lt_one (by norm_num) (by norm_num) (by norm_num)
    (summable_of_ne_finset_zero (s := {0}) fun k hk ↦ by simp [Finset.mem_singleton.not.mp hk])
  rw [htrue, tsum_eq_single 0 (fun k hk ↦ by simp [hk])] at heq
  simp only [↓reduceIte, Nat.factorial_zero, Nat.cast_one, div_one, one_mul, Nat.cast_zero,
    zero_mul, add_zero] at heq
  have h12 : (1 / 2 : ℂ) + 1 = ((3 / 2 : ℝ) : ℂ) := by norm_num
  have h32 : (3 / 2 : ℂ) = ((3 / 2 : ℝ) : ℂ) := by norm_num
  have hw_cast : (-((1 : ℝ) : ℂ) ^ 2 / (4 * (2 : ℂ) ^ 2)) = ((-1 / 16 : ℝ) : ℂ) := by
    push_cast; norm_num
  rw [h12, h32, hw_cast, foxWright_one_one_ofReal] at heq
  have hfw_ne : (Real.genWright 1 1 ![3 / 2] ![2] ![3 / 2] ![1] (-1 / 16) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (foxWright_three_halves_pos_of_Ico (by norm_num) (by norm_num)).ne'
  have h2pow_ne : (2 : ℂ) ^ ((3 / 2 : ℝ) : ℂ) ≠ 0 := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_cpow zero_le_two]
    exact Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos zero_lt_two _).ne'
  have hpref_eq : ((1 : ℝ) : ℂ) / (Real.sqrt 2 : ℂ) = ((1 : ℝ) : ℂ) / (Real.sqrt Real.pi : ℂ) := by
    have hmul : ((1 : ℝ) : ℂ) / (Real.sqrt 2 : ℂ) * (1 / (2 : ℂ) ^ ((3 / 2 : ℝ) : ℂ)) =
        ((1 : ℝ) : ℂ) / (Real.sqrt Real.pi : ℂ) * (1 / (2 : ℂ) ^ ((3 / 2 : ℝ) : ℂ)) :=
      mul_right_cancel₀ hfw_ne (by simpa only [mul_assoc] using heq)
    exact mul_right_cancel₀ (one_div_ne_zero h2pow_ne) hmul
  exact one_div_sqrt_two_ne_sqrt_pi (by simpa only [Complex.ofReal_one] using hpref_eq)

/-- Counterexample for `(4.4)`: for $r = s = 0$, $\eta = 1/2 > 0$, $b = 2$,
$c = 1 > 0$, and $y = 1 \in (0, b)$, $\mathbf{F}_S^{(2)}(1/2, 2, 1, 1)$ is strictly unequal to
the preprint's printed $y / \sqrt{\pi}$ prefactor. -/
theorem counterexample_fourierSineFoxWright2_sqrt_pi :
    let α : Fin 0 → ℂ := ![]; let A : Fin 0 → ℝ := ![]
    let β : Fin 0 → ℂ := ![]; let B : Fin 0 → ℝ := ![]
    let η : ℂ := 1 / 2; let b : ℂ := 2; let c : ℂ := 1; let y : ℝ := 1
    0 < y ∧ y < b.re ∧ 0 < c.re ∧ 0 < η.re ∧
      fourierSineFoxWright2 α A β B η b c y ≠
        ((y : ℂ) / (Real.sqrt Real.pi : ℂ)) *
          ∑' k : ℕ, (((∏ i, Complex.Gamma (α i + (k : ℂ) * (A i : ℂ))) /
              ((k.factorial : ℂ) * ∏ j, Complex.Gamma (β j + (k : ℂ) * (B j : ℂ)))) *
            (1 / (b + (k : ℂ) * c) ^ (η + 1)) *
            Complex.genWright 1 1 ![η + 1] ![2] ![3 / 2] ![1]
              (-((y : ℂ) ^ 2) / (4 * (b + (k : ℂ) * c) ^ 2))) := by
  dsimp only
  refine ⟨zero_lt_one, by norm_num, by norm_num, by norm_num, fun heq ↦ ?_⟩
  have hΔ : -1 < Complex.genWrightDelta (![] : Fin 0 → ℝ) (![] : Fin 0 → ℝ) := by
    rw [Complex.genWrightDelta_def]; norm_num
  have htrue := fourierSineFoxWright2_eq_foxWright (![] : Fin 0 → ℂ) (![] : Fin 0 → ℂ)
    (fun i ↦ Fin.elim0 i) (fun j ↦ Fin.elim0 j) (η := 1 / 2) (b := 2) (c := 1) (y := 1)
    zero_lt_one (by norm_num) (by norm_num) (by norm_num) (Or.inl hΔ)
  rw [htrue] at heq
  let S : ℝ := ∑' k : ℕ, (1 / ((k.factorial : ℝ) * (2 + (k : ℝ)) ^ (3 / 2 : ℝ))) *
    Real.genWright 1 1 ![3 / 2] ![2] ![3 / 2] ![1] (-1 / (4 * (2 + (k : ℝ)) ^ 2))
  have h12 : (1 / 2 : ℂ) + 1 = ((3 / 2 : ℝ) : ℂ) := by norm_num
  have h32 : (3 / 2 : ℂ) = ((3 / 2 : ℝ) : ℂ) := by norm_num
  have hsum_cast :
      (∑' k : ℕ, (((∏ i : Fin 0, Complex.Gamma (![] i + (k : ℂ) * ((![] i : ℝ) : ℂ))) /
          ((k.factorial : ℂ) * ∏ j : Fin 0, Complex.Gamma (![] j + (k : ℂ) * ((![] j : ℝ) : ℂ)))) *
        (1 / ((2 : ℂ) + (k : ℂ) * 1) ^ ((1 / 2 : ℂ) + 1)) *
        Complex.genWright 1 1 ![(1 / 2 : ℂ) + 1] ![2] ![3 / 2] ![1]
          (-((1 : ℝ) : ℂ) ^ 2 / (4 * ((2 : ℂ) + (k : ℂ) * 1) ^ 2)))) = (S : ℂ) := by
    rw [Complex.ofReal_tsum]; refine tsum_congr fun k ↦ ?_
    rw [Fin.prod_univ_zero, mul_one, h12, h32,
      show -((1 : ℝ) : ℂ) ^ 2 / (4 * ((2 : ℂ) + (k : ℂ) * 1) ^ 2) =
        ((-1 / (4 * (2 + (k : ℝ)) ^ 2) : ℝ) : ℂ) by push_cast; ring,
      foxWright_one_one_ofReal,
      show (2 : ℂ) + (k : ℂ) * 1 = ((2 + (k : ℝ) : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow (by positivity)]
    push_cast; ring
  rw [hsum_cast] at heq
  have hterm_pos : ∀ k : ℕ, 0 < (1 / ((k.factorial : ℝ) * (2 + (k : ℝ)) ^ (3 / 2 : ℝ))) *
      Real.genWright 1 1 ![3 / 2] ![2] ![3 / 2] ![1] (-1 / (4 * (2 + (k : ℝ)) ^ 2)) :=
    fun k ↦ by
      have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
      have hw0 : -1 / 16 ≤ -1 / (4 * (2 + (k : ℝ)) ^ 2) := by
        rw [neg_div, neg_div, neg_le_neg_iff]
        exact div_le_div_of_nonneg_left zero_le_one (by norm_num) (by nlinarith)
      have hw1 : -1 / (4 * (2 + (k : ℝ)) ^ 2) < 0 :=
        div_neg_of_neg_of_pos (by norm_num) (by positivity)
      exact mul_pos (by positivity) (foxWright_three_halves_pos_of_Ico hw0 hw1)
  have hsum_S : Summable fun k : ℕ ↦ (1 / ((k.factorial : ℝ) * (2 + (k : ℝ)) ^ (3 / 2 : ℝ))) *
      Real.genWright 1 1 ![3 / 2] ![2] ![3 / 2] ![1] (-1 / (4 * (2 + (k : ℝ)) ^ 2)) := by
    have h4 : Summable fun k : ℕ ↦
        ‖(1 / ((k.factorial : ℝ) * (2 + (k : ℝ)) ^ (3 / 2 : ℝ))) *
          Real.genWright 1 1 ![3 / 2] ![2] ![3 / 2] ![1]
            (-1 / (4 * (2 + (k : ℝ)) ^ 2))‖ := by
      have h3 := (besselFoxWrightIntegral3_eq_tsum_cpow_one (![] : Fin 0 → ℂ) (![] : Fin 0 → ℂ)
        (fun i ↦ Fin.elim0 i) (fun j ↦ Fin.elim0 j) (μ := 1 / 2 - 1) (b := 2) (c := 1)
        (ν := 1 / 2) (y := 1) zero_lt_one (by norm_num) (by norm_num) (by norm_num)
        (Or.inl hΔ)).1
      refine h3.congr fun k ↦ ?_
      dsimp only
      rw [Fin.prod_univ_zero, mul_one,
        foxWrightSigma_sub_one_one_one_half, h12,
        show -((1 : ℝ) : ℂ) ^ 2 / (4 * ((2 : ℂ) + (k : ℂ)) ^ 2) =
          ((-1 / (4 * (2 + (k : ℝ)) ^ 2) : ℝ) : ℂ) by push_cast; ring,
        foxWright_one_one_ofReal, cpow_neg_eq_one_div,
        show (2 : ℂ) + (k : ℂ) = ((2 + (k : ℝ) : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_cpow (by positivity)]
      rw [← Complex.ofReal_one, ← Complex.ofReal_natCast, ← Complex.ofReal_div,
        ← Complex.ofReal_div, ← Complex.ofReal_div, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
        Complex.norm_real]
      congr 1; ring
    exact h4.of_norm
  have hS_ne : (S : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (hsum_S.tsum_pos (fun k ↦ (hterm_pos k).le) 0 (hterm_pos 0)).ne'
  have hpref_eq := mul_right_cancel₀ hS_ne heq
  exact one_div_sqrt_two_ne_sqrt_pi (by simpa only [Complex.ofReal_one] using hpref_eq)

/-- Counterexample for `(4.6)`: for $r = s = 0$, $\eta = 1/2 > 0$, $b = 2$,
$c = 1 > 0$, and $y = 1 \in (0, b)$, $\mathbf{F}_S^{(3)}(1/2, 2, 1, 1)$ is strictly unequal to
the preprint's printed $y / \sqrt{\pi}$ prefactor. -/
theorem counterexample_fourierSineHypergeometric3_sqrt_pi :
    let α : Fin 0 → ℂ := ![]; let β : Fin 0 → ℂ := ![]
    let η : ℂ := 1 / 2; let b : ℂ := 2; let c : ℂ := 1; let y : ℝ := 1
    0 < y ∧ y < b.re ∧ 0 < c.re ∧ 0 < η.re ∧
      fourierSineHypergeometric3 α β η b c y ≠
        ((y : ℂ) / (Real.sqrt Real.pi : ℂ)) *
          ∑' k : ℕ, (((∏ i, (ascPochhammer ℂ k).eval (α i)) /
              ((k.factorial : ℂ) * ∏ j, (ascPochhammer ℂ k).eval (β j))) *
            (1 / (b + (k : ℂ) * c) ^ (η + 1)) *
            Complex.genWright 1 1 ![η + 1] ![2] ![3 / 2] ![1]
              (-((y : ℂ) ^ 2) / (4 * (b + (k : ℂ) * c) ^ 2))) := by
  dsimp only
  refine ⟨zero_lt_one, by norm_num, by norm_num, by norm_num, fun heq ↦ ?_⟩
  have hF : fourierSineHypergeometric3 (![] : Fin 0 → ℂ) (![] : Fin 0 → ℂ) (1 / 2) 2 1 1 =
      fourierSineFoxWright2 (![] : Fin 0 → ℂ) (![] : Fin 0 → ℝ)
        (![] : Fin 0 → ℂ) (![] : Fin 0 → ℝ) (1 / 2) 2 1 1 := by
    rw [fourierSineHypergeometric3_def, fourierSineFoxWright2_def,
      fourierSineTransform_def, fourierSineTransform_def]
    congr 1; refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    congr 2
    rw [Hypergeometric.generalized_def, Complex.genWright_eq_tsum_genWrightTerm]
    refine tsum_congr fun k ↦ ?_
    simp [Hypergeometric.generalizedCoeff_def, Complex.genWrightTerm_def]
  have hrhs :
      (∑' k : ℕ, (((∏ i : Fin 0, (ascPochhammer ℂ k).eval (![] i)) /
          ((k.factorial : ℂ) * ∏ j : Fin 0, (ascPochhammer ℂ k).eval (![] j))) *
        (1 / ((2 : ℂ) + (k : ℂ) * 1) ^ ((1 / 2 : ℂ) + 1)) *
        Complex.genWright 1 1 ![(1 / 2 : ℂ) + 1] ![2] ![3 / 2] ![1]
          (-((1 : ℝ) : ℂ) ^ 2 / (4 * ((2 : ℂ) + (k : ℂ) * 1) ^ 2)))) =
      (∑' k : ℕ, (((∏ i : Fin 0, Complex.Gamma (![] i + (k : ℂ) * ((![] i : ℝ) : ℂ))) /
          ((k.factorial : ℂ) * ∏ j : Fin 0, Complex.Gamma (![] j + (k : ℂ) * ((![] j : ℝ) : ℂ)))) *
        (1 / ((2 : ℂ) + (k : ℂ) * 1) ^ ((1 / 2 : ℂ) + 1)) *
        Complex.genWright 1 1 ![(1 / 2 : ℂ) + 1] ![2] ![3 / 2] ![1]
          (-((1 : ℝ) : ℂ) ^ 2 / (4 * ((2 : ℂ) + (k : ℂ) * 1) ^ 2)))) := by
    refine tsum_congr fun k ↦ ?_
    simp only [Fin.prod_univ_zero]
  rw [hF, hrhs] at heq
  exact counterexample_fourierSineFoxWright2_sqrt_pi.2.2.2.2 heq

end PrefactorCounterexamples

end Papers.arxiv_2205_03161

end
