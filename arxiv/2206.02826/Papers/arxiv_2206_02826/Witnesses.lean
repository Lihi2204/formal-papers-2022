module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thais de Lima Silva, Lucas Borges, Leandro
   Aolita, "Fourier-based quantum signal processing", arXiv:2206.02826,
   https://arxiv.org/abs/2206.02826. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_02826.AnalyticExtension
public import Papers.arxiv_2206_02826.BoundedErrorFourier
public import Papers.arxiv_2206_02826.StandardQSPApproach

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Concrete Non-Degenerate Intended-Domain Witnesses

This module provides concrete, non-degenerate joint-hypothesis witnesses for every headline
theorem formalized in `Papers.arxiv_2206_02826` (Lemma 4, Theorem 1, Theorem 2, Lemma 3,
Eq. `eq:sub_norm`, Section 3.4 analytic-extension filter + counterexample, and Lemma 5),
using a non-scalar $2 \times 2$ Hermitian Hamiltonian $H = \frac{1}{2} Z$ and non-constant
complex/real target functions.
-/

public section

namespace Papers.arxiv_2206_02826

open scoped BigOperators Matrix.Norms.L2Operator

/-- Non-scalar $2 \times 2$ Hermitian witness Hamiltonian $H = \frac{1}{2} Z =
\mathrm{diag}(1/2, -1/2)$ with $\|H\| \le 1$ and distinct eigenvalues $\pm 1/2$. -/
noncomputable def witnessHamiltonian : Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 / 2 : ℝ) : ℂ) • pauliZ

/-- The witness Hamiltonian $H = \frac{1}{2} Z$ is Hermitian. -/
theorem witnessHamiltonian_isHermitian : witnessHamiltonian.IsHermitian := by
  unfold witnessHamiltonian
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    pauliZ_isHermitian.eq]

/-- The witness Hamiltonian $H = \frac{1}{2} Z$ satisfies $\|H\| \le 1$. -/
theorem witnessHamiltonian_norm_le_one : ‖witnessHamiltonian‖ ≤ 1 := by
  have hZ : ‖pauliZ‖ ≤ 1 := by
    have hsq : ‖pauliZ‖ * ‖pauliZ‖ = 1 := by
      rw [← CStarRing.norm_star_mul_self, Matrix.star_eq_conjTranspose, pauliZ_isHermitian.eq,
        pauliZ_sq, norm_one]
    nlinarith [norm_nonneg pauliZ]
  unfold witnessHamiltonian
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
  linarith

/-- Non-constant, non-real complex Fourier coefficients $c_0 = 1/3$, $c_1 = 1/4$, $c_{-1} = i/5$
(order $d = 1$, $q = 2$). -/
noncomputable def witnessComplexCoeffs (m : ℤ) : ℂ :=
  if m = 0 then (1 / 3 : ℂ)
  else if m = 1 then (1 / 4 : ℂ)
  else if m = -1 then Complex.I / 5
  else 0

private lemma witnessComplexCoeffs_bound (x : ℝ) :
    ‖fourierSeries 1 witnessComplexCoeffs x‖ ≤ 1 := by
  rw [fourierSeries_eq]
  have hIcc : Finset.Icc (-((1 : ℕ) : ℤ)) ((1 : ℕ) : ℤ) = {-1, 0, 1} := by decide
  rw [hIcc]
  have hsum : ∑ m ∈ ({-1, 0, 1} : Finset ℤ),
      witnessComplexCoeffs m * Complex.exp (Complex.I * (m : ℂ) * (x : ℂ)) =
      (Complex.I / 5) * Complex.exp (-(Complex.I * (x : ℂ))) + (1 / 3 : ℂ) +
        (1 / 4 : ℂ) * Complex.exp (Complex.I * (x : ℂ)) := by
    simp only [witnessComplexCoeffs]
    norm_num
    ring
  rw [hsum]
  have h1 : ‖(Complex.I / 5) * Complex.exp (-(Complex.I * (x : ℂ)))‖ = 1 / 5 := by
    rw [norm_mul, norm_div, Complex.norm_I, Complex.norm_ofNat,
      show -(Complex.I * (x : ℂ)) = ((-x : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have h2 : ‖(1 / 3 : ℂ)‖ = 1 / 3 := by norm_num
  have h3 : ‖(1 / 4 : ℂ) * Complex.exp (Complex.I * (x : ℂ))‖ = 1 / 4 := by
    rw [norm_mul, mul_comm Complex.I (x : ℂ), Complex.norm_exp_ofReal_mul_I, mul_one]
    norm_num
  have htri1 := norm_add_le
    ((Complex.I / 5) * Complex.exp (-(Complex.I * (x : ℂ))) + (1 / 3 : ℂ))
    ((1 / 4 : ℂ) * Complex.exp (Complex.I * (x : ℂ)))
  have htri2 := norm_add_le
    ((Complex.I / 5) * Complex.exp (-(Complex.I * (x : ℂ)))) (1 / 3 : ℂ)
  linarith

/-- Joint non-vacuity witness for **Lemma 4** (`complementary_fourier_series`), **Theorem 1**
(`singleQubit_fourier_synthesis_altFreq`), and **Theorem 2** (`operator_fourier_synthesis`) on a
genuinely non-constant, non-real complex Fourier series and the non-scalar $2 \times 2$
Hamiltonian $H = \frac{1}{2} Z$. -/
theorem witness_main_qsp_theorems :
    (fourierSeries 1 witnessComplexCoeffs 0 ≠ fourierSeries 1 witnessComplexCoeffs Real.pi) ∧
    (∃ b : ℤ → ℂ, ∀ x : ℝ,
      su2Matrix (fourierSeries 1 witnessComplexCoeffs x) (fourierSeries 1 b x) ∈
        Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧
    (∃ Φ : Fin 3 → PulseParams, ∀ x : ℝ,
      qspSeq x 2 (altFreq 2) Φ 0 0 = fourierSeries 1 witnessComplexCoeffs x) ∧
    (∃ Φ : Fin 3 → PulseParams,
      IsPerfectBlockEncodingAt (operatorQSPUnit witnessHamiltonian 1 1 Φ) 0
        (hermitianFunc witnessHamiltonian_isHermitian
          (fun lam ↦ fourierSeries 1 witnessComplexCoeffs (lam * 1)))) := by
  have hbd : ∀ x ∈ Set.Icc (-Real.pi) Real.pi, ‖fourierSeries 1 witnessComplexCoeffs x‖ ≤ 1 :=
    fun x _ ↦ witnessComplexCoeffs_bound x
  have hne : fourierSeries 1 witnessComplexCoeffs 0 ≠
      fourierSeries 1 witnessComplexCoeffs Real.pi := by
    rw [fourierSeries_eq, fourierSeries_eq]
    have hIcc : Finset.Icc (-((1 : ℕ) : ℤ)) ((1 : ℕ) : ℤ) = {-1, 0, 1} := by decide
    rw [hIcc]
    intro heq
    have hre := congr_arg Complex.re heq
    simp only [witnessComplexCoeffs] at hre
    have hexp_pi : Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 := by
      rw [mul_comm]; exact Complex.exp_pi_mul_I
    have hexp_npi : Complex.exp (-(Complex.I * (Real.pi : ℂ))) = -1 := by
      rw [Complex.exp_neg, hexp_pi, inv_neg, inv_one]
    have h1 : Complex.I * (-1 : ℂ) * (Real.pi : ℂ) = -(Complex.I * (Real.pi : ℂ)) := by ring
    have h2 : Complex.I * (1 : ℂ) * (Real.pi : ℂ) = Complex.I * (Real.pi : ℂ) := by ring
    norm_num [h1, h2, hexp_pi, hexp_npi] at hre
  obtain ⟨b, hb⟩ := complementary_fourier_series 1 witnessComplexCoeffs hbd
  obtain ⟨Φ1, hΦ1⟩ := singleQubit_fourier_synthesis_altFreq 1 witnessComplexCoeffs hbd
  obtain ⟨Φ2, hΦ2⟩ := operator_fourier_synthesis (ι := Fin 2) 1 witnessComplexCoeffs hbd
  exact ⟨hne, ⟨b, hb⟩, ⟨Φ1, hΦ1⟩, ⟨Φ2, (hΦ2 witnessHamiltonian_isHermitian 1).1⟩⟩

/-- Joint non-vacuity witness for **Lemma 3** (`boundedError_fourier_series`) and the
sub-normalization operator corollary **Eq. `eq:sub_norm`** (`operator_boundedError_blockEncoding`)
on the non-constant affine target $f(\lambda) = \frac{1}{4} + \frac{1}{4}\lambda$ and $H =
\frac{1}{2} Z$. -/
theorem witness_boundedError_theorems :
    let a : Fin 2 → ℂ := fun _ ↦ (1 / 4 : ℂ)
    let f : ℝ → ℂ := fun lam ↦ (1 / 4 : ℂ) + (1 / 4 : ℂ) * (lam : ℂ)
    let t : ℝ := Real.pi / 2 - 1 / 2
    let d : Fin 2 → ℂ := fun l ↦
      ((1 / 2 : ℝ) : ℂ) * a l / (((1 - 2 * (1 / 2) / Real.pi : ℝ) : ℂ) ^ (l : ℕ))
    let q : ℕ := boundedFourierOrder (1 / 2) (1 / 2) (∑ l : Fin 2, ‖d l‖)
    f 0 ≠ f 1 ∧
    ∃ Φ : Fin (2 * (q / 2) + 1) → PulseParams,
      IsBlockEncodingAt (operatorQSPUnit witnessHamiltonian t (q / 2) Φ) 0 (1 / 2) (1 / 2)
        (hermitianFunc witnessHamiltonian_isHermitian f) := by
  intro a f t d q
  have hne : f 0 ≠ f 1 := by
    intro h
    have hre := congr_arg Complex.re h
    norm_num [f] at hre
  have hδ0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hδπ : (1 / 2 : ℝ) < Real.pi / 2 := by linarith [Real.pi_gt_three]
  have hε0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hε1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hα0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hα1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have htaylor : ∀ lam ∈ Set.Icc (-1 : ℝ) 1,
      ‖f lam - ∑ l : Fin 2, a l * ((lam : ℂ) ^ (l : ℕ))‖ ≤ (1 / 2) / (4 * (1 / 2)) := by
    intro lam _
    have hsum : ∑ l : Fin 2, a l * ((lam : ℂ) ^ (l : ℕ)) = f lam := by
      rw [Fin.sum_univ_two]; simp [a, f]
    rw [hsum, sub_self, norm_zero]
    norm_num
  have hsubnorm : (∑ l : Fin 2, ‖a l‖ / (1 - 2 * (1 / 2) / Real.pi) ^ (l : ℕ)) ≤ (1 / 2 : ℝ)⁻¹ := by
    rw [Fin.sum_univ_two]
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have h1 : (2 / 3 : ℝ) < 1 - 2 * (1 / 2) / Real.pi := by
      have hinv : 1 / Real.pi < 1 / 3 := div_lt_div_of_pos_left (by norm_num) (by norm_num) hpi
      linarith
    have h2 : (1 / 4 : ℝ) / (1 - 2 * (1 / 2) / Real.pi) < 3 / 8 := by
      rw [div_lt_iff₀ (by linarith)]
      linarith
    have ha0 : ‖a 0‖ = 1 / 4 := by norm_num [a]
    have ha1 : ‖a 1‖ = 1 / 4 := by norm_num [a]
    simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, div_one, ha0, ha1]
    linarith
  exact ⟨hne, operator_boundedError_blockEncoding witnessHamiltonian_isHermitian
    witnessHamiltonian_norm_le_one hδ0 hδπ hε0 hε1 hα0 hα1 a f htaylor hsubnorm⟩

/-- Joint non-vacuity witness for Section 3.4 (`analyticExtension_filter_bound` and
`eq_L_bound_intermediate_counterexample`) on the non-constant analytic function
$f(\lambda) = \frac{1}{2} + \frac{1}{2}\cos\lambda$ with $\chi = 2$, $\varepsilon = 1/2$, $L = 2$.
-/
theorem witness_analyticExtension_theorems :
    let f : ℝ → ℂ := fun lam ↦ ((1 / 2 + 1 / 2 * Real.cos lam : ℝ) : ℂ)
    f 0 ≠ f Real.pi ∧
    (∀ lam ∈ Set.Icc (-1 : ℝ) 1,
      ‖f lam - f lam * (erfFilter lam 2 2 : ℂ)‖ < (1 / 2) * Real.exp (-(2 ^ 2 * (2 - 1) ^ 2)) ∧
      (1 / 2) * Real.exp (-(2 ^ 2 * (2 - 1) ^ 2)) ≤ (1 / 2) / 3) := by
  intro f
  have hne : f 0 ≠ f Real.pi := by
    intro h
    have hre := congr_arg Complex.re h
    simp [f] at hre
  have hL : (1 / (2 - 1 : ℝ)) * Real.sqrt (Real.log (3 / (2 * (1 / 2)))) ≤ 2 := by
    have h3 : (3 / (2 * (1 / 2)) : ℝ) = 3 := by norm_num
    rw [h3, show (1 / (2 - 1 : ℝ)) = 1 by norm_num, one_mul]
    have hlog4 : Real.log 3 ≤ 4 := by
      have h4 : (3 : ℝ) ≤ Real.exp 4 := by
        have := Real.add_one_le_exp (4 : ℝ)
        linarith
      rw [← Real.log_exp 4]
      exact Real.log_le_log (by norm_num) h4
    calc Real.sqrt (Real.log 3) ≤ Real.sqrt 4 := Real.sqrt_le_sqrt hlog4
      _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hf : ∀ lam ∈ Set.Icc (-1 : ℝ) 1, ‖f lam‖ ≤ 1 := by
    intro lam _
    dsimp only [f]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
    have hlo := Real.neg_one_le_cos lam
    have hhi := Real.cos_le_one lam
    constructor <;> linarith
  exact ⟨hne, analyticExtension_filter_bound (by norm_num) (by linarith [Real.pi_gt_three])
    (by norm_num) (by norm_num) hL f hf⟩

/-- Joint non-vacuity witness for Appendix A **Lemma 5** (`operator_fourier_second_approach`)
on the mixed-parity real Fourier series $\tilde{g}_2(x) = \frac{1}{4} + \frac{1}{3}\cos x +
\frac{1}{3}\sin x$ and the non-scalar $2 \times 2$ Hamiltonian $H = \frac{1}{2} Z$. -/
theorem witness_appendixA_lemma5 :
    let b : ℕ → ℝ := fun k ↦ if k = 0 then 1 / 4 else if k = 1 then 1 / 3 else 0
    let a : ℕ → ℝ := fun k ↦ if k = 1 then 1 / 3 else 0
    realFourierSeries 1 b a 0 ≠ realFourierSeries 1 b a Real.pi ∧
    ∃ (φc φs : Fin 3 → ℝ),
      IsPerfectBlockEncodingAt (stdOperatorQSPUnit witnessHamiltonian 1 1 φc φs) (0, 0)
        (hermitianFunc witnessHamiltonian_isHermitian
          (fun lam ↦ ((1 / 2 * realFourierSeries 1 b a (lam * 1) : ℝ) : ℂ))) := by
  intro b a
  have hne : realFourierSeries 1 b a 0 ≠ realFourierSeries 1 b a Real.pi := by
    rw [realFourierSeries_eq, realFourierSeries_eq]
    simp [b, a, Real.cos_zero, Real.sin_zero, Real.cos_pi]
    norm_num
  have hbd : ∀ x ∈ Set.Icc (-Real.pi) Real.pi, |realFourierSeries 1 b a x| ≤ 1 := by
    intro x _
    rw [realFourierSeries_eq]
    simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, one_mul, b, a,
      one_ne_zero, ↓reduceIte]
    have hc := abs_le.mp (Real.abs_cos_le_one x)
    have hs := abs_le.mp (Real.abs_sin_le_one x)
    rw [abs_le]; constructor <;> linarith
  obtain ⟨φc, φs, hφ⟩ := operator_fourier_second_approach (ι := Fin 2) 1 b a hbd
  exact ⟨hne, φc, φs, (hφ witnessHamiltonian_isHermitian 1).1⟩

end Papers.arxiv_2206_02826
