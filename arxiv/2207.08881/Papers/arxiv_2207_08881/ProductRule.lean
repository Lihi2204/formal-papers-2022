module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luisa Fermo, Domenico Mezzanotte, Donatella
   Occorsio, "A product integration rule on equispaced nodes for highly oscillating integrals",
   arXiv:2207.08881, https://arxiv.org/abs/2207.08881. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Normed
public import Papers.arxiv_2207_08881.Defs

/-!
# Stability, Moment Decomposition, and Error Propagation (`arXiv:2207.08881v1`)

Algebraic representations, stability bounds, composite subinterval quadrature decompositions, and
error-propagation bounds for Luisa Fermo, Domenico Mezzanotte, and Donatella Occorsio
(`arXiv:2207.08881v1`, Sections 1, 3, 4, and 5):

- Euler decomposition of the complex oscillatory integral $\int_{-a}^a e^{-\mathrm{i}\omega(x - y)}
  f(x)\,dx$ into real and imaginary oscillatory integrals
  (`complexOscillatoryIntegral_eq_cos_add_sin`).
- Matrix $\ell^\infty$ operator-norm bound $\|C_{m, \ell}\|_\infty \le 2^\ell - 1$
  (`linfty_opNorm_iteratedBernsteinMatrix_le`).
- Modified-moment expansion $\mathcal{I}_{m, \ell}^\omega(f, y) = \sum_{j = 0}^m f(t_j)
  \sum_{i = 0}^m c_{i, j}^{(m, \ell)} q_i(y)$ (`bernsteinProductRule_eq_sum_moments`).
- Pointwise and uniform stability bounds $\|\mathcal{I}_{m, \ell}^\omega(f)\|_{C([-a, a])} \le
  2a(2^\ell - 1)\|f\|_{C([-a, a])}$ (`abs_bernsteinProductRule_le`,
  `intervalSupNorm_bernsteinProductRule_le`) and semi-discrete remainder reduction
  $\|\mathcal{R}_{m, \ell}^\omega(f)\|_{C([-a, a])} \le
  2a\|f - \bar{B}_{m, \ell} f\|_{C([-a, a])}$ (`abs_bernsteinProductRemainder_le`,
  `intervalSupNorm_bernsteinProductRemainder_le`).
- Frequency-adapted subinterval decomposition $q_i(y) = \tilde{q}_{m, i}(y) + \frac{a}{N}
  \sum_{h = 0}^{N - 1} \varepsilon_m^{i, h + 1}(y)$ (`modifiedMoment_eq_sum_subintervals`,
  `modifiedMoment_eq_approx_add_error`).
- Total error propagation decomposition bounding
  $|\mathcal{I}^\omega(f, y) - \widetilde{\mathcal{I}}_{m, \ell}^\omega(f, y)|$ in terms of
  $|\mathcal{R}_{m, \ell}^\omega(f, y)|$, $\|C_{m, \ell}\|_\infty$, and the subinterval
  Gauss--Legendre errors $\varepsilon_m^{i, h + 1}(y)$
  (`abs_oscillatoryIntegral_sub_discreteProductRule_le`,
  `abs_oscillatoryIntegral_sub_discreteProductRule_le_linftyOpNorm`,
  `abs_oscillatoryIntegral_sub_discreteProductRule_le_uniform`), plus the triangle-inequality
  bound on `empiricalQuadError` (`empiricalQuadError_le`).

## Main declarations
- `Papers.arxiv_2207_08881.complexOscillatoryIntegral_eq_cos_add_sin`,
  `Papers.arxiv_2207_08881.linfty_opNorm_iteratedBernsteinMatrix_le`.
- `Papers.arxiv_2207_08881.bernsteinProductRule_eq_sum_moments`,
  `Papers.arxiv_2207_08881.abs_bernsteinProductRule_le`,
  `Papers.arxiv_2207_08881.intervalSupNorm_bernsteinProductRule_le`,
  `Papers.arxiv_2207_08881.abs_bernsteinProductRemainder_le`,
  `Papers.arxiv_2207_08881.intervalSupNorm_bernsteinProductRemainder_le`.
- `Papers.arxiv_2207_08881.modifiedMoment_eq_sum_subintervals`,
  `Papers.arxiv_2207_08881.modifiedMoment_eq_approx_add_error`.
- `Papers.arxiv_2207_08881.oscillatoryIntegral_sub_discreteProductRule_eq`,
  `Papers.arxiv_2207_08881.abs_oscillatoryIntegral_sub_discreteProductRule_le`,
  `Papers.arxiv_2207_08881.abs_oscillatoryIntegral_sub_discreteProductRule_le_linftyOpNorm`,
  `Papers.arxiv_2207_08881.abs_oscillatoryIntegral_sub_discreteProductRule_le_uniform`,
  `Papers.arxiv_2207_08881.empiricalQuadError_le`.

## Source correspondence
- `FMO2022_2.tex` (`arXiv:2207.08881v1`):
  Eq. (1.1) and Eq. (3.1) (`FMO2022_2.tex:140, 208`, `complexOscillatoryIntegral_eq_cos_add_sin`),
  Eq. (3.3) (`FMO2022_2.tex:215–216`, `bernsteinProductRule_eq_sum_moments`),
  Theorem 3.1 and Eq. (3.4) (`FMO2022_2.tex:222–225`, `abs_bernsteinProductRule_le`,
  `intervalSupNorm_bernsteinProductRule_le`, `linfty_opNorm_iteratedBernsteinMatrix_le`),
  Section 5 proof of Theorem 3.1 (`FMO2022_2.tex:343–345`, `abs_bernsteinProductRemainder_le`,
  `intervalSupNorm_bernsteinProductRemainder_le`),
  Eq. (3.6) (`FMO2022_2.tex:245–246`, `modifiedMoment_eq_sum_subintervals`,
  `modifiedMoment_eq_approx_add_error`),
  Eq. (3.7) and Section 3.1 combined error assembly (`FMO2022_2.tex:256–263`,
  `oscillatoryIntegral_sub_discreteProductRule_eq`,
  `abs_oscillatoryIntegral_sub_discreteProductRule_le`,
  `abs_oscillatoryIntegral_sub_discreteProductRule_le_linftyOpNorm`,
  `abs_oscillatoryIntegral_sub_discreteProductRule_le_uniform`),
  Section 4 empirical error (`FMO2022_2.tex:271`, `empiricalQuadError_le`).

## Formalization Notes
None in this module (uses the consistent kernel argument in `discreteProductRule`; see
`README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2207_08881

open scoped Matrix.Norms.Operator

private lemma continuous_oscillatoryKernel_arg (k : OscillatoryKernelKind) (ω y : ℝ) :
    Continuous (fun x : ℝ ↦ k.eval (ω * (y - x))) :=
  k.continuous_eval.comp (continuous_const.mul (continuous_const.sub continuous_id))

private lemma continuous_finset_sum_real {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x : ℝ ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
      have heq : (fun x : ℝ ↦ ∑ i ∈ insert a s, f i x) =
          fun x : ℝ ↦ f a x + ∑ i ∈ s, f i x := by
        ext x; exact Finset.sum_insert ha
      rw [heq]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma intervalIntegrable_finset_sum_real {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (a b : ℝ) (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    IntervalIntegrable (fun x : ℝ ↦ ∑ i ∈ s, f i x) MeasureTheory.volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert c s hc ih =>
      have heq : (fun x : ℝ ↦ ∑ i ∈ insert c s, f i x) =
          fun x : ℝ ↦ f c x + ∑ i ∈ s, f i x := by
        ext x; exact Finset.sum_insert hc
      rw [heq]
      exact (hf c (Finset.mem_insert_self c s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma intervalIntegral_finset_sum_real {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (a b : ℝ) (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    (∫ x in a..b, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert c s hc ih =>
      have hsum_fn : (fun x : ℝ ↦ ∑ i ∈ insert c s, f i x) =
          fun x : ℝ ↦ f c x + ∑ i ∈ s, f i x := by
        ext x; exact Finset.sum_insert hc
      have hsum_int : IntervalIntegrable (fun x : ℝ ↦ ∑ i ∈ s, f i x) MeasureTheory.volume a b :=
        intervalIntegrable_finset_sum_real s f a b fun i hi ↦
          hf i (Finset.mem_insert_of_mem hi)
      rw [hsum_fn, intervalIntegral.integral_add (hf c (Finset.mem_insert_self c s)) hsum_int,
        Finset.sum_insert hc, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma continuous_iteratedBernsteinOp (a : ℝ) (m ℓ : ℕ) (f : ℝ → ℝ) :
    Continuous (Approximation.iteratedBernsteinOp (-a) a m ℓ f) := by
  have heq : Approximation.iteratedBernsteinOp (-a) a m ℓ f =
      fun x : ℝ ↦ ∑ j : Fin (m + 1), f (Approximation.bernsteinGridNode (-a) a m j) *
        ∑ i : Fin (m + 1),
          Approximation.iteratedBernsteinMatrix (-a) a m ℓ i j *
            Polynomial.intervalBernstein (-a) a m i x := by
    ext x; exact Approximation.iteratedBernsteinOp_eq_sum_matrix (-a) a m ℓ f x
  rw [heq]
  refine continuous_finset_sum_real Finset.univ _ fun j _ ↦ continuous_const.mul ?_
  refine continuous_finset_sum_real Finset.univ _ fun i _ ↦ continuous_const.mul ?_
  exact Polynomial.continuous_intervalBernstein (-a) a m i

/-- Euler decomposition of the complex oscillatory integral into real cosine and imaginary sine
oscillatory integrals:
$\int_{-a}^a e^{-\mathrm{i}\omega(x - y)} f(x)\,dx =
\mathcal{I}_{\cos}^\omega(f, y) + \mathrm{i}\,\mathcal{I}_{\sin}^\omega(f, y)$. -/
theorem complexOscillatoryIntegral_eq_cos_add_sin {a : ℝ} (ha : 0 ≤ a) (ω : ℝ) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (-a) a)) (y : ℝ) :
    complexOscillatoryIntegral a ω f y =
      (oscillatoryIntegral .cos a ω f y : ℂ) +
        Complex.I * (oscillatoryIntegral .sin a ω f y : ℂ) := by
  have hab : -a ≤ a := by linarith
  have hcos_cont : ContinuousOn (fun x : ℝ ↦ Real.cos (ω * (y - x)) * f x) (Set.Icc (-a) a) :=
    (Real.continuous_cos.comp
      (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn.mul hf
  have hsin_cont : ContinuousOn (fun x : ℝ ↦ Real.sin (ω * (y - x)) * f x) (Set.Icc (-a) a) :=
    (Real.continuous_sin.comp
      (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn.mul hf
  have hcos_c : IntervalIntegrable (fun x : ℝ ↦ ((Real.cos (ω * (y - x)) * f x : ℝ) : ℂ))
      MeasureTheory.volume (-a) a :=
    (Complex.continuous_ofReal.comp_continuousOn hcos_cont).intervalIntegrable_of_Icc hab
  have hsin_c : IntervalIntegrable
      (fun x : ℝ ↦ Complex.I * ((Real.sin (ω * (y - x)) * f x : ℝ) : ℂ))
      MeasureTheory.volume (-a) a :=
    (continuousOn_const.mul
      (Complex.continuous_ofReal.comp_continuousOn hsin_cont)).intervalIntegrable_of_Icc hab
  have hpt : ∀ x : ℝ,
      Complex.exp (-Complex.I * (ω : ℂ) * ((x : ℂ) - (y : ℂ))) * (f x : ℂ) =
        ((Real.cos (ω * (y - x)) * f x : ℝ) : ℂ) +
          Complex.I * ((Real.sin (ω * (y - x)) * f x : ℝ) : ℂ) := fun x ↦ by
    have harg : -Complex.I * (ω : ℂ) * ((x : ℂ) - (y : ℂ)) =
        ((ω * (y - x) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast
    ring
  rw [complexOscillatoryIntegral_def]
  simp_rw [hpt]
  rw [intervalIntegral.integral_add hcos_c hsin_c, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal,
    oscillatoryIntegral_def, oscillatoryIntegral_def]
  simp

/-- Row-sum $\ell^\infty$ operator-norm bound $\|C_{m, \ell}\|_\infty \le 2^\ell - 1$ for the
iterated Bernstein Boolean-sum matrix on $[-a, a]$ ($a > 0$). -/
theorem linfty_opNorm_iteratedBernsteinMatrix_le {a : ℝ} (ha : 0 < a) (m ℓ : ℕ) :
    ‖Approximation.iteratedBernsteinMatrix (-a) a m ℓ‖ ≤ (2 : ℝ) ^ ℓ - 1 := by
  have hab : -a < a := by linarith
  have hpow_nn : 0 ≤ (2 : ℝ) ^ ℓ - 1 := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ ℓ := one_le_pow₀ (by norm_num)
    linarith
  rw [Matrix.linfty_opNorm_def]
  change (((Finset.univ : Finset (Fin (m + 1))).sup fun i ↦
    ∑ j : Fin (m + 1), ‖Approximation.iteratedBernsteinMatrix (-a) a m ℓ i j‖₊ : NNReal) : ℝ) ≤ _
  rw [← NNReal.coe_mk ((2 : ℝ) ^ ℓ - 1) hpow_nn, NNReal.coe_le_coe, Finset.sup_le_iff]
  intro i _
  rw [← NNReal.coe_le_coe, NNReal.coe_mk, NNReal.coe_sum]
  simpa only [coe_nnNorm, Real.norm_eq_abs] using
    Approximation.row_abs_sum_iteratedBernsteinMatrix_le hab m ℓ i

/-- Each row sum $\sum_{j = 0}^m |c_{i, j}^{(m, \ell)}|$ is bounded by the matrix $\ell^\infty$
operator norm $\|C_{m, \ell}\|_\infty$. -/
theorem row_abs_sum_le_linfty_opNorm (a : ℝ) (m ℓ : ℕ) (i : Fin (m + 1)) :
    ∑ j : Fin (m + 1), |Approximation.iteratedBernsteinMatrix (-a) a m ℓ i j| ≤
      ‖Approximation.iteratedBernsteinMatrix (-a) a m ℓ‖ := by
  rw [Matrix.linfty_opNorm_def]
  have hle : (∑ j : Fin (m + 1), ‖Approximation.iteratedBernsteinMatrix (-a) a m ℓ i j‖₊) ≤
      (Finset.univ : Finset (Fin (m + 1))).sup fun r ↦
        ∑ j : Fin (m + 1), ‖Approximation.iteratedBernsteinMatrix (-a) a m ℓ r j‖₊ :=
    Finset.le_sup (f := fun r : Fin (m + 1) ↦
      ∑ j : Fin (m + 1), ‖Approximation.iteratedBernsteinMatrix (-a) a m ℓ r j‖₊)
      (Finset.mem_univ i)
  have hcoe := NNReal.coe_le_coe.mpr hle
  simpa only [NNReal.coe_sum, coe_nnNorm, Real.norm_eq_abs] using hcoe

/-- Modified-moment representation of the semi-discrete product integration rule:
$\mathcal{I}_{m, \ell}^\omega(f, y) = \sum_{j = 0}^m f(t_j)
\sum_{i = 0}^m c_{i, j}^{(m, \ell)} q_i(y)$. -/
theorem bernsteinProductRule_eq_sum_moments (k : OscillatoryKernelKind) (a ω : ℝ) (m ℓ : ℕ)
    (f : ℝ → ℝ) (y : ℝ) :
    bernsteinProductRule k a ω m ℓ f y =
      ∑ j : Fin (m + 1), f (Approximation.bernsteinGridNode (-a) a m j) *
        ∑ i : Fin (m + 1),
          Approximation.iteratedBernsteinMatrix (-a) a m ℓ i j * modifiedMoment k a ω m i y := by
  have hint_basis : ∀ i : Fin (m + 1), IntervalIntegrable
      (fun x : ℝ ↦ k.eval (ω * (y - x)) * Polynomial.intervalBernstein (-a) a m i x)
      MeasureTheory.volume (-a) a := fun i ↦
    ((continuous_oscillatoryKernel_arg k ω y).mul
      (Polynomial.continuous_intervalBernstein (-a) a m i)).intervalIntegrable (-a) a
  have hint_inner : ∀ j : Fin (m + 1), IntervalIntegrable
      (fun x : ℝ ↦ f (Approximation.bernsteinGridNode (-a) a m j) *
        ∑ i : Fin (m + 1),
          Approximation.iteratedBernsteinMatrix (-a) a m ℓ i j *
            (k.eval (ω * (y - x)) * Polynomial.intervalBernstein (-a) a m i x))
      MeasureTheory.volume (-a) a := by
    intro j
    refine IntervalIntegrable.const_mul ?_ _
    refine intervalIntegrable_finset_sum_real Finset.univ _ (-a) a fun i _ ↦ ?_
    exact (hint_basis i).const_mul _
  calc bernsteinProductRule k a ω m ℓ f y
      = ∫ x in (-a)..a,
          ∑ j : Fin (m + 1), f (Approximation.bernsteinGridNode (-a) a m j) *
            ∑ i : Fin (m + 1),
              Approximation.iteratedBernsteinMatrix (-a) a m ℓ i j *
                (k.eval (ω * (y - x)) * Polynomial.intervalBernstein (-a) a m i x) := by
          rw [bernsteinProductRule_def]
          refine intervalIntegral.integral_congr fun x _ ↦ ?_
          rw [Approximation.iteratedBernsteinOp_eq_sum_matrix]
          simp only [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
          ring
    _ = ∑ j : Fin (m + 1),
          ∫ x in (-a)..a, f (Approximation.bernsteinGridNode (-a) a m j) *
            ∑ i : Fin (m + 1),
              Approximation.iteratedBernsteinMatrix (-a) a m ℓ i j *
                (k.eval (ω * (y - x)) * Polynomial.intervalBernstein (-a) a m i x) :=
          intervalIntegral_finset_sum_real Finset.univ _ (-a) a fun j _ ↦ hint_inner j
    _ = ∑ j : Fin (m + 1), f (Approximation.bernsteinGridNode (-a) a m j) *
          ∑ i : Fin (m + 1),
            Approximation.iteratedBernsteinMatrix (-a) a m ℓ i j *
              modifiedMoment k a ω m i y := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [intervalIntegral.integral_const_mul]
          congr 1
          rw [intervalIntegral_finset_sum_real Finset.univ _ (-a) a fun i _ ↦
            (hint_basis i).const_mul _]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [intervalIntegral.integral_const_mul, modifiedMoment_def]

/-- Pointwise stability bound for the semi-discrete product integration rule: for any $a > 0$,
$\omega \in \mathbb{R}$, $m, \ell \in \mathbb{N}$, $f \in C^0([-a, a])$, and $y \in \mathbb{R}$,
$|\mathcal{I}_{m, \ell}^\omega(f, y)| \le 2a (2^\ell - 1) \|f\|_{C([-a, a])}$. -/
theorem abs_bernsteinProductRule_le {a : ℝ} (ha : 0 < a) (k : OscillatoryKernelKind) (ω : ℝ)
    (m ℓ : ℕ) {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc (-a) a)) (y : ℝ) :
    |bernsteinProductRule k a ω m ℓ f y| ≤
      2 * a * ((2 : ℝ) ^ ℓ - 1) * Approximation.intervalSupNorm (-a) a f := by
  have hab : -a ≤ a := by linarith
  have hab_lt : -a < a := by linarith
  have hint_prod : IntervalIntegrable
      (fun x : ℝ ↦ k.eval (ω * (y - x)) * Approximation.iteratedBernsteinOp (-a) a m ℓ f x)
      MeasureTheory.volume (-a) a :=
    ((continuous_oscillatoryKernel_arg k ω y).mul
      (continuous_iteratedBernsteinOp a m ℓ f)).intervalIntegrable (-a) a
  have hpt : ∀ x ∈ Set.Icc (-a) a,
      |k.eval (ω * (y - x)) * Approximation.iteratedBernsteinOp (-a) a m ℓ f x| ≤
        ((2 : ℝ) ^ ℓ - 1) * Approximation.intervalSupNorm (-a) a f := by
    intro x hx
    have h1 : |k.eval (ω * (y - x)) * Approximation.iteratedBernsteinOp (-a) a m ℓ f x| ≤
        |Approximation.iteratedBernsteinOp (-a) a m ℓ f x| := by
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (k.abs_eval_le_one _)
    have h2 : |Approximation.iteratedBernsteinOp (-a) a m ℓ f x| ≤
        ∑ j : Fin (m + 1), |f (Approximation.bernsteinGridNode (-a) a m j)| *
          ∑ i : Fin (m + 1),
            |Approximation.iteratedBernsteinMatrix (-a) a m ℓ i j| *
              Polynomial.intervalBernstein (-a) a m i x := by
      rw [Approximation.iteratedBernsteinOp_eq_sum_matrix]
      calc |∑ j : Fin (m + 1), f (Approximation.bernsteinGridNode (-a) a m j) *
              ∑ i : Fin (m + 1),
                Approximation.iteratedBernsteinMatrix (-a) a m ℓ i j *
                  Polynomial.intervalBernstein (-a) a m i x|
          ≤ ∑ j : Fin (m + 1),
              |f (Approximation.bernsteinGridNode (-a) a m j) *
                ∑ i : Fin (m + 1),
                  Approximation.iteratedBernsteinMatrix (-a) a m ℓ i j *
                    Polynomial.intervalBernstein (-a) a m i x| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j : Fin (m + 1), |f (Approximation.bernsteinGridNode (-a) a m j)| *
              ∑ i : Fin (m + 1),
                |Approximation.iteratedBernsteinMatrix (-a) a m ℓ i j| *
                  Polynomial.intervalBernstein (-a) a m i x := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            rw [abs_mul]
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            calc |∑ i : Fin (m + 1),
                    Approximation.iteratedBernsteinMatrix (-a) a m ℓ i j *
                      Polynomial.intervalBernstein (-a) a m i x|
                ≤ ∑ i : Fin (m + 1),
                    |Approximation.iteratedBernsteinMatrix (-a) a m ℓ i j *
                      Polynomial.intervalBernstein (-a) a m i x| :=
                  Finset.abs_sum_le_sum_abs _ _
              _ = ∑ i : Fin (m + 1),
                    |Approximation.iteratedBernsteinMatrix (-a) a m ℓ i j| *
                      Polynomial.intervalBernstein (-a) a m i x := by
                  refine Finset.sum_congr rfl fun i _ ↦ ?_
                  rw [abs_mul, abs_of_nonneg (Polynomial.intervalBernstein_nonneg hab_lt m i.1 hx)]
    have h3 : ∑ j : Fin (m + 1), |f (Approximation.bernsteinGridNode (-a) a m j)| *
          ∑ i : Fin (m + 1),
            |Approximation.iteratedBernsteinMatrix (-a) a m ℓ i j| *
              Polynomial.intervalBernstein (-a) a m i x ≤
        Approximation.intervalSupNorm (-a) a f *
          ∑ i : Fin (m + 1), Polynomial.intervalBernstein (-a) a m i x *
            ∑ j : Fin (m + 1), |Approximation.iteratedBernsteinMatrix (-a) a m ℓ i j| := by
      have hsup : ∀ j : Fin (m + 1),
          |f (Approximation.bernsteinGridNode (-a) a m j)| ≤
            Approximation.intervalSupNorm (-a) a f := fun j ↦
        Approximation.abs_le_intervalSupNorm hf
          (Approximation.bernsteinGridNode_mem_Icc hab m j)
      calc ∑ j : Fin (m + 1), |f (Approximation.bernsteinGridNode (-a) a m j)| *
              ∑ i : Fin (m + 1),
                |Approximation.iteratedBernsteinMatrix (-a) a m ℓ i j| *
                  Polynomial.intervalBernstein (-a) a m i x
          ≤ ∑ j : Fin (m + 1), Approximation.intervalSupNorm (-a) a f *
              ∑ i : Fin (m + 1),
                |Approximation.iteratedBernsteinMatrix (-a) a m ℓ i j| *
                  Polynomial.intervalBernstein (-a) a m i x := by
            refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hsup j) ?_
            refine Finset.sum_nonneg fun i _ ↦ mul_nonneg (abs_nonneg _) ?_
            exact Polynomial.intervalBernstein_nonneg hab_lt m i.1 hx
        _ = Approximation.intervalSupNorm (-a) a f *
              ∑ i : Fin (m + 1), Polynomial.intervalBernstein (-a) a m i x *
                ∑ j : Fin (m + 1), |Approximation.iteratedBernsteinMatrix (-a) a m ℓ i j| := by
            rw [← Finset.mul_sum, Finset.sum_comm]
            congr 1
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
    have h4 : Approximation.intervalSupNorm (-a) a f *
          ∑ i : Fin (m + 1), Polynomial.intervalBernstein (-a) a m i x *
            ∑ j : Fin (m + 1), |Approximation.iteratedBernsteinMatrix (-a) a m ℓ i j| ≤
        ((2 : ℝ) ^ ℓ - 1) * Approximation.intervalSupNorm (-a) a f := by
      have hnorm_nn : 0 ≤ Approximation.intervalSupNorm (-a) a f :=
        Approximation.intervalSupNorm_nonneg (-a) a f
      calc Approximation.intervalSupNorm (-a) a f *
              ∑ i : Fin (m + 1), Polynomial.intervalBernstein (-a) a m i x *
                ∑ j : Fin (m + 1), |Approximation.iteratedBernsteinMatrix (-a) a m ℓ i j|
          ≤ Approximation.intervalSupNorm (-a) a f *
              ∑ i : Fin (m + 1), Polynomial.intervalBernstein (-a) a m i x *
                ((2 : ℝ) ^ ℓ - 1) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) hnorm_nn
            refine mul_le_mul_of_nonneg_left ?_
              (Polynomial.intervalBernstein_nonneg hab_lt m i.1 hx)
            exact Approximation.row_abs_sum_iteratedBernsteinMatrix_le hab_lt m ℓ i
        _ = ((2 : ℝ) ^ ℓ - 1) * Approximation.intervalSupNorm (-a) a f *
              ∑ i : Fin (m + 1), Polynomial.intervalBernstein (-a) a m i x := by
            rw [← Finset.sum_mul]
            ring
        _ = ((2 : ℝ) ^ ℓ - 1) * Approximation.intervalSupNorm (-a) a f := by
            have hsum_one : ∑ i : Fin (m + 1), Polynomial.intervalBernstein (-a) a m i x = 1 := by
              rw [Fin.sum_univ_eq_sum_range (n := m + 1)
                (fun ν : ℕ ↦ Polynomial.intervalBernstein (-a) a m ν x)]
              exact Polynomial.sum_intervalBernstein (-a) a m x
            rw [hsum_one, mul_one]
    exact h1.trans (h2.trans (h3.trans h4))
  calc |bernsteinProductRule k a ω m ℓ f y|
      = |∫ x in (-a)..a,
          k.eval (ω * (y - x)) * Approximation.iteratedBernsteinOp (-a) a m ℓ f x| := by
          rw [bernsteinProductRule_def]
    _ ≤ ∫ x in (-a)..a,
          |k.eval (ω * (y - x)) * Approximation.iteratedBernsteinOp (-a) a m ℓ f x| :=
        intervalIntegral.abs_integral_le_integral_abs hab
    _ ≤ ∫ _ in (-a)..a, ((2 : ℝ) ^ ℓ - 1) * Approximation.intervalSupNorm (-a) a f :=
        intervalIntegral.integral_mono_on hab hint_prod.abs intervalIntegrable_const hpt
    _ = 2 * a * ((2 : ℝ) ^ ℓ - 1) * Approximation.intervalSupNorm (-a) a f := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
        ring

/-- Uniform-norm stability bound for the semi-discrete product integration rule on $[-a, a]$:
for any $a > 0$, $\omega \in \mathbb{R}$, $m, \ell \in \mathbb{N}$, and $f \in C^0([-a, a])$,
$\|\mathcal{I}_{m, \ell}^\omega(f)\|_{C([-a, a])} \le 2a (2^\ell - 1) \|f\|_{C([-a, a])}$. -/
theorem intervalSupNorm_bernsteinProductRule_le {a : ℝ} (ha : 0 < a) (k : OscillatoryKernelKind)
    (ω : ℝ) (m ℓ : ℕ) {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc (-a) a)) :
    Approximation.intervalSupNorm (-a) a (bernsteinProductRule k a ω m ℓ f) ≤
      2 * a * ((2 : ℝ) ^ ℓ - 1) * Approximation.intervalSupNorm (-a) a f := by
  have hpow_nn : 0 ≤ (2 : ℝ) ^ ℓ - 1 := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ ℓ := one_le_pow₀ (by norm_num)
    linarith
  have hM_nn : 0 ≤ 2 * a * ((2 : ℝ) ^ ℓ - 1) * Approximation.intervalSupNorm (-a) a f :=
    mul_nonneg (mul_nonneg (by linarith) hpow_nn) (Approximation.intervalSupNorm_nonneg (-a) a f)
  exact Approximation.intervalSupNorm_le hM_nn fun y _ ↦
    abs_bernsteinProductRule_le ha k ω m ℓ hf y

/-- Pointwise semi-discrete remainder reduction: for any $a > 0$, $\omega \in \mathbb{R}$,
$m, \ell \in \mathbb{N}$, $f \in C^0([-a, a])$, and $y \in \mathbb{R}$,
$|\mathcal{R}_{m, \ell}^\omega(f, y)| \le 2a \|f - \bar{B}_{m, \ell} f\|_{C([-a, a])}$. -/
theorem abs_bernsteinProductRemainder_le {a : ℝ} (ha : 0 < a) (k : OscillatoryKernelKind) (ω : ℝ)
    (m ℓ : ℕ) {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc (-a) a)) (y : ℝ) :
    |bernsteinProductRemainder k a ω m ℓ f y| ≤
      2 * a * Approximation.intervalSupNorm (-a) a
        (fun x ↦ f x - Approximation.iteratedBernsteinOp (-a) a m ℓ f x) := by
  have hab : -a ≤ a := by linarith
  have hdiff_cont : ContinuousOn
      (fun x ↦ f x - Approximation.iteratedBernsteinOp (-a) a m ℓ f x) (Set.Icc (-a) a) :=
    hf.sub (continuous_iteratedBernsteinOp a m ℓ f).continuousOn
  have hint_f : IntervalIntegrable (fun x : ℝ ↦ k.eval (ω * (y - x)) * f x)
      MeasureTheory.volume (-a) a :=
    ((continuous_oscillatoryKernel_arg k ω y).continuousOn.mul hf).intervalIntegrable_of_Icc hab
  have hint_B : IntervalIntegrable
      (fun x : ℝ ↦ k.eval (ω * (y - x)) * Approximation.iteratedBernsteinOp (-a) a m ℓ f x)
      MeasureTheory.volume (-a) a :=
    ((continuous_oscillatoryKernel_arg k ω y).mul
      (continuous_iteratedBernsteinOp a m ℓ f)).intervalIntegrable (-a) a
  have hint_diff : IntervalIntegrable
      (fun x : ℝ ↦
        k.eval (ω * (y - x)) * (f x - Approximation.iteratedBernsteinOp (-a) a m ℓ f x))
      MeasureTheory.volume (-a) a := by
    have hfun : (fun x : ℝ ↦
        k.eval (ω * (y - x)) * (f x - Approximation.iteratedBernsteinOp (-a) a m ℓ f x)) =
        (fun x : ℝ ↦ k.eval (ω * (y - x)) * f x -
          k.eval (ω * (y - x)) * Approximation.iteratedBernsteinOp (-a) a m ℓ f x) := by
      ext x; ring
    rw [hfun]
    exact hint_f.sub hint_B
  calc |bernsteinProductRemainder k a ω m ℓ f y|
      = |∫ x in (-a)..a,
          k.eval (ω * (y - x)) * (f x - Approximation.iteratedBernsteinOp (-a) a m ℓ f x)| := by
          rw [bernsteinProductRemainder_def, oscillatoryIntegral_def, bernsteinProductRule_def,
            ← intervalIntegral.integral_sub hint_f hint_B]
          congr 1
          refine intervalIntegral.integral_congr fun x _ ↦ by ring
    _ ≤ ∫ x in (-a)..a,
          |k.eval (ω * (y - x)) * (f x - Approximation.iteratedBernsteinOp (-a) a m ℓ f x)| :=
        intervalIntegral.abs_integral_le_integral_abs hab
    _ ≤ ∫ _ in (-a)..a,
          Approximation.intervalSupNorm (-a) a
            (fun x ↦ f x - Approximation.iteratedBernsteinOp (-a) a m ℓ f x) := by
        refine intervalIntegral.integral_mono_on hab hint_diff.abs intervalIntegrable_const ?_
        intro x hx
        rw [abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) (k.abs_eval_le_one _)).trans
          (Approximation.abs_le_intervalSupNorm hdiff_cont hx)
    _ = 2 * a * Approximation.intervalSupNorm (-a) a
          (fun x ↦ f x - Approximation.iteratedBernsteinOp (-a) a m ℓ f x) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
        ring

/-- Uniform-norm semi-discrete remainder reduction on $[-a, a]$:
$\|\mathcal{R}_{m, \ell}^\omega(f)\|_{C([-a, a])} \le 2a \|f - \bar{B}_{m, \ell} f\|_{C([-a, a])}$.
-/
theorem intervalSupNorm_bernsteinProductRemainder_le {a : ℝ} (ha : 0 < a)
    (k : OscillatoryKernelKind) (ω : ℝ) (m ℓ : ℕ) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (-a) a)) :
    Approximation.intervalSupNorm (-a) a (bernsteinProductRemainder k a ω m ℓ f) ≤
      2 * a * Approximation.intervalSupNorm (-a) a
        (fun x ↦ f x - Approximation.iteratedBernsteinOp (-a) a m ℓ f x) := by
  have hM_nn : 0 ≤ 2 * a * Approximation.intervalSupNorm (-a) a
      (fun x ↦ f x - Approximation.iteratedBernsteinOp (-a) a m ℓ f x) :=
    mul_nonneg (by linarith) (Approximation.intervalSupNorm_nonneg (-a) a _)
  exact Approximation.intervalSupNorm_le hM_nn fun y _ ↦
    abs_bernsteinProductRemainder_le ha k ω m ℓ hf y

/-- Composite subinterval change-of-variables representation of the modified moments:
$q_i(y) = \frac{a}{N} \sum_{h = 0}^{N - 1} \int_{-1}^1
\bar{p}_{m, i}(\gamma_{h + 1}^{-1}(z))\,\kappa(\omega(y - \gamma_{h + 1}^{-1}(z)))\,dz$. -/
theorem modifiedMoment_eq_sum_subintervals (k : OscillatoryKernelKind) (a ω : ℝ)
    (m : ℕ) (i : Fin (m + 1)) (y : ℝ) :
    modifiedMoment k a ω m i y =
      (a / (subintervalCount a ω : ℝ)) *
        ∑ h : Fin (subintervalCount a ω),
          ∫ z in (-1 : ℝ)..1,
            Polynomial.intervalBernstein (-a) a m i (unitToSubinterval a ω h.1 z) *
              k.eval (ω * (y - unitToSubinterval a ω h.1 z)) := by
  let g : ℝ → ℝ := fun x ↦
    k.eval (ω * (y - x)) * Polynomial.intervalBernstein (-a) a m i x
  have hg_cont : Continuous g :=
    (continuous_oscillatoryKernel_arg k ω y).mul
      (Polynomial.continuous_intervalBernstein (-a) a m i)
  have hsub_int : ∀ h : ℕ,
      (a / (subintervalCount a ω : ℝ)) *
        (∫ z in (-1 : ℝ)..1,
          Polynomial.intervalBernstein (-a) a m i (unitToSubinterval a ω h z) *
            k.eval (ω * (y - unitToSubinterval a ω h z))) =
      ∫ x in (subintervalNode a ω h)..(subintervalNode a ω (h + 1)), g x := by
    intro h
    let c : ℝ := subintervalStep a ω / 2
    let d : ℝ := subintervalNode a ω h + subintervalStep a ω / 2
    have hc_eq : c = a / (subintervalCount a ω : ℝ) := by
      simp only [c, subintervalStep_def]
      ring
    have hcomp : ∀ z : ℝ,
        Polynomial.intervalBernstein (-a) a m i (unitToSubinterval a ω h z) *
          k.eval (ω * (y - unitToSubinterval a ω h z)) = g (c * z + d) := by
      intro z
      have harg : unitToSubinterval a ω h z = c * z + d := by
        simp only [unitToSubinterval_def, c, d]
        ring
      rw [harg]
      dsimp only [g]
      ring
    have hleft_pt : c * (-1) + d = subintervalNode a ω h := by
      simp only [c, d]
      ring
    have hright_pt : c * 1 + d = subintervalNode a ω (h + 1) := by
      simp only [c, d, subintervalNode_def, Nat.cast_add, Nat.cast_one]
      ring
    calc (a / (subintervalCount a ω : ℝ)) *
            (∫ z in (-1 : ℝ)..1,
              Polynomial.intervalBernstein (-a) a m i (unitToSubinterval a ω h z) *
                k.eval (ω * (y - unitToSubinterval a ω h z)))
        = c • ∫ z in (-1 : ℝ)..1, g (c * z + d) := by
            rw [← hc_eq, smul_eq_mul]
            congr 1
            exact intervalIntegral.integral_congr fun z _ ↦ hcomp z
      _ = ∫ x in (c * (-1) + d)..(c * 1 + d), g x :=
            intervalIntegral.smul_integral_comp_mul_add g c d
      _ = ∫ x in (subintervalNode a ω h)..(subintervalNode a ω (h + 1)), g x := by
            rw [hleft_pt, hright_pt]
  calc modifiedMoment k a ω m i y
      = ∫ x in (subintervalNode a ω 0)..(subintervalNode a ω (subintervalCount a ω)), g x := by
          rw [subintervalNode_zero, subintervalNode_count, modifiedMoment_def]
    _ = ∑ h ∈ Finset.range (subintervalCount a ω),
          ∫ x in (subintervalNode a ω h)..(subintervalNode a ω (h + 1)), g x :=
          (intervalIntegral.sum_integral_adjacent_intervals fun h _ ↦
            hg_cont.intervalIntegrable _ _).symm
    _ = ∑ h : Fin (subintervalCount a ω),
          ∫ x in (subintervalNode a ω h.1)..(subintervalNode a ω (h.1 + 1)), g x :=
          (Fin.sum_univ_eq_sum_range _ (subintervalCount a ω)).symm
    _ = (a / (subintervalCount a ω : ℝ)) *
          ∑ h : Fin (subintervalCount a ω),
            ∫ z in (-1 : ℝ)..1,
              Polynomial.intervalBernstein (-a) a m i (unitToSubinterval a ω h.1 z) *
                k.eval (ω * (y - unitToSubinterval a ω h.1 z)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun h _ ↦ (hsub_int h.1).symm

/-- Exact composite Gauss--Legendre moment identity:
$q_i(y) = \tilde{q}_{m, i}(y) + \frac{a}{N} \sum_{h = 0}^{N - 1} \varepsilon_m^{i, h + 1}(y)$. -/
theorem modifiedMoment_eq_approx_add_error (k : OscillatoryKernelKind) (a ω : ℝ)
    (m : ℕ) (i : Fin (m + 1)) (y : ℝ) :
    modifiedMoment k a ω m i y =
      approxModifiedMoment k a ω m i y +
        (a / (subintervalCount a ω : ℝ)) *
          ∑ h : Fin (subintervalCount a ω), subintervalGaussError k a ω m i h y := by
  rw [modifiedMoment_eq_sum_subintervals k a ω m i y, approxModifiedMoment_def,
    ← mul_add, ← Finset.sum_add_distrib]
  congr 2
  ext h
  rw [subintervalGaussError_def]
  ring

/-- Exact algebraic decomposition of the total quadrature error:
$\mathcal{I}^\omega(f, y) - \widetilde{\mathcal{I}}_{m, \ell}^\omega(f, y) =
\mathcal{R}_{m, \ell}^\omega(f, y) +
\frac{a}{N} \sum_{j = 0}^m f(t_j) \sum_{i = 0}^m c_{i, j}^{(m, \ell)}
\sum_{h = 0}^{N - 1} \varepsilon_m^{i, h + 1}(y)$. -/
theorem oscillatoryIntegral_sub_discreteProductRule_eq
    (k : OscillatoryKernelKind) (a ω : ℝ) (m ℓ : ℕ) (f : ℝ → ℝ) (y : ℝ) :
    oscillatoryIntegral k a ω f y - discreteProductRule k a ω m ℓ f y =
      bernsteinProductRemainder k a ω m ℓ f y +
        (a / (subintervalCount a ω : ℝ)) *
          ∑ j : Fin (m + 1), f (Approximation.bernsteinGridNode (-a) a m j) *
            ∑ i : Fin (m + 1),
              Approximation.iteratedBernsteinMatrix (-a) a m ℓ i j *
                ∑ h : Fin (subintervalCount a ω), subintervalGaussError k a ω m i h y := by
  rw [oscillatoryIntegral_eq_rule_add_remainder k a ω m ℓ f y,
    bernsteinProductRule_eq_sum_moments k a ω m ℓ f y, discreteProductRule_def]
  have hdiff : (∑ j : Fin (m + 1), f (Approximation.bernsteinGridNode (-a) a m j) *
        ∑ i : Fin (m + 1),
          Approximation.iteratedBernsteinMatrix (-a) a m ℓ i j * modifiedMoment k a ω m i y) -
      (∑ j : Fin (m + 1), f (Approximation.bernsteinGridNode (-a) a m j) *
        ∑ i : Fin (m + 1),
          Approximation.iteratedBernsteinMatrix (-a) a m ℓ i j *
            approxModifiedMoment k a ω m i y) =
      (a / (subintervalCount a ω : ℝ)) *
        ∑ j : Fin (m + 1), f (Approximation.bernsteinGridNode (-a) a m j) *
          ∑ i : Fin (m + 1),
            Approximation.iteratedBernsteinMatrix (-a) a m ℓ i j *
              ∑ h : Fin (subintervalCount a ω), subintervalGaussError k a ω m i h y := by
    rw [← Finset.sum_sub_distrib]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [modifiedMoment_eq_approx_add_error k a ω m i y]
    simp only [mul_add, Finset.mul_sum]
    rw [add_sub_cancel_left]
    refine Finset.sum_congr rfl fun h _ ↦ by ring
  linarith

/-- Total error propagation bound combining the semi-discrete remainder and the subinterval
Gauss--Legendre errors:
$|\mathcal{I}^\omega(f, y) - \widetilde{\mathcal{I}}_{m, \ell}^\omega(f, y)| \le
|\mathcal{R}_{m, \ell}^\omega(f, y)| +
\frac{a}{N} \|f\|_{C([-a, a])} \sum_{i = 0}^m
\left(\sum_{j = 0}^m |c_{i, j}^{(m, \ell)}|\right)
\sum_{h = 0}^{N - 1} |\varepsilon_m^{i, h + 1}(y)|$. -/
theorem abs_oscillatoryIntegral_sub_discreteProductRule_le {a : ℝ} (ha : 0 < a)
    (k : OscillatoryKernelKind) (ω : ℝ) (m ℓ : ℕ) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (-a) a)) (y : ℝ) :
    |oscillatoryIntegral k a ω f y - discreteProductRule k a ω m ℓ f y| ≤
      |bernsteinProductRemainder k a ω m ℓ f y| +
        (a / (subintervalCount a ω : ℝ)) * Approximation.intervalSupNorm (-a) a f *
          ∑ i : Fin (m + 1),
            (∑ j : Fin (m + 1), |Approximation.iteratedBernsteinMatrix (-a) a m ℓ i j|) *
              ∑ h : Fin (subintervalCount a ω), |subintervalGaussError k a ω m i h y| := by
  have hab : -a ≤ a := by linarith
  have hcoef_nn : 0 ≤ a / (subintervalCount a ω : ℝ) :=
    div_nonneg ha.le (Nat.cast_nonneg _)
  have hnorm_nn : 0 ≤ Approximation.intervalSupNorm (-a) a f :=
    Approximation.intervalSupNorm_nonneg (-a) a f
  rw [oscillatoryIntegral_sub_discreteProductRule_eq k a ω m ℓ f y]
  refine (abs_add_le _ _).trans (add_le_add_right ?_ _)
  rw [abs_mul, abs_of_nonneg hcoef_nn, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hcoef_nn
  calc |∑ j : Fin (m + 1), f (Approximation.bernsteinGridNode (-a) a m j) *
          ∑ i : Fin (m + 1),
            Approximation.iteratedBernsteinMatrix (-a) a m ℓ i j *
              ∑ h : Fin (subintervalCount a ω), subintervalGaussError k a ω m i h y|
      ≤ ∑ j : Fin (m + 1),
          |f (Approximation.bernsteinGridNode (-a) a m j) *
            ∑ i : Fin (m + 1),
              Approximation.iteratedBernsteinMatrix (-a) a m ℓ i j *
                ∑ h : Fin (subintervalCount a ω), subintervalGaussError k a ω m i h y| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin (m + 1), Approximation.intervalSupNorm (-a) a f *
          ∑ i : Fin (m + 1),
            |Approximation.iteratedBernsteinMatrix (-a) a m ℓ i j| *
              ∑ h : Fin (subintervalCount a ω), |subintervalGaussError k a ω m i h y| := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [abs_mul]
        refine mul_le_mul
          (Approximation.abs_le_intervalSupNorm hf
            (Approximation.bernsteinGridNode_mem_Icc hab m j))
          ?_ (abs_nonneg _) hnorm_nn
        calc |∑ i : Fin (m + 1),
                Approximation.iteratedBernsteinMatrix (-a) a m ℓ i j *
                  ∑ h : Fin (subintervalCount a ω), subintervalGaussError k a ω m i h y|
            ≤ ∑ i : Fin (m + 1),
                |Approximation.iteratedBernsteinMatrix (-a) a m ℓ i j *
                  ∑ h : Fin (subintervalCount a ω), subintervalGaussError k a ω m i h y| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i : Fin (m + 1),
                |Approximation.iteratedBernsteinMatrix (-a) a m ℓ i j| *
                  ∑ h : Fin (subintervalCount a ω), |subintervalGaussError k a ω m i h y| := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _)
    _ = Approximation.intervalSupNorm (-a) a f *
          ∑ i : Fin (m + 1),
            (∑ j : Fin (m + 1), |Approximation.iteratedBernsteinMatrix (-a) a m ℓ i j|) *
              ∑ h : Fin (subintervalCount a ω), |subintervalGaussError k a ω m i h y| := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_mul]

/-- Total error propagation bound in terms of the matrix $\ell^\infty$ operator norm
$\|C_{m, \ell}\|_\infty$ and a uniform subinterval error bound $E_m$: if
$|\varepsilon_m^{i, h + 1}(y)| \le E_m$ for all $i, h$, then
$|\mathcal{I}^\omega(f, y) - \widetilde{\mathcal{I}}_{m, \ell}^\omega(f, y)| \le
|\mathcal{R}_{m, \ell}^\omega(f, y)| + a (m + 1) \|C_{m, \ell}\|_\infty \|f\|_{C([-a, a])} E_m$.
-/
theorem abs_oscillatoryIntegral_sub_discreteProductRule_le_linftyOpNorm {a : ℝ} (ha : 0 < a)
    (k : OscillatoryKernelKind) (ω : ℝ) (m ℓ : ℕ) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (-a) a)) (y : ℝ) {E_m : ℝ}
    (hE : ∀ (i : Fin (m + 1)) (h : Fin (subintervalCount a ω)),
      |subintervalGaussError k a ω m i h y| ≤ E_m) :
    |oscillatoryIntegral k a ω f y - discreteProductRule k a ω m ℓ f y| ≤
      |bernsteinProductRemainder k a ω m ℓ f y| +
        a * ((m : ℝ) + 1) * ‖Approximation.iteratedBernsteinMatrix (-a) a m ℓ‖ *
          Approximation.intervalSupNorm (-a) a f * E_m := by
  have hN_ne : (subintervalCount a ω : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (subintervalCount_pos a ω).ne'
  have hcoef_nn : 0 ≤ a / (subintervalCount a ω : ℝ) :=
    div_nonneg ha.le (Nat.cast_nonneg _)
  have hnorm_nn : 0 ≤ Approximation.intervalSupNorm (-a) a f :=
    Approximation.intervalSupNorm_nonneg (-a) a f
  have hmat_nn : 0 ≤ ‖Approximation.iteratedBernsteinMatrix (-a) a m ℓ‖ := norm_nonneg _
  have hsum_le :
      ∑ i : Fin (m + 1),
        (∑ j : Fin (m + 1), |Approximation.iteratedBernsteinMatrix (-a) a m ℓ i j|) *
          ∑ h : Fin (subintervalCount a ω), |subintervalGaussError k a ω m i h y| ≤
      ((m : ℝ) + 1) * ‖Approximation.iteratedBernsteinMatrix (-a) a m ℓ‖ *
        ((subintervalCount a ω : ℝ) * E_m) := by
    calc ∑ i : Fin (m + 1),
          (∑ j : Fin (m + 1), |Approximation.iteratedBernsteinMatrix (-a) a m ℓ i j|) *
            ∑ h : Fin (subintervalCount a ω), |subintervalGaussError k a ω m i h y|
        ≤ ∑ _ : Fin (m + 1),
            ‖Approximation.iteratedBernsteinMatrix (-a) a m ℓ‖ *
              ((subintervalCount a ω : ℝ) * E_m) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          refine mul_le_mul (row_abs_sum_le_linfty_opNorm a m ℓ i) ?_
            (Finset.sum_nonneg fun h _ ↦ abs_nonneg _) hmat_nn
          calc ∑ h : Fin (subintervalCount a ω), |subintervalGaussError k a ω m i h y|
              ≤ ∑ _ : Fin (subintervalCount a ω), E_m :=
                Finset.sum_le_sum fun h _ ↦ hE i h
            _ = (subintervalCount a ω : ℝ) * E_m := by simp
      _ = ((m : ℝ) + 1) * ‖Approximation.iteratedBernsteinMatrix (-a) a m ℓ‖ *
            ((subintervalCount a ω : ℝ) * E_m) := by
          simp [Nat.cast_add, mul_assoc]
  calc |oscillatoryIntegral k a ω f y - discreteProductRule k a ω m ℓ f y|
      ≤ |bernsteinProductRemainder k a ω m ℓ f y| +
          (a / (subintervalCount a ω : ℝ)) * Approximation.intervalSupNorm (-a) a f *
            ∑ i : Fin (m + 1),
              (∑ j : Fin (m + 1), |Approximation.iteratedBernsteinMatrix (-a) a m ℓ i j|) *
                ∑ h : Fin (subintervalCount a ω), |subintervalGaussError k a ω m i h y| :=
        abs_oscillatoryIntegral_sub_discreteProductRule_le ha k ω m ℓ hf y
    _ ≤ |bernsteinProductRemainder k a ω m ℓ f y| +
          (a / (subintervalCount a ω : ℝ)) * Approximation.intervalSupNorm (-a) a f *
            (((m : ℝ) + 1) * ‖Approximation.iteratedBernsteinMatrix (-a) a m ℓ‖ *
              ((subintervalCount a ω : ℝ) * E_m)) := by
        refine add_le_add_right ?_ _
        exact mul_le_mul_of_nonneg_left hsum_le (mul_nonneg hcoef_nn hnorm_nn)
    _ = |bernsteinProductRemainder k a ω m ℓ f y| +
          a * ((m : ℝ) + 1) * ‖Approximation.iteratedBernsteinMatrix (-a) a m ℓ‖ *
            Approximation.intervalSupNorm (-a) a f * E_m := by
        congr 1
        field_simp [hN_ne]

/-- Uniform subinterval-error bound with explicit row-sum stability factor $2^\ell - 1$:
if $|\varepsilon_m^{i, h + 1}(y)| \le E_m$ for all $i, h$, then
$|\mathcal{I}^\omega(f, y) - \widetilde{\mathcal{I}}_{m, \ell}^\omega(f, y)| \le
|\mathcal{R}_{m, \ell}^\omega(f, y)| + a (m + 1) (2^\ell - 1) \|f\|_{C([-a, a])} E_m$. -/
theorem abs_oscillatoryIntegral_sub_discreteProductRule_le_uniform {a : ℝ} (ha : 0 < a)
    (k : OscillatoryKernelKind) (ω : ℝ) (m ℓ : ℕ) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (-a) a)) (y : ℝ) {E_m : ℝ}
    (hE : ∀ (i : Fin (m + 1)) (h : Fin (subintervalCount a ω)),
      |subintervalGaussError k a ω m i h y| ≤ E_m) :
    |oscillatoryIntegral k a ω f y - discreteProductRule k a ω m ℓ f y| ≤
      |bernsteinProductRemainder k a ω m ℓ f y| +
        a * ((m : ℝ) + 1) * ((2 : ℝ) ^ ℓ - 1) * Approximation.intervalSupNorm (-a) a f * E_m := by
  have hE_nn : 0 ≤ E_m := (abs_nonneg _).trans (hE 0 ⟨0, subintervalCount_pos a ω⟩)
  have h1 := abs_oscillatoryIntegral_sub_discreteProductRule_le_linftyOpNorm ha k ω m ℓ hf y hE
  have hmat := linfty_opNorm_iteratedBernsteinMatrix_le ha m ℓ
  have hnorm_nn : 0 ≤ Approximation.intervalSupNorm (-a) a f :=
    Approximation.intervalSupNorm_nonneg (-a) a f
  have hm1_nn : 0 ≤ a * ((m : ℝ) + 1) := mul_nonneg ha.le (by positivity)
  refine h1.trans (add_le_add_right ?_ _)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmat hm1_nn) hnorm_nn) hE_nn

/-- Triangle-inequality bound for the empirical reference difference $e_{m, \ell}^\omega(f, y)$
between two discrete quadrature levels $m_{\mathrm{ref}}$ and $m$. -/
theorem empiricalQuadError_le (k : OscillatoryKernelKind) (a ω : ℝ) (mRef m ℓ : ℕ)
    (f : ℝ → ℝ) (y : ℝ) :
    empiricalQuadError k a ω mRef m ℓ f y ≤
      |oscillatoryIntegral k a ω f y - discreteProductRule k a ω mRef ℓ f y| +
        |oscillatoryIntegral k a ω f y - discreteProductRule k a ω m ℓ f y| := by
  rw [empiricalQuadError_def]
  have hsplit : discreteProductRule k a ω mRef ℓ f y - discreteProductRule k a ω m ℓ f y =
      (oscillatoryIntegral k a ω f y - discreteProductRule k a ω m ℓ f y) -
        (oscillatoryIntegral k a ω f y - discreteProductRule k a ω mRef ℓ f y) := by
    ring
  rw [hsplit]
  calc |(oscillatoryIntegral k a ω f y - discreteProductRule k a ω m ℓ f y) -
          (oscillatoryIntegral k a ω f y - discreteProductRule k a ω mRef ℓ f y)|
      ≤ |oscillatoryIntegral k a ω f y - discreteProductRule k a ω m ℓ f y| +
          |oscillatoryIntegral k a ω f y - discreteProductRule k a ω mRef ℓ f y| :=
        abs_sub _ _
    _ = |oscillatoryIntegral k a ω f y - discreteProductRule k a ω mRef ℓ f y| +
          |oscillatoryIntegral k a ω f y - discreteProductRule k a ω m ℓ f y| :=
        add_comm _ _

end Papers.arxiv_2207_08881
