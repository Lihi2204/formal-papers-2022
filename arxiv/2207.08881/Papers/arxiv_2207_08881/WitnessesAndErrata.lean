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

public import Papers.arxiv_2207_08881.Convergence
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Intended-Domain Non-Vacuity Witnesses and Discrepancy Counterexamples (`arXiv:2207.08881v1`)

Intended-domain non-vacuity inhabitation theorems (both smooth analytic and endpoint-singular
non-$C^1$ integrands in $W_r([-a, a])$) and totalization-free formal counterexamples to the
mathematical discrepancies in Luisa Fermo, Domenico Mezzanotte, and Donatella Occorsio
(`arXiv:2207.08881v1`):

- `tanhShift_inDitzianTotikSobolev`, `absAddOneRpowNineHalves_inDitzianTotikSobolev`, and
  `exists_intendedDomain_witness`: proves that the Section 4 benchmark integrands
  $f_1(x) = \tanh(x + 1)$ and $f_2(x) = |x + 1|^{9 / 2}$ belong to $W_r([-a, a])$ (for all
  $a > 0, r \ge 1$ and on $[-2, 2]$ with $r = 4$, respectively), and jointly inhabits all
  hypotheses and conclusions of the semi-discrete stability and convergence bounds, the subinterval
  Gauss--Legendre error bound, the combined discrete product-rule error bound, and uniform
  convergence on $[-1, 1]$ as $m \to \infty$.
- `exists_endpointSingular_witness`: exhibits an endpoint-singular integrand
  $f(x) = \sqrt{x + 1} \in W_1([-1, 1]) \setminus C^1([-1, 1])$ (not differentiable at $x = -1$)
  satisfying the combined Sobolev error bound and uniform convergence on $[-1, 1]$.
- `theorem32_zero_index_counterexample`: proves without relying on division-by-zero conventions
  that at $i = 0$ ($a = 1$, $\omega = \pi / 2$, $m = 1$, $h = 0$, $y = 0$, $\kappa = \sin$), the
  exact subinterval Gauss--Legendre error equals $|\varepsilon_1^{0, 1}(0)| = 4 / \pi^2 > 0$ while
  the printed denominator $\sqrt{2\pi i}$ vanishes ($\neg \exists q \in \mathbb{R},
  q \sqrt{2\pi \cdot 0} = C$ for every $C > 0$).
- `formula_prodotto_kernel_arg_counterexample`: proves both pointwise and at the full quadrature
  rule level on $f(x) = (x + 1) / 2 \in W_1([-1, 1])$ ($a = 1$, $\omega = 2\pi$, $m = 1$,
  $\ell = 1$, $y = 0$, $\kappa = \sin$) that the printed kernel argument
  $\kappa(\omega(\gamma_h^{-1}(y - z_k)))$ evaluates to $-2\sqrt{3} / 9$, opposite in sign to the
  consistent discrete product rule value $+2\sqrt{3} / 9$.

## Main declarations
- `Papers.arxiv_2207_08881.tanhShift_inDitzianTotikSobolev`,
  `Papers.arxiv_2207_08881.absAddOneRpowNineHalves_inDitzianTotikSobolev`,
  `Papers.arxiv_2207_08881.exists_intendedDomain_witness`,
  `Papers.arxiv_2207_08881.exists_endpointSingular_witness`.
- `Papers.arxiv_2207_08881.theorem32_zero_index_counterexample`,
  `Papers.arxiv_2207_08881.formula_prodotto_kernel_arg_counterexample`.

## Source correspondence
- `FMO2022_2.tex` (`arXiv:2207.08881v1`):
  Section 4 test integrands $f_1(x) = \tanh(x + 1)$ and $f_2(x) = |x + 1|^{9 / 2}$
  (`FMO2022_2.tex:268–269`) and joint inhabitation of Theorem 3.1 (`FMO2022_2.tex:222–231`),
  Theorem 3.2 (`FMO2022_2.tex:249–253`), and the Section 3.1 combined estimate
  (`FMO2022_2.tex:261–263`) (`tanhShift_inDitzianTotikSobolev`,
  `absAddOneRpowNineHalves_inDitzianTotikSobolev`, `exists_intendedDomain_witness`,
  `exists_endpointSingular_witness`),
  Theorem 3.2 $i = 0$ boundary (`FMO2022_2.tex:250`, `theorem32_zero_index_counterexample`),
  Eq. (3.7) vs. Eq. (3.6) kernel argument (`FMO2022_2.tex:246, 257`,
  `formula_prodotto_kernel_arg_counterexample`).

## Formalization Notes
- Documents and formally refutes the two mathematical slips recorded in
  `README.md#formalization-notes`: the $i = 0$ index inclusion in Theorem 3.2
  (`FMO2022_2.tex:250`) and the kernel argument $\kappa(\omega(\gamma_h^{-1}(y - z_k)))$ in
  Eq. (3.7) (`FMO2022_2.tex:257`).
-/

public section

namespace Papers.arxiv_2207_08881

open Filter
open scoped Matrix.Norms.Operator Topology

/-! ### 1. Smooth Analytic and Endpoint-Singular Intended-Domain Witnesses -/

/-- The shifted hyperbolic tangent $f_1(x) = \tanh(x + 1)$ belongs to the Ditzian--Totik weighted
Sobolev space $W_r([-a, a])$ for every half-length $a > 0$ and smoothness order $r \ge 1$. -/
theorem tanhShift_inDitzianTotikSobolev {a : ℝ} (ha : 0 < a) {r : ℕ} (hr : 1 ≤ r) :
    Approximation.InDitzianTotikSobolev (-a) a r (fun x ↦ Real.tanh (x + 1)) := by
  have hab : -a < a := by linarith
  have hf_cd : ContDiffOn ℝ r (fun x : ℝ ↦ Real.tanh (x + 1)) (Set.Icc (-a) a) :=
    (Real.contDiff_tanh.comp (contDiff_id.add contDiff_const)).contDiffOn
  exact (Approximation.InDitzianTotikSobolev.of_contDiffOn hab hr hf_cd).1

private lemma hasDerivAt_pow_mul_sqrt_abs (k : ℕ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (t + 1) ^ (k + 1) * Real.sqrt |t + 1|)
      (((k : ℝ) + 3 / 2) * (x + 1) ^ k * Real.sqrt |x + 1|) x := by
  rcases lt_trichotomy (x + 1) 0 with hx | hx | hx
  · have hev : (fun t : ℝ ↦ (t + 1) ^ (k + 1) * Real.sqrt |t + 1|) =ᶠ[𝓝 x]
        fun t : ℝ ↦ (t + 1) ^ (k + 1) * Real.sqrt (-(t + 1)) := by
      filter_upwards [Iio_mem_nhds (by linarith : x < -1)] with t ht
      rw [abs_of_neg (by linarith [Set.mem_Iio.mp ht])]
    have hpow : HasDerivAt (fun t : ℝ ↦ (t + 1) ^ (k + 1))
        (((k + 1 : ℕ) : ℝ) * (x + 1) ^ k * 1) x :=
      ((hasDerivAt_id x).add_const (1 : ℝ)).pow (k + 1)
    have hsq : HasDerivAt (fun t : ℝ ↦ Real.sqrt (-(t + 1)))
        ((-1) / (2 * Real.sqrt (-(x + 1)))) x :=
      (((hasDerivAt_id x).add_const (1 : ℝ)).neg).sqrt (by simp; linarith)
    refine (hpow.mul hsq).congr_of_eventuallyEq hev |>.congr_deriv ?_
    have hpos : 0 < -(x + 1) := by linarith
    have hs_ne : Real.sqrt (-(x + 1)) ≠ 0 := Real.sqrt_ne_zero'.mpr hpos
    have hsq_id : x + 1 = -(Real.sqrt (-(x + 1)) * Real.sqrt (-(x + 1))) := by
      rw [Real.mul_self_sqrt hpos.le]; ring
    rw [abs_of_neg hx, Nat.cast_add, Nat.cast_one]
    have hterm : (x + 1) ^ (k + 1) * ((-1) / (2 * Real.sqrt (-(x + 1)))) =
        (1 / 2 : ℝ) * (x + 1) ^ k * Real.sqrt (-(x + 1)) := by
      calc (x + 1) ^ (k + 1) * ((-1) / (2 * Real.sqrt (-(x + 1))))
          = (x + 1) ^ k * (x + 1) * ((-1) / (2 * Real.sqrt (-(x + 1)))) := by rw [pow_succ]
        _ = (x + 1) ^ k * (-(Real.sqrt (-(x + 1)) * Real.sqrt (-(x + 1)))) *
              ((-1) / (2 * Real.sqrt (-(x + 1)))) := by
            conv_lhs => lhs; rhs; rw [hsq_id]
        _ = (1 / 2 : ℝ) * (x + 1) ^ k *
              (Real.sqrt (-(x + 1)) * (Real.sqrt (-(x + 1)) / Real.sqrt (-(x + 1)))) := by ring
        _ = (1 / 2 : ℝ) * (x + 1) ^ k * Real.sqrt (-(x + 1)) := by rw [div_self hs_ne, mul_one]
    linarith
  · rw [hasDerivAt_iff_tendsto_slope_zero]
    let g : ℝ → ℝ := fun t ↦ (t + 1) ^ k * Real.sqrt |t + 1|
    have hg_cont : Continuous g :=
      ((continuous_id.add continuous_const).pow k).mul
        (continuous_abs.comp (continuous_id.add continuous_const)).sqrt
    have hg_x : g x = 0 := by simp [g, hx]
    have hval : ((k : ℝ) + 3 / 2) * (x + 1) ^ k * Real.sqrt |x + 1| = g x := by
      simp [g, hx]
    rw [hval]
    have hslope : ∀ᶠ t : ℝ in 𝓝[≠] 0,
        t⁻¹ • ((x + t + 1) ^ (k + 1) * Real.sqrt |x + t + 1| -
          (x + 1) ^ (k + 1) * Real.sqrt |x + 1|) = g (x + t) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht_ne : t ≠ 0 := ht
      have hxt : x + t + 1 = t := by linarith
      rw [hx, zero_pow (Nat.succ_ne_zero k), zero_mul, sub_zero, hxt, pow_succ',
        smul_eq_mul, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ ht_ne, one_mul]
      simp [g, hxt]
    have htend : Tendsto (fun t : ℝ ↦ g (x + t)) (𝓝[≠] 0) (𝓝 (g x)) := by
      have h0 : Tendsto (fun t : ℝ ↦ g (x + t)) (𝓝 0) (𝓝 (g (x + 0))) :=
        (hg_cont.comp (continuous_const.add continuous_id)).continuousAt
      simpa using h0.mono_left nhdsWithin_le_nhds
    exact htend.congr' (hslope.mono fun _ h ↦ h.symm)
  · have hev : (fun t : ℝ ↦ (t + 1) ^ (k + 1) * Real.sqrt |t + 1|) =ᶠ[𝓝 x]
        fun t : ℝ ↦ (t + 1) ^ (k + 1) * Real.sqrt (t + 1) := by
      filter_upwards [Ioi_mem_nhds (by linarith : (-1 : ℝ) < x)] with t ht
      rw [abs_of_pos (by linarith [Set.mem_Ioi.mp ht])]
    have hpow : HasDerivAt (fun t : ℝ ↦ (t + 1) ^ (k + 1))
        (((k + 1 : ℕ) : ℝ) * (x + 1) ^ k * 1) x :=
      ((hasDerivAt_id x).add_const (1 : ℝ)).pow (k + 1)
    have hsq : HasDerivAt (fun t : ℝ ↦ Real.sqrt (t + 1))
        (1 / (2 * Real.sqrt (x + 1))) x :=
      ((hasDerivAt_id x).add_const (1 : ℝ)).sqrt hx.ne'
    refine (hpow.mul hsq).congr_of_eventuallyEq hev |>.congr_deriv ?_
    have hs_ne : Real.sqrt (x + 1) ≠ 0 := Real.sqrt_ne_zero'.mpr hx
    have hsq_id : x + 1 = Real.sqrt (x + 1) * Real.sqrt (x + 1) :=
      (Real.mul_self_sqrt hx.le).symm
    rw [abs_of_pos hx, Nat.cast_add, Nat.cast_one]
    have hterm : (x + 1) ^ (k + 1) * (1 / (2 * Real.sqrt (x + 1))) =
        (1 / 2 : ℝ) * (x + 1) ^ k * Real.sqrt (x + 1) := by
      calc (x + 1) ^ (k + 1) * (1 / (2 * Real.sqrt (x + 1)))
          = (x + 1) ^ k * (x + 1) * (1 / (2 * Real.sqrt (x + 1))) := by rw [pow_succ]
        _ = (x + 1) ^ k * (Real.sqrt (x + 1) * Real.sqrt (x + 1)) *
              (1 / (2 * Real.sqrt (x + 1))) := by
            conv_lhs => lhs; rhs; rw [hsq_id]
        _ = (1 / 2 : ℝ) * (x + 1) ^ k *
              (Real.sqrt (x + 1) * (Real.sqrt (x + 1) / Real.sqrt (x + 1))) := by ring
        _ = (1 / 2 : ℝ) * (x + 1) ^ k * Real.sqrt (x + 1) := by rw [div_self hs_ne, mul_one]
    linarith

private noncomputable def powMulSqrtAbs (c : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  c * ((x + 1) ^ k * Real.sqrt |x + 1|)

private lemma contDiff_powMulSqrtAbs (c : ℝ) (k : ℕ) : ContDiff ℝ k (powMulSqrtAbs c k) := by
  induction k generalizing c with
  | zero =>
      rw [Nat.cast_zero, contDiff_zero]
      exact continuous_const.mul
        (((continuous_id.add continuous_const).pow 0).mul
          (continuous_abs.comp (continuous_id.add continuous_const)).sqrt)
  | succ k ih =>
      rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
      have hd : ∀ x : ℝ, HasDerivAt (powMulSqrtAbs c (k + 1))
          (powMulSqrtAbs (c * ((k : ℝ) + 3 / 2)) k x) x := by
        intro x
        have h := (hasDerivAt_pow_mul_sqrt_abs k x).const_mul c
        refine h.congr_deriv ?_
        simp only [powMulSqrtAbs]
        ring
      have hderiv_eq : deriv (powMulSqrtAbs c (k + 1)) =
          powMulSqrtAbs (c * ((k : ℝ) + 3 / 2)) k := by
        ext x
        exact (hd x).deriv
      refine ⟨fun x ↦ (hd x).differentiableAt, fun htop ↦ by simp at htop, ?_⟩
      rw [hderiv_eq]
      exact ih _

/-- The second Section 4 benchmark integrand $f_2(x) = |x + 1|^{9 / 2}$ belongs to the
Ditzian--Totik weighted Sobolev space $W_4([-2, 2])$ (having $4$ continuous derivatives on
$[-2, 2]$ with $f_2^{(4)}(x) = \frac{945}{16}\sqrt{|x + 1|}$). -/
theorem absAddOneRpowNineHalves_inDitzianTotikSobolev :
    Approximation.InDitzianTotikSobolev (-2) 2 4 (fun x : ℝ ↦ |x + 1| ^ ((9 : ℝ) / 2)) := by
  have heq : (fun x : ℝ ↦ |x + 1| ^ ((9 : ℝ) / 2)) = powMulSqrtAbs 1 4 := by
    ext x
    have hu : 0 ≤ |x + 1| := abs_nonneg _
    have hexp : (9 : ℝ) / 2 = ((4 : ℕ) : ℝ) + (1 : ℝ) / 2 := by norm_num
    rw [hexp, Real.rpow_add_of_nonneg hu (by norm_num) (by norm_num),
      Real.rpow_natCast, ← Real.sqrt_eq_rpow, powMulSqrtAbs, one_mul]
    congr 1
    calc |x + 1| ^ (4 : ℕ) = (|x + 1| ^ (2 : ℕ)) ^ (2 : ℕ) := by ring
      _ = ((x + 1) ^ (2 : ℕ)) ^ (2 : ℕ) := by rw [sq_abs]
      _ = (x + 1) ^ (4 : ℕ) := by ring
  rw [heq]
  have hf_cd : ContDiffOn ℝ 4 (powMulSqrtAbs 1 4) (Set.Icc (-2) 2) :=
    (contDiff_powMulSqrtAbs 1 4).contDiffOn
  exact (Approximation.InDitzianTotikSobolev.of_contDiffOn (by norm_num) (by norm_num) hf_cd).1

/-- Intended-domain joint non-vacuity witness: on $[-1, 1]$ ($a = 1 > 0$) with frequency
$\omega = 10 \ge 0$, degree $m = 4$, Boolean iteration $\ell = 2$, smoothness $r = 4 \le 2\ell$,
evaluation point $y = 1 / 2 \in [-1, 1]$, and non-constant smooth non-polynomial integrand
$f_1(x) = \tanh(x + 1) \in W_4([-1, 1])$, all main stability, remainder, subinterval
Gauss--Legendre, combined discrete error, and uniform convergence theorems hold simultaneously. -/
theorem exists_intendedDomain_witness :
    ∃ (a ω y : ℝ) (m ℓ r : ℕ) (f : ℝ → ℝ),
      0 < a ∧ 0 ≤ ω ∧ 1 ≤ m ∧ 1 ≤ r ∧ r ≤ 2 * ℓ ∧
      y ∈ Set.Icc (-a) a ∧
      f (-a) ≠ f a ∧
      Approximation.InDitzianTotikSobolev (-a) a r f ∧
      (∃ C₁ > 0, (⨆ n : ℕ,
          Approximation.intervalSupNorm (-a) a (bernsteinProductRule .sin a ω n ℓ f)) ≤
        C₁ * Approximation.intervalSupNorm (-a) a f) ∧
      (∃ C₂ > 0,
        Approximation.intervalSupNorm (-a) a (bernsteinProductRemainder .sin a ω m ℓ f) ≤
          C₂ * (a ^ (r + 1) * Approximation.ditzianTotikSobolevNorm (-a) a r f /
            (Real.sqrt m) ^ r)) ∧
      (∃ C₃ > 0, ∀ (h : Fin (subintervalCount a ω)) (i : Fin (m + 1)), 1 ≤ i.1 →
        |subintervalGaussError .sin a ω m i h y| ≤
          (C₃ / Real.sqrt (2 * Real.pi * (i.1 : ℝ))) *
            (a / (subintervalCount a ω : ℝ)) ^ m *
            ((m : ℝ) ^ ((1 : ℝ) / (2 * (m : ℝ))) *
              (((m : ℝ) + ω) / (2 * (m : ℝ) - 1))) ^ m) ∧
      (∃ C₄ > 0,
        |oscillatoryIntegral .sin a ω f y - discreteProductRule .sin a ω m ℓ f y| ≤
          C₄ * Approximation.ditzianTotikSobolevNorm (-a) a r f *
            (a ^ (r + 1) / (Real.sqrt m) ^ r +
              (m : ℝ) ^ ((3 : ℝ) / 2) *
                ‖Approximation.iteratedBernsteinMatrix (-a) a m ℓ‖ *
                (a / (subintervalCount a ω : ℝ) *
                  (((m : ℝ) + ω) / (2 * (m : ℝ) - 1))) ^ m)) ∧
      TendstoUniformlyOn (fun (n : ℕ) (z : ℝ) ↦ discreteProductRule .sin a ω n ℓ f z)
        (oscillatoryIntegral .sin a ω f) atTop (Set.Icc (-a) a) := by
  let f : ℝ → ℝ := fun x ↦ Real.tanh (x + 1)
  have ha : (0 : ℝ) < 1 := by norm_num
  have hω : (0 : ℝ) ≤ 10 := by norm_num
  have hm : 1 ≤ (4 : ℕ) := by norm_num
  have hr : 1 ≤ (4 : ℕ) := by norm_num
  have hrℓ : (4 : ℕ) ≤ 2 * 2 := by norm_num
  have hy : (1 / 2 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hfW : Approximation.InDitzianTotikSobolev (-1) 1 4 f :=
    tanhShift_inDitzianTotikSobolev ha hr
  have hf_ne : f (-1) ≠ f 1 := by
    dsimp only [f]
    rw [neg_add_cancel, Real.tanh_zero, show (1 : ℝ) + 1 = 2 by norm_num,
      Real.tanh_eq_sinh_div_cosh]
    exact (div_pos (Real.sinh_pos_iff.mpr (by norm_num)) (Real.cosh_pos 2)).ne
  obtain ⟨⟨C₁, hC₁, hstab⟩, ⟨C₂, hC₂, hconv⟩⟩ :=
    theorem31_stability_and_convergence ha .sin 10 2 4 (by norm_num) hrℓ
  obtain ⟨C₃, hC₃, hth32⟩ := theorem32_subintervalGaussError ha hω .sin
  obtain ⟨C₄, hC₄, heq37⟩ := discreteProductRule_error_sobolev ha hω .sin 2 4 hr hrℓ
  refine ⟨1, 10, 1 / 2, 4, 2, 4, f, ha, hω, hm, hr, hrℓ, hy, hf_ne, hfW,
    ⟨C₁, hC₁, (hstab hfW.2.1).2⟩,
    ⟨C₂, hC₂, hconv 4 hm f hfW⟩,
    ⟨C₃, hC₃, fun h i hi ↦ hth32 4 hm hy h i hi⟩,
    ⟨C₄, hC₄, heq37 4 hm f hfW hy⟩,
    tendstoUniformlyOn_discreteProductRule ha hω .sin hr hrℓ hfW⟩

/-- Endpoint-singular non-$C^1$ witness: there exists a non-constant function
$f \in W_1([-1, 1])$ that fails to be differentiable at the left endpoint $x = -1$ yet satisfies
both the combined Sobolev discrete product-rule error estimate and uniform convergence on
$[-1, 1]$ as $m \to \infty$. -/
theorem exists_endpointSingular_witness :
    ∃ f : ℝ → ℝ,
      Approximation.InDitzianTotikSobolev (-1) 1 1 f ∧
      f (-1) ≠ f 1 ∧
      ¬ DifferentiableAt ℝ f (-1) ∧
      (∃ C > 0, ∀ (m : ℕ), 1 ≤ m → ∀ {y : ℝ}, y ∈ Set.Icc (-1 : ℝ) 1 →
        |oscillatoryIntegral .cos 1 10 f y - discreteProductRule .cos 1 10 m 1 f y| ≤
          C * Approximation.ditzianTotikSobolevNorm (-1) 1 1 f *
            ((1 : ℝ) ^ (1 + 1) / (Real.sqrt m) ^ 1 +
              (m : ℝ) ^ ((3 : ℝ) / 2) *
                ‖Approximation.iteratedBernsteinMatrix (-1) 1 m 1‖ *
                ((1 : ℝ) / (subintervalCount 1 10 : ℝ) *
                  (((m : ℝ) + 10) / (2 * (m : ℝ) - 1))) ^ m)) ∧
      TendstoUniformlyOn (fun (m : ℕ) (y : ℝ) ↦ discreteProductRule .cos 1 10 m 1 f y)
        (oscillatoryIntegral .cos 1 10 f) atTop (Set.Icc (-1 : ℝ) 1) := by
  obtain ⟨f, hfW, hf_ne, hndiff⟩ :=
    Approximation.exists_not_differentiableAt_inDitzianTotikSobolev (by norm_num : (-1 : ℝ) < 1)
  have ha : (0 : ℝ) < 1 := by norm_num
  have hω : (0 : ℝ) ≤ 10 := by norm_num
  have hr : 1 ≤ (1 : ℕ) := le_rfl
  have hrℓ : (1 : ℕ) ≤ 2 * 1 := by norm_num
  obtain ⟨C, hC, herr⟩ := discreteProductRule_error_sobolev ha hω .cos 1 1 hr hrℓ
  exact ⟨f, hfW, hf_ne, hndiff,
    ⟨C, hC, fun m hm {y} hy ↦ herr m hm f hfW hy⟩,
    tendstoUniformlyOn_discreteProductRule ha hω .cos hr hrℓ hfW⟩

/-! ### 2. Totalization-Free Formal Discrepancy Counterexamples -/

/-- Formal counterexample to the $i = 0$ index inclusion in the subinterval Gauss--Legendre bound:
for $a = 1 > 0$, $\omega = \pi / 2 \ge 0$ ($N = 1$), $m = 1$, $i = 0$, $h = 0$ ($h + 1 = 1$),
$y = 0 \in [-1, 1]$, and $\kappa = \sin$, the exact subinterval error satisfies
$|\varepsilon_1^{0, 1}(0)| = 4 / \pi^2 > 0$, while the denominator $\sqrt{2\pi i}$ vanishes at
$i = 0$ so that no real quotient $q$ satisfies $q \sqrt{2\pi \cdot 0} = C$ for any $C > 0$. -/
theorem theorem32_zero_index_counterexample :
    let a : ℝ := 1
    let ω : ℝ := Real.pi / 2
    let h : Fin (subintervalCount a ω) := ⟨0, subintervalCount_pos a ω⟩
    |subintervalGaussError .sin a ω 1 0 h 0| = 4 / Real.pi ^ 2 ∧
      0 < |subintervalGaussError .sin a ω 1 0 h 0| ∧
      Real.sqrt (2 * Real.pi * (0 : ℕ)) = 0 ∧
      ∀ C : ℝ, 0 < C → ¬ ∃ q : ℝ, q * Real.sqrt (2 * Real.pi * (0 : ℕ)) = C := by
  intro a ω h
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi_ne : Real.pi ≠ 0 := hpi_pos.ne'
  have hfloor : ⌊ω * a / Real.pi⌋ = 0 := by
    rw [Int.floor_eq_iff]
    have hval : ω * a / Real.pi = 1 / 2 := by
      dsimp only [a, ω]
      field_simp [hpi_ne]
    rw [hval]
    norm_num
  have hN : subintervalCount a ω = 1 := by
    rw [subintervalCount_def, hfloor]
    norm_num
  have hunit : ∀ z : ℝ, unitToSubinterval a ω 0 z = z := by
    intro z
    simp only [unitToSubinterval_def, subintervalNode_zero, subintervalStep_def, hN, a]
    norm_num
  have hnode0 : gaussLegendreSymNode 1 0 = 0 := by
    rw [gaussLegendreSymNode_def, Quadrature.gaussLegendreUnitRule_nodes]
    change 2 * Quadrature.gaussLegendreUnitNodes 0 0 - 1 = 0
    rw [Quadrature.gaussLegendreUnitNodes_zero_zero]
    norm_num
  have hbasis0 : ∀ z : ℝ, Polynomial.intervalBernstein (-1) 1 1 0 z = (1 - z) / 2 := by
    intro z
    simp only [Polynomial.intervalBernstein_def, bernsteinPolynomial.eq_def]
    norm_num
    ring
  have hquad_zero :
      (∑ j : Fin 1, gaussLegendreSymWeight 1 j *
        Polynomial.intervalBernstein (-a) a 1 0
          (unitToSubinterval a ω h.1 (gaussLegendreSymNode 1 j)) *
        OscillatoryKernelKind.sin.eval
          (ω * (0 - unitToSubinterval a ω h.1 (gaussLegendreSymNode 1 j)))) = 0 := by
    rw [Fin.sum_univ_one]
    have hh0 : h.1 = 0 := rfl
    rw [hh0, hnode0, hunit 0]
    simp [OscillatoryKernelKind.eval_sin]
  have hint_val :
      (∫ z in (-1 : ℝ)..1,
        Polynomial.intervalBernstein (-a) a 1 0 (unitToSubinterval a ω h.1 z) *
          OscillatoryKernelKind.sin.eval (ω * (0 - unitToSubinterval a ω h.1 z))) =
      4 / Real.pi ^ 2 := by
    have hh0 : h.1 = 0 := rfl
    have hint_eq :
        (∫ z in (-1 : ℝ)..1,
          Polynomial.intervalBernstein (-a) a 1 0 (unitToSubinterval a ω h.1 z) *
            OscillatoryKernelKind.sin.eval (ω * (0 - unitToSubinterval a ω h.1 z))) =
        ∫ z in (-1 : ℝ)..1, ((z - 1) / 2) * Real.sin (ω * z) := by
      refine intervalIntegral.integral_congr fun z _ ↦ ?_
      have ha1 : (-a : ℝ) = -1 := by simp [a]
      rw [hh0, hunit z, ha1, hbasis0 z, OscillatoryKernelKind.eval_sin]
      have hsin_neg : Real.sin (ω * (0 - z)) = -Real.sin (ω * z) := by
        have : ω * (0 - z) = -(ω * z) := by ring
        rw [this, Real.sin_neg]
      rw [hsin_neg]
      ring
    rw [hint_eq]
    let F : ℝ → ℝ := fun z ↦
      -(z - 1) / (2 * ω) * Real.cos (ω * z) + 1 / (2 * ω ^ 2) * Real.sin (ω * z)
    have hω_ne : ω ≠ 0 := by dsimp only [ω]; positivity
    have hF_deriv : ∀ z ∈ Set.uIcc (-1 : ℝ) 1,
        HasDerivAt F (((z - 1) / 2) * Real.sin (ω * z)) z := by
      intro z _
      have h1 : HasDerivAt (fun t : ℝ ↦ -(t - 1) / (2 * ω)) (-1 / (2 * ω)) z := by
        simpa using (((hasDerivAt_id z).sub_const (1 : ℝ)).neg.div_const (2 * ω))
      have harg : HasDerivAt (fun t : ℝ ↦ ω * t) ω z := by
        simpa using (hasDerivAt_id z).const_mul ω
      have hcos : HasDerivAt (fun t : ℝ ↦ Real.cos (ω * t)) (-Real.sin (ω * z) * ω) z :=
        harg.cos
      have hsin : HasDerivAt (fun t : ℝ ↦ Real.sin (ω * t)) (Real.cos (ω * z) * ω) z :=
        harg.sin
      have hprod := (h1.mul hcos).add (hsin.const_mul (1 / (2 * ω ^ 2)))
      convert hprod using 1
      field_simp [hω_ne]
      ring
    have hcont_integrand : Continuous (fun z : ℝ ↦ ((z - 1) / 2) * Real.sin (ω * z)) :=
      ((continuous_id.sub continuous_const).div_const 2).mul
        (Real.continuous_sin.comp (continuous_const.mul continuous_id))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv
      (hcont_integrand.intervalIntegrable (-1) 1)]
    have hcos_pos : Real.cos (ω * 1) = 0 := by
      have : ω * 1 = Real.pi / 2 := by dsimp only [ω]; ring
      rw [this, Real.cos_pi_div_two]
    have hcos_neg : Real.cos (ω * (-1)) = 0 := by
      have : ω * (-1) = -(Real.pi / 2) := by dsimp only [ω]; ring
      rw [this, Real.cos_neg, Real.cos_pi_div_two]
    have hsin_pos : Real.sin (ω * 1) = 1 := by
      have : ω * 1 = Real.pi / 2 := by dsimp only [ω]; ring
      rw [this, Real.sin_pi_div_two]
    have hsin_neg : Real.sin (ω * (-1)) = -1 := by
      have : ω * (-1) = -(Real.pi / 2) := by dsimp only [ω]; ring
      rw [this, Real.sin_neg, Real.sin_pi_div_two]
    dsimp only [F]
    rw [hcos_pos, hcos_neg, hsin_pos, hsin_neg]
    dsimp only [ω]
    field_simp [hpi_ne]
    ring
  have herr_eq : |subintervalGaussError .sin a ω 1 0 h 0| = 4 / Real.pi ^ 2 := by
    rw [subintervalGaussError_def]
    simp only [Fin.val_zero]
    rw [hint_val, hquad_zero, sub_zero, abs_of_pos (by positivity)]
  have hden0 : Real.sqrt (2 * Real.pi * (0 : ℕ)) = 0 := by simp
  refine ⟨herr_eq, herr_eq ▸ by positivity, hden0, fun C hC ⟨q, hq⟩ ↦ ?_⟩
  rw [hden0, mul_zero] at hq
  linarith

/-- Formal counterexample to the printed kernel argument $\kappa(\omega(\gamma_h^{-1}(y - z_k)))$
in the fully discrete product rule display: for $a = 1 > 0$, $\omega = 2\pi \ge 0$ ($N = 3$),
$m = 1$, $\ell = 1$, $f(x) = (x + 1) / 2 \in W_1([-1, 1])$, $y = 0 \in [-1, 1]$, and
$\kappa = \sin$, both the pointwise kernel evaluation at $(h, z) = (0, 0)$ ($-\sqrt{3} / 2$ vs.
$+\sqrt{3} / 2$) and the assembled quadrature sum ($+2\sqrt{3} / 9$ vs. $-2\sqrt{3} / 9$) reverse
sign when $\kappa(\omega(y - \gamma_h^{-1}(z_k)))$ is replaced by
$\kappa(\omega(\gamma_h^{-1}(y - z_k)))$. -/
theorem formula_prodotto_kernel_arg_counterexample :
    let a : ℝ := 1
    let ω : ℝ := 2 * Real.pi
    let f : ℝ → ℝ := fun x ↦ (x + 1) / 2
    let y : ℝ := 0
    let printedRule : ℝ :=
      (a / (subintervalCount a ω : ℝ)) *
        ∑ j : Fin 2, f (Approximation.bernsteinGridNode (-a) a 1 j) *
          ∑ i : Fin 2, Approximation.iteratedBernsteinMatrix (-a) a 1 1 i j *
            ∑ h : Fin (subintervalCount a ω),
              ∑ k : Fin 1, gaussLegendreSymWeight 1 k *
                Polynomial.intervalBernstein (-a) a 1 i
                  (unitToSubinterval a ω h.1 (gaussLegendreSymNode 1 k)) *
                OscillatoryKernelKind.sin.eval
                  (ω * unitToSubinterval a ω h.1 (y - gaussLegendreSymNode 1 k))
    OscillatoryKernelKind.sin.eval (ω * (y - unitToSubinterval a ω 0 0)) = -Real.sqrt 3 / 2 ∧
      OscillatoryKernelKind.sin.eval (ω * unitToSubinterval a ω 0 (y - 0)) = Real.sqrt 3 / 2 ∧
      discreteProductRule .sin a ω 1 1 f y = 2 * Real.sqrt 3 / 9 ∧
      printedRule = -2 * Real.sqrt 3 / 9 ∧
      discreteProductRule .sin a ω 1 1 f y ≠ printedRule := by
  intro a ω f y printedRule
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hfloor : ⌊ω * a / Real.pi⌋ = 2 := by
    rw [Int.floor_eq_iff]
    have hval : ω * a / Real.pi = 2 := by
      dsimp only [a, ω]
      field_simp [hpi_ne]
    rw [hval]
    norm_num
  have hN : subintervalCount a ω = 3 := by
    rw [subintervalCount_def, hfloor]
    norm_num
  have hnode0 : gaussLegendreSymNode 1 0 = 0 := by
    rw [gaussLegendreSymNode_def, Quadrature.gaussLegendreUnitRule_nodes]
    change 2 * Quadrature.gaussLegendreUnitNodes 0 0 - 1 = 0
    rw [Quadrature.gaussLegendreUnitNodes_zero_zero]
    norm_num
  have hweight0 : gaussLegendreSymWeight 1 0 = 2 := by
    have hsum := sum_gaussLegendreSymWeight (by norm_num : 1 ≤ 1)
    rwa [Fin.sum_univ_one] at hsum
  have hgamma0 : unitToSubinterval a ω 0 0 = -2 / 3 := by
    simp only [unitToSubinterval_def, subintervalNode_zero, subintervalStep_def, hN, a]
    norm_num
  have hgamma1 : unitToSubinterval a ω 1 0 = 0 := by
    simp only [unitToSubinterval_def, subintervalNode_def, subintervalStep_def, hN, a]
    norm_num
  have hgamma2 : unitToSubinterval a ω 2 0 = 2 / 3 := by
    simp only [unitToSubinterval_def, subintervalNode_def, subintervalStep_def, hN, a]
    norm_num
  have htrue0 : OscillatoryKernelKind.sin.eval (ω * (y - unitToSubinterval a ω 0 0)) =
      -Real.sqrt 3 / 2 := by
    dsimp only [y]
    rw [OscillatoryKernelKind.eval_sin, hgamma0]
    have harg : ω * (0 - (-2 / 3 : ℝ)) = Real.pi / 3 + Real.pi := by dsimp only [ω]; ring
    rw [harg, Real.sin_add_pi, Real.sin_pi_div_three]
    ring
  have htypo0 : OscillatoryKernelKind.sin.eval (ω * unitToSubinterval a ω 0 (y - 0)) =
      Real.sqrt 3 / 2 := by
    have hyz : y - 0 = 0 := by dsimp only [y]; ring
    rw [OscillatoryKernelKind.eval_sin, hyz, hgamma0]
    have harg : ω * (-2 / 3 : ℝ) = -(Real.pi / 3 + Real.pi) := by dsimp only [ω]; ring
    rw [harg, Real.sin_neg, Real.sin_add_pi, Real.sin_pi_div_three]
    ring
  have htrue2 : OscillatoryKernelKind.sin.eval (ω * (y - unitToSubinterval a ω 2 0)) =
      Real.sqrt 3 / 2 := by
    dsimp only [y]
    rw [OscillatoryKernelKind.eval_sin, hgamma2]
    have harg : ω * (0 - (2 / 3 : ℝ)) = -(Real.pi / 3 + Real.pi) := by dsimp only [ω]; ring
    rw [harg, Real.sin_neg, Real.sin_add_pi, Real.sin_pi_div_three]
    ring
  have htypo2 : OscillatoryKernelKind.sin.eval (ω * unitToSubinterval a ω 2 (y - 0)) =
      -Real.sqrt 3 / 2 := by
    have hyz : y - 0 = 0 := by dsimp only [y]; ring
    rw [OscillatoryKernelKind.eval_sin, hyz, hgamma2]
    have harg : ω * (2 / 3 : ℝ) = Real.pi / 3 + Real.pi := by dsimp only [ω]; ring
    rw [harg, Real.sin_add_pi, Real.sin_pi_div_three]
    ring
  have hbasis1 : ∀ x : ℝ, Polynomial.intervalBernstein (-a) a 1 1 x = (x + 1) / 2 := by
    intro x
    simp only [a, Polynomial.intervalBernstein_def, bernsteinPolynomial.eq_def]
    norm_num
  have hf0 : f (Approximation.bernsteinGridNode (-a) a 1 0) = 0 := by
    simp [f, a, Approximation.bernsteinGridNode_def]
  have hf1 : f (Approximation.bernsteinGridNode (-a) a 1 1) = 1 := by
    simp [f, a, Approximation.bernsteinGridNode_def]
  have hsum3 : ∀ G : ℕ → ℝ,
      (∑ h : Fin (subintervalCount a ω), G h.1) = G 0 + G 1 + G 2 := by
    intro G
    let e : Fin (subintervalCount a ω) ≃ Fin 3 := finCongr hN
    rw [Fintype.sum_equiv e (fun h : Fin (subintervalCount a ω) ↦ G h.1)
      (fun r : Fin 3 ↦ G r.1) (fun _ ↦ rfl), Fin.sum_univ_three]
    rfl
  have hdisc : discreteProductRule .sin a ω 1 1 f y = 2 * Real.sqrt 3 / 9 := by
    rw [discreteProductRule_def, Fin.sum_univ_two, hf0, hf1, zero_mul, zero_add, one_mul,
      Fin.sum_univ_two, Approximation.iteratedBernsteinMatrix_one]
    simp only [Matrix.one_apply, zero_ne_one, ↓reduceIte, zero_mul, zero_add, one_mul, Fin.val_one,
      approxModifiedMoment_def, Fin.sum_univ_one, hnode0, hweight0]
    rw [hsum3 (fun r ↦ 2 * Polynomial.intervalBernstein (-a) a 1 1 (unitToSubinterval a ω r 0) *
      OscillatoryKernelKind.sin.eval (ω * (y - unitToSubinterval a ω r 0)))]
    rw [htrue0, htrue2, hgamma0, hgamma1, hgamma2, hbasis1, hbasis1, hbasis1]
    simp only [a, hN, y, OscillatoryKernelKind.eval_sin, sub_zero, mul_zero, Real.sin_zero]
    ring
  have hprint : printedRule = -2 * Real.sqrt 3 / 9 := by
    dsimp only [printedRule]
    rw [Fin.sum_univ_two, hf0, hf1, zero_mul, zero_add, one_mul, Fin.sum_univ_two,
      Approximation.iteratedBernsteinMatrix_one]
    simp only [Matrix.one_apply, zero_ne_one, ↓reduceIte, zero_mul, zero_add, one_mul, Fin.val_one,
      Fin.sum_univ_one, hnode0, hweight0]
    rw [hsum3 (fun r ↦ 2 * Polynomial.intervalBernstein (-a) a 1 1 (unitToSubinterval a ω r 0) *
      OscillatoryKernelKind.sin.eval (ω * unitToSubinterval a ω r (y - 0)))]
    rw [htypo0, htypo2]
    have hyz : y - 0 = 0 := by dsimp only [y]; ring
    rw [hyz, hgamma0, hgamma1, hgamma2, hbasis1, hbasis1, hbasis1]
    simp only [a, hN, OscillatoryKernelKind.eval_sin, mul_zero, Real.sin_zero]
    ring
  refine ⟨htrue0, htypo0, hdisc, hprint, ?_⟩
  rw [hdisc, hprint]
  have hpos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  linarith

end Papers.arxiv_2207_08881
