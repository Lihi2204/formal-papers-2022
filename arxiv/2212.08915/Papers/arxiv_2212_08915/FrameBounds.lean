module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yurii Belov, Aleksei Kulikov, Yurii
   Lyubarskii, "Gabor frame operator for the Cauchy kernel", arXiv:2212.08915 (v1),
   https://arxiv.org/abs/2212.08915v1, DOI: https://doi.org/10.1090/spmj/1825. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2212_08915.CauchyKernel
public import PaperLib.Analysis.Fourier.PaleyWienerInterval

import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Cauchy Kernel Gabor Frame Coefficients, Toeplitz Estimates, and Frame Bounds

Formalization of Theorem 1.1 and Section 2 of Yurii Belov,
Aleksei Kulikov, and Yurii Lyubarskii, *Gabor frame operator for the Cauchy kernel*
(`arXiv:2212.08915v1`, `main.tex`), under standard Lean axioms.

For a parameter $w \in \mathbb{C} \setminus i\mathbb{R}$ and lattice parameters
$\alpha, \beta > 0$ with $\alpha \beta \le 1$, we prove that the Cauchy kernel
$g_w(t) = (t - i w)^{-1}$ generates a Gabor frame in $L^2(\mathbb{R}, \mathbb{C})$ and establish
the explicit lower and upper frame bound estimates
$$A(\alpha, \beta; w) \ge \frac{4\pi^2}{\alpha}\left(\frac{1}{e^{2\pi \beta |\mathrm{Re}\,w|} + 1}
\right)^2, \qquad
B(\alpha, \beta; w) \le \frac{4\pi^2}{\alpha}\left(
\frac{e^{2\pi \beta |\mathrm{Re}\,w|}}{e^{2\pi \beta |\mathrm{Re}\,w|} - 1}\right)^2.$$
Following Section 2 of the paper step by step, this module establishes:

1. **Paley–Wiener spaces $PW_a$**: integral representation on `Lp.IsPaleyWienerOn (Set.Icc 0 a)`
   via `Lp.intervalPaleyWienerExt`, monotonicity $PW_1 \subseteq PW_{1/\alpha}$ for
   $0 < \alpha \le 1$, and compatibility of entire extensions under imaginary shifts.
2. **Frequency slicing and Parseval decomposition**: for $f \in L^2(\mathbb{R}, \mathbb{C})$ and
   $k \in \mathbb{Z}$, the frequency slices $f_k = P_{[k, k+1]} f$ (`freqSliceLp`) and modulated
   slices $h_k(t) = e^{-2\pi i k t} f_k(t) \in PW_1$ (`shiftedSliceLp`), their pairwise
   orthogonality, the Parseval identity $\|f\|^2 = \sum_{k \in \mathbb{Z}} \|f_k\|^2$, and strong
   $L^2$-convergence $f = \sum_{k \in \mathbb{Z}} f_k$.
3. **Frame coefficients via Plancherel / residues**: evaluation of the normalized frame
   coefficients $c_{m,n} = \frac{1}{2\pi i} \langle g_{m,n}, f \rangle_{\mathbb{C}}$ on each
   slice $f_k$ and their unconditionally convergent Toeplitz representation in terms of
   $\omega_{m,k} = h_k(\alpha m - i w) e^{2\pi i \alpha m k}$.
4. **Toeplitz operator and symbol bounds**: the symbol
   $s_w(\theta) = \sum_{k < 0} e^{2\pi i k \theta} e^{2\pi k w} =
   e^{-2\pi i \theta} / (e^{2\pi w} - e^{-2\pi i \theta})$, its sharp extrema
   $(e^{2\pi w} \pm 1)^{-1}$ on $[0, 2\pi]$, the two-sided $\ell^2(\mathbb{Z})$ convolution
   estimate via Fourier series on `AddCircle 1`, and a counterexample showing that the literal
   growing exponent $e^{2\pi (n - k) w}$ printed in `\eqref{11a}` does not map $\ell^2(\mathbb{Z})$
   into $\ell^2(\mathbb{Z})$.
5. **Paley–Wiener shift, sinc-basis sampling, and Theorem 1.1**: imaginary shift norm bounds
   $\|h_k\| \le \|g_k\| \le e^{2\pi w} \|h_k\|$ and orthogonal sinc-basis sampling
   $\|g_k\|^2 = \alpha \sum_{m \in \mathbb{Z}} |g_k(\alpha m)|^2$ in $PW_{1/\alpha}$, yielding
   the $\beta = 1$ frame estimates, Theorem 1.1 for general $w \in \mathbb{C} \setminus i\mathbb{R}$
   and real $w > 0$ via the normalization laws of `CauchyKernel.lean`, sharpness on the critical
   hyperbola $\alpha\beta = 1$, and a strictly oversampled non-vacuity witness at
   $(\alpha, \beta, w) = (1/2, 1, 1)$.

## Main declarations

- Paley–Wiener correspondence (`Papers.arxiv_2212_08915`):
  `intervalPaleyWienerExt_zero_a_eq_Ioo`, `isPaleyWienerOn_Icc_zero_one_subset_inv`,
  `intervalPaleyWienerExt_zero_inv_eq`, `intervalPaleyWienerExt_shift_zero_one`.
- Frequency slicing & Parseval (`Papers.arxiv_2212_08915`):
  `freqSliceLp`, `freqSliceLp_def`, `isPaleyWienerOn_freqSliceLp`, `coeFn_fourier_freqSliceLp`,
  `intervalPaleyWienerExt_freqSliceLp`, `coeFn_freqSliceLp_ae_eq`, `shiftedSliceLp`,
  `shiftedSliceLp_def`, `norm_shiftedSliceLp`, `isPaleyWienerOn_shiftedSliceLp`,
  `intervalPaleyWienerExt_shiftedSliceLp`, `inner_freqSliceLp_eq_zero`,
  `inner_freqSliceLp_self_right`, `hasSum_norm_sq_freqSliceLp`, `hasSum_freqSliceLp`.
- Frame coefficients (`Papers.arxiv_2212_08915`):
  `cauchyFrameCoeff`, `cauchyFrameCoeff_def`, `cauchyFrameCoeff_apply`, `norm_cauchyFrameCoeff_sq`,
  `cauchyFrameCoeff_eq_integral`, `dCoeff`, `dCoeff_def`, `dCoeff_apply`, `norm_dCoeff`,
  `omegaCoeff`, `omegaCoeff_def`, `omegaCoeff_apply`, `norm_omegaCoeff`,
  `cauchyFrameCoeff_freqSliceLp`, `cauchyFrameCoeff_pwKernelLp_one_zero_neg`,
  `hasSum_cauchyFrameCoeff_freqSliceLp`, `hasSum_dCoeff_eq_neg_toeplitz`,
  `dCoeff_eq_neg_tsum_omegaCoeff`.
- Toeplitz matrix & symbol (`Papers.arxiv_2212_08915`):
  `toeplitzEntry`, `toeplitzEntry_def`, `toeplitzEntry_apply`, `literalToeplitzEntry`,
  `literalToeplitzEntry_def`, `literalToeplitzEntry_apply`,
  `not_summable_norm_sq_literalToeplitzEntry`, `toeplitzSymbol`, `toeplitzSymbol_def`,
  `toeplitzSymbol_apply`, `hasSum_toeplitzSymbol_nat`, `hasSum_toeplitzSymbol`,
  `norm_toeplitzSymbol_ge`, `norm_toeplitzSymbol_le`, `sInf_norm_toeplitzSymbol_Icc`,
  `sSup_norm_toeplitzSymbol_Icc`, `toeplitz_l2_bounds`.
- Sampling, $\beta = 1$ bounds, and Theorem 1.1 (`Papers.arxiv_2212_08915`):
  `hasSum_omegaCoeff_sq_m`, `omegaCoeff_energy_bounds`, `cauchyFrameCoeff_l2_bounds`,
  `isHilbertFrame_cauchyKernelLp_one`, `isGaborFrame_cauchyKernel_one`,
  `lowerFrameBound_cauchyKernel_one_ge`, `upperFrameBound_cauchyKernel_one_le`,
  `isGaborFrame_cauchyKernel`, `isGaborFrameLp_cauchyKernelLp`,
  `lowerFrameBound_cauchyKernel_ge`, `upperFrameBound_cauchyKernel_le`,
  `lowerFrameBound_cauchyKernel_real_ge`, `upperFrameBound_cauchyKernel_real_le`,
  `frameBounds_cauchyKernel_sharp_critical`, `isGaborFrame_cauchyKernel_half_one_one`.

## Source correspondence

From `main.tex` (`arXiv:2212.08915v1`):
- Section 2b, Definition of $PW_a$:
  `intervalPaleyWienerExt_zero_a_eq_Ioo`, `isPaleyWienerOn_Icc_zero_one_subset_inv`,
  `intervalPaleyWienerExt_zero_inv_eq`, `intervalPaleyWienerExt_shift_zero_one`.
- Section 2b, normalized frame coefficients, frequency slices,
  Parseval decomposition, slice residue calculation: `cauchyFrameCoeff`,
  `cauchyFrameCoeff_eq_integral`, `freqSliceLp`,
  `shiftedSliceLp`, `hasSum_norm_sq_freqSliceLp`, `hasSum_freqSliceLp`, `dCoeff`, `omegaCoeff`,
  `cauchyFrameCoeff_freqSliceLp`, `dCoeff_eq_neg_tsum_omegaCoeff`.
- Section 2c, Toeplitz matrix, symbol $s(\theta)$, norm estimates:
  `toeplitzEntry`, `literalToeplitzEntry`, `not_summable_norm_sq_literalToeplitzEntry`,
  `toeplitzSymbol`, `hasSum_toeplitzSymbol`, `sInf_norm_toeplitzSymbol_Icc`,
  `sSup_norm_toeplitzSymbol_Icc`, `toeplitz_l2_bounds`.
- Section 2, Frame constants:
  `hasSum_omegaCoeff_sq_m`, `omegaCoeff_energy_bounds`, `cauchyFrameCoeff_l2_bounds`,
  `isHilbertFrame_cauchyKernelLp_one`, `lowerFrameBound_cauchyKernel_one_ge`,
  `upperFrameBound_cauchyKernel_one_le`.
- Section 1, Theorem 1.1 and Section 2a Remark:
  `isGaborFrame_cauchyKernel`, `isGaborFrameLp_cauchyKernelLp`,
  `lowerFrameBound_cauchyKernel_ge`, `upperFrameBound_cauchyKernel_le`,
  `lowerFrameBound_cauchyKernel_real_ge`, `upperFrameBound_cauchyKernel_real_le`,
  `frameBounds_cauchyKernel_sharp_critical`, `isGaborFrame_cauchyKernel_half_one_one`.

## Formalization Notes

Two sign discrepancies appear in intermediate displayed equations of Section 2 of
`main.tex` (`arXiv:2212.08915v1`); neither affects the modulus
$|d_{m,n}| = |c_{m,n}|$, the norm estimate `\eqref{eq1n}`, or Theorem 1.1:

1. **Clockwise contour sign in `\eqref{9}`–`\eqref{11}` (lines 393–404, 433)**:
   For $w > 0$ and $k < n$, the pole $t = \alpha m - i w$ lies in the lower half-plane where
   $e^{-2\pi i (n - k) t}$ decays, so closing the contour clockwise introduces a factor $-2\pi i$.
   Dividing by $2\pi i$ yields
   $\frac{1}{2\pi i}\langle f_k, g_{m,n}\rangle =
   - e^{-2\pi i n \alpha m} h_k(\alpha m - i w) e^{2\pi i k \alpha m} e^{2\pi w (k - n)}$
   (hence $d_{m,n} = -(A \vec{\omega}_m)_n$), with the opposite overall sign from the formula
   printed in `\eqref{9}`–`\eqref{10}`. Verified on the genuine $PW_1$ function
   `pwKernelLp 1 zero_lt_one 0` in `cauchyFrameCoeff_pwKernelLp_one_zero_neg`.
2. **Exponent sign in the matrix definition `\eqref{11a}` (lines 438–441)**:
   `\eqref{11a}` prints $a_{n,k} = e^{2\pi (n - k) w}$ for $k < n$, which grows exponentially for
   $w > 0$ and does not map $e_0 \in \ell^2(\mathbb{Z})$ into $\ell^2(\mathbb{Z})$
   (`not_summable_norm_sq_literalToeplitzEntry`). The decaying exponent
   $a_{n,k} = e^{2\pi (k - n) w} = e^{-2\pi (n - k) w}$ matches both `\eqref{10}` and the symbol
   $s(\theta) = \sum_{k < 0} e^{2\pi i k \theta} e^{2\pi k w}$ used immediately afterwards.
-/

public section
noncomputable section

namespace Papers.arxiv_2212_08915

open MeasureTheory Set Filter Topology Gabor
open scoped ENNReal FourierTransform InnerProductSpace ComplexConjugate

/-! ### 1. Paley–Wiener spaces `PW_a` and imaginary shifts -/

/-- Integral representation of `Lp.intervalPaleyWienerExt 0 a f` over `(0, a)` matching
Definition `\label{3}` of the Paley–Wiener space $PW_a$. -/
theorem intervalPaleyWienerExt_zero_a_eq_Ioo (a : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) (z : ℂ) :
    Lp.intervalPaleyWienerExt 0 a f z =
      ∫ ξ in Set.Ioo (0 : ℝ) a,
        Complex.exp (2 * Real.pi * Complex.I * (ξ : ℂ) * z) *
          (Lp.fourierTransformₗᵢ ℝ ℂ f ξ) := by
  rw [Lp.intervalPaleyWienerExt_apply, ← Measure.restrict_congr_set Ioo_ae_eq_Icc]
  refine setIntegral_congr_fun measurableSet_Ioo fun ξ _ ↦ ?_
  rw [mul_comm]; congr 2; ring

/-- Frequency-support inclusion $PW_1 \subseteq PW_{1/\alpha}$ for $0 < \alpha \le 1$. -/
theorem isPaleyWienerOn_Icc_zero_one_subset_inv {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    {f : Lp ℂ 2 (volume : Measure ℝ)} (hf : Lp.IsPaleyWienerOn (Set.Icc (0 : ℝ) 1) f) :
    Lp.IsPaleyWienerOn (Set.Icc (0 : ℝ) α⁻¹) f :=
  hf.mono (Set.Icc_subset_Icc_right ((one_le_inv₀ hα).mpr hα1))

/-- For `f ∈ PW_1` and `0 < α ≤ 1`, the `PW_{1/α}` and `PW_1` entire extensions coincide. -/
theorem intervalPaleyWienerExt_zero_inv_eq {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    {f : Lp ℂ 2 (volume : Measure ℝ)} (hf : Lp.IsPaleyWienerOn (Set.Icc (0 : ℝ) 1) f) (z : ℂ) :
    Lp.intervalPaleyWienerExt 0 α⁻¹ f z = Lp.intervalPaleyWienerExt 0 1 f z := by
  have hsub := isPaleyWienerOn_Icc_zero_one_subset_inv hα hα1 hf
  rw [hsub.intervalPaleyWienerExt_eq_integral_fourier,
    hf.intervalPaleyWienerExt_eq_integral_fourier]

/-- For `f ∈ PW_1`, the entire extension of the imaginary-shifted function
`Lp.intervalPaleyWienerShift 0 1 f w` satisfies `g(z) = f(z - i w)` for all `z : ℂ`. -/
theorem intervalPaleyWienerExt_shift_zero_one {f : Lp ℂ 2 (volume : Measure ℝ)}
    (hf : Lp.IsPaleyWienerOn (Set.Icc (0 : ℝ) 1) f) (w : ℝ) (z : ℂ) :
    Lp.intervalPaleyWienerExt 0 1 (Lp.intervalPaleyWienerShift 0 1 f w) z =
      Lp.intervalPaleyWienerExt 0 1 f (z - Complex.I * w) := by
  rw [Lp.intervalPaleyWienerExt_apply, Lp.intervalPaleyWienerExt_apply]
  refine setIntegral_congr_ae measurableSet_Icc ?_
  filter_upwards [Lp.coeFn_fourier_intervalPaleyWienerShift hf w] with ξ hξ _
  rw [hξ, mul_comm (Complex.exp (2 * Real.pi * w * ξ)), mul_assoc, ← Complex.exp_add]
  congr 2; linear_combination 2 * (Real.pi : ℂ) * (w : ℂ) * (ξ : ℂ) * Complex.I_sq

/-! ### 2. Frequency slicing, `h_k ∈ PW_1`, and Parseval decomposition -/

/-- The `k`-th frequency slice $f_k = P_{[k, k + 1]} f$ of `f ∈ L²(ℝ, ℂ)`. -/
def freqSliceLp (k : ℤ) (f : Lp ℂ 2 (volume : Measure ℝ)) : Lp ℂ 2 (volume : Measure ℝ) :=
  Lp.paleyWienerProj (Set.Icc (k : ℝ) ((k : ℝ) + 1)) f

theorem freqSliceLp_def (k : ℤ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    freqSliceLp k f = Lp.paleyWienerProj (Set.Icc (k : ℝ) ((k : ℝ) + 1)) f := by rfl

/-- Each frequency slice `freqSliceLp k f` has Fourier support in `[k, k + 1]`. -/
theorem isPaleyWienerOn_freqSliceLp (k : ℤ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    Lp.IsPaleyWienerOn (Set.Icc (k : ℝ) ((k : ℝ) + 1)) (freqSliceLp k f) := by
  rw [freqSliceLp_def]; exact Lp.isPaleyWienerOn_paleyWienerProj _ f

/-- Fourier transform of `freqSliceLp k f` equals the `[k, k + 1)`-cutoff of `𝓕 f` a.e. -/
theorem coeFn_fourier_freqSliceLp (k : ℤ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    (⇑(Lp.fourierTransformₗᵢ ℝ ℂ (freqSliceLp k f)) : ℝ → ℂ) =ᵐ[volume]
      Set.indicator (Set.Ico (k : ℝ) ((k : ℝ) + 1)) ⇑(Lp.fourierTransformₗᵢ ℝ ℂ f) := by
  rw [freqSliceLp_def, Lp.paleyWienerProj_congr_set Ico_ae_eq_Icc.symm]
  exact Lp.coeFn_fourier_paleyWienerProj measurableSet_Ico f

/-- The `[k, k + 1]` entire extension of `freqSliceLp k f` agrees with that of `f`. -/
theorem intervalPaleyWienerExt_freqSliceLp (k : ℤ) (f : Lp ℂ 2 (volume : Measure ℝ)) (z : ℂ) :
    Lp.intervalPaleyWienerExt (k : ℝ) ((k : ℝ) + 1) (freqSliceLp k f) z =
      Lp.intervalPaleyWienerExt (k : ℝ) ((k : ℝ) + 1) f z := by
  rw [Lp.intervalPaleyWienerExt_apply, Lp.intervalPaleyWienerExt_apply,
    ← Measure.restrict_congr_set Ico_ae_eq_Icc]
  refine setIntegral_congr_ae measurableSet_Ico ?_
  filter_upwards [coeFn_fourier_freqSliceLp k f] with ξ hξ hmem
  rw [hξ, Set.indicator_of_mem hmem]

/-- Almost everywhere on `ℝ`, `freqSliceLp k f` agrees with
$t \mapsto \int_k^{k+1} \hat{f}(\xi) e^{2\pi i \xi t}\,d\xi$. -/
theorem coeFn_freqSliceLp_ae_eq (k : ℤ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    (⇑(freqSliceLp k f) : ℝ → ℂ) =ᵐ[volume]
      fun t : ℝ ↦ Lp.intervalPaleyWienerExt (k : ℝ) ((k : ℝ) + 1) f (t : ℂ) := by
  filter_upwards [(isPaleyWienerOn_freqSliceLp k f).coeFn_ae_eq_intervalPaleyWienerExt] with t ht
  rw [ht, intervalPaleyWienerExt_freqSliceLp]

/-- The modulated frequency slice $h_k(t) = e^{-2\pi i k t} f_k(t) \in PW_1$. -/
def shiftedSliceLp (k : ℤ) (f : Lp ℂ 2 (volume : Measure ℝ)) : Lp ℂ 2 (volume : Measure ℝ) :=
  Gabor.modulateLp (-(k : ℝ)) (freqSliceLp k f)

theorem shiftedSliceLp_def (k : ℤ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    shiftedSliceLp k f = Gabor.modulateLp (-(k : ℝ)) (freqSliceLp k f) := by rfl

/-- Modulation preserves the $L^2$-norm: `‖shiftedSliceLp k f‖ = ‖freqSliceLp k f‖`. -/
theorem norm_shiftedSliceLp (k : ℤ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    ‖shiftedSliceLp k f‖ = ‖freqSliceLp k f‖ := by
  rw [shiftedSliceLp_def]; exact (Gabor.modulateLp (-(k : ℝ))).norm_map _

private lemma fourier_modulateLp (b : ℝ) (g : Lp ℂ 2 (volume : Measure ℝ)) :
    Lp.fourierTransformₗᵢ ℝ ℂ (Gabor.modulateLp b g) =
      Gabor.translateLp b (Lp.fourierTransformₗᵢ ℝ ℂ g) := by
  have h1 : Gabor.modulateLp b g = Gabor.timeFreqShiftLp 0 b g := by
    rw [Gabor.timeFreqShiftLp_apply, Gabor.translateLp_zero]
  have h2 := Gabor.fourierTransform_timeFreqShiftLp 0 b g
  rw [← h1] at h2
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, one_smul, neg_zero] at h2
  rw [h2, Gabor.timeFreqShiftLp_apply, Gabor.modulateLp_zero]

private lemma coeFn_fourier_shiftedSliceLp (k : ℤ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    (⇑(Lp.fourierTransformₗᵢ ℝ ℂ (shiftedSliceLp k f)) : ℝ → ℂ) =ᵐ[volume]
      Set.indicator (Set.Ico (0 : ℝ) 1) (fun ξ ↦ (Lp.fourierTransformₗᵢ ℝ ℂ f) (ξ + k)) := by
  rw [shiftedSliceLp_def, fourier_modulateLp]
  have htr := Gabor.coeFn_translateLp (-(k : ℝ)) (Lp.fourierTransformₗᵢ ℝ ℂ (freqSliceLp k f))
  have hmp := (measurePreserving_add_right (volume : Measure ℝ) (k : ℝ)).quasiMeasurePreserving
  have hshift := hmp.ae_eq_comp (coeFn_fourier_freqSliceLp k f)
  filter_upwards [htr, hshift] with ξ h1 h2
  dsimp only [Function.comp_apply] at h2
  rw [h1, Gabor.translateFun_apply, sub_neg_eq_add, h2]
  have hmem : ξ + (k : ℝ) ∈ Set.Ico (k : ℝ) ((k : ℝ) + 1) ↔ ξ ∈ Set.Ico (0 : ℝ) 1 := by
    simp only [Set.mem_Ico]; constructor <;> intro ⟨a, b⟩ <;> exact ⟨by linarith, by linarith⟩
  by_cases hξ : ξ ∈ Set.Ico (0 : ℝ) 1
  · rw [Set.indicator_of_mem (hmem.mpr hξ), Set.indicator_of_mem hξ]
  · rw [Set.indicator_of_notMem (mt hmem.mp hξ), Set.indicator_of_notMem hξ]

/-- Each modulated slice `shiftedSliceLp k f` belongs to $PW_1 = \mathrm{PW}([0, 1])$. -/
theorem isPaleyWienerOn_shiftedSliceLp (k : ℤ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    Lp.IsPaleyWienerOn (Set.Icc (0 : ℝ) 1) (shiftedSliceLp k f) := by
  rw [Lp.isPaleyWienerOn_iff]
  filter_upwards [coeFn_fourier_shiftedSliceLp k f] with ξ hξ hnot
  have hnot_ico : ξ ∉ Set.Ico (0 : ℝ) 1 := fun hm ↦ hnot (Set.Ico_subset_Icc_self hm)
  change (Lp.fourierTransformₗᵢ ℝ ℂ (shiftedSliceLp k f) : ℝ → ℂ) ξ = 0
  rw [hξ, Set.indicator_of_notMem hnot_ico]

/-- Entire-extension relation $h_k(z) = e^{-2\pi i k z} f_k(z)$ for all `z : ℂ`. -/
theorem intervalPaleyWienerExt_shiftedSliceLp (k : ℤ) (f : Lp ℂ 2 (volume : Measure ℝ)) (z : ℂ) :
    Lp.intervalPaleyWienerExt 0 1 (shiftedSliceLp k f) z =
      Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * z) *
        Lp.intervalPaleyWienerExt (k : ℝ) ((k : ℝ) + 1) f z := by
  rw [Lp.intervalPaleyWienerExt_apply, Lp.intervalPaleyWienerExt_apply,
    ← Measure.restrict_congr_set Ico_ae_eq_Icc, ← Measure.restrict_congr_set Ico_ae_eq_Icc]
  have h1 : ∫ ξ in Set.Ico (0 : ℝ) 1, (Lp.fourierTransformₗᵢ ℝ ℂ (shiftedSliceLp k f) ξ) *
        Complex.exp (2 * Real.pi * Complex.I * z * (ξ : ℂ)) =
      ∫ ξ in Set.Ico (0 : ℝ) 1, (Lp.fourierTransformₗᵢ ℝ ℂ f (ξ + (k : ℝ))) *
        Complex.exp (2 * Real.pi * Complex.I * z * (ξ : ℂ)) := by
    refine setIntegral_congr_ae measurableSet_Ico ?_
    filter_upwards [coeFn_fourier_shiftedSliceLp k f] with ξ hξ hmem
    rw [hξ, Set.indicator_of_mem hmem]
  have hpre : (fun ξ : ℝ ↦ ξ + (k : ℝ)) ⁻¹' Set.Ico (k : ℝ) ((k : ℝ) + 1) = Set.Ico (0 : ℝ) 1 :=
    Set.ext fun ξ ↦ by
      simp only [Set.mem_preimage, Set.mem_Ico]
      exact ⟨fun ⟨a, b⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨a, b⟩ ↦ ⟨by linarith, by linarith⟩⟩
  rw [h1]; symm
  rw [← integral_const_mul,
    ← (measurePreserving_add_right volume (k : ℝ)).setIntegral_preimage_emb
      (measurableEmbedding_addRight (k : ℝ)), hpre]
  refine setIntegral_congr_fun measurableSet_Ico fun ξ _ ↦ ?_
  rw [mul_comm (Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * z)), mul_assoc,
    ← Complex.exp_add]
  congr 2; push_cast; ring

private lemma disjoint_Ico_int {j k : ℤ} (hjk : j ≠ k) :
    Disjoint (Set.Ico (j : ℝ) ((j : ℝ) + 1)) (Set.Ico (k : ℝ) ((k : ℝ) + 1)) := by
  rw [Set.disjoint_left]
  intro ξ hj hk
  rcases lt_or_gt_of_ne hjk with hlt | hgt
  · have hle : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
    linarith [hj.2, hk.1]
  · have hle : (k : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hgt
    linarith [hk.2, hj.1]

private lemma iUnion_Ico_int : (⋃ k : ℤ, Set.Ico (k : ℝ) ((k : ℝ) + 1)) = Set.univ := by
  ext ξ; simp only [Set.mem_iUnion, Set.mem_Ico, Set.mem_univ, iff_true]
  exact ⟨⌊ξ⌋, Int.floor_le ξ, Int.lt_floor_add_one ξ⟩

/-- Distinct frequency slices are mutually orthogonal in $L^2(\mathbb{R}, \mathbb{C})$. -/
theorem inner_freqSliceLp_eq_zero {j k : ℤ} (hjk : j ≠ k) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    ⟪freqSliceLp j f, freqSliceLp k f⟫_ℂ = 0 := by
  rw [← (Lp.fourierTransformₗᵢ ℝ ℂ).inner_map_map, L2.inner_def]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [coeFn_fourier_freqSliceLp j f, coeFn_fourier_freqSliceLp k f] with ξ hj hk
  rw [RCLike.inner_apply, hj, hk]
  by_cases hmem : ξ ∈ Set.Ico (j : ℝ) ((j : ℝ) + 1)
  · have hnot : ξ ∉ Set.Ico (k : ℝ) ((k : ℝ) + 1) :=
      Set.disjoint_left.mp (disjoint_Ico_int hjk) hmem
    simp [Set.indicator_of_notMem hnot]
  · simp [Set.indicator_of_notMem hmem]

/-- Projection inner product identity `⟪freqSliceLp k f, f⟫_ℂ = ‖freqSliceLp k f‖ ^ 2`. -/
theorem inner_freqSliceLp_self_right (k : ℤ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    ⟪freqSliceLp k f, f⟫_ℂ = ((‖freqSliceLp k f‖ ^ 2 : ℝ) : ℂ) := by
  have hnorm : ((‖(Lp.fourierTransformₗᵢ ℝ ℂ) (freqSliceLp k f)‖ ^ 2 : ℝ) : ℂ) =
      ⟪(Lp.fourierTransformₗᵢ ℝ ℂ) (freqSliceLp k f),
        (Lp.fourierTransformₗᵢ ℝ ℂ) (freqSliceLp k f)⟫_ℂ :=
    Complex.ext (by simp) (by simp)
  rw [← (Lp.fourierTransformₗᵢ ℝ ℂ).inner_map_map, L2.inner_def,
    ← (Lp.fourierTransformₗᵢ ℝ ℂ).norm_map, hnorm, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_fourier_freqSliceLp k f] with ξ hξ
  rw [RCLike.inner_apply, RCLike.inner_apply, hξ]
  by_cases hmem : ξ ∈ Set.Ico (k : ℝ) ((k : ℝ) + 1)
  · simp [Set.indicator_of_mem hmem]
  · simp [Set.indicator_of_notMem hmem]

private lemma norm_sq_Lp_eq_integral (g : Lp ℂ 2 (volume : Measure ℝ)) :
    ‖g‖ ^ 2 = ∫ ξ : ℝ, ‖g ξ‖ ^ 2 := by
  have hre : ‖g‖ ^ 2 = RCLike.re ⟪g, g⟫_ℂ := (inner_self_eq_norm_sq (𝕜 := ℂ) g).symm
  rw [hre, L2.inner_def, ← integral_re (L2.integrable_inner g g)]
  exact integral_congr_ae (.of_forall fun x ↦ inner_self_eq_norm_sq (𝕜 := ℂ) (g x))

private lemma norm_sq_freqSliceLp_eq_integral (k : ℤ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    ‖freqSliceLp k f‖ ^ 2 =
      ∫ ξ in Set.Ico (k : ℝ) ((k : ℝ) + 1), ‖(Lp.fourierTransformₗᵢ ℝ ℂ f) ξ‖ ^ 2 := by
  rw [← (Lp.fourierTransformₗᵢ ℝ ℂ).norm_map, norm_sq_Lp_eq_integral,
    ← integral_indicator measurableSet_Ico]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_fourier_freqSliceLp k f] with ξ hξ
  rw [hξ]; by_cases hmem : ξ ∈ Set.Ico (k : ℝ) ((k : ℝ) + 1) <;> simp [hmem]

/-- Parseval identity: $\|f\|^2 = \sum_{k \in \mathbb{Z}} \|f_k\|^2$. -/
theorem hasSum_norm_sq_freqSliceLp (f : Lp ℂ 2 (volume : Measure ℝ)) :
    HasSum (fun k : ℤ ↦ ‖freqSliceLp k f‖ ^ 2) (‖f‖ ^ 2) := by
  have hint : Integrable (fun ξ : ℝ ↦ ‖(Lp.fourierTransformₗᵢ ℝ ℂ f) ξ‖ ^ 2) volume :=
    (Lp.memLp (Lp.fourierTransformₗᵢ ℝ ℂ f)).norm.integrable_sq
  have hsum := MeasureTheory.hasSum_integral_iUnion (μ := (volume : Measure ℝ))
    (s := fun k : ℤ ↦ Set.Ico (k : ℝ) ((k : ℝ) + 1)) (fun _ ↦ measurableSet_Ico)
    (fun _ _ h ↦ disjoint_Ico_int h) (by rw [iUnion_Ico_int]; exact hint.integrableOn)
  rw [iUnion_Ico_int, Measure.restrict_univ, ← norm_sq_Lp_eq_integral,
    (Lp.fourierTransformₗᵢ ℝ ℂ).norm_map] at hsum
  simpa only [norm_sq_freqSliceLp_eq_integral] using hsum

/-- Strong $L^2$-convergence of the frequency slicing decomposition:
`HasSum (fun k : ℤ ↦ freqSliceLp k f) f`. -/
theorem hasSum_freqSliceLp (f : Lp ℂ 2 (volume : Measure ℝ)) :
    HasSum (fun k : ℤ ↦ freqSliceLp k f) f := by
  rw [HasSum, tendsto_iff_norm_sub_tendsto_zero]
  have hsq : ∀ s : Finset ℤ,
      ‖(∑ k ∈ s, freqSliceLp k f) - f‖ ^ 2 = ‖f‖ ^ 2 - ∑ k ∈ s, ‖freqSliceLp k f‖ ^ 2 := by
    intro s
    have hnorm_sum : ‖∑ k ∈ s, freqSliceLp k f‖ ^ 2 = ∑ k ∈ s, ‖freqSliceLp k f‖ ^ 2 := by
      have hinner_self : ⟪∑ k ∈ s, freqSliceLp k f, ∑ k ∈ s, freqSliceLp k f⟫_ℂ =
          ((∑ k ∈ s, ‖freqSliceLp k f‖ ^ 2 : ℝ) : ℂ) := by
        rw [sum_inner]; push_cast
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [inner_sum, Finset.sum_eq_single j (fun k _ hkj ↦ inner_freqSliceLp_eq_zero hkj.symm f)
          (fun h ↦ False.elim (h hj))]
        exact Complex.ext (by simp) (by simp)
      have hre := congrArg Complex.re hinner_self
      rwa [← RCLike.re_to_complex, inner_self_eq_norm_sq (𝕜 := ℂ), Complex.ofReal_re] at hre
    have hinner : ⟪∑ k ∈ s, freqSliceLp k f, f⟫_ℂ = ((∑ k ∈ s, ‖freqSliceLp k f‖ ^ 2 : ℝ) : ℂ) := by
      rw [sum_inner, Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun k _ ↦ inner_freqSliceLp_self_right k f
    rw [norm_sub_sq (𝕜 := ℂ), hnorm_sum, hinner, RCLike.re_to_complex, Complex.ofReal_re]
    ring
  have h0 : Tendsto (fun s : Finset ℤ ↦ ‖f‖ ^ 2 - ∑ k ∈ s, ‖freqSliceLp k f‖ ^ 2)
      (SummationFilter.unconditional ℤ).filter (𝓝 (0 : ℝ)) := by
    have h := (tendsto_const_nhds (x := ‖f‖ ^ 2)).sub (hasSum_norm_sq_freqSliceLp f)
    rwa [sub_self] at h
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp h0
  rw [Real.sqrt_zero] at hsqrt
  refine hsqrt.congr fun s ↦ ?_
  simp only [Function.comp_apply, ← hsq s, Real.sqrt_sq (norm_nonneg _)]

/-! ### 3. Frame coefficients and Plancherel / residue calculation -/

/-- Normalized Gabor frame coefficient at $\beta = 1$:
$c_{m,n} = \frac{1}{2\pi i}\langle g_{m,n}, f \rangle_{\mathbb{C}} =
\frac{1}{2\pi i}\int_{\mathbb{R}} f(t)\,\frac{e^{-2\pi i n t}}{t - \alpha m + i w}\,dt$. -/
def cauchyFrameCoeff (α w : ℝ) (hw : w ≠ 0) (f : Lp ℂ 2 (volume : Measure ℝ)) (m n : ℤ) : ℂ :=
  (2 * Real.pi * Complex.I)⁻¹ *
    ⟪gaborSystemLp (cauchyKernelLp (w : ℂ) (by simpa using hw)) α 1 (m, n), f⟫_ℂ

theorem cauchyFrameCoeff_def (α w : ℝ) (hw : w ≠ 0) (f : Lp ℂ 2 (volume : Measure ℝ))
    (m n : ℤ) :
    cauchyFrameCoeff α w hw f m n =
      (2 * Real.pi * Complex.I)⁻¹ *
        ⟪gaborSystemLp (cauchyKernelLp (w : ℂ) (by simpa using hw)) α 1 (m, n), f⟫_ℂ := by rfl

@[simp, grind =] theorem cauchyFrameCoeff_apply (α w : ℝ) (hw : w ≠ 0)
    (f : Lp ℂ 2 (volume : Measure ℝ)) (m n : ℤ) :
    cauchyFrameCoeff α w hw f m n =
      (2 * Real.pi * Complex.I)⁻¹ *
        ⟪gaborSystemLp (cauchyKernelLp (w : ℂ) (by simpa using hw)) α 1 (m, n), f⟫_ℂ := by rfl

/-- Exact scaling relation between `‖⟪g_{m,n}, f⟫_ℂ‖ ^ 2` and `‖cauchyFrameCoeff‖ ^ 2`. -/
theorem norm_cauchyFrameCoeff_sq (α w : ℝ) (hw : w ≠ 0) (f : Lp ℂ 2 (volume : Measure ℝ))
    (m n : ℤ) :
    4 * Real.pi ^ 2 * ‖cauchyFrameCoeff α w hw f m n‖ ^ 2 =
      ‖⟪gaborSystemLp (cauchyKernelLp (w : ℂ) (by simpa using hw)) α 1 (m, n), f⟫_ℂ‖ ^ 2 := by
  rw [cauchyFrameCoeff_apply, norm_mul, norm_inv, norm_mul, norm_mul, Complex.norm_ofNat,
    Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, mul_pow,
    inv_pow, mul_pow, ← mul_assoc]
  have hpi : (2 : ℝ) ^ 2 * Real.pi ^ 2 ≠ 0 := by positivity
  have h4 : (4 : ℝ) * Real.pi ^ 2 = (2 : ℝ) ^ 2 * Real.pi ^ 2 := by ring
  rw [h4, mul_inv_cancel₀ hpi, one_mul]

/-- Explicit integral formula for `cauchyFrameCoeff`. -/
theorem cauchyFrameCoeff_eq_integral (α w : ℝ) (hw : w ≠ 0) (f : Lp ℂ 2 (volume : Measure ℝ))
    (m n : ℤ) :
    cauchyFrameCoeff α w hw f m n =
      (2 * Real.pi * Complex.I)⁻¹ *
        ∫ t : ℝ, f t *
          (Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (t : ℂ)) /
            ((t : ℂ) - (α : ℂ) * (m : ℂ) + Complex.I * (w : ℂ))) := by
  rw [cauchyFrameCoeff_apply, gaborSystemLp_apply, L2.inner_def]
  congr 1
  refine integral_congr_ae ?_
  have hw' : (w : ℂ).re ≠ 0 := by simpa using hw
  have htf := Gabor.coeFn_timeFreqShiftLp_toLp (α * m) (1 * n) (memLp_two_cauchyKernel hw')
  rw [← cauchyKernelLp_def (w : ℂ) hw'] at htf
  filter_upwards [htf] with t ht
  rw [RCLike.inner_apply, ht, Gabor.timeFreqShiftFun_apply, cauchyKernel_apply]
  congr 1
  rw [map_mul, ← Complex.exp_conj, map_inv₀, map_sub]
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat, one_mul,
    neg_mul, sub_neg_eq_add, div_eq_mul_inv]
  congr 1
  · congr 1; push_cast; ring
  · congr 1; push_cast; ring

/-- Phase-adjusted frame coefficients $d_{m,n} = c_{m,n} e^{2\pi i n \alpha m}$. -/
def dCoeff (α w : ℝ) (hw : w ≠ 0) (f : Lp ℂ 2 (volume : Measure ℝ)) (m n : ℤ) : ℂ :=
  cauchyFrameCoeff α w hw f m n * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (α * m : ℝ))

theorem dCoeff_def (α w : ℝ) (hw : w ≠ 0) (f : Lp ℂ 2 (volume : Measure ℝ)) (m n : ℤ) :
    dCoeff α w hw f m n =
      cauchyFrameCoeff α w hw f m n *
        Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (α * m : ℝ)) := by rfl

@[simp, grind =] theorem dCoeff_apply (α w : ℝ) (hw : w ≠ 0) (f : Lp ℂ 2 (volume : Measure ℝ))
    (m n : ℤ) :
    dCoeff α w hw f m n =
      cauchyFrameCoeff α w hw f m n *
        Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (α * m : ℝ)) := by rfl

/-- `dCoeff` has the same modulus as `cauchyFrameCoeff`. -/
theorem norm_dCoeff (α w : ℝ) (hw : w ≠ 0) (f : Lp ℂ 2 (volume : Measure ℝ)) (m n : ℤ) :
    ‖dCoeff α w hw f m n‖ = ‖cauchyFrameCoeff α w hw f m n‖ := by
  rw [dCoeff_apply, norm_mul,
    show 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * ((α * (m : ℝ) : ℝ) : ℂ) =
      ((2 * Real.pi * (n : ℝ) * (α * (m : ℝ)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, mul_one]

/-- Shifted-slice sample values $\omega_{m,k} = h_k(\alpha m - i w) e^{2\pi i \alpha m k}$. -/
def omegaCoeff (α w : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) (m k : ℤ) : ℂ :=
  Lp.intervalPaleyWienerExt 0 1 (shiftedSliceLp k f) ((α * m : ℝ) - Complex.I * w) *
    Complex.exp (2 * Real.pi * Complex.I * (α * m : ℝ) * (k : ℂ))

theorem omegaCoeff_def (α w : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) (m k : ℤ) :
    omegaCoeff α w f m k =
      Lp.intervalPaleyWienerExt 0 1 (shiftedSliceLp k f) ((α * m : ℝ) - Complex.I * w) *
        Complex.exp (2 * Real.pi * Complex.I * (α * m : ℝ) * (k : ℂ)) := by rfl

@[simp, grind =] theorem omegaCoeff_apply (α w : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) (m k : ℤ) :
    omegaCoeff α w f m k =
      Lp.intervalPaleyWienerExt 0 1 (shiftedSliceLp k f) ((α * m : ℝ) - Complex.I * w) *
        Complex.exp (2 * Real.pi * Complex.I * (α * m : ℝ) * (k : ℂ)) := by rfl

/-- Modulus identity `‖omegaCoeff α w f m k‖ = ‖h_k(α m - i w)‖`. -/
theorem norm_omegaCoeff (α w : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) (m k : ℤ) :
    ‖omegaCoeff α w f m k‖ =
      ‖Lp.intervalPaleyWienerExt 0 1 (shiftedSliceLp k f) ((α * m : ℝ) - Complex.I * w)‖ := by
  rw [omegaCoeff_apply, norm_mul,
    show 2 * (Real.pi : ℂ) * Complex.I * ((α * (m : ℝ) : ℝ) : ℂ) * (k : ℂ) =
      ((2 * Real.pi * (α * (m : ℝ)) * (k : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, mul_one]

/-- Exact Plancherel / residue evaluation of the slice frame coefficient (`\label{9}` with the
clockwise lower-half-plane contour sign). -/
theorem cauchyFrameCoeff_freqSliceLp {α w : ℝ} (hw : 0 < w) (f : Lp ℂ 2 (volume : Measure ℝ))
    (m n k : ℤ) :
    cauchyFrameCoeff α w hw.ne' (freqSliceLp k f) m n =
      if k < n then
        -(Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (α * m : ℝ)) *
          Lp.intervalPaleyWienerExt 0 1 (shiftedSliceLp k f) ((α * m : ℝ) - Complex.I * w) *
          Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (α * m : ℝ)) *
          Complex.exp (2 * Real.pi * w * ((k : ℂ) - n)))
      else 0 := by
  have hw' : (w : ℂ).re ≠ 0 := by simpa using hw.ne'
  have hpiI : (2 : ℂ) * (Real.pi : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  rw [cauchyFrameCoeff_apply, gaborSystemLp_apply, ← (Lp.fourierTransformₗᵢ ℝ ℂ).inner_map_map,
    Gabor.fourierTransform_timeFreqShiftLp, one_mul, L2.inner_def]
  have hFatom : (⇑(Complex.exp (2 * Real.pi * Complex.I * (α * m : ℝ) * (n : ℝ)) •
        Gabor.timeFreqShiftLp (n : ℝ) (-(α * m : ℝ))
          (Lp.fourierTransformₗᵢ ℝ ℂ (cauchyKernelLp (w : ℂ) hw'))) : ℝ → ℂ) =ᵐ[volume]
      fun ξ ↦ Complex.exp (2 * Real.pi * Complex.I * (α * m : ℝ) * (n : ℝ)) *
        (Complex.exp (2 * Real.pi * Complex.I * (-(α * m : ℝ)) * (ξ : ℂ)) *
          oneSidedExpNeg w (ξ - n)) := by
    have h1 := Lp.coeFn_smul
      (Complex.exp (2 * Real.pi * Complex.I * (α * m : ℝ) * (n : ℝ)))
      (Gabor.timeFreqShiftLp (n : ℝ) (-(α * m : ℝ))
        (Lp.fourierTransformₗᵢ ℝ ℂ (cauchyKernelLp (w : ℂ) hw')))
    have h2 := Gabor.coeFn_timeFreqShiftLp (n : ℝ) (-(α * m : ℝ))
      (Lp.fourierTransformₗᵢ ℝ ℂ (cauchyKernelLp (w : ℂ) hw'))
    have h3 := (measurePreserving_sub_right (volume : Measure ℝ) (n : ℝ)
      ).quasiMeasurePreserving.ae_eq_comp (coeFn_fourier_cauchyKernelLp hw)
    filter_upwards [h1, h2, h3] with ξ ha hb hc
    dsimp only [Function.comp_apply] at hc
    rw [ha, Pi.smul_apply, smul_eq_mul, hb, Gabor.timeFreqShiftFun_apply, hc, Complex.ofReal_neg]
  have hint : ∫ ξ : ℝ, ⟪(Complex.exp (2 * Real.pi * Complex.I * (α * m : ℝ) * (n : ℝ)) •
        Gabor.timeFreqShiftLp (n : ℝ) (-(α * m : ℝ))
          (Lp.fourierTransformₗᵢ ℝ ℂ (cauchyKernelLp (w : ℂ) hw'))) ξ,
        (Lp.fourierTransformₗᵢ ℝ ℂ (freqSliceLp k f)) ξ⟫_ℂ =
      ∫ ξ in Set.Ico (k : ℝ) ((k : ℝ) + 1),
        (if ξ < (n : ℝ) then
          -(2 * Real.pi * Complex.I) *
            Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (α * m : ℝ)) *
            Complex.exp (-2 * Real.pi * w * (n : ℂ)) *
            ((Lp.fourierTransformₗᵢ ℝ ℂ f ξ) *
              Complex.exp (2 * Real.pi * Complex.I * ((α * m : ℝ) - Complex.I * w) * (ξ : ℂ)))
        else 0) := by
    rw [← integral_indicator measurableSet_Ico]
    refine integral_congr_ae ?_
    filter_upwards [hFatom, coeFn_fourier_freqSliceLp k f] with ξ hfa hfk
    rw [RCLike.inner_apply, hfa, hfk]
    by_cases hmem : ξ ∈ Set.Ico (k : ℝ) ((k : ℝ) + 1)
    · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem, oneSidedExpNeg_apply]
      by_cases hlt : ξ < (n : ℝ)
      · have hsub : ξ - (n : ℝ) < 0 := sub_lt_zero.mpr hlt
        simp only [hsub, hlt, ↓reduceIte, map_mul, map_neg, ← Complex.exp_conj, Complex.conj_I,
          Complex.conj_ofReal, map_ofNat]
        have hexp :
            Complex.exp (2 * Real.pi * -Complex.I * ((α * (m : ℝ) : ℝ) : ℂ) * (n : ℂ)) *
              (Complex.exp (2 * Real.pi * -Complex.I * -((α * (m : ℝ) : ℝ) : ℂ) * (ξ : ℂ)) *
                Complex.exp (2 * Real.pi * (w : ℂ) * ((ξ - (n : ℝ) : ℝ) : ℂ))) =
            Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * ((α * (m : ℝ) : ℝ) : ℂ)) *
              Complex.exp (-2 * Real.pi * (w : ℂ) * (n : ℂ)) *
              Complex.exp (2 * Real.pi * Complex.I *
                (((α * (m : ℝ) : ℝ) : ℂ) - Complex.I * (w : ℂ)) * (ξ : ℂ)) := by
          rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
          congr 1; push_cast
          linear_combination 2 * (Real.pi : ℂ) * (w : ℂ) * (ξ : ℂ) * Complex.I_sq
        calc (Lp.fourierTransformₗᵢ ℝ ℂ f ξ) *
              (Complex.exp (2 * Real.pi * -Complex.I * ((α * (m : ℝ) : ℝ) : ℂ) * (n : ℂ)) *
                (Complex.exp (2 * Real.pi * -Complex.I * -((α * (m : ℝ) : ℝ) : ℂ) * (ξ : ℂ)) *
                  (2 * Real.pi * -Complex.I *
                    Complex.exp (2 * Real.pi * (w : ℂ) * ((ξ - (n : ℝ) : ℝ) : ℂ)))))
            = -(2 * Real.pi * Complex.I) *
              (Complex.exp (2 * Real.pi * -Complex.I * ((α * (m : ℝ) : ℝ) : ℂ) * (n : ℂ)) *
                (Complex.exp (2 * Real.pi * -Complex.I * -((α * (m : ℝ) : ℝ) : ℂ) * (ξ : ℂ)) *
                  Complex.exp (2 * Real.pi * (w : ℂ) * ((ξ - (n : ℝ) : ℝ) : ℂ)))) *
              (Lp.fourierTransformₗᵢ ℝ ℂ f ξ) := by ring
          _ = _ := by rw [hexp]; ring
      · have hnsub : ¬(ξ - (n : ℝ) < 0) := by linarith
        simp [hnsub, hlt]
    · simp [Set.indicator_of_notMem hmem]
  rw [hint]
  split_ifs with hkn
  · have hlt_all : ∀ ξ ∈ Set.Ico (k : ℝ) ((k : ℝ) + 1), ξ < (n : ℝ) := fun ξ hξ ↦
      lt_of_lt_of_le hξ.2 (by exact_mod_cast Int.add_one_le_iff.mpr hkn)
    have hcongr : ∫ ξ in Set.Ico (k : ℝ) ((k : ℝ) + 1),
          (if ξ < (n : ℝ) then
            -(2 * Real.pi * Complex.I) *
              Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (α * m : ℝ)) *
              Complex.exp (-2 * Real.pi * w * (n : ℂ)) *
              ((Lp.fourierTransformₗᵢ ℝ ℂ f ξ) *
                Complex.exp (2 * Real.pi * Complex.I * ((α * m : ℝ) - Complex.I * w) * (ξ : ℂ)))
          else 0) =
        (-(2 * Real.pi * Complex.I) *
          Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (α * m : ℝ)) *
          Complex.exp (-2 * Real.pi * w * (n : ℂ))) *
        Lp.intervalPaleyWienerExt (k : ℝ) ((k : ℝ) + 1) f ((α * m : ℝ) - Complex.I * w) := by
      rw [Lp.intervalPaleyWienerExt_apply, ← Measure.restrict_congr_set Ico_ae_eq_Icc,
        ← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ico fun ξ hξ ↦ by simp [hlt_all ξ hξ]
    rw [hcongr]
    have hshift := intervalPaleyWienerExt_shiftedSliceLp k f ((α * m : ℝ) - Complex.I * w)
    have hexp_inv :
        Lp.intervalPaleyWienerExt (k : ℝ) ((k : ℝ) + 1) f ((α * m : ℝ) - Complex.I * w) =
          Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * ((α * m : ℝ) - Complex.I * w)) *
            Lp.intervalPaleyWienerExt 0 1 (shiftedSliceLp k f) ((α * m : ℝ) - Complex.I * w) := by
      rw [hshift, ← mul_assoc, ← Complex.exp_add,
        show 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (((α * (m : ℝ) : ℝ) : ℂ) - Complex.I * w) +
          -2 * Real.pi * Complex.I * (k : ℂ) * (((α * (m : ℝ) : ℝ) : ℂ) - Complex.I * w) = 0 by
            ring,
        Complex.exp_zero, one_mul]
    rw [hexp_inv]
    have hcombine :
        Complex.exp (-2 * Real.pi * (w : ℂ) * (n : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) *
            (((α * (m : ℝ) : ℝ) : ℂ) - Complex.I * (w : ℂ))) =
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * ((α * (m : ℝ) : ℝ) : ℂ)) *
          Complex.exp (2 * Real.pi * (w : ℂ) * ((k : ℂ) - (n : ℂ))) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1
      linear_combination -2 * (Real.pi : ℂ) * (k : ℂ) * (w : ℂ) * Complex.I_sq
    calc (2 * Real.pi * Complex.I)⁻¹ *
          (-(2 * Real.pi * Complex.I) *
            Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (α * m : ℝ)) *
            Complex.exp (-2 * Real.pi * w * (n : ℂ)) *
            (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * ((α * m : ℝ) - Complex.I * w)) *
              Lp.intervalPaleyWienerExt 0 1 (shiftedSliceLp k f)
                ((α * m : ℝ) - Complex.I * w)))
        = -(((2 * Real.pi * Complex.I)⁻¹ * (2 * Real.pi * Complex.I)) *
            Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (α * m : ℝ)) *
            Lp.intervalPaleyWienerExt 0 1 (shiftedSliceLp k f) ((α * m : ℝ) - Complex.I * w) *
            (Complex.exp (-2 * Real.pi * w * (n : ℂ)) *
              Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) *
                ((α * m : ℝ) - Complex.I * w)))) := by ring
      _ = _ := by rw [inv_mul_cancel₀ hpiI, one_mul, hcombine]; ring
  · have hge_all : ∀ ξ ∈ Set.Ico (k : ℝ) ((k : ℝ) + 1), ¬(ξ < (n : ℝ)) := fun ξ hξ ↦ by
      have hnk : (n : ℝ) ≤ (k : ℝ) := by exact_mod_cast not_lt.mp hkn
      linarith [hξ.1]
    have hzero : ∫ ξ in Set.Ico (k : ℝ) ((k : ℝ) + 1),
        (if ξ < (n : ℝ) then
          -(2 * Real.pi * Complex.I) *
            Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (α * m : ℝ)) *
            Complex.exp (-2 * Real.pi * w * (n : ℂ)) *
            ((Lp.fourierTransformₗᵢ ℝ ℂ f ξ) *
              Complex.exp (2 * Real.pi * Complex.I * ((α * m : ℝ) - Complex.I * w) * (ξ : ℂ)))
        else 0) = 0 := by
      rw [setIntegral_congr_fun measurableSet_Ico (g := fun _ ↦ (0 : ℂ)) fun ξ hξ ↦ by
        simp [hge_all ξ hξ], integral_zero]
    rw [hzero, mul_zero]

/-- Concrete sign witness on the genuine $PW_1$ function `pwKernelLp 1 zero_lt_one 0`:
for $m = 0, n = 1, k = 0$ and $w > 0$, the slice coefficient $\frac{1}{2\pi i}\langle f_0,
g_{0,1}\rangle$ is strictly negative (specifically `-(e^{-2π w} h_0(-i w))`), confirming the
clockwise contour minus sign relative to `\eqref{9}`. -/
theorem cauchyFrameCoeff_pwKernelLp_one_zero_neg (α : ℝ) {w : ℝ} (hw : 0 < w) :
    let f₀ := pwKernelLp 1 zero_lt_one 0
    cauchyFrameCoeff α w hw.ne' (freqSliceLp 0 f₀) 0 1 =
      -(Complex.exp (-2 * Real.pi * w) *
        Lp.intervalPaleyWienerExt 0 1 (shiftedSliceLp 0 f₀) (-Complex.I * w)) ∧
    cauchyFrameCoeff α w hw.ne' (freqSliceLp 0 f₀) 0 1 ≠
      Complex.exp (-2 * Real.pi * w) *
        Lp.intervalPaleyWienerExt 0 1 (shiftedSliceLp 0 f₀) (-Complex.I * w) := by
  intro f₀
  have hcoeff := cauchyFrameCoeff_freqSliceLp (α := α) hw f₀ 0 1 0
  have h1 : cauchyFrameCoeff α w hw.ne' (freqSliceLp 0 f₀) 0 1 =
      -(Complex.exp (-2 * Real.pi * w) *
        Lp.intervalPaleyWienerExt 0 1 (shiftedSliceLp 0 f₀) (-Complex.I * w)) := by
    rw [hcoeff]
    simp only [Int.zero_lt_one, ↓reduceIte, Int.cast_zero, Int.cast_one, mul_zero,
      Complex.ofReal_zero, zero_sub, Complex.exp_zero, one_mul, mul_one,
      show 2 * (Real.pi : ℂ) * (w : ℂ) * (-1 : ℂ) = -2 * Real.pi * w by ring]
    ring_nf
  refine ⟨h1, ?_⟩
  rw [h1]
  have hshift0 : shiftedSliceLp 0 f₀ = f₀ := by
    rw [shiftedSliceLp_def, freqSliceLp_def, Int.cast_zero, neg_zero, Gabor.modulateLp_zero,
      zero_add, Lp.paleyWienerProj_eq_self_iff]
    exact isPaleyWienerOn_pwKernelLp zero_lt_one 0
  have heval_pos : 0 < (Lp.intervalPaleyWienerExt 0 1 f₀ (-Complex.I * w)).re := by
    rw [Lp.intervalPaleyWienerExt_apply]
    have hcongr : ∫ ξ in Set.Icc (0 : ℝ) 1, (Lp.fourierTransformₗᵢ ℝ ℂ f₀ ξ) *
          Complex.exp (2 * Real.pi * Complex.I * (-Complex.I * w) * (ξ : ℂ)) =
        ((∫ ξ in Set.Icc (0 : ℝ) 1, Real.exp (2 * Real.pi * w * ξ) : ℝ) : ℂ) := by
      have hint_exp : IntegrableOn (fun ξ : ℝ ↦ Real.exp (2 * Real.pi * w * ξ))
          (Set.Icc (0 : ℝ) 1) :=
        (by fun_prop : Continuous fun ξ : ℝ ↦
          Real.exp (2 * Real.pi * w * ξ)).continuousOn.integrableOn_Icc
      have hcoe : ((∫ ξ in Set.Icc (0 : ℝ) 1, Real.exp (2 * Real.pi * w * ξ) : ℝ) : ℂ) =
          ∫ ξ in Set.Icc (0 : ℝ) 1, ((Real.exp (2 * Real.pi * w * ξ) : ℝ) : ℂ) := by
        simpa only [Complex.ofRealCLM_apply] using
          (Complex.ofRealCLM.integral_comp_comm hint_exp).symm
      rw [hcoe]
      refine setIntegral_congr_ae measurableSet_Icc ?_
      filter_upwards [coeFn_fourier_pwKernelLp zero_lt_one 0] with ξ hξ hmem
      rw [hξ, Set.indicator_of_mem hmem]
      simp only [Int.cast_zero, zero_div, zpow_zero, Complex.ofReal_one, inv_one, one_mul,
        Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, Complex.ofReal_exp]
      congr 1; push_cast
      linear_combination -2 * (Real.pi : ℂ) * (w : ℂ) * (ξ : ℂ) * Complex.I_sq
    rw [hcongr, Complex.ofReal_re]
    have hint_exp : IntegrableOn (fun ξ : ℝ ↦ Real.exp (2 * Real.pi * w * ξ))
        (Set.Icc (0 : ℝ) 1) :=
      (by fun_prop : Continuous fun ξ : ℝ ↦
        Real.exp (2 * Real.pi * w * ξ)).continuousOn.integrableOn_Icc
    have hge : ∫ _ξ in Set.Icc (0 : ℝ) 1, (1 : ℝ) ≤
        ∫ ξ in Set.Icc (0 : ℝ) 1, Real.exp (2 * Real.pi * w * ξ) :=
      setIntegral_mono_on (integrableOn_const (by simp)) hint_exp
        measurableSet_Icc fun ξ hξ ↦ Real.one_le_exp (by positivity [hξ.1])
    have h1_int : ∫ _ξ in Set.Icc (0 : ℝ) 1, (1 : ℝ) = 1 := by simp
    linarith
  intro heq
  have hzero : Complex.exp (-2 * Real.pi * w) *
      Lp.intervalPaleyWienerExt 0 1 f₀ (-Complex.I * w) = 0 := by
    rw [hshift0] at heq
    have h2 : (2 : ℂ) * (Complex.exp (-2 * Real.pi * w) *
        Lp.intervalPaleyWienerExt 0 1 f₀ (-Complex.I * w)) = 0 := by
      linear_combination -heq
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  have hf0_zero := (mul_eq_zero.mp hzero).resolve_left (Complex.exp_ne_zero _)
  rw [hf0_zero, Complex.zero_re] at heval_pos
  exact lt_irrefl 0 heval_pos

/-- Unconditional series expansion of `cauchyFrameCoeff` over frequency slices. -/
theorem hasSum_cauchyFrameCoeff_freqSliceLp {α w : ℝ} (hw : w ≠ 0)
    (f : Lp ℂ 2 (volume : Measure ℝ)) (m n : ℤ) :
    HasSum (fun k : ℤ ↦ cauchyFrameCoeff α w hw (freqSliceLp k f) m n)
      (cauchyFrameCoeff α w hw f m n) := by
  let g := gaborSystemLp (cauchyKernelLp (w : ℂ) (by simpa using hw)) α 1 (m, n)
  have hinner : HasSum (fun k : ℤ ↦ ⟪g, freqSliceLp k f⟫_ℂ) ⟪g, f⟫_ℂ := by
    have h := (hasSum_freqSliceLp f).map (innerSL ℂ g).toLinearMap.toAddMonoidHom
      (ContinuousLinearMap.continuous _)
    exact h.congr_fun fun k ↦ by simp
  simpa only [cauchyFrameCoeff_apply] using hinner.mul_left (2 * Real.pi * Complex.I)⁻¹

/-- The decaying Toeplitz matrix entry $a_{n,k} = e^{2\pi w (k - n)}$ for $k < n$ and $0$ for
$k \ge n$. -/
def toeplitzEntry (w : ℝ) (n k : ℤ) : ℂ :=
  if k < n then Complex.exp (2 * Real.pi * w * ((k : ℂ) - n)) else 0

theorem toeplitzEntry_def (w : ℝ) (n k : ℤ) :
    toeplitzEntry w n k =
      if k < n then Complex.exp (2 * Real.pi * w * ((k : ℂ) - n)) else 0 := by rfl

@[simp, grind =] theorem toeplitzEntry_apply (w : ℝ) (n k : ℤ) :
    toeplitzEntry w n k =
      if k < n then Complex.exp (2 * Real.pi * w * ((k : ℂ) - n)) else 0 := by rfl

/-- Unconditional Toeplitz series identity (`\label{10}`, `\label{11}` with clockwise sign):
`dCoeff α w hw f m n = - ∑' k, toeplitzEntry w n k * omegaCoeff α w f m k`. -/
theorem hasSum_dCoeff_eq_neg_toeplitz {α w : ℝ} (hw : 0 < w) (f : Lp ℂ 2 (volume : Measure ℝ))
    (m n : ℤ) :
    HasSum (fun k : ℤ ↦ -(toeplitzEntry w n k * omegaCoeff α w f m k))
      (dCoeff α w hw.ne' f m n) := by
  have hs := (hasSum_cauchyFrameCoeff_freqSliceLp (α := α) hw.ne' f m n).mul_right
    (Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (α * m : ℝ)))
  refine hs.congr_fun fun k ↦ ?_
  rw [cauchyFrameCoeff_freqSliceLp hw f m n k, toeplitzEntry_apply, omegaCoeff_apply]
  split_ifs with hkn
  · have hcancel :
        Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (α * m : ℝ)) *
          Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (α * m : ℝ)) = 1 := by
      rw [← Complex.exp_add, show -2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (α * m : ℝ) +
        2 * Real.pi * Complex.I * (n : ℂ) * (α * m : ℝ) = 0 by ring, Complex.exp_zero]
    have hphase :
        2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (α * m : ℝ) =
          2 * Real.pi * Complex.I * (α * m : ℝ) * (k : ℂ) := by ring
    symm
    calc -(Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (α * m : ℝ)) *
            Lp.intervalPaleyWienerExt 0 1 (shiftedSliceLp k f) ((α * m : ℝ) - Complex.I * w) *
            Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (α * m : ℝ)) *
            Complex.exp (2 * Real.pi * w * ((k : ℂ) - n))) *
            Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (α * m : ℝ))
        = -((Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (α * m : ℝ)) *
            Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (α * m : ℝ))) *
            (Complex.exp (2 * Real.pi * w * ((k : ℂ) - n)) *
              (Lp.intervalPaleyWienerExt 0 1 (shiftedSliceLp k f) ((α * m : ℝ) - Complex.I * w) *
                Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (α * m : ℝ))))) := by ring
      _ = _ := by rw [hcancel, one_mul, hphase]
  · simp

/-- `tsum` form of the Toeplitz representation for `dCoeff`. -/
theorem dCoeff_eq_neg_tsum_omegaCoeff {α w : ℝ} (hw : 0 < w) (f : Lp ℂ 2 (volume : Measure ℝ))
    (m n : ℤ) :
    dCoeff α w hw.ne' f m n = -∑' k : ℤ, toeplitzEntry w n k * omegaCoeff α w f m k := by
  rw [← (hasSum_dCoeff_eq_neg_toeplitz hw f m n).tsum_eq, tsum_neg]

/-! ### 4. Toeplitz symbol, literal-exponent discrepancy disproof, and `ℓ²(ℤ)` bounds -/

/-- The literal matrix entry $a^{\mathrm{lit}}_{n,k} = e^{2\pi(n - k) w}$ ($k < n$) printed in
`\eqref{11a}` of `main.tex`. -/
def literalToeplitzEntry (w : ℝ) (n k : ℤ) : ℂ :=
  if k < n then Complex.exp (2 * Real.pi * ((n : ℂ) - k) * w) else 0

theorem literalToeplitzEntry_def (w : ℝ) (n k : ℤ) :
    literalToeplitzEntry w n k =
      if k < n then Complex.exp (2 * Real.pi * ((n : ℂ) - k) * w) else 0 := by rfl

@[simp, grind =] theorem literalToeplitzEntry_apply (w : ℝ) (n k : ℤ) :
    literalToeplitzEntry w n k =
      if k < n then Complex.exp (2 * Real.pi * ((n : ℂ) - k) * w) else 0 := by rfl

/-- Genuine-carrier disproof of the literal growing exponent in `\eqref{11a}`: for every $w > 0$,
applying the literal matrix $A^{\mathrm{lit}}$ to the basis vector $e_0 \in \ell^2(\mathbb{Z})$
yields a non-square-summable sequence (`‖a^{\mathrm{lit}}_{n,0}‖ > 1` for all `n > 0`). -/
theorem not_summable_norm_sq_literalToeplitzEntry {w : ℝ} (hw : 0 < w) :
    ¬ Summable (fun n : ℤ ↦ ‖literalToeplitzEntry w n 0‖ ^ 2) := by
  intro hsum
  have hlim : Tendsto (fun n : ℕ ↦ ‖literalToeplitzEntry w ((n + 1 : ℕ) : ℤ) 0‖ ^ 2)
      atTop (𝓝 (0 : ℝ)) := by
    have hnat : Summable (fun n : ℕ ↦ ‖literalToeplitzEntry w ((n + 1 : ℕ) : ℤ) 0‖ ^ 2) :=
      hsum.comp_injective fun a b h ↦ by omega
    exact hnat.tendsto_atTop_zero
  have hge : ∀ n : ℕ, (1 : ℝ) ≤ ‖literalToeplitzEntry w ((n + 1 : ℕ) : ℤ) 0‖ ^ 2 := by
    intro n
    have hpos : (0 : ℤ) < ((n + 1 : ℕ) : ℤ) := by positivity
    simp only [literalToeplitzEntry_apply, hpos, ↓reduceIte, Int.cast_zero, sub_zero,
      show 2 * (Real.pi : ℂ) * (((n + 1 : ℕ) : ℤ) : ℂ) * (w : ℂ) =
        ((2 * Real.pi * ((n + 1 : ℕ) : ℝ) * w : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_exp_ofReal]
    have h1 : (1 : ℝ) ≤ Real.exp (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * w) :=
      Real.one_le_exp (by positivity)
    nlinarith
  have hle : (1 : ℝ) ≤ 0 := ge_of_tendsto' hlim hge
  linarith

/-- The Toeplitz symbol
$s_w(\theta) = \frac{e^{-2\pi i \theta}}{e^{2\pi w} - e^{-2\pi i \theta}}$. -/
def toeplitzSymbol (w θ : ℝ) : ℂ :=
  Complex.exp (-2 * Real.pi * Complex.I * θ) /
    ((Real.exp (2 * Real.pi * w) : ℂ) - Complex.exp (-2 * Real.pi * Complex.I * θ))

theorem toeplitzSymbol_def (w θ : ℝ) :
    toeplitzSymbol w θ =
      Complex.exp (-2 * Real.pi * Complex.I * θ) /
        ((Real.exp (2 * Real.pi * w) : ℂ) - Complex.exp (-2 * Real.pi * Complex.I * θ)) := by rfl

@[simp, grind =] theorem toeplitzSymbol_apply (w θ : ℝ) :
    toeplitzSymbol w θ =
      Complex.exp (-2 * Real.pi * Complex.I * θ) /
        ((Real.exp (2 * Real.pi * w) : ℂ) - Complex.exp (-2 * Real.pi * Complex.I * θ)) := by rfl

private lemma norm_exp_neg_two_pi_I (θ : ℝ) :
    ‖Complex.exp (-2 * Real.pi * Complex.I * (θ : ℂ))‖ = 1 := by
  rw [show -2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) = ((-2 * Real.pi * θ : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I]

private lemma toeplitzSymbol_denom_ne_zero {w : ℝ} (hw : 0 < w) (θ : ℝ) :
    (Real.exp (2 * Real.pi * w) : ℂ) - Complex.exp (-2 * Real.pi * Complex.I * θ) ≠ 0 := by
  intro h0
  have hn := congrArg (‖·‖) (sub_eq_zero.mp h0)
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, norm_exp_neg_two_pi_I] at hn
  exact (Real.one_lt_exp_iff.mpr (by positivity : 0 < 2 * Real.pi * w)).ne' hn

/-- Geometric-series expansion of `toeplitzSymbol w θ` over positive indices `j + 1`. -/
theorem hasSum_toeplitzSymbol_nat {w : ℝ} (hw : 0 < w) (θ : ℝ) :
    HasSum (fun j : ℕ ↦
      Complex.exp (2 * Real.pi * Complex.I * (-((j + 1 : ℕ) : ℤ) : ℂ) * θ) *
        Complex.exp (2 * Real.pi * (-((j + 1 : ℕ) : ℤ) : ℂ) * w)) (toeplitzSymbol w θ) := by
  let r : ℂ := Complex.exp (-2 * Real.pi * Complex.I * θ) * Complex.exp (-2 * Real.pi * w)
  have hr_norm : ‖r‖ < 1 := by
    dsimp only [r]
    rw [norm_mul, norm_exp_neg_two_pi_I, one_mul,
      show -2 * (Real.pi : ℂ) * (w : ℂ) = ((-2 * Real.pi * w : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_exp_ofReal]
    exact Real.exp_lt_one_iff.mpr (by linarith [mul_pos (mul_pos two_pos Real.pi_pos) hw])
  have hgeom := (hasSum_geometric_of_norm_lt_one hr_norm).mul_left r
  have hval : r * (1 - r)⁻¹ = toeplitzSymbol w θ := by
    rw [toeplitzSymbol_apply, ← div_eq_mul_inv]
    have hden1 : 1 - r ≠ 0 := fun h0 ↦ hr_norm.ne (by rw [← sub_eq_zero.mp h0, norm_one])
    have hden2 := toeplitzSymbol_denom_ne_zero hw θ
    have hexp_mul :
        Complex.exp (-2 * Real.pi * (w : ℂ)) * (Real.exp (2 * Real.pi * w) : ℂ) = 1 := by
      rw [Complex.ofReal_exp, ← Complex.exp_add, show -2 * (Real.pi : ℂ) * (w : ℂ) +
        (2 * Real.pi * w : ℝ) = 0 by push_cast; ring, Complex.exp_zero]
    rw [div_eq_div_iff hden1 hden2]
    dsimp only [r]
    calc Complex.exp (-2 * Real.pi * Complex.I * θ) * Complex.exp (-2 * Real.pi * w) *
          ((Real.exp (2 * Real.pi * w) : ℂ) - Complex.exp (-2 * Real.pi * Complex.I * θ))
        = Complex.exp (-2 * Real.pi * Complex.I * θ) *
          (Complex.exp (-2 * Real.pi * w) * (Real.exp (2 * Real.pi * w) : ℂ)) -
          Complex.exp (-2 * Real.pi * Complex.I * θ) *
          (Complex.exp (-2 * Real.pi * Complex.I * θ) * Complex.exp (-2 * Real.pi * w)) := by ring
      _ = _ := by rw [hexp_mul]; ring
  rw [hval] at hgeom
  refine hgeom.congr_fun fun j ↦ ?_
  dsimp only [r]
  rw [← pow_succ', mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
  congr 1 <;> (congr 1; push_cast; ring)

/-- Integer-indexed series expansion
$s_w(\theta) = \sum_{k < 0} e^{2\pi i k \theta} e^{2\pi k w}$. -/
theorem hasSum_toeplitzSymbol {w : ℝ} (hw : 0 < w) (θ : ℝ) :
    HasSum (fun k : ℤ ↦
      if k < 0 then Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * θ) *
        Complex.exp (2 * Real.pi * (k : ℂ) * w) else 0) (toeplitzSymbol w θ) := by
  let e : ℕ → ℤ := fun j ↦ -((j + 1 : ℕ) : ℤ)
  have he_inj : Function.Injective e := fun a b h ↦ by dsimp only [e] at h; omega
  have hzero : ∀ k : ℤ, k ∉ Set.range e →
      (if k < 0 then Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * θ) *
        Complex.exp (2 * Real.pi * (k : ℂ) * w) else 0) = 0 := fun k hk ↦ by
    have hge : ¬(k < 0) := by
      intro hlt; apply hk; refine ⟨(-k - 1).toNat, ?_⟩; dsimp only [e]; omega
    simp [hge]
  refine (he_inj.hasSum_iff hzero).mp ((hasSum_toeplitzSymbol_nat hw θ).congr_fun fun j ↦ ?_)
  have hlt : -((j + 1 : ℕ) : ℤ) < 0 := by omega
  simp only [Function.comp_apply, e, hlt, ↓reduceIte, Int.cast_neg, Int.cast_natCast]

/-- Lower modulus bound `(e^{2π w} + 1)⁻¹ ≤ ‖toeplitzSymbol w θ‖` for `0 < w`. -/
theorem norm_toeplitzSymbol_ge {w : ℝ} (hw : 0 < w) (θ : ℝ) :
    (Real.exp (2 * Real.pi * w) + 1)⁻¹ ≤ ‖toeplitzSymbol w θ‖ := by
  rw [toeplitzSymbol_apply, norm_div, norm_exp_neg_two_pi_I, one_div]
  refine inv_anti₀ (norm_pos_iff.mpr (toeplitzSymbol_denom_ne_zero hw θ)) ?_
  exact (norm_sub_le _ _).trans_eq (by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, norm_exp_neg_two_pi_I])

/-- Upper modulus bound `‖toeplitzSymbol w θ‖ ≤ (e^{2π w} - 1)⁻¹` for `0 < w`. -/
theorem norm_toeplitzSymbol_le {w : ℝ} (hw : 0 < w) (θ : ℝ) :
    ‖toeplitzSymbol w θ‖ ≤ (Real.exp (2 * Real.pi * w) - 1)⁻¹ := by
  have hgt : 1 < Real.exp (2 * Real.pi * w) := Real.one_lt_exp_iff.mpr (by positivity)
  rw [toeplitzSymbol_apply, norm_div, norm_exp_neg_two_pi_I, one_div]
  refine inv_anti₀ (sub_pos.mpr hgt) ?_
  have h := norm_sub_norm_le ((Real.exp (2 * Real.pi * w) : ℂ))
    (Complex.exp (-2 * Real.pi * Complex.I * θ))
  rwa [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, norm_exp_neg_two_pi_I] at h

/-- Exact minimum $\min_{\theta \in [0, 2\pi]} |s_w(\theta)| = (e^{2\pi w} + 1)^{-1}$. -/
theorem sInf_norm_toeplitzSymbol_Icc {w : ℝ} (hw : 0 < w) :
    sInf ((fun θ : ℝ ↦ ‖toeplitzSymbol w θ‖) '' Set.Icc 0 (2 * Real.pi)) =
      (Real.exp (2 * Real.pi * w) + 1)⁻¹ := by
  have hmem : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) (2 * Real.pi) :=
    ⟨by norm_num, by linarith [Real.two_le_pi]⟩
  have hval : ‖toeplitzSymbol w (1 / 2)‖ = (Real.exp (2 * Real.pi * w) + 1)⁻¹ := by
    rw [toeplitzSymbol_apply,
      show -2 * (Real.pi : ℂ) * Complex.I * ((1 / 2 : ℝ) : ℂ) = -((Real.pi : ℂ) * Complex.I) by
        push_cast; ring,
      Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one, sub_neg_eq_add, norm_div,
      norm_neg, norm_one, one_div, ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real,
      Real.norm_of_nonneg (by positivity : 0 ≤ Real.exp (2 * Real.pi * w) + 1)]
  refine le_antisymm ?_ (le_csInf ⟨_, 1 / 2, hmem, rfl⟩ fun y ⟨θ, _, hθ⟩ ↦
    hθ ▸ norm_toeplitzSymbol_ge hw θ)
  exact csInf_le ⟨(Real.exp (2 * Real.pi * w) + 1)⁻¹, fun y ⟨θ, _, hθ⟩ ↦
    hθ ▸ norm_toeplitzSymbol_ge hw θ⟩ ⟨1 / 2, hmem, hval⟩

/-- Exact maximum $\max_{\theta \in [0, 2\pi]} |s_w(\theta)| = (e^{2\pi w} - 1)^{-1}$. -/
theorem sSup_norm_toeplitzSymbol_Icc {w : ℝ} (hw : 0 < w) :
    sSup ((fun θ : ℝ ↦ ‖toeplitzSymbol w θ‖) '' Set.Icc 0 (2 * Real.pi)) =
      (Real.exp (2 * Real.pi * w) - 1)⁻¹ := by
  have hgt : 1 < Real.exp (2 * Real.pi * w) := Real.one_lt_exp_iff.mpr (by positivity)
  have hmem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := ⟨le_rfl, by positivity⟩
  have hval : ‖toeplitzSymbol w 0‖ = (Real.exp (2 * Real.pi * w) - 1)⁻¹ := by
    rw [toeplitzSymbol_apply, Complex.ofReal_zero, mul_zero, Complex.exp_zero, norm_div, norm_one,
      one_div, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_of_nonneg (sub_pos.mpr hgt).le]
  refine le_antisymm (csSup_le ⟨_, 0, hmem, rfl⟩ fun y ⟨θ, _, hθ⟩ ↦
    hθ ▸ norm_toeplitzSymbol_le hw θ) ?_
  exact le_csSup ⟨(Real.exp (2 * Real.pi * w) - 1)⁻¹, fun y ⟨θ, _, hθ⟩ ↦
    hθ ▸ norm_toeplitzSymbol_le hw θ⟩ ⟨0, hmem, hval⟩

private lemma fourier_one_pow (m : ℕ) (θ : AddCircle (1 : ℝ)) :
    (fourier (T := (1 : ℝ)) 1 θ) ^ m = fourier (T := (1 : ℝ)) (m : ℤ) θ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ih, ← fourier_add]; push_cast; rfl

/-- Two-sided $\ell^2(\mathbb{Z})$ norm bounds for the decaying lower-triangular Toeplitz operator
with symbol $s_w(\theta)$, proved via Fourier series on `AddCircle 1`. -/
theorem toeplitz_l2_bounds {w : ℝ} (hw : 0 < w) {ω : ℤ → ℂ}
    (hω : Summable (fun k : ℤ ↦ ‖ω k‖ ^ 2)) :
    let d : ℤ → ℂ := fun n ↦ ∑' k : ℤ, toeplitzEntry w n k * ω k
    Summable (fun n : ℤ ↦ ‖d n‖ ^ 2) ∧
      (Real.exp (2 * Real.pi * w) - 1) ^ 2 * (∑' n : ℤ, ‖d n‖ ^ 2) ≤ (∑' k : ℤ, ‖ω k‖ ^ 2) ∧
      (∑' k : ℤ, ‖ω k‖ ^ 2) ≤ (Real.exp (2 * Real.pi * w) + 1) ^ 2 * (∑' n : ℤ, ‖d n‖ ^ 2) := by
  have h1 : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let μ := @AddCircle.haarAddCircle 1 h1
  let R : ℝ := Real.exp (2 * Real.pi * w)
  have hR_gt : 1 < R := Real.one_lt_exp_iff.mpr (by positivity : 0 < 2 * Real.pi * w)
  have hω_mem : Memℓp ω 2 := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mpr
    (by simpa using hω)
  let ω_lp : lp (fun _ : ℤ ↦ ℂ) 2 := ⟨ω, hω_mem⟩
  let F : Lp ℂ 2 μ := (fourierBasis (T := (1 : ℝ))).repr.symm ω_lp
  have hF_coeff : ∀ k : ℤ, fourierCoeff (T := (1 : ℝ)) (⇑F) k = ω k := fun k ↦ by
    have h := congrArg (fun x : lp (fun _ : ℤ ↦ ℂ) 2 ↦ (x : ℤ → ℂ) k)
      ((fourierBasis (T := (1 : ℝ))).repr.apply_symm_apply ω_lp)
    dsimp only [ω_lp] at h
    rwa [← fourierBasis_repr]
  have hF_int_sq : ∫ θ : AddCircle (1 : ℝ), ‖F θ‖ ^ 2 ∂μ = ∑' k : ℤ, ‖ω k‖ ^ 2 := by
    rw [← tsum_sq_fourierCoeff F]; exact tsum_congr fun k ↦ by rw [hF_coeff k]
  let φ : AddCircle (1 : ℝ) → ℂ := fun θ ↦ fourier 1 θ / ((R : ℂ) - fourier 1 θ)
  have hφ_den_ne : ∀ θ : AddCircle (1 : ℝ), (R : ℂ) - fourier 1 θ ≠ 0 := fun θ h0 ↦ by
    have hn := congrArg (‖·‖) (sub_eq_zero.mp h0)
    have hfn : ‖fourier (T := (1 : ℝ)) 1 θ‖ = 1 := by simp [fourier_apply]
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, hfn] at hn
    exact hR_gt.ne' hn
  have hφ_norm_bounds : ∀ θ : AddCircle (1 : ℝ),
      (R + 1)⁻¹ ≤ ‖φ θ‖ ∧ ‖φ θ‖ ≤ (R - 1)⁻¹ := fun θ ↦ by
    have hfn : ‖fourier (T := (1 : ℝ)) 1 θ‖ = 1 := by simp [fourier_apply]
    rw [show φ θ = fourier 1 θ / ((R : ℂ) - fourier 1 θ) from rfl, norm_div, hfn, one_div]
    constructor
    · refine inv_anti₀ (norm_pos_iff.mpr (hφ_den_ne θ)) ?_
      exact (norm_sub_le _ _).trans_eq (by
        rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, hfn])
    · refine inv_anti₀ (sub_pos.mpr hR_gt) ?_
      have h := norm_sub_norm_le (R : ℂ) (fourier (T := (1 : ℝ)) 1 θ)
      rwa [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, hfn] at h
  have hφ_cont : Continuous φ :=
    Continuous.div (fourier (T := (1 : ℝ)) 1).continuous
      (continuous_const.sub (fourier (T := (1 : ℝ)) 1).continuous) hφ_den_ne
  have hG_memLp : MemLp (fun θ : AddCircle (1 : ℝ) ↦ φ θ * F θ) 2 μ := by
    refine ((Lp.memLp F).norm.const_mul (R - 1)⁻¹).mono'
      (hφ_cont.aestronglyMeasurable.mul (Lp.aestronglyMeasurable F)) (.of_forall fun θ ↦ ?_)
    rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hφ_norm_bounds θ).2 (norm_nonneg _)
  let G : Lp ℂ 2 μ := hG_memLp.toLp (fun θ ↦ φ θ * F θ)
  have hφ_series : ∀ θ : AddCircle (1 : ℝ),
      φ θ = ∑' j : ℕ, Complex.exp (-2 * Real.pi * w * ((j + 1 : ℕ) : ℂ)) *
        fourier (T := (1 : ℝ)) (j + 1 : ℤ) θ := fun θ ↦ by
    let r : ℂ := Complex.exp (-2 * Real.pi * w) * fourier (T := (1 : ℝ)) 1 θ
    have hfn : ‖fourier (T := (1 : ℝ)) 1 θ‖ = 1 := by simp [fourier_apply]
    have hr_norm : ‖r‖ < 1 := by
      dsimp only [r]
      rw [norm_mul, hfn, mul_one,
        show -2 * (Real.pi : ℂ) * (w : ℂ) = ((-2 * Real.pi * w : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_exp_ofReal]
      exact Real.exp_lt_one_iff.mpr (by linarith [mul_pos (mul_pos two_pos Real.pi_pos) hw])
    have hgeom := (hasSum_geometric_of_norm_lt_one hr_norm).mul_left r
    have hval : r * (1 - r)⁻¹ = φ θ := by
      dsimp only [φ]; rw [← div_eq_mul_inv]
      have hden1 : 1 - r ≠ 0 := fun h0 ↦ hr_norm.ne (by rw [← sub_eq_zero.mp h0, norm_one])
      have hexp_mul : Complex.exp (-2 * Real.pi * (w : ℂ)) * (R : ℂ) = 1 := by
        dsimp only [R]; rw [Complex.ofReal_exp, ← Complex.exp_add,
          show -2 * (Real.pi : ℂ) * (w : ℂ) + (2 * Real.pi * w : ℝ) = 0 by push_cast; ring,
          Complex.exp_zero]
      rw [div_eq_div_iff hden1 (hφ_den_ne θ)]; dsimp only [r]
      calc Complex.exp (-2 * Real.pi * w) * fourier 1 θ * ((R : ℂ) - fourier 1 θ)
          = (Complex.exp (-2 * Real.pi * w) * (R : ℂ)) * fourier 1 θ -
            Complex.exp (-2 * Real.pi * w) * fourier 1 θ * fourier 1 θ := by ring
        _ = _ := by rw [hexp_mul]; ring
    rw [hval] at hgeom
    refine hgeom.tsum_eq.symm.trans (tsum_congr fun j ↦ ?_)
    dsimp only [r]
    rw [← pow_succ', mul_pow, ← Complex.exp_nat_mul, fourier_one_pow]
    congr 1; congr 1; push_cast; ring
  have hG_coeff : ∀ n : ℤ, fourierCoeff (T := (1 : ℝ)) (⇑G) n =
      ∑' k : ℤ, toeplitzEntry w n k * ω k := fun n ↦ by
    have hF_int : Integrable (⇑F) μ := (Lp.memLp F).integrable one_le_two
    have h1 : fourierCoeff (T := (1 : ℝ)) (⇑G) n =
        fourierCoeff (T := (1 : ℝ)) (fun θ ↦ φ θ * F θ) n := by
      dsimp only [G]; exact congrFun (fourierCoeff_congr_ae hG_memLp.coeFn_toLp) n
    rw [h1, fourierCoeff]
    have hterm : ∀ θ : AddCircle (1 : ℝ),
        fourier (T := (1 : ℝ)) (-n) θ • (φ θ * F θ) =
          ∑' j : ℕ, Complex.exp (-2 * Real.pi * w * ((j + 1 : ℕ) : ℂ)) *
            (fourier (T := (1 : ℝ)) (-(n - ((j + 1 : ℕ) : ℤ))) θ • F θ) := fun θ ↦ by
      rw [smul_eq_mul, hφ_series θ, ← tsum_mul_right, ← tsum_mul_left]
      refine tsum_congr fun j ↦ ?_
      rw [smul_eq_mul]
      calc fourier (T := (1 : ℝ)) (-n) θ *
              (Complex.exp (-2 * Real.pi * w * ((j + 1 : ℕ) : ℂ)) *
                fourier (T := (1 : ℝ)) (j + 1 : ℤ) θ * F θ)
          = Complex.exp (-2 * Real.pi * w * ((j + 1 : ℕ) : ℂ)) *
              ((fourier (T := (1 : ℝ)) (-n) θ * fourier (T := (1 : ℝ)) (j + 1 : ℤ) θ) * F θ) := by
            ring
        _ = _ := by
          rw [← fourier_add,
            show (-n : ℤ) + ((j : ℤ) + 1) = -(n - ((j + 1 : ℕ) : ℤ)) by push_cast; ring]
    simp_rw [hterm]
    have hF_int_j : ∀ j : ℕ, Integrable (fun θ : AddCircle (1 : ℝ) ↦
        Complex.exp (-2 * Real.pi * w * ((j + 1 : ℕ) : ℂ)) *
          (fourier (T := (1 : ℝ)) (-(n - ((j + 1 : ℕ) : ℤ))) θ • F θ)) μ := fun j ↦
      (hF_int.fourier_smul _).const_mul _
    have hnorm_j : ∀ j : ℕ,
        ∫ θ : AddCircle (1 : ℝ), ‖Complex.exp (-2 * Real.pi * w * ((j + 1 : ℕ) : ℂ)) *
          (fourier (T := (1 : ℝ)) (-(n - ((j + 1 : ℕ) : ℤ))) θ • F θ)‖ ∂μ =
          (Real.exp (-2 * Real.pi * w)) ^ (j + 1) * ∫ θ : AddCircle (1 : ℝ), ‖F θ‖ ∂μ := fun j ↦ by
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun θ ↦ ?_)
      have hfn : ‖fourier (T := (1 : ℝ)) (-(n - ((j + 1 : ℕ) : ℤ))) θ‖ = 1 := by
        simp [fourier_apply]
      dsimp only
      rw [norm_mul, norm_smul, hfn, one_mul,
        show -2 * (Real.pi : ℂ) * (w : ℂ) * ((j + 1 : ℕ) : ℂ) =
          ((-2 * Real.pi * w * ((j + 1 : ℕ) : ℝ) : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_exp_ofReal, ← Real.exp_nat_mul, mul_comm ((j + 1 : ℕ) : ℝ)]
    have hsum_norm : Summable (fun j : ℕ ↦
        ∫ θ : AddCircle (1 : ℝ), ‖Complex.exp (-2 * Real.pi * w * ((j + 1 : ℕ) : ℂ)) *
          (fourier (T := (1 : ℝ)) (-(n - ((j + 1 : ℕ) : ℤ))) θ • F θ)‖ ∂μ) := by
      simp_rw [hnorm_j]
      have hlt : Real.exp (-2 * Real.pi * w) < 1 :=
        Real.exp_lt_one_iff.mpr (by linarith [mul_pos (mul_pos two_pos Real.pi_pos) hw])
      exact ((summable_geometric_of_lt_one (Real.exp_pos _).le hlt).mul_left
        (Real.exp (-2 * Real.pi * w))).mul_right _ |>.congr fun j ↦ by rw [← pow_succ']
    rw [← MeasureTheory.integral_tsum_of_summable_integral_norm hF_int_j hsum_norm]
    have hnat : ∑' j : ℕ, ∫ θ : AddCircle (1 : ℝ),
          Complex.exp (-2 * Real.pi * w * ((j + 1 : ℕ) : ℂ)) *
            (fourier (T := (1 : ℝ)) (-(n - ((j + 1 : ℕ) : ℤ))) θ • F θ) ∂μ =
        ∑' j : ℕ, Complex.exp (-2 * Real.pi * w * ((j + 1 : ℕ) : ℂ)) *
          ω (n - ((j + 1 : ℕ) : ℤ)) :=
      tsum_congr fun j ↦ by
        rw [integral_const_mul, ← fourierCoeff, hF_coeff]
    rw [hnat]
    let e : ℕ → ℤ := fun j ↦ n - ((j + 1 : ℕ) : ℤ)
    have he_inj : Function.Injective e := fun a b h ↦ by dsimp only [e] at h; omega
    have hzero : ∀ k : ℤ, k ∉ Set.range e → toeplitzEntry w n k * ω k = 0 := fun k hk ↦ by
      have hge : ¬(k < n) := fun hlt ↦ hk ⟨(n - k - 1).toNat, by dsimp only [e]; omega⟩
      simp [toeplitzEntry_apply, hge]
    have hsupp : Function.support (fun k : ℤ ↦ toeplitzEntry w n k * ω k) ⊆ Set.range e :=
      fun k hk ↦ by_contra fun hnot ↦ hk (hzero k hnot)
    rw [← he_inj.tsum_eq hsupp]
    refine tsum_congr fun j ↦ ?_
    have hlt : e j < n := by dsimp only [e]; omega
    simp only [toeplitzEntry_apply, hlt, ↓reduceIte, e]
    congr 1; congr 1; push_cast; ring
  have hG_hasSum := hasSum_sq_fourierCoeff G
  simp_rw [hG_coeff] at hG_hasSum
  have hG_int_eq : ∫ θ : AddCircle 1, ‖G θ‖ ^ 2 ∂μ =
      ∫ θ : AddCircle 1, ‖φ θ‖ ^ 2 * ‖F θ‖ ^ 2 ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hG_memLp.coeFn_toLp] with θ hθ
    rw [hθ, norm_mul, mul_pow]
  have hF_sq_int : Integrable (fun θ : AddCircle 1 ↦ ‖F θ‖ ^ 2) μ :=
    (Lp.memLp F).norm.integrable_sq
  have hG_sq_int : Integrable (fun θ : AddCircle 1 ↦ ‖φ θ‖ ^ 2 * ‖F θ‖ ^ 2) μ := by
    have := (Lp.memLp G).norm.integrable_sq
    refine this.congr ?_
    filter_upwards [hG_memLp.coeFn_toLp] with θ hθ
    rw [hθ, norm_mul, mul_pow]
  have hlow_int : ((R + 1)⁻¹) ^ 2 * ∫ θ : AddCircle 1, ‖F θ‖ ^ 2 ∂μ ≤
      ∫ θ : AddCircle 1, ‖φ θ‖ ^ 2 * ‖F θ‖ ^ 2 ∂μ := by
    rw [← integral_const_mul]
    exact integral_mono (hF_sq_int.const_mul _) hG_sq_int fun θ ↦
      mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (hφ_norm_bounds θ).1 2) (sq_nonneg _)
  have hhigh_int : ∫ θ : AddCircle 1, ‖φ θ‖ ^ 2 * ‖F θ‖ ^ 2 ∂μ ≤
      ((R - 1)⁻¹) ^ 2 * ∫ θ : AddCircle 1, ‖F θ‖ ^ 2 ∂μ := by
    rw [← integral_const_mul]
    exact integral_mono hG_sq_int (hF_sq_int.const_mul _) fun θ ↦
      mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (hφ_norm_bounds θ).2 2) (sq_nonneg _)
  rw [← hG_int_eq, ← hG_hasSum.tsum_eq, hF_int_sq] at hlow_int hhigh_int
  refine ⟨hG_hasSum.summable, ?_, ?_⟩
  · have hpos : (0 : ℝ) < (R - 1) ^ 2 := sq_pos_of_pos (sub_pos.mpr hR_gt)
    have hmul := mul_le_mul_of_nonneg_left hhigh_int hpos.le
    rw [← mul_assoc, inv_pow, mul_inv_cancel₀ hpos.ne', one_mul] at hmul
    exact hmul
  · have hpos : (0 : ℝ) < (R + 1) ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hlow_int hpos.le
    rw [← mul_assoc, inv_pow, mul_inv_cancel₀ hpos.ne', one_mul] at hmul
    exact hmul

/-! ### 5. Paley–Wiener shift, sinc-basis sampling, and Theorem 1.1 -/

/-- Orthogonal sinc-basis sampling identity in $PW_{1/\alpha}$:
$\|g_k\|^2 = \alpha \sum_{m \in \mathbb{Z}} |h_k(\alpha m - i w)|^2$ for $0 < \alpha \le 1$. -/
theorem hasSum_omegaCoeff_sq_m {α w : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    (f : Lp ℂ 2 (volume : Measure ℝ)) (k : ℤ) :
    HasSum (fun m : ℤ ↦ α * ‖omegaCoeff α w f m k‖ ^ 2)
      (‖Lp.intervalPaleyWienerShift 0 1 (shiftedSliceLp k f) w‖ ^ 2) := by
  let g_k := Lp.intervalPaleyWienerShift 0 1 (shiftedSliceLp k f) w
  have hg_pw1 : Lp.IsPaleyWienerOn (Set.Icc (0 : ℝ) 1) g_k :=
    Lp.intervalPaleyWienerShift_isPaleyWienerOn 0 1 (shiftedSliceLp k f) w
  have hg_pwinv : Lp.IsPaleyWienerOn (Set.Icc (0 : ℝ) α⁻¹) g_k :=
    isPaleyWienerOn_Icc_zero_one_subset_inv hα hα1 hg_pw1
  have hs := hg_pwinv.hasSum_norm_sq_intervalPaleyWienerExt_div (inv_pos.mpr hα)
  refine hs.congr_fun fun m ↦ ?_
  rw [inv_inv, norm_omegaCoeff, intervalPaleyWienerExt_zero_inv_eq hα hα1 hg_pw1,
    intervalPaleyWienerExt_shift_zero_one (isPaleyWienerOn_shiftedSliceLp k f) w]
  congr 3; push_cast; field_simp [hα.ne']

/-- Reproducing-kernel Hilbert basis characterization of the sampling identity on $PW_{1/\alpha}$:
the coordinates of $g_k$ in `pwOrthonormalBasis α⁻¹` have squared moduli
$\alpha |h_k(\alpha m - i w)|^2$. -/
theorem norm_sq_pwOrthonormalBasis_repr_shiftedSlice {α w : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    (f : Lp ℂ 2 (volume : Measure ℝ)) (k m : ℤ) :
    ‖(pwOrthonormalBasis α⁻¹ (inv_pos.mpr hα)).repr
        ⟨Lp.intervalPaleyWienerShift 0 1 (shiftedSliceLp k f) w,
          Lp.mem_paleyWienerSubmodule.mpr (isPaleyWienerOn_Icc_zero_one_subset_inv hα hα1
            (Lp.intervalPaleyWienerShift_isPaleyWienerOn 0 1 (shiftedSliceLp k f) w))⟩ m‖ ^ 2 =
      α * ‖omegaCoeff α w f m k‖ ^ 2 := by
  let g_k := Lp.intervalPaleyWienerShift 0 1 (shiftedSliceLp k f) w
  have hg_pw1 : Lp.IsPaleyWienerOn (Set.Icc (0 : ℝ) 1) g_k :=
    Lp.intervalPaleyWienerShift_isPaleyWienerOn 0 1 (shiftedSliceLp k f) w
  rw [pwOrthonormalBasis_repr_apply, norm_mul, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow,
    one_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    inv_pow, Real.sq_sqrt (inv_pos.mpr hα).le, inv_inv, norm_omegaCoeff,
    intervalPaleyWienerExt_zero_inv_eq hα hα1 hg_pw1,
    intervalPaleyWienerExt_shift_zero_one (isPaleyWienerOn_shiftedSliceLp k f) w]
  congr 3; push_cast; field_simp [hα.ne']

/-- Double-sum energy bounds for $\omega_{m,k}$:
$\alpha^{-1}\|f\|^2 \le \sum_m \sum_k |\omega_{m,k}|^2 \le \alpha^{-1} e^{4\pi w} \|f\|^2$. -/
theorem omegaCoeff_energy_bounds {α w : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hw : 0 < w)
    (f : Lp ℂ 2 (volume : Measure ℝ)) :
    Summable (fun p : ℤ × ℤ ↦ ‖omegaCoeff α w f p.1 p.2‖ ^ 2) ∧
      (∀ m : ℤ, Summable (fun k : ℤ ↦ ‖omegaCoeff α w f m k‖ ^ 2)) ∧
      Summable (fun m : ℤ ↦ ∑' k : ℤ, ‖omegaCoeff α w f m k‖ ^ 2) ∧
      α⁻¹ * ‖f‖ ^ 2 ≤ (∑' m : ℤ, ∑' k : ℤ, ‖omegaCoeff α w f m k‖ ^ 2) ∧
      (∑' m : ℤ, ∑' k : ℤ, ‖omegaCoeff α w f m k‖ ^ 2) ≤
        α⁻¹ * (Real.exp (2 * Real.pi * w)) ^ 2 * ‖f‖ ^ 2 := by
  let g_k : ℤ → Lp ℂ 2 (volume : Measure ℝ) :=
    fun k ↦ Lp.intervalPaleyWienerShift 0 1 (shiftedSliceLp k f) w
  have hg_low : ∀ k : ℤ, ‖freqSliceLp k f‖ ^ 2 ≤ ‖g_k k‖ ^ 2 := fun k ↦ by
    rw [← norm_shiftedSliceLp k f]
    exact pow_le_pow_left₀ (norm_nonneg _)
      ((isPaleyWienerOn_shiftedSliceLp k f).norm_le_norm_intervalPaleyWienerShift_zero_one hw.le) 2
  have hg_high : ∀ k : ℤ, ‖g_k k‖ ^ 2 ≤ (Real.exp (2 * Real.pi * w)) ^ 2 * ‖freqSliceLp k f‖ ^ 2 :=
    fun k ↦ by
      rw [← mul_pow, ← norm_shiftedSliceLp k f]
      exact pow_le_pow_left₀ (norm_nonneg _)
        ((isPaleyWienerOn_shiftedSliceLp k f).norm_intervalPaleyWienerShift_zero_one_le hw.le) 2
  have hgk_sum : Summable (fun k : ℤ ↦ ‖g_k k‖ ^ 2) :=
    ((hasSum_norm_sq_freqSliceLp f).summable.mul_left
      ((Real.exp (2 * Real.pi * w)) ^ 2)).of_nonneg_of_le (fun _ ↦ sq_nonneg _) hg_high
  have hinner_k : ∀ k : ℤ, HasSum (fun m : ℤ ↦ ‖omegaCoeff α w f m k‖ ^ 2) (α⁻¹ * ‖g_k k‖ ^ 2) :=
    fun k ↦ by
      have hs := (hasSum_omegaCoeff_sq_m (w := w) hα hα1 f k).mul_left α⁻¹
      simpa only [← mul_assoc, inv_mul_cancel₀ hα.ne', one_mul] using hs
  have hprod_swap : Summable (fun p : ℤ × ℤ ↦ ‖omegaCoeff α w f p.2 p.1‖ ^ 2) := by
    rw [summable_prod_of_nonneg (fun _ ↦ sq_nonneg _)]
    refine ⟨fun k ↦ (hinner_k k).summable, ?_⟩
    simp_rw [(hinner_k _).tsum_eq]
    exact hgk_sum.mul_left α⁻¹
  have hprod : Summable (fun p : ℤ × ℤ ↦ ‖omegaCoeff α w f p.1 p.2‖ ^ 2) :=
    (Equiv.prodComm ℤ ℤ).summable_iff.mp hprod_swap
  have hsplit := (summable_prod_of_nonneg (f := fun p : ℤ × ℤ ↦ ‖omegaCoeff α w f p.1 p.2‖ ^ 2)
    (fun _ ↦ sq_nonneg _)).mp hprod
  have hcomm : (∑' m : ℤ, ∑' k : ℤ, ‖omegaCoeff α w f m k‖ ^ 2) =
      α⁻¹ * ∑' k : ℤ, ‖g_k k‖ ^ 2 := by
    rw [← hprod.tsum_prod' hsplit.1, ← (Equiv.prodComm ℤ ℤ).tsum_eq
      (fun p : ℤ × ℤ ↦ ‖omegaCoeff α w f p.1 p.2‖ ^ 2)]
    change ∑' p : ℤ × ℤ, ‖omegaCoeff α w f p.2 p.1‖ ^ 2 = _
    rw [hprod_swap.tsum_prod' fun k ↦ (hinner_k k).summable]
    simp_rw [(hinner_k _).tsum_eq, tsum_mul_left]
  have hlow_g : ‖f‖ ^ 2 ≤ ∑' k : ℤ, ‖g_k k‖ ^ 2 := by
    rw [← (hasSum_norm_sq_freqSliceLp f).tsum_eq]
    exact (hasSum_norm_sq_freqSliceLp f).summable.tsum_le_tsum hg_low hgk_sum
  have hhigh_g : ∑' k : ℤ, ‖g_k k‖ ^ 2 ≤ (Real.exp (2 * Real.pi * w)) ^ 2 * ‖f‖ ^ 2 := by
    rw [← (hasSum_norm_sq_freqSliceLp f).tsum_eq, ← tsum_mul_left]
    exact hgk_sum.tsum_le_tsum hg_high
      ((hasSum_norm_sq_freqSliceLp f).summable.mul_left ((Real.exp (2 * Real.pi * w)) ^ 2))
  refine ⟨hprod, hsplit.1, hsplit.2, ?_, ?_⟩
  · rw [hcomm]; exact mul_le_mul_of_nonneg_left hlow_g (inv_pos.mpr hα).le
  · rw [hcomm, mul_assoc]; exact mul_le_mul_of_nonneg_left hhigh_g (inv_pos.mpr hα).le

/-- Two-sided $\ell^2(\mathbb{Z} \times \mathbb{Z})$ bounds for the normalized frame coefficients
$c_{m,n}$ at $\beta = 1$ (`\label{eq1n}` combined with `\label{11c}`). -/
theorem cauchyFrameCoeff_l2_bounds {α w : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hw : 0 < w)
    (f : Lp ℂ 2 (volume : Measure ℝ)) :
    Summable (fun mn : ℤ × ℤ ↦ ‖cauchyFrameCoeff α w hw.ne' f mn.1 mn.2‖ ^ 2) ∧
      α⁻¹ * (1 / (Real.exp (2 * Real.pi * w) + 1)) ^ 2 * ‖f‖ ^ 2 ≤
        (∑' mn : ℤ × ℤ, ‖cauchyFrameCoeff α w hw.ne' f mn.1 mn.2‖ ^ 2) ∧
      (∑' mn : ℤ × ℤ, ‖cauchyFrameCoeff α w hw.ne' f mn.1 mn.2‖ ^ 2) ≤
        α⁻¹ * (Real.exp (2 * Real.pi * w) / (Real.exp (2 * Real.pi * w) - 1)) ^ 2 * ‖f‖ ^ 2 := by
  let R : ℝ := Real.exp (2 * Real.pi * w)
  have hR_gt : 1 < R := Real.one_lt_exp_iff.mpr (by positivity : 0 < 2 * Real.pi * w)
  have hR_sub_pos : 0 < R - 1 := sub_pos.mpr hR_gt
  have hR_add_pos : 0 < R + 1 := by positivity
  obtain ⟨_, hω_m, hω_outer, hω_low, hω_high⟩ := omegaCoeff_energy_bounds hα hα1 hw f
  have hc_norm : ∀ m n : ℤ,
      ‖cauchyFrameCoeff α w hw.ne' f m n‖ ^ 2 =
        ‖∑' k : ℤ, toeplitzEntry w n k * omegaCoeff α w f m k‖ ^ 2 := fun m n ↦ by
    rw [← norm_dCoeff α w hw.ne' f m n, dCoeff_eq_neg_tsum_omegaCoeff hw f m n, norm_neg]
  have hm_bounds : ∀ m : ℤ,
      Summable (fun n : ℤ ↦ ‖cauchyFrameCoeff α w hw.ne' f m n‖ ^ 2) ∧
      (R - 1) ^ 2 * (∑' n : ℤ, ‖cauchyFrameCoeff α w hw.ne' f m n‖ ^ 2) ≤
        (∑' k : ℤ, ‖omegaCoeff α w f m k‖ ^ 2) ∧
      (∑' k : ℤ, ‖omegaCoeff α w f m k‖ ^ 2) ≤
        (R + 1) ^ 2 * (∑' n : ℤ, ‖cauchyFrameCoeff α w hw.ne' f m n‖ ^ 2) := fun m ↦ by
    simpa only [hc_norm] using toeplitz_l2_bounds hw (hω_m m)
  have hc_outer : Summable (fun m : ℤ ↦ ∑' n : ℤ, ‖cauchyFrameCoeff α w hw.ne' f m n‖ ^ 2) := by
    refine (hω_outer.mul_left (((R - 1) ^ 2)⁻¹)).of_nonneg_of_le
      (fun m ↦ tsum_nonneg fun _ ↦ sq_nonneg _) fun m ↦ ?_
    have hpos : (0 : ℝ) < (R - 1) ^ 2 := sq_pos_of_pos hR_sub_pos
    have hmul := mul_le_mul_of_nonneg_left (hm_bounds m).2.1 (inv_pos.mpr hpos).le
    rwa [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul] at hmul
  have hc_prod : Summable (fun mn : ℤ × ℤ ↦ ‖cauchyFrameCoeff α w hw.ne' f mn.1 mn.2‖ ^ 2) :=
    (summable_prod_of_nonneg (fun _ ↦ sq_nonneg _)).mpr ⟨fun m ↦ (hm_bounds m).1, hc_outer⟩
  have heq1n_low :
      (R - 1) ^ 2 * (∑' mn : ℤ × ℤ, ‖cauchyFrameCoeff α w hw.ne' f mn.1 mn.2‖ ^ 2) ≤
        ∑' m : ℤ, ∑' k : ℤ, ‖omegaCoeff α w f m k‖ ^ 2 := by
    rw [hc_prod.tsum_prod' (fun m ↦ (hm_bounds m).1), ← tsum_mul_left]
    exact (hc_outer.mul_left _).tsum_le_tsum (fun m ↦ (hm_bounds m).2.1) hω_outer
  have heq1n_high :
      (∑' m : ℤ, ∑' k : ℤ, ‖omegaCoeff α w f m k‖ ^ 2) ≤
        (R + 1) ^ 2 * (∑' mn : ℤ × ℤ, ‖cauchyFrameCoeff α w hw.ne' f mn.1 mn.2‖ ^ 2) := by
    rw [hc_prod.tsum_prod' (fun m ↦ (hm_bounds m).1), ← tsum_mul_left]
    exact hω_outer.tsum_le_tsum (fun m ↦ (hm_bounds m).2.2) (hc_outer.mul_left _)
  refine ⟨hc_prod, ?_, ?_⟩
  · have hpos : (0 : ℝ) < (R + 1) ^ 2 := sq_pos_of_pos hR_add_pos
    have hcomb := hω_low.trans heq1n_high
    have hmul := mul_le_mul_of_nonneg_left hcomb (inv_pos.mpr hpos).le
    rw [inv_mul_cancel_left₀ hpos.ne'] at hmul
    refine le_trans ?_ hmul
    dsimp only [R]; field_simp [hR_add_pos.ne']; exact le_rfl
  · have hpos : (0 : ℝ) < (R - 1) ^ 2 := sq_pos_of_pos hR_sub_pos
    have hcomb := heq1n_low.trans hω_high
    have hmul := mul_le_mul_of_nonneg_left hcomb (inv_pos.mpr hpos).le
    rw [inv_mul_cancel_left₀ hpos.ne'] at hmul
    refine hmul.trans ?_
    dsimp only [R]; field_simp [hR_sub_pos.ne']; exact le_rfl

/-- Hilbert-frame inequality for the Cauchy kernel Gabor system at $\beta = 1$, $0 < \alpha \le 1$,
and $w > 0$. -/
theorem isHilbertFrame_cauchyKernelLp_one {α w : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hw : 0 < w) :
    InnerProductSpace.IsHilbertFrame ℂ
      (gaborSystemLp (cauchyKernelLp (w : ℂ) (by simpa using hw.ne')) α 1)
      (4 * Real.pi ^ 2 / α * (1 / (Real.exp (2 * Real.pi * w) + 1)) ^ 2)
      (4 * Real.pi ^ 2 / α *
        (Real.exp (2 * Real.pi * w) / (Real.exp (2 * Real.pi * w) - 1)) ^ 2) := by
  let R : ℝ := Real.exp (2 * Real.pi * w)
  have hR_gt : 1 < R := Real.one_lt_exp_iff.mpr (by positivity : 0 < 2 * Real.pi * w)
  have hR_sub_pos : 0 < R - 1 := sub_pos.mpr hR_gt
  have hR_add_pos : 0 < R + 1 := by positivity
  rw [InnerProductSpace.isHilbertFrame_iff]
  refine ⟨by positivity, ?_, fun f ↦ ?_⟩
  · have hle_frac : 1 / (R + 1) ≤ R / (R - 1) := by
      rw [div_le_div_iff₀ hR_add_pos hR_sub_pos]; nlinarith
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hle_frac 2) (by positivity)
  · obtain ⟨hsum, hlow, hhigh⟩ := cauchyFrameCoeff_l2_bounds hα hα1 hw f
    have hscale : (fun km : ℤ × ℤ ↦
          ‖⟪gaborSystemLp (cauchyKernelLp (w : ℂ) (by simpa using hw.ne')) α 1 km, f⟫_ℂ‖ ^ 2) =
        fun km : ℤ × ℤ ↦ 4 * Real.pi ^ 2 * ‖cauchyFrameCoeff α w hw.ne' f km.1 km.2‖ ^ 2 :=
      funext fun ⟨m, n⟩ ↦ (norm_cauchyFrameCoeff_sq α w hw.ne' f m n).symm
    rw [hscale]
    refine ⟨hsum.mul_left (4 * Real.pi ^ 2), ?_, ?_⟩
    · rw [tsum_mul_left]
      have h := mul_le_mul_of_nonneg_left hlow (by positivity : 0 ≤ 4 * Real.pi ^ 2)
      refine le_trans ?_ h; ring_nf; exact le_rfl
    · rw [tsum_mul_left]
      have h := mul_le_mul_of_nonneg_left hhigh (by positivity : 0 ≤ 4 * Real.pi ^ 2)
      refine h.trans ?_; ring_nf; exact le_rfl

/-- At $\beta = 1$ with $0 < \alpha \le 1$ and $w > 0$, `cauchyKernel (w : ℂ)` generates a Gabor
frame. -/
theorem isGaborFrame_cauchyKernel_one {α w : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hw : 0 < w) :
    IsGaborFrame (cauchyKernel (w : ℂ)) α 1 := by
  rw [isGaborFrame_iff]
  have hw' : (w : ℂ).re ≠ 0 := by simpa using hw.ne'
  refine ⟨memLp_two_cauchyKernel hw', ?_⟩
  rw [← cauchyKernelLp_def (w : ℂ) hw', isGaborFrameLp_iff]
  exact ⟨_, _, isHilbertFrame_cauchyKernelLp_one hα hα1 hw⟩

/-- Optimal lower frame bound estimate at $\beta = 1$ for $0 < \alpha \le 1$,
$w > 0$. -/
theorem lowerFrameBound_cauchyKernel_one_ge {α w : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hw : 0 < w) :
    4 * Real.pi ^ 2 / α * (1 / (Real.exp (2 * Real.pi * w) + 1)) ^ 2 ≤
      lowerFrameBound (cauchyKernel (w : ℂ)) α 1 := by
  have hw' : (w : ℂ).re ≠ 0 := by simpa using hw.ne'
  rw [lowerFrameBound_eq_lowerFrameBoundLp (memLp_two_cauchyKernel hw'),
    ← cauchyKernelLp_def (w : ℂ) hw']
  exact le_lowerFrameBoundLp_of_isHilbertFrame (isHilbertFrame_cauchyKernelLp_one hα hα1 hw)

/-- Optimal upper frame bound estimate at $\beta = 1$ for $0 < \alpha \le 1$,
$w > 0$. -/
theorem upperFrameBound_cauchyKernel_one_le {α w : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hw : 0 < w) :
    upperFrameBound (cauchyKernel (w : ℂ)) α 1 ≤
      4 * Real.pi ^ 2 / α *
        (Real.exp (2 * Real.pi * w) / (Real.exp (2 * Real.pi * w) - 1)) ^ 2 := by
  have hw' : (w : ℂ).re ≠ 0 := by simpa using hw.ne'
  rw [upperFrameBound_eq_upperFrameBoundLp (memLp_two_cauchyKernel hw'),
    ← cauchyKernelLp_def (w : ℂ) hw']
  exact upperFrameBoundLp_le_of_isHilbertFrame (isHilbertFrame_cauchyKernelLp_one hα hα1 hw)

/-- **Theorem 1.1 (`\label{main}`, frame property)** for general
$w \in \mathbb{C} \setminus i\mathbb{R}$: for all $\alpha, \beta > 0$ with $\alpha \beta \le 1$,
the Cauchy kernel generates a Gabor frame at $(\alpha, \beta)$. -/
theorem isGaborFrame_cauchyKernel {α β : ℝ} {w : ℂ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α * β ≤ 1)
    (hw : w.re ≠ 0) :
    IsGaborFrame (cauchyKernel w) α β := by
  rw [isGaborFrame_cauchyKernel_iff_norm hw hβ α]
  exact isGaborFrame_cauchyKernel_one (mul_pos hα hβ) hαβ (mul_pos hβ (abs_pos.mpr hw))

/-- Bundled $L^2$ form of `isGaborFrame_cauchyKernel` on `cauchyKernelLp w hw`. -/
theorem isGaborFrameLp_cauchyKernelLp {α β : ℝ} {w : ℂ} (hα : 0 < α) (hβ : 0 < β)
    (hαβ : α * β ≤ 1) (hw : w.re ≠ 0) :
    IsGaborFrameLp (cauchyKernelLp w hw) α β := by
  obtain ⟨hmem, hlp⟩ := isGaborFrame_iff.mp (isGaborFrame_cauchyKernel hα hβ hαβ hw)
  rwa [cauchyKernelLp_def]

/-- **Theorem 1.1 (`\label{main}`, lower bound)** for general
$w \in \mathbb{C} \setminus i\mathbb{R}$ (Section 2a Remark):
$A(\alpha, \beta; w) \ge \frac{4\pi^2}{\alpha}(e^{2\pi\beta|\mathrm{Re}\,w|} + 1)^{-2}$. -/
theorem lowerFrameBound_cauchyKernel_ge {α β : ℝ} {w : ℂ} (hα : 0 < α) (hβ : 0 < β)
    (hαβ : α * β ≤ 1) (hw : w.re ≠ 0) :
    4 * Real.pi ^ 2 / α * (1 / (Real.exp (2 * Real.pi * β * |w.re|) + 1)) ^ 2 ≤
      lowerFrameBound (cauchyKernel w) α β := by
  rw [lowerFrameBound_cauchyKernel_mul_one hw hβ α]
  have h1 := lowerFrameBound_cauchyKernel_one_ge (mul_pos hα hβ) hαβ (mul_pos hβ (abs_pos.mpr hw))
  have hmul := mul_le_mul_of_nonneg_left h1 hβ.le
  refine le_trans ?_ hmul
  rw [show 2 * Real.pi * (β * |w.re|) = 2 * Real.pi * β * |w.re| by ring]
  field_simp [hα.ne', hβ.ne']; exact le_rfl

/-- **Theorem 1.1 (`\label{main}`, upper bound)** for general
$w \in \mathbb{C} \setminus i\mathbb{R}$ (Section 2a Remark):
$B(\alpha, \beta; w) \le \frac{4\pi^2}{\alpha}
(e^{2\pi\beta|\mathrm{Re}\,w|} / (e^{2\pi\beta|\mathrm{Re}\,w|} - 1))^2$. -/
theorem upperFrameBound_cauchyKernel_le {α β : ℝ} {w : ℂ} (hα : 0 < α) (hβ : 0 < β)
    (hαβ : α * β ≤ 1) (hw : w.re ≠ 0) :
    upperFrameBound (cauchyKernel w) α β ≤
      4 * Real.pi ^ 2 / α *
        (Real.exp (2 * Real.pi * β * |w.re|) / (Real.exp (2 * Real.pi * β * |w.re|) - 1)) ^ 2 := by
  rw [upperFrameBound_cauchyKernel_mul_one hw hβ α]
  have h1 := upperFrameBound_cauchyKernel_one_le (mul_pos hα hβ) hαβ (mul_pos hβ (abs_pos.mpr hw))
  have hmul := mul_le_mul_of_nonneg_left h1 hβ.le
  refine hmul.trans ?_
  rw [show 2 * Real.pi * (β * |w.re|) = 2 * Real.pi * β * |w.re| by ring]
  field_simp [hα.ne', hβ.ne']; exact le_rfl

/-- **Theorem 1.1 (`\label{main}`, lower bound)** specialized to real $w > 0$. -/
theorem lowerFrameBound_cauchyKernel_real_ge {α β w : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hαβ : α * β ≤ 1) (hw : 0 < w) :
    4 * Real.pi ^ 2 / α * (1 / (Real.exp (2 * Real.pi * β * w) + 1)) ^ 2 ≤
      lowerFrameBound (cauchyKernel (w : ℂ)) α β := by
  have h := lowerFrameBound_cauchyKernel_ge (w := (w : ℂ)) hα hβ hαβ (by simpa using hw.ne')
  simpa [abs_of_pos hw] using h

/-- **Theorem 1.1 (`\label{main}`, upper bound)** specialized to real $w > 0$. -/
theorem upperFrameBound_cauchyKernel_real_le {α β w : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hαβ : α * β ≤ 1) (hw : 0 < w) :
    upperFrameBound (cauchyKernel (w : ℂ)) α β ≤
      4 * Real.pi ^ 2 / α *
        (Real.exp (2 * Real.pi * β * w) / (Real.exp (2 * Real.pi * β * w) - 1)) ^ 2 := by
  have h := upperFrameBound_cauchyKernel_le (w := (w : ℂ)) hα hβ hαβ (by simpa using hw.ne')
  simpa [abs_of_pos hw] using h

/-- Sharpness of Theorem 1.1 on the critical hyperbola $\alpha \beta = 1$: both inequalities in
`\eqref{fi}` hold with equality when $\beta = \alpha^{-1}$. -/
theorem frameBounds_cauchyKernel_sharp_critical {α : ℝ} {w : ℂ} (hα : 0 < α) (hw : w.re ≠ 0) :
    lowerFrameBound (cauchyKernel w) α α⁻¹ =
        4 * Real.pi ^ 2 / α * (1 / (Real.exp (2 * Real.pi * α⁻¹ * |w.re|) + 1)) ^ 2 ∧
      upperFrameBound (cauchyKernel w) α α⁻¹ =
        4 * Real.pi ^ 2 / α *
          (Real.exp (2 * Real.pi * α⁻¹ * |w.re|) /
            (Real.exp (2 * Real.pi * α⁻¹ * |w.re|) - 1)) ^ 2 := by
  have harg : 2 * Real.pi * α⁻¹ * |w.re| = 2 * Real.pi * |w.re| / α := by ring
  rw [harg]
  exact ⟨lowerFrameBound_cauchyKernel_critical hα hw, upperFrameBound_cauchyKernel_critical hα hw⟩

/-- Strictly oversampled non-vacuity witness at $(\alpha, \beta, w) = (1/2, 1, 1)$
($\alpha \beta = 1/2 < 1$): `cauchyKernel 1` generates a Gabor frame with explicit bounds from
Theorem 1.1. -/
theorem isGaborFrame_cauchyKernel_half_one_one :
    IsGaborFrame (cauchyKernel 1) (1 / 2) 1 ∧
      8 * Real.pi ^ 2 * (1 / (Real.exp (2 * Real.pi) + 1)) ^ 2 ≤
        lowerFrameBound (cauchyKernel 1) (1 / 2) 1 ∧
      upperFrameBound (cauchyKernel 1) (1 / 2) 1 ≤
        8 * Real.pi ^ 2 * (Real.exp (2 * Real.pi) / (Real.exp (2 * Real.pi) - 1)) ^ 2 := by
  have hα : (0 : ℝ) < 1 / 2 := by norm_num
  have hβ : (0 : ℝ) < 1 := zero_lt_one
  have hαβ : (1 / 2 : ℝ) * 1 ≤ 1 := by norm_num
  have hw : (0 : ℝ) < 1 := zero_lt_one
  refine ⟨isGaborFrame_cauchyKernel hα hβ hαβ (by simp), ?_, ?_⟩
  · have h := lowerFrameBound_cauchyKernel_real_ge hα hβ hαβ hw
    norm_num at h ⊢; linarith
  · have h := upperFrameBound_cauchyKernel_real_le hα hβ hαβ hw
    norm_num at h ⊢; linarith

end Papers.arxiv_2212_08915
