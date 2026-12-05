module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Dorostkar, Ahmad Sabihi, "Fourier
   Series in Fractional Dimensional Space", arXiv:2212.00049 (v1),
   https://arxiv.org/abs/2212.00049. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_00049.RealSeries

import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Complex Fractional Fourier Series, Fractional Derivative Relations, and Counterexamples

Formalization of Sections 3 and 4 (Lemma 2, Theorem 2, and the relations between fractional
derivatives, classical Fourier series, and fractional Fourier series) of Ali Dorostkar and
Ahmad Sabihi, *Fourier Series in Fractional Dimensional Space* (`arXiv:2212.00049v1`),
together with intended-domain sanity checks and compiling counterexamples to source discrepancies.

## Main declarations

- `complexClassicalBasis`, `complexFracBasis`: complex linear basis functions
  $\phi_n(t) = e^{in\omega t}$ and fractional basis functions
  $\phi_n^\alpha(t) = e^{i(n\omega t + \pi\alpha/2)}$ (Section 3, Eqs. (21)–(26)).
- `complexFracBasis_eq_normalized_periodicWeylDeriv`,
  `complexFracBasis_eq_normalized_weylFracDeriv`,
  `tendsto_complexFracBasis_zero`,
  `fracBasisZero_eq_re_complexFracBasis`,
  `fracBasisCos_eq_re_complexFracBasis`, `fracBasisSin_eq_im_complexFracBasis`,
  `complexFracBasis_neg_eq_conj_iff`, `complexFracBasis_neg_ne_conj`: Lemma 2 establishing the
  fractional derivative derivation, real/imaginary decomposition, and failure of conjugate
  symmetry $\phi_{-n}^\alpha \neq (\phi_n^\alpha)^*$ whenever $e^{i\pi\alpha} \neq 1$.
- `complexRealFracSeries`, `complexFfsCoeff`, `complexFractionalFourierSeries`,
  `complexFractionalFourierSeries_eq_complexRealSeries`,
  `complexFractionalFourierSeries_eq_fractionalFourierSeries`, `complexToTrigFfsA₀`,
  `complexToTrigFfsA`, `complexToTrigFfsB`, `fourierCoeff_complexRealFracSeries`,
  `fourierCoeff_fractionalFourierSeries`: full complex-valued Theorem 2 and inverse coefficient
  formulas (Section 3, Eqs. (28)–(31)), specialized also to real series.
- `periodicWeylDeriv_classicalFourierSeries_eq_classical`,
  `periodicWeylDeriv_classicalFourierSeries_zero`,
  `periodicWeylDeriv_classicalFourierSeries_one`,
  `normalizedFracFourierSeries_eq_modified_classical`: Section 4 action of `periodicWeylDeriv`
  on classical Fourier series (including the $A_0 / 2$ mode) and normalized fractional-space
  expansions (Eqs. (32)–(35)).
- `nonvacuity_ffs_example`: concrete non-degenerate trigonometric polynomial verification of
  Theorems 1 and 2.
- `erratum_lemma1_const_one_counterexample`, `erratum_eq15a_counterexample`,
  `erratum_lemma2_neg_index_counterexample`, `erratum_eq29c_index_counterexample`,
  `erratum_eq33_scaling_counterexample`: compiling counterexamples to discrepancies in the
  preprint.

## Source correspondence

- `FFD.tex`, Section 3, Eqs. (21)–(31), Lemma 2,
  and Theorem 2 (lines 274–344); Section 4, Eqs. (32)–(35) (lines 345–367).

## Formalization Notes

- Lemma 1, Eq. (5) (`FFD.tex:166`) & Section 4, Eq. (33) (`FFD.tex:352–353`): states
  $D^\alpha\{1\} = \cos(\pi\alpha/2)$, whereas for the periodic Weyl derivative $D^\alpha\{1\} = 0$
  whenever $\alpha \neq 0$.
- Theorem 1, Eq. (15) first sub-equation (`FFD.tex:230`): missing factor of $1/2$ in
  $a_0\cos(\pi\alpha/2) = \frac{2}{T}\int_{-T/2}^{T/2} f(t;\alpha)\,dt$ (should be $\frac{1}{T}$).
- Lemma 2, Eq. (21) (`FFD.tex:285–289`): claims $\phi_n^\alpha = (n\omega)^{-\alpha}
  D^\alpha\{e^{in\omega t}\} = e^{i(n\omega t + \pi\alpha/2)}$ for $n < 0$ as well as $n > 0$,
  whereas negative modes carry phase $-\pi\alpha/2$.
- Theorem 2, Eq. (29c) (`FFD.tex:324`): left-hand subscript $c_{-n}^\alpha$ instead of $c_n^\alpha$
  for $n \le -1$.
- Section 4, Eq. (33) (`FFD.tex:352`): omitted $(n\omega)^\alpha$ scaling factors when evaluating
  $D^\alpha\{\cos(n\omega t)\}$ and $D^\alpha\{\sin(n\omega t)\}$ from Eq. (32).
-/

@[expose] public section

namespace Papers.arxiv_2212_00049

open scoped Real
open Filter MeasureTheory

/-! ### Complex Basis Functions and Lemma 2 (Section 3, Eqs. (21)–(27)) -/

/-- Complex classical Fourier basis function $\phi_n(t) = e^{in\omega t}$ ($n \in \mathbb{Z}$). -/
noncomputable def complexClassicalBasis (n : ℤ) (ω t : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((n : ℂ) * (ω : ℂ) * (t : ℂ)))

/-- Complex fractional Fourier basis function
$\phi_n^\alpha(t) = e^{i(n\omega t + \pi\alpha/2)}$ ($n \in \mathbb{Z}$, Eq. (26)). -/
noncomputable def complexFracBasis (α : ℝ) (n : ℤ) (ω t : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((n : ℂ) * (ω : ℂ) * (t : ℂ) + (Real.pi : ℂ) * (α : ℂ) / 2))

theorem complexClassicalBasis_def (n : ℤ) (ω t : ℝ) :
    complexClassicalBasis n ω t =
      Complex.exp (Complex.I * ((n : ℂ) * (ω : ℂ) * (t : ℂ))) := rfl

theorem complexFracBasis_def (α : ℝ) (n : ℤ) (ω t : ℝ) :
    complexFracBasis α n ω t =
      Complex.exp (Complex.I * ((n : ℂ) * (ω : ℂ) * (t : ℂ) + (Real.pi : ℂ) * (α : ℂ) / 2)) := rfl

@[simp]
theorem complexFracBasis_zero_order (n : ℤ) (ω t : ℝ) :
    complexFracBasis 0 n ω t = complexClassicalBasis n ω t := by
  simp [complexFracBasis_def, complexClassicalBasis_def]

/-- Lemma 2 (Eq. (21)) via the periodic Weyl fractional derivative on $\mathrm{AddCircle}\ T$
($\omega = 2\pi / T$): for $k \ge 1$,
$\phi_k^\alpha(t) = (k\omega)^{-\alpha} D^\alpha(e_k)(t) = e^{i(k\omega t + \pi\alpha/2)}$. -/
theorem complexFracBasis_eq_normalized_periodicWeylDeriv (α : ℝ) {T : ℝ} [hT : Fact (0 < T)]
    {k : ℕ} (hk : 1 ≤ k) (t : ℝ) :
    ((((k : ℝ) * (2 * Real.pi / T)) ^ α : ℝ) : ℂ)⁻¹ *
        periodicWeylDeriv α (fourier (k : ℤ)) (t : AddCircle T) =
      complexFracBasis α k (2 * Real.pi / T) t := by
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)
  have hpos : 0 < (k : ℝ) * (2 * Real.pi / T) :=
    mul_pos hk' (div_pos (mul_pos two_pos Real.pi_pos) hT.out)
  rw [periodicWeylDeriv_fourier_pos α hk t, weylFracDerivExp_def, ← Complex.ofReal_cpow hpos.le,
    ← mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hpos α).ne'),
    one_mul, complexFracBasis_def]
  congr 1
  push_cast
  ring

/-- Lemma 2 (Eq. (21)) via the oscillatory formula: for $n \ge 1$ and $\omega > 0$,
$\phi_n^\alpha(t) = (n\omega)^{-\alpha} D^\alpha\{\phi_n(t)\} =
(n\omega)^{-\alpha}(in\omega)^\alpha e^{in\omega t}$. -/
theorem complexFracBasis_eq_normalized_weylFracDeriv (α : ℝ) {n : ℕ} (hn : 1 ≤ n)
    {ω : ℝ} (hω : 0 < ω) (t : ℝ) :
    (((n * ω) ^ α : ℝ) : ℂ)⁻¹ *
        ((Complex.I * (((n : ℝ) * ω : ℝ) : ℂ)) ^ (α : ℂ) * complexClassicalBasis n ω t) =
      complexFracBasis α n ω t := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  have hpos : 0 < (n : ℝ) * ω := mul_pos hn' hω
  have hcast : Complex.I * (((n : ℝ) * ω : ℝ) * (t : ℂ)) =
      Complex.I * (((n : ℤ) : ℂ) * (ω : ℂ) * (t : ℂ)) := by
    push_cast
    ring
  rw [complexClassicalBasis_def, ← hcast, weylFracDerivExp_eq_i_cpow α hpos t,
    weylFracDerivExp_def, ← Complex.ofReal_cpow hpos.le, ← mul_assoc,
    inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hpos α).ne'), one_mul,
    complexFracBasis_def]
  congr 1
  push_cast
  ring

/-- Lemma 2 (Eq. (22)): zero-frequency limit $\lim_{\lambda \to 0} e^{i(\lambda t + \pi\alpha/2)} =
e^{i\pi\alpha/2} = \phi_0^\alpha(t)$. -/
theorem tendsto_complexFracBasis_zero (α ω t : ℝ) :
    Tendsto (fun lam : ℝ ↦
        Complex.exp (Complex.I * ((lam : ℂ) * (t : ℂ) + (Real.pi : ℂ) * (α : ℂ) / 2)))
      (nhds 0) (nhds (complexFracBasis α 0 ω t)) := by
  have hcont : Continuous (fun lam : ℝ ↦
      Complex.exp (Complex.I * ((lam : ℂ) * (t : ℂ) + (Real.pi : ℂ) * (α : ℂ) / 2))) :=
    Complex.continuous_exp.comp (continuous_const.mul
      ((Complex.continuous_ofReal.mul continuous_const).add continuous_const))
  simpa [complexFracBasis_def] using hcont.tendsto 0

private lemma complexFracBasis_eq_cos_add_sin_mul_I (α : ℝ) (n : ℤ) (ω t : ℝ) :
    complexFracBasis α n ω t =
      (Real.cos ((n : ℝ) * ω * t + Real.pi * α / 2) : ℂ) +
        (Real.sin ((n : ℝ) * ω * t + Real.pi * α / 2) : ℂ) * Complex.I := by
  rw [complexFracBasis_def]
  have harg : Complex.I * ((n : ℂ) * (ω : ℂ) * (t : ℂ) + (Real.pi : ℂ) * (α : ℂ) / 2) =
      ↑((n : ℝ) * ω * t + Real.pi * α / 2) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]

/-- Lemma 2 (Eq. (23)): $\varphi_0^\alpha(t) = \frac{\phi_0^\alpha + (\phi_0^\alpha)^*}{2} =
\Re\{\phi_0^\alpha\}$. -/
theorem fracBasisZero_eq_re_complexFracBasis (α ω t : ℝ) :
    ((fracBasisZero α t : ℝ) : ℂ) =
      (complexFracBasis α 0 ω t + starRingEnd ℂ (complexFracBasis α 0 ω t)) / 2 := by
  rw [complexFracBasis_eq_cos_add_sin_mul_I, map_add, map_mul, Complex.conj_ofReal,
    Complex.conj_ofReal, Complex.conj_I]
  simp only [fracBasisZero_apply, Int.cast_zero, zero_mul, zero_add]
  ring

/-- Lemma 2 (Eq. (24)): $\varphi_{1,n}^\alpha(t) = \frac{\phi_n^\alpha + (\phi_n^\alpha)^*}{2} =
\Re\{\phi_n^\alpha\}$. -/
theorem fracBasisCos_eq_re_complexFracBasis (α : ℝ) (n : ℕ) (ω t : ℝ) :
    ((fracBasisCos α n ω t : ℝ) : ℂ) =
      (complexFracBasis α n ω t + starRingEnd ℂ (complexFracBasis α n ω t)) / 2 := by
  rw [complexFracBasis_eq_cos_add_sin_mul_I, map_add, map_mul, Complex.conj_ofReal,
    Complex.conj_ofReal, Complex.conj_I]
  simp only [fracBasisCos_apply, Int.cast_natCast]
  ring

/-- Lemma 2 (Eq. (25)): $\varphi_{2,n}^\alpha(t) = \frac{\phi_n^\alpha - (\phi_n^\alpha)^*}{2i} =
\Im\{\phi_n^\alpha\}$. -/
theorem fracBasisSin_eq_im_complexFracBasis (α : ℝ) (n : ℕ) (ω t : ℝ) :
    ((fracBasisSin α n ω t : ℝ) : ℂ) =
      (complexFracBasis α n ω t - starRingEnd ℂ (complexFracBasis α n ω t)) / (2 * Complex.I) := by
  rw [complexFracBasis_eq_cos_add_sin_mul_I, map_add, map_mul, Complex.conj_ofReal,
    Complex.conj_ofReal, Complex.conj_I]
  simp only [fracBasisSin_apply, Int.cast_natCast]
  have hsub :
      ((Real.cos ((n : ℝ) * ω * t + Real.pi * α / 2) : ℂ) +
        (Real.sin ((n : ℝ) * ω * t + Real.pi * α / 2) : ℂ) * Complex.I) -
      ((Real.cos ((n : ℝ) * ω * t + Real.pi * α / 2) : ℂ) +
        (Real.sin ((n : ℝ) * ω * t + Real.pi * α / 2) : ℂ) * -Complex.I) =
      (Real.sin ((n : ℝ) * ω * t + Real.pi * α / 2) : ℂ) * (2 * Complex.I) := by
    ring
  rw [hsub, mul_div_cancel_right₀ _ (mul_ne_zero two_ne_zero Complex.I_ne_zero)]

/-- In classical Fourier analysis ($\alpha = 0$), $\phi_{-n} = (\phi_n)^*$. -/
theorem complexClassicalBasis_neg (n : ℤ) (ω t : ℝ) :
    complexClassicalBasis (-n) ω t = starRingEnd ℂ (complexClassicalBasis n ω t) := by
  rw [complexClassicalBasis_def, complexClassicalBasis_def, ← Complex.exp_conj, map_mul,
    Complex.conj_I, map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal]
  congr 1
  simp only [Int.cast_neg, map_intCast]
  ring

/-- In fractional space, $\phi_{-n}^\alpha(t) = e^{i\pi\alpha} (\phi_n^\alpha(t))^*$. -/
theorem complexFracBasis_neg_eq_phase_mul_conj (α : ℝ) (n : ℤ) (ω t : ℝ) :
    complexFracBasis α (-n) ω t =
      Complex.exp (Complex.I * ((Real.pi : ℂ) * (α : ℂ))) *
        starRingEnd ℂ (complexFracBasis α n ω t) := by
  rw [complexFracBasis_def, complexFracBasis_def, ← Complex.exp_conj, ← Complex.exp_add,
    map_mul, Complex.conj_I, map_add, map_mul, map_mul, map_div₀, map_mul,
    Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_ofReal]
  congr 1
  simp only [Int.cast_neg, map_intCast, map_ofNat]
  ring

/-- Sharp characterization of Eq. (27): $\phi_{-n}^\alpha(t) = (\phi_n^\alpha(t))^*$ holds if and
only if $e^{i\pi\alpha} = 1$ (i.e., $\alpha \in 2\mathbb{Z}$). -/
theorem complexFracBasis_neg_eq_conj_iff (α : ℝ) (n : ℤ) (ω t : ℝ) :
    complexFracBasis α (-n) ω t = starRingEnd ℂ (complexFracBasis α n ω t) ↔
      Complex.exp (Complex.I * ((Real.pi : ℂ) * (α : ℂ))) = 1 := by
  rw [complexFracBasis_neg_eq_phase_mul_conj]
  have hne : starRingEnd ℂ (complexFracBasis α n ω t) ≠ 0 := by
    rw [map_ne_zero, complexFracBasis_def]
    exact Complex.exp_ne_zero _
  constructor
  · intro heq
    have hmul : Complex.exp (Complex.I * ((Real.pi : ℂ) * (α : ℂ))) *
        starRingEnd ℂ (complexFracBasis α n ω t) =
        1 * starRingEnd ℂ (complexFracBasis α n ω t) := by
      simpa using heq
    exact mul_right_cancel₀ hne hmul
  · intro hexp1
    rw [hexp1, one_mul]

/-- Eq. (27): unlike the classical case $\alpha = 0$, conjugate symmetry
$\phi_{-n}^\alpha = (\phi_n^\alpha)^*$ fails whenever $e^{i\pi\alpha} \neq 1$. -/
theorem complexFracBasis_neg_ne_conj (α : ℝ) (n : ℤ) (ω t : ℝ)
    (hexp : Complex.exp (Complex.I * ((Real.pi : ℂ) * (α : ℂ))) ≠ 1) :
    complexFracBasis α (-n) ω t ≠ starRingEnd ℂ (complexFracBasis α n ω t) :=
  mt (complexFracBasis_neg_eq_conj_iff α n ω t).mp hexp

/-! ### Complex Fractional Fourier Series and Theorem 2 (Section 3, Eqs. (28)–(31)) -/

/-- Trigonometric-form fractional Fourier series with complex coefficients
$(a_0, a_n, b_n)_{n \ge 1}$ (right-hand side of Theorem 2, Eq. (28)):
$a_0 \cos(\pi\alpha/2) + \sum_{n=1}^\infty a_n \cos(n\omega t + \pi\alpha/2) +
\sum_{n=1}^\infty b_n \sin(n\omega t + \pi\alpha/2)$. -/
noncomputable def complexRealFracSeries (α : ℝ) (a₀ : ℂ) (a b : ℕ → ℂ) (ω t : ℝ) : ℂ :=
  a₀ * (fracBasisZero α t : ℂ) +
    (∑' n : ℕ, a (n + 1) * (fracBasisCos α (n + 1) ω t : ℂ)) +
    (∑' n : ℕ, b (n + 1) * (fracBasisSin α (n + 1) ω t : ℂ))

/-- Complex fractional Fourier coefficients $c_n^\alpha$ ($n \in \mathbb{Z}$) corresponding to
complex trigonometric-form fractional coefficients $(a_0, a_n, b_n)_{n \ge 1}$
(Theorem 2, Eq. (29)):
- $c_0^\alpha = a_0 \cos(\pi\alpha/2) e^{-i\pi\alpha/2}$,
- $c_n^\alpha = \frac{1}{2}(a_n - i b_n)$ for $n \ge 1$,
- $c_{-n}^\alpha = \frac{1}{2}(a_n + i b_n) e^{-i\pi\alpha}$ for $n \ge 1$ (equivalently
  $c_n^\alpha = \frac{1}{2}(a_{-n} + i b_{-n}) e^{-i\pi\alpha}$ for $n \le -1$). -/
noncomputable def complexFfsCoeff (α : ℝ) (a₀ : ℂ) (a b : ℕ → ℂ) (n : ℤ) : ℂ :=
  if n = 0 then
    a₀ * (Real.cos (Real.pi * α / 2) : ℂ) * Complex.exp (-Complex.I * (Real.pi * α / 2))
  else if 0 < n then
    (a n.natAbs - Complex.I * b n.natAbs) / 2
  else
    (a n.natAbs + Complex.I * b n.natAbs) / 2 * Complex.exp (-Complex.I * (Real.pi * α))

/-- Bilateral complex fractional Fourier series
$\sum_{n=-\infty}^{+\infty} c_n^\alpha e^{i(n\omega t + \pi\alpha/2)}$ (Eq. (28)). -/
noncomputable def complexFractionalFourierSeries (α : ℝ) (c : ℤ → ℂ) (ω t : ℝ) : ℂ :=
  ∑' n : ℤ, c n * complexFracBasis α n ω t

/-- Inverse zeroth trigonometric fractional coefficient from bilateral complex coefficients
$c : \mathbb{Z} \to \mathbb{C}$ when $\cos(\pi\alpha/2) \neq 0$:
$a_0 = c_0^\alpha e^{i\pi\alpha/2} / \cos(\pi\alpha/2)$. -/
noncomputable def complexToTrigFfsA₀ (α : ℝ) (c : ℤ → ℂ) : ℂ :=
  c 0 * Complex.exp (Complex.I * ((Real.pi : ℂ) * (α : ℂ) / 2)) /
    (Real.cos (Real.pi * α / 2) : ℂ)

/-- Inverse $k$-th cosine trigonometric fractional coefficient from bilateral complex coefficients
$c : \mathbb{Z} \to \mathbb{C}$ ($k \ge 1$):
$a_k = c_k^\alpha + c_{-k}^\alpha e^{i\pi\alpha}$. -/
noncomputable def complexToTrigFfsA (α : ℝ) (c : ℤ → ℂ) (k : ℕ) : ℂ :=
  c (k : ℤ) + c (-(k : ℤ)) * Complex.exp (Complex.I * ((Real.pi : ℂ) * (α : ℂ)))

/-- Inverse $k$-th sine trigonometric fractional coefficient from bilateral complex coefficients
$c : \mathbb{Z} \to \mathbb{C}$ ($k \ge 1$):
$b_k = i(c_k^\alpha - c_{-k}^\alpha e^{i\pi\alpha})$. -/
noncomputable def complexToTrigFfsB (α : ℝ) (c : ℤ → ℂ) (k : ℕ) : ℂ :=
  Complex.I * (c (k : ℤ) - c (-(k : ℤ)) * Complex.exp (Complex.I * ((Real.pi : ℂ) * (α : ℂ))))

theorem complexRealFracSeries_def (α : ℝ) (a₀ : ℂ) (a b : ℕ → ℂ) (ω t : ℝ) :
    complexRealFracSeries α a₀ a b ω t =
      a₀ * (fracBasisZero α t : ℂ) +
        (∑' n : ℕ, a (n + 1) * (fracBasisCos α (n + 1) ω t : ℂ)) +
        (∑' n : ℕ, b (n + 1) * (fracBasisSin α (n + 1) ω t : ℂ)) := rfl

theorem complexFfsCoeff_zero (α : ℝ) (a₀ : ℂ) (a b : ℕ → ℂ) :
    complexFfsCoeff α a₀ a b 0 =
      a₀ * (Real.cos (Real.pi * α / 2) : ℂ) * Complex.exp (-Complex.I * (Real.pi * α / 2)) := by
  simp [complexFfsCoeff]

theorem complexFfsCoeff_pos (α : ℝ) (a₀ : ℂ) (a b : ℕ → ℂ) {k : ℕ} (hk : 1 ≤ k) :
    complexFfsCoeff α a₀ a b k = (a k - Complex.I * b k) / 2 := by
  have hk0 : k ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)
  have hkpos : 0 < k := Nat.lt_of_lt_of_le Nat.zero_lt_one hk
  simp [complexFfsCoeff, hk0, hkpos]

theorem complexFfsCoeff_neg (α : ℝ) (a₀ : ℂ) (a b : ℕ → ℂ) {k : ℕ} (hk : 1 ≤ k) :
    complexFfsCoeff α a₀ a b (-k) =
      (a k + Complex.I * b k) / 2 * Complex.exp (-Complex.I * (Real.pi * α)) := by
  have hk0 : k ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)
  simp [complexFfsCoeff, hk0]

theorem complexToTrigFfsA₀_complexFfsCoeff (α : ℝ) (hcos : Real.cos (Real.pi * α / 2) ≠ 0)
    (a₀ : ℂ) (a b : ℕ → ℂ) :
    complexToTrigFfsA₀ α (complexFfsCoeff α a₀ a b) = a₀ := by
  rw [complexToTrigFfsA₀, complexFfsCoeff_zero, mul_assoc _ (Complex.exp _), ← Complex.exp_add]
  have harg : -Complex.I * ((Real.pi : ℂ) * (α : ℂ) / 2) +
      Complex.I * ((Real.pi : ℂ) * (α : ℂ) / 2) = 0 := by ring
  rw [harg, Complex.exp_zero, mul_one,
    mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hcos)]

theorem complexToTrigFfsA_complexFfsCoeff (α : ℝ) (a₀ : ℂ) (a b : ℕ → ℂ) {k : ℕ} (hk : 1 ≤ k) :
    complexToTrigFfsA α (complexFfsCoeff α a₀ a b) k = a k := by
  rw [complexToTrigFfsA, complexFfsCoeff_pos α a₀ a b hk, complexFfsCoeff_neg α a₀ a b hk,
    mul_assoc, ← Complex.exp_add]
  have harg : -Complex.I * ((Real.pi : ℂ) * (α : ℂ)) +
      Complex.I * ((Real.pi : ℂ) * (α : ℂ)) = 0 := by ring
  rw [harg, Complex.exp_zero, mul_one]
  ring

theorem complexToTrigFfsB_complexFfsCoeff (α : ℝ) (a₀ : ℂ) (a b : ℕ → ℂ) {k : ℕ} (hk : 1 ≤ k) :
    complexToTrigFfsB α (complexFfsCoeff α a₀ a b) k = b k := by
  rw [complexToTrigFfsB, complexFfsCoeff_pos α a₀ a b hk, complexFfsCoeff_neg α a₀ a b hk,
    mul_assoc, ← Complex.exp_add]
  have harg : -Complex.I * ((Real.pi : ℂ) * (α : ℂ)) +
      Complex.I * ((Real.pi : ℂ) * (α : ℂ)) = 0 := by ring
  rw [harg, Complex.exp_zero, mul_one]
  calc Complex.I * ((a k - Complex.I * b k) / 2 - (a k + Complex.I * b k) / 2)
      = -(Complex.I ^ 2) * b k := by ring
    _ = b k := by rw [Complex.I_sq]; ring

theorem complexFfsCoeff_complexToTrigFfs (α : ℝ) (hcos : Real.cos (Real.pi * α / 2) ≠ 0)
    (c : ℤ → ℂ) (n : ℤ) :
    complexFfsCoeff α (complexToTrigFfsA₀ α c) (complexToTrigFfsA α c)
      (complexToTrigFfsB α c) n = c n := by
  by_cases hn0 : n = 0
  · subst hn0
    rw [complexFfsCoeff_zero, complexToTrigFfsA₀,
      div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hcos), mul_assoc, ← Complex.exp_add]
    have harg : Complex.I * ((Real.pi : ℂ) * (α : ℂ) / 2) +
        -Complex.I * ((Real.pi : ℂ) * (α : ℂ) / 2) = 0 := by ring
    rw [harg, Complex.exp_zero, mul_one]
  · obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg n
    · have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (by exact_mod_cast hn0)
      rw [complexFfsCoeff_pos α _ _ _ hk, complexToTrigFfsA, complexToTrigFfsB]
      calc (c (k : ℤ) + c (-(k : ℤ)) * Complex.exp (Complex.I * ((Real.pi : ℂ) * (α : ℂ))) -
            Complex.I * (Complex.I * (c (k : ℤ) -
              c (-(k : ℤ)) * Complex.exp (Complex.I * ((Real.pi : ℂ) * (α : ℂ)))))) / 2
          = (c (k : ℤ) * (1 - Complex.I ^ 2) +
              c (-(k : ℤ)) * Complex.exp (Complex.I * ((Real.pi : ℂ) * (α : ℂ))) *
                (1 + Complex.I ^ 2)) / 2 := by ring
        _ = c (k : ℤ) := by rw [Complex.I_sq]; ring
    · have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (by
        intro hk0; apply hn0; simp [hk0])
      rw [complexFfsCoeff_neg α _ _ _ hk, complexToTrigFfsA, complexToTrigFfsB]
      have hmid :
          (c (k : ℤ) + c (-(k : ℤ)) * Complex.exp (Complex.I * ((Real.pi : ℂ) * (α : ℂ))) +
            Complex.I * (Complex.I * (c (k : ℤ) -
              c (-(k : ℤ)) * Complex.exp (Complex.I * ((Real.pi : ℂ) * (α : ℂ)))))) / 2 =
          c (-(k : ℤ)) * Complex.exp (Complex.I * ((Real.pi : ℂ) * (α : ℂ))) := by
        calc (c (k : ℤ) + c (-(k : ℤ)) * Complex.exp (Complex.I * ((Real.pi : ℂ) * (α : ℂ))) +
              Complex.I * (Complex.I * (c (k : ℤ) -
                c (-(k : ℤ)) * Complex.exp (Complex.I * ((Real.pi : ℂ) * (α : ℂ)))))) / 2
            = (c (k : ℤ) * (1 + Complex.I ^ 2) +
                c (-(k : ℤ)) * Complex.exp (Complex.I * ((Real.pi : ℂ) * (α : ℂ))) *
                  (1 - Complex.I ^ 2)) / 2 := by ring
          _ = c (-(k : ℤ)) * Complex.exp (Complex.I * ((Real.pi : ℂ) * (α : ℂ))) := by
              rw [Complex.I_sq]; ring
      rw [hmid, mul_assoc, ← Complex.exp_add]
      have harg : Complex.I * ((Real.pi : ℂ) * (α : ℂ)) +
          -Complex.I * ((Real.pi : ℂ) * (α : ℂ)) = 0 := by ring
      rw [harg, Complex.exp_zero, mul_one]

private lemma norm_complexFfsCoeff_mul_basis_pos (α : ℝ) (a₀ : ℂ) (a b : ℕ → ℂ)
    (ω t : ℝ) (n : ℕ) :
    ‖complexFfsCoeff α a₀ a b (n + 1 : ℕ) * complexFracBasis α (n + 1 : ℕ) ω t‖ ≤
      ‖a (n + 1)‖ + ‖b (n + 1)‖ := by
  rw [norm_mul, complexFfsCoeff_pos α a₀ a b (Nat.succ_pos n)]
  have hnorm_basis : ‖complexFracBasis α (n + 1 : ℕ) ω t‖ = 1 := by
    rw [complexFracBasis_def]
    have harg : Complex.I * ((((n + 1 : ℕ) : ℤ) : ℂ) * (ω : ℂ) * (t : ℂ) +
        (Real.pi : ℂ) * (α : ℂ) / 2) =
        ↑(((n + 1 : ℕ) : ℝ) * ω * t + Real.pi * α / 2) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  rw [hnorm_basis, mul_one, norm_div, Complex.norm_ofNat]
  calc ‖a (n + 1) - Complex.I * b (n + 1)‖ / 2
      ≤ (‖a (n + 1)‖ + ‖Complex.I * b (n + 1)‖) / 2 := by
        gcongr
        exact norm_sub_le _ _
    _ = (‖a (n + 1)‖ + ‖b (n + 1)‖) / 2 := by
        simp
    _ ≤ ‖a (n + 1)‖ + ‖b (n + 1)‖ := by
        linarith [norm_nonneg (a (n + 1)), norm_nonneg (b (n + 1))]

private lemma norm_complexFfsCoeff_mul_basis_neg (α : ℝ) (a₀ : ℂ) (a b : ℕ → ℂ)
    (ω t : ℝ) (n : ℕ) :
    ‖complexFfsCoeff α a₀ a b (-(n + 1 : ℕ)) * complexFracBasis α (-(n + 1 : ℕ)) ω t‖ ≤
      ‖a (n + 1)‖ + ‖b (n + 1)‖ := by
  rw [norm_mul, complexFfsCoeff_neg α a₀ a b (Nat.succ_pos n), norm_mul]
  have hnorm_phase : ‖Complex.exp (-Complex.I * (Real.pi * α))‖ = 1 := by
    have harg : -Complex.I * ((Real.pi : ℂ) * (α : ℂ)) = ↑(-(Real.pi * α)) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  have hnorm_basis : ‖complexFracBasis α (-(n + 1 : ℕ)) ω t‖ = 1 := by
    rw [complexFracBasis_def]
    have harg : Complex.I * (((-(n + 1 : ℕ) : ℤ) : ℂ) * (ω : ℂ) * (t : ℂ) +
        (Real.pi : ℂ) * (α : ℂ) / 2) =
        ↑(((-(n + 1 : ℕ) : ℤ) : ℝ) * ω * t + Real.pi * α / 2) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  rw [hnorm_phase, hnorm_basis, mul_one, mul_one, norm_div, Complex.norm_ofNat]
  calc ‖a (n + 1) + Complex.I * b (n + 1)‖ / 2
      ≤ (‖a (n + 1)‖ + ‖Complex.I * b (n + 1)‖) / 2 := by
        gcongr
        exact norm_add_le _ _
    _ = (‖a (n + 1)‖ + ‖b (n + 1)‖) / 2 := by
        simp
    _ ≤ ‖a (n + 1)‖ + ‖b (n + 1)‖ := by
        linarith [norm_nonneg (a (n + 1)), norm_nonneg (b (n + 1))]

private lemma complexFfs_pair_eq_complexReal_mode (α : ℝ) (a₀ : ℂ) (a b : ℕ → ℂ)
    (ω t : ℝ) (n : ℕ) :
    complexFfsCoeff α a₀ a b (n + 1 : ℕ) * complexFracBasis α (n + 1 : ℕ) ω t +
      complexFfsCoeff α a₀ a b (-(n + 1 : ℕ)) * complexFracBasis α (-(n + 1 : ℕ)) ω t =
    a (n + 1) * (fracBasisCos α (n + 1) ω t : ℂ) +
      b (n + 1) * (fracBasisSin α (n + 1) ω t : ℂ) := by
  rw [complexFfsCoeff_pos α a₀ a b (Nat.succ_pos n),
    complexFfsCoeff_neg α a₀ a b (Nat.succ_pos n),
    complexFracBasis_eq_cos_add_sin_mul_I, complexFracBasis_def]
  have hneg_exp :
      Complex.exp (-Complex.I * (Real.pi * α)) *
        Complex.exp (Complex.I * (((-(n + 1 : ℕ) : ℤ) : ℂ) * (ω : ℂ) * (t : ℂ) +
          (Real.pi : ℂ) * (α : ℂ) / 2)) =
      Complex.exp (-(↑(((n + 1 : ℕ) : ℝ) * ω * t + Real.pi * α / 2) * Complex.I)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hneg_euler :
      Complex.exp (-(↑(((n + 1 : ℕ) : ℝ) * ω * t + Real.pi * α / 2) * Complex.I)) =
        (Real.cos (((n + 1 : ℕ) : ℝ) * ω * t + Real.pi * α / 2) : ℂ) -
          (Real.sin (((n + 1 : ℕ) : ℝ) * ω * t + Real.pi * α / 2) : ℂ) * Complex.I := by
    rw [← neg_mul, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
      Complex.ofReal_cos, Complex.ofReal_sin]
    ring
  calc ((a (n + 1) - Complex.I * b (n + 1)) / 2) *
        ((Real.cos (((n + 1 : ℕ) : ℝ) * ω * t + Real.pi * α / 2) : ℂ) +
          (Real.sin (((n + 1 : ℕ) : ℝ) * ω * t + Real.pi * α / 2) : ℂ) * Complex.I) +
      ((a (n + 1) + Complex.I * b (n + 1)) / 2 *
        Complex.exp (-Complex.I * (Real.pi * α))) *
        Complex.exp (Complex.I * (((-(n + 1 : ℕ) : ℤ) : ℂ) * (ω : ℂ) * (t : ℂ) +
          (Real.pi : ℂ) * (α : ℂ) / 2))
      = ((a (n + 1) - Complex.I * b (n + 1)) / 2) *
          ((Real.cos (((n + 1 : ℕ) : ℝ) * ω * t + Real.pi * α / 2) : ℂ) +
            (Real.sin (((n + 1 : ℕ) : ℝ) * ω * t + Real.pi * α / 2) : ℂ) * Complex.I) +
        ((a (n + 1) + Complex.I * b (n + 1)) / 2) *
          ((Real.cos (((n + 1 : ℕ) : ℝ) * ω * t + Real.pi * α / 2) : ℂ) -
            (Real.sin (((n + 1 : ℕ) : ℝ) * ω * t + Real.pi * α / 2) : ℂ) * Complex.I) := by
        rw [mul_assoc _ (Complex.exp _), hneg_exp, hneg_euler]
    _ = a (n + 1) * (fracBasisCos α (n + 1) ω t : ℂ) +
          b (n + 1) * (fracBasisSin α (n + 1) ω t : ℂ) := by
        simp only [fracBasisCos_apply, fracBasisSin_apply]
        calc ((a (n + 1) - Complex.I * b (n + 1)) / 2) *
              ((Real.cos (((n + 1 : ℕ) : ℝ) * ω * t + Real.pi * α / 2) : ℂ) +
                (Real.sin (((n + 1 : ℕ) : ℝ) * ω * t + Real.pi * α / 2) : ℂ) * Complex.I) +
            ((a (n + 1) + Complex.I * b (n + 1)) / 2) *
              ((Real.cos (((n + 1 : ℕ) : ℝ) * ω * t + Real.pi * α / 2) : ℂ) -
                (Real.sin (((n + 1 : ℕ) : ℝ) * ω * t + Real.pi * α / 2) : ℂ) * Complex.I)
            = a (n + 1) * (Real.cos (((n + 1 : ℕ) : ℝ) * ω * t + Real.pi * α / 2) : ℂ) -
              b (n + 1) * (Real.sin (((n + 1 : ℕ) : ℝ) * ω * t + Real.pi * α / 2) : ℂ) *
                (Complex.I ^ 2) := by ring
          _ = a (n + 1) * (Real.cos (((n + 1 : ℕ) : ℝ) * ω * t + Real.pi * α / 2) : ℂ) +
              b (n + 1) * (Real.sin (((n + 1 : ℕ) : ℝ) * ω * t + Real.pi * α / 2) : ℂ) := by
              rw [Complex.I_sq]; ring

/-- Theorem 2 (Eq. (28), full complex-valued form): for complex coefficients
$(a_0, a_n, b_n)_{n \ge 1}$ with $\sum_{n=0}^\infty \|a_n\| < \infty$ and
$\sum_{n=0}^\infty \|b_n\| < \infty$, the bilateral complex fractional Fourier series with
coefficients $c_n^\alpha$ equals $f(t; \alpha)$. -/
theorem complexFractionalFourierSeries_eq_complexRealSeries (α : ℝ) (a₀ : ℂ) {a b : ℕ → ℂ}
    (ha : Summable (fun n ↦ ‖a n‖)) (hb : Summable (fun n ↦ ‖b n‖)) (ω t : ℝ) :
    complexFractionalFourierSeries α (complexFfsCoeff α a₀ a b) ω t =
      complexRealFracSeries α a₀ a b ω t := by
  have hab : Summable (fun n : ℕ ↦ ‖a (n + 1)‖ + ‖b (n + 1)‖) :=
    ((summable_nat_add_iff 1).mpr ha).add ((summable_nat_add_iff 1).mpr hb)
  have hf_pos : Summable (fun n : ℕ ↦
      complexFfsCoeff α a₀ a b ((n : ℤ) + 1) * complexFracBasis α ((n : ℤ) + 1) ω t) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      Summable.of_norm_bounded hab (norm_complexFfsCoeff_mul_basis_pos α a₀ a b ω t)
  have hf_neg : Summable (fun n : ℕ ↦
      complexFfsCoeff α a₀ a b (-((n : ℤ) + 1)) * complexFracBasis α (-((n : ℤ) + 1)) ω t) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      Summable.of_norm_bounded hab (norm_complexFfsCoeff_mul_basis_neg α a₀ a b ω t)
  rw [complexFractionalFourierSeries, tsum_of_add_one_of_neg_add_one hf_pos hf_neg,
    add_assoc, add_comm (complexFfsCoeff α a₀ a b 0 * complexFracBasis α 0 ω t),
    ← add_assoc, ← hf_pos.tsum_add hf_neg]
  have hzero : complexFfsCoeff α a₀ a b 0 * complexFracBasis α 0 ω t =
      a₀ * (fracBasisZero α t : ℂ) := by
    rw [complexFfsCoeff_zero, complexFracBasis_def, mul_assoc, ← Complex.exp_add]
    have harg : -Complex.I * ((Real.pi : ℂ) * (α : ℂ) / 2) +
        Complex.I * (((0 : ℤ) : ℂ) * (ω : ℂ) * (t : ℂ) + (Real.pi : ℂ) * (α : ℂ) / 2) = 0 := by
      simp only [Int.cast_zero]
      ring
    rw [harg, Complex.exp_zero, mul_one, fracBasisZero_apply]
  have hpair : (∑' n : ℕ,
      (complexFfsCoeff α a₀ a b ((n : ℤ) + 1) * complexFracBasis α ((n : ℤ) + 1) ω t +
        complexFfsCoeff α a₀ a b (-((n : ℤ) + 1)) * complexFracBasis α (-((n : ℤ) + 1)) ω t)) =
      (∑' n : ℕ, a (n + 1) * (fracBasisCos α (n + 1) ω t : ℂ)) +
        (∑' n : ℕ, b (n + 1) * (fracBasisSin α (n + 1) ω t : ℂ)) := by
    have hsc : Summable (fun n : ℕ ↦ a (n + 1) * (fracBasisCos α (n + 1) ω t : ℂ)) := by
      refine Summable.of_norm_bounded ((summable_nat_add_iff 1).mpr ha) fun n ↦ ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, fracBasisCos_apply]
      exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one _)
    have hss : Summable (fun n : ℕ ↦ b (n + 1) * (fracBasisSin α (n + 1) ω t : ℂ)) := by
      refine Summable.of_norm_bounded ((summable_nat_add_iff 1).mpr hb) fun n ↦ ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, fracBasisSin_apply]
      exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_sin_le_one _)
    have hterm_eq : (fun n : ℕ ↦
        complexFfsCoeff α a₀ a b ((n : ℤ) + 1) * complexFracBasis α ((n : ℤ) + 1) ω t +
        complexFfsCoeff α a₀ a b (-((n : ℤ) + 1)) * complexFracBasis α (-((n : ℤ) + 1)) ω t) =
        (fun n : ℕ ↦
          a (n + 1) * (fracBasisCos α (n + 1) ω t : ℂ) +
          b (n + 1) * (fracBasisSin α (n + 1) ω t : ℂ)) := by
      ext n
      simpa only [Nat.cast_add, Nat.cast_one] using
        complexFfs_pair_eq_complexReal_mode α a₀ a b ω t n
    rw [hterm_eq, hsc.tsum_add hss]
  rw [hzero, hpair, complexRealFracSeries_def]
  ring

/-- Theorem 2 (Eq. (28), real-coefficient specialization): for real coefficients
$(a_0, a_n, b_n)_{n \ge 1}$, the bilateral complex fractional Fourier series equals the real
fractional Fourier series $f(t; \alpha)$. -/
theorem complexFractionalFourierSeries_eq_fractionalFourierSeries (α a₀ : ℝ) {a b : ℕ → ℝ}
    (ha : Summable (fun n ↦ |a n|)) (hb : Summable (fun n ↦ |b n|)) (ω t : ℝ) :
    complexFractionalFourierSeries α
        (complexFfsCoeff α (a₀ : ℂ) (fun n ↦ (a n : ℂ)) (fun n ↦ (b n : ℂ))) ω t =
      (fractionalFourierSeries α a₀ a b ω t : ℂ) := by
  have ha' : Summable (fun n ↦ ‖(a n : ℂ)‖) := by
    simpa [Complex.norm_real] using ha
  have hb' : Summable (fun n ↦ ‖(b n : ℂ)‖) := by
    simpa [Complex.norm_real] using hb
  rw [complexFractionalFourierSeries_eq_complexRealSeries α (a₀ : ℂ) ha' hb' ω t,
    complexRealFracSeries_def, fractionalFourierSeries_def, Complex.ofReal_add, Complex.ofReal_add,
    Complex.ofReal_mul, Complex.ofReal_tsum, Complex.ofReal_tsum]
  simp only [Complex.ofReal_mul]

/-- Bridge to Mathlib's `AddCircle.fourierCoeff` (full complex-valued form): for any $T$-periodic
function $f : \mathrm{AddCircle}\ T \to \mathbb{C}$ agreeing with
`complexRealFracSeries α a₀ a b (2 * Real.pi / T)`, its $n$-th classical complex Fourier
coefficient equals $c_n^\alpha e^{i\pi\alpha/2}$ for every $n \in \mathbb{Z}$. -/
theorem fourierCoeff_complexRealFracSeries (α : ℝ) (a₀ : ℂ) {a b : ℕ → ℂ}
    (ha : Summable (fun n ↦ ‖a n‖)) (hb : Summable (fun n ↦ ‖b n‖))
    {T : ℝ} [hT : Fact (0 < T)] {f : AddCircle T → ℂ}
    (hf : ∀ t : ℝ, f (t : AddCircle T) =
      complexRealFracSeries α a₀ a b (2 * Real.pi / T) t) (n : ℤ) :
    fourierCoeff f n =
      complexFfsCoeff α a₀ a b n * Complex.exp (Complex.I * ((Real.pi : ℂ) * (α : ℂ) / 2)) := by
  let C : ℤ → ℂ := fun m ↦
    complexFfsCoeff α a₀ a b m * Complex.exp (Complex.I * ((Real.pi : ℂ) * (α : ℂ) / 2))
  have hsum_all : ∀ x : AddCircle T, HasSum (fun m : ℤ ↦ fourier m x • C m) (f x) := by
    intro x
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
    rw [hf t, ← complexFractionalFourierSeries_eq_complexRealSeries α a₀ ha hb]
    have hterm : (fun m : ℤ ↦ fourier m (t : AddCircle T) • C m) =
        (fun m : ℤ ↦ complexFfsCoeff α a₀ a b m * complexFracBasis α m (2 * Real.pi / T) t) := by
      ext m
      rw [smul_eq_mul, fourier_coe_apply, complexFracBasis_def, ← mul_assoc,
        mul_comm (Complex.exp _), mul_assoc, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    rw [hterm, complexFractionalFourierSeries]
    have hab : Summable (fun m : ℕ ↦ ‖a (m + 1)‖ + ‖b (m + 1)‖) :=
      ((summable_nat_add_iff 1).mpr ha).add ((summable_nat_add_iff 1).mpr hb)
    refine (Summable.of_add_one_of_neg_add_one ?_ ?_).hasSum
    · simpa only [Nat.cast_add, Nat.cast_one] using Summable.of_norm_bounded hab
        (norm_complexFfsCoeff_mul_basis_pos α a₀ a b (2 * Real.pi / T) t)
    · simpa only [Nat.cast_add, Nat.cast_one] using Summable.of_norm_bounded hab
        (norm_complexFfsCoeff_mul_basis_neg α a₀ a b (2 * Real.pi / T) t)
  have hnorm : Summable (fun m : ℤ ↦ ‖C m‖) := by
    have hab : Summable (fun m : ℕ ↦ ‖a (m + 1)‖ + ‖b (m + 1)‖) :=
      ((summable_nat_add_iff 1).mpr ha).add ((summable_nat_add_iff 1).mpr hb)
    refine Summable.of_add_one_of_neg_add_one ?_ ?_
    · refine Summable.of_norm_bounded hab fun m ↦ ?_
      rw [Real.norm_eq_abs, abs_norm]
      have h1 := norm_complexFfsCoeff_mul_basis_pos α a₀ a b (2 * Real.pi / T) 0 m
      have h2 : ‖C ((m : ℤ) + 1)‖ =
          ‖complexFfsCoeff α a₀ a b (m + 1 : ℕ) * complexFracBasis α (m + 1 : ℕ)
            (2 * Real.pi / T) 0‖ := by
        simp [C, complexFracBasis_def]
      rwa [h2]
    · refine Summable.of_norm_bounded hab fun m ↦ ?_
      rw [Real.norm_eq_abs, abs_norm]
      have h1 := norm_complexFfsCoeff_mul_basis_neg α a₀ a b (2 * Real.pi / T) 0 m
      have h2 : ‖C (-((m : ℤ) + 1))‖ =
          ‖complexFfsCoeff α a₀ a b (-(m + 1 : ℕ)) * complexFracBasis α (-(m + 1 : ℕ))
            (2 * Real.pi / T) 0‖ := by
        simp [C, complexFracBasis_def]
      rwa [h2]
  exact congrFun (fourierCoeff_eq_of_hasSum_of_summable_norm hsum_all hnorm) n

/-- Bridge to Mathlib's `AddCircle.fourierCoeff` for real fractional Fourier series. -/
theorem fourierCoeff_fractionalFourierSeries (α a₀ : ℝ) {a b : ℕ → ℝ}
    (ha : Summable (fun n ↦ |a n|)) (hb : Summable (fun n ↦ |b n|))
    {T : ℝ} [hT : Fact (0 < T)] {f : AddCircle T → ℂ}
    (hf : ∀ t : ℝ, f (t : AddCircle T) =
      (fractionalFourierSeries α a₀ a b (2 * Real.pi / T) t : ℂ)) (n : ℤ) :
    fourierCoeff f n =
      complexFfsCoeff α (a₀ : ℂ) (fun k ↦ (a k : ℂ)) (fun k ↦ (b k : ℂ)) n *
        Complex.exp (Complex.I * ((Real.pi : ℂ) * (α : ℂ) / 2)) := by
  have ha' : Summable (fun k ↦ ‖(a k : ℂ)‖) := by simpa [Complex.norm_real] using ha
  have hb' : Summable (fun k ↦ ‖(b k : ℂ)‖) := by simpa [Complex.norm_real] using hb
  refine fourierCoeff_complexRealFracSeries α (a₀ : ℂ) ha' hb' (fun t ↦ ?_) n
  rw [hf t, ← complexFractionalFourierSeries_eq_fractionalFourierSeries α a₀ ha hb,
    complexFractionalFourierSeries_eq_complexRealSeries α (a₀ : ℂ) ha' hb']

/-! ### Relations between Fractional Derivative, FS and FFS (Section 4, Eqs. (32)–(35)) -/

/-- Section 4, Eqs. (33)–(35): the normalized fractional-space series associated to classical
coefficients $(A_0, A_n, B_n)$ equals a classical Fourier series with rotated coefficients
$A'_0 = A_0 \cos(\pi\alpha/2)$, $A'_n = A_n \cos(\pi\alpha/2) + B_n \sin(\pi\alpha/2)$, and
$B'_n = B_n \cos(\pi\alpha/2) - A_n \sin(\pi\alpha/2)$. -/
theorem normalizedFracFourierSeries_eq_modified_classical (α A₀ : ℝ) {A B : ℕ → ℝ}
    (hA : Summable (fun n ↦ |A n|)) (hB : Summable (fun n ↦ |B n|)) (ω t : ℝ) :
    fractionalFourierSeries α (A₀ / 2) A B ω t =
      classicalFourierSeries (A₀ * Real.cos (Real.pi * α / 2))
        (ffsToClassicalA α A B) (ffsToClassicalB α A B) ω t := by
  rw [fractionalFourierSeries_eq_classicalFourierSeries α (A₀ / 2) hA hB ω t,
    ffsToClassicalA₀_def]
  have h0 : 2 * (A₀ / 2) * Real.cos (Real.pi * α / 2) = A₀ * Real.cos (Real.pi * α / 2) := by ring
  rw [h0]

private lemma fourierCoeff_classicalFourierSeries_zero (A₀ : ℝ) {A B : ℕ → ℝ}
    (hA : Summable (fun n ↦ |A n|)) (hB : Summable (fun n ↦ |B n|))
    {T : ℝ} [hT : Fact (0 < T)] {f : AddCircle T → ℂ}
    (hf : ∀ t : ℝ, f (t : AddCircle T) =
      (classicalFourierSeries A₀ A B (2 * Real.pi / T) t : ℂ)) :
    fourierCoeff f 0 = (A₀ / 2 : ℂ) := by
  have h2 : 2 * (A₀ / 2) = A₀ := by ring
  have hf' : ∀ t : ℝ, f (t : AddCircle T) =
      (fractionalFourierSeries 0 (A₀ / 2) A B (2 * Real.pi / T) t : ℂ) := by
    intro t
    rw [hf t, fractionalFourierSeries_zero, h2]
  rw [fourierCoeff_fractionalFourierSeries 0 (A₀ / 2) hA hB hf' 0, complexFfsCoeff_zero]
  simp

private lemma fourierCoeff_classicalFourierSeries_pos (A₀ : ℝ) {A B : ℕ → ℝ}
    (hA : Summable (fun n ↦ |A n|)) (hB : Summable (fun n ↦ |B n|))
    {T : ℝ} [hT : Fact (0 < T)] {f : AddCircle T → ℂ}
    (hf : ∀ t : ℝ, f (t : AddCircle T) =
      (classicalFourierSeries A₀ A B (2 * Real.pi / T) t : ℂ))
    {k : ℕ} (hk : 1 ≤ k) :
    fourierCoeff f (k : ℤ) = ((A k : ℂ) - Complex.I * (B k : ℂ)) / 2 := by
  have h2 : 2 * (A₀ / 2) = A₀ := by ring
  have hf' : ∀ t : ℝ, f (t : AddCircle T) =
      (fractionalFourierSeries 0 (A₀ / 2) A B (2 * Real.pi / T) t : ℂ) := by
    intro t
    rw [hf t, fractionalFourierSeries_zero, h2]
  rw [fourierCoeff_fractionalFourierSeries 0 (A₀ / 2) hA hB hf' (k : ℤ),
    complexFfsCoeff_pos 0 _ _ _ hk]
  simp

private lemma fourierCoeff_classicalFourierSeries_neg (A₀ : ℝ) {A B : ℕ → ℝ}
    (hA : Summable (fun n ↦ |A n|)) (hB : Summable (fun n ↦ |B n|))
    {T : ℝ} [hT : Fact (0 < T)] {f : AddCircle T → ℂ}
    (hf : ∀ t : ℝ, f (t : AddCircle T) =
      (classicalFourierSeries A₀ A B (2 * Real.pi / T) t : ℂ))
    {k : ℕ} (hk : 1 ≤ k) :
    fourierCoeff f (-(k : ℤ)) = ((A k : ℂ) + Complex.I * (B k : ℂ)) / 2 := by
  have h2 : 2 * (A₀ / 2) = A₀ := by ring
  have hf' : ∀ t : ℝ, f (t : AddCircle T) =
      (fractionalFourierSeries 0 (A₀ / 2) A B (2 * Real.pi / T) t : ℂ) := by
    intro t
    rw [hf t, fractionalFourierSeries_zero, h2]
  rw [fourierCoeff_fractionalFourierSeries 0 (A₀ / 2) hA hB hf' (-(k : ℤ)),
    complexFfsCoeff_neg 0 _ _ _ hk]
  simp

private lemma norm_fourier_coe (T : ℝ) (m : ℤ) (t : ℝ) :
    ‖fourier (T := T) m (t : AddCircle T)‖ = 1 := by
  rw [fourier_coe_apply]
  have harg : 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (t : ℂ) / (T : ℂ) =
      ↑(2 * Real.pi * (m : ℝ) * t / T) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

private lemma norm_periodicWeyl_classical_pos (α : ℝ) {T : ℝ} [hT : Fact (0 < T)]
    {A B : ℕ → ℝ} {f : AddCircle T → ℂ}
    (hfc : ∀ k : ℕ, 1 ≤ k →
      fourierCoeff f (k : ℤ) = ((A k : ℂ) - Complex.I * (B k : ℂ)) / 2)
    (t : ℝ) (n : ℕ) :
    ‖(periodicWeylMultiplier α T (n + 1 : ℕ) * fourierCoeff f (n + 1 : ℕ)) *
        fourier (n + 1 : ℕ) (t : AddCircle T)‖ ≤
      |((n + 1 : ℕ) * (2 * Real.pi / T)) ^ α * A (n + 1)| +
        |((n + 1 : ℕ) * (2 * Real.pi / T)) ^ α * B (n + 1)| := by
  have hn0 : ((n + 1 : ℕ) : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (Nat.succ_ne_zero n)
  have hpos : 0 < ((n + 1 : ℕ) : ℝ) * (2 * Real.pi / T) :=
    mul_pos (Nat.cast_pos.mpr (Nat.succ_pos n)) (div_pos (mul_pos two_pos Real.pi_pos) hT.out)
  rw [norm_mul, norm_mul, norm_fourier_coe, mul_one, periodicWeylMultiplier_def, ite_eq_right hn0,
    hfc (n + 1) (Nat.succ_pos n)]
  have hmult_norm :
      ‖(Complex.I * ((((n + 1 : ℕ) : ℤ) : ℂ) * (2 * (Real.pi : ℂ) / (T : ℂ)))) ^ (α : ℂ)‖ =
        ((n + 1 : ℕ) * (2 * Real.pi / T)) ^ α := by
    have hbase : Complex.I * ((((n + 1 : ℕ) : ℤ) : ℂ) * (2 * (Real.pi : ℂ) / (T : ℂ))) =
        Complex.I * (((n + 1 : ℕ) * (2 * Real.pi / T) : ℝ) : ℂ) := by
      push_cast; ring
    have heq := weylFracDerivExp_eq_i_cpow α hpos 0
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at heq
    rw [hbase, heq, weylFracDerivExp_def, ← Complex.ofReal_cpow hpos.le, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hpos α)]
    have harg : Complex.I * ((((n + 1 : ℕ) : ℝ) * (2 * Real.pi / T) : ℝ) * (0 : ℝ) +
        (Real.pi : ℂ) * (α : ℂ) / 2) = ↑(Real.pi * α / 2) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I, mul_one]
  rw [hmult_norm, norm_div, Complex.norm_ofNat]
  have habs_scale : ∀ x : ℝ,
      ((n + 1 : ℕ) * (2 * Real.pi / T)) ^ α * |x| =
        |((n + 1 : ℕ) * (2 * Real.pi / T)) ^ α * x| := by
    intro x
    rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hpos α)]
  calc ((n + 1 : ℕ) * (2 * Real.pi / T)) ^ α *
        (‖(A (n + 1) : ℂ) - Complex.I * (B (n + 1) : ℂ)‖ / 2)
      ≤ ((n + 1 : ℕ) * (2 * Real.pi / T)) ^ α *
          ((‖(A (n + 1) : ℂ)‖ + ‖Complex.I * (B (n + 1) : ℂ)‖) / 2) := by
        gcongr
        exact norm_sub_le _ _
    _ = (|((n + 1 : ℕ) * (2 * Real.pi / T)) ^ α * A (n + 1)| +
          |((n + 1 : ℕ) * (2 * Real.pi / T)) ^ α * B (n + 1)|) / 2 := by
        simp only [Complex.norm_real, norm_mul, Complex.norm_I, one_mul, Real.norm_eq_abs]
        rw [← habs_scale, ← habs_scale]
        ring
    _ ≤ |((n + 1 : ℕ) * (2 * Real.pi / T)) ^ α * A (n + 1)| +
          |((n + 1 : ℕ) * (2 * Real.pi / T)) ^ α * B (n + 1)| := by
        linarith [abs_nonneg (((n + 1 : ℕ) * (2 * Real.pi / T)) ^ α * A (n + 1)),
          abs_nonneg (((n + 1 : ℕ) * (2 * Real.pi / T)) ^ α * B (n + 1))]

private lemma norm_periodicWeyl_classical_neg (α : ℝ) {T : ℝ} [hT : Fact (0 < T)]
    {A B : ℕ → ℝ} {f : AddCircle T → ℂ}
    (hfc : ∀ k : ℕ, 1 ≤ k →
      fourierCoeff f (-(k : ℤ)) = ((A k : ℂ) + Complex.I * (B k : ℂ)) / 2)
    (t : ℝ) (n : ℕ) :
    ‖(periodicWeylMultiplier α T (-(n + 1 : ℕ)) * fourierCoeff f (-(n + 1 : ℕ))) *
        fourier (-(n + 1 : ℕ)) (t : AddCircle T)‖ ≤
      |((n + 1 : ℕ) * (2 * Real.pi / T)) ^ α * A (n + 1)| +
        |((n + 1 : ℕ) * (2 * Real.pi / T)) ^ α * B (n + 1)| := by
  have hn0 : -((n + 1 : ℕ) : ℤ) ≠ 0 :=
    neg_ne_zero.mpr (Int.natCast_ne_zero.mpr (Nat.succ_ne_zero n))
  have hpos : 0 < ((n + 1 : ℕ) : ℝ) * (2 * Real.pi / T) :=
    mul_pos (Nat.cast_pos.mpr (Nat.succ_pos n)) (div_pos (mul_pos two_pos Real.pi_pos) hT.out)
  rw [norm_mul, norm_mul, norm_fourier_coe, mul_one, periodicWeylMultiplier_def, ite_eq_right hn0,
    hfc (n + 1) (Nat.succ_pos n)]
  have hmult_norm :
      ‖(Complex.I * (((-(n + 1 : ℕ) : ℤ) : ℂ) * (2 * (Real.pi : ℂ) / (T : ℂ)))) ^ (α : ℂ)‖ =
        ((n + 1 : ℕ) * (2 * Real.pi / T)) ^ α := by
    have hbase : Complex.I * (((-(n + 1 : ℕ) : ℤ) : ℂ) * (2 * (Real.pi : ℂ) / (T : ℂ))) =
        -Complex.I * (((n + 1 : ℕ) * (2 * Real.pi / T) : ℝ) : ℂ) := by
      simp only [Int.cast_neg, Int.cast_natCast]; push_cast; ring
    have heq := weylFracDerivExp_neg_eq_neg_i_cpow α hpos 0
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, zero_sub] at heq
    rw [hbase, heq, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.rpow_pos_of_pos hpos α)]
    have harg : Complex.I * -((Real.pi : ℂ) * (α : ℂ) / 2) = ↑(-(Real.pi * α / 2)) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I, mul_one]
  rw [hmult_norm, norm_div, Complex.norm_ofNat]
  have habs_scale : ∀ x : ℝ,
      ((n + 1 : ℕ) * (2 * Real.pi / T)) ^ α * |x| =
        |((n + 1 : ℕ) * (2 * Real.pi / T)) ^ α * x| := by
    intro x
    rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hpos α)]
  calc ((n + 1 : ℕ) * (2 * Real.pi / T)) ^ α *
        (‖(A (n + 1) : ℂ) + Complex.I * (B (n + 1) : ℂ)‖ / 2)
      ≤ ((n + 1 : ℕ) * (2 * Real.pi / T)) ^ α *
          ((‖(A (n + 1) : ℂ)‖ + ‖Complex.I * (B (n + 1) : ℂ)‖) / 2) := by
        gcongr
        exact norm_add_le _ _
    _ = (|((n + 1 : ℕ) * (2 * Real.pi / T)) ^ α * A (n + 1)| +
          |((n + 1 : ℕ) * (2 * Real.pi / T)) ^ α * B (n + 1)|) / 2 := by
        simp only [Complex.norm_real, norm_mul, Complex.norm_I, one_mul, Real.norm_eq_abs]
        rw [← habs_scale, ← habs_scale]
        ring
    _ ≤ |((n + 1 : ℕ) * (2 * Real.pi / T)) ^ α * A (n + 1)| +
          |((n + 1 : ℕ) * (2 * Real.pi / T)) ^ α * B (n + 1)| := by
        linarith [abs_nonneg (((n + 1 : ℕ) * (2 * Real.pi / T)) ^ α * A (n + 1)),
          abs_nonneg (((n + 1 : ℕ) * (2 * Real.pi / T)) ^ α * B (n + 1))]

private lemma periodicWeyl_classical_pair_eq (α : ℝ) {T : ℝ} [hT : Fact (0 < T)]
    {A B : ℕ → ℝ} {f : AddCircle T → ℂ}
    (hfc_pos : ∀ k : ℕ, 1 ≤ k →
      fourierCoeff f (k : ℤ) = ((A k : ℂ) - Complex.I * (B k : ℂ)) / 2)
    (hfc_neg : ∀ k : ℕ, 1 ≤ k →
      fourierCoeff f (-(k : ℤ)) = ((A k : ℂ) + Complex.I * (B k : ℂ)) / 2)
    (t : ℝ) (n : ℕ) :
    (periodicWeylMultiplier α T ((n : ℤ) + 1) * fourierCoeff f ((n : ℤ) + 1)) *
        fourier ((n : ℤ) + 1) (t : AddCircle T) +
      (periodicWeylMultiplier α T (-((n : ℤ) + 1)) * fourierCoeff f (-((n : ℤ) + 1))) *
        fourier (-((n : ℤ) + 1)) (t : AddCircle T) =
    ((((n + 1 : ℕ) * (2 * Real.pi / T)) ^ α * ffsToClassicalA α A B (n + 1) *
        classicalBasisCos (n + 1) (2 * Real.pi / T) t : ℝ) : ℂ) +
      ((((n + 1 : ℕ) * (2 * Real.pi / T)) ^ α * ffsToClassicalB α A B (n + 1) *
        classicalBasisSin (n + 1) (2 * Real.pi / T) t : ℝ) : ℂ) := by
  let ω := 2 * Real.pi / T
  have h1 : ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) := by push_cast; ring
  have h2 : -((n : ℤ) + 1) = -((n + 1 : ℕ) : ℤ) := by push_cast; ring
  have hpos_mode :
      (periodicWeylMultiplier α T ((n : ℤ) + 1) * fourierCoeff f ((n : ℤ) + 1)) *
        fourier ((n : ℤ) + 1) (t : AddCircle T) =
      (((A (n + 1) : ℂ) - Complex.I * (B (n + 1) : ℂ)) / 2) *
        weylFracDerivExp α (((n + 1 : ℕ) : ℝ) * ω) t := by
    rw [h1, hfc_pos (n + 1) (Nat.succ_pos n), mul_comm (periodicWeylMultiplier _ _ _),
      mul_assoc, ← periodicWeylDeriv_fourier α ((n + 1 : ℕ) : ℤ),
      periodicWeylDeriv_fourier_pos α (Nat.succ_pos n) t]
  have hneg_mode :
      (periodicWeylMultiplier α T (-((n : ℤ) + 1)) * fourierCoeff f (-((n : ℤ) + 1))) *
        fourier (-((n : ℤ) + 1)) (t : AddCircle T) =
      (((A (n + 1) : ℂ) + Complex.I * (B (n + 1) : ℂ)) / 2) *
        ((((((n + 1 : ℕ) : ℝ) * ω) ^ α : ℝ) : ℂ) *
          Complex.exp (Complex.I *
            ((-((n + 1 : ℕ) : ℤ) : ℂ) * (ω : ℂ) * (t : ℂ) -
              (Real.pi : ℂ) * (α : ℂ) / 2))) := by
    rw [h2, hfc_neg (n + 1) (Nat.succ_pos n), mul_comm (periodicWeylMultiplier _ _ _),
      mul_assoc, ← periodicWeylDeriv_fourier α (-((n + 1 : ℕ) : ℤ)),
      periodicWeylDeriv_fourier_neg α (Nat.succ_pos n) t]
  rw [hpos_mode, hneg_mode, weylFracDerivExp_def]
  have hpos : 0 < ((n + 1 : ℕ) : ℝ) * ω :=
    mul_pos (Nat.cast_pos.mpr (Nat.succ_pos n)) (div_pos (mul_pos two_pos Real.pi_pos) hT.out)
  rw [← Complex.ofReal_cpow hpos.le, ffsToClassicalA_def, ffsToClassicalB_def,
    classicalBasisCos_apply, classicalBasisSin_apply]
  have harg1 : Complex.I * ((((n + 1 : ℕ) * ω : ℝ) : ℂ) * (t : ℂ) +
      (Real.pi : ℂ) * (α : ℂ) / 2) =
      ↑(((n + 1 : ℕ) : ℝ) * ω * t + Real.pi * α / 2) * Complex.I := by
    push_cast; ring
  have harg2 : Complex.I * ((-((n + 1 : ℕ) : ℤ) : ℂ) * (ω : ℂ) * (t : ℂ) -
      (Real.pi : ℂ) * (α : ℂ) / 2) =
      -(↑(((n + 1 : ℕ) : ℝ) * ω * t + Real.pi * α / 2) * Complex.I) := by
    simp only [Int.cast_natCast]; push_cast; ring
  rw [harg1, harg2, Complex.exp_mul_I, ← neg_mul, Complex.exp_mul_I, Complex.cos_neg,
    Complex.sin_neg, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hcomb :
      (((A (n + 1) : ℂ) - Complex.I * (B (n + 1) : ℂ)) / 2) *
        ((((((n + 1 : ℕ) : ℝ) * ω) ^ α : ℝ) : ℂ) *
          ((Real.cos (((n + 1 : ℕ) : ℝ) * ω * t + Real.pi * α / 2) : ℂ) +
            (Real.sin (((n + 1 : ℕ) : ℝ) * ω * t + Real.pi * α / 2) : ℂ) * Complex.I)) +
      (((A (n + 1) : ℂ) + Complex.I * (B (n + 1) : ℂ)) / 2) *
        ((((((n + 1 : ℕ) : ℝ) * ω) ^ α : ℝ) : ℂ) *
          ((Real.cos (((n + 1 : ℕ) : ℝ) * ω * t + Real.pi * α / 2) : ℂ) +
            -(Real.sin (((n + 1 : ℕ) : ℝ) * ω * t + Real.pi * α / 2) : ℂ) * Complex.I)) =
      ((((((n + 1 : ℕ) : ℝ) * ω) ^ α : ℝ) : ℂ) *
        ((A (n + 1) : ℂ) * (Real.cos (((n + 1 : ℕ) : ℝ) * ω * t + Real.pi * α / 2) : ℂ) +
          (B (n + 1) : ℂ) * (Real.sin (((n + 1 : ℕ) : ℝ) * ω * t + Real.pi * α / 2) : ℂ))) := by
    calc _ = (((((n + 1 : ℕ) : ℝ) * ω) ^ α : ℝ) : ℂ) *
              ((A (n + 1) : ℂ) * (Real.cos (((n + 1 : ℕ) : ℝ) * ω * t + Real.pi * α / 2) : ℂ) -
                (B (n + 1) : ℂ) * (Real.sin (((n + 1 : ℕ) : ℝ) * ω * t + Real.pi * α / 2) : ℂ) *
                  Complex.I ^ 2) := by ring
      _ = _ := by rw [Complex.I_sq]; ring
  rw [hcomb, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add, ← Complex.ofReal_mul,
    ← Complex.ofReal_add]
  congr 1
  rw [Real.cos_add, Real.sin_add]
  ring

private lemma tsum_periodicWeyl_classical_pair (α : ℝ) {T : ℝ} [hT : Fact (0 < T)]
    {A B : ℕ → ℝ}
    (hAα : Summable (fun n : ℕ ↦ |((n : ℝ) * (2 * Real.pi / T)) ^ α * A n|))
    (hBα : Summable (fun n : ℕ ↦ |((n : ℝ) * (2 * Real.pi / T)) ^ α * B n|))
    {f : AddCircle T → ℂ}
    (hfc_pos : ∀ k : ℕ, 1 ≤ k →
      fourierCoeff f (k : ℤ) = ((A k : ℂ) - Complex.I * (B k : ℂ)) / 2)
    (hfc_neg : ∀ k : ℕ, 1 ≤ k →
      fourierCoeff f (-(k : ℤ)) = ((A k : ℂ) + Complex.I * (B k : ℂ)) / 2)
    (t : ℝ) :
    (∑' n : ℕ,
      ((periodicWeylMultiplier α T ((n : ℤ) + 1) * fourierCoeff f ((n : ℤ) + 1)) *
          fourier ((n : ℤ) + 1) (t : AddCircle T) +
        (periodicWeylMultiplier α T (-((n : ℤ) + 1)) * fourierCoeff f (-((n : ℤ) + 1))) *
          fourier (-((n : ℤ) + 1)) (t : AddCircle T))) =
      (((∑' n : ℕ, ((n + 1 : ℕ) * (2 * Real.pi / T)) ^ α * ffsToClassicalA α A B (n + 1) *
          classicalBasisCos (n + 1) (2 * Real.pi / T) t) +
        (∑' n : ℕ, ((n + 1 : ℕ) * (2 * Real.pi / T)) ^ α * ffsToClassicalB α A B (n + 1) *
          classicalBasisSin (n + 1) (2 * Real.pi / T) t) : ℝ) : ℂ) := by
  have hab : Summable (fun n : ℕ ↦
      |((n + 1 : ℕ) * (2 * Real.pi / T)) ^ α * A (n + 1)| +
        |((n + 1 : ℕ) * (2 * Real.pi / T)) ^ α * B (n + 1)|) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      ((summable_nat_add_iff 1).mpr hAα).add ((summable_nat_add_iff 1).mpr hBα)
  have hsc : Summable (fun n : ℕ ↦
      ((n + 1 : ℕ) * (2 * Real.pi / T)) ^ α * ffsToClassicalA α A B (n + 1) *
        classicalBasisCos (n + 1) (2 * Real.pi / T) t) := by
    refine Summable.of_norm_bounded hab fun n ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, classicalBasisCos_apply, ffsToClassicalA_def]
    have h1 : |((n + 1 : ℕ) * (2 * Real.pi / T)) ^ α *
        (A (n + 1) * Real.cos (Real.pi * α / 2) + B (n + 1) * Real.sin (Real.pi * α / 2))| ≤
        |((n + 1 : ℕ) * (2 * Real.pi / T)) ^ α * A (n + 1)| +
          |((n + 1 : ℕ) * (2 * Real.pi / T)) ^ α * B (n + 1)| := by
      have hrew : ((n + 1 : ℕ) * (2 * Real.pi / T)) ^ α *
          (A (n + 1) * Real.cos (Real.pi * α / 2) + B (n + 1) * Real.sin (Real.pi * α / 2)) =
          (((n + 1 : ℕ) * (2 * Real.pi / T)) ^ α * A (n + 1)) * Real.cos (Real.pi * α / 2) +
            (((n + 1 : ℕ) * (2 * Real.pi / T)) ^ α * B (n + 1)) * Real.sin (Real.pi * α / 2) := by
        ring
      rw [hrew]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_mul, abs_mul]
      exact add_le_add
        (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (Real.abs_cos_le_one _))
        (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (Real.abs_sin_le_one _))
    exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans h1
  have hss : Summable (fun n : ℕ ↦
      ((n + 1 : ℕ) * (2 * Real.pi / T)) ^ α * ffsToClassicalB α A B (n + 1) *
        classicalBasisSin (n + 1) (2 * Real.pi / T) t) := by
    refine Summable.of_norm_bounded hab fun n ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, classicalBasisSin_apply, ffsToClassicalB_def]
    have h1 : |((n + 1 : ℕ) * (2 * Real.pi / T)) ^ α *
        (B (n + 1) * Real.cos (Real.pi * α / 2) - A (n + 1) * Real.sin (Real.pi * α / 2))| ≤
        |((n + 1 : ℕ) * (2 * Real.pi / T)) ^ α * A (n + 1)| +
          |((n + 1 : ℕ) * (2 * Real.pi / T)) ^ α * B (n + 1)| := by
      have hrew : ((n + 1 : ℕ) * (2 * Real.pi / T)) ^ α *
          (B (n + 1) * Real.cos (Real.pi * α / 2) - A (n + 1) * Real.sin (Real.pi * α / 2)) =
          (((n + 1 : ℕ) * (2 * Real.pi / T)) ^ α * B (n + 1)) * Real.cos (Real.pi * α / 2) -
            (((n + 1 : ℕ) * (2 * Real.pi / T)) ^ α * A (n + 1)) * Real.sin (Real.pi * α / 2) := by
        ring
      rw [hrew]
      refine (abs_sub _ _).trans (le_trans ?_ (add_comm _ _).le)
      rw [abs_mul, abs_mul, abs_mul, abs_mul]
      exact add_le_add
        (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (Real.abs_cos_le_one _))
        (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (Real.abs_sin_le_one _))
    exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans h1
  have hterm_eq : (fun n : ℕ ↦
      (periodicWeylMultiplier α T ((n : ℤ) + 1) * fourierCoeff f ((n : ℤ) + 1)) *
          fourier ((n : ℤ) + 1) (t : AddCircle T) +
        (periodicWeylMultiplier α T (-((n : ℤ) + 1)) * fourierCoeff f (-((n : ℤ) + 1))) *
          fourier (-((n : ℤ) + 1)) (t : AddCircle T)) =
      (fun n : ℕ ↦
        ((((n + 1 : ℕ) * (2 * Real.pi / T)) ^ α * ffsToClassicalA α A B (n + 1) *
            classicalBasisCos (n + 1) (2 * Real.pi / T) t : ℝ) : ℂ) +
          ((((n + 1 : ℕ) * (2 * Real.pi / T)) ^ α * ffsToClassicalB α A B (n + 1) *
            classicalBasisSin (n + 1) (2 * Real.pi / T) t : ℝ) : ℂ)) :=
    funext (periodicWeyl_classical_pair_eq α hfc_pos hfc_neg t)
  rw [hterm_eq,
    Summable.tsum_add (Complex.summable_ofReal.mpr hsc) (Complex.summable_ofReal.mpr hss),
    Complex.ofReal_add, Complex.ofReal_tsum, Complex.ofReal_tsum]

private lemma summable_periodicWeyl_classical_branches (α : ℝ) {T : ℝ} [hT : Fact (0 < T)]
    {A B : ℕ → ℝ}
    (hAα : Summable (fun n : ℕ ↦ |((n : ℝ) * (2 * Real.pi / T)) ^ α * A n|))
    (hBα : Summable (fun n : ℕ ↦ |((n : ℝ) * (2 * Real.pi / T)) ^ α * B n|))
    {f : AddCircle T → ℂ}
    (hfc_pos : ∀ k : ℕ, 1 ≤ k →
      fourierCoeff f (k : ℤ) = ((A k : ℂ) - Complex.I * (B k : ℂ)) / 2)
    (hfc_neg : ∀ k : ℕ, 1 ≤ k →
      fourierCoeff f (-(k : ℤ)) = ((A k : ℂ) + Complex.I * (B k : ℂ)) / 2)
    (t : ℝ) :
    Summable (fun n : ℕ ↦
      (periodicWeylMultiplier α T ((n : ℤ) + 1) * fourierCoeff f ((n : ℤ) + 1)) *
        fourier ((n : ℤ) + 1) (t : AddCircle T)) ∧
    Summable (fun n : ℕ ↦
      (periodicWeylMultiplier α T (-((n : ℤ) + 1)) * fourierCoeff f (-((n : ℤ) + 1))) *
        fourier (-((n : ℤ) + 1)) (t : AddCircle T)) := by
  have hab : Summable (fun n : ℕ ↦
      |((n + 1 : ℕ) * (2 * Real.pi / T)) ^ α * A (n + 1)| +
        |((n + 1 : ℕ) * (2 * Real.pi / T)) ^ α * B (n + 1)|) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      ((summable_nat_add_iff 1).mpr hAα).add ((summable_nat_add_iff 1).mpr hBα)
  refine ⟨?_, ?_⟩
  · simpa only [Nat.cast_add, Nat.cast_one] using
      Summable.of_norm_bounded hab (norm_periodicWeyl_classical_pos α hfc_pos t)
  · simpa only [Nat.cast_add, Nat.cast_one] using
      Summable.of_norm_bounded hab (norm_periodicWeyl_classical_neg α hfc_neg t)

/-- Section 4, Eqs. (32) and (34)–(35) with exact $(n\omega)^\alpha$ scaling and full $A_0 / 2$
mode: for any $T$-periodic function $f : \mathrm{AddCircle}\ T \to \mathbb{C}$ agreeing with
the classical Fourier series of $(A_0, A_n, B_n)$ ($\omega = 2\pi / T$), its periodic Weyl
fractional derivative `periodicWeylDeriv α f` equals the classical Fourier series with constant
term `(if α = 0 then A₀ else 0) / 2` and rotated frequency-scaled coefficients
$\tilde{A}_n = (n\omega)^\alpha (A_n \cos(\pi\alpha/2) + B_n \sin(\pi\alpha/2))$ and
$\tilde{B}_n = (n\omega)^\alpha (B_n \cos(\pi\alpha/2) - A_n \sin(\pi\alpha/2))$. -/
theorem periodicWeylDeriv_classicalFourierSeries_eq_classical (α A₀ : ℝ) {A B : ℕ → ℝ}
    (hA0 : Summable (fun n ↦ |A n|)) (hB0 : Summable (fun n ↦ |B n|))
    {T : ℝ} [hT : Fact (0 < T)]
    (hAα : Summable (fun n : ℕ ↦ |((n : ℝ) * (2 * Real.pi / T)) ^ α * A n|))
    (hBα : Summable (fun n : ℕ ↦ |((n : ℝ) * (2 * Real.pi / T)) ^ α * B n|))
    {f : AddCircle T → ℂ}
    (hf : ∀ t : ℝ, f (t : AddCircle T) =
      (classicalFourierSeries A₀ A B (2 * Real.pi / T) t : ℂ)) (t : ℝ) :
    periodicWeylDeriv α f (t : AddCircle T) =
      (classicalFourierSeries (if α = 0 then A₀ else 0)
        (fun n : ℕ ↦ ((n : ℝ) * (2 * Real.pi / T)) ^ α * ffsToClassicalA α A B n)
        (fun n : ℕ ↦ ((n : ℝ) * (2 * Real.pi / T)) ^ α * ffsToClassicalB α A B n)
        (2 * Real.pi / T) t : ℂ) := by
  have hfc0 := fourierCoeff_classicalFourierSeries_zero A₀ hA0 hB0 hf
  have hfc_pos : ∀ k : ℕ, 1 ≤ k →
      fourierCoeff f (k : ℤ) = ((A k : ℂ) - Complex.I * (B k : ℂ)) / 2 :=
    fun k hk ↦ fourierCoeff_classicalFourierSeries_pos A₀ hA0 hB0 hf hk
  have hfc_neg : ∀ k : ℕ, 1 ≤ k →
      fourierCoeff f (-(k : ℤ)) = ((A k : ℂ) + Complex.I * (B k : ℂ)) / 2 :=
    fun k hk ↦ fourierCoeff_classicalFourierSeries_neg A₀ hA0 hB0 hf hk
  obtain ⟨hf_pos, hf_neg⟩ :=
    summable_periodicWeyl_classical_branches α hAα hBα hfc_pos hfc_neg t
  have hsplit := tsum_of_add_one_of_neg_add_one
    (f := fun k : ℤ ↦
      (periodicWeylMultiplier α T k * fourierCoeff f k) * fourier k (t : AddCircle T))
    hf_pos hf_neg
  rw [periodicWeylDeriv_def, hsplit, add_right_comm,
    add_comm _ ((periodicWeylMultiplier α T 0 * fourierCoeff f 0) * fourier 0 (t : AddCircle T)),
    ← hf_pos.tsum_add hf_neg]
  have hzero : (periodicWeylMultiplier α T 0 * fourierCoeff f 0) * fourier 0 (t : AddCircle T) =
      (((if α = 0 then A₀ else 0) / 2 : ℝ) : ℂ) := by
    rw [hfc0]
    by_cases hα : α = 0
    · subst hα
      simp [periodicWeylMultiplier_def]
    · simp [periodicWeylMultiplier_def, hα]
  rw [hzero, tsum_periodicWeyl_classical_pair α hAα hBα hfc_pos hfc_neg t,
    ← Complex.ofReal_add, classicalFourierSeries_def, ← add_assoc]

/-- At $\alpha = 0$, `periodicWeylDeriv 0 f (t : AddCircle T) = f (t : AddCircle T)` recovers the
full classical Fourier series including the $A_0 / 2$ constant term. -/
theorem periodicWeylDeriv_classicalFourierSeries_zero (A₀ : ℝ) {A B : ℕ → ℝ}
    (hA0 : Summable (fun n ↦ |A n|)) (hB0 : Summable (fun n ↦ |B n|))
    {T : ℝ} [hT : Fact (0 < T)] {f : AddCircle T → ℂ}
    (hf : ∀ t : ℝ, f (t : AddCircle T) =
      (classicalFourierSeries A₀ A B (2 * Real.pi / T) t : ℂ)) (t : ℝ) :
    periodicWeylDeriv 0 f (t : AddCircle T) =
      (classicalFourierSeries A₀ A B (2 * Real.pi / T) t : ℂ) := by
  have hAα : Summable (fun n : ℕ ↦ |((n : ℝ) * (2 * Real.pi / T)) ^ (0 : ℝ) * A n|) := by
    simpa using hA0
  have hBα : Summable (fun n : ℕ ↦ |((n : ℝ) * (2 * Real.pi / T)) ^ (0 : ℝ) * B n|) := by
    simpa using hB0
  rw [periodicWeylDeriv_classicalFourierSeries_eq_classical 0 A₀ hA0 hB0 hAα hBα hf t]
  simp [ffsToClassicalA_def, ffsToClassicalB_def]

/-- At $\alpha = 1$, `periodicWeylDeriv 1 f` annihilates $A_0 / 2$ and reproduces the classical
term-by-term derivative series
$\sum_{n=1}^\infty (n\omega B_n \cos(n\omega t) - n\omega A_n \sin(n\omega t))$. -/
theorem periodicWeylDeriv_classicalFourierSeries_one (A₀ : ℝ) {A B : ℕ → ℝ}
    (hA0 : Summable (fun n ↦ |A n|)) (hB0 : Summable (fun n ↦ |B n|))
    {T : ℝ} [hT : Fact (0 < T)]
    (hA1 : Summable (fun n : ℕ ↦ |((n : ℝ) * (2 * Real.pi / T)) ^ (1 : ℝ) * A n|))
    (hB1 : Summable (fun n : ℕ ↦ |((n : ℝ) * (2 * Real.pi / T)) ^ (1 : ℝ) * B n|))
    {f : AddCircle T → ℂ}
    (hf : ∀ t : ℝ, f (t : AddCircle T) =
      (classicalFourierSeries A₀ A B (2 * Real.pi / T) t : ℂ)) (t : ℝ) :
    periodicWeylDeriv 1 f (t : AddCircle T) =
      (((∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * (2 * Real.pi / T) * B (n + 1) *
          classicalBasisCos (n + 1) (2 * Real.pi / T) t) +
        (∑' n : ℕ, -(((n + 1 : ℕ) : ℝ) * (2 * Real.pi / T) * A (n + 1)) *
          classicalBasisSin (n + 1) (2 * Real.pi / T) t) : ℝ) : ℂ) := by
  rw [periodicWeylDeriv_classicalFourierSeries_eq_classical 1 A₀ hA0 hB0 hA1 hB1 hf t,
    classicalFourierSeries_def]
  simp only [one_ne_zero, ↓reduceIte, zero_div, zero_add]
  have hpi2 : Real.pi * (1 : ℝ) / 2 = Real.pi / 2 := by ring
  congr 2
  · congr 1
    ext n
    rw [ffsToClassicalA_def, hpi2, Real.cos_pi_div_two, Real.sin_pi_div_two, Real.rpow_one]
    ring
  · congr 1
    ext n
    rw [ffsToClassicalB_def, hpi2, Real.cos_pi_div_two, Real.sin_pi_div_two, Real.rpow_one]
    ring

/-! ### Non-Vacuity Check and Source-Errata Counterexamples -/

/-- Joint non-vacuity sanity check: on a concrete non-degenerate two-harmonic trigonometric
polynomial ($a_0 = 3$, $a_1 = 2$, $b_1 = -1$, $a_2 = 1/2$, $b_2 = 3/4$, $\alpha = 1/3$,
$T = 2\pi$), the hypotheses of Theorems 1 and 2 hold simultaneously and the real, classical,
complex, and integral representations agree. -/
theorem nonvacuity_ffs_example (t : ℝ) :
    let a : ℕ → ℝ := fun n ↦ if n = 1 then 2 else if n = 2 then 1 / 2 else 0
    let b : ℕ → ℝ := fun n ↦ if n = 1 then -1 else if n = 2 then 3 / 4 else 0
    Summable (fun n ↦ |a n|) ∧
    Summable (fun n ↦ |b n|) ∧
    complexFractionalFourierSeries (1 / 3)
        (complexFfsCoeff (1 / 3) (3 : ℂ) (fun n ↦ (a n : ℂ)) (fun n ↦ (b n : ℂ)))
        (2 * Real.pi / (2 * Real.pi)) t =
      (fractionalFourierSeries (1 / 3) 3 a b (2 * Real.pi / (2 * Real.pi)) t : ℂ) ∧
    (1 / (2 * Real.pi)) * ∫ s in (-(2 * Real.pi) / 2)..((2 * Real.pi) / 2),
        fractionalFourierSeries (1 / 3) 3 a b (2 * Real.pi / (2 * Real.pi)) s =
      3 * Real.cos (Real.pi * (1 / 3) / 2) := by
  intro a b
  have ha_supp : (Function.support fun n ↦ |a n|) ⊆ ({1, 2} : Finset ℕ) := by
    intro n hn
    simp only [Function.mem_support, ne_eq, abs_eq_zero, a] at hn
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
    by_cases h1 : n = 1
    · exact Or.inl h1
    · by_cases h2 : n = 2
      · exact Or.inr h2
      · exfalso; apply hn; simp [h1, h2]
  have hb_supp : (Function.support fun n ↦ |b n|) ⊆ ({1, 2} : Finset ℕ) := by
    intro n hn
    simp only [Function.mem_support, ne_eq, abs_eq_zero, b] at hn
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
    by_cases h1 : n = 1
    · exact Or.inl h1
    · by_cases h2 : n = 2
      · exact Or.inr h2
      · exfalso; apply hn; simp [h1, h2]
  have ha : Summable (fun n ↦ |a n|) := summable_of_ne_finset_zero fun n hn ↦ by
    by_contra hne
    exact hn (Finset.mem_coe.mp (ha_supp hne))
  have hb : Summable (fun n ↦ |b n|) := summable_of_ne_finset_zero fun n hn ↦ by
    by_contra hne
    exact hn (Finset.mem_coe.mp (hb_supp hne))
  have hT : (0 : ℝ) < 2 * Real.pi := mul_pos two_pos Real.pi_pos
  exact ⟨ha, hb,
    complexFractionalFourierSeries_eq_fractionalFourierSeries (1 / 3) 3 ha hb _ t,
    integral_fractionalFourierSeries_eq (1 / 3) 3 ha hb hT⟩

/-- Counterexample to Lemma 1, Eq. (5) (`FFD.tex:166`) & Section 4, Eq. (33) (`FFD.tex:352–353`):
for $\alpha = 1/3$ and $T = 2\pi$, the periodic Weyl derivative of the constant function $1$ is
$0 \neq \cos(\pi/6)$. -/
theorem erratum_lemma1_const_one_counterexample :
    let _ : Fact (0 < 2 * Real.pi) := ⟨mul_pos two_pos Real.pi_pos⟩
    periodicWeylDeriv (1 / 3) (fun _ : AddCircle (2 * Real.pi) ↦ (1 : ℂ))
        (0 : AddCircle (2 * Real.pi)) ≠
      (Real.cos (Real.pi * (1 / 3) / 2) : ℂ) := by
  intro inst
  rw [periodicWeylDeriv_const_one_of_ne_zero (by norm_num : (1 / 3 : ℝ) ≠ 0)]
  intro heq
  have hre := congrArg Complex.re heq.symm
  simp only [Complex.ofReal_re, Complex.zero_re] at hre
  have hpos : 0 < Real.cos (Real.pi * (1 / 3) / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  linarith

/-- Counterexample to Theorem 1, Eq. (15) first sub-equation (`FFD.tex:230`): for $T = 2\pi$,
$\alpha = 0$, $a_0 = 1$, and $a = b = 0$, $f(t; 0) = 1$, so
$\frac{2}{T}\int_{-T/2}^{T/2} f(t; 0)\,dt = 2 \neq 1 = a_0 \cos(\pi \cdot 0 / 2)$, showing that
Eq. (15a) is missing a factor of $1/2$. -/
theorem erratum_eq15a_counterexample :
    let T := 2 * Real.pi
    let α := (0 : ℝ)
    let a₀ := (1 : ℝ)
    let a : ℕ → ℝ := fun _ ↦ 0
    let b : ℕ → ℝ := fun _ ↦ 0
    (2 / T) * ∫ t in (-T / 2)..(T / 2),
        fractionalFourierSeries α a₀ a b (2 * Real.pi / T) t ≠
      a₀ * Real.cos (Real.pi * α / 2) := by
  intro T α a₀ a b
  have hT : 0 < T := mul_pos two_pos Real.pi_pos
  have ha : Summable (fun n ↦ |a n|) := by simp [a]
  have hb : Summable (fun n ↦ |b n|) := by simp [b]
  rw [two_div_period_integral_fractionalFourierSeries_eq α a₀ ha hb hT, ffsToClassicalA₀_def]
  simp [α, a₀]

/-- Counterexample to Lemma 2, Eq. (21) (`FFD.tex:285–289`) for negative mode $n = -1 < 0$:
with $\alpha = 1/2$, $T = 2\pi$ ($\omega = 1$), and $t = 0$, the periodic Weyl fractional derivative
$D^{1/2}(e_{-1})(0) = e^{-i\pi/4}$ differs from $\phi_{-1}^{1/2}(0) = e^{i\pi/4}$. -/
theorem erratum_lemma2_neg_index_counterexample :
    let _ : Fact (0 < 2 * Real.pi) := ⟨mul_pos two_pos Real.pi_pos⟩
    periodicWeylDeriv (1 / 2) (fourier (-1 : ℤ)) (0 : AddCircle (2 * Real.pi)) ≠
      complexFracBasis (1 / 2) (-1) 1 0 := by
  intro inst
  have hneg : (-1 : ℤ) = -((1 : ℕ) : ℤ) := rfl
  change periodicWeylDeriv (1 / 2) (fourier (-1 : ℤ)) ((0 : ℝ) : AddCircle (2 * Real.pi)) ≠
    complexFracBasis (1 / 2) (-1) 1 0
  rw [hneg, periodicWeylDeriv_fourier_neg (1 / 2) le_rfl 0, complexFracBasis_def]
  have hw : (2 * Real.pi / (2 * Real.pi)) = 1 :=
    div_self (mul_pos two_pos Real.pi_pos).ne'
  simp only [Nat.cast_one, one_mul, hw, Real.one_rpow, Complex.ofReal_one, Int.cast_neg,
    Int.cast_one, Complex.ofReal_zero, mul_zero, zero_sub, zero_add]
  have harg1 : Complex.I * -((Real.pi : ℂ) * ((1 / 2 : ℝ) : ℂ) / 2) =
      ↑(-(Real.pi / 4)) * Complex.I := by
    push_cast; ring
  have harg2 : Complex.I * ((Real.pi : ℂ) * ((1 / 2 : ℝ) : ℂ) / 2) =
      ↑(Real.pi / 4) * Complex.I := by
    push_cast; ring
  rw [harg1, harg2, Complex.exp_mul_I, Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg,
    Complex.sin_neg]
  intro heq
  have him := congrArg Complex.im heq
  simp only [Complex.add_im, Complex.cos_ofReal_im, Complex.mul_im, Complex.sin_ofReal_re,
    Complex.I_im, Complex.sin_ofReal_im, Complex.I_re, mul_one, mul_zero, add_zero,
    Complex.neg_re, Complex.neg_im, neg_zero] at him
  have hpos : 0 < Real.sin (Real.pi / 4) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  linarith

/-- Counterexample to Theorem 2, Eq. (29c) (`FFD.tex:324`): with $\alpha = 1/2$, $a_0 = 0$,
$a_1 = 1$, $b_1 = 0$, evaluating the printed formula $\frac{1}{2}(a_{-n} + i b_{-n})e^{-i\pi\alpha}$
at $n = -1 \le -1$ gives $\frac{1}{2}e^{-i\pi/2} = -i/2 \neq 1/2 = c_1^\alpha = c_{-(-1)}^\alpha$,
showing that the left-hand subscript in Eq. (29c) should be $c_n^\alpha$ rather than
$c_{-n}^\alpha$. -/
theorem erratum_eq29c_index_counterexample :
    let α := (1 / 2 : ℝ)
    let a₀ := (0 : ℂ)
    let a : ℕ → ℂ := fun n ↦ if n = 1 then 1 else 0
    let b : ℕ → ℂ := fun _ ↦ 0
    let n := (-1 : ℤ)
    complexFfsCoeff α a₀ a b (-n) ≠
      (a n.natAbs + Complex.I * b n.natAbs) / 2 * Complex.exp (-Complex.I * (Real.pi * α)) := by
  intro α a₀ a b n
  have hneg : -n = (1 : ℕ) := rfl
  rw [hneg, complexFfsCoeff_pos α a₀ a b le_rfl]
  simp only [a, b, n, Int.natAbs_neg, Int.natAbs_one, ↓reduceIte, mul_zero, sub_zero, add_zero, α]
  have harg : -Complex.I * ((Real.pi : ℂ) * ((1 / 2 : ℝ) : ℂ)) =
      -((Real.pi : ℂ) / 2) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
    Complex.cos_pi_div_two, Complex.sin_pi_div_two]
  intro heq
  have him := congrArg Complex.im heq
  simp at him

/-- Counterexample to Section 4, Eq. (33) (`FFD.tex:352`): for $\alpha = 1$, $\omega = 2$, and
$f(t) = \cos(2t)$ ($A_1 = 1$), the Weyl derivative $D^1\{\cos(2t)\} = -2\sin(2t)$ differs at
$t = \pi/4$ from the unscaled fractional basis function $\cos(2t + \pi/2) = -\sin(2t)$
($-2 \neq -1$). -/
theorem erratum_eq33_scaling_counterexample :
    weylFracDerivCos 1 2 (Real.pi / 4) ≠ fracBasisCos 1 1 2 (Real.pi / 4) := by
  rw [weylFracDerivCos_def, fracBasisCos_apply, Real.rpow_one]
  have harg1 : (2 : ℝ) * (Real.pi / 4) + Real.pi * 1 / 2 = Real.pi := by ring
  have harg2 : ((1 : ℕ) : ℝ) * 2 * (Real.pi / 4) + Real.pi * 1 / 2 = Real.pi := by ring
  rw [harg1, harg2, Real.cos_pi]
  norm_num

end Papers.arxiv_2212_00049

end
