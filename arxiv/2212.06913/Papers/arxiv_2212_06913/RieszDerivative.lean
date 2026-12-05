module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Manfred Marvin Marchione and Enzo Orsingher, "Pseudoprocesses related to higher-order equations
of vibrations of rods", arXiv:2212.06913 (v1), https://arxiv.org/abs/2212.06913. Original paper
copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Analysis.FractionalCalculus.WeylFourier

/-!
# One-Dimensional Riesz Fractional Derivative via Weyl Differintegrals

Formalizes the one-dimensional Riesz fractional derivative $\partial^\alpha / \partial |x|^\alpha$
for non-integer orders $\alpha \in (m - 1, m)$ ($m \ge 1$) via its explicit two-sided
Weyl–Riemann–Liouville representation, proves its bridge to whole-line Weyl differintegrals, and
establishes the $L^1(\mathbb{R})$ Fourier multiplier identity
$\widehat{\partial^\alpha f / \partial |x|^\alpha}(\gamma) = -|\gamma|^\alpha \widehat{f}(\gamma)$.

## Main declarations

- `Papers.arxiv_2212_06913.cos_pi_mul_div_two_ne_zero_of_mem_Ioo_nat`,
  `Papers.arxiv_2212_06913.gamma_sub_pos_of_lt_nat`: automatic nonvanishing of
  $\cos(\pi \alpha / 2)$ and positivity of $\Gamma(m - \alpha)$ for $\alpha \in (m - 1, m)$.
- `Papers.arxiv_2212_06913.rieszWeylDeriv`, `Papers.arxiv_2212_06913.rieszWeylDeriv_def`,
  `Papers.arxiv_2212_06913.rieszWeylDerivReal`,
  `Papers.arxiv_2212_06913.rieszWeylDerivReal_def`,
  `Papers.arxiv_2212_06913.ofReal_rieszWeylDerivReal`: complex- and real-valued two-sided Weyl
  representations of the Riesz fractional derivative of order $\alpha \in (m - 1, m)$, with
  translation, scaling, reflection, and coercion bridge.
- `Papers.arxiv_2212_06913.rieszWeylDeriv_eq_weylComplexDifferintegral`,
  `Papers.arxiv_2212_06913.angularFourierPos_rieszWeylDeriv_of_integrable`,
  `Papers.arxiv_2212_06913.angularFourier_rieszWeylDeriv_of_integrable`: decomposition into left
  and reflected whole-line Weyl differintegrals and the $L^1$/$C^m$ Fourier multiplier theorem.

## Source correspondence

* `MarchioneOrsingherManuscript.tex` (`arXiv:2212.06913v1`,
  compiled text before `\end{document}`):
  - Section 3, Fourier characterization of the Riesz derivative (unnumbered display):
    `angularFourierPos_rieszWeylDeriv_of_integrable`,
    `angularFourier_rieszWeylDeriv_of_integrable`.
  - Section 3, explicit two-sided representation for $m - 1 < \alpha < m$:
    `rieszWeylDeriv`, `rieszWeylDerivReal`, `ofReal_rieszWeylDerivReal`,
    `rieszWeylDeriv_eq_weylComplexDifferintegral`.

## Formalization Notes

None.
-/

@[expose] public section

open Complex Filter FourierTransform MeasureTheory Set
open scoped ContDiff Real Topology

namespace Papers.arxiv_2212_06913

/-! ### Real Nonvanishing Lemmas for $\alpha \in (m - 1, m)$ -/

/-- For consecutive integers $m - 1 < \alpha < m$ with $m \in \mathbb{N}$, $\alpha$ cannot be an
odd integer, so $\cos(\pi \alpha / 2) \ne 0$. -/
theorem cos_pi_mul_div_two_ne_zero_of_mem_Ioo_nat {m : ℕ} {α : ℝ}
    (hlo : (m : ℝ) - 1 < α) (hhi : α < (m : ℝ)) :
    Real.cos (Real.pi * α / 2) ≠ 0 := by
  rw [ne_eq, Real.cos_eq_zero_iff]
  rintro ⟨k, hk⟩
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hα : α = 2 * (k : ℝ) + 1 := by
    have hmul : Real.pi * α = Real.pi * (2 * (k : ℝ) + 1) := by linarith
    exact mul_left_cancel₀ hpi hmul
  have hlt1 : (m : ℤ) - 1 < 2 * k + 1 := by exact_mod_cast hα ▸ hlo
  have hlt2 : 2 * k + 1 < (m : ℤ) := by exact_mod_cast hα ▸ hhi
  omega

/-- Positivity of $\Gamma(m - \alpha)$ whenever $\alpha < m$. -/
theorem gamma_sub_pos_of_lt_nat {m : ℕ} {α : ℝ} (hhi : α < (m : ℝ)) :
    0 < Real.Gamma ((m : ℝ) - α) :=
  Real.Gamma_pos_of_pos (sub_pos.mpr hhi)

/-! ### Explicit Two-Sided Weyl Representation of the 1D Riesz Derivative -/

/-- Complex-valued two-sided Weyl–Riemann–Liouville representation of the one-dimensional Riesz
fractional derivative of order $\alpha$ with integer ceiling $m \in \mathbb{N}$ ($m - 1 < \alpha
< m$):
$$-(2 \Gamma(m - \alpha) \cos(\pi \alpha / 2))^{-1} \frac{\mathrm{d}^m}{\mathrm{d}x^m}
\left[\int_{-\infty}^x (x - z)^{-\alpha + m - 1} f(z)\,\mathrm{d}z +
(-1)^m \int_x^\infty (z - x)^{-\alpha + m - 1} f(z)\,\mathrm{d}z\right].$$ -/
noncomputable def rieszWeylDeriv (m : ℕ) (α : ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  -(2 * Complex.Gamma ((m : ℂ) - (α : ℂ)) * Complex.cos (Real.pi * (α : ℂ) / 2))⁻¹ *
    iteratedDeriv m (fun y : ℝ ↦
      (∫ z in Set.Iio y, ((y - z : ℝ) : ℂ) ^ (-(α : ℂ) + (m : ℂ) - 1) * f z) +
      (-1 : ℂ) ^ m * ∫ z in Set.Ioi y, ((z - y : ℝ) : ℂ) ^ (-(α : ℂ) + (m : ℂ) - 1) * f z) x

/-- Definitional unfolding of `rieszWeylDeriv`. -/
theorem rieszWeylDeriv_def (m : ℕ) (α : ℝ) (f : ℝ → ℂ) (x : ℝ) :
    rieszWeylDeriv m α f x =
      -(2 * Complex.Gamma ((m : ℂ) - (α : ℂ)) * Complex.cos (Real.pi * (α : ℂ) / 2))⁻¹ *
        iteratedDeriv m (fun y : ℝ ↦
          (∫ z in Set.Iio y, ((y - z : ℝ) : ℂ) ^ (-(α : ℂ) + (m : ℂ) - 1) * f z) +
          (-1 : ℂ) ^ m *
            ∫ z in Set.Ioi y, ((z - y : ℝ) : ℂ) ^ (-(α : ℂ) + (m : ℂ) - 1) * f z) x :=
  rfl

@[simp, grind =]
theorem rieszWeylDeriv_zero (m : ℕ) (α : ℝ) (x : ℝ) :
    rieszWeylDeriv m α (fun _ ↦ (0 : ℂ)) x = 0 := by
  simp [rieszWeylDeriv_def]

@[simp]
theorem rieszWeylDeriv_smul (m : ℕ) (α : ℝ) (c : ℂ) (f : ℝ → ℂ) (x : ℝ) :
    rieszWeylDeriv m α (fun y ↦ c * f y) x = c * rieszWeylDeriv m α f x := by
  rw [rieszWeylDeriv_def, rieszWeylDeriv_def]
  have hfun :
      (fun y : ℝ ↦
        (∫ z in Set.Iio y, ((y - z : ℝ) : ℂ) ^ (-(α : ℂ) + (m : ℂ) - 1) * (c * f z)) +
        (-1 : ℂ) ^ m *
          ∫ z in Set.Ioi y, ((z - y : ℝ) : ℂ) ^ (-(α : ℂ) + (m : ℂ) - 1) * (c * f z)) =
      fun y : ℝ ↦ c *
        ((∫ z in Set.Iio y, ((y - z : ℝ) : ℂ) ^ (-(α : ℂ) + (m : ℂ) - 1) * f z) +
        (-1 : ℂ) ^ m *
          ∫ z in Set.Ioi y, ((z - y : ℝ) : ℂ) ^ (-(α : ℂ) + (m : ℂ) - 1) * f z) := by
    ext y
    rw [show (fun z ↦ ((y - z : ℝ) : ℂ) ^ (-(α : ℂ) + (m : ℂ) - 1) * (c * f z)) =
        fun z ↦ c * (((y - z : ℝ) : ℂ) ^ (-(α : ℂ) + (m : ℂ) - 1) * f z) by ext z; ring,
      show (fun z ↦ ((z - y : ℝ) : ℂ) ^ (-(α : ℂ) + (m : ℂ) - 1) * (c * f z)) =
        fun z ↦ c * (((z - y : ℝ) : ℂ) ^ (-(α : ℂ) + (m : ℂ) - 1) * f z) by ext z; ring,
      integral_const_mul, integral_const_mul]
    ring
  rw [hfun, iteratedDeriv_const_mul_field]
  ring

@[simp]
theorem rieszWeylDeriv_comp_sub (m : ℕ) (α : ℝ) (f : ℝ → ℂ) (a x : ℝ) :
    rieszWeylDeriv m α (fun y ↦ f (y - a)) x = rieszWeylDeriv m α f (x - a) := by
  rw [rieszWeylDeriv_def, rieszWeylDeriv_def]
  have hshift_iio (y : ℝ) :
      (∫ z in Set.Iio y, ((y - z : ℝ) : ℂ) ^ (-(α : ℂ) + (m : ℂ) - 1) * f (z - a)) =
        ∫ w in Set.Iio (y - a), ((y - a - w : ℝ) : ℂ) ^ (-(α : ℂ) + (m : ℂ) - 1) * f w := by
    rw [← integral_indicator measurableSet_Iio, ← integral_indicator measurableSet_Iio,
      ← integral_add_right_eq_self (μ := volume)
        (fun w : ℝ ↦ (Set.Iio (y - a)).indicator
          (fun w : ℝ ↦ ((y - a - w : ℝ) : ℂ) ^ (-(α : ℂ) + (m : ℂ) - 1) * f w) w) (-a)]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    dsimp only
    by_cases hz : z < y
    · have hz' : z + -a < y - a := by linarith
      rw [indicator_of_mem (show z ∈ Set.Iio y from hz),
        indicator_of_mem (show z + -a ∈ Set.Iio (y - a) from hz')]
      congr 2; push_cast; ring
    · have hz' : ¬ z + -a < y - a := by linarith
      simp [hz, hz']
  have hshift_ioi (y : ℝ) :
      (∫ z in Set.Ioi y, ((z - y : ℝ) : ℂ) ^ (-(α : ℂ) + (m : ℂ) - 1) * f (z - a)) =
        ∫ w in Set.Ioi (y - a), ((w - (y - a) : ℝ) : ℂ) ^ (-(α : ℂ) + (m : ℂ) - 1) * f w := by
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
      ← integral_add_right_eq_self (μ := volume)
        (fun w : ℝ ↦ (Set.Ioi (y - a)).indicator
          (fun w : ℝ ↦ ((w - (y - a) : ℝ) : ℂ) ^ (-(α : ℂ) + (m : ℂ) - 1) * f w) w) (-a)]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    dsimp only
    by_cases hz : y < z
    · have hz' : y - a < z + -a := by linarith
      rw [indicator_of_mem (show z ∈ Set.Ioi y from hz),
        indicator_of_mem (show z + -a ∈ Set.Ioi (y - a) from hz')]
      congr 2; push_cast; ring
    · have hz' : ¬ y - a < z + -a := by linarith
      simp [hz, hz']
  let G : ℝ → ℂ := fun u ↦
    (∫ z in Set.Iio u, ((u - z : ℝ) : ℂ) ^ (-(α : ℂ) + (m : ℂ) - 1) * f z) +
    (-1 : ℂ) ^ m * ∫ z in Set.Ioi u, ((z - u : ℝ) : ℂ) ^ (-(α : ℂ) + (m : ℂ) - 1) * f z
  have hfun :
      (fun y : ℝ ↦
        (∫ z in Set.Iio y, ((y - z : ℝ) : ℂ) ^ (-(α : ℂ) + (m : ℂ) - 1) * f (z - a)) +
        (-1 : ℂ) ^ m *
          ∫ z in Set.Ioi y, ((z - y : ℝ) : ℂ) ^ (-(α : ℂ) + (m : ℂ) - 1) * f (z - a)) =
      fun y : ℝ ↦ G (y - a) := by
    ext y
    rw [hshift_iio y, hshift_ioi y]
  rw [hfun, iteratedDeriv_comp_sub_const]

/-- Reflection symmetry of `rieszWeylDeriv`. -/
theorem rieszWeylDeriv_comp_neg (m : ℕ) (α : ℝ) (f : ℝ → ℂ) (x : ℝ) :
    rieszWeylDeriv m α (fun y ↦ f (-y)) x = rieszWeylDeriv m α f (-x) := by
  rw [rieszWeylDeriv_def, rieszWeylDeriv_def]
  have hneg_iio (y : ℝ) :
      (∫ z in Set.Iio y, ((y - z : ℝ) : ℂ) ^ (-(α : ℂ) + (m : ℂ) - 1) * f (-z)) =
        ∫ w in Set.Ioi (-y), ((w - (-y) : ℝ) : ℂ) ^ (-(α : ℂ) + (m : ℂ) - 1) * f w := by
    rw [← integral_indicator measurableSet_Iio, ← integral_indicator measurableSet_Ioi,
      ← integral_neg_eq_self]
    refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
    dsimp only
    by_cases hw : -y < w
    · have hw' : -w < y := by linarith
      rw [indicator_of_mem (show -w ∈ Set.Iio y from hw'),
        indicator_of_mem (show w ∈ Set.Ioi (-y) from hw)]
      congr 1
      · congr 2; ring
      · rw [neg_neg]
    · have hw' : ¬ -w < y := by linarith
      simp [hw, hw']
  have hneg_ioi (y : ℝ) :
      (∫ z in Set.Ioi y, ((z - y : ℝ) : ℂ) ^ (-(α : ℂ) + (m : ℂ) - 1) * f (-z)) =
        ∫ w in Set.Iio (-y), ((-y - w : ℝ) : ℂ) ^ (-(α : ℂ) + (m : ℂ) - 1) * f w := by
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Iio,
      ← integral_neg_eq_self]
    refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
    dsimp only
    by_cases hw : w < -y
    · have hw' : y < -w := by linarith
      rw [indicator_of_mem (show -w ∈ Set.Ioi y from hw'),
        indicator_of_mem (show w ∈ Set.Iio (-y) from hw)]
      congr 1
      · congr 2; ring
      · rw [neg_neg]
    · have hw' : ¬ y < -w := by linarith
      simp [hw, hw']
  let G : ℝ → ℂ := fun u ↦
    (∫ z in Set.Iio u, ((u - z : ℝ) : ℂ) ^ (-(α : ℂ) + (m : ℂ) - 1) * f z) +
    (-1 : ℂ) ^ m * ∫ z in Set.Ioi u, ((z - u : ℝ) : ℂ) ^ (-(α : ℂ) + (m : ℂ) - 1) * f z
  have hsq : (-1 : ℂ) ^ m * (-1 : ℂ) ^ m = 1 := by rw [← mul_pow]; norm_num
  have hfun :
      (fun y : ℝ ↦
        (∫ z in Set.Iio y, ((y - z : ℝ) : ℂ) ^ (-(α : ℂ) + (m : ℂ) - 1) * f (-z)) +
        (-1 : ℂ) ^ m *
          ∫ z in Set.Ioi y, ((z - y : ℝ) : ℂ) ^ (-(α : ℂ) + (m : ℂ) - 1) * f (-z)) =
      fun y : ℝ ↦ (-1 : ℂ) ^ m * G (-y) := by
    ext y
    rw [hneg_iio y, hneg_ioi y]
    dsimp only [G]
    rw [mul_add, ← mul_assoc, hsq, one_mul, add_comm]
  rw [hfun, iteratedDeriv_const_mul_field, iteratedDeriv_comp_neg]
  change _ * ((-1 : ℂ) ^ m * ((-1 : ℝ) ^ m • iteratedDeriv m G (-x))) = _
  have hsmul : (-1 : ℝ) ^ m • iteratedDeriv m G (-x) = (-1 : ℂ) ^ m * iteratedDeriv m G (-x) := by
    rw [Complex.real_smul]
    push_cast
    rfl
  rw [hsmul, ← mul_assoc ((-1 : ℂ) ^ m), hsq, one_mul]

/-- Real-valued two-sided Weyl–Riemann–Liouville representation of the one-dimensional Riesz
fractional derivative of order $\alpha$ with integer ceiling $m \in \mathbb{N}$ ($m - 1 < \alpha
< m$):
$$-\frac{1}{2 \Gamma(m - \alpha) \cos(\pi \alpha / 2)} \frac{\mathrm{d}^m}{\mathrm{d}x^m}
\left[\int_{-\infty}^x \frac{f(z)}{(x - z)^{\alpha - m + 1}}\,\mathrm{d}z +
(-1)^m \int_x^\infty \frac{f(z)}{(z - x)^{\alpha - m + 1}}\,\mathrm{d}z\right].$$ -/
noncomputable def rieszWeylDerivReal (m : ℕ) (α : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  -(2 * Real.Gamma ((m : ℝ) - α) * Real.cos (Real.pi * α / 2))⁻¹ *
    iteratedDeriv m (fun y : ℝ ↦
      (∫ z in Set.Iio y, (y - z) ^ (-(α - (m : ℝ) + 1)) * f z) +
      (-1 : ℝ) ^ m * ∫ z in Set.Ioi y, (z - y) ^ (-(α - (m : ℝ) + 1)) * f z) x

/-- Definitional unfolding of `rieszWeylDerivReal`. -/
theorem rieszWeylDerivReal_def (m : ℕ) (α : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    rieszWeylDerivReal m α f x =
      -(2 * Real.Gamma ((m : ℝ) - α) * Real.cos (Real.pi * α / 2))⁻¹ *
        iteratedDeriv m (fun y : ℝ ↦
          (∫ z in Set.Iio y, (y - z) ^ (-(α - (m : ℝ) + 1)) * f z) +
          (-1 : ℝ) ^ m * ∫ z in Set.Ioi y, (z - y) ^ (-(α - (m : ℝ) + 1)) * f z) x :=
  rfl

@[simp, grind =]
theorem rieszWeylDerivReal_zero (m : ℕ) (α : ℝ) (x : ℝ) :
    rieszWeylDerivReal m α (fun _ ↦ (0 : ℝ)) x = 0 := by
  simp [rieszWeylDerivReal_def]

@[simp]
theorem rieszWeylDerivReal_smul (m : ℕ) (α c : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    rieszWeylDerivReal m α (fun y ↦ c * f y) x = c * rieszWeylDerivReal m α f x := by
  rw [rieszWeylDerivReal_def, rieszWeylDerivReal_def]
  have hfun :
      (fun y : ℝ ↦
        (∫ z in Set.Iio y, (y - z) ^ (-(α - (m : ℝ) + 1)) * (c * f z)) +
        (-1 : ℝ) ^ m * ∫ z in Set.Ioi y, (z - y) ^ (-(α - (m : ℝ) + 1)) * (c * f z)) =
      fun y : ℝ ↦ c *
        ((∫ z in Set.Iio y, (y - z) ^ (-(α - (m : ℝ) + 1)) * f z) +
        (-1 : ℝ) ^ m * ∫ z in Set.Ioi y, (z - y) ^ (-(α - (m : ℝ) + 1)) * f z) := by
    ext y
    rw [show (fun z ↦ (y - z) ^ (-(α - (m : ℝ) + 1)) * (c * f z)) =
        fun z ↦ c * ((y - z) ^ (-(α - (m : ℝ) + 1)) * f z) by ext z; ring,
      show (fun z ↦ (z - y) ^ (-(α - (m : ℝ) + 1)) * (c * f z)) =
        fun z ↦ c * ((z - y) ^ (-(α - (m : ℝ) + 1)) * f z) by ext z; ring,
      integral_const_mul, integral_const_mul]
    ring
  rw [hfun, iteratedDeriv_const_mul_field]
  ring

@[simp]
theorem rieszWeylDerivReal_comp_sub (m : ℕ) (α : ℝ) (f : ℝ → ℝ) (a x : ℝ) :
    rieszWeylDerivReal m α (fun y ↦ f (y - a)) x = rieszWeylDerivReal m α f (x - a) := by
  rw [rieszWeylDerivReal_def, rieszWeylDerivReal_def]
  have hshift_iio (y : ℝ) :
      (∫ z in Set.Iio y, (y - z) ^ (-(α - (m : ℝ) + 1)) * f (z - a)) =
        ∫ w in Set.Iio (y - a), (y - a - w) ^ (-(α - (m : ℝ) + 1)) * f w := by
    rw [← integral_indicator measurableSet_Iio, ← integral_indicator measurableSet_Iio,
      ← integral_add_right_eq_self (μ := volume)
        (fun w : ℝ ↦ (Set.Iio (y - a)).indicator
          (fun w : ℝ ↦ (y - a - w) ^ (-(α - (m : ℝ) + 1)) * f w) w) (-a)]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    dsimp only
    by_cases hz : z < y
    · have hz' : z + -a < y - a := by linarith
      rw [indicator_of_mem (show z ∈ Set.Iio y from hz),
        indicator_of_mem (show z + -a ∈ Set.Iio (y - a) from hz')]
      congr 2; ring
    · have hz' : ¬ z + -a < y - a := by linarith
      simp [hz, hz']
  have hshift_ioi (y : ℝ) :
      (∫ z in Set.Ioi y, (z - y) ^ (-(α - (m : ℝ) + 1)) * f (z - a)) =
        ∫ w in Set.Ioi (y - a), (w - (y - a)) ^ (-(α - (m : ℝ) + 1)) * f w := by
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
      ← integral_add_right_eq_self (μ := volume)
        (fun w : ℝ ↦ (Set.Ioi (y - a)).indicator
          (fun w : ℝ ↦ (w - (y - a)) ^ (-(α - (m : ℝ) + 1)) * f w) w) (-a)]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    dsimp only
    by_cases hz : y < z
    · have hz' : y - a < z + -a := by linarith
      rw [indicator_of_mem (show z ∈ Set.Ioi y from hz),
        indicator_of_mem (show z + -a ∈ Set.Ioi (y - a) from hz')]
      congr 2; ring
    · have hz' : ¬ y - a < z + -a := by linarith
      simp [hz, hz']
  let G : ℝ → ℝ := fun u ↦
    (∫ z in Set.Iio u, (u - z) ^ (-(α - (m : ℝ) + 1)) * f z) +
    (-1 : ℝ) ^ m * ∫ z in Set.Ioi u, (z - u) ^ (-(α - (m : ℝ) + 1)) * f z
  have hfun :
      (fun y : ℝ ↦
        (∫ z in Set.Iio y, (y - z) ^ (-(α - (m : ℝ) + 1)) * f (z - a)) +
        (-1 : ℝ) ^ m * ∫ z in Set.Ioi y, (z - y) ^ (-(α - (m : ℝ) + 1)) * f (z - a)) =
      fun y : ℝ ↦ G (y - a) := by
    ext y
    rw [hshift_iio y, hshift_ioi y]
  rw [hfun, iteratedDeriv_comp_sub_const]

private lemma deriv_ofReal_comp (g : ℝ → ℝ) (x : ℝ) :
    deriv (fun y : ℝ ↦ (g y : ℂ)) x = ((deriv g x : ℝ) : ℂ) := by
  by_cases hg : DifferentiableAt ℝ g x
  · exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hg.hasDerivAt).deriv
  · have hcg : ¬ DifferentiableAt ℝ (fun y : ℝ ↦ (g y : ℂ)) x := by
      intro h
      exact hg (by simpa [Function.comp_def] using Complex.reCLM.differentiableAt.comp x h)
    rw [deriv_zero_of_not_differentiableAt hg, deriv_zero_of_not_differentiableAt hcg,
      Complex.ofReal_zero]

private lemma iteratedDeriv_ofReal_comp (n : ℕ) (g : ℝ → ℝ) (x : ℝ) :
    iteratedDeriv n (fun y : ℝ ↦ (g y : ℂ)) x = ((iteratedDeriv n g x : ℝ) : ℂ) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ,
      show iteratedDeriv n (fun y : ℝ ↦ (g y : ℂ)) =
          fun y : ℝ ↦ ((iteratedDeriv n g y : ℝ) : ℂ) from funext ih,
      deriv_ofReal_comp]

/-- Complex coercion bridge identifying the real-valued Riesz Weyl representation
`rieszWeylDerivReal` with `rieszWeylDeriv` on real-valued functions. -/
@[simp]
theorem ofReal_rieszWeylDerivReal (m : ℕ) (α : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    (rieszWeylDerivReal m α f x : ℂ) = rieszWeylDeriv m α (fun y ↦ (f y : ℂ)) x := by
  rw [rieszWeylDerivReal_def, rieszWeylDeriv_def]
  push_cast
  rw [← Complex.Gamma_ofReal, show (Real.pi : ℂ) * (α : ℂ) / 2 = ((Real.pi * α / 2 : ℝ) : ℂ) by
    push_cast; rfl, ← Complex.ofReal_cos]
  congr 2
  · push_cast; rfl
  · rw [← iteratedDeriv_ofReal_comp]
    congr 1; ext y
    push_cast
    congr 1
    · rw [← _root_.integral_complex_ofReal]
      refine setIntegral_congr_fun measurableSet_Iio fun z (hz : z < y) ↦ ?_
      rw [Complex.ofReal_mul, Complex.ofReal_cpow (sub_pos.mpr hz).le]
      congr 2
      · push_cast; ring
      · simp only [Complex.ofReal_neg, Complex.ofReal_add, Complex.ofReal_sub,
          Complex.ofReal_natCast, Complex.ofReal_one]
        ring
    · congr 1
      rw [← _root_.integral_complex_ofReal]
      refine setIntegral_congr_fun measurableSet_Ioi fun z (hz : y < z) ↦ ?_
      rw [Complex.ofReal_mul, Complex.ofReal_cpow (sub_pos.mpr hz).le]
      congr 2
      · push_cast; ring
      · simp only [Complex.ofReal_neg, Complex.ofReal_add, Complex.ofReal_sub,
          Complex.ofReal_natCast, Complex.ofReal_one]
        ring

/-! ### Bridge to Whole-Line Weyl Differintegrals and $L^1$/$C^m$ Fourier Multiplier -/

private lemma floor_add_one_eq_of_mem_Ioo_nat {m : ℕ} {α : ℝ}
    (hm : 1 ≤ m) (hlo : (m : ℝ) - 1 < α) (hhi : α < (m : ℝ)) :
    ⌊α⌋₊ + 1 = m := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hfl : ⌊α⌋₊ = m - 1 := by
    rw [Nat.floor_eq_iff (by linarith)]
    constructor
    · rw [Nat.cast_sub hm, Nat.cast_one]; exact hlo.le
    · rw [Nat.cast_sub hm, Nat.cast_one]; linarith
  omega

private lemma weylComplexIntegral_comp_neg_apply (ν : ℂ) (f : ℝ → ℂ) (y : ℝ) :
    weylComplexIntegral ν (fun u ↦ f (-u)) (-y) =
      (Complex.Gamma (-ν))⁻¹ * ∫ z in Set.Ioi y, ((z - y : ℝ) : ℂ) ^ (-ν - 1) * f z := by
  rw [weylComplexIntegral_eq_integral_Iio]
  congr 1
  rw [← integral_indicator measurableSet_Iio, ← integral_indicator measurableSet_Ioi,
    ← integral_neg_eq_self]
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  dsimp only
  by_cases hz : y < z
  · have hz' : -z < -y := neg_lt_neg hz
    rw [indicator_of_mem (show -z ∈ Set.Iio (-y) from hz'),
      indicator_of_mem (show z ∈ Set.Ioi y from hz)]
    congr 1
    · congr 2; ring
    · rw [neg_neg]
  · have hz' : ¬ (-z < -y) := fun h ↦ hz (neg_lt_neg_iff.mp h)
    simp [hz, hz']

private lemma weylComplexDifferintegral_comp_neg_apply {m : ℕ} {α : ℝ}
    (hm : 1 ≤ m) (hlo : (m : ℝ) - 1 < α) (hhi : α < (m : ℝ)) (f : ℝ → ℂ) (x : ℝ) :
    weylComplexDifferintegral (α : ℂ) (fun u ↦ f (-u)) (-x) =
      (Complex.Gamma ((m : ℂ) - (α : ℂ)))⁻¹ * (-1 : ℂ) ^ m *
        iteratedDeriv m (fun y : ℝ ↦
          ∫ z in Set.Ioi y, ((z - y : ℝ) : ℂ) ^ (-(α : ℂ) + (m : ℂ) - 1) * f z) x := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hα0 : 0 ≤ (α : ℂ).re := by change 0 ≤ α; linarith
  have hfl : ⌊(α : ℂ).re⌋₊ + 1 = m := floor_add_one_eq_of_mem_Ioo_nat hm hlo hhi
  rw [weylComplexDifferintegral_of_re_nonneg hα0, hfl]
  let R : ℝ → ℂ := fun y : ℝ ↦
    ∫ z in Set.Ioi y, ((z - y : ℝ) : ℂ) ^ (-(α : ℂ) + (m : ℂ) - 1) * f z
  have hfun :
      weylComplexIntegral ((α : ℂ) - (m : ℂ)) (fun u ↦ f (-u)) =
        fun u : ℝ ↦ (Complex.Gamma ((m : ℂ) - (α : ℂ)))⁻¹ * R (-u) := by
    ext u
    have hcomp := weylComplexIntegral_comp_neg_apply ((α : ℂ) - (m : ℂ)) f (-u)
    rw [neg_neg] at hcomp
    rw [hcomp, show -((α : ℂ) - (m : ℂ)) = (m : ℂ) - (α : ℂ) by ring,
      show (m : ℂ) - (α : ℂ) - 1 = -(α : ℂ) + (m : ℂ) - 1 by ring]
  rw [hfun, iteratedDeriv_const_mul_field, iteratedDeriv_comp_neg, neg_neg, Complex.real_smul,
    show ((((-1 : ℝ) ^ m : ℝ) : ℂ)) = (-1 : ℂ) ^ m by push_cast; rfl]
  ring

/-- Decomposition of the two-sided Riesz Weyl derivative of order $\alpha \in (m - 1, m)$
($m \ge 1$) into the sum of the left and reflected whole-line Weyl differintegrals:
$$\frac{\partial^\alpha f}{\partial |x|^\alpha}(x) =
-\frac{1}{2 \cos(\pi \alpha / 2)} \left( (D_+^\alpha f)(x) +
(D_+^\alpha (f(-\cdot)))(-x) \right).$$ -/
theorem rieszWeylDeriv_eq_weylComplexDifferintegral {m : ℕ} {α : ℝ} {f : ℝ → ℂ} {x : ℝ}
    (hm : 1 ≤ m) (hlo : (m : ℝ) - 1 < α) (hhi : α < (m : ℝ))
    (hcd_left : ContDiffAt ℝ m (weylComplexIntegral ((α : ℂ) - (m : ℂ)) f) x)
    (hcd_right :
      ContDiffAt ℝ m (weylComplexIntegral ((α : ℂ) - (m : ℂ)) (fun y ↦ f (-y))) (-x)) :
    rieszWeylDeriv m α f x =
      -(2 * Complex.cos (Real.pi * (α : ℂ) / 2))⁻¹ *
        (weylComplexDifferintegral (α : ℂ) f x +
          weylComplexDifferintegral (α : ℂ) (fun y ↦ f (-y)) (-x)) := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hα0 : 0 ≤ (α : ℂ).re := by change 0 ≤ α; linarith
  have hfl : ⌊(α : ℂ).re⌋₊ + 1 = m := floor_add_one_eq_of_mem_Ioo_nat hm hlo hhi
  have hΓ_ne : Complex.Gamma ((m : ℂ) - (α : ℂ)) ≠ 0 := by
    rw [show (m : ℂ) - (α : ℂ) = (((m : ℝ) - α : ℝ) : ℂ) by push_cast; rfl, Complex.Gamma_ofReal]
    exact Complex.ofReal_ne_zero.mpr (gamma_sub_pos_of_lt_nat hhi).ne'
  let L : ℝ → ℂ := fun y : ℝ ↦
    ∫ z in Set.Iio y, ((y - z : ℝ) : ℂ) ^ (-(α : ℂ) + (m : ℂ) - 1) * f z
  let R : ℝ → ℂ := fun y : ℝ ↦
    ∫ z in Set.Ioi y, ((z - y : ℝ) : ℂ) ^ (-(α : ℂ) + (m : ℂ) - 1) * f z
  have hL_eq :
      weylComplexIntegral ((α : ℂ) - (m : ℂ)) f =
        fun y : ℝ ↦ (Complex.Gamma ((m : ℂ) - (α : ℂ)))⁻¹ * L y := by
    ext y
    rw [weylComplexIntegral_eq_integral_Iio,
      show -((α : ℂ) - (m : ℂ)) = (m : ℂ) - (α : ℂ) by ring,
      show (m : ℂ) - (α : ℂ) - 1 = -(α : ℂ) + (m : ℂ) - 1 by ring]
  have hR_eq :
      (fun y : ℝ ↦ weylComplexIntegral ((α : ℂ) - (m : ℂ)) (fun u ↦ f (-u)) (-y)) =
        fun y : ℝ ↦ (Complex.Gamma ((m : ℂ) - (α : ℂ)))⁻¹ * R y := by
    ext y
    rw [weylComplexIntegral_comp_neg_apply,
      show -((α : ℂ) - (m : ℂ)) = (m : ℂ) - (α : ℂ) by ring,
      show (m : ℂ) - (α : ℂ) - 1 = -(α : ℂ) + (m : ℂ) - 1 by ring]
  have hL_cd : ContDiffAt ℝ m L x := by
    have hmul : ContDiffAt ℝ m
        (fun y : ℝ ↦ Complex.Gamma ((m : ℂ) - (α : ℂ)) *
          weylComplexIntegral ((α : ℂ) - (m : ℂ)) f y) x :=
      contDiffAt_const.mul hcd_left
    refine hmul.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [hL_eq]
    dsimp only
    rw [← mul_assoc, mul_inv_cancel₀ hΓ_ne, one_mul]
  have hR_cd : ContDiffAt ℝ m R x := by
    have hcomp : ContDiffAt ℝ m
        (fun y : ℝ ↦ weylComplexIntegral ((α : ℂ) - (m : ℂ)) (fun u ↦ f (-u)) (-y)) x :=
      hcd_right.comp x contDiff_neg.contDiffAt
    have hmul : ContDiffAt ℝ m
        (fun y : ℝ ↦ Complex.Gamma ((m : ℂ) - (α : ℂ)) *
          weylComplexIntegral ((α : ℂ) - (m : ℂ)) (fun u ↦ f (-u)) (-y)) x :=
      contDiffAt_const.mul hcomp
    refine hmul.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)
    change R y = Complex.Gamma ((m : ℂ) - (α : ℂ)) *
      weylComplexIntegral ((α : ℂ) - (m : ℂ)) (fun u ↦ f (-u)) (-y)
    have hRy := congrFun hR_eq y
    rw [hRy, ← mul_assoc, mul_inv_cancel₀ hΓ_ne, one_mul]
  have hleft :
      weylComplexDifferintegral (α : ℂ) f x =
        (Complex.Gamma ((m : ℂ) - (α : ℂ)))⁻¹ * iteratedDeriv m L x := by
    rw [weylComplexDifferintegral_of_re_nonneg hα0, hfl, hL_eq, iteratedDeriv_const_mul_field]
  have hright :
      weylComplexDifferintegral (α : ℂ) (fun y ↦ f (-y)) (-x) =
        (Complex.Gamma ((m : ℂ) - (α : ℂ)))⁻¹ * (-1 : ℂ) ^ m * iteratedDeriv m R x :=
    weylComplexDifferintegral_comp_neg_apply hm hlo hhi f x
  rw [rieszWeylDeriv_def, hleft, hright]
  change -(2 * Complex.Gamma ((m : ℂ) - (α : ℂ)) * Complex.cos (Real.pi * (α : ℂ) / 2))⁻¹ *
      iteratedDeriv m (fun y ↦ L y + (-1 : ℂ) ^ m * R y) x = _
  rw [iteratedDeriv_fun_add hL_cd (contDiffAt_const.mul hR_cd), iteratedDeriv_const_mul_field]
  have hinv :
      (2 * Complex.Gamma ((m : ℂ) - (α : ℂ)) * Complex.cos (Real.pi * (α : ℂ) / 2))⁻¹ =
        (Complex.Gamma ((m : ℂ) - (α : ℂ)))⁻¹ *
          (2 * Complex.cos (Real.pi * (α : ℂ) / 2))⁻¹ := by
    rw [mul_comm (2 : ℂ) (Complex.Gamma _), mul_assoc, mul_inv_rev,
      mul_comm (2 * Complex.cos _)⁻¹ _]
  rw [hinv]
  ring

private lemma ofReal_mul_cpow {r : ℝ} (hr : 0 < r) (z w : ℂ) (hz : z ≠ 0) :
    ((r : ℂ) * z) ^ w = (r : ℂ) ^ w * z ^ w := by
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hr_ne hz), Complex.log_ofReal_mul hr hz,
    Complex.ofReal_log hr.le, add_mul, Complex.exp_add,
    ← Complex.cpow_def_of_ne_zero hr_ne, ← Complex.cpow_def_of_ne_zero hz]

private lemma neg_I_mul_cpow_add_I_mul_cpow {m : ℕ} {α : ℝ}
    (hm : 1 ≤ m) (hlo : (m : ℝ) - 1 < α) (γ : ℝ) :
    (-Complex.I * (γ : ℂ)) ^ (α : ℂ) + (Complex.I * (γ : ℂ)) ^ (α : ℂ) =
      2 * Complex.cos (Real.pi * (α : ℂ) / 2) * ((|γ| ^ α : ℝ) : ℂ) := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hα_pos : 0 < α := by linarith
  have hI_pow : Complex.I ^ (α : ℂ) = Complex.exp ((Real.pi * (α : ℂ) / 2) * Complex.I) := by
    rw [Complex.cpow_def_of_ne_zero Complex.I_ne_zero, Complex.log_I]
    congr 1; ring
  have hnegI_pow :
      (-Complex.I) ^ (α : ℂ) = Complex.exp (-((Real.pi * (α : ℂ) / 2) * Complex.I)) := by
    rw [Complex.cpow_def_of_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero), Complex.log_neg_I]
    congr 1; ring
  have hsum_I : (-Complex.I) ^ (α : ℂ) + Complex.I ^ (α : ℂ) =
      2 * Complex.cos (Real.pi * (α : ℂ) / 2) := by
    rw [hI_pow, hnegI_pow, Complex.cos]
    have h1 : -((Real.pi * (α : ℂ) / 2) * Complex.I) = -(Real.pi * (α : ℂ) / 2 * Complex.I) := by
      ring
    rw [h1]
    field_simp
    ring
  rcases lt_trichotomy γ 0 with hγ | rfl | hγ
  · have hpos : 0 < -γ := neg_pos.mpr hγ
    have habs : |γ| = -γ := abs_of_neg hγ
    rw [show -Complex.I * (γ : ℂ) = ((-γ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      show Complex.I * (γ : ℂ) = ((-γ : ℝ) : ℂ) * (-Complex.I) by push_cast; ring,
      ofReal_mul_cpow hpos _ _ Complex.I_ne_zero,
      ofReal_mul_cpow hpos _ _ (neg_ne_zero.mpr Complex.I_ne_zero),
      ← mul_add, add_comm (Complex.I ^ (α : ℂ)), hsum_I, ← Complex.ofReal_cpow hpos.le, habs]
    ring
  · simp [hα_pos.ne']
  · have habs : |γ| = γ := abs_of_pos hγ
    rw [show -Complex.I * (γ : ℂ) = (γ : ℂ) * (-Complex.I) by ring,
      show Complex.I * (γ : ℂ) = (γ : ℂ) * Complex.I by ring,
      ofReal_mul_cpow hγ _ _ (neg_ne_zero.mpr Complex.I_ne_zero),
      ofReal_mul_cpow hγ _ _ Complex.I_ne_zero,
      ← mul_add, hsum_I, ← Complex.ofReal_cpow hγ.le, habs]
    ring

private lemma angularFourierPos_comp_neg (g : ℝ → ℂ) (γ : ℝ) :
    angularFourierPos (fun y ↦ g (-y)) γ = angularFourier g γ := by
  rw [angularFourierPos_def, angularFourier_def, ← integral_neg_eq_self]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp [neg_neg, mul_neg]

private lemma angularFourier_comp_neg (g : ℝ → ℂ) (γ : ℝ) :
    angularFourier (fun y ↦ g (-y)) γ = angularFourierPos g γ := by
  rw [angularFourierPos_eq_angularFourier_neg, angularFourier_def, angularFourier_def,
    ← integral_neg_eq_self]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp [neg_neg, mul_neg]

/-- Forward-phase ($e^{+i\gamma x}$) angular-frequency Fourier multiplier identity for the two-sided
Riesz Weyl derivative on $L^1(\mathbb{R})$ functions with $C^m$ shifted Weyl integrals and
integrable left and reflected Weyl differintegrals:
$$\int_{-\infty}^\infty e^{i\gamma x} \frac{\partial^\alpha f}{\partial |x|^\alpha}(x)\,\mathrm{d}x
= -|\gamma|^\alpha \int_{-\infty}^\infty e^{i\gamma x} f(x)\,\mathrm{d}x$$
for every $\gamma \in \mathbb{R}$. -/
theorem angularFourierPos_rieszWeylDeriv_of_integrable {m : ℕ} {α : ℝ} {f : ℝ → ℂ}
    (hm : 1 ≤ m) (hlo : (m : ℝ) - 1 < α) (hhi : α < (m : ℝ))
    (hf : Integrable f volume)
    (hcd_left : ContDiff ℝ m (weylComplexIntegral ((α : ℂ) - (m : ℂ)) f))
    (hcd_right : ContDiff ℝ m (weylComplexIntegral ((α : ℂ) - (m : ℂ)) (fun y ↦ f (-y))))
    (hint_left : Integrable (weylComplexDifferintegral (α : ℂ) f) volume)
    (hint_right : Integrable (weylComplexDifferintegral (α : ℂ) (fun y ↦ f (-y))) volume)
    (γ : ℝ) :
    angularFourierPos (rieszWeylDeriv m α f) γ =
      -((|γ| ^ α : ℝ) : ℂ) * angularFourierPos f γ := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hα0 : 0 ≤ (α : ℂ).re := by change 0 ≤ α; linarith
  have hfl : ⌊(α : ℂ).re⌋₊ + 1 = m := floor_add_one_eq_of_mem_Ioo_nat hm hlo hhi
  have hcos : Complex.cos (Real.pi * (α : ℂ) / 2) ≠ 0 := by
    rw [show Real.pi * (α : ℂ) / 2 = ((Real.pi * α / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cos]
    exact Complex.ofReal_ne_zero.mpr (cos_pi_mul_div_two_ne_zero_of_mem_Ioo_nat hlo hhi)
  have hrepr : rieszWeylDeriv m α f = fun x : ℝ ↦
      -(2 * Complex.cos (Real.pi * (α : ℂ) / 2))⁻¹ *
        (weylComplexDifferintegral (α : ℂ) f x +
          weylComplexDifferintegral (α : ℂ) (fun y ↦ f (-y)) (-x)) := by
    ext x
    exact rieszWeylDeriv_eq_weylComplexDifferintegral hm hlo hhi hcd_left.contDiffAt
      hcd_right.contDiffAt
  have hint_neg :
      Integrable (fun x : ℝ ↦ weylComplexDifferintegral (α : ℂ) (fun y ↦ f (-y)) (-x)) volume :=
    hint_right.comp_neg
  have hcd_left' :
      ContDiff ℝ (⌊(α : ℂ).re⌋₊ + 1 : ℕ)
        (weylComplexIntegral ((α : ℂ) - ((⌊(α : ℂ).re⌋₊ + 1 : ℕ) : ℂ)) f) := by
    rw [hfl]; exact hcd_left
  have hcd_right' :
      ContDiff ℝ (⌊(α : ℂ).re⌋₊ + 1 : ℕ)
        (weylComplexIntegral ((α : ℂ) - ((⌊(α : ℂ).re⌋₊ + 1 : ℕ) : ℂ)) (fun y ↦ f (-y))) := by
    rw [hfl]; exact hcd_right
  have h_four_left :
      angularFourierPos (weylComplexDifferintegral (α : ℂ) f) γ =
        (-Complex.I * (γ : ℂ)) ^ (α : ℂ) * angularFourierPos f γ :=
    angularFourierPos_weyl_multiplier_of_integrable_of_re_nonneg hα0 hf hcd_left' hint_left γ
  have h_four_right :
      angularFourierPos (fun x : ℝ ↦ weylComplexDifferintegral (α : ℂ) (fun y ↦ f (-y)) (-x)) γ =
        (Complex.I * (γ : ℂ)) ^ (α : ℂ) * angularFourierPos f γ := by
    rw [angularFourierPos_comp_neg,
      angularFourier_weyl_multiplier_of_integrable_of_re_nonneg hα0 hf.comp_neg hcd_right'
        hint_right γ,
      angularFourier_comp_neg]
  have h_exp_left :
      Integrable (fun x : ℝ ↦
        Complex.exp (Complex.I * (γ : ℂ) * (x : ℂ)) * weylComplexDifferintegral (α : ℂ) f x)
        volume := by
    have hmeas : AEStronglyMeasurable (fun x : ℝ ↦
        Complex.exp (Complex.I * (γ : ℂ) * (x : ℂ)) * weylComplexDifferintegral (α : ℂ) f x)
        volume :=
      (Continuous.aestronglyMeasurable
        (by fun_prop : Continuous fun x : ℝ ↦ Complex.exp (Complex.I * (γ : ℂ) * (x : ℂ)))).mul
        hint_left.aestronglyMeasurable
    refine hint_left.norm.mono' hmeas (Eventually.of_forall fun x ↦ ?_)
    rw [norm_mul, show Complex.I * (γ : ℂ) * (x : ℂ) = ((γ * x : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul]
  have h_exp_right :
      Integrable (fun x : ℝ ↦ Complex.exp (Complex.I * (γ : ℂ) * (x : ℂ)) *
        weylComplexDifferintegral (α : ℂ) (fun y ↦ f (-y)) (-x)) volume := by
    have hmeas : AEStronglyMeasurable (fun x : ℝ ↦
        Complex.exp (Complex.I * (γ : ℂ) * (x : ℂ)) *
          weylComplexDifferintegral (α : ℂ) (fun y ↦ f (-y)) (-x)) volume :=
      (Continuous.aestronglyMeasurable
        (by fun_prop : Continuous fun x : ℝ ↦ Complex.exp (Complex.I * (γ : ℂ) * (x : ℂ)))).mul
        hint_neg.aestronglyMeasurable
    refine hint_neg.norm.mono' hmeas (Eventually.of_forall fun x ↦ ?_)
    rw [norm_mul, show Complex.I * (γ : ℂ) * (x : ℂ) = ((γ * x : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul]
  rw [hrepr, angularFourierPos_def]
  have hlin :
      (∫ x : ℝ, Complex.exp (Complex.I * (γ : ℂ) * (x : ℂ)) *
        (-(2 * Complex.cos (Real.pi * (α : ℂ) / 2))⁻¹ *
          (weylComplexDifferintegral (α : ℂ) f x +
            weylComplexDifferintegral (α : ℂ) (fun y ↦ f (-y)) (-x)))) =
      -(2 * Complex.cos (Real.pi * (α : ℂ) / 2))⁻¹ *
        ((∫ x : ℝ, Complex.exp (Complex.I * (γ : ℂ) * (x : ℂ)) *
            weylComplexDifferintegral (α : ℂ) f x) +
         (∫ x : ℝ, Complex.exp (Complex.I * (γ : ℂ) * (x : ℂ)) *
            weylComplexDifferintegral (α : ℂ) (fun y ↦ f (-y)) (-x))) := by
    rw [show (fun x : ℝ ↦ Complex.exp (Complex.I * (γ : ℂ) * (x : ℂ)) *
          (-(2 * Complex.cos (Real.pi * (α : ℂ) / 2))⁻¹ *
            (weylComplexDifferintegral (α : ℂ) f x +
              weylComplexDifferintegral (α : ℂ) (fun y ↦ f (-y)) (-x)))) =
        fun x : ℝ ↦ -(2 * Complex.cos (Real.pi * (α : ℂ) / 2))⁻¹ *
          (Complex.exp (Complex.I * (γ : ℂ) * (x : ℂ)) *
              weylComplexDifferintegral (α : ℂ) f x +
            Complex.exp (Complex.I * (γ : ℂ) * (x : ℂ)) *
              weylComplexDifferintegral (α : ℂ) (fun y ↦ f (-y)) (-x)) by ext x; ring,
      integral_const_mul, integral_add h_exp_left h_exp_right]
  rw [hlin]
  change -(2 * Complex.cos (Real.pi * (α : ℂ) / 2))⁻¹ *
      (angularFourierPos (weylComplexDifferintegral (α : ℂ) f) γ +
        angularFourierPos
          (fun x : ℝ ↦ weylComplexDifferintegral (α : ℂ) (fun y ↦ f (-y)) (-x)) γ) = _
  rw [h_four_left, h_four_right, ← add_mul, neg_I_mul_cpow_add_I_mul_cpow hm hlo γ]
  field_simp [hcos]

/-- Standard ($e^{-i\gamma x}$) angular-frequency Fourier multiplier identity for the two-sided
Riesz Weyl derivative on $L^1(\mathbb{R})$ functions with $C^m$ shifted Weyl integrals and
integrable left and reflected Weyl differintegrals:
$$\int_{-\infty}^\infty e^{-i\gamma x} \frac{\partial^\alpha f}{\partial |x|^\alpha}(x)\,\mathrm{d}x
= -|\gamma|^\alpha \int_{-\infty}^\infty e^{-i\gamma x} f(x)\,\mathrm{d}x$$
for every $\gamma \in \mathbb{R}$. -/
theorem angularFourier_rieszWeylDeriv_of_integrable {m : ℕ} {α : ℝ} {f : ℝ → ℂ}
    (hm : 1 ≤ m) (hlo : (m : ℝ) - 1 < α) (hhi : α < (m : ℝ))
    (hf : Integrable f volume)
    (hcd_left : ContDiff ℝ m (weylComplexIntegral ((α : ℂ) - (m : ℂ)) f))
    (hcd_right : ContDiff ℝ m (weylComplexIntegral ((α : ℂ) - (m : ℂ)) (fun y ↦ f (-y))))
    (hint_left : Integrable (weylComplexDifferintegral (α : ℂ) f) volume)
    (hint_right : Integrable (weylComplexDifferintegral (α : ℂ) (fun y ↦ f (-y))) volume)
    (γ : ℝ) :
    angularFourier (rieszWeylDeriv m α f) γ =
      -((|γ| ^ α : ℝ) : ℂ) * angularFourier f γ := by
  have h := angularFourierPos_rieszWeylDeriv_of_integrable hm hlo hhi hf hcd_left hcd_right
    hint_left hint_right (-γ)
  simpa only [angularFourierPos_eq_angularFourier_neg, neg_neg, abs_neg] using h

end Papers.arxiv_2212_06913
