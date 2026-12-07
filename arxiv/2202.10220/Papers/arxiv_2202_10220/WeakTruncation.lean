module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Natalia Kopteva, "Maximum principle for
   time-fractional parabolic equations with a reaction coefficient of arbitrary sign",
   arXiv:2202.10220, https://arxiv.org/abs/2202.10220. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_10220.Defs

/-!
# Truncation Test-Function Estimates for Weak Solutions (`arXiv:2202.10220v2`, Section 3 & 4.1)

This module formalizes Lemma 3.2, the normalized truncation test-function
estimates used in the proof of Theorem 3.1, and the Section 4.1 extension of
Lemma 3.2 to Neumann and Robin boundary conditions from Natalia Kopteva, *Maximum principle for
time-fractional parabolic equations with a reaction coefficient of arbitrary sign*
(`arXiv:2202.10220v2`):

1. **Pointwise quadratic-drift lower bound (`energyIntegrand_zero_mass_ge_neg_mul_sq`)**:
   under the ellipticity bound $\xi^T a(x, t)\xi \ge \lambda_a \|\xi\|^2$ and drift bound
   $\|b(x, t)\|^2 \le 4 C_{\mathcal{L}} \lambda_a$, the zero-mass energy integrand satisfies
   $\nabla v \cdot (a \nabla v) + (b \cdot \nabla v) v \ge -C_{\mathcal{L}} v^2$.
2. **Truncation $\chi_0 = (w - M')^+$ properties and Equation (3.3)**:
   almost-everywhere nonnegativity and upper bound $\chi_0 \in [0, M - M']$, identity of the
   spatial pairing
   $\langle \mathcal{L} w, \chi_0 \rangle = \langle \mathcal{L} \chi_0, \chi_0 \rangle$,
   the $L^2$ coercivity lower bound
   $\langle \mathcal{L} w, \chi_0 \rangle \ge -C_{\mathcal{L}} \|\chi_0\|^2$,
   and the $L^2$-to-$L^1$ estimate $\|\chi_0\|^2 \le (M - M') \langle 1, \chi_0 \rangle$.
3. **Lemma 3.2 (Equation (3.2)) and normalized test
   function $\chi = \chi_0 / \langle 1, \chi_0 \rangle$**:
   membership $\chi_0, \chi \in H^1_0(\Omega)$ under $w \le 0$ on $\partial\Omega$, strict
   positivity of $\langle 1, \chi_0 \rangle = \int_\Omega \chi_0\,d\mu > 0$ when
   $M' < \mathrm{ess\,sup}_\Omega w$, unit integral $\int_\Omega \chi\,d\mu = 1$, elliptic
   lower bound $\langle \mathcal{L} w, \chi \rangle \ge -C_{\mathcal{L}}(M - M')$, and reaction-term
   lower bound $\langle c u, \chi \rangle \ge -\lambda \langle u, \chi \rangle$.
4. **Section 4.1 Neumann/Robin boundary extension**:
   pointwise and integral nonnegativity of the Robin boundary term
   $\int_{\partial\Omega} g w \chi_0$ for $g \ge 0$ and $M' \ge 0$, and the modified Lemma 3.2
   inequality
   $\langle \mathcal{L} w, \chi_0 \rangle + \int_{\partial\Omega} (\mathcal{B} w + g w)\chi_0
   \ge -C_{\mathcal{L}}(M - M') \langle 1, \chi_0 \rangle$.

## Main declarations

* `Papers.arxiv_2202_10220.energyIntegrand_zero_mass_ge_neg_mul_sq`: pointwise algebraic lower
  bound for Equation (3.3).
* `Papers.arxiv_2202_10220.energyFormH1_posPartAbove_right_eq_self`: identity
  $\langle \mathcal{L} w, \chi_0 \rangle = \langle \mathcal{L} \chi_0, \chi_0 \rangle$ for
  $\chi_0 = (w - M')^+$.
* `Papers.arxiv_2202_10220.weakEllipticPairing_posPartAbove_ge_neg_mul_norm_sq`: Equation (3.3)
  (`main.tex:600-606`).
* `Papers.arxiv_2202_10220.norm_value_posPartAbove_sq_le_sub_mul_integral`: the $L^2$-to-$L^1$
  bound $\|\chi_0\|^2 \le (M - M')\langle 1, \chi_0 \rangle$ (`main.tex:613-614`).
* `Papers.arxiv_2202_10220.weakEllipticPairing_posPartAbove_ge_neg_mul_sub_mul_integral`:
  Lemma 3.2 (`main.tex:571-584`).
* `Papers.arxiv_2202_10220.normalizedPosPartAbove`: normalized truncation test function
  $\chi = (\int_\Omega \chi_0)^{-1} \chi_0$ (`main.tex:639`).
* `Papers.arxiv_2202_10220.weakEllipticPairing_normalizedPosPartAbove_ge_neg_mul_sub`:
  $\langle \mathcal{L} w, \chi \rangle \ge -C_{\mathcal{L}}(M - M')$ (`main.tex:640`).
* `Papers.arxiv_2202_10220.integral_reaction_mul_normalizedPosPartAbove_ge`:
  $\langle c u, \chi \rangle \ge -\lambda \langle u, \chi \rangle$ (`main.tex:648-650`).
* `Papers.arxiv_2202_10220.weakEllipticPairing_posPartAbove_add_robin_boundary_ge`: Section 4.1
  modified Lemma 3.2 for Neumann/Robin boundary conditions (`main.tex:723-732`).

## Source correspondence

* Lemma 3.2, Equations (3.2) and (3.3)
  (`main.tex:571-615`)
* Proof of Theorem 3.1 test-function normalization and reaction bound
  (`main.tex:633-668`)
* Section 4.1 Neumann and Robin boundary condition modification of Lemma 3.2
  (`main.tex:711-732`)
-/

public section

noncomputable section

namespace Papers.arxiv_2202_10220

open MeasureTheory Set Filter Topology TopologicalSpace RealInnerProductSpace TauCeti TauCeti.PDE
open scoped NNReal ENNReal

/-! ### 1. Pointwise Quadratic-Drift Lower Bound (`main.tex:600-606`) -/

/-- Pointwise intermediate Cauchy--Schwarz and drift-bound estimate from Equation (3.3)
(`main.tex:602-603`): if $\lambda_a \|g\|^2 \le g^T A g$ and
$\|b\|^2 \le 4 C_{\mathcal{L}} \lambda_a$ with $\lambda_a > 0$ and $C_{\mathcal{L}} \ge 0$, then
$\lambda_a \|g\|^2 - 2 (\lambda_a C_{\mathcal{L}})^{1/2} \|g\| |y|
\le \mathrm{energyIntegrand}\;A\;b\;0\;(y, g)\;(y, g)$. -/
theorem energyIntegrand_zero_mass_ge_quad_sub_two_sqrt {d : ℕ}
    {A : Matrix (Fin d) (Fin d) ℝ} {b g : EuclideanSpace ℝ (Fin d)}
    {lam_a C_L y : ℝ} (hlam : 0 < lam_a) (hCL : 0 ≤ C_L)
    (hA : lam_a * ‖g‖ ^ 2 ≤ A.toQuadraticForm' g)
    (hb : ‖b‖ ^ 2 ≤ 4 * C_L * lam_a) :
    lam_a * ‖g‖ ^ 2 - 2 * Real.sqrt (lam_a * C_L) * ‖g‖ * |y| ≤
      energyIntegrand A b 0 (y, g) (y, g) := by
  rw [energyIntegrand_self]
  dsimp only
  rw [zero_mul, add_zero]
  have hb_le : ‖b‖ ≤ 2 * Real.sqrt (lam_a * C_L) := by
    have hnonneg : 0 ≤ 2 * Real.sqrt (lam_a * C_L) := by positivity
    rw [← abs_of_nonneg (norm_nonneg b), ← abs_of_nonneg hnonneg, ← sq_le_sq]
    calc
      ‖b‖ ^ 2 ≤ 4 * C_L * lam_a := hb
      _ = 4 * (lam_a * C_L) := by ring
      _ = (2 * Real.sqrt (lam_a * C_L)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (mul_nonneg hlam.le hCL)]
        ring
  have hinner : -(2 * Real.sqrt (lam_a * C_L) * ‖g‖ * |y|) ≤ ⟪b, g⟫ * y := by
    refine neg_le_of_abs_le ?_
    calc
      |⟪b, g⟫ * y| = |⟪b, g⟫| * |y| := abs_mul _ _
      _ ≤ (‖b‖ * ‖g‖) * |y| := by
        gcongr
        exact abs_real_inner_le_norm b g
      _ ≤ (2 * Real.sqrt (lam_a * C_L) * ‖g‖) * |y| := by
        gcongr
  rw [sub_eq_add_neg]
  exact add_le_add hA hinner

/-- Pointwise quadratic completion of the square in Equation (3.3) (`main.tex:600-606`):
if $\lambda_a > 0$, $C_{\mathcal{L}} \ge 0$, $\lambda_a \|g\|^2 \le g^T A g$, and
$\|b\|^2 \le 4 C_{\mathcal{L}} \lambda_a$, then
$-C_{\mathcal{L}} y^2 \le \mathrm{energyIntegrand}\;A\;b\;0\;(y, g)\;(y, g)$. -/
theorem energyIntegrand_zero_mass_ge_neg_mul_sq {d : ℕ}
    {A : Matrix (Fin d) (Fin d) ℝ} {b g : EuclideanSpace ℝ (Fin d)}
    {lam_a C_L y : ℝ} (hlam : 0 < lam_a) (hCL : 0 ≤ C_L)
    (hA : lam_a * ‖g‖ ^ 2 ≤ A.toQuadraticForm' g)
    (hb : ‖b‖ ^ 2 ≤ 4 * C_L * lam_a) :
    -C_L * y ^ 2 ≤ energyIntegrand A b 0 (y, g) (y, g) := by
  refine le_trans ?_ (energyIntegrand_zero_mass_ge_quad_sub_two_sqrt hlam hCL hA hb)
  have hsq : 0 ≤ (Real.sqrt lam_a * ‖g‖ - Real.sqrt C_L * |y|) ^ 2 := sq_nonneg _
  have hexp :
      (Real.sqrt lam_a * ‖g‖ - Real.sqrt C_L * |y|) ^ 2 =
        lam_a * ‖g‖ ^ 2 - 2 * Real.sqrt (lam_a * C_L) * ‖g‖ * |y| + C_L * y ^ 2 := by
    calc
      (Real.sqrt lam_a * ‖g‖ - Real.sqrt C_L * |y|) ^ 2
        = (Real.sqrt lam_a) ^ 2 * ‖g‖ ^ 2 -
            2 * (Real.sqrt lam_a * Real.sqrt C_L) * ‖g‖ * |y| +
            (Real.sqrt C_L) ^ 2 * |y| ^ 2 := by ring
      _ = lam_a * ‖g‖ ^ 2 - 2 * Real.sqrt (lam_a * C_L) * ‖g‖ * |y| + C_L * y ^ 2 := by
        rw [Real.sq_sqrt hlam.le, Real.sq_sqrt hCL, ← Real.sqrt_mul hlam.le, sq_abs]
  linarith

/-! ### 2. Truncation $\chi_0 = (w - M')^+$ Properties and Equation (3.3) (`main.tex:587-615`) -/

/-- For $w \in H^1(\Omega)$ and $M' \ge 0$, the truncated function $\chi_0 = (w - M')^+$ is
nonnegative almost everywhere on $\Omega$ (`main.tex:591`). -/
theorem value_posPartAbove_nonneg_ae {d : ℕ}
    {mu : Measure (EuclideanSpace ℝ (Fin d))} [mu.IsAddHaarMeasure]
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    {M' : ℝ} (hM' : 0 ≤ M') (w : W1p mu Omega 2) :
    ∀ᵐ x ∂mu.restrict Omega,
      0 ≤ W1p.value (W1p.posPartAbove (by norm_num) hM' w) x := by
  filter_upwards [W1p.value_posPartAbove_ae (by norm_num) hM' w] with x hx
  rw [hx]
  exact le_max_right _ _

/-- For $w \in H^1(\Omega)$ and $0 \le M' \le M$, if $w \le M$ almost everywhere on $\Omega$, then
$\chi_0 = (w - M')^+ \le M - M'$ almost everywhere on $\Omega$ (`main.tex:591`). -/
theorem value_posPartAbove_le_sub_ae {d : ℕ}
    {mu : Measure (EuclideanSpace ℝ (Fin d))} [mu.IsAddHaarMeasure]
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    {M' M : ℝ} (hM' : 0 ≤ M') (hM'M : M' ≤ M) {w : W1p mu Omega 2}
    (hw_le : ∀ᵐ x ∂mu.restrict Omega, W1p.value w x ≤ M) :
    ∀ᵐ x ∂mu.restrict Omega,
      W1p.value (W1p.posPartAbove (by norm_num) hM' w) x ≤ M - M' := by
  filter_upwards [W1p.value_posPartAbove_ae (by norm_num) hM' w, hw_le] with x hx hwx
  rw [hx]
  exact max_le (sub_le_sub_right hwx M') (sub_nonneg.mpr hM'M)

/-- Outside the support set $\{x \in \Omega \mid M' < w(x)\}$, the truncated test function
$\chi_0 = (w - M')^+$ vanishes almost everywhere (`main.tex:588-590`). -/
theorem value_posPartAbove_eq_zero_ae_of_le {d : ℕ}
    {mu : Measure (EuclideanSpace ℝ (Fin d))} [mu.IsAddHaarMeasure]
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    {M' : ℝ} (hM' : 0 ≤ M') (w : W1p mu Omega 2) :
    ∀ᵐ x ∂mu.restrict Omega,
      W1p.value w x ≤ M' → W1p.value (W1p.posPartAbove (by norm_num) hM' w) x = 0 := by
  filter_upwards [W1p.value_posPartAbove_ae (by norm_num) hM' w] with x hx hle
  rw [hx, max_eq_right (sub_nonpos.mpr hle)]

/-- On the support set $\{x \in \Omega \mid M' < w(x)\}$, the truncated test function
$\chi_0 = (w - M')^+$ is strictly positive and equals $w(x) - M'$ almost everywhere
(`main.tex:588-590`). -/
theorem value_posPartAbove_eq_sub_ae_of_lt {d : ℕ}
    {mu : Measure (EuclideanSpace ℝ (Fin d))} [mu.IsAddHaarMeasure]
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    {M' : ℝ} (hM' : 0 ≤ M') (w : W1p mu Omega 2) :
    ∀ᵐ x ∂mu.restrict Omega,
      M' < W1p.value w x →
        W1p.value (W1p.posPartAbove (by norm_num) hM' w) x = W1p.value w x - M' := by
  filter_upwards [W1p.value_posPartAbove_ae (by norm_num) hM' w] with x hx hlt
  rw [hx, max_eq_left (sub_pos.mpr hlt).le]

/-- Pointwise almost-everywhere equality of the zero-mass energy integrand when the first argument
$w$ is replaced by $\chi_0 = (w - M')^+$ (`main.tex:592-601`): on $\{x \mid M' < w(x)\}$ we have
$\nabla \chi_0 = \nabla w$, while on $\{x \mid w(x) \le M'\}$ both $\chi_0 = 0$ and
$\nabla \chi_0 = 0$. -/
theorem energyIntegrand_posPartAbove_right_ae {d : ℕ}
    {mu : Measure (EuclideanSpace ℝ (Fin d))} [mu.IsAddHaarMeasure]
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (a : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (t : ℝ) {M' : ℝ} (hM' : 0 ≤ M') (w : W1p mu Omega 2) :
    ∀ᵐ x ∂mu.restrict Omega,
      energyIntegrand (a x t) (b x t) 0
        (jetField w x) (jetField (W1p.posPartAbove (by norm_num) hM' w) x) =
      energyIntegrand (a x t) (b x t) 0
        (jetField (W1p.posPartAbove (by norm_num) hM' w) x)
        (jetField (W1p.posPartAbove (by norm_num) hM' w) x) := by
  filter_upwards [W1p.value_posPartAbove_ae (by norm_num) hM' w,
    W1p.gradient_posPartAbove_ae (by norm_num) hM' w] with x hval hgrad
  rw [energyIntegrand_apply, energyIntegrand_apply]
  simp only [jetField_apply, massForm_apply, zero_mul, add_zero]
  by_cases hlt : M' < W1p.value w x
  · have hg : W1p.gradient (W1p.posPartAbove (by norm_num) hM' w) x = W1p.gradient w x := by
      rw [hgrad, indicator_of_mem hlt]
    rw [hg]
  · push Not at hlt
    have hv : W1p.value (W1p.posPartAbove (by norm_num) hM' w) x = 0 := by
      rw [hval, max_eq_right (sub_nonpos.mpr hlt)]
    have hg : W1p.gradient (W1p.posPartAbove (by norm_num) hM' w) x = 0 := by
      rw [hgrad, indicator_of_notMem (not_lt.mpr hlt)]
    rw [hv, hg]
    simp

/-- Because $\nabla \chi_0 = \nabla w$ on the support of $\chi_0 = (w - M')^+$ and the spatial
operator $\mathcal{L}(t)$ has zero mass term, the bilinear form satisfies
$\mathrm{energyFormH1}\;(a(\cdot, t))\;(b(\cdot, t))\;0\;w\;\chi_0 =
\mathrm{energyFormH1}\;(a(\cdot, t))\;(b(\cdot, t))\;0\;\chi_0\;\chi_0$ (`main.tex:600-601`). -/
theorem energyFormH1_posPartAbove_right_eq_self {d : ℕ}
    {mu : Measure (EuclideanSpace ℝ (Fin d))} [mu.IsAddHaarMeasure]
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (a : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (t : ℝ) {M' : ℝ} (hM' : 0 ≤ M') (w : W1p mu Omega 2) :
    energyFormH1 (fun x ↦ a x t) (fun x ↦ b x t) 0 w
      (W1p.posPartAbove (by norm_num) hM' w) =
    energyFormH1 (fun x ↦ a x t) (fun x ↦ b x t) 0
      (W1p.posPartAbove (by norm_num) hM' w)
      (W1p.posPartAbove (by norm_num) hM' w) := by
  rw [energyFormH1_def, energyFormH1_def]
  exact integral_congr_ae (energyIntegrand_posPartAbove_right_ae a b t hM' w)

/-- Version of `energyFormH1_posPartAbove_right_eq_self` written in terms of `weakEllipticPairing`:
$\langle \mathcal{L}(t) w, \chi_0 \rangle = \langle \mathcal{L}(t) \chi_0, \chi_0 \rangle$ for
$\chi_0 = (w - M')^+$. -/
theorem weakEllipticPairing_posPartAbove_right_eq_self {d : ℕ}
    {mu : Measure (EuclideanSpace ℝ (Fin d))} [mu.IsAddHaarMeasure]
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (a : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (t : ℝ) {M' : ℝ} (hM' : 0 ≤ M') (w : W1p mu Omega 2) :
    weakEllipticPairing a b t w (W1p.posPartAbove (by norm_num) hM' w) =
    weakEllipticPairing a b t (W1p.posPartAbove (by norm_num) hM' w)
      (W1p.posPartAbove (by norm_num) hM' w) := by
  rw [weakEllipticPairing_def, weakEllipticPairing_def]
  exact energyFormH1_posPartAbove_right_eq_self a b t hM' w

/-- Equation (3.3) (`main.tex:600-606`): for any $w \in H^1(\Omega)$ and
$M' \ge 0$, under the ellipticity and drift condition `IsEllipticDriftBounded` with constant
$C_{\mathcal{L}}$, the truncated test function $\chi_0 = (w - M')^+$ satisfies
$\langle \mathcal{L}(t) w, \chi_0 \rangle \ge -C_{\mathcal{L}} \|\chi_0\|_{L^2(\Omega)}^2$. -/
theorem weakEllipticPairing_posPartAbove_ge_neg_mul_norm_sq {d : ℕ}
    {mu : Measure (EuclideanSpace ℝ (Fin d))} [mu.IsAddHaarMeasure]
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    {a : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin d) ℝ}
    {b : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {C_L t M' : ℝ} (hM' : 0 ≤ M')
    (hL : IsEllipticDriftBounded mu Omega (fun x ↦ a x t) (fun x ↦ b x t) C_L)
    (w : W1p mu Omega 2) :
    -C_L * ‖W1p.value (W1p.posPartAbove (by norm_num) hM' w)‖ ^ 2 ≤
      weakEllipticPairing a b t w (W1p.posPartAbove (by norm_num) hM' w) := by
  set χ₀ := W1p.posPartAbove (by norm_num) hM' w
  rw [weakEllipticPairing_posPartAbove_right_eq_self, weakEllipticPairing_def, energyFormH1_def,
    ← W1p.integral_value_sq_eq_norm_value_sq χ₀, ← integral_const_mul]
  have hint_lhs : Integrable (fun x ↦ -C_L * W1p.value χ₀ x ^ 2) (mu.restrict Omega) :=
    ((Lp.memLp (W1p.value χ₀)).integrable_sq).const_mul (-C_L)
  have hint_rhs :
      Integrable (fun x ↦ energyIntegrand (a x t) (b x t) 0 (jetField χ₀ x) (jetField χ₀ x))
        (mu.restrict Omega) :=
    integrable_energyIntegrand_jetField hL.memLp_energyIntegrand χ₀ χ₀
  refine integral_mono_ae hint_lhs hint_rhs ?_
  filter_upwards [hL.ae_elliptic_drift] with x ⟨lam_a, hlam, hA, hb⟩
  rw [jetField_apply]
  exact energyIntegrand_zero_mass_ge_neg_mul_sq hlam hL.c_nonneg
    (hA (W1p.gradient χ₀ x)) hb

/-- The $L^2$-to-$L^1$ bound at the end of the proof of Lemma 3.2 (`main.tex:613-614`): if
$0 \le M' \le M$ and $w \le M$ almost everywhere on $\Omega$, then for $\chi_0 = (w - M')^+$,
$\|\chi_0\|_{L^2(\Omega)}^2 = \langle \chi_0, \chi_0 \rangle
\le (M - M') \langle 1, \chi_0 \rangle$. -/
theorem norm_value_posPartAbove_sq_le_sub_mul_integral {d : ℕ}
    {mu : Measure (EuclideanSpace ℝ (Fin d))} [mu.IsAddHaarMeasure]
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    [IsFiniteMeasure (mu.restrict Omega)]
    {w : W1p mu Omega 2} {M' M : ℝ} (hM' : 0 ≤ M') (hM'M : M' ≤ M)
    (hw_le : ∀ᵐ x ∂mu.restrict Omega, W1p.value w x ≤ M) :
    ‖W1p.value (W1p.posPartAbove (by norm_num) hM' w)‖ ^ 2 ≤
      (M - M') * ∫ x in Omega, W1p.value (W1p.posPartAbove (by norm_num) hM' w) x ∂mu := by
  set χ₀ := W1p.posPartAbove (by norm_num) hM' w
  rw [← W1p.integral_value_sq_eq_norm_value_sq χ₀, ← integral_const_mul]
  have hint_sq : Integrable (fun x ↦ W1p.value χ₀ x ^ 2) (mu.restrict Omega) :=
    (Lp.memLp (W1p.value χ₀)).integrable_sq
  have hint_l1 : Integrable (fun x ↦ (M - M') * W1p.value χ₀ x) (mu.restrict Omega) :=
    ((Lp.memLp (W1p.value χ₀)).integrable one_le_two).const_mul (M - M')
  refine integral_mono_ae hint_sq hint_l1 ?_
  filter_upwards [value_posPartAbove_nonneg_ae hM' w,
    value_posPartAbove_le_sub_ae hM' hM'M hw_le] with x h0 hle
  rw [sq]
  exact mul_le_mul_of_nonneg_right hle h0

/-! ### 3. Lemma 3.2 and Normalized Test Function $\chi$ -/

/-- Interior elliptic lower bound of Lemma 3.2 without boundary constraints on $w$
(`main.tex:578-580, 723-726`): if $0 \le M' \le M$ and $w \le M$ almost everywhere on $\Omega$,
then $\chi_0 = (w - M')^+$ satisfies
$\langle \mathcal{L}(t) w, \chi_0 \rangle \ge -C_{\mathcal{L}}(M - M') \int_\Omega \chi_0\,d\mu$. -/
theorem weakEllipticPairing_posPartAbove_ge_of_ae_le {d : ℕ}
    {mu : Measure (EuclideanSpace ℝ (Fin d))} [mu.IsAddHaarMeasure]
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    [IsFiniteMeasure (mu.restrict Omega)]
    {a : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin d) ℝ}
    {b : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {C_L t M' M : ℝ} (hM' : 0 ≤ M') (hM'M : M' ≤ M)
    (hL : IsEllipticDriftBounded mu Omega (fun x ↦ a x t) (fun x ↦ b x t) C_L)
    {w : W1p mu Omega 2}
    (hw_le : ∀ᵐ x ∂mu.restrict Omega, W1p.value w x ≤ M) :
    -C_L * (M - M') * ∫ x in Omega, W1p.value (W1p.posPartAbove (by norm_num) hM' w) x ∂mu ≤
      weakEllipticPairing a b t w (W1p.posPartAbove (by norm_num) hM' w) := by
  set χ₀ := W1p.posPartAbove (by norm_num) hM' w
  have h1 := weakEllipticPairing_posPartAbove_ge_neg_mul_norm_sq hM' hL w
  have h2 := norm_value_posPartAbove_sq_le_sub_mul_integral hM' hM'M hw_le
  have h3 :
      -C_L * (M - M') * ∫ x in Omega, W1p.value χ₀ x ∂mu ≤ -C_L * ‖W1p.value χ₀‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left h2 hL.c_nonneg
    linarith
  exact h3.trans h1

/-- **Lemma 3.2** (Equation (3.2), `main.tex:571-584`):
if $w \in H^1(\Omega)$ satisfies $w \le 0$ on $\partial\Omega$ (`IsWeakBoundaryNonpos w`) and
$w \le M$ almost everywhere on $\Omega$ with $0 \le M' \le M$, then $\chi_0 = (w - M')^+$ belongs
to $H^1_0(\Omega)$ and satisfies
$\langle \mathcal{L}(t) w, \chi_0 \rangle
\ge -C_{\mathcal{L}}(M - M') \langle 1, \chi_0 \rangle$. -/
theorem weakEllipticPairing_posPartAbove_ge_neg_mul_sub_mul_integral {d : ℕ}
    {mu : Measure (EuclideanSpace ℝ (Fin d))} [mu.IsAddHaarMeasure]
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    [IsFiniteMeasure (mu.restrict Omega)]
    {a : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin d) ℝ}
    {b : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {C_L t M' M : ℝ} (hM' : 0 ≤ M') (hM'M : M' ≤ M)
    (hL : IsEllipticDriftBounded mu Omega (fun x ↦ a x t) (fun x ↦ b x t) C_L)
    {w : W1p mu Omega 2} (hw_bdry : IsWeakBoundaryNonpos w)
    (hw_le : ∀ᵐ x ∂mu.restrict Omega, W1p.value w x ≤ M) :
    W1p.posPartAbove (by norm_num) hM' w ∈ w1p0Submodule mu Omega 2 ∧
    -C_L * (M - M') * ∫ x in Omega, W1p.value (W1p.posPartAbove (by norm_num) hM' w) x ∂mu ≤
      weakEllipticPairing a b t w (W1p.posPartAbove (by norm_num) hM' w) :=
  ⟨hw_bdry.posPartAbove_mem_w1p0Submodule hM',
    weakEllipticPairing_posPartAbove_ge_of_ae_le hM' hM'M hL hw_le⟩

/-- The integral $\langle 1, \chi_0 \rangle = \int_\Omega \chi_0\,d\mu$ of $\chi_0 = (w - M')^+$
is always nonnegative. -/
theorem integral_value_posPartAbove_nonneg {d : ℕ}
    {mu : Measure (EuclideanSpace ℝ (Fin d))} [mu.IsAddHaarMeasure]
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    {M' : ℝ} (hM' : 0 ≤ M') (w : W1p mu Omega 2) :
    0 ≤ ∫ x in Omega, W1p.value (W1p.posPartAbove (by norm_num) hM' w) x ∂mu :=
  integral_nonneg_of_ae (value_posPartAbove_nonneg_ae hM' w)

/-- If the exceedance set $\Omega_0 = \{x \in \Omega \mid M' < w(x)\}$ has positive measure, then
$\langle 1, \chi_0 \rangle = \int_\Omega \chi_0\,d\mu > 0$ (`main.tex:590, 636-639`). -/
theorem integral_value_posPartAbove_pos_of_measure_ne_zero {d : ℕ}
    {mu : Measure (EuclideanSpace ℝ (Fin d))} [mu.IsAddHaarMeasure]
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    [IsFiniteMeasure (mu.restrict Omega)]
    {M' : ℝ} (hM' : 0 ≤ M') {w : W1p mu Omega 2}
    (hsupp : mu.restrict Omega {x | M' < W1p.value w x} ≠ 0) :
    0 < ∫ x in Omega, W1p.value (W1p.posPartAbove (by norm_num) hM' w) x ∂mu := by
  set χ₀ := W1p.posPartAbove (by norm_num) hM' w
  have hint : Integrable (W1p.value χ₀) (mu.restrict Omega) :=
    (Lp.memLp (W1p.value χ₀)).integrable one_le_two
  rw [integral_pos_iff_support_of_nonneg_ae (value_posPartAbove_nonneg_ae hM' w) hint]
  have hae :
      (Function.support (W1p.value χ₀) : Set (EuclideanSpace ℝ (Fin d))) =ᵐ[mu.restrict Omega]
        {x | M' < W1p.value w x} := by
    filter_upwards [W1p.value_posPartAbove_ae (by norm_num) hM' w] with x hx
    change W1p.value χ₀ x ≠ 0 ↔ M' < W1p.value w x
    rw [hx]
    constructor
    · intro hne
      by_contra hle
      push Not at hle
      exact hne (max_eq_right (sub_nonpos.mpr hle))
    · intro hlt
      exact (lt_max_of_lt_left (sub_pos.mpr hlt)).ne'
  rw [measure_congr hae]
  exact pos_iff_ne_zero.mpr hsupp

private lemma bddBelow_null_gt_of_ne_zero {α : Type*} [MeasurableSpace α]
    {ν : Measure α} (hν : ν ≠ 0) (f : α → ℝ) :
    BddBelow {a : ℝ | ν {x | a < f x} = 0} := by
  have huniv : (Set.univ : Set α) = ⋃ n : ℕ, {x | -(n : ℝ) < f x} := by
    ext x
    simp only [Set.mem_univ, Set.mem_iUnion, true_iff]
    obtain ⟨n, hn⟩ := exists_nat_gt (-f x)
    exact ⟨n, show -(n : ℝ) < f x by linarith⟩
  have hex : ∃ n : ℕ, ν {x | -(n : ℝ) < f x} ≠ 0 := by
    by_contra hnull
    push Not at hnull
    apply hν
    rw [← Measure.measure_univ_eq_zero, huniv, measure_iUnion_null hnull]
  obtain ⟨n, hn⟩ := hex
  refine ⟨-(n : ℝ), fun a ha ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  exact hn (measure_mono_null (fun _ hx ↦ lt_trans hlt hx) ha)

/-- If $f \le 0$ $\nu$-almost everywhere, then $\mathrm{ess\,sup}_\nu f \le 0$. -/
theorem essSup_nonpos_of_ae_nonpos {α : Type*} [MeasurableSpace α]
    (ν : Measure α) {f : α → ℝ} (hf : ∀ᵐ x ∂ν, f x ≤ 0) :
    essSup f ν ≤ 0 := by
  rcases eq_or_ne ν 0 with rfl | hν
  · simp [essSup_eq_sInf]
  · rw [essSup_eq_sInf]
    exact csInf_le (bddBelow_null_gt_of_ne_zero hν f)
      (by change ν {x | 0 < f x} = 0; simpa only [not_le] using ae_iff.mp hf)

/-- If $M' < \mathrm{ess\,sup}_\Omega w$, then the exceedance set
$\{x \in \Omega \mid M' < w(x)\}$ has positive measure (`main.tex:575, 590`). -/
theorem measure_lt_value_ne_zero_of_lt_essSup {d : ℕ}
    {mu : Measure (EuclideanSpace ℝ (Fin d))} [mu.IsAddHaarMeasure]
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    {M' : ℝ} (hM' : 0 ≤ M') {w : W1p mu Omega 2}
    (hlt : M' < essSup (W1p.value w) (mu.restrict Omega)) :
    mu.restrict Omega {x | M' < W1p.value w x} ≠ 0 := by
  intro hzero
  have hle : essSup (W1p.value w) (mu.restrict Omega) ≤ M' := by
    rcases eq_or_ne (mu.restrict Omega) 0 with hμ0 | hμne
    · simpa [hμ0, essSup_eq_sInf] using hM'
    · rw [essSup_eq_sInf]
      exact csInf_le (bddBelow_null_gt_of_ne_zero hμne _) hzero
  exact hlt.not_ge hle

/-- If $0 \le M' < \mathrm{ess\,sup}_\Omega w$, then
$\langle 1, \chi_0 \rangle = \int_\Omega \chi_0\,d\mu > 0$ (`main.tex:575, 639`). -/
theorem integral_value_posPartAbove_pos_of_lt_essSup {d : ℕ}
    {mu : Measure (EuclideanSpace ℝ (Fin d))} [mu.IsAddHaarMeasure]
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    [IsFiniteMeasure (mu.restrict Omega)]
    {M' : ℝ} (hM' : 0 ≤ M') {w : W1p mu Omega 2}
    (hlt : M' < essSup (W1p.value w) (mu.restrict Omega)) :
    0 < ∫ x in Omega, W1p.value (W1p.posPartAbove (by norm_num) hM' w) x ∂mu :=
  integral_value_posPartAbove_pos_of_measure_ne_zero hM'
    (measure_lt_value_ne_zero_of_lt_essSup hM' hlt)

/-- The normalized truncation test function
$\chi := \chi_0 / \langle 1, \chi_0 \rangle
= (\int_\Omega \chi_0\,d\mu)^{-1} \chi_0 \in H^1(\Omega)$
used in the proof of Theorem 3.1 (`main.tex:639`). -/
def normalizedPosPartAbove {d : ℕ}
    {mu : Measure (EuclideanSpace ℝ (Fin d))} [mu.IsAddHaarMeasure]
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    {M' : ℝ} (hM' : 0 ≤ M') (w : W1p mu Omega 2) : W1p mu Omega 2 :=
  (∫ x in Omega, W1p.value (W1p.posPartAbove (by norm_num) hM' w) x ∂mu)⁻¹ •
    W1p.posPartAbove (by norm_num) hM' w

theorem normalizedPosPartAbove_def {d : ℕ}
    {mu : Measure (EuclideanSpace ℝ (Fin d))} [mu.IsAddHaarMeasure]
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    {M' : ℝ} (hM' : 0 ≤ M') (w : W1p mu Omega 2) :
    normalizedPosPartAbove hM' w =
      (∫ x in Omega, W1p.value (W1p.posPartAbove (by norm_num) hM' w) x ∂mu)⁻¹ •
        W1p.posPartAbove (by norm_num) hM' w := by
  rfl

/-- If $w \le 0$ on $\partial\Omega$, then the normalized truncation test function
$\chi = \chi_0 / \langle 1, \chi_0 \rangle$ belongs to $H^1_0(\Omega)$ (`main.tex:639, 647`). -/
theorem IsWeakBoundaryNonpos.normalizedPosPartAbove_mem_w1p0Submodule {d : ℕ}
    {mu : Measure (EuclideanSpace ℝ (Fin d))} [mu.IsAddHaarMeasure]
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    {w : W1p mu Omega 2} (hw : IsWeakBoundaryNonpos w) {M' : ℝ} (hM' : 0 ≤ M') :
    normalizedPosPartAbove hM' w ∈ w1p0Submodule mu Omega 2 :=
  Submodule.smul_mem _ _ (hw.posPartAbove_mem_w1p0Submodule hM')

/-- The normalized truncation test function $\chi = \chi_0 / \langle 1, \chi_0 \rangle$ is
nonnegative almost everywhere on $\Omega$ (`main.tex:647`). -/
theorem value_normalizedPosPartAbove_nonneg_ae {d : ℕ}
    {mu : Measure (EuclideanSpace ℝ (Fin d))} [mu.IsAddHaarMeasure]
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    {M' : ℝ} (hM' : 0 ≤ M') (w : W1p mu Omega 2) :
    ∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value (normalizedPosPartAbove hM' w) x := by
  have hI : 0 ≤ (∫ x in Omega, W1p.value (W1p.posPartAbove (by norm_num) hM' w) x ∂mu)⁻¹ :=
    inv_nonneg.mpr (integral_value_posPartAbove_nonneg hM' w)
  filter_upwards [W1p.value_smul_ae
      (∫ x in Omega, W1p.value (W1p.posPartAbove (by norm_num) hM' w) x ∂mu)⁻¹
      (W1p.posPartAbove (by norm_num) hM' w),
    value_posPartAbove_nonneg_ae hM' w] with x hsmul h0
  rw [normalizedPosPartAbove_def, hsmul, Pi.smul_apply, smul_eq_mul]
  exact mul_nonneg hI h0

/-- Outside the support set $\Omega_0 = \{x \in \Omega \mid M' < w(x)\}$, the normalized test
function $\chi$ vanishes almost everywhere (`main.tex:636-639`). -/
theorem value_normalizedPosPartAbove_eq_zero_ae_of_le {d : ℕ}
    {mu : Measure (EuclideanSpace ℝ (Fin d))} [mu.IsAddHaarMeasure]
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    {M' : ℝ} (hM' : 0 ≤ M') (w : W1p mu Omega 2) :
    ∀ᵐ x ∂mu.restrict Omega,
      W1p.value w x ≤ M' → W1p.value (normalizedPosPartAbove hM' w) x = 0 := by
  filter_upwards [W1p.value_smul_ae
      (∫ x in Omega, W1p.value (W1p.posPartAbove (by norm_num) hM' w) x ∂mu)⁻¹
      (W1p.posPartAbove (by norm_num) hM' w),
    value_posPartAbove_eq_zero_ae_of_le hM' w] with x hsmul hzero hle
  rw [normalizedPosPartAbove_def, hsmul, Pi.smul_apply, smul_eq_mul, hzero hle, mul_zero]

/-- When the exceedance set $\{x \in \Omega \mid M' < w(x)\}$ has positive measure, the normalized
test function $\chi = \chi_0 / \langle 1, \chi_0 \rangle$ has unit integral
$\langle 1, \chi \rangle = \int_\Omega \chi\,d\mu = 1$ (`main.tex:639, 663`). -/
theorem integral_value_normalizedPosPartAbove {d : ℕ}
    {mu : Measure (EuclideanSpace ℝ (Fin d))} [mu.IsAddHaarMeasure]
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    [IsFiniteMeasure (mu.restrict Omega)]
    {M' : ℝ} (hM' : 0 ≤ M') {w : W1p mu Omega 2}
    (hsupp : mu.restrict Omega {x | M' < W1p.value w x} ≠ 0) :
    ∫ x in Omega, W1p.value (normalizedPosPartAbove hM' w) x ∂mu = 1 := by
  set χ₀ := W1p.posPartAbove (by norm_num) hM' w
  have hpos := integral_value_posPartAbove_pos_of_measure_ne_zero hM' hsupp
  have hcongr :
      ∫ x in Omega, W1p.value (normalizedPosPartAbove hM' w) x ∂mu =
        (∫ x in Omega, W1p.value χ₀ x ∂mu)⁻¹ * ∫ x in Omega, W1p.value χ₀ x ∂mu := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [W1p.value_smul_ae (∫ x in Omega, W1p.value χ₀ x ∂mu)⁻¹ χ₀] with x hsmul
    rw [normalizedPosPartAbove_def, hsmul, Pi.smul_apply, smul_eq_mul]
  rw [hcongr, inv_mul_cancel₀ hpos.ne']

/-- Elliptic pairing lower bound for the normalized test function
$\chi = \chi_0 / \langle 1, \chi_0 \rangle$ (`main.tex:639-641`): if $0 \le M' \le M$ and
$w \le M$ almost everywhere on $\Omega$, then
$\langle \mathcal{L}(t) w, \chi \rangle \ge -C_{\mathcal{L}}(M - M')$. -/
theorem weakEllipticPairing_normalizedPosPartAbove_ge_neg_mul_sub {d : ℕ}
    {mu : Measure (EuclideanSpace ℝ (Fin d))} [mu.IsAddHaarMeasure]
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    [IsFiniteMeasure (mu.restrict Omega)]
    {a : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin d) ℝ}
    {b : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {C_L t M' M : ℝ} (hM' : 0 ≤ M') (hM'M : M' ≤ M)
    (hL : IsEllipticDriftBounded mu Omega (fun x ↦ a x t) (fun x ↦ b x t) C_L)
    {w : W1p mu Omega 2}
    (hw_le : ∀ᵐ x ∂mu.restrict Omega, W1p.value w x ≤ M) :
    -C_L * (M - M') ≤ weakEllipticPairing a b t w (normalizedPosPartAbove hM' w) := by
  rw [normalizedPosPartAbove_def, weakEllipticPairing_smul_right]
  set χ₀ := W1p.posPartAbove (by norm_num) hM' w
  set I := ∫ x in Omega, W1p.value χ₀ x ∂mu
  have hI : 0 ≤ I := integral_value_posPartAbove_nonneg hM' w
  rcases hI.eq_or_lt with hI0 | hIpos
  · rw [← hI0, inv_zero, zero_mul]
    have h1 : 0 ≤ C_L * (M - M') := mul_nonneg hL.c_nonneg (sub_nonneg.mpr hM'M)
    linarith
  · have hbound := weakEllipticPairing_posPartAbove_ge_of_ae_le hM' hM'M hL hw_le
    have hmul := mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr hIpos.le)
    calc
      -C_L * (M - M') = I⁻¹ * (-C_L * (M - M') * I) := by
        field_simp [hIpos.ne']
      _ ≤ I⁻¹ * weakEllipticPairing a b t w χ₀ := hmul

/-- Lower bound $\hat v(t_0) = \langle w, \chi \rangle \ge M'$ from `main.tex:663-666`: since
$w > M'$ on the support $\Omega_0$ of $\chi$ and $\int_\Omega \chi\,d\mu = 1$ with $\chi \ge 0$,
we have $\int_\Omega w(x) \chi(x)\,d\mu \ge M'$. -/
theorem le_integral_mul_value_normalizedPosPartAbove {d : ℕ}
    {mu : Measure (EuclideanSpace ℝ (Fin d))} [mu.IsAddHaarMeasure]
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    [IsFiniteMeasure (mu.restrict Omega)]
    {M' : ℝ} (hM' : 0 ≤ M') {w : W1p mu Omega 2}
    (hsupp : mu.restrict Omega {x | M' < W1p.value w x} ≠ 0) :
    M' ≤ ∫ x in Omega, W1p.value w x * W1p.value (normalizedPosPartAbove hM' w) x ∂mu := by
  set χ := normalizedPosPartAbove hM' w
  have h1 : M' = ∫ x in Omega, M' * W1p.value χ x ∂mu := by
    rw [integral_const_mul, integral_value_normalizedPosPartAbove hM' hsupp, mul_one]
  rw [h1]
  have hint_lhs : Integrable (fun x ↦ M' * W1p.value χ x) (mu.restrict Omega) :=
    ((Lp.memLp (W1p.value χ)).integrable one_le_two).const_mul M'
  have hint_rhs : Integrable (fun x ↦ W1p.value w x * W1p.value χ x) (mu.restrict Omega) :=
    (Lp.memLp (W1p.value w)).integrable_mul (Lp.memLp (W1p.value χ))
  refine integral_mono_ae hint_lhs hint_rhs ?_
  filter_upwards [value_normalizedPosPartAbove_nonneg_ae hM' w,
    value_normalizedPosPartAbove_eq_zero_ae_of_le hM' w] with x hχ_nonneg hχ_zero
  by_cases hlt : M' < W1p.value w x
  · exact mul_le_mul_of_nonneg_right hlt.le hχ_nonneg
  · push Not at hlt
    rw [hχ_zero hlt, mul_zero, mul_zero]

/-- Reaction-term lower bound (`main.tex:648-650`): if $c(x) \ge -\lambda$ almost everywhere on
$\Omega$ and $u(x) \ge 0$ almost everywhere on the support set $\Omega_0 = \{x \mid M' < w(x)\}$
of $\chi = \chi_0 / \langle 1, \chi_0 \rangle$, then
$\int_\Omega c(x) u(x) \chi(x)\,d\mu \ge -\lambda \int_\Omega u(x) \chi(x)\,d\mu$. -/
theorem integral_reaction_mul_normalizedPosPartAbove_ge {d : ℕ}
    {mu : Measure (EuclideanSpace ℝ (Fin d))} [mu.IsAddHaarMeasure]
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    {M' lam : ℝ} (hM' : 0 ≤ M') {w u : W1p mu Omega 2}
    {c : EuclideanSpace ℝ (Fin d) → ℝ}
    (hc_int : Integrable (fun x ↦ c x * W1p.value u x * W1p.value (normalizedPosPartAbove hM' w) x)
      (mu.restrict Omega))
    (hc_ge : ∀ᵐ x ∂mu.restrict Omega, -lam ≤ c x)
    (hu_nonneg : ∀ᵐ x ∂mu.restrict Omega, M' < W1p.value w x → 0 ≤ W1p.value u x) :
    -lam * ∫ x in Omega, W1p.value u x * W1p.value (normalizedPosPartAbove hM' w) x ∂mu ≤
      ∫ x in Omega, c x * W1p.value u x * W1p.value (normalizedPosPartAbove hM' w) x ∂mu := by
  set χ := normalizedPosPartAbove hM' w
  rw [← integral_const_mul]
  have hint_lhs :
      Integrable (fun x ↦ -lam * (W1p.value u x * W1p.value χ x)) (mu.restrict Omega) :=
    ((Lp.memLp (W1p.value u)).integrable_mul (Lp.memLp (W1p.value χ))).const_mul (-lam)
  refine integral_mono_ae hint_lhs hc_int ?_
  filter_upwards [hc_ge, hu_nonneg, value_normalizedPosPartAbove_nonneg_ae hM' w,
    value_normalizedPosPartAbove_eq_zero_ae_of_le hM' w] with x hcx hux hχ_nonneg hχ_zero
  by_cases hlt : M' < W1p.value w x
  · have huχ : 0 ≤ W1p.value u x * W1p.value χ x := mul_nonneg (hux hlt) hχ_nonneg
    calc
      -lam * (W1p.value u x * W1p.value χ x) ≤ c x * (W1p.value u x * W1p.value χ x) :=
        mul_le_mul_of_nonneg_right hcx huχ
      _ = c x * W1p.value u x * W1p.value χ x := by ring
  · push Not at hlt
    rw [hχ_zero hlt]
    simp

/-! ### 4. Section 4.1 Modified Lemma 3.2 for Neumann/Robin Boundary Conditions -/

/-- Pointwise nonnegativity of the Robin boundary integrand $(g w)\chi_0$ on $\partial\Omega$
(`main.tex:730-731`): for any $g \ge 0$, $M' \ge 0$, and real trace value $y = w(x)$, the product
$g \cdot y \cdot \max(y - M', 0)$ is nonnegative (since either $y \le M'$ and $\max(y - M', 0) = 0$,
or $y > M' \ge 0$ and all three factors are nonnegative). -/
theorem robin_boundary_integrand_posPartAbove_nonneg
    {g y M' : ℝ} (hg : 0 ≤ g) (hM' : 0 ≤ M') :
    0 ≤ g * y * max (y - M') 0 := by
  by_cases hle : y ≤ M'
  · rw [max_eq_right (sub_nonpos.mpr hle), mul_zero]
  · push Not at hle
    have hy : 0 ≤ y := hM'.trans hle.le
    have hmax : 0 ≤ max (y - M') 0 := le_max_right _ _
    exact mul_nonneg (mul_nonneg hg hy) hmax

/-- Integral nonnegativity of the Robin boundary term $\int_{\partial\Omega} (g w)\chi_0 \ge 0$
(`main.tex:730-731`) for any boundary measure $\mu_{\partial\Omega}$, nonnegative weight
$g \ge 0$, and boundary trace $w_{\partial\Omega}$ where $\chi_0 = (w - M')^+$ has trace
$\max(w_{\partial\Omega} - M', 0)$. -/
theorem integral_robin_boundary_posPartAbove_nonneg {d : ℕ}
    (mu_bdry : Measure (EuclideanSpace ℝ (Fin d)))
    {g w_bdry χ₀_bdry : EuclideanSpace ℝ (Fin d) → ℝ} {M' : ℝ} (hM' : 0 ≤ M')
    (hg : ∀ᵐ x ∂mu_bdry, 0 ≤ g x)
    (hχ₀ : ∀ᵐ x ∂mu_bdry, χ₀_bdry x = max (w_bdry x - M') 0) :
    0 ≤ ∫ x, g x * w_bdry x * χ₀_bdry x ∂mu_bdry := by
  refine integral_nonneg_of_ae ?_
  filter_upwards [hg, hχ₀] with x hgx hχx
  rw [hχx]
  exact robin_boundary_integrand_posPartAbove_nonneg hgx hM'

/-- **Section 4.1 Modified Lemma 3.2 for Neumann/Robin Boundary Conditions** (`main.tex:723-732`):
when the Dirichlet boundary condition $w \le 0$ on $\partial\Omega$ is dropped, integration by
parts of $\langle \mathcal{L}(t) w, \chi_0 \rangle$ yields the interior energy pairing
`weakEllipticPairing a b t w χ₀` plus $\int_{\partial\Omega} (-\mathcal{B} w)\chi_0$. Adding the
Robin boundary integral $\int_{\partial\Omega} (\mathcal{B} w + g w)\chi_0$ with $g \ge 0$ cancels
the conormal flux term $\mathcal{B} w$ and leaves the nonnegative term
$\int_{\partial\Omega} (g w)\chi_0 \ge 0$, yielding
$(\langle \mathcal{L}(t) w, \chi_0 \rangle_{\mathrm{interior}}
- \int_{\partial\Omega} (\mathcal{B} w)\chi_0)
+ \int_{\partial\Omega} (\mathcal{B} w + g w)\chi_0
\ge -C_{\mathcal{L}}(M - M') \langle 1, \chi_0 \rangle$. -/
theorem weakEllipticPairing_posPartAbove_add_robin_boundary_ge {d : ℕ}
    {mu : Measure (EuclideanSpace ℝ (Fin d))} [mu.IsAddHaarMeasure]
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    [IsFiniteMeasure (mu.restrict Omega)]
    (mu_bdry : Measure (EuclideanSpace ℝ (Fin d)))
    {a : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin d) ℝ}
    {b : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {C_L t M' M : ℝ} (hM' : 0 ≤ M') (hM'M : M' ≤ M)
    (hL : IsEllipticDriftBounded mu Omega (fun x ↦ a x t) (fun x ↦ b x t) C_L)
    {w : W1p mu Omega 2}
    (hw_le : ∀ᵐ x ∂mu.restrict Omega, W1p.value w x ≤ M)
    {Bw g w_bdry χ₀_bdry : EuclideanSpace ℝ (Fin d) → ℝ}
    (hBw_int : Integrable (fun x ↦ Bw x * χ₀_bdry x) mu_bdry)
    (hgw_int : Integrable (fun x ↦ g x * w_bdry x * χ₀_bdry x) mu_bdry)
    (hg : ∀ᵐ x ∂mu_bdry, 0 ≤ g x)
    (hχ₀ : ∀ᵐ x ∂mu_bdry, χ₀_bdry x = max (w_bdry x - M') 0) :
    -C_L * (M - M') * ∫ x in Omega, W1p.value (W1p.posPartAbove (by norm_num) hM' w) x ∂mu ≤
      (weakEllipticPairing a b t w (W1p.posPartAbove (by norm_num) hM' w) -
        ∫ x, Bw x * χ₀_bdry x ∂mu_bdry) +
      ∫ x, (Bw x + g x * w_bdry x) * χ₀_bdry x ∂mu_bdry := by
  have hsplit :
      ∫ x, (Bw x + g x * w_bdry x) * χ₀_bdry x ∂mu_bdry =
        (∫ x, Bw x * χ₀_bdry x ∂mu_bdry) + ∫ x, g x * w_bdry x * χ₀_bdry x ∂mu_bdry := by
    have hfun :
        (fun x ↦ (Bw x + g x * w_bdry x) * χ₀_bdry x) =
          (fun x ↦ Bw x * χ₀_bdry x + g x * w_bdry x * χ₀_bdry x) := by
      ext x
      ring
    rw [hfun, integral_add hBw_int hgw_int]
  have hinner := weakEllipticPairing_posPartAbove_ge_of_ae_le hM' hM'M hL hw_le
  have hrobin := integral_robin_boundary_posPartAbove_nonneg mu_bdry hM' hg hχ₀
  linarith

end Papers.arxiv_2202_10220
