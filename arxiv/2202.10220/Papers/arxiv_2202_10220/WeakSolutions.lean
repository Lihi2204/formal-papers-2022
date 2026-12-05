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

public import Papers.arxiv_2202_10220.StrongSolutions
public import Papers.arxiv_2202_10220.WeakTruncation

/-!
# Maximum Principle for Weak Solutions (`arXiv:2202.10220v1`, Section 3)

This module formalizes Theorem 3.1 and its proof in Section 3 of Natalia
Kopteva, *Maximum principle for time-fractional parabolic equations with a reaction coefficient of
arbitrary sign* (`arXiv:2202.10220v1`):

1. **Test-function projection estimates (`spatialPairing`, `spatialPairing_exp_smul`,
   `le_expRescale_spatialPairing_of_ae_le_on_support`,
   `neg_sub_le_expRescale_spatialPairing_sub`,
   `abs_expRescale_spatialPairing_sub_le`)**: properties of the scalar projection
   $v(t) = \langle u(\cdot, t), \chi \rangle$ and its exponential rescaling
   $\hat v(t) = \langle \hat u(\cdot, t), \chi \rangle = e^{-\mu t} v(t)$ against a nonnegative
   normalized test function $\chi \in H^1_0(\Omega)$ with $\int_\Omega \chi\,d\mu = 1$.
2. **Equation (3.4) (`caputoTimeDeriv_spatialPairing_sub_lambda_le`)**:
   combining Lemma 3.2 and the weak differential inequality at a positive
   essential-supremum point $t_0 \in (0, T]$ of $\hat u$ yields
   $D_t^\alpha v(t_0) - \lambda v(t_0) \le e^{\mu t_0} \varepsilon C_{\mathcal{L}}$ and
   $v(0) \le 0$.
3. **Perturbed fractional integral estimate and $\varepsilon \to 0^+$ limit
   (`luchkoOmega_mul_expRescale_add_integral_le`, `perturbed_luchkoOmega_estimate`,
   `nonpos_of_perturbed_luchkoOmega_estimate`)**: splitting the Luchko kernel integral at
   $t_0 - \varepsilon$ yields
   $\Gamma(1 - \alpha)\varepsilon C_{\mathcal{L}} \ge \omega(t_0)(M - \varepsilon)
   - \varepsilon^{1 - \alpha} - C_0 \frac{\alpha}{1 - \alpha} \varepsilon^{1 - \alpha}$, and
   sending $\varepsilon \to 0^+$ implies $\omega(t_0) M \le 0$ and $M \le 0$.
4. **Theorem 3.1 (`weak_maximum_principle`,
   `weak_maximum_principle_sub_reaction`,
   `exists_counterexample_weak_sub_reaction_unbounded`)**: the weak maximum principle for
   $(D_t^\alpha + \mathcal{L}(t) + c(\cdot, t)) u \le 0$ under $c \ge -\lambda$, the variant for
   $(D_t^\alpha + \mathcal{L}(t) - c(\cdot, t)) u \le 0$ under bounded $c \le \lambda'$, and the
   counterexample witness when $-c$ is used with only a lower bound $c \ge -\lambda$.

## Main declarations

* `Papers.arxiv_2202_10220.spatialPairing`: projected scalar function
  $v(t) = \langle u(\cdot, t), \chi \rangle$.
* `Papers.arxiv_2202_10220.spatialPairing_exp_smul`: rescaling identity
  $\langle e^{-\mu t} u(\cdot, t), \chi \rangle = \mathrm{expRescale}\;\mu\;v\;t$.
* `Papers.arxiv_2202_10220.caputoTimeDeriv_spatialPairing_sub_lambda_le`: Equation (3.4).
* `Papers.arxiv_2202_10220.perturbed_luchkoOmega_estimate`: perturbed fractional kernel bound
  (`main.tex:694-699`).
* `Papers.arxiv_2202_10220.nonpos_of_perturbed_luchkoOmega_estimate`: limit step
  $\varepsilon \to 0^+$ (`main.tex:700`).
* `Papers.arxiv_2202_10220.weak_maximum_principle`: Theorem 3.1.
* `Papers.arxiv_2202_10220.weak_maximum_principle_sub_reaction`: Theorem 3.1 with $-c$ under an
  upper bound $c \le \lambda'$.
* `Papers.arxiv_2202_10220.exists_counterexample_weak_sub_reaction_unbounded`: counterexample
  witness for $(D_t^\alpha - c) v \le 0$ under only $c \ge -\lambda$.

## Source correspondence

* Theorem 3.1 (`main.tex:547-563`)
* Equation (3.4) (`main.tex:643-661`)
* Proof of Theorem 3.1 (`main.tex:618-704`)
-/

public section

noncomputable section

namespace Papers.arxiv_2202_10220

open MeasureTheory Set Filter Topology TopologicalSpace RealInnerProductSpace TauCeti TauCeti.PDE
open scoped NNReal ENNReal

/-! ### 1. Test-Function Projection Estimates (`main.tex:656-671`) -/

/-- The projected scalar function
$v(t) := \langle u(\cdot, t), \chi \rangle = \int_\Omega u(x, t) \chi(x)\,d\mu$ of a
time-dependent Sobolev family $u : \mathbb{R} \to W^{1, 2}(\Omega)$ against a spatial test
function $\chi \in W^{1, 2}(\Omega)$ (`main.tex:656`). -/
def spatialPairing {d : ℕ}
    {mu : Measure (EuclideanSpace ℝ (Fin d))} [mu.IsAddHaarMeasure]
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (u : ℝ → W1p mu Omega 2) (χ : W1p mu Omega 2) (t : ℝ) : ℝ :=
  ∫ x in Omega, W1p.value (u t) x * W1p.value χ x ∂mu

theorem spatialPairing_def {d : ℕ}
    {mu : Measure (EuclideanSpace ℝ (Fin d))} [mu.IsAddHaarMeasure]
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (u : ℝ → W1p mu Omega 2) (χ : W1p mu Omega 2) (t : ℝ) :
    spatialPairing u χ t = ∫ x in Omega, W1p.value (u t) x * W1p.value χ x ∂mu := by
  rfl

theorem spatialPairing_apply {d : ℕ}
    {mu : Measure (EuclideanSpace ℝ (Fin d))} [mu.IsAddHaarMeasure]
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (u : ℝ → W1p mu Omega 2) (χ : W1p mu Omega 2) (t : ℝ) :
    spatialPairing u χ t = ∫ x in Omega, W1p.value (u t) x * W1p.value χ x ∂mu := by
  rfl

/-- Pointwise rescaling identity (`main.tex:656`): for $\hat u(t) = e^{-\mu t} u(t)$,
$\langle \hat u(\cdot, t), \chi \rangle = e^{-\mu t} \langle u(\cdot, t), \chi \rangle$. -/
theorem spatialPairing_exp_smul_apply {d : ℕ}
    {mu : Measure (EuclideanSpace ℝ (Fin d))} [mu.IsAddHaarMeasure]
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (μ : ℝ) (u : ℝ → W1p mu Omega 2) (χ : W1p mu Omega 2) (t : ℝ) :
    spatialPairing (fun s ↦ Real.exp (-μ * s) • u s) χ t =
      expRescale μ (spatialPairing u χ) t := by
  rw [spatialPairing_def, expRescale_apply, spatialPairing_def, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [W1p.value_smul_ae (Real.exp (-μ * t)) (u t)] with x hsmul
  rw [hsmul, Pi.smul_apply, smul_eq_mul, mul_assoc]

/-- Functional rescaling identity (`main.tex:656`):
$\mathrm{spatialPairing}\;(t \mapsto e^{-\mu t} \bullet u(t))\;\chi =
\mathrm{expRescale}\;\mu\;(\mathrm{spatialPairing}\;u\;\chi)$. -/
theorem spatialPairing_exp_smul {d : ℕ}
    {mu : Measure (EuclideanSpace ℝ (Fin d))} [mu.IsAddHaarMeasure]
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (μ : ℝ) (u : ℝ → W1p mu Omega 2) (χ : W1p mu Omega 2) :
    spatialPairing (fun s ↦ Real.exp (-μ * s) • u s) χ =
      expRescale μ (spatialPairing u χ) :=
  funext (spatialPairing_exp_smul_apply μ u χ)

/-- If $u(t) \le 0$ almost everywhere on $\Omega$ and $\chi \ge 0$ almost everywhere on $\Omega$,
then $\langle u(\cdot, t), \chi \rangle \le 0$ (`main.tex:660`). -/
theorem spatialPairing_nonpos_of_ae_nonpos {d : ℕ}
    {mu : Measure (EuclideanSpace ℝ (Fin d))} [mu.IsAddHaarMeasure]
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (u : ℝ → W1p mu Omega 2) (χ : W1p mu Omega 2) (t : ℝ)
    (hu : ∀ᵐ x ∂mu.restrict Omega, W1p.value (u t) x ≤ 0)
    (hχ : ∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value χ x) :
    spatialPairing u χ t ≤ 0 := by
  rw [spatialPairing_def, ← neg_nonneg, ← integral_neg]
  refine integral_nonneg_of_ae ?_
  filter_upwards [hu, hχ] with x hux hχx
  exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg hux hχx)

/-- If $\chi \ge 0$ almost everywhere on $\Omega$ with $\int_\Omega \chi\,d\mu = 1$, and
$\hat u(t_0) \ge M - \varepsilon$ almost everywhere on $\{x \mid 0 < \chi(x)\}$, then
$\hat v(t_0) = \mathrm{expRescale}\;\mu\;(\mathrm{spatialPairing}\;u\;\chi)\;t_0
\ge M - \varepsilon$ (`main.tex:663-666`). -/
theorem le_expRescale_spatialPairing_of_ae_le_on_support {d : ℕ}
    {mu : Measure (EuclideanSpace ℝ (Fin d))} [mu.IsAddHaarMeasure]
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    [IsFiniteMeasure (mu.restrict Omega)]
    {μ M ε t₀ : ℝ} {u : ℝ → W1p mu Omega 2} {χ : W1p mu Omega 2}
    (hχ_nonneg : ∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value χ x)
    (hχ_int : ∫ x in Omega, W1p.value χ x ∂mu = 1)
    (hu_ge : ∀ᵐ x ∂mu.restrict Omega,
      0 < W1p.value χ x → M - ε ≤ W1p.value (Real.exp (-μ * t₀) • u t₀) x) :
    M - ε ≤ expRescale μ (spatialPairing u χ) t₀ := by
  rw [← spatialPairing_exp_smul_apply, spatialPairing_def]
  have h1 : M - ε = ∫ x in Omega, (M - ε) * W1p.value χ x ∂mu := by
    rw [integral_const_mul, hχ_int, mul_one]
  rw [h1]
  have hint_lhs : Integrable (fun x ↦ (M - ε) * W1p.value χ x) (mu.restrict Omega) :=
    ((Lp.memLp (W1p.value χ)).integrable one_le_two).const_mul (M - ε)
  have hint_rhs :
      Integrable (fun x ↦ W1p.value (Real.exp (-μ * t₀) • u t₀) x * W1p.value χ x)
        (mu.restrict Omega) :=
    (Lp.memLp (W1p.value (Real.exp (-μ * t₀) • u t₀))).integrable_mul (Lp.memLp (W1p.value χ))
  refine integral_mono_ae hint_lhs hint_rhs ?_
  filter_upwards [hχ_nonneg, hu_ge] with x hχx hux
  rcases hχx.eq_or_lt with hzero | hpos
  · rw [← hzero, mul_zero, mul_zero]
  · exact mul_le_mul_of_nonneg_right (hux hpos) hpos.le

/-- If $\chi \ge 0$ almost everywhere on $\Omega$ with $\int_\Omega \chi\,d\mu = 1$, and
$\hat u(s) \le M$ almost everywhere on $\Omega$, then
$\hat v(s) = \mathrm{expRescale}\;\mu\;(\mathrm{spatialPairing}\;u\;\chi)\;s \le M$
(`main.tex:666`). -/
theorem expRescale_spatialPairing_le_of_ae_le {d : ℕ}
    {mu : Measure (EuclideanSpace ℝ (Fin d))} [mu.IsAddHaarMeasure]
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    [IsFiniteMeasure (mu.restrict Omega)]
    {μ M s : ℝ} {u : ℝ → W1p mu Omega 2} {χ : W1p mu Omega 2}
    (hχ_nonneg : ∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value χ x)
    (hχ_int : ∫ x in Omega, W1p.value χ x ∂mu = 1)
    (hu_le : ∀ᵐ x ∂mu.restrict Omega, W1p.value (Real.exp (-μ * s) • u s) x ≤ M) :
    expRescale μ (spatialPairing u χ) s ≤ M := by
  rw [← spatialPairing_exp_smul_apply, spatialPairing_def]
  have h1 : ∫ x in Omega, M * W1p.value χ x ∂mu = M := by
    rw [integral_const_mul, hχ_int, mul_one]
  rw [← h1]
  have hint_lhs :
      Integrable (fun x ↦ W1p.value (Real.exp (-μ * s) • u s) x * W1p.value χ x)
        (mu.restrict Omega) :=
    (Lp.memLp (W1p.value (Real.exp (-μ * s) • u s))).integrable_mul (Lp.memLp (W1p.value χ))
  have hint_rhs : Integrable (fun x ↦ M * W1p.value χ x) (mu.restrict Omega) :=
    ((Lp.memLp (W1p.value χ)).integrable one_le_two).const_mul M
  refine integral_mono_ae hint_lhs hint_rhs ?_
  filter_upwards [hχ_nonneg, hu_le] with x hχx hux
  exact mul_le_mul_of_nonneg_right hux hχx

/-- Difference lower bound $\hat v(t_0) - \hat v(s) \ge -\varepsilon$ from `main.tex:666`: if
$\chi \ge 0$ a.e. with $\int_\Omega \chi\,d\mu = 1$, $\hat u(s) \le M$ a.e. on $\Omega$, and
$\hat v(t_0) \ge M - \varepsilon$, then
$-\varepsilon \le \hat v(t_0) - \hat v(s)$. -/
theorem neg_sub_le_expRescale_spatialPairing_sub {d : ℕ}
    {mu : Measure (EuclideanSpace ℝ (Fin d))} [mu.IsAddHaarMeasure]
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    [IsFiniteMeasure (mu.restrict Omega)]
    {μ M ε t₀ s : ℝ} {u : ℝ → W1p mu Omega 2} {χ : W1p mu Omega 2}
    (hχ_nonneg : ∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value χ x)
    (hχ_int : ∫ x in Omega, W1p.value χ x ∂mu = 1)
    (hvt₀ : M - ε ≤ expRescale μ (spatialPairing u χ) t₀)
    (hu_le : ∀ᵐ x ∂mu.restrict Omega, W1p.value (Real.exp (-μ * s) • u s) x ≤ M) :
    -ε ≤ expRescale μ (spatialPairing u χ) t₀ - expRescale μ (spatialPairing u χ) s := by
  have hvs := expRescale_spatialPairing_le_of_ae_le hχ_nonneg hχ_int hu_le
  linarith

/-- Near-$t_0$ Lipschitz bound $|\hat v(t_0) - \hat v(s)| \le C_0 (t_0 - s)$ from
`main.tex:667-670`: if $|\hat u(x, t_0) - \hat u(x, s)| \le C_0 (t_0 - s)$ almost everywhere on
$\Omega$, then for every a.e.-nonnegative $\chi \in W^{1, 2}(\Omega)$ with
$\int_\Omega \chi\,d\mu = 1$,
$|\hat v(t_0) - \hat v(s)| \le C_0 (t_0 - s)$ with the same constant $C_0$ independent of $\chi$. -/
theorem abs_expRescale_spatialPairing_sub_le {d : ℕ}
    {mu : Measure (EuclideanSpace ℝ (Fin d))} [mu.IsAddHaarMeasure]
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    [IsFiniteMeasure (mu.restrict Omega)]
    {μ C₀ t₀ s : ℝ} {u : ℝ → W1p mu Omega 2} {χ : W1p mu Omega 2}
    (hχ_nonneg : ∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value χ x)
    (hχ_int : ∫ x in Omega, W1p.value χ x ∂mu = 1)
    (hlip : ∀ᵐ x ∂mu.restrict Omega,
      |W1p.value (Real.exp (-μ * t₀) • u t₀) x - W1p.value (Real.exp (-μ * s) • u s) x| ≤
        C₀ * (t₀ - s)) :
    |expRescale μ (spatialPairing u χ) t₀ - expRescale μ (spatialPairing u χ) s| ≤
      C₀ * (t₀ - s) := by
  rw [← spatialPairing_exp_smul_apply, ← spatialPairing_exp_smul_apply, spatialPairing_def,
    spatialPairing_def]
  set w₀ := Real.exp (-μ * t₀) • u t₀
  set ws := Real.exp (-μ * s) • u s
  have hint₀ : Integrable (fun x ↦ W1p.value w₀ x * W1p.value χ x) (mu.restrict Omega) :=
    (Lp.memLp (W1p.value w₀)).integrable_mul (Lp.memLp (W1p.value χ))
  have hints : Integrable (fun x ↦ W1p.value ws x * W1p.value χ x) (mu.restrict Omega) :=
    (Lp.memLp (W1p.value ws)).integrable_mul (Lp.memLp (W1p.value χ))
  have hsub_eq :
      (∫ x in Omega, W1p.value w₀ x * W1p.value χ x ∂mu) -
        (∫ x in Omega, W1p.value ws x * W1p.value χ x ∂mu) =
      ∫ x in Omega, (W1p.value w₀ x - W1p.value ws x) * W1p.value χ x ∂mu := by
    rw [← integral_sub hint₀ hints]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    ring
  rw [hsub_eq, ← Real.norm_eq_abs]
  have hdom : Integrable (fun x ↦ (C₀ * (t₀ - s)) * W1p.value χ x) (mu.restrict Omega) :=
    ((Lp.memLp (W1p.value χ)).integrable one_le_two).const_mul (C₀ * (t₀ - s))
  refine (norm_integral_le_of_norm_le hdom ?_).trans_eq ?_
  · filter_upwards [hχ_nonneg, hlip] with x hχx hlipx
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hχx]
    exact mul_le_mul_of_nonneg_right hlipx hχx
  · rw [integral_const_mul, hχ_int, mul_one]

/-! ### 2. Equation (3.4) (`main.tex:643-661`) -/

/-- Rescaled elliptic pairing lower bound (`main.tex:640-641, 654`): if
$\hat u(t_0) = e^{-\mu t_0} u(t_0) \le M$ a.e. on $\Omega$ with $0 \le M' \le M$, then for
$\chi = \mathrm{normalizedPosPartAbove}\;hM'\;(\hat u(t_0))$,
$-e^{\mu t_0} C_{\mathcal{L}}(M - M') \le \langle \mathcal{L}(t_0) u(t_0), \chi \rangle$. -/
theorem weakEllipticPairing_ge_neg_exp_mul_sub_of_normalizedPosPartAbove {d : ℕ}
    {mu : Measure (EuclideanSpace ℝ (Fin d))} [mu.IsAddHaarMeasure]
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    [IsFiniteMeasure (mu.restrict Omega)]
    {a : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin d) ℝ}
    {b : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {C_L μ t₀ M' M : ℝ} (hM' : 0 ≤ M') (hM'M : M' ≤ M)
    (hL : IsEllipticDriftBounded mu Omega (fun x ↦ a x t₀) (fun x ↦ b x t₀) C_L)
    {u : ℝ → W1p mu Omega 2}
    (hu_le : ∀ᵐ x ∂mu.restrict Omega, W1p.value (Real.exp (-μ * t₀) • u t₀) x ≤ M) :
    -Real.exp (μ * t₀) * (C_L * (M - M')) ≤
      weakEllipticPairing a b t₀ (u t₀)
        (normalizedPosPartAbove hM' (Real.exp (-μ * t₀) • u t₀)) := by
  set w := Real.exp (-μ * t₀) • u t₀
  set χ := normalizedPosPartAbove hM' w
  have h1 : -C_L * (M - M') ≤ weakEllipticPairing a b t₀ w χ :=
    weakEllipticPairing_normalizedPosPartAbove_ge_neg_mul_sub hM' hM'M hL hu_le
  rw [weakEllipticPairing_smul_left] at h1
  have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (μ * t₀)).le
  have hexp :
      Real.exp (μ * t₀) * (Real.exp (-μ * t₀) * weakEllipticPairing a b t₀ (u t₀) χ) =
        weakEllipticPairing a b t₀ (u t₀) χ := by
    rw [← mul_assoc, ← Real.exp_add, show μ * t₀ + -μ * t₀ = 0 by ring, Real.exp_zero, one_mul]
  linarith

/-- Reaction-term lower bound for $u(t_0)$ tested against the normalized truncation of
$\hat u(t_0) = e^{-\mu t_0} u(t_0)$ (`main.tex:648-650`): since $\hat u(t_0) > M' \ge 0$ on the
support $\Omega_0$ of $\chi$, $u(t_0) = e^{\mu t_0} \hat u(t_0) \ge 0$ a.e. on $\Omega_0$, so
$c(\cdot, t_0) \ge -\lambda$ implies
$-\lambda \langle u(t_0), \chi \rangle \le \langle c(\cdot, t_0) u(t_0), \chi \rangle$. -/
theorem integral_reaction_mul_normalizedPosPartAbove_exp_smul_ge {d : ℕ}
    {mu : Measure (EuclideanSpace ℝ (Fin d))} [mu.IsAddHaarMeasure]
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    {μ t₀ M' lam : ℝ} (hM' : 0 ≤ M') {u : ℝ → W1p mu Omega 2}
    {c : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hc_int : Integrable
      (fun x ↦ c x t₀ * W1p.value (u t₀) x *
        W1p.value (normalizedPosPartAbove hM' (Real.exp (-μ * t₀) • u t₀)) x)
      (mu.restrict Omega))
    (hc_ge : ∀ᵐ x ∂mu.restrict Omega, -lam ≤ c x t₀) :
    -lam * spatialPairing u (normalizedPosPartAbove hM' (Real.exp (-μ * t₀) • u t₀)) t₀ ≤
      ∫ x in Omega, c x t₀ * W1p.value (u t₀) x *
        W1p.value (normalizedPosPartAbove hM' (Real.exp (-μ * t₀) • u t₀)) x ∂mu := by
  rw [spatialPairing_def]
  refine integral_reaction_mul_normalizedPosPartAbove_ge hM' hc_int hc_ge ?_
  filter_upwards [W1p.value_smul_ae (Real.exp (-μ * t₀)) (u t₀)] with x hsmul hlt
  rw [hsmul, Pi.smul_apply, smul_eq_mul] at hlt
  have hpos : 0 < Real.exp (-μ * t₀) * W1p.value (u t₀) x := hM'.trans_lt hlt
  exact (pos_of_mul_pos_right hpos (Real.exp_pos (-μ * t₀)).le).le

/-- **Equation (3.4)** (`main.tex:643-661`): if $u(0) \le 0$ a.e. on
$\Omega$, $u(t_0) \le 0$ on $\partial\Omega$, $\hat u(t_0) = e^{-\mu t_0} u(t_0) \le M$ a.e. on
$\Omega$ with $0 \le M - \varepsilon$ and $0 \le \varepsilon$, $c(\cdot, t_0) \ge -\lambda$ a.e.,
and the weak subsolution inequality
$D_t^\alpha \langle u(\cdot, t_0), \chi \rangle + \langle \mathcal{L}(t_0) u(t_0), \chi \rangle +
\langle c(\cdot, t_0) u(t_0), \chi \rangle \le 0$ holds for the nonnegative test function
$\chi = \mathrm{normalizedPosPartAbove}\;hM'\;(\hat u(t_0)) \in H^1_0(\Omega)$, then
$v(t) := \mathrm{spatialPairing}\;u\;\chi\;t$ satisfies
$D_t^\alpha v(t_0) - \lambda v(t_0) \le e^{\mu t_0} \varepsilon C_{\mathcal{L}}$ and
$v(0) \le 0$. -/
theorem caputoTimeDeriv_spatialPairing_sub_lambda_le {d : ℕ}
    {mu : Measure (EuclideanSpace ℝ (Fin d))} [mu.IsAddHaarMeasure]
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    [IsFiniteMeasure (mu.restrict Omega)]
    {a : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin d) ℝ}
    {b : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {c : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {α C_L μ lam t₀ M ε : ℝ} (hε : 0 ≤ ε) (hM' : 0 ≤ M - ε)
    (hL : IsEllipticDriftBounded mu Omega (fun x ↦ a x t₀) (fun x ↦ b x t₀) C_L)
    {u : ℝ → W1p mu Omega 2}
    (hu_init : ∀ᵐ x ∂mu.restrict Omega, W1p.value (u 0) x ≤ 0)
    (hu_le : ∀ᵐ x ∂mu.restrict Omega, W1p.value (Real.exp (-μ * t₀) • u t₀) x ≤ M)
    (hc_int : Integrable
      (fun x ↦ c x t₀ * W1p.value (u t₀) x *
        W1p.value (normalizedPosPartAbove hM' (Real.exp (-μ * t₀) • u t₀)) x)
      (mu.restrict Omega))
    (hc_ge : ∀ᵐ x ∂mu.restrict Omega, -lam ≤ c x t₀)
    (hsub :
      caputoTimeDeriv α
          (spatialPairing u (normalizedPosPartAbove hM' (Real.exp (-μ * t₀) • u t₀))) t₀ +
        weakEllipticPairing a b t₀ (u t₀)
          (normalizedPosPartAbove hM' (Real.exp (-μ * t₀) • u t₀)) +
        (∫ x in Omega, c x t₀ * W1p.value (u t₀) x *
          W1p.value (normalizedPosPartAbove hM' (Real.exp (-μ * t₀) • u t₀)) x ∂mu) ≤ 0) :
    let χ := normalizedPosPartAbove hM' (Real.exp (-μ * t₀) • u t₀)
    caputoTimeDeriv α (spatialPairing u χ) t₀ - lam * spatialPairing u χ t₀ ≤
      Real.exp (μ * t₀) * ε * C_L ∧
    spatialPairing u χ 0 ≤ 0 := by
  intro χ
  have hM'M : M - ε ≤ M := sub_le_self M hε
  have hell :=
    weakEllipticPairing_ge_neg_exp_mul_sub_of_normalizedPosPartAbove hM' hM'M hL hu_le
  rw [show M - (M - ε) = ε by ring] at hell
  have hreact :=
    integral_reaction_mul_normalizedPosPartAbove_exp_smul_ge hM' hc_int hc_ge
  have hv0 : spatialPairing u χ 0 ≤ 0 :=
    spatialPairing_nonpos_of_ae_nonpos u χ 0 hu_init
      (value_normalizedPosPartAbove_nonneg_ae hM' (Real.exp (-μ * t₀) • u t₀))
  exact ⟨by linarith, hv0⟩

/-! ### 3. Perturbed Fractional Integral Estimate and Limit $\varepsilon \to 0^+$ -/

/-- Display (`main.tex:679-681`): if $0 < \alpha < 1$, $0 \le \mu$, $\lambda \le \mu^\alpha$,
$v$ is Caputo-admissible on $[0, T]$ with $v(0) \le 0$ and $\hat v(t_0) \ge 0$, and
$D_t^\alpha v(t_0) - \lambda v(t_0) \le e^{\mu t_0} \varepsilon C_{\mathcal{L}}$, then
$\omega(t_0) \hat v(t_0) + \int_0^{t_0} \partial_s \omega(t_0 - s)(\hat v(t_0) - \hat v(s))\,ds
\le \Gamma(1 - \alpha) \varepsilon C_{\mathcal{L}}$. -/
theorem luchkoOmega_mul_expRescale_add_integral_le
    {α μ lam T C_L ε : ℝ} {v : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hμ : 0 ≤ μ) (hlamμ : lam ≤ μ ^ α)
    (hv : IsCaputoAdmissible α T v) (hv0 : v 0 ≤ 0) {t₀ : ℝ} (ht₀ : t₀ ∈ Ioc 0 T)
    (hvt₀_nonneg : 0 ≤ expRescale μ v t₀)
    (hsub : caputoTimeDeriv α v t₀ - lam * v t₀ ≤ Real.exp (μ * t₀) * ε * C_L) :
    luchkoOmega α μ t₀ * expRescale μ v t₀ +
      (∫ s in Ioo 0 t₀,
        luchkoOmegaKernel α μ t₀ s * (expRescale μ v t₀ - expRescale μ v s)) ≤
      Real.Gamma (1 - α) * ε * C_L := by
  have hbound := rescaled_caputo_sub_lambda_bound hα0 hα1 hμ hv hv0 ht₀ hsub
  have hexp :
      Real.exp (-μ * t₀) * Real.Gamma (1 - α) * (Real.exp (μ * t₀) * ε * C_L) =
        Real.Gamma (1 - α) * ε * C_L := by
    calc
      Real.exp (-μ * t₀) * Real.Gamma (1 - α) * (Real.exp (μ * t₀) * ε * C_L)
        = (Real.exp (-μ * t₀) * Real.exp (μ * t₀)) * (Real.Gamma (1 - α) * ε * C_L) := by ring
      _ = Real.Gamma (1 - α) * ε * C_L := by
        rw [← Real.exp_add, show -μ * t₀ + μ * t₀ = 0 by ring, Real.exp_zero, one_mul]
  rw [hexp] at hbound
  have hG : 0 ≤ Real.Gamma (1 - α) := (Real.Gamma_pos_of_pos (by linarith)).le
  have hextra : 0 ≤ Real.Gamma (1 - α) * (μ ^ α - lam) * expRescale μ v t₀ :=
    mul_nonneg (mul_nonneg hG (sub_nonneg.mpr hlamμ)) hvt₀_nonneg
  linarith

private lemma integrableOn_luchkoOmegaKernel_Ioo_sub
    {α μ t₀ ε : ℝ} (hε0 : 0 < ε) :
    IntegrableOn (fun s ↦ luchkoOmegaKernel α μ t₀ s) (Ioo 0 (t₀ - ε)) := by
  have hcont : ContinuousOn (fun s ↦ luchkoOmegaKernel α μ t₀ s) (Icc 0 (t₀ - ε)) := by
    have hfn : (fun s ↦ luchkoOmegaKernel α μ t₀ s) =
        fun s ↦ α * (t₀ - s) ^ (-α - 1) * Real.exp (-μ * (t₀ - s)) :=
      funext (luchkoOmegaKernel_apply α μ t₀)
    rw [hfn]
    refine ((continuousOn_const.mul (ContinuousOn.rpow_const
      (continuousOn_const.sub continuousOn_id) fun s hs ↦
        Or.inl (sub_ne_zero.mpr (by linarith [hs.2] : t₀ ≠ s)))).mul
      (Real.continuous_exp.comp
        (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn)
  exact hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self

private lemma integrableOn_sub_mul_luchkoOmegaKernel_Ioo
    {α μ t₀ ε : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hμ : 0 ≤ μ) (hε0 : 0 < ε) :
    IntegrableOn (fun s ↦ (t₀ - s) * luchkoOmegaKernel α μ t₀ s) (Ioo (t₀ - ε) t₀) := by
  have h0 : IntervalIntegrable (fun u : ℝ ↦ u ^ (-α)) volume 0 ε :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have h1 : IntervalIntegrable (fun s : ℝ ↦ (t₀ - s) ^ (-α)) volume (t₀ - ε) t₀ := by
    simpa [sub_self, sub_sub_cancel] using (h0.comp_sub_left t₀).symm
  have hdom : IntegrableOn (fun s : ℝ ↦ α * (t₀ - s) ^ (-α)) (Ioo (t₀ - ε) t₀) :=
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith)).mp h1).const_mul α
  refine hdom.mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
    have hfn : (fun s ↦ (t₀ - s) * luchkoOmegaKernel α μ t₀ s) =
        fun s ↦ (t₀ - s) * (α * (t₀ - s) ^ (-α - 1) * Real.exp (-μ * (t₀ - s))) := by
      ext s
      rw [luchkoOmegaKernel_apply]
    rw [hfn]
    refine (continuousOn_const.sub continuousOn_id).mul
      (((continuousOn_const (s := Ioo (t₀ - ε) t₀)).mul
        (ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id) fun s hs ↦
          Or.inl (sub_ne_zero.mpr hs.2.ne'))).mul
        (Real.continuous_exp.comp
          (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hts : 0 < t₀ - s := sub_pos.mpr hs.2
    have hpos : 0 ≤ (t₀ - s) * luchkoOmegaKernel α μ t₀ s :=
      mul_nonneg hts.le (luchkoOmegaKernel_pos hα0 hs.2).le
    rw [Real.norm_eq_abs, abs_of_nonneg hpos, luchkoOmegaKernel_apply]
    have hrpow : (t₀ - s) * (t₀ - s) ^ (-α - 1) = (t₀ - s) ^ (-α) := by
      rw [show (t₀ - s) * (t₀ - s) ^ (-α - 1) = (t₀ - s) ^ (1 : ℝ) * (t₀ - s) ^ (-α - 1) by
        rw [Real.rpow_one], ← Real.rpow_add hts]
      congr 1
      ring
    have hexp : Real.exp (-μ * (t₀ - s)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    calc
      (t₀ - s) * (α * (t₀ - s) ^ (-α - 1) * Real.exp (-μ * (t₀ - s)))
        = α * ((t₀ - s) * (t₀ - s) ^ (-α - 1)) * Real.exp (-μ * (t₀ - s)) := by ring
      _ = α * (t₀ - s) ^ (-α) * Real.exp (-μ * (t₀ - s)) := by rw [hrpow]
      _ ≤ α * (t₀ - s) ^ (-α) :=
        mul_le_of_le_one_right (mul_nonneg hα0.le (Real.rpow_nonneg hts.le _)) hexp

/-- **Perturbed Fractional Integral Estimate** (`main.tex:694-699`): combining Equation (3.4),
the rescaled Luchko identity, the far-from-$t_0$ difference bound
$\hat v(t_0) - \hat v(s) \ge -\varepsilon$ on $(0, t_0 - \varepsilon)$, and the near-$t_0$
Lipschitz bound $\hat v(t_0) - \hat v(s) \ge -C_0 (t_0 - s)$ on $(t_0 - \varepsilon, t_0)$ yields
$$\omega(t_0)(M - \varepsilon) - \varepsilon^{1 - \alpha} -
C_0 \frac{\alpha}{1 - \alpha} \varepsilon^{1 - \alpha} \le
\Gamma(1 - \alpha) \varepsilon C_{\mathcal{L}}.$$ -/
theorem perturbed_luchkoOmega_estimate
    {α μ lam T C_L C₀ M ε t₀ : ℝ} {v : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hμ : 0 ≤ μ) (hlamμ : lam ≤ μ ^ α)
    (hC₀ : 0 ≤ C₀) (hv : IsCaputoAdmissible α T v) (hv0 : v 0 ≤ 0)
    (ht₀ : t₀ ∈ Ioc 0 T) (hε0 : 0 < ε) (hεt : ε < t₀) (hM' : 0 ≤ M - ε)
    (hsub : caputoTimeDeriv α v t₀ - lam * v t₀ ≤ Real.exp (μ * t₀) * ε * C_L)
    (hvt₀ : M - ε ≤ expRescale μ v t₀)
    (hfar : ∀ s ∈ Ioo 0 (t₀ - ε), -ε ≤ expRescale μ v t₀ - expRescale μ v s)
    (hnear : ∀ s ∈ Ioo (t₀ - ε) t₀,
      -C₀ * (t₀ - s) ≤ expRescale μ v t₀ - expRescale μ v s) :
    luchkoOmega α μ t₀ * (M - ε) - ε ^ (1 - α) - C₀ * (α / (1 - α)) * ε ^ (1 - α) ≤
      Real.Gamma (1 - α) * ε * C_L := by
  have hmain := luchkoOmega_mul_expRescale_add_integral_le hα0 hα1 hμ hlamμ hv hv0 ht₀
    (hM'.trans hvt₀) hsub
  have hint_full := hv.integrableOn_luchkoOmegaKernel_mul_sub hα0 hα1 hμ ht₀
  have hsub1 : Ioc 0 (t₀ - ε) ⊆ Ioo 0 t₀ := fun s hs ↦
    ⟨hs.1, hs.2.trans_lt (sub_lt_self t₀ hε0)⟩
  have hsub2 : Ioo (t₀ - ε) t₀ ⊆ Ioo 0 t₀ := fun s hs ↦
    ⟨(sub_pos.mpr hεt).trans hs.1, hs.2⟩
  have hunion : Ioc 0 (t₀ - ε) ∪ Ioo (t₀ - ε) t₀ = Ioo 0 t₀ :=
    Ioc_union_Ioo_eq_Ioo (sub_pos.mpr hεt).le (sub_lt_self t₀ hε0)
  have hdisj : Disjoint (Ioc 0 (t₀ - ε)) (Ioo (t₀ - ε) t₀) :=
    Ioc_disjoint_Ioi_same.mono_right Ioo_subset_Ioi_self
  have hsplit :
      (∫ s in Ioo 0 t₀,
        luchkoOmegaKernel α μ t₀ s * (expRescale μ v t₀ - expRescale μ v s)) =
      (∫ s in Ioo 0 (t₀ - ε),
        luchkoOmegaKernel α μ t₀ s * (expRescale μ v t₀ - expRescale μ v s)) +
      (∫ s in Ioo (t₀ - ε) t₀,
        luchkoOmegaKernel α μ t₀ s * (expRescale μ v t₀ - expRescale μ v s)) := by
    rw [← hunion, MeasureTheory.setIntegral_union hdisj measurableSet_Ioo
      (hint_full.mono_set hsub1) (hint_full.mono_set hsub2), integral_Ioc_eq_integral_Ioo]
  have hfar_int :
      -ε ^ (1 - α) ≤
        ∫ s in Ioo 0 (t₀ - ε),
          luchkoOmegaKernel α μ t₀ s * (expRescale μ v t₀ - expRescale μ v s) := by
    have h1 :
        (∫ s in Ioo 0 (t₀ - ε), -ε * luchkoOmegaKernel α μ t₀ s) ≤
          ∫ s in Ioo 0 (t₀ - ε),
            luchkoOmegaKernel α μ t₀ s * (expRescale μ v t₀ - expRescale μ v s) := by
      refine MeasureTheory.setIntegral_mono_on
        ((integrableOn_luchkoOmegaKernel_Ioo_sub hε0).const_mul (-ε))
        (hint_full.mono_set (Ioo_subset_Ioc_self.trans hsub1)) measurableSet_Ioo fun s hs ↦ ?_
      have hk : 0 ≤ luchkoOmegaKernel α μ t₀ s :=
        (luchkoOmegaKernel_pos hα0 (hs.2.trans (sub_lt_self t₀ hε0))).le
      have hmul := mul_le_mul_of_nonneg_left (hfar s hs) hk
      linarith
    rw [integral_const_mul] at h1
    have h2 := integral_luchkoOmegaKernel_Ioo_sub_le_rpow hα0 hμ hε0 hεt
    have hrpow : ε * ε ^ (-α) = ε ^ (1 - α) := by
      rw [show ε * ε ^ (-α) = ε ^ (1 : ℝ) * ε ^ (-α) by rw [Real.rpow_one],
        ← Real.rpow_add hε0, sub_eq_add_neg]
    have h3 : -ε ^ (1 - α) ≤ -ε * ∫ s in Ioo 0 (t₀ - ε), luchkoOmegaKernel α μ t₀ s := by
      have hmul := mul_le_mul_of_nonneg_left h2 hε0.le
      linarith
    exact h3.trans h1
  have hnear_int :
      -C₀ * (α / (1 - α)) * ε ^ (1 - α) ≤
        ∫ s in Ioo (t₀ - ε) t₀,
          luchkoOmegaKernel α μ t₀ s * (expRescale μ v t₀ - expRescale μ v s) := by
    have h1 :
        (∫ s in Ioo (t₀ - ε) t₀, -C₀ * ((t₀ - s) * luchkoOmegaKernel α μ t₀ s)) ≤
          ∫ s in Ioo (t₀ - ε) t₀,
            luchkoOmegaKernel α μ t₀ s * (expRescale μ v t₀ - expRescale μ v s) := by
      refine MeasureTheory.setIntegral_mono_on
        ((integrableOn_sub_mul_luchkoOmegaKernel_Ioo hα0 hα1 hμ hε0).const_mul (-C₀))
        (hint_full.mono_set hsub2) measurableSet_Ioo fun s hs ↦ ?_
      have hk : 0 ≤ luchkoOmegaKernel α μ t₀ s := (luchkoOmegaKernel_pos hα0 hs.2).le
      have hmul := mul_le_mul_of_nonneg_left (hnear s hs) hk
      linarith
    rw [integral_const_mul] at h1
    have h2 := integral_sub_mul_luchkoOmegaKernel_Ioo_le hα0 hα1 hμ hε0 hεt.le
    have h3 :
        -C₀ * (α / (1 - α)) * ε ^ (1 - α) ≤
          -C₀ * ∫ s in Ioo (t₀ - ε) t₀, (t₀ - s) * luchkoOmegaKernel α μ t₀ s := by
      have hmul := mul_le_mul_of_nonneg_left h2 hC₀
      have heq : C₀ * (α * ε ^ (1 - α) / (1 - α)) = C₀ * (α / (1 - α)) * ε ^ (1 - α) := by ring
      linarith
    exact h3.trans h1
  have hω_pos : 0 ≤ luchkoOmega α μ t₀ := (luchkoOmega_pos hα0 hμ ht₀.1).le
  have hω_le : luchkoOmega α μ t₀ * (M - ε) ≤ luchkoOmega α μ t₀ * expRescale μ v t₀ :=
    mul_le_mul_of_nonneg_left hvt₀ hω_pos
  linarith

/-- **Limit Step $\varepsilon \to 0^+$** (`main.tex:700`): if for all
$\varepsilon \in (0, \delta_0)$ with $\delta_0 > 0$,
$\omega(t_0)(M - \varepsilon) - \varepsilon^{1 - \alpha} -
C_0 \frac{\alpha}{1 - \alpha} \varepsilon^{1 - \alpha} \le
\Gamma(1 - \alpha) \varepsilon C_{\mathcal{L}}$,
then $\omega(t_0) M \le 0$ and $M \le 0$. -/
theorem nonpos_of_perturbed_luchkoOmega_estimate
    {α μ C_L C₀ M t₀ δ₀ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hμ : 0 ≤ μ) (ht₀ : 0 < t₀) (hδ₀ : 0 < δ₀)
    (hest : ∀ ε ∈ Ioo 0 δ₀,
      luchkoOmega α μ t₀ * (M - ε) - ε ^ (1 - α) - C₀ * (α / (1 - α)) * ε ^ (1 - α) ≤
        Real.Gamma (1 - α) * ε * C_L) :
    luchkoOmega α μ t₀ * M ≤ 0 ∧ M ≤ 0 := by
  have h1α : 0 < 1 - α := by linarith
  have hrpow_lim : Tendsto (fun ε : ℝ ↦ ε ^ (1 - α)) (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun ε : ℝ ↦ ε ^ (1 - α)) 0 :=
      continuousAt_id.rpow_const (Or.inr h1α.le)
    simpa [Real.zero_rpow h1α.ne'] using hc.continuousWithinAt.tendsto
  have hid_lim : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) :=
    continuous_id.continuousWithinAt
  have hLHS :
      Tendsto
        (fun ε : ℝ ↦
          luchkoOmega α μ t₀ * (M - ε) - ε ^ (1 - α) - C₀ * (α / (1 - α)) * ε ^ (1 - α))
        (𝓝[>] 0) (𝓝 (luchkoOmega α μ t₀ * M)) := by
    have h1 : Tendsto (fun ε : ℝ ↦ luchkoOmega α μ t₀ * (M - ε)) (𝓝[>] 0)
        (𝓝 (luchkoOmega α μ t₀ * (M - 0))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.sub hid_lim)
    have h2 : Tendsto (fun ε : ℝ ↦ C₀ * (α / (1 - α)) * ε ^ (1 - α)) (𝓝[>] 0)
        (𝓝 (C₀ * (α / (1 - α)) * 0)) :=
      tendsto_const_nhds.mul hrpow_lim
    simpa using (h1.sub hrpow_lim).sub h2
  have hRHS :
      Tendsto (fun ε : ℝ ↦ Real.Gamma (1 - α) * ε * C_L) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun ε : ℝ ↦ Real.Gamma (1 - α) * ε * C_L) (𝓝[>] 0)
        (𝓝 (Real.Gamma (1 - α) * 0 * C_L)) :=
      (tendsto_const_nhds.mul hid_lim).mul tendsto_const_nhds
    simpa using h1
  have hev :
      ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        luchkoOmega α μ t₀ * (M - ε) - ε ^ (1 - α) - C₀ * (α / (1 - α)) * ε ^ (1 - α) ≤
          Real.Gamma (1 - α) * ε * C_L := by
    filter_upwards [Ioo_mem_nhdsGT hδ₀] with ε hε
    exact hest ε hε
  have hωM : luchkoOmega α μ t₀ * M ≤ 0 := le_of_tendsto_of_tendsto hLHS hRHS hev
  have hω_pos : 0 < luchkoOmega α μ t₀ := luchkoOmega_pos hα0 hμ ht₀
  exact ⟨hωM, nonpos_of_mul_nonpos_right hωM hω_pos⟩

/-! ### 4. Theorem 3.1 (`main.tex:547-563`): Weak Maximum Principle -/

private lemma exists_ae_abs_le_of_memLp_top {α : Type*} [MeasurableSpace α]
    {ν : Measure α} {f : α → ℝ} (hf : MemLp f ⊤ ν) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᵐ x ∂ν, |f x| ≤ B := by
  refine ⟨(eLpNormEssSup f ν).toReal, ENNReal.toReal_nonneg, ?_⟩
  have hlt : eLpNormEssSup f ν < ⊤ := by
    rw [← MeasureTheory.eLpNorm_exponent_top hf.aestronglyMeasurable]
    exact hf.eLpNorm_lt_top
  filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := ν)] with x hx
  have hof : ENNReal.ofReal |f x| ≤ eLpNormEssSup f ν := by
    simpa [Real.eNorm_eq_ofReal_abs] using hx
  exact (ENNReal.ofReal_le_iff_le_toReal hlt.ne).mp hof

private lemma isBoundedUnder_le_ae_of_memLp_top {α : Type*} [MeasurableSpace α]
    {ν : Measure α} {f : α → ℝ} (hf : MemLp f ⊤ ν) :
    IsBoundedUnder (· ≤ ·) (ae ν) f := by
  obtain ⟨B, _, hB⟩ := exists_ae_abs_le_of_memLp_top hf
  refine ⟨B, eventually_map.mpr ?_⟩
  filter_upwards [hB] with x hx
  exact (le_abs_self (f x)).trans hx

private lemma isCoboundedUnder_le_ae_of_memLp_top {α : Type*} [MeasurableSpace α]
    {ν : Measure α} [(ae ν).NeBot] {f : α → ℝ} (hf : MemLp f ⊤ ν) :
    IsCoboundedUnder (· ≤ ·) (ae ν) f := by
  obtain ⟨B, _, hB⟩ := exists_ae_abs_le_of_memLp_top hf
  refine Filter.isCoboundedUnder_le_of_eventually_le (ae ν) (x := -B) ?_
  filter_upwards [hB] with x hx
  exact neg_le_of_abs_le hx

private lemma essSup_nonpos_of_ae_nonpos {α : Type*} [MeasurableSpace α]
    (ν : Measure α) {f : α → ℝ} (hf : ∀ᵐ x ∂ν, f x ≤ 0) :
    essSup f ν ≤ 0 := by
  rw [essSup_eq_sInf]
  have h0 : (0 : ℝ) ∈ {a : ℝ | ν {x | a < f x} = 0} := by
    change ν {x | 0 < f x} = 0
    have h := ae_iff.mp hf
    simpa only [not_le] using h
  by_cases hbdd : BddBelow {a : ℝ | ν {x | a < f x} = 0}
  · exact csInf_le hbdd h0
  · rw [Real.sInf_of_not_bddBelow hbdd]

/-- If $w \in H^1(\Omega)$ satisfies $w \le 0$ on $\partial\Omega$ (`IsWeakBoundaryNonpos w`),
then for every $c \ge 0$, $c \bullet w \le 0$ on $\partial\Omega$. -/
theorem IsWeakBoundaryNonpos.smul_of_nonneg {d : ℕ}
    {mu : Measure (EuclideanSpace ℝ (Fin d))} [mu.IsAddHaarMeasure]
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    {w : W1p mu Omega 2} (hw : IsWeakBoundaryNonpos w) {c : ℝ} (hc : 0 ≤ c) :
    IsWeakBoundaryNonpos (c • w) := by
  rw [isWeakBoundaryNonpos_iff] at hw ⊢
  have heq :
      W1p.posPart (by norm_num) (c • w) = c • W1p.posPart (by norm_num) w := by
    refine W1p.ext_value (Lp.ext ?_)
    rw [← W1p.posPartAbove_zero, ← W1p.posPartAbove_zero]
    filter_upwards [W1p.value_posPartAbove_ae (by norm_num) (le_refl (0 : ℝ)) (c • w),
      W1p.value_smul_ae c (W1p.posPartAbove (by norm_num) (le_refl (0 : ℝ)) w),
      W1p.value_smul_ae c w,
      W1p.value_posPartAbove_ae (by norm_num) (le_refl (0 : ℝ)) w] with x h1 h2 h3 h4
    rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3, Pi.smul_apply, smul_eq_mul, h4, sub_zero, sub_zero,
      mul_max_of_nonneg _ _ hc, mul_zero]
  rw [heq]
  exact Submodule.smul_mem _ _ hw

private lemma ae_abs_value_exp_smul_sub_le {d : ℕ}
    {mu : Measure (EuclideanSpace ℝ (Fin d))} [mu.IsAddHaarMeasure]
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    {μ L B t₀ s : ℝ} (hμ : 0 ≤ μ) (hs0 : 0 ≤ s) (hst : s ≤ t₀)
    {u : ℝ → W1p mu Omega 2}
    (hB : ∀ᵐ x ∂mu.restrict Omega, |W1p.value (u t₀) x| ≤ B)
    (hL : ∀ᵐ x ∂mu.restrict Omega,
      |W1p.value (u t₀) x - W1p.value (u s) x| ≤ L * |t₀ - s|) :
    ∀ᵐ x ∂mu.restrict Omega,
      |W1p.value (Real.exp (-μ * t₀) • u t₀) x - W1p.value (Real.exp (-μ * s) • u s) x| ≤
        (L + μ * B) * (t₀ - s) := by
  have hts : 0 ≤ t₀ - s := sub_nonneg.mpr hst
  have hexp_s : Real.exp (-μ * s) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hexp_diff : |Real.exp (-μ * t₀) - Real.exp (-μ * s)| ≤ μ * (t₀ - s) := by
    have hfactor :
        Real.exp (-μ * t₀) - Real.exp (-μ * s) =
          -(Real.exp (-μ * s) * (1 - Real.exp (-μ * (t₀ - s)))) := by
      have h1 : Real.exp (-μ * s) * Real.exp (-μ * (t₀ - s)) = Real.exp (-μ * t₀) := by
        rw [← Real.exp_add]
        congr 1
        ring
      linarith
    have h1 : Real.exp (-μ * (t₀ - s)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have h2 : -μ * (t₀ - s) + 1 ≤ Real.exp (-μ * (t₀ - s)) :=
      Real.add_one_le_exp (-μ * (t₀ - s))
    rw [hfactor, abs_neg, abs_mul, abs_of_pos (Real.exp_pos _),
      abs_of_nonneg (sub_nonneg.mpr h1)]
    calc
      Real.exp (-μ * s) * (1 - Real.exp (-μ * (t₀ - s)))
        ≤ 1 * (μ * (t₀ - s)) :=
          mul_le_mul hexp_s (by linarith) (sub_nonneg.mpr h1) zero_le_one
      _ = μ * (t₀ - s) := one_mul _
  filter_upwards [W1p.value_smul_ae (Real.exp (-μ * t₀)) (u t₀),
    W1p.value_smul_ae (Real.exp (-μ * s)) (u s), hB, hL] with x hsmul₀ hsmuls hBx hLx
  rw [hsmul₀, hsmuls, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  rw [abs_of_nonneg hts] at hLx
  have hdecomp :
      Real.exp (-μ * t₀) * W1p.value (u t₀) x - Real.exp (-μ * s) * W1p.value (u s) x =
        Real.exp (-μ * s) * (W1p.value (u t₀) x - W1p.value (u s) x) +
          (Real.exp (-μ * t₀) - Real.exp (-μ * s)) * W1p.value (u t₀) x := by
    ring
  rw [hdecomp]
  calc
    |Real.exp (-μ * s) * (W1p.value (u t₀) x - W1p.value (u s) x) +
        (Real.exp (-μ * t₀) - Real.exp (-μ * s)) * W1p.value (u t₀) x|
      ≤ |Real.exp (-μ * s) * (W1p.value (u t₀) x - W1p.value (u s) x)| +
          |(Real.exp (-μ * t₀) - Real.exp (-μ * s)) * W1p.value (u t₀) x| :=
        abs_add_le _ _
    _ = Real.exp (-μ * s) * |W1p.value (u t₀) x - W1p.value (u s) x| +
          |Real.exp (-μ * t₀) - Real.exp (-μ * s)| * |W1p.value (u t₀) x| := by
        rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    _ ≤ 1 * (L * (t₀ - s)) + (μ * (t₀ - s)) * B :=
        add_le_add
          (mul_le_mul hexp_s hLx (abs_nonneg _) zero_le_one)
          (mul_le_mul hexp_diff hBx (abs_nonneg _) (mul_nonneg hμ hts))
    _ = (L + μ * B) * (t₀ - s) := by ring

private lemma continuousOn_essSup_value_exp_smul {d : ℕ}
    {mu : Measure (EuclideanSpace ℝ (Fin d))} [mu.IsAddHaarMeasure]
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (hμ_ne : (ae (mu.restrict Omega)).NeBot)
    {T : ℝ} (μ : ℝ) {u : ℝ → W1p mu Omega 2}
    (hu_memLp : ∀ t ∈ Icc 0 T, MemLp (W1p.value (u t)) ⊤ (mu.restrict Omega))
    (hu_cont : ∀ t₀ ∈ Icc 0 T, ∀ ε > 0, ∀ᶠ t in 𝓝[Icc 0 T] t₀,
      ∀ᵐ x ∂mu.restrict Omega, |W1p.value (u t) x - W1p.value (u t₀) x| ≤ ε) :
    ContinuousOn
      (fun t ↦ essSup (W1p.value (Real.exp (-μ * t) • u t)) (mu.restrict Omega))
      (Icc 0 T) := by
  let ν := mu.restrict Omega
  have hess_smul : ∀ t ∈ Icc 0 T,
      essSup (W1p.value (Real.exp (-μ * t) • u t)) ν =
        Real.exp (-μ * t) * essSup (W1p.value (u t)) ν := by
    intro t ht
    set c := Real.exp (-μ * t)
    have hc : 0 < c := Real.exp_pos (-μ * t)
    have hmem_t : MemLp (W1p.value (u t)) ⊤ ν := hu_memLp t ht
    have hmem_ct : MemLp (W1p.value (c • u t)) ⊤ ν :=
      (hmem_t.const_smul c).ae_eq (W1p.value_smul_ae c (u t)).symm
    have hle1 : essSup (W1p.value (c • u t)) ν ≤ c * essSup (W1p.value (u t)) ν := by
      refine essSup_le_of_ae_le _ ?_ (isCoboundedUnder_le_ae_of_memLp_top hmem_ct)
      filter_upwards [W1p.value_smul_ae c (u t),
        ae_le_essSup (isBoundedUnder_le_ae_of_memLp_top hmem_t)] with x hsmul hle
      rw [hsmul, Pi.smul_apply, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left hle hc.le
    have hle2 : essSup (W1p.value (u t)) ν ≤ c⁻¹ * essSup (W1p.value (c • u t)) ν := by
      refine essSup_le_of_ae_le _ ?_ (isCoboundedUnder_le_ae_of_memLp_top hmem_t)
      filter_upwards [W1p.value_smul_ae c (u t),
        ae_le_essSup (isBoundedUnder_le_ae_of_memLp_top hmem_ct)] with x hsmul hle
      rw [hsmul, Pi.smul_apply, smul_eq_mul] at hle
      have h1 : c⁻¹ * (c * W1p.value (u t) x) ≤ c⁻¹ * essSup (W1p.value (c • u t)) ν :=
        mul_le_mul_of_nonneg_left hle (inv_pos.mpr hc).le
      rwa [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] at h1
    have hle2' : c * essSup (W1p.value (u t)) ν ≤ essSup (W1p.value (c • u t)) ν := by
      have hmul := mul_le_mul_of_nonneg_left hle2 hc.le
      rwa [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul] at hmul
    exact le_antisymm hle1 hle2'
  have hcont_u : ContinuousOn (fun t ↦ essSup (W1p.value (u t)) ν) (Icc 0 T) := by
    intro t₀ ht₀
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    have hhalf : 0 < ε / 2 := half_pos hε
    obtain ⟨δ, hδ, hball⟩ :=
      Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp (hu_cont t₀ ht₀ (ε / 2) hhalf))
    refine ⟨δ, hδ, fun t ht hdist ↦ ?_⟩
    have hae := hball hdist ht
    have hmem_t := hu_memLp t ht
    have hmem_t₀ := hu_memLp t₀ ht₀
    have h1 : essSup (W1p.value (u t)) ν ≤ essSup (W1p.value (u t₀)) ν + ε / 2 := by
      refine essSup_le_of_ae_le _ ?_ (isCoboundedUnder_le_ae_of_memLp_top hmem_t)
      filter_upwards [hae,
        ae_le_essSup (isBoundedUnder_le_ae_of_memLp_top hmem_t₀)] with x hx hle₀
      have hsub : W1p.value (u t) x - W1p.value (u t₀) x ≤ ε / 2 :=
        (le_abs_self _).trans hx
      linarith
    have h2 : essSup (W1p.value (u t₀)) ν ≤ essSup (W1p.value (u t)) ν + ε / 2 := by
      refine essSup_le_of_ae_le _ ?_ (isCoboundedUnder_le_ae_of_memLp_top hmem_t₀)
      filter_upwards [hae,
        ae_le_essSup (isBoundedUnder_le_ae_of_memLp_top hmem_t)] with x hx hle_t
      have hsub : W1p.value (u t₀) x - W1p.value (u t) x ≤ ε / 2 := by
        rw [abs_sub_comm] at hx
        exact (le_abs_self _).trans hx
      linarith
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  have hcont_prod :
      ContinuousOn (fun t ↦ Real.exp (-μ * t) * essSup (W1p.value (u t)) ν) (Icc 0 T) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul hcont_u
  exact hcont_prod.congr hess_smul

/-- **Theorem 3.1** (maximum principle for weak solutions,
`main.tex:547-563, 618-704`): let $0 < \alpha < 1$, $T > 0$,
$\lambda \ge 0$, and $c(x, t) \ge -\lambda$ almost everywhere on $\Omega$ for all $t \in (0, T]$.
Suppose $u : \mathbb{R} \to H^1(\Omega)$ satisfies:
- $u(\cdot, 0) \le 0$ almost everywhere in $\Omega$,
- $u(\cdot, t) \le 0$ on $\partial\Omega$ (`IsWeakBoundaryNonpos (u t)`) for all $t \in [0, T]$,
- $u \in C([0, T]; L_\infty(\Omega)) \cap W^{1, \infty}(\epsilon, t; L_\infty(\Omega))$ for all
  $0 < \epsilon < t \le T$, with `IsCaputoAdmissible α T (spatialPairing u χ)` for every
  $\chi \in H^1_0(\Omega)$,
- the elliptic and drift bound `IsEllipticDriftBounded` with constant $C_{\mathcal{L}}$ on
  $(0, T]$, and
- the weak differential inequality
  $\langle (D_t^\alpha + \mathcal{L}(t) + c(\cdot, t)) u(\cdot, t), \chi \rangle \le 0$ for all
  $t \in (0, T]$ and all a.e.-nonnegative $\chi \in H^1_0(\Omega)$.

Then for every $t \in [0, T]$, $u(\cdot, t) \le 0$ almost everywhere on $\Omega$ and
$\mathrm{ess\,sup}_\Omega u(\cdot, t) \le 0$. -/
theorem weak_maximum_principle {d : ℕ}
    {mu : Measure (EuclideanSpace ℝ (Fin d))} [mu.IsAddHaarMeasure]
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    [IsFiniteMeasure (mu.restrict Omega)]
    {α T lam C_L : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 < T) (hlam : 0 ≤ lam)
    {a : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin d) ℝ}
    {b : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {c : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hL : ∀ t ∈ Ioc 0 T, IsEllipticDriftBounded mu Omega (fun x ↦ a x t) (fun x ↦ b x t) C_L)
    (hc_ge : ∀ t ∈ Ioc 0 T, ∀ᵐ x ∂mu.restrict Omega, -lam ≤ c x t)
    {u : ℝ → W1p mu Omega 2}
    (hu_init : ∀ᵐ x ∂mu.restrict Omega, W1p.value (u 0) x ≤ 0)
    (hu_bdry : ∀ t ∈ Icc 0 T, IsWeakBoundaryNonpos (u t))
    (hu_memLp : ∀ t ∈ Icc 0 T, MemLp (W1p.value (u t)) ⊤ (mu.restrict Omega))
    (hu_cont : ∀ t₀ ∈ Icc 0 T, ∀ ε > 0, ∀ᶠ t in 𝓝[Icc 0 T] t₀,
      ∀ᵐ x ∂mu.restrict Omega, |W1p.value (u t) x - W1p.value (u t₀) x| ≤ ε)
    (hu_lip : ∀ ⦃ε t : ℝ⦄, 0 < ε → ε < t → t ≤ T →
      ∃ L : ℝ, 0 ≤ L ∧ ∀ s₁ ∈ Icc ε t, ∀ s₂ ∈ Icc ε t,
        ∀ᵐ x ∂mu.restrict Omega, |W1p.value (u s₁) x - W1p.value (u s₂) x| ≤ L * |s₁ - s₂|)
    (hu_adm : ∀ χ ∈ w1p0Submodule mu Omega 2, IsCaputoAdmissible α T (spatialPairing u χ))
    (hc_int : ∀ t ∈ Ioc 0 T, ∀ χ ∈ w1p0Submodule mu Omega 2,
      Integrable (fun x ↦ c x t * W1p.value (u t) x * W1p.value χ x) (mu.restrict Omega))
    (hsub : ∀ t ∈ Ioc 0 T, ∀ χ ∈ w1p0Submodule mu Omega 2,
      (∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value χ x) →
        caputoTimeDeriv α (spatialPairing u χ) t + weakEllipticPairing a b t (u t) χ +
          (∫ x in Omega, c x t * W1p.value (u t) x * W1p.value χ x ∂mu) ≤ 0) :
    ∀ t ∈ Icc 0 T,
      (∀ᵐ x ∂mu.restrict Omega, W1p.value (u t) x ≤ 0) ∧
      essSup (W1p.value (u t)) (mu.restrict Omega) ≤ 0 := by
  intro t ht
  suffices hae_nonpos : ∀ᵐ x ∂mu.restrict Omega, W1p.value (u t) x ≤ 0 by
    exact ⟨hae_nonpos, essSup_nonpos_of_ae_nonpos (mu.restrict Omega) hae_nonpos⟩
  let ν := mu.restrict Omega
  by_cases hν_zero : ν = 0
  · simp [ν, hν_zero]
  · have hν_ne : (ae ν).NeBot := ae_neBot.mpr hν_zero
    let μ : ℝ := lam ^ (1 / α)
    have hμ : 0 ≤ μ := Real.rpow_nonneg hlam (1 / α)
    have hμα : μ ^ α = lam := by
      dsimp [μ]
      rw [← Real.rpow_mul hlam, one_div_mul_cancel hα0.ne', Real.rpow_one]
    let uHat : ℝ → W1p mu Omega 2 := fun s ↦ Real.exp (-μ * s) • u s
    let S : ℝ → ℝ := fun s ↦ essSup (W1p.value (uHat s)) ν
    have hS_cont : ContinuousOn S (Icc 0 T) :=
      continuousOn_essSup_value_exp_smul hν_ne μ hu_memLp hu_cont
    have hS0 : S 0 ≤ 0 := by
      dsimp [S, uHat]
      refine essSup_nonpos_of_ae_nonpos ν ?_
      filter_upwards [W1p.value_smul_ae (Real.exp (-μ * 0)) (u 0), hu_init] with x hsmul h0
      rw [hsmul, Pi.smul_apply, smul_eq_mul, mul_zero, Real.exp_zero, one_mul]
      exact h0
    obtain ⟨t₀, ht₀_mem, ht₀_max⟩ :=
      isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hT.le) hS_cont
    let M : ℝ := S t₀
    have hM_nonpos : M ≤ 0 := by
      rcases eq_or_lt_of_le ht₀_mem.1 with rfl | ht₀_pos
      · exact hS0
      · have ht₀_Ioc : t₀ ∈ Ioc 0 T := ⟨ht₀_pos, ht₀_mem.2⟩
        by_contra hM_pos
        push Not at hM_pos
        have huHat_le : ∀ s ∈ Icc 0 T, ∀ᵐ x ∂ν, W1p.value (uHat s) x ≤ M := by
          intro s hs
          have hmem_s : MemLp (W1p.value (uHat s)) ⊤ ν :=
            ((hu_memLp s hs).const_smul (Real.exp (-μ * s))).ae_eq
              (W1p.value_smul_ae (Real.exp (-μ * s)) (u s)).symm
          have hSs : S s ≤ M := ht₀_max hs
          filter_upwards [ae_le_essSup (isBoundedUnder_le_ae_of_memLp_top hmem_s)] with x hx
          exact hx.trans hSs
        obtain ⟨B, hB0, hB⟩ := exists_ae_abs_le_of_memLp_top (hu_memLp t₀ ht₀_mem)
        obtain ⟨L, hL0, hLip⟩ :=
          hu_lip (half_pos ht₀_pos) (half_lt_self ht₀_pos) ht₀_mem.2
        let C₀ : ℝ := L + μ * B
        have hC₀ : 0 ≤ C₀ := add_nonneg hL0 (mul_nonneg hμ hB0)
        let δ₀ : ℝ := min (M / 2) (t₀ / 2)
        have hδ₀ : 0 < δ₀ := lt_min (half_pos hM_pos) (half_pos ht₀_pos)
        have hest : ∀ ε ∈ Ioo 0 δ₀,
            luchkoOmega α μ t₀ * (M - ε) - ε ^ (1 - α) - C₀ * (α / (1 - α)) * ε ^ (1 - α) ≤
              Real.Gamma (1 - α) * ε * C_L := by
          intro ε hε
          have hε0 : 0 < ε := hε.1
          have hεM2 : ε < M / 2 := hε.2.trans_le (min_le_left _ _)
          have hεt2 : ε < t₀ / 2 := hε.2.trans_le (min_le_right _ _)
          have hεt : ε < t₀ := hεt2.trans (half_lt_self ht₀_pos)
          have hM' : 0 ≤ M - ε := by linarith
          have hM'_lt : M - ε < S t₀ := sub_lt_self M hε0
          have hsupp : ν {x | M - ε < W1p.value (uHat t₀) x} ≠ 0 :=
            measure_lt_value_ne_zero_of_lt_essSup hM' hM'_lt
          let χ : W1p mu Omega 2 := normalizedPosPartAbove hM' (uHat t₀)
          have hbdry_hat : IsWeakBoundaryNonpos (uHat t₀) :=
            (hu_bdry t₀ ht₀_mem).smul_of_nonneg (Real.exp_pos (-μ * t₀)).le
          have hχ_mem : χ ∈ w1p0Submodule mu Omega 2 :=
            hbdry_hat.normalizedPosPartAbove_mem_w1p0Submodule hM'
          have hχ_nonneg : ∀ᵐ x ∂ν, 0 ≤ W1p.value χ x :=
            value_normalizedPosPartAbove_nonneg_ae hM' (uHat t₀)
          have hχ_int : ∫ x in Omega, W1p.value χ x ∂mu = 1 :=
            integral_value_normalizedPosPartAbove hM' hsupp
          obtain ⟨hcap_le, hv0⟩ :=
            caputoTimeDeriv_spatialPairing_sub_lambda_le hε0.le hM' (hL t₀ ht₀_Ioc) hu_init
              (huHat_le t₀ ht₀_mem) (hc_int t₀ ht₀_Ioc χ hχ_mem) (hc_ge t₀ ht₀_Ioc)
              (hsub t₀ ht₀_Ioc χ hχ_mem hχ_nonneg)
          have hvt₀ : M - ε ≤ expRescale μ (spatialPairing u χ) t₀ := by
            rw [← spatialPairing_exp_smul_apply, spatialPairing_def]
            exact le_integral_mul_value_normalizedPosPartAbove hM' hsupp
          have hfar : ∀ s ∈ Ioo 0 (t₀ - ε),
              -ε ≤ expRescale μ (spatialPairing u χ) t₀ -
                expRescale μ (spatialPairing u χ) s := by
            intro s hs
            exact neg_sub_le_expRescale_spatialPairing_sub hχ_nonneg hχ_int hvt₀
              (huHat_le s ⟨hs.1.le, (hs.2.trans (sub_lt_self t₀ hε0)).le.trans ht₀_mem.2⟩)
          have hnear : ∀ s ∈ Ioo (t₀ - ε) t₀,
              -C₀ * (t₀ - s) ≤
                expRescale μ (spatialPairing u χ) t₀ - expRescale μ (spatialPairing u χ) s := by
            intro s hs
            have hs_Icc : s ∈ Icc (t₀ / 2) t₀ := ⟨by linarith [hs.1], hs.2.le⟩
            have ht₀_Icc : t₀ ∈ Icc (t₀ / 2) t₀ := ⟨(half_lt_self ht₀_pos).le, le_rfl⟩
            have hlip_s :=
              ae_abs_value_exp_smul_sub_le hμ (by linarith [hs.1]) hs.2.le hB
                (hLip t₀ ht₀_Icc s hs_Icc)
            have habs := abs_expRescale_spatialPairing_sub_le hχ_nonneg hχ_int hlip_s
            have hneg := neg_le_of_abs_le habs
            linarith
          exact perturbed_luchkoOmega_estimate hα0 hα1 hμ hμα.ge hC₀ (hu_adm χ hχ_mem) hv0
            ht₀_Ioc hε0 hεt hM' hcap_le hvt₀ hfar hnear
        have hnonpos :=
          (nonpos_of_perturbed_luchkoOmega_estimate hα0 hα1 hμ ht₀_pos hδ₀ hest).2
        exact hM_pos.not_ge hnonpos
    have hSt : S t ≤ 0 := (ht₀_max ht).trans hM_nonpos
    have hmem_hat : MemLp (W1p.value (uHat t)) ⊤ ν :=
      ((hu_memLp t ht).const_smul (Real.exp (-μ * t))).ae_eq
        (W1p.value_smul_ae (Real.exp (-μ * t)) (u t)).symm
    filter_upwards [W1p.value_smul_ae (Real.exp (-μ * t)) (u t),
      ae_le_essSup (isBoundedUnder_le_ae_of_memLp_top hmem_hat)] with x hsmul hle
    have hhat_nonpos : W1p.value (uHat t) x ≤ 0 := hle.trans hSt
    rw [hsmul, Pi.smul_apply, smul_eq_mul] at hhat_nonpos
    exact nonpos_of_mul_nonpos_right hhat_nonpos (Real.exp_pos (-μ * t))

/-- Variant of Theorem 3.1 (`main.tex:559`) with the literal negative reaction
sign $(D_t^\alpha + \mathcal{L}(t) - c(\cdot, t)) u \le 0$ under the Section 3 standing upper bound
$c(x, t) \le \lambda'$ almost everywhere ($\lambda' \ge 0$): setting $\tilde c := -c \ge -\lambda'$
reduces directly to `weak_maximum_principle`. -/
theorem weak_maximum_principle_sub_reaction {d : ℕ}
    {mu : Measure (EuclideanSpace ℝ (Fin d))} [mu.IsAddHaarMeasure]
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    [IsFiniteMeasure (mu.restrict Omega)]
    {α T lam' C_L : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 < T) (hlam' : 0 ≤ lam')
    {a : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin d) ℝ}
    {b : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {c : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hL : ∀ t ∈ Ioc 0 T, IsEllipticDriftBounded mu Omega (fun x ↦ a x t) (fun x ↦ b x t) C_L)
    (hc_le : ∀ t ∈ Ioc 0 T, ∀ᵐ x ∂mu.restrict Omega, c x t ≤ lam')
    {u : ℝ → W1p mu Omega 2}
    (hu_init : ∀ᵐ x ∂mu.restrict Omega, W1p.value (u 0) x ≤ 0)
    (hu_bdry : ∀ t ∈ Icc 0 T, IsWeakBoundaryNonpos (u t))
    (hu_memLp : ∀ t ∈ Icc 0 T, MemLp (W1p.value (u t)) ⊤ (mu.restrict Omega))
    (hu_cont : ∀ t₀ ∈ Icc 0 T, ∀ ε > 0, ∀ᶠ t in 𝓝[Icc 0 T] t₀,
      ∀ᵐ x ∂mu.restrict Omega, |W1p.value (u t) x - W1p.value (u t₀) x| ≤ ε)
    (hu_lip : ∀ ⦃ε t : ℝ⦄, 0 < ε → ε < t → t ≤ T →
      ∃ L : ℝ, 0 ≤ L ∧ ∀ s₁ ∈ Icc ε t, ∀ s₂ ∈ Icc ε t,
        ∀ᵐ x ∂mu.restrict Omega, |W1p.value (u s₁) x - W1p.value (u s₂) x| ≤ L * |s₁ - s₂|)
    (hu_adm : ∀ χ ∈ w1p0Submodule mu Omega 2, IsCaputoAdmissible α T (spatialPairing u χ))
    (hc_int : ∀ t ∈ Ioc 0 T, ∀ χ ∈ w1p0Submodule mu Omega 2,
      Integrable (fun x ↦ c x t * W1p.value (u t) x * W1p.value χ x) (mu.restrict Omega))
    (hsub : ∀ t ∈ Ioc 0 T, ∀ χ ∈ w1p0Submodule mu Omega 2,
      (∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value χ x) →
        caputoTimeDeriv α (spatialPairing u χ) t + weakEllipticPairing a b t (u t) χ -
          (∫ x in Omega, c x t * W1p.value (u t) x * W1p.value χ x ∂mu) ≤ 0) :
    ∀ t ∈ Icc 0 T,
      (∀ᵐ x ∂mu.restrict Omega, W1p.value (u t) x ≤ 0) ∧
      essSup (W1p.value (u t)) (mu.restrict Omega) ≤ 0 := by
  refine weak_maximum_principle (c := fun x t ↦ -c x t) hα0 hα1 hT hlam' hL ?_ hu_init hu_bdry
    hu_memLp hu_cont hu_lip hu_adm ?_ ?_
  · intro t ht
    filter_upwards [hc_le t ht] with x hx
    exact neg_le_neg hx
  · intro t ht χ hχ
    have hfun :
        (fun x ↦ -c x t * W1p.value (u t) x * W1p.value χ x) =
          fun x ↦ -(c x t * W1p.value (u t) x * W1p.value χ x) := by
      ext x
      ring
    rw [hfun]
    exact (hc_int t ht χ hχ).neg
  · intro t ht χ hχ hχ_nonneg
    have hfun :
        (fun x ↦ -c x t * W1p.value (u t) x * W1p.value χ x) =
          fun x ↦ -(c x t * W1p.value (u t) x * W1p.value χ x) := by
      ext x
      ring
    rw [hfun, integral_neg, ← sub_eq_add_neg]
    exact hsub t ht χ hχ hχ_nonneg

/-- The identity function $v(t) = t$ is Caputo-admissible on $[0, T]$ for every $0 < \alpha < 1$
and $T \in \mathbb{R}$. -/
theorem isCaputoAdmissible_id {α : ℝ} (hα1 : α < 1) (T : ℝ) :
    IsCaputoAdmissible α T (fun t : ℝ ↦ t) where
  continuousOn_Icc := continuousOn_id
  lipschitzOnWith_Icc _ _ _ _ _ := ⟨1, LipschitzWith.id.lipschitzOnWith⟩
  riemannLiouvilleIntegrable t _ := by
    have hderiv : deriv (fun s : ℝ ↦ s) = fun _ ↦ (1 : ℝ) := funext fun _ ↦ deriv_id _
    rw [hderiv]
    exact ContinuousOn.riemannLiouvilleIntegrable (by linarith) continuousOn_const

/-- For $0 < \alpha < 1$ and $t > 0$, the Caputo time derivative of $v(t) = t$ is
$D_t^\alpha v(t) = \frac{t^{1 - \alpha}}{\Gamma(2 - \alpha)}$ (matching `caputoDeriv_sub_rpow` with
$a = 0, \beta = 1$). -/
theorem caputoTimeDeriv_id {α t : ℝ} (hα1 : α < 1) (ht : 0 < t) :
    caputoTimeDeriv α (fun s : ℝ ↦ s) t = t ^ (1 - α) / Real.Gamma (2 - α) := by
  rw [caputoTimeDeriv_def]
  have hpow := caputoDeriv_sub_rpow (α := α) (β := 1) (a := 0) (x := t) hα1 one_pos ht
  have hcongr :
      caputoDeriv α 0 (fun s : ℝ ↦ s) t = caputoDeriv α 0 (fun s : ℝ ↦ (s - 0) ^ (1 : ℝ)) t := by
    rw [caputoDeriv_def, caputoDeriv_def]
    refine riemannLiouvilleIntegral_congr fun s _ ↦ ?_
    have hfun : (fun u : ℝ ↦ (u - 0) ^ (1 : ℝ)) = fun u : ℝ ↦ u := by
      ext u
      simp
    rw [hfun]
  have hG2 : Real.Gamma (1 + 1) = 1 := by
    rw [Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one]
  rw [hcongr, hpow, hG2, show (1 : ℝ) + 1 - α = 2 - α by ring, sub_zero]
  ring

/-- **Counterexample Witness for Unbounded Positive Reaction under Literal $-c$**
(`main.tex:548, 559`): if $(D_t^\alpha - c(t)) v(t) \le 0$ is assumed with only the lower bound
$c(t) \ge -\lambda$ ($\lambda \ge 0$, as written in Theorem 3.1 line 548) and no upper bound on
$c(t)$, then for every $0 < \alpha < 1$ and $\lambda \ge 0$, the Caputo-admissible function
$v(t) = t$ on $[0, 1]$ and reaction coefficient $c(t) = \frac{t^{-\alpha}}{\Gamma(2 - \alpha)}$
satisfy $v(0) = 0$, $c(t) \ge 0 \ge -\lambda$ for all $t \in (0, 1]$, and
$D_t^\alpha v(t) - c(t) v(t) = 0 \le 0$ for all $t \in (0, 1]$, yet $v(t) > 0$ on $(0, 1]$ (in
particular $v(1) = 1 > 0$). -/
theorem exists_counterexample_weak_sub_reaction_unbounded
    {α lam : ℝ} (_hα0 : 0 < α) (hα1 : α < 1) (hlam : 0 ≤ lam) :
    ∃ (v c : ℝ → ℝ),
      IsCaputoAdmissible α 1 v ∧
      v 0 = 0 ∧
      (∀ t ∈ Ioc 0 1, -lam ≤ c t) ∧
      (∀ t ∈ Ioc 0 1, caputoTimeDeriv α v t - c t * v t ≤ 0) ∧
      (∀ t ∈ Ioc 0 1, 0 < v t) ∧
      v 1 = 1 := by
  refine ⟨fun t ↦ t, fun t ↦ t ^ (-α) / Real.Gamma (2 - α),
    isCaputoAdmissible_id hα1 1, rfl, ?_, ?_, fun _ ht ↦ ht.1, rfl⟩
  · intro t ht
    have hG : 0 < Real.Gamma (2 - α) := Real.Gamma_pos_of_pos (by linarith)
    have hc_pos : 0 ≤ t ^ (-α) / Real.Gamma (2 - α) :=
      div_nonneg (Real.rpow_nonneg ht.1.le _) hG.le
    linarith
  · intro t ht
    rw [caputoTimeDeriv_id hα1 ht.1]
    have hrpow : t ^ (-α) * t = t ^ (1 - α) := by
      rw [show t ^ (-α) * t = t ^ (-α) * t ^ (1 : ℝ) by rw [Real.rpow_one],
        ← Real.rpow_add ht.1]
      congr 1
      ring
    have heq : t ^ (-α) / Real.Gamma (2 - α) * t = t ^ (1 - α) / Real.Gamma (2 - α) := by
      rw [div_mul_eq_mul_div, hrpow]
    linarith

end Papers.arxiv_2202_10220
