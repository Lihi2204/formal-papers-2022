module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Priyadarshi Mukherjee, Constantinos Psomas,
   Ioannis Krikidis, "On the Level Crossing Rate of Fluid Antenna Systems", arXiv:2205.01711
   (v1), https://arxiv.org/abs/2205.01711. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Papers.arxiv_2205_01711.EnvelopeLaw
public import Papers.arxiv_2205_01711.MarcumQ
public import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Level Crossing Rate for $N$-Port Fluid Antenna Systems

Formalizes the level crossing rate (LCR) definitions, general $N$-port closed-form expression,
zero-correlation i.i.d. selection-combining reduction, and unit-correlation single-port Rayleigh
reduction of Priyadarshi Mukherjee, Constantinos Psomas, and Ioannis Krikidis, *On the Level
Crossing Rate of Fluid Antenna Systems* (`arXiv:2205.01711v1`).

## Main declarations

* `Papers.arxiv_2205_01711.riceLevelCrossingRate`,
  `Papers.arxiv_2205_01711.riceLevelCrossingRate_of_factorized`: Rice's level crossing rate
  formula $L(r_{\mathrm{th}}) = \int_0^\infty \dot{r}\, p_{\dot{R} R}(\dot{r}, r_{\mathrm{th}})\,
  d\dot{r}$ and its factorized form.
* `Papers.arxiv_2205_01711.envelopeDerivativeStdDev`,
  `Papers.arxiv_2205_01711.envelopeDerivativeVariance`,
  `Papers.arxiv_2205_01711.envelopeDerivativePDF`,
  `Papers.arxiv_2205_01711.integral_mul_gaussianPDFReal_zero_Ioi`,
  `Papers.arxiv_2205_01711.integral_mul_envelopeDerivativePDF_Ioi`: Gaussian envelope
  time-derivative density $\mathcal{N}(0, \pi^2 \sigma^2 f_D^2)$ and its half-line first moment
  $\sqrt{\pi / 2}\, \sigma f_D$.
* `Papers.arxiv_2205_01711.insertPortEnvelope`,
  `Papers.arxiv_2205_01711.fasPortMarginalIntegral`,
  `Papers.arxiv_2205_01711.fasJointDerivativeEnvelopePDF`,
  `Papers.arxiv_2205_01711.riceLevelCrossingRate_isotropicRayleigh`,
  `Papers.arxiv_2205_01711.sum_fasPortMarginalIntegral_eq_add_erase_zero`,
  `Papers.arxiv_2205_01711.fasPortMarginalIntegral_zero`,
  `Papers.arxiv_2205_01711.fasPortMarginalIntegral_of_ne_zero`: joint derivative-envelope PDF
  and evaluation of the $(N-1)$-fold spatial marginal integrals in terms of $Q_1$.
* `Papers.arxiv_2205_01711.fasLevelCrossingRateClosedForm`,
  `Papers.arxiv_2205_01711.fasLevelCrossingRate_eq_closedForm`,
  `Papers.arxiv_2205_01711.fasLevelCrossingRate_spatialCorrelationVec_eq_closedForm`: closed-form
  $N$-port FAS level crossing rate and its instantiation on `spatialCorrelationVec N W` for
  $W \in (0, 0.38]$.
* `Papers.arxiv_2205_01711.iidSelectionCombiningLCR`,
  `Papers.arxiv_2205_01711.fasLevelCrossingRateClosedForm_zero_corr`,
  `Papers.arxiv_2205_01711.fasLevelCrossingRate_zero_corr`: zero spatial correlation reduction to
  the $N$-branch i.i.d. selection-combining LCR.
* `Papers.arxiv_2205_01711.singlePortRayleighLCR`,
  `Papers.arxiv_2205_01711.fasLevelCrossingRate_fullyCorrelated`,
  `Papers.arxiv_2205_01711.fasLevelCrossingRate_fullyCorrelated_of_hasLaw`: unit spatial
  correlation reduction on the canonical Rayleigh density `ProbabilityTheory.rayleighPDFReal`.

## Source correspondence

* `Draft_SPAWC22.tex` (`arXiv:2205.01711v1`):
  - Section III, Eq. (5),  (line 99): `riceLevelCrossingRate`,
    `riceLevelCrossingRate_of_factorized`.
  - Appendix A, Eqs. (11)–(17), , , , ,
    , ,  (lines 195–246): `envelopeDerivativeStdDev`,
    `envelopeDerivativeVariance`, `envelopeDerivativePDF`,
    `integral_mul_envelopeDerivativePDF_Ioi`, `insertPortEnvelope`, `fasPortMarginalIntegral`,
    `fasJointDerivativeEnvelopePDF`, `riceLevelCrossingRate_fasJointDerivativeEnvelopePDF`,
    `riceLevelCrossingRate_isotropicRayleigh`, `sum_fasPortMarginalIntegral_eq_add_erase_zero`,
    `fasPortMarginalIntegral_zero_eq_prod_integral`, `fasPortMarginalIntegral_zero`,
    `fasPortMarginalIntegral_of_ne_zero`.
  - Section III, Theorem 1, , Eq. (6),  (lines 102–114):
    `fasLevelCrossingRateClosedForm`, `fasLevelCrossingRate_eq_closedForm`,
    `fasLevelCrossingRate_spatialCorrelationVec_eq_closedForm`.
  - Section III, Corollary 1, , Eq. (7),  (lines 116–128):
    `iidSelectionCombiningLCR`, `fasLevelCrossingRateClosedForm_zero_corr`,
    `fasLevelCrossingRate_zero_corr`.
  - Section III, Corollary 2, , Eq. (9) (lines 131–140) and Appendix B,
    , Eq. (18) (lines 248–256): `singlePortRayleighLCR`,
    `fasLevelCrossingRate_fullyCorrelated_step_a`, `fasLevelCrossingRate_fullyCorrelated`,
    `fasLevelCrossingRate_fullyCorrelated_of_hasLaw`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2205_01711

/-! ### Rice's level crossing rate formula -/

/-- Rice's level crossing rate formula
$L(r_{\mathrm{th}}) = \int_0^\infty \dot{r}\, p_{\dot{R} R}(\dot{r}, r_{\mathrm{th}})\, d\dot{r}$.
-/
def riceLevelCrossingRate (pJoint : ℝ → ℝ → ℝ) (rth : ℝ) : ℝ :=
  ∫ rdot in Ioi (0 : ℝ), rdot * pJoint rdot rth

/-- Unfolds `riceLevelCrossingRate` to its defining improper integral over $(0, \infty)$. -/
theorem riceLevelCrossingRate_def (pJoint : ℝ → ℝ → ℝ) (rth : ℝ) :
    riceLevelCrossingRate pJoint rth = ∫ rdot in Ioi (0 : ℝ), rdot * pJoint rdot rth := by rfl

/-- When $p_{\dot{R} R}(\dot{r}, r) = p_{\dot{R}}(\dot{r}) p_R(r)$, Rice's LCR factors as
$p_R(r_{\mathrm{th}}) \int_0^\infty \dot{r}\, p_{\dot{R}}(\dot{r})\, d\dot{r}$. -/
theorem riceLevelCrossingRate_of_factorized (pDot pEnv : ℝ → ℝ) (rth : ℝ) :
    riceLevelCrossingRate (fun rdot r ↦ pDot rdot * pEnv r) rth =
      pEnv rth * ∫ rdot in Ioi (0 : ℝ), rdot * pDot rdot := by
  unfold riceLevelCrossingRate
  have hfun : (fun rdot : ℝ ↦ rdot * (pDot rdot * pEnv rth)) =
      fun rdot : ℝ ↦ pEnv rth * (rdot * pDot rdot) := by ext rdot; ring
  rw [hfun, integral_const_mul]

/-! ### Gaussian envelope time-derivative density and first moment -/

/-- Standard deviation $\sigma_{\dot{X}} = \pi \sigma f_D$ of the envelope time derivative
$\lvert\dot{h}_i\rvert$ under isotropic Rayleigh fading. -/
def envelopeDerivativeStdDev (σ fD : ℝ) : ℝ :=
  π * σ * fD

/-- Unfolds `envelopeDerivativeStdDev`. -/
theorem envelopeDerivativeStdDev_def (σ fD : ℝ) :
    envelopeDerivativeStdDev σ fD = π * σ * fD := by rfl

/-- Variance $\sigma_{\dot{X}}^2 = (\pi \sigma f_D)^2 \in \mathbb{R}_{\ge 0}$ of the envelope time
derivative $\lvert\dot{h}_i\rvert$ under isotropic Rayleigh fading. -/
def envelopeDerivativeVariance (σ fD : ℝ) : ℝ≥0 :=
  ((π * σ * fD) ^ 2).toNNReal

/-- Unfolds `envelopeDerivativeVariance`. -/
theorem envelopeDerivativeVariance_def (σ fD : ℝ) :
    envelopeDerivativeVariance σ fD = ((π * σ * fD) ^ 2).toNNReal := by rfl

@[simp]
theorem coe_envelopeDerivativeVariance (σ fD : ℝ) :
    (envelopeDerivativeVariance σ fD : ℝ) = (π * σ * fD) ^ 2 :=
  Real.coe_toNNReal _ (sq_nonneg _)

/-- Zero-mean Gaussian PDF $p_{\lvert\dot{h}_i\rvert}(\dot{x}) =
\mathcal{N}(0, \pi^2 \sigma^2 f_D^2)(\dot{x})$ of the envelope time derivative at port $i$ under
isotropic Rayleigh scattering. -/
def envelopeDerivativePDF (σ fD xdot : ℝ) : ℝ :=
  ProbabilityTheory.gaussianPDFReal 0 (envelopeDerivativeVariance σ fD) xdot

/-- Unfolds `envelopeDerivativePDF` to `ProbabilityTheory.gaussianPDFReal`. -/
theorem envelopeDerivativePDF_def (σ fD xdot : ℝ) :
    envelopeDerivativePDF σ fD xdot =
      ProbabilityTheory.gaussianPDFReal 0 (envelopeDerivativeVariance σ fD) xdot := by rfl

/-- Positive half-line first moment of a zero-mean Gaussian density: for every variance
$v \in \mathbb{R}_{\ge 0}$,
$\int_0^\infty \dot{x}\, \mathcal{N}(0, v)(\dot{x})\, d\dot{x} = \sqrt{v} / \sqrt{2\pi}$. -/
theorem integral_mul_gaussianPDFReal_zero_Ioi (v : ℝ≥0) :
    (∫ xdot in Ioi (0 : ℝ), xdot * ProbabilityTheory.gaussianPDFReal 0 v xdot) =
      √(v : ℝ) / √(2 * π) := by
  by_cases hv : v = 0
  · subst hv; simp [ProbabilityTheory.gaussianPDFReal_def]
  · have hv_pos : 0 < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
    have hfun : (fun xdot : ℝ ↦ xdot * ProbabilityTheory.gaussianPDFReal 0 v xdot) =
        fun xdot : ℝ ↦
          (√(2 * π * (v : ℝ)))⁻¹ * (xdot * Real.exp (-xdot ^ 2 / (2 * (v : ℝ)))) := by
      ext xdot; rw [ProbabilityTheory.gaussianPDFReal_def]; simp only [sub_zero]; ring
    rw [hfun, integral_const_mul]
    have hInt :
        (∫ xdot in Ioi (0 : ℝ), xdot * Real.exp (-xdot ^ 2 / (2 * (v : ℝ)))) = (v : ℝ) := by
      have hderiv : ∀ x ∈ Ici (0 : ℝ),
          HasDerivAt (fun t : ℝ ↦ -(v : ℝ) * Real.exp (-t ^ 2 / (2 * (v : ℝ))))
            (x * Real.exp (-x ^ 2 / (2 * (v : ℝ)))) x := by
        intro x _
        have hpow : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
        have h1 : HasDerivAt (fun t : ℝ ↦ -t ^ 2 / (2 * (v : ℝ))) (-x / (v : ℝ)) x := by
          convert hpow.neg.div_const (2 * (v : ℝ)) using 1; field_simp [hv_pos.ne']
        convert h1.exp.const_mul (-(v : ℝ)) using 1; field_simp [hv_pos.ne']
      have hpos : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ x * Real.exp (-x ^ 2 / (2 * (v : ℝ))) := fun x hx ↦ by
        have hx0 : 0 ≤ x := le_of_lt hx
        positivity
      have htend : Tendsto (fun t : ℝ ↦ -(v : ℝ) * Real.exp (-t ^ 2 / (2 * (v : ℝ))))
          atTop (𝓝 0) := by
        rw [show (0 : ℝ) = -(v : ℝ) * 0 by ring]
        refine Tendsto.const_mul (-(v : ℝ)) (Real.tendsto_exp_atBot.comp ?_)
        have h2 : Tendsto (fun t : ℝ ↦ t ^ 2 * (2 * (v : ℝ))⁻¹) atTop atTop :=
          (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_mul_const (by positivity)
        have h3 : Tendsto (fun t : ℝ ↦ -(t ^ 2 * (2 * (v : ℝ))⁻¹)) atTop atBot :=
          tendsto_neg_atTop_atBot.comp h2
        exact h3.congr fun t ↦ by ring
      have h := integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hpos htend
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div,
        Real.exp_zero, mul_one] at h
      linarith
    rw [hInt, Real.sqrt_mul (by positivity)]
    have hsqrt_v : √(v : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hv_pos).ne'
    have hsq : (v : ℝ) = √(v : ℝ) ^ 2 := (Real.sq_sqrt hv_pos.le).symm
    calc (√(2 * π) * √(v : ℝ))⁻¹ * (v : ℝ)
        = √(v : ℝ) ^ 2 / (√(2 * π) * √(v : ℝ)) := by rw [← hsq, inv_mul_eq_div]
      _ = √(v : ℝ) / √(2 * π) := by rw [sq, mul_div_mul_right _ _ hsqrt_v]

/-- Algebraic simplification $\frac{\sigma_{\dot{X}}}{\sqrt{2\pi}} =
\sqrt{\frac{\pi}{2}}\, \sigma f_D$. -/
theorem envelopeDerivativeStdDev_div_sqrt_two_pi (σ fD : ℝ) :
    envelopeDerivativeStdDev σ fD / √(2 * π) = √(π / 2) * σ * fD := by
  unfold envelopeDerivativeStdDev
  have hpi : 0 < π := Real.pi_pos
  have hsqrt_pi : √π ≠ 0 := (Real.sqrt_pos.mpr hpi).ne'
  have hsqrt_two : √2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  have hpi_sq : √π * √π = π := by rw [← sq, Real.sq_sqrt hpi.le]
  rw [Real.sqrt_mul two_pos.le, Real.sqrt_div hpi.le]
  calc π * σ * fD / (√2 * √π)
      = (√π * √π) * σ * fD / (√2 * √π) := by rw [hpi_sq]
    _ = √π / √2 * σ * fD := by field_simp [hsqrt_pi, hsqrt_two]

/-- For $\sigma \ge 0$ and $f_D \ge 0$, the positive half-line first moment of the envelope
derivative density equals $\sigma_{\dot{X}} / \sqrt{2\pi}$. -/
theorem integral_mul_envelopeDerivativePDF_eq_div_sqrt {σ fD : ℝ} (hσ : 0 ≤ σ) (hfD : 0 ≤ fD) :
    (∫ xdot in Ioi (0 : ℝ), xdot * envelopeDerivativePDF σ fD xdot) =
      envelopeDerivativeStdDev σ fD / √(2 * π) := by
  unfold envelopeDerivativePDF
  rw [integral_mul_gaussianPDFReal_zero_Ioi, coe_envelopeDerivativeVariance]
  have hnn : 0 ≤ π * σ * fD := by positivity
  rw [Real.sqrt_sq hnn, envelopeDerivativeStdDev]

/-- For $\sigma \ge 0$ and $f_D \ge 0$,
$\int_0^\infty \dot{x}\, p_{\lvert\dot{h}_i\rvert}(\dot{x})\, d\dot{x} =
\sqrt{\pi / 2}\, \sigma f_D$. -/
theorem integral_mul_envelopeDerivativePDF_Ioi {σ fD : ℝ} (hσ : 0 ≤ σ) (hfD : 0 ≤ fD) :
    (∫ xdot in Ioi (0 : ℝ), xdot * envelopeDerivativePDF σ fD xdot) =
      √(π / 2) * σ * fD := by
  rw [integral_mul_envelopeDerivativePDF_eq_div_sqrt hσ hfD,
    envelopeDerivativeStdDev_div_sqrt_two_pi]

/-! ### Joint derivative-envelope PDF and $(N-1)$-fold spatial marginal split -/

/-- Reconstructs the $N$-port envelope vector $(x_1, \dots, x_i = x, \dots, x_N) \in
(\mathrm{Fin}\, N \to \mathbb{R})$ by fixing port $i$ at value $x$ and placing $y$ at the remaining
$N - 1$ ports $\{k \in \mathrm{Fin}\, N \mid k \neq i\}$ via `(Equiv.piSplitAt i _).symm`. -/
def insertPortEnvelope {N : ℕ} (i : Fin N) (x : ℝ) (y : {k : Fin N // k ≠ i} → ℝ) : Fin N → ℝ :=
  (Equiv.piSplitAt i (fun _ : Fin N ↦ ℝ)).symm (x, y)

/-- Unfolds `insertPortEnvelope`. -/
theorem insertPortEnvelope_def {N : ℕ} (i : Fin N) (x : ℝ) (y : {k : Fin N // k ≠ i} → ℝ) :
    insertPortEnvelope i x y = (Equiv.piSplitAt i (fun _ : Fin N ↦ ℝ)).symm (x, y) := by rfl

@[simp]
theorem insertPortEnvelope_same {N : ℕ} (i : Fin N) (x : ℝ) (y : {k : Fin N // k ≠ i} → ℝ) :
    insertPortEnvelope i x y i = x := by
  simp [insertPortEnvelope]

@[simp]
theorem insertPortEnvelope_of_ne {N : ℕ} (i : Fin N) (x : ℝ) (y : {k : Fin N // k ≠ i} → ℝ)
    {k : Fin N} (hk : k ≠ i) :
    insertPortEnvelope i x y k = y ⟨k, hk⟩ := by
  simp [insertPortEnvelope, hk]

/-- The map `y ↦ insertPortEnvelope i x y` is continuous on `{k : Fin N // k ≠ i} → ℝ`. -/
theorem continuous_insertPortEnvelope {N : ℕ} (i : Fin N) (x : ℝ) :
    Continuous (insertPortEnvelope i x) := by
  refine continuous_pi fun k ↦ ?_
  by_cases hk : k = i
  · subst hk
    have hfun : (fun y : {j : Fin N // j ≠ k} → ℝ ↦ insertPortEnvelope k x y k) = fun _ ↦ x := by
      ext y; exact insertPortEnvelope_same k x y
    rw [hfun]; exact continuous_const
  · have hfun : (fun y : {j : Fin N // j ≠ i} → ℝ ↦ insertPortEnvelope i x y k) =
        fun y ↦ y ⟨k, hk⟩ := by
      ext y; exact insertPortEnvelope_of_ne i x y hk
    rw [hfun]; exact continuous_apply (⟨k, hk⟩ : {j : Fin N // j ≠ i})

/-- The $(N-1)$-fold spatial marginal integral over $(0, x]^{N-1}$ with port $i$ fixed at $x$. -/
def fasPortMarginalIntegral {N : ℕ} (pEnv : (Fin N → ℝ) → ℝ) (i : Fin N) (x : ℝ) : ℝ :=
  ∫ y : {k : Fin N // k ≠ i} → ℝ in Set.univ.pi (fun _ ↦ Ioc 0 x),
    pEnv (insertPortEnvelope i x y)

/-- Unfolds `fasPortMarginalIntegral`. -/
theorem fasPortMarginalIntegral_def {N : ℕ} (pEnv : (Fin N → ℝ) → ℝ) (i : Fin N) (x : ℝ) :
    fasPortMarginalIntegral pEnv i x =
      ∫ y : {k : Fin N // k ≠ i} → ℝ in Set.univ.pi (fun _ ↦ Ioc 0 x),
        pEnv (insertPortEnvelope i x y) := by rfl

/-- Joint PDF $p_{\lvert\dot{h}\rvert, \lvert h\rvert}(\dot{x}, x)$ of the selected FAS envelope
and its time derivative across the $N$ ports. -/
def fasJointDerivativeEnvelopePDF {N : ℕ} (pDot : Fin N → ℝ → ℝ) (pEnv : (Fin N → ℝ) → ℝ)
    (xdot x : ℝ) : ℝ :=
  ∑ i : Fin N, pDot i xdot * fasPortMarginalIntegral pEnv i x

/-- Unfolds `fasJointDerivativeEnvelopePDF`. -/
theorem fasJointDerivativeEnvelopePDF_def {N : ℕ} (pDot : Fin N → ℝ → ℝ)
    (pEnv : (Fin N → ℝ) → ℝ) (xdot x : ℝ) :
    fasJointDerivativeEnvelopePDF pDot pEnv xdot x =
      ∑ i : Fin N, pDot i xdot * fasPortMarginalIntegral pEnv i x := by rfl

/-- Substituting `fasJointDerivativeEnvelopePDF` into Rice's formula yields the FAS level crossing
rate integral. -/
theorem riceLevelCrossingRate_fasJointDerivativeEnvelopePDF {N : ℕ} (pDot : Fin N → ℝ → ℝ)
    (pEnv : (Fin N → ℝ) → ℝ) (xth : ℝ) :
    riceLevelCrossingRate (fasJointDerivativeEnvelopePDF pDot pEnv) xth =
      ∫ xdot in Ioi (0 : ℝ),
        xdot * ∑ i : Fin N, pDot i xdot * fasPortMarginalIntegral pEnv i xth := by rfl

/-- Under identically distributed isotropic Rayleigh fading across the $N$ ports ($\sigma \ge 0$,
$f_D \ge 0$), the level crossing rate simplifies to $\sqrt{\pi / 2}\, \sigma f_D$ times the sum of
the $N$ port marginal integrals. -/
theorem riceLevelCrossingRate_isotropicRayleigh {N : ℕ} {σ fD : ℝ} (hσ : 0 ≤ σ) (hfD : 0 ≤ fD)
    (pEnv : (Fin N → ℝ) → ℝ) (xth : ℝ) :
    riceLevelCrossingRate
        (fasJointDerivativeEnvelopePDF (fun _ ↦ envelopeDerivativePDF σ fD) pEnv) xth =
      √(π / 2) * σ * fD * ∑ i : Fin N, fasPortMarginalIntegral pEnv i xth := by
  unfold riceLevelCrossingRate fasJointDerivativeEnvelopePDF
  simp_rw [← Finset.mul_sum, ← mul_assoc]
  rw [integral_mul_const, integral_mul_envelopeDerivativePDF_Ioi hσ hfD]

/-- Splitting the sum of $(N-1)$-fold port marginal integrals into the reference port $i = 1$
(`0 : Fin N`) and the remaining ports $i = 2, \dots, N$ (`Finset.univ.erase 0`). -/
theorem sum_fasPortMarginalIntegral_eq_add_erase_zero {N : ℕ} [NeZero N]
    (pEnv : (Fin N → ℝ) → ℝ) (xth : ℝ) :
    (∑ i : Fin N, fasPortMarginalIntegral pEnv i xth) =
      fasPortMarginalIntegral pEnv 0 xth +
        ∑ i ∈ Finset.univ.erase 0, fasPortMarginalIntegral pEnv i xth :=
  (Finset.add_sum_erase Finset.univ (fun i ↦ fasPortMarginalIntegral pEnv i xth)
    (Finset.mem_univ 0)).symm

/-! ### Evaluation of the reference-port marginal ($i = 1$) -/

/-- Pointwise factorization of `fasJointEnvelopePDF` when the reference port `0` is fixed at `xth`
and $\mu_1 = \mu(0) = 0$. -/
theorem fasJointEnvelopePDF_insertPortEnvelope_zero {N : ℕ} [NeZero N] (σ : ℝ) (μ : Fin N → ℝ)
    (hμ₀ : μ 0 = 0) (xth : ℝ) (y : {k : Fin N // k ≠ 0} → ℝ) :
    fasJointEnvelopePDF σ μ (insertPortEnvelope 0 xth y) =
      2 * xth / σ ^ 2 * Real.exp (-xth ^ 2 / σ ^ 2) *
        ∏ j : {k : Fin N // k ≠ 0}, fasPortConditionalPDF σ (μ j.1) xth (y j) := by
  rw [fasJointEnvelopePDF_def, Fintype.prod_eq_mul_prod_subtype_ne _ (0 : Fin N)]
  simp only [insertPortEnvelope_same, hμ₀, fasPortConditionalPDF_zero_corr]
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [insertPortEnvelope_of_ne 0 xth y j.2]

/-- For $x_{\mathrm{th}} \ge 0$ and $\mu_1 = 0$, the reference-port $(N-1)$-fold marginal integral
factors into the Rayleigh density at $x_{\mathrm{th}}$ times the product of one-dimensional
conditional Rician integrals over $[0, x_{\mathrm{th}}]$. -/
theorem fasPortMarginalIntegral_zero_eq_prod_integral {N : ℕ} [NeZero N] (σ : ℝ) (μ : Fin N → ℝ)
    (hμ₀ : μ 0 = 0) {xth : ℝ} (hxth : 0 ≤ xth) :
    fasPortMarginalIntegral (fasJointEnvelopePDF σ μ) 0 xth =
      2 * xth / σ ^ 2 * Real.exp (-xth ^ 2 / σ ^ 2) *
        ∏ k ∈ Finset.univ.erase 0, ∫ xk in (0 : ℝ)..xth, fasPortConditionalPDF σ (μ k) xth xk := by
  unfold fasPortMarginalIntegral
  simp_rw [fasJointEnvelopePDF_insertPortEnvelope_zero σ μ hμ₀ xth]
  rw [integral_const_mul]
  congr 1
  change (∫ y : {k : Fin N // k ≠ 0} → ℝ,
      (∏ j : {k : Fin N // k ≠ 0}, fasPortConditionalPDF σ (μ j.1) xth (y j))
      ∂(Measure.pi fun _ : {k : Fin N // k ≠ 0} ↦ (volume : Measure ℝ)).restrict
        (Set.univ.pi fun _ ↦ Ioc 0 xth)) = _
  rw [Measure.restrict_pi_pi,
    MeasureTheory.integral_fintype_prod_eq_prod
      (fun (j : {k : Fin N // k ≠ 0}) (xk : ℝ) ↦ fasPortConditionalPDF σ (μ j.1) xth xk)]
  simp_rw [← intervalIntegral.integral_of_le hxth]
  exact (Finset.prod_subtype (Finset.univ.erase (0 : Fin N))
    (fun k ↦ by simp [Finset.mem_erase])
    (fun k ↦ ∫ xk in (0 : ℝ)..xth, fasPortConditionalPDF σ (μ k) xth xk)).symm

/-- Closed-form evaluation of the reference-port $(N-1)$-fold marginal integral in terms of the
first-order Marcum $Q$-function $Q_1$ for $\sigma > 0$, $\mu_1 = 0$, $\mu_k^2 < 1$, and
$x_{\mathrm{th}} \ge 0$. -/
theorem fasPortMarginalIntegral_zero {N : ℕ} [NeZero N] {σ : ℝ} (hσ : 0 < σ)
    {μ : Fin N → ℝ} (hμ₀ : μ 0 = 0) (hμ : ∀ k, μ k ^ 2 < 1) {xth : ℝ} (hxth : 0 ≤ xth) :
    fasPortMarginalIntegral (fasJointEnvelopePDF σ μ) 0 xth =
      2 * xth / σ ^ 2 * Real.exp (-xth ^ 2 / σ ^ 2) *
        ∏ k ∈ Finset.univ.erase 0,
          (1 - marcumQ1 (√(2 * μ k ^ 2 / (σ ^ 2 * (1 - μ k ^ 2))) * xth)
            (√(2 / (σ ^ 2 * (1 - μ k ^ 2))) * xth)) := by
  rw [fasPortMarginalIntegral_zero_eq_prod_integral σ μ hμ₀ hxth]
  congr 1
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  exact integral_fasPortConditionalPDF_eq_one_sub_marcumQ1 hσ (hμ k) hxth

/-! ### Non-reference port marginal integrals ($i \ge 2$) -/

/-- `fasPortConditionalPDF σ μ` is jointly continuous in $(x_1, x_k) \in \mathbb{R} \times
\mathbb{R}$. -/
theorem continuous_fasPortConditionalPDF (σ μ : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ fasPortConditionalPDF σ μ p.1 p.2) := by
  simp_rw [fasPortConditionalPDF_def]
  have hI0 : Continuous (Real.besselI 0) := by
    simpa using Real.continuous_besselI_natCast 0
  have h1 : Continuous (fun p : ℝ × ℝ ↦
      2 * p.2 / (σ ^ 2 * (1 - μ ^ 2)) *
        Real.exp (-(p.2 ^ 2 + μ ^ 2 * p.1 ^ 2) / (σ ^ 2 * (1 - μ ^ 2)))) := by fun_prop
  have h2 : Continuous (fun p : ℝ × ℝ ↦
      Real.besselI 0 (2 * μ * p.1 * p.2 / (σ ^ 2 * (1 - μ ^ 2)))) := hI0.comp (by fun_prop)
  exact h1.mul h2

/-- `fasJointEnvelopePDF σ μ` is continuous on `Fin N → ℝ`. -/
theorem continuous_fasJointEnvelopePDF {N : ℕ} [NeZero N] (σ : ℝ) (μ : Fin N → ℝ) :
    Continuous (fasJointEnvelopePDF σ μ) := by
  rw [funext (fasJointEnvelopePDF_def σ μ)]
  have : ∀ k : Fin N,
      Continuous (fun x : Fin N → ℝ ↦ fasPortConditionalPDF σ (μ k) (x 0) (x k)) := fun k ↦ by
    change Continuous ((fun p : ℝ × ℝ ↦ fasPortConditionalPDF σ (μ k) p.1 p.2) ∘
      fun x : Fin N → ℝ ↦ (x 0, x k))
    exact (continuous_fasPortConditionalPDF σ (μ k)).comp
      ((continuous_apply 0).prodMk (continuous_apply k))
  fun_prop

/-- Combining the port-$i$ conditional Rician factor at $x_i = x_{\mathrm{th}}$ with the reference
port-$1$ Rayleigh factor at $x_1$ isolates the $x_1$-independent prefactor and the inner $x_1$
integrand. -/
theorem fasPortConditionalPDF_mul_zero_corr {σ μi : ℝ} (hσ : 0 < σ) (hμi : μi ^ 2 < 1)
    (x₁ xth : ℝ) :
    fasPortConditionalPDF σ μi x₁ xth * fasPortConditionalPDF σ 0 x₁ x₁ =
      2 * xth / (σ ^ 2 * (1 - μi ^ 2)) * Real.exp (-xth ^ 2 / (σ ^ 2 * (1 - μi ^ 2))) *
        (2 * x₁ / σ ^ 2 * Real.exp (-x₁ ^ 2 / (σ ^ 2 * (1 - μi ^ 2))) *
          Real.besselI 0 (2 * μi * xth * x₁ / (σ ^ 2 * (1 - μi ^ 2)))) := by
  rw [fasPortConditionalPDF_zero_corr, fasPortConditionalPDF_def]
  have hσ2 : σ ^ 2 ≠ 0 := (sq_pos_of_pos hσ).ne'
  have h1m : 1 - μi ^ 2 ≠ 0 := (sub_pos.mpr hμi).ne'
  have hexp : Real.exp (-(xth ^ 2 + μi ^ 2 * x₁ ^ 2) / (σ ^ 2 * (1 - μi ^ 2))) *
        Real.exp (-x₁ ^ 2 / σ ^ 2) =
      Real.exp (-xth ^ 2 / (σ ^ 2 * (1 - μi ^ 2))) *
        Real.exp (-x₁ ^ 2 / (σ ^ 2 * (1 - μi ^ 2))) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1; field_simp [hσ2, h1m]; ring
  have hbess : 2 * μi * x₁ * xth / (σ ^ 2 * (1 - μi ^ 2)) =
      2 * μi * xth * x₁ / (σ ^ 2 * (1 - μi ^ 2)) := by ring
  rw [hbess]
  calc 2 * xth / (σ ^ 2 * (1 - μi ^ 2)) *
        Real.exp (-(xth ^ 2 + μi ^ 2 * x₁ ^ 2) / (σ ^ 2 * (1 - μi ^ 2))) *
        Real.besselI 0 (2 * μi * xth * x₁ / (σ ^ 2 * (1 - μi ^ 2))) *
        (2 * x₁ / σ ^ 2 * Real.exp (-x₁ ^ 2 / σ ^ 2))
      = 2 * xth / (σ ^ 2 * (1 - μi ^ 2)) * (2 * x₁ / σ ^ 2) *
          (Real.exp (-(xth ^ 2 + μi ^ 2 * x₁ ^ 2) / (σ ^ 2 * (1 - μi ^ 2))) *
            Real.exp (-x₁ ^ 2 / σ ^ 2)) *
          Real.besselI 0 (2 * μi * xth * x₁ / (σ ^ 2 * (1 - μi ^ 2))) := by ring
    _ = 2 * xth / (σ ^ 2 * (1 - μi ^ 2)) * Real.exp (-xth ^ 2 / (σ ^ 2 * (1 - μi ^ 2))) *
          (2 * x₁ / σ ^ 2 * Real.exp (-x₁ ^ 2 / (σ ^ 2 * (1 - μi ^ 2))) *
            Real.besselI 0 (2 * μi * xth * x₁ / (σ ^ 2 * (1 - μi ^ 2)))) := by
        rw [hexp]; ring

/-- Reindexes a product over `{j : {k : Fin N // k ≠ i} // j ≠ ⟨0, hi.symm⟩}` to a product over
`(Finset.univ.erase 0).erase i`. -/
theorem prod_subtype_ne_zero_ne_eq_prod_erase_erase {N : ℕ} [NeZero N] {i : Fin N} (hi : i ≠ 0)
    (F : Fin N → ℝ) :
    (∏ r : {j : {k : Fin N // k ≠ i} // j ≠ ⟨0, hi.symm⟩}, F r.1.1) =
      ∏ k ∈ (Finset.univ.erase 0).erase i, F k := by
  refine Finset.prod_bij (fun r _ ↦ r.1.1) ?_ ?_ ?_ ?_
  · intro r _
    rw [Finset.mem_erase, Finset.mem_erase]
    exact ⟨r.1.2, fun h0 ↦ r.2 (Subtype.ext h0), Finset.mem_univ _⟩
  · intro r₁ _ r₂ _ h
    exact Subtype.ext (Subtype.ext h)
  · intro k hk
    rw [Finset.mem_erase, Finset.mem_erase] at hk
    exact ⟨⟨⟨k, hk.1⟩, fun h ↦ hk.2.1 (congrArg Subtype.val h)⟩, Finset.mem_univ _, rfl⟩
  · intro r _
    rfl

/-- Pointwise decomposition of `fasJointEnvelopePDF` after splitting off port $i \neq 0$ at value
$x_{\mathrm{th}}$ and reference port $0$ at value $x_1$ via `Equiv.piSplitAt`. -/
theorem fasJointEnvelopePDF_insertPortEnvelope_piSplitAt {N : ℕ} [NeZero N] {σ : ℝ} (hσ : 0 < σ)
    {μ : Fin N → ℝ} (hμ₀ : μ 0 = 0) (hμ : ∀ k, μ k ^ 2 < 1) {i : Fin N} (hi : i ≠ 0) (xth : ℝ)
    (x₁ : ℝ) (z : {j : {k : Fin N // k ≠ i} // j ≠ ⟨0, hi.symm⟩} → ℝ) :
    fasJointEnvelopePDF σ μ
        (insertPortEnvelope i xth
          ((Equiv.piSplitAt (⟨0, hi.symm⟩ : {k : Fin N // k ≠ i})
            (fun _ : {k : Fin N // k ≠ i} ↦ ℝ)).symm (x₁, z))) =
      2 * xth / (σ ^ 2 * (1 - μ i ^ 2)) * Real.exp (-xth ^ 2 / (σ ^ 2 * (1 - μ i ^ 2))) *
        ((2 * x₁ / σ ^ 2 * Real.exp (-x₁ ^ 2 / (σ ^ 2 * (1 - μ i ^ 2))) *
            Real.besselI 0 (2 * μ i * xth * x₁ / (σ ^ 2 * (1 - μ i ^ 2)))) *
          ∏ r : {j : {k : Fin N // k ≠ i} // j ≠ ⟨0, hi.symm⟩},
            fasPortConditionalPDF σ (μ r.1.1) x₁ (z r)) := by
  let j₀ : {k : Fin N // k ≠ i} := ⟨0, hi.symm⟩
  let y : {k : Fin N // k ≠ i} → ℝ :=
    (Equiv.piSplitAt j₀ (fun _ : {k : Fin N // k ≠ i} ↦ ℝ)).symm (x₁, z)
  change fasJointEnvelopePDF σ μ (insertPortEnvelope i xth y) = _
  have hy0 : insertPortEnvelope i xth y 0 = x₁ := by
    rw [insertPortEnvelope_of_ne i xth y hi.symm]
    change y j₀ = x₁; simp [y]
  rw [fasJointEnvelopePDF_def, Fintype.prod_eq_mul_prod_subtype_ne _ i, hy0,
    insertPortEnvelope_same]
  have hsub : (∏ j : {k : Fin N // k ≠ i},
        fasPortConditionalPDF σ (μ j.1) x₁ (insertPortEnvelope i xth y j.1)) =
      fasPortConditionalPDF σ 0 x₁ x₁ *
        ∏ r : {j : {k : Fin N // k ≠ i} // j ≠ j₀},
          fasPortConditionalPDF σ (μ r.1.1) x₁ (z r) := by
    rw [Fintype.prod_eq_mul_prod_subtype_ne _ j₀]
    congr 1
    · change fasPortConditionalPDF σ (μ 0) x₁ (insertPortEnvelope i xth y 0) = _
      rw [hμ₀, hy0]
    · refine Finset.prod_congr rfl fun r _ ↦ ?_
      rw [insertPortEnvelope_of_ne i xth y r.1.2]
      change fasPortConditionalPDF σ (μ r.1.1) x₁ (y r.1) = _
      simp [y, r.2]
  rw [hsub, ← mul_assoc, fasPortConditionalPDF_mul_zero_corr hσ (hμ i) x₁ xth, mul_assoc]

/-- For any non-reference port $i \neq 0$, $\sigma > 0$, $\mu_1 = 0$, $\mu_k^2 < 1$, and
$x_{\mathrm{th}} \ge 0$, the $(N-1)$-fold port marginal integral reduces by Fubini's theorem and
the conditional Rician CDF identity to a single integral over $x_1 \in [0, x_{\mathrm{th}}]$. -/
theorem fasPortMarginalIntegral_of_ne_zero {N : ℕ} [NeZero N] {σ : ℝ} (hσ : 0 < σ)
    {μ : Fin N → ℝ} (hμ₀ : μ 0 = 0) (hμ : ∀ k, μ k ^ 2 < 1) {xth : ℝ} (hxth : 0 ≤ xth)
    {i : Fin N} (hi : i ≠ 0) :
    fasPortMarginalIntegral (fasJointEnvelopePDF σ μ) i xth =
      2 * xth / (σ ^ 2 * (1 - μ i ^ 2)) * Real.exp (-xth ^ 2 / (σ ^ 2 * (1 - μ i ^ 2))) *
        ∫ x₁ in (0 : ℝ)..xth,
          2 * x₁ / σ ^ 2 * Real.exp (-x₁ ^ 2 / (σ ^ 2 * (1 - μ i ^ 2))) *
            Real.besselI 0 (2 * μ i * xth * x₁ / (σ ^ 2 * (1 - μ i ^ 2))) *
            ∏ k ∈ (Finset.univ.erase 0).erase i,
              (1 - marcumQ1 (√(2 * μ k ^ 2 / (σ ^ 2 * (1 - μ k ^ 2))) * x₁)
                (√(2 / (σ ^ 2 * (1 - μ k ^ 2))) * xth)) := by
  let ι : Type := {k : Fin N // k ≠ i}
  let j₀ : ι := ⟨0, hi.symm⟩
  let ν : Measure ℝ := (volume : Measure ℝ).restrict (Ioc 0 xth)
  let g : (ι → ℝ) → ℝ := fun y ↦ fasJointEnvelopePDF σ μ (insertPortEnvelope i xth y)
  have hg_cont : Continuous g :=
    (continuous_fasJointEnvelopePDF σ μ).comp (continuous_insertPortEnvelope i xth)
  have hg_intOn : IntegrableOn g (Set.univ.pi fun _ : ι ↦ Ioc 0 xth) := by
    have hK : IsCompact (Set.univ.pi fun _ : ι ↦ Icc 0 xth) :=
      isCompact_univ_pi fun _ ↦ isCompact_Icc
    exact (hg_cont.continuousOn.integrableOn_compact hK).mono_set
      (Set.pi_mono fun _ _ ↦ Ioc_subset_Icc_self)
  have hvol : (volume : Measure (ι → ℝ)).restrict (Set.univ.pi fun _ : ι ↦ Ioc 0 xth) =
      Measure.pi (fun _ : ι ↦ ν) :=
    Measure.restrict_pi_pi (μ := fun _ : ι ↦ (volume : Measure ℝ)) (fun _ : ι ↦ Ioc 0 xth)
  have hg_int : Integrable g (Measure.pi fun _ : ι ↦ ν) := by rw [← hvol]; exact hg_intOn
  let e : (ι → ℝ) ≃ᵐ ℝ × ({j : ι // j ≠ j₀} → ℝ) :=
    (Homeomorph.piSplitAt j₀ (fun _ : ι ↦ ℝ)).toMeasurableEquiv
  have hmp : MeasurePreserving e (Measure.pi fun _ : ι ↦ ν)
      (ν.prod (Measure.pi fun _ : {j : ι // j ≠ j₀} ↦ ν)) :=
    TauCeti.measurePreserving_piSplitAt (fun _ : ι ↦ ν) j₀
  have hmp_symm : MeasurePreserving e.symm
      (ν.prod (Measure.pi fun _ : {j : ι // j ≠ j₀} ↦ ν)) (Measure.pi fun _ : ι ↦ ν) := hmp.symm e
  have hint_prod : Integrable (fun p : ℝ × ({j : ι // j ≠ j₀} → ℝ) ↦ g (e.symm p))
      (ν.prod (Measure.pi fun _ : {j : ι // j ≠ j₀} ↦ ν)) :=
    hmp_symm.integrable_comp_of_integrable hg_int
  unfold fasPortMarginalIntegral
  change (∫ y : ι → ℝ, g y ∂(volume : Measure (ι → ℝ)).restrict
    (Set.univ.pi fun _ ↦ Ioc 0 xth)) = _
  rw [hvol, ← hmp_symm.integral_comp', MeasureTheory.integral_prod _ hint_prod]
  have hpoint (x₁ : ℝ) (z : {j : ι // j ≠ j₀} → ℝ) :
      g (e.symm (x₁, z)) =
        2 * xth / (σ ^ 2 * (1 - μ i ^ 2)) * Real.exp (-xth ^ 2 / (σ ^ 2 * (1 - μ i ^ 2))) *
          ((2 * x₁ / σ ^ 2 * Real.exp (-x₁ ^ 2 / (σ ^ 2 * (1 - μ i ^ 2))) *
              Real.besselI 0 (2 * μ i * xth * x₁ / (σ ^ 2 * (1 - μ i ^ 2)))) *
            ∏ r : {j : ι // j ≠ j₀}, fasPortConditionalPDF σ (μ r.1.1) x₁ (z r)) :=
    fasJointEnvelopePDF_insertPortEnvelope_piSplitAt hσ hμ₀ hμ hi xth x₁ z
  simp_rw [hpoint, integral_const_mul]
  congr 1
  rw [intervalIntegral.integral_of_le hxth]
  refine integral_congr_ae (ae_of_all _ fun x₁ ↦ ?_)
  dsimp only [ν]
  congr 1
  rw [MeasureTheory.integral_fintype_prod_eq_prod
    (fun (r : {j : ι // j ≠ j₀}) (xk : ℝ) ↦ fasPortConditionalPDF σ (μ r.1.1) x₁ xk)]
  simp_rw [setIntegral_fasPortConditionalPDF_Ioc_eq_one_sub_marcumQ1 hσ (hμ _) hxth]
  exact prod_subtype_ne_zero_ne_eq_prod_erase_erase hi fun k ↦
    1 - marcumQ1 (√(2 * μ k ^ 2 / (σ ^ 2 * (1 - μ k ^ 2))) * x₁)
      (√(2 / (σ ^ 2 * (1 - μ k ^ 2))) * xth)

/-! ### General $N$-port FAS level crossing rate -/

/-- Closed-form level crossing rate $L(x_{\mathrm{th}})$ of an $N$-port fluid antenna system. -/
def fasLevelCrossingRateClosedForm {N : ℕ} [NeZero N] (σ fD : ℝ) (μ : Fin N → ℝ) (xth : ℝ) : ℝ :=
  √(2 * π) * xth * fD / σ *
    (Real.exp (-xth ^ 2 / σ ^ 2) *
      (∏ k ∈ Finset.univ.erase 0,
        (1 - marcumQ1 (√(2 * μ k ^ 2 / (σ ^ 2 * (1 - μ k ^ 2))) * xth)
          (√(2 / (σ ^ 2 * (1 - μ k ^ 2))) * xth))) +
    ∑ i ∈ Finset.univ.erase 0,
      1 / (1 - μ i ^ 2) * Real.exp (-xth ^ 2 / (σ ^ 2 * (1 - μ i ^ 2))) *
        ∫ x₁ in (0 : ℝ)..xth,
          2 * x₁ / σ ^ 2 * Real.exp (-x₁ ^ 2 / (σ ^ 2 * (1 - μ i ^ 2))) *
            Real.besselI 0 (2 * μ i * xth * x₁ / (σ ^ 2 * (1 - μ i ^ 2))) *
            ∏ k ∈ (Finset.univ.erase 0).erase i,
              (1 - marcumQ1 (√(2 * μ k ^ 2 / (σ ^ 2 * (1 - μ k ^ 2))) * x₁)
                (√(2 / (σ ^ 2 * (1 - μ k ^ 2))) * xth)))

/-- Unfolds `fasLevelCrossingRateClosedForm`. -/
theorem fasLevelCrossingRateClosedForm_def {N : ℕ} [NeZero N] (σ fD : ℝ) (μ : Fin N → ℝ)
    (xth : ℝ) :
    fasLevelCrossingRateClosedForm σ fD μ xth =
      √(2 * π) * xth * fD / σ *
        (Real.exp (-xth ^ 2 / σ ^ 2) *
          (∏ k ∈ Finset.univ.erase 0,
            (1 - marcumQ1 (√(2 * μ k ^ 2 / (σ ^ 2 * (1 - μ k ^ 2))) * xth)
              (√(2 / (σ ^ 2 * (1 - μ k ^ 2))) * xth))) +
        ∑ i ∈ Finset.univ.erase 0,
          1 / (1 - μ i ^ 2) * Real.exp (-xth ^ 2 / (σ ^ 2 * (1 - μ i ^ 2))) *
            ∫ x₁ in (0 : ℝ)..xth,
              2 * x₁ / σ ^ 2 * Real.exp (-x₁ ^ 2 / (σ ^ 2 * (1 - μ i ^ 2))) *
                Real.besselI 0 (2 * μ i * xth * x₁ / (σ ^ 2 * (1 - μ i ^ 2))) *
                ∏ k ∈ (Finset.univ.erase 0).erase i,
                  (1 - marcumQ1 (√(2 * μ k ^ 2 / (σ ^ 2 * (1 - μ k ^ 2))) * x₁)
                    (√(2 / (σ ^ 2 * (1 - μ k ^ 2))) * xth))) := by rfl

/-- Helper identity $\sqrt{\pi / 2} \cdot 2 = \sqrt{2\pi}$. -/
theorem sqrt_pi_div_two_mul_two : √(π / 2) * 2 = √(2 * π) := by
  have h2 : (2 : ℝ) = √(2 ^ 2) := (Real.sqrt_sq two_pos.le).symm
  calc √(π / 2) * 2 = √(π / 2) * √(2 ^ 2) := by rw [← h2]
    _ = √(π / 2 * 2 ^ 2) := (Real.sqrt_mul (by positivity) _).symm
    _ = √(2 * π) := congrArg Real.sqrt (by ring)

/-- Closed-form level crossing rate for an $N$-port fluid antenna system with $\sigma > 0$,
$f_D \ge 0$, $\mu_1 = 0$, $\mu_k^2 < 1$ for all $k$, and threshold $x_{\mathrm{th}} \ge 0$. -/
theorem fasLevelCrossingRate_eq_closedForm {N : ℕ} [NeZero N] {σ fD : ℝ} (hσ : 0 < σ)
    (hfD : 0 ≤ fD) {μ : Fin N → ℝ} (hμ₀ : μ 0 = 0) (hμ : ∀ k, μ k ^ 2 < 1)
    {xth : ℝ} (hxth : 0 ≤ xth) :
    riceLevelCrossingRate
        (fasJointDerivativeEnvelopePDF (fun _ ↦ envelopeDerivativePDF σ fD)
          (fasJointEnvelopePDF σ μ)) xth =
      fasLevelCrossingRateClosedForm σ fD μ xth := by
  rw [riceLevelCrossingRate_isotropicRayleigh hσ.le hfD,
    sum_fasPortMarginalIntegral_eq_add_erase_zero,
    fasPortMarginalIntegral_zero hσ hμ₀ hμ hxth]
  unfold fasLevelCrossingRateClosedForm
  have hpref : √(2 * π) * xth * fD / σ = √(π / 2) * σ * fD * (2 * xth / σ ^ 2) := by
    have hσ_ne : σ ≠ 0 := hσ.ne'
    calc √(2 * π) * xth * fD / σ
        = (√(π / 2) * 2) * xth * fD * σ / σ ^ 2 := by
          rw [sqrt_pi_div_two_mul_two]; field_simp [hσ_ne]
      _ = √(π / 2) * σ * fD * (2 * xth / σ ^ 2) := by ring
  rw [mul_add, hpref, mul_add]
  congr 1
  · ring
  · rw [mul_assoc (√(π / 2) * σ * fD) (2 * xth / σ ^ 2)]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [fasPortMarginalIntegral_of_ne_zero hσ hμ₀ hμ hxth (Finset.ne_of_mem_erase hi)]
    have hdiv : 2 * xth / (σ ^ 2 * (1 - μ i ^ 2)) = (2 * xth / σ ^ 2) * (1 / (1 - μ i ^ 2)) := by
      rw [div_mul_div_comm, mul_one]
    rw [hdiv]
    ring

/-- Instantiation of the closed-form $N$-port FAS level crossing rate on the Bessel spatial
correlation vector `spatialCorrelationVec N W` for any $N \ge 2$ and normalized antenna width
$W \in (0, 0.38]$. -/
theorem fasLevelCrossingRate_spatialCorrelationVec_eq_closedForm {N : ℕ} [NeZero N]
    (hN : 2 ≤ N) {σ fD W xth : ℝ} (hσ : 0 < σ) (hfD : 0 ≤ fD)
    (hW : W ∈ Ioc (0 : ℝ) (38 / 100)) (hxth : 0 ≤ xth) :
    riceLevelCrossingRate
        (fasJointDerivativeEnvelopePDF (fun _ ↦ envelopeDerivativePDF σ fD)
          (fasJointEnvelopePDF σ (spatialCorrelationVec N W))) xth =
      fasLevelCrossingRateClosedForm σ fD (spatialCorrelationVec N W) xth :=
  fasLevelCrossingRate_eq_closedForm hσ hfD (spatialCorrelationVec_zero W)
    (spatialCorrelationVec_sq_lt_one_of_mem_Ioc_038 hN hW) hxth

/-! ### Zero spatial correlation: reduction to i.i.d. selection combining -/

/-- Level crossing rate of an $N$-branch selection-combining receiver with independent and
identically distributed Rayleigh fading channels:
$$L(x_{\mathrm{th}}) = N \sqrt{2\pi}\, f_D \frac{x_{\mathrm{th}}}{\sigma}
  e^{-x_{\mathrm{th}}^2 / \sigma^2} \left(1 - e^{-x_{\mathrm{th}}^2 / \sigma^2}\right)^{N-1}.$$ -/
def iidSelectionCombiningLCR (N : ℕ) (σ fD xth : ℝ) : ℝ :=
  (N : ℝ) * √(2 * π) * fD * (xth / σ) * Real.exp (-xth ^ 2 / σ ^ 2) *
    (1 - Real.exp (-xth ^ 2 / σ ^ 2)) ^ (N - 1)

/-- Unfolds `iidSelectionCombiningLCR`. -/
theorem iidSelectionCombiningLCR_def (N : ℕ) (σ fD xth : ℝ) :
    iidSelectionCombiningLCR N σ fD xth =
      (N : ℝ) * √(2 * π) * fD * (xth / σ) * Real.exp (-xth ^ 2 / σ ^ 2) *
        (1 - Real.exp (-xth ^ 2 / σ ^ 2)) ^ (N - 1) := by rfl

/-- At zero spatial correlation $\mu = 0$, the Marcum $Q_1$ factor
$1 - Q_1\left(0, \sqrt{2 / \sigma^2}\, x_{\mathrm{th}}\right)$ reduces via
`marcumQ1_zero_left` to the Rayleigh CDF $1 - e^{-x_{\mathrm{th}}^2 / \sigma^2}$. -/
theorem one_sub_marcumQ1_zero_corr {σ xth : ℝ} (hσ : 0 < σ) (hxth : 0 ≤ xth) (x₁ : ℝ) :
    1 - marcumQ1 (√(2 * (0 : ℝ) ^ 2 / (σ ^ 2 * (1 - (0 : ℝ) ^ 2))) * x₁)
        (√(2 / (σ ^ 2 * (1 - (0 : ℝ) ^ 2))) * xth) =
      1 - Real.exp (-xth ^ 2 / σ ^ 2) := by
  have hb : 0 ≤ √(2 / σ ^ 2) * xth := by positivity
  have h0 : √(2 * (0 : ℝ) ^ 2 / (σ ^ 2 * (1 - (0 : ℝ) ^ 2))) * x₁ = 0 := by simp
  have h1 : √(2 / (σ ^ 2 * (1 - (0 : ℝ) ^ 2))) * xth = √(2 / σ ^ 2) * xth := by simp
  rw [h0, h1, (marcumQ1_zero_left hb).1]
  congr 2
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  ring

/-- For zero spatial correlation $\mu_k = 0$ across all ports, `fasLevelCrossingRateClosedForm`
simplifies via $Q_1(0, b) = e^{-b^2 / 2}$ to `iidSelectionCombiningLCR N σ fD xth`. -/
theorem fasLevelCrossingRateClosedForm_zero_corr {N : ℕ} [NeZero N] {σ : ℝ} (hσ : 0 < σ)
    (fD : ℝ) {xth : ℝ} (hxth : 0 ≤ xth) :
    fasLevelCrossingRateClosedForm σ fD (fun _ : Fin N ↦ 0) xth =
      iidSelectionCombiningLCR N σ fD xth := by
  unfold fasLevelCrossingRateClosedForm iidSelectionCombiningLCR
  simp_rw [one_sub_marcumQ1_zero_corr hσ hxth, Finset.prod_const]
  let s : Finset (Fin N) := Finset.univ.erase 0
  set E : ℝ := Real.exp (-xth ^ 2 / σ ^ 2)
  set C : ℝ := 1 - E
  have hcard_s : s.card = N - 1 := by dsimp [s]; simp
  have hRayleigh_int : (∫ x₁ in (0 : ℝ)..xth, 2 * x₁ / σ ^ 2 * Real.exp (-x₁ ^ 2 / σ ^ 2)) = C := by
    have h := integral_fasPortConditionalPDF_eq_one_sub_marcumQ1 (μ := 0) (x₁ := 0) hσ
      (by norm_num) hxth
    rw [one_sub_marcumQ1_zero_corr hσ hxth 0] at h
    simpa only [fasPortConditionalPDF_zero_corr] using h
  have hterm : ∀ i ∈ s,
      1 / (1 - (0 : ℝ) ^ 2) * Real.exp (-xth ^ 2 / (σ ^ 2 * (1 - (0 : ℝ) ^ 2))) *
        (∫ x₁ in (0 : ℝ)..xth,
          2 * x₁ / σ ^ 2 * Real.exp (-x₁ ^ 2 / (σ ^ 2 * (1 - (0 : ℝ) ^ 2))) *
            Real.besselI 0 (2 * 0 * xth * x₁ / (σ ^ 2 * (1 - (0 : ℝ) ^ 2))) *
            C ^ (s.erase i).card) = E * C ^ s.card := by
    intro i hi
    have hint_eq : (∫ x₁ in (0 : ℝ)..xth,
        2 * x₁ / σ ^ 2 * Real.exp (-x₁ ^ 2 / (σ ^ 2 * (1 - (0 : ℝ) ^ 2))) *
          Real.besselI 0 (2 * 0 * xth * x₁ / (σ ^ 2 * (1 - (0 : ℝ) ^ 2))) *
          C ^ (s.erase i).card) =
        (∫ x₁ in (0 : ℝ)..xth, 2 * x₁ / σ ^ 2 * Real.exp (-x₁ ^ 2 / σ ^ 2)) *
          C ^ (s.erase i).card := by
      rw [← intervalIntegral.integral_mul_const]
      refine intervalIntegral.integral_congr fun x₁ _ ↦ by simp
    rw [hint_eq, hRayleigh_int]
    have hpow : C * C ^ (s.erase i).card = C ^ s.card := by
      rw [← pow_succ', Finset.card_erase_add_one hi]
    have hE : 1 / (1 - (0 : ℝ) ^ 2) * Real.exp (-xth ^ 2 / (σ ^ 2 * (1 - (0 : ℝ) ^ 2))) = E := by
      dsimp [E]; simp
    rw [hE, hpow]
  change √(2 * π) * xth * fD / σ *
    (E * C ^ s.card +
      ∑ i ∈ s,
        1 / (1 - (0 : ℝ) ^ 2) * Real.exp (-xth ^ 2 / (σ ^ 2 * (1 - (0 : ℝ) ^ 2))) *
          ∫ x₁ in (0 : ℝ)..xth,
            2 * x₁ / σ ^ 2 * Real.exp (-x₁ ^ 2 / (σ ^ 2 * (1 - (0 : ℝ) ^ 2))) *
              Real.besselI 0 (2 * 0 * xth * x₁ / (σ ^ 2 * (1 - (0 : ℝ) ^ 2))) *
              C ^ (s.erase i).card) = _
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  have hN_card : 1 + (s.card : ℝ) = (N : ℝ) := by
    have h1 : s.card + 1 = N := by
      dsimp [s]; simpa using Finset.card_erase_add_one (Finset.mem_univ (0 : Fin N))
    exact_mod_cast (Nat.add_comm 1 s.card).trans h1
  rw [hcard_s] at hN_card ⊢
  calc √(2 * π) * xth * fD / σ * (E * C ^ (N - 1) + ((N - 1 : ℕ) : ℝ) * (E * C ^ (N - 1)))
      = (1 + ((N - 1 : ℕ) : ℝ)) * √(2 * π) * fD * (xth / σ) * E * C ^ (N - 1) := by ring
    _ = (N : ℝ) * √(2 * π) * fD * (xth / σ) * E * C ^ (N - 1) := by rw [hN_card]

/-- Integral-to-closed-form identity for the FAS level crossing rate when $\mu_k = 0$ across all
ports: the $N$-port FAS LCR coincides with `iidSelectionCombiningLCR N σ fD xth`. -/
theorem fasLevelCrossingRate_zero_corr {N : ℕ} [NeZero N] {σ fD : ℝ} (hσ : 0 < σ)
    (hfD : 0 ≤ fD) {xth : ℝ} (hxth : 0 ≤ xth) :
    riceLevelCrossingRate
        (fasJointDerivativeEnvelopePDF (fun _ ↦ envelopeDerivativePDF σ fD)
          (fasJointEnvelopePDF σ (fun _ : Fin N ↦ 0))) xth =
      iidSelectionCombiningLCR N σ fD xth := by
  rw [fasLevelCrossingRate_eq_closedForm hσ hfD rfl (fun _ ↦ by norm_num) hxth,
    fasLevelCrossingRateClosedForm_zero_corr hσ fD hxth]

/-! ### Unit spatial correlation: reduction to single-port Rayleigh LCR -/

/-- Single-port Rayleigh level crossing rate:
$$L(x_{\mathrm{th}}) = \frac{\sqrt{2\pi}}{\sigma}\, f_D x_{\mathrm{th}}
  e^{-x_{\mathrm{th}}^2 / \sigma^2}.$$ -/
def singlePortRayleighLCR (σ fD xth : ℝ) : ℝ :=
  √(2 * π) / σ * fD * xth * Real.exp (-xth ^ 2 / σ ^ 2)

/-- Unfolds `singlePortRayleighLCR`. -/
theorem singlePortRayleighLCR_def (σ fD xth : ℝ) :
    singlePortRayleighLCR σ fD xth =
      √(2 * π) / σ * fD * xth * Real.exp (-xth ^ 2 / σ ^ 2) := by rfl

/-- Factorization of Rice's level crossing rate on the canonical Rayleigh envelope density
`ProbabilityTheory.rayleighPDFReal (σ / √2)`. -/
theorem fasLevelCrossingRate_fullyCorrelated_step_a (σ fD xth : ℝ) :
    riceLevelCrossingRate
        (fun xdot x ↦ envelopeDerivativePDF σ fD xdot *
          ProbabilityTheory.rayleighPDFReal (σ / √2) x) xth =
      ProbabilityTheory.rayleighPDFReal (σ / √2) xth *
        ∫ xdot in Ioi (0 : ℝ), xdot * envelopeDerivativePDF σ fD xdot :=
  riceLevelCrossingRate_of_factorized (envelopeDerivativePDF σ fD)
    (ProbabilityTheory.rayleighPDFReal (σ / √2)) xth

/-- In the fully correlated scenario ($\mu_k = 1$ for all $k$, so all ports coincide with the
reference Rayleigh channel of density `ProbabilityTheory.rayleighPDFReal (σ / √2)`), the FAS level
crossing rate for $\sigma > 0$, $f_D \ge 0$, and $x_{\mathrm{th}} \ge 0$ equals
`singlePortRayleighLCR σ fD xth`, independently of the port count $N$. -/
theorem fasLevelCrossingRate_fullyCorrelated {σ fD xth : ℝ} (hσ : 0 < σ) (hfD : 0 ≤ fD)
    (hxth : 0 ≤ xth) :
    riceLevelCrossingRate
        (fun xdot x ↦ envelopeDerivativePDF σ fD xdot *
          ProbabilityTheory.rayleighPDFReal (σ / √2) x) xth =
      singlePortRayleighLCR σ fD xth := by
  rw [fasLevelCrossingRate_fullyCorrelated_step_a,
    integral_mul_envelopeDerivativePDF_Ioi hσ.le hfD,
    ← fasPortConditionalPDF_zero_corr_eq_rayleighPDFReal hσ hxth 0,
    fasPortConditionalPDF_zero_corr]
  unfold singlePortRayleighLCR
  have hσ_ne : σ ≠ 0 := hσ.ne'
  calc 2 * xth / σ ^ 2 * Real.exp (-xth ^ 2 / σ ^ 2) * (√(π / 2) * σ * fD)
      = (√(π / 2) * 2) * σ / σ ^ 2 * fD * xth * Real.exp (-xth ^ 2 / σ ^ 2) := by ring
    _ = √(2 * π) / σ * fD * xth * Real.exp (-xth ^ 2 / σ ^ 2) := by
        rw [sqrt_pi_div_two_mul_two]
        field_simp [hσ_ne]

/-- End-to-end fully correlated $N$-port statement: when $\mu_k = 1$ for all $k \ge 2$ and
$(X_0, Y_0)$ are independent $\mathcal{N}(0, 1/2)$ random variables, the $N$-port selected envelope
$\lvert h_{\mathrm{FAS}}\rvert$ has law `ProbabilityTheory.rayleighMeasure (σ / √2)` (independent
of $N$) with density `ProbabilityTheory.rayleighPDF (σ / √2)`, and its factorized Rice LCR equals
`singlePortRayleighLCR σ fD xth`. -/
theorem fasLevelCrossingRate_fullyCorrelated_of_hasLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : ℕ} [NeZero N] {X₀ Y₀ : Ω → ℝ} {X Y : Ω → Fin N → ℝ}
    {σ fD xth : ℝ} (hσ : 0 < σ) (hfD : 0 ≤ fD) (hxth : 0 ≤ xth)
    {μ : Fin N → ℝ} (hμ : ∀ k : Fin N, k.val ≠ 0 → μ k = 1)
    (hX₀ : HasLaw X₀ (gaussianReal 0 (2⁻¹ : ℝ≥0)) P)
    (hY₀ : HasLaw Y₀ (gaussianReal 0 (2⁻¹ : ℝ≥0)) P)
    (hindep : IndepFun X₀ Y₀ P) :
    HasLaw (fun ω ↦ fasEnvelope (fasChannelVec σ μ (X₀ ω) (Y₀ ω) (X ω) (Y ω)))
        (ProbabilityTheory.rayleighMeasure (σ / √2)) P ∧
      pdf (fun ω ↦ fasEnvelope (fasChannelVec σ μ (X₀ ω) (Y₀ ω) (X ω) (Y ω))) P volume =ᵐ[volume]
        ProbabilityTheory.rayleighPDF (σ / √2) ∧
      riceLevelCrossingRate
        (fun xdot x ↦ envelopeDerivativePDF σ fD xdot *
          ProbabilityTheory.rayleighPDFReal (σ / √2) x) xth =
        singlePortRayleighLCR σ fD xth := by
  have hlaw := hasLaw_fasEnvelope_of_fullyCorrelated (X := X) (Y := Y) hσ hμ hX₀ hY₀ hindep
  exact ⟨hlaw, ProbabilityTheory.pdf_eq_rayleighPDF_of_hasLaw_rayleighMeasure hlaw,
    fasLevelCrossingRate_fullyCorrelated hσ hfD hxth⟩

/-- For a single port ($N = 1$), `iidSelectionCombiningLCR` coincides with `singlePortRayleighLCR`.
-/
@[simp]
theorem iidSelectionCombiningLCR_one (σ fD xth : ℝ) :
    iidSelectionCombiningLCR 1 σ fD xth = singlePortRayleighLCR σ fD xth := by
  unfold iidSelectionCombiningLCR singlePortRayleighLCR
  simp
  ring

/-- For a single port ($N = 1$), `fasLevelCrossingRateClosedForm` coincides with
`singlePortRayleighLCR`. -/
@[simp]
theorem fasLevelCrossingRateClosedForm_one (σ fD : ℝ) (μ : Fin 1 → ℝ) (xth : ℝ) :
    fasLevelCrossingRateClosedForm (N := 1) σ fD μ xth = singlePortRayleighLCR σ fD xth := by
  unfold fasLevelCrossingRateClosedForm singlePortRayleighLCR
  have hempty : (Finset.univ.erase (0 : Fin 1)) = ∅ := by decide
  rw [hempty]
  simp
  ring

end Papers.arxiv_2205_01711
