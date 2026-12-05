module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Long Kong, Steven Kisseleff, Symeon
   Chatzinotas, Björn Ottersten, Melike Erol-Kantarci, "On the Impacts of Phase Shifting Design
   and Eavesdropping Uncertainty on Secrecy Metrics of RIS-aided Systems", arXiv:2202.05979
   (v1), https://arxiv.org/abs/2202.05979. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# System Model, Discrete Phase Alphabet, and Secrecy Integral Definitions

This module formalizes the physical system model, cascaded RIS channel coefficients, discrete
phase-shifting alphabet, annular eavesdropper distance-power distribution, instantaneous secrecy
capacity, and general integral secrecy metric operators from Long Kong, Steven Kisseleff, Symeon
Chatzinotas, Björn Ottersten, and Melike Erol-Kantarci, *"On the Impacts of Phase Shifting Design
and Eavesdropping Uncertainty on Secrecy Metrics of RIS-aided Systems"*, `arXiv:2202.05979v1`.
All results in this module are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2202_05979.posPart`: The positive-part operator $[x]^+ = \max(0, x)$.
* `Papers.arxiv_2202_05979.RISWiretapChannel` and
  `Papers.arxiv_2202_05979.RISWiretapChannel.Positive`: Physical parameters of an $L$-element
  RIS-aided wiretap channel with annular eavesdropper location uncertainty, together with the
  benchmark instance `Papers.arxiv_2202_05979.sectionIVChannel`.
* `Papers.arxiv_2202_05979.channelCoeff`, `Papers.arxiv_2202_05979.risReflectionCoeff`,
  `Papers.arxiv_2202_05979.residualPhase`, `Papers.arxiv_2202_05979.compositeFadingSum`,
  `Papers.arxiv_2202_05979.avgSNR`, `Papers.arxiv_2202_05979.instantaneousSNR`: Cascaded
  complex channel coefficients, RIS phase shifts, residual phase errors, composite fading sum
  $\epsilon_L$, average SNR $\bar{\gamma}_i$, and instantaneous received SNR $\gamma_i$.
* `Papers.arxiv_2202_05979.discretePhaseShift` and
  `Papers.arxiv_2202_05979.discretePhaseSet`: Uniformly quantized $Q$-bit discrete
  phase-shifting alphabet $\{0, 2\pi / 2^Q, \dots, 2\pi(2^Q - 1) / 2^Q\}$.
* `Papers.arxiv_2202_05979.annularRadialPDF`, `Papers.arxiv_2202_05979.distPowerDensity`,
  `Papers.arxiv_2202_05979.distPowerPDF`: Annular radial density and transformed distance-power
  $Y = d_{RE}^\delta$ density $f_Y(y)$ on $[R_1^\delta, R_2^\delta]$, with normalization theorem
  `Papers.arxiv_2202_05979.integral_distPowerDensity`.
* `Papers.arxiv_2202_05979.secrecyCapacity`, `Papers.arxiv_2202_05979.secrecyRateRatio`,
  `Papers.arxiv_2202_05979.secrecyRateShift`, `Papers.arxiv_2202_05979.sopIntegral`,
  `Papers.arxiv_2202_05979.sopLowerIntegral`, `Papers.arxiv_2202_05979.pnzIntegral`:
  Instantaneous secrecy capacity $C_s$, threshold parameters $R_s = 2^{R_t}$ and
  $W = 2^{R_t} - 1$, integral secrecy outage probability (SOP), SOP lower bound, and probability
  of non-zero secrecy capacity (PNZ), together with
  `Papers.arxiv_2202_05979.sopLowerIntegral_le_sopIntegral`.

## Source correspondence

* Mathematical notations (`[x]^+ = max(0, x) = max(x, 0)`): `posPart`, `posPart_eq_max_right`.
* Section II.A, Eq. (1) (instantaneous received SNR $\gamma_i$): `RISWiretapChannel`,
  `channelCoeff`, `risReflectionCoeff`, `residualPhase`, `channelCoeff_mul_risReflectionCoeff`,
  `compositeFadingSum`, `avgSNR`, `instantaneousSNR`, `instantaneousSNR_eq_avgSNR_mul`.
* Section II.C, Eq. (6) ($Q$-bit discrete phase alphabet): `discretePhaseShift`,
  `discretePhaseSet`, `card_discretePhaseSet`, `discretePhaseSet_one`.
* Appendix A, Eq. (18): `annularRadialPDF`, `distPowerDensity`, `distPowerPDF`,
  `integral_distPowerDensity`.
* Section III, Eq. (11) (instantaneous secrecy capacity $C_s$) and Appendix B, Eqs. (21), (22),
  (25): `secrecyCapacity`, `secrecyCapacity_pos_iff`,
  `secrecyCapacity_lt_iff`, `sopIntegral`, `sopLowerIntegral`, `pnzIntegral`,
  `sopLowerIntegral_le_sopIntegral`.
-/

public section

noncomputable section

open Filter MeasureTheory Set

open scoped Interval Real Topology

namespace Papers.arxiv_2202_05979

/-! ### Positive-part operator $[x]^+$ -/

/-- The positive-part operator $[x]^+ = \max(0, x)$ on real numbers. -/
def posPart (x : ℝ) : ℝ :=
  max 0 x

theorem posPart_def (x : ℝ) : posPart x = max 0 x := by rfl

/-- The positive part $[x]^+$ is always nonnegative. -/
@[simp]
theorem posPart_nonneg (x : ℝ) : 0 ≤ posPart x :=
  le_max_left 0 x

/-- Equivalently, $[x]^+ = \max(x, 0)$. -/
theorem posPart_eq_max_right (x : ℝ) : posPart x = max x 0 :=
  max_comm 0 x

@[simp, grind =]
theorem posPart_of_nonneg {x : ℝ} (hx : 0 ≤ x) : posPart x = x :=
  max_eq_right hx

@[simp, grind =]
theorem posPart_of_nonpos {x : ℝ} (hx : x ≤ 0) : posPart x = 0 :=
  max_eq_left hx

theorem posPart_zero : posPart 0 = 0 :=
  max_self 0

/-- The positive part $[x]^+$ is strictly positive if and only if $x > 0$. -/
@[simp, grind =]
theorem posPart_pos_iff {x : ℝ} : 0 < posPart x ↔ 0 < x := by
  constructor
  · intro h
    by_contra hx
    push Not at hx
    rw [posPart_of_nonpos hx] at h
    exact lt_irrefl 0 h
  · intro hx
    rw [posPart_of_nonneg hx.le]
    exact hx

/-- For a strictly positive threshold $y > 0$, $[x]^+ < y$ if and only if $x < y$. -/
theorem posPart_lt_iff {x y : ℝ} (hy : 0 < y) : posPart x < y ↔ x < y := by
  rw [posPart, max_lt_iff, and_iff_right hy]

/-! ### Physical wiretap channel and cascaded RIS channel model -/

/-- Physical parameters of an RIS-aided wiretap wireless communication channel consisting of
transmit power $P$, AWGN variance $\mathcal{N}_0$, Alice-to-RIS distance $d_{AR}$, RIS-to-Bob
distance $d_{RB}$, path-loss exponent $\delta$, eavesdropper annular ring inner and outer radii
$R_1$ and $R_2$, and number of RIS reflecting elements $L$. -/
@[ext]
structure RISWiretapChannel where
  /-- Transmit power $P$. -/
  transmitPower : ℝ
  /-- Variance $\mathcal{N}_0$ of the additive white Gaussian noise (AWGN). -/
  noiseVariance : ℝ
  /-- Constant distance $d_{AR}$ between Alice and the RIS. -/
  distAliceRIS : ℝ
  /-- Distance $d_{RB}$ between the RIS and Bob. -/
  distRISBob : ℝ
  /-- Path-loss exponent $\delta$. -/
  pathLossExp : ℝ
  /-- Inner radius $R_1$ of the eavesdropper annular uncertainty region around the RIS. -/
  innerRadius : ℝ
  /-- Outer radius $R_2$ of the eavesdropper annular uncertainty region around the RIS. -/
  outerRadius : ℝ
  /-- Number of reflecting elements $L$ on the RIS. -/
  numElements : ℕ

/-- Positivity predicate for an RIS wiretap physical channel: positive transmit power, noise
variance, link distances, path-loss exponent, and inner radius, strictly larger outer radius
$R_1 < R_2$, and at least one RIS reflecting element $1 \le L$. -/
def RISWiretapChannel.Positive (ch : RISWiretapChannel) : Prop :=
  0 < ch.transmitPower ∧ 0 < ch.noiseVariance ∧ 0 < ch.distAliceRIS ∧
    0 < ch.distRISBob ∧ 0 < ch.pathLossExp ∧ 0 < ch.innerRadius ∧
    ch.innerRadius < ch.outerRadius ∧ 1 ≤ ch.numElements

theorem RISWiretapChannel.positive_def (ch : RISWiretapChannel) :
    ch.Positive =
      (0 < ch.transmitPower ∧ 0 < ch.noiseVariance ∧ 0 < ch.distAliceRIS ∧
        0 < ch.distRISBob ∧ 0 < ch.pathLossExp ∧ 0 < ch.innerRadius ∧
        ch.innerRadius < ch.outerRadius ∧ 1 ≤ ch.numElements) := by
  rfl

@[simp, grind =]
theorem RISWiretapChannel.positive_iff (ch : RISWiretapChannel) :
    ch.Positive ↔
      0 < ch.transmitPower ∧ 0 < ch.noiseVariance ∧ 0 < ch.distAliceRIS ∧
        0 < ch.distRISBob ∧ 0 < ch.pathLossExp ∧ 0 < ch.innerRadius ∧
        ch.innerRadius < ch.outerRadius ∧ 1 ≤ ch.numElements :=
  Iff.rfl

/-- Concrete benchmark physical channel matching the numerical setup ($d_{AR} = 1$,
$d_{RB} = 4/5 = 0.8$, $R_1 = 1/10 = 0.1$, $R_2 = 1$, $\delta = 37/10 = 3.7$, $L = 8$, with unit
transmit power $P = 1$ and noise variance $\mathcal{N}_0 = 1$). -/
def sectionIVChannel : RISWiretapChannel where
  transmitPower := 1
  noiseVariance := 1
  distAliceRIS := 1
  distRISBob := 4 / 5
  pathLossExp := 37 / 10
  innerRadius := 1 / 10
  outerRadius := 1
  numElements := 8

/-- The concrete benchmark channel `sectionIVChannel` satisfies `RISWiretapChannel.Positive`. -/
theorem sectionIVChannel_positive : sectionIVChannel.Positive := by
  norm_num [RISWiretapChannel.Positive, sectionIVChannel]

/-- Complex baseband fading channel coefficient $h = \mathfrak{h} \exp(-j\phi)$ with amplitude
$\mathfrak{h}$ and phase $\phi$. -/
def channelCoeff (amp phase : ℝ) : ℂ :=
  (amp : ℂ) * Complex.exp (-Complex.I * (phase : ℂ))

theorem channelCoeff_def (amp phase : ℝ) :
    channelCoeff amp phase = (amp : ℂ) * Complex.exp (-Complex.I * (phase : ℂ)) := by rfl

/-- Unit-modulus RIS element reflection coefficient $u = \exp(j\theta)$ with phase shift
$\theta$. -/
def risReflectionCoeff (theta : ℝ) : ℂ :=
  Complex.exp (Complex.I * (theta : ℂ))

theorem risReflectionCoeff_def (theta : ℝ) :
    risReflectionCoeff theta = Complex.exp (Complex.I * (theta : ℂ)) := by rfl

/-- Residual phase error $\epsilon_{l,i} = \theta_{l,i} - \phi_{l,i} - \psi_{l,i}$ at the $l$-th
RIS element after applying phase shift $\theta_{l,i}$ to cascaded channel phases $\phi_{l,i}$ and
$\psi_{l,i}$. -/
def residualPhase (theta phi psi : ℝ) : ℝ :=
  theta - phi - psi

theorem residualPhase_def (theta phi psi : ℝ) :
    residualPhase theta phi psi = theta - phi - psi := by rfl

/-- The product of the Alice-to-RIS channel coefficient
$h_{l,i} = \mathfrak{h}_{l,i} e^{-j\phi_{l,i}}$, the RIS-to-receiver channel coefficient
$g_{l,i} = \mathfrak{g}_{l,i} e^{-j\psi_{l,i}}$, and the RIS reflection coefficient
$u_{l,i} = e^{j\theta_{l,i}}$ equals
$\mathfrak{h}_{l,i} \mathfrak{g}_{l,i} \exp(j\epsilon_{l,i})$. -/
theorem channelCoeff_mul_risReflectionCoeff (h_amp g_amp theta phi psi : ℝ) :
    channelCoeff h_amp phi * channelCoeff g_amp psi * risReflectionCoeff theta =
      ((h_amp * g_amp : ℝ) : ℂ) * Complex.exp (Complex.I * (residualPhase theta phi psi : ℂ)) := by
  calc
    channelCoeff h_amp phi * channelCoeff g_amp psi * risReflectionCoeff theta
      = ((h_amp : ℂ) * (g_amp : ℂ)) *
          (Complex.exp (-Complex.I * (phi : ℂ)) * Complex.exp (-Complex.I * (psi : ℂ)) *
            Complex.exp (Complex.I * (theta : ℂ))) := by
        simp only [channelCoeff, risReflectionCoeff]
        ring
    _ = ((h_amp * g_amp : ℝ) : ℂ) *
          Complex.exp (-Complex.I * (phi : ℂ) + -Complex.I * (psi : ℂ) +
            Complex.I * (theta : ℂ)) := by
        rw [Complex.ofReal_mul, ← Complex.exp_add, ← Complex.exp_add]
    _ = ((h_amp * g_amp : ℝ) : ℂ) *
          Complex.exp (Complex.I * (residualPhase theta phi psi : ℂ)) := by
        congr 2
        simp only [residualPhase, Complex.ofReal_sub]
        ring

/-- Composite RIS cascaded fading sum
$\epsilon_L = \sum_{l=1}^L \mathfrak{h}_{l,i} \mathfrak{g}_{l,i} \exp(j\epsilon_{l,i})$. -/
def compositeFadingSum (L : ℕ) (h_amp g_amp eps : Fin L → ℝ) : ℂ :=
  ∑ l : Fin L, ((h_amp l * g_amp l : ℝ) : ℂ) * Complex.exp (Complex.I * (eps l : ℂ))

theorem compositeFadingSum_def (L : ℕ) (h_amp g_amp eps : Fin L → ℝ) :
    compositeFadingSum L h_amp g_amp eps =
      ∑ l : Fin L, ((h_amp l * g_amp l : ℝ) : ℂ) * Complex.exp (Complex.I * (eps l : ℂ)) := by
  rfl

/-- The sum of the cascaded complex channel gains $\sum_{l=1}^L h_{l,i} g_{l,i} u_{l,i}$ across all
$L$ RIS elements equals `compositeFadingSum` evaluated at the residual phases. -/
theorem sum_channelCoeff_mul_risReflectionCoeff (L : ℕ) (h_amp g_amp theta phi psi : Fin L → ℝ) :
    (∑ l : Fin L,
        channelCoeff (h_amp l) (phi l) * channelCoeff (g_amp l) (psi l) *
          risReflectionCoeff (theta l)) =
      compositeFadingSum L h_amp g_amp (fun l ↦ residualPhase (theta l) (phi l) (psi l)) := by
  simp only [compositeFadingSum, channelCoeff_mul_risReflectionCoeff]

/-- Average SNR parameter $\bar{\gamma}_i = \frac{P}{\mathcal{N}_0 d_{AR}^\delta}$ referenced to
the Alice-to-RIS link. -/
def avgSNR (P N₀ d_AR δ : ℝ) : ℝ :=
  P / (N₀ * d_AR ^ δ)

theorem avgSNR_def (P N₀ d_AR δ : ℝ) : avgSNR P N₀ d_AR δ = P / (N₀ * d_AR ^ δ) := by rfl

/-- For positive transmit power, noise variance, and Alice-to-RIS distance, the average SNR
$\bar{\gamma}_i$ is strictly positive. -/
theorem avgSNR_pos {P N₀ d_AR : ℝ} (δ : ℝ) (hP : 0 < P) (hN₀ : 0 < N₀) (hd : 0 < d_AR) :
    0 < avgSNR P N₀ d_AR δ := by
  rw [avgSNR]
  positivity

/-- Instantaneous received SNR
$\gamma_i = \frac{P}{\mathcal{N}_0 d_{AR}^\delta d_{R,i}^\delta} |\epsilon_L|^2$ at receiver
$i \in \{B, E\}$. -/
def instantaneousSNR (P N₀ d_AR d_Ri δ : ℝ) (L : ℕ) (h_amp g_amp eps : Fin L → ℝ) : ℝ :=
  (P / (N₀ * d_AR ^ δ * d_Ri ^ δ)) * ‖compositeFadingSum L h_amp g_amp eps‖ ^ 2

theorem instantaneousSNR_def (P N₀ d_AR d_Ri δ : ℝ) (L : ℕ) (h_amp g_amp eps : Fin L → ℝ) :
    instantaneousSNR P N₀ d_AR d_Ri δ L h_amp g_amp eps =
      (P / (N₀ * d_AR ^ δ * d_Ri ^ δ)) * ‖compositeFadingSum L h_amp g_amp eps‖ ^ 2 := by rfl

/-- The instantaneous received SNR factors in terms of the average SNR $\bar{\gamma}_i$ as
$\gamma_i = \frac{\bar{\gamma}_i}{d_{R,i}^\delta} |\epsilon_L|^2$. -/
theorem instantaneousSNR_eq_avgSNR_mul (P N₀ d_AR d_Ri δ : ℝ) (L : ℕ)
    (h_amp g_amp eps : Fin L → ℝ) :
    instantaneousSNR P N₀ d_AR d_Ri δ L h_amp g_amp eps =
      (avgSNR P N₀ d_AR δ / d_Ri ^ δ) * ‖compositeFadingSum L h_amp g_amp eps‖ ^ 2 := by
  simp only [instantaneousSNR, avgSNR, div_div]

/-- The instantaneous received SNR is nonnegative when power, noise variance, and link distances
are positive. -/
theorem instantaneousSNR_nonneg {P N₀ d_AR d_Ri : ℝ} (δ : ℝ) (L : ℕ)
    (h_amp g_amp eps : Fin L → ℝ) (hP : 0 < P) (hN₀ : 0 < N₀) (hd_AR : 0 < d_AR)
    (hd_Ri : 0 < d_Ri) :
    0 ≤ instantaneousSNR P N₀ d_AR d_Ri δ L h_amp g_amp eps := by
  have hcoeff : 0 < P / (N₀ * d_AR ^ δ * d_Ri ^ δ) := by positivity
  exact mul_nonneg hcoeff.le (sq_nonneg _)

/-! ### Discrete phase-shifting alphabet -/

/-- The $m$-th quantized phase shift $\frac{2\pi m}{2^Q}$ of a $Q$-bit RIS phase shifter, indexed
by $m \in \{0, 1, \dots, 2^Q - 1\}$. -/
def discretePhaseShift (Q : ℕ) (m : Fin (2 ^ Q)) : ℝ :=
  2 * Real.pi * (m.val : ℝ) / (2 ^ Q : ℝ)

theorem discretePhaseShift_def (Q : ℕ) (m : Fin (2 ^ Q)) :
    discretePhaseShift Q m = 2 * Real.pi * (m.val : ℝ) / (2 ^ Q : ℝ) := by rfl

/-- Finite set $\left\{0, \frac{2\pi}{2^Q}, \dots, \frac{2\pi(2^Q - 1)}{2^Q}\right\}$ of quantized
phase shifts available at resolution $Q$. -/
def discretePhaseSet (Q : ℕ) : Finset ℝ :=
  Finset.univ.image (discretePhaseShift Q)

theorem discretePhaseSet_def (Q : ℕ) :
    discretePhaseSet Q = Finset.univ.image (discretePhaseShift Q) := by rfl

/-- The quantized phase map `discretePhaseShift Q` is injective on `Fin (2 ^ Q)`. -/
theorem discretePhaseShift_injective (Q : ℕ) : Function.Injective (discretePhaseShift Q) := by
  intro m₁ m₂ h
  simp only [discretePhaseShift] at h
  have hpow : (2 : ℝ) ^ Q ≠ 0 := by positivity
  have hpi : (2 : ℝ) * Real.pi ≠ 0 := by positivity
  have h1 : 2 * Real.pi * (m₁.val : ℝ) = 2 * Real.pi * (m₂.val : ℝ) :=
    (div_left_inj₀ hpow).mp h
  have h2 : (m₁.val : ℝ) = (m₂.val : ℝ) := mul_left_cancel₀ hpi h1
  exact Fin.ext (Nat.cast_injective h2)

/-- The $Q$-bit discrete phase-shifting alphabet has cardinality $2^Q$. -/
@[simp]
theorem card_discretePhaseSet (Q : ℕ) : (discretePhaseSet Q).card = 2 ^ Q := by
  rw [discretePhaseSet, Finset.card_image_of_injective _ (discretePhaseShift_injective Q),
    Finset.card_univ, Fintype.card_fin]

/-- Zero phase shift $0$ belongs to `discretePhaseSet Q` for every quantizer resolution $Q$. -/
theorem zero_mem_discretePhaseSet (Q : ℕ) : (0 : ℝ) ∈ discretePhaseSet Q := by
  rw [discretePhaseSet, Finset.mem_image]
  refine ⟨⟨0, Nat.two_pow_pos Q⟩, Finset.mem_univ _, ?_⟩
  simp [discretePhaseShift]

/-- For 1-bit resolution ($Q = 1$), the discrete phase-shifting alphabet is $\{0, \pi\}$. -/
theorem discretePhaseSet_one : discretePhaseSet 1 = {0, Real.pi} := by
  have huniv : (Finset.univ : Finset (Fin (2 ^ 1))) = {0, 1} := by decide
  rw [discretePhaseSet, huniv, Finset.image_insert, Finset.image_singleton]
  have h0 : discretePhaseShift 1 0 = 0 := by
    simp [discretePhaseShift]
  have h1 : discretePhaseShift 1 1 = Real.pi := by
    simp only [discretePhaseShift, pow_one, Fin.coe_ofNat_eq_mod, Nat.one_mod, Nat.cast_one,
      mul_one]
    exact mul_div_cancel_left₀ Real.pi two_ne_zero
  rw [h0, h1]

/-! ### Annular eavesdropper distance-power distribution $f_Y$ -/

/-- Radial distance probability density function $f_d(r) = \frac{2r}{R_2^2 - R_1^2}$ on $[R_1, R_2]$
for a passive eavesdropper uniformly distributed in an annular ring around the RIS under a
homogeneous Poisson point process (HPPP). -/
def annularRadialPDF (R₁ R₂ r : ℝ) : ℝ :=
  if r ∈ Icc R₁ R₂ then 2 * r / (R₂ ^ 2 - R₁ ^ 2) else 0

theorem annularRadialPDF_def (R₁ R₂ r : ℝ) :
    annularRadialPDF R₁ R₂ r = if r ∈ Icc R₁ R₂ then 2 * r / (R₂ ^ 2 - R₁ ^ 2) else 0 := by
  rfl

/-- The annular radial density $\frac{2r}{R_2^2 - R_1^2}$ integrates to $1$ over $[R_1, R_2]$ for
$0 \le R_1 < R_2$. -/
theorem integral_annularRadialDensity {R₁ R₂ : ℝ} (hR₁ : 0 ≤ R₁) (hR : R₁ < R₂) :
    (∫ r in Icc R₁ R₂, (2 * r / (R₂ ^ 2 - R₁ ^ 2))) = 1 := by
  have hsq : R₁ ^ 2 < R₂ ^ 2 :=
    sq_lt_sq.mpr (by rwa [abs_of_nonneg hR₁, abs_of_pos (hR₁.trans_lt hR)])
  have hsub : R₂ ^ 2 - R₁ ^ 2 ≠ 0 := sub_ne_zero.mpr hsq.ne'
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hR.le]
  have hderiv : ∀ r ∈ uIcc R₁ R₂,
      HasDerivAt (fun x : ℝ ↦ x ^ 2 / (R₂ ^ 2 - R₁ ^ 2)) (2 * r / (R₂ ^ 2 - R₁ ^ 2)) r := by
    intro r _
    simpa using ((hasDerivAt_pow 2 r).div_const (R₂ ^ 2 - R₁ ^ 2))
  have hint : IntervalIntegrable (fun r : ℝ ↦ 2 * r / (R₂ ^ 2 - R₁ ^ 2)) volume R₁ R₂ :=
    ((continuous_const.mul continuous_id).div_const _).intervalIntegrable R₁ R₂
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, ← sub_div, div_self hsub]

/-- Unguarded expression $\frac{2 y^{2/\delta - 1}}{\delta (R_2^2 - R_1^2)}$ for the probability
density function of the transformed distance-power random variable $Y = d_{RE}^\delta$. -/
def distPowerDensity (δ R₁ R₂ y : ℝ) : ℝ :=
  2 * y ^ (2 / δ - 1) / (δ * (R₂ ^ 2 - R₁ ^ 2))

theorem distPowerDensity_def (δ R₁ R₂ y : ℝ) :
    distPowerDensity δ R₁ R₂ y = 2 * y ^ (2 / δ - 1) / (δ * (R₂ ^ 2 - R₁ ^ 2)) := by
  rfl

/-- Probability density function $f_Y(y) = \frac{2 y^{2/\delta - 1}}{\delta (R_2^2 - R_1^2)}$ for
$R_1^\delta \le y \le R_2^\delta$ (and $0$ outside $[R_1^\delta, R_2^\delta]$) of the eavesdropper
distance-power random variable $Y = d_{RE}^\delta$. -/
def distPowerPDF (δ R₁ R₂ y : ℝ) : ℝ :=
  if y ∈ Icc (R₁ ^ δ) (R₂ ^ δ) then 2 * y ^ (2 / δ - 1) / (δ * (R₂ ^ 2 - R₁ ^ 2)) else 0

theorem distPowerPDF_def (δ R₁ R₂ y : ℝ) :
    distPowerPDF δ R₁ R₂ y =
      if y ∈ Icc (R₁ ^ δ) (R₂ ^ δ) then 2 * y ^ (2 / δ - 1) / (δ * (R₂ ^ 2 - R₁ ^ 2)) else 0 := by
  rfl

/-- On its support $[R_1^\delta, R_2^\delta]$, `distPowerPDF` agrees with `distPowerDensity`. -/
theorem distPowerPDF_of_mem {δ R₁ R₂ y : ℝ} (hy : y ∈ Icc (R₁ ^ δ) (R₂ ^ δ)) :
    distPowerPDF δ R₁ R₂ y = distPowerDensity δ R₁ R₂ y := by
  rw [distPowerPDF, distPowerDensity, ite_eq_left_iff]
  exact fun h ↦ absurd hy h

/-- The distance-power density `distPowerDensity` is nonnegative for $y \ge 0$, $\delta > 0$, and
$0 < R_1 < R_2$. -/
theorem distPowerDensity_nonneg {δ R₁ R₂ y : ℝ} (hδ : 0 < δ) (hR₁ : 0 < R₁) (hR : R₁ < R₂)
    (hy : 0 ≤ y) :
    0 ≤ distPowerDensity δ R₁ R₂ y := by
  have hsq : R₁ ^ 2 < R₂ ^ 2 :=
    sq_lt_sq.mpr (by rwa [abs_of_pos hR₁, abs_of_pos (hR₁.trans hR)])
  have hsub : 0 < R₂ ^ 2 - R₁ ^ 2 := sub_pos.mpr hsq
  have hy_pow : 0 ≤ y ^ (2 / δ - 1) := Real.rpow_nonneg hy _
  rw [distPowerDensity]
  positivity

/-- The distance-power PDF $f_Y(y)$ is nonnegative everywhere for $\delta > 0$ and
$0 < R_1 < R_2$. -/
theorem distPowerPDF_nonneg {δ R₁ R₂ : ℝ} (y : ℝ) (hδ : 0 < δ) (hR₁ : 0 < R₁) (hR : R₁ < R₂) :
    0 ≤ distPowerPDF δ R₁ R₂ y := by
  rw [distPowerPDF]
  split_ifs with hy
  · have hy_pos : 0 < y := lt_of_lt_of_le (Real.rpow_pos_of_pos hR₁ δ) hy.1
    exact distPowerDensity_nonneg hδ hR₁ hR hy_pos.le
  · exact le_rfl

/-- The distance-power density `distPowerDensity` is continuous on $[R_1^\delta, R_2^\delta]$
whenever $0 < R_1$. -/
theorem continuousOn_distPowerDensity {δ R₁ R₂ : ℝ} (hR₁ : 0 < R₁) :
    ContinuousOn (distPowerDensity δ R₁ R₂) (Icc (R₁ ^ δ) (R₂ ^ δ)) := by
  intro y hy
  have hy_pos : 0 < y := lt_of_lt_of_le (Real.rpow_pos_of_pos hR₁ δ) hy.1
  unfold distPowerDensity
  refine ((continuousAt_const.mul
    (Real.continuousAt_rpow_const y (2 / δ - 1) (Or.inl hy_pos.ne'))).div_const
      _).continuousWithinAt

/-- The distance-power density `distPowerDensity` is integrable on $[R_1^\delta, R_2^\delta]$
whenever $0 < R_1$. -/
theorem integrableOn_distPowerDensity {δ R₁ R₂ : ℝ} (hR₁ : 0 < R₁) :
    IntegrableOn (distPowerDensity δ R₁ R₂) (Icc (R₁ ^ δ) (R₂ ^ δ)) :=
  (continuousOn_distPowerDensity hR₁).integrableOn_Icc

/-- The distance-power density $f_Y(y) = \frac{2 y^{2/\delta - 1}}{\delta (R_2^2 - R_1^2)}$
integrates to $1$ over $[R_1^\delta, R_2^\delta]$ for $\delta > 0$ and $0 < R_1 < R_2$. -/
theorem integral_distPowerDensity {δ R₁ R₂ : ℝ} (hδ : 0 < δ) (hR₁ : 0 < R₁) (hR : R₁ < R₂) :
    (∫ y in Icc (R₁ ^ δ) (R₂ ^ δ), distPowerDensity δ R₁ R₂ y) = 1 := by
  have hR₂ : 0 < R₂ := hR₁.trans hR
  have hpow_le : R₁ ^ δ ≤ R₂ ^ δ := Real.rpow_le_rpow hR₁.le hR.le hδ.le
  have hsq : R₁ ^ 2 < R₂ ^ 2 :=
    sq_lt_sq.mpr (by rwa [abs_of_pos hR₁, abs_of_pos hR₂])
  have hsub : R₂ ^ 2 - R₁ ^ 2 ≠ 0 := sub_ne_zero.mpr hsq.ne'
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hpow_le]
  have hderiv : ∀ y ∈ uIcc (R₁ ^ δ) (R₂ ^ δ),
      HasDerivAt (fun x : ℝ ↦ x ^ (2 / δ) / (R₂ ^ 2 - R₁ ^ 2)) (distPowerDensity δ R₁ R₂ y) y := by
    intro y hy
    rw [uIcc_of_le hpow_le] at hy
    have hy_pos : 0 < y := lt_of_lt_of_le (Real.rpow_pos_of_pos hR₁ δ) hy.1
    have hd := (Real.hasDerivAt_rpow_const (p := 2 / δ) (Or.inl hy_pos.ne')).div_const
      (R₂ ^ 2 - R₁ ^ 2)
    convert hd using 1
    unfold distPowerDensity
    have hδ' : δ ≠ 0 := hδ.ne'
    field_simp
  have hint : IntervalIntegrable (distPowerDensity δ R₁ R₂) volume (R₁ ^ δ) (R₂ ^ δ) :=
    (continuousOn_distPowerDensity hR₁).intervalIntegrable_of_Icc hpow_le
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have h1 : (R₁ ^ δ) ^ (2 / δ) = R₁ ^ 2 := by
    rw [← Real.rpow_mul hR₁.le, mul_div_cancel₀ _ hδ.ne', Real.rpow_two]
  have h2 : (R₂ ^ δ) ^ (2 / δ) = R₂ ^ 2 := by
    rw [← Real.rpow_mul hR₂.le, mul_div_cancel₀ _ hδ.ne', Real.rpow_two]
  rw [h1, h2, ← sub_div, div_self hsub]

/-! ### Instantaneous secrecy capacity and general secrecy metric integrals -/

/-- Instantaneous secrecy capacity
$C_s = [\log_2(1 + \gamma_B) - \log_2(1 + \gamma_E)]^+$ of the non-colluding wiretap channel. -/
def secrecyCapacity (γB γE : ℝ) : ℝ :=
  posPart (Real.logb 2 (1 + γB) - Real.logb 2 (1 + γE))

theorem secrecyCapacity_def (γB γE : ℝ) :
    secrecyCapacity γB γE = posPart (Real.logb 2 (1 + γB) - Real.logb 2 (1 + γE)) := by rfl

/-- The instantaneous secrecy capacity $C_s$ is always nonnegative. -/
@[simp]
theorem secrecyCapacity_nonneg (γB γE : ℝ) : 0 ≤ secrecyCapacity γB γE :=
  posPart_nonneg _

/-- For $\gamma_B > -1$ and $\gamma_E > -1$, the instantaneous secrecy capacity $C_s$ is strictly
positive if and only if $\gamma_E < \gamma_B$. -/
theorem secrecyCapacity_pos_iff {γB γE : ℝ} (hB : -1 < γB) (hE : -1 < γE) :
    0 < secrecyCapacity γB γE ↔ γE < γB := by
  rw [secrecyCapacity, posPart_pos_iff, sub_pos,
    Real.logb_lt_logb_iff (by norm_num : (1 : ℝ) < 2) (by linarith) (by linarith),
    add_lt_add_iff_left]

/-- Secrecy rate threshold ratio $R_s = 2^{R_t}$ associated with a target secrecy rate $R_t$. -/
def secrecyRateRatio (Rt : ℝ) : ℝ :=
  (2 : ℝ) ^ Rt

theorem secrecyRateRatio_def (Rt : ℝ) : secrecyRateRatio Rt = (2 : ℝ) ^ Rt := by rfl

/-- The secrecy rate threshold ratio $R_s = 2^{R_t}$ is always strictly positive. -/
theorem secrecyRateRatio_pos (Rt : ℝ) : 0 < secrecyRateRatio Rt :=
  Real.rpow_pos_of_pos two_pos Rt

/-- Secrecy rate threshold shift $W = 2^{R_t} - 1 = R_s - 1$ associated with a target secrecy rate
$R_t$. -/
def secrecyRateShift (Rt : ℝ) : ℝ :=
  (2 : ℝ) ^ Rt - 1

theorem secrecyRateShift_def (Rt : ℝ) : secrecyRateShift Rt = (2 : ℝ) ^ Rt - 1 := by rfl

/-- The threshold shift satisfies $W = R_s - 1$. -/
theorem secrecyRateShift_eq_sub_one (Rt : ℝ) :
    secrecyRateShift Rt = secrecyRateRatio Rt - 1 := by rfl

/-- For a nonnegative target secrecy rate $R_t \ge 0$, the threshold shift $W = 2^{R_t} - 1$ is
nonnegative. -/
theorem secrecyRateShift_nonneg {Rt : ℝ} (hRt : 0 ≤ Rt) : 0 ≤ secrecyRateShift Rt := by
  rw [secrecyRateShift, sub_nonneg]
  exact Real.one_le_rpow (by norm_num) hRt

/-- Outage event characterization: for a positive target secrecy rate $R_t > 0$ and nonnegative
SNRs $\gamma_B, \gamma_E \ge 0$, secrecy outage $C_s < R_t$ occurs if and only if
$\gamma_B < R_s \gamma_E + W$. -/
theorem secrecyCapacity_lt_iff {γB γE Rt : ℝ} (hRt : 0 < Rt) (hB : 0 ≤ γB) (hE : 0 ≤ γE) :
    secrecyCapacity γB γE < Rt ↔ γB < secrecyRateRatio Rt * γE + secrecyRateShift Rt := by
  have hB1 : 0 < 1 + γB := by linarith
  have hE1 : 0 < 1 + γE := by linarith
  have h2Rt : 0 < (2 : ℝ) ^ Rt := Real.rpow_pos_of_pos two_pos Rt
  rw [secrecyCapacity, posPart_lt_iff hRt, ← Real.logb_div hB1.ne' hE1.ne']
  have hRt_log : Rt = Real.logb 2 ((2 : ℝ) ^ Rt) :=
    (Real.logb_rpow two_pos (by norm_num : (2 : ℝ) ≠ 1)).symm
  nth_rw 1 [hRt_log]
  rw [Real.logb_lt_logb_iff (by norm_num : (1 : ℝ) < 2) (div_pos hB1 hE1) h2Rt, div_lt_iff₀ hE1]
  unfold secrecyRateRatio secrecyRateShift
  constructor <;> intro h <;> linarith

/-- General integral operator for the secrecy outage probability (SOP):
$$\mathcal{P}_{\mathrm{out}} = \int_0^\infty F_B(R_s \gamma + W) f_E(\gamma) \, d\gamma.$$ -/
def sopIntegral (cdfB pdfE : ℝ → ℝ) (Rs W : ℝ) : ℝ :=
  ∫ γ in Ioi (0 : ℝ), cdfB (Rs * γ + W) * pdfE γ

theorem sopIntegral_def (cdfB pdfE : ℝ → ℝ) (Rs W : ℝ) :
    sopIntegral cdfB pdfE Rs W = ∫ γ in Ioi (0 : ℝ), cdfB (Rs * γ + W) * pdfE γ := by rfl

/-- General integral operator for the lower bound of the secrecy outage probability:
$$\mathcal{P}_{\mathrm{out}}^L = \int_0^\infty F_B(R_s \gamma) f_E(\gamma) \, d\gamma.$$ -/
def sopLowerIntegral (cdfB pdfE : ℝ → ℝ) (Rs : ℝ) : ℝ :=
  ∫ γ in Ioi (0 : ℝ), cdfB (Rs * γ) * pdfE γ

theorem sopLowerIntegral_def (cdfB pdfE : ℝ → ℝ) (Rs : ℝ) :
    sopLowerIntegral cdfB pdfE Rs = ∫ γ in Ioi (0 : ℝ), cdfB (Rs * γ) * pdfE γ := by rfl

/-- General integral operator for the probability of non-zero secrecy capacity (PNZ):
$$\mathcal{P}_{\mathrm{nz}} = \int_0^\infty f_B(\gamma) F_E(\gamma) \, d\gamma.$$ -/
def pnzIntegral (pdfB cdfE : ℝ → ℝ) : ℝ :=
  ∫ γ in Ioi (0 : ℝ), pdfB γ * cdfE γ

theorem pnzIntegral_def (pdfB cdfE : ℝ → ℝ) :
    pnzIntegral pdfB cdfE = ∫ γ in Ioi (0 : ℝ), pdfB γ * cdfE γ := by rfl

/-- If Bob's CDF $F_B$ is monotone nondecreasing on $[0, \infty)$, $R_s \ge 0$, $W \ge 0$, and
Eve's PDF $f_E$ is nonnegative on $(0, \infty)$, then the SOP lower-bound integral is at most the
exact SOP integral: $\mathcal{P}_{\mathrm{out}}^L \le \mathcal{P}_{\mathrm{out}}$. -/
theorem sopLowerIntegral_le_sopIntegral {cdfB pdfE : ℝ → ℝ} {Rs W : ℝ}
    (hmono : MonotoneOn cdfB (Ici 0)) (hRs : 0 ≤ Rs) (hW : 0 ≤ W)
    (hpdfE : ∀ γ > 0, 0 ≤ pdfE γ)
    (hint_low : IntegrableOn (fun γ ↦ cdfB (Rs * γ) * pdfE γ) (Ioi 0))
    (hint_sop : IntegrableOn (fun γ ↦ cdfB (Rs * γ + W) * pdfE γ) (Ioi 0)) :
    sopLowerIntegral cdfB pdfE Rs ≤ sopIntegral cdfB pdfE Rs W := by
  unfold sopLowerIntegral sopIntegral
  refine setIntegral_mono_on hint_low hint_sop measurableSet_Ioi fun γ hγ ↦ ?_
  have hγ_pos : 0 < γ := hγ
  have h1 : Rs * γ ∈ Ici (0 : ℝ) := mul_nonneg hRs hγ_pos.le
  have h2 : Rs * γ + W ∈ Ici (0 : ℝ) := add_nonneg h1 hW
  exact mul_le_mul_of_nonneg_right (hmono h1 h2 (le_add_of_nonneg_right hW)) (hpdfE γ hγ_pos)

end Papers.arxiv_2202_05979
