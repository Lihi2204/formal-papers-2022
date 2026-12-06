module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shenjie Huang, Yichen Li, Cheng Chen,
   Mohammad Dehghani Soltani, Robert Henderson, Majid Safari, Harald Haas, "Performance Analysis
   of SPAD-Based Optical Wireless Communication with OFDM", arXiv:2206.02062 (v1),
   https://arxiv.org/abs/2206.02062. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.CyclicPlancherel
public import PaperLib.Probability.Distributions.BussgangTheorem
public import PaperLib.Probability.Distributions.GammaGamma
public import PaperLib.Probability.Gaussian.TiltedIntegrals

/-!
# Core Definitions and Shared Carriers (`arXiv:2206.02062v1`)

Core definitions, structures, well-posedness predicates, and 1-to-1 recalls of `PaperLib`
carriers for *Performance Analysis of SPAD-Based Optical Wireless Communication with OFDM*
(`arXiv:2206.02062v1`) under standard Lean axioms.

## Source correspondence

`SPAD_OFDM.tex` (Sections 2–4, Eqs. (1)–(60), Table I).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators NNReal Topology

namespace Papers.arxiv_2206_02062

/-! ### 1. Recalls of `PaperLib` Gaussian, Bussgang, and Gamma–Gamma Carriers -/

/-- Standard normal probability density function $f(x) = (2\pi)^{-1/2} e^{-x^2/2}$ (Eq. (6)). -/
@[nolint defsWithUnderscore]
abbrev stdGaussPDF : ℝ → ℝ := ProbabilityTheory.gaussianPDFReal 0 1

/-- Definitional formula for `stdGaussPDF`. -/
theorem stdGaussPDF_def : stdGaussPDF = ProbabilityTheory.gaussianPDFReal 0 1 := by rfl

/-- Pointwise evaluation formula for `stdGaussPDF`. -/
@[simp, grind =]
theorem stdGaussPDF_apply (x : ℝ) :
    stdGaussPDF x = ProbabilityTheory.gaussianPDFReal 0 1 x := by rfl

/-- Zeroth-order exponentially tilted Gaussian interval integral (1-to-1 recall). -/
@[nolint defsWithUnderscore]
abbrev gaussTiltedZero : ℝ → ℝ → ℝ → ℝ := ProbabilityTheory.gaussTiltedZero

/-- First-order exponentially tilted Gaussian interval integral (1-to-1 recall). -/
@[nolint defsWithUnderscore]
abbrev gaussTiltedOne : ℝ → ℝ → ℝ → ℝ := ProbabilityTheory.gaussTiltedOne

/-- Second-order exponentially tilted Gaussian interval integral (1-to-1 recall). -/
@[nolint defsWithUnderscore]
abbrev gaussTiltedTwo : ℝ → ℝ → ℝ → ℝ := ProbabilityTheory.gaussTiltedTwo

/-- Unnormalized zeroth-order tilted Gaussian interval integral (1-to-1 recall). -/
@[nolint defsWithUnderscore]
abbrev expTiltedZero : ℝ → ℝ → ℝ → ℝ := ProbabilityTheory.expTiltedZero

/-- Unnormalized first-order tilted Gaussian interval integral (1-to-1 recall). -/
@[nolint defsWithUnderscore]
abbrev expTiltedOne : ℝ → ℝ → ℝ → ℝ := ProbabilityTheory.expTiltedOne

/-- Unnormalized second-order tilted Gaussian interval integral (1-to-1 recall). -/
@[nolint defsWithUnderscore]
abbrev expTiltedTwo : ℝ → ℝ → ℝ → ℝ := ProbabilityTheory.expTiltedTwo

/-- Unnormalized zeroth-order shifted Gaussian interval integral (1-to-1 recall). -/
@[nolint defsWithUnderscore]
abbrev expShiftedZero : ℝ → ℝ → ℝ → ℝ := ProbabilityTheory.expShiftedZero

/-- Unnormalized first-order shifted Gaussian interval integral (1-to-1 recall). -/
@[nolint defsWithUnderscore]
abbrev expShiftedOne : ℝ → ℝ → ℝ → ℝ := ProbabilityTheory.expShiftedOne

/-- Unnormalized second-order shifted Gaussian interval integral (1-to-1 recall). -/
@[nolint defsWithUnderscore]
abbrev expShiftedTwo : ℝ → ℝ → ℝ → ℝ := ProbabilityTheory.expShiftedTwo

/-- Piecewise-clipped extension outside $[\kappa_{\mathrm{b}}, \kappa_{\mathrm{t}}]$ (1-to-1
recall). -/
@[nolint defsWithUnderscore]
abbrev clippedLift : ℝ → ℝ → (ℝ → ℝ) → ℝ → ℝ := ProbabilityTheory.clippedLift

/-- Bussgang linear gain $\alpha(h) = \mathbb{E}[X h(X)]$ under $X \sim \mathcal{N}(0, 1)$
(1-to-1 recall). -/
@[nolint defsWithUnderscore]
abbrev bussgangGain : (ℝ → ℝ) → ℝ := ProbabilityTheory.bussgangGain

/-- Bussgang distortion noise $w_d(h)(x) = h(x) - \alpha(h) x$ (1-to-1 recall). -/
@[nolint defsWithUnderscore]
abbrev bussgangNoise : (ℝ → ℝ) → ℝ → ℝ := ProbabilityTheory.bussgangNoise

/-- Gamma–Gamma atmospheric turbulence probability density function $\mathcal{F}_{h_f}(x)$
(Eq. (11), 1-to-1 recall). -/
@[nolint defsWithUnderscore]
abbrev gammaGammaPDF : ℝ → ℝ → ℝ → ℝ := ProbabilityTheory.gammaGammaPDF

/-- Gamma–Gamma Borel probability measure on $\mathbb{R}$ supported on $(0, \infty)$
(1-to-1 recall). -/
@[nolint defsWithUnderscore]
abbrev gammaGammaMeasure : ℝ → ℝ → Measure ℝ := ProbabilityTheory.gammaGammaMeasure

/-! ### 2. DCO-OFDM Transmitter and Clipping Definitions -/

section TransmitterDefs

/-- Normalized inverse discrete Fourier transform (IFFT) for $K$-point optical OFDM on
`EuclideanSpace ℂ (ZMod K)` (Eq. (1)). -/
@[nolint defsWithUnderscore]
def ofdmIFFT (K : ℕ) [NeZero K] (X : EuclideanSpace ℂ (ZMod K)) :
    EuclideanSpace ℂ (ZMod K) :=
  (ZMod.unitaryDFT K).symm X

/-- Definitional formula for `ofdmIFFT`. -/
theorem ofdmIFFT_def (K : ℕ) [NeZero K] (X : EuclideanSpace ℂ (ZMod K)) :
    ofdmIFFT K X = (ZMod.unitaryDFT K).symm X := by rfl

/-- Normalized discrete Fourier transform (FFT) for $K$-point optical OFDM on
`EuclideanSpace ℂ (ZMod K)` (Eq. (19)). -/
@[nolint defsWithUnderscore]
def ofdmFFT (K : ℕ) [NeZero K] (y : EuclideanSpace ℂ (ZMod K)) :
    EuclideanSpace ℂ (ZMod K) :=
  ZMod.unitaryDFT K y

/-- Definitional formula for `ofdmFFT`. -/
theorem ofdmFFT_def (K : ℕ) [NeZero K] (y : EuclideanSpace ℂ (ZMod K)) :
    ofdmFFT K y = ZMod.unitaryDFT K y := by rfl

/-- Hermitian symmetry predicate for an OFDM frequency-domain vector:
$X[-k] = \overline{X[k]}$ for every subcarrier $k \in \mathbb{Z}/K\mathbb{Z}$. -/
@[nolint defsWithUnderscore]
def IsHermitianSymmetric {K : ℕ} (X : EuclideanSpace ℂ (ZMod K)) : Prop :=
  ∀ k : ZMod K, X (-k) = starRingEnd ℂ (X k)

/-- Definitional equality for `IsHermitianSymmetric`. -/
theorem isHermitianSymmetric_def {K : ℕ} (X : EuclideanSpace ℂ (ZMod K)) :
    IsHermitianSymmetric X = (∀ k : ZMod K, X (-k) = starRingEnd ℂ (X k)) := by rfl

/-- Equivalence characterization for `IsHermitianSymmetric`. -/
theorem isHermitianSymmetric_iff {K : ℕ} (X : EuclideanSpace ℂ (ZMod K)) :
    IsHermitianSymmetric X ↔ ∀ k : ZMod K, X (-k) = starRingEnd ℂ (X k) := by rfl

/-- DCO-OFDM frame predicate: even FFT size $K$, zeroed $0$-th and $(K/2)$-th subcarriers, and
Hermitian symmetry across $\mathbb{Z}/K\mathbb{Z}$. -/
@[nolint defsWithUnderscore]
def IsDcoOfdmFrame {K : ℕ} (X : EuclideanSpace ℂ (ZMod K)) : Prop :=
  2 ∣ K ∧ X 0 = 0 ∧ X ((K / 2 : ℕ) : ZMod K) = 0 ∧ IsHermitianSymmetric X

/-- Definitional equality for `IsDcoOfdmFrame`. -/
theorem isDcoOfdmFrame_def {K : ℕ} (X : EuclideanSpace ℂ (ZMod K)) :
    IsDcoOfdmFrame X =
      (2 ∣ K ∧ X 0 = 0 ∧ X ((K / 2 : ℕ) : ZMod K) = 0 ∧ IsHermitianSymmetric X) := by rfl

/-- Equivalence characterization for `IsDcoOfdmFrame`. -/
theorem isDcoOfdmFrame_iff {K : ℕ} (X : EuclideanSpace ℂ (ZMod K)) :
    IsDcoOfdmFrame X ↔
      2 ∣ K ∧ X 0 = 0 ∧ X ((K / 2 : ℕ) : ZMod K) = 0 ∧ IsHermitianSymmetric X := by rfl

/-- Double-sided signal clipping of a real sample $x$ onto $[\kappa_{\mathrm{b}},
\kappa_{\mathrm{t}}]$ (Eq. (2)), implemented via `Set.projIcc`. -/
@[nolint defsWithUnderscore]
def ofdmClip (κb κt : ℝ) (hκ : κb ≤ κt) (x : ℝ) : ℝ :=
  (Set.projIcc κb κt hκ x : ℝ)

/-- Function-level definitional formula for `ofdmClip`. -/
theorem ofdmClip_def (κb κt : ℝ) (hκ : κb ≤ κt) :
    ofdmClip κb κt hκ = fun x ↦ (Set.projIcc κb κt hκ x : ℝ) := by rfl

/-- Pointwise evaluation formula for `ofdmClip`. -/
@[simp, grind =]
theorem ofdmClip_apply (κb κt : ℝ) (hκ : κb ≤ κt) (x : ℝ) :
    ofdmClip κb κt hκ x = (Set.projIcc κb κt hκ x : ℝ) := by rfl

/-- Parameter record for a DCO-OFDM optical transmitter with dynamic optical power limits,
normalized bottom/top clipping levels, and FFT size. -/
@[ext]
structure DcoOfdmTransmitter where
  /-- Minimal optical power of the light source $P_{\min}$. -/
  pMin : ℝ
  /-- Maximal optical power of the light source $P_{\max}$. -/
  pMax : ℝ
  /-- Normalized bottom clipping level $\kappa_{\mathrm{b}}$. -/
  κb : ℝ
  /-- Normalized top clipping level $\kappa_{\mathrm{t}}$. -/
  κt : ℝ
  /-- Number of FFT/IFFT subcarriers $K$. -/
  fftSize : ℕ

attribute [nolint defsWithUnderscore] DcoOfdmTransmitter.pMin DcoOfdmTransmitter.pMax
  DcoOfdmTransmitter.κb DcoOfdmTransmitter.κt DcoOfdmTransmitter.fftSize

/-- Physical well-posedness predicate for a `DcoOfdmTransmitter`: unipolar optical range
$0 \le P_{\min} < P_{\max}$, non-degenerate clipping window $\kappa_{\mathrm{b}} <
\kappa_{\mathrm{t}}$, and even FFT size $K \ge 4$. -/
@[nolint defsWithUnderscore]
def DcoOfdmTransmitter.IsWellPosed (tx : DcoOfdmTransmitter) : Prop :=
  0 ≤ tx.pMin ∧ tx.pMin < tx.pMax ∧ tx.κb < tx.κt ∧ 4 ≤ tx.fftSize ∧ 2 ∣ tx.fftSize

/-- Definitional formula for `DcoOfdmTransmitter.IsWellPosed`. -/
theorem DcoOfdmTransmitter.isWellPosed_def (tx : DcoOfdmTransmitter) :
    tx.IsWellPosed = (0 ≤ tx.pMin ∧ tx.pMin < tx.pMax ∧ tx.κb < tx.κt ∧
      4 ≤ tx.fftSize ∧ 2 ∣ tx.fftSize) := by rfl

/-- Electrical-to-optical scaling factor $\delta = (P_{\max} - P_{\min}) / (\kappa_{\mathrm{t}} -
\kappa_{\mathrm{b}})$ (Eq. (4)). -/
@[nolint defsWithUnderscore]
def txScale (pMin pMax κb κt : ℝ) : ℝ := (pMax - pMin) / (κt - κb)

/-- Definitional formula for `txScale`. -/
theorem txScale_def (pMin pMax κb κt : ℝ) :
    txScale pMin pMax κb κt = (pMax - pMin) / (κt - κb) := by rfl

/-- Optical DC bias $P_{\mathrm{bias}} = (P_{\min}\kappa_{\mathrm{t}} - P_{\max}\kappa_{\mathrm{b}})
/ (\kappa_{\mathrm{t}} - \kappa_{\mathrm{b}})$ (Eq. (4)). -/
@[nolint defsWithUnderscore]
def txBias (pMin pMax κb κt : ℝ) : ℝ := (pMin * κt - pMax * κb) / (κt - κb)

/-- Definitional formula for `txBias`. -/
theorem txBias_def (pMin pMax κb κt : ℝ) :
    txBias pMin pMax κb κt = (pMin * κt - pMax * κb) / (κt - κb) := by rfl

/-- Transmitted optical power waveform $x_{\mathrm{t}}(x) = \delta\,\mathrm{clip}(x) +
P_{\mathrm{bias}}$ (Eq. (3)). -/
@[nolint defsWithUnderscore]
def txOpticalSignal (pMin pMax κb κt : ℝ) (hκ : κb ≤ κt) (x : ℝ) : ℝ :=
  txScale pMin pMax κb κt * ofdmClip κb κt hκ x + txBias pMin pMax κb κt

/-- Function-level definitional formula for `txOpticalSignal`. -/
theorem txOpticalSignal_def (pMin pMax κb κt : ℝ) (hκ : κb ≤ κt) :
    txOpticalSignal pMin pMax κb κt hκ =
      fun x ↦ txScale pMin pMax κb κt * ofdmClip κb κt hκ x + txBias pMin pMax κb κt := by rfl

/-- Pointwise evaluation formula for `txOpticalSignal`. -/
@[simp, grind =]
theorem txOpticalSignal_apply (pMin pMax κb κt : ℝ) (hκ : κb ≤ κt) (x : ℝ) :
    txOpticalSignal pMin pMax κb κt hκ x =
      txScale pMin pMax κb κt * ofdmClip κb κt hκ x + txBias pMin pMax κb κt := by rfl

/-- Analytical formula for the average transmit optical power $\overline{P}_{\mathrm{Tx}}$ under
standard Gaussian pre-clipping signal statistics (Eq. (5)). -/
@[nolint defsWithUnderscore]
def avgTxOpticalPower (pMin pMax κb κt : ℝ) : ℝ :=
  txScale pMin pMax κb κt *
      (stdGaussPDF κb - stdGaussPDF κt + κt * ProbabilityTheory.gaussianQ κt +
        κb * ProbabilityTheory.gaussianQ (-κb)) +
    txBias pMin pMax κb κt

/-- Definitional formula for `avgTxOpticalPower`. -/
theorem avgTxOpticalPower_def (pMin pMax κb κt : ℝ) :
    avgTxOpticalPower pMin pMax κb κt =
      txScale pMin pMax κb κt *
          (stdGaussPDF κb - stdGaussPDF κt + κt * ProbabilityTheory.gaussianQ κt +
            κb * ProbabilityTheory.gaussianQ (-κb)) +
        txBias pMin pMax κb κt := by rfl

end TransmitterDefs

/-! ### 3. SPAD Array Receiver and Photon-Count Definitions -/

section SpadDefs

/-- Parameter record for a PQ-SPAD array receiver modeling PDE, photon energy, background power
and photon rate, dark count rate, afterpulsing and crosstalk, sample duration, dead time, and
pixel count. -/
@[ext]
structure SpadReceiver where
  /-- Photon detection efficiency $\Upsilon_{\mathrm{PDE}}$. -/
  pde : ℝ
  /-- Energy per photon $E_{\mathrm{ph}}$. -/
  photonEnergy : ℝ
  /-- Received background optical power $P_{\mathrm{B}}$. -/
  bgPower : ℝ
  /-- Background photon rate $\vartheta_{\mathrm{B}}$. -/
  bgPhotonRate : ℝ
  /-- Array dark count rate $\vartheta_{\mathrm{DCR}}$. -/
  dcr : ℝ
  /-- Afterpulsing probability $\varphi_{\mathrm{AP}}$. -/
  afterpulsingProb : ℝ
  /-- Crosstalk probability $\varphi_{\mathrm{CT}}$. -/
  crosstalkProb : ℝ
  /-- Time-domain OFDM sample duration $T_{\mathrm{s}}$. -/
  sampleDuration : ℝ
  /-- Dead time $\tau_{\mathrm{d}}$ of each SPAD pixel. -/
  deadTime : ℝ
  /-- Number of SPAD pixels $N_{\mathrm{a}}$ in the receiver array. -/
  arraySize : ℕ

attribute [nolint defsWithUnderscore] SpadReceiver.pde SpadReceiver.photonEnergy
  SpadReceiver.bgPower SpadReceiver.bgPhotonRate SpadReceiver.dcr SpadReceiver.afterpulsingProb
  SpadReceiver.crosstalkProb SpadReceiver.sampleDuration SpadReceiver.deadTime
  SpadReceiver.arraySize

/-- Physical well-posedness and consistency predicate for a `SpadReceiver`: positive PDE
$\Upsilon_{\mathrm{PDE}} \in (0, 1]$, positive photon energy $E_{\mathrm{ph}} > 0$, nonnegative
background power $P_{\mathrm{B}} \ge 0$ coupled via $\vartheta_{\mathrm{B}} =
\Upsilon_{\mathrm{PDE}} P_{\mathrm{B}} / E_{\mathrm{ph}}$, nonnegative dark-count and spurious
avalanche probabilities, PQ operating regime $0 \le \tau_{\mathrm{d}} \le T_{\mathrm{s}}$ with
$T_{\mathrm{s}} > 0$, and positive array size $N_{\mathrm{a}} > 0$. -/
@[nolint defsWithUnderscore]
def SpadReceiver.IsWellPosed (rx : SpadReceiver) : Prop :=
  0 < rx.pde ∧ rx.pde ≤ 1 ∧ 0 < rx.photonEnergy ∧ 0 ≤ rx.bgPower ∧
    rx.bgPhotonRate = rx.pde * rx.bgPower / rx.photonEnergy ∧
    0 ≤ rx.dcr ∧ 0 ≤ rx.afterpulsingProb ∧ rx.afterpulsingProb ≤ 1 ∧
    0 ≤ rx.crosstalkProb ∧ rx.crosstalkProb ≤ 1 ∧
    0 < rx.sampleDuration ∧ 0 ≤ rx.deadTime ∧ rx.deadTime ≤ rx.sampleDuration ∧
    0 < rx.arraySize

/-- Definitional formula for `SpadReceiver.IsWellPosed`. -/
theorem SpadReceiver.isWellPosed_def (rx : SpadReceiver) :
    rx.IsWellPosed =
      (0 < rx.pde ∧ rx.pde ≤ 1 ∧ 0 < rx.photonEnergy ∧ 0 ≤ rx.bgPower ∧
        rx.bgPhotonRate = rx.pde * rx.bgPower / rx.photonEnergy ∧
        0 ≤ rx.dcr ∧ 0 ≤ rx.afterpulsingProb ∧ rx.afterpulsingProb ≤ 1 ∧
        0 ≤ rx.crosstalkProb ∧ rx.crosstalkProb ≤ 1 ∧
        0 < rx.sampleDuration ∧ 0 ≤ rx.deadTime ∧ rx.deadTime ≤ rx.sampleDuration ∧
        0 < rx.arraySize) := by rfl

/-- Signal incident photon rate coefficient
$\mathcal{C}_{\mathrm{s}} = \Upsilon_{\mathrm{PDE}} \zeta
(1 + \varphi_{\mathrm{AP}} + \varphi_{\mathrm{CT}}) / E_{\mathrm{ph}}$ (Eq. (8)). -/
@[nolint defsWithUnderscore]
def signalCoeffCs (pde ζ φAP φCT Eph : ℝ) : ℝ :=
  pde * ζ * (1 + φAP + φCT) / Eph

/-- Definitional formula for `signalCoeffCs`. -/
theorem signalCoeffCs_def (pde ζ φAP φCT Eph : ℝ) :
    signalCoeffCs pde ζ φAP φCT Eph = pde * ζ * (1 + φAP + φCT) / Eph := by rfl

/-- Noise incident photon rate coefficient
$\mathcal{C}_{\mathrm{n}} = (\vartheta_{\mathrm{DCR}} + \vartheta_{\mathrm{B}})(1 +
\varphi_{\mathrm{AP}} + \varphi_{\mathrm{CT}})$ (Eq. (8)). -/
@[nolint defsWithUnderscore]
def noiseCoeffCn (ϑDCR ϑB φAP φCT : ℝ) : ℝ := (ϑDCR + ϑB) * (1 + φAP + φCT)

/-- Definitional formula for `noiseCoeffCn`. -/
theorem noiseCoeffCn_def (ϑDCR ϑB φAP φCT : ℝ) :
    noiseCoeffCn ϑDCR ϑB φAP φCT = (ϑDCR + ϑB) * (1 + φAP + φCT) := by rfl

/-- Full expression for the SPAD array incident photon rate $\lambda_{\mathrm{a}}$ as a function of
transmitted optical power $p$ (Eq. (7)). -/
@[nolint defsWithUnderscore]
def incidentPhotonRateFull (pde ζ p ϑDCR ϑB φAP φCT Eph : ℝ) : ℝ :=
  (pde * ζ * p / Eph + ϑDCR + ϑB) * (1 + φAP + φCT)

/-- Definitional formula for `incidentPhotonRateFull`. -/
theorem incidentPhotonRateFull_def (pde ζ p ϑDCR ϑB φAP φCT Eph : ℝ) :
    incidentPhotonRateFull pde ζ p ϑDCR ϑB φAP φCT Eph =
      (pde * ζ * p / Eph + ϑDCR + ϑB) * (1 + φAP + φCT) := by rfl

/-- Affine representation $\lambda_{\mathrm{a}} = \mathcal{C}_{\mathrm{s}} p +
\mathcal{C}_{\mathrm{n}}$ of the SPAD incident photon rate (Eq. (9)). -/
@[nolint defsWithUnderscore]
def incidentPhotonRate (cs cn p : ℝ) : ℝ := cs * p + cn

/-- Definitional formula for `incidentPhotonRate`. -/
theorem incidentPhotonRate_def (cs cn p : ℝ) :
    incidentPhotonRate cs cn p = cs * p + cn := by rfl

/-- Mean detected photon count $\mu_{\mathrm{s}}$ of a single PQ-SPAD pixel over sample duration
$T_{\mathrm{s}}$ (Eq. (14)). -/
@[nolint defsWithUnderscore]
def pqSingleSpadMean (lam Ts τd : ℝ) (Na : ℕ) : ℝ :=
  (lam * Ts / Na) * Real.exp (-(lam * τd / Na))

/-- Definitional formula for `pqSingleSpadMean`. -/
theorem pqSingleSpadMean_def (lam Ts τd : ℝ) (Na : ℕ) :
    pqSingleSpadMean lam Ts τd Na = (lam * Ts / Na) * Real.exp (-(lam * τd / Na)) := by rfl

/-- Mean detected photon count $\mu_{\mathrm{a}}$ of the PQ-SPAD array over sample duration
$T_{\mathrm{s}}$ (Eq. (15)). -/
@[nolint defsWithUnderscore]
def pqArraySpadMean (lam Ts τd : ℝ) (Na : ℕ) : ℝ :=
  lam * Ts * Real.exp (-(lam * τd / Na))

/-- Definitional formula for `pqArraySpadMean`. -/
theorem pqArraySpadMean_def (lam Ts τd : ℝ) (Na : ℕ) :
    pqArraySpadMean lam Ts τd Na = lam * Ts * Real.exp (-(lam * τd / Na)) := by rfl

/-- Variance $\sigma_{\mathrm{s}}^2$ of the detected photon count of a single PQ-SPAD pixel over
sample duration $T_{\mathrm{s}}$ (Eq. (16)). -/
@[nolint defsWithUnderscore]
def pqSingleSpadVar (lam Ts τd : ℝ) (Na : ℕ) : ℝ :=
  pqSingleSpadMean lam Ts τd Na - (pqSingleSpadMean lam Ts τd Na) ^ 2 * (1 - (1 - τd / Ts) ^ 2)

/-- Definitional formula for `pqSingleSpadVar`. -/
theorem pqSingleSpadVar_def (lam Ts τd : ℝ) (Na : ℕ) :
    pqSingleSpadVar lam Ts τd Na = pqSingleSpadMean lam Ts τd Na -
      (pqSingleSpadMean lam Ts τd Na) ^ 2 * (1 - (1 - τd / Ts) ^ 2) := by rfl

/-- Variance $\sigma_{\mathrm{a}}^2$ of the detected photon count of the PQ-SPAD array over sample
duration $T_{\mathrm{s}}$ (Eq. (17)). -/
@[nolint defsWithUnderscore]
def pqArraySpadVar (lam Ts τd : ℝ) (Na : ℕ) : ℝ :=
  lam * Ts * Real.exp (-(lam * τd / Na)) -
    (lam ^ 2 * Ts * τd / Na) * Real.exp (-(2 * lam * τd / Na)) * (2 - τd / Ts)

/-- Definitional formula for `pqArraySpadVar`. -/
theorem pqArraySpadVar_def (lam Ts τd : ℝ) (Na : ℕ) :
    pqArraySpadVar lam Ts τd Na = lam * Ts * Real.exp (-(lam * τd / Na)) -
      (lam ^ 2 * Ts * τd / Na) * Real.exp (-(2 * lam * τd / Na)) * (2 - τd / Ts) := by rfl

end SpadDefs

end Papers.arxiv_2206_02062
