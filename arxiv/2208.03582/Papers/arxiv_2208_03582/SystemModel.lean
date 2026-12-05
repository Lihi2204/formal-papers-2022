module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emre Arslan, Fatih Kilinc, Sultangali
   Arzykulov, Ali Tugberk Dogukan, Abdulkadir Celik, Ertugrul Basar, Ahmad M. Eltawil,
   "Reconfigurable Intelligent Surface Enabled Over-the-Air Uplink Non-orthogonal Multiple
   Access", arXiv:2208.03582 (v1), https://arxiv.org/abs/2208.03582. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Order.Filter.AtTopBot.Field

/-! # End-to-End System Model for Hybrid RIS-Enabled Over-the-Air Uplink NOMA

This module formalizes the physical-layer system model, coherent phase-shift alignment, scalar and
matrix-vector received-signal representations, user SINR expressions under perfect and imperfect
successive interference cancellation (SIC), 3GPP UMi NLOS large-scale path-loss model, and default
simulation parameter instantiation for the two-user hybrid reconfigurable intelligent surface (RIS)
over-the-air uplink NOMA scheme of Arslan et al. (`arXiv:2208.03582v1`) under standard Lean
axioms.

## Main declarations

- `HybridRISSystem`, `ChannelRealization`: system parameters (`M`, `N`, `alpha`, `Pt`, `sigmaZSq`,
  `W0`) and single-slot complex baseband channel/noise vectors.
- `coherentPhase`, `coherentActiveTheta`, `coherentPassiveBeta`, `coherentActive_prod_eq`,
  `coherentPassive_prod_eq`: unit-modulus phase alignment canceling cascaded user-RIS-BS phases.
- `activeCascadeSum`, `passiveCascadeSum`, `receivedSignalScalar`, `receivedSignalMatrix`,
  `receivedSignalScalar_eq_matrix`, `receivedSignal_coherent`: scalar and diagonal-matrix
  baseband received signal models and their equivalence.
- `sinrOne`, `sinrTwoImperfectSIC`, `sinrTwo`, `sinrOne_nonneg`, `sinrTwoImperfectSIC_nonneg`,
  `sinrTwo_nonneg`, `sinrTwoImperfectSIC_strictAnti`, `sinrOne_strictMono_Pt`,
  `tendsto_sinrOne_atTop`: SINR definitions, monotonicity in transmit power and residual SIC
  factor, and high-power interference-limited asymptotic ceiling.
- `pathLossUMiNLOSdB`, `pathLossLinear`, `channelVarianceFromPathLoss`,
  `pathLossUMiNLOSdB_strictMono_dist`, `pathLossUMiNLOSdB_strictMono_freq`,
  `channelVarianceFromPathLoss_pos`, `defaultHybridRISSystem`, `defaultChannelWitness`:
  3GPP UMi NLOS path-loss model and concrete default system instantiation with positive SINRs.

## Source correspondence

- **Section II (`End-To-End System Model`, `arXiv:2208.03582v1`)**:
  - Eq.: `receivedSignalScalar`, `activeCascadeSum`, `passiveCascadeSum`.
  - Coherent phase alignment ($\theta^m = e^{-j\angle(h_1^m h_{BS}^m)}$,
    $\beta^n = e^{-j\angle(g_2^n g_{BS}^n)}$): `coherentPhase`, `coherentActiveTheta`,
    `coherentPassiveBeta`, `coherentActive_prod_eq`, `coherentPassive_prod_eq`.
  - Eq.: `receivedSignalMatrix`, `receivedSignalScalar_eq_matrix`.
  - Eq.: `sinrOne`, `sinrTwo`.
- **Section V (`Simulation Results`)**:
  - Imperfect SIC SINR ($\epsilon \ge 0$): `sinrTwoImperfectSIC`, `sinrTwoImperfectSIC_strictAnti`.
  - High-$P_t$ SINR scaling and error-floor saturation: `sinrOne_strictMono_Pt`,
    `tendsto_sinrOne_atTop`.
  - Eq.: `pathLossUMiNLOSdB`, `pathLossLinear`, `channelVarianceFromPathLoss`,
    `pathLossUMiNLOSdB_strictMono_dist`, `pathLossUMiNLOSdB_strictMono_freq`,
    `channelVarianceFromPathLoss_pos`.
  - Tables II and III (`Default Parameters` and `Computer Simulation Set-Up Parameters`):
    `defaultHybridRISSystem`, `defaultCarrierFreqGHz`, `defaultDistUserRIS`, `defaultDistRISBS`,
    `defaultDistUserBS`, `defaultChannelWitness`.

## Formalization Notes

None in the formalized equations of Section II, Section V, and Tables II-III; in the printed
matrix expression for the received signal, the transpose superscript on the
active-RIS amplifier noise vector is omitted by typographical convention (represented directly via
`dotProduct` in `receivedSignalMatrix`).
-/

namespace Papers.arxiv_2208_03582

@[expose] public section

/-! ### System and Channel Structures -/

/-- System-level configuration for a two-user hybrid RIS-assisted uplink NOMA network with `M`
active elements (power amplification factor `alpha` and per-element amplifier noise variance
`sigmaZSq`), `N` passive elements, common user transmit power `Pt`, and base-station AWGN variance
`W0`. -/
@[ext]
structure HybridRISSystem where
  /-- Number of active reflecting elements in the hybrid RIS partition. -/
  M : ℕ
  /-- Number of passive reflecting elements in the hybrid RIS partition. -/
  N : ℕ
  /-- Linear power amplification factor at each active RIS element. -/
  alpha : ℝ
  /-- Common uplink transmit power of each user. -/
  Pt : ℝ
  /-- Noise variance of the amplifier at each active RIS element. -/
  sigmaZSq : ℝ
  /-- Additive white Gaussian noise variance at the base station. -/
  W0 : ℝ
  /-- Non-negativity of the active RIS amplification factor. -/
  hAlpha : 0 ≤ alpha
  /-- Non-negativity of the common user transmit power. -/
  hPt : 0 ≤ Pt
  /-- Non-negativity of the active RIS amplifier noise variance. -/
  hSigmaZSq : 0 ≤ sigmaZSq
  /-- Non-negativity of the base-station AWGN variance. -/
  hW0 : 0 ≤ W0

/-- Canonical unit-parameter inhabited instance for `HybridRISSystem`. -/
instance instInhabitedHybridRISSystem : Inhabited HybridRISSystem where
  default :=
    { M := 1
      N := 1
      alpha := 1
      Pt := 1
      sigmaZSq := 1
      W0 := 1
      hAlpha := zero_le_one
      hPt := zero_le_one
      hSigmaZSq := zero_le_one
      hW0 := zero_le_one }

/-- Single-slot complex baseband channel coefficients and thermal noise samples for a two-user
hybrid RIS uplink system with `M` active and `N` passive elements. -/
@[ext]
structure ChannelRealization (M N : ℕ) where
  /-- Channel vector from user 1 to the `M` active RIS elements. -/
  h1 : Fin M → ℂ
  /-- Channel vector from user 2 to the `M` active RIS elements. -/
  h2 : Fin M → ℂ
  /-- Channel vector from the `M` active RIS elements to the base station. -/
  hBS : Fin M → ℂ
  /-- Channel vector from user 1 to the `N` passive RIS elements. -/
  g1 : Fin N → ℂ
  /-- Channel vector from user 2 to the `N` passive RIS elements. -/
  g2 : Fin N → ℂ
  /-- Channel vector from the `N` passive RIS elements to the base station. -/
  gBS : Fin N → ℂ
  /-- Amplifier thermal noise vector at the `M` active RIS elements. -/
  z : Fin M → ℂ
  /-- Additive white Gaussian noise sample at the base station. -/
  w0 : ℂ

/-- Zero-channel inhabited instance for `ChannelRealization M N`. -/
instance instInhabitedChannelRealization (M N : ℕ) : Inhabited (ChannelRealization M N) where
  default :=
    { h1 := 0
      h2 := 0
      hBS := 0
      g1 := 0
      g2 := 0
      gBS := 0
      z := 0
      w0 := 0 }

/-! ### Coherent Phase Alignment -/

/-- Unit-modulus complex phase shift canceling the argument of `c` (set to `1` when `c = 0`). -/
noncomputable def coherentPhase (c : ℂ) : ℂ :=
  if c = 0 then 1 else Complex.exp (-Complex.I * (Complex.arg c : ℂ))

/-- Definitional unfolding lemma for `coherentPhase`. -/
theorem coherentPhase_def (c : ℂ) :
    coherentPhase c = if c = 0 then 1 else Complex.exp (-Complex.I * (Complex.arg c : ℂ)) :=
  rfl

@[simp]
theorem coherentPhase_zero : coherentPhase 0 = 1 := by
  simp [coherentPhase_def]

@[simp]
theorem norm_coherentPhase (c : ℂ) : ‖coherentPhase c‖ = 1 := by
  rw [coherentPhase_def]
  split_ifs with hc
  · simp
  · have hArg : -Complex.I * (Complex.arg c : ℂ) = ((-Complex.arg c : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hArg, Complex.norm_exp_ofReal_mul_I]

@[simp]
theorem mul_coherentPhase_eq_norm (c : ℂ) : c * coherentPhase c = (‖c‖ : ℂ) := by
  rw [coherentPhase_def]
  split_ifs with hc
  · simp [hc]
  · have hPolar : (‖c‖ : ℂ) * Complex.exp ((Complex.arg c : ℂ) * Complex.I) = c :=
      Complex.norm_mul_exp_arg_mul_I c
    calc
      c * Complex.exp (-Complex.I * (Complex.arg c : ℂ))
          = ((‖c‖ : ℂ) * Complex.exp ((Complex.arg c : ℂ) * Complex.I)) *
              Complex.exp (-Complex.I * (Complex.arg c : ℂ)) := by
            nth_rw 1 [← hPolar]
      _ = (‖c‖ : ℂ) * (Complex.exp ((Complex.arg c : ℂ) * Complex.I) *
            Complex.exp (-Complex.I * (Complex.arg c : ℂ))) := by ring
      _ = (‖c‖ : ℂ) * Complex.exp 0 := by
            rw [← Complex.exp_add]
            ring_nf
      _ = (‖c‖ : ℂ) := by simp

@[simp]
theorem coherentPhase_mul_eq_norm (c : ℂ) : coherentPhase c * c = (‖c‖ : ℂ) := by
  rw [mul_comm, mul_coherentPhase_eq_norm]

/-- Multiplicativity of `coherentPhase` on nonzero complex numbers. -/
theorem coherentPhase_mul {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) :
    coherentPhase (a * b) = coherentPhase a * coherentPhase b := by
  apply mul_left_cancel₀ (mul_ne_zero ha hb)
  calc
    (a * b) * coherentPhase (a * b) = (‖a * b‖ : ℂ) := mul_coherentPhase_eq_norm (a * b)
    _ = (‖a‖ : ℂ) * (‖b‖ : ℂ) := by rw [norm_mul, Complex.ofReal_mul]
    _ = (a * coherentPhase a) * (b * coherentPhase b) := by
          rw [mul_coherentPhase_eq_norm a, mul_coherentPhase_eq_norm b]
    _ = (a * b) * (coherentPhase a * coherentPhase b) := by ring

@[simp]
theorem coherentPhase_of_pos {x : ℝ} (hx : 0 < x) : coherentPhase (x : ℂ) = 1 := by
  have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hx)
  apply mul_left_cancel₀ hxC
  rw [mul_coherentPhase_eq_norm, Complex.norm_of_nonneg (le_of_lt hx), mul_one]

/-- Coherent phase-shift vector at the `M` active RIS elements aligned to user 1's cascaded
channel. -/
noncomputable def coherentActiveTheta {M N : ℕ} (ch : ChannelRealization M N) : Fin M → ℂ :=
  fun m ↦ coherentPhase (ch.h1 m * ch.hBS m)

/-- Definitional evaluation of `coherentActiveTheta`. -/
theorem coherentActiveTheta_def {M N : ℕ} (ch : ChannelRealization M N) (m : Fin M) :
    coherentActiveTheta ch m = coherentPhase (ch.h1 m * ch.hBS m) :=
  rfl

/-- Coherent phase-shift vector at the `N` passive RIS elements aligned to user 2's cascaded
channel. -/
noncomputable def coherentPassiveBeta {M N : ℕ} (ch : ChannelRealization M N) : Fin N → ℂ :=
  fun n ↦ coherentPhase (ch.g2 n * ch.gBS n)

/-- Definitional evaluation of `coherentPassiveBeta`. -/
theorem coherentPassiveBeta_def {M N : ℕ} (ch : ChannelRealization M N) (n : Fin N) :
    coherentPassiveBeta ch n = coherentPhase (ch.g2 n * ch.gBS n) :=
  rfl

/-- Coherent phase alignment at active element `m` cancels the phase of `h1 m * hBS m`, yielding
the non-negative real product of channel magnitudes. -/
@[simp]
theorem coherentActive_prod_eq {M N : ℕ} (ch : ChannelRealization M N) (m : Fin M) :
    ch.h1 m * coherentActiveTheta ch m * ch.hBS m =
      ((‖ch.h1 m‖ * ‖ch.hBS m‖ : ℝ) : ℂ) := by
  rw [coherentActiveTheta_def]
  calc
    ch.h1 m * coherentPhase (ch.h1 m * ch.hBS m) * ch.hBS m
        = (ch.h1 m * ch.hBS m) * coherentPhase (ch.h1 m * ch.hBS m) := by ring
    _ = (‖ch.h1 m * ch.hBS m‖ : ℂ) := mul_coherentPhase_eq_norm _
    _ = ((‖ch.h1 m‖ * ‖ch.hBS m‖ : ℝ) : ℂ) := by rw [norm_mul, Complex.ofReal_mul]

/-- Coherent phase alignment at passive element `n` cancels the phase of `g2 n * gBS n`, yielding
the non-negative real product of channel magnitudes. -/
@[simp]
theorem coherentPassive_prod_eq {M N : ℕ} (ch : ChannelRealization M N) (n : Fin N) :
    ch.g2 n * coherentPassiveBeta ch n * ch.gBS n =
      ((‖ch.g2 n‖ * ‖ch.gBS n‖ : ℝ) : ℂ) := by
  rw [coherentPassiveBeta_def]
  calc
    ch.g2 n * coherentPhase (ch.g2 n * ch.gBS n) * ch.gBS n
        = (ch.g2 n * ch.gBS n) * coherentPhase (ch.g2 n * ch.gBS n) := by ring
    _ = (‖ch.g2 n * ch.gBS n‖ : ℂ) := mul_coherentPhase_eq_norm _
    _ = ((‖ch.g2 n‖ * ‖ch.gBS n‖ : ℝ) : ℂ) := by rw [norm_mul, Complex.ofReal_mul]

/-! ### Received Baseband Signal Models -/

/-- Cascaded complex channel sum across the `M` active RIS elements. -/
def activeCascadeSum {M : ℕ} (u theta hBS : Fin M → ℂ) : ℂ :=
  ∑ m : Fin M, u m * theta m * hBS m

/-- Definitional unfolding lemma for `activeCascadeSum`. -/
theorem activeCascadeSum_def {M : ℕ} (u theta hBS : Fin M → ℂ) :
    activeCascadeSum u theta hBS = ∑ m : Fin M, u m * theta m * hBS m :=
  rfl

/-- Cascaded complex channel sum across the `N` passive RIS elements. -/
def passiveCascadeSum {N : ℕ} (v beta gBS : Fin N → ℂ) : ℂ :=
  ∑ n : Fin N, v n * beta n * gBS n

/-- Definitional unfolding lemma for `passiveCascadeSum`. -/
theorem passiveCascadeSum_def {N : ℕ} (v beta gBS : Fin N → ℂ) :
    passiveCascadeSum v beta gBS = ∑ n : Fin N, v n * beta n * gBS n :=
  rfl

/-- Base-station received complex baseband signal in scalar summation form for active RIS phase
vector `theta`, passive RIS phase vector `beta`, and transmitted user symbols `x1, x2`. -/
noncomputable def receivedSignalScalar (sys : HybridRISSystem)
    (ch : ChannelRealization sys.M sys.N)
    (theta : Fin sys.M → ℂ) (beta : Fin sys.N → ℂ) (x1 x2 : ℂ) : ℂ :=
  (Real.sqrt sys.Pt : ℂ) *
      ((Real.sqrt sys.alpha : ℂ) * activeCascadeSum ch.h1 theta ch.hBS * x1 +
        passiveCascadeSum ch.g1 beta ch.gBS * x1) +
    (Real.sqrt sys.Pt : ℂ) *
      ((Real.sqrt sys.alpha : ℂ) * activeCascadeSum ch.h2 theta ch.hBS * x2 +
        passiveCascadeSum ch.g2 beta ch.gBS * x2) +
    (Real.sqrt sys.alpha : ℂ) * activeCascadeSum ch.z theta ch.hBS + ch.w0

/-- Definitional unfolding lemma for `receivedSignalScalar`. -/
theorem receivedSignalScalar_def (sys : HybridRISSystem)
    (ch : ChannelRealization sys.M sys.N)
    (theta : Fin sys.M → ℂ) (beta : Fin sys.N → ℂ) (x1 x2 : ℂ) :
    receivedSignalScalar sys ch theta beta x1 x2 =
      (Real.sqrt sys.Pt : ℂ) *
          ((Real.sqrt sys.alpha : ℂ) * activeCascadeSum ch.h1 theta ch.hBS * x1 +
            passiveCascadeSum ch.g1 beta ch.gBS * x1) +
        (Real.sqrt sys.Pt : ℂ) *
          ((Real.sqrt sys.alpha : ℂ) * activeCascadeSum ch.h2 theta ch.hBS * x2 +
            passiveCascadeSum ch.g2 beta ch.gBS * x2) +
        (Real.sqrt sys.alpha : ℂ) * activeCascadeSum ch.z theta ch.hBS + ch.w0 :=
  rfl

/-- Base-station received complex baseband signal in diagonal-matrix and vector dot-product form
for active RIS phase vector `theta`, passive RIS phase vector `beta`, and user symbols `x1, x2`. -/
noncomputable def receivedSignalMatrix (sys : HybridRISSystem)
    (ch : ChannelRealization sys.M sys.N)
    (theta : Fin sys.M → ℂ) (beta : Fin sys.N → ℂ) (x1 x2 : ℂ) : ℂ :=
  (Real.sqrt sys.Pt : ℂ) *
      ((Real.sqrt sys.alpha : ℂ) *
          dotProduct ch.h1 (Matrix.mulVec (Matrix.diagonal theta) ch.hBS) +
        dotProduct ch.g1 (Matrix.mulVec (Matrix.diagonal beta) ch.gBS)) * x1 +
    (Real.sqrt sys.Pt : ℂ) *
      ((Real.sqrt sys.alpha : ℂ) *
          dotProduct ch.h2 (Matrix.mulVec (Matrix.diagonal theta) ch.hBS) +
        dotProduct ch.g2 (Matrix.mulVec (Matrix.diagonal beta) ch.gBS)) * x2 +
    (Real.sqrt sys.alpha : ℂ) *
      dotProduct ch.z (Matrix.mulVec (Matrix.diagonal theta) ch.hBS) + ch.w0

/-- Definitional unfolding lemma for `receivedSignalMatrix`. -/
theorem receivedSignalMatrix_def (sys : HybridRISSystem)
    (ch : ChannelRealization sys.M sys.N)
    (theta : Fin sys.M → ℂ) (beta : Fin sys.N → ℂ) (x1 x2 : ℂ) :
    receivedSignalMatrix sys ch theta beta x1 x2 =
      (Real.sqrt sys.Pt : ℂ) *
          ((Real.sqrt sys.alpha : ℂ) *
              dotProduct ch.h1 (Matrix.mulVec (Matrix.diagonal theta) ch.hBS) +
            dotProduct ch.g1 (Matrix.mulVec (Matrix.diagonal beta) ch.gBS)) * x1 +
        (Real.sqrt sys.Pt : ℂ) *
          ((Real.sqrt sys.alpha : ℂ) *
              dotProduct ch.h2 (Matrix.mulVec (Matrix.diagonal theta) ch.hBS) +
            dotProduct ch.g2 (Matrix.mulVec (Matrix.diagonal beta) ch.gBS)) * x2 +
        (Real.sqrt sys.alpha : ℂ) *
          dotProduct ch.z (Matrix.mulVec (Matrix.diagonal theta) ch.hBS) + ch.w0 :=
  rfl

private lemma dotProduct_diagonal_mulVec {K : ℕ} (u phi v : Fin K → ℂ) :
    dotProduct u (Matrix.mulVec (Matrix.diagonal phi) v) = ∑ i : Fin K, u i * phi i * v i := by
  simp [dotProduct, Matrix.mulVec_diagonal, mul_assoc]

/-- Equivalence between the scalar summation and matrix-vector forms of the base-station received
signal. -/
theorem receivedSignalScalar_eq_matrix (sys : HybridRISSystem)
    (ch : ChannelRealization sys.M sys.N)
    (theta : Fin sys.M → ℂ) (beta : Fin sys.N → ℂ) (x1 x2 : ℂ) :
    receivedSignalScalar sys ch theta beta x1 x2 =
      receivedSignalMatrix sys ch theta beta x1 x2 := by
  rw [receivedSignalScalar_def, receivedSignalMatrix_def,
    activeCascadeSum_def, activeCascadeSum_def, activeCascadeSum_def,
    passiveCascadeSum_def, passiveCascadeSum_def]
  simp only [dotProduct_diagonal_mulVec]
  ring

/-- Under coherent phase alignment `coherentActiveTheta ch` and `coherentPassiveBeta ch`, user 1's
active cascade and user 2's passive cascade collapse to coherent sums of channel magnitude
products. -/
theorem receivedSignal_coherent (sys : HybridRISSystem)
    (ch : ChannelRealization sys.M sys.N) (x1 x2 : ℂ) :
    receivedSignalScalar sys ch (coherentActiveTheta ch) (coherentPassiveBeta ch) x1 x2 =
      (Real.sqrt sys.Pt : ℂ) *
          (((Real.sqrt sys.alpha * ∑ m : Fin sys.M, ‖ch.h1 m‖ * ‖ch.hBS m‖ : ℝ) : ℂ) +
            passiveCascadeSum ch.g1 (coherentPassiveBeta ch) ch.gBS) * x1 +
        (Real.sqrt sys.Pt : ℂ) *
          ((Real.sqrt sys.alpha : ℂ) *
              activeCascadeSum ch.h2 (coherentActiveTheta ch) ch.hBS +
            ((∑ n : Fin sys.N, ‖ch.g2 n‖ * ‖ch.gBS n‖ : ℝ) : ℂ)) * x2 +
        (Real.sqrt sys.alpha : ℂ) *
          activeCascadeSum ch.z (coherentActiveTheta ch) ch.hBS + ch.w0 := by
  rw [receivedSignalScalar_def]
  have hAct1 : activeCascadeSum ch.h1 (coherentActiveTheta ch) ch.hBS =
      ((∑ m : Fin sys.M, ‖ch.h1 m‖ * ‖ch.hBS m‖ : ℝ) : ℂ) := by
    rw [activeCascadeSum_def]
    simp only [coherentActive_prod_eq, Complex.ofReal_sum]
  have hPas2 : passiveCascadeSum ch.g2 (coherentPassiveBeta ch) ch.gBS =
      ((∑ n : Fin sys.N, ‖ch.g2 n‖ * ‖ch.gBS n‖ : ℝ) : ℂ) := by
    rw [passiveCascadeSum_def]
    simp only [coherentPassive_prod_eq, Complex.ofReal_sum]
  rw [hAct1, hPas2]
  push_cast
  ring

/-! ### User SINR Expressions and Scaling Properties -/

/-- Effective complex baseband channel gain seen by user 1 under coherent active alignment for
user 1 and coherent passive alignment for user 2. -/
noncomputable def coherentUserOneChannel (sys : HybridRISSystem)
    (ch : ChannelRealization sys.M sys.N) : ℂ :=
  ((Real.sqrt sys.alpha * ∑ m : Fin sys.M, ‖ch.h1 m‖ * ‖ch.hBS m‖ : ℝ) : ℂ) +
    passiveCascadeSum ch.g1 (coherentPassiveBeta ch) ch.gBS

/-- Definitional unfolding lemma for `coherentUserOneChannel`. -/
theorem coherentUserOneChannel_def (sys : HybridRISSystem)
    (ch : ChannelRealization sys.M sys.N) :
    coherentUserOneChannel sys ch =
      ((Real.sqrt sys.alpha * ∑ m : Fin sys.M, ‖ch.h1 m‖ * ‖ch.hBS m‖ : ℝ) : ℂ) +
        passiveCascadeSum ch.g1 (coherentPassiveBeta ch) ch.gBS :=
  rfl

/-- Effective complex baseband channel gain seen by user 2 under coherent active alignment for
user 1 and coherent passive alignment for user 2. -/
noncomputable def coherentUserTwoChannel (sys : HybridRISSystem)
    (ch : ChannelRealization sys.M sys.N) : ℂ :=
  (Real.sqrt sys.alpha : ℂ) * activeCascadeSum ch.h2 (coherentActiveTheta ch) ch.hBS +
    ((∑ n : Fin sys.N, ‖ch.g2 n‖ * ‖ch.gBS n‖ : ℝ) : ℂ)

/-- Definitional unfolding lemma for `coherentUserTwoChannel`. -/
theorem coherentUserTwoChannel_def (sys : HybridRISSystem)
    (ch : ChannelRealization sys.M sys.N) :
    coherentUserTwoChannel sys ch =
      (Real.sqrt sys.alpha : ℂ) * activeCascadeSum ch.h2 (coherentActiveTheta ch) ch.hBS +
        ((∑ n : Fin sys.N, ‖ch.g2 n‖ * ‖ch.gBS n‖ : ℝ) : ℂ) :=
  rfl

/-- Total effective noise power at the base station combining amplified active-RIS thermal noise and
base-station AWGN. -/
noncomputable def totalEffectiveNoisePower (sys : HybridRISSystem)
    (ch : ChannelRealization sys.M sys.N) : ℝ :=
  sys.sigmaZSq * sys.alpha *
      ∑ m : Fin sys.M, ‖coherentActiveTheta ch m * ch.hBS m‖ ^ 2 +
    sys.W0

/-- Definitional unfolding lemma for `totalEffectiveNoisePower`. -/
theorem totalEffectiveNoisePower_def (sys : HybridRISSystem)
    (ch : ChannelRealization sys.M sys.N) :
    totalEffectiveNoisePower sys ch =
      sys.sigmaZSq * sys.alpha *
          ∑ m : Fin sys.M, ‖coherentActiveTheta ch m * ch.hBS m‖ ^ 2 +
        sys.W0 :=
  rfl

/-- Since `coherentActiveTheta ch m` has unit modulus, `totalEffectiveNoisePower` simplifies to
`sigmaZSq * alpha * ∑ m, ‖ch.hBS m‖ ^ 2 + W0`. -/
theorem totalEffectiveNoisePower_eq (sys : HybridRISSystem)
    (ch : ChannelRealization sys.M sys.N) :
    totalEffectiveNoisePower sys ch =
      sys.sigmaZSq * sys.alpha * ∑ m : Fin sys.M, ‖ch.hBS m‖ ^ 2 + sys.W0 := by
  simp only [totalEffectiveNoisePower_def, coherentActiveTheta_def, norm_mul,
    norm_coherentPhase, one_mul]

/-- Non-negativity of `totalEffectiveNoisePower`. -/
theorem totalEffectiveNoisePower_nonneg (sys : HybridRISSystem)
    (ch : ChannelRealization sys.M sys.N) :
    0 ≤ totalEffectiveNoisePower sys ch := by
  rw [totalEffectiveNoisePower_def]
  exact add_nonneg
    (mul_nonneg (mul_nonneg sys.hSigmaZSq sys.hAlpha)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    sys.hW0

/-- Instantaneous SINR of user 1 (decoded directly while treating user 2 as interference). -/
@[irreducible]
noncomputable def sinrOne (sys : HybridRISSystem)
    (ch : ChannelRealization sys.M sys.N) : ℝ :=
  sys.Pt * ‖coherentUserOneChannel sys ch‖ ^ 2 /
    (sys.Pt * ‖coherentUserTwoChannel sys ch‖ ^ 2 + totalEffectiveNoisePower sys ch)

/-- Definitional unfolding lemma for `sinrOne`. -/
theorem sinrOne_def (sys : HybridRISSystem) (ch : ChannelRealization sys.M sys.N) :
    sinrOne sys ch =
      sys.Pt * ‖coherentUserOneChannel sys ch‖ ^ 2 /
        (sys.Pt * ‖coherentUserTwoChannel sys ch‖ ^ 2 + totalEffectiveNoisePower sys ch) := by
  unfold sinrOne; rfl

/-- Instantaneous SINR of user 2 under imperfect SIC with residual interference factor `eps`. -/
@[irreducible]
noncomputable def sinrTwoImperfectSIC (sys : HybridRISSystem)
    (ch : ChannelRealization sys.M sys.N) (eps : ℝ) : ℝ :=
  sys.Pt * ‖coherentUserTwoChannel sys ch‖ ^ 2 /
    (eps * sys.Pt * ‖coherentUserOneChannel sys ch‖ ^ 2 + totalEffectiveNoisePower sys ch)

/-- Definitional unfolding lemma for `sinrTwoImperfectSIC`. -/
theorem sinrTwoImperfectSIC_def (sys : HybridRISSystem)
    (ch : ChannelRealization sys.M sys.N) (eps : ℝ) :
    sinrTwoImperfectSIC sys ch eps =
      sys.Pt * ‖coherentUserTwoChannel sys ch‖ ^ 2 /
        (eps * sys.Pt * ‖coherentUserOneChannel sys ch‖ ^ 2 + totalEffectiveNoisePower sys ch) := by
  unfold sinrTwoImperfectSIC; rfl

/-- Instantaneous SINR of user 2 under perfect SIC (`eps = 0`). -/
@[irreducible]
noncomputable def sinrTwo (sys : HybridRISSystem)
    (ch : ChannelRealization sys.M sys.N) : ℝ :=
  sys.Pt * ‖coherentUserTwoChannel sys ch‖ ^ 2 / totalEffectiveNoisePower sys ch

/-- Definitional unfolding lemma for `sinrTwo`. -/
theorem sinrTwo_def (sys : HybridRISSystem) (ch : ChannelRealization sys.M sys.N) :
    sinrTwo sys ch =
      sys.Pt * ‖coherentUserTwoChannel sys ch‖ ^ 2 / totalEffectiveNoisePower sys ch := by
  unfold sinrTwo; rfl

/-- Perfect-SIC SINR equals `sinrTwoImperfectSIC` evaluated at `eps = 0`. -/
theorem sinrTwo_eq_imperfectSIC_zero (sys : HybridRISSystem)
    (ch : ChannelRealization sys.M sys.N) :
    sinrTwo sys ch = sinrTwoImperfectSIC sys ch 0 := by
  simp [sinrTwo_def, sinrTwoImperfectSIC_def]

@[simp]
theorem sinrTwoImperfectSIC_zero (sys : HybridRISSystem)
    (ch : ChannelRealization sys.M sys.N) :
    sinrTwoImperfectSIC sys ch 0 = sinrTwo sys ch :=
  (sinrTwo_eq_imperfectSIC_zero sys ch).symm

/-- Expanded componentwise form of user 1's SINR. -/
theorem sinrOne_eq (sys : HybridRISSystem) (ch : ChannelRealization sys.M sys.N) :
    sinrOne sys ch =
      sys.Pt *
          ‖((Real.sqrt sys.alpha * ∑ m : Fin sys.M, ‖ch.h1 m‖ * ‖ch.hBS m‖ : ℝ) : ℂ) +
            ∑ n : Fin sys.N, ch.g1 n * coherentPassiveBeta ch n * ch.gBS n‖ ^ 2 /
        (sys.Pt *
            ‖(Real.sqrt sys.alpha : ℂ) *
                (∑ m : Fin sys.M, ch.h2 m * coherentActiveTheta ch m * ch.hBS m) +
              ((∑ n : Fin sys.N, ‖ch.g2 n‖ * ‖ch.gBS n‖ : ℝ) : ℂ)‖ ^ 2 +
          (sys.sigmaZSq * sys.alpha *
              ∑ m : Fin sys.M, ‖coherentActiveTheta ch m * ch.hBS m‖ ^ 2 +
            sys.W0)) := by
  simp only [sinrOne_def, coherentUserOneChannel_def, coherentUserTwoChannel_def,
    totalEffectiveNoisePower_def, activeCascadeSum_def, passiveCascadeSum_def]

/-- Expanded componentwise form of user 2's SINR under imperfect SIC. -/
theorem sinrTwoImperfectSIC_eq (sys : HybridRISSystem)
    (ch : ChannelRealization sys.M sys.N) (eps : ℝ) :
    sinrTwoImperfectSIC sys ch eps =
      sys.Pt *
          ‖(Real.sqrt sys.alpha : ℂ) *
              (∑ m : Fin sys.M, ch.h2 m * coherentActiveTheta ch m * ch.hBS m) +
            ((∑ n : Fin sys.N, ‖ch.g2 n‖ * ‖ch.gBS n‖ : ℝ) : ℂ)‖ ^ 2 /
        (eps * sys.Pt *
            ‖((Real.sqrt sys.alpha * ∑ m : Fin sys.M, ‖ch.h1 m‖ * ‖ch.hBS m‖ : ℝ) : ℂ) +
              ∑ n : Fin sys.N, ch.g1 n * coherentPassiveBeta ch n * ch.gBS n‖ ^ 2 +
          (sys.sigmaZSq * sys.alpha *
              ∑ m : Fin sys.M, ‖coherentActiveTheta ch m * ch.hBS m‖ ^ 2 +
            sys.W0)) := by
  simp only [sinrTwoImperfectSIC_def, coherentUserOneChannel_def, coherentUserTwoChannel_def,
    totalEffectiveNoisePower_def, activeCascadeSum_def, passiveCascadeSum_def]

/-- Expanded componentwise form of user 2's SINR under perfect SIC. -/
theorem sinrTwo_eq (sys : HybridRISSystem) (ch : ChannelRealization sys.M sys.N) :
    sinrTwo sys ch =
      sys.Pt *
          ‖(Real.sqrt sys.alpha : ℂ) *
              (∑ m : Fin sys.M, ch.h2 m * coherentActiveTheta ch m * ch.hBS m) +
            ((∑ n : Fin sys.N, ‖ch.g2 n‖ * ‖ch.gBS n‖ : ℝ) : ℂ)‖ ^ 2 /
        (sys.sigmaZSq * sys.alpha *
            ∑ m : Fin sys.M, ‖coherentActiveTheta ch m * ch.hBS m‖ ^ 2 +
          sys.W0) := by
  simp only [sinrTwo_def, coherentUserTwoChannel_def, totalEffectiveNoisePower_def,
    activeCascadeSum_def]

/-- Non-negativity of user 1's SINR. -/
theorem sinrOne_nonneg (sys : HybridRISSystem) (ch : ChannelRealization sys.M sys.N) :
    0 ≤ sinrOne sys ch := by
  rw [sinrOne_def]
  exact div_nonneg (mul_nonneg sys.hPt (sq_nonneg _))
    (add_nonneg (mul_nonneg sys.hPt (sq_nonneg _)) (totalEffectiveNoisePower_nonneg sys ch))

/-- Non-negativity of user 2's SINR under imperfect SIC with `0 ≤ eps`. -/
theorem sinrTwoImperfectSIC_nonneg (sys : HybridRISSystem)
    (ch : ChannelRealization sys.M sys.N) {eps : ℝ} (heps : 0 ≤ eps) :
    0 ≤ sinrTwoImperfectSIC sys ch eps := by
  rw [sinrTwoImperfectSIC_def]
  exact div_nonneg (mul_nonneg sys.hPt (sq_nonneg _))
    (add_nonneg (mul_nonneg (mul_nonneg heps sys.hPt) (sq_nonneg _))
      (totalEffectiveNoisePower_nonneg sys ch))

/-- Non-negativity of user 2's SINR under perfect SIC. -/
theorem sinrTwo_nonneg (sys : HybridRISSystem) (ch : ChannelRealization sys.M sys.N) :
    0 ≤ sinrTwo sys ch := by
  rw [sinrTwo_eq_imperfectSIC_zero]
  exact sinrTwoImperfectSIC_nonneg sys ch (le_refl 0)

/-- User 2's SINR under imperfect SIC is strictly decreasing in the residual SIC factor `eps ≥ 0`
whenever transmit power, effective noise power, and both users' effective channels are nonzero. -/
theorem sinrTwoImperfectSIC_strictAnti (sys : HybridRISSystem)
    (ch : ChannelRealization sys.M sys.N)
    (hPt : 0 < sys.Pt)
    (hNoise : 0 < totalEffectiveNoisePower sys ch)
    (hCh1 : coherentUserOneChannel sys ch ≠ 0)
    (hCh2 : coherentUserTwoChannel sys ch ≠ 0) :
    StrictAntiOn (sinrTwoImperfectSIC sys ch) {eps : ℝ | 0 ≤ eps} := by
  intro eps₁ heps₁ eps₂ heps₂ hlt
  simp only [Set.mem_ofPred_eq] at heps₁ heps₂
  rw [sinrTwoImperfectSIC_def, sinrTwoImperfectSIC_def]
  have hNum : 0 < sys.Pt * ‖coherentUserTwoChannel sys ch‖ ^ 2 :=
    mul_pos hPt (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hCh2))
  have hInt1 : 0 < sys.Pt * ‖coherentUserOneChannel sys ch‖ ^ 2 :=
    mul_pos hPt (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hCh1))
  have hDen1 : 0 < eps₁ * sys.Pt * ‖coherentUserOneChannel sys ch‖ ^ 2 +
      totalEffectiveNoisePower sys ch :=
    add_pos_of_nonneg_of_pos (mul_nonneg (mul_nonneg heps₁ sys.hPt) (sq_nonneg _)) hNoise
  refine div_lt_div_of_pos_left hNum hDen1 ?_
  have hMul : eps₁ * (sys.Pt * ‖coherentUserOneChannel sys ch‖ ^ 2) <
      eps₂ * (sys.Pt * ‖coherentUserOneChannel sys ch‖ ^ 2) :=
    mul_lt_mul_of_pos_right hlt hInt1
  linarith

/-- Returns a copy of `sys` with common user transmit power set to `max Pt 0`. -/
def HybridRISSystem.withPt (sys : HybridRISSystem) (Pt : ℝ) : HybridRISSystem :=
  { sys with Pt := max Pt 0, hPt := le_max_right Pt 0 }

@[simp]
theorem HybridRISSystem.withPt_Pt_of_nonneg (sys : HybridRISSystem) {Pt : ℝ} (hPt : 0 ≤ Pt) :
    (sys.withPt Pt).Pt = Pt :=
  max_eq_left hPt

@[simp]
theorem sinrOne_withPt (sys : HybridRISSystem) (ch : ChannelRealization sys.M sys.N)
    (Pt : ℝ) :
    sinrOne (sys.withPt Pt) ch =
      max Pt 0 * ‖coherentUserOneChannel sys ch‖ ^ 2 /
        (max Pt 0 * ‖coherentUserTwoChannel sys ch‖ ^ 2 +
          totalEffectiveNoisePower sys ch) := by
  unfold sinrOne; rfl

/-- User 1's SINR is strictly increasing in the transmit power `Pt ≥ 0` whenever the effective
noise power and user 1's effective channel are nonzero. -/
theorem sinrOne_strictMono_Pt (sys : HybridRISSystem)
    (ch : ChannelRealization sys.M sys.N)
    (hNoise : 0 < totalEffectiveNoisePower sys ch)
    (hCh1 : coherentUserOneChannel sys ch ≠ 0) :
    StrictMonoOn (fun Pt ↦ sinrOne (sys.withPt Pt) ch) {Pt : ℝ | 0 ≤ Pt} := by
  intro Pt₁ hPt₁ Pt₂ hPt₂ hlt
  simp only [Set.mem_ofPred_eq] at hPt₁ hPt₂
  dsimp only
  rw [sinrOne_withPt, sinrOne_withPt, max_eq_left hPt₁, max_eq_left hPt₂]
  set S1 : ℝ := ‖coherentUserOneChannel sys ch‖ ^ 2
  set S2 : ℝ := ‖coherentUserTwoChannel sys ch‖ ^ 2
  set D0 : ℝ := totalEffectiveNoisePower sys ch
  have hS1 : 0 < S1 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hCh1)
  have hDen1 : 0 < Pt₁ * S2 + D0 := add_pos_of_nonneg_of_pos (mul_nonneg hPt₁ (sq_nonneg _)) hNoise
  have hDen2 : 0 < Pt₂ * S2 + D0 := add_pos_of_nonneg_of_pos (mul_nonneg hPt₂ (sq_nonneg _)) hNoise
  rw [div_lt_div_iff₀ hDen1 hDen2]
  have hDiff : 0 < (Pt₂ - Pt₁) * S1 * D0 :=
    mul_pos (mul_pos (sub_pos.mpr hlt) hS1) hNoise
  have hId : (Pt₁ * S1) * (Pt₂ * S2 + D0) + (Pt₂ - Pt₁) * S1 * D0 =
      (Pt₂ * S1) * (Pt₁ * S2 + D0) := by
    ring
  linarith

/-- High-transmit-power asymptotic ceiling of user 1's SINR: as `Pt → ∞`, `sinrOne` converges
to `‖coherentUserOneChannel sys ch‖ ^ 2 / ‖coherentUserTwoChannel sys ch‖ ^ 2` whenever user 2's
effective channel is nonzero. -/
theorem tendsto_sinrOne_atTop (sys : HybridRISSystem)
    (ch : ChannelRealization sys.M sys.N)
    (hCh2 : coherentUserTwoChannel sys ch ≠ 0) :
    Filter.Tendsto (fun Pt ↦ sinrOne (sys.withPt Pt) ch) Filter.atTop
      (nhds (‖coherentUserOneChannel sys ch‖ ^ 2 / ‖coherentUserTwoChannel sys ch‖ ^ 2)) := by
  set S1 : ℝ := ‖coherentUserOneChannel sys ch‖ ^ 2
  set S2 : ℝ := ‖coherentUserTwoChannel sys ch‖ ^ 2
  set D0 : ℝ := totalEffectiveNoisePower sys ch
  have hS2 : S2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hCh2)
  have hLim : Filter.Tendsto (fun Pt : ℝ ↦ S1 / (S2 + D0 / Pt)) Filter.atTop (nhds (S1 / S2)) := by
    have hDiv : Filter.Tendsto (fun Pt : ℝ ↦ D0 / Pt) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop Filter.tendsto_id
    have hDen : Filter.Tendsto (fun Pt : ℝ ↦ S2 + D0 / Pt) Filter.atTop (nhds (S2 + 0)) :=
      tendsto_const_nhds.add hDiv
    have hDen' : Filter.Tendsto (fun Pt : ℝ ↦ S2 + D0 / Pt) Filter.atTop (nhds S2) := by
      simpa using hDen
    exact tendsto_const_nhds.div hDen' hS2
  refine hLim.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop 0] with Pt hPt
  have hPtNe : Pt ≠ 0 := ne_of_gt hPt
  rw [sinrOne_withPt, max_eq_left (le_of_lt hPt)]
  calc
    S1 / (S2 + D0 / Pt) = (Pt * S1) / (Pt * (S2 + D0 / Pt)) :=
      (mul_div_mul_left S1 (S2 + D0 / Pt) hPtNe).symm
    _ = Pt * S1 / (Pt * S2 + D0) := by
      rw [mul_add, mul_div_cancel₀ D0 hPtNe]

/-! ### 3GPP UMi NLOS Path-Loss Model and Default System Instantiation -/

/-- 3GPP Urban Micro (UMi) non-line-of-sight (NLOS) path loss in decibels for link distance `d`
(in meters) and carrier frequency `fc` (in GHz). -/
noncomputable def pathLossUMiNLOSdB (d fc : ℝ) : ℝ :=
  36.7 * Real.logb 10 d + 22.7 + 26 * Real.logb 10 fc

/-- Definitional unfolding lemma for `pathLossUMiNLOSdB`. -/
theorem pathLossUMiNLOSdB_def (d fc : ℝ) :
    pathLossUMiNLOSdB d fc = 36.7 * Real.logb 10 d + 22.7 + 26 * Real.logb 10 fc :=
  rfl

/-- Linear large-scale path-loss factor `10 ^ (lossdB / 10)` corresponding to `lossdB` dB. -/
noncomputable def pathLossLinear (lossdB : ℝ) : ℝ :=
  (10 : ℝ) ^ (lossdB / 10)

/-- Definitional unfolding lemma for `pathLossLinear`. -/
theorem pathLossLinear_def (lossdB : ℝ) :
    pathLossLinear lossdB = (10 : ℝ) ^ (lossdB / 10) :=
  rfl

/-- Positivity of `pathLossLinear lossdB`. -/
theorem pathLossLinear_pos (lossdB : ℝ) : 0 < pathLossLinear lossdB := by
  rw [pathLossLinear_def]
  exact Real.rpow_pos_of_pos (by norm_num) _

/-- Complex Gaussian channel variance `1 / lossLinear` induced by a linear path-loss factor
`lossLinear`. -/
noncomputable def channelVarianceFromPathLoss (lossLinear : ℝ) : ℝ :=
  1 / lossLinear

/-- Definitional unfolding lemma for `channelVarianceFromPathLoss`. -/
theorem channelVarianceFromPathLoss_def (lossLinear : ℝ) :
    channelVarianceFromPathLoss lossLinear = 1 / lossLinear :=
  rfl

/-- Strict monotonicity of the 3GPP UMi NLOS path loss in dB with respect to link distance
`d > 0` for any fixed carrier frequency `fc`. -/
theorem pathLossUMiNLOSdB_strictMono_dist (fc : ℝ) :
    StrictMonoOn (fun d ↦ pathLossUMiNLOSdB d fc) {d : ℝ | 0 < d} := by
  intro d₁ hd₁ d₂ hd₂ hlt
  simp only [Set.mem_ofPred_eq] at hd₁ hd₂
  dsimp only
  rw [pathLossUMiNLOSdB_def, pathLossUMiNLOSdB_def]
  have hLog : Real.logb 10 d₁ < Real.logb 10 d₂ :=
    Real.strictMonoOn_logb (by norm_num) hd₁ hd₂ hlt
  linarith

/-- Strict monotonicity of the 3GPP UMi NLOS path loss in dB with respect to carrier frequency
`fc > 0` for any fixed link distance `d`. -/
theorem pathLossUMiNLOSdB_strictMono_freq (d : ℝ) :
    StrictMonoOn (fun fc ↦ pathLossUMiNLOSdB d fc) {fc : ℝ | 0 < fc} := by
  intro fc₁ hfc₁ fc₂ hfc₂ hlt
  simp only [Set.mem_ofPred_eq] at hfc₁ hfc₂
  dsimp only
  rw [pathLossUMiNLOSdB_def, pathLossUMiNLOSdB_def]
  have hLog : Real.logb 10 fc₁ < Real.logb 10 fc₂ :=
    Real.strictMonoOn_logb (by norm_num) hfc₁ hfc₂ hlt
  linarith

/-- Positivity of `channelVarianceFromPathLoss` for any positive linear path-loss factor. -/
theorem channelVarianceFromPathLoss_pos {lossLinear : ℝ} (hL : 0 < lossLinear) :
    0 < channelVarianceFromPathLoss lossLinear := by
  rw [channelVarianceFromPathLoss_def]
  exact one_div_pos.mpr hL

/-- Positivity of the 3GPP UMi NLOS channel variance for any distance `d` and carrier frequency
`fc`. -/
theorem channelVarianceFromPathLoss_UMiNLOS_pos (d fc : ℝ) :
    0 < channelVarianceFromPathLoss (pathLossLinear (pathLossUMiNLOSdB d fc)) :=
  channelVarianceFromPathLoss_pos (pathLossLinear_pos (pathLossUMiNLOSdB d fc))

/-- Default carrier frequency in GHz (`5` GHz). -/
def defaultCarrierFreqGHz : ℝ := 5

/-- Default user-to-RIS link distance in meters (`35.51` m, equal for both users). -/
def defaultDistUserRIS : ℝ := 35.51

/-- Default RIS-to-BS link distance in meters (`20.22` m). -/
def defaultDistRISBS : ℝ := 20.22

/-- Default direct user-to-BS distance in meters (`55.73` m, equal for both users). -/
def defaultDistUserBS : ℝ := 55.73

/-- Both user-to-RIS and RIS-to-BS channel variances under the default geometry and carrier
frequency are strictly positive. -/
theorem defaultChannelVariances_pos :
    0 < channelVarianceFromPathLoss
        (pathLossLinear (pathLossUMiNLOSdB defaultDistUserRIS defaultCarrierFreqGHz)) ∧
      0 < channelVarianceFromPathLoss
        (pathLossLinear (pathLossUMiNLOSdB defaultDistRISBS defaultCarrierFreqGHz)) :=
  ⟨channelVarianceFromPathLoss_UMiNLOS_pos _ _, channelVarianceFromPathLoss_UMiNLOS_pos _ _⟩

/-- Default hybrid RIS system instantiation (`M = 512`, `N = 512`, `alpha = 8.5`,
`Pt = 10 ^ 1.5`, `sigmaZSq = 10 ^ (-13)`, `W0 = 10 ^ (-13)`). -/
noncomputable def defaultHybridRISSystem : HybridRISSystem where
  M := 512
  N := 512
  alpha := 8.5
  Pt := (10 : ℝ) ^ (1.5 : ℝ)
  sigmaZSq := (10 : ℝ) ^ (-13 : ℝ)
  W0 := (10 : ℝ) ^ (-13 : ℝ)
  hAlpha := by norm_num
  hPt := Real.rpow_nonneg (by norm_num) _
  hSigmaZSq := Real.rpow_nonneg (by norm_num) _
  hW0 := Real.rpow_nonneg (by norm_num) _

/-- Concrete non-degenerate complex baseband channel and noise realization witness on
`defaultHybridRISSystem` with nonzero complex entries across all active, passive, and noise
components. -/
def defaultChannelWitness :
    ChannelRealization defaultHybridRISSystem.M defaultHybridRISSystem.N where
  h1 := fun _ ↦ 1 + Complex.I
  h2 := fun _ ↦ 1 + 2 * Complex.I
  hBS := fun _ ↦ 1 - Complex.I
  g1 := fun _ ↦ 1 + 2 * Complex.I
  g2 := fun _ ↦ 1 + Complex.I
  gBS := fun _ ↦ 1 - Complex.I
  z := fun _ ↦ 1 + Complex.I
  w0 := 1 - Complex.I

private lemma one_add_I_mul_one_sub_I :
    (1 + Complex.I) * (1 - Complex.I) = ((2 : ℝ) : ℂ) := by
  ring_nf
  rw [Complex.I_sq]
  norm_num

private lemma one_add_two_I_mul_one_sub_I :
    (1 + 2 * Complex.I) * (1 - Complex.I) = 3 + Complex.I := by
  ring_nf
  rw [Complex.I_sq]
  ring

private lemma defaultWitness_activeTheta (m : Fin defaultHybridRISSystem.M) :
    coherentActiveTheta defaultChannelWitness m = 1 := by
  rw [coherentActiveTheta_def]
  simp only [defaultChannelWitness, one_add_I_mul_one_sub_I]
  exact coherentPhase_of_pos (by norm_num)

private lemma defaultWitness_passiveBeta (n : Fin defaultHybridRISSystem.N) :
    coherentPassiveBeta defaultChannelWitness n = 1 := by
  rw [coherentPassiveBeta_def]
  simp only [defaultChannelWitness, one_add_I_mul_one_sub_I]
  exact coherentPhase_of_pos (by norm_num)

private lemma defaultWitness_ch1_ne_zero :
    coherentUserOneChannel defaultHybridRISSystem defaultChannelWitness ≠ 0 := by
  intro hZero
  have hRe := congrArg Complex.re hZero
  rw [coherentUserOneChannel_def, passiveCascadeSum_def] at hRe
  simp only [defaultWitness_passiveBeta, mul_one] at hRe
  simp only [defaultChannelWitness, one_add_two_I_mul_one_sub_I, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hRe
  have hRe' : Real.sqrt defaultHybridRISSystem.alpha *
      ((defaultHybridRISSystem.M : ℝ) * (‖(1 + Complex.I : ℂ)‖ * ‖(1 - Complex.I : ℂ)‖)) +
      (defaultHybridRISSystem.N : ℝ) * 3 = 0 := by
    simpa using hRe
  have hLeft : 0 ≤ Real.sqrt defaultHybridRISSystem.alpha *
      ((defaultHybridRISSystem.M : ℝ) * (‖(1 + Complex.I : ℂ)‖ * ‖(1 - Complex.I : ℂ)‖)) := by
    positivity
  have hN : (defaultHybridRISSystem.N : ℝ) = 512 := by norm_num [defaultHybridRISSystem]
  linarith

private lemma defaultWitness_ch2_ne_zero :
    coherentUserTwoChannel defaultHybridRISSystem defaultChannelWitness ≠ 0 := by
  intro hZero
  have hRe := congrArg Complex.re hZero
  rw [coherentUserTwoChannel_def, activeCascadeSum_def] at hRe
  simp only [defaultWitness_activeTheta, mul_one] at hRe
  simp only [defaultChannelWitness, one_add_two_I_mul_one_sub_I, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hRe
  have hRe' : Real.sqrt defaultHybridRISSystem.alpha *
      ((defaultHybridRISSystem.M : ℝ) * (3 : ℝ)) +
      (defaultHybridRISSystem.N : ℝ) * (‖(1 + Complex.I : ℂ)‖ * ‖(1 - Complex.I : ℂ)‖) = 0 := by
    simpa using hRe
  have hLeft : 0 ≤ Real.sqrt defaultHybridRISSystem.alpha *
      ((defaultHybridRISSystem.M : ℝ) * (3 : ℝ)) := by
    positivity
  have hN : (0 : ℝ) < defaultHybridRISSystem.N := by norm_num [defaultHybridRISSystem]
  have hNorm1 : (1 + Complex.I : ℂ) ≠ 0 := by
    intro h
    have hR := congrArg Complex.re h
    simp at hR
  have hNorm2 : (1 - Complex.I : ℂ) ≠ 0 := by
    intro h
    have hR := congrArg Complex.re h
    simp at hR
  have hRight : 0 < (defaultHybridRISSystem.N : ℝ) *
      (‖(1 + Complex.I : ℂ)‖ * ‖(1 - Complex.I : ℂ)‖) :=
    mul_pos hN (mul_pos (norm_pos_iff.mpr hNorm1) (norm_pos_iff.mpr hNorm2))
  linarith

private lemma defaultWitness_noise_pos :
    0 < totalEffectiveNoisePower defaultHybridRISSystem defaultChannelWitness := by
  rw [totalEffectiveNoisePower_def]
  have hW0 : 0 < defaultHybridRISSystem.W0 :=
    Real.rpow_pos_of_pos (by norm_num) _
  have hAct : 0 ≤ defaultHybridRISSystem.sigmaZSq * defaultHybridRISSystem.alpha *
      ∑ m : Fin defaultHybridRISSystem.M,
        ‖coherentActiveTheta defaultChannelWitness m * defaultChannelWitness.hBS m‖ ^ 2 :=
    mul_nonneg (mul_nonneg defaultHybridRISSystem.hSigmaZSq defaultHybridRISSystem.hAlpha)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  linarith

/-- User 1 achieves strictly positive SINR on `defaultHybridRISSystem` under
`defaultChannelWitness`. -/
theorem defaultChannelWitness_sinrOne_pos :
    0 < sinrOne defaultHybridRISSystem defaultChannelWitness := by
  rw [sinrOne_def]
  have hPt : 0 < defaultHybridRISSystem.Pt := Real.rpow_pos_of_pos (by norm_num) _
  have hNum : 0 < defaultHybridRISSystem.Pt *
      ‖coherentUserOneChannel defaultHybridRISSystem defaultChannelWitness‖ ^ 2 :=
    mul_pos hPt (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr defaultWitness_ch1_ne_zero))
  have hDen : 0 < defaultHybridRISSystem.Pt *
      ‖coherentUserTwoChannel defaultHybridRISSystem defaultChannelWitness‖ ^ 2 +
      totalEffectiveNoisePower defaultHybridRISSystem defaultChannelWitness :=
    add_pos_of_nonneg_of_pos (mul_nonneg defaultHybridRISSystem.hPt (sq_nonneg _))
      defaultWitness_noise_pos
  exact div_pos hNum hDen

/-- User 2 achieves strictly positive SINR under imperfect SIC (`0 ≤ eps`) on
`defaultHybridRISSystem` under `defaultChannelWitness`. -/
theorem defaultChannelWitness_sinrTwoImperfectSIC_pos {eps : ℝ} (heps : 0 ≤ eps) :
    0 < sinrTwoImperfectSIC defaultHybridRISSystem defaultChannelWitness eps := by
  rw [sinrTwoImperfectSIC_def]
  have hPt : 0 < defaultHybridRISSystem.Pt := Real.rpow_pos_of_pos (by norm_num) _
  have hNum : 0 < defaultHybridRISSystem.Pt *
      ‖coherentUserTwoChannel defaultHybridRISSystem defaultChannelWitness‖ ^ 2 :=
    mul_pos hPt (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr defaultWitness_ch2_ne_zero))
  have hDen : 0 < eps * defaultHybridRISSystem.Pt *
      ‖coherentUserOneChannel defaultHybridRISSystem defaultChannelWitness‖ ^ 2 +
      totalEffectiveNoisePower defaultHybridRISSystem defaultChannelWitness :=
    add_pos_of_nonneg_of_pos
      (mul_nonneg (mul_nonneg heps defaultHybridRISSystem.hPt) (sq_nonneg _))
      defaultWitness_noise_pos
  exact div_pos hNum hDen

/-- User 2 achieves strictly positive SINR under perfect SIC on `defaultHybridRISSystem` under
`defaultChannelWitness`. -/
theorem defaultChannelWitness_sinrTwo_pos :
    0 < sinrTwo defaultHybridRISSystem defaultChannelWitness := by
  rw [sinrTwo_eq_imperfectSIC_zero]
  exact defaultChannelWitness_sinrTwoImperfectSIC_pos (le_refl 0)

end

end Papers.arxiv_2208_03582
