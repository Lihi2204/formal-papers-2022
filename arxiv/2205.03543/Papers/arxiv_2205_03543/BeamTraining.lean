module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingyao Cui, Linglong Dai, Zhaocheng Wang,
   Shidong Zhou, Ning Ge, "Near-Field Rainbow: Wideband Beam Training for XL-MIMO",
   arXiv:2205.03543 (v1), https://arxiv.org/abs/2205.03543. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Finset.Defs
public import Papers.arxiv_2205_03543.BeamSplit
public import Papers.arxiv_2205_03543.ChannelModel
import Mathlib.Algebra.Order.Floor.Ring

/-!
# Near-Field Rainbow Wideband Beam Training Scheme and Overhead Analysis

This module formalizes the exhaustive near-field beam training baseline (Section IV-A), the
proposed near-field rainbow beam training scheme (Algorithm 1 and Section IV-B), the training
overhead reduction $T_2 = S \le T_1 = US$ (Section IV-C), and the achievable rate identity and
benchmark parameter computation (Section V-B) of Cui, Dai, Wang, Zhou, and Ge
(`arXiv:2205.03543v1`).

## Main declarations

- `maxDistanceRing`, `exhaustiveAngle`, `exhaustiveRing`, `exhaustiveOverhead`: exhaustive
  near-field codebook parameterization and training overhead $T_1 = U S$.
- `bandLowFreq`, `bandHighFreq`, `rainbowOrder`, `rainbowDelayAngle`, `rainbowBeamAngle`:
  band-edge frequencies $f_L = f_c - B/2$, $f_H = f_c + B/2$, integer rainbow order
  $p = \lceil \max\{f_L(\theta_{\max} - \theta_c), f_H(\theta_c - \theta_{\min})\}/B \rceil$,
  abnormal delay parameter $\theta' = \theta_c - 2p$, and frequency-swept focal angle
  $\theta(f) = \theta' + 2pf_c / f$.
- `rainbowOrder_pos`, `rainbowDelayAngle_lt_neg_one`, `rainbowBeamAngle_at_center`,
  `rainbowBeamAngle_strictAntiOn`, `rainbow_band_bounds_iff`, `rainbow_covers_angular_range`:
  proofs that $\theta' < -1$ is abnormal, $\theta(f_c) = \theta_c$, $\theta(f)$ is strictly
  decreasing on $(0, \infty)$, and the frequency band $[f_L, f_H]$ covers $[\theta_{\min},
  \theta_{\max}]$.
- `subcarrierFreq_mem_Ioo`: every OFDM subcarrier frequency $f_m$ ($1 \le m \le M$) lies strictly
  inside $(f_L, f_H)$.
- `mlGainCompensation_eq`: path-loss compensation identity
  $\|\hat{g}_{m,t}\|^2 = C \|f_m y_{m,t}\|^2$ with frequency-independent constant $C$.
- `rainbowOverhead`, `rainbowOverhead_le_exhaustive`, `rainbowOverhead_lt_exhaustive`:
  training overhead $T_2 = S$ and comparison with $T_1 = U S$.
- `averageAchievableRate`, `averageAchievableRate_eq`, `benchmark_rainbowOrder_eq`:
  wideband average rate identity and verification of the Section V-B benchmark parameters
  ($p = 18$, $\theta' = -36$).

## Source correspondence

- `NF_BT_single.tex`, Section IV-A, Section IV-B,
  Section IV-C, and Section V-B (line 1413 and line 1420).

## Formalization Notes

- In `mlGainCompensation_eq`, the physical wavelength $\lambda_m = c / f_m$ (`wavelength c fm`) is
  used so that $|\beta_m|^2 \propto f_m^{-2}$ and $\|\hat{g}_{m,t}\|^2 = C \|f_m y_{m,t}\|^2$;
  see `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2205_03543

/-- Maximum distance ring $\alpha_{\max} = \frac{1}{2\rho_{\min}}$ corresponding to minimum
user distance $\rho_{\min}$. -/
def maxDistanceRing (rhoMin : ℝ) : ℝ := 1 / (2 * rhoMin)

/-- Unfolding lemma for `maxDistanceRing`. -/
theorem maxDistanceRing_def (rhoMin : ℝ) : maxDistanceRing rhoMin = 1 / (2 * rhoMin) := by
  unfold maxDistanceRing
  rfl

/-- $u$-th sampled angle $\theta_u = \theta_{\min} + \frac{u}{U}(\theta_{\max} - \theta_{\min})$
in the exhaustive near-field codebook ($u \in \{0, \dots, U - 1\}$). -/
def exhaustiveAngle (thetaMin thetaMax : ℝ) (U u : ℕ) : ℝ :=
  thetaMin + ((u : ℝ) / (U : ℝ)) * (thetaMax - thetaMin)

/-- Unfolding lemma for `exhaustiveAngle`. -/
theorem exhaustiveAngle_def (thetaMin thetaMax : ℝ) (U u : ℕ) :
    exhaustiveAngle thetaMin thetaMax U u =
      thetaMin + ((u : ℝ) / (U : ℝ)) * (thetaMax - thetaMin) := by
  unfold exhaustiveAngle
  rfl

/-- $s$-th sampled distance ring $\alpha_s = \frac{s}{S}\alpha_{\max}$ in the exhaustive
near-field codebook ($s \in \{0, \dots, S - 1\}$). -/
def exhaustiveRing (alphaMax : ℝ) (S s : ℕ) : ℝ :=
  ((s : ℝ) / (S : ℝ)) * alphaMax

/-- Unfolding lemma for `exhaustiveRing`. -/
theorem exhaustiveRing_def (alphaMax : ℝ) (S s : ℕ) :
    exhaustiveRing alphaMax S s = ((s : ℝ) / (S : ℝ)) * alphaMax := by
  unfold exhaustiveRing
  rfl

/-- When $S = 1$ (so the sole index is $s = 0$), the distance ring vanishes ($\alpha_0 = 0$) and
the near-field codebook reduces to the far-field angular codebook. -/
theorem exhaustiveRing_zero_of_one (alphaMax : ℝ) : exhaustiveRing alphaMax 1 0 = 0 := by
  rw [exhaustiveRing_def]
  simp

/-- Received pilot signal $y_{m,t} = \sqrt{P_t}\mathbf{h}_m^T \mathbf{w}_m x_m + n_m$
at subcarrier $m$ and training slot $t$. -/
def receivedSignal (N : ℕ) (Pt : ℝ) (h w : ℤ → ℂ) (x n : ℂ) : ℂ :=
  ((Real.sqrt Pt : ℝ) : ℂ) * (∑ k ∈ ulaIndices N, h k * w k) * x + n

/-- Unfolding lemma for `receivedSignal`. -/
theorem receivedSignal_def (N : ℕ) (Pt : ℝ) (h w : ℤ → ℂ) (x n : ℂ) :
    receivedSignal N Pt h w x n =
      ((Real.sqrt Pt : ℝ) : ℂ) * (∑ k ∈ ulaIndices N, h k * w k) * x + n := by
  unfold receivedSignal
  rfl

/-- Training slot overhead $T_1 = U S$ of exhaustive near-field beam training. -/
def exhaustiveOverhead (U S : ℕ) : ℕ := U * S

/-- Unfolding lemma for `exhaustiveOverhead`. -/
theorem exhaustiveOverhead_def (U S : ℕ) : exhaustiveOverhead U S = U * S := by
  unfold exhaustiveOverhead
  rfl

/-- Training slot overhead $T_2 = S$ of the proposed near-field rainbow beam training scheme. -/
def rainbowOverhead (S : ℕ) : ℕ := S

/-- Unfolding lemma for `rainbowOverhead`. -/
theorem rainbowOverhead_def (S : ℕ) : rainbowOverhead S = S := by
  unfold rainbowOverhead
  rfl

/-- Rainbow training overhead $T_2 = S$ never exceeds exhaustive overhead $T_1 = U S$
whenever $U \ge 1$. -/
theorem rainbowOverhead_le_exhaustive {U S : ℕ} (hU : 1 ≤ U) :
    rainbowOverhead S ≤ exhaustiveOverhead U S := by
  rw [rainbowOverhead_def, exhaustiveOverhead_def]
  exact Nat.le_mul_of_pos_left S hU

/-- Rainbow training overhead $T_2 = S$ is strictly smaller than exhaustive overhead $T_1 = U S$
whenever $U > 1$ and $S \ge 1$. -/
theorem rainbowOverhead_lt_exhaustive {U S : ℕ} (hU : 1 < U) (hS : 1 ≤ S) :
    rainbowOverhead S < exhaustiveOverhead U S := by
  rw [rainbowOverhead_def, exhaustiveOverhead_def]
  nlinarith

/-- Lowest frequency $f_L = f_c - B / 2$ of the wideband signal. -/
def bandLowFreq (fc B : ℝ) : ℝ := fc - B / 2

/-- Unfolding lemma for `bandLowFreq`. -/
theorem bandLowFreq_def (fc B : ℝ) : bandLowFreq fc B = fc - B / 2 := by
  unfold bandLowFreq
  rfl

/-- Highest frequency $f_H = f_c + B / 2$ of the wideband signal. -/
def bandHighFreq (fc B : ℝ) : ℝ := fc + B / 2

/-- Unfolding lemma for `bandHighFreq`. -/
theorem bandHighFreq_def (fc B : ℝ) : bandHighFreq fc B = fc + B / 2 := by
  unfold bandHighFreq
  rfl

/-- Positivity of $f_L = f_c - B / 2$ when $B < 2 f_c$. -/
theorem bandLowFreq_pos {fc B : ℝ} (hB : B < 2 * fc) : 0 < bandLowFreq fc B := by
  rw [bandLowFreq_def]
  linarith

/-- Positivity of $f_H = f_c + B / 2$ when $f_c > 0$ and $B > 0$. -/
theorem bandHighFreq_pos {fc B : ℝ} (hfc : 0 < fc) (hB : 0 < B) : 0 < bandHighFreq fc B := by
  rw [bandHighFreq_def]
  linarith

/-- Integer rainbow diffraction order
$p = \left\lceil \frac{1}{B}\max\{f_L(\theta_{\max} - \theta_c), f_H(\theta_c - \theta_{\min})\}
\right\rceil$ in Algorithm 1. -/
def rainbowOrder (thetaMin thetaMax thetac fc B : ℝ) : ℤ :=
  Int.ceil
    (max (bandLowFreq fc B * (thetaMax - thetac)) (bandHighFreq fc B * (thetac - thetaMin)) / B)

/-- Unfolding lemma for `rainbowOrder`. -/
theorem rainbowOrder_def (thetaMin thetaMax thetac fc B : ℝ) :
    rainbowOrder thetaMin thetaMax thetac fc B =
      Int.ceil
        (max (bandLowFreq fc B * (thetaMax - thetac)) (bandHighFreq fc B * (thetac - thetaMin)) /
          B) := by
  unfold rainbowOrder
  rfl

/-- Abnormal angular delay parameter $\theta' = \theta_c - 2p$ computed in Step 2 of
Algorithm 1. -/
def rainbowDelayAngle (thetaMin thetaMax thetac fc B : ℝ) : ℝ :=
  thetac - 2 * (rainbowOrder thetaMin thetaMax thetac fc B : ℝ)

/-- Unfolding lemma for `rainbowDelayAngle`. -/
theorem rainbowDelayAngle_def (thetaMin thetaMax thetac fc B : ℝ) :
    rainbowDelayAngle thetaMin thetaMax thetac fc B =
      thetac - 2 * (rainbowOrder thetaMin thetaMax thetac fc B : ℝ) := by
  unfold rainbowDelayAngle
  rfl

/-- Frequency-dependent focused spatial angle $\theta(f) = \theta' + 2pf_c / f$
generated by abnormal delay parameter $\theta'$ and integer order $p$. -/
def rainbowBeamAngle (theta' : ℝ) (p : ℤ) (f fc : ℝ) : ℝ :=
  theta' + 2 * (p : ℝ) * fc / f

/-- Unfolding lemma for `rainbowBeamAngle`. -/
theorem rainbowBeamAngle_def (theta' : ℝ) (p : ℤ) (f fc : ℝ) :
    rainbowBeamAngle theta' p f fc = theta' + 2 * (p : ℝ) * fc / f := by
  unfold rainbowBeamAngle
  rfl

/-- Positivity of the rainbow diffraction order $p \ge 1$ whenever
$\theta_{\min} < \theta_c < \theta_{\max}$ and $0 < B < 2 f_c$. -/
theorem rainbowOrder_pos {thetaMin thetaMax thetac fc B : ℝ}
    (hthetaMax : thetac < thetaMax) (hB0 : 0 < B) (hB2 : B < 2 * fc) :
    1 ≤ rainbowOrder thetaMin thetaMax thetac fc B := by
  rw [rainbowOrder_def, Int.le_ceil_iff]
  simp only [Int.cast_one, sub_self]
  have hfL : 0 < bandLowFreq fc B := bandLowFreq_pos hB2
  have hterm : 0 < bandLowFreq fc B * (thetaMax - thetac) :=
    mul_pos hfL (sub_pos.mpr hthetaMax)
  exact div_pos (lt_of_lt_of_le hterm (le_max_left _ _)) hB0

/-- Verification that Algorithm 1 produces an abnormal delay parameter $\theta' < -1$
(hence $\theta' \notin [-1, 1]$) whenever $-1 \le \theta_{\min} < \theta_c < \theta_{\max} \le 1$
and $0 < B < 2 f_c$. -/
theorem rainbowDelayAngle_lt_neg_one {thetaMin thetaMax thetac fc B : ℝ}
    (hthetaMax : thetac < thetaMax) (hthetaMaxLe : thetaMax ≤ 1)
    (hB0 : 0 < B) (hB2 : B < 2 * fc) :
    rainbowDelayAngle thetaMin thetaMax thetac fc B ≤ thetac - 2 ∧
      rainbowDelayAngle thetaMin thetaMax thetac fc B < -1 := by
  have hp : (1 : ℝ) ≤ (rainbowOrder thetaMin thetaMax thetac fc B : ℝ) := by
    exact_mod_cast rainbowOrder_pos hthetaMax hB0 hB2
  rw [rainbowDelayAngle_def]
  constructor <;> linarith

/-- Alignment at the central frequency: $\theta(f_c) = \theta_c$ when $f_c \neq 0$. -/
theorem rainbowBeamAngle_at_center (thetaMin thetaMax thetac B : ℝ) {fc : ℝ} (hfc : fc ≠ 0) :
    rainbowBeamAngle (rainbowDelayAngle thetaMin thetaMax thetac fc B)
        (rainbowOrder thetaMin thetaMax thetac fc B) fc fc =
      thetac := by
  rw [rainbowBeamAngle_def, rainbowDelayAngle_def]
  field_simp [hfc]
  ring

/-- Monotonicity of the frequency-swept beam angle: for $p > 0$ and $f_c > 0$,
$f \mapsto \theta' + 2pf_c / f$ is strictly decreasing on $(0, \infty)$. -/
theorem rainbowBeamAngle_strictAntiOn (theta' : ℝ) {p : ℤ} (hp : 0 < p) {fc : ℝ} (hfc : 0 < fc) :
    StrictAntiOn (fun f ↦ rainbowBeamAngle theta' p f fc) (Set.Ioi 0) := by
  intro f1 hf1 f2 hf2 hlt
  dsimp only
  rw [rainbowBeamAngle_def, rainbowBeamAngle_def]
  have hpR : (0 : ℝ) < (p : ℝ) := Int.cast_pos.mpr hp
  have hnum : 0 < 2 * (p : ℝ) * fc := by positivity
  have hdiv : 2 * (p : ℝ) * fc / f2 < 2 * (p : ℝ) * fc / f1 :=
    div_lt_div_of_pos_left hnum hf1 hlt
  linarith

/-- Equivalence between the band-edge angular coverage inequalities
$\theta' + 2pf_c / f_H \le \theta_{\min}$ and $\theta' + 2pf_c / f_L \ge \theta_{\max}$
and the lower bound $p \ge \max\{f_L(\theta_{\max} - \theta_c), f_H(\theta_c - \theta_{\min})\}/B$
for $\theta' = \theta_c - 2p$. -/
theorem rainbow_band_bounds_iff {thetaMin thetaMax thetac fc B : ℝ}
    (hfc : 0 < fc) (hB0 : 0 < B) (hB2 : B < 2 * fc) (p : ℤ) :
    let theta' := thetac - 2 * (p : ℝ)
    (rainbowBeamAngle theta' p (bandHighFreq fc B) fc ≤ thetaMin ∧
        thetaMax ≤ rainbowBeamAngle theta' p (bandLowFreq fc B) fc) ↔
      max (bandLowFreq fc B * (thetaMax - thetac)) (bandHighFreq fc B * (thetac - thetaMin)) / B ≤
        (p : ℝ) := by
  intro theta'
  have hfL : 0 < bandLowFreq fc B := bandLowFreq_pos hB2
  have hfH : 0 < bandHighFreq fc B := bandHighFreq_pos hfc hB0
  have hfL_ne : bandLowFreq fc B ≠ 0 := hfL.ne'
  have hfH_ne : bandHighFreq fc B ≠ 0 := hfH.ne'
  have hidH :
      rainbowBeamAngle theta' p (bandHighFreq fc B) fc =
        thetac - (p : ℝ) * B / bandHighFreq fc B := by
    rw [rainbowBeamAngle_def]
    dsimp only [theta']
    rw [bandHighFreq_def]
    field_simp [hfH_ne]
    ring
  have hidL :
      rainbowBeamAngle theta' p (bandLowFreq fc B) fc =
        thetac + (p : ℝ) * B / bandLowFreq fc B := by
    rw [rainbowBeamAngle_def]
    dsimp only [theta']
    rw [bandLowFreq_def]
    field_simp [hfL_ne]
    ring
  rw [hidH, hidL, div_le_iff₀ hB0, max_le_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · have h2' : thetaMax - thetac ≤ (p : ℝ) * B / bandLowFreq fc B := by linarith
      rw [le_div_iff₀ hfL, mul_comm] at h2'
      linarith
    · have h1' : thetac - thetaMin ≤ (p : ℝ) * B / bandHighFreq fc B := by linarith
      rw [le_div_iff₀ hfH, mul_comm] at h1'
      linarith
  · rintro ⟨hL, hH⟩
    refine ⟨?_, ?_⟩
    · have h1' : thetac - thetaMin ≤ (p : ℝ) * B / bandHighFreq fc B := by
        rw [le_div_iff₀ hfH, mul_comm]
        linarith
      linarith
    · have h2' : thetaMax - thetac ≤ (p : ℝ) * B / bandLowFreq fc B := by
        rw [le_div_iff₀ hfL, mul_comm]
        linarith
      linarith

/-- Full angular coverage guarantee of Algorithm 1: across the signal band $f \in [f_L, f_H]$,
the frequency-swept focal angles $\theta(f) = \theta' + 2pf_c / f$ span
$[\theta(f_H), \theta(f_L)] \supseteq [\theta_{\min}, \theta_{\max}]$. -/
theorem rainbow_covers_angular_range {thetaMin thetaMax thetac fc B : ℝ}
    (hthetaMax : thetac < thetaMax)
    (hfc : 0 < fc) (hB0 : 0 < B) (hB2 : B < 2 * fc) :
    let p := rainbowOrder thetaMin thetaMax thetac fc B
    let theta' := rainbowDelayAngle thetaMin thetaMax thetac fc B
    let fL := bandLowFreq fc B
    let fH := bandHighFreq fc B
    rainbowBeamAngle theta' p fH fc ≤ thetaMin ∧
      thetaMax ≤ rainbowBeamAngle theta' p fL fc ∧
      Set.Icc thetaMin thetaMax ⊆
        Set.Icc (rainbowBeamAngle theta' p fH fc) (rainbowBeamAngle theta' p fL fc) ∧
      (∀ f ∈ Set.Icc fL fH,
        rainbowBeamAngle theta' p f fc ∈
          Set.Icc (rainbowBeamAngle theta' p fH fc) (rainbowBeamAngle theta' p fL fc)) := by
  intro p theta' fL fH
  have hp_pos : 0 < p :=
    lt_of_lt_of_le zero_lt_one (rainbowOrder_pos hthetaMax hB0 hB2)
  have hceil :
      max (fL * (thetaMax - thetac)) (fH * (thetac - thetaMin)) / B ≤ (p : ℝ) :=
    Int.le_ceil _
  have hbounds :
      rainbowBeamAngle theta' p fH fc ≤ thetaMin ∧
        thetaMax ≤ rainbowBeamAngle theta' p fL fc :=
    (rainbow_band_bounds_iff hfc hB0 hB2 p).mpr hceil
  have hsub :
      Set.Icc thetaMin thetaMax ⊆
        Set.Icc (rainbowBeamAngle theta' p fH fc) (rainbowBeamAngle theta' p fL fc) := by
    intro x hx
    exact ⟨le_trans hbounds.1 hx.1, le_trans hx.2 hbounds.2⟩
  have hanti := rainbowBeamAngle_strictAntiOn theta' hp_pos hfc
  have hfL_pos : fL ∈ Set.Ioi 0 := bandLowFreq_pos hB2
  have hfH_pos : fH ∈ Set.Ioi 0 := bandHighFreq_pos hfc hB0
  refine ⟨hbounds.1, hbounds.2, hsub, ?_⟩
  intro f hf
  have hf_pos : f ∈ Set.Ioi 0 := lt_of_lt_of_le hfL_pos hf.1
  exact ⟨hanti.antitoneOn hf_pos hfH_pos hf.2, hanti.antitoneOn hfL_pos hf_pos hf.1⟩

/-- Every OFDM subcarrier frequency $f_m = f_c + \frac{B}{M}\left(m - 1 - \frac{M - 1}{2}\right)$
with $1 \le m \le M$ lies strictly inside $(f_L, f_H)$ whenever $B > 0$ and $M \ge 1$. -/
theorem subcarrierFreq_mem_Ioo {fc B : ℝ} (hB : 0 < B) {M m : ℕ}
    (hm1 : 1 ≤ m) (hmM : m ≤ M) :
    bandLowFreq fc B < subcarrierFreq fc B M m ∧
      subcarrierFreq fc B M m < bandHighFreq fc B := by
  have hM : 1 ≤ M := le_trans hm1 hmM
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hM)
  have hm1R : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
  have hmMR : (m : ℝ) ≤ (M : ℝ) := by exact_mod_cast hmM
  rw [bandLowFreq_def, bandHighFreq_def, subcarrierFreq_def]
  have hlow : -(M : ℝ) < 2 * ((m : ℝ) - 1 - ((M : ℝ) - 1) / 2) := by linarith
  have hhigh : 2 * ((m : ℝ) - 1 - ((M : ℝ) - 1) / 2) < (M : ℝ) := by linarith
  have hstep1 : -(B / 2) < (B / (M : ℝ)) * ((m : ℝ) - 1 - ((M : ℝ) - 1) / 2) := by
    rw [div_mul_eq_mul_div, lt_div_iff₀ hM_pos]
    nlinarith
  have hstep2 : (B / (M : ℝ)) * ((m : ℝ) - 1 - ((M : ℝ) - 1) / 2) < B / 2 := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hM_pos]
    nlinarith
  constructor <;> linarith

/-- Path-loss compensation identity in Section IV-B: under physical wavelength
$\lambda_m = c / f_m$, the normalized received power $\frac{\|y_{m,t}\|^2}{P_t N_t |\beta_m|^2}$
equals $C \|f_m y_{m,t}\|^2$ with frequency-independent constant
$C = \frac{16\pi^2 r_0^2}{P_t N_t G_t F_0 c^2}$, and equals the true beamfocusing gain
$\|g_{m,t}\|^2$ in the noiseless regime $y_{m,t} = \sqrt{P_t N_t}\beta_m g_{m,t} x_m$ with
$\|x_m\| = 1$. -/
theorem mlGainCompensation_eq (N : ℕ) {Pt Gt F0 r0 c fm : ℝ}
    (hPt : 0 < Pt) (hGt : 0 < Gt) (hF0 : 0 < F0) (hr0 : 0 < r0) (hc : 0 < c) (hfm : 0 < fm)
    (ymt gmt xm : ℂ) (hxm : ‖xm‖ = 1)
    (hy : ymt =
      ((Real.sqrt (Pt * (ulaCount N : ℝ)) *
          freeSpacePathGain Gt F0 r0 (wavelength c fm) : ℝ) : ℂ) * gmt * xm) :
    let betam := freeSpacePathGain Gt F0 r0 (wavelength c fm)
    let C := 16 * Real.pi ^ 2 * r0 ^ 2 / (Pt * (ulaCount N : ℝ) * Gt * F0 * c ^ 2)
    ‖ymt‖ ^ 2 / (Pt * (ulaCount N : ℝ) * ‖(betam : ℂ)‖ ^ 2) =
        C * ‖(fm : ℂ) * ymt‖ ^ 2 ∧
      ‖ymt‖ ^ 2 / (Pt * (ulaCount N : ℝ) * ‖(betam : ℂ)‖ ^ 2) = ‖gmt‖ ^ 2 := by
  intro betam C
  have hNt : (0 : ℝ) < (ulaCount N : ℝ) := ulaCount_pos N
  have hbeta_val : betam = Real.sqrt (Gt * F0) * (c / (4 * Real.pi * r0 * fm)) := by
    dsimp only [betam]
    rw [freeSpacePathGain_def, wavelength_def]
    ring
  have hbeta_sq :
      ‖(betam : ℂ)‖ ^ 2 = (Gt * F0) * c ^ 2 / (16 * Real.pi ^ 2 * r0 ^ 2 * fm ^ 2) := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, hbeta_val, mul_pow,
      Real.sq_sqrt (mul_nonneg hGt.le hF0.le)]
    ring
  have hbeta_sq_ne : ‖(betam : ℂ)‖ ^ 2 ≠ 0 := by
    rw [hbeta_sq]
    positivity
  have hPt_ne : Pt ≠ 0 := hPt.ne'
  have hNt_ne : (ulaCount N : ℝ) ≠ 0 := hNt.ne'
  have hGt_ne : Gt ≠ 0 := hGt.ne'
  have hF0_ne : F0 ≠ 0 := hF0.ne'
  have hr0_ne : r0 ≠ 0 := hr0.ne'
  have hc_ne : c ≠ 0 := hc.ne'
  have hfm_ne : fm ≠ 0 := hfm.ne'
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hcomp :
      ‖ymt‖ ^ 2 / (Pt * (ulaCount N : ℝ) * ‖(betam : ℂ)‖ ^ 2) =
        C * ‖(fm : ℂ) * ymt‖ ^ 2 := by
    rw [hbeta_sq, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    dsimp only [C]
    field_simp [hPt_ne, hNt_ne, hGt_ne, hF0_ne, hr0_ne, hc_ne, hfm_ne, hpi_ne]
  have hml :
      ‖ymt‖ ^ 2 / (Pt * (ulaCount N : ℝ) * ‖(betam : ℂ)‖ ^ 2) = ‖gmt‖ ^ 2 := by
    have hbeta_ne : betam ≠ 0 := by
      intro h0
      apply hbeta_sq_ne
      simp [h0]
    rw [hy, norm_mul, norm_mul, hxm, mul_one, Complex.norm_real, Real.norm_eq_abs, mul_pow,
      sq_abs, mul_pow, Real.sq_sqrt (mul_nonneg hPt.le hNt.le), Complex.norm_real,
      Real.norm_eq_abs, sq_abs]
    dsimp only [betam] at hbeta_ne ⊢
    field_simp [hPt_ne, hNt_ne, hbeta_ne]
  exact ⟨hcomp, hml⟩

/-- Angle recovery identity in Step 9 of Algorithm 1:
$\theta' + (\theta_c - \theta') f_c / f_{\hat{m}} = \theta' + 2p f_c / f_{\hat{m}}$. -/
theorem rainbowAngleEstimate_eq (thetac fc fhatm : ℝ) (p : ℤ) :
    let theta' := thetac - 2 * (p : ℝ)
    theta' + (thetac - theta') * fc / fhatm = rainbowBeamAngle theta' p fhatm fc := by
  intro theta'
  rw [rainbowBeamAngle_def]
  have hdiff : thetac - theta' = 2 * (p : ℝ) := by
    dsimp only [theta']
    ring
  rw [hdiff]

/-- Wideband average achievable rate
$R = \frac{1}{M}\sum_{m=1}^{M} \log_2\left(1 + \frac{P_t}{\sigma^2} |\mathbf{h}_m^T
\mathbf{w}_m|^2\right)$ in Section V-B. -/
def averageAchievableRate (N M : ℕ) (Pt sigmaSq : ℝ) (h w : ℕ → ℤ → ℂ) : ℝ :=
  (1 / (M : ℝ)) *
    ∑ m ∈ Finset.Icc 1 M, Real.logb 2 (1 + (Pt / sigmaSq) * arrayGainInner N (h m) (w m) ^ 2)

/-- Unfolding lemma for `averageAchievableRate`. -/
theorem averageAchievableRate_def (N M : ℕ) (Pt sigmaSq : ℝ) (h w : ℕ → ℤ → ℂ) :
    averageAchievableRate N M Pt sigmaSq h w =
      (1 / (M : ℝ)) *
        ∑ m ∈ Finset.Icc 1 M,
          Real.logb 2 (1 + (Pt / sigmaSq) * arrayGainInner N (h m) (w m) ^ 2) := by
  unfold averageAchievableRate
  rfl

/-- Equivalent SNR form of the wideband average achievable rate using
$\mathbf{h}_m = \sqrt{N_t}\beta_m \mathbf{a}_m(\theta_0, r_0)$:
$R = \frac{1}{M}\sum_{m=1}^{M}\log_2\left(1 + \frac{P_t N_t \beta_m^2}{\sigma^2}
|\mathbf{a}_m(\theta_0, r_0)^T \mathbf{w}_m|^2\right)$. -/
theorem averageAchievableRate_eq (N M : ℕ) (Pt sigmaSq d r0 vartheta0 : ℝ)
    (betam km : ℕ → ℝ) (w : ℕ → ℤ → ℂ) :
    averageAchievableRate N M Pt sigmaSq
        (fun m n ↦ nearFieldChannelVec (betam m) (km m) d r0 vartheta0 n) w =
      (1 / (M : ℝ)) *
        ∑ m ∈ Finset.Icc 1 M,
          Real.logb 2
            (1 + (Pt * (ulaCount N : ℝ) * (betam m) ^ 2 / sigmaSq) *
              arrayGainInner N
                (fun n ↦ nearFieldResponseVec N (km m) d r0 vartheta0 n) (w m) ^ 2) := by
  rw [averageAchievableRate_def]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hgain :
      arrayGainInner N (fun n ↦ nearFieldChannelVec (betam m) (km m) d r0 vartheta0 n) (w m) =
        |Real.sqrt (ulaCount N : ℝ) * betam m| *
          arrayGainInner N (fun n ↦ nearFieldResponseVec N (km m) d r0 vartheta0 n) (w m) := by
    rw [arrayGainInner_def, arrayGainInner_def]
    have hsum :
        ∑ n ∈ ulaIndices N, nearFieldChannelVec (betam m) (km m) d r0 vartheta0 n * w m n =
          ((Real.sqrt (ulaCount N : ℝ) * betam m : ℝ) : ℂ) *
            ∑ n ∈ ulaIndices N, nearFieldResponseVec N (km m) d r0 vartheta0 n * w m n := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [nearFieldChannelVec_eq]
      ring
    rw [hsum, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  rw [hgain, mul_pow, sq_abs, mul_pow, Real.sq_sqrt (ulaCount_pos N).le]
  congr 2
  ring

/-- Concrete non-vacuity and benchmark parameter verification matching Section V-B:
for $[\theta_{\min}, \theta_{\max}] = [-\sin(\pi/3), \sin(\pi/3)]$, $\theta_c = 0$,
$f_c = 60$, and $B = 3$, Algorithm 1 yields $p = 18$ and $\theta' = -36$. -/
theorem benchmark_rainbowOrder_eq :
    rainbowOrder (-Real.sin (Real.pi / 3)) (Real.sin (Real.pi / 3)) 0 60 3 = 18 ∧
      rainbowDelayAngle (-Real.sin (Real.pi / 3)) (Real.sin (Real.pi / 3)) 0 60 3 = -36 := by
  have hp : rainbowOrder (-Real.sin (Real.pi / 3)) (Real.sin (Real.pi / 3)) 0 60 3 = 18 := by
    rw [rainbowOrder_def, bandLowFreq_def, bandHighFreq_def, Real.sin_pi_div_three, Int.ceil_eq_iff]
    norm_num
    have hmax :
        max ((117 / 2 : ℝ) * (Real.sqrt 3 / 2)) ((123 / 2 : ℝ) * (Real.sqrt 3 / 2)) =
          (123 / 2 : ℝ) * (Real.sqrt 3 / 2) := by
      apply max_eq_right
      nlinarith [Real.sqrt_nonneg 3]
    rw [hmax]
    have hsqrt_gt : (68 : ℝ) < 41 * Real.sqrt 3 := by
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]
    have hsqrt_le : 41 * Real.sqrt 3 ≤ (72 : ℝ) := by
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]
    constructor <;> linarith
  refine ⟨hp, ?_⟩
  rw [rainbowDelayAngle_def, hp]
  norm_num

end Papers.arxiv_2205_03543
