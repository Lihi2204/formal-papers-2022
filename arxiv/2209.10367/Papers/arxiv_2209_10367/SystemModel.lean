module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Guo, Dinh-Thuy Phan-Huy, Tommy
   Svensson, "Electromagnetic Field Exposure Avoidance thanks to Non-Intended User Equipment and
   RIS", arXiv:2209.10367 (v1), https://arxiv.org/abs/2209.10367. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Matrix.Diagonal

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# RIS-Assisted MIMO System Model with EMFE Constraints

Formalizes the system model, channel composition, achievable intended-user (IU) data rate,
non-intended-user (NIU) electromagnetic field exposure (EMFE) received-power constraint, and the
joint beamforming and transmit power optimization (JBPO) feasibility problem from Section II and
Equations (1)–(5), (8) of Hao Guo, Dinh-Thuy Phan-Huy, and Tommy Svensson,
*Electromagnetic Field Exposure Avoidance thanks to Non-Intended User Equipment and RIS*
(`arXiv:2209.10367v1`).

## Main declarations

- `Papers.arxiv_2209_10367.risReflectionMatrix`: diagonal passive RIS reflection matrix
  $\mathbf{\Theta} = \mathrm{diag}(e^{j\phi_1}, \dots, e^{j\phi_N})$.
- `Papers.arxiv_2209_10367.risEffectiveChannel` and
  `Papers.arxiv_2209_10367.effectiveChannel`: cascaded BS–RIS–IU channel
  $\mathbf{h}_{\mathrm{RI}}\mathbf{\Theta}\mathbf{h}_{\mathrm{BR}}$ and total BS–IU channel
  $\mathbf{h}_{\mathrm{D}} + \mathbf{h}_{\mathrm{RI}}\mathbf{\Theta}\mathbf{h}_{\mathrm{BR}}$.
- `Papers.arxiv_2209_10367.linkGain`, `Papers.arxiv_2209_10367.linkGain_effectiveChannel_eq`,
  and `Papers.arxiv_2209_10367.linkGain_add_ris_le_effectiveChannel`: directional channel power
  gain $|\mathbf{h}\mathbf{w}|^2$ and effective-channel interference expansion (`main.tex:167`,
  fn. 1).
- `Papers.arxiv_2209_10367.iuRate`, `Papers.arxiv_2209_10367.iuUpperRate`,
  `Papers.arxiv_2209_10367.iuChannelRate`, and `Papers.arxiv_2209_10367.iuChannelUpperRate`:
  scalar and channel-level achievable IU data rate (`eq_R_defi`) and multi-stream upper-bound rate
  (`eq_R_inr`), with `iuRate_le_iuUpperRate` and `iuChannelRate_le_iuChannelUpperRate`.
- `Papers.arxiv_2209_10367.niuReceivedPower`,
  `Papers.arxiv_2209_10367.niuChannelReceivedPower`, and
  `Papers.arxiv_2209_10367.maxAdmissibleDirectPower`: scalar and channel-level NIU received EMFE
  power (`eq_power_niu`) and maximum admissible direct-link transmit power under $\bar{P}$.
- `Papers.arxiv_2209_10367.IsJBPOFeasible`, `Papers.arxiv_2209_10367.exists_jbpo_feasible`,
  `Papers.arxiv_2209_10367.exists_jbpo_feasible_strict`, and
  `Papers.arxiv_2209_10367.witness_jbpo_channel_interior`: JBPO feasibility predicate (`eq_R`)
  and boundary/strict-interior non-vacuity witnesses.

## Source correspondence

- `main.tex`, Section II (`System Model`, lines 138–185, incl.
  fn. 1 at line 167), Equations (1)–(4) (`eq_R_defi`, `eq_power_niu`), Section III (`eq_R`, lines
  189–198), and Section III-B (`eq_R_inr`, lines 260–262).

## Formalization Notes

None in this module; see `README.md#formalization-notes` for discrepancies in Section III-A
(`alg_1` phase conjugation) and Section III-B (`eq_lemma1` boundary clamping).
-/

public section

namespace Papers.arxiv_2209_10367

open Complex Real

section Channels

variable {N N_T : ℕ}

/-- Diagonal passive RIS reflection matrix $\mathbf{\Theta} = \mathrm{diag}(e^{j\phi_1}, \dots,
e^{j\phi_N})$ for phase shifts $\phi : \mathrm{Fin}\,N \to \mathbb{R}$. -/
noncomputable def risReflectionMatrix (φ : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal fun n ↦ Complex.exp (Complex.I * (φ n : ℂ))

lemma risReflectionMatrix_def (φ : Fin N → ℝ) :
    risReflectionMatrix φ = Matrix.diagonal fun n ↦ Complex.exp (Complex.I * (φ n : ℂ)) := by
  rw [risReflectionMatrix]

@[simp]
lemma risReflectionMatrix_apply_same (φ : Fin N → ℝ) (n : Fin N) :
    risReflectionMatrix φ n n = Complex.exp (Complex.I * (φ n : ℂ)) := by
  simp [risReflectionMatrix]

@[simp]
lemma risReflectionMatrix_apply_ne (φ : Fin N → ℝ) {m n : Fin N} (h : m ≠ n) :
    risReflectionMatrix φ m n = 0 := by
  simp [risReflectionMatrix, h]

/-- Every diagonal reflection coefficient $e^{j\phi_n}$ has unit modulus. -/
lemma norm_risReflectionMatrix_diag (φ : Fin N → ℝ) (n : Fin N) :
    ‖risReflectionMatrix φ n n‖ = 1 := by
  rw [risReflectionMatrix_apply_same, mul_comm]
  exact Complex.norm_exp_ofReal_mul_I (φ n)

/-- Cascaded BS–RIS–IU effective channel row vector
$\mathbf{h}_{\mathrm{RI}}\mathrm{diag}(\theta)\mathbf{h}_{\mathrm{BR}} \in
\mathbb{C}^{N_{\mathrm{T}}}$ given RIS-to-IU channel $\mathbf{h}_{\mathrm{RI}}$, reflection
coefficients $\theta : \mathrm{Fin}\,N \to \mathbb{C}$, and BS-to-RIS channel matrix
$\mathbf{h}_{\mathrm{BR}}$. -/
noncomputable def risEffectiveChannel
    (h_RI : EuclideanSpace ℂ (Fin N)) (θ : Fin N → ℂ)
    (h_BR : Matrix (Fin N) (Fin N_T) ℂ) : EuclideanSpace ℂ (Fin N_T) :=
  (EuclideanSpace.equiv (𝕜 := ℂ) (ι := Fin N_T)).symm fun k ↦
    ∑ n : Fin N, h_RI.ofLp n * θ n * h_BR n k

lemma risEffectiveChannel_def
    (h_RI : EuclideanSpace ℂ (Fin N)) (θ : Fin N → ℂ)
    (h_BR : Matrix (Fin N) (Fin N_T) ℂ) :
    risEffectiveChannel h_RI θ h_BR =
      (EuclideanSpace.equiv (𝕜 := ℂ) (ι := Fin N_T)).symm fun k ↦
        ∑ n : Fin N, h_RI.ofLp n * θ n * h_BR n k := by
  rw [risEffectiveChannel]

@[simp]
lemma risEffectiveChannel_apply
    (h_RI : EuclideanSpace ℂ (Fin N)) (θ : Fin N → ℂ)
    (h_BR : Matrix (Fin N) (Fin N_T) ℂ) (k : Fin N_T) :
    (risEffectiveChannel h_RI θ h_BR).ofLp k =
      ∑ n : Fin N, h_RI.ofLp n * θ n * h_BR n k := by
  simp [risEffectiveChannel]

/-- Effective BS–IU channel $\mathbf{h} = \mathbf{h}_{\mathrm{D}} +
\mathbf{h}_{\mathrm{RI}}\mathbf{\Theta}\mathbf{h}_{\mathrm{BR}}$ combining the direct BS–IU
link and the RIS-assisted reflection path (`main.tex:161`). -/
noncomputable def effectiveChannel
    (h_D : EuclideanSpace ℂ (Fin N_T)) (h_RI : EuclideanSpace ℂ (Fin N))
    (φ : Fin N → ℝ) (h_BR : Matrix (Fin N) (Fin N_T) ℂ) : EuclideanSpace ℂ (Fin N_T) :=
  h_D + risEffectiveChannel h_RI (fun n ↦ risReflectionMatrix φ n n) h_BR

lemma effectiveChannel_def
    (h_D : EuclideanSpace ℂ (Fin N_T)) (h_RI : EuclideanSpace ℂ (Fin N))
    (φ : Fin N → ℝ) (h_BR : Matrix (Fin N) (Fin N_T) ℂ) :
    effectiveChannel h_D h_RI φ h_BR =
      h_D + risEffectiveChannel h_RI (fun n ↦ risReflectionMatrix φ n n) h_BR := by
  rw [effectiveChannel]

@[simp]
lemma effectiveChannel_apply
    (h_D : EuclideanSpace ℂ (Fin N_T)) (h_RI : EuclideanSpace ℂ (Fin N))
    (φ : Fin N → ℝ) (h_BR : Matrix (Fin N) (Fin N_T) ℂ) (k : Fin N_T) :
    (effectiveChannel h_D h_RI φ h_BR).ofLp k =
      h_D.ofLp k + ∑ n : Fin N, h_RI.ofLp n * Complex.exp (Complex.I * (φ n : ℂ)) * h_BR n k := by
  simp [effectiveChannel]

/-- Directional complex amplitude $\mathbf{h}\mathbf{w} = \sum_{k} h_k w_k$ for a row channel
$\mathbf{h}$ and column precoder $\mathbf{w}$ in $\mathbb{C}^{N_{\mathrm{T}}}$. -/
noncomputable def channelBeamAmplitude
    (h w : EuclideanSpace ℂ (Fin N_T)) : ℂ :=
  ∑ k : Fin N_T, h.ofLp k * w.ofLp k

lemma channelBeamAmplitude_def (h w : EuclideanSpace ℂ (Fin N_T)) :
    channelBeamAmplitude h w = ∑ k : Fin N_T, h.ofLp k * w.ofLp k := by
  rw [channelBeamAmplitude]

/-- Directional channel power gain $|\mathbf{h}\mathbf{w}|^2 = \|\sum_{k} h_k w_k\|^2$. -/
noncomputable def linkGain (h w : EuclideanSpace ℂ (Fin N_T)) : ℝ :=
  ‖channelBeamAmplitude h w‖ ^ 2

lemma linkGain_def (h w : EuclideanSpace ℂ (Fin N_T)) :
    linkGain h w = ‖channelBeamAmplitude h w‖ ^ 2 := by
  rw [linkGain]

lemma linkGain_nonneg (h w : EuclideanSpace ℂ (Fin N_T)) : 0 ≤ linkGain h w :=
  sq_nonneg _

/-- Bilinear factorization of the cascaded RIS beam amplitude:
$(\mathbf{h}_{\mathrm{RI}}\mathrm{diag}(\theta)\mathbf{h}_{\mathrm{BR}})\mathbf{w}_{\mathrm{R}}
= \sum_n h_{\mathrm{RI}, n} \theta_n (\mathbf{h}_{\mathrm{BR}}\mathbf{w}_{\mathrm{R}})_n$. -/
lemma channelBeamAmplitude_risEffectiveChannel
    (h_RI : EuclideanSpace ℂ (Fin N)) (θ : Fin N → ℂ)
    (h_BR : Matrix (Fin N) (Fin N_T) ℂ) (w_R : EuclideanSpace ℂ (Fin N_T)) :
    channelBeamAmplitude (risEffectiveChannel h_RI θ h_BR) w_R =
      ∑ n : Fin N, h_RI.ofLp n * θ n * (∑ k : Fin N_T, h_BR n k * w_R.ofLp k) := by
  simp only [channelBeamAmplitude, risEffectiveChannel_apply, Finset.sum_mul, mul_assoc,
    Finset.mul_sum]
  exact Finset.sum_comm

/-- Expansion of the effective BS–IU directional channel gain (`main.tex:161, 167`, fn. 1):
$|\mathbf{h}\mathbf{w}|^2 = |\mathbf{h}_{\mathrm{D}}\mathbf{w}|^2 +
|\mathbf{h}_{\mathrm{RI}}\mathbf{\Theta}\mathbf{h}_{\mathrm{BR}}\mathbf{w}|^2 +
2\,\mathrm{Re}((\mathbf{h}_{\mathrm{D}}\mathbf{w})^{*}
(\mathbf{h}_{\mathrm{RI}}\mathbf{\Theta}\mathbf{h}_{\mathrm{BR}}\mathbf{w}))$. -/
theorem linkGain_effectiveChannel_eq
    (h_D : EuclideanSpace ℂ (Fin N_T)) (h_RI : EuclideanSpace ℂ (Fin N))
    (φ : Fin N → ℝ) (h_BR : Matrix (Fin N) (Fin N_T) ℂ)
    (w : EuclideanSpace ℂ (Fin N_T)) :
    linkGain (effectiveChannel h_D h_RI φ h_BR) w =
      linkGain h_D w +
        linkGain (risEffectiveChannel h_RI (fun n ↦ risReflectionMatrix φ n n) h_BR) w +
        2 * (star (channelBeamAmplitude h_D w) *
          channelBeamAmplitude
            (risEffectiveChannel h_RI (fun n ↦ risReflectionMatrix φ n n) h_BR) w).re := by
  have hamp : channelBeamAmplitude (effectiveChannel h_D h_RI φ h_BR) w =
      channelBeamAmplitude h_D w +
        channelBeamAmplitude
          (risEffectiveChannel h_RI (fun n ↦ risReflectionMatrix φ n n) h_BR) w := by
    simp only [channelBeamAmplitude_def, effectiveChannel_def, PiLp.add_apply, add_mul,
      Finset.sum_add_distrib]
  simp only [linkGain_def, hamp, ← Complex.normSq_eq_norm_sq, Complex.normSq_add]
  have hre : (channelBeamAmplitude h_D w *
      (starRingEnd ℂ) (channelBeamAmplitude
        (risEffectiveChannel h_RI (fun n ↦ risReflectionMatrix φ n n) h_BR) w)).re =
      (star (channelBeamAmplitude h_D w) *
        channelBeamAmplitude
          (risEffectiveChannel h_RI (fun n ↦ risReflectionMatrix φ n n) h_BR) w).re := by
    simp [Complex.mul_re]
  rw [hre]

/-- Under non-negative cross-interference between the direct and RIS-reflected beam amplitudes,
the effective BS–IU link gain dominates the sum of the separate link gains (`main.tex:167`,
fn. 1). -/
theorem linkGain_add_ris_le_effectiveChannel
    {h_D : EuclideanSpace ℂ (Fin N_T)} {h_RI : EuclideanSpace ℂ (Fin N)}
    {φ : Fin N → ℝ} {h_BR : Matrix (Fin N) (Fin N_T) ℂ}
    {w : EuclideanSpace ℂ (Fin N_T)}
    (hcross : 0 ≤ (star (channelBeamAmplitude h_D w) *
      channelBeamAmplitude
        (risEffectiveChannel h_RI (fun n ↦ risReflectionMatrix φ n n) h_BR) w).re) :
    linkGain h_D w +
        linkGain (risEffectiveChannel h_RI (fun n ↦ risReflectionMatrix φ n n) h_BR) w ≤
      linkGain (effectiveChannel h_D h_RI φ h_BR) w := by
  rw [linkGain_effectiveChannel_eq]
  linarith

end Channels

section RatesAndEMFE

/-- Achievable data rate at the intended user (`eq_R_defi`, `main.tex:169`):
$R = B\log_2(1 + (P_{\mathrm{D}} g_{\mathrm{D}} + P_{\mathrm{R}} g_{\mathrm{R}}) / (B N_0))$,
where $B$ is bandwidth, $N_0$ is noise power spectral density, $P_{\mathrm{D}}, P_{\mathrm{R}}$
are direct and RIS link powers, and $g_{\mathrm{D}}, g_{\mathrm{R}}$ are directional gains. -/
noncomputable def iuRate (B N₀ P_D P_R g_D g_R : ℝ) : ℝ :=
  B * Real.logb 2 (1 + (P_D * g_D + P_R * g_R) / (B * N₀))

lemma iuRate_def (B N₀ P_D P_R g_D g_R : ℝ) :
    iuRate B N₀ P_D P_R g_D g_R =
      B * Real.logb 2 (1 + (P_D * g_D + P_R * g_R) / (B * N₀)) := by
  rw [iuRate]

/-- Multi-stream upper-bound rate (`eq_R_inr`, `main.tex:261`):
$R_{\mathrm{upper}} = B(\log_2(1 + P_{\mathrm{D}} g_{\mathrm{D}} / (B N_0)) +
\log_2(1 + P_{\mathrm{R}} g_{\mathrm{R}} / (B N_0)))$. -/
noncomputable def iuUpperRate (B N₀ P_D P_R g_D g_R : ℝ) : ℝ :=
  B * (Real.logb 2 (1 + P_D * g_D / (B * N₀)) + Real.logb 2 (1 + P_R * g_R / (B * N₀)))

lemma iuUpperRate_def (B N₀ P_D P_R g_D g_R : ℝ) :
    iuUpperRate B N₀ P_D P_R g_D g_R =
      B * (Real.logb 2 (1 + P_D * g_D / (B * N₀)) + Real.logb 2 (1 + P_R * g_R / (B * N₀))) := by
  rw [iuUpperRate]

/-- Non-negativity of the achievable IU rate for non-negative signal powers and gains. -/
lemma iuRate_nonneg {B N₀ P_D P_R g_D g_R : ℝ}
    (hB : 0 ≤ B) (hN₀ : 0 ≤ N₀) (hPD : 0 ≤ P_D) (hPR : 0 ≤ P_R)
    (hgD : 0 ≤ g_D) (hgR : 0 ≤ g_R) :
    0 ≤ iuRate B N₀ P_D P_R g_D g_R := by
  unfold iuRate
  refine mul_nonneg hB (Real.logb_nonneg (by norm_num) ?_)
  have hnum : 0 ≤ P_D * g_D + P_R * g_R := by positivity
  have hden : 0 ≤ B * N₀ := by positivity
  linarith [div_nonneg hnum hden]

/-- For non-negative link SNRs, the joint single-stream rate `iuRate` is bounded above by the
multi-stream rate `iuUpperRate` (`main.tex:259-262`), since $\log_2(1 + x + y) \le
\log_2((1 + x)(1 + y)) = \log_2(1 + x) + \log_2(1 + y)$ for $x, y \ge 0$. -/
theorem iuRate_le_iuUpperRate {B N₀ P_D P_R g_D g_R : ℝ}
    (hB : 0 < B) (hN₀ : 0 < N₀) (hPD : 0 ≤ P_D) (hPR : 0 ≤ P_R)
    (hgD : 0 ≤ g_D) (hgR : 0 ≤ g_R) :
    iuRate B N₀ P_D P_R g_D g_R ≤ iuUpperRate B N₀ P_D P_R g_D g_R := by
  unfold iuRate iuUpperRate
  refine mul_le_mul_of_nonneg_left ?_ hB.le
  set x := P_D * g_D / (B * N₀)
  set y := P_R * g_R / (B * N₀)
  have hx : 0 ≤ x := by positivity
  have hy : 0 ≤ y := by positivity
  have h1x : 0 < 1 + x := by linarith
  have h1y : 0 < 1 + y := by linarith
  have hsum : 1 + (P_D * g_D + P_R * g_R) / (B * N₀) = 1 + x + y := by
    simp only [x, y]
    ring
  rw [hsum, ← Real.logb_mul h1x.ne' h1y.ne']
  refine Real.logb_le_logb_of_le (by norm_num) (by linarith) ?_
  nlinarith

/-- Received electromagnetic field exposure (EMFE) power at the non-intended user (`eq_power_niu`,
`main.tex:182`):
$P_{\mathrm{N, Rx}} = (4\pi / \lambda) P_{\mathrm{N, Tx}} g_{\mathrm{N}}$,
where $\lambda$ is the carrier wavelength, $P_{\mathrm{N, Tx}}$ is the direct-link transmit power,
and $g_{\mathrm{N}} = |\mathbf{h}_{\mathrm{N}}\mathbf{w}_{\mathrm{N}}|^2$ is the BS–NIU gain. -/
noncomputable def niuReceivedPower (wavelength P_N_Tx g_N : ℝ) : ℝ :=
  (4 * Real.pi / wavelength) * P_N_Tx * g_N

lemma niuReceivedPower_def (wavelength P_N_Tx g_N : ℝ) :
    niuReceivedPower wavelength P_N_Tx g_N =
      (4 * Real.pi / wavelength) * P_N_Tx * g_N := by
  rw [niuReceivedPower]

/-- Maximum admissible direct-link transmit power $P_{\mathrm{N, Tx}}^{\max} =
\frac{\bar{P}\lambda}{4\pi g_{\mathrm{N}}}$ meeting the NIU EMFE threshold $\bar{P}$
(`eq_power_niu`). -/
noncomputable def maxAdmissibleDirectPower (wavelength P_bar g_N : ℝ) : ℝ :=
  P_bar * wavelength / (4 * Real.pi * g_N)

lemma maxAdmissibleDirectPower_def (wavelength P_bar g_N : ℝ) :
    maxAdmissibleDirectPower wavelength P_bar g_N =
      P_bar * wavelength / (4 * Real.pi * g_N) := by
  rw [maxAdmissibleDirectPower]

/-- Equivalence between the NIU EMFE threshold constraint $P_{\mathrm{N, Rx}} \le \bar{P}$ and
the transmit power cap $P_{\mathrm{N, Tx}} \le P_{\mathrm{N, Tx}}^{\max}$ for $\lambda > 0$ and
$g_{\mathrm{N}} > 0$. -/
theorem niuReceivedPower_le_iff
    {wavelength P_N_Tx P_bar g_N : ℝ} (hlam : 0 < wavelength) (hgN : 0 < g_N) :
    niuReceivedPower wavelength P_N_Tx g_N ≤ P_bar ↔
      P_N_Tx ≤ maxAdmissibleDirectPower wavelength P_bar g_N := by
  unfold niuReceivedPower maxAdmissibleDirectPower
  have hpi : 0 < 4 * Real.pi := by positivity
  have hden : 0 < 4 * Real.pi * g_N := mul_pos hpi hgN
  rw [le_div_iff₀ hden]
  constructor
  · intro h
    have h1 : (4 * Real.pi / wavelength) * P_N_Tx * g_N * wavelength ≤ P_bar * wavelength :=
      mul_le_mul_of_nonneg_right h hlam.le
    have h2 : (4 * Real.pi / wavelength) * P_N_Tx * g_N * wavelength =
        P_N_Tx * (4 * Real.pi * g_N) := by
      field_simp [hlam.ne']
    linarith
  · intro h
    have h1 : (4 * Real.pi / wavelength) * P_N_Tx * g_N =
        P_N_Tx * (4 * Real.pi * g_N) / wavelength := by
      field_simp [hlam.ne']
    rw [h1, div_le_iff₀ hlam]
    exact h

/-- Feasibility predicate for the Joint Beamforming and Transmit Power Optimization (JBPO)
problem (`eq_R`, `main.tex:189-198`):
- NIU EMFE power constraint $P_{\mathrm{N, Rx}} \le \bar{P}$,
- Power budget $0 \le P_{\mathrm{D}} \le P$, $0 \le P_{\mathrm{R}} \le P$,
  $P_{\mathrm{D}} + P_{\mathrm{R}} = P$,
- Unit-norm active precoders $\|\mathbf{w}_{\mathrm{D}}\| = 1$ and
  $\|\mathbf{w}_{\mathrm{R}}\| = 1$,
- Phase-shift range $\phi_n \in [0, 2\pi]$ for all $n \in \mathrm{Fin}\,N$. -/
structure IsJBPOFeasible {N N_T : ℕ}
    (P P_bar wavelength g_N : ℝ)
    (P_D P_R : ℝ)
    (w_D w_R : EuclideanSpace ℂ (Fin N_T))
    (φ : Fin N → ℝ) : Prop where
  emfe_le : niuReceivedPower wavelength P_D g_N ≤ P_bar
  pD_nonneg : 0 ≤ P_D
  pD_le_P : P_D ≤ P
  pR_nonneg : 0 ≤ P_R
  pR_le_P : P_R ≤ P
  power_sum : P_D + P_R = P
  norm_wD : ‖w_D‖ = 1
  norm_wR : ‖w_R‖ = 1
  phase_mem_Icc : ∀ n : Fin N, φ n ∈ Set.Icc 0 (2 * Real.pi)

/-- Intended-domain non-vacuity witness for `IsJBPOFeasible`: whenever $N_{\mathrm{T}} \ge 1$,
$P \ge 0$, and $\bar{P} \ge 0$, allocating all power to the RIS-assisted link
($P_{\mathrm{D}} = 0$, $P_{\mathrm{R}} = P$) with canonical unit basis precoders and zero RIS
phases satisfies all constraints of (`eq_R`). -/
theorem exists_jbpo_feasible {N N_T : ℕ} [NeZero N_T]
    {P P_bar wavelength g_N : ℝ} (hP : 0 ≤ P) (hPbar : 0 ≤ P_bar) :
    ∃ (P_D P_R : ℝ) (w_D w_R : EuclideanSpace ℂ (Fin N_T)) (φ : Fin N → ℝ),
      IsJBPOFeasible P P_bar wavelength g_N P_D P_R w_D w_R φ := by
  let e₀ : EuclideanSpace ℂ (Fin N_T) := EuclideanSpace.single (0 : Fin N_T) (1 : ℂ)
  have he₀ : ‖e₀‖ = 1 := by
    simp [e₀]
  refine ⟨0, P, e₀, e₀, fun _ ↦ 0, ?_⟩
  exact
    { emfe_le := by
        simpa [niuReceivedPower] using hPbar
      pD_nonneg := le_rfl
      pD_le_P := hP
      pR_nonneg := hP
      pR_le_P := le_rfl
      power_sum := zero_add P
      norm_wD := he₀
      norm_wR := he₀
      phase_mem_Icc := fun _ ↦ ⟨le_rfl, by positivity⟩ }

/-- Achievable IU data rate evaluated directly on the BS–IU and BS–RIS–IU channel vectors and
beamformers (`eq_R_defi`, `main.tex:169`). -/
noncomputable def iuChannelRate {N N_T : ℕ} (B N₀ P_D P_R : ℝ)
    (h_D : EuclideanSpace ℂ (Fin N_T)) (h_RI : EuclideanSpace ℂ (Fin N))
    (φ : Fin N → ℝ) (h_BR : Matrix (Fin N) (Fin N_T) ℂ)
    (w_D w_R : EuclideanSpace ℂ (Fin N_T)) : ℝ :=
  iuRate B N₀ P_D P_R (linkGain h_D w_D)
    (linkGain (risEffectiveChannel h_RI (fun n ↦ risReflectionMatrix φ n n) h_BR) w_R)

lemma iuChannelRate_def {N N_T : ℕ} (B N₀ P_D P_R : ℝ)
    (h_D : EuclideanSpace ℂ (Fin N_T)) (h_RI : EuclideanSpace ℂ (Fin N))
    (φ : Fin N → ℝ) (h_BR : Matrix (Fin N) (Fin N_T) ℂ)
    (w_D w_R : EuclideanSpace ℂ (Fin N_T)) :
    iuChannelRate B N₀ P_D P_R h_D h_RI φ h_BR w_D w_R =
      iuRate B N₀ P_D P_R (linkGain h_D w_D)
        (linkGain (risEffectiveChannel h_RI (fun n ↦ risReflectionMatrix φ n n) h_BR) w_R) := by
  rw [iuChannelRate]

/-- Multi-stream upper-bound IU rate evaluated directly on channel vectors and beamformers
(`eq_R_inr`, `main.tex:261`). -/
noncomputable def iuChannelUpperRate {N N_T : ℕ} (B N₀ P_D P_R : ℝ)
    (h_D : EuclideanSpace ℂ (Fin N_T)) (h_RI : EuclideanSpace ℂ (Fin N))
    (φ : Fin N → ℝ) (h_BR : Matrix (Fin N) (Fin N_T) ℂ)
    (w_D w_R : EuclideanSpace ℂ (Fin N_T)) : ℝ :=
  iuUpperRate B N₀ P_D P_R (linkGain h_D w_D)
    (linkGain (risEffectiveChannel h_RI (fun n ↦ risReflectionMatrix φ n n) h_BR) w_R)

lemma iuChannelUpperRate_def {N N_T : ℕ} (B N₀ P_D P_R : ℝ)
    (h_D : EuclideanSpace ℂ (Fin N_T)) (h_RI : EuclideanSpace ℂ (Fin N))
    (φ : Fin N → ℝ) (h_BR : Matrix (Fin N) (Fin N_T) ℂ)
    (w_D w_R : EuclideanSpace ℂ (Fin N_T)) :
    iuChannelUpperRate B N₀ P_D P_R h_D h_RI φ h_BR w_D w_R =
      iuUpperRate B N₀ P_D P_R (linkGain h_D w_D)
        (linkGain (risEffectiveChannel h_RI (fun n ↦ risReflectionMatrix φ n n) h_BR) w_R) := by
  rw [iuChannelUpperRate]

/-- Channel-level upper-rate bound: `iuChannelRate ≤ iuChannelUpperRate` (`main.tex:259-262`). -/
theorem iuChannelRate_le_iuChannelUpperRate {N N_T : ℕ} {B N₀ P_D P_R : ℝ}
    {h_D : EuclideanSpace ℂ (Fin N_T)} {h_RI : EuclideanSpace ℂ (Fin N)}
    {φ : Fin N → ℝ} {h_BR : Matrix (Fin N) (Fin N_T) ℂ}
    {w_D w_R : EuclideanSpace ℂ (Fin N_T)}
    (hB : 0 < B) (hN₀ : 0 < N₀) (hPD : 0 ≤ P_D) (hPR : 0 ≤ P_R) :
    iuChannelRate B N₀ P_D P_R h_D h_RI φ h_BR w_D w_R ≤
      iuChannelUpperRate B N₀ P_D P_R h_D h_RI φ h_BR w_D w_R := by
  rw [iuChannelRate_def, iuChannelUpperRate_def]
  exact iuRate_le_iuUpperRate hB hN₀ hPD hPR (linkGain_nonneg _ _) (linkGain_nonneg _ _)

/-- NIU received EMFE power evaluated directly on the BS–NIU channel vector
$\mathbf{h}_{\mathrm{N}}$ and precoder $\mathbf{w}_{\mathrm{N}}$ (`eq_power_niu`,
`main.tex:182`). -/
noncomputable def niuChannelReceivedPower {N_T : ℕ} (wavelength P_N_Tx : ℝ)
    (h_N w_N : EuclideanSpace ℂ (Fin N_T)) : ℝ :=
  niuReceivedPower wavelength P_N_Tx (linkGain h_N w_N)

lemma niuChannelReceivedPower_def {N_T : ℕ} (wavelength P_N_Tx : ℝ)
    (h_N w_N : EuclideanSpace ℂ (Fin N_T)) :
    niuChannelReceivedPower wavelength P_N_Tx h_N w_N =
      niuReceivedPower wavelength P_N_Tx (linkGain h_N w_N) := by
  rw [niuChannelReceivedPower]

/-- Strict interior non-vacuity witness for `IsJBPOFeasible`: whenever $N_{\mathrm{T}} \ge 1$ and
$P, \bar{P}, \lambda, g_{\mathrm{N}} > 0$, choosing $P_{\mathrm{D}} = \min(P/2, P_{\mathrm{N,
Tx}}^{\max}) > 0$ and $P_{\mathrm{R}} = P - P_{\mathrm{D}} > 0$ yields a strictly interior JBPO
feasible tuple with positive direct-link power, positive RIS-link power, and strictly positive NIU
EMFE received power. -/
theorem exists_jbpo_feasible_strict {N N_T : ℕ} [NeZero N_T]
    {P P_bar wavelength g_N : ℝ}
    (hP : 0 < P) (hPbar : 0 < P_bar) (hlam : 0 < wavelength) (hgN : 0 < g_N) :
    ∃ (P_D P_R : ℝ) (w_D w_R : EuclideanSpace ℂ (Fin N_T)) (φ : Fin N → ℝ),
      IsJBPOFeasible P P_bar wavelength g_N P_D P_R w_D w_R φ ∧
        0 < P_D ∧ 0 < P_R ∧ 0 < niuReceivedPower wavelength P_D g_N := by
  let P_D : ℝ := min (P / 2) (maxAdmissibleDirectPower wavelength P_bar g_N)
  let P_R : ℝ := P - P_D
  let e₀ : EuclideanSpace ℂ (Fin N_T) := EuclideanSpace.single (0 : Fin N_T) (1 : ℂ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hmax : 0 < maxAdmissibleDirectPower wavelength P_bar g_N := by
    rw [maxAdmissibleDirectPower_def]
    positivity
  have hPD_pos : 0 < P_D := lt_min (by linarith) hmax
  have hPD_le_half : P_D ≤ P / 2 := min_le_left _ _
  have hPD_le_max : P_D ≤ maxAdmissibleDirectPower wavelength P_bar g_N := min_le_right _ _
  have hPR_pos : 0 < P_R := by dsimp [P_R]; linarith
  have hemfe : niuReceivedPower wavelength P_D g_N ≤ P_bar :=
    (niuReceivedPower_le_iff hlam hgN).mpr hPD_le_max
  have hemfe_pos : 0 < niuReceivedPower wavelength P_D g_N := by
    rw [niuReceivedPower_def]
    positivity
  refine ⟨P_D, P_R, e₀, e₀, fun _ ↦ Real.pi, ?_, hPD_pos, hPR_pos, hemfe_pos⟩
  exact
    { emfe_le := hemfe
      pD_nonneg := hPD_pos.le
      pD_le_P := by linarith
      pR_nonneg := hPR_pos.le
      pR_le_P := by dsimp [P_R]; linarith
      power_sum := by dsimp [P_R]; ring
      norm_wD := he₀
      norm_wR := he₀
      phase_mem_Icc := fun _ ↦ ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩ }

/-- Concrete $N = 2, N_{\mathrm{T}} = 2$ non-degenerate interior witness for `IsJBPOFeasible`,
`niuChannelReceivedPower`, and `iuChannelRate` with nonzero channel vectors/matrix, unit-norm
precoders, non-constant RIS phase shifts, strictly positive direct/RIS powers, strictly positive
EMFE below threshold $\bar{P} = 1$, and strictly positive IU achievable rate. -/
theorem witness_jbpo_channel_interior :
    ∃ (h_D : EuclideanSpace ℂ (Fin 2)) (h_RI : EuclideanSpace ℂ (Fin 2))
      (h_BR : Matrix (Fin 2) (Fin 2) ℂ) (h_N : EuclideanSpace ℂ (Fin 2))
      (P_D P_R : ℝ) (w_D w_R : EuclideanSpace ℂ (Fin 2)) (φ : Fin 2 → ℝ),
      h_D ≠ 0 ∧ h_RI ≠ 0 ∧ h_BR ≠ 0 ∧ h_N ≠ 0 ∧
      ‖w_D‖ = 1 ∧ ‖w_R‖ = 1 ∧ φ 0 ≠ φ 1 ∧
      0 < linkGain h_N w_D ∧
      IsJBPOFeasible 2 1 1 (linkGain h_N w_D) P_D P_R w_D w_R φ ∧
      0 < P_D ∧ 0 < P_R ∧
      0 < niuChannelReceivedPower 1 P_D h_N w_D ∧
      niuChannelReceivedPower 1 P_D h_N w_D ≤ 1 ∧
      0 < iuChannelRate 1 1 P_D P_R h_D h_RI φ h_BR w_D w_R := by
  let h_D : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
  let h_RI : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
  let h_BR : Matrix (Fin 2) (Fin 2) ℂ := 1
  let h_N : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1
  let w_D : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
  let w_R : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
  let φ : Fin 2 → ℝ := fun i ↦ if i = 0 then Real.pi / 2 else Real.pi
  let P_D : ℝ := 1 / (8 * Real.pi)
  let P_R : ℝ := 2 - P_D
  have hhD : h_D ≠ 0 := by
    intro h
    have := congr_arg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v.ofLp 0) h
    simp [h_D] at this
  have hhRI : h_RI ≠ 0 := by
    intro h
    have := congr_arg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v.ofLp 1) h
    simp [h_RI] at this
  have hhBR : h_BR ≠ 0 := one_ne_zero
  have hhN : h_N ≠ 0 := by
    intro h
    have := congr_arg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v.ofLp 0) h
    simp [h_N] at this
  have hwD : ‖w_D‖ = 1 := by simp [w_D]
  have hwR : ‖w_R‖ = 1 := by simp [w_R]
  have hφ_ne : φ 0 ≠ φ 1 := by
    simp only [φ, ↓reduceIte, Fin.isValue, one_ne_zero]
    linarith [Real.pi_pos]
  have hφ_mem : ∀ n : Fin 2, φ n ∈ Set.Icc 0 (2 * Real.pi) := by
    intro n
    dsimp [φ]
    split_ifs <;> constructor <;> linarith [Real.pi_pos]
  have hgN_eq : linkGain h_N w_D = 1 := by
    have hamp : channelBeamAmplitude h_N w_D = 1 := by
      simp [channelBeamAmplitude_def, h_N, w_D]
    rw [linkGain_def, hamp, norm_one, one_pow]
  have hgD_eq : linkGain h_D w_D = 1 := by
    have hamp : channelBeamAmplitude h_D w_D = 1 := by
      simp [channelBeamAmplitude_def, h_D, w_D]
    rw [linkGain_def, hamp, norm_one, one_pow]
  have hgR_eq :
      linkGain (risEffectiveChannel h_RI (fun n ↦ risReflectionMatrix φ n n) h_BR) w_R = 1 := by
    have hamp :
        channelBeamAmplitude
            (risEffectiveChannel h_RI (fun n ↦ risReflectionMatrix φ n n) h_BR) w_R =
          risReflectionMatrix φ 1 1 := by
      simp [channelBeamAmplitude_risEffectiveChannel, h_RI, h_BR, w_R]
    rw [linkGain_def, hamp, norm_risReflectionMatrix_diag, one_pow]
  have hPD_pos : (0 : ℝ) < P_D := by positivity
  have hPD_le_one : P_D ≤ 1 := by
    dsimp [P_D]
    rw [div_le_one (by positivity)]
    linarith [Real.two_le_pi]
  have hPR_pos : (0 : ℝ) < P_R := by dsimp [P_R]; linarith
  have hniu_eq : niuChannelReceivedPower 1 P_D h_N w_D = 1 / 2 := by
    rw [niuChannelReceivedPower_def, niuReceivedPower_def, hgN_eq]
    dsimp [P_D]
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    calc (4 * Real.pi / 1) * (1 / (8 * Real.pi)) * 1
        = (4 / 8) * (Real.pi / Real.pi) := by ring
      _ = 1 / 2 := by rw [div_self hpi]; norm_num
  have hniu_pos : 0 < niuChannelReceivedPower 1 P_D h_N w_D := by
    rw [hniu_eq]
    norm_num
  have hniu_le : niuChannelReceivedPower 1 P_D h_N w_D ≤ 1 := by
    rw [hniu_eq]
    norm_num
  have hfeasible : IsJBPOFeasible 2 1 1 (linkGain h_N w_D) P_D P_R w_D w_R φ :=
    { emfe_le := by simpa [niuChannelReceivedPower_def] using hniu_le
      pD_nonneg := hPD_pos.le
      pD_le_P := by linarith
      pR_nonneg := hPR_pos.le
      pR_le_P := by dsimp [P_R]; linarith
      power_sum := by dsimp [P_R]; ring
      norm_wD := hwD
      norm_wR := hwR
      phase_mem_Icc := hφ_mem }
  have hrate_pos : 0 < iuChannelRate 1 1 P_D P_R h_D h_RI φ h_BR w_D w_R := by
    rw [iuChannelRate_def, iuRate_def, hgD_eq, hgR_eq]
    have harg : 1 + (P_D * 1 + P_R * 1) / (1 * 1) = 3 := by
      dsimp [P_R]
      ring
    rw [one_mul, harg]
    exact Real.logb_pos (by norm_num) (by norm_num)
  exact ⟨h_D, h_RI, h_BR, h_N, P_D, P_R, w_D, w_R, φ, hhD, hhRI, hhBR, hhN, hwD, hwR, hφ_ne,
    by rw [hgN_eq]; exact zero_lt_one, hfeasible, hPD_pos, hPR_pos, hniu_pos, hniu_le, hrate_pos⟩

end RatesAndEMFE

end Papers.arxiv_2209_10367

end
