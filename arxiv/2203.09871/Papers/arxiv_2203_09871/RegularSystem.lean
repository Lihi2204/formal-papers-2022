module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lassi Paunonen, Jukka-Pekka Humaloja, "On
   Robust Regulation of PDEs: from Abstract Methods to PDE Controllers", arXiv:2203.09871 (v1),
   https://arxiv.org/abs/2203.09871v1, DOI: https://doi.org/10.1109/CDC51059.2022.9993119.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Semigroups.Generator.ComplexLinear
public import TauCeti.Analysis.Semigroups.Resolvent.Complex
public import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Basic

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Regular Linear Systems and the Robust Output Regulation Problem

Foundational definitions and properties for Section 2 of Paunonen and Humaloja (2022),
*On Robust Regulation of PDEs: from Abstract Methods to PDE Controllers* (`arXiv:2203.09871v1`):
- Sinusoidal reference and disturbance signals (`\eqref{eq:yrefwdist}`) over ordered frequencies
  $0 = \omega_0 < \omega_1 < \dots < \omega_q$.
- Locally square-integrable trajectories (`MemL2Loc`), exponentially weighted $L^2$ integrability
  (`MemExpWeightedL2`), and exponential stability of complex-linear $C_0$-semigroups.
- Admissible control operators (`AdmissibleControlOperator`) and regular linear systems
  `(A, B, C, D)` and `(A, [B, B_d], C, [D, D_d])` (`\eqref{eq:plant}`) on complex Hilbert spaces,
  built on `TauCeti.Semigroups.StronglyContinuousSemigroup` and `LinearPMap`, together with
  input-to-state maps, weak solutions (`\eqref{eq:plantweaksol}`), the $\Lambda$-extension
  $C_\Lambda$, and transfer functions $P(\lambda)$.
- Stabilizability by bounded state feedback $K_0 \in \mathcal{L}(X, U)$ and bounded output
  injection $L \in \mathcal{L}(Y, X)$ (`Assumption 2.1`, `\label{ass:StabAss}` and `Remark 2.2`),
  stabilized transfer functions $P_K(\lambda)$ and $P_{KI}(\lambda)$, and the transmission-zero
  assumption (`Assumption 2.3`).
- The Robust Output Regulation Problem (`The Robust Output Regulation Problem`).

## Main declarations

- `ExosystemFrequencies`, `sinusoidalSignal`, `MemL2Loc`, `MemExpWeightedL2`,
  `IsExponentiallyStable`.
- `AdmissibleControlOperator`, `RegularLinearSystem`, `RegularLinearSystem.generator`,
  `RegularLinearSystem.transferFun`, `RegularLinearSystem.IsMildTrajectory`.
- `PlantWithDisturbance`, `PlantWithDisturbance.IsPlantTrajectory`.
- `FeedbackStabilizable`, `FeedbackStabilizable.transferFunPK`,
  `FeedbackStabilizable.transferFunPKI`, `FeedbackStabilizable.transferFunPKI_smul_sub`.
- `NoTransmissionZeros`, `AbstractController`, `ClosedLoopRegulationSystem`, `SolvesRORP`.

## Source correspondence

Compiled source `PauHumCDC22-arXiv-ver2.tex` (`arXiv:2203.09871v1`):
- Section 2.1 (`\eqref{eq:yrefwdist}`, `\begin{RORP}`): `ExosystemFrequencies`,
  `sinusoidalSignal`, `MemExpWeightedL2`, `SolvesRORP`.
- Section 2.2 (`\label{sec:plant}`, `\eqref{eq:plant}`, `\eqref{eq:plantweaksol}`):
  `AdmissibleControlOperator`, `RegularLinearSystem`, `PlantWithDisturbance`.
- Assumption 2.1 and Remark 2.2: `FeedbackStabilizable`.
- Assumption 2.3: `NoTransmissionZeros`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped InnerProductSpace NNReal Topology

namespace Papers.arxiv_2203_09871

/-! ### 1. Exosystem Frequencies, Sinusoidal Signals, and Function Spaces -/

/-- Ordered exosystem frequencies $0 = \omega_0 < \omega_1 < \dots < \omega_q$
(`\eqref{eq:yrefwdist}`). -/
structure ExosystemFrequencies (q : ℕ) where
  /-- Frequency values $\omega_0, \dots, \omega_q \in \mathbb{R}$. -/
  freq : Fin (q + 1) → ℝ
  /-- The zeroth frequency is $\omega_0 = 0$. -/
  freq_zero : freq 0 = 0
  /-- Frequencies are strictly increasing: $\omega_0 < \omega_1 < \dots < \omega_q$. -/
  strictMono : StrictMono freq

namespace ExosystemFrequencies

variable {q : ℕ} (ω : ExosystemFrequencies q)

/-- Every positive-index frequency $\omega_k$ ($k \ge 1$) is strictly positive. -/
theorem freq_pos_of_ne_zero {k : Fin (q + 1)} (hk : k ≠ 0) : 0 < ω.freq k := by
  have hk0 : (0 : Fin (q + 1)) < k := Fin.pos_of_ne_zero hk
  simpa [ω.freq_zero] using ω.strictMono hk0

/-- Distinct frequencies are unequal. -/
theorem freq_ne_of_ne {j k : Fin (q + 1)} (hjk : j ≠ k) : ω.freq j ≠ ω.freq k :=
  ω.strictMono.injective.ne hjk

/-- Distinct frequencies cannot sum to zero since all frequencies are nonnegative. -/
theorem freq_add_freq_ne_zero {j k : Fin (q + 1)} (hjk : j ≠ k) : ω.freq j + ω.freq k ≠ 0 := by
  by_cases hj : j = 0
  · subst hj
    have hk : 0 < ω.freq k := ω.freq_pos_of_ne_zero hjk.symm
    linarith [ω.freq_zero]
  · have hjpos : 0 < ω.freq j := ω.freq_pos_of_ne_zero hj
    have hknonneg : 0 ≤ ω.freq k := by
      rcases eq_or_ne k 0 with rfl | hk
      · simp [ω.freq_zero]
      · exact (ω.freq_pos_of_ne_zero hk).le
    linarith

end ExosystemFrequencies

/-- Sinusoidal signal $\sum_{k=0}^q c_k \cos(\omega_k t + \theta_k)$ (`\eqref{eq:yrefwdist}`). -/
def sinusoidalSignal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {q : ℕ}
    (ω : ExosystemFrequencies q) (amp : Fin (q + 1) → E) (phase : Fin (q + 1) → ℝ)
    (t : ℝ) : E :=
  ∑ k : Fin (q + 1), (Real.cos (ω.freq k * t + phase k) : ℂ) • amp k

theorem sinusoidalSignal_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {q : ℕ}
    (ω : ExosystemFrequencies q) (amp : Fin (q + 1) → E) (phase : Fin (q + 1) → ℝ)
    (t : ℝ) :
    sinusoidalSignal ω amp phase t =
      ∑ k : Fin (q + 1), (Real.cos (ω.freq k * t + phase k) : ℂ) • amp k :=
  rfl

@[simp]
theorem sinusoidalSignal_zero_amp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {q : ℕ}
    (ω : ExosystemFrequencies q) (phase : Fin (q + 1) → ℝ) (t : ℝ) :
    sinusoidalSignal ω (fun _ ↦ (0 : E)) phase t = 0 := by
  simp [sinusoidalSignal]

/-- Sinusoidal signals are continuous on $\mathbb{R}$. -/
theorem continuous_sinusoidalSignal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {q : ℕ}
    (ω : ExosystemFrequencies q) (amp : Fin (q + 1) → E) (phase : Fin (q + 1) → ℝ) :
    Continuous (sinusoidalSignal ω amp phase) := by
  unfold sinusoidalSignal
  have hterm : ∀ k : Fin (q + 1),
      Continuous (fun t : ℝ ↦ (Real.cos (ω.freq k * t + phase k) : ℂ) • amp k) := fun k ↦
    (Complex.continuous_ofReal.comp
      (Real.continuous_cos.comp ((continuous_const.mul continuous_id).add continuous_const))).smul
      continuous_const
  classical
  refine Finset.induction_on (Finset.univ : Finset (Fin (q + 1))) ?_ ?_
  · simpa only [Finset.sum_empty] using continuous_const
  · intro k s hks ih
    have heq : (fun t : ℝ ↦ ∑ j ∈ insert k s, (Real.cos (ω.freq j * t + phase j) : ℂ) • amp j) =
        (fun t : ℝ ↦ (Real.cos (ω.freq k * t + phase k) : ℂ) • amp k) +
          (fun t : ℝ ↦ ∑ j ∈ s, (Real.cos (ω.freq j * t + phase j) : ℂ) • amp j) :=
      funext fun t ↦ Finset.sum_insert hks
    rw [heq]
    exact (hterm k).add ih

/-- Euler decomposition of a cosine wave into complex exponentials $e^{\pm i \omega_k t}$. -/
theorem real_cos_smul_eq_half_exp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (ω₀ t θ : ℝ) (v : E) :
    (Real.cos (ω₀ * t + θ) : ℂ) • v =
      Complex.exp ((ω₀ : ℂ) * Complex.I * (t : ℂ)) •
          (((1 / 2 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) • v) +
        Complex.exp (-((ω₀ : ℂ) * Complex.I * (t : ℂ))) •
          (((1 / 2 : ℂ) * Complex.exp (-((θ : ℂ) * Complex.I))) • v) := by
  have hcos : (Real.cos (ω₀ * t + θ) : ℂ) =
      (1 / 2 : ℂ) * (Complex.exp (((ω₀ * t + θ : ℝ) : ℂ) * Complex.I) +
        Complex.exp (-(((ω₀ * t + θ : ℝ) : ℂ) * Complex.I))) := by
    simp only [Complex.ofReal_cos, Complex.cos]
    ring_nf
  have hexp1 : Complex.exp (((ω₀ * t + θ : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((ω₀ : ℂ) * Complex.I * (t : ℂ)) * Complex.exp ((θ : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hexp2 : Complex.exp (-(((ω₀ * t + θ : ℝ) : ℂ) * Complex.I)) =
      Complex.exp (-((ω₀ : ℂ) * Complex.I * (t : ℂ))) *
        Complex.exp (-((θ : ℂ) * Complex.I)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hcos, hexp1, hexp2]
  module

/-- Locally square-integrable functions $L^2_{\mathrm{loc}}(0, \infty; E)$. -/
def MemL2Loc {E : Type*} [NormedAddCommGroup E] (f : ℝ → E) : Prop :=
  AEStronglyMeasurable f (volume.restrict (Ioi 0)) ∧
    ∀ T : ℝ, 0 < T → IntegrableOn (fun t ↦ ‖f t‖ ^ 2) (Ioc 0 T) volume

theorem memL2Loc_iff {E : Type*} [NormedAddCommGroup E] (f : ℝ → E) :
    MemL2Loc f ↔ AEStronglyMeasurable f (volume.restrict (Ioi 0)) ∧
      ∀ T : ℝ, 0 < T → IntegrableOn (fun t ↦ ‖f t‖ ^ 2) (Ioc 0 T) volume :=
  Iff.rfl

/-- Continuous functions on $[0, \infty)$ belong to $L^2_{\mathrm{loc}}(0, \infty; E)$. -/
theorem MemL2Loc.of_continuousOn {E : Type*} [NormedAddCommGroup E] {f : ℝ → E}
    (hf : ContinuousOn f (Ici 0)) : MemL2Loc f := by
  refine ⟨(hf.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi, fun T _ ↦ ?_⟩
  have hcont : ContinuousOn (fun t ↦ ‖f t‖ ^ 2) (Icc 0 T) :=
    (hf.mono Icc_subset_Ici_self).norm.pow 2
  exact (hcont.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self

theorem MemL2Loc.zero {E : Type*} [NormedAddCommGroup E] : MemL2Loc (fun _ : ℝ ↦ (0 : E)) :=
  MemL2Loc.of_continuousOn continuousOn_const

theorem MemL2Loc.congr_ae {E : Type*} [NormedAddCommGroup E] {f g : ℝ → E}
    (hf : MemL2Loc f) (hfg : f =ᵐ[volume.restrict (Ioi 0)] g) : MemL2Loc g := by
  refine ⟨hf.1.congr hfg, fun T hT ↦ (hf.2 T hT).congr_fun_ae ?_⟩
  filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self hfg] with t ht
  rw [ht]

theorem MemL2Loc.add {E : Type*} [NormedAddCommGroup E] {f g : ℝ → E}
    (hf : MemL2Loc f) (hg : MemL2Loc g) : MemL2Loc (fun t ↦ f t + g t) := by
  refine ⟨hf.1.add hg.1, fun T hT ↦ ?_⟩
  have hdom : IntegrableOn (fun t ↦ 2 * (‖f t‖ ^ 2 + ‖g t‖ ^ 2)) (Ioc 0 T) volume :=
    ((hf.2 T hT).add (hg.2 T hT)).const_mul 2
  refine hdom.mono' (((hf.1.add hg.1).norm.pow 2).mono_set Ioc_subset_Ioi_self) ?_
  filter_upwards with t
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have htri := norm_add_le (f t) (g t)
  nlinarith [norm_nonneg (f t + g t), norm_nonneg (f t), norm_nonneg (g t),
    sq_nonneg (‖f t‖ - ‖g t‖)]

theorem MemL2Loc.neg {E : Type*} [NormedAddCommGroup E] {f : ℝ → E}
    (hf : MemL2Loc f) : MemL2Loc (fun t ↦ -f t) :=
  ⟨hf.1.neg, fun T hT ↦ by simpa only [norm_neg] using hf.2 T hT⟩

theorem MemL2Loc.sub {E : Type*} [NormedAddCommGroup E] {f g : ℝ → E}
    (hf : MemL2Loc f) (hg : MemL2Loc g) : MemL2Loc (fun t ↦ f t - g t) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem MemL2Loc.const_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (c : ℂ) {f : ℝ → E} (hf : MemL2Loc f) : MemL2Loc (fun t ↦ c • f t) := by
  refine ⟨hf.1.const_smul c, fun T hT ↦ ?_⟩
  change Integrable (fun t ↦ ‖c • f t‖ ^ 2) (volume.restrict (Ioc 0 T))
  simpa only [norm_smul, mul_pow] using (hf.2 T hT).const_mul (‖c‖ ^ 2)

theorem MemL2Loc.comp_clm {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (L : E →L[ℂ] F) {f : ℝ → E}
    (hf : MemL2Loc f) : MemL2Loc (fun t ↦ L (f t)) := by
  refine ⟨L.continuous.comp_aestronglyMeasurable hf.1, fun T hT ↦ ?_⟩
  refine ((hf.2 T hT).const_mul (‖L‖ ^ 2)).mono'
    (((L.continuous.comp_aestronglyMeasurable hf.1).norm.pow 2).mono_set Ioc_subset_Ioi_self) ?_
  filter_upwards with t
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hop := L.le_opNorm (f t)
  nlinarith [norm_nonneg (L (f t)), norm_nonneg L, norm_nonneg (f t)]

/-- Every $L^2_{\mathrm{loc}}(0, \infty; E)$ function is Bochner integrable on $(0, T]$ for all
$T \ge 0$. -/
theorem MemL2Loc.integrableOn {E : Type*} [NormedAddCommGroup E] {f : ℝ → E}
    (hf : MemL2Loc f) {T : ℝ} (hT : 0 ≤ T) : IntegrableOn f (Ioc 0 T) volume := by
  rcases hT.eq_or_lt with rfl | hTpos
  · simp
  · have hdom : IntegrableOn (fun t ↦ 1 + ‖f t‖ ^ 2) (Ioc 0 T) volume :=
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)).add (hf.2 T hTpos)
    refine hdom.mono' (hf.1.mono_set Ioc_subset_Ioi_self) ?_
    filter_upwards with t
    nlinarith [sq_nonneg (‖f t‖ - 1)]

/-- Every $L^2_{\mathrm{loc}}(0, \infty; E)$ function has integrable squared norm on $(0, T]$ for
all $T \ge 0$. -/
theorem MemL2Loc.integrableOn_norm_sq {E : Type*} [NormedAddCommGroup E] {f : ℝ → E}
    (hf : MemL2Loc f) {T : ℝ} (hT : 0 ≤ T) :
    IntegrableOn (fun t ↦ ‖f t‖ ^ 2) (Ioc 0 T) volume := by
  rcases hT.eq_or_lt with rfl | hTpos
  · simp
  · exact hf.2 T hTpos

/-- Time-shifting an $L^2_{\mathrm{loc}}(0, \infty; E)$ function forward by $\tau \ge 0$ preserves
$L^2_{\mathrm{loc}}(0, \infty; E)$. -/
theorem MemL2Loc.shift {E : Type*} [NormedAddCommGroup E] {f : ℝ → E}
    (hf : MemL2Loc f) {τ : ℝ} (hτ : 0 ≤ τ) : MemL2Loc (fun t ↦ f (t + τ)) := by
  have hint_shift : ∀ {T : ℝ}, 0 < T → IntegrableOn (fun t ↦ f (t + τ)) (Ioc 0 T) volume := by
    intro T hT
    have hbig : IntervalIntegrable f volume 0 (T + τ) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mpr
        (hf.integrableOn (by linarith))
    have hsub : IntervalIntegrable f volume τ (T + τ) := by
      refine hbig.mono_set ?_
      rw [uIcc_of_le (by linarith : τ ≤ T + τ), uIcc_of_le (by linarith : (0 : ℝ) ≤ T + τ)]
      exact Icc_subset_Icc hτ le_rfl
    have hsh : IntervalIntegrable (fun t ↦ f (t + τ)) volume 0 T := by
      simpa only [sub_self, add_sub_cancel_right] using hsub.comp_add_right τ
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mp hsh
  have haesm : AEStronglyMeasurable (fun t ↦ f (t + τ)) (volume.restrict (Ioi 0)) := by
    have hu : Ioi (0 : ℝ) = ⋃ n : ℕ, Ioc (0 : ℝ) ((n : ℝ) + 1) := by
      ext t
      simp only [mem_Ioi, mem_iUnion, mem_Ioc]
      exact ⟨fun ht ↦ ⟨⌊t⌋₊, ht, (Nat.lt_floor_add_one t).le⟩, fun ⟨_, ht, _⟩ ↦ ht⟩
    rw [hu]
    exact aestronglyMeasurable_iUnion_iff.mpr fun n ↦
      (hint_shift (by positivity : (0 : ℝ) < (n : ℝ) + 1)).aestronglyMeasurable
  refine ⟨haesm, fun T hT ↦ ?_⟩
  have hbig : IntervalIntegrable (fun t ↦ ‖f t‖ ^ 2) volume 0 (T + τ) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mpr (hf.2 (T + τ) (by linarith))
  have hsub : IntervalIntegrable (fun t ↦ ‖f t‖ ^ 2) volume τ (T + τ) := by
    refine hbig.mono_set ?_
    rw [uIcc_of_le (by linarith : τ ≤ T + τ), uIcc_of_le (by linarith : (0 : ℝ) ≤ T + τ)]
    exact Icc_subset_Icc hτ le_rfl
  have hsh : IntervalIntegrable (fun t ↦ ‖f (t + τ)‖ ^ 2) volume 0 T := by
    simpa only [sub_self, add_sub_cancel_right] using hsub.comp_add_right τ
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mp hsh

/-- Exponentially weighted $L^2$-integrability
$\int_0^\infty e^{2\alpha t} \|f(t)\|^2 dt < \infty$. -/
def MemExpWeightedL2 {E : Type*} [NormedAddCommGroup E] (α : ℝ) (f : ℝ → E) : Prop :=
  IntegrableOn (fun t ↦ Real.exp (2 * α * t) * ‖f t‖ ^ 2) (Ioi 0) volume

theorem memExpWeightedL2_iff {E : Type*} [NormedAddCommGroup E] (α : ℝ) (f : ℝ → E) :
    MemExpWeightedL2 α f ↔
      IntegrableOn (fun t ↦ Real.exp (2 * α * t) * ‖f t‖ ^ 2) (Ioi 0) volume :=
  Iff.rfl

theorem MemExpWeightedL2.congr_ae {E : Type*} [NormedAddCommGroup E] {α : ℝ} {f g : ℝ → E}
    (hf : MemExpWeightedL2 α f) (hfg : f =ᵐ[volume.restrict (Ioi 0)] g) :
    MemExpWeightedL2 α g := by
  refine hf.congr_fun_ae ?_
  filter_upwards [hfg] with t ht
  rw [ht]

/-! ### 2. Exponential Stability of $C_0$-Semigroups -/

/-- A $C_0$-semigroup $T(t)$ is exponentially stable if $\|T(t)\| \le M e^{\omega t}$ for some
$M \ge 1$ and $\omega < 0$. -/
def IsExponentiallyStable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (T : TauCeti.Semigroups.StronglyContinuousSemigroup X) : Prop :=
  ∃ M ω : ℝ, 1 ≤ M ∧ ω < 0 ∧ T.HasGrowthBound ω M

theorem isExponentiallyStable_iff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (T : TauCeti.Semigroups.StronglyContinuousSemigroup X) :
    IsExponentiallyStable T ↔ ∃ M ω : ℝ, 1 ≤ M ∧ ω < 0 ∧ T.HasGrowthBound ω M :=
  Iff.rfl

/-- Every point in the closed right half-plane $\mathrm{Re} \lambda \ge 0$ lies in the
resolvent set of the complex generator of an exponentially stable $C_0$-semigroup. -/
theorem IsExponentiallyStable.mem_resolventSet_complexGenerator {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    {T : TauCeti.Semigroups.StronglyContinuousSemigroup X} (hT : T.IsComplexLinear)
    (hstab : IsExponentiallyStable T) {lambda : ℂ} (hlambda : 0 ≤ lambda.re) :
    lambda ∈ LinearPMap.resolventSet (T.complexGenerator hT) := by
  obtain ⟨M, ω, _, hω, hb⟩ := hstab
  exact T.mem_resolventSet_complexGenerator hT hb (lt_of_lt_of_le hω hlambda)

/-- In particular, the entire imaginary axis $i\mathbb{R}$ lies in $\rho(A)$ for an exponentially
stable complex generator $A$. -/
theorem IsExponentiallyStable.imaginary_mem_resolventSet {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    {T : TauCeti.Semigroups.StronglyContinuousSemigroup X} (hT : T.IsComplexLinear)
    (hstab : IsExponentiallyStable T) (ω₀ : ℝ) :
    (ω₀ : ℂ) * Complex.I ∈ LinearPMap.resolventSet (T.complexGenerator hT) := by
  apply hstab.mem_resolventSet_complexGenerator hT
  simp

/-! ### 3. Admissible Control Operators and Regular Linear Systems on Complex Hilbert Spaces -/

/-- Admissible input-to-state and input-output channel $(B, D)$ for a complex-linear $C_0$-semigroup
$T(t)$ with observation $\Lambda$-extension $C_\Lambda : D(C_\Lambda) \subset X \to Y$
(Tucsnak–Weiss 2009, Def. 4.2.1, Prop. 4.2.5, Rem. 4.2.6; Weiss 1994, Sec. 2). -/
structure AdmissibleControlOperator {X : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    (semigroup : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    (isComplexLinear : semigroup.IsComplexLinear)
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    (obsLambda : X →ₗ.[ℂ] Y)
    (U : Type*) [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U] where
  /-- Adjoint control operator $B^* : D(A^*) \to U$. -/
  controlAdj : (semigroup.complexGenerator isComplexLinear).adjoint.domain →ₗ[ℂ] U
  /-- Feedthrough operator $D \in \mathcal{L}(U, Y)$. -/
  feedthrough : U →L[ℂ] Y
  /-- Input-to-state map $\Phi_t u = \int_0^t T_{-1}(t-s) B u(s) \, ds \in X$. -/
  inputMap : ℝ → (ℝ → U) → X
  /-- $\Phi_t u = 0$ for $t \le 0$. -/
  inputMap_nonpos : ∀ {t : ℝ} (u : ℝ → U), t ≤ 0 → inputMap t u = 0
  /-- Causality: $\Phi_t u$ depends only on the a.e. restriction of $u$ to $(0, t]$. -/
  inputMap_congr : ∀ {t : ℝ} {u1 u2 : ℝ → U}, 0 ≤ t →
    (∀ᵐ s ∂(volume.restrict (Ioc 0 t)), u1 s = u2 s) → inputMap t u1 = inputMap t u2
  /-- Additivity of $\Phi_t$ on $L^2_{\mathrm{loc}}(0, \infty; U)$. -/
  inputMap_add : ∀ (t : ℝ) {u1 u2 : ℝ → U}, MemL2Loc u1 → MemL2Loc u2 →
    inputMap t (fun s ↦ u1 s + u2 s) = inputMap t u1 + inputMap t u2
  /-- Complex homogeneity of $\Phi_t$ on $L^2_{\mathrm{loc}}(0, \infty; U)$. -/
  inputMap_smul : ∀ (t : ℝ) (c : ℂ) {u : ℝ → U}, MemL2Loc u →
    inputMap t (fun s ↦ c • u s) = c • inputMap t u
  /-- Semigroup composition / cocycle law $\Phi_{s+t} u = T(s) \Phi_t u + \Phi_s(u(\cdot + t))$. -/
  inputMap_cocycle : ∀ {s t : ℝ} {u : ℝ → U}, 0 ≤ s → 0 ≤ t → MemL2Loc u →
    inputMap (s + t) u = semigroup.realOperator s (inputMap t u) + inputMap s (fun r ↦ u (r + t))
  /-- Unit-interval $L^2$-admissibility bound $\|\Phi_t u\|_X^2 \le C_{\mathrm{in}}^2
  \int_0^t \|u(s)\|_U^2 \, ds$ for $0 \le t \le 1$. -/
  inputMap_bound_unit : ∃ C_in : ℝ, 0 ≤ C_in ∧ ∀ {t : ℝ} {u : ℝ → U},
    0 ≤ t → t ≤ 1 → MemL2Loc u →
    ‖inputMap t u‖ ^ 2 ≤ C_in ^ 2 * ∫ s in Ioc 0 t, ‖u s‖ ^ 2
  /-- Weak integral identity against $D(A^*)$ (`\eqref{eq:plantweaksol}`,
  Tucsnak–Weiss 2009, Rem. 4.2.6). -/
  inputMap_weak : ∀ {u : ℝ → U}, MemL2Loc u →
    ∀ (t : ℝ) (phi : (semigroup.complexGenerator isComplexLinear).adjoint.domain), 0 ≤ t →
      ⟪inputMap t u, (phi : X)⟫_ℂ =
        ∫ s in Ioc 0 t,
          (⟪inputMap s u, (semigroup.complexGenerator isComplexLinear).adjoint phi⟫_ℂ +
            ⟪u s, controlAdj phi⟫_ℂ)
  /-- Input-output $L^2_{\mathrm{loc}}$ regularity and unit-interval $L^2$ gain bound. -/
  traj_obs_l2 : ∃ C_io : ℝ, 0 ≤ C_io ∧ ∀ {u : ℝ → U}, MemL2Loc u →
    ∃ y : ℝ → Y, MemL2Loc y ∧
      (∀ᵐ t ∂(volume.restrict (Ioi 0)), ∃ hx : inputMap t u ∈ obsLambda.domain,
        y t = obsLambda ⟨inputMap t u, hx⟩ + feedthrough (u t)) ∧
      ∫ t in Ioc 0 1, ‖y t‖ ^ 2 ≤ C_io ^ 2 * ∫ t in Ioc 0 1, ‖u t‖ ^ 2

namespace AdmissibleControlOperator

variable {X U Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
  {semigroup : TauCeti.Semigroups.StronglyContinuousSemigroup X}
  {isComplexLinear : semigroup.IsComplexLinear}
  {obsLambda : X →ₗ.[ℂ] Y}
  (ch : AdmissibleControlOperator semigroup isComplexLinear obsLambda U)

@[simp]
theorem inputMap_zero_time (u : ℝ → U) : ch.inputMap 0 u = 0 :=
  ch.inputMap_nonpos u le_rfl

theorem inputMap_zero_fun (t : ℝ) : ch.inputMap t (fun _ ↦ 0) = 0 := by
  simpa only [zero_smul] using ch.inputMap_smul t 0 MemL2Loc.zero

theorem inputMap_sub (t : ℝ) {u1 u2 : ℝ → U} (hu1 : MemL2Loc u1) (hu2 : MemL2Loc u2) :
    ch.inputMap t (fun s ↦ u1 s - u2 s) = ch.inputMap t u1 - ch.inputMap t u2 := by
  have hneg : ch.inputMap t (fun s ↦ -u2 s) = -ch.inputMap t u2 := by
    simpa only [neg_one_smul] using ch.inputMap_smul t (-1) hu2
  have hadd := ch.inputMap_add t hu1 hu2.neg
  simpa only [sub_eq_add_neg, hneg] using hadd

/-- Continuity of $t \mapsto \Phi_t u$ on $[0, \infty)$ for every $u \in L^2_{\mathrm{loc}}$
(Tucsnak–Weiss 2009, Prop. 4.2.4), derived from the cocycle law and unit-interval $L^2$ bound. -/
theorem inputMap_continuousOn {u : ℝ → U} (hu : MemL2Loc u) :
    ContinuousOn (fun t ↦ ch.inputMap t u) (Ici 0) := by
  obtain ⟨C_in, hC_nn, hbound⟩ := ch.inputMap_bound_unit
  intro t0 ht0
  have hint_big : IntervalIntegrable (fun s ↦ ‖u s‖ ^ 2) volume 0 (t0 + 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith [Set.mem_Ici.mp ht0])).mpr
      (hu.2 (t0 + 1) (by linarith [Set.mem_Ici.mp ht0]))
  have hprim_cont : ContinuousOn (fun t ↦ ∫ s in (0 : ℝ)..t, ‖u s‖ ^ 2) (Icc 0 (t0 + 1)) := by
    simpa only [uIcc_of_le (by linarith [Set.mem_Ici.mp ht0] : (0 : ℝ) ≤ t0 + 1)] using
      intervalIntegral.continuousOn_primitive_interval' hint_big
        (left_mem_uIcc (a := (0 : ℝ)) (b := t0 + 1))
  rcases (Set.mem_Ici.mp ht0).eq_or_lt with rfl | ht0_pos
  · rw [ContinuousWithinAt, ch.inputMap_zero_time, Metric.tendsto_nhds]
    intro ε hε
    have hc0 : ContinuousWithinAt (fun t ↦ ∫ s in (0 : ℝ)..t, ‖u s‖ ^ 2) (Icc 0 1) 0 := by
      have hmem0 : (0 : ℝ) ∈ Icc 0 (0 + 1) := ⟨le_rfl, by norm_num⟩
      simpa only [zero_add] using hprim_cont 0 hmem0
    have hc0' : Tendsto (fun t ↦ ∫ s in (0 : ℝ)..t, ‖u s‖ ^ 2) (nhdsWithin 0 (Ici 0)) (nhds 0) := by
      have h1 : nhdsWithin (0 : ℝ) (Ici 0) ≤ nhdsWithin 0 (Icc 0 1) :=
        nhdsWithin_le_iff.mpr (mem_nhdsWithin.mpr
          ⟨Iio 1, isOpen_Iio, zero_lt_one, fun x hx ↦ ⟨hx.2, hx.1.le⟩⟩)
      simpa only [intervalIntegral.integral_same] using hc0.tendsto.mono_left h1
    have hε2 : 0 < (ε / (C_in + 1)) ^ 2 := by positivity
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one),
      Metric.tendsto_nhds.mp hc0' ((ε / (C_in + 1)) ^ 2) hε2] with t ht_nn ht_lt1 ht_int
    rw [dist_zero_right]
    rw [intervalIntegral.integral_of_le ht_nn, Real.dist_eq, sub_zero,
      abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)] at ht_int
    have hb := hbound ht_nn ht_lt1.le hu
    have hsq : ‖ch.inputMap t u‖ ^ 2 < ε ^ 2 := by
      calc ‖ch.inputMap t u‖ ^ 2
          ≤ C_in ^ 2 * ∫ s in Ioc 0 t, ‖u s‖ ^ 2 := hb
        _ ≤ (C_in + 1) ^ 2 * ∫ s in Ioc 0 t, ‖u s‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (by nlinarith) (integral_nonneg fun _ ↦ sq_nonneg _)
        _ < (C_in + 1) ^ 2 * (ε / (C_in + 1)) ^ 2 :=
            mul_lt_mul_of_pos_left ht_int (by positivity)
        _ = ε ^ 2 := by field_simp [(by positivity : C_in + 1 ≠ 0)]
    nlinarith [norm_nonneg (ch.inputMap t u)]
  · apply ContinuousAt.continuousWithinAt
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    have hcont_at_t0 : ContinuousAt (fun t ↦ ∫ s in (0 : ℝ)..t, ‖u s‖ ^ 2) t0 :=
      (hprim_cont t0 ⟨ht0_pos.le, by linarith⟩).continuousAt
        (Icc_mem_nhds ht0_pos (by linarith))
    let η : ℝ := (ε / (3 * (C_in + 1))) ^ 2 / 2
    have hη : 0 < η := by positivity
    obtain ⟨r0, hr0_pos, hr0_int⟩ :=
      Metric.eventually_nhds_iff.mp (Metric.tendsto_nhds.mp hcont_at_t0.tendsto η hη)
    let δ : ℝ := min (min (t0 / 2) (1 / 3)) (r0 / 2)
    have hδ_pos : 0 < δ := lt_min (lt_min (by linarith) (by norm_num)) (by linarith)
    have hδ_le_t0 : δ ≤ t0 / 2 := (min_le_left _ _).trans (min_le_left _ _)
    have hδ_le_third : δ ≤ 1 / 3 := (min_le_left _ _).trans (min_le_right _ _)
    have hδ_lt_r0 : δ < r0 := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    let a : ℝ := t0 - δ
    have ha_nn : 0 ≤ a := by dsimp [a]; linarith
    have ha_dist : dist a t0 < r0 := by
      rw [Real.dist_eq]; dsimp [a]; rw [sub_sub_cancel_left, abs_neg, abs_of_pos hδ_pos]
      exact hδ_lt_r0
    have hint_small : ∀ {t : ℝ}, a ≤ t → t ≤ t0 + δ →
        ∫ s in Ioc 0 (t - a), ‖u (s + a)‖ ^ 2 < (ε / (3 * (C_in + 1))) ^ 2 := by
      intro t hta htt0
      have ht_dist : dist t t0 < r0 := by
        rw [Real.dist_eq, abs_lt]; constructor <;> dsimp [a] at hta <;> linarith
      have hsh : (∫ s in Ioc 0 (t - a), ‖u (s + a)‖ ^ 2) = ∫ s in a..t, ‖u s‖ ^ 2 := by
        rw [← intervalIntegral.integral_of_le (sub_nonneg.mpr hta)]
        simpa only [zero_add, sub_add_cancel] using
          intervalIntegral.integral_comp_add_right (fun s ↦ ‖u s‖ ^ 2) a (a := 0) (b := t - a)
      rw [hsh]
      have ha_sub : IntervalIntegrable (fun s ↦ ‖u s‖ ^ 2) volume 0 a := by
        refine hint_big.mono_set ?_
        rw [uIcc_of_le ha_nn, uIcc_of_le (by linarith : (0 : ℝ) ≤ t0 + 1)]
        exact Icc_subset_Icc le_rfl (by dsimp [a]; linarith)
      have hat_sub : IntervalIntegrable (fun s ↦ ‖u s‖ ^ 2) volume a t := by
        refine hint_big.mono_set ?_
        rw [uIcc_of_le hta, uIcc_of_le (by linarith : (0 : ℝ) ≤ t0 + 1)]
        exact Icc_subset_Icc ha_nn (by linarith)
      have hdiff : (∫ s in a..t, ‖u s‖ ^ 2) =
          (∫ s in (0 : ℝ)..t, ‖u s‖ ^ 2) - (∫ s in (0 : ℝ)..a, ‖u s‖ ^ 2) := by
        linarith [intervalIntegral.integral_add_adjacent_intervals ha_sub hat_sub]
      have h1 := hr0_int ht_dist
      have h2 := hr0_int ha_dist
      rw [Real.dist_eq] at h1 h2
      have habs1 := le_abs_self ((∫ s in (0 : ℝ)..t, ‖u s‖ ^ 2) - ∫ s in (0 : ℝ)..t0, ‖u s‖ ^ 2)
      have habs2 := neg_le_abs ((∫ s in (0 : ℝ)..a, ‖u s‖ ^ 2) - ∫ s in (0 : ℝ)..t0, ‖u s‖ ^ 2)
      dsimp [η] at h1 h2
      linarith
    have htail_small : ∀ {t : ℝ}, a ≤ t → t ≤ t0 + δ →
        ‖ch.inputMap (t - a) (fun r ↦ u (r + a))‖ < ε / 3 := by
      intro t hta htt0
      have hta_nn : 0 ≤ t - a := sub_nonneg.mpr hta
      have hta_le1 : t - a ≤ 1 := by dsimp [a]; linarith
      have hb := hbound hta_nn hta_le1 (hu.shift ha_nn)
      have hi := hint_small hta htt0
      have hsq : ‖ch.inputMap (t - a) (fun r ↦ u (r + a))‖ ^ 2 < (ε / 3) ^ 2 := by
        calc ‖ch.inputMap (t - a) (fun r ↦ u (r + a))‖ ^ 2
            ≤ C_in ^ 2 * ∫ s in Ioc 0 (t - a), ‖u (s + a)‖ ^ 2 := hb
          _ ≤ (C_in + 1) ^ 2 * ∫ s in Ioc 0 (t - a), ‖u (s + a)‖ ^ 2 :=
              mul_le_mul_of_nonneg_right (by nlinarith) (integral_nonneg fun _ ↦ sq_nonneg _)
          _ < (C_in + 1) ^ 2 * (ε / (3 * (C_in + 1))) ^ 2 :=
              mul_lt_mul_of_pos_left hi (by positivity)
          _ = (ε / 3) ^ 2 := by field_simp [(by positivity : C_in + 1 ≠ 0)]
      nlinarith [norm_nonneg (ch.inputMap (t - a) (fun r ↦ u (r + a)))]
    let xa : X := ch.inputMap a u
    have horb_cont : ContinuousAt (fun t : ℝ ↦ semigroup.realOperator (t - a) xa) t0 :=
      ((semigroup.continuous_realOperator_apply xa).comp (continuous_id.sub continuous_const)
        ).continuousAt
    have h_orb_nhds := Metric.tendsto_nhds.mp horb_cont.tendsto (ε / 3) (by positivity)
    filter_upwards [h_orb_nhds, Ioo_mem_nhds (by dsimp [a]; linarith : a < t0)
      (by linarith : t0 < t0 + δ)] with t horb ht_mem
    have hta : a ≤ t := ht_mem.1.le
    have htt0 : t ≤ t0 + δ := ht_mem.2.le
    have hcoc_t : ch.inputMap t u =
        semigroup.realOperator (t - a) xa + ch.inputMap (t - a) (fun r ↦ u (r + a)) := by
      have heq : t = (t - a) + a := (sub_add_cancel t a).symm
      conv_lhs => rw [heq]
      exact ch.inputMap_cocycle (sub_nonneg.mpr hta) ha_nn hu
    have hcoc_t0 : ch.inputMap t0 u =
        semigroup.realOperator (t0 - a) xa + ch.inputMap (t0 - a) (fun r ↦ u (r + a)) := by
      have heq : t0 = (t0 - a) + a := (sub_add_cancel t0 a).symm
      conv_lhs => rw [heq]
      exact ch.inputMap_cocycle (by dsimp [a]; linarith) ha_nn hu
    rw [dist_eq_norm, hcoc_t, hcoc_t0]
    rw [dist_eq_norm] at horb
    have hd1 := htail_small hta htt0
    have hd2 := htail_small (by dsimp [a]; linarith : a ≤ t0) (by linarith : t0 ≤ t0 + δ)
    calc ‖(semigroup.realOperator (t - a) xa + ch.inputMap (t - a) (fun r ↦ u (r + a))) -
            (semigroup.realOperator (t0 - a) xa + ch.inputMap (t0 - a) (fun r ↦ u (r + a)))‖
        = ‖(semigroup.realOperator (t - a) xa - semigroup.realOperator (t0 - a) xa) +
            (ch.inputMap (t - a) (fun r ↦ u (r + a)) -
              ch.inputMap (t0 - a) (fun r ↦ u (r + a)))‖ := by abel_nf
      _ ≤ ‖semigroup.realOperator (t - a) xa - semigroup.realOperator (t0 - a) xa‖ +
            (‖ch.inputMap (t - a) (fun r ↦ u (r + a))‖ +
              ‖ch.inputMap (t0 - a) (fun r ↦ u (r + a))‖) := by
          refine (norm_add_le _ _).trans ?_
          gcongr
          exact norm_sub_le _ _
      _ < ε / 3 + (ε / 3 + ε / 3) := by linarith
      _ = ε := by ring

end AdmissibleControlOperator

/-- A regular linear system `(A, B, C, D)` on complex Hilbert spaces `(X, U, Y)`
(Tucsnak–Weiss 2014, Sec. 5; Weiss 1994), represented via its complex-linear $C_0$-semigroup $T$,
complex generator $A$, dual control operator $B^* : D(A^*) \to U$, admissible input-to-state
channel $\Phi_t$, $\Lambda$-extension $C_\Lambda : D(C_\Lambda) \subset X \to Y$, feedthrough
$D \in \mathcal{L}(U, Y)$, and well-posed mild/weak trajectories
(`\eqref{eq:plant}`, `\eqref{eq:plantweaksol}`). -/
structure RegularLinearSystem (X U Y : Type*)
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y] where
  /-- Strongly continuous semigroup generated by $A$. -/
  semigroup : TauCeti.Semigroups.StronglyContinuousSemigroup X
  /-- Complex linearity of the semigroup operators. -/
  isComplexLinear : semigroup.IsComplexLinear
  /-- Adjoint control operator $B^* : D(A^*) \to U$ representing $B \in \mathcal{L}(U, X_{-1})$. -/
  controlAdj : (semigroup.complexGenerator isComplexLinear).adjoint.domain →ₗ[ℂ] U
  /-- Admissibility/boundedness of $R(\lambda, A_{-1}) B : U \to X$ via the dual estimate on
  $D(A^*)$ for $\lambda \in \rho(A)$. -/
  controlAdj_bound : ∀ {lambda : ℂ},
    lambda ∈ LinearPMap.resolventSet (semigroup.complexGenerator isComplexLinear) →
    ∃ C_b : ℝ, 0 ≤ C_b ∧
      ∀ (u : U) (phi : (semigroup.complexGenerator isComplexLinear).adjoint.domain),
        ‖⟪u, controlAdj phi⟫_ℂ‖ ≤
          C_b * ‖u‖ * ‖starRingEnd ℂ lambda • (phi : X) -
            (semigroup.complexGenerator isComplexLinear).adjoint phi‖
  /-- The $\Lambda$-extension $C_\Lambda : D(C_\Lambda) \subset X \to Y$ of the observation
  operator $C$ (`\citel{TucWei14}{Def.~5.1}`). -/
  obsLambda : X →ₗ.[ℂ] Y
  /-- $D(A) \subseteq D(C_\Lambda)$. -/
  domain_le_obsLambda :
    (semigroup.complexGenerator isComplexLinear).domain ≤ obsLambda.domain
  /-- Feedthrough operator $D \in \mathcal{L}(U, Y)$. -/
  feedthrough : U →L[ℂ] Y
  /-- Admissible input-to-state and input-output channel $(B, D)$ for `(A, B, C, D)`. -/
  controlChannel : AdmissibleControlOperator semigroup isComplexLinear obsLambda U
  /-- Compatibility of `controlChannel.controlAdj` with `controlAdj`. -/
  controlChannel_adj_eq : controlChannel.controlAdj = controlAdj
  /-- Compatibility of `controlChannel.feedthrough` with `feedthrough`. -/
  controlChannel_feedthrough_eq : controlChannel.feedthrough = feedthrough
  /-- Unforced observation $L^2_{\mathrm{loc}}$ regularity and unit-interval $L^2$ admissibility
  for $T(t) x_0$. -/
  unforced_obs_l2 : ∃ C_obs : ℝ, 0 ≤ C_obs ∧ ∀ x0 : X,
    ∃ y : ℝ → Y, MemL2Loc y ∧
      (∀ᵐ t ∂(volume.restrict (Ioi 0)), ∃ hx : semigroup.realOperator t x0 ∈ obsLambda.domain,
        y t = obsLambda ⟨semigroup.realOperator t x0, hx⟩) ∧
      ∫ t in Ioc 0 1, ‖y t‖ ^ 2 ≤ C_obs ^ 2 * ‖x0‖ ^ 2
  /-- Bounded-state-input observation $L^2_{\mathrm{loc}}$ regularity and unit-interval $L^2$
  admissibility for $\int_0^t T(t - s) f(s)\,ds$ (`[Wei94, Thm. 5.5]`). -/
  stateInput_obs_l2 : ∃ C_sio : ℝ, 0 ≤ C_sio ∧ ∀ {f : ℝ → X}, MemL2Loc f →
    ∃ yf : ℝ → Y, MemL2Loc yf ∧
      (∀ᵐ t ∂(volume.restrict (Ioi 0)),
        ∃ hx : (∫ s in Ioc 0 t, semigroup.realOperator (t - s) (f s)) ∈ obsLambda.domain,
          yf t = obsLambda ⟨∫ s in Ioc 0 t, semigroup.realOperator (t - s) (f s), hx⟩) ∧
      ∫ t in Ioc 0 1, ‖yf t‖ ^ 2 ≤ C_sio ^ 2 * ∫ t in Ioc 0 1, ‖f t‖ ^ 2
  /-- Transfer function $P(\lambda) = C_\Lambda R(\lambda, A_{-1}) B + D \in \mathcal{L}(U, Y)$
  for $\lambda \in \rho(A)$. -/
  transferOp : ℂ → U →L[ℂ] Y
  /-- Compatibility of `transferOp` with `obsLambda` and `feedthrough` on $\rho(A)$:
  whenever $x_\lambda \in X$ satisfies $(\lambda - A_{-1}) x_\lambda = B u$ weakly against all
  $\phi \in D(A^*)$, $x_\lambda \in D(C_\Lambda)$ and $P(\lambda) u = C_\Lambda x_\lambda + D u$. -/
  transferOp_spec : ∀ {lambda : ℂ}
    (_ : lambda ∈ LinearPMap.resolventSet (semigroup.complexGenerator isComplexLinear))
    (u : U) (x_lam : X),
    (∀ phi : (semigroup.complexGenerator isComplexLinear).adjoint.domain,
      starRingEnd ℂ lambda * ⟪x_lam, (phi : X)⟫_ℂ =
        ⟪x_lam, (semigroup.complexGenerator isComplexLinear).adjoint phi⟫_ℂ +
          ⟪u, controlAdj phi⟫_ℂ) →
    ∃ hx : x_lam ∈ obsLambda.domain, transferOp lambda u = obsLambda ⟨x_lam, hx⟩ + feedthrough u
  /-- Regularity of the $\Lambda$-extension along the resolvent:
  $C_\Lambda R(\lambda, A) \in \mathcal{L}(X, Y)$ for $\lambda \in \rho(A)$. -/
  obsResolvent : ℂ → X →L[ℂ] Y
  /-- Compatibility of `obsResolvent` with `obsLambda` on $\rho(A)$. -/
  obsResolvent_spec : ∀ {lambda : ℂ}
    (hlambda : lambda ∈ LinearPMap.resolventSet (semigroup.complexGenerator isComplexLinear))
    (x : X),
    obsResolvent lambda x = obsLambda ⟨LinearPMap.resolvent
      (semigroup.complexGenerator isComplexLinear) lambda x,
      domain_le_obsLambda (LinearPMap.resolvent_mem_domain hlambda x)⟩
  /-- $\Lambda$-extension limit $\lim_{r \to +\infty} C_\Lambda(r R(r, A) x) = C_\Lambda x$ for
  every $x \in D(C_\Lambda)$ (`\citel{TucWei14}{Def.~5.1}`). -/
  obsLambda_tendsto : ∀ x : obsLambda.domain,
    Tendsto (fun r : ℝ ↦ obsResolvent (r : ℂ) ((r : ℂ) • (x : X))) atTop (nhds (obsLambda x))
  /-- Weiss regularity limit $\lim_{r \to +\infty} P(r) u = D u$ (`[Wei94, Def. 2.1]`). -/
  transferOp_tendsto : ∀ u : U,
    Tendsto (fun r : ℝ ↦ transferOp (r : ℂ) u) atTop (nhds (feedthrough u))
  /-- Integrated output identity (`[TW09, Thm. 4.5.2]`): along any mild state
  $x(s) = T(s) x_0 + \Phi_s u + \int_{Ioc\ 0\ s} T(s - r) f(r)\,dr$ driven by
  $u \in L^2_{\mathrm{loc}}(0, \infty; U)$ and $f \in L^2_{\mathrm{loc}}(0, \infty; X)$ with
  $L^2_{\mathrm{loc}}$ output $y(s) = C_\Lambda x(s) + D u(s)$ a.e., whenever
  $\int_{Ioc\ 0\ t} x(s)\,ds \in D(C_\Lambda)$,
  $C_\Lambda\left(\int_{Ioc\ 0\ t} x(s)\,ds\right) + D\left(\int_{Ioc\ 0\ t} u(s)\,ds\right) =
  \int_{Ioc\ 0\ t} y(s)\,ds$. -/
  traj_obs_integral :
    ∀ {x0 : X} {u : ℝ → U} {f : ℝ → X} {y : ℝ → Y} {t : ℝ},
      0 ≤ t → MemL2Loc u → MemL2Loc f → MemL2Loc y →
      (∀ᵐ s ∂(volume.restrict (Ioi 0)),
        ∃ hx : (semigroup.realOperator s x0 + controlChannel.inputMap s u +
            ∫ r in Ioc 0 s, semigroup.realOperator (s - r) (f r)) ∈ obsLambda.domain,
          y s = obsLambda ⟨semigroup.realOperator s x0 + controlChannel.inputMap s u +
            ∫ r in Ioc 0 s, semigroup.realOperator (s - r) (f r), hx⟩ + feedthrough (u s)) →
      ∀ hX : (∫ s in Ioc 0 t, (semigroup.realOperator s x0 + controlChannel.inputMap s u +
          ∫ r in Ioc 0 s, semigroup.realOperator (s - r) (f r))) ∈ obsLambda.domain,
        obsLambda ⟨∫ s in Ioc 0 t, (semigroup.realOperator s x0 + controlChannel.inputMap s u +
          ∫ r in Ioc 0 s, semigroup.realOperator (s - r) (f r)), hX⟩ +
          feedthrough (∫ s in Ioc 0 t, u s) = ∫ s in Ioc 0 t, y s

namespace RegularLinearSystem

variable {X U Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
  (sys : RegularLinearSystem X U Y)

/-- The infinitesimal generator $A : D(A) \subset X \to X$ as a complex partial linear map. -/
def generator : X →ₗ.[ℂ] X :=
  sys.semigroup.complexGenerator sys.isComplexLinear

theorem generator_def : sys.generator = sys.semigroup.complexGenerator sys.isComplexLinear :=
  rfl

/-- The generator domain is dense in $X$. -/
theorem dense_domain : Dense (sys.generator.domain : Set X) := by
  rw [sys.generator_def, sys.semigroup.complexGenerator_domain]
  exact sys.semigroup.dense_complexDomain sys.isComplexLinear

/-- The generator $A$ is a closed operator. -/
theorem isClosed_generator : sys.generator.IsClosed :=
  sys.semigroup.isClosed_complexGenerator sys.isComplexLinear

/-- The transfer function $P(\lambda) = C_\Lambda R(\lambda, A_{-1}) B + D \in \mathcal{L}(U, Y)$
for $\lambda \in \rho(A)$. -/
def transferFun (lambda : ℂ) : U →L[ℂ] Y :=
  sys.transferOp lambda

theorem transferFun_def (lambda : ℂ) : sys.transferFun lambda = sys.transferOp lambda :=
  rfl

/-- Mild state trajectory $x(t) = T(t) x_0 + \Phi_t u$ (`lines 310–312`). -/
def mildState (x0 : X) (u : ℝ → U) (t : ℝ) : X :=
  sys.semigroup.realOperator t x0 + sys.controlChannel.inputMap t u

/-- Weak/mild trajectory predicate for `(A, B, C, D)` (`\eqref{eq:plantweaksol}`,
Tucsnak–Weiss 2009, Rem. 4.2.6): $x \in C([0, \infty); X)$ satisfies the weak integral equation
against all $\phi \in D(A^*)$, $x(t) \in D(C_\Lambda)$ a.e., and
$y(t) = C_\Lambda x(t) + D u(t) \in L^2_{\mathrm{loc}}(0, \infty; Y)$. -/
def IsMildTrajectory (x0 : X) (u : ℝ → U) (x : ℝ → X) (y : ℝ → Y) : Prop :=
  MemL2Loc u ∧ ContinuousOn x (Ici 0) ∧ x 0 = x0 ∧
    (∀ (t : ℝ) (phi : sys.generator.adjoint.domain), 0 ≤ t →
      ⟪x t - x0, (phi : X)⟫_ℂ =
        ∫ s in Ioc 0 t,
          (⟪x s, sys.generator.adjoint phi⟫_ℂ + ⟪u s, sys.controlAdj phi⟫_ℂ)) ∧
    MemL2Loc y ∧
    (∀ᵐ t ∂(volume.restrict (Ioi 0)), ∃ hx : x t ∈ sys.obsLambda.domain,
      y t = sys.obsLambda ⟨x t, hx⟩ + sys.feedthrough (u t))

end RegularLinearSystem

/-! ### 4. Controlled Plant with External Disturbance (`\eqref{eq:plant}`) -/

/-- A regular linear system `(A, [B, B_d], C, [D, D_d])` with control input $u(t) \in U$,
disturbance input $w_{\mathrm{dist}}(t) \in U_d$, and measured output $y(t) \in Y$
(`\eqref{eq:plant}`, Section 2.2). -/
structure PlantWithDisturbance (X U U_d Y : Type*)
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
    [NormedAddCommGroup U_d] [InnerProductSpace ℂ U_d] [CompleteSpace U_d]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    extends RegularLinearSystem X U Y where
  /-- Adjoint disturbance input operator $B_d^* : D(A^*) \to U_d$. -/
  distControlAdj : (semigroup.complexGenerator isComplexLinear).adjoint.domain →ₗ[ℂ] U_d
  /-- Disturbance feedthrough operator $D_d \in \mathcal{L}(U_d, Y)$. -/
  distFeedthrough : U_d →L[ℂ] Y
  /-- Admissible disturbance input-to-state and input-output channel $(B_d, D_d)$. -/
  distChannel : AdmissibleControlOperator semigroup isComplexLinear obsLambda U_d
  /-- Compatibility of `distChannel.controlAdj` with `distControlAdj`. -/
  distChannel_adj_eq : distChannel.controlAdj = distControlAdj
  /-- Compatibility of `distChannel.feedthrough` with `distFeedthrough`. -/
  distChannel_feedthrough_eq : distChannel.feedthrough = distFeedthrough

namespace PlantWithDisturbance

variable {X U U_d Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
  [NormedAddCommGroup U_d] [InnerProductSpace ℂ U_d] [CompleteSpace U_d]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
  (plant : PlantWithDisturbance X U U_d Y)

/-- Mild state trajectory $x(t) = T(t) x_0 + \Phi_t u + \Phi_{d, t} w_{\mathrm{dist}}$ of
`\eqref{eq:plantstate}` (`lines 310–312`). -/
def plantState (x0 : X) (u : ℝ → U) (w_dist : ℝ → U_d) (t : ℝ) : X :=
  plant.semigroup.realOperator t x0 +
    plant.controlChannel.inputMap t u +
    plant.distChannel.inputMap t w_dist

theorem plantState_def (x0 : X) (u : ℝ → U) (w_dist : ℝ → U_d) (t : ℝ) :
    plant.plantState x0 u w_dist t =
      plant.semigroup.realOperator t x0 +
        plant.controlChannel.inputMap t u +
        plant.distChannel.inputMap t w_dist := rfl

/-- Weak/mild plant trajectory for `(A, [B, B_d], C, [D, D_d])` (`\eqref{eq:plantweaksol}`,
lines 315–323). -/
def IsPlantTrajectory (x0 : X) (u : ℝ → U) (w_dist : ℝ → U_d)
    (x : ℝ → X) (y : ℝ → Y) : Prop :=
  MemL2Loc u ∧ MemL2Loc w_dist ∧ ContinuousOn x (Ici 0) ∧ x 0 = x0 ∧
    (∀ (t : ℝ) (phi : plant.generator.adjoint.domain), 0 ≤ t →
      ⟪x t - x0, (phi : X)⟫_ℂ =
        ∫ s in Ioc 0 t,
          (⟪x s, plant.generator.adjoint phi⟫_ℂ + ⟪u s, plant.controlAdj phi⟫_ℂ +
            ⟪w_dist s, plant.distControlAdj phi⟫_ℂ)) ∧
    MemL2Loc y ∧
    (∀ᵐ t ∂(volume.restrict (Ioi 0)), ∃ hx : x t ∈ plant.obsLambda.domain,
      y t = plant.obsLambda ⟨x t, hx⟩ + plant.feedthrough (u t) +
        plant.distFeedthrough (w_dist t))

/-- When $w_{\mathrm{dist}} \equiv 0$, a plant trajectory reduces to a trajectory of the
undisturbed system `(A, B, C, D)`. -/
theorem isPlantTrajectory_zero_dist_iff {x0 : X} {u : ℝ → U} {x : ℝ → X} {y : ℝ → Y} :
    plant.IsPlantTrajectory x0 u (fun _ ↦ 0) x y ↔
      plant.toRegularLinearSystem.IsMildTrajectory x0 u x y := by
  constructor
  · rintro ⟨hu, _, hcont, hx0, hweak, hy, hout⟩
    refine ⟨hu, hcont, hx0, fun t phi ht ↦ ?_, hy, ?_⟩
    · simpa only [inner_zero_left, add_zero] using hweak t phi ht
    · filter_upwards [hout] with t ⟨hx, hyt⟩
      exact ⟨hx, by simpa only [map_zero, add_zero] using hyt⟩
  · rintro ⟨hu, hcont, hx0, hweak, hy, hout⟩
    refine ⟨hu, MemL2Loc.of_continuousOn continuousOn_const, hcont, hx0, fun t phi ht ↦ ?_,
      hy, ?_⟩
    · simpa only [inner_zero_left, add_zero] using hweak t phi ht
    · filter_upwards [hout] with t ⟨hx, hyt⟩
      exact ⟨hx, by simpa only [map_zero, add_zero] using hyt⟩

end PlantWithDisturbance

/-! ### 5. Stabilizability (`Assumption 2.1`) and Transmission Zeros (`Assumption 2.3`) -/

/-- Bounded state-feedback and output-injection stabilization (`Assumption 2.1`,
`\label{ass:StabAss}` and `Remark 2.2`, lines 330–343): there exist $K_0 \in \mathcal{L}(X, U)$
and $L \in \mathcal{L}(Y, X)$ such that $A + B K_0$ and $A + L C_\Lambda$ generate exponentially
stable $C_0$-semigroups $T_K$ and $T_L$, together with the stabilized regular linear systems
`(A + B K_0, [B, I], C + D K_0, [D, 0])` (`lines 606–611`) and `(A + L C, B + L D, C, D)`
(`line 557`). -/
structure FeedbackStabilizable {X U Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    (sys : RegularLinearSystem X U Y) where
  /-- Stabilizing state-feedback gain $K_0 \in \mathcal{L}(X, U)$. -/
  K0 : X →L[ℂ] U
  /-- Stabilizing output-injection gain $L \in \mathcal{L}(Y, X)$. -/
  L : Y →L[ℂ] X
  /-- Exponentially stable semigroup $T_K$ generated by $A_K = A + B K_0$. -/
  stateFeedbackSemigroup : TauCeti.Semigroups.StronglyContinuousSemigroup X
  /-- Complex linearity of $T_K$. -/
  stateFeedback_isComplexLinear : stateFeedbackSemigroup.IsComplexLinear
  /-- Exponential stability of $T_K$. -/
  stateFeedback_stable : IsExponentiallyStable stateFeedbackSemigroup
  /-- Domain characterization $D(A_K) \subseteq D(C_\Lambda)$ (`Remark 2.2`). -/
  stateFeedback_domain_le_obsLambda :
    (stateFeedbackSemigroup.complexGenerator stateFeedback_isComplexLinear).domain ≤
      sys.obsLambda.domain
  /-- Weak generator characterization of $A_K = A + B K_0$: for all $x \in D(A_K)$ and
  $\phi \in D(A^*)$, $\langle A_K x, \phi \rangle = \langle x, A^* \phi \rangle +
  \langle K_0 x, B^* \phi \rangle$. -/
  stateFeedback_generator_weak :
    ∀ (x : (stateFeedbackSemigroup.complexGenerator stateFeedback_isComplexLinear).domain)
      (phi : sys.generator.adjoint.domain),
      ⟪stateFeedbackSemigroup.complexGenerator stateFeedback_isComplexLinear x, (phi : X)⟫_ℂ =
        ⟪(x : X), sys.generator.adjoint phi⟫_ℂ + ⟪K0 (x : X), sys.controlAdj phi⟫_ℂ
  /-- Stabilized transfer function $P_K(\lambda) = (C_\Lambda + D K_0) R(\lambda, A + B K_0) B + D$
  for $\lambda \in \rho(A + B K_0)$ (`lines 380, 606`). -/
  transferFunPK : ℂ → U →L[ℂ] Y
  /-- Weak characterization of $P_K(\lambda)$ via the unique weak solution
  $x_\lambda \in D(C_\Lambda)$ to $(\lambda - A - B K_0) x_\lambda = B u_0$:
  $P_K(\lambda) u_0 = (C_\Lambda + D K_0) x_\lambda + D u_0$. -/
  transferFunPK_spec : ∀ {lambda : ℂ},
    lambda ∈ LinearPMap.resolventSet
      (stateFeedbackSemigroup.complexGenerator stateFeedback_isComplexLinear) →
    ∀ (u0 : U) (x_lam : X),
    (∀ phi : sys.generator.adjoint.domain,
      starRingEnd ℂ lambda * ⟪x_lam, (phi : X)⟫_ℂ =
        ⟪x_lam, sys.generator.adjoint phi⟫_ℂ + ⟪u0 + K0 x_lam, sys.controlAdj phi⟫_ℂ) →
    ∃ hx : x_lam ∈ sys.obsLambda.domain,
      transferFunPK lambda u0 =
        sys.obsLambda ⟨x_lam, hx⟩ + sys.feedthrough (K0 x_lam + u0)
  /-- Stabilized resolvent-to-output operator
  $P_{KI}(\lambda) = (C_\Lambda + D K_0) R(\lambda, A + B K_0) \in \mathcal{L}(X, Y)$
  for $\lambda \in \rho(A + B K_0)$ (`lines 382, 607`). -/
  transferFunPKI : ℂ → X →L[ℂ] Y
  /-- Action of $P_{KI}(\lambda)$ on $\lambda \in \rho(A + B K_0)$:
  $P_{KI}(\lambda) x = (C_\Lambda + D K_0) R(\lambda, A + B K_0) x$. -/
  transferFunPKI_spec : ∀ {lambda : ℂ}
    (hlambda : lambda ∈ LinearPMap.resolventSet
      (stateFeedbackSemigroup.complexGenerator stateFeedback_isComplexLinear))
    (x : X),
    transferFunPKI lambda x =
      sys.obsLambda ⟨LinearPMap.resolvent
        (stateFeedbackSemigroup.complexGenerator stateFeedback_isComplexLinear) lambda x,
        stateFeedback_domain_le_obsLambda (LinearPMap.resolvent_mem_domain hlambda x)⟩ +
      sys.feedthrough (K0 (LinearPMap.resolvent
        (stateFeedbackSemigroup.complexGenerator stateFeedback_isComplexLinear) lambda x))
  /-- Exponentially stable semigroup $T_L$ generated by $A_L = A + L C_\Lambda$. -/
  outputInjectionSemigroup : TauCeti.Semigroups.StronglyContinuousSemigroup X
  /-- Complex linearity of $T_L$. -/
  outputInjection_isComplexLinear : outputInjectionSemigroup.IsComplexLinear
  /-- Exponential stability of $T_L$. -/
  outputInjection_stable : IsExponentiallyStable outputInjectionSemigroup
  /-- Domain characterization $D(A_L) \subseteq D(A)$ (`Remark 2.2`, line 342). -/
  outputInjection_domain_le_generator :
    (outputInjectionSemigroup.complexGenerator outputInjection_isComplexLinear).domain ≤
      sys.generator.domain
  /-- Domain characterization $D(A_L) \subseteq D(C_\Lambda)$ (`Remark 2.2`). -/
  outputInjection_domain_le_obsLambda :
    (outputInjectionSemigroup.complexGenerator outputInjection_isComplexLinear).domain ≤
      sys.obsLambda.domain
  /-- Generator formula $A_L x = A x + L C_\Lambda x$ on $D(A)$ (`Remark 2.2`). -/
  outputInjection_generator_apply :
    ∀ x : sys.generator.domain,
      ∃ hxL : (x : X) ∈
        (outputInjectionSemigroup.complexGenerator outputInjection_isComplexLinear).domain,
      outputInjectionSemigroup.complexGenerator outputInjection_isComplexLinear ⟨(x : X), hxL⟩ =
        sys.generator x + L (sys.obsLambda ⟨(x : X), sys.domain_le_obsLambda x.property⟩)
  /-- Unforced observation $L^2_{\mathrm{loc}}$ regularity and unit-interval $L^2$ admissibility
  for $T_L(t)$ (`line 557`). -/
  outputInjection_unforced_obs_l2 : ∃ C_Lobs : ℝ, 0 ≤ C_Lobs ∧ ∀ x0 : X,
    ∃ y : ℝ → Y, MemL2Loc y ∧
      (∀ᵐ t ∂(volume.restrict (Ioi 0)),
        ∃ hx : outputInjectionSemigroup.realOperator t x0 ∈ sys.obsLambda.domain,
          y t = sys.obsLambda ⟨outputInjectionSemigroup.realOperator t x0, hx⟩) ∧
      ∫ t in Ioc 0 1, ‖y t‖ ^ 2 ≤ C_Lobs ^ 2 * ‖x0‖ ^ 2
  /-- Bounded-state-input observation $L^2_{\mathrm{loc}}$ regularity and unit-interval $L^2$
  admissibility for $\int_0^t T_L(t - s) f(s)\,ds$ (`[Wei94, Thm. 5.5]`, `line 557`). -/
  outputInjection_stateInput_obs_l2 : ∃ C_Lsio : ℝ, 0 ≤ C_Lsio ∧ ∀ {f : ℝ → X}, MemL2Loc f →
    ∃ yf : ℝ → Y, MemL2Loc yf ∧
      (∀ᵐ t ∂(volume.restrict (Ioi 0)),
        ∃ hx : (∫ s in Ioc 0 t, outputInjectionSemigroup.realOperator (t - s) (f s)) ∈
          sys.obsLambda.domain,
          yf t = sys.obsLambda
            ⟨∫ s in Ioc 0 t, outputInjectionSemigroup.realOperator (t - s) (f s), hx⟩) ∧
      ∫ t in Ioc 0 1, ‖yf t‖ ^ 2 ≤ C_Lsio ^ 2 * ∫ t in Ioc 0 1, ‖f t‖ ^ 2
  /-- Input-to-state map $\Phi_{L, t} u$ of the regular output-injection system
  `(A + L C, B + L D, C, D)` (`line 557`). -/
  outputInjectionInputMap : ℝ → (ℝ → U) → X
  /-- $\Phi_{L, t} u = 0$ for $t \le 0$. -/
  outputInjectionInputMap_nonpos : ∀ {t : ℝ} (u : ℝ → U), t ≤ 0 → outputInjectionInputMap t u = 0
  /-- Causality of $\Phi_{L, t} u$ on $(0, t]$. -/
  outputInjectionInputMap_congr : ∀ {t : ℝ} {u1 u2 : ℝ → U}, 0 ≤ t →
    (∀ᵐ s ∂(volume.restrict (Ioc 0 t)), u1 s = u2 s) →
    outputInjectionInputMap t u1 = outputInjectionInputMap t u2
  /-- Additivity of $\Phi_{L, t}$ on $L^2_{\mathrm{loc}}(0, \infty; U)$. -/
  outputInjectionInputMap_add : ∀ (t : ℝ) {u1 u2 : ℝ → U}, MemL2Loc u1 → MemL2Loc u2 →
    outputInjectionInputMap t (fun s ↦ u1 s + u2 s) =
      outputInjectionInputMap t u1 + outputInjectionInputMap t u2
  /-- Complex homogeneity of $\Phi_{L, t}$ on $L^2_{\mathrm{loc}}(0, \infty; U)$. -/
  outputInjectionInputMap_smul : ∀ (t : ℝ) (c : ℂ) {u : ℝ → U}, MemL2Loc u →
    outputInjectionInputMap t (fun s ↦ c • u s) = c • outputInjectionInputMap t u
  /-- Cocycle law $\Phi_{L, s+t} u = T_L(s) \Phi_{L, t} u + \Phi_{L, s}(u(\cdot + t))$. -/
  outputInjectionInputMap_cocycle : ∀ {s t : ℝ} {u : ℝ → U}, 0 ≤ s → 0 ≤ t → MemL2Loc u →
    outputInjectionInputMap (s + t) u =
      outputInjectionSemigroup.realOperator s (outputInjectionInputMap t u) +
        outputInjectionInputMap s (fun r ↦ u (r + t))
  /-- Unit-interval $L^2$ admissibility bound for $\Phi_{L, t}$. -/
  outputInjectionInputMap_bound_unit : ∃ C_Lin : ℝ, 0 ≤ C_Lin ∧ ∀ {t : ℝ} {u : ℝ → U},
    0 ≤ t → t ≤ 1 → MemL2Loc u →
    ‖outputInjectionInputMap t u‖ ^ 2 ≤ C_Lin ^ 2 * ∫ s in Ioc 0 t, ‖u s‖ ^ 2
  /-- Output $L^2_{\mathrm{loc}}$ regularity and weak PDE identity of $\Phi_{L, t} u$ against
  $\phi \in D(A^*)$ (`line 557`). -/
  outputInjectionInputMap_obs_weak : ∃ C_Lio : ℝ, 0 ≤ C_Lio ∧ ∀ {u : ℝ → U}, MemL2Loc u →
    ∃ yL : ℝ → Y, MemL2Loc yL ∧
      (∀ᵐ t ∂(volume.restrict (Ioi 0)),
        ∃ hx : outputInjectionInputMap t u ∈ sys.obsLambda.domain,
          yL t = sys.obsLambda ⟨outputInjectionInputMap t u, hx⟩ + sys.feedthrough (u t)) ∧
      ∫ t in Ioc 0 1, ‖yL t‖ ^ 2 ≤ C_Lio ^ 2 * ∫ t in Ioc 0 1, ‖u t‖ ^ 2 ∧
      ∀ (t : ℝ) (phi : sys.generator.adjoint.domain), 0 ≤ t →
        ⟪outputInjectionInputMap t u, (phi : X)⟫_ℂ =
          ∫ s in Ioc 0 t,
            (⟪outputInjectionInputMap s u, sys.generator.adjoint phi⟫_ℂ +
              ⟪u s, sys.controlAdj phi⟫_ℂ +
              ⟪L (yL s), (phi : X)⟫_ℂ)
  /-- $\Lambda$-extension limit $\lim_{r \to +\infty} C_\Lambda(r R(r, A_L) x) = C_\Lambda x$ on
  $D(C_\Lambda)$ (`line 565`). -/
  outputInjection_obsLambda_tendsto : ∀ x : sys.obsLambda.domain,
    ∀ {ε : ℝ}, 0 < ε → ∃ R0 : ℝ, ∀ r : ℝ, R0 ≤ r →
      ∀ hr : (r : ℂ) ∈ LinearPMap.resolventSet
        (outputInjectionSemigroup.complexGenerator outputInjection_isComplexLinear),
      ‖sys.obsLambda ⟨(r : ℂ) • LinearPMap.resolvent
          (outputInjectionSemigroup.complexGenerator outputInjection_isComplexLinear)
          (r : ℂ) (x : X),
          sys.obsLambda.domain.smul_mem _
            (outputInjection_domain_le_obsLambda (LinearPMap.resolvent_mem_domain hr (x : X)))⟩ -
        sys.obsLambda x‖ < ε
  /-- Transfer function $P_L(\lambda) = C_\Lambda R(\lambda, A + L C)(B + L D) + D$ of the regular
  output-injection system `(A + L C, B + L D, C, D)` (`line 557`). -/
  transferFunPL : ℂ → U →L[ℂ] Y
  /-- Weak Laplace characterization of `transferFunPL` on $\rho(A_L)$. -/
  transferFunPL_spec : ∀ {lambda : ℂ},
    lambda ∈ LinearPMap.resolventSet
      (outputInjectionSemigroup.complexGenerator outputInjection_isComplexLinear) →
    ∀ (u0 : U) (x_lam : X) (hx : x_lam ∈ sys.obsLambda.domain),
    (∀ phi : sys.generator.adjoint.domain,
      starRingEnd ℂ lambda * ⟪x_lam, (phi : X)⟫_ℂ =
        ⟪x_lam, sys.generator.adjoint phi⟫_ℂ + ⟪u0, sys.controlAdj phi⟫_ℂ +
          ⟪L (sys.obsLambda ⟨x_lam, hx⟩ + sys.feedthrough u0), (phi : X)⟫_ℂ) →
    transferFunPL lambda u0 = sys.obsLambda ⟨x_lam, hx⟩ + sys.feedthrough u0
  /-- Regularity limit $\lim_{r \to +\infty} P_L(r) u_0 = D u_0$ (`[TucWei14, Thm. 5.17]`,
  line 560). -/
  transferFunPL_tendsto : ∀ u0 : U,
    Tendsto (fun r : ℝ ↦ transferFunPL (r : ℂ) u0) atTop (nhds (sys.feedthrough u0))
  /-- Uniform operator-norm bound of `transferFunPL` on a right half-ray
  (`[TucWei14, Thm. 5.17]`). -/
  transferFunPL_bound_atTop : ∃ R0 M : ℝ, 0 ≤ M ∧ ∀ r : ℝ, R0 ≤ r →
    ‖transferFunPL (r : ℂ)‖ ≤ M

namespace FeedbackStabilizable

variable {X U Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
  {sys : RegularLinearSystem X U Y} (stab : FeedbackStabilizable sys)

/-- The stabilized state-feedback generator $A_K = A + B K_0$. -/
def stateFeedbackGenerator : X →ₗ.[ℂ] X :=
  stab.stateFeedbackSemigroup.complexGenerator stab.stateFeedback_isComplexLinear

theorem stateFeedbackGenerator_def :
    stab.stateFeedbackGenerator =
      stab.stateFeedbackSemigroup.complexGenerator stab.stateFeedback_isComplexLinear :=
  rfl

/-- The stabilized output-injection generator $A_L = A + L C_\Lambda$. -/
def outputInjectionGenerator : X →ₗ.[ℂ] X :=
  stab.outputInjectionSemigroup.complexGenerator stab.outputInjection_isComplexLinear

theorem outputInjectionGenerator_def :
    stab.outputInjectionGenerator =
      stab.outputInjectionSemigroup.complexGenerator stab.outputInjection_isComplexLinear :=
  rfl

/-- Weak generator characterization of $A_L = A + L C_\Lambda$: for all $x \in D(A_L)$ and
$\phi \in D(A^*)$, $\langle A_L x, \phi \rangle = \langle x, A^* \phi \rangle +
\langle L (C_\Lambda x), \phi \rangle$. -/
theorem outputInjection_generator_weak (x : stab.outputInjectionGenerator.domain)
    (phi : sys.generator.adjoint.domain) :
    ⟪stab.outputInjectionGenerator x, (phi : X)⟫_ℂ =
      ⟪(x : X), sys.generator.adjoint phi⟫_ℂ +
        ⟪stab.L (sys.obsLambda ⟨(x : X), stab.outputInjection_domain_le_obsLambda x.property⟩),
          (phi : X)⟫_ℂ := by
  dsimp only [outputInjectionGenerator] at x ⊢
  have hxA : (x : X) ∈ sys.generator.domain := stab.outputInjection_domain_le_generator x.property
  obtain ⟨hxL, happly⟩ := stab.outputInjection_generator_apply ⟨(x : X), hxA⟩
  have hsub : (⟨(x : X), hxL⟩ :
      (stab.outputInjectionSemigroup.complexGenerator
        stab.outputInjection_isComplexLinear).domain) = x := Subtype.ext rfl
  rw [← hsub, happly, inner_add_left]
  congr 1
  have hadj := LinearPMap.adjoint_isFormalAdjoint sys.dense_domain phi ⟨(x : X), hxA⟩
  have hconj := congrArg (starRingEnd ℂ) hadj
  simpa only [inner_conj_symm] using hconj.symm

/-- The closed-loop observation operator $C_K = C_\Lambda + D K_0$ on $D(A_K)$. -/
def stabilizedObs (x : stab.stateFeedbackGenerator.domain) : Y :=
  sys.obsLambda ⟨(x : X), stab.stateFeedback_domain_le_obsLambda x.property⟩ +
    sys.feedthrough (stab.K0 (x : X))

/-- Every imaginary frequency $\pm i \omega_0$ lies in $\rho(A + B K_0)$ by exponential
stability. -/
theorem imaginary_mem_resolventSet_stateFeedback (ω₀ : ℝ) :
    (ω₀ : ℂ) * Complex.I ∈ LinearPMap.resolventSet stab.stateFeedbackGenerator :=
  stab.stateFeedback_stable.imaginary_mem_resolventSet stab.stateFeedback_isComplexLinear ω₀

/-- Every imaginary frequency $\pm i \omega_0$ lies in $\rho(A + L C_\Lambda)$ by exponential
stability. -/
theorem imaginary_mem_resolventSet_outputInjection (ω₀ : ℝ) :
    (ω₀ : ℂ) * Complex.I ∈ LinearPMap.resolventSet stab.outputInjectionGenerator :=
  stab.outputInjection_stable.imaginary_mem_resolventSet stab.outputInjection_isComplexLinear ω₀

/-- Resolvent cancellation identity for $P_{KI}(\lambda)$ on $D(A_K)$:
$P_{KI}(\lambda) (\lambda x - A_K x) = (C_\Lambda + D K_0) x$ for all $\lambda \in \rho(A_K)$
and $x \in D(A_K)$. -/
theorem transferFunPKI_smul_sub {lambda : ℂ}
    (hlambda : lambda ∈ LinearPMap.resolventSet stab.stateFeedbackGenerator)
    (x : stab.stateFeedbackGenerator.domain) :
    stab.transferFunPKI lambda (lambda • (x : X) - stab.stateFeedbackGenerator x) =
      stab.stabilizedObs x := by
  have hres : LinearPMap.resolvent stab.stateFeedbackGenerator lambda
      (lambda • (x : X) - stab.stateFeedbackGenerator x) = (x : X) :=
    LinearPMap.resolvent_smul_sub_apply hlambda x
  rw [stab.transferFunPKI_spec hlambda]
  simp only [stabilizedObs, ← stab.stateFeedbackGenerator_def]
  congr 1
  · congr 1
    exact Subtype.ext hres
  · rw [hres]

/-- Equivalent operator-application identity $P_{KI}(\lambda) (A_K x) = \lambda P_{KI}(\lambda) x -
(C_\Lambda + D K_0) x$ for $\lambda \in \rho(A_K)$ and $x \in D(A_K)$. -/
theorem transferFunPKI_apply_generator {lambda : ℂ}
    (hlambda : lambda ∈ LinearPMap.resolventSet stab.stateFeedbackGenerator)
    (x : stab.stateFeedbackGenerator.domain) :
    stab.transferFunPKI lambda (stab.stateFeedbackGenerator x) =
      lambda • stab.transferFunPKI lambda (x : X) - stab.stabilizedObs x := by
  have h := stab.transferFunPKI_smul_sub hlambda x
  rw [map_sub, map_smul] at h
  exact eq_sub_of_add_eq (sub_eq_iff_eq_add'.mp h).symm

end FeedbackStabilizable

/-- Absence of transmission zeros at $\{\pm i\omega_k\}_{k=0}^q$ and $m \ge p$
(`Assumption 2.3`, lines 348–357): for finite-dimensional input and output
spaces $U = \mathbb{C}^m$ and $Y = \mathbb{C}^p$, $p \le m$ and the stabilized transfer function
$P_K(\pm i\omega_k) \in \mathcal{L}(U, Y)$ is surjective (has full row rank $p$) for every
$k \in \{0, \dots, q\}$. -/
structure NoTransmissionZeros {X : Type*} {m p q : ℕ}
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    {sys : RegularLinearSystem X (EuclideanSpace ℂ (Fin m)) (EuclideanSpace ℂ (Fin p))}
    (stab : FeedbackStabilizable sys) (ω : ExosystemFrequencies q) : Prop where
  /-- At least as many inputs as outputs: $p \le m$. -/
  outputs_le_inputs : p ≤ m
  /-- $P_K(i\omega_k)$ is surjective (has full row rank $p$) for every $k \in \{0, \dots, q\}$. -/
  surjective_pos : ∀ k : Fin (q + 1),
    Function.Surjective (stab.transferFunPK ((ω.freq k : ℂ) * Complex.I))
  /-- $P_K(-i\omega_k)$ is surjective (has full row rank $p$) for every $k \in \{0, \dots, q\}$. -/
  surjective_neg : ∀ k : Fin (q + 1),
    Function.Surjective (stab.transferFunPK (-((ω.freq k : ℂ) * Complex.I)))

/-! ### 6. Abstract Dynamic Error Feedback Controllers and the RORP -/

/-- General dynamic error feedback controller `\eqref{eq:controller}` on a complex Hilbert state
space $Z$: $\dot{z}(t) = \mathcal{G}_1 z(t) + \mathcal{G}_2 e(t)$, $u(t) = K z(t)$
(`lines 464–473`). -/
structure AbstractController (Z U Y : Type*)
    [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] [CompleteSpace Z]
    [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y] where
  /-- Strongly continuous semigroup generated by $\mathcal{G}_1$ on $Z$. -/
  semigroup : TauCeti.Semigroups.StronglyContinuousSemigroup Z
  /-- Complex linearity of the controller semigroup. -/
  isComplexLinear : semigroup.IsComplexLinear
  /-- Error input operator $\mathcal{G}_2 \in \mathcal{L}(Y, Z)$. -/
  inputOp : Y →L[ℂ] Z
  /-- Controller output operator $K \in \mathcal{L}(Z, U)$. -/
  outputOp : Z →L[ℂ] U

namespace AbstractController

variable {Z U Y : Type*}
  [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] [CompleteSpace Z]
  [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
  (ctrl : AbstractController Z U Y)

/-- Infinitesimal generator $\mathcal{G}_1 : D(\mathcal{G}_1) \subset Z \to Z$. -/
def generator : Z →ₗ.[ℂ] Z :=
  ctrl.semigroup.complexGenerator ctrl.isComplexLinear

theorem generator_def : ctrl.generator = ctrl.semigroup.complexGenerator ctrl.isComplexLinear :=
  rfl

/-- Mild Duhamel trajectory $z(t) = S_{\mathcal{G}_1}(t) z_0 +
\int_0^t S_{\mathcal{G}_1}(t - s) \mathcal{G}_2 e(s) \, ds$ of `\eqref{eq:controllerstate}`. -/
def mildState (z0 : Z) (e : ℝ → Y) (t : ℝ) : Z :=
  ctrl.semigroup.realOperator t z0 +
    ∫ s in Ioc 0 t, ctrl.semigroup.realOperator (t - s) (ctrl.inputOp (e s))

theorem mildState_def (z0 : Z) (e : ℝ → Y) (t : ℝ) :
    ctrl.mildState z0 e t =
      ctrl.semigroup.realOperator t z0 +
        ∫ s in Ioc 0 t, ctrl.semigroup.realOperator (t - s) (ctrl.inputOp (e s)) := rfl

/-- Mild/weak solution of the controller equation $\dot{z} = \mathcal{G}_1 z + \mathcal{G}_2 e$,
$z(0) = z_0$ (`\eqref{eq:controllerstate}`). -/
def IsControllerTrajectory (z0 : Z) (e : ℝ → Y) (z : ℝ → Z) : Prop :=
  MemL2Loc e ∧ ContinuousOn z (Ici 0) ∧ z 0 = z0 ∧
    ∀ (t : ℝ) (psi : ctrl.generator.adjoint.domain), 0 ≤ t →
      ⟪z t - z0, (psi : Z)⟫_ℂ =
        ∫ s in Ioc 0 t,
          (⟪z s, ctrl.generator.adjoint psi⟫_ℂ + ⟪ctrl.inputOp (e s), (psi : Z)⟫_ℂ)

end AbstractController

/-- Closed-loop system `(A_e, B_e, C_e, D_e)` (`\eqref{eq:CLsys}`, lines 478–490) formed by
coupling a plant `(A, [B, B_d], C, [D, D_d])` with a dynamic error feedback controller
`(\mathcal{G}_1, \mathcal{G}_2, K)` via $e(t) = y(t) - y_{\mathrm{ref}}(t)$ and $u(t) = K z(t)$. -/
structure ClosedLoopRegulationSystem {X U U_d Y Z : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
    [NormedAddCommGroup U_d] [InnerProductSpace ℂ U_d] [CompleteSpace U_d]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] [CompleteSpace Z]
    (plant : PlantWithDisturbance X U U_d Y)
    (ctrl : AbstractController Z U Y) where
  /-- Closed-loop strongly continuous semigroup $T_e(t)$ on $X \times Z$. -/
  semigroup : TauCeti.Semigroups.StronglyContinuousSemigroup (X × Z)
  /-- Complex linearity of $T_e(t)$. -/
  isComplexLinear : semigroup.IsComplexLinear
  /-- Existence of closed-loop trajectories $(x(t), z(t), y(t))$ for initial state $(x_0, z_0)$ and
  exogenous signals $(w_{\mathrm{dist}}, y_{\mathrm{ref}}) \in L^2_{\mathrm{loc}}$:
  $x_e = (x, z)$ is continuous on $[0, \infty)$, $(x, y)$ solves the plant `\eqref{eq:plant}` with
  $u(t) = K z(t)$, $z$ solves the controller `\eqref{eq:controller}` with
  $e(t) = y(t) - y_{\mathrm{ref}}(t)$, $e \in L^2_{\mathrm{loc}}(0, \infty; Y)$, and when
  $w_{\mathrm{dist}} = 0$ and $y_{\mathrm{ref}} = 0$ the state agrees with $T_e(t)(x_0, z_0)$. -/
  closedLoop_wellPosed :
    ∀ (x0 : X) (z0 : Z) (w_dist : ℝ → U_d) (y_ref : ℝ → Y),
      MemL2Loc w_dist → MemL2Loc y_ref →
      ∃ (x : ℝ → X) (z : ℝ → Z) (y : ℝ → Y),
        plant.IsPlantTrajectory x0 (fun t ↦ ctrl.outputOp (z t)) w_dist x y ∧
          ctrl.IsControllerTrajectory z0 (fun t ↦ y t - y_ref t) z ∧
          MemL2Loc (fun t ↦ y t - y_ref t) ∧
          (w_dist = 0 → y_ref = 0 →
            ∀ t : ℝ, 0 ≤ t → (x t, z t) = semigroup.realOperator t (x0, z0))
  /-- Uniqueness of closed-loop trajectories: any two closed-loop trajectories for the same initial
  states and exogenous inputs coincide pointwise on $[0, \infty)$ in state $(x, z)$ and almost
  everywhere on $(0, \infty)$ in output $y$. -/
  closedLoop_unique :
    ∀ {x0 : X} {z0 : Z} {w_dist : ℝ → U_d} {y_ref : ℝ → Y}
      {x1 x2 : ℝ → X} {z1 z2 : ℝ → Z} {y1 y2 : ℝ → Y},
      plant.IsPlantTrajectory x0 (fun t ↦ ctrl.outputOp (z1 t)) w_dist x1 y1 →
      ctrl.IsControllerTrajectory z0 (fun t ↦ y1 t - y_ref t) z1 →
      plant.IsPlantTrajectory x0 (fun t ↦ ctrl.outputOp (z2 t)) w_dist x2 y2 →
      ctrl.IsControllerTrajectory z0 (fun t ↦ y2 t - y_ref t) z2 →
      EqOn x1 x2 (Ici 0) ∧ EqOn z1 z2 (Ici 0) ∧ (y1 =ᵐ[volume.restrict (Ioi 0)] y2)

/-- Solution criterion for **The Robust Output Regulation Problem** (`\begin{RORP}`,
lines 272–286):
(a) Closed-loop exponential stability when $w_{\mathrm{dist}} \equiv 0$ and
    $y_{\mathrm{ref}} \equiv 0$;
(b) Uniform exponential $L^2$ convergence
    $\int_0^\infty e^{2\alpha t} \|y(t) - y_{\mathrm{ref}}(t)\|^2 dt < \infty$
    for all initial states and all sinusoidal signals `\eqref{eq:yrefwdist}`;
(c) Structural robustness: for any perturbed plant `(A', [B', B_d'], C', [D', D_d'])` for which
    the closed-loop semigroup with the same controller remains exponentially stable, condition (b)
    continues to hold with some $\tilde{\alpha} > 0$. -/
def SolvesRORP {X U U_d Y Z : Type*} {q : ℕ}
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
    [NormedAddCommGroup U_d] [InnerProductSpace ℂ U_d] [CompleteSpace U_d]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] [CompleteSpace Z]
    (plant : PlantWithDisturbance X U U_d Y)
    (ctrl : AbstractController Z U Y)
    (cl : ClosedLoopRegulationSystem plant ctrl)
    (ω : ExosystemFrequencies q) : Prop :=
  IsExponentiallyStable cl.semigroup ∧
    (∃ α : ℝ, 0 < α ∧
      ∀ (x0 : X) (z0 : Z)
        (a : Fin (q + 1) → Y) (b : Fin (q + 1) → U_d)
        (θ φ : Fin (q + 1) → ℝ),
        let y_ref := sinusoidalSignal ω a θ
        let w_dist := sinusoidalSignal ω b φ
        ∀ (x : ℝ → X) (z : ℝ → Z) (y : ℝ → Y),
          plant.IsPlantTrajectory x0 (fun t ↦ ctrl.outputOp (z t)) w_dist x y →
          ctrl.IsControllerTrajectory z0 (fun t ↦ y t - y_ref t) z →
          MemExpWeightedL2 α (fun t ↦ y t - y_ref t)) ∧
    (∀ (plant' : PlantWithDisturbance X U U_d Y)
      (cl' : ClosedLoopRegulationSystem plant' ctrl),
      IsExponentiallyStable cl'.semigroup →
      ∃ α_tilde : ℝ, 0 < α_tilde ∧
        ∀ (x0 : X) (z0 : Z)
          (a : Fin (q + 1) → Y) (b : Fin (q + 1) → U_d)
          (θ φ : Fin (q + 1) → ℝ),
          let y_ref := sinusoidalSignal ω a θ
          let w_dist := sinusoidalSignal ω b φ
          ∀ (x : ℝ → X) (z : ℝ → Z) (y : ℝ → Y),
            plant'.IsPlantTrajectory x0 (fun t ↦ ctrl.outputOp (z t)) w_dist x y →
            ctrl.IsControllerTrajectory z0 (fun t ↦ y t - y_ref t) z →
            MemExpWeightedL2 α_tilde (fun t ↦ y t - y_ref t))

end Papers.arxiv_2203_09871
