module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Schlosser, "Time evolution of
   superoscillations for the Schr\"odinger equation in $\mathbb{R}\setminus\{0\}$",
   arXiv:2203.10055 (v1), https://arxiv.org/abs/2203.10055. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Data.Matrix.Mul
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Definitions and Function Spaces for Superoscillations on `ℝ \ {0}`

This module formalizes the complex sectors, absolute continuity spaces on `ℝ \ {0}`, the
time-dependent Schrödinger Cauchy problem with point-transmission boundary conditions at `0±`,
Green's function hypotheses, entire exponential-growth spaces `𝒜_q(ℂ)`, supershift predicates,
and the Aharonov–Berry superoscillating sequence from Peter Schlosser, *Time evolution of
superoscillations for the Schrödinger equation on `ℝ \ {0}`*, `arXiv:2203.10055v1`.

## Main declarations

* `Papers.«arxiv-2203.10055».sectorPos`, `doubleSector`, `extendedSector`: complex sectors
  `S_α^+`, `S_α`, and `D_{α,h}`.
* `Papers.«arxiv-2203.10055».IsLocallyACOn`, `IsLocallyACPunctured`, `MemAC12`: absolute
  continuity spaces `AC(I)`, `AC(ℝ \ {0})`, and `AC_{1,2}((0, T) × (ℝ \ {0}))`.
* `Papers.«arxiv-2203.10055».SatisfiesTransmission`, `IsSchrodingerSolution`: transmission
  condition at `x = 0±` and Cauchy problem on `(0, T) × (ℝ \ {0})`.
* `Papers.«arxiv-2203.10055».SatisfiesGreensAssumptions`, `SatisfiesEasyGreensAssumptions`:
  Green's function hypotheses on `S_α` and `D_{α,h}`.
* `Papers.«arxiv-2203.10055».expGrowthEntireSpace`, `TendstoInExpGrowthEntire`: entire
  functions of exponential growth order `q` (`𝒜_q(ℂ)`) and weighted convergence.
* `Papers.«arxiv-2203.10055».waveFunction`, `HasWaveFunctionLimit`: Gaussian-regularized Green's
  integral representation of the Schrödinger wave function `Ψ(t, x; F)`.
* `Papers.«arxiv-2203.10055».AdmitsSupershift`, `aharonovBerrySeq`: supershift property on a
  metric space `X` and the canonical Aharonov–Berry superoscillating initial sequence.

## Source correspondence

* `main.tex:70-80` (`Eq_Example`, `Eq_Example_coefficients`) — `aharonovBerrySeq`,
  `aharonovBerryCoeff`, `aharonovBerryFreq`
* `main.tex:146` (`Eq_Salpha+`) — `sectorPos`
* `main.tex:263` (`Eq_Salpha`) — `doubleSector`
* `main.tex:288-306` (`Eq_Absolute_continuous_integral`, `Eq_AC12_R0`, `Eq_Psi_Cauchy`) —
  `IsLocallyACOn`, `isLocallyACOn_iff_exists_locallyIntegrableOn`, `IsLocallyACPunctured`,
  `MemAC12`, `SatisfiesTransmission`, `IsSchrodingerSolution`
* `main.tex:315-360` (`ass_Greensfunction`) — `SatisfiesGreensCoreOn`, `SatisfiesGreensAssumptions`
* `main.tex:368-377` (`defi_Ap`) — `expGrowthEntireSpace`, `TendstoInExpGrowthEntire`
* `main.tex:382` (`Eq_Psi`) — `waveFunction`, `HasWaveFunctionLimit`
* `main.tex:419-428` (`Eq_Dalphah`, `Eq_G_initial_easy`) — `extendedSector`,
  `SatisfiesEasyGreensAssumptionsAt`, `SatisfiesEasyGreensAssumptions`
* `main.tex:743-758` (`defi_Supershift`) — `supershiftCombo`, `AdmitsSupershift`

## Formalization notes

In `main.tex:303` (`Eq_Psi_transmission`, and motivationally `main.tex:104`), the left-hand
column vector writes `Ψ(t, 0^+)` in both entries instead of `(Ψ(t, 0^+), Ψ(t, 0^-))^T`
(compare `main.tex:325`, `main.tex:509`, and `main.tex:1038`). `SatisfiesTransmission` uses
`(u(0^+), u(0^-))^T`, while `SatisfiesTransmissionLiteralTypo` records the literal copy-paste
expression for the counterexample proved in `GreensSolver.lean`.
-/

public section

noncomputable section

open Filter Set MeasureTheory
open scoped Topology ENNReal Real Interval Matrix ContDiff

namespace Papers.arxiv_2203_10055

/-! ### Complex sectors `S_α^+`, `S_α`, and `D_{α,h}` -/

/-- The single complex sector `S_α^+ = {z ∈ ℂ \ {0} | Arg(z) ∈ [0, α]}`. -/
def sectorPos (α : ℝ) : Set ℂ :=
  {z : ℂ | z ≠ 0 ∧ z.arg ∈ Icc 0 α}

theorem sectorPos_def (α : ℝ) : sectorPos α = {z : ℂ | z ≠ 0 ∧ z.arg ∈ Icc 0 α} := by rfl

@[simp]
theorem mem_sectorPos_iff {α : ℝ} {z : ℂ} :
    z ∈ sectorPos α ↔ z ≠ 0 ∧ z.arg ∈ Icc 0 α := by rfl

/-- The double sector `S_α = {z ∈ ℂ \ {0} | Arg(z) ∈ [0, α] ∪ [π, π + α]}` realized as
`S_α^+ ∪ (-S_α^+)`. -/
def doubleSector (α : ℝ) : Set ℂ :=
  {z : ℂ | z ∈ sectorPos α ∨ -z ∈ sectorPos α}

theorem doubleSector_def (α : ℝ) :
    doubleSector α = {z : ℂ | z ∈ sectorPos α ∨ -z ∈ sectorPos α} := by rfl

@[simp]
theorem mem_doubleSector_iff {α : ℝ} {z : ℂ} :
    z ∈ doubleSector α ↔ z ∈ sectorPos α ∨ -z ∈ sectorPos α := by rfl

theorem sectorPos_subset_doubleSector (α : ℝ) : sectorPos α ⊆ doubleSector α :=
  fun _ hz ↦ Or.inl hz

theorem neg_mem_doubleSector_iff {α : ℝ} {z : ℂ} :
    -z ∈ doubleSector α ↔ z ∈ doubleSector α := by
  simp [or_comm]

/-- Polar characterization of `doubleSector α` for `α ∈ [0, π)`, matching the union of polar
angle intervals `[0, α] ∪ [π, π + α]`. -/
theorem mem_doubleSector_iff_polar {α : ℝ} (hα0 : 0 ≤ α) (hα : α < Real.pi) {z : ℂ} :
    z ∈ doubleSector α ↔
      ∃ r > (0 : ℝ), ∃ θ ∈ Icc 0 α ∪ Icc Real.pi (Real.pi + α),
        z = (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
  constructor
  · rintro (⟨hz, h0, hle⟩ | ⟨hnz, h0, hle⟩)
    · refine ⟨‖z‖, norm_pos_iff.mpr hz, z.arg, Or.inl ⟨h0, hle⟩, ?_⟩
      simpa [mul_comm] using (Complex.norm_mul_exp_arg_mul_I z).symm
    · refine ⟨‖z‖, norm_pos_iff.mpr (neg_ne_zero.mp hnz), (-z).arg + Real.pi,
        Or.inr ⟨by linarith, by linarith⟩, ?_⟩
      have h1 : (-z : ℂ) = (‖-z‖ : ℂ) * Complex.exp (((-z).arg : ℂ) * Complex.I) :=
        (Complex.norm_mul_exp_arg_mul_I (-z)).symm
      calc
        z = -(-z) := (neg_neg z).symm
        _ = -((‖z‖ : ℂ) * Complex.exp (((-z).arg : ℂ) * Complex.I)) := by
          simpa [norm_neg] using congrArg Neg.neg h1
        _ = (‖z‖ : ℂ) * Complex.exp ((((-z).arg + Real.pi : ℝ) : ℂ) * Complex.I) := by
          rw [Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I]
          ring
  · rintro ⟨r, hr, θ, (⟨h0, hle⟩ | ⟨hpi, hle⟩), rfl⟩
    · left
      have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
      refine ⟨mul_ne_zero hr0 (Complex.exp_ne_zero _), ?_⟩
      have harg : ((r : ℂ) * (Complex.cos θ + Complex.sin θ * Complex.I)).arg = θ :=
        Complex.arg_mul_cos_add_sin_mul_I hr ⟨by linarith [Real.pi_pos], by linarith⟩
      rw [Complex.exp_mul_I, harg]
      exact ⟨h0, hle⟩
    · right
      set φ : ℝ := θ - Real.pi
      have hφ0 : 0 ≤ φ := by dsimp [φ]; linarith
      have hφα : φ ≤ α := by dsimp [φ]; linarith
      have hneg : -((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) =
          (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) := by
        have hθ : (θ : ℂ) = (φ : ℂ) + Real.pi := by dsimp [φ]; push_cast; ring
        rw [hθ, add_mul, Complex.exp_add, Complex.exp_pi_mul_I]
        ring
      rw [hneg]
      have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
      refine ⟨mul_ne_zero hr0 (Complex.exp_ne_zero _), ?_⟩
      have harg : ((r : ℂ) * (Complex.cos φ + Complex.sin φ * Complex.I)).arg = φ :=
        Complex.arg_mul_cos_add_sin_mul_I hr ⟨by linarith [Real.pi_pos], by linarith⟩
      rw [Complex.exp_mul_I, harg]
      exact ⟨hφ0, hφα⟩

/-- The thickened double sector `D_{α,h}` around `ℝ \ {0}` used in the simplified initial-value
criterion. -/
def extendedSector (α h : ℝ) : Set ℂ :=
  {z : ℂ | (z ≠ 0 ∧ z.arg ∈ Icc (-α) α ∧ -h ≤ z.im) ∨
    (-z ≠ 0 ∧ (-z).arg ∈ Icc (-α) α ∧ z.im ≤ h)}

theorem extendedSector_def (α h : ℝ) :
    extendedSector α h =
      {z : ℂ | (z ≠ 0 ∧ z.arg ∈ Icc (-α) α ∧ -h ≤ z.im) ∨
        (-z ≠ 0 ∧ (-z).arg ∈ Icc (-α) α ∧ z.im ≤ h)} := by rfl

@[simp]
theorem mem_extendedSector_iff {α h : ℝ} {z : ℂ} :
    z ∈ extendedSector α h ↔
      (z ≠ 0 ∧ z.arg ∈ Icc (-α) α ∧ -h ≤ z.im) ∨
        (-z ≠ 0 ∧ (-z).arg ∈ Icc (-α) α ∧ z.im ≤ h) := by rfl

theorem doubleSector_subset_extendedSector {α h : ℝ} (hα0 : 0 ≤ α) (hh : 0 ≤ h) :
    doubleSector α ⊆ extendedSector α h := by
  rintro z (⟨hz, h0, hle⟩ | ⟨hnz, h0, hle⟩)
  · left
    have him : 0 ≤ z.im := Complex.arg_nonneg_iff.mp h0
    exact ⟨hz, ⟨by linarith, hle⟩, by linarith⟩
  · right
    have him : 0 ≤ (-z).im := Complex.arg_nonneg_iff.mp h0
    exact ⟨hnz, ⟨by linarith, hle⟩, by simp at him; linarith⟩

/-! ### Time intervals, punctured real line, and absolute continuity spaces -/

/-- The open time interval `(0, T) ⊆ ℝ` for `T ∈ (0, ∞]` (`T : ℝ≥0∞`). -/
def timeInterval (T : ℝ≥0∞) : Set ℝ :=
  {t : ℝ | 0 < t ∧ ENNReal.ofReal t < T}

theorem timeInterval_def (T : ℝ≥0∞) :
    timeInterval T = {t : ℝ | 0 < t ∧ ENNReal.ofReal t < T} := by rfl

@[simp]
theorem mem_timeInterval_iff {T : ℝ≥0∞} {t : ℝ} :
    t ∈ timeInterval T ↔ 0 < t ∧ ENNReal.ofReal t < T := by rfl

@[simp]
theorem timeInterval_top : timeInterval ⊤ = Ioi (0 : ℝ) := by
  ext t
  simp [ENNReal.ofReal_lt_top]

theorem isOpen_timeInterval (T : ℝ≥0∞) : IsOpen (timeInterval T) := by
  by_cases hT : T = ⊤
  · subst hT; simp [isOpen_Ioi]
  · have heq : timeInterval T = Ioo 0 T.toReal := by
      ext t
      simp only [mem_timeInterval_iff, mem_Ioo]
      refine ⟨fun ⟨ht, hlt⟩ ↦ ⟨ht, ?_⟩, fun ⟨ht, hlt⟩ ↦ ⟨ht, ?_⟩⟩
      · exact (ENNReal.ofReal_lt_iff_lt_toReal ht.le hT).mp hlt
      · exact (ENNReal.ofReal_lt_iff_lt_toReal ht.le hT).mpr hlt
    rw [heq]
    exact isOpen_Ioo

theorem ordConnected_timeInterval (T : ℝ≥0∞) : (timeInterval T).OrdConnected := by
  refine ⟨fun x hx y hy z hz ↦ ⟨lt_of_lt_of_le hx.1 hz.1, ?_⟩⟩
  exact lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hz.2) hy.2

/-- The punctured real line `ℝ \ {0}`. -/
def puncturedReal : Set ℝ :=
  {x : ℝ | x ≠ 0}

theorem puncturedReal_def : puncturedReal = {x : ℝ | x ≠ 0} := by rfl

@[simp]
theorem mem_puncturedReal_iff {x : ℝ} : x ∈ puncturedReal ↔ x ≠ 0 := by rfl

theorem isOpen_puncturedReal : IsOpen puncturedReal := isOpen_ne

/-- Local absolute continuity `AC(I)` of a complex-valued function on a subset `I ⊆ ℝ`:
absolute continuity on every compact subinterval `[x, y] ⊆ I`. -/
def IsLocallyACOn (I : Set ℝ) (f : ℝ → ℂ) : Prop :=
  ∀ x ∈ I, ∀ y ∈ I, uIcc x y ⊆ I → AbsolutelyContinuousOnInterval f x y

theorem isLocallyACOn_def (I : Set ℝ) (f : ℝ → ℂ) :
    IsLocallyACOn I f ↔ ∀ x ∈ I, ∀ y ∈ I, uIcc x y ⊆ I → AbsolutelyContinuousOnInterval f x y :=
  by rfl

/-- Local absolute continuity `AC(I)` for real-valued functions (such as `a : (0, T) → ℝ`). -/
def IsLocallyACOnReal (I : Set ℝ) (a : ℝ → ℝ) : Prop :=
  ∀ x ∈ I, ∀ y ∈ I, uIcc x y ⊆ I → AbsolutelyContinuousOnInterval a x y

theorem isLocallyACOnReal_def (I : Set ℝ) (a : ℝ → ℝ) :
    IsLocallyACOnReal I a ↔
      ∀ x ∈ I, ∀ y ∈ I, uIcc x y ⊆ I → AbsolutelyContinuousOnInterval a x y :=
  by rfl

/-- Equivalence of `IsLocallyACOn I f` on any nonempty open interval `I ⊆ ℝ` with the integral
characterization `∃ g ∈ L^1_loc(I), ∀ x, y ∈ I, f y - f x = ∫ s in x..y, g s`. -/
theorem isLocallyACOn_iff_exists_locallyIntegrableOn {I : Set ℝ} (hI_open : IsOpen I)
    (hI_conn : I.OrdConnected) (_hI_ne : I.Nonempty) (f : ℝ → ℂ) :
    IsLocallyACOn I f ↔
      ∃ g : ℝ → ℂ, LocallyIntegrableOn g I volume ∧
        ∀ x ∈ I, ∀ y ∈ I, f y - f x = ∫ s in x..y, g s := by
  constructor
  · intro hf
    refine ⟨deriv f, ?_, ?_⟩
    · rw [locallyIntegrableOn_iff hI_open.isLocallyClosed]
      intro K hKI hK
      rcases K.eq_empty_or_nonempty with rfl | hKne
      · simp
      · obtain ⟨a, haK, haMin⟩ := hK.exists_isLeast hKne
        obtain ⟨b, hbK, hbMax⟩ := hK.exists_isGreatest hKne
        have hab : uIcc a b ⊆ I := hI_conn.uIcc_subset (hKI haK) (hKI hbK)
        have hac : AbsolutelyContinuousOnInterval f a b := hf a (hKI haK) b (hKI hbK) hab
        have hint : IntervalIntegrable (deriv f) volume a b :=
          hac.intervalIntegrable_deriv_of_finiteDimensional
        have hsub : K ⊆ Icc a b := fun t ht ↦ ⟨haMin ht, hbMax ht⟩
        have hIcc : IntegrableOn (deriv f) (Icc a b) volume := by
          rw [IntegrableOn, ← Measure.restrict_congr_set Ioc_ae_eq_Icc]
          exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (haMin hbK)).mp hint
        exact hIcc.mono_set hsub
    · intro x hx y hy
      have hac := hf x hx y hy (hI_conn.uIcc_subset hx hy)
      exact hac.integral_deriv_eq_sub_of_finiteDimensional.symm
  · rintro ⟨g, hg, hfg⟩ x hx y hy _
    have hsub : uIcc x y ⊆ I := hI_conn.uIcc_subset hx hy
    have hint : IntervalIntegrable g volume x y := by
      have hInt : IntegrableOn g (uIcc x y) volume :=
        (hg.mono_set hsub).integrableOn_isCompact isCompact_uIcc
      exact intervalIntegrable_iff.mpr (hInt.mono_set uIoc_subset_uIcc)
    have hfun : Set.EqOn (fun t ↦ f x + ∫ s in x..t, g s) f (uIcc x y) := by
      intro t ht
      dsimp only
      have htI : t ∈ I := hsub ht
      have hdiff := hfg x hx t htI
      linear_combination -hdiff
    have hac0 : AbsolutelyContinuousOnInterval (fun t ↦ ∫ s in x..t, g s) x y :=
      hint.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc
    have hacConst : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ f x) x y :=
      (LipschitzWith.const (f x)).lipschitzOnWith.absolutelyContinuousOnInterval
    exact (hacConst.add hac0).congr hfun

/-- Space `AC(ℝ \ {0})` of functions locally absolutely continuous on `(-∞, 0)` and `(0, ∞)`. -/
def IsLocallyACPunctured (f : ℝ → ℂ) : Prop :=
  IsLocallyACOn (Iio 0) f ∧ IsLocallyACOn (Ioi 0) f

theorem isLocallyACPunctured_def (f : ℝ → ℂ) :
    IsLocallyACPunctured f ↔ IsLocallyACOn (Iio 0) f ∧ IsLocallyACOn (Ioi 0) f := by rfl

/-- Space `AC_{1,2}((0, T) × (ℝ \ {0}))` of functions locally absolutely continuous in `t ∈ (0, T)`
for each `x ≠ 0` and with `Ψ(t, ·)` and `Ψ_x(t, ·)` in `AC(ℝ \ {0})` for each `t ∈ (0, T)`. -/
def MemAC12 (T : ℝ≥0∞) (Ψ : ℝ → ℝ → ℂ) : Prop :=
  (∀ x ≠ 0, IsLocallyACOn (timeInterval T) (fun t ↦ Ψ t x)) ∧
    (∀ t ∈ timeInterval T, IsLocallyACPunctured (Ψ t) ∧ IsLocallyACPunctured (deriv (Ψ t)))

theorem memAC12_def (T : ℝ≥0∞) (Ψ : ℝ → ℝ → ℂ) :
    MemAC12 T Ψ ↔
      (∀ x ≠ 0, IsLocallyACOn (timeInterval T) (fun t ↦ Ψ t x)) ∧
        (∀ t ∈ timeInterval T,
          IsLocallyACPunctured (Ψ t) ∧ IsLocallyACPunctured (deriv (Ψ t))) := by rfl

/-! ### Transmission conditions, Schrödinger Cauchy problem, and Green's function assumptions -/

/-- Point transmission condition `M (u(0^+), u(0^-))^T = N (u'(0^+), -u'(0^-))^T` across `x = 0`,
matching the three matrix regimes `M = N = 0`, `M ≠ 0 ∧ N = 0`, and `N ≠ 0`. -/
def SatisfiesTransmission (M N : Matrix (Fin 2) (Fin 2) ℂ) (u : ℝ → ℂ) : Prop :=
  (M = 0 ∧ N = 0) ∨
    (M ≠ 0 ∧ N = 0 ∧ ∃ uPos uNeg : ℂ,
      Tendsto u (𝓝[>] 0) (𝓝 uPos) ∧ Tendsto u (𝓝[<] 0) (𝓝 uNeg) ∧
        M *ᵥ ![uPos, uNeg] = 0) ∨
    (N ≠ 0 ∧ ∃ uPos uNeg duPos duNeg : ℂ,
      Tendsto u (𝓝[>] 0) (𝓝 uPos) ∧ Tendsto u (𝓝[<] 0) (𝓝 uNeg) ∧
        Tendsto (deriv u) (𝓝[>] 0) (𝓝 duPos) ∧ Tendsto (deriv u) (𝓝[<] 0) (𝓝 duNeg) ∧
        M *ᵥ ![uPos, uNeg] = N *ᵥ ![duPos, -duNeg])

theorem satisfiesTransmission_def (M N : Matrix (Fin 2) (Fin 2) ℂ) (u : ℝ → ℂ) :
    SatisfiesTransmission M N u ↔
      (M = 0 ∧ N = 0) ∨
        (M ≠ 0 ∧ N = 0 ∧ ∃ uPos uNeg : ℂ,
          Tendsto u (𝓝[>] 0) (𝓝 uPos) ∧ Tendsto u (𝓝[<] 0) (𝓝 uNeg) ∧
            M *ᵥ ![uPos, uNeg] = 0) ∨
        (N ≠ 0 ∧ ∃ uPos uNeg duPos duNeg : ℂ,
          Tendsto u (𝓝[>] 0) (𝓝 uPos) ∧ Tendsto u (𝓝[<] 0) (𝓝 uNeg) ∧
            Tendsto (deriv u) (𝓝[>] 0) (𝓝 duPos) ∧ Tendsto (deriv u) (𝓝[<] 0) (𝓝 duNeg) ∧
            M *ᵥ ![uPos, uNeg] = N *ᵥ ![duPos, -duNeg]) := by rfl

/-- Literal copy-paste variant `M (u(0^+), u(0^+))^T = N (u'(0^+), -u'(0^-))^T` appearing in
`main.tex:303`, used strictly to state the formal counterexample in `GreensSolver.lean`. -/
def SatisfiesTransmissionLiteralTypo (M N : Matrix (Fin 2) (Fin 2) ℂ) (u : ℝ → ℂ) : Prop :=
  (M = 0 ∧ N = 0) ∨
    (M ≠ 0 ∧ N = 0 ∧ ∃ uPos : ℂ,
      Tendsto u (𝓝[>] 0) (𝓝 uPos) ∧ M *ᵥ ![uPos, uPos] = 0) ∨
    (N ≠ 0 ∧ ∃ uPos duPos duNeg : ℂ,
      Tendsto u (𝓝[>] 0) (𝓝 uPos) ∧
        Tendsto (deriv u) (𝓝[>] 0) (𝓝 duPos) ∧ Tendsto (deriv u) (𝓝[<] 0) (𝓝 duNeg) ∧
        M *ᵥ ![uPos, uPos] = N *ᵥ ![duPos, -duNeg])

theorem satisfiesTransmissionLiteralTypo_def (M N : Matrix (Fin 2) (Fin 2) ℂ) (u : ℝ → ℂ) :
    SatisfiesTransmissionLiteralTypo M N u ↔
      (M = 0 ∧ N = 0) ∨
        (M ≠ 0 ∧ N = 0 ∧ ∃ uPos : ℂ,
          Tendsto u (𝓝[>] 0) (𝓝 uPos) ∧ M *ᵥ ![uPos, uPos] = 0) ∨
        (N ≠ 0 ∧ ∃ uPos duPos duNeg : ℂ,
          Tendsto u (𝓝[>] 0) (𝓝 uPos) ∧
            Tendsto (deriv u) (𝓝[>] 0) (𝓝 duPos) ∧ Tendsto (deriv u) (𝓝[<] 0) (𝓝 duNeg) ∧
            M *ᵥ ![uPos, uPos] = N *ᵥ ![duPos, -duNeg]) := by rfl

/-- Solution predicate for the time-dependent Schrödinger Cauchy problem on
`(0, T) × (ℝ \ {0})` with potential `V`, transmission matrices `M, N`, and initial datum `F`. -/
def IsSchrodingerSolution (T : ℝ≥0∞) (V : ℝ → ℝ → ℂ) (M N : Matrix (Fin 2) (Fin 2) ℂ)
    (F : ℝ → ℂ) (Ψ : ℝ → ℝ → ℂ) : Prop :=
  MemAC12 T Ψ ∧
    (∀ᵐ p : ℝ × ℝ ∂(volume.prod volume), p.1 ∈ timeInterval T → p.2 ≠ 0 →
      Complex.I * deriv (fun s ↦ Ψ s p.2) p.1 =
        -deriv (deriv (Ψ p.1)) p.2 + V p.1 p.2 * Ψ p.1 p.2) ∧
    (∀ t ∈ timeInterval T, SatisfiesTransmission M N (Ψ t)) ∧
    (∀ x ≠ 0, Tendsto (fun t ↦ Ψ t x) (𝓝[>] 0) (𝓝 (F x)))

theorem isSchrodingerSolution_def (T : ℝ≥0∞) (V : ℝ → ℝ → ℂ) (M N : Matrix (Fin 2) (Fin 2) ℂ)
    (F : ℝ → ℂ) (Ψ : ℝ → ℝ → ℂ) :
    IsSchrodingerSolution T V M N F Ψ ↔
      MemAC12 T Ψ ∧
        (∀ᵐ p : ℝ × ℝ ∂(volume.prod volume), p.1 ∈ timeInterval T → p.2 ≠ 0 →
          Complex.I * deriv (fun s ↦ Ψ s p.2) p.1 =
            -deriv (deriv (Ψ p.1)) p.2 + V p.1 p.2 * Ψ p.1 p.2) ∧
        (∀ t ∈ timeInterval T, SatisfiesTransmission M N (Ψ t)) ∧
        (∀ x ≠ 0, Tendsto (fun t ↦ Ψ t x) (𝓝[>] 0) (𝓝 (F x))) := by rfl

/-- Reduced Green's kernel `G̃(t, x, z) = exp(-i a(t) (z - x)^2) G(t, x, z)` in the oscillatory
Gaussian factorization `G(t, x, z) = exp(i a(t) (z - x)^2) G̃(t, x, z)`. -/
def reducedGreensKernel (a : ℝ → ℝ) (Gext : ℝ → ℝ → ℂ → ℂ) (t x : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (-Complex.I * (a t : ℂ) * (z - (x : ℂ)) ^ 2) * Gext t x z

theorem reducedGreensKernel_def (a : ℝ → ℝ) (Gext : ℝ → ℝ → ℂ → ℂ) (t x : ℝ) (z : ℂ) :
    reducedGreensKernel a Gext t x z =
      Complex.exp (-Complex.I * (a t : ℂ) * (z - (x : ℂ)) ^ 2) * Gext t x z := by rfl

/-- Boundary-boundedness condition near `x = 0±` on the growth coefficients `A₀, A₁, B₀, B₁`
indexed by the three regimes of `(M, N)` in Assumption 3.1(iii). -/
def HasBoundaryCoeffBounds (M N : Matrix (Fin 2) (Fin 2) ℂ)
    (A₀ A₁ B₀ B₁ : ℝ → ℝ → ℝ) (t : ℝ) : Prop :=
  (M = 0 ∧ N = 0) ∨
    (M ≠ 0 ∧ N = 0 ∧
      (∃ C, ∀ᶠ x in 𝓝[≠] (0 : ℝ), A₀ t x ≤ C) ∧
      (∃ C, ∀ᶠ x in 𝓝[≠] (0 : ℝ), B₀ t x ≤ C)) ∨
    (N ≠ 0 ∧
      (∃ C, ∀ᶠ x in 𝓝[≠] (0 : ℝ), A₀ t x ≤ C) ∧
      (∃ C, ∀ᶠ x in 𝓝[≠] (0 : ℝ), A₁ t x ≤ C) ∧
      (∃ C, ∀ᶠ x in 𝓝[≠] (0 : ℝ), B₀ t x ≤ C) ∧
      (∃ C, ∀ᶠ x in 𝓝[≠] (0 : ℝ), B₁ t x ≤ C))

theorem hasBoundaryCoeffBounds_def (M N : Matrix (Fin 2) (Fin 2) ℂ)
    (A₀ A₁ B₀ B₁ : ℝ → ℝ → ℝ) (t : ℝ) :
    HasBoundaryCoeffBounds M N A₀ A₁ B₀ B₁ t ↔
      (M = 0 ∧ N = 0) ∨
        (M ≠ 0 ∧ N = 0 ∧
          (∃ C, ∀ᶠ x in 𝓝[≠] (0 : ℝ), A₀ t x ≤ C) ∧
          (∃ C, ∀ᶠ x in 𝓝[≠] (0 : ℝ), B₀ t x ≤ C)) ∨
        (N ≠ 0 ∧
          (∃ C, ∀ᶠ x in 𝓝[≠] (0 : ℝ), A₀ t x ≤ C) ∧
          (∃ C, ∀ᶠ x in 𝓝[≠] (0 : ℝ), A₁ t x ≤ C) ∧
          (∃ C, ∀ᶠ x in 𝓝[≠] (0 : ℝ), B₀ t x ≤ C) ∧
          (∃ C, ∀ᶠ x in 𝓝[≠] (0 : ℝ), B₁ t x ≤ C)) := by rfl

/-- Common analyticity, PDE, transmission, and exponential-growth hypotheses (i) and (iii) of
Assumption 3.1 on an arbitrary complex domain `Ω ⊆ ℂ` (instantiated with `Ω = S_α` in
Assumption 3.1 and `Ω = D_{α,h}` in Corollary 3.4). -/
def SatisfiesGreensCoreOn (Ω : Set ℂ) (T : ℝ≥0∞) (V : ℝ → ℝ → ℂ)
    (M N : Matrix (Fin 2) (Fin 2) ℂ) (G : ℝ → ℝ → ℝ → ℂ)
    (Gext : ℝ → ℝ → ℂ → ℂ) (a : ℝ → ℝ) : Prop :=
  0 < T ∧
    (∀ t ∈ timeInterval T, ∀ (x : ℝ), x ≠ 0 → ∀ (y : ℝ), y ≠ 0 → Gext t x (y : ℂ) = G t x y) ∧
    (∀ t ∈ timeInterval T, ∀ (x : ℝ), x ≠ 0 →
      ContinuousOn (Gext t x) Ω ∧ DifferentiableOn ℂ (Gext t x) (interior Ω)) ∧
    (∀ z ∈ Ω, MemAC12 T (fun t x ↦ Gext t x z) ∧
      ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume), p.1 ∈ timeInterval T → p.2 ≠ 0 →
        Complex.I * deriv (fun s ↦ Gext s p.2 z) p.1 =
          -deriv (deriv (fun s ↦ Gext p.1 s z)) p.2 + V p.1 p.2 * Gext p.1 p.2 z) ∧
    (∀ (y : ℝ), y ≠ 0 → ∀ t ∈ timeInterval T, SatisfiesTransmission M N (fun x ↦ G t x y)) ∧
    IsLocallyACOnReal (timeInterval T) a ∧
    (∀ t ∈ timeInterval T, 0 < a t) ∧
    Tendsto a (𝓝[>] 0) atTop ∧
    ∃ p ∈ Ioo (0 : ℝ) 2, ∃ A₀ A₁ A₂ B₀ B₁ B₂ : ℝ → ℝ → ℝ,
      (∀ F ∈ ({A₀, A₁, A₂, B₀, B₁, B₂} : Set (ℝ → ℝ → ℝ)),
        ContinuousOn (Function.uncurry F) (timeInterval T ×ˢ puncturedReal) ∧
          ∀ t ∈ timeInterval T, ∀ (x : ℝ), x ≠ 0 → 0 ≤ F t x) ∧
      (∀ t ∈ timeInterval T, ∀ (x : ℝ), x ≠ 0 → ∀ z ∈ Ω,
        ‖reducedGreensKernel a Gext t x z‖ ≤
            A₀ t x * Real.exp (B₀ t x * ‖z‖ ^ p) ∧
          ‖deriv (fun s ↦ reducedGreensKernel a Gext t s z) x‖ ≤
            A₁ t x * Real.exp (B₁ t x * ‖z‖ ^ p) ∧
          ‖deriv (deriv (fun s ↦ reducedGreensKernel a Gext t s z)) x‖ ≤
            A₂ t x * Real.exp (B₂ t x * ‖z‖ ^ p) ∧
          ‖deriv (fun s ↦ reducedGreensKernel a Gext s x z) t‖ ≤
            A₂ t x * Real.exp (B₂ t x * ‖z‖ ^ p)) ∧
      (∀ (x : ℝ), x ≠ 0 →
        (∃ C, ∀ᶠ t in 𝓝[>] (0 : ℝ), A₀ t x / Real.sqrt (a t) ≤ C) ∧
          (∃ C, ∀ᶠ t in 𝓝[>] (0 : ℝ), B₀ t x ≤ C)) ∧
      (∀ t ∈ timeInterval T, HasBoundaryCoeffBounds M N A₀ A₁ B₀ B₁ t)

theorem satisfiesGreensCoreOn_def (Ω : Set ℂ) (T : ℝ≥0∞) (V : ℝ → ℝ → ℂ)
    (M N : Matrix (Fin 2) (Fin 2) ℂ) (G : ℝ → ℝ → ℝ → ℂ)
    (Gext : ℝ → ℝ → ℂ → ℂ) (a : ℝ → ℝ) :
    SatisfiesGreensCoreOn Ω T V M N G Gext a ↔
      0 < T ∧
        (∀ t ∈ timeInterval T, ∀ (x : ℝ), x ≠ 0 → ∀ (y : ℝ), y ≠ 0 →
          Gext t x (y : ℂ) = G t x y) ∧
        (∀ t ∈ timeInterval T, ∀ (x : ℝ), x ≠ 0 →
          ContinuousOn (Gext t x) Ω ∧ DifferentiableOn ℂ (Gext t x) (interior Ω)) ∧
        (∀ z ∈ Ω, MemAC12 T (fun t x ↦ Gext t x z) ∧
          ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume), p.1 ∈ timeInterval T → p.2 ≠ 0 →
            Complex.I * deriv (fun s ↦ Gext s p.2 z) p.1 =
              -deriv (deriv (fun s ↦ Gext p.1 s z)) p.2 + V p.1 p.2 * Gext p.1 p.2 z) ∧
        (∀ (y : ℝ), y ≠ 0 → ∀ t ∈ timeInterval T, SatisfiesTransmission M N (fun x ↦ G t x y)) ∧
        IsLocallyACOnReal (timeInterval T) a ∧
        (∀ t ∈ timeInterval T, 0 < a t) ∧
        Tendsto a (𝓝[>] 0) atTop ∧
        ∃ p ∈ Ioo (0 : ℝ) 2, ∃ A₀ A₁ A₂ B₀ B₁ B₂ : ℝ → ℝ → ℝ,
          (∀ F ∈ ({A₀, A₁, A₂, B₀, B₁, B₂} : Set (ℝ → ℝ → ℝ)),
            ContinuousOn (Function.uncurry F) (timeInterval T ×ˢ puncturedReal) ∧
              ∀ t ∈ timeInterval T, ∀ (x : ℝ), x ≠ 0 → 0 ≤ F t x) ∧
          (∀ t ∈ timeInterval T, ∀ (x : ℝ), x ≠ 0 → ∀ z ∈ Ω,
            ‖reducedGreensKernel a Gext t x z‖ ≤
                A₀ t x * Real.exp (B₀ t x * ‖z‖ ^ p) ∧
              ‖deriv (fun s ↦ reducedGreensKernel a Gext t s z) x‖ ≤
                A₁ t x * Real.exp (B₁ t x * ‖z‖ ^ p) ∧
              ‖deriv (deriv (fun s ↦ reducedGreensKernel a Gext t s z)) x‖ ≤
                A₂ t x * Real.exp (B₂ t x * ‖z‖ ^ p) ∧
              ‖deriv (fun s ↦ reducedGreensKernel a Gext s x z) t‖ ≤
                A₂ t x * Real.exp (B₂ t x * ‖z‖ ^ p)) ∧
          (∀ (x : ℝ), x ≠ 0 →
            (∃ C, ∀ᶠ t in 𝓝[>] (0 : ℝ), A₀ t x / Real.sqrt (a t) ≤ C) ∧
              (∃ C, ∀ᶠ t in 𝓝[>] (0 : ℝ), B₀ t x ≤ C)) ∧
          (∀ t ∈ timeInterval T, HasBoundaryCoeffBounds M N A₀ A₁ B₀ B₁ t) := by rfl

/-- Monotonicity of `SatisfiesGreensCoreOn` under domain shrinking `Ω₁ ⊆ Ω₂`. -/
theorem SatisfiesGreensCoreOn.mono {Ω₁ Ω₂ : Set ℂ} (hsub : Ω₁ ⊆ Ω₂)
    {T : ℝ≥0∞} {V : ℝ → ℝ → ℂ} {M N : Matrix (Fin 2) (Fin 2) ℂ}
    {G : ℝ → ℝ → ℝ → ℂ} {Gext : ℝ → ℝ → ℂ → ℂ} {a : ℝ → ℝ}
    (h : SatisfiesGreensCoreOn Ω₂ T V M N G Gext a) :
    SatisfiesGreensCoreOn Ω₁ T V M N G Gext a := by
  rcases h with ⟨hT, hreal, hhol, hpde, htr, haAC, haPos, haTop,
    p, hp, A₀, A₁, A₂, B₀, B₁, B₂, hcont, hbnd, ht0, hbx⟩
  refine ⟨hT, hreal, fun t ht x hx ↦ ⟨(hhol t ht x hx).1.mono hsub,
    (hhol t ht x hx).2.mono (interior_mono hsub)⟩,
    fun z hz ↦ hpde z (hsub hz), htr, haAC, haPos, haTop,
    p, hp, A₀, A₁, A₂, B₀, B₁, B₂, hcont,
    fun t ht x hx z hz ↦ hbnd t ht x hx z (hsub hz), ht0, hbx⟩

/-- Assumption 3.1 (`ass_Greensfunction`): Green's function hypotheses on `S_α` for the
time-dependent Schrödinger equation on `(0, T) × (ℝ \ {0})`. -/
def SatisfiesGreensAssumptions (T : ℝ≥0∞) (V : ℝ → ℝ → ℂ)
    (M N : Matrix (Fin 2) (Fin 2) ℂ) (G : ℝ → ℝ → ℝ → ℂ) : Prop :=
  ∃ α ∈ Ioo (0 : ℝ) (Real.pi / 2), ∃ Gext : ℝ → ℝ → ℂ → ℂ, ∃ a : ℝ → ℝ,
    SatisfiesGreensCoreOn (doubleSector α) T V M N G Gext a ∧
      ∀ (x : ℝ), x ≠ 0 → ∃ x₀ > |x|, ∀ φ : ℝ → ℂ, ContDiffOn ℝ ⊤ φ (Icc (-x₀) x₀) →
        Tendsto (fun t ↦ ∫ y in (-x₀)..x₀, G t x y * φ y) (𝓝[>] 0) (𝓝 (φ x))

theorem satisfiesGreensAssumptions_def (T : ℝ≥0∞) (V : ℝ → ℝ → ℂ)
    (M N : Matrix (Fin 2) (Fin 2) ℂ) (G : ℝ → ℝ → ℝ → ℂ) :
    SatisfiesGreensAssumptions T V M N G ↔
      ∃ α ∈ Ioo (0 : ℝ) (Real.pi / 2), ∃ Gext : ℝ → ℝ → ℂ → ℂ, ∃ a : ℝ → ℝ,
        SatisfiesGreensCoreOn (doubleSector α) T V M N G Gext a ∧
          ∀ (x : ℝ), x ≠ 0 → ∃ x₀ > |x|, ∀ φ : ℝ → ℂ, ContDiffOn ℝ ⊤ φ (Icc (-x₀) x₀) →
            Tendsto (fun t ↦ ∫ y in (-x₀)..x₀, G t x y * φ y) (𝓝[>] 0) (𝓝 (φ x)) := by rfl

/-- Hypotheses of Corollary 3.4 at fixed geometric parameters `α ∈ (0, π / 2)` and `h > 0` on
`D_{α,h}`, replacing the test-function initial limit (3.8) by the diagonal asymptotic
`lim_{t → 0^+} G(t, x, x) / √a(t) = 1 / √(i π)`. -/
def SatisfiesEasyGreensAssumptionsAt (α h : ℝ) (T : ℝ≥0∞) (V : ℝ → ℝ → ℂ)
    (M N : Matrix (Fin 2) (Fin 2) ℂ) (G : ℝ → ℝ → ℝ → ℂ) : Prop :=
  α ∈ Ioo (0 : ℝ) (Real.pi / 2) ∧ 0 < h ∧
    ∃ Gext : ℝ → ℝ → ℂ → ℂ, ∃ a : ℝ → ℝ,
      SatisfiesGreensCoreOn (extendedSector α h) T V M N G Gext a ∧
        ∀ (x : ℝ), x ≠ 0 → Tendsto (fun t ↦ G t x x / (Real.sqrt (a t) : ℂ)) (𝓝[>] 0)
          (𝓝 (((Complex.I * (Real.pi : ℂ)) ^ (1 / 2 : ℂ))⁻¹))

theorem satisfiesEasyGreensAssumptionsAt_def (α h : ℝ) (T : ℝ≥0∞) (V : ℝ → ℝ → ℂ)
    (M N : Matrix (Fin 2) (Fin 2) ℂ) (G : ℝ → ℝ → ℝ → ℂ) :
    SatisfiesEasyGreensAssumptionsAt α h T V M N G ↔
      α ∈ Ioo (0 : ℝ) (Real.pi / 2) ∧ 0 < h ∧
        ∃ Gext : ℝ → ℝ → ℂ → ℂ, ∃ a : ℝ → ℝ,
          SatisfiesGreensCoreOn (extendedSector α h) T V M N G Gext a ∧
            ∀ (x : ℝ), x ≠ 0 → Tendsto (fun t ↦ G t x x / (Real.sqrt (a t) : ℂ)) (𝓝[>] 0)
              (𝓝 (((Complex.I * (Real.pi : ℂ)) ^ (1 / 2 : ℂ))⁻¹)) := by rfl

/-- Existential form of the simplified Green's function hypotheses of Corollary 3.4. -/
def SatisfiesEasyGreensAssumptions (T : ℝ≥0∞) (V : ℝ → ℝ → ℂ)
    (M N : Matrix (Fin 2) (Fin 2) ℂ) (G : ℝ → ℝ → ℝ → ℂ) : Prop :=
  ∃ α h : ℝ, SatisfiesEasyGreensAssumptionsAt α h T V M N G

theorem satisfiesEasyGreensAssumptions_def (T : ℝ≥0∞) (V : ℝ → ℝ → ℂ)
    (M N : Matrix (Fin 2) (Fin 2) ℂ) (G : ℝ → ℝ → ℝ → ℂ) :
    SatisfiesEasyGreensAssumptions T V M N G ↔
      ∃ α h : ℝ, SatisfiesEasyGreensAssumptionsAt α h T V M N G := by rfl

/-! ### Entire functions of exponential growth order `q` (`𝒜_q(ℂ)`) and wave functions -/

/-- Predicate that `F : ℂ → ℂ` is entire and has exponential growth of order `q`:
`∃ A, B ≥ 0, ∀ z ∈ ℂ, ‖F z‖ ≤ A * exp (B * ‖z‖ ^ q)`. -/
def IsExpGrowthEntire (q : ℝ) (F : ℂ → ℂ) : Prop :=
  Differentiable ℂ F ∧ ∃ A ≥ (0 : ℝ), ∃ B ≥ (0 : ℝ), ∀ z : ℂ, ‖F z‖ ≤ A * Real.exp (B * ‖z‖ ^ q)

theorem isExpGrowthEntire_def (q : ℝ) (F : ℂ → ℂ) :
    IsExpGrowthEntire q F ↔
      Differentiable ℂ F ∧
        ∃ A ≥ (0 : ℝ), ∃ B ≥ (0 : ℝ), ∀ z : ℂ, ‖F z‖ ≤ A * Real.exp (B * ‖z‖ ^ q) := by rfl

/-- Definition 3.2 (`defi_Ap`): the `ℂ`-subalgebra `𝒜_q(ℂ)` of entire functions with exponential
growth of order `q > 0`. -/
def expGrowthEntireSpace (q : ℝ) : Subalgebra ℂ (ℂ → ℂ) where
  carrier := {F : ℂ → ℂ | IsExpGrowthEntire q F}
  mul_mem' := by
    rintro F₁ F₂ ⟨hd₁, A₁, hA₁, B₁, hB₁, hb₁⟩ ⟨hd₂, A₂, hA₂, B₂, hB₂, hb₂⟩
    refine ⟨hd₁.mul hd₂, A₁ * A₂, mul_nonneg hA₁ hA₂, B₁ + B₂, add_nonneg hB₁ hB₂, fun z ↦ ?_⟩
    calc
      ‖(F₁ * F₂) z‖ = ‖F₁ z‖ * ‖F₂ z‖ := norm_mul _ _
      _ ≤ (A₁ * Real.exp (B₁ * ‖z‖ ^ q)) * (A₂ * Real.exp (B₂ * ‖z‖ ^ q)) :=
        mul_le_mul (hb₁ z) (hb₂ z) (norm_nonneg _)
          (mul_nonneg hA₁ (Real.exp_nonneg _))
      _ = A₁ * A₂ * Real.exp ((B₁ + B₂) * ‖z‖ ^ q) := by
        rw [add_mul, Real.exp_add]; ring
  one_mem' := ⟨differentiable_const 1, 1, zero_le_one, 0, le_rfl, fun z ↦ by simp⟩
  add_mem' := by
    rintro F₁ F₂ ⟨hd₁, A₁, hA₁, B₁, hB₁, hb₁⟩ ⟨hd₂, A₂, hA₂, B₂, hB₂, hb₂⟩
    refine ⟨hd₁.add hd₂, A₁ + A₂, add_nonneg hA₁ hA₂, max B₁ B₂, le_max_of_le_left hB₁,
      fun z ↦ ?_⟩
    have hz : 0 ≤ ‖z‖ ^ q := Real.rpow_nonneg (norm_nonneg z) q
    have he₁ : Real.exp (B₁ * ‖z‖ ^ q) ≤ Real.exp (max B₁ B₂ * ‖z‖ ^ q) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left _ _) hz)
    have he₂ : Real.exp (B₂ * ‖z‖ ^ q) ≤ Real.exp (max B₁ B₂ * ‖z‖ ^ q) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_right _ _) hz)
    calc
      ‖(F₁ + F₂) z‖ ≤ ‖F₁ z‖ + ‖F₂ z‖ := norm_add_le _ _
      _ ≤ A₁ * Real.exp (B₁ * ‖z‖ ^ q) + A₂ * Real.exp (B₂ * ‖z‖ ^ q) :=
        add_le_add (hb₁ z) (hb₂ z)
      _ ≤ A₁ * Real.exp (max B₁ B₂ * ‖z‖ ^ q) + A₂ * Real.exp (max B₁ B₂ * ‖z‖ ^ q) :=
        add_le_add (mul_le_mul_of_nonneg_left he₁ hA₁) (mul_le_mul_of_nonneg_left he₂ hA₂)
      _ = (A₁ + A₂) * Real.exp (max B₁ B₂ * ‖z‖ ^ q) := by ring
  zero_mem' := ⟨differentiable_const 0, 0, le_rfl, 0, le_rfl, fun z ↦ by simp⟩
  algebraMap_mem' c := ⟨differentiable_const c, ‖c‖, norm_nonneg c, 0, le_rfl, fun z ↦ by simp⟩

@[simp]
theorem mem_expGrowthEntireSpace_iff {q : ℝ} {F : ℂ → ℂ} :
    F ∈ expGrowthEntireSpace q ↔ IsExpGrowthEntire q F := by rfl

/-- Convergence `F_n → F_0` in `𝒜_q(ℂ)` (Definition 3.2, Eq. 3.11), stated via the extended
nonnegative supremum `⨆ z : ℂ, ENNReal.ofReal (‖F_n z - F_0 z‖ * exp (-B * ‖z‖ ^ q)) → 0` so
unbounded differences never collapse to `0`. -/
def TendstoInExpGrowthEntire (q : ℝ) (F : ℕ → ℂ → ℂ) (F₀ : ℂ → ℂ) : Prop :=
  (∀ n, F n ∈ expGrowthEntireSpace q) ∧ F₀ ∈ expGrowthEntireSpace q ∧
    ∃ B ≥ (0 : ℝ), Tendsto
      (fun n : ℕ ↦ ⨆ z : ℂ, ENNReal.ofReal (‖F n z - F₀ z‖ * Real.exp (-B * ‖z‖ ^ q)))
      atTop (𝓝 (0 : ℝ≥0∞))

theorem tendstoInExpGrowthEntire_def (q : ℝ) (F : ℕ → ℂ → ℂ) (F₀ : ℂ → ℂ) :
    TendstoInExpGrowthEntire q F F₀ ↔
      (∀ n, F n ∈ expGrowthEntireSpace q) ∧ F₀ ∈ expGrowthEntireSpace q ∧
        ∃ B ≥ (0 : ℝ), Tendsto
          (fun n : ℕ ↦ ⨆ z : ℂ, ENNReal.ofReal (‖F n z - F₀ z‖ * Real.exp (-B * ‖z‖ ^ q)))
          atTop (𝓝 (0 : ℝ≥0∞)) := by rfl

/-- Quantitative `ε`-characterization of `TendstoInExpGrowthEntire`. -/
theorem tendstoInExpGrowthEntire_iff_forall_eps {q : ℝ} {F : ℕ → ℂ → ℂ} {F₀ : ℂ → ℂ} :
    TendstoInExpGrowthEntire q F F₀ ↔
      (∀ n, F n ∈ expGrowthEntireSpace q) ∧ F₀ ∈ expGrowthEntireSpace q ∧
        ∃ B ≥ (0 : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ z : ℂ,
          ‖F n z - F₀ z‖ ≤ ε * Real.exp (B * ‖z‖ ^ q) := by
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ exists_congr fun B ↦
    and_congr_right fun _ ↦ ?_
  rw [ENNReal.tendsto_nhds_zero]
  constructor
  · intro h ε hε
    filter_upwards [h (ENNReal.ofReal ε) (ENNReal.ofReal_pos.mpr hε)] with n hn z
    have hz : ENNReal.ofReal (‖F n z - F₀ z‖ * Real.exp (-B * ‖z‖ ^ q)) ≤ ENNReal.ofReal ε :=
      (le_iSup _ z).trans hn
    have hle : ‖F n z - F₀ z‖ * Real.exp (-B * ‖z‖ ^ q) ≤ ε :=
      (ENNReal.ofReal_le_ofReal_iff hε.le).mp hz
    calc
      ‖F n z - F₀ z‖ = ‖F n z - F₀ z‖ * Real.exp (-B * ‖z‖ ^ q) * Real.exp (B * ‖z‖ ^ q) := by
        rw [mul_assoc, ← Real.exp_add]; simp
      _ ≤ ε * Real.exp (B * ‖z‖ ^ q) :=
        mul_le_mul_of_nonneg_right hle (Real.exp_nonneg _)
  · intro h δ hδ
    set ε : ℝ := (min δ 1).toReal / 2
    have hmin_pos : 0 < min δ 1 := lt_min hδ zero_lt_one
    have hmin_ne : min δ 1 ≠ ⊤ := (min_le_right δ 1).trans_lt ENNReal.one_lt_top |>.ne
    have hε : 0 < ε := half_pos (ENNReal.toReal_pos hmin_pos.ne' hmin_ne)
    filter_upwards [h ε hε] with n hn
    refine iSup_le fun z ↦ ?_
    have hle : ‖F n z - F₀ z‖ * Real.exp (-B * ‖z‖ ^ q) ≤ ε := by
      calc
        ‖F n z - F₀ z‖ * Real.exp (-B * ‖z‖ ^ q) ≤
            (ε * Real.exp (B * ‖z‖ ^ q)) * Real.exp (-B * ‖z‖ ^ q) :=
          mul_le_mul_of_nonneg_right (hn z) (Real.exp_nonneg _)
        _ = ε := by rw [mul_assoc, ← Real.exp_add]; simp
    calc
      ENNReal.ofReal (‖F n z - F₀ z‖ * Real.exp (-B * ‖z‖ ^ q)) ≤ ENNReal.ofReal ε :=
        ENNReal.ofReal_le_ofReal hle
      _ ≤ ENNReal.ofReal (min δ 1).toReal :=
        ENNReal.ofReal_le_ofReal (by dsimp [ε]; linarith [@ENNReal.toReal_nonneg (min δ 1)])
      _ = min δ 1 := ENNReal.ofReal_toReal hmin_ne
      _ ≤ δ := min_le_left _ _

/-- Predicate that the Gaussian-regularized Green's integral
`∫_ℝ e^{-ε y^2} G(t, x, y) F(y) dy` is integrable for small `ε > 0` and converges to `L` as
`ε → 0^+` (`main.tex:382`, `Eq_Psi`). -/
def HasWaveFunctionLimit (G : ℝ → ℝ → ℝ → ℂ) (F : ℂ → ℂ) (t x : ℝ) (L : ℂ) : Prop :=
  (∀ᶠ ε : ℝ in 𝓝[>] 0,
    Integrable (fun y : ℝ ↦ (Real.exp (-ε * y ^ 2) : ℂ) * G t x y * F (y : ℂ))) ∧
    Tendsto (fun ε : ℝ ↦ ∫ y : ℝ, (Real.exp (-ε * y ^ 2) : ℂ) * G t x y * F (y : ℂ))
      (𝓝[>] 0) (𝓝 L)

theorem hasWaveFunctionLimit_def (G : ℝ → ℝ → ℝ → ℂ) (F : ℂ → ℂ) (t x : ℝ) (L : ℂ) :
    HasWaveFunctionLimit G F t x L ↔
      (∀ᶠ ε : ℝ in 𝓝[>] 0,
        Integrable (fun y : ℝ ↦ (Real.exp (-ε * y ^ 2) : ℂ) * G t x y * F (y : ℂ))) ∧
        Tendsto (fun ε : ℝ ↦ ∫ y : ℝ, (Real.exp (-ε * y ^ 2) : ℂ) * G t x y * F (y : ℂ))
          (𝓝[>] 0) (𝓝 L) := by rfl

/-- The Schrödinger wave function `Ψ(t, x; F) = lim_{ε → 0^+} ∫_ℝ e^{-ε y^2} G(t, x, y) F(y) dy`. -/
def waveFunction (G : ℝ → ℝ → ℝ → ℂ) (F : ℂ → ℂ) (t x : ℝ) : ℂ :=
  limUnder (𝓝[>] (0 : ℝ))
    (fun ε : ℝ ↦ ∫ y : ℝ, (Real.exp (-ε * y ^ 2) : ℂ) * G t x y * F (y : ℂ))

theorem waveFunction_def (G : ℝ → ℝ → ℝ → ℂ) (F : ℂ → ℂ) (t x : ℝ) :
    waveFunction G F t x =
      limUnder (𝓝[>] (0 : ℝ))
        (fun ε : ℝ ↦ ∫ y : ℝ, (Real.exp (-ε * y ^ 2) : ℂ) * G t x y * F (y : ℂ)) := by rfl

theorem HasWaveFunctionLimit.waveFunction_eq {G : ℝ → ℝ → ℝ → ℂ} {F : ℂ → ℂ} {t x : ℝ} {L : ℂ}
    (h : HasWaveFunctionLimit G F t x L) : waveFunction G F t x = L :=
  h.2.limUnder_eq

/-! ### Supershift property and Aharonov–Berry superoscillations -/

/-- Finite linear combination `Φ_n(s) = ∑_{l=0}^n C_l(n) φ_{κ_l(n)}(s)` in Definition 4.1. -/
def supershiftCombo {X : Type*} (φ : ℂ → X → ℂ) (C : ℕ → ℕ → ℂ) (κ : ℕ → ℕ → ℂ)
    (n : ℕ) (s : X) : ℂ :=
  ∑ l ∈ Finset.range (n + 1), C n l * φ (κ n l) s

@[simp]
theorem supershiftCombo_apply {X : Type*} (φ : ℂ → X → ℂ) (C : ℕ → ℕ → ℂ) (κ : ℕ → ℕ → ℂ)
    (n : ℕ) (s : X) :
    supershiftCombo φ C κ n s = ∑ l ∈ Finset.range (n + 1), C n l * φ (κ n l) s := by rfl

/-- Definition 4.1 (`defi_Supershift`): for `𝒰 ⊊ 𝒪 ⊆ ℂ` and a metric space `X`, the sequence
`Φ_n(s) = ∑_{l=0}^n C_l(n) φ_{κ_l(n)}(s)` with `κ_l(n) ∈ 𝒰` admits a supershift if there exists
`κ₀ ∈ 𝒪 \ 𝒰` such that `Φ_n → φ_{κ₀}` uniformly on compact subsets of `X`. -/
def AdmitsSupershift {X : Type*} [MetricSpace X] (O U : Set ℂ) (φ : ℂ → X → ℂ)
    (C : ℕ → ℕ → ℂ) (κ : ℕ → ℕ → ℂ) : Prop :=
  U ⊂ O ∧ (∀ n, ∀ l ≤ n, κ n l ∈ U) ∧
    ∃ κ₀ ∈ O \ U, ∀ K : Set X, IsCompact K →
      TendstoUniformlyOn (supershiftCombo φ C κ) (φ κ₀) atTop K

theorem admitsSupershift_def {X : Type*} [MetricSpace X] (O U : Set ℂ) (φ : ℂ → X → ℂ)
    (C : ℕ → ℕ → ℂ) (κ : ℕ → ℕ → ℂ) :
    AdmitsSupershift O U φ C κ ↔
      U ⊂ O ∧ (∀ n, ∀ l ≤ n, κ n l ∈ U) ∧
        ∃ κ₀ ∈ O \ U, ∀ K : Set X, IsCompact K →
          TendstoUniformlyOn (supershiftCombo φ C κ) (φ κ₀) atTop K := by rfl

/-- Binomial coefficients `C_j(n) = C(n, j) ((1 + k)/2)^{n-j} ((1 - k)/2)^j` of the standard
Aharonov–Berry superoscillating sequence (`Eq_Example_coefficients`). -/
def aharonovBerryCoeff (k : ℝ) (n j : ℕ) : ℂ :=
  (Nat.choose n j : ℂ) * (((1 + k) / 2 : ℝ) : ℂ) ^ (n - j) * (((1 - k) / 2 : ℝ) : ℂ) ^ j

theorem aharonovBerryCoeff_def (k : ℝ) (n j : ℕ) :
    aharonovBerryCoeff k n j =
      (Nat.choose n j : ℂ) * (((1 + k) / 2 : ℝ) : ℂ) ^ (n - j) *
        (((1 - k) / 2 : ℝ) : ℂ) ^ j := by rfl

/-- Frequencies `k_j(n) = 1 - 2 j / n` (and `0` for `n = 0`) of the Aharonov–Berry sequence,
all lying in `[-1, 1]` for `j ≤ n`. -/
def aharonovBerryFreq (n j : ℕ) : ℝ :=
  if n = 0 then 0 else 1 - (2 * (j : ℝ)) / (n : ℝ)

theorem aharonovBerryFreq_def (n j : ℕ) :
    aharonovBerryFreq n j = if n = 0 then 0 else 1 - (2 * (j : ℝ)) / (n : ℝ) := by rfl

/-- Standard Aharonov–Berry superoscillating sequence
`F_n(z) = (cos(z / n) + i k sin(z / n))^n` (`F_0(z) = 1`, `main.tex:70-76`). -/
def aharonovBerrySeq (k : ℝ) (n : ℕ) (z : ℂ) : ℂ :=
  if n = 0 then 1
  else (Complex.cos (z / (n : ℂ)) + Complex.I * (k : ℂ) * Complex.sin (z / (n : ℂ))) ^ n

theorem aharonovBerrySeq_def (k : ℝ) (n : ℕ) (z : ℂ) :
    aharonovBerrySeq k n z =
      if n = 0 then 1
      else (Complex.cos (z / (n : ℂ)) + Complex.I * (k : ℂ) * Complex.sin (z / (n : ℂ))) ^ n :=
  by rfl

/-! ### Step and sign helpers -/

/-- Heaviside step function `Θ(u) = 1` for `u > 0` and `0` otherwise. -/
def heavisideStep (u : ℝ) : ℝ :=
  if 0 < u then 1 else 0

theorem heavisideStep_def (u : ℝ) : heavisideStep u = if 0 < u then 1 else 0 := by rfl

@[simp]
theorem heavisideStep_of_pos {u : ℝ} (hu : 0 < u) : heavisideStep u = 1 := by
  simp [heavisideStep, hu]

@[simp]
theorem heavisideStep_of_nonpos {u : ℝ} (hu : u ≤ 0) : heavisideStep u = 0 := by
  simp [heavisideStep, not_lt.mpr hu]

/-- Real sign function `sgn(u) ∈ {-1, 0, 1}`. -/
def realSign (u : ℝ) : ℝ :=
  if 0 < u then 1 else if u < 0 then -1 else 0

theorem realSign_def (u : ℝ) :
    realSign u = if 0 < u then 1 else if u < 0 then -1 else 0 := by rfl

@[simp]
theorem realSign_of_pos {u : ℝ} (hu : 0 < u) : realSign u = 1 := by
  simp [realSign, hu]

@[simp]
theorem realSign_of_neg {u : ℝ} (hu : u < 0) : realSign u = -1 := by
  simp [realSign, not_lt.mpr hu.le, hu]

@[simp]
theorem realSign_zero : realSign 0 = 0 := by simp [realSign]

end Papers.arxiv_2203_10055
