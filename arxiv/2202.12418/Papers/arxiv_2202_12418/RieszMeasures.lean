module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Natalia Zorii, "On the role of the point at
   infinity in Deny's principle of positivity of mass for Riesz potentials",
   arXiv:2202.12418 (v1), https://arxiv.org/abs/2202.12418. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Topology.Semicontinuity.Basic
public import TauCeti.MeasureTheory.Integral.RieszMarkovKakutani.Signed

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.Metrizable.Urysohn
import TauCeti.MeasureTheory.Integral.RieszPotential

/-!
# Riesz Potentials of Radon Measures, Vague Convergence, and Classical Positivity of Mass

This module develops the measure-theoretic foundation for $\alpha$-Riesz potential theory on
$\mathbb{R}^n$ (`EuclideanSpace ℝ (Fin n)`) in Lean with standard axioms:
1. **Riesz kernel, potential, and mutual/self energy**: $\kappa_\alpha(x,y) = \|x - y\|^{\alpha-n}$,
   joint continuity and symmetry, lower semicontinuity of $\kappa_\alpha \mu$, and mutual/self
   energies $\kappa_\alpha(\mu, \nu)$ and $\kappa_\alpha(\mu, \mu)$.
2. **Admissible positive Radon cone $\mathfrak{M}^+$ and concentration $\mathfrak{M}^+_A$**:
   equivalence of admissibility with $\int_{\|y\| > 1} \|y\|^{\alpha - n}\,d\mu(y) < \infty$ for
   $0 < \alpha < n$, almost-everywhere finiteness of $\kappa_\alpha \mu$, and measure concentration.
3. **Vague convergence and upward-directed monotone convergence**: Radon vague-limit uniqueness,
   vague closedness of $\mathfrak{M}^+_F$ for closed $F$, vague lower semicontinuity of total mass,
   potential, and energy, and Bourbaki's monotone convergence theorem for upward-directed families
   of lower semicontinuous `ℝ≥0∞`-valued functions.
4. **Signed Radon space $\mathfrak{M}$**: order-bounded linear functionals on
   $C_c(\mathbb{R}^n, \mathbb{R})$ with the Hausdorff vague topology, Riesz–Markov–Kakutani Jordan
   decomposition, Riesz-admissible submodule, and `EReal`-valued signed Riesz potential.
5. **Deny's classical principle of positivity of mass**: $\kappa_\alpha \mu \le \kappa_\alpha \nu$
   Lebesgue almost everywhere (or everywhere) on $\mathbb{R}^n$ implies
   $\mu(\mathbb{R}^n) \le \nu(\mathbb{R}^n)$ for $0 < \alpha < n$.

## Main declarations
* `Papers.arxiv_2202_12418.rieszKernel`, `Papers.arxiv_2202_12418.rieszPotential`,
  `Papers.arxiv_2202_12418.rieszMutualEnergy`, `Papers.arxiv_2202_12418.rieszEnergy`
* `Papers.arxiv_2202_12418.IsRieszAdmissible`, `Papers.arxiv_2202_12418.IsConcentratedOn`,
  `Papers.arxiv_2202_12418.isRieszAdmissible_iff_farField_lintegral_lt_top`,
  `Papers.arxiv_2202_12418.ae_rieszPotential_lt_top`
* `Papers.arxiv_2202_12418.TendstoVaguely`, `Papers.arxiv_2202_12418.eq_of_tendstoVaguely`,
  `Papers.arxiv_2202_12418.isConcentratedOn_of_tendstoVaguely_of_isClosed`,
  `Papers.arxiv_2202_12418.rieszEnergy_le_liminf_of_tendstoVaguely`,
  `Papers.arxiv_2202_12418.lintegral_iSup_directed_of_lowerSemicontinuous`
* `Papers.arxiv_2202_12418.SignedRadonMeasure`, `Papers.arxiv_2202_12418.rieszSignedSubmodule`,
  `Papers.arxiv_2202_12418.rieszSignedPotential`
* `Papers.arxiv_2202_12418.measure_univ_le_of_rieszPotential_le_ae`,
  `Papers.arxiv_2202_12418.measure_univ_le_of_rieszPotential_le`

## Source correspondence
* Section 1, `\label{intr}` and Eq. `\label{main}`: `rieszKernel`, `rieszPotential`,
  `IsRieszAdmissible`, `isRieszAdmissible_iff_farField_lintegral_lt_top`,
  `ae_rieszPotential_lt_top`, `lintegral_one_add_norm_rpow_lt_top`
* Section 1, Theorem `\label{th-fz}` and Eq. `\label{FZ1}`:
  `measure_univ_le_of_rieszPotential_le_ae`, `measure_univ_le_of_rieszPotential_le`
* Section 1 (concentration and $\mathfrak{M}$): `IsConcentratedOn`, `SignedRadonMeasure`,
  `rieszSignedSubmodule`, `rieszSignedPotential`
* Section 2, `\label{sec-prel'}`: `rieszMutualEnergy`, `rieszEnergy`, `TendstoVaguely`,
  `lintegral_iSup_directed_of_lowerSemicontinuous`

## Formalization Notes
None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2202_12418

open Filter Function MeasureTheory Metric Set Topology CompactlySupportedContinuousMap
open scoped ENNReal NNReal CompactlySupported

/-! ### 1. Riesz kernel, potential, and mutual/self energy -/

/-- The unnormalized $\alpha$-Riesz kernel $(x, y) \mapsto \|x - y\|^{\alpha - n}$ on
$\mathbb{R}^n$, valued in `ℝ≥0∞`. -/
def rieszKernel (n : ℕ) (α : ℝ) (x y : EuclideanSpace ℝ (Fin n)) : ℝ≥0∞ :=
  ‖x - y‖ₑ ^ (α - (n : ℝ))

theorem rieszKernel_def (n : ℕ) (α : ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    rieszKernel n α x y = ‖x - y‖ₑ ^ (α - (n : ℝ)) := rfl

theorem rieszKernel_comm (n : ℕ) (α : ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    rieszKernel n α x y = rieszKernel n α y x := by
  rw [rieszKernel_def, rieszKernel_def, eNorm_sub_rev]

theorem rieszKernel_diag_eq_top {n : ℕ} {α : ℝ} (hα : α < (n : ℝ))
    (x : EuclideanSpace ℝ (Fin n)) : rieszKernel n α x x = ⊤ := by
  rw [rieszKernel_def, sub_self, eNorm_zero, ENNReal.zero_rpow_of_neg (sub_neg.mpr hα)]

theorem rieszKernel_of_ne {n : ℕ} {α : ℝ} {x y : EuclideanSpace ℝ (Fin n)} (hxy : x ≠ y) :
    rieszKernel n α x y = ENNReal.ofReal (‖x - y‖ ^ (α - (n : ℝ))) := by
  rw [rieszKernel_def, ← ofReal_norm, ENNReal.ofReal_rpow_of_pos (norm_sub_pos_iff.mpr hxy)]

theorem rieszKernel_lt_top_iff {n : ℕ} {α : ℝ} (hα : α < (n : ℝ))
    {x y : EuclideanSpace ℝ (Fin n)} : rieszKernel n α x y < ⊤ ↔ x ≠ y :=
  ⟨fun h hxy ↦ by subst hxy; exact lt_irrefl ⊤ (rieszKernel_diag_eq_top hα x ▸ h),
    fun hxy ↦ rieszKernel_of_ne hxy ▸ ENNReal.ofReal_lt_top⟩

theorem rieszKernel_pos {n : ℕ} {α : ℝ} (hα : α < (n : ℝ))
    (x y : EuclideanSpace ℝ (Fin n)) : 0 < rieszKernel n α x y := by
  rcases eq_or_ne x y with rfl | hxy
  · exact (rieszKernel_diag_eq_top hα x).symm ▸ ENNReal.zero_lt_top
  · exact rieszKernel_of_ne hxy ▸ ENNReal.ofReal_pos.mpr
      (Real.rpow_pos_of_pos (norm_sub_pos_iff.mpr hxy) _)

/-- The Riesz kernel $(x, y) \mapsto \kappa_\alpha(x, y)$ is jointly continuous into `ℝ≥0∞`. -/
theorem continuous_rieszKernel (n : ℕ) (α : ℝ) :
    Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      rieszKernel n α p.1 p.2) :=
  ENNReal.continuous_rpow_const.comp (continuous_fst.sub continuous_snd).eNorm

/-- The Riesz kernel $(x, y) \mapsto \kappa_\alpha(x, y)$ is jointly Borel measurable. -/
theorem measurable_rieszKernel (n : ℕ) (α : ℝ) :
    Measurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      rieszKernel n α p.1 p.2) := (continuous_rieszKernel n α).measurable

private theorem continuous_rieszKernel_left {n : ℕ} (α : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    Continuous (fun x ↦ rieszKernel n α x y) :=
  ENNReal.continuous_rpow_const.comp (continuous_id.sub continuous_const).eNorm
private theorem continuous_rieszKernel_right {n : ℕ} (α : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    Continuous (rieszKernel n α x) :=
  ENNReal.continuous_rpow_const.comp (continuous_const.sub continuous_id).eNorm
private theorem measurable_rieszKernel_left {n : ℕ} (α : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    Measurable (fun x ↦ rieszKernel n α x y) := (continuous_rieszKernel_left α y).measurable
private theorem measurable_rieszKernel_right {n : ℕ} (α : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    Measurable (rieszKernel n α x) := (continuous_rieszKernel_right α x).measurable

/-- The $\alpha$-Riesz potential $\kappa_\alpha \mu(x) = \int \kappa_\alpha(x, y)\,d\mu(y)$ of a
positive Borel measure $\mu$ on $\mathbb{R}^n$, valued in `ℝ≥0∞`. -/
def rieszPotential (n : ℕ) (α : ℝ) (μ : Measure (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) : ℝ≥0∞ := ∫⁻ y, rieszKernel n α x y ∂μ

theorem rieszPotential_def (n : ℕ) (α : ℝ) (μ : Measure (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) : rieszPotential n α μ x = ∫⁻ y, rieszKernel n α x y ∂μ := rfl
@[simp, grind =] theorem rieszPotential_zero (n : ℕ) (α : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    rieszPotential n α 0 x = 0 := by simp [rieszPotential_def]
@[simp, grind =] theorem rieszPotential_add (n : ℕ) (α : ℝ)
    (μ ν : Measure (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)) :
    rieszPotential n α (μ + ν) x = rieszPotential n α μ x + rieszPotential n α ν x :=
  lintegral_add_measure _ μ ν
@[simp, grind =] theorem rieszPotential_smul (n : ℕ) (α : ℝ) (c : ℝ≥0∞)
    (μ : Measure (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)) :
    rieszPotential n α (c • μ) x = c * rieszPotential n α μ x := by
  rw [rieszPotential_def, lintegral_smul_measure, smul_eq_mul, ← rieszPotential_def]
@[simp, grind =] theorem rieszPotential_dirac (n : ℕ) (α : ℝ) (y x : EuclideanSpace ℝ (Fin n)) :
    rieszPotential n α (Measure.dirac y) x = rieszKernel n α x y :=
  lintegral_dirac' _ (measurable_rieszKernel_right α x)
theorem rieszPotential_mono {n : ℕ} {α : ℝ} {μ ν : Measure (EuclideanSpace ℝ (Fin n))}
    (hμν : μ ≤ ν) (x : EuclideanSpace ℝ (Fin n)) :
    rieszPotential n α μ x ≤ rieszPotential n α ν x := lintegral_mono' hμν le_rfl

/-- For every Borel measure $\mu$, its $\alpha$-Riesz potential $\kappa_\alpha \mu$ is lower
semicontinuous on $\mathbb{R}^n$. -/
theorem lowerSemicontinuous_rieszPotential (n : ℕ) (α : ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin n))) : LowerSemicontinuous (rieszPotential n α μ) := by
  rw [lowerSemicontinuous_iff_le_liminf]
  exact fun x ↦ (lintegral_mono fun y ↦
    (continuous_rieszKernel_left α y).lowerSemicontinuous.le_liminf x).trans
      (lintegral_liminf_le fun x' ↦ measurable_rieszKernel_right α x')

/-- For every Borel measure $\mu$, $\kappa_\alpha \mu$ is Borel measurable. -/
theorem measurable_rieszPotential (n : ℕ) (α : ℝ) (μ : Measure (EuclideanSpace ℝ (Fin n))) :
    Measurable (rieszPotential n α μ) := (lowerSemicontinuous_rieszPotential n α μ).measurable

/-- The mutual $\alpha$-Riesz energy $\kappa_\alpha(\mu, \nu) = \int \kappa_\alpha \nu(x)\,d\mu(x)$
of two positive Borel measures on $\mathbb{R}^n$. -/
def rieszMutualEnergy (n : ℕ) (α : ℝ) (μ ν : Measure (EuclideanSpace ℝ (Fin n))) : ℝ≥0∞ :=
  ∫⁻ x, rieszPotential n α ν x ∂μ

/-- The $\alpha$-Riesz self-energy $\kappa_\alpha(\mu, \mu)$ of a positive Borel measure on
$\mathbb{R}^n$. -/
def rieszEnergy (n : ℕ) (α : ℝ) (μ : Measure (EuclideanSpace ℝ (Fin n))) : ℝ≥0∞ :=
  rieszMutualEnergy n α μ μ

theorem rieszMutualEnergy_def (n : ℕ) (α : ℝ) (μ ν : Measure (EuclideanSpace ℝ (Fin n))) :
    rieszMutualEnergy n α μ ν = ∫⁻ x, rieszPotential n α ν x ∂μ := rfl
theorem rieszEnergy_def (n : ℕ) (α : ℝ) (μ : Measure (EuclideanSpace ℝ (Fin n))) :
    rieszEnergy n α μ = rieszMutualEnergy n α μ μ := rfl
@[simp] theorem rieszMutualEnergy_zero_left (n : ℕ) (α : ℝ)
    (ν : Measure (EuclideanSpace ℝ (Fin n))) : rieszMutualEnergy n α 0 ν = 0 := by
  simp [rieszMutualEnergy_def]
@[simp] theorem rieszMutualEnergy_zero_right (n : ℕ) (α : ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin n))) : rieszMutualEnergy n α μ 0 = 0 := by
  simp [rieszMutualEnergy_def]
@[simp] theorem rieszEnergy_zero (n : ℕ) (α : ℝ) : rieszEnergy n α 0 = 0 := by
  simp [rieszEnergy_def]
theorem rieszMutualEnergy_add_left (n : ℕ) (α : ℝ)
    (μ₁ μ₂ ν : Measure (EuclideanSpace ℝ (Fin n))) :
    rieszMutualEnergy n α (μ₁ + μ₂) ν =
      rieszMutualEnergy n α μ₁ ν + rieszMutualEnergy n α μ₂ ν := lintegral_add_measure _ μ₁ μ₂
theorem rieszMutualEnergy_add_right (n : ℕ) (α : ℝ)
    (μ ν₁ ν₂ : Measure (EuclideanSpace ℝ (Fin n))) :
    rieszMutualEnergy n α μ (ν₁ + ν₂) =
      rieszMutualEnergy n α μ ν₁ + rieszMutualEnergy n α μ ν₂ := by
  simp_rw [rieszMutualEnergy_def, rieszPotential_add]
  exact lintegral_add_left (measurable_rieszPotential n α ν₁) _
theorem rieszMutualEnergy_smul_left (n : ℕ) (α : ℝ) (c : ℝ≥0∞)
    (μ ν : Measure (EuclideanSpace ℝ (Fin n))) :
    rieszMutualEnergy n α (c • μ) ν = c * rieszMutualEnergy n α μ ν := by
  rw [rieszMutualEnergy_def, lintegral_smul_measure, smul_eq_mul, ← rieszMutualEnergy_def]
theorem rieszMutualEnergy_smul_right (n : ℕ) (α : ℝ) (c : ℝ≥0∞)
    (μ ν : Measure (EuclideanSpace ℝ (Fin n))) :
    rieszMutualEnergy n α μ (c • ν) = c * rieszMutualEnergy n α μ ν := by
  simp_rw [rieszMutualEnergy_def, rieszPotential_smul,
    lintegral_const_mul _ (measurable_rieszPotential n α ν)]
theorem rieszMutualEnergy_comm {n : ℕ} {α : ℝ}
    (μ ν : Measure (EuclideanSpace ℝ (Fin n))) [SFinite μ] [SFinite ν] :
    rieszMutualEnergy n α μ ν = rieszMutualEnergy n α ν μ := by
  simp_rw [rieszMutualEnergy_def, rieszPotential_def]
  rw [lintegral_lintegral_swap (measurable_rieszKernel n α).aemeasurable]
  simp_rw [rieszKernel_comm]
theorem rieszMutualEnergy_eq_lintegral_prod {n : ℕ} {α : ℝ}
    (μ ν : Measure (EuclideanSpace ℝ (Fin n))) [SFinite ν] :
    rieszMutualEnergy n α μ ν = ∫⁻ p, rieszKernel n α p.1 p.2 ∂(μ.prod ν) :=
  (lintegral_prod _ (measurable_rieszKernel n α).aemeasurable).symm
theorem rieszEnergy_mono {n : ℕ} {α : ℝ} {μ ν : Measure (EuclideanSpace ℝ (Fin n))}
    (hμν : μ ≤ ν) : rieszEnergy n α μ ≤ rieszEnergy n α ν :=
  (lintegral_mono fun x ↦ rieszPotential_mono hμν x).trans (lintegral_mono' hμν le_rfl)

/-! ### 2. Admissible Radon cone `𝔐⁺`, far-field integrability, and concentration -/

private theorem isLocallyFiniteMeasure_add {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    (μ ν : Measure α) [IsLocallyFiniteMeasure μ] [IsLocallyFiniteMeasure ν] :
    IsLocallyFiniteMeasure (μ + ν) :=
  ⟨fun x ↦
    let ⟨s₁, hs₁, h₁⟩ := μ.finiteAt_nhds x; let ⟨s₂, hs₂, h₂⟩ := ν.finiteAt_nhds x
    ⟨s₁ ∩ s₂, Filter.inter_mem hs₁ hs₂, (_root_.add_apply μ ν (s₁ ∩ s₂)).trans_lt <|
      ENNReal.add_lt_top.mpr ⟨(measure_mono inter_subset_left).trans_lt h₁,
        (measure_mono inter_subset_right).trans_lt h₂⟩⟩⟩
private theorem isLocallyFiniteMeasure_of_le {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    {μ ν : Measure α} [IsLocallyFiniteMeasure μ] (hνμ : ν ≤ μ) : IsLocallyFiniteMeasure ν :=
  ⟨fun x ↦ (μ.finiteAt_nhds x).measure_mono hνμ⟩

/-- A positive Borel measure $\mu$ on $\mathbb{R}^n$ belongs to the Riesz-admissible Radon cone
$\mathfrak{M}^+$ if $\mu$ is locally finite and $\kappa_\alpha \mu$ is not identically $+\infty$. -/
def IsRieszAdmissible (n : ℕ) (α : ℝ) (μ : Measure (EuclideanSpace ℝ (Fin n))) : Prop :=
  IsLocallyFiniteMeasure μ ∧ ∃ x, rieszPotential n α μ x < ⊤

theorem isRieszAdmissible_def (n : ℕ) (α : ℝ) (μ : Measure (EuclideanSpace ℝ (Fin n))) :
    IsRieszAdmissible n α μ = (IsLocallyFiniteMeasure μ ∧ ∃ x, rieszPotential n α μ x < ⊤) := rfl
@[simp, grind =] theorem isRieszAdmissible_iff {n : ℕ} {α : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} :
    IsRieszAdmissible n α μ ↔ IsLocallyFiniteMeasure μ ∧ ∃ x, rieszPotential n α μ x < ⊤ := Iff.rfl
theorem IsRieszAdmissible.isLocallyFiniteMeasure {n : ℕ} {α : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hμ : IsRieszAdmissible n α μ) :
    IsLocallyFiniteMeasure μ := hμ.1
theorem isRieszAdmissible_zero (n : ℕ) (α : ℝ) : IsRieszAdmissible n α 0 :=
  ⟨inferInstance, 0, by simp⟩
theorem IsRieszAdmissible.smul {n : ℕ} {α : ℝ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hμ : IsRieszAdmissible n α μ) {c : ℝ≥0∞} (hc : c ≠ ⊤) : IsRieszAdmissible n α (c • μ) := by
  obtain ⟨_, x₀, hx₀⟩ := hμ
  exact ⟨μ.isLocallyFiniteMeasure_smul hc, x₀,
    rieszPotential_smul n α c μ x₀ ▸ ENNReal.mul_lt_top hc.lt_top hx₀⟩
theorem IsRieszAdmissible.mono {n : ℕ} {α : ℝ} {μ ν : Measure (EuclideanSpace ℝ (Fin n))}
    (hμ : IsRieszAdmissible n α μ) (hνμ : ν ≤ μ) : IsRieszAdmissible n α ν := by
  obtain ⟨_, x₀, hx₀⟩ := hμ
  exact ⟨isLocallyFiniteMeasure_of_le hνμ, x₀, (rieszPotential_mono hνμ x₀).trans_lt hx₀⟩
theorem IsRieszAdmissible.restrict {n : ℕ} {α : ℝ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hμ : IsRieszAdmissible n α μ) (s : Set (EuclideanSpace ℝ (Fin n))) :
    IsRieszAdmissible n α (μ.restrict s) := hμ.mono Measure.restrict_le_self

private theorem setLIntegral_ball_rieszPotential_lt_top {n : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hαn : α < (n : ℝ)) {μ : Measure (EuclideanSpace ℝ (Fin n))}
    [IsLocallyFiniteMeasure μ] (hfar : ∫⁻ y in {y | 1 < ‖y‖}, ‖y‖ₑ ^ (α - (n : ℝ)) ∂μ < ⊤)
    {r : ℝ} (hr : 0 < r) : ∫⁻ x in ball 0 r, rieszPotential n α μ x ∂volume < ⊤ := by
  let E := EuclideanSpace ℝ (Fin n)
  have hn_pos : (0 : ℝ) < (n : ℝ) := hα0.trans hαn
  let M : ℝ := max 1 (2 * r)
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM2r : 2 * r ≤ M := le_max_right _ _
  let B : Set E := closedBall 0 M
  have hB_meas : MeasurableSet B := measurableSet_closedBall
  simp_rw [show ∀ x : E, rieszPotential n α μ x =
    rieszPotential n α (μ.restrict B) x + (∫⁻ y in Bᶜ, rieszKernel n α x y ∂μ) from
    fun x ↦ (lintegral_add_compl (fun y ↦ rieszKernel n α x y) hB_meas).symm]
  rw [lintegral_add_left (measurable_rieszPotential n α (μ.restrict B))]
  refine ENNReal.add_lt_top.mpr ⟨?_, ?_⟩
  · simp_rw [rieszPotential_def]
    rw [lintegral_lintegral_swap (measurable_rieszKernel n α).aemeasurable]
    let κ : ℝ := α / (n : ℝ)
    have hκ0 : 0 < κ := div_pos hα0 hn_pos
    have hκ1 : κ ≤ 1 := (div_le_one hn_pos).mpr hαn.le
    have hexp : (Module.finrank ℝ E : ℝ) * (κ - 1) = α - (n : ℝ) := by
      rw [finrank_euclideanSpace_fin]; dsimp only [κ]; field_simp [hn_pos.ne']
    let C : ℝ≥0∞ := ENNReal.ofReal (κ⁻¹ * volume.real (ball (0 : E) 1) ^ (1 - κ)) *
      volume (ball (0 : E) r) ^ κ
    refine ((lintegral_mono fun y ↦ ?_).trans_eq (setLIntegral_const B C)).trans_lt
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.rpow_lt_top_of_nonneg hκ0.le measure_ball_lt_top.ne))
        (isCompact_closedBall (0 : E) M).measure_lt_top)
    simp_rw [rieszKernel_comm n α _ y, rieszKernel_def, ← hexp]
    exact TauCeti.setLIntegral_enorm_sub_rpow_le hκ0 hκ1 measurableSet_ball y
  · let K : ℝ≥0∞ := ENNReal.ofReal (2 ^ ((n : ℝ) - α)) *
      ∫⁻ y in {y : E | 1 < ‖y‖}, ‖y‖ₑ ^ (α - (n : ℝ)) ∂μ
    refine ((setLIntegral_mono' measurableSet_ball fun x hx ↦ ?_).trans_eq
      (setLIntegral_const _ K)).trans_lt
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfar) measure_ball_lt_top)
    have hxr : ‖x‖ < r := by simpa [mem_ball_zero_iff] using hx
    have hsub : Bᶜ ⊆ {y : E | 1 < ‖y‖} := fun y hy ↦
      hM1.trans_lt (by simpa [B, mem_closedBall_zero_iff] using hy)
    refine ((setLIntegral_mono' hB_meas.compl fun y hy ↦ ?_).trans_eq
      (lintegral_const_mul' (ENNReal.ofReal (2 ^ ((n : ℝ) - α)))
        (fun y : E ↦ ‖y‖ₑ ^ (α - (n : ℝ))) ENNReal.ofReal_ne_top)).trans
      (mul_le_mul_right (lintegral_mono_set hsub) _)
    have hyM : M < ‖y‖ := by simpa [B, mem_closedBall_zero_iff] using hy
    have hy_pos : 0 < ‖y‖ := (zero_lt_one.trans_le hM1).trans hyM
    have hxy_half : ‖y‖ / 2 ≤ ‖x - y‖ := by
      have := norm_sub_rev x y ▸ norm_sub_norm_le y x; linarith
    have hxy_ne : x ≠ y := fun h_eq ↦ by rw [h_eq, sub_self, norm_zero] at hxy_half; linarith
    rw [rieszKernel_of_ne hxy_ne, ← ofReal_norm, ENNReal.ofReal_rpow_of_pos hy_pos,
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal
      ((Real.rpow_le_rpow_of_nonpos (half_pos hy_pos) hxy_half
        (sub_nonpos.mpr hαn.le)).trans_eq ?_)
    rw [div_eq_mul_inv, Real.mul_rpow hy_pos.le (by norm_num), Real.inv_rpow (by norm_num),
      ← Real.rpow_neg (by norm_num), neg_sub, mul_comm]

/-- For $0 < \alpha < n$, a locally finite measure $\mu$ on $\mathbb{R}^n$ belongs to
$\mathfrak{M}^+$ if and only if $\int_{\|y\| > 1} \|y\|^{\alpha - n}\,d\mu(y) < \infty$. -/
theorem isRieszAdmissible_iff_farField_lintegral_lt_top {n : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hαn : α < (n : ℝ)) (μ : Measure (EuclideanSpace ℝ (Fin n)))
    [IsLocallyFiniteMeasure μ] :
    IsRieszAdmissible n α μ ↔ ∫⁻ y in {y | 1 < ‖y‖}, ‖y‖ₑ ^ (α - (n : ℝ)) ∂μ < ⊤ := by
  let E := EuclideanSpace ℝ (Fin n)
  refine ⟨fun ⟨_, x₀, hx₀⟩ ↦ ?_, fun hfar ↦ ⟨inferInstance, ?_⟩⟩
  · let R : ℝ := max 1 (2 * ‖x₀‖)
    have hR1 : 1 ≤ R := le_max_left _ _
    have hR2 : 2 * ‖x₀‖ ≤ R := le_max_right _ _
    let S₁ : Set E := {y | 1 < ‖y‖ ∧ ‖y‖ ≤ R}
    let S₂ : Set E := {y | R < ‖y‖}
    have hS₁_meas : MeasurableSet S₁ :=
      (isOpen_lt continuous_const continuous_norm).measurableSet.inter
        (isClosed_le continuous_norm continuous_const).measurableSet
    have hS₂_meas : MeasurableSet S₂ := (isOpen_lt continuous_const continuous_norm).measurableSet
    have hunion : {y : E | 1 < ‖y‖} = S₁ ∪ S₂ := by
      ext y; simp only [S₁, S₂, Set.mem_ofPred_eq, mem_union]
      exact ⟨fun h ↦ (le_or_gt ‖y‖ R).imp (fun hle ↦ ⟨h, hle⟩) id,
        fun h ↦ h.elim And.left (hR1.trans_lt)⟩
    rw [hunion]
    refine (lintegral_union_le _ S₁ S₂).trans_lt (ENNReal.add_lt_top.mpr ⟨?_, ?_⟩)
    · refine ((setLIntegral_mono' hS₁_meas (g := fun _ ↦ (1 : ℝ≥0∞)) fun y hy ↦ ?_).trans_eq
        (setLIntegral_one S₁)).trans_lt
        ((measure_mono (μ := μ) (t := closedBall (0 : E) R) fun y (hy : y ∈ S₁) ↦ by
            simpa [mem_closedBall_zero_iff] using hy.2)
          |>.trans_lt (isCompact_closedBall (0 : E) R).measure_lt_top)
      have hy0 : 0 < ‖y‖ := zero_lt_one.trans hy.1
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_pos hy0, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal
        (by simpa using Real.rpow_le_rpow_of_nonpos zero_lt_one hy.1.le (sub_nonpos.mpr hαn.le))
    · refine ((setLIntegral_mono' hS₂_meas fun y (hy : R < ‖y‖) ↦ ?_).trans_eq
        (lintegral_const_mul' (ENNReal.ofReal ((3 / 2 : ℝ) ^ ((n : ℝ) - α)))
          (fun y ↦ rieszKernel n α x₀ y) ENNReal.ofReal_ne_top)).trans_lt
        ((mul_le_mul_right (lintegral_mono' Measure.restrict_le_self le_rfl) _).trans_lt
          (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hx₀))
      have hy_pos : 0 < ‖y‖ := (zero_lt_one.trans_le hR1).trans hy
      have hxy_le : ‖x₀ - y‖ ≤ (3 / 2 : ℝ) * ‖y‖ := by have := norm_sub_le x₀ y; linarith
      by_cases hxy : x₀ = y
      · subst hxy; rw [rieszKernel_diag_eq_top hαn, ENNReal.mul_top (by positivity)]; exact le_top
      · rw [rieszKernel_of_ne hxy, ← ofReal_norm, ENNReal.ofReal_rpow_of_pos hy_pos,
          ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hpow := Real.rpow_le_rpow_of_nonpos (norm_sub_pos_iff.mpr hxy) hxy_le
          (sub_nonpos.mpr hαn.le)
        calc ‖y‖ ^ (α - (n : ℝ))
            = (3 / 2 : ℝ) ^ ((n : ℝ) - α) * ((3 / 2 : ℝ) * ‖y‖) ^ (α - (n : ℝ)) := by
              rw [Real.mul_rpow (by norm_num) hy_pos.le, ← mul_assoc,
                ← Real.rpow_add (by norm_num), sub_add_sub_cancel, sub_self, Real.rpow_zero,
                one_mul]
          _ ≤ (3 / 2 : ℝ) ^ ((n : ℝ) - α) * ‖x₀ - y‖ ^ (α - (n : ℝ)) :=
              mul_le_mul_of_nonneg_left hpow (by positivity)
  · have hpos : 0 < (volume.restrict (ball (0 : E) 1)) univ := by
      rw [Measure.restrict_apply_univ]; exact measure_ball_pos volume (0 : E) one_pos
    have : NeZero (volume.restrict (ball (0 : E) 1)) :=
      ⟨fun h0 ↦ hpos.ne' (by rw [h0]; simp)⟩
    exact (ae_lt_top (measurable_rieszPotential n α μ)
      (setLIntegral_ball_rieszPotential_lt_top hα0 hαn hfar one_pos).ne).exists

theorem IsRieszAdmissible.add {n : ℕ} {α : ℝ} (hα0 : 0 < α) (hαn : α < (n : ℝ))
    {μ ν : Measure (EuclideanSpace ℝ (Fin n))}
    (hμ : IsRieszAdmissible n α μ) (hν : IsRieszAdmissible n α ν) :
    IsRieszAdmissible n α (μ + ν) := by
  have := hμ.isLocallyFiniteMeasure; have := hν.isLocallyFiniteMeasure
  have : IsLocallyFiniteMeasure (μ + ν) := isLocallyFiniteMeasure_add μ ν
  rw [isRieszAdmissible_iff_farField_lintegral_lt_top hα0 hαn, Measure.restrict_add,
    lintegral_add_measure]
  exact ENNReal.add_lt_top.mpr
    ⟨(isRieszAdmissible_iff_farField_lintegral_lt_top hα0 hαn μ).mp hμ,
      (isRieszAdmissible_iff_farField_lintegral_lt_top hα0 hαn ν).mp hν⟩

/-- For $0 < \alpha < n$, the Riesz potential of any $\mu \in \mathfrak{M}^+$ is finite Lebesgue
almost everywhere on $\mathbb{R}^n$. -/
theorem ae_rieszPotential_lt_top {n : ℕ} {α : ℝ} (hα0 : 0 < α) (hαn : α < (n : ℝ))
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hμ : IsRieszAdmissible n α μ) :
    ∀ᵐ x ∂volume, rieszPotential n α μ x < ⊤ := by
  have := hμ.isLocallyFiniteMeasure
  have hfar := (isRieszAdmissible_iff_farField_lintegral_lt_top hα0 hαn μ).mp hμ
  have hunion : (⋃ k : ℕ, ball (0 : EuclideanSpace ℝ (Fin n)) ((k : ℝ) + 1)) = univ :=
    eq_univ_of_forall fun x ↦ mem_iUnion.mpr <|
      let ⟨k, hk⟩ := exists_nat_gt ‖x‖
      ⟨k, by simpa [mem_ball_zero_iff] using hk.trans (by linarith)⟩
  rw [← Measure.restrict_univ (μ := volume), ← hunion, ae_restrict_iUnion_iff]
  exact fun k ↦ ae_lt_top (measurable_rieszPotential n α μ)
    (setLIntegral_ball_rieszPotential_lt_top hα0 hαn hfar (by positivity)).ne

theorem isRieszAdmissible_of_isFiniteMeasure {n : ℕ} {α : ℝ} (hα0 : 0 < α) (hαn : α < (n : ℝ))
    (μ : Measure (EuclideanSpace ℝ (Fin n))) [IsFiniteMeasure μ] : IsRieszAdmissible n α μ := by
  rw [isRieszAdmissible_iff_farField_lintegral_lt_top hα0 hαn]
  refine ((setLIntegral_mono' (isOpen_lt continuous_const continuous_norm).measurableSet
    (g := fun _ ↦ (1 : ℝ≥0∞)) fun y hy ↦ ?_).trans_eq (setLIntegral_one _)).trans_lt
    ((measure_mono (μ := μ) (subset_univ _)).trans_lt (measure_lt_top μ univ))
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_pos (zero_lt_one.trans hy), ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal
    (by simpa using Real.rpow_le_rpow_of_nonpos zero_lt_one (le_of_lt hy) (sub_nonpos.mpr hαn.le))
theorem isRieszAdmissible_dirac {n : ℕ} {α : ℝ} (hα0 : 0 < α) (hαn : α < (n : ℝ))
    (y : EuclideanSpace ℝ (Fin n)) : IsRieszAdmissible n α (Measure.dirac y) :=
  isRieszAdmissible_of_isFiniteMeasure hα0 hαn (Measure.dirac y)

/-- For $0 < \alpha < n$ and $\mu \in \mathfrak{M}^+$, $(1 + \|y\|)^{\alpha - n}$ is
$\mu$-integrable. -/
theorem lintegral_one_add_norm_rpow_lt_top {n : ℕ} {α : ℝ} (hα0 : 0 < α) (hαn : α < (n : ℝ))
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hμ : IsRieszAdmissible n α μ) :
    ∫⁻ y, ENNReal.ofReal ((1 + ‖y‖) ^ (α - (n : ℝ))) ∂μ < ⊤ := by
  let E := EuclideanSpace ℝ (Fin n); have := hμ.isLocallyFiniteMeasure
  have hfar := (isRieszAdmissible_iff_farField_lintegral_lt_top hα0 hαn μ).mp hμ
  rw [← lintegral_add_compl _ (measurableSet_closedBall (x := (0 : E)) (ε := 1))]
  refine ENNReal.add_lt_top.mpr ⟨?_, ?_⟩
  · refine ((lintegral_mono (g := fun _ ↦ (1 : ℝ≥0∞)) fun y ↦ ?_).trans_eq
      (setLIntegral_one (μ := μ) _)).trans_lt (isCompact_closedBall (0 : E) 1).measure_lt_top
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by
      simpa using Real.rpow_le_rpow_of_nonpos zero_lt_one
        (le_add_of_nonneg_right (norm_nonneg y)) (sub_nonpos.mpr hαn.le))
  · rw [show (closedBall (0 : E) 1)ᶜ = {y : E | 1 < ‖y‖} by ext y; simp]
    refine (setLIntegral_mono' (isOpen_lt continuous_const continuous_norm).measurableSet fun y hy ↦
      ?_).trans_lt hfar
    have hy_pos : 0 < ‖y‖ := zero_lt_one.trans hy
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_pos hy_pos]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos hy_pos
      (le_add_of_nonneg_left zero_le_one) (sub_nonpos.mpr hαn.le))

/-- A measure $\mu$ on $\mathbb{R}^n$ is concentrated on a subset $A$ if $\mu(A^c) = 0$. -/
def IsConcentratedOn {n : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin n)))
    (A : Set (EuclideanSpace ℝ (Fin n))) : Prop := μ Aᶜ = 0
theorem isConcentratedOn_def {n : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin n)))
    (A : Set (EuclideanSpace ℝ (Fin n))) : IsConcentratedOn μ A = (μ Aᶜ = 0) := rfl
@[simp, grind =] theorem isConcentratedOn_iff {n : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    {A : Set (EuclideanSpace ℝ (Fin n))} : IsConcentratedOn μ A ↔ μ Aᶜ = 0 := Iff.rfl
theorem isConcentratedOn_iff_nullMeasurableSet_and_restrict_eq {n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} {A : Set (EuclideanSpace ℝ (Fin n))} :
    IsConcentratedOn μ A ↔ NullMeasurableSet A μ ∧ μ.restrict A = μ :=
  ⟨fun h ↦ ⟨NullMeasurableSet.compl_iff.mp (.of_null h),
      Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr h)⟩,
    fun ⟨hA, hrest⟩ ↦ by
      rw [isConcentratedOn_iff, ← hrest, Measure.restrict_apply₀' hA, compl_inter_self,
        measure_empty]⟩
theorem isConcentratedOn_closed_iff_support_subset {n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA : IsClosed A) : IsConcentratedOn μ A ↔ μ.support ⊆ A :=
  ⟨fun h ↦ Measure.support_subset_of_isClosed hA (ae_iff.mpr h),
    fun hsub ↦ measure_mono_null (compl_subset_compl.mpr hsub) μ.measure_compl_support⟩

/-! ### 3. Vague convergence and Bourbaki's directed-net monotone convergence -/

/-- Vague convergence of positive Borel measures on $\mathbb{R}^n$ along a filter `l`: pointwise
convergence of integrals against all $f \in C_c(\mathbb{R}^n, \mathbb{R})$. -/
def TendstoVaguely {n : ℕ} {ι : Type*} (l : Filter ι)
    (μs : ι → Measure (EuclideanSpace ℝ (Fin n)))
    (μ : Measure (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∀ f : C_c(EuclideanSpace ℝ (Fin n), ℝ), Tendsto (fun i ↦ ∫ x, f x ∂μs i) l (𝓝 (∫ x, f x ∂μ))
theorem tendstoVaguely_def {n : ℕ} {ι : Type*} (l : Filter ι)
    (μs : ι → Measure (EuclideanSpace ℝ (Fin n))) (μ : Measure (EuclideanSpace ℝ (Fin n))) :
    TendstoVaguely l μs μ = ∀ f : C_c(EuclideanSpace ℝ (Fin n), ℝ),
      Tendsto (fun i ↦ ∫ x, f x ∂μs i) l (𝓝 (∫ x, f x ∂μ)) := rfl
@[simp, grind =] theorem tendstoVaguely_iff {n : ℕ} {ι : Type*} {l : Filter ι}
    {μs : ι → Measure (EuclideanSpace ℝ (Fin n))} {μ : Measure (EuclideanSpace ℝ (Fin n))} :
    TendstoVaguely l μs μ ↔ ∀ f : C_c(EuclideanSpace ℝ (Fin n), ℝ),
      Tendsto (fun i ↦ ∫ x, f x ∂μs i) l (𝓝 (∫ x, f x ∂μ)) := Iff.rfl

/-- Uniqueness of vague limits for locally finite (Radon) measures on $\mathbb{R}^n$. -/
theorem eq_of_tendstoVaguely {n : ℕ} {ι : Type*} {l : Filter ι} [l.NeBot]
    {μs : ι → Measure (EuclideanSpace ℝ (Fin n))} {μ₁ μ₂ : Measure (EuclideanSpace ℝ (Fin n))}
    [IsLocallyFiniteMeasure μ₁] [IsLocallyFiniteMeasure μ₂]
    (h₁ : TendstoVaguely l μs μ₁) (h₂ : TendstoVaguely l μs μ₂) : μ₁ = μ₂ := by
  have : μ₁.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μ₁
  have : μ₂.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μ₂
  exact Measure.ext_of_integral_eq_on_compactlySupported fun f ↦ tendsto_nhds_unique (h₁ f) (h₂ f)

/-- Vague closedness of the cone of measures concentrated on a closed subset $F \subseteq
\mathbb{R}^n$. -/
theorem isConcentratedOn_of_tendstoVaguely_of_isClosed {n : ℕ} {ι : Type*} {l : Filter ι}
    [l.NeBot] {μs : ι → Measure (EuclideanSpace ℝ (Fin n))}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsLocallyFiniteMeasure μ]
    {F : Set (EuclideanSpace ℝ (Fin n))} (hF : IsClosed F)
    (hv : TendstoVaguely l μs μ) (hconc : ∀ i, IsConcentratedOn (μs i) F) :
    IsConcentratedOn μ F := by
  let E := EuclideanSpace ℝ (Fin n); rw [isConcentratedOn_iff]
  have hreg : μ.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μ
  have hsup := hreg.innerRegular.measure_eq_iSup hF.isOpen_compl; rw [hsup]
  refine nonpos_iff_eq_zero.mp (iSup₂_le fun (K : Set E) hKF ↦ iSup_le fun (hK : IsCompact K) ↦ ?_)
  obtain ⟨f₀, hf1, hf2, hf3, hf4⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen hK hF.isOpen_compl hKF
  let f : C_c(E, ℝ) := ⟨f₀, hasCompactSupport_def.mpr hf2⟩
  have hzero_i : ∀ i, ∫ x, f x ∂(μs i) = 0 := fun i ↦ integral_eq_zero_of_ae <| by
    filter_upwards [ae_iff.mpr (hconc i)] with x hxF
    exact image_eq_zero_of_notMem_tsupport fun hxt ↦ hf3 hxt hxF
  have hint_zero : ∫ x, f x ∂μ = 0 :=
    tendsto_nhds_unique (hv f) (by simp_rw [hzero_i]; exact tendsto_const_nhds)
  have hreal_le : μ.real K ≤ 0 := by
    rw [← integral_indicator_one hK.measurableSet, ← hint_zero]
    refine integral_mono ((continuousOn_const.integrableOn_compact hK).integrable_indicator
      hK.measurableSet) f.integrable fun x ↦ ?_
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx, Pi.one_apply]; exact (hf1 hx).ge
    · rw [indicator_of_notMem hx]; exact (hf4 x).1
  exact ((measureReal_eq_zero_iff hK.measure_lt_top.ne).mp
    (le_antisymm hreal_le measureReal_nonneg)).le

private def radialCutoff (n : ℕ) (R : ℝ) : C_c(EuclideanSpace ℝ (Fin n), ℝ) where
  toFun x := max 0 (min 1 (R + 1 - ‖x‖))
  continuous_toFun :=
    continuous_const.max (continuous_const.min (continuous_const.sub continuous_norm))
  hasCompactSupport' := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) (R + 1)) fun x hx ↦ by
      rw [Function.mem_support] at hx; rw [mem_closedBall_zero_iff]; by_contra! hgt
      exact hx (max_eq_left ((min_le_right _ _).trans (by linarith)))
private theorem radialCutoff_nonneg {n : ℕ} (R : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ radialCutoff n R x := le_max_left _ _
private theorem radialCutoff_le_one {n : ℕ} (R : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    radialCutoff n R x ≤ 1 := max_le zero_le_one (min_le_left _ _)
private theorem radialCutoff_eq_one {n : ℕ} {R : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : ‖x‖ ≤ R) : radialCutoff n R x = 1 := by
  change max 0 (min 1 (R + 1 - ‖x‖)) = 1; rw [min_eq_left (by linarith), max_eq_right zero_le_one]
private theorem radialCutoff_eq_zero_of_gt {n : ℕ} {R : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : R + 1 < ‖x‖) : radialCutoff n R x = 0 :=
  max_eq_left ((min_le_right _ _).trans (by linarith))
private theorem radialCutoff_mono {n : ℕ} {R₁ R₂ : ℝ} (hR : R₁ ≤ R₂)
    (x : EuclideanSpace ℝ (Fin n)) : radialCutoff n R₁ x ≤ radialCutoff n R₂ x :=
  max_le_max le_rfl (min_le_min le_rfl (by linarith))

/-- Vague lower semicontinuity of total mass: $\mu(\mathbb{R}^n) \le \liminf \mu_i(\mathbb{R}^n)$
whenever $\mu_i \to \mu$ vaguely and $\mu$ is locally finite. -/
theorem measure_univ_le_liminf_of_tendstoVaguely {n : ℕ} {ι : Type*} {l : Filter ι}
    {μs : ι → Measure (EuclideanSpace ℝ (Fin n))}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsLocallyFiniteMeasure μ]
    (hv : TendstoVaguely l μs μ) : μ univ ≤ liminf (fun i ↦ μs i univ) l := by
  by_cases hl : l.NeBot
  · let E := EuclideanSpace ℝ (Fin n)
    have hK : ∀ k : ℕ, μ (closedBall (0 : E) k) ≤ liminf (fun i ↦ μs i univ) l := fun k ↦ by
      let χ := radialCutoff n k; have hB_cpct := isCompact_closedBall (0 : E) k
      have hμ_le : μ (closedBall (0 : E) k) ≤ ENNReal.ofReal (∫ x, χ x ∂μ) := by
        rw [← ofReal_measureReal hB_cpct.measure_lt_top.ne,
          ← integral_indicator_one measurableSet_closedBall]
        refine ENNReal.ofReal_le_ofReal (integral_mono
          ((continuousOn_const.integrableOn_compact hB_cpct).integrable_indicator
            measurableSet_closedBall) χ.integrable fun x ↦ ?_)
        by_cases hx : x ∈ closedBall (0 : E) k
        · rw [indicator_of_mem hx, Pi.one_apply,
            radialCutoff_eq_one (by simpa [mem_closedBall_zero_iff] using hx)]
        · rw [indicator_of_notMem hx]; exact radialCutoff_nonneg k x
      have hμs_le : ∀ i, ENNReal.ofReal (∫ x, χ x ∂(μs i)) ≤ μs i univ := fun i ↦ by
        rcases eq_or_ne (μs i univ) ⊤ with htop | hfin
        · exact htop ▸ le_top
        · have : IsFiniteMeasure (μs i) := ⟨hfin.lt_top⟩
          rw [← ofReal_measureReal hfin]
          refine ENNReal.ofReal_le_ofReal ?_
          simpa using integral_mono χ.integrable (integrable_const (1 : ℝ)) (radialCutoff_le_one k)
      exact hμ_le.trans ((ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hv χ)).liminf_eq.symm
        |>.trans_le (liminf_le_liminf (.of_forall hμs_le)))
    have huniv : μ univ = ⨆ k : ℕ, μ (closedBall (0 : E) k) := by
      rw [← show (⋃ k : ℕ, closedBall (0 : E) k) = univ from
        eq_univ_of_forall fun x ↦ mem_iUnion.mpr ⟨⌈‖x‖⌉₊, by simpa using Nat.le_ceil ‖x‖⟩,
        Monotone.measure_iUnion fun _ _ h ↦ closedBall_subset_closedBall (Nat.cast_le.mpr h)]
    exact huniv ▸ iSup_le hK
  · rw [not_neBot.mp hl, liminf_bot]; exact le_top

/-- Vague lower semicontinuity of the Riesz potential:
$\kappa_\alpha \mu(x) \le \liminf \kappa_\alpha \mu_i(x)$ when $\mu_i \to \mu$ vaguely among
locally finite measures. -/
theorem rieszPotential_le_liminf_of_tendstoVaguely {n : ℕ} {α : ℝ} {ι : Type*} {l : Filter ι}
    {μs : ι → Measure (EuclideanSpace ℝ (Fin n))} [∀ i, IsLocallyFiniteMeasure (μs i)]
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsLocallyFiniteMeasure μ]
    (hv : TendstoVaguely l μs μ) (x : EuclideanSpace ℝ (Fin n)) :
    rieszPotential n α μ x ≤ liminf (fun i ↦ rieszPotential n α (μs i) x) l := by
  by_cases hl : l.NeBot
  · let E := EuclideanSpace ℝ (Fin n)
    let g : ℕ → C_c(E, ℝ) := fun M ↦
      ⟨⟨fun y ↦ (min (M : ℝ≥0∞) (rieszKernel n α x y)).toReal * radialCutoff n M y,
        (ENNReal.continuousOn_toReal.comp_continuous
          (continuous_const.min (continuous_rieszKernel_right α x))
          fun _ ↦ ne_top_of_le_ne_top (ENNReal.natCast_ne_top M) (min_le_left _ _)).mul
          (radialCutoff n M).continuous⟩, (radialCutoff n M).hasCompactSupport.mul_left⟩
    have hg_le : ∀ M y, ENNReal.ofReal (g M y) ≤ rieszKernel n α x y := fun M y ↦
      (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right ENNReal.toReal_nonneg
        (radialCutoff_le_one M y))).trans <|
        (ENNReal.ofReal_toReal
          (ne_top_of_le_ne_top (ENNReal.natCast_ne_top M) (min_le_left _ _))).trans_le
          (min_le_right _ _)
    have hg_mono : ∀ y, Monotone (fun M : ℕ ↦ ENNReal.ofReal (g M y)) := fun y _ M₂ hM ↦
      ENNReal.ofReal_le_ofReal <| mul_le_mul
        (ENNReal.toReal_mono (ne_top_of_le_ne_top (ENNReal.natCast_ne_top M₂) (min_le_left _ _))
          (min_le_min (Nat.cast_le.mpr hM) le_rfl))
        (radialCutoff_mono (Nat.cast_le.mpr hM) y) (radialCutoff_nonneg _ y) ENNReal.toReal_nonneg
    have hg_sup : ∀ y, (⨆ M : ℕ, ENNReal.ofReal (g M y)) = rieszKernel n α x y := fun y ↦ by
      refine le_antisymm (iSup_le fun M ↦ hg_le M y) (le_of_forall_lt fun c hc ↦ ?_)
      obtain ⟨M₀, hM₀⟩ := exists_nat_gt c.toReal
      let M := max M₀ ⌈‖y‖⌉₊
      have hM_pos : (0 : ℝ) < (M : ℝ) :=
        (ENNReal.toReal_nonneg.trans_lt hM₀).trans_le (Nat.cast_le.mpr (le_max_left _ _))
      have hcM : c < (M : ℝ≥0∞) := by
        rw [← ENNReal.ofReal_toReal (ne_top_of_lt hc), ← ENNReal.ofReal_natCast]
        exact (ENNReal.ofReal_lt_ofReal_iff hM_pos).mpr
          (hM₀.trans_le (Nat.cast_le.mpr (le_max_left _ _)))
      have hval : ENNReal.ofReal (g M y) = min (M : ℝ≥0∞) (rieszKernel n α x y) := by
        change ENNReal.ofReal ((min (M : ℝ≥0∞) (rieszKernel n α x y)).toReal *
          radialCutoff n M y) = _
        rw [radialCutoff_eq_one ((Nat.le_ceil ‖y‖).trans (Nat.cast_le.mpr (le_max_right _ _))),
          mul_one, ENNReal.ofReal_toReal
            (ne_top_of_le_ne_top (ENNReal.natCast_ne_top M) (min_le_left _ _))]
      exact (lt_min hcM hc).trans_le (hval ▸ le_iSup (fun k : ℕ ↦ ENNReal.ofReal (g k y)) M)
    rw [rieszPotential_def]; simp_rw [← hg_sup]
    have hg_meas : ∀ M : ℕ, Measurable (fun y : E ↦ ENNReal.ofReal (g M y)) :=
      fun M ↦ (g M).continuous.measurable.ennreal_ofReal
    rw [lintegral_iSup hg_meas (fun _ _ hM y ↦ hg_mono y hM)]
    refine iSup_le fun M ↦ ?_
    have h_eq : ∀ (ν : Measure E) [IsLocallyFiniteMeasure ν],
        ENNReal.ofReal (∫ y, g M y ∂ν) = ∫⁻ y, ENNReal.ofReal (g M y) ∂ν := fun ν _ ↦
      ofReal_integral_eq_lintegral_ofReal (g M).integrable
        (.of_forall fun y ↦ mul_nonneg ENNReal.toReal_nonneg (radialCutoff_nonneg M y))
    rw [← h_eq μ, ← (ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hv (g M))).liminf_eq]
    exact liminf_le_liminf (.of_forall fun i ↦ (h_eq (μs i)).trans_le (lintegral_mono (hg_le M)))
  · rw [not_neBot.mp hl, liminf_bot]; exact le_top

private theorem exists_tensor_sum_approx_on_closedBall {n : ℕ} (R : ℝ)
    (Φ₀ : C(EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n), ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (a b : Fin m → C(EuclideanSpace ℝ (Fin n), ℝ)),
      ∀ x ∈ closedBall 0 R, ∀ y ∈ closedBall 0 R,
        |Φ₀ (x, y) - ∑ j : Fin m, a j x * b j y| ≤ ε := by
  let E := EuclideanSpace ℝ (Fin n); let K : Set E := closedBall 0 R
  have : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : E) R)
  let A : Subalgebra ℝ C(K × K, ℝ) :=
    { carrier := {F | ∃ (m : ℕ) (a b : Fin m → C(E, ℝ)),
        ∀ p : K × K, F p = ∑ j : Fin m, a j p.1.1 * b j p.2.1}
      mul_mem' := by
        rintro F₁ F₂ ⟨m₁, a₁, b₁, h₁⟩ ⟨m₂, a₂, b₂, h₂⟩
        refine ⟨m₁ * m₂, fun k ↦ a₁ (finProdFinEquiv.symm k).1 * a₂ (finProdFinEquiv.symm k).2,
          fun k ↦ b₁ (finProdFinEquiv.symm k).1 * b₂ (finProdFinEquiv.symm k).2, fun p ↦ ?_⟩
        change F₁ p * F₂ p = _
        rw [h₁ p, h₂ p, Fintype.sum_mul_sum,
          ← finProdFinEquiv.sum_comp (fun k ↦
            (a₁ (finProdFinEquiv.symm k).1 * a₂ (finProdFinEquiv.symm k).2) p.1.1 *
              (b₁ (finProdFinEquiv.symm k).1 * b₂ (finProdFinEquiv.symm k).2) p.2.1),
          Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [finProdFinEquiv.symm_apply_apply, ContinuousMap.mul_apply]; ring
      one_mem' := ⟨1, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ by simp⟩
      add_mem' := by
        rintro F₁ F₂ ⟨m₁, a₁, b₁, h₁⟩ ⟨m₂, a₂, b₂, h₂⟩
        refine ⟨m₁ + m₂, Fin.addCases a₁ a₂, Fin.addCases b₁ b₂, fun p ↦ ?_⟩
        change F₁ p + F₂ p = _; rw [h₁ p, h₂ p, Fin.sum_univ_add]; simp
      zero_mem' := ⟨0, Fin.elim0, Fin.elim0, fun _ ↦ by simp⟩
      algebraMap_mem' := fun c ↦
        ⟨1, fun _ ↦ ContinuousMap.const E c, fun _ ↦ 1, fun _ ↦ by simp⟩ }
  have hsep : A.SeparatesPoints := fun p q hpq ↦ by
    have hne : p.1.1 ≠ q.1.1 ∨ p.2.1 ≠ q.2.1 := by
      by_contra! hall; exact hpq (Prod.ext (Subtype.ext hall.1) (Subtype.ext hall.2))
    rcases hne with h1 | h2
    · let a0 : C(E, ℝ) := ⟨fun x ↦ dist x p.1.1, continuous_id.dist continuous_const⟩
      let F : C(K × K, ℝ) := ⟨fun r ↦ a0 r.1.1 * 1,
        (a0.continuous.comp (continuous_subtype_val.comp continuous_fst)).mul continuous_const⟩
      exact ⟨F, ⟨F, ⟨1, fun _ ↦ a0, fun _ ↦ 1, fun _ ↦ by simp [F]⟩, rfl⟩,
        by change a0 p.1.1 * 1 ≠ a0 q.1.1 * 1; simp [a0, Ne.symm h1]⟩
    · let b0 : C(E, ℝ) := ⟨fun y ↦ dist y p.2.1, continuous_id.dist continuous_const⟩
      let F : C(K × K, ℝ) := ⟨fun r ↦ 1 * b0 r.2.1,
        continuous_const.mul (b0.continuous.comp (continuous_subtype_val.comp continuous_snd))⟩
      exact ⟨F, ⟨F, ⟨1, fun _ ↦ 1, fun _ ↦ b0, fun _ ↦ by simp [F]⟩, rfl⟩,
        by change 1 * b0 p.2.1 ≠ 1 * b0 q.2.1; simp [b0, Ne.symm h2]⟩
  let ΦK : C(K × K, ℝ) := Φ₀.comp ⟨fun p : K × K ↦ (p.1.1, p.2.1),
    (continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)⟩
  obtain ⟨F, ⟨m, a, b, hF⟩, hdist⟩ := Metric.mem_closure_iff.mp
    (ContinuousMap.continuousMap_mem_subalgebra_closure_of_separatesPoints A hsep ΦK) ε hε
  refine ⟨m, a, b, fun x hx y hy ↦ ?_⟩
  let p : K × K := (⟨x, hx⟩, ⟨y, hy⟩)
  have hp : |ΦK p - F p| ≤ dist ΦK F := by
    simpa [Real.dist_eq] using ContinuousMap.dist_apply_le_dist (f := ΦK) (g := F) p
  exact (hF p ▸ hp).trans hdist.le

/-- Vague lower semicontinuity of the Riesz self-energy:
$\kappa_\alpha(\mu, \mu) \le \liminf \kappa_\alpha(\mu_i, \mu_i)$ when $\mu_i \to \mu$ vaguely
among locally finite measures. -/
theorem rieszEnergy_le_liminf_of_tendstoVaguely {n : ℕ} {α : ℝ} {ι : Type*} {l : Filter ι}
    {μs : ι → Measure (EuclideanSpace ℝ (Fin n))} [∀ i, IsLocallyFiniteMeasure (μs i)]
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsLocallyFiniteMeasure μ]
    (hv : TendstoVaguely l μs μ) :
    rieszEnergy n α μ ≤ liminf (fun i ↦ rieszEnergy n α (μs i)) l := by
  by_cases hl : l.NeBot
  · let E := EuclideanSpace ℝ (Fin n)
    let Φ₀ : ℕ → C(E × E, ℝ) := fun M ↦
      ⟨fun p ↦ (min (M : ℝ≥0∞) (rieszKernel n α p.1 p.2)).toReal,
        ENNReal.continuousOn_toReal.comp_continuous
          (continuous_const.min (continuous_rieszKernel n α))
          fun _ ↦ ne_top_of_le_ne_top (ENNReal.natCast_ne_top M) (min_le_left _ _)⟩
    let Φ : ℕ → E → E → ℝ := fun M x y ↦ Φ₀ M (x, y) * radialCutoff n M x * radialCutoff n M y
    have hΦ_nn : ∀ M x y, 0 ≤ Φ M x y := fun M x y ↦
      mul_nonneg (mul_nonneg ENNReal.toReal_nonneg (radialCutoff_nonneg M x))
        (radialCutoff_nonneg M y)
    have hΦ_le : ∀ M x y, ENNReal.ofReal (Φ M x y) ≤ rieszKernel n α x y := fun M x y ↦
      (ENNReal.ofReal_le_ofReal <|
        (mul_le_of_le_one_right (mul_nonneg ENNReal.toReal_nonneg (radialCutoff_nonneg M x))
          (radialCutoff_le_one M y)).trans
          (mul_le_of_le_one_right ENNReal.toReal_nonneg (radialCutoff_le_one M x))).trans <|
        (ENNReal.ofReal_toReal
          (ne_top_of_le_ne_top (ENNReal.natCast_ne_top M) (min_le_left _ _))).trans_le
          (min_le_right _ _)
    have hΦ_mono : ∀ x y, Monotone (fun M : ℕ ↦ ENNReal.ofReal (Φ M x y)) := fun x y M₁ M₂ hM ↦
      ENNReal.ofReal_le_ofReal <| mul_le_mul
        (mul_le_mul
          (ENNReal.toReal_mono (ne_top_of_le_ne_top (ENNReal.natCast_ne_top M₂) (min_le_left _ _))
            (min_le_min (Nat.cast_le.mpr hM) le_rfl))
          (radialCutoff_mono (Nat.cast_le.mpr hM) x) (radialCutoff_nonneg M₁ x)
          ENNReal.toReal_nonneg)
        (radialCutoff_mono (Nat.cast_le.mpr hM) y) (radialCutoff_nonneg M₁ y)
        (mul_nonneg ENNReal.toReal_nonneg (radialCutoff_nonneg M₂ x))
    have hΦ_sup : ∀ x y, (⨆ M : ℕ, ENNReal.ofReal (Φ M x y)) = rieszKernel n α x y := fun x y ↦ by
      refine le_antisymm (iSup_le fun M ↦ hΦ_le M x y) (le_of_forall_lt fun c hc ↦ ?_)
      obtain ⟨M₀, hM₀⟩ := exists_nat_gt c.toReal
      let M := max M₀ (max ⌈‖x‖⌉₊ ⌈‖y‖⌉₊)
      have hM_pos : (0 : ℝ) < (M : ℝ) :=
        (ENNReal.toReal_nonneg.trans_lt hM₀).trans_le (Nat.cast_le.mpr (le_max_left _ _))
      have hcM : c < (M : ℝ≥0∞) := by
        rw [← ENNReal.ofReal_toReal (ne_top_of_lt hc), ← ENNReal.ofReal_natCast]
        exact (ENNReal.ofReal_lt_ofReal_iff hM_pos).mpr
          (hM₀.trans_le (Nat.cast_le.mpr (le_max_left _ _)))
      have hval : ENNReal.ofReal (Φ M x y) = min (M : ℝ≥0∞) (rieszKernel n α x y) := by
        change ENNReal.ofReal (Φ₀ M (x, y) * radialCutoff n M x * radialCutoff n M y) = _
        rw [radialCutoff_eq_one ((Nat.le_ceil ‖x‖).trans
            (Nat.cast_le.mpr ((le_max_left _ _).trans (le_max_right _ _)))),
          radialCutoff_eq_one ((Nat.le_ceil ‖y‖).trans
            (Nat.cast_le.mpr ((le_max_right _ _).trans (le_max_right _ _)))), mul_one, mul_one]
        exact ENNReal.ofReal_toReal
          (ne_top_of_le_ne_top (ENNReal.natCast_ne_top M) (min_le_left _ _))
      exact (lt_min hcM hc).trans_le (hval ▸ le_iSup (fun k : ℕ ↦ ENNReal.ofReal (Φ k x y)) M)
    have hΦ_int : ∀ (M : ℕ) (ν : Measure E) [IsLocallyFiniteMeasure ν],
        Integrable (fun p : E × E ↦ Φ M p.1 p.2) (ν.prod ν) := fun M ν _ ↦
      (⟨⟨fun p ↦ Φ M p.1 p.2,
          ((Φ₀ M).continuous.mul ((radialCutoff n M).continuous.comp continuous_fst)).mul
            ((radialCutoff n M).continuous.comp continuous_snd)⟩,
        HasCompactSupport.of_support_subset_isCompact
          ((radialCutoff n M).hasCompactSupport.isCompact.prod
            (radialCutoff n M).hasCompactSupport.isCompact) fun p hp ↦ by
            rw [Function.mem_support] at hp
            exact ⟨subset_tsupport _ (Function.mem_support.mpr fun hx0 ↦ hp (by simp [Φ, hx0])),
              subset_tsupport _ (Function.mem_support.mpr fun hy0 ↦ hp (by simp [Φ, hy0]))⟩⟩ :
        C_c(E × E, ℝ)).integrable
    have hΦ_tendsto : ∀ M : ℕ,
        Tendsto (fun i ↦ ∫ x, ∫ y, Φ M x y ∂(μs i) ∂(μs i)) l
          (𝓝 (∫ x, ∫ y, Φ M x y ∂μ ∂μ)) := fun M ↦ by
      rw [Metric.tendsto_nhds]; intro δ hδ
      let χ := radialCutoff n M; let Cμ : ℝ := ∫ x, χ x ∂μ + 1
      have hCμ_pos : 0 < Cμ :=
        add_pos_of_nonneg_of_pos (integral_nonneg (radialCutoff_nonneg M)) zero_lt_one
      let ε : ℝ := δ / (3 * (Cμ ^ 2 + 1))
      have hε_pos : 0 < ε := div_pos hδ (by positivity)
      obtain ⟨m, a, b, hab⟩ := exists_tensor_sum_approx_on_closedBall (M + 1 : ℝ) (Φ₀ M) hε_pos
      let u : Fin m → C_c(E, ℝ) := fun j ↦
        ⟨⟨fun x ↦ a j x * χ x, (a j).continuous.mul χ.continuous⟩, χ.hasCompactSupport.mul_left⟩
      let v : Fin m → C_c(E, ℝ) := fun j ↦
        ⟨⟨fun y ↦ b j y * χ y, (b j).continuous.mul χ.continuous⟩, χ.hasCompactSupport.mul_left⟩
      have hpwise : ∀ x y : E,
          |Φ M x y - ∑ j : Fin m, u j x * v j y| ≤ ε * χ x * χ y := fun x y ↦ by
        by_cases hx : ‖x‖ ≤ (M : ℝ) + 1
        · by_cases hy : ‖y‖ ≤ (M : ℝ) + 1
          · rw [show (∑ j : Fin m, u j x * v j y) = (∑ j, a j x * b j y) * χ x * χ y by
              rw [Finset.sum_mul, Finset.sum_mul]
              exact Finset.sum_congr rfl fun j _ ↦ by
                change (a j x * χ x) * (b j y * χ y) = _; ring]
            change |Φ₀ M (x, y) * χ x * χ y - (∑ j, a j x * b j y) * χ x * χ y| ≤ _
            rw [← sub_mul, ← sub_mul, abs_mul, abs_mul,
              abs_of_nonneg (radialCutoff_nonneg M x), abs_of_nonneg (radialCutoff_nonneg M y)]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (hab x (by simpa [mem_closedBall_zero_iff] using hx) y
                (by simpa [mem_closedBall_zero_iff] using hy))
              (radialCutoff_nonneg M x)) (radialCutoff_nonneg M y)
          · have hy0 : χ y = 0 := radialCutoff_eq_zero_of_gt (not_le.mp hy)
            have huv0 : (∑ j : Fin m, u j x * v j y) = 0 := Finset.sum_eq_zero fun _ _ ↦ by
              change (a _ x * χ x) * (b _ y * χ y) = 0; simp [hy0]
            simp [Φ, χ, hy0, huv0]
        · have hx0 : χ x = 0 := radialCutoff_eq_zero_of_gt (not_le.mp hx)
          have huv0 : (∑ j : Fin m, u j x * v j y) = 0 := Finset.sum_eq_zero fun _ _ ↦ by
            change (a _ x * χ x) * (b _ y * χ y) = 0; simp [hx0]
          simp [Φ, χ, hx0, huv0]
      have herr : ∀ (ν : Measure E) [IsLocallyFiniteMeasure ν],
          |(∫ x, ∫ y, Φ M x y ∂ν ∂ν) - ∑ j : Fin m, (∫ x, u j x ∂ν) * (∫ y, v j y ∂ν)| ≤
            ε * (∫ x, χ x ∂ν) ^ 2 := fun ν _ ↦ by
        have h_prod_int := hΦ_int M ν
        have h_uv_int : ∀ j : Fin m, Integrable (fun p : E × E ↦ u j p.1 * v j p.2) (ν.prod ν) :=
          fun j ↦ (u j).integrable.mul_prod (v j).integrable
        rw [← integral_prod _ h_prod_int, show (∑ j, (∫ x, u j x ∂ν) * (∫ y, v j y ∂ν)) =
          ∫ p, (∑ j, u j p.1 * v j p.2) ∂(ν.prod ν) by
            rw [integral_finsetSum _ fun j _ ↦ h_uv_int j]
            exact Finset.sum_congr rfl fun j _ ↦
              (integral_prod_mul (f := fun x ↦ u j x) (g := fun y ↦ v j y)).symm,
          ← integral_sub h_prod_int (integrable_finsetSum _ fun j _ ↦ h_uv_int j)]
        refine abs_integral_le_integral_abs.trans
          ((integral_mono ((h_prod_int.sub (integrable_finsetSum _ fun j _ ↦ h_uv_int j)).abs)
            ((χ.integrable.const_mul ε).mul_prod χ.integrable) fun p ↦ hpwise p.1 p.2).trans_eq ?_)
        rw [integral_prod_mul (f := fun x ↦ ε * χ x) (g := fun y ↦ χ y), integral_const_mul]; ring
      have htend_sum : Tendsto (fun i ↦ ∑ j : Fin m, (∫ x, u j x ∂(μs i)) * (∫ y, v j y ∂(μs i)))
          l (𝓝 (∑ j : Fin m, (∫ x, u j x ∂μ) * (∫ y, v j y ∂μ))) := by
        have h_s : ∀ s : Finset (Fin m),
            Tendsto (fun i ↦ ∑ j ∈ s, (∫ x, u j x ∂(μs i)) * (∫ y, v j y ∂(μs i)))
              l (𝓝 (∑ j ∈ s, (∫ x, u j x ∂μ) * (∫ y, v j y ∂μ))) := fun s ↦ by
          classical
          induction s using Finset.induction_on with
          | empty => simp
          | insert j s hj ih =>
            simp only [Finset.sum_insert hj]
            exact ((hv (u j)).mul (hv (v j))).add ih
        exact h_s Finset.univ
      have hεC : ε * Cμ ^ 2 < δ / 3 := by
        dsimp only [ε]; rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      filter_upwards [(hv χ).eventually (gt_mem_nhds (lt_add_one _)),
        Metric.tendsto_nhds.mp htend_sum (δ / 3) (by positivity)] with i hchi_i hsum_i
      rw [Real.dist_eq] at hsum_i ⊢
      have hi_nn : 0 ≤ ∫ x, χ x ∂(μs i) := integral_nonneg (radialCutoff_nonneg M)
      have hμ_nn : 0 ≤ ∫ x, χ x ∂μ := integral_nonneg (radialCutoff_nonneg M)
      have herr_i := (herr (μs i)).trans_lt
        ((mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith) hchi_i.le) hε_pos.le).trans_lt hεC)
      have herr_μ := (herr μ).trans_lt ((mul_le_mul_of_nonneg_left
        (sq_le_sq' (by linarith) (le_add_of_nonneg_right zero_le_one)) hε_pos.le).trans_lt hεC)
      linarith [abs_sub_le (∫ x, ∫ y, Φ M x y ∂(μs i) ∂(μs i))
        (∑ j : Fin m, (∫ x, u j x ∂(μs i)) * (∫ y, v j y ∂(μs i)))
        (∫ x, ∫ y, Φ M x y ∂μ ∂μ),
        abs_sub_le (∑ j : Fin m, (∫ x, u j x ∂(μs i)) * (∫ y, v j y ∂(μs i)))
        (∑ j : Fin m, (∫ x, u j x ∂μ) * (∫ y, v j y ∂μ))
        (∫ x, ∫ y, Φ M x y ∂μ ∂μ),
        abs_sub_comm (∫ x, ∫ y, Φ M x y ∂μ ∂μ)
          (∑ j : Fin m, (∫ x, u j x ∂μ) * (∫ y, v j y ∂μ))]
    have h_ofReal_eq : ∀ (M : ℕ) (ν : Measure E) [IsLocallyFiniteMeasure ν],
        ENNReal.ofReal (∫ x, ∫ y, Φ M x y ∂ν ∂ν) =
          ∫⁻ p, ENNReal.ofReal (Φ M p.1 p.2) ∂(ν.prod ν) := fun M ν _ ↦ by
      rw [← integral_prod _ (hΦ_int M ν)]
      exact ofReal_integral_eq_lintegral_ofReal (hΦ_int M ν) (.of_forall fun p ↦ hΦ_nn M p.1 p.2)
    rw [rieszEnergy_def, rieszMutualEnergy_eq_lintegral_prod]; simp_rw [← hΦ_sup]
    have hΦ_meas : ∀ M : ℕ, Measurable (fun p : E × E ↦ ENNReal.ofReal (Φ M p.1 p.2)) :=
      fun M ↦ (((Φ₀ M).continuous.mul ((radialCutoff n M).continuous.comp continuous_fst)).mul
        ((radialCutoff n M).continuous.comp continuous_snd)).measurable.ennreal_ofReal
    rw [lintegral_iSup hΦ_meas (fun _ _ hM p ↦ hΦ_mono p.1 p.2 hM)]
    refine iSup_le fun M ↦ ?_
    rw [← h_ofReal_eq M μ,
      ← (ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hΦ_tendsto M)).liminf_eq]
    refine liminf_le_liminf (.of_forall fun i ↦ ?_)
    change ENNReal.ofReal (∫ x, ∫ y, Φ M x y ∂(μs i) ∂(μs i)) ≤ rieszEnergy n α (μs i)
    rw [h_ofReal_eq M (μs i), rieszEnergy_def, rieszMutualEnergy_eq_lintegral_prod]
    exact lintegral_mono fun p ↦ hΦ_le M p.1 p.2
  · rw [not_neBot.mp hl, liminf_bot]; exact le_top

/-- **Bourbaki's monotone convergence theorem for upward-directed families of lower semicontinuous
functions**: for any nonempty upward-directed family $(f_i)_{i \in \iota}$ of lower semicontinuous
functions $\mathbb{R}^n \to [0, \infty]$ and any Borel measure $\mu$ on $\mathbb{R}^n$,
$\int (\sup_i f_i)\,d\mu = \sup_i \int f_i\,d\mu$. -/
theorem lintegral_iSup_directed_of_lowerSemicontinuous {n : ℕ} {ι : Type*} [Nonempty ι]
    {f : ι → EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hdir : Directed (· ≤ ·) f)
    (hlsc : ∀ i, LowerSemicontinuous (f i))
    {μ : Measure (EuclideanSpace ℝ (Fin n))} :
    ∫⁻ x, (⨆ i, f i x) ∂μ = ⨆ i, ∫⁻ x, f i x ∂μ := by
  classical
  let E := EuclideanSpace ℝ (Fin n)
  let V : ℚ → Set E := fun q ↦ ⋃ i : ι, {x | ENNReal.ofReal (q : ℝ) < f i x}
  have hsub : ∀ q : ℚ, ∃ g : ℕ → ι, V q ⊆ ⋃ m, {x | ENNReal.ofReal (q : ℝ) < f (g m) x} :=
    fun q ↦ (HereditarilyLindelofSpace.isLindelof (V q)).indexed_countable_subcover
      (fun i ↦ {x | ENNReal.ofReal (q : ℝ) < f i x})
      (fun i ↦ (hlsc i).isOpen_preimage _) subset_rfl
  choose g hg using hsub
  obtain ⟨e, he⟩ := exists_surjective_nat (ℚ × ℕ)
  let g₀ : ℕ → ι := fun k ↦ g (e k).1 (e k).2
  let j : ℕ → ι := Nat.rec (g₀ 0) fun k prev ↦ Classical.choose (hdir prev (g₀ (k + 1)))
  have hj_mono : Monotone (fun k : ℕ ↦ f (j k)) := monotone_nat_of_le_succ
    fun k ↦ (Classical.choose_spec (hdir (j k) (g₀ (k + 1)))).1
  have hj_ge_g₀ : ∀ k : ℕ, f (g₀ k) ≤ f (j k) := fun k ↦ by
    cases k with
    | zero => exact le_rfl
    | succ k => exact (Classical.choose_spec (hdir (j k) (g₀ (k + 1)))).2
  have hsup_eq : ∀ x : E, (⨆ i : ι, f i x) = ⨆ k : ℕ, f (j k) x := fun x ↦ by
    refine le_antisymm (le_of_forall_lt fun c hc ↦ ?_) (iSup_le fun k ↦ le_iSup (fun i ↦ f i x) _)
    obtain ⟨i, hci⟩ := lt_iSup_iff.mp hc
    obtain ⟨r, hcr, hri⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hci
    have hr_pos : (0 : ℝ) < (r : ℝ) := by
      exact_mod_cast ENNReal.coe_pos.mp ((zero_le : 0 ≤ c).trans_lt hcr)
    obtain ⟨q, hcq, hqr⟩ := exists_rat_btwn (show c.toReal < (r : ℝ) by
      by_cases hc0 : c = 0
      · subst hc0; simpa using hr_pos
      · rw [← ENNReal.ofReal_lt_ofReal_iff hr_pos, ENNReal.ofReal_toReal (ne_top_of_lt hcr),
          ENNReal.ofReal_coe_nnreal]; exact hcr)
    have hcq' : c < ENNReal.ofReal (q : ℝ) := by
      rw [← ENNReal.ofReal_toReal (ne_top_of_lt hcr)]
      exact (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_nonneg.trans_lt hcq)).mpr hcq
    have hqi : ENNReal.ofReal (q : ℝ) < f i x := by
      have h1 : ENNReal.ofReal (q : ℝ) < (r : ℝ≥0∞) := by
        rw [← ENNReal.ofReal_coe_nnreal]; exact (ENNReal.ofReal_lt_ofReal_iff hr_pos).mpr hqr
      exact h1.trans hri
    obtain ⟨m, hxm⟩ := mem_iUnion.mp (hg q (mem_iUnion.mpr ⟨i, hqi⟩))
    obtain ⟨k, hk⟩ := he (q, m)
    have hgk : ENNReal.ofReal (q : ℝ) < f (g₀ k) x := by simpa [g₀, hk] using hxm
    exact hcq'.trans (hgk.trans_le ((hj_ge_g₀ k x).trans (le_iSup (fun m : ℕ ↦ f (j m) x) k)))
  refine le_antisymm ?_ (iSup_le fun i ↦ lintegral_mono fun x ↦ le_iSup (fun i' ↦ f i' x) i)
  simp_rw [hsup_eq]
  rw [lintegral_iSup (fun k ↦ (hlsc (j k)).measurable) hj_mono]
  exact iSup_le fun k ↦ le_iSup (fun i ↦ ∫⁻ x, f i x ∂μ) (j k)

/-! ### 4. Signed Radon measures `𝔐`, Jordan decomposition, and signed Riesz potential -/

/-- A real-valued (signed) Radon measure on $\mathbb{R}^n$, represented via Riesz–Markov–Kakutani
duality as an order-bounded linear functional on $C_c(\mathbb{R}^n, \mathbb{R})$. -/
@[ext]
structure SignedRadonMeasure (n : ℕ) where
  /-- The underlying linear functional on $C_c(\mathbb{R}^n, \mathbb{R})$. -/
  toLinearMap : C_c(EuclideanSpace ℝ (Fin n), ℝ) →ₗ[ℝ] ℝ
  /-- Order-boundedness on every nonnegative order interval $[0, f]$. -/
  bddAbove' : ∀ f : C_c(EuclideanSpace ℝ (Fin n), ℝ), BddAbove (toLinearMap '' Set.Icc 0 f)

namespace SignedRadonMeasure

theorem bddAbove_neg {n : ℕ} (ξ : SignedRadonMeasure n)
    (f : C_c(EuclideanSpace ℝ (Fin n), ℝ)) : BddAbove ((-ξ.toLinearMap) '' Set.Icc 0 f) := by
  by_cases hf : 0 ≤ f
  · obtain ⟨M, hM⟩ := ξ.bddAbove' f
    refine ⟨M - ξ.toLinearMap f, ?_⟩; rintro _ ⟨g, ⟨hg0, hgf⟩, rfl⟩
    have hle := hM ⟨f - g, ⟨sub_nonneg.mpr hgf, sub_le_self f hg0⟩, rfl⟩
    rw [map_sub] at hle; change -ξ.toLinearMap g ≤ M - ξ.toLinearMap f; linarith
  · have hemp : Set.Icc 0 f = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun g hg ↦ hf (hg.1.trans hg.2)
    rw [hemp, Set.image_empty]; exact bddAbove_empty

theorem bddAbove_smul {n : ℕ} (c : ℝ) (ξ : SignedRadonMeasure n)
    (f : C_c(EuclideanSpace ℝ (Fin n), ℝ)) : BddAbove ((c • ξ.toLinearMap) '' Set.Icc 0 f) := by
  rcases le_or_gt 0 c with hc | hc
  · obtain ⟨M, hM⟩ := ξ.bddAbove' f; refine ⟨c * max M 0, ?_⟩; rintro _ ⟨g, hg, rfl⟩
    exact mul_le_mul_of_nonneg_left ((hM ⟨g, hg, rfl⟩).trans (le_max_left M 0)) hc
  · obtain ⟨M, hM⟩ := bddAbove_neg ξ f; refine ⟨-c * max M 0, ?_⟩; rintro _ ⟨g, hg, rfl⟩
    have h1 := mul_le_mul_of_nonneg_left ((hM ⟨g, hg, rfl⟩).trans (le_max_left M 0))
      (neg_nonneg.mpr hc.le)
    rw [LinearMap.neg_apply, mul_neg, neg_mul, neg_neg] at h1
    exact h1

instance instZero (n : ℕ) : Zero (SignedRadonMeasure n) :=
  ⟨⟨0, by intro _; exact ⟨0, by rintro _ ⟨_, _, rfl⟩; exact le_rfl⟩⟩⟩
instance instAdd (n : ℕ) : Add (SignedRadonMeasure n) :=
  ⟨fun ξ η ↦ ⟨ξ.toLinearMap + η.toLinearMap, by
    intro f; obtain ⟨M₁, hM₁⟩ := ξ.bddAbove' f; obtain ⟨M₂, hM₂⟩ := η.bddAbove' f
    exact ⟨M₁ + M₂, by
      rintro _ ⟨g, hg, rfl⟩; exact add_le_add (hM₁ ⟨g, hg, rfl⟩) (hM₂ ⟨g, hg, rfl⟩)⟩⟩⟩
instance instNeg (n : ℕ) : Neg (SignedRadonMeasure n) :=
  ⟨fun ξ ↦ ⟨-ξ.toLinearMap, by exact bddAbove_neg ξ⟩⟩
instance instSub (n : ℕ) : Sub (SignedRadonMeasure n) :=
  ⟨fun ξ η ↦ ⟨ξ.toLinearMap - η.toLinearMap, by
    intro f; have h := (ξ + -η).bddAbove' f
    rwa [show (ξ + -η).toLinearMap = ξ.toLinearMap - η.toLinearMap from (sub_eq_add_neg _ _).symm]
      at h⟩⟩
instance instSMulNat (n : ℕ) : SMul ℕ (SignedRadonMeasure n) :=
  ⟨fun k ξ ↦ ⟨k • ξ.toLinearMap, by
    intro f; simpa [Nat.cast_smul_eq_nsmul ℝ] using bddAbove_smul (k : ℝ) ξ f⟩⟩
instance instSMulInt (n : ℕ) : SMul ℤ (SignedRadonMeasure n) :=
  ⟨fun z ξ ↦ ⟨z • ξ.toLinearMap, by
    intro f; simpa [Int.cast_smul_eq_zsmul ℝ] using bddAbove_smul (z : ℝ) ξ f⟩⟩
instance instSMulReal (n : ℕ) : SMul ℝ (SignedRadonMeasure n) :=
  ⟨fun c ξ ↦ ⟨c • ξ.toLinearMap, by exact bddAbove_smul c ξ⟩⟩

@[simp] theorem toLinearMap_zero (n : ℕ) : (0 : SignedRadonMeasure n).toLinearMap = 0 := rfl
@[simp] theorem toLinearMap_add {n : ℕ} (ξ η : SignedRadonMeasure n) :
    (ξ + η).toLinearMap = ξ.toLinearMap + η.toLinearMap := rfl
@[simp] theorem toLinearMap_neg {n : ℕ} (ξ : SignedRadonMeasure n) :
    (-ξ).toLinearMap = -ξ.toLinearMap := rfl
@[simp] theorem toLinearMap_sub {n : ℕ} (ξ η : SignedRadonMeasure n) :
    (ξ - η).toLinearMap = ξ.toLinearMap - η.toLinearMap := rfl
@[simp] theorem toLinearMap_smul {n : ℕ} (c : ℝ) (ξ : SignedRadonMeasure n) :
    (c • ξ).toLinearMap = c • ξ.toLinearMap := rfl

instance instAddCommGroup (n : ℕ) : AddCommGroup (SignedRadonMeasure n) :=
  Function.Injective.addCommGroup toLinearMap (fun _ _ ↦ SignedRadonMeasure.ext)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
instance instModule (n : ℕ) : Module ℝ (SignedRadonMeasure n) :=
  Function.Injective.module ℝ ⟨⟨toLinearMap, rfl⟩, fun _ _ ↦ rfl⟩
    (fun _ _ ↦ SignedRadonMeasure.ext) (fun _ _ ↦ rfl)

/-- The vague topology on $\mathfrak{M}$: pointwise convergence on $C_c(\mathbb{R}^n, \mathbb{R})$.
-/
instance instTopologicalSpace (n : ℕ) : TopologicalSpace (SignedRadonMeasure n) :=
  TopologicalSpace.induced
    (fun ξ (f : C_c(EuclideanSpace ℝ (Fin n), ℝ)) ↦ ξ.toLinearMap f) Pi.topologicalSpace
instance instT2Space (n : ℕ) : T2Space (SignedRadonMeasure n) :=
  (⟨⟨rfl⟩, fun _ _ h ↦ SignedRadonMeasure.ext (LinearMap.ext (congrFun h))⟩ :
    Topology.IsEmbedding
      (fun ξ : SignedRadonMeasure n ↦ fun f : C_c(EuclideanSpace ℝ (Fin n), ℝ) ↦
        ξ.toLinearMap f)).t2Space

theorem tendsto_signedRadonMeasure_iff {n : ℕ} {ι : Type*} {l : Filter ι}
    {ξs : ι → SignedRadonMeasure n} {ξ : SignedRadonMeasure n} :
    Tendsto ξs l (𝓝 ξ) ↔ ∀ f : C_c(EuclideanSpace ℝ (Fin n), ℝ),
      Tendsto (fun i ↦ (ξs i).toLinearMap f) l (𝓝 (ξ.toLinearMap f)) := by
  rw [nhds_induced, Filter.tendsto_comap_iff, tendsto_pi_nhds]; rfl

/-- Positive Jordan part $\xi^+$ of a signed Radon measure $\xi$, as a regular Borel measure. -/
def posPart {n : ℕ} (ξ : SignedRadonMeasure n) : Measure (EuclideanSpace ℝ (Fin n)) :=
  RealRMK.rieszMeasure (TauCeti.RealRMK.posPart ξ.toLinearMap ξ.bddAbove')
/-- Negative Jordan part $\xi^-$ of a signed Radon measure $\xi$, as a regular Borel measure. -/
def negPart {n : ℕ} (ξ : SignedRadonMeasure n) : Measure (EuclideanSpace ℝ (Fin n)) :=
  RealRMK.rieszMeasure (TauCeti.RealRMK.negPart ξ.toLinearMap ξ.bddAbove')
/-- Total variation $|\xi| = \xi^+ + \xi^-$ of a signed Radon measure $\xi$. -/
def totalVariation {n : ℕ} (ξ : SignedRadonMeasure n) : Measure (EuclideanSpace ℝ (Fin n)) :=
  ξ.posPart + ξ.negPart

instance instRegularPosPart {n : ℕ} (ξ : SignedRadonMeasure n) : ξ.posPart.Regular := by
  rw [posPart]; infer_instance
instance instRegularNegPart {n : ℕ} (ξ : SignedRadonMeasure n) : ξ.negPart.Regular := by
  rw [negPart]; infer_instance
instance instIsLocallyFiniteMeasurePosPart {n : ℕ} (ξ : SignedRadonMeasure n) :
    IsLocallyFiniteMeasure ξ.posPart := inferInstance
instance instIsLocallyFiniteMeasureNegPart {n : ℕ} (ξ : SignedRadonMeasure n) :
    IsLocallyFiniteMeasure ξ.negPart := inferInstance
instance instIsLocallyFiniteMeasureTotalVariation {n : ℕ} (ξ : SignedRadonMeasure n) :
    IsLocallyFiniteMeasure ξ.totalVariation := by
  rw [totalVariation]; exact isLocallyFiniteMeasure_add ξ.posPart ξ.negPart

theorem totalVariation_def {n : ℕ} (ξ : SignedRadonMeasure n) :
    ξ.totalVariation = ξ.posPart + ξ.negPart := rfl
theorem le_totalVariation_posPart {n : ℕ} (ξ : SignedRadonMeasure n) :
    ξ.posPart ≤ ξ.totalVariation := Measure.le_add_right le_rfl
theorem le_totalVariation_negPart {n : ℕ} (ξ : SignedRadonMeasure n) :
    ξ.negPart ≤ ξ.totalVariation := Measure.le_add_left le_rfl
@[simp] theorem integral_posPart {n : ℕ} (ξ : SignedRadonMeasure n)
    (f : C_c(EuclideanSpace ℝ (Fin n), ℝ)) :
    ∫ x, f x ∂ξ.posPart = TauCeti.RealRMK.posPart ξ.toLinearMap ξ.bddAbove' f :=
  RealRMK.integral_rieszMeasure _ f
@[simp] theorem integral_negPart {n : ℕ} (ξ : SignedRadonMeasure n)
    (f : C_c(EuclideanSpace ℝ (Fin n), ℝ)) :
    ∫ x, f x ∂ξ.negPart = TauCeti.RealRMK.negPart ξ.toLinearMap ξ.bddAbove' f :=
  RealRMK.integral_rieszMeasure _ f

/-- Riesz–Markov–Kakutani integral representation of a signed Radon measure:
$\int f\,d\xi^+ - \int f\,d\xi^- = \xi(f)$ for all $f \in C_c(\mathbb{R}^n, \mathbb{R})$. -/
theorem integral_posPart_sub_negPart {n : ℕ} (ξ : SignedRadonMeasure n)
    (f : C_c(EuclideanSpace ℝ (Fin n), ℝ)) :
    ∫ x, f x ∂ξ.posPart - ∫ x, f x ∂ξ.negPart = ξ.toLinearMap f :=
  TauCeti.RealRMK.integral_rieszMeasure_posPart_sub_integral_rieszMeasure_negPart ξ.bddAbove' f

private theorem positiveLinearMap_ext_nonneg {n : ℕ}
    {P₁ P₂ : C_c(EuclideanSpace ℝ (Fin n), ℝ) →ₚ[ℝ] ℝ}
    (h : ∀ f : C_c(EuclideanSpace ℝ (Fin n), ℝ), 0 ≤ f → P₁ f = P₂ f) : P₁ = P₂ := by
  ext f
  have hdecomp : f = f.nnrealPart.toReal - (-f).nnrealPart.toReal := by
    ext x
    simp only [coe_sub, Pi.sub_apply, coe_neg, Pi.neg_apply, toReal_apply, nnrealPart_apply,
      Real.coe_toNNReal']
    rcases le_total 0 (f x) with hx | hx
    · rw [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx), sub_zero]
    · rw [max_eq_right hx, max_eq_left (neg_nonneg.mpr hx), zero_sub, neg_neg]
  rw [hdecomp, map_sub, map_sub, h _ toReal_nonneg, h _ toReal_nonneg]

private theorem rieszMeasure_mono {n : ℕ}
    {P₁ P₂ : C_c(EuclideanSpace ℝ (Fin n), ℝ) →ₚ[ℝ] ℝ}
    (h : ∀ f : C_c(EuclideanSpace ℝ (Fin n), ℝ), 0 ≤ f → P₁ f ≤ P₂ f) :
    RealRMK.rieszMeasure P₁ ≤ RealRMK.rieszMeasure P₂ := by
  let E := EuclideanSpace ℝ (Fin n)
  let μ₁ := RealRMK.rieszMeasure P₁; let μ₂ := RealRMK.rieszMeasure P₂
  have hK : ∀ ⦃K : Set E⦄, IsCompact K → μ₁ K ≤ μ₂ K := fun K hK ↦
    ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ by
      obtain ⟨V, hKV, hV_open, hV_le⟩ :=
        exists_isOpen_le_add K μ₂ (ne_of_gt (ENNReal.coe_lt_coe.mpr hε))
      obtain ⟨f₀, hf1, hf2, hf3, hf4⟩ :=
        exists_continuousMap_one_of_isCompact_subset_isOpen hK hV_open hKV
      let f : C_c(E, ℝ) := ⟨f₀, hasCompactSupport_def.mpr hf2⟩
      have hfK : ∀ x ∈ K, f x = 1 := fun x hx ↦ hf1 hx
      have hfIcc : ∀ x : E, 0 ≤ f x ∧ f x ≤ 1 := fun x ↦ ⟨(hf4 x).1, (hf4 x).2⟩
      exact (RealRMK.rieszMeasure_le_of_eq_one P₁ (fun x ↦ (hfIcc x).1) hK hfK).trans
        ((ENNReal.ofReal_le_ofReal (h f (le_def.mpr fun x ↦ (hfIcc x).1))).trans
          ((RealRMK.le_rieszMeasure_tsupport_subset P₂ hfIcc hf3).trans hV_le))
  refine Measure.le_iff.mpr fun s _ ↦ ?_
  rw [Set.measure_eq_iInf_isOpen s μ₂]
  refine le_iInf₂ fun U hsU ↦ le_iInf fun hUo ↦ (measure_mono hsU).trans ?_
  rw [Measure.Regular.innerRegular.measure_eq_iSup hUo]
  exact iSup₂_le fun K hKU ↦ iSup_le fun (hKc : IsCompact K) ↦ (hK hKc).trans (measure_mono hKU)

private theorem rieszMeasure_add {n : ℕ}
    (P₁ P₂ : C_c(EuclideanSpace ℝ (Fin n), ℝ) →ₚ[ℝ] ℝ) :
    RealRMK.rieszMeasure (P₁ + P₂) = RealRMK.rieszMeasure P₁ + RealRMK.rieszMeasure P₂ := by
  have : IsLocallyFiniteMeasure (RealRMK.rieszMeasure P₁ + RealRMK.rieszMeasure P₂) :=
    isLocallyFiniteMeasure_add _ _
  have : (RealRMK.rieszMeasure P₁ + RealRMK.rieszMeasure P₂).Regular :=
    Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
  refine Measure.ext_of_integral_eq_on_compactlySupported fun f ↦ ?_
  rw [RealRMK.integral_rieszMeasure, integral_add_measure f.integrable f.integrable,
    RealRMK.integral_rieszMeasure, RealRMK.integral_rieszMeasure]; rfl

private theorem rieszMeasure_zero (n : ℕ) :
    RealRMK.rieszMeasure (0 : C_c(EuclideanSpace ℝ (Fin n), ℝ) →ₚ[ℝ] ℝ) = 0 :=
  Measure.ext_of_integral_eq_on_compactlySupported (by simp)

/-- Embed a locally finite positive Borel measure $\mu$ on $\mathbb{R}^n$ as a signed Radon
measure. -/
def ofMeasure {n : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin n))) [IsLocallyFiniteMeasure μ] :
    SignedRadonMeasure n where
  toLinearMap := (CompactlySupportedContinuousMap.integralPositiveLinearMap μ).toLinearMap
  bddAbove' f := by
    exact ⟨∫ x, f x ∂μ, by
      rintro _ ⟨g, ⟨_, hgf⟩, rfl⟩; exact integral_mono g.integrable f.integrable (le_def.mp hgf)⟩

@[simp] theorem toLinearMap_ofMeasure_apply {n : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin n)))
    [IsLocallyFiniteMeasure μ] (f : C_c(EuclideanSpace ℝ (Fin n), ℝ)) :
    (ofMeasure μ).toLinearMap f = ∫ x, f x ∂μ := rfl
@[simp] theorem posPart_ofMeasure {n : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin n)))
    [IsLocallyFiniteMeasure μ] : (ofMeasure μ).posPart = μ := by
  have : μ.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μ
  rw [posPart, show TauCeti.RealRMK.posPart (ofMeasure μ).toLinearMap (ofMeasure μ).bddAbove' =
    CompactlySupportedContinuousMap.integralPositiveLinearMap μ from
      positiveLinearMap_ext_nonneg fun f hf ↦ le_antisymm
        (TauCeti.RealRMK.posPart_apply_le_of_le (ofMeasure μ).bddAbove'
          (CompactlySupportedContinuousMap.integralPositiveLinearMap μ) (fun _ _ ↦ le_rfl) hf)
        (TauCeti.RealRMK.apply_le_posPart_apply (ofMeasure μ).bddAbove' hf le_rfl),
    RealRMK.rieszMeasure_integralPositiveLinearMap]
@[simp] theorem negPart_ofMeasure {n : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin n)))
    [IsLocallyFiniteMeasure μ] : (ofMeasure μ).negPart = 0 := by
  rw [negPart, show TauCeti.RealRMK.negPart (ofMeasure μ).toLinearMap (ofMeasure μ).bddAbove' = 0
    from positiveLinearMap_ext_nonneg fun f hf ↦ le_antisymm
      (TauCeti.RealRMK.negPart_apply_le (ofMeasure μ).bddAbove' hf fun g hg _ ↦ by
        change -(∫ x, g x ∂μ) ≤ 0; exact neg_nonpos.mpr (integral_nonneg (le_def.mp hg)))
      ((TauCeti.RealRMK.negPart _ (ofMeasure μ).bddAbove').map_nonneg hf), rieszMeasure_zero]
@[simp] theorem totalVariation_ofMeasure {n : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin n)))
    [IsLocallyFiniteMeasure μ] : (ofMeasure μ).totalVariation = μ := by
  rw [totalVariation_def, posPart_ofMeasure, negPart_ofMeasure, add_zero]
theorem tendsto_ofMeasure_iff_tendstoVaguely {n : ℕ} {ι : Type*} {l : Filter ι}
    {μs : ι → Measure (EuclideanSpace ℝ (Fin n))} [∀ i, IsLocallyFiniteMeasure (μs i)]
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsLocallyFiniteMeasure μ] :
    Tendsto (fun i ↦ ofMeasure (μs i)) l (𝓝 (ofMeasure μ)) ↔ TendstoVaguely l μs μ := by
  rw [tendsto_signedRadonMeasure_iff, tendstoVaguely_iff]; simp only [toLinearMap_ofMeasure_apply]
@[simp] theorem posPart_zero (n : ℕ) : (0 : SignedRadonMeasure n).posPart = 0 := by
  rw [show (0 : SignedRadonMeasure n) = ofMeasure (0 : Measure (EuclideanSpace ℝ (Fin n))) by
    ext f; simp, posPart_ofMeasure]
@[simp] theorem negPart_zero (n : ℕ) : (0 : SignedRadonMeasure n).negPart = 0 := by
  rw [show (0 : SignedRadonMeasure n) = ofMeasure (0 : Measure (EuclideanSpace ℝ (Fin n))) by
    ext f; simp, negPart_ofMeasure]
@[simp] theorem totalVariation_zero (n : ℕ) : (0 : SignedRadonMeasure n).totalVariation = 0 := by
  rw [totalVariation_def, posPart_zero, negPart_zero, add_zero]
@[simp] theorem posPart_neg {n : ℕ} (ξ : SignedRadonMeasure n) : (-ξ).posPart = ξ.negPart := by
  rw [posPart, negPart, show TauCeti.RealRMK.posPart (-ξ).toLinearMap (-ξ).bddAbove' =
    TauCeti.RealRMK.negPart ξ.toLinearMap ξ.bddAbove' from positiveLinearMap_ext_nonneg fun f hf ↦
      by rw [TauCeti.RealRMK.posPart_apply_of_nonneg (-ξ).bddAbove' hf,
           TauCeti.RealRMK.negPart_apply_of_nonneg ξ.bddAbove' hf]; simp]
@[simp] theorem negPart_neg {n : ℕ} (ξ : SignedRadonMeasure n) : (-ξ).negPart = ξ.posPart := by
  have h := posPart_neg (-ξ); rwa [neg_neg, eq_comm] at h
@[simp] theorem totalVariation_neg {n : ℕ} (ξ : SignedRadonMeasure n) :
    (-ξ).totalVariation = ξ.totalVariation := by
  rw [totalVariation_def, posPart_neg, negPart_neg, add_comm, totalVariation_def]
theorem posPart_add_le {n : ℕ} (ξ η : SignedRadonMeasure n) :
    (ξ + η).posPart ≤ ξ.posPart + η.posPart := by
  rw [posPart, posPart, posPart, ← rieszMeasure_add]
  exact rieszMeasure_mono fun f hf ↦
    TauCeti.RealRMK.posPart_apply_le_of_le (ξ + η).bddAbove' _ (fun g hg ↦
      add_le_add (TauCeti.RealRMK.apply_le_posPart_apply ξ.bddAbove' hg le_rfl)
        (TauCeti.RealRMK.apply_le_posPart_apply η.bddAbove' hg le_rfl)) hf
theorem negPart_add_le {n : ℕ} (ξ η : SignedRadonMeasure n) :
    (ξ + η).negPart ≤ ξ.negPart + η.negPart := by
  have h := posPart_add_le (-ξ) (-η); rwa [← neg_add, posPart_neg, posPart_neg, posPart_neg] at h

/-- Subadditivity of total variation: $|\xi + \eta| \le |\xi| + |\eta|$. -/
theorem totalVariation_add_le {n : ℕ} (ξ η : SignedRadonMeasure n) :
    (ξ + η).totalVariation ≤ ξ.totalVariation + η.totalVariation :=
  (add_le_add (posPart_add_le ξ η) (negPart_add_le ξ η)).trans_eq
    (by simp only [totalVariation_def]; abel)

theorem posPart_smul_of_nonneg {n : ℕ} {c : ℝ} (hc : 0 ≤ c) (ξ : SignedRadonMeasure n) :
    (c • ξ).posPart = ENNReal.ofReal c • ξ.posPart := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp
  · have : IsLocallyFiniteMeasure (ENNReal.ofReal c • ξ.posPart) :=
      ξ.posPart.isLocallyFiniteMeasure_smul ENNReal.ofReal_ne_top
    have : (ENNReal.ofReal c • ξ.posPart).Regular :=
      Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
    refine Measure.ext_of_integral_eq_on_compactlySupported fun f ↦ ?_
    let P_base := TauCeti.RealRMK.posPart ξ.toLinearMap ξ.bddAbove'
    let Pc : C_c(EuclideanSpace ℝ (Fin n), ℝ) →ₚ[ℝ] ℝ :=
      PositiveLinearMap.mk₀ (c • P_base.toLinearMap) fun g hg ↦
        mul_nonneg hc (P_base.map_nonneg hg)
    have hP : TauCeti.RealRMK.posPart (c • ξ).toLinearMap (c • ξ).bddAbove' = Pc :=
      positiveLinearMap_ext_nonneg fun g hg ↦ le_antisymm
        (TauCeti.RealRMK.posPart_apply_le_of_le (c • ξ).bddAbove' Pc (fun h hh ↦ by
          change c * ξ.toLinearMap h ≤ c * P_base h
          exact mul_le_mul_of_nonneg_left
            (TauCeti.RealRMK.apply_le_posPart_apply ξ.bddAbove' hh le_rfl) hc) hg)
        (by
          change c * P_base g ≤ _; rw [← le_div_iff₀' hc_pos]
          refine TauCeti.RealRMK.posPart_apply_le ξ.bddAbove' hg fun h hh hhg ↦ ?_
          rw [le_div_iff₀' hc_pos]
          exact TauCeti.RealRMK.apply_le_posPart_apply (c • ξ).bddAbove' hh hhg)
    rw [integral_posPart, hP, integral_smul_measure, ENNReal.toReal_ofReal hc, smul_eq_mul,
      integral_posPart]; rfl

/-- Homogeneity of total variation: $|c \cdot \xi| = |c| \cdot |\xi|$. -/
@[simp] theorem totalVariation_smul {n : ℕ} (c : ℝ) (ξ : SignedRadonMeasure n) :
    (c • ξ).totalVariation = ENNReal.ofReal |c| • ξ.totalVariation := by
  rcases le_or_gt 0 c with hc | hc
  · have hneg : (c • ξ).negPart = ENNReal.ofReal c • ξ.negPart := by
      rw [← posPart_neg, ← smul_neg, posPart_smul_of_nonneg hc, posPart_neg]
    rw [abs_of_nonneg hc, totalVariation_def, posPart_smul_of_nonneg hc, hneg,
      totalVariation_def, smul_add]
  · have hc' : 0 ≤ -c := neg_nonneg.mpr hc.le
    have hneg : ((-c) • ξ).negPart = ENNReal.ofReal (-c) • ξ.negPart := by
      rw [← posPart_neg, ← smul_neg, posPart_smul_of_nonneg hc', posPart_neg]
    have h_eq : c • ξ = -((-c) • ξ) := by rw [neg_smul, neg_neg]
    rw [h_eq, totalVariation_neg, abs_of_neg hc, totalVariation_def,
      posPart_smul_of_nonneg hc', hneg, totalVariation_def, smul_add]

end SignedRadonMeasure

/-- The linear subspace $\mathfrak{M}$ of signed Radon measures $\xi$ on $\mathbb{R}^n$ whose
total variation $|\xi| = \xi^+ + \xi^-$ satisfies the far-field integrability condition
$\int_{\|y\| > 1} \|y\|^{\alpha - n}\,d|\xi|(y) < \infty$ (equivalently $|\xi| \in \mathfrak{M}^+$
when $0 < \alpha < n$). -/
def rieszSignedSubmodule (n : ℕ) (α : ℝ) : Submodule ℝ (SignedRadonMeasure n) where
  carrier := {ξ | ∫⁻ y in {y | 1 < ‖y‖}, ‖y‖ₑ ^ (α - (n : ℝ)) ∂ξ.totalVariation < ⊤}
  add_mem' {ξ η} hξ hη := by
    refine (lintegral_mono' (Measure.restrict_mono subset_rfl (ξ.totalVariation_add_le η))
      le_rfl).trans_lt ?_
    rw [Measure.restrict_add, lintegral_add_measure]; exact ENNReal.add_lt_top.mpr ⟨hξ, hη⟩
  zero_mem' := by
    change ∫⁻ y in {y | 1 < ‖y‖}, ‖y‖ₑ ^ (α - (n : ℝ)) ∂(0 : SignedRadonMeasure n).totalVariation <
      ⊤; simp
  smul_mem' c {ξ} hξ := by
    change ∫⁻ y in {y | 1 < ‖y‖}, ‖y‖ₑ ^ (α - (n : ℝ)) ∂(c • ξ).totalVariation < ⊤
    rw [SignedRadonMeasure.totalVariation_smul, Measure.restrict_smul, lintegral_smul_measure,
      smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hξ

theorem mem_rieszSignedSubmodule_def {n : ℕ} {α : ℝ} {ξ : SignedRadonMeasure n} :
    ξ ∈ rieszSignedSubmodule n α ↔
      ∫⁻ y in {y | 1 < ‖y‖}, ‖y‖ₑ ^ (α - (n : ℝ)) ∂ξ.totalVariation < ⊤ := Iff.rfl
theorem mem_rieszSignedSubmodule_iff {n : ℕ} {α : ℝ} (hα0 : 0 < α) (hαn : α < (n : ℝ))
    {ξ : SignedRadonMeasure n} :
    ξ ∈ rieszSignedSubmodule n α ↔ IsRieszAdmissible n α ξ.totalVariation :=
  mem_rieszSignedSubmodule_def.trans
    (isRieszAdmissible_iff_farField_lintegral_lt_top hα0 hαn ξ.totalVariation).symm
theorem isRieszAdmissible_posPart_of_mem_rieszSignedSubmodule {n : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hαn : α < (n : ℝ)) {ξ : SignedRadonMeasure n}
    (hξ : ξ ∈ rieszSignedSubmodule n α) : IsRieszAdmissible n α ξ.posPart :=
  ((mem_rieszSignedSubmodule_iff hα0 hαn).mp hξ).mono ξ.le_totalVariation_posPart
theorem isRieszAdmissible_negPart_of_mem_rieszSignedSubmodule {n : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hαn : α < (n : ℝ)) {ξ : SignedRadonMeasure n}
    (hξ : ξ ∈ rieszSignedSubmodule n α) : IsRieszAdmissible n α ξ.negPart :=
  ((mem_rieszSignedSubmodule_iff hα0 hαn).mp hξ).mono ξ.le_totalVariation_negPart

/-- The signed $\alpha$-Riesz potential $\kappa_\alpha \xi(x) = \kappa_\alpha \xi^+(x) -
\kappa_\alpha \xi^-(x)$ of a signed Radon measure $\xi$ on $\mathbb{R}^n$, valued in `EReal`. -/
def rieszSignedPotential (n : ℕ) (α : ℝ) (ξ : SignedRadonMeasure n)
    (x : EuclideanSpace ℝ (Fin n)) : EReal :=
  (rieszPotential n α ξ.posPart x : EReal) - (rieszPotential n α ξ.negPart x : EReal)

theorem rieszSignedPotential_def (n : ℕ) (α : ℝ) (ξ : SignedRadonMeasure n)
    (x : EuclideanSpace ℝ (Fin n)) :
    rieszSignedPotential n α ξ x =
      (rieszPotential n α ξ.posPart x : EReal) - (rieszPotential n α ξ.negPart x : EReal) := rfl
@[simp] theorem rieszSignedPotential_zero (n : ℕ) (α : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    rieszSignedPotential n α 0 x = 0 := by simp [rieszSignedPotential_def]
@[simp] theorem rieszSignedPotential_ofMeasure (n : ℕ) (α : ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin n))) [IsLocallyFiniteMeasure μ]
    (x : EuclideanSpace ℝ (Fin n)) :
    rieszSignedPotential n α (SignedRadonMeasure.ofMeasure μ) x =
      (rieszPotential n α μ x : EReal) := by simp [rieszSignedPotential_def]

/-! ### 5. Deny's classical principle of positivity of mass -/

private def unitAnnulus (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) := {z | 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 2}
private theorem measurableSet_unitAnnulus (n : ℕ) : MeasurableSet (unitAnnulus n) :=
  (isClosed_le continuous_const continuous_norm).measurableSet.inter
    (isClosed_le continuous_norm continuous_const).measurableSet
private theorem volume_unitAnnulus_pos {n : ℕ} (hn : 1 ≤ n) : 0 < volume (unitAnnulus n) := by
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ (3 / 2 : ℝ)
  have he₀ : ‖e₀‖ = 3 / 2 := by
    rw [PiLp.norm_single, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  refine (measure_ball_pos volume e₀ (by norm_num : (0 : ℝ) < 1 / 2)).trans_le (measure_mono ?_)
  intro z hz; rw [mem_ball, dist_eq_norm] at hz
  exact ⟨by have := norm_sub_rev e₀ z ▸ norm_sub_norm_le e₀ z; linarith,
    by have := sub_add_cancel z e₀ ▸ norm_add_le (z - e₀) e₀; linarith⟩
private theorem volume_unitAnnulus_lt_top (n : ℕ) : volume (unitAnnulus n) < ⊤ :=
  (measure_mono (s := unitAnnulus n) (t := closedBall 0 2) fun _ hz ↦ by
    simpa [mem_closedBall_zero_iff] using hz.2).trans_lt measure_closedBall_lt_top

/-- Annular averaging kernel $\Psi(w) = |A_1|^{-1} \int_{A_1} \|z\|^{n - \alpha}
\|z - w\|^{\alpha - n}\,dz$ used in the scaling proof of Deny's principle of positivity of mass. -/
private def rieszAnnularAvg (n : ℕ) (α : ℝ) (w : EuclideanSpace ℝ (Fin n)) : ℝ≥0∞ :=
  (volume (unitAnnulus n))⁻¹ *
    ∫⁻ z in unitAnnulus n, ‖z‖ₑ ^ ((n : ℝ) - α) * rieszKernel n α z w ∂volume
private theorem measurable_rieszAnnularAvg (n : ℕ) (α : ℝ) : Measurable (rieszAnnularAvg n α) :=
  (((ENNReal.continuous_rpow_const.comp continuous_fst.eNorm).measurable.mul
    (measurable_rieszKernel n α)).lintegral_prod_left').const_mul _
private theorem rieszAnnularAvg_zero {n : ℕ} (hn : 1 ≤ n) (α : ℝ) :
    rieszAnnularAvg n α 0 = 1 := by
  rw [rieszAnnularAvg, show (∫⁻ z in unitAnnulus n,
      ‖z‖ₑ ^ ((n : ℝ) - α) * rieszKernel n α z 0 ∂volume) = volume (unitAnnulus n) by
    refine (setLIntegral_congr_fun (measurableSet_unitAnnulus n)
      (g := fun _ ↦ (1 : ℝ≥0∞)) fun z hz ↦ ?_).trans (setLIntegral_one (unitAnnulus n))
    have hz0 : ‖z‖ₑ ≠ 0 := eNorm_ne_zero.mpr (norm_pos_iff.mp (zero_lt_one.trans_le hz.1))
    rw [rieszKernel_def, sub_zero, ← ENNReal.rpow_add _ _ hz0 eNorm_ne_top,
      sub_add_sub_cancel, sub_self, ENNReal.rpow_zero],
    ENNReal.inv_mul_cancel (volume_unitAnnulus_pos hn).ne' (volume_unitAnnulus_lt_top n).ne]

private theorem tendsto_rieszAnnularAvg_zero {n : ℕ} (hn : 1 ≤ n) (α : ℝ) (hαn : α < (n : ℝ)) :
    Tendsto (rieszAnnularAvg n α) (𝓝 0) (𝓝 1) := by
  let E := EuclideanSpace ℝ (Fin n); rw [← rieszAnnularAvg_zero hn α]
  refine ENNReal.Tendsto.const_mul (tendsto_lintegral_filter_of_dominated_convergence'
    (fun _ ↦ ENNReal.ofReal (4 ^ ((n : ℝ) - α)))
    (Eventually.of_forall fun w ↦
      ((ENNReal.continuous_rpow_const.comp continuous_eNorm).measurable.mul
        (measurable_rieszKernel_left α w)).aemeasurable) ?_ ?_ ?_)
    (Or.inr (ENNReal.inv_ne_top.mpr (volume_unitAnnulus_pos hn).ne'))
  · filter_upwards [Metric.ball_mem_nhds (0 : E) (by norm_num : (0 : ℝ) < 1 / 2)] with w hw
    have hw_le : ‖w‖ ≤ 1 / 2 := (mem_ball_zero_iff.mp hw).le
    filter_upwards [ae_restrict_mem (measurableSet_unitAnnulus n)] with z hz
    have hzw : (1 / 2 : ℝ) ≤ ‖z - w‖ := by have := norm_sub_norm_le z w; linarith [hz.1]
    have hzw_ne : z ≠ w := fun h_eq ↦ by rw [h_eq, sub_self, norm_zero] at hzw; linarith
    have hz_pos : 0 < ‖z‖ := zero_lt_one.trans_le hz.1
    rw [rieszKernel_of_ne hzw_ne, ← ofReal_norm, ENNReal.ofReal_rpow_of_pos hz_pos,
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ((mul_le_mul (Real.rpow_le_rpow hz_pos.le hz.2
      (sub_nonneg.mpr hαn.le)) (Real.rpow_le_rpow_of_nonpos (by norm_num) hzw
      (sub_nonpos.mpr hαn.le)) (by positivity) (by positivity)).trans_eq ?_)
    rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num), neg_sub,
      ← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
  · rw [lintegral_const, Measure.restrict_apply_univ]
    exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (volume_unitAnnulus_lt_top n)).ne
  · filter_upwards [ae_restrict_mem (measurableSet_unitAnnulus n)] with z _
    exact ENNReal.Tendsto.const_mul ((continuous_rieszKernel_right α z).tendsto 0)
      (Or.inr (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr hαn.le) eNorm_ne_top))

private theorem exists_rieszAnnularAvg_le {n : ℕ} {α : ℝ} (hα0 : 0 < α) (hαn : α < (n : ℝ)) :
    ∃ M : ℝ≥0∞, M < ⊤ ∧ ∀ w : EuclideanSpace ℝ (Fin n), rieszAnnularAvg n α w ≤ M := by
  let E := EuclideanSpace ℝ (Fin n); have hn_pos : (0 : ℝ) < (n : ℝ) := hα0.trans hαn
  have hn1 : 1 ≤ n := by exact_mod_cast Nat.pos_of_ne_zero (fun h ↦ by simp [h] at hn_pos)
  let κ : ℝ := α / (n : ℝ); have hκ0 : 0 < κ := div_pos hα0 hn_pos
  have hκ1 : κ ≤ 1 := (div_le_one hn_pos).mpr hαn.le
  have hexp : (Module.finrank ℝ E : ℝ) * (κ - 1) = α - (n : ℝ) := by
    rw [finrank_euclideanSpace_fin]; dsimp only [κ]; field_simp [hn_pos.ne']
  let Cker : ℝ≥0∞ := ENNReal.ofReal (κ⁻¹ * volume.real (ball (0 : E) 1) ^ (1 - κ)) *
    volume (unitAnnulus n) ^ κ
  refine ⟨(volume (unitAnnulus n))⁻¹ * (ENNReal.ofReal (2 ^ ((n : ℝ) - α)) * Cker),
    ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (volume_unitAnnulus_pos hn1))
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.rpow_lt_top_of_nonneg hκ0.le (volume_unitAnnulus_lt_top n).ne))),
    fun w ↦ mul_le_mul_right ?_ _⟩
  refine ((setLIntegral_mono' (measurableSet_unitAnnulus n)
    (g := fun z ↦ ENNReal.ofReal (2 ^ ((n : ℝ) - α)) * rieszKernel n α w z) fun z hz ↦ ?_).trans_eq
    (lintegral_const_mul' (ENNReal.ofReal (2 ^ ((n : ℝ) - α)))
      (fun z ↦ rieszKernel n α w z) ENNReal.ofReal_ne_top)).trans ?_
  · rw [rieszKernel_comm]; refine mul_le_mul_left ?_ _
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_pos (zero_lt_one.trans_le hz.1)]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg z) hz.2 (sub_nonneg.mpr hαn.le))
  · simp_rw [rieszKernel_def, ← hexp]
    exact mul_le_mul_right
      (TauCeti.setLIntegral_enorm_sub_rpow_le hκ0 hκ1 (measurableSet_unitAnnulus n) w) _

private theorem rieszAnnularAvg_scaling {n : ℕ} (α : ℝ)
    (ρ : Measure (EuclideanSpace ℝ (Fin n))) [SFinite ρ] {R : ℝ} (hR : 0 < R) :
    (volume (unitAnnulus n))⁻¹ * (ENNReal.ofReal (R ^ n))⁻¹ *
        (∫⁻ x in {x | R ≤ ‖x‖ ∧ ‖x‖ ≤ 2 * R},
          ‖x‖ₑ ^ ((n : ℝ) - α) * rieszPotential n α ρ x ∂volume) =
      ∫⁻ y, rieszAnnularAvg n α (R⁻¹ • y) ∂ρ := by
  let E := EuclideanSpace ℝ (Fin n)
  let AR : Set E := {x | R ≤ ‖x‖ ∧ ‖x‖ ≤ 2 * R}
  have hAR : MeasurableSet AR :=
    (isClosed_le continuous_const continuous_norm).measurableSet.inter
      (isClosed_le continuous_norm continuous_const).measurableSet
  have hRinv_pos : 0 < R⁻¹ := inv_pos.mpr hR
  have hswap : (∫⁻ x in AR, ‖x‖ₑ ^ ((n : ℝ) - α) * rieszPotential n α ρ x ∂volume) =
      ∫⁻ y, ∫⁻ x in AR, ‖x‖ₑ ^ ((n : ℝ) - α) * rieszKernel n α x y ∂volume ∂ρ := by
    have hpull : ∀ x : E, ‖x‖ₑ ^ ((n : ℝ) - α) * rieszPotential n α ρ x =
        ∫⁻ y, ‖x‖ₑ ^ ((n : ℝ) - α) * rieszKernel n α x y ∂ρ := fun x ↦ by
      rw [rieszPotential_def, ← lintegral_const_mul _ (measurable_rieszKernel_right α x)]
    simp_rw [hpull]
    exact lintegral_lintegral_swap
      (((ENNReal.continuous_rpow_const.comp continuous_fst.eNorm).measurable.mul
        (measurable_rieszKernel n α)).aemeasurable)
  have hinner : ∀ y : E,
      (∫⁻ x in AR, ‖x‖ₑ ^ ((n : ℝ) - α) * rieszKernel n α x y ∂volume) =
        ENNReal.ofReal (R ^ n) *
          ∫⁻ z in unitAnnulus n, ‖z‖ₑ ^ ((n : ℝ) - α) * rieszKernel n α z (R⁻¹ • y) ∂volume := by
    intro y
    let g : E → ℝ≥0∞ := (unitAnnulus n).indicator
      fun z ↦ ‖z‖ₑ ^ ((n : ℝ) - α) * rieszKernel n α z (R⁻¹ • y)
    have hg_meas : Measurable g :=
      ((ENNReal.continuous_rpow_const.comp continuous_eNorm).measurable.mul
        (measurable_rieszKernel_left α (R⁻¹ • y))).indicator (measurableSet_unitAnnulus n)
    have hcomp : ∀ x : E, g (R⁻¹ • x) =
        AR.indicator (fun x ↦ ‖x‖ₑ ^ ((n : ℝ) - α) * rieszKernel n α x y) x := fun x ↦ by
      have hmem : R⁻¹ • x ∈ unitAnnulus n ↔ x ∈ AR := by
        change (1 ≤ ‖R⁻¹ • x‖ ∧ ‖R⁻¹ • x‖ ≤ 2) ↔ R ≤ ‖x‖ ∧ ‖x‖ ≤ 2 * R
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hRinv_pos, le_inv_mul_iff₀ hR, mul_one,
          inv_mul_le_iff₀ hR, mul_comm R 2]
      dsimp only [g]
      by_cases hx : x ∈ AR
      · rw [indicator_of_mem (hmem.mpr hx), indicator_of_mem hx, rieszKernel_def, rieszKernel_def,
          ← smul_sub, eNorm_smul, eNorm_smul, Real.eNorm_eq_ofReal hRinv_pos.le,
          ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top eNorm_ne_top,
          ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top eNorm_ne_top,
          ENNReal.ofReal_rpow_of_pos hRinv_pos, ENNReal.ofReal_rpow_of_pos hRinv_pos]
        have hcancel : ENNReal.ofReal ((R⁻¹) ^ ((n : ℝ) - α)) *
            ENNReal.ofReal ((R⁻¹) ^ (α - (n : ℝ))) = 1 := by
          rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hRinv_pos,
            sub_add_sub_cancel, sub_self, Real.rpow_zero, ENNReal.ofReal_one]
        rw [show (ENNReal.ofReal ((R⁻¹) ^ ((n : ℝ) - α)) * ‖x‖ₑ ^ ((n : ℝ) - α)) *
            (ENNReal.ofReal ((R⁻¹) ^ (α - (n : ℝ))) * ‖x - y‖ₑ ^ (α - (n : ℝ))) =
          (ENNReal.ofReal ((R⁻¹) ^ ((n : ℝ) - α)) * ENNReal.ofReal ((R⁻¹) ^ (α - (n : ℝ)))) *
            (‖x‖ₑ ^ ((n : ℝ) - α) * ‖x - y‖ₑ ^ (α - (n : ℝ))) by ring, hcancel, one_mul]
      · rw [indicator_of_notMem (mt hmem.mp hx), indicator_of_notMem hx]
    have hmap := Measure.map_addHaar_smul (μ := (volume : Measure E)) hRinv_pos.ne'
    rw [finrank_euclideanSpace_fin, inv_pow, inv_inv, abs_of_pos (pow_pos hR n)] at hmap
    rw [← lintegral_indicator hAR, lintegral_congr fun x ↦ (hcomp x).symm,
      ← lintegral_map hg_meas (measurable_const_smul R⁻¹), hmap, lintegral_smul_measure,
      smul_eq_mul, lintegral_indicator (measurableSet_unitAnnulus n)]
  rw [hswap]; simp_rw [hinner]
  have hmeas_int : Measurable (fun y : E ↦
      ∫⁻ z in unitAnnulus n, ‖z‖ₑ ^ ((n : ℝ) - α) * rieszKernel n α z (R⁻¹ • y) ∂volume) :=
    ((ENNReal.continuous_rpow_const.comp continuous_fst.eNorm).measurable.mul
      ((measurable_rieszKernel n α).comp
        (measurable_fst.prodMk ((measurable_const_smul R⁻¹).comp measurable_snd))))
      |>.lintegral_prod_left'
  rw [lintegral_const_mul _ hmeas_int, mul_assoc ((volume (unitAnnulus n))⁻¹),
    ← mul_assoc (ENNReal.ofReal (R ^ n))⁻¹,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (pow_pos hR n)).ne' ENNReal.ofReal_ne_top,
    one_mul, ← lintegral_const_mul _ hmeas_int]; rfl

/-- **Deny's classical principle of positivity of mass** (almost-everywhere version): for
$0 < \alpha < n$, s-finite Borel measures $\mu, \nu$ on $\mathbb{R}^n$, if
$\kappa_\alpha \mu \le \kappa_\alpha \nu$ Lebesgue almost everywhere on $\mathbb{R}^n$, then
$\mu(\mathbb{R}^n) \le \nu(\mathbb{R}^n)$. -/
theorem measure_univ_le_of_rieszPotential_le_ae {n : ℕ} {α : ℝ} (hα0 : 0 < α) (hαn : α < (n : ℝ))
    {μ ν : Measure (EuclideanSpace ℝ (Fin n))} [SFinite μ] [SFinite ν]
    (hle : ∀ᵐ x ∂volume, rieszPotential n α μ x ≤ rieszPotential n α ν x) : μ univ ≤ ν univ := by
  rcases eq_or_ne (ν univ) ⊤ with hν_top | hν_fin
  · exact hν_top ▸ le_top
  have : IsFiniteMeasure ν := ⟨hν_fin.lt_top⟩; have hn_pos : (0 : ℝ) < (n : ℝ) := hα0.trans hαn
  have hn1 : 1 ≤ n := by exact_mod_cast Nat.pos_of_ne_zero (fun h ↦ by simp [h] at hn_pos)
  let R : ℕ → ℝ := fun k ↦ (k : ℝ) + 1
  have hR_pos : ∀ k : ℕ, 0 < R k := fun _ ↦ by dsimp only [R]; positivity
  have hstep : ∀ k : ℕ, (∫⁻ y, rieszAnnularAvg n α ((R k)⁻¹ • y) ∂μ) ≤
      ∫⁻ y, rieszAnnularAvg n α ((R k)⁻¹ • y) ∂ν := fun k ↦ by
    rw [← rieszAnnularAvg_scaling α μ (hR_pos k), ← rieszAnnularAvg_scaling α ν (hR_pos k)]
    refine mul_le_mul_right (lintegral_mono_ae ?_) _
    filter_upwards [ae_restrict_of_ae hle] with x hx; exact mul_le_mul_right hx _
  have hpt_lim : ∀ y : EuclideanSpace ℝ (Fin n),
      Tendsto (fun k : ℕ ↦ rieszAnnularAvg n α ((R k)⁻¹ • y)) atTop (𝓝 1) := fun y ↦ by
    have hinv : Tendsto (fun k : ℕ ↦ (R k)⁻¹) atTop (𝓝 (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
    exact (tendsto_rieszAnnularAvg_zero hn1 α hαn).comp (by simpa using hinv.smul_const y)
  have hmeas_k := fun k ↦ (measurable_rieszAnnularAvg n α).comp (measurable_const_smul (R k)⁻¹)
  obtain ⟨M, hM_top, hM_le⟩ := exists_rieszAnnularAvg_le hα0 hαn
  have hdct := tendsto_lintegral_of_dominated_convergence (μ := ν) (fun _ ↦ M) hmeas_k
    (fun k ↦ .of_forall fun y ↦ hM_le ((R k)⁻¹ • y))
    (by rw [lintegral_const]; exact (ENNReal.mul_lt_top hM_top (measure_lt_top ν univ)).ne)
    (.of_forall hpt_lim)
  rw [← lintegral_one, lintegral_congr fun y ↦ (hpt_lim y).liminf_eq.symm]
  exact ((lintegral_liminf_le hmeas_k).trans (liminf_le_liminf (.of_forall hstep))).trans_eq
    (hdct.liminf_eq.trans (by simp))
/-- **Deny's classical principle of positivity of mass** (everywhere version): for $0 < \alpha < n$,
s-finite Borel measures $\mu, \nu$ on $\mathbb{R}^n$, if
$\kappa_\alpha \mu(x) \le \kappa_\alpha \nu(x)$ for all $x \in \mathbb{R}^n$, then
$\mu(\mathbb{R}^n) \le \nu(\mathbb{R}^n)$. -/
theorem measure_univ_le_of_rieszPotential_le {n : ℕ} {α : ℝ} (hα0 : 0 < α) (hαn : α < (n : ℝ))
    {μ ν : Measure (EuclideanSpace ℝ (Fin n))} [SFinite μ] [SFinite ν]
    (hle : ∀ x, rieszPotential n α μ x ≤ rieszPotential n α ν x) : μ univ ≤ ν univ :=
  measure_univ_le_of_rieszPotential_le_ae hα0 hαn (.of_forall hle)
end Papers.arxiv_2202_12418
