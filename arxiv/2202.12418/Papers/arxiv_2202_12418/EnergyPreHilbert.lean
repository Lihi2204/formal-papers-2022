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

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Papers.arxiv_2202_12418.RieszMeasures

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Gamma
import TauCeti.MeasureTheory.Integral.Exp.Decay
import TauCeti.MeasureTheory.Integral.RieszPotential

/-!
# Finite-Energy Riesz Cone, Laplace–Gaussian $L^2$ Representation, and Pre-Hilbert Space

This module develops the finite-energy positive Radon cone $\mathcal{E}^+_\alpha$, the
Laplace–Gaussian $L^2$ mixture representation of $\alpha$-Riesz energy, strict positive
definiteness, and the signed pre-Hilbert space $\mathcal{E}_\alpha$ on $\mathbb{R}^n$
(`EuclideanSpace ℝ (Fin n)`) in Lean with standard axioms:
1. **Finite-energy positive Radon cone $\mathcal{E}^+_\alpha$**: admissibility, absence of atoms,
   local ball and compact mass bounds, and finite energy of Lebesgue restrictions to closed balls.
2. **Laplace–Gaussian $L^2$ representation and strict positive definiteness**: exact Tonelli
   identity expressing mutual energy as an $L^2((0,\infty) \times \mathbb{R}^n)$ inner product of
   Gaussian transforms, Cauchy–Schwarz inequality, energy distance, and strict positive
   definiteness on $\mathcal{E}^+_\alpha$.
3. **Signed pre-Hilbert space $\mathcal{E}_\alpha$**: `FiniteEnergySignedMeasure`, symmetric
   bilinear inner product `rieszSignedInner`, `NormedAddCommGroup`, and `InnerProductSpace ℝ`.

## Main declarations
* `Papers.arxiv_2202_12418.IsFiniteRieszEnergy`,
  `Papers.arxiv_2202_12418.rieszGaussianFeature`,
  `Papers.arxiv_2202_12418.rieszMutualEnergy_sq_le`,
  `Papers.arxiv_2202_12418.rieszEnergyDistSq`,
  `Papers.arxiv_2202_12418.rieszEnergyDistSq_eq_zero_iff`
* `Papers.arxiv_2202_12418.FiniteEnergySignedMeasure`,
  `Papers.arxiv_2202_12418.rieszSignedInner`

## Source correspondence
* Section 2, `\label{sec-prel'}`: `IsFiniteRieszEnergy`, `FiniteEnergySignedMeasure`,
  `rieszSignedInner`, `rieszMutualEnergy_sq_le`, `rieszEnergyDistSq_eq_zero_iff`

## Formalization Notes
None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2202_12418

open Filter Function MeasureTheory Metric Set Topology CompactlySupportedContinuousMap
open scoped ENNReal NNReal CompactlySupported InnerProductSpace

/-! ### 1. Finite-energy positive Radon cone `ℰ⁺_α` -/

private theorem isLocallyFiniteMeasure_add' {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    (μ ν : Measure α) [IsLocallyFiniteMeasure μ] [IsLocallyFiniteMeasure ν] :
    IsLocallyFiniteMeasure (μ + ν) :=
  ⟨fun x ↦
    let ⟨s₁, hs₁, h₁⟩ := μ.finiteAt_nhds x; let ⟨s₂, hs₂, h₂⟩ := ν.finiteAt_nhds x
    ⟨s₁ ∩ s₂, Filter.inter_mem hs₁ hs₂, (_root_.add_apply μ ν (s₁ ∩ s₂)).trans_lt <|
      ENNReal.add_lt_top.mpr ⟨(measure_mono inter_subset_left).trans_lt h₁,
        (measure_mono inter_subset_right).trans_lt h₂⟩⟩⟩

private theorem isLocallyFiniteMeasure_of_le' {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    {μ ν : Measure α} [IsLocallyFiniteMeasure μ] (hνμ : ν ≤ μ) : IsLocallyFiniteMeasure ν :=
  ⟨fun x ↦ (μ.finiteAt_nhds x).measure_mono hνμ⟩

/-- A positive Borel measure $\mu$ on $\mathbb{R}^n$ belongs to the finite-energy Radon cone
$\mathcal{E}^+_\alpha$ if $\mu$ is locally finite and $\kappa_\alpha(\mu, \mu) < \infty$. -/
def IsFiniteRieszEnergy (n : ℕ) (α : ℝ) (μ : Measure (EuclideanSpace ℝ (Fin n))) : Prop :=
  IsLocallyFiniteMeasure μ ∧ rieszEnergy n α μ < ⊤

theorem isFiniteRieszEnergy_def (n : ℕ) (α : ℝ) (μ : Measure (EuclideanSpace ℝ (Fin n))) :
    IsFiniteRieszEnergy n α μ = (IsLocallyFiniteMeasure μ ∧ rieszEnergy n α μ < ⊤) := rfl
@[simp, grind =] theorem isFiniteRieszEnergy_iff {n : ℕ} {α : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} :
    IsFiniteRieszEnergy n α μ ↔ IsLocallyFiniteMeasure μ ∧ rieszEnergy n α μ < ⊤ := Iff.rfl
theorem IsFiniteRieszEnergy.isLocallyFiniteMeasure {n : ℕ} {α : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hμ : IsFiniteRieszEnergy n α μ) :
    IsLocallyFiniteMeasure μ := hμ.1
theorem IsFiniteRieszEnergy.rieszEnergy_lt_top {n : ℕ} {α : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hμ : IsFiniteRieszEnergy n α μ) :
    rieszEnergy n α μ < ⊤ := hμ.2
theorem isFiniteRieszEnergy_zero (n : ℕ) (α : ℝ) : IsFiniteRieszEnergy n α 0 :=
  ⟨inferInstance, by simp⟩

theorem IsFiniteRieszEnergy.mono {n : ℕ} {α : ℝ} {μ ν : Measure (EuclideanSpace ℝ (Fin n))}
    (hμ : IsFiniteRieszEnergy n α μ) (hνμ : ν ≤ μ) : IsFiniteRieszEnergy n α ν := by
  have := hμ.isLocallyFiniteMeasure
  exact ⟨isLocallyFiniteMeasure_of_le' hνμ, (rieszEnergy_mono hνμ).trans_lt hμ.rieszEnergy_lt_top⟩

theorem IsFiniteRieszEnergy.restrict {n : ℕ} {α : ℝ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hμ : IsFiniteRieszEnergy n α μ) (s : Set (EuclideanSpace ℝ (Fin n))) :
    IsFiniteRieszEnergy n α (μ.restrict s) := hμ.mono Measure.restrict_le_self

theorem IsFiniteRieszEnergy.smul {n : ℕ} {α : ℝ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hμ : IsFiniteRieszEnergy n α μ) {c : ℝ≥0∞} (hc : c ≠ ⊤) :
    IsFiniteRieszEnergy n α (c • μ) := by
  have := hμ.isLocallyFiniteMeasure; refine ⟨μ.isLocallyFiniteMeasure_smul hc, ?_⟩
  rw [rieszEnergy_def, rieszMutualEnergy_smul_left, rieszMutualEnergy_smul_right, ← rieszEnergy_def]
  exact ENNReal.mul_lt_top hc.lt_top (ENNReal.mul_lt_top hc.lt_top hμ.rieszEnergy_lt_top)

/-- Every measure of finite $\alpha$-Riesz energy belongs to $\mathfrak{M}^+$. -/
theorem IsFiniteRieszEnergy.isRieszAdmissible {n : ℕ} {α : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hμ : IsFiniteRieszEnergy n α μ) :
    IsRieszAdmissible n α μ := by
  by_cases h0 : μ = 0
  · exact h0 ▸ isRieszAdmissible_zero n α
  · have : NeZero μ := ⟨h0⟩
    exact ⟨hμ.isLocallyFiniteMeasure,
      (ae_lt_top (measurable_rieszPotential n α μ) hμ.rieszEnergy_lt_top.ne).exists⟩

/-- For $\alpha < n$, no measure of finite $\alpha$-Riesz energy has point masses. -/
theorem measure_singleton_eq_zero_of_isFiniteRieszEnergy {n : ℕ} {α : ℝ} (hα : α < (n : ℝ))
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hμ : IsFiniteRieszEnergy n α μ)
    (x : EuclideanSpace ℝ (Fin n)) : μ {x} = 0 := by
  by_contra hx
  have hpot : rieszPotential n α μ x = ⊤ := top_unique <| by
    calc (⊤ : ℝ≥0∞) = rieszKernel n α x x * μ {x} := by
          rw [rieszKernel_diag_eq_top hα x, ENNReal.top_mul hx]
      _ = ∫⁻ y in {x}, rieszKernel n α x y ∂μ :=
          (lintegral_singleton (fun y ↦ rieszKernel n α x y) x).symm
      _ ≤ rieszPotential n α μ x := lintegral_mono' Measure.restrict_le_self le_rfl
  refine hμ.rieszEnergy_lt_top.ne (top_unique ?_)
  calc (⊤ : ℝ≥0∞) = rieszPotential n α μ x * μ {x} := by rw [hpot, ENNReal.top_mul hx]
    _ = ∫⁻ z in {x}, rieszPotential n α μ z ∂μ :=
        (lintegral_singleton (rieszPotential n α μ) x).symm
    _ ≤ rieszEnergy n α μ := lintegral_mono' Measure.restrict_le_self le_rfl

/-- If at least one of two s-finite Borel measures on $\mathbb{R}^n$ is atomless, their product
measure assigns measure zero to the diagonal. -/
theorem prod_diag_eq_zero_of_no_atoms {n : ℕ}
    {μ ν : Measure (EuclideanSpace ℝ (Fin n))} [SFinite μ] [SFinite ν]
    (h : (∀ x, μ {x} = 0) ∨ (∀ x, ν {x} = 0)) : (μ.prod ν) {p | p.1 = p.2} = 0 := by
  let E := EuclideanSpace ℝ (Fin n); let D : Set (E × E) := {p | p.1 = p.2}
  have hD : MeasurableSet D := (isClosed_eq continuous_fst continuous_snd).measurableSet
  rcases h with hμ | hν
  · rw [← lintegral_indicator_one hD,
      lintegral_prod_symm _ (measurable_one.indicator hD).aemeasurable]
    have hsec : ∀ y : E, (∫⁻ x, D.indicator 1 (x, y) ∂μ) = μ {y} := fun y ↦ by
      rw [show (fun x : E ↦ D.indicator (1 : E × E → ℝ≥0∞) (x, y)) = ({y} : Set E).indicator 1 from
        funext fun x ↦ by by_cases hxy : x = y <;> simp [D, hxy],
        lintegral_indicator_one (measurableSet_singleton y)]
    rw [lintegral_congr fun y ↦ (hsec y).trans (hμ y), lintegral_zero]
  · rw [Measure.prod_apply hD]
    have hpre : ∀ x : E, Prod.mk x ⁻¹' D = {x} := fun x ↦ by ext y; simp [D, eq_comm]
    simp_rw [hpre, hν, lintegral_zero]

/-- Local ball mass bound in terms of $\alpha$-Riesz self-energy: for $\alpha < n$ and $R > 0$,
$\mu(\overline{B}(x, R))^2 \le (2 R)^{n - \alpha} \kappa_\alpha(\mu, \mu)$. -/
theorem measure_closedBall_sq_le_rieszEnergy {n : ℕ} {α : ℝ} (hαn : α < (n : ℝ))
    {R : ℝ} (hR : 0 < R) {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hμ : IsFiniteRieszEnergy n α μ) (x : EuclideanSpace ℝ (Fin n)) :
    (μ (closedBall x R)) ^ 2 ≤ ENNReal.ofReal ((2 * R) ^ ((n : ℝ) - α)) * rieszEnergy n α μ := by
  have := hμ.isLocallyFiniteMeasure; let B := closedBall x R; have h2R : 0 < 2 * R := by positivity
  have hlow : ∀ p ∈ B ×ˢ B, ENNReal.ofReal ((2 * R) ^ (α - (n : ℝ))) ≤ rieszKernel n α p.1 p.2 := by
    rintro ⟨y, z⟩ ⟨hy, hz⟩; change y ∈ B at hy; change z ∈ B at hz
    rcases eq_or_ne y z with rfl | hyz
    · rw [rieszKernel_diag_eq_top hαn]; exact le_top
    · rw [rieszKernel_of_ne hyz]
      have hdist : ‖y - z‖ ≤ 2 * R := by
        rw [← dist_eq_norm]
        exact (dist_triangle y x z).trans
          (by linarith [mem_closedBall.mp hy, mem_closedBall'.mp hz])
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos
        (norm_sub_pos_iff.mpr hyz) hdist (sub_nonpos.mpr hαn.le))
  have hprod : ENNReal.ofReal ((2 * R) ^ (α - (n : ℝ))) * (μ B) ^ 2 ≤ rieszEnergy n α μ := by
    calc ENNReal.ofReal ((2 * R) ^ (α - (n : ℝ))) * (μ B) ^ 2
        = ∫⁻ _ in B ×ˢ B, ENNReal.ofReal ((2 * R) ^ (α - (n : ℝ))) ∂(μ.prod μ) := by
          rw [setLIntegral_const, Measure.prod_prod, sq]
      _ ≤ ∫⁻ p in B ×ˢ B, rieszKernel n α p.1 p.2 ∂(μ.prod μ) :=
          setLIntegral_mono' (measurableSet_closedBall.prod measurableSet_closedBall) hlow
      _ ≤ rieszEnergy n α μ := (lintegral_mono' Measure.restrict_le_self le_rfl).trans_eq
          (rieszMutualEnergy_eq_lintegral_prod μ μ).symm
  have hcancel : ENNReal.ofReal ((2 * R) ^ ((n : ℝ) - α)) *
      ENNReal.ofReal ((2 * R) ^ (α - (n : ℝ))) = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add h2R,
      sub_add_sub_cancel, sub_self, Real.rpow_zero, ENNReal.ofReal_one]
  calc (μ B) ^ 2 = ENNReal.ofReal ((2 * R) ^ ((n : ℝ) - α)) *
        (ENNReal.ofReal ((2 * R) ^ (α - (n : ℝ))) * (μ B) ^ 2) := by
          rw [← mul_assoc, hcancel, one_mul]
    _ ≤ ENNReal.ofReal ((2 * R) ^ ((n : ℝ) - α)) * rieszEnergy n α μ := mul_le_mul_right hprod _

/-- Uniform mass bound on any compact set $K \subseteq \mathbb{R}^n$ for measures with uniformly
bounded $\alpha$-Riesz energy ($\alpha < n$). -/
theorem exists_measure_compact_le_of_rieszEnergy_le {n : ℕ} {α : ℝ} (hαn : α < (n : ℝ))
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K) {B : ℝ≥0∞} (hB : B < ⊤) :
    ∃ M : ℝ≥0∞, M < ⊤ ∧ ∀ μ : Measure (EuclideanSpace ℝ (Fin n)),
      IsFiniteRieszEnergy n α μ → rieszEnergy n α μ ≤ B → μ K ≤ M := by
  obtain ⟨R₀, hR₀⟩ := hK.isBounded.subset_closedBall 0
  let R : ℝ := max R₀ 1; have hR_pos : 0 < R := zero_lt_one.trans_le (le_max_right R₀ 1)
  have hKR : K ⊆ closedBall 0 R := hR₀.trans (closedBall_subset_closedBall (le_max_left R₀ 1))
  let C : ℝ≥0∞ := ENNReal.ofReal ((2 * R) ^ ((n : ℝ) - α)) * B
  have hC_top : C < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hB
  refine ⟨C ^ (1 / 2 : ℝ), ENNReal.rpow_lt_top_of_nonneg (by positivity) hC_top.ne,
    fun μ hμ hμB ↦ (measure_mono hKR).trans ?_⟩
  have hsq := (measure_closedBall_sq_le_rieszEnergy hαn hR_pos hμ 0).trans (mul_le_mul_right hμB _)
  calc μ (closedBall 0 R) = ((μ (closedBall 0 R)) ^ (2 : ℕ)) ^ (1 / 2 : ℝ) := by
        rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
          show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, ENNReal.rpow_one]
    _ ≤ C ^ (1 / 2 : ℝ) := ENNReal.rpow_le_rpow hsq (by positivity)

/-- For $0 < \alpha < n$, Lebesgue measure restricted to any closed ball in $\mathbb{R}^n$ has
finite $\alpha$-Riesz energy. -/
theorem isFiniteRieszEnergy_volume_restrict_closedBall {n : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hαn : α < (n : ℝ)) (x : EuclideanSpace ℝ (Fin n)) (R : ℝ) :
    IsFiniteRieszEnergy n α (volume.restrict (closedBall x R)) := by
  let E := EuclideanSpace ℝ (Fin n); let B : Set E := closedBall x R
  refine ⟨inferInstance, ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := hα0.trans hαn
  let κ : ℝ := α / (n : ℝ); have hκ0 : 0 < κ := div_pos hα0 hn_pos
  have hκ1 : κ ≤ 1 := (div_le_one hn_pos).mpr hαn.le
  have hexp : (Module.finrank ℝ E : ℝ) * (κ - 1) = α - (n : ℝ) := by
    rw [finrank_euclideanSpace_fin]; dsimp only [κ]; field_simp [hn_pos.ne']
  let C : ℝ≥0∞ := ENNReal.ofReal (κ⁻¹ * volume.real (ball (0 : E) 1) ^ (1 - κ)) * volume B ^ κ
  rw [rieszEnergy_def, rieszMutualEnergy_def]
  refine ((lintegral_mono fun y ↦ ?_).trans_eq (setLIntegral_const B C)).trans_lt
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.rpow_lt_top_of_nonneg hκ0.le measure_closedBall_lt_top.ne))
      measure_closedBall_lt_top)
  simp_rw [rieszPotential_def, rieszKernel_def, ← hexp]
  exact TauCeti.setLIntegral_enorm_sub_rpow_le hκ0 hκ1 measurableSet_closedBall y

/-! ### 2. Laplace–Gaussian $L^2$ representation, Cauchy–Schwarz, and strict positivity -/

/-- The Gaussian feature map $(t, z) \mapsto t^{(n - \alpha)/4 - 1/2} (4 t)^{n/4}
\int e^{-2 t \|x - z\|^2}\,d\mu(x)$ associated to a Borel measure $\mu$ on $\mathbb{R}^n$. -/
def rieszGaussianFeature (n : ℕ) (α : ℝ) (μ : Measure (EuclideanSpace ℝ (Fin n)))
    (p : ℝ × EuclideanSpace ℝ (Fin n)) : ℝ≥0∞ :=
  ENNReal.ofReal (p.1 ^ (((n : ℝ) - α) / 4 - 1 / 2) * (4 * p.1) ^ ((n : ℝ) / 4)) *
    ∫⁻ x, ENNReal.ofReal (Real.exp (-2 * p.1 * ‖x - p.2‖ ^ 2)) ∂μ

theorem rieszGaussianFeature_def (n : ℕ) (α : ℝ) (μ : Measure (EuclideanSpace ℝ (Fin n)))
    (p : ℝ × EuclideanSpace ℝ (Fin n)) :
    rieszGaussianFeature n α μ p =
      ENNReal.ofReal (p.1 ^ (((n : ℝ) - α) / 4 - 1 / 2) * (4 * p.1) ^ ((n : ℝ) / 4)) *
        ∫⁻ x, ENNReal.ofReal (Real.exp (-2 * p.1 * ‖x - p.2‖ ^ 2)) ∂μ := rfl
@[simp] theorem rieszGaussianFeature_zero (n : ℕ) (α : ℝ) (p : ℝ × EuclideanSpace ℝ (Fin n)) :
    rieszGaussianFeature n α 0 p = 0 := by simp [rieszGaussianFeature_def]

theorem rieszGaussianFeature_add (n : ℕ) (α : ℝ)
    (μ ν : Measure (EuclideanSpace ℝ (Fin n))) (p : ℝ × EuclideanSpace ℝ (Fin n)) :
    rieszGaussianFeature n α (μ + ν) p =
      rieszGaussianFeature n α μ p + rieszGaussianFeature n α ν p := by
  rw [rieszGaussianFeature_def, lintegral_add_measure, mul_add, ← rieszGaussianFeature_def,
    ← rieszGaussianFeature_def]

theorem rieszGaussianFeature_smul (n : ℕ) (α : ℝ) (c : ℝ≥0∞)
    (μ : Measure (EuclideanSpace ℝ (Fin n))) (p : ℝ × EuclideanSpace ℝ (Fin n)) :
    rieszGaussianFeature n α (c • μ) p = c * rieszGaussianFeature n α μ p := by
  rw [rieszGaussianFeature_def, lintegral_smul_measure, smul_eq_mul, ← mul_assoc, mul_comm _ c,
    mul_assoc, ← rieszGaussianFeature_def]

theorem measurable_rieszGaussianFeature (n : ℕ) (α : ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin n))) [SFinite μ] :
    Measurable (rieszGaussianFeature n α μ) :=
  (((measurable_fst.pow_const _).mul ((measurable_fst.const_mul 4).pow_const _)).ennreal_ofReal).mul
    ((ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp
      ((continuous_const.mul (continuous_fst.comp continuous_fst)).mul
        ((continuous_snd.sub (continuous_snd.comp continuous_fst)).norm.pow 2))))
      |>.measurable.lintegral_prod_right')

private theorem parallelogram_exp_product {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (t : ℝ) (x y z : E) :
    Real.exp (-2 * t * ‖x - z‖ ^ 2) * Real.exp (-2 * t * ‖y - z‖ ^ 2) =
      Real.exp (-t * ‖x - y‖ ^ 2) * Real.exp (-(4 * t) * ‖z - (1 / 2 : ℝ) • (x + y)‖ ^ 2) := by
  rw [← Real.exp_add, ← Real.exp_add]; congr 1
  have hpar := parallelogram_law_with_norm ℝ (x - z) (y - z)
  have hadd : (x - z) + (y - z) = (-2 : ℝ) • (z - (1 / 2 : ℝ) • (x + y)) := by
    rw [smul_sub, smul_smul, show (-2 : ℝ) * (1 / 2) = -1 by norm_num, neg_one_smul,
      neg_smul, two_smul]; abel
  rw [show (x - z) - (y - z) = x - y by abel, hadd, norm_smul,
    Real.norm_of_nonpos (by norm_num), mul_pow, show (- -2 : ℝ) ^ 2 = 4 by norm_num] at hpar
  calc -2 * t * ‖x - z‖ ^ 2 + -2 * t * ‖y - z‖ ^ 2
      = -t * (2 * (‖x - z‖ ^ 2 + ‖y - z‖ ^ 2)) := by ring
    _ = -t * (4 * ‖z - (1 / 2 : ℝ) • (x + y)‖ ^ 2 + ‖x - y‖ ^ 2) := by rw [← hpar]
    _ = -t * ‖x - y‖ ^ 2 + -(4 * t) * ‖z - (1 / 2 : ℝ) • (x + y)‖ ^ 2 := by ring

private theorem integrable_exp_neg_mul_norm_sq {n : ℕ} {c : ℝ} (hc : 0 < c) :
    Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ Real.exp (-c * ‖x‖ ^ 2)) volume := by
  refine ((TauCeti.integrable_exp_neg_mul_norm volume (by positivity : 0 < 2 * c)).const_mul
    (Real.exp c)).mono' (by fun_prop) (.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (‖x‖ - 1)])

private theorem integral_exp_neg_norm_sq_pos (n : ℕ) :
    0 < ∫ w : EuclideanSpace ℝ (Fin n), Real.exp (-‖w‖ ^ 2) ∂volume := by
  have hint : Integrable (fun w : EuclideanSpace ℝ (Fin n) ↦ Real.exp (-‖w‖ ^ 2)) volume := by
    simpa only [neg_one_mul] using integrable_exp_neg_mul_norm_sq (n := n) one_pos
  refine lt_of_le_of_ne (integral_nonneg fun _ ↦ (Real.exp_pos _).le) fun h0 ↦ ?_
  have hae := (integral_eq_zero_iff_of_nonneg_ae (.of_forall fun _ ↦ (Real.exp_pos _).le)
    hint).mp h0.symm
  exact (Real.exp_pos _).ne' (congrFun (Measure.eq_of_ae_eq hae (by fun_prop) continuous_const) 0)

private theorem integral_exp_neg_mul_norm_sub_sq {n : ℕ} {c : ℝ} (hc : 0 < c)
    (m : EuclideanSpace ℝ (Fin n)) :
    ∫ z : EuclideanSpace ℝ (Fin n), Real.exp (-c * ‖z - m‖ ^ 2) ∂volume =
      c ^ (-(n : ℝ) / 2) * ∫ w : EuclideanSpace ℝ (Fin n), Real.exp (-‖w‖ ^ 2) ∂volume := by
  let E := EuclideanSpace ℝ (Fin n)
  rw [integral_sub_right_eq_self (fun w : E ↦ Real.exp (-c * ‖w‖ ^ 2)) m]
  have hsmul : ∫ w : E, Real.exp (-‖(√c) • w‖ ^ 2) ∂volume =
      ((√c) ^ Module.finrank ℝ E)⁻¹ * ∫ w : E, Real.exp (-‖w‖ ^ 2) ∂volume := by
    simpa [smul_eq_mul] using Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure E))
      (fun w : E ↦ Real.exp (-‖w‖ ^ 2)) (√c) (hR := Real.sqrt_nonneg c)
  rw [show (fun w : E ↦ Real.exp (-c * ‖w‖ ^ 2)) = fun w ↦ Real.exp (-‖(√c) • w‖ ^ 2) by
    ext w; rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg c), mul_pow, Real.sq_sqrt hc.le,
      neg_mul], hsmul, finrank_euclideanSpace_fin]; congr 1
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hc.le, ← Real.rpow_neg hc.le]
  congr 1; ring

private theorem integral_gaussian_product_scaled {n : ℕ} {t : ℝ} (ht : 0 < t)
    (x y : EuclideanSpace ℝ (Fin n)) :
    (4 * t) ^ ((n : ℝ) / 2) * ∫ z : EuclideanSpace ℝ (Fin n),
        Real.exp (-2 * t * ‖x - z‖ ^ 2) * Real.exp (-2 * t * ‖y - z‖ ^ 2) ∂volume =
      (∫ w : EuclideanSpace ℝ (Fin n), Real.exp (-‖w‖ ^ 2) ∂volume) *
        Real.exp (-t * ‖x - y‖ ^ 2) := by
  simp_rw [parallelogram_exp_product]
  rw [integral_const_mul, integral_exp_neg_mul_norm_sub_sq (by positivity : 0 < 4 * t)]
  have h0 : (4 * t) ^ ((n : ℝ) / 2) * (4 * t) ^ (-(n : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add (by positivity), show (n : ℝ) / 2 + -(n : ℝ) / 2 = 0 by ring,
      Real.rpow_zero]
  calc _ = ((4 * t) ^ ((n : ℝ) / 2) * (4 * t) ^ (-(n : ℝ) / 2)) *
          ((∫ w : EuclideanSpace ℝ (Fin n), Real.exp (-‖w‖ ^ 2) ∂volume) *
            Real.exp (-t * ‖x - y‖ ^ 2)) := by ring
    _ = _ := by rw [h0, one_mul]

private theorem lintegral_gamma_exp_neg_mul_sq {β r : ℝ} (hβ : 0 < β) (hr : 0 < r) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (β / 2 - 1) * Real.exp (-t * r ^ 2)) =
      ENNReal.ofReal (Real.Gamma (β / 2) * r ^ (-β)) := by
  have hcomp : IntegrableOn (fun t : ℝ ↦ Real.exp (-(r ^ 2 * t)) * (r ^ 2 * t) ^ (β / 2 - 1))
      (Ioi 0) volume :=
    (integrableOn_Ioi_comp_mul_left_iff (fun s : ℝ ↦ Real.exp (-s) * s ^ (β / 2 - 1)) 0
      (sq_pos_of_pos hr)).mpr
      (by simpa [mul_zero] using Real.GammaIntegral_convergent (half_pos hβ))
  have hint : IntegrableOn (fun t : ℝ ↦ t ^ (β / 2 - 1) * Real.exp (-t * r ^ 2))
      (Ioi 0) volume := by
    refine IntegrableOn.congr_fun (hcomp.const_mul ((r ^ 2) ^ (-(β / 2 - 1)))) (fun t ht ↦ ?_)
      measurableSet_Ioi
    rw [Real.mul_rpow (sq_nonneg r) (le_of_lt ht), show -(r ^ 2 * t) = -t * r ^ 2 by ring,
      show (r ^ 2) ^ (-(β / 2 - 1)) * (Real.exp (-t * r ^ 2) * ((r ^ 2) ^ (β / 2 - 1) *
        t ^ (β / 2 - 1))) = ((r ^ 2) ^ (-(β / 2 - 1)) * (r ^ 2) ^ (β / 2 - 1)) *
        (t ^ (β / 2 - 1) * Real.exp (-t * r ^ 2)) by ring,
      ← Real.rpow_add (sq_pos_of_pos hr), neg_add_cancel, Real.rpow_zero, one_mul]
  rw [← ofReal_integral_eq_lintegral_ofReal hint ((ae_restrict_mem measurableSet_Ioi).mono
    fun t ht ↦ mul_nonneg (Real.rpow_nonneg (le_of_lt ht) _) (Real.exp_pos _).le)]; congr 1
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 1) (q := β / 2 - 1) (b := r ^ 2)
    one_pos (by linarith) (sq_pos_of_pos hr)
  have h_eq : ∫ t in Ioi (0 : ℝ), t ^ (β / 2 - 1) * Real.exp (-t * r ^ 2) =
      ∫ t in Ioi (0 : ℝ), t ^ (β / 2 - 1) * Real.exp (-(r ^ 2) * t ^ (1 : ℝ)) :=
    setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by rw [Real.rpow_one]; ring_nf
  rw [h_eq, h, show (β / 2 - 1 + 1) / 1 = β / 2 by ring,
    show -(β / 2 - 1 + 1) / 1 = -(β / 2) by ring, div_one, mul_one,
    ← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le,
    show ((2 : ℕ) : ℝ) * -(β / 2) = -β by push_cast; ring, mul_comm]

/-- **Laplace–Gaussian $L^2$ representation of mutual Riesz energy**: for $\alpha < n$ and s-finite
Borel measures $\mu, \nu$ on $\mathbb{R}^n$ at least one of which is atomless, the mutual Riesz
energy equals (up to $\Gamma((n-\alpha)/2) \int_{\mathbb{R}^n} e^{-\|w\|^2}$) the
$(0,\infty) \times \mathbb{R}^n$ integral of the product of their Gaussian features. -/
theorem rieszMutualEnergy_mul_gamma_eq_lintegral_rieszGaussianFeature {n : ℕ} {α : ℝ}
    (hαn : α < (n : ℝ)) (μ ν : Measure (EuclideanSpace ℝ (Fin n))) [SFinite μ] [SFinite ν]
    (hatom : (∀ x, μ {x} = 0) ∨ (∀ x, ν {x} = 0)) :
    ENNReal.ofReal (Real.Gamma (((n : ℝ) - α) / 2) *
        ∫ w : EuclideanSpace ℝ (Fin n), Real.exp (-‖w‖ ^ 2) ∂volume) *
      rieszMutualEnergy n α μ ν =
    ∫⁻ p in Ioi (0 : ℝ) ×ˢ univ,
      rieszGaussianFeature n α μ p * rieszGaussianFeature n α ν p ∂(volume.prod volume) := by
  let E := EuclideanSpace ℝ (Fin n); let I₁ : ℝ := ∫ w : E, Real.exp (-‖w‖ ^ 2) ∂volume
  have hI₁ : 0 < I₁ := integral_exp_neg_norm_sq_pos n; have hβ : 0 < (n : ℝ) - α := sub_pos.mpr hαn
  let τ : Measure ℝ := volume.restrict (Ioi (0 : ℝ)); let σ : Measure (ℝ × E) := τ.prod volume
  rw [show (volume.prod (volume : Measure E)).restrict (Ioi (0 : ℝ) ×ˢ (univ : Set E)) = σ by
    rw [← Measure.prod_restrict, Measure.restrict_univ]]
  let c : ℝ → ℝ≥0∞ := fun t ↦
    ENNReal.ofReal (t ^ (((n : ℝ) - α) / 2 - 1) * (4 * t) ^ ((n : ℝ) / 2))
  let g : ℝ × E → E → ℝ≥0∞ := fun p x ↦ ENNReal.ofReal (Real.exp (-2 * p.1 * ‖x - p.2‖ ^ 2))
  let Ψ : (ℝ × E) → (E × E) → ℝ≥0∞ := fun p q ↦ c p.1 * (g p q.1 * g p q.2)
  have hc_meas : Measurable c :=
    ((measurable_id.pow_const _).mul ((measurable_id.const_mul 4).pow_const _)).ennreal_ofReal
  have hg_meas : Measurable (Function.uncurry g) :=
    (ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp
      ((continuous_const.mul (continuous_fst.comp continuous_fst)).mul
        ((continuous_snd.sub (continuous_snd.comp continuous_fst)).norm.pow 2)))).measurable
  have hΨ_meas : Measurable (Function.uncurry Ψ) :=
    (hc_meas.comp (measurable_fst.comp measurable_fst)).mul
      ((hg_meas.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).mul
        (hg_meas.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))))
  have hRHS : ∫⁻ p, rieszGaussianFeature n α μ p * rieszGaussianFeature n α ν p ∂σ =
      ∫⁻ p, ∫⁻ q, Ψ p q ∂(μ.prod ν) ∂σ := by
    refine lintegral_congr_ae ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)]
      with p hp
    have ht : 0 < p.1 := hp
    have hc_sq : ENNReal.ofReal (p.1 ^ (((n : ℝ) - α) / 4 - 1 / 2) * (4 * p.1) ^ ((n : ℝ) / 4)) *
        ENNReal.ofReal (p.1 ^ (((n : ℝ) - α) / 4 - 1 / 2) * (4 * p.1) ^ ((n : ℝ) / 4)) =
        c p.1 := by
      rw [← ENNReal.ofReal_mul (by positivity)]; congr 1
      have h1 : p.1 ^ (((n : ℝ) - α) / 4 - 1 / 2) * p.1 ^ (((n : ℝ) - α) / 4 - 1 / 2) =
          p.1 ^ (((n : ℝ) - α) / 2 - 1) := by rw [← Real.rpow_add ht]; congr 1; ring
      have h2 : (4 * p.1) ^ ((n : ℝ) / 4) * (4 * p.1) ^ ((n : ℝ) / 4) =
          (4 * p.1) ^ ((n : ℝ) / 2) := by rw [← Real.rpow_add (by positivity)]; congr 1; ring
      calc (p.1 ^ (((n : ℝ) - α) / 4 - 1 / 2) * (4 * p.1) ^ ((n : ℝ) / 4)) *
            (p.1 ^ (((n : ℝ) - α) / 4 - 1 / 2) * (4 * p.1) ^ ((n : ℝ) / 4))
          = (p.1 ^ (((n : ℝ) - α) / 4 - 1 / 2) * p.1 ^ (((n : ℝ) - α) / 4 - 1 / 2)) *
              ((4 * p.1) ^ ((n : ℝ) / 4) * (4 * p.1) ^ ((n : ℝ) / 4)) := by ring
        _ = _ := by rw [h1, h2]
    have hgp_meas : Measurable (g p) := hg_meas.comp (measurable_const.prodMk measurable_id)
    have hprod_meas : Measurable (fun q : E × E ↦ g p q.1 * g p q.2) :=
      (hgp_meas.comp measurable_fst).mul (hgp_meas.comp measurable_snd)
    have hprod_g : ∫⁻ q, g p q.1 * g p q.2 ∂(μ.prod ν) =
        (∫⁻ x, g p x ∂μ) * (∫⁻ y, g p y ∂ν) := by
      rw [lintegral_prod _ hprod_meas.aemeasurable]
      simp_rw [lintegral_const_mul _ hgp_meas]; exact lintegral_mul_const _ hgp_meas
    dsimp only [Ψ, rieszGaussianFeature]
    rw [lintegral_const_mul (c p.1) hprod_meas, hprod_g, ← hc_sq]; ring
  rw [hRHS, lintegral_lintegral_swap hΨ_meas.aemeasurable, rieszMutualEnergy_eq_lintegral_prod,
    ← lintegral_const_mul _ (measurable_rieszKernel n α)]
  refine lintegral_congr_ae ?_
  have hdiag : ∀ᵐ q : E × E ∂(μ.prod ν), q.1 ≠ q.2 := by
    rw [ae_iff]; simpa using prod_diag_eq_zero_of_no_atoms hatom
  filter_upwards [hdiag] with q hq
  have hr : 0 < ‖q.1 - q.2‖ := norm_sub_pos_iff.mpr hq
  have hΨ_q : (∫⁻ x : ℝ × E, Ψ x q ∂σ) = ∫⁻ t : ℝ, ∫⁻ z : E, Ψ (t, z) q ∂volume ∂τ :=
    lintegral_prod (fun x : ℝ × E ↦ Ψ x q)
      (hΨ_meas.comp (measurable_id.prodMk measurable_const)).aemeasurable
  rw [hΨ_q]
  have hz_ae : ∀ᵐ t ∂τ, ∫⁻ z : E, Ψ (t, z) q ∂volume =
      ENNReal.ofReal I₁ *
        ENNReal.ofReal (t ^ (((n : ℝ) - α) / 2 - 1) * Real.exp (-t * ‖q.1 - q.2‖ ^ 2)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have htpos : 0 < t := ht
    have hrew : ∀ z : E, Ψ (t, z) q = ENNReal.ofReal (t ^ (((n : ℝ) - α) / 2 - 1)) *
        ENNReal.ofReal ((4 * t) ^ ((n : ℝ) / 2) *
          (Real.exp (-2 * t * ‖q.1 - z‖ ^ 2) * Real.exp (-2 * t * ‖q.2 - z‖ ^ 2))) := fun z ↦ by
      dsimp only [Ψ, c, g]
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,
        ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg htpos.le _)
          (Real.rpow_nonneg (by positivity) _)),
        ← ENNReal.ofReal_mul (Real.rpow_nonneg htpos.le _)]; congr 1; ring
    simp_rw [hrew]; rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hint_z : Integrable (fun z : E ↦ (4 * t) ^ ((n : ℝ) / 2) *
        (Real.exp (-2 * t * ‖q.1 - z‖ ^ 2) * Real.exp (-2 * t * ‖q.2 - z‖ ^ 2))) volume := by
      simp_rw [parallelogram_exp_product]
      have h1 := (integrable_exp_neg_mul_norm_sq (n := n)
        (by positivity : 0 < 4 * t)).comp_sub_right ((1 / 2 : ℝ) • (q.1 + q.2))
      exact ((h1.const_mul (Real.exp (-t * ‖q.1 - q.2‖ ^ 2))).const_mul
        ((4 * t) ^ ((n : ℝ) / 2))).congr (.of_forall fun z ↦ by simp [neg_mul])
    rw [← ofReal_integral_eq_lintegral_ofReal hint_z (.of_forall fun z ↦
        mul_nonneg (Real.rpow_nonneg (by positivity) _)
          (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)),
      integral_const_mul, integral_gaussian_product_scaled htpos q.1 q.2,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg htpos.le _), ← ENNReal.ofReal_mul hI₁.le]
    congr 1; ring
  rw [lintegral_congr_ae hz_ae, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_gamma_exp_neg_mul_sq hβ hr, show -((n : ℝ) - α) = α - (n : ℝ) by ring,
    rieszKernel_of_ne hq, ENNReal.ofReal_mul (Real.Gamma_pos_of_pos (half_pos hβ)).le,
    ENNReal.ofReal_mul (Real.Gamma_pos_of_pos (half_pos hβ)).le]; ring

/-- **Cauchy–Schwarz inequality for mutual Riesz energy**: for $\alpha < n$ and measures
$\mu, \nu \in \mathcal{E}^+_\alpha$, $\kappa_\alpha(\mu, \nu)^2 \le \kappa_\alpha(\mu, \mu)
\kappa_\alpha(\nu, \nu)$. -/
theorem rieszMutualEnergy_sq_le {n : ℕ} {α : ℝ} (hαn : α < (n : ℝ))
    {μ ν : Measure (EuclideanSpace ℝ (Fin n))}
    (hμ : IsFiniteRieszEnergy n α μ) (hν : IsFiniteRieszEnergy n α ν) :
    rieszMutualEnergy n α μ ν ^ 2 ≤ rieszEnergy n α μ * rieszEnergy n α ν := by
  have := hμ.isLocallyFiniteMeasure; have := hν.isLocallyFiniteMeasure
  let σ : Measure (ℝ × EuclideanSpace ℝ (Fin n)) := (volume.restrict (Ioi (0 : ℝ))).prod volume
  let γc : ℝ := Real.Gamma (((n : ℝ) - α) / 2) *
    ∫ w : EuclideanSpace ℝ (Fin n), Real.exp (-‖w‖ ^ 2) ∂volume
  have hγc : 0 < γc :=
    mul_pos (Real.Gamma_pos_of_pos (half_pos (sub_pos.mpr hαn))) (integral_exp_neg_norm_sq_pos n)
  let C : ℝ≥0∞ := ENNReal.ofReal γc
  have hC0 : C ≠ 0 := (ENNReal.ofReal_pos.mpr hγc).ne'; have hCtop : C ≠ ⊤ := ENNReal.ofReal_ne_top
  have hid_μν := rieszMutualEnergy_mul_gamma_eq_lintegral_rieszGaussianFeature hαn μ ν
    (Or.inl (measure_singleton_eq_zero_of_isFiniteRieszEnergy hαn hμ))
  have hid_μμ := rieszMutualEnergy_mul_gamma_eq_lintegral_rieszGaussianFeature hαn μ μ
    (Or.inl (measure_singleton_eq_zero_of_isFiniteRieszEnergy hαn hμ))
  have hid_νν := rieszMutualEnergy_mul_gamma_eq_lintegral_rieszGaussianFeature hαn ν ν
    (Or.inl (measure_singleton_eq_zero_of_isFiniteRieszEnergy hαn hν))
  rw [← Measure.prod_restrict, Measure.restrict_univ] at hid_μν hid_μμ hid_νν
  have hconj : (2 : ℝ).HolderConjugate 2 := Real.holderConjugate_iff.mpr ⟨one_lt_two, by norm_num⟩
  have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq σ hconj
    (measurable_rieszGaussianFeature n α μ).aemeasurable
    (measurable_rieszGaussianFeature n α ν).aemeasurable
  dsimp only [Pi.mul_apply] at hcs
  have hpow2 : ∀ f : ℝ × EuclideanSpace ℝ (Fin n) → ℝ≥0∞,
      (∫⁻ p, f p ^ (2 : ℝ) ∂σ) = ∫⁻ p, f p * f p ∂σ := fun f ↦
    lintegral_congr fun p ↦ by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast, sq]
  rw [hpow2, hpow2, ← hid_μν, ← hid_μμ, ← hid_νν, ← rieszEnergy_def, ← rieszEnergy_def] at hcs
  have hsq : (C ^ 2) * rieszMutualEnergy n α μ ν ^ 2 ≤
      (C ^ 2) * (rieszEnergy n α μ * rieszEnergy n α ν) := by
    calc (C ^ 2) * rieszMutualEnergy n α μ ν ^ 2
        = (C * rieszMutualEnergy n α μ ν) ^ 2 := (mul_pow _ _ 2).symm
      _ ≤ ((C * rieszEnergy n α μ) ^ (1 / 2 : ℝ) * (C * rieszEnergy n α ν) ^ (1 / 2 : ℝ)) ^ 2 :=
          pow_le_pow_left' hcs 2
      _ = (C * rieszEnergy n α μ) * (C * rieszEnergy n α ν) := by
          rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
            ← ENNReal.rpow_mul, show (1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = 1 by norm_num,
            ENNReal.rpow_one, ENNReal.rpow_one]
      _ = (C ^ 2) * (rieszEnergy n α μ * rieszEnergy n α ν) := by ring
  exact (ENNReal.mul_le_mul_iff_right (pow_ne_zero 2 hC0) (ENNReal.pow_ne_top hCtop)).mp hsq

/-- For any $\mu, \nu \in \mathcal{E}^+_\alpha$, $\kappa_\alpha(\mu, \nu) < \infty$. -/
theorem rieszMutualEnergy_lt_top {n : ℕ} {α : ℝ}
    {μ ν : Measure (EuclideanSpace ℝ (Fin n))}
    (hμ : IsFiniteRieszEnergy n α μ) (hν : IsFiniteRieszEnergy n α ν) :
    rieszMutualEnergy n α μ ν < ⊤ := by
  rcases lt_or_ge α (n : ℝ) with hlt | hge
  · have hsq := rieszMutualEnergy_sq_le hlt hμ hν
    have hprod_lt := ENNReal.mul_lt_top hμ.rieszEnergy_lt_top hν.rieszEnergy_lt_top
    by_contra htop
    have htop' : rieszMutualEnergy n α μ ν = ⊤ := top_unique (not_lt.mp htop)
    rw [htop', ENNReal.top_pow two_ne_zero] at hsq
    exact hprod_lt.not_ge hsq
  · let E := EuclideanSpace ℝ (Fin n); let γ : ℝ := α - (n : ℝ)
    have hγ : 0 ≤ γ := sub_nonneg.mpr hge
    let Cγ : ℝ≥0∞ := ENNReal.ofReal (2 ^ γ)
    have h2max : ∀ a b : ℝ≥0∞, (a + b) ^ γ ≤ Cγ * (a ^ γ + b ^ γ) := fun a b ↦ by
      calc (a + b) ^ γ ≤ (2 * max a b) ^ γ := ENNReal.rpow_le_rpow
            ((add_le_add (le_max_left a b) (le_max_right a b)).trans_eq (two_mul _).symm) hγ
        _ = Cγ * (max a b) ^ γ := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ hγ,
              show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
              ENNReal.ofReal_rpow_of_pos zero_lt_two]
        _ ≤ Cγ * (a ^ γ + b ^ γ) := by
            gcongr; rcases max_choice a b with hm | hm <;> rw [hm]
            · exact le_self_add
            · exact le_add_self
    have hmom : ∀ {ρ : Measure E}, IsFiniteRieszEnergy n α ρ →
        ρ univ < ⊤ ∧ ∫⁻ y, ‖y‖ₑ ^ γ ∂ρ < ⊤ := fun {ρ} hρ ↦ by
      have := hρ.isLocallyFiniteMeasure; obtain ⟨_, z₀, hz₀⟩ := hρ.isRieszAdmissible
      let B := closedBall z₀ 1
      have hBc_lt : ρ Bᶜ < ⊤ := by
        refine ((setLIntegral_one Bᶜ).symm.trans_le
          (setLIntegral_mono' measurableSet_closedBall.compl fun y hy ↦ ?_)).trans_lt
          ((lintegral_mono' Measure.restrict_le_self le_rfl).trans_lt hz₀)
        have hd : 1 < ‖y - z₀‖ := by simpa [B, mem_closedBall, dist_eq_norm] using hy
        have h1 : (1 : ℝ≥0∞) ≤ ‖z₀ - y‖ₑ := by
          rw [eNorm_sub_rev, ← ofReal_norm, ← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal hd.le
        simpa [rieszKernel_def, γ] using ENNReal.rpow_le_rpow h1 hγ
      have huniv_lt : ρ univ < ⊤ := by
        rw [← measure_add_measure_compl (s := B) measurableSet_closedBall]
        exact ENNReal.add_lt_top.mpr ⟨(isCompact_closedBall z₀ 1).measure_lt_top, hBc_lt⟩
      refine ⟨huniv_lt, ?_⟩
      have hm_int : Measurable (fun y : E ↦ ‖z₀‖ₑ ^ γ + rieszKernel n α z₀ y) :=
        measurable_const.add ((continuous_rieszKernel n α).comp
          (continuous_const.prodMk continuous_id)).measurable
      calc ∫⁻ y : E, ‖y‖ₑ ^ γ ∂ρ
          ≤ ∫⁻ y : E, Cγ * (‖z₀‖ₑ ^ γ + rieszKernel n α z₀ y) ∂ρ :=
            lintegral_mono fun y ↦ (ENNReal.rpow_le_rpow
              (sub_sub_cancel z₀ y ▸ eNorm_sub_le) hγ).trans
              (by simpa [rieszKernel_def, γ] using h2max ‖z₀‖ₑ ‖z₀ - y‖ₑ)
        _ = Cγ * (‖z₀‖ₑ ^ γ * ρ univ + rieszPotential n α ρ z₀) := by
            rw [lintegral_const_mul _ hm_int, lintegral_add_left measurable_const, lintegral_const,
              ← rieszPotential_def]
        _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.mpr
            ⟨ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hγ eNorm_ne_top) huniv_lt, hz₀⟩)
    obtain ⟨hμ_u, hμ_m⟩ := hmom hμ; obtain ⟨hν_u, hν_m⟩ := hmom hν
    have := hμ.isLocallyFiniteMeasure; have := hν.isLocallyFiniteMeasure
    rw [rieszMutualEnergy_eq_lintegral_prod]
    have hm1 : Measurable fun p : E × E ↦ ‖p.1‖ₑ ^ γ :=
      (ENNReal.continuous_rpow_const.comp continuous_fst.eNorm).measurable
    have hm2 : Measurable fun p : E × E ↦ ‖p.2‖ₑ ^ γ :=
      (ENNReal.continuous_rpow_const.comp continuous_snd.eNorm).measurable
    calc ∫⁻ p : E × E, ‖p.1 - p.2‖ₑ ^ γ ∂(μ.prod ν)
        ≤ ∫⁻ p : E × E, Cγ * (‖p.1‖ₑ ^ γ + ‖p.2‖ₑ ^ γ) ∂(μ.prod ν) :=
          lintegral_mono fun p : E × E ↦
            (ENNReal.rpow_le_rpow eNorm_sub_le hγ).trans (h2max ‖p.1‖ₑ ‖p.2‖ₑ)
      _ = Cγ * ((∫⁻ p : E × E, ‖p.1‖ₑ ^ γ ∂(μ.prod ν)) +
            ∫⁻ p : E × E, ‖p.2‖ₑ ^ γ ∂(μ.prod ν)) := by
          rw [lintegral_const_mul' Cγ _ ENNReal.ofReal_ne_top, lintegral_add_left hm1]
      _ < ⊤ := by
          have hm1' : Measurable (fun x : E ↦ ‖x‖ₑ ^ γ) :=
            ENNReal.continuous_rpow_const.comp continuous_eNorm |>.measurable
          refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.mpr ⟨?_, ?_⟩)
          · rw [lintegral_prod _ hm1.aemeasurable]; simp_rw [lintegral_const]
            have hsw : (∫⁻ x : E, ‖x‖ₑ ^ γ * ν univ ∂μ) = (∫⁻ x : E, ‖x‖ₑ ^ γ ∂μ) * ν univ :=
              lintegral_mul_const (ν univ) hm1'
            rw [hsw]; exact ENNReal.mul_lt_top hμ_m hν_u
          · rw [lintegral_prod _ hm2.aemeasurable]; simp_rw [lintegral_const]
            exact ENNReal.mul_lt_top hν_m hμ_u

/-- Convex-cone closure of $\mathcal{E}^+_\alpha$ under addition. -/
theorem IsFiniteRieszEnergy.add {n : ℕ} {α : ℝ}
    {μ ν : Measure (EuclideanSpace ℝ (Fin n))}
    (hμ : IsFiniteRieszEnergy n α μ) (hν : IsFiniteRieszEnergy n α ν) :
    IsFiniteRieszEnergy n α (μ + ν) := by
  have := hμ.isLocallyFiniteMeasure; have := hν.isLocallyFiniteMeasure
  refine ⟨isLocallyFiniteMeasure_add' μ ν, ?_⟩
  rw [rieszEnergy_def, rieszMutualEnergy_add_left, rieszMutualEnergy_add_right,
    rieszMutualEnergy_add_right, ← rieszEnergy_def, ← rieszEnergy_def]
  exact ENNReal.add_lt_top.mpr
    ⟨ENNReal.add_lt_top.mpr ⟨hμ.rieszEnergy_lt_top, rieszMutualEnergy_lt_top hμ hν⟩,
      ENNReal.add_lt_top.mpr ⟨rieszMutualEnergy_lt_top hν hμ, hν.rieszEnergy_lt_top⟩⟩

/-- Product Lebesgue measure on $(0, \infty) \times \mathbb{R}^n$ used in the Laplace–Gaussian $L^2$
representation. -/
abbrev rieszFeatureMeasure (n : ℕ) : Measure (ℝ × EuclideanSpace ℝ (Fin n)) :=
  (volume.restrict (Ioi (0 : ℝ))).prod volume

/-- Real-valued normalized Gaussian transform in $L^2((0, \infty) \times \mathbb{R}^n)$ whose $L^2$
inner product equals $\kappa_\alpha(\mu, \nu)$. -/
def rieszRealFeature (n : ℕ) (α : ℝ) (μ : Measure (EuclideanSpace ℝ (Fin n)))
    (p : ℝ × EuclideanSpace ℝ (Fin n)) : ℝ :=
  (Real.Gamma (((n : ℝ) - α) / 2) *
      ∫ w : EuclideanSpace ℝ (Fin n), Real.exp (-‖w‖ ^ 2) ∂volume)⁻¹.sqrt *
    (rieszGaussianFeature n α μ p).toReal

theorem rieszRealFeature_def (n : ℕ) (α : ℝ) (μ : Measure (EuclideanSpace ℝ (Fin n)))
    (p : ℝ × EuclideanSpace ℝ (Fin n)) :
    rieszRealFeature n α μ p =
      (Real.Gamma (((n : ℝ) - α) / 2) *
          ∫ w : EuclideanSpace ℝ (Fin n), Real.exp (-‖w‖ ^ 2) ∂volume)⁻¹.sqrt *
        (rieszGaussianFeature n α μ p).toReal := rfl

private theorem ae_rieszGaussianFeature_lt_top {n : ℕ} {α : ℝ} (hαn : α < (n : ℝ))
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hμ : IsFiniteRieszEnergy n α μ) :
    ∀ᵐ p ∂(rieszFeatureMeasure n), rieszGaussianFeature n α μ p < ⊤ := by
  have := hμ.isLocallyFiniteMeasure
  have hid := rieszMutualEnergy_mul_gamma_eq_lintegral_rieszGaussianFeature hαn μ μ
    (Or.inl (measure_singleton_eq_zero_of_isFiniteRieszEnergy hαn hμ))
  rw [← Measure.prod_restrict, Measure.restrict_univ, ← rieszEnergy_def] at hid
  filter_upwards [ae_lt_top ((measurable_rieszGaussianFeature n α μ).mul
    (measurable_rieszGaussianFeature n α μ))
    (hid ▸ ENNReal.mul_lt_top ENNReal.ofReal_lt_top hμ.rieszEnergy_lt_top).ne] with p hp
  by_contra htop; change rieszGaussianFeature n α μ p * rieszGaussianFeature n α μ p < ⊤ at hp
  rw [top_unique (not_lt.mp htop), ENNReal.top_mul_top] at hp; exact lt_irrefl ⊤ hp

theorem memLp_rieszRealFeature {n : ℕ} {α : ℝ} (hαn : α < (n : ℝ))
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hμ : IsFiniteRieszEnergy n α μ) :
    MemLp (rieszRealFeature n α μ) 2 (rieszFeatureMeasure n) := by
  have := hμ.isLocallyFiniteMeasure
  let γc : ℝ := Real.Gamma (((n : ℝ) - α) / 2) *
    ∫ w : EuclideanSpace ℝ (Fin n), Real.exp (-‖w‖ ^ 2) ∂volume
  have hγc : 0 < γc :=
    mul_pos (Real.Gamma_pos_of_pos (half_pos (sub_pos.mpr hαn))) (integral_exp_neg_norm_sq_pos n)
  have hid := rieszMutualEnergy_mul_gamma_eq_lintegral_rieszGaussianFeature hαn μ μ
    (Or.inl (measure_singleton_eq_zero_of_isFiniteRieszEnergy hαn hμ))
  rw [← Measure.prod_restrict, Measure.restrict_univ, ← rieszEnergy_def] at hid
  have hmeas : Measurable (rieszRealFeature n α μ) :=
    measurable_const.mul (measurable_rieszGaussianFeature n α μ).ennreal_toReal
  refine (memLp_two_iff_integrable_sq hmeas.aestronglyMeasurable).mpr
    ⟨(hmeas.pow_const 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have hae_eq : (fun p ↦ ‖rieszRealFeature n α μ p ^ 2‖ₑ) =ᵐ[rieszFeatureMeasure n]
      fun p ↦ ENNReal.ofReal γc⁻¹ *
        (rieszGaussianFeature n α μ p * rieszGaussianFeature n α μ p) := by
    filter_upwards [ae_rieszGaussianFeature_lt_top hαn hμ] with p hp
    dsimp only [rieszRealFeature]
    rw [Real.eNorm_of_nonneg (sq_nonneg _), mul_pow, Real.sq_sqrt (inv_nonneg.mpr hγc.le),
      ENNReal.ofReal_mul (inv_nonneg.mpr hγc.le), sq,
      ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hp.ne]
  rw [lintegral_congr_ae hae_eq,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← hid]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hμ.rieszEnergy_lt_top)

/-- The Gaussian transform of a finite-energy measure $\mu$ viewed as an element of $L^2$. -/
def rieszLpFeature {n : ℕ} {α : ℝ} (hαn : α < (n : ℝ))
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hμ : IsFiniteRieszEnergy n α μ) :
    Lp ℝ 2 (rieszFeatureMeasure n) :=
  (memLp_rieszRealFeature hαn hμ).toLp (rieszRealFeature n α μ)

theorem coeFn_rieszLpFeature {n : ℕ} {α : ℝ} (hαn : α < (n : ℝ))
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hμ : IsFiniteRieszEnergy n α μ) :
    (rieszLpFeature hαn hμ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[rieszFeatureMeasure n]
      rieszRealFeature n α μ :=
  (memLp_rieszRealFeature hαn hμ).coeFn_toLp

theorem inner_rieszLpFeature {n : ℕ} {α : ℝ} (hαn : α < (n : ℝ))
    {μ ν : Measure (EuclideanSpace ℝ (Fin n))}
    (hμ : IsFiniteRieszEnergy n α μ) (hν : IsFiniteRieszEnergy n α ν) :
    ⟪rieszLpFeature hαn hμ, rieszLpFeature hαn hν⟫_ℝ = (rieszMutualEnergy n α μ ν).toReal := by
  have := hμ.isLocallyFiniteMeasure; have := hν.isLocallyFiniteMeasure
  let σ := rieszFeatureMeasure n
  let γc : ℝ := Real.Gamma (((n : ℝ) - α) / 2) *
    ∫ w : EuclideanSpace ℝ (Fin n), Real.exp (-‖w‖ ^ 2) ∂volume
  have hγc : 0 < γc :=
    mul_pos (Real.Gamma_pos_of_pos (half_pos (sub_pos.mpr hαn))) (integral_exp_neg_norm_sq_pos n)
  have hid := rieszMutualEnergy_mul_gamma_eq_lintegral_rieszGaussianFeature hαn μ ν
    (Or.inl (measure_singleton_eq_zero_of_isFiniteRieszEnergy hαn hμ))
  rw [← Measure.prod_restrict, Measure.restrict_univ] at hid
  have hint_prod : Integrable
      (fun p ↦ rieszRealFeature n α μ p * rieszRealFeature n α ν p) σ := by
    refine (L2.integrable_inner (rieszLpFeature hαn hμ) (rieszLpFeature hαn hν)).congr ?_
    filter_upwards [coeFn_rieszLpFeature hαn hμ, coeFn_rieszLpFeature hαn hν] with p hp₁ hp₂
    rw [hp₁, hp₂, RCLike.inner_apply, conj_trivial, mul_comm]
  have hinner : ⟪rieszLpFeature hαn hμ, rieszLpFeature hαn hν⟫_ℝ =
      ∫ p, rieszRealFeature n α μ p * rieszRealFeature n α ν p ∂σ := by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [coeFn_rieszLpFeature hαn hμ, coeFn_rieszLpFeature hαn hν] with p hp₁ hp₂
    rw [hp₁, hp₂, RCLike.inner_apply, conj_trivial, mul_comm]
  have hofReal : ENNReal.ofReal (∫ p, rieszRealFeature n α μ p * rieszRealFeature n α ν p ∂σ) =
      rieszMutualEnergy n α μ ν := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_prod (.of_forall fun p ↦
      mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) ENNReal.toReal_nonneg)
        (mul_nonneg (Real.sqrt_nonneg _) ENNReal.toReal_nonneg))]
    have hae_eq : (fun p ↦ ENNReal.ofReal (rieszRealFeature n α μ p * rieszRealFeature n α ν p))
        =ᵐ[σ] fun p ↦ ENNReal.ofReal γc⁻¹ *
          (rieszGaussianFeature n α μ p * rieszGaussianFeature n α ν p) := by
      filter_upwards [ae_rieszGaussianFeature_lt_top hαn hμ,
        ae_rieszGaussianFeature_lt_top hαn hν] with p hpμ hpν
      dsimp only [rieszRealFeature]
      rw [show γc⁻¹.sqrt * (rieszGaussianFeature n α μ p).toReal *
            (γc⁻¹.sqrt * (rieszGaussianFeature n α ν p).toReal) =
          (γc⁻¹.sqrt * γc⁻¹.sqrt) * ((rieszGaussianFeature n α μ p).toReal *
            (rieszGaussianFeature n α ν p).toReal) by ring,
        Real.mul_self_sqrt (inv_nonneg.mpr hγc.le),
        ENNReal.ofReal_mul (inv_nonneg.mpr hγc.le),
        ENNReal.ofReal_mul ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal hpμ.ne, ENNReal.ofReal_toReal hpν.ne]
    rw [lintegral_congr_ae hae_eq, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← hid,
      ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hγc.le), inv_mul_cancel₀ hγc.ne',
      ENNReal.ofReal_one, one_mul]
  have hnn : 0 ≤ ∫ p, rieszRealFeature n α μ p * rieszRealFeature n α ν p ∂σ :=
    integral_nonneg fun p ↦ mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) ENNReal.toReal_nonneg)
      (mul_nonneg (Real.sqrt_nonneg _) ENNReal.toReal_nonneg)
  rw [hinner, ← ENNReal.toReal_ofReal hnn, hofReal]

private theorem norm_sq_rieszLpFeature {n : ℕ} {α : ℝ} (hαn : α < (n : ℝ))
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hμ : IsFiniteRieszEnergy n α μ) :
    ‖rieszLpFeature hαn hμ‖ ^ 2 = (rieszEnergy n α μ).toReal := by
  rw [← real_inner_self_eq_norm_sq, inner_rieszLpFeature hαn hμ hμ, rieszEnergy_def]

theorem rieszLpFeature_add {n : ℕ} {α : ℝ} (hαn : α < (n : ℝ))
    {μ ν : Measure (EuclideanSpace ℝ (Fin n))}
    (hμ : IsFiniteRieszEnergy n α μ) (hν : IsFiniteRieszEnergy n α ν) :
    rieszLpFeature hαn (hμ.add hν) = rieszLpFeature hαn hμ + rieszLpFeature hαn hν := by
  refine Lp.ext ?_
  filter_upwards [coeFn_rieszLpFeature hαn (hμ.add hν),
    Lp.coeFn_add (rieszLpFeature hαn hμ) (rieszLpFeature hαn hν),
    coeFn_rieszLpFeature hαn hμ, coeFn_rieszLpFeature hαn hν,
    ae_rieszGaussianFeature_lt_top hαn hμ,
    ae_rieszGaussianFeature_lt_top hαn hν] with p hp_add hp_sum hpμ hpν hμ_fin hν_fin
  rw [hp_add, hp_sum, Pi.add_apply, hpμ, hpν]
  dsimp only [rieszRealFeature]
  rw [rieszGaussianFeature_add, ENNReal.toReal_add hμ_fin.ne hν_fin.ne, mul_add]

theorem rieszLpFeature_smul {n : ℕ} {α : ℝ} (hαn : α < (n : ℝ))
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hμ : IsFiniteRieszEnergy n α μ)
    {c : ℝ≥0∞} (hc : c ≠ ⊤) :
    rieszLpFeature hαn (hμ.smul hc) = c.toReal • rieszLpFeature hαn hμ := by
  refine Lp.ext ?_
  filter_upwards [coeFn_rieszLpFeature hαn (hμ.smul hc),
    Lp.coeFn_smul c.toReal (rieszLpFeature hαn hμ),
    coeFn_rieszLpFeature hαn hμ] with p hp_smul hp_rhs hpμ
  rw [hp_smul, hp_rhs, Pi.smul_apply, smul_eq_mul, hpμ]
  dsimp only [rieszRealFeature]
  rw [rieszGaussianFeature_smul, ENNReal.toReal_mul]; ring

/-- Squared $\alpha$-Riesz energy distance $\|\mu - \nu\|^2 = \kappa_\alpha(\mu, \mu) +
\kappa_\alpha(\nu, \nu) - 2 \kappa_\alpha(\mu, \nu)$ between two positive Borel measures. -/
def rieszEnergyDistSq (n : ℕ) (α : ℝ)
    (μ ν : Measure (EuclideanSpace ℝ (Fin n))) : ℝ :=
  (rieszEnergy n α μ).toReal + (rieszEnergy n α ν).toReal -
    2 * (rieszMutualEnergy n α μ ν).toReal

theorem rieszEnergyDistSq_def (n : ℕ) (α : ℝ)
    (μ ν : Measure (EuclideanSpace ℝ (Fin n))) :
    rieszEnergyDistSq n α μ ν =
      (rieszEnergy n α μ).toReal + (rieszEnergy n α ν).toReal -
        2 * (rieszMutualEnergy n α μ ν).toReal := rfl
@[simp] theorem rieszEnergyDistSq_self (n : ℕ) (α : ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin n))) :
    rieszEnergyDistSq n α μ μ = 0 := by rw [rieszEnergyDistSq_def, ← rieszEnergy_def]; ring
theorem rieszEnergyDistSq_comm {n : ℕ} {α : ℝ}
    (μ ν : Measure (EuclideanSpace ℝ (Fin n))) [SFinite μ] [SFinite ν] :
    rieszEnergyDistSq n α μ ν = rieszEnergyDistSq n α ν μ := by
  rw [rieszEnergyDistSq_def, rieszEnergyDistSq_def, rieszMutualEnergy_comm μ ν]; ring

theorem rieszEnergyDistSq_eq_lp_norm_sub_sq {n : ℕ} {α : ℝ} (hαn : α < (n : ℝ))
    {μ ν : Measure (EuclideanSpace ℝ (Fin n))}
    (hμ : IsFiniteRieszEnergy n α μ) (hν : IsFiniteRieszEnergy n α ν) :
    rieszEnergyDistSq n α μ ν = ‖rieszLpFeature hαn hμ - rieszLpFeature hαn hν‖ ^ 2 := by
  rw [rieszEnergyDistSq_def, @norm_sub_sq ℝ, norm_sq_rieszLpFeature hαn hμ,
    norm_sq_rieszLpFeature hαn hν, inner_rieszLpFeature hαn hμ hν, RCLike.re_to_real]; ring

/-- Representation of `rieszEnergyDistSq` as the squared $L^2$ norm of the difference of Gaussian
features. -/
theorem rieszEnergyDistSq_eq_norm_sub_sq {n : ℕ} {α : ℝ} (hαn : α < (n : ℝ))
    {μ ν : Measure (EuclideanSpace ℝ (Fin n))}
    (hμ : IsFiniteRieszEnergy n α μ) (hν : IsFiniteRieszEnergy n α ν) :
    rieszEnergyDistSq n α μ ν =
      (Real.Gamma (((n : ℝ) - α) / 2) *
          ∫ w : EuclideanSpace ℝ (Fin n), Real.exp (-‖w‖ ^ 2) ∂volume)⁻¹ *
        ∫ p in Ioi (0 : ℝ) ×ˢ univ,
          ((rieszGaussianFeature n α μ p).toReal - (rieszGaussianFeature n α ν p).toReal) ^ 2
          ∂(volume.prod volume) := by
  let σ := rieszFeatureMeasure n
  let γc : ℝ := Real.Gamma (((n : ℝ) - α) / 2) *
    ∫ w : EuclideanSpace ℝ (Fin n), Real.exp (-‖w‖ ^ 2) ∂volume
  have hγc : 0 < γc :=
    mul_pos (Real.Gamma_pos_of_pos (half_pos (sub_pos.mpr hαn))) (integral_exp_neg_norm_sq_pos n)
  rw [← Measure.prod_restrict, Measure.restrict_univ,
    rieszEnergyDistSq_eq_lp_norm_sub_sq hαn hμ hν, ← real_inner_self_eq_norm_sq, L2.inner_def]
  have hcongr : ∫ p, ⟪(rieszLpFeature hαn hμ - rieszLpFeature hαn hν) p,
      (rieszLpFeature hαn hμ - rieszLpFeature hαn hν) p⟫_ℝ ∂σ =
      ∫ p, γc⁻¹ * ((rieszGaussianFeature n α μ p).toReal -
        (rieszGaussianFeature n α ν p).toReal) ^ 2 ∂σ := by
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (rieszLpFeature hαn hμ) (rieszLpFeature hαn hν),
      coeFn_rieszLpFeature hαn hμ, coeFn_rieszLpFeature hαn hν] with p hsub hpμ hpν
    rw [hsub, Pi.sub_apply, hpμ, hpν, RCLike.inner_apply, conj_trivial]
    dsimp only [rieszRealFeature]
    rw [← mul_sub, show γc⁻¹.sqrt * ((rieszGaussianFeature n α μ p).toReal -
          (rieszGaussianFeature n α ν p).toReal) *
        (γc⁻¹.sqrt * ((rieszGaussianFeature n α μ p).toReal -
          (rieszGaussianFeature n α ν p).toReal)) =
        (γc⁻¹.sqrt * γc⁻¹.sqrt) * ((rieszGaussianFeature n α μ p).toReal -
          (rieszGaussianFeature n α ν p).toReal) ^ 2 by ring,
      Real.mul_self_sqrt (inv_nonneg.mpr hγc.le)]
  rw [hcongr, integral_const_mul]

/-- Nonnegativity of `rieszEnergyDistSq` on $\mathcal{E}^+_\alpha$ for $\alpha < n$. -/
theorem rieszEnergyDistSq_nonneg {n : ℕ} {α : ℝ} (hαn : α < (n : ℝ))
    {μ ν : Measure (EuclideanSpace ℝ (Fin n))}
    (hμ : IsFiniteRieszEnergy n α μ) (hν : IsFiniteRieszEnergy n α ν) :
    0 ≤ rieszEnergyDistSq n α μ ν := by
  rw [rieszEnergyDistSq_eq_lp_norm_sub_sq hαn hμ hν]; exact sq_nonneg _

/-- Triangle inequality for $\sqrt{\|\mu - \nu\|^2}$ on $\mathcal{E}^+_\alpha$ ($\alpha < n$). -/
theorem sqrt_rieszEnergyDistSq_le_add {n : ℕ} {α : ℝ} (hαn : α < (n : ℝ))
    {μ ν τ : Measure (EuclideanSpace ℝ (Fin n))}
    (hμ : IsFiniteRieszEnergy n α μ) (hν : IsFiniteRieszEnergy n α ν)
    (hτ : IsFiniteRieszEnergy n α τ) :
    √(rieszEnergyDistSq n α μ τ) ≤
      √(rieszEnergyDistSq n α μ ν) + √(rieszEnergyDistSq n α ν τ) := by
  rw [rieszEnergyDistSq_eq_lp_norm_sub_sq hαn hμ hτ,
    rieszEnergyDistSq_eq_lp_norm_sub_sq hαn hμ hν,
    rieszEnergyDistSq_eq_lp_norm_sub_sq hαn hν hτ,
    Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  exact norm_sub_le_norm_sub_add_norm_sub _ _ _

/-- Parallelogram law for `rieszEnergyDistSq` on $\mathcal{E}^+_\alpha$ ($\alpha < n$). -/
theorem rieszEnergyDistSq_add_rieszEnergyDistSq {n : ℕ} {α : ℝ} (hαn : α < (n : ℝ))
    {μ₁ μ₂ ν₁ ν₂ : Measure (EuclideanSpace ℝ (Fin n))}
    (hμ₁ : IsFiniteRieszEnergy n α μ₁) (hμ₂ : IsFiniteRieszEnergy n α μ₂)
    (hν₁ : IsFiniteRieszEnergy n α ν₁) (hν₂ : IsFiniteRieszEnergy n α ν₂) :
    rieszEnergyDistSq n α (μ₁ + μ₂) (ν₁ + ν₂) + rieszEnergyDistSq n α (μ₁ + ν₂) (ν₁ + μ₂) =
      2 * (rieszEnergyDistSq n α μ₁ ν₁ + rieszEnergyDistSq n α μ₂ ν₂) := by
  rw [rieszEnergyDistSq_eq_lp_norm_sub_sq hαn (hμ₁.add hμ₂) (hν₁.add hν₂),
    rieszEnergyDistSq_eq_lp_norm_sub_sq hαn (hμ₁.add hν₂) (hν₁.add hμ₂),
    rieszEnergyDistSq_eq_lp_norm_sub_sq hαn hμ₁ hν₁,
    rieszEnergyDistSq_eq_lp_norm_sub_sq hαn hμ₂ hν₂,
    rieszLpFeature_add hαn hμ₁ hμ₂, rieszLpFeature_add hαn hν₁ hν₂,
    rieszLpFeature_add hαn hμ₁ hν₂, rieszLpFeature_add hαn hν₁ hμ₂]
  let u := rieszLpFeature hαn hμ₁ - rieszLpFeature hαn hν₁
  let v := rieszLpFeature hαn hμ₂ - rieszLpFeature hαn hν₂
  have h1 : (rieszLpFeature hαn hμ₁ + rieszLpFeature hαn hμ₂) -
      (rieszLpFeature hαn hν₁ + rieszLpFeature hαn hν₂) = u + v := by dsimp [u, v]; abel
  have h2 : (rieszLpFeature hαn hμ₁ + rieszLpFeature hαn hν₂) -
      (rieszLpFeature hαn hν₁ + rieszLpFeature hαn hμ₂) = u - v := by dsimp [u, v]; abel
  rw [h1, h2]; linarith [parallelogram_law_with_norm ℝ u v]

private theorem exp_neg_mul_norm_sub_sq_le_one_add_norm_rpow {n : ℕ} {α : ℝ}
    (hαn : α < (n : ℝ)) {t₀ t R : ℝ} (ht₀ : 0 < t₀) (htt₀ : t₀ ≤ t)
    {x z : EuclideanSpace ℝ (Fin n)} (hz : ‖z‖ ≤ R) :
    Real.exp (-2 * t * ‖x - z‖ ^ 2) ≤
      Real.exp (2 * t₀ * R ^ 2 + ((n : ℝ) - α) ^ 2 / (4 * t₀)) *
        (1 + ‖x‖) ^ (α - (n : ℝ)) := by
  let β : ℝ := (n : ℝ) - α; have hβ : 0 < β := sub_pos.mpr hαn
  have h1x : 0 < 1 + ‖x‖ := by positivity
  have hrpow_le : (1 + ‖x‖) ^ β ≤ Real.exp (β * ‖x‖) := by
    calc (1 + ‖x‖) ^ β = (‖x‖ + 1) ^ β := by rw [add_comm]
      _ ≤ (Real.exp ‖x‖) ^ β :=
          Real.rpow_le_rpow (by positivity) (Real.add_one_le_exp ‖x‖) hβ.le
      _ = Real.exp (β * ‖x‖) := by rw [← Real.exp_mul, mul_comm]
  have hsq : ‖x‖ ^ 2 ≤ 2 * ‖x - z‖ ^ 2 + 2 * R ^ 2 := by
    have htr : ‖x‖ ≤ ‖x - z‖ + R := (norm_le_insert' x z).trans (by linarith)
    nlinarith [norm_nonneg x, norm_nonneg (x - z), sq_nonneg (‖x - z‖ - R)]
  have hexp_le : Real.exp (-2 * t * ‖x - z‖ ^ 2 + β * ‖x‖) ≤
      Real.exp (2 * t₀ * R ^ 2 + β ^ 2 / (4 * t₀)) := by
    refine Real.exp_le_exp.mpr ?_
    have hsq2 : 0 ≤ t₀ * (‖x‖ - β / (2 * t₀)) ^ 2 := mul_nonneg ht₀.le (sq_nonneg _)
    have hexp2 : t₀ * (‖x‖ - β / (2 * t₀)) ^ 2 =
        t₀ * ‖x‖ ^ 2 - β * ‖x‖ + β ^ 2 / (4 * t₀) := by field_simp [ht₀.ne']; ring
    nlinarith [sq_nonneg ‖x - z‖]
  have hprod : Real.exp (-2 * t * ‖x - z‖ ^ 2) * (1 + ‖x‖) ^ β ≤
      Real.exp (2 * t₀ * R ^ 2 + β ^ 2 / (4 * t₀)) :=
    (mul_le_mul_of_nonneg_left hrpow_le (Real.exp_pos _).le).trans
      ((Real.exp_add _ _).symm.trans_le hexp_le)
  have hmul1 : (1 + ‖x‖) ^ β * (1 + ‖x‖) ^ (α - (n : ℝ)) = 1 := by
    rw [← Real.rpow_add h1x, show β + (α - (n : ℝ)) = 0 by dsimp [β]; ring, Real.rpow_zero]
  calc Real.exp (-2 * t * ‖x - z‖ ^ 2)
      = (Real.exp (-2 * t * ‖x - z‖ ^ 2) * (1 + ‖x‖) ^ β) * (1 + ‖x‖) ^ (α - (n : ℝ)) := by
        rw [mul_assoc _ ((1 + ‖x‖) ^ β) _, hmul1, mul_one]
    _ ≤ Real.exp (2 * t₀ * R ^ 2 + β ^ 2 / (4 * t₀)) * (1 + ‖x‖) ^ (α - (n : ℝ)) :=
        mul_le_mul_of_nonneg_right hprod (Real.rpow_nonneg h1x.le _)

private theorem integrable_one_add_norm_rpow_of_isRieszAdmissible {n : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hαn : α < (n : ℝ)) {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hμ : IsRieszAdmissible n α μ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ (1 + ‖x‖) ^ (α - (n : ℝ))) μ := by
  refine ⟨((measurable_const.add continuous_norm.measurable).pow_const _).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  exact (lintegral_congr fun x ↦
    Real.eNorm_of_nonneg (Real.rpow_nonneg (by positivity) _)).trans_lt
      (lintegral_one_add_norm_rpow_lt_top hα0 hαn hμ)

theorem integrable_exp_neg_mul_norm_sub_sq_of_isRieszAdmissible {n : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hαn : α < (n : ℝ)) {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hμ : IsRieszAdmissible n α μ) {t : ℝ} (ht : 0 < t) (z : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ Real.exp (-2 * t * ‖x - z‖ ^ 2)) μ := by
  refine ((integrable_one_add_norm_rpow_of_isRieszAdmissible hα0 hαn hμ).const_mul
    (Real.exp (2 * t * ‖z‖ ^ 2 + ((n : ℝ) - α) ^ 2 / (4 * t)))).mono'
    (by fun_prop) (.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact exp_neg_mul_norm_sub_sq_le_one_add_norm_rpow hαn ht le_rfl le_rfl

private theorem continuous_integral_exp_of_isRieszAdmissible {n : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hαn : α < (n : ℝ)) {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hμ : IsRieszAdmissible n α μ) {t : ℝ} (ht : 0 < t) :
    Continuous fun z : EuclideanSpace ℝ (Fin n) ↦
      ∫ x, Real.exp (-2 * t * ‖x - z‖ ^ 2) ∂μ := by
  rw [continuous_iff_continuousAt]; intro z₀; let R : ℝ := ‖z₀‖ + 1
  refine continuousAt_of_dominated (F := fun z x ↦ Real.exp (-2 * t * ‖x - z‖ ^ 2))
    (bound := fun x ↦ Real.exp (2 * t * R ^ 2 + ((n : ℝ) - α) ^ 2 / (4 * t)) *
      (1 + ‖x‖) ^ (α - (n : ℝ)))
    (.of_forall fun _ ↦ by fun_prop) ?_
    ((integrable_one_add_norm_rpow_of_isRieszAdmissible hα0 hαn hμ).const_mul _)
    (.of_forall fun _ ↦ by fun_prop)
  filter_upwards [ball_mem_nhds z₀ one_pos] with z hz
  refine .of_forall fun x ↦ ?_
  have hzR : ‖z‖ ≤ R := by
    have h1 : ‖z - z₀‖ < 1 := by simpa [dist_eq_norm] using mem_ball.mp hz
    linarith [show ‖z‖ ≤ ‖z - z₀‖ + ‖z₀‖ by simpa using norm_add_le (z - z₀) z₀]
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact exp_neg_mul_norm_sub_sq_le_one_add_norm_rpow hαn ht le_rfl hzR

private theorem gaussian_mollifier_tendsto {n : ℕ} (φ : C_c(EuclideanSpace ℝ (Fin n), ℝ))
    {t : ℕ → ℝ} (ht_pos : ∀ k, 0 < t k) (ht_top : Tendsto t atTop atTop)
    (x : EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun k ↦ (2 * t k) ^ ((n : ℝ) / 2) *
        (∫ w : EuclideanSpace ℝ (Fin n), Real.exp (-‖w‖ ^ 2) ∂volume)⁻¹ *
        ∫ z : EuclideanSpace ℝ (Fin n), φ z * Real.exp (-2 * t k * ‖x - z‖ ^ 2) ∂volume)
      atTop (𝓝 (φ x)) := by
  let E := EuclideanSpace ℝ (Fin n); let I₁ : ℝ := ∫ w : E, Real.exp (-‖w‖ ^ 2) ∂volume
  have hI₁_pos : 0 < I₁ := integral_exp_neg_norm_sq_pos n
  obtain ⟨M, hM⟩ := φ.hasCompactSupport.exists_bound_of_continuous φ.continuous
  have hrew : ∀ k, (2 * t k) ^ ((n : ℝ) / 2) * I₁⁻¹ *
      ∫ z : E, φ z * Real.exp (-2 * t k * ‖x - z‖ ^ 2) ∂volume =
      I₁⁻¹ * ∫ w : E, φ (x + (√(2 * t k))⁻¹ • w) * Real.exp (-‖w‖ ^ 2) ∂volume := fun k ↦ by
    have hc : 0 < 2 * t k := mul_pos zero_lt_two (ht_pos k)
    have hs : 0 < √(2 * t k) := Real.sqrt_pos.mpr hc
    have hshift : ∫ z : E, φ z * Real.exp (-2 * t k * ‖x - z‖ ^ 2) ∂volume =
        ∫ u : E, φ (x + u) * Real.exp (-2 * t k * ‖u‖ ^ 2) ∂volume := by
      rw [← integral_add_left_eq_self (fun z : E ↦ φ z * Real.exp (-2 * t k * ‖x - z‖ ^ 2)) x]
      exact integral_congr_ae (.of_forall fun u ↦ by dsimp only; rw [sub_add_cancel_left, norm_neg])
    have hsmul := Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure E))
      (fun w : E ↦ φ (x + (√(2 * t k))⁻¹ • w) * Real.exp (-‖w‖ ^ 2)) (√(2 * t k)) (hR := hs.le)
    rw [show (fun u : E ↦ φ (x + (√(2 * t k))⁻¹ • (√(2 * t k) • u)) *
          Real.exp (-‖√(2 * t k) • u‖ ^ 2)) =
        fun u : E ↦ φ (x + u) * Real.exp (-2 * t k * ‖u‖ ^ 2) by
      ext u; rw [smul_smul, inv_mul_cancel₀ hs.ne', one_smul, norm_smul,
        Real.norm_of_nonneg hs.le, mul_pow, Real.sq_sqrt hc.le]; congr 2; ring,
      finrank_euclideanSpace_fin] at hsmul
    rw [hshift, hsmul, smul_eq_mul]
    have hpow : (2 * t k) ^ ((n : ℝ) / 2) * ((√(2 * t k)) ^ n)⁻¹ = 1 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hc.le,
        ← Real.rpow_neg hc.le, ← Real.rpow_add hc,
        show (n : ℝ) / 2 + -(1 / 2 * (n : ℝ)) = 0 by ring, Real.rpow_zero]
    calc _ = I₁⁻¹ * ((2 * t k) ^ ((n : ℝ) / 2) * ((√(2 * t k)) ^ n)⁻¹) *
            ∫ w : E, φ (x + (√(2 * t k))⁻¹ • w) * Real.exp (-‖w‖ ^ 2) ∂volume := by ring
      _ = _ := by rw [hpow, mul_one]
  have hlim_rew : (fun k ↦ (2 * t k) ^ ((n : ℝ) / 2) * I₁⁻¹ *
        ∫ z : E, φ z * Real.exp (-2 * t k * ‖x - z‖ ^ 2) ∂volume) =
      fun k ↦ I₁⁻¹ * ∫ w : E, φ (x + (√(2 * t k))⁻¹ • w) * Real.exp (-‖w‖ ^ 2) ∂volume :=
    funext hrew
  rw [hlim_rew]
  have hlim : Tendsto (fun k ↦ ∫ w : E, φ (x + (√(2 * t k))⁻¹ • w) * Real.exp (-‖w‖ ^ 2) ∂volume)
      atTop (𝓝 (∫ w : E, φ x * Real.exp (-‖w‖ ^ 2) ∂volume)) := by
    refine tendsto_integral_of_dominated_convergence (fun w ↦ M * Real.exp (-‖w‖ ^ 2))
      (fun k ↦ (φ.continuous.comp (by fun_prop)).aestronglyMeasurable.mul (by fun_prop))
      (by simpa only [neg_one_mul] using
        (integrable_exp_neg_mul_norm_sq (n := n) one_pos).const_mul M)
      (fun k ↦ .of_forall fun w ↦ by
        rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact mul_le_mul_of_nonneg_right (hM _) (Real.exp_pos _).le)
      (.of_forall fun w ↦ ?_)
    have hinv0 : Tendsto (fun k ↦ (√(2 * t k))⁻¹) atTop (𝓝 (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp
        (Real.tendsto_sqrt_atTop.comp (ht_top.const_mul_atTop zero_lt_two))
    have hpt : Tendsto (fun k ↦ x + (√(2 * t k))⁻¹ • w) atTop (𝓝 x) := by
      have h0 := tendsto_const_nhds (x := x) |>.add (hinv0.smul (tendsto_const_nhds (x := w)))
      rwa [zero_smul, add_zero] at h0
    exact (φ.continuous.continuousAt.tendsto.comp hpt).mul tendsto_const_nhds
  rw [show φ x = I₁⁻¹ * ∫ w : E, φ x * Real.exp (-‖w‖ ^ 2) ∂volume by
    rw [integral_const_mul, ← mul_assoc, mul_comm I₁⁻¹, mul_assoc,
      inv_mul_cancel₀ hI₁_pos.ne', mul_one]]
  exact hlim.const_mul I₁⁻¹

private theorem gaussian_mollifier_norm_le {n : ℕ} (φ : C_c(EuclideanSpace ℝ (Fin n), ℝ))
    {M R₁ : ℝ} (hM0 : 0 ≤ M) (hM : ∀ z, ‖φ z‖ ≤ M) (hsupp : ∀ z, φ z ≠ 0 → ‖z‖ ≤ R₁)
    {r : ℝ} (hr : 1 ≤ r) (x : EuclideanSpace ℝ (Fin n)) :
    ‖(2 * r) ^ ((n : ℝ) / 2) *
        (∫ w : EuclideanSpace ℝ (Fin n), Real.exp (-‖w‖ ^ 2) ∂volume)⁻¹ *
        ∫ z : EuclideanSpace ℝ (Fin n), φ z * Real.exp (-2 * r * ‖x - z‖ ^ 2) ∂volume‖ ≤
      2 ^ ((n : ℝ) / 2) * M * Real.exp (R₁ ^ 2) * Real.exp (-‖x‖ ^ 2 / 2) := by
  let E := EuclideanSpace ℝ (Fin n); let I₁ : ℝ := ∫ w : E, Real.exp (-‖w‖ ^ 2) ∂volume
  have hI₁_pos : 0 < I₁ := integral_exp_neg_norm_sq_pos n
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  have hconst_nn : 0 ≤ (2 * r) ^ ((n : ℝ) / 2) * I₁⁻¹ := by positivity
  have hint_le : ‖∫ z : E, φ z * Real.exp (-2 * r * ‖x - z‖ ^ 2) ∂volume‖ ≤
      ∫ z : E, M * Real.exp (R₁ ^ 2) * Real.exp (-‖x‖ ^ 2 / 2) *
        Real.exp (-r * ‖x - z‖ ^ 2) ∂volume := by
    refine norm_integral_le_of_norm_le
      ((((integrable_exp_neg_mul_norm_sq (n := n) hr_pos).comp_sub_left x).const_mul
        (M * Real.exp (R₁ ^ 2) * Real.exp (-‖x‖ ^ 2 / 2))).congr
        (.of_forall fun z ↦ by simp [neg_mul])) (.of_forall fun z ↦ ?_)
    by_cases hφ0 : φ z = 0
    · simp only [hφ0, zero_mul, norm_zero]; positivity
    · rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
      have hzR := hsupp z hφ0
      have hsq : ‖x‖ ^ 2 ≤ 2 * ‖x - z‖ ^ 2 + 2 * R₁ ^ 2 := by
        have htr : ‖x‖ ≤ ‖x - z‖ + R₁ := (norm_le_insert' x z).trans (by linarith)
        nlinarith [norm_nonneg x, norm_nonneg (x - z), sq_nonneg (‖x - z‖ - R₁)]
      have hexp : Real.exp (-2 * r * ‖x - z‖ ^ 2) ≤
          Real.exp (R₁ ^ 2) * Real.exp (-‖x‖ ^ 2 / 2) * Real.exp (-r * ‖x - z‖ ^ 2) := by
        rw [← Real.exp_add, ← Real.exp_add]
        exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg ‖x - z‖])
      exact (mul_le_mul (hM z) hexp (Real.exp_pos _).le hM0).trans_eq (by ring)
  have heval : ∫ z : E, Real.exp (-r * ‖x - z‖ ^ 2) ∂volume = r ^ (-(n : ℝ) / 2) * I₁ := by
    rw [show (fun z : E ↦ Real.exp (-r * ‖x - z‖ ^ 2)) = fun z ↦ Real.exp (-r * ‖z - x‖ ^ 2) from
      funext fun z ↦ by rw [norm_sub_rev], integral_exp_neg_mul_norm_sub_sq hr_pos x]
  have hpow_mul : (2 * r) ^ ((n : ℝ) / 2) * r ^ (-(n : ℝ) / 2) = 2 ^ ((n : ℝ) / 2) := by
    rw [Real.mul_rpow zero_le_two hr_pos.le, mul_assoc, ← Real.rpow_add hr_pos,
      show (n : ℝ) / 2 + -(n : ℝ) / 2 = 0 by ring, Real.rpow_zero, mul_one]
  calc _ = (2 * r) ^ ((n : ℝ) / 2) * I₁⁻¹ *
          ‖∫ z : E, φ z * Real.exp (-2 * r * ‖x - z‖ ^ 2) ∂volume‖ := by
        rw [norm_mul, Real.norm_of_nonneg hconst_nn]
    _ ≤ _ := mul_le_mul_of_nonneg_left hint_le hconst_nn
    _ = ((2 * r) ^ ((n : ℝ) / 2) * r ^ (-(n : ℝ) / 2)) * (I₁⁻¹ * I₁) *
          (M * Real.exp (R₁ ^ 2) * Real.exp (-‖x‖ ^ 2 / 2)) := by
        rw [integral_const_mul, heval]; ring
    _ = _ := by rw [hpow_mul, inv_mul_cancel₀ hI₁_pos.ne', mul_one]; ring

/-- **Strict positive definiteness of the $\alpha$-Riesz kernel on $\mathcal{E}^+_\alpha$**: for
$0 < \alpha < n$ and $\mu, \nu \in \mathcal{E}^+_\alpha$, `rieszEnergyDistSq n α μ ν = 0 ↔ μ = ν`.
-/
theorem rieszEnergyDistSq_eq_zero_iff {n : ℕ} {α : ℝ} (hα0 : 0 < α) (hαn : α < (n : ℝ))
    {μ ν : Measure (EuclideanSpace ℝ (Fin n))}
    (hμ : IsFiniteRieszEnergy n α μ) (hν : IsFiniteRieszEnergy n α ν) :
    rieszEnergyDistSq n α μ ν = 0 ↔ μ = ν := by
  refine ⟨fun hzero ↦ ?_, fun h_eq ↦ by subst h_eq; exact rieszEnergyDistSq_self n α μ⟩
  have := hμ.isLocallyFiniteMeasure; have := hν.isLocallyFiniteMeasure
  have : μ.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μ
  have : ν.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure ν
  let E := EuclideanSpace ℝ (Fin n); let σ := rieszFeatureMeasure n
  let τ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let γc : ℝ := Real.Gamma (((n : ℝ) - α) / 2) * ∫ w : E, Real.exp (-‖w‖ ^ 2) ∂volume
  have hγc : 0 < γc :=
    mul_pos (Real.Gamma_pos_of_pos (half_pos (sub_pos.mpr hαn))) (integral_exp_neg_norm_sq_pos n)
  rw [rieszEnergyDistSq_eq_lp_norm_sub_sq hαn hμ hν, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero]
    at hzero
  have hae_feat : rieszRealFeature n α μ =ᵐ[σ] rieszRealFeature n α ν :=
    ((coeFn_rieszLpFeature hαn hμ).symm.trans
      (EventuallyEq.of_eq (congrArg (fun u : Lp ℝ 2 σ ↦ (u : ℝ × E → ℝ)) hzero))).trans
      (coeFn_rieszLpFeature hαn hν)
  have hae_t : ∀ᵐ t ∂τ, ∀ z : E,
      ∫ x, Real.exp (-2 * t * ‖x - z‖ ^ 2) ∂μ = ∫ x, Real.exp (-2 * t * ‖x - z‖ ^ 2) ∂ν := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi, Measure.ae_ae_of_ae_prod hae_feat]
      with t ht htz
    have htpos : 0 < t := ht
    have hpref : γc⁻¹.sqrt * (t ^ (((n : ℝ) - α) / 4 - 1 / 2) * (4 * t) ^ ((n : ℝ) / 4)) ≠ 0 :=
      mul_ne_zero (Real.sqrt_pos.mpr (inv_pos.mpr hγc)).ne'
        (mul_ne_zero (Real.rpow_pos_of_pos htpos _).ne'
          (Real.rpow_pos_of_pos (by positivity) _).ne')
    have hconv_ae : (fun z : E ↦ ∫ x, Real.exp (-2 * t * ‖x - z‖ ^ 2) ∂μ) =ᵐ[volume]
        fun z : E ↦ ∫ x, Real.exp (-2 * t * ‖x - z‖ ^ 2) ∂ν := by
      refine htz.mono fun z hz ↦ ?_
      have h_eq : ∀ {ρ : Measure E}, IsFiniteRieszEnergy n α ρ →
          rieszRealFeature n α ρ (t, z) =
            (γc⁻¹.sqrt * (t ^ (((n : ℝ) - α) / 4 - 1 / 2) * (4 * t) ^ ((n : ℝ) / 4))) *
              ∫ x, Real.exp (-2 * t * ‖x - z‖ ^ 2) ∂ρ := fun {ρ} hρ ↦ by
        dsimp only [rieszRealFeature, rieszGaussianFeature]
        rw [← ofReal_integral_eq_lintegral_ofReal
          (integrable_exp_neg_mul_norm_sub_sq_of_isRieszAdmissible hα0 hαn
            hρ.isRieszAdmissible htpos z) (.of_forall fun _ ↦ (Real.exp_pos _).le),
          ENNReal.toReal_mul,
          ENNReal.toReal_ofReal (mul_nonneg (Real.rpow_nonneg htpos.le _)
            (Real.rpow_nonneg (by positivity) _)),
          ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ (Real.exp_pos _).le)]; ring
      rw [h_eq hμ, h_eq hν] at hz; exact mul_left_cancel₀ hpref hz
    exact fun z ↦ congrFun (Measure.eq_of_ae_eq hconv_ae
      (continuous_integral_exp_of_isRieszAdmissible hα0 hαn hμ.isRieszAdmissible htpos)
      (continuous_integral_exp_of_isRieszAdmissible hα0 hαn hν.isRieszAdmissible htpos)) z
  have hex : ∀ k : ℕ, ∃ r : ℝ, (k + 1 : ℝ) ≤ r ∧ ∀ z : E,
      ∫ x, Real.exp (-2 * r * ‖x - z‖ ^ 2) ∂μ = ∫ x, Real.exp (-2 * r * ‖x - z‖ ^ 2) ∂ν :=
    fun k ↦ by
      have hpos_meas : τ (Ioi (k + 1 : ℝ)) ≠ 0 := by
        rw [Measure.restrict_apply measurableSet_Ioi,
          Set.inter_eq_left.mpr (Ioi_subset_Ioi (by positivity : (0 : ℝ) ≤ k + 1)),
          Real.volume_Ioi]; exact ENNReal.top_ne_zero
      by_contra hall
      exact hpos_meas (measure_mono_null (t := {r : ℝ | ¬ ∀ z : E,
          ∫ x, Real.exp (-2 * r * ‖x - z‖ ^ 2) ∂μ = ∫ x, Real.exp (-2 * r * ‖x - z‖ ^ 2) ∂ν})
        (fun r hr hfor ↦ hall ⟨r, le_of_lt hr, hfor⟩) (ae_iff.mp hae_t))
  choose t ht_ge hconv using hex
  have ht_ge_one : ∀ k : ℕ, 1 ≤ t k := fun k ↦
    le_trans (by linarith [Nat.cast_nonneg (α := ℝ) k]) (ht_ge k)
  have ht_pos : ∀ k : ℕ, 0 < t k := fun k ↦ zero_lt_one.trans_le (ht_ge_one k)
  have ht_top : Tendsto t atTop atTop :=
    tendsto_atTop_mono ht_ge (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  refine Measure.ext_of_integral_eq_on_compactlySupported fun φ ↦ ?_
  let I₁ : ℝ := ∫ w : E, Real.exp (-‖w‖ ^ 2) ∂volume
  obtain ⟨M, hM⟩ := φ.hasCompactSupport.exists_bound_of_continuous φ.continuous
  have hM0 : 0 ≤ M := (norm_nonneg (φ 0)).trans (hM 0)
  obtain ⟨R₀, hR₀⟩ := φ.hasCompactSupport.isBounded.subset_closedBall (0 : E)
  let R₁ : ℝ := max R₀ 0
  have hsupp_sub : ∀ z : E, φ z ≠ 0 → ‖z‖ ≤ R₁ := fun z hz ↦
    (mem_closedBall_zero_iff.mp (hR₀ (subset_tsupport φ hz))).trans (le_max_left R₀ 0)
  let G : ℕ → E → ℝ := fun k x ↦
    (2 * t k) ^ ((n : ℝ) / 2) * I₁⁻¹ * ∫ z : E, φ z * Real.exp (-2 * t k * ‖x - z‖ ^ 2) ∂volume
  have hmoll_lim : ∀ {ρ : Measure E}, IsFiniteRieszEnergy n α ρ →
      Tendsto (fun k ↦ ∫ x, G k x ∂ρ) atTop (𝓝 (∫ x, φ x ∂ρ)) := fun {ρ} hρ ↦ by
    have := hρ.isLocallyFiniteMeasure
    have hG_cont : ∀ k, Continuous (G k) := fun k ↦ continuous_const.mul
      (continuous_of_dominated (bound := fun z : E ↦ ‖φ z‖)
        (fun _ ↦ φ.continuous.aestronglyMeasurable.mul (by fun_prop))
        (fun x ↦ .of_forall fun z ↦ by
          rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
          exact mul_le_of_le_one_right (norm_nonneg _)
            (Real.exp_le_one_iff.mpr (by nlinarith [ht_pos k, sq_nonneg ‖x - z‖])))
        φ.integrable.norm (.of_forall fun _ ↦ by fun_prop))
    let Cdom : ℝ := 2 ^ ((n : ℝ) / 2) * M * Real.exp (R₁ ^ 2) *
      Real.exp (2 * (1 / 4 : ℝ) * 0 ^ 2 + ((n : ℝ) - α) ^ 2 / (4 * (1 / 4 : ℝ)))
    refine tendsto_integral_of_dominated_convergence
      (fun x ↦ Cdom * (1 + ‖x‖) ^ (α - (n : ℝ))) (fun k ↦ (hG_cont k).aestronglyMeasurable)
      ((integrable_one_add_norm_rpow_of_isRieszAdmissible hα0 hαn hρ.isRieszAdmissible).const_mul _)
      (fun k ↦ .of_forall fun x ↦ ?_)
      (.of_forall fun x ↦ gaussian_mollifier_tendsto φ ht_pos ht_top x)
    have h1 := gaussian_mollifier_norm_le φ hM0 hM hsupp_sub (ht_ge_one k) x
    have h2 : Real.exp (-‖x‖ ^ 2 / 2) ≤
        Real.exp (2 * (1 / 4 : ℝ) * 0 ^ 2 + ((n : ℝ) - α) ^ 2 / (4 * (1 / 4 : ℝ))) *
          (1 + ‖x‖) ^ (α - (n : ℝ)) := by
      have h0 := exp_neg_mul_norm_sub_sq_le_one_add_norm_rpow hαn
        (by norm_num : (0 : ℝ) < 1 / 4) le_rfl (x := x) (z := 0) (R := 0) (by simp)
      rwa [sub_zero, show -2 * (1 / 4 : ℝ) * ‖x‖ ^ 2 = -‖x‖ ^ 2 / 2 by ring] at h0
    exact (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))).trans_eq (by dsimp [Cdom]; ring)
  have hfub : ∀ (k : ℕ) {ρ : Measure E}, IsFiniteRieszEnergy n α ρ →
      ∫ x, G k x ∂ρ = (2 * t k) ^ ((n : ℝ) / 2) * I₁⁻¹ *
        ∫ z, φ z * (∫ x, Real.exp (-2 * t k * ‖x - z‖ ^ 2) ∂ρ) ∂volume := fun k {ρ} hρ ↦ by
    have := hρ.isLocallyFiniteMeasure
    let Ck : ℝ := Real.exp (2 * 1 * R₁ ^ 2 + ((n : ℝ) - α) ^ 2 / (4 * 1))
    have hjoint : Integrable (fun p : E × E ↦ φ p.2 * Real.exp (-2 * t k * ‖p.1 - p.2‖ ^ 2))
        (ρ.prod volume) := by
      refine (((integrable_one_add_norm_rpow_of_isRieszAdmissible hα0 hαn
          hρ.isRieszAdmissible).const_mul Ck).mul_prod φ.integrable.norm).mono'
        ((φ.continuous.aestronglyMeasurable.comp_snd).mul (by fun_prop))
        (.of_forall fun p ↦ ?_)
      by_cases hφ0 : φ p.2 = 0
      · simp only [hφ0, zero_mul, norm_zero]; positivity
      · rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact (mul_le_mul_of_nonneg_left (exp_neg_mul_norm_sub_sq_le_one_add_norm_rpow hαn
          one_pos (ht_ge_one k) (x := p.1) (hsupp_sub p.2 hφ0)) (norm_nonneg _)).trans_eq
          (by dsimp [Ck]; ring)
    dsimp only [G]
    rw [integral_const_mul, ← integral_prod _ hjoint, integral_prod_symm _ hjoint]
    congr 1; exact integral_congr_ae (.of_forall fun z ↦ by dsimp only; rw [integral_const_mul])
  have h_eq : (fun k ↦ ∫ x, G k x ∂μ) = fun k ↦ ∫ x, G k x ∂ν := funext fun k ↦ by
    rw [hfub k hμ, hfub k hν]; congr 2; ext z; rw [hconv k]
  exact tendsto_nhds_unique (hmoll_lim hμ) (h_eq ▸ hmoll_lim hν)

/-! ### 3. Signed pre-Hilbert space `ℰ_α` (`FiniteEnergySignedMeasure`) -/

/-- A signed Radon measure $\xi \in \mathfrak{M}$ of finite $\alpha$-Riesz energy, i.e., one whose
total variation $|\xi| = \xi^+ + \xi^-$ belongs to $\mathcal{E}^+_\alpha$. -/
@[ext]
structure FiniteEnergySignedMeasure (n : ℕ) (α : ℝ) where
  /-- Underlying signed Radon measure on $\mathbb{R}^n$. -/
  toSignedRadonMeasure : SignedRadonMeasure n
  /-- Finiteness of the $\alpha$-Riesz energy of $|\xi|$. -/
  isFiniteRieszEnergy_totalVariation :
    IsFiniteRieszEnergy n α toSignedRadonMeasure.totalVariation

namespace FiniteEnergySignedMeasure

theorem isFiniteRieszEnergy_posPart {n : ℕ} {α : ℝ} (ξ : FiniteEnergySignedMeasure n α) :
    IsFiniteRieszEnergy n α ξ.toSignedRadonMeasure.posPart :=
  ξ.isFiniteRieszEnergy_totalVariation.mono ξ.toSignedRadonMeasure.le_totalVariation_posPart

theorem isFiniteRieszEnergy_negPart {n : ℕ} {α : ℝ} (ξ : FiniteEnergySignedMeasure n α) :
    IsFiniteRieszEnergy n α ξ.toSignedRadonMeasure.negPart :=
  ξ.isFiniteRieszEnergy_totalVariation.mono ξ.toSignedRadonMeasure.le_totalVariation_negPart

/-- Embed a positive measure $\mu \in \mathcal{E}^+_\alpha$ into $\mathcal{E}_\alpha$. -/
def ofMeasure {n : ℕ} {α : ℝ} (μ : Measure (EuclideanSpace ℝ (Fin n)))
    (hμ : IsFiniteRieszEnergy n α μ) : FiniteEnergySignedMeasure n α :=
  have := hμ.isLocallyFiniteMeasure; ⟨SignedRadonMeasure.ofMeasure μ, by simpa using hμ⟩

theorem toSignedRadonMeasure_ofMeasure {n : ℕ} {α : ℝ}
    (μ : Measure (EuclideanSpace ℝ (Fin n))) (hμ : IsFiniteRieszEnergy n α μ) :
    have := hμ.isLocallyFiniteMeasure
    (ofMeasure μ hμ).toSignedRadonMeasure = SignedRadonMeasure.ofMeasure μ := rfl

instance instZero (n : ℕ) (α : ℝ) : Zero (FiniteEnergySignedMeasure n α) :=
  ⟨⟨0, by simpa using isFiniteRieszEnergy_zero n α⟩⟩
instance instAdd (n : ℕ) (α : ℝ) : Add (FiniteEnergySignedMeasure n α) :=
  ⟨fun ξ η ↦ ⟨ξ.toSignedRadonMeasure + η.toSignedRadonMeasure,
    (ξ.isFiniteRieszEnergy_totalVariation.add η.isFiniteRieszEnergy_totalVariation).mono
      (ξ.toSignedRadonMeasure.totalVariation_add_le η.toSignedRadonMeasure)⟩⟩
instance instNeg (n : ℕ) (α : ℝ) : Neg (FiniteEnergySignedMeasure n α) :=
  ⟨fun ξ ↦ ⟨-ξ.toSignedRadonMeasure, by
    rw [SignedRadonMeasure.totalVariation_neg]; exact ξ.isFiniteRieszEnergy_totalVariation⟩⟩
instance instSub (n : ℕ) (α : ℝ) : Sub (FiniteEnergySignedMeasure n α) :=
  ⟨fun ξ η ↦ ⟨ξ.toSignedRadonMeasure - η.toSignedRadonMeasure, by
    rw [sub_eq_add_neg]; exact (ξ + -η).isFiniteRieszEnergy_totalVariation⟩⟩
instance instSMulNat (n : ℕ) (α : ℝ) : SMul ℕ (FiniteEnergySignedMeasure n α) :=
  ⟨fun k ξ ↦ ⟨k • ξ.toSignedRadonMeasure, by
    rw [← Nat.cast_smul_eq_nsmul ℝ, SignedRadonMeasure.totalVariation_smul]
    exact ξ.isFiniteRieszEnergy_totalVariation.smul ENNReal.ofReal_ne_top⟩⟩
instance instSMulInt (n : ℕ) (α : ℝ) : SMul ℤ (FiniteEnergySignedMeasure n α) :=
  ⟨fun z ξ ↦ ⟨z • ξ.toSignedRadonMeasure, by
    rw [← Int.cast_smul_eq_zsmul ℝ, SignedRadonMeasure.totalVariation_smul]
    exact ξ.isFiniteRieszEnergy_totalVariation.smul ENNReal.ofReal_ne_top⟩⟩
instance instSMulReal (n : ℕ) (α : ℝ) : SMul ℝ (FiniteEnergySignedMeasure n α) :=
  ⟨fun c ξ ↦ ⟨c • ξ.toSignedRadonMeasure, by
    rw [SignedRadonMeasure.totalVariation_smul]
    exact ξ.isFiniteRieszEnergy_totalVariation.smul ENNReal.ofReal_ne_top⟩⟩

@[simp] theorem toSignedRadonMeasure_zero (n : ℕ) (α : ℝ) :
    (0 : FiniteEnergySignedMeasure n α).toSignedRadonMeasure = 0 := rfl
@[simp] theorem toSignedRadonMeasure_add {n : ℕ} {α : ℝ} (ξ η : FiniteEnergySignedMeasure n α) :
    (ξ + η).toSignedRadonMeasure = ξ.toSignedRadonMeasure + η.toSignedRadonMeasure := rfl
@[simp] theorem toSignedRadonMeasure_neg {n : ℕ} {α : ℝ} (ξ : FiniteEnergySignedMeasure n α) :
    (-ξ).toSignedRadonMeasure = -ξ.toSignedRadonMeasure := rfl
@[simp] theorem toSignedRadonMeasure_sub {n : ℕ} {α : ℝ} (ξ η : FiniteEnergySignedMeasure n α) :
    (ξ - η).toSignedRadonMeasure = ξ.toSignedRadonMeasure - η.toSignedRadonMeasure := rfl
@[simp] theorem toSignedRadonMeasure_smul {n : ℕ} {α : ℝ}
    (c : ℝ) (ξ : FiniteEnergySignedMeasure n α) :
    (c • ξ).toSignedRadonMeasure = c • ξ.toSignedRadonMeasure := rfl

instance instAddCommGroup (n : ℕ) (α : ℝ) : AddCommGroup (FiniteEnergySignedMeasure n α) :=
  Function.Injective.addCommGroup toSignedRadonMeasure (fun _ _ ↦ FiniteEnergySignedMeasure.ext)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance instModule (n : ℕ) (α : ℝ) : Module ℝ (FiniteEnergySignedMeasure n α) :=
  Function.Injective.module ℝ ⟨⟨toSignedRadonMeasure, rfl⟩, fun _ _ ↦ rfl⟩
    (fun _ _ ↦ FiniteEnergySignedMeasure.ext) (fun _ _ ↦ rfl)

end FiniteEnergySignedMeasure

private def signedPairDiff (n : ℕ) (α : ℝ) (ξ : FiniteEnergySignedMeasure n α)
    (μ : Measure (EuclideanSpace ℝ (Fin n))) : ℝ :=
  (rieszMutualEnergy n α ξ.toSignedRadonMeasure.posPart μ).toReal -
    (rieszMutualEnergy n α ξ.toSignedRadonMeasure.negPart μ).toReal

private theorem signedPairDiff_add_left {n : ℕ} {α : ℝ}
    (ξ η : FiniteEnergySignedMeasure n α) {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hμ : IsFiniteRieszEnergy n α μ) :
    signedPairDiff n α (ξ + η) μ = signedPairDiff n α ξ μ + signedPairDiff n α η μ := by
  let a₁ := (ξ + η).toSignedRadonMeasure.posPart
  let a₂ := ξ.toSignedRadonMeasure.negPart; let a₃ := η.toSignedRadonMeasure.negPart
  let b₁ := ξ.toSignedRadonMeasure.posPart; let b₂ := η.toSignedRadonMeasure.posPart
  let b₃ := (ξ + η).toSignedRadonMeasure.negPart
  have : IsLocallyFiniteMeasure (a₁ + a₂) := isLocallyFiniteMeasure_add' a₁ a₂
  have : IsLocallyFiniteMeasure (b₁ + b₂) := isLocallyFiniteMeasure_add' b₁ b₂
  have : IsLocallyFiniteMeasure (a₁ + a₂ + a₃) := isLocallyFiniteMeasure_add' (a₁ + a₂) a₃
  have : IsLocallyFiniteMeasure (b₁ + b₂ + b₃) := isLocallyFiniteMeasure_add' (b₁ + b₂) b₃
  have : (a₁ + a₂ + a₃).Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
  have : (b₁ + b₂ + b₃).Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
  have hm_eq : a₁ + a₂ + a₃ = b₁ + b₂ + b₃ := by
    refine Measure.ext_of_integral_eq_on_compactlySupported fun f ↦ ?_
    have h1 := (ξ + η).toSignedRadonMeasure.integral_posPart_sub_negPart f
    have h2 := ξ.toSignedRadonMeasure.integral_posPart_sub_negPart f
    have h3 := η.toSignedRadonMeasure.integral_posPart_sub_negPart f
    rw [FiniteEnergySignedMeasure.toSignedRadonMeasure_add,
      SignedRadonMeasure.toLinearMap_add, LinearMap.add_apply] at h1
    rw [integral_add_measure f.integrable f.integrable,
      integral_add_measure f.integrable f.integrable,
      integral_add_measure f.integrable f.integrable,
      integral_add_measure f.integrable f.integrable]
    dsimp only [a₁, a₂, a₃, b₁, b₂, b₃]
    change ∫ x, f x ∂(ξ + η).toSignedRadonMeasure.posPart -
      ∫ x, f x ∂(ξ + η).toSignedRadonMeasure.negPart = _ at h1; linarith
  have he_eq := congrArg (fun ρ ↦ (rieszMutualEnergy n α ρ μ).toReal) hm_eq
  have hlt1 : rieszMutualEnergy n α (a₁ + a₂) μ ≠ ⊤ := by
    rw [rieszMutualEnergy_add_left]
    exact (ENNReal.add_lt_top.mpr ⟨rieszMutualEnergy_lt_top (ξ + η).isFiniteRieszEnergy_posPart hμ,
      rieszMutualEnergy_lt_top ξ.isFiniteRieszEnergy_negPart hμ⟩).ne
  have hlt2 : rieszMutualEnergy n α (b₁ + b₂) μ ≠ ⊤ := by
    rw [rieszMutualEnergy_add_left]
    exact (ENNReal.add_lt_top.mpr ⟨rieszMutualEnergy_lt_top ξ.isFiniteRieszEnergy_posPart hμ,
      rieszMutualEnergy_lt_top η.isFiniteRieszEnergy_posPart hμ⟩).ne
  rw [rieszMutualEnergy_add_left n α (a₁ + a₂) a₃ μ,
    rieszMutualEnergy_add_left n α (b₁ + b₂) b₃ μ,
    ENNReal.toReal_add hlt1 (rieszMutualEnergy_lt_top η.isFiniteRieszEnergy_negPart hμ).ne,
    ENNReal.toReal_add hlt2 (rieszMutualEnergy_lt_top (ξ + η).isFiniteRieszEnergy_negPart hμ).ne,
    rieszMutualEnergy_add_left n α a₁ a₂ μ, rieszMutualEnergy_add_left n α b₁ b₂ μ,
    ENNReal.toReal_add (rieszMutualEnergy_lt_top (ξ + η).isFiniteRieszEnergy_posPart hμ).ne
      (rieszMutualEnergy_lt_top ξ.isFiniteRieszEnergy_negPart hμ).ne,
    ENNReal.toReal_add (rieszMutualEnergy_lt_top ξ.isFiniteRieszEnergy_posPart hμ).ne
      (rieszMutualEnergy_lt_top η.isFiniteRieszEnergy_posPart hμ).ne] at he_eq
  unfold signedPairDiff; linarith

private theorem signedPairDiff_smul_left {n : ℕ} {α : ℝ} (c : ℝ)
    (ξ : FiniteEnergySignedMeasure n α) (μ : Measure (EuclideanSpace ℝ (Fin n))) :
    signedPairDiff n α (c • ξ) μ = c * signedPairDiff n α ξ μ := by
  dsimp only [signedPairDiff]
  rcases le_or_gt 0 c with hc | hc
  · have hneg : (c • ξ.toSignedRadonMeasure).negPart =
        ENNReal.ofReal c • ξ.toSignedRadonMeasure.negPart := by
      rw [← SignedRadonMeasure.posPart_neg, ← smul_neg,
        SignedRadonMeasure.posPart_smul_of_nonneg hc, SignedRadonMeasure.posPart_neg]
    rw [FiniteEnergySignedMeasure.toSignedRadonMeasure_smul,
      SignedRadonMeasure.posPart_smul_of_nonneg hc, hneg,
      rieszMutualEnergy_smul_left, rieszMutualEnergy_smul_left,
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc]; ring
  · have hc' : 0 ≤ -c := neg_nonneg.mpr hc.le
    have h_eq : c • ξ.toSignedRadonMeasure = -((-c) • ξ.toSignedRadonMeasure) := by
      rw [neg_smul, neg_neg]
    have hneg : ((-c) • ξ.toSignedRadonMeasure).negPart =
        ENNReal.ofReal (-c) • ξ.toSignedRadonMeasure.negPart := by
      rw [← SignedRadonMeasure.posPart_neg, ← smul_neg,
        SignedRadonMeasure.posPart_smul_of_nonneg hc', SignedRadonMeasure.posPart_neg]
    rw [FiniteEnergySignedMeasure.toSignedRadonMeasure_smul, h_eq,
      SignedRadonMeasure.posPart_neg, SignedRadonMeasure.negPart_neg,
      SignedRadonMeasure.posPart_smul_of_nonneg hc', hneg,
      rieszMutualEnergy_smul_left, rieszMutualEnergy_smul_left,
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc']; ring

private theorem signedRaw_eq_pairDiff {n : ℕ} {α : ℝ} (ξ ζ : FiniteEnergySignedMeasure n α) :
    (rieszMutualEnergy n α ξ.toSignedRadonMeasure.posPart ζ.toSignedRadonMeasure.posPart).toReal +
    (rieszMutualEnergy n α ξ.toSignedRadonMeasure.negPart ζ.toSignedRadonMeasure.negPart).toReal -
    (rieszMutualEnergy n α ξ.toSignedRadonMeasure.posPart ζ.toSignedRadonMeasure.negPart).toReal -
    (rieszMutualEnergy n α ξ.toSignedRadonMeasure.negPart ζ.toSignedRadonMeasure.posPart).toReal =
    signedPairDiff n α ζ ξ.toSignedRadonMeasure.posPart -
      signedPairDiff n α ζ ξ.toSignedRadonMeasure.negPart := by
  dsimp only [signedPairDiff]
  rw [rieszMutualEnergy_comm ξ.toSignedRadonMeasure.posPart ζ.toSignedRadonMeasure.posPart,
    rieszMutualEnergy_comm ξ.toSignedRadonMeasure.negPart ζ.toSignedRadonMeasure.posPart,
    rieszMutualEnergy_comm ξ.toSignedRadonMeasure.posPart ζ.toSignedRadonMeasure.negPart,
    rieszMutualEnergy_comm ξ.toSignedRadonMeasure.negPart ζ.toSignedRadonMeasure.negPart]; ring

/-- Symmetric bilinear $\alpha$-Riesz energy inner product $\langle \xi, \eta \rangle =
\kappa_\alpha(\xi, \eta)$ on $\mathcal{E}_\alpha$. -/
def rieszSignedInner (n : ℕ) (α : ℝ) :
    FiniteEnergySignedMeasure n α →ₗ[ℝ] FiniteEnergySignedMeasure n α →ₗ[ℝ] ℝ where
  toFun ξ :=
    { toFun := fun η ↦
        (rieszMutualEnergy n α ξ.toSignedRadonMeasure.posPart
          η.toSignedRadonMeasure.posPart).toReal +
        (rieszMutualEnergy n α ξ.toSignedRadonMeasure.negPart
          η.toSignedRadonMeasure.negPart).toReal -
        (rieszMutualEnergy n α ξ.toSignedRadonMeasure.posPart
          η.toSignedRadonMeasure.negPart).toReal -
        (rieszMutualEnergy n α ξ.toSignedRadonMeasure.negPart
          η.toSignedRadonMeasure.posPart).toReal
      map_add' := by
        intro η₁ η₂
        rw [signedRaw_eq_pairDiff ξ (η₁ + η₂), signedRaw_eq_pairDiff ξ η₁,
          signedRaw_eq_pairDiff ξ η₂,
          signedPairDiff_add_left η₁ η₂ ξ.isFiniteRieszEnergy_posPart,
          signedPairDiff_add_left η₁ η₂ ξ.isFiniteRieszEnergy_negPart]; ring
      map_smul' := by
        intro c η; dsimp only [RingHom.id_apply, smul_eq_mul]
        rw [signedRaw_eq_pairDiff ξ (c • η), signedRaw_eq_pairDiff ξ η,
          signedPairDiff_smul_left, signedPairDiff_smul_left]; ring }
  map_add' := by
    intro ξ₁ ξ₂; ext η
    have h1 := signedPairDiff_add_left ξ₁ ξ₂ η.isFiniteRieszEnergy_posPart
    have h2 := signedPairDiff_add_left ξ₁ ξ₂ η.isFiniteRieszEnergy_negPart
    dsimp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk, signedPairDiff] at h1 h2 ⊢
    linarith
  map_smul' := by
    intro c ξ; ext η
    have h1 := signedPairDiff_smul_left c ξ η.toSignedRadonMeasure.posPart
    have h2 := signedPairDiff_smul_left c ξ η.toSignedRadonMeasure.negPart
    dsimp only [RingHom.id_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.coe_mk,
      AddHom.coe_mk, signedPairDiff] at h1 h2 ⊢
    linarith

theorem rieszSignedInner_apply (n : ℕ) (α : ℝ) (ξ η : FiniteEnergySignedMeasure n α) :
    rieszSignedInner n α ξ η =
      (rieszMutualEnergy n α ξ.toSignedRadonMeasure.posPart
        η.toSignedRadonMeasure.posPart).toReal +
      (rieszMutualEnergy n α ξ.toSignedRadonMeasure.negPart
        η.toSignedRadonMeasure.negPart).toReal -
      (rieszMutualEnergy n α ξ.toSignedRadonMeasure.posPart
        η.toSignedRadonMeasure.negPart).toReal -
      (rieszMutualEnergy n α ξ.toSignedRadonMeasure.negPart
        η.toSignedRadonMeasure.posPart).toReal := rfl

theorem rieszSignedInner_comm {n : ℕ} {α : ℝ} (ξ η : FiniteEnergySignedMeasure n α) :
    rieszSignedInner n α ξ η = rieszSignedInner n α η ξ := by
  rw [rieszSignedInner_apply, rieszSignedInner_apply,
    rieszMutualEnergy_comm ξ.toSignedRadonMeasure.posPart η.toSignedRadonMeasure.posPart,
    rieszMutualEnergy_comm ξ.toSignedRadonMeasure.negPart η.toSignedRadonMeasure.negPart,
    rieszMutualEnergy_comm ξ.toSignedRadonMeasure.posPart η.toSignedRadonMeasure.negPart,
    rieszMutualEnergy_comm ξ.toSignedRadonMeasure.negPart η.toSignedRadonMeasure.posPart]; ring

theorem rieszSignedInner_self_eq_rieszEnergyDistSq {n : ℕ} {α : ℝ}
    (ξ : FiniteEnergySignedMeasure n α) :
    rieszSignedInner n α ξ ξ =
      rieszEnergyDistSq n α ξ.toSignedRadonMeasure.posPart ξ.toSignedRadonMeasure.negPart := by
  rw [rieszSignedInner_apply, rieszEnergyDistSq_def, rieszEnergy_def, rieszEnergy_def,
    rieszMutualEnergy_comm ξ.toSignedRadonMeasure.negPart ξ.toSignedRadonMeasure.posPart]; ring

@[simp] theorem rieszSignedInner_ofMeasure {n : ℕ} {α : ℝ}
    {μ ν : Measure (EuclideanSpace ℝ (Fin n))}
    (hμ : IsFiniteRieszEnergy n α μ) (hν : IsFiniteRieszEnergy n α ν) :
    rieszSignedInner n α (.ofMeasure μ hμ) (.ofMeasure ν hν) =
      (rieszMutualEnergy n α μ ν).toReal := by
  have := hμ.isLocallyFiniteMeasure; have := hν.isLocallyFiniteMeasure
  rw [rieszSignedInner_apply, FiniteEnergySignedMeasure.toSignedRadonMeasure_ofMeasure,
    FiniteEnergySignedMeasure.toSignedRadonMeasure_ofMeasure]; simp

/-- Positive semidefiniteness of `rieszSignedInner` on $\mathcal{E}_\alpha$ for $\alpha < n$. -/
theorem rieszSignedInner_self_nonneg {n : ℕ} {α : ℝ} (hαn : α < (n : ℝ))
    (ξ : FiniteEnergySignedMeasure n α) : 0 ≤ rieszSignedInner n α ξ ξ := by
  rw [rieszSignedInner_self_eq_rieszEnergyDistSq]
  exact rieszEnergyDistSq_nonneg hαn ξ.isFiniteRieszEnergy_posPart ξ.isFiniteRieszEnergy_negPart

/-- Strict positive definiteness of `rieszSignedInner` on $\mathcal{E}_\alpha$ for
$0 < \alpha < n$. -/
theorem rieszSignedInner_self_eq_zero_iff {n : ℕ} {α : ℝ} (hα0 : 0 < α) (hαn : α < (n : ℝ))
    (ξ : FiniteEnergySignedMeasure n α) : rieszSignedInner n α ξ ξ = 0 ↔ ξ = 0 := by
  rw [rieszSignedInner_self_eq_rieszEnergyDistSq,
    rieszEnergyDistSq_eq_zero_iff hα0 hαn
      ξ.isFiniteRieszEnergy_posPart ξ.isFiniteRieszEnergy_negPart]
  refine ⟨fun h_eq ↦ ?_, fun h0 ↦ by subst h0; simp⟩
  ext f; rw [← ξ.toSignedRadonMeasure.integral_posPart_sub_negPart f, h_eq, sub_self]; rfl

namespace FiniteEnergySignedMeasure

/-- Inner-product core on `FiniteEnergySignedMeasure n α` for $0 < \alpha < n$. -/
@[instance_reducible]
def innerCore (n : ℕ) (α : ℝ) [Fact (0 < α)] [Fact (α < (n : ℝ))] :
    InnerProductSpace.Core ℝ (FiniteEnergySignedMeasure n α) where
  inner ξ η := rieszSignedInner n α ξ η
  conj_inner_symm ξ η := by simpa using rieszSignedInner_comm η ξ
  re_inner_nonneg ξ := rieszSignedInner_self_nonneg Fact.out ξ
  add_left ξ η ζ := by simp [map_add]
  smul_left ξ η r := by simp [map_smul]
  definite ξ h0 := (rieszSignedInner_self_eq_zero_iff Fact.out Fact.out ξ).mp h0

instance instNormedAddCommGroup (n : ℕ) (α : ℝ) [Fact (0 < α)] [Fact (α < (n : ℝ))] :
    NormedAddCommGroup (FiniteEnergySignedMeasure n α) :=
  @InnerProductSpace.Core.toNormedAddCommGroup ℝ (FiniteEnergySignedMeasure n α) _ _ _
    (innerCore n α)

instance instInnerProductSpace (n : ℕ) (α : ℝ) [Fact (0 < α)] [Fact (α < (n : ℝ))] :
    InnerProductSpace ℝ (FiniteEnergySignedMeasure n α) :=
  let _ : InnerProductSpace.Core ℝ (FiniteEnergySignedMeasure n α) := innerCore n α
  InnerProductSpace.ofCore inferInstance

@[simp] theorem inner_eq_rieszSignedInner {n : ℕ} {α : ℝ} [Fact (0 < α)] [Fact (α < (n : ℝ))]
    (ξ η : FiniteEnergySignedMeasure n α) : ⟪ξ, η⟫_ℝ = rieszSignedInner n α ξ η := rfl

theorem norm_sq_eq_rieszSignedInner {n : ℕ} {α : ℝ} [Fact (0 < α)] [Fact (α < (n : ℝ))]
    (ξ : FiniteEnergySignedMeasure n α) : ‖ξ‖ ^ 2 = rieszSignedInner n α ξ ξ := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_rieszSignedInner]

theorem norm_ofMeasure_sub_sq {n : ℕ} {α : ℝ} [Fact (0 < α)] [Fact (α < (n : ℝ))]
    {μ ν : Measure (EuclideanSpace ℝ (Fin n))}
    (hμ : IsFiniteRieszEnergy n α μ) (hν : IsFiniteRieszEnergy n α ν) :
    ‖ofMeasure μ hμ - ofMeasure ν hν‖ ^ 2 = rieszEnergyDistSq n α μ ν := by
  rw [@norm_sub_sq ℝ, norm_sq_eq_rieszSignedInner, norm_sq_eq_rieszSignedInner,
    inner_eq_rieszSignedInner, rieszSignedInner_ofMeasure, rieszSignedInner_ofMeasure,
    rieszSignedInner_ofMeasure, rieszEnergyDistSq_def, rieszEnergy_def, rieszEnergy_def,
    RCLike.re_to_real]; ring

end FiniteEnergySignedMeasure

end Papers.arxiv_2202_12418
