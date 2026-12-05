module

/- Source paper attribution (adapted work):
Filippo Dell'Oro and Vittorino Pata, "A hierarchy of heat conduction laws",
arXiv:2207.01428 (2022-07-04), https://arxiv.org/abs/2207.01428.
Copyright © 2022 Filippo Dell'Oro and Vittorino Pata.
Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), without warranties (CC BY 4.0 Section 5).
Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
No endorsement by the authors or licensor is implied. See README.md. -/

public import Papers.arxiv_2207_01428.Foundations
public import Papers.arxiv_2207_01428.InductiveProcedure
public import Papers.arxiv_2207_01428.OrderOneMGT
public import Papers.arxiv_2207_01428.Relaxations

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Ten Notable Evolution Equations from the Heat Conduction Hierarchy (Section 7)

Formalizes Section 7 of Filippo Dell'Oro and Vittorino Pata, *A hierarchy of heat conduction laws*
(`arXiv:2207.01428v1`, `main.tex`, lines 820–877): the ten canonical
evolution equations `(i)`–`(x)` for strictly positive parameters `a, b, c, d, e > 0` and a bounded
convex summable memory kernel `g : ℝ → ℝ` on `(0, ∞)` (not necessarily of unit total mass),
together with their derivations from the constitutive laws of the hierarchy and non-degenerate
Fourier-mode witnesses.

## Main declarations

* **Equation (i) — Classical heat equation**:
  `Papers.arxiv_2207_01428.HeatConduction.tenEq_i_heat_of_fourierLawOn`,
  `Papers.arxiv_2207_01428.HeatConduction.tenEq_i_heat_of_heatLawOrderOn_zero`.
* **Equation (ii) — Gurtin–Pipkin heat equation**:
  `Papers.arxiv_2207_01428.HeatConduction.GurtinPipkinEqOn`,
  `Papers.arxiv_2207_01428.HeatConduction.gurtinPipkinEqOn_iff`,
  `Papers.arxiv_2207_01428.HeatConduction.isMemoryKernel_normalize_unnormalized`,
  `Papers.arxiv_2207_01428.HeatConduction.gurtinPipkinEqOn_iff_gurtinPipkinColemanGurtinEqOn`,
  `Papers.arxiv_2207_01428.HeatConduction.tenEq_ii_gurtinPipkin_of_law`.
* **Equation (iii) — Coleman–Gurtin heat equation**:
  `Papers.arxiv_2207_01428.HeatConduction.ColemanGurtinEqOn`,
  `Papers.arxiv_2207_01428.HeatConduction.colemanGurtinEqOn_iff`,
  `Papers.arxiv_2207_01428.HeatConduction.colemanGurtinEqOn_iff_gurtinPipkinColemanGurtinEqOn`,
  `Papers.arxiv_2207_01428.HeatConduction.tenEq_iii_colemanGurtin_of_law`.
* **Equation (iv) — Weakly damped wave equation**:
  `Papers.arxiv_2207_01428.HeatConduction.WeaklyDampedWaveEqCanonicalOn`,
  `Papers.arxiv_2207_01428.HeatConduction.weaklyDampedWaveEqCanonicalOn_iff`,
  `Papers.arxiv_2207_01428.HeatConduction.weaklyDampedWaveEqCanonicalOn_iff_mct`,
  `Papers.arxiv_2207_01428.HeatConduction.tenEq_iv_weaklyDampedWave_of_maxwellCattaneoLawOn`.
* **Equation (v) — Strongly damped wave equation**:
  `Papers.arxiv_2207_01428.HeatConduction.tenEq_v_stronglyDampedWave_of_greenNaghdiTypeIIILawOn`,
  `HeatConduction.tenEq_v_stronglyDampedWave_of_heatLawOrderOneOn_eps_zero`.
* **Equation (vi) — Moore–Gibson–Thompson (MGT) equation**:
  `Papers.arxiv_2207_01428.HeatConduction.tenEq_vi_mgt_of_heatLawOrderOneOn`.
* **Equation (vii) — Regularized MGT equation**:
  `Papers.arxiv_2207_01428.HeatConduction.RegularizedMGTEqOn`,
  `Papers.arxiv_2207_01428.HeatConduction.regularizedMGTEqOn_iff`,
  `Papers.arxiv_2207_01428.HeatConduction.regularizedMGTEqOn_iff_mgtGeneralEqOn`,
  `Papers.arxiv_2207_01428.HeatConduction.tenEq_vii_regularizedMGT_of_heatLawOrderOneOn`.
* **Equation (viii) — MGT equation with memory of type I**:
  `Papers.arxiv_2207_01428.HeatConduction.MGTMemTypeIEqOn`,
  `Papers.arxiv_2207_01428.HeatConduction.mgtMemTypeIEqOn_iff`,
  `Papers.arxiv_2207_01428.HeatConduction.mgtMemTypeIEqOn_iff_mgtMemTypeIIStandardEqOn`,
  `Papers.arxiv_2207_01428.HeatConduction.tenEq_viii_mgtMemTypeI_of_heatLawOrderMemOn_one`.
* **Equation (ix) — MGT equation with memory of type II**:
  `Papers.arxiv_2207_01428.HeatConduction.MGTMemTypeIICanonicalEqOn`,
  `Papers.arxiv_2207_01428.HeatConduction.mgtMemTypeIICanonicalEqOn_iff`,
  `HeatConduction.mgtMemTypeIICanonicalEqOn_iff_evolutionOrderMemSuccEqOn_one`,
  `Papers.arxiv_2207_01428.HeatConduction.tenEq_ix_mgtMemTypeII_of_heatLawOrderMemOn_one`.
* **Equation (x) — Fourth-order equation of MGT type**:
  `Papers.arxiv_2207_01428.HeatConduction.FourthOrderMGTEqOn`,
  `Papers.arxiv_2207_01428.HeatConduction.fourthOrderMGTEqOn_iff`,
  `HeatConduction.fourthOrderMGTEqOn_iff_evolutionOrderTwoHyperbolicMGTOn`,
  `Papers.arxiv_2207_01428.HeatConduction.tenEq_x_fourthOrderMGT_of_heatLawOrderOn_two`.
* **Joint non-degenerate Fourier-mode witness**:
  `Papers.arxiv_2207_01428.HeatConduction.witness_tenEquations`.

## Source correspondence

* Section 7 (`main.tex`, lines 820–877, items `(i)`–`(x)`):
  `HeatEqFourierOn`, `GurtinPipkinEqOn`, `ColemanGurtinEqOn`,
  `WeaklyDampedWaveEqCanonicalOn`, `StronglyDampedWaveEqGNOn`, `MGTCanonicalEqOn`,
  `RegularizedMGTEqOn`, `MGTMemTypeIEqOn`, `MGTMemTypeIICanonicalEqOn`, `FourthOrderMGTEqOn`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2207_01428

namespace HeatConduction

open Filter MeasureTheory Set
open scoped BigOperators Gradient InnerProductSpace Topology

section Section7TenEquations

/-! ### Normalizing unnormalized bounded convex summable memory kernels -/

/-- Normalizing a nontrivial unnormalized memory kernel `g` by its total mass
`M = ∫_0^∞ g(s) ds > 0` produces a unit-mass memory kernel `g₀(s) = M⁻¹ g(s)`. -/
theorem isMemoryKernel_normalize_unnormalized {g : ℝ → ℝ}
    (hg : IsUnnormalizedMemoryKernel g)
    (hM : 0 < ∫ s in Set.Ioi 0, g s) :
    IsMemoryKernel (fun s ↦ (∫ r in Set.Ioi 0, g r)⁻¹ * g s) := by
  set M : ℝ := ∫ r in Set.Ioi 0, g r
  rcases isUnnormalizedMemoryKernel_iff.mp hg with ⟨hnonneg, hbdd, hconv, hint⟩
  refine isMemoryKernel_iff.mpr ⟨isUnnormalizedMemoryKernel_iff.mpr ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro s hs
    exact mul_nonneg (inv_nonneg.2 hM.le) (hnonneg s hs)
  · obtain ⟨B, hB⟩ := hbdd
    refine ⟨M⁻¹ * max B 0, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    have hgs : g s ≤ max B 0 := le_trans (hB ⟨s, hs, rfl⟩) (le_max_left B 0)
    exact mul_le_mul_of_nonneg_left hgs (inv_nonneg.2 hM.le)
  · exact hconv.smul (inv_nonneg.2 hM.le)
  · exact hint.const_mul M⁻¹
  · rw [integral_const_mul, inv_mul_cancel₀ hM.ne']

/-! ### Equation (i): The heat equation `∂_t v - a Δ v = 0` -/

/-- Equation `(i)` of Section 7: the classical heat equation `∂_t v - a Δ v = 0` is derived from
the Fourier law `q = -a ∇v` together with energy balance `\eqref{BASE}`. -/
theorem tenEq_i_heat_of_fourierLawOn {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {I : Set ℝ}
    (hΩ : IsOpen Ω) {a : ℝ}
    {v : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    {q : EuclideanSpace ℝ (Fin N) → ℝ → EuclideanSpace ℝ (Fin N)}
    (hbal : EnergyBalanceOn Ω I v q)
    (hlaw : FourierLawOn Ω I a v q) :
    HeatEqFourierOn Ω I a v :=
  heatEqFourierOn_of_fourierLawOn hΩ hbal hlaw

/-- Equation `(i)` of Section 7 also arises as the order-`0` case (`κ_0 = a`) of the
hierarchy `\eqref{ordern}`. -/
theorem tenEq_i_heat_of_heatLawOrderOn_zero {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {I : Set ℝ}
    (hΩ : IsOpen Ω) {a : ℝ} {ε ω κ : ℕ → ℝ}
    (hκ0 : κ 0 = a)
    {uSeq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    {q : EuclideanSpace ℝ (Fin N) → ℝ → EuclideanSpace ℝ (Fin N)}
    (hbal : EnergyBalanceOn Ω I (uSeq 0) q)
    (hlaw : HeatLawOrderOn Ω I ε ω κ uSeq q 0) :
    HeatEqFourierOn Ω I a (uSeq 0) := by
  refine heatEqFourierOn_of_fourierLawOn hΩ hbal (fourierLawOn_iff.mpr fun x hx t ht ↦ ?_)
  have h0 := (heatLawOrderOn_iff.mp hlaw) x hx t ht
  simp only [Finset.Icc_eq_empty (by decide : ¬ (1 : ℕ) ≤ 0), Finset.sum_empty, add_zero,
    hκ0, sub_zero] at h0
  exact h0

/-! ### Equation (ii): The Gurtin–Pipkin heat equation -/

/-- Equation `(ii)` of Section 7: the Gurtin–Pipkin heat equation
`∂_t v - ∫_0^∞ g(s) Δ v(t - s) ds = 0` on `Ω ×ˢ I`. -/
def GurtinPipkinEqOn {N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin N))) (I : Set ℝ)
    (g : ℝ → ℝ) (v : EuclideanSpace ℝ (Fin N) → ℝ → ℝ) : Prop :=
  ∀ x ∈ Ω, ∀ t ∈ I,
    deriv (v x) t -
      (∫ s in Set.Ioi 0, g s * Laplacian.laplacian (fun y ↦ v y (t - s)) x) = 0

/-- Pointwise characterization of `GurtinPipkinEqOn`. -/
@[simp, grind =]
theorem gurtinPipkinEqOn_iff {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} {I : Set ℝ}
    {g : ℝ → ℝ} {v : EuclideanSpace ℝ (Fin N) → ℝ → ℝ} :
    GurtinPipkinEqOn Ω I g v ↔
      ∀ x ∈ Ω, ∀ t ∈ I,
        deriv (v x) t -
          (∫ s in Set.Ioi 0, g s * Laplacian.laplacian (fun y ↦ v y (t - s)) x) = 0 :=
  Iff.rfl

/-- For `M = ∫_0^∞ g(s) ds ≠ 0`, `GurtinPipkinEqOn Ω I g v` is equivalent to the normalized
Gurtin–Pipkin–Coleman–Gurtin equation `\eqref{GPCGE}` with `ω = 0`, `κ = M`, and
`g₀(s) = M⁻¹ g(s)`. -/
theorem gurtinPipkinEqOn_iff_gurtinPipkinColemanGurtinEqOn {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {I : Set ℝ}
    {g : ℝ → ℝ} (hM : (∫ r in Set.Ioi 0, g r) ≠ 0)
    {v : EuclideanSpace ℝ (Fin N) → ℝ → ℝ} :
    GurtinPipkinEqOn Ω I g v ↔
      GurtinPipkinColemanGurtinEqOn Ω I 0 (∫ r in Set.Ioi 0, g r)
        (fun s ↦ (∫ r in Set.Ioi 0, g r)⁻¹ * g s) v := by
  set M : ℝ := ∫ r in Set.Ioi 0, g r
  rw [gurtinPipkinEqOn_iff, gurtinPipkinColemanGurtinEqOn_iff]
  refine forall₂_congr fun x _ ↦ forall₂_congr fun t _ ↦ ?_
  have hint :
      (1 : ℝ) * M *
          (∫ s in Set.Ioi 0, (M⁻¹ * g s) * Laplacian.laplacian (fun y ↦ v y (t - s)) x) =
        ∫ s in Set.Ioi 0, g s * Laplacian.laplacian (fun y ↦ v y (t - s)) x := by
    have hfun :
        (fun s ↦ (M⁻¹ * g s) * Laplacian.laplacian (fun y ↦ v y (t - s)) x) =
          fun s ↦ M⁻¹ * (g s * Laplacian.laplacian (fun y ↦ v y (t - s)) x) := by
      ext s
      ring
    rw [hfun, integral_const_mul, one_mul, ← mul_assoc, mul_inv_cancel₀ hM, one_mul]
  simp only [zero_mul, sub_zero, hint]

/-- Equation `(ii)` of Section 7 follows from energy balance `\eqref{BASE}` and the normalized
Gurtin–Pipkin law `\eqref{GPCG}` (`ω = 0`, `κ = ∫_0^∞ g(s) ds`, `g₀ = κ⁻¹ g`). -/
theorem tenEq_ii_gurtinPipkin_of_law {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {I : Set ℝ}
    (hΩ : IsOpen Ω) {g : ℝ → ℝ} (hM : (∫ r in Set.Ioi 0, g r) ≠ 0)
    {v : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    {q : EuclideanSpace ℝ (Fin N) → ℝ → EuclideanSpace ℝ (Fin N)}
    (hu0 : ∀ t ∈ I, ContDiffOn ℝ 2 (fun y ↦ v y t) Ω)
    (hu : ∀ t ∈ I, ∀ s ∈ Set.Ioi (0 : ℝ), ContDiffOn ℝ 2 (fun z ↦ v z (t - s)) Ω)
    (hmeas : ∀ x ∈ Ω, ∀ t ∈ I, ∀ᶠ y in 𝓝 x, AEStronglyMeasurable
      (fun s ↦ ((∫ r in Set.Ioi 0, g r)⁻¹ * g s) • gradient (fun z ↦ v z (t - s)) y)
      (volume.restrict (Set.Ioi 0)))
    (hint : ∀ x ∈ Ω, ∀ t ∈ I, IntegrableOn
      (fun s ↦ ((∫ r in Set.Ioi 0, g r)⁻¹ * g s) • gradient (fun z ↦ v z (t - s)) x)
      (Set.Ioi 0))
    (hmeas' : ∀ x ∈ Ω, ∀ t ∈ I, AEStronglyMeasurable
      (fun s ↦ ((∫ r in Set.Ioi 0, g r)⁻¹ * g s) •
        fderiv ℝ (gradient (fun z ↦ v z (t - s))) x)
      (volume.restrict (Set.Ioi 0)))
    (hbound : ∀ t ∈ I, ∃ bound : ℝ → ℝ, IntegrableOn bound (Set.Ioi 0) ∧
      ∀ᵐ s ∂(volume.restrict (Set.Ioi 0)), ∀ y ∈ Ω,
        ‖((∫ r in Set.Ioi 0, g r)⁻¹ * g s) •
          fderiv ℝ (gradient (fun z ↦ v z (t - s))) y‖ ≤ bound s)
    (hbal : EnergyBalanceOn Ω I v q)
    (hlaw : GurtinPipkinColemanGurtinLawOn Ω I 0 (∫ r in Set.Ioi 0, g r)
      (fun s ↦ (∫ r in Set.Ioi 0, g r)⁻¹ * g s) v q) :
    GurtinPipkinEqOn Ω I g v :=
  (gurtinPipkinEqOn_iff_gurtinPipkinColemanGurtinEqOn hM).mpr
    (gurtinPipkinColemanGurtinEqOn_of_law hΩ hu0 hu hmeas hint hmeas' hbound hbal hlaw)

/-! ### Equation (iii): The Coleman–Gurtin heat equation -/

/-- Equation `(iii)` of Section 7: the Coleman–Gurtin heat equation
`∂_t v - a Δ v - ∫_0^∞ g(s) Δ v(t - s) ds = 0` on `Ω ×ˢ I`. -/
def ColemanGurtinEqOn {N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin N))) (I : Set ℝ)
    (a : ℝ) (g : ℝ → ℝ) (v : EuclideanSpace ℝ (Fin N) → ℝ → ℝ) : Prop :=
  ∀ x ∈ Ω, ∀ t ∈ I,
    deriv (v x) t - a * Laplacian.laplacian (fun y ↦ v y t) x -
      (∫ s in Set.Ioi 0, g s * Laplacian.laplacian (fun y ↦ v y (t - s)) x) = 0

/-- Pointwise characterization of `ColemanGurtinEqOn`. -/
@[simp, grind =]
theorem colemanGurtinEqOn_iff {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} {I : Set ℝ}
    {a : ℝ} {g : ℝ → ℝ} {v : EuclideanSpace ℝ (Fin N) → ℝ → ℝ} :
    ColemanGurtinEqOn Ω I a g v ↔
      ∀ x ∈ Ω, ∀ t ∈ I,
        deriv (v x) t - a * Laplacian.laplacian (fun y ↦ v y t) x -
          (∫ s in Set.Ioi 0, g s * Laplacian.laplacian (fun y ↦ v y (t - s)) x) = 0 :=
  Iff.rfl

/-- For `M = ∫_0^∞ g(s) ds ≠ 0` and `κ = a + M ≠ 0`, `ColemanGurtinEqOn Ω I a g v` is equivalent
to `\eqref{GPCGE}` with `ω = a / (a + M)`, `κ = a + M`, and `g₀(s) = M⁻¹ g(s)`. -/
theorem colemanGurtinEqOn_iff_gurtinPipkinColemanGurtinEqOn {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {I : Set ℝ}
    {a : ℝ} {g : ℝ → ℝ}
    (hM : (∫ r in Set.Ioi 0, g r) ≠ 0)
    (hκ : a + (∫ r in Set.Ioi 0, g r) ≠ 0)
    {v : EuclideanSpace ℝ (Fin N) → ℝ → ℝ} :
    ColemanGurtinEqOn Ω I a g v ↔
      GurtinPipkinColemanGurtinEqOn Ω I
        (a / (a + ∫ r in Set.Ioi 0, g r)) (a + ∫ r in Set.Ioi 0, g r)
        (fun s ↦ (∫ r in Set.Ioi 0, g r)⁻¹ * g s) v := by
  set M : ℝ := ∫ r in Set.Ioi 0, g r
  rw [colemanGurtinEqOn_iff, gurtinPipkinColemanGurtinEqOn_iff]
  refine forall₂_congr fun x _ ↦ forall₂_congr fun t _ ↦ ?_
  have h1 : a / (a + M) * (a + M) = a := div_mul_cancel₀ a hκ
  have h2 : (1 - a / (a + M)) * (a + M) = M := by
    field_simp
    ring
  have hint :
      (1 - a / (a + M)) * (a + M) *
          (∫ s in Set.Ioi 0, (M⁻¹ * g s) * Laplacian.laplacian (fun y ↦ v y (t - s)) x) =
        ∫ s in Set.Ioi 0, g s * Laplacian.laplacian (fun y ↦ v y (t - s)) x := by
    have hfun :
        (fun s ↦ (M⁻¹ * g s) * Laplacian.laplacian (fun y ↦ v y (t - s)) x) =
          fun s ↦ M⁻¹ * (g s * Laplacian.laplacian (fun y ↦ v y (t - s)) x) := by
      ext s
      ring
    rw [h2, hfun, integral_const_mul, ← mul_assoc, mul_inv_cancel₀ hM, one_mul]
  rw [h1, hint]

/-- Equation `(iii)` of Section 7 follows from energy balance `\eqref{BASE}` and the normalized
Coleman–Gurtin law `\eqref{GPCG}` (`ω = a / (a + M)`, `κ = a + M`, `g₀ = M⁻¹ g`). -/
theorem tenEq_iii_colemanGurtin_of_law {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {I : Set ℝ}
    (hΩ : IsOpen Ω) {a : ℝ} {g : ℝ → ℝ}
    (hM : (∫ r in Set.Ioi 0, g r) ≠ 0)
    (hκ : a + (∫ r in Set.Ioi 0, g r) ≠ 0)
    {v : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    {q : EuclideanSpace ℝ (Fin N) → ℝ → EuclideanSpace ℝ (Fin N)}
    (hu0 : ∀ t ∈ I, ContDiffOn ℝ 2 (fun y ↦ v y t) Ω)
    (hu : ∀ t ∈ I, ∀ s ∈ Set.Ioi (0 : ℝ), ContDiffOn ℝ 2 (fun z ↦ v z (t - s)) Ω)
    (hmeas : ∀ x ∈ Ω, ∀ t ∈ I, ∀ᶠ y in 𝓝 x, AEStronglyMeasurable
      (fun s ↦ ((∫ r in Set.Ioi 0, g r)⁻¹ * g s) • gradient (fun z ↦ v z (t - s)) y)
      (volume.restrict (Set.Ioi 0)))
    (hint : ∀ x ∈ Ω, ∀ t ∈ I, IntegrableOn
      (fun s ↦ ((∫ r in Set.Ioi 0, g r)⁻¹ * g s) • gradient (fun z ↦ v z (t - s)) x)
      (Set.Ioi 0))
    (hmeas' : ∀ x ∈ Ω, ∀ t ∈ I, AEStronglyMeasurable
      (fun s ↦ ((∫ r in Set.Ioi 0, g r)⁻¹ * g s) •
        fderiv ℝ (gradient (fun z ↦ v z (t - s))) x)
      (volume.restrict (Set.Ioi 0)))
    (hbound : ∀ t ∈ I, ∃ bound : ℝ → ℝ, IntegrableOn bound (Set.Ioi 0) ∧
      ∀ᵐ s ∂(volume.restrict (Set.Ioi 0)), ∀ y ∈ Ω,
        ‖((∫ r in Set.Ioi 0, g r)⁻¹ * g s) •
          fderiv ℝ (gradient (fun z ↦ v z (t - s))) y‖ ≤ bound s)
    (hbal : EnergyBalanceOn Ω I v q)
    (hlaw : GurtinPipkinColemanGurtinLawOn Ω I
      (a / (a + ∫ r in Set.Ioi 0, g r)) (a + ∫ r in Set.Ioi 0, g r)
      (fun s ↦ (∫ r in Set.Ioi 0, g r)⁻¹ * g s) v q) :
    ColemanGurtinEqOn Ω I a g v :=
  (colemanGurtinEqOn_iff_gurtinPipkinColemanGurtinEqOn hM hκ).mpr
    (gurtinPipkinColemanGurtinEqOn_of_law hΩ hu0 hu hmeas hint hmeas' hbound hbal hlaw)

/-! ### Equation (iv): The weakly damped wave equation -/

/-- Equation `(iv)` of Section 7: the weakly damped wave equation
`∂_{tt} v + a ∂_t v - b Δ v = 0` on `Ω ×ˢ I`. -/
def WeaklyDampedWaveEqCanonicalOn {N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin N))) (I : Set ℝ)
    (a b : ℝ) (v : EuclideanSpace ℝ (Fin N) → ℝ → ℝ) : Prop :=
  ∀ x ∈ Ω, ∀ t ∈ I,
    iteratedDeriv 2 (v x) t + a * deriv (v x) t - b * Laplacian.laplacian (fun y ↦ v y t) x = 0

/-- Pointwise characterization of `WeaklyDampedWaveEqCanonicalOn`. -/
@[simp, grind =]
theorem weaklyDampedWaveEqCanonicalOn_iff {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} {I : Set ℝ}
    {a b : ℝ} {v : EuclideanSpace ℝ (Fin N) → ℝ → ℝ} :
    WeaklyDampedWaveEqCanonicalOn Ω I a b v ↔
      ∀ x ∈ Ω, ∀ t ∈ I,
        iteratedDeriv 2 (v x) t + a * deriv (v x) t -
          b * Laplacian.laplacian (fun y ↦ v y t) x = 0 :=
  Iff.rfl

/-- For `a ≠ 0`, `WeaklyDampedWaveEqCanonicalOn Ω I a b v` is equivalent to the Maxwell–Cattaneo
wave equation `WeaklyDampedWaveEqMCTOn Ω I (1 / a) (b / a) v` (`\eqref{WDWE}`). -/
theorem weaklyDampedWaveEqCanonicalOn_iff_mct {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {I : Set ℝ}
    {a b : ℝ} (ha : a ≠ 0) {v : EuclideanSpace ℝ (Fin N) → ℝ → ℝ} :
    WeaklyDampedWaveEqCanonicalOn Ω I a b v ↔
      WeaklyDampedWaveEqMCTOn Ω I (1 / a) (b / a) v := by
  rw [weaklyDampedWaveEqCanonicalOn_iff, weaklyDampedWaveEqMCTOn_iff]
  refine forall₂_congr fun x _ ↦ forall₂_congr fun t _ ↦ ?_
  constructor
  · intro h
    calc
      1 / a * iteratedDeriv 2 (v x) t + deriv (v x) t -
          b / a * Laplacian.laplacian (fun y ↦ v y t) x
        = a⁻¹ * (iteratedDeriv 2 (v x) t + a * deriv (v x) t -
            b * Laplacian.laplacian (fun y ↦ v y t) x) := by
          field_simp
      _ = 0 := by rw [h, mul_zero]
  · intro h
    calc
      iteratedDeriv 2 (v x) t + a * deriv (v x) t - b * Laplacian.laplacian (fun y ↦ v y t) x
        = a * (1 / a * iteratedDeriv 2 (v x) t + deriv (v x) t -
            b / a * Laplacian.laplacian (fun y ↦ v y t) x) := by
          field_simp
      _ = 0 := by rw [h, mul_zero]

/-- Equation `(iv)` of Section 7 follows from energy balance `\eqref{BASE}` and the
Maxwell–Cattaneo law `\eqref{MC}` with `ε = 1 / a` and `κ = b / a`. -/
theorem tenEq_iv_weaklyDampedWave_of_maxwellCattaneoLawOn {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {I : Set ℝ}
    (hΩ : IsOpen Ω) (hI : IsOpen I) {a b : ℝ} (ha : a ≠ 0)
    {v : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    {q : EuclideanSpace ℝ (Fin N) → ℝ → EuclideanSpace ℝ (Fin N)}
    (hu : ContDiffOn ℝ 2 (Function.uncurry v) (Ω ×ˢ I))
    (hq : ContDiffOn ℝ 2 (Function.uncurry q) (Ω ×ˢ I))
    (hbal : EnergyBalanceOn Ω I v q)
    (hlaw : MaxwellCattaneoLawOn Ω I (1 / a) (b / a) v q) :
    WeaklyDampedWaveEqCanonicalOn Ω I a b v :=
  (weaklyDampedWaveEqCanonicalOn_iff_mct ha).mpr
    (weaklyDampedWaveEqMCTOn_of_maxwellCattaneoLawOn hΩ hI hu hq hbal hlaw)

/-! ### Equation (v): The strongly damped wave equation -/

/-- Equation `(v)` of Section 7: the strongly damped wave equation
`∂_{tt} v - a Δ ∂_t v - b Δ v = 0` (`StronglyDampedWaveEqGNOn Ω I a b v`) is derived from energy
balance `\eqref{BASE}`, `\partial_t v = u`, and the Green–Naghdi type III law `\eqref{GN}`. -/
theorem tenEq_v_stronglyDampedWave_of_greenNaghdiTypeIIILawOn {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {I : Set ℝ}
    (hΩ : IsOpen Ω) (hI : IsOpen I) {a b : ℝ}
    {u v : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    {q : EuclideanSpace ℝ (Fin N) → ℝ → EuclideanSpace ℝ (Fin N)}
    (hu : ∀ t ∈ I, ContDiffOn ℝ 2 (fun y ↦ u y t) Ω)
    (hv : ∀ t ∈ I, ContDiffOn ℝ 2 (fun y ↦ v y t) Ω)
    (hchain : ∀ x ∈ Ω, ∀ t ∈ I, deriv (v x) t = u x t)
    (hbal : EnergyBalanceOn Ω I u q)
    (hlaw : GreenNaghdiTypeIIILawOn Ω I a b u v q) :
    StronglyDampedWaveEqGNOn Ω I a b v :=
  stronglyDampedWaveEqGNOn_of_greenNaghdiTypeIIILawOn hΩ hI hu hv hchain hbal hlaw

/-- Equation `(v)` of Section 7 also follows directly from the order-`1` heat law `\eqref{order1}`
at `ε = 0` (`κ = a`, `κ₁ = b`). -/
theorem tenEq_v_stronglyDampedWave_of_heatLawOrderOneOn_eps_zero {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {I : Set ℝ}
    (hΩ : IsOpen Ω) (hI : IsOpen I) {ω a b : ℝ}
    {u v : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    {q : EuclideanSpace ℝ (Fin N) → ℝ → EuclideanSpace ℝ (Fin N)}
    (hu : ∀ t ∈ I, ContDiffOn ℝ 2 (fun y ↦ u y t) Ω)
    (hv : ∀ t ∈ I, ContDiffOn ℝ 2 (fun y ↦ v y t) Ω)
    (hchain : ∀ x ∈ Ω, ∀ t ∈ I, deriv (v x) t = u x t)
    (hbal : EnergyBalanceOn Ω I u q)
    (hlaw : HeatLawOrderOneOn Ω I ω 0 a b v q) :
    StronglyDampedWaveEqGNOn Ω I a b v :=
  stronglyDampedWaveEqGNOn_of_greenNaghdiTypeIIILawOn hΩ hI hu hv hchain hbal
    ((heatLawOrderOneOn_eps_zero_iff hΩ hchain).mp hlaw)

/-! ### Equation (vi): The Moore–Gibson–Thompson (MGT) equation -/

/-- Equation `(vi)` of Section 7: the canonical Moore–Gibson–Thompson equation
`∂_{ttt} v + a ∂_{tt} v - b Δ ∂_t v - c Δ v = 0` (`MGTCanonicalEqOn Ω I a b c v`) follows from
energy balance `\eqref{BASE}` and the order-`1` law `\eqref{order1}` (`ω = 0`, `ε = 1 / a`,
`κ = (b - c / a) / a`, `κ₁ = c / a`). -/
theorem tenEq_vi_mgt_of_heatLawOrderOneOn {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {I : Set ℝ}
    (hΩ : IsOpen Ω) (hI : IsOpen I) {a b c : ℝ} (ha : a ≠ 0)
    {u v : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    {q : EuclideanSpace ℝ (Fin N) → ℝ → EuclideanSpace ℝ (Fin N)}
    (hu : ContDiffOn ℝ 2 (Function.uncurry u) (Ω ×ˢ I))
    (hv : ContDiffOn ℝ 4 (Function.uncurry v) (Ω ×ˢ I))
    (hq : ContDiffOn ℝ 2 (Function.uncurry q) (Ω ×ˢ I))
    (hchain : ∀ x ∈ Ω, ∀ t ∈ I, deriv (v x) t = u x t)
    (hbal : EnergyBalanceOn Ω I u q)
    (hlaw : HeatLawOrderOneOn Ω I 0 (1 / a) (mgtStabilityNumber b c a / a) (c / a) v q) :
    MGTCanonicalEqOn Ω I a b c v :=
  (mgtCanonicalEqOn_iff_mgtGeneralEqOn ha).mpr
    (mgtGeneralEqOn_of_heatLawOrderOneOn hΩ hI hu hv hq hchain hbal hlaw)

/-! ### Equation (vii): The regularized MGT equation -/

/-- Equation `(vii)` of Section 7: the regularized Moore–Gibson–Thompson equation
`∂_{ttt} v + a ∂_{tt} v - b Δ ∂_{tt} v - c Δ ∂_t v - d Δ v = 0` on `Ω ×ˢ I`. -/
def RegularizedMGTEqOn {N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin N))) (I : Set ℝ)
    (a b c d : ℝ) (v : EuclideanSpace ℝ (Fin N) → ℝ → ℝ) : Prop :=
  ∀ x ∈ Ω, ∀ t ∈ I,
    iteratedDeriv 3 (v x) t + a * iteratedDeriv 2 (v x) t -
      b * Laplacian.laplacian (fun y ↦ iteratedDeriv 2 (v y) t) x -
      c * Laplacian.laplacian (fun y ↦ deriv (v y) t) x -
      d * Laplacian.laplacian (fun y ↦ v y t) x = 0

/-- Pointwise characterization of `RegularizedMGTEqOn`. -/
@[simp, grind =]
theorem regularizedMGTEqOn_iff {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} {I : Set ℝ}
    {a b c d : ℝ} {v : EuclideanSpace ℝ (Fin N) → ℝ → ℝ} :
    RegularizedMGTEqOn Ω I a b c d v ↔
      ∀ x ∈ Ω, ∀ t ∈ I,
        iteratedDeriv 3 (v x) t + a * iteratedDeriv 2 (v x) t -
          b * Laplacian.laplacian (fun y ↦ iteratedDeriv 2 (v y) t) x -
          c * Laplacian.laplacian (fun y ↦ deriv (v y) t) x -
          d * Laplacian.laplacian (fun y ↦ v y t) x = 0 :=
  Iff.rfl

/-- For `a ≠ 0` and `c * a - d ≠ 0`, `RegularizedMGTEqOn Ω I a b c d v` is equivalent to the
general order-`1` MGT equation `MGTGeneralEqOn Ω I ω ε κ κ₁ v` (`\eqref{MGT}`) with
`ε = 1 / a`, `κ = c / a - d / a ^ 2`, `κ₁ = d / a`, and `ω = b / (c / a - d / a ^ 2)`. -/
theorem regularizedMGTEqOn_iff_mgtGeneralEqOn {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {I : Set ℝ}
    {a b c d : ℝ} (ha : a ≠ 0) (hca : c * a - d ≠ 0)
    {v : EuclideanSpace ℝ (Fin N) → ℝ → ℝ} :
    RegularizedMGTEqOn Ω I a b c d v ↔
      MGTGeneralEqOn Ω I (b / (c / a - d / a ^ 2)) (1 / a) (c / a - d / a ^ 2) (d / a) v := by
  have hκ_ne : c / a - d / a ^ 2 ≠ 0 := by
    have hrew : c / a - d / a ^ 2 = (c * a - d) / a ^ 2 := by
      field_simp
    rw [hrew]
    exact div_ne_zero hca (pow_ne_zero 2 ha)
  have h1 : 1 / a * (b / (c / a - d / a ^ 2)) * (c / a - d / a ^ 2) = b / a := by
    rw [one_div, mul_assoc, div_mul_cancel₀ _ hκ_ne, inv_mul_eq_div]
  have h2 : (c / a - d / a ^ 2) + 1 / a * (d / a) = c / a := by
    field_simp
    ring
  rw [regularizedMGTEqOn_iff, mgtGeneralEqOn_iff]
  refine forall₂_congr fun x _ ↦ forall₂_congr fun t _ ↦ ?_
  rw [h1, h2]
  constructor
  · intro h
    calc
      1 / a * iteratedDeriv 3 (v x) t + iteratedDeriv 2 (v x) t -
          b / a * Laplacian.laplacian (fun y ↦ iteratedDeriv 2 (v y) t) x -
          c / a * Laplacian.laplacian (fun y ↦ deriv (v y) t) x -
          d / a * Laplacian.laplacian (fun y ↦ v y t) x
        = a⁻¹ * (iteratedDeriv 3 (v x) t + a * iteratedDeriv 2 (v x) t -
            b * Laplacian.laplacian (fun y ↦ iteratedDeriv 2 (v y) t) x -
            c * Laplacian.laplacian (fun y ↦ deriv (v y) t) x -
            d * Laplacian.laplacian (fun y ↦ v y t) x) := by
          field_simp
      _ = 0 := by rw [h, mul_zero]
  · intro h
    calc
      iteratedDeriv 3 (v x) t + a * iteratedDeriv 2 (v x) t -
          b * Laplacian.laplacian (fun y ↦ iteratedDeriv 2 (v y) t) x -
          c * Laplacian.laplacian (fun y ↦ deriv (v y) t) x -
          d * Laplacian.laplacian (fun y ↦ v y t) x
        = a * (1 / a * iteratedDeriv 3 (v x) t + iteratedDeriv 2 (v x) t -
            b / a * Laplacian.laplacian (fun y ↦ iteratedDeriv 2 (v y) t) x -
            c / a * Laplacian.laplacian (fun y ↦ deriv (v y) t) x -
            d / a * Laplacian.laplacian (fun y ↦ v y t) x) := by
          field_simp
      _ = 0 := by rw [h, mul_zero]

/-- Equation `(vii)` of Section 7 follows from energy balance `\eqref{BASE}` and the order-`1`
constitutive law `\eqref{order1}` (`ω = b / (c / a - d / a ^ 2)`). -/
theorem tenEq_vii_regularizedMGT_of_heatLawOrderOneOn {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {I : Set ℝ}
    (hΩ : IsOpen Ω) (hI : IsOpen I) {a b c d : ℝ} (ha : a ≠ 0) (hca : c * a - d ≠ 0)
    {u v : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    {q : EuclideanSpace ℝ (Fin N) → ℝ → EuclideanSpace ℝ (Fin N)}
    (hu : ContDiffOn ℝ 2 (Function.uncurry u) (Ω ×ˢ I))
    (hv : ContDiffOn ℝ 4 (Function.uncurry v) (Ω ×ˢ I))
    (hq : ContDiffOn ℝ 2 (Function.uncurry q) (Ω ×ˢ I))
    (hchain : ∀ x ∈ Ω, ∀ t ∈ I, deriv (v x) t = u x t)
    (hbal : EnergyBalanceOn Ω I u q)
    (hlaw : HeatLawOrderOneOn Ω I
      (b / (c / a - d / a ^ 2)) (1 / a) (c / a - d / a ^ 2) (d / a) v q) :
    RegularizedMGTEqOn Ω I a b c d v :=
  (regularizedMGTEqOn_iff_mgtGeneralEqOn ha hca).mpr
    (mgtGeneralEqOn_of_heatLawOrderOneOn hΩ hI hu hv hq hchain hbal hlaw)

/-! ### Equation (viii): The MGT equation with memory of type I -/

/-- Equation `(viii)` of Section 7: the Moore–Gibson–Thompson equation with memory of type I
`∂_{ttt} v + a ∂_{tt} v - b Δ ∂_t v - c Δ v + ∫_0^∞ g(s) Δ v(t - s) ds = 0` on `Ω ×ˢ I`. -/
def MGTMemTypeIEqOn {N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin N))) (I : Set ℝ)
    (a b c : ℝ) (g : ℝ → ℝ) (v : EuclideanSpace ℝ (Fin N) → ℝ → ℝ) : Prop :=
  ∀ x ∈ Ω, ∀ t ∈ I,
    iteratedDeriv 3 (v x) t + a * iteratedDeriv 2 (v x) t -
      b * Laplacian.laplacian (fun y ↦ deriv (v y) t) x -
      c * Laplacian.laplacian (fun y ↦ v y t) x +
      (∫ s in Set.Ioi 0, g s * Laplacian.laplacian (fun y ↦ v y (t - s)) x) = 0

/-- Pointwise characterization of `MGTMemTypeIEqOn`. -/
@[simp, grind =]
theorem mgtMemTypeIEqOn_iff {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} {I : Set ℝ}
    {a b c : ℝ} {g : ℝ → ℝ} {v : EuclideanSpace ℝ (Fin N) → ℝ → ℝ} :
    MGTMemTypeIEqOn Ω I a b c g v ↔
      ∀ x ∈ Ω, ∀ t ∈ I,
        iteratedDeriv 3 (v x) t + a * iteratedDeriv 2 (v x) t -
          b * Laplacian.laplacian (fun y ↦ deriv (v y) t) x -
          c * Laplacian.laplacian (fun y ↦ v y t) x +
          (∫ s in Set.Ioi 0, g s * Laplacian.laplacian (fun y ↦ v y (t - s)) x) = 0 :=
  Iff.rfl

/-- Remark 5.1 realization of Equation `(viii)`: for `a ≠ 0`, `M = ∫_0^∞ g(s) ds ≠ 0`, and
`c ≠ M`, `MGTMemTypeIEqOn Ω I a b c g v` is equivalent to `MGTMemTypeIIStandardEqOn`
(`\eqref{tipoII}`) with `ε_1 = 1 / a`, `ω_1 = 0`, `ω_2 = c / (c - M) > 1` (for `c > M > 0`),
`κ_0 = b / a - (c - M) / a ^ 2`, `κ_1 = (c - M) / a`, `g_2(s) = M⁻¹ g(s)`, and `u_1 = v`. -/
theorem mgtMemTypeIEqOn_iff_mgtMemTypeIIStandardEqOn {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {I : Set ℝ}
    {a b c : ℝ} {g : ℝ → ℝ}
    (ha : a ≠ 0) (hM : (∫ r in Set.Ioi 0, g r) ≠ 0)
    (hcM : c - (∫ r in Set.Ioi 0, g r) ≠ 0)
    {uSeq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ → ℝ} :
    let M : ℝ := ∫ r in Set.Ioi 0, g r
    let ε : ℕ → ℝ := fun j ↦ if j = 1 then 1 / a else 0
    let ω : ℕ → ℝ := fun j ↦ if j = 2 then c / (c - M) else 0
    let κ : ℕ → ℝ := fun m ↦
      if m = 0 then b / a - (c - M) / a ^ 2 else if m = 1 then (c - M) / a else 0
    let gSeq : ℕ → ℝ → ℝ := fun j s ↦ if j = 2 then M⁻¹ * g s else 0
    MGTMemTypeIEqOn Ω I a b c g (uSeq 1) ↔
      MGTMemTypeIIStandardEqOn Ω I ε ω κ gSeq uSeq := by
  intro M ε ω κ gSeq
  have hcM' : c - M ≠ 0 := hcM
  have hα : alphaCoeff ε 1 1 = 1 / a := by
    rw [alphaCoeff_one_one]
    simp [ε]
  have hβ : betaCoeff ε ω κ 1 1 = b / a := by
    rw [betaCoeff_one_one]
    simp only [ε, κ, one_ne_zero, ↓reduceIte]
    field_simp
    ring
  have hωκ : ω 2 * κ 1 = c / a := by
    simp only [ω, κ, ↓reduceIte, one_ne_zero]
    rw [div_mul_div_cancel₀ hcM']
  have h1ωκ : (1 - ω 2) * κ 1 = -(M / a) := by
    simp only [ω, κ, ↓reduceIte, one_ne_zero]
    have hsub : 1 - c / (c - M) = -M / (c - M) := by
      field_simp
      ring
    rw [hsub, div_mul_div_cancel₀ hcM', neg_div]
  rw [mgtMemTypeIEqOn_iff, mgtMemTypeIIStandardEqOn_iff]
  refine forall₂_congr fun x _ ↦ forall₂_congr fun t _ ↦ ?_
  have hint :
      (1 - ω 2) * κ 1 *
          (∫ s in Set.Ioi 0, gSeq 2 s * Laplacian.laplacian (fun y ↦ uSeq 1 y (t - s)) x) =
        -(1 / a * ∫ s in Set.Ioi 0, g s * Laplacian.laplacian (fun y ↦ uSeq 1 y (t - s)) x) := by
    have hfun :
        (fun s ↦ gSeq 2 s * Laplacian.laplacian (fun y ↦ uSeq 1 y (t - s)) x) =
          fun s ↦ M⁻¹ * (g s * Laplacian.laplacian (fun y ↦ uSeq 1 y (t - s)) x) := by
      ext s
      simp only [gSeq, ↓reduceIte]
      ring
    rw [h1ωκ, hfun, integral_const_mul]
    calc
      -(M / a) * (M⁻¹ * ∫ s in Set.Ioi 0, g s * Laplacian.laplacian (fun y ↦ uSeq 1 y (t - s)) x)
          = -((M * M⁻¹) * a⁻¹ *
              ∫ s in Set.Ioi 0, g s * Laplacian.laplacian (fun y ↦ uSeq 1 y (t - s)) x) := by ring
      _ = -(1 / a * ∫ s in Set.Ioi 0, g s * Laplacian.laplacian (fun y ↦ uSeq 1 y (t - s)) x) := by
          rw [mul_inv_cancel₀ hM, one_mul, one_div]
  rw [hα, hβ, hωκ, hint, sub_neg_eq_add]
  constructor
  · intro h
    calc
      1 / a * iteratedDeriv 3 (uSeq 1 x) t + iteratedDeriv 2 (uSeq 1 x) t -
          b / a * Laplacian.laplacian (fun y ↦ deriv (uSeq 1 y) t) x -
          c / a * Laplacian.laplacian (fun y ↦ uSeq 1 y t) x +
          1 / a * ∫ s in Set.Ioi 0, g s * Laplacian.laplacian (fun y ↦ uSeq 1 y (t - s)) x
        = a⁻¹ * (iteratedDeriv 3 (uSeq 1 x) t + a * iteratedDeriv 2 (uSeq 1 x) t -
            b * Laplacian.laplacian (fun y ↦ deriv (uSeq 1 y) t) x -
            c * Laplacian.laplacian (fun y ↦ uSeq 1 y t) x +
            ∫ s in Set.Ioi 0, g s * Laplacian.laplacian (fun y ↦ uSeq 1 y (t - s)) x) := by
          field_simp
      _ = 0 := by rw [h, mul_zero]
  · intro h
    calc
      iteratedDeriv 3 (uSeq 1 x) t + a * iteratedDeriv 2 (uSeq 1 x) t -
          b * Laplacian.laplacian (fun y ↦ deriv (uSeq 1 y) t) x -
          c * Laplacian.laplacian (fun y ↦ uSeq 1 y t) x +
          ∫ s in Set.Ioi 0, g s * Laplacian.laplacian (fun y ↦ uSeq 1 y (t - s)) x
        = a * (1 / a * iteratedDeriv 3 (uSeq 1 x) t + iteratedDeriv 2 (uSeq 1 x) t -
            b / a * Laplacian.laplacian (fun y ↦ deriv (uSeq 1 y) t) x -
            c / a * Laplacian.laplacian (fun y ↦ uSeq 1 y t) x +
            1 / a * ∫ s in Set.Ioi 0, g s * Laplacian.laplacian (fun y ↦ uSeq 1 y (t - s)) x) := by
          field_simp
      _ = 0 := by rw [h, mul_zero]

/-- Equation `(viii)` of Section 7 follows from energy balance `\eqref{BASE}` and the order-`1`
memory-relaxed law `\eqref{ordernmem}` (`n = 1`, `ω_1 = 0`, `κ_2 = 0`, `ω_2 > 1`). -/
theorem tenEq_viii_mgtMemTypeI_of_heatLawOrderMemOn_one {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {I J : Set ℝ}
    (hΩ : IsOpen Ω) (hI : IsOpen I) (hJ : IsOpen J)
    {a b c : ℝ} {g : ℝ → ℝ}
    (ha : a ≠ 0) (hM : (∫ r in Set.Ioi 0, g r) ≠ 0)
    (hcM : c - (∫ r in Set.Ioi 0, g r) ≠ 0)
    {uSeq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    {q : EuclideanSpace ℝ (Fin N) → ℝ → EuclideanSpace ℝ (Fin N)}
    (hu0 : ContDiffOn ℝ 2 (Function.uncurry (uSeq 0)) (Ω ×ˢ I))
    (hu1 : ContDiffOn ℝ 4 (Function.uncurry (uSeq 1)) (Ω ×ˢ I))
    (hq : ContDiffOn ℝ 2 (Function.uncurry q) (Ω ×ˢ I))
    (hu_mem : ∀ t ∈ I ∩ J, ∀ s ∈ Set.Ioi (0 : ℝ),
      ContDiffOn ℝ 2 (fun z ↦ uSeq 1 z (t - s)) Ω)
    (hmeas_mem : ∀ x ∈ Ω, ∀ t ∈ I ∩ J, ∀ᶠ y in 𝓝 x, AEStronglyMeasurable
      (fun s ↦ ((∫ r in Set.Ioi 0, g r)⁻¹ * g s) • gradient (fun z ↦ uSeq 1 z (t - s)) y)
      (volume.restrict (Set.Ioi 0)))
    (hint_mem : ∀ x ∈ Ω, ∀ t ∈ I ∩ J, IntegrableOn
      (fun s ↦ ((∫ r in Set.Ioi 0, g r)⁻¹ * g s) • gradient (fun z ↦ uSeq 1 z (t - s)) x)
      (Set.Ioi 0))
    (hmeas'_mem : ∀ x ∈ Ω, ∀ t ∈ I ∩ J, AEStronglyMeasurable
      (fun s ↦ ((∫ r in Set.Ioi 0, g r)⁻¹ * g s) •
        fderiv ℝ (gradient (fun z ↦ uSeq 1 z (t - s))) x)
      (volume.restrict (Set.Ioi 0)))
    (hbound_mem : ∀ t ∈ I ∩ J, ∃ bound : ℝ → ℝ, IntegrableOn bound (Set.Ioi 0) ∧
      ∀ᵐ s ∂(volume.restrict (Set.Ioi 0)), ∀ y ∈ Ω,
        ‖((∫ r in Set.Ioi 0, g r)⁻¹ * g s) •
          fderiv ℝ (gradient (fun z ↦ uSeq 1 z (t - s))) y‖ ≤ bound s)
    (hbal : EnergyBalanceOn Ω I (uSeq 0) q)
    (hchain : IsThermalChainOn Ω J uSeq)
    (hlaw : HeatLawOrderMemOn Ω I
      (fun j ↦ if j = 1 then 1 / a else 0)
      (fun j ↦ if j = 2 then c / (c - ∫ r in Set.Ioi 0, g r) else 0)
      (fun m ↦
        if m = 0 then b / a - (c - ∫ r in Set.Ioi 0, g r) / a ^ 2
        else if m = 1 then (c - ∫ r in Set.Ioi 0, g r) / a else 0)
      (fun j s ↦ if j = 2 then (∫ r in Set.Ioi 0, g r)⁻¹ * g s else 0)
      uSeq q 1) :
    MGTMemTypeIEqOn Ω (I ∩ J) a b c g (uSeq 1) := by
  have hb2 : betaCoeff
      (fun j ↦ if j = 1 then 1 / a else 0)
      (fun j ↦ if j = 2 then c / (c - ∫ r in Set.Ioi 0, g r) else 0)
      (fun m ↦
        if m = 0 then b / a - (c - ∫ r in Set.Ioi 0, g r) / a ^ 2
        else if m = 1 then (c - ∫ r in Set.Ioi 0, g r) / a else 0)
      1 2 = 0 := by
    rw [betaCoeff_one_two]
    simp
  have hmem := mgtMemTypeIIStandardEqOn_of_heatLawOrderMemOn_one hΩ hI hJ hb2 (by simp)
    hu0 hu1 hq hu_mem
    (fun x hx t ht ↦ by simp only [↓reduceIte]; exact hmeas_mem x hx t ht)
    (fun x hx t ht ↦ by simp only [↓reduceIte]; exact hint_mem x hx t ht)
    (fun x hx t ht ↦ by simp only [↓reduceIte]; exact hmeas'_mem x hx t ht)
    (fun t ht ↦ by simp only [↓reduceIte]; exact hbound_mem t ht)
    hbal hchain hlaw
  exact (mgtMemTypeIEqOn_iff_mgtMemTypeIIStandardEqOn ha hM hcM).mpr hmem

/-! ### Equation (ix): The MGT equation with memory of type II -/

/-- Equation `(ix)` of Section 7: the Moore–Gibson–Thompson equation with memory of type II
`∂_{ttt} v + a ∂_{tt} v - b Δ ∂_t v - c Δ v + ∫_0^∞ g(s) Δ ∂_t v(t - s) ds = 0` on `Ω ×ˢ I`. -/
def MGTMemTypeIICanonicalEqOn {N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin N))) (I : Set ℝ)
    (a b c : ℝ) (g : ℝ → ℝ) (v : EuclideanSpace ℝ (Fin N) → ℝ → ℝ) : Prop :=
  ∀ x ∈ Ω, ∀ t ∈ I,
    iteratedDeriv 3 (v x) t + a * iteratedDeriv 2 (v x) t -
      b * Laplacian.laplacian (fun y ↦ deriv (v y) t) x -
      c * Laplacian.laplacian (fun y ↦ v y t) x +
      (∫ s in Set.Ioi 0, g s * Laplacian.laplacian (fun y ↦ deriv (v y) (t - s)) x) = 0

/-- Pointwise characterization of `MGTMemTypeIICanonicalEqOn`. -/
@[simp, grind =]
theorem mgtMemTypeIICanonicalEqOn_iff {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} {I : Set ℝ}
    {a b c : ℝ} {g : ℝ → ℝ} {v : EuclideanSpace ℝ (Fin N) → ℝ → ℝ} :
    MGTMemTypeIICanonicalEqOn Ω I a b c g v ↔
      ∀ x ∈ Ω, ∀ t ∈ I,
        iteratedDeriv 3 (v x) t + a * iteratedDeriv 2 (v x) t -
          b * Laplacian.laplacian (fun y ↦ deriv (v y) t) x -
          c * Laplacian.laplacian (fun y ↦ v y t) x +
          (∫ s in Set.Ioi 0, g s * Laplacian.laplacian (fun y ↦ deriv (v y) (t - s)) x) = 0 :=
  Iff.rfl

/-- Realization of Equation `(ix)` from `\eqref{tipoII}` integrated form
(`MGTMemTypeIIIntegratedEqOn`) for a kernel `g` satisfying `g(s) = ∫_s^∞ g'(y) dy`
(`g₂ = M⁻¹ g'`, `M = ∫_0^∞ g'(y) dy ≠ 0`, `ε₁ = 1 / a`, `ω₁ = 0`,
`κ₀ = b / a - c / a ^ 2`, `κ₁ = c / a`, `κ₂ = 0`, `(1 - ω₂) κ₁ = M / a`,
so `ω₂ = 1 - M / c`):
`MGTMemTypeIICanonicalEqOn Ω I a b c g (uSeq 1) ↔`
`  MGTMemTypeIIIntegratedEqOn Ω I ε ω κ gSeq uSeq`. -/
theorem mgtMemTypeIICanonicalEqOn_iff_mgtMemTypeIIIntegratedEqOn {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {I : Set ℝ}
    {a b c : ℝ} {g g' : ℝ → ℝ}
    (ha : a ≠ 0) (hc : c ≠ 0) (hM : (∫ r in Set.Ioi 0, g' r) ≠ 0)
    (hg_repr : ∀ s ∈ Set.Ioi (0 : ℝ), g s = ∫ y in Set.Ioi s, g' y)
    {uSeq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ → ℝ} :
    let M : ℝ := ∫ r in Set.Ioi 0, g' r
    let ε : ℕ → ℝ := fun j ↦ if j = 1 then 1 / a else 0
    let ω : ℕ → ℝ := fun j ↦ if j = 2 then 1 - M / c else 0
    let κ : ℕ → ℝ := fun m ↦ if m = 0 then b / a - c / a ^ 2 else if m = 1 then c / a else 0
    let gSeq : ℕ → ℝ → ℝ := fun j s ↦ if j = 2 then M⁻¹ * g' s else 0
    MGTMemTypeIICanonicalEqOn Ω I a b c g (uSeq 1) ↔
      MGTMemTypeIIIntegratedEqOn Ω I ε ω κ gSeq uSeq := by
  intro M ε ω κ gSeq
  have hα : alphaCoeff ε 1 1 = 1 / a := by
    rw [alphaCoeff_one_one]
    simp [ε]
  have hβ1 : betaCoeff ε ω κ 1 1 = b / a := by
    rw [betaCoeff_one_one]
    simp only [ε, κ, one_ne_zero, ↓reduceIte]
    field_simp
    ring
  have h1ωκ : (1 - ω 2) * κ 1 = M / a := by
    simp only [ω, κ, ↓reduceIte, one_ne_zero]
    have hsub : 1 - (1 - M / c) = M / c := by ring
    rw [hsub, div_mul_div_cancel₀ hc]
  have hκ1 : κ 1 = c / a := by simp [κ]
  have hint_ker : ∀ s ∈ Set.Ioi (0 : ℝ),
      integratedMemoryKernel (ω 2) (κ 1) (gSeq 2) s = 1 / a * g s := by
    intro s hs
    simp only [integratedMemoryKernel_apply, gSeq, ↓reduceIte, integral_const_mul, h1ωκ]
    rw [← hg_repr s hs, mul_comm (M / a) (M⁻¹ * g s)]
    calc
      (M⁻¹ * g s) * (M / a) = g s * ((M⁻¹ * M) * a⁻¹) := by ring
      _ = 1 / a * g s := by rw [inv_mul_cancel₀ hM, one_mul]; ring
  rw [mgtMemTypeIICanonicalEqOn_iff, mgtMemTypeIIIntegratedEqOn_iff]
  refine forall₂_congr fun x _ ↦ forall₂_congr fun t _ ↦ ?_
  have hint :
      (∫ s in Set.Ioi 0, integratedMemoryKernel (ω 2) (κ 1) (gSeq 2) s *
          Laplacian.laplacian (fun y ↦ deriv (uSeq 1 y) (t - s)) x) =
        1 / a * ∫ s in Set.Ioi 0, g s *
          Laplacian.laplacian (fun y ↦ deriv (uSeq 1 y) (t - s)) x := by
    have hcongr : Set.EqOn
        (fun s ↦ integratedMemoryKernel (ω 2) (κ 1) (gSeq 2) s *
          Laplacian.laplacian (fun y ↦ deriv (uSeq 1 y) (t - s)) x)
        (fun s ↦ 1 / a * (g s *
          Laplacian.laplacian (fun y ↦ deriv (uSeq 1 y) (t - s)) x)) (Set.Ioi 0) := by
      intro s hs
      dsimp only
      rw [hint_ker s hs, mul_assoc]
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul]
  rw [hα, hβ1, hint, hκ1]
  constructor
  · intro h
    calc
      1 / a * iteratedDeriv 3 (uSeq 1 x) t + iteratedDeriv 2 (uSeq 1 x) t -
          b / a * Laplacian.laplacian (fun y ↦ deriv (uSeq 1 y) t) x -
          c / a * Laplacian.laplacian (fun y ↦ uSeq 1 y t) x +
          1 / a * ∫ s in Set.Ioi 0, g s *
            Laplacian.laplacian (fun y ↦ deriv (uSeq 1 y) (t - s)) x
        = a⁻¹ * (iteratedDeriv 3 (uSeq 1 x) t + a * iteratedDeriv 2 (uSeq 1 x) t -
            b * Laplacian.laplacian (fun y ↦ deriv (uSeq 1 y) t) x -
            c * Laplacian.laplacian (fun y ↦ uSeq 1 y t) x +
            ∫ s in Set.Ioi 0, g s *
              Laplacian.laplacian (fun y ↦ deriv (uSeq 1 y) (t - s)) x) := by
          field_simp
      _ = 0 := by rw [h, mul_zero]
  · intro h
    calc
      iteratedDeriv 3 (uSeq 1 x) t + a * iteratedDeriv 2 (uSeq 1 x) t -
          b * Laplacian.laplacian (fun y ↦ deriv (uSeq 1 y) t) x -
          c * Laplacian.laplacian (fun y ↦ uSeq 1 y t) x +
          ∫ s in Set.Ioi 0, g s *
            Laplacian.laplacian (fun y ↦ deriv (uSeq 1 y) (t - s)) x
        = a * (1 / a * iteratedDeriv 3 (uSeq 1 x) t + iteratedDeriv 2 (uSeq 1 x) t -
            b / a * Laplacian.laplacian (fun y ↦ deriv (uSeq 1 y) t) x -
            c / a * Laplacian.laplacian (fun y ↦ uSeq 1 y t) x +
            1 / a * ∫ s in Set.Ioi 0, g s *
              Laplacian.laplacian (fun y ↦ deriv (uSeq 1 y) (t - s)) x) := by
          field_simp
      _ = 0 := by rw [h, mul_zero]

/-- Equation `(ix)` of Section 7 follows from energy balance `\eqref{BASE}` and the order-`1`
memory-relaxed law `\eqref{ordernmem}` (`n = 1`, `ω_1 = 0`, `κ_2 = 0`, `ω_2 ∈ [0, 1)`), via
`\eqref{tipoII}` and integration by parts (`G(s) = (1 - ω_2) κ_1 ∫_s^∞ g_2(y) dy = g(s) / a`). -/
theorem tenEq_ix_mgtMemTypeII_of_heatLawOrderMemOn_one {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {I J : Set ℝ}
    (hΩ : IsOpen Ω) (hI : IsOpen I) (hJ : IsOpen J)
    {a b c : ℝ} {g g' : ℝ → ℝ}
    (ha : a ≠ 0) (hc : c ≠ 0) (hM : 0 < ∫ r in Set.Ioi 0, g' r)
    (hg'_ker : IsUnnormalizedMemoryKernel g')
    (hg_repr : ∀ s ∈ Set.Ioi (0 : ℝ), g s = ∫ y in Set.Ioi s, g' y)
    {uSeq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    {q : EuclideanSpace ℝ (Fin N) → ℝ → EuclideanSpace ℝ (Fin N)}
    (hu0 : ContDiffOn ℝ 2 (Function.uncurry (uSeq 0)) (Ω ×ˢ I))
    (hu1 : ContDiffOn ℝ 4 (Function.uncurry (uSeq 1)) (Ω ×ˢ I))
    (hq : ContDiffOn ℝ 2 (Function.uncurry q) (Ω ×ˢ I))
    (hu_mem : ∀ t ∈ I ∩ J, ∀ s ∈ Set.Ioi (0 : ℝ),
      ContDiffOn ℝ 2 (fun z ↦ uSeq 1 z (t - s)) Ω)
    (hmeas_mem : ∀ x ∈ Ω, ∀ t ∈ I ∩ J, ∀ᶠ y in 𝓝 x, AEStronglyMeasurable
      (fun s ↦ ((∫ r in Set.Ioi 0, g' r)⁻¹ * g' s) • gradient (fun z ↦ uSeq 1 z (t - s)) y)
      (volume.restrict (Set.Ioi 0)))
    (hint_mem : ∀ x ∈ Ω, ∀ t ∈ I ∩ J, IntegrableOn
      (fun s ↦ ((∫ r in Set.Ioi 0, g' r)⁻¹ * g' s) • gradient (fun z ↦ uSeq 1 z (t - s)) x)
      (Set.Ioi 0))
    (hmeas'_mem : ∀ x ∈ Ω, ∀ t ∈ I ∩ J, AEStronglyMeasurable
      (fun s ↦ ((∫ r in Set.Ioi 0, g' r)⁻¹ * g' s) •
        fderiv ℝ (gradient (fun z ↦ uSeq 1 z (t - s))) x)
      (volume.restrict (Set.Ioi 0)))
    (hbound_mem : ∀ t ∈ I ∩ J, ∃ bound : ℝ → ℝ, IntegrableOn bound (Set.Ioi 0) ∧
      ∀ᵐ s ∂(volume.restrict (Set.Ioi 0)), ∀ y ∈ Ω,
        ‖((∫ r in Set.Ioi 0, g' r)⁻¹ * g' s) •
          fderiv ℝ (gradient (fun z ↦ uSeq 1 z (t - s))) y‖ ≤ bound s)
    (hderiv_ibp : ∀ x ∈ Ω, ∀ t ∈ I ∩ J, ∀ s ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (fun r ↦ Laplacian.laplacian (fun y ↦ uSeq 1 y (t - r)) x)
        (-Laplacian.laplacian (fun y ↦ deriv (uSeq 1 y) (t - s)) x) s)
    (hcont0_ibp : ∀ x ∈ Ω, ∀ t ∈ I ∩ J,
      ContinuousWithinAt (fun r ↦ Laplacian.laplacian (fun y ↦ uSeq 1 y (t - r)) x)
        (Set.Ici 0) 0)
    (hint1_ibp : ∀ x ∈ Ω, ∀ t ∈ I ∩ J,
      IntegrableOn (fun s ↦ ((∫ r in Set.Ioi 0, g' r)⁻¹ * g' s) *
        Laplacian.laplacian (fun y ↦ uSeq 1 y (t - s)) x) (Set.Ioi 0))
    (hint2_ibp : ∀ x ∈ Ω, ∀ t ∈ I ∩ J,
      IntegrableOn (fun s ↦ (∫ y in Set.Ioi s, (∫ r in Set.Ioi 0, g' r)⁻¹ * g' y) *
        Laplacian.laplacian (fun y ↦ deriv (uSeq 1 y) (t - s)) x) (Set.Ioi 0))
    (htend_ibp : ∀ x ∈ Ω, ∀ t ∈ I ∩ J,
      Tendsto (fun s ↦ (∫ y in Set.Ioi s, (∫ r in Set.Ioi 0, g' r)⁻¹ * g' y) *
        Laplacian.laplacian (fun y ↦ uSeq 1 y (t - s)) x) atTop (𝓝 0))
    (hbal : EnergyBalanceOn Ω I (uSeq 0) q)
    (hchain : IsThermalChainOn Ω J uSeq)
    (hlaw : HeatLawOrderMemOn Ω I
      (fun j ↦ if j = 1 then 1 / a else 0)
      (fun j ↦ if j = 2 then 1 - (∫ r in Set.Ioi 0, g' r) / c else 0)
      (fun m ↦ if m = 0 then b / a - c / a ^ 2 else if m = 1 then c / a else 0)
      (fun j s ↦ if j = 2 then (∫ r in Set.Ioi 0, g' r)⁻¹ * g' s else 0)
      uSeq q 1) :
    MGTMemTypeIICanonicalEqOn Ω (I ∩ J) a b c g (uSeq 1) := by
  have hg2 : IsMemoryKernel (fun s ↦ (∫ r in Set.Ioi 0, g' r)⁻¹ * g' s) :=
    isMemoryKernel_normalize_unnormalized hg'_ker hM
  have hb2 : betaCoeff
      (fun j ↦ if j = 1 then 1 / a else 0)
      (fun j ↦ if j = 2 then 1 - (∫ r in Set.Ioi 0, g' r) / c else 0)
      (fun m ↦ if m = 0 then b / a - c / a ^ 2 else if m = 1 then c / a else 0)
      1 2 = 0 := by
    rw [betaCoeff_one_two]
    simp
  have hmem := mgtMemTypeIIStandardEqOn_of_heatLawOrderMemOn_one hΩ hI hJ hb2 (by simp)
    hu0 hu1 hq hu_mem
    (fun x hx t ht ↦ by simp only [↓reduceIte]; exact hmeas_mem x hx t ht)
    (fun x hx t ht ↦ by simp only [↓reduceIte]; exact hint_mem x hx t ht)
    (fun x hx t ht ↦ by simp only [↓reduceIte]; exact hmeas'_mem x hx t ht)
    (fun t ht ↦ by simp only [↓reduceIte]; exact hbound_mem t ht)
    hbal hchain hlaw
  have hibp := (mgtMemTypeIIStandardEqOn_iff_integrated (gSeq := fun j s ↦
      if j = 2 then (∫ r in Set.Ioi 0, g' r)⁻¹ * g' s else 0)
    (by simpa using hg2) hderiv_ibp hcont0_ibp
    (fun x hx t ht ↦ by simp only [↓reduceIte]; exact hint1_ibp x hx t ht)
    (fun x hx t ht ↦ by simp only [↓reduceIte]; exact hint2_ibp x hx t ht)
    (fun x hx t ht ↦ by simp only [↓reduceIte]; exact htend_ibp x hx t ht)).mp hmem
  exact (mgtMemTypeIICanonicalEqOn_iff_mgtMemTypeIIIntegratedEqOn ha hc hM.ne' hg_repr).mpr hibp

/-! ### Equation (x): A fourth-order equation of MGT type -/

/-- Equation `(x)` of Section 7: the fourth-order evolution equation of MGT type
`∂_{tttt} v + a ∂_{ttt} v + b ∂_{tt} v - c Δ ∂_{tt} v - d Δ ∂_t v - e Δ v = 0` on `Ω ×ˢ I`. -/
def FourthOrderMGTEqOn {N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin N))) (I : Set ℝ)
    (a b c d e : ℝ) (v : EuclideanSpace ℝ (Fin N) → ℝ → ℝ) : Prop :=
  ∀ x ∈ Ω, ∀ t ∈ I,
    iteratedDeriv 4 (v x) t + a * iteratedDeriv 3 (v x) t + b * iteratedDeriv 2 (v x) t -
      c * Laplacian.laplacian (fun y ↦ iteratedDeriv 2 (v y) t) x -
      d * Laplacian.laplacian (fun y ↦ deriv (v y) t) x -
      e * Laplacian.laplacian (fun y ↦ v y t) x = 0

/-- Pointwise characterization of `FourthOrderMGTEqOn`. -/
@[simp, grind =]
theorem fourthOrderMGTEqOn_iff {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} {I : Set ℝ}
    {a b c d e : ℝ} {v : EuclideanSpace ℝ (Fin N) → ℝ → ℝ} :
    FourthOrderMGTEqOn Ω I a b c d e v ↔
      ∀ x ∈ Ω, ∀ t ∈ I,
        iteratedDeriv 4 (v x) t + a * iteratedDeriv 3 (v x) t + b * iteratedDeriv 2 (v x) t -
          c * Laplacian.laplacian (fun y ↦ iteratedDeriv 2 (v y) t) x -
          d * Laplacian.laplacian (fun y ↦ deriv (v y) t) x -
          e * Laplacian.laplacian (fun y ↦ v y t) x = 0 :=
  Iff.rfl

/-- Whenever `α_2^2 ≠ 0`, `EvolutionOrderTwoHyperbolicMGTOn Ω I ε ω κ uSeq` (`n = 2`, `κ_2 = 0`,
`β_2^4 = 0`) is equivalent to `FourthOrderMGTEqOn` in `uSeq 1` with coefficients
`(α_2^1 / α_2^2, 1 / α_2^2, β_2^3 / α_2^2, β_2^2 / α_2^2, β_2^1 / α_2^2)`. -/
theorem fourthOrderMGTEqOn_iff_evolutionOrderTwoHyperbolicMGTOn {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {I : Set ℝ}
    {ε ω κ : ℕ → ℝ} (hα2 : alphaCoeff ε 2 2 ≠ 0)
    {uSeq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ → ℝ} :
    EvolutionOrderTwoHyperbolicMGTOn Ω I ε ω κ uSeq ↔
      FourthOrderMGTEqOn Ω I
        (alphaCoeff ε 2 1 / alphaCoeff ε 2 2)
        (1 / alphaCoeff ε 2 2)
        (betaCoeff ε ω κ 2 3 / alphaCoeff ε 2 2)
        (betaCoeff ε ω κ 2 2 / alphaCoeff ε 2 2)
        (betaCoeff ε ω κ 2 1 / alphaCoeff ε 2 2)
        (uSeq 1) := by
  set A2 : ℝ := alphaCoeff ε 2 2
  rw [evolutionOrderTwoHyperbolicMGTOn_iff, fourthOrderMGTEqOn_iff]
  refine forall₂_congr fun x _ ↦ forall₂_congr fun t _ ↦ ?_
  constructor
  · intro h
    calc
      iteratedDeriv 4 (uSeq 1 x) t +
          alphaCoeff ε 2 1 / A2 * iteratedDeriv 3 (uSeq 1 x) t +
          1 / A2 * iteratedDeriv 2 (uSeq 1 x) t -
          betaCoeff ε ω κ 2 3 / A2 *
            Laplacian.laplacian (fun y ↦ iteratedDeriv 2 (uSeq 1 y) t) x -
          betaCoeff ε ω κ 2 2 / A2 *
            Laplacian.laplacian (fun y ↦ deriv (uSeq 1 y) t) x -
          betaCoeff ε ω κ 2 1 / A2 *
            Laplacian.laplacian (fun y ↦ uSeq 1 y t) x
        = A2⁻¹ * (A2 * iteratedDeriv 4 (uSeq 1 x) t +
            alphaCoeff ε 2 1 * iteratedDeriv 3 (uSeq 1 x) t +
            iteratedDeriv 2 (uSeq 1 x) t -
            betaCoeff ε ω κ 2 3 *
              Laplacian.laplacian (fun y ↦ iteratedDeriv 2 (uSeq 1 y) t) x -
            betaCoeff ε ω κ 2 2 *
              Laplacian.laplacian (fun y ↦ deriv (uSeq 1 y) t) x -
            betaCoeff ε ω κ 2 1 *
              Laplacian.laplacian (fun y ↦ uSeq 1 y t) x) := by
          field_simp
      _ = 0 := by rw [h, mul_zero]
  · intro h
    calc
      A2 * iteratedDeriv 4 (uSeq 1 x) t +
          alphaCoeff ε 2 1 * iteratedDeriv 3 (uSeq 1 x) t +
          iteratedDeriv 2 (uSeq 1 x) t -
          betaCoeff ε ω κ 2 3 *
            Laplacian.laplacian (fun y ↦ iteratedDeriv 2 (uSeq 1 y) t) x -
          betaCoeff ε ω κ 2 2 *
            Laplacian.laplacian (fun y ↦ deriv (uSeq 1 y) t) x -
          betaCoeff ε ω κ 2 1 *
            Laplacian.laplacian (fun y ↦ uSeq 1 y t) x
        = A2 * (iteratedDeriv 4 (uSeq 1 x) t +
            alphaCoeff ε 2 1 / A2 * iteratedDeriv 3 (uSeq 1 x) t +
            1 / A2 * iteratedDeriv 2 (uSeq 1 x) t -
            betaCoeff ε ω κ 2 3 / A2 *
              Laplacian.laplacian (fun y ↦ iteratedDeriv 2 (uSeq 1 y) t) x -
            betaCoeff ε ω κ 2 2 / A2 *
              Laplacian.laplacian (fun y ↦ deriv (uSeq 1 y) t) x -
            betaCoeff ε ω κ 2 1 / A2 *
              Laplacian.laplacian (fun y ↦ uSeq 1 y t) x) := by
          field_simp
      _ = 0 := by rw [h, mul_zero]

/-- Equation `(x)` of Section 7 follows from energy balance `\eqref{BASE}` and the order-`2`
constitutive law `\eqref{ordern}` (`κ_2 = 0`, `β_2^4 = 0`, `α_2^2 ≠ 0`) via `\eqref{nmeno}`. -/
theorem tenEq_x_fourthOrderMGT_of_heatLawOrderOn_two {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {I J : Set ℝ}
    (hΩ : IsOpen Ω) (hI : IsOpen I) (hJ : IsOpen J)
    {ε ω κ : ℕ → ℝ} (hκ2 : κ 2 = 0)
    (hb4 : betaCoeff ε ω κ 2 4 = 0) (hα2 : alphaCoeff ε 2 2 ≠ 0)
    {uSeq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    {q : EuclideanSpace ℝ (Fin N) → ℝ → EuclideanSpace ℝ (Fin N)}
    (hu0 : ContDiffOn ℝ 3 (Function.uncurry (uSeq 0)) (Ω ×ˢ I))
    (hu1 : ContDiffOn ℝ 5 (Function.uncurry (uSeq 1)) (Ω ×ˢ I))
    (hq : ContDiffOn ℝ 3 (Function.uncurry q) (Ω ×ˢ I))
    (hbal : EnergyBalanceOn Ω I (uSeq 0) q)
    (hchain : IsThermalChainOn Ω J uSeq)
    (hlaw : HeatLawOrderOn Ω I ε ω κ uSeq q 2) :
    FourthOrderMGTEqOn Ω (I ∩ J)
      (alphaCoeff ε 2 1 / alphaCoeff ε 2 2)
      (1 / alphaCoeff ε 2 2)
      (betaCoeff ε ω κ 2 3 / alphaCoeff ε 2 2)
      (betaCoeff ε ω κ 2 2 / alphaCoeff ε 2 2)
      (betaCoeff ε ω κ 2 1 / alphaCoeff ε 2 2)
      (uSeq 1) :=
  (fourthOrderMGTEqOn_iff_evolutionOrderTwoHyperbolicMGTOn hα2).mp
    ((evolutionOrderPredEqOn_two_of_beta_four_eq_zero hb4).mp
      (heatLawOrderOn_nmeno hΩ hI hJ (n := 2) (by omega) hκ2 hu0 hu1 hq hbal hchain hlaw))

end Section7TenEquations

/-! ### Joint non-degenerate Fourier-mode witness for all ten equations `(i)`–`(x)` -/

section Witness

private lemma isUnnormalizedMemoryKernel_scaled_exp2 {w : ℝ} (hw : 0 < w) :
    IsUnnormalizedMemoryKernel (fun s ↦ w * Real.exp (-2 * s)) := by
  have hint_exp : IntegrableOn (fun s ↦ Real.exp ((-2 : ℝ) * s)) (Set.Ioi 0) :=
    integrableOn_exp_mul_Ioi (by norm_num) 0
  refine isUnnormalizedMemoryKernel_iff.mpr ⟨?_, ?_, ?_, ?_⟩
  · intro s _
    exact mul_nonneg hw.le (Real.exp_pos _).le
  · refine ⟨w, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    have hlexp : Real.exp (-2 * s) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      linarith [show 0 ≤ s from hs]
    exact mul_le_of_le_one_right hw.le hlexp
  · let L : ℝ →ₗ[ℝ] ℝ := (-2 : ℝ) • LinearMap.id
    have hconv : ConvexOn ℝ Set.univ (fun s : ℝ ↦ Real.exp (-2 * s)) := by
      have hc := convexOn_exp.comp_linearMap L
      rw [Set.preimage_univ] at hc
      refine hc.congr fun s _ ↦ ?_
      simp [L]
    exact (hconv.smul hw.le).subset (Set.subset_univ _) (convex_Ici 0)
  · exact hint_exp.const_mul w

private lemma integral_Ioi_scaled_exp2 (w : ℝ) :
    (∫ s in Set.Ioi 0, w * Real.exp (-2 * s)) = w / 2 := by
  rw [integral_const_mul, integral_exp_mul_Ioi (by norm_num) 0]
  simp only [mul_zero, Real.exp_zero]
  ring

private lemma integral_Ioi_scaled_exp2_laplacian {N : ℕ} (hN : 0 < N) (w : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (t : ℝ) :
    (∫ s in Set.Ioi 0, (w * Real.exp (-2 * s)) *
        Laplacian.laplacian (fun y ↦ witnessThermalChain hN 0 y (t - s)) x) =
      w * Laplacian.laplacian (fun y ↦ witnessThermalChain hN 0 y t) x := by
  have hfun :
      (fun s ↦ (w * Real.exp (-2 * s)) *
          Laplacian.laplacian (fun y ↦ witnessThermalChain hN 0 y (t - s)) x) =
        fun s ↦ Real.exp ((-1 : ℝ) * s) *
          (w * Laplacian.laplacian (fun y ↦ witnessThermalChain hN 0 y t) x) := by
    ext s
    rw [laplacian_witnessThermalChain_eq hN 0 x (t - s),
      laplacian_witnessThermalChain_eq hN 0 x t, witnessThermalChain_apply,
      witnessThermalChain_apply]
    have hexp : Real.exp (-2 * s) * Real.exp (-(t - s)) =
        Real.exp ((-1 : ℝ) * s) * Real.exp (-t) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    calc
      (w * Real.exp (-2 * s)) * (-((-1 : ℝ) ^ 0 * Real.exp (-(t - s)) *
            Real.cos (x ⟨0, hN⟩)))
          = w * (Real.exp (-2 * s) * Real.exp (-(t - s))) *
              (-((-1 : ℝ) ^ 0 * Real.cos (x ⟨0, hN⟩))) := by ring
      _ = w * (Real.exp ((-1 : ℝ) * s) * Real.exp (-t)) *
            (-((-1 : ℝ) ^ 0 * Real.cos (x ⟨0, hN⟩))) := by rw [hexp]
      _ = Real.exp ((-1 : ℝ) * s) *
            (w * -((-1 : ℝ) ^ 0 * Real.exp (-t) * Real.cos (x ⟨0, hN⟩))) := by ring
  rw [hfun, integral_mul_const, integral_exp_mul_Ioi (by norm_num) 0]
  simp only [mul_zero, Real.exp_zero]
  ring

private lemma integral_Ioi_scaled_exp2_laplacian_deriv {N : ℕ} (hN : 0 < N) (w : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (t : ℝ) :
    (∫ s in Set.Ioi 0, (w * Real.exp (-2 * s)) *
        Laplacian.laplacian (fun y ↦ deriv (witnessThermalChain hN 0 y) (t - s)) x) =
      -w * Laplacian.laplacian (fun y ↦ witnessThermalChain hN 0 y t) x := by
  have hfun :
      (fun s ↦ (w * Real.exp (-2 * s)) *
          Laplacian.laplacian (fun y ↦ deriv (witnessThermalChain hN 0 y) (t - s)) x) =
        fun s ↦ -(w * Real.exp (-2 * s)) *
          Laplacian.laplacian (fun y ↦ witnessThermalChain hN 0 y (t - s)) x := by
    ext s
    have hslice : (fun y ↦ deriv (witnessThermalChain hN 0 y) (t - s)) =
        fun y ↦ (-1 : ℝ) * witnessThermalChain hN 0 y (t - s) := by
      ext y
      rw [← iteratedDeriv_one]
      simpa using iteratedDeriv_witnessThermalChain hN 0 1 y (t - s)
    rw [hslice, laplacian_const_smul]
    ring
  rw [hfun]
  have hneg :
      (fun s ↦ -(w * Real.exp (-2 * s)) *
          Laplacian.laplacian (fun y ↦ witnessThermalChain hN 0 y (t - s)) x) =
        fun s ↦ -((w * Real.exp (-2 * s)) *
          Laplacian.laplacian (fun y ↦ witnessThermalChain hN 0 y (t - s)) x) := by
    ext s
    ring
  rw [hneg, integral_neg, integral_Ioi_scaled_exp2_laplacian hN w x t]
  ring

/-- **Non-degenerate joint Fourier-mode witness for all ten evolution equations `(i)`–`(x)` of
Section 7**: on `v = witnessThermalChain hN 0` (`0 < N`), with strictly positive constants
`a, b, c, d, e > 0` and strictly positive bounded convex summable kernels `g(s) = w e^{-2s}`
(`w > 0`), all ten equations `(i)`–`(x)` hold simultaneously on `Set.univ ×ˢ Set.univ`, and
`Δv(0, 0) ≠ 0`. -/
theorem witness_tenEquations {N : ℕ} (hN : 0 < N) :
    let v : EuclideanSpace ℝ (Fin N) → ℝ → ℝ := witnessThermalChain hN 0
    let g1 : ℝ → ℝ := fun s ↦ 1 * Real.exp (-2 * s)
    let gHalf : ℝ → ℝ := fun s ↦ (1 / 2) * Real.exp (-2 * s)
    IsUnnormalizedMemoryKernel g1 ∧
    IsUnnormalizedMemoryKernel gHalf ∧
    (0 < ∫ s in Set.Ioi 0, g1 s) ∧
    (0 < ∫ s in Set.Ioi 0, gHalf s) ∧
    HeatEqFourierOn Set.univ Set.univ 1 v ∧
    GurtinPipkinEqOn Set.univ Set.univ g1 v ∧
    ColemanGurtinEqOn Set.univ Set.univ (1 / 2) gHalf v ∧
    WeaklyDampedWaveEqCanonicalOn Set.univ Set.univ 2 1 v ∧
    StronglyDampedWaveEqGNOn Set.univ Set.univ 2 1 v ∧
    MGTCanonicalEqOn Set.univ Set.univ 2 2 1 v ∧
    RegularizedMGTEqOn Set.univ Set.univ 1 1 2 1 v ∧
    MGTMemTypeIEqOn Set.univ Set.univ 3 2 1 g1 v ∧
    MGTMemTypeIICanonicalEqOn Set.univ Set.univ 2 3 1 g1 v ∧
    FourthOrderMGTEqOn Set.univ Set.univ 3 1 2 2 1 v ∧
    Laplacian.laplacian (fun y ↦ v y 0) 0 ≠ 0 := by
  intro v g1 gHalf
  have hv_dt : ∀ (k : ℕ) (x : EuclideanSpace ℝ (Fin N)) (t : ℝ),
      iteratedDeriv k (v x) t = (-1 : ℝ) ^ k * v x t := fun k x t ↦
    iteratedDeriv_witnessThermalChain hN 0 k x t
  have hv_d1 : ∀ (x : EuclideanSpace ℝ (Fin N)) (t : ℝ),
      deriv (v x) t = -v x t := by
    intro x t
    rw [← iteratedDeriv_one, hv_dt 1 x t]
    ring
  have hv_lap : ∀ (x : EuclideanSpace ℝ (Fin N)) (t : ℝ),
      Laplacian.laplacian (fun y ↦ v y t) x = -v x t := fun x t ↦
    laplacian_witnessThermalChain_eq hN 0 x t
  have hv_lap_d1 : ∀ (x : EuclideanSpace ℝ (Fin N)) (t : ℝ),
      Laplacian.laplacian (fun y ↦ deriv (v y) t) x = v x t := by
    intro x t
    have hfun : (fun y ↦ deriv (v y) t) = fun y ↦ (-1 : ℝ) * v y t := by
      ext y
      rw [hv_d1 y t]
      ring
    rw [hfun, laplacian_const_smul, hv_lap x t]
    ring
  have hv_lap_d2 : ∀ (x : EuclideanSpace ℝ (Fin N)) (t : ℝ),
      Laplacian.laplacian (fun y ↦ iteratedDeriv 2 (v y) t) x = -v x t := by
    intro x t
    have hfun : (fun y ↦ iteratedDeriv 2 (v y) t) = fun y ↦ (1 : ℝ) * v y t := by
      ext y
      rw [hv_dt 2 y t]
      ring
    rw [hfun, laplacian_const_smul, hv_lap x t]
    ring
  have heq_i : HeatEqFourierOn Set.univ Set.univ 1 v := by
    rw [heatEqFourierOn_iff]
    intro x _ t _
    rw [hv_d1 x t, hv_lap x t]
    ring
  have heq_ii : GurtinPipkinEqOn Set.univ Set.univ g1 v := by
    intro x _ t _
    rw [hv_d1 x t, integral_Ioi_scaled_exp2_laplacian hN 1 x t, hv_lap x t]
    ring
  have heq_iii : ColemanGurtinEqOn Set.univ Set.univ (1 / 2) gHalf v := by
    intro x _ t _
    rw [hv_d1 x t, integral_Ioi_scaled_exp2_laplacian hN (1 / 2) x t, hv_lap x t]
    ring
  have heq_iv : WeaklyDampedWaveEqCanonicalOn Set.univ Set.univ 2 1 v := by
    intro x _ t _
    rw [hv_dt 2 x t, hv_d1 x t, hv_lap x t]
    norm_num
    ring
  have heq_v : StronglyDampedWaveEqGNOn Set.univ Set.univ 2 1 v := by
    rw [stronglyDampedWaveEqGNOn_iff]
    intro x _ t _
    rw [hv_dt 2 x t, hv_lap_d1 x t, hv_lap x t]
    norm_num
    ring
  have heq_vi : MGTCanonicalEqOn Set.univ Set.univ 2 2 1 v := by
    rw [mgtCanonicalEqOn_iff]
    intro x _ t _
    rw [hv_dt 3 x t, hv_dt 2 x t, hv_lap_d1 x t, hv_lap x t]
    norm_num
  have heq_vii : RegularizedMGTEqOn Set.univ Set.univ 1 1 2 1 v := by
    intro x _ t _
    rw [hv_dt 3 x t, hv_dt 2 x t, hv_lap_d2 x t, hv_lap_d1 x t, hv_lap x t]
    norm_num
    ring
  have heq_viii : MGTMemTypeIEqOn Set.univ Set.univ 3 2 1 g1 v := by
    intro x _ t _
    rw [hv_dt 3 x t, hv_dt 2 x t, hv_lap_d1 x t, hv_lap x t,
      integral_Ioi_scaled_exp2_laplacian hN 1 x t, hv_lap x t]
    norm_num
    ring
  have heq_ix : MGTMemTypeIICanonicalEqOn Set.univ Set.univ 2 3 1 g1 v := by
    intro x _ t _
    rw [hv_dt 3 x t, hv_dt 2 x t, hv_lap_d1 x t, hv_lap x t,
      integral_Ioi_scaled_exp2_laplacian_deriv hN 1 x t, hv_lap x t]
    norm_num
    ring
  have heq_x : FourthOrderMGTEqOn Set.univ Set.univ 3 1 2 2 1 v := by
    intro x _ t _
    rw [hv_dt 4 x t, hv_dt 3 x t, hv_dt 2 x t, hv_lap_d2 x t, hv_lap_d1 x t, hv_lap x t]
    norm_num
    ring
  refine ⟨isUnnormalizedMemoryKernel_scaled_exp2 zero_lt_one,
    isUnnormalizedMemoryKernel_scaled_exp2 (by norm_num),
    ?_, ?_, heq_i, heq_ii, heq_iii, heq_iv, heq_v, heq_vi, heq_vii, heq_viii, heq_ix, heq_x,
    laplacian_witnessThermalChain_zero_ne_zero hN⟩
  · rw [integral_Ioi_scaled_exp2]
    norm_num
  · rw [integral_Ioi_scaled_exp2]
    norm_num

end Witness

end HeatConduction

end Papers.arxiv_2207_01428

end
