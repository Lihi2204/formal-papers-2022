module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elizabeth Foster, Timothy McNamara,
   Amritanshu Pandey, Larry Pileggi, "Actionable Three-Phase Infeasibility Optimization with
   Varying Slack Sources", arXiv:2212.03024, https://arxiv.org/abs/2212.03024. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_03024.PowerFlow

import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Operational Voltage Bounds, Bounded Power Flow, and Tx-Stepping Homotopy

Per-bus, per-phase operational voltage magnitude bounds, voltage-bounded AC power-flow solutions,
and Tx-stepping synthetic parallel admittance homotopy for unbalanced three-phase distribution
networks (`arXiv:2212.03024`), proved under standard Lean axioms.

This module develops:
- Operational bus-phase voltage magnitude bounds (`VoltageBounds`, `uniformVoltageBounds`,
  `SatisfiesVoltageBounds`), equivalence with uniform complex-phasor bounds
  (`satisfiesVoltageBounds_uniform_iff_isVoltageBounded`), complex norm characterizations
  (`satisfiesVoltageBounds_iff_norm`), monotonicity (`SatisfiesVoltageBounds.mono`), nonvanishing
  voltage consequences (`SatisfiesVoltageBounds.isNonvanishingVoltage`), domain nonemptiness
  (`exists_satisfiesVoltageBounds`), and the PV-bus voltage setpoint equation when lower and upper
  bounds coincide (`voltageMagSq_eq_of_vLower_eq_vUpper`).
- Closedness, boundedness, and compactness of the voltage-bounded Euclidean state set
  (`isClosed_voltageBoundedEuclideanSet`, `isBounded_voltageBoundedEuclideanSet`,
  `isCompact_voltageBoundedEuclideanSet`).
- Voltage-bounded steady-state AC power-flow solutions (`IsBoundedPowerFlowSolution`) and their
  reduction under strictly positive lower voltage limits
  (`isBoundedPowerFlowSolution_iff_of_vLower_pos`).
- Per-bus, per-phase operational shunt susceptance rating bounds (`SusceptanceBounds`,
  `uniformSusceptanceBounds`, `SatisfiesSusceptanceBounds`, `satisfiesSusceptanceBounds_bLower`,
  `exists_satisfiesSusceptanceBounds`).
- Synthetic parallel admittance homotopy (`txSteppedNetwork`) for Tx-stepping continuation,
  including boundary identities at `t = 0` and `t = 1`, parameter additivity, and affine
  decompositions of linear and full KCL nodal mismatches.

## Main declarations

- `Papers.arxiv_2212_03024.VoltageBounds`,
  `Papers.arxiv_2212_03024.uniformVoltageBounds`,
  `Papers.arxiv_2212_03024.SatisfiesVoltageBounds`,
  `Papers.arxiv_2212_03024.satisfiesVoltageBounds_uniform_iff_isVoltageBounded`,
  `Papers.arxiv_2212_03024.voltageMagSq_eq_of_vLower_eq_vUpper`
- `Papers.arxiv_2212_03024.isClosed_voltageBoundedEuclideanSet`,
  `Papers.arxiv_2212_03024.isBounded_voltageBoundedEuclideanSet`,
  `Papers.arxiv_2212_03024.isCompact_voltageBoundedEuclideanSet`
- `Papers.arxiv_2212_03024.IsBoundedPowerFlowSolution`,
  `Papers.arxiv_2212_03024.isBoundedPowerFlowSolution_iff_of_vLower_pos`
- `Papers.arxiv_2212_03024.SusceptanceBounds`,
  `Papers.arxiv_2212_03024.uniformSusceptanceBounds`,
  `Papers.arxiv_2212_03024.SatisfiesSusceptanceBounds`,
  `Papers.arxiv_2212_03024.satisfiesSusceptanceBounds_bLower`,
  `Papers.arxiv_2212_03024.exists_satisfiesSusceptanceBounds`
- `Papers.arxiv_2212_03024.txSteppedNetwork`,
  `Papers.arxiv_2212_03024.kclMismatchRe_txSteppedNetwork`,
  `Papers.arxiv_2212_03024.kclMismatchIm_txSteppedNetwork`

## Source correspondence

Corresponds to `conference_101719.tex` (`arXiv:2212.03024`):
- Section II-B: Tx-stepping synthetic parallel admittance homotopy
  (`txSteppedNetwork`, `txSteppedNetwork_zero`, `txSteppedNetwork_one`,
  `linCurrentRe_txSteppedNetwork`, `linCurrentIm_txSteppedNetwork`,
  `kclMismatchRe_txSteppedNetwork`, `kclMismatchIm_txSteppedNetwork`).
- Section III: operational shunt susceptance rating bounds
  (`SusceptanceBounds`, `uniformSusceptanceBounds`, `SatisfiesSusceptanceBounds`,
  `satisfiesSusceptanceBounds_bLower`, `exists_satisfiesSusceptanceBounds`).
- Section III-A: PV-bus voltage setpoint equation (`voltageMagSq_eq_of_vLower_eq_vUpper`).
- Section III-F: operational squared voltage magnitude bounds
  (`VoltageBounds`, `uniformVoltageBounds`, `SatisfiesVoltageBounds`,
  `satisfiesVoltageBounds_uniform_iff_isVoltageBounded`, `exists_satisfiesVoltageBounds`,
  `isCompact_voltageBoundedEuclideanSet`, `IsBoundedPowerFlowSolution`).

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix
open PaperLib

namespace Papers.arxiv_2212_03024

/-! ### Operational voltage magnitude bounds and Euclidean compactness -/

/-- Per-bus, per-phase operational voltage magnitude bounds across `n` buses. Note that the
source paper's notation writes overlined `V` for the constant lower voltage magnitude bound
(such as `0.9` p.u.) and underlined `V` for the constant upper voltage magnitude bound (such as
`1.1` p.u.); here `vLower` and `vUpper` name the lower and upper bounds unambiguously. -/
@[ext]
structure VoltageBounds (n : ℕ) where
  /-- Lower voltage magnitude bound at each bus and phase. -/
  vLower : Fin n → Phase → ℝ
  /-- Upper voltage magnitude bound at each bus and phase. -/
  vUpper : Fin n → Phase → ℝ

/-- Uniform voltage magnitude bounds `vMin` and `vMax` shared across all `n` buses and all three
phases. -/
def uniformVoltageBounds (n : ℕ) (vMin vMax : ℝ) : VoltageBounds n :=
  ⟨fun _ _ ↦ vMin, fun _ _ ↦ vMax⟩

/-- Explicit unfolding of `uniformVoltageBounds`. -/
lemma uniformVoltageBounds_def (n : ℕ) (vMin vMax : ℝ) :
    uniformVoltageBounds n vMin vMax = ⟨fun _ _ ↦ vMin, fun _ _ ↦ vMax⟩ := rfl

/-- Lower bound entry of `uniformVoltageBounds`. -/
@[simp]
lemma uniformVoltageBounds_vLower (n : ℕ) (vMin vMax : ℝ) (m : Fin n) (φ : Phase) :
    (uniformVoltageBounds n vMin vMax).vLower m φ = vMin := rfl

/-- Upper bound entry of `uniformVoltageBounds`. -/
@[simp]
lemma uniformVoltageBounds_vUpper (n : ℕ) (vMin vMax : ℝ) (m : Fin n) (φ : Phase) :
    (uniformVoltageBounds n vMin vMax).vUpper m φ = vMax := rfl

/-- Operational voltage magnitude constraint requiring
`(bounds.vLower m φ)^2 ≤ voltageMagSq V m φ ≤ (bounds.vUpper m φ)^2` at every bus `m` and
phase `φ`. -/
def SatisfiesVoltageBounds {n : ℕ} (bounds : VoltageBounds n) (V : RectangularVoltage n) : Prop :=
  ∀ (m : Fin n) (φ : Phase),
    (bounds.vLower m φ) ^ 2 ≤ voltageMagSq V m φ ∧
      voltageMagSq V m φ ≤ (bounds.vUpper m φ) ^ 2

/-- Explicit unfolding of `SatisfiesVoltageBounds`. -/
lemma satisfiesVoltageBounds_def {n : ℕ} (bounds : VoltageBounds n) (V : RectangularVoltage n) :
    SatisfiesVoltageBounds bounds V =
      ∀ (m : Fin n) (φ : Phase),
        (bounds.vLower m φ) ^ 2 ≤ voltageMagSq V m φ ∧
          voltageMagSq V m φ ≤ (bounds.vUpper m φ) ^ 2 := rfl

/-- Pointwise characterization of `SatisfiesVoltageBounds`. -/
@[simp, grind =]
lemma satisfiesVoltageBounds_iff {n : ℕ} (bounds : VoltageBounds n) (V : RectangularVoltage n) :
    SatisfiesVoltageBounds bounds V ↔
      ∀ (m : Fin n) (φ : Phase),
        (bounds.vLower m φ) ^ 2 ≤ voltageMagSq V m φ ∧
          voltageMagSq V m φ ≤ (bounds.vUpper m φ) ^ 2 := Iff.rfl

/-- `SatisfiesVoltageBounds` under `uniformVoltageBounds n vMin vMax` is equivalent to per-bus
`Optimization.ThreePhasePowerFlow.IsVoltageBounded vMin vMax (V.toComplex m)`. -/
theorem satisfiesVoltageBounds_uniform_iff_isVoltageBounded {n : ℕ} (vMin vMax : ℝ)
    (V : RectangularVoltage n) :
    SatisfiesVoltageBounds (uniformVoltageBounds n vMin vMax) V ↔
      ∀ m : Fin n, Optimization.ThreePhasePowerFlow.IsVoltageBounded vMin vMax (V.toComplex m) := by
  rw [satisfiesVoltageBounds_iff]
  refine forall_congr' fun m ↦ ?_
  rw [Optimization.ThreePhasePowerFlow.isVoltageBounded_iff]
  refine forall_congr' fun φ ↦ ?_
  simp [voltageMagSq_def]

/-- For nonnegative `vLower` and `vUpper`, `SatisfiesVoltageBounds bounds V` is equivalent to
complex phasor norm bounds `bounds.vLower m φ ≤ ‖V.toComplex m φ‖ ≤ bounds.vUpper m φ`. -/
theorem satisfiesVoltageBounds_iff_norm {n : ℕ} {bounds : VoltageBounds n}
    (hLower : ∀ m φ, 0 ≤ bounds.vLower m φ) (hUpper : ∀ m φ, 0 ≤ bounds.vUpper m φ)
    (V : RectangularVoltage n) :
    SatisfiesVoltageBounds bounds V ↔
      ∀ (m : Fin n) (φ : Phase),
        bounds.vLower m φ ≤ ‖V.toComplex m φ‖ ∧ ‖V.toComplex m φ‖ ≤ bounds.vUpper m φ := by
  rw [satisfiesVoltageBounds_iff]
  refine forall_congr' fun m ↦ forall_congr' fun φ ↦ ?_
  rw [voltageMagSq_eq_sq_norm_toComplex,
    sq_le_sq₀ (hLower m φ) (norm_nonneg _),
    sq_le_sq₀ (norm_nonneg _) (hUpper m φ)]

/-- Monotonicity of `SatisfiesVoltageBounds` under relaxing nonnegative lower and upper voltage
limits. -/
theorem SatisfiesVoltageBounds.mono {n : ℕ} {b₁ b₂ : VoltageBounds n} {V : RectangularVoltage n}
    (hV : SatisfiesVoltageBounds b₁ V)
    (hLower0 : ∀ m φ, 0 ≤ b₂.vLower m φ) (hLower : ∀ m φ, b₂.vLower m φ ≤ b₁.vLower m φ)
    (hUpper0 : ∀ m φ, 0 ≤ b₁.vUpper m φ) (hUpper : ∀ m φ, b₁.vUpper m φ ≤ b₂.vUpper m φ) :
    SatisfiesVoltageBounds b₂ V := by
  intro m φ
  obtain ⟨hlo, hhi⟩ := hV m φ
  have hlo' : (b₂.vLower m φ) ^ 2 ≤ (b₁.vLower m φ) ^ 2 :=
    (sq_le_sq₀ (hLower0 m φ) (le_trans (hLower0 m φ) (hLower m φ))).mpr (hLower m φ)
  have hhi' : (b₁.vUpper m φ) ^ 2 ≤ (b₂.vUpper m φ) ^ 2 :=
    (sq_le_sq₀ (hUpper0 m φ) (le_trans (hUpper0 m φ) (hUpper m φ))).mpr (hUpper m φ)
  exact ⟨le_trans hlo' hlo, le_trans hhi hhi'⟩

/-- Strictly positive lower voltage bounds force any voltage-bounded profile `V` to satisfy
`IsNonvanishingVoltage V`. -/
theorem SatisfiesVoltageBounds.isNonvanishingVoltage {n : ℕ} {bounds : VoltageBounds n}
    {V : RectangularVoltage n} (hV : SatisfiesVoltageBounds bounds V)
    (hLower : ∀ m φ, 0 < bounds.vLower m φ) :
    IsNonvanishingVoltage V := by
  intro m φ
  exact lt_of_lt_of_le (sq_pos_of_pos (hLower m φ)) (hV m φ).1

/-- Nonzero lower voltage bounds force any voltage-bounded profile `V` to satisfy
`IsNonvanishingVoltage V`. -/
theorem SatisfiesVoltageBounds.isNonvanishingVoltage_of_ne_zero {n : ℕ} {bounds : VoltageBounds n}
    {V : RectangularVoltage n} (hV : SatisfiesVoltageBounds bounds V)
    (hLower : ∀ m φ, bounds.vLower m φ ≠ 0) :
    IsNonvanishingVoltage V := by
  intro m φ
  exact lt_of_lt_of_le (sq_pos_of_ne_zero (hLower m φ)) (hV m φ).1

/-- Whenever `0 ≤ bounds.vLower m φ ≤ bounds.vUpper m φ` everywhere, the purely real voltage
profile `⟨bounds.vLower, 0⟩` satisfies `SatisfiesVoltageBounds bounds`. -/
theorem satisfiesVoltageBounds_mk_vLower_zero {n : ℕ} {bounds : VoltageBounds n}
    (hBounds : ∀ m φ, 0 ≤ bounds.vLower m φ ∧ bounds.vLower m φ ≤ bounds.vUpper m φ) :
    SatisfiesVoltageBounds bounds ⟨bounds.vLower, 0⟩ := by
  intro m φ
  obtain ⟨h0, hle⟩ := hBounds m φ
  simp only [voltageMagSq_def, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, add_zero]
  exact ⟨le_rfl, (sq_le_sq₀ h0 (le_trans h0 hle)).mpr hle⟩

/-- Nonemptiness of the voltage-bounded domain whenever `0 ≤ vLower ≤ vUpper` at every bus and
phase. -/
theorem exists_satisfiesVoltageBounds {n : ℕ} {bounds : VoltageBounds n}
    (hBounds : ∀ m φ, 0 ≤ bounds.vLower m φ ∧ bounds.vLower m φ ≤ bounds.vUpper m φ) :
    ∃ V : RectangularVoltage n, SatisfiesVoltageBounds bounds V :=
  ⟨⟨bounds.vLower, 0⟩, satisfiesVoltageBounds_mk_vLower_zero hBounds⟩

/-- When `bounds.vLower m φ = vSet` and `bounds.vUpper m φ = vSet`, any voltage-bounded profile
`V` satisfies the PV-bus squared voltage magnitude setpoint equation
`voltageMagSq V m φ = vSet ^ 2`. -/
theorem voltageMagSq_eq_of_vLower_eq_vUpper {n : ℕ} {bounds : VoltageBounds n}
    {V : RectangularVoltage n} (hV : SatisfiesVoltageBounds bounds V)
    {m : Fin n} {φ : Phase} {vSet : ℝ}
    (hLower : bounds.vLower m φ = vSet) (hUpper : bounds.vUpper m φ = vSet) :
    voltageMagSq V m φ = vSet ^ 2 := by
  obtain ⟨hlo, hhi⟩ := hV m φ
  rw [hLower] at hlo
  rw [hUpper] at hhi
  exact le_antisymm hhi hlo

/-- The Euclidean subset of rectangular voltage vectors satisfying `SatisfiesVoltageBounds bounds`
is closed. -/
theorem isClosed_voltageBoundedEuclideanSet {n : ℕ} (bounds : VoltageBounds n) :
    IsClosed {x : EuclideanSpace ℝ ((Fin n × Phase) × Fin 2) |
      SatisfiesVoltageBounds bounds ((RectangularVoltage.equivEuclidean n).symm x)} := by
  have hset :
      {x : EuclideanSpace ℝ ((Fin n × Phase) × Fin 2) |
        SatisfiesVoltageBounds bounds ((RectangularVoltage.equivEuclidean n).symm x)} =
        ⋂ m : Fin n, ⋂ φ : Phase,
          {x | (bounds.vLower m φ) ^ 2 ≤
              (x ((m, φ), 0)) ^ 2 + (x ((m, φ), 1)) ^ 2 ∧
            (x ((m, φ), 0)) ^ 2 + (x ((m, φ), 1)) ^ 2 ≤
              (bounds.vUpper m φ) ^ 2} := by
    ext x
    simp [SatisfiesVoltageBounds, voltageMagSq_def]
  rw [hset]
  refine isClosed_iInter fun m ↦ isClosed_iInter fun φ ↦ ?_
  have hcont : Continuous fun x : EuclideanSpace ℝ ((Fin n × Phase) × Fin 2) ↦
      (x ((m, φ), 0)) ^ 2 + (x ((m, φ), 1)) ^ 2 :=
    ((EuclideanSpace.proj (𝕜 := ℝ) ((m, φ), 0)).continuous.pow 2).add
      ((EuclideanSpace.proj (𝕜 := ℝ) ((m, φ), 1)).continuous.pow 2)
  exact (isClosed_le continuous_const hcont).inter (isClosed_le hcont continuous_const)

/-- The Euclidean subset of rectangular voltage vectors satisfying `SatisfiesVoltageBounds bounds`
is bounded in norm. -/
theorem isBounded_voltageBoundedEuclideanSet {n : ℕ} (bounds : VoltageBounds n) :
    Bornology.IsBounded {x : EuclideanSpace ℝ ((Fin n × Phase) × Fin 2) |
      SatisfiesVoltageBounds bounds ((RectangularVoltage.equivEuclidean n).symm x)} := by
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨√(∑ m : Fin n, ∑ φ : Phase, (bounds.vUpper m φ) ^ 2), fun x hx ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have hxEq : x = RectangularVoltage.equivEuclidean n
      ((RectangularVoltage.equivEuclidean n).symm x) :=
    ((RectangularVoltage.equivEuclidean n).apply_symm_apply x).symm
  have hsq : ‖x‖ ^ 2 ≤ ∑ m : Fin n, ∑ φ : Phase, (bounds.vUpper m φ) ^ 2 := by
    rw [hxEq, norm_sq_equivEuclidean]
    exact Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum fun φ _ ↦ (hx m φ).2
  rw [← Real.sqrt_sq (norm_nonneg x)]
  exact Real.sqrt_le_sqrt hsq

/-- The Euclidean subset of rectangular voltage vectors satisfying `SatisfiesVoltageBounds bounds`
is compact. -/
theorem isCompact_voltageBoundedEuclideanSet {n : ℕ} (bounds : VoltageBounds n) :
    IsCompact {x : EuclideanSpace ℝ ((Fin n × Phase) × Fin 2) |
      SatisfiesVoltageBounds bounds ((RectangularVoltage.equivEuclidean n).symm x)} :=
  Metric.isCompact_of_isClosed_isBounded
    (isClosed_voltageBoundedEuclideanSet bounds)
    (isBounded_voltageBoundedEuclideanSet bounds)

/-- Actionable AC power-flow solution satisfying both operational voltage magnitude bounds and the
nonlinear three-phase KCL equations. -/
def IsBoundedPowerFlowSolution {n : ℕ} (net : ThreePhaseNetwork n) (bounds : VoltageBounds n)
    (V : RectangularVoltage n) : Prop :=
  SatisfiesVoltageBounds bounds V ∧ IsPowerFlowSolution net V

/-- Explicit unfolding of `IsBoundedPowerFlowSolution`. -/
lemma isBoundedPowerFlowSolution_def {n : ℕ} (net : ThreePhaseNetwork n)
    (bounds : VoltageBounds n) (V : RectangularVoltage n) :
    IsBoundedPowerFlowSolution net bounds V =
      (SatisfiesVoltageBounds bounds V ∧ IsPowerFlowSolution net V) := rfl

/-- Conjunction characterization of `IsBoundedPowerFlowSolution`. -/
@[simp, grind =]
lemma isBoundedPowerFlowSolution_iff {n : ℕ} (net : ThreePhaseNetwork n)
    (bounds : VoltageBounds n) (V : RectangularVoltage n) :
    IsBoundedPowerFlowSolution net bounds V ↔
      SatisfiesVoltageBounds bounds V ∧ IsPowerFlowSolution net V := Iff.rfl

/-- Under strictly positive lower voltage bounds `0 < bounds.vLower m φ`,
`IsBoundedPowerFlowSolution net bounds V` drops the redundant `IsNonvanishingVoltage V` condition
and reduces to `SatisfiesVoltageBounds bounds V` together with vanishing KCL mismatches. -/
theorem isBoundedPowerFlowSolution_iff_of_vLower_pos {n : ℕ} (net : ThreePhaseNetwork n)
    {bounds : VoltageBounds n} (hLower : ∀ m φ, 0 < bounds.vLower m φ)
    (V : RectangularVoltage n) :
    IsBoundedPowerFlowSolution net bounds V ↔
      SatisfiesVoltageBounds bounds V ∧
        ∀ (m : Fin n) (φ : Phase),
          kclMismatchRe net V m φ = 0 ∧ kclMismatchIm net V m φ = 0 := by
  rw [isBoundedPowerFlowSolution_iff, isPowerFlowSolution_iff]
  exact ⟨fun ⟨hb, _, hkcl⟩ ↦ ⟨hb, hkcl⟩,
    fun ⟨hb, hkcl⟩ ↦ ⟨hb, hb.isNonvanishingVoltage hLower, hkcl⟩⟩

/-! ### Operational shunt susceptance rating bounds -/

/-- Per-bus, per-phase operational shunt susceptance rating bounds across `n` buses, modeling
lower and upper rating limits on slack susceptance resources (such as switched shunt capacitors)
at each bus and phase. -/
@[ext]
structure SusceptanceBounds (n : ℕ) where
  /-- Lower shunt susceptance rating bound at each bus and phase. -/
  bLower : Fin n → Phase → ℝ
  /-- Upper shunt susceptance rating bound at each bus and phase. -/
  bUpper : Fin n → Phase → ℝ

/-- Uniform shunt susceptance rating bounds `bMin` and `bMax` shared across all `n` buses and all
three phases. -/
def uniformSusceptanceBounds (n : ℕ) (bMin bMax : ℝ) : SusceptanceBounds n :=
  ⟨fun _ _ ↦ bMin, fun _ _ ↦ bMax⟩

/-- Explicit unfolding of `uniformSusceptanceBounds`. -/
lemma uniformSusceptanceBounds_def (n : ℕ) (bMin bMax : ℝ) :
    uniformSusceptanceBounds n bMin bMax = ⟨fun _ _ ↦ bMin, fun _ _ ↦ bMax⟩ := rfl

/-- Lower bound entry of `uniformSusceptanceBounds`. -/
@[simp]
lemma uniformSusceptanceBounds_bLower (n : ℕ) (bMin bMax : ℝ) (m : Fin n) (φ : Phase) :
    (uniformSusceptanceBounds n bMin bMax).bLower m φ = bMin := rfl

/-- Upper bound entry of `uniformSusceptanceBounds`. -/
@[simp]
lemma uniformSusceptanceBounds_bUpper (n : ℕ) (bMin bMax : ℝ) (m : Fin n) (φ : Phase) :
    (uniformSusceptanceBounds n bMin bMax).bUpper m φ = bMax := rfl

/-- Operational shunt susceptance rating constraint requiring
`sb.bLower m φ ≤ bSlack m φ ≤ sb.bUpper m φ` at every bus `m` and phase `φ`. -/
def SatisfiesSusceptanceBounds {n : ℕ} (sb : SusceptanceBounds n)
    (bSlack : Fin n → Phase → ℝ) : Prop :=
  ∀ (m : Fin n) (φ : Phase), sb.bLower m φ ≤ bSlack m φ ∧ bSlack m φ ≤ sb.bUpper m φ

/-- Explicit unfolding of `SatisfiesSusceptanceBounds`. -/
lemma satisfiesSusceptanceBounds_def {n : ℕ} (sb : SusceptanceBounds n)
    (bSlack : Fin n → Phase → ℝ) :
    SatisfiesSusceptanceBounds sb bSlack =
      ∀ (m : Fin n) (φ : Phase), sb.bLower m φ ≤ bSlack m φ ∧ bSlack m φ ≤ sb.bUpper m φ := rfl

/-- Pointwise characterization of `SatisfiesSusceptanceBounds`. -/
@[simp, grind =]
lemma satisfiesSusceptanceBounds_iff {n : ℕ} (sb : SusceptanceBounds n)
    (bSlack : Fin n → Phase → ℝ) :
    SatisfiesSusceptanceBounds sb bSlack ↔
      ∀ (m : Fin n) (φ : Phase), sb.bLower m φ ≤ bSlack m φ ∧ bSlack m φ ≤ sb.bUpper m φ :=
  Iff.rfl

/-- Whenever `sb.bLower m φ ≤ sb.bUpper m φ` everywhere, the lower rating profile `sb.bLower`
satisfies `SatisfiesSusceptanceBounds sb`. -/
theorem satisfiesSusceptanceBounds_bLower {n : ℕ} {sb : SusceptanceBounds n}
    (hBounds : ∀ m φ, sb.bLower m φ ≤ sb.bUpper m φ) :
    SatisfiesSusceptanceBounds sb sb.bLower :=
  fun m φ ↦ ⟨le_rfl, hBounds m φ⟩

/-- Nonemptiness of the susceptance-bounded slack domain whenever `bLower ≤ bUpper` at every bus
and phase. -/
theorem exists_satisfiesSusceptanceBounds {n : ℕ} {sb : SusceptanceBounds n}
    (hBounds : ∀ m φ, sb.bLower m φ ≤ sb.bUpper m φ) :
    ∃ bSlack : Fin n → Phase → ℝ, SatisfiesSusceptanceBounds sb bSlack :=
  ⟨sb.bLower, satisfiesSusceptanceBounds_bLower hBounds⟩

/-! ### Tx-stepping synthetic parallel admittance homotopy -/

/-- Tx-stepped three-phase network obtained by adding `t`-scaled synthetic conductance `G_syn` and
susceptance `B_syn` in parallel with `net.G` and `net.B` while keeping `net.P` and `net.Q` fixed. -/
def txSteppedNetwork {n : ℕ} (net : ThreePhaseNetwork n)
    (G_syn B_syn : Matrix (Fin n × Phase) (Fin n × Phase) ℝ) (t : ℝ) : ThreePhaseNetwork n :=
  ⟨net.G + t • G_syn, net.B + t • B_syn, net.P, net.Q⟩

/-- Explicit unfolding of `txSteppedNetwork`. -/
lemma txSteppedNetwork_def {n : ℕ} (net : ThreePhaseNetwork n)
    (G_syn B_syn : Matrix (Fin n × Phase) (Fin n × Phase) ℝ) (t : ℝ) :
    txSteppedNetwork net G_syn B_syn t =
      ⟨net.G + t • G_syn, net.B + t • B_syn, net.P, net.Q⟩ := rfl

/-- At homotopy parameter `t = 0`, all synthetic parallel admittances are removed and
`txSteppedNetwork` recovers the original network `net`. -/
@[simp]
theorem txSteppedNetwork_zero {n : ℕ} (net : ThreePhaseNetwork n)
    (G_syn B_syn : Matrix (Fin n × Phase) (Fin n × Phase) ℝ) :
    txSteppedNetwork net G_syn B_syn 0 = net := by
  ext <;> simp [txSteppedNetwork_def]

/-- At homotopy parameter `t = 1`, `txSteppedNetwork` equals the fully relaxed network with
`G + G_syn` and `B + B_syn`. -/
@[simp]
theorem txSteppedNetwork_one {n : ℕ} (net : ThreePhaseNetwork n)
    (G_syn B_syn : Matrix (Fin n × Phase) (Fin n × Phase) ℝ) :
    txSteppedNetwork net G_syn B_syn 1 = ⟨net.G + G_syn, net.B + B_syn, net.P, net.Q⟩ := by
  ext <;> simp [txSteppedNetwork_def]

/-- Composition of two Tx-stepping perturbations along `(G_syn, B_syn)` adds their homotopy
parameters. -/
theorem txSteppedNetwork_add {n : ℕ} (net : ThreePhaseNetwork n)
    (G_syn B_syn : Matrix (Fin n × Phase) (Fin n × Phase) ℝ) (s t : ℝ) :
    txSteppedNetwork (txSteppedNetwork net G_syn B_syn s) G_syn B_syn t =
      txSteppedNetwork net G_syn B_syn (s + t) := by
  ext <;> simp [txSteppedNetwork_def, add_smul, add_assoc]

/-- Affine decomposition of `linCurrentRe` along the Tx-stepping homotopy `txSteppedNetwork`. -/
theorem linCurrentRe_txSteppedNetwork {n : ℕ} (net : ThreePhaseNetwork n)
    (G_syn B_syn : Matrix (Fin n × Phase) (Fin n × Phase) ℝ) (t : ℝ)
    (V : RectangularVoltage n) (m : Fin n) (φ : Phase) :
    linCurrentRe (txSteppedNetwork net G_syn B_syn t) V m φ =
      linCurrentRe net V m φ +
        t * ((G_syn *ᵥ Function.uncurry V.re) (m, φ) -
          (B_syn *ᵥ Function.uncurry V.im) (m, φ)) := by
  simp only [linCurrentRe_def, txSteppedNetwork_def, Matrix.add_mulVec, Matrix.smul_mulVec,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Affine decomposition of `linCurrentIm` along the Tx-stepping homotopy `txSteppedNetwork`. -/
theorem linCurrentIm_txSteppedNetwork {n : ℕ} (net : ThreePhaseNetwork n)
    (G_syn B_syn : Matrix (Fin n × Phase) (Fin n × Phase) ℝ) (t : ℝ)
    (V : RectangularVoltage n) (m : Fin n) (φ : Phase) :
    linCurrentIm (txSteppedNetwork net G_syn B_syn t) V m φ =
      linCurrentIm net V m φ +
        t * ((B_syn *ᵥ Function.uncurry V.re) (m, φ) +
          (G_syn *ᵥ Function.uncurry V.im) (m, φ)) := by
  simp only [linCurrentIm_def, txSteppedNetwork_def, Matrix.add_mulVec, Matrix.smul_mulVec,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Affine decomposition of the full real KCL nodal mismatch `kclMismatchRe` along the Tx-stepping
homotopy `txSteppedNetwork`. -/
theorem kclMismatchRe_txSteppedNetwork {n : ℕ} (net : ThreePhaseNetwork n)
    (G_syn B_syn : Matrix (Fin n × Phase) (Fin n × Phase) ℝ) (t : ℝ)
    (V : RectangularVoltage n) (m : Fin n) (φ : Phase) :
    kclMismatchRe (txSteppedNetwork net G_syn B_syn t) V m φ =
      kclMismatchRe net V m φ +
        t * ((G_syn *ᵥ Function.uncurry V.re) (m, φ) -
          (B_syn *ᵥ Function.uncurry V.im) (m, φ)) := by
  rw [kclMismatchRe_def, linCurrentRe_txSteppedNetwork, kclMismatchRe_def]
  simp only [txSteppedNetwork_def]
  ring

/-- Affine decomposition of the full imaginary KCL nodal mismatch `kclMismatchIm` along the
Tx-stepping homotopy `txSteppedNetwork`. -/
theorem kclMismatchIm_txSteppedNetwork {n : ℕ} (net : ThreePhaseNetwork n)
    (G_syn B_syn : Matrix (Fin n × Phase) (Fin n × Phase) ℝ) (t : ℝ)
    (V : RectangularVoltage n) (m : Fin n) (φ : Phase) :
    kclMismatchIm (txSteppedNetwork net G_syn B_syn t) V m φ =
      kclMismatchIm net V m φ +
        t * ((B_syn *ᵥ Function.uncurry V.re) (m, φ) +
          (G_syn *ᵥ Function.uncurry V.im) (m, φ)) := by
  rw [kclMismatchIm_def, linCurrentIm_txSteppedNetwork, kclMismatchIm_def]
  simp only [txSteppedNetwork_def]
  ring

end Papers.arxiv_2212_03024
