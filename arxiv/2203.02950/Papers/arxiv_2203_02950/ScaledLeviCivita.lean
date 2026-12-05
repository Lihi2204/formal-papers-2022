module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tere M-Seara, Mercè Ollé, Óscar Rodríguez,
   Jaume Soler, "Generalised analytical results on $n$-ejection-collision orbits in the RTBP.
   Analysis of bifurcations", arXiv:2203.02950, https://arxiv.org/abs/2203.02950, DOI:
   https://doi.org/10.1007/s00332-022-09873-y. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_02950.UnperturbedFlow
public import Papers.arxiv_2203_02950.TorqueIdentity

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Scaled Synodic Levi-Civita Vector Fields, Solution Predicates, and Dihedral Symmetries

Formalizes the scaled synodic Levi-Civita vector fields and solution predicates for the restricted
three-body problem (RTBP) and Hill's lunar problem, their modified-angular-momentum torque
derivatives, and their dihedral reflection-reversal and Levi-Civita deck symmetries under standard
Lean axioms.

## Main declarations

- Scaled fields, ejection data, and solution predicates: `scaledRTBPField`, `scaledHillField`,
  `scaledEjectionInit`, `IsScaledRTBPSolutionOn`, `IsScaledHillSolutionOn`,
  `isScaledRTBPSolutionOn_of_hasDerivAt`, `isScaledRTBPSolutionOn_of_norm_sq_le_four`,
  `isScaledHillSolutionOn_of_hasDerivAt`,
  `IsScaledRTBPSolutionOn.hasDerivWithinAt_modifiedAngularMomentum`,
  `IsScaledHillSolutionOn.hasDerivWithinAt_modifiedAngularMomentum`.
- Dihedral reflection-reversal and deck symmetries: `scaledReflX`, `scaledReflY`, `scaledSwap`,
  `scaledReflX_scaledEjectionInit`, `scaledReflY_scaledEjectionInit`,
  `scaledSwap_scaledEjectionInit`, `neg_scaledSwap_scaledEjectionInit`,
  `IsScaledRTBPSolutionOn.neg`, `IsScaledHillSolutionOn.neg`,
  `IsScaledRTBPSolutionOn.scaledReflX_time_rev`, `IsScaledRTBPSolutionOn.scaledReflX_time_rev_Icc`,
  `IsScaledRTBPSolutionOn.scaledReflY_time_rev`, `IsScaledRTBPSolutionOn.scaledReflY_time_rev_Icc`,
  `IsScaledHillSolutionOn.scaledReflX_time_rev`, `IsScaledHillSolutionOn.scaledReflX_time_rev_Icc`,
  `IsScaledHillSolutionOn.scaledReflY_time_rev`, `IsScaledHillSolutionOn.scaledReflY_time_rev_Icc`,
  `IsScaledHillSolutionOn.scaledSwap_time_rev`, `IsScaledHillSolutionOn.scaledSwap_time_rev_Icc`.

## Source correspondence

From `main.tex` (`arXiv:2203.02950v1`):
- Equations `\eqref{simetriaNewLC1}`–`\eqref{simetriaNewLC2}` (`main.tex:548–553`) and
  `\eqref{eq:simetriesHillLC}` (`main.tex:406–412`): dihedral reflection-reversal and deck
  symmetries `scaledReflX`, `scaledReflY`, `scaledSwap`, `IsScaledRTBPSolutionOn.neg`,
  `IsScaledRTBPSolutionOn.scaledReflX_time_rev`, `IsScaledRTBPSolutionOn.scaledReflY_time_rev`,
  `IsScaledHillSolutionOn.scaledSwap_time_rev`.
- Section 7 (`main.tex:1132–1201`), `\eqref{eqtbs}`–`\eqref{eq:F01}`, `\eqref{ic}`:
  `scaledRTBPField`, `scaledEjectionInit`, `IsScaledRTBPSolutionOn`.
- Section 8 (`main.tex:1715–1727`): `scaledHillField`, `IsScaledHillSolutionOn`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2203_02950

open Filter Set Topology

noncomputable section

/-! ### 1. Scaled RTBP and Hill vector fields, ejection initial states, and solution predicates -/

/-- Full scaled synodic Levi-Civita RTBP vector field $\bm{\mathcal{F}}_0 + \mu\bm{\mathcal{F}}_1$.
-/
@[expose] def scaledRTBPField (μ : ℝ) (n : ℕ) (ξ : ℝ) (z : Fin 4 → ℝ) : Fin 4 → ℝ :=
  unpertF0 n ξ z + μ • scaledF1 μ n ξ (z 0) (z 1)

theorem scaledRTBPField_def (μ : ℝ) (n : ℕ) (ξ : ℝ) (z : Fin 4 → ℝ) :
    scaledRTBPField μ n ξ z = unpertF0 n ξ z + μ • scaledF1 μ n ξ (z 0) (z 1) := rfl
@[simp, grind =] theorem scaledRTBPField_apply_zero (μ : ℝ) (n : ℕ) (ξ : ℝ) (z : Fin 4 → ℝ) :
    scaledRTBPField μ n ξ z 0 = z 2 := by simp [scaledRTBPField]
@[simp, grind =] theorem scaledRTBPField_apply_one (μ : ℝ) (n : ℕ) (ξ : ℝ) (z : Fin 4 → ℝ) :
    scaledRTBPField μ n ξ z 1 = z 3 := by simp [scaledRTBPField]

/-- Decomposition of component `2` of `scaledRTBPField` keeping `scaledF1` unexpanded. -/
theorem scaledRTBPField_two_eq (μ : ℝ) (n : ℕ) (ξ : ℝ) (z : Fin 4 → ℝ) :
    scaledRTBPField μ n ξ z 2 =
      -(n : ℝ) ^ 2 * z 0 + 8 * (z 0 ^ 2 + z 1 ^ 2) * z 3 * ξ ^ 3 +
        12 * (z 0 ^ 2 + z 1 ^ 2) ^ 2 * z 0 * ξ ^ 6 + μ * scaledF1 μ n ξ (z 0) (z 1) 2 := by
  rw [scaledRTBPField_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul, unpertF0_apply_two]

/-- Decomposition of component `3` of `scaledRTBPField` keeping `scaledF1` unexpanded. -/
theorem scaledRTBPField_three_eq (μ : ℝ) (n : ℕ) (ξ : ℝ) (z : Fin 4 → ℝ) :
    scaledRTBPField μ n ξ z 3 =
      -(n : ℝ) ^ 2 * z 1 - 8 * (z 0 ^ 2 + z 1 ^ 2) * z 2 * ξ ^ 3 +
        12 * (z 0 ^ 2 + z 1 ^ 2) ^ 2 * z 1 * ξ ^ 6 + μ * scaledF1 μ n ξ (z 0) (z 1) 3 := by
  rw [scaledRTBPField_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul, unpertF0_apply_three]

@[simp, grind =] theorem scaledRTBPField_apply_two (μ : ℝ) (n : ℕ) (ξ : ℝ) (z : Fin 4 → ℝ) :
    scaledRTBPField μ n ξ z 2 =
      -(n : ℝ) ^ 2 * z 0 + 8 * (z 0 ^ 2 + z 1 ^ 2) * z 3 * ξ ^ 3 +
        12 * (z 0 ^ 2 + z 1 ^ 2) ^ 2 * z 0 * ξ ^ 6 +
        μ * (2 * ((n : ℝ) ^ (4 / 3 : ℝ) / (1 - μ) ^ (2 / 3 : ℝ) *
            ((scaledR2 μ n ξ (z 0) (z 1))⁻¹ - 1) * ξ ^ 2 -
          4 * (z 0 ^ 2 + z 1 ^ 2) ^ 2 / (scaledR2 μ n ξ (z 0) (z 1)) ^ 3 * ξ ^ 6 -
          2 * (n : ℝ) ^ (2 / 3 : ℝ) * (z 0 ^ 2 + z 1 ^ 2) /
            ((1 - μ) ^ (1 / 3 : ℝ) * (scaledR2 μ n ξ (z 0) (z 1)) ^ 3) * ξ ^ 4 +
          4 * (n : ℝ) ^ (2 / 3 : ℝ) * z 0 ^ 2 / (1 - μ) ^ (1 / 3 : ℝ) * ξ ^ 4) * z 0) := by
  rw [scaledRTBPField_two_eq, scaledF1_apply_two]

@[simp, grind =] theorem scaledRTBPField_apply_three (μ : ℝ) (n : ℕ) (ξ : ℝ) (z : Fin 4 → ℝ) :
    scaledRTBPField μ n ξ z 3 =
      -(n : ℝ) ^ 2 * z 1 - 8 * (z 0 ^ 2 + z 1 ^ 2) * z 2 * ξ ^ 3 +
        12 * (z 0 ^ 2 + z 1 ^ 2) ^ 2 * z 1 * ξ ^ 6 +
        μ * (2 * ((n : ℝ) ^ (4 / 3 : ℝ) / (1 - μ) ^ (2 / 3 : ℝ) *
            ((scaledR2 μ n ξ (z 0) (z 1))⁻¹ - 1) * ξ ^ 2 -
          4 * (z 0 ^ 2 + z 1 ^ 2) ^ 2 / (scaledR2 μ n ξ (z 0) (z 1)) ^ 3 * ξ ^ 6 +
          2 * (n : ℝ) ^ (2 / 3 : ℝ) * (z 0 ^ 2 + z 1 ^ 2) /
            ((1 - μ) ^ (1 / 3 : ℝ) * (scaledR2 μ n ξ (z 0) (z 1)) ^ 3) * ξ ^ 4 -
          4 * (n : ℝ) ^ (2 / 3 : ℝ) * z 1 ^ 2 / (1 - μ) ^ (1 / 3 : ℝ) * ξ ^ 4) * z 1) := by
  rw [scaledRTBPField_three_eq, scaledF1_apply_three]

/-- Scaled synodic Levi-Civita Hill vector field
$\bm{\mathcal{F}}_0 + \bm{\mathcal{F}}_1^{\mathrm{lead}}$. -/
@[expose] def scaledHillField (n : ℕ) (ξ : ℝ) (z : Fin 4 → ℝ) : Fin 4 → ℝ :=
  unpertF0 n ξ z + leadF1 ξ (z 0) (z 1)

theorem scaledHillField_def (n : ℕ) (ξ : ℝ) (z : Fin 4 → ℝ) :
    scaledHillField n ξ z = unpertF0 n ξ z + leadF1 ξ (z 0) (z 1) := rfl
@[simp, grind =] theorem scaledHillField_apply_zero (n : ℕ) (ξ : ℝ) (z : Fin 4 → ℝ) :
    scaledHillField n ξ z 0 = z 2 := by simp [scaledHillField]
@[simp, grind =] theorem scaledHillField_apply_one (n : ℕ) (ξ : ℝ) (z : Fin 4 → ℝ) :
    scaledHillField n ξ z 1 = z 3 := by simp [scaledHillField]

/-- Decomposition of component `2` of `scaledHillField` keeping `leadF1` unexpanded. -/
theorem scaledHillField_two_eq (n : ℕ) (ξ : ℝ) (z : Fin 4 → ℝ) :
    scaledHillField n ξ z 2 =
      -(n : ℝ) ^ 2 * z 0 + 8 * (z 0 ^ 2 + z 1 ^ 2) * z 3 * ξ ^ 3 +
        12 * (z 0 ^ 2 + z 1 ^ 2) ^ 2 * z 0 * ξ ^ 6 + leadF1 ξ (z 0) (z 1) 2 := by
  rw [scaledHillField_def, Pi.add_apply, unpertF0_apply_two]

/-- Decomposition of component `3` of `scaledHillField` keeping `leadF1` unexpanded. -/
theorem scaledHillField_three_eq (n : ℕ) (ξ : ℝ) (z : Fin 4 → ℝ) :
    scaledHillField n ξ z 3 =
      -(n : ℝ) ^ 2 * z 1 - 8 * (z 0 ^ 2 + z 1 ^ 2) * z 2 * ξ ^ 3 +
        12 * (z 0 ^ 2 + z 1 ^ 2) ^ 2 * z 1 * ξ ^ 6 + leadF1 ξ (z 0) (z 1) 3 := by
  rw [scaledHillField_def, Pi.add_apply, unpertF0_apply_three]

@[simp, grind =] theorem scaledHillField_apply_two (n : ℕ) (ξ : ℝ) (z : Fin 4 → ℝ) :
    scaledHillField n ξ z 2 =
      -(n : ℝ) ^ 2 * z 0 + 8 * (z 0 ^ 2 + z 1 ^ 2) * z 3 * ξ ^ 3 +
        12 * (z 0 ^ 2 + z 1 ^ 2) ^ 2 * z 0 * ξ ^ 6 +
        24 * (z 0 ^ 4 - 2 * z 0 ^ 2 * z 1 ^ 2 - z 1 ^ 4) * z 0 * ξ ^ 6 := by
  rw [scaledHillField_two_eq, leadF1_apply_two]

@[simp, grind =] theorem scaledHillField_apply_three (n : ℕ) (ξ : ℝ) (z : Fin 4 → ℝ) :
    scaledHillField n ξ z 3 =
      -(n : ℝ) ^ 2 * z 1 - 8 * (z 0 ^ 2 + z 1 ^ 2) * z 2 * ξ ^ 3 +
        12 * (z 0 ^ 2 + z 1 ^ 2) ^ 2 * z 1 * ξ ^ 6 +
        24 * (z 1 ^ 4 - 2 * z 0 ^ 2 * z 1 ^ 2 - z 0 ^ 4) * z 1 * ξ ^ 6 := by
  rw [scaledHillField_three_eq, leadF1_apply_three]

/-- Scaled ejection initial condition $(0, 0, n \cos\theta_0, n \sin\theta_0)$. -/
@[expose] def scaledEjectionInit (n : ℕ) (θ₀ : ℝ) : Fin 4 → ℝ :=
  ![0, 0, (n : ℝ) * Real.cos θ₀, (n : ℝ) * Real.sin θ₀]

theorem scaledEjectionInit_def (n : ℕ) (θ₀ : ℝ) :
    scaledEjectionInit n θ₀ = ![0, 0, (n : ℝ) * Real.cos θ₀, (n : ℝ) * Real.sin θ₀] := rfl
@[simp, grind =] theorem scaledEjectionInit_apply_zero (n : ℕ) (θ₀ : ℝ) :
    scaledEjectionInit n θ₀ 0 = 0 := rfl
@[simp, grind =] theorem scaledEjectionInit_apply_one (n : ℕ) (θ₀ : ℝ) :
    scaledEjectionInit n θ₀ 1 = 0 := rfl
@[simp, grind =] theorem scaledEjectionInit_apply_two (n : ℕ) (θ₀ : ℝ) :
    scaledEjectionInit n θ₀ 2 = (n : ℝ) * Real.cos θ₀ := rfl
@[simp, grind =] theorem scaledEjectionInit_apply_three (n : ℕ) (θ₀ : ℝ) :
    scaledEjectionInit n θ₀ 3 = (n : ℝ) * Real.sin θ₀ := rfl

/-- Half-turn angle shift $\theta_0 \mapsto \theta_0 + \pi$ negates `scaledEjectionInit`. -/
theorem scaledEjectionInit_add_pi (n : ℕ) (θ₀ : ℝ) :
    scaledEjectionInit n (θ₀ + Real.pi) = -scaledEjectionInit n θ₀ := by
  ext i; fin_cases i <;> simp [scaledEjectionInit, Real.cos_add_pi, Real.sin_add_pi]

/-- Compatibility of `unpertEjection` at `T = 0` with `scaledEjectionInit`. -/
theorem unpertEjection_zero_eq_scaledEjectionInit (n : ℕ) (ξ θ₀ : ℝ) :
    unpertEjection n ξ θ₀ 0 = scaledEjectionInit n θ₀ := by
  rw [unpertEjection_zero_time, scaledEjectionInit_def]

/-- Solution predicate for the scaled synodic Levi-Civita RTBP system on $S \subseteq \mathbb{R}$,
avoiding secondary collision $r_2 = 0$. -/
@[expose] def IsScaledRTBPSolutionOn (μ : ℝ) (n : ℕ) (ξ : ℝ) (S : Set ℝ)
    (U : ℝ → (Fin 4 → ℝ)) : Prop :=
  (∀ T ∈ S, scaledR2 μ n ξ (U T 0) (U T 1) ≠ 0) ∧
    (∀ T ∈ S, HasDerivWithinAt U (scaledRTBPField μ n ξ (U T)) S T)

theorem isScaledRTBPSolutionOn_def (μ : ℝ) (n : ℕ) (ξ : ℝ) (S : Set ℝ) (U : ℝ → (Fin 4 → ℝ)) :
    IsScaledRTBPSolutionOn μ n ξ S U =
      ((∀ T ∈ S, scaledR2 μ n ξ (U T 0) (U T 1) ≠ 0) ∧
        (∀ T ∈ S, HasDerivWithinAt U (scaledRTBPField μ n ξ (U T)) S T)) := rfl

/-- Solution predicate for the globally polynomial scaled synodic Levi-Civita Hill system on
$S \subseteq \mathbb{R}$. -/
@[expose] def IsScaledHillSolutionOn (n : ℕ) (ξ : ℝ) (S : Set ℝ) (U : ℝ → (Fin 4 → ℝ)) : Prop :=
  ∀ T ∈ S, HasDerivWithinAt U (scaledHillField n ξ (U T)) S T

theorem isScaledHillSolutionOn_def (n : ℕ) (ξ : ℝ) (S : Set ℝ) (U : ℝ → (Fin 4 → ℝ)) :
    IsScaledHillSolutionOn n ξ S U =
      (∀ T ∈ S, HasDerivWithinAt U (scaledHillField n ξ (U T)) S T) := rfl

/-- Constructs `IsScaledRTBPSolutionOn` from ambient `HasDerivAt` and secondary non-collision. -/
theorem isScaledRTBPSolutionOn_of_hasDerivAt {μ ξ : ℝ} {n : ℕ} {S : Set ℝ}
    {U : ℝ → (Fin 4 → ℝ)} (hr2 : ∀ T ∈ S, scaledR2 μ n ξ (U T 0) (U T 1) ≠ 0)
    (hd : ∀ T ∈ S, HasDerivAt U (scaledRTBPField μ n ξ (U T)) T) :
    IsScaledRTBPSolutionOn μ n ξ S U :=
  ⟨hr2, fun T hT ↦ (hd T hT).hasDerivWithinAt⟩

/-- Constructs `IsScaledRTBPSolutionOn` when the trajectory stays in `u ^ 2 + v ^ 2 ≤ 4` for
`μ ∈ (0, 1)`, `1 ≤ n`, and `|ξ| ≤ 1 / 5`, discharging secondary non-collision via `scaledR2_pos`. -/
theorem isScaledRTBPSolutionOn_of_norm_sq_le_four {μ ξ : ℝ} {n : ℕ} {S : Set ℝ}
    {U : ℝ → (Fin 4 → ℝ)} (hμ : μ ∈ Ioo 0 1) (hn : 1 ≤ n) (hξ : |ξ| ≤ 1 / 5)
    (huv : ∀ T ∈ S, U T 0 ^ 2 + U T 1 ^ 2 ≤ 4)
    (hd : ∀ T ∈ S, HasDerivWithinAt U (scaledRTBPField μ n ξ (U T)) S T) :
    IsScaledRTBPSolutionOn μ n ξ S U :=
  ⟨fun T hT ↦ (scaledR2_pos hμ hn (huv T hT) hξ).ne', hd⟩

/-- Constructs `IsScaledHillSolutionOn` from ambient `HasDerivAt`. -/
theorem isScaledHillSolutionOn_of_hasDerivAt {ξ : ℝ} {n : ℕ} {S : Set ℝ}
    {U : ℝ → (Fin 4 → ℝ)} (hd : ∀ T ∈ S, HasDerivAt U (scaledHillField n ξ (U T)) T) :
    IsScaledHillSolutionOn n ξ S U :=
  fun T hT ↦ (hd T hT).hasDerivWithinAt

/-- Restriction of `IsScaledRTBPSolutionOn` to a subset $S' \subseteq S$. -/
theorem IsScaledRTBPSolutionOn.mono {μ ξ : ℝ} {n : ℕ} {S S' : Set ℝ} {U : ℝ → (Fin 4 → ℝ)}
    (hsol : IsScaledRTBPSolutionOn μ n ξ S U) (hsub : S' ⊆ S) :
    IsScaledRTBPSolutionOn μ n ξ S' U :=
  ⟨fun T hT ↦ hsol.1 T (hsub hT), fun T hT ↦ (hsol.2 T (hsub hT)).mono hsub⟩

/-- Restriction of `IsScaledHillSolutionOn` to a subset $S' \subseteq S$. -/
theorem IsScaledHillSolutionOn.mono {ξ : ℝ} {n : ℕ} {S S' : Set ℝ} {U : ℝ → (Fin 4 → ℝ)}
    (hsol : IsScaledHillSolutionOn n ξ S U) (hsub : S' ⊆ S) :
    IsScaledHillSolutionOn n ξ S' U := fun T hT ↦ (hsol T (hsub hT)).mono hsub

/-- Continuity on $S$ of any scaled RTBP trajectory. -/
theorem IsScaledRTBPSolutionOn.continuousOn {μ ξ : ℝ} {n : ℕ} {S : Set ℝ} {U : ℝ → (Fin 4 → ℝ)}
    (hsol : IsScaledRTBPSolutionOn μ n ξ S U) : ContinuousOn U S :=
  fun T hT ↦ (hsol.2 T hT).continuousWithinAt

/-- Continuity on $S$ of any scaled Hill trajectory. -/
theorem IsScaledHillSolutionOn.continuousOn {ξ : ℝ} {n : ℕ} {S : Set ℝ} {U : ℝ → (Fin 4 → ℝ)}
    (hsol : IsScaledHillSolutionOn n ξ S U) : ContinuousOn U S :=
  fun T hT ↦ (hsol T hT).continuousWithinAt

/-- Coordinatewise `HasDerivWithinAt` extraction for `IsScaledRTBPSolutionOn`. -/
theorem IsScaledRTBPSolutionOn.hasDerivWithinAt_coord {μ ξ : ℝ} {n : ℕ} {S : Set ℝ}
    {U : ℝ → (Fin 4 → ℝ)} (hsol : IsScaledRTBPSolutionOn μ n ξ S U) {T : ℝ} (hT : T ∈ S)
    (i : Fin 4) : HasDerivWithinAt (fun s ↦ U s i) (scaledRTBPField μ n ξ (U T) i) S T :=
  (hasDerivWithinAt_pi.mp (hsol.2 T hT)) i

/-- Coordinatewise `HasDerivWithinAt` extraction for `IsScaledHillSolutionOn`. -/
theorem IsScaledHillSolutionOn.hasDerivWithinAt_coord {ξ : ℝ} {n : ℕ} {S : Set ℝ}
    {U : ℝ → (Fin 4 → ℝ)} (hsol : IsScaledHillSolutionOn n ξ S U) {T : ℝ} (hT : T ∈ S)
    (i : Fin 4) : HasDerivWithinAt (fun s ↦ U s i) (scaledHillField n ξ (U T) i) S T :=
  (hasDerivWithinAt_pi.mp (hsol T hT)) i

/-- Modified-angular-momentum conservation-torque derivative along a scaled RTBP solution. -/
theorem IsScaledRTBPSolutionOn.hasDerivWithinAt_modifiedAngularMomentum {μ ξ : ℝ} {n : ℕ}
    {S : Set ℝ} {U : ℝ → (Fin 4 → ℝ)} (hsol : IsScaledRTBPSolutionOn μ n ξ S U)
    (hμ : μ ∈ Ioo 0 1) {T : ℝ} (hT : T ∈ S) :
    HasDerivWithinAt
      (fun r ↦ U r 0 * U r 3 - U r 1 * U r 2 + 2 * ξ ^ 3 * (U r 0 ^ 2 + U r 1 ^ 2) ^ 2)
      (μ * rtbpTorqueW μ n ξ (U T 0) (U T 1)) S T := by
  have hr2_pos : 0 < scaledR2 μ n ξ (U T 0) (U T 1) :=
    (by rw [scaledR2_def]; exact Real.sqrt_nonneg _ :
      0 ≤ scaledR2 μ n ξ (U T 0) (U T 1)).lt_of_ne' (hsol.1 T hT)
  have h0 := hsol.hasDerivWithinAt_coord hT 0; rw [scaledRTBPField_apply_zero] at h0
  have h1 := hsol.hasDerivWithinAt_coord hT 1; rw [scaledRTBPField_apply_one] at h1
  have h2 := hsol.hasDerivWithinAt_coord hT 2; rw [scaledRTBPField_two_eq] at h2
  have h3 := hsol.hasDerivWithinAt_coord hT 3; rw [scaledRTBPField_three_eq] at h3
  exact hasDerivWithinAt_modifiedAngularMomentum_rtbp h0 h1 h2 h3 rfl rfl hμ hr2_pos

/-- Modified-angular-momentum conservation-torque derivative along a scaled Hill solution. -/
theorem IsScaledHillSolutionOn.hasDerivWithinAt_modifiedAngularMomentum {ξ : ℝ} {n : ℕ}
    {S : Set ℝ} {U : ℝ → (Fin 4 → ℝ)} (hsol : IsScaledHillSolutionOn n ξ S U)
    {T : ℝ} (hT : T ∈ S) :
    HasDerivWithinAt
      (fun r ↦ U r 0 * U r 3 - U r 1 * U r 2 + 2 * ξ ^ 3 * (U r 0 ^ 2 + U r 1 ^ 2) ^ 2)
      (hillTorqueW ξ (U T 0) (U T 1)) S T := by
  have h0 := hsol.hasDerivWithinAt_coord hT 0; rw [scaledHillField_apply_zero] at h0
  have h1 := hsol.hasDerivWithinAt_coord hT 1; rw [scaledHillField_apply_one] at h1
  have h2 := hsol.hasDerivWithinAt_coord hT 2; rw [scaledHillField_two_eq] at h2
  have h3 := hsol.hasDerivWithinAt_coord hT 3; rw [scaledHillField_three_eq] at h3
  exact hasDerivWithinAt_modifiedAngularMomentum_hill h0 h1 h2 h3 rfl rfl

/-! ### 2. Dihedral reflection-reversal and deck symmetries of scaled solutions -/

/-- Horizontal reflection time-reversal involution $(U, V, \dot U, \dot V) \mapsto
(U, -V, -\dot U, \dot V)$ on scaled phase space. -/
@[expose] def scaledReflX (z : Fin 4 → ℝ) : Fin 4 → ℝ := ![z 0, -z 1, -z 2, z 3]

theorem scaledReflX_def (z : Fin 4 → ℝ) : scaledReflX z = ![z 0, -z 1, -z 2, z 3] := rfl
@[simp, grind =] theorem scaledReflX_apply_zero (z : Fin 4 → ℝ) : scaledReflX z 0 = z 0 := rfl
@[simp, grind =] theorem scaledReflX_apply_one (z : Fin 4 → ℝ) : scaledReflX z 1 = -z 1 := rfl
@[simp, grind =] theorem scaledReflX_apply_two (z : Fin 4 → ℝ) : scaledReflX z 2 = -z 2 := rfl
@[simp, grind =] theorem scaledReflX_apply_three (z : Fin 4 → ℝ) : scaledReflX z 3 = z 3 := rfl
@[simp] theorem scaledReflX_scaledReflX (z : Fin 4 → ℝ) : scaledReflX (scaledReflX z) = z := by
  ext i; fin_cases i <;> simp [scaledReflX]

/-- Position norm-square invariance under `scaledReflX`. -/
theorem scaledReflX_sq_zero_add_one (z : Fin 4 → ℝ) :
    (scaledReflX z 0) ^ 2 + (scaledReflX z 1) ^ 2 = z 0 ^ 2 + z 1 ^ 2 := by
  simp

/-- Angular-momentum invariance under horizontal reflection time-reversal `scaledReflX`. -/
theorem scaledReflX_angMom (z : Fin 4 → ℝ) :
    scaledReflX z 0 * scaledReflX z 3 - scaledReflX z 1 * scaledReflX z 2 =
      z 0 * z 3 - z 1 * z 2 := by
  simp

/-- Action of `scaledReflX` on `scaledEjectionInit`: shifts initial angle to $\pi - \theta_0$. -/
theorem scaledReflX_scaledEjectionInit (n : ℕ) (θ₀ : ℝ) :
    scaledReflX (scaledEjectionInit n θ₀) = scaledEjectionInit n (Real.pi - θ₀) := by
  ext i; fin_cases i <;> simp [scaledReflX, scaledEjectionInit, Real.cos_pi_sub, Real.sin_pi_sub]

/-- Vertical reflection time-reversal involution $(U, V, \dot U, \dot V) \mapsto
(-U, V, \dot U, -\dot V)$ on scaled phase space. -/
@[expose] def scaledReflY (z : Fin 4 → ℝ) : Fin 4 → ℝ := ![-z 0, z 1, z 2, -z 3]

theorem scaledReflY_def (z : Fin 4 → ℝ) : scaledReflY z = ![-z 0, z 1, z 2, -z 3] := rfl
@[simp, grind =] theorem scaledReflY_apply_zero (z : Fin 4 → ℝ) : scaledReflY z 0 = -z 0 := rfl
@[simp, grind =] theorem scaledReflY_apply_one (z : Fin 4 → ℝ) : scaledReflY z 1 = z 1 := rfl
@[simp, grind =] theorem scaledReflY_apply_two (z : Fin 4 → ℝ) : scaledReflY z 2 = z 2 := rfl
@[simp, grind =] theorem scaledReflY_apply_three (z : Fin 4 → ℝ) : scaledReflY z 3 = -z 3 := rfl
@[simp] theorem scaledReflY_scaledReflY (z : Fin 4 → ℝ) : scaledReflY (scaledReflY z) = z := by
  ext i; fin_cases i <;> simp [scaledReflY]

/-- Relation `scaledReflY z = -scaledReflX z` via the Levi-Civita deck sign-flip. -/
theorem scaledReflY_eq_neg_scaledReflX (z : Fin 4 → ℝ) : scaledReflY z = -scaledReflX z := by
  ext i; fin_cases i <;> simp [scaledReflX, scaledReflY]

/-- Position norm-square invariance under `scaledReflY`. -/
theorem scaledReflY_sq_zero_add_one (z : Fin 4 → ℝ) :
    (scaledReflY z 0) ^ 2 + (scaledReflY z 1) ^ 2 = z 0 ^ 2 + z 1 ^ 2 := by
  simp

/-- Angular-momentum invariance under vertical reflection time-reversal `scaledReflY`. -/
theorem scaledReflY_angMom (z : Fin 4 → ℝ) :
    scaledReflY z 0 * scaledReflY z 3 - scaledReflY z 1 * scaledReflY z 2 =
      z 0 * z 3 - z 1 * z 2 := by
  simp

/-- Action of `scaledReflY` on `scaledEjectionInit`: negates initial angle to $-\theta_0$. -/
theorem scaledReflY_scaledEjectionInit (n : ℕ) (θ₀ : ℝ) :
    scaledReflY (scaledEjectionInit n θ₀) = scaledEjectionInit n (-θ₀) := by
  ext i; fin_cases i <;> simp [scaledReflY, scaledEjectionInit]

/-- Diagonal coordinate-swap time-reversal involution $(U, V, \dot U, \dot V) \mapsto
(V, U, -\dot V, -\dot U)$ on scaled Hill phase space. -/
@[expose] def scaledSwap (z : Fin 4 → ℝ) : Fin 4 → ℝ := ![z 1, z 0, -z 3, -z 2]

theorem scaledSwap_def (z : Fin 4 → ℝ) : scaledSwap z = ![z 1, z 0, -z 3, -z 2] := rfl
@[simp, grind =] theorem scaledSwap_apply_zero (z : Fin 4 → ℝ) : scaledSwap z 0 = z 1 := rfl
@[simp, grind =] theorem scaledSwap_apply_one (z : Fin 4 → ℝ) : scaledSwap z 1 = z 0 := rfl
@[simp, grind =] theorem scaledSwap_apply_two (z : Fin 4 → ℝ) : scaledSwap z 2 = -z 3 := rfl
@[simp, grind =] theorem scaledSwap_apply_three (z : Fin 4 → ℝ) : scaledSwap z 3 = -z 2 := rfl
@[simp] theorem scaledSwap_scaledSwap (z : Fin 4 → ℝ) : scaledSwap (scaledSwap z) = z := by
  ext i; fin_cases i <;> simp [scaledSwap]

/-- Position norm-square invariance under `scaledSwap`. -/
theorem scaledSwap_sq_zero_add_one (z : Fin 4 → ℝ) :
    (scaledSwap z 0) ^ 2 + (scaledSwap z 1) ^ 2 = z 0 ^ 2 + z 1 ^ 2 := by
  simp [add_comm]

/-- Angular-momentum invariance under diagonal coordinate-swap time-reversal `scaledSwap`. -/
theorem scaledSwap_angMom (z : Fin 4 → ℝ) :
    scaledSwap z 0 * scaledSwap z 3 - scaledSwap z 1 * scaledSwap z 2 =
      z 0 * z 3 - z 1 * z 2 := by
  simp; ring

/-- Action of `scaledSwap` on `scaledEjectionInit`: maps $\theta_0$ to $-\pi / 2 - \theta_0$. -/
theorem scaledSwap_scaledEjectionInit (n : ℕ) (θ₀ : ℝ) :
    scaledSwap (scaledEjectionInit n θ₀) = scaledEjectionInit n (-(Real.pi / 2) - θ₀) := by
  have hc : Real.cos (-(Real.pi / 2) - θ₀) = -Real.sin θ₀ := by
    rw [show -(Real.pi / 2) - θ₀ = -(θ₀ + Real.pi / 2) by ring, Real.cos_neg,
      Real.cos_add_pi_div_two]
  have hs : Real.sin (-(Real.pi / 2) - θ₀) = -Real.cos θ₀ := by
    rw [show -(Real.pi / 2) - θ₀ = -(θ₀ + Real.pi / 2) by ring, Real.sin_neg,
      Real.sin_add_pi_div_two]
  ext i; fin_cases i <;> simp [scaledSwap, scaledEjectionInit, hc, hs]

/-- Action of `-scaledSwap` on `scaledEjectionInit`: maps $\theta_0$ to $\pi / 2 - \theta_0$. -/
theorem neg_scaledSwap_scaledEjectionInit (n : ℕ) (θ₀ : ℝ) :
    -scaledSwap (scaledEjectionInit n θ₀) = scaledEjectionInit n (Real.pi / 2 - θ₀) := by
  ext i; fin_cases i <;>
    simp [scaledSwap, scaledEjectionInit, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]

private lemma scaledRTBPField_neg (μ : ℝ) (n : ℕ) (ξ : ℝ) (z : Fin 4 → ℝ) :
    scaledRTBPField μ n ξ (-z) = -scaledRTBPField μ n ξ z := by
  ext i; fin_cases i <;>
    simp only [Fin.isValue, Fin.reduceFinMk, Pi.neg_apply, scaledRTBPField_apply_zero,
      scaledRTBPField_apply_one, scaledRTBPField_apply_two, scaledRTBPField_apply_three,
      even_two.neg_pow, scaledR2_neg_u, scaledR2_neg_v] <;> ring

private lemma scaledHillField_neg (n : ℕ) (ξ : ℝ) (z : Fin 4 → ℝ) :
    scaledHillField n ξ (-z) = -scaledHillField n ξ z := by
  have he4 : Even 4 := by decide
  ext i; fin_cases i <;>
    simp only [Fin.isValue, Fin.reduceFinMk, Pi.neg_apply, scaledHillField_apply_zero,
      scaledHillField_apply_one, scaledHillField_apply_two, scaledHillField_apply_three,
      even_two.neg_pow, he4.neg_pow] <;> ring

private lemma scaledRTBPField_scaledReflX (μ : ℝ) (n : ℕ) (ξ : ℝ) (z : Fin 4 → ℝ) :
    scaledRTBPField μ n ξ (scaledReflX z) = -scaledReflX (scaledRTBPField μ n ξ z) := by
  ext i; fin_cases i <;>
    simp only [Fin.isValue, Fin.reduceFinMk, Pi.neg_apply, scaledReflX_apply_zero,
      scaledReflX_apply_one, scaledReflX_apply_two, scaledReflX_apply_three,
      scaledRTBPField_apply_zero, scaledRTBPField_apply_one, scaledRTBPField_apply_two,
      scaledRTBPField_apply_three, even_two.neg_pow, scaledR2_neg_v] <;> ring

private lemma scaledHillField_scaledReflX (n : ℕ) (ξ : ℝ) (z : Fin 4 → ℝ) :
    scaledHillField n ξ (scaledReflX z) = -scaledReflX (scaledHillField n ξ z) := by
  have he4 : Even 4 := by decide
  ext i; fin_cases i <;>
    simp only [Fin.isValue, Fin.reduceFinMk, Pi.neg_apply, scaledReflX_apply_zero,
      scaledReflX_apply_one, scaledReflX_apply_two, scaledReflX_apply_three,
      scaledHillField_apply_zero, scaledHillField_apply_one, scaledHillField_apply_two,
      scaledHillField_apply_three, even_two.neg_pow, he4.neg_pow] <;> ring

private lemma scaledHillField_scaledSwap (n : ℕ) (ξ : ℝ) (z : Fin 4 → ℝ) :
    scaledHillField n ξ (scaledSwap z) = -scaledSwap (scaledHillField n ξ z) := by
  ext i; fin_cases i <;>
    simp only [Fin.isValue, Fin.reduceFinMk, Pi.neg_apply, scaledSwap_apply_zero,
      scaledSwap_apply_one, scaledSwap_apply_two, scaledSwap_apply_three,
      scaledHillField_apply_zero, scaledHillField_apply_one, scaledHillField_apply_two,
      scaledHillField_apply_three] <;> ring

private lemma hasDerivWithinAt_linear_time_rev {L : (Fin 4 → ℝ) → (Fin 4 → ℝ)}
    (hL_lin : ∀ a b, L (a + b) = L a + L b) (hL_smul : ∀ (c : ℝ) a, L (c • a) = c • L a)
    {F : (Fin 4 → ℝ) → (Fin 4 → ℝ)} (hLF : ∀ z, F (L z) = -L (F z))
    {S : Set ℝ} {U : ℝ → (Fin 4 → ℝ)} (hdU : ∀ T ∈ S, HasDerivWithinAt U (F (U T)) S T)
    (T₀ : ℝ) {T : ℝ} (hT : T ∈ {u | T₀ - u ∈ S}) :
    HasDerivWithinAt (fun u ↦ L (U (T₀ - u))) (F (L (U (T₀ - T)))) {u | T₀ - u ∈ S} T := by
  let L_clm : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) :=
    LinearMap.toContinuousLinearMap { toFun := L, map_add' := hL_lin, map_smul' := hL_smul }
  have hφ : HasDerivWithinAt (fun u ↦ T₀ - u) (-1) {u | T₀ - u ∈ S} T :=
    (((hasDerivAt_const T T₀).sub (hasDerivAt_id T)).congr_deriv (by ring)).hasDerivWithinAt
  have hcomp := L_clm.hasFDerivAt.comp_hasDerivWithinAt T
    ((hdU (T₀ - T) hT).scomp T hφ (fun _ hu ↦ hu))
  refine (hcomp.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun _ ↦ rfl) rfl
  change L ((-1 : ℝ) • F (U (T₀ - T))) = F (L (U (T₀ - T)))
  rw [hL_smul, neg_one_smul, hLF]

private lemma preimage_sub_Icc (T₀ : ℝ) : {T | T₀ - T ∈ Icc 0 T₀} = Icc 0 T₀ := by
  ext T; simp only [mem_ofPred_eq, mem_Icc]; constructor <;> intro h <;> constructor <;> linarith

/-- **Deck sign-flip symmetry** $T \mapsto -U(T)$ of `IsScaledRTBPSolutionOn`. -/
theorem IsScaledRTBPSolutionOn.neg {μ ξ : ℝ} {n : ℕ} {S : Set ℝ} {U : ℝ → (Fin 4 → ℝ)}
    (hsol : IsScaledRTBPSolutionOn μ n ξ S U) : IsScaledRTBPSolutionOn μ n ξ S (fun T ↦ -U T) :=
  ⟨fun T hT ↦ by simpa using hsol.1 T hT,
    fun T hT ↦ (hsol.2 T hT).neg.congr_deriv (scaledRTBPField_neg μ n ξ (U T)).symm⟩

/-- **Deck sign-flip symmetry** $T \mapsto -U(T)$ of `IsScaledHillSolutionOn`. -/
theorem IsScaledHillSolutionOn.neg {ξ : ℝ} {n : ℕ} {S : Set ℝ} {U : ℝ → (Fin 4 → ℝ)}
    (hsol : IsScaledHillSolutionOn n ξ S U) : IsScaledHillSolutionOn n ξ S (fun T ↦ -U T) :=
  fun T hT ↦ (hsol T hT).neg.congr_deriv (scaledHillField_neg n ξ (U T)).symm

/-- **Horizontal reflection time-reversal symmetry** $T \mapsto \mathrm{scaledReflX}(U(T_0 - T))$
of `IsScaledRTBPSolutionOn`. -/
theorem IsScaledRTBPSolutionOn.scaledReflX_time_rev {μ ξ : ℝ} {n : ℕ} {S : Set ℝ}
    {U : ℝ → (Fin 4 → ℝ)} (hsol : IsScaledRTBPSolutionOn μ n ξ S U) (T₀ : ℝ) :
    IsScaledRTBPSolutionOn μ n ξ {T | T₀ - T ∈ S} (fun T ↦ scaledReflX (U (T₀ - T))) :=
  ⟨fun T hT ↦ by simpa using hsol.1 (T₀ - T) hT,
    fun _ hT ↦ hasDerivWithinAt_linear_time_rev
      (fun a b ↦ by ext i; fin_cases i <;> simp [scaledReflX] <;> ring)
      (fun c a ↦ by ext i; fin_cases i <;> simp [scaledReflX])
      (scaledRTBPField_scaledReflX μ n ξ) hsol.2 T₀ hT⟩

/-- Specialization of `IsScaledRTBPSolutionOn.scaledReflX_time_rev` on $[0, T_0]$. -/
theorem IsScaledRTBPSolutionOn.scaledReflX_time_rev_Icc {μ ξ T₀ : ℝ} {n : ℕ}
    {U : ℝ → (Fin 4 → ℝ)} (hsol : IsScaledRTBPSolutionOn μ n ξ (Icc 0 T₀) U) :
    IsScaledRTBPSolutionOn μ n ξ (Icc 0 T₀) (fun T ↦ scaledReflX (U (T₀ - T))) := by
  simpa only [preimage_sub_Icc] using hsol.scaledReflX_time_rev T₀

/-- **Vertical reflection time-reversal symmetry** $T \mapsto \mathrm{scaledReflY}(U(T_0 - T))$
of `IsScaledRTBPSolutionOn`. -/
theorem IsScaledRTBPSolutionOn.scaledReflY_time_rev {μ ξ : ℝ} {n : ℕ} {S : Set ℝ}
    {U : ℝ → (Fin 4 → ℝ)} (hsol : IsScaledRTBPSolutionOn μ n ξ S U) (T₀ : ℝ) :
    IsScaledRTBPSolutionOn μ n ξ {T | T₀ - T ∈ S} (fun T ↦ scaledReflY (U (T₀ - T))) := by
  simpa [← scaledReflY_eq_neg_scaledReflX] using (hsol.scaledReflX_time_rev T₀).neg

/-- Specialization of `IsScaledRTBPSolutionOn.scaledReflY_time_rev` on $[0, T_0]$. -/
theorem IsScaledRTBPSolutionOn.scaledReflY_time_rev_Icc {μ ξ T₀ : ℝ} {n : ℕ}
    {U : ℝ → (Fin 4 → ℝ)} (hsol : IsScaledRTBPSolutionOn μ n ξ (Icc 0 T₀) U) :
    IsScaledRTBPSolutionOn μ n ξ (Icc 0 T₀) (fun T ↦ scaledReflY (U (T₀ - T))) := by
  simpa only [preimage_sub_Icc] using hsol.scaledReflY_time_rev T₀

/-- **Horizontal reflection time-reversal symmetry** $T \mapsto \mathrm{scaledReflX}(U(T_0 - T))$
of `IsScaledHillSolutionOn`. -/
theorem IsScaledHillSolutionOn.scaledReflX_time_rev {ξ : ℝ} {n : ℕ} {S : Set ℝ}
    {U : ℝ → (Fin 4 → ℝ)} (hsol : IsScaledHillSolutionOn n ξ S U) (T₀ : ℝ) :
    IsScaledHillSolutionOn n ξ {T | T₀ - T ∈ S} (fun T ↦ scaledReflX (U (T₀ - T))) :=
  fun _ hT ↦ hasDerivWithinAt_linear_time_rev
    (fun a b ↦ by ext i; fin_cases i <;> simp [scaledReflX] <;> ring)
    (fun c a ↦ by ext i; fin_cases i <;> simp [scaledReflX])
    (scaledHillField_scaledReflX n ξ) hsol T₀ hT

/-- Specialization of `IsScaledHillSolutionOn.scaledReflX_time_rev` on $[0, T_0]$. -/
theorem IsScaledHillSolutionOn.scaledReflX_time_rev_Icc {ξ T₀ : ℝ} {n : ℕ}
    {U : ℝ → (Fin 4 → ℝ)} (hsol : IsScaledHillSolutionOn n ξ (Icc 0 T₀) U) :
    IsScaledHillSolutionOn n ξ (Icc 0 T₀) (fun T ↦ scaledReflX (U (T₀ - T))) := by
  simpa only [preimage_sub_Icc] using hsol.scaledReflX_time_rev T₀

/-- **Vertical reflection time-reversal symmetry** $T \mapsto \mathrm{scaledReflY}(U(T_0 - T))$
of `IsScaledHillSolutionOn`. -/
theorem IsScaledHillSolutionOn.scaledReflY_time_rev {ξ : ℝ} {n : ℕ} {S : Set ℝ}
    {U : ℝ → (Fin 4 → ℝ)} (hsol : IsScaledHillSolutionOn n ξ S U) (T₀ : ℝ) :
    IsScaledHillSolutionOn n ξ {T | T₀ - T ∈ S} (fun T ↦ scaledReflY (U (T₀ - T))) := by
  simpa [← scaledReflY_eq_neg_scaledReflX] using (hsol.scaledReflX_time_rev T₀).neg

/-- Specialization of `IsScaledHillSolutionOn.scaledReflY_time_rev` on $[0, T_0]$. -/
theorem IsScaledHillSolutionOn.scaledReflY_time_rev_Icc {ξ T₀ : ℝ} {n : ℕ}
    {U : ℝ → (Fin 4 → ℝ)} (hsol : IsScaledHillSolutionOn n ξ (Icc 0 T₀) U) :
    IsScaledHillSolutionOn n ξ (Icc 0 T₀) (fun T ↦ scaledReflY (U (T₀ - T))) := by
  simpa only [preimage_sub_Icc] using hsol.scaledReflY_time_rev T₀

/-- **Diagonal coordinate-swap time-reversal symmetry** $T \mapsto \mathrm{scaledSwap}(U(T_0 - T))$
of `IsScaledHillSolutionOn`. -/
theorem IsScaledHillSolutionOn.scaledSwap_time_rev {ξ : ℝ} {n : ℕ} {S : Set ℝ}
    {U : ℝ → (Fin 4 → ℝ)} (hsol : IsScaledHillSolutionOn n ξ S U) (T₀ : ℝ) :
    IsScaledHillSolutionOn n ξ {T | T₀ - T ∈ S} (fun T ↦ scaledSwap (U (T₀ - T))) :=
  fun _ hT ↦ hasDerivWithinAt_linear_time_rev
    (fun a b ↦ by ext i; fin_cases i <;> simp [scaledSwap] <;> ring)
    (fun c a ↦ by ext i; fin_cases i <;> simp [scaledSwap])
    (scaledHillField_scaledSwap n ξ) hsol T₀ hT

/-- Specialization of `IsScaledHillSolutionOn.scaledSwap_time_rev` on $[0, T_0]$. -/
theorem IsScaledHillSolutionOn.scaledSwap_time_rev_Icc {ξ T₀ : ℝ} {n : ℕ}
    {U : ℝ → (Fin 4 → ℝ)} (hsol : IsScaledHillSolutionOn n ξ (Icc 0 T₀) U) :
    IsScaledHillSolutionOn n ξ (Icc 0 T₀) (fun T ↦ scaledSwap (U (T₀ - T))) := by
  simpa only [preimage_sub_Icc] using hsol.scaledSwap_time_rev T₀

end

end Papers.arxiv_2203_02950
