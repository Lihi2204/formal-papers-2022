module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A.C. Alvarez, J. Bruining, D. Marchesin,
   "Nonlinear wave interactions in geochemical modeling", arXiv:2207.05625 (arXiv:2207.05625v2),
   https://arxiv.org/abs/2207.05625, DOI: https://doi.org/10.1016/j.jde.2022.12.034. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_05625.RarefactionSplitting
public import Papers.arxiv_2207_05625.LinearDegeneracy
public import Papers.arxiv_2207_05625.SaturationBranch

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Elementary Waves, Composite Waves, Collisions, and Same-Family Overtaking

Formalization of the second half of Section 6 (`Surfacecomplexx1.tex`, lines 759–813) of
A. C. Alvarez, J. Bruining, and D. Marchesin, *Nonlinear wave interactions in geochemical
modeling* (`arXiv:2207.05625v2`), proved under standard Lean axioms:

1. **Saturation and chemical shocks, contact curves, and composite wave curves**: canonical
   Rankine–Hugoniot shock predicates `\mathcal{H}_s` (`IsSaturationShock`) and `\mathcal{H}_Λ`
   (`IsChemicalShock`), family-indexed Lax-admissible shock predicates (`IsSaturationLaxShock`,
   `IsChemicalLaxShock`), characteristic rarefaction-to-shock composite curves
   `C_s = \mathcal{R}_s ∪ \mathcal{H}_s` (`IsCompositeSaturationWave`) and
   `C_Λ = \mathcal{R}_Λ ∪ \mathcal{H}_Λ` (`IsCompositeChemicalWave`), and unified speed-interval
   elementary wave steps (`IsElementaryWave`, including constant-speed `WaveKind.contact` curves
   for linearly degenerate fields).
2. **Wave interactions, distinct-family collisions, and overtaking taxonomy**: ordered two-wave
   speed-overtaking predicate `IsWaveInteraction` (`σ₂Min < σ₁Max`), complete classification of
   distinct-family shock/rarefaction collisions (`IsDistinctFamilyCollision`,
   `isDistinctFamilyCollision_cases`), same-family and mixed shock/rarefaction overtaking
   (`IsSameFamilyOvertaking`, `isSameFamilyOvertaking_cases`), and constant-speed vanishing of
   directional speed derivatives along boundary linearly degenerate integral curves (`Λ = 0` and
   `Λ = 1`).
3. **Intended-domain witnesses across `s^*(y)` and compositional Hugoniot jumps**: physical
   porosity (`φ = 1 / 2 ∈ (0, 1)`) witnesses demonstrating the saturation rarefaction barrier
   across `s^* = 1 / 2` together with its composite wave resolution `C_s`, disjointness between
   `IsChemicalShock` and `IsSaturationShock`, rejection of Lax-violating chemical shocks, and an
   overlapping rarefaction-shock `IsWaveInteraction` witness.

## Main declarations

- `Papers.arxiv_2207_05625.WaveFamily`, `Papers.arxiv_2207_05625.WaveKind`,
  `Papers.arxiv_2207_05625.IsSaturationShock`, `Papers.arxiv_2207_05625.IsChemicalShock`,
  `Papers.arxiv_2207_05625.IsSaturationLaxShock`, `Papers.arxiv_2207_05625.IsChemicalLaxShock`,
  `Papers.arxiv_2207_05625.IsCompositeSaturationWave`,
  `Papers.arxiv_2207_05625.IsCompositeChemicalWave`,
  `Papers.arxiv_2207_05625.IsElementaryWave`: wave family/kind indices, shock and composite-wave
  predicates, and unified elementary wave transition API.
- `Papers.arxiv_2207_05625.IsWaveInteraction`,
  `Papers.arxiv_2207_05625.IsWaveInteraction.not_compatible`,
  `Papers.arxiv_2207_05625.IsDistinctFamilyCollision`,
  `Papers.arxiv_2207_05625.isDistinctFamilyCollision_cases`,
  `Papers.arxiv_2207_05625.IsSameFamilyOvertaking`,
  `Papers.arxiv_2207_05625.isSameFamilyOvertaking_cases`: two-wave speed-overtaking interaction
  predicate and exhaustive collision and overtaking classifications.
- `Papers.arxiv_2207_05625.chemicalSpeed_zero_deriv_eq_zero_along_curve`,
  `Papers.arxiv_2207_05625.chemicalSpeed_one_deriv_eq_zero_along_curve`: vanishing of wave-speed
  derivatives along integral curves at linearly degenerate boundary eigenvalues `Λ = 0` and
  `Λ = 1`.
- `Papers.arxiv_2207_05625.exists_compositeSaturationWave_across_sStar`,
  `Papers.arxiv_2207_05625.exists_chemicalShock_and_not_saturationShock`,
  `Papers.arxiv_2207_05625.exists_chemicalShock_not_laxAdmissible`,
  `Papers.arxiv_2207_05625.exists_rarefaction_shock_waveInteraction`: intended-domain `m = 1`
  witnesses at physical porosity `φ = 1 / 2`.

## Source correspondence

- Elementary wave summary (`Surfacecomplexx1.tex`, lines 763–789):
  `WaveFamily`, `WaveKind`, `IsSaturationShock`, `IsSaturationShock.speed_eq`, `IsChemicalShock`,
  `IsSaturationLaxShock`, `IsChemicalLaxShock`, `IsCompositeSaturationWave`,
  `IsCompositeChemicalWave`, `IsElementaryWave`, `IsElementaryWave.speed_le`,
  `chemicalSpeed_zero_deriv_eq_zero_along_curve`,
  `chemicalSpeed_one_deriv_eq_zero_along_curve`, `exists_compositeSaturationWave_across_sStar`,
  `exists_chemicalShock_and_not_saturationShock`, `exists_chemicalShock_not_laxAdmissible`.
- Distinct-family collisions and same-family overtaking (`Surfacecomplexx1.tex`, lines 791–813):
  `IsWaveInteraction`, `IsWaveInteraction.not_compatible`, `IsDistinctFamilyCollision`,
  `isDistinctFamilyCollision_cases`, `IsSameFamilyOvertaking`, `isSameFamilyOvertaking_cases`,
  `exists_rarefaction_shock_waveInteraction`.

## Formalization Notes

- In `Surfacecomplexx1.tex`, line 764 writes "we have `n - 1` kinds of shocks, one associated to
  `λ_s` ... and the other associated to `λ_{Λ_i}` (`i = 1, ..., n - 1`)", referring to `n = m + 1`
  families in total (`1` saturation family plus `m = n - 1` chemical families, indexed by
  `WaveFamily m`); lines 781 and 794 write upper index `n` in place of `n - 1` (`Fin m`); and
  line 810 repeats the bullet `\mathcal{R}_{Λ_i}\mathcal{H}_{Λ_i}` from line 808 verbatim.
-/

public noncomputable section

namespace Papers.arxiv_2207_05625

open Matrix Set

/-! ### Elementary Waves, Composite Waves, and Wave Interactions -/

section WaveTaxonomy

variable {m : ℕ}

/-- Elementary wave family index: the single Buckley–Leverett saturation family (`saturation`) or
one of the `m` (`= n - 1`) chemical characteristic families (`chemical i`). -/
inductive WaveFamily (m : ℕ) : Type
  | saturation : WaveFamily m
  | chemical : Fin m → WaveFamily m
  deriving DecidableEq

/-- Elementary wave type: constant state, rarefaction, constant-speed contact, shock, or composite
rarefaction-shock. -/
inductive WaveKind : Type
  | constant : WaveKind
  | rarefaction : WaveKind
  | contact : WaveKind
  | shock : WaveKind
  | composite : WaveKind
  deriving DecidableEq

/-- Saturation shock transition predicate `\mathcal{H}_s`: right state `(sR, yR, uR)` connects to
left state `(sL, yL, uL)` with nonzero porosity `φ ≠ 0`, unchanged composition `yR = yL`,
unchanged Darcy velocity `uR = uL`, jump `sR ≠ sL`, and `RankineHugoniotEq` at shock speed `σ`. -/
def IsSaturationShock (φ : ℝ) (rw ro rr : EuclideanSpace ℝ (Fin m) → Fin (m + 2) → ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin m) → ℝ) (U_L U_R : StateSpace m) (σ : ℝ) : Prop :=
  φ ≠ 0 ∧ U_R.2.1 = U_L.2.1 ∧ U_R.2.2 = U_L.2.2 ∧ U_R.1 ≠ U_L.1 ∧
  RankineHugoniotEq φ rw ro rr f U_L.1 U_L.2.1 U_L.2.2 U_R.1 U_R.2.1 U_R.2.2 σ

/-- Definitional characterization of `IsSaturationShock`. -/
theorem isSaturationShock_def (φ : ℝ) (rw ro rr : EuclideanSpace ℝ (Fin m) → Fin (m + 2) → ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin m) → ℝ) (U_L U_R : StateSpace m) (σ : ℝ) :
    IsSaturationShock φ rw ro rr f U_L U_R σ ↔
      φ ≠ 0 ∧ U_R.2.1 = U_L.2.1 ∧ U_R.2.2 = U_L.2.2 ∧ U_R.1 ≠ U_L.1 ∧
      RankineHugoniotEq φ rw ro rr f U_L.1 U_L.2.1 U_L.2.2 U_R.1 U_R.2.1 U_R.2.2 σ := by rfl

@[simp, grind =]
theorem isSaturationShock_iff (φ : ℝ) (rw ro rr : EuclideanSpace ℝ (Fin m) → Fin (m + 2) → ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin m) → ℝ) (U_L U_R : StateSpace m) (σ : ℝ) :
    IsSaturationShock φ rw ro rr f U_L U_R σ ↔
      φ ≠ 0 ∧ U_R.2.1 = U_L.2.1 ∧ U_R.2.2 = U_L.2.2 ∧ U_R.1 ≠ U_L.1 ∧
      RankineHugoniotEq φ rw ro rr f U_L.1 U_L.2.1 U_L.2.2 U_R.1 U_R.2.1 U_R.2.2 σ := by rfl

/-- Explicit Buckley–Leverett shock speed formula along any `IsSaturationShock` when two species
have linearly independent phase densities. -/
theorem IsSaturationShock.speed_eq {φ : ℝ} {rw ro rr : EuclideanSpace ℝ (Fin m) → Fin (m + 2) → ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin m) → ℝ} {U_L U_R : StateSpace m} {σ : ℝ} {i₁ i₂ : Fin (m + 2)}
    (hS : IsSaturationShock φ rw ro rr f U_L U_R σ)
    (hind : rhoJump rw ro U_L.2.1 i₁ * ro U_L.2.1 i₂ -
      rhoJump rw ro U_L.2.1 i₂ * ro U_L.2.1 i₁ ≠ 0) :
    σ = U_L.2.2 * (f U_R.1 U_L.2.1 - f U_L.1 U_L.2.1) / (φ * (U_R.1 - U_L.1)) := by
  rcases hS with ⟨hφ, hy, _, hs, hrh⟩
  rw [hy] at hrh
  exact (rankineHugoniot_saturationBranch_converse hφ hs hind hrh).2

/-- Chemical shock transition predicate `\mathcal{H}_Λ`: `(sR, yR, uR)` connects to `(sL, yL, uL)`
across a Rankine–Hugoniot discontinuity at speed `σ` with a genuine chemical composition jump
`yR ≠ yL`, nontrivial `(σ, uR, uL) ≠ (0, 0, 0)`, and projected state `(sR, yR) ∈ hugoniotLocus`. -/
def IsChemicalShock (φ : ℝ) (rw ro rr : EuclideanSpace ℝ (Fin m) → Fin (m + 2) → ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin m) → ℝ) (U_L U_R : StateSpace m) (σ : ℝ) : Prop :=
  U_R.2.1 ≠ U_L.2.1 ∧
  (σ ≠ 0 ∨ U_R.2.2 ≠ 0 ∨ U_L.2.2 ≠ 0) ∧
  (U_R.1, U_R.2.1) ∈ hugoniotLocus φ rw ro rr f U_L.1 U_L.2.1 ∧
  RankineHugoniotEq φ rw ro rr f U_L.1 U_L.2.1 U_L.2.2 U_R.1 U_R.2.1 U_R.2.2 σ

/-- Definitional characterization of `IsChemicalShock`. -/
theorem isChemicalShock_def (φ : ℝ) (rw ro rr : EuclideanSpace ℝ (Fin m) → Fin (m + 2) → ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin m) → ℝ) (U_L U_R : StateSpace m) (σ : ℝ) :
    IsChemicalShock φ rw ro rr f U_L U_R σ ↔
      U_R.2.1 ≠ U_L.2.1 ∧
      (σ ≠ 0 ∨ U_R.2.2 ≠ 0 ∨ U_L.2.2 ≠ 0) ∧
      (U_R.1, U_R.2.1) ∈ hugoniotLocus φ rw ro rr f U_L.1 U_L.2.1 ∧
      RankineHugoniotEq φ rw ro rr f U_L.1 U_L.2.1 U_L.2.2 U_R.1 U_R.2.1 U_R.2.2 σ := by rfl

@[simp, grind =]
theorem isChemicalShock_iff (φ : ℝ) (rw ro rr : EuclideanSpace ℝ (Fin m) → Fin (m + 2) → ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin m) → ℝ) (U_L U_R : StateSpace m) (σ : ℝ) :
    IsChemicalShock φ rw ro rr f U_L U_R σ ↔
      U_R.2.1 ≠ U_L.2.1 ∧
      (σ ≠ 0 ∨ U_R.2.2 ≠ 0 ∨ U_L.2.2 ≠ 0) ∧
      (U_R.1, U_R.2.1) ∈ hugoniotLocus φ rw ro rr f U_L.1 U_L.2.1 ∧
      RankineHugoniotEq φ rw ro rr f U_L.1 U_L.2.1 U_L.2.2 U_R.1 U_R.2.1 U_R.2.2 σ := by rfl

/-- No constant state transition `U → U` is a chemical shock. -/
theorem IsChemicalShock.not_self {φ : ℝ}
    {rw ro rr : EuclideanSpace ℝ (Fin m) → Fin (m + 2) → ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin m) → ℝ} (U : StateSpace m) (σ : ℝ) :
    ¬ IsChemicalShock φ rw ro rr f U U σ :=
  fun h ↦ h.1 rfl

/-- No transition preserving chemical composition (`U_R.2.1 = U_L.2.1`) is a chemical shock. -/
theorem IsChemicalShock.not_of_y_eq {φ : ℝ}
    {rw ro rr : EuclideanSpace ℝ (Fin m) → Fin (m + 2) → ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin m) → ℝ} {U_L U_R : StateSpace m} {σ : ℝ}
    (hy : U_R.2.1 = U_L.2.1) : ¬ IsChemicalShock φ rw ro rr f U_L U_R σ :=
  fun h ↦ h.1 hy

/-- Lax-admissible saturation shock: `IsSaturationShock` together with the saturation Lax
entropy inequalities `λ_s(U_R) ≤ σ ≤ λ_s(U_L)` and same-side non-crossing of every chemical
characteristic family `λ_{Λ_j}`. -/
def IsSaturationLaxShock (φ : ℝ) (rw ro rr : EuclideanSpace ℝ (Fin m) → Fin (m + 2) → ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin m) → ℝ) (Λfam : Fin m → ℝ → EuclideanSpace ℝ (Fin m) → ℝ)
    (U_L U_R : StateSpace m) (σ : ℝ) : Prop :=
  IsSaturationShock φ rw ro rr f U_L U_R σ ∧
  saturationSpeed φ f U_R.1 U_R.2.1 U_R.2.2 ≤ σ ∧
  σ ≤ saturationSpeed φ f U_L.1 U_L.2.1 U_L.2.2 ∧
  ∀ j : Fin m,
    (chemicalSpeed φ f U_L.1 U_L.2.1 U_L.2.2 (Λfam j U_L.1 U_L.2.1) ≤ σ ∧
      chemicalSpeed φ f U_R.1 U_R.2.1 U_R.2.2 (Λfam j U_R.1 U_R.2.1) ≤ σ) ∨
    (σ ≤ chemicalSpeed φ f U_L.1 U_L.2.1 U_L.2.2 (Λfam j U_L.1 U_L.2.1) ∧
      σ ≤ chemicalSpeed φ f U_R.1 U_R.2.1 U_R.2.2 (Λfam j U_R.1 U_R.2.1))

/-- Definitional characterization of `IsSaturationLaxShock`. -/
theorem isSaturationLaxShock_def (φ : ℝ) (rw ro rr : EuclideanSpace ℝ (Fin m) → Fin (m + 2) → ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin m) → ℝ) (Λfam : Fin m → ℝ → EuclideanSpace ℝ (Fin m) → ℝ)
    (U_L U_R : StateSpace m) (σ : ℝ) :
    IsSaturationLaxShock φ rw ro rr f Λfam U_L U_R σ ↔
      IsSaturationShock φ rw ro rr f U_L U_R σ ∧
      saturationSpeed φ f U_R.1 U_R.2.1 U_R.2.2 ≤ σ ∧
      σ ≤ saturationSpeed φ f U_L.1 U_L.2.1 U_L.2.2 ∧
      ∀ j : Fin m,
        (chemicalSpeed φ f U_L.1 U_L.2.1 U_L.2.2 (Λfam j U_L.1 U_L.2.1) ≤ σ ∧
          chemicalSpeed φ f U_R.1 U_R.2.1 U_R.2.2 (Λfam j U_R.1 U_R.2.1) ≤ σ) ∨
        (σ ≤ chemicalSpeed φ f U_L.1 U_L.2.1 U_L.2.2 (Λfam j U_L.1 U_L.2.1) ∧
          σ ≤ chemicalSpeed φ f U_R.1 U_R.2.1 U_R.2.2 (Λfam j U_R.1 U_R.2.1)) := by rfl

/-- Family-indexed Lax-admissible chemical shock `\mathcal{H}_{Λ_i}`: `IsChemicalShock`
together with the family-`i` Lax entropy inequalities `λ_{Λ_i}(U_R) ≤ σ ≤ λ_{Λ_i}(U_L)` and
same-side non-crossing of `λ_s` and all remaining chemical families `λ_{Λ_j}` (`j ≠ i`). -/
def IsChemicalLaxShock (φ : ℝ) (rw ro rr : EuclideanSpace ℝ (Fin m) → Fin (m + 2) → ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin m) → ℝ) (Λfam : Fin m → ℝ → EuclideanSpace ℝ (Fin m) → ℝ)
    (i : Fin m) (U_L U_R : StateSpace m) (σ : ℝ) : Prop :=
  IsChemicalShock φ rw ro rr f U_L U_R σ ∧
  chemicalSpeed φ f U_R.1 U_R.2.1 U_R.2.2 (Λfam i U_R.1 U_R.2.1) ≤ σ ∧
  σ ≤ chemicalSpeed φ f U_L.1 U_L.2.1 U_L.2.2 (Λfam i U_L.1 U_L.2.1) ∧
  ((saturationSpeed φ f U_L.1 U_L.2.1 U_L.2.2 ≤ σ ∧
    saturationSpeed φ f U_R.1 U_R.2.1 U_R.2.2 ≤ σ) ∨
   (σ ≤ saturationSpeed φ f U_L.1 U_L.2.1 U_L.2.2 ∧
    σ ≤ saturationSpeed φ f U_R.1 U_R.2.1 U_R.2.2)) ∧
  ∀ j : Fin m, j ≠ i →
    (chemicalSpeed φ f U_L.1 U_L.2.1 U_L.2.2 (Λfam j U_L.1 U_L.2.1) ≤ σ ∧
      chemicalSpeed φ f U_R.1 U_R.2.1 U_R.2.2 (Λfam j U_R.1 U_R.2.1) ≤ σ) ∨
    (σ ≤ chemicalSpeed φ f U_L.1 U_L.2.1 U_L.2.2 (Λfam j U_L.1 U_L.2.1) ∧
      σ ≤ chemicalSpeed φ f U_R.1 U_R.2.1 U_R.2.2 (Λfam j U_R.1 U_R.2.1))

/-- Definitional characterization of `IsChemicalLaxShock`. -/
theorem isChemicalLaxShock_def (φ : ℝ) (rw ro rr : EuclideanSpace ℝ (Fin m) → Fin (m + 2) → ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin m) → ℝ) (Λfam : Fin m → ℝ → EuclideanSpace ℝ (Fin m) → ℝ)
    (i : Fin m) (U_L U_R : StateSpace m) (σ : ℝ) :
    IsChemicalLaxShock φ rw ro rr f Λfam i U_L U_R σ ↔
      IsChemicalShock φ rw ro rr f U_L U_R σ ∧
      chemicalSpeed φ f U_R.1 U_R.2.1 U_R.2.2 (Λfam i U_R.1 U_R.2.1) ≤ σ ∧
      σ ≤ chemicalSpeed φ f U_L.1 U_L.2.1 U_L.2.2 (Λfam i U_L.1 U_L.2.1) ∧
      ((saturationSpeed φ f U_L.1 U_L.2.1 U_L.2.2 ≤ σ ∧
        saturationSpeed φ f U_R.1 U_R.2.1 U_R.2.2 ≤ σ) ∨
       (σ ≤ saturationSpeed φ f U_L.1 U_L.2.1 U_L.2.2 ∧
        σ ≤ saturationSpeed φ f U_R.1 U_R.2.1 U_R.2.2)) ∧
      ∀ j : Fin m, j ≠ i →
        (chemicalSpeed φ f U_L.1 U_L.2.1 U_L.2.2 (Λfam j U_L.1 U_L.2.1) ≤ σ ∧
          chemicalSpeed φ f U_R.1 U_R.2.1 U_R.2.2 (Λfam j U_R.1 U_R.2.1) ≤ σ) ∨
        (σ ≤ chemicalSpeed φ f U_L.1 U_L.2.1 U_L.2.2 (Λfam j U_L.1 U_L.2.1) ∧
          σ ≤ chemicalSpeed φ f U_R.1 U_R.2.1 U_R.2.2 (Λfam j U_R.1 U_R.2.1)) := by rfl

/-- Composite Buckley–Leverett saturation wave `C_s = \mathcal{R}_s ∪ \mathcal{H}_s`: a saturation
rarefaction on `[ξ₀, ξ₁]` from `U_L` to `U_M = γ ξ₁` attached to a characteristic saturation shock
from `U_M` to `U_R` whose shock speed matches `λ_s(U_M)` and satisfies `λ_s(U_R) ≤ σ`. -/
def IsCompositeSaturationWave (φ : ℝ) (rw ro rr : EuclideanSpace ℝ (Fin m) → Fin (m + 2) → ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin m) → ℝ) (U_L U_M U_R : StateSpace m)
    (ξ₀ ξ₁ : ℝ) (γ : ℝ → StateSpace m) (σ : ℝ) : Prop :=
  ξ₀ ≤ ξ₁ ∧ γ ξ₀ = U_L ∧ γ ξ₁ = U_M ∧
  IsSaturationRarefactionCurve φ f (Icc ξ₀ ξ₁) γ ∧
  IsSaturationShock φ rw ro rr f U_M U_R σ ∧
  σ = saturationSpeed φ f U_M.1 U_M.2.1 U_M.2.2 ∧
  saturationSpeed φ f U_R.1 U_R.2.1 U_R.2.2 ≤ σ

/-- Definitional characterization of `IsCompositeSaturationWave`. -/
theorem isCompositeSaturationWave_def (φ : ℝ)
    (rw ro rr : EuclideanSpace ℝ (Fin m) → Fin (m + 2) → ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin m) → ℝ) (U_L U_M U_R : StateSpace m)
    (ξ₀ ξ₁ : ℝ) (γ : ℝ → StateSpace m) (σ : ℝ) :
    IsCompositeSaturationWave φ rw ro rr f U_L U_M U_R ξ₀ ξ₁ γ σ ↔
      ξ₀ ≤ ξ₁ ∧ γ ξ₀ = U_L ∧ γ ξ₁ = U_M ∧
      IsSaturationRarefactionCurve φ f (Icc ξ₀ ξ₁) γ ∧
      IsSaturationShock φ rw ro rr f U_M U_R σ ∧
      σ = saturationSpeed φ f U_M.1 U_M.2.1 U_M.2.2 ∧
      saturationSpeed φ f U_R.1 U_R.2.1 U_R.2.2 ≤ σ := by rfl

@[simp, grind =]
theorem isCompositeSaturationWave_iff (φ : ℝ)
    (rw ro rr : EuclideanSpace ℝ (Fin m) → Fin (m + 2) → ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin m) → ℝ) (U_L U_M U_R : StateSpace m)
    (ξ₀ ξ₁ : ℝ) (γ : ℝ → StateSpace m) (σ : ℝ) :
    IsCompositeSaturationWave φ rw ro rr f U_L U_M U_R ξ₀ ξ₁ γ σ ↔
      ξ₀ ≤ ξ₁ ∧ γ ξ₀ = U_L ∧ γ ξ₁ = U_M ∧
      IsSaturationRarefactionCurve φ f (Icc ξ₀ ξ₁) γ ∧
      IsSaturationShock φ rw ro rr f U_M U_R σ ∧
      σ = saturationSpeed φ f U_M.1 U_M.2.1 U_M.2.2 ∧
      saturationSpeed φ f U_R.1 U_R.2.1 U_R.2.2 ≤ σ := by rfl

/-- Along any composite saturation wave `C_s`, both chemical composition `y` and Darcy velocity
`u` remain invariant from `U_L` through `U_M` to `U_R`. -/
theorem IsCompositeSaturationWave.y_u_eq {φ : ℝ}
    {rw ro rr : EuclideanSpace ℝ (Fin m) → Fin (m + 2) → ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin m) → ℝ} {U_L U_M U_R : StateSpace m}
    {ξ₀ ξ₁ : ℝ} {γ : ℝ → StateSpace m} {σ : ℝ}
    (hC : IsCompositeSaturationWave φ rw ro rr f U_L U_M U_R ξ₀ ξ₁ γ σ) :
    U_R.2.1 = U_L.2.1 ∧ U_R.2.2 = U_L.2.2 := by
  rcases hC with ⟨hle, rfl, rfl, hR, hS, _, _⟩
  exact ⟨hS.2.1.trans (hR.y_const (left_mem_Icc.mpr hle) (right_mem_Icc.mpr hle)),
    hS.2.2.1.trans (hR.u_const (left_mem_Icc.mpr hle) (right_mem_Icc.mpr hle))⟩

/-- Composite chemical wave `C_Λ = \mathcal{R}_Λ ∪ \mathcal{H}_Λ`: a chemical rarefaction on
`[ξ₀, ξ₁]` from `U_L` to `U_M = γ ξ₁` attached to a characteristic chemical shock from `U_M` to
`U_R` whose shock speed matches `λ_Λ(U_M)` and satisfies `λ_Λ(U_R) ≤ σ`. -/
def IsCompositeChemicalWave (φ : ℝ) (rw ro rr : EuclideanSpace ℝ (Fin m) → Fin (m + 2) → ℝ)
    (f Λ : ℝ → EuclideanSpace ℝ (Fin m) → ℝ) (U_L U_M U_R : StateSpace m)
    (ξ₀ ξ₁ : ℝ) (γ : ℝ → StateSpace m) (v : ℝ → Fin m → ℝ) (σ : ℝ) : Prop :=
  ξ₀ ≤ ξ₁ ∧ γ ξ₀ = U_L ∧ γ ξ₁ = U_M ∧
  IsChemicalRarefactionCurve φ rw ro rr f Λ (Icc ξ₀ ξ₁) γ v ∧
  IsChemicalShock φ rw ro rr f U_M U_R σ ∧
  σ = chemicalSpeed φ f U_M.1 U_M.2.1 U_M.2.2 (Λ U_M.1 U_M.2.1) ∧
  chemicalSpeed φ f U_R.1 U_R.2.1 U_R.2.2 (Λ U_R.1 U_R.2.1) ≤ σ

/-- Definitional characterization of `IsCompositeChemicalWave`. -/
theorem isCompositeChemicalWave_def (φ : ℝ)
    (rw ro rr : EuclideanSpace ℝ (Fin m) → Fin (m + 2) → ℝ)
    (f Λ : ℝ → EuclideanSpace ℝ (Fin m) → ℝ) (U_L U_M U_R : StateSpace m)
    (ξ₀ ξ₁ : ℝ) (γ : ℝ → StateSpace m) (v : ℝ → Fin m → ℝ) (σ : ℝ) :
    IsCompositeChemicalWave φ rw ro rr f Λ U_L U_M U_R ξ₀ ξ₁ γ v σ ↔
      ξ₀ ≤ ξ₁ ∧ γ ξ₀ = U_L ∧ γ ξ₁ = U_M ∧
      IsChemicalRarefactionCurve φ rw ro rr f Λ (Icc ξ₀ ξ₁) γ v ∧
      IsChemicalShock φ rw ro rr f U_M U_R σ ∧
      σ = chemicalSpeed φ f U_M.1 U_M.2.1 U_M.2.2 (Λ U_M.1 U_M.2.1) ∧
      chemicalSpeed φ f U_R.1 U_R.2.1 U_R.2.2 (Λ U_R.1 U_R.2.1) ≤ σ := by rfl

@[simp, grind =]
theorem isCompositeChemicalWave_iff (φ : ℝ)
    (rw ro rr : EuclideanSpace ℝ (Fin m) → Fin (m + 2) → ℝ)
    (f Λ : ℝ → EuclideanSpace ℝ (Fin m) → ℝ) (U_L U_M U_R : StateSpace m)
    (ξ₀ ξ₁ : ℝ) (γ : ℝ → StateSpace m) (v : ℝ → Fin m → ℝ) (σ : ℝ) :
    IsCompositeChemicalWave φ rw ro rr f Λ U_L U_M U_R ξ₀ ξ₁ γ v σ ↔
      ξ₀ ≤ ξ₁ ∧ γ ξ₀ = U_L ∧ γ ξ₁ = U_M ∧
      IsChemicalRarefactionCurve φ rw ro rr f Λ (Icc ξ₀ ξ₁) γ v ∧
      IsChemicalShock φ rw ro rr f U_M U_R σ ∧
      σ = chemicalSpeed φ f U_M.1 U_M.2.1 U_M.2.2 (Λ U_M.1 U_M.2.1) ∧
      chemicalSpeed φ f U_R.1 U_R.2.1 U_R.2.2 (Λ U_R.1 U_R.2.1) ≤ σ := by rfl

/-- Characteristic speed interval `[σMin, σMax]` and state transition for an elementary wave step
of family `WaveFamily m` and kind `WaveKind` from left state `U_L` to right state `U_R`. -/
def IsElementaryWave (φ : ℝ) (rw ro rr : EuclideanSpace ℝ (Fin m) → Fin (m + 2) → ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin m) → ℝ) (Λfam : Fin m → ℝ → EuclideanSpace ℝ (Fin m) → ℝ)
    (fam : WaveFamily m) (kind : WaveKind) (U_L U_R : StateSpace m) (σMin σMax : ℝ) : Prop :=
  match kind, fam with
  | .constant, _ => U_R = U_L ∧ σMin ≤ σMax
  | .rarefaction, .saturation =>
    ∃ ξ₀ ξ₁ γ, ξ₀ < ξ₁ ∧ γ ξ₀ = U_L ∧ γ ξ₁ = U_R ∧
      IsSaturationRarefactionCurve φ f (Icc ξ₀ ξ₁) γ ∧
      σMin = saturationSpeed φ f U_L.1 U_L.2.1 U_L.2.2 ∧
      σMax = saturationSpeed φ f U_R.1 U_R.2.1 U_R.2.2
  | .rarefaction, .chemical i =>
    ∃ ξ₀ ξ₁ γ v, ξ₀ < ξ₁ ∧ γ ξ₀ = U_L ∧ γ ξ₁ = U_R ∧
      IsChemicalRarefactionCurve φ rw ro rr f (Λfam i) (Icc ξ₀ ξ₁) γ v ∧
      σMin = chemicalSpeed φ f U_L.1 U_L.2.1 U_L.2.2 (Λfam i U_L.1 U_L.2.1) ∧
      σMax = chemicalSpeed φ f U_R.1 U_R.2.1 U_R.2.2 (Λfam i U_R.1 U_R.2.1)
  | .contact, .saturation =>
    ∃ ξ₀ ξ₁ γ, ξ₀ < ξ₁ ∧ U_L ≠ U_R ∧ γ ξ₀ = U_L ∧ γ ξ₁ = U_R ∧
      IsSaturationContactCurve φ f (Icc ξ₀ ξ₁) γ σMin ∧ σMin = σMax
  | .contact, .chemical i =>
    ∃ ξ₀ ξ₁ γ v, ξ₀ < ξ₁ ∧ U_L ≠ U_R ∧ γ ξ₀ = U_L ∧ γ ξ₁ = U_R ∧
      IsChemicalContactCurve φ rw ro rr f (Λfam i) (Icc ξ₀ ξ₁) γ v σMin ∧ σMin = σMax
  | .shock, .saturation =>
    σMin = σMax ∧ IsSaturationLaxShock φ rw ro rr f Λfam U_L U_R σMin
  | .shock, .chemical i =>
    σMin = σMax ∧ IsChemicalLaxShock φ rw ro rr f Λfam i U_L U_R σMin
  | .composite, .saturation =>
    ∃ U_M ξ₀ ξ₁ γ, IsCompositeSaturationWave φ rw ro rr f U_L U_M U_R ξ₀ ξ₁ γ σMax ∧
      σMin = saturationSpeed φ f U_L.1 U_L.2.1 U_L.2.2
  | .composite, .chemical i =>
    ∃ U_M ξ₀ ξ₁ γ v,
      IsCompositeChemicalWave φ rw ro rr f (Λfam i) U_L U_M U_R ξ₀ ξ₁ γ v σMax ∧
      σMin = chemicalSpeed φ f U_L.1 U_L.2.1 U_L.2.2 (Λfam i U_L.1 U_L.2.1)

/-- Definitional case decomposition of `IsElementaryWave`. -/
theorem isElementaryWave_def (φ : ℝ)
    (rw ro rr : EuclideanSpace ℝ (Fin m) → Fin (m + 2) → ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin m) → ℝ) (Λfam : Fin m → ℝ → EuclideanSpace ℝ (Fin m) → ℝ)
    (fam : WaveFamily m) (kind : WaveKind) (U_L U_R : StateSpace m) (σMin σMax : ℝ) :
    IsElementaryWave φ rw ro rr f Λfam fam kind U_L U_R σMin σMax ↔
      match kind, fam with
      | .constant, _ => U_R = U_L ∧ σMin ≤ σMax
      | .rarefaction, .saturation =>
        ∃ ξ₀ ξ₁ γ, ξ₀ < ξ₁ ∧ γ ξ₀ = U_L ∧ γ ξ₁ = U_R ∧
          IsSaturationRarefactionCurve φ f (Icc ξ₀ ξ₁) γ ∧
          σMin = saturationSpeed φ f U_L.1 U_L.2.1 U_L.2.2 ∧
          σMax = saturationSpeed φ f U_R.1 U_R.2.1 U_R.2.2
      | .rarefaction, .chemical i =>
        ∃ ξ₀ ξ₁ γ v, ξ₀ < ξ₁ ∧ γ ξ₀ = U_L ∧ γ ξ₁ = U_R ∧
          IsChemicalRarefactionCurve φ rw ro rr f (Λfam i) (Icc ξ₀ ξ₁) γ v ∧
          σMin = chemicalSpeed φ f U_L.1 U_L.2.1 U_L.2.2 (Λfam i U_L.1 U_L.2.1) ∧
          σMax = chemicalSpeed φ f U_R.1 U_R.2.1 U_R.2.2 (Λfam i U_R.1 U_R.2.1)
      | .contact, .saturation =>
        ∃ ξ₀ ξ₁ γ, ξ₀ < ξ₁ ∧ U_L ≠ U_R ∧ γ ξ₀ = U_L ∧ γ ξ₁ = U_R ∧
          IsSaturationContactCurve φ f (Icc ξ₀ ξ₁) γ σMin ∧ σMin = σMax
      | .contact, .chemical i =>
        ∃ ξ₀ ξ₁ γ v, ξ₀ < ξ₁ ∧ U_L ≠ U_R ∧ γ ξ₀ = U_L ∧ γ ξ₁ = U_R ∧
          IsChemicalContactCurve φ rw ro rr f (Λfam i) (Icc ξ₀ ξ₁) γ v σMin ∧ σMin = σMax
      | .shock, .saturation =>
        σMin = σMax ∧ IsSaturationLaxShock φ rw ro rr f Λfam U_L U_R σMin
      | .shock, .chemical i =>
        σMin = σMax ∧ IsChemicalLaxShock φ rw ro rr f Λfam i U_L U_R σMin
      | .composite, .saturation =>
        ∃ U_M ξ₀ ξ₁ γ, IsCompositeSaturationWave φ rw ro rr f U_L U_M U_R ξ₀ ξ₁ γ σMax ∧
          σMin = saturationSpeed φ f U_L.1 U_L.2.1 U_L.2.2
      | .composite, .chemical i =>
        ∃ U_M ξ₀ ξ₁ γ v,
          IsCompositeChemicalWave φ rw ro rr f (Λfam i) U_L U_M U_R ξ₀ ξ₁ γ v σMax ∧
          σMin = chemicalSpeed φ f U_L.1 U_L.2.1 U_L.2.2 (Λfam i U_L.1 U_L.2.1) := by rfl

/-- A constant-state wave step preserves `U_R = U_L` and `σMin ≤ σMax`. -/
@[simp, grind =]
theorem isElementaryWave_constant_iff (φ : ℝ)
    (rw ro rr : EuclideanSpace ℝ (Fin m) → Fin (m + 2) → ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin m) → ℝ) (Λfam : Fin m → ℝ → EuclideanSpace ℝ (Fin m) → ℝ)
    (fam : WaveFamily m) (U_L U_R : StateSpace m) (σMin σMax : ℝ) :
    IsElementaryWave φ rw ro rr f Λfam fam .constant U_L U_R σMin σMax ↔
      U_R = U_L ∧ σMin ≤ σMax := by
  cases fam <;> rfl

/-- Simp characterization of a saturation rarefaction elementary wave step. -/
@[simp, grind =]
theorem isElementaryWave_saturation_rarefaction_iff (φ : ℝ)
    (rw ro rr : EuclideanSpace ℝ (Fin m) → Fin (m + 2) → ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin m) → ℝ) (Λfam : Fin m → ℝ → EuclideanSpace ℝ (Fin m) → ℝ)
    (U_L U_R : StateSpace m) (σMin σMax : ℝ) :
    IsElementaryWave φ rw ro rr f Λfam .saturation .rarefaction U_L U_R σMin σMax ↔
      ∃ ξ₀ ξ₁ γ, ξ₀ < ξ₁ ∧ γ ξ₀ = U_L ∧ γ ξ₁ = U_R ∧
        IsSaturationRarefactionCurve φ f (Icc ξ₀ ξ₁) γ ∧
        σMin = saturationSpeed φ f U_L.1 U_L.2.1 U_L.2.2 ∧
        σMax = saturationSpeed φ f U_R.1 U_R.2.1 U_R.2.2 := by rfl

/-- Simp characterization of a chemical rarefaction elementary wave step. -/
@[simp, grind =]
theorem isElementaryWave_chemical_rarefaction_iff (φ : ℝ)
    (rw ro rr : EuclideanSpace ℝ (Fin m) → Fin (m + 2) → ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin m) → ℝ) (Λfam : Fin m → ℝ → EuclideanSpace ℝ (Fin m) → ℝ)
    (i : Fin m) (U_L U_R : StateSpace m) (σMin σMax : ℝ) :
    IsElementaryWave φ rw ro rr f Λfam (.chemical i) .rarefaction U_L U_R σMin σMax ↔
      ∃ ξ₀ ξ₁ γ v, ξ₀ < ξ₁ ∧ γ ξ₀ = U_L ∧ γ ξ₁ = U_R ∧
        IsChemicalRarefactionCurve φ rw ro rr f (Λfam i) (Icc ξ₀ ξ₁) γ v ∧
        σMin = chemicalSpeed φ f U_L.1 U_L.2.1 U_L.2.2 (Λfam i U_L.1 U_L.2.1) ∧
        σMax = chemicalSpeed φ f U_R.1 U_R.2.1 U_R.2.2 (Λfam i U_R.1 U_R.2.1) := by rfl

/-- Characterization of a saturation contact elementary wave step. -/
theorem isElementaryWave_saturation_contact_iff (φ : ℝ)
    (rw ro rr : EuclideanSpace ℝ (Fin m) → Fin (m + 2) → ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin m) → ℝ) (Λfam : Fin m → ℝ → EuclideanSpace ℝ (Fin m) → ℝ)
    (U_L U_R : StateSpace m) (σMin σMax : ℝ) :
    IsElementaryWave φ rw ro rr f Λfam .saturation .contact U_L U_R σMin σMax ↔
      ∃ ξ₀ ξ₁ γ, ξ₀ < ξ₁ ∧ U_L ≠ U_R ∧ γ ξ₀ = U_L ∧ γ ξ₁ = U_R ∧
        IsSaturationContactCurve φ f (Icc ξ₀ ξ₁) γ σMin ∧ σMin = σMax := by rfl

/-- Characterization of a chemical contact elementary wave step. -/
theorem isElementaryWave_chemical_contact_iff (φ : ℝ)
    (rw ro rr : EuclideanSpace ℝ (Fin m) → Fin (m + 2) → ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin m) → ℝ) (Λfam : Fin m → ℝ → EuclideanSpace ℝ (Fin m) → ℝ)
    (i : Fin m) (U_L U_R : StateSpace m) (σMin σMax : ℝ) :
    IsElementaryWave φ rw ro rr f Λfam (.chemical i) .contact U_L U_R σMin σMax ↔
      ∃ ξ₀ ξ₁ γ v, ξ₀ < ξ₁ ∧ U_L ≠ U_R ∧ γ ξ₀ = U_L ∧ γ ξ₁ = U_R ∧
        IsChemicalContactCurve φ rw ro rr f (Λfam i) (Icc ξ₀ ξ₁) γ v σMin ∧
        σMin = σMax := by rfl

/-- Simp characterization of a saturation shock elementary wave step. -/
@[simp, grind =]
theorem isElementaryWave_saturation_shock_iff (φ : ℝ)
    (rw ro rr : EuclideanSpace ℝ (Fin m) → Fin (m + 2) → ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin m) → ℝ) (Λfam : Fin m → ℝ → EuclideanSpace ℝ (Fin m) → ℝ)
    (U_L U_R : StateSpace m) (σMin σMax : ℝ) :
    IsElementaryWave φ rw ro rr f Λfam .saturation .shock U_L U_R σMin σMax ↔
      σMin = σMax ∧ IsSaturationLaxShock φ rw ro rr f Λfam U_L U_R σMin := by rfl

/-- Simp characterization of a chemical shock elementary wave step. -/
@[simp, grind =]
theorem isElementaryWave_chemical_shock_iff (φ : ℝ)
    (rw ro rr : EuclideanSpace ℝ (Fin m) → Fin (m + 2) → ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin m) → ℝ) (Λfam : Fin m → ℝ → EuclideanSpace ℝ (Fin m) → ℝ)
    (i : Fin m) (U_L U_R : StateSpace m) (σMin σMax : ℝ) :
    IsElementaryWave φ rw ro rr f Λfam (.chemical i) .shock U_L U_R σMin σMax ↔
      σMin = σMax ∧ IsChemicalLaxShock φ rw ro rr f Λfam i U_L U_R σMin := by rfl

/-- Simp characterization of a composite saturation elementary wave step. -/
@[simp, grind =]
theorem isElementaryWave_saturation_composite_iff (φ : ℝ)
    (rw ro rr : EuclideanSpace ℝ (Fin m) → Fin (m + 2) → ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin m) → ℝ) (Λfam : Fin m → ℝ → EuclideanSpace ℝ (Fin m) → ℝ)
    (U_L U_R : StateSpace m) (σMin σMax : ℝ) :
    IsElementaryWave φ rw ro rr f Λfam .saturation .composite U_L U_R σMin σMax ↔
      ∃ U_M ξ₀ ξ₁ γ, IsCompositeSaturationWave φ rw ro rr f U_L U_M U_R ξ₀ ξ₁ γ σMax ∧
        σMin = saturationSpeed φ f U_L.1 U_L.2.1 U_L.2.2 := by rfl

/-- Simp characterization of a composite chemical elementary wave step. -/
@[simp, grind =]
theorem isElementaryWave_chemical_composite_iff (φ : ℝ)
    (rw ro rr : EuclideanSpace ℝ (Fin m) → Fin (m + 2) → ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin m) → ℝ) (Λfam : Fin m → ℝ → EuclideanSpace ℝ (Fin m) → ℝ)
    (i : Fin m) (U_L U_R : StateSpace m) (σMin σMax : ℝ) :
    IsElementaryWave φ rw ro rr f Λfam (.chemical i) .composite U_L U_R σMin σMax ↔
      ∃ U_M ξ₀ ξ₁ γ v,
        IsCompositeChemicalWave φ rw ro rr f (Λfam i) U_L U_M U_R ξ₀ ξ₁ γ v σMax ∧
        σMin = chemicalSpeed φ f U_L.1 U_L.2.1 U_L.2.2 (Λfam i U_L.1 U_L.2.1) := by rfl

/-- Every elementary wave step satisfies internal wave-speed ordering `σMin ≤ σMax`. -/
theorem IsElementaryWave.speed_le {φ : ℝ}
    {rw ro rr : EuclideanSpace ℝ (Fin m) → Fin (m + 2) → ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin m) → ℝ} {Λfam : Fin m → ℝ → EuclideanSpace ℝ (Fin m) → ℝ}
    {fam : WaveFamily m} {kind : WaveKind} {U_L U_R : StateSpace m} {σMin σMax : ℝ}
    (hw : IsElementaryWave φ rw ro rr f Λfam fam kind U_L U_R σMin σMax) :
    σMin ≤ σMax := by
  cases kind <;> cases fam
  · exact hw.2
  · exact hw.2
  · rcases hw with ⟨ξ₀, ξ₁, γ, hlt, rfl, rfl, hγ, rfl, rfl⟩
    rw [isSaturationRarefactionCurve_iff] at hγ
    exact hγ.2.2.monotoneOn (left_mem_Icc.mpr hlt.le) (right_mem_Icc.mpr hlt.le) hlt.le
  · rcases hw with ⟨ξ₀, ξ₁, γ, v, hlt, rfl, rfl, hγ, rfl, rfl⟩
    rw [isChemicalRarefactionCurve_iff] at hγ
    exact hγ.2.2.2.monotoneOn (left_mem_Icc.mpr hlt.le) (right_mem_Icc.mpr hlt.le) hlt.le
  · rcases hw with ⟨_, _, _, _, _, _, _, _, heq⟩
    exact heq.le
  · rcases hw with ⟨_, _, _, _, _, _, _, _, _, heq⟩
    exact heq.le
  · exact hw.1.le
  · exact hw.1.le
  · rcases hw with ⟨U_M, ξ₀, ξ₁, γ, ⟨hle, rfl, rfl, hR, _, hσ, _⟩, rfl⟩
    rw [isSaturationRarefactionCurve_iff] at hR
    exact hσ ▸ hR.2.2.monotoneOn (left_mem_Icc.mpr hle) (right_mem_Icc.mpr hle) hle
  · rcases hw with ⟨U_M, ξ₀, ξ₁, γ, v, ⟨hle, rfl, rfl, hR, _, hσ, _⟩, rfl⟩
    rw [isChemicalRarefactionCurve_iff] at hR
    exact hσ ▸ hR.2.2.2.monotoneOn (left_mem_Icc.mpr hle) (right_mem_Icc.mpr hle) hle

/-- Along any saturation rarefaction wave `IsElementaryWave ... .saturation .rarefaction`, both
chemical composition `y` and Darcy velocity `u` are invariant (`U_R.2.1 = U_L.2.1` and
`U_R.2.2 = U_L.2.2`). -/
theorem isElementaryWave_saturation_rarefaction_y_u_eq {φ : ℝ}
    {rw ro rr : EuclideanSpace ℝ (Fin m) → Fin (m + 2) → ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin m) → ℝ} {Λfam : Fin m → ℝ → EuclideanSpace ℝ (Fin m) → ℝ}
    {U_L U_R : StateSpace m} {σMin σMax : ℝ}
    (hw : IsElementaryWave φ rw ro rr f Λfam .saturation .rarefaction U_L U_R σMin σMax) :
    U_R.2.1 = U_L.2.1 ∧ U_R.2.2 = U_L.2.2 := by
  rcases hw with ⟨ξ₀, ξ₁, γ, hlt, rfl, rfl, hγ, _, _⟩
  exact ⟨hγ.y_const (left_mem_Icc.mpr hlt.le) (right_mem_Icc.mpr hlt.le),
    hγ.u_const (left_mem_Icc.mpr hlt.le) (right_mem_Icc.mpr hlt.le)⟩

/-- Along any saturation contact wave `IsElementaryWave ... .saturation .contact`, both
chemical composition `y` and Darcy velocity `u` are invariant. -/
theorem isElementaryWave_saturation_contact_y_u_eq {φ : ℝ}
    {rw ro rr : EuclideanSpace ℝ (Fin m) → Fin (m + 2) → ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin m) → ℝ} {Λfam : Fin m → ℝ → EuclideanSpace ℝ (Fin m) → ℝ}
    {U_L U_R : StateSpace m} {σMin σMax : ℝ}
    (hw : IsElementaryWave φ rw ro rr f Λfam .saturation .contact U_L U_R σMin σMax) :
    U_R.2.1 = U_L.2.1 ∧ U_R.2.2 = U_L.2.2 := by
  rcases hw with ⟨ξ₀, ξ₁, γ, hlt, _, rfl, rfl, hγ, _⟩
  exact ⟨hγ.y_const (left_mem_Icc.mpr hlt.le) (right_mem_Icc.mpr hlt.le),
    hγ.u_const (left_mem_Icc.mpr hlt.le) (right_mem_Icc.mpr hlt.le)⟩

/-- Along any composite saturation wave step `IsElementaryWave ... .saturation .composite`, both
chemical composition `y` and Darcy velocity `u` are invariant. -/
theorem isElementaryWave_saturation_composite_y_u_eq {φ : ℝ}
    {rw ro rr : EuclideanSpace ℝ (Fin m) → Fin (m + 2) → ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin m) → ℝ} {Λfam : Fin m → ℝ → EuclideanSpace ℝ (Fin m) → ℝ}
    {U_L U_R : StateSpace m} {σMin σMax : ℝ}
    (hw : IsElementaryWave φ rw ro rr f Λfam .saturation .composite U_L U_R σMin σMax) :
    U_R.2.1 = U_L.2.1 ∧ U_R.2.2 = U_L.2.2 := by
  rcases hw with ⟨_, _, _, _, hC, _⟩
  exact hC.y_u_eq

/-- Ordered two-wave collision/overtaking configuration `U_L --(w₁)--> U_M --(w₂)--> U_R` where the
leading edge of the left wave `w₁` travels strictly faster than the trailing edge of the right wave
`w₂` (`σ₂Min < σ₁Max`), causing an interaction in forward time (exact negation of geometrical
compatibility `σ₁Max ≤ σ₂Min`). -/
def IsWaveInteraction (φ : ℝ) (rw ro rr : EuclideanSpace ℝ (Fin m) → Fin (m + 2) → ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin m) → ℝ) (Λfam : Fin m → ℝ → EuclideanSpace ℝ (Fin m) → ℝ)
    (fam₁ : WaveFamily m) (kind₁ : WaveKind) (fam₂ : WaveFamily m) (kind₂ : WaveKind)
    (U_L U_M U_R : StateSpace m) (σ₁Min σ₁Max σ₂Min σ₂Max : ℝ) : Prop :=
  IsElementaryWave φ rw ro rr f Λfam fam₁ kind₁ U_L U_M σ₁Min σ₁Max ∧
  IsElementaryWave φ rw ro rr f Λfam fam₂ kind₂ U_M U_R σ₂Min σ₂Max ∧
  σ₂Min < σ₁Max

/-- Definitional characterization of `IsWaveInteraction`. -/
theorem isWaveInteraction_def (φ : ℝ)
    (rw ro rr : EuclideanSpace ℝ (Fin m) → Fin (m + 2) → ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin m) → ℝ) (Λfam : Fin m → ℝ → EuclideanSpace ℝ (Fin m) → ℝ)
    (fam₁ : WaveFamily m) (kind₁ : WaveKind) (fam₂ : WaveFamily m) (kind₂ : WaveKind)
    (U_L U_M U_R : StateSpace m) (σ₁Min σ₁Max σ₂Min σ₂Max : ℝ) :
    IsWaveInteraction φ rw ro rr f Λfam fam₁ kind₁ fam₂ kind₂ U_L U_M U_R
        σ₁Min σ₁Max σ₂Min σ₂Max ↔
      IsElementaryWave φ rw ro rr f Λfam fam₁ kind₁ U_L U_M σ₁Min σ₁Max ∧
      IsElementaryWave φ rw ro rr f Λfam fam₂ kind₂ U_M U_R σ₂Min σ₂Max ∧
      σ₂Min < σ₁Max := by rfl

@[simp, grind =]
theorem isWaveInteraction_iff (φ : ℝ)
    (rw ro rr : EuclideanSpace ℝ (Fin m) → Fin (m + 2) → ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin m) → ℝ) (Λfam : Fin m → ℝ → EuclideanSpace ℝ (Fin m) → ℝ)
    (fam₁ : WaveFamily m) (kind₁ : WaveKind) (fam₂ : WaveFamily m) (kind₂ : WaveKind)
    (U_L U_M U_R : StateSpace m) (σ₁Min σ₁Max σ₂Min σ₂Max : ℝ) :
    IsWaveInteraction φ rw ro rr f Λfam fam₁ kind₁ fam₂ kind₂ U_L U_M U_R
        σ₁Min σ₁Max σ₂Min σ₂Max ↔
      IsElementaryWave φ rw ro rr f Λfam fam₁ kind₁ U_L U_M σ₁Min σ₁Max ∧
      IsElementaryWave φ rw ro rr f Λfam fam₂ kind₂ U_M U_R σ₂Min σ₂Max ∧
      σ₂Min < σ₁Max := by rfl

/-- Every `IsWaveInteraction` violates the geometrical compatibility condition `σ₁Max ≤ σ₂Min`. -/
theorem IsWaveInteraction.not_compatible {φ : ℝ}
    {rw ro rr : EuclideanSpace ℝ (Fin m) → Fin (m + 2) → ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin m) → ℝ} {Λfam : Fin m → ℝ → EuclideanSpace ℝ (Fin m) → ℝ}
    {fam₁ : WaveFamily m} {kind₁ : WaveKind} {fam₂ : WaveFamily m} {kind₂ : WaveKind}
    {U_L U_M U_R : StateSpace m} {σ₁Min σ₁Max σ₂Min σ₂Max : ℝ}
    (h : IsWaveInteraction φ rw ro rr f Λfam fam₁ kind₁ fam₂ kind₂ U_L U_M U_R
      σ₁Min σ₁Max σ₂Min σ₂Max) : ¬ (σ₁Max ≤ σ₂Min) :=
  not_le_of_gt h.2.2

/-- Collision between two elementary waves belonging to distinct characteristic families
(`fam₁ ≠ fam₂`) with non-constant wave kinds (`shock` or `rarefaction`). -/
def IsDistinctFamilyCollision (fam₁ : WaveFamily m) (kind₁ : WaveKind)
    (fam₂ : WaveFamily m) (kind₂ : WaveKind) : Prop :=
  fam₁ ≠ fam₂ ∧ (kind₁ = .shock ∨ kind₁ = .rarefaction) ∧
    (kind₂ = .shock ∨ kind₂ = .rarefaction)

/-- Definitional characterization of `IsDistinctFamilyCollision`. -/
theorem isDistinctFamilyCollision_def (fam₁ : WaveFamily m) (kind₁ : WaveKind)
    (fam₂ : WaveFamily m) (kind₂ : WaveKind) :
    IsDistinctFamilyCollision fam₁ kind₁ fam₂ kind₂ ↔
      fam₁ ≠ fam₂ ∧ (kind₁ = .shock ∨ kind₁ = .rarefaction) ∧
        (kind₂ = .shock ∨ kind₂ = .rarefaction) := by rfl

@[simp, grind =]
theorem isDistinctFamilyCollision_iff (fam₁ : WaveFamily m) (kind₁ : WaveKind)
    (fam₂ : WaveFamily m) (kind₂ : WaveKind) :
    IsDistinctFamilyCollision fam₁ kind₁ fam₂ kind₂ ↔
      fam₁ ≠ fam₂ ∧ (kind₁ = .shock ∨ kind₁ = .rarefaction) ∧
        (kind₂ = .shock ∨ kind₂ = .rarefaction) := by rfl

/-- Every distinct-family shock/rarefaction collision pair (`\mathcal{H}_s \mathcal{H}_{Λ_i}`,
`\mathcal{H}_{Λ_i} \mathcal{H}_{Λ_j}`, `\mathcal{R}_s \mathcal{R}_{Λ_i}`,
`\mathcal{R}_{Λ_i} \mathcal{R}_{Λ_j}`, `\mathcal{R}_s \mathcal{H}_{Λ_i}`,
`\mathcal{R}_{Λ_i} \mathcal{H}_{Λ_j}`, `\mathcal{H}_s \mathcal{R}_{Λ_i}`,
`\mathcal{H}_{Λ_i} \mathcal{R}_{Λ_j}` for `i ≠ j`) satisfies `IsDistinctFamilyCollision`. -/
theorem isDistinctFamilyCollision_cases {i j : Fin m} (hij : i ≠ j) :
    IsDistinctFamilyCollision (WaveFamily.saturation : WaveFamily m) .shock (.chemical i)
      .shock ∧
    IsDistinctFamilyCollision (WaveFamily.chemical i) .shock (.chemical j) .shock ∧
    IsDistinctFamilyCollision (WaveFamily.saturation : WaveFamily m) .rarefaction (.chemical i)
      .rarefaction ∧
    IsDistinctFamilyCollision (WaveFamily.chemical i) .rarefaction (.chemical j) .rarefaction ∧
    IsDistinctFamilyCollision (WaveFamily.saturation : WaveFamily m) .rarefaction (.chemical i)
      .shock ∧
    IsDistinctFamilyCollision (WaveFamily.chemical i) .rarefaction (.chemical j) .shock ∧
    IsDistinctFamilyCollision (WaveFamily.saturation : WaveFamily m) .shock (.chemical i)
      .rarefaction ∧
    IsDistinctFamilyCollision (WaveFamily.chemical i) .shock (.chemical j) .rarefaction := by
  refine ⟨⟨by simp, Or.inl rfl, Or.inl rfl⟩,
    ⟨fun h ↦ hij (WaveFamily.chemical.inj h), Or.inl rfl, Or.inl rfl⟩,
    ⟨by simp, Or.inr rfl, Or.inr rfl⟩,
    ⟨fun h ↦ hij (WaveFamily.chemical.inj h), Or.inr rfl, Or.inr rfl⟩,
    ⟨by simp, Or.inr rfl, Or.inl rfl⟩,
    ⟨fun h ↦ hij (WaveFamily.chemical.inj h), Or.inr rfl, Or.inl rfl⟩,
    ⟨by simp, Or.inl rfl, Or.inr rfl⟩,
    ⟨fun h ↦ hij (WaveFamily.chemical.inj h), Or.inl rfl, Or.inr rfl⟩⟩

/-- Overtaking between two elementary waves of the same characteristic family or a mixed
saturation/chemical shock-versus-rarefaction pair (`kind₁ ≠ kind₂`) with non-constant wave kinds
(`shock` or `rarefaction`). -/
def IsSameFamilyOvertaking (fam₁ : WaveFamily m) (kind₁ : WaveKind)
    (fam₂ : WaveFamily m) (kind₂ : WaveKind) : Prop :=
  (kind₁ = .shock ∨ kind₁ = .rarefaction) ∧ (kind₂ = .shock ∨ kind₂ = .rarefaction) ∧
    (fam₁ = fam₂ ∨ (kind₁ ≠ kind₂ ∧ ∃ i, (fam₁ = .saturation ∧ fam₂ = .chemical i) ∨
      (fam₁ = .chemical i ∧ fam₂ = .saturation)))

/-- Definitional characterization of `IsSameFamilyOvertaking`. -/
theorem isSameFamilyOvertaking_def (fam₁ : WaveFamily m) (kind₁ : WaveKind)
    (fam₂ : WaveFamily m) (kind₂ : WaveKind) :
    IsSameFamilyOvertaking fam₁ kind₁ fam₂ kind₂ ↔
      (kind₁ = .shock ∨ kind₁ = .rarefaction) ∧ (kind₂ = .shock ∨ kind₂ = .rarefaction) ∧
        (fam₁ = fam₂ ∨ (kind₁ ≠ kind₂ ∧ ∃ i, (fam₁ = .saturation ∧ fam₂ = .chemical i) ∨
          (fam₁ = .chemical i ∧ fam₂ = .saturation))) := by rfl

@[simp, grind =]
theorem isSameFamilyOvertaking_iff (fam₁ : WaveFamily m) (kind₁ : WaveKind)
    (fam₂ : WaveFamily m) (kind₂ : WaveKind) :
    IsSameFamilyOvertaking fam₁ kind₁ fam₂ kind₂ ↔
      (kind₁ = .shock ∨ kind₁ = .rarefaction) ∧ (kind₂ = .shock ∨ kind₂ = .rarefaction) ∧
        (fam₁ = fam₂ ∨ (kind₁ ≠ kind₂ ∧ ∃ i, (fam₁ = .saturation ∧ fam₂ = .chemical i) ∨
          (fam₁ = .chemical i ∧ fam₂ = .saturation))) := by rfl

/-- Every overtaking pair (`\mathcal{H}_{Λ_i}\mathcal{H}_{Λ_i}`, `\mathcal{H}_s\mathcal{H}_s`,
`\mathcal{H}_{Λ_i}\mathcal{R}_s`, `\mathcal{R}_{Λ_i}\mathcal{H}_s`,
`\mathcal{R}_{Λ_i}\mathcal{H}_{Λ_i}`, `\mathcal{R}_s\mathcal{H}_s`, `\mathcal{R}_s\mathcal{R}_s`)
in exact left-to-right wave order satisfies `IsSameFamilyOvertaking`. -/
theorem isSameFamilyOvertaking_cases (i : Fin m) :
    IsSameFamilyOvertaking (WaveFamily.chemical i) .shock (.chemical i) .shock ∧
    IsSameFamilyOvertaking (WaveFamily.saturation : WaveFamily m) .shock .saturation .shock ∧
    IsSameFamilyOvertaking (WaveFamily.chemical i) .shock .saturation .rarefaction ∧
    IsSameFamilyOvertaking (WaveFamily.chemical i) .rarefaction .saturation .shock ∧
    IsSameFamilyOvertaking (WaveFamily.chemical i) .rarefaction (.chemical i) .shock ∧
    IsSameFamilyOvertaking (WaveFamily.saturation : WaveFamily m) .rarefaction .saturation
      .shock ∧
    IsSameFamilyOvertaking (WaveFamily.saturation : WaveFamily m) .rarefaction .saturation
      .rarefaction :=
  ⟨⟨Or.inl rfl, Or.inl rfl, Or.inl rfl⟩,
    ⟨Or.inl rfl, Or.inl rfl, Or.inl rfl⟩,
    ⟨Or.inl rfl, Or.inr rfl, Or.inr ⟨by decide, i, Or.inr ⟨rfl, rfl⟩⟩⟩,
    ⟨Or.inr rfl, Or.inl rfl, Or.inr ⟨by decide, i, Or.inr ⟨rfl, rfl⟩⟩⟩,
    ⟨Or.inr rfl, Or.inl rfl, Or.inl rfl⟩,
    ⟨Or.inr rfl, Or.inl rfl, Or.inl rfl⟩,
    ⟨Or.inr rfl, Or.inr rfl, Or.inl rfl⟩⟩

/-- At the linearly degenerate boundary eigenvalue `Λ = 0` with a conserved water-phase tracer,
every differentiable characteristic integral curve has zero directional speed derivative within
`I`, precluding strict speed monotonicity and reducing the field to a constant-speed contact. -/
theorem chemicalSpeed_zero_deriv_eq_zero_along_curve {φ : ℝ}
    {rw ro rr : EuclideanSpace ℝ (Fin m) → Fin (m + 2) → ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin m) → ℝ} {I : Set ℝ}
    {γ : ℝ → StateSpace m} {dγ : StateSpace m} {ξ : ℝ} {j : Fin (m + 2)}
    (hγ : HasDerivWithinAt γ dγ I ξ) (huniq : UniqueDiffWithinAt ℝ I ξ)
    (hro : ro (γ ξ).2.1 j = 0)
    (hdro : fderiv ℝ (fun z ↦ ro z j) (γ ξ).2.1 = 0)
    (hrw : rw (γ ξ).2.1 j ≠ 0)
    (hdrr : fderiv ℝ (fun z ↦ rr z j) (γ ξ).2.1 = 0)
    (hφ : φ ≠ 0) (hs : (γ ξ).1 ≠ 0)
    (hf : DifferentiableAt ℝ (Function.uncurry f) ((γ ξ).1, (γ ξ).2.1))
    (hpencil : pencilMatrix φ rw ro rr f (γ ξ).1 (γ ξ).2.1 (γ ξ).2.2
        (chemicalSpeed φ f (γ ξ).1 (γ ξ).2.1 (γ ξ).2.2 0) *ᵥ
      stateVec dγ.1 dγ.2.1 dγ.2.2 = 0) :
    derivWithin (fun t ↦ chemicalSpeed φ f (γ t).1 (γ t).2.1 (γ t).2.2 0) I ξ = 0 := by
  have hspec : DifferentiableAt ℝ (fun p : StateSpace m ↦
      chemicalSpeed φ f p.1 p.2.1 p.2.2 0) (γ ξ) := by
    have hf_comp : DifferentiableAt ℝ (fun p : StateSpace m ↦ f p.1 p.2.1) (γ ξ) := by
      change DifferentiableAt ℝ (Function.uncurry f ∘ fun p : StateSpace m ↦ (p.1, p.2.1)) (γ ξ)
      exact hf.comp (γ ξ)
        (differentiableAt_fst.prodMk (differentiableAt_fst.comp (γ ξ) differentiableAt_snd))
    have hnum : DifferentiableAt ℝ (fun p : StateSpace m ↦ p.2.2 * f p.1 p.2.1) (γ ξ) :=
      (differentiableAt_snd.comp (γ ξ) differentiableAt_snd).mul hf_comp
    have hden : DifferentiableAt ℝ (fun p : StateSpace m ↦ φ * p.1) (γ ξ) :=
      differentiableAt_fst.const_mul φ
    have hfun : (fun p : StateSpace m ↦ chemicalSpeed φ f p.1 p.2.1 p.2.2 0) =
        fun p : StateSpace m ↦ (p.2.2 * f p.1 p.2.1) * (φ * p.1)⁻¹ := by
      ext p; rw [chemicalSpeed_def]; simp only [sub_zero, div_eq_mul_inv]; ring
    rw [hfun]
    exact hnum.mul ((differentiableAt_inv (mul_ne_zero hφ hs)).comp (γ ξ) hden)
  have hcomp : HasDerivWithinAt (fun t ↦ chemicalSpeed φ f (γ t).1 (γ t).2.1 (γ t).2.2 0)
      (fderiv ℝ (fun p : StateSpace m ↦ chemicalSpeed φ f p.1 p.2.1 p.2.2 0) (γ ξ) dγ) I ξ :=
    hspec.hasFDerivAt.comp_hasDerivWithinAt ξ hγ
  rw [hcomp.derivWithin huniq]
  exact linearlyDegenerate_zero_eigenvalue_of_conserved_water
    hro hdro hrw hdrr hφ hs hf hpencil

/-- Dual vanishing speed derivative at the linearly degenerate boundary eigenvalue `Λ = 1` with a
conserved oil-phase tracer along any differentiable characteristic integral curve. -/
theorem chemicalSpeed_one_deriv_eq_zero_along_curve {φ : ℝ}
    {rw ro rr : EuclideanSpace ℝ (Fin m) → Fin (m + 2) → ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin m) → ℝ} {I : Set ℝ}
    {γ : ℝ → StateSpace m} {dγ : StateSpace m} {ξ : ℝ} {j : Fin (m + 2)}
    (hγ : HasDerivWithinAt γ dγ I ξ) (huniq : UniqueDiffWithinAt ℝ I ξ)
    (hrw : rw (γ ξ).2.1 j = 0)
    (hdrw : fderiv ℝ (fun z ↦ rw z j) (γ ξ).2.1 = 0)
    (hro : ro (γ ξ).2.1 j ≠ 0)
    (hdrr : fderiv ℝ (fun z ↦ rr z j) (γ ξ).2.1 = 0)
    (hφ : φ ≠ 0) (hs : (γ ξ).1 ≠ 1)
    (hf : DifferentiableAt ℝ (Function.uncurry f) ((γ ξ).1, (γ ξ).2.1))
    (hpencil : pencilMatrix φ rw ro rr f (γ ξ).1 (γ ξ).2.1 (γ ξ).2.2
        (chemicalSpeed φ f (γ ξ).1 (γ ξ).2.1 (γ ξ).2.2 1) *ᵥ
      stateVec dγ.1 dγ.2.1 dγ.2.2 = 0) :
    derivWithin (fun t ↦ chemicalSpeed φ f (γ t).1 (γ t).2.1 (γ t).2.2 1) I ξ = 0 := by
  have hspec : DifferentiableAt ℝ (fun p : StateSpace m ↦
      chemicalSpeed φ f p.1 p.2.1 p.2.2 1) (γ ξ) := by
    have hf_comp : DifferentiableAt ℝ (fun p : StateSpace m ↦ f p.1 p.2.1) (γ ξ) := by
      change DifferentiableAt ℝ (Function.uncurry f ∘ fun p : StateSpace m ↦ (p.1, p.2.1)) (γ ξ)
      exact hf.comp (γ ξ)
        (differentiableAt_fst.prodMk (differentiableAt_fst.comp (γ ξ) differentiableAt_snd))
    have hnum : DifferentiableAt ℝ (fun p : StateSpace m ↦ p.2.2 * (f p.1 p.2.1 - 1)) (γ ξ) :=
      (differentiableAt_snd.comp (γ ξ) differentiableAt_snd).mul (hf_comp.sub_const 1)
    have hden : DifferentiableAt ℝ (fun p : StateSpace m ↦ φ * (p.1 - 1)) (γ ξ) :=
      (differentiableAt_fst.sub_const 1).const_mul φ
    have hfun : (fun p : StateSpace m ↦ chemicalSpeed φ f p.1 p.2.1 p.2.2 1) =
        fun p : StateSpace m ↦ (p.2.2 * (f p.1 p.2.1 - 1)) * (φ * (p.1 - 1))⁻¹ := by
      ext p; rw [chemicalSpeed_def, div_mul_div_comm, div_eq_mul_inv]
    rw [hfun]
    exact hnum.mul
      ((differentiableAt_inv (mul_ne_zero hφ (sub_ne_zero.mpr hs))).comp (γ ξ) hden)
  have hcomp : HasDerivWithinAt (fun t ↦ chemicalSpeed φ f (γ t).1 (γ t).2.1 (γ t).2.2 1)
      (fderiv ℝ (fun p : StateSpace m ↦ chemicalSpeed φ f p.1 p.2.1 p.2.2 1) (γ ξ) dγ) I ξ :=
    hspec.hasFDerivAt.comp_hasDerivWithinAt ξ hγ
  rw [hcomp.derivWithin huniq]
  exact linearlyDegenerate_one_eigenvalue_of_conserved_oil
    hrw hdrw hro hdrr hφ hs hf hpencil

end WaveTaxonomy

/-! ### Physical-Domain Witnesses for Composite Waves and Shock Disjointness -/

section Witnesses

/-- Positive and negative witnesses across the saturation inflection point `s^* = 1 / 2` for
`cubicBuckleyLeverett` at physical porosity `φ = 1 / 2 ∈ (0, 1)`:
1. a saturation rarefaction on `[1 / 4, 3 / 4]` cannot cross `s^* = 1 / 2`
   (`¬ IsSaturationRarefactionCurve (1 / 2) f (Icc (1 / 4) (3 / 4)) (fun ξ ↦ (ξ, 0, 1))`);
2. a composite saturation wave `C_s` connects `U_L = (3 / 4, 0, 1)` across `U_M = (2 / 3, 0, 1)`
   (parametrized by `γ ξ = (1 - ξ, 0, 1)` so `12 s (1 - s)` increases strictly with `ξ`) to
   `U_R = (1 / 6, 0, 1)` at characteristic Buckley–Leverett shock speed `σ = λ_s(U_M) = 8 / 3`. -/
theorem exists_compositeSaturationWave_across_sStar :
    (let f : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun s _ ↦ ConservationLaw.cubicBuckleyLeverett s
     let γ : ℝ → StateSpace 1 := fun ξ ↦ (ξ, 0, 1)
     ¬ IsSaturationRarefactionCurve (1 / 2) f (Icc (1 / 4) (3 / 4)) γ) ∧
    (∃ (φ : ℝ) (rw ro rr : EuclideanSpace ℝ (Fin 1) → Fin 3 → ℝ)
      (f : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ)
      (U_L U_M U_R : StateSpace 1) (ξ₀ ξ₁ : ℝ) (γ : ℝ → StateSpace 1) (σ : ℝ),
      0 < φ ∧ φ < 1 ∧ (∃ sStar, IsParamSShapedFlow f sStar) ∧
      U_L.1 > 1 / 2 ∧ U_M.1 > 1 / 2 ∧ U_R.1 < 1 / 2 ∧
      IsCompositeSaturationWave φ rw ro rr f U_L U_M U_R ξ₀ ξ₁ γ σ) := by
  refine ⟨?_, ?_⟩
  · intro f γ hγ
    exact hγ.not_cross_sStar
      (fun _ ↦ ConservationLaw.isSShapedFlow_cubicBuckleyLeverett)
      (left_mem_Icc.mpr (by norm_num)) (right_mem_Icc.mpr (by norm_num)) (by norm_num)
      (by norm_num [γ]) ⟨by norm_num [γ], by norm_num [γ]⟩
      (Or.inl ⟨by norm_num [γ], by norm_num [γ]⟩)
  · let φ : ℝ := 1 / 2
    let rw : EuclideanSpace ℝ (Fin 1) → Fin 3 → ℝ := fun _ ↦ stateVec 1 0 0
    let ro : EuclideanSpace ℝ (Fin 1) → Fin 3 → ℝ := fun _ ↦ stateVec 0 0 1
    let rr : EuclideanSpace ℝ (Fin 1) → Fin 3 → ℝ := 0
    let f : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun s _ ↦ ConservationLaw.cubicBuckleyLeverett s
    let γ : ℝ → StateSpace 1 := fun ξ ↦ (1 - ξ, 0, 1)
    let U_L : StateSpace 1 := (3 / 4, 0, 1)
    let U_M : StateSpace 1 := (2 / 3, 0, 1)
    let U_R : StateSpace 1 := (1 / 6, 0, 1)
    let σ : ℝ := 8 / 3
    have hφ0 : φ ≠ 0 := by norm_num [φ]
    have hR : IsSaturationRarefactionCurve φ f (Icc (1 / 4) (1 / 3)) γ := by
      rw [isSaturationRarefactionCurve_iff]
      refine ⟨ordConnected_Icc, fun ξ _ ↦ ⟨-1, by norm_num, ?_⟩, fun a ha b hb hab ↦ ?_⟩
      · have hs : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1 : ℝ) ξ :=
          ((hasDerivAt_const ξ (1 : ℝ)).fun_sub (hasDerivAt_id' ξ)).congr_deriv (by ring)
        exact (hs.prodMk
          ((hasDerivAt_const ξ (0 : EuclideanSpace ℝ (Fin 1))).prodMk
            (hasDerivAt_const ξ (1 : ℝ)))).hasDerivWithinAt
      · simp only [saturationSpeed_def, φ, γ, f, ConservationLaw.deriv_cubicBuckleyLeverett]
        nlinarith [ha.1, hb.2]
    have hrh : RankineHugoniotEq φ rw ro rr f U_M.1 U_M.2.1 U_M.2.2 U_R.1 U_R.2.1 U_R.2.2 σ := by
      have heq := rankineHugoniot_saturationBranch rw ro rr f (0 : EuclideanSpace ℝ (Fin 1)) 1
        hφ0 (show U_R.1 ≠ U_M.1 by norm_num [U_R, U_M])
      have hσ : 1 * (f U_R.1 0 - f U_M.1 0) / (φ * (U_R.1 - U_M.1)) = σ := by
        simp only [φ, f, U_R, U_M, σ, ConservationLaw.cubicBuckleyLeverett_def]; norm_num
      rwa [hσ] at heq
    have hS : IsSaturationShock φ rw ro rr f U_M U_R σ :=
      ⟨hφ0, rfl, rfl, by norm_num [U_R, U_M], hrh⟩
    have hmatch : σ = saturationSpeed φ f U_M.1 U_M.2.1 U_M.2.2 := by
      simp only [saturationSpeed_def, φ, f, U_M, σ, ConservationLaw.deriv_cubicBuckleyLeverett]
      norm_num
    have hR_le : saturationSpeed φ f U_R.1 U_R.2.1 U_R.2.2 ≤ σ := by
      simp only [saturationSpeed_def, φ, f, U_R, σ, ConservationLaw.deriv_cubicBuckleyLeverett]
      norm_num
    refine ⟨φ, rw, ro, rr, f, U_L, U_M, U_R, 1 / 4, 1 / 3, γ, σ,
      by norm_num [φ], by norm_num [φ],
      ⟨fun _ ↦ 1 / 2, fun _ ↦ ConservationLaw.isSShapedFlow_cubicBuckleyLeverett⟩,
      by norm_num [U_L], by norm_num [U_M], by norm_num [U_R],
      ⟨by norm_num, ?_, ?_, hR, hS, hmatch, hR_le⟩⟩
    · simp only [γ, U_L]; ext <;> norm_num
    · simp only [γ, U_M]; ext <;> norm_num

/-- Positive and negative witnesses for `IsChemicalShock`:
1. at physical porosity `0 < φ < 1` with `IsParamSShapedFlow`, interior saturations
   `U_L.1, U_R.1 ∈ (0, 1)`, and positive Darcy velocities, a compositional shock with `yR ≠ yL`
   satisfies `IsChemicalShock`;
2. no `IsSaturationShock` (nor any constant state `U_R = U_L`) can satisfy `IsChemicalShock`. -/
theorem exists_chemicalShock_and_not_saturationShock :
    (∃ (φ : ℝ) (rw ro rr : EuclideanSpace ℝ (Fin 1) → Fin 3 → ℝ)
      (f : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ) (U_L U_R : StateSpace 1) (σ : ℝ),
      0 < φ ∧ φ < 1 ∧ (∃ sStar, IsParamSShapedFlow f sStar) ∧
      U_L.1 ∈ Ioo 0 1 ∧ U_R.1 ∈ Ioo 0 1 ∧ 0 < U_L.2.2 ∧ 0 < U_R.2.2 ∧
      IsChemicalShock φ rw ro rr f U_L U_R σ) ∧
    (∀ {m : ℕ} (φ : ℝ) (rw ro rr : EuclideanSpace ℝ (Fin m) → Fin (m + 2) → ℝ)
      (f : ℝ → EuclideanSpace ℝ (Fin m) → ℝ) (U_L U_R : StateSpace m) (σ : ℝ),
      IsSaturationShock φ rw ro rr f U_L U_R σ → ¬ IsChemicalShock φ rw ro rr f U_L U_R σ) := by
  refine ⟨?_, fun φ rw ro rr f U_L U_R σ hS hC ↦ hC.1 hS.2.1⟩
  obtain ⟨φ, rw, ro, rr, f, sL, yL, uL, sR, yR, uR, σ,
    hφ0, hφ1, hS, hsL, hsR, huL, huR, hy, _, _, hσ, hrh, _, _, _, hloc⟩ :=
    exists_nontrivial_compositional_shock
  exact ⟨φ, rw, ro, rr, f, (sL, yL, uL), (sR, yR, uR), σ,
    hφ0, hφ1, hS, hsL, hsR, huL, huR, hy, Or.inl hσ, hloc, hrh⟩

/-- Intended-domain Lax rejection witness: a Rankine–Hugoniot chemical shock satisfying
`IsChemicalShock` (`yR ≠ yL`) fails `IsElementaryWave ... (.chemical 0) .shock` whenever the
family-`0` Lax entropy inequality `λ_{Λ_0}(U_R) ≤ σ ≤ λ_{Λ_0}(U_L)` fails. -/
theorem exists_chemicalShock_not_laxAdmissible :
    ∃ (φ : ℝ) (rw ro rr : EuclideanSpace ℝ (Fin 1) → Fin 3 → ℝ)
      (f : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ) (Λfam : Fin 1 → ℝ → EuclideanSpace ℝ (Fin 1) → ℝ)
      (U_L U_R : StateSpace 1) (σ : ℝ),
      0 < φ ∧ φ < 1 ∧ (∃ sStar, IsParamSShapedFlow f sStar) ∧
      IsChemicalShock φ rw ro rr f U_L U_R σ ∧
      ¬ IsElementaryWave φ rw ro rr f Λfam (.chemical 0) .shock U_L U_R σ σ := by
  let φ : ℝ := 1 / 2
  let rw : EuclideanSpace ℝ (Fin 1) → Fin 3 → ℝ :=
    fun z ↦ stateVec (6 - 4 * z.ofLp 0) (fun _ ↦ 0) 2
  let ro : EuclideanSpace ℝ (Fin 1) → Fin 3 → ℝ := fun _ ↦ stateVec 0 (fun _ ↦ 4) 0
  let rr : EuclideanSpace ℝ (Fin 1) → Fin 3 → ℝ :=
    fun z ↦ stateVec 0 (fun _ ↦ 4 * z.ofLp 0) (2 * z.ofLp 0)
  let f : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ :=
    fun t _ ↦ ConservationLaw.cubicBuckleyLeverett t
  let Λfam : Fin 1 → ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := ![fun _ _ ↦ 0]
  let yL : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ 0)
  let yR : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ 1)
  let U_L : StateSpace 1 := (1 / 2, yL, 1)
  let U_R : StateSpace 1 := (1 / 2, yR, 2)
  have hy : yR ≠ yL := fun h ↦ by
    have h0 : yR.ofLp 0 = yL.ofLp 0 := congrFun (congrArg WithLp.ofLp h) 0
    norm_num [yR, yL] at h0
  have hrh : RankineHugoniotEq φ rw ro rr f U_L.1 U_L.2.1 U_L.2.2 U_R.1 U_R.2.1 U_R.2.2 1 := by
    rw [rankineHugoniotEq_iff]; intro i; fin_cases i
    · simp only [Fin.zero_eta, fluxMap_mk, fluxBaseMap_def, accumulationMap_mk, φ, rw, ro, rr, f,
        yL, yR, U_L, U_R, stateVec_zero, ConservationLaw.cubicBuckleyLeverett_half]
      norm_num
    · rw [Fin.mk_one, show (1 : Fin 3) = (0 : Fin 1).castSucc.succ from rfl]
      simp only [fluxMap_mk, fluxBaseMap_def, accumulationMap_mk, φ, rw, ro, rr, f,
        yL, yR, U_L, U_R, stateVec_castSucc_succ, ConservationLaw.cubicBuckleyLeverett_half]
      norm_num
    · rw [show (⟨2, by decide⟩ : Fin 3) = Fin.last 2 from rfl]
      simp only [fluxMap_mk, fluxBaseMap_def, accumulationMap_mk, φ, rw, ro, rr, f,
        yL, yR, U_L, U_R, stateVec_last, ConservationLaw.cubicBuckleyLeverett_half]
      norm_num
  have hloc : (U_R.1, U_R.2.1) ∈ hugoniotLocus φ rw ro rr f U_L.1 U_L.2.1 :=
    (mem_hugoniotLocus_iff_exists_rankineHugoniotEq ..).mpr ⟨1, 2, 1, Or.inl one_ne_zero, hrh⟩
  have hnot : ¬ IsElementaryWave φ rw ro rr f Λfam (.chemical 0) .shock U_L U_R 1 1 := by
    rw [isElementaryWave_chemical_shock_iff, isChemicalLaxShock_def]
    intro ⟨_, _, hR_le, _⟩
    simp only [chemicalSpeed_def, φ, f, U_R, Λfam, Matrix.cons_val_zero, sub_zero,
      ConservationLaw.cubicBuckleyLeverett_half] at hR_le
    norm_num at hR_le
  exact ⟨φ, rw, ro, rr, f, Λfam, U_L, U_R, 1, by norm_num [φ], by norm_num [φ],
    ⟨fun _ ↦ 1 / 2, fun _ ↦ ConservationLaw.isSShapedFlow_cubicBuckleyLeverett⟩,
    ⟨hy, Or.inl one_ne_zero, hloc, hrh⟩, hnot⟩

/-- Overlapping rarefaction-shock interaction witness: a saturation rarefaction on `[1 / 6, 1 / 3]`
with speed range `[5 / 3, 8 / 3]` followed by a Lax-admissible saturation shock at speed `20 / 9`
satisfies `IsWaveInteraction` (`σ₂Min < σ₁Max`) and violates `σ₁Max ≤ σ₂Min`, even though
`σ₁Min < σ₂Max` (`¬ (σ₂Max < σ₁Min)`). -/
theorem exists_rarefaction_shock_waveInteraction :
    ∃ (φ : ℝ) (rw ro rr : EuclideanSpace ℝ (Fin 1) → Fin 3 → ℝ)
      (f : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ) (Λfam : Fin 1 → ℝ → EuclideanSpace ℝ (Fin 1) → ℝ)
      (U_L U_M U_R : StateSpace 1) (σ₁Min σ₁Max σ₂ : ℝ),
      0 < φ ∧ φ < 1 ∧ (∃ sStar, IsParamSShapedFlow f sStar) ∧
      σ₁Min < σ₂ ∧ σ₂ < σ₁Max ∧
      IsWaveInteraction φ rw ro rr f Λfam .saturation .rarefaction .saturation .shock
        U_L U_M U_R σ₁Min σ₁Max σ₂ σ₂ := by
  let φ : ℝ := 1 / 2
  let rw : EuclideanSpace ℝ (Fin 1) → Fin 3 → ℝ := fun _ ↦ stateVec 1 0 0
  let ro : EuclideanSpace ℝ (Fin 1) → Fin 3 → ℝ := fun _ ↦ stateVec 0 0 1
  let rr : EuclideanSpace ℝ (Fin 1) → Fin 3 → ℝ := 0
  let f : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ :=
    fun s _ ↦ ConservationLaw.cubicBuckleyLeverett s
  let Λfam : Fin 1 → ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := ![fun _ _ ↦ 0]
  let γ : ℝ → StateSpace 1 := fun ξ ↦ (ξ, 0, 1)
  let U_L : StateSpace 1 := (1 / 6, 0, 1)
  let U_M : StateSpace 1 := (1 / 3, 0, 1)
  let U_R : StateSpace 1 := (1 / 6, 0, 1)
  have hφ0 : φ ≠ 0 := by norm_num [φ]
  have hw₁ : IsElementaryWave φ rw ro rr f Λfam .saturation .rarefaction
      U_L U_M (5 / 3) (8 / 3) := by
    rw [isElementaryWave_saturation_rarefaction_iff]
    refine ⟨1 / 6, 1 / 3, γ, by norm_num, rfl, rfl, ?_, ?_, ?_⟩
    · rw [isSaturationRarefactionCurve_iff]
      refine ⟨ordConnected_Icc, fun ξ _ ↦ ⟨1, one_ne_zero, ?_⟩, fun a ha b hb hab ↦ ?_⟩
      · exact ((hasDerivAt_id' ξ).prodMk ((hasDerivAt_const ξ (0 : EuclideanSpace ℝ (Fin 1))).prodMk
          (hasDerivAt_const ξ (1 : ℝ)))).hasDerivWithinAt
      · simp only [saturationSpeed_def, φ, γ, f, ConservationLaw.deriv_cubicBuckleyLeverett]
        nlinarith [ha.1, hb.2]
    · simp only [saturationSpeed_def, φ, U_L, f, ConservationLaw.deriv_cubicBuckleyLeverett]
      norm_num
    · simp only [saturationSpeed_def, φ, U_M, f, ConservationLaw.deriv_cubicBuckleyLeverett]
      norm_num
  have hrh :
      RankineHugoniotEq φ rw ro rr f U_M.1 U_M.2.1 U_M.2.2 U_R.1 U_R.2.1 U_R.2.2 (20 / 9) := by
    have heq := rankineHugoniot_saturationBranch rw ro rr f (0 : EuclideanSpace ℝ (Fin 1)) 1
      hφ0 (show U_R.1 ≠ U_M.1 by norm_num [U_R, U_M])
    have hσ : 1 * (f U_R.1 0 - f U_M.1 0) / (φ * (U_R.1 - U_M.1)) = (20 / 9 : ℝ) := by
      simp only [φ, f, U_R, U_M, ConservationLaw.cubicBuckleyLeverett_def]; norm_num
    rwa [hσ] at heq
  have hw₂ : IsElementaryWave φ rw ro rr f Λfam .saturation .shock
      U_M U_R (20 / 9) (20 / 9) := by
    rw [isElementaryWave_saturation_shock_iff, isSaturationLaxShock_def, isSaturationShock_iff]
    refine ⟨rfl, ⟨hφ0, rfl, rfl, by norm_num [U_R, U_M], hrh⟩, ?_, ?_, fun j ↦ ?_⟩
    · simp only [saturationSpeed_def, φ, U_R, f, ConservationLaw.deriv_cubicBuckleyLeverett]
      norm_num
    · simp only [saturationSpeed_def, φ, U_M, f, ConservationLaw.deriv_cubicBuckleyLeverett]
      norm_num
    · fin_cases j
      left
      simp only [chemicalSpeed_def, φ, U_M, U_R, f, Λfam,
        ConservationLaw.cubicBuckleyLeverett_def]
      constructor <;> norm_num
  exact ⟨φ, rw, ro, rr, f, Λfam, U_L, U_M, U_R, 5 / 3, 8 / 3, 20 / 9,
    by norm_num [φ], by norm_num [φ],
    ⟨fun _ ↦ 1 / 2, fun _ ↦ ConservationLaw.isSShapedFlow_cubicBuckleyLeverett⟩,
    by norm_num, by norm_num, hw₁, hw₂, by norm_num⟩

end Witnesses

end Papers.arxiv_2207_05625
