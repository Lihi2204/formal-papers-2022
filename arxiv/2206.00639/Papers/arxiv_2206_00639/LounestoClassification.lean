module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Dale, Alicia Herrero, Juan Antonio
   Morales-Lladosa, "Essential Fierz identities for a fermionic field", arXiv:2206.00639 (v1),
   https://arxiv.org/abs/2206.00639, DOI: https://doi.org/10.1088/1402-4896/ace1b3. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_00639.DiracSpinorFierz
public import Papers.arxiv_2206_00639.TwoFormEigenstructure

import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lounesto Spinor Classification, Explicit Witnesses, and Duality Rotations

This module formalizes Section 6 of Dale–Herrero–Morales-Lladosa (`arXiv:2206.00639v1`) under
standard Lean axioms: the six-fold Lounesto spinor classification, its exhaustiveness and mutual
exclusivity for arbitrary `DiracGammaRep`, its equivalence with the regular/singular/zero classes
of `spinTwoForm`, explicit Weyl-representation witnesses for all six types, 2-form duality
rotations, and their chiral spinor lift `chiralDualitySpinor`.

## Source correspondence & errata

- `main.tex` (`\label{sec:6}`, lines 660–715): Lounesto types
  (i)–(vi) (lines 663–685) and duality rotations (`\label{rotadualitat}`,
  repaired `\label{rd-AB}`, `\label{rd-AB2}` via `dualityRotate_alpha_beta_sq_add` and
  `dualityRotate_alpha_beta_quad`, lines 687–715).
- Under `(-, +, +, +)` and `η_{0123} = -1`, `B = -2 α β`, so `\label{rd-AB}` becomes
  `Ã = A cos(2θ) + B sin(2θ)` and `B̃ = -A sin(2θ) + B cos(2θ)`
  (`dualityRotate_invariantA_invariantB`), while `\label{rd-AB2}` holds unchanged.
-/

public section

namespace Papers.arxiv_2206_00639

open scoped Matrix ComplexConjugate
open exteriorPower

/-! ### 1. Lounesto Spinor Classification -/

/-- The six algebraic spinor types in the Lounesto classification. -/
inductive LounestoClass : Type
  | typeI | typeII | typeIII | typeIV | typeV | typeVI
  deriving DecidableEq, Repr

/-- Predicate characterizing when a spinor `Ψ` belongs to Lounesto class `c` with respect to
gamma-matrix representation `rep` (`α = pseudoscalarOmega2 rep Ψ`, `β = scalarOmega1 rep Ψ`). -/
def HasLounestoClass (rep : DiracGammaRep) (Ψ : DiracSpinor) (c : LounestoClass) : Prop :=
  vectorCurrent rep Ψ ≠ 0 ∧
    match c with
    | .typeI => pseudoscalarOmega2 rep Ψ ≠ 0 ∧ scalarOmega1 rep Ψ ≠ 0
    | .typeII => pseudoscalarOmega2 rep Ψ = 0 ∧ scalarOmega1 rep Ψ ≠ 0
    | .typeIII => pseudoscalarOmega2 rep Ψ ≠ 0 ∧ scalarOmega1 rep Ψ = 0
    | .typeIV => pseudoscalarOmega2 rep Ψ = 0 ∧ scalarOmega1 rep Ψ = 0 ∧
        spinTwoForm rep Ψ ≠ 0 ∧ axialCurrent rep Ψ ≠ 0
    | .typeV => pseudoscalarOmega2 rep Ψ = 0 ∧ scalarOmega1 rep Ψ = 0 ∧
        spinTwoForm rep Ψ ≠ 0 ∧ axialCurrent rep Ψ = 0
    | .typeVI => pseudoscalarOmega2 rep Ψ = 0 ∧ scalarOmega1 rep Ψ = 0 ∧
        spinTwoForm rep Ψ = 0 ∧ axialCurrent rep Ψ ≠ 0

/-- Definitional unfolding of `HasLounestoClass`. -/
theorem hasLounestoClass_def (rep : DiracGammaRep) (Ψ : DiracSpinor) (c : LounestoClass) :
    HasLounestoClass rep Ψ c ↔
      vectorCurrent rep Ψ ≠ 0 ∧
        match c with
        | .typeI => pseudoscalarOmega2 rep Ψ ≠ 0 ∧ scalarOmega1 rep Ψ ≠ 0
        | .typeII => pseudoscalarOmega2 rep Ψ = 0 ∧ scalarOmega1 rep Ψ ≠ 0
        | .typeIII => pseudoscalarOmega2 rep Ψ ≠ 0 ∧ scalarOmega1 rep Ψ = 0
        | .typeIV => pseudoscalarOmega2 rep Ψ = 0 ∧ scalarOmega1 rep Ψ = 0 ∧
            spinTwoForm rep Ψ ≠ 0 ∧ axialCurrent rep Ψ ≠ 0
        | .typeV => pseudoscalarOmega2 rep Ψ = 0 ∧ scalarOmega1 rep Ψ = 0 ∧
            spinTwoForm rep Ψ ≠ 0 ∧ axialCurrent rep Ψ = 0
        | .typeVI => pseudoscalarOmega2 rep Ψ = 0 ∧ scalarOmega1 rep Ψ = 0 ∧
            spinTwoForm rep Ψ = 0 ∧ axialCurrent rep Ψ ≠ 0 := by rfl

/-- Characterization of Lounesto Type (i). -/
@[simp]
theorem hasLounestoClass_typeI_iff (rep : DiracGammaRep) (Ψ : DiracSpinor) :
    HasLounestoClass rep Ψ .typeI ↔
      vectorCurrent rep Ψ ≠ 0 ∧ pseudoscalarOmega2 rep Ψ ≠ 0 ∧ scalarOmega1 rep Ψ ≠ 0 := by
  rw [hasLounestoClass_def]

/-- Characterization of Lounesto Type (ii). -/
@[simp]
theorem hasLounestoClass_typeII_iff (rep : DiracGammaRep) (Ψ : DiracSpinor) :
    HasLounestoClass rep Ψ .typeII ↔
      vectorCurrent rep Ψ ≠ 0 ∧ pseudoscalarOmega2 rep Ψ = 0 ∧ scalarOmega1 rep Ψ ≠ 0 := by
  rw [hasLounestoClass_def]

/-- Characterization of Lounesto Type (iii). -/
@[simp]
theorem hasLounestoClass_typeIII_iff (rep : DiracGammaRep) (Ψ : DiracSpinor) :
    HasLounestoClass rep Ψ .typeIII ↔
      vectorCurrent rep Ψ ≠ 0 ∧ pseudoscalarOmega2 rep Ψ ≠ 0 ∧ scalarOmega1 rep Ψ = 0 := by
  rw [hasLounestoClass_def]

/-- Characterization of Lounesto Type (iv) (flag-dipole spinors). -/
@[simp]
theorem hasLounestoClass_typeIV_iff (rep : DiracGammaRep) (Ψ : DiracSpinor) :
    HasLounestoClass rep Ψ .typeIV ↔
      vectorCurrent rep Ψ ≠ 0 ∧ pseudoscalarOmega2 rep Ψ = 0 ∧ scalarOmega1 rep Ψ = 0 ∧
        spinTwoForm rep Ψ ≠ 0 ∧ axialCurrent rep Ψ ≠ 0 := by
  rw [hasLounestoClass_def]

/-- Characterization of Lounesto Type (v) (flagpole / Majorana / ELKO spinors). -/
@[simp]
theorem hasLounestoClass_typeV_iff (rep : DiracGammaRep) (Ψ : DiracSpinor) :
    HasLounestoClass rep Ψ .typeV ↔
      vectorCurrent rep Ψ ≠ 0 ∧ pseudoscalarOmega2 rep Ψ = 0 ∧ scalarOmega1 rep Ψ = 0 ∧
        spinTwoForm rep Ψ ≠ 0 ∧ axialCurrent rep Ψ = 0 := by
  rw [hasLounestoClass_def]

/-- Characterization of Lounesto Type (vi) (Weyl spinors). -/
@[simp]
theorem hasLounestoClass_typeVI_iff (rep : DiracGammaRep) (Ψ : DiracSpinor) :
    HasLounestoClass rep Ψ .typeVI ↔
      vectorCurrent rep Ψ ≠ 0 ∧ pseudoscalarOmega2 rep Ψ = 0 ∧ scalarOmega1 rep Ψ = 0 ∧
        spinTwoForm rep Ψ = 0 ∧ axialCurrent rep Ψ ≠ 0 := by
  rw [hasLounestoClass_def]

/-- Any spinor in a Lounesto class has nonzero vector current. -/
theorem hasLounestoClass_vectorCurrent_ne_zero {rep : DiracGammaRep} {Ψ : DiracSpinor}
    {c : LounestoClass} (h : HasLounestoClass rep Ψ c) : vectorCurrent rep Ψ ≠ 0 :=
  ((hasLounestoClass_def rep Ψ c).mp h).1

/-- Any spinor in a Lounesto class is nonzero. -/
theorem hasLounestoClass_ne_zero {rep : DiracGammaRep} {Ψ : DiracSpinor} {c : LounestoClass}
    (h : HasLounestoClass rep Ψ c) : Ψ ≠ 0 :=
  mt (vectorCurrent_eq_zero_iff rep Ψ).mpr (hasLounestoClass_vectorCurrent_ne_zero h)

/-- Mutual exclusivity of the six Lounesto classes. -/
theorem hasLounestoClass_unique {rep : DiracGammaRep} {Ψ : DiracSpinor}
    {c₁ c₂ : LounestoClass} (h₁ : HasLounestoClass rep Ψ c₁)
    (h₂ : HasLounestoClass rep Ψ c₂) : c₁ = c₂ := by
  cases c₁ <;> cases c₂ <;>
    simp only [hasLounestoClass_typeI_iff, hasLounestoClass_typeII_iff,
      hasLounestoClass_typeIII_iff, hasLounestoClass_typeIV_iff,
      hasLounestoClass_typeV_iff, hasLounestoClass_typeVI_iff] at h₁ h₂
  all_goals first | rfl | exfalso; simp_all

/-- Exhaustiveness and uniqueness of the Lounesto classification for any spinor with nonzero
vector current. -/
theorem existsUnique_lounestoClass_of_vectorCurrent_ne_zero (rep : DiracGammaRep)
    {Ψ : DiracSpinor} (hJ : vectorCurrent rep Ψ ≠ 0) :
    ∃! c : LounestoClass, HasLounestoClass rep Ψ c := by
  have hc : ∃ c : LounestoClass, HasLounestoClass rep Ψ c := by
    by_cases hα : pseudoscalarOmega2 rep Ψ = 0
    · by_cases hβ : scalarOmega1 rep Ψ = 0
      · by_cases hS : spinTwoForm rep Ψ = 0
        · have hK : axialCurrent rep Ψ ≠ 0 := by
            rcases (spinTwoForm_eq_zero_imp rep Ψ hS).2.2.2.2.2 with hKJ | hKJ
            · rw [hKJ]; exact hJ
            · rw [hKJ]; exact neg_ne_zero.mpr hJ
          exact ⟨.typeVI, (hasLounestoClass_typeVI_iff rep Ψ).mpr ⟨hJ, hα, hβ, hS, hK⟩⟩
        · by_cases hK : axialCurrent rep Ψ = 0
          · exact ⟨.typeV, (hasLounestoClass_typeV_iff rep Ψ).mpr ⟨hJ, hα, hβ, hS, hK⟩⟩
          · exact ⟨.typeIV, (hasLounestoClass_typeIV_iff rep Ψ).mpr ⟨hJ, hα, hβ, hS, hK⟩⟩
      · exact ⟨.typeII, (hasLounestoClass_typeII_iff rep Ψ).mpr ⟨hJ, hα, hβ⟩⟩
    · by_cases hβ : scalarOmega1 rep Ψ = 0
      · exact ⟨.typeIII, (hasLounestoClass_typeIII_iff rep Ψ).mpr ⟨hJ, hα, hβ⟩⟩
      · exact ⟨.typeI, (hasLounestoClass_typeI_iff rep Ψ).mpr ⟨hJ, hα, hβ⟩⟩
  rcases hc with ⟨c, hc⟩
  exact ⟨c, hc, fun c' hc' ↦ hasLounestoClass_unique hc' hc⟩

/-- Exhaustiveness and uniqueness of the Lounesto classification for any nonzero spinor. -/
theorem existsUnique_lounestoClass_of_ne_zero (rep : DiracGammaRep) {Ψ : DiracSpinor}
    (hΨ : Ψ ≠ 0) : ∃! c : LounestoClass, HasLounestoClass rep Ψ c :=
  existsUnique_lounestoClass_of_vectorCurrent_ne_zero rep
    (mt (vectorCurrent_eq_zero_iff rep Ψ).mp hΨ)

/-- A spin 2-form `spinTwoForm rep Ψ` is regular iff `Ω₂ ≠ 0 ∨ Ω₁ ≠ 0`. -/
theorem isRegularTwoForm_spinTwoForm_iff (rep : DiracGammaRep) (Ψ : DiracSpinor) :
    IsRegularTwoForm (spinTwoForm rep Ψ) ↔
      pseudoscalarOmega2 rep Ψ ≠ 0 ∨ scalarOmega1 rep Ψ ≠ 0 := by
  rw [isRegularTwoForm_def, invariantA_spinTwoForm, invariantB_spinTwoForm,
    show (pseudoscalarOmega2 rep Ψ ^ 2 - scalarOmega1 rep Ψ ^ 2) ^ 2 +
        (-2 * scalarOmega1 rep Ψ * pseudoscalarOmega2 rep Ψ) ^ 2 =
      (pseudoscalarOmega2 rep Ψ ^ 2 + scalarOmega1 rep Ψ ^ 2) ^ 2 by ring]
  constructor
  · intro h
    by_contra h0; push Not at h0; rw [h0.1, h0.2] at h; norm_num at h
  · rintro (hα | hβ)
    · exact sq_pos_of_ne_zero (by linarith [sq_pos_of_ne_zero hα, sq_nonneg (scalarOmega1 rep Ψ)])
    · exact sq_pos_of_ne_zero
        (by linarith [sq_pos_of_ne_zero hβ, sq_nonneg (pseudoscalarOmega2 rep Ψ)])

/-- A spin 2-form `spinTwoForm rep Ψ` is singular iff `Ω₂ = 0 ∧ Ω₁ = 0`. -/
theorem isSingularTwoForm_spinTwoForm_iff (rep : DiracGammaRep) (Ψ : DiracSpinor) :
    IsSingularTwoForm (spinTwoForm rep Ψ) ↔
      pseudoscalarOmega2 rep Ψ = 0 ∧ scalarOmega1 rep Ψ = 0 := by
  rw [isSingularTwoForm_iff_not_regular, isRegularTwoForm_spinTwoForm_iff]; push Not; rfl

/-- If `spinTwoForm rep Ψ` is regular, then `Ψ ≠ 0`. -/
theorem ne_zero_of_isRegularTwoForm_spinTwoForm {rep : DiracGammaRep} {Ψ : DiracSpinor}
    (hreg : IsRegularTwoForm (spinTwoForm rep Ψ)) : Ψ ≠ 0 := by
  rintro rfl
  exact isRegularTwoForm_ne_zero hreg
    (by simp [spinTwoForm_def, spinTwoFormComp_def, diracAdjoint_def])

/-- Types (i), (ii), and (iii) characterize regular spin 2-forms (`main.tex` line 676). -/
theorem lounesto_regular_iff (rep : DiracGammaRep) (Ψ : DiracSpinor) :
    (HasLounestoClass rep Ψ .typeI ∨ HasLounestoClass rep Ψ .typeII ∨
        HasLounestoClass rep Ψ .typeIII) ↔
      IsRegularTwoForm (spinTwoForm rep Ψ) := by
  rw [isRegularTwoForm_spinTwoForm_iff]
  constructor
  · rintro (h | h | h)
    · exact Or.inl ((hasLounestoClass_typeI_iff rep Ψ).mp h).2.1
    · exact Or.inr ((hasLounestoClass_typeII_iff rep Ψ).mp h).2.2
    · exact Or.inl ((hasLounestoClass_typeIII_iff rep Ψ).mp h).2.1
  · intro h
    have hΨ := ne_zero_of_isRegularTwoForm_spinTwoForm
      ((isRegularTwoForm_spinTwoForm_iff rep Ψ).mpr h)
    have hJ : vectorCurrent rep Ψ ≠ 0 := mt (vectorCurrent_eq_zero_iff rep Ψ).mp hΨ
    by_cases hα : pseudoscalarOmega2 rep Ψ = 0
    · exact Or.inr (Or.inl ((hasLounestoClass_typeII_iff rep Ψ).mpr
        ⟨hJ, hα, h.resolve_left (not_not.mpr hα)⟩))
    · by_cases hβ : scalarOmega1 rep Ψ = 0
      · exact Or.inr (Or.inr ((hasLounestoClass_typeIII_iff rep Ψ).mpr ⟨hJ, hα, hβ⟩))
      · exact Or.inl ((hasLounestoClass_typeI_iff rep Ψ).mpr ⟨hJ, hα, hβ⟩)

/-- Types (iv) and (v) characterize nonzero singular spin 2-forms (`main.tex` lines 676–677). -/
theorem lounesto_singular_nonzero_iff (rep : DiracGammaRep) (Ψ : DiracSpinor) :
    (HasLounestoClass rep Ψ .typeIV ∨ HasLounestoClass rep Ψ .typeV) ↔
      IsSingularTwoForm (spinTwoForm rep Ψ) ∧ spinTwoForm rep Ψ ≠ 0 := by
  rw [isSingularTwoForm_spinTwoForm_iff]
  constructor
  · rintro (h | h)
    · obtain ⟨_, hα, hβ, hS, _⟩ := (hasLounestoClass_typeIV_iff rep Ψ).mp h; exact ⟨⟨hα, hβ⟩, hS⟩
    · obtain ⟨_, hα, hβ, hS, _⟩ := (hasLounestoClass_typeV_iff rep Ψ).mp h; exact ⟨⟨hα, hβ⟩, hS⟩
  · rintro ⟨⟨hα, hβ⟩, hS⟩
    have hΨ : Ψ ≠ 0 := by
      rintro rfl; exact hS (by simp [spinTwoForm_def, spinTwoFormComp_def, diracAdjoint_def])
    have hJ : vectorCurrent rep Ψ ≠ 0 := mt (vectorCurrent_eq_zero_iff rep Ψ).mp hΨ
    by_cases hK : axialCurrent rep Ψ = 0
    · exact Or.inr ((hasLounestoClass_typeV_iff rep Ψ).mpr ⟨hJ, hα, hβ, hS, hK⟩)
    · exact Or.inl ((hasLounestoClass_typeIV_iff rep Ψ).mpr ⟨hJ, hα, hβ, hS, hK⟩)

/-- Type (vi) characterizes nonzero spinors with vanishing spin 2-form (`main.tex` line 684). -/
theorem lounesto_typeVI_iff_spinTwoForm_eq_zero (rep : DiracGammaRep) (Ψ : DiracSpinor) :
    HasLounestoClass rep Ψ .typeVI ↔ Ψ ≠ 0 ∧ spinTwoForm rep Ψ = 0 := by
  constructor
  · intro h
    exact ⟨hasLounestoClass_ne_zero h, ((hasLounestoClass_typeVI_iff rep Ψ).mp h).2.2.2.1⟩
  · rintro ⟨hΨ, hS⟩
    have hJ : vectorCurrent rep Ψ ≠ 0 := mt (vectorCurrent_eq_zero_iff rep Ψ).mp hΨ
    obtain ⟨hβ, hα, _, _, _, hKJ⟩ := spinTwoForm_eq_zero_imp rep Ψ hS
    have hK : axialCurrent rep Ψ ≠ 0 := by
      rcases hKJ with hKJ | hKJ <;> [rw [hKJ]; (rw [hKJ]; exact neg_ne_zero.mpr hJ)]
      exact hJ
    exact (hasLounestoClass_typeVI_iff rep Ψ).mpr ⟨hJ, hα, hβ, hS, hK⟩

/-- The generic case `spinTwoForm rep Ψ ≠ 0` splits into Types (i)–(v) (`main.tex` line 674). -/
theorem lounesto_spinTwoForm_ne_zero_iff (rep : DiracGammaRep) (Ψ : DiracSpinor) :
    spinTwoForm rep Ψ ≠ 0 ↔
      HasLounestoClass rep Ψ .typeI ∨ HasLounestoClass rep Ψ .typeII ∨
        HasLounestoClass rep Ψ .typeIII ∨ HasLounestoClass rep Ψ .typeIV ∨
        HasLounestoClass rep Ψ .typeV := by
  constructor
  · intro hS
    by_cases hreg : IsRegularTwoForm (spinTwoForm rep Ψ)
    · rcases (lounesto_regular_iff rep Ψ).mpr hreg with h | h | h <;> tauto
    · rcases (lounesto_singular_nonzero_iff rep Ψ).mpr
        ⟨(isSingularTwoForm_iff_not_regular _).mpr hreg, hS⟩ with h | h <;> tauto
  · rintro (h | h | h | h | h)
    · exact isRegularTwoForm_ne_zero ((lounesto_regular_iff rep Ψ).mp (Or.inl h))
    · exact isRegularTwoForm_ne_zero ((lounesto_regular_iff rep Ψ).mp (Or.inr (Or.inl h)))
    · exact isRegularTwoForm_ne_zero ((lounesto_regular_iff rep Ψ).mp (Or.inr (Or.inr h)))
    · exact ((lounesto_singular_nonzero_iff rep Ψ).mp (Or.inl h)).2
    · exact ((lounesto_singular_nonzero_iff rep Ψ).mp (Or.inr h)).2

/-- Global `U(1)` phase invariance of Lounesto spinor classification. -/
theorem hasLounestoClass_smul_phase_iff (rep : DiracGammaRep) (Ψ : DiracSpinor) (φ : ℝ)
    (c : LounestoClass) :
    HasLounestoClass rep (Complex.exp (Complex.I * (φ : ℂ)) • Ψ) c ↔
      HasLounestoClass rep Ψ c := by
  cases c <;>
    simp only [hasLounestoClass_typeI_iff, hasLounestoClass_typeII_iff,
      hasLounestoClass_typeIII_iff, hasLounestoClass_typeIV_iff,
      hasLounestoClass_typeV_iff, hasLounestoClass_typeVI_iff,
      scalarOmega1_smul_phase, pseudoscalarOmega2_smul_phase, vectorCurrent_smul_phase,
      axialCurrent_smul_phase, spinTwoForm_smul_phase]

private lemma lorentzForm_eq_zero_of_minkowskiBilin {x y : MinkowskiVec}
    (h : minkowskiBilin x y = 0) : LinearMap.BilinForm.lorentzForm ℝ 3 x y = 0 := by
  rw [minkowskiBilin_def, LinearMap.neg_apply, LinearMap.neg_apply, neg_eq_zero] at h
  exact h

/-- In Lounesto Type (iv) (flag-dipole, case (b1)), both `J` and `K` are nonzero, null, mutually
orthogonal, and collinear. -/
theorem typeIV_collinear_null_currents {rep : DiracGammaRep} {Ψ : DiracSpinor}
    (h : HasLounestoClass rep Ψ .typeIV) :
    minkowskiBilin (vectorCurrent rep Ψ) (vectorCurrent rep Ψ) = 0 ∧
      minkowskiBilin (axialCurrent rep Ψ) (axialCurrent rep Ψ) = 0 ∧
      minkowskiBilin (vectorCurrent rep Ψ) (axialCurrent rep Ψ) = 0 ∧
      ∃ c : ℝ, c ≠ 0 ∧ axialCurrent rep Ψ = c • vectorCurrent rep Ψ := by
  obtain ⟨hJ, hα, hβ, _, hK⟩ := (hasLounestoClass_typeIV_iff rep Ψ).mp h
  have hJJ : minkowskiBilin (vectorCurrent rep Ψ) (vectorCurrent rep Ψ) = 0 := by
    have h0 := vectorCurrent_minkowskiBilin_self rep Ψ
    rw [hα, hβ, sq, mul_zero, add_zero, neg_eq_zero] at h0; exact h0
  have hKK : minkowskiBilin (axialCurrent rep Ψ) (axialCurrent rep Ψ) = 0 := by
    rw [axialCurrent_minkowskiBilin_self, hα, hβ, sq, mul_zero, add_zero]
  have hJK := minkowskiBilin_vectorCurrent_axialCurrent rep Ψ
  obtain ⟨c, hc⟩ :=
    (LinearMap.BilinForm.hasHodgeIndexAt_lorentzForm ℝ 3).exists_smul_eq_of_isotropic
      (LinearMap.BilinForm.isSymm_lorentzForm ℝ 3)
      (lorentzForm_eq_zero_of_minkowskiBilin hJJ)
      (lorentzForm_eq_zero_of_minkowskiBilin hKK)
      (lorentzForm_eq_zero_of_minkowskiBilin hJK) hJ
  exact ⟨hJJ, hKK, hJK, c, fun h0 ↦ hK (by rw [hc, h0, zero_smul]), hc⟩

/-- In Lounesto Type (v) (flagpole, case (b2)), `J` is null and `K = 0`. -/
theorem typeV_null_current {rep : DiracGammaRep} {Ψ : DiracSpinor}
    (h : HasLounestoClass rep Ψ .typeV) :
    minkowskiBilin (vectorCurrent rep Ψ) (vectorCurrent rep Ψ) = 0 ∧
      axialCurrent rep Ψ = 0 := by
  obtain ⟨_, hα, hβ, _, hK⟩ := (hasLounestoClass_typeV_iff rep Ψ).mp h
  have h0 := vectorCurrent_minkowskiBilin_self rep Ψ
  rw [hα, hβ, sq, mul_zero, add_zero, neg_eq_zero] at h0
  exact ⟨h0, hK⟩

/-- In Lounesto Types (iv) and (v), `vectorCurrent rep Ψ` is a fundamental null direction of
`spinTwoForm rep Ψ`. -/
theorem typeIV_typeV_kernel_vectorCurrent {rep : DiracGammaRep} {Ψ : DiracSpinor}
    (h : HasLounestoClass rep Ψ .typeIV ∨ HasLounestoClass rep Ψ .typeV) :
    interiorProd (vectorCurrent rep Ψ) (spinTwoForm rep Ψ) = 0 ∧
      interiorProd (vectorCurrent rep Ψ) (hodgeStarTwo (spinTwoForm rep Ψ)) = 0 := by
  obtain ⟨hα, hβ⟩ :=
    (isSingularTwoForm_spinTwoForm_iff rep Ψ).mp ((lounesto_singular_nonzero_iff rep Ψ).mp h).1
  exact ⟨by rw [interiorProd_vectorCurrent_spinTwoForm, hα, neg_zero, zero_smul],
    by rw [interiorProd_vectorCurrent_hodgeStar_spinTwoForm, hβ, zero_smul]⟩

/-- In Lounesto Type (vi) (Weyl), both `J` and `K` are null and `K = ±J`. -/
theorem typeVI_collinear_null_currents {rep : DiracGammaRep} {Ψ : DiracSpinor}
    (h : HasLounestoClass rep Ψ .typeVI) :
    minkowskiBilin (vectorCurrent rep Ψ) (vectorCurrent rep Ψ) = 0 ∧
      minkowskiBilin (axialCurrent rep Ψ) (axialCurrent rep Ψ) = 0 ∧
      (axialCurrent rep Ψ = vectorCurrent rep Ψ ∨
        axialCurrent rep Ψ = -vectorCurrent rep Ψ) := by
  obtain ⟨_, _, hJJ, hKK, _, hKJ⟩ := spinTwoForm_eq_zero_imp rep Ψ
    ((hasLounestoClass_typeVI_iff rep Ψ).mp h).2.2.2.1
  exact ⟨hJJ, hKK, hKJ⟩

/-! ### 2. Explicit Spinor Witnesses for All 6 Lounesto Classes -/

/-- Explicit Weyl-representation witness for Lounesto Type (i) (`Ω₁ = 2`, `Ω₂ = -2`). -/
noncomputable def weylWitnessI : DiracSpinor := Sum.elim ![1, 0] ![1 + Complex.I, 0]

/-- Definitional unfolding of `weylWitnessI`. -/
theorem weylWitnessI_def : weylWitnessI = Sum.elim ![1, 0] ![1 + Complex.I, 0] := by rfl

/-- Explicit Weyl-representation witness for Lounesto Type (ii) (`Ω₁ = 2`, `Ω₂ = 0`). -/
def weylWitnessII : DiracSpinor := Sum.elim ![1, 0] ![1, 0]

/-- Definitional unfolding of `weylWitnessII`. -/
theorem weylWitnessII_def : weylWitnessII = Sum.elim ![1, 0] ![1, 0] := by rfl

/-- Explicit Weyl-representation witness for Lounesto Type (iii) (`Ω₁ = 0`, `Ω₂ = -2`). -/
noncomputable def weylWitnessIII : DiracSpinor := Sum.elim ![1, 0] ![Complex.I, 0]

/-- Definitional unfolding of `weylWitnessIII`. -/
theorem weylWitnessIII_def : weylWitnessIII = Sum.elim ![1, 0] ![Complex.I, 0] := by rfl

/-- Explicit Weyl-representation witness for Lounesto Type (iv) (`Ω₁ = Ω₂ = 0`, `S^{03} = -4`,
`K⁰ = 3`). -/
def weylWitnessIV : DiracSpinor := Sum.elim ![1, 0] ![0, 2]

/-- Definitional unfolding of `weylWitnessIV`. -/
theorem weylWitnessIV_def : weylWitnessIV = Sum.elim ![1, 0] ![0, 2] := by rfl

/-- Explicit Weyl-representation witness for Lounesto Type (v) (`Ω₁ = Ω₂ = 0`, `S^{03} = -2`,
`K = 0`). -/
def weylWitnessV : DiracSpinor := Sum.elim ![1, 0] ![0, 1]

/-- Definitional unfolding of `weylWitnessV`. -/
theorem weylWitnessV_def : weylWitnessV = Sum.elim ![1, 0] ![0, 1] := by rfl

/-- Explicit Weyl-representation witness for Lounesto Type (vi) (`Ω₁ = Ω₂ = 0`, `S = 0`,
`K = -J ≠ 0`). -/
def weylWitnessVI : DiracSpinor := Sum.elim ![1, 0] ![0, 0]

/-- Definitional unfolding of `weylWitnessVI`. -/
theorem weylWitnessVI_def : weylWitnessVI = Sum.elim ![1, 0] ![0, 0] := by rfl

private lemma weyl_gamma0_eq : weylGammaRep.gamma 0 = Matrix.fromBlocks 0 1 1 0 := by
  rw [weylGammaRep_gamma, TauCeti.diracGamma_zero]

private lemma weyl_gamma5_eq : gamma5 weylGammaRep = Matrix.fromBlocks (-1) 0 0 1 := by
  rw [gamma5_weylGammaRep, TauCeti.diracChirality_eq, Matrix.fromBlocks_neg, neg_zero, neg_neg]

private lemma fromBlocks_mulVec_elim (A B C D : Matrix (Fin 2) (Fin 2) ℂ) (u v : Fin 2 → ℂ) :
    Matrix.fromBlocks A B C D *ᵥ Sum.elim u v =
      Sum.elim (A *ᵥ u + B *ᵥ v) (C *ᵥ u + D *ᵥ v) := by
  ext (a | a) <;> simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

private lemma elim_vecMul_fromBlocks (A B C D : Matrix (Fin 2) (Fin 2) ℂ) (u v : Fin 2 → ℂ) :
    Sum.elim u v ᵥ* Matrix.fromBlocks A B C D =
      Sum.elim (u ᵥ* A + v ᵥ* C) (u ᵥ* B + v ᵥ* D) := by
  ext (a | a) <;> simp [Matrix.vecMul, dotProduct, Fintype.sum_sum_type]

private lemma dotProduct_elim (u₁ v₁ u₂ v₂ : Fin 2 → ℂ) :
    Sum.elim u₁ v₁ ⬝ᵥ Sum.elim u₂ v₂ = u₁ ⬝ᵥ u₂ + v₁ ⬝ᵥ v₂ := by
  simp [dotProduct, Fintype.sum_sum_type]

private lemma diracAdjoint_weyl_elim (u v : Fin 2 → ℂ) :
    diracAdjoint weylGammaRep (Sum.elim u v) = Sum.elim (star v) (star u) := by
  rw [diracAdjoint_def, weyl_gamma0_eq,
    show star (Sum.elim u v) = Sum.elim (star u) (star v) by ext (i | i) <;> rfl,
    elim_vecMul_fromBlocks]
  simp

private lemma weyl_scalarOmega1_elim (u v : Fin 2 → ℂ) :
    scalarOmega1 weylGammaRep (Sum.elim u v) = (star v ⬝ᵥ u + star u ⬝ᵥ v).re := by
  rw [scalarOmega1_def, diracAdjoint_weyl_elim, dotProduct_elim]

private lemma weyl_pseudoscalarOmega2_elim (u v : Fin 2 → ℂ) :
    pseudoscalarOmega2 weylGammaRep (Sum.elim u v) =
      (Complex.I * (-(star v ⬝ᵥ u) + star u ⬝ᵥ v)).re := by
  rw [pseudoscalarOmega2_def, diracAdjoint_weyl_elim, weyl_gamma5_eq, fromBlocks_mulVec_elim,
    dotProduct_elim]
  simp [Matrix.neg_mulVec, Matrix.one_mulVec]

private lemma weyl_vectorCurrent_ne_zero_elim {u v : Fin 2 → ℂ} (h : u ≠ 0 ∨ v ≠ 0) :
    vectorCurrent weylGammaRep (Sum.elim u v) ≠ 0 := by
  intro hJ
  have h0 : Sum.elim u v = 0 := (vectorCurrent_eq_zero_iff weylGammaRep _).mp hJ
  rcases h with hu | hv
  · exact hu (by ext i; simpa using congrFun h0 (Sum.inl i))
  · exact hv (by ext i; simpa using congrFun h0 (Sum.inr i))

private lemma weyl_spinTwoForm_ne_zero_of_03_diag {r : ℂ} (hr : (-2 * r.re) ≠ 0) :
    spinTwoForm weylGammaRep (Sum.elim ![1, 0] ![0, r]) ≠ 0 := by
  have hanti : weylGammaRep.gamma 0 * weylGammaRep.gamma 3 -
      weylGammaRep.gamma 3 * weylGammaRep.gamma 0 =
      (2 : ℂ) • (weylGammaRep.gamma 0 * weylGammaRep.gamma 3) := by
    rw [gamma_anticomm weylGammaRep (by decide : (3 : Fin 4) ≠ 0), sub_neg_eq_add, two_smul]
  have hprod : weylGammaRep.gamma 0 * weylGammaRep.gamma 3 =
      Matrix.fromBlocks !![0, -Complex.I; Complex.I, 0] 0 0
        !![0, Complex.I; -Complex.I, 0] := by
    rw [weyl_gamma0_eq, weylGammaRep_gamma, TauCeti.diracGamma_three, Matrix.fromBlocks_multiply]
    simp
  have hcomp : spinTwoFormComp weylGammaRep (Sum.elim ![1, 0] ![0, r]) 0 3 = -2 * r.re := by
    rw [spinTwoFormComp_def, hanti, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
      ← mul_assoc, show (Complex.I / 2) * (2 : ℂ) = Complex.I by ring, hprod,
      fromBlocks_mulVec_elim, diracAdjoint_weyl_elim, dotProduct_elim]
    simp [dotProduct, Fin.sum_univ_two, Complex.mul_re, Complex.mul_im]
    ring
  intro hS
  have hpair := minkowskiBilin_exteriorPower_spinTwoForm_basis weylGammaRep
    (Sum.elim ![1, 0] ![0, r]) 0 3
  rw [hS, map_zero, LinearMap.zero_apply, minkowskiBilin_basis, minkowskiBilin_basis,
    hcomp] at hpair
  norm_num at hpair; exact hr (by linarith)

/-- `weylWitnessI` belongs to Lounesto Type (i). -/
theorem weylWitnessI_hasLounestoClass :
    HasLounestoClass weylGammaRep weylWitnessI .typeI := by
  rw [weylWitnessI_def, hasLounestoClass_typeI_iff, weyl_scalarOmega1_elim,
    weyl_pseudoscalarOmega2_elim]
  refine ⟨weyl_vectorCurrent_ne_zero_elim (Or.inl fun h ↦ by simpa using congrFun h 0),
    ?_, ?_⟩ <;> simp [dotProduct, Fin.sum_univ_two]

/-- `weylWitnessII` belongs to Lounesto Type (ii). -/
theorem weylWitnessII_hasLounestoClass :
    HasLounestoClass weylGammaRep weylWitnessII .typeII := by
  rw [weylWitnessII_def, hasLounestoClass_typeII_iff, weyl_scalarOmega1_elim,
    weyl_pseudoscalarOmega2_elim]
  refine ⟨weyl_vectorCurrent_ne_zero_elim (Or.inl fun h ↦ by simpa using congrFun h 0),
    ?_, ?_⟩ <;> simp [dotProduct, Fin.sum_univ_two]

/-- `weylWitnessIII` belongs to Lounesto Type (iii). -/
theorem weylWitnessIII_hasLounestoClass :
    HasLounestoClass weylGammaRep weylWitnessIII .typeIII := by
  rw [weylWitnessIII_def, hasLounestoClass_typeIII_iff, weyl_scalarOmega1_elim,
    weyl_pseudoscalarOmega2_elim]
  refine ⟨weyl_vectorCurrent_ne_zero_elim (Or.inl fun h ↦ by simpa using congrFun h 0),
    ?_, ?_⟩ <;> simp [dotProduct, Fin.sum_univ_two]

/-- `weylWitnessIV` belongs to Lounesto Type (iv) (flag-dipole). -/
theorem weylWitnessIV_hasLounestoClass :
    HasLounestoClass weylGammaRep weylWitnessIV .typeIV := by
  rw [weylWitnessIV_def, hasLounestoClass_typeIV_iff, weyl_scalarOmega1_elim,
    weyl_pseudoscalarOmega2_elim]
  refine ⟨weyl_vectorCurrent_ne_zero_elim (Or.inl fun h ↦ by simpa using congrFun h 0),
    by simp [dotProduct, Fin.sum_univ_two], by simp [dotProduct, Fin.sum_univ_two],
    weyl_spinTwoForm_ne_zero_of_03_diag (by norm_num), ?_⟩
  intro hK
  have hK0 : minkowskiBasis.repr (axialCurrent weylGammaRep (Sum.elim ![1, 0] ![0, 2])) 0 =
      0 := by simp [hK]
  rw [axialCurrent_repr, axialCurrentComp_def, weyl_gamma0_eq, weyl_gamma5_eq,
    Matrix.fromBlocks_multiply, diracAdjoint_weyl_elim] at hK0
  simp [fromBlocks_mulVec_elim, Matrix.neg_mulVec, Matrix.one_mulVec, dotProduct,
    Fin.sum_univ_two] at hK0
  norm_num at hK0

/-- `weylWitnessV` belongs to Lounesto Type (v) (flagpole). -/
theorem weylWitnessV_hasLounestoClass :
    HasLounestoClass weylGammaRep weylWitnessV .typeV := by
  rw [weylWitnessV_def, hasLounestoClass_typeV_iff, weyl_scalarOmega1_elim,
    weyl_pseudoscalarOmega2_elim]
  refine ⟨weyl_vectorCurrent_ne_zero_elim (Or.inl fun h ↦ by simpa using congrFun h 0),
    by simp [dotProduct, Fin.sum_univ_two], by simp [dotProduct, Fin.sum_univ_two],
    weyl_spinTwoForm_ne_zero_of_03_diag (by norm_num), ?_⟩
  rw [axialCurrent_def]
  refine Finset.sum_eq_zero fun μ _ ↦ ?_
  rw [show axialCurrentComp weylGammaRep (Sum.elim ![1, 0] ![0, 1]) μ = 0 from ?_, zero_smul]
  rw [axialCurrentComp_def, weyl_gamma5_eq, diracAdjoint_weyl_elim]
  fin_cases μ <;> dsimp <;> rw [weylGammaRep_gamma]
  · rw [TauCeti.diracGamma_zero, Matrix.fromBlocks_multiply]
    simp [fromBlocks_mulVec_elim, Matrix.neg_mulVec, Matrix.one_mulVec, dotProduct,
      Fin.sum_univ_two]
  · rw [TauCeti.diracGamma_one, Matrix.fromBlocks_multiply]; simp [Matrix.mulVec, dotProduct]
  · rw [TauCeti.diracGamma_two, Matrix.fromBlocks_multiply]; simp [Matrix.mulVec, dotProduct]
  · rw [TauCeti.diracGamma_three, Matrix.fromBlocks_multiply]; simp [Matrix.mulVec, dotProduct]

/-- `weylWitnessVI` belongs to Lounesto Type (vi) (Weyl). -/
theorem weylWitnessVI_hasLounestoClass :
    HasLounestoClass weylGammaRep weylWitnessVI .typeVI := by
  let Ψ : DiracSpinor := Sum.elim ![1, 0] ![0, 0]
  change HasLounestoClass weylGammaRep Ψ .typeVI
  rw [lounesto_typeVI_iff_spinTwoForm_eq_zero]
  refine ⟨fun h ↦ by simpa [Ψ] using congrFun h (Sum.inl 0), ?_⟩
  have hchiral : gamma5 weylGammaRep *ᵥ Ψ = -Ψ := by
    rw [weyl_gamma5_eq, fromBlocks_mulVec_elim]
    ext (i | i) <;> fin_cases i <;> simp [Ψ, Matrix.neg_mulVec, Matrix.one_mulVec]
  have h5Adj : diracAdjoint weylGammaRep Ψ ᵥ* gamma5 weylGammaRep =
      diracAdjoint weylGammaRep Ψ := by
    rw [diracAdjoint_weyl_elim, weyl_gamma5_eq, elim_vecMul_fromBlocks]
    ext (i | i) <;> fin_cases i <;> simp [Matrix.vecMul_neg, Matrix.vecMul_one]
  have hScomp : ∀ μ ν : Fin 4, spinTwoFormComp weylGammaRep Ψ μ ν = 0 := fun μ ν ↦ by
    apply Complex.ofReal_injective; rw [spinTwoFormComp_cast, Complex.ofReal_zero]
    let M := weylGammaRep.gamma μ * weylGammaRep.gamma ν -
      weylGammaRep.gamma ν * weylGammaRep.gamma μ
    have hcomm : ∀ a b : Fin 4,
        weylGammaRep.gamma a * weylGammaRep.gamma b * gamma5 weylGammaRep =
          gamma5 weylGammaRep * (weylGammaRep.gamma a * weylGammaRep.gamma b) := fun a b ↦ by
      have h5a := neg_eq_iff_eq_neg.mp (gamma5_mul_gamma weylGammaRep a).symm
      have h5b := neg_eq_iff_eq_neg.mp (gamma5_mul_gamma weylGammaRep b).symm
      rw [Matrix.mul_assoc, h5b, Matrix.mul_neg, ← Matrix.mul_assoc, h5a, Matrix.neg_mul,
        neg_neg, Matrix.mul_assoc]
    have hM5 : M * gamma5 weylGammaRep = gamma5 weylGammaRep * M := by
      simp only [M, Matrix.sub_mul, Matrix.mul_sub, hcomm]
    have heq : diracAdjoint weylGammaRep Ψ ⬝ᵥ (M *ᵥ Ψ) =
        -(diracAdjoint weylGammaRep Ψ ⬝ᵥ (M *ᵥ Ψ)) := by
      nth_rw 1 [← h5Adj]
      rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, ← hM5, ← Matrix.mulVec_mulVec,
        hchiral, Matrix.mulVec_neg, dotProduct_neg]
    have hdot : diracAdjoint weylGammaRep Ψ ⬝ᵥ (M *ᵥ Ψ) = 0 := by linear_combination heq / 2
    change (Complex.I / 2) * _ = 0; rw [hdot, mul_zero]
  rw [spinTwoForm_def]; simp [hScomp]

/-- Every Lounesto spinor class is non-vacuously inhabited in `weylGammaRep`. -/
theorem exists_spinor_hasLounestoClass (c : LounestoClass) :
    ∃ Ψ : DiracSpinor, HasLounestoClass weylGammaRep Ψ c := by
  cases c
  · exact ⟨weylWitnessI, weylWitnessI_hasLounestoClass⟩
  · exact ⟨weylWitnessII, weylWitnessII_hasLounestoClass⟩
  · exact ⟨weylWitnessIII, weylWitnessIII_hasLounestoClass⟩
  · exact ⟨weylWitnessIV, weylWitnessIV_hasLounestoClass⟩
  · exact ⟨weylWitnessV, weylWitnessV_hasLounestoClass⟩
  · exact ⟨weylWitnessVI, weylWitnessVI_hasLounestoClass⟩

/-! ### 3. Duality Rotations (`\label{rotadualitat}`–`\label{rd-AB2}`) -/

/-- Duality rotation of a spacetime 2-form `S` by angle `θ`:
`S̃ = cos θ • S + sin θ • *S`. -/
noncomputable def dualityRotate (θ : ℝ) (S : ⋀[ℝ]^2 MinkowskiVec) : ⋀[ℝ]^2 MinkowskiVec :=
  Real.cos θ • S + Real.sin θ • hodgeStarTwo S

/-- Definitional unfolding of `dualityRotate`. -/
theorem dualityRotate_def (θ : ℝ) (S : ⋀[ℝ]^2 MinkowskiVec) :
    dualityRotate θ S = Real.cos θ • S + Real.sin θ • hodgeStarTwo S := by rfl

/-- Hodge dual of a rotated 2-form (`\label{rotadualitat}`, line 691):
`*(S̃) = -(sin θ • S) + cos θ • *S`. -/
theorem hodgeStarTwo_dualityRotate (θ : ℝ) (S : ⋀[ℝ]^2 MinkowskiVec) :
    hodgeStarTwo (dualityRotate θ S) = -(Real.sin θ • S) + Real.cos θ • hodgeStarTwo S := by
  rw [dualityRotate_def, map_add, map_smul, map_smul, hodgeStarTwo_hodgeStarTwo, smul_neg]; module

/-- Zero-angle duality rotation is the identity. -/
@[simp]
theorem dualityRotate_zero (S : ⋀[ℝ]^2 MinkowskiVec) : dualityRotate 0 S = S := by
  simp [dualityRotate_def]

/-- Duality rotations form an additive one-parameter group in the angle `θ`. -/
theorem dualityRotate_add (θ₁ θ₂ : ℝ) (S : ⋀[ℝ]^2 MinkowskiVec) :
    dualityRotate (θ₁ + θ₂) S = dualityRotate θ₁ (dualityRotate θ₂ S) := by
  rw [dualityRotate_def, dualityRotate_def, hodgeStarTwo_dualityRotate, dualityRotate_def,
    Real.cos_add, Real.sin_add]
  module

/-- Inverse duality rotation cancels the rotation angle. -/
theorem dualityRotate_neg (θ : ℝ) (S : ⋀[ℝ]^2 MinkowskiVec) :
    dualityRotate (-θ) (dualityRotate θ S) = S := by
  rw [← dualityRotate_add, neg_add_cancel, dualityRotate_zero]

/-- Duality rotation preserves vanishing of a 2-form. -/
@[simp]
theorem dualityRotate_eq_zero_iff (θ : ℝ) (S : ⋀[ℝ]^2 MinkowskiVec) :
    dualityRotate θ S = 0 ↔ S = 0 := by
  constructor
  · intro h
    have hinv := congrArg (dualityRotate (-θ)) h
    rw [dualityRotate_neg] at hinv; simpa [dualityRotate_def] using hinv
  · rintro rfl; simp [dualityRotate_def]

private lemma cos_two_mul_eq_sq_sub (θ : ℝ) :
    Real.cos (2 * θ) = Real.cos θ ^ 2 - Real.sin θ ^ 2 := by
  rw [Real.cos_two_mul]; linarith [Real.cos_sq_add_sin_sq θ]

/-- Combined transformation law for `(A, B)` under duality rotation
(repaired `\label{rd-AB}`, line 702). -/
theorem dualityRotate_invariantA_invariantB (θ : ℝ) (S : ⋀[ℝ]^2 MinkowskiVec) :
    invariantA (dualityRotate θ S) =
        invariantA S * Real.cos (2 * θ) + invariantB S * Real.sin (2 * θ) ∧
      invariantB (dualityRotate θ S) =
        -(invariantA S * Real.sin (2 * θ)) + invariantB S * Real.cos (2 * θ) := by
  have h11 : minkowskiBilin.exteriorPower 2 S S = -invariantA S := by rw [invariantA_eq, neg_neg]
  have h12 : minkowskiBilin.exteriorPower 2 S (hodgeStarTwo S) = -invariantB S := by
    rw [invariantB_eq, neg_neg]
  have h21 : minkowskiBilin.exteriorPower 2 (hodgeStarTwo S) S = -invariantB S := by
    simpa [RingHom.id_apply, h12] using (isSymm_minkowskiBilin.exteriorPower 2).eq
      (hodgeStarTwo S) S
  have h22 : minkowskiBilin.exteriorPower 2 (hodgeStarTwo S) (hodgeStarTwo S) =
      invariantA S := by rw [minkowskiBilin_exteriorPower_hodgeStarTwo, h11, neg_neg]
  constructor
  · rw [invariantA_eq, dualityRotate_def, cos_two_mul_eq_sq_sub, Real.sin_two_mul]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      h11, h12, h21, h22]
    ring
  · rw [invariantB_eq, hodgeStarTwo_dualityRotate, dualityRotate_def, cos_two_mul_eq_sq_sub,
      Real.sin_two_mul]
    simp only [map_add, map_neg, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      h11, h12, h21, h22]
    ring

/-- Transformation of the first quadratic scalar `A` under a duality rotation
(repaired `\label{rd-AB}`, line 702): `Ã = A cos(2θ) + B sin(2θ)`. -/
theorem invariantA_dualityRotate (θ : ℝ) (S : ⋀[ℝ]^2 MinkowskiVec) :
    invariantA (dualityRotate θ S) =
      invariantA S * Real.cos (2 * θ) + invariantB S * Real.sin (2 * θ) :=
  (dualityRotate_invariantA_invariantB θ S).1

/-- Transformation of the second quadratic scalar `B` under a duality rotation
(repaired `\label{rd-AB}`, line 702): `B̃ = -A sin(2θ) + B cos(2θ)`. -/
theorem invariantB_dualityRotate (θ : ℝ) (S : ⋀[ℝ]^2 MinkowskiVec) :
    invariantB (dualityRotate θ S) =
      -(invariantA S * Real.sin (2 * θ)) + invariantB S * Real.cos (2 * θ) :=
  (dualityRotate_invariantA_invariantB θ S).2

/-- Preservation of `A² + B²` under duality rotation. -/
theorem dualityRotate_invariant_norm_sq (θ : ℝ) (S : ⋀[ℝ]^2 MinkowskiVec) :
    invariantA (dualityRotate θ S) ^ 2 + invariantB (dualityRotate θ S) ^ 2 =
      invariantA S ^ 2 + invariantB S ^ 2 := by
  rw [invariantA_dualityRotate, invariantB_dualityRotate]
  linear_combination (invariantA S ^ 2 + invariantB S ^ 2) * Real.cos_sq_add_sin_sq (2 * θ)

/-- A duality rotation preserves regularity of a 2-form (`main.tex` line 714). -/
theorem isRegularTwoForm_dualityRotate_iff (θ : ℝ) (S : ⋀[ℝ]^2 MinkowskiVec) :
    IsRegularTwoForm (dualityRotate θ S) ↔ IsRegularTwoForm S := by
  rw [isRegularTwoForm_def, isRegularTwoForm_def, dualityRotate_invariant_norm_sq]

/-- A duality rotation preserves singularity of a 2-form (`main.tex` line 714). -/
theorem isSingularTwoForm_dualityRotate_iff (θ : ℝ) (S : ⋀[ℝ]^2 MinkowskiVec) :
    IsSingularTwoForm (dualityRotate θ S) ↔ IsSingularTwoForm S := by
  rw [isSingularTwoForm_iff_not_regular, isSingularTwoForm_iff_not_regular,
    isRegularTwoForm_dualityRotate_iff]

/-- Transformation of canonical regular form eigenvalues `(α, β)` under a duality rotation
(`\label{rd-alpha-beta}`, line 697). -/
theorem dualityRotate_regular_form (θ α β : ℝ) (l n : MinkowskiVec) :
    dualityRotate θ (α • wedgeOne n l + β • hodgeStarTwo (wedgeOne n l)) =
      (α * Real.cos θ - β * Real.sin θ) • wedgeOne n l +
        (α * Real.sin θ + β * Real.cos θ) • hodgeStarTwo (wedgeOne n l) := by
  rw [dualityRotate_def, hodgeStarTwo_regular_form, wedgeOne_swap l n, map_neg]; module

/-- Preservation of `α² + β²` under eigenvalue rotation (`main.tex` line 699). -/
theorem dualityRotate_alpha_beta_sq_add (θ α β : ℝ) :
    (α * Real.cos θ - β * Real.sin θ) ^ 2 + (α * Real.sin θ + β * Real.cos θ) ^ 2 =
      α ^ 2 + β ^ 2 := by
  linear_combination (α ^ 2 + β ^ 2) * Real.cos_sq_add_sin_sq θ

/-- Quadratic eigenvalue rotation identities (`\label{rd-AB2}`, lines 708–711). -/
theorem dualityRotate_alpha_beta_quad (θ α β : ℝ) :
    (α * Real.cos θ - β * Real.sin θ) ^ 2 - (α * Real.sin θ + β * Real.cos θ) ^ 2 =
        (α ^ 2 - β ^ 2) * Real.cos (2 * θ) - 2 * α * β * Real.sin (2 * θ) ∧
      2 * (α * Real.cos θ - β * Real.sin θ) * (α * Real.sin θ + β * Real.cos θ) =
        (α ^ 2 - β ^ 2) * Real.sin (2 * θ) + 2 * α * β * Real.cos (2 * θ) := by
  rw [cos_two_mul_eq_sq_sub, Real.sin_two_mul]; constructor <;> ring

/-- Duality rotation preserves the null eigendirections `(l, n)` of `S` and `*S` with rotated
eigenvalues `(α̃, β̃)` (`main.tex` lines 687, 697). -/
theorem dualityRotate_preserves_eigenvectors (θ : ℝ) {S : ⋀[ℝ]^2 MinkowskiVec}
    {l n : MinkowskiVec} {α β : ℝ}
    (hlS : interiorProd l S = (-α) • l) (hnS : interiorProd n S = α • n)
    (hlstar : interiorProd l (hodgeStarTwo S) = β • l)
    (hnstar : interiorProd n (hodgeStarTwo S) = (-β) • n) :
    let α' := α * Real.cos θ - β * Real.sin θ
    let β' := α * Real.sin θ + β * Real.cos θ
    interiorProd l (dualityRotate θ S) = (-α') • l ∧
      interiorProd n (dualityRotate θ S) = α' • n ∧
      interiorProd l (hodgeStarTwo (dualityRotate θ S)) = β' • l ∧
      interiorProd n (hodgeStarTwo (dualityRotate θ S)) = (-β') • n := by
  dsimp only; refine ⟨?_, ?_, ?_, ?_⟩
  · rw [dualityRotate_def, map_add, map_smul, map_smul, hlS, hlstar]; module
  · rw [dualityRotate_def, map_add, map_smul, map_smul, hnS, hnstar]; module
  · rw [hodgeStarTwo_dualityRotate, map_add, map_neg, map_smul, map_smul, hlS, hlstar]; module
  · rw [hodgeStarTwo_dualityRotate, map_add, map_neg, map_smul, map_smul, hnS, hnstar]; module

/-- Duality rotation preserves the kernel direction `l` of a singular 2-form `S` and `*S`. -/
theorem dualityRotate_preserves_kernel (θ : ℝ) {S : ⋀[ℝ]^2 MinkowskiVec} {l : MinkowskiVec}
    (hlS : interiorProd l S = 0) (hlstar : interiorProd l (hodgeStarTwo S) = 0) :
    interiorProd l (dualityRotate θ S) = 0 ∧
      interiorProd l (hodgeStarTwo (dualityRotate θ S)) = 0 :=
  ⟨by rw [dualityRotate_def, map_add, map_smul, map_smul, hlS, hlstar, smul_zero, smul_zero,
      add_zero],
    by rw [hodgeStarTwo_dualityRotate, map_add, map_neg, map_smul, map_smul, hlS, hlstar,
      smul_zero, neg_zero, smul_zero, add_zero]⟩

/-! ### 4. Chiral Spinor Duality Rotation -/

/-- Chiral duality transformation on a Dirac spinor:
`Ψ' = cos(θ/2) • Ψ + (i sin(θ/2)) • (γ⁵ Ψ)`. -/
noncomputable def chiralDualitySpinor (rep : DiracGammaRep) (θ : ℝ) (Ψ : DiracSpinor) :
    DiracSpinor :=
  (Real.cos (θ / 2) : ℂ) • Ψ + (Complex.I * Real.sin (θ / 2)) • (gamma5 rep *ᵥ Ψ)

/-- Definitional unfolding of `chiralDualitySpinor`. -/
theorem chiralDualitySpinor_def (rep : DiracGammaRep) (θ : ℝ) (Ψ : DiracSpinor) :
    chiralDualitySpinor rep θ Ψ =
      (Real.cos (θ / 2) : ℂ) • Ψ +
        (Complex.I * Real.sin (θ / 2)) • (gamma5 rep *ᵥ Ψ) := by rfl

private noncomputable def chiralDualityMat (rep : DiracGammaRep) (θ : ℝ) : DiracMatrix :=
  (Real.cos (θ / 2) : ℂ) • (1 : DiracMatrix) + (Complex.I * Real.sin (θ / 2)) • gamma5 rep

private lemma chiralDualityMat_def (rep : DiracGammaRep) (θ : ℝ) :
    chiralDualityMat rep θ =
      (Real.cos (θ / 2) : ℂ) • (1 : DiracMatrix) +
        (Complex.I * Real.sin (θ / 2)) • gamma5 rep := by rfl

private lemma chiralDualitySpinor_eq_mulVec (rep : DiracGammaRep) (θ : ℝ) (Ψ : DiracSpinor) :
    chiralDualitySpinor rep θ Ψ = chiralDualityMat rep θ *ᵥ Ψ := by
  rw [chiralDualitySpinor_def, chiralDualityMat_def, Matrix.add_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, Matrix.smul_mulVec]

private lemma chiralDualityMat_zero (rep : DiracGammaRep) :
    chiralDualityMat rep 0 = 1 := by simp [chiralDualityMat_def]

private lemma chiralDualityMat_mul (rep : DiracGammaRep) (θ₁ θ₂ : ℝ) :
    chiralDualityMat rep θ₁ * chiralDualityMat rep θ₂ = chiralDualityMat rep (θ₁ + θ₂) := by
  rw [chiralDualityMat_def, chiralDualityMat_def, chiralDualityMat_def]
  simp only [Matrix.add_mul, Matrix.mul_add, smul_mul_smul_comm, Matrix.one_mul, Matrix.mul_one,
    gamma5_mul_self]
  have hcos : (Real.cos ((θ₁ + θ₂) / 2) : ℂ) =
      (Real.cos (θ₁ / 2) : ℂ) * (Real.cos (θ₂ / 2) : ℂ) +
        (Complex.I * (Real.sin (θ₁ / 2) : ℂ)) * (Complex.I * (Real.sin (θ₂ / 2) : ℂ)) := by
    rw [add_div, Real.cos_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_mul]
    linear_combination -(Real.sin (θ₁ / 2) : ℂ) * (Real.sin (θ₂ / 2) : ℂ) * Complex.I_sq
  have hsin : Complex.I * (Real.sin ((θ₁ + θ₂) / 2) : ℂ) =
      (Real.cos (θ₁ / 2) : ℂ) * (Complex.I * (Real.sin (θ₂ / 2) : ℂ)) +
        (Complex.I * (Real.sin (θ₁ / 2) : ℂ)) * (Real.cos (θ₂ / 2) : ℂ) := by
    rw [add_div, Real.sin_add, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_mul]; ring
  rw [hcos, hsin]; module

private lemma chiralDualityMat_sq (rep : DiracGammaRep) (θ : ℝ) :
    chiralDualityMat rep θ * chiralDualityMat rep θ =
      (Real.cos θ : ℂ) • (1 : DiracMatrix) + (Complex.I * Real.sin θ) • gamma5 rep := by
  rw [chiralDualityMat_mul, chiralDualityMat_def, ← two_mul,
    mul_div_cancel_left₀ _ (by norm_num)]

private lemma chiralDualityMat_comm_gamma5 (rep : DiracGammaRep) (θ : ℝ) :
    chiralDualityMat rep θ * gamma5 rep = gamma5 rep * chiralDualityMat rep θ := by
  rw [chiralDualityMat_def]
  simp only [Matrix.add_mul, Matrix.mul_add, smul_mul_assoc, mul_smul_comm, Matrix.one_mul,
    Matrix.mul_one]

private lemma gamma_mul_chiralDualityMat (rep : DiracGammaRep) (θ : ℝ) (μ : Fin 4) :
    rep.gamma μ * chiralDualityMat rep θ = chiralDualityMat rep (-θ) * rep.gamma μ := by
  have h5 : rep.gamma μ * gamma5 rep = -(gamma5 rep * rep.gamma μ) :=
    neg_eq_iff_eq_neg.mp (gamma5_mul_gamma rep μ).symm
  rw [chiralDualityMat_def, chiralDualityMat_def]
  simp only [Matrix.mul_add, Matrix.add_mul, mul_smul_comm, smul_mul_assoc, Matrix.mul_one,
    Matrix.one_mul, h5, smul_neg, neg_div, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg,
    mul_neg, neg_smul, Matrix.neg_mul]

private lemma diracAdjoint_chiralDualitySpinor_dotProduct_mulVec (rep : DiracGammaRep)
    (θ : ℝ) (M : DiracMatrix) (Ψ : DiracSpinor) :
    diracAdjoint rep (chiralDualitySpinor rep θ Ψ) ⬝ᵥ
        (M *ᵥ chiralDualitySpinor rep θ Ψ) =
      diracAdjoint rep Ψ ⬝ᵥ
        ((chiralDualityMat rep θ * M * chiralDualityMat rep θ) *ᵥ Ψ) := by
  have hstar : star (chiralDualityMat rep θ *ᵥ Ψ) = star Ψ ᵥ* (chiralDualityMat rep θ)ᴴ := by
    ext i; simp [Matrix.mulVec, Matrix.vecMul, dotProduct, Matrix.conjTranspose_apply, mul_comm]
  have hconj : (chiralDualityMat rep θ)ᴴ * rep.gamma 0 =
      rep.gamma 0 * chiralDualityMat rep θ := by
    rw [chiralDualityMat_def]
    simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      gamma5_conjTranspose, Complex.star_def, Complex.conj_ofReal, map_mul, Complex.conj_I,
      Matrix.add_mul, smul_mul_assoc, Matrix.one_mul, gamma5_mul_gamma, smul_neg, neg_mul,
      neg_smul, neg_neg, Matrix.mul_add, mul_smul_comm, Matrix.mul_one]
  rw [chiralDualitySpinor_eq_mulVec, diracAdjoint_def, hstar, Matrix.vecMul_vecMul, hconj,
    ← Matrix.vecMul_vecMul, ← diracAdjoint_def, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

/-- Zero-angle chiral spinor duality rotation is the identity. -/
@[simp]
theorem chiralDualitySpinor_zero (rep : DiracGammaRep) (Ψ : DiracSpinor) :
    chiralDualitySpinor rep 0 Ψ = Ψ := by
  rw [chiralDualitySpinor_eq_mulVec, chiralDualityMat_zero, Matrix.one_mulVec]

/-- Chiral spinor duality rotations form an additive one-parameter group. -/
theorem chiralDualitySpinor_add (rep : DiracGammaRep) (θ₁ θ₂ : ℝ) (Ψ : DiracSpinor) :
    chiralDualitySpinor rep (θ₁ + θ₂) Ψ =
      chiralDualitySpinor rep θ₁ (chiralDualitySpinor rep θ₂ Ψ) := by
  rw [chiralDualitySpinor_eq_mulVec, chiralDualitySpinor_eq_mulVec,
    chiralDualitySpinor_eq_mulVec, Matrix.mulVec_mulVec, chiralDualityMat_mul]

/-- Chiral spinor duality rotation preserves vanishing. -/
@[simp]
theorem chiralDualitySpinor_eq_zero_iff (rep : DiracGammaRep) (θ : ℝ) (Ψ : DiracSpinor) :
    chiralDualitySpinor rep θ Ψ = 0 ↔ Ψ = 0 := by
  constructor
  · intro h
    have hinv := congrArg (chiralDualitySpinor rep (-θ)) h
    rw [← chiralDualitySpinor_add, neg_add_cancel, chiralDualitySpinor_zero] at hinv
    simpa [chiralDualitySpinor_def] using hinv
  · rintro rfl; simp [chiralDualitySpinor_def]

/-- Transformation of `Ω₁ = scalarOmega1` under `chiralDualitySpinor`:
`β̃ = α sin θ + β cos θ`. -/
theorem scalarOmega1_chiralDualitySpinor (rep : DiracGammaRep) (θ : ℝ) (Ψ : DiracSpinor) :
    scalarOmega1 rep (chiralDualitySpinor rep θ Ψ) =
      pseudoscalarOmega2 rep Ψ * Real.sin θ + scalarOmega1 rep Ψ * Real.cos θ := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_add, Complex.ofReal_mul, scalarOmega1_cast]
  nth_rw 2 [← Matrix.one_mulVec (chiralDualitySpinor rep θ Ψ)]
  rw [diracAdjoint_chiralDualitySpinor_dotProduct_mulVec, Matrix.mul_one, chiralDualityMat_sq,
    Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    ← scalarOmega1_cast]
  have h2 : diracAdjoint rep Ψ ⬝ᵥ (gamma5 rep *ᵥ Ψ) =
      (-Complex.I) * (pseudoscalarOmega2 rep Ψ : ℂ) := by
    rw [pseudoscalarOmega2_cast]; ring_nf; rw [Complex.I_sq]; ring
  rw [h2]
  linear_combination -(Real.sin θ : ℂ) * (pseudoscalarOmega2 rep Ψ : ℂ) * Complex.I_sq

/-- Transformation of `Ω₂ = pseudoscalarOmega2` under `chiralDualitySpinor`:
`α̃ = α cos θ - β sin θ`. -/
theorem pseudoscalarOmega2_chiralDualitySpinor (rep : DiracGammaRep) (θ : ℝ) (Ψ : DiracSpinor) :
    pseudoscalarOmega2 rep (chiralDualitySpinor rep θ Ψ) =
      pseudoscalarOmega2 rep Ψ * Real.cos θ - scalarOmega1 rep Ψ * Real.sin θ := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sub, Complex.ofReal_mul, pseudoscalarOmega2_cast]
  rw [diracAdjoint_chiralDualitySpinor_dotProduct_mulVec, Matrix.mul_assoc,
    ← chiralDualityMat_comm_gamma5, ← Matrix.mul_assoc, chiralDualityMat_sq]
  simp only [Matrix.add_mul, smul_mul_assoc, Matrix.one_mul, gamma5_mul_self,
    Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add, dotProduct_smul,
    smul_eq_mul, ← scalarOmega1_cast, mul_add]
  linear_combination (Real.sin θ : ℂ) * (scalarOmega1 rep Ψ : ℂ) * Complex.I_sq

/-- Invariance of the vector current `J` under `chiralDualitySpinor`. -/
@[simp]
theorem vectorCurrent_chiralDualitySpinor (rep : DiracGammaRep) (θ : ℝ) (Ψ : DiracSpinor) :
    vectorCurrent rep (chiralDualitySpinor rep θ Ψ) = vectorCurrent rep Ψ := by
  rw [vectorCurrent_def, vectorCurrent_def]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_; congr 1; apply Complex.ofReal_injective
  rw [vectorCurrentComp_cast, vectorCurrentComp_cast,
    diracAdjoint_chiralDualitySpinor_dotProduct_mulVec, Matrix.mul_assoc,
    gamma_mul_chiralDualityMat, ← Matrix.mul_assoc, chiralDualityMat_mul, add_neg_cancel,
    chiralDualityMat_zero, Matrix.one_mul]

/-- Invariance of the axial current `K` under `chiralDualitySpinor`. -/
@[simp]
theorem axialCurrent_chiralDualitySpinor (rep : DiracGammaRep) (θ : ℝ) (Ψ : DiracSpinor) :
    axialCurrent rep (chiralDualitySpinor rep θ Ψ) = axialCurrent rep Ψ := by
  rw [axialCurrent_def, axialCurrent_def]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_; congr 1; apply Complex.ofReal_injective
  have hM : chiralDualityMat rep θ * (rep.gamma μ * gamma5 rep) * chiralDualityMat rep θ =
      rep.gamma μ * gamma5 rep := by
    rw [Matrix.mul_assoc (chiralDualityMat rep θ), Matrix.mul_assoc (rep.gamma μ),
      ← chiralDualityMat_comm_gamma5, ← Matrix.mul_assoc (rep.gamma μ),
      gamma_mul_chiralDualityMat, ← Matrix.mul_assoc (chiralDualityMat rep θ),
      ← Matrix.mul_assoc (chiralDualityMat rep θ), chiralDualityMat_mul, add_neg_cancel,
      chiralDualityMat_zero, Matrix.one_mul]
  rw [axialCurrentComp_cast, axialCurrentComp_cast,
    diracAdjoint_chiralDualitySpinor_dotProduct_mulVec, hM]

private lemma gamma5_conj_mul (rep : DiracGammaRep) (A B : DiracMatrix) :
    gamma5 rep * (A * B) * gamma5 rep =
      (gamma5 rep * A * gamma5 rep) * (gamma5 rep * B * gamma5 rep) := by
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (gamma5 rep) (gamma5 rep), gamma5_mul_self, Matrix.one_mul]

private lemma trace_eq_zero_of_gamma5_conj (rep : DiracGammaRep) {M : DiracMatrix}
    (h : gamma5 rep * M * gamma5 rep = -M) : M.trace = 0 := by
  have htr := congrArg Matrix.trace h
  rw [Matrix.trace_neg, Matrix.trace_mul_comm (gamma5 rep * M), ← Matrix.mul_assoc,
    gamma5_mul_self, Matrix.one_mul] at htr
  exact (mul_eq_zero.mp (by linear_combination htr : (2 : ℂ) * M.trace = 0)).resolve_left
    (by norm_num)

private lemma diracAdjoint_bivectorCov (rep : DiracGammaRep) (Ψ : DiracSpinor)
    (T : ⋀[ℝ]^2 MinkowskiVec) :
    diracAdjoint rep Ψ ⬝ᵥ (bivectorCov rep T *ᵥ Ψ) =
      (-Complex.I) * (minkowskiBilin.exteriorPower 2 (spinTwoForm rep Ψ) T : ℂ) := by
  have hB : gamma5 rep * bivectorCov rep T * gamma5 rep = bivectorCov rep T := by
    rw [gamma5_mul_bivectorCov, Matrix.mul_assoc, gamma5_mul_self, Matrix.mul_one]
  have hcu : ∀ u : MinkowskiVec,
      gamma5 rep * cliffordVecCov rep u * gamma5 rep = -cliffordVecCov rep u := fun u ↦ by
    rw [neg_eq_iff_eq_neg.mp (cliffordVecCov_mul_gamma5 rep u).symm, Matrix.neg_mul,
      Matrix.mul_assoc, gamma5_mul_self, Matrix.mul_one]
  have htrJB : (cliffordVecCov rep (vectorCurrent rep Ψ) * bivectorCov rep T).trace = 0 :=
    trace_eq_zero_of_gamma5_conj rep (by rw [gamma5_conj_mul, hcu, hB, Matrix.neg_mul])
  have htrKB :
      (cliffordVecCov rep (axialCurrent rep Ψ) * gamma5 rep * bivectorCov rep T).trace = 0 :=
    trace_eq_zero_of_gamma5_conj rep (by
      rw [gamma5_conj_mul, hB, ← Matrix.mul_assoc (gamma5 rep), hcu, Matrix.neg_mul,
        Matrix.neg_mul])
  have htr := trace_spinorOuterProd_mul rep Ψ (bivectorCov rep T)
  rw [spinorOuterProd_eq_cov] at htr
  simp only [Matrix.sub_mul, Matrix.add_mul, smul_mul_assoc, Matrix.one_mul, Matrix.trace_sub,
    Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, trace_bivectorCov, htrJB,
    trace_bivectorCov_mul_bivectorCov, htrKB, Matrix.trace_mul_comm (gamma5 rep),
    trace_bivectorCov_mul_gamma5, mul_zero, sub_zero, zero_add] at htr
  exact mul_left_cancel₀ (by norm_num : (4 : ℂ) ≠ 0)
    (by linear_combination -htr : (4 : ℂ) * _ = (4 : ℂ) * _)

/-- Transformation of the spin 2-form `S` under `chiralDualitySpinor`:
`S(Ψ') = dualityRotate θ (S(Ψ))`. -/
theorem spinTwoForm_chiralDualitySpinor (rep : DiracGammaRep) (θ : ℝ) (Ψ : DiracSpinor) :
    spinTwoForm rep (chiralDualitySpinor rep θ Ψ) = dualityRotate θ (spinTwoForm rep Ψ) := by
  refine ext_exteriorPower_two_of_forall fun T ↦ ?_
  have hcomm : bivectorCov rep T * chiralDualityMat rep θ =
      chiralDualityMat rep θ * bivectorCov rep T := by
    rw [chiralDualityMat_def]
    simp only [Matrix.mul_add, Matrix.add_mul, mul_smul_comm, smul_mul_assoc, Matrix.mul_one,
      Matrix.one_mul, gamma5_mul_bivectorCov]
  have hpairC : (-Complex.I) *
      (minkowskiBilin.exteriorPower 2 (spinTwoForm rep (chiralDualitySpinor rep θ Ψ)) T : ℂ) =
      (-Complex.I) *
        (minkowskiBilin.exteriorPower 2 (dualityRotate θ (spinTwoForm rep Ψ)) T : ℂ) := by
    rw [← diracAdjoint_bivectorCov, diracAdjoint_chiralDualitySpinor_dotProduct_mulVec,
      Matrix.mul_assoc, hcomm, ← Matrix.mul_assoc, chiralDualityMat_sq, Matrix.add_mul,
      smul_mul_assoc, smul_mul_assoc, Matrix.one_mul, Matrix.add_mulVec, Matrix.smul_mulVec,
      Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul,
      smul_eq_mul, gamma5_mul_bivectorCov, bivectorCov_mul_gamma5, Matrix.smul_mulVec,
      dotProduct_smul, smul_eq_mul, diracAdjoint_bivectorCov, diracAdjoint_bivectorCov]
    have hstar : minkowskiBilin.exteriorPower 2 (spinTwoForm rep Ψ) (hodgeStarTwo T) =
        minkowskiBilin.exteriorPower 2 (hodgeStarTwo (spinTwoForm rep Ψ)) T := by
      have h1 := minkowskiBilin_exteriorPower_hodgeStarTwo (hodgeStarTwo (spinTwoForm rep Ψ)) T
      rwa [hodgeStarTwo_hodgeStarTwo, map_neg, LinearMap.neg_apply, neg_inj] at h1
    rw [dualityRotate_def, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
      map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, ← hstar]
    simp only [Complex.ofReal_add, Complex.ofReal_mul]
    linear_combination Complex.I * (Real.sin θ : ℂ) *
      (minkowskiBilin.exteriorPower 2 (spinTwoForm rep Ψ) (hodgeStarTwo T) : ℂ) * Complex.I_sq
  exact Complex.ofReal_injective (mul_left_cancel₀ (neg_ne_zero.mpr Complex.I_ne_zero) hpairC)

/-- Chiral spinor duality rotation preserves regularity of `spinTwoForm rep Ψ`. -/
theorem isRegularTwoForm_spinTwoForm_chiralDualitySpinor_iff (rep : DiracGammaRep)
    (θ : ℝ) (Ψ : DiracSpinor) :
    IsRegularTwoForm (spinTwoForm rep (chiralDualitySpinor rep θ Ψ)) ↔
      IsRegularTwoForm (spinTwoForm rep Ψ) := by
  rw [spinTwoForm_chiralDualitySpinor, isRegularTwoForm_dualityRotate_iff]

/-- Chiral spinor duality rotation preserves singularity of `spinTwoForm rep Ψ`. -/
theorem isSingularTwoForm_spinTwoForm_chiralDualitySpinor_iff (rep : DiracGammaRep)
    (θ : ℝ) (Ψ : DiracSpinor) :
    IsSingularTwoForm (spinTwoForm rep (chiralDualitySpinor rep θ Ψ)) ↔
      IsSingularTwoForm (spinTwoForm rep Ψ) := by
  rw [spinTwoForm_chiralDualitySpinor, isSingularTwoForm_dualityRotate_iff]

/-- Chiral spinor duality rotation preserves Lounesto Type (iv) (`main.tex` line 714). -/
theorem hasLounestoClass_typeIV_chiralDualitySpinor_iff (rep : DiracGammaRep) (θ : ℝ)
    (Ψ : DiracSpinor) :
    HasLounestoClass rep (chiralDualitySpinor rep θ Ψ) .typeIV ↔
      HasLounestoClass rep Ψ .typeIV := by
  have hsing := isSingularTwoForm_spinTwoForm_chiralDualitySpinor_iff rep θ Ψ
  rw [isSingularTwoForm_spinTwoForm_iff, isSingularTwoForm_spinTwoForm_iff] at hsing
  simp only [ne_eq, hasLounestoClass_typeIV_iff, vectorCurrent_chiralDualitySpinor,
    axialCurrent_chiralDualitySpinor, spinTwoForm_chiralDualitySpinor, dualityRotate_eq_zero_iff]
  exact ⟨fun ⟨hJ, hα, hβ, hS, hK⟩ ↦
      ⟨hJ, (hsing.mp ⟨hα, hβ⟩).1, (hsing.mp ⟨hα, hβ⟩).2, hS, hK⟩,
    fun ⟨hJ, hα, hβ, hS, hK⟩ ↦
      ⟨hJ, (hsing.mpr ⟨hα, hβ⟩).1, (hsing.mpr ⟨hα, hβ⟩).2, hS, hK⟩⟩

/-- Chiral spinor duality rotation preserves Lounesto Type (v) (`main.tex` line 714). -/
theorem hasLounestoClass_typeV_chiralDualitySpinor_iff (rep : DiracGammaRep) (θ : ℝ)
    (Ψ : DiracSpinor) :
    HasLounestoClass rep (chiralDualitySpinor rep θ Ψ) .typeV ↔
      HasLounestoClass rep Ψ .typeV := by
  have hsing := isSingularTwoForm_spinTwoForm_chiralDualitySpinor_iff rep θ Ψ
  rw [isSingularTwoForm_spinTwoForm_iff, isSingularTwoForm_spinTwoForm_iff] at hsing
  simp only [ne_eq, hasLounestoClass_typeV_iff, vectorCurrent_chiralDualitySpinor,
    axialCurrent_chiralDualitySpinor, spinTwoForm_chiralDualitySpinor, dualityRotate_eq_zero_iff]
  exact ⟨fun ⟨hJ, hα, hβ, hS, hK⟩ ↦
      ⟨hJ, (hsing.mp ⟨hα, hβ⟩).1, (hsing.mp ⟨hα, hβ⟩).2, hS, hK⟩,
    fun ⟨hJ, hα, hβ, hS, hK⟩ ↦
      ⟨hJ, (hsing.mpr ⟨hα, hβ⟩).1, (hsing.mpr ⟨hα, hβ⟩).2, hS, hK⟩⟩

/-- Chiral spinor duality rotation preserves Lounesto Type (vi) (`main.tex` line 714). -/
theorem hasLounestoClass_typeVI_chiralDualitySpinor_iff (rep : DiracGammaRep) (θ : ℝ)
    (Ψ : DiracSpinor) :
    HasLounestoClass rep (chiralDualitySpinor rep θ Ψ) .typeVI ↔
      HasLounestoClass rep Ψ .typeVI := by
  simp only [ne_eq, lounesto_typeVI_iff_spinTwoForm_eq_zero, chiralDualitySpinor_eq_zero_iff,
    spinTwoForm_chiralDualitySpinor, dualityRotate_eq_zero_iff]

/-- Every regular spinor can be rotated by `chiralDualitySpinor` into Lounesto Type (ii)
(`main.tex` line 714). -/
theorem exists_chiralDualitySpinor_typeII_of_regular {rep : DiracGammaRep} {Ψ : DiracSpinor}
    (hreg : IsRegularTwoForm (spinTwoForm rep Ψ)) :
    ∃ θ : ℝ, HasLounestoClass rep (chiralDualitySpinor rep θ Ψ) .typeII := by
  have hnz := (isRegularTwoForm_spinTwoForm_iff rep Ψ).mp hreg
  have hJ : vectorCurrent rep Ψ ≠ 0 :=
    mt (vectorCurrent_eq_zero_iff rep Ψ).mp (ne_zero_of_isRegularTwoForm_spinTwoForm hreg)
  let z : ℂ := ⟨scalarOmega1 rep Ψ, pseudoscalarOmega2 rep Ψ⟩
  have hz : z ≠ 0 := fun h0 ↦
    hnz.elim (fun hα ↦ hα (by simpa [z] using congrArg Complex.im h0))
      (fun hβ ↦ hβ (by simpa [z] using congrArg Complex.re h0))
  have hcos : Real.cos (Complex.arg z) = scalarOmega1 rep Ψ / ‖z‖ := by
    simpa [z] using Complex.cos_arg hz
  have hsin : Real.sin (Complex.arg z) = pseudoscalarOmega2 rep Ψ / ‖z‖ := by
    simpa [z] using Complex.sin_arg z
  have hnorm_ne : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  have hnorm_sq : ‖z‖ ^ 2 = scalarOmega1 rep Ψ ^ 2 + pseudoscalarOmega2 rep Ψ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; dsimp only [z]; ring
  refine ⟨Complex.arg z, (hasLounestoClass_typeII_iff rep _).mpr ⟨?_, ?_, ?_⟩⟩
  · rw [vectorCurrent_chiralDualitySpinor]; exact hJ
  · rw [pseudoscalarOmega2_chiralDualitySpinor, hcos, hsin]; ring
  · rw [scalarOmega1_chiralDualitySpinor, hcos, hsin]
    have hval : pseudoscalarOmega2 rep Ψ * (pseudoscalarOmega2 rep Ψ / ‖z‖) +
        scalarOmega1 rep Ψ * (scalarOmega1 rep Ψ / ‖z‖) = ‖z‖ := by
      field_simp [hnorm_ne]; linarith [hnorm_sq]
    rwa [hval]

/-- Every regular spinor can be rotated by `chiralDualitySpinor` into Lounesto Type (iii)
(`main.tex` line 714). -/
theorem exists_chiralDualitySpinor_typeIII_of_regular {rep : DiracGammaRep} {Ψ : DiracSpinor}
    (hreg : IsRegularTwoForm (spinTwoForm rep Ψ)) :
    ∃ θ : ℝ, HasLounestoClass rep (chiralDualitySpinor rep θ Ψ) .typeIII := by
  obtain ⟨θ, hII⟩ := exists_chiralDualitySpinor_typeII_of_regular hreg
  obtain ⟨hJ, hα, hβ⟩ := (hasLounestoClass_typeII_iff rep _).mp hII
  refine ⟨Real.pi / 2 + θ, (hasLounestoClass_typeIII_iff rep _).mpr ⟨?_, ?_, ?_⟩⟩
  · rw [vectorCurrent_chiralDualitySpinor] at hJ ⊢; exact hJ
  · rw [chiralDualitySpinor_add, pseudoscalarOmega2_chiralDualitySpinor, hα,
      Real.cos_pi_div_two, Real.sin_pi_div_two]
    simpa using neg_ne_zero.mpr hβ
  · rw [chiralDualitySpinor_add, scalarOmega1_chiralDualitySpinor, hα,
      Real.cos_pi_div_two, Real.sin_pi_div_two]; ring

/-- Every regular spinor can be rotated by `chiralDualitySpinor` into Lounesto Type (i)
(`main.tex` line 714). -/
theorem exists_chiralDualitySpinor_typeI_of_regular {rep : DiracGammaRep} {Ψ : DiracSpinor}
    (hreg : IsRegularTwoForm (spinTwoForm rep Ψ)) :
    ∃ θ : ℝ, HasLounestoClass rep (chiralDualitySpinor rep θ Ψ) .typeI := by
  obtain ⟨θ, hII⟩ := exists_chiralDualitySpinor_typeII_of_regular hreg
  obtain ⟨hJ, hα, hβ⟩ := (hasLounestoClass_typeII_iff rep _).mp hII
  have hcos_ne : Real.cos (Real.pi / 4) ≠ 0 := by rw [Real.cos_pi_div_four]; positivity
  have hsin_ne : Real.sin (Real.pi / 4) ≠ 0 := by rw [Real.sin_pi_div_four]; positivity
  refine ⟨Real.pi / 4 + θ, (hasLounestoClass_typeI_iff rep _).mpr ⟨?_, ?_, ?_⟩⟩
  · rw [vectorCurrent_chiralDualitySpinor] at hJ ⊢; exact hJ
  · rw [chiralDualitySpinor_add, pseudoscalarOmega2_chiralDualitySpinor, hα, zero_mul, zero_sub,
      neg_ne_zero]
    exact mul_ne_zero hβ hsin_ne
  · rw [chiralDualitySpinor_add, scalarOmega1_chiralDualitySpinor, hα, zero_mul, zero_add]
    exact mul_ne_zero hβ hcos_ne

/-- A chiral duality rotation can move any regular spinor to any of the regular Lounesto classes
Types (i), (ii), or (iii) (`main.tex` line 714). -/
theorem exists_chiralDualitySpinor_of_regular {rep : DiracGammaRep} {Ψ : DiracSpinor}
    (hreg : IsRegularTwoForm (spinTwoForm rep Ψ)) {c : LounestoClass}
    (hc : c = .typeI ∨ c = .typeII ∨ c = .typeIII) :
    ∃ θ : ℝ, HasLounestoClass rep (chiralDualitySpinor rep θ Ψ) c := by
  rcases hc with rfl | rfl | rfl
  · exact exists_chiralDualitySpinor_typeI_of_regular hreg
  · exact exists_chiralDualitySpinor_typeII_of_regular hreg
  · exact exists_chiralDualitySpinor_typeIII_of_regular hreg

end Papers.arxiv_2206_00639
