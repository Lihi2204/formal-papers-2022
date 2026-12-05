module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yogesh Trivedi, Ram Singh, Anushaya
   Mohapatra, "The evolutionary stability of partial migration with Allee effects",
   arXiv:2203.00321 (v1), https://arxiv.org/abs/2203.00321. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.PerronReducible
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import PaperLib.Analysis.ODE.RouthHurwitz
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Order.IntermediateValue

/-!
# Stage-Structured Partial Migration Model with Strong Migrant Allee Effect

Foundational definitions, basic reproduction number formulas, standing fertility and competition
hypotheses, carrying capacities, threshold strategy analysis, and positive equilibrium reductions
for the stage-structured partial-migration model of Trivedi, Singh, and Mohapatra
(`arXiv:2203.00321v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2203_00321.nonnegCone`, `Papers.arxiv_2203_00321.posCone`: nonnegative and
  strictly positive state cones in `Fin 3 → ℝ`.
* `Papers.arxiv_2203_00321.competingMigrant`, `Papers.arxiv_2203_00321.competingNonMigrant`,
  `Papers.arxiv_2203_00321.popMatrix`, `Papers.arxiv_2203_00321.popStep`: competing adult
  densities, stage-structured projection matrix, and discrete-time population map.
* `Papers.arxiv_2203_00321.fertMatrix`, `Papers.arxiv_2203_00321.transMatrix`,
  `Papers.arxiv_2203_00321.nextGenMatrix`, `Papers.arxiv_2203_00321.r0M`,
  `Papers.arxiv_2203_00321.r0N`, `Papers.arxiv_2203_00321.r0`,
  `Papers.arxiv_2203_00321.perronRoot_nextGenMatrix`,
  `Papers.arxiv_2203_00321.perronRoot_popMatrix`: fertility-transition splitting, next-generation
  matrix, and spectral-radius identities.
* `Papers.arxiv_2203_00321.IsMigrantAlleeFertility`,
  `Papers.arxiv_2203_00321.IsDecreasingFertility`,
  `Papers.arxiv_2203_00321.IsSubthresholdUniqueness`: standing migrant Allee, decreasing
  non-migrant fertility, and subthreshold uniqueness assumptions.
* `Papers.arxiv_2203_00321.migrantAlleeThreshold`,
  `Papers.arxiv_2203_00321.migrantCarryingCapacity`,
  `Papers.arxiv_2203_00321.nonMigrantCarryingCapacity`,
  `Papers.arxiv_2203_00321.predationAlleeFertility`: morph carrying capacities, migrant Allee
  threshold, and saturating-predator fertility example.
* `Papers.arxiv_2203_00321.phiThreshold`, `Papers.arxiv_2203_00321.d1`,
  `Papers.arxiv_2203_00321.d2`, `Papers.arxiv_2203_00321.qPhi`,
  `Papers.arxiv_2203_00321.upperEggEquilibrium`,
  `Papers.arxiv_2203_00321.upperPositiveEquilibrium`: zero-state reproduction threshold,
  scalar equilibrium reduction, unique supercritical root, and positive fixed-point bijection.

## Source correspondence

Corresponds to `PM-Allee-Effect-Ess-V2.tex` (`arXiv:2203.00321v1`),
Section 2:
* , , , , :
  `nonnegCone`, `posCone`, `competingMigrant`, `competingNonMigrant`, `popMatrix`, `popStep`,
  `fertMatrix`, `transMatrix`, `nextGenMatrix`, `r0M`, `r0N`, `r0`,
  `spectralRadius_nextGenMatrix`, `perronRoot_nextGenMatrix`, `perronRoot_popMatrix`.
* , , , :
  `IsMigrantAlleeFertility`, `migrant_only_fixedPoint_eq_zero_of_peak_lt_one`,
  `migrantAlleeThreshold`, `migrantCarryingCapacity`, `migrant_roots_eq_pair`,
  `predationAlleeFertility`, `isMigrantAlleeFertility_predationAlleeFertility`,
  `isMigrantAlleeFertility_five_one`, `IsDecreasingFertility`, `nonMigrantCarryingCapacity`,
  `nonMigrant_roots_eq_singleton`, `IsSubthresholdUniqueness`.
* , , :
  `phiThreshold`, `origin_r0_eq_one_iff`, `origin_r0_gt_one_of_lt_phiThreshold`,
  `origin_r0_lt_one_of_phiThreshold_lt`, `d1`, `d2`, `qPhi`, `fPhiM`, `fPhiN`,
  `one_lt_mul_fN_div_iff_c0_lt_mul_carryingCapacity`, `existsUnique_qPhi_eq_one_gt_crit`,
  `upperEggEquilibrium`, `upperPositiveEquilibrium`, `nonMigrantBoundaryEquilibrium`,
  `migrantStableBoundaryEquilibrium`, `migrantThresholdBoundaryEquilibrium`,
  `popStep_eq_self_iff_qPhi_eq_one`.

## Formalization Notes

Standing fertility assumptions `IsMigrantAlleeFertility` and `IsDecreasingFertility` include
eventual subcriticality (`∃ z > C₀, s_M f_M(z) < 1` and `∃ z > 0, s_N f_N(z) < 1`) required for
carrying-capacity existence; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2203_00321

open Filter Matrix Polynomial Topology

/-! ### 1. State Cones, Competing Densities, and Stage-Structured Map -/

/-- The nonnegative orthant `ℝ³₊` of stage abundances `(x₁, x_M, x_N)`. -/
def nonnegCone : Set (Fin 3 → ℝ) := {x | ∀ i, 0 ≤ x i}

theorem nonnegCone_def : nonnegCone = {x : Fin 3 → ℝ | ∀ i, 0 ≤ x i} := by rfl

@[simp, grind =]
theorem mem_nonnegCone_iff {x : Fin 3 → ℝ} : x ∈ nonnegCone ↔ ∀ i, 0 ≤ x i := by rfl

theorem zero_mem_nonnegCone : (0 : Fin 3 → ℝ) ∈ nonnegCone := fun _ ↦ le_rfl

/-- The strictly positive orthant of stage abundances `(x₁, x_M, x_N)` with all stages present. -/
def posCone : Set (Fin 3 → ℝ) := {x | ∀ i, 0 < x i}

theorem posCone_def : posCone = {x : Fin 3 → ℝ | ∀ i, 0 < x i} := by rfl

@[simp, grind =]
theorem mem_posCone_iff {x : Fin 3 → ℝ} : x ∈ posCone ↔ ∀ i, 0 < x i := by rfl

theorem posCone_subset_nonnegCone : posCone ⊆ nonnegCone := fun _ hx i ↦ (hx i).le

/-- Total effective density `z_M = x_M + p x_N` competing with migrant adults. -/
def competingMigrant (p : ℝ) (x : Fin 3 → ℝ) : ℝ := x 1 + p * x 2

theorem competingMigrant_def : competingMigrant = fun (p : ℝ) (x : Fin 3 → ℝ) ↦ x 1 + p * x 2 := by
  rfl

@[grind =]
theorem competingMigrant_apply (p : ℝ) (x : Fin 3 → ℝ) :
    competingMigrant p x = x 1 + p * x 2 := by rfl

@[simp, grind =]
theorem competingMigrant_zero (p : ℝ) : competingMigrant p 0 = 0 := by simp [competingMigrant_apply]

@[simp, grind =]
theorem competingMigrant_cons (p x₀ x₁ x₂ : ℝ) :
    competingMigrant p ![x₀, x₁, x₂] = x₁ + p * x₂ := by rfl

theorem competingMigrant_nonneg {p : ℝ} (hp : 0 ≤ p) {x : Fin 3 → ℝ} (hx : x ∈ nonnegCone) :
    0 ≤ competingMigrant p x := by
  rw [competingMigrant_apply]
  exact add_nonneg (hx 1) (mul_nonneg hp (hx 2))

theorem competingMigrant_pos {p : ℝ} (hp : 0 ≤ p) {x : Fin 3 → ℝ} (hx : x ∈ posCone) :
    0 < competingMigrant p x := by
  rw [competingMigrant_apply]
  exact add_pos_of_pos_of_nonneg (hx 1) (mul_nonneg hp (hx 2).le)

/-- Total effective density `z_N = x_N + q x_M` competing with non-migrant adults. -/
def competingNonMigrant (q : ℝ) (x : Fin 3 → ℝ) : ℝ := x 2 + q * x 1

theorem competingNonMigrant_def :
    competingNonMigrant = fun (q : ℝ) (x : Fin 3 → ℝ) ↦ x 2 + q * x 1 := by rfl

@[grind =]
theorem competingNonMigrant_apply (q : ℝ) (x : Fin 3 → ℝ) :
    competingNonMigrant q x = x 2 + q * x 1 := by rfl

@[simp, grind =]
theorem competingNonMigrant_zero (q : ℝ) : competingNonMigrant q 0 = 0 := by
  simp [competingNonMigrant_apply]

@[simp, grind =]
theorem competingNonMigrant_cons (q x₀ x₁ x₂ : ℝ) :
    competingNonMigrant q ![x₀, x₁, x₂] = x₂ + q * x₁ := by rfl

theorem competingNonMigrant_nonneg {q : ℝ} (hq : 0 ≤ q) {x : Fin 3 → ℝ} (hx : x ∈ nonnegCone) :
    0 ≤ competingNonMigrant q x := by
  rw [competingNonMigrant_apply]
  exact add_nonneg (hx 2) (mul_nonneg hq (hx 1))

theorem competingNonMigrant_pos {q : ℝ} (hq : 0 ≤ q) {x : Fin 3 → ℝ} (hx : x ∈ posCone) :
    0 < competingNonMigrant q x := by
  rw [competingNonMigrant_apply]
  exact add_pos_of_pos_of_nonneg (hx 2) (mul_nonneg hq (hx 1).le)

/-- Density-dependent stage projection matrix mapping `(x₁, x_M, x_N)` under strategy `φ`. -/
def popMatrix (fM fN : ℝ → ℝ) (sM sN p q φ : ℝ) (x : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![0, fM (competingMigrant p x), fN (competingNonMigrant q x)],
    ![φ * sM, 0, 0], ![(1 - φ) * sN, 0, 0]]

theorem popMatrix_def :
    popMatrix = fun (fM fN : ℝ → ℝ) (sM sN p q φ : ℝ) (x : Fin 3 → ℝ) ↦
      Matrix.of ![![0, fM (competingMigrant p x), fN (competingNonMigrant q x)],
        ![φ * sM, 0, 0], ![(1 - φ) * sN, 0, 0]] := by rfl

@[simp, grind =] theorem popMatrix_zero_zero (fM fN : ℝ → ℝ) (sM sN p q φ : ℝ) (x : Fin 3 → ℝ) :
    popMatrix fM fN sM sN p q φ x 0 0 = 0 := by rfl
@[simp, grind =] theorem popMatrix_zero_one (fM fN : ℝ → ℝ) (sM sN p q φ : ℝ) (x : Fin 3 → ℝ) :
    popMatrix fM fN sM sN p q φ x 0 1 = fM (competingMigrant p x) := by rfl
@[simp, grind =] theorem popMatrix_zero_two (fM fN : ℝ → ℝ) (sM sN p q φ : ℝ) (x : Fin 3 → ℝ) :
    popMatrix fM fN sM sN p q φ x 0 2 = fN (competingNonMigrant q x) := by rfl
@[simp, grind =] theorem popMatrix_one_zero (fM fN : ℝ → ℝ) (sM sN p q φ : ℝ) (x : Fin 3 → ℝ) :
    popMatrix fM fN sM sN p q φ x 1 0 = φ * sM := by rfl
@[simp, grind =] theorem popMatrix_one_one (fM fN : ℝ → ℝ) (sM sN p q φ : ℝ) (x : Fin 3 → ℝ) :
    popMatrix fM fN sM sN p q φ x 1 1 = 0 := by rfl
@[simp, grind =] theorem popMatrix_one_two (fM fN : ℝ → ℝ) (sM sN p q φ : ℝ) (x : Fin 3 → ℝ) :
    popMatrix fM fN sM sN p q φ x 1 2 = 0 := by rfl
@[simp, grind =] theorem popMatrix_two_zero (fM fN : ℝ → ℝ) (sM sN p q φ : ℝ) (x : Fin 3 → ℝ) :
    popMatrix fM fN sM sN p q φ x 2 0 = (1 - φ) * sN := by rfl
@[simp, grind =] theorem popMatrix_two_one (fM fN : ℝ → ℝ) (sM sN p q φ : ℝ) (x : Fin 3 → ℝ) :
    popMatrix fM fN sM sN p q φ x 2 1 = 0 := by rfl
@[simp, grind =] theorem popMatrix_two_two (fM fN : ℝ → ℝ) (sM sN p q φ : ℝ) (x : Fin 3 → ℝ) :
    popMatrix fM fN sM sN p q φ x 2 2 = 0 := by rfl

/-- One-generation discrete-time population update `X(t + 1) = A₁(X(t), φ) X(t)`. -/
def popStep (fM fN : ℝ → ℝ) (sM sN p q φ : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  popMatrix fM fN sM sN p q φ x *ᵥ x

theorem popStep_def :
    popStep = fun (fM fN : ℝ → ℝ) (sM sN p q φ : ℝ) (x : Fin 3 → ℝ) ↦
      popMatrix fM fN sM sN p q φ x *ᵥ x := by rfl

theorem popStep_eq_mulVec (fM fN : ℝ → ℝ) (sM sN p q φ : ℝ) (x : Fin 3 → ℝ) :
    popStep fM fN sM sN p q φ x = popMatrix fM fN sM sN p q φ x *ᵥ x := by rfl

@[simp, grind =] theorem popStep_zero_apply (fM fN : ℝ → ℝ) (sM sN p q φ : ℝ) (x : Fin 3 → ℝ) :
    popStep fM fN sM sN p q φ x 0 =
      fM (competingMigrant p x) * x 1 + fN (competingNonMigrant q x) * x 2 := by
  simp [popStep_def, mulVec, dotProduct, Fin.sum_univ_three]

@[simp, grind =] theorem popStep_one_apply (fM fN : ℝ → ℝ) (sM sN p q φ : ℝ) (x : Fin 3 → ℝ) :
    popStep fM fN sM sN p q φ x 1 = φ * sM * x 0 := by
  simp [popStep_def, mulVec, dotProduct, Fin.sum_univ_three]

@[simp, grind =] theorem popStep_two_apply (fM fN : ℝ → ℝ) (sM sN p q φ : ℝ) (x : Fin 3 → ℝ) :
    popStep fM fN sM sN p q φ x 2 = (1 - φ) * sN * x 0 := by
  simp [popStep_def, mulVec, dotProduct, Fin.sum_univ_three]

@[simp, grind =] theorem popStep_at_zero (fM fN : ℝ → ℝ) (sM sN p q φ : ℝ) :
    popStep fM fN sM sN p q φ 0 = 0 := by simp [popStep_def]

theorem popStep_mem_nonnegCone {fM fN : ℝ → ℝ} {sM sN p q φ : ℝ}
    (hfM : ∀ z ≥ 0, 0 ≤ fM z) (hfN : ∀ z ≥ 0, 0 ≤ fN z)
    (hsM : 0 ≤ sM) (hsN : 0 ≤ sN) (hp : 0 ≤ p) (hq : 0 ≤ q) (hφ : φ ∈ Set.Icc 0 1)
    {x : Fin 3 → ℝ} (hx : x ∈ nonnegCone) :
    popStep fM fN sM sN p q φ x ∈ nonnegCone := by
  rw [mem_nonnegCone_iff]; intro i; fin_cases i
  · change 0 ≤ popStep fM fN sM sN p q φ x 0; rw [popStep_zero_apply]
    exact add_nonneg (mul_nonneg (hfM _ (competingMigrant_nonneg hp hx)) (hx 1))
      (mul_nonneg (hfN _ (competingNonMigrant_nonneg hq hx)) (hx 2))
  · change 0 ≤ popStep fM fN sM sN p q φ x 1; rw [popStep_one_apply]
    exact mul_nonneg (mul_nonneg hφ.1 hsM) (hx 0)
  · change 0 ≤ popStep fM fN sM sN p q φ x 2; rw [popStep_two_apply]
    exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hφ.2) hsN) (hx 0)

/-! ### 2. Fertility–Transition Splitting and Basic Reproduction Number -/

/-- Fertility matrix `F` in the next-generation decomposition `A₁(X, φ) = F + T`. -/
def fertMatrix (fM fN : ℝ → ℝ) (p q : ℝ) (x : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![0, fM (competingMigrant p x), fN (competingNonMigrant q x)], ![0, 0, 0], ![0, 0, 0]]

theorem fertMatrix_def :
    fertMatrix = fun (fM fN : ℝ → ℝ) (p q : ℝ) (x : Fin 3 → ℝ) ↦
      Matrix.of ![![0, fM (competingMigrant p x), fN (competingNonMigrant q x)],
        ![0, 0, 0], ![0, 0, 0]] := by rfl

@[simp, grind =] theorem fertMatrix_zero_zero (fM fN : ℝ → ℝ) (p q : ℝ) (x : Fin 3 → ℝ) :
    fertMatrix fM fN p q x 0 0 = 0 := by rfl
@[simp, grind =] theorem fertMatrix_zero_one (fM fN : ℝ → ℝ) (p q : ℝ) (x : Fin 3 → ℝ) :
    fertMatrix fM fN p q x 0 1 = fM (competingMigrant p x) := by rfl
@[simp, grind =] theorem fertMatrix_zero_two (fM fN : ℝ → ℝ) (p q : ℝ) (x : Fin 3 → ℝ) :
    fertMatrix fM fN p q x 0 2 = fN (competingNonMigrant q x) := by rfl
@[simp, grind =] theorem fertMatrix_one_apply (fM fN : ℝ → ℝ) (p q : ℝ) (x : Fin 3 → ℝ)
    (j : Fin 3) : fertMatrix fM fN p q x 1 j = 0 := by fin_cases j <;> rfl
@[simp, grind =] theorem fertMatrix_two_apply (fM fN : ℝ → ℝ) (p q : ℝ) (x : Fin 3 → ℝ)
    (j : Fin 3) : fertMatrix fM fN p q x 2 j = 0 := by fin_cases j <;> rfl

/-- Stage-transition survival matrix `T` in the decomposition `A₁(X, φ) = F + T`. -/
def transMatrix (sM sN φ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![0, 0, 0], ![φ * sM, 0, 0], ![(1 - φ) * sN, 0, 0]]

theorem transMatrix_def :
    transMatrix = fun (sM sN φ : ℝ) ↦
      Matrix.of ![![0, 0, 0], ![φ * sM, 0, 0], ![(1 - φ) * sN, 0, 0]] := by rfl

@[simp, grind =] theorem transMatrix_zero_apply (sM sN φ : ℝ) (j : Fin 3) :
    transMatrix sM sN φ 0 j = 0 := by fin_cases j <;> rfl
@[simp, grind =] theorem transMatrix_one_zero (sM sN φ : ℝ) : transMatrix sM sN φ 1 0 = φ * sM := by
  rfl
@[simp, grind =] theorem transMatrix_one_one (sM sN φ : ℝ) : transMatrix sM sN φ 1 1 = 0 := by rfl
@[simp, grind =] theorem transMatrix_one_two (sM sN φ : ℝ) : transMatrix sM sN φ 1 2 = 0 := by rfl
@[simp, grind =] theorem transMatrix_two_zero (sM sN φ : ℝ) :
    transMatrix sM sN φ 2 0 = (1 - φ) * sN := by rfl
@[simp, grind =] theorem transMatrix_two_one (sM sN φ : ℝ) : transMatrix sM sN φ 2 1 = 0 := by rfl
@[simp, grind =] theorem transMatrix_two_two (sM sN φ : ℝ) : transMatrix sM sN φ 2 2 = 0 := by rfl

theorem popMatrix_eq_add_fertMatrix_transMatrix (fM fN : ℝ → ℝ) (sM sN p q φ : ℝ)
    (x : Fin 3 → ℝ) :
    popMatrix fM fN sM sN p q φ x = fertMatrix fM fN p q x + transMatrix sM sN φ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

@[simp]
theorem transMatrix_mul_self (sM sN φ : ℝ) :
    transMatrix sM sN φ * transMatrix sM sN φ = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]

@[simp]
theorem transMatrix_sq (sM sN φ : ℝ) : transMatrix sM sN φ ^ 2 = 0 := by
  rw [sq, transMatrix_mul_self]

theorem one_sub_transMatrix_mul_one_add (sM sN φ : ℝ) :
    (1 - transMatrix sM sN φ) * (1 + transMatrix sM sN φ) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]

theorem one_add_transMatrix_mul_one_sub (sM sN φ : ℝ) :
    (1 + transMatrix sM sN φ) * (1 - transMatrix sM sN φ) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]

theorem isUnit_one_sub_transMatrix (sM sN φ : ℝ) : IsUnit (1 - transMatrix sM sN φ) :=
  isUnit_iff_exists.mpr ⟨1 + transMatrix sM sN φ,
    one_sub_transMatrix_mul_one_add sM sN φ, one_add_transMatrix_mul_one_sub sM sN φ⟩

@[simp]
theorem inv_one_sub_transMatrix (sM sN φ : ℝ) :
    (1 - transMatrix sM sN φ)⁻¹ = 1 + transMatrix sM sN φ :=
  inv_eq_right_inv (one_sub_transMatrix_mul_one_add sM sN φ)

/-- Migrant habitat reproductive payoff `R₀^M(z) = s_M f_M(z)`. -/
def r0M (fM : ℝ → ℝ) (sM z : ℝ) : ℝ := sM * fM z

theorem r0M_def : r0M = fun (fM : ℝ → ℝ) (sM z : ℝ) ↦ sM * fM z := by rfl
@[simp, grind =] theorem r0M_apply (fM : ℝ → ℝ) (sM z : ℝ) : r0M fM sM z = sM * fM z := by rfl

/-- Non-migrant habitat reproductive payoff `R₀^N(z) = s_N f_N(z)`. -/
def r0N (fN : ℝ → ℝ) (sN z : ℝ) : ℝ := sN * fN z

theorem r0N_def : r0N = fun (fN : ℝ → ℝ) (sN z : ℝ) ↦ sN * fN z := by rfl
@[simp, grind =] theorem r0N_apply (fN : ℝ → ℝ) (sN z : ℝ) : r0N fN sN z = sN * fN z := by rfl

/-- Basic reproduction number `R₀(X, φ) = φ R₀^M(z_M) + (1 - φ) R₀^N(z_N)`. -/
def r0 (fM fN : ℝ → ℝ) (sM sN p q : ℝ) (x : Fin 3 → ℝ) (φ : ℝ) : ℝ :=
  φ * r0M fM sM (competingMigrant p x) + (1 - φ) * r0N fN sN (competingNonMigrant q x)

theorem r0_def :
    r0 = fun (fM fN : ℝ → ℝ) (sM sN p q : ℝ) (x : Fin 3 → ℝ) (φ : ℝ) ↦
      φ * r0M fM sM (competingMigrant p x) + (1 - φ) * r0N fN sN (competingNonMigrant q x) := by
  rfl

theorem r0_eq_comb (fM fN : ℝ → ℝ) (sM sN p q : ℝ) (x : Fin 3 → ℝ) (φ : ℝ) :
    r0 fM fN sM sN p q x φ =
      φ * r0M fM sM (competingMigrant p x) + (1 - φ) * r0N fN sN (competingNonMigrant q x) := by
  rfl

@[grind =]
theorem r0_apply (fM fN : ℝ → ℝ) (sM sN p q : ℝ) (x : Fin 3 → ℝ) (φ : ℝ) :
    r0 fM fN sM sN p q x φ =
      φ * (sM * fM (competingMigrant p x)) + (1 - φ) * (sN * fN (competingNonMigrant q x)) := by
  rfl

@[simp, grind =]
theorem r0_zero_right (fM fN : ℝ → ℝ) (sM sN p q : ℝ) (x : Fin 3 → ℝ) :
    r0 fM fN sM sN p q x 0 = sN * fN (competingNonMigrant q x) := by simp [r0_apply]

@[simp, grind =]
theorem r0_one_right (fM fN : ℝ → ℝ) (sM sN p q : ℝ) (x : Fin 3 → ℝ) :
    r0 fM fN sM sN p q x 1 = sM * fM (competingMigrant p x) := by simp [r0_apply]

theorem r0_nonneg {fM fN : ℝ → ℝ} {sM sN p q φ : ℝ}
    (hfM : ∀ z ≥ 0, 0 ≤ fM z) (hfN : ∀ z ≥ 0, 0 ≤ fN z)
    (hsM : 0 ≤ sM) (hsN : 0 ≤ sN) (hp : 0 ≤ p) (hq : 0 ≤ q) (hφ : φ ∈ Set.Icc 0 1)
    {x : Fin 3 → ℝ} (hx : x ∈ nonnegCone) :
    0 ≤ r0 fM fN sM sN p q x φ := by
  rw [r0_apply]
  exact add_nonneg
    (mul_nonneg hφ.1 (mul_nonneg hsM (hfM _ (competingMigrant_nonneg hp hx))))
    (mul_nonneg (sub_nonneg.mpr hφ.2) (mul_nonneg hsN (hfN _ (competingNonMigrant_nonneg hq hx))))

/-- Next-generation matrix `F (I - T)⁻¹` associated with `A₁(X, φ) = F + T`. -/
noncomputable def nextGenMatrix (fM fN : ℝ → ℝ) (sM sN p q φ : ℝ) (x : Fin 3 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  fertMatrix fM fN p q x * (1 - transMatrix sM sN φ)⁻¹

theorem nextGenMatrix_def :
    nextGenMatrix = fun (fM fN : ℝ → ℝ) (sM sN p q φ : ℝ) (x : Fin 3 → ℝ) ↦
      fertMatrix fM fN p q x * (1 - transMatrix sM sN φ)⁻¹ := by rfl

theorem nextGenMatrix_eq_mul_one_add (fM fN : ℝ → ℝ) (sM sN p q φ : ℝ) (x : Fin 3 → ℝ) :
    nextGenMatrix fM fN sM sN p q φ x =
      fertMatrix fM fN p q x * (1 + transMatrix sM sN φ) := by
  rw [nextGenMatrix_def]
  dsimp only
  rw [inv_one_sub_transMatrix]

@[simp, grind =]
theorem nextGenMatrix_zero_zero (fM fN : ℝ → ℝ) (sM sN p q φ : ℝ) (x : Fin 3 → ℝ) :
    nextGenMatrix fM fN sM sN p q φ x 0 0 = r0 fM fN sM sN p q x φ := by
  rw [nextGenMatrix_eq_mul_one_add, r0_apply]
  simp [Matrix.mul_apply, Fin.sum_univ_three]
  ring

@[simp, grind =]
theorem nextGenMatrix_zero_one (fM fN : ℝ → ℝ) (sM sN p q φ : ℝ) (x : Fin 3 → ℝ) :
    nextGenMatrix fM fN sM sN p q φ x 0 1 = fM (competingMigrant p x) := by
  rw [nextGenMatrix_eq_mul_one_add]; simp [Matrix.mul_apply, Fin.sum_univ_three]

@[simp, grind =]
theorem nextGenMatrix_zero_two (fM fN : ℝ → ℝ) (sM sN p q φ : ℝ) (x : Fin 3 → ℝ) :
    nextGenMatrix fM fN sM sN p q φ x 0 2 = fN (competingNonMigrant q x) := by
  rw [nextGenMatrix_eq_mul_one_add]; simp [Matrix.mul_apply, Fin.sum_univ_three]

@[simp, grind =]
theorem nextGenMatrix_one_apply (fM fN : ℝ → ℝ) (sM sN p q φ : ℝ) (x : Fin 3 → ℝ) (j : Fin 3) :
    nextGenMatrix fM fN sM sN p q φ x 1 j = 0 := by
  rw [nextGenMatrix_eq_mul_one_add]; fin_cases j <;> simp [Matrix.mul_apply]

@[simp, grind =]
theorem nextGenMatrix_two_apply (fM fN : ℝ → ℝ) (sM sN p q φ : ℝ) (x : Fin 3 → ℝ) (j : Fin 3) :
    nextGenMatrix fM fN sM sN p q φ x 2 j = 0 := by
  rw [nextGenMatrix_eq_mul_one_add]; fin_cases j <;> simp [Matrix.mul_apply]

/-- Characteristic polynomial of the next-generation matrix `F (I - T)⁻¹`. -/
theorem charpoly_nextGenMatrix (fM fN : ℝ → ℝ) (sM sN p q φ : ℝ) (x : Fin 3 → ℝ) :
    (nextGenMatrix fM fN sM sN p q φ x).charpoly =
      X ^ 2 * (X - C (r0 fM fN sM sN p q x φ)) := by
  set M := nextGenMatrix fM fN sM sN p q φ x
  have htr : M.trace = r0 fM fN sM sN p q x φ := by simp [M, Matrix.trace_fin_three]
  have hdet : M.det = 0 := by simp [M, Matrix.det_fin_three]
  have hmin : (M 0 0 * M 1 1 - M 0 1 * M 1 0) + (M 0 0 * M 2 2 - M 0 2 * M 2 0) +
      (M 1 1 * M 2 2 - M 1 2 * M 2 1) = 0 := by simp [M]
  rw [Matrix.charpoly_fin_three_eq, htr, hdet, hmin, map_zero, zero_mul, add_zero, sub_zero]
  ring

/-- Characteristic polynomial of the stage projection matrix `A₁(X, φ)`. -/
theorem charpoly_popMatrix (fM fN : ℝ → ℝ) (sM sN p q φ : ℝ) (x : Fin 3 → ℝ) :
    (popMatrix fM fN sM sN p q φ x).charpoly =
      X * (X ^ 2 - C (r0 fM fN sM sN p q x φ)) := by
  set A := popMatrix fM fN sM sN p q φ x
  have htr : A.trace = 0 := by simp [A, Matrix.trace_fin_three]
  have hdet : A.det = 0 := by simp [A, Matrix.det_fin_three]
  have hmin : (A 0 0 * A 1 1 - A 0 1 * A 1 0) + (A 0 0 * A 2 2 - A 0 2 * A 2 0) +
      (A 1 1 * A 2 2 - A 1 2 * A 2 1) = -r0 fM fN sM sN p q x φ := by
    simp [A, r0_apply]; ring
  rw [Matrix.charpoly_fin_three_eq, htr, hdet, hmin, map_zero, map_neg, zero_mul, sub_zero,
    sub_zero]
  ring

private lemma mem_spectrum_map_ofReal_iff (A : Matrix (Fin 3) (Fin 3) ℝ) (z : ℂ) :
    z ∈ spectrum ℂ (A.map Complex.ofReal) ↔ Polynomial.aeval z A.charpoly = 0 := by
  have hmap : A.map Complex.ofReal = A.map (algebraMap ℝ ℂ) := rfl
  rw [hmap, Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def, Matrix.charpoly_map]
  change (A.charpoly.map (algebraMap ℝ ℂ)).eval z = 0 ↔ _
  rw [Polynomial.eval_map_algebraMap]

/-- Complex spectrum of the next-generation matrix `F (I - T)⁻¹`. -/
theorem spectrum_nextGenMatrix (fM fN : ℝ → ℝ) (sM sN p q φ : ℝ) (x : Fin 3 → ℝ) :
    spectrum ℂ ((nextGenMatrix fM fN sM sN p q φ x).map Complex.ofReal) =
      {0, (r0 fM fN sM sN p q x φ : ℂ)} := by
  ext z
  rw [mem_spectrum_map_ofReal_iff, charpoly_nextGenMatrix]
  simp [sub_eq_zero]

/-- Spectral radius of `F (I - T)⁻¹` equals `ENNReal.ofReal (r0 ...)` whenever `0 ≤ r0 ...`. -/
theorem spectralRadius_nextGenMatrix {fM fN : ℝ → ℝ} {sM sN p q φ : ℝ} {x : Fin 3 → ℝ}
    (hr : 0 ≤ r0 fM fN sM sN p q x φ) :
    spectralRadius ℂ ((nextGenMatrix fM fN sM sN p q φ x).map Complex.ofReal) =
      ENNReal.ofReal (r0 fM fN sM sN p q x φ) := by
  set r := r0 fM fN sM sN p q x φ
  rw [spectralRadius_eq_of_unital, spectrum_nextGenMatrix]
  apply le_antisymm
  · refine iSup₂_le fun z hz ↦ ?_
    rcases Set.mem_insert_iff.mp hz with rfl | hz'
    · simp
    · rw [Set.mem_singleton_iff.mp hz', ENNReal.coe_nnreal_eq, coe_nnNorm, Complex.norm_real,
        Real.norm_of_nonneg hr]
  · refine le_iSup₂_of_le (r : ℂ) (Set.mem_insert_of_mem _ rfl) ?_
    rw [ENNReal.coe_nnreal_eq, coe_nnNorm, Complex.norm_real, Real.norm_of_nonneg hr]

/-- Real Perron root of `F (I - T)⁻¹` equals `r0 fM fN sM sN p q x φ` whenever `0 ≤ r0 ...`. -/
theorem perronRoot_nextGenMatrix {fM fN : ℝ → ℝ} {sM sN p q φ : ℝ} {x : Fin 3 → ℝ}
    (hr : 0 ≤ r0 fM fN sM sN p q x φ) :
    (nextGenMatrix fM fN sM sN p q φ x).perronRoot = r0 fM fN sM sN p q x φ := by
  rw [Matrix.perronRoot_def, spectralRadius_nextGenMatrix hr, ENNReal.toReal_ofReal hr]

/-- Real Perron root of `A₁(X, φ)` equals `√(R₀(X, φ))` whenever `0 ≤ R₀(X, φ)`. -/
theorem perronRoot_popMatrix {fM fN : ℝ → ℝ} {sM sN p q φ : ℝ} {x : Fin 3 → ℝ}
    (hr : 0 ≤ r0 fM fN sM sN p q x φ) :
    (popMatrix fM fN sM sN p q φ x).perronRoot = Real.sqrt (r0 fM fN sM sN p q x φ) := by
  set r := r0 fM fN sM sN p q x φ
  set A := popMatrix fM fN sM sN p q φ x
  have hspec : spectralRadius ℂ (A.map Complex.ofReal) = ENNReal.ofReal (Real.sqrt r) := by
    rw [spectralRadius_eq_of_unital]
    apply le_antisymm
    · refine iSup₂_le fun z hz ↦ ?_
      rw [mem_spectrum_map_ofReal_iff, charpoly_popMatrix] at hz
      simp only [map_mul, aeval_X, map_sub, map_pow, aeval_C, mul_eq_zero, sub_eq_zero] at hz
      rcases hz with rfl | hz2
      · simp
      · have hnorm : ‖z‖ ^ 2 = r := by
          have h1 : ‖z ^ 2‖ = ‖(r : ℂ)‖ := congrArg norm hz2
          rwa [norm_pow, Complex.norm_real, Real.norm_of_nonneg hr] at h1
        rw [ENNReal.coe_nnreal_eq, coe_nnNorm, ← hnorm, Real.sqrt_sq (norm_nonneg z)]
    · refine le_iSup₂_of_le (Real.sqrt r : ℂ) ?_ ?_
      · rw [mem_spectrum_map_ofReal_iff, charpoly_popMatrix]
        simp only [map_mul, aeval_X, map_sub, map_pow, aeval_C]
        change (Real.sqrt r : ℂ) * ((Real.sqrt r : ℂ) ^ 2 - (r : ℂ)) = 0
        norm_cast; rw [Real.sq_sqrt hr, sub_self, mul_zero]
      · rw [ENNReal.coe_nnreal_eq, coe_nnNorm, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg r)]
  rw [Matrix.perronRoot_def, hspec, ENNReal.toReal_ofReal (Real.sqrt_nonneg r)]

/-! ### 3. Standing Fertility Hypotheses, Carrying Capacities, and Predation Example -/

/-- Strong migrant Allee fertility assumption on `fM : [0, ∞) → [0, ∞)` with survival rate
`sM ∈ (0, 1]` and unique positive unimodal peak `C₀ > 0`. -/
structure IsMigrantAlleeFertility (fM : ℝ → ℝ) (sM C₀ : ℝ) : Prop where
  hsM : sM ∈ Set.Ioc 0 1
  hC₀_pos : 0 < C₀
  hnonneg : ∀ z ≥ 0, 0 ≤ fM z
  hsmooth : ∀ z ≥ 0, ContDiffAt ℝ (⊤ : ℕ∞) fM z
  hderiv_zero_iff : ∀ z > 0, deriv fM z = 0 ↔ z = C₀
  hderiv_pos_lt : ∀ z ∈ Set.Ioo 0 C₀, 0 < deriv fM z
  hderiv_neg_gt : ∀ z > C₀, deriv fM z < 0
  hallee : ∃ A > 0, (∀ z ∈ Set.Ico 0 A, fM z < 1) ∧ ∃ z > A, 1 < fM z
  hpeak : 1 < sM * fM C₀
  htotal_deriv_pos : ∀ z > 0, 0 < deriv (fun w ↦ w * fM w) z
  heventually_subcritical : ∃ z > C₀, sM * fM z < 1

@[grind =]
theorem isMigrantAlleeFertility_iff {fM : ℝ → ℝ} {sM C₀ : ℝ} :
    IsMigrantAlleeFertility fM sM C₀ ↔
      sM ∈ Set.Ioc 0 1 ∧ 0 < C₀ ∧ (∀ z ≥ 0, 0 ≤ fM z) ∧
      (∀ z ≥ 0, ContDiffAt ℝ (⊤ : ℕ∞) fM z) ∧ (∀ z > 0, deriv fM z = 0 ↔ z = C₀) ∧
      (∀ z ∈ Set.Ioo 0 C₀, 0 < deriv fM z) ∧ (∀ z > C₀, deriv fM z < 0) ∧
      (∃ A > 0, (∀ z ∈ Set.Ico 0 A, fM z < 1) ∧ ∃ z > A, 1 < fM z) ∧
      1 < sM * fM C₀ ∧ (∀ z > 0, 0 < deriv (fun w ↦ w * fM w) z) ∧
      (∃ z > C₀, sM * fM z < 1) :=
  ⟨fun h ↦ ⟨h.hsM, h.hC₀_pos, h.hnonneg, h.hsmooth, h.hderiv_zero_iff, h.hderiv_pos_lt,
    h.hderiv_neg_gt, h.hallee, h.hpeak, h.htotal_deriv_pos, h.heventually_subcritical⟩,
   fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ ↦
    ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩⟩

namespace IsMigrantAlleeFertility

theorem sM_pos {fM : ℝ → ℝ} {sM C₀ : ℝ} (h : IsMigrantAlleeFertility fM sM C₀) : 0 < sM := h.hsM.1
theorem sM_le_one {fM : ℝ → ℝ} {sM C₀ : ℝ} (h : IsMigrantAlleeFertility fM sM C₀) : sM ≤ 1 :=
  h.hsM.2

theorem differentiableAt {fM : ℝ → ℝ} {sM C₀ : ℝ} (h : IsMigrantAlleeFertility fM sM C₀)
    {z : ℝ} (hz : 0 ≤ z) : DifferentiableAt ℝ fM z :=
  (h.hsmooth z hz).differentiableAt (by simp)

theorem continuousAt {fM : ℝ → ℝ} {sM C₀ : ℝ} (h : IsMigrantAlleeFertility fM sM C₀)
    {z : ℝ} (hz : 0 ≤ z) : ContinuousAt fM z := (h.differentiableAt hz).continuousAt

theorem continuousOn_Ici {fM : ℝ → ℝ} {sM C₀ : ℝ} (h : IsMigrantAlleeFertility fM sM C₀) :
    ContinuousOn fM (Set.Ici 0) := fun _ hz ↦ (h.continuousAt hz).continuousWithinAt

theorem deriv_c0 {fM : ℝ → ℝ} {sM C₀ : ℝ} (h : IsMigrantAlleeFertility fM sM C₀) :
    deriv fM C₀ = 0 := (h.hderiv_zero_iff C₀ h.hC₀_pos).mpr rfl

theorem strictMonoOn_Icc {fM : ℝ → ℝ} {sM C₀ : ℝ} (h : IsMigrantAlleeFertility fM sM C₀) :
    StrictMonoOn fM (Set.Icc 0 C₀) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 C₀)
    (h.continuousOn_Ici.mono Set.Icc_subset_Ici_self) ?_
  rw [interior_Icc]; exact fun z hz ↦ h.hderiv_pos_lt z hz

theorem strictAntiOn_Ici {fM : ℝ → ℝ} {sM C₀ : ℝ} (h : IsMigrantAlleeFertility fM sM C₀) :
    StrictAntiOn fM (Set.Ici C₀) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici C₀)
    (h.continuousOn_Ici.mono (Set.Ici_subset_Ici.mpr h.hC₀_pos.le)) ?_
  rw [interior_Ici]; exact fun z hz ↦ h.hderiv_neg_gt z hz

theorem le_peak {fM : ℝ → ℝ} {sM C₀ : ℝ} (h : IsMigrantAlleeFertility fM sM C₀)
    {z : ℝ} (hz : 0 ≤ z) : fM z ≤ fM C₀ := by
  rcases le_total z C₀ with hle | hge
  · exact h.strictMonoOn_Icc.monotoneOn ⟨hz, hle⟩ ⟨h.hC₀_pos.le, le_rfl⟩ hle
  · exact h.strictAntiOn_Ici.antitoneOn le_rfl hge hge

theorem fM_zero_lt_one {fM : ℝ → ℝ} {sM C₀ : ℝ} (h : IsMigrantAlleeFertility fM sM C₀) :
    fM 0 < 1 := by obtain ⟨A, hA, hlt, _⟩ := h.hallee; exact hlt 0 ⟨le_rfl, hA⟩

theorem mul_fM_zero_lt_one {fM : ℝ → ℝ} {sM C₀ : ℝ} (h : IsMigrantAlleeFertility fM sM C₀) :
    sM * fM 0 < 1 :=
  calc sM * fM 0 ≤ 1 * fM 0 := mul_le_mul_of_nonneg_right h.sM_le_one (h.hnonneg 0 le_rfl)
    _ = fM 0 := one_mul _
    _ < 1 := h.fM_zero_lt_one

theorem add_mul_deriv_pos {fM : ℝ → ℝ} {sM C₀ : ℝ} (h : IsMigrantAlleeFertility fM sM C₀)
    {z : ℝ} (hz : 0 < z) : 0 < fM z + z * deriv fM z := by
  have hdiff : HasDerivAt (fun w ↦ w * fM w) (1 * fM z + z * deriv fM z) z :=
    (hasDerivAt_id z).mul (h.differentiableAt hz.le).hasDerivAt
  have hpos := h.htotal_deriv_pos z hz
  rwa [hdiff.deriv, one_mul] at hpos

end IsMigrantAlleeFertility

/-- When `s_M f_M(C₀) < 1`, the migrant-only population map (`φ = 1`) admits `(0, 0, 0)` as its
unique equilibrium in `nonnegCone`. -/
theorem migrant_only_fixedPoint_eq_zero_of_peak_lt_one {fM fN : ℝ → ℝ} {sM sN p q C₀ : ℝ}
    (hsM : 0 ≤ sM) (hle_peak : ∀ z ≥ 0, fM z ≤ fM C₀) (hsub : sM * fM C₀ < 1)
    {x : Fin 3 → ℝ} (hx : x ∈ nonnegCone) (hfix : popStep fM fN sM sN p q 1 x = x) :
    x = 0 := by
  rw [mem_nonnegCone_iff] at hx
  have hx2 : x 2 = 0 := by simpa using (congrFun hfix 2).symm
  have hx1 : x 1 = sM * x 0 := by simpa using (congrFun hfix 1).symm
  have hx0_eq : fM (x 1) * x 1 = x 0 := by
    simpa [competingMigrant_apply, hx2] using congrFun hfix 0
  have hx0 : x 0 = 0 := by
    by_contra hne
    have hx0_pos : 0 < x 0 := lt_of_le_of_ne (hx 0) (Ne.symm hne)
    have hle : sM * fM (x 1) ≤ sM * fM C₀ := mul_le_mul_of_nonneg_left (hle_peak _ (hx 1)) hsM
    have hlt : (sM * fM (x 1)) * x 0 < 1 * x 0 :=
      mul_lt_mul_of_pos_right (lt_of_le_of_lt hle hsub) hx0_pos
    have hmul : (sM * fM (x 1)) * x 0 = x 0 := by
      calc (sM * fM (x 1)) * x 0 = fM (x 1) * (sM * x 0) := by ring
        _ = fM (x 1) * x 1 := by rw [← hx1]
        _ = x 0 := hx0_eq
    linarith
  ext i; fin_cases i
  · exact hx0
  · change x 1 = 0; simp [hx1, hx0]
  · exact hx2

/-- Lower unstable equilibrium density `x̃_M ∈ (0, C₀)` of the migrant-only population satisfying
`s_M f_M(x̃_M) = 1`. -/
noncomputable def migrantAlleeThreshold (fM : ℝ → ℝ) (sM C₀ : ℝ) : ℝ :=
  sInf {z : ℝ | z ∈ Set.Ioo 0 C₀ ∧ sM * fM z = 1}

theorem migrantAlleeThreshold_def (fM : ℝ → ℝ) (sM C₀ : ℝ) :
    migrantAlleeThreshold fM sM C₀ = sInf {z : ℝ | z ∈ Set.Ioo 0 C₀ ∧ sM * fM z = 1} := by rfl

/-- Carrying capacity `x̂_M > C₀` of the migrant-only population satisfying `s_M f_M(x̂_M) = 1`. -/
noncomputable def migrantCarryingCapacity (fM : ℝ → ℝ) (sM C₀ : ℝ) : ℝ :=
  sInf {z : ℝ | C₀ < z ∧ sM * fM z = 1}

theorem migrantCarryingCapacity_def (fM : ℝ → ℝ) (sM C₀ : ℝ) :
    migrantCarryingCapacity fM sM C₀ = sInf {z : ℝ | C₀ < z ∧ sM * fM z = 1} := by rfl

theorem existsUnique_migrantAlleeThreshold {fM : ℝ → ℝ} {sM C₀ : ℝ}
    (hH1 : IsMigrantAlleeFertility fM sM C₀) :
    ∃! z, z ∈ Set.Ioo 0 C₀ ∧ sM * fM z = 1 := by
  have hcont : ContinuousOn (fun z ↦ sM * fM z) (Set.Icc 0 C₀) :=
    continuousOn_const.mul (hH1.continuousOn_Ici.mono Set.Icc_subset_Ici_self)
  obtain ⟨z, hzIcc, hz1⟩ := intermediate_value_Icc hH1.hC₀_pos.le hcont
    ⟨hH1.mul_fM_zero_lt_one.le, hH1.hpeak.le⟩
  have hz0 : z ≠ 0 := fun h ↦ hH1.mul_fM_zero_lt_one.ne (h ▸ hz1)
  have hzC : z ≠ C₀ := fun h ↦ hH1.hpeak.ne' (h ▸ hz1)
  refine ⟨z, ⟨⟨lt_of_le_of_ne hzIcc.1 hz0.symm, lt_of_le_of_ne hzIcc.2 hzC⟩, hz1⟩, ?_⟩
  rintro y ⟨hyIoo, hy1⟩
  exact hH1.strictMonoOn_Icc.injOn (Set.Ioo_subset_Icc_self hyIoo) hzIcc
    (mul_left_cancel₀ hH1.sM_pos.ne' (hy1.trans hz1.symm))

private lemma migrantAlleeThreshold_spec {fM : ℝ → ℝ} {sM C₀ : ℝ}
    (hH1 : IsMigrantAlleeFertility fM sM C₀) :
    migrantAlleeThreshold fM sM C₀ ∈ Set.Ioo 0 C₀ ∧
      sM * fM (migrantAlleeThreshold fM sM C₀) = 1 := by
  obtain ⟨z, hz, huniq⟩ := existsUnique_migrantAlleeThreshold hH1
  have hset : {w : ℝ | w ∈ Set.Ioo 0 C₀ ∧ sM * fM w = 1} = {z} :=
    Set.eq_singleton_iff_unique_mem.mpr ⟨hz, fun w hw ↦ huniq w hw⟩
  rw [migrantAlleeThreshold_def, hset, csInf_singleton]
  exact hz

theorem migrantAlleeThreshold_mem_Ioo {fM : ℝ → ℝ} {sM C₀ : ℝ}
    (hH1 : IsMigrantAlleeFertility fM sM C₀) :
    migrantAlleeThreshold fM sM C₀ ∈ Set.Ioo 0 C₀ := (migrantAlleeThreshold_spec hH1).1

theorem migrantAlleeThreshold_pos {fM : ℝ → ℝ} {sM C₀ : ℝ}
    (hH1 : IsMigrantAlleeFertility fM sM C₀) : 0 < migrantAlleeThreshold fM sM C₀ :=
  (migrantAlleeThreshold_mem_Ioo hH1).1

theorem migrantAlleeThreshold_lt_c0 {fM : ℝ → ℝ} {sM C₀ : ℝ}
    (hH1 : IsMigrantAlleeFertility fM sM C₀) : migrantAlleeThreshold fM sM C₀ < C₀ :=
  (migrantAlleeThreshold_mem_Ioo hH1).2

theorem mul_fM_migrantAlleeThreshold {fM : ℝ → ℝ} {sM C₀ : ℝ}
    (hH1 : IsMigrantAlleeFertility fM sM C₀) :
    sM * fM (migrantAlleeThreshold fM sM C₀) = 1 := (migrantAlleeThreshold_spec hH1).2

theorem deriv_fM_migrantAlleeThreshold_pos {fM : ℝ → ℝ} {sM C₀ : ℝ}
    (hH1 : IsMigrantAlleeFertility fM sM C₀) :
    0 < deriv fM (migrantAlleeThreshold fM sM C₀) :=
  hH1.hderiv_pos_lt _ (migrantAlleeThreshold_mem_Ioo hH1)

theorem eq_migrantAlleeThreshold_of_mem_Icc {fM : ℝ → ℝ} {sM C₀ : ℝ}
    (hH1 : IsMigrantAlleeFertility fM sM C₀) {z : ℝ} (hz : z ∈ Set.Icc 0 C₀)
    (hroot : sM * fM z = 1) : z = migrantAlleeThreshold fM sM C₀ :=
  hH1.strictMonoOn_Icc.injOn hz (Set.Ioo_subset_Icc_self (migrantAlleeThreshold_mem_Ioo hH1))
    (mul_left_cancel₀ hH1.sM_pos.ne' (hroot.trans (mul_fM_migrantAlleeThreshold hH1).symm))

theorem existsUnique_migrantCarryingCapacity {fM : ℝ → ℝ} {sM C₀ : ℝ}
    (hH1 : IsMigrantAlleeFertility fM sM C₀) :
    ∃! z, C₀ < z ∧ sM * fM z = 1 := by
  obtain ⟨M, hM_gt, hM_sub⟩ := hH1.heventually_subcritical
  have hsub_Ici : Set.Icc C₀ M ⊆ Set.Ici 0 :=
    Set.Icc_subset_Ici_self.trans (Set.Ici_subset_Ici.mpr hH1.hC₀_pos.le)
  have hcont : ContinuousOn (fun z ↦ sM * fM z) (Set.Icc C₀ M) :=
    continuousOn_const.mul (hH1.continuousOn_Ici.mono hsub_Ici)
  obtain ⟨z, hzIcc, hz1⟩ := intermediate_value_Icc' hM_gt.le hcont ⟨hM_sub.le, hH1.hpeak.le⟩
  have hzC : z ≠ C₀ := fun h ↦ hH1.hpeak.ne' (h ▸ hz1)
  refine ⟨z, ⟨lt_of_le_of_ne hzIcc.1 hzC.symm, hz1⟩, ?_⟩
  rintro y ⟨hy_gt, hy1⟩
  exact hH1.strictAntiOn_Ici.injOn hy_gt.le hzIcc.1
    (mul_left_cancel₀ hH1.sM_pos.ne' (hy1.trans hz1.symm))

private lemma migrantCarryingCapacity_spec {fM : ℝ → ℝ} {sM C₀ : ℝ}
    (hH1 : IsMigrantAlleeFertility fM sM C₀) :
    C₀ < migrantCarryingCapacity fM sM C₀ ∧ sM * fM (migrantCarryingCapacity fM sM C₀) = 1 := by
  obtain ⟨z, hz, huniq⟩ := existsUnique_migrantCarryingCapacity hH1
  have hset : {w : ℝ | C₀ < w ∧ sM * fM w = 1} = {z} :=
    Set.eq_singleton_iff_unique_mem.mpr ⟨hz, fun w hw ↦ huniq w hw⟩
  rw [migrantCarryingCapacity_def, hset, csInf_singleton]
  exact hz

theorem c0_lt_migrantCarryingCapacity {fM : ℝ → ℝ} {sM C₀ : ℝ}
    (hH1 : IsMigrantAlleeFertility fM sM C₀) : C₀ < migrantCarryingCapacity fM sM C₀ :=
  (migrantCarryingCapacity_spec hH1).1

theorem migrantCarryingCapacity_pos {fM : ℝ → ℝ} {sM C₀ : ℝ}
    (hH1 : IsMigrantAlleeFertility fM sM C₀) : 0 < migrantCarryingCapacity fM sM C₀ :=
  lt_trans hH1.hC₀_pos (c0_lt_migrantCarryingCapacity hH1)

theorem migrantAlleeThreshold_lt_migrantCarryingCapacity {fM : ℝ → ℝ} {sM C₀ : ℝ}
    (hH1 : IsMigrantAlleeFertility fM sM C₀) :
    migrantAlleeThreshold fM sM C₀ < migrantCarryingCapacity fM sM C₀ :=
  lt_trans (migrantAlleeThreshold_lt_c0 hH1) (c0_lt_migrantCarryingCapacity hH1)

theorem mul_fM_migrantCarryingCapacity {fM : ℝ → ℝ} {sM C₀ : ℝ}
    (hH1 : IsMigrantAlleeFertility fM sM C₀) :
    sM * fM (migrantCarryingCapacity fM sM C₀) = 1 := (migrantCarryingCapacity_spec hH1).2

theorem deriv_fM_migrantCarryingCapacity_neg {fM : ℝ → ℝ} {sM C₀ : ℝ}
    (hH1 : IsMigrantAlleeFertility fM sM C₀) :
    deriv fM (migrantCarryingCapacity fM sM C₀) < 0 :=
  hH1.hderiv_neg_gt _ (c0_lt_migrantCarryingCapacity hH1)

theorem eq_migrantCarryingCapacity_of_ge {fM : ℝ → ℝ} {sM C₀ : ℝ}
    (hH1 : IsMigrantAlleeFertility fM sM C₀) {z : ℝ} (hz : C₀ ≤ z) (hroot : sM * fM z = 1) :
    z = migrantCarryingCapacity fM sM C₀ :=
  hH1.strictAntiOn_Ici.injOn hz (c0_lt_migrantCarryingCapacity hH1).le
    (mul_left_cancel₀ hH1.sM_pos.ne' (hroot.trans (mul_fM_migrantCarryingCapacity hH1).symm))

/-- Under the migrant Allee fertility hypothesis, `s_M f_M(z) = 1` on `[0, ∞)` has precisely the
two distinct solutions `x̃_M` and `x̂_M` with `0 < x̃_M < C₀ < x̂_M`. -/
theorem migrant_roots_eq_pair {fM : ℝ → ℝ} {sM C₀ : ℝ}
    (hH1 : IsMigrantAlleeFertility fM sM C₀) :
    {z : ℝ | 0 ≤ z ∧ sM * fM z = 1} =
      {migrantAlleeThreshold fM sM C₀, migrantCarryingCapacity fM sM C₀} := by
  ext z
  simp only [Set.mem_ofPred, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hz0, hz1⟩
    rcases le_total z C₀ with hle | hge
    · exact Or.inl (eq_migrantAlleeThreshold_of_mem_Icc hH1 ⟨hz0, hle⟩ hz1)
    · exact Or.inr (eq_migrantCarryingCapacity_of_ge hH1 hge hz1)
  · rintro (rfl | rfl)
    · exact ⟨(migrantAlleeThreshold_pos hH1).le, mul_fM_migrantAlleeThreshold hH1⟩
    · exact ⟨(migrantCarryingCapacity_pos hH1).le, mul_fM_migrantCarryingCapacity hH1⟩

/-- Saturating generalist-predator fertility function `f_M(z) = a z / (b + z)²`. -/
noncomputable def predationAlleeFertility (a b z : ℝ) : ℝ := a * z / (b + z) ^ 2

theorem predationAlleeFertility_def :
    predationAlleeFertility = fun (a b z : ℝ) ↦ a * z / (b + z) ^ 2 := by rfl

@[simp, grind =]
theorem predationAlleeFertility_apply (a b z : ℝ) :
    predationAlleeFertility a b z = a * z / (b + z) ^ 2 := by rfl

private lemma hasDerivAt_predationAlleeFertility {a b z : ℝ} (hbz : b + z ≠ 0) :
    HasDerivAt (predationAlleeFertility a b) (a * (b - z) / (b + z) ^ 3) z := by
  have h1 : HasDerivAt (fun w ↦ a * w) a z := by simpa using (hasDerivAt_id z).const_mul a
  have h2 : HasDerivAt (fun w ↦ (b + w) ^ 2) (2 * (b + z)) z :=
    (((hasDerivAt_id z).const_add b).fun_pow 2).congr_deriv (by dsimp only [id]; ring)
  have hdiv := h1.div h2 (pow_ne_zero 2 hbz)
  refine (hdiv.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun w ↦ by simp [predationAlleeFertility_apply])).congr_deriv ?_
  field_simp [hbz]; ring

private lemma hasDerivAt_mul_predationAlleeFertility {a b z : ℝ} (hbz : b + z ≠ 0) :
    HasDerivAt (fun w ↦ w * predationAlleeFertility a b w) (2 * a * b * z / (b + z) ^ 3) z := by
  have hdiff := (hasDerivAt_id z).mul (hasDerivAt_predationAlleeFertility (a := a) hbz)
  refine (hdiff.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
  rw [predationAlleeFertility_apply]
  dsimp only [id]; field_simp [hbz]; ring

/-- For any `b > 0`, `sM ∈ (0, 1]`, and `a * sM > 4 * b`, the saturating-predator fertility
`f_M(z) = a z / (b + z)²` satisfies `IsMigrantAlleeFertility` with unimodal peak `C₀ = b`. -/
theorem isMigrantAlleeFertility_predationAlleeFertility {a b sM : ℝ}
    (hb : 0 < b) (hsM : sM ∈ Set.Ioc 0 1) (ha : 4 * b < sM * a) :
    IsMigrantAlleeFertility (predationAlleeFertility a b) sM b := by
  have ha_pos : 0 < a := pos_of_mul_pos_right (lt_trans (by positivity) ha) hsM.1.le
  have hpeak : 1 < sM * predationAlleeFertility a b b := by
    rw [predationAlleeFertility_apply]
    have hval : sM * (a * b / (b + b) ^ 2) = sM * a / (4 * b) := by
      have hb0 : b ≠ 0 := hb.ne'; field_simp [hb0]; ring
    rw [hval, one_lt_div (by positivity)]; exact ha
  have hf_b_gt_one : 1 < predationAlleeFertility a b b := by
    have hnn : 0 ≤ predationAlleeFertility a b b := by
      rw [predationAlleeFertility_apply]; positivity
    nlinarith [hsM.2]
  have hcont_Icc : ContinuousOn (predationAlleeFertility a b) (Set.Icc 0 b) := fun z hz ↦
    (hasDerivAt_predationAlleeFertility (by linarith [hz.1])).continuousAt.continuousWithinAt
  have hmono_Icc : StrictMonoOn (predationAlleeFertility a b) (Set.Icc 0 b) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 b) hcont_Icc ?_
    rw [interior_Icc]; intro z hz
    rw [(hasDerivAt_predationAlleeFertility (by linarith [hz.1])).deriv]
    have hsub : 0 < b - z := sub_pos.mpr hz.2
    have hden : 0 < (b + z) ^ 3 := pow_pos (by linarith [hz.1]) 3
    positivity
  obtain ⟨A, hA_Icc, hA_eq⟩ := intermediate_value_Icc hb.le hcont_Icc
    ⟨by simp [predationAlleeFertility_apply], hf_b_gt_one.le⟩
  have hA_pos : 0 < A := lt_of_le_of_ne hA_Icc.1 fun h ↦ by
    simp [← h, predationAlleeFertility_apply] at hA_eq
  have hA_lt_b : A < b := lt_of_le_of_ne hA_Icc.2 fun h ↦ hf_b_gt_one.ne' (h ▸ hA_eq)
  refine
    { hsM := hsM
      hC₀_pos := hb
      hnonneg := fun z hz ↦ by rw [predationAlleeFertility_apply]; positivity
      hsmooth := fun z hz ↦ by
        rw [predationAlleeFertility_def]
        exact (contDiffAt_const.mul contDiffAt_id).div
          ((contDiffAt_const.add contDiffAt_id).pow 2) (pow_ne_zero 2 (by linarith))
      hderiv_zero_iff := fun z hz ↦ by
        rw [(hasDerivAt_predationAlleeFertility (by linarith)).deriv, div_eq_zero_iff, mul_eq_zero]
        have hden : (b + z) ^ 3 ≠ 0 := pow_ne_zero 3 (by linarith)
        simp [ha_pos.ne', hden, sub_eq_zero, eq_comm]
      hderiv_pos_lt := fun z hz ↦ by
        rw [(hasDerivAt_predationAlleeFertility (by linarith [hz.1])).deriv]
        have hsub : 0 < b - z := sub_pos.mpr hz.2
        have hden : 0 < (b + z) ^ 3 := pow_pos (by linarith [hz.1]) 3
        positivity
      hderiv_neg_gt := fun z hz ↦ by
        rw [(hasDerivAt_predationAlleeFertility (by linarith)).deriv]
        exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg ha_pos (sub_neg.mpr hz))
          (pow_pos (by linarith) 3)
      hallee := ⟨A, hA_pos,
        fun z hz ↦ hA_eq ▸ hmono_Icc ⟨hz.1, hz.2.le.trans hA_Icc.2⟩ hA_Icc hz.2,
        ⟨b, hA_lt_b, hf_b_gt_one⟩⟩
      hpeak := hpeak
      htotal_deriv_pos := fun z hz ↦ by
        rw [(hasDerivAt_mul_predationAlleeFertility (by linarith)).deriv]; positivity
      heventually_subcritical := ⟨a + b, by linarith, by
        rw [predationAlleeFertility_apply]
        have hlt_one : a * (a + b) / (b + (a + b)) ^ 2 < 1 := by
          rw [div_lt_one (by positivity)]; nlinarith
        have hnn : 0 ≤ a * (a + b) / (b + (a + b)) ^ 2 := by positivity
        linarith [mul_le_mul_of_nonneg_right hsM.2 hnn]⟩ }

/-- Concrete predation Allee benchmark `f_M(z) = 5 z / (1 + z)²` with `a = 5`, `b = 1`,
`s_M = 1`. -/
theorem isMigrantAlleeFertility_five_one :
    IsMigrantAlleeFertility (predationAlleeFertility 5 1) 1 1 :=
  isMigrantAlleeFertility_predationAlleeFertility zero_lt_one ⟨zero_lt_one, le_rfl⟩ (by norm_num)

/-- Decreasing non-migrant fertility assumption on `fN : [0, ∞) → (0, ∞)` with survival rate
`sN ∈ (0, 1]`. -/
structure IsDecreasingFertility (fN : ℝ → ℝ) (sN : ℝ) : Prop where
  hsN : sN ∈ Set.Ioc 0 1
  hpos : ∀ z ≥ 0, 0 < fN z
  hsmooth : ∀ z ≥ 0, ContDiffAt ℝ (⊤ : ℕ∞) fN z
  hderiv_neg : ∀ z ≥ 0, deriv fN z < 0
  htotal_deriv_pos : ∀ z ≥ 0, 0 < deriv (fun w ↦ w * fN w) z
  hzero_persist : 1 < sN * fN 0
  heventually_subcritical : ∃ z > 0, sN * fN z < 1

@[grind =]
theorem isDecreasingFertility_iff {fN : ℝ → ℝ} {sN : ℝ} :
    IsDecreasingFertility fN sN ↔
      sN ∈ Set.Ioc 0 1 ∧ (∀ z ≥ 0, 0 < fN z) ∧ (∀ z ≥ 0, ContDiffAt ℝ (⊤ : ℕ∞) fN z) ∧
      (∀ z ≥ 0, deriv fN z < 0) ∧ (∀ z ≥ 0, 0 < deriv (fun w ↦ w * fN w) z) ∧
      1 < sN * fN 0 ∧ (∃ z > 0, sN * fN z < 1) :=
  ⟨fun h ↦ ⟨h.hsN, h.hpos, h.hsmooth, h.hderiv_neg, h.htotal_deriv_pos, h.hzero_persist,
    h.heventually_subcritical⟩,
   fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, h7⟩⟩

namespace IsDecreasingFertility

theorem sN_pos {fN : ℝ → ℝ} {sN : ℝ} (h : IsDecreasingFertility fN sN) : 0 < sN := h.hsN.1
theorem sN_le_one {fN : ℝ → ℝ} {sN : ℝ} (h : IsDecreasingFertility fN sN) : sN ≤ 1 := h.hsN.2
theorem nonneg {fN : ℝ → ℝ} {sN : ℝ} (h : IsDecreasingFertility fN sN) {z : ℝ} (hz : 0 ≤ z) :
    0 ≤ fN z := (h.hpos z hz).le

theorem differentiableAt {fN : ℝ → ℝ} {sN : ℝ} (h : IsDecreasingFertility fN sN)
    {z : ℝ} (hz : 0 ≤ z) : DifferentiableAt ℝ fN z :=
  (h.hsmooth z hz).differentiableAt (by simp)

theorem continuousAt {fN : ℝ → ℝ} {sN : ℝ} (h : IsDecreasingFertility fN sN)
    {z : ℝ} (hz : 0 ≤ z) : ContinuousAt fN z := (h.differentiableAt hz).continuousAt

theorem continuousOn_Ici {fN : ℝ → ℝ} {sN : ℝ} (h : IsDecreasingFertility fN sN) :
    ContinuousOn fN (Set.Ici 0) := fun _ hz ↦ (h.continuousAt hz).continuousWithinAt

theorem strictAntiOn_Ici {fN : ℝ → ℝ} {sN : ℝ} (h : IsDecreasingFertility fN sN) :
    StrictAntiOn fN (Set.Ici 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici 0) h.continuousOn_Ici ?_
  rw [interior_Ici]; exact fun z hz ↦ h.hderiv_neg z hz.le

theorem add_mul_deriv_pos {fN : ℝ → ℝ} {sN : ℝ} (h : IsDecreasingFertility fN sN)
    {z : ℝ} (hz : 0 ≤ z) : 0 < fN z + z * deriv fN z := by
  have hdiff : HasDerivAt (fun w ↦ w * fN w) (1 * fN z + z * deriv fN z) z :=
    (hasDerivAt_id z).mul (h.differentiableAt hz).hasDerivAt
  have hpos := h.htotal_deriv_pos z hz
  rwa [hdiff.deriv, one_mul] at hpos

end IsDecreasingFertility

/-- Carrying capacity `x̃_N > 0` of the non-migrant population satisfying `s_N f_N(x̃_N) = 1`. -/
noncomputable def nonMigrantCarryingCapacity (fN : ℝ → ℝ) (sN : ℝ) : ℝ :=
  sInf {z : ℝ | 0 < z ∧ sN * fN z = 1}

theorem nonMigrantCarryingCapacity_def (fN : ℝ → ℝ) (sN : ℝ) :
    nonMigrantCarryingCapacity fN sN = sInf {z : ℝ | 0 < z ∧ sN * fN z = 1} := by rfl

theorem existsUnique_nonMigrantCarryingCapacity {fN : ℝ → ℝ} {sN : ℝ}
    (hH2 : IsDecreasingFertility fN sN) :
    ∃! z, 0 < z ∧ sN * fN z = 1 := by
  obtain ⟨M, hM_pos, hM_sub⟩ := hH2.heventually_subcritical
  have hcont : ContinuousOn (fun z ↦ sN * fN z) (Set.Icc 0 M) :=
    continuousOn_const.mul (hH2.continuousOn_Ici.mono Set.Icc_subset_Ici_self)
  obtain ⟨z, hzIcc, hz1⟩ := intermediate_value_Icc' hM_pos.le hcont
    ⟨hM_sub.le, hH2.hzero_persist.le⟩
  have hz0 : z ≠ 0 := fun h ↦ hH2.hzero_persist.ne' (h ▸ hz1)
  refine ⟨z, ⟨lt_of_le_of_ne hzIcc.1 hz0.symm, hz1⟩, ?_⟩
  rintro y ⟨hy_pos, hy1⟩
  exact hH2.strictAntiOn_Ici.injOn hy_pos.le hzIcc.1
    (mul_left_cancel₀ hH2.sN_pos.ne' (hy1.trans hz1.symm))

private lemma nonMigrantCarryingCapacity_spec {fN : ℝ → ℝ} {sN : ℝ}
    (hH2 : IsDecreasingFertility fN sN) :
    0 < nonMigrantCarryingCapacity fN sN ∧ sN * fN (nonMigrantCarryingCapacity fN sN) = 1 := by
  obtain ⟨z, hz, huniq⟩ := existsUnique_nonMigrantCarryingCapacity hH2
  have hset : {w : ℝ | 0 < w ∧ sN * fN w = 1} = {z} :=
    Set.eq_singleton_iff_unique_mem.mpr ⟨hz, fun w hw ↦ huniq w hw⟩
  rw [nonMigrantCarryingCapacity_def, hset, csInf_singleton]
  exact hz

theorem nonMigrantCarryingCapacity_pos {fN : ℝ → ℝ} {sN : ℝ}
    (hH2 : IsDecreasingFertility fN sN) : 0 < nonMigrantCarryingCapacity fN sN :=
  (nonMigrantCarryingCapacity_spec hH2).1

theorem mul_fN_nonMigrantCarryingCapacity {fN : ℝ → ℝ} {sN : ℝ}
    (hH2 : IsDecreasingFertility fN sN) :
    sN * fN (nonMigrantCarryingCapacity fN sN) = 1 := (nonMigrantCarryingCapacity_spec hH2).2

theorem eq_nonMigrantCarryingCapacity_of_nonneg {fN : ℝ → ℝ} {sN : ℝ}
    (hH2 : IsDecreasingFertility fN sN) {z : ℝ} (hz : 0 ≤ z) (hroot : sN * fN z = 1) :
    z = nonMigrantCarryingCapacity fN sN :=
  hH2.strictAntiOn_Ici.injOn hz (nonMigrantCarryingCapacity_pos hH2).le
    (mul_left_cancel₀ hH2.sN_pos.ne' (hroot.trans (mul_fN_nonMigrantCarryingCapacity hH2).symm))

theorem nonMigrant_roots_eq_singleton {fN : ℝ → ℝ} {sN : ℝ}
    (hH2 : IsDecreasingFertility fN sN) :
    {z : ℝ | 0 ≤ z ∧ sN * fN z = 1} = {nonMigrantCarryingCapacity fN sN} := by
  ext z; simp only [Set.mem_ofPred, Set.mem_singleton_iff]
  exact ⟨fun ⟨hz0, hz1⟩ ↦ eq_nonMigrantCarryingCapacity_of_nonneg hH2 hz0 hz1,
    fun h ↦ h ▸ ⟨(nonMigrantCarryingCapacity_pos hH2).le, mul_fN_nonMigrantCarryingCapacity hH2⟩⟩

theorem one_lt_mul_fN_iff_lt_nonMigrantCarryingCapacity {fN : ℝ → ℝ} {sN : ℝ}
    (hH2 : IsDecreasingFertility fN sN) {z : ℝ} (hz : 0 ≤ z) :
    1 < sN * fN z ↔ z < nonMigrantCarryingCapacity fN sN := by
  rw [← mul_fN_nonMigrantCarryingCapacity hH2, mul_lt_mul_iff_right₀ hH2.sN_pos]
  exact hH2.strictAntiOn_Ici.lt_iff_gt (nonMigrantCarryingCapacity_pos hH2).le hz

theorem mul_fN_lt_one_iff_nonMigrantCarryingCapacity_lt {fN : ℝ → ℝ} {sN : ℝ}
    (hH2 : IsDecreasingFertility fN sN) {z : ℝ} (hz : 0 ≤ z) :
    sN * fN z < 1 ↔ nonMigrantCarryingCapacity fN sN < z := by
  rw [← mul_fN_nonMigrantCarryingCapacity hH2, mul_lt_mul_iff_right₀ hH2.sN_pos]
  exact hH2.strictAntiOn_Ici.lt_iff_gt hz (nonMigrantCarryingCapacity_pos hH2).le

/-! ### 4. Origin Threshold Strategy, Equilibrium Reduction, and Supercritical Root -/

/-- Bifurcation threshold `φ₁ = (1 - s_N f_N(0)) / (s_M f_M(0) - s_N f_N(0))`. -/
noncomputable def phiThreshold (fM fN : ℝ → ℝ) (sM sN : ℝ) : ℝ :=
  (1 - sN * fN 0) / (sM * fM 0 - sN * fN 0)

theorem phiThreshold_def (fM fN : ℝ → ℝ) (sM sN : ℝ) :
    phiThreshold fM fN sM sN = (1 - sN * fN 0) / (sM * fM 0 - sN * fN 0) := by rfl

theorem phiThreshold_mem_Ioo {fM fN : ℝ → ℝ} {sM sN C₀ : ℝ}
    (hH1 : IsMigrantAlleeFertility fM sM C₀) (hH2 : IsDecreasingFertility fN sN) :
    phiThreshold fM fN sM sN ∈ Set.Ioo 0 1 := by
  have hden : sM * fM 0 - sN * fN 0 < 0 := by linarith [hH1.mul_fM_zero_lt_one, hH2.hzero_persist]
  have hnum : 1 - sN * fN 0 < 0 := by linarith [hH2.hzero_persist]
  rw [phiThreshold_def]
  exact ⟨div_pos_of_neg_of_neg hnum hden,
    (div_lt_one_of_neg hden).mpr (by linarith [hH1.mul_fM_zero_lt_one])⟩

/-- At the extinction equilibrium `X = 0`, `R₀(0, φ) = 1` if and only if `φ = φ₁`. -/
theorem origin_r0_eq_one_iff {fM fN : ℝ → ℝ} {sM sN p q C₀ φ : ℝ}
    (hH1 : IsMigrantAlleeFertility fM sM C₀) (hH2 : IsDecreasingFertility fN sN) :
    r0 fM fN sM sN p q 0 φ = 1 ↔ φ = phiThreshold fM fN sM sN := by
  have hden : sM * fM 0 - sN * fN 0 ≠ 0 := by linarith [hH1.mul_fM_zero_lt_one, hH2.hzero_persist]
  rw [r0_apply, competingMigrant_zero, competingNonMigrant_zero, phiThreshold_def]
  refine ⟨fun h ↦ (eq_div_iff hden).mpr (by linarith), fun h ↦ ?_⟩
  rw [h, div_eq_inv_mul]; field_simp [hden]; ring

/-- Below `φ₁`, the zero-state basic reproduction number satisfies `R₀(0, φ) > 1`. -/
theorem origin_r0_gt_one_of_lt_phiThreshold {fM fN : ℝ → ℝ} {sM sN p q C₀ φ : ℝ}
    (hH1 : IsMigrantAlleeFertility fM sM C₀) (hH2 : IsDecreasingFertility fN sN)
    (hφ : φ < phiThreshold fM fN sM sN) :
    1 < r0 fM fN sM sN p q 0 φ := by
  have hden : sM * fM 0 - sN * fN 0 < 0 := by linarith [hH1.mul_fM_zero_lt_one, hH2.hzero_persist]
  rw [phiThreshold_def, lt_div_iff_of_neg hden] at hφ
  rw [r0_apply, competingMigrant_zero, competingNonMigrant_zero]; linarith

/-- Above `φ₁`, the zero-state basic reproduction number satisfies `R₀(0, φ) < 1`. -/
theorem origin_r0_lt_one_of_phiThreshold_lt {fM fN : ℝ → ℝ} {sM sN p q C₀ φ : ℝ}
    (hH1 : IsMigrantAlleeFertility fM sM C₀) (hH2 : IsDecreasingFertility fN sN)
    (hφ : phiThreshold fM fN sM sN < φ) :
    r0 fM fN sM sN p q 0 φ < 1 := by
  have hden : sM * fM 0 - sN * fN 0 < 0 := by linarith [hH1.mul_fM_zero_lt_one, hH2.hzero_persist]
  rw [phiThreshold_def, div_lt_iff_of_neg hden] at hφ
  rw [r0_apply, competingMigrant_zero, competingNonMigrant_zero]; linarith

/-- Effective migrant crowding coefficient `d₁(φ) = φ s_M + p (1 - φ) s_N`. -/
def d1 (sM sN p φ : ℝ) : ℝ := φ * sM + p * (1 - φ) * sN

theorem d1_def : d1 = fun (sM sN p φ : ℝ) ↦ φ * sM + p * (1 - φ) * sN := by rfl
@[grind =] theorem d1_apply (sM sN p φ : ℝ) : d1 sM sN p φ = φ * sM + p * (1 - φ) * sN := by rfl
@[simp, grind =] theorem d1_zero (sM sN p : ℝ) : d1 sM sN p 0 = p * sN := by simp [d1_apply]
@[simp, grind =] theorem d1_one (sM sN p : ℝ) : d1 sM sN p 1 = sM := by simp [d1_apply]

theorem d1_pos {sM sN p φ : ℝ} (hsM : 0 < sM) (hsN : 0 < sN) (hp : 0 < p)
    (hφ : φ ∈ Set.Icc 0 1) : 0 < d1 sM sN p φ := by
  rw [d1_apply]
  rcases eq_or_lt_of_le hφ.1 with rfl | hφ_pos
  · simp [mul_pos hp hsN]
  · exact add_pos_of_pos_of_nonneg (mul_pos hφ_pos hsM)
      (mul_nonneg (mul_nonneg hp.le (sub_nonneg.mpr hφ.2)) hsN.le)

/-- Effective non-migrant crowding coefficient `d₂(φ) = q φ s_M + (1 - φ) s_N`. -/
def d2 (sM sN q φ : ℝ) : ℝ := q * φ * sM + (1 - φ) * sN

theorem d2_def : d2 = fun (sM sN q φ : ℝ) ↦ q * φ * sM + (1 - φ) * sN := by rfl
@[grind =] theorem d2_apply (sM sN q φ : ℝ) : d2 sM sN q φ = q * φ * sM + (1 - φ) * sN := by rfl
@[simp, grind =] theorem d2_zero (sM sN q : ℝ) : d2 sM sN q 0 = sN := by simp [d2_apply]
@[simp, grind =] theorem d2_one (sM sN q : ℝ) : d2 sM sN q 1 = q * sM := by simp [d2_apply]

theorem d2_pos {sM sN q φ : ℝ} (hsM : 0 < sM) (hsN : 0 < sN) (hq : 0 < q)
    (hφ : φ ∈ Set.Icc 0 1) : 0 < d2 sM sN q φ := by
  rw [d2_apply]
  rcases eq_or_lt_of_le hφ.2 with rfl | hφ_lt
  · simp [mul_pos hq hsM]
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (mul_nonneg hq.le hφ.1) hsM.le)
      (mul_pos (sub_pos.mpr hφ_lt) hsN)

/-- Scalar equilibrium reproduction function
`Q_φ(x) = φ s_M f_M(d₁(φ) x) + (1 - φ) s_N f_N(d₂(φ) x)`. -/
def qPhi (fM fN : ℝ → ℝ) (sM sN p q φ x : ℝ) : ℝ :=
  φ * sM * fM (d1 sM sN p φ * x) + (1 - φ) * sN * fN (d2 sM sN q φ * x)

theorem qPhi_def :
    qPhi = fun (fM fN : ℝ → ℝ) (sM sN p q φ x : ℝ) ↦
      φ * sM * fM (d1 sM sN p φ * x) + (1 - φ) * sN * fN (d2 sM sN q φ * x) := by rfl

@[grind =]
theorem qPhi_apply (fM fN : ℝ → ℝ) (sM sN p q φ x : ℝ) :
    qPhi fM fN sM sN p q φ x =
      φ * sM * fM (d1 sM sN p φ * x) + (1 - φ) * sN * fN (d2 sM sN q φ * x) := by rfl

@[simp, grind =]
theorem qPhi_at_zero (fM fN : ℝ → ℝ) (sM sN p q φ : ℝ) :
    qPhi fM fN sM sN p q φ 0 = r0 fM fN sM sN p q 0 φ := by simp [qPhi_apply, r0_apply]; ring

/-- Auxiliary curve `F_φ^M(x) = 1 - φ s_M f_M(d₁(φ) x)`. -/
def fPhiM (fM : ℝ → ℝ) (sM sN p φ x : ℝ) : ℝ := 1 - φ * sM * fM (d1 sM sN p φ * x)

theorem fPhiM_def :
    fPhiM = fun (fM : ℝ → ℝ) (sM sN p φ x : ℝ) ↦ 1 - φ * sM * fM (d1 sM sN p φ * x) := by rfl
@[simp, grind =] theorem fPhiM_apply (fM : ℝ → ℝ) (sM sN p φ x : ℝ) :
    fPhiM fM sM sN p φ x = 1 - φ * sM * fM (d1 sM sN p φ * x) := by rfl

/-- Auxiliary curve `F_φ^N(x) = (1 - φ) s_N f_N(d₂(φ) x)`. -/
def fPhiN (fN : ℝ → ℝ) (sM sN q φ x : ℝ) : ℝ := (1 - φ) * sN * fN (d2 sM sN q φ * x)

theorem fPhiN_def :
    fPhiN = fun (fN : ℝ → ℝ) (sM sN q φ x : ℝ) ↦ (1 - φ) * sN * fN (d2 sM sN q φ * x) := by rfl
@[simp, grind =] theorem fPhiN_apply (fN : ℝ → ℝ) (sM sN q φ x : ℝ) :
    fPhiN fN sM sN q φ x = (1 - φ) * sN * fN (d2 sM sN q φ * x) := by rfl

theorem qPhi_sub_one_eq_fPhiN_sub_fPhiM (fM fN : ℝ → ℝ) (sM sN p q φ x : ℝ) :
    qPhi fM fN sM sN p q φ x - 1 = fPhiN fN sM sN q φ x - fPhiM fM sM sN p φ x := by
  simp [qPhi_apply]; ring

theorem hasDerivAt_qPhi {fM fN : ℝ → ℝ} {sM sN p q C₀ φ x : ℝ}
    (hH1 : IsMigrantAlleeFertility fM sM C₀) (hH2 : IsDecreasingFertility fN sN)
    (hp : 0 < p) (hq : 0 < q) (hφ : φ ∈ Set.Icc 0 1) (hx : 0 ≤ x) :
    HasDerivAt (qPhi fM fN sM sN p q φ)
      (d1 sM sN p φ * φ * sM * deriv fM (d1 sM sN p φ * x) +
        d2 sM sN q φ * (1 - φ) * sN * deriv fN (d2 sM sN q φ * x)) x := by
  have hd1 : 0 ≤ d1 sM sN p φ * x := mul_nonneg (d1_pos hH1.sM_pos hH2.sN_pos hp hφ).le hx
  have hd2 : 0 ≤ d2 sM sN q φ * x := mul_nonneg (d2_pos hH1.sM_pos hH2.sN_pos hq hφ).le hx
  have h1 := (hH1.differentiableAt hd1).hasDerivAt.comp x
    (by simpa using (hasDerivAt_id x).const_mul (d1 sM sN p φ))
  have h2 := (hH2.differentiableAt hd2).hasDerivAt.comp x
    (by simpa using (hasDerivAt_id x).const_mul (d2 sM sN q φ))
  have hsum := (h1.const_mul (φ * sM)).add (h2.const_mul ((1 - φ) * sN))
  exact (hsum.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun w ↦ by simp [qPhi_apply])).congr_deriv (by ring)

theorem deriv_qPhi {fM fN : ℝ → ℝ} {sM sN p q C₀ φ x : ℝ}
    (hH1 : IsMigrantAlleeFertility fM sM C₀) (hH2 : IsDecreasingFertility fN sN)
    (hp : 0 < p) (hq : 0 < q) (hφ : φ ∈ Set.Icc 0 1) (hx : 0 ≤ x) :
    deriv (qPhi fM fN sM sN p q φ) x =
      d1 sM sN p φ * φ * sM * deriv fM (d1 sM sN p φ * x) +
        d2 sM sN q φ * (1 - φ) * sN * deriv fN (d2 sM sN q φ * x) :=
  (hasDerivAt_qPhi hH1 hH2 hp hq hφ hx).deriv

/-- Equivalence between `1 < s_N f_N(C₀ / p)` and `C₀ < p x̃_N`. -/
theorem one_lt_mul_fN_div_iff_c0_lt_mul_carryingCapacity {fN : ℝ → ℝ} {sN C₀ p : ℝ}
    (hH2 : IsDecreasingFertility fN sN) (hC₀ : 0 ≤ C₀) (hp : 0 < p) :
    1 < sN * fN (C₀ / p) ↔ C₀ < p * nonMigrantCarryingCapacity fN sN := by
  rw [one_lt_mul_fN_iff_lt_nonMigrantCarryingCapacity hH2 (div_nonneg hC₀ hp.le),
    div_lt_iff₀ hp, mul_comm]

theorem strictAntiOn_qPhi_Ici {fM fN : ℝ → ℝ} {sM sN p q C₀ φ : ℝ}
    (hH1 : IsMigrantAlleeFertility fM sM C₀) (hH2 : IsDecreasingFertility fN sN)
    (hp : 0 < p) (hq : 0 < q) (hφ : φ ∈ Set.Ioo 0 1) :
    StrictAntiOn (qPhi fM fN sM sN p q φ) (Set.Ici (C₀ / d1 sM sN p φ)) := by
  have hd1_pos := d1_pos hH1.sM_pos hH2.sN_pos hp (Set.Ioo_subset_Icc_self hφ)
  have hd2_pos := d2_pos hH1.sM_pos hH2.sN_pos hq (Set.Ioo_subset_Icc_self hφ)
  have hx0_pos : 0 < C₀ / d1 sM sN p φ := div_pos hH1.hC₀_pos hd1_pos
  have hcont : ContinuousOn (qPhi fM fN sM sN p q φ) (Set.Ici (C₀ / d1 sM sN p φ)) := fun x hx ↦
    (hasDerivAt_qPhi hH1 hH2 hp hq (Set.Ioo_subset_Icc_self hφ)
      (hx0_pos.le.trans hx)).continuousAt.continuousWithinAt
  refine strictAntiOn_of_deriv_neg (convex_Ici _) hcont ?_
  rw [interior_Ici]; intro x hx
  have hx_nn : 0 ≤ x := hx0_pos.le.trans hx.le
  rw [deriv_qPhi hH1 hH2 hp hq (Set.Ioo_subset_Icc_self hφ) hx_nn]
  have hd1x : C₀ < d1 sM sN p φ * x := by rwa [Set.mem_Ioi, div_lt_iff₀ hd1_pos, mul_comm] at hx
  have hterm1 := mul_neg_of_pos_of_neg (mul_pos (mul_pos hd1_pos hφ.1) hH1.sM_pos)
    (hH1.hderiv_neg_gt _ hd1x)
  have hterm2 := mul_neg_of_pos_of_neg (mul_pos (mul_pos hd2_pos (sub_pos.mpr hφ.2)) hH2.sN_pos)
    (hH2.hderiv_neg _ (mul_nonneg hd2_pos.le hx_nn))
  linarith

theorem fPhiM_lt_fPhiN_at_crit {fM fN : ℝ → ℝ} {sM sN p q C₀ φ : ℝ}
    (hH1 : IsMigrantAlleeFertility fM sM C₀) (hH2 : IsDecreasingFertility fN sN)
    (hp : 0 < p) (hq : 0 < q) (hfN_c0 : 1 < sN * fN (C₀ / p))
    (hq_sM : q * sM < sN) (hp_sN : p * sN < sM) (hφ : φ ∈ Set.Ioo 0 1) :
    fPhiM fM sM sN p φ (C₀ / d1 sM sN p φ) < fPhiN fN sM sN q φ (C₀ / d1 sM sN p φ) := by
  have hd1_gt : p * sN < d1 sM sN p φ := by rw [d1_apply]; nlinarith [hφ.1, hφ.2]
  have hd1_pos : 0 < d1 sM sN p φ := lt_trans (mul_pos hp hH2.sN_pos) hd1_gt
  have hd2_lt : d2 sM sN q φ < sN := by rw [d2_apply]; nlinarith [hφ.1, hφ.2]
  have hd2_pos := d2_pos hH1.sM_pos hH2.sN_pos hq (Set.Ioo_subset_Icc_self hφ)
  have hd2_arg_lt : d2 sM sN q φ * (C₀ / d1 sM sN p φ) < C₀ / p := by
    have h1 : d2 sM sN q φ * (C₀ / d1 sM sN p φ) < sN * (C₀ / (p * sN)) :=
      mul_lt_mul'' hd2_lt (div_lt_div_of_pos_left hH1.hC₀_pos (mul_pos hp hH2.sN_pos) hd1_gt)
        hd2_pos.le (div_pos hH1.hC₀_pos hd1_pos).le
    have h2 : sN * (C₀ / (p * sN)) = C₀ / p := by
      have hsN0 := hH2.sN_pos.ne'; have hp0 := hp.ne'; field_simp [hsN0, hp0]
    exact h1.trans_eq h2
  have hfN_gt_one : 1 < sN * fN (d2 sM sN q φ * (C₀ / d1 sM sN p φ)) := by
    have hfN_gt := hH2.strictAntiOn_Ici
      (mul_nonneg hd2_pos.le (div_pos hH1.hC₀_pos hd1_pos).le)
      (div_pos hH1.hC₀_pos hp).le hd2_arg_lt
    exact lt_trans hfN_c0 (mul_lt_mul_of_pos_left hfN_gt hH2.sN_pos)
  rw [fPhiM_apply, fPhiN_apply, mul_div_cancel₀ C₀ hd1_pos.ne']
  linarith [mul_lt_mul_of_pos_left hH1.hpeak hφ.1,
    mul_lt_mul_of_pos_left hfN_gt_one (sub_pos.mpr hφ.2)]

/-- Unique existence of a supercritical egg equilibrium `x̄₁(φ) ∈ (C₀ / d₁(φ), ∞)` solving
`Q_φ(x) = 1` for every `φ ∈ (0, 1)`. -/
theorem existsUnique_qPhi_eq_one_gt_crit {fM fN : ℝ → ℝ} {sM sN p q C₀ φ : ℝ}
    (hH1 : IsMigrantAlleeFertility fM sM C₀) (hH2 : IsDecreasingFertility fN sN)
    (hp : 0 < p) (hq : 0 < q) (hfN_c0 : 1 < sN * fN (C₀ / p))
    (hq_sM : q * sM < sN) (hp_sN : p * sN < sM) (hφ : φ ∈ Set.Ioo 0 1) :
    ∃! x, C₀ / d1 sM sN p φ < x ∧ qPhi fM fN sM sN p q φ x = 1 := by
  have hd1_pos := d1_pos hH1.sM_pos hH2.sN_pos hp (Set.Ioo_subset_Icc_self hφ)
  have hd2_pos := d2_pos hH1.sM_pos hH2.sN_pos hq (Set.Ioo_subset_Icc_self hφ)
  set x₀ := C₀ / d1 sM sN p φ
  have hq_x0 : 1 < qPhi fM fN sM sN p q φ x₀ := by
    linarith [fPhiM_lt_fPhiN_at_crit hH1 hH2 hp hq hfN_c0 hq_sM hp_sN hφ,
      qPhi_sub_one_eq_fPhiN_sub_fPhiM fM fN sM sN p q φ x₀]
  set xhatM := migrantCarryingCapacity fM sM C₀
  set xtildeN := nonMigrantCarryingCapacity fN sN
  set B := max (xhatM / d1 sM sN p φ) (xtildeN / d2 sM sN q φ) + 1
  have hx0_lt_B : x₀ < B := by
    linarith [div_lt_div_of_pos_right (c0_lt_migrantCarryingCapacity hH1) hd1_pos,
      le_max_left (xhatM / d1 sM sN p φ) (xtildeN / d2 sM sN q φ)]
  have hd1B_gt : xhatM < d1 sM sN p φ * B := by
    have hlt : xhatM / d1 sM sN p φ < B := lt_of_le_of_lt (le_max_left _ _) (lt_add_one _)
    rwa [div_lt_iff₀ hd1_pos, mul_comm] at hlt
  have hd2B_gt : xtildeN < d2 sM sN q φ * B := by
    have hlt : xtildeN / d2 sM sN q φ < B := lt_of_le_of_lt (le_max_right _ _) (lt_add_one _)
    rwa [div_lt_iff₀ hd2_pos, mul_comm] at hlt
  have hfMB_lt : sM * fM (d1 sM sN p φ * B) < 1 := by
    rw [← mul_fM_migrantCarryingCapacity hH1]
    exact mul_lt_mul_of_pos_left
      (hH1.strictAntiOn_Ici (c0_lt_migrantCarryingCapacity hH1).le
        ((c0_lt_migrantCarryingCapacity hH1).trans hd1B_gt).le hd1B_gt) hH1.sM_pos
  have hfNB_lt : sN * fN (d2 sM sN q φ * B) < 1 :=
    (mul_fN_lt_one_iff_nonMigrantCarryingCapacity_lt hH2
      ((nonMigrantCarryingCapacity_pos hH2).trans hd2B_gt).le).mpr hd2B_gt
  have hq_B : qPhi fM fN sM sN p q φ B < 1 := by
    rw [qPhi_apply]
    linarith [mul_lt_mul_of_pos_left hfMB_lt hφ.1,
      mul_lt_mul_of_pos_left hfNB_lt (sub_pos.mpr hφ.2)]
  have hcont : ContinuousOn (qPhi fM fN sM sN p q φ) (Set.Icc x₀ B) := fun x hx ↦
    (hasDerivAt_qPhi hH1 hH2 hp hq (Set.Ioo_subset_Icc_self hφ)
      ((div_pos hH1.hC₀_pos hd1_pos).le.trans hx.1)).continuousAt.continuousWithinAt
  obtain ⟨x, hxIcc, hx1⟩ := intermediate_value_Icc' hx0_lt_B.le hcont ⟨hq_B.le, hq_x0.le⟩
  have hx_ne : x ≠ x₀ := fun h ↦ hq_x0.ne' (h ▸ hx1)
  refine ⟨x, ⟨lt_of_le_of_ne hxIcc.1 hx_ne.symm, hx1⟩, fun y ⟨hy_gt, hy1⟩ ↦ ?_⟩
  exact (strictAntiOn_qPhi_Ici hH1 hH2 hp hq hφ).injOn hy_gt.le hxIcc.1 (hy1.trans hx1.symm)

/-! ### 5. Subthreshold Uniqueness, Canonical Equilibria, and Fixed-Point Bijection -/

/-- Subthreshold root-uniqueness and inter-morph competition assumption on `Q_φ` and `(p, q)`. -/
structure IsSubthresholdUniqueness (fM fN : ℝ → ℝ) (sM sN p q C₀ : ℝ) : Prop where
  hp : p ∈ Set.Ioo 0 1
  hq : q ∈ Set.Ioo 0 1
  hsubthreshold_unique :
    ∀ φ ∈ Set.Ioo 0 1, ∀ x ∈ Set.Ioo 0 (C₀ / d1 sM sN p φ),
      ∀ y ∈ Set.Ioo 0 (C₀ / d1 sM sN p φ),
      qPhi fM fN sM sN p q φ x = 1 → qPhi fM fN sM sN p q φ y = 1 → x = y
  hc0_lt : C₀ < p * nonMigrantCarryingCapacity fN sN
  hq_sM : q * sM < sN
  hp_sN : p * sN < sM

@[grind =]
theorem isSubthresholdUniqueness_iff {fM fN : ℝ → ℝ} {sM sN p q C₀ : ℝ} :
    IsSubthresholdUniqueness fM fN sM sN p q C₀ ↔
      p ∈ Set.Ioo 0 1 ∧ q ∈ Set.Ioo 0 1 ∧
      (∀ φ ∈ Set.Ioo 0 1, ∀ x ∈ Set.Ioo 0 (C₀ / d1 sM sN p φ),
        ∀ y ∈ Set.Ioo 0 (C₀ / d1 sM sN p φ),
        qPhi fM fN sM sN p q φ x = 1 → qPhi fM fN sM sN p q φ y = 1 → x = y) ∧
      C₀ < p * nonMigrantCarryingCapacity fN sN ∧ q * sM < sN ∧ p * sN < sM :=
  ⟨fun h ↦ ⟨h.hp, h.hq, h.hsubthreshold_unique, h.hc0_lt, h.hq_sM, h.hp_sN⟩,
   fun ⟨h1, h2, h3, h4, h5, h6⟩ ↦ ⟨h1, h2, h3, h4, h5, h6⟩⟩

namespace IsSubthresholdUniqueness

theorem p_pos {fM fN : ℝ → ℝ} {sM sN p q C₀ : ℝ}
    (h : IsSubthresholdUniqueness fM fN sM sN p q C₀) : 0 < p := h.hp.1
theorem p_lt_one {fM fN : ℝ → ℝ} {sM sN p q C₀ : ℝ}
    (h : IsSubthresholdUniqueness fM fN sM sN p q C₀) : p < 1 := h.hp.2
theorem q_pos {fM fN : ℝ → ℝ} {sM sN p q C₀ : ℝ}
    (h : IsSubthresholdUniqueness fM fN sM sN p q C₀) : 0 < q := h.hq.1
theorem q_lt_one {fM fN : ℝ → ℝ} {sM sN p q C₀ : ℝ}
    (h : IsSubthresholdUniqueness fM fN sM sN p q C₀) : q < 1 := h.hq.2

theorem one_lt_mul_fN_c0_div_p {fM fN : ℝ → ℝ} {sM sN p q C₀ : ℝ}
    (hH1 : IsMigrantAlleeFertility fM sM C₀) (hH2 : IsDecreasingFertility fN sN)
    (hH3 : IsSubthresholdUniqueness fM fN sM sN p q C₀) :
    1 < sN * fN (C₀ / p) :=
  (one_lt_mul_fN_div_iff_c0_lt_mul_carryingCapacity hH2 hH1.hC₀_pos.le hH3.p_pos).mpr hH3.hc0_lt

end IsSubthresholdUniqueness

/-- Supercritical equilibrium egg abundance `x̄₁(φ) ∈ (C₀ / d₁(φ), ∞)` solving
`Q_φ(x̄₁(φ)) = 1`. -/
noncomputable def upperEggEquilibrium (fM fN : ℝ → ℝ) (sM sN p q C₀ φ : ℝ) : ℝ :=
  sInf {x : ℝ | C₀ / d1 sM sN p φ < x ∧ qPhi fM fN sM sN p q φ x = 1}

theorem upperEggEquilibrium_def (fM fN : ℝ → ℝ) (sM sN p q C₀ φ : ℝ) :
    upperEggEquilibrium fM fN sM sN p q C₀ φ =
      sInf {x : ℝ | C₀ / d1 sM sN p φ < x ∧ qPhi fM fN sM sN p q φ x = 1} := by rfl

private lemma upperEggEquilibrium_spec {fM fN : ℝ → ℝ} {sM sN p q C₀ φ : ℝ}
    (hH1 : IsMigrantAlleeFertility fM sM C₀) (hH2 : IsDecreasingFertility fN sN)
    (hH3 : IsSubthresholdUniqueness fM fN sM sN p q C₀) (hφ : φ ∈ Set.Ioo 0 1) :
    C₀ / d1 sM sN p φ < upperEggEquilibrium fM fN sM sN p q C₀ φ ∧
      qPhi fM fN sM sN p q φ (upperEggEquilibrium fM fN sM sN p q C₀ φ) = 1 := by
  obtain ⟨x, hx, huniq⟩ := existsUnique_qPhi_eq_one_gt_crit hH1 hH2 hH3.p_pos hH3.q_pos
    (hH3.one_lt_mul_fN_c0_div_p hH1 hH2) hH3.hq_sM hH3.hp_sN hφ
  have hset : {w : ℝ | C₀ / d1 sM sN p φ < w ∧ qPhi fM fN sM sN p q φ w = 1} = {x} :=
    Set.eq_singleton_iff_unique_mem.mpr ⟨hx, fun w hw ↦ huniq w hw⟩
  rw [upperEggEquilibrium_def, hset, csInf_singleton]
  exact hx

theorem crit_lt_upperEggEquilibrium {fM fN : ℝ → ℝ} {sM sN p q C₀ φ : ℝ}
    (hH1 : IsMigrantAlleeFertility fM sM C₀) (hH2 : IsDecreasingFertility fN sN)
    (hH3 : IsSubthresholdUniqueness fM fN sM sN p q C₀) (hφ : φ ∈ Set.Ioo 0 1) :
    C₀ / d1 sM sN p φ < upperEggEquilibrium fM fN sM sN p q C₀ φ :=
  (upperEggEquilibrium_spec hH1 hH2 hH3 hφ).1

theorem upperEggEquilibrium_pos {fM fN : ℝ → ℝ} {sM sN p q C₀ φ : ℝ}
    (hH1 : IsMigrantAlleeFertility fM sM C₀) (hH2 : IsDecreasingFertility fN sN)
    (hH3 : IsSubthresholdUniqueness fM fN sM sN p q C₀) (hφ : φ ∈ Set.Ioo 0 1) :
    0 < upperEggEquilibrium fM fN sM sN p q C₀ φ :=
  lt_trans (div_pos hH1.hC₀_pos
    (d1_pos hH1.sM_pos hH2.sN_pos hH3.p_pos (Set.Ioo_subset_Icc_self hφ)))
    (crit_lt_upperEggEquilibrium hH1 hH2 hH3 hφ)

theorem qPhi_upperEggEquilibrium {fM fN : ℝ → ℝ} {sM sN p q C₀ φ : ℝ}
    (hH1 : IsMigrantAlleeFertility fM sM C₀) (hH2 : IsDecreasingFertility fN sN)
    (hH3 : IsSubthresholdUniqueness fM fN sM sN p q C₀) (hφ : φ ∈ Set.Ioo 0 1) :
    qPhi fM fN sM sN p q φ (upperEggEquilibrium fM fN sM sN p q C₀ φ) = 1 :=
  (upperEggEquilibrium_spec hH1 hH2 hH3 hφ).2

theorem eq_upperEggEquilibrium_of_ge_crit {fM fN : ℝ → ℝ} {sM sN p q C₀ φ x : ℝ}
    (hH1 : IsMigrantAlleeFertility fM sM C₀) (hH2 : IsDecreasingFertility fN sN)
    (hH3 : IsSubthresholdUniqueness fM fN sM sN p q C₀) (hφ : φ ∈ Set.Ioo 0 1)
    (hx : C₀ / d1 sM sN p φ ≤ x) (hroot : qPhi fM fN sM sN p q φ x = 1) :
    x = upperEggEquilibrium fM fN sM sN p q C₀ φ :=
  (strictAntiOn_qPhi_Ici hH1 hH2 hH3.p_pos hH3.q_pos hφ).injOn hx
    (crit_lt_upperEggEquilibrium hH1 hH2 hH3 hφ).le
    (hroot.trans (qPhi_upperEggEquilibrium hH1 hH2 hH3 hφ).symm)

/-- Supercritical positive equilibrium `x*(φ) = (x̄₁(φ), φ s_M x̄₁(φ), (1 - φ) s_N x̄₁(φ))`. -/
noncomputable def upperPositiveEquilibrium (fM fN : ℝ → ℝ) (sM sN p q C₀ φ : ℝ) : Fin 3 → ℝ :=
  ![upperEggEquilibrium fM fN sM sN p q C₀ φ,
    φ * sM * upperEggEquilibrium fM fN sM sN p q C₀ φ,
    (1 - φ) * sN * upperEggEquilibrium fM fN sM sN p q C₀ φ]

theorem upperPositiveEquilibrium_def (fM fN : ℝ → ℝ) (sM sN p q C₀ φ : ℝ) :
    upperPositiveEquilibrium fM fN sM sN p q C₀ φ =
      ![upperEggEquilibrium fM fN sM sN p q C₀ φ,
        φ * sM * upperEggEquilibrium fM fN sM sN p q C₀ φ,
        (1 - φ) * sN * upperEggEquilibrium fM fN sM sN p q C₀ φ] := by rfl

@[simp, grind =] theorem upperPositiveEquilibrium_zero (fM fN : ℝ → ℝ) (sM sN p q C₀ φ : ℝ) :
    upperPositiveEquilibrium fM fN sM sN p q C₀ φ 0 =
      upperEggEquilibrium fM fN sM sN p q C₀ φ := by rfl
@[simp, grind =] theorem upperPositiveEquilibrium_one (fM fN : ℝ → ℝ) (sM sN p q C₀ φ : ℝ) :
    upperPositiveEquilibrium fM fN sM sN p q C₀ φ 1 =
      φ * sM * upperEggEquilibrium fM fN sM sN p q C₀ φ := by rfl
@[simp, grind =] theorem upperPositiveEquilibrium_two (fM fN : ℝ → ℝ) (sM sN p q C₀ φ : ℝ) :
    upperPositiveEquilibrium fM fN sM sN p q C₀ φ 2 =
      (1 - φ) * sN * upperEggEquilibrium fM fN sM sN p q C₀ φ := by rfl

/-- Boundary equilibrium `(x̃_N / s_N, 0, x̃_N)` at strategy `φ = 0`. -/
noncomputable def nonMigrantBoundaryEquilibrium (fN : ℝ → ℝ) (sN : ℝ) : Fin 3 → ℝ :=
  ![nonMigrantCarryingCapacity fN sN / sN, 0, nonMigrantCarryingCapacity fN sN]

theorem nonMigrantBoundaryEquilibrium_def (fN : ℝ → ℝ) (sN : ℝ) :
    nonMigrantBoundaryEquilibrium fN sN =
      ![nonMigrantCarryingCapacity fN sN / sN, 0, nonMigrantCarryingCapacity fN sN] := by rfl

@[simp, grind =] theorem nonMigrantBoundaryEquilibrium_zero (fN : ℝ → ℝ) (sN : ℝ) :
    nonMigrantBoundaryEquilibrium fN sN 0 = nonMigrantCarryingCapacity fN sN / sN := by rfl
@[simp, grind =] theorem nonMigrantBoundaryEquilibrium_one (fN : ℝ → ℝ) (sN : ℝ) :
    nonMigrantBoundaryEquilibrium fN sN 1 = 0 := by rfl
@[simp, grind =] theorem nonMigrantBoundaryEquilibrium_two (fN : ℝ → ℝ) (sN : ℝ) :
    nonMigrantBoundaryEquilibrium fN sN 2 = nonMigrantCarryingCapacity fN sN := by rfl

/-- Stable carrying-capacity boundary equilibrium `(x̂_M / s_M, x̂_M, 0)` at strategy `φ = 1`. -/
noncomputable def migrantStableBoundaryEquilibrium (fM : ℝ → ℝ) (sM C₀ : ℝ) : Fin 3 → ℝ :=
  ![migrantCarryingCapacity fM sM C₀ / sM, migrantCarryingCapacity fM sM C₀, 0]

theorem migrantStableBoundaryEquilibrium_def (fM : ℝ → ℝ) (sM C₀ : ℝ) :
    migrantStableBoundaryEquilibrium fM sM C₀ =
      ![migrantCarryingCapacity fM sM C₀ / sM, migrantCarryingCapacity fM sM C₀, 0] := by rfl

@[simp, grind =] theorem migrantStableBoundaryEquilibrium_zero (fM : ℝ → ℝ) (sM C₀ : ℝ) :
    migrantStableBoundaryEquilibrium fM sM C₀ 0 = migrantCarryingCapacity fM sM C₀ / sM := by rfl
@[simp, grind =] theorem migrantStableBoundaryEquilibrium_one (fM : ℝ → ℝ) (sM C₀ : ℝ) :
    migrantStableBoundaryEquilibrium fM sM C₀ 1 = migrantCarryingCapacity fM sM C₀ := by rfl
@[simp, grind =] theorem migrantStableBoundaryEquilibrium_two (fM : ℝ → ℝ) (sM C₀ : ℝ) :
    migrantStableBoundaryEquilibrium fM sM C₀ 2 = 0 := by rfl

/-- Unstable Allee-threshold boundary equilibrium `(x̃_M / s_M, x̃_M, 0)` at strategy `φ = 1`. -/
noncomputable def migrantThresholdBoundaryEquilibrium (fM : ℝ → ℝ) (sM C₀ : ℝ) : Fin 3 → ℝ :=
  ![migrantAlleeThreshold fM sM C₀ / sM, migrantAlleeThreshold fM sM C₀, 0]

theorem migrantThresholdBoundaryEquilibrium_def (fM : ℝ → ℝ) (sM C₀ : ℝ) :
    migrantThresholdBoundaryEquilibrium fM sM C₀ =
      ![migrantAlleeThreshold fM sM C₀ / sM, migrantAlleeThreshold fM sM C₀, 0] := by rfl

@[simp, grind =] theorem migrantThresholdBoundaryEquilibrium_zero (fM : ℝ → ℝ) (sM C₀ : ℝ) :
    migrantThresholdBoundaryEquilibrium fM sM C₀ 0 = migrantAlleeThreshold fM sM C₀ / sM := by rfl
@[simp, grind =] theorem migrantThresholdBoundaryEquilibrium_one (fM : ℝ → ℝ) (sM C₀ : ℝ) :
    migrantThresholdBoundaryEquilibrium fM sM C₀ 1 = migrantAlleeThreshold fM sM C₀ := by rfl
@[simp, grind =] theorem migrantThresholdBoundaryEquilibrium_two (fM : ℝ → ℝ) (sM C₀ : ℝ) :
    migrantThresholdBoundaryEquilibrium fM sM C₀ 2 = 0 := by rfl

/-- Bijection between positive fixed points of `popStep` and positive roots of `Q_φ(x₀) = 1`. -/
theorem popStep_eq_self_iff_qPhi_eq_one {fM fN : ℝ → ℝ} {sM sN p q φ : ℝ} {x : Fin 3 → ℝ}
    (hx0 : 0 < x 0) :
    popStep fM fN sM sN p q φ x = x ↔
      qPhi fM fN sM sN p q φ (x 0) = 1 ∧
        x 1 = φ * sM * x 0 ∧ x 2 = (1 - φ) * sN * x 0 := by
  constructor
  · intro hfix
    have hx1 : x 1 = φ * sM * x 0 := by simpa using (congrFun hfix 1).symm
    have hx2 : x 2 = (1 - φ) * sN * x 0 := by simpa using (congrFun hfix 2).symm
    have h0 := congrFun hfix 0
    simp only [popStep_zero_apply] at h0
    have hzm : competingMigrant p x = d1 sM sN p φ * x 0 := by
      rw [competingMigrant_apply, d1_apply, hx1, hx2]; ring
    have hzn : competingNonMigrant q x = d2 sM sN q φ * x 0 := by
      rw [competingNonMigrant_apply, d2_apply, hx1, hx2]; ring
    rw [hzm, hzn, hx1, hx2] at h0
    have hq_mul : qPhi fM fN sM sN p q φ (x 0) * x 0 = 1 * x 0 := by rw [qPhi_apply]; linarith
    exact ⟨mul_right_cancel₀ hx0.ne' hq_mul, hx1, hx2⟩
  · rintro ⟨hq1, hx1, hx2⟩
    have hzm : competingMigrant p x = d1 sM sN p φ * x 0 := by
      rw [competingMigrant_apply, d1_apply, hx1, hx2]; ring
    have hzn : competingNonMigrant q x = d2 sM sN q φ * x 0 := by
      rw [competingNonMigrant_apply, d2_apply, hx1, hx2]; ring
    ext i; fin_cases i
    · change popStep fM fN sM sN p q φ x 0 = x 0
      rw [popStep_zero_apply, hzm, hzn, hx1, hx2]
      calc fM (d1 sM sN p φ * x 0) * (φ * sM * x 0) +
            fN (d2 sM sN q φ * x 0) * ((1 - φ) * sN * x 0)
          = qPhi fM fN sM sN p q φ (x 0) * x 0 := by rw [qPhi_apply]; ring
        _ = x 0 := by rw [hq1, one_mul]
    · change popStep fM fN sM sN p q φ x 1 = x 1; rw [popStep_one_apply, hx1]
    · change popStep fM fN sM sN p q φ x 2 = x 2; rw [popStep_two_apply, hx2]

/-- Every positive fixed point `x ∈ posCone` of `popStep` satisfies `R₀(x, φ) = 1`. -/
theorem r0_eq_one_of_popStep_eq_self {fM fN : ℝ → ℝ} {sM sN p q φ : ℝ} {x : Fin 3 → ℝ}
    (hx : x ∈ posCone) (hfix : popStep fM fN sM sN p q φ x = x) :
    r0 fM fN sM sN p q x φ = 1 := by
  obtain ⟨hq1, hx1, hx2⟩ := (popStep_eq_self_iff_qPhi_eq_one (hx 0)).mp hfix
  have hzm : competingMigrant p x = d1 sM sN p φ * x 0 := by
    rw [competingMigrant_apply, d1_apply, hx1, hx2]; ring
  have hzn : competingNonMigrant q x = d2 sM sN q φ * x 0 := by
    rw [competingNonMigrant_apply, d2_apply, hx1, hx2]; ring
  rw [r0_apply, hzm, hzn]; simpa [qPhi_apply, mul_assoc] using hq1

theorem upperPositiveEquilibrium_mem_posCone {fM fN : ℝ → ℝ} {sM sN p q C₀ φ : ℝ}
    (hH1 : IsMigrantAlleeFertility fM sM C₀) (hH2 : IsDecreasingFertility fN sN)
    (hH3 : IsSubthresholdUniqueness fM fN sM sN p q C₀) (hφ : φ ∈ Set.Ioo 0 1) :
    upperPositiveEquilibrium fM fN sM sN p q C₀ φ ∈ posCone := by
  rw [mem_posCone_iff]
  have hx0 := upperEggEquilibrium_pos hH1 hH2 hH3 hφ
  intro i; fin_cases i
  · change 0 < upperPositiveEquilibrium fM fN sM sN p q C₀ φ 0
    rw [upperPositiveEquilibrium_zero]; exact hx0
  · change 0 < upperPositiveEquilibrium fM fN sM sN p q C₀ φ 1
    rw [upperPositiveEquilibrium_one]; exact mul_pos (mul_pos hφ.1 hH1.sM_pos) hx0
  · change 0 < upperPositiveEquilibrium fM fN sM sN p q C₀ φ 2
    rw [upperPositiveEquilibrium_two]; exact mul_pos (mul_pos (sub_pos.mpr hφ.2) hH2.sN_pos) hx0

theorem popStep_upperPositiveEquilibrium {fM fN : ℝ → ℝ} {sM sN p q C₀ φ : ℝ}
    (hH1 : IsMigrantAlleeFertility fM sM C₀) (hH2 : IsDecreasingFertility fN sN)
    (hH3 : IsSubthresholdUniqueness fM fN sM sN p q C₀) (hφ : φ ∈ Set.Ioo 0 1) :
    popStep fM fN sM sN p q φ (upperPositiveEquilibrium fM fN sM sN p q C₀ φ) =
      upperPositiveEquilibrium fM fN sM sN p q C₀ φ := by
  have hx0 : 0 < upperPositiveEquilibrium fM fN sM sN p q C₀ φ 0 := by
    rw [upperPositiveEquilibrium_zero]; exact upperEggEquilibrium_pos hH1 hH2 hH3 hφ
  exact (popStep_eq_self_iff_qPhi_eq_one hx0).mpr
    (by simp [qPhi_upperEggEquilibrium hH1 hH2 hH3 hφ])

theorem r0_upperPositiveEquilibrium {fM fN : ℝ → ℝ} {sM sN p q C₀ φ : ℝ}
    (hH1 : IsMigrantAlleeFertility fM sM C₀) (hH2 : IsDecreasingFertility fN sN)
    (hH3 : IsSubthresholdUniqueness fM fN sM sN p q C₀) (hφ : φ ∈ Set.Ioo 0 1) :
    r0 fM fN sM sN p q (upperPositiveEquilibrium fM fN sM sN p q C₀ φ) φ = 1 :=
  r0_eq_one_of_popStep_eq_self (upperPositiveEquilibrium_mem_posCone hH1 hH2 hH3 hφ)
    (popStep_upperPositiveEquilibrium hH1 hH2 hH3 hφ)

theorem popStep_nonMigrantBoundaryEquilibrium {fM fN : ℝ → ℝ} {sM sN p q : ℝ}
    (hH2 : IsDecreasingFertility fN sN) :
    popStep fM fN sM sN p q 0 (nonMigrantBoundaryEquilibrium fN sN) =
      nonMigrantBoundaryEquilibrium fN sN := by
  ext i; fin_cases i
  · change popStep fM fN sM sN p q 0 (nonMigrantBoundaryEquilibrium fN sN) 0 =
      nonMigrantBoundaryEquilibrium fN sN 0
    have hzn : competingNonMigrant q (nonMigrantBoundaryEquilibrium fN sN) =
        nonMigrantCarryingCapacity fN sN := by simp [competingNonMigrant_apply]
    rw [popStep_zero_apply, nonMigrantBoundaryEquilibrium_one, mul_zero, zero_add,
      nonMigrantBoundaryEquilibrium_two, nonMigrantBoundaryEquilibrium_zero, hzn,
      eq_div_iff hH2.sN_pos.ne']
    linear_combination nonMigrantCarryingCapacity fN sN * mul_fN_nonMigrantCarryingCapacity hH2
  · simp
  · simp [mul_div_cancel₀ _ hH2.sN_pos.ne']

theorem popStep_migrantStableBoundaryEquilibrium {fM fN : ℝ → ℝ} {sM sN p q C₀ : ℝ}
    (hH1 : IsMigrantAlleeFertility fM sM C₀) :
    popStep fM fN sM sN p q 1 (migrantStableBoundaryEquilibrium fM sM C₀) =
      migrantStableBoundaryEquilibrium fM sM C₀ := by
  ext i; fin_cases i
  · change popStep fM fN sM sN p q 1 (migrantStableBoundaryEquilibrium fM sM C₀) 0 =
      migrantStableBoundaryEquilibrium fM sM C₀ 0
    have hzm : competingMigrant p (migrantStableBoundaryEquilibrium fM sM C₀) =
        migrantCarryingCapacity fM sM C₀ := by simp [competingMigrant_apply]
    rw [popStep_zero_apply, migrantStableBoundaryEquilibrium_two, mul_zero, add_zero,
      migrantStableBoundaryEquilibrium_one, migrantStableBoundaryEquilibrium_zero, hzm,
      eq_div_iff hH1.sM_pos.ne']
    linear_combination migrantCarryingCapacity fM sM C₀ * mul_fM_migrantCarryingCapacity hH1
  · simp [mul_div_cancel₀ _ hH1.sM_pos.ne']
  · simp

theorem popStep_migrantThresholdBoundaryEquilibrium {fM fN : ℝ → ℝ} {sM sN p q C₀ : ℝ}
    (hH1 : IsMigrantAlleeFertility fM sM C₀) :
    popStep fM fN sM sN p q 1 (migrantThresholdBoundaryEquilibrium fM sM C₀) =
      migrantThresholdBoundaryEquilibrium fM sM C₀ := by
  ext i; fin_cases i
  · change popStep fM fN sM sN p q 1 (migrantThresholdBoundaryEquilibrium fM sM C₀) 0 =
      migrantThresholdBoundaryEquilibrium fM sM C₀ 0
    have hzm : competingMigrant p (migrantThresholdBoundaryEquilibrium fM sM C₀) =
        migrantAlleeThreshold fM sM C₀ := by simp [competingMigrant_apply]
    rw [popStep_zero_apply, migrantThresholdBoundaryEquilibrium_two, mul_zero, add_zero,
      migrantThresholdBoundaryEquilibrium_one, migrantThresholdBoundaryEquilibrium_zero, hzm,
      eq_div_iff hH1.sM_pos.ne']
    linear_combination migrantAlleeThreshold fM sM C₀ * mul_fM_migrantAlleeThreshold hH1
  · simp [mul_div_cancel₀ _ hH1.sM_pos.ne']
  · simp

end Papers.arxiv_2203_00321
