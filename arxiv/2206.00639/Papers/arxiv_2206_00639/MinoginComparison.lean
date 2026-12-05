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

public import Papers.arxiv_2206_00639.TwoFormEigenstructure

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Algebraic Fierz Systems, Relative 3+1 Formulation, and Minogin's 21 Equations

This module formalizes the algebraic Fierz systems of Crawford (`\label{Craw1}`–`\label{Craw4}`),
the Pauli bilinear identities, the relative 3+1 16-equation system
(`\label{alfake}`–`\label{betakjhje}`), and Minogin's 21-equation system (`\label{sec:5}`,
`\label{corrents-quadrats}`–`\label{vector-4}`) in both observer-covariant and explicit 3D
Euclidean (`Fin 3 → ℝ`) forms, establishing their mutual equivalences for regular 2-forms and all
bilinear parameters using standard Lean axioms.

## Main declarations

- `SatisfiesPauliIdentities`, `satisfiesPauliIdentities_def`,
  `SatisfiesCrawfordFierz`, `satisfiesCrawfordFierz_def`.
- `SatisfiesRelativeFierz16`, `satisfiesRelativeFierz16_def`,
  `satisfiesRelativeFierz16_iff_covariant`.
- `SatisfiesMinogin21`, `satisfiesMinogin21_def`,
  `SatisfiesMinoginEuclidean`, `satisfiesMinoginEuclidean_def`,
  `satisfiesMinoginEuclidean_iff_components`, `satisfiesMinoginEuclidean_component_count`,
  `satisfiesMinogin21_basis_zero_iff_euclidean`.
- `satisfiesMinogin21_iff_relative_and_invariants`,
  `satisfiesMinogin21_iff_regular_eigen_of_regular`,
  `satisfiesMinogin21_iff_covariant_of_regular`,
  `satisfiesCrawfordFierz_implies_minogin21`.

## Source correspondence

- `main.tex`:
  - Section 4: `\label{Craw1}`–`\label{Craw4}`, `\label{JK-productes}`.
  - Section 4.1.1: `\label{alfake}`–`\label{betakjhje}`.
  - Section 5: `\label{corrents-quadrats}`, `\label{escalar-1}`–`\label{escalar-4}`,
    `\label{vector-1}`–`\label{vector-4}`.

## Formalization Notes

See `README.md#formalization-notes` for repaired orientation-dependent signs under
`(-,+,+,+)` and `η_{0123} = -1`:
- `trMulHodgeStar S = -4 * α * β` in `\label{Craw4}`;
- `-β` in `\label{betakh}`;
- `-(b * g) = c · d` in `\label{S-invariant-1}` and `-b` in
  `\label{escalar-3}`–`\label{escalar-4}` and `\label{vector-3}`–`\label{vector-4}`.
-/

public section

namespace Papers.arxiv_2206_00639

open scoped Matrix
open LinearMap (BilinForm)
open exteriorPower

/-! ## Private Bilinear and 3+1 Helpers -/

private lemma minkowskiBilin_add_left (x y z : MinkowskiVec) :
    minkowskiBilin (x + y) z = minkowskiBilin x z + minkowskiBilin y z := by
  rw [map_add, LinearMap.add_apply]

private lemma minkowskiBilin_add_right (x y z : MinkowskiVec) :
    minkowskiBilin x (y + z) = minkowskiBilin x y + minkowskiBilin x z := by
  rw [map_add]

private lemma minkowskiBilin_sub_left (x y z : MinkowskiVec) :
    minkowskiBilin (x - y) z = minkowskiBilin x z - minkowskiBilin y z := by
  rw [map_sub, LinearMap.sub_apply]

private lemma minkowskiBilin_sub_right (x y z : MinkowskiVec) :
    minkowskiBilin x (y - z) = minkowskiBilin x y - minkowskiBilin x z := by
  rw [map_sub]

private lemma minkowskiBilin_smul_left (a : ℝ) (x y : MinkowskiVec) :
    minkowskiBilin (a • x) y = a * minkowskiBilin x y := by
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul]

private lemma minkowskiBilin_smul_right (a : ℝ) (x y : MinkowskiVec) :
    minkowskiBilin x (a • y) = a * minkowskiBilin x y := by
  rw [map_smul, smul_eq_mul]

private lemma observerTime_add_smul {u v : MinkowskiVec} (hu : IsTimelikeUnit u)
    (huv : minkowskiBilin u v = 0) (a : ℝ) :
    observerTime u (a • u + v) = a := by
  rw [observerTime_def, minkowskiBilin_add_left, minkowskiBilin_smul_left,
    (isTimelikeUnit_def u).mp hu, minkowskiBilin_comm v u, huv]
  ring

private lemma observerSpace_add_smul {u v : MinkowskiVec} (hu : IsTimelikeUnit u)
    (huv : minkowskiBilin u v = 0) (a : ℝ) :
    observerSpace u (a • u + v) = v := by
  rw [observerSpace_def, observerTime_add_smul hu huv a]
  abel

private lemma threeOne_split_eq_iff {u v₁ v₂ : MinkowskiVec} (hu : IsTimelikeUnit u)
    (hv₁ : minkowskiBilin u v₁ = 0) (hv₂ : minkowskiBilin u v₂ = 0) (a₁ a₂ : ℝ) :
    a₁ • u + v₁ = a₂ • u + v₂ ↔ a₁ = a₂ ∧ v₁ = v₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨ha, hv⟩ ↦ by rw [ha, hv]⟩
  have ht : observerTime u (a₁ • u + v₁) = observerTime u (a₂ • u + v₂) := congrArg _ h
  rw [observerTime_add_smul hu hv₁, observerTime_add_smul hu hv₂] at ht
  have hs : observerSpace u (a₁ • u + v₁) = observerSpace u (a₂ • u + v₂) := congrArg _ h
  rw [observerSpace_add_smul hu hv₁, observerSpace_add_smul hu hv₂] at hs
  exact ⟨ht, hs⟩

private lemma interiorProd_eq_smul_other_iff_threeOne {u : MinkowskiVec} (hu : IsTimelikeUnit u)
    (S : ⋀[ℝ]^2 MinkowskiVec) (x y : MinkowskiVec) (c : ℝ) :
    interiorProd x S = c • y ↔
      (-c) * observerTime u y = minkowskiBilin (observerSpace u x) (electricPart u S) ∧
        (-c) • observerSpace u y =
          observerTime u x • electricPart u S +
            observerCross u (observerSpace u x) (magneticPart u S) := by
  have hlhs : interiorProd x S =
      (-minkowskiBilin (observerSpace u x) (electricPart u S)) • u +
        (-(observerTime u x • electricPart u S) -
          observerCross u (observerSpace u x) (magneticPart u S)) := by
    rw [interiorProd_threeOne hu S x]; module
  have hrhs : c • y = (c * observerTime u y) • u + c • observerSpace u y := by
    nth_rw 1 [eq_observerTime_smul_add_observerSpace u y]; module
  have h1 : minkowskiBilin u
      (-(observerTime u x • electricPart u S) -
        observerCross u (observerSpace u x) (magneticPart u S)) = 0 := by
    rw [minkowskiBilin_sub_right, map_neg, minkowskiBilin_smul_right, minkowskiBilin_electricPart,
      minkowskiBilin_observerCross_observer]
    ring
  have h2 : minkowskiBilin u (c • observerSpace u y) = 0 := by
    rw [minkowskiBilin_smul_right, minkowskiBilin_observerSpace hu, mul_zero]
  rw [hlhs, hrhs, threeOne_split_eq_iff hu h1 h2]
  constructor
  · rintro ⟨ht, hs⟩
    refine ⟨by linarith, ?_⟩
    calc (-c) • observerSpace u y = -(c • observerSpace u y) := by module
      _ = -(-(observerTime u x • electricPart u S) -
            observerCross u (observerSpace u x) (magneticPart u S)) := by rw [← hs]
      _ = observerTime u x • electricPart u S +
            observerCross u (observerSpace u x) (magneticPart u S) := by module
  · rintro ⟨ht, hs⟩
    refine ⟨by linarith, ?_⟩
    calc -(observerTime u x • electricPart u S) -
          observerCross u (observerSpace u x) (magneticPart u S)
        = -(observerTime u x • electricPart u S +
            observerCross u (observerSpace u x) (magneticPart u S)) := by module
      _ = -((-c) • observerSpace u y) := by rw [← hs]
      _ = c • observerSpace u y := by module

private lemma interiorProd_hodgeStarTwo_eq_smul_other_iff_threeOne {u : MinkowskiVec}
    (hu : IsTimelikeUnit u) (S : ⋀[ℝ]^2 MinkowskiVec) (x y : MinkowskiVec) (c : ℝ) :
    interiorProd x (hodgeStarTwo S) = c • y ↔
      (-c) * observerTime u y = minkowskiBilin (observerSpace u x) (magneticPart u S) ∧
        (-c) • observerSpace u y =
          observerTime u x • magneticPart u S -
            observerCross u (observerSpace u x) (electricPart u S) := by
  have h := interiorProd_eq_smul_other_iff_threeOne hu (hodgeStarTwo S) x y c
  rwa [electricPart_hodgeStarTwo, magneticPart_hodgeStarTwo, map_neg, ← sub_eq_add_neg] at h

private lemma minkowskiBilin_threeOne {u : MinkowskiVec} (hu : IsTimelikeUnit u)
    (x y : MinkowskiVec) :
    minkowskiBilin x y =
      -(observerTime u x * observerTime u y) +
        minkowskiBilin (observerSpace u x) (observerSpace u y) := by
  conv_lhs =>
    rw [eq_observerTime_smul_add_observerSpace u x, eq_observerTime_smul_add_observerSpace u y]
  simp only [minkowskiBilin_add_left, minkowskiBilin_add_right, minkowskiBilin_smul_left,
    minkowskiBilin_smul_right, (isTimelikeUnit_def u).mp hu, minkowskiBilin_observerSpace hu,
    minkowskiBilin_comm (observerSpace u x) u]
  ring

private lemma electricPart_basis_zero_fst (S : ⋀[ℝ]^2 MinkowskiVec) :
    (electricPart (minkowskiBasis 0) S).1 = 0 := by
  have h := minkowskiBilin_electricPart (u := minkowskiBasis 0) S
  simpa [minkowskiBasis_zero] using h

private lemma magneticPart_basis_zero_fst (S : ⋀[ℝ]^2 MinkowskiVec) :
    (magneticPart (minkowskiBasis 0) S).1 = 0 := by
  have h := minkowskiBilin_magneticPart (u := minkowskiBasis 0) S
  simpa [minkowskiBasis_zero] using h

private lemma neg_electricPart_basis_zero_eq (S : ⋀[ℝ]^2 MinkowskiVec) :
    -electricPart (minkowskiBasis 0) S =
      ((0 : ℝ), -(electricPart (minkowskiBasis 0) S).2) := by
  ext
  · simp [electricPart_basis_zero_fst]
  · simp

private lemma neg_magneticPart_basis_zero_eq (S : ⋀[ℝ]^2 MinkowskiVec) :
    -magneticPart (minkowskiBasis 0) S =
      ((0 : ℝ), -(magneticPart (minkowskiBasis 0) S).2) := by
  ext
  · simp [magneticPart_basis_zero_fst]
  · simp

private lemma minkowskiBilin_zero_fst (a b : Fin 3 → ℝ) :
    minkowskiBilin ((0 : ℝ), a) ((0 : ℝ), b) = a ⬝ᵥ b := by
  simp [minkowskiBilin_apply, dotProduct]

/-! ## 1. Predicates for Covariant Fierz Systems -/

/-- Pauli bilinear identities relating two spacetime currents `J, K` and parameters `α, β`. -/
def SatisfiesPauliIdentities (J K : MinkowskiVec) (α β : ℝ) : Prop :=
  -minkowskiBilin J J = α ^ 2 + β ^ 2 ∧
    minkowskiBilin K K = α ^ 2 + β ^ 2 ∧
    minkowskiBilin J K = 0

theorem satisfiesPauliIdentities_def (J K : MinkowskiVec) (α β : ℝ) :
    SatisfiesPauliIdentities J K α β ↔
      -minkowskiBilin J J = α ^ 2 + β ^ 2 ∧
        minkowskiBilin K K = α ^ 2 + β ^ 2 ∧
        minkowskiBilin J K = 0 := by rfl

/-- Overcomplete covariant Crawford Fierz system relating a 2-form `S`, currents `J, K`, and
scalar/pseudoscalar parameters `α, β`. -/
def SatisfiesCrawfordFierz (S : ⋀[ℝ]^2 MinkowskiVec) (J K : MinkowskiVec) (α β : ℝ) : Prop :=
  interiorProd J S = (-α) • K ∧
    interiorProd K S = (-α) • J ∧
    interiorProd J (hodgeStarTwo S) = β • K ∧
    interiorProd K (hodgeStarTwo S) = β • J ∧
    α • S - β • hodgeStarTwo S = wedgeOne J K ∧
    β • S + α • hodgeStarTwo S = hodgeStarTwo (wedgeOne J K) ∧
    trSq S = 2 * (α ^ 2 - β ^ 2) ∧
    trMulHodgeStar S = -4 * α * β

theorem satisfiesCrawfordFierz_def (S : ⋀[ℝ]^2 MinkowskiVec) (J K : MinkowskiVec) (α β : ℝ) :
    SatisfiesCrawfordFierz S J K α β ↔
      interiorProd J S = (-α) • K ∧
        interiorProd K S = (-α) • J ∧
        interiorProd J (hodgeStarTwo S) = β • K ∧
        interiorProd K (hodgeStarTwo S) = β • J ∧
        α • S - β • hodgeStarTwo S = wedgeOne J K ∧
        β • S + α • hodgeStarTwo S = hodgeStarTwo (wedgeOne J K) ∧
        trSq S = 2 * (α ^ 2 - β ^ 2) ∧
        trMulHodgeStar S = -4 * α * β := by rfl

/-! ## 2. Relative 16-Equation System -/

/-- Observer-relative 3+1 system of 16 scalar equations (4 scalar and 4 spatial 3-vector
relations) for `S`, `J`, `K`, and parameters `α, β` relative to `u`. -/
def SatisfiesRelativeFierz16 (u : MinkowskiVec) (S : ⋀[ℝ]^2 MinkowskiVec)
    (J K : MinkowskiVec) (α β : ℝ) : Prop :=
  α * observerTime u J = minkowskiBilin (observerSpace u K) (electricPart u S) ∧
    α * observerTime u K = minkowskiBilin (observerSpace u J) (electricPart u S) ∧
    (-β) * observerTime u J = minkowskiBilin (observerSpace u K) (magneticPart u S) ∧
    (-β) * observerTime u K = minkowskiBilin (observerSpace u J) (magneticPart u S) ∧
    α • observerSpace u J =
      observerTime u K • electricPart u S +
        observerCross u (observerSpace u K) (magneticPart u S) ∧
    α • observerSpace u K =
      observerTime u J • electricPart u S +
        observerCross u (observerSpace u J) (magneticPart u S) ∧
    (-β) • observerSpace u J =
      observerTime u K • magneticPart u S -
        observerCross u (observerSpace u K) (electricPart u S) ∧
    (-β) • observerSpace u K =
      observerTime u J • magneticPart u S -
        observerCross u (observerSpace u J) (electricPart u S)

theorem satisfiesRelativeFierz16_def (u : MinkowskiVec) (S : ⋀[ℝ]^2 MinkowskiVec)
    (J K : MinkowskiVec) (α β : ℝ) :
    SatisfiesRelativeFierz16 u S J K α β ↔
      α * observerTime u J = minkowskiBilin (observerSpace u K) (electricPart u S) ∧
        α * observerTime u K = minkowskiBilin (observerSpace u J) (electricPart u S) ∧
        (-β) * observerTime u J = minkowskiBilin (observerSpace u K) (magneticPart u S) ∧
        (-β) * observerTime u K = minkowskiBilin (observerSpace u J) (magneticPart u S) ∧
        α • observerSpace u J =
          observerTime u K • electricPart u S +
            observerCross u (observerSpace u K) (magneticPart u S) ∧
        α • observerSpace u K =
          observerTime u J • electricPart u S +
            observerCross u (observerSpace u J) (magneticPart u S) ∧
        (-β) • observerSpace u J =
          observerTime u K • magneticPart u S -
            observerCross u (observerSpace u K) (electricPart u S) ∧
        (-β) • observerSpace u K =
          observerTime u J • magneticPart u S -
            observerCross u (observerSpace u J) (electricPart u S) := by rfl

theorem satisfiesRelativeFierz16_iff_covariant {u : MinkowskiVec} (hu : IsTimelikeUnit u)
    (S : ⋀[ℝ]^2 MinkowskiVec) (J K : MinkowskiVec) (α β : ℝ) :
    SatisfiesRelativeFierz16 u S J K α β ↔
      interiorProd J S = (-α) • K ∧
        interiorProd K S = (-α) • J ∧
        interiorProd J (hodgeStarTwo S) = β • K ∧
        interiorProd K (hodgeStarTwo S) = β • J := by
  have h1 := interiorProd_eq_smul_other_iff_threeOne hu S J K (-α)
  have h2 := interiorProd_eq_smul_other_iff_threeOne hu S K J (-α)
  have h3 := interiorProd_hodgeStarTwo_eq_smul_other_iff_threeOne hu S J K β
  have h4 := interiorProd_hodgeStarTwo_eq_smul_other_iff_threeOne hu S K J β
  rw [neg_neg] at h1 h2
  rw [satisfiesRelativeFierz16_def, h1, h2, h3, h4]
  tauto

/-! ## 3. Minogin's 21 Equations (Observer-Covariant and 3D Euclidean Forms) -/

/-- Observer-covariant 21-equation system of Minogin relative to a unit timelike observer `u`,
expressed via `j_0 = -j^0`, `f_0 = -f^0`, `d = -e`, `c = -h`, `g = α`, and `b = β`. -/
def SatisfiesMinogin21 (u : MinkowskiVec) (S : ⋀[ℝ]^2 MinkowskiVec)
    (J K : MinkowskiVec) (α β : ℝ) : Prop :=
  (-observerTime u J) ^ 2 - minkowskiBilin (observerSpace u J) (observerSpace u J) =
      β ^ 2 + α ^ 2 ∧
    β ^ 2 + α ^ 2 =
      -((-observerTime u K) ^ 2) + minkowskiBilin (observerSpace u K) (observerSpace u K) ∧
    (-observerTime u J) * (-observerTime u K) =
      minkowskiBilin (observerSpace u J) (observerSpace u K) ∧
    -(β * α) = minkowskiBilin (-magneticPart u S) (-electricPart u S) ∧
    β ^ 2 - α ^ 2 =
      minkowskiBilin (-magneticPart u S) (-magneticPart u S) -
        minkowskiBilin (-electricPart u S) (-electricPart u S) ∧
    α * observerTime u J =
      -minkowskiBilin (observerSpace u K) (-electricPart u S) ∧
    α * observerTime u K =
      -minkowskiBilin (observerSpace u J) (-electricPart u S) ∧
    (-β) * observerTime u J =
      -minkowskiBilin (observerSpace u K) (-magneticPart u S) ∧
    (-β) * observerTime u K =
      -minkowskiBilin (observerSpace u J) (-magneticPart u S) ∧
    α • observerSpace u J =
      -(observerTime u K • (-electricPart u S)) -
        observerCross u (observerSpace u K) (-magneticPart u S) ∧
    α • observerSpace u K =
      -(observerTime u J • (-electricPart u S)) -
        observerCross u (observerSpace u J) (-magneticPart u S) ∧
    (-β) • observerSpace u J =
      -(observerTime u K • (-magneticPart u S)) +
        observerCross u (observerSpace u K) (-electricPart u S) ∧
    (-β) • observerSpace u K =
      -(observerTime u J • (-magneticPart u S)) +
        observerCross u (observerSpace u J) (-electricPart u S)

theorem satisfiesMinogin21_def (u : MinkowskiVec) (S : ⋀[ℝ]^2 MinkowskiVec)
    (J K : MinkowskiVec) (α β : ℝ) :
    SatisfiesMinogin21 u S J K α β ↔
      (-observerTime u J) ^ 2 - minkowskiBilin (observerSpace u J) (observerSpace u J) =
          β ^ 2 + α ^ 2 ∧
        β ^ 2 + α ^ 2 =
          -((-observerTime u K) ^ 2) + minkowskiBilin (observerSpace u K) (observerSpace u K) ∧
        (-observerTime u J) * (-observerTime u K) =
          minkowskiBilin (observerSpace u J) (observerSpace u K) ∧
        -(β * α) = minkowskiBilin (-magneticPart u S) (-electricPart u S) ∧
        β ^ 2 - α ^ 2 =
          minkowskiBilin (-magneticPart u S) (-magneticPart u S) -
            minkowskiBilin (-electricPart u S) (-electricPart u S) ∧
        α * observerTime u J =
          -minkowskiBilin (observerSpace u K) (-electricPart u S) ∧
        α * observerTime u K =
          -minkowskiBilin (observerSpace u J) (-electricPart u S) ∧
        (-β) * observerTime u J =
          -minkowskiBilin (observerSpace u K) (-magneticPart u S) ∧
        (-β) * observerTime u K =
          -minkowskiBilin (observerSpace u J) (-magneticPart u S) ∧
        α • observerSpace u J =
          -(observerTime u K • (-electricPart u S)) -
            observerCross u (observerSpace u K) (-magneticPart u S) ∧
        α • observerSpace u K =
          -(observerTime u J • (-electricPart u S)) -
            observerCross u (observerSpace u J) (-magneticPart u S) ∧
        (-β) • observerSpace u J =
          -(observerTime u K • (-magneticPart u S)) +
            observerCross u (observerSpace u K) (-electricPart u S) ∧
        (-β) • observerSpace u K =
          -(observerTime u J • (-magneticPart u S)) +
            observerCross u (observerSpace u J) (-electricPart u S) := by rfl

/-- Explicit 3D Euclidean (`Fin 3 → ℝ`) formulation of Minogin's 21 algebraic relations using
`dotProduct` (`⬝ᵥ`) and `crossProduct` (`⨯₃`), with `j_0 = -j0` and `f_0 = -f0`. -/
def SatisfiesMinoginEuclidean (j0 f0 b g : ℝ) (jv fv c d : Fin 3 → ℝ) : Prop :=
  (-j0) ^ 2 - jv ⬝ᵥ jv = b ^ 2 + g ^ 2 ∧
    b ^ 2 + g ^ 2 = -((-f0) ^ 2) + fv ⬝ᵥ fv ∧
    (-j0) * (-f0) = jv ⬝ᵥ fv ∧
    -(b * g) = c ⬝ᵥ d ∧
    b ^ 2 - g ^ 2 = c ⬝ᵥ c - d ⬝ᵥ d ∧
    g * j0 = -(fv ⬝ᵥ d) ∧
    g * f0 = -(jv ⬝ᵥ d) ∧
    (-b) * j0 = -(fv ⬝ᵥ c) ∧
    (-b) * f0 = -(jv ⬝ᵥ c) ∧
    g • jv = -(f0 • d) - fv ⨯₃ c ∧
    g • fv = -(j0 • d) - jv ⨯₃ c ∧
    (-b) • jv = -(f0 • c) + fv ⨯₃ d ∧
    (-b) • fv = -(j0 • c) + jv ⨯₃ d

theorem satisfiesMinoginEuclidean_def (j0 f0 b g : ℝ) (jv fv c d : Fin 3 → ℝ) :
    SatisfiesMinoginEuclidean j0 f0 b g jv fv c d ↔
      (-j0) ^ 2 - jv ⬝ᵥ jv = b ^ 2 + g ^ 2 ∧
        b ^ 2 + g ^ 2 = -((-f0) ^ 2) + fv ⬝ᵥ fv ∧
        (-j0) * (-f0) = jv ⬝ᵥ fv ∧
        -(b * g) = c ⬝ᵥ d ∧
        b ^ 2 - g ^ 2 = c ⬝ᵥ c - d ⬝ᵥ d ∧
        g * j0 = -(fv ⬝ᵥ d) ∧
        g * f0 = -(jv ⬝ᵥ d) ∧
        (-b) * j0 = -(fv ⬝ᵥ c) ∧
        (-b) * f0 = -(jv ⬝ᵥ c) ∧
        g • jv = -(f0 • d) - fv ⨯₃ c ∧
        g • fv = -(j0 • d) - jv ⨯₃ c ∧
        (-b) • jv = -(f0 • c) + fv ⨯₃ d ∧
        (-b) • fv = -(j0 • c) + jv ⨯₃ d := by rfl

theorem satisfiesMinoginEuclidean_iff_components (j0 f0 b g : ℝ) (jv fv c d : Fin 3 → ℝ) :
    SatisfiesMinoginEuclidean j0 f0 b g jv fv c d ↔
      ((-j0) ^ 2 - jv ⬝ᵥ jv = b ^ 2 + g ^ 2 ∧
        b ^ 2 + g ^ 2 = -((-f0) ^ 2) + fv ⬝ᵥ fv ∧
        (-j0) * (-f0) = jv ⬝ᵥ fv) ∧
      (-(b * g) = c ⬝ᵥ d ∧ b ^ 2 - g ^ 2 = c ⬝ᵥ c - d ⬝ᵥ d) ∧
      (g * j0 = -(fv ⬝ᵥ d) ∧ g * f0 = -(jv ⬝ᵥ d) ∧
        (-b) * j0 = -(fv ⬝ᵥ c) ∧ (-b) * f0 = -(jv ⬝ᵥ c)) ∧
      ((∀ i : Fin 3, g * jv i = -(f0 * d i) - (fv ⨯₃ c) i) ∧
        (∀ i : Fin 3, g * fv i = -(j0 * d i) - (jv ⨯₃ c) i) ∧
        (∀ i : Fin 3, (-b) * jv i = -(f0 * c i) + (fv ⨯₃ d) i) ∧
        (∀ i : Fin 3, (-b) * fv i = -(j0 * c i) + (jv ⨯₃ d) i)) := by
  rw [satisfiesMinoginEuclidean_def]
  simp only [funext_iff, Pi.smul_apply, Pi.neg_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul]
  tauto

theorem satisfiesMinoginEuclidean_component_count (j0 f0 b g : ℝ) (jv fv c d : Fin 3 → ℝ) :
    (SatisfiesMinoginEuclidean j0 f0 b g jv fv c d ↔
      ((-j0) ^ 2 - jv ⬝ᵥ jv = b ^ 2 + g ^ 2 ∧
        b ^ 2 + g ^ 2 = -((-f0) ^ 2) + fv ⬝ᵥ fv ∧
        (-j0) * (-f0) = jv ⬝ᵥ fv) ∧
      (-(b * g) = c ⬝ᵥ d ∧ b ^ 2 - g ^ 2 = c ⬝ᵥ c - d ⬝ᵥ d) ∧
      (g * j0 = -(fv ⬝ᵥ d) ∧ g * f0 = -(jv ⬝ᵥ d) ∧
        (-b) * j0 = -(fv ⬝ᵥ c) ∧ (-b) * f0 = -(jv ⬝ᵥ c)) ∧
      (∀ p : Fin 4 × Fin 3,
        match p.1 with
        | 0 => g * jv p.2 = -(f0 * d p.2) - (fv ⨯₃ c) p.2
        | 1 => g * fv p.2 = -(j0 * d p.2) - (jv ⨯₃ c) p.2
        | 2 => (-b) * jv p.2 = -(f0 * c p.2) + (fv ⨯₃ d) p.2
        | 3 => (-b) * fv p.2 = -(j0 * c p.2) + (jv ⨯₃ d) p.2)) ∧
      3 + 2 + 4 + Fintype.card (Fin 4 × Fin 3) = 21 := by
  refine ⟨?_, by simp⟩
  rw [satisfiesMinoginEuclidean_iff_components]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨hv1, hv2, hv3, hv4⟩ ⟨a, i⟩
    fin_cases a
    · exact hv1 i
    · exact hv2 i
    · exact hv3 i
    · exact hv4 i
  · intro hv
    exact ⟨fun i ↦ hv (0, i), fun i ↦ hv (1, i), fun i ↦ hv (2, i), fun i ↦ hv (3, i)⟩

theorem satisfiesMinogin21_basis_zero_iff_euclidean (S : ⋀[ℝ]^2 MinkowskiVec)
    (J K : MinkowskiVec) (α β : ℝ) :
    SatisfiesMinogin21 (minkowskiBasis 0) S J K α β ↔
      SatisfiesMinoginEuclidean J.1 K.1 β α J.2 K.2
        (-(magneticPart (minkowskiBasis 0) S).2)
        (-(electricPart (minkowskiBasis 0) S).2) := by
  rw [satisfiesMinogin21_def, satisfiesMinoginEuclidean_def]
  rw [observerTime_basis_zero J, observerTime_basis_zero K,
    observerSpace_basis_zero J, observerSpace_basis_zero K,
    neg_electricPart_basis_zero_eq S, neg_magneticPart_basis_zero_eq S,
    minkowskiBilin_zero_fst, minkowskiBilin_zero_fst, minkowskiBilin_zero_fst,
    minkowskiBilin_zero_fst, minkowskiBilin_zero_fst, minkowskiBilin_zero_fst,
    minkowskiBilin_zero_fst, minkowskiBilin_zero_fst, minkowskiBilin_zero_fst,
    minkowskiBilin_zero_fst,
    observerCross_basis_zero, observerCross_basis_zero,
    observerCross_basis_zero, observerCross_basis_zero]
  simp only [Prod.smul_mk, Prod.neg_mk, Prod.mk_sub_mk, Prod.mk_add_mk, Prod.mk.injEq,
    smul_zero, neg_zero, sub_zero, add_zero, true_and]

/-! ## 4. Equivalence Theorems -/

theorem satisfiesMinogin21_iff_relative_and_invariants {u : MinkowskiVec} (hu : IsTimelikeUnit u)
    (S : ⋀[ℝ]^2 MinkowskiVec) (J K : MinkowskiVec) (α β : ℝ) :
    SatisfiesMinogin21 u S J K α β ↔
      SatisfiesPauliIdentities J K α β ∧
        (invariantA S = α ^ 2 - β ^ 2 ∧ invariantB S = -2 * α * β) ∧
        SatisfiesRelativeFierz16 u S J K α β := by
  rw [satisfiesMinogin21_def, satisfiesPauliIdentities_def, satisfiesRelativeFierz16_def,
    invariantA_eq_electric_sub_magnetic hu S, invariantB_eq_two_dot_electric_magnetic hu S,
    minkowskiBilin_threeOne hu J J, minkowskiBilin_threeOne hu K K,
    minkowskiBilin_threeOne hu J K]
  simp only [map_neg, LinearMap.neg_apply, neg_neg, smul_neg, sub_neg_eq_add,
    minkowskiBilin_comm (magneticPart u S) (electricPart u S), ← sub_eq_add_neg]
  have hc1 : ((-observerTime u J) ^ 2 - minkowskiBilin (observerSpace u J) (observerSpace u J) =
      β ^ 2 + α ^ 2) ↔
      (-(-(observerTime u J * observerTime u J) +
        minkowskiBilin (observerSpace u J) (observerSpace u J)) = α ^ 2 + β ^ 2) := by
    constructor <;> intro h <;> linarith
  have hc2 : (β ^ 2 + α ^ 2 = -((-observerTime u K) ^ 2) +
      minkowskiBilin (observerSpace u K) (observerSpace u K)) ↔
      (-(observerTime u K * observerTime u K) +
        minkowskiBilin (observerSpace u K) (observerSpace u K) = α ^ 2 + β ^ 2) := by
    constructor <;> intro h <;> linarith
  have hc3 : ((-observerTime u J) * (-observerTime u K) =
      minkowskiBilin (observerSpace u J) (observerSpace u K)) ↔
      (-(observerTime u J * observerTime u K) +
        minkowskiBilin (observerSpace u J) (observerSpace u K) = 0) := by
    constructor <;> intro h <;> linarith
  have hB : (-(β * α) = minkowskiBilin (electricPart u S) (magneticPart u S)) ↔
      (2 * minkowskiBilin (electricPart u S) (magneticPart u S) = -2 * α * β) := by
    constructor <;> intro h <;> linarith
  have hA : (β ^ 2 - α ^ 2 = minkowskiBilin (magneticPart u S) (magneticPart u S) -
      minkowskiBilin (electricPart u S) (electricPart u S)) ↔
      (minkowskiBilin (electricPart u S) (electricPart u S) -
        minkowskiBilin (magneticPart u S) (magneticPart u S) = α ^ 2 - β ^ 2) := by
    constructor <;> intro h <;> linarith
  rw [hc1, hc2, hc3, hB, hA]
  tauto

private lemma pauliIdentities_iff_null_pair (J K : MinkowskiVec) {α β : ℝ}
    (hab : α ^ 2 + β ^ 2 ≠ 0) :
    let c := 1 / √(2 * (α ^ 2 + β ^ 2))
    let l := c • (J + K)
    let n := c • (J - K)
    SatisfiesPauliIdentities J K α β ↔
      minkowskiBilin l l = 0 ∧ minkowskiBilin n n = 0 ∧ minkowskiBilin l n = -1 := by
  dsimp only
  set r : ℝ := α ^ 2 + β ^ 2
  have hr_pos : 0 < r := lt_of_le_of_ne (add_nonneg (sq_nonneg α) (sq_nonneg β)) hab.symm
  have h2r_pos : 0 < 2 * r := by linarith
  set c : ℝ := 1 / √(2 * r)
  have hc_sq : c * c = (2 * r)⁻¹ := by
    dsimp only [c]
    rw [one_div, ← mul_inv, Real.mul_self_sqrt h2r_pos.le]
  have hll_eq : minkowskiBilin (c • (J + K)) (c • (J + K)) =
      (c * c) * (minkowskiBilin J J + 2 * minkowskiBilin J K + minkowskiBilin K K) := by
    simp only [minkowskiBilin_smul_left, minkowskiBilin_smul_right, minkowskiBilin_add_left,
      minkowskiBilin_add_right, minkowskiBilin_comm K J]
    ring
  have hnn_eq : minkowskiBilin (c • (J - K)) (c • (J - K)) =
      (c * c) * (minkowskiBilin J J - 2 * minkowskiBilin J K + minkowskiBilin K K) := by
    simp only [minkowskiBilin_smul_left, minkowskiBilin_smul_right, minkowskiBilin_sub_left,
      minkowskiBilin_sub_right, minkowskiBilin_comm K J]
    ring
  have hln_eq : minkowskiBilin (c • (J + K)) (c • (J - K)) =
      (c * c) * (minkowskiBilin J J - minkowskiBilin K K) := by
    simp only [minkowskiBilin_smul_left, minkowskiBilin_smul_right, minkowskiBilin_add_left,
      minkowskiBilin_sub_right, minkowskiBilin_comm K J]
    ring
  have hcc_ne : c * c ≠ 0 := by
    rw [hc_sq]
    exact inv_ne_zero h2r_pos.ne'
  rw [satisfiesPauliIdentities_def, hll_eq, hnn_eq, hln_eq, hc_sq]
  constructor
  · rintro ⟨hJJ, hKK, hJK⟩
    have h1 : minkowskiBilin J J = -r := by linarith
    rw [h1, hKK, hJK]
    refine ⟨by ring, by ring, ?_⟩
    rw [show -r - r = -(2 * r) by ring, mul_neg, inv_mul_cancel₀ h2r_pos.ne']
  · rintro ⟨hll, hnn, hln⟩
    have hll' : (c * c) * (minkowskiBilin J J + 2 * minkowskiBilin J K + minkowskiBilin K K) =
        0 := by
      rw [hc_sq]; exact hll
    have hnn' : (c * c) * (minkowskiBilin J J - 2 * minkowskiBilin J K + minkowskiBilin K K) =
        0 := by
      rw [hc_sq]; exact hnn
    have h1 : minkowskiBilin J J + 2 * minkowskiBilin J K + minkowskiBilin K K = 0 :=
      (mul_eq_zero.mp hll').resolve_left hcc_ne
    have h2 : minkowskiBilin J J - 2 * minkowskiBilin J K + minkowskiBilin K K = 0 :=
      (mul_eq_zero.mp hnn').resolve_left hcc_ne
    have h3 : minkowskiBilin J J - minkowskiBilin K K = -(2 * r) := by
      have hln' : (2 * r)⁻¹ * (minkowskiBilin J J - minkowskiBilin K K) = -1 := hln
      calc minkowskiBilin J J - minkowskiBilin K K
          = (2 * r) * ((2 * r)⁻¹ * (minkowskiBilin J J - minkowskiBilin K K)) := by
            rw [← mul_assoc, mul_inv_cancel₀ h2r_pos.ne', one_mul]
        _ = (2 * r) * (-1) := by rw [hln']
        _ = -(2 * r) := by ring
    refine ⟨by linarith, by linarith, by linarith⟩

private lemma covariant_interiorProd_iff_null_eigen (S : ⋀[ℝ]^2 MinkowskiVec)
    (J K : MinkowskiVec) {α β : ℝ} (hab : α ^ 2 + β ^ 2 ≠ 0) :
    let c := 1 / √(2 * (α ^ 2 + β ^ 2))
    let l := c • (J + K)
    let n := c • (J - K)
    (interiorProd J S = (-α) • K ∧
      interiorProd K S = (-α) • J ∧
      interiorProd J (hodgeStarTwo S) = β • K ∧
      interiorProd K (hodgeStarTwo S) = β • J) ↔
      (interiorProd l S = (-α) • l ∧
        interiorProd n S = α • n ∧
        interiorProd l (hodgeStarTwo S) = β • l ∧
        interiorProd n (hodgeStarTwo S) = (-β) • n) := by
  dsimp only
  have h2r_pos : 0 < 2 * (α ^ 2 + β ^ 2) := by
    have hr := lt_of_le_of_ne (add_nonneg (sq_nonneg α) (sq_nonneg β)) hab.symm
    linarith
  set c : ℝ := 1 / √(2 * (α ^ 2 + β ^ 2))
  have hc_ne : c ≠ 0 := by
    dsimp only [c]
    exact one_div_ne_zero (Real.sqrt_pos.mpr h2r_pos).ne'
  have h2c_ne : 2 * c ≠ 0 := mul_ne_zero (by norm_num) hc_ne
  have hJ : J = (2 * c)⁻¹ • (c • (J + K) + c • (J - K)) := by
    symm
    calc (2 * c)⁻¹ • (c • (J + K) + c • (J - K))
        = (2 * c)⁻¹ • ((2 * c) • J) := by module
      _ = ((2 * c)⁻¹ * (2 * c)) • J := by rw [smul_smul]
      _ = J := by rw [inv_mul_cancel₀ h2c_ne, one_smul]
  have hK : K = (2 * c)⁻¹ • (c • (J + K) - c • (J - K)) := by
    symm
    calc (2 * c)⁻¹ • (c • (J + K) - c • (J - K))
        = (2 * c)⁻¹ • ((2 * c) • K) := by module
      _ = ((2 * c)⁻¹ * (2 * c)) • K := by rw [smul_smul]
      _ = K := by rw [inv_mul_cancel₀ h2c_ne, one_smul]
  constructor
  · rintro ⟨hJS, hKS, hJstar, hKstar⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [map_smul, LinearMap.smul_apply, map_add, LinearMap.add_apply, hJS, hKS]; module
    · rw [map_smul, LinearMap.smul_apply, map_sub, LinearMap.sub_apply, hJS, hKS]; module
    · rw [map_smul, LinearMap.smul_apply, map_add, LinearMap.add_apply, hJstar, hKstar]; module
    · rw [map_smul, LinearMap.smul_apply, map_sub, LinearMap.sub_apply, hJstar, hKstar]; module
  · rintro ⟨hlS, hnS, hlstar, hnstar⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · conv_lhs => rw [hJ]
      rw [map_smul, LinearMap.smul_apply, map_add, LinearMap.add_apply, hlS, hnS]
      conv_rhs => rw [hK]
      module
    · conv_lhs => rw [hK]
      rw [map_smul, LinearMap.smul_apply, map_sub, LinearMap.sub_apply, hlS, hnS]
      conv_rhs => rw [hJ]
      module
    · conv_lhs => rw [hJ]
      rw [map_smul, LinearMap.smul_apply, map_add, LinearMap.add_apply, hlstar, hnstar]
      conv_rhs => rw [hK]
      module
    · conv_lhs => rw [hK]
      rw [map_smul, LinearMap.smul_apply, map_sub, LinearMap.sub_apply, hlstar, hnstar]
      conv_rhs => rw [hJ]
      module

theorem satisfiesMinogin21_iff_regular_eigen_of_regular {u : MinkowskiVec} (hu : IsTimelikeUnit u)
    (S : ⋀[ℝ]^2 MinkowskiVec) (J K : MinkowskiVec) {α β : ℝ} (hab : α ^ 2 + β ^ 2 ≠ 0) :
    let c := 1 / √(2 * (α ^ 2 + β ^ 2))
    let l := c • (J + K)
    let n := c • (J - K)
    SatisfiesMinogin21 u S J K α β ↔
      minkowskiBilin l l = 0 ∧
        minkowskiBilin n n = 0 ∧
        minkowskiBilin l n = -1 ∧
        interiorProd l S = (-α) • l ∧
        interiorProd n S = α • n ∧
        interiorProd l (hodgeStarTwo S) = β • l ∧
        interiorProd n (hodgeStarTwo S) = (-β) • n := by
  dsimp only
  set c : ℝ := 1 / √(2 * (α ^ 2 + β ^ 2))
  set l : MinkowskiVec := c • (J + K)
  set n : MinkowskiVec := c • (J - K)
  constructor
  · intro hM
    obtain ⟨hPauli, _, hRel⟩ :=
      (satisfiesMinogin21_iff_relative_and_invariants hu S J K α β).mp hM
    obtain ⟨hll, hnn, hln⟩ := (pauliIdentities_iff_null_pair J K hab).mp hPauli
    have hCov := (satisfiesRelativeFierz16_iff_covariant hu S J K α β).mp hRel
    obtain ⟨hlS, hnS, hlstar, hnstar⟩ :=
      (covariant_interiorProd_iff_null_eigen S J K hab).mp hCov
    exact ⟨hll, hnn, hln, hlS, hnS, hlstar, hnstar⟩
  · rintro ⟨hll, hnn, hln, hlS, hnS, hlstar, hnstar⟩
    have hPauli := (pauliIdentities_iff_null_pair J K hab).mpr ⟨hll, hnn, hln⟩
    have hCov := (covariant_interiorProd_iff_null_eigen S J K hab).mpr
      ⟨hlS, hnS, hlstar, hnstar⟩
    have hRel := (satisfiesRelativeFierz16_iff_covariant hu S J K α β).mpr hCov
    have hCanon := canonical_form_of_eigen_rels hll hnn hln hlS hnS hlstar hnstar
    have hA : invariantA S = α ^ 2 - β ^ 2 := by
      rw [hCanon, regular_form_invariantA hll hnn hln α β]
    have hB : invariantB S = -2 * α * β := by
      rw [hCanon, regular_form_invariantB hll hnn hln α β]
    exact (satisfiesMinogin21_iff_relative_and_invariants hu S J K α β).mpr
      ⟨hPauli, ⟨hA, hB⟩, hRel⟩

theorem satisfiesCrawfordFierz_implies_minogin21 {u : MinkowskiVec} (hu : IsTimelikeUnit u)
    {S : ⋀[ℝ]^2 MinkowskiVec} {J K : MinkowskiVec} {α β : ℝ}
    (hCraw : SatisfiesCrawfordFierz S J K α β)
    (hPauli : SatisfiesPauliIdentities J K α β) :
    SatisfiesMinogin21 u S J K α β := by
  rw [satisfiesCrawfordFierz_def] at hCraw
  rcases hCraw with ⟨hJS, hKS, hJstar, hKstar, _, _, htr1, htr2⟩
  have hRel : SatisfiesRelativeFierz16 u S J K α β :=
    (satisfiesRelativeFierz16_iff_covariant hu S J K α β).mpr ⟨hJS, hKS, hJstar, hKstar⟩
  have hA : invariantA S = α ^ 2 - β ^ 2 := by
    rw [invariantA_def, htr1]; ring
  have hB : invariantB S = -2 * α * β := by
    rw [invariantB_def, htr2]; ring
  exact (satisfiesMinogin21_iff_relative_and_invariants hu S J K α β).mpr
    ⟨hPauli, ⟨hA, hB⟩, hRel⟩

theorem satisfiesMinogin21_iff_covariant_of_regular {u : MinkowskiVec} (hu : IsTimelikeUnit u)
    (S : ⋀[ℝ]^2 MinkowskiVec) (J K : MinkowskiVec) {α β : ℝ} (hab : α ^ 2 + β ^ 2 ≠ 0) :
    SatisfiesMinogin21 u S J K α β ↔
      SatisfiesCrawfordFierz S J K α β ∧ SatisfiesPauliIdentities J K α β := by
  constructor
  · intro hM
    have hPauli : SatisfiesPauliIdentities J K α β :=
      ((satisfiesMinogin21_iff_relative_and_invariants hu S J K α β).mp hM).1
    obtain ⟨hll, hnn, hln, hlS, hnS, hlstar, hnstar⟩ :=
      (satisfiesMinogin21_iff_regular_eigen_of_regular hu S J K hab).mp hM
    set c : ℝ := 1 / √(2 * (α ^ 2 + β ^ 2))
    set l : MinkowskiVec := c • (J + K)
    set n : MinkowskiVec := c • (J - K)
    have hCanon : S = α • wedgeOne n l + β • hodgeStarTwo (wedgeOne n l) :=
      canonical_form_of_eigen_rels hll hnn hln hlS hnS hlstar hnstar
    have h2r_pos : 0 < 2 * (α ^ 2 + β ^ 2) := by
      have hr := lt_of_le_of_ne (add_nonneg (sq_nonneg α) (sq_nonneg β)) hab.symm
      linarith
    have hc_sq : c * c = (2 * (α ^ 2 + β ^ 2))⁻¹ := by
      dsimp only [c]
      rw [one_div, ← mul_inv, Real.mul_self_sqrt h2r_pos.le]
    have hwedge : wedgeOne n l = (α ^ 2 + β ^ 2)⁻¹ • wedgeOne J K := by
      dsimp only [n, l]
      simp only [map_smul, LinearMap.smul_apply, map_sub, LinearMap.sub_apply,
        map_add, wedgeOne_self, wedgeOne_swap J K]
      rw [show c • (c • (0 - -wedgeOne J K) + c • (wedgeOne J K - 0)) =
        (2 * (c * c)) • wedgeOne J K by module, hc_sq]
      congr 1
      rw [mul_inv_rev]; ring
    have hdual : hodgeStarTwo S =
        β • wedgeOne l n - α • hodgeStarTwo (wedgeOne l n) := by
      rw [hCanon, hodgeStarTwo_regular_form]
    have hCraw5 : α • S - β • hodgeStarTwo S = wedgeOne J K := by
      calc α • S - β • hodgeStarTwo S
          = α • (α • wedgeOne n l + β • hodgeStarTwo (wedgeOne n l)) -
              β • (β • wedgeOne l n - α • hodgeStarTwo (wedgeOne l n)) := by
            nth_rw 1 [hCanon]; rw [hdual]
        _ = (α ^ 2 + β ^ 2) • wedgeOne n l := by
            rw [wedgeOne_swap n l, map_neg]
            module
        _ = ((α ^ 2 + β ^ 2) * (α ^ 2 + β ^ 2)⁻¹) • wedgeOne J K := by
            rw [hwedge, smul_smul]
        _ = wedgeOne J K := by rw [mul_inv_cancel₀ hab, one_smul]
    have hCraw6 : β • S + α • hodgeStarTwo S = hodgeStarTwo (wedgeOne J K) := by
      calc β • S + α • hodgeStarTwo S
          = β • (α • wedgeOne n l + β • hodgeStarTwo (wedgeOne n l)) +
              α • (β • wedgeOne l n - α • hodgeStarTwo (wedgeOne l n)) := by
            nth_rw 1 [hCanon]; rw [hdual]
        _ = (α ^ 2 + β ^ 2) • hodgeStarTwo (wedgeOne n l) := by
            rw [wedgeOne_swap n l, map_neg]
            module
        _ = ((α ^ 2 + β ^ 2) * (α ^ 2 + β ^ 2)⁻¹) • hodgeStarTwo (wedgeOne J K) := by
            rw [hwedge, map_smul, smul_smul]
        _ = hodgeStarTwo (wedgeOne J K) := by rw [mul_inv_cancel₀ hab, one_smul]
    obtain ⟨_, ⟨hA, hB⟩, hRel⟩ :=
      (satisfiesMinogin21_iff_relative_and_invariants hu S J K α β).mp hM
    obtain ⟨hJS, hKS, hJstar, hKstar⟩ :=
      (satisfiesRelativeFierz16_iff_covariant hu S J K α β).mp hRel
    have htr1 : trSq S = 2 * (α ^ 2 - β ^ 2) := by
      have h : (1 / 2 : ℝ) * trSq S = α ^ 2 - β ^ 2 := by rwa [← invariantA_def]
      linarith
    have htr2 : trMulHodgeStar S = -4 * α * β := by
      have h : (1 / 2 : ℝ) * trMulHodgeStar S = -2 * α * β := by rwa [← invariantB_def]
      linarith
    refine ⟨?_, hPauli⟩
    rw [satisfiesCrawfordFierz_def]
    exact ⟨hJS, hKS, hJstar, hKstar, hCraw5, hCraw6, htr1, htr2⟩
  · rintro ⟨hCraw, hPauli⟩
    exact satisfiesCrawfordFierz_implies_minogin21 hu hCraw hPauli

end Papers.arxiv_2206_00639
