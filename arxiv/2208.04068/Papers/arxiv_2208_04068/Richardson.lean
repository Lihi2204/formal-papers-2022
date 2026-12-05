module

/- Source paper attribution (adapted work):
   Adapted from: Alexander Stotsky, "Systematic Review of Newton-Schulz Iterations with Unified
   Factorizations : Integration in the Richardson Method and Application to Robust Failure
   Detection in Electrical Networks", arXiv:2208.04068 (2022-08-08),
   https://arxiv.org/abs/2208.04068. Copyright (c) 2022 Alexander Stotsky, licensed under
   Creative Commons Attribution 4.0 International (CC BY 4.0:
   https://creativecommons.org/licenses/by/4.0/, legalcode:
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5). Modifications: AI-generated Lean 4 formalization adapted from the source preprint;
   no endorsement by the original author is implied.
-/
public import Papers.arxiv_2208_04068.NewtonSchulz

import PaperLib.NumericalAnalysis.SaddlePoint.Spectral
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Preconditioned Richardson Iterations with Newton-Schulz and Durand Schedules

Formalization of Section 4 of Alexander Stotsky, *Systematic Review of Newton-Schulz Iterations
with Unified Factorizations : Integration in the Richardson Method and Application to Robust
Failure Detection in Electrical Networks* (`arXiv:2208.04068 (2022-08-08)`,
`Review_Stotsky_1.tex`, lines 470–500):

1. **Left vs. right residual spectral equivalence**:
   `spectrum R (G * A) = spectrum R (A * G)`, `spectrum R (1 - G * A) = spectrum R (1 - A * G)`,
   equality of complex spectral radii `spectralRadius ℂ (1 - G * A) = spectralRadius ℂ (1 - A * G)`,
   and real complexified spectral-radius equivalence (`< 1` iff `< 1`).
2. **Single Richardson matrix step and splitting bridge**:
   `Papers.arxiv_2208_04068.richardsonMatrixStep`, the repaired algebraic identity
   `richardsonMatrixStep A G b θ = (1 - G * A) *ᵥ θ + G *ᵥ b`, fixed-point equivalence
   `richardsonMatrixStep A G b θ = θ ↔ A *ᵥ θ = b` when `IsUnit G`, specialization to
   `Matrix.richardsonStep` at `G = ω • 1`, and equivalence with `Matrix.splittingStep` for the
   splitting `(G⁻¹, G⁻¹ - A)`.
3. **Time-varying preconditioned Richardson iteration and exact error propagation**:
   `Papers.arxiv_2208_04068.richardsonStepSeq`, cumulative error operator
   `Papers.arxiv_2208_04068.richardsonErrorOp`, one-step error recurrence, and exact cumulative
   error representation
   `richardsonStepSeq A G b θ₀ k - θ_star = richardsonErrorOp A G k *ᵥ (θ₀ - θ_star)`.
4. **General, stationary, and scheduled convergence**:
   nonsingularity `IsUnit A` from `1 - G k * A → 0`, convergence of `richardsonStepSeq` under
   `1 - G k * A → 0`, stationary convergence from
   `spectralRadius ℂ ((1 - G₀ * A).map Complex.ofRealHom) < 1`, and specializations to
   `secondOrderIter`, `hyperpowerIter` (`2 ≤ m`), `durandIter`, and
   `durandIter A (hyperpowerStep A m G₀)` (`1 ≤ m`).
5. **Stopped / frozen preconditioner schedule**:
   `Papers.arxiv_2208_04068.frozenSeq`, exact post-freeze error power law
   `richardsonStepSeq_frozenSeq_add`, and convergence to `A⁻¹ *ᵥ b` for general frozen sequences
   and frozen Newton-Schulz / Durand schedules.
6. **Witnesses and Eq  discrepancy check**:
   explicit `Fin 2` SPD counterexample showing that the printed Eq  RHS
   `(1 - G 0 * A) *ᵥ θ₀ + G 1 *ᵥ b` differs from `richardsonMatrixStep A (G 1) b θ₀`, together
   with a concrete non-commuting `Fin 2` convergence witness.

## Main declarations

- **Left vs. right residual spectral equivalence**:
  `Papers.arxiv_2208_04068.spectrum_mul_comm`,
  `Papers.arxiv_2208_04068.spectrum_one_sub_mul_comm`,
  `Papers.arxiv_2208_04068.spectralRadius_mul_comm`,
  `Papers.arxiv_2208_04068.spectralRadius_one_sub_mul_comm`,
  `Papers.arxiv_2208_04068.spectralRadius_map_ofReal_one_sub_mul_comm`,
  `Papers.arxiv_2208_04068.spectralRadius_map_ofReal_one_sub_mul_lt_one_iff`.
- **Single step & splitting bridge**:
  `Papers.arxiv_2208_04068.richardsonMatrixStep`,
  `Papers.arxiv_2208_04068.richardsonMatrixStep_def`,
  `Papers.arxiv_2208_04068.richardsonMatrixStep_fixed_of_mulVec_eq`,
  `Papers.arxiv_2208_04068.richardsonMatrixStep_eq_one_sub_mulVec_add`,
  `Papers.arxiv_2208_04068.richardsonMatrixStep_eq_self_iff`,
  `Papers.arxiv_2208_04068.richardsonMatrixStep_sub_eq`,
  `Papers.arxiv_2208_04068.richardsonMatrixStep_smul_one`,
  `Papers.arxiv_2208_04068.isMatrixSplitting_inv_sub`,
  `Papers.arxiv_2208_04068.splittingIterMatrix_inv_sub`,
  `Papers.arxiv_2208_04068.splittingStep_inv_sub`.
- **Iteration sequence & cumulative error**:
  `Papers.arxiv_2208_04068.richardsonStepSeq`,
  `Papers.arxiv_2208_04068.richardsonStepSeq_def`,
  `Papers.arxiv_2208_04068.richardsonStepSeq_eq_self_of_mulVec_eq`,
  `Papers.arxiv_2208_04068.richardsonStepSeq_succ_eq_one_sub_mulVec_add`,
  `Papers.arxiv_2208_04068.richardsonStepSeq_succ_sub`,
  `Papers.arxiv_2208_04068.richardsonErrorOp`,
  `Papers.arxiv_2208_04068.richardsonErrorOp_def`,
  `Papers.arxiv_2208_04068.richardsonErrorOp_const`,
  `Papers.arxiv_2208_04068.richardsonStepSeq_sub_eq_mulVec`,
  `Papers.arxiv_2208_04068.richardsonStepSeq_succ_sub_inv`,
  `Papers.arxiv_2208_04068.richardsonStepSeq_sub_inv_eq_mulVec`,
  `Papers.arxiv_2208_04068.richardsonStepSeq_const_eq_iterate_splittingStep`.
- **General, stationary & scheduled convergence**:
  `Papers.arxiv_2208_04068.isUnit_of_tendsto_one_sub_mul_zero`,
  `Papers.arxiv_2208_04068.tendsto_richardsonStepSeq_of_one_sub_mul_tendsto_zero`,
  `Papers.arxiv_2208_04068.tendsto_richardsonStepSeq_inv_of_one_sub_mul_tendsto_zero`,
  `Papers.arxiv_2208_04068.tendsto_richardsonStepSeq_of_spectralRadius_lt_one`,
  `Papers.arxiv_2208_04068.tendsto_richardsonStepSeq_secondOrderIter`,
  `Papers.arxiv_2208_04068.tendsto_richardsonStepSeq_hyperpowerIter`,
  `Papers.arxiv_2208_04068.tendsto_richardsonStepSeq_durandIter`,
  `Papers.arxiv_2208_04068.tendsto_richardsonStepSeq_durandIter_hyperpowerStep`.
- **Frozen preconditioner schedule**:
  `Papers.arxiv_2208_04068.frozenSeq`,
  `Papers.arxiv_2208_04068.frozenSeq_def`,
  `Papers.arxiv_2208_04068.richardsonStepSeq_frozenSeq_of_le`,
  `Papers.arxiv_2208_04068.richardsonStepSeq_frozenSeq_add`,
  `Papers.arxiv_2208_04068.richardsonStepSeq_frozenSeq_add_inv`,
  `Papers.arxiv_2208_04068.tendsto_richardsonStepSeq_frozenSeq`,
  `Papers.arxiv_2208_04068.tendsto_richardsonStepSeq_frozenSeq_secondOrderIter`,
  `Papers.arxiv_2208_04068.tendsto_richardsonStepSeq_frozenSeq_hyperpowerIter`,
  `Papers.arxiv_2208_04068.tendsto_richardsonStepSeq_frozenSeq_durandIter`,
  `Papers.arxiv_2208_04068.tendsto_richardsonStepSeq_frozenSeq_durandIter_hyperpowerStep`.
- **Concrete `Fin 2` witnesses**:
  `Papers.arxiv_2208_04068.exists_posDef_richardson_printed_riri_ne_fin_two`,
  `Papers.arxiv_2208_04068.exists_noncomm_richardson_converges_fin_two`.

## Source correspondence

- `Review_Stotsky_1.tex` (`arXiv:2208.04068 (2022-08-08)`):
  - Section 4 (, , , lines 470–490):
    `richardsonMatrixStep`, `richardsonMatrixStep_eq_one_sub_mulVec_add`,
    `richardsonMatrixStep_eq_self_iff`, `richardsonMatrixStep_smul_one`,
    `richardsonStepSeq`, `richardsonStepSeq_succ_eq_one_sub_mulVec_add`,
    `richardsonStepSeq_succ_sub`, `richardsonErrorOp`,
    `richardsonStepSeq_sub_eq_mulVec`.
  - Section 4 (lines 491–495, left vs. right residual spectral equivalence):
    `spectrum_mul_comm`, `spectrum_one_sub_mul_comm`,
    `spectralRadius_mul_comm`, `spectralRadius_one_sub_mul_comm`,
    `spectralRadius_map_ofReal_one_sub_mul_comm`,
    `spectralRadius_map_ofReal_one_sub_mul_lt_one_iff`.
  - Section 4 (lines 496–499, convergence & Section 2 schedules):
    `isUnit_of_tendsto_one_sub_mul_zero`,
    `tendsto_richardsonStepSeq_of_one_sub_mul_tendsto_zero`,
    `tendsto_richardsonStepSeq_inv_of_one_sub_mul_tendsto_zero`,
    `tendsto_richardsonStepSeq_of_spectralRadius_lt_one`,
    `tendsto_richardsonStepSeq_secondOrderIter`,
    `tendsto_richardsonStepSeq_hyperpowerIter`,
    `tendsto_richardsonStepSeq_durandIter`,
    `tendsto_richardsonStepSeq_durandIter_hyperpowerStep`,
    `exists_noncomm_richardson_converges_fin_two`.
  - Section 4 (line 500, stopping preconditioner updates):
    `frozenSeq`, `richardsonStepSeq_frozenSeq_of_le`,
    `richardsonStepSeq_frozenSeq_add`, `richardsonStepSeq_frozenSeq_add_inv`,
    `tendsto_richardsonStepSeq_frozenSeq`,
    `tendsto_richardsonStepSeq_frozenSeq_secondOrderIter`,
    `tendsto_richardsonStepSeq_frozenSeq_hyperpowerIter`,
    `tendsto_richardsonStepSeq_frozenSeq_durandIter`,
    `tendsto_richardsonStepSeq_frozenSeq_durandIter_hyperpowerStep`.
  - Section 4 (, line 486, index shift):
    `exists_posDef_richardson_printed_riri_ne_fin_two`.

## Formalization Notes

- `Review_Stotsky_1.tex`, Section 4, Eq  (line 486):
  prints `\theta_k = \theta_{k-1} - G_k (A \theta_{k-1} - b) = F_{k-1} \theta_{k-1} + G_k b`,
  writing `F_{k-1} = I - G_{k-1} A` instead of `F_k = I - G_k A`. The repaired identity is
  `richardsonStepSeq_succ_eq_one_sub_mulVec_add`, and
  `exists_posDef_richardson_printed_riri_ne_fin_two` exhibits a `2 × 2` SPD counterexample
  for the printed formula at step `k = 1`.
-/

@[expose] public section

open Filter Matrix
open scoped Topology

namespace Papers.arxiv_2208_04068

/-! ### Left vs. right residual spectral equivalence -/

section SpectralEquivalence

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- For square matrices `G, A` over a commutative ring `R`, `G * A` and `A * G` have the same
spectrum. -/
theorem spectrum_mul_comm {R : Type*} [CommRing R] (G A : Matrix n n R) :
    spectrum R (G * A) = spectrum R (A * G) := by
  ext r
  simp only [mem_spectrum_iff_not_isUnit_eval_charpoly, charpoly_mul_comm G A]

/-- For square matrices `G, A` over a commutative ring `R`, the left and right residuals
`1 - G * A` and `1 - A * G` have the same spectrum. -/
theorem spectrum_one_sub_mul_comm {R : Type*} [CommRing R] (G A : Matrix n n R) :
    spectrum R (1 - G * A) = spectrum R (1 - A * G) := by
  rw [← map_one (algebraMap R (Matrix n n R)), ← spectrum.singleton_sub_eq,
    spectrum_mul_comm G A, spectrum.singleton_sub_eq]

/-- Over `ℂ`, the left residual `1 - G * A` and the right residual `1 - A * G` have the same
spectral radius. -/
theorem spectralRadius_one_sub_mul_comm (G A : Matrix n n ℂ) :
    spectralRadius ℂ (1 - G * A) = spectralRadius ℂ (1 - A * G) := by
  rw [spectralRadius_eq_of_unital, spectralRadius_eq_of_unital, spectrum_one_sub_mul_comm]

private lemma map_ofRealHom_one_sub_mul (G A : Matrix n n ℝ) :
    (1 - G * A).map Complex.ofRealHom =
      1 - G.map Complex.ofRealHom * A.map Complex.ofRealHom := by
  rw [show (1 - G * A).map Complex.ofRealHom =
      Complex.ofRealHom.mapMatrix (1 - G * A) from rfl,
    map_sub, map_one, map_mul]
  rfl

/-- Over `ℝ`, the complexified left and right residuals `(1 - G * A).map Complex.ofRealHom` and
`(1 - A * G).map Complex.ofRealHom` have the same spectral radius. -/
theorem spectralRadius_map_ofReal_one_sub_mul_comm (G A : Matrix n n ℝ) :
    spectralRadius ℂ ((1 - G * A).map Complex.ofRealHom) =
      spectralRadius ℂ ((1 - A * G).map Complex.ofRealHom) := by
  rw [map_ofRealHom_one_sub_mul, map_ofRealHom_one_sub_mul, spectralRadius_one_sub_mul_comm]

/-- Over `ℝ`, the left-residual convergence condition
`spectralRadius ℂ ((1 - G * A).map Complex.ofRealHom) < 1` holds if and only if the
right-residual condition `spectralRadius ℂ ((1 - A * G).map Complex.ofRealHom) < 1` holds. -/
theorem spectralRadius_map_ofReal_one_sub_mul_lt_one_iff (G A : Matrix n n ℝ) :
    spectralRadius ℂ ((1 - G * A).map Complex.ofRealHom) < 1 ↔
      spectralRadius ℂ ((1 - A * G).map Complex.ofRealHom) < 1 := by
  rw [spectralRadius_map_ofReal_one_sub_mul_comm]

end SpectralEquivalence

section SpectralRadiusMulComm

/-- Over `ℂ`, `G * A` and `A * G` have the same spectral radius. -/
theorem spectralRadius_mul_comm {n : Type*} [Fintype n] (G A : Matrix n n ℂ) :
    spectralRadius ℂ (G * A) = spectralRadius ℂ (A * G) := by
  classical
  rw [spectralRadius_eq_of_unital, spectralRadius_eq_of_unital, spectrum_mul_comm]

end SpectralRadiusMulComm

/-! ### Single Richardson matrix step and splitting bridge -/

section SingleStep

variable {n R : Type*} [Fintype n] [Ring R]

/-- One preconditioned Richardson step `θ - G *ᵥ (A *ᵥ θ - b)` for solving `A *ᵥ θ_star = b`
using approximate inverse `G`. -/
def richardsonMatrixStep (A G : Matrix n n R) (b θ : n → R) : n → R :=
  θ - G *ᵥ (A *ᵥ θ - b)

/-- Definitional expansion of `Matrix.richardsonMatrixStep`. -/
theorem richardsonMatrixStep_def (A G : Matrix n n R) (b θ : n → R) :
    richardsonMatrixStep A G b θ = θ - G *ᵥ (A *ᵥ θ - b) := rfl

/-- Applying `Matrix.richardsonMatrixStep` with `G = 0` leaves `θ` unchanged. -/
@[simp, grind =] theorem richardsonMatrixStep_zero_right (A : Matrix n n R) (b θ : n → R) :
    richardsonMatrixStep A 0 b θ = θ := by
  simp [richardsonMatrixStep_def]

/-- Applying `Matrix.richardsonMatrixStep` with `A = 0` yields `θ + G *ᵥ b`. -/
@[simp, grind =] theorem richardsonMatrixStep_zero_left (G : Matrix n n R) (b θ : n → R) :
    richardsonMatrixStep (0 : Matrix n n R) G b θ = θ + G *ᵥ b := by
  simp [richardsonMatrixStep_def, mulVec_neg, sub_eq_add_neg]

/-- Evaluating `Matrix.richardsonMatrixStep` at `θ = 0` yields `G *ᵥ b`. -/
@[simp, grind =] theorem richardsonMatrixStep_zero_vec (A G : Matrix n n R) (b : n → R) :
    richardsonMatrixStep A G b 0 = G *ᵥ b := by
  simp [richardsonMatrixStep_def, mulVec_neg]

/-- Evaluating `Matrix.richardsonMatrixStep` with `b = 0` yields `θ - G *ᵥ (A *ᵥ θ)`. -/
@[simp, grind =] theorem richardsonMatrixStep_zero_rhs (A G : Matrix n n R) (θ : n → R) :
    richardsonMatrixStep A G 0 θ = θ - G *ᵥ (A *ᵥ θ) := by
  simp [richardsonMatrixStep_def]

/-- Every solution `θ` of `A *ᵥ θ = b` is a fixed point of `Matrix.richardsonMatrixStep A G b`. -/
theorem richardsonMatrixStep_fixed_of_mulVec_eq {A : Matrix n n R} (G : Matrix n n R)
    {b θ : n → R} (hsol : A *ᵥ θ = b) :
    richardsonMatrixStep A G b θ = θ := by
  rw [richardsonMatrixStep_def, hsol, sub_self, mulVec_zero, sub_zero]

end SingleStep

section SingleStepDecidable

variable {n R : Type*} [Fintype n] [DecidableEq n] [Ring R]

/-- Single-step matrix residual expansion of `Matrix.richardsonMatrixStep`:
`richardsonMatrixStep A G b θ = (1 - G * A) *ᵥ θ + G *ᵥ b`. -/
theorem richardsonMatrixStep_eq_one_sub_mulVec_add (A G : Matrix n n R) (b θ : n → R) :
    richardsonMatrixStep A G b θ = (1 - G * A) *ᵥ θ + G *ᵥ b := by
  rw [richardsonMatrixStep_def, mulVec_sub, sub_mulVec, one_mulVec, mulVec_mulVec]
  abel

/-- When `IsUnit G`, fixed points of `Matrix.richardsonMatrixStep A G b` coincide with solutions
of `A *ᵥ θ = b`. -/
theorem richardsonMatrixStep_eq_self_iff {A G : Matrix n n R} (hG : IsUnit G) (b θ : n → R) :
    richardsonMatrixStep A G b θ = θ ↔ A *ᵥ θ = b := by
  refine ⟨fun hfix ↦ ?_, richardsonMatrixStep_fixed_of_mulVec_eq G⟩
  obtain ⟨u, rfl⟩ := hG
  have hzero : (u : Matrix n n R) *ᵥ (A *ᵥ θ - b) = 0 := by
    have hsub := congrArg (fun v ↦ θ - v) hfix
    simpa [richardsonMatrixStep_def] using hsub
  have hmul : A *ᵥ θ - b = 0 := by
    calc
      A *ᵥ θ - b = ((↑u⁻¹ : Matrix n n R) * (u : Matrix n n R)) *ᵥ (A *ᵥ θ - b) := by
        rw [u.inv_mul, one_mulVec]
      _ = (↑u⁻¹ : Matrix n n R) *ᵥ ((u : Matrix n n R) *ᵥ (A *ᵥ θ - b)) :=
        (mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hzero, mulVec_zero]
  exact sub_eq_zero.mp hmul

/-- One-step error transformation: if `A *ᵥ θ_star = b`, then
`richardsonMatrixStep A G b θ - θ_star = (1 - G * A) *ᵥ (θ - θ_star)`. -/
theorem richardsonMatrixStep_sub_eq {A : Matrix n n R} (G : Matrix n n R)
    {b θ θ_star : n → R} (hsol : A *ᵥ θ_star = b) :
    richardsonMatrixStep A G b θ - θ_star = (1 - G * A) *ᵥ (θ - θ_star) := by
  rw [richardsonMatrixStep_eq_one_sub_mulVec_add, ← hsol, mulVec_mulVec, mulVec_sub]
  simp_rw [sub_mulVec, one_mulVec]
  abel

end SingleStepDecidable

section SplittingBridge

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

private lemma inv_inv_of_isUnit {G : Matrix n n R} (hG : IsUnit G) : G⁻¹⁻¹ = G :=
  Matrix.inv_eq_right_inv (nonsing_inv_mul G (G.isUnit_iff_isUnit_det.mp hG))

private lemma isUnit_inv_of_isUnit {G : Matrix n n R} (hG : IsUnit G) : IsUnit G⁻¹ :=
  isUnit_iff_exists_inv.mpr ⟨G, nonsing_inv_mul G (G.isUnit_iff_isUnit_det.mp hG)⟩

/-- Scalar-preconditioner specialization:
`richardsonMatrixStep A (ω • 1) b θ = A.richardsonStep ω b θ`. -/
theorem richardsonMatrixStep_smul_one (A : Matrix n n R) (ω : R) (b θ : n → R) :
    richardsonMatrixStep A (ω • 1) b θ = A.richardsonStep ω b θ := by
  rw [richardsonMatrixStep_def, richardsonStep_def, smul_mulVec, one_mulVec, ← neg_sub b (A *ᵥ θ),
    smul_neg, sub_neg_eq_add]

/-- When `IsUnit G`, `(G⁻¹, G⁻¹ - A)` is a nonsingular matrix splitting of `A`. -/
theorem isMatrixSplitting_inv_sub (A : Matrix n n R) {G : Matrix n n R} (hG : IsUnit G) :
    A.IsMatrixSplitting G⁻¹ (G⁻¹ - A) :=
  isMatrixSplitting_iff.mpr ⟨isUnit_inv_of_isUnit hG, (sub_sub_cancel G⁻¹ A).symm⟩

/-- When `IsUnit G`, the iteration matrix of the splitting `(G⁻¹, G⁻¹ - A)` equals `1 - G * A`. -/
theorem splittingIterMatrix_inv_sub (A : Matrix n n R) {G : Matrix n n R} (hG : IsUnit G) :
    splittingIterMatrix G⁻¹ (G⁻¹ - A) = 1 - G * A := by
  rw [splittingIterMatrix_def, inv_inv_of_isUnit hG, Matrix.mul_sub,
    mul_nonsing_inv G (G.isUnit_iff_isUnit_det.mp hG)]

/-- When `IsUnit G`, one step of `Matrix.splittingStep` for `(G⁻¹, G⁻¹ - A)` coincides with
`Matrix.richardsonMatrixStep A G b θ`. -/
theorem splittingStep_inv_sub (A : Matrix n n R) {G : Matrix n n R} (hG : IsUnit G)
    (b θ : n → R) :
    splittingStep G⁻¹ (G⁻¹ - A) b θ = richardsonMatrixStep A G b θ := by
  rw [splittingStep_eq_splittingIterMatrix_mulVec_add, splittingIterMatrix_inv_sub A hG,
    inv_inv_of_isUnit hG, richardsonMatrixStep_eq_one_sub_mulVec_add]

end SplittingBridge

/-! ### Time-varying preconditioned Richardson iteration and exact error propagation -/

section Sequence

variable {n R : Type*} [Fintype n] [Ring R]

/-- The time-varying preconditioned Richardson iteration starting at `θ₀` with preconditioner
sequence `G : ℕ → Matrix n n R`: `θ (k + 1) = richardsonMatrixStep A (G (k + 1)) b (θ k)`. -/
def richardsonStepSeq (A : Matrix n n R) (G : ℕ → Matrix n n R) (b θ₀ : n → R) : ℕ → n → R
  | 0 => θ₀
  | k + 1 => richardsonMatrixStep A (G (k + 1)) b (richardsonStepSeq A G b θ₀ k)

/-- Definitional recurrence characterization of `Matrix.richardsonStepSeq`. -/
theorem richardsonStepSeq_def (A : Matrix n n R) (G : ℕ → Matrix n n R) (b θ₀ : n → R)
    (k : ℕ) :
    richardsonStepSeq A G b θ₀ k =
      match k with
      | 0 => θ₀
      | j + 1 => richardsonMatrixStep A (G (j + 1)) b (richardsonStepSeq A G b θ₀ j) := by
  cases k <;> rfl

/-- Initial iterate of `Matrix.richardsonStepSeq`: `richardsonStepSeq A G b θ₀ 0 = θ₀`. -/
@[simp, grind =] theorem richardsonStepSeq_zero (A : Matrix n n R) (G : ℕ → Matrix n n R)
    (b θ₀ : n → R) :
    richardsonStepSeq A G b θ₀ 0 = θ₀ := rfl

/-- Inductive step of `Matrix.richardsonStepSeq`:
`richardsonStepSeq A G b θ₀ (k + 1) =
  richardsonMatrixStep A (G (k + 1)) b (richardsonStepSeq A G b θ₀ k)`. -/
@[simp, grind =] theorem richardsonStepSeq_succ (A : Matrix n n R) (G : ℕ → Matrix n n R)
    (b θ₀ : n → R) (k : ℕ) :
    richardsonStepSeq A G b θ₀ (k + 1) =
      richardsonMatrixStep A (G (k + 1)) b (richardsonStepSeq A G b θ₀ k) := rfl

/-- With zero preconditioner sequence `G = 0`, every iterate of `Matrix.richardsonStepSeq`
equals `θ₀`. -/
@[simp, grind =] theorem richardsonStepSeq_zero_precond (A : Matrix n n R) (b θ₀ : n → R)
    (k : ℕ) :
    richardsonStepSeq A 0 b θ₀ k = θ₀ := by
  induction k with
  | zero => rfl
  | succ k ih => rw [richardsonStepSeq_succ, Pi.zero_apply, richardsonMatrixStep_zero_right, ih]

/-- Starting at an exact solution `θ_star` of `A *ᵥ θ_star = b`, every iterate of
`Matrix.richardsonStepSeq` remains at `θ_star`. -/
theorem richardsonStepSeq_eq_self_of_mulVec_eq {A : Matrix n n R} (G : ℕ → Matrix n n R)
    {b θ_star : n → R} (hsol : A *ᵥ θ_star = b) (k : ℕ) :
    richardsonStepSeq A G b θ_star k = θ_star := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [richardsonStepSeq_succ, ih, richardsonMatrixStep_fixed_of_mulVec_eq (G (k + 1)) hsol]

end Sequence

section SequenceDecidable

variable {n R : Type*} [Fintype n] [DecidableEq n] [Ring R]

/-- Multi-step residual expansion of `Matrix.richardsonStepSeq`:
`richardsonStepSeq A G b θ₀ (k + 1) =
  (1 - G (k + 1) * A) *ᵥ richardsonStepSeq A G b θ₀ k + G (k + 1) *ᵥ b`. -/
theorem richardsonStepSeq_succ_eq_one_sub_mulVec_add (A : Matrix n n R)
    (G : ℕ → Matrix n n R) (b θ₀ : n → R) (k : ℕ) :
    richardsonStepSeq A G b θ₀ (k + 1) =
      (1 - G (k + 1) * A) *ᵥ richardsonStepSeq A G b θ₀ k + G (k + 1) *ᵥ b := by
  rw [richardsonStepSeq_succ, richardsonMatrixStep_eq_one_sub_mulVec_add]

/-- One-step error recurrence for `Matrix.richardsonStepSeq`: if `A *ᵥ θ_star = b`, then
`richardsonStepSeq A G b θ₀ (k + 1) - θ_star =
  (1 - G (k + 1) * A) *ᵥ (richardsonStepSeq A G b θ₀ k - θ_star)`. -/
theorem richardsonStepSeq_succ_sub (G : ℕ → Matrix n n R) {A : Matrix n n R}
    {b θ₀ θ_star : n → R} (hsol : A *ᵥ θ_star = b) (k : ℕ) :
    richardsonStepSeq A G b θ₀ (k + 1) - θ_star =
      (1 - G (k + 1) * A) *ᵥ (richardsonStepSeq A G b θ₀ k - θ_star) := by
  rw [richardsonStepSeq_succ, richardsonMatrixStep_sub_eq (G (k + 1)) hsol]

/-- Cumulative error propagation operator `∏_{j=1}^k (1 - G j * A)` (left-ordered product)
associated with `Matrix.richardsonStepSeq`. -/
def richardsonErrorOp (A : Matrix n n R) (G : ℕ → Matrix n n R) : ℕ → Matrix n n R
  | 0 => 1
  | k + 1 => (1 - G (k + 1) * A) * richardsonErrorOp A G k

/-- Definitional recurrence characterization of `Matrix.richardsonErrorOp`. -/
theorem richardsonErrorOp_def (A : Matrix n n R) (G : ℕ → Matrix n n R) (k : ℕ) :
    richardsonErrorOp A G k =
      match k with
      | 0 => 1
      | j + 1 => (1 - G (j + 1) * A) * richardsonErrorOp A G j := by
  cases k <;> rfl

/-- Initial operator of `Matrix.richardsonErrorOp`: `richardsonErrorOp A G 0 = 1`. -/
@[simp, grind =] theorem richardsonErrorOp_zero (A : Matrix n n R) (G : ℕ → Matrix n n R) :
    richardsonErrorOp A G 0 = 1 := rfl

/-- Inductive step of `Matrix.richardsonErrorOp`:
`richardsonErrorOp A G (k + 1) = (1 - G (k + 1) * A) * richardsonErrorOp A G k`. -/
@[simp, grind =] theorem richardsonErrorOp_succ (A : Matrix n n R) (G : ℕ → Matrix n n R)
    (k : ℕ) :
    richardsonErrorOp A G (k + 1) = (1 - G (k + 1) * A) * richardsonErrorOp A G k := rfl

/-- For the zero preconditioner sequence `G = 0`, `Matrix.richardsonErrorOp A 0 k = 1`. -/
@[simp, grind =] theorem richardsonErrorOp_zero_precond (A : Matrix n n R) (k : ℕ) :
    richardsonErrorOp A 0 k = 1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [ih]

/-- For the zero system matrix `A = 0`, `Matrix.richardsonErrorOp 0 G k = 1`. -/
@[simp, grind =] theorem richardsonErrorOp_zero_matrix (G : ℕ → Matrix n n R) (k : ℕ) :
    richardsonErrorOp (0 : Matrix n n R) G k = 1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [ih]

/-- For a stationary preconditioner `G k = G₀`, `richardsonErrorOp A (fun _ ↦ G₀) k` equals
`(1 - G₀ * A) ^ k`. -/
theorem richardsonErrorOp_const (A G₀ : Matrix n n R) (k : ℕ) :
    richardsonErrorOp A (fun _ ↦ G₀) k = (1 - G₀ * A) ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [richardsonErrorOp_succ, ih, ← pow_succ']

/-- Exact cumulative error formula for `Matrix.richardsonStepSeq`: if `A *ᵥ θ_star = b`, then
`richardsonStepSeq A G b θ₀ k - θ_star = richardsonErrorOp A G k *ᵥ (θ₀ - θ_star)`. -/
theorem richardsonStepSeq_sub_eq_mulVec (G : ℕ → Matrix n n R) {A : Matrix n n R}
    {b θ₀ θ_star : n → R} (hsol : A *ᵥ θ_star = b) (k : ℕ) :
    richardsonStepSeq A G b θ₀ k - θ_star = richardsonErrorOp A G k *ᵥ (θ₀ - θ_star) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [richardsonStepSeq_succ_sub G hsol, ih, mulVec_mulVec, richardsonErrorOp_succ]

end SequenceDecidable

section SequenceCommRing

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

private lemma mulVec_inv_mulVec_of_isUnit {A : Matrix n n R} (hA : IsUnit A) (b : n → R) :
    A *ᵥ (A⁻¹ *ᵥ b) = b := by
  rw [mulVec_mulVec, mul_nonsing_inv A (A.isUnit_iff_isUnit_det.mp hA), one_mulVec]

/-- One-step error recurrence relative to `A⁻¹ *ᵥ b` when `IsUnit A`. -/
theorem richardsonStepSeq_succ_sub_inv {A : Matrix n n R} (G : ℕ → Matrix n n R)
    (hA : IsUnit A) (b θ₀ : n → R) (k : ℕ) :
    richardsonStepSeq A G b θ₀ (k + 1) - A⁻¹ *ᵥ b =
      (1 - G (k + 1) * A) *ᵥ (richardsonStepSeq A G b θ₀ k - A⁻¹ *ᵥ b) :=
  richardsonStepSeq_succ_sub G (mulVec_inv_mulVec_of_isUnit hA b) k

/-- Exact cumulative error formula relative to `A⁻¹ *ᵥ b` when `IsUnit A`. -/
theorem richardsonStepSeq_sub_inv_eq_mulVec {A : Matrix n n R} (G : ℕ → Matrix n n R)
    (hA : IsUnit A) (b θ₀ : n → R) (k : ℕ) :
    richardsonStepSeq A G b θ₀ k - A⁻¹ *ᵥ b =
      richardsonErrorOp A G k *ᵥ (θ₀ - A⁻¹ *ᵥ b) :=
  richardsonStepSeq_sub_eq_mulVec G (mulVec_inv_mulVec_of_isUnit hA b) k

/-- For a stationary unit preconditioner `G₀`, `Matrix.richardsonStepSeq A (fun _ ↦ G₀) b θ₀ k`
coincides with the `k`-th iterate of `Matrix.splittingStep G₀⁻¹ (G₀⁻¹ - A) b` from `θ₀`. -/
theorem richardsonStepSeq_const_eq_iterate_splittingStep {A G₀ : Matrix n n R}
    (hG₀ : IsUnit G₀) (b θ₀ : n → R) (k : ℕ) :
    richardsonStepSeq A (fun _ ↦ G₀) b θ₀ k =
      (splittingStep G₀⁻¹ (G₀⁻¹ - A) b)^[k] θ₀ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [richardsonStepSeq_succ, ih, Function.iterate_succ_apply', splittingStep_inv_sub A hG₀]

end SequenceCommRing

/-! ### General, stationary, and scheduled convergence -/

section ConvergenceHelpers

private lemma tendsto_zero_of_step_mulVec {n : Type*} [Fintype n]
    {F : ℕ → Matrix n n ℝ} {e : ℕ → n → ℝ}
    (hstep : ∀ k, e (k + 1) = F (k + 1) *ᵥ e k) (hlim : Tendsto F atTop (𝓝 0)) :
    Tendsto e atTop (𝓝 0) := by
  let M : ℕ → ℝ := fun k ↦ ∑ i : n, ∑ j : n, |F k i j|
  let B : ℕ → ℝ := fun k ↦ ∑ i : n, |e k i|
  have hB_nn : ∀ k, 0 ≤ B k := fun k ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hB_step : ∀ k, B (k + 1) ≤ M (k + 1) * B k := fun k ↦ by
    have hrow : ∀ i : n, |e (k + 1) i| ≤ (∑ j : n, |F (k + 1) i j|) * B k := fun i ↦ by
      rw [hstep k, mulVec, dotProduct, Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (f := fun i' ↦ |e k i'|)
          (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)) (abs_nonneg _)
    calc
      B (k + 1) ≤ ∑ i : n, (∑ j : n, |F (k + 1) i j|) * B k :=
        Finset.sum_le_sum fun i _ ↦ hrow i
      _ = M (k + 1) * B k := (Finset.sum_mul _ _ _).symm
  have hM_lim : Tendsto M atTop (𝓝 0) := by
    have hcont : Continuous fun X : Matrix n n ℝ ↦ ∑ i : n, ∑ j : n, |X i j| := by
      refine continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦ ?_
      exact continuous_abs.comp (continuous_id.matrix_elem i j)
    simpa [M, Function.comp_def] using (hcont.tendsto 0).comp hlim
  obtain ⟨K, hK⟩ :=
    eventually_atTop.mp (hM_lim.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  have hB_decay : ∀ t : ℕ, B (K + t) ≤ (1 / 2 : ℝ) ^ t * B K := fun t ↦ by
    induction t with
    | zero => simp
    | succ t ih =>
      have hMt : M (K + t + 1) ≤ 1 / 2 := hK (K + t + 1) (by omega)
      calc
        B (K + (t + 1)) = B (K + t + 1) := by ring_nf
        _ ≤ M (K + t + 1) * B (K + t) := hB_step (K + t)
        _ ≤ (1 / 2 : ℝ) * B (K + t) := mul_le_mul_of_nonneg_right hMt (hB_nn _)
        _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ t * B K) :=
          mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = (1 / 2 : ℝ) ^ (t + 1) * B K := by rw [pow_succ', mul_assoc]
  have hrhs_lim : Tendsto (fun t : ℕ ↦ (1 / 2 : ℝ) ^ t * B K) atTop (𝓝 0) := by
    have hpow :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)
    simpa using hpow.mul_const (B K)
  have hB_shift : Tendsto (fun t ↦ B (t + K)) atTop (𝓝 0) :=
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs_lim
      (fun t ↦ hB_nn (K + t)) hB_decay).congr fun t ↦ by rw [add_comm K t]
  have hB_lim : Tendsto B atTop (𝓝 0) := (tendsto_add_atTop_iff_nat K).mp hB_shift
  rw [tendsto_pi_nhds]
  intro i
  have habs_lim : Tendsto (fun k ↦ |e k i|) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hB_lim
      (fun _ ↦ abs_nonneg _)
      (fun k ↦ Finset.single_le_sum (f := fun j ↦ |e k j|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i))
  exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using habs_lim)

end ConvergenceHelpers

section Convergence

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Over `ℝ`, if `1 - G k * A → 0` as `k → ∞`, then `A` is invertible (`IsUnit A`). -/
theorem isUnit_of_tendsto_one_sub_mul_zero {A : Matrix n n ℝ} {G : ℕ → Matrix n n ℝ}
    (hlim : Tendsto (fun k ↦ 1 - G k * A) atTop (𝓝 0)) :
    IsUnit A := by
  have hmul_lim : Tendsto (fun k ↦ G k * A) atTop (𝓝 1) := by
    have hsub : Tendsto (fun k ↦ 1 - (1 - G k * A)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub hlim
    rw [sub_zero] at hsub
    exact hsub.congr fun k ↦ sub_sub_cancel 1 (G k * A)
  have hdet_lim : Tendsto (fun k ↦ (G k * A).det) atTop (𝓝 1) := by
    simpa only [Function.comp_def, id_eq, det_one] using
      (continuous_id.matrix_det.tendsto 1).comp hmul_lim
  obtain ⟨k, hk⟩ := (hdet_lim.eventually (lt_mem_nhds zero_lt_one)).exists
  have hprod : (G k).det * A.det ≠ 0 := by
    rw [← det_mul]
    exact hk.ne'
  exact A.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr (mul_ne_zero_iff.mp hprod).2)

/-- Over `ℝ`, if `A *ᵥ θ_star = b` and the left inversion residuals satisfy `1 - G k * A → 0`,
then `richardsonStepSeq A G b θ₀` converges to `θ_star` for every initial guess `θ₀`. -/
theorem tendsto_richardsonStepSeq_of_one_sub_mul_tendsto_zero {A : Matrix n n ℝ}
    {G : ℕ → Matrix n n ℝ} {b θ₀ θ_star : n → ℝ} (hsol : A *ᵥ θ_star = b)
    (hlim : Tendsto (fun k ↦ 1 - G k * A) atTop (𝓝 0)) :
    Tendsto (richardsonStepSeq A G b θ₀) atTop (𝓝 θ_star) := by
  rw [← tendsto_sub_nhds_zero_iff]
  exact tendsto_zero_of_step_mulVec (fun k ↦ richardsonStepSeq_succ_sub G hsol k) hlim

/-- Over `ℝ`, if `1 - G k * A → 0`, then `IsUnit A` and `richardsonStepSeq A G b θ₀` converges
to `A⁻¹ *ᵥ b` for every right-hand side `b` and initial guess `θ₀`. -/
theorem tendsto_richardsonStepSeq_inv_of_one_sub_mul_tendsto_zero {A : Matrix n n ℝ}
    {G : ℕ → Matrix n n ℝ} (b θ₀ : n → ℝ)
    (hlim : Tendsto (fun k ↦ 1 - G k * A) atTop (𝓝 0)) :
    IsUnit A ∧ Tendsto (richardsonStepSeq A G b θ₀) atTop (𝓝 (A⁻¹ *ᵥ b)) := by
  have hA : IsUnit A := isUnit_of_tendsto_one_sub_mul_zero hlim
  exact ⟨hA, tendsto_richardsonStepSeq_of_one_sub_mul_tendsto_zero
    (mulVec_inv_mulVec_of_isUnit hA b) hlim⟩

/-- Stationary preconditioned Richardson convergence over `ℝ`: if
`spectralRadius ℂ ((1 - G₀ * A).map Complex.ofRealHom) < 1`, then `IsUnit A` and
`richardsonStepSeq A (fun _ ↦ G₀) b θ₀` converges to `A⁻¹ *ᵥ b`. -/
theorem tendsto_richardsonStepSeq_of_spectralRadius_lt_one {A G₀ : Matrix n n ℝ}
    (b θ₀ : n → ℝ) (hrho : spectralRadius ℂ ((1 - G₀ * A).map Complex.ofRealHom) < 1) :
    IsUnit A ∧ Tendsto (richardsonStepSeq A (fun _ ↦ G₀) b θ₀) atTop (𝓝 (A⁻¹ *ᵥ b)) := by
  obtain ⟨hG₀, hA⟩ := isUnit_of_spectralRadius_one_sub_mul_lt_one hrho
  have hsplit := isMatrixSplitting_inv_sub A hG₀
  have hconv :
      ∀ b' x₀' : n → ℝ,
        Tendsto (fun k : ℕ ↦ (splittingStep G₀⁻¹ (G₀⁻¹ - A) b')^[k] x₀')
          atTop (𝓝 (A⁻¹ *ᵥ b')) := by
    rw [forall_tendsto_splittingStep_iterate_real_iff_spectralRadius_lt_one hsplit hA,
      splittingIterMatrix_inv_sub A hG₀]
    exact hrho
  refine ⟨hA, (hconv b θ₀).congr fun k ↦ ?_⟩
  exact (richardsonStepSeq_const_eq_iterate_splittingStep hG₀ b θ₀ k).symm

private lemma tendsto_richardsonStepSeq_of_one_sub_mul_eq_pow {A G₀ : Matrix n n ℝ}
    {G : ℕ → Matrix n n ℝ} {e : ℕ → ℕ} (b θ₀ : n → ℝ)
    (hrho : spectralRadius ℂ ((1 - G₀ * A).map Complex.ofRealHom) < 1)
    (hres : ∀ k, 1 - G k * A = (1 - G₀ * A) ^ (e k)) (he : Tendsto e atTop atTop) :
    IsUnit A ∧ Tendsto (richardsonStepSeq A G b θ₀) atTop (𝓝 (A⁻¹ *ᵥ b)) := by
  refine tendsto_richardsonStepSeq_inv_of_one_sub_mul_tendsto_zero b θ₀ ?_
  have hpow := tendsto_pow_comp_atTop_nhds_zero_of_spectralRadius_lt_one hrho he
  exact hpow.congr fun k ↦ (hres k).symm

/-- Richardson iteration preconditioned by second-order Newton-Schulz iterates
`secondOrderIter A G₀` over `ℝ`: if `spectralRadius ℂ ((1 - G₀ * A).map Complex.ofRealHom) < 1`,
then `IsUnit A` and `richardsonStepSeq A (secondOrderIter A G₀) b θ₀` converges to `A⁻¹ *ᵥ b`. -/
theorem tendsto_richardsonStepSeq_secondOrderIter {A G₀ : Matrix n n ℝ}
    (b θ₀ : n → ℝ) (hrho : spectralRadius ℂ ((1 - G₀ * A).map Complex.ofRealHom) < 1) :
    IsUnit A ∧
      Tendsto (richardsonStepSeq A (secondOrderIter A G₀) b θ₀) atTop (𝓝 (A⁻¹ *ᵥ b)) :=
  tendsto_richardsonStepSeq_of_one_sub_mul_eq_pow b θ₀ hrho
    (one_sub_secondOrderIter_mul A G₀) (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < 2))

/-- Richardson iteration preconditioned by order-`m` hyperpower Newton-Schulz iterates
`hyperpowerIter A m G₀` (`2 ≤ m`) over `ℝ`: if
`spectralRadius ℂ ((1 - G₀ * A).map Complex.ofRealHom) < 1`, then `IsUnit A` and
`richardsonStepSeq A (hyperpowerIter A m G₀) b θ₀` converges to `A⁻¹ *ᵥ b`. -/
theorem tendsto_richardsonStepSeq_hyperpowerIter {A G₀ : Matrix n n ℝ} {m : ℕ}
    (hm : 2 ≤ m) (b θ₀ : n → ℝ)
    (hrho : spectralRadius ℂ ((1 - G₀ * A).map Complex.ofRealHom) < 1) :
    IsUnit A ∧
      Tendsto (richardsonStepSeq A (hyperpowerIter A m G₀) b θ₀) atTop (𝓝 (A⁻¹ *ᵥ b)) :=
  tendsto_richardsonStepSeq_of_one_sub_mul_eq_pow b θ₀ hrho
    (one_sub_hyperpowerIter_mul A m G₀) (tendsto_pow_atTop_atTop_of_one_lt hm)

/-- Richardson iteration preconditioned by Durand iterates `durandIter A G₀` over `ℝ`: if
`spectralRadius ℂ ((1 - G₀ * A).map Complex.ofRealHom) < 1`, then `IsUnit A` and
`richardsonStepSeq A (durandIter A G₀) b θ₀` converges to `A⁻¹ *ᵥ b`. -/
theorem tendsto_richardsonStepSeq_durandIter {A G₀ : Matrix n n ℝ}
    (b θ₀ : n → ℝ) (hrho : spectralRadius ℂ ((1 - G₀ * A).map Complex.ofRealHom) < 1) :
    IsUnit A ∧
      Tendsto (richardsonStepSeq A (durandIter A G₀) b θ₀) atTop (𝓝 (A⁻¹ *ᵥ b)) :=
  tendsto_richardsonStepSeq_of_one_sub_mul_eq_pow b θ₀ hrho
    (one_sub_durandIter_mul A G₀) (tendsto_add_atTop_nat 1)

/-- Richardson iteration preconditioned by Durand iterates initialized at an order-`m` hyperpower
step `durandIter A (hyperpowerStep A m G₀)` (`1 ≤ m`) over `ℝ`: if
`spectralRadius ℂ ((1 - G₀ * A).map Complex.ofRealHom) < 1`, then `IsUnit A` and
`richardsonStepSeq A (durandIter A (hyperpowerStep A m G₀)) b θ₀` converges to `A⁻¹ *ᵥ b`. -/
theorem tendsto_richardsonStepSeq_durandIter_hyperpowerStep {A G₀ : Matrix n n ℝ} {m : ℕ}
    (hm : 1 ≤ m) (b θ₀ : n → ℝ)
    (hrho : spectralRadius ℂ ((1 - G₀ * A).map Complex.ofRealHom) < 1) :
    IsUnit A ∧
      Tendsto (richardsonStepSeq A (durandIter A (hyperpowerStep A m G₀)) b θ₀)
        atTop (𝓝 (A⁻¹ *ᵥ b)) :=
  tendsto_richardsonStepSeq_of_one_sub_mul_eq_pow b θ₀ hrho
    (one_sub_durandIter_hyperpowerStep_mul A G₀ m)
    (tendsto_atTop_atTop.mpr fun B ↦
      ⟨B, fun k hk ↦ le_trans hk (le_trans (Nat.le_succ k) (Nat.le_mul_of_pos_left _ hm))⟩)

end Convergence

/-! ### Stopped / frozen preconditioner schedule -/

section FrozenSeq

/-- Frozen sequence `k ↦ G (min k K)` that freezes updates of `G` after step `K`. -/
def frozenSeq {α : Type*} (G : ℕ → α) (K k : ℕ) : α :=
  G (min k K)

/-- Definitional expansion of `Matrix.frozenSeq`. -/
theorem frozenSeq_def {α : Type*} (G : ℕ → α) (K k : ℕ) :
    frozenSeq G K k = G (min k K) := rfl

/-- Before or at the freeze index `k ≤ K`, `Matrix.frozenSeq G K k` agrees with `G k`. -/
@[simp, grind =] theorem frozenSeq_of_le {α : Type*} (G : ℕ → α) {K k : ℕ} (hk : k ≤ K) :
    frozenSeq G K k = G k := by
  simp [frozenSeq_def, min_eq_left hk]

/-- At or after the freeze index `K ≤ k`, `Matrix.frozenSeq G K k` stays at `G K`. -/
@[simp, grind =] theorem frozenSeq_of_ge {α : Type*} (G : ℕ → α) {K k : ℕ} (hK : K ≤ k) :
    frozenSeq G K k = G K := by
  simp [frozenSeq_def, min_eq_right hK]

/-- Freezing a constant sequence returns that constant. -/
@[simp] theorem frozenSeq_const {α : Type*} (x : α) (K k : ℕ) :
    frozenSeq (fun _ ↦ x) K k = x := rfl

/-- Up to step `K`, `Matrix.richardsonStepSeq` with `frozenSeq G K` agrees with the unfrozen
sequence `G`. -/
theorem richardsonStepSeq_frozenSeq_of_le {n R : Type*} [Fintype n] [Ring R]
    (A : Matrix n n R) (G : ℕ → Matrix n n R) (b θ₀ : n → R) {K k : ℕ} (hk : k ≤ K) :
    richardsonStepSeq A (frozenSeq G K) b θ₀ k = richardsonStepSeq A G b θ₀ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [richardsonStepSeq_succ, richardsonStepSeq_succ, frozenSeq_of_le G hk,
      ih (Nat.le_of_succ_le hk)]

/-- Exact post-freeze error power formula: if `A *ᵥ θ_star = b`, then for every `t : ℕ`,
`richardsonStepSeq A (frozenSeq G K) b θ₀ (K + t) - θ_star =
  (1 - G K * A) ^ t *ᵥ (richardsonStepSeq A (frozenSeq G K) b θ₀ K - θ_star)`. -/
theorem richardsonStepSeq_frozenSeq_add {n R : Type*} [Fintype n] [DecidableEq n] [Ring R]
    (G : ℕ → Matrix n n R) {A : Matrix n n R} {b θ₀ θ_star : n → R}
    (hsol : A *ᵥ θ_star = b) (K t : ℕ) :
    richardsonStepSeq A (frozenSeq G K) b θ₀ (K + t) - θ_star =
      (1 - G K * A) ^ t *ᵥ (richardsonStepSeq A (frozenSeq G K) b θ₀ K - θ_star) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [← add_assoc, richardsonStepSeq_succ_sub (frozenSeq G K) hsol,
      frozenSeq_of_ge G (by omega), ih, mulVec_mulVec, ← pow_succ']

/-- Post-freeze error power formula relative to `A⁻¹ *ᵥ b` when `IsUnit A`. -/
theorem richardsonStepSeq_frozenSeq_add_inv {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] {A : Matrix n n R} (G : ℕ → Matrix n n R) (hA : IsUnit A)
    (b θ₀ : n → R) (K t : ℕ) :
    richardsonStepSeq A (frozenSeq G K) b θ₀ (K + t) - A⁻¹ *ᵥ b =
      (1 - G K * A) ^ t *ᵥ (richardsonStepSeq A (frozenSeq G K) b θ₀ K - A⁻¹ *ᵥ b) :=
  richardsonStepSeq_frozenSeq_add G (mulVec_inv_mulVec_of_isUnit hA b) K t

/-- Convergence of `Matrix.richardsonStepSeq` with a frozen preconditioner `frozenSeq G K`: if the
frozen residual satisfies `spectralRadius ℂ ((1 - G K * A).map Complex.ofRealHom) < 1`, then
`IsUnit A` and `richardsonStepSeq A (frozenSeq G K) b θ₀` converges to `A⁻¹ *ᵥ b`. -/
theorem tendsto_richardsonStepSeq_frozenSeq {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (G : ℕ → Matrix n n ℝ) (b θ₀ : n → ℝ) (K : ℕ)
    (hrho : spectralRadius ℂ ((1 - G K * A).map Complex.ofRealHom) < 1) :
    IsUnit A ∧
      Tendsto (richardsonStepSeq A (frozenSeq G K) b θ₀) atTop (𝓝 (A⁻¹ *ᵥ b)) := by
  have hA : IsUnit A := (isUnit_of_spectralRadius_one_sub_mul_lt_one hrho).2
  refine ⟨hA, ?_⟩
  rw [← tendsto_sub_nhds_zero_iff, ← tendsto_add_atTop_iff_nat K]
  set e₀ : n → ℝ := richardsonStepSeq A (frozenSeq G K) b θ₀ K - A⁻¹ *ᵥ b
  have hpow : Tendsto (fun t : ℕ ↦ (1 - G K * A) ^ t) atTop (𝓝 0) :=
    tendsto_pow_comp_atTop_nhds_zero_of_spectralRadius_lt_one hrho tendsto_id
  have hcont : Continuous (fun M : Matrix n n ℝ ↦ M *ᵥ e₀) :=
    continuous_id.matrix_mulVec continuous_const
  have hmul : Tendsto (fun t : ℕ ↦ (1 - G K * A) ^ t *ᵥ e₀) atTop (𝓝 0) := by
    simpa only [Function.comp_def, zero_mulVec] using (hcont.tendsto 0).comp hpow
  exact hmul.congr fun t ↦ by
    rw [← richardsonStepSeq_frozenSeq_add_inv G hA b θ₀ K t, add_comm t K]

private lemma spectralRadius_pow_map_ofReal_lt_one {n : Type*} [Fintype n] [DecidableEq n]
    {F : Matrix n n ℝ} {p : ℕ} (hp : 1 ≤ p)
    (hrho : spectralRadius ℂ (F.map Complex.ofRealHom) < 1) :
    spectralRadius ℂ ((F ^ p).map Complex.ofRealHom) < 1 := by
  have hpow : (F ^ p).map Complex.ofRealHom = (F.map Complex.ofRealHom) ^ p :=
    map_pow Complex.ofRealHom.mapMatrix F p
  rw [hpow]
  refine (tendsto_pow_atTop_nhds_zero_iff_spectralRadius_lt_one _).mp ?_
  have hmul : Tendsto (fun k : ℕ ↦ p * k) atTop atTop :=
    tendsto_atTop_atTop.mpr fun B ↦ ⟨B, fun k hk ↦ le_trans hk (Nat.le_mul_of_pos_left k hp)⟩
  exact (tendsto_pow_comp_atTop_nhds_zero_of_spectralRadius_lt_one_complex hrho hmul).congr
    fun k ↦ pow_mul _ p k

/-- Convergence of `Matrix.richardsonStepSeq` with a frozen second-order Newton-Schulz
preconditioner `frozenSeq (secondOrderIter A G₀) K` for any freeze index `K : ℕ`. -/
theorem tendsto_richardsonStepSeq_frozenSeq_secondOrderIter {n : Type*} [Fintype n]
    [DecidableEq n] {A G₀ : Matrix n n ℝ} (b θ₀ : n → ℝ) (K : ℕ)
    (hrho : spectralRadius ℂ ((1 - G₀ * A).map Complex.ofRealHom) < 1) :
    IsUnit A ∧
      Tendsto (richardsonStepSeq A (frozenSeq (secondOrderIter A G₀) K) b θ₀)
        atTop (𝓝 (A⁻¹ *ᵥ b)) := by
  refine tendsto_richardsonStepSeq_frozenSeq (secondOrderIter A G₀) b θ₀ K ?_
  rw [one_sub_secondOrderIter_mul]
  exact spectralRadius_pow_map_ofReal_lt_one Nat.one_le_two_pow hrho

/-- Convergence of `Matrix.richardsonStepSeq` with a frozen hyperpower Newton-Schulz
preconditioner `frozenSeq (hyperpowerIter A m G₀) K` (`2 ≤ m`) for any freeze index `K : ℕ`. -/
theorem tendsto_richardsonStepSeq_frozenSeq_hyperpowerIter {n : Type*} [Fintype n]
    [DecidableEq n] {A G₀ : Matrix n n ℝ} {m : ℕ} (hm : 2 ≤ m) (b θ₀ : n → ℝ) (K : ℕ)
    (hrho : spectralRadius ℂ ((1 - G₀ * A).map Complex.ofRealHom) < 1) :
    IsUnit A ∧
      Tendsto (richardsonStepSeq A (frozenSeq (hyperpowerIter A m G₀) K) b θ₀)
        atTop (𝓝 (A⁻¹ *ᵥ b)) := by
  refine tendsto_richardsonStepSeq_frozenSeq (hyperpowerIter A m G₀) b θ₀ K ?_
  rw [one_sub_hyperpowerIter_mul]
  exact spectralRadius_pow_map_ofReal_lt_one (Nat.one_le_pow K m (by omega)) hrho

/-- Convergence of `Matrix.richardsonStepSeq` with a frozen Durand preconditioner
`frozenSeq (durandIter A G₀) K` for any freeze index `K : ℕ`. -/
theorem tendsto_richardsonStepSeq_frozenSeq_durandIter {n : Type*} [Fintype n] [DecidableEq n]
    {A G₀ : Matrix n n ℝ} (b θ₀ : n → ℝ) (K : ℕ)
    (hrho : spectralRadius ℂ ((1 - G₀ * A).map Complex.ofRealHom) < 1) :
    IsUnit A ∧
      Tendsto (richardsonStepSeq A (frozenSeq (durandIter A G₀) K) b θ₀)
        atTop (𝓝 (A⁻¹ *ᵥ b)) := by
  refine tendsto_richardsonStepSeq_frozenSeq (durandIter A G₀) b θ₀ K ?_
  rw [one_sub_durandIter_mul]
  exact spectralRadius_pow_map_ofReal_lt_one (Nat.succ_pos K) hrho

/-- Convergence of `Matrix.richardsonStepSeq` with a frozen preconditioned Durand schedule
`frozenSeq (durandIter A (hyperpowerStep A m G₀)) K` (`1 ≤ m`) for any freeze index `K : ℕ`. -/
theorem tendsto_richardsonStepSeq_frozenSeq_durandIter_hyperpowerStep {n : Type*} [Fintype n]
    [DecidableEq n] {A G₀ : Matrix n n ℝ} {m : ℕ} (hm : 1 ≤ m) (b θ₀ : n → ℝ) (K : ℕ)
    (hrho : spectralRadius ℂ ((1 - G₀ * A).map Complex.ofRealHom) < 1) :
    IsUnit A ∧
      Tendsto (richardsonStepSeq A (frozenSeq (durandIter A (hyperpowerStep A m G₀)) K) b θ₀)
        atTop (𝓝 (A⁻¹ *ᵥ b)) := by
  refine tendsto_richardsonStepSeq_frozenSeq (durandIter A (hyperpowerStep A m G₀)) b θ₀ K ?_
  rw [one_sub_durandIter_hyperpowerStep_mul]
  exact spectralRadius_pow_map_ofReal_lt_one (Nat.mul_pos hm (Nat.succ_pos K)) hrho

end FrozenSeq

/-! ### Concrete `Fin 2` witnesses and Eq  discrepancy check -/

section Witnesses

/-- **Lagged-index Richardson residual counterexample**: for the `2 × 2` SPD matrix
`A = diagonal ![2, 1]`, initial preconditioner `G₀ = (1 / 4 : ℝ) • 1` with
`spectralRadius ℂ ((1 - G₀ * A).map Complex.ofRealHom) < 1`, `G := secondOrderIter A G₀`,
`b = ![1, 1]`, and `θ₀ = ![1, 0]`, step `k = 1` satisfies
`richardsonStepSeq A G b θ₀ 1 = (1 - G 1 * A) *ᵥ θ₀ + G 1 *ᵥ b`, whereas the lagged-index
expression `(1 - G 0 * A) *ᵥ θ₀ + G 1 *ᵥ b` differs from
`richardsonMatrixStep A (G 1) b θ₀`. -/
theorem exists_posDef_richardson_printed_riri_ne_fin_two :
    ∃ (A G₀ : Matrix (Fin 2) (Fin 2) ℝ) (b θ₀ : Fin 2 → ℝ),
      let G := secondOrderIter A G₀
      A.PosDef ∧
        spectralRadius ℂ ((1 - G₀ * A).map Complex.ofRealHom) < 1 ∧
        richardsonStepSeq A G b θ₀ 1 = (1 - G 1 * A) *ᵥ θ₀ + G 1 *ᵥ b ∧
        richardsonMatrixStep A (G 1) b θ₀ ≠ (1 - G 0 * A) *ᵥ θ₀ + G 1 *ᵥ b := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![2, 1]
  let G₀ : Matrix (Fin 2) (Fin 2) ℝ := (1 / 4 : ℝ) • 1
  let b : Fin 2 → ℝ := ![1, 1]
  let θ₀ : Fin 2 → ℝ := ![1, 0]
  let G : ℕ → Matrix (Fin 2) (Fin 2) ℝ := secondOrderIter A G₀
  have hpd : A.PosDef := PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hrho : spectralRadius ℂ ((1 - G₀ * A).map Complex.ofRealHom) < 1 := by
    rw [show (1 - G₀ * A).map Complex.ofRealHom = (1 - G₀ * A).map Complex.ofReal from rfl,
      spectralRadius_lt_one_iff_forall_eigenvalue_norm_lt_one]
    intro μ v hv hMv
    by_cases hv0 : v 0 = 0
    · have hv1 : v 1 ≠ 0 := fun hzero ↦ hv (by ext i; fin_cases i <;> simp [hv0, hzero])
      have hμ : μ = (3 / 4 : ℂ) := by
        have hr := congrFun hMv 1
        simp [A, G₀, mulVec, dotProduct, Fin.sum_univ_two, hv1] at hr
        norm_num [hr.symm]
      rw [hμ]
      norm_num
    · have hμ : μ = (1 / 2 : ℂ) := by
        have hr := congrFun hMv 0
        simp [A, G₀, mulVec, dotProduct, Fin.sum_univ_two, hv0] at hr
        norm_num [hr.symm]
      rw [hμ]
      norm_num
  have hrep : richardsonStepSeq A G b θ₀ 1 = (1 - G 1 * A) *ᵥ θ₀ + G 1 *ᵥ b := by
    rw [richardsonStepSeq_succ_eq_one_sub_mulVec_add, richardsonStepSeq_zero]
  have hne : richardsonMatrixStep A (G 1) b θ₀ ≠ (1 - G 0 * A) *ᵥ θ₀ + G 1 *ᵥ b := by
    rw [richardsonMatrixStep_eq_one_sub_mulVec_add]
    intro heq
    have h0 := congrFun heq 0
    simp only [Pi.add_apply] at h0
    have hres0 : ((1 - G 0 * A) *ᵥ θ₀) 0 = 1 / 2 := by
      simp [G, A, G₀, θ₀, secondOrderIter_zero, mulVec, dotProduct, Fin.sum_univ_two]
      norm_num
    have hres1 : ((1 - G 1 * A) *ᵥ θ₀) 0 = 1 / 4 := by
      rw [show G 1 = secondOrderIter A G₀ 1 from rfl, one_sub_secondOrderIter_mul]
      simp [A, G₀, θ₀, sq, mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two]
      norm_num
    linarith
  exact ⟨A, G₀, b, θ₀, hpd, hrho, hrep, hne⟩

/-- **Concrete non-commuting `Fin 2` Richardson convergence witness**: for `A = [[2, 1], [0, 1]]`
and `G₀ = [[1 / 2, 1], [0, 1 / 2]]`, we have `G₀ * A ≠ A * G₀`, both left and right residuals
have spectral radius `< 1`, `A` is invertible, and for all `b, θ₀ : Fin 2 → ℝ`, stationary,
second-order Newton-Schulz, cubic hyperpower, Durand, hyperpower-preconditioned Durand, and
frozen preconditioned Richardson iterations all converge to `A⁻¹ *ᵥ b`. -/
theorem exists_noncomm_richardson_converges_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ match i, j with | 0, 0 => 2 | 0, 1 => 1 | 1, 0 => 0 | 1, 1 => 1
    let G₀ : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ match i, j with | 0, 0 => 1 / 2 | 0, 1 => 1 | 1, 0 => 0 | 1, 1 => 1 / 2
    G₀ * A ≠ A * G₀ ∧
      spectralRadius ℂ ((1 - G₀ * A).map Complex.ofRealHom) < 1 ∧
      spectralRadius ℂ ((1 - A * G₀).map Complex.ofRealHom) < 1 ∧
      IsUnit A ∧
      ∀ b θ₀ : Fin 2 → ℝ,
        Tendsto (richardsonStepSeq A (fun _ ↦ G₀) b θ₀) atTop (𝓝 (A⁻¹ *ᵥ b)) ∧
        Tendsto (richardsonStepSeq A (secondOrderIter A G₀) b θ₀) atTop (𝓝 (A⁻¹ *ᵥ b)) ∧
        Tendsto (richardsonStepSeq A (hyperpowerIter A 3 G₀) b θ₀) atTop (𝓝 (A⁻¹ *ᵥ b)) ∧
        Tendsto (richardsonStepSeq A (durandIter A G₀) b θ₀) atTop (𝓝 (A⁻¹ *ᵥ b)) ∧
        Tendsto (richardsonStepSeq A (durandIter A (hyperpowerStep A 2 G₀)) b θ₀)
          atTop (𝓝 (A⁻¹ *ᵥ b)) ∧
        Tendsto (richardsonStepSeq A (frozenSeq (secondOrderIter A G₀) 2) b θ₀)
          atTop (𝓝 (A⁻¹ *ᵥ b)) ∧
        Tendsto (richardsonStepSeq A (frozenSeq (hyperpowerIter A 3 G₀) 2) b θ₀)
          atTop (𝓝 (A⁻¹ *ᵥ b)) ∧
        Tendsto (richardsonStepSeq A (frozenSeq (durandIter A G₀) 2) b θ₀)
          atTop (𝓝 (A⁻¹ *ᵥ b)) := by
  dsimp only
  obtain ⟨hne, hrhoL, hrhoR, hA, -⟩ := exists_noncomm_newtonSchulz_converges_fin_two
  refine ⟨hne, hrhoL, hrhoR, hA, fun b θ₀ ↦ ?_⟩
  exact ⟨(tendsto_richardsonStepSeq_of_spectralRadius_lt_one b θ₀ hrhoL).2,
    (tendsto_richardsonStepSeq_secondOrderIter b θ₀ hrhoL).2,
    (tendsto_richardsonStepSeq_hyperpowerIter (by decide : 2 ≤ 3) b θ₀ hrhoL).2,
    (tendsto_richardsonStepSeq_durandIter b θ₀ hrhoL).2,
    (tendsto_richardsonStepSeq_durandIter_hyperpowerStep (by decide : 1 ≤ 2) b θ₀ hrhoL).2,
    (tendsto_richardsonStepSeq_frozenSeq_secondOrderIter b θ₀ 2 hrhoL).2,
    (tendsto_richardsonStepSeq_frozenSeq_hyperpowerIter (by decide : 2 ≤ 3) b θ₀ 2 hrhoL).2,
    (tendsto_richardsonStepSeq_frozenSeq_durandIter b θ₀ 2 hrhoL).2⟩

end Witnesses

end Papers.arxiv_2208_04068
