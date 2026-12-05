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
public import PaperLib.NumericalAnalysis.LinearAlgebra.BenIsrael
public import PaperLib.NumericalAnalysis.LinearAlgebra.Splitting

import PaperLib.NumericalAnalysis.SaddlePoint.Spectral

/-!
# Newton-Schulz, Hyperpower, and Durand Iterative Matrix Inversion

Formalization of Sections 2.1, 2.2, and 2.3 of Alexander Stotsky, *Systematic Review of
Newton-Schulz Iterations with Unified Factorizations : Integration in the Richardson Method and
Application to Robust Failure Detection in Electrical Networks* (arXiv:2208.04068 (2022-08-08),
`Review_Stotsky_1.tex`):

1. **Spectral-radius nonsingularity and convergence primitives**:
   from `spectralRadius ℂ ((1 - G₀ * A).map Complex.ofRealHom) < 1` (or the right-residual
   counterpart), both `G₀` and `A` are invertible (`IsUnit G₀ ∧ IsUnit A`), powers `F₀ ^ (e k)`
   along any `e : ℕ → ℕ` with `Tendsto e atTop atTop` converge entrywise to `0`, and vanishing
   left or right residuals imply convergence of the matrix iterates to `A⁻¹`.
2. **Second-order Newton-Schulz iterations (Section 2.1)**:
   left-residual step `Matrix.secondOrderStep`, right-residual step `Matrix.secondOrderRightStep`,
   coincidence with `Matrix.benIsraelStep`, quadratic residual squaring, doubly-exponential error
   identities `1 - secondOrderIter A G₀ k * A = (1 - G₀ * A) ^ (2 ^ k)` and
   `1 - A * secondOrderRightIter A G₀ k = (1 - A * G₀) ^ (2 ^ k)`, and convergence to `A⁻¹`.
3. **High-order hyperpower Newton-Schulz iterations (Section 2.2)**:
   left- and right-residual hyperpower steps `Matrix.hyperpowerStep` and
   `Matrix.hyperpowerRightStep`, Petryshyn decomposition (`Matrix.hyperpowerStep_eq_petryshyn`),
   exact `m`-th power residual laws, `m ^ k` iterate error formulas, and convergence for `2 ≤ m`.
4. **Durand iterations and power-series preconditioning (Section 2.3)**:
   stationary splitting identity `A⁻¹ = (1 - G₀ * A) * A⁻¹ + G₀`, Durand recurrence
   `Matrix.durandIter`, linear error propagation `durandIter A G₀ k - A⁻¹ = F₀ ^ k * (G₀ - A⁻¹)`,
   residual power identity `1 - durandIter A G₀ k * A = (1 - G₀ * A) ^ (k + 1)`, partial-sum
   representation, convergence to `A⁻¹`, and convergence under initial `hyperpowerStep`
   preconditioning.

## Main declarations

- **Nonsingularity & convergence primitives**:
  `Papers.arxiv_2208_04068.isUnit_of_spectralRadius_one_sub_mul_lt_one_complex`,
  `Papers.arxiv_2208_04068.isUnit_of_spectralRadius_one_sub_mul_lt_one`,
  `Papers.arxiv_2208_04068.isUnit_of_spectralRadius_one_sub_mul_lt_one_right`,
  `Papers.arxiv_2208_04068.tendsto_pow_comp_atTop_nhds_zero_of_spectralRadius_lt_one_complex`,
  `Papers.arxiv_2208_04068.tendsto_pow_comp_atTop_nhds_zero_of_spectralRadius_lt_one`,
  `Papers.arxiv_2208_04068.tendsto_of_one_sub_mul_tendsto_zero`,
  `Papers.arxiv_2208_04068.tendsto_of_one_sub_mul_tendsto_zero_right`.
- **Second-order Newton-Schulz (Section 2.1)**:
  `Papers.arxiv_2208_04068.secondOrderStep`,
  `Papers.arxiv_2208_04068.secondOrderStep_eq_benIsraelStep`,
  `Papers.arxiv_2208_04068.one_sub_secondOrderStep_mul`,
  `Papers.arxiv_2208_04068.secondOrderIter`,
  `Papers.arxiv_2208_04068.one_sub_secondOrderIter_mul`,
  `Papers.arxiv_2208_04068.tendsto_secondOrderIter_inv`,
  `Papers.arxiv_2208_04068.secondOrderRightStep`,
  `Papers.arxiv_2208_04068.secondOrderRightStep_eq_benIsraelStep`,
  `Papers.arxiv_2208_04068.one_sub_mul_secondOrderRightStep`,
  `Papers.arxiv_2208_04068.secondOrderRightIter`,
  `Papers.arxiv_2208_04068.one_sub_mul_secondOrderRightIter`,
  `Papers.arxiv_2208_04068.tendsto_secondOrderRightIter_inv`.
- **High-order hyperpower Newton-Schulz (Section 2.2)**:
  `Papers.arxiv_2208_04068.hyperpowerStep`,
  `Papers.arxiv_2208_04068.hyperpowerStep_two`,
  `Papers.arxiv_2208_04068.hyperpowerStep_eq_petryshyn`,
  `Papers.arxiv_2208_04068.one_sub_hyperpowerStep_mul`,
  `Papers.arxiv_2208_04068.hyperpowerIter`,
  `Papers.arxiv_2208_04068.one_sub_hyperpowerIter_mul`,
  `Papers.arxiv_2208_04068.tendsto_hyperpowerIter_inv`,
  `Papers.arxiv_2208_04068.hyperpowerRightStep`,
  `Papers.arxiv_2208_04068.hyperpowerRightStep_two`,
  `Papers.arxiv_2208_04068.one_sub_mul_hyperpowerRightStep`,
  `Papers.arxiv_2208_04068.hyperpowerRightIter`,
  `Papers.arxiv_2208_04068.one_sub_mul_hyperpowerRightIter`,
  `Papers.arxiv_2208_04068.tendsto_hyperpowerRightIter_inv`.
- **Durand iterations & preconditioning (Section 2.3)**:
  `Papers.arxiv_2208_04068.inv_eq_one_sub_mul_inv_add`,
  `Papers.arxiv_2208_04068.durandIter`,
  `Papers.arxiv_2208_04068.durandIter_succ_sub_inv`,
  `Papers.arxiv_2208_04068.durandIter_sub_inv`,
  `Papers.arxiv_2208_04068.one_sub_durandIter_mul`,
  `Papers.arxiv_2208_04068.durandIter_eq_sum`,
  `Papers.arxiv_2208_04068.durandIter_eq_hyperpowerStep`,
  `Papers.arxiv_2208_04068.tendsto_durandIter_inv`,
  `Papers.arxiv_2208_04068.one_sub_durandIter_hyperpowerStep_mul`,
  `Papers.arxiv_2208_04068.spectralRadius_one_sub_hyperpowerStep_mul_lt_one`,
  `Papers.arxiv_2208_04068.tendsto_durandIter_hyperpowerStep_inv`,
  `Papers.arxiv_2208_04068.exists_noncomm_newtonSchulz_converges_fin_two`.

## Source correspondence

- `Review_Stotsky_1.tex`:
  - Section 2.1 (, –, line 293):
    `secondOrderStep`, `secondOrderStep_eq_benIsraelStep`, `one_sub_secondOrderStep_mul`,
    `secondOrderIter`, `one_sub_secondOrderIter_mul`, `tendsto_secondOrderIter_inv`,
    `secondOrderRightStep`, `secondOrderRightStep_eq_benIsraelStep`,
    `one_sub_mul_secondOrderRightStep`, `secondOrderRightIter`, `one_sub_mul_secondOrderRightIter`,
    `tendsto_secondOrderRightIter_inv`.
  - Section 2.2:
    `hyperpowerStep`, `hyperpowerStep_two`, `hyperpowerStep_eq_petryshyn`,
    `one_sub_hyperpowerStep_mul`, `hyperpowerIter`, `one_sub_hyperpowerIter_mul`,
    `tendsto_hyperpowerIter_inv`, `hyperpowerRightStep`, `hyperpowerRightStep_two`,
    `one_sub_mul_hyperpowerRightStep`, `hyperpowerRightIter`, `one_sub_mul_hyperpowerRightIter`,
    `tendsto_hyperpowerRightIter_inv`.
  - Section 2.3 (, , , ,
    lines 332–354):
    `inv_eq_one_sub_mul_inv_add`, `durandIter`, `durandIter_succ_sub_inv`, `durandIter_sub_inv`,
    `one_sub_durandIter_mul`, `durandIter_eq_sum`, `durandIter_eq_hyperpowerStep`,
    `tendsto_durandIter_inv`, `one_sub_durandIter_hyperpowerStep_mul`,
    `spectralRadius_one_sub_hyperpowerStep_mul_lt_one`, `tendsto_durandIter_hyperpowerStep_inv`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Matrix
open scoped Topology

namespace Papers.arxiv_2208_04068

/-! ### Spectral-radius nonsingularity and convergence primitives -/

section SpectralPrimitives

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma isUnit_both_of_isUnit_one_sub_mul {K : Type*} [Field K] {G₀ A : Matrix n n K}
    (hunit : IsUnit (1 - (1 - G₀ * A))) : IsUnit G₀ ∧ IsUnit A := by
  have hmul : IsUnit (G₀ * A) := by
    rwa [sub_sub_cancel] at hunit
  have hdet : G₀.det * A.det ≠ 0 := by
    rw [← det_mul]
    exact isUnit_iff_ne_zero.mp ((G₀ * A).isUnit_iff_isUnit_det.mp hmul)
  obtain ⟨hG₀, hA⟩ := mul_ne_zero_iff.mp hdet
  exact ⟨G₀.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hG₀),
    A.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hA)⟩

/-- Over `ℂ`, if the residual `1 - G₀ * A` has spectral radius strictly less than `1`, then both
`G₀` and `A` are invertible (`IsUnit G₀ ∧ IsUnit A`). -/
theorem isUnit_of_spectralRadius_one_sub_mul_lt_one_complex {G₀ A : Matrix n n ℂ}
    (hrho : spectralRadius ℂ (1 - G₀ * A) < 1) :
    IsUnit G₀ ∧ IsUnit A := by
  have hres : (1 : ℂ) ∈ resolventSet ℂ (1 - G₀ * A) :=
    spectrum.mem_resolventSet_of_spectralRadius_lt (by simpa using hrho)
  have hunit : IsUnit (1 - (1 - G₀ * A)) := by
    simpa [resolventSet, Algebra.algebraMap_eq_smul_one] using hres
  exact isUnit_both_of_isUnit_one_sub_mul hunit

/-- Over `ℝ`, if the complexified residual `(1 - G₀ * A).map Complex.ofRealHom` has spectral
radius strictly less than `1`, then both `G₀` and `A` are invertible (`IsUnit G₀ ∧ IsUnit A`). -/
theorem isUnit_of_spectralRadius_one_sub_mul_lt_one {G₀ A : Matrix n n ℝ}
    (hrho : spectralRadius ℂ ((1 - G₀ * A).map Complex.ofRealHom) < 1) :
    IsUnit G₀ ∧ IsUnit A := by
  have hmap : (1 - G₀ * A).map Complex.ofRealHom =
      1 - G₀.map Complex.ofRealHom * A.map Complex.ofRealHom := by
    rw [show (1 - G₀ * A).map Complex.ofRealHom =
        Complex.ofRealHom.mapMatrix (1 - G₀ * A) from rfl,
      map_sub, map_one, map_mul]
    rfl
  rw [hmap] at hrho
  obtain ⟨hGℂ, hAℂ⟩ := isUnit_of_spectralRadius_one_sub_mul_lt_one_complex hrho
  exact ⟨isUnit_map_ofReal_iff.mp hGℂ, isUnit_map_ofReal_iff.mp hAℂ⟩

/-- Right-residual variant of `Matrix.isUnit_of_spectralRadius_one_sub_mul_lt_one`: if
`spectralRadius ℂ ((1 - A * G₀).map Complex.ofRealHom) < 1`, then `IsUnit G₀ ∧ IsUnit A`. -/
theorem isUnit_of_spectralRadius_one_sub_mul_lt_one_right {A G₀ : Matrix n n ℝ}
    (hrho : spectralRadius ℂ ((1 - A * G₀).map Complex.ofRealHom) < 1) :
    IsUnit G₀ ∧ IsUnit A :=
  (isUnit_of_spectralRadius_one_sub_mul_lt_one hrho).symm

/-- Over `ℂ`, if `spectralRadius ℂ F₀ < 1` and `Tendsto e atTop atTop`, then `F₀ ^ (e k) → 0`
as `k → ∞`. -/
theorem tendsto_pow_comp_atTop_nhds_zero_of_spectralRadius_lt_one_complex {F₀ : Matrix n n ℂ}
    {e : ℕ → ℕ} (hrho : spectralRadius ℂ F₀ < 1) (he : Tendsto e atTop atTop) :
    Tendsto (fun k ↦ F₀ ^ (e k)) atTop (𝓝 0) :=
  ((tendsto_pow_atTop_nhds_zero_iff_spectralRadius_lt_one F₀).mpr hrho).comp he

/-- Over `ℝ`, if `spectralRadius ℂ (F₀.map Complex.ofRealHom) < 1` and `Tendsto e atTop atTop`,
then `F₀ ^ (e k) → 0` entrywise in `Matrix n n ℝ` as `k → ∞`. -/
theorem tendsto_pow_comp_atTop_nhds_zero_of_spectralRadius_lt_one {F₀ : Matrix n n ℝ}
    {e : ℕ → ℕ} (hrho : spectralRadius ℂ (F₀.map Complex.ofRealHom) < 1)
    (he : Tendsto e atTop atTop) :
    Tendsto (fun k ↦ F₀ ^ (e k)) atTop (𝓝 0) := by
  have hℂ : Tendsto (fun k ↦ (F₀.map Complex.ofRealHom) ^ (e k)) atTop (𝓝 0) :=
    tendsto_pow_comp_atTop_nhds_zero_of_spectralRadius_lt_one_complex hrho he
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  have hcoord : Tendsto (fun k ↦ ((F₀.map Complex.ofRealHom) ^ (e k)) i j) atTop (𝓝 0) :=
    ((continuous_apply_apply i j).tendsto 0).comp hℂ
  have hre : Tendsto (fun k ↦ (((F₀.map Complex.ofRealHom) ^ (e k)) i j).re) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Complex.zero_re] using
      (Complex.continuous_re.tendsto 0).comp hcoord
  refine hre.congr fun k ↦ ?_
  have hpow : (F₀.map Complex.ofRealHom) ^ (e k) = (F₀ ^ (e k)).map Complex.ofRealHom :=
    (map_pow Complex.ofRealHom.mapMatrix F₀ (e k)).symm
  rw [hpow, map_apply, Complex.ofRealHom_eq_coe, Complex.ofReal_re]

end SpectralPrimitives

section ResidualConvergence

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R] [TopologicalSpace R]
  [IsTopologicalRing R]

/-- If `IsUnit A` and the left residual `1 - G k * A` tends to `0`, then `G` tends to `A⁻¹`. -/
theorem tendsto_of_one_sub_mul_tendsto_zero {A : Matrix n n R} {G : ℕ → Matrix n n R}
    (hA : IsUnit A) (hlim : Tendsto (fun k ↦ 1 - G k * A) atTop (𝓝 0)) :
    Tendsto G atTop (𝓝 A⁻¹) := by
  have hdet : IsUnit A.det := A.isUnit_iff_isUnit_det.mp hA
  have hG : ∀ k, (1 - (1 - G k * A)) * A⁻¹ = G k := fun k ↦ by
    rw [sub_sub_cancel, Matrix.mul_assoc, mul_nonsing_inv A hdet, Matrix.mul_one]
  have hcomp : Tendsto (fun k ↦ (1 - (1 - G k * A)) * A⁻¹) atTop (𝓝 ((1 - 0) * A⁻¹)) :=
    (tendsto_const_nhds.sub hlim).mul_const A⁻¹
  rw [sub_zero, Matrix.one_mul] at hcomp
  exact hcomp.congr hG

/-- If `IsUnit A` and the right residual `1 - A * G k` tends to `0`, then `G` tends to `A⁻¹`. -/
theorem tendsto_of_one_sub_mul_tendsto_zero_right {A : Matrix n n R} {G : ℕ → Matrix n n R}
    (hA : IsUnit A) (hlim : Tendsto (fun k ↦ 1 - A * G k) atTop (𝓝 0)) :
    Tendsto G atTop (𝓝 A⁻¹) := by
  have hdet : IsUnit A.det := A.isUnit_iff_isUnit_det.mp hA
  have hG : ∀ k, A⁻¹ * (1 - (1 - A * G k)) = G k := fun k ↦ by
    rw [sub_sub_cancel, ← Matrix.mul_assoc, nonsing_inv_mul A hdet, Matrix.one_mul]
  have hcomp : Tendsto (fun k ↦ A⁻¹ * (1 - (1 - A * G k))) atTop (𝓝 (A⁻¹ * (1 - 0))) :=
    (tendsto_const_nhds.sub hlim).const_mul A⁻¹
  rw [sub_zero, Matrix.mul_one] at hcomp
  exact hcomp.congr hG

end ResidualConvergence

/-! ### Section 2.1: Second-order Newton-Schulz iterations -/

section SecondOrderRing

variable {n R : Type*} [Fintype n] [DecidableEq n] [Ring R]

/-- One left-residual second-order Newton-Schulz step `G + (1 - G * A) * G` for refining an
approximate inverse `G` of `A`. -/
def secondOrderStep (A G : Matrix n n R) : Matrix n n R :=
  G + (1 - G * A) * G

/-- Definitional expansion of `Matrix.secondOrderStep`. -/
theorem secondOrderStep_def (A G : Matrix n n R) :
    secondOrderStep A G = G + (1 - G * A) * G := rfl

/-- Applying `Matrix.secondOrderStep` to the zero matrix yields `0`. -/
@[simp, grind =] theorem secondOrderStep_zero_right (A : Matrix n n R) :
    secondOrderStep A 0 = 0 := by
  simp [secondOrderStep_def]

/-- Applying `Matrix.secondOrderStep` with `A = 0` doubles `G`. -/
@[simp, grind =] theorem secondOrderStep_zero_left (G : Matrix n n R) :
    secondOrderStep (0 : Matrix n n R) G = (2 : ℕ) • G := by
  simp [secondOrderStep_def, two_smul]

/-- Coincidence of `Matrix.secondOrderStep` with `Matrix.benIsraelStep`. -/
theorem secondOrderStep_eq_benIsraelStep (A G : Matrix n n R) :
    secondOrderStep A G = Matrix.benIsraelStep A G := by
  rw [secondOrderStep_def, Matrix.benIsraelStep_eq_sub_mul, two_smul]
  noncomm_ring

/-- Exact left-residual squaring law for `Matrix.secondOrderStep`:
`1 - secondOrderStep A G * A = (1 - G * A) ^ 2`. -/
theorem one_sub_secondOrderStep_mul (A G : Matrix n n R) :
    1 - secondOrderStep A G * A = (1 - G * A) ^ 2 := by
  rw [secondOrderStep_eq_benIsraelStep, one_sub_benIsraelStep_mul]

/-- The left-residual second-order Newton-Schulz sequence starting at `G₀` and iterating
`Matrix.secondOrderStep A`. -/
def secondOrderIter (A G₀ : Matrix n n R) : ℕ → Matrix n n R
  | 0 => G₀
  | k + 1 => secondOrderStep A (secondOrderIter A G₀ k)

/-- Definitional recurrence characterization of `Matrix.secondOrderIter`. -/
theorem secondOrderIter_def (A G₀ : Matrix n n R) (k : ℕ) :
    secondOrderIter A G₀ k =
      match k with
      | 0 => G₀
      | j + 1 => secondOrderStep A (secondOrderIter A G₀ j) := by
  cases k <;> rfl

/-- Initial iterate of `Matrix.secondOrderIter`: `secondOrderIter A G₀ 0 = G₀`. -/
@[simp, grind =] theorem secondOrderIter_zero (A G₀ : Matrix n n R) :
    secondOrderIter A G₀ 0 = G₀ := rfl

/-- Inductive step of `Matrix.secondOrderIter`:
`secondOrderIter A G₀ (k + 1) = secondOrderStep A (secondOrderIter A G₀ k)`. -/
@[simp, grind =] theorem secondOrderIter_succ (A G₀ : Matrix n n R) (k : ℕ) :
    secondOrderIter A G₀ (k + 1) = secondOrderStep A (secondOrderIter A G₀ k) := rfl

/-- Exact doubly-exponential left-residual identity for `Matrix.secondOrderIter`:
`1 - secondOrderIter A G₀ k * A = (1 - G₀ * A) ^ (2 ^ k)`. -/
theorem one_sub_secondOrderIter_mul (A G₀ : Matrix n n R) (k : ℕ) :
    1 - secondOrderIter A G₀ k * A = (1 - G₀ * A) ^ (2 ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [secondOrderIter_succ, one_sub_secondOrderStep_mul, ih, ← pow_mul, ← pow_succ]

/-- One right-residual second-order Newton-Schulz step `G + G * (1 - A * G)` for refining an
approximate inverse `G` of `A`. -/
def secondOrderRightStep (A G : Matrix n n R) : Matrix n n R :=
  G + G * (1 - A * G)

/-- Definitional expansion of `Matrix.secondOrderRightStep`. -/
theorem secondOrderRightStep_def (A G : Matrix n n R) :
    secondOrderRightStep A G = G + G * (1 - A * G) := rfl

/-- Applying `Matrix.secondOrderRightStep` to the zero matrix yields `0`. -/
@[simp, grind =] theorem secondOrderRightStep_zero_right (A : Matrix n n R) :
    secondOrderRightStep A 0 = 0 := by
  simp [secondOrderRightStep_def]

/-- Applying `Matrix.secondOrderRightStep` with `A = 0` doubles `G`. -/
@[simp, grind =] theorem secondOrderRightStep_zero_left (G : Matrix n n R) :
    secondOrderRightStep (0 : Matrix n n R) G = (2 : ℕ) • G := by
  simp [secondOrderRightStep_def, two_smul]

/-- Coincidence of `Matrix.secondOrderRightStep` with `Matrix.benIsraelStep`. -/
theorem secondOrderRightStep_eq_benIsraelStep (A G : Matrix n n R) :
    secondOrderRightStep A G = Matrix.benIsraelStep A G := by
  rw [secondOrderRightStep_def, Matrix.benIsraelStep_def, two_smul]
  noncomm_ring

/-- Exact right-residual squaring law for `Matrix.secondOrderRightStep`:
`1 - A * secondOrderRightStep A G = (1 - A * G) ^ 2`. -/
theorem one_sub_mul_secondOrderRightStep (A G : Matrix n n R) :
    1 - A * secondOrderRightStep A G = (1 - A * G) ^ 2 := by
  rw [secondOrderRightStep_eq_benIsraelStep, one_sub_mul_benIsraelStep]

/-- The right-residual second-order Newton-Schulz sequence starting at `G₀` and iterating
`G ↦ G + G * (1 - A * G)`. -/
def secondOrderRightIter (A G₀ : Matrix n n R) : ℕ → Matrix n n R :=
  Nat.rec G₀ (fun _ G ↦ G + G * (1 - A * G))

/-- Definitional expansion of `Matrix.secondOrderRightIter`. -/
theorem secondOrderRightIter_def (A G₀ : Matrix n n R) :
    secondOrderRightIter A G₀ = Nat.rec G₀ (fun _ G ↦ G + G * (1 - A * G)) := rfl

/-- Initial iterate of `Matrix.secondOrderRightIter`: `secondOrderRightIter A G₀ 0 = G₀`. -/
@[simp, grind =] theorem secondOrderRightIter_zero (A G₀ : Matrix n n R) :
    secondOrderRightIter A G₀ 0 = G₀ := rfl

/-- Inductive step of `Matrix.secondOrderRightIter`:
`secondOrderRightIter A G₀ (k + 1) = secondOrderRightStep A (secondOrderRightIter A G₀ k)`. -/
@[simp, grind =] theorem secondOrderRightIter_succ (A G₀ : Matrix n n R) (k : ℕ) :
    secondOrderRightIter A G₀ (k + 1) =
      secondOrderRightStep A (secondOrderRightIter A G₀ k) := rfl

/-- Exact doubly-exponential right-residual identity for `Matrix.secondOrderRightIter`:
`1 - A * secondOrderRightIter A G₀ k = (1 - A * G₀) ^ (2 ^ k)`. -/
theorem one_sub_mul_secondOrderRightIter (A G₀ : Matrix n n R) (k : ℕ) :
    1 - A * secondOrderRightIter A G₀ k = (1 - A * G₀) ^ (2 ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [secondOrderRightIter_succ, one_sub_mul_secondOrderRightStep, ih, ← pow_mul, ← pow_succ]

end SecondOrderRing

section SecondOrderConvergence

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Quadratic convergence of `Matrix.secondOrderIter` over `ℝ`: if the initial left residual
satisfies `spectralRadius ℂ ((1 - G₀ * A).map Complex.ofRealHom) < 1`, then `IsUnit A` and
`secondOrderIter A G₀` converges to `A⁻¹`. -/
theorem tendsto_secondOrderIter_inv {A G₀ : Matrix n n ℝ}
    (hrho : spectralRadius ℂ ((1 - G₀ * A).map Complex.ofRealHom) < 1) :
    IsUnit A ∧ Tendsto (secondOrderIter A G₀) atTop (𝓝 A⁻¹) := by
  have hA : IsUnit A := (isUnit_of_spectralRadius_one_sub_mul_lt_one hrho).2
  refine ⟨hA, tendsto_of_one_sub_mul_tendsto_zero hA ?_⟩
  have hpow : Tendsto (fun k : ℕ ↦ (1 - G₀ * A) ^ (2 ^ k)) atTop (𝓝 0) :=
    tendsto_pow_comp_atTop_nhds_zero_of_spectralRadius_lt_one hrho
      (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < 2))
  exact hpow.congr fun k ↦ (one_sub_secondOrderIter_mul A G₀ k).symm

/-- Quadratic convergence of `Matrix.secondOrderRightIter` over `ℝ`: if the initial right
residual satisfies `spectralRadius ℂ ((1 - A * G₀).map Complex.ofRealHom) < 1`, then `IsUnit A`
and `secondOrderRightIter A G₀` converges to `A⁻¹`. -/
theorem tendsto_secondOrderRightIter_inv {A G₀ : Matrix n n ℝ}
    (hrho : spectralRadius ℂ ((1 - A * G₀).map Complex.ofRealHom) < 1) :
    IsUnit A ∧ Tendsto (secondOrderRightIter A G₀) atTop (𝓝 A⁻¹) := by
  have hA : IsUnit A := (isUnit_of_spectralRadius_one_sub_mul_lt_one_right hrho).2
  refine ⟨hA, tendsto_of_one_sub_mul_tendsto_zero_right hA ?_⟩
  have hpow : Tendsto (fun k : ℕ ↦ (1 - A * G₀) ^ (2 ^ k)) atTop (𝓝 0) :=
    tendsto_pow_comp_atTop_nhds_zero_of_spectralRadius_lt_one hrho
      (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < 2))
  exact hpow.congr fun k ↦ (one_sub_mul_secondOrderRightIter A G₀ k).symm

end SecondOrderConvergence

/-! ### Section 2.2: High-order hyperpower Newton-Schulz iterations -/

section HyperpowerRing

variable {n R : Type*} [Fintype n] [DecidableEq n] [Ring R]

private lemma sum_pow_mul_one_sub {S : Type*} [Ring S] (x : S) (m : ℕ) :
    (∑ j ∈ Finset.range m, x ^ j) * (1 - x) = 1 - x ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, add_mul, ih, mul_sub, mul_one, ← pow_succ]
    abel

private lemma one_sub_mul_sum_pow {S : Type*} [Ring S] (x : S) (m : ℕ) :
    (1 - x) * (∑ j ∈ Finset.range m, x ^ j) = 1 - x ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih, sub_mul, one_mul, ← pow_succ']
    abel

/-- One left-residual hyperpower Newton-Schulz step of order `m`:
`(∑ j ∈ Finset.range m, (1 - G * A) ^ j) * G`. -/
def hyperpowerStep (A : Matrix n n R) (m : ℕ) (G : Matrix n n R) : Matrix n n R :=
  (∑ j ∈ Finset.range m, (1 - G * A) ^ j) * G

/-- Definitional expansion of `Matrix.hyperpowerStep`. -/
theorem hyperpowerStep_def (A : Matrix n n R) (m : ℕ) (G : Matrix n n R) :
    hyperpowerStep A m G = (∑ j ∈ Finset.range m, (1 - G * A) ^ j) * G := rfl

/-- Order-`0` `Matrix.hyperpowerStep` returns `0`. -/
@[simp, grind =] theorem hyperpowerStep_zero (A G : Matrix n n R) :
    hyperpowerStep A 0 G = 0 := by
  simp [hyperpowerStep_def]

/-- Order-`1` `Matrix.hyperpowerStep` leaves `G` unchanged. -/
@[simp, grind =] theorem hyperpowerStep_one (A G : Matrix n n R) :
    hyperpowerStep A 1 G = G := by
  simp [hyperpowerStep_def]

/-- Applying `Matrix.hyperpowerStep` to the zero matrix yields `0`. -/
@[simp, grind =] theorem hyperpowerStep_zero_right (A : Matrix n n R) (m : ℕ) :
    hyperpowerStep A m 0 = 0 := by
  simp [hyperpowerStep_def]

/-- Order-`2` `Matrix.hyperpowerStep` agrees with `Matrix.secondOrderStep`. -/
theorem hyperpowerStep_two (A G : Matrix n n R) :
    hyperpowerStep A 2 G = secondOrderStep A G := by
  rw [hyperpowerStep_def, secondOrderStep_def, Finset.sum_range_succ, Finset.sum_range_one,
    pow_zero, pow_one, Matrix.add_mul, Matrix.one_mul]

/-- Petryshyn decomposition of `Matrix.hyperpowerStep` for `2 ≤ m`:
`hyperpowerStep A m G = G + (1 - G * A) * (∑ j ∈ Finset.range (m - 1), (1 - G * A) ^ j) * G`. -/
theorem hyperpowerStep_eq_petryshyn (A : Matrix n n R) {m : ℕ} (hm : 2 ≤ m)
    (G : Matrix n n R) :
    hyperpowerStep A m G =
      G + (1 - G * A) * (∑ j ∈ Finset.range (m - 1), (1 - G * A) ^ j) * G := by
  have hsub : m - 1 + 1 = m := Nat.sub_add_cancel (by omega)
  conv_lhs => rw [hyperpowerStep_def, ← hsub, Finset.sum_range_succ']
  simp_rw [pow_succ']
  rw [← Finset.mul_sum, pow_zero, Matrix.add_mul, Matrix.one_mul, add_comm]

/-- Exact left-residual power law for `Matrix.hyperpowerStep` for every `m : ℕ`:
`1 - hyperpowerStep A m G * A = (1 - G * A) ^ m`. -/
theorem one_sub_hyperpowerStep_mul (A : Matrix n n R) (m : ℕ) (G : Matrix n n R) :
    1 - hyperpowerStep A m G * A = (1 - G * A) ^ m := by
  set F : Matrix n n R := 1 - G * A
  have hGA : G * A = 1 - F := (sub_sub_cancel 1 (G * A)).symm
  rw [hyperpowerStep_def, Matrix.mul_assoc]
  change 1 - (∑ j ∈ Finset.range m, F ^ j) * (G * A) = F ^ m
  rw [hGA, sum_pow_mul_one_sub, sub_sub_cancel]

/-- The left-residual hyperpower Newton-Schulz sequence of order `m` starting at `G₀` and
iterating `Matrix.hyperpowerStep A m`. -/
def hyperpowerIter (A : Matrix n n R) (m : ℕ) (G₀ : Matrix n n R) : ℕ → Matrix n n R
  | 0 => G₀
  | k + 1 => hyperpowerStep A m (hyperpowerIter A m G₀ k)

/-- Definitional recurrence characterization of `Matrix.hyperpowerIter`. -/
theorem hyperpowerIter_def (A : Matrix n n R) (m : ℕ) (G₀ : Matrix n n R) (k : ℕ) :
    hyperpowerIter A m G₀ k =
      match k with
      | 0 => G₀
      | j + 1 => hyperpowerStep A m (hyperpowerIter A m G₀ j) := by
  cases k <;> rfl

/-- Initial iterate of `Matrix.hyperpowerIter`: `hyperpowerIter A m G₀ 0 = G₀`. -/
@[simp, grind =] theorem hyperpowerIter_zero (A : Matrix n n R) (m : ℕ) (G₀ : Matrix n n R) :
    hyperpowerIter A m G₀ 0 = G₀ := rfl

/-- Inductive step of `Matrix.hyperpowerIter`:
`hyperpowerIter A m G₀ (k + 1) = hyperpowerStep A m (hyperpowerIter A m G₀ k)`. -/
@[simp, grind =] theorem hyperpowerIter_succ (A : Matrix n n R) (m : ℕ) (G₀ : Matrix n n R)
    (k : ℕ) :
    hyperpowerIter A m G₀ (k + 1) = hyperpowerStep A m (hyperpowerIter A m G₀ k) := rfl

/-- Exact left-residual power law for `Matrix.hyperpowerIter` for all `m k : ℕ`:
`1 - hyperpowerIter A m G₀ k * A = (1 - G₀ * A) ^ (m ^ k)`. -/
theorem one_sub_hyperpowerIter_mul (A : Matrix n n R) (m : ℕ)
    (G₀ : Matrix n n R) (k : ℕ) :
    1 - hyperpowerIter A m G₀ k * A = (1 - G₀ * A) ^ (m ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [hyperpowerIter_succ, one_sub_hyperpowerStep_mul, ih, ← pow_mul, ← pow_succ]

/-- One right-residual hyperpower Newton-Schulz step of order `m`:
`G * ∑ j ∈ Finset.range m, (1 - A * G) ^ j`. -/
def hyperpowerRightStep (A : Matrix n n R) (m : ℕ) (G : Matrix n n R) : Matrix n n R :=
  G * ∑ j ∈ Finset.range m, (1 - A * G) ^ j

/-- Definitional expansion of `Matrix.hyperpowerRightStep`. -/
theorem hyperpowerRightStep_def (A : Matrix n n R) (m : ℕ) (G : Matrix n n R) :
    hyperpowerRightStep A m G = G * ∑ j ∈ Finset.range m, (1 - A * G) ^ j := rfl

/-- Order-`0` `Matrix.hyperpowerRightStep` returns `0`. -/
@[simp, grind =] theorem hyperpowerRightStep_zero (A G : Matrix n n R) :
    hyperpowerRightStep A 0 G = 0 := by
  simp [hyperpowerRightStep_def]

/-- Order-`1` `Matrix.hyperpowerRightStep` leaves `G` unchanged. -/
@[simp, grind =] theorem hyperpowerRightStep_one (A G : Matrix n n R) :
    hyperpowerRightStep A 1 G = G := by
  simp [hyperpowerRightStep_def]

/-- Applying `Matrix.hyperpowerRightStep` to the zero matrix yields `0`. -/
@[simp, grind =] theorem hyperpowerRightStep_zero_right (A : Matrix n n R) (m : ℕ) :
    hyperpowerRightStep A m 0 = 0 := by
  simp [hyperpowerRightStep_def]

/-- Order-`2` `Matrix.hyperpowerRightStep` agrees with `Matrix.secondOrderRightStep`. -/
theorem hyperpowerRightStep_two (A G : Matrix n n R) :
    hyperpowerRightStep A 2 G = secondOrderRightStep A G := by
  rw [hyperpowerRightStep_def, secondOrderRightStep_def, Finset.sum_range_succ,
    Finset.sum_range_one, pow_zero, pow_one, Matrix.mul_add, Matrix.mul_one]

/-- Exact right-residual power law for `Matrix.hyperpowerRightStep` for every `m : ℕ`:
`1 - A * hyperpowerRightStep A m G = (1 - A * G) ^ m`. -/
theorem one_sub_mul_hyperpowerRightStep (A : Matrix n n R) (m : ℕ) (G : Matrix n n R) :
    1 - A * hyperpowerRightStep A m G = (1 - A * G) ^ m := by
  set F : Matrix n n R := 1 - A * G
  have hAG : A * G = 1 - F := (sub_sub_cancel 1 (A * G)).symm
  rw [hyperpowerRightStep_def, ← Matrix.mul_assoc]
  change 1 - (A * G) * ∑ j ∈ Finset.range m, F ^ j = F ^ m
  rw [hAG, one_sub_mul_sum_pow, sub_sub_cancel]

/-- The right-residual hyperpower Newton-Schulz sequence of order `m` starting at `G₀` and
iterating `Matrix.hyperpowerRightStep A m`. -/
def hyperpowerRightIter (A : Matrix n n R) (m : ℕ) (G₀ : Matrix n n R) : ℕ → Matrix n n R
  | 0 => G₀
  | k + 1 => hyperpowerRightStep A m (hyperpowerRightIter A m G₀ k)

/-- Definitional recurrence characterization of `Matrix.hyperpowerRightIter`. -/
theorem hyperpowerRightIter_def (A : Matrix n n R) (m : ℕ) (G₀ : Matrix n n R) (k : ℕ) :
    hyperpowerRightIter A m G₀ k =
      match k with
      | 0 => G₀
      | j + 1 => hyperpowerRightStep A m (hyperpowerRightIter A m G₀ j) := by
  cases k <;> rfl

/-- Initial iterate of `Matrix.hyperpowerRightIter`: `hyperpowerRightIter A m G₀ 0 = G₀`. -/
@[simp, grind =] theorem hyperpowerRightIter_zero (A : Matrix n n R) (m : ℕ)
    (G₀ : Matrix n n R) :
    hyperpowerRightIter A m G₀ 0 = G₀ := rfl

/-- Inductive step of `Matrix.hyperpowerRightIter`:
`hyperpowerRightIter A m G₀ (k + 1) = hyperpowerRightStep A m (hyperpowerRightIter A m G₀ k)`. -/
@[simp, grind =] theorem hyperpowerRightIter_succ (A : Matrix n n R) (m : ℕ)
    (G₀ : Matrix n n R) (k : ℕ) :
    hyperpowerRightIter A m G₀ (k + 1) =
      hyperpowerRightStep A m (hyperpowerRightIter A m G₀ k) := rfl

/-- Exact right-residual power law for `Matrix.hyperpowerRightIter` for all `m k : ℕ`:
`1 - A * hyperpowerRightIter A m G₀ k = (1 - A * G₀) ^ (m ^ k)`. -/
theorem one_sub_mul_hyperpowerRightIter (A : Matrix n n R) (m : ℕ)
    (G₀ : Matrix n n R) (k : ℕ) :
    1 - A * hyperpowerRightIter A m G₀ k = (1 - A * G₀) ^ (m ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [hyperpowerRightIter_succ, one_sub_mul_hyperpowerRightStep, ih, ← pow_mul, ← pow_succ]

end HyperpowerRing

section HyperpowerConvergence

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Convergence of `Matrix.hyperpowerIter` of order `2 ≤ m` over `ℝ`: if
`spectralRadius ℂ ((1 - G₀ * A).map Complex.ofRealHom) < 1`, then `IsUnit A` and
`hyperpowerIter A m G₀` converges to `A⁻¹`. -/
theorem tendsto_hyperpowerIter_inv {A G₀ : Matrix n n ℝ} {m : ℕ} (hm : 2 ≤ m)
    (hrho : spectralRadius ℂ ((1 - G₀ * A).map Complex.ofRealHom) < 1) :
    IsUnit A ∧ Tendsto (hyperpowerIter A m G₀) atTop (𝓝 A⁻¹) := by
  have hA : IsUnit A := (isUnit_of_spectralRadius_one_sub_mul_lt_one hrho).2
  refine ⟨hA, tendsto_of_one_sub_mul_tendsto_zero hA ?_⟩
  have hpow : Tendsto (fun k : ℕ ↦ (1 - G₀ * A) ^ (m ^ k)) atTop (𝓝 0) :=
    tendsto_pow_comp_atTop_nhds_zero_of_spectralRadius_lt_one hrho
      (tendsto_pow_atTop_atTop_of_one_lt hm)
  exact hpow.congr fun k ↦ (one_sub_hyperpowerIter_mul A m G₀ k).symm

/-- Convergence of `Matrix.hyperpowerRightIter` of order `2 ≤ m` over `ℝ`: if
`spectralRadius ℂ ((1 - A * G₀).map Complex.ofRealHom) < 1`, then `IsUnit A` and
`hyperpowerRightIter A m G₀` converges to `A⁻¹`. -/
theorem tendsto_hyperpowerRightIter_inv {A G₀ : Matrix n n ℝ} {m : ℕ} (hm : 2 ≤ m)
    (hrho : spectralRadius ℂ ((1 - A * G₀).map Complex.ofRealHom) < 1) :
    IsUnit A ∧ Tendsto (hyperpowerRightIter A m G₀) atTop (𝓝 A⁻¹) := by
  have hA : IsUnit A := (isUnit_of_spectralRadius_one_sub_mul_lt_one_right hrho).2
  refine ⟨hA, tendsto_of_one_sub_mul_tendsto_zero_right hA ?_⟩
  have hpow : Tendsto (fun k : ℕ ↦ (1 - A * G₀) ^ (m ^ k)) atTop (𝓝 0) :=
    tendsto_pow_comp_atTop_nhds_zero_of_spectralRadius_lt_one hrho
      (tendsto_pow_atTop_atTop_of_one_lt hm)
  exact hpow.congr fun k ↦ (one_sub_mul_hyperpowerRightIter A m G₀ k).symm

end HyperpowerConvergence

/-! ### Section 2.3: Durand iterations and power-series preconditioning -/

section DurandRing

variable {n R : Type*} [Fintype n] [DecidableEq n] [Ring R]

/-- The stationary Durand matrix inversion iteration starting at `G₀` with fixed left residual
`F₀ = 1 - G₀ * A`: `G_{k+1} = (1 - G₀ * A) * G_k + G₀`. -/
def durandIter (A G₀ : Matrix n n R) : ℕ → Matrix n n R
  | 0 => G₀
  | k + 1 => (1 - G₀ * A) * durandIter A G₀ k + G₀

/-- Definitional recurrence characterization of `Matrix.durandIter`. -/
theorem durandIter_def (A G₀ : Matrix n n R) (k : ℕ) :
    durandIter A G₀ k =
      match k with
      | 0 => G₀
      | j + 1 => (1 - G₀ * A) * durandIter A G₀ j + G₀ := by
  cases k <;> rfl

/-- Initial iterate of `Matrix.durandIter`: `durandIter A G₀ 0 = G₀`. -/
@[simp, grind =] theorem durandIter_zero (A G₀ : Matrix n n R) :
    durandIter A G₀ 0 = G₀ := rfl

/-- Inductive step of `Matrix.durandIter`:
`durandIter A G₀ (k + 1) = (1 - G₀ * A) * durandIter A G₀ k + G₀`. -/
@[simp, grind =] theorem durandIter_succ (A G₀ : Matrix n n R) (k : ℕ) :
    durandIter A G₀ (k + 1) = (1 - G₀ * A) * durandIter A G₀ k + G₀ := rfl

/-- Exact left-residual power law for `Matrix.durandIter`:
`1 - durandIter A G₀ k * A = (1 - G₀ * A) ^ (k + 1)`. -/
theorem one_sub_durandIter_mul (A G₀ : Matrix n n R) (k : ℕ) :
    1 - durandIter A G₀ k * A = (1 - G₀ * A) ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [durandIter_succ, Matrix.add_mul, Matrix.mul_assoc]
    have hstep : 1 - ((1 - G₀ * A) * (durandIter A G₀ k * A) + G₀ * A) =
        (1 - G₀ * A) * (1 - durandIter A G₀ k * A) := by
      rw [Matrix.mul_sub, Matrix.mul_one]
      abel
    rw [hstep, ih, ← pow_succ']

/-- Explicit partial-sum formula for `Matrix.durandIter`:
`durandIter A G₀ k = (∑ j ∈ Finset.range (k + 1), (1 - G₀ * A) ^ j) * G₀`. -/
theorem durandIter_eq_sum (A G₀ : Matrix n n R) (k : ℕ) :
    durandIter A G₀ k = (∑ j ∈ Finset.range (k + 1), (1 - G₀ * A) ^ j) * G₀ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [durandIter_succ, ih]
    conv_rhs => rw [Finset.sum_range_succ']
    simp_rw [pow_succ']
    rw [← Finset.mul_sum, pow_zero, Matrix.add_mul, Matrix.one_mul, ← Matrix.mul_assoc, add_comm]

/-- Identification of the `k`-th Durand iterate with a single order-`(k + 1)` hyperpower step:
`durandIter A G₀ k = hyperpowerStep A (k + 1) G₀`. -/
theorem durandIter_eq_hyperpowerStep (A G₀ : Matrix n n R) (k : ℕ) :
    durandIter A G₀ k = hyperpowerStep A (k + 1) G₀ := by
  rw [durandIter_eq_sum, hyperpowerStep_def]

/-- Exact residual power law for Durand iteration preconditioned by an order-`m` hyperpower step:
`1 - durandIter A (hyperpowerStep A m G₀) k * A = (1 - G₀ * A) ^ (m * (k + 1))`. -/
theorem one_sub_durandIter_hyperpowerStep_mul (A G₀ : Matrix n n R) (m k : ℕ) :
    1 - durandIter A (hyperpowerStep A m G₀) k * A = (1 - G₀ * A) ^ (m * (k + 1)) := by
  rw [one_sub_durandIter_mul, one_sub_hyperpowerStep_mul, ← pow_mul]

end DurandRing

section DurandCommRing

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

/-- Fixed-point identity for `A⁻¹` underlying the Durand recurrence: if `IsUnit A`, then
`A⁻¹ = (1 - G₀ * A) * A⁻¹ + G₀`. -/
theorem inv_eq_one_sub_mul_inv_add {A : Matrix n n R} (G₀ : Matrix n n R) (hA : IsUnit A) :
    A⁻¹ = (1 - G₀ * A) * A⁻¹ + G₀ := by
  have hdet : IsUnit A.det := A.isUnit_iff_isUnit_det.mp hA
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, mul_nonsing_inv A hdet, Matrix.mul_one,
    sub_add_cancel]

/-- One-step inverse error propagation for `Matrix.durandIter`: if `IsUnit A`, then
`durandIter A G₀ (k + 1) - A⁻¹ = (1 - G₀ * A) * (durandIter A G₀ k - A⁻¹)`. -/
theorem durandIter_succ_sub_inv {A : Matrix n n R} (G₀ : Matrix n n R) (hA : IsUnit A) (k : ℕ) :
    durandIter A G₀ (k + 1) - A⁻¹ = (1 - G₀ * A) * (durandIter A G₀ k - A⁻¹) := by
  rw [durandIter_succ]
  conv_lhs => rhs; rw [inv_eq_one_sub_mul_inv_add G₀ hA]
  rw [add_sub_add_right_eq_sub, ← Matrix.mul_sub]

/-- Closed-form inverse error formula for `Matrix.durandIter`: if `IsUnit A`, then
`durandIter A G₀ k - A⁻¹ = (1 - G₀ * A) ^ k * (G₀ - A⁻¹)`. -/
theorem durandIter_sub_inv {A : Matrix n n R} (G₀ : Matrix n n R) (hA : IsUnit A) (k : ℕ) :
    durandIter A G₀ k - A⁻¹ = (1 - G₀ * A) ^ k * (G₀ - A⁻¹) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [durandIter_succ_sub_inv G₀ hA, ih, ← Matrix.mul_assoc, ← pow_succ']

end DurandCommRing

section DurandConvergence

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Linear convergence of `Matrix.durandIter` over `ℝ`: if
`spectralRadius ℂ ((1 - G₀ * A).map Complex.ofRealHom) < 1`, then `IsUnit A` and
`durandIter A G₀` converges to `A⁻¹`. -/
theorem tendsto_durandIter_inv {A G₀ : Matrix n n ℝ}
    (hrho : spectralRadius ℂ ((1 - G₀ * A).map Complex.ofRealHom) < 1) :
    IsUnit A ∧ Tendsto (durandIter A G₀) atTop (𝓝 A⁻¹) := by
  have hA : IsUnit A := (isUnit_of_spectralRadius_one_sub_mul_lt_one hrho).2
  refine ⟨hA, tendsto_of_one_sub_mul_tendsto_zero hA ?_⟩
  have hpow : Tendsto (fun k : ℕ ↦ (1 - G₀ * A) ^ (k + 1)) atTop (𝓝 0) :=
    tendsto_pow_comp_atTop_nhds_zero_of_spectralRadius_lt_one hrho (tendsto_add_atTop_nat 1)
  exact hpow.congr fun k ↦ (one_sub_durandIter_mul A G₀ k).symm

/-- Initial power-series preconditioning preserves the spectral-radius contraction condition: if
`1 ≤ m` and `spectralRadius ℂ ((1 - G₀ * A).map Complex.ofRealHom) < 1`, then
`spectralRadius ℂ ((1 - hyperpowerStep A m G₀ * A).map Complex.ofRealHom) < 1`. -/
theorem spectralRadius_one_sub_hyperpowerStep_mul_lt_one {A G₀ : Matrix n n ℝ} {m : ℕ}
    (hm : 1 ≤ m) (hrho : spectralRadius ℂ ((1 - G₀ * A).map Complex.ofRealHom) < 1) :
    spectralRadius ℂ ((1 - hyperpowerStep A m G₀ * A).map Complex.ofRealHom) < 1 := by
  rw [one_sub_hyperpowerStep_mul]
  have hpow : ((1 - G₀ * A) ^ m).map Complex.ofRealHom =
      ((1 - G₀ * A).map Complex.ofRealHom) ^ m :=
    map_pow Complex.ofRealHom.mapMatrix (1 - G₀ * A) m
  rw [hpow]
  refine (tendsto_pow_atTop_nhds_zero_iff_spectralRadius_lt_one _).mp ?_
  have hmul : Tendsto (fun k : ℕ ↦ m * k) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun k hk ↦ le_trans hk (Nat.le_mul_of_pos_left k hm)⟩
  have hlim := tendsto_pow_comp_atTop_nhds_zero_of_spectralRadius_lt_one_complex hrho hmul
  exact hlim.congr fun k ↦ pow_mul _ m k

/-- Convergence of `Matrix.durandIter` preconditioned by an initial order-`m` hyperpower step:
if `1 ≤ m` and `spectralRadius ℂ ((1 - G₀ * A).map Complex.ofRealHom) < 1`, then
`durandIter A (hyperpowerStep A m G₀)` converges to `A⁻¹`. -/
theorem tendsto_durandIter_hyperpowerStep_inv {A G₀ : Matrix n n ℝ} {m : ℕ} (hm : 1 ≤ m)
    (hrho : spectralRadius ℂ ((1 - G₀ * A).map Complex.ofRealHom) < 1) :
    Tendsto (durandIter A (hyperpowerStep A m G₀)) atTop (𝓝 A⁻¹) :=
  (tendsto_durandIter_inv (spectralRadius_one_sub_hyperpowerStep_mul_lt_one hm hrho)).2

end DurandConvergence

/-! ### Non-commuting concrete `Fin 2` witness -/

section Witness

private lemma spectralRadius_upperTri_fin_two_lt_one {M : Matrix (Fin 2) (Fin 2) ℝ}
    (h10 : M 1 0 = 0) (h00 : |M 0 0| < 1) (h11 : |M 1 1| < 1) :
    spectralRadius ℂ (M.map Complex.ofRealHom) < 1 := by
  rw [show M.map Complex.ofRealHom = M.map Complex.ofReal from rfl,
    spectralRadius_lt_one_iff_forall_eigenvalue_norm_lt_one]
  intro μ v hv hMv
  have h0 : (M 0 0 : ℂ) * v 0 + (M 0 1 : ℂ) * v 1 = μ * v 0 := by
    have hr := congrFun hMv 0
    simpa [mulVec, dotProduct, Fin.sum_univ_two] using hr
  have h1 : (M 1 1 : ℂ) * v 1 = μ * v 1 := by
    have hr := congrFun hMv 1
    simpa [mulVec, dotProduct, Fin.sum_univ_two, h10] using hr
  by_cases hv1 : v 1 = 0
  · have hv0 : v 0 ≠ 0 := by
      intro hzero
      apply hv
      ext i
      fin_cases i <;> simp [hzero, hv1]
    rw [hv1, mul_zero, add_zero] at h0
    have hμ : μ = (M 0 0 : ℂ) := mul_right_cancel₀ hv0 h0.symm
    rw [hμ, Complex.norm_real]
    exact h00
  · have hμ : μ = (M 1 1 : ℂ) := mul_right_cancel₀ hv1 h1.symm
    rw [hμ, Complex.norm_real]
    exact h11

/-- **Concrete non-commuting `Fin 2` witness**: for `A = [[2, 1], [0, 1]]` and
`G₀ = [[1 / 2, 1], [0, 1 / 2]]`, we have `G₀ * A ≠ A * G₀`, both left and right initial
residuals have spectral radius `< 1`, `A` is invertible, and `secondOrderIter`,
`secondOrderRightIter`, `hyperpowerIter A 3`, `hyperpowerRightIter A 3`, `durandIter`, and
preconditioned `durandIter A (hyperpowerStep A 2 G₀)` all converge to `A⁻¹`. -/
theorem exists_noncomm_newtonSchulz_converges_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ match i, j with | 0, 0 => 2 | 0, 1 => 1 | 1, 0 => 0 | 1, 1 => 1
    let G₀ : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ match i, j with | 0, 0 => 1 / 2 | 0, 1 => 1 | 1, 0 => 0 | 1, 1 => 1 / 2
    G₀ * A ≠ A * G₀ ∧
      spectralRadius ℂ ((1 - G₀ * A).map Complex.ofRealHom) < 1 ∧
      spectralRadius ℂ ((1 - A * G₀).map Complex.ofRealHom) < 1 ∧
      IsUnit A ∧
      Tendsto (secondOrderIter A G₀) atTop (𝓝 A⁻¹) ∧
      Tendsto (secondOrderRightIter A G₀) atTop (𝓝 A⁻¹) ∧
      Tendsto (hyperpowerIter A 3 G₀) atTop (𝓝 A⁻¹) ∧
      Tendsto (hyperpowerRightIter A 3 G₀) atTop (𝓝 A⁻¹) ∧
      Tendsto (durandIter A G₀) atTop (𝓝 A⁻¹) ∧
      Tendsto (durandIter A (hyperpowerStep A 2 G₀)) atTop (𝓝 A⁻¹) := by
  dsimp only
  set A : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ match i, j with | 0, 0 => 2 | 0, 1 => 1 | 1, 0 => 0 | 1, 1 => 1
  set G₀ : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ match i, j with | 0, 0 => 1 / 2 | 0, 1 => 1 | 1, 0 => 0 | 1, 1 => 1 / 2
  have hne : G₀ * A ≠ A * G₀ := by
    intro heq
    have h01 := congrFun (congrFun heq 0) 1
    simp [A, G₀, Matrix.mul_apply, Fin.sum_univ_two] at h01
    norm_num at h01
  have hrhoL : spectralRadius ℂ ((1 - G₀ * A).map Complex.ofRealHom) < 1 := by
    refine spectralRadius_upperTri_fin_two_lt_one ?_ ?_ ?_
    · rw [Matrix.sub_apply, Matrix.one_apply_ne (by decide), Matrix.mul_apply, Fin.sum_univ_two]
      simp [A, G₀]
    · rw [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.mul_apply, Fin.sum_univ_two]
      simp [A, G₀]
    · rw [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.mul_apply, Fin.sum_univ_two]
      simp [A, G₀]
      norm_num
  have hrhoR : spectralRadius ℂ ((1 - A * G₀).map Complex.ofRealHom) < 1 := by
    refine spectralRadius_upperTri_fin_two_lt_one ?_ ?_ ?_
    · rw [Matrix.sub_apply, Matrix.one_apply_ne (by decide), Matrix.mul_apply, Fin.sum_univ_two]
      simp [A, G₀]
    · rw [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.mul_apply, Fin.sum_univ_two]
      simp [A, G₀]
    · rw [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.mul_apply, Fin.sum_univ_two]
      simp [A, G₀]
      norm_num
  have h2 := tendsto_secondOrderIter_inv hrhoL
  have h2R := tendsto_secondOrderRightIter_inv hrhoR
  have h3 := tendsto_hyperpowerIter_inv (by decide : 2 ≤ 3) hrhoL
  have h3R := tendsto_hyperpowerRightIter_inv (by decide : 2 ≤ 3) hrhoR
  have hD := tendsto_durandIter_inv hrhoL
  have hDP := tendsto_durandIter_hyperpowerStep_inv (by decide : 1 ≤ 2) hrhoL
  exact ⟨hne, hrhoL, hrhoR, h2.1, h2.2, h2R.2, h3.2, h3R.2, hD.2, hDP⟩

end Witness

end Papers.arxiv_2208_04068
