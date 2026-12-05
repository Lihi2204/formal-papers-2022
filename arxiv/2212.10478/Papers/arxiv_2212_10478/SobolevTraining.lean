module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yao Xuan, Kris T. Delaney, Hector D.
   Ceniceros, Glenn H. Fredrickson, "Machine Learning and Polymer Self-Consistent Field Theory
   in Two Spatial Dimensions", arXiv:2212.10478 (v1), https://arxiv.org/abs/2212.10478, DOI:
   https://doi.org/10.1063/5.0142608. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.LowRankTangent
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Papers.arxiv_2212_10478.InvariantCNN

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Sobolev Space Training Objective and Gradient Identities for 2D SCFT

This module formalizes the Sobolev-space training objective, discrete Hamiltonian gradient
identity, shift equivariance of gradients, and saddle-point optimality conditions of Xuan,
Delaney, Ceniceros, and Fredrickson (`arXiv:2212.10478v1`, Section 3.2, Eqs. (10)–(13)):

1. **Canonical Frobenius norm shift invariance**: using `Matrix.matrixFrobNorm` on `Grid2D H W =
   Matrix (Fin H) (Fin W) ℝ`, we prove periodic shift invariance `frobeniusNorm_shiftGrid2D`.
2. **Coordinate gradient operator `gradGrid2D` and Eq. (12)**:
   we prove shift equivariance `gradGrid2D_shiftGrid2D`, the coordinate derivative of the
   continuum-discretized enthalpic term `hasDerivAt_enthalpic_coord`, and the exact coordinate
   gradient identity `gradGrid2D_surrogateHamiltonian` directly for `surrogateHamiltonian net`
   (under coordinate differentiability of the network `net.eval` — e.g. on `unitPositive` in the
   positive-preactivation regime or on `ScftHamiltonianCNN.zero`), cancelling `sin θ > 0` between
   numerator and denominator.
3. **Network-coupled Sobolev loss equivalence Eqs. (10)–(13)**: `ScftTrainingSample` bundles
each SCFT
   training point with non-degenerate cell lattice vectors `a₁, a₂ ∈ ℝ²` (`0 < cellArea2D a₁ a₂`).
   Evaluating `sobolevHamiltonianLoss net` and `sobolevRemainderLoss net` directly on
   `ScftHamiltonianCNN` and `gradGrid2D`, we prove `sobolevHamiltonianLoss_eq_sobolevRemainderLoss`,
   nonnegativity `sobolevRemainderLoss_nonneg`, the vanishing-loss characterization
   `sobolevRemainderLoss_eq_zero_iff` showing that `C(α) = 0` (`β > 0`) holds if and only if
   `surrogateHamiltonian net = H_i` and `gradGrid2D (surrogateHamiltonian net ...) = 0` at every
   training saddle point, and an unconditional non-degenerate joint witness
   `sobolevTraining_nonvacuous` using `ScftHamiltonianCNN.unitPositive` (`net ≠ zero`) and a
   nontrivial `2 × 2` sample inside `[3, 5.5] × [3, 5.5] × [π / 2, 5π / 6]`.

## Main declarations

- `Papers.arxiv_2212_10478.frobeniusNorm_shiftGrid2D`
- `Papers.arxiv_2212_10478.gradGrid2D`, `Papers.arxiv_2212_10478.gradGrid2D_shiftGrid2D`
- `Papers.arxiv_2212_10478.hasDerivAt_enthalpic_coord`,
  `Papers.arxiv_2212_10478.gradGrid2D_surrogateHamiltonian`
- `Papers.arxiv_2212_10478.ScftTrainingSample`,
  `Papers.arxiv_2212_10478.sobolevHamiltonianLoss`,
  `Papers.arxiv_2212_10478.sobolevRemainderLoss`,
  `Papers.arxiv_2212_10478.sobolevHamiltonianLoss_eq_sobolevRemainderLoss`,
  `Papers.arxiv_2212_10478.sobolevRemainderLoss_eq_zero_iff`,
  `Papers.arxiv_2212_10478.sobolevTraining_nonvacuous`

## Source correspondence

From `XDCF2020_v3.tex` (`arXiv:2212.10478v1`, Section 3.2):

- Eq. (10) (, line 316): `sobolevHamiltonianLoss`.
- Eq. (11) (, line 322): `ScftTrainingSample.remainderTarget`.
- Eq. (12) (, line 326): `hasDerivAt_enthalpic_coord`,
  `gradGrid2D_surrogateHamiltonian`, `ScftTrainingSample.gradSurrogateH_eq`.
- Eq. (13) (, line 331): `sobolevRemainderLoss`,
  `sobolevHamiltonianLoss_eq_sobolevRemainderLoss`, `sobolevRemainderLoss_eq_zero_iff`.

## Formalization notes

In Eq. (11) (, line 322) and line 328, the denominator is written as
`|l₁ l₂ cos θ|` instead of `|a₁ × a₂| = l₁ l₂ sin θ` (`θ ∈ (0, π)`), whereas Eqs. (12) and (13)
already cancel the cell-angle factor between the sub-parallelogram area `Δl₁ Δl₂ sin θ` and total
cell area `l₁ l₂ sin θ` (`-(2χN / (l₁ l₂)) Δl₁ Δl₂ ρ`). `ScftTrainingSample.remainderTarget` uses
`cellArea2D a₁ a₂ = l₁ * l₂ * Real.sin θ > 0` so Eqs. (10)–(13) are mutually consistent
(see `## Formalization Notes` in `Papers/arxiv_2212_10478/README.md`).
-/

public section

namespace Papers.arxiv_2212_10478

/-! ### Canonical Matrix Frobenius Norm and Periodic Shift Invariance -/

section FrobeniusShift

/-- The canonical matrix Frobenius norm `Matrix.matrixFrobNorm` on `Grid2D H W` is strictly
invariant under periodic spatial translations `𝒯_s`. -/
theorem frobeniusNorm_shiftGrid2D {H W : ℕ} [NeZero H] [NeZero W]
    (s : Fin H × Fin W) (A : Grid2D H W) :
    Matrix.matrixFrobNorm (shiftGrid2D s A) = Matrix.matrixFrobNorm A := by
  rw [Matrix.matrixFrobNorm_def, Matrix.matrixFrobNorm_def]
  simp only [Real.norm_eq_abs, sq_abs, ← gridSumSq_def]
  rw [gridSumSq_shiftGrid2D]

end FrobeniusShift

/-! ### Coordinate Gradient Operator `gradGrid2D` and Surrogate Gradient Identity Eq. (11) -/

section DiscreteGradient

/-- Single-entry matrix update setting coordinate `(r₀, c₀)` of `rho : Grid2D H W` to `val`. -/
def updateGrid2D {H W : ℕ} (rho : Grid2D H W) (r₀ : Fin H) (c₀ : Fin W) (val : ℝ) : Grid2D H W :=
  Matrix.of fun r c ↦ if r = r₀ ∧ c = c₀ then val else rho r c

lemma updateGrid2D_def {H W : ℕ} (rho : Grid2D H W) (r₀ : Fin H) (c₀ : Fin W) (val : ℝ) :
    updateGrid2D rho r₀ c₀ val =
      Matrix.of fun r c ↦ if r = r₀ ∧ c = c₀ then val else rho r c := by
  rfl

@[simp]
lemma updateGrid2D_self {H W : ℕ} (rho : Grid2D H W) (r₀ : Fin H) (c₀ : Fin W) (val : ℝ) :
    updateGrid2D rho r₀ c₀ val r₀ c₀ = val := by
  simp [updateGrid2D]

lemma updateGrid2D_of_ne {H W : ℕ} (rho : Grid2D H W) {r r₀ : Fin H} {c c₀ : Fin W}
    (hne : ¬ (r = r₀ ∧ c = c₀)) (val : ℝ) :
    updateGrid2D rho r₀ c₀ val r c = rho r c := by
  simp [updateGrid2D, hne]

/-- Coordinate-wise gradient matrix `∇_ρ F : Grid2D H W` of a scalar functional
`F : Grid2D H W → ℝ`. -/
noncomputable def gradGrid2D {H W : ℕ} (F : Grid2D H W → ℝ) (rho : Grid2D H W) : Grid2D H W :=
  Matrix.of fun r c ↦ deriv (fun t : ℝ ↦ F (updateGrid2D rho r c (rho r c + t))) 0

lemma gradGrid2D_def {H W : ℕ} (F : Grid2D H W → ℝ) (rho : Grid2D H W) :
    gradGrid2D F rho =
      Matrix.of fun r c ↦ deriv (fun t : ℝ ↦ F (updateGrid2D rho r c (rho r c + t))) 0 := by
  rfl

@[simp]
lemma gradGrid2D_apply {H W : ℕ} (F : Grid2D H W → ℝ) (rho : Grid2D H W)
    (r : Fin H) (c : Fin W) :
    gradGrid2D F rho r c = deriv (fun t : ℝ ↦ F (updateGrid2D rho r c (rho r c + t))) 0 := by
  rfl

private lemma shiftGrid2D_updateGrid2D {H W : ℕ} [NeZero H] [NeZero W]
    (s : Fin H × Fin W) (rho : Grid2D H W) (r : Fin H) (c : Fin W) (val : ℝ) :
    shiftGrid2D s (updateGrid2D rho (r - s.1) (c - s.2) val) =
      updateGrid2D (shiftGrid2D s rho) r c val := by
  ext i j
  simp only [shiftGrid2D_apply, updateGrid2D_def, Matrix.of_apply]
  have heq : (i - s.1 = r - s.1 ∧ j - s.2 = c - s.2) ↔ (i = r ∧ j = c) := by
    rw [sub_left_inj, sub_left_inj]
  simp only [heq]

/-- **Shift equivariance of gradients**: if a grid functional `F : Grid2D H W → ℝ` is invariant
under periodic spatial translation `𝒯_s`, then its gradient `∇_ρ F` commutes with `𝒯_s`:
`∇_ρ F(𝒯_s ρ) = 𝒯_s (∇_ρ F(ρ))`. -/
theorem gradGrid2D_shiftGrid2D {H W : ℕ} [NeZero H] [NeZero W]
    (F : Grid2D H W → ℝ) (s : Fin H × Fin W)
    (hInv : ∀ rho : Grid2D H W, F (shiftGrid2D s rho) = F rho)
    (rho : Grid2D H W) :
    gradGrid2D F (shiftGrid2D s rho) = shiftGrid2D s (gradGrid2D F rho) := by
  ext r c
  simp only [gradGrid2D_apply, shiftGrid2D_apply]
  congr 1
  ext t
  rw [← shiftGrid2D_updateGrid2D, hInv]

/-- Updating a single coordinate `(r₀, c₀)` of `rho` updates `gridSumSq rho` by
`x² - rho(r₀, c₀)²`. -/
lemma gridSumSq_updateGrid2D {H W : ℕ} (rho : Grid2D H W) (r₀ : Fin H) (c₀ : Fin W) (x : ℝ) :
    gridSumSq (updateGrid2D rho r₀ c₀ x) = gridSumSq rho - (rho r₀ c₀) ^ 2 + x ^ 2 := by
  simp only [gridSumSq_def]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r₀),
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r₀)]
  have hrestR :
      ∑ r ∈ Finset.univ.erase r₀, ∑ c : Fin W, (updateGrid2D rho r₀ c₀ x r c) ^ 2 =
      ∑ r ∈ Finset.univ.erase r₀, ∑ c : Fin W, (rho r c) ^ 2 := by
    refine Finset.sum_congr rfl fun r hr ↦ Finset.sum_congr rfl fun c _ ↦ ?_
    have hne : r ≠ r₀ := (Finset.mem_erase.mp hr).1
    simp [updateGrid2D_def, hne]
  rw [hrestR]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ c₀),
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ c₀)]
  have hrestC :
      ∑ c ∈ Finset.univ.erase c₀, (updateGrid2D rho r₀ c₀ x r₀ c) ^ 2 =
      ∑ c ∈ Finset.univ.erase c₀, (rho r₀ c) ^ 2 := by
    refine Finset.sum_congr rfl fun c hc ↦ ?_
    have hne : c ≠ c₀ := (Finset.mem_erase.mp hc).1
    simp [updateGrid2D_def, hne]
  rw [hrestC, updateGrid2D_self]
  ring

/-- Non-degenerate cell area `0 < cellArea2D a₁ a₂` implies `l₁ > 0`, `l₂ > 0`, and
`sin θ > 0`. -/
theorem pos_invariants_of_cellArea2D_pos {a₁ a₂ : EuclideanSpace ℝ (Fin 2)}
    (hArea : 0 < cellArea2D a₁ a₂) :
    0 < cellLength1 a₁ ∧ 0 < cellLength2 a₂ ∧ 0 < Real.sin (cellAngle a₁ a₂) := by
  have hprod : 0 < cellLength1 a₁ * cellLength2 a₂ * Real.sin (cellAngle a₁ a₂) := by
    rwa [← cellArea2D_eq_mul_sin_angle]
  have hl1_nonneg : 0 ≤ cellLength1 a₁ := by
    rw [cellLength1_def]
    exact norm_nonneg a₁
  have hl2_nonneg : 0 ≤ cellLength2 a₂ := by
    rw [cellLength2_def]
    exact norm_nonneg a₂
  have hsin_nonneg : 0 ≤ Real.sin (cellAngle a₁ a₂) := by
    rw [cellAngle_def]
    exact InnerProductGeometry.sin_angle_nonneg a₁ a₂
  have hl1_ne : cellLength1 a₁ ≠ 0 := by
    intro h0
    rw [h0, zero_mul, zero_mul] at hprod
    exact lt_irrefl 0 hprod
  have hl2_ne : cellLength2 a₂ ≠ 0 := by
    intro h0
    rw [h0, mul_zero, zero_mul] at hprod
    exact lt_irrefl 0 hprod
  have hsin_ne : Real.sin (cellAngle a₁ a₂) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hprod
    exact lt_irrefl 0 hprod
  exact ⟨lt_of_le_of_ne hl1_nonneg hl1_ne.symm,
    lt_of_le_of_ne hl2_nonneg hl2_ne.symm,
    lt_of_le_of_ne hsin_nonneg hsin_ne.symm⟩

/-- **Exact coordinate derivative of the continuum-discretized enthalpic term (Eq. (12),
)**: on any non-degenerate cell (`0 < cellArea2D a₁ a₂`), `sin θ > 0`
cancels between `Δl₁ Δl₂ sin θ` and `|a₁ × a₂| = l₁ l₂ sin θ`, yielding partial derivative
`-(2 χN / (l₁ l₂)) Δl₁ Δl₂ ρ(r₀, c₀)` at `t = 0`. -/
theorem hasDerivAt_enthalpic_coord {H W : ℕ} [NeZero H] [NeZero W]
    (chiN : ℝ) (a₁ a₂ : EuclideanSpace ℝ (Fin 2)) (hArea : 0 < cellArea2D a₁ a₂)
    (f : ℝ) (rho : Grid2D H W) (r₀ : Fin H) (c₀ : Fin W) :
    let l1 := cellLength1 a₁
    let l2 := cellLength2 a₂
    let theta := cellAngle a₁ a₂
    HasDerivAt
      (fun t : ℝ ↦
        chiN * f - (chiN / cellArea2D a₁ a₂) *
          discreteIntegralRhoSq l1 l2 theta (updateGrid2D rho r₀ c₀ (rho r₀ c₀ + t)))
      (-(2 * chiN / (l1 * l2)) * (l1 / (H : ℝ)) * (l2 / (W : ℝ)) * rho r₀ c₀) 0 := by
  intro l1 l2 theta
  obtain ⟨hl1, hl2, hsin⟩ := pos_invariants_of_cellArea2D_pos hArea
  have hl1' : l1 ≠ 0 := ne_of_gt hl1
  have hl2' : l2 ≠ 0 := ne_of_gt hl2
  have hsin' : Real.sin theta ≠ 0 := ne_of_gt hsin
  have hH : (H : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne H)
  have hW : (W : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne W)
  have hrew :
      (fun t : ℝ ↦
        chiN * f - (chiN / cellArea2D a₁ a₂) *
          discreteIntegralRhoSq l1 l2 theta (updateGrid2D rho r₀ c₀ (rho r₀ c₀ + t))) =
      (fun t : ℝ ↦
        chiN * f - (chiN / (l1 * l2)) * ((l1 / (H : ℝ)) * (l2 / (W : ℝ)) *
          (gridSumSq rho + 2 * rho r₀ c₀ * t + t ^ 2))) := by
    ext t
    rw [cellArea2D_eq_mul_sin_angle, discreteIntegralRhoSq_def, gridSumSq_updateGrid2D]
    change chiN * f - (chiN / (l1 * l2 * Real.sin theta)) *
        ((l1 / (H : ℝ)) * (l2 / (W : ℝ)) * Real.sin theta *
          (gridSumSq rho - rho r₀ c₀ ^ 2 + (rho r₀ c₀ + t) ^ 2)) = _
    field_simp [hl1', hl2', hsin', hH, hW]
    ring
  rw [hrew]
  have hd : HasDerivAt
      (fun t : ℝ ↦
        chiN * f - (chiN / (l1 * l2)) * ((l1 / (H : ℝ)) * (l2 / (W : ℝ)) *
          (gridSumSq rho + 2 * rho r₀ c₀ * t + t ^ 2)))
      (0 - (chiN / (l1 * l2)) * ((l1 / (H : ℝ)) * (l2 / (W : ℝ)) *
        (0 + 2 * rho r₀ c₀ * 1 + 2 * 0 ^ 1))) 0 := by
    refine (hasDerivAt_const (0 : ℝ) (chiN * f)).fun_sub ?_
    refine ((((hasDerivAt_const (0 : ℝ) (gridSumSq rho)).fun_add
      ((hasDerivAt_id (0 : ℝ)).const_mul (2 * rho r₀ c₀))).fun_add ?_).const_mul _).const_mul _
    simpa using (hasDerivAt_pow 2 (0 : ℝ))
  convert hd using 1
  ring

/-- **Surrogate Hamiltonian coordinate gradient identity (Eq. (12), )**:
at any grid field `rho` where `t ↦ net.eval ... (updateGrid2D rho r₀ c₀ (rho r₀ c₀ + t))` is
differentiable at `0`, `gradGrid2D (surrogateHamiltonian net ...)` equals
`-(2 χN / (l₁ l₂)) Δl₁ Δl₂ ρ + gradGrid2D (net.eval ...)`. -/
theorem gradGrid2D_surrogateHamiltonian {H W : ℕ} [NeZero H] [NeZero W]
    (net : ScftHamiltonianCNN) (chiN : ℝ) (a₁ a₂ : EuclideanSpace ℝ (Fin 2))
    (hArea : 0 < cellArea2D a₁ a₂) (f : ℝ) (rho : Grid2D H W) (r₀ : Fin H) (c₀ : Fin W)
    (hDiff : DifferentiableAt ℝ
      (fun t : ℝ ↦
        net.eval chiN (cellLength1 a₁) (cellLength2 a₂) (cellAngle a₁ a₂) f
          (updateGrid2D rho r₀ c₀ (rho r₀ c₀ + t))) 0) :
    let l1 := cellLength1 a₁
    let l2 := cellLength2 a₂
    let theta := cellAngle a₁ a₂
    gradGrid2D (surrogateHamiltonian net chiN a₁ a₂ hArea f) rho r₀ c₀ =
      -(2 * chiN / (l1 * l2)) * (l1 / (H : ℝ)) * (l2 / (W : ℝ)) * rho r₀ c₀ +
        gradGrid2D (net.eval chiN l1 l2 theta f) rho r₀ c₀ := by
  intro l1 l2 theta
  simp only [gradGrid2D_apply, surrogateHamiltonian_def]
  have hEnth := hasDerivAt_enthalpic_coord chiN a₁ a₂ hArea f rho r₀ c₀
  exact (hEnth.add hDiff.hasDerivAt).deriv

end DiscreteGradient

/-! ### Network-Coupled Sobolev Loss Equivalence Eqs. (10)–(13) and Saddle-Point Optimality -/

section SobolevLoss

/-- A single training data point `(x_i, H_i)` for Sobolev-space training of `ScftHamiltonianCNN`
(Section 3.2, Eqs. (10)–(13)), carrying non-degenerate 2D cell vectors `a₁, a₂`
(`0 < cellArea2D a₁ a₂`). -/
structure ScftTrainingSample (H W : ℕ) where
  /-- Segregation strength `χN_i`. -/
  chiN : ℝ
  /-- First 2D cell lattice vector `a_{1i}`. -/
  a₁ : EuclideanSpace ℝ (Fin 2)
  /-- Second 2D cell lattice vector `a_{2i}`. -/
  a₂ : EuclideanSpace ℝ (Fin 2)
  /-- Non-degeneracy of the cell parallelogram (`|a_{1i} × a_{2i}| > 0`). -/
  hArea : 0 < cellArea2D a₁ a₂
  /-- Component-A volume fraction `f_i`. -/
  f : ℝ
  /-- Reference SCFT saddle-point density field `ρ_i`. -/
  rho : Grid2D H W
  /-- Reference SCFT Hamiltonian value `H_i`. -/
  hTarget : ℝ

namespace ScftTrainingSample

/-- First cell side length `l_{1i} = ‖a_{1i}‖`. -/
noncomputable def l1 {H W : ℕ} (d : ScftTrainingSample H W) : ℝ :=
  cellLength1 d.a₁

/-- Second cell side length `l_{2i} = ‖a_{2i}‖`. -/
noncomputable def l2 {H W : ℕ} (d : ScftTrainingSample H W) : ℝ :=
  cellLength2 d.a₂

/-- Cell angle `θ_i = angle(a_{1i}, a_{2i})`. -/
noncomputable def theta {H W : ℕ} (d : ScftTrainingSample H W) : ℝ :=
  cellAngle d.a₁ d.a₂

/-- Remainder training target `R_i` (Eq. (11), , corrected with
`cellArea2D a₁ a₂ = l_{1i} l_{2i} sin θ_i`):
`R_i = H_i - χN_i f_i + (χN_i / |a_{1i} × a_{2i}|) ∫ ρ_i² dr`. -/
noncomputable def remainderTarget {H W : ℕ} [NeZero H] [NeZero W]
    (d : ScftTrainingSample H W) : ℝ :=
  d.hTarget - d.chiN * d.f +
    (d.chiN / cellArea2D d.a₁ d.a₂) * discreteIntegralRhoSq d.l1 d.l2 d.theta d.rho

/-- Remainder network evaluation `NN(x_i)` on sample `d`. -/
noncomputable def evalNN {H W : ℕ} [NeZero H] [NeZero W]
    (d : ScftTrainingSample H W) (net : ScftHamiltonianCNN) : ℝ :=
  net.eval d.chiN d.l1 d.l2 d.theta d.f d.rho

/-- Surrogate Hamiltonian evaluation `H̃(x_i)` on sample `d`. -/
noncomputable def evalSurrogateH {H W : ℕ} [NeZero H] [NeZero W]
    (d : ScftTrainingSample H W) (net : ScftHamiltonianCNN) : ℝ :=
  surrogateHamiltonian net d.chiN d.a₁ d.a₂ d.hArea d.f d.rho

/-- Coordinate gradient `∇_ρ NN(x_i)` of the remainder network on sample `d`. -/
noncomputable def gradNN {H W : ℕ} [NeZero H] [NeZero W]
    (d : ScftTrainingSample H W) (net : ScftHamiltonianCNN) : Grid2D H W :=
  gradGrid2D (net.eval d.chiN d.l1 d.l2 d.theta d.f) d.rho

/-- Coordinate gradient `∇_ρ H̃(x_i)` of the surrogate Hamiltonian on sample `d`. -/
noncomputable def gradSurrogateH {H W : ℕ} [NeZero H] [NeZero W]
    (d : ScftTrainingSample H W) (net : ScftHamiltonianCNN) : Grid2D H W :=
  gradGrid2D (surrogateHamiltonian net d.chiN d.a₁ d.a₂ d.hArea d.f) d.rho

/-- Enthalpic gradient target `(2 χN_i / (l_{1i} l_{2i})) Δl_{1i} Δl_{2i} ρ_i` in Eq. (13). -/
noncomputable def enthalpyGradTarget {H W : ℕ} [NeZero H] [NeZero W]
    (d : ScftTrainingSample H W) : Grid2D H W :=
  Matrix.of fun r c ↦
    (2 * d.chiN / (d.l1 * d.l2)) * (d.l1 / posDenom H) * (d.l2 / posDenom W) * d.rho r c

/-- Coordinate-wise differentiability of `net.eval` at `d.rho`. -/
def DifferentiableNNAt {H W : ℕ} [NeZero H] [NeZero W]
    (d : ScftTrainingSample H W) (net : ScftHamiltonianCNN) : Prop :=
  ∀ (r : Fin H) (c : Fin W),
    DifferentiableAt ℝ
      (fun t : ℝ ↦ net.eval d.chiN d.l1 d.l2 d.theta d.f (updateGrid2D d.rho r c (d.rho r c + t)))
      0

/-- `ScftHamiltonianCNN.zero` is coordinate-wise differentiable at every training sample. -/
theorem differentiableNNAt_zero {H W : ℕ} [NeZero H] [NeZero W] (d : ScftTrainingSample H W) :
    d.DifferentiableNNAt ScftHamiltonianCNN.zero := by
  intro r c
  simp only [ScftHamiltonianCNN.eval_zero]
  exact differentiableAt_const 0

lemma evalSurrogateH_sub_hTarget {H W : ℕ} [NeZero H] [NeZero W]
    (d : ScftTrainingSample H W) (net : ScftHamiltonianCNN) :
    d.evalSurrogateH net - d.hTarget = d.evalNN net - d.remainderTarget := by
  simp only [evalSurrogateH, surrogateHamiltonian_def, evalNN, remainderTarget, l1, l2, theta]
  ring

theorem gradSurrogateH_eq {H W : ℕ} [NeZero H] [NeZero W]
    (d : ScftTrainingSample H W) (net : ScftHamiltonianCNN)
    (hDiff : d.DifferentiableNNAt net) :
    d.gradSurrogateH net = d.gradNN net - d.enthalpyGradTarget := by
  ext r c
  have hrc := gradGrid2D_surrogateHamiltonian net d.chiN d.a₁ d.a₂ d.hArea d.f d.rho r c
    (hDiff r c)
  simp only [gradSurrogateH, gradNN, enthalpyGradTarget, posDenom_eq, l1, l2, theta,
    Matrix.sub_apply, Matrix.of_apply] at hrc ⊢
  linarith

end ScftTrainingSample

/-- Sobolev-space training objective in Hamiltonian form (Eq. (10), ), evaluated
directly on `net : ScftHamiltonianCNN` and `gradGrid2D`:
`C(α) = ∑_i (H̃(x_i) - H_i)² + β ∑_i ‖∇_ρ H̃(x_i)‖_F²`. -/
noncomputable def sobolevHamiltonianLoss {N_T H W : ℕ} [NeZero H] [NeZero W]
    (net : ScftHamiltonianCNN) (samples : Fin N_T → ScftTrainingSample H W) (β : ℝ) : ℝ :=
  (∑ i : Fin N_T, ((samples i).evalSurrogateH net - (samples i).hTarget) ^ 2) +
    β * ∑ i : Fin N_T, (Matrix.matrixFrobNorm ((samples i).gradSurrogateH net)) ^ 2

lemma sobolevHamiltonianLoss_def {N_T H W : ℕ} [NeZero H] [NeZero W]
    (net : ScftHamiltonianCNN) (samples : Fin N_T → ScftTrainingSample H W) (β : ℝ) :
    sobolevHamiltonianLoss net samples β =
      (∑ i : Fin N_T, ((samples i).evalSurrogateH net - (samples i).hTarget) ^ 2) +
        β * ∑ i : Fin N_T, (Matrix.matrixFrobNorm ((samples i).gradSurrogateH net)) ^ 2 := by
  rfl

/-- Sobolev-space training objective in remainder form (Eq. (13), ), evaluated
directly on `net : ScftHamiltonianCNN` and `gradGrid2D`:
`C(α) = ∑_i (NN(x_i) - R_i)² +`
`β ∑_i ‖∇_ρ NN(x_i) - (2χN_i / (l_{1i} l_{2i})) Δl_{1i} Δl_{2i} ρ_i‖_F²`. -/
noncomputable def sobolevRemainderLoss {N_T H W : ℕ} [NeZero H] [NeZero W]
    (net : ScftHamiltonianCNN) (samples : Fin N_T → ScftTrainingSample H W) (β : ℝ) : ℝ :=
  (∑ i : Fin N_T, ((samples i).evalNN net - (samples i).remainderTarget) ^ 2) +
    β * ∑ i : Fin N_T,
      (Matrix.matrixFrobNorm
        ((samples i).gradNN net - (samples i).enthalpyGradTarget)) ^ 2

lemma sobolevRemainderLoss_def {N_T H W : ℕ} [NeZero H] [NeZero W]
    (net : ScftHamiltonianCNN) (samples : Fin N_T → ScftTrainingSample H W) (β : ℝ) :
    sobolevRemainderLoss net samples β =
      (∑ i : Fin N_T, ((samples i).evalNN net - (samples i).remainderTarget) ^ 2) +
        β * ∑ i : Fin N_T,
          (Matrix.matrixFrobNorm
            ((samples i).gradNN net - (samples i).enthalpyGradTarget)) ^ 2 := by
  rfl

/-- **Exact equivalence of Eqs. (10) and (13) ( and )**:
when `net.eval` is coordinate-wise differentiable at each training density `ρ_i` (for example on
`ScftHamiltonianCNN.unitPositive` or `ScftHamiltonianCNN.zero`), the Hamiltonian Sobolev loss equals
the remainder Sobolev loss identically. -/
theorem sobolevHamiltonianLoss_eq_sobolevRemainderLoss {N_T H W : ℕ} [NeZero H] [NeZero W]
    (net : ScftHamiltonianCNN) (samples : Fin N_T → ScftTrainingSample H W) (β : ℝ)
    (hDiff : ∀ i : Fin N_T, (samples i).DifferentiableNNAt net) :
    sobolevHamiltonianLoss net samples β = sobolevRemainderLoss net samples β := by
  simp only [sobolevHamiltonianLoss_def, sobolevRemainderLoss_def,
    ScftTrainingSample.evalSurrogateH_sub_hTarget]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [(samples i).gradSurrogateH_eq net (hDiff i)]

/-- For `β ≥ 0`, the Sobolev loss `C(α)` is nonnegative. -/
theorem sobolevRemainderLoss_nonneg {N_T H W : ℕ} [NeZero H] [NeZero W]
    (net : ScftHamiltonianCNN) (samples : Fin N_T → ScftTrainingSample H W)
    {β : ℝ} (hβ : 0 ≤ β) :
    0 ≤ sobolevRemainderLoss net samples β := by
  rw [sobolevRemainderLoss_def]
  refine add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) ?_
  exact mul_nonneg hβ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- **Saddle-point vanishing-gradient characterization (Section 3.2, line 312)**:
for `β > 0` and coordinate-wise differentiable `net` at the training samples, `C(α) = 0` if and
only if at every training sample `i`, `surrogateHamiltonian net` matches `H_i` AND has vanishing
coordinate gradient `gradGrid2D (surrogateHamiltonian net ...) = 0`. -/
theorem sobolevRemainderLoss_eq_zero_iff {N_T H W : ℕ} [NeZero H] [NeZero W]
    (net : ScftHamiltonianCNN) (samples : Fin N_T → ScftTrainingSample H W)
    {β : ℝ} (hβ : 0 < β)
    (hDiff : ∀ i : Fin N_T, (samples i).DifferentiableNNAt net) :
    sobolevRemainderLoss net samples β = 0 ↔
      ∀ i : Fin N_T,
        (samples i).evalSurrogateH net = (samples i).hTarget ∧
        (samples i).gradSurrogateH net = 0 := by
  rw [← sobolevHamiltonianLoss_eq_sobolevRemainderLoss net samples β hDiff,
    sobolevHamiltonianLoss_def]
  have h1Nonneg : 0 ≤ ∑ i : Fin N_T, ((samples i).evalSurrogateH net - (samples i).hTarget) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h2Nonneg : 0 ≤ β * ∑ i : Fin N_T,
      (Matrix.matrixFrobNorm ((samples i).gradSurrogateH net)) ^ 2 :=
    mul_nonneg hβ.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  constructor
  · intro h0 i
    obtain ⟨hValSum, hGradSumMul⟩ := (add_eq_zero_iff_of_nonneg h1Nonneg h2Nonneg).mp h0
    have hValSq := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg _).mp hValSum
      i (Finset.mem_univ i)
    have hValEq : (samples i).evalSurrogateH net = (samples i).hTarget :=
      sub_eq_zero.mp (sq_eq_zero_iff.mp hValSq)
    have hGradSum : ∑ j : Fin N_T,
        (Matrix.matrixFrobNorm ((samples j).gradSurrogateH net)) ^ 2 = 0 :=
      (mul_eq_zero.mp hGradSumMul).resolve_left (ne_of_gt hβ)
    have hGradSq := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg _).mp hGradSum
      i (Finset.mem_univ i)
    have hGradNorm : Matrix.matrixFrobNorm ((samples i).gradSurrogateH net) = 0 :=
      sq_eq_zero_iff.mp hGradSq
    exact ⟨hValEq, Matrix.matrixFrobNorm_eq_zero_iff.mp hGradNorm⟩
  · intro hall
    have hValSum :
        ∑ i : Fin N_T, ((samples i).evalSurrogateH net - (samples i).hTarget) ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [(hall i).1, sub_self, sq, zero_mul]
    have hGradSum :
        ∑ i : Fin N_T, (Matrix.matrixFrobNorm ((samples i).gradSurrogateH net)) ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [(hall i).2, Matrix.matrixFrobNorm_zero, sq, zero_mul]
    rw [hValSum, hGradSum, mul_zero, add_zero]

private lemma differentiableAt_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (x : ℝ)
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x) :
    DifferentiableAt ℝ (fun t ↦ ∑ i ∈ s, f i t) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact differentiableAt_const 0
  | @insert a s ha ih =>
      have heq : (fun t ↦ ∑ i ∈ insert a s, f i t) = fun t ↦ f a t + ∑ i ∈ s, f i t := by
        ext t
        exact Finset.sum_insert ha
      rw [heq]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_finset_sum {ι X : Type*} [TopologicalSpace X]
    (s : Finset ι) (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact continuous_const
  | @insert a s ha ih =>
      have heq : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
        ext x
        exact Finset.sum_insert ha
      rw [heq]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma differentiableAt_relu_comp_pos {g : ℝ → ℝ} {t₀ : ℝ}
    (hgCont : Continuous g) (hgDiff : DifferentiableAt ℝ g t₀) (hgPos : 0 < g t₀) :
    DifferentiableAt ℝ (fun t ↦ NeuralNetwork.relu (g t)) t₀ ∧ 0 < NeuralNetwork.relu (g t₀) := by
  have hev : ∀ᶠ t in nhds t₀, 0 < g t :=
    hgCont.continuousAt.preimage_mem_nhds (isOpen_Ioi.mem_nhds hgPos)
  have heq : (fun t ↦ NeuralNetwork.relu (g t)) =ᶠ[nhds t₀] g :=
    hev.mono fun _ ht ↦ NeuralNetwork.relu_eq_self_of_nonneg ht.le
  refine ⟨hgDiff.congr_of_eventuallyEq heq, ?_⟩
  rw [NeuralNetwork.relu_eq_self_of_nonneg hgPos.le]
  exact hgPos

private lemma convStage_smooth {cIn cOut H W : ℕ} [NeZero H] [NeZero W]
    (X : ℝ → FeatureMap2D cIn H W)
    (hCont : ∀ ch r c, Continuous (fun t ↦ X t ch r c))
    (hDiff : ∀ ch r c, DifferentiableAt ℝ (fun t ↦ X t ch r c) 0)
    (hNonneg : ∀ ch r c, 0 ≤ X 0 ch r c)
    (L : Conv2dCircLayer cIn cOut 5) (hwNonneg : ∀ cout cin u v, 0 ≤ L.weight cout cin u v)
    (hbPos : ∀ cout, 0 < L.bias cout) :
    let Y : ℝ → FeatureMap2D cOut H W := fun t ↦
      actFeatureMap2D NeuralNetwork.relu (L.eval (X t))
    (∀ cout r c, Continuous (fun t ↦ Y t cout r c)) ∧
    (∀ cout r c, DifferentiableAt ℝ (fun t ↦ Y t cout r c) 0) ∧
    (∀ cout r c, 0 ≤ Y 0 cout r c) := by
  intro Y
  let Z : ℝ → FeatureMap2D cOut H W := fun t ↦ L.eval (X t)
  have hZCont : ∀ cout r c, Continuous (fun t ↦ Z t cout r c) := by
    intro cout r c
    simp only [Z, Conv2dCircLayer.eval_apply, circPatch_apply]
    refine continuous_const.add (continuous_finset_sum Finset.univ _ fun cin _ ↦
      continuous_finset_sum Finset.univ _ fun u _ ↦
        continuous_finset_sum Finset.univ _ fun v _ ↦
          (hCont cin _ _).const_mul _)
  have hZDiff : ∀ cout r c, DifferentiableAt ℝ (fun t ↦ Z t cout r c) 0 := by
    intro cout r c
    simp only [Z, Conv2dCircLayer.eval_apply, circPatch_apply]
    refine (differentiableAt_const _).add (differentiableAt_finset_sum Finset.univ _ 0 fun cin _ ↦
      differentiableAt_finset_sum Finset.univ _ 0 fun u _ ↦
        differentiableAt_finset_sum Finset.univ _ 0 fun v _ ↦
          (hDiff cin _ _).const_mul _)
  have hZPos : ∀ cout r c, 0 < Z 0 cout r c := by
    intro cout r c
    simp only [Z, Conv2dCircLayer.eval_apply, circPatch_apply]
    have hsum : 0 ≤ ∑ cin : Fin cIn, ∑ u : Fin 5, ∑ v : Fin 5,
        L.weight cout cin u v * X 0 cin (r + Fin.ofNat H u.val - Fin.ofNat H (circPadSize 5))
          (c + Fin.ofNat W v.val - Fin.ofNat W (circPadSize 5)) :=
      Finset.sum_nonneg fun cin _ ↦ Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦
        mul_nonneg (hwNonneg cout cin u v) (hNonneg cin _ _)
    linarith [hbPos cout]
  refine ⟨fun cout r c ↦ ?_, fun cout r c ↦ ?_, fun cout r c ↦ ?_⟩
  · have hEq : (fun t ↦ Y t cout r c) = fun t ↦ NeuralNetwork.relu (Z t cout r c) :=
      funext fun t ↦ actFeatureMap2D_apply _ _ _ _ _
    rw [hEq]
    exact NeuralNetwork.continuous_relu.comp (hZCont cout r c)
  · have hEq : (fun t ↦ Y t cout r c) = fun t ↦ NeuralNetwork.relu (Z t cout r c) :=
      funext fun t ↦ actFeatureMap2D_apply _ _ _ _ _
    rw [hEq]
    exact (differentiableAt_relu_comp_pos (hZCont cout r c) (hZDiff cout r c) (hZPos cout r c)).1
  · simp only [Y, actFeatureMap2D_apply]
    exact NeuralNetwork.relu_nonneg _

private lemma affineStage_smooth {m n : ℕ}
    (x : ℝ → Fin m → ℝ)
    (hCont : ∀ j, Continuous (fun t ↦ x t j))
    (hDiff : ∀ j, DifferentiableAt ℝ (fun t ↦ x t j) 0)
    (hNonneg : ∀ j, 0 ≤ x 0 j)
    (L : NeuralNetwork.AffineLayer m n)
    (hwNonneg : ∀ i j, 0 ≤ L.weight i j) (hbPos : ∀ i, 0 < L.bias i) :
    let y : ℝ → Fin n → ℝ := fun t ↦ NeuralNetwork.multidimAct NeuralNetwork.relu (L.eval (x t))
    (∀ i, Continuous (fun t ↦ y t i)) ∧
    (∀ i, DifferentiableAt ℝ (fun t ↦ y t i) 0) ∧
    (∀ i, 0 ≤ y 0 i) := by
  intro y
  have hzCont : ∀ i, Continuous (fun t ↦ L.eval (x t) i) := by
    intro i
    simp only [NeuralNetwork.AffineLayer.eval_apply, Matrix.mulVec, dotProduct]
    exact (continuous_finset_sum Finset.univ _ fun j _ ↦ (hCont j).const_mul _).add
      continuous_const
  have hzDiff : ∀ i, DifferentiableAt ℝ (fun t ↦ L.eval (x t) i) 0 := by
    intro i
    simp only [NeuralNetwork.AffineLayer.eval_apply, Matrix.mulVec, dotProduct]
    exact (differentiableAt_finset_sum Finset.univ _ 0 fun j _ ↦ (hDiff j).const_mul _).add
      (differentiableAt_const _)
  have hzPos : ∀ i, 0 < L.eval (x 0) i := by
    intro i
    simp only [NeuralNetwork.AffineLayer.eval_apply, Matrix.mulVec, dotProduct]
    have hsum : 0 ≤ ∑ j : Fin m, L.weight i j * x 0 j :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (hwNonneg i j) (hNonneg j)
    linarith [hbPos i]
  refine ⟨fun i ↦ NeuralNetwork.continuous_relu.comp (hzCont i), fun i ↦ ?_,
      fun i ↦ NeuralNetwork.relu_nonneg _⟩
  exact (differentiableAt_relu_comp_pos (hzCont i) (hzDiff i) (hzPos i)).1

/-- Any `ScftHamiltonianCNN` with nonnegative weights and strictly positive hidden biases is
coordinate-wise differentiable at every nonnegative grid with nonnegative physical parameters. -/
theorem differentiableNNAt_of_nonneg_weights_pos_bias {H W : ℕ} [NeZero H] [NeZero W]
    (net : ScftHamiltonianCNN)
    (hc1W : ∀ cout cin u v, 0 ≤
      net.conv1.weight cout cin u v) (hc1B : ∀ cout, 0 < net.conv1.bias cout)
    (hc2W : ∀ cout cin u v, 0 ≤
      net.conv2.weight cout cin u v) (hc2B : ∀ cout, 0 < net.conv2.bias cout)
    (hc3W : ∀ cout cin u v, 0 ≤
      net.conv3.weight cout cin u v) (hc3B : ∀ cout, 0 < net.conv3.bias cout)
    (hc4W : ∀ cout cin u v, 0 ≤
      net.conv4.weight cout cin u v) (hc4B : ∀ cout, 0 < net.conv4.bias cout)
    (hc5W : ∀ cout cin u v, 0 ≤
      net.conv5.weight cout cin u v) (hc5B : ∀ cout, 0 < net.conv5.bias cout)
    (hf1W : ∀ i j, 0 ≤ net.fc1.weight i j) (hf1B : ∀ i, 0 < net.fc1.bias i)
    (hf2W : ∀ i j, 0 ≤ net.fc2.weight i j) (hf2B : ∀ i, 0 < net.fc2.bias i)
    (hf3W : ∀ i j, 0 ≤ net.fc3.weight i j) (hf3B : ∀ i, 0 < net.fc3.bias i)
    (d : ScftTrainingSample H W) (hchiN : 0 ≤ d.chiN) (hf : 0 ≤ d.f)
    (hrho : ∀ r c, 0 ≤ d.rho r c) :
    d.DifferentiableNNAt net := by
  intro r₀ c₀
  let rhoPath : ℝ → Grid2D H W := fun t ↦ updateGrid2D d.rho r₀ c₀ (d.rho r₀ c₀ + t)
  have hrhoCont : ∀ ch : Fin 1, ∀ r c,
      Continuous (fun t ↦ (fun _ : Fin 1 ↦ rhoPath t) ch r c) := by
    intro _ r c
    simp only [rhoPath, updateGrid2D, Matrix.of_apply]
    split_ifs
    · exact continuous_const.add continuous_id
    · exact continuous_const
  have hrhoDiff : ∀ ch : Fin 1, ∀ r c,
      DifferentiableAt ℝ (fun t ↦ (fun _ : Fin 1 ↦ rhoPath t) ch r c) 0 := by
    intro _ r c
    simp only [rhoPath, updateGrid2D, Matrix.of_apply]
    split_ifs
    · exact (differentiableAt_const _).add differentiableAt_id
    · exact differentiableAt_const _
  have hrhoNonneg : ∀ ch : Fin 1, ∀ r c, 0 ≤ (fun _ : Fin 1 ↦ rhoPath 0) ch r c := by
    intro _ r c
    simp only [rhoPath, updateGrid2D, Matrix.of_apply]
    split_ifs
    · linarith [hrho r₀ c₀]
    · exact hrho r c
  obtain ⟨h1C, h1D, h1N⟩ := convStage_smooth (fun t _ ↦ rhoPath t)
    hrhoCont hrhoDiff hrhoNonneg net.conv1 hc1W hc1B
  obtain ⟨h2C, h2D, h2N⟩ := convStage_smooth _ h1C h1D h1N net.conv2 hc2W hc2B
  obtain ⟨h3C, h3D, h3N⟩ := convStage_smooth _ h2C h2D h2N net.conv3 hc3W hc3B
  obtain ⟨h4C, h4D, h4N⟩ := convStage_smooth _ h3C h3D h3N net.conv4 hc4W hc4B
  obtain ⟨h5C, h5D, h5N⟩ := convStage_smooth _ h4C h4D h4N net.conv5 hc5W hc5B
  let params : Fin 5 → ℝ := ![d.chiN, d.l1, d.l2, d.theta, d.f]
  have hparamsNonneg : ∀ j : Fin 5, 0 ≤ params j := by
    intro j
    fin_cases j
    · exact hchiN
    · simp [params, ScftTrainingSample.l1, cellLength1_def]
    · simp [params, ScftTrainingSample.l2, cellLength2_def]
    · simp [params, ScftTrainingSample.theta, cellAngle_def, InnerProductGeometry.angle_nonneg]
    · exact hf
  let feat5 : ℝ → FeatureMap2D 8 H W := fun t ↦
    actFeatureMap2D NeuralNetwork.relu
      (net.conv5.eval
        (actFeatureMap2D NeuralNetwork.relu (net.conv4.eval
          (actFeatureMap2D NeuralNetwork.relu (net.conv3.eval
            (actFeatureMap2D NeuralNetwork.relu (net.conv2.eval
              (actFeatureMap2D NeuralNetwork.relu
                (net.conv1.eval (fun _ ↦ rhoPath t))))))))))
  let x0 : ℝ → Fin (8 + 5) → ℝ := fun t ↦
    concatParams (globalAvgPool2D (feat5 t)) params
  have hx0Cont : ∀ j : Fin (8 + 5), Continuous (fun t ↦ x0 t j) := by
    refine Fin.addCases ?_ ?_
    · intro i
      dsimp only [x0]
      simp only [concatParams_left, globalAvgPool2D_apply]
      exact (continuous_finset_sum Finset.univ _ fun r _ ↦
        continuous_finset_sum Finset.univ _ fun c _ ↦ h5C i r c).const_mul _
    · intro k
      dsimp only [x0]
      simp only [concatParams_right]
      exact continuous_const
  have hx0Diff : ∀ j : Fin (8 + 5), DifferentiableAt ℝ (fun t ↦ x0 t j) 0 := by
    refine Fin.addCases ?_ ?_
    · intro i
      dsimp only [x0]
      simp only [concatParams_left, globalAvgPool2D_apply]
      exact (differentiableAt_finset_sum Finset.univ _ 0 fun r _ ↦
        differentiableAt_finset_sum Finset.univ _ 0 fun c _ ↦ h5D i r c).const_mul _
    · intro k
      dsimp only [x0]
      simp only [concatParams_right]
      exact differentiableAt_const _
  have hx0Nonneg : ∀ j : Fin (8 + 5), 0 ≤ x0 0 j := by
    refine Fin.addCases ?_ ?_
    · intro i
      dsimp only [x0, feat5]
      rw [concatParams_left]
      simp only [globalAvgPool2D_apply]
      exact mul_nonneg (by positivity)
        (Finset.sum_nonneg fun r _ ↦ Finset.sum_nonneg fun c _ ↦ h5N i r c)
    · intro k
      dsimp only [x0]
      rw [concatParams_right]
      exact hparamsNonneg k
  obtain ⟨hf1C, hf1D, hf1N⟩ := affineStage_smooth x0 hx0Cont hx0Diff hx0Nonneg net.fc1 hf1W hf1B
  obtain ⟨hf2C, hf2D, hf2N⟩ := affineStage_smooth _ hf1C hf1D hf1N net.fc2 hf2W hf2B
  obtain ⟨_, hf3D, _⟩ := affineStage_smooth _ hf2C hf2D hf2N net.fc3 hf3W hf3B
  have hOut :
      (fun t : ℝ ↦ net.eval d.chiN d.l1 d.l2 d.theta d.f (rhoPath t)) =
      fun t : ℝ ↦
        net.fc4.eval
          (NeuralNetwork.multidimAct NeuralNetwork.relu
            (net.fc3.eval
              (NeuralNetwork.multidimAct NeuralNetwork.relu
                (net.fc2.eval
                  (NeuralNetwork.multidimAct NeuralNetwork.relu
                    (net.fc1.eval (x0 t))))))) 0 := by
    ext t
    exact net.eval_eq d.chiN d.l1 d.l2 d.theta d.f (rhoPath t)
  rw [hOut]
  simp only [NeuralNetwork.AffineLayer.eval_apply, Matrix.mulVec, dotProduct]
  exact (differentiableAt_finset_sum Finset.univ _ 0 fun j _ ↦ (hf3D j).const_mul _).add
    (differentiableAt_const _)

/-- `ScftHamiltonianCNN.unitPositive` is coordinate-wise differentiable at every nonnegative grid
with nonnegative physical parameters. -/
theorem differentiableNNAt_unitPositive {H W : ℕ} [NeZero H] [NeZero W]
    (d : ScftTrainingSample H W) (hchiN : 0 ≤ d.chiN) (hf : 0 ≤ d.f)
    (hrho : ∀ r c, 0 ≤ d.rho r c) :
    d.DifferentiableNNAt ScftHamiltonianCNN.unitPositive := by
  refine differentiableNNAt_of_nonneg_weights_pos_bias ScftHamiltonianCNN.unitPositive
    (fun _ _ u v ↦ by
      simp only [ScftHamiltonianCNN.unitPositive_conv1_weight]
      split_ifs <;> norm_num)
    (fun _ ↦ by norm_num)
    (fun _ cin u v ↦ by
      simp only [ScftHamiltonianCNN.unitPositive_conv2_weight]
      split_ifs <;> norm_num)
    (fun _ ↦ by norm_num)
    (fun _ cin u v ↦ by
      simp only [ScftHamiltonianCNN.unitPositive_conv3_weight]
      split_ifs <;> norm_num)
    (fun _ ↦ by norm_num)
    (fun _ cin u v ↦ by
      simp only [ScftHamiltonianCNN.unitPositive_conv4_weight]
      split_ifs <;> norm_num)
    (fun _ ↦ by norm_num)
    (fun _ cin u v ↦ by
      simp only [ScftHamiltonianCNN.unitPositive_conv5_weight]
      split_ifs <;> norm_num)
    (fun _ ↦ by norm_num)
    (fun _ j ↦ by
      simp only [ScftHamiltonianCNN.unitPositive_fc1_weight]
      split_ifs <;> norm_num)
    (fun _ ↦ by norm_num)
    (fun _ j ↦ by
      simp only [ScftHamiltonianCNN.unitPositive_fc2_weight]
      split_ifs <;> norm_num)
    (fun _ ↦ by norm_num)
    (fun _ j ↦ by
      simp only [ScftHamiltonianCNN.unitPositive_fc3_weight]
      split_ifs <;> norm_num)
    (fun _ ↦ by norm_num)
    d hchiN hf hrho

private lemma unitConv1_eval {H W : ℕ} [NeZero H] [NeZero W] (X : Grid2D H W) (cout : Fin 8)
    (r : Fin H) (c : Fin W) (hX : ∀ i j, 0 ≤ X i j) :
    actFeatureMap2D NeuralNetwork.relu
      (ScftHamiltonianCNN.unitPositive.conv1.eval (fun _ : Fin 1 ↦ X)) cout r c =
      X r c + 1 := by
  have hpad : circPadSize 5 = 2 := by simp [circPadSize_def]
  simp only [actFeatureMap2D_apply, Conv2dCircLayer.eval_apply,
    ScftHamiltonianCNN.unitPositive_conv1_weight, ScftHamiltonianCNN.unitPositive_conv1_bias,
    Fin.sum_univ_one, circPatch_apply, hpad]
  have hzero : ∀ (u v : Fin 5), ¬ (u = 2 ∧ v = 2) →
      (if u = 2 ∧ v = 2 then (1 : ℝ) else 0) *
        X (r + Fin.ofNat H u.val - Fin.ofNat H 2) (c + Fin.ofNat W v.val - Fin.ofNat W 2) = 0 :=
    fun u v huv ↦ by simp [huv]
  have h22 : (if (2 : Fin 5) = 2 ∧ (2 : Fin 5) = 2 then (1 : ℝ) else 0) *
      X (r + Fin.ofNat H 2 - Fin.ofNat H 2) (c + Fin.ofNat W 2 - Fin.ofNat W 2) = X r c := by
    simp [add_sub_cancel_right]
  have hsum : (∑ x : Fin 5, ∑ x_1 : Fin 5,
      (if x = 2 ∧ x_1 = 2 then (1 : ℝ) else 0) *
        X (r + Fin.ofNat H ↑x - Fin.ofNat H 2) (c + Fin.ofNat W ↑x_1 - Fin.ofNat W 2)) =
      X r c := by
    rw [Finset.sum_eq_single (2 : Fin 5) (fun u _ hu ↦ Finset.sum_eq_zero fun v _ ↦
      hzero u v (fun h ↦ hu h.1)) (fun h ↦ absurd (Finset.mem_univ 2) h)]
    rw [Finset.sum_eq_single (2 : Fin 5) (fun v _ hv ↦
      hzero 2 v (fun h ↦ hv h.2)) (fun h ↦ absurd (Finset.mem_univ 2) h)]
    exact h22
  rw [hsum, add_comm]
  exact NeuralNetwork.relu_eq_self_of_nonneg (by linarith [hX r c])

private lemma unitConvNext_eval {cIn cOut H W : ℕ} [NeZero H] [NeZero W] [NeZero cIn]
    (L : Conv2dCircLayer cIn cOut 5)
    (hw : ∀ cout cin u v, L.weight cout cin u v = if cin = 0 ∧ u = 2 ∧ v = 2 then 1 else 0)
    (hb : ∀ cout, L.bias cout = 1)
    (X : FeatureMap2D cIn H W) (cout : Fin cOut) (r : Fin H) (c : Fin W)
    (hX : ∀ i j, 0 ≤ X 0 i j) :
    actFeatureMap2D NeuralNetwork.relu (L.eval X) cout r c = X 0 r c + 1 := by
  have hpad : circPadSize 5 = 2 := by simp [circPadSize_def]
  simp only [actFeatureMap2D_apply, Conv2dCircLayer.eval_apply, hw, hb, circPatch_apply, hpad]
  have hsum : (∑ cin : Fin cIn, ∑ u : Fin 5, ∑ v : Fin 5,
      (if cin = 0 ∧ u = 2 ∧ v = 2 then (1 : ℝ) else 0) *
        X cin (r + Fin.ofNat H ↑u - Fin.ofNat H 2) (c + Fin.ofNat W ↑v - Fin.ofNat W 2)) =
      X 0 r c := by
    have h0 : (0 : Fin cIn) ∈ (Finset.univ : Finset (Fin cIn)) := Finset.mem_univ 0
    rw [Finset.sum_eq_single 0 (fun cin _ hcin ↦ Finset.sum_eq_zero fun u _ ↦
      Finset.sum_eq_zero fun v _ ↦ by simp [hcin])
      (fun h ↦ absurd h0 h)]
    rw [Finset.sum_eq_single (2 : Fin 5) (fun u _ hu ↦ Finset.sum_eq_zero fun v _ ↦
      by simp [hu])
      (fun h ↦ absurd (Finset.mem_univ 2) h)]
    rw [Finset.sum_eq_single (2 : Fin 5) (fun v _ hv ↦
      by simp [hv])
      (fun h ↦ absurd (Finset.mem_univ 2) h)]
    simp [add_sub_cancel_right]
  rw [hsum, add_comm]
  exact NeuralNetwork.relu_eq_self_of_nonneg (by linarith [hX r c])

private lemma unitAffine_eval {m n : ℕ} [NeZero m] (L : NeuralNetwork.AffineLayer m n)
    (hw : ∀ i j, L.weight i j = if j = 0 then 1 else 0)
    (hb : ∀ i, L.bias i = 1) (x : Fin m → ℝ) (i : Fin n) (hx : 0 ≤ x 0) :
    NeuralNetwork.multidimAct NeuralNetwork.relu (L.eval x) i = x 0 + 1 := by
  simp only [NeuralNetwork.multidimAct_def, NeuralNetwork.AffineLayer.eval_apply, Matrix.mulVec,
    dotProduct, hw, hb]
  have hsum : (∑ j : Fin m, (if j = 0 then (1 : ℝ) else 0) * x j) = x 0 := by
    rw [Finset.sum_eq_single 0
      (fun j _ hj ↦ by simp [hj])
      (fun h ↦ absurd (Finset.mem_univ 0) h)]
    simp
  rw [hsum]
  exact NeuralNetwork.relu_eq_self_of_nonneg (by linarith)

/-- **Unconditional non-degenerate joint-hypothesis witness for Sobolev training (Section 3.2)**:
for the concrete non-zero architecture `net = ScftHamiltonianCNN.unitPositive`
(`net ≠ ScftHamiltonianCNN.zero`), parameter `β = 1 > 0`, and a non-degenerate `2 × 2`
orthogonal-cell training sample (`χN = 16`, `a₁ = (4, 0)`, `a₂ = (0, 4)`, `f = 0.35`, `ρ > 0`),
`net` is coordinate-wise differentiable at the sample, has non-zero coordinate gradient
`gradNN ≠ 0`, satisfies exact loss equivalence `sobolevHamiltonianLoss = sobolevRemainderLoss`,
and achieves exact zero Sobolev loss `C(α) = 0` at the stationary target. -/
theorem sobolevTraining_nonvacuous :
    ∃ (net : ScftHamiltonianCNN) (samples : Fin 1 → ScftTrainingSample 2 2) (β : ℝ),
      net ≠ ScftHamiltonianCNN.zero ∧
      0 < β ∧
      (∀ i : Fin 1, (samples i).DifferentiableNNAt net) ∧
      (samples 0).gradNN net 0 0 ≠ 0 ∧
      sobolevHamiltonianLoss net samples β = sobolevRemainderLoss net samples β ∧
      sobolevRemainderLoss net samples β = 0 := by
  let net : ScftHamiltonianCNN := ScftHamiltonianCNN.unitPositive
  let a₁ : EuclideanSpace ℝ (Fin 2) := !₂[4, 0]
  let a₂ : EuclideanSpace ℝ (Fin 2) := !₂[0, 4]
  have hArea : 0 < cellArea2D a₁ a₂ := by
    simp [cellArea2D_def, a₁, a₂]
  let rho : Grid2D 2 2 := Matrix.of fun _ _ ↦ (1 : ℝ)
  have hrhoNN : ∀ r c, 0 ≤ rho r c := fun _ _ ↦ by norm_num [rho]
  have hevalGrid : ∀ (chiN l1 l2 theta f : ℝ) (g : Grid2D 2 2), (∀ r c, 0 ≤ g r c) →
      net.eval chiN l1 l2 theta f g =
        ((1 / 4 : ℝ) * ∑ r : Fin 2, ∑ c : Fin 2, g r c) + 8 := by
    intro chiN l1 l2 theta f g hg
    rw [net.eval_eq]
    have h1 : ∀ cout r c,
        actFeatureMap2D NeuralNetwork.relu (net.conv1.eval (fun _ : Fin 1 ↦ g)) cout r c =
          g r c + 1 :=
      fun cout r c ↦ unitConv1_eval g cout r c hg
    have h1NN : ∀ r c,
        0 ≤ actFeatureMap2D NeuralNetwork.relu (net.conv1.eval (fun _ : Fin 1 ↦ g)) 0 r c :=
      fun r c ↦ by rw [h1]; linarith [hg r c]
    have h2 : ∀ cout r c,
        actFeatureMap2D NeuralNetwork.relu (net.conv2.eval
          (actFeatureMap2D NeuralNetwork.relu (net.conv1.eval (fun _ : Fin 1 ↦ g)))) cout r c =
          g r c + 2 := by
      intro cout r c
      rw [unitConvNext_eval net.conv2
        ScftHamiltonianCNN.unitPositive_conv2_weight ScftHamiltonianCNN.unitPositive_conv2_bias
        _ cout r c h1NN, h1]
      ring
    have h2NN : ∀ r c, 0 ≤ actFeatureMap2D NeuralNetwork.relu (net.conv2.eval
        (actFeatureMap2D NeuralNetwork.relu (net.conv1.eval (fun _ : Fin 1 ↦ g)))) 0 r c :=
      fun r c ↦ by rw [h2]; linarith [hg r c]
    have h3 : ∀ cout r c,
        actFeatureMap2D NeuralNetwork.relu (net.conv3.eval
          (actFeatureMap2D NeuralNetwork.relu (net.conv2.eval
            (actFeatureMap2D NeuralNetwork.relu (net.conv1.eval (fun _ : Fin 1 ↦ g)))))) cout r c =
          g r c + 3 := by
      intro cout r c
      rw [unitConvNext_eval net.conv3
        ScftHamiltonianCNN.unitPositive_conv3_weight ScftHamiltonianCNN.unitPositive_conv3_bias
        _ cout r c h2NN, h2]
      ring
    have h3NN : ∀ r c, 0 ≤ actFeatureMap2D NeuralNetwork.relu (net.conv3.eval
        (actFeatureMap2D NeuralNetwork.relu (net.conv2.eval
          (actFeatureMap2D NeuralNetwork.relu (net.conv1.eval (fun _ : Fin 1 ↦ g)))))) 0 r c :=
      fun r c ↦ by rw [h3]; linarith [hg r c]
    have h4 : ∀ cout r c,
        actFeatureMap2D NeuralNetwork.relu (net.conv4.eval
          (actFeatureMap2D NeuralNetwork.relu (net.conv3.eval
            (actFeatureMap2D NeuralNetwork.relu (net.conv2.eval
              (actFeatureMap2D NeuralNetwork.relu
                (net.conv1.eval (fun _ : Fin 1 ↦ g)))))))) cout r c =
          g r c + 4 := by
      intro cout r c
      rw [unitConvNext_eval net.conv4
        ScftHamiltonianCNN.unitPositive_conv4_weight ScftHamiltonianCNN.unitPositive_conv4_bias
        _ cout r c h3NN, h3]
      ring
    have h4NN : ∀ r c, 0 ≤ actFeatureMap2D NeuralNetwork.relu (net.conv4.eval
        (actFeatureMap2D NeuralNetwork.relu (net.conv3.eval
          (actFeatureMap2D NeuralNetwork.relu (net.conv2.eval
            (actFeatureMap2D NeuralNetwork.relu
              (net.conv1.eval (fun _ : Fin 1 ↦ g)))))))) 0 r c :=
      fun r c ↦ by rw [h4]; linarith [hg r c]
    have h5 : ∀ cout r c,
        actFeatureMap2D NeuralNetwork.relu (net.conv5.eval
          (actFeatureMap2D NeuralNetwork.relu (net.conv4.eval
            (actFeatureMap2D NeuralNetwork.relu (net.conv3.eval
              (actFeatureMap2D NeuralNetwork.relu (net.conv2.eval
                (actFeatureMap2D NeuralNetwork.relu
                  (net.conv1.eval (fun _ : Fin 1 ↦ g)))))))))) cout r c =
          g r c + 5 := by
      intro cout r c
      rw [unitConvNext_eval net.conv5
        ScftHamiltonianCNN.unitPositive_conv5_weight ScftHamiltonianCNN.unitPositive_conv5_bias
        _ cout r c h4NN, h4]
      ring
    set x0 := concatParams (globalAvgPool2D (actFeatureMap2D NeuralNetwork.relu
      (net.conv5.eval
        (actFeatureMap2D NeuralNetwork.relu (net.conv4.eval
          (actFeatureMap2D NeuralNetwork.relu (net.conv3.eval
            (actFeatureMap2D NeuralNetwork.relu (net.conv2.eval
              (actFeatureMap2D NeuralNetwork.relu
                (net.conv1.eval (fun _ : Fin 1 ↦ g))))))))))))
      ![chiN, l1, l2, theta, f]
    have hx00 : x0 0 = ((1 / 4 : ℝ) * ∑ r : Fin 2, ∑ c : Fin 2, g r c) + 5 := by
      change concatParams _ _ (Fin.castAdd 5 (0 : Fin 8)) = _
      rw [concatParams_left]
      simp only [globalAvgPool2D_apply]
      have hsum5 : (∑ r : Fin 2, ∑ c : Fin 2,
          actFeatureMap2D NeuralNetwork.relu (net.conv5.eval
            (actFeatureMap2D NeuralNetwork.relu (net.conv4.eval
              (actFeatureMap2D NeuralNetwork.relu (net.conv3.eval
                (actFeatureMap2D NeuralNetwork.relu (net.conv2.eval
                  (actFeatureMap2D NeuralNetwork.relu
                    (net.conv1.eval (fun _ : Fin 1 ↦ g)))))))))) 0 r c) =
          (∑ r : Fin 2, ∑ c : Fin 2, g r c) + 20 := by
        simp only [h5, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        ring
      rw [hsum5]
      ring
    have hx0NN : 0 ≤ x0 0 := by
      rw [hx00]
      have hs : 0 ≤ ∑ r : Fin 2, ∑ c : Fin 2, g r c :=
        Finset.sum_nonneg fun r _ ↦ Finset.sum_nonneg fun c _ ↦ hg r c
      linarith
    have hf1 : ∀ i, NeuralNetwork.multidimAct NeuralNetwork.relu (net.fc1.eval x0) i = x0 0 + 1 :=
      fun i ↦ unitAffine_eval net.fc1
        ScftHamiltonianCNN.unitPositive_fc1_weight ScftHamiltonianCNN.unitPositive_fc1_bias
        x0 i hx0NN
    have hf1NN : 0 ≤ NeuralNetwork.multidimAct NeuralNetwork.relu (net.fc1.eval x0) 0 := by
      rw [hf1]; linarith
    have hf2 : ∀ i, NeuralNetwork.multidimAct NeuralNetwork.relu
        (net.fc2.eval (NeuralNetwork.multidimAct NeuralNetwork.relu (net.fc1.eval x0))) i =
        x0 0 + 2 := fun i ↦ by
      rw [unitAffine_eval net.fc2
        ScftHamiltonianCNN.unitPositive_fc2_weight ScftHamiltonianCNN.unitPositive_fc2_bias
        _ i hf1NN, hf1]
      ring
    have hf2NN : 0 ≤ NeuralNetwork.multidimAct NeuralNetwork.relu
        (net.fc2.eval (NeuralNetwork.multidimAct NeuralNetwork.relu (net.fc1.eval x0))) 0 := by
      rw [hf2]; linarith
    have hf3 : ∀ i, NeuralNetwork.multidimAct NeuralNetwork.relu
        (net.fc3.eval (NeuralNetwork.multidimAct NeuralNetwork.relu
          (net.fc2.eval (NeuralNetwork.multidimAct NeuralNetwork.relu (net.fc1.eval x0))))) i =
        x0 0 + 3 := fun i ↦ by
      rw [unitAffine_eval net.fc3
        ScftHamiltonianCNN.unitPositive_fc3_weight ScftHamiltonianCNN.unitPositive_fc3_bias
        _ i hf2NN, hf2]
      ring
    simp only [NeuralNetwork.AffineLayer.eval_apply, Matrix.mulVec, dotProduct, net,
      ScftHamiltonianCNN.unitPositive_fc4_weight, ScftHamiltonianCNN.unitPositive_fc4_bias]
    rw [Finset.sum_eq_single (0 : Fin 16) (fun j _ hj ↦ by simp [hj])
      (fun h ↦ absurd (Finset.mem_univ 0) h)]
    simp only [↓reduceIte, one_mul, add_zero]
    change NeuralNetwork.multidimAct NeuralNetwork.relu
      (net.fc3.eval (NeuralNetwork.multidimAct NeuralNetwork.relu
        (net.fc2.eval (NeuralNetwork.multidimAct NeuralNetwork.relu (net.fc1.eval x0))))) 0 = _
    rw [hf3, hx00]
    ring
  let chiNStar : ℝ := 1 / 2
  let fStar : ℝ := 0.35
  let hStat : ℝ :=
    chiNStar * fStar - (chiNStar / cellArea2D a₁ a₂) *
        discreteIntegralRhoSq (cellLength1 a₁) (cellLength2 a₂) (cellAngle a₁ a₂) rho +
      net.eval chiNStar (cellLength1 a₁) (cellLength2 a₂) (cellAngle a₁ a₂) fStar rho
  let d : ScftTrainingSample 2 2 :=
    { chiN := chiNStar
      a₁ := a₁
      a₂ := a₂
      hArea := hArea
      f := fStar
      rho := rho
      hTarget := hStat }
  have hevalPath : ∀ t : ℝ, -1 ≤ t →
      net.eval d.chiN d.l1 d.l2 d.theta d.f (updateGrid2D d.rho 0 0 (d.rho 0 0 + t)) =
        (1 / 4 : ℝ) * t + 9 := by
    intro t ht
    have hgNN : ∀ r c, 0 ≤ updateGrid2D d.rho 0 0 (d.rho 0 0 + t) r c := by
      intro r c
      simp only [updateGrid2D, Matrix.of_apply, d, rho]
      split_ifs <;> linarith
    rw [hevalGrid _ _ _ _ _ _ hgNN]
    simp [updateGrid2D, d, rho, Fin.sum_univ_two]
    ring
  have hgrad00 : d.gradNN net 0 0 = (1 / 4 : ℝ) := by
    have hev : (fun t : ℝ ↦
        net.eval d.chiN d.l1 d.l2 d.theta d.f (updateGrid2D d.rho 0 0 (d.rho 0 0 + t)))
        =ᶠ[nhds 0] fun t : ℝ ↦ (1 / 4 : ℝ) * t + 9 := by
      have hmem : Set.Ioi (-1 : ℝ) ∈ nhds (0 : ℝ) := isOpen_Ioi.mem_nhds (by norm_num)
      exact Filter.eventually_of_mem hmem fun t ht ↦ hevalPath t (le_of_lt ht)
    have hderiv : HasDerivAt (fun t : ℝ ↦ (1 / 4 : ℝ) * t + 9) (1 / 4 : ℝ) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (1 / 4 : ℝ)).add_const (9 : ℝ)
    exact (hderiv.congr_of_eventuallyEq hev).deriv
  have hgradAll : ∀ r c, d.gradNN net r c = (1 / 4 : ℝ) := by
    intro r c
    have hshiftRho : shiftGrid2D (r, c) d.rho = d.rho := by
      ext i j
      simp [shiftGrid2D_apply, d, rho]
    have hcomm := gradGrid2D_shiftGrid2D (net.eval d.chiN d.l1 d.l2 d.theta d.f) (r, c)
      (fun g ↦ net.thm_cnn_shift_invariance d.chiN d.l1 d.l2 d.theta d.f (r, c) g) d.rho
    have hrc := congrFun (congrFun hcomm r) c
    simp only [hshiftRho, shiftGrid2D_apply, sub_self] at hrc
    change d.gradNN net r c = gradGrid2D (net.eval d.chiN d.l1 d.l2 d.theta d.f) d.rho 0 0
      at hrc
    exact hrc.trans hgrad00
  have hl1 : d.l1 = 4 := by
    have hsq : ‖a₁‖ ^ 2 = (4 : ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [a₁, Fin.sum_univ_two]
    have hnonneg : 0 ≤ ‖a₁‖ := norm_nonneg a₁
    rw [ScftTrainingSample.l1, cellLength1_def]
    nlinarith
  have hl2 : d.l2 = 4 := by
    have hsq : ‖a₂‖ ^ 2 = (4 : ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [a₂, Fin.sum_univ_two]
    have hnonneg : 0 ≤ ‖a₂‖ := norm_nonneg a₂
    rw [ScftTrainingSample.l2, cellLength2_def]
    nlinarith
  have henthStar :
      (2 * chiNStar / (d.l1 * d.l2)) * (d.l1 / posDenom 2) * (d.l2 / posDenom 2) * 1 =
        (1 / 4 : ℝ) := by
    rw [hl1, hl2, posDenom_eq]
    norm_num [chiNStar]
  have hDiff : d.DifferentiableNNAt net :=
    differentiableNNAt_unitPositive d (by norm_num [d, chiNStar]) (by norm_num [d, fStar]) hrhoNN
  have hStatCond : d.evalSurrogateH net = d.hTarget ∧ d.gradSurrogateH net = 0 := by
    refine ⟨?_, ?_⟩
    · simp only [ScftTrainingSample.evalSurrogateH, surrogateHamiltonian_def, d, hStat]
    · rw [d.gradSurrogateH_eq net hDiff]
      ext r c
      have h1 := hgradAll r c
      have h2 : d.enthalpyGradTarget r c = (1 / 4 : ℝ) := by
        simp only [ScftTrainingSample.enthalpyGradTarget, Matrix.of_apply, d, rho]
        exact henthStar
      simp [h1, h2]
  refine ⟨net, fun _ ↦ d, 1, ScftHamiltonianCNN.unitPositive_ne_zero, by norm_num,
    fun _ ↦ hDiff, ?_,
    sobolevHamiltonianLoss_eq_sobolevRemainderLoss net (fun _ ↦ d) 1 (fun _ ↦ hDiff), ?_⟩
  · rw [hgrad00]
    norm_num
  · exact (sobolevRemainderLoss_eq_zero_iff net (fun _ ↦ d) (by norm_num) (fun _ ↦ hDiff)).mpr
      fun _ ↦ hStatCond

end SobolevLoss

end Papers.arxiv_2212_10478
