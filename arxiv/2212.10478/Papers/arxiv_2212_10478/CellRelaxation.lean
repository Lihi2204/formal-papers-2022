module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yao Xuan, Kris T. Delaney, Hector D.
   Ceniceros, Glenn H. Fredrickson, "Machine Learning and Polymer Self-Consistent Field Theory
   in Two Spatial Dimensions", arXiv:2212.10478 (v2), https://arxiv.org/abs/2212.10478, DOI:
   https://doi.org/10.1063/5.0142608. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.BoxProjection.ExtendedBox
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2212_10478.ScftGAN

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cell Size Relaxation, Projected Mini-Batch SGD, and `p6mm` Symmetry Search

This module formalizes the downstream cell-parameter optimization framework of Xuan, Delaney,
Ceniceros, and Fredrickson (`arXiv:2212.10478v2`, Section 5.3–5.4, ,
, Eqs. (18)–(19)):

1. **Canonical Euclidean box domain and projection (`BoxProjection.extendedBox`,
   `BoxProjection.extendedEuclideanBoxProj`)**: we represent cell parameter triples
   `c = (l₁, l₂, θ)` in `EuclideanSpace ℝ (Fin 3)` and define the canonical 2D diblock search box
   `scftCellBoxSet = [3, 5.5] × [3, 5.5] × [π / 2, 5π / 6]` (`scftBoxLower`, `scftBoxUpper`),
   proving `scftIsExtendedBox`, strict area positivity `scftCellBox_area_pos` across
   `scftCellBoxSet`, and `1`-Lipschitz / idempotent / feasible Euclidean projection via
   `BoxProjection.extendedEuclideanBoxProj`.
2. **Coupled Monte Carlo objective Eq. (19), projected mini-batch SGD
   Eq. (20), and descent / multi-start guarantees**:
   - `cellSurrogateHamiltonian` (`H̃` in cell coordinates `(l₁, l₂, θ)` with `0 < l₁ l₂ sin θ`).
   - `mcExpectedHamiltonian` (`(1 / N_e) ∑_{i=1}^{N_e} H̃(c, χN, f, G(c, χN, f, z_i))` with
     `[NeZero N_e]`, coupled directly to `cellSurrogateHamiltonian` and `ScftGenerator`).
   - `rawSampleCellObjective` (un-clamped smooth extension on `(0, ∞) × (0, ∞) × (0, π) ⊃
     scftCellBoxSet` agreeing identically with `sampleCellObjective` on `scftCellBoxSet`,
     avoiding box-boundary clamping kinks in `deriv`), `projectedMiniBatchSGDStep` applying
     `projectScftCellBox` after taking the gradient step `c - η • avgGrad`, box feasibility,
     projected-SGD descent step contraction (`projectedSGDStep_dist_sq_le`), and multi-start
     candidate optimality (`multiStartSelectCell_le_mcExpected`).
3. **Hexagonal `p6mm` symmetry subspace (`l₁ = l₂`, `θ = 2π / 3`), chain rule, and global vs.
   `p6mm` infimum comparison (lines 642–646)**:
   - `isP6mmCell`, `p6mmEmbed l = !₂[l, l, 2π / 3]`, equivalence `mem_scftP6mmSet_iff`,
     inclusion `scftP6mmSet ⊆ scftCellBoxSet`, chain-rule derivative `hasDerivAt_p6mm_objective`
     (`f' !₂[1, 0, 0] + f' !₂[0, 1, 0]`), and continuous `sInf` comparison
     `csInf_scftCellBox_le_csInf_p6mm` proving the global infimum over `scftCellBoxSet` is bounded
     above by the `p6mm` infimum over `{c ∈ scftCellBoxSet | isP6mmCell c}`.

## Main declarations

- `Papers.arxiv_2212_10478.CellVec`, `Papers.arxiv_2212_10478.scftBoxLower`,
  `Papers.arxiv_2212_10478.scftBoxUpper`, `Papers.arxiv_2212_10478.scftCellBoxSet`,
  `Papers.arxiv_2212_10478.projectScftCellBox`
- `Papers.arxiv_2212_10478.scftIsExtendedBox`, `Papers.arxiv_2212_10478.scftCellBox_area_pos`,
  `Papers.arxiv_2212_10478.projectScftCellBox_properties`
- `Papers.arxiv_2212_10478.cellSurrogateHamiltonian`,
  `Papers.arxiv_2212_10478.rawSampleCellObjective`,
  `Papers.arxiv_2212_10478.rawSampleCellObjective_eq_of_mem`,
  `Papers.arxiv_2212_10478.mcExpectedHamiltonian`,
  `Papers.arxiv_2212_10478.projectedMiniBatchSGDStep`,
  `Papers.arxiv_2212_10478.projectedSGDStep_dist_sq_le`,
  `Papers.arxiv_2212_10478.multiStartSelectCell`,
  `Papers.arxiv_2212_10478.multiStartSelectCell_le_mcExpected`
- `Papers.arxiv_2212_10478.isP6mmCell`, `Papers.arxiv_2212_10478.p6mmEmbed`,
  `Papers.arxiv_2212_10478.scftP6mmSet`, `Papers.arxiv_2212_10478.hasDerivAt_p6mm_objective`,
  `Papers.arxiv_2212_10478.csInf_scftCellBox_le_csInf_p6mm`

## Source correspondence

From `XDCF2020_v3.tex` (`arXiv:2212.10478v2`, Section 5.4):

- Eq. (19) (, line 626) & multi-start selection (lines 637–640):
  `cellSurrogateHamiltonian`, `mcExpectedHamiltonian`, `multiStartSelectCell`,
  `multiStartSelectCell_le_mcExpected`.
- Eq. (20) (, line 631) & bounded box projection (lines 633 & 647):
  `scftCellBoxSet`, `projectScftCellBox`, `projectScftCellBox_properties`,
  `rawSampleCellObjective`, `projectedMiniBatchSGDStep`, `projectedMiniBatchSGDRun_mem`,
  `projectedSGDStep_dist_sq_le`.
- `p6mm` symmetry search & chain rule (lines 642–646): `isP6mmCell`, `p6mmEmbed`, `scftP6mmSet`,
  `mem_scftP6mmSet_iff`, `hasDerivAt_p6mm_objective`, `csInf_scftCellBox_le_csInf_p6mm`.

## Formalization notes

None in this module (in Eq. (20), , the step-size factor `η` is implicit
in the notation; `projectedMiniBatchSGDStep` includes an explicit step size `η : ℝ`).
-/

public section

namespace Papers.arxiv_2212_10478

/-! ### Canonical Euclidean Cell Box `[3, 5.5] × [3, 5.5] × [π / 2, 5π / 6]` -/

section CellBox

/-- Three-dimensional Euclidean cell parameter vector `c = !₂[l₁, l₂, θ] ∈ ℝ³`
(Section 5.4, line 629). -/
abbrev CellVec : Type :=
  EuclideanSpace ℝ (Fin 3)

/-- Lower bound vector `(3, 3, π / 2)` of the canonical 2D diblock cell search domain
(Section 5, line 495 and Section 5.4, line 647). -/
noncomputable def scftBoxLower : Fin 3 → EReal :=
  ![((3 : ℝ) : EReal), ((3 : ℝ) : EReal), ((Real.pi / 2 : ℝ) : EReal)]

/-- Upper bound vector `(5.5, 5.5, 5π / 6)` of the canonical 2D diblock cell search domain. -/
noncomputable def scftBoxUpper : Fin 3 → EReal :=
  ![((5.5 : ℝ) : EReal), ((5.5 : ℝ) : EReal), ((5 * Real.pi / 6 : ℝ) : EReal)]

/-- Canonical closed cell search box `[3, 5.5] × [3, 5.5] × [π / 2, 5π / 6] ⊆ ℝ³` defined via
`BoxProjection.extendedBox`. -/
noncomputable def scftCellBoxSet : Set CellVec :=
  BoxProjection.extendedBox scftBoxLower scftBoxUpper

/-- Canonical Euclidean Hilbert-space projection onto `scftCellBoxSet` defined via
`BoxProjection.extendedEuclideanBoxProj`. -/
noncomputable def projectScftCellBox (c : CellVec) : CellVec :=
  BoxProjection.extendedEuclideanBoxProj scftBoxLower scftBoxUpper c

/-- `scftBoxLower` and `scftBoxUpper` form a valid nonempty `BoxProjection.IsExtendedBox`. -/
theorem scftIsExtendedBox : BoxProjection.IsExtendedBox scftBoxLower scftBoxUpper := by
  rw [BoxProjection.isExtendedBox_iff]
  intro i
  fin_cases i
  · simp [scftBoxLower, scftBoxUpper]; norm_num
  · simp [scftBoxLower, scftBoxUpper]; norm_num
  · simp only [scftBoxLower, scftBoxUpper, Fin.reduceFinMk, Matrix.cons_val]
    refine ⟨EReal.coe_le_coe_iff.mpr ?_, EReal.coe_ne_top _, EReal.coe_ne_bot _⟩
    linarith [Real.pi_pos]

/-- Coordinatewise characterization of membership `c ∈ scftCellBoxSet`. -/
theorem mem_scftCellBoxSet_iff {c : CellVec} :
    c ∈ scftCellBoxSet ↔
      3 ≤ c 0 ∧ c 0 ≤ 5.5 ∧
      3 ≤ c 1 ∧ c 1 ≤ 5.5 ∧
      Real.pi / 2 ≤ c 2 ∧ c 2 ≤ 5 * Real.pi / 6 := by
  rw [scftCellBoxSet, BoxProjection.mem_extendedBox_iff]
  constructor
  · intro h
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    simp only [scftBoxLower, scftBoxUpper, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, BoxProjection.extendedScalarInterval_coe_coe_eq_Icc, Set.mem_Icc] at h0 h1 h2
    exact ⟨h0.1, h0.2, h1.1, h1.2, h2.1, h2.2⟩
  · rintro ⟨h0a, h0b, h1a, h1b, h2a, h2b⟩ i
    fin_cases i
    · simp [scftBoxLower, scftBoxUpper,
        BoxProjection.extendedScalarInterval_coe_coe_eq_Icc, h0a, h0b]
    · simp [scftBoxLower, scftBoxUpper,
        BoxProjection.extendedScalarInterval_coe_coe_eq_Icc, h1a, h1b]
    · simp [scftBoxLower, scftBoxUpper,
        BoxProjection.extendedScalarInterval_coe_coe_eq_Icc, h2a, h2b]

/-- `scftCellBoxSet` is compact (closed and bounded in `EuclideanSpace ℝ (Fin 3)`). -/
theorem isCompact_scftCellBoxSet : IsCompact scftCellBoxSet := by
  have hClosed : IsClosed scftCellBoxSet :=
    BoxProjection.isClosed_extendedBox scftBoxLower scftBoxUpper
  refine Metric.isCompact_of_isClosed_isBounded hClosed ?_
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨12 + Real.pi, fun c hc ↦ ?_⟩
  rw [mem_scftCellBoxSet_iff] at hc
  rcases hc with ⟨h0a, h0b, h1a, h1b, h2a, h2b⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hc0 : |c 0| ≤ 6 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hc1 : |c 1| ≤ 6 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hc2 : |c 2| ≤ Real.pi := abs_le.mpr ⟨by linarith, by linarith⟩
  have hsq : ‖c‖ ^ 2 ≤ (12 + Real.pi) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
    nlinarith [abs_nonneg (c 0), abs_nonneg (c 1), abs_nonneg (c 2)]
  nlinarith [norm_nonneg c]

/-- Feasibility, fixed-point, idempotence, and Euclidean `1`-Lipschitz nonexpansiveness of
`projectScftCellBox` inherited from `BoxProjection.extendedEuclideanBoxProj`. -/
theorem projectScftCellBox_properties (x y : CellVec) :
    projectScftCellBox x ∈ scftCellBoxSet ∧
    (x ∈ scftCellBoxSet → projectScftCellBox x = x) ∧
    projectScftCellBox (projectScftCellBox x) = projectScftCellBox x ∧
    ‖projectScftCellBox x - projectScftCellBox y‖ ≤ ‖x - y‖ :=
  ⟨BoxProjection.extendedEuclideanBoxProj_mem scftIsExtendedBox x,
   fun hx ↦ BoxProjection.extendedEuclideanBoxProj_eq_self hx,
   BoxProjection.extendedEuclideanBoxProj_idem scftIsExtendedBox x,
   BoxProjection.norm_extendedEuclideanBoxProj_sub_le scftBoxLower scftBoxUpper x y⟩

/-- Non-degenerate cell area predicate `0 < l₁ * l₂ * sin θ` on `c = !₂[l₁, l₂, θ] ∈ ℝ³`. -/
noncomputable def cellVecArea (c : CellVec) : ℝ :=
  c 0 * c 1 * Real.sin (c 2)

/-- Every cell `c ∈ scftCellBoxSet` has strictly positive parallelogram area
`0 < c 0 * c 1 * sin (c 2)` (guarding the enthalpic denominator across `scftCellBoxSet`). -/
theorem scftCellBox_area_pos {c : CellVec} (hc : c ∈ scftCellBoxSet) :
    0 < cellVecArea c := by
  rw [mem_scftCellBoxSet_iff] at hc
  rcases hc with ⟨h0a, _, h1a, _, h2a, h2b⟩
  have hl1 : 0 < c 0 := by linarith
  have hl2 : 0 < c 1 := by linarith
  have htheta0 : 0 < c 2 := by linarith [Real.pi_pos]
  have hthetaPi : c 2 < Real.pi := by linarith [Real.pi_pos]
  exact mul_pos (mul_pos hl1 hl2) (Real.sin_pos_of_pos_of_lt_pi htheta0 hthetaPi)

end CellBox

/-! ### Coupled Monte Carlo Objective Eq. (19) and Projected Mini-Batch SGD Eq. (20) -/

section ProjectedSGD

/-- Surrogate Hamiltonian `H̃(c, χN, f, ρ)` evaluated in invariant cell coordinates
`c = !₂[l₁, l₂, θ]` with explicit non-degenerate area guard `0 < cellVecArea c`
(Section 5.4, Eq. (19), ). -/
noncomputable def cellSurrogateHamiltonian {H W : ℕ} [NeZero H] [NeZero W]
    (net : ScftHamiltonianCNN) (chiN f : ℝ) (c : CellVec) (_hArea : 0 < cellVecArea c)
    (rho : Grid2D H W) : ℝ :=
  chiN * f - (chiN / cellVecArea c) * discreteIntegralRhoSq (c 0) (c 1) (c 2) rho +
    net.eval chiN (c 0) (c 1) (c 2) f rho

/-- `cellSurrogateHamiltonian` at `!₂[‖a₁‖, ‖a₂‖, angle(a₁, a₂)]` equals `surrogateHamiltonian`. -/
theorem cellSurrogateHamiltonian_eq_surrogateHamiltonian {H W : ℕ} [NeZero H] [NeZero W]
    (net : ScftHamiltonianCNN) (chiN : ℝ) (a₁ a₂ : EuclideanSpace ℝ (Fin 2))
    (hArea : 0 < cellArea2D a₁ a₂) (f : ℝ) (rho : Grid2D H W) :
    let c : CellVec := !₂[cellLength1 a₁, cellLength2 a₂, cellAngle a₁ a₂]
    have hcArea : 0 < cellVecArea c := by
      simp only [c, cellVecArea, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rwa [← cellArea2D_eq_mul_sin_angle]
    cellSurrogateHamiltonian net chiN f c hcArea rho =
      surrogateHamiltonian net chiN a₁ a₂ hArea f rho := by
  simp only [cellSurrogateHamiltonian, cellVecArea, surrogateHamiltonian_def,
    cellArea2D_eq_mul_sin_angle, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]

/-- Condition vector `(χN, l₁, l₂, θ, f)` constructed from `chiN`, `f`, and `c : CellVec`. -/
def cellConditionVec5 (chiN f : ℝ) (c : CellVec) : Fin 5 → ℝ :=
  ![chiN, c 0, c 1, c 2, f]

/-- Single-noise coupled objective `H̃(c, χN, f, G(c, χN, f, z))` inside Eq. (19)
(, line 626), evaluated for `c ∈ scftCellBoxSet` using `scftCellBox_area_pos`
and `ScftGenerator.eval`. -/
noncomputable def sampleCellObjective (net : ScftHamiltonianCNN) (G : ScftGenerator)
    (chiN f : ℝ) (c : CellVec) (hc : c ∈ scftCellBoxSet) (z : Fin 16 → ℝ) : ℝ :=
  cellSurrogateHamiltonian net chiN f c (scftCellBox_area_pos hc)
    (G.eval (cellConditionVec5 chiN f c) z)

/-- **Monte Carlo empirical expectation `(1 / N_e) ∑_{i=1}^{N_e} H̃(c, χN, f, G(c, χN, f, z_i))`**
approximating Eq. (19) (, lines 626 & 630), guarded by `[NeZero N_e]` and
coupled directly to `ScftHamiltonianCNN` and `ScftGenerator`. -/
noncomputable def mcExpectedHamiltonian {N_e : ℕ} [NeZero N_e]
    (net : ScftHamiltonianCNN) (G : ScftGenerator) (chiN f : ℝ)
    (noises : Fin N_e → Fin 16 → ℝ) (c : CellVec) (hc : c ∈ scftCellBoxSet) : ℝ :=
  (1 / posDenom N_e) * ∑ i : Fin N_e, sampleCellObjective net G chiN f c hc (noises i)

/-- Coordinate gradient `∇_c φ(c) ∈ ℝ³` of a scalar function `φ : CellVec → ℝ`. -/
noncomputable def gradCellVec (φ : CellVec → ℝ) (c : CellVec) : CellVec :=
  !₂[deriv (fun t : ℝ ↦ φ (c + t • !₂[1, 0, 0])) 0,
     deriv (fun t : ℝ ↦ φ (c + t • !₂[0, 1, 0])) 0,
     deriv (fun t : ℝ ↦ φ (c + t • !₂[0, 0, 1])) 0]

/-- Un-clamped smooth single-noise objective
`c ↦ χN f - (χN / (c₀ c₁ sin c₂)) ∫ G(c, χN, f, z)² dr + NN(χN, c₀, c₁, c₂, f, G(c, χN, f, z))`
on `CellVec`. On the open neighborhood `{c | 0 < c₀ ∧ 0 < c₁ ∧ 0 < c₂ ∧ c₂ < π} ⊇ scftCellBoxSet`,
`0 < cellVecArea c` holds without boundary clamping kinks and `rawSampleCellObjective` agrees
identically with `sampleCellObjective`. -/
noncomputable def rawSampleCellObjective (net : ScftHamiltonianCNN) (G : ScftGenerator)
    (chiN f : ℝ) (z : Fin 16 → ℝ) (c : CellVec) : ℝ :=
  let rho := G.eval (cellConditionVec5 chiN f c) z
  chiN * f - (chiN / cellVecArea c) * discreteIntegralRhoSq (c 0) (c 1) (c 2) rho +
    net.eval chiN (c 0) (c 1) (c 2) f rho

/-- `rawSampleCellObjective` coincides identically with `sampleCellObjective` on
`scftCellBoxSet`. -/
theorem rawSampleCellObjective_eq_of_mem (net : ScftHamiltonianCNN) (G : ScftGenerator)
    (chiN f : ℝ) (z : Fin 16 → ℝ) {c : CellVec} (hc : c ∈ scftCellBoxSet) :
    rawSampleCellObjective net G chiN f z c = sampleCellObjective net G chiN f c hc z := by
  rfl

/-- **Projected mini-batch SGD iteration (Eq. (20), , lines 631–633)**:
`c^{n+1} = Proj_B(c^n - η * (1 / N_e) ∑_{i=1}^{N_e} ∇_c H̃(c^n, χN, f, G(c^n, χN, f, z^n_i)))`,
differentiating the un-clamped objective `rawSampleCellObjective` at `c^n` before projecting
the updated iterate onto `scftCellBoxSet` via `projectScftCellBox`. -/
noncomputable def projectedMiniBatchSGDStep {N_e : ℕ} [NeZero N_e]
    (net : ScftHamiltonianCNN) (G : ScftGenerator) (chiN f η : ℝ)
    (batchNoises : Fin N_e → Fin 16 → ℝ) (c : CellVec) : CellVec :=
  let avgGrad : CellVec :=
    (1 / posDenom N_e) • ∑ i : Fin N_e,
      gradCellVec (rawSampleCellObjective net G chiN f (batchNoises i)) c
  projectScftCellBox (c - η • avgGrad)

/-- Multi-step projected mini-batch SGD trajectory starting from `c₀`. -/
noncomputable def projectedMiniBatchSGDRun {N_e : ℕ} [NeZero N_e]
    (net : ScftHamiltonianCNN) (G : ScftGenerator) (chiN f η : ℝ)
    (batches : ℕ → Fin N_e → Fin 16 → ℝ) : ℕ → CellVec → CellVec
  | 0, c₀ => projectScftCellBox c₀
  | n + 1, c₀ =>
      projectedMiniBatchSGDStep net G chiN f η (batches n)
        (projectedMiniBatchSGDRun net G chiN f η batches n c₀)

/-- Every state along a projected mini-batch SGD trajectory lies in `scftCellBoxSet`. -/
theorem projectedMiniBatchSGDRun_mem {N_e : ℕ} [NeZero N_e]
    (net : ScftHamiltonianCNN) (G : ScftGenerator) (chiN f η : ℝ)
    (batches : ℕ → Fin N_e → Fin 16 → ℝ) (n : ℕ) (c₀ : CellVec) :
    projectedMiniBatchSGDRun net G chiN f η batches n c₀ ∈ scftCellBoxSet := by
  cases n with
  | zero => exact (projectScftCellBox_properties c₀ 0).1
  | succ n => exact (projectScftCellBox_properties _ 0).1

/-- **Projected SGD contraction identity on `scftCellBoxSet`**: for any target point
`c* ∈ scftCellBoxSet` and step vector `g ∈ ℝ³`, Euclidean nonexpansiveness of
`projectScftCellBox` yields
`‖Proj_B(c - η g) - c*‖² ≤ ‖c - c*‖² - 2 η ⟪g, c - c*⟫ + η² ‖g‖²`. -/
theorem projectedSGDStep_dist_sq_le {c cStar g : CellVec} (hcStar : cStar ∈ scftCellBoxSet)
    (η : ℝ) :
    ‖projectScftCellBox (c - η • g) - cStar‖ ^ 2 ≤
      ‖c - cStar‖ ^ 2 - 2 * η * inner ℝ g (c - cStar) + η ^ 2 * ‖g‖ ^ 2 := by
  have hfixed : projectScftCellBox cStar = cStar :=
    (projectScftCellBox_properties cStar 0).2.1 hcStar
  have hnonexp : ‖projectScftCellBox (c - η • g) - projectScftCellBox cStar‖ ≤
      ‖(c - η • g) - cStar‖ :=
    (projectScftCellBox_properties (c - η • g) cStar).2.2.2
  rw [hfixed] at hnonexp
  have hnn1 : 0 ≤ ‖projectScftCellBox (c - η • g) - cStar‖ := norm_nonneg _
  have hnn2 : 0 ≤ ‖(c - η • g) - cStar‖ := norm_nonneg _
  have hsq0 : ‖projectScftCellBox (c - η • g) - cStar‖ ^ 2 ≤ ‖(c - η • g) - cStar‖ ^ 2 :=
    sq_le_sq' (by linarith) hnonexp
  have heq : (c - η • g) - cStar = (c - cStar) - η • g := by abel
  rw [heq] at hsq0
  have hexpand : ‖(c - cStar) - η • g‖ ^ 2 =
      ‖c - cStar‖ ^ 2 - 2 * η * inner ℝ g (c - cStar) + η ^ 2 * ‖g‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inner_smul_right,
      real_inner_comm]
    ring
  linarith

/-- **Multi-start cell selection (Section 5.4, lines 637–640)**: among `M ≥ 1` feasible SGD
endpoints `{c̃_1, …, c̃_M}` in `scftCellBoxSet`, select one minimizing `mcExpectedHamiltonian`. -/
noncomputable def multiStartSelectCell {M N_e : ℕ} [NeZero M] [NeZero N_e]
    (net : ScftHamiltonianCNN) (G : ScftGenerator) (chiN f : ℝ)
    (evalNoises : Fin N_e → Fin 16 → ℝ)
    (candidates : Fin M → CellVec) (hCand : ∀ m : Fin M, candidates m ∈ scftCellBoxSet) :
    CellVec :=
  candidates
    (Finset.exists_min_image Finset.univ
      (fun m : Fin M ↦ mcExpectedHamiltonian net G chiN f evalNoises (candidates m) (hCand m))
      Finset.univ_nonempty).choose

/-- `multiStartSelectCell` belongs to `scftCellBoxSet` and achieves `mcExpectedHamiltonian`
at most that of every multi-start candidate `candidates m`. -/
theorem multiStartSelectCell_le_mcExpected {M N_e : ℕ} [NeZero M] [NeZero N_e]
    (net : ScftHamiltonianCNN) (G : ScftGenerator) (chiN f : ℝ)
    (evalNoises : Fin N_e → Fin 16 → ℝ)
    (candidates : Fin M → CellVec) (hCand : ∀ m : Fin M, candidates m ∈ scftCellBoxSet) :
    let cSel := multiStartSelectCell net G chiN f evalNoises candidates hCand
    ∃ hcSel : cSel ∈ scftCellBoxSet,
      ∀ m : Fin M,
        mcExpectedHamiltonian net G chiN f evalNoises cSel hcSel ≤
          mcExpectedHamiltonian net G chiN f evalNoises (candidates m) (hCand m) := by
  let idx := (Finset.exists_min_image Finset.univ
    (fun m : Fin M ↦ mcExpectedHamiltonian net G chiN f evalNoises (candidates m) (hCand m))
    Finset.univ_nonempty).choose
  have hspec := (Finset.exists_min_image Finset.univ
    (fun m : Fin M ↦ mcExpectedHamiltonian net G chiN f evalNoises (candidates m) (hCand m))
    Finset.univ_nonempty).choose_spec
  exact ⟨hCand idx, fun m ↦ hspec.2 m (Finset.mem_univ m)⟩

end ProjectedSGD

/-! ### Hexagonal `p6mm` Symmetry Sub-Domain, Chain Rule, and Continuous `sInf` Dominance -/

section HexagonalSymmetry

/-- Hexagonal `p6mm` cell symmetry condition `l₁ = l₂` and `θ = 2π / 3`
(Section 5.4, line 642). -/
def isP6mmCell (c : CellVec) : Prop :=
  c 0 = c 1 ∧ c 2 = 2 * Real.pi / 3

/-- Canonical embedding `l ↦ !₂[l, l, 2π / 3]` of the 1D hexagonal lattice parameter `l`
into `CellVec`. -/
noncomputable def p6mmEmbed (l : ℝ) : CellVec :=
  !₂[l, l, 2 * Real.pi / 3]

/-- Feasible hexagonal `p6mm` sub-domain `{c ∈ scftCellBoxSet | isP6mmCell c}` inside the global
search box. -/
noncomputable def scftP6mmSet : Set CellVec :=
  {c ∈ scftCellBoxSet | isP6mmCell c}

/-- Exact parametrization of `scftP6mmSet`: a vector `c ∈ ℝ³` belongs to `scftP6mmSet` if and only
if `c = p6mmEmbed l` for some `l ∈ [3, 5.5]`. -/
theorem mem_scftP6mmSet_iff {c : CellVec} :
    c ∈ scftP6mmSet ↔ ∃ l ∈ Set.Icc (3 : ℝ) 5.5, c = p6mmEmbed l := by
  constructor
  · rintro ⟨hcBox, h01, h2⟩
    rw [mem_scftCellBoxSet_iff] at hcBox
    refine ⟨c 0, ⟨hcBox.1, hcBox.2.1⟩, ?_⟩
    ext i
    fin_cases i
    · simp [p6mmEmbed]
    · simp [p6mmEmbed, ← h01]
    · simp [p6mmEmbed, h2]
  · rintro ⟨l, ⟨hlMin, hlMax⟩, rfl⟩
    refine ⟨?_, ⟨by simp [p6mmEmbed], by simp [p6mmEmbed]⟩⟩
    rw [mem_scftCellBoxSet_iff]
    simp only [p6mmEmbed, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    exact ⟨hlMin, hlMax, hlMin, hlMax, by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

/-- `scftP6mmSet` is nonempty (e.g. `p6mmEmbed 4 ∈ scftP6mmSet`). -/
theorem scftP6mmSet_nonempty : scftP6mmSet.Nonempty :=
  ⟨p6mmEmbed 4, mem_scftP6mmSet_iff.mpr ⟨4, ⟨by norm_num, by norm_num⟩, rfl⟩⟩

/-- **Chain-rule gradient along the `p6mm` symmetry curve (Section 5.4, lines 644–645)**:
if `F : CellVec → ℝ` has Fréchet derivative `f'` at `p6mmEmbed l`, then the restricted objective
`t ↦ F(p6mmEmbed t)` has scalar derivative `f' !₂[1, 0, 0] + f' !₂[0, 1, 0]` at `l`. -/
theorem hasDerivAt_p6mm_objective {F : CellVec → ℝ} {f' : CellVec →L[ℝ] ℝ} {l : ℝ}
    (hF : HasFDerivAt F f' (p6mmEmbed l)) :
    HasDerivAt (fun t : ℝ ↦ F (p6mmEmbed t))
      (f' !₂[1, 0, 0] + f' !₂[0, 1, 0]) l := by
  have hRewrite : p6mmEmbed = fun t : ℝ ↦ !₂[0, 0, 2 * Real.pi / 3] + t • !₂[1, 1, 0] := by
    ext t i
    fin_cases i <;> simp [p6mmEmbed]
  have hEmbed : HasDerivAt p6mmEmbed (!₂[1, 1, 0] : CellVec) l := by
    rw [hRewrite]
    have hid : HasDerivAt (fun x : ℝ ↦ x • (!₂[1, 1, 0] : CellVec)) (!₂[1, 1, 0] : CellVec) l := by
      simpa only [one_smul] using (hasDerivAt_id' l).smul_const (!₂[1, 1, 0] : CellVec)
    exact hid.const_add (!₂[0, 0, 2 * Real.pi / 3] : CellVec)
  have hComp : HasDerivAt (fun t : ℝ ↦ F (p6mmEmbed t)) (f' !₂[1, 1, 0]) l :=
    hF.comp_hasDerivAt l hEmbed
  have hSplit : (!₂[1, 1, 0] : CellVec) = !₂[1, 0, 0] + !₂[0, 1, 0] := by
    ext i
    fin_cases i <;> simp
  rw [hSplit, map_add] at hComp
  exact hComp

/-- **Continuous global vs. `p6mm` infimum comparison (Section 5.4, Table 3 & lines 642–646)**:
for any objective `obj : CellVec → ℝ` continuous on `scftCellBoxSet`, the global minimum
`sInf (obj '' scftCellBoxSet)` is bounded above by the symmetry-restricted `p6mm` infimum
`sInf (obj '' scftP6mmSet)`. -/
theorem csInf_scftCellBox_le_csInf_p6mm {obj : CellVec → ℝ}
    (hCont : ContinuousOn obj scftCellBoxSet) :
    sInf (obj '' scftCellBoxSet) ≤ sInf (obj '' scftP6mmSet) := by
  have hSub : obj '' scftP6mmSet ⊆ obj '' scftCellBoxSet :=
    Set.image_mono fun _ hc ↦ hc.1
  have hNonempty : (obj '' scftP6mmSet).Nonempty := scftP6mmSet_nonempty.image obj
  have hBdd : BddBelow (obj '' scftCellBoxSet) :=
    (isCompact_scftCellBoxSet.image_of_continuousOn hCont).bddBelow
  exact csInf_le_csInf hBdd hNonempty hSub

end HexagonalSymmetry

end Papers.arxiv_2212_10478
