module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yizhuang Song, Yanying Wang, Dong Liu, "A
   nonlinear weighted anisotropic total variation regularization for electrical impedance
   tomography", arXiv:2203.00250 (v1), https://arxiv.org/abs/2203.00250. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_00250.AlgorithmLoop
public import Papers.arxiv_2203_00250.ThoraxPhantom

/-!
# Two-Dimensional Dirichlet-Anchored Difference Operators and Thorax-Lung Benchmark

This module formalizes discrete two-dimensional first-order difference operators with Dirichlet
boundary anchoring on finite rectangular grids together with a concrete `256 × 256` thorax-lung
reconstruction benchmark matching Section III and Sections V-A and V-B of Yizhuang Song, Yanying
Wang, and Dong Liu, *"A nonlinear weighted anisotropic total variation regularization for electrical
impedance tomography"*, `arXiv:2203.00250v1`, proved under standard Lean axioms:

1. **2D Dirichlet-anchored difference operators and joint-kernel well-posedness (Section III)**:
   first-order horizontal and vertical difference matrices `Papers.«arxiv-2203.00250».anchoredDiffX`
   and `Papers.«arxiv-2203.00250».anchoredDiffY` on `Fin nx × Fin ny`, trivial kernel
   characterizations, unconditional `Matrix.HasJointTrivialKernel` for every sensitivity matrix `S`,
   positive definiteness and nonsingularity of `sigmaUpdateMatrix`, unique global optimality of the
   $\delta\bm{\sigma}$-subproblem, and primal-residual and dual-step convergence of fixed-weight
   inner ADMM.
2. **Concrete `256 × 256` 2D thorax-lung benchmark (Sections V-A and V-B)**:
   cell-center pixel coordinates `Papers.«arxiv-2203.00250».thoraxGridPoint256` in `[-0.1, 0.1]²`,
   sampled phantom conductivity `Papers.«arxiv-2203.00250».sampledLungPhantom` with pointwise bounds
   and interior/exterior witness pixels across all ten models `1 ≤ k ≤ 10`, and the end-to-end
   benchmark `Papers.«arxiv-2203.00250».benchmark_fin256_sectionVB`.

## Main declarations

- `Papers.«arxiv-2203.00250».anchoredDiffX`, `Papers.«arxiv-2203.00250».anchoredDiffY`,
  `Papers.«arxiv-2203.00250».anchoredDiffX_apply`, `Papers.«arxiv-2203.00250».anchoredDiffY_apply`,
  `Papers.«arxiv-2203.00250».anchoredDiffX_mulVec_apply`,
  `Papers.«arxiv-2203.00250».anchoredDiffY_mulVec_apply`,
  `Papers.«arxiv-2203.00250».anchoredDiffX_mulVec_eq_zero_iff`,
  `Papers.«arxiv-2203.00250».anchoredDiffY_mulVec_eq_zero_iff`,
  `Papers.«arxiv-2203.00250».stackedDiff_anchored_mulVec_eq_zero_iff`,
  `Papers.«arxiv-2203.00250».hasJointTrivialKernel_stackedDiff_anchored`,
  `Papers.«arxiv-2203.00250».sigmaUpdateMatrix_anchored_posDef`,
  `Papers.«arxiv-2203.00250».isUnit_sigmaUpdateMatrix_anchored`,
  `Papers.«arxiv-2203.00250».isMin_nwatvAugLag_sigma_anchored_iff`,
  `Papers.«arxiv-2203.00250».tendsto_fixedWeightAdmmStep_anchored_primal_residual_zero`,
  `Papers.«arxiv-2203.00250».tendsto_fixedWeightAdmmStep_anchored_dual_step_zero`.
- `Papers.«arxiv-2203.00250».thoraxGridPoint256`,
  `Papers.«arxiv-2203.00250».sampledLungPhantom`,
  `Papers.«arxiv-2203.00250».sampledLungPhantom_bounds`,
  `Papers.«arxiv-2203.00250».sampledLungPhantom_ne_zero`,
  `Papers.«arxiv-2203.00250».sampledLungPhantom_values_of_mem_models`,
  `Papers.«arxiv-2203.00250».benchmark_fin256_sectionVB`.

## Source correspondence

- Section III (line 245, $\mathbf{D}_x, \mathbf{D}_y$): `Papers.«arxiv-2203.00250».anchoredDiffX`,
  `Papers.«arxiv-2203.00250».anchoredDiffY`,
  `Papers.«arxiv-2203.00250».hasJointTrivialKernel_stackedDiff_anchored`,
  `Papers.«arxiv-2203.00250».sigmaUpdateMatrix_anchored_posDef`,
  `Papers.«arxiv-2203.00250».isMin_nwatvAugLag_sigma_anchored_iff`,
  `Papers.«arxiv-2203.00250».tendsto_fixedWeightAdmmStep_anchored_primal_residual_zero`,
  `Papers.«arxiv-2203.00250».tendsto_fixedWeightAdmmStep_anchored_dual_step_zero`.
- Sections V-A and V-B (`\label{experiments}`, lines 357, 360–377):
  `Papers.«arxiv-2203.00250».thoraxGridPoint256`, `Papers.«arxiv-2203.00250».sampledLungPhantom`,
  `Papers.«arxiv-2203.00250».sampledLungPhantom_values_of_mem_models`,
  `Papers.«arxiv-2203.00250».benchmark_fin256_sectionVB`.
-/

public section

noncomputable section

open Filter PaperLib
open scoped Matrix Topology

namespace Papers.arxiv_2203_00250

/-! ### 1. 2D Dirichlet-Anchored Difference Operators and Joint-Kernel Well-Posedness -/

section AnchoredDiff2D

/-- Discrete first-order difference operator $\mathbf{D}_x$ along the first coordinate of a 2D
grid `Fin nx × Fin ny` with Dirichlet boundary anchoring at `p.1.1 = 0`. -/
def anchoredDiffX (nx ny : ℕ) : Matrix (Fin nx × Fin ny) (Fin nx × Fin ny) ℝ :=
  Matrix.of fun p q ↦
    if p.1.1 = 0 then if q = p then 1 else 0
    else (if q = p then 1 else 0) - (if q = (⟨p.1.1 - 1, by omega⟩, p.2) then 1 else 0)

/-- Definitional formula for `Papers.«arxiv-2203.00250».anchoredDiffX`. -/
theorem anchoredDiffX_def (nx ny : ℕ) :
    anchoredDiffX nx ny = Matrix.of fun p q ↦
      if p.1.1 = 0 then if q = p then 1 else 0
      else (if q = p then 1 else 0) - (if q = (⟨p.1.1 - 1, by omega⟩, p.2) then 1 else 0) := by
  rfl

@[simp, grind =]
theorem anchoredDiffX_apply (nx ny : ℕ) (p q : Fin nx × Fin ny) :
    anchoredDiffX nx ny p q =
      if p.1.1 = 0 then if q = p then 1 else 0
      else (if q = p then 1 else 0) - (if q = (⟨p.1.1 - 1, by omega⟩, p.2) then 1 else 0) := by
  rfl

/-- Discrete first-order difference operator $\mathbf{D}_y$ along the second coordinate of a 2D
grid `Fin nx × Fin ny` with Dirichlet boundary anchoring at `p.2.1 = 0`. -/
def anchoredDiffY (nx ny : ℕ) : Matrix (Fin nx × Fin ny) (Fin nx × Fin ny) ℝ :=
  Matrix.of fun p q ↦
    if p.2.1 = 0 then if q = p then 1 else 0
    else (if q = p then 1 else 0) - (if q = (p.1, ⟨p.2.1 - 1, by omega⟩) then 1 else 0)

/-- Definitional formula for `Papers.«arxiv-2203.00250».anchoredDiffY`. -/
theorem anchoredDiffY_def (nx ny : ℕ) :
    anchoredDiffY nx ny = Matrix.of fun p q ↦
      if p.2.1 = 0 then if q = p then 1 else 0
      else (if q = p then 1 else 0) - (if q = (p.1, ⟨p.2.1 - 1, by omega⟩) then 1 else 0) := by
  rfl

@[simp, grind =]
theorem anchoredDiffY_apply (nx ny : ℕ) (p q : Fin nx × Fin ny) :
    anchoredDiffY nx ny p q =
      if p.2.1 = 0 then if q = p then 1 else 0
      else (if q = p then 1 else 0) - (if q = (p.1, ⟨p.2.1 - 1, by omega⟩) then 1 else 0) := by
  rfl

/-- Pointwise evaluation of `anchoredDiffX nx ny *ᵥ u` at grid index `(i, j)`. -/
@[simp, grind =]
theorem anchoredDiffX_mulVec_apply (nx ny : ℕ) (u : Fin nx × Fin ny → ℝ)
    (i : Fin nx) (j : Fin ny) :
    (anchoredDiffX nx ny *ᵥ u) (i, j) =
      if i.1 = 0 then u (i, j) else u (i, j) - u (⟨i.1 - 1, by omega⟩, j) := by
  simp only [Matrix.mulVec, dotProduct, anchoredDiffX_apply]
  split_ifs
  · simp [ite_mul]
  · simp [sub_mul, ite_mul, Finset.sum_sub_distrib]

/-- Pointwise evaluation of `anchoredDiffY nx ny *ᵥ u` at grid index `(i, j)`. -/
@[simp, grind =]
theorem anchoredDiffY_mulVec_apply (nx ny : ℕ) (u : Fin nx × Fin ny → ℝ)
    (i : Fin nx) (j : Fin ny) :
    (anchoredDiffY nx ny *ᵥ u) (i, j) =
      if j.1 = 0 then u (i, j) else u (i, j) - u (i, ⟨j.1 - 1, by omega⟩) := by
  simp only [Matrix.mulVec, dotProduct, anchoredDiffY_apply]
  split_ifs
  · simp [ite_mul]
  · simp [sub_mul, ite_mul, Finset.sum_sub_distrib]

/-- Trivial kernel characterization for `anchoredDiffX`: `anchoredDiffX nx ny *ᵥ u = 0 ↔ u = 0`. -/
@[simp, grind =]
theorem anchoredDiffX_mulVec_eq_zero_iff (nx ny : ℕ) (u : Fin nx × Fin ny → ℝ) :
    anchoredDiffX nx ny *ᵥ u = 0 ↔ u = 0 := by
  refine ⟨fun h0 ↦ ?_, fun hu ↦ by rw [hu, Matrix.mulVec_zero]⟩
  have hind : ∀ (k : ℕ) (hk : k < nx) (j : Fin ny), u (⟨k, hk⟩, j) = 0 := by
    intro k
    induction k with
    | zero =>
      intro hk j
      simpa using congr_fun h0 (⟨0, hk⟩, j)
    | succ k ih =>
      intro hk j
      have hval := congr_fun h0 (⟨k + 1, hk⟩, j)
      simp only [anchoredDiffX_mulVec_apply, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        ↓reduceIte, Nat.add_sub_cancel, Pi.zero_apply] at hval
      linarith [ih (by omega) j]
  ext ⟨i, j⟩
  exact hind i.1 i.2 j

/-- Trivial kernel characterization for `anchoredDiffY`: `anchoredDiffY nx ny *ᵥ u = 0 ↔ u = 0`. -/
@[simp, grind =]
theorem anchoredDiffY_mulVec_eq_zero_iff (nx ny : ℕ) (u : Fin nx × Fin ny → ℝ) :
    anchoredDiffY nx ny *ᵥ u = 0 ↔ u = 0 := by
  refine ⟨fun h0 ↦ ?_, fun hu ↦ by rw [hu, Matrix.mulVec_zero]⟩
  have hind : ∀ (k : ℕ) (hk : k < ny) (i : Fin nx), u (i, ⟨k, hk⟩) = 0 := by
    intro k
    induction k with
    | zero =>
      intro hk i
      simpa using congr_fun h0 (i, ⟨0, hk⟩)
    | succ k ih =>
      intro hk i
      have hval := congr_fun h0 (i, ⟨k + 1, hk⟩)
      simp only [anchoredDiffY_mulVec_apply, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        ↓reduceIte, Nat.add_sub_cancel, Pi.zero_apply] at hval
      linarith [ih (by omega) i]
  ext ⟨i, j⟩
  exact hind j.1 j.2 i

/-- Trivial kernel of `stackedDiff (anchoredDiffX nx ny) (anchoredDiffY nx ny)`. -/
@[simp, grind =]
theorem stackedDiff_anchored_mulVec_eq_zero_iff (nx ny : ℕ) (u : Fin nx × Fin ny → ℝ) :
    stackedDiff (anchoredDiffX nx ny) (anchoredDiffY nx ny) *ᵥ u = 0 ↔ u = 0 := by
  refine ⟨fun h0 ↦ (anchoredDiffX_mulVec_eq_zero_iff nx ny u).mp ?_,
    fun hu ↦ by rw [hu, Matrix.mulVec_zero]⟩
  ext p
  simpa only [stackedDiff_mulVec_zero, Pi.zero_apply] using congr_fun h0 (0, p)

/-- Unconditional joint trivial kernel theorem: for every sensitivity matrix
`S : Matrix m (Fin nx × Fin ny) ℝ`, `S` and
`stackedDiff (anchoredDiffX nx ny) (anchoredDiffY nx ny)` have trivial joint kernel. -/
theorem hasJointTrivialKernel_stackedDiff_anchored {m : Type*} (nx ny : ℕ)
    (S : Matrix m (Fin nx × Fin ny) ℝ) :
    Matrix.HasJointTrivialKernel S (stackedDiff (anchoredDiffX nx ny) (anchoredDiffY nx ny)) :=
  Matrix.HasJointTrivialKernel.of_right_injective S fun u v huv ↦
    sub_eq_zero.mp ((stackedDiff_anchored_mulVec_eq_zero_iff nx ny (u - v)).mp
      (by rw [Matrix.mulVec_sub, huv, sub_self]))

end AnchoredDiff2D

section AnchoredWellPosedness

variable {m : Type*} [Fintype m]

/-- For every sensitivity matrix `S : Matrix m (Fin nx × Fin ny) ℝ` and `0 < rho`,
`sigmaUpdateMatrix S (stackedDiff (anchoredDiffX nx ny) (anchoredDiffY nx ny)) rho` is positive
definite. -/
theorem sigmaUpdateMatrix_anchored_posDef (nx ny : ℕ) (S : Matrix m (Fin nx × Fin ny) ℝ)
    {rho : ℝ} (hrho : 0 < rho) :
    (sigmaUpdateMatrix S (stackedDiff (anchoredDiffX nx ny) (anchoredDiffY nx ny)) rho).PosDef :=
  sigmaUpdateMatrix_posDef (hasJointTrivialKernel_stackedDiff_anchored nx ny S) hrho

/-- For every sensitivity matrix `S : Matrix m (Fin nx × Fin ny) ℝ` and `0 < rho`,
`sigmaUpdateMatrix S (stackedDiff (anchoredDiffX nx ny) (anchoredDiffY nx ny)) rho` is nonsingular
(`IsUnit`). -/
theorem isUnit_sigmaUpdateMatrix_anchored (nx ny : ℕ) (S : Matrix m (Fin nx × Fin ny) ℝ)
    {rho : ℝ} (hrho : 0 < rho) :
    IsUnit (sigmaUpdateMatrix S (stackedDiff (anchoredDiffX nx ny) (anchoredDiffY nx ny)) rho) :=
  isUnit_sigmaUpdateMatrix (hasJointTrivialKernel_stackedDiff_anchored nx ny S) hrho

/-- Unconditional unique global optimality of the $\delta\bm{\sigma}$-subproblem on
`Fin nx × Fin ny` with anchored differences whenever `0 < rho`. -/
theorem isMin_nwatvAugLag_sigma_anchored_iff (nx ny : ℕ) (S : Matrix m (Fin nx × Fin ny) ℝ)
    (δV : m → ℝ) (lam : ℝ) {rho : ℝ} (hrho : 0 < rho)
    (z p y : Fin 2 × (Fin nx × Fin ny) → ℝ) (δσStar : Fin nx × Fin ny → ℝ) :
    (∀ δσ : Fin nx × Fin ny → ℝ,
        nwatvAugLag S (stackedDiff (anchoredDiffX nx ny) (anchoredDiffY nx ny)) δV lam rho
            δσStar z p y ≤
          nwatvAugLag S (stackedDiff (anchoredDiffX nx ny) (anchoredDiffY nx ny)) δV lam rho
            δσ z p y) ↔
      δσStar =
        sigmaUpdate S (stackedDiff (anchoredDiffX nx ny) (anchoredDiffY nx ny)) δV rho z y :=
  isMin_nwatvAugLag_sigma_iff_eq_sigmaUpdate
    (hasJointTrivialKernel_stackedDiff_anchored nx ny S) δV lam hrho z p y δσStar

/-- Unconditional primal-residual convergence of fixed-weight inner ADMM on `Fin nx × Fin ny` for
every sensitivity matrix `S`, `0 < lam`, `0 < rho`, and strictly positive weight vector `p`. -/
theorem tendsto_fixedWeightAdmmStep_anchored_primal_residual_zero (nx ny : ℕ)
    (S : Matrix m (Fin nx × Fin ny) ℝ) (δV : m → ℝ) {lam rho : ℝ} (hlam : 0 < lam)
    (hrho : 0 < rho) {p : Fin 2 × (Fin nx × Fin ny) → ℝ} (hp : ∀ k, 0 < p k)
    (s₀ : (Fin nx × Fin ny → ℝ) ×
      (Fin 2 × (Fin nx × Fin ny) → ℝ) × (Fin 2 × (Fin nx × Fin ny) → ℝ)) :
    let D := stackedDiff (anchoredDiffX nx ny) (anchoredDiffY nx ny)
    Tendsto (fun k : ℕ ↦
        Matrix.vecL2NormSq (((fixedWeightAdmmStep S D δV lam rho p)^[k + 1] s₀).2.1 -
          D *ᵥ ((fixedWeightAdmmStep S D δV lam rho p)^[k + 1] s₀).1))
      atTop (𝓝 0) :=
  tendsto_fixedWeightAdmmStep_primal_residual_zero
    (hasJointTrivialKernel_stackedDiff_anchored nx ny S) δV hlam hrho hp s₀

/-- Unconditional dual-step convergence of fixed-weight inner ADMM on `Fin nx × Fin ny` for every
sensitivity matrix `S`, `0 < lam`, `0 < rho`, and strictly positive weight vector `p`. -/
theorem tendsto_fixedWeightAdmmStep_anchored_dual_step_zero (nx ny : ℕ)
    (S : Matrix m (Fin nx × Fin ny) ℝ) (δV : m → ℝ) {lam rho : ℝ} (hlam : 0 < lam)
    (hrho : 0 < rho) {p : Fin 2 × (Fin nx × Fin ny) → ℝ} (hp : ∀ k, 0 < p k)
    (s₀ : (Fin nx × Fin ny → ℝ) ×
      (Fin 2 × (Fin nx × Fin ny) → ℝ) × (Fin 2 × (Fin nx × Fin ny) → ℝ)) :
    let D := stackedDiff (anchoredDiffX nx ny) (anchoredDiffY nx ny)
    Tendsto (fun k : ℕ ↦
        Matrix.vecL2NormSq (((fixedWeightAdmmStep S D δV lam rho p)^[k + 1] s₀).2.1 -
          ((fixedWeightAdmmStep S D δV lam rho p)^[k] s₀).2.1))
      atTop (𝓝 0) :=
  tendsto_fixedWeightAdmmStep_dual_step_zero
    (hasJointTrivialKernel_stackedDiff_anchored nx ny S) δV hlam hrho hp s₀

end AnchoredWellPosedness

/-! ### 2. Concrete `256 × 256` 2D Thorax-Lung Benchmark -/

section BenchmarkFin256

/-- Cell-center pixel coordinates mapping `Fin 256 × Fin 256` into the bounding square
`[-0.1, 0.1]² ⊂ ℝ²` of `thoraxDisk2D`. -/
def thoraxGridPoint256 (p : Fin 256 × Fin 256) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2
    ![-(1 / 10 : ℝ) + (2 * (p.1 : ℝ) + 1) / 2560, -(1 / 10 : ℝ) + (2 * (p.2 : ℝ) + 1) / 2560]

/-- Definitional formula for `Papers.«arxiv-2203.00250».thoraxGridPoint256`. -/
theorem thoraxGridPoint256_def (p : Fin 256 × Fin 256) :
    thoraxGridPoint256 p = WithLp.toLp 2
      ![-(1 / 10 : ℝ) + (2 * (p.1 : ℝ) + 1) / 2560,
        -(1 / 10 : ℝ) + (2 * (p.2 : ℝ) + 1) / 2560] := by
  rfl

@[simp, grind =]
theorem thoraxGridPoint256_apply_zero (p : Fin 256 × Fin 256) :
    thoraxGridPoint256 p 0 = -(1 / 10 : ℝ) + (2 * (p.1 : ℝ) + 1) / 2560 := by
  rfl

@[simp, grind =]
theorem thoraxGridPoint256_apply_one (p : Fin 256 × Fin 256) :
    thoraxGridPoint256 p 1 = -(1 / 10 : ℝ) + (2 * (p.2 : ℝ) + 1) / 2560 := by
  rfl

/-- Sampled ground-truth 2D lung-phantom conductivity distribution on `Fin 256 × Fin 256` for
model index `k` (`lungPhantomConductivity k ∘ thoraxGridPoint256`). -/
def sampledLungPhantom (k : ℕ) (p : Fin 256 × Fin 256) : ℝ :=
  lungPhantomConductivity k (thoraxGridPoint256 p)

/-- Definitional formula for `Papers.«arxiv-2203.00250».sampledLungPhantom`. -/
theorem sampledLungPhantom_def (k : ℕ) :
    sampledLungPhantom k = fun p ↦ lungPhantomConductivity k (thoraxGridPoint256 p) := by
  rfl

@[simp, grind =]
theorem sampledLungPhantom_apply (k : ℕ) (p : Fin 256 × Fin 256) :
    sampledLungPhantom k p = lungPhantomConductivity k (thoraxGridPoint256 p) := by
  rfl

/-- Pointwise conductivity bounds `1 ≤ sampledLungPhantom k p ≤ 11 / 10` across all pixels. -/
theorem sampledLungPhantom_bounds (k : ℕ) (p : Fin 256 × Fin 256) :
    1 ≤ sampledLungPhantom k p ∧ sampledLungPhantom k p ≤ 11 / 10 :=
  lungPhantomConductivity_bounds k (thoraxGridPoint256 p)

/-- Every sampled lung phantom `sampledLungPhantom k` is nonzero on `Fin 256 × Fin 256`. -/
theorem sampledLungPhantom_ne_zero (k : ℕ) : sampledLungPhantom k ≠ 0 := fun h0 ↦ by
  have hp := (sampledLungPhantom_bounds k (0, 0)).1
  rw [h0, Pi.zero_apply] at hp
  linarith

/-- Non-degeneracy of `sampledLungPhantom k` (`1 ≤ k ≤ 10`) on `Fin 256 × Fin 256`: equals `1` on
exterior pixel `(0, 0)` and `11 / 10` inside both lungs at `(179, 115)` and `(76, 115)`. -/
theorem sampledLungPhantom_values_of_mem_models {k : ℕ} (hk1 : 1 ≤ k) (hk10 : k ≤ 10) :
    sampledLungPhantom k (0, 0) = 1 ∧
      sampledLungPhantom k (179, 115) = 11 / 10 ∧
      sampledLungPhantom k (76, 115) = 11 / 10 := by
  refine ⟨?_, ?_, ?_⟩
  · have hnot : thoraxGridPoint256 (0, 0) ∉ leftLungEllipse k ∪ rightLungEllipse k := fun hmem ↦ by
      have hball := lungEllipses_subset_closedBall hk10 hmem
      rw [Metric.mem_closedBall, dist_zero_right] at hball
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hball 2
      simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs,
        thoraxGridPoint256_apply_zero, thoraxGridPoint256_apply_one, Fin.val_zero,
        CharP.cast_eq_zero] at hsq
      norm_num at hsq
    rw [sampledLungPhantom_apply, lungPhantomConductivity_of_notMem hnot]
  · have hmemL : thoraxGridPoint256 (179, 115) ∈ leftLungEllipse k := by
      refine ball_13_subset_leftLungEllipse hk1 ?_
      rw [Metric.mem_ball, dist_eq_norm]
      have hsq : ‖thoraxGridPoint256 (179, 115) - leftLungCenter‖ ^ 2 < (13 / 1000 : ℝ) ^ 2 := by
        simp only [thoraxGridPoint256_def, leftLungCenter_def, PiLp.sub_apply,
          EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        norm_num
      exact (sq_lt_sq₀ (norm_nonneg _) (by norm_num)).mp hsq
    rw [sampledLungPhantom_apply, lungPhantomConductivity_of_mem (Set.mem_union_left _ hmemL)]
  · have hmemR : thoraxGridPoint256 (76, 115) ∈ rightLungEllipse k := by
      rw [mem_rightLungEllipse_iff]
      let s : ℝ := (12 + k : ℝ) / 1000
      have hs : 12 / 1000 ≤ s := by
        dsimp [s]
        linarith [Nat.cast_nonneg (α := ℝ) k]
      have hs_pos : 0 < s := by linarith
      refine ⟨(9 / 64000) / s, (-6 / 64000) / s, ?_, ?_⟩
      · have h1 : ((9 / 64000 : ℝ) / s) ^ 2 + ((-6 / 64000 : ℝ) / s) ^ 2 =
            (117 / 4096000000 : ℝ) / s ^ 2 := by
          field_simp [hs_pos.ne']
          ring
        rw [h1, div_le_one (sq_pos_of_pos hs_pos)]
        nlinarith
      · ext i
        fin_cases i
        · simp only [Fin.zero_eta, Fin.isValue, thoraxGridPoint256_apply_zero, rightLungCenter_def,
            rightSemiAxisA_def, rightSemiAxisB_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            Matrix.cons_val_zero]
          have hns : -(12 + (k : ℝ)) / 1000 = -s := by dsimp [s]; ring
          have hps : (12 + (k : ℝ)) / 1000 = s := rfl
          rw [hns, hps]
          field_simp [hs_pos.ne']
          norm_num
        · simp only [Fin.mk_one, Fin.isValue, thoraxGridPoint256_apply_one, rightLungCenter_def,
            rightSemiAxisA_def, rightSemiAxisB_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            Matrix.cons_val_one, Matrix.cons_val_fin_one]
          have h2s : (24 + 2 * (k : ℝ)) / 1000 = 2 * s := by dsimp [s]; ring
          have hbs : (6 + (k : ℝ) / 2) / 1000 = s / 2 := by dsimp [s]; ring
          rw [h2s, hbs]
          field_simp [hs_pos.ne']
          norm_num
    rw [sampledLungPhantom_apply, lungPhantomConductivity_of_mem (Set.mem_union_right _ hmemR)]

/-- Concrete `256 × 256` 2D thorax-lung benchmark theorem instantiating `Fin 256 × Fin 256` with
`anchoredDiffX 256 256`, `anchoredDiffY 256 256`, and parameters $\lambda = 5 \times 10^{-13}$,
$\rho = 10^{-10}$, $\delta = 0.01$, $M = 20$, $\mathrm{tol} = 10^{-5}$, $\sigma_0 = 1$,
establishing normal-matrix positive definiteness, step and weight bounds, non-degenerate
`relativeError` against `sampledLungPhantom k` (`1 ≤ k ≤ 10`), and exact background recovery at
`δV = 0`. -/
theorem benchmark_fin256_sectionVB {m : Type*} [Fintype m]
    (S : Matrix m (Fin 256 × Fin 256) ℝ) (B Ωtilde : Set (Fin 256 × Fin 256))
    (δV : m → ℝ) (lamB : ℝ) {k : ℕ} (hk1 : 1 ≤ k) (hk10 : k ≤ 10) :
    let Dx := anchoredDiffX 256 256
    let Dy := anchoredDiffY 256 256
    let lam : ℝ := 5 * (10 : ℝ)⁻¹ ^ 13
    let rho : ℝ := (10 : ℝ)⁻¹ ^ 10
    let delta : ℝ := 1 / 100
    let tol : ℝ := (10 : ℝ)⁻¹ ^ 5
    let maxIter : ℕ := 20
    let σ₀ : ℝ := 1
    let σhat := nwatvReconstruct S Dx Dy σ₀ δV lam rho delta tol maxIter
    (sigmaUpdateMatrix S (stackedDiff Dx Dy) rho).PosDef ∧
      IsUnit (sigmaUpdateMatrix S (stackedDiff Dx Dy) rho) ∧
      1 ≤ mnwatvLoopSteps S Dx Dy Set.univ δV lam rho delta tol maxIter ∧
      mnwatvLoopSteps S Dx Dy Set.univ δV lam rho delta tol maxIter ≤ 19 ∧
      (∀ idx, 0 < (mnwatvLoopState S Dx Dy Set.univ δV lam rho delta tol maxIter).2.2.1 idx) ∧
      0 < Real.sqrt (Matrix.vecL2NormSq (sampledLungPhantom k)) ∧
      (sampledLungPhantom k (0, 0) = 1 ∧
        sampledLungPhantom k (179, 115) = 11 / 10 ∧
        sampledLungPhantom k (76, 115) = 11 / 10) ∧
      0 ≤ relativeError σhat (sampledLungPhantom k) ∧
      (relativeError σhat (sampledLungPhantom k) = 0 ↔ σhat = sampledLungPhantom k) ∧
      nwatvReconstruct S Dx Dy σ₀ 0 lam rho delta tol maxIter = (fun _ ↦ 1) ∧
      mnwatvReconstruct S Dx Dy B Ωtilde σ₀ 0 lamB lam rho delta tol maxIter = (fun _ ↦ 1) := by
  intro Dx Dy lam rho delta tol maxIter σ₀ σhat
  have hrho : 0 < rho := by norm_num [rho]
  have hdelta : 0 < delta := by norm_num [delta]
  have hM : 2 ≤ maxIter := by norm_num [maxIter]
  have hker := hasJointTrivialKernel_stackedDiff_anchored 256 256 S
  have hne : sampledLungPhantom k ≠ 0 := sampledLungPhantom_ne_zero k
  refine ⟨sigmaUpdateMatrix_anchored_posDef 256 256 S hrho,
    isUnit_sigmaUpdateMatrix_anchored 256 256 S hrho,
    one_le_mnwatvLoopSteps S Dx Dy Set.univ δV lam rho delta tol hM,
    mnwatvLoopSteps_le S Dx Dy Set.univ δV lam rho delta tol maxIter,
    mnwatvLoopState_weight_pos S Dx Dy Set.univ δV lam rho hdelta tol maxIter,
    Real.sqrt_pos.mpr (Matrix.vecL2NormSq_pos_iff.mpr hne),
    sampledLungPhantom_values_of_mem_models hk1 hk10,
    relativeError_nonneg σhat hne,
    relativeError_eq_zero_iff hne,
    nwatvReconstruct_zero_voltage hker σ₀ lam hrho delta tol maxIter,
    mnwatvReconstruct_zero_voltage hker B Ωtilde σ₀ lamB lam hrho delta tol maxIter⟩

end BenchmarkFin256

end Papers.arxiv_2203_00250
