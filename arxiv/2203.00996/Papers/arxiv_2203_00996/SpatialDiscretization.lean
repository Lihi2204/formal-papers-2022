module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ebraheem Aldahham, Lehel Banjai, "A
   modified convolution quadrature combined with the method of fundamental solutions and
   Galerkin BEM for acoustic scattering", arXiv:2203.00996, https://arxiv.org/abs/2203.00996.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import Papers.arxiv_2203_00996.ScatteringPotentials

import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.Geometry.Euclidean.Volume.Sphere

/-!
# Piecewise-Constant Galerkin BEM and Method of Fundamental Solutions for Acoustic Scattering

This module formalizes the piecewise-constant Galerkin boundary element method (BEM) and method of
fundamental solutions (MFS) spatial discretizations of the single-layer acoustic scattering
operators from Aldahham and Banjai (`arXiv:2203.00996v1`, Subsections 4.1 and 4.2). All theorems in
this file are proved under standard Lean axioms.

## Main declarations

* **Galerkin boundary element method**:
  `BoundaryPanelPartition`, `panelBasis`, `panelSpace`, `linearIndependent_panelBasis`,
  `finrank_panelSpace_eq`, `galerkinMatrix`, `galerkinMatrix2D`, `galerkinMatrix3D`,
  `galerkinMatrix_apply_eq_panel_integral`, `galerkinMatrix3D_symm_of_sep`,
  `galerkinMatrix2D_symm_of_sep`, `panelDist`, `norm_exp_mul_galerkinMatrix3D_le`,
  `norm_exp_mul_galerkinMatrix2D_le`, `exists_re_pos_lt_norm_exp_mul_galerkinMatrix2D`,
  `not_exists_bound_exp_mul_galerkinMatrix2D_re_pos`, `galerkinRHS`, `galerkinTimeOp2D`,
  `galerkinTimeOp3D`, `SolvesGalerkinSemiDiscrete2D`, `SolvesGalerkinSemiDiscrete3D`,
  `unitCircleThreePanelPartition`, `unitSphereThreePanelPartition`,
  `not_exists_bound_exp_mul_galerkinMatrix2D_unitCircle`.
* **Method of fundamental solutions (MFS)**:
  `MFSConfig`, `mfsDist`, `mfsPotential2D`, `mfsPotential3D`, `mfsMatrix2D`, `mfsMatrix3D`,
  `SolvesMFSCollocation2D`, `SolvesMFSCollocation3D`, `IsMFSLeastSquaresSol2D`,
  `IsMFSLeastSquaresSol3D`, `isMFSLeastSquaresSol2D_of_collocation`,
  `isMFSLeastSquaresSol3D_of_collocation`, `exists_isMFSLeastSquaresSol2D`,
  `exists_isMFSLeastSquaresSol3D`, `norm_exp_mul_mfsMatrix3D_apply`,
  `norm_exp_mul_mfsMatrix2D_apply_le`, `mfsRHS`, `mfsTimeOp2D`, `mfsTimeOp3D`,
  `laplace_mfsTimeOp3D_eq_mulVec`, `SolvesMFSSemiDiscrete2D`, `SolvesMFSSemiDiscrete3D`,
  `diskMFSConfig`, `sphereMFSConfig`.

## Source correspondence

* `template.tex`:
  * Subsection 4.1 (Eqs. (4.2)–(4.3), lines 296–330):
    `BoundaryPanelPartition`, `panelBasis`, `panelSpace`, `galerkinMatrix`, `galerkinMatrix2D`,
    `galerkinMatrix3D`, `galerkinMatrix_apply_eq_panel_integral`, `panelDist`,
    `norm_exp_mul_galerkinMatrix3D_le`, `norm_exp_mul_galerkinMatrix2D_le`,
    `not_exists_bound_exp_mul_galerkinMatrix2D_re_pos`, `galerkinRHS`,
    `SolvesGalerkinSemiDiscrete2D`, `SolvesGalerkinSemiDiscrete3D`,
    `unitCircleThreePanelPartition`, `unitSphereThreePanelPartition`.
  * Subsection 4.2 (Eqs. (4.4)–(4.7), lines 331–366):
    `MFSConfig`, `mfsPotential2D`, `mfsPotential3D`, `mfsMatrix2D`, `mfsMatrix3D`,
    `IsMFSLeastSquaresSol2D`, `IsMFSLeastSquaresSol3D`, `norm_exp_mul_mfsMatrix3D_apply`,
    `norm_exp_mul_mfsMatrix2D_apply_le`, `mfsRHS`, `SolvesMFSSemiDiscrete2D`,
    `SolvesMFSSemiDiscrete3D`, `diskMFSConfig`, `sphereMFSConfig`.

## Formalization Notes

* In Subsection 4.1 (lines 314–318 of `arXiv:2203.00996v1`), the panel-entry bound
  `|e^{s r_{ij}} (V_G(s))_{ij}| ≤ const` is stated for `Re s ≥ σ ≥ 0`. While `σ = 0` holds in
  three dimensions (`norm_exp_mul_galerkinMatrix3D_le`), in two dimensions `σ > 0` is required:
  for any separated panels of positive finite one-dimensional Hausdorff measure and bounded
  mutual distance, `|e^{s r_{ij}} (V_G(s))_{ij}|` is unbounded on `{Re s > 0}` as `s → 0⁺`
  (`exists_re_pos_lt_norm_exp_mul_galerkinMatrix2D`,
  `not_exists_bound_exp_mul_galerkinMatrix2D_re_pos`,
  `not_exists_bound_exp_mul_galerkinMatrix2D_unitCircle`), and is uniformly bounded on every
  shifted half-plane `Re s ≥ σ > 0` (`norm_exp_mul_galerkinMatrix2D_le`; similarly
  `norm_exp_mul_mfsMatrix2D_apply_le` for Subsection 4.2).
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ComplexOrder ContDiff ENNReal Matrix NNReal RealInnerProductSpace

namespace Papers.arxiv_2203_00996

/-! ### Subsection 4.1: Piecewise-Constant Galerkin Boundary Element Method -/

/-- Subdivision of a boundary `Γ ⊆ ℝ^d` into `M` pairwise non-overlapping measurable panels `Γ_i`
of finite `(d - 1)`-dimensional Euclidean Hausdorff surface measure whose union is `Γ`. -/
structure BoundaryPanelPartition (d M : ℕ) (Γ : Set (EuclideanSpace ℝ (Fin d))) where
  /-- Indexed family of boundary panels `Γ_i`. -/
  panel : Fin M → Set (EuclideanSpace ℝ (Fin d))
  /-- Every panel `Γ_i` is Borel measurable. -/
  measurableSet_panel : ∀ i, MeasurableSet (panel i)
  /-- Distinct panels are pairwise disjoint. -/
  pairwise_disjoint : Pairwise fun i j ↦ Disjoint (panel i) (panel j)
  /-- The panels cover `Γ`. -/
  iUnion_panel : ⋃ i, panel i = Γ
  /-- Each panel has finite `(d - 1)`-dimensional Hausdorff surface measure. -/
  measure_panel_lt_top : ∀ i, μHE[d - 1] (panel i) < ⊤

/-- Every panel `P.panel i` is contained in `Γ`. -/
theorem BoundaryPanelPartition.panel_subset {d M : ℕ} {Γ : Set (EuclideanSpace ℝ (Fin d))}
    (P : BoundaryPanelPartition d M Γ) (i : Fin M) : P.panel i ⊆ Γ :=
  (subset_iUnion P.panel i).trans P.iUnion_panel.subset

/-- Restricted surface measure on each panel `P.panel i` is finite. -/
theorem BoundaryPanelPartition.isFiniteMeasure_restrict_panel {d M : ℕ}
    {Γ : Set (EuclideanSpace ℝ (Fin d))} (P : BoundaryPanelPartition d M Γ) (i : Fin M) :
    IsFiniteMeasure ((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict (P.panel i)) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact P.measure_panel_lt_top i⟩

/-- Piecewise-constant indicator basis function `φ_i = 1_{Γ_i}` associated with panel `i`. -/
def panelBasis {d M : ℕ} {Γ : Set (EuclideanSpace ℝ (Fin d))}
    (P : BoundaryPanelPartition d M Γ) (i : Fin M) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (P.panel i).indicator (fun _ ↦ 1) x

/-- Definitional unfolding of `panelBasis`. -/
theorem panelBasis_def {d M : ℕ} {Γ : Set (EuclideanSpace ℝ (Fin d))}
    (P : BoundaryPanelPartition d M Γ) (i : Fin M) (x : EuclideanSpace ℝ (Fin d)) :
    panelBasis P i x = (P.panel i).indicator (fun _ ↦ 1) x := by rfl

@[simp, grind =]
theorem panelBasis_of_mem {d M : ℕ} {Γ : Set (EuclideanSpace ℝ (Fin d))}
    (P : BoundaryPanelPartition d M Γ) {i : Fin M} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ P.panel i) : panelBasis P i x = 1 := indicator_of_mem hx _

@[simp, grind =]
theorem panelBasis_of_notMem {d M : ℕ} {Γ : Set (EuclideanSpace ℝ (Fin d))}
    (P : BoundaryPanelPartition d M Γ) {i : Fin M} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∉ P.panel i) : panelBasis P i x = 0 := indicator_of_notMem hx _

/-- Partition-of-unity property on `Γ`: `∑ i, panelBasis P i x = 1` for every `x ∈ Γ`. -/
theorem sum_panelBasis_eq_one {d M : ℕ} {Γ : Set (EuclideanSpace ℝ (Fin d))}
    (P : BoundaryPanelPartition d M Γ) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Γ) :
    ∑ i : Fin M, panelBasis P i x = 1 := by
  rw [← P.iUnion_panel, mem_iUnion] at hx; obtain ⟨i₀, hxi₀⟩ := hx
  rw [Finset.sum_eq_single i₀]
  · exact panelBasis_of_mem P hxi₀
  · exact fun i _ hne ↦ panelBasis_of_notMem P fun hxi ↦
      (P.pairwise_disjoint hne).le_bot ⟨hxi, hxi₀⟩
  · exact fun hnot ↦ absurd (Finset.mem_univ i₀) hnot

/-- Finite-dimensional piecewise-constant boundary element space `X_h = span_ℝ {φ_1, …, φ_M}`. -/
def panelSpace {d M : ℕ} {Γ : Set (EuclideanSpace ℝ (Fin d))}
    (P : BoundaryPanelPartition d M Γ) : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ) :=
  Submodule.span ℝ (Set.range (panelBasis P))

/-- Definitional unfolding of `panelSpace`. -/
theorem panelSpace_def {d M : ℕ} {Γ : Set (EuclideanSpace ℝ (Fin d))}
    (P : BoundaryPanelPartition d M Γ) :
    panelSpace P = Submodule.span ℝ (Set.range (panelBasis P)) := by rfl

/-- `panelSpace P` is finite-dimensional over `ℝ`. -/
instance finiteDimensional_panelSpace {d M : ℕ} {Γ : Set (EuclideanSpace ℝ (Fin d))}
    (P : BoundaryPanelPartition d M Γ) : FiniteDimensional ℝ (panelSpace P) :=
  FiniteDimensional.span_of_finite ℝ (Set.finite_range _)

/-- When every panel `P.panel i` is nonempty, `panelBasis P` is `ℝ`-linearly independent. -/
theorem linearIndependent_panelBasis {d M : ℕ} {Γ : Set (EuclideanSpace ℝ (Fin d))}
    (P : BoundaryPanelPartition d M Γ) (hne : ∀ i, (P.panel i).Nonempty) :
    LinearIndependent ℝ (panelBasis P) := by
  rw [Fintype.linearIndependent_iff]; intro c hc i₀
  obtain ⟨x₀, hx₀⟩ := hne i₀; have heval := congrFun hc x₀
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at heval
  rw [Finset.sum_eq_single i₀] at heval
  · simpa [panelBasis_of_mem P hx₀] using heval
  · exact fun i _ hi ↦ by
      rw [panelBasis_of_notMem P (fun hxi ↦ (P.pairwise_disjoint hi).le_bot ⟨hxi, hx₀⟩), mul_zero]
  · exact fun hnot ↦ absurd (Finset.mem_univ i₀) hnot

/-- When every panel `P.panel i` is nonempty, `dim_ℝ X_h = M`. -/
theorem finrank_panelSpace_eq {d M : ℕ} {Γ : Set (EuclideanSpace ℝ (Fin d))}
    (P : BoundaryPanelPartition d M Γ) (hne : ∀ i, (P.panel i).Nonempty) :
    Module.finrank ℝ (panelSpace P) = M := by
  rw [panelSpace_def, finrank_span_eq_card (linearIndependent_panelBasis P hne), Fintype.card_fin]

/-- Galerkin single-layer system matrix `V_G(s) ∈ ℂ^{M × M}` for a radial frequency-domain kernel
`K`, defined via the variational double boundary integral over `Γ × Γ` against `φ_i(y) φ_j(x)`. -/
def galerkinMatrix {d M : ℕ} {Γ : Set (EuclideanSpace ℝ (Fin d))}
    (P : BoundaryPanelPartition d M Γ) (K : ℂ → ℝ → ℂ) (s : ℂ) : Matrix (Fin M) (Fin M) ℂ :=
  Matrix.of fun i j ↦ ∫ x in Γ, (∫ y in Γ,
    K s ‖x - y‖ * (panelBasis P i y : ℂ) * (panelBasis P j x : ℂ) ∂μHE[d - 1]) ∂μHE[d - 1]

/-- Definitional unfolding of `galerkinMatrix`. -/
theorem galerkinMatrix_def {d M : ℕ} {Γ : Set (EuclideanSpace ℝ (Fin d))}
    (P : BoundaryPanelPartition d M Γ) (K : ℂ → ℝ → ℂ) (s : ℂ) (i j : Fin M) :
    galerkinMatrix P K s i j = ∫ x in Γ, (∫ y in Γ,
      K s ‖x - y‖ * (panelBasis P i y : ℂ) * (panelBasis P j x : ℂ) ∂μHE[d - 1]) ∂μHE[d - 1] := by
  rfl

/-- Two-dimensional Galerkin single-layer BEM matrix `V_G(s)` with kernel `laplaceWaveKernel2D`. -/
def galerkinMatrix2D {M : ℕ} {Γ : Set (EuclideanSpace ℝ (Fin 2))}
    (P : BoundaryPanelPartition 2 M Γ) (s : ℂ) : Matrix (Fin M) (Fin M) ℂ :=
  galerkinMatrix P laplaceWaveKernel2D s

/-- Definitional unfolding of `galerkinMatrix2D`. -/
theorem galerkinMatrix2D_def {M : ℕ} {Γ : Set (EuclideanSpace ℝ (Fin 2))}
    (P : BoundaryPanelPartition 2 M Γ) (s : ℂ) :
    galerkinMatrix2D P s = galerkinMatrix P laplaceWaveKernel2D s := by rfl

/-- Three-dimensional Galerkin BEM matrix `V_G(s)` with kernel `laplaceWaveKernel3D`. -/
def galerkinMatrix3D {M : ℕ} {Γ : Set (EuclideanSpace ℝ (Fin 3))}
    (P : BoundaryPanelPartition 3 M Γ) (s : ℂ) : Matrix (Fin M) (Fin M) ℂ :=
  galerkinMatrix P laplaceWaveKernel3D s

/-- Definitional unfolding of `galerkinMatrix3D`. -/
theorem galerkinMatrix3D_def {M : ℕ} {Γ : Set (EuclideanSpace ℝ (Fin 3))}
    (P : BoundaryPanelPartition 3 M Γ) (s : ℂ) :
    galerkinMatrix3D P s = galerkinMatrix P laplaceWaveKernel3D s := by rfl

/-- **Panel-Integral Reduction of the Galerkin Matrix**: for every radial kernel `K`, evaluating
the basis-weighted `Γ × Γ` double integral reduces identically to integrating `K(s, ‖x - y‖)` over
`x ∈ P.panel j` and `y ∈ P.panel i`. -/
theorem galerkinMatrix_apply_eq_panel_integral {d M : ℕ} {Γ : Set (EuclideanSpace ℝ (Fin d))}
    (P : BoundaryPanelPartition d M Γ) (K : ℂ → ℝ → ℂ) (s : ℂ) (i j : Fin M) :
    galerkinMatrix P K s i j =
      ∫ x in P.panel j, (∫ y in P.panel i, K s ‖x - y‖ ∂μHE[d - 1]) ∂μHE[d - 1] := by
  rw [galerkinMatrix_def]
  have hinner : ∀ x : EuclideanSpace ℝ (Fin d),
      (∫ y in Γ, K s ‖x - y‖ * (panelBasis P i y : ℂ) * (panelBasis P j x : ℂ) ∂μHE[d - 1]) =
        (P.panel j).indicator (fun x' ↦ ∫ y in P.panel i, K s ‖x' - y‖ ∂μHE[d - 1]) x := fun x ↦ by
    by_cases hxj : x ∈ P.panel j
    · rw [panelBasis_of_mem P hxj, Complex.ofReal_one, indicator_of_mem hxj]
      have hind_y : (fun y ↦ K s ‖x - y‖ * (panelBasis P i y : ℂ) * 1) =
          (P.panel i).indicator (fun y ↦ K s ‖x - y‖) := by
        ext y; by_cases hyi : y ∈ P.panel i <;> simp [hyi, panelBasis_of_mem, panelBasis_of_notMem]
      rw [hind_y, setIntegral_indicator (P.measurableSet_panel i),
        inter_eq_right.mpr (P.panel_subset i)]
    · rw [panelBasis_of_notMem P hxj, Complex.ofReal_zero, indicator_of_notMem hxj]; simp
  simp_rw [hinner]
  rw [setIntegral_indicator (P.measurableSet_panel j), inter_eq_right.mpr (P.panel_subset j)]

/-- Euclidean distance `inf_{x ∈ Γ_i, y ∈ Γ_j} ‖x - y‖` between two panels `Γ_i` and `Γ_j`. -/
def panelDist {d M : ℕ} {Γ : Set (EuclideanSpace ℝ (Fin d))}
    (P : BoundaryPanelPartition d M Γ) (i j : Fin M) : ℝ :=
  sInf (Set.image2 dist (P.panel i) (P.panel j))

/-- Definitional unfolding of `panelDist`. -/
theorem panelDist_def {d M : ℕ} {Γ : Set (EuclideanSpace ℝ (Fin d))}
    (P : BoundaryPanelPartition d M Γ) (i j : Fin M) :
    panelDist P i j = sInf (Set.image2 dist (P.panel i) (P.panel j)) := by rfl

/-- Symmetry `panelDist P i j = panelDist P j i`. -/
theorem panelDist_comm {d M : ℕ} {Γ : Set (EuclideanSpace ℝ (Fin d))}
    (P : BoundaryPanelPartition d M Γ) (i j : Fin M) : panelDist P i j = panelDist P j i := by
  rw [panelDist_def, panelDist_def]; congr 1; ext r; simp only [mem_image2]
  exact ⟨fun ⟨x, hx, y, hy, h⟩ ↦ ⟨y, hy, x, hx, dist_comm x y ▸ h⟩,
    fun ⟨y, hy, x, hx, h⟩ ↦ ⟨x, hx, y, hy, dist_comm y x ▸ h⟩⟩

/-- For nonempty panels `P.panel i` and `P.panel j`, `r ≤ panelDist P i j` holds if and only if
`r ≤ ‖x - y‖` for all `x ∈ P.panel j` and `y ∈ P.panel i`. -/
theorem le_panelDist_iff {d M : ℕ} {Γ : Set (EuclideanSpace ℝ (Fin d))}
    (P : BoundaryPanelPartition d M Γ) {i j : Fin M}
    (hi : (P.panel i).Nonempty) (hj : (P.panel j).Nonempty) {r : ℝ} :
    r ≤ panelDist P i j ↔ ∀ x ∈ P.panel j, ∀ y ∈ P.panel i, r ≤ ‖x - y‖ := by
  obtain ⟨y₀, hy₀⟩ := hi; obtain ⟨x₀, hx₀⟩ := hj
  have hbdd : BddBelow (Set.image2 dist (P.panel i) (P.panel j)) :=
    ⟨0, by rintro _ ⟨_, _, _, _, rfl⟩; exact dist_nonneg⟩
  rw [panelDist_def, le_csInf_iff hbdd ⟨dist y₀ x₀, mem_image2_of_mem hy₀ hx₀⟩]
  refine ⟨fun h x hx y hy ↦ ?_, fun h d hd ↦ ?_⟩
  · rw [← dist_eq_norm, dist_comm]
    exact h (dist y x) (mem_image2_of_mem hy hx)
  · obtain ⟨y, hy, x, hx, rfl⟩ := hd
    rw [dist_comm, dist_eq_norm]
    exact h x hx y hy

private lemma norm_double_panel_integral_le {d M : ℕ} {Γ : Set (EuclideanSpace ℝ (Fin d))}
    (P : BoundaryPanelPartition d M Γ) (i j : Fin M)
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ) {B : ℝ}
    (hbound : ∀ x ∈ P.panel j, ∀ y ∈ P.panel i, ‖F x y‖ ≤ B) :
    ‖∫ x in P.panel j, (∫ y in P.panel i, F x y ∂μHE[d - 1]) ∂μHE[d - 1]‖ ≤
      B * μHE[d - 1].real (P.panel j) * μHE[d - 1].real (P.panel i) := by
  have hinner : ∀ x ∈ P.panel j,
      ‖∫ y in P.panel i, F x y ∂μHE[d - 1]‖ ≤ B * μHE[d - 1].real (P.panel i) := fun x hx ↦
    norm_setIntegral_le_of_norm_le_const (P.measure_panel_lt_top i) fun y hy ↦ hbound x hx y hy
  exact (norm_setIntegral_le_of_norm_le_const (P.measure_panel_lt_top j) hinner).trans_eq
    (by ring)

private lemma ae_mem_panel_prod {d M : ℕ} {Γ : Set (EuclideanSpace ℝ (Fin d))}
    (P : BoundaryPanelPartition d M Γ) (j i : Fin M) :
    ∀ᵐ p ∂(((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict (P.panel j)).prod
      ((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict (P.panel i))),
      p ∈ P.panel j ×ˢ P.panel i := by
  let μj := (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict (P.panel j)
  let μi := (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict (P.panel i)
  have : IsFiniteMeasure μj := P.isFiniteMeasure_restrict_panel j
  have : IsFiniteMeasure μi := P.isFiniteMeasure_restrict_panel i
  rw [ae_iff]
  have hsub : {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
      p ∉ P.panel j ×ˢ P.panel i} ⊆ (P.panel j)ᶜ ×ˢ univ ∪ univ ×ˢ (P.panel i)ᶜ := by
    intro p hp
    rw [Set.mem_ofPred_eq, mem_prod, not_and_or] at hp
    exact hp.elim (fun hnotj ↦ Or.inl ⟨hnotj, trivial⟩) (fun hnoti ↦ Or.inr ⟨trivial, hnoti⟩)
  have hnull_j : (μj.prod μi) ((P.panel j)ᶜ ×ˢ univ) = 0 := by
    rw [Measure.prod_prod, Measure.restrict_apply (P.measurableSet_panel j).compl,
      compl_inter_self, measure_empty, zero_mul]
  have hnull_i : (μj.prod μi) (univ ×ˢ (P.panel i)ᶜ) = 0 := by
    rw [Measure.prod_prod, Measure.restrict_apply (P.measurableSet_panel i).compl,
      compl_inter_self, measure_empty, mul_zero]
  exact measure_mono_null hsub (measure_union_null hnull_j hnull_i)

private lemma integrable_panel_prod_of_continuousOn {d M : ℕ}
    {Γ : Set (EuclideanSpace ℝ (Fin d))} (P : BoundaryPanelPartition d M Γ) (j i : Fin M)
    {E : Type*} [NormedAddCommGroup E]
    {G : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → E} {B : ℝ}
    (hcont : ContinuousOn G (P.panel j ×ˢ P.panel i))
    (hbound : ∀ x ∈ P.panel j, ∀ y ∈ P.panel i, ‖G (x, y)‖ ≤ B) :
    Integrable G
      (((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict (P.panel j)).prod
        ((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict (P.panel i))) := by
  let μj := (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict (P.panel j)
  let μi := (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict (P.panel i)
  have : IsFiniteMeasure μj := P.isFiniteMeasure_restrict_panel j
  have : IsFiniteMeasure μi := P.isFiniteMeasure_restrict_panel i
  have hS : MeasurableSet (P.panel j ×ˢ P.panel i) :=
    (P.measurableSet_panel j).prod (P.measurableSet_panel i)
  have hmeas : AEStronglyMeasurable G (μj.prod μi) := by
    refine ((aestronglyMeasurable_indicator_iff hS).mpr (hcont.aestronglyMeasurable hS)).congr ?_
    filter_upwards [ae_mem_panel_prod P j i] with p hp using indicator_of_mem hp G
  refine (integrable_const B).mono' hmeas ?_
  filter_upwards [ae_mem_panel_prod P j i] with p hp using hbound p.1 hp.1 p.2 hp.2

/-- Fubini swap and symmetry `galerkinMatrix3D P s i j = galerkinMatrix3D P s j i` for separated
panels (`0 < r_ij`) when `0 ≤ s.re`. -/
theorem galerkinMatrix3D_symm_of_sep {M : ℕ} {Γ : Set (EuclideanSpace ℝ (Fin 3))}
    (P : BoundaryPanelPartition 3 M Γ) {s : ℂ} (hs : 0 ≤ s.re) {i j : Fin M} {r_ij : ℝ}
    (hr : 0 < r_ij) (hsep : ∀ x ∈ P.panel j, ∀ y ∈ P.panel i, r_ij ≤ ‖x - y‖) :
    (galerkinMatrix3D P s i j =
      ∫ x in P.panel i, (∫ y in P.panel j, laplaceWaveKernel3D s ‖x - y‖ ∂μHE[2]) ∂μHE[2]) ∧
    galerkinMatrix3D P s i j = galerkinMatrix3D P s j i := by
  let μj := (μHE[2] : Measure (EuclideanSpace ℝ (Fin 3))).restrict (P.panel j)
  let μi := (μHE[2] : Measure (EuclideanSpace ℝ (Fin 3))).restrict (P.panel i)
  have : IsFiniteMeasure μj := P.isFiniteMeasure_restrict_panel j
  have : IsFiniteMeasure μi := P.isFiniteMeasure_restrict_panel i
  let G : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℂ :=
    fun p ↦ laplaceWaveKernel3D s ‖p.1 - p.2‖
  have hcont : ContinuousOn G (P.panel j ×ˢ P.panel i) := by
    have hG_eq : G = fun p ↦
        Complex.exp (-s * (‖p.1 - p.2‖ : ℂ)) / (4 * (Real.pi : ℂ) * (‖p.1 - p.2‖ : ℂ)) := by
      ext p; exact laplaceWaveKernel3D_def s ‖p.1 - p.2‖
    rw [hG_eq]
    intro p hp
    have hp_ne : 4 * (Real.pi : ℂ) * (‖p.1 - p.2‖ : ℂ) ≠ 0 := by
      have hpos : 0 < ‖p.1 - p.2‖ := hr.trans_le (hsep p.1 hp.1 p.2 hp.2)
      exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        (Complex.ofReal_ne_zero.mpr hpos.ne')
    exact (by fun_prop (disch := exact hp_ne) : ContinuousAt _ p).continuousWithinAt
  have hint : Integrable G (μj.prod μi) := by
    refine integrable_panel_prod_of_continuousOn P j i (B := (4 * Real.pi * r_ij)⁻¹) hcont ?_
    intro x hx y hy
    have hd : r_ij ≤ ‖x - y‖ := hsep x hx y hy
    have hpos : 0 < ‖x - y‖ := hr.trans_le hd
    dsimp only [G]
    rw [laplaceWaveKernel3D_def, norm_div, Complex.norm_exp,
      show (-s * (‖x - y‖ : ℂ)).re = -s.re * ‖x - y‖ by simp,
      norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_real, Real.norm_of_nonneg hpos.le]
    have hexp_le : Real.exp (-s.re * ‖x - y‖) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    calc Real.exp (-s.re * ‖x - y‖) / (4 * Real.pi * ‖x - y‖)
        ≤ 1 / (4 * Real.pi * ‖x - y‖) := div_le_div_of_nonneg_right hexp_le (by positivity)
      _ ≤ 1 / (4 * Real.pi * r_ij) :=
          one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hd (by positivity))
      _ = (4 * Real.pi * r_ij)⁻¹ := one_div _
  have hswap : galerkinMatrix3D P s i j =
      ∫ y in P.panel i, (∫ x in P.panel j, laplaceWaveKernel3D s ‖y - x‖ ∂μHE[2]) ∂μHE[2] := by
    rw [galerkinMatrix3D_def, galerkinMatrix_apply_eq_panel_integral]
    exact (integral_integral_swap hint).trans (integral_congr_ae (Eventually.of_forall fun y ↦
      integral_congr_ae (Eventually.of_forall fun x ↦ by dsimp only [G]; rw [norm_sub_rev])))
  exact ⟨hswap,
    hswap.trans (galerkinMatrix_apply_eq_panel_integral P laplaceWaveKernel3D s j i).symm⟩

private lemma continuousOn_laplaceWaveKernel2D_panel_prod {M : ℕ}
    {Γ : Set (EuclideanSpace ℝ (Fin 2))} (P : BoundaryPanelPartition 2 M Γ) {s : ℂ}
    (hs : 0 < s.re) {i j : Fin M} {r_ij : ℝ} (hr : 0 < r_ij)
    (hsep : ∀ x ∈ P.panel j, ∀ y ∈ P.panel i, r_ij ≤ ‖x - y‖) :
    ContinuousOn (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      laplaceWaveKernel2D s ‖p.1 - p.2‖) (P.panel j ×ˢ P.panel i) := by
  have hG_eq : (fun q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      laplaceWaveKernel2D s ‖q.1 - q.2‖) =
      fun q ↦ (2 * Real.pi : ℂ)⁻¹ * Complex.besselK 0 (s * (‖q.1 - q.2‖ : ℂ)) := by
    ext q; exact laplaceWaveKernel2D_def s ‖q.1 - q.2‖
  rw [hG_eq]
  intro p hp
  have hre : 0 < (s * (‖p.1 - p.2‖ : ℂ)).re := by
    simpa [Complex.mul_re] using mul_pos hs (hr.trans_le (hsep p.1 hp.1 p.2 hp.2))
  have hK_cont : ContinuousAt (Complex.besselK 0) (s * (‖p.1 - p.2‖ : ℂ)) :=
    (Complex.differentiableAt_besselK 0 hre).continuousAt
  have harg_cont : ContinuousAt
      (fun q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ s * (‖q.1 - q.2‖ : ℂ)) p :=
    by fun_prop
  have hcomp : ContinuousAt
      (fun q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        Complex.besselK 0 (s * (‖q.1 - q.2‖ : ℂ))) p :=
    ContinuousAt.comp
      (f := fun q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ s * (‖q.1 - q.2‖ : ℂ))
      hK_cont harg_cont
  exact (continuousAt_const.mul hcomp).continuousWithinAt

/-- Fubini swap and symmetry `galerkinMatrix2D P s i j = galerkinMatrix2D P s j i` for separated
panels (`0 < r_ij`) when `0 < s.re`. -/
theorem galerkinMatrix2D_symm_of_sep {M : ℕ} {Γ : Set (EuclideanSpace ℝ (Fin 2))}
    (P : BoundaryPanelPartition 2 M Γ) {s : ℂ} (hs : 0 < s.re) {i j : Fin M} {r_ij : ℝ}
    (hr : 0 < r_ij) (hsep : ∀ x ∈ P.panel j, ∀ y ∈ P.panel i, r_ij ≤ ‖x - y‖) :
    (galerkinMatrix2D P s i j =
      ∫ x in P.panel i, (∫ y in P.panel j, laplaceWaveKernel2D s ‖x - y‖ ∂μHE[1]) ∂μHE[1]) ∧
    galerkinMatrix2D P s i j = galerkinMatrix2D P s j i := by
  let μj := (μHE[1] : Measure (EuclideanSpace ℝ (Fin 2))).restrict (P.panel j)
  let μi := (μHE[1] : Measure (EuclideanSpace ℝ (Fin 2))).restrict (P.panel i)
  have : IsFiniteMeasure μj := P.isFiniteMeasure_restrict_panel j
  have : IsFiniteMeasure μi := P.isFiniteMeasure_restrict_panel i
  let G : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℂ :=
    fun p ↦ laplaceWaveKernel2D s ‖p.1 - p.2‖
  have hcont : ContinuousOn G (P.panel j ×ˢ P.panel i) :=
    continuousOn_laplaceWaveKernel2D_panel_prod P hs hr hsep
  have hint : Integrable G (μj.prod μi) := by
    refine integrable_panel_prod_of_continuousOn P j i
      (B := (2 * Real.pi)⁻¹ * Real.besselK 0 (s.re * r_ij)) hcont ?_
    intro x hx y hy
    have hd : r_ij ≤ ‖x - y‖ := hsep x hx y hy
    dsimp only [G]
    rw [laplaceWaveKernel2D_def, norm_mul, norm_inv, norm_mul, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    have hK : ‖Complex.besselK 0 (s * (‖x - y‖ : ℂ))‖ ≤ Real.besselK 0 (s.re * r_ij) :=
      (Complex.norm_besselK_le 0 _).trans
        (by simpa [Complex.mul_re] using
          Real.besselK_anti_right 0 (mul_pos hs hr) (mul_le_mul_of_nonneg_left hd hs.le))
    exact mul_le_mul_of_nonneg_left hK (by positivity)
  have hswap : galerkinMatrix2D P s i j =
      ∫ y in P.panel i, (∫ x in P.panel j, laplaceWaveKernel2D s ‖y - x‖ ∂μHE[1]) ∂μHE[1] := by
    rw [galerkinMatrix2D_def, galerkinMatrix_apply_eq_panel_integral]
    exact (integral_integral_swap hint).trans (integral_congr_ae (Eventually.of_forall fun y ↦
      integral_congr_ae (Eventually.of_forall fun x ↦ by dsimp only [G]; rw [norm_sub_rev])))
  exact ⟨hswap,
    hswap.trans (galerkinMatrix_apply_eq_panel_integral P laplaceWaveKernel2D s j i).symm⟩

/-- **3D Galerkin Panel Exponential Bound**: for `0 < r_ij`, `r_ij ≤ ‖x - y‖` across
`P.panel j × P.panel i`, and `0 ≤ s.re` (including `σ = 0`),
`‖exp (s r_ij) * (V_G(s))_{i j}‖ ≤ (4 π r_ij)⁻¹ |Γ_j| |Γ_i|`. -/
theorem norm_exp_mul_galerkinMatrix3D_le {M : ℕ} {Γ : Set (EuclideanSpace ℝ (Fin 3))}
    (P : BoundaryPanelPartition 3 M Γ) {s : ℂ} (hs : 0 ≤ s.re) {i j : Fin M} {r_ij : ℝ}
    (hr : 0 < r_ij) (hsep : ∀ x ∈ P.panel j, ∀ y ∈ P.panel i, r_ij ≤ ‖x - y‖) :
    ‖Complex.exp (s * (r_ij : ℂ)) * galerkinMatrix3D P s i j‖ ≤
      (4 * Real.pi * r_ij)⁻¹ * μHE[2].real (P.panel j) * μHE[2].real (P.panel i) := by
  rw [galerkinMatrix3D_def, galerkinMatrix_apply_eq_panel_integral, ← integral_const_mul]
  simp_rw [← integral_const_mul]
  refine norm_double_panel_integral_le P i j _ fun x hx y hy ↦ ?_
  have hd : r_ij ≤ ‖x - y‖ := hsep x hx y hy
  have hpos : 0 < ‖x - y‖ := hr.trans_le hd
  rw [laplaceWaveKernel3D_def, mul_div_assoc', ← Complex.exp_add, norm_div, Complex.norm_exp,
    show (s * (r_ij : ℂ) + -s * (‖x - y‖ : ℂ)).re = s.re * (r_ij - ‖x - y‖) by simp; ring,
    norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_real, Real.norm_of_nonneg hpos.le]
  have hexp_le : Real.exp (s.re * (r_ij - ‖x - y‖)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hs (by linarith))
  calc Real.exp (s.re * (r_ij - ‖x - y‖)) / (4 * Real.pi * ‖x - y‖)
      ≤ 1 / (4 * Real.pi * ‖x - y‖) := div_le_div_of_nonneg_right hexp_le (by positivity)
    _ ≤ 1 / (4 * Real.pi * r_ij) :=
        one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hd (by positivity))
    _ = (4 * Real.pi * r_ij)⁻¹ := one_div _

/-- **2D Galerkin Panel Exponential Bound**: for `0 < r_ij`, `r_ij ≤ ‖x - y‖` across
`P.panel j × P.panel i`, `0 < σ`, and `σ ≤ s.re`,
`‖exp (s r_ij) * (V_G(s))_{i j}‖ ≤ laplaceKernelExpBound2D σ r_ij * |Γ_j| * |Γ_i|`. -/
theorem norm_exp_mul_galerkinMatrix2D_le {M : ℕ} {Γ : Set (EuclideanSpace ℝ (Fin 2))}
    (P : BoundaryPanelPartition 2 M Γ) {σ : ℝ} (hσ : 0 < σ) {s : ℂ} (hs : σ ≤ s.re)
    {i j : Fin M} {r_ij : ℝ} (hr : 0 < r_ij)
    (hsep : ∀ x ∈ P.panel j, ∀ y ∈ P.panel i, r_ij ≤ ‖x - y‖) :
    ‖Complex.exp (s * (r_ij : ℂ)) * galerkinMatrix2D P s i j‖ ≤
      laplaceKernelExpBound2D σ r_ij * μHE[1].real (P.panel j) * μHE[1].real (P.panel i) := by
  rw [galerkinMatrix2D_def, galerkinMatrix_apply_eq_panel_integral, ← integral_const_mul]
  simp_rw [← integral_const_mul]
  exact norm_double_panel_integral_le P i j _ fun x hx y hy ↦
    norm_exp_mul_laplaceWaveKernel2D_le_of_re_ge hσ hr (hsep x hx y hy) hs

/-- `panelDist`-phrased 3D Galerkin panel bound for nonempty panels `P.panel i` and `P.panel j`. -/
theorem norm_exp_mul_galerkinMatrix3D_le_of_le_panelDist {M : ℕ}
    {Γ : Set (EuclideanSpace ℝ (Fin 3))} (P : BoundaryPanelPartition 3 M Γ) {s : ℂ}
    (hs : 0 ≤ s.re) {i j : Fin M} (hi : (P.panel i).Nonempty) (hj : (P.panel j).Nonempty)
    {r_ij : ℝ} (hr : 0 < r_ij) (hdist : r_ij ≤ panelDist P i j) :
    ‖Complex.exp (s * (r_ij : ℂ)) * galerkinMatrix3D P s i j‖ ≤
      (4 * Real.pi * r_ij)⁻¹ * μHE[2].real (P.panel j) * μHE[2].real (P.panel i) :=
  norm_exp_mul_galerkinMatrix3D_le P hs hr ((le_panelDist_iff P hi hj).mp hdist)

/-- `panelDist`-phrased 2D Galerkin panel bound for nonempty panels `P.panel i` and `P.panel j`. -/
theorem norm_exp_mul_galerkinMatrix2D_le_of_le_panelDist {M : ℕ}
    {Γ : Set (EuclideanSpace ℝ (Fin 2))} (P : BoundaryPanelPartition 2 M Γ) {σ : ℝ}
    (hσ : 0 < σ) {s : ℂ} (hs : σ ≤ s.re) {i j : Fin M} (hi : (P.panel i).Nonempty)
    (hj : (P.panel j).Nonempty) {r_ij : ℝ} (hr : 0 < r_ij) (hdist : r_ij ≤ panelDist P i j) :
    ‖Complex.exp (s * (r_ij : ℂ)) * galerkinMatrix2D P s i j‖ ≤
      laplaceKernelExpBound2D σ r_ij * μHE[1].real (P.panel j) * μHE[1].real (P.panel i) :=
  norm_exp_mul_galerkinMatrix2D_le P hσ hs hr ((le_panelDist_iff P hi hj).mp hdist)

/-- **Unboundedness of Unshifted 2D Galerkin Panel Entries on `{0 < s.re}`**: for any 2D panel
partition `P` and separated panels `i, j` of positive finite `μHE[1]` measure and bounded mutual
distance, and for every real constant `C`, there exists `s ∈ ℂ` with `0 < s.re` such that
`C < ‖exp (s r_ij) * galerkinMatrix2D P s i j‖`. -/
theorem exists_re_pos_lt_norm_exp_mul_galerkinMatrix2D {M : ℕ}
    {Γ : Set (EuclideanSpace ℝ (Fin 2))} (P : BoundaryPanelPartition 2 M Γ)
    {i j : Fin M} (hi : 0 < μHE[1].real (P.panel i)) (hj : 0 < μHE[1].real (P.panel j))
    {r_ij : ℝ} (hr : 0 < r_ij) (hsep : ∀ x ∈ P.panel j, ∀ y ∈ P.panel i, r_ij ≤ ‖x - y‖)
    (hbdd : ∃ R > 0, ∀ x ∈ P.panel j, ∀ y ∈ P.panel i, ‖x - y‖ ≤ R) (C : ℝ) :
    ∃ s : ℂ, 0 < s.re ∧ C < ‖Complex.exp (s * (r_ij : ℂ)) * galerkinMatrix2D P s i j‖ := by
  obtain ⟨R, hR_pos, hR⟩ := hbdd
  let A : ℝ := μHE[1].real (P.panel j) * μHE[1].real (P.panel i)
  have hA_pos : 0 < A := mul_pos hj hi
  let M_val : ℝ := max C 0 + 1
  obtain ⟨z, hz_pos, hzK⟩ := exists_pos_lt_besselK_zero (2 * Real.pi * M_val / A)
  let σ : ℝ := z / R; have hσ_pos : 0 < σ := div_pos hz_pos hR_pos
  have hσR : σ * R = z := div_mul_cancel₀ z hR_pos.ne'
  refine ⟨(σ : ℂ), by simpa using hσ_pos, ?_⟩
  let μj := (μHE[1] : Measure (EuclideanSpace ℝ (Fin 2))).restrict (P.panel j)
  let μi := (μHE[1] : Measure (EuclideanSpace ℝ (Fin 2))).restrict (P.panel i)
  have : IsFiniteMeasure μj := P.isFiniteMeasure_restrict_panel j
  have : IsFiniteMeasure μi := P.isFiniteMeasure_restrict_panel i
  let g : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun p ↦ (2 * Real.pi)⁻¹ * Real.besselK 0 (σ * ‖p.1 - p.2‖)
  have hK_real : ∀ r : ℝ,
      laplaceWaveKernel2D (σ : ℂ) r = (((2 * Real.pi)⁻¹ * Real.besselK 0 (σ * r) : ℝ) : ℂ) :=
    fun r ↦ by
      rw [laplaceWaveKernel2D_def, ← Complex.ofReal_mul, Complex.besselK_ofReal]; push_cast; rfl
  have hcont_g : ContinuousOn g (P.panel j ×ˢ P.panel i) := by
    have hcont_C :=
      continuousOn_laplaceWaveKernel2D_panel_prod P (s := (σ : ℂ)) (by simpa using hσ_pos) hr hsep
    have heq : (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        (laplaceWaveKernel2D (σ : ℂ) ‖p.1 - p.2‖).re) = g := by ext p; simp [hK_real, g]
    exact heq ▸ Complex.continuous_re.comp_continuousOn hcont_C
  have hg_int : Integrable g (μj.prod μi) := by
    refine integrable_panel_prod_of_continuousOn P j i
      (B := (2 * Real.pi)⁻¹ * Real.besselK 0 (σ * r_ij)) hcont_g fun x hx y hy ↦ ?_
    have hd : r_ij ≤ ‖x - y‖ := hsep x hx y hy
    rw [Real.norm_of_nonneg
      (mul_nonneg (by positivity) (Real.besselK_pos 0 (mul_pos hσ_pos (hr.trans_le hd))).le)]
    exact mul_le_mul_of_nonneg_left
      (Real.besselK_anti_right 0 (mul_pos hσ_pos hr) (mul_le_mul_of_nonneg_left hd hσ_pos.le))
      (by positivity)
  let c : ℝ := (2 * Real.pi)⁻¹ * Real.besselK 0 z
  have hc_pos : 0 < c := mul_pos (by positivity) (Real.besselK_pos 0 hz_pos)
  have hc_le : ∀ᵐ p ∂(μj.prod μi), c ≤ g p := by
    filter_upwards [ae_mem_panel_prod P j i] with p hp
    have harg_pos : 0 < σ * ‖p.1 - p.2‖ := mul_pos hσ_pos (hr.trans_le (hsep p.1 hp.1 p.2 hp.2))
    have harg_le : σ * ‖p.1 - p.2‖ ≤ z :=
      (mul_le_mul_of_nonneg_left (hR p.1 hp.1 p.2 hp.2) hσ_pos.le).trans_eq hσR
    exact mul_le_mul_of_nonneg_left (Real.besselK_anti_right 0 harg_pos harg_le) (by positivity)
  have hprod_meas : (μj.prod μi).real univ = A := by
    rw [measureReal_def, ← univ_prod_univ, Measure.prod_prod, ENNReal.toReal_mul]
    simp [μj, μi, A, measureReal_def]
  let I_real : ℝ := ∫ x in P.panel j, (∫ y in P.panel i, g (x, y) ∂μHE[1]) ∂μHE[1]
  have hI_ge : A * c ≤ I_real := by
    calc A * c = ∫ _ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2), c ∂(μj.prod μi) := by
          rw [integral_const, hprod_meas, smul_eq_mul]
      _ ≤ ∫ p, g p ∂(μj.prod μi) := integral_mono_ae (integrable_const c) hg_int hc_le
      _ = I_real := integral_prod g hg_int
  have hinner_eq : ∀ x : EuclideanSpace ℝ (Fin 2),
      (∫ y in P.panel i, laplaceWaveKernel2D (σ : ℂ) ‖x - y‖ ∂μHE[1]) =
        ((∫ y in P.panel i, g (x, y) ∂μHE[1] : ℝ) : ℂ) := fun x ↦ by
    simp_rw [hK_real]; exact integral_ofReal
  have hgal_eq : galerkinMatrix2D P (σ : ℂ) i j = (I_real : ℂ) := by
    rw [galerkinMatrix2D_def, galerkinMatrix_apply_eq_panel_integral]
    simp_rw [hinner_eq]; exact integral_ofReal
  have hI_nonneg : 0 ≤ I_real := (mul_pos hA_pos hc_pos).le.trans hI_ge
  have hexp_eq : Complex.exp ((σ : ℂ) * (r_ij : ℂ)) = (Real.exp (σ * r_ij) : ℂ) := by
    rw [← Complex.ofReal_mul, Complex.ofReal_exp]
  rw [hexp_eq, hgal_eq, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le, Complex.norm_real, Real.norm_of_nonneg hI_nonneg]
  have hexp_ge : (1 : ℝ) ≤ Real.exp (σ * r_ij) := Real.one_le_exp (mul_pos hσ_pos hr).le
  have hM_lt : M_val < A * c := by
    have hdiv : 2 * Real.pi * M_val < Real.besselK 0 z * A := (div_lt_iff₀ hA_pos).mp hzK
    calc M_val = (2 * Real.pi)⁻¹ * (2 * Real.pi * M_val) := by field_simp [Real.pi_ne_zero]
      _ < (2 * Real.pi)⁻¹ * (Real.besselK 0 z * A) := mul_lt_mul_of_pos_left hdiv (by positivity)
      _ = A * c := by dsimp [c]; ring
  have hC_lt : C < M_val := by dsimp [M_val]; linarith [le_max_left C 0]
  exact (hC_lt.trans hM_lt).trans_le (hI_ge.trans (le_mul_of_one_le_left hI_nonneg hexp_ge))

/-- Negated form of `exists_re_pos_lt_norm_exp_mul_galerkinMatrix2D`: in two dimensions, no single
constant `C` bounds `‖exp (s r_ij) * galerkinMatrix2D P s i j‖` across all `0 < s.re`, confirming
that `σ > 0` is required in 2D. -/
theorem not_exists_bound_exp_mul_galerkinMatrix2D_re_pos {M : ℕ}
    {Γ : Set (EuclideanSpace ℝ (Fin 2))} (P : BoundaryPanelPartition 2 M Γ)
    {i j : Fin M} (hi : 0 < μHE[1].real (P.panel i)) (hj : 0 < μHE[1].real (P.panel j))
    {r_ij : ℝ} (hr : 0 < r_ij) (hsep : ∀ x ∈ P.panel j, ∀ y ∈ P.panel i, r_ij ≤ ‖x - y‖)
    (hbdd : ∃ R > 0, ∀ x ∈ P.panel j, ∀ y ∈ P.panel i, ‖x - y‖ ≤ R) :
    ¬ ∃ C : ℝ, ∀ s : ℂ, 0 < s.re →
      ‖Complex.exp (s * (r_ij : ℂ)) * galerkinMatrix2D P s i j‖ ≤ C := by
  rintro ⟨C, hC⟩
  obtain ⟨s, hs, hgt⟩ := exists_re_pos_lt_norm_exp_mul_galerkinMatrix2D P hi hj hr hsep hbdd C
  linarith [hC s hs]

/-- Galerkin right-hand side projection vector `(g(t))_i = ∫ x in Γ, g(t, x) φ_i(x) ∂μHE[d - 1]`. -/
def galerkinRHS {d M : ℕ} {Γ : Set (EuclideanSpace ℝ (Fin d))}
    (P : BoundaryPanelPartition d M Γ) (g : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ)
    (i : Fin M) : ℝ := ∫ x in Γ, g t x * panelBasis P i x ∂μHE[d - 1]

/-- Definitional unfolding of `galerkinRHS`. -/
theorem galerkinRHS_def {d M : ℕ} {Γ : Set (EuclideanSpace ℝ (Fin d))}
    (P : BoundaryPanelPartition d M Γ) (g : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ)
    (i : Fin M) : galerkinRHS P g t i = ∫ x in Γ, g t x * panelBasis P i x ∂μHE[d - 1] := by rfl

/-- `galerkinRHS` reduces to the single-panel integral `∫ x in P.panel i, g t x ∂μHE[d - 1]`. -/
@[simp, grind =]
theorem galerkinRHS_eq_panel_integral {d M : ℕ} {Γ : Set (EuclideanSpace ℝ (Fin d))}
    (P : BoundaryPanelPartition d M Γ) (g : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ)
    (i : Fin M) : galerkinRHS P g t i = ∫ x in P.panel i, g t x ∂μHE[d - 1] := by
  rw [galerkinRHS_def]
  have hind : (fun x ↦ g t x * panelBasis P i x) = (P.panel i).indicator (g t) := by
    ext x; by_cases hxi : x ∈ P.panel i <;> simp [hxi, panelBasis_of_mem, panelBasis_of_notMem]
  rw [hind, setIntegral_indicator (P.measurableSet_panel i), inter_eq_right.mpr (P.panel_subset i)]

/-- Time-domain 2D Galerkin semi-discrete operator `V_G(∂_t) φ(t) ∈ ℝ^M` obtained by testing
`retardedSingleLayer2D` of `∑ j, φ(τ)_j φ_j(y)` against `φ_i`. -/
def galerkinTimeOp2D {M : ℕ} {Γ : Set (EuclideanSpace ℝ (Fin 2))}
    (P : BoundaryPanelPartition 2 M Γ) (φ : ℝ → Fin M → ℝ) (t : ℝ) (i : Fin M) : ℝ :=
  ∫ x in P.panel i,
    retardedSingleLayer2D Γ (fun τ y ↦ ∑ j : Fin M, φ τ j * panelBasis P j y) t x ∂μHE[1]

/-- Time-domain 3D Galerkin semi-discrete operator `V_G(∂_t) φ(t) ∈ ℝ^M` obtained by testing
`TauCeti.retardedSingleLayerPotential Ω 1` of `∑ j, φ(τ)_j φ_j(y)` against `φ_i`. -/
def galerkinTimeOp3D {M : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (P : BoundaryPanelPartition 3 M (frontier Ω)) (φ : ℝ → Fin M → ℝ) (t : ℝ) (i : Fin M) : ℝ :=
  ∫ x in P.panel i, TauCeti.retardedSingleLayerPotential Ω 1
    (fun τ y ↦ ∑ j : Fin M, φ τ j * panelBasis P j y) x t ∂μHE[2]

/-- Semi-discrete 2D Galerkin BEM equation `V_G(∂_t) φ(t) = g(t)` on `[0, T]`. -/
def SolvesGalerkinSemiDiscrete2D {M : ℕ} {Γ : Set (EuclideanSpace ℝ (Fin 2))}
    (P : BoundaryPanelPartition 2 M Γ) (T : ℝ) (φ : ℝ → Fin M → ℝ)
    (g : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  ∀ t ∈ Icc 0 T, galerkinTimeOp2D P φ t = galerkinRHS P g t

/-- Semi-discrete 3D Galerkin BEM equation `V_G(∂_t) φ(t) = g(t)` on `[0, T]`. -/
def SolvesGalerkinSemiDiscrete3D {M : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (P : BoundaryPanelPartition 3 M (frontier Ω)) (T : ℝ) (φ : ℝ → Fin M → ℝ)
    (g : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ) : Prop :=
  ∀ t ∈ Icc 0 T, galerkinTimeOp3D P φ t = galerkinRHS P g t

/-- Time-domain panel arrival-time vanishing in 2D: if `φ` is supported solely on panel `i` and
`r_ij ≤ ‖x - y‖` across `P.panel j × P.panel i`, then `(V_G(∂_t) φ(t))_j = 0` for all `t ≤ r_ij`. -/
theorem galerkinTimeOp2D_eq_zero_of_supported_panel_le {M : ℕ}
    {Γ : Set (EuclideanSpace ℝ (Fin 2))} (P : BoundaryPanelPartition 2 M Γ)
    {φ : ℝ → Fin M → ℝ} {i j : Fin M} {r_ij t : ℝ} (hsupp : ∀ τ, ∀ k ≠ i, φ τ k = 0)
    (hsep : ∀ x ∈ P.panel j, ∀ y ∈ P.panel i, r_ij ≤ ‖x - y‖) (ht : t ≤ r_ij) :
    galerkinTimeOp2D P φ t j = 0 := by
  unfold galerkinTimeOp2D
  refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
  rw [retardedSingleLayer2D_def]
  refine setIntegral_eq_zero_of_forall_eq_zero fun τ hτ ↦ ?_
  refine setIntegral_eq_zero_of_forall_eq_zero fun y _ ↦ ?_
  have hsum : (∑ k : Fin M, φ τ k * panelBasis P k y) = φ τ i * panelBasis P i y :=
    Finset.sum_eq_single i (fun k _ hk ↦ by rw [hsupp τ k hk, zero_mul])
      (fun hnot ↦ absurd (Finset.mem_univ i) hnot)
  rw [hsum]
  by_cases hyi : y ∈ P.panel i
  · rw [waveFundKernel2D_of_le (by linarith [hτ.1, hsep x hx y hyi]), zero_mul]
  · rw [panelBasis_of_notMem P hyi, mul_zero, mul_zero]

private def sphereThreePanelPartitionAux (n : ℕ) :
    BoundaryPanelPartition (n + 1) 3
      (frontier (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) where
  panel k :=
    let S := frontier (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    match k.val with
    | 0 => {x ∈ S | x 0 < -(1 / 2 : ℝ)}
    | 1 => {x ∈ S | -(1 / 2 : ℝ) ≤ x 0 ∧ x 0 ≤ (1 / 2 : ℝ)}
    | _ => {x ∈ S | (1 / 2 : ℝ) < x 0}
  measurableSet_panel k := by
    have hS := (isClosed_frontier (s := ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)).measurableSet
    have hc0 : Measurable fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ x 0 :=
      (PiLp.continuous_apply 2 _ 0).measurable
    fin_cases k
    · exact hS.inter (measurableSet_lt hc0 measurable_const)
    · exact hS.inter ((measurableSet_le measurable_const hc0).inter
        (measurableSet_le hc0 measurable_const))
    · exact hS.inter (measurableSet_lt measurable_const hc0)
  pairwise_disjoint := by
    intro i j hij; rw [disjoint_left]; intro x hxi hxj
    fin_cases i <;> fin_cases j <;> simp at hij hxi hxj <;> linarith
  iUnion_panel := by
    ext x; simp only [mem_iUnion]
    refine ⟨fun ⟨i, hi⟩ ↦ by fin_cases i <;> exact hi.1, fun hx ↦ ?_⟩
    rcases lt_trichotomy (x 0) (-(1 / 2 : ℝ)) with hlt | heq | hgt
    · exact ⟨0, hx, hlt⟩
    · exact ⟨1, hx, heq.ge, by linarith⟩
    · exact (le_or_gt (x 0) (1 / 2 : ℝ)).elim (fun hle ↦ ⟨1, hx, hgt.le, hle⟩)
        (fun hgt' ↦ ⟨2, hx, hgt'⟩)
  measure_panel_lt_top k := by
    let S := frontier (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    have hsphere : μHE[n] S < ⊤ := by
      dsimp only [S]
      rw [frontier_ball (0 : EuclideanSpace ℝ (Fin (n + 1))) one_ne_zero,
        TauCeti.euclideanHausdorffMeasure_sphere_eq_ofReal_roundSphereVolume
          finrank_euclideanSpace_fin]
      exact ENNReal.ofReal_lt_top
    have hsub : (match k.val with
        | 0 => {x ∈ S | x 0 < -(1 / 2 : ℝ)}
        | 1 => {x ∈ S | -(1 / 2 : ℝ) ≤ x 0 ∧ x 0 ≤ (1 / 2 : ℝ)}
        | _ => {x ∈ S | (1 / 2 : ℝ) < x 0}) ⊆ S := by fin_cases k <;> intro _ hx <;> exact hx.1
    simpa [Nat.add_sub_cancel] using (measure_mono hsub).trans_lt hsphere

private lemma sphereThreePanelPartitionAux_nonempty_and_sep {n : ℕ} (hn : 1 ≤ n) :
    (∀ i : Fin 3, ((sphereThreePanelPartitionAux n).panel i).Nonempty) ∧
    Module.finrank ℝ (panelSpace (sphereThreePanelPartitionAux n)) = 3 ∧
    (1 : ℝ) ≤ panelDist (sphereThreePanelPartitionAux n) 0 2 := by
  have hfront : frontier (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) =
      sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 := frontier_ball 0 one_ne_zero
  have hne : ∀ i : Fin 3, ((sphereThreePanelPartitionAux n).panel i).Nonempty := fun i ↦ by
    fin_cases i
    · refine ⟨-EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ), ?_⟩
      change -EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ) ∈ frontier (ball 0 1) ∧
        (-EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)) 0 < -(1 / 2)
      rw [hfront, mem_sphere_zero_iff_norm, norm_neg, PiLp.norm_single]; simp; norm_num
    · let idx : Fin (n + 1) := ⟨1, by omega⟩
      refine ⟨EuclideanSpace.single idx (1 : ℝ), ?_⟩
      change EuclideanSpace.single idx (1 : ℝ) ∈ frontier (ball 0 1) ∧ _ ∧ _
      rw [hfront, mem_sphere_zero_iff_norm, PiLp.norm_single]
      have h0 : (EuclideanSpace.single idx (1 : ℝ)) 0 = 0 := by simp [idx]
      rw [h0]; simp
    · refine ⟨EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ), ?_⟩
      change EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ) ∈ frontier (ball 0 1) ∧
        (1 / 2 : ℝ) < (EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)) 0
      rw [hfront, mem_sphere_zero_iff_norm, PiLp.norm_single]; simp; norm_num
  refine ⟨hne, finrank_panelSpace_eq _ hne, (le_panelDist_iff _ (hne 0) (hne 2)).mpr ?_⟩
  intro x hx y hy
  have hcoord : ‖(x - y) 0‖ ≤ ‖x - y‖ := PiLp.norm_apply_le (x - y) 0
  rw [PiLp.sub_apply, Real.norm_eq_abs] at hcoord
  linarith [hx.2, hy.2, le_abs_self (x 0 - y 0)]

/-- Concrete 2D three-panel partition of the unit circle `frontier (ball 0 1) ⊂ ℝ²`. -/
def unitCircleThreePanelPartition :
    BoundaryPanelPartition 2 3 (frontier (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)) :=
  sphereThreePanelPartitionAux 1

/-- Concrete 3D three-panel partition of the unit sphere `frontier (ball 0 1) ⊂ ℝ³`. -/
def unitSphereThreePanelPartition :
    BoundaryPanelPartition 3 3 (frontier (ball (0 : EuclideanSpace ℝ (Fin 3)) 1)) :=
  sphereThreePanelPartitionAux 2

/-- Non-vacuity and separation witness for `unitCircleThreePanelPartition`. -/
theorem unitCircleThreePanelPartition_nonempty_and_sep :
    (∀ i : Fin 3, (unitCircleThreePanelPartition.panel i).Nonempty) ∧
    Module.finrank ℝ (panelSpace unitCircleThreePanelPartition) = 3 ∧
    (1 : ℝ) ≤ panelDist unitCircleThreePanelPartition 0 2 :=
  sphereThreePanelPartitionAux_nonempty_and_sep le_rfl

/-- Non-vacuity and separation witness for `unitSphereThreePanelPartition`. -/
theorem unitSphereThreePanelPartition_nonempty_and_sep :
    (∀ i : Fin 3, (unitSphereThreePanelPartition.panel i).Nonempty) ∧
    Module.finrank ℝ (panelSpace unitSphereThreePanelPartition) = 3 ∧
    (1 : ℝ) ≤ panelDist unitSphereThreePanelPartition 0 2 :=
  sphereThreePanelPartitionAux_nonempty_and_sep (by norm_num)

private lemma unitCircleThreePanelPartition_measure_pos_zero_and_two :
    0 < μHE[1].real (unitCircleThreePanelPartition.panel 0) ∧
    0 < μHE[1].real (unitCircleThreePanelPartition.panel 2) := by
  let proj₁ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x 1
  have hlip : LipschitzWith 1 proj₁ := LipschitzWith.of_dist_le_mul fun x y ↦ by
    simpa [proj₁, Real.dist_eq, dist_eq_norm] using PiLp.norm_apply_le (x - y) 1
  have hfront : frontier (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) =
      sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := frontier_ball 0 one_ne_zero
  have hcap : ∀ {t : ℝ}, t ∈ Ioo (-(1 / 2 : ℝ)) (1 / 2) → (1 / 2 : ℝ) < Real.sqrt (1 - t ^ 2) ∧
      ∀ s : ℝ, s ^ 2 = 1 → (!₂[s * Real.sqrt (1 - t ^ 2), t] : EuclideanSpace ℝ (Fin 2)) ∈
        frontier (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) := fun {t} ht ↦ by
    have ht_sq : t ^ 2 < 1 / 4 := by nlinarith [ht.1, ht.2]
    have h1mt : 0 ≤ 1 - t ^ 2 := by linarith
    refine ⟨?_, fun s hs ↦ ?_⟩
    · rw [show (1 / 2 : ℝ) = Real.sqrt ((1 / 2 : ℝ) ^ 2) by rw [Real.sqrt_sq (by positivity)]]
      exact Real.sqrt_lt_sqrt (by positivity) (by linarith)
    · rw [hfront, mem_sphere_zero_iff_norm]; refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
      rw [EuclideanSpace.norm_sq_eq]; simp only [Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Real.norm_eq_abs, sq_abs, mul_pow, hs, one_mul, Real.sq_sqrt h1mt]
      ring
  have hsub0 : Ioo (-(1 / 2 : ℝ)) (1 / 2) ⊆ proj₁ '' unitCircleThreePanelPartition.panel 0 := by
    intro t ht; obtain ⟨hgt, hmem⟩ := hcap ht
    exact ⟨!₂[-1 * Real.sqrt (1 - t ^ 2), t], ⟨hmem (-1) (by norm_num), by simp; linarith⟩, rfl⟩
  have hsub2 : Ioo (-(1 / 2 : ℝ)) (1 / 2) ⊆ proj₁ '' unitCircleThreePanelPartition.panel 2 := by
    intro t ht; obtain ⟨hgt, hmem⟩ := hcap ht
    exact ⟨!₂[1 * Real.sqrt (1 - t ^ 2), t], ⟨hmem 1 (by norm_num), by simp; linarith⟩, rfl⟩
  have hvol : (1 : ℝ≥0∞) ≤ μH[1] (Ioo (-(1 / 2 : ℝ)) (1 / 2)) := by
    rw [hausdorffMeasure_real, Real.volume_Ioo]; norm_num
  have hpos : ∀ k : Fin 3,
      Ioo (-(1 / 2 : ℝ)) (1 / 2) ⊆ proj₁ '' unitCircleThreePanelPartition.panel k →
      0 < μHE[1].real (unitCircleThreePanelPartition.panel k) := fun k hk ↦ by
    have hle : (1 : ℝ≥0∞) ≤ μHE[1] (unitCircleThreePanelPartition.panel k) := by
      rw [Measure.euclideanHausdorffMeasure_one]
      exact hvol.trans ((measure_mono hk).trans (by
        simpa using hlip.hausdorffMeasure_image_le zero_le_one
          (unitCircleThreePanelPartition.panel k)))
    exact ENNReal.toReal_pos (zero_lt_one.trans_le hle).ne'
      (unitCircleThreePanelPartition.measure_panel_lt_top k).ne
  exact ⟨hpos 0 hsub0, hpos 2 hsub2⟩

/-- Concrete unconditional counterexample on `unitCircleThreePanelPartition` panels `0` and `2`
at `r_ij = 1`: `‖exp s * (V_G(s))_{0, 2}‖` is unbounded on `{s : ℂ | 0 < s.re}`. -/
theorem not_exists_bound_exp_mul_galerkinMatrix2D_unitCircle :
    ¬ ∃ C : ℝ, ∀ s : ℂ, 0 < s.re →
      ‖Complex.exp (s * (1 : ℂ)) *
        galerkinMatrix2D unitCircleThreePanelPartition s 0 2‖ ≤ C := by
  obtain ⟨hne, _, hdist⟩ := unitCircleThreePanelPartition_nonempty_and_sep
  obtain ⟨hpos0, hpos2⟩ := unitCircleThreePanelPartition_measure_pos_zero_and_two
  have hsep := (le_panelDist_iff unitCircleThreePanelPartition (hne 0) (hne 2)).mp hdist
  have hfront : frontier (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) =
      sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := frontier_ball 0 one_ne_zero
  have hbdd : ∃ R > 0, ∀ x ∈ unitCircleThreePanelPartition.panel 2,
      ∀ y ∈ unitCircleThreePanelPartition.panel 0, ‖x - y‖ ≤ R := by
    refine ⟨2, zero_lt_two, fun x hx y hy ↦ ?_⟩
    have hx1 : ‖x‖ = 1 :=
      mem_sphere_zero_iff_norm.mp (hfront ▸ unitCircleThreePanelPartition.panel_subset 2 hx)
    have hy1 : ‖y‖ = 1 :=
      mem_sphere_zero_iff_norm.mp (hfront ▸ unitCircleThreePanelPartition.panel_subset 0 hy)
    exact (norm_sub_le x y).trans_eq (by rw [hx1, hy1]; norm_num)
  simpa using not_exists_bound_exp_mul_galerkinMatrix2D_re_pos
    unitCircleThreePanelPartition hpos0 hpos2 zero_lt_one hsep hbdd

/-! ### Subsection 4.2: Method of Fundamental Solutions (MFS) -/

/-- Method of Fundamental Solutions (MFS) point configuration in `ℝ^d` consisting of `M` boundary
collocation points `x_i` and `K` auxiliary source points `y_j` strictly disjoint from the
collocation set (`x_i ≠ y_j`). -/
structure MFSConfig (d M K : ℕ) where
  /-- Boundary collocation points `x_1, …, x_M ∈ ℝ^d`. -/
  colloc : Fin M → EuclideanSpace ℝ (Fin d)
  /-- Auxiliary source points `y_1, …, y_K ∈ ℝ^d` placed away from the collocation points. -/
  source : Fin K → EuclideanSpace ℝ (Fin d)
  /-- Singularity-free separation between collocation and source points. -/
  colloc_ne_source : ∀ i j, colloc i ≠ source j

/-- Pairwise collocation-to-source Euclidean distance `r_{i j} = ‖x_i - y_j‖`. -/
def mfsDist {d M K : ℕ} (cfg : MFSConfig d M K) (i : Fin M) (j : Fin K) : ℝ :=
  ‖cfg.colloc i - cfg.source j‖

/-- Definitional unfolding of `mfsDist`. -/
theorem mfsDist_def {d M K : ℕ} (cfg : MFSConfig d M K) (i : Fin M) (j : Fin K) :
    mfsDist cfg i j = ‖cfg.colloc i - cfg.source j‖ := by rfl

/-- Strict positivity `0 < r_{i j}` for every collocation-source pair `(i, j)`. -/
theorem mfsDist_pos {d M K : ℕ} (cfg : MFSConfig d M K) (i : Fin M) (j : Fin K) :
    0 < mfsDist cfg i j := norm_sub_pos_iff.mpr (cfg.colloc_ne_source i j)

/-- Two-dimensional Laplace-domain MFS trial potential `U_K(s, x) = ∑ j, Φ_j K(s, ‖x - y_j‖)`. -/
def mfsPotential2D {M K : ℕ} (cfg : MFSConfig 2 M K) (s : ℂ) (Φ : Fin K → ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  ∑ j : Fin K, Φ j * laplaceWaveKernel2D s ‖x - cfg.source j‖

/-- Definitional unfolding of `mfsPotential2D`. -/
theorem mfsPotential2D_def {M K : ℕ} (cfg : MFSConfig 2 M K) (s : ℂ) (Φ : Fin K → ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    mfsPotential2D cfg s Φ x = ∑ j : Fin K, Φ j * laplaceWaveKernel2D s ‖x - cfg.source j‖ := by rfl

/-- Three-dimensional Laplace-domain MFS trial potential `U_K(s, x) = ∑ j, Φ_j K(s, ‖x - y_j‖)`. -/
def mfsPotential3D {M K : ℕ} (cfg : MFSConfig 3 M K) (s : ℂ) (Φ : Fin K → ℂ)
    (x : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  ∑ j : Fin K, Φ j * laplaceWaveKernel3D s ‖x - cfg.source j‖

/-- Definitional unfolding of `mfsPotential3D`. -/
theorem mfsPotential3D_def {M K : ℕ} (cfg : MFSConfig 3 M K) (s : ℂ) (Φ : Fin K → ℂ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    mfsPotential3D cfg s Φ x = ∑ j : Fin K, Φ j * laplaceWaveKernel3D s ‖x - cfg.source j‖ := by rfl

/-- Rectangular 2D MFS system matrix `V_{\mathrm{MFS}}(s) ∈ ℂ^{M × K}`. -/
def mfsMatrix2D {M K : ℕ} (cfg : MFSConfig 2 M K) (s : ℂ) : Matrix (Fin M) (Fin K) ℂ :=
  Matrix.of fun i j ↦ laplaceWaveKernel2D s (mfsDist cfg i j)

@[simp, grind =]
theorem mfsMatrix2D_apply {M K : ℕ} (cfg : MFSConfig 2 M K) (s : ℂ) (i : Fin M) (j : Fin K) :
    mfsMatrix2D cfg s i j = laplaceWaveKernel2D s (mfsDist cfg i j) := by rfl

/-- Rectangular 3D MFS system matrix `V_{\mathrm{MFS}}(s) ∈ ℂ^{M × K}`. -/
def mfsMatrix3D {M K : ℕ} (cfg : MFSConfig 3 M K) (s : ℂ) : Matrix (Fin M) (Fin K) ℂ :=
  Matrix.of fun i j ↦ laplaceWaveKernel3D s (mfsDist cfg i j)

@[simp, grind =]
theorem mfsMatrix3D_apply {M K : ℕ} (cfg : MFSConfig 3 M K) (s : ℂ) (i : Fin M) (j : Fin K) :
    mfsMatrix3D cfg s i j = laplaceWaveKernel3D s (mfsDist cfg i j) := by rfl

/-- Evaluating `mfsPotential2D` at `cfg.colloc i` agrees with `(V_{\mathrm{MFS}}(s) Φ)_i`. -/
theorem mfsPotential2D_colloc_eq_mulVec {M K : ℕ} (cfg : MFSConfig 2 M K) (s : ℂ) (Φ : Fin K → ℂ)
    (i : Fin M) : mfsPotential2D cfg s Φ (cfg.colloc i) = (mfsMatrix2D cfg s *ᵥ Φ) i := by
  simp [mfsPotential2D_def, Matrix.mulVec, dotProduct, mfsDist_def, mul_comm]

/-- Evaluating `mfsPotential3D` at `cfg.colloc i` agrees with `(V_{\mathrm{MFS}}(s) Φ)_i`. -/
theorem mfsPotential3D_colloc_eq_mulVec {M K : ℕ} (cfg : MFSConfig 3 M K) (s : ℂ) (Φ : Fin K → ℂ)
    (i : Fin M) : mfsPotential3D cfg s Φ (cfg.colloc i) = (mfsMatrix3D cfg s *ᵥ Φ) i := by
  simp [mfsPotential3D_def, Matrix.mulVec, dotProduct, mfsDist_def, mul_comm]

/-- Exact 2D MFS collocation boundary system `∑ j, Φ_j K(s, ‖x_i - y_j‖) = G(s, x_i)`. -/
def SolvesMFSCollocation2D {M K : ℕ} (cfg : MFSConfig 2 M K) (s : ℂ)
    (G : ℂ → EuclideanSpace ℝ (Fin 2) → ℂ) (Φ : Fin K → ℂ) : Prop :=
  ∀ i : Fin M, mfsPotential2D cfg s Φ (cfg.colloc i) = G s (cfg.colloc i)

/-- Exact 3D MFS collocation boundary system `∑ j, Φ_j K(s, ‖x_i - y_j‖) = G(s, x_i)`. -/
def SolvesMFSCollocation3D {M K : ℕ} (cfg : MFSConfig 3 M K) (s : ℂ)
    (G : ℂ → EuclideanSpace ℝ (Fin 3) → ℂ) (Φ : Fin K → ℂ) : Prop :=
  ∀ i : Fin M, mfsPotential3D cfg s Φ (cfg.colloc i) = G s (cfg.colloc i)

/-- Euclidean least-squares MFS boundary formulation in 2D via `Matrix.IsLeastSquaresSol`. -/
def IsMFSLeastSquaresSol2D {M K : ℕ} (cfg : MFSConfig 2 M K) (s : ℂ)
    (G : ℂ → EuclideanSpace ℝ (Fin 2) → ℂ) (Φ : EuclideanSpace ℂ (Fin K)) : Prop :=
  (mfsMatrix2D cfg s).IsLeastSquaresSol (WithLp.toLp 2 fun i ↦ G s (cfg.colloc i)) Φ

/-- Euclidean least-squares MFS boundary formulation in 3D via `Matrix.IsLeastSquaresSol`. -/
def IsMFSLeastSquaresSol3D {M K : ℕ} (cfg : MFSConfig 3 M K) (s : ℂ)
    (G : ℂ → EuclideanSpace ℝ (Fin 3) → ℂ) (Φ : EuclideanSpace ℂ (Fin K)) : Prop :=
  (mfsMatrix3D cfg s).IsLeastSquaresSol (WithLp.toLp 2 fun i ↦ G s (cfg.colloc i)) Φ

/-- Every exact 2D MFS collocation solution is a Euclidean least-squares solution. -/
theorem isMFSLeastSquaresSol2D_of_collocation {M K : ℕ} (cfg : MFSConfig 2 M K) (s : ℂ)
    (G : ℂ → EuclideanSpace ℝ (Fin 2) → ℂ) {Φ : EuclideanSpace ℂ (Fin K)}
    (hcol : SolvesMFSCollocation2D cfg s G Φ.ofLp) : IsMFSLeastSquaresSol2D cfg s G Φ :=
  Matrix.isLeastSquaresSol_of_toEuclideanLin_eq (by
    ext i; simpa [Matrix.toLpLin_apply, mfsPotential2D_colloc_eq_mulVec] using hcol i)

/-- Every exact 3D MFS collocation solution is a Euclidean least-squares solution. -/
theorem isMFSLeastSquaresSol3D_of_collocation {M K : ℕ} (cfg : MFSConfig 3 M K) (s : ℂ)
    (G : ℂ → EuclideanSpace ℝ (Fin 3) → ℂ) {Φ : EuclideanSpace ℂ (Fin K)}
    (hcol : SolvesMFSCollocation3D cfg s G Φ.ofLp) : IsMFSLeastSquaresSol3D cfg s G Φ :=
  Matrix.isLeastSquaresSol_of_toEuclideanLin_eq (by
    ext i; simpa [Matrix.toLpLin_apply, mfsPotential3D_colloc_eq_mulVec] using hcol i)

/-- Existence of a 2D MFS least-squares solution for any collocation data `G` via `Matrix.pinv`. -/
theorem exists_isMFSLeastSquaresSol2D {M K : ℕ} (cfg : MFSConfig 2 M K) (s : ℂ)
    (G : ℂ → EuclideanSpace ℝ (Fin 2) → ℂ) :
    ∃ Φ : EuclideanSpace ℂ (Fin K), IsMFSLeastSquaresSol2D cfg s G Φ :=
  ⟨(mfsMatrix2D cfg s).pinv.toEuclideanLin (WithLp.toLp 2 fun i ↦ G s (cfg.colloc i)),
    Matrix.isLeastSquaresSol_pinv _ _⟩

/-- Existence of a 3D MFS least-squares solution for any collocation data `G` via `Matrix.pinv`. -/
theorem exists_isMFSLeastSquaresSol3D {M K : ℕ} (cfg : MFSConfig 3 M K) (s : ℂ)
    (G : ℂ → EuclideanSpace ℝ (Fin 3) → ℂ) :
    ∃ Φ : EuclideanSpace ℂ (Fin K), IsMFSLeastSquaresSol3D cfg s G Φ :=
  ⟨(mfsMatrix3D cfg s).pinv.toEuclideanLin (WithLp.toLp 2 fun i ↦ G s (cfg.colloc i)),
    Matrix.isLeastSquaresSol_pinv _ _⟩

/-- **Exact 3D MFS Exponential Entry Identity**: for every `s ∈ ℂ`, `i : Fin M`, and `j : Fin K`,
`‖exp (s r_{i j}) * (V_{\mathrm{MFS}}(s))_{i j}‖ = (4 π r_{i j})⁻¹ > 0`. -/
@[grind =]
theorem norm_exp_mul_mfsMatrix3D_apply {M K : ℕ} (cfg : MFSConfig 3 M K) (s : ℂ)
    (i : Fin M) (j : Fin K) :
    ‖Complex.exp (s * (mfsDist cfg i j : ℂ)) * mfsMatrix3D cfg s i j‖ =
      (4 * Real.pi * mfsDist cfg i j)⁻¹ :=
  norm_exp_mul_laplaceWaveKernel3D s (mfsDist_pos cfg i j)

/-- **2D MFS Exponential Entry Bound**: for `0 < σ`, `i : Fin M`, `j : Fin K`, and `s ∈ ℂ` with
`σ ≤ s.re`,
`‖exp (s r_{i j}) * (V_{\mathrm{MFS}}(s))_{i j}‖ ≤ laplaceKernelExpBound2D σ r_{i j}`. -/
theorem norm_exp_mul_mfsMatrix2D_apply_le {M K : ℕ} (cfg : MFSConfig 2 M K) {σ : ℝ} (hσ : 0 < σ)
    {s : ℂ} (hs : σ ≤ s.re) (i : Fin M) (j : Fin K) :
    ‖Complex.exp (s * (mfsDist cfg i j : ℂ)) * mfsMatrix2D cfg s i j‖ ≤
      laplaceKernelExpBound2D σ (mfsDist cfg i j) :=
  norm_exp_mul_laplaceWaveKernel2D_le hσ (mfsDist_pos cfg i j) hs

/-- MFS collocation right-hand side vector `(g(t))_i = g(t, x_i)`. -/
def mfsRHS {d M K : ℕ} (cfg : MFSConfig d M K) (g : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℝ) (i : Fin M) : ℝ := g t (cfg.colloc i)

@[simp, grind =]
theorem mfsRHS_apply {d M K : ℕ} (cfg : MFSConfig d M K)
    (g : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ) (i : Fin M) :
    mfsRHS cfg g t i = g t (cfg.colloc i) := by rfl

/-- Time-domain 2D MFS semi-discrete operator
`(V_{\mathrm{MFS}}(∂_t) φ(t))_i = ∑ j, ∫ τ in (0, t), k(t - τ, r_{i j}) φ_j(τ) dτ`. -/
def mfsTimeOp2D {M K : ℕ} (cfg : MFSConfig 2 M K) (φ : ℝ → Fin K → ℝ) (t : ℝ) (i : Fin M) : ℝ :=
  ∑ j : Fin K, ∫ τ in Ioo 0 t, waveFundKernel2D (t - τ) (mfsDist cfg i j) * φ τ j

/-- Time-domain 3D MFS semi-discrete operator
`(V_{\mathrm{MFS}}(∂_t) φ(t))_i = ∑ j, φ_j(t - r_{i j}) / (4 π r_{i j})`. -/
def mfsTimeOp3D {M K : ℕ} (cfg : MFSConfig 3 M K) (φ : ℝ → Fin K → ℝ) (t : ℝ) (i : Fin M) : ℝ :=
  ∑ j : Fin K, φ (t - mfsDist cfg i j) j / (4 * Real.pi * mfsDist cfg i j)

/-- Semi-discrete 2D MFS system `V_{\mathrm{MFS}}(∂_t) φ(t) = g(t)` on `[0, T]`. -/
def SolvesMFSSemiDiscrete2D {M K : ℕ} (cfg : MFSConfig 2 M K) (T : ℝ)
    (φ : ℝ → Fin K → ℝ) (g : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  ∀ t ∈ Icc 0 T, mfsTimeOp2D cfg φ t = mfsRHS cfg g t

/-- Semi-discrete 3D MFS system `V_{\mathrm{MFS}}(∂_t) φ(t) = g(t)` on `[0, T]`. -/
def SolvesMFSSemiDiscrete3D {M K : ℕ} (cfg : MFSConfig 3 M K) (T : ℝ)
    (φ : ℝ → Fin K → ℝ) (g : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ) : Prop :=
  ∀ t ∈ Icc 0 T, mfsTimeOp3D cfg φ t = mfsRHS cfg g t

/-- Exact Laplace-transform intertwining for `mfsTimeOp3D`: if `φ` vanishes for `τ ≤ 0` and each
component `τ ↦ exp (-s τ) * φ τ j` is integrable on `(0, ∞)`, then the Laplace transform of
`t ↦ (mfsTimeOp3D cfg φ t i : ℂ)` equals `(mfsMatrix3D cfg s *ᵥ Φ(s))_i`. -/
theorem laplace_mfsTimeOp3D_eq_mulVec {M K : ℕ} (cfg : MFSConfig 3 M K) (s : ℂ)
    {φ : ℝ → Fin K → ℝ} (hcausal : ∀ τ ≤ 0, ∀ j, φ τ j = 0)
    (hint : ∀ j : Fin K,
      IntegrableOn (fun τ : ℝ ↦ Complex.exp (-s * (τ : ℂ)) * (φ τ j : ℂ)) (Ioi 0)) (i : Fin M) :
    (∫ t in Ioi (0 : ℝ), Complex.exp (-s * (t : ℂ)) * (mfsTimeOp3D cfg φ t i : ℂ)) =
      (mfsMatrix3D cfg s *ᵥ fun j ↦
        ∫ τ in Ioi (0 : ℝ), Complex.exp (-s * (τ : ℂ)) * (φ τ j : ℂ)) i := by
  have hint_shift : ∀ j : Fin K, IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) *
      ((φ (t - mfsDist cfg i j) j : ℂ) / (4 * Real.pi * (mfsDist cfg i j : ℂ)))) (Ioi 0) := by
    intro j
    let r := mfsDist cfg i j
    have hr : 0 < r := mfsDist_pos cfg i j
    have hmap : Measure.map (fun τ : ℝ ↦ τ + r) volume = volume := map_add_right_eq_self volume r
    have hemb := (Homeomorph.addRight r).measurableEmbedding
    have himg : (fun τ : ℝ ↦ τ + r) ⁻¹' Ioi r = Ioi 0 := by ext τ; simp
    have h1 : IntegrableOn
        (fun τ : ℝ ↦ laplaceWaveKernel3D s r * (Complex.exp (-s * (τ : ℂ)) * (φ τ j : ℂ)))
        ((fun τ : ℝ ↦ τ + r) ⁻¹' Ioi r) := by
      rw [himg]; exact (hint j).const_mul (laplaceWaveKernel3D s r)
    have hshift : IntegrableOn (fun t : ℝ ↦ laplaceWaveKernel3D s r *
        (Complex.exp (-s * ((t - r : ℝ) : ℂ)) * (φ (t - r) j : ℂ))) (Ioi r) := by
      rw [← hmap]
      exact (hemb.integrableOn_map_iff (f := fun t : ℝ ↦ laplaceWaveKernel3D s r *
        (Complex.exp (-s * ((t - r : ℝ) : ℂ)) * (φ (t - r) j : ℂ)))).mpr
        (by simpa [Function.comp_def, add_sub_cancel_right] using h1)
    have hIoi_r : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) *
        ((φ (t - r) j : ℂ) / (4 * Real.pi * (r : ℂ)))) (Ioi r) :=
      IntegrableOn.congr_fun hshift (fun t _ ↦ by
        rw [laplaceWaveKernel3D_def, show -s * (t : ℂ) = (-s * (r : ℂ)) +
          (-s * ((t - r : ℝ) : ℂ)) by push_cast; ring, Complex.exp_add]; ring) measurableSet_Ioi
    have hIoc : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) *
        ((φ (t - r) j : ℂ) / (4 * Real.pi * (r : ℂ)))) (Ioc 0 r) :=
      (integrableOn_zero (s := Ioc 0 r)).congr_fun (fun t ht ↦ by
        dsimp only; rw [hcausal (t - r) (by linarith [ht.2]) j, Complex.ofReal_zero, zero_div,
          mul_zero]) measurableSet_Ioc
    rw [← Ioc_union_Ioi_eq_Ioi hr.le]; exact hIoc.union hIoi_r
  have hsum_eq : ∀ t : ℝ, Complex.exp (-s * (t : ℂ)) * (mfsTimeOp3D cfg φ t i : ℂ) =
      ∑ j : Fin K, Complex.exp (-s * (t : ℂ)) *
        ((φ (t - mfsDist cfg i j) j : ℂ) / (4 * Real.pi * (mfsDist cfg i j : ℂ))) := fun t ↦ by
    unfold mfsTimeOp3D; push_cast; rw [Finset.mul_sum]
  simp_rw [hsum_eq]; rw [integral_finsetSum Finset.univ fun j _ ↦ hint_shift j]
  simp only [Matrix.mulVec, dotProduct, mfsMatrix3D_apply]
  exact Finset.sum_congr rfl fun j _ ↦
    laplace_retardedShift3D s (mfsDist_pos cfg i j) (g := fun τ ↦ (φ τ j : ℂ)) fun τ hτ ↦ by
      rw [hcausal τ hτ j, Complex.ofReal_zero]

private lemma norm_ringPoint2D (r θ : ℝ) :
    ‖(!₂[r * Real.cos θ, r * Real.sin θ] : EuclideanSpace ℝ (Fin 2))‖ = |r| := by
  refine (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg r)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, sq_abs]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
  linear_combination r ^ 2 * Real.cos_sq_add_sin_sq θ

private lemma norm_ringPoint3D (r θ : ℝ) :
    ‖(!₂[r * Real.cos θ, r * Real.sin θ, 0] : EuclideanSpace ℝ (Fin 3))‖ = |r| := by
  refine (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg r)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, sq_abs]
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs,
    sq_abs]
  simpa using (by linear_combination r ^ 2 * Real.cos_sq_add_sin_sq θ :
    (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 + 0 ^ 2 = r ^ 2)

/-- Concrete 2D circular MFS configuration for `ball 0 1 ⊂ ℝ²` with `M` collocation points on
`sphere 0 1` and `K` source points at radius `|R| ≠ 1`. -/
def diskMFSConfig (M K : ℕ) (R : ℝ) (hR : |R| ≠ 1) : MFSConfig 2 M K where
  colloc i := !₂[1 * Real.cos (2 * Real.pi * (i : ℝ) / (M : ℝ)),
    1 * Real.sin (2 * Real.pi * (i : ℝ) / (M : ℝ))]
  source j := !₂[R * Real.cos (2 * Real.pi * (j : ℝ) / (K : ℝ)),
    R * Real.sin (2 * Real.pi * (j : ℝ) / (K : ℝ))]
  colloc_ne_source i j heq := by
    have hc := norm_ringPoint2D 1 (2 * Real.pi * (i : ℝ) / (M : ℝ))
    have hs := norm_ringPoint2D R (2 * Real.pi * (j : ℝ) / (K : ℝ))
    rw [heq, hs, abs_one] at hc; exact hR hc

/-- Collocation boundary placement, interior source placement (`|R| < 1`), and uniform radial
separation `|(1 - |R|)| ≤ mfsDist (diskMFSConfig M K R hR) i j`. -/
theorem diskMFSConfig_mem_and_dist_ge (M K : ℕ) (R : ℝ) (hR : |R| ≠ 1) (i : Fin M) (j : Fin K) :
    (diskMFSConfig M K R hR).colloc i ∈ frontier (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) ∧
    (|R| < 1 → (diskMFSConfig M K R hR).source j ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1) ∧
    |(1 - |R|)| ≤ mfsDist (diskMFSConfig M K R hR) i j := by
  have hc : ‖(diskMFSConfig M K R hR).colloc i‖ = 1 := by
    simpa [diskMFSConfig] using norm_ringPoint2D 1 (2 * Real.pi * (i : ℝ) / (M : ℝ))
  have hs : ‖(diskMFSConfig M K R hR).source j‖ = |R| :=
    norm_ringPoint2D R (2 * Real.pi * (j : ℝ) / (K : ℝ))
  refine ⟨by rw [frontier_ball 0 one_ne_zero, mem_sphere_zero_iff_norm]; exact hc,
    fun hlt ↦ by rw [mem_ball_zero_iff, hs]; exact hlt,
    by rw [mfsDist_def, ← hc, ← hs]; exact abs_norm_sub_norm_le _ _⟩

/-- Concrete 3D equatorial-ring MFS configuration for `ball 0 1 ⊂ ℝ³` at source radius `|R| ≠ 1`. -/
def sphereMFSConfig (M K : ℕ) (R : ℝ) (hR : |R| ≠ 1) : MFSConfig 3 M K where
  colloc i := !₂[1 * Real.cos (2 * Real.pi * (i : ℝ) / (M : ℝ)),
    1 * Real.sin (2 * Real.pi * (i : ℝ) / (M : ℝ)), 0]
  source j := !₂[R * Real.cos (2 * Real.pi * (j : ℝ) / (K : ℝ)),
    R * Real.sin (2 * Real.pi * (j : ℝ) / (K : ℝ)), 0]
  colloc_ne_source i j heq := by
    have hc := norm_ringPoint3D 1 (2 * Real.pi * (i : ℝ) / (M : ℝ))
    have hs := norm_ringPoint3D R (2 * Real.pi * (j : ℝ) / (K : ℝ))
    rw [heq, hs, abs_one] at hc; exact hR hc

/-- Collocation boundary placement, interior source placement (`|R| < 1`), and uniform radial
separation `|(1 - |R|)| ≤ mfsDist (sphereMFSConfig M K R hR) i j`. -/
theorem sphereMFSConfig_mem_and_dist_ge (M K : ℕ) (R : ℝ) (hR : |R| ≠ 1) (i : Fin M) (j : Fin K) :
    (sphereMFSConfig M K R hR).colloc i ∈ frontier (ball (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
    (|R| < 1 → (sphereMFSConfig M K R hR).source j ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
    |(1 - |R|)| ≤ mfsDist (sphereMFSConfig M K R hR) i j := by
  have hc : ‖(sphereMFSConfig M K R hR).colloc i‖ = 1 := by
    simpa [sphereMFSConfig] using norm_ringPoint3D 1 (2 * Real.pi * (i : ℝ) / (M : ℝ))
  have hs : ‖(sphereMFSConfig M K R hR).source j‖ = |R| :=
    norm_ringPoint3D R (2 * Real.pi * (j : ℝ) / (K : ℝ))
  refine ⟨by rw [frontier_ball 0 one_ne_zero, mem_sphere_zero_iff_norm]; exact hc,
    fun hlt ↦ by rw [mem_ball_zero_iff, hs]; exact hlt,
    by rw [mfsDist_def, ← hc, ← hs]; exact abs_norm_sub_norm_le _ _⟩

end Papers.arxiv_2203_00996

end
