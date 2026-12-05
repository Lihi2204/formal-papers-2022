module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xue-Cheng Tai, Ragnar Winther, Xiaodi
   Zhang, Weiying Zheng, "A Uniform Preconditioner for a Newton Algorithm for Total Variation
   Minimization and Minimum-Surface Problems", arXiv:2208.01390,
   https://arxiv.org/abs/2208.01390, DOI: https://doi.org/10.1137/22m1512776. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.PolynomialInverse
public import PaperLib.NumericalAnalysis.FiniteElement.SimplexLattice
public import Papers.arxiv_2208_01390.PrimalDual
public import TauCeti.Analysis.Sobolev.W1p.LevelSet
import Mathlib.Analysis.Convex.Topology
import Mathlib.LinearAlgebra.AffineSpace.Simplex.Centroid
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Simplex Meshes, $P_0$/$P_1$ Finite Element Spaces, and Inverse Estimates

This module formalizes the simplex mesh geometry, the piecewise constant and continuous piecewise
affine finite element spaces $\mathbf{V}_h, U_h, \mathbf{W}_h$, the discrete gradient inclusion
$\nabla U_h \subseteq \mathbf{V}_h$, and the $L^\infty$--$L^2$ inverse inequality (Remark 3.1) from
Section 3 of Xue-Cheng Tai, Ragnar Winther, Xiaodi Zhang, and Weiying Zheng,
*A Uniform Preconditioner for a Newton Algorithm for Total-Variation Minimization and
Minimum-surface Problems* (`arXiv:2208.01390v1`).

## Main declarations

* `Papers.arxiv_2208_01390.simplexDiam`, `Papers.arxiv_2208_01390.meshSize`,
  `Papers.arxiv_2208_01390.IsConformingSimplexMesh`,
  `Papers.arxiv_2208_01390.IsShapeRegularSimplexMesh`, and
  `Papers.arxiv_2208_01390.IsQuasiUniformSimplexMesh`: conforming, shape-regular, and
  quasi-uniform $d$-simplex meshes $\mathcal{T}_h$ of an open domain $\Omega \subset \mathbb{R}^d$.
* `Papers.arxiv_2208_01390.piecewiseConstVecSubspace`,
  `Papers.arxiv_2208_01390.multiplierFESubspace`, and
  `Papers.arxiv_2208_01390.lagrangeP1Subspace`: the piecewise constant vector finite element
  spaces $\mathbf{V}_h, \mathbf{W}_h \subset \mathbf{L}^2(\Omega)$ ($\mathbf{P}_0(T)$ on each
  $T \in \mathcal{T}_h$) and the continuous piecewise affine space $U_h \subset H^1(\Omega)$
  ($P_1(T)$ on each $T \in \mathcal{T}_h$), with `finiteDimensional_piecewiseConstVecSubspace`,
  `finiteDimensional_lagrangeP1Subspace`, and `gradient_mem_piecewiseConstVecSubspace`
  ($\nabla U_h \subseteq \mathbf{V}_h$).
* `Papers.arxiv_2208_01390.meshInverseConst`,
  `Papers.arxiv_2208_01390.ae_norm_le_meshInverseConst_mul_norm`,
  `Papers.arxiv_2208_01390.memLp_top_of_mem_piecewiseConstVecSubspace`,
  `Papers.arxiv_2208_01390.meshInverseConst_le_of_shapeRegular_quasiUniform`, and
  `Papers.arxiv_2208_01390.newtonMatrix_uniform_elliptic_of_mem_piecewiseConstVecSubspace`:
  Remark 3.1 inverse estimate $\|\mathbf{p}_h\|_\infty \le C_h \|\mathbf{p}_h\|_{L^2}$ and
  resulting uniform ellipticity of $H(\mathbf{r})$ for $\mathbf{r} \in \mathbf{V}_h$.

## Source correspondence

* Section 3 (`\label{sec:fem}`, `ROF20211230.tex`):
  * Simplex mesh $\mathcal{T}_h$ and spaces $\mathbf{V}_h, U_h, \mathbf{W}_h$ (lines 291--302):
    `IsConformingSimplexMesh`, `IsShapeRegularSimplexMesh`, `IsQuasiUniformSimplexMesh`,
    `piecewiseConstVecSubspace`, `lagrangeP1Subspace`, `multiplierFESubspace`.
  * Remark 3.1 `\eqref{eq:inverse}` (lines 397--406): `meshInverseConst`,
    `ae_norm_le_meshInverseConst_mul_norm`, `memLp_top_of_mem_piecewiseConstVecSubspace`,
    `meshInverseConst_le_of_shapeRegular_quasiUniform`,
    `newtonMatrix_uniform_elliptic_of_mem_piecewiseConstVecSubspace`.
* Section 4 (`\label{sec:wellposed}`, line 457): `gradient_mem_piecewiseConstVecSubspace`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2208_01390

open MeasureTheory TopologicalSpace Set
open scoped ENNReal InnerProductSpace RealInnerProductSpace

/-! ### Simplex meshes and Lebesgue partition geometry -/

section SimplexMesh

/-- Diameter $h_T = \mathrm{diam}(T)$ of a $d$-simplex $T$ in $\mathbb{R}^d$. -/
noncomputable def simplexDiam {d : ℕ}
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) : ℝ :=
  Metric.diam T.closedInterior

/-- Definitional formula for `simplexDiam`. -/
theorem simplexDiam_def {d : ℕ}
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    simplexDiam T = Metric.diam T.closedInterior :=
  by rfl

/-- Nonnegativity of the diameter of a $d$-simplex. -/
theorem simplexDiam_nonneg {d : ℕ}
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) : 0 ≤ simplexDiam T :=
  Metric.diam_nonneg

/-- Mesh size $h = \max_{T \in \mathcal{T}_h} h_T$ of a finite simplex mesh $\mathcal{T}_h$. -/
noncomputable def meshSize {d : ℕ}
    (mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)) : ℝ :=
  if h : mesh.Nonempty then mesh.sup' h simplexDiam else 0

/-- Definitional formula for `meshSize`. -/
theorem meshSize_def {d : ℕ}
    (mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)) :
    meshSize mesh = if h : mesh.Nonempty then mesh.sup' h simplexDiam else 0 :=
  by rfl

/-- Every element diameter is bounded above by `meshSize mesh`. -/
theorem le_meshSize {d : ℕ}
    {mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)}
    {T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d} (hT : T ∈ mesh) :
    simplexDiam T ≤ meshSize mesh := by
  have hne : mesh.Nonempty := ⟨T, hT⟩
  simp only [meshSize_def, hne, ↓reduceDIte]
  exact Finset.le_sup' simplexDiam hT

/-- Nonnegativity of `meshSize mesh`. -/
theorem meshSize_nonneg {d : ℕ}
    (mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)) :
    0 ≤ meshSize mesh := by
  by_cases hne : mesh.Nonempty
  · obtain ⟨T, hT⟩ := hne
    exact (simplexDiam_nonneg T).trans (le_meshSize hT)
  · simp [meshSize_def, hne]

@[simp]
theorem meshSize_le_iff {d : ℕ}
    {mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)} (hne : mesh.Nonempty)
    {h : ℝ} : meshSize mesh ≤ h ↔ ∀ T ∈ mesh, simplexDiam T ≤ h := by
  simp only [meshSize_def, hne, ↓reduceDIte, Finset.sup'_le_iff]

/-- A finite collection of $d$-simplices in $\mathbb{R}^d$ forms a conforming simplex mesh of an
open domain $\Omega \subset \mathbb{R}^d$ when $\mathcal{T}_h$ is nonempty, the closed simplices
cover $\Omega$ while their open interiors lie in $\Omega$, distinct simplices have disjoint
interiors, and any two closed simplices intersect in the convex hull of their shared vertices. -/
def IsConformingSimplexMesh {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)) : Prop :=
  mesh.Nonempty ∧
  (Ω : Set (EuclideanSpace ℝ (Fin d))) ⊆ ⋃ T ∈ mesh, T.closedInterior ∧
  (⋃ T ∈ mesh, T.interior) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d))) ∧
  (∀ T₁ ∈ mesh, ∀ T₂ ∈ mesh, T₁ ≠ T₂ → Disjoint T₁.interior T₂.interior) ∧
  (∀ T₁ ∈ mesh, ∀ T₂ ∈ mesh,
    T₁.closedInterior ∩ T₂.closedInterior =
      convexHull ℝ (Set.range T₁.points ∩ Set.range T₂.points))

/-- Definitional formula for `IsConformingSimplexMesh`. -/
theorem isConformingSimplexMesh_def {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)) :
    IsConformingSimplexMesh Ω mesh =
      (mesh.Nonempty ∧
      (Ω : Set (EuclideanSpace ℝ (Fin d))) ⊆ ⋃ T ∈ mesh, T.closedInterior ∧
      (⋃ T ∈ mesh, T.interior) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d))) ∧
      (∀ T₁ ∈ mesh, ∀ T₂ ∈ mesh, T₁ ≠ T₂ → Disjoint T₁.interior T₂.interior) ∧
      (∀ T₁ ∈ mesh, ∀ T₂ ∈ mesh,
        T₁.closedInterior ∩ T₂.closedInterior =
          convexHull ℝ (Set.range T₁.points ∩ Set.range T₂.points))) :=
  by rfl

/-- Shape-regularity of a simplex mesh: each simplex $T \in \mathcal{T}_h$ contains an inscribed
Euclidean ball of radius at least $\rho h_T$ for a fixed chunkiness parameter $\rho > 0$. -/
def IsShapeRegularSimplexMesh {d : ℕ} (ρ : ℝ)
    (mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)) : Prop :=
  0 < ρ ∧ ∀ T ∈ mesh, ∃ x₀ : EuclideanSpace ℝ (Fin d),
    Metric.ball x₀ (ρ * simplexDiam T) ⊆ T.closedInterior

/-- Definitional formula for `IsShapeRegularSimplexMesh`. -/
theorem isShapeRegularSimplexMesh_def {d : ℕ} (ρ : ℝ)
    (mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)) :
    IsShapeRegularSimplexMesh ρ mesh =
      (0 < ρ ∧ ∀ T ∈ mesh, ∃ x₀ : EuclideanSpace ℝ (Fin d),
        Metric.ball x₀ (ρ * simplexDiam T) ⊆ T.closedInterior) :=
  by rfl

/-- Quasi-uniformity of a simplex mesh: every simplex diameter is bounded below by $\tau h$ for
$\tau > 0$. -/
def IsQuasiUniformSimplexMesh {d : ℕ} (τ : ℝ)
    (mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)) : Prop :=
  0 < τ ∧ ∀ T ∈ mesh, τ * meshSize mesh ≤ simplexDiam T

/-- Definitional formula for `IsQuasiUniformSimplexMesh`. -/
theorem isQuasiUniformSimplexMesh_def {d : ℕ} (τ : ℝ)
    (mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)) :
    IsQuasiUniformSimplexMesh τ mesh =
      (0 < τ ∧ ∀ T ∈ mesh, τ * meshSize mesh ≤ simplexDiam T) :=
  by rfl

/-- In positive spatial dimension, the interior of any $d$-simplex in $\mathbb{R}^d$ is open. -/
theorem isOpen_simplex_interior {d : ℕ} [NeZero d]
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) : IsOpen T.interior := by
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  let e := (T.refAffineEquiv hdim).symm
  have he_cont : Continuous e := e.toAffineMap.continuous_of_finiteDimensional
  have heq : T.interior =
      {p : EuclideanSpace ℝ (Fin d) | (∀ j : Fin d, 0 < e p j) ∧ ∑ j : Fin d, e p j < 1} := by
    ext p
    let w : Fin (d + 1) → ℝ := Fin.snoc (e p) (1 - ∑ j : Fin d, e p j)
    have hw_sum : ∑ i : Fin (d + 1), w i = 1 := by
      rw [Fin.sum_univ_castSucc]
      simp [w]
    have hp_comb : Finset.univ.affineCombination ℝ T.points w = p := by
      have hp_ref : T.refAffineEquiv hdim (e p) = p :=
        (T.refAffineEquiv hdim).apply_symm_apply p
      rw [Affine.Simplex.refAffineEquiv_apply_eq_barycentric] at hp_ref
      rw [Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one _ _ _ hw_sum
        (0 : EuclideanSpace ℝ (Fin d)), Finset.weightedVSubOfPoint_apply]
      simp only [vsub_eq_sub, sub_zero, vadd_eq_add, add_zero]
      rw [Fin.sum_univ_castSucc]
      simpa [w, add_comm] using hp_ref
    nth_rw 1 [← hp_comb]
    rw [Affine.Simplex.affineCombination_mem_interior_iff hw_sum]
    simp only [Set.mem_ofPred_eq, Fin.forall_fin_succ', w, Fin.snoc_castSucc, Fin.snoc_last,
      Set.mem_Ioo]
    constructor
    · rintro ⟨h1, h2, _⟩
      exact ⟨fun j ↦ (h1 j).1, by linarith⟩
    · rintro ⟨hpos, hsum⟩
      let j₀ : Fin d := ⟨0, NeZero.pos d⟩
      have hj₀_pos : 0 < e p j₀ := hpos j₀
      have hj₀_le : e p j₀ ≤ ∑ i : Fin d, e p i :=
        Finset.single_le_sum (fun i _ ↦ (hpos i).le) (Finset.mem_univ j₀)
      refine ⟨fun j ↦ ⟨hpos j, ?_⟩, by linarith, by linarith⟩
      have hj_le : e p j ≤ ∑ i : Fin d, e p i :=
        Finset.single_le_sum (fun i _ ↦ (hpos i).le) (Finset.mem_univ j)
      linarith
  rw [heq, Set.ofPred_and]
  refine IsOpen.inter ?_ ?_
  · rw [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun j ↦
      isOpen_lt continuous_const ((continuous_apply j).comp he_cont)
  · exact isOpen_lt (by fun_prop) continuous_const

/-- In positive spatial dimension, the interior of any $d$-simplex contains its centroid and is
therefore nonempty. -/
theorem simplex_interior_nonempty {d : ℕ} [NeZero d]
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) : T.interior.Nonempty := by
  refine ⟨T.centroid, ?_⟩
  rw [Affine.Simplex.centroid_eq_affineCombination]
  have hw : ∑ i : Fin (d + 1), Finset.centroidWeights ℝ (Finset.univ : Finset (Fin (d + 1))) i =
      1 := Finset.sum_centroidWeights_eq_one_of_nonempty ℝ Finset.univ Finset.univ_nonempty
  rw [Affine.Simplex.affineCombination_mem_interior_iff hw]
  intro i
  simp only [Finset.centroidWeights_apply, Finset.card_univ, Fintype.card_fin, Nat.cast_add,
    Nat.cast_one, Set.mem_Ioo]
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  exact ⟨by positivity, inv_lt_one_of_one_lt₀ (by linarith)⟩

/-- Every $d$-simplex in $\mathbb{R}^d$ ($d \ge 1$) has strictly positive, finite Lebesgue
interior measure. -/
theorem volume_simplex_interior_pos {d : ℕ} [NeZero d]
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    0 < volume T.interior ∧ volume T.interior < ⊤ := by
  refine ⟨(isOpen_simplex_interior T).measure_pos volume (simplex_interior_nonempty T), ?_⟩
  exact (measure_mono T.interior_subset_closedInterior).trans_lt
    T.isCompact_closedInterior.measure_lt_top

/-- Strictly positive real Lebesgue volume of a $d$-simplex interior. -/
theorem volumeReal_simplex_interior_pos {d : ℕ} [NeZero d]
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    0 < volume.real T.interior := by
  obtain ⟨hpos, hfin⟩ := volume_simplex_interior_pos T
  exact ENNReal.toReal_pos hpos.ne' hfin.ne

/-- The boundary $T \setminus T^\circ$ of a $d$-simplex in $\mathbb{R}^d$ ($d \ge 1$) has
Lebesgue measure zero. -/
theorem volume_simplex_closedInterior_sdiff_interior {d : ℕ} [NeZero d]
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    volume (T.closedInterior \ T.interior) = 0 := by
  rw [T.closedInterior_sdiff_interior]
  refine measure_iUnion_null fun i ↦ ?_
  have hsub : (T.faceOpposite i).closedInterior ⊆
      (affineSpan ℝ (Set.range (T.faceOpposite i).points) : Set (EuclideanSpace ℝ (Fin d))) :=
    Affine.Simplex.closedInterior_subset_affineSpan
  have hne_top : affineSpan ℝ (Set.range (T.faceOpposite i).points) ≠ ⊤ := by
    intro htop
    have hmem : T.points i ∈ affineSpan ℝ (Set.range (T.faceOpposite i).points) := by
      rw [htop]; trivial
    exact T.points_notMem_affineSpan_faceOpposite i hmem
  exact measure_mono_null hsub (Measure.addHaar_affineSubspace volume _ hne_top)

/-- On a conforming simplex mesh, $\Omega \setminus \bigcup_{T \in \mathcal{T}_h} T^\circ$ has
Lebesgue measure zero. -/
theorem IsConformingSimplexMesh.volume_sdiff_biUnion_interior {d : ℕ} [NeZero d]
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)}
    (hmesh : IsConformingSimplexMesh Ω mesh) :
    volume ((Ω : Set (EuclideanSpace ℝ (Fin d))) \ ⋃ T ∈ mesh, T.interior) = 0 := by
  have hsub : (Ω : Set (EuclideanSpace ℝ (Fin d))) \ ⋃ T ∈ mesh, T.interior ⊆
      ⋃ T ∈ (mesh : Set (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)),
        (T.closedInterior \ T.interior) := by
    intro x hx
    rcases Set.mem_iUnion₂.mp (hmesh.2.1 hx.1) with ⟨T, hT, hxT⟩
    exact Set.mem_iUnion₂.mpr ⟨T, hT, hxT, fun hx_int ↦
      hx.2 (Set.mem_iUnion₂.mpr ⟨T, hT, hx_int⟩)⟩
  exact measure_mono_null hsub ((measure_biUnion_null_iff mesh.countable_toSet).mpr fun T _ ↦
    volume_simplex_closedInterior_sdiff_interior T)

/-- A domain triangulated by a finite conforming simplex mesh is bounded. -/
theorem IsConformingSimplexMesh.isBounded {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)}
    (hmesh : IsConformingSimplexMesh Ω mesh) :
    Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
  refine Bornology.IsBounded.subset ?_ hmesh.2.1
  exact (mesh.finite_toSet.isCompact_biUnion fun T _ ↦
    T.isCompact_closedInterior).isBounded

/-- A domain triangulated by a conforming simplex mesh in $\mathbb{R}^d$ ($d \ge 1$) has positive,
finite Lebesgue measure. -/
theorem IsConformingSimplexMesh.volume_pos_and_lt_top {d : ℕ} [NeZero d]
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)}
    (hmesh : IsConformingSimplexMesh Ω mesh) :
    0 < volume (Ω : Set (EuclideanSpace ℝ (Fin d))) ∧
      volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤ := by
  obtain ⟨T₀, hT₀⟩ := hmesh.1
  have hT₀_sub : T₀.interior ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
    (Set.subset_biUnion_of_mem hT₀).trans hmesh.2.2.1
  exact ⟨(volume_simplex_interior_pos T₀).1.trans_le (measure_mono hT₀_sub),
    hmesh.isBounded.measure_lt_top⟩

/-- Inclusion of each element interior in $\Omega$. -/
theorem IsConformingSimplexMesh.interior_subset {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)}
    (hmesh : IsConformingSimplexMesh Ω mesh)
    {T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d} (hT : T ∈ mesh) :
    T.interior ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
  (Set.subset_biUnion_of_mem hT).trans hmesh.2.2.1

/-- Almost-everywhere characterization on $\Omega$ via simplex interiors for a conforming mesh. -/
theorem IsConformingSimplexMesh.ae_restrict_iff {d : ℕ} [NeZero d]
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)}
    (hmesh : IsConformingSimplexMesh Ω mesh) {P : EuclideanSpace ℝ (Fin d) → Prop} :
    (∀ᵐ x ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))), P x) ↔
      ∀ T ∈ mesh, ∀ᵐ x ∂(volume.restrict T.interior), P x := by
  constructor
  · intro h T hT
    exact ae_mono (Measure.restrict_mono (hmesh.interior_subset hT) le_rfl) h
  · intro h
    rw [ae_restrict_iff' Ω.isOpen.measurableSet]
    have hall : ∀ᵐ x ∂volume,
        ∀ T ∈ (mesh : Set (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)),
          x ∈ T.interior → P x :=
      (ae_ball_iff mesh.countable_toSet).mpr fun T hT ↦
        (ae_restrict_iff' (isOpen_simplex_interior T).measurableSet).mp (h T hT)
    have hnull : ∀ᵐ x ∂volume, x ∉ (Ω : Set (EuclideanSpace ℝ (Fin d))) \
        ⋃ T ∈ mesh, T.interior :=
      compl_mem_ae_iff.mpr hmesh.volume_sdiff_biUnion_interior
    filter_upwards [hall, hnull] with x hx hxN hxΩ
    by_cases hxI : x ∈ ⋃ T ∈ mesh, T.interior
    · rcases Set.mem_iUnion₂.mp hxI with ⟨T, hT, hxT⟩
      exact hx T hT hxT
    · exact False.elim (hxN ⟨hxΩ, hxI⟩)

/-- Decomposition of a set integral over $\Omega$ into the sum of integrals over simplex
interiors. -/
theorem IsConformingSimplexMesh.setIntegral_eq_sum {d : ℕ} [NeZero d]
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)}
    (hmesh : IsConformingSimplexMesh Ω mesh)
    {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : IntegrableOn g (Ω : Set (EuclideanSpace ℝ (Fin d))) volume) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), g x =
      ∑ T ∈ mesh, ∫ x in T.interior, g x := by
  let U := ⋃ T ∈ mesh, T.interior
  have hU_sub : U ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d))) := hmesh.2.2.1
  have hU_ae : U =ᵐ[volume] (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
    refine ae_eq_set.mpr ⟨?_, hmesh.volume_sdiff_biUnion_interior⟩
    rw [Set.sdiff_eq_empty.mpr hU_sub, measure_empty]
  refine (setIntegral_congr_set hU_ae).symm.trans ?_
  exact integral_biUnion_finset mesh (fun T _ ↦ (isOpen_simplex_interior T).measurableSet)
    (fun T₁ h₁ T₂ h₂ hne ↦ hmesh.2.2.2.1 T₁ h₁ T₂ h₂ hne)
    (fun T hT ↦ hg.mono_set (hmesh.interior_subset hT))

end SimplexMesh

/-! ### Finite element spaces $\mathbf{V}_h$, $U_h$, and $\mathbf{W}_h$ -/

section FiniteElementSpaces

private theorem ae_restrict_cell_inter {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) {P : EuclideanSpace ℝ (Fin d) → Prop}
    (hP : ∀ᵐ x ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))), P x) :
    ∀ᵐ x ∂(volume.restrict (T.interior ∩ (Ω : Set (EuclideanSpace ℝ (Fin d))))), P x :=
  ae_mono (Measure.restrict_mono Set.inter_subset_right le_rfl) hP

/-- The piecewise constant vector finite element space
$\mathbf{V}_h = \{ \mathbf{q} \in \mathbf{L}^2(\Omega) :
\mathbf{q}|_T \in \mathbf{P}_0(T)\ \forall T \in \mathcal{T}_h \}$. -/
noncomputable def piecewiseConstVecSubspace {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)) :
    Submodule ℝ
      (Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) where
  carrier := {q | ∀ T ∈ mesh, ∃ c : EuclideanSpace ℝ (Fin d),
    ∀ᵐ x ∂(volume.restrict (T.interior ∩ (Ω : Set (EuclideanSpace ℝ (Fin d))))), q x = c}
  zero_mem' T _ := ⟨0, ae_restrict_cell_inter Ω T (Lp.coeFn_zero _ _ _)⟩
  add_mem' {q₁ q₂} h₁ h₂ T hT := by
    obtain ⟨c₁, hc₁⟩ := h₁ T hT
    obtain ⟨c₂, hc₂⟩ := h₂ T hT
    refine ⟨c₁ + c₂, ?_⟩
    filter_upwards [ae_restrict_cell_inter Ω T (Lp.coeFn_add q₁ q₂), hc₁, hc₂] with x hx hx₁ hx₂
    rw [hx, Pi.add_apply, hx₁, hx₂]
  smul_mem' r {q} hq T hT := by
    obtain ⟨c, hc⟩ := hq T hT
    refine ⟨r • c, ?_⟩
    filter_upwards [ae_restrict_cell_inter Ω T (Lp.coeFn_smul r q), hc] with x hx hxc
    rw [hx, Pi.smul_apply, hxc]

/-- The multiplier finite element space $\mathbf{W}_h = \mathbf{V}_h$ of piecewise constant
vector fields on $\mathcal{T}_h$ (`ROF20211230.tex`, line 301). -/
noncomputable abbrev multiplierFESubspace {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)) :
    Submodule ℝ
      (Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :=
  piecewiseConstVecSubspace Ω mesh

@[simp]
theorem mem_piecewiseConstVecSubspace_iff {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)}
    {q : Lp (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))} :
    q ∈ piecewiseConstVecSubspace Ω mesh ↔
      ∀ T ∈ mesh, ∃ c : EuclideanSpace ℝ (Fin d),
        ∀ᵐ x ∂(volume.restrict (T.interior ∩ (Ω : Set (EuclideanSpace ℝ (Fin d))))), q x = c :=
  by rfl

/-- Characterization of `piecewiseConstVecSubspace` directly on element interiors $T^\circ$ for a
conforming mesh. -/
theorem mem_piecewiseConstVecSubspace_iff_of_conforming {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)}
    (hmesh : IsConformingSimplexMesh Ω mesh)
    {q : Lp (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))} :
    q ∈ piecewiseConstVecSubspace Ω mesh ↔
      ∀ T ∈ mesh, ∃ c : EuclideanSpace ℝ (Fin d),
        ∀ᵐ x ∂(volume.restrict T.interior), q x = c := by
  rw [mem_piecewiseConstVecSubspace_iff]
  refine forall₂_congr fun T hT ↦ ?_
  rw [Set.inter_eq_self_of_subset_left (hmesh.interior_subset hT)]

/-- Every degree-0 polynomial function in `Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) 0` is
a constant function. -/
theorem mem_polyFunSubmodule_zero_iff_const {d : ℕ}
    {p : EuclideanSpace ℝ (Fin d) → ℝ} :
    p ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) 0 ↔
      ∃ c : ℝ, ∀ x : EuclideanSpace ℝ (Fin d), p x = c := by
  have hconst_mem : ∀ c : ℝ,
      (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) ∈
        Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) 0 := fun c ↦ by
    rw [Module.mem_polyFunSubmodule_euclidean_iff]
    exact ⟨MvPolynomial.C c,
      (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr (by simp [MvPolynomial.totalDegree_C]),
      fun _ ↦ by simp⟩
  constructor
  · intro hp
    let ψ : ℝ →ₗ[ℝ] Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) 0 :=
      { toFun := fun c ↦ ⟨fun _ ↦ c, hconst_mem c⟩
        map_add' := fun _ _ ↦ by ext; rfl
        map_smul' := fun _ _ ↦ by ext; rfl }
    have hψ_inj : Function.Injective ψ := fun a b hab ↦
      congrFun (congrArg Subtype.val hab) 0
    have hdim : Module.finrank ℝ ℝ =
        Module.finrank ℝ (Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) 0) := by
      rw [Module.finrank_self, Module.finrank_polyFunSubmodule, Nat.choose_zero_right]
    obtain ⟨c, hc⟩ :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hψ_inj ⟨p, hp⟩
    exact ⟨c, fun x ↦ (congrFun (congrArg Subtype.val hc) x).symm⟩
  · rintro ⟨c, hc⟩
    rw [funext hc]
    exact hconst_mem c

/-- Characterization of `piecewiseConstVecSubspace` via `Module.polyFunSubmodule _ 0`
($\mathbf{P}_0(T) = P_0(T)^d$). -/
theorem mem_piecewiseConstVecSubspace_iff_polyFunSubmodule {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)}
    (hmesh : IsConformingSimplexMesh Ω mesh)
    {q : Lp (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))} :
    q ∈ piecewiseConstVecSubspace Ω mesh ↔
      ∀ T ∈ mesh, ∀ i : Fin d,
        ∃ p ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) 0,
          ∀ᵐ x ∂(volume.restrict T.interior), q x i = p x := by
  rw [mem_piecewiseConstVecSubspace_iff_of_conforming hmesh]
  refine forall₂_congr fun T _ ↦ ⟨fun ⟨c, hc⟩ i ↦ ?_, fun h ↦ ?_⟩
  · refine ⟨fun _ ↦ c i, mem_polyFunSubmodule_zero_iff_const.mpr ⟨c i, fun _ ↦ rfl⟩, ?_⟩
    filter_upwards [hc] with x hx
    rw [hx]
  · choose p hp_mem hp_ae using h
    refine ⟨WithLp.toLp 2 fun i ↦ p i 0, ?_⟩
    have hall : ∀ᵐ x ∂(volume.restrict T.interior), ∀ i : Fin d, q x i = p i x :=
      ae_all_iff.mpr hp_ae
    filter_upwards [hall] with x hx
    ext i
    obtain ⟨ci, hci⟩ := mem_polyFunSubmodule_zero_iff_const.mp (hp_mem i)
    rw [hx i, hci x]
    simpa [WithLp.ofLp_toLp] using (hci 0).symm

/-- Uniqueness of the constant vector representing $q \in \mathbf{V}_h$ on $T^\circ$. -/
theorem eq_of_ae_restrict_simplex_interior {d : ℕ} [NeZero d]
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {c₁ c₂ : EuclideanSpace ℝ (Fin d)}
    (hc₁ : ∀ᵐ x ∂(volume.restrict T.interior), f x = c₁)
    (hc₂ : ∀ᵐ x ∂(volume.restrict T.interior), f x = c₂) :
    c₁ = c₂ := by
  have hpos : (volume.restrict T.interior) Set.univ ≠ 0 := by
    rw [Measure.restrict_apply_univ]
    exact (volume_simplex_interior_pos T).1.ne'
  have hae : ∀ᵐ _ ∂(volume.restrict T.interior), c₁ = c₂ := by
    filter_upwards [hc₁, hc₂] with x h1 h2 using h1.symm.trans h2
  by_contra hne
  exact hpos (by simpa [hne] using mem_ae_iff.mp hae)

/-- Finite-dimensionality of $\mathbf{V}_h$ on any conforming simplex mesh in $\mathbb{R}^d$
($d \ge 1$). -/
theorem finiteDimensional_piecewiseConstVecSubspace {d : ℕ} [NeZero d]
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)}
    (hmesh : IsConformingSimplexMesh Ω mesh) :
    FiniteDimensional ℝ (piecewiseConstVecSubspace Ω mesh) := by
  have hmem : ∀ (q : piecewiseConstVecSubspace Ω mesh) (T : mesh),
      ∃ c : EuclideanSpace ℝ (Fin d), ∀ᵐ x ∂(volume.restrict T.1.interior), q.1 x = c :=
    fun q T ↦ (mem_piecewiseConstVecSubspace_iff_of_conforming hmesh).mp q.2 T.1 T.2
  let evalMap : piecewiseConstVecSubspace Ω mesh →ₗ[ℝ] (mesh → EuclideanSpace ℝ (Fin d)) :=
    { toFun := fun q T ↦ Classical.choose (hmem q T)
      map_add' := fun q₁ q₂ ↦ by
        ext T i
        have h12 := Classical.choose_spec (hmem (q₁ + q₂) T)
        have h1 := Classical.choose_spec (hmem q₁ T)
        have h2 := Classical.choose_spec (hmem q₂ T)
        have hsum : ∀ᵐ x ∂(volume.restrict T.1.interior),
            (q₁ + q₂).1 x = Classical.choose (hmem q₁ T) + Classical.choose (hmem q₂ T) := by
          have hadd := ae_mono (Measure.restrict_mono (hmesh.interior_subset T.2) le_rfl)
            (Lp.coeFn_add q₁.1 q₂.1)
          filter_upwards [hadd, h1, h2] with x hx hx1 hx2
          change (q₁.1 + q₂.1) x = _
          rw [hx, Pi.add_apply, hx1, hx2]
        exact congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i)
          (eq_of_ae_restrict_simplex_interior T.1 h12 hsum)
      map_smul' := fun r q ↦ by
        ext T i
        have hrq := Classical.choose_spec (hmem (r • q) T)
        have hq := Classical.choose_spec (hmem q T)
        have hsmul : ∀ᵐ x ∂(volume.restrict T.1.interior),
            (r • q).1 x = r • Classical.choose (hmem q T) := by
          have hsm := ae_mono (Measure.restrict_mono (hmesh.interior_subset T.2) le_rfl)
            (Lp.coeFn_smul r q.1)
          filter_upwards [hsm, hq] with x hx hxq
          change (r • q.1) x = _
          rw [hx, Pi.smul_apply, hxq]
        simpa using congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i)
          (eq_of_ae_restrict_simplex_interior T.1 hrq hsmul) }
  refine FiniteDimensional.of_injective evalMap fun q₁ q₂ h_eq ↦ Subtype.ext ?_
  rw [← sub_eq_zero, Lp.ext_iff]
  have hzero_lin : evalMap (q₁ - q₂) = 0 := by simp [map_sub, h_eq]
  have hae_Ω : ∀ᵐ x ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))),
      (q₁ - q₂).1 x = 0 := by
    rw [hmesh.ae_restrict_iff]
    intro T hT
    have hspec := Classical.choose_spec (hmem (q₁ - q₂) ⟨T, hT⟩)
    have hval : Classical.choose (hmem (q₁ - q₂) ⟨T, hT⟩) = 0 :=
      congrFun hzero_lin ⟨T, hT⟩
    simpa [hval] using hspec
  exact Filter.EventuallyEq.trans hae_Ω (Lp.coeFn_zero _ _ _).symm

/-- Constant vector fields belong to $\mathbf{V}_h$ whenever $\Omega$ has finite measure. -/
theorem const_mem_piecewiseConstVecSubspace {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)}
    [IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))]
    (c : EuclideanSpace ℝ (Fin d)) :
    Lp.const 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) c ∈
      piecewiseConstVecSubspace Ω mesh := by
  intro T _
  exact ⟨c, ae_restrict_cell_inter Ω T (Lp.coeFn_const 2 _ c)⟩

/-- Nontriviality of $\mathbf{V}_h$ on any conforming simplex mesh in $\mathbb{R}^d$ ($d \ge 1$). -/
theorem nontrivial_piecewiseConstVecSubspace {d : ℕ} [NeZero d]
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)}
    (hmesh : IsConformingSimplexMesh Ω mesh) :
    Nontrivial (piecewiseConstVecSubspace Ω mesh) := by
  obtain ⟨hpos, hfin⟩ := hmesh.volume_pos_and_lt_top
  have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    ⟨by simpa [Measure.restrict_apply_univ] using hfin⟩
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, NeZero.pos d⟩ 1
  have he₀ : e₀ ≠ 0 := by
    intro h0
    have := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v ⟨0, NeZero.pos d⟩) h0
    simp [e₀] at this
  let q₀ : piecewiseConstVecSubspace Ω mesh :=
    ⟨Lp.const 2 _ e₀, const_mem_piecewiseConstVecSubspace e₀⟩
  refine ⟨⟨q₀, 0, fun hq ↦ ?_⟩⟩
  have hlp : Lp.const 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) e₀ = 0 :=
    congrArg Subtype.val hq
  have hae : ∀ᵐ _ ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))), e₀ = 0 :=
    (Lp.coeFn_const 2 _ e₀).symm.trans ((Lp.ext_iff.mp hlp).trans (Lp.coeFn_zero _ _ _))
  have huniv_ne : (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) Set.univ ≠ 0 := by
    rw [Measure.restrict_apply_univ]; exact hpos.ne'
  exact he₀ (by
    by_contra hne
    exact huniv_ne (by simpa [hne] using mem_ae_iff.mp hae))

/-- Closure of $\mathbf{V}_h$ under pointwise composition with any map
$F : \mathbb{R}^d \to \mathbb{R}^d$ when the $L^2(\Omega)$ lift agrees a.e. with
$x \mapsto F(p(x))$. -/
theorem mem_piecewiseConstVecSubspace_of_ae_comp {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)}
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {p g : Lp (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hp : p ∈ piecewiseConstVecSubspace Ω mesh)
    (hg : ∀ᵐ x ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))), g x = F (p x)) :
    g ∈ piecewiseConstVecSubspace Ω mesh := by
  intro T hT
  obtain ⟨c, hc⟩ := hp T hT
  refine ⟨F c, ?_⟩
  filter_upwards [ae_restrict_cell_inter Ω T hg, hc] with x hxg hxp
  rw [hxg, hxp]

/-- For $\mathbf{p}_h \in \mathbf{V}_h$, the regularized flux
$\alpha \mathbf{p}_h / |\mathbf{p}_h|_\beta$ also belongs to $\mathbf{V}_h$ when $\Omega$ has
finite measure and $\beta > 0$. -/
theorem regFluxLp_mem_piecewiseConstVecSubspace {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)}
    [IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))]
    (α : ℝ) {β : ℝ} (hβ : 0 < β)
    {p : Lp (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hp : p ∈ piecewiseConstVecSubspace Ω mesh) :
    regFluxLp Ω α β hβ p ∈ piecewiseConstVecSubspace Ω mesh :=
  mem_piecewiseConstVecSubspace_of_ae_comp (regFlux α β) hp (regFluxLp_ae Ω α β hβ p)

/-- The continuous piecewise affine Lagrange finite element space
$U_h = \{ v \in H^1(\Omega) : v|_T \in P_1(T)\ \forall T \in \mathcal{T}_h \}$. -/
noncomputable def lagrangeP1Subspace {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)) :
    Submodule ℝ (TauCeti.W1p volume Ω 2) where
  carrier := {v | ∀ T ∈ mesh,
    ∃ p ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) 1,
      ∀ᵐ x ∂(volume.restrict (T.interior ∩ (Ω : Set (EuclideanSpace ℝ (Fin d))))),
        TauCeti.W1p.value v x = p x}
  zero_mem' T _ := by
    refine ⟨0, zero_mem _, ?_⟩
    have h0 : TauCeti.W1p.value (0 : TauCeti.W1p volume Ω 2) = 0 := by
      rw [← TauCeti.W1p.valueL_apply, map_zero]
    rw [h0]
    exact ae_restrict_cell_inter Ω T (Lp.coeFn_zero _ _ _)
  add_mem' {u v} hu hv T hT := by
    obtain ⟨pu, hpu_mem, hpu⟩ := hu T hT
    obtain ⟨pv, hpv_mem, hpv⟩ := hv T hT
    refine ⟨pu + pv, add_mem hpu_mem hpv_mem, ?_⟩
    filter_upwards [ae_restrict_cell_inter Ω T (TauCeti.W1p.value_add_ae u v), hpu, hpv] with
      x hadd hxu hxv
    rw [hadd, Pi.add_apply, hxu, hxv]; rfl
  smul_mem' r {u} hu T hT := by
    obtain ⟨pu, hpu_mem, hpu⟩ := hu T hT
    refine ⟨r • pu, Submodule.smul_mem _ r hpu_mem, ?_⟩
    filter_upwards [ae_restrict_cell_inter Ω T (TauCeti.W1p.value_smul_ae r u), hpu] with
      x hsmul hxu
    rw [hsmul, Pi.smul_apply, hxu]; rfl

@[simp]
theorem mem_lagrangeP1Subspace_iff {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)}
    {v : TauCeti.W1p volume Ω 2} :
    v ∈ lagrangeP1Subspace Ω mesh ↔
      ∀ T ∈ mesh, ∃ p ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) 1,
        ∀ᵐ x ∂(volume.restrict (T.interior ∩ (Ω : Set (EuclideanSpace ℝ (Fin d))))),
          TauCeti.W1p.value v x = p x :=
  by rfl

/-- Characterization of `lagrangeP1Subspace` directly on element interiors $T^\circ$ for a
conforming mesh. -/
theorem mem_lagrangeP1Subspace_iff_of_conforming {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)}
    (hmesh : IsConformingSimplexMesh Ω mesh)
    {v : TauCeti.W1p volume Ω 2} :
    v ∈ lagrangeP1Subspace Ω mesh ↔
      ∀ T ∈ mesh, ∃ p ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) 1,
        ∀ᵐ x ∂(volume.restrict T.interior), TauCeti.W1p.value v x = p x := by
  rw [mem_lagrangeP1Subspace_iff]
  refine forall₂_congr fun T hT ↦ ?_
  rw [Set.inter_eq_self_of_subset_left (hmesh.interior_subset hT)]

/-- Every affine polynomial in `Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) 1` has the
explicit inner-product form $x \mapsto c_0 + \langle g, x \rangle$. -/
theorem mem_polyFunSubmodule_one_iff_affine {d : ℕ}
    {p : EuclideanSpace ℝ (Fin d) → ℝ} :
    p ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) 1 ↔
      ∃ (c₀ : ℝ) (g : EuclideanSpace ℝ (Fin d)),
        ∀ x : EuclideanSpace ℝ (Fin d), p x = c₀ + ⟪g, x⟫_ℝ := by
  have hmem_aff : ∀ (c₀ : ℝ) (g : EuclideanSpace ℝ (Fin d)),
      (fun x : EuclideanSpace ℝ (Fin d) ↦ c₀ + ⟪g, x⟫_ℝ) ∈
        Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) 1 := by
    intro c₀ g
    rw [Module.mem_polyFunSubmodule_euclidean_iff]
    refine ⟨MvPolynomial.C c₀ + ∑ i : Fin d, MvPolynomial.C (g i) * MvPolynomial.X i, ?_, ?_⟩
    · refine add_mem
        ((MvPolynomial.mem_restrictTotalDegree _ _ _).mpr (by simp [MvPolynomial.totalDegree_C]))
        (sum_mem fun i _ ↦ ?_)
      rw [MvPolynomial.mem_restrictTotalDegree]
      exact (MvPolynomial.totalDegree_mul _ _).trans
        (by simp [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X])
    · intro x
      simp [PiLp.inner_apply, mul_comm]
  constructor
  · intro hp
    let ψ : (ℝ × EuclideanSpace ℝ (Fin d)) →ₗ[ℝ]
        Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) 1 :=
      { toFun := fun cg ↦ ⟨fun x ↦ cg.1 + ⟪cg.2, x⟫_ℝ, hmem_aff cg.1 cg.2⟩
        map_add' := fun a b ↦ by ext x; simp [inner_add_left]; ring
        map_smul' := fun r a ↦ by ext x; simp [inner_smul_left]; ring }
    have hψ_inj : Function.Injective ψ := by
      intro a b hab
      have hfun : ∀ x, a.1 + ⟪a.2, x⟫_ℝ = b.1 + ⟪b.2, x⟫_ℝ :=
        fun x ↦ congrFun (congrArg Subtype.val hab) x
      have hc₀ : a.1 = b.1 := by simpa using hfun 0
      refine Prod.ext hc₀ ?_
      ext i
      have hi := hfun (WithLp.toLp 2 (Pi.single i (1 : ℝ)))
      simpa [hc₀, PiLp.inner_apply, WithLp.ofLp_toLp, Pi.single_apply] using hi
    have hdim : Module.finrank ℝ (ℝ × EuclideanSpace ℝ (Fin d)) =
        Module.finrank ℝ (Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) 1) := by
      rw [Module.finrank_prod, Module.finrank_self, Module.finrank_polyFunSubmodule,
        finrank_euclideanSpace_fin, Nat.choose_one_right, add_comm]
    obtain ⟨⟨c₀, g⟩, hcg⟩ :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hψ_inj ⟨p, hp⟩
    exact ⟨c₀, g, fun x ↦ (congrFun (congrArg Subtype.val hcg) x).symm⟩
  · rintro ⟨c₀, g, hcg⟩
    rw [funext hcg]
    exact hmem_aff c₀ g

/-- Uniqueness of the polynomial representative in $P_1(\mathbb{R}^d)$ agreeing a.e. with a
function on $T^\circ$. -/
theorem polyFunSubmodule_one_eq_of_ae_eq_simplex_interior {d : ℕ} [NeZero d]
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    {p₁ p₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp₁ : p₁ ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) 1)
    (hp₂ : p₂ ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) 1)
    (hae : ∀ᵐ x ∂(volume.restrict T.interior), p₁ x = p₂ x) :
    p₁ = p₂ := by
  have hsub_mem : p₁ - p₂ ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) 1 :=
    sub_mem hp₁ hp₂
  obtain ⟨c₀, g, hcg⟩ := mem_polyFunSubmodule_one_iff_affine.mp hsub_mem
  have hcont : Continuous (p₁ - p₂) := by
    have heq : p₁ - p₂ = fun x ↦ c₀ + ⟪g, x⟫_ℝ := funext hcg
    rw [heq]
    exact continuous_const.add (continuous_const.inner continuous_id)
  have heq_on : ∀ x ∈ T.interior, (p₁ - p₂) x = 0 := by
    intro x hx
    by_contra hne
    let U : Set (EuclideanSpace ℝ (Fin d)) := T.interior ∩ {y | (p₁ - p₂) y ≠ 0}
    have hU_open : IsOpen U :=
      (isOpen_simplex_interior T).inter (isOpen_ne_fun hcont continuous_const)
    have hU_ne : U.Nonempty := ⟨x, hx, hne⟩
    have hU_pos : 0 < volume U := hU_open.measure_pos volume hU_ne
    have hU_zero : volume U = 0 := by
      have hae' : ∀ᵐ y ∂volume, y ∈ T.interior → (p₁ - p₂) y = 0 := by
        simpa [Pi.sub_apply, sub_eq_zero] using
          (ae_restrict_iff' (isOpen_simplex_interior T).measurableSet).mp hae
      have hsub_null : U ⊆ {y : EuclideanSpace ℝ (Fin d) |
          ¬(y ∈ T.interior → (p₁ - p₂) y = 0)} :=
        fun y ⟨hyT, hyne⟩ h ↦ hyne (h hyT)
      exact measure_mono_null hsub_null (mem_ae_iff.mp hae')
    exact hU_pos.ne' hU_zero
  have hint_ne : (interior T.interior).Nonempty := by
    rw [(isOpen_simplex_interior T).interior_eq]
    exact simplex_interior_nonempty T
  exact sub_eq_zero.mp
    (FiniteElement.polyFunSubmodule_eq_zero_of_eqOn_zero hint_ne hsub_mem heq_on)

/-- Finite-dimensionality of $U_h$ on any conforming simplex mesh in $\mathbb{R}^d$ ($d \ge 1$). -/
theorem finiteDimensional_lagrangeP1Subspace {d : ℕ} [NeZero d]
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)}
    (hmesh : IsConformingSimplexMesh Ω mesh) :
    FiniteDimensional ℝ (lagrangeP1Subspace Ω mesh) := by
  have hmem : ∀ (v : lagrangeP1Subspace Ω mesh) (T : mesh),
      ∃ p ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) 1,
        ∀ᵐ x ∂(volume.restrict T.1.interior), TauCeti.W1p.value v.1 x = p x :=
    fun v T ↦ (mem_lagrangeP1Subspace_iff_of_conforming hmesh).mp v.2 T.1 T.2
  let evalPoly : lagrangeP1Subspace Ω mesh →ₗ[ℝ]
      (mesh → Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) 1) :=
    { toFun := fun v T ↦ ⟨Classical.choose (hmem v T), (Classical.choose_spec (hmem v T)).1⟩
      map_add' := fun u v ↦ by
        ext T x
        have huv := Classical.choose_spec (hmem (u + v) T)
        have hu := Classical.choose_spec (hmem u T)
        have hv := Classical.choose_spec (hmem v T)
        have hsum_ae : ∀ᵐ y ∂(volume.restrict T.1.interior),
            Classical.choose (hmem (u + v) T) y =
              (Classical.choose (hmem u T) + Classical.choose (hmem v T)) y := by
          have hadd := ae_mono (Measure.restrict_mono (hmesh.interior_subset T.2) le_rfl)
            (TauCeti.W1p.value_add_ae u.1 v.1)
          filter_upwards [hadd, huv.2, hu.2, hv.2] with y hy hyuv hyu hyv
          rw [← hyuv]
          exact hy.trans (by rw [Pi.add_apply, hyu, hyv]; rfl)
        exact congrFun (polyFunSubmodule_one_eq_of_ae_eq_simplex_interior T.1 huv.1
          (add_mem hu.1 hv.1) hsum_ae) x
      map_smul' := fun r u ↦ by
        ext T x
        have hru := Classical.choose_spec (hmem (r • u) T)
        have hu := Classical.choose_spec (hmem u T)
        have hsmul_ae : ∀ᵐ y ∂(volume.restrict T.1.interior),
            Classical.choose (hmem (r • u) T) y =
              (r • Classical.choose (hmem u T)) y := by
          have hsm := ae_mono (Measure.restrict_mono (hmesh.interior_subset T.2) le_rfl)
            (TauCeti.W1p.value_smul_ae r u.1)
          filter_upwards [hsm, hru.2, hu.2] with y hy hyru hyu
          rw [← hyru]
          exact hy.trans (by rw [Pi.smul_apply, hyu]; rfl)
        simpa using congrFun (polyFunSubmodule_one_eq_of_ae_eq_simplex_interior T.1 hru.1
          (Submodule.smul_mem _ r hu.1) hsmul_ae) x }
  refine FiniteDimensional.of_injective evalPoly fun u v h_eq ↦ Subtype.ext ?_
  refine TauCeti.W1p.ext_value ?_
  rw [← sub_eq_zero, Lp.ext_iff]
  have hzero_lin : evalPoly (u - v) = 0 := by simp [map_sub, h_eq]
  have hae_Ω : ∀ᵐ x ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))),
      TauCeti.W1p.value (u.1 - v.1) x = 0 := by
    rw [hmesh.ae_restrict_iff]
    intro T hT
    have hspec := (Classical.choose_spec (hmem (u - v) ⟨T, hT⟩)).2
    have hval : (⟨Classical.choose (hmem (u - v) ⟨T, hT⟩),
        (Classical.choose_spec (hmem (u - v) ⟨T, hT⟩)).1⟩ :
          Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) 1) = 0 :=
      congrFun hzero_lin ⟨T, hT⟩
    have hp0 : Classical.choose (hmem (u - v) ⟨T, hT⟩) = 0 := congrArg Subtype.val hval
    simpa [hp0] using hspec
  have hsub_val : TauCeti.W1p.value u.1 - TauCeti.W1p.value v.1 =
      TauCeti.W1p.value (u.1 - v.1) := by
    simpa only [TauCeti.W1p.valueL_apply] using
      (map_sub (TauCeti.W1p.valueL (mu := volume) (Omega := Ω) (p := 2)) u.1 v.1).symm
  rw [hsub_val]
  exact Filter.EventuallyEq.trans hae_Ω (Lp.coeFn_zero _ _ _).symm

/-- Constant Sobolev functions belong to $U_h$ whenever $\Omega$ has finite measure. -/
theorem const_mem_lagrangeP1Subspace {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)}
    [IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))]
    (c : ℝ) :
    (TauCeti.W1p.const c : TauCeti.W1p volume Ω 2) ∈ lagrangeP1Subspace Ω mesh := by
  intro T _
  refine ⟨fun _ ↦ c, mem_polyFunSubmodule_one_iff_affine.mpr ⟨c, 0, fun _ ↦ by simp⟩, ?_⟩
  rw [TauCeti.W1p.value_const]
  exact ae_restrict_cell_inter Ω T (Lp.coeFn_const 2 _ c)

/-- Nontriviality of $U_h$ on any conforming simplex mesh in $\mathbb{R}^d$ ($d \ge 1$). -/
theorem nontrivial_lagrangeP1Subspace {d : ℕ} [NeZero d]
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)}
    (hmesh : IsConformingSimplexMesh Ω mesh) :
    Nontrivial (lagrangeP1Subspace Ω mesh) := by
  obtain ⟨hpos, hfin⟩ := hmesh.volume_pos_and_lt_top
  have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    ⟨by simpa [Measure.restrict_apply_univ] using hfin⟩
  let u₁ : lagrangeP1Subspace Ω mesh := ⟨TauCeti.W1p.const 1, const_mem_lagrangeP1Subspace 1⟩
  refine ⟨⟨u₁, 0, fun hu ↦ ?_⟩⟩
  have hval0 : TauCeti.W1p.value (0 : TauCeti.W1p volume Ω 2) = 0 := by
    rw [← TauCeti.W1p.valueL_apply, map_zero]
  have hval : TauCeti.W1p.value (TauCeti.W1p.const 1 : TauCeti.W1p volume Ω 2) = 0 := by
    have := congrArg (fun v : lagrangeP1Subspace Ω mesh ↦ TauCeti.W1p.value v.1) hu
    simpa [u₁, hval0] using this
  rw [TauCeti.W1p.value_const] at hval
  have hae : ∀ᵐ _ ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))), (1 : ℝ) = 0 :=
    (Lp.coeFn_const 2 _ (1 : ℝ)).symm.trans ((Lp.ext_iff.mp hval).trans (Lp.coeFn_zero _ _ _))
  have huniv_ne : (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) Set.univ ≠ 0 := by
    rw [Measure.restrict_apply_univ]; exact hpos.ne'
  exact huniv_ne (by simpa using mem_ae_iff.mp hae)

/-- Conformity of the discrete gradient (`ROF20211230.tex`, line 457): for every $u_h \in U_h$ on
a conforming simplex mesh, $\nabla u_h \in \mathbf{V}_h = \mathbf{W}_h$. -/
theorem gradient_mem_piecewiseConstVecSubspace {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)}
    (hmesh : IsConformingSimplexMesh Ω mesh)
    {u : TauCeti.W1p volume Ω 2} (hu : u ∈ lagrangeP1Subspace Ω mesh) :
    TauCeti.W1p.gradient u ∈ piecewiseConstVecSubspace Ω mesh := by
  have hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤ := hmesh.isBounded.measure_lt_top
  have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    ⟨by simpa [Measure.restrict_apply_univ] using hfin⟩
  intro T hT
  obtain ⟨p, hp_mem, hp_ae⟩ := hu T hT
  obtain ⟨c₀, g, hcg⟩ := mem_polyFunSubmodule_one_iff_affine.mp hp_mem
  obtain ⟨w_lin, hw_val, hw_grad⟩ :=
    TauCeti.W1p.exists_value_gradient_ae_eq_continuousLinearMap (mu := volume) (Omega := Ω)
      (p := (2 : ℝ≥0∞)) hmesh.isBounded (innerSL ℝ g)
  let w : TauCeti.W1p volume Ω 2 := w_lin + TauCeti.W1p.const c₀
  have hw_p : ∀ᵐ x ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))),
      TauCeti.W1p.value w x = p x := by
    filter_upwards [TauCeti.W1p.value_add_const_ae w_lin c₀, hw_val] with x hx1 hx2
    rw [hx1, hx2, innerSL_apply_apply, hcg x, add_comm]
  have hdual :
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm (innerSL ℝ g) = g :=
    ext_inner_right ℝ fun v ↦ by simp [InnerProductSpace.toDual_symm_apply]
  have hw_g : ∀ᵐ x ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))),
      TauCeti.W1p.gradient w x = g := by
    rw [TauCeti.W1p.gradient_add_const]
    exact hw_grad.mono fun x hx ↦ hx.trans hdual
  have hloc := TauCeti.W1p.gradient_ae_eq_on_eq (by norm_num : (2 : ℝ≥0∞) ≠ ∞) u w
  refine ⟨g, ?_⟩
  filter_upwards [hp_ae, ae_restrict_cell_inter Ω T hw_p,
    ae_restrict_cell_inter Ω T hw_g, ae_restrict_cell_inter Ω T hloc] with x hxu hxw hxg hgrad
  rw [hgrad (hxu.trans hxw.symm), hxg]

end FiniteElementSpaces

/-! ### Remark 3.1: Finite element inverse inequality and $L^\infty$ uniform ellipticity -/

section InverseInequality

/-- The discrete $L^\infty$--$L^2$ inverse-estimate constant
$C_h = \max_{T \in \mathcal{T}_h} |T^\circ|^{-1/2}$ on a finite simplex mesh. -/
noncomputable def meshInverseConst {d : ℕ}
    (mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)) : ℝ :=
  if h : mesh.Nonempty then
    mesh.sup' h (fun T ↦ (Real.sqrt (volume.real T.interior))⁻¹)
  else 0

/-- Nonnegativity of `meshInverseConst mesh`. -/
theorem meshInverseConst_nonneg {d : ℕ}
    (mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)) :
    0 ≤ meshInverseConst mesh := by
  by_cases hne : mesh.Nonempty
  · obtain ⟨T, hT⟩ := hne
    have hne' : mesh.Nonempty := ⟨T, hT⟩
    simp only [meshInverseConst, hne', ↓reduceDIte]
    exact (inv_nonneg.mpr (Real.sqrt_nonneg _)).trans
      (Finset.le_sup' (fun S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d ↦
        (Real.sqrt (volume.real S.interior))⁻¹) hT)
  · simp [meshInverseConst, hne]

/-- Pointwise a.e. $L^\infty$--$L^2$ inverse inequality (`\eqref{eq:inverse}`, Remark 3.1):
for every $\mathbf{p}_h \in \mathbf{V}_h$,
$\|\mathbf{p}_h(x)\| \le C_h \|\mathbf{p}_h\|_{L^2(\Omega)}$ for a.e. $x \in \Omega$. -/
theorem ae_norm_le_meshInverseConst_mul_norm {d : ℕ} [NeZero d]
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)}
    (hmesh : IsConformingSimplexMesh Ω mesh)
    {p : Lp (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hp : p ∈ piecewiseConstVecSubspace Ω mesh) :
    ∀ᵐ x ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))),
      ‖p x‖ ≤ meshInverseConst mesh * ‖p‖ := by
  rw [hmesh.ae_restrict_iff]
  intro T hT
  obtain ⟨c, hc⟩ := (mem_piecewiseConstVecSubspace_iff_of_conforming hmesh).mp hp T hT
  have hvol_pos : 0 < volume.real T.interior := volumeReal_simplex_interior_pos T
  have hsqrt_pos : 0 < Real.sqrt (volume.real T.interior) := Real.sqrt_pos.mpr hvol_pos
  have hint_Ω : IntegrableOn (fun x ↦ ‖p x‖ ^ 2)
      (Ω : Set (EuclideanSpace ℝ (Fin d))) volume :=
    ((Lp.memLp p).norm).integrable_sq
  have hnorm_sq : ‖p‖ ^ 2 = ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖p x‖ ^ 2 :=
    (Lp.integral_norm_sq_eq_norm_sq p).symm
  have hcell_le : volume.real T.interior * ‖c‖ ^ 2 ≤ ‖p‖ ^ 2 := by
    have hcongr : ∫ x in T.interior, ‖p x‖ ^ 2 = volume.real T.interior * ‖c‖ ^ 2 := by
      have hae_sq : (fun x ↦ ‖p x‖ ^ 2) =ᵐ[volume.restrict T.interior] fun _ ↦ ‖c‖ ^ 2 :=
        hc.mono fun x hx ↦ by dsimp only; rw [hx]
      rw [setIntegral_congr_ae (isOpen_simplex_interior T).measurableSet
        ((ae_restrict_iff' (isOpen_simplex_interior T).measurableSet).mp hae_sq),
        setIntegral_const, smul_eq_mul]
    rw [← hcongr, hnorm_sq]
    exact setIntegral_mono_set hint_Ω (ae_of_all _ fun _ ↦ sq_nonneg _)
      (Filter.Eventually.of_forall (hmesh.interior_subset hT))
  have hc_le : ‖c‖ ≤ (Real.sqrt (volume.real T.interior))⁻¹ * ‖p‖ := by
    have h1 : Real.sqrt (volume.real T.interior) * ‖c‖ ≤ ‖p‖ := by
      rw [← Real.sqrt_sq (norm_nonneg p), ← Real.sqrt_sq (norm_nonneg c),
        ← Real.sqrt_mul hvol_pos.le]
      exact Real.sqrt_le_sqrt hcell_le
    exact (le_inv_mul_iff₀ hsqrt_pos).mpr h1
  have hsup : (Real.sqrt (volume.real T.interior))⁻¹ ≤ meshInverseConst mesh := by
    have hne : mesh.Nonempty := hmesh.1
    simp only [meshInverseConst, hne, ↓reduceDIte]
    exact Finset.le_sup' (fun S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d ↦
      (Real.sqrt (volume.real S.interior))⁻¹) hT
  filter_upwards [hc] with x hx
  rw [hx]
  exact hc_le.trans (mul_le_mul_of_nonneg_right hsup (norm_nonneg p))

/-- Every $\mathbf{p}_h \in \mathbf{V}_h$ belongs to $\mathbf{L}^\infty(\Omega)$ and satisfies
$\|\mathbf{p}_h\|_{L^\infty(\Omega)} \le C_h \|\mathbf{p}_h\|_{L^2(\Omega)}$
(`ROF20211230.tex`, `\eqref{eq:inverse}`). -/
theorem memLp_top_of_mem_piecewiseConstVecSubspace {d : ℕ} [NeZero d]
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)}
    (hmesh : IsConformingSimplexMesh Ω mesh)
    {p : Lp (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hp : p ∈ piecewiseConstVecSubspace Ω mesh) :
    MemLp p ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) ∧
      (eLpNorm p ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))).toReal ≤
        meshInverseConst mesh * ‖p‖ := by
  have hae := ae_norm_le_meshInverseConst_mul_norm hmesh hp
  have hC_nonneg : 0 ≤ meshInverseConst mesh * ‖p‖ :=
    mul_nonneg (meshInverseConst_nonneg mesh) (norm_nonneg p)
  have heLp_le : eLpNorm p ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) ≤
      ENNReal.ofReal (meshInverseConst mesh * ‖p‖) := by
    rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable p)]
    exact eLpNormEssSup_le_of_ae_bound hae
  refine ⟨memLp_top_of_bound (Lp.aestronglyMeasurable p) (meshInverseConst mesh * ‖p‖) hae, ?_⟩
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top heLp_le).trans
    (ENNReal.toReal_ofReal hC_nonneg).le

/-- Explicit mesh-size scaling of $C_h$ on a shape-regular, quasi-uniform mesh:
$C_h \le |B(0, 1)|^{-1/2} (\rho \tau h)^{-d/2}$. -/
theorem meshInverseConst_le_of_shapeRegular_quasiUniform {d : ℕ} [NeZero d]
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)}
    (hmesh : IsConformingSimplexMesh Ω mesh)
    {ρ τ : ℝ} (hsr : IsShapeRegularSimplexMesh ρ mesh)
    (hqu : IsQuasiUniformSimplexMesh τ mesh) :
    0 < meshSize mesh ∧
      meshInverseConst mesh ≤
        (Real.sqrt (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) *
          (ρ * τ * meshSize mesh) ^ d))⁻¹ := by
  obtain ⟨T₀, hT₀⟩ := hmesh.1
  have hdiam_pos : 0 < simplexDiam T₀ := by
    let idx₁ : Fin (d + 1) := ⟨1, Nat.succ_lt_succ (NeZero.pos d)⟩
    have hne : T₀.points 0 ≠ T₀.points idx₁ := fun heq ↦ by
      have hinj := congrArg Fin.val (T₀.independent.injective heq)
      simp [idx₁] at hinj
    have hdist : 0 < dist (T₀.points 0) (T₀.points idx₁) := dist_pos.mpr hne
    exact hdist.trans_le (Metric.dist_le_diam_of_mem T₀.isCompact_closedInterior.isBounded
      (T₀.point_mem_closedInterior 0) (T₀.point_mem_closedInterior idx₁))
  have hh_pos : 0 < meshSize mesh := hdiam_pos.trans_le (le_meshSize hT₀)
  refine ⟨hh_pos, ?_⟩
  have hne_mesh : mesh.Nonempty := hmesh.1
  simp only [meshInverseConst, hne_mesh, ↓reduceDIte, Finset.sup'_le_iff]
  intro T hT
  obtain ⟨x₀, hball⟩ := hsr.2 T hT
  have hr_le : ρ * τ * meshSize mesh ≤ ρ * simplexDiam T := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hqu.2 T hT) hsr.1.le
  have hr_pos : 0 < ρ * τ * meshSize mesh := mul_pos (mul_pos hsr.1 hqu.1) hh_pos
  have hball_sub : Metric.ball x₀ (ρ * τ * meshSize mesh) ⊆ T.closedInterior :=
    (Metric.ball_subset_ball hr_le).trans hball
  have hvol_eq : volume T.closedInterior = volume T.interior := by
    refine le_antisymm ?_ (measure_mono T.interior_subset_closedInterior)
    have hunion : T.closedInterior ⊆ T.interior ∪ (T.closedInterior \ T.interior) :=
      fun x hx ↦ by by_cases hxi : x ∈ T.interior <;> simp [hx, hxi]
    calc
      volume T.closedInterior
        ≤ volume (T.interior ∪ (T.closedInterior \ T.interior)) := measure_mono hunion
      _ ≤ volume T.interior + volume (T.closedInterior \ T.interior) := measure_union_le _ _
      _ = volume T.interior := by simp [volume_simplex_closedInterior_sdiff_interior T]
  have hball_vol : volume (Metric.ball x₀ (ρ * τ * meshSize mesh)) =
      ENNReal.ofReal ((ρ * τ * meshSize mesh) ^ d) *
        volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
    simpa [finrank_euclideanSpace_fin] using
      Measure.addHaar_ball (μ := volume) x₀ hr_pos.le
  have hball_unit_pos : 0 < volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    ENNReal.toReal_pos
      (Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr zero_lt_one)).ne'
      Metric.isBounded_ball.measure_lt_top.ne
  have hle_real : volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) *
      (ρ * τ * meshSize mesh) ^ d ≤ volume.real T.interior := by
    have hmono : volume (Metric.ball x₀ (ρ * τ * meshSize mesh)) ≤ volume T.closedInterior :=
      measure_mono hball_sub
    rw [hvol_eq, hball_vol] at hmono
    have hto := ENNReal.toReal_mono (volume_simplex_interior_pos T).2.ne hmono
    simpa [Measure.real, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr_pos.le d),
      mul_comm] using hto
  exact inv_anti₀ (Real.sqrt_pos.mpr (mul_pos hball_unit_pos (pow_pos hr_pos d)))
    (Real.sqrt_le_sqrt hle_real)

/-- Remark 3.1 (`ROF20211230.tex`, lines 404--405): for any $\mathbf{r} \in \mathbf{V}_h$ and
$\beta > 0$, $H(\mathbf{r})$ is uniformly elliptic almost everywhere on $\Omega$. -/
theorem newtonMatrix_uniform_elliptic_of_mem_piecewiseConstVecSubspace {d : ℕ} [NeZero d]
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)}
    (hmesh : IsConformingSimplexMesh Ω mesh) {β : ℝ} (hβ : 0 < β)
    {r : Lp (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hr : r ∈ piecewiseConstVecSubspace Ω mesh) :
    let R := meshInverseConst mesh * ‖r‖
    ∀ᵐ x ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))), ∀ ξ : EuclideanSpace ℝ (Fin d),
      (β / Real.sqrt (R ^ 2 + β) ^ 3) * ‖ξ‖ ^ 2 ≤ ⟪newtonMatrix β (r x) ξ, ξ⟫_ℝ ∧
        ⟪newtonMatrix β (r x) ξ, ξ⟫_ℝ ≤ (1 / Real.sqrt β) * ‖ξ‖ ^ 2 := by
  intro R
  have hR_nonneg : 0 ≤ R := mul_nonneg (meshInverseConst_nonneg mesh) (norm_nonneg r)
  filter_upwards [ae_norm_le_meshInverseConst_mul_norm hmesh hr] with x hx ξ
  obtain ⟨hlo, hhi⟩ := newtonMatrix_quad_bounds hβ (r x) ξ
  have hrx_pos : 0 < regNorm β (r x) := regNorm_pos hβ (r x)
  have hrx_le : regNorm β (r x) ≤ Real.sqrt (R ^ 2 + β) := by
    rw [regNorm_def]
    exact Real.sqrt_le_sqrt (add_le_add_left
      (sq_le_sq' (by linarith [norm_nonneg (r x)]) hx) β)
  have hlo_c : β / Real.sqrt (R ^ 2 + β) ^ 3 ≤ β / regNorm β (r x) ^ 3 :=
    div_le_div_of_nonneg_left hβ.le (pow_pos hrx_pos 3) (pow_le_pow_left₀ hrx_pos.le hrx_le 3)
  have hhi_c : 1 / regNorm β (r x) ≤ 1 / Real.sqrt β :=
    one_div_le_one_div_of_le (Real.sqrt_pos.mpr hβ) (sqrt_le_regNorm β (r x))
  exact ⟨(mul_le_mul_of_nonneg_right hlo_c (sq_nonneg _)).trans hlo,
    hhi.trans (mul_le_mul_of_nonneg_right hhi_c (sq_nonneg _))⟩

end InverseInequality

end Papers.arxiv_2208_01390
