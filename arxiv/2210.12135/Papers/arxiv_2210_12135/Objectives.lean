module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marshall Mueller, Shuchin Aeron, James M.
   Murphy, Abiy Tasissa, "Geometric Sparse Coding in Wasserstein Space", arXiv:2210.12135 (v1),
   https://arxiv.org/abs/2210.12135. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.OptimalTransport.BarycentricCoding.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# GeoSWDL Objectives, Softmax Change of Variables, and Wasserstein K-Means

This module formalizes the foundational variational objectives, parameterizations, and asymptotic
connections from Sections 1–3 of Marshall Mueller, Shuchin Aeron, James M. Murphy, and Abiy
Tasissa, *"Geometric Sparse Coding in Wasserstein Space"* (`arXiv:2210.12135v1`):

1. **Probability simplex and softmax change of variables** (`simplex`, `softmaxCoV`,
   `softmaxCoVRows`): the discrete probability simplex $\Delta^m \subset \mathbb{R}^m$ and the
   row-wise softmax parameterization $\mathrm{CoV}(\mathbf{X})$, including positivity, strict upper
   bound below `1` for $m \ge 2$, simplex membership, translation invariance, and surjectivity onto
   the strictly positive simplex interior.
2. **Squared 2-Wasserstein distance and barycenters** (`w2Sq`, `IsBary`, `bary`): the squared
   quadratic Wasserstein distance $W_2^2(\mu, \nu)$ (`eq:W2`) and the Euclidean 2-Wasserstein
   barycenter operator $\mathrm{Bary}(\mathcal{D}, \boldsymbol{\lambda})$ (`eq:barycenter`),
   together with metric properties, vertex evaluation, and Agueh–Carlier uniqueness under active
   absolute continuity.
3. **WDL loss, geometric sparse regularizer, and GeoSWDL objective** (`wdlLoss`, `wdlLossOf`,
   `geomSparseReg`, `geoswdlObj`, `geoswdlVal`): the unregularized Wasserstein dictionary learning
   objective (`eq:WDL`), the geometric sparse regularizer
   $\mathcal{R}(\mathcal{D}, \mathbf{\Lambda})$ (`eqn:R`) summing
   $\Lambda_{ij} W_2^2(\mathcal{D}_j, \mu_i)$, and the GeoSWDL objective (`eqn:GWDL`) with
   regularization parameter $\rho \ge 0$.
4. **Connection with Wasserstein $K$-means**: binary assignment matrices (`IsBinaryAssignment`),
   the Wasserstein $K$-means objective (`wassersteinKMeansObj`), exact minimization over simplex
   weights at nearest dictionary atoms (`minNearestAtomCost_le_geomSparseReg`,
   `exists_isBinaryAssignment_geomSparseReg_eq`), uniqueness under strict nearest-neighbor
   separation (`unique_minimizer_geomSparseReg_of_unique_nearest`,
   `unique_isMinOn_geomSparseReg_of_unique_nearest`), and asymptotic convergence of
   $\rho^{-1} \mathcal{F}_\rho$ to the infimal Wasserstein $K$-means value as $\rho \to \infty$
   (`tendsto_inv_rho_mul_geoswdlObj`, `tendsto_inv_rho_mul_geoswdlVal`).
5. **Non-vacuity sanity check**: explicit `Fin 2` / $\mathbb{R}^1$ instantiation
   (`exists_fin2_r1_geoswdl_benchmark`) verifying joint consistency and exact evaluations.

## Main declarations

- `Papers.«arxiv-2210.12135».simplex`, `Papers.«arxiv-2210.12135».simplex_def`,
  `Papers.«arxiv-2210.12135».mem_simplex_iff`, `Papers.«arxiv-2210.12135».simplex_nonempty`,
  `Papers.«arxiv-2210.12135».softmaxCoV`, `Papers.«arxiv-2210.12135».softmaxCoV_def`,
  `Papers.«arxiv-2210.12135».softmaxCoV_apply`, `Papers.«arxiv-2210.12135».softmaxCoVRows`,
  `Papers.«arxiv-2210.12135».softmaxCoVRows_def`,
  `Papers.«arxiv-2210.12135».softmaxCoVRows_apply`,
  `Papers.«arxiv-2210.12135».softmaxCoVRows_row`,
  `Papers.«arxiv-2210.12135».softmaxCoV_pos`, `Papers.«arxiv-2210.12135».softmaxCoV_lt_one`,
  `Papers.«arxiv-2210.12135».softmaxCoV_mem_simplex`,
  `Papers.«arxiv-2210.12135».softmaxCoVRows_mem_simplex`,
  `Papers.«arxiv-2210.12135».softmaxCoV_add_const`,
  `Papers.«arxiv-2210.12135».exists_softmaxCoV_eq_of_mem_simplex_pos`.
- `Papers.«arxiv-2210.12135».w2Sq`, `Papers.«arxiv-2210.12135».w2Sq_def`,
  `Papers.«arxiv-2210.12135».w2Sq_nonneg`, `Papers.«arxiv-2210.12135».w2Sq_self`,
  `Papers.«arxiv-2210.12135».w2Sq_comm`, `Papers.«arxiv-2210.12135».w2Sq_eq_zero_iff`,
  `Papers.«arxiv-2210.12135».sqrt_w2Sq_triangle_of_ne_top`,
  `Papers.«arxiv-2210.12135».sqrt_w2Sq_triangle`,
  `Papers.«arxiv-2210.12135».w2SqP2`, `Papers.«arxiv-2210.12135».w2SqP2_eq_w2Sq`,
  `Papers.«arxiv-2210.12135».IsBary`, `Papers.«arxiv-2210.12135».isBary_def`,
  `Papers.«arxiv-2210.12135».isBary_iff`, `Papers.«arxiv-2210.12135».bary`,
  `Papers.«arxiv-2210.12135».bary_def`, `Papers.«arxiv-2210.12135».bary_isBary`,
  `Papers.«arxiv-2210.12135».isBary_iff_eq_bary`, `Papers.«arxiv-2210.12135».bary_single`.
- `Papers.«arxiv-2210.12135».wdlLoss`, `Papers.«arxiv-2210.12135».wdlLoss_def`,
  `Papers.«arxiv-2210.12135».wdlLoss_nonneg`, `Papers.«arxiv-2210.12135».wdlLossOf`,
  `Papers.«arxiv-2210.12135».wdlLossOf_def`, `Papers.«arxiv-2210.12135».wdlLossOf_eq_wdlLoss`,
  `Papers.«arxiv-2210.12135».geomSparseReg`, `Papers.«arxiv-2210.12135».geomSparseReg_def`,
  `Papers.«arxiv-2210.12135».geomSparseReg_nonneg`, `Papers.«arxiv-2210.12135».geoswdlObj`,
  `Papers.«arxiv-2210.12135».geoswdlObj_def`, `Papers.«arxiv-2210.12135».geoswdlObj_nonneg`,
  `Papers.«arxiv-2210.12135».geoswdlObj_zero`, `Papers.«arxiv-2210.12135».geoswdlObjSet`,
  `Papers.«arxiv-2210.12135».geoswdlObjSet_def`, `Papers.«arxiv-2210.12135».geoswdlVal`,
  `Papers.«arxiv-2210.12135».geoswdlVal_def`, `Papers.«arxiv-2210.12135».geoswdlVal_bddBelow`,
  `Papers.«arxiv-2210.12135».geoswdlVal_nonempty`, `Papers.«arxiv-2210.12135».geoswdlVal_le`,
  `Papers.«arxiv-2210.12135».geoswdlVal_nonneg`.
- `Papers.«arxiv-2210.12135».IsBinaryAssignment`,
  `Papers.«arxiv-2210.12135».isBinaryAssignment_def`,
  `Papers.«arxiv-2210.12135».isBinaryAssignment_iff`,
  `Papers.«arxiv-2210.12135».IsBinaryAssignment.nonneg`,
  `Papers.«arxiv-2210.12135».IsBinaryAssignment.sum_eq_one`,
  `Papers.«arxiv-2210.12135».IsBinaryAssignment.mem_simplex`,
  `Papers.«arxiv-2210.12135».wassersteinKMeansObj`,
  `Papers.«arxiv-2210.12135».wassersteinKMeansObj_def`,
  `Papers.«arxiv-2210.12135».wassersteinKMeansObj_eq_geomSparseReg`,
  `Papers.«arxiv-2210.12135».minNearestAtomCost`,
  `Papers.«arxiv-2210.12135».minNearestAtomCost_def`,
  `Papers.«arxiv-2210.12135».minNearestAtomCost_le_geomSparseReg`,
  `Papers.«arxiv-2210.12135».exists_isBinaryAssignment_geomSparseReg_eq`,
  `Papers.«arxiv-2210.12135».unique_minimizer_geomSparseReg_of_unique_nearest`,
  `Papers.«arxiv-2210.12135».unique_isMinOn_geomSparseReg_of_unique_nearest`,
  `Papers.«arxiv-2210.12135».tendsto_inv_rho_mul_geoswdlObj`,
  `Papers.«arxiv-2210.12135».wassersteinKMeansObjSet`,
  `Papers.«arxiv-2210.12135».wassersteinKMeansObjSet_def`,
  `Papers.«arxiv-2210.12135».wassersteinKMeansVal`,
  `Papers.«arxiv-2210.12135».wassersteinKMeansVal_def`,
  `Papers.«arxiv-2210.12135».wassersteinKMeansVal_bddBelow`,
  `Papers.«arxiv-2210.12135».wassersteinKMeansVal_nonempty`,
  `Papers.«arxiv-2210.12135».wassersteinKMeansVal_le`,
  `Papers.«arxiv-2210.12135».wassersteinKMeansVal_nonneg`,
  `Papers.«arxiv-2210.12135».wassersteinKMeansVal_le_inv_rho_mul_geoswdlVal`,
  `Papers.«arxiv-2210.12135».tendsto_inv_rho_mul_geoswdlVal`.
- `Papers.«arxiv-2210.12135».exists_fin2_r1_geoswdl_benchmark`.

## Source correspondence

- `arxiv.tex`, Sections 1–3.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2210_12135

/-! ### 1. Probability Simplex and Softmax Change of Variables -/

section Softmax

/-- The discrete probability simplex $\Delta^m \subset \mathbb{R}^m$ consisting of vectors with
nonnegative coordinates summing to `1`. -/
def simplex (m : ℕ) : Set (Fin m → ℝ) :=
  {x | MeasureTheory.IsSimplexWeight x}

/-- Definitional unfolding of `Papers.«arxiv-2210.12135».simplex`. -/
theorem simplex_def (m : ℕ) : simplex m = {x | MeasureTheory.IsSimplexWeight x} :=
  rfl

/-- Characterization of membership in `Papers.«arxiv-2210.12135».simplex`. -/
@[simp]
theorem mem_simplex_iff {m : ℕ} {x : Fin m → ℝ} :
    x ∈ simplex m ↔ MeasureTheory.IsSimplexWeight x :=
  Iff.rfl

/-- When $1 \le m$, the probability simplex `simplex m` is nonempty. -/
theorem simplex_nonempty {m : ℕ} (hm : 1 ≤ m) : (simplex m).Nonempty :=
  ⟨fun j ↦ if j = ⟨0, hm⟩ then 1 else 0, MeasureTheory.isSimplexWeight_single ⟨0, hm⟩⟩

/-- The softmax change-of-variables map $\mathrm{CoV}(x)_j = \exp(x_j) / \sum_l \exp(x_l)$. -/
def softmaxCoV {m : ℕ} (x : Fin m → ℝ) : Fin m → ℝ :=
  fun j ↦ Real.exp (x j) / ∑ l, Real.exp (x l)

/-- Definitional unfolding of `Papers.«arxiv-2210.12135».softmaxCoV`. -/
theorem softmaxCoV_def {m : ℕ} (x : Fin m → ℝ) :
    softmaxCoV x = fun j ↦ Real.exp (x j) / ∑ l, Real.exp (x l) :=
  rfl

/-- Coordinate evaluation of `Papers.«arxiv-2210.12135».softmaxCoV`. -/
@[simp]
theorem softmaxCoV_apply {m : ℕ} (x : Fin m → ℝ) (j : Fin m) :
    softmaxCoV x j = Real.exp (x j) / ∑ l, Real.exp (x l) :=
  rfl

/-- Row-wise softmax change-of-variables $\mathrm{CoV}(\mathbf{X})$ on a matrix
$\mathbf{X} \in \mathbb{R}^{n \times m}$. -/
def softmaxCoVRows {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ) : Matrix (Fin n) (Fin m) ℝ :=
  Matrix.of fun i j ↦ softmaxCoV (X i) j

/-- Definitional unfolding of `Papers.«arxiv-2210.12135».softmaxCoVRows`. -/
theorem softmaxCoVRows_def {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ) :
    softmaxCoVRows X = Matrix.of fun i j ↦ softmaxCoV (X i) j :=
  rfl

/-- Entrywise evaluation of `Papers.«arxiv-2210.12135».softmaxCoVRows`. -/
@[simp]
theorem softmaxCoVRows_apply {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ) (i : Fin n) (j : Fin m) :
    softmaxCoVRows X i j = softmaxCoV (X i) j :=
  rfl

/-- Row evaluation of `Papers.«arxiv-2210.12135».softmaxCoVRows`. -/
theorem softmaxCoVRows_row {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ) (i : Fin n) :
    softmaxCoVRows X i = softmaxCoV (X i) :=
  rfl

private theorem sum_exp_pos {m : ℕ} (hm : 1 ≤ m) (x : Fin m → ℝ) :
    0 < ∑ l, Real.exp (x l) :=
  Finset.sum_pos (fun l _ ↦ Real.exp_pos (x l)) ⟨⟨0, hm⟩, Finset.mem_univ _⟩

/-- When $1 \le m$, every coordinate of `softmaxCoV x` is strictly positive. -/
theorem softmaxCoV_pos {m : ℕ} (hm : 1 ≤ m) (x : Fin m → ℝ) (j : Fin m) :
    0 < softmaxCoV x j :=
  div_pos (Real.exp_pos (x j)) (sum_exp_pos hm x)

/-- When $1 \le m$, `softmaxCoV x` belongs to the probability simplex `simplex m`. -/
theorem softmaxCoV_mem_simplex {m : ℕ} (hm : 1 ≤ m) (x : Fin m → ℝ) :
    softmaxCoV x ∈ simplex m := by
  rw [mem_simplex_iff, MeasureTheory.isSimplexWeight_iff]
  refine ⟨fun j ↦ (softmaxCoV_pos hm x j).le, ?_⟩
  simp only [softmaxCoV_apply, ← Finset.sum_div]
  exact div_self (sum_exp_pos hm x).ne'

/-- When $2 \le m$, every coordinate of `softmaxCoV x` is strictly less than `1`. -/
theorem softmaxCoV_lt_one {m : ℕ} (hm : 2 ≤ m) (x : Fin m → ℝ) (j : Fin m) :
    softmaxCoV x j < 1 := by
  have hm1 : 1 ≤ m := by omega
  have hsum : ∑ l, softmaxCoV x l = 1 :=
    (mem_simplex_iff.1 (softmaxCoV_mem_simplex hm1 x)).sum_eq_one
  obtain ⟨l, hl⟩ : ∃ l : Fin m, l ≠ j := by
    by_cases hj : j.val = 0
    · exact ⟨⟨1, hm⟩, fun h ↦ by simp [Fin.ext_iff, hj] at h⟩
    · exact ⟨⟨0, hm1⟩, fun h ↦ hj (congrArg Fin.val h).symm⟩
  have hle : softmaxCoV x j + softmaxCoV x l ≤ ∑ k, softmaxCoV x k := by
    rw [← Finset.add_sum_erase Finset.univ (softmaxCoV x) (Finset.mem_univ j)]
    exact add_le_add le_rfl
      (Finset.single_le_sum (fun k _ ↦ (softmaxCoV_pos hm1 x k).le)
        (Finset.mem_erase.2 ⟨hl, Finset.mem_univ l⟩))
  linarith [softmaxCoV_pos hm1 x l]

/-- When $1 \le m$, every row of `softmaxCoVRows X` belongs to `simplex m`. -/
theorem softmaxCoVRows_mem_simplex {n m : ℕ} (hm : 1 ≤ m) (X : Matrix (Fin n) (Fin m) ℝ)
    (i : Fin n) : softmaxCoVRows X i ∈ simplex m :=
  softmaxCoV_mem_simplex hm (X i)

/-- Adding a constant to every coordinate leaves `softmaxCoV` invariant. -/
theorem softmaxCoV_add_const {m : ℕ} (x : Fin m → ℝ) (c : ℝ) :
    softmaxCoV (fun j ↦ x j + c) = softmaxCoV x := by
  ext j
  simp only [softmaxCoV_apply, Real.exp_add, ← Finset.sum_mul]
  exact mul_div_mul_right _ _ (Real.exp_pos c).ne'

/-- Every strictly positive vector in `simplex m` lies in the image of `softmaxCoV`, witnessed
by taking coordinatewise logarithms. -/
theorem exists_softmaxCoV_eq_of_mem_simplex_pos {m : ℕ} {p : Fin m → ℝ}
    (hp : p ∈ simplex m) (hp_pos : ∀ j, 0 < p j) :
    ∃ x : Fin m → ℝ, softmaxCoV x = p := by
  refine ⟨fun j ↦ Real.log (p j), ?_⟩
  ext j
  have hexp : ∀ l, Real.exp (Real.log (p l)) = p l := fun l ↦ Real.exp_log (hp_pos l)
  simp only [softmaxCoV_apply, hexp, (mem_simplex_iff.1 hp).sum_eq_one, div_one]

end Softmax

/-! ### 2. Squared 2-Wasserstein Distance and Barycenter Operator -/

section WassersteinAndBarycenter

/-- The squared quadratic Wasserstein distance $W_2^2(\mu, \nu)$ on $\mathbb{R}^d$. -/
def w2Sq {d : ℕ} (μ ν : Measure (EuclideanSpace ℝ (Fin d))) : ℝ :=
  (TauCeti.wassersteinEDist 2 μ ν).toReal ^ 2

/-- Definitional unfolding of `Papers.«arxiv-2210.12135».w2Sq`. -/
theorem w2Sq_def {d : ℕ} (μ ν : Measure (EuclideanSpace ℝ (Fin d))) :
    w2Sq μ ν = (TauCeti.wassersteinEDist 2 μ ν).toReal ^ 2 :=
  rfl

/-- The squared 2-Wasserstein distance is nonnegative. -/
theorem w2Sq_nonneg {d : ℕ} (μ ν : Measure (EuclideanSpace ℝ (Fin d))) :
    0 ≤ w2Sq μ ν :=
  sq_nonneg _

/-- The squared 2-Wasserstein distance from a measure to itself vanishes. -/
@[simp]
theorem w2Sq_self {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    w2Sq μ μ = 0 := by
  simp [w2Sq]

/-- Symmetry of the squared 2-Wasserstein distance. -/
theorem w2Sq_comm {d : ℕ} (μ ν : Measure (EuclideanSpace ℝ (Fin d))) :
    w2Sq μ ν = w2Sq ν μ := by
  rw [w2Sq, w2Sq, TauCeti.wassersteinEDist_comm measurable_edist]

/-- Between probability measures with finite second moments, `w2Sq μ ν = 0` if and only if
`μ = ν`. -/
theorem w2Sq_eq_zero_iff {d : ℕ} {μ ν : Measure (EuclideanSpace ℝ (Fin d))}
    [MeasureTheory.IsProbabilityMeasure μ] [MeasureTheory.IsProbabilityMeasure ν]
    (hμ2 : TauCeti.HasFiniteMoment 2 μ) (hν2 : TauCeti.HasFiniteMoment 2 ν) :
    w2Sq μ ν = 0 ↔ μ = ν := by
  have hfin : TauCeti.wassersteinEDist 2 μ ν ≠ ∞ :=
    (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment
      measurable_edist hμ2).1 hν2
  rw [w2Sq_def, sq_eq_zero_iff, ENNReal.toReal_eq_zero_iff, or_iff_left hfin]
  exact TauCeti.wassersteinEDist_eq_zero_iff two_ne_zero ENNReal.ofNat_ne_top μ ν

/-- Triangle inequality for $\sqrt{W_2^2}$ when the intermediate distances are finite. -/
theorem sqrt_w2Sq_triangle_of_ne_top {d : ℕ}
    (μ ν ρ : Measure (EuclideanSpace ℝ (Fin d))) [MeasureTheory.IsProbabilityMeasure ν]
    (hμν : TauCeti.wassersteinEDist 2 μ ν ≠ ∞)
    (hνρ : TauCeti.wassersteinEDist 2 ν ρ ≠ ∞) :
    √(w2Sq μ ρ) ≤ √(w2Sq μ ν) + √(w2Sq ν ρ) := by
  simp only [w2Sq_def, Real.sqrt_sq ENNReal.toReal_nonneg]
  have htri : TauCeti.wassersteinEDist 2 μ ρ ≤
      TauCeti.wassersteinEDist 2 μ ν + TauCeti.wassersteinEDist 2 ν ρ :=
    TauCeti.wassersteinEDist_triangle measurable_edist one_le_two μ ν ρ
  rw [← ENNReal.toReal_add hμν hνρ]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hμν, hνρ⟩) htri

/-- Triangle inequality for $\sqrt{W_2^2}$ on probability measures with finite second moments. -/
theorem sqrt_w2Sq_triangle {d : ℕ} (μ ν ρ : Measure (EuclideanSpace ℝ (Fin d)))
    [MeasureTheory.IsProbabilityMeasure μ] [MeasureTheory.IsProbabilityMeasure ν]
    [MeasureTheory.IsProbabilityMeasure ρ]
    (hμ2 : TauCeti.HasFiniteMoment 2 μ) (hν2 : TauCeti.HasFiniteMoment 2 ν)
    (hρ2 : TauCeti.HasFiniteMoment 2 ρ) :
    √(w2Sq μ ρ) ≤ √(w2Sq μ ν) + √(w2Sq ν ρ) :=
  sqrt_w2Sq_triangle_of_ne_top μ ν ρ
    ((TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment
      measurable_edist hμ2).1 hν2)
    ((TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment
      measurable_edist hν2).1 hρ2)

/-- Relation asserting that `μ` is a quadratic Wasserstein barycenter of the dictionary `D` with
weights `lam`. -/
def IsBary {d m : ℕ} (D : Fin m → Measure (EuclideanSpace ℝ (Fin d)))
    (lam : Fin m → ℝ) (μ : Measure (EuclideanSpace ℝ (Fin d))) : Prop :=
  MeasureTheory.IsWassersteinBarycenter D lam μ

/-- Definitional unfolding of `Papers.«arxiv-2210.12135».IsBary`. -/
theorem isBary_def {d m : ℕ} (D : Fin m → Measure (EuclideanSpace ℝ (Fin d)))
    (lam : Fin m → ℝ) (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    IsBary D lam μ = MeasureTheory.IsWassersteinBarycenter D lam μ :=
  rfl

/-- Characterization of `Papers.«arxiv-2210.12135».IsBary`. -/
@[simp, grind =]
theorem isBary_iff {d m : ℕ} {D : Fin m → Measure (EuclideanSpace ℝ (Fin d))}
    {lam : Fin m → ℝ} {μ : Measure (EuclideanSpace ℝ (Fin d))} :
    IsBary D lam μ ↔ MeasureTheory.IsWassersteinBarycenter D lam μ :=
  Iff.rfl

/-- Noncomputable Euclidean 2-Wasserstein barycenter operator $\mathrm{Bary}(D, \lambda)$. -/
def bary {d m : ℕ} (D : Fin m → Measure (EuclideanSpace ℝ (Fin d))) (lam : Fin m → ℝ)
    (hD : ∀ j, MeasureTheory.IsProbabilityMeasure (D j) ∧ TauCeti.HasFiniteMoment 2 (D j))
    (hlam : lam ∈ simplex m) : Measure (EuclideanSpace ℝ (Fin d)) :=
  MeasureTheory.wassersteinBarycenter D lam hD hlam

/-- Definitional unfolding of `Papers.«arxiv-2210.12135».bary`. -/
theorem bary_def {d m : ℕ} (D : Fin m → Measure (EuclideanSpace ℝ (Fin d))) (lam : Fin m → ℝ)
    (hD : ∀ j, MeasureTheory.IsProbabilityMeasure (D j) ∧ TauCeti.HasFiniteMoment 2 (D j))
    (hlam : lam ∈ simplex m) :
    bary D lam hD hlam = MeasureTheory.wassersteinBarycenter D lam hD hlam :=
  rfl

/-- The measure `bary D lam hD hlam` satisfies `IsBary D lam`. -/
theorem bary_isBary {d m : ℕ} (D : Fin m → Measure (EuclideanSpace ℝ (Fin d))) (lam : Fin m → ℝ)
    (hD : ∀ j, MeasureTheory.IsProbabilityMeasure (D j) ∧ TauCeti.HasFiniteMoment 2 (D j))
    (hlam : lam ∈ simplex m) :
    IsBary D lam (bary D lam hD hlam) :=
  MeasureTheory.isWassersteinBarycenter_wassersteinBarycenter D lam hD hlam

/-- When at least one positively weighted dictionary atom is absolutely continuous with respect
to Lebesgue measure, `IsBary D lam μ` holds if and only if `μ = bary D lam hD hlam`. -/
theorem isBary_iff_eq_bary {d m : ℕ}
    {D : Fin m → Measure (EuclideanSpace ℝ (Fin d))} {lam : Fin m → ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hD : ∀ j, MeasureTheory.IsProbabilityMeasure (D j) ∧ TauCeti.HasFiniteMoment 2 (D j))
    (hlam : lam ∈ simplex m)
    (hac : ∃ j₀, 0 < lam j₀ ∧ D j₀ ≪ MeasureTheory.volume) :
    IsBary D lam μ ↔ μ = bary D lam hD hlam :=
  ⟨fun h ↦ MeasureTheory.unique_isWassersteinBarycenter h (bary_isBary D lam hD hlam) hac,
    fun h ↦ h ▸ bary_isBary D lam hD hlam⟩

/-- At a simplex vertex (`lam j₀ = 1`), `bary D lam hD hlam` equals the atom `D j₀`. -/
theorem bary_single {d m : ℕ}
    (D : Fin m → Measure (EuclideanSpace ℝ (Fin d))) (lam : Fin m → ℝ)
    (hD : ∀ j, MeasureTheory.IsProbabilityMeasure (D j) ∧ TauCeti.HasFiniteMoment 2 (D j))
    (hlam : lam ∈ simplex m) {j₀ : Fin m} (hj₀ : lam j₀ = 1) :
    bary D lam hD hlam = D j₀ :=
  (MeasureTheory.isWassersteinBarycenter_single hD hlam hj₀).1 (bary_isBary D lam hD hlam)

/-- The squared $2$-Wasserstein distance between two finite-second-moment probability measures on
$\mathbb{R}^d$, evaluated via the canonical metric on `TauCeti.WassersteinSpace 2`. -/
def w2SqP2 {d : ℕ} {μ ν : Measure (EuclideanSpace ℝ (Fin d))}
    (hμ : MeasureTheory.IsProbabilityMeasure μ ∧ TauCeti.HasFiniteMoment 2 μ)
    (hν : MeasureTheory.IsProbabilityMeasure ν ∧ TauCeti.HasFiniteMoment 2 ν) : ℝ :=
  dist (TauCeti.WassersteinSpace.mk ⟨μ, hμ.1⟩ hμ.2)
    (TauCeti.WassersteinSpace.mk ⟨ν, hν.1⟩ hν.2) ^ 2

/-- On finite-second-moment probability measures, `w2SqP2` agrees with `w2Sq`. -/
theorem w2SqP2_eq_w2Sq {d : ℕ} {μ ν : Measure (EuclideanSpace ℝ (Fin d))}
    (hμ : MeasureTheory.IsProbabilityMeasure μ ∧ TauCeti.HasFiniteMoment 2 μ)
    (hν : MeasureTheory.IsProbabilityMeasure ν ∧ TauCeti.HasFiniteMoment 2 ν) :
    w2SqP2 hμ hν = w2Sq μ ν := by
  have h1 : ((TauCeti.WassersteinSpace.mk ⟨μ, hμ.1⟩ hμ.2 :
      ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) : Measure (EuclideanSpace ℝ (Fin d))) = μ :=
    (congrArg ProbabilityMeasure.toMeasure (TauCeti.WassersteinSpace.coe_mk ⟨μ, hμ.1⟩ hμ.2)).trans
      (ProbabilityMeasure.coe_mk μ hμ.1)
  have h2 : ((TauCeti.WassersteinSpace.mk ⟨ν, hν.1⟩ hν.2 :
      ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) : Measure (EuclideanSpace ℝ (Fin d))) = ν :=
    (congrArg ProbabilityMeasure.toMeasure (TauCeti.WassersteinSpace.coe_mk ⟨ν, hν.1⟩ hν.2)).trans
      (ProbabilityMeasure.coe_mk ν hν.1)
  rw [w2SqP2, w2Sq, TauCeti.WassersteinSpace.dist_def, h1, h2]

end WassersteinAndBarycenter

/-! ### 3. WDL Loss, Geometric Sparse Regularizer, and GeoSWDL Objective -/

section Objectives

/-- The unregularized Wasserstein dictionary learning (WDL) reconstruction loss
$\sum_{i=1}^n W_2^2(\mathrm{Bary}(\mathcal{D}, \boldsymbol{\lambda}_i), \mu_i)$ on
finite-second-moment probability measures. -/
def wdlLoss {d n m : ℕ} (D : Fin m → Measure (EuclideanSpace ℝ (Fin d)))
    (Lam : Fin n → Fin m → ℝ) (mu : Fin n → Measure (EuclideanSpace ℝ (Fin d)))
    (hD : ∀ j, MeasureTheory.IsProbabilityMeasure (D j) ∧ TauCeti.HasFiniteMoment 2 (D j))
    (hLam : ∀ i, Lam i ∈ simplex m)
    (hmu : ∀ i, MeasureTheory.IsProbabilityMeasure (mu i) ∧ TauCeti.HasFiniteMoment 2 (mu i)) :
    ℝ :=
  ∑ i, w2SqP2
    ⟨(bary_isBary D (Lam i) hD (hLam i)).isProbabilityMeasure,
      (bary_isBary D (Lam i) hD (hLam i)).hasFiniteMoment⟩ (hmu i)

/-- Explicit `w2Sq` expansion of `Papers.«arxiv-2210.12135».wdlLoss`. -/
theorem wdlLoss_def {d n m : ℕ} (D : Fin m → Measure (EuclideanSpace ℝ (Fin d)))
    (Lam : Fin n → Fin m → ℝ) (mu : Fin n → Measure (EuclideanSpace ℝ (Fin d)))
    (hD : ∀ j, MeasureTheory.IsProbabilityMeasure (D j) ∧ TauCeti.HasFiniteMoment 2 (D j))
    (hLam : ∀ i, Lam i ∈ simplex m)
    (hmu : ∀ i, MeasureTheory.IsProbabilityMeasure (mu i) ∧ TauCeti.HasFiniteMoment 2 (mu i)) :
    wdlLoss D Lam mu hD hLam hmu = ∑ i, w2Sq (bary D (Lam i) hD (hLam i)) (mu i) :=
  Finset.sum_congr rfl fun _ _ ↦ w2SqP2_eq_w2Sq _ _

/-- Nonnegativity of the WDL reconstruction loss. -/
theorem wdlLoss_nonneg {d n m : ℕ} (D : Fin m → Measure (EuclideanSpace ℝ (Fin d)))
    (Lam : Fin n → Fin m → ℝ) (mu : Fin n → Measure (EuclideanSpace ℝ (Fin d)))
    (hD : ∀ j, MeasureTheory.IsProbabilityMeasure (D j) ∧ TauCeti.HasFiniteMoment 2 (D j))
    (hLam : ∀ i, Lam i ∈ simplex m)
    (hmu : ∀ i, MeasureTheory.IsProbabilityMeasure (mu i) ∧ TauCeti.HasFiniteMoment 2 (mu i)) :
    0 ≤ wdlLoss D Lam mu hD hLam hmu := by
  rw [wdlLoss_def]
  exact Finset.sum_nonneg fun _ _ ↦ w2Sq_nonneg _ _

/-- Relation-based WDL reconstruction loss evaluated on an explicit family `baryAtoms` of
finite-second-moment barycenter candidates. -/
def wdlLossOf {d n : ℕ} (mu : Fin n → Measure (EuclideanSpace ℝ (Fin d)))
    (baryAtoms : Fin n → Measure (EuclideanSpace ℝ (Fin d)))
    (hmu : ∀ i, MeasureTheory.IsProbabilityMeasure (mu i) ∧ TauCeti.HasFiniteMoment 2 (mu i))
    (hbaryAtoms : ∀ i, MeasureTheory.IsProbabilityMeasure (baryAtoms i) ∧
      TauCeti.HasFiniteMoment 2 (baryAtoms i)) : ℝ :=
  ∑ i, w2SqP2 (hbaryAtoms i) (hmu i)

/-- Explicit `w2Sq` expansion of `Papers.«arxiv-2210.12135».wdlLossOf`. -/
theorem wdlLossOf_def {d n : ℕ} (mu : Fin n → Measure (EuclideanSpace ℝ (Fin d)))
    (baryAtoms : Fin n → Measure (EuclideanSpace ℝ (Fin d)))
    (hmu : ∀ i, MeasureTheory.IsProbabilityMeasure (mu i) ∧ TauCeti.HasFiniteMoment 2 (mu i))
    (hbaryAtoms : ∀ i, MeasureTheory.IsProbabilityMeasure (baryAtoms i) ∧
      TauCeti.HasFiniteMoment 2 (baryAtoms i)) :
    wdlLossOf mu baryAtoms hmu hbaryAtoms = ∑ i, w2Sq (baryAtoms i) (mu i) :=
  Finset.sum_congr rfl fun _ _ ↦ w2SqP2_eq_w2Sq _ _

/-- When each observation has an active atom that is absolutely continuous with respect to Lebesgue
measure, `wdlLossOf` coincides with `wdlLoss`. -/
theorem wdlLossOf_eq_wdlLoss {d n m : ℕ}
    {D : Fin m → Measure (EuclideanSpace ℝ (Fin d))}
    {Lam : Fin n → Fin m → ℝ} {mu : Fin n → Measure (EuclideanSpace ℝ (Fin d))}
    {baryAtoms : Fin n → Measure (EuclideanSpace ℝ (Fin d))}
    (hbary : ∀ i, IsBary D (Lam i) (baryAtoms i))
    (hD : ∀ j, MeasureTheory.IsProbabilityMeasure (D j) ∧ TauCeti.HasFiniteMoment 2 (D j))
    (hLam : ∀ i, Lam i ∈ simplex m)
    (hmu : ∀ i, MeasureTheory.IsProbabilityMeasure (mu i) ∧ TauCeti.HasFiniteMoment 2 (mu i))
    (hac : ∀ i, ∃ j₀, 0 < Lam i j₀ ∧ D j₀ ≪ MeasureTheory.volume) :
    wdlLossOf mu baryAtoms hmu
      (fun i ↦ ⟨(hbary i).isProbabilityMeasure, (hbary i).hasFiniteMoment⟩) =
      wdlLoss D Lam mu hD hLam hmu := by
  rw [wdlLossOf_def, wdlLoss_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [(isBary_iff_eq_bary hD (hLam i) (hac i)).1 (hbary i)]

/-- The Wasserstein geometric sparse regularizer
$\mathcal{R}(\mathcal{D}, \mathbf{\Lambda}) =
\sum_{i=1}^n \sum_{j=1}^m \Lambda_{ij} W_2^2(\mathcal{D}_j, \mu_i)$ on finite-second-moment
probability measures. -/
def geomSparseReg {d n m : ℕ} (D : Fin m → Measure (EuclideanSpace ℝ (Fin d)))
    (Lam : Fin n → Fin m → ℝ) (mu : Fin n → Measure (EuclideanSpace ℝ (Fin d)))
    (hD : ∀ j, MeasureTheory.IsProbabilityMeasure (D j) ∧ TauCeti.HasFiniteMoment 2 (D j))
    (hmu : ∀ i, MeasureTheory.IsProbabilityMeasure (mu i) ∧ TauCeti.HasFiniteMoment 2 (mu i)) :
    ℝ :=
  ∑ i, ∑ j, Lam i j * w2SqP2 (hD j) (hmu i)

/-- Explicit `w2Sq` expansion of `Papers.«arxiv-2210.12135».geomSparseReg`. -/
theorem geomSparseReg_def {d n m : ℕ} (D : Fin m → Measure (EuclideanSpace ℝ (Fin d)))
    (Lam : Fin n → Fin m → ℝ) (mu : Fin n → Measure (EuclideanSpace ℝ (Fin d)))
    (hD : ∀ j, MeasureTheory.IsProbabilityMeasure (D j) ∧ TauCeti.HasFiniteMoment 2 (D j))
    (hmu : ∀ i, MeasureTheory.IsProbabilityMeasure (mu i) ∧ TauCeti.HasFiniteMoment 2 (mu i)) :
    geomSparseReg D Lam mu hD hmu = ∑ i, ∑ j, Lam i j * w2Sq (D j) (mu i) :=
  Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [w2SqP2_eq_w2Sq]

/-- Nonnegativity of `geomSparseReg` when all coefficient rows lie in `simplex m`. -/
theorem geomSparseReg_nonneg {d n m : ℕ} (D : Fin m → Measure (EuclideanSpace ℝ (Fin d)))
    (Lam : Fin n → Fin m → ℝ) (mu : Fin n → Measure (EuclideanSpace ℝ (Fin d)))
    (hD : ∀ j, MeasureTheory.IsProbabilityMeasure (D j) ∧ TauCeti.HasFiniteMoment 2 (D j))
    (hmu : ∀ i, MeasureTheory.IsProbabilityMeasure (mu i) ∧ TauCeti.HasFiniteMoment 2 (mu i))
    (hLam : ∀ i, Lam i ∈ simplex m) :
    0 ≤ geomSparseReg D Lam mu hD hmu := by
  rw [geomSparseReg_def]
  exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
    mul_nonneg ((mem_simplex_iff.1 (hLam i)).nonneg j) (w2Sq_nonneg _ _)

/-- The GeoSWDL objective function combining the WDL reconstruction loss and the scaled
geometric sparse regularizer with balance parameter `rho`. -/
def geoswdlObj {d n m : ℕ} (rho : ℝ) (D : Fin m → Measure (EuclideanSpace ℝ (Fin d)))
    (Lam : Fin n → Fin m → ℝ) (mu : Fin n → Measure (EuclideanSpace ℝ (Fin d)))
    (hD : ∀ j, MeasureTheory.IsProbabilityMeasure (D j) ∧ TauCeti.HasFiniteMoment 2 (D j))
    (hLam : ∀ i, Lam i ∈ simplex m)
    (hmu : ∀ i, MeasureTheory.IsProbabilityMeasure (mu i) ∧ TauCeti.HasFiniteMoment 2 (mu i)) :
    ℝ :=
  wdlLoss D Lam mu hD hLam hmu + rho * geomSparseReg D Lam mu hD hmu

/-- Definitional unfolding of `Papers.«arxiv-2210.12135».geoswdlObj`. -/
theorem geoswdlObj_def {d n m : ℕ} (rho : ℝ) (D : Fin m → Measure (EuclideanSpace ℝ (Fin d)))
    (Lam : Fin n → Fin m → ℝ) (mu : Fin n → Measure (EuclideanSpace ℝ (Fin d)))
    (hD : ∀ j, MeasureTheory.IsProbabilityMeasure (D j) ∧ TauCeti.HasFiniteMoment 2 (D j))
    (hLam : ∀ i, Lam i ∈ simplex m)
    (hmu : ∀ i, MeasureTheory.IsProbabilityMeasure (mu i) ∧ TauCeti.HasFiniteMoment 2 (mu i)) :
    geoswdlObj rho D Lam mu hD hLam hmu =
      wdlLoss D Lam mu hD hLam hmu + rho * geomSparseReg D Lam mu hD hmu :=
  rfl

/-- Nonnegativity of `geoswdlObj` when `0 ≤ rho`. -/
theorem geoswdlObj_nonneg {d n m : ℕ} {rho : ℝ} (hrho : 0 ≤ rho)
    (D : Fin m → Measure (EuclideanSpace ℝ (Fin d))) (Lam : Fin n → Fin m → ℝ)
    (mu : Fin n → Measure (EuclideanSpace ℝ (Fin d)))
    (hD : ∀ j, MeasureTheory.IsProbabilityMeasure (D j) ∧ TauCeti.HasFiniteMoment 2 (D j))
    (hLam : ∀ i, Lam i ∈ simplex m)
    (hmu : ∀ i, MeasureTheory.IsProbabilityMeasure (mu i) ∧ TauCeti.HasFiniteMoment 2 (mu i)) :
    0 ≤ geoswdlObj rho D Lam mu hD hLam hmu :=
  add_nonneg (wdlLoss_nonneg D Lam mu hD hLam hmu)
    (mul_nonneg hrho (geomSparseReg_nonneg D Lam mu hD hmu hLam))

/-- At `rho = 0`, `geoswdlObj` reduces to the unregularized WDL reconstruction loss. -/
@[simp]
theorem geoswdlObj_zero {d n m : ℕ}
    (D : Fin m → Measure (EuclideanSpace ℝ (Fin d))) (Lam : Fin n → Fin m → ℝ)
    (mu : Fin n → Measure (EuclideanSpace ℝ (Fin d)))
    (hD : ∀ j, MeasureTheory.IsProbabilityMeasure (D j) ∧ TauCeti.HasFiniteMoment 2 (D j))
    (hLam : ∀ i, Lam i ∈ simplex m)
    (hmu : ∀ i, MeasureTheory.IsProbabilityMeasure (mu i) ∧ TauCeti.HasFiniteMoment 2 (mu i)) :
    geoswdlObj 0 D Lam mu hD hLam hmu = wdlLoss D Lam mu hD hLam hmu := by
  simp [geoswdlObj]

/-- The set of all achievable `geoswdlObj` values over feasible dictionaries `D` (probability
measures with finite second moments) and simplex coefficient matrices `Lam`. -/
def geoswdlObjSet {d n : ℕ} (m : ℕ) (rho : ℝ)
    (mu : Fin n → Measure (EuclideanSpace ℝ (Fin d)))
    (hmu : ∀ i, MeasureTheory.IsProbabilityMeasure (mu i) ∧ TauCeti.HasFiniteMoment 2 (mu i)) :
    Set ℝ :=
  {v | ∃ (D : Fin m → Measure (EuclideanSpace ℝ (Fin d))) (Lam : Fin n → Fin m → ℝ)
    (hD : ∀ j, MeasureTheory.IsProbabilityMeasure (D j) ∧ TauCeti.HasFiniteMoment 2 (D j))
    (hLam : ∀ i, Lam i ∈ simplex m), v = geoswdlObj rho D Lam mu hD hLam hmu}

/-- Definitional unfolding of `Papers.«arxiv-2210.12135».geoswdlObjSet`. -/
theorem geoswdlObjSet_def {d n : ℕ} (m : ℕ) (rho : ℝ)
    (mu : Fin n → Measure (EuclideanSpace ℝ (Fin d)))
    (hmu : ∀ i, MeasureTheory.IsProbabilityMeasure (mu i) ∧ TauCeti.HasFiniteMoment 2 (mu i)) :
    geoswdlObjSet m rho mu hmu =
      {v | ∃ (D : Fin m → Measure (EuclideanSpace ℝ (Fin d))) (Lam : Fin n → Fin m → ℝ)
        (hD : ∀ j, MeasureTheory.IsProbabilityMeasure (D j) ∧ TauCeti.HasFiniteMoment 2 (D j))
        (hLam : ∀ i, Lam i ∈ simplex m), v = geoswdlObj rho D Lam mu hD hLam hmu} :=
  rfl

/-- The infimal GeoSWDL objective value over all feasible `m`-atom dictionaries and simplex
weights. -/
def geoswdlVal {d n : ℕ} (m : ℕ) (rho : ℝ)
    (mu : Fin n → Measure (EuclideanSpace ℝ (Fin d)))
    (hmu : ∀ i, MeasureTheory.IsProbabilityMeasure (mu i) ∧ TauCeti.HasFiniteMoment 2 (mu i)) :
    ℝ :=
  sInf (geoswdlObjSet m rho mu hmu)

/-- Definitional unfolding of `Papers.«arxiv-2210.12135».geoswdlVal`. -/
theorem geoswdlVal_def {d n : ℕ} (m : ℕ) (rho : ℝ)
    (mu : Fin n → Measure (EuclideanSpace ℝ (Fin d)))
    (hmu : ∀ i, MeasureTheory.IsProbabilityMeasure (mu i) ∧ TauCeti.HasFiniteMoment 2 (mu i)) :
    geoswdlVal m rho mu hmu = sInf (geoswdlObjSet m rho mu hmu) :=
  rfl

/-- When `0 ≤ rho`, the set of feasible GeoSWDL objective values is bounded below by `0`. -/
theorem geoswdlVal_bddBelow {d n m : ℕ} {rho : ℝ} (hrho : 0 ≤ rho)
    (mu : Fin n → Measure (EuclideanSpace ℝ (Fin d)))
    (hmu : ∀ i, MeasureTheory.IsProbabilityMeasure (mu i) ∧ TauCeti.HasFiniteMoment 2 (mu i)) :
    BddBelow (geoswdlObjSet m rho mu hmu) := by
  refine ⟨0, ?_⟩
  rintro v ⟨D, Lam, hD, hLam, rfl⟩
  exact geoswdlObj_nonneg hrho D Lam mu hD hLam hmu

/-- When `1 ≤ m`, the set of feasible GeoSWDL objective values is nonempty. -/
theorem geoswdlVal_nonempty {d n m : ℕ} (hm : 1 ≤ m) (rho : ℝ)
    (mu : Fin n → Measure (EuclideanSpace ℝ (Fin d)))
    (hmu : ∀ i, MeasureTheory.IsProbabilityMeasure (mu i) ∧ TauCeti.HasFiniteMoment 2 (mu i)) :
    (geoswdlObjSet m rho mu hmu).Nonempty := by
  let D : Fin m → Measure (EuclideanSpace ℝ (Fin d)) := fun _ ↦ Measure.dirac 0
  let Lam : Fin n → Fin m → ℝ := fun _ j ↦ if j.val = 0 then 1 else 0
  have hD : ∀ j, MeasureTheory.IsProbabilityMeasure (D j) ∧ TauCeti.HasFiniteMoment 2 (D j) :=
    fun _ ↦ ⟨inferInstance, TauCeti.hasFiniteMoment_dirac 2 0⟩
  have hLam : ∀ i, Lam i ∈ simplex m := by
    intro i
    rw [mem_simplex_iff]
    convert MeasureTheory.isSimplexWeight_single (⟨0, hm⟩ : Fin m) using 2 with j
    simp [Lam, Fin.ext_iff]
  exact ⟨geoswdlObj rho D Lam mu hD hLam hmu, D, Lam, hD, hLam, rfl⟩

/-- Every feasible `(D, Lam)` upper-bounds `geoswdlVal m rho mu hmu` when `0 ≤ rho`. -/
theorem geoswdlVal_le {d n m : ℕ} {rho : ℝ} (hrho : 0 ≤ rho)
    (D : Fin m → Measure (EuclideanSpace ℝ (Fin d))) (Lam : Fin n → Fin m → ℝ)
    (mu : Fin n → Measure (EuclideanSpace ℝ (Fin d)))
    (hD : ∀ j, MeasureTheory.IsProbabilityMeasure (D j) ∧ TauCeti.HasFiniteMoment 2 (D j))
    (hLam : ∀ i, Lam i ∈ simplex m)
    (hmu : ∀ i, MeasureTheory.IsProbabilityMeasure (mu i) ∧ TauCeti.HasFiniteMoment 2 (mu i)) :
    geoswdlVal m rho mu hmu ≤ geoswdlObj rho D Lam mu hD hLam hmu :=
  csInf_le (geoswdlVal_bddBelow hrho mu hmu) ⟨D, Lam, hD, hLam, rfl⟩

/-- When `0 ≤ rho` and `1 ≤ m`, `geoswdlVal m rho mu hmu` is nonnegative. -/
theorem geoswdlVal_nonneg {d n m : ℕ} (hm : 1 ≤ m) {rho : ℝ} (hrho : 0 ≤ rho)
    (mu : Fin n → Measure (EuclideanSpace ℝ (Fin d)))
    (hmu : ∀ i, MeasureTheory.IsProbabilityMeasure (mu i) ∧ TauCeti.HasFiniteMoment 2 (mu i)) :
    0 ≤ geoswdlVal m rho mu hmu := by
  refine le_csInf (geoswdlVal_nonempty hm rho mu hmu) ?_
  rintro v ⟨D, Lam, hD, hLam, rfl⟩
  exact geoswdlObj_nonneg hrho D Lam mu hD hLam hmu

end Objectives

/-! ### 4. Connection with Wasserstein K-Means -/

section WassersteinKMeans

/-- Predicate asserting that `C : Fin n → Fin m → ℝ` is a row-stochastic binary assignment matrix
($C_{ij} \in \{0, 1\}$ and $\sum_j C_{ij} = 1$ for every $i$). -/
def IsBinaryAssignment {n m : ℕ} (C : Fin n → Fin m → ℝ) : Prop :=
  (∀ i j, C i j = 0 ∨ C i j = 1) ∧ (∀ i, ∑ j, C i j = 1)

/-- Definitional unfolding of `Papers.«arxiv-2210.12135».IsBinaryAssignment`. -/
theorem isBinaryAssignment_def {n m : ℕ} (C : Fin n → Fin m → ℝ) :
    IsBinaryAssignment C = ((∀ i j, C i j = 0 ∨ C i j = 1) ∧ (∀ i, ∑ j, C i j = 1)) :=
  rfl

/-- Characterization of `Papers.«arxiv-2210.12135».IsBinaryAssignment`. -/
@[simp, grind =]
theorem isBinaryAssignment_iff {n m : ℕ} {C : Fin n → Fin m → ℝ} :
    IsBinaryAssignment C ↔ (∀ i j, C i j = 0 ∨ C i j = 1) ∧ (∀ i, ∑ j, C i j = 1) :=
  Iff.rfl

/-- Every entry of a binary assignment matrix is nonnegative. -/
theorem IsBinaryAssignment.nonneg {n m : ℕ} {C : Fin n → Fin m → ℝ}
    (hC : IsBinaryAssignment C) (i : Fin n) (j : Fin m) : 0 ≤ C i j := by
  rcases hC.1 i j with h0 | h1 <;> linarith

/-- Every row of a binary assignment matrix sums to `1`. -/
theorem IsBinaryAssignment.sum_eq_one {n m : ℕ} {C : Fin n → Fin m → ℝ}
    (hC : IsBinaryAssignment C) (i : Fin n) : ∑ j, C i j = 1 :=
  hC.2 i

/-- Every row of a binary assignment matrix lies in the probability simplex `simplex m`. -/
theorem IsBinaryAssignment.mem_simplex {n m : ℕ} {C : Fin n → Fin m → ℝ}
    (hC : IsBinaryAssignment C) (i : Fin n) : C i ∈ simplex m :=
  (mem_simplex_iff.trans MeasureTheory.isSimplexWeight_iff).2
    ⟨hC.nonneg i, hC.sum_eq_one i⟩

/-- The Wasserstein $K$-means clustering objective
$\sum_{i=1}^n \sum_{j=1}^m C_{ij} W_2^2(\mathcal{D}_j, \mu_i)$ on finite-second-moment probability
measures. -/
def wassersteinKMeansObj {d n m : ℕ} (C : Fin n → Fin m → ℝ)
    (D : Fin m → Measure (EuclideanSpace ℝ (Fin d)))
    (mu : Fin n → Measure (EuclideanSpace ℝ (Fin d)))
    (hD : ∀ j, MeasureTheory.IsProbabilityMeasure (D j) ∧ TauCeti.HasFiniteMoment 2 (D j))
    (hmu : ∀ i, MeasureTheory.IsProbabilityMeasure (mu i) ∧ TauCeti.HasFiniteMoment 2 (mu i)) :
    ℝ :=
  ∑ i, ∑ j, C i j * w2SqP2 (hD j) (hmu i)

/-- Explicit `w2Sq` expansion of `Papers.«arxiv-2210.12135».wassersteinKMeansObj`. -/
theorem wassersteinKMeansObj_def {d n m : ℕ} (C : Fin n → Fin m → ℝ)
    (D : Fin m → Measure (EuclideanSpace ℝ (Fin d)))
    (mu : Fin n → Measure (EuclideanSpace ℝ (Fin d)))
    (hD : ∀ j, MeasureTheory.IsProbabilityMeasure (D j) ∧ TauCeti.HasFiniteMoment 2 (D j))
    (hmu : ∀ i, MeasureTheory.IsProbabilityMeasure (mu i) ∧ TauCeti.HasFiniteMoment 2 (mu i)) :
    wassersteinKMeansObj C D mu hD hmu = ∑ i, ∑ j, C i j * w2Sq (D j) (mu i) :=
  Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [w2SqP2_eq_w2Sq]

/-- Definitional identity relating `wassersteinKMeansObj` and `geomSparseReg`. -/
@[simp]
theorem wassersteinKMeansObj_eq_geomSparseReg {d n m : ℕ} (C : Fin n → Fin m → ℝ)
    (D : Fin m → Measure (EuclideanSpace ℝ (Fin d)))
    (mu : Fin n → Measure (EuclideanSpace ℝ (Fin d)))
    (hD : ∀ j, MeasureTheory.IsProbabilityMeasure (D j) ∧ TauCeti.HasFiniteMoment 2 (D j))
    (hmu : ∀ i, MeasureTheory.IsProbabilityMeasure (mu i) ∧ TauCeti.HasFiniteMoment 2 (mu i)) :
    wassersteinKMeansObj C D mu hD hmu = geomSparseReg D C mu hD hmu :=
  rfl

/-- The nearest-atom Wasserstein $K$-means cost $\sum_{i=1}^n \min_j W_2^2(\mathcal{D}_j, \mu_i)$
for a fixed finite-second-moment dictionary `D` and observations `mu`. -/
def minNearestAtomCost {d n m : ℕ} (hm : 1 ≤ m)
    (D : Fin m → Measure (EuclideanSpace ℝ (Fin d)))
    (mu : Fin n → Measure (EuclideanSpace ℝ (Fin d)))
    (hD : ∀ j, MeasureTheory.IsProbabilityMeasure (D j) ∧ TauCeti.HasFiniteMoment 2 (D j))
    (hmu : ∀ i, MeasureTheory.IsProbabilityMeasure (mu i) ∧ TauCeti.HasFiniteMoment 2 (mu i)) :
    ℝ :=
  ∑ i, Finset.univ.inf' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (fun j ↦ w2SqP2 (hD j) (hmu i))

/-- Explicit `w2Sq` expansion of `Papers.«arxiv-2210.12135».minNearestAtomCost`. -/
theorem minNearestAtomCost_def {d n m : ℕ} (hm : 1 ≤ m)
    (D : Fin m → Measure (EuclideanSpace ℝ (Fin d)))
    (mu : Fin n → Measure (EuclideanSpace ℝ (Fin d)))
    (hD : ∀ j, MeasureTheory.IsProbabilityMeasure (D j) ∧ TauCeti.HasFiniteMoment 2 (D j))
    (hmu : ∀ i, MeasureTheory.IsProbabilityMeasure (mu i) ∧ TauCeti.HasFiniteMoment 2 (mu i)) :
    minNearestAtomCost hm D mu hD hmu =
      ∑ i, Finset.univ.inf' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (fun j ↦ w2Sq (D j) (mu i)) := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hfun : (fun j ↦ w2SqP2 (hD j) (hmu i)) = (fun j ↦ w2Sq (D j) (mu i)) :=
    funext fun j ↦ w2SqP2_eq_w2Sq (hD j) (hmu i)
  rw [hfun]

private theorem row_inf'_le_row_sum {d m : ℕ} (hm : 1 ≤ m)
    (D : Fin m → Measure (EuclideanSpace ℝ (Fin d)))
    (mu_i : Measure (EuclideanSpace ℝ (Fin d))) {lam : Fin m → ℝ} (hlam : lam ∈ simplex m) :
    Finset.univ.inf' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (fun j ↦ w2Sq (D j) mu_i) ≤
      ∑ j, lam j * w2Sq (D j) mu_i := by
  set m_i := Finset.univ.inf' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (fun j ↦ w2Sq (D j) mu_i)
  calc m_i
      = (∑ j, lam j) * m_i := by rw [(mem_simplex_iff.1 hlam).sum_eq_one, one_mul]
    _ = ∑ j, lam j * m_i := Finset.sum_mul _ _ _
    _ ≤ ∑ j, lam j * w2Sq (D j) mu_i := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        exact mul_le_mul_of_nonneg_left (Finset.inf'_le _ (Finset.mem_univ j))
          ((mem_simplex_iff.1 hlam).nonneg j)

/-- For any fixed finite-second-moment dictionary `D`, observations `mu`, and row-wise simplex
coefficients `Lam`, the geometric sparse regularizer is bounded below by the nearest-atom cost
`minNearestAtomCost hm D mu hD hmu`. -/
theorem minNearestAtomCost_le_geomSparseReg {d n m : ℕ} (hm : 1 ≤ m)
    (D : Fin m → Measure (EuclideanSpace ℝ (Fin d)))
    {Lam : Fin n → Fin m → ℝ} (mu : Fin n → Measure (EuclideanSpace ℝ (Fin d)))
    (hD : ∀ j, MeasureTheory.IsProbabilityMeasure (D j) ∧ TauCeti.HasFiniteMoment 2 (D j))
    (hmu : ∀ i, MeasureTheory.IsProbabilityMeasure (mu i) ∧ TauCeti.HasFiniteMoment 2 (mu i))
    (hLam : ∀ i, Lam i ∈ simplex m) :
    minNearestAtomCost hm D mu hD hmu ≤ geomSparseReg D Lam mu hD hmu := by
  rw [minNearestAtomCost_def, geomSparseReg_def]
  exact Finset.sum_le_sum fun i _ ↦ row_inf'_le_row_sum hm D (mu i) (hLam i)

/-- For any fixed finite-second-moment dictionary `D` and observations `mu` with $1 \le m$, there
exists a $1$-sparse binary assignment matrix `C` attaining `minNearestAtomCost hm D mu hD hmu` and
minimizing `geomSparseReg D · mu hD hmu` over all row-wise simplex weight matrices. -/
theorem exists_isBinaryAssignment_geomSparseReg_eq {d n m : ℕ} (hm : 1 ≤ m)
    (D : Fin m → Measure (EuclideanSpace ℝ (Fin d)))
    (mu : Fin n → Measure (EuclideanSpace ℝ (Fin d)))
    (hD : ∀ j, MeasureTheory.IsProbabilityMeasure (D j) ∧ TauCeti.HasFiniteMoment 2 (D j))
    (hmu : ∀ i, MeasureTheory.IsProbabilityMeasure (mu i) ∧ TauCeti.HasFiniteMoment 2 (mu i)) :
    ∃ C : Fin n → Fin m → ℝ,
      IsBinaryAssignment C ∧
      (∀ i, ∃ jStar, ∀ j, C i j = if j = jStar then 1 else 0) ∧
      geomSparseReg D C mu hD hmu = minNearestAtomCost hm D mu hD hmu ∧
      IsMinOn (fun Lam ↦ geomSparseReg D Lam mu hD hmu) {Lam | ∀ i, Lam i ∈ simplex m} C := by
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  choose jStar _ hjStar using fun i : Fin n ↦
    Finset.exists_mem_eq_inf' hne (fun j ↦ w2Sq (D j) (mu i))
  let C : Fin n → Fin m → ℝ := fun i j ↦ if j = jStar i then 1 else 0
  have hC : IsBinaryAssignment C := by
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
    · dsimp only [C]
      split_ifs <;> simp
    · simp [C]
  have hreg : geomSparseReg D C mu hD hmu = minNearestAtomCost hm D mu hD hmu := by
    rw [geomSparseReg_def, minNearestAtomCost_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [C, hjStar i]
  refine ⟨C, hC, fun i ↦ ⟨jStar i, fun _ ↦ rfl⟩, hreg, fun Lam hLam ↦ ?_⟩
  change geomSparseReg D C mu hD hmu ≤ geomSparseReg D Lam mu hD hmu
  rw [hreg]
  exact minNearestAtomCost_le_geomSparseReg hm D mu hD hmu hLam

/-- When every observation `mu i` has a strict unique nearest neighbor `jStar i` in `D` (within
finite-second-moment probability measures), the 1-sparse binary assignment supported on `jStar` is
the unique minimizer of `geomSparseReg D · mu hD hmu` over row-wise simplex weight matrices. -/
theorem unique_minimizer_geomSparseReg_of_unique_nearest {d n m : ℕ} (hm : 1 ≤ m)
    {D : Fin m → Measure (EuclideanSpace ℝ (Fin d))}
    {mu : Fin n → Measure (EuclideanSpace ℝ (Fin d))}
    (hD : ∀ j, MeasureTheory.IsProbabilityMeasure (D j) ∧ TauCeti.HasFiniteMoment 2 (D j))
    (hmu : ∀ i, MeasureTheory.IsProbabilityMeasure (mu i) ∧ TauCeti.HasFiniteMoment 2 (mu i))
    {jStar : Fin n → Fin m}
    (hjStar : ∀ i, ∀ j ≠ jStar i, w2Sq (D (jStar i)) (mu i) < w2Sq (D j) (mu i))
    {Lam : Fin n → Fin m → ℝ} (hLam : ∀ i, Lam i ∈ simplex m)
    (hle : geomSparseReg D Lam mu hD hmu ≤ minNearestAtomCost hm D mu hD hmu) :
    ∀ i j, Lam i j = if j = jStar i then 1 else 0 := by
  have hrow_le : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      Finset.univ.inf' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (fun j ↦ w2Sq (D j) (mu i)) ≤
        ∑ j, Lam i j * w2Sq (D j) (mu i) :=
    fun i _ ↦ row_inf'_le_row_sum hm D (mu i) (hLam i)
  have hle' : ∑ i, ∑ j, Lam i j * w2Sq (D j) (mu i) ≤
      ∑ i, Finset.univ.inf' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (fun j ↦ w2Sq (D j) (mu i)) := by
    simpa only [geomSparseReg_def, minNearestAtomCost_def] using hle
  have hrow_eq := (Finset.sum_eq_sum_iff_of_le hrow_le).1
    (le_antisymm (Finset.sum_le_sum hrow_le) hle')
  intro i j
  have hinf_eq :
      Finset.univ.inf' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (fun l ↦ w2Sq (D l) (mu i)) =
        w2Sq (D (jStar i)) (mu i) := by
    refine le_antisymm (Finset.inf'_le _ (Finset.mem_univ _))
      (Finset.le_inf' _ _ fun l _ ↦ ?_)
    by_cases hl : l = jStar i
    · subst hl; exact le_rfl
    · exact (hjStar i l hl).le
  have hsum_zero : ∑ l, Lam i l * (w2Sq (D l) (mu i) - w2Sq (D (jStar i)) (mu i)) = 0 := by
    have hi_eq : ∑ l, Lam i l * w2Sq (D l) (mu i) = w2Sq (D (jStar i)) (mu i) :=
      (hrow_eq i (Finset.mem_univ i)).symm.trans hinf_eq
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
      (mem_simplex_iff.1 (hLam i)).sum_eq_one, one_mul, hi_eq, sub_self]
  have hterm_nonneg : ∀ l ∈ (Finset.univ : Finset (Fin m)),
      0 ≤ Lam i l * (w2Sq (D l) (mu i) - w2Sq (D (jStar i)) (mu i)) := by
    intro l _
    refine mul_nonneg ((mem_simplex_iff.1 (hLam i)).nonneg l) (sub_nonneg.2 ?_)
    by_cases hl : l = jStar i
    · subst hl; exact le_rfl
    · exact (hjStar i l hl).le
  have hterm_zero := (Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg).1 hsum_zero
  have hzero_off : ∀ l, l ≠ jStar i → Lam i l = 0 := by
    intro l hl
    have hmul := hterm_zero l (Finset.mem_univ l)
    rcases mul_eq_zero.1 hmul with hL | hdiff
    · exact hL
    · exact absurd (sub_eq_zero.1 hdiff) (hjStar i l hl).ne'
  split_ifs with hj
  · subst hj
    have hsum1 := (mem_simplex_iff.1 (hLam i)).sum_eq_one
    rw [Finset.sum_eq_single (jStar i) (fun l _ hl ↦ hzero_off l hl)
      (fun hmem ↦ absurd (Finset.mem_univ _) hmem)] at hsum1
    exact hsum1
  · exact hzero_off j hj

/-- Under strict nearest-neighbor separation `jStar` on finite-second-moment probability measures,
any minimizer `Lam` of `geomSparseReg D · mu hD hmu` over row-wise simplex weights equals the
1-sparse binary assignment supported on `jStar`. -/
theorem unique_isMinOn_geomSparseReg_of_unique_nearest {d n m : ℕ} (hm : 1 ≤ m)
    {D : Fin m → Measure (EuclideanSpace ℝ (Fin d))}
    {mu : Fin n → Measure (EuclideanSpace ℝ (Fin d))}
    (hD : ∀ j, MeasureTheory.IsProbabilityMeasure (D j) ∧ TauCeti.HasFiniteMoment 2 (D j))
    (hmu : ∀ i, MeasureTheory.IsProbabilityMeasure (mu i) ∧ TauCeti.HasFiniteMoment 2 (mu i))
    {jStar : Fin n → Fin m}
    (hjStar : ∀ i, ∀ j ≠ jStar i, w2Sq (D (jStar i)) (mu i) < w2Sq (D j) (mu i))
    {Lam : Fin n → Fin m → ℝ} (hLam : ∀ i, Lam i ∈ simplex m)
    (hmin : IsMinOn (fun L ↦ geomSparseReg D L mu hD hmu) {L | ∀ i, L i ∈ simplex m} Lam) :
    ∀ i j, Lam i j = if j = jStar i then 1 else 0 := by
  obtain ⟨C, hC, -, hreg, -⟩ := exists_isBinaryAssignment_geomSparseReg_eq hm D mu hD hmu
  have hle : geomSparseReg D Lam mu hD hmu ≤ minNearestAtomCost hm D mu hD hmu :=
    hreg ▸ hmin hC.mem_simplex
  exact unique_minimizer_geomSparseReg_of_unique_nearest hm hD hmu hjStar hLam hle

/-- For any fixed feasible `(D, Lam)` and finite-second-moment observations `mu`, dividing
`geoswdlObj rho D Lam mu hD hLam hmu` by `rho` converges to `geomSparseReg D Lam mu hD hmu` as
`rho → ∞`. -/
theorem tendsto_inv_rho_mul_geoswdlObj {d n m : ℕ}
    (D : Fin m → Measure (EuclideanSpace ℝ (Fin d))) (Lam : Fin n → Fin m → ℝ)
    (mu : Fin n → Measure (EuclideanSpace ℝ (Fin d)))
    (hD : ∀ j, MeasureTheory.IsProbabilityMeasure (D j) ∧ TauCeti.HasFiniteMoment 2 (D j))
    (hLam : ∀ i, Lam i ∈ simplex m)
    (hmu : ∀ i, MeasureTheory.IsProbabilityMeasure (mu i) ∧ TauCeti.HasFiniteMoment 2 (mu i)) :
    Filter.Tendsto (fun rho : ℝ ↦ rho⁻¹ * geoswdlObj rho D Lam mu hD hLam hmu)
      Filter.atTop (nhds (geomSparseReg D Lam mu hD hmu)) := by
  have hlim : Filter.Tendsto
      (fun rho : ℝ ↦ rho⁻¹ * wdlLoss D Lam mu hD hLam hmu + geomSparseReg D Lam mu hD hmu)
      Filter.atTop (nhds (0 * wdlLoss D Lam mu hD hLam hmu + geomSparseReg D Lam mu hD hmu)) :=
    (tendsto_inv_atTop_zero.mul_const _).add_const _
  rw [zero_mul, zero_add] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ne_atTop (0 : ℝ)] with rho hrho
  simp only [geoswdlObj, mul_add, ← mul_assoc, inv_mul_cancel₀ hrho, one_mul]

/-- The set of achievable Wasserstein $K$-means objective values over all feasible dictionaries `D`
(probability measures with finite second moments) and binary assignment matrices `C`. -/
def wassersteinKMeansObjSet {d n : ℕ} (m : ℕ)
    (mu : Fin n → Measure (EuclideanSpace ℝ (Fin d)))
    (hmu : ∀ i, MeasureTheory.IsProbabilityMeasure (mu i) ∧ TauCeti.HasFiniteMoment 2 (mu i)) :
    Set ℝ :=
  {v | ∃ (D : Fin m → Measure (EuclideanSpace ℝ (Fin d)))
    (hD : ∀ j, MeasureTheory.IsProbabilityMeasure (D j) ∧ TauCeti.HasFiniteMoment 2 (D j))
    (C : Fin n → Fin m → ℝ), IsBinaryAssignment C ∧ v = wassersteinKMeansObj C D mu hD hmu}

/-- Definitional unfolding of `Papers.«arxiv-2210.12135».wassersteinKMeansObjSet`. -/
theorem wassersteinKMeansObjSet_def {d n : ℕ} (m : ℕ)
    (mu : Fin n → Measure (EuclideanSpace ℝ (Fin d)))
    (hmu : ∀ i, MeasureTheory.IsProbabilityMeasure (mu i) ∧ TauCeti.HasFiniteMoment 2 (mu i)) :
    wassersteinKMeansObjSet m mu hmu =
      {v | ∃ (D : Fin m → Measure (EuclideanSpace ℝ (Fin d)))
        (hD : ∀ j, MeasureTheory.IsProbabilityMeasure (D j) ∧ TauCeti.HasFiniteMoment 2 (D j))
        (C : Fin n → Fin m → ℝ), IsBinaryAssignment C ∧ v = wassersteinKMeansObj C D mu hD hmu} :=
  rfl

/-- The infimal Wasserstein $K$-means objective value over all feasible `m`-atom dictionaries `D`
and binary assignment matrices `C`. -/
def wassersteinKMeansVal {d n : ℕ} (m : ℕ)
    (mu : Fin n → Measure (EuclideanSpace ℝ (Fin d)))
    (hmu : ∀ i, MeasureTheory.IsProbabilityMeasure (mu i) ∧ TauCeti.HasFiniteMoment 2 (mu i)) :
    ℝ :=
  sInf (wassersteinKMeansObjSet m mu hmu)

/-- Definitional unfolding of `Papers.«arxiv-2210.12135».wassersteinKMeansVal`. -/
theorem wassersteinKMeansVal_def {d n : ℕ} (m : ℕ)
    (mu : Fin n → Measure (EuclideanSpace ℝ (Fin d)))
    (hmu : ∀ i, MeasureTheory.IsProbabilityMeasure (mu i) ∧ TauCeti.HasFiniteMoment 2 (mu i)) :
    wassersteinKMeansVal m mu hmu = sInf (wassersteinKMeansObjSet m mu hmu) :=
  rfl

/-- The set of achievable Wasserstein $K$-means objective values is bounded below by `0`. -/
theorem wassersteinKMeansVal_bddBelow {d n m : ℕ}
    (mu : Fin n → Measure (EuclideanSpace ℝ (Fin d)))
    (hmu : ∀ i, MeasureTheory.IsProbabilityMeasure (mu i) ∧ TauCeti.HasFiniteMoment 2 (mu i)) :
    BddBelow (wassersteinKMeansObjSet m mu hmu) := by
  refine ⟨0, ?_⟩
  rintro v ⟨D, hD, C, hC, rfl⟩
  rw [wassersteinKMeansObj_eq_geomSparseReg]
  exact geomSparseReg_nonneg D C mu hD hmu hC.mem_simplex

private theorem exists_feasible_dict_and_binary {d n m : ℕ} (hm : 1 ≤ m) :
    ∃ (D : Fin m → Measure (EuclideanSpace ℝ (Fin d)))
      (_ : ∀ j, MeasureTheory.IsProbabilityMeasure (D j) ∧ TauCeti.HasFiniteMoment 2 (D j))
      (C : Fin n → Fin m → ℝ), IsBinaryAssignment C := by
  refine ⟨fun _ ↦ Measure.dirac 0, fun _ ↦ ⟨inferInstance, TauCeti.hasFiniteMoment_dirac 2 0⟩,
    fun _ j ↦ if j.val = 0 then 1 else 0, fun _ j ↦ ?_, fun _ ↦ ?_⟩
  · dsimp only
    split_ifs <;> simp
  · have h0 : (⟨0, hm⟩ : Fin m) ∈ (Finset.univ : Finset (Fin m)) := Finset.mem_univ _
    rw [Finset.sum_eq_single ⟨0, hm⟩]
    · simp
    · intro j _ hj
      have hj' : j.val ≠ 0 := fun h ↦ hj (Fin.ext h)
      simp [hj']
    · intro hmem
      exact absurd h0 hmem

/-- When `1 ≤ m`, the set of achievable Wasserstein $K$-means objective values is nonempty. -/
theorem wassersteinKMeansVal_nonempty {d n m : ℕ} (hm : 1 ≤ m)
    (mu : Fin n → Measure (EuclideanSpace ℝ (Fin d)))
    (hmu : ∀ i, MeasureTheory.IsProbabilityMeasure (mu i) ∧ TauCeti.HasFiniteMoment 2 (mu i)) :
    (wassersteinKMeansObjSet m mu hmu).Nonempty := by
  obtain ⟨D, hD, C, hC⟩ := exists_feasible_dict_and_binary (d := d) (n := n) hm
  exact ⟨wassersteinKMeansObj C D mu hD hmu, D, hD, C, hC, rfl⟩

/-- Every feasible `(D, C)` upper-bounds `wassersteinKMeansVal m mu hmu`. -/
theorem wassersteinKMeansVal_le {d n m : ℕ}
    (D : Fin m → Measure (EuclideanSpace ℝ (Fin d)))
    (hD : ∀ j, MeasureTheory.IsProbabilityMeasure (D j) ∧ TauCeti.HasFiniteMoment 2 (D j))
    (C : Fin n → Fin m → ℝ) (hC : IsBinaryAssignment C)
    (mu : Fin n → Measure (EuclideanSpace ℝ (Fin d)))
    (hmu : ∀ i, MeasureTheory.IsProbabilityMeasure (mu i) ∧ TauCeti.HasFiniteMoment 2 (mu i)) :
    wassersteinKMeansVal m mu hmu ≤ wassersteinKMeansObj C D mu hD hmu :=
  csInf_le (wassersteinKMeansVal_bddBelow mu hmu) ⟨D, hD, C, hC, rfl⟩

/-- When `1 ≤ m`, `wassersteinKMeansVal m mu hmu` is nonnegative. -/
theorem wassersteinKMeansVal_nonneg {d n m : ℕ} (hm : 1 ≤ m)
    (mu : Fin n → Measure (EuclideanSpace ℝ (Fin d)))
    (hmu : ∀ i, MeasureTheory.IsProbabilityMeasure (mu i) ∧ TauCeti.HasFiniteMoment 2 (mu i)) :
    0 ≤ wassersteinKMeansVal m mu hmu := by
  refine le_csInf (wassersteinKMeansVal_nonempty hm mu hmu) ?_
  rintro v ⟨D, hD, C, hC, rfl⟩
  rw [wassersteinKMeansObj_eq_geomSparseReg]
  exact geomSparseReg_nonneg D C mu hD hmu hC.mem_simplex

private def simplexRegObjSet {d n : ℕ} (m : ℕ)
    (mu : Fin n → Measure (EuclideanSpace ℝ (Fin d)))
    (hmu : ∀ i, MeasureTheory.IsProbabilityMeasure (mu i) ∧ TauCeti.HasFiniteMoment 2 (mu i)) :
    Set ℝ :=
  {v | ∃ (D : Fin m → Measure (EuclideanSpace ℝ (Fin d)))
    (hD : ∀ j, MeasureTheory.IsProbabilityMeasure (D j) ∧ TauCeti.HasFiniteMoment 2 (D j))
    (Lam : Fin n → Fin m → ℝ), (∀ i, Lam i ∈ simplex m) ∧ v = geomSparseReg D Lam mu hD hmu}

private theorem wassersteinKMeansVal_eq_sInf_simplexRegObjSet {d n m : ℕ} (hm : 1 ≤ m)
    (mu : Fin n → Measure (EuclideanSpace ℝ (Fin d)))
    (hmu : ∀ i, MeasureTheory.IsProbabilityMeasure (mu i) ∧ TauCeti.HasFiniteMoment 2 (mu i)) :
    wassersteinKMeansVal m mu hmu = sInf (simplexRegObjSet m mu hmu) := by
  have hsub : wassersteinKMeansObjSet m mu hmu ⊆ simplexRegObjSet m mu hmu := by
    rintro v ⟨D, hD, C, hC, rfl⟩
    exact ⟨D, hD, C, hC.mem_simplex, rfl⟩
  have hbdd : BddBelow (simplexRegObjSet m mu hmu) := by
    refine ⟨0, ?_⟩
    rintro v ⟨D, hD, Lam, hLam, rfl⟩
    exact geomSparseReg_nonneg D Lam mu hD hmu hLam
  have hne : (simplexRegObjSet m mu hmu).Nonempty :=
    (wassersteinKMeansVal_nonempty hm mu hmu).mono hsub
  refine le_antisymm (le_csInf hne ?_)
    (csInf_le_csInf hbdd (wassersteinKMeansVal_nonempty hm mu hmu) hsub)
  rintro v ⟨D, hD, Lam, hLam, rfl⟩
  obtain ⟨C, hC, -, hreg, -⟩ := exists_isBinaryAssignment_geomSparseReg_eq hm D mu hD hmu
  have hle_reg : geomSparseReg D C mu hD hmu ≤ geomSparseReg D Lam mu hD hmu :=
    hreg ▸ minNearestAtomCost_le_geomSparseReg hm D mu hD hmu hLam
  exact (csInf_le (wassersteinKMeansVal_bddBelow mu hmu)
    ⟨D, hD, C, hC, wassersteinKMeansObj_eq_geomSparseReg C D mu hD hmu⟩).trans hle_reg

/-- For all `rho > 0`, the infimal Wasserstein $K$-means value lower-bounds
`rho⁻¹ * geoswdlVal m rho mu hmu`. -/
theorem wassersteinKMeansVal_le_inv_rho_mul_geoswdlVal {d n m : ℕ} (hm : 1 ≤ m)
    {rho : ℝ} (hrho : 0 < rho) (mu : Fin n → Measure (EuclideanSpace ℝ (Fin d)))
    (hmu : ∀ i, MeasureTheory.IsProbabilityMeasure (mu i) ∧ TauCeti.HasFiniteMoment 2 (mu i)) :
    wassersteinKMeansVal m mu hmu ≤ rho⁻¹ * geoswdlVal m rho mu hmu := by
  have hmul : rho * wassersteinKMeansVal m mu hmu ≤ geoswdlVal m rho mu hmu := by
    refine le_csInf (geoswdlVal_nonempty hm rho mu hmu) ?_
    rintro v ⟨D, Lam, hD, hLam, rfl⟩
    have hkmeans_le : wassersteinKMeansVal m mu hmu ≤ geomSparseReg D Lam mu hD hmu := by
      rw [wassersteinKMeansVal_eq_sInf_simplexRegObjSet hm mu hmu]
      exact csInf_le ⟨0, by
        rintro _ ⟨D', hD', L', hL', rfl⟩
        exact geomSparseReg_nonneg D' L' mu hD' hmu hL'⟩ ⟨D, hD, Lam, hLam, rfl⟩
    calc rho * wassersteinKMeansVal m mu hmu
        ≤ rho * geomSparseReg D Lam mu hD hmu := mul_le_mul_of_nonneg_left hkmeans_le hrho.le
      _ ≤ wdlLoss D Lam mu hD hLam hmu + rho * geomSparseReg D Lam mu hD hmu :=
          le_add_of_nonneg_left (wdlLoss_nonneg D Lam mu hD hLam hmu)
  calc wassersteinKMeansVal m mu hmu
      = rho⁻¹ * (rho * wassersteinKMeansVal m mu hmu) := by
          rw [← mul_assoc, inv_mul_cancel₀ hrho.ne', one_mul]
    _ ≤ rho⁻¹ * geoswdlVal m rho mu hmu :=
          mul_le_mul_of_nonneg_left hmul (inv_nonneg.2 hrho.le)

/-- **Asymptotic interpolation to Wasserstein $K$-means.** As $\rho \to \infty$,
$\rho^{-1} \mathcal{F}_\rho(\mu)$ converges to the infimal Wasserstein $K$-means objective
value `wassersteinKMeansVal m mu hmu`. -/
theorem tendsto_inv_rho_mul_geoswdlVal {d n m : ℕ} (hm : 1 ≤ m)
    (mu : Fin n → Measure (EuclideanSpace ℝ (Fin d)))
    (hmu : ∀ i, MeasureTheory.IsProbabilityMeasure (mu i) ∧ TauCeti.HasFiniteMoment 2 (mu i)) :
    Filter.Tendsto (fun rho : ℝ ↦ rho⁻¹ * geoswdlVal m rho mu hmu)
      Filter.atTop (nhds (wassersteinKMeansVal m mu hmu)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hne : (simplexRegObjSet m mu hmu).Nonempty := by
    obtain ⟨D, hD, C, hC⟩ := exists_feasible_dict_and_binary (d := d) (n := n) hm
    exact ⟨geomSparseReg D C mu hD hmu, D, hD, C, hC.mem_simplex, rfl⟩
  have hlt : sInf (simplexRegObjSet m mu hmu) < wassersteinKMeansVal m mu hmu + ε / 2 := by
    rw [← wassersteinKMeansVal_eq_sInf_simplexRegObjSet hm mu hmu]
    linarith
  obtain ⟨v, ⟨D, hD, Lam, hLam, rfl⟩, hv⟩ := exists_lt_of_csInf_lt hne hlt
  set L := wdlLoss D Lam mu hD hLam hmu
  set δ := wassersteinKMeansVal m mu hmu + ε / 2 - geomSparseReg D Lam mu hD hmu
  have hδ : 0 < δ := sub_pos.2 hv
  have hL : 0 ≤ L := wdlLoss_nonneg D Lam mu hD hLam hmu
  refine ⟨max 1 (L / δ), fun rho hrho ↦ ?_⟩
  have hrho1 : 1 ≤ rho := (le_max_left _ _).trans hrho
  have hrho_pos : 0 < rho := zero_lt_one.trans_le hrho1
  have hL_le : L / δ ≤ rho := (le_max_right _ _).trans hrho
  have hlow : wassersteinKMeansVal m mu hmu ≤ rho⁻¹ * geoswdlVal m rho mu hmu :=
    wassersteinKMeansVal_le_inv_rho_mul_geoswdlVal hm hrho_pos mu hmu
  have hval_le : geoswdlVal m rho mu hmu ≤ L + rho * geomSparseReg D Lam mu hD hmu :=
    geoswdlVal_le hrho_pos.le D Lam mu hD hLam hmu
  have hinvL : rho⁻¹ * L ≤ δ := by
    rw [inv_mul_le_iff₀ hrho_pos]
    exact (div_le_iff₀ hδ).1 hL_le
  have hhigh : rho⁻¹ * geoswdlVal m rho mu hmu ≤ wassersteinKMeansVal m mu hmu + ε / 2 := by
    calc rho⁻¹ * geoswdlVal m rho mu hmu
        ≤ rho⁻¹ * (L + rho * geomSparseReg D Lam mu hD hmu) :=
          mul_le_mul_of_nonneg_left hval_le (inv_nonneg.2 hrho_pos.le)
      _ = rho⁻¹ * L + geomSparseReg D Lam mu hD hmu := by
          rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hrho_pos.ne', one_mul]
      _ ≤ δ + geomSparseReg D Lam mu hD hmu := add_le_add hinvL le_rfl
      _ = wassersteinKMeansVal m mu hmu + ε / 2 := sub_add_cancel _ _
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end WassersteinKMeans

/-! ### 5. Non-Vacuity Sanity Check -/

section SanityCheck

private def benchPoint0 : EuclideanSpace ℝ (Fin 1) :=
  (WithLp.equiv 2 (Fin 1 → ℝ)).symm ![0]

private def benchPoint2 : EuclideanSpace ℝ (Fin 1) :=
  (WithLp.equiv 2 (Fin 1 → ℝ)).symm ![2]

private theorem dist_benchPoint0_benchPoint2 : dist benchPoint0 benchPoint2 = 2 := by
  rw [EuclideanSpace.dist_eq]
  simp [benchPoint0, benchPoint2]

private def benchDict : Fin 2 → Measure (EuclideanSpace ℝ (Fin 1)) :=
  ![Measure.dirac benchPoint0, Measure.dirac benchPoint2]

private theorem benchDict_feasible :
    ∀ j, MeasureTheory.IsProbabilityMeasure (benchDict j) ∧
      TauCeti.HasFiniteMoment 2 (benchDict j) := by
  intro j
  fin_cases j
  · change MeasureTheory.IsProbabilityMeasure (Measure.dirac benchPoint0) ∧
      TauCeti.HasFiniteMoment 2 (Measure.dirac benchPoint0)
    exact ⟨inferInstance, TauCeti.hasFiniteMoment_dirac 2 _⟩
  · change MeasureTheory.IsProbabilityMeasure (Measure.dirac benchPoint2) ∧
      TauCeti.HasFiniteMoment 2 (Measure.dirac benchPoint2)
    exact ⟨inferInstance, TauCeti.hasFiniteMoment_dirac 2 _⟩

private def benchAssign : Fin 2 → Fin 2 → ℝ :=
  ![![1, 0], ![0, 1]]

private theorem benchAssign_isBinary : IsBinaryAssignment benchAssign := by
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [benchAssign]
  · fin_cases i <;> simp [benchAssign]

/-- Concrete `Fin 2` / $\mathbb{R}^1$ non-vacuity witness verifying joint consistency and exact
evaluations of `softmaxCoV`, `softmaxCoVRows`, `IsBinaryAssignment`, `geomSparseReg`, `geoswdlObj`,
`geoswdlVal`, `minNearestAtomCost`, and `wassersteinKMeansVal`. -/
theorem exists_fin2_r1_geoswdl_benchmark :
    ∃ (D : Fin 2 → Measure (EuclideanSpace ℝ (Fin 1)))
      (hD : ∀ j, MeasureTheory.IsProbabilityMeasure (D j) ∧ TauCeti.HasFiniteMoment 2 (D j))
      (C : Fin 2 → Fin 2 → ℝ) (hC : IsBinaryAssignment C)
      (X : Matrix (Fin 2) (Fin 2) ℝ),
      (∀ i, softmaxCoVRows X i ∈ simplex 2) ∧
      (∀ i j, 0 < softmaxCoVRows X i j) ∧
      geomSparseReg D (softmaxCoVRows X) D hD hD = 4 ∧
      geomSparseReg D C D hD hD = 0 ∧
      minNearestAtomCost (m := 2) (by omega) D D hD hD = 0 ∧
      geoswdlObj 1 D C D hD hC.mem_simplex hD = 0 ∧
      geoswdlVal 2 1 D hD = 0 ∧
      wassersteinKMeansVal 2 D hD = 0 := by
  let X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 0], ![0, 0]]
  let Lam : Fin 2 → Fin 2 → ℝ := softmaxCoVRows X
  have hm : (1 : ℕ) ≤ 2 := by omega
  have hLam_mem : ∀ i, Lam i ∈ simplex 2 := softmaxCoVRows_mem_simplex hm X
  have hLam_pos : ∀ i j, 0 < Lam i j := fun i j ↦ softmaxCoV_pos hm (X i) j
  have hLam_val : ∀ i j, Lam i j = 1 / 2 := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [Lam, X, softmaxCoVRows, softmaxCoV] <;> norm_num
  have hw00 : w2Sq (benchDict 0) (benchDict 0) = 0 := w2Sq_self _
  have hw11 : w2Sq (benchDict 1) (benchDict 1) = 0 := w2Sq_self _
  have hw01 : w2Sq (benchDict 0) (benchDict 1) = 4 := by
    rw [w2Sq_def]
    simp only [benchDict, Matrix.cons_val_zero, Matrix.cons_val_one,
      TauCeti.wassersteinEDist_dirac_dirac two_ne_zero]
    rw [edist_dist, dist_benchPoint0_benchPoint2, ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  have hw10 : w2Sq (benchDict 1) (benchDict 0) = 4 := by
    rw [w2Sq_comm, hw01]
  have hreg_Lam : geomSparseReg benchDict Lam benchDict benchDict_feasible benchDict_feasible =
      4 := by
    rw [geomSparseReg_def]
    simp only [Fin.sum_univ_two, hLam_val, hw00, hw01, hw10, hw11]
    norm_num
  have hreg_C : geomSparseReg benchDict benchAssign benchDict benchDict_feasible
      benchDict_feasible = 0 := by
    rw [geomSparseReg_def]
    simp [Fin.sum_univ_two, benchAssign]
  have hmin_cost : minNearestAtomCost hm benchDict benchDict benchDict_feasible
      benchDict_feasible = 0 := by
    refine le_antisymm ?_ ?_
    · rw [← hreg_C]
      exact minNearestAtomCost_le_geomSparseReg hm benchDict benchDict benchDict_feasible
        benchDict_feasible benchAssign_isBinary.mem_simplex
    · rw [minNearestAtomCost_def]
      exact Finset.sum_nonneg fun i _ ↦ Finset.le_inf' _ _ fun j _ ↦ w2Sq_nonneg _ _
  have hbary0 : bary benchDict (benchAssign 0) benchDict_feasible
      (benchAssign_isBinary.mem_simplex 0) = benchDict 0 :=
    bary_single benchDict (benchAssign 0) benchDict_feasible
      (benchAssign_isBinary.mem_simplex 0) (j₀ := 0) (by simp [benchAssign])
  have hbary1 : bary benchDict (benchAssign 1) benchDict_feasible
      (benchAssign_isBinary.mem_simplex 1) = benchDict 1 :=
    bary_single benchDict (benchAssign 1) benchDict_feasible
      (benchAssign_isBinary.mem_simplex 1) (j₀ := 1) (by simp [benchAssign])
  have hobj_C : geoswdlObj 1 benchDict benchAssign benchDict benchDict_feasible
      benchAssign_isBinary.mem_simplex benchDict_feasible = 0 := by
    rw [geoswdlObj_def, wdlLoss_def]
    simp [Fin.sum_univ_two, hbary0, hbary1, hreg_C]
  have hval_geo : geoswdlVal 2 1 benchDict benchDict_feasible = 0 := by
    refine le_antisymm ?_ (geoswdlVal_nonneg hm zero_le_one benchDict benchDict_feasible)
    exact (geoswdlVal_le zero_le_one benchDict benchAssign benchDict benchDict_feasible
      benchAssign_isBinary.mem_simplex benchDict_feasible).trans_eq hobj_C
  have hval_km : wassersteinKMeansVal 2 benchDict benchDict_feasible = 0 := by
    refine le_antisymm ?_ ?_
    · exact (wassersteinKMeansVal_le benchDict benchDict_feasible benchAssign
        benchAssign_isBinary benchDict benchDict_feasible).trans_eq
        ((wassersteinKMeansObj_eq_geomSparseReg benchAssign benchDict benchDict
          benchDict_feasible benchDict_feasible).trans hreg_C)
    · exact wassersteinKMeansVal_nonneg hm benchDict benchDict_feasible
  exact ⟨benchDict, benchDict_feasible, benchAssign, benchAssign_isBinary, X,
    hLam_mem, hLam_pos, hreg_Lam, hreg_C, hmin_cost, hobj_C, hval_geo, hval_km⟩

end SanityCheck

end Papers.arxiv_2210_12135
