module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher Brissette, Andy Huang, George
   Slota, "Parallel coarsening of graph data with spectral guarantees", arXiv:2204.11757 (v1),
   https://arxiv.org/abs/2204.11757. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import PaperLib.Combinatorics.SpectralGraph.NormalizedLaplacian

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Finset.Card
import Mathlib.Logic.Relation
import Mathlib.Order.Setoid.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Core Definitions for Spectral Graph Coarsening and Lifting (`arXiv:2204.11757v1`)

This module formalizes the graph-theoretic carriers and Definitions 1–2 of Brissette, Huang, and
Slota, *"Parallel coarsening of graph data with spectral guarantees"* (`arXiv:2204.11757v1`,
`main.tex:104-118`):

- `SymmetricWeightGraph V`: symmetric, nonnegative real-weighted graphs (allowing self-loops,
  which arise naturally upon coarsening and lifting merged adjacent vertices), with canonical
  unit-weight embedding `ofSimpleGraph` from `SimpleGraph`.
- Normalized adjacency matrix `normAdjMatrix`, normalized Laplacian `normLaplacian` (agreeing
  exactly with `SimpleGraph.normLapMatrix` from
  `PaperLib.Combinatorics.SpectralGraph.NormalizedLaplacian` on unit-weight simple graphs),
  ascending normalized Laplacian eigenvalues `normLapEigenvalue`, `ℓ_∞` spectral distance
  `spectralInfDist`, normalized adjacency row vector `normAdjVec`, and `ℓ_1` row discrepancy
  `normAdjL1Dist`.
- **Definition 1** (`main.tex:105-107`): coarsened graph `coarsen G π` along a partition map
  `π : V → Vc`, with specializations `coarsenPair` and `coarsenMerges`.
- **Definition 2** (`main.tex:109-111`): lifted graph `lift G π` on the original vertex set `V`,
  with specializations `liftPair` and `liftMerges`.
-/

public section

open Finset Matrix

namespace Papers.arxiv_2204_11757

/-! ### 1. Symmetric Nonnegative Weighted Graphs (Allowing Self-Loops) -/

/-- A symmetric, nonnegative real-weighted undirected graph on vertex type `V`, allowing
nonnegative self-loop weights (as produced by graph coarsening and lifting). -/
@[ext]
structure SymmetricWeightGraph (V : Type*) where
  /-- Symmetric nonnegative edge weight `w(u, v) ≥ 0`. -/
  weight : V → V → ℝ
  /-- Edge weights are nonnegative. -/
  weight_nonneg : ∀ u v, 0 ≤ weight u v
  /-- Edge weights are symmetric. -/
  weight_symm : ∀ u v, weight u v = weight v u

attribute [nolint defsWithUnderscore] SymmetricWeightGraph.weight

namespace SymmetricWeightGraph

variable {V W : Type*}

/-- Canonical unit-weight embedding of a `SimpleGraph V` into `SymmetricWeightGraph V`. -/
@[nolint defsWithUnderscore]
noncomputable def ofSimpleGraph (H : SimpleGraph V) : SymmetricWeightGraph V where
  weight u v := by classical exact if H.Adj u v then 1 else 0
  weight_nonneg u v := by classical split_ifs <;> norm_num
  weight_symm u v := by classical simp only [H.adj_comm]

theorem ofSimpleGraph_weight_def (H : SimpleGraph V) [DecidableRel H.Adj] (u v : V) :
    (ofSimpleGraph H).weight u v = if H.Adj u v then 1 else 0 := by
  classical
  unfold ofSimpleGraph
  dsimp only
  split_ifs <;> rfl

theorem ofSimpleGraph_weight_of_adj {H : SimpleGraph V} {u v : V} (h : H.Adj u v) :
    (ofSimpleGraph H).weight u v = 1 := by
  classical
  simp [ofSimpleGraph_weight_def, h]

theorem ofSimpleGraph_weight_of_not_adj {H : SimpleGraph V} {u v : V} (h : ¬ H.Adj u v) :
    (ofSimpleGraph H).weight u v = 0 := by
  classical
  simp [ofSimpleGraph_weight_def, h]

theorem ofSimpleGraph_weight_self (H : SimpleGraph V) (u : V) :
    (ofSimpleGraph H).weight u u = 0 :=
  ofSimpleGraph_weight_of_not_adj (H.loopless.irrefl u)

/-- Underlying loopless support simple graph whose edges are distinct vertex pairs with strictly
positive weight. -/
@[nolint defsWithUnderscore]
def supportGraph (G : SymmetricWeightGraph V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ 0 < G.weight u v
  symm := ⟨fun _ _ ⟨hne, hw⟩ ↦ ⟨hne.symm, by rwa [G.weight_symm]⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

theorem supportGraph_adj (G : SymmetricWeightGraph V) (u v : V) :
    G.supportGraph.Adj u v ↔ u ≠ v ∧ 0 < G.weight u v := by rfl

@[simp]
theorem ofSimpleGraph_supportGraph (H : SimpleGraph V) :
    (ofSimpleGraph H).supportGraph = H := by
  classical
  ext u v
  rw [supportGraph_adj, ofSimpleGraph_weight_def]
  constructor
  · rintro ⟨_, hpos⟩
    by_contra h
    simp [h] at hpos
  · intro hadj
    exact ⟨hadj.ne, by simp [hadj]⟩

/-- A symmetric weighted graph is connected when its support simple graph is connected. -/
@[nolint defsWithUnderscore]
def Connected (G : SymmetricWeightGraph V) : Prop :=
  G.supportGraph.Connected

theorem connected_iff (G : SymmetricWeightGraph V) :
    G.Connected ↔ G.supportGraph.Connected := by rfl

theorem ofSimpleGraph_connected_iff (H : SimpleGraph V) :
    (ofSimpleGraph H).Connected ↔ H.Connected := by
  simp [Connected]

/-! ### 2. Degrees, Normalized Adjacency, Normalized Laplacian, and Spectrum -/

section FiniteGraph

variable [Fintype V]

/-- The weighted degree `d_u = ∑ v, w(u, v)` of vertex `u` (including any self-loop weight). -/
@[nolint defsWithUnderscore]
def weightedDegree (G : SymmetricWeightGraph V) (u : V) : ℝ :=
  ∑ v : V, G.weight u v

/-- Evaluation formula for `weightedDegree`. -/
theorem weightedDegree_eq_sum (G : SymmetricWeightGraph V) (u : V) :
    G.weightedDegree u = ∑ v : V, G.weight u v := by rfl

/-- Weighted degree is always nonnegative. -/
theorem weightedDegree_nonneg (G : SymmetricWeightGraph V) (u : V) :
    0 ≤ G.weightedDegree u :=
  Finset.sum_nonneg fun v _ ↦ G.weight_nonneg u v

/-- Every edge weight is bounded above by its endpoint's weighted degree. -/
theorem weight_le_weightedDegree (G : SymmetricWeightGraph V) (u v : V) :
    G.weight u v ≤ G.weightedDegree u :=
  Finset.single_le_sum (fun x _ ↦ G.weight_nonneg u x) (Finset.mem_univ v)

/-- For distinct vertices `u ≠ v`, `w(u, x) + w(v, x) ≤ d_x`. -/
theorem weight_add_weight_le_weightedDegree (G : SymmetricWeightGraph V) {u v : V}
    (huv : u ≠ v) (x : V) :
    G.weight u x + G.weight v x ≤ G.weightedDegree x := by
  classical
  have hsub : ({u, v} : Finset V) ⊆ Finset.univ := Finset.subset_univ _
  have hle : ∑ z ∈ ({u, v} : Finset V), G.weight x z ≤ ∑ z : V, G.weight x z :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun z _ _ ↦ G.weight_nonneg x z
  rw [Finset.sum_pair huv, G.weight_symm x u, G.weight_symm x v] at hle
  exact hle

/-- Standing hypothesis from `main.tex:104`: no vertex has degree zero. -/
@[nolint defsWithUnderscore]
def HasPosDegrees (G : SymmetricWeightGraph V) : Prop :=
  ∀ u : V, 0 < G.weightedDegree u

/-- Pointwise characterization of `HasPosDegrees`. -/
theorem hasPosDegrees_iff (G : SymmetricWeightGraph V) :
    G.HasPosDegrees ↔ ∀ u : V, 0 < G.weightedDegree u := by rfl

/-- Extract positivity of a vertex degree from `G.HasPosDegrees`. -/
theorem HasPosDegrees.pos {G : SymmetricWeightGraph V} (h : G.HasPosDegrees) (u : V) :
    0 < G.weightedDegree u :=
  h u

/-- On a nontrivial vertex set, connectedness implies strictly positive degrees everywhere. -/
theorem Connected.hasPosDegrees [Nontrivial V] {G : SymmetricWeightGraph V} (hG : G.Connected) :
    G.HasPosDegrees := by
  intro u
  obtain ⟨v, huv⟩ := exists_ne u
  obtain ⟨w⟩ := hG.preconnected u v
  cases w with
  | nil => exact absurd rfl huv
  | @cons _ z _ hadj _ =>
      have hpos : 0 < G.weight u z := hadj.2
      exact lt_of_lt_of_le hpos (G.weight_le_weightedDegree u z)

/-- `weightedDegree` of `ofSimpleGraph H` equals the simple-graph degree cast to `ℝ`. -/
theorem ofSimpleGraph_weightedDegree (H : SimpleGraph V) [DecidableRel H.Adj] (u : V) :
    (ofSimpleGraph H).weightedDegree u = (H.degree u : ℝ) := by
  rw [weightedDegree, SimpleGraph.degree]
  simp_rw [ofSimpleGraph_weight_def]
  rw [Finset.sum_boole]
  congr 1
  congr 1
  ext v
  simp [SimpleGraph.mem_neighborFinset]

/-- Normalized adjacency row vector `w_u / d_u` of vertex `u` (`main.tex:114-117`). -/
@[nolint defsWithUnderscore]
noncomputable def normAdjVec (G : SymmetricWeightGraph V) (u : V) : V → ℝ :=
  fun x ↦ G.weight u x / G.weightedDegree u

/-- Coordinate evaluation formula for `normAdjVec`. -/
theorem normAdjVec_apply (G : SymmetricWeightGraph V) (u x : V) :
    G.normAdjVec u x = G.weight u x / G.weightedDegree u := by rfl

/-- Every entry of `normAdjVec G u` is nonnegative. -/
theorem normAdjVec_nonneg (G : SymmetricWeightGraph V) (u x : V) :
    0 ≤ G.normAdjVec u x :=
  div_nonneg (G.weight_nonneg u x) (G.weightedDegree_nonneg u)

/-- For any vertex of positive degree, the entries of `normAdjVec G u` sum to `1`. -/
theorem sum_normAdjVec (G : SymmetricWeightGraph V) {u : V} (hu : 0 < G.weightedDegree u) :
    ∑ x : V, G.normAdjVec u x = 1 := by
  simp only [normAdjVec, ← Finset.sum_div, ← G.weightedDegree_eq_sum]
  exact div_self hu.ne'

/-- The `ℓ_1` discrepancy `‖w_u / d_u - w_v / d_v‖_1` between normalized adjacency vectors of
vertices `u` and `v` (`main.tex:114, 123`). -/
@[nolint defsWithUnderscore]
noncomputable def normAdjL1Dist (G : SymmetricWeightGraph V) (u v : V) : ℝ :=
  ∑ x : V, |G.normAdjVec u x - G.normAdjVec v x|

/-- Sum formula for `normAdjL1Dist`. -/
theorem normAdjL1Dist_eq_sum (G : SymmetricWeightGraph V) (u v : V) :
    G.normAdjL1Dist u v = ∑ x : V, |G.normAdjVec u x - G.normAdjVec v x| := by rfl

/-- `normAdjL1Dist` is nonnegative. -/
theorem normAdjL1Dist_nonneg (G : SymmetricWeightGraph V) (u v : V) :
    0 ≤ G.normAdjL1Dist u v :=
  Finset.sum_nonneg fun x _ ↦ abs_nonneg (G.normAdjVec u x - G.normAdjVec v x)

/-- `normAdjL1Dist` vanishes on identical vertices. -/
@[simp]
theorem normAdjL1Dist_self (G : SymmetricWeightGraph V) (u : V) :
    G.normAdjL1Dist u u = 0 := by
  exact Finset.sum_eq_zero fun x _ ↦ by rw [sub_self (G.normAdjVec u x), abs_zero]

/-- `normAdjL1Dist` is symmetric. -/
theorem normAdjL1Dist_comm (G : SymmetricWeightGraph V) (u v : V) :
    G.normAdjL1Dist u v = G.normAdjL1Dist v u := by
  refine Finset.sum_congr rfl fun x _ ↦ abs_sub_comm (G.normAdjVec u x) (G.normAdjVec v x)

/-- Triangle inequality for `normAdjL1Dist`. -/
theorem normAdjL1Dist_triangle (G : SymmetricWeightGraph V) (u v w : V) :
    G.normAdjL1Dist u w ≤ G.normAdjL1Dist u v + G.normAdjL1Dist v w := by
  rw [normAdjL1Dist, normAdjL1Dist, normAdjL1Dist, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun x _ ↦
    abs_sub_le (G.normAdjVec u x) (G.normAdjVec v x) (G.normAdjVec w x)

/-- `normAdjL1Dist G u v = 0` iff `normAdjVec G u = normAdjVec G v`. -/
theorem normAdjL1Dist_eq_zero_iff (G : SymmetricWeightGraph V) (u v : V) :
    G.normAdjL1Dist u v = 0 ↔ G.normAdjVec u = G.normAdjVec v := by
  rw [normAdjL1Dist,
    Finset.sum_eq_zero_iff_of_nonneg (fun x _ ↦ abs_nonneg (G.normAdjVec u x - G.normAdjVec v x))]
  constructor
  · intro h
    ext x
    exact sub_eq_zero.mp (abs_eq_zero.mp (h x (Finset.mem_univ x)))
  · intro h x _
    rw [h, sub_self, abs_zero]

/-- The symmetric normalized adjacency matrix `M_G = D_G^{-1/2} W_G D_G^{-1/2}`, with entry
`(u, v)` equal to `w(u, v) / (√d_u · √d_v)`. -/
@[nolint defsWithUnderscore]
noncomputable def normAdjMatrix (G : SymmetricWeightGraph V) : Matrix V V ℝ :=
  Matrix.of fun u v ↦
    G.weight u v / (Real.sqrt (G.weightedDegree u) * Real.sqrt (G.weightedDegree v))

theorem normAdjMatrix_apply (G : SymmetricWeightGraph V) (u v : V) :
    G.normAdjMatrix u v =
      G.weight u v / (Real.sqrt (G.weightedDegree u) * Real.sqrt (G.weightedDegree v)) := by rfl

/-- `G.normAdjMatrix` is symmetric. -/
theorem isSymm_normAdjMatrix (G : SymmetricWeightGraph V) : G.normAdjMatrix.IsSymm := by
  ext u v
  simp only [Matrix.transpose_apply, normAdjMatrix_apply, G.weight_symm v u, mul_comm]

/-- `G.normAdjMatrix` is Hermitian. -/
theorem isHermitian_normAdjMatrix (G : SymmetricWeightGraph V) : G.normAdjMatrix.IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr G.isSymm_normAdjMatrix

/-- The symmetric normalized Laplacian `ℒ(G) = D_G^{-1/2} (D_G - W_G) D_G^{-1/2}` (with the
Moore–Penrose convention `0` at isolated vertices), which equals `I - D_G^{-1/2} W_G D_G^{-1/2}`
whenever `G.HasPosDegrees` (`main.tex:117`). -/
@[nolint defsWithUnderscore]
noncomputable def normLaplacian (G : SymmetricWeightGraph V) : Matrix V V ℝ :=
  let _ := Classical.decEq V
  Matrix.diagonal (fun u ↦ if G.weightedDegree u = 0 then (0 : ℝ) else 1) - G.normAdjMatrix

/-- Entrywise formula for `G.normLaplacian`. -/
theorem normLaplacian_apply [DecidableEq V] (G : SymmetricWeightGraph V) (u v : V) :
    G.normLaplacian u v =
      (if u = v then (if G.weightedDegree u = 0 then (0 : ℝ) else 1) else 0) -
        G.normAdjMatrix u v := by
  classical
  unfold normLaplacian
  simp only [Matrix.sub_apply, Matrix.diagonal_apply]
  refine congrArg (· - G.normAdjMatrix u v) ?_
  congr!

/-- When all vertex degrees are strictly positive, `ℒ(G) = I - M_G`. -/
theorem normLaplacian_eq_one_sub [DecidableEq V] {G : SymmetricWeightGraph V}
    (hpos : G.HasPosDegrees) :
    G.normLaplacian = 1 - G.normAdjMatrix := by
  ext u v
  rw [normLaplacian_apply, Matrix.sub_apply, Matrix.one_apply]
  simp [(hpos u).ne']

/-- `G.normLaplacian` is symmetric. -/
theorem isSymm_normLaplacian (G : SymmetricWeightGraph V) : G.normLaplacian.IsSymm := by
  classical
  ext u v
  rw [Matrix.transpose_apply, normLaplacian_apply, normLaplacian_apply,
    ← G.isSymm_normAdjMatrix.apply u v]
  by_cases huv : u = v
  · subst huv; rfl
  · simp [huv, Ne.symm huv]

/-- `G.normLaplacian` is Hermitian. -/
theorem isHermitian_normLaplacian (G : SymmetricWeightGraph V) : G.normLaplacian.IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr G.isSymm_normLaplacian

/-- `ofSimpleGraph` recovers `SimpleGraph.normLapMatrix` identically. -/
theorem ofSimpleGraph_normLaplacian [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj] :
    (ofSimpleGraph H).normLaplacian = H.normLapMatrix := by
  ext u v
  rw [normLaplacian_apply, normAdjMatrix_apply, ofSimpleGraph_weight_def,
    ofSimpleGraph_weightedDegree, ofSimpleGraph_weightedDegree, SimpleGraph.normLapMatrix_def,
    Matrix.of_apply]
  by_cases huv : u = v
  · subst huv
    simp
  · simp only [huv, ↓reduceIte, zero_sub]
    by_cases hadj : H.Adj u v
    · simp [hadj, Real.sqrt_mul (Nat.cast_nonneg (H.degree u)), one_div]
    · simp [hadj]

/-- Sorted ascending eigenvalues `Λ(G) : Fin (Fintype.card V) → ℝ` of `G.normLaplacian`
(`main.tex:117`). -/
@[nolint defsWithUnderscore]
noncomputable def normLapEigenvalue (G : SymmetricWeightGraph V) : Fin (Fintype.card V) → ℝ :=
  let _ := Classical.decEq V
  fun i ↦ G.isHermitian_normLaplacian.eigenvalues₀ i.rev

/-- Evaluation formula for `G.normLapEigenvalue`. -/
theorem normLapEigenvalue_apply [DecidableEq V] (G : SymmetricWeightGraph V)
    (i : Fin (Fintype.card V)) :
    G.normLapEigenvalue i = G.isHermitian_normLaplacian.eigenvalues₀ i.rev := by
  classical
  unfold normLapEigenvalue
  convert (rfl : G.isHermitian_normLaplacian.eigenvalues₀ i.rev = _)

/-- `G.normLapEigenvalue` is monotone nondecreasing. -/
theorem normLapEigenvalue_mono (G : SymmetricWeightGraph V) : Monotone G.normLapEigenvalue := by
  classical
  intro i j hij
  rw [normLapEigenvalue_apply, normLapEigenvalue_apply]
  exact G.isHermitian_normLaplacian.eigenvalues₀_antitone (Fin.rev_le_rev.mpr hij)

/-- Orthonormal-basis uniqueness for the sorted ascending eigenvalues of `G.normLaplacian`. -/
theorem normLapEigenvalue_eq_of_orthonormalBasis (G : SymmetricWeightGraph V)
    (B : OrthonormalBasis (Fin (Fintype.card V)) ℝ (EuclideanSpace ℝ V))
    (lam : Fin (Fintype.card V) → ℝ) (hlam : Monotone lam)
    (hBeig : ∀ k, G.normLaplacian *ᵥ ⇑(B k) = lam k • ⇑(B k)) :
    G.normLapEigenvalue = lam := by
  classical
  let B' := B.reindex Fin.revPerm
  let μ : Fin (Fintype.card V) → ℝ := fun k ↦ lam k.rev
  have hμ : Antitone μ := fun i j hij ↦ hlam (Fin.rev_le_rev.mpr hij)
  have hS : (Matrix.toEuclideanLin G.normLaplacian).IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr G.isHermitian_normLaplacian
  have hw : ∀ k, Matrix.toEuclideanLin G.normLaplacian (B' k) = μ k • B' k := fun k ↦ by
    ext v
    have hk := congr_fun (hBeig k.rev) v
    simpa [B', μ, Matrix.toLpLin_apply] using hk
  have heig0 : G.isHermitian_normLaplacian.eigenvalues₀ = μ := by
    simpa only [Matrix.IsHermitian.eigenvalues₀] using
      hS.eigenvalues_eq_of_eigenbasis finrank_euclideanSpace B' hμ hw
  funext i
  rw [normLapEigenvalue_apply, heig0]
  simp [μ]

/-- Spectral membership characterization: `μ ∈ Set.range G.normLapEigenvalue` iff `G.normLaplacian`
admits a nonzero real eigenvector with eigenvalue `μ`. -/
theorem mem_range_normLapEigenvalue_iff (G : SymmetricWeightGraph V) (μ : ℝ) :
    μ ∈ Set.range G.normLapEigenvalue ↔
      ∃ y : V → ℝ, y ≠ 0 ∧ G.normLaplacian *ᵥ y = μ • y := by
  classical
  let hA := G.isHermitian_normLaplacian
  let e : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  let b := hA.eigenvectorBasis
  constructor
  · rintro ⟨i, rfl⟩
    refine ⟨⇑(b (e i.rev)), fun h0 ↦ ?_, ?_⟩
    · have hnorm := b.orthonormal.1 (e i.rev)
      have hz : b (e i.rev) = 0 := by ext w; exact congr_fun h0 w
      simp [hz] at hnorm
    · rw [normLapEigenvalue_apply, ← hA.eigenvalues_apply_equivOfCardEq i.rev]
      exact hA.mulVec_eigenvectorBasis (e i.rev)
  · rintro ⟨y, hy0, hy⟩
    let x : EuclideanSpace ℝ V := WithLp.toLp 2 y
    have hx0 : x ≠ 0 := fun h ↦ hy0 (by ext w; exact congr_fun (congrArg WithLp.ofLp h) w)
    have hrepr0 : b.repr x ≠ 0 := by simpa using hx0
    obtain ⟨v, hv⟩ : ∃ v : V, b.repr x v ≠ 0 := by
      by_contra h
      push Not at h
      exact hrepr0 (by ext w; exact h w)
    refine ⟨(e.symm v).rev, ?_⟩
    rw [normLapEigenvalue_apply, Fin.rev_rev, ← hA.eigenvalues_apply_equivOfCardEq (e.symm v),
      e.apply_symm_apply]
    have h1 : inner ℝ (b v) (WithLp.toLp 2 (G.normLaplacian *ᵥ y)) =
        hA.eigenvalues v * b.repr x v := by
      rw [b.repr_apply_apply]
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, x]
      rw [dotProduct_comm, ← G.isSymm_normLaplacian.dotProduct_mulVec_comm,
        hA.mulVec_eigenvectorBasis v, dotProduct_smul, smul_eq_mul, dotProduct_comm]
    have h2 : inner ℝ (b v) (WithLp.toLp 2 (G.normLaplacian *ᵥ y)) = μ * b.repr x v := by
      have hsmul : WithLp.toLp 2 (G.normLaplacian *ᵥ y) = μ • x := by ext w; simp [x, hy]
      rw [hsmul, inner_smul_right, b.repr_apply_apply]
    exact mul_right_cancel₀ hv (h1.symm.trans h2)

/-- The `ℓ_∞` spectral distance `‖Λ(G) - Λ(H)‖_∞` between sorted normalized Laplacian eigenvalue
vectors (`main.tex:114, 123`). -/
@[nolint defsWithUnderscore]
noncomputable def spectralInfDist (G H : SymmetricWeightGraph V) : ℝ :=
  ‖G.normLapEigenvalue - H.normLapEigenvalue‖

/-- `spectralInfDist` is nonnegative. -/
theorem spectralInfDist_nonneg (G H : SymmetricWeightGraph V) :
    0 ≤ spectralInfDist G H :=
  norm_nonneg _

/-- `spectralInfDist` from a graph to itself is `0`. -/
@[simp]
theorem spectralInfDist_self (G : SymmetricWeightGraph V) :
    spectralInfDist G G = 0 := by
  rw [spectralInfDist, sub_self G.normLapEigenvalue, norm_zero]

/-- `spectralInfDist` is symmetric. -/
theorem spectralInfDist_comm (G H : SymmetricWeightGraph V) :
    spectralInfDist G H = spectralInfDist H G :=
  norm_sub_rev _ _

/-- Triangle inequality for `spectralInfDist`. -/
theorem spectralInfDist_triangle (G₁ G₂ G₃ : SymmetricWeightGraph V) :
    spectralInfDist G₁ G₃ ≤ spectralInfDist G₁ G₂ + spectralInfDist G₂ G₃ :=
  norm_sub_le_norm_sub_add_norm_sub _ _ _

/-- Every coordinate difference `|Λ(G)_i - Λ(H)_i|` is bounded by `spectralInfDist G H`. -/
theorem abs_normLapEigenvalue_sub_le_spectralInfDist (G H : SymmetricWeightGraph V)
    (i : Fin (Fintype.card V)) :
    |G.normLapEigenvalue i - H.normLapEigenvalue i| ≤ spectralInfDist G H := by
  simpa only [spectralInfDist, Pi.sub_apply, Real.norm_eq_abs] using
    norm_le_pi_norm (G.normLapEigenvalue - H.normLapEigenvalue) i

/-- `spectralInfDist G H ≤ C` (for `0 ≤ C`) iff every sorted eigenvalue pair differs by at most
`C`. -/
theorem spectralInfDist_le_iff {G H : SymmetricWeightGraph V} {C : ℝ} (hC : 0 ≤ C) :
    spectralInfDist G H ≤ C ↔
      ∀ i : Fin (Fintype.card V), |G.normLapEigenvalue i - H.normLapEigenvalue i| ≤ C := by
  rw [spectralInfDist, pi_norm_le_iff_of_nonneg hC]
  simp only [Pi.sub_apply, Real.norm_eq_abs]

/-- `spectralInfDist G H = 0` iff `G` and `H` have identical sorted normalized Laplacian spectra. -/
theorem spectralInfDist_eq_zero_iff (G H : SymmetricWeightGraph V) :
    spectralInfDist G H = 0 ↔ G.normLapEigenvalue = H.normLapEigenvalue :=
  norm_sub_eq_zero_iff

/-! ### 3. Definition 1 (Coarsened Graph) and Definition 2 (Lift) -/

/-- The fiber `{x : V | π x = c}` of a supernode `c` under a coarsening map `π : V → Vc`. -/
@[nolint defsWithUnderscore]
noncomputable def fiber {Vc : Type*} (π : V → Vc) (c : Vc) : Finset V :=
  let _ := Classical.decEq Vc
  Finset.univ.filter fun x ↦ π x = c

theorem mem_fiber {Vc : Type*} (π : V → Vc) {c : Vc} {x : V} :
    x ∈ fiber π c ↔ π x = c := by
  classical
  unfold fiber
  simp

theorem self_mem_fiber {Vc : Type*} (π : V → Vc) (u : V) :
    u ∈ fiber π (π u) :=
  (mem_fiber π).mpr rfl

theorem fiber_nonempty_of_surjective {Vc : Type*} {π : V → Vc} (hπ : Function.Surjective π)
    (c : Vc) : (fiber π c).Nonempty := by
  obtain ⟨u, rfl⟩ := hπ c
  exact ⟨u, self_mem_fiber π u⟩

theorem fiber_card_pos {Vc : Type*} (π : V → Vc) (u : V) :
    0 < (fiber π (π u)).card :=
  Finset.card_pos.mpr ⟨u, self_mem_fiber π u⟩

/-- **Definition 1** (`main.tex:105-107`): the coarsened graph `G_c` formed by merging vertices
with the same image under `π : V → Vc` into supernodes `c ∈ Vc`, with supernode edge weights
`w_c(c₁, c₂) = ∑_{x ∈ fiber π c₁} ∑_{y ∈ fiber π c₂} w(x, y)`. -/
@[nolint defsWithUnderscore]
noncomputable def coarsen (G : SymmetricWeightGraph V) {Vc : Type*} (π : V → Vc) :
    SymmetricWeightGraph Vc where
  weight c₁ c₂ := ∑ x ∈ fiber π c₁, ∑ y ∈ fiber π c₂, G.weight x y
  weight_nonneg _ _ :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ G.weight_nonneg _ _
  weight_symm c₁ c₂ := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ G.weight_symm x y

theorem coarsen_weight (G : SymmetricWeightGraph V) {Vc : Type*} (π : V → Vc) (c₁ c₂ : Vc) :
    (G.coarsen π).weight c₁ c₂ = ∑ x ∈ fiber π c₁, ∑ y ∈ fiber π c₂, G.weight x y := by rfl

/-- The weighted degree of a supernode `c` in `G.coarsen π` is the sum of the degrees of its
constituent vertices. -/
theorem coarsen_weightedDegree (G : SymmetricWeightGraph V) {Vc : Type*} [Fintype Vc]
    (π : V → Vc) (c : Vc) :
    (G.coarsen π).weightedDegree c = ∑ x ∈ fiber π c, G.weightedDegree x := by
  classical
  rw [weightedDegree]
  simp only [coarsen_weight]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [weightedDegree]
  have hpart :
      ∑ c' : Vc, ∑ y ∈ fiber π c', G.weight x y =
        ∑ y ∈ Finset.univ.biUnion (fun c' : Vc ↦ fiber π c'), G.weight x y := by
    rw [Finset.sum_biUnion]
    intro a _ b _ hab
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro y ha hb
    exact hab (((mem_fiber π).mp ha).symm.trans ((mem_fiber π).mp hb))
  rw [hpart]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext y
  simp [mem_fiber]

/-- Coarsening along a surjective map preserves strictly positive degrees. -/
theorem coarsen_hasPosDegrees {G : SymmetricWeightGraph V} {Vc : Type*} [Fintype Vc]
    {π : V → Vc} (hpos : G.HasPosDegrees) (hπ : Function.Surjective π) :
    (G.coarsen π).HasPosDegrees := by
  intro c
  rw [coarsen_weightedDegree]
  obtain ⟨u, hu⟩ := fiber_nonempty_of_surjective hπ c
  exact Finset.sum_pos (fun x _ ↦ hpos x) ⟨u, hu⟩

/-- Coarsening is associative under composition of partition maps. -/
theorem coarsen_comp (G : SymmetricWeightGraph V) {V₁ V₂ : Type*} [Fintype V₁]
    (π₁ : V → V₁) (π₂ : V₁ → V₂) :
    (G.coarsen π₁).coarsen π₂ = G.coarsen (π₂ ∘ π₁) := by
  classical
  have hsum : ∀ (c : V₂) (f : V → ℝ),
      ∑ a ∈ fiber π₂ c, ∑ x ∈ fiber π₁ a, f x = ∑ x ∈ fiber (π₂ ∘ π₁) c, f x := by
    intro c f
    rw [← Finset.sum_biUnion]
    · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext x
      simp [mem_fiber]
    · intro a _ b _ hab
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x ha hb
      exact hab (((mem_fiber π₁).mp ha).symm.trans ((mem_fiber π₁).mp hb))
  ext c₁ c₂
  simp only [coarsen_weight]
  have hinner : ∀ a : V₁,
      ∑ b ∈ fiber π₂ c₂, ∑ x ∈ fiber π₁ a, ∑ y ∈ fiber π₁ b, G.weight x y =
        ∑ x ∈ fiber π₁ a, ∑ y ∈ fiber (π₂ ∘ π₁) c₂, G.weight x y := by
    intro a
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ ↦ hsum c₂ (fun y ↦ G.weight x y)
  simp_rw [hinner]
  exact hsum c₁ (fun x ↦ ∑ y ∈ fiber (π₂ ∘ π₁) c₂, G.weight x y)

/-- **Definition 2** (`main.tex:109-111`): the lift `Ĝ` of the coarsening `G.coarsen π` back to
the original vertex set `V`, with weights
`ŵ(u, v) = (∑_{x ∈ u_c} ∑_{y ∈ v_c} w(x, y)) / (|u_c| · |v_c|)`. -/
@[nolint defsWithUnderscore]
noncomputable def lift (G : SymmetricWeightGraph V) {Vc : Type*} (π : V → Vc) :
    SymmetricWeightGraph V where
  weight u v :=
    (G.coarsen π).weight (π u) (π v) /
      (((fiber π (π u)).card : ℝ) * ((fiber π (π v)).card : ℝ))
  weight_nonneg u v :=
    div_nonneg ((G.coarsen π).weight_nonneg _ _) (by positivity)
  weight_symm u v := by
    rw [(G.coarsen π).weight_symm (π u) (π v), mul_comm]

theorem lift_weight (G : SymmetricWeightGraph V) {Vc : Type*} (π : V → Vc) (u v : V) :
    (G.lift π).weight u v =
      (G.coarsen π).weight (π u) (π v) /
        (((fiber π (π u)).card : ℝ) * ((fiber π (π v)).card : ℝ)) := by rfl

/-- In the lifted graph `G.lift π`, every vertex `u` has degree `d_c(π u) / |fiber π (π u)|`. -/
theorem lift_weightedDegree (G : SymmetricWeightGraph V) {Vc : Type*} [Fintype Vc]
    (π : V → Vc) (u : V) :
    (G.lift π).weightedDegree u =
      (G.coarsen π).weightedDegree (π u) / ((fiber π (π u)).card : ℝ) := by
  classical
  rw [weightedDegree]
  have hpart :
      ∑ v : V, (G.lift π).weight u v =
        ∑ c : Vc, ∑ v ∈ fiber π c, (G.lift π).weight u v := by
    rw [← Finset.sum_biUnion]
    · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext v
      simp [mem_fiber]
    · intro a _ b _ hab
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro v ha hb
      exact hab (((mem_fiber π).mp ha).symm.trans ((mem_fiber π).mp hb))
  rw [hpart, weightedDegree, Finset.sum_div]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hconst : ∀ v ∈ fiber π c,
      (G.lift π).weight u v =
        (G.coarsen π).weight (π u) c / (((fiber π (π u)).card : ℝ) * ((fiber π c).card : ℝ)) := by
    intro v hv
    rw [lift_weight, (mem_fiber π).mp hv]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  by_cases hc : (fiber π c).card = 0
  · have hfe : fiber π c = ∅ := Finset.card_eq_zero.mp hc
    have hw0 : (G.coarsen π).weight (π u) c = 0 := by
      rw [coarsen_weight]
      simp [hfe]
    simp [hc, hw0]
  · have hc_ne : ((fiber π c).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc
    field_simp [hc_ne]

/-- Lifting preserves strictly positive vertex degrees. -/
theorem lift_hasPosDegrees {G : SymmetricWeightGraph V} {Vc : Type*}
    {π : V → Vc} (hpos : G.HasPosDegrees) :
    (G.lift π).HasPosDegrees := by
  intro u
  have hex : ∃ v : V, 0 < G.weight u v := by
    by_contra h
    push Not at h
    have h0 : G.weightedDegree u = 0 :=
      Finset.sum_eq_zero fun v _ ↦ le_antisymm (h v) (G.weight_nonneg u v)
    linarith [hpos u]
  obtain ⟨v, hv⟩ := hex
  have hcw : 0 < (G.coarsen π).weight (π u) (π v) := by
    rw [coarsen_weight]
    have h1 : G.weight u v ≤ ∑ y ∈ fiber π (π v), G.weight u y :=
      Finset.single_le_sum (fun y _ ↦ G.weight_nonneg u y) (self_mem_fiber π v)
    have h2 : ∑ y ∈ fiber π (π v), G.weight u y ≤
        ∑ x ∈ fiber π (π u), ∑ y ∈ fiber π (π v), G.weight x y :=
      Finset.single_le_sum
        (fun x _ ↦ Finset.sum_nonneg fun y _ ↦ G.weight_nonneg x y) (self_mem_fiber π u)
    linarith
  have hlw : 0 < (G.lift π).weight u v := by
    rw [lift_weight]
    exact div_pos hcw (mul_pos (Nat.cast_pos.mpr (fiber_card_pos π u))
      (Nat.cast_pos.mpr (fiber_card_pos π v)))
  exact lt_of_lt_of_le hlw ((G.lift π).weight_le_weightedDegree u v)

/-- The lift depends only on the equivalence relation induced by `π`. -/
theorem lift_eq_of_kernel_eq (G : SymmetricWeightGraph V) {V₁ V₂ : Type*}
    {π₁ : V → V₁} {π₂ : V → V₂} (hker : ∀ x y, π₁ x = π₁ y ↔ π₂ x = π₂ y) :
    G.lift π₁ = G.lift π₂ := by
  have hfib : ∀ u : V, fiber π₁ (π₁ u) = fiber π₂ (π₂ u) := by
    intro u
    ext x
    simp only [mem_fiber]
    exact hker x u
  ext u v
  simp only [lift_weight, coarsen_weight, hfib u, hfib v]

/-- Coarsening along a bijection yields a lift equal to the original graph. -/
theorem lift_of_injective (G : SymmetricWeightGraph V) {Vc : Type*}
    {π : V → Vc} (hπ : Function.Injective π) :
    G.lift π = G := by
  have hfib : ∀ u : V, fiber π (π u) = {u} := by
    intro u
    ext x
    simp [mem_fiber, hπ.eq_iff]
  ext u v
  simp [lift_weight, coarsen_weight, hfib]

end FiniteGraph

/-! ### 4. Pairwise Merges and Sequences of `s` Merges -/

section MergeQuotients

/-- Equivalence relation identifying two vertices `u, v : V` into a single supernode. -/
@[nolint defsWithUnderscore]
def pairMergeSetoid (u v : V) : Setoid V where
  r x y := x = y ∨ (x = u ∧ y = v) ∨ (x = v ∧ y = u)
  iseqv :=
    { refl := fun _ ↦ Or.inl rfl
      symm := by
        rintro x y (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
        · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      trans := by
        rintro x y z (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) (rfl | ⟨h1, rfl⟩ | ⟨h1, rfl⟩)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl ⟨h1, rfl⟩)
        · exact Or.inr (Or.inr ⟨h1, rfl⟩)
        · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
        · exact Or.inl h1.symm
        · exact Or.inl rfl
        · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
        · exact Or.inl rfl
        · exact Or.inl h1.symm }

theorem pairMergeSetoid_r_iff (u v x y : V) :
    (pairMergeSetoid u v).r x y ↔ x = y ∨ (x = u ∧ y = v) ∨ (x = v ∧ y = u) :=
  Iff.rfl

/-- Computable decidability of `pairMergeSetoid`. -/
@[nolint defsWithUnderscore]
scoped instance instDecidableRelPairMergeSetoid [DecidableEq V] (u v : V) :
    DecidableRel (pairMergeSetoid u v).r := fun x y ↦
  decidable_of_iff (x = y ∨ (x = u ∧ y = v) ∨ (x = v ∧ y = u))
    (pairMergeSetoid_r_iff u v x y).symm

/-- Canonical projection merging vertices `u` and `v` into one supernode. -/
@[nolint defsWithUnderscore]
def pairMergeProj (u v : V) : V → Quotient (pairMergeSetoid u v) :=
  Quotient.mk (pairMergeSetoid u v)

theorem pairMergeProj_surjective (u v : V) : Function.Surjective (pairMergeProj u v) :=
  Quotient.mk_surjective

theorem pairMergeProj_eq_iff (u v x y : V) :
    pairMergeProj u v x = pairMergeProj u v y ↔
      x = y ∨ (x = u ∧ y = v) ∨ (x = v ∧ y = u) :=
  Quotient.eq (r := pairMergeSetoid u v)

/-- Equivalence relation generated by a list of merge pairs `merges : List (V × V)`
(`main.tex:123`). -/
@[nolint defsWithUnderscore]
def mergeSetoid (merges : List (V × V)) : Setoid V where
  r := Relation.EqvGen fun x y ↦ (x, y) ∈ merges
  iseqv := Relation.EqvGen.is_equivalence _

/-- Characterization of the relation of `mergeSetoid`. -/
theorem mergeSetoid_r_iff (merges : List (V × V)) (x y : V) :
    (mergeSetoid merges).r x y ↔ Relation.EqvGen (fun a b ↦ (a, b) ∈ merges) x y :=
  Iff.rfl

/-- Canonical supernode projection for a sequence of merges `merges : List (V × V)`. -/
@[nolint defsWithUnderscore]
def mergeProj (merges : List (V × V)) : V → Quotient (mergeSetoid merges) :=
  Quotient.mk (mergeSetoid merges)

theorem mergeProj_surjective (merges : List (V × V)) : Function.Surjective (mergeProj merges) :=
  Quotient.mk_surjective

/-- Kernel characterization of `mergeProj`. -/
theorem mergeProj_eq_iff (merges : List (V × V)) (x y : V) :
    mergeProj merges x = mergeProj merges y ↔
      Relation.EqvGen (fun a b ↦ (a, b) ∈ merges) x y :=
  Quotient.eq (r := mergeSetoid merges)

/-- Quotient induction helper for `mergeProj`. -/
theorem mergeProj_lift {α : Type*} (merges : List (V × V)) (f : V → α)
    (hf : ∀ x y, Relation.EqvGen (fun a b ↦ (a, b) ∈ merges) x y → f x = f y) :
    ∃ g : Quotient (mergeSetoid merges) → α, ∀ x, g (mergeProj merges x) = f x :=
  ⟨Quotient.lift f hf, fun _ ↦ rfl⟩

end MergeQuotients

section MergeGraphs

variable [Fintype V]

/-- Coarsened graph obtained by merging the single pair of vertices `u` and `v`. -/
@[nolint defsWithUnderscore]
noncomputable def coarsenPair (G : SymmetricWeightGraph V) (u v : V) :
    SymmetricWeightGraph (Quotient (pairMergeSetoid u v)) :=
  G.coarsen (pairMergeProj u v)

theorem coarsenPair_eq (G : SymmetricWeightGraph V) (u v : V) :
    G.coarsenPair u v = G.coarsen (pairMergeProj u v) := by rfl

/-- Lifted graph obtained by merging the single pair of vertices `u` and `v` (`main.tex:114`). -/
@[nolint defsWithUnderscore]
noncomputable def liftPair (G : SymmetricWeightGraph V) (u v : V) :
    SymmetricWeightGraph V :=
  G.lift (pairMergeProj u v)

theorem liftPair_eq (G : SymmetricWeightGraph V) (u v : V) :
    G.liftPair u v = G.lift (pairMergeProj u v) := by rfl

/-- Lifting a pairwise merge preserves strictly positive vertex degrees. -/
theorem liftPair_hasPosDegrees {G : SymmetricWeightGraph V} {u v : V} (hpos : G.HasPosDegrees) :
    (G.liftPair u v).HasPosDegrees :=
  lift_hasPosDegrees hpos

/-- Merging a vertex with itself leaves the graph unchanged. -/
@[simp]
theorem liftPair_self (G : SymmetricWeightGraph V) (u : V) :
    G.liftPair u u = G := by
  refine G.lift_of_injective fun x y hxy ↦ ?_
  rcases (pairMergeProj_eq_iff u u x y).mp hxy with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl

/-- `liftPair` is symmetric in `u` and `v`. -/
theorem liftPair_comm (G : SymmetricWeightGraph V) (u v : V) :
    G.liftPair u v = G.liftPair v u := by
  refine G.lift_eq_of_kernel_eq fun x y ↦ ?_
  simp only [pairMergeProj_eq_iff]
  tauto

/-- Coarsened graph obtained after performing all merges in `merges : List (V × V)`. -/
@[nolint defsWithUnderscore]
noncomputable def coarsenMerges (G : SymmetricWeightGraph V) (merges : List (V × V)) :
    SymmetricWeightGraph (Quotient (mergeSetoid merges)) :=
  G.coarsen (mergeProj merges)

theorem coarsenMerges_eq (G : SymmetricWeightGraph V) (merges : List (V × V)) :
    G.coarsenMerges merges = G.coarsen (mergeProj merges) := by rfl

/-- Lifted graph obtained after performing all merges in `merges : List (V × V)`
(`main.tex:123`). -/
@[nolint defsWithUnderscore]
noncomputable def liftMerges (G : SymmetricWeightGraph V) (merges : List (V × V)) :
    SymmetricWeightGraph V :=
  G.lift (mergeProj merges)

theorem liftMerges_eq (G : SymmetricWeightGraph V) (merges : List (V × V)) :
    G.liftMerges merges = G.lift (mergeProj merges) := by rfl

/-- Lifting a sequence of merges preserves strictly positive vertex degrees. -/
theorem liftMerges_hasPosDegrees {G : SymmetricWeightGraph V} {merges : List (V × V)}
    (hpos : G.HasPosDegrees) :
    (G.liftMerges merges).HasPosDegrees :=
  lift_hasPosDegrees hpos

/-- Performing zero merges leaves the lifted graph equal to `G`. -/
@[simp]
theorem liftMerges_nil (G : SymmetricWeightGraph V) :
    G.liftMerges [] = G := by
  refine G.lift_of_injective fun x y hxy ↦ ?_
  have hrel : Relation.EqvGen (fun a b : V ↦ (a, b) ∈ ([] : List (V × V))) x y :=
    Quotient.exact hxy
  clear hxy
  induction hrel with
  | rel _ _ h => simp at h
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Performing a single merge `[(u, v)]` agrees with `liftPair G u v`. -/
theorem liftMerges_singleton (G : SymmetricWeightGraph V) (u v : V) :
    G.liftMerges [(u, v)] = G.liftPair u v := by
  refine G.lift_eq_of_kernel_eq fun x y ↦ ?_
  rw [pairMergeProj_eq_iff]
  change Quotient.mk (mergeSetoid [(u, v)]) x = Quotient.mk (mergeSetoid [(u, v)]) y ↔ _
  rw [Quotient.eq (r := mergeSetoid [(u, v)])]
  constructor
  · intro h
    induction h with
    | rel a b hab =>
        simp only [List.mem_singleton, Prod.mk.injEq] at hab
        exact Or.inr (Or.inl hab)
    | refl _ => exact Or.inl rfl
    | symm _ _ _ ih =>
        rcases ih with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
        · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    | trans _ _ _ _ _ ih₁ ih₂ =>
        rcases ih₁ with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          rcases ih₂ with rfl | ⟨h1, rfl⟩ | ⟨h1, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl ⟨h1, rfl⟩)
        · exact Or.inr (Or.inr ⟨h1, rfl⟩)
        · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
        · exact Or.inl h1.symm
        · exact Or.inl rfl
        · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
        · exact Or.inl rfl
        · exact Or.inl h1.symm
  · rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact Relation.EqvGen.refl _
    · exact Relation.EqvGen.rel _ _ (List.mem_singleton.mpr rfl)
    · exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (List.mem_singleton.mpr rfl))

end MergeGraphs

end SymmetricWeightGraph

end Papers.arxiv_2204_11757
