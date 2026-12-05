module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mario E. Villanueva, Matthias A. Müller,
   Boris Houska, "Configuration-Constrained Tube MPC", arXiv:2208.12554,
   https://arxiv.org/abs/2208.12554. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_12554.Polyhedra
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.Sequences

/-!
# Vertex Configuration Domains and Convex-Hull Representation

Formalizes Section 3.5 (vertex configuration domains and Theorem 2 `thm::convhull`) of
Villanueva, Müller, and Houska, *Configuration-Constrained Tube MPC*, `arXiv:2208.12554`, under
standard Lean axioms.

## Main declarations

- `vertexIndexSet`: the vertex index collection $\mathcal{V}$ of an $n$-dimensional template
  polytope $P(Y, \sigma)$.
- `vertexMatrix`, `vertexConfigMatrix`: the vertex maps $V_I = Y_I^{-1} \mathbb{1}_I$ and the
  conic constraint matrix $E$ defining the vertex configuration domain $\mathbb{Y}_{\mathcal{V}}$.
- `normalConeAt`, `unitNormalConeAt`: normal cones $\mathcal{N}(x, y)$ of $P(Y, y)$.
- `polyhedron_eq_convexHull_vertices`: Theorem 2 (`thm::convhull`), showing that
  $P(Y, y) = \mathrm{conv}\{V_I y \mid I \in \mathcal{V}\}$ for all
  $y \in \mathbb{Y}_{\mathcal{V}}$.

## Source correspondence

Formalizes Section 3.5 (`eq::FViy`, `eq::E`, `eq::vertex-configuration-domain`, and Theorem 2
`thm::convhull`) of `arXiv:2208.12554`.

## Formalization Notes

None for the results in this module.
-/

public section

namespace Papers.arxiv_2208_12554

open Matrix Set

section VertexConfigDomain

variable {m n : ℕ}

/-- The vertex index collection $\mathcal{V} = \{I \subseteq \{1, \dots, m\} \mid |I| = n \land
\mathcal{F}_I(\sigma) \neq \varnothing\}$ of a template polyhedron $P(Y, \sigma)$. -/
def vertexIndexSet (Y : Matrix (Fin m) (Fin n) ℝ) (σ : Fin m → ℝ) : Set (Finset (Fin m)) :=
  {I | I.card = n ∧ (face Y σ I).Nonempty}

theorem vertexIndexSet_def (Y : Matrix (Fin m) (Fin n) ℝ) (σ : Fin m → ℝ) :
    vertexIndexSet Y σ = {I | I.card = n ∧ (face Y σ I).Nonempty} := by rfl

@[simp]
theorem mem_vertexIndexSet_iff {Y : Matrix (Fin m) (Fin n) ℝ} {σ : Fin m → ℝ}
    {I : Finset (Fin m)} :
    I ∈ vertexIndexSet Y σ ↔ I.card = n ∧ (face Y σ I).Nonempty := by rfl

theorem finite_vertexIndexSet (Y : Matrix (Fin m) (Fin n) ℝ) (σ : Fin m → ℝ) :
    (vertexIndexSet Y σ).Finite :=
  Set.toFinite _

private noncomputable def vertexSquareSubmatrix (Y : Matrix (Fin m) (Fin n) ℝ)
    (I : Finset (Fin m)) (hcard : I.card = n) : Matrix (Fin n) (Fin n) ℝ :=
  (submatrixRows Y I).submatrix (I.orderIsoOfFin hcard) id

private def vertexSelector (I : Finset (Fin m)) (hcard : I.card = n) : Matrix (Fin n) (Fin m) ℝ :=
  Matrix.of fun r j ↦ if ((I.orderIsoOfFin hcard r : Fin m) = j) then (1 : ℝ) else 0

/-- The vertex matrix $V_I = Y_I^{-1} \mathbb{1}_I \in \mathbb{R}^{n \times m}$ mapping the
right-hand side $y$ to the unique intersection of the active facets indexed by $I$ when $|I| = n$
and $Y_I$ has full rank, and `0` when $|I| \neq n$. -/
noncomputable def vertexMatrix (Y : Matrix (Fin m) (Fin n) ℝ) (I : Finset (Fin m)) :
    Matrix (Fin n) (Fin m) ℝ :=
  if hcard : I.card = n then (vertexSquareSubmatrix Y I hcard)⁻¹ * vertexSelector I hcard else 0

theorem vertexMatrix_of_ne {Y : Matrix (Fin m) (Fin n) ℝ} {I : Finset (Fin m)}
    (h : I.card ≠ n) : vertexMatrix Y I = 0 := by
  simp [vertexMatrix, h]

theorem vertexMatrix_eq_of_card {Y : Matrix (Fin m) (Fin n) ℝ} {I : Finset (Fin m)}
    (hcard : I.card = n) :
    vertexMatrix Y I =
      ((submatrixRows Y I).submatrix (I.orderIsoOfFin hcard) id)⁻¹ *
        Matrix.of fun (r : Fin n) (j : Fin m) ↦
          if ((I.orderIsoOfFin hcard r : Fin m) = j) then (1 : ℝ) else 0 := by
  simp [vertexMatrix, vertexSquareSubmatrix, vertexSelector, hcard]

private lemma isUnit_det_vertexSquareSubmatrix {Y : Matrix (Fin m) (Fin n) ℝ}
    {I : Finset (Fin m)} (hcard : I.card = n) (hrank : (submatrixRows Y I).rank = n) :
    IsUnit (vertexSquareSubmatrix Y I hcard).det := by
  have hrank_sq : (vertexSquareSubmatrix Y I hcard).rank = Fintype.card (Fin n) := by
    change ((submatrixRows Y I).submatrix (I.orderIsoOfFin hcard).toEquiv
      (Equiv.refl (Fin n))).rank = _
    rw [Matrix.rank_submatrix (submatrixRows Y I)
      (I.orderIsoOfFin hcard).toEquiv (Equiv.refl (Fin n)), hrank, Fintype.card_fin]
  have hsurj : (vertexSquareSubmatrix Y I hcard).mulVec.Surjective :=
    Matrix.mulVec_surjective_iff_rank_eq_card.mpr hrank_sq
  exact (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.mulVec_surjective_iff_isUnit.mp hsurj)

private lemma vertexSquareSubmatrix_mulVec_apply {Y : Matrix (Fin m) (Fin n) ℝ}
    {I : Finset (Fin m)} (hcard : I.card = n) (x : Fin n → ℝ) (r : Fin n) :
    (vertexSquareSubmatrix Y I hcard *ᵥ x) r = (Y *ᵥ x) (I.orderIsoOfFin hcard r).1 := by
  simp [vertexSquareSubmatrix, Matrix.mulVec, dotProduct, submatrixRows_apply]

private lemma vertexSelector_mulVec_apply {I : Finset (Fin m)} (hcard : I.card = n)
    (y : Fin m → ℝ) (r : Fin n) :
    (vertexSelector I hcard *ᵥ y) r = y (I.orderIsoOfFin hcard r).1 := by
  classical
  simp only [vertexSelector, Matrix.mulVec, dotProduct, Matrix.of_apply, ite_mul, one_mul,
    zero_mul]
  rw [Finset.sum_eq_single (I.orderIsoOfFin hcard r).1]
  · simp
  · intro j _ hj
    exact ite_eq_right_iff.mpr fun h ↦ absurd h.symm hj
  · simp

theorem mulVec_vertexMatrix_apply_of_mem {Y : Matrix (Fin m) (Fin n) ℝ} {I : Finset (Fin m)}
    (hcard : I.card = n) (hrank : (submatrixRows Y I).rank = n) (y : Fin m → ℝ)
    {i : Fin m} (hi : i ∈ I) :
    (Y *ᵥ (vertexMatrix Y I *ᵥ y)) i = y i := by
  have hunit := isUnit_det_vertexSquareSubmatrix hcard hrank
  let e := I.orderIsoOfFin hcard
  let r : Fin n := e.symm ⟨i, hi⟩
  have hri : (e r).1 = i := congrArg Subtype.val (e.apply_symm_apply ⟨i, hi⟩)
  have hvm : vertexMatrix Y I = (vertexSquareSubmatrix Y I hcard)⁻¹ * vertexSelector I hcard := by
    simp [vertexMatrix, hcard]
  have hmul : vertexSquareSubmatrix Y I hcard *ᵥ (vertexMatrix Y I *ᵥ y) =
      vertexSelector I hcard *ᵥ y := by
    rw [hvm, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hunit, Matrix.one_mul]
  have hr := congrFun hmul r
  rw [vertexSquareSubmatrix_mulVec_apply, vertexSelector_mulVec_apply] at hr
  simpa [e, r, hri] using hr

theorem unique_eq_vertexMatrix_mulVec {Y : Matrix (Fin m) (Fin n) ℝ} {I : Finset (Fin m)}
    (hcard : I.card = n) (hrank : (submatrixRows Y I).rank = n) {x : Fin n → ℝ} {y : Fin m → ℝ}
    (hx : ∀ i ∈ I, (Y *ᵥ x) i = y i) :
    x = vertexMatrix Y I *ᵥ y := by
  have hunit := isUnit_det_vertexSquareSubmatrix hcard hrank
  have hvm : vertexMatrix Y I = (vertexSquareSubmatrix Y I hcard)⁻¹ * vertexSelector I hcard := by
    simp [vertexMatrix, hcard]
  have hmul : vertexSquareSubmatrix Y I hcard *ᵥ x = vertexSelector I hcard *ᵥ y := by
    ext r
    rw [vertexSquareSubmatrix_mulVec_apply, vertexSelector_mulVec_apply]
    exact hx _ (I.orderIsoOfFin hcard r).2
  calc
    x = (1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ x := (Matrix.one_mulVec x).symm
    _ = ((vertexSquareSubmatrix Y I hcard)⁻¹ * vertexSquareSubmatrix Y I hcard) *ᵥ x := by
      rw [Matrix.nonsing_inv_mul _ hunit]
    _ = (vertexSquareSubmatrix Y I hcard)⁻¹ *ᵥ (vertexSquareSubmatrix Y I hcard *ᵥ x) := by
      rw [Matrix.mulVec_mulVec]
    _ = (vertexSquareSubmatrix Y I hcard)⁻¹ *ᵥ (vertexSelector I hcard *ᵥ y) := by
      rw [hmul]
    _ = vertexMatrix Y I *ᵥ y := by
      rw [hvm, Matrix.mulVec_mulVec]

/-- When $|I| = n$ and $\mathrm{rank}(Y_I) = n$, the face $\mathcal{F}_I(y)$ is nonempty if and
only if $V_I y \in P(Y, y)$. -/
theorem face_nonempty_iff_vertexMatrix_mem {Y : Matrix (Fin m) (Fin n) ℝ} {I : Finset (Fin m)}
    (hcard : I.card = n) (hrank : (submatrixRows Y I).rank = n) (y : Fin m → ℝ) :
    (face Y y I).Nonempty ↔ vertexMatrix Y I *ᵥ y ∈ Y.halfspacePolyhedron y := by
  constructor
  · rintro ⟨x, hx⟩
    rw [mem_face_iff_eq] at hx
    have hxeq := unique_eq_vertexMatrix_mulVec hcard hrank hx.2
    rw [← hxeq, Matrix.mem_halfspacePolyhedron_iff]
    exact hx.1
  · intro hv
    refine ⟨vertexMatrix Y I *ᵥ y, ?_⟩
    rw [mem_face_iff_eq]
    rw [Matrix.mem_halfspacePolyhedron_iff] at hv
    exact ⟨hv, fun i hi ↦ mulVec_vertexMatrix_apply_of_mem hcard hrank y hi⟩

theorem vertexMatrix_mem_iff_mulVec_sub_one_le (Y : Matrix (Fin m) (Fin n) ℝ)
    (I : Finset (Fin m)) (y : Fin m → ℝ) :
    vertexMatrix Y I *ᵥ y ∈ Y.halfspacePolyhedron y ↔ (Y * vertexMatrix Y I - 1) *ᵥ y ≤ 0 := by
  rw [Matrix.mem_halfspacePolyhedron_iff, Matrix.sub_mulVec, Matrix.mulVec_mulVec,
    Matrix.one_mulVec]
  exact sub_nonpos.symm

theorem face_eq_singleton_vertexMatrix {Y : Matrix (Fin m) (Fin n) ℝ} {I : Finset (Fin m)}
    (hcard : I.card = n) (hrank : (submatrixRows Y I).rank = n) {y : Fin m → ℝ}
    (hv : vertexMatrix Y I *ᵥ y ∈ Y.halfspacePolyhedron y) :
    face Y y I = {vertexMatrix Y I *ᵥ y} := by
  ext x
  rw [mem_face_iff_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨_, hact⟩
    exact unique_eq_vertexMatrix_mulVec hcard hrank hact
  · rintro rfl
    rw [Matrix.mem_halfspacePolyhedron_iff] at hv
    exact ⟨hv, fun i hi ↦ mulVec_vertexMatrix_apply_of_mem hcard hrank y hi⟩

/-- The conic constraint matrix $E$ stacking $Y V_I - I_m$ over all vertex indices
$I \in \mathcal{V}$. -/
noncomputable def vertexConfigMatrix (Y : Matrix (Fin m) (Fin n) ℝ) (σ : Fin m → ℝ) :
    Matrix ({I // I ∈ vertexIndexSet Y σ} × Fin m) (Fin m) ℝ :=
  Matrix.of fun ⟨I, k⟩ j ↦ (Y * vertexMatrix Y I.1 - (1 : Matrix (Fin m) (Fin m) ℝ)) k j

theorem vertexConfigMatrix_def (Y : Matrix (Fin m) (Fin n) ℝ) (σ : Fin m → ℝ) :
    vertexConfigMatrix Y σ =
      Matrix.of fun ⟨I, k⟩ j ↦ (Y * vertexMatrix Y I.1 - (1 : Matrix (Fin m) (Fin m) ℝ)) k j := by
  rfl

@[simp]
theorem vertexConfigMatrix_apply (Y : Matrix (Fin m) (Fin n) ℝ) (σ : Fin m → ℝ)
    (I : {I // I ∈ vertexIndexSet Y σ}) (k j : Fin m) :
    vertexConfigMatrix Y σ (I, k) j =
      (Y * vertexMatrix Y I.1 - (1 : Matrix (Fin m) (Fin m) ℝ)) k j := by rfl

theorem mem_vertexConfigDomain_iff {Y : Matrix (Fin m) (Fin n) ℝ} {σ : Fin m → ℝ}
    (hsimple : IsEntirelySimple Y σ) {y : Fin m → ℝ} :
    y ∈ configDomain Y (vertexIndexSet Y σ) ↔
      ∀ I ∈ vertexIndexSet Y σ, vertexMatrix Y I *ᵥ y ∈ Y.halfspacePolyhedron y := by
  rw [mem_configDomain_iff]
  refine forall₂_congr fun I hI ↦ ?_
  have hcard : I.card = n := hI.1
  have hrank : (submatrixRows Y I).rank = n := by
    rw [isEntirelySimple_iff.mp hsimple I hI.2, hcard]
  exact face_nonempty_iff_vertexMatrix_mem hcard hrank y

/-- Explicit linear inequality characterization of the vertex configuration domain:
$\mathbb{Y}_{\mathcal{V}} = \{y \in \mathbb{R}^m \mid E y \le 0\}$ whenever $P(Y, \sigma)$ is
entirely simple. -/
theorem mem_vertexConfigDomain_iff_matrix_le {Y : Matrix (Fin m) (Fin n) ℝ} {σ : Fin m → ℝ}
    (hsimple : IsEntirelySimple Y σ) {y : Fin m → ℝ} :
    y ∈ configDomain Y (vertexIndexSet Y σ) ↔ vertexConfigMatrix Y σ *ᵥ y ≤ 0 := by
  rw [mem_vertexConfigDomain_iff hsimple]
  simp only [vertexMatrix_mem_iff_mulVec_sub_one_le, Pi.le_def, Pi.zero_apply, Prod.forall,
    Subtype.forall]
  refine forall₂_congr fun I hI ↦ forall_congr' fun k ↦ ?_
  have hrow : (vertexConfigMatrix Y σ *ᵥ y) (⟨I, hI⟩, k) =
      ((Y * vertexMatrix Y I - 1) *ᵥ y) k := by
    simp [Matrix.mulVec, dotProduct]
  rw [hrow]

end VertexConfigDomain

section NormalConesAndConvHull

variable {m n : ℕ}

/-- The normal cone of $P(Y, y)$ at $x \in \mathbb{R}^n$:
$\{z \in \mathbb{R}^n \mid \forall x' \in P(Y, y),\ z^\top (x' - x) \le 0\}$. -/
def normalConeAt (Y : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ) (x : Fin n → ℝ) :
    Set (Fin n → ℝ) :=
  {z | ∀ x' ∈ Y.halfspacePolyhedron y, z ⬝ᵥ (x' - x) ≤ 0}

theorem normalConeAt_def (Y : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ) (x : Fin n → ℝ) :
    normalConeAt Y y x = {z | ∀ x' ∈ Y.halfspacePolyhedron y, z ⬝ᵥ (x' - x) ≤ 0} := by rfl

@[simp]
theorem mem_normalConeAt_iff {Y : Matrix (Fin m) (Fin n) ℝ} {y : Fin m → ℝ} {x z : Fin n → ℝ} :
    z ∈ normalConeAt Y y x ↔ ∀ x' ∈ Y.halfspacePolyhedron y, z ⬝ᵥ (x' - x) ≤ 0 := by rfl

/-- The unit normal cone $\mathcal{N}(x, y) = \{z \in \mathcal{S}^{n-1} \mid \forall x' \in
P(Y, y),\ z^\top (x' - x) \le 0\}$ of $P(Y, y)$ at $x$. -/
def unitNormalConeAt (Y : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ) (x : Fin n → ℝ) :
    Set (Fin n → ℝ) :=
  {z ∈ normalConeAt Y y x | ∑ j, (z j) ^ 2 = 1}

theorem unitNormalConeAt_def (Y : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ) (x : Fin n → ℝ) :
    unitNormalConeAt Y y x = {z ∈ normalConeAt Y y x | ∑ j, (z j) ^ 2 = 1} := by rfl

@[simp]
theorem mem_unitNormalConeAt_iff {Y : Matrix (Fin m) (Fin n) ℝ} {y : Fin m → ℝ}
    {x z : Fin n → ℝ} :
    z ∈ unitNormalConeAt Y y x ↔ z ∈ normalConeAt Y y x ∧ ∑ j, (z j) ^ 2 = 1 := by rfl

theorem isBounded_of_trivial_recession {Y : Matrix (Fin m) (Fin n) ℝ}
    (hrec : ∀ v : Fin n → ℝ, Y *ᵥ v ≤ 0 → v = 0) (y : Fin m → ℝ) :
    Bornology.IsBounded (Y.halfspacePolyhedron y) := by
  by_contra hnot
  rw [Metric.isBounded_iff_subset_closedBall (0 : Fin n → ℝ)] at hnot
  push Not at hnot
  have hex : ∀ k : ℕ, ∃ x ∈ Y.halfspacePolyhedron y, (k : ℝ) + 1 < ‖x‖ := by
    intro k
    obtain ⟨x, hx, hdist⟩ := Set.not_subset.mp (hnot ((k : ℝ) + 1))
    exact ⟨x, hx, by simpa [Metric.mem_closedBall, dist_zero_right] using hdist⟩
  choose x hx_mem hx_norm using hex
  let u : ℕ → Fin n → ℝ := fun k ↦ (‖x k‖)⁻¹ • x k
  have hu_sphere : ∀ k : ℕ, u k ∈ Metric.sphere (0 : Fin n → ℝ) 1 := fun k ↦ by
    have hk_pos : 0 < ‖x k‖ := lt_trans (by positivity) (hx_norm k)
    simp only [u, Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ hk_pos.ne'
  obtain ⟨u₀, hu₀_mem, φ, hφ_mono, hφ_lim⟩ :=
    tendsto_subseq_of_bounded (isCompact_sphere (0 : Fin n → ℝ) 1).isBounded hu_sphere
  rw [(isCompact_sphere (0 : Fin n → ℝ) 1).isClosed.closure_eq, Metric.mem_sphere,
    dist_zero_right] at hu₀_mem
  have hu₀_le : Y *ᵥ u₀ ≤ 0 := by
    intro i
    have hcont : Continuous (fun v : Fin n → ℝ ↦ (Y *ᵥ v) i) :=
      (continuous_apply i).comp (LinearMap.continuous_of_finiteDimensional Y.mulVecLin)
    have hlim_lhs : Filter.Tendsto (fun k ↦ (Y *ᵥ (u (φ k))) i) Filter.atTop
        (nhds ((Y *ᵥ u₀) i)) :=
      (hcont.tendsto u₀).comp hφ_lim
    have hnorm_atTop : Filter.Tendsto (fun k : ℕ ↦ ‖x (φ k)‖) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_mono (fun k ↦ by
        have hk : (k : ℝ) ≤ (φ k : ℝ) := Nat.cast_le.mpr (hφ_mono.id_le k)
        linarith [hx_norm (φ k)]) (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hlim_rhs : Filter.Tendsto (fun k ↦ (‖x (φ k)‖)⁻¹ * y i) Filter.atTop (nhds 0) := by
      simpa using hnorm_atTop.inv_tendsto_atTop.mul_const (y i)
    refine le_of_tendsto_of_tendsto' hlim_lhs hlim_rhs fun k ↦ ?_
    have hk_pos : 0 < ‖x (φ k)‖ := lt_trans (by positivity) (hx_norm (φ k))
    have hxi := (Matrix.mem_halfspacePolyhedron_iff.mp (hx_mem (φ k))) i
    calc
      (Y *ᵥ (u (φ k))) i = (‖x (φ k)‖)⁻¹ * (Y *ᵥ x (φ k)) i := by
        simp [u, Matrix.mulVec_smul]
      _ ≤ (‖x (φ k)‖)⁻¹ * y i := mul_le_mul_of_nonneg_left hxi (inv_nonneg.mpr hk_pos.le)
  have hu₀_zero := hrec u₀ hu₀_le
  rw [hu₀_zero, norm_zero] at hu₀_mem
  norm_num at hu₀_mem

/-- If a template polyhedron $P(Y, \sigma)$ is nonempty and bounded, then $P(Y, y)$ is bounded
for every $y \in \mathbb{R}^m$. -/
theorem isBounded_of_bounded_template {Y : Matrix (Fin m) (Fin n) ℝ} {σ : Fin m → ℝ}
    (hne : (Y.halfspacePolyhedron σ).Nonempty)
    (hbdd : Bornology.IsBounded (Y.halfspacePolyhedron σ)) (y : Fin m → ℝ) :
    Bornology.IsBounded (Y.halfspacePolyhedron y) := by
  refine isBounded_of_trivial_recession (fun v hv ↦ ?_) y
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Fin n → ℝ)).mp hbdd
  by_contra hv0
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  let t : ℝ := (max R 0 + ‖x₀‖ + 1) / ‖v‖
  have ht_nonneg : 0 ≤ t := by positivity
  have hmem : x₀ + t • v ∈ Y.halfspacePolyhedron σ := by
    rw [Matrix.mem_halfspacePolyhedron_iff] at hx₀ ⊢
    intro i
    calc
      (Y *ᵥ (x₀ + t • v)) i = (Y *ᵥ x₀) i + t * (Y *ᵥ v) i := by
        simp [Matrix.mulVec_add, Matrix.mulVec_smul]
      _ ≤ σ i + t * 0 := add_le_add (hx₀ i) (mul_le_mul_of_nonneg_left (hv i) ht_nonneg)
      _ = σ i := by ring
  have hball : ‖x₀ + t • v‖ ≤ R := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hR hmem
  have hlow : R + 1 ≤ ‖x₀ + t • v‖ := by
    have h1 : ‖t • v‖ - ‖x₀‖ ≤ ‖x₀ + t • v‖ := by
      have := norm_sub_le (x₀ + t • v) x₀
      simpa [add_sub_cancel_left] using this
    have htv : ‖t • v‖ = max R 0 + ‖x₀‖ + 1 := by
      rw [norm_smul, Real.norm_of_nonneg ht_nonneg]
      dsimp only [t]
      exact div_mul_cancel₀ _ hv_pos.ne'
    linarith [le_max_left R 0]
  linarith

theorem isCompact_of_bounded_template {Y : Matrix (Fin m) (Fin n) ℝ} {σ : Fin m → ℝ}
    (hne : (Y.halfspacePolyhedron σ).Nonempty)
    (hbdd : Bornology.IsBounded (Y.halfspacePolyhedron σ)) (y : Fin m → ℝ) :
    IsCompact (Y.halfspacePolyhedron y) :=
  Metric.isCompact_of_isClosed_isBounded (Matrix.isClosed_halfspacePolyhedron Y y)
    (isBounded_of_bounded_template hne hbdd y)

/-- Every extreme point of an entirely simple polyhedron $P(Y, \sigma)$ has active set in
$\mathcal{V}$ and equals $V_I \sigma$. -/
theorem extremePoint_eq_vertexMatrix_mulVec {Y : Matrix (Fin m) (Fin n) ℝ} {σ : Fin m → ℝ}
    (hsimple : IsEntirelySimple Y σ) {v : Fin n → ℝ}
    (hv : v ∈ (Y.halfspacePolyhedron σ).extremePoints ℝ) :
    ∃ I ∈ vertexIndexSet Y σ, v = vertexMatrix Y I *ᵥ σ := by
  classical
  rw [Matrix.mem_extremePoints_halfspacePolyhedron_iff] at hv
  let I : Finset (Fin m) := Finset.univ.filter fun i ↦ (Y *ᵥ v) i = σ i
  have hv_face : v ∈ face Y σ I := by
    rw [mem_face_iff_eq]
    refine ⟨Matrix.mem_halfspacePolyhedron_iff.mp hv.1, fun i hi ↦ ?_⟩
    simpa [I] using (Finset.mem_filter.mp hi).2
  have hI_ne : (face Y σ I).Nonempty := ⟨v, hv_face⟩
  have hker : LinearMap.ker (submatrixRows Y I).mulVecLin = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro w hw
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hw
    refine hv.2 w fun i hi ↦ ?_
    have hiI : i ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
    have := congrFun hw ⟨i, hiI⟩
    simpa [submatrixRows_mulVec_apply] using this
  have hrank : (submatrixRows Y I).rank = n := by
    have hrk := (submatrixRows Y I).mulVecLin.finrank_range_add_finrank_ker
    rw [hker, finrank_bot, add_zero, Module.finrank_pi] at hrk
    simpa [Matrix.rank] using hrk
  have hcard : I.card = n := by
    rw [← isEntirelySimple_iff.mp hsimple I hI_ne, hrank]
  exact ⟨I, ⟨hcard, hI_ne⟩, unique_eq_vertexMatrix_mulVec hcard hrank fun i hi ↦
    (Finset.mem_filter.mp hi).2⟩

/-- Normal-fan completeness: for every direction $z \in \mathbb{R}^n$, there exists a vertex
$V_I \sigma$ ($I \in \mathcal{V}$) whose normal cone in $P(Y, \sigma)$ contains $z$. -/
theorem exists_mem_normalConeAt_vertexMatrix {Y : Matrix (Fin m) (Fin n) ℝ} {σ : Fin m → ℝ}
    (hne : (Y.halfspacePolyhedron σ).Nonempty)
    (hbdd : Bornology.IsBounded (Y.halfspacePolyhedron σ))
    (hsimple : IsEntirelySimple Y σ) (z : Fin n → ℝ) :
    ∃ I ∈ vertexIndexSet Y σ, z ∈ normalConeAt Y σ (vertexMatrix Y I *ᵥ σ) := by
  classical
  let P := Y.halfspacePolyhedron σ
  have hP_comp : IsCompact P := isCompact_of_bounded_template hne hbdd σ
  have hP_conv : Convex ℝ P := Matrix.convex_halfspacePolyhedron Y σ
  have hP_eq : P = closure (convexHull ℝ (P.extremePoints ℝ)) :=
    (closure_convexHull_extremePoints hP_comp hP_conv).symm
  have hE_fin : (P.extremePoints ℝ).Finite := by
    refine ((finite_vertexIndexSet Y σ).image fun I ↦ vertexMatrix Y I *ᵥ σ).subset ?_
    intro v hv
    obtain ⟨I, hI, rfl⟩ := extremePoint_eq_vertexMatrix_mulVec hsimple hv
    exact ⟨I, hI, rfl⟩
  have hE_closed : IsClosed (convexHull ℝ (P.extremePoints ℝ)) :=
    (hE_fin.isCompact_convexHull ℝ).isClosed
  rw [hE_closed.closure_eq] at hP_eq
  have hE_ne : (P.extremePoints ℝ).Nonempty := by
    by_contra hE_empty
    rw [Set.not_nonempty_iff_eq_empty.mp hE_empty, convexHull_empty] at hP_eq
    rcases hne with ⟨x, hx⟩
    change x ∈ P at hx
    rw [hP_eq] at hx
    exact hx
  obtain ⟨v, hvE, hv_max⟩ :=
    hE_fin.toFinset.exists_max_image (fun x : Fin n → ℝ ↦ z ⬝ᵥ x)
      ((Set.Finite.toFinset_nonempty _).mpr hE_ne)
  rw [Set.Finite.mem_toFinset] at hvE
  obtain ⟨I, hI, rfl⟩ := extremePoint_eq_vertexMatrix_mulVec hsimple hvE
  refine ⟨I, hI, fun x' hx' ↦ ?_⟩
  have hconv_sub : convexHull ℝ (P.extremePoints ℝ) ⊆
      {x : Fin n → ℝ | z ⬝ᵥ x ≤ z ⬝ᵥ (vertexMatrix Y I *ᵥ σ)} := by
    refine convexHull_min (fun w hw ↦ ?_) ?_
    · exact hv_max w ((Set.Finite.mem_toFinset _).mpr hw)
    · intro a ha b hb s t hs ht hst
      dsimp only [Set.mem_ofPred_eq] at ha hb ⊢
      calc
        z ⬝ᵥ (s • a + t • b) = s * (z ⬝ᵥ a) + t * (z ⬝ᵥ b) := by
          simp [dotProduct_add, dotProduct_smul, smul_eq_mul]
        _ ≤ s * (z ⬝ᵥ (vertexMatrix Y I *ᵥ σ)) + t * (z ⬝ᵥ (vertexMatrix Y I *ᵥ σ)) := by
          gcongr
        _ = z ⬝ᵥ (vertexMatrix Y I *ᵥ σ) := by
          rw [← add_mul, hst, one_mul]
  change x' ∈ P at hx'
  rw [hP_eq] at hx'
  have hx'_le : z ⬝ᵥ x' ≤ z ⬝ᵥ (vertexMatrix Y I *ᵥ σ) := hconv_sub hx'
  rw [dotProduct_sub]
  linarith

/-- Normal-cone invariance: if $P(Y, \sigma)$ is entirely simple and
$y \in \mathbb{Y}_{\mathcal{V}}$, then the normal cone $\mathcal{N}(V_I \sigma, \sigma)$ is
contained in the normal cone of $P(Y, y)$ at $V_I y$. -/
theorem normalConeAt_vertexMatrix_subset {Y : Matrix (Fin m) (Fin n) ℝ} {σ : Fin m → ℝ}
    (hsimple : IsEntirelySimple Y σ) {I : Finset (Fin m)} (hI : I ∈ vertexIndexSet Y σ)
    {y : Fin m → ℝ} (hy : y ∈ configDomain Y (vertexIndexSet Y σ)) :
    normalConeAt Y σ (vertexMatrix Y I *ᵥ σ) ⊆ normalConeAt Y y (vertexMatrix Y I *ᵥ y) := by
  classical
  have hrank : (submatrixRows Y I).rank = n := by
    rw [isEntirelySimple_iff.mp hsimple I hI.2, hI.1]
  have hv0_mem : vertexMatrix Y I *ᵥ σ ∈ Y.halfspacePolyhedron σ :=
    (face_nonempty_iff_vertexMatrix_mem hI.1 hrank σ).mp hI.2
  have hv_face : (face Y y I).Nonempty := (mem_configDomain_iff.mp hy) I hI
  have hv_mem : vertexMatrix Y I *ᵥ y ∈ Y.halfspacePolyhedron y :=
    (face_nonempty_iff_vertexMatrix_mem hI.1 hrank y).mp hv_face
  intro z hz x' hx'
  have hvalid : ∀ x : Fin n → ℝ, Y *ᵥ x ≤ σ → z ⬝ᵥ x ≤ z ⬝ᵥ (vertexMatrix Y I *ᵥ σ) := by
    intro x hx
    have hzx := hz x (Matrix.mem_halfspacePolyhedron_iff.mpr hx)
    rw [dotProduct_sub] at hzx
    linarith
  have hne : ∃ x : Fin n → ℝ, Y *ᵥ x ≤ σ :=
    ⟨vertexMatrix Y I *ᵥ σ, Matrix.mem_halfspacePolyhedron_iff.mp hv0_mem⟩
  obtain ⟨u, hu_nonneg, hu_eq, hu_dot⟩ :=
    (Matrix.farkas_affine hne z (z ⬝ᵥ (vertexMatrix Y I *ᵥ σ))).mp hvalid
  have hdot_v0 : z ⬝ᵥ (vertexMatrix Y I *ᵥ σ) = u ⬝ᵥ (Y *ᵥ (vertexMatrix Y I *ᵥ σ)) := by
    calc
      z ⬝ᵥ (vertexMatrix Y I *ᵥ σ) = (Yᵀ *ᵥ u) ⬝ᵥ (vertexMatrix Y I *ᵥ σ) := by rw [hu_eq]
      _ = (u ᵥ* Y) ⬝ᵥ (vertexMatrix Y I *ᵥ σ) := by rw [Matrix.mulVec_transpose]
      _ = u ⬝ᵥ (Y *ᵥ (vertexMatrix Y I *ᵥ σ)) := (Matrix.dotProduct_mulVec u Y _).symm
  have hslack_sum : ∑ i : Fin m, u i * (σ i - (Y *ᵥ (vertexMatrix Y I *ᵥ σ)) i) ≤ 0 := by
    rw [hdot_v0] at hu_dot
    simp only [dotProduct, mul_sub] at hu_dot ⊢
    rw [Finset.sum_sub_distrib]
    linarith
  have hslack_term : ∀ i : Fin m, 0 ≤ u i * (σ i - (Y *ᵥ (vertexMatrix Y I *ᵥ σ)) i) := by
    intro i
    have hle := (Matrix.mem_halfspacePolyhedron_iff.mp hv0_mem) i
    exact mul_nonneg (hu_nonneg i) (sub_nonneg.mpr hle)
  have hcs : ∀ i : Fin m, u i * (σ i - (Y *ᵥ (vertexMatrix Y I *ᵥ σ)) i) = 0 := by
    intro i
    have hi_le : u i * (σ i - (Y *ᵥ (vertexMatrix Y I *ᵥ σ)) i) ≤ 0 := by
      have := Finset.single_le_sum (fun j _ ↦ hslack_term j) (Finset.mem_univ i)
      linarith
    exact le_antisymm hi_le (hslack_term i)
  have hu_zero : ∀ i : Fin m, i ∉ I → u i = 0 := by
    intro i hi
    have hstrict : (Y *ᵥ (vertexMatrix Y I *ᵥ σ)) i < σ i := by
      by_contra hge
      push Not at hge
      have hv_ins : vertexMatrix Y I *ᵥ σ ∈ face Y σ (insert i I) := by
        rw [mem_face_iff]
        refine ⟨Matrix.mem_halfspacePolyhedron_iff.mp hv0_mem, fun j hj ↦ ?_⟩
        rcases Finset.mem_insert.mp hj with rfl | hjI
        · exact hge
        · exact (mulVec_vertexMatrix_apply_of_mem hI.1 hrank σ hjI).ge
      have hcard_ins : (insert i I).card = n + 1 := by
        rw [Finset.card_insert_of_notMem hi, hI.1]
      have hrank_ins : (submatrixRows Y (insert i I)).rank = n + 1 := by
        rw [isEntirelySimple_iff.mp hsimple (insert i I) ⟨_, hv_ins⟩, hcard_ins]
      have hle_n : (submatrixRows Y (insert i I)).rank ≤ n := by
        simpa using Matrix.rank_le_card_width (submatrixRows Y (insert i I))
      omega
    rcases mul_eq_zero.mp (hcs i) with hui | hdiff
    · exact hui
    · linarith
  have hsum_le : z ⬝ᵥ (x' - vertexMatrix Y I *ᵥ y) =
      ∑ i : Fin m, u i * ((Y *ᵥ x') i - (Y *ᵥ (vertexMatrix Y I *ᵥ y)) i) := by
    have hdot : z ⬝ᵥ (x' - vertexMatrix Y I *ᵥ y) =
        u ⬝ᵥ (Y *ᵥ (x' - vertexMatrix Y I *ᵥ y)) := by
      calc
        z ⬝ᵥ (x' - vertexMatrix Y I *ᵥ y)
            = (Yᵀ *ᵥ u) ⬝ᵥ (x' - vertexMatrix Y I *ᵥ y) := by rw [hu_eq]
        _ = (u ᵥ* Y) ⬝ᵥ (x' - vertexMatrix Y I *ᵥ y) := by rw [Matrix.mulVec_transpose]
        _ = u ⬝ᵥ (Y *ᵥ (x' - vertexMatrix Y I *ᵥ y)) := (Matrix.dotProduct_mulVec u Y _).symm
    rw [hdot, Matrix.mulVec_sub]
    simp only [dotProduct, Pi.sub_apply]
  rw [hsum_le]
  refine Finset.sum_nonpos fun i _ ↦ ?_
  by_cases hi : i ∈ I
  · have hact := mulVec_vertexMatrix_apply_of_mem hI.1 hrank y hi
    have hle := (Matrix.mem_halfspacePolyhedron_iff.mp hx') i
    rw [hact]
    exact mul_nonpos_of_nonneg_of_nonpos (hu_nonneg i) (sub_nonpos.mpr hle)
  · rw [hu_zero i hi, zero_mul]

/-- If $P(Y, \sigma)$ is an entirely simple polytope (nonempty and bounded), then for every
$y \in \mathbb{Y}_{\mathcal{V}}$ in the vertex configuration domain,
$P(Y, y) = \mathrm{conv}\{V_I y \mid I \in \mathcal{V}\}$. -/
theorem polyhedron_eq_convexHull_vertices {Y : Matrix (Fin m) (Fin n) ℝ} {σ : Fin m → ℝ}
    (hne : (Y.halfspacePolyhedron σ).Nonempty)
    (hbdd : Bornology.IsBounded (Y.halfspacePolyhedron σ))
    (hsimple : IsEntirelySimple Y σ) {y : Fin m → ℝ}
    (hy : y ∈ configDomain Y (vertexIndexSet Y σ)) :
    Y.halfspacePolyhedron y =
      convexHull ℝ ((fun I ↦ vertexMatrix Y I *ᵥ y) '' vertexIndexSet Y σ) := by
  let Q := convexHull ℝ ((fun I ↦ vertexMatrix Y I *ᵥ y) '' vertexIndexSet Y σ)
  refine Set.Subset.antisymm ?_ ?_
  · intro x hx
    by_contra hxQ
    have hQ_comp : IsCompact Q :=
      ((finite_vertexIndexSet Y σ).image _).isCompact_convexHull ℝ
    obtain ⟨f, u, hfx, hfq⟩ :=
      geometric_hahn_banach_point_closed (convex_convexHull ℝ _) hQ_comp.isClosed hxQ
    let z : Fin n → ℝ := fun j ↦ -f (Pi.single j 1)
    have hf_dot : ∀ w : Fin n → ℝ, -f w = z ⬝ᵥ w := fun w ↦ by
      have hw : w = ∑ j : Fin n, w j • Pi.single j (1 : ℝ) := by
        ext k
        simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hw, map_sum, ← Finset.sum_neg_distrib]
      simp only [map_smul, smul_eq_mul, dotProduct, z, mul_neg, mul_comm]
    obtain ⟨I, hI, hz_norm⟩ := exists_mem_normalConeAt_vertexMatrix hne hbdd hsimple z
    have hz_y := normalConeAt_vertexMatrix_subset hsimple hI hy hz_norm
    have hle : z ⬝ᵥ x ≤ z ⬝ᵥ (vertexMatrix Y I *ᵥ y) := by
      have := hz_y x hx
      rw [dotProduct_sub] at this
      linarith
    have hvert_mem : vertexMatrix Y I *ᵥ y ∈ Q :=
      subset_convexHull ℝ _ ⟨I, hI, rfl⟩
    have hlt := hfq (vertexMatrix Y I *ᵥ y) hvert_mem
    have hfx' : -u < -f x := neg_lt_neg hfx
    have hfq' : -f (vertexMatrix Y I *ᵥ y) < -u := neg_lt_neg hlt
    rw [hf_dot] at hfx' hfq'
    linarith
  · refine convexHull_min ?_ (Matrix.convex_halfspacePolyhedron Y y)
    rintro _ ⟨I, hI, rfl⟩
    exact (mem_vertexConfigDomain_iff hsimple).mp hy I hI

end NormalConesAndConvHull

end Papers.arxiv_2208_12554
