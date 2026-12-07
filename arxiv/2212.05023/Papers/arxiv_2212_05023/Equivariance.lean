/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julian Suk, Pim de Haan, Phillip Lippe,
   Christoph Brune, Jelmer M. Wolterink, "Mesh Neural Networks for SE(3)-Equivariant
   Hemodynamics Estimation on the Artery Wall", arXiv:2212.05023 (v2),
   https://arxiv.org/abs/2212.05023, DOI: https://doi.org/10.1016/j.compbiomed.2024.108328.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Hull
public import Papers.arxiv_2212_05023.PoolingAndNet
import Mathlib.Data.Matrix.Mul

/-!
# Geometric Input Features, End-to-End SE(3) Equivariance, Metrics, and Non-Vacuity

Outer-product geometric input features (`subsec:features`, `appendix/proof.tex`), lossless 27-to-21
symmetry compression, intrinsic polyhedral geodesic and boundary-condition extensions, end-to-end
`SE(3)`-equivariance theorems (`prop:equivariance`, Proposition, Remark, Corollary of
`appendix/proof.tex`), `SE(3)`-invariant evaluation metrics (`NMAE`, `ε`, `Δ^max`, `Δ^mean`),
concrete regular-tetrahedron (`tetraMesh`) and cylindrical (`cylinderMesh`) joint witnesses, and a
compiling counterexample to the literal Sentence-1 gauge-rotation direction in
`appendix/proof.tex:10`.

## Main declarations

- `Papers.arxiv_2212_05023.featMatSum`, `featMatAvg`, `compressedInputFeaturesAvg`,
  `surfaceGeodesicDist`, `surfaceGeodesicDist_se3`, `featMatSum_se3`, `featMatAvg_se3`,
  `extendedInputFeatures_se3`: local outer-product matrix descriptors, symmetry compression,
  intrinsic geodesic distance, and `SE(3)` equivariance.
- `Papers.arxiv_2212_05023.wrapWithGauge`, `proposition_se3_equivariance_rotatedGauge`,
  `remark_gauge_independence`, `meshNet_se3_equivariance_arbitraryGauge`,
  `corollary_gemGCN_se3_equivariant`: Proposition, Remark, and Corollary of `appendix/proof.tex`
  and `prop:equivariance`.
- `Papers.arxiv_2212_05023.approxError`, `nmae`, `maxError`, `meanError`: quantitative WSS
  evaluation metrics and their `SE(3)` invariance.
- `Papers.arxiv_2212_05023.tetraMesh`, `tetraMesh_equivariance_witness`, `cylinderMesh`,
  `cylinderMesh_extended_equivariance_witness`: non-degenerate 3D surface mesh witnesses jointly
  satisfying all end-to-end equivariance hypotheses.
- `Papers.arxiv_2212_05023.erratum_reversed_gauge_not_equivariant`: counterexample to the
  literal `e3 ↦ n_p` gauge convention in `appendix/proof.tex:10`.

## Source correspondence

- `content/method.tex` (`subsec:features`, `subsec:output`, `prop:equivariance`,
  `Quantitative evaluation`).
- `appendix/proof.tex` (Proposition, Remark, and Corollary).
-/

public section

namespace Papers.arxiv_2212_05023

noncomputable section

open Matrix

universe u v

/-- Neighborhood sum `m_M^1(p) = ∑_{q ∈ B_r(p) ∩ V} v_{p → q} v_{p → q}ᵀ` of relative position
outer products (`appendix/proof.tex`). -/
def featMat1Sum {V : Type*} [Fintype V] (M : SurfaceMesh3D V) (r : ℝ) (p : V) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  ∑ q ∈ ballNbr M r p, Matrix.vecMulVec (M.pos q - M.pos p).ofLp (M.pos q - M.pos p).ofLp

/-- Neighborhood sum `m_M^2(p) = ∑_{q ∈ B_r(p) ∩ V} n_q n_qᵀ` of normal outer products
(`appendix/proof.tex`). -/
def featMat2Sum {V : Type*} [Fintype V] (M : SurfaceMesh3D V) (r : ℝ) (p : V) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  ∑ q ∈ ballNbr M r p, Matrix.vecMulVec (M.normal q).ofLp (M.normal q).ofLp

/-- Neighborhood sum `m_M^3(p) = ∑_{q ∈ B_r(p) ∩ V} v_{p → q} n_qᵀ` of mixed position-normal
outer products (`appendix/proof.tex`). -/
def featMat3Sum {V : Type*} [Fintype V] (M : SurfaceMesh3D V) (r : ℝ) (p : V) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  ∑ q ∈ ballNbr M r p, Matrix.vecMulVec (M.pos q - M.pos p).ofLp (M.normal q).ofLp

/-- Combined 27-dimensional input matrix triple `(m_M^1, m_M^2, m_M^3)` at each vertex `p`. -/
def featMatSum {V : Type*} [Fintype V] (M : SurfaceMesh3D V) (r : ℝ) (p : V) :
    Fin 3 → Matrix (Fin 3) (Fin 3) ℝ :=
  ![featMat1Sum M r p, featMat2Sum M r p, featMat3Sum M r p]

/-- Neighborhood-averaged geometric input feature triple `(1 / |B_r(p) ∩ V|) • m_M(p)` from
`subsec:features`. -/
def featMatAvg {V : Type*} [Fintype V] (M : SurfaceMesh3D V) (r : ℝ) (p : V) :
    Fin 3 → Matrix (Fin 3) (Fin 3) ℝ :=
  ((1 : ℝ) / ((ballNbr M r p).card : ℝ)) • featMatSum M r p

theorem featMatSum_def {V : Type*} [Fintype V] (M : SurfaceMesh3D V) (r : ℝ) (p : V) :
    featMatSum M r p = ![featMat1Sum M r p, featMat2Sum M r p, featMat3Sum M r p] :=
  (by rw [featMatSum] : featMatSum M r p = _)

@[simp]
theorem featMatSum_zero {V : Type*} [Fintype V] (M : SurfaceMesh3D V) (r : ℝ) (p : V) :
    featMatSum M r p 0 = featMat1Sum M r p := by
  rw [featMatSum_def M r p]; rfl

@[simp]
theorem featMatSum_one {V : Type*} [Fintype V] (M : SurfaceMesh3D V) (r : ℝ) (p : V) :
    featMatSum M r p 1 = featMat2Sum M r p := by
  rw [featMatSum_def M r p]; rfl

@[simp]
theorem featMatSum_two {V : Type*} [Fintype V] (M : SurfaceMesh3D V) (r : ℝ) (p : V) :
    featMatSum M r p 2 = featMat3Sum M r p := by
  rw [featMatSum_def M r p]; rfl

theorem featMatAvg_def {V : Type*} [Fintype V] (M : SurfaceMesh3D V) (r : ℝ) (p : V) :
    featMatAvg M r p = ((1 : ℝ) / ((ballNbr M r p).card : ℝ)) • featMatSum M r p :=
  (by rw [featMatAvg] : featMatAvg M r p = _)

private lemma vecMulVec_self_isSymm (v : Fin 3 → ℝ) :
    (Matrix.vecMulVec v v).IsSymm := by
  ext i j
  simp [Matrix.vecMulVec_apply, mul_comm]

theorem featMat1Sum_isSymm {V : Type*} [Fintype V] (M : SurfaceMesh3D V) (r : ℝ) (p : V) :
    (featMatSum M r p 0).IsSymm := by
  rw [featMatSum_zero, Matrix.IsSymm, featMat1Sum, Matrix.transpose_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  exact (vecMulVec_self_isSymm (M.pos q - M.pos p).ofLp).eq

theorem featMat2Sum_isSymm {V : Type*} [Fintype V] (M : SurfaceMesh3D V) (r : ℝ) (p : V) :
    (featMatSum M r p 1).IsSymm := by
  rw [featMatSum_one, Matrix.IsSymm, featMat2Sum, Matrix.transpose_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  exact (vecMulVec_self_isSymm (M.normal q).ofLp).eq

theorem featMat1Avg_isSymm {V : Type*} [Fintype V] (M : SurfaceMesh3D V) (r : ℝ) (p : V) :
    (featMatAvg M r p 0).IsSymm := by
  rw [featMatAvg_def, Pi.smul_apply, Matrix.IsSymm, Matrix.transpose_smul,
    (featMat1Sum_isSymm M r p).eq]

theorem featMat2Avg_isSymm {V : Type*} [Fintype V] (M : SurfaceMesh3D V) (r : ℝ) (p : V) :
    (featMatAvg M r p 1).IsSymm := by
  rw [featMatAvg_def, Pi.smul_apply, Matrix.IsSymm, Matrix.transpose_smul,
    (featMat2Sum_isSymm M r p).eq]

/-- Lossless equivalence between triples `(m¹, m², m³)` with `m¹, m²` symmetric and the
21-dimensional representation `(ℝ⁶ × ℝ⁶ × ℝ³ˣ³)`. -/
def compressMat3Tuple :
    { f : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ // (f 0).IsSymm ∧ (f 1).IsSymm } ≃
      ((Fin 6 → ℝ) × (Fin 6 → ℝ) × Matrix (Fin 3) (Fin 3) ℝ) where
  toFun f :=
    (symmMatrix3EquivFin6 ⟨f.1 0, f.2.1⟩, symmMatrix3EquivFin6 ⟨f.1 1, f.2.2⟩, f.1 2)
  invFun x :=
    ⟨![(symmMatrix3EquivFin6.symm x.1).1, (symmMatrix3EquivFin6.symm x.2.1).1, x.2.2],
      ⟨(symmMatrix3EquivFin6.symm x.1).2, (symmMatrix3EquivFin6.symm x.2.1).2⟩⟩
  left_inv f := by
    apply Subtype.ext
    funext k
    fin_cases k
    · exact congrArg Subtype.val (symmMatrix3EquivFin6.left_inv ⟨f.1 0, f.2.1⟩)
    · exact congrArg Subtype.val (symmMatrix3EquivFin6.left_inv ⟨f.1 1, f.2.2⟩)
    · rfl
  right_inv x := by
    ext
    · exact congrFun (symmMatrix3EquivFin6.right_inv x.1) _
    · exact congrFun (symmMatrix3EquivFin6.right_inv x.2.1) _
    · rfl

/-- Compressed 21-channel neighborhood-averaged geometric input features. -/
def compressedInputFeaturesAvg {V : Type*} [Fintype V] (M : SurfaceMesh3D V) (r : ℝ) (p : V) :
    (Fin 6 → ℝ) × (Fin 6 → ℝ) × Matrix (Fin 3) (Fin 3) ℝ :=
  compressMat3Tuple ⟨featMatAvg M r p, featMat1Avg_isSymm M r p, featMat2Avg_isSymm M r p⟩

theorem compressedInputFeaturesAvg_injective {V : Type*} [Fintype V]
    {M₁ M₂ : SurfaceMesh3D V} {r₁ r₂ : ℝ} {p₁ p₂ : V}
    (h : compressedInputFeaturesAvg M₁ r₁ p₁ = compressedInputFeaturesAvg M₂ r₂ p₂) :
    featMatAvg M₁ r₁ p₁ = featMatAvg M₂ r₂ p₂ := by
  have hinj := compressMat3Tuple.injective h
  exact congrArg Subtype.val hinj

/-- Summed outer-product features `m_M` transform `SE(3)`-equivariantly under `so3Mat3TupleRep`
(`m_{gM} = ρ(g) m_M`, `appendix/proof.tex:35`). -/
theorem featMatSum_se3 {V : Type*} [Fintype V] (g : SE3) (M : SurfaceMesh3D V) (r : ℝ) :
    featMatSum (se3ActMesh g M) r =
      vertexRepAct (extendToSE3 so3Mat3TupleRep) (fun _ ↦ g) (featMatSum M r) := by
  funext p k
  rw [vertexRepAct_apply, extendToSE3_apply, so3Mat3TupleRep_apply]
  fin_cases k
  · change featMat1Sum (se3ActMesh g M) r p = so3ConjRep (se3RotHom g) (featMat1Sum M r p)
    simp only [featMat1Sum, ballNbr_se3, se3ActMesh_pos, se3_sub_eq, map_sum]
    exact Finset.sum_congr rfl fun q _ ↦ (so3ConjRep_vecMulVec _ _ _).symm
  · change featMat2Sum (se3ActMesh g M) r p = so3ConjRep (se3RotHom g) (featMat2Sum M r p)
    simp only [featMat2Sum, ballNbr_se3, se3ActMesh_normal, map_sum]
    exact Finset.sum_congr rfl fun q _ ↦ (so3ConjRep_vecMulVec _ _ _).symm
  · change featMat3Sum (se3ActMesh g M) r p = so3ConjRep (se3RotHom g) (featMat3Sum M r p)
    simp only [featMat3Sum, ballNbr_se3, se3ActMesh_pos, se3ActMesh_normal, se3_sub_eq, map_sum]
    exact Finset.sum_congr rfl fun q _ ↦ (so3ConjRep_vecMulVec _ _ _).symm

/-- Neighborhood-averaged outer-product features transform `SE(3)`-equivariantly. -/
theorem featMatAvg_se3 {V : Type*} [Fintype V] (g : SE3) (M : SurfaceMesh3D V) (r : ℝ) :
    featMatAvg (se3ActMesh g M) r =
      vertexRepAct (extendToSE3 so3Mat3TupleRep) (fun _ ↦ g) (featMatAvg M r) := by
  funext p
  rw [featMatAvg_def, ballNbr_se3, vertexRepAct_apply, extendToSE3_apply,
    congrFun (featMatSum_se3 g M r) p, vertexRepAct_apply, extendToSE3_apply,
    ← map_smul, ← featMatAvg_def]

/-- Euclidean polygonal arc length of a finite point chain in `ℝ³`. -/
def polyPathLength : List Euc3 → ℝ
  | [] => 0
  | [_] => 0
  | a :: b :: rest => dist a b + polyPathLength (b :: rest)

/-- Recursive predicate asserting that each consecutive segment of a polygonal curve lies in a
common embedded triangular face `convexHull ℝ (M.pos '' (t : Set V))` of `M`. -/
def IsPolySurfaceChain {V : Type*} [Fintype V] (M : SurfaceMesh3D V) : List Euc3 → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest =>
      (∃ t ∈ M.faces, a ∈ convexHull ℝ (M.pos '' (t : Set V)) ∧
        b ∈ convexHull ℝ (M.pos '' (t : Set V))) ∧
      IsPolySurfaceChain M (b :: rest)

private lemma polyPathLength_nonneg : ∀ pts : List Euc3, 0 ≤ polyPathLength pts
  | [] => le_rfl
  | [_] => le_rfl
  | _ :: b :: rest => add_nonneg dist_nonneg (polyPathLength_nonneg (b :: rest))

private lemma dist_le_polyPathLength : ∀ (pts : List Euc3) {a b : Euc3},
    pts.head? = some a → pts.getLast? = some b → dist a b ≤ polyPathLength pts
  | [], _, _, hhead, _ => by simp at hhead
  | [x], a, b, hhead, hlast => by
      simp only [List.head?_cons, Option.some.injEq] at hhead
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      subst hhead hlast
      simp [polyPathLength]
  | x :: y :: rest, a, b, hhead, hlast => by
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      have hlast' : (y :: rest).getLast? = some b := by
        simpa [List.getLast?_cons_cons] using hlast
      have ih := dist_le_polyPathLength (y :: rest) rfl hlast'
      calc
        dist x b ≤ dist x y + dist y b := dist_triangle x y b
        _ ≤ dist x y + polyPathLength (y :: rest) := add_le_add le_rfl ih
        _ = polyPathLength (x :: y :: rest) := rfl

private lemma polyPathLength_map_se3 (g : SE3) :
    ∀ pts : List Euc3, polyPathLength (pts.map g.1) = polyPathLength pts
  | [] => rfl
  | [_] => rfl
  | a :: b :: rest => by
      have ih := polyPathLength_map_se3 g (b :: rest)
      simp only [List.map_cons] at ih
      simp only [List.map_cons, polyPathLength, dist_se3, ih]

private lemma se3_mem_convexHull (g : SE3) {S : Set Euc3} {x : Euc3}
    (hx : x ∈ convexHull ℝ S) : g.1 x ∈ convexHull ℝ (g.1 '' S) := by
  have hsub : S ⊆ g.1 ⁻¹' convexHull ℝ (g.1 '' S) := fun y hy ↦
    subset_convexHull ℝ (g.1 '' S) ⟨y, hy, rfl⟩
  have hconv : Convex ℝ (g.1 ⁻¹' convexHull ℝ (g.1 '' S)) := by
    intro u hu v hv a b ha hb hab
    change g.1 (a • u + b • v) ∈ convexHull ℝ (g.1 '' S)
    have hlin : g.1 (a • u + b • v) = a • g.1 u + b • g.1 v := by
      simp only [se3_apply_eq, so3Act_add, so3Act_smul]
      have hts : se3Trans g = a • se3Trans g + b • se3Trans g := by
        rw [← add_smul, hab, one_smul]
      conv_lhs => rw [hts]
      module
    rw [hlin]
    exact (convex_convexHull ℝ (g.1 '' S)) hu hv ha hb hab
  exact convexHull_min hsub hconv hx

private lemma isPolySurfaceChain_map_se3 {V : Type*} [Fintype V] (g : SE3)
    (M : SurfaceMesh3D V) :
    ∀ pts : List Euc3, IsPolySurfaceChain M pts →
      IsPolySurfaceChain (se3ActMesh g M) (pts.map g.1)
  | [], _ => trivial
  | [_], _ => trivial
  | a :: b :: rest, ⟨⟨t, ht, ha, hb⟩, hrest⟩ => by
      refine ⟨⟨t, ?_, ?_, ?_⟩, isPolySurfaceChain_map_se3 g M (b :: rest) hrest⟩
      · simpa only [se3ActMesh_faces] using ht
      · simpa only [se3ActMesh_pos, Set.image_image] using se3_mem_convexHull g ha
      · simpa only [se3ActMesh_pos, Set.image_image] using se3_mem_convexHull g hb

private lemma se3ActMesh_inv_cancel {V : Type*} [Fintype V] (g : SE3)
    (M : SurfaceMesh3D V) : se3ActMesh g⁻¹ (se3ActMesh g M) = M := by
  rw [← se3ActMesh_mul, inv_mul_cancel, se3ActMesh_one]

/-- Intrinsic shortest geodesic distance on the triangulated polyhedral surface `M` from the
inflow vertex subset `inlet ⊆ V` to vertex `p : V` (`subsec:features`, `content/method.tex:105`),
defined as the infimum of Euclidean arc lengths of piecewise-linear paths lying in the embedded
triangular faces of `M`. -/
def surfaceGeodesicDist {V : Type*} [Fintype V] (M : SurfaceMesh3D V)
    (inlet : Set V) (p : V) : ℝ :=
  sInf { L : ℝ | ∃ (q : V) (_ : q ∈ inlet) (pts : List Euc3),
    pts.head? = some (M.pos q) ∧
    pts.getLast? = some (M.pos p) ∧
    IsPolySurfaceChain M pts ∧
    polyPathLength pts = L }

private lemma surfaceGeodesicDist_set_eq_se3 {V : Type*} [Fintype V] (g : SE3)
    (M : SurfaceMesh3D V) (inlet : Set V) (p : V) :
    { L : ℝ | ∃ (q : V) (_ : q ∈ inlet) (pts : List Euc3),
        pts.head? = some ((se3ActMesh g M).pos q) ∧
        pts.getLast? = some ((se3ActMesh g M).pos p) ∧
        IsPolySurfaceChain (se3ActMesh g M) pts ∧
        polyPathLength pts = L } =
      { L : ℝ | ∃ (q : V) (_ : q ∈ inlet) (pts : List Euc3),
        pts.head? = some (M.pos q) ∧
        pts.getLast? = some (M.pos p) ∧
        IsPolySurfaceChain M pts ∧
        polyPathLength pts = L } := by
  ext L
  constructor
  · rintro ⟨q, hq, pts, hhead, hlast, hchain, rfl⟩
    refine ⟨q, hq, pts.map g⁻¹.1, ?_, ?_, ?_, polyPathLength_map_se3 g⁻¹ pts⟩
    · rw [List.head?_map, hhead]
      simp [se3ActMesh_pos]
    · rw [List.getLast?_map, hlast]
      simp [se3ActMesh_pos]
    · simpa [se3ActMesh_inv_cancel] using isPolySurfaceChain_map_se3 g⁻¹ (se3ActMesh g M) pts hchain
  · rintro ⟨q, hq, pts, hhead, hlast, hchain, rfl⟩
    refine ⟨q, hq, pts.map g.1, ?_, ?_, isPolySurfaceChain_map_se3 g M pts hchain,
      polyPathLength_map_se3 g pts⟩
    · rw [List.head?_map, hhead]
      simp [se3ActMesh_pos]
    · rw [List.getLast?_map, hlast]
      simp [se3ActMesh_pos]

/-- Intrinsic polyhedral geodesic distance to the inlet is strictly `SE(3)`-invariant. -/
theorem surfaceGeodesicDist_se3 {V : Type*} [Fintype V] (g : SE3) (M : SurfaceMesh3D V)
    (inlet : Set V) (p : V) :
    surfaceGeodesicDist (se3ActMesh g M) inlet p = surfaceGeodesicDist M inlet p := by
  simp only [surfaceGeodesicDist, surfaceGeodesicDist_set_eq_se3 g M inlet p]

theorem surfaceGeodesicDist_nonneg {V : Type*} [Fintype V] (M : SurfaceMesh3D V)
    (inlet : Set V) (p : V) : 0 ≤ surfaceGeodesicDist M inlet p := by
  apply Real.sInf_nonneg
  rintro L ⟨_, _, pts, _, _, _, rfl⟩
  exact polyPathLength_nonneg pts

theorem surfaceGeodesicDist_eq_zero_of_mem {V : Type*} [Fintype V] (M : SurfaceMesh3D V)
    {inlet : Set V} {p : V} (hp : p ∈ inlet) :
    surfaceGeodesicDist M inlet p = 0 := by
  apply le_antisymm _ (surfaceGeodesicDist_nonneg M inlet p)
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro L ⟨_, _, pts, _, _, _, rfl⟩
    exact polyPathLength_nonneg pts
  · exact ⟨p, hp, [M.pos p], rfl, rfl, trivial, rfl⟩

/-- Representation extending 27D geometric matrix features with invariant scalar geodesic distance
and global boundary-condition parameter (`subsec:features`). -/
def extendedFeaturesRep :
    Representation ℝ SO3 ((Fin 3 → Matrix (Fin 3) (Fin 3) ℝ) × (ℝ × ℝ)) :=
  prodRep so3Mat3TupleRep (prodRep (trivialScalarRep SO3) (trivialScalarRep SO3))

/-- Extended per-vertex input features combining geometric outer-product averages with the
intrinsic surface geodesic distance to the inflow surface `inlet` and global boundary condition
parameter `bc` (`subsec:features`). -/
def extendedInputFeatures {V : Type*} [Fintype V] (M : SurfaceMesh3D V) (r : ℝ)
    (inlet : Set V) (bc : ℝ) (p : V) :
    (Fin 3 → Matrix (Fin 3) (Fin 3) ℝ) × (ℝ × ℝ) :=
  (featMatAvg M r p, (surfaceGeodesicDist M inlet p, bc))

theorem extendedInputFeatures_se3 {V : Type*} [Fintype V] (g : SE3) (M : SurfaceMesh3D V)
    (r : ℝ) (inlet : Set V) (bc : ℝ) :
    extendedInputFeatures (se3ActMesh g M) r inlet bc =
      vertexRepAct (extendToSE3 extendedFeaturesRep) (fun _ ↦ g)
        (extendedInputFeatures M r inlet bc) := by
  funext p
  have havg := congrFun (featMatAvg_se3 g M r) p
  have hgeo := surfaceGeodesicDist_se3 g M inlet p
  simp only [extendedInputFeatures, vertexRepAct_apply, extendToSE3_apply, extendedFeaturesRep,
    prodRep_apply, trivialScalarRep_apply] at havg ⊢
  rw [havg, hgeo]

/-- In any local gauge frame, the vertex normal always points along the constant z-axis `e₃`,
unlike `featMatSum` (`subsec:features`). -/
theorem localNormal_const {V : Type*} [Fintype V] (M : SurfaceMesh3D V)
    (w : MeshGauge M) (p : V) : so3Act (w.toLocal p) (M.normal p) = e3 :=
  w.map_normal p

/-- Gauge-wrapped network operator `F̃_M = ρ^{out}(w_M)⁻¹ ∘ F_M ∘ ρ^{in}(w_M)`
(`appendix/proof.tex`). -/
def wrapWithGauge {V W_in W_out : Type*} [AddCommGroup W_in] [Module ℝ W_in]
    [AddCommGroup W_out] [Module ℝ W_out]
    (ρ_in : Representation ℝ SO3 W_in) (ρ_out : Representation ℝ SO3 W_out)
    (F_M : (V → W_in) → (V → W_out)) (w : V → SO3) : (V → W_in) → (V → W_out) :=
  fun f ↦ vertexRepAct ρ_out (fun p ↦ (w p)⁻¹) (F_M (vertexRepAct ρ_in w f))

theorem wrapWithGauge_def {V W_in W_out : Type*} [AddCommGroup W_in] [Module ℝ W_in]
    [AddCommGroup W_out] [Module ℝ W_out]
    (ρ_in : Representation ℝ SO3 W_in) (ρ_out : Representation ℝ SO3 W_out)
    (F_M : (V → W_in) → (V → W_out)) (w : V → SO3) (f : V → W_in) :
    wrapWithGauge ρ_in ρ_out F_M w f =
      vertexRepAct ρ_out (fun p ↦ (w p)⁻¹) (F_M (vertexRepAct ρ_in w f)) := by
  rw [wrapWithGauge]

/-- Proposition (`appendix/proof.tex:5–20`): for any network satisfying rotated-gauge invariance
`F_{gM} = F_M`, wrapping with global-to-local gauges `w_{M, p}` gives
`ρ^{out}(g) ∘ F̃_M = F̃_{gM} ∘ ρ^{in}(g)` for all `g ∈ SE(3)`. -/
theorem proposition_se3_equivariance_rotatedGauge {V W_in W_out : Type*} [Fintype V]
    [AddCommGroup W_in] [Module ℝ W_in] [AddCommGroup W_out] [Module ℝ W_out]
    (ρ_in : Representation ℝ SO3 W_in) (ρ_out : Representation ℝ SO3 W_out)
    (F : ∀ M : SurfaceMesh3D V, MeshGauge M → (V → W_in) → (V → W_out))
    (M : SurfaceMesh3D V) (w : MeshGauge M) (g : SE3)
    (hinv : F (se3ActMesh g M) (rotateGauge g w) = F M w) (f : V → W_in) :
    vertexRepAct (extendToSE3 ρ_out) (fun _ ↦ g)
        (wrapWithGauge ρ_in ρ_out (F M w) w.toLocal f) =
      wrapWithGauge ρ_in ρ_out (F (se3ActMesh g M) (rotateGauge g w)) (rotateGauge g w).toLocal
        (vertexRepAct (extendToSE3 ρ_in) (fun _ ↦ g) f) := by
  rw [wrapWithGauge_def, wrapWithGauge_def, hinv, vertexRepAct_extendToSE3,
    vertexRepAct_extendToSE3, vertexRepAct_mul]
  have hin : vertexRepAct ρ_in (rotateGauge g w).toLocal
      (vertexRepAct ρ_in (fun _ ↦ se3RotHom g) f) = vertexRepAct ρ_in w.toLocal f := by
    rw [vertexRepAct_mul]
    congr 1
    funext p
    simp only [rotateGauge_toLocal (M := M), mul_assoc, inv_mul_cancel, mul_one]
  rw [hin]
  congr 1
  funext p
  simp only [rotateGauge_toLocal (M := M), _root_.mul_inv_rev, inv_inv]

/-- Specialization of the Proposition (`appendix/proof.tex`) to any multi-scale `MeshNet`. -/
theorem meshNet_se3_equivariance_rotatedGauge {V : Type u} [Fintype V]
    {P : SurfaceMesh3D V → Prop} {pt : MeshTransport V P}
    {W_in W_out : Type v} [AddCommGroup W_in] [Module ℝ W_in]
    [AddCommGroup W_out] [Module ℝ W_out]
    {ρ_in : Representation ℝ SO3 W_in} {ρ_out : Representation ℝ SO3 W_out}
    (net : MeshNet pt (restrictSO2 ρ_in) (restrictSO2 ρ_out))
    (M : SurfaceMesh3D V) (hM : P M) (w : MeshGauge M) (g : SE3) (f : V → W_in) :
    vertexRepAct (extendToSE3 ρ_out) (fun _ ↦ g)
        (wrapWithGauge ρ_in ρ_out (net.eval M hM w) w.toLocal f) =
      wrapWithGauge ρ_in ρ_out
        (net.eval (se3ActMesh g M) (pt.P_se3 hM g) (rotateGauge g w))
        (rotateGauge g w).toLocal (vertexRepAct (extendToSE3 ρ_in) (fun _ ↦ g) f) := by
  rw [wrapWithGauge_def, wrapWithGauge_def, net.eval_se3 g M hM w,
    vertexRepAct_extendToSE3, vertexRepAct_extendToSE3]
  have hin : vertexRepAct ρ_in (rotateGauge g w).toLocal
      (vertexRepAct ρ_in (fun _ ↦ se3RotHom g) f) = vertexRepAct ρ_in w.toLocal f := by
    rw [vertexRepAct_mul]
    congr 1
    funext p
    simp [rotateGauge_toLocal, mul_assoc]
  rw [hin, vertexRepAct_mul]
  congr 1
  funext p
  simp [rotateGauge_toLocal, _root_.mul_inv_rev]

/-- Remark (`appendix/proof.tex:21–23`): for any gauge-equivariant network `F`, the wrapped
global operator `F̃_M = ρ^{out}(w_M)⁻¹ ∘ F_M ∘ ρ^{in}(w_M)` is independent of the choice of
mesh gauge `w : MeshGauge M`. -/
theorem remark_gauge_independence {V W_in W_out : Type*} [Fintype V]
    [AddCommGroup W_in] [Module ℝ W_in] [AddCommGroup W_out] [Module ℝ W_out]
    (ρ_in : Representation ℝ SO3 W_in) (ρ_out : Representation ℝ SO3 W_out)
    {M : SurfaceMesh3D V} (F : MeshGauge M → (V → W_in) → (V → W_out))
    (hgauge : ∀ (w : MeshGauge M) (h : V → SO2) (f : V → W_in),
      F (gaugeAction h w) (vertexRepAct (restrictSO2 ρ_in) h f) =
        vertexRepAct (restrictSO2 ρ_out) h (F w f))
    (w₁ w₂ : MeshGauge M) :
    wrapWithGauge ρ_in ρ_out (F w₂) w₂.toLocal = wrapWithGauge ρ_in ρ_out (F w₁) w₁.toLocal := by
  obtain ⟨h, hw, _⟩ := exists_gauge_eq_gaugeAction w₁ w₂
  subst hw
  funext f
  rw [wrapWithGauge_def, wrapWithGauge_def]
  have hin : vertexRepAct ρ_in (gaugeAction h w₁).toLocal f =
      vertexRepAct (restrictSO2 ρ_in) h (vertexRepAct ρ_in w₁.toLocal f) := by
    rw [vertexRepAct_restrictSO2, vertexRepAct_mul]
    congr 1
    funext p
    exact gaugeAction_toLocal h w₁ p
  rw [hin, hgauge w₁ h (vertexRepAct ρ_in w₁.toLocal f), vertexRepAct_restrictSO2,
    vertexRepAct_mul]
  congr 1
  funext p
  simp [gaugeAction_toLocal, _root_.mul_inv_rev, mul_assoc]

/-- Combined Proposition and Remark (`appendix/proof.tex:5–23`): for any `MeshNet`, end-to-end
`SE(3)` equivariance holds for *arbitrary* independent choices of gauges `w` on `M` and `w'` on
`gM`. -/
theorem meshNet_se3_equivariance_arbitraryGauge {V : Type u} [Fintype V]
    {P : SurfaceMesh3D V → Prop} {pt : MeshTransport V P}
    {W_in W_out : Type v} [AddCommGroup W_in] [Module ℝ W_in]
    [AddCommGroup W_out] [Module ℝ W_out]
    {ρ_in : Representation ℝ SO3 W_in} {ρ_out : Representation ℝ SO3 W_out}
    (net : MeshNet pt (restrictSO2 ρ_in) (restrictSO2 ρ_out))
    (M : SurfaceMesh3D V) (hM : P M) (w : MeshGauge M)
    (g : SE3) (w' : MeshGauge (se3ActMesh g M)) (f : V → W_in) :
    vertexRepAct (extendToSE3 ρ_out) (fun _ ↦ g)
        (wrapWithGauge ρ_in ρ_out (net.eval M hM w) w.toLocal f) =
      wrapWithGauge ρ_in ρ_out (net.eval (se3ActMesh g M) (pt.P_se3 hM g) w') w'.toLocal
        (vertexRepAct (extendToSE3 ρ_in) (fun _ ↦ g) f) := by
  have hind := remark_gauge_independence ρ_in ρ_out (net.eval (se3ActMesh g M) (pt.P_se3 hM g))
    (fun w₀ h₀ f₀ ↦ net.eval_gaugeAction (se3ActMesh g M) (pt.P_se3 hM g) w₀ h₀ f₀)
    (rotateGauge g w) ⟨w'.toLocal, w'.map_normal⟩
  rw [congrFun hind (vertexRepAct (extendToSE3 ρ_in) (fun _ ↦ g) f)]
  exact meshNet_se3_equivariance_rotatedGauge net M hM w g f

/-- Corollary (`appendix/proof.tex:25–39` and `prop:equivariance`): GEM-GCN composed with the
summed outer-product input features `m_M = featMatSum M r` is end-to-end `SE(3)`-equivariant for
arbitrary gauge choices `w` and `w'`. -/
theorem corollary_gemGCN_se3_equivariant {V : Type u} [Fintype V]
    {P : SurfaceMesh3D V → Prop} {pt : MeshTransport V P}
    {W_out : Type} [AddCommGroup W_out] [Module ℝ W_out]
    {ρ_out : Representation ℝ SO3 W_out}
    (net : MeshNet pt (restrictSO2 so3Mat3TupleRep) (restrictSO2 ρ_out))
    (M : SurfaceMesh3D V) (hM : P M) (w : MeshGauge M) (r : ℝ)
    (g : SE3) (w' : MeshGauge (se3ActMesh g M)) :
    wrapWithGauge so3Mat3TupleRep ρ_out (net.eval (se3ActMesh g M) (pt.P_se3 hM g) w') w'.toLocal
        (featMatSum (se3ActMesh g M) r) =
      vertexRepAct (extendToSE3 ρ_out) (fun _ ↦ g)
        (wrapWithGauge so3Mat3TupleRep ρ_out (net.eval M hM w) w.toLocal (featMatSum M r)) := by
  rw [featMatSum_se3]
  exact (meshNet_se3_equivariance_arbitraryGauge net M hM w g
    ⟨w'.toLocal, w'.map_normal⟩ (featMatSum M r)).symm

/-- End-to-end `SE(3)` equivariance with the neighborhood-averaged geometric input features
`featMatAvg` (`subsec:features`, `prop:equivariance`). -/
theorem corollary_gemGCN_avg_se3_equivariant {V : Type u} [Fintype V]
    {P : SurfaceMesh3D V → Prop} {pt : MeshTransport V P}
    {W_out : Type} [AddCommGroup W_out] [Module ℝ W_out]
    {ρ_out : Representation ℝ SO3 W_out}
    (net : MeshNet pt (restrictSO2 so3Mat3TupleRep) (restrictSO2 ρ_out))
    (M : SurfaceMesh3D V) (hM : P M) (w : MeshGauge M) (r : ℝ)
    (g : SE3) (w' : MeshGauge (se3ActMesh g M)) :
    wrapWithGauge so3Mat3TupleRep ρ_out (net.eval (se3ActMesh g M) (pt.P_se3 hM g) w') w'.toLocal
        (featMatAvg (se3ActMesh g M) r) =
      vertexRepAct (extendToSE3 ρ_out) (fun _ ↦ g)
        (wrapWithGauge so3Mat3TupleRep ρ_out (net.eval M hM w) w.toLocal (featMatAvg M r)) := by
  rw [featMatAvg_se3]
  exact (meshNet_se3_equivariance_arbitraryGauge net M hM w g
    ⟨w'.toLocal, w'.map_normal⟩ (featMatAvg M r)).symm

/-- End-to-end `SE(3)` equivariance with geometric features extended by scalar geodesic distance
and boundary condition (`subsec:features`, `prop:equivariance`), outputting transient pulsatile
vector fields in `ℝ^{3T}` (`subsec:output`). -/
theorem corollary_gemGCN_extended_se3_equivariant {V : Type u} [Fintype V]
    {P : SurfaceMesh3D V → Prop} {pt : MeshTransport V P} (T : ℕ)
    (net : MeshNet pt (restrictSO2 extendedFeaturesRep) (restrictSO2 (timeSeriesVecRep T)))
    (M : SurfaceMesh3D V) (hM : P M) (w : MeshGauge M) (r : ℝ)
    (inlet : Set V) (bc : ℝ)
    (g : SE3) (w' : MeshGauge (se3ActMesh g M)) :
    wrapWithGauge extendedFeaturesRep (timeSeriesVecRep T)
        (net.eval (se3ActMesh g M) (pt.P_se3 hM g) w') w'.toLocal
        (extendedInputFeatures (se3ActMesh g M) r inlet bc) =
      vertexRepAct (extendToSE3 (timeSeriesVecRep T)) (fun _ ↦ g)
        (wrapWithGauge extendedFeaturesRep (timeSeriesVecRep T) (net.eval M hM w) w.toLocal
          (extendedInputFeatures M r inlet bc)) := by
  rw [extendedInputFeatures_se3 g M r inlet bc]
  exact (meshNet_se3_equivariance_arbitraryGauge net M hM w g
    ⟨w'.toLocal, w'.map_normal⟩ (extendedInputFeatures M r inlet bc)).symm

/-- Vertex-wise Euclidean prediction error `Δ_p = ‖f^{out}(p) - l(p)‖₂`
(`Quantitative evaluation`). -/
def vertexError {V W : Type*} [NormedAddCommGroup W] (f_out l : V → W) (p : V) : ℝ :=
  ‖f_out p - l p‖

/-- Vertex-wise ground-truth norm `L_p = ‖l(p)‖₂` (`Quantitative evaluation`). -/
def labelNorm {V W : Type*} [NormedAddCommGroup W] (l : V → W) (p : V) : ℝ :=
  ‖l p‖

/-- Relative `L²` approximation error `ε = ‖Δ‖₂ / ‖L‖₂` (`Quantitative evaluation`). -/
def approxError {V W : Type*} [Fintype V] [NormedAddCommGroup W] (f_out l : V → W) : ℝ :=
  ‖WithLp.toLp 2 (vertexError f_out l)‖ / ‖WithLp.toLp 2 (labelNorm l)‖

/-- Mean vertex-wise absolute error `Δ^{mean} = (∑_{p ∈ V} Δ_p) / |V|`
(`Quantitative evaluation`). -/
def meanError {V W : Type*} [Fintype V] [NormedAddCommGroup W] (f_out l : V → W) : ℝ :=
  (∑ p : V, vertexError f_out l p) / (Fintype.card V : ℝ)

/-- Maximum vertex-wise error `Δ^{max} = max_{p ∈ V} Δ_p` (`Quantitative evaluation`). -/
def maxError {V W : Type*} [Fintype V] [Nonempty V] [NormedAddCommGroup W]
    (f_out l : V → W) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (vertexError f_out l)

/-- Normalized mean absolute error `NMAE = Δ^{mean} / L_{max}` (`Quantitative evaluation`). -/
def nmae {V W : Type*} [Fintype V] [NormedAddCommGroup W] (f_out l : V → W)
    (l_max : ℝ) : ℝ :=
  meanError f_out l / l_max

theorem vertexError_se3 {V W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {ρ : Representation ℝ SO3 W} (hρ : IsOrthogonalRep ρ) (g : SE3)
    (f_out l : V → W) (p : V) :
    vertexError (vertexRepAct (extendToSE3 ρ) (fun _ ↦ g) f_out)
      (vertexRepAct (extendToSE3 ρ) (fun _ ↦ g) l) p = vertexError f_out l p := by
  rw [vertexError, vertexError, vertexRepAct_apply, vertexRepAct_apply, extendToSE3_apply,
    extendToSE3_apply, ← map_sub, hρ.norm_map]

theorem approxError_se3 {V W : Type*} [Fintype V] [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] {ρ : Representation ℝ SO3 W} (hρ : IsOrthogonalRep ρ) (g : SE3)
    (f_out l : V → W) :
    approxError (vertexRepAct (extendToSE3 ρ) (fun _ ↦ g) f_out)
      (vertexRepAct (extendToSE3 ρ) (fun _ ↦ g) l) = approxError f_out l := by
  rw [approxError, approxError, PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2,
    PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
  simp only [vertexError_se3 hρ, labelNorm, vertexRepAct_apply, extendToSE3_apply, hρ.norm_map]

theorem meanError_se3 {V W : Type*} [Fintype V] [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] {ρ : Representation ℝ SO3 W} (hρ : IsOrthogonalRep ρ) (g : SE3)
    (f_out l : V → W) :
    meanError (vertexRepAct (extendToSE3 ρ) (fun _ ↦ g) f_out)
      (vertexRepAct (extendToSE3 ρ) (fun _ ↦ g) l) = meanError f_out l := by
  simp [meanError, vertexError_se3 hρ]

theorem maxError_se3 {V W : Type*} [Fintype V] [Nonempty V] [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] {ρ : Representation ℝ SO3 W} (hρ : IsOrthogonalRep ρ) (g : SE3)
    (f_out l : V → W) :
    maxError (vertexRepAct (extendToSE3 ρ) (fun _ ↦ g) f_out)
      (vertexRepAct (extendToSE3 ρ) (fun _ ↦ g) l) = maxError f_out l := by
  simp [maxError, vertexError_se3 hρ]

theorem nmae_se3 {V W : Type*} [Fintype V] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {ρ : Representation ℝ SO3 W} (hρ : IsOrthogonalRep ρ) (g : SE3)
    (f_out l : V → W) (l_max : ℝ) :
    nmae (vertexRepAct (extendToSE3 ρ) (fun _ ↦ g) f_out)
      (vertexRepAct (extendToSE3 ρ) (fun _ ↦ g) l) l_max = nmae f_out l l_max := by
  simp [nmae, meanError_se3 hρ]

private noncomputable def tetraCoord (p : Fin 4) : Euc3 :=
  (1 / Real.sqrt 3) •
    ![WithLp.toLp 2 ![1, 1, 1], WithLp.toLp 2 ![1, -1, -1],
      WithLp.toLp 2 ![-1, 1, -1], WithLp.toLp 2 ![-1, -1, 1]] p

private lemma norm_tetraCoord (p : Fin 4) : ‖tetraCoord p‖ = 1 := by
  rw [tetraCoord, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
  fin_cases p <;>
    · rw [PiLp.norm_eq_of_L2]
      norm_num [Fin.sum_univ_three]

private def tetraFaces : Finset (Finset (Fin 4)) :=
  {{1, 2, 3}, {0, 2, 3}, {0, 1, 3}, {0, 1, 2}}

/-- Non-degenerate 3D regular tetrahedron mesh (`tetraMesh : SurfaceMesh3D (Fin 4)`) with four
triangular faces, distinct vertices, and non-antipodal unit vertex normals. -/
noncomputable def tetraMesh : SurfaceMesh3D (Fin 4) where
  pos := tetraCoord
  faces := tetraFaces
  faces_card t ht := by
    simp only [tetraFaces, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> decide
  normal := tetraCoord
  normal_unit := norm_tetraCoord

theorem tetraMesh_noAntipodal : NoAntipodalNormals tetraMesh := by
  rw [noAntipodalNormals_iff]
  intro p q hzero
  have h0 := congrArg (fun v : Euc3 ↦ v 0) hzero
  have h1 := congrArg (fun v : Euc3 ↦ v 1) hzero
  have h2 := congrArg (fun v : Euc3 ↦ v 2) hzero
  fin_cases p <;> fin_cases q <;>
    simp [tetraMesh, tetraCoord] at h0 h1 h2

theorem tetraMesh_pos_injective : Function.Injective tetraMesh.pos := by
  intro p q hpq
  have hpos : (0 : ℝ) < (Real.sqrt 3)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
  have h0 := congrArg (fun v : Euc3 ↦ v 0) hpq
  have h1 := congrArg (fun v : Euc3 ↦ v 1) hpq
  have h2 := congrArg (fun v : Euc3 ↦ v 2) hpq
  fin_cases p <;> fin_cases q <;>
    first
    | rfl
    | (simp [tetraMesh, tetraCoord] at h0 h1 h2; linarith)

theorem tetraMesh_geodesicDist_pos :
    0 < surfaceGeodesicDist tetraMesh {0} 1 := by
  have hmem : polyPathLength [tetraMesh.pos 0, tetraMesh.pos 1] ∈
      { L : ℝ | ∃ (q : Fin 4) (_ : q ∈ ({0} : Set (Fin 4))) (pts : List Euc3),
        pts.head? = some (tetraMesh.pos q) ∧
        pts.getLast? = some (tetraMesh.pos 1) ∧
        IsPolySurfaceChain tetraMesh pts ∧
        polyPathLength pts = L } := by
    refine ⟨0, Set.mem_singleton 0, [tetraMesh.pos 0, tetraMesh.pos 1], rfl, rfl,
      ⟨?_, trivial⟩, rfl⟩
    refine ⟨{0, 1, 2}, ?_, subset_convexHull ℝ _ ⟨0, by simp, rfl⟩,
      subset_convexHull ℝ _ ⟨1, by simp, rfl⟩⟩
    simp [tetraMesh, tetraFaces]
  have hlb : dist (tetraMesh.pos 0) (tetraMesh.pos 1) ≤
      surfaceGeodesicDist tetraMesh {0} 1 := by
    apply le_csInf ⟨_, hmem⟩
    rintro L ⟨q, hq, pts, hhead, hlast, _, rfl⟩
    rcases Set.mem_singleton_iff.mp hq with rfl
    exact dist_le_polyPathLength pts hhead hlast
  have hpos : 0 < dist (tetraMesh.pos 0) (tetraMesh.pos 1) :=
    dist_pos.mpr (fun h ↦ by
      have : (0 : Fin 4) = 1 := tetraMesh_pos_injective h
      exact absurd this (by decide))
  exact lt_of_lt_of_le hpos hlb

private def projToTangentLin : (Fin 3 → Matrix (Fin 3) (Fin 3) ℝ) →ₗ[ℝ] Euc2 where
  toFun m := WithLp.toLp 2 ![m 2 0 2, m 2 1 2]
  map_add' m₁ m₂ := by ext i; fin_cases i <;> simp
  map_smul' c m := by ext i; fin_cases i <;> simp

private lemma projToTangent_equiv (h : SO2) (m : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ) :
    projToTangentLin (restrictSO2 so3Mat3TupleRep h m) =
      so2Act h (projToTangentLin m) := by
  ext i
  rw [projToTangentLin, LinearMap.coe_mk, AddHom.coe_mk]
  change (WithLp.toLp 2 ![(restrictSO2 so3Mat3TupleRep h m) 2 0 2,
      (restrictSO2 so3Mat3TupleRep h m) 2 1 2]).ofLp i =
    (so2Act h (WithLp.toLp 2 ![m 2 0 2, m 2 1 2])).ofLp i
  rw [so2Act_ofLp, restrictSO2_apply, so3Mat3TupleRep_apply, so3ConjRep_apply, coe_so2ToSO3]
  fin_cases i <;>
    simp [Matrix.mul_apply, Matrix.mulVec, Matrix.vecMul, dotProduct,
      Fin.sum_univ_three, Fin.sum_univ_two]

private def liftTangentToEuc3 (v : Euc2) : Euc3 :=
  WithLp.toLp 2 ![v 0, v 1, 0]

private lemma liftTangent_equiv (h : SO2) (v : Euc2) :
    liftTangentToEuc3 (so2Act h v) = restrictSO2 so3StdRep h (liftTangentToEuc3 v) := by
  ext i
  change (liftTangentToEuc3 (so2Act h v)).ofLp i =
    (restrictSO2 so3StdRep h (liftTangentToEuc3 v)).ofLp i
  rw [liftTangentToEuc3, restrictSO2_apply, so3StdRep_apply, so3Act_ofLp, so2Act_ofLp,
    coe_so2ToSO3]
  fin_cases i <;>
    simp [liftTangentToEuc3, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two]

/-- Mesh validity condition combining non-antipodal unit vertex normals with injective vertex
positions (needed for well-defined 1-NN coarsening onto arbitrary multi-vertex submeshes). -/
def NoAntipodalDistinctPos {V : Type*} [Fintype V] (M : SurfaceMesh3D V) : Prop :=
  NoAntipodalNormals M ∧ Function.Injective M.pos

theorem noAntipodalDistinctPos_se3 {V : Type*} [Fintype V] (g : SE3) {M : SurfaceMesh3D V}
    (hM : NoAntipodalDistinctPos M) : NoAntipodalDistinctPos (se3ActMesh g M) :=
  ⟨noAntipodalNormals_se3 g hM.1, fun _ _ hpq ↦ by
    simp only [se3ActMesh_pos] at hpq
    exact hM.2 (g.1.injective hpq)⟩

theorem noAntipodalDistinctPos_submesh {Vf Vc : Type*} [Fintype Vf] [Fintype Vc]
    {M : SurfaceMesh3D Vf} (hM : NoAntipodalDistinctPos M) {incl : Vc → Vf}
    (hincl : Function.Injective incl) :
    NoAntipodalDistinctPos (submesh M incl) :=
  ⟨noAntipodalNormals_submesh hM.1 incl, fun _ _ hpq ↦ by
    simp only [submesh_pos] at hpq
    exact hincl (hM.2 hpq)⟩

/-- Restriction of the Householder-reflection parallel transport `normalRotTransport` to meshes
with non-antipodal normals and injective vertex positions. -/
noncomputable def normalRotDistinctTransport (V : Type*) [Fintype V] :
    MeshTransport V NoAntipodalDistinctPos where
  P_se3 hM g := noAntipodalDistinctPos_se3 g hM
  pt hM w p q := (normalRotTransport V).pt hM.1.nonAntipodalConnected w p q
  pt_gaugeAction hM w h p q :=
    (normalRotTransport V).pt_gaugeAction hM.1.nonAntipodalConnected w h p q
  pt_se3 hM g hMg w p q :=
    (normalRotTransport V).pt_se3 hM.1.nonAntipodalConnected g hMg.1.nonAntipodalConnected w p q

theorem tetraMesh_noAntipodalDistinctPos : NoAntipodalDistinctPos tetraMesh :=
  ⟨tetraMesh_noAntipodal, tetraMesh_pos_injective⟩

/-- Joint non-vacuity witness: a concrete multi-scale `MeshNet` combining GEM convolution,
norm-ReLU activation, residual block, U-Net `copyConcat`, and 1-NN cluster pooling/unpooling
evaluated on the non-degenerate `tetraMesh` with `featMatSum` input features satisfies end-to-end
`SE(3)` equivariance under arbitrary gauges. -/
theorem tetraMesh_equivariance_witness :
    ∃ (net : MeshNet (normalRotDistinctTransport (Fin 4))
        (restrictSO2 so3Mat3TupleRep) (restrictSO2 so3StdRep))
      (w : MeshGauge tetraMesh),
      ∀ (g : SE3) (w' : MeshGauge (se3ActMesh g tetraMesh)),
        wrapWithGauge so3Mat3TupleRep so3StdRep
            (net.eval (se3ActMesh g tetraMesh)
              ((normalRotDistinctTransport (Fin 4)).P_se3 tetraMesh_noAntipodalDistinctPos g)
              w')
            w'.toLocal (featMatSum (se3ActMesh g tetraMesh) 3) =
          vertexRepAct (extendToSE3 so3StdRep) (fun _ ↦ g)
            (wrapWithGauge so3Mat3TupleRep so3StdRep
              (net.eval tetraMesh tetraMesh_noAntipodalDistinctPos w) w.toLocal
              (featMatSum tetraMesh 3)) := by
  let incl : Fin 2 → Fin 4 := Fin.castAdd 2
  have hincl_inj : Function.Injective incl := Fin.castAdd_injective 2 2
  let layerIn : MeshNet (normalRotDistinctTransport (Fin 4))
      (restrictSO2 so3Mat3TupleRep) so2StdRep :=
    MeshNet.pointwise (fun m ↦ projToTangentLin m)
      (fun h m ↦ by rw [so2StdRep_apply]; exact projToTangent_equiv h m)
  let layerGem : MeshNet (normalRotDistinctTransport (Fin 4)) so2StdRep so2StdRep :=
    MeshNet.gemConv 3 gemKernelVectorOuterProd (normReLU 0)
      (fun h x ↦ by rw [so2StdRep_apply, so2StdRep_apply]; exact normReLU_so2Act 0 h x)
  let layerRes : MeshNet (normalRotDistinctTransport (Fin 4)) so2StdRep so2StdRep :=
    MeshNet.resBlock layerGem
  let coarseConv : MeshNet (normalRotDistinctTransport (Fin 2)) so2StdRep so2StdRep :=
    MeshNet.gemConv 3 gemKernelVectorOuterProd id (fun _ _ ↦ rfl)
  let uNet : MeshNet (normalRotDistinctTransport (Fin 4)) so2StdRep so2StdRep :=
    MeshNet.uBlockNearest (normalRotDistinctTransport (Fin 4))
      (normalRotDistinctTransport (Fin 2)) incl
      (fun {M} hM _ _ hpq ↦ hincl_inj (hM.2 hpq))
      (fun hM ↦ noAntipodalDistinctPos_submesh hM hincl_inj) coarseConv
  let mergeNet : MeshNet (normalRotDistinctTransport (Fin 4))
      (prodRep so2StdRep so2StdRep) so2StdRep :=
    MeshNet.pointwise (fun xy : Euc2 × Euc2 ↦ xy.1 + xy.2) (fun h xy ↦ by
      rw [prodRep_apply, so2StdRep_apply, so2StdRep_apply, so2StdRep_apply, so2Act_add])
  let layerOut : MeshNet (normalRotDistinctTransport (Fin 4))
      so2StdRep (restrictSO2 so3StdRep) :=
    MeshNet.pointwise liftTangentToEuc3
      (fun h v ↦ by rw [so2StdRep_apply]; exact liftTangent_equiv h v)
  let net : MeshNet (normalRotDistinctTransport (Fin 4))
      (restrictSO2 so3Mat3TupleRep) (restrictSO2 so3StdRep) :=
    layerOut.comp ((mergeNet.comp (MeshNet.copyConcat layerRes uNet)).comp layerIn)
  obtain ⟨w⟩ := nonempty_meshGauge tetraMesh
  refine ⟨net, w, fun g w' ↦ ?_⟩
  exact corollary_gemGCN_se3_equivariant net tetraMesh tetraMesh_noAntipodalDistinctPos w 3 g w'

private def cylCoord (p : Fin 4) : Euc3 :=
  ![WithLp.toLp 2 ![1, 0, 0], WithLp.toLp 2 ![0, 1, 0],
    WithLp.toLp 2 ![-1, 0, 0], WithLp.toLp 2 ![0, -1, 0]] p

private lemma norm_cylCoord (p : Fin 4) : ‖cylCoord p‖ = 1 := by
  fin_cases p <;>
    simp [cylCoord, EuclideanSpace.norm_eq, Fin.sum_univ_three]

/-- Symmetric cylindrical cross-section mesh (`Fin 4`) having diametrically opposite vertex
normals (`cylinderMesh.normal 2 = -cylinderMesh.normal 0`) yet satisfying
`NonAntipodalConnected`. -/
noncomputable def cylinderMesh : SurfaceMesh3D (Fin 4) where
  pos := cylCoord
  faces := {{0, 1, 2}, {0, 2, 3}}
  faces_card t ht := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl <;> decide
  normal := cylCoord
  normal_unit := norm_cylCoord

theorem cylinderMesh_not_noAntipodal : ¬ NoAntipodalNormals cylinderMesh := by
  intro h
  rw [noAntipodalNormals_iff] at h
  apply h 0 2
  ext i
  fin_cases i <;> simp [cylinderMesh, cylCoord]

theorem cylinderMesh_nonAntipodalConnected : NonAntipodalConnected cylinderMesh := by
  apply nonAntipodalConnected_of_intermediate
  have hne : ∀ a b : Fin 4,
      (cylinderMesh.normal a 0 + cylinderMesh.normal b 0 ≠ 0 ∨
        cylinderMesh.normal a 1 + cylinderMesh.normal b 1 ≠ 0) →
      cylinderMesh.normal a + cylinderMesh.normal b ≠ 0 := fun a b h hzero ↦ by
    rcases h with h | h
    · exact h (congrArg (fun v : Euc3 ↦ v 0) hzero)
    · exact h (congrArg (fun v : Euc3 ↦ v 1) hzero)
  intro p q
  fin_cases p <;> fin_cases q <;> dsimp
  all_goals
    solve
    | (left; apply hne; simp [cylinderMesh, cylCoord])
    | (right; refine ⟨1, hne _ _ ?_, hne _ _ ?_⟩ <;> simp [cylinderMesh, cylCoord])
    | (right; refine ⟨0, hne _ _ ?_, hne _ _ ?_⟩ <;> simp [cylinderMesh, cylCoord])

/-- Cylindrical-mesh non-vacuity witness: `normalRotTransport` and `extendedInputFeatures`
yield end-to-end `SE(3)` equivariance on `cylinderMesh` despite diametrically opposite
normals. -/
theorem cylinderMesh_extended_equivariance_witness :
    ∃ (net : MeshNet (normalRotTransport (Fin 4))
        (restrictSO2 extendedFeaturesRep) (restrictSO2 (timeSeriesVecRep 1)))
      (w : MeshGauge cylinderMesh),
      ∀ (g : SE3) (w' : MeshGauge (se3ActMesh g cylinderMesh)),
        wrapWithGauge extendedFeaturesRep (timeSeriesVecRep 1)
            (net.eval (se3ActMesh g cylinderMesh)
              ((normalRotTransport (Fin 4)).P_se3 cylinderMesh_nonAntipodalConnected g) w')
            w'.toLocal (extendedInputFeatures (se3ActMesh g cylinderMesh) 2 {0} 1) =
          vertexRepAct (extendToSE3 (timeSeriesVecRep 1)) (fun _ ↦ g)
            (wrapWithGauge extendedFeaturesRep (timeSeriesVecRep 1)
              (net.eval cylinderMesh cylinderMesh_nonAntipodalConnected w) w.toLocal
              (extendedInputFeatures cylinderMesh 2 {0} 1)) := by
  let layerIn : MeshNet (normalRotTransport (Fin 4))
      (restrictSO2 extendedFeaturesRep) so2StdRep :=
    MeshNet.pointwise (fun x ↦ projToTangentLin x.1) (fun h x ↦ by
      rw [so2StdRep_apply]
      simpa [restrictSO2_apply, extendedFeaturesRep, prodRep_apply] using
        projToTangent_equiv h x.1)
  let layerGem : MeshNet (normalRotTransport (Fin 4)) so2StdRep so2StdRep :=
    MeshNet.gemConv 2 gemKernelVectorOuterProd id (fun _ _ ↦ rfl)
  let layerOut : MeshNet (normalRotTransport (Fin 4))
      so2StdRep (restrictSO2 (timeSeriesVecRep 1)) :=
    MeshNet.pointwise (fun v _ ↦ liftTangentToEuc3 v) (fun h v ↦ by
      ext t i
      rw [so2StdRep_apply]
      have hl := congrArg (fun z : Euc3 ↦ z i) (liftTangent_equiv h v)
      simpa [restrictSO2_apply, timeSeriesVecRep_apply] using hl)
  let net := layerOut.comp (layerGem.comp layerIn)
  obtain ⟨w⟩ := nonempty_meshGauge cylinderMesh
  refine ⟨net, w, fun g w' ↦ ?_⟩
  exact corollary_gemGCN_extended_se3_equivariant 1 net cylinderMesh
    cylinderMesh_nonAntipodalConnected w 2 {0} 1 g w'

/-- Counterexample to the literal Sentence-1 gauge-rotation convention in `appendix/proof.tex:10`:
if `w_{M, p} ∈ SO(3)` is chosen so that `w_{M, p} e₃ = n_p` (mapping the global z-axis to the
vertex normal) and rotates as `w_{gM, p} = r w_{M, p}` (`e₃ ↦ r n_p`), then substituting `w_M` into
`F̃_M = ρ^{out}(w_M)⁻¹ ∘ F_M ∘ ρ^{in}(w_M)` breaks `SE(3)` equivariance even when `F` is a
pose-independent, `SO(2)`-equivariant `MeshNet`. -/
theorem erratum_reversed_gauge_not_equivariant :
    ∃ (M : SurfaceMesh3D (Fin 1)) (hM : NoAntipodalNormals M)
      (net : MeshNet (normalRotTransport (Fin 1))
        (restrictSO2 so3StdRep) (restrictSO2 so3StdRep))
      (w_rev : Fin 1 → SO3) (g : SE3) (w'_rev : Fin 1 → SO3) (f : Fin 1 → Euc3),
      (∀ p : Fin 1, so3Act (w_rev p) e3 = M.normal p) ∧
      (∀ p : Fin 1, w'_rev p = se3RotHom g * w_rev p) ∧
      (∀ p : Fin 1, so3Act (w'_rev p) e3 = (se3ActMesh g M).normal p) ∧
      ∀ (wM : MeshGauge M) (wgM : MeshGauge (se3ActMesh g M)),
        vertexRepAct (extendToSE3 so3StdRep) (fun _ ↦ g)
            (wrapWithGauge so3StdRep so3StdRep
              (net.eval M hM.nonAntipodalConnected wM) w_rev f) ≠
          wrapWithGauge so3StdRep so3StdRep
            (net.eval (se3ActMesh g M)
              ((normalRotTransport (Fin 1)).P_se3 hM.nonAntipodalConnected g) wgM) w'_rev
            (vertexRepAct (extendToSE3 so3StdRep) (fun _ ↦ g) f) := by
  let M : SurfaceMesh3D (Fin 1) :=
    { pos := fun _ ↦ 0
      faces := ∅
      faces_card := fun t ht ↦ (Finset.notMem_empty t ht).elim
      normal := fun _ ↦ EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
      normal_unit := fun _ ↦ by simp [PiLp.norm_single] }
  have hM : NoAntipodalNormals M := by
    rw [noAntipodalNormals_iff]
    intro p q hzero
    have h0 := congrArg (fun v : Euc3 ↦ v 0) hzero
    simp [M] at h0
  let D : Euc3 → Euc3 := fun v ↦ WithLp.toLp 2 ![v 0, v 1, 2 * v 2]
  have hD : ∀ (h : SO2) (x : Euc3),
      D (restrictSO2 so3StdRep h x) = restrictSO2 so3StdRep h (D x) := by
    intro h x
    ext i
    rw [restrictSO2_apply, restrictSO2_apply, so3StdRep_apply, so3StdRep_apply]
    dsimp only [D]
    change (WithLp.toLp 2 ![(so3Act (so2ToSO3 h) x) 0, (so3Act (so2ToSO3 h) x) 1,
        2 * (so3Act (so2ToSO3 h) x) 2]).ofLp i =
      (so3Act (so2ToSO3 h) (WithLp.toLp 2 ![x 0, x 1, 2 * x 2])).ofLp i
    rw [so3Act_ofLp, so3Act_ofLp, coe_so2ToSO3]
    fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  let net : MeshNet (normalRotTransport (Fin 1))
      (restrictSO2 so3StdRep) (restrictSO2 so3StdRep) :=
    MeshNet.pointwise D hD
  let wMat : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 1; 0, 1, 0; -1, 0, 0]
  have hwMat : wMat ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
    rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [wMat, Matrix.mul_apply, Fin.sum_univ_three]
    · rw [Matrix.det_fin_three]
      norm_num [wMat]
  let w₀ : SO3 := ⟨wMat, hwMat⟩
  have hw₀_inv : w₀⁻¹ = ⟨wMatᵀ, by
      rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
      constructor
      · ext i j
        fin_cases i <;> fin_cases j <;> simp [wMat, Matrix.mul_apply, Fin.sum_univ_three]
      · rw [Matrix.det_transpose, Matrix.det_fin_three]
        norm_num [wMat]⟩ := by
    apply inv_eq_of_mul_eq_one_left
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [w₀, wMat, Matrix.mul_apply, Fin.sum_univ_three]
  let rMat : Matrix (Fin 3) (Fin 3) ℝ := !![0, -1, 0; 1, 0, 0; 0, 0, 1]
  have hrMat : rMat ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
    rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [rMat, Matrix.mul_apply, Fin.sum_univ_three]
    · rw [Matrix.det_fin_three]
      norm_num [rMat]
  let r₀ : SO3 := ⟨rMat, hrMat⟩
  have hr₀_inv : r₀⁻¹ = ⟨rMatᵀ, by
      rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
      constructor
      · ext i j
        fin_cases i <;> fin_cases j <;> simp [rMat, Matrix.mul_apply, Fin.sum_univ_three]
      · rw [Matrix.det_transpose, Matrix.det_fin_three]
        norm_num [rMat]⟩ := by
    apply inv_eq_of_mul_eq_one_left
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [r₀, rMat, Matrix.mul_apply, Fin.sum_univ_three]
  let g : SE3 := mkSE3 r₀ 0
  let w_rev : Fin 1 → SO3 := fun _ ↦ w₀
  let w'_rev : Fin 1 → SO3 := fun _ ↦ r₀ * w₀
  let f : Fin 1 → Euc3 := fun _ ↦ EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  refine ⟨M, hM, net, w_rev, g, w'_rev, f, ?_, ?_, ?_, ?_⟩
  · intro p
    ext i
    change (so3Act w₀ e3).ofLp i = (M.normal p).ofLp i
    rw [so3Act_ofLp]
    fin_cases i <;> simp [w₀, wMat, M, Matrix.mulVec, dotProduct]
  · intro p
    simp [w'_rev, w_rev, g]
  · intro p
    rw [se3ActMesh_normal, se3RotHom_mkSE3]
    change so3Act (r₀ * w₀) e3 = so3Act r₀ (M.normal p)
    rw [so3Act_mul]
    congr 1
    ext i
    change (so3Act w₀ e3).ofLp i = (M.normal p).ofLp i
    rw [so3Act_ofLp]
    fin_cases i <;> simp [w₀, wMat, M, Matrix.mulVec, dotProduct]
  · intro wM wgM heq
    have h1 := congrArg (fun fn : Fin 1 → Euc3 ↦ (fn 0) (1 : Fin 3)) heq
    simp only [net, MeshNet.eval_pointwise, vertexRepAct_apply, extendToSE3_apply,
      g, se3RotHom_mkSE3, wrapWithGauge_def, so3StdRep_apply, w_rev, w'_rev,
      _root_.mul_inv_rev, so3Act_mul] at h1
    change (so3Act r₀ (so3Act w₀⁻¹ (D (so3Act w₀ (f 0))))).ofLp 1 =
      (so3Act w₀⁻¹ (so3Act r₀⁻¹ (D (so3Act r₀ (so3Act w₀ (so3Act r₀ (f 0))))))).ofLp 1 at h1
    simp only [so3Act_ofLp, hw₀_inv, hr₀_inv, r₀, w₀, f, D, rMat, wMat,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.transpose_apply] at h1
    norm_num at h1

end

end Papers.arxiv_2212_05023
