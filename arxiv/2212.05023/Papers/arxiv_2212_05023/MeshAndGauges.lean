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

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.LinearAlgebra.CrossProduct
public import Papers.arxiv_2212_05023.GroupsAndFeatures
public import TauCeti.Analysis.InnerProductSpace.Reflection
import TauCeti.LinearAlgebra.Matrix.CrossProduct

/-!
# 3D Surface Meshes, Tangent Gauges, and Intrinsic Parallel Transport

Surface meshes `M = (V, F)` embedded in `ℝ³`, Euclidean ball neighborhoods and latent
computation graphs, tangent-plane gauges `w_{M, p} ∈ SO(3)`, gauge transformations `V → SO(2)`,
and intrinsic parallel transport for arXiv:2212.05023v2.

## Main declarations

- `Papers.«arxiv-2212.05023».SurfaceMesh3D`, `se3ActMesh`, `triangleAreaNormal_se3`:
  triangular surface meshes in `ℝ³` with unit vertex normals and `SE(3)` rigid motions.
- `Papers.«arxiv-2212.05023».ballNbr`, `ballNbr_se3`, `latentGraph`, `latentGraph_se3`:
  Euclidean `r`-ball neighborhoods `B_r(p) ∩ V` and latent graphs `(V, E)`.
- `Papers.«arxiv-2212.05023».MeshGauge`, `nonempty_meshGauge`, `rotateGauge`, `gaugeAction`,
  `exists_gauge_eq_gaugeAction`: global-to-local gauge frames, rotated gauges
  `w_{gM, p} = w_{M, p} r⁻¹`, and `SO(2)` gauge transitivities.
- `Papers.«arxiv-2212.05023».tangentialLogDir`, `MeshTransport`, `normalRotTransport`:
  gauge-equivariant, `SE(3)`-invariant neighbor directions and parallel transport.

## Source correspondence

- `content/method.tex` (`sec:method`, `subsec:features`, `sec:architecture`,
  `Gauge-equivariant mesh convolution`).
- `appendix/proof.tex` (`gM`, basis transformation `w_{M, p}`, `w_{gM, p} = w_{M, p} r⁻¹`,
  and gauge remark).
-/

public section

namespace Papers.arxiv_2212_05023

noncomputable section

open Matrix

/-- A discrete 3D triangular surface mesh `M = (V, F)` with vertex coordinates, triangular faces,
and unit vertex normals. -/
@[ext]
structure SurfaceMesh3D (V : Type*) [Fintype V] where
  /-- Ambient 3D coordinates of each vertex. -/
  pos : V → Euc3
  /-- Triangular faces as 3-element subsets of vertices. -/
  faces : Finset (Finset V)
  /-- Every face has exactly 3 vertices. -/
  faces_card : ∀ t ∈ faces, t.card = 3
  /-- Unit vertex normal at each vertex. -/
  normal : V → Euc3
  /-- Each vertex normal has Euclidean norm `1`. -/
  normal_unit : ∀ p : V, ‖normal p‖ = 1

/-- Area-weighted unnormalized normal vector of an oriented triangle `(v₀, v₁, v₂)` computed by
the 3D cross product `(x₁ - x₀) × (x₂ - x₀)`. -/
def triangleAreaNormal {V : Type*} [Fintype V] (M : SurfaceMesh3D V) (v₀ v₁ v₂ : V) : Euc3 :=
  WithLp.toLp 2 ((M.pos v₁ - M.pos v₀).ofLp ⨯₃ (M.pos v₂ - M.pos v₀).ofLp)

theorem triangleAreaNormal_def {V : Type*} [Fintype V]
    (M : SurfaceMesh3D V) (v₀ v₁ v₂ : V) :
    triangleAreaNormal M v₀ v₁ v₂ =
      WithLp.toLp 2 ((M.pos v₁ - M.pos v₀).ofLp ⨯₃ (M.pos v₂ - M.pos v₀).ofLp) := by rfl

/-- Rigid motion action of `g ∈ SE(3)` on a surface mesh `M`: vertex positions transform by `g`,
faces are preserved, and vertex normals rotate by the rotational part `se3RotHom g`. -/
def se3ActMesh {V : Type*} [Fintype V] (g : SE3) (M : SurfaceMesh3D V) : SurfaceMesh3D V where
  pos p := g.1 (M.pos p)
  faces := M.faces
  faces_card := M.faces_card
  normal p := so3Act (se3RotHom g) (M.normal p)
  normal_unit p := by rw [norm_so3Act, M.normal_unit p]

@[simp]
theorem se3ActMesh_pos {V : Type*} [Fintype V] (g : SE3) (M : SurfaceMesh3D V) (p : V) :
    (se3ActMesh g M).pos p = g.1 (M.pos p) := by rfl

@[simp]
theorem se3ActMesh_faces {V : Type*} [Fintype V] (g : SE3) (M : SurfaceMesh3D V) :
    (se3ActMesh g M).faces = M.faces := by rfl

@[simp]
theorem se3ActMesh_normal {V : Type*} [Fintype V] (g : SE3) (M : SurfaceMesh3D V) (p : V) :
    (se3ActMesh g M).normal p = so3Act (se3RotHom g) (M.normal p) := by rfl

@[simp]
theorem se3ActMesh_one {V : Type*} [Fintype V] (M : SurfaceMesh3D V) :
    se3ActMesh 1 M = M := by
  cases M
  simp [se3ActMesh]

theorem se3ActMesh_mul {V : Type*} [Fintype V] (g₁ g₂ : SE3) (M : SurfaceMesh3D V) :
    se3ActMesh (g₁ * g₂) M = se3ActMesh g₁ (se3ActMesh g₂ M) := by
  cases M
  simp [se3ActMesh, map_mul, AffineIsometryEquiv.coe_mul, Function.comp_apply]

/-- Face normals computed by the cross product transform `SO(3)`-equivariantly under `SE(3)`. -/
theorem triangleAreaNormal_se3 {V : Type*} [Fintype V] (g : SE3) (M : SurfaceMesh3D V)
    (v₀ v₁ v₂ : V) :
    triangleAreaNormal (se3ActMesh g M) v₀ v₁ v₂ =
      so3Act (se3RotHom g) (triangleAreaNormal M v₀ v₁ v₂) := by
  rw [triangleAreaNormal_def, se3ActMesh_pos, se3ActMesh_pos, se3ActMesh_pos,
    se3_sub_eq, se3_sub_eq, so3Act_ofLp, so3Act_ofLp,
    Matrix.mulVec_cross_mulVec_of_mem_specialOrthogonalGroup (se3RotHom g).prop,
    triangleAreaNormal_def]
  exact (so3Act_def _ _).symm

/-- Closed Euclidean ball neighborhood `B_r(p) ∩ V` of radius `r` around vertex `p`. -/
def ballNbr {V : Type*} [Fintype V] (M : SurfaceMesh3D V) (r : ℝ) (p : V) : Finset V :=
  Finset.univ.filter fun q ↦ dist (M.pos q) (M.pos p) ≤ r

@[simp]
theorem mem_ballNbr_iff {V : Type*} [Fintype V] (M : SurfaceMesh3D V) (r : ℝ) (p q : V) :
    q ∈ ballNbr M r p ↔ dist (M.pos q) (M.pos p) ≤ r := by
  change q ∈ Finset.univ.filter (fun q ↦ dist (M.pos q) (M.pos p) ≤ r) ↔ _
  simp

/-- Neighborhoods `B_r(p) ∩ V` are invariant under `SE(3)` transformations of the mesh. -/
@[simp]
theorem ballNbr_se3 {V : Type*} [Fintype V] (g : SE3) (M : SurfaceMesh3D V) (r : ℝ) (p : V) :
    ballNbr (se3ActMesh g M) r p = ballNbr M r p := by
  ext q
  simp only [mem_ballNbr_iff, se3ActMesh_pos g M, dist_se3]

theorem self_mem_ballNbr {V : Type*} [Fintype V] (M : SurfaceMesh3D V) {r : ℝ} (hr : 0 ≤ r)
    (p : V) : p ∈ ballNbr M r p := by
  simpa [mem_ballNbr_iff M r p p] using hr

theorem ballNbr_nonempty {V : Type*} [Fintype V] (M : SurfaceMesh3D V) {r : ℝ} (hr : 0 ≤ r)
    (p : V) : (ballNbr M r p).Nonempty :=
  ⟨p, self_mem_ballNbr M hr p⟩

/-- Latent computation graph `(V, E)` connecting distinct vertices within Euclidean distance `r`. -/
def latentGraph {V : Type*} [Fintype V] (M : SurfaceMesh3D V) (r : ℝ) : SimpleGraph V where
  Adj p q := p ≠ q ∧ dist (M.pos q) (M.pos p) ≤ r
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by simpa [dist_comm] using h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp]
theorem latentGraph_adj {V : Type*} [Fintype V] (M : SurfaceMesh3D V) (r : ℝ) (p q : V) :
    (latentGraph M r).Adj p q ↔ p ≠ q ∧ dist (M.pos q) (M.pos p) ≤ r := by rfl

@[simp]
theorem latentGraph_se3 {V : Type*} [Fintype V] (g : SE3) (M : SurfaceMesh3D V) (r : ℝ) :
    latentGraph (se3ActMesh g M) r = latentGraph M r := by
  ext p q
  simp only [latentGraph_adj, se3ActMesh_pos g M, dist_se3]

/-- A choice of local tangent-plane gauges on a 3D surface mesh `M`, represented at each vertex
`p` by the global-to-local change-of-coordinates rotation `w_{M, p} ∈ SO(3)` mapping the vertex
normal `M.normal p` to the standard z-axis `e3`. -/
@[ext]
structure MeshGauge {V : Type*} [Fintype V] (M : SurfaceMesh3D V) where
  /-- Global-to-local rotation `w_{M, p} ∈ SO(3)` at each vertex `p`. -/
  toLocal : V → SO3
  /-- `w_{M, p}` maps the vertex normal at `p` to the standard z-axis `e3`. -/
  map_normal : ∀ p : V, so3Act (toLocal p) (M.normal p) = e3

private lemma so3_of_reflection_comp {a b : Euc3} (hb : ‖b‖ = 1) (hab : a + b ≠ 0) :
    ∃ R : SO3, ∀ x : Euc3,
      so3Act R x = Submodule.reflection (ℝ ∙ b)ᗮ (Submodule.reflection (ℝ ∙ (a + b))ᗮ x) := by
  let f1 : Euc3 ≃ₗᵢ[ℝ] Euc3 := Submodule.reflection (ℝ ∙ (a + b))ᗮ
  let f2 : Euc3 ≃ₗᵢ[ℝ] Euc3 := Submodule.reflection (ℝ ∙ b)ᗮ
  let f : Euc3 ≃ₗᵢ[ℝ] Euc3 := f1.trans f2
  have hb0 : b ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hb
    exact one_ne_zero hb.symm
  have hd1 : (LinearEquiv.det f1.toLinearEquiv : ℝ) = -1 :=
    TauCeti.linearEquiv_det_reflection_orthogonal_singleton hab
  have hd2 : (LinearEquiv.det f2.toLinearEquiv : ℝ) = -1 :=
    TauCeti.linearEquiv_det_reflection_orthogonal_singleton hb0
  have hdet : LinearMap.det f.toLinearIsometry.toLinearMap = 1 := by
    have hcomp : f.toLinearIsometry.toLinearMap =
        f2.toLinearIsometry.toLinearMap.comp f1.toLinearIsometry.toLinearMap := rfl
    rw [hcomp, LinearMap.det_comp]
    rw [LinearEquiv.coe_det] at hd1 hd2
    have h1 : LinearMap.det f1.toLinearIsometry.toLinearMap = -1 := hd1
    have h2 : LinearMap.det f2.toLinearIsometry.toLinearMap = -1 := hd2
    rw [h1, h2]
    norm_num
  obtain ⟨R, hR, _⟩ := exists_so3_of_linearIsometryEquiv_det_one f hdet
  refine ⟨R, fun x ↦ ?_⟩
  rw [so3Act_eq, hR]
  rfl

/-- Every unit vector `n ∈ ℝ³` can be mapped to the standard z-axis `e3` by an `SO(3)` rotation. -/
theorem exists_so3_map_unit_to_e3 {n : Euc3} (hn : ‖n‖ = 1) :
    ∃ R : SO3, so3Act R n = e3 := by
  by_cases hne : n + e3 = 0
  · have hn_neg : n = -e3 := eq_neg_of_add_eq_zero_left hne
    let M : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, -1, 0; 0, 0, -1]
    have hM : M ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
      rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
      constructor
      · ext i j
        fin_cases i <;> fin_cases j <;> simp [M, Matrix.mul_apply, Fin.sum_univ_three]
      · rw [Matrix.det_fin_three]
        norm_num [M]
    refine ⟨⟨M, hM⟩, ?_⟩
    rw [hn_neg]
    ext i
    change (so3Act ⟨M, hM⟩ (-e3)).ofLp i = e3 i
    rw [so3Act_ofLp]
    fin_cases i <;> simp [M, Matrix.mulVec, dotProduct]
  · obtain ⟨R, hR⟩ := so3_of_reflection_comp norm_e3 hne
    refine ⟨R, ?_⟩
    rw [hR n]
    have href1 : Submodule.reflection (ℝ ∙ (n + e3))ᗮ n = -e3 := by
      have hneg := TauCeti.reflection_orthogonal_singleton_add_apply_neg (a := n) (b := e3)
        (by rw [hn, norm_e3])
      have hlin := congrArg Neg.neg hneg
      simpa [map_neg] using hlin
    rw [href1, map_neg]
    have hb : Submodule.reflection (ℝ ∙ e3)ᗮ e3 = -e3 := by
      rw [TauCeti.reflection_orthogonal_singleton_apply norm_e3, real_inner_self_eq_norm_sq,
        norm_e3]
      simp [two_smul]
    rw [hb, neg_neg]

/-- Every 3D surface mesh admits at least one tangent-plane gauge. -/
theorem nonempty_meshGauge {V : Type*} [Fintype V] (M : SurfaceMesh3D V) :
    Nonempty (MeshGauge M) := by
  choose f hf using fun p : V ↦ exists_so3_map_unit_to_e3 (M.normal_unit p)
  exact ⟨⟨f, hf⟩⟩

/-- The rotated gauge `w_{gM, p} = w_{M, p} r⁻¹` on the transformed mesh `gM`. -/
def rotateGauge {V : Type*} [Fintype V] {M : SurfaceMesh3D V}
    (g : SE3) (w : MeshGauge M) : MeshGauge (se3ActMesh g M) where
  toLocal p := w.toLocal p * (se3RotHom g)⁻¹
  map_normal p := by
    rw [se3ActMesh_normal, so3Act_mul, so3Act_inv_cancel, w.map_normal]

@[simp]
theorem rotateGauge_toLocal {V : Type*} [Fintype V] {M : SurfaceMesh3D V}
    (g : SE3) (w : MeshGauge M) (p : V) :
    (rotateGauge g w).toLocal p = w.toLocal p * (se3RotHom g)⁻¹ := by rfl

theorem rotateGauge_one {V : Type*} [Fintype V] {M : SurfaceMesh3D V} (w : MeshGauge M) :
    ∀ p : V, (rotateGauge (1 : SE3) w).toLocal p = w.toLocal p := by
  intro p
  simp [rotateGauge_toLocal]

theorem rotateGauge_mul {V : Type*} [Fintype V] {M : SurfaceMesh3D V}
    (g₁ g₂ : SE3) (w : MeshGauge M) (p : V) :
    (rotateGauge (g₁ * g₂) w).toLocal p =
      (rotateGauge g₁ (rotateGauge g₂ w)).toLocal p := by
  simp [rotateGauge_toLocal, map_mul, _root_.mul_inv_rev, mul_assoc]

/-- Left action of vertex-wise planar gauge transformations `h : V → SO(2)` on a mesh gauge:
`(h · w)_{p} = ι(h_p) w_p`. -/
def gaugeAction {V : Type*} [Fintype V] {M : SurfaceMesh3D V}
    (h : V → SO2) (w : MeshGauge M) : MeshGauge M where
  toLocal p := so2ToSO3 (h p) * w.toLocal p
  map_normal p := by rw [so3Act_mul, w.map_normal, so3Act_so2ToSO3_e3]

@[simp]
theorem gaugeAction_toLocal {V : Type*} [Fintype V] {M : SurfaceMesh3D V}
    (h : V → SO2) (w : MeshGauge M) (p : V) :
    (gaugeAction h w).toLocal p = so2ToSO3 (h p) * w.toLocal p := by rfl

@[simp]
theorem gaugeAction_one {V : Type*} [Fintype V] {M : SurfaceMesh3D V} (w : MeshGauge M) :
    gaugeAction (fun _ ↦ 1) w = w := by
  ext p
  simp [gaugeAction_toLocal]

theorem gaugeAction_mul {V : Type*} [Fintype V] {M : SurfaceMesh3D V}
    (h₁ h₂ : V → SO2) (w : MeshGauge M) :
    gaugeAction (fun p ↦ h₁ p * h₂ p) w = gaugeAction h₁ (gaugeAction h₂ w) := by
  ext p
  simp [gaugeAction_toLocal, map_mul, mul_assoc]

/-- Any two gauges on the same mesh `M` are related by a unique vertex-wise `SO(2)` gauge
transformation `h : V → SO(2)`. -/
theorem exists_gauge_eq_gaugeAction {V : Type*} [Fintype V] {M : SurfaceMesh3D V}
    (w₁ w₂ : MeshGauge M) :
    ∃! h : V → SO2, w₂ = gaugeAction h w₁ := by
  have hmem : ∀ p : V, w₂.toLocal p * (w₁.toLocal p)⁻¹ ∈ Set.range so2ToSO3 := by
    intro p
    rw [mem_range_so2ToSO3_iff, so3Act_mul]
    have hw1 : so3Act (w₁.toLocal p)⁻¹ e3 = M.normal p := by
      have h := congrArg (so3Act (w₁.toLocal p)⁻¹) (w₁.map_normal p)
      rw [so3Act_inv_cancel] at h
      exact h.symm
    rw [hw1, w₂.map_normal]
  choose h hh using hmem
  refine ⟨h, ?_, ?_⟩
  · ext p
    rw [gaugeAction_toLocal, hh p, mul_assoc, inv_mul_cancel, mul_one]
  · intro h' hw'
    funext p
    apply so2ToSO3_injective
    have hp : w₂.toLocal p = (gaugeAction h' w₁).toLocal p := congrArg (fun x ↦ x.toLocal p) hw'
    rw [gaugeAction_toLocal] at hp
    calc
      so2ToSO3 (h' p) = (so2ToSO3 (h' p) * w₁.toLocal p) * (w₁.toLocal p)⁻¹ := by
        rw [mul_assoc, mul_inv_cancel, mul_one]
      _ = w₂.toLocal p * (w₁.toLocal p)⁻¹ := by rw [← hp]
      _ = so2ToSO3 (h p) := (hh p).symm

/-- Coarse submesh vertex positions and normals induced by a vertex inclusion `incl : Vc → Vf`
(for multi-level pooling hierarchies `V₀ ⊃ V₁ ⊃ ... ⊃ V_n`). -/
def submesh {Vf Vc : Type*} [Fintype Vf] [Fintype Vc]
    (M : SurfaceMesh3D Vf) (incl : Vc → Vf) : SurfaceMesh3D Vc where
  pos p := M.pos (incl p)
  faces := ∅
  faces_card t ht := (Finset.notMem_empty t ht).elim
  normal p := M.normal (incl p)
  normal_unit p := M.normal_unit (incl p)

@[simp]
theorem submesh_pos {Vf Vc : Type*} [Fintype Vf] [Fintype Vc]
    (M : SurfaceMesh3D Vf) (incl : Vc → Vf) (p : Vc) :
    (submesh M incl).pos p = M.pos (incl p) := by rfl

@[simp]
theorem submesh_normal {Vf Vc : Type*} [Fintype Vf] [Fintype Vc]
    (M : SurfaceMesh3D Vf) (incl : Vc → Vf) (p : Vc) :
    (submesh M incl).normal p = M.normal (incl p) := by rfl

theorem submesh_se3ActMesh {Vf Vc : Type*} [Fintype Vf] [Fintype Vc]
    (g : SE3) (M : SurfaceMesh3D Vf) (incl : Vc → Vf) :
    submesh (se3ActMesh g M) incl = se3ActMesh g (submesh M incl) := by
  ext p
  · rw [submesh_pos, se3ActMesh_pos, se3ActMesh_pos, submesh_pos M incl]
  · simp [submesh]
  · rw [submesh_normal, se3ActMesh_normal, se3ActMesh_normal, submesh_normal M incl]

/-- Restrict a fine mesh gauge along `incl : Vc → Vf` to the coarse submesh. -/
def restrictGauge {Vf Vc : Type*} [Fintype Vf] [Fintype Vc]
    {M : SurfaceMesh3D Vf} (w : MeshGauge M) (incl : Vc → Vf) : MeshGauge (submesh M incl) where
  toLocal p := w.toLocal (incl p)
  map_normal p := by simpa using w.map_normal (incl p)

@[simp]
theorem restrictGauge_toLocal {Vf Vc : Type*} [Fintype Vf] [Fintype Vc]
    {M : SurfaceMesh3D Vf} (w : MeshGauge M) (incl : Vc → Vf) (p : Vc) :
    (restrictGauge w incl).toLocal p = w.toLocal (incl p) := by rfl

theorem restrictGauge_gaugeAction {Vf Vc : Type*} [Fintype Vf] [Fintype Vc]
    {M : SurfaceMesh3D Vf} (h : Vf → SO2) (w : MeshGauge M) (incl : Vc → Vf) :
    restrictGauge (gaugeAction h w) incl =
      gaugeAction (fun p ↦ h (incl p)) (restrictGauge w incl) := by
  ext p
  rw [restrictGauge_toLocal (gaugeAction h w) incl p, gaugeAction_toLocal, gaugeAction_toLocal,
    restrictGauge_toLocal w incl p]

theorem restrictGauge_rotateGauge {Vf Vc : Type*} [Fintype Vf] [Fintype Vc]
    {M : SurfaceMesh3D Vf} (g : SE3) (w : MeshGauge M) (incl : Vc → Vf) :
    (restrictGauge (rotateGauge g w) incl).toLocal =
      (rotateGauge g (restrictGauge w incl)).toLocal := by
  funext p
  rw [restrictGauge_toLocal (rotateGauge g w) incl p, rotateGauge_toLocal, rotateGauge_toLocal,
    restrictGauge_toLocal w incl p]

/-- Tangential neighbor direction `logDir(p, q) ∈ ℝ²` obtained by expressing `x_q - x_p` in the
local gauge frame at `p` and projecting onto the tangent plane `xy`. -/
def tangentialLogDir {V : Type*} [Fintype V] (M : SurfaceMesh3D V)
    (w : MeshGauge M) (p q : V) : Euc2 :=
  proj2 (so3Act (w.toLocal p) (M.pos q - M.pos p))

theorem tangentialLogDir_def {V : Type*} [Fintype V] (M : SurfaceMesh3D V)
    (w : MeshGauge M) (p q : V) :
    tangentialLogDir M w p q = proj2 (so3Act (w.toLocal p) (M.pos q - M.pos p)) := by rfl

/-- Under a gauge transformation `h : V → SO(2)`, the local direction at `p` rotates by `h p`. -/
@[simp]
theorem tangentialLogDir_gaugeAction {V : Type*} [Fintype V] (M : SurfaceMesh3D V)
    (w : MeshGauge M) (h : V → SO2) (p q : V) :
    tangentialLogDir M (gaugeAction h w) p q = so2Act (h p) (tangentialLogDir M w p q) := by
  rw [tangentialLogDir_def M, gaugeAction_toLocal, so3Act_mul, proj2_so3Act_so2ToSO3,
    tangentialLogDir_def M]

/-- Under an `SE(3)` rigid motion with rotated gauge `w_{gM, p} = w_{M, p} r⁻¹`, the local
direction `tangentialLogDir` is strictly invariant. -/
@[simp]
theorem tangentialLogDir_se3 {V : Type*} [Fintype V] (g : SE3) (M : SurfaceMesh3D V)
    (w : MeshGauge M) (p q : V) :
    tangentialLogDir (se3ActMesh g M) (rotateGauge g w) p q = tangentialLogDir M w p q := by
  rw [tangentialLogDir_def, se3ActMesh_pos, se3ActMesh_pos, se3_sub_eq, rotateGauge_toLocal,
    so3Act_mul, so3Act_inv_cancel, tangentialLogDir_def]

/-- Intrinsic parallel transport data over a mesh class `P : SurfaceMesh3D V → Prop`: a map
`pt hM w p q ∈ SO(2)` transporting tangent features from `q` to `p`, covariant under gauge
changes `h p * pt w p q * (h q)⁻¹` and invariant under `SE(3)` rigid motions in rotated
gauges. -/
structure MeshTransport (V : Type*) [Fintype V] (P : SurfaceMesh3D V → Prop) where
  /-- Closure of the mesh class `P` under `SE(3)` rigid motions. -/
  P_se3 : ∀ {M : SurfaceMesh3D V}, P M → ∀ g : SE3, P (se3ActMesh g M)
  /-- Parallel transport element in `SO(2)` from vertex `q` to vertex `p`. -/
  pt : ∀ {M : SurfaceMesh3D V}, P M → MeshGauge M → V → V → SO2
  /-- Gauge covariance of parallel transport: changing gauge by `h` conjugates `pt p q`. -/
  pt_gaugeAction : ∀ {M : SurfaceMesh3D V} (hM : P M) (w : MeshGauge M) (h : V → SO2)
    (p q : V), pt hM (gaugeAction h w) p q = h p * pt hM w p q * (h q)⁻¹
  /-- `SE(3)`-pose invariance of parallel transport in the rotated gauge. -/
  pt_se3 : ∀ {M : SurfaceMesh3D V} (hM : P M) (g : SE3) (hMg : P (se3ActMesh g M))
    (w : MeshGauge M) (p q : V), pt hMg (rotateGauge g w) p q = pt hM w p q

/-- Mesh condition ruling out antipodal vertex normals (`n_q + n_p ≠ 0`). -/
def NoAntipodalNormals {V : Type*} [Fintype V] (M : SurfaceMesh3D V) : Prop :=
  ∀ p q : V, M.normal q + M.normal p ≠ 0

theorem noAntipodalNormals_iff {V : Type*} [Fintype V] {M : SurfaceMesh3D V} :
    NoAntipodalNormals M ↔ ∀ p q : V, M.normal q + M.normal p ≠ 0 := by
  rw [NoAntipodalNormals]

theorem noAntipodalNormals_se3 {V : Type*} [Fintype V] (g : SE3) {M : SurfaceMesh3D V}
    (hM : NoAntipodalNormals M) : NoAntipodalNormals (se3ActMesh g M) := by
  intro p q hzero
  apply hM p q
  apply so3Act_injective (se3RotHom g)
  rw [so3Act_add, so3Act_zero]
  exact hzero

theorem noAntipodalNormals_submesh {Vf Vc : Type*} [Fintype Vf] [Fintype Vc]
    {M : SurfaceMesh3D Vf} (hM : NoAntipodalNormals M) (incl : Vc → Vf) :
    NoAntipodalNormals (submesh M incl) := by
  intro p q
  simpa using hM (incl p) (incl q)

/-- Recursive predicate checking that every consecutive pair `(u, v)` in `l : List V` has
non-antipodal vertex normals `M.normal u + M.normal v ≠ 0`. -/
def IsNonAntipodalChainList {V : Type*} [Fintype V] (M : SurfaceMesh3D V) : List V → Prop
  | [] => True
  | [_] => True
  | u :: v :: rest => (M.normal u + M.normal v ≠ 0) ∧ IsNonAntipodalChainList M (v :: rest)

/-- Predicate asserting that `l` is a non-antipodal vertex-normal chain from `q` to `p`. -/
def IsNonAntipodalChain {V : Type*} [Fintype V] (M : SurfaceMesh3D V) (q p : V)
    (l : List V) : Prop :=
  l.head? = some q ∧ l.getLast? = some p ∧ IsNonAntipodalChainList M l

/-- Mesh condition requiring every pair of vertices `p, q : V` to be connected by a finite
chain of pairwise non-antipodal vertex normals (allowing diametrically opposite normals as in
cylindrical artery meshes, provided they are connected via intermediate non-antipodal normals). -/
def NonAntipodalConnected {V : Type*} [Fintype V] (M : SurfaceMesh3D V) : Prop :=
  ∀ p q : V, ∃ l : List V, IsNonAntipodalChain M q p l

private lemma add_normal_ne_zero_se3 {V : Type*} [Fintype V] (g : SE3)
    (M : SurfaceMesh3D V) (u v : V) :
    (se3ActMesh g M).normal u + (se3ActMesh g M).normal v ≠ 0 ↔
      M.normal u + M.normal v ≠ 0 := by
  simp only [se3ActMesh_normal, ← so3Act_add]
  constructor
  · intro hne hzero
    apply hne
    rw [hzero, so3Act_zero]
  · intro hne hzero
    apply hne
    apply so3Act_injective (se3RotHom g)
    rw [so3Act_zero]
    exact hzero

theorem isNonAntipodalChainList_se3 {V : Type*} [Fintype V] (g : SE3)
    (M : SurfaceMesh3D V) :
    ∀ l : List V, IsNonAntipodalChainList (se3ActMesh g M) l ↔ IsNonAntipodalChainList M l := by
  intro l
  induction l with
  | nil => rfl
  | cons u rest ih =>
      cases rest with
      | nil => rfl
      | cons v tail =>
          simp only [IsNonAntipodalChainList, add_normal_ne_zero_se3 g M u v, ih]

theorem isNonAntipodalChain_se3 {V : Type*} [Fintype V] (g : SE3)
    (M : SurfaceMesh3D V) (q p : V) :
    IsNonAntipodalChain (se3ActMesh g M) q p = IsNonAntipodalChain M q p := by
  funext l
  simp only [IsNonAntipodalChain, isNonAntipodalChainList_se3 g M l]

theorem nonAntipodalConnected_se3 {V : Type*} [Fintype V] (g : SE3) {M : SurfaceMesh3D V}
    (hM : NonAntipodalConnected M) : NonAntipodalConnected (se3ActMesh g M) := by
  intro p q
  rw [isNonAntipodalChain_se3]
  exact hM p q

theorem NoAntipodalNormals.nonAntipodalConnected {V : Type*} [Fintype V]
    {M : SurfaceMesh3D V} (hM : NoAntipodalNormals M) : NonAntipodalConnected M := by
  intro p q
  exact ⟨[q, p], rfl, rfl, hM p q, trivial⟩

theorem nonAntipodalConnected_of_intermediate {V : Type*} [Fintype V] {M : SurfaceMesh3D V}
    (h : ∀ p q : V, M.normal q + M.normal p ≠ 0 ∨
      ∃ v : V, M.normal q + M.normal v ≠ 0 ∧ M.normal v + M.normal p ≠ 0) :
    NonAntipodalConnected M := by
  intro p q
  rcases h p q with hpq | ⟨v, hqv, hvp⟩
  · exact ⟨[q, p], rfl, rfl, hpq, trivial⟩
  · exact ⟨[q, v, p], rfl, rfl, hqv, hvp, trivial⟩

private noncomputable def normalRotSO3 {a b : Euc3} (hb : ‖b‖ = 1) (hab : a + b ≠ 0) : SO3 :=
  Classical.choose (so3_of_reflection_comp hb hab)

private lemma normalRotSO3_apply {a b : Euc3} (hb : ‖b‖ = 1) (hab : a + b ≠ 0) (x : Euc3) :
    so3Act (normalRotSO3 hb hab) x =
      Submodule.reflection (ℝ ∙ b)ᗮ (Submodule.reflection (ℝ ∙ (a + b))ᗮ x) :=
  Classical.choose_spec (so3_of_reflection_comp hb hab) x

private lemma normalRotSO3_map {a b : Euc3} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hab : a + b ≠ 0) : so3Act (normalRotSO3 hb hab) a = b := by
  rw [normalRotSO3_apply hb hab a]
  have href1 : Submodule.reflection (ℝ ∙ (a + b))ᗮ a = -b := by
    have hneg := TauCeti.reflection_orthogonal_singleton_add_apply_neg (a := a) (b := b)
      (by rw [ha, hb])
    have hlin := congrArg Neg.neg hneg
    simpa [map_neg] using hlin
  rw [href1, map_neg]
  have hrb : Submodule.reflection (ℝ ∙ b)ᗮ b = -b := by
    rw [TauCeti.reflection_orthogonal_singleton_apply hb, real_inner_self_eq_norm_sq, hb]
    simp [two_smul]
  rw [hrb, neg_neg]

private lemma reflection_so3Act (R : SO3) (u x : Euc3) :
    Submodule.reflection (ℝ ∙ so3Act R u)ᗮ (so3Act R x) =
      so3Act R (Submodule.reflection (ℝ ∙ u)ᗮ x) := by
  rw [TauCeti.reflection_orthogonal_singleton_apply_div_norm_sq,
    TauCeti.reflection_orthogonal_singleton_apply_div_norm_sq,
    norm_so3Act, inner_so3Act, so3Act_sub, so3Act_smul]

private lemma normalRotSO3_so3Act (R : SO3) {a b : Euc3} (hb : ‖b‖ = 1) (hab : a + b ≠ 0)
    (hb' : ‖so3Act R b‖ = 1) (hab' : so3Act R a + so3Act R b ≠ 0) :
    normalRotSO3 hb' hab' = R * normalRotSO3 hb hab * R⁻¹ := by
  apply so3ToLinearIsometryEquiv_injective
  refine LinearIsometryEquiv.ext fun x ↦ ?_
  rw [← so3Act_eq, ← so3Act_eq]
  rw [so3Act_mul, so3Act_mul, normalRotSO3_apply hb' hab' x,
    normalRotSO3_apply hb hab (so3Act R⁻¹ x)]
  have hsum : so3Act R a + so3Act R b = so3Act R (a + b) := (so3Act_add R a b).symm
  rw [hsum, ← so3Act_cancel_inv R x]
  rw [reflection_so3Act R (a + b) (so3Act R⁻¹ x), reflection_so3Act R b _]
  congr 2
  simp

private noncomputable def chainRotSO3 {V : Type*} [Fintype V] (M : SurfaceMesh3D V) :
    List V → SO3
  | [] => 1
  | [_] => 1
  | u :: v :: rest =>
      if h : M.normal u + M.normal v ≠ 0 then
        chainRotSO3 M (v :: rest) * normalRotSO3 (M.normal_unit v) h
      else 1

private lemma chainRotSO3_cons_cons {V : Type*} [Fintype V] (M : SurfaceMesh3D V)
    (u v : V) (rest : List V) :
    chainRotSO3 M (u :: v :: rest) =
      if h : M.normal u + M.normal v ≠ 0 then
        chainRotSO3 M (v :: rest) * normalRotSO3 (M.normal_unit v) h
      else 1 := rfl

private lemma chainRotSO3_map {V : Type*} [Fintype V] (M : SurfaceMesh3D V) :
    ∀ (l : List V) {q p : V}, IsNonAntipodalChain M q p l →
      so3Act (chainRotSO3 M l) (M.normal q) = M.normal p
  | [], _, _, h => by simp [IsNonAntipodalChain] at h
  | [a], q, p, h => by
      simp only [IsNonAntipodalChain, List.head?_cons, List.getLast?_singleton,
        Option.some.injEq] at h
      rcases h with ⟨rfl, rfl, _⟩
      simp [chainRotSO3]
  | u :: v :: rest, q, p, h => by
      simp only [IsNonAntipodalChain, List.head?_cons, Option.some.injEq,
        IsNonAntipodalChainList] at h
      rcases h with ⟨rfl, hlast, huv, hchain⟩
      have hlast' : (v :: rest).getLast? = some p := by
        simpa using hlast
      have ih := chainRotSO3_map M (v :: rest) ⟨rfl, hlast', hchain⟩
      rw [chainRotSO3_cons_cons, dite_eq_left_of_eq_true (eq_true huv), so3Act_mul,
        normalRotSO3_map (M.normal_unit u) (M.normal_unit v) huv, ih]

private lemma chainRotSO3_se3 {V : Type*} [Fintype V] (g : SE3) (M : SurfaceMesh3D V) :
    ∀ (l : List V), IsNonAntipodalChainList M l →
      chainRotSO3 (se3ActMesh g M) l =
        se3RotHom g * chainRotSO3 M l * (se3RotHom g)⁻¹
  | [], _ => by simp [chainRotSO3]
  | [_], _ => by simp [chainRotSO3]
  | u :: v :: rest, h => by
      rcases h with ⟨huv, hchain⟩
      have huv' : (se3ActMesh g M).normal u + (se3ActMesh g M).normal v ≠ 0 :=
        (add_normal_ne_zero_se3 g M u v).mpr huv
      have ih := chainRotSO3_se3 g M (v :: rest) hchain
      rw [chainRotSO3_cons_cons, chainRotSO3_cons_cons,
        dite_eq_left_of_eq_true (eq_true huv'), dite_eq_left_of_eq_true (eq_true huv), ih]
      simp only [se3ActMesh_normal]
      rw [normalRotSO3_so3Act (se3RotHom g) (M.normal_unit v) huv
          ((se3ActMesh g M).normal_unit v) _]
      simp [mul_assoc]

private noncomputable def normalPathRotSO3 {V : Type*} [Fintype V]
    {M : SurfaceMesh3D V} (hM : NonAntipodalConnected M) (q p : V) : SO3 :=
  if h : M.normal q + M.normal p ≠ 0 then
    normalRotSO3 (M.normal_unit p) h
  else
    chainRotSO3 M (Classical.choose (hM p q))

private lemma normalPathRotSO3_map {V : Type*} [Fintype V]
    {M : SurfaceMesh3D V} (hM : NonAntipodalConnected M) (q p : V) :
    so3Act (normalPathRotSO3 hM q p) (M.normal q) = M.normal p := by
  unfold normalPathRotSO3
  split_ifs with h
  · exact normalRotSO3_map (M.normal_unit q) (M.normal_unit p) h
  · exact chainRotSO3_map M (Classical.choose (hM p q)) (Classical.choose_spec (hM p q))

private lemma normalPathRotSO3_se3 {V : Type*} [Fintype V] (g : SE3)
    {M : SurfaceMesh3D V} (hM : NonAntipodalConnected M)
    (hMg : NonAntipodalConnected (se3ActMesh g M)) (q p : V) :
    normalPathRotSO3 hMg q p = se3RotHom g * normalPathRotSO3 hM q p * (se3RotHom g)⁻¹ := by
  unfold normalPathRotSO3
  split_ifs with h1 h2 h2
  · simp only [se3ActMesh_normal]
    exact normalRotSO3_so3Act (se3RotHom g) (M.normal_unit p) h2
      ((se3ActMesh g M).normal_unit p) _
  · exact False.elim (h2 ((add_normal_ne_zero_se3 g M q p).mp h1))
  · exact False.elim (h1 ((add_normal_ne_zero_se3 g M q p).mpr h2))
  · have hpred : IsNonAntipodalChain (se3ActMesh g M) q p = IsNonAntipodalChain M q p :=
      isNonAntipodalChain_se3 g M q p
    have hspec : IsNonAntipodalChain M q p (Classical.choose (hM p q)) :=
      Classical.choose_spec (hM p q)
    have hchoose : Classical.choose (hMg p q) = Classical.choose (hM p q) := by
      congr 1
    rw [hchoose]
    exact chainRotSO3_se3 g M (Classical.choose (hM p q)) hspec.2.2

private lemma normalRot_conjugate_mem_so2 {V : Type*} [Fintype V] {M : SurfaceMesh3D V}
    (hM : NonAntipodalConnected M) (w : MeshGauge M) (p q : V) :
    w.toLocal p * normalPathRotSO3 hM q p * (w.toLocal q)⁻¹ ∈
      Set.range so2ToSO3 := by
  rw [mem_range_so2ToSO3_iff, so3Act_mul, so3Act_mul]
  have hq : so3Act (w.toLocal q)⁻¹ e3 = M.normal q := by
    have hx := congrArg (so3Act (w.toLocal q)⁻¹) (w.map_normal q)
    rw [so3Act_inv_cancel] at hx
    exact hx.symm
  rw [hq, normalPathRotSO3_map hM q p, w.map_normal]

/-- Canonical Householder-reflection parallel transport along non-antipodal vertex chains on
any `NonAntipodalConnected` mesh (reducing to a single minimal-rotation reflection whenever
`M.normal q + M.normal p ≠ 0`, and extending seamlessly to cylindrical meshes with antipodal
normals). -/
noncomputable def normalRotTransport (V : Type*) [Fintype V] :
    MeshTransport V NonAntipodalConnected where
  P_se3 hM g := nonAntipodalConnected_se3 g hM
  pt {M} hM w p q := Classical.choose (normalRot_conjugate_mem_so2 hM w p q)
  pt_gaugeAction {M} hM w h p q := by
    apply so2ToSO3_injective
    have hspec1 := Classical.choose_spec (normalRot_conjugate_mem_so2 hM (gaugeAction h w) p q)
    have hspec2 := Classical.choose_spec (normalRot_conjugate_mem_so2 hM w p q)
    rw [hspec1, map_mul, map_mul, map_inv, hspec2]
    simp [gaugeAction_toLocal, _root_.mul_inv_rev, mul_assoc]
  pt_se3 {M} hM g hMg w p q := by
    apply so2ToSO3_injective
    have hspec1 := Classical.choose_spec (normalRot_conjugate_mem_so2 hMg (rotateGauge g w) p q)
    have hspec2 := Classical.choose_spec (normalRot_conjugate_mem_so2 hM w p q)
    rw [hspec1, hspec2]
    simp only [rotateGauge_toLocal]
    rw [normalPathRotSO3_se3 g hM hMg q p]
    simp [_root_.mul_inv_rev, mul_assoc]

end

end Papers.arxiv_2212_05023
