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

public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Order.Prod.Lex.Basic
public import Papers.arxiv_2212_05023.ConvAndBaselines

/-!
# Cluster Pooling, Unpooling, Activations, and Multi-Scale GEM-GCN Networks

Gauge-equivariant activation and normalization operators (`normReLU`, `scalarBatchNorm`),
disjoint 1-NN cluster partitions (`ClusterPartition`, `nearestCoarsePartition`), mesh pooling and
unpooling (`poolSignal`, `unpoolSignal`), and inductive multi-scale `MeshNet` architectures with
residual blocks, U-Net copy-and-concatenate connections, and structural proofs of gauge equivariance
and rotated-gauge `SE(3)` invariance for arXiv:2212.05023v2.

## Main declarations

- `Papers.«arxiv-2212.05023».normReLU`, `scalarBatchNorm`: gauge-equivariant nonlinearities and
  scalar batch normalization.
- `Papers.«arxiv-2212.05023».ClusterPartition`, `nearestCoarsePartition`, `poolSignal`,
  `unpoolSignal`, `poolSignal_unpoolSignal`: disjoint coarse-to-fine partitions and pooling/
  unpooling operators.
- `Papers.«arxiv-2212.05023».MeshNet`, `MeshNet.uBlockNearest`, `MeshNet.eval_gaugeAction`,
  `MeshNet.eval_se3`: multi-scale GEM-GCN + U-Net architectures and proofs of gauge equivariance
  and rotated-gauge `SE(3)` invariance.

## Source correspondence

- `content/method.tex` (`sec:architecture`, `subsec:pooling`).
- `appendix/proof.tex` (`F_M = F_{gM}` invariance under rotated gauges).
-/

public section

namespace Papers.arxiv_2212_05023

noncomputable section

universe u v

/-- Norm-ReLU activation `v ↦ ReLU(‖v‖ + b) · v / ‖v‖` on `Euc2` tangent vectors, which is
strictly `SO(2)`-equivariant and guards division at `‖v‖ = 0`. -/
def normReLU (b : ℝ) (v : Euc2) : Euc2 :=
  if ‖v‖ + b ≤ 0 ∨ ‖v‖ = 0 then 0 else ((‖v‖ + b) / ‖v‖) • v

theorem normReLU_so2Act (b : ℝ) (h : SO2) (v : Euc2) :
    normReLU b (so2Act h v) = so2Act h (normReLU b v) := by
  simp only [normReLU, norm_so2Act]
  split_ifs
  · exact (so2Act_zero h).symm
  · rw [so2Act_smul]

/-- Scalar batch-normalization operator normalizing by shift `μ` and scale `denom`:
trivial-representation `SO(2)`-equivariant and pose-independent. -/
def scalarBatchNorm {V : Type*} (μ denom : ℝ) (f : V → ℝ) : V → ℝ :=
  fun p ↦ (f p - μ) / denom

theorem scalarBatchNorm_equiv {V : Type*} (μ denom : ℝ) (h : V → SO2) (f : V → ℝ) :
    scalarBatchNorm μ denom (vertexRepAct (trivialScalarRep SO2) h f) =
      vertexRepAct (trivialScalarRep SO2) h (scalarBatchNorm μ denom f) := by
  funext p
  simp [scalarBatchNorm]

/-- Disjoint cluster partition of fine vertices `Vf` indexed by coarse vertices `Vc`
(`subsec:pooling`): `⋃_{p ∈ V_c} C(p) = V_f`, pairwise disjoint, and every cluster is nonempty. -/
@[ext]
structure ClusterPartition (Vf Vc : Type*) [Fintype Vf] [Fintype Vc] where
  /-- Fine vertices assigned to coarse vertex `p`. -/
  cluster : Vc → Finset Vf
  /-- Coarse cluster assignment `C⁻¹(q)` of each fine vertex `q`. -/
  parent : Vf → Vc
  /-- Membership characterization `q ∈ C(p) ↔ C⁻¹(q) = p`. -/
  mem_cluster_iff : ∀ (p : Vc) (q : Vf), q ∈ cluster p ↔ parent q = p
  /-- Every coarse cluster is nonempty (`|C(p)| > 0`). -/
  cluster_nonempty : ∀ p : Vc, (cluster p).Nonempty

theorem ClusterPartition.cluster_biUnion_eq_univ {Vf Vc : Type*} [Fintype Vf] [DecidableEq Vf]
    [Fintype Vc] (part : ClusterPartition Vf Vc) :
    Finset.univ.biUnion part.cluster = Finset.univ := by
  ext q
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, part.mem_cluster_iff, iff_true]
  exact ⟨part.parent q, rfl⟩

theorem ClusterPartition.cluster_disjoint {Vf Vc : Type*} [Fintype Vf] [Fintype Vc]
    (part : ClusterPartition Vf Vc) {p₁ p₂ : Vc} (hne : p₁ ≠ p₂) :
    Disjoint (part.cluster p₁) (part.cluster p₂) := by
  rw [Finset.disjoint_left]
  intro q hq₁ hq₂
  rw [part.mem_cluster_iff] at hq₁ hq₂
  exact hne (hq₁.symm.trans hq₂)

private noncomputable def nnKey {Vf Vc : Type*} [Fintype Vf]
    (M : SurfaceMesh3D Vf) (incl : Vc → Vf) (q : Vf) (p : Vc) : ℝ ×ₗ Vc :=
  toLex (dist (M.pos q) (M.pos (incl p)), p)

private noncomputable def nearestParent {Vf Vc : Type*} [Fintype Vf] [Fintype Vc]
    [LinearOrder Vc] [Nonempty Vc] (M : SurfaceMesh3D Vf) (incl : Vc → Vf) (q : Vf) : Vc :=
  (ofLex ((Finset.univ.image (nnKey M incl q)).min'
    (Finset.image_nonempty.mpr Finset.univ_nonempty))).2

private lemma nearestParent_incl {Vf Vc : Type*} [Fintype Vf] [Fintype Vc] [LinearOrder Vc]
    [Nonempty Vc] (M : SurfaceMesh3D Vf) (incl : Vc → Vf)
    (hinj : Function.Injective (M.pos ∘ incl)) (p : Vc) :
    nearestParent M incl (incl p) = p := by
  set S := Finset.univ.image (nnKey M incl (incl p))
  have hne : S.Nonempty := Finset.image_nonempty.mpr Finset.univ_nonempty
  have hmin_eq : S.min' hne = nnKey M incl (incl p) p := by
    apply le_antisymm
    · exact Finset.min'_le S _ (Finset.mem_image.mpr ⟨p, Finset.mem_univ p, rfl⟩)
    · rw [Finset.le_min'_iff]
      intro y hy
      rw [Finset.mem_image] at hy
      rcases hy with ⟨p', _, rfl⟩
      by_cases hp' : p' = p
      · subst hp'; exact le_rfl
      · have hpos : 0 < dist (M.pos (incl p)) (M.pos (incl p')) := by
          rw [dist_pos]
          intro heq
          exact hp' (hinj heq).symm
        have hzero : dist (M.pos (incl p)) (M.pos (incl p)) = 0 := dist_self _
        exact le_of_lt (Prod.Lex.toLex_lt_toLex.mpr (Or.inl (hzero ▸ hpos)))
  have hp_eq : nearestParent M incl (incl p) = (ofLex (S.min' hne)).2 := rfl
  rw [hp_eq, hmin_eq]
  rfl

/-- Canonical 1-NN cluster partition assigning each fine vertex `q ∈ Vf` to its closest coarse
vertex `incl p` (with deterministic lexicographic tie-breaking on `Vc`). -/
noncomputable def nearestCoarsePartition {Vf Vc : Type*} [Fintype Vf] [Fintype Vc]
    [LinearOrder Vc] [Nonempty Vc] (M : SurfaceMesh3D Vf) (incl : Vc → Vf)
    (hinj : Function.Injective (M.pos ∘ incl)) : ClusterPartition Vf Vc where
  cluster p := Finset.univ.filter fun q ↦ nearestParent M incl q = p
  parent q := nearestParent M incl q
  mem_cluster_iff p q := by simp
  cluster_nonempty p := ⟨incl p, by simp [nearestParent_incl M incl hinj p]⟩

theorem nearestCoarsePartition_se3 {Vf Vc : Type*} [Fintype Vf] [Fintype Vc] [LinearOrder Vc]
    [Nonempty Vc] (g : SE3) (M : SurfaceMesh3D Vf) (incl : Vc → Vf)
    (hinj : Function.Injective (M.pos ∘ incl))
    (hinj_g : Function.Injective ((se3ActMesh g M).pos ∘ incl)) :
    nearestCoarsePartition (se3ActMesh g M) incl hinj_g =
      nearestCoarsePartition M incl hinj := by
  have hkey : ∀ q : Vf, nnKey (se3ActMesh g M) incl q = nnKey M incl q := by
    intro q
    funext p
    simp [nnKey]
  have hpar : ∀ q : Vf, nearestParent (se3ActMesh g M) incl q = nearestParent M incl q := by
    intro q
    simp [nearestParent, hkey q]
  ext p q <;> simp [nearestCoarsePartition, hpar]

/-- Mesh pooling operator (`subsec:pooling`):
`ψ_pool(f)(p) = (1 / |C(p)|) ∑_{q ∈ C(p)} ρ(pt w (incl p) q) (f q)`. -/
def poolSignal {Vf Vc : Type*} [Fintype Vf] [Fintype Vc] {P : SurfaceMesh3D Vf → Prop}
    (pt : MeshTransport Vf P) {M : SurfaceMesh3D Vf} (hM : P M) (w : MeshGauge M)
    (incl : Vc → Vf) (part : ClusterPartition Vf Vc)
    {W : Type*} [AddCommGroup W] [Module ℝ W] (ρ : Representation ℝ SO2 W)
    (f : Vf → W) (p : Vc) : W :=
  ((1 : ℝ) / ((part.cluster p).card : ℝ)) •
    ∑ q ∈ part.cluster p, ρ (pt.pt hM w (incl p) q) (f q)

/-- Mesh unpooling operator (`subsec:pooling`):
`ψ_unpool(f)(q) = ρ⁻¹(C⁻¹(q), q) (f (C⁻¹(q)))`. -/
def unpoolSignal {Vf Vc : Type*} [Fintype Vf] [Fintype Vc] {P : SurfaceMesh3D Vf → Prop}
    (pt : MeshTransport Vf P) {M : SurfaceMesh3D Vf} (hM : P M) (w : MeshGauge M)
    (incl : Vc → Vf) (part : ClusterPartition Vf Vc)
    {W : Type*} [AddCommGroup W] [Module ℝ W] (ρ : Representation ℝ SO2 W)
    (f : Vc → W) (q : Vf) : W :=
  ρ (pt.pt hM w (incl (part.parent q)) q)⁻¹ (f (part.parent q))

theorem poolSignal_gaugeAction {Vf Vc : Type*} [Fintype Vf] [Fintype Vc]
    {P : SurfaceMesh3D Vf → Prop} (pt : MeshTransport Vf P) {M : SurfaceMesh3D Vf}
    (hM : P M) (w : MeshGauge M) (incl : Vc → Vf) (part : ClusterPartition Vf Vc)
    {W : Type*} [AddCommGroup W] [Module ℝ W] (ρ : Representation ℝ SO2 W)
    (h : Vf → SO2) (f : Vf → W) :
    poolSignal pt hM (gaugeAction h w) incl part ρ (vertexRepAct ρ h f) =
      vertexRepAct ρ (fun p ↦ h (incl p)) (poolSignal pt hM w incl part ρ f) := by
  funext p
  simp only [poolSignal, vertexRepAct_apply, pt.pt_gaugeAction hM w h, map_mul,
    mul_apply_eq_comp, map_smul, map_sum]
  congr 1
  refine Finset.sum_congr (rfl : part.cluster p = part.cluster p) fun q _ ↦ ?_
  have hq : ρ (h q)⁻¹ (ρ (h q) (f q)) = f q := by
    rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self]
  rw [hq]

theorem unpoolSignal_gaugeAction {Vf Vc : Type*} [Fintype Vf] [Fintype Vc]
    {P : SurfaceMesh3D Vf → Prop} (pt : MeshTransport Vf P) {M : SurfaceMesh3D Vf}
    (hM : P M) (w : MeshGauge M) (incl : Vc → Vf) (part : ClusterPartition Vf Vc)
    {W : Type*} [AddCommGroup W] [Module ℝ W] (ρ : Representation ℝ SO2 W)
    (h : Vf → SO2) (f : Vc → W) :
    unpoolSignal pt hM (gaugeAction h w) incl part ρ (vertexRepAct ρ (fun p ↦ h (incl p)) f) =
      vertexRepAct ρ h (unpoolSignal pt hM w incl part ρ f) := by
  funext q
  simp only [unpoolSignal, vertexRepAct_apply, pt.pt_gaugeAction hM w h, _root_.mul_inv_rev,
    inv_inv, map_mul, mul_apply_eq_comp]
  have hc : ρ (h (incl (part.parent q)))⁻¹ (ρ (h (incl (part.parent q))) (f (part.parent q))) =
      f (part.parent q) := by
    rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self]
  rw [hc]

theorem poolSignal_se3 {Vf Vc : Type*} [Fintype Vf] [Fintype Vc]
    {P : SurfaceMesh3D Vf → Prop} (pt : MeshTransport Vf P) {M : SurfaceMesh3D Vf}
    (hM : P M) (g : SE3) (w : MeshGauge M) (incl : Vc → Vf)
    (part : ClusterPartition Vf Vc) {W : Type*} [AddCommGroup W] [Module ℝ W]
    (ρ : Representation ℝ SO2 W) (f : Vf → W) :
    poolSignal pt (pt.P_se3 hM g) (rotateGauge g w) incl part ρ f =
      poolSignal pt hM w incl part ρ f := by
  funext p
  dsimp only [poolSignal]
  congr 1
  refine Finset.sum_congr (rfl : part.cluster p = part.cluster p) fun q _ ↦ ?_
  rw [pt.pt_se3 hM g (pt.P_se3 hM g) w (incl p) q]

theorem unpoolSignal_se3 {Vf Vc : Type*} [Fintype Vf] [Fintype Vc]
    {P : SurfaceMesh3D Vf → Prop} (pt : MeshTransport Vf P) {M : SurfaceMesh3D Vf}
    (hM : P M) (g : SE3) (w : MeshGauge M) (incl : Vc → Vf)
    (part : ClusterPartition Vf Vc) {W : Type*} [AddCommGroup W] [Module ℝ W]
    (ρ : Representation ℝ SO2 W) (f : Vc → W) :
    unpoolSignal pt (pt.P_se3 hM g) (rotateGauge g w) incl part ρ f =
      unpoolSignal pt hM w incl part ρ f := by
  funext q
  simp [unpoolSignal, pt.pt_se3 hM g (pt.P_se3 hM g) w (incl (part.parent q)) q]

/-- Unpooling followed by pooling recovers the coarse signal identically whenever all clusters are
nonempty. -/
theorem poolSignal_unpoolSignal {Vf Vc : Type*} [Fintype Vf] [Fintype Vc]
    {P : SurfaceMesh3D Vf → Prop} (pt : MeshTransport Vf P) {M : SurfaceMesh3D Vf}
    (hM : P M) (w : MeshGauge M) (incl : Vc → Vf) (part : ClusterPartition Vf Vc)
    {W : Type*} [AddCommGroup W] [Module ℝ W] (ρ : Representation ℝ SO2 W)
    (f : Vc → W) :
    poolSignal pt hM w incl part ρ (unpoolSignal pt hM w incl part ρ f) = f := by
  funext p
  simp only [poolSignal, unpoolSignal]
  have hsum : ∑ q ∈ part.cluster p,
      ρ (pt.pt hM w (incl p) q) (ρ (pt.pt hM w (incl (part.parent q)) q)⁻¹ (f (part.parent q))) =
      (part.cluster p).card • f p := by
    rw [← Finset.sum_const]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    rw [part.mem_cluster_iff] at hq
    rw [hq, ← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
  have hcard : ((part.cluster p).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (part.cluster_nonempty p).card_pos.ne'
  rw [hsum, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, one_div, inv_mul_cancel₀ hcard, one_smul]

/-- Inductive class of multi-scale GEM-GCN neural network architectures (`sec:architecture`),
built from GEM convolutions, pointwise/global gauge-equivariant operators, residual skip blocks,
copy-and-concatenate channel pairings, and hierarchical cluster pooling/unpooling U-Net blocks. -/
inductive MeshNet :
    {V : Type u} → [Fintype V] → {P : SurfaceMesh3D V → Prop} → MeshTransport V P →
    {W₁ W₂ : Type v} → [AddCommGroup W₁] → [Module ℝ W₁] →
    [AddCommGroup W₂] → [Module ℝ W₂] →
    Representation ℝ SO2 W₁ → Representation ℝ SO2 W₂ → Type (max (u + 1) (v + 1))
  | gemConv {V : Type u} [Fintype V] {P : SurfaceMesh3D V → Prop} {pt : MeshTransport V P}
      {W₁ W₂ : Type v} [AddCommGroup W₁] [Module ℝ W₁] [AddCommGroup W₂] [Module ℝ W₂]
      {ρ₁ : Representation ℝ SO2 W₁} {ρ₂ : Representation ℝ SO2 W₂}
      (r : ℝ) (K : GEMKernel ρ₁ ρ₂) (γ : W₂ → W₂)
      (hγ : ∀ (h : SO2) (x : W₂), γ (ρ₂ h x) = ρ₂ h (γ x)) :
      MeshNet pt ρ₁ ρ₂
  | pointwise {V : Type u} [Fintype V] {P : SurfaceMesh3D V → Prop} {pt : MeshTransport V P}
      {W₁ W₂ : Type v} [AddCommGroup W₁] [Module ℝ W₁] [AddCommGroup W₂] [Module ℝ W₂]
      {ρ₁ : Representation ℝ SO2 W₁} {ρ₂ : Representation ℝ SO2 W₂}
      (γ : W₁ → W₂) (hγ : ∀ (h : SO2) (x : W₁), γ (ρ₁ h x) = ρ₂ h (γ x)) :
      MeshNet pt ρ₁ ρ₂
  | vertexOp {V : Type u} [Fintype V] {P : SurfaceMesh3D V → Prop} {pt : MeshTransport V P}
      {W₁ W₂ : Type v} [AddCommGroup W₁] [Module ℝ W₁] [AddCommGroup W₂] [Module ℝ W₂]
      {ρ₁ : Representation ℝ SO2 W₁} {ρ₂ : Representation ℝ SO2 W₂}
      (op : (V → W₁) → (V → W₂))
      (hop : ∀ (h : V → SO2) (f : V → W₁),
        op (vertexRepAct ρ₁ h f) = vertexRepAct ρ₂ h (op f)) :
      MeshNet pt ρ₁ ρ₂
  | comp {V : Type u} [Fintype V] {P : SurfaceMesh3D V → Prop} {pt : MeshTransport V P}
      {W₁ W₂ W₃ : Type v} [AddCommGroup W₁] [Module ℝ W₁] [AddCommGroup W₂] [Module ℝ W₂]
      [AddCommGroup W₃] [Module ℝ W₃]
      {ρ₁ : Representation ℝ SO2 W₁} {ρ₂ : Representation ℝ SO2 W₂}
      {ρ₃ : Representation ℝ SO2 W₃} :
      MeshNet pt ρ₂ ρ₃ → MeshNet pt ρ₁ ρ₂ → MeshNet pt ρ₁ ρ₃
  | resBlock {V : Type u} [Fintype V] {P : SurfaceMesh3D V → Prop} {pt : MeshTransport V P}
      {W : Type v} [AddCommGroup W] [Module ℝ W] {ρ : Representation ℝ SO2 W} :
      MeshNet pt ρ ρ → MeshNet pt ρ ρ
  | concat {V : Type u} [Fintype V] {P : SurfaceMesh3D V → Prop} {pt : MeshTransport V P}
      {W₁ W₂ W₃ W₄ : Type v} [AddCommGroup W₁] [Module ℝ W₁] [AddCommGroup W₂] [Module ℝ W₂]
      [AddCommGroup W₃] [Module ℝ W₃] [AddCommGroup W₄] [Module ℝ W₄]
      {ρ₁ : Representation ℝ SO2 W₁} {ρ₂ : Representation ℝ SO2 W₂}
      {ρ₃ : Representation ℝ SO2 W₃} {ρ₄ : Representation ℝ SO2 W₄}
      (combine : W₂ → W₃ → W₄)
      (hcombine : ∀ (h : SO2) (x : W₂) (y : W₃),
        combine (ρ₂ h x) (ρ₃ h y) = ρ₄ h (combine x y)) :
      MeshNet pt ρ₁ ρ₂ → MeshNet pt ρ₁ ρ₃ → MeshNet pt ρ₁ ρ₄
  | uBlock {V : Type u} [Fintype V] {P : SurfaceMesh3D V → Prop} {pt : MeshTransport V P}
      {Vc : Type u} [Fintype Vc] {Pc : SurfaceMesh3D Vc → Prop} (pt_c : MeshTransport Vc Pc)
      {W₁ W₂ : Type v} [AddCommGroup W₁] [Module ℝ W₁] [AddCommGroup W₂] [Module ℝ W₂]
      {ρ₁ : Representation ℝ SO2 W₁} {ρ₂ : Representation ℝ SO2 W₂}
      (incl : Vc → V) (hP : ∀ {M : SurfaceMesh3D V}, P M → Pc (submesh M incl))
      (part : ∀ {M : SurfaceMesh3D V}, P M → ClusterPartition V Vc)
      (hpart_se3 : ∀ {M : SurfaceMesh3D V} (hM : P M) (g : SE3), part (pt.P_se3 hM g) = part hM) :
      MeshNet pt_c ρ₁ ρ₂ → MeshNet pt ρ₁ ρ₂

/-- Evaluate a `MeshNet` on a surface mesh `M`, validity proof `hM : P M`, tangent gauge `w`,
and input vertex field `f`. -/
def MeshNet.eval :
    {V : Type u} → [Fintype V] → {P : SurfaceMesh3D V → Prop} → {pt : MeshTransport V P} →
    {W₁ W₂ : Type v} → [AddCommGroup W₁] → [Module ℝ W₁] →
    [AddCommGroup W₂] → [Module ℝ W₂] →
    {ρ₁ : Representation ℝ SO2 W₁} → {ρ₂ : Representation ℝ SO2 W₂} →
    MeshNet pt ρ₁ ρ₂ → (M : SurfaceMesh3D V) → P M → MeshGauge M → (V → W₁) → (V → W₂)
  | _, _, _, pt, _, _, _, _, _, _, _, _,
      @MeshNet.gemConv _ _ _ _ _ _ _ _ _ _ _ _ r K γ _, _, hM, w, f =>
      fun p ↦ γ (gemConvMsg pt hM w r K f p)
  | _, _, _, _, _, _, _, _, _, _, _, _,
      @MeshNet.pointwise _ _ _ _ _ _ _ _ _ _ _ _ γ _, _, _, _, f =>
      fun p ↦ γ (f p)
  | _, _, _, _, _, _, _, _, _, _, _, _,
      @MeshNet.vertexOp _ _ _ _ _ _ _ _ _ _ _ _ op _, _, _, _, f =>
      op f
  | _, _, _, _, _, _, _, _, _, _, _, _,
      @MeshNet.comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F₂ F₁, M, hM, w, f =>
      F₂.eval M hM w (F₁.eval M hM w f)
  | _, _, _, _, _, _, _, _, _, _, _, _,
      @MeshNet.resBlock _ _ _ _ _ _ _ _ F, M, hM, w, f =>
      F.eval M hM w f + f
  | _, _, _, _, _, _, _, _, _, _, _, _,
      @MeshNet.concat _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ combine _ F₁ F₂, M, hM, w, f =>
      fun p ↦ combine (F₁.eval M hM w f p) (F₂.eval M hM w f p)
  | _, _, _, pt, _, _, _, _, _, _, ρ₁, ρ₂,
      @MeshNet.uBlock _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ incl hP part _ sub, M, hM, w, f =>
      let f_c := poolSignal pt hM w incl (part hM) ρ₁ f
      let g_c := sub.eval (submesh M incl) (hP hM) (restrictGauge w incl) f_c
      unpoolSignal pt hM w incl (part hM) ρ₂ g_c

@[simp]
theorem MeshNet.eval_gemConv {V : Type u} [Fintype V] {P : SurfaceMesh3D V → Prop}
    {pt : MeshTransport V P} {W₁ W₂ : Type v} [AddCommGroup W₁] [Module ℝ W₁]
    [AddCommGroup W₂] [Module ℝ W₂] {ρ₁ : Representation ℝ SO2 W₁}
    {ρ₂ : Representation ℝ SO2 W₂} (r : ℝ) (K : GEMKernel ρ₁ ρ₂) (γ : W₂ → W₂)
    (hγ : ∀ (h : SO2) (x : W₂), γ (ρ₂ h x) = ρ₂ h (γ x))
    (M : SurfaceMesh3D V) (hM : P M) (w : MeshGauge M) (f : V → W₁) :
    (MeshNet.gemConv (pt := pt) r K γ hγ).eval M hM w f =
      fun p ↦ γ (gemConvMsg pt hM w r K f p) := by
  simp only [MeshNet.eval]

@[simp]
theorem MeshNet.eval_pointwise {V : Type u} [Fintype V] {P : SurfaceMesh3D V → Prop}
    {pt : MeshTransport V P} {W₁ W₂ : Type v} [AddCommGroup W₁] [Module ℝ W₁]
    [AddCommGroup W₂] [Module ℝ W₂] {ρ₁ : Representation ℝ SO2 W₁}
    {ρ₂ : Representation ℝ SO2 W₂} (γ : W₁ → W₂)
    (hγ : ∀ (h : SO2) (x : W₁), γ (ρ₁ h x) = ρ₂ h (γ x))
    (M : SurfaceMesh3D V) (hM : P M) (w : MeshGauge M) (f : V → W₁) :
    (MeshNet.pointwise (pt := pt) γ hγ).eval M hM w f = fun p ↦ γ (f p) := by
  simp only [MeshNet.eval]

@[simp]
theorem MeshNet.eval_vertexOp {V : Type u} [Fintype V] {P : SurfaceMesh3D V → Prop}
    {pt : MeshTransport V P} {W₁ W₂ : Type v} [AddCommGroup W₁] [Module ℝ W₁]
    [AddCommGroup W₂] [Module ℝ W₂] {ρ₁ : Representation ℝ SO2 W₁}
    {ρ₂ : Representation ℝ SO2 W₂} (op : (V → W₁) → (V → W₂))
    (hop : ∀ (h : V → SO2) (f : V → W₁),
      op (vertexRepAct ρ₁ h f) = vertexRepAct ρ₂ h (op f))
    (M : SurfaceMesh3D V) (hM : P M) (w : MeshGauge M) (f : V → W₁) :
    (MeshNet.vertexOp (pt := pt) op hop).eval M hM w f = op f := by
  simp only [MeshNet.eval]

@[simp]
theorem MeshNet.eval_comp {V : Type u} [Fintype V] {P : SurfaceMesh3D V → Prop}
    {pt : MeshTransport V P} {W₁ W₂ W₃ : Type v} [AddCommGroup W₁] [Module ℝ W₁]
    [AddCommGroup W₂] [Module ℝ W₂] [AddCommGroup W₃] [Module ℝ W₃]
    {ρ₁ : Representation ℝ SO2 W₁} {ρ₂ : Representation ℝ SO2 W₂}
    {ρ₃ : Representation ℝ SO2 W₃} (F₂ : MeshNet pt ρ₂ ρ₃) (F₁ : MeshNet pt ρ₁ ρ₂)
    (M : SurfaceMesh3D V) (hM : P M) (w : MeshGauge M) (f : V → W₁) :
    (F₂.comp F₁).eval M hM w f = F₂.eval M hM w (F₁.eval M hM w f) :=
  (by simp only [MeshNet.eval] : (F₂.comp F₁).eval M hM w f = _)

@[simp]
theorem MeshNet.eval_resBlock {V : Type u} [Fintype V] {P : SurfaceMesh3D V → Prop}
    {pt : MeshTransport V P} {W : Type v} [AddCommGroup W] [Module ℝ W]
    {ρ : Representation ℝ SO2 W} (F : MeshNet pt ρ ρ)
    (M : SurfaceMesh3D V) (hM : P M) (w : MeshGauge M) (f : V → W) :
    (MeshNet.resBlock F).eval M hM w f = F.eval M hM w f + f :=
  (by simp only [MeshNet.eval] : (MeshNet.resBlock F).eval M hM w f = _)

@[simp]
theorem MeshNet.eval_concat {V : Type u} [Fintype V] {P : SurfaceMesh3D V → Prop}
    {pt : MeshTransport V P} {W₁ W₂ W₃ W₄ : Type v} [AddCommGroup W₁] [Module ℝ W₁]
    [AddCommGroup W₂] [Module ℝ W₂] [AddCommGroup W₃] [Module ℝ W₃]
    [AddCommGroup W₄] [Module ℝ W₄] {ρ₁ : Representation ℝ SO2 W₁}
    {ρ₂ : Representation ℝ SO2 W₂} {ρ₃ : Representation ℝ SO2 W₃}
    {ρ₄ : Representation ℝ SO2 W₄} (combine : W₂ → W₃ → W₄)
    (hcombine : ∀ (h : SO2) (x : W₂) (y : W₃),
      combine (ρ₂ h x) (ρ₃ h y) = ρ₄ h (combine x y))
    (F₁ : MeshNet pt ρ₁ ρ₂) (F₂ : MeshNet pt ρ₁ ρ₃)
    (M : SurfaceMesh3D V) (hM : P M) (w : MeshGauge M) (f : V → W₁) :
    (MeshNet.concat combine hcombine F₁ F₂).eval M hM w f =
      fun p ↦ combine (F₁.eval M hM w f p) (F₂.eval M hM w f p) :=
  (by simp only [MeshNet.eval] : (MeshNet.concat combine hcombine F₁ F₂).eval M hM w f = _)

private lemma MeshNet.eval_mesh_congr {V : Type u} [Fintype V] {P : SurfaceMesh3D V → Prop}
    {pt : MeshTransport V P} {W₁ W₂ : Type v} [AddCommGroup W₁] [Module ℝ W₁]
    [AddCommGroup W₂] [Module ℝ W₂] {ρ₁ : Representation ℝ SO2 W₁}
    {ρ₂ : Representation ℝ SO2 W₂} (net : MeshNet pt ρ₁ ρ₂)
    {M₁ M₂ : SurfaceMesh3D V} (hMeq : M₁ = M₂) (hM₁ : P M₁) (hM₂ : P M₂)
    (w₁ : MeshGauge M₁) (w₂ : MeshGauge M₂) (hw : ∀ p, w₁.toLocal p = w₂.toLocal p)
    (f : V → W₁) :
    net.eval M₁ hM₁ w₁ f = net.eval M₂ hM₂ w₂ f := by
  subst hMeq
  have hweq : w₁ = w₂ := MeshGauge.ext (funext hw)
  subst hweq
  rfl

/-- Smart constructor for a U-Net copy-and-concatenate branch pairing into `prodRep ρ₂ ρ₃`. -/
def MeshNet.copyConcat {V : Type u} [Fintype V] {P : SurfaceMesh3D V → Prop}
    {pt : MeshTransport V P} {W₁ W₂ W₃ : Type v} [AddCommGroup W₁] [Module ℝ W₁]
    [AddCommGroup W₂] [Module ℝ W₂] [AddCommGroup W₃] [Module ℝ W₃]
    {ρ₁ : Representation ℝ SO2 W₁} {ρ₂ : Representation ℝ SO2 W₂}
    {ρ₃ : Representation ℝ SO2 W₃}
    (F₁ : MeshNet pt ρ₁ ρ₂) (F₂ : MeshNet pt ρ₁ ρ₃) : MeshNet pt ρ₁ (prodRep ρ₂ ρ₃) :=
  MeshNet.concat Prod.mk (fun h x y ↦ (prodRep_apply ρ₂ ρ₃ h (x, y)).symm) F₁ F₂

/-- Smart constructor for a `uBlock` using the canonical 1-NN coarse cluster partition. -/
def MeshNet.uBlockNearest {V Vc : Type u} [Fintype V] [Fintype Vc] [LinearOrder Vc] [Nonempty Vc]
    {P : SurfaceMesh3D V → Prop} (pt : MeshTransport V P)
    {Pc : SurfaceMesh3D Vc → Prop} (pt_c : MeshTransport Vc Pc)
    {W₁ W₂ : Type v} [AddCommGroup W₁] [Module ℝ W₁] [AddCommGroup W₂] [Module ℝ W₂]
    {ρ₁ : Representation ℝ SO2 W₁} {ρ₂ : Representation ℝ SO2 W₂}
    (incl : Vc → V) (hinj : ∀ {M : SurfaceMesh3D V}, P M → Function.Injective (M.pos ∘ incl))
    (hP : ∀ {M : SurfaceMesh3D V}, P M → Pc (submesh M incl))
    (sub : MeshNet pt_c ρ₁ ρ₂) : MeshNet pt ρ₁ ρ₂ :=
  MeshNet.uBlock pt_c incl hP (fun {M} hM ↦ nearestCoarsePartition M incl (hinj hM))
    (fun {M} hM g ↦ nearestCoarsePartition_se3 g M incl (hinj hM) (hinj (pt.P_se3 hM g))) sub

/-- Every `MeshNet` is strictly equivariant under vertex-wise `SO(2)` gauge transformations
`h : V → SO(2)`. -/
theorem MeshNet.eval_gaugeAction :
    {V : Type u} → [Fintype V] → {P : SurfaceMesh3D V → Prop} → {pt : MeshTransport V P} →
    {W₁ W₂ : Type v} → [AddCommGroup W₁] → [Module ℝ W₁] →
    [AddCommGroup W₂] → [Module ℝ W₂] →
    {ρ₁ : Representation ℝ SO2 W₁} → {ρ₂ : Representation ℝ SO2 W₂} →
    (net : MeshNet pt ρ₁ ρ₂) → (M : SurfaceMesh3D V) → (hM : P M) →
    (w : MeshGauge M) → (h : V → SO2) → (f : V → W₁) →
    net.eval M hM (gaugeAction h w) (vertexRepAct ρ₁ h f) =
      vertexRepAct ρ₂ h (net.eval M hM w f)
  | _, _, _, pt, _, _, _, _, _, _, _, _,
      @MeshNet.gemConv _ _ _ _ _ _ _ _ _ _ _ _ r K γ hγ, M, hM, w, h, f => by
      funext p
      have hconv := congrFun (gemConvMsg_gaugeAction pt hM w r K h f) p
      simp only [MeshNet.eval]
      rw [hconv, vertexRepAct_apply, hγ (h p) (gemConvMsg pt hM w r K f p), vertexRepAct_apply]
  | _, _, _, _, _, _, _, _, _, _, _, _,
      @MeshNet.pointwise _ _ _ _ _ _ _ _ _ _ _ _ γ hγ, M, hM, w, h, f => by
      funext p
      simp [MeshNet.eval, hγ]
  | _, _, _, _, _, _, _, _, _, _, _, _,
      @MeshNet.vertexOp _ _ _ _ _ _ _ _ _ _ _ _ op hop, _, _, _, h, f =>
      hop h f
  | _, _, _, _, _, _, _, _, _, _, _, _,
      @MeshNet.comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F₂ F₁, M, hM, w, h, f => by
      simp only [MeshNet.eval]
      rw [F₁.eval_gaugeAction M hM w h f, F₂.eval_gaugeAction M hM w h (F₁.eval M hM w f)]
  | _, _, _, _, _, _, _, _, _, _, _, _,
      @MeshNet.resBlock _ _ _ _ _ _ _ _ F, M, hM, w, h, f => by
      simp only [MeshNet.eval]
      rw [F.eval_gaugeAction M hM w h f, vertexRepAct_add]
  | _, _, _, _, _, _, _, _, _, _, _, _,
      @MeshNet.concat _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ combine hcombine F₁ F₂,
      M, hM, w, h, f => by
      funext p
      have h1 := congrFun (F₁.eval_gaugeAction M hM w h f) p
      have h2 := congrFun (F₂.eval_gaugeAction M hM w h f) p
      simp only [MeshNet.eval, vertexRepAct_apply]
      rw [h1, h2, vertexRepAct_apply, vertexRepAct_apply]
      exact hcombine (h p) (F₁.eval M hM w f p) (F₂.eval M hM w f p)
  | _, _, _, pt, _, _, _, _, _, _, ρ₁, ρ₂,
      @MeshNet.uBlock _ _ _ _ _ _ _ pt_c _ _ _ _ _ _ _ _ incl hP part _ sub, M, hM, w, h, f => by
      simp only [MeshNet.eval]
      rw [poolSignal_gaugeAction pt hM w incl (part hM) ρ₁ h f, restrictGauge_gaugeAction]
      rw [sub.eval_gaugeAction (submesh M incl) (hP hM) (restrictGauge w incl)
        (fun p ↦ h (incl p)) (poolSignal pt hM w incl (part hM) ρ₁ f)]
      exact unpoolSignal_gaugeAction pt hM w incl (part hM) ρ₂ h _

/-- Every `MeshNet` is invariant under `SE(3)` rigid motions when the mesh gauge transforms by
`rotateGauge g w` (`F_{gM} = F_M`). -/
theorem MeshNet.eval_se3 :
    {V : Type u} → [Fintype V] → {P : SurfaceMesh3D V → Prop} → {pt : MeshTransport V P} →
    {W₁ W₂ : Type v} → [AddCommGroup W₁] → [Module ℝ W₁] →
    [AddCommGroup W₂] → [Module ℝ W₂] →
    {ρ₁ : Representation ℝ SO2 W₁} → {ρ₂ : Representation ℝ SO2 W₂} →
    (net : MeshNet pt ρ₁ ρ₂) → (g : SE3) → (M : SurfaceMesh3D V) → (hM : P M) →
    (w : MeshGauge M) → (f : V → W₁) →
    net.eval (se3ActMesh g M) (pt.P_se3 hM g) (rotateGauge g w) f = net.eval M hM w f
  | _, _, _, pt, _, _, _, _, _, _, _, _,
      @MeshNet.gemConv _ _ _ _ _ _ _ _ _ _ _ _ r K γ _, g, M, hM, w, f => by
      funext p
      simp only [MeshNet.eval]
      rw [gemConvMsg_se3 pt hM g w r K f]
  | _, _, _, _, _, _, _, _, _, _, _, _,
      @MeshNet.pointwise _ _ _ _ _ _ _ _ _ _ _ _ _ _, _, _, _, _, _ => rfl
  | _, _, _, _, _, _, _, _, _, _, _, _,
      @MeshNet.vertexOp _ _ _ _ _ _ _ _ _ _ _ _ _ _, _, _, _, _, _ => rfl
  | _, _, _, _, _, _, _, _, _, _, _, _,
      @MeshNet.comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F₂ F₁, g, M, hM, w, f => by
      simp only [MeshNet.eval]
      rw [F₁.eval_se3 g M hM w f, F₂.eval_se3 g M hM w (F₁.eval M hM w f)]
  | _, _, _, _, _, _, _, _, _, _, _, _,
      @MeshNet.resBlock _ _ _ _ _ _ _ _ F, g, M, hM, w, f => by
      simp only [MeshNet.eval]
      rw [F.eval_se3 g M hM w f]
  | _, _, _, _, _, _, _, _, _, _, _, _,
      @MeshNet.concat _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F₁ F₂, g, M, hM, w, f => by
      funext p
      simp only [MeshNet.eval]
      rw [F₁.eval_se3 g M hM w f, F₂.eval_se3 g M hM w f]
  | _, _, _, pt, _, _, _, _, _, _, ρ₁, ρ₂,
      @MeshNet.uBlock _ _ _ _ _ _ _ pt_c _ _ _ _ _ _ _ _ incl hP part hpart_se3 sub,
      g, M, hM, w, f => by
      simp only [MeshNet.eval]
      rw [hpart_se3 hM g, poolSignal_se3 pt hM g w incl (part hM) ρ₁ f]
      have hsub_eval :
          sub.eval (submesh (se3ActMesh g M) incl) (hP (pt.P_se3 hM g))
            (restrictGauge (rotateGauge g w) incl) (poolSignal pt hM w incl (part hM) ρ₁ f) =
          sub.eval (submesh M incl) (hP hM) (restrictGauge w incl)
            (poolSignal pt hM w incl (part hM) ρ₁ f) := by
        rw [sub.eval_mesh_congr (submesh_se3ActMesh g M incl) (hP (pt.P_se3 hM g))
          (pt_c.P_se3 (hP hM) g) (restrictGauge (rotateGauge g w) incl)
          (rotateGauge g (restrictGauge w incl)) (fun p ↦ by simp)]
        exact sub.eval_se3 g (submesh M incl) (hP hM) (restrictGauge w incl) _
      rw [hsub_eval, unpoolSignal_se3 pt hM g w incl (part hM) ρ₂]

end

end Papers.arxiv_2212_05023
