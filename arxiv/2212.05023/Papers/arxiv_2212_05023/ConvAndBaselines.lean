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

public import Mathlib.Analysis.Complex.Exponential
public import Papers.arxiv_2212_05023.MeshAndGauges

/-!
# Message-Passing Convolution, Anisotropy, Baselines, and GEM Convolution

Pointwise vertex-field representations, message-passing convolution (`eq:conv`), anisotropy
(`Definition 1`), baseline architectures (isotropic convolution, attention-scaled convolution,
and `PointNet++`), and gauge-equivariant mesh (GEM) kernels and convolution for arXiv:2212.05023v2.

## Main declarations

- `Papers.«arxiv-2212.05023».vertexRepAct`, `vertexRepEquiv`, `prodRep`, `trivialScalarRep`:
  vertex-wise representation actions and direct-product representations.
- `Papers.«arxiv-2212.05023».convMsg`, `IsIsotropicOn`, `IsAnisotropicOn`,
  `ConvLayerIsAnisotropic`: message-passing convolution and Definition 1 (anisotropy).
- `Papers.«arxiv-2212.05023».isoConvMsg`, `attConvMsg`, `pointNetPPMessage`: baseline operators
  with isotropy, attention-anisotropy, translation-invariance, and non-rotation-equivariance
  results.
- `Papers.«arxiv-2212.05023».GEMKernel`, `gemConvMsg`, `gemKernelVectorOuterProd`,
  `gemKernelScalarToVec`: gauge-equivariant steerable kernels, message passing, and concrete
  anisotropic steerable filters.

## Source correspondence

- `content/method.tex` (`Convolution layer`, Definition 1, `Gauge-equivariant mesh convolution`,
  `subsec:baselines`).
-/

public section

namespace Papers.arxiv_2212_05023

noncomputable section

/-- Pointwise vertex-wise action of a group-valued field `h : V → G` on a mesh signal
`f : V → W` via a representation `ρ : Representation ℝ G W`. -/
def vertexRepAct {V G W : Type*} [Group G] [AddCommGroup W] [Module ℝ W]
    (ρ : Representation ℝ G W) (h : V → G) (f : V → W) : V → W :=
  fun p ↦ ρ (h p) (f p)

@[simp]
theorem vertexRepAct_apply {V G W : Type*} [Group G] [AddCommGroup W] [Module ℝ W]
    (ρ : Representation ℝ G W) (h : V → G) (f : V → W) (p : V) :
    vertexRepAct ρ h f p = ρ (h p) (f p) := by
  rw [vertexRepAct]

@[simp]
theorem vertexRepAct_one {V G W : Type*} [Group G] [AddCommGroup W] [Module ℝ W]
    (ρ : Representation ℝ G W) (f : V → W) :
    vertexRepAct ρ (fun _ ↦ (1 : G)) f = f := by
  funext p
  simp

@[simp]
theorem vertexRepAct_mul {V G W : Type*} [Group G] [AddCommGroup W] [Module ℝ W]
    (ρ : Representation ℝ G W) (h₁ h₂ : V → G) (f : V → W) :
    vertexRepAct ρ h₁ (vertexRepAct ρ h₂ f) = vertexRepAct ρ (fun p ↦ h₁ p * h₂ p) f := by
  funext p
  simp [map_mul]

theorem vertexRepAct_inv_cancel {V G W : Type*} [Group G] [AddCommGroup W] [Module ℝ W]
    (ρ : Representation ℝ G W) (h : V → G) (f : V → W) :
    vertexRepAct ρ (fun p ↦ (h p)⁻¹) (vertexRepAct ρ h f) = f := by
  rw [vertexRepAct_mul]
  simp

theorem vertexRepAct_cancel_inv {V G W : Type*} [Group G] [AddCommGroup W] [Module ℝ W]
    (ρ : Representation ℝ G W) (h : V → G) (f : V → W) :
    vertexRepAct ρ h (vertexRepAct ρ (fun p ↦ (h p)⁻¹) f) = f := by
  rw [vertexRepAct_mul]
  simp

@[simp]
theorem vertexRepAct_add {V G W : Type*} [Group G] [AddCommGroup W] [Module ℝ W]
    (ρ : Representation ℝ G W) (h : V → G) (f₁ f₂ : V → W) :
    vertexRepAct ρ h (f₁ + f₂) = vertexRepAct ρ h f₁ + vertexRepAct ρ h f₂ := by
  funext p
  simp

@[simp]
theorem vertexRepAct_smul {V G W : Type*} [Group G] [AddCommGroup W] [Module ℝ W]
    (ρ : Representation ℝ G W) (h : V → G) (c : ℝ) (f : V → W) :
    vertexRepAct ρ h (c • f) = c • vertexRepAct ρ h f := by
  funext p
  simp

theorem vertexRepAct_restrictSO2 {V W : Type*} [AddCommGroup W] [Module ℝ W]
    (ρ : Representation ℝ SO3 W) (h : V → SO2) (f : V → W) :
    vertexRepAct (restrictSO2 ρ) h f = vertexRepAct ρ (fun p ↦ so2ToSO3 (h p)) f := by
  funext p
  simp

theorem vertexRepAct_extendToSE3 {V W : Type*} [AddCommGroup W] [Module ℝ W]
    (ρ : Representation ℝ SO3 W) (g : SE3) (f : V → W) :
    vertexRepAct (extendToSE3 ρ) (fun _ ↦ g) f = vertexRepAct ρ (fun _ ↦ se3RotHom g) f := by
  funext p
  simp

/-- Pointwise vertex action `ρ(w_M)` packaged as a linear equivalence `X(V, W) ≃ₗ[ℝ] X(V, W)`. -/
def vertexRepEquiv {V G W : Type*} [Group G] [AddCommGroup W] [Module ℝ W]
    (ρ : Representation ℝ G W) (h : V → G) : (V → W) ≃ₗ[ℝ] (V → W) where
  toFun := vertexRepAct ρ h
  invFun := vertexRepAct ρ (fun p ↦ (h p)⁻¹)
  left_inv f := vertexRepAct_inv_cancel ρ h f
  right_inv f := vertexRepAct_cancel_inv ρ h f
  map_add' := vertexRepAct_add ρ h
  map_smul' := vertexRepAct_smul ρ h

@[simp]
theorem vertexRepEquiv_apply {V G W : Type*} [Group G] [AddCommGroup W] [Module ℝ W]
    (ρ : Representation ℝ G W) (h : V → G) (f : V → W) :
    vertexRepEquiv ρ h f = vertexRepAct ρ h f := by
  rw [vertexRepEquiv]
  rfl

@[simp]
theorem vertexRepEquiv_symm_apply {V G W : Type*} [Group G] [AddCommGroup W] [Module ℝ W]
    (ρ : Representation ℝ G W) (h : V → G) (f : V → W) :
    (vertexRepEquiv ρ h).symm f = vertexRepAct ρ (fun p ↦ (h p)⁻¹) f := by
  rw [vertexRepEquiv]
  rfl

/-- An orthogonal representation induces a norm-preserving linear map `ρ(w_M)` on `L²(V, W)`. -/
theorem norm_vertexRepAct {V G W : Type*} [Fintype V] [Group G] [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] {ρ : Representation ℝ G W} (hρ : IsOrthogonalRep ρ)
    (h : V → G) (f : V → W) :
    ‖WithLp.toLp 2 (vertexRepAct ρ h f)‖ = ‖WithLp.toLp 2 f‖ := by
  rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
  simp [hρ.norm_map]

/-- Direct-product representation on `W₁ × W₂` used for U-Net copy-and-concatenate connections. -/
def prodRep {G W₁ W₂ : Type*} [Group G] [AddCommGroup W₁] [Module ℝ W₁]
    [AddCommGroup W₂] [Module ℝ W₂] (ρ₁ : Representation ℝ G W₁)
    (ρ₂ : Representation ℝ G W₂) : Representation ℝ G (W₁ × W₂) where
  toFun g :=
    { toFun := fun x ↦ (ρ₁ g x.1, ρ₂ g x.2)
      map_add' := fun x y ↦ by ext <;> simp
      map_smul' := fun c x ↦ by ext <;> simp }
  map_one' := by ext x <;> simp
  map_mul' g₁ g₂ := by ext x <;> simp [map_mul]

@[simp]
theorem prodRep_apply {G W₁ W₂ : Type*} [Group G] [AddCommGroup W₁] [Module ℝ W₁]
    [AddCommGroup W₂] [Module ℝ W₂] (ρ₁ : Representation ℝ G W₁)
    (ρ₂ : Representation ℝ G W₂) (g : G) (x : W₁ × W₂) :
    prodRep ρ₁ ρ₂ g x = (ρ₁ g x.1, ρ₂ g x.2) := by
  rw [prodRep, MonoidHom.coe_mk, OneHom.coe_mk]
  rfl

/-- Trivial scalar representation of a group `G` on `ℝ`. -/
def trivialScalarRep (G : Type*) [Group G] : Representation ℝ G ℝ := 1

@[simp]
theorem trivialScalarRep_apply {G : Type*} [Group G] (g : G) (x : ℝ) :
    trivialScalarRep G g x = x := by
  rw [trivialScalarRep, MonoidHom.one_apply]
  rfl

/-- Message-passing operator (`eq:conv`):
`φ(p, f) = ∑_{q ∈ B_r(p) ∩ V} K(p, q) (ρ(p, q) (f q))`. -/
def convMsg {V W₁ W₂ : Type*} [Fintype V] [AddCommGroup W₁] [Module ℝ W₁]
    [AddCommGroup W₂] [Module ℝ W₂] (M : SurfaceMesh3D V) (r : ℝ)
    (K : V → V → (W₁ →ₗ[ℝ] W₂)) (ρ : V → V → (W₁ →ₗ[ℝ] W₁))
    (f : V → W₁) (p : V) : W₂ :=
  ∑ q ∈ ballNbr M r p, K p q (ρ p q (f q))

theorem convMsg_def {V W₁ W₂ : Type*} [Fintype V] [AddCommGroup W₁] [Module ℝ W₁]
    [AddCommGroup W₂] [Module ℝ W₂] (M : SurfaceMesh3D V) (r : ℝ)
    (K : V → V → (W₁ →ₗ[ℝ] W₂)) (ρ : V → V → (W₁ →ₗ[ℝ] W₁))
    (f : V → W₁) (p : V) :
    convMsg M r K ρ f p = ∑ q ∈ ballNbr M r p, K p q (ρ p q (f q)) :=
  (by rw [convMsg] : convMsg M r K ρ f p = _)

/-- Full convolution layer `(φ * f)(p) = γ(φ(p, f))` with update function `γ`. -/
def convLayer {V W₁ W₂ W₃ : Type*} [Fintype V] [AddCommGroup W₁] [Module ℝ W₁]
    [AddCommGroup W₂] [Module ℝ W₂] (M : SurfaceMesh3D V) (r : ℝ)
    (K : V → V → (W₁ →ₗ[ℝ] W₂)) (ρ : V → V → (W₁ →ₗ[ℝ] W₁))
    (γ : W₂ → W₃) (f : V → W₁) (p : V) : W₃ :=
  γ (convMsg M r K ρ f p)

theorem convLayer_def {V W₁ W₂ W₃ : Type*} [Fintype V] [AddCommGroup W₁] [Module ℝ W₁]
    [AddCommGroup W₂] [Module ℝ W₂] (M : SurfaceMesh3D V) (r : ℝ)
    (K : V → V → (W₁ →ₗ[ℝ] W₂)) (ρ : V → V → (W₁ →ₗ[ℝ] W₁))
    (γ : W₂ → W₃) (f : V → W₁) (p : V) :
    convLayer M r K ρ γ f p = γ (convMsg M r K ρ f p) :=
  (by rw [convLayer] : convLayer M r K ρ γ f p = _)

/-- Definition 1 (Isotropy): a bivariable function `G(p, q)` is isotropic on `r`-ball
neighborhoods if `G(p, q)` is constant in `q ∈ B_r(p) ∩ V` for every `p ∈ V`. -/
def IsIsotropicOn {V α : Type*} [Fintype V] (M : SurfaceMesh3D V) (r : ℝ)
    (G : V → V → α) : Prop :=
  ∀ p : V, ∀ q₁ ∈ ballNbr M r p, ∀ q₂ ∈ ballNbr M r p, G p q₁ = G p q₂

/-- Definition 1 (Anisotropy): `G(p, q)` is anisotropic if it is not constant in
`q ∈ B_r(p) ∩ V` across all neighborhoods. -/
def IsAnisotropicOn {V α : Type*} [Fintype V] (M : SurfaceMesh3D V) (r : ℝ)
    (G : V → V → α) : Prop :=
  ¬ IsIsotropicOn M r G

theorem isAnisotropicOn_iff_not_isIsotropicOn {V α : Type*} [Fintype V]
    (M : SurfaceMesh3D V) (r : ℝ) (G : V → V → α) :
    IsAnisotropicOn M r G ↔ ¬ IsIsotropicOn M r G :=
  (Iff.rfl : IsAnisotropicOn M r G ↔ _)

theorem isAnisotropicOn_iff_exists {V α : Type*} [Fintype V]
    (M : SurfaceMesh3D V) (r : ℝ) (G : V → V → α) :
    IsAnisotropicOn M r G ↔
      ∃ p : V, ∃ q₁ ∈ ballNbr M r p, ∃ q₂ ∈ ballNbr M r p, G p q₁ ≠ G p q₂ := by
  change ¬ (∀ p : V, ∀ q₁ ∈ ballNbr M r p, ∀ q₂ ∈ ballNbr M r p, G p q₁ = G p q₂) ↔ _
  push Not
  rfl

/-- Definition 1 (Anisotropic layer): a convolution layer `(K, ρ)` is anisotropic if either its
kernel `K` or its aggregation matrix `ρ` is anisotropic. -/
def ConvLayerIsAnisotropic {V W₁ W₂ : Type*} [Fintype V] [AddCommGroup W₁] [Module ℝ W₁]
    [AddCommGroup W₂] [Module ℝ W₂] (M : SurfaceMesh3D V) (r : ℝ)
    (K : V → V → (W₁ →ₗ[ℝ] W₂)) (ρ : V → V → (W₁ →ₗ[ℝ] W₁)) : Prop :=
  IsAnisotropicOn M r K ∨ IsAnisotropicOn M r ρ

/-- Isotropic baseline kernel `K(p, q) = (1 / |B_r(p) ∩ V|) · W`. -/
def isoKernel {V W₁ W₂ : Type*} [Fintype V] [AddCommGroup W₁] [Module ℝ W₁]
    [AddCommGroup W₂] [Module ℝ W₂] (M : SurfaceMesh3D V) (r : ℝ)
    (W : W₁ →ₗ[ℝ] W₂) (p _ : V) : W₁ →ₗ[ℝ] W₂ :=
  ((1 : ℝ) / ((ballNbr M r p).card : ℝ)) • W

theorem isoKernel_def {V W₁ W₂ : Type*} [Fintype V] [AddCommGroup W₁] [Module ℝ W₁]
    [AddCommGroup W₂] [Module ℝ W₂] (M : SurfaceMesh3D V) (r : ℝ)
    (W : W₁ →ₗ[ℝ] W₂) (p q : V) :
    isoKernel M r W p q = ((1 : ℝ) / ((ballNbr M r p).card : ℝ)) • W :=
  (by rw [isoKernel] : isoKernel M r W p q = _)

/-- Isotropic baseline message passing (`IsoGCN`) with identity aggregation `ρ(p, q) = I`. -/
def isoConvMsg {V W₁ W₂ : Type*} [Fintype V] [AddCommGroup W₁] [Module ℝ W₁]
    [AddCommGroup W₂] [Module ℝ W₂] (M : SurfaceMesh3D V) (r : ℝ)
    (W : W₁ →ₗ[ℝ] W₂) (f : V → W₁) (p : V) : W₂ :=
  convMsg M r (isoKernel M r W) (fun _ _ ↦ LinearMap.id) f p

theorem isIsotropicOn_isoKernel {V W₁ W₂ : Type*} [Fintype V] [AddCommGroup W₁] [Module ℝ W₁]
    [AddCommGroup W₂] [Module ℝ W₂] (M : SurfaceMesh3D V) (r : ℝ) (W : W₁ →ₗ[ℝ] W₂) :
    IsIsotropicOn M r (isoKernel M r W) := by
  intro p q₁ _ q₂ _
  rw [isoKernel_def M, isoKernel_def M]

theorem isIsotropicOn_idTransport {V W : Type*} [Fintype V] [AddCommGroup W] [Module ℝ W]
    (M : SurfaceMesh3D V) (r : ℝ) :
    IsIsotropicOn M r (fun _ _ : V ↦ (LinearMap.id : W →ₗ[ℝ] W)) := by
  intro p q₁ h₁ _ _
  have : q₁ ∈ ballNbr M r p := h₁
  rfl

theorem not_convLayerIsAnisotropic_iso {V W₁ W₂ : Type*} [Fintype V] [AddCommGroup W₁]
    [Module ℝ W₁] [AddCommGroup W₂] [Module ℝ W₂] (M : SurfaceMesh3D V) (r : ℝ)
    (W : W₁ →ₗ[ℝ] W₂) :
    ¬ ConvLayerIsAnisotropic M r (isoKernel M r W) (fun _ _ ↦ LinearMap.id) := by
  rintro (hK | hρ)
  · exact hK (isIsotropicOn_isoKernel M r W)
  · exact hρ (isIsotropicOn_idTransport M r)

theorem isoConvMsg_se3 {V W₁ W₂ : Type*} [Fintype V] [AddCommGroup W₁] [Module ℝ W₁]
    [AddCommGroup W₂] [Module ℝ W₂] (g : SE3) (M : SurfaceMesh3D V) (r : ℝ)
    (W : W₁ →ₗ[ℝ] W₂) (f : V → W₁) :
    isoConvMsg (se3ActMesh g M) r W f = isoConvMsg M r W f := by
  funext p
  simp [isoConvMsg, convMsg_def, isoKernel_def, ballNbr_se3 g M r]

/-- Neighborhood softmax attention weight `σ((f(q) - f(p)) · w)` normalized over `B_r(p) ∩ V`. -/
def attWeight {V W : Type*} [Fintype V] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (M : SurfaceMesh3D V) (r : ℝ) (w : W) (f : V → W) (p q : V) : ℝ :=
  Real.exp (inner ℝ (f q - f p) w) /
    ∑ q' ∈ ballNbr M r p, Real.exp (inner ℝ (f q' - f p) w)

theorem attWeight_pos {V W : Type*} [Fintype V] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (M : SurfaceMesh3D V) {r : ℝ} (hr : 0 ≤ r) (w : W) (f : V → W) (p q : V) :
    0 < attWeight M r w f p q := by
  rw [attWeight]
  refine div_pos (Real.exp_pos _) ?_
  exact Finset.sum_pos (fun q' _ ↦ Real.exp_pos _) (ballNbr_nonempty M hr p)

theorem sum_attWeight_eq_one {V W : Type*} [Fintype V] [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] (M : SurfaceMesh3D V) {r : ℝ} (hr : 0 ≤ r)
    (w : W) (f : V → W) (p : V) :
    ∑ q ∈ ballNbr M r p, attWeight M r w f p q = 1 := by
  have hden : ∑ q' ∈ ballNbr M r p, Real.exp (inner ℝ (f q' - f p) w) ≠ 0 :=
    ne_of_gt (Finset.sum_pos (fun q' _ ↦ Real.exp_pos _) (ballNbr_nonempty M hr p))
  simp [attWeight, ← Finset.sum_div, hden]

/-- Attention-scaled aggregation operator `ρ(p, q) = σ((f(q) - f(p)) · w) · I`. -/
def attTransport {V W : Type*} [Fintype V] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (M : SurfaceMesh3D V) (r : ℝ) (w : W) (f : V → W) (p q : V) : W →ₗ[ℝ] W :=
  attWeight M r w f p q • LinearMap.id

/-- Attention-scaled convolution baseline (`AttGCN`). -/
def attConvMsg {V W₁ W₂ : Type*} [Fintype V] [NormedAddCommGroup W₁] [InnerProductSpace ℝ W₁]
    [AddCommGroup W₂] [Module ℝ W₂] (M : SurfaceMesh3D V) (r : ℝ) (W : W₁ →ₗ[ℝ] W₂)
    (w : W₁) (f : V → W₁) (p : V) : W₂ :=
  convMsg M r (isoKernel M r W) (attTransport M r w f) f p

theorem attConvMsg_anisotropic_of_diff {V W₁ W₂ : Type*} [Fintype V] [NormedAddCommGroup W₁]
    [InnerProductSpace ℝ W₁] [Nontrivial W₁] [AddCommGroup W₂] [Module ℝ W₂]
    (M : SurfaceMesh3D V) (r : ℝ) (W : W₁ →ₗ[ℝ] W₂) (w : W₁) (f : V → W₁)
    (hdiff : ∃ p : V, ∃ q₁ ∈ ballNbr M r p, ∃ q₂ ∈ ballNbr M r p,
      inner ℝ (f q₁ - f p) w ≠ inner ℝ (f q₂ - f p) w) :
    ConvLayerIsAnisotropic M r (isoKernel M r W) (attTransport M r w f) := by
  right
  rw [isAnisotropicOn_iff_exists]
  rcases hdiff with ⟨p, q₁, hq₁, q₂, hq₂, hne⟩
  refine ⟨p, q₁, hq₁, q₂, hq₂, ?_⟩
  intro heq
  obtain ⟨v, hv⟩ := exists_ne (0 : W₁)
  have hval := congrArg (fun L : W₁ →ₗ[ℝ] W₁ ↦ L v) heq
  simp only [attTransport, LinearMap.smul_apply, LinearMap.id_apply] at hval
  have hw_eq : attWeight M r w f p q₁ = attWeight M r w f p q₂ :=
    smul_left_injective ℝ hv hval
  have hden : ∑ q' ∈ ballNbr M r p, Real.exp (inner ℝ (f q' - f p) w) ≠ 0 :=
    ne_of_gt (Finset.sum_pos (fun q' _ ↦ Real.exp_pos _) ⟨q₁, hq₁⟩)
  have hexp : Real.exp (inner ℝ (f q₁ - f p) w) = Real.exp (inner ℝ (f q₂ - f p) w) := by
    have := congrArg (· * ∑ q' ∈ ballNbr M r p, Real.exp (inner ℝ (f q' - f p) w)) hw_eq
    simpa [attWeight, div_mul_cancel₀ _ hden] using this
  exact hne (Real.exp_injective hexp)

theorem attConvMsg_se3 {V W₁ W₂ : Type*} [Fintype V] [NormedAddCommGroup W₁]
    [InnerProductSpace ℝ W₁] [AddCommGroup W₂] [Module ℝ W₂]
    (g : SE3) (M : SurfaceMesh3D V) (r : ℝ) (W : W₁ →ₗ[ℝ] W₂) (w : W₁) (f : V → W₁) :
    attConvMsg (se3ActMesh g M) r W w f = attConvMsg M r W w f := by
  funext p
  simp [attConvMsg, convMsg_def, isoKernel_def, attTransport, attWeight, ballNbr_se3 g M r]

/-- PointNet++ message passing operator:
`φ_k(p) = max_{q ∈ B_r(p) ∩ V} Θ_k(f(q), v_{p → q})`. -/
def pointNetPPMessage {V : Type*} [Fintype V] {c_in c_out : ℕ}
    (M : SurfaceMesh3D V) {r : ℝ} (hr : 0 ≤ r)
    (Θ : (Fin c_in → ℝ) → Euc3 → (Fin c_out → ℝ))
    (f : V → Fin c_in → ℝ) (p : V) (k : Fin c_out) : ℝ :=
  (ballNbr M r p).sup' (ballNbr_nonempty M hr p) fun q ↦ Θ (f q) (M.pos q - M.pos p) k

/-- PointNet++ message passing is invariant under pure translations `x ↦ x + t`. -/
theorem pointNetPPMessage_translation {V : Type*} [Fintype V] {c_in c_out : ℕ}
    (t : Euc3) (M : SurfaceMesh3D V) {r : ℝ} (hr : 0 ≤ r)
    (Θ : (Fin c_in → ℝ) → Euc3 → (Fin c_out → ℝ)) (f : V → Fin c_in → ℝ) :
    pointNetPPMessage (se3ActMesh (mkSE3 1 t) M) hr Θ f = pointNetPPMessage M hr Θ f := by
  funext p k
  simp [pointNetPPMessage, ballNbr_se3 _ M r]

/-- PointNet++ message passing is not rotation-invariant in general because `Θ` depends directly
on ambient coordinate differences `v_{p → q} ∈ ℝ³`. -/
theorem pointNetPP_not_rotation_invariant :
    ∃ (M : SurfaceMesh3D (Fin 2)) (g : SE3) (r : ℝ) (hr : 0 ≤ r)
      (Θ : (Fin 1 → ℝ) → Euc3 → (Fin 1 → ℝ)) (f : Fin 2 → Fin 1 → ℝ) (p : Fin 2),
      pointNetPPMessage (se3ActMesh g M) hr Θ f p 0 ≠ pointNetPPMessage M hr Θ f p 0 := by
  let rotMat : Matrix (Fin 3) (Fin 3) ℝ := !![0, -1, 0; 1, 0, 0; 0, 0, 1]
  have hrot : rotMat ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
    rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [rotMat, Matrix.mul_apply, Fin.sum_univ_three]
    · rw [Matrix.det_fin_three]
      norm_num [rotMat]
  let g : SE3 := mkSE3 ⟨rotMat, hrot⟩ 0
  let M : SurfaceMesh3D (Fin 2) :=
    { pos := fun v ↦ if v = 0 then 0 else EuclideanSpace.single 0 1
      faces := ∅
      faces_card := fun t ht ↦ (Finset.notMem_empty t ht).elim
      normal := fun _ ↦ e3
      normal_unit := fun _ ↦ norm_e3 }
  let Θ : (Fin 1 → ℝ) → Euc3 → (Fin 1 → ℝ) := fun _ v _ ↦ v 0
  let f : Fin 2 → Fin 1 → ℝ := fun _ _ ↦ 0
  have hr : (0 : ℝ) ≤ 2 := by norm_num
  refine ⟨M, g, 2, hr, Θ, f, 0, ?_⟩
  have hnbr1 : (1 : Fin 2) ∈ ballNbr M 2 0 := by
    rw [mem_ballNbr_iff]
    simp [M, dist_zero_right, PiLp.norm_single]
  have h1 : pointNetPPMessage M hr Θ f 0 0 = 1 := by
    rw [pointNetPPMessage]
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun q _ ↦ ?_
      fin_cases q
      · simp [Θ]
      · simp [Θ, M]
    · calc
        (1 : ℝ) = Θ (f 1) (M.pos 1 - M.pos 0) 0 := by simp [Θ, M]
        _ ≤ _ := Finset.le_sup' (fun q ↦ Θ (f q) (M.pos q - M.pos 0) 0) hnbr1
  have h2 : pointNetPPMessage (se3ActMesh g M) hr Θ f 0 0 = 0 := by
    rw [pointNetPPMessage]
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun q _ ↦ ?_
      fin_cases q
      · simp [Θ]
      · have hsub : (se3ActMesh g M).pos 1 - (se3ActMesh g M).pos 0 =
            so3Act ⟨rotMat, hrot⟩ (EuclideanSpace.single 0 1) := by
          simp [se3ActMesh_pos, g, M]
        have hval : Θ (f 1) ((se3ActMesh g M).pos 1 - (se3ActMesh g M).pos 0) 0 = 0 := by
          simp only [Θ, hsub]
          change (so3Act ⟨rotMat, hrot⟩ (EuclideanSpace.single 0 1)).ofLp 0 = 0
          rw [so3Act_ofLp]
          simp [rotMat, Matrix.mulVec, dotProduct]
        exact hval.le
    · calc
        (0 : ℝ) = Θ (f 0) ((se3ActMesh g M).pos 0 - (se3ActMesh g M).pos 0) 0 := by simp [Θ]
        _ ≤ _ := Finset.le_sup'
          (fun q ↦ Θ (f q) ((se3ActMesh g M).pos q - (se3ActMesh g M).pos 0) 0)
          (self_mem_ballNbr (se3ActMesh g M) hr 0)
  rw [h2, h1]
  norm_num

/-- Gauge-equivariant (steerable) radial-angular GEM kernel `K(d, v)` satisfying the linear
steerability constraint `K(d, h v) = ρ₂(h) ∘ K(d, v) ∘ ρ₁(h)⁻¹`. -/
@[ext]
structure GEMKernel {W₁ W₂ : Type*} [AddCommGroup W₁] [Module ℝ W₁]
    [AddCommGroup W₂] [Module ℝ W₂]
    (ρ₁ : Representation ℝ SO2 W₁) (ρ₂ : Representation ℝ SO2 W₂) where
  /-- Underlying radial-angular linear kernel `K(‖x_q - x_p‖, logDir(p, q))`. -/
  eval : ℝ → Euc2 → (W₁ →ₗ[ℝ] W₂)
  /-- Linear gauge-equivariance constraint under local planar rotations `h ∈ SO(2)`. -/
  steerable : ∀ (d : ℝ) (v : Euc2) (h : SO2),
    eval d (so2Act h v) = (ρ₂ h).comp ((eval d v).comp (ρ₁ h⁻¹))

/-- Concrete anisotropic steerable GEM kernel `u ↦ ⟨v, u⟩ · v` on `Euc2 → Euc2`. -/
def gemKernelVectorOuterProd : GEMKernel so2StdRep so2StdRep where
  eval _ v :=
    { toFun := fun u ↦ inner ℝ v u • v
      map_add' := fun u₁ u₂ ↦ by rw [inner_add_right, add_smul]
      map_smul' := fun c u ↦ by rw [inner_smul_right, RingHom.id_apply, smul_smul] }
  steerable _ v h := by
    ext u
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_mk, AddHom.coe_mk,
      so2StdRep_apply]
    have h1 : inner ℝ (so2Act h v) u = inner ℝ v (so2Act h⁻¹ u) := by
      rw [← inner_so2Act h v (so2Act h⁻¹ u), so2Act_cancel_inv]
    rw [h1, so2Act_smul]

/-- Concrete anisotropic steerable GEM kernel mapping scalar features to `Euc2` vectors via
`s ↦ s • v`. -/
def gemKernelScalarToVec : GEMKernel (trivialScalarRep SO2) so2StdRep where
  eval _ v :=
    { toFun := fun s ↦ s • v
      map_add' := fun s₁ s₂ ↦ add_smul s₁ s₂ v
      map_smul' := fun c s ↦ smul_eq_mul c s ▸ mul_smul c s v }
  steerable _ v h := by
    refine LinearMap.ext fun x ↦ ?_
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_mk, AddHom.coe_mk,
      so2StdRep_apply, trivialScalarRep_apply, so2Act_smul]

/-- Evaluation of a GEM kernel `K` on edge `(p, q)` of mesh `M` in gauge `w`. -/
def gemKernelAt {V W₁ W₂ : Type*} [Fintype V] [AddCommGroup W₁] [Module ℝ W₁]
    [AddCommGroup W₂] [Module ℝ W₂] {ρ₁ : Representation ℝ SO2 W₁}
    {ρ₂ : Representation ℝ SO2 W₂} (M : SurfaceMesh3D V) (w : MeshGauge M)
    (K : GEMKernel ρ₁ ρ₂) (p q : V) : W₁ →ₗ[ℝ] W₂ :=
  K.eval (dist (M.pos q) (M.pos p)) (tangentialLogDir M w p q)

@[simp]
theorem gemKernelAt_gaugeAction {V W₁ W₂ : Type*} [Fintype V] [AddCommGroup W₁] [Module ℝ W₁]
    [AddCommGroup W₂] [Module ℝ W₂] {ρ₁ : Representation ℝ SO2 W₁}
    {ρ₂ : Representation ℝ SO2 W₂} (M : SurfaceMesh3D V) (w : MeshGauge M)
    (K : GEMKernel ρ₁ ρ₂) (h : V → SO2) (p q : V) :
    gemKernelAt M (gaugeAction h w) K p q =
      (ρ₂ (h p)).comp ((gemKernelAt M w K p q).comp (ρ₁ (h p)⁻¹)) := by
  rw [gemKernelAt, tangentialLogDir_gaugeAction M w, K.steerable, gemKernelAt]

@[simp]
theorem gemKernelAt_se3 {V W₁ W₂ : Type*} [Fintype V] [AddCommGroup W₁] [Module ℝ W₁]
    [AddCommGroup W₂] [Module ℝ W₂] {ρ₁ : Representation ℝ SO2 W₁}
    {ρ₂ : Representation ℝ SO2 W₂} (g : SE3) (M : SurfaceMesh3D V) (w : MeshGauge M)
    (K : GEMKernel ρ₁ ρ₂) (p q : V) :
    gemKernelAt (se3ActMesh g M) (rotateGauge g w) K p q = gemKernelAt M w K p q := by
  rw [gemKernelAt, se3ActMesh_pos, se3ActMesh_pos, dist_se3, tangentialLogDir_se3 g M w]
  exact (by rw [gemKernelAt] : _ = gemKernelAt M w K p q)

/-- Gauge-equivariant mesh (GEM) convolution message passing using intrinsic parallel
transport `pt` and steerable kernel `K`. -/
def gemConvMsg {V : Type*} [Fintype V] {P : SurfaceMesh3D V → Prop}
    (pt : MeshTransport V P) {M : SurfaceMesh3D V} (hM : P M) (w : MeshGauge M) (r : ℝ)
    {W₁ W₂ : Type*} [AddCommGroup W₁] [Module ℝ W₁] [AddCommGroup W₂] [Module ℝ W₂]
    {ρ₁ : Representation ℝ SO2 W₁} {ρ₂ : Representation ℝ SO2 W₂}
    (K : GEMKernel ρ₁ ρ₂) (f : V → W₁) (p : V) : W₂ :=
  convMsg M r (gemKernelAt M w K) (fun p q ↦ ρ₁ (pt.pt hM w p q)) f p

/-- GEM convolution is gauge-equivariant under arbitrary vertex-wise `SO(2)` gauge changes
`h : V → SO(2)`. -/
theorem gemConvMsg_gaugeAction {V : Type*} [Fintype V] {P : SurfaceMesh3D V → Prop}
    (pt : MeshTransport V P) {M : SurfaceMesh3D V} (hM : P M) (w : MeshGauge M) (r : ℝ)
    {W₁ W₂ : Type*} [AddCommGroup W₁] [Module ℝ W₁] [AddCommGroup W₂] [Module ℝ W₂]
    {ρ₁ : Representation ℝ SO2 W₁} {ρ₂ : Representation ℝ SO2 W₂}
    (K : GEMKernel ρ₁ ρ₂) (h : V → SO2) (f : V → W₁) :
    gemConvMsg pt hM (gaugeAction h w) r K (vertexRepAct ρ₁ h f) =
      vertexRepAct ρ₂ h (gemConvMsg pt hM w r K f) := by
  funext p
  simp only [gemConvMsg, convMsg_def, gemKernelAt_gaugeAction M w K h, LinearMap.comp_apply,
    vertexRepAct_apply, pt.pt_gaugeAction hM w h, map_mul, mul_apply_eq_comp, map_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  congr 1
  have hq : ρ₁ (h q)⁻¹ (ρ₁ (h q) (f q)) = f q := by
    rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self]
  rw [hq, ← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self]

/-- GEM convolution is `SE(3)`-invariant when the gauge transforms by `rotateGauge g w`. -/
theorem gemConvMsg_se3 {V : Type*} [Fintype V] {P : SurfaceMesh3D V → Prop}
    (pt : MeshTransport V P) {M : SurfaceMesh3D V} (hM : P M) (g : SE3)
    (w : MeshGauge M) (r : ℝ)
    {W₁ W₂ : Type*} [AddCommGroup W₁] [Module ℝ W₁] [AddCommGroup W₂] [Module ℝ W₂]
    {ρ₁ : Representation ℝ SO2 W₁} {ρ₂ : Representation ℝ SO2 W₂}
    (K : GEMKernel ρ₁ ρ₂) (f : V → W₁) :
    gemConvMsg pt (pt.P_se3 hM g) (rotateGauge g w) r K f = gemConvMsg pt hM w r K f := by
  funext p
  simp only [gemConvMsg, convMsg_def, ballNbr_se3 g M r, gemKernelAt_se3 g M w K,
    pt.pt_se3 hM g (pt.P_se3 hM g) w]

end

end Papers.arxiv_2212_05023
