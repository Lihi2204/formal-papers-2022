module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel J. Cole, Stuart J. Hall, Rachael
   Pirie, "Riemannian Geometry and Molecular Surfaces I: Spectrum of the Laplacian",
   arXiv:2201.04230 (v1), https://arxiv.org/abs/2201.04230. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.MinimalSurface.Weierstrass.GaussMap
public import PaperLib.Geometry.Riemannian.SphereLaplacian
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import TauCeti.Analysis.Calculus.Gradient
public import TauCeti.Geometry.Manifold.Riemannian.Conformal
public import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Total

import PaperLib.Analysis.Sobolev.SharpSobolev.SphereVolume
import PaperLib.Geometry.Riemannian.SphereMoments
import TauCeti.Geometry.Manifold.Instances.Sphere
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Conformal
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support

/-!
# Rayleigh--Ritz Approximation, Conformal Invariance, and Stiffness Matrix

Formalizes Rayleigh--Ritz spectral approximation, conformal invariance of the two-dimensional
Dirichlet integral, and exact evaluation of the spherical-harmonic stiffness matrix for
Cole--Hall--Pirie (`arXiv:2201.04230`).
-/

public section

open Bundle Manifold Matrix MeasureTheory Metric Module MvPolynomial Set
open TauCeti TauCeti.Manifold TauCeti.Probability
open scoped ContDiff Gradient InnerProductSpace Manifold

noncomputable section

namespace Papers.arxiv_2201_04230

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

/-! ### Riemannian Laplacian and Rayleigh--Ritz Approximation -/

section ManifoldWeakForm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [MeasurableSpace M] [BorelSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- Integration by parts for `-laplaceBeltrami` on a compact boundaryless Riemannian manifold. -/
theorem integral_neg_laplaceBeltrami_mul [I.Boundaryless] [T2Space M]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    {f g : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 2 f) (hg : ContMDiff I 𝓘(ℝ) 1 g) :
    ∫ x, (-laplaceBeltrami I f x) * g x ∂riemannianVolume I M =
      ∫ x, inner ℝ (mgradient I f x) (mgradient I g x) ∂riemannianVolume I M := by
  have hg' := integral_mul_laplaceBeltrami hg (HasCompactSupport.of_compactSpace g) hf
  rw [show (fun x ↦ (-laplaceBeltrami I f x) * g x) = fun x ↦ -(g x * laplaceBeltrami I f x)
      from funext fun _ ↦ by ring, integral_neg, hg', neg_neg]
  exact integral_congr_ae (.of_forall fun _ ↦ real_inner_comm _ _)

/-- Eigenvalue pairing identity against a test function on a compact Riemannian manifold. -/
theorem rayleighRitz_weak_eq_mul_neg_laplaceBeltrami
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    {f g : M → ℝ} {lam : ℝ} (heig : ∀ x, -laplaceBeltrami I f x = lam * f x) :
    lam * ∫ x, f x * g x ∂riemannianVolume I M =
      ∫ x, (-laplaceBeltrami I f x) * g x ∂riemannianVolume I M := by
  rw [← integral_const_mul]
  exact integral_congr_ae (.of_forall fun x ↦ by dsimp; rw [heig x, mul_assoc])

/-- Rayleigh--Ritz weak eigenvalue identity on a compact boundaryless Riemannian manifold. -/
theorem rayleighRitz_weak_eq [I.Boundaryless] [T2Space M]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    {f g : M → ℝ} {lam : ℝ} (hf : ContMDiff I 𝓘(ℝ) 2 f) (hg : ContMDiff I 𝓘(ℝ) 1 g)
    (heig : ∀ x, -laplaceBeltrami I f x = lam * f x) :
    lam * ∫ x, f x * g x ∂riemannianVolume I M =
      ∫ x, inner ℝ (mgradient I f x) (mgradient I g x) ∂riemannianVolume I M :=
  (rayleighRitz_weak_eq_mul_neg_laplaceBeltrami (I := I) heig).trans
    (integral_neg_laplaceBeltrami_mul (I := I) hf hg)

end ManifoldWeakForm

section MatrixReduction

variable {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Matrix of a bilinear form evaluated on a finite family of trial vectors. -/
def bilinMatrix (form : LinearMap.BilinForm ℝ V) (f : Fin n → V) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ form (f i) (f j)
/-- Unfolding lemma for `bilinMatrix`. -/
theorem bilinMatrix_def (form : LinearMap.BilinForm ℝ V) (f : Fin n → V) :
    bilinMatrix form f = Matrix.of fun i j ↦ form (f i) (f j) := (rfl)
/-- Entry formula for `bilinMatrix`. -/
@[simp, grind =] theorem bilinMatrix_apply (form : LinearMap.BilinForm ℝ V)
    (f : Fin n → V) (i j : Fin n) : bilinMatrix form f i j = form (f i) (f j) := (rfl)
/-- Symmetry of the bilinear form makes `bilinMatrix form f` a symmetric matrix. -/
theorem bilinMatrix_isSymm {form : LinearMap.BilinForm ℝ V} (hform : form.IsSymm)
    (f : Fin n → V) : (bilinMatrix form f).IsSymm := by ext i j; simp [hform.eq]
/-- Matrix-vector product `(bilinMatrix form f *ᵥ ε) j` for a symmetric bilinear form. -/
theorem bilinMatrix_mulVec_apply {form : LinearMap.BilinForm ℝ V} (hform : form.IsSymm)
    (f : Fin n → V) (ε : Fin n → ℝ) (j : Fin n) :
    (bilinMatrix form f *ᵥ ε) j = form (∑ i, ε i • f i) (f j) := by
  simp only [Matrix.mulVec, dotProduct, LinearMap.map_sum₂, LinearMap.map_smul₂, smul_eq_mul,
    bilinMatrix_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hform.eq, mul_comm]
/-- Quadratic evaluation `ε ⬝ᵥ bilinMatrix form f *ᵥ ε`. -/
theorem bilinMatrix_dotProduct_mulVec (form : LinearMap.BilinForm ℝ V)
    (f : Fin n → V) (ε : Fin n → ℝ) :
    ε ⬝ᵥ (bilinMatrix form f *ᵥ ε) = form (∑ i, ε i • f i) (∑ i, ε i • f i) := by
  simp only [dotProduct, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    smul_eq_mul, Finset.mul_sum, Matrix.mulVec, bilinMatrix_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
/-- Positive definiteness of `gramForm` on `span(f)` and independence yield `PosDef`. -/
theorem bilinMatrix_posDef {gramForm : LinearMap.BilinForm ℝ V} (hgram : gramForm.IsSymm)
    {f : Fin n → V} (hpos : ∀ v ∈ Submodule.span ℝ (Set.range f), v ≠ 0 → 0 < gramForm v v)
    (hli : LinearIndependent ℝ f) : (bilinMatrix gramForm f).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (bilinMatrix_isSymm hgram f)) fun x hx ↦ ?_
  rw [star_trivial, bilinMatrix_dotProduct_mulVec]
  exact hpos _ (Submodule.sum_mem _ fun _ _ ↦ Submodule.smul_mem _ _
    (Submodule.subset_span ⟨_, rfl⟩)) fun hv0 ↦
      hx (funext fun i ↦ Fintype.linearIndependent_iff.mp hli x hv0 i)
/-- Under positive definiteness on `span(f)` and independence, the Gram matrix is a unit. -/
theorem bilinMatrix_isUnit {gramForm : LinearMap.BilinForm ℝ V} (hgram : gramForm.IsSymm)
    {f : Fin n → V} (hpos : ∀ v ∈ Submodule.span ℝ (Set.range f), v ≠ 0 → 0 < gramForm v v)
    (hli : LinearIndependent ℝ f) : IsUnit (bilinMatrix gramForm f) :=
  (bilinMatrix_posDef hgram hpos hli).isUnit
/-- Weak Rayleigh--Ritz eigenvalue system is equivalent to `B *ᵥ ε = lam • (A *ᵥ ε)`. -/
theorem weakEigen_iff_mulVec {gramForm dirichletForm : LinearMap.BilinForm ℝ V}
    (hgram : gramForm.IsSymm) (hdir : dirichletForm.IsSymm)
    (f : Fin n → V) (ε : Fin n → ℝ) (lam : ℝ) :
    (∀ j, lam * gramForm (∑ i, ε i • f i) (f j) = dirichletForm (∑ i, ε i • f i) (f j)) ↔
      bilinMatrix dirichletForm f *ᵥ ε = lam • (bilinMatrix gramForm f *ᵥ ε) := by
  refine ⟨fun h ↦ funext fun j ↦ ?_, fun h j ↦ ?_⟩
  · rw [bilinMatrix_mulVec_apply hdir, Pi.smul_apply, smul_eq_mul, bilinMatrix_mulVec_apply hgram]
    exact (h j).symm
  · have hj := congrFun h j
    rw [bilinMatrix_mulVec_apply hdir, Pi.smul_apply, smul_eq_mul,
      bilinMatrix_mulVec_apply hgram] at hj
    exact hj.symm
/-- When `A = bilinMatrix gramForm f` is a unit, the weak system is `(A⁻¹ * B) *ᵥ ε = lam • ε`. -/
theorem weakEigen_iff_inv_mul_mulVec {gramForm dirichletForm : LinearMap.BilinForm ℝ V}
    (hgram : gramForm.IsSymm) (hdir : dirichletForm.IsSymm)
    (f : Fin n → V) (hA : IsUnit (bilinMatrix gramForm f)) (ε : Fin n → ℝ) (lam : ℝ) :
    (∀ j, lam * gramForm (∑ i, ε i • f i) (f j) = dirichletForm (∑ i, ε i • f i) (f j)) ↔
      ((bilinMatrix gramForm f)⁻¹ * bilinMatrix dirichletForm f) *ᵥ ε = lam • ε := by
  rw [weakEigen_iff_mulVec hgram hdir]
  set A := bilinMatrix gramForm f; set B := bilinMatrix dirichletForm f
  have hAdet := A.isUnit_iff_isUnit_det.mp hA
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← Matrix.mulVec_mulVec, h, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul A hAdet, Matrix.one_mulVec]
  · have hmul := congrArg (A *ᵥ ·) h
    rwa [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv A hAdet,
      Matrix.one_mul, Matrix.mulVec_smul] at hmul
/-- Rayleigh--Ritz matrix eigenvalue equivalence under positive definiteness and independence. -/
theorem weakEigen_iff_inv_mul_mulVec_of_posDef
    {gramForm dirichletForm : LinearMap.BilinForm ℝ V}
    (hgram : gramForm.IsSymm) (hdir : dirichletForm.IsSymm) {f : Fin n → V}
    (hpos : ∀ v ∈ Submodule.span ℝ (Set.range f), v ≠ 0 → 0 < gramForm v v)
    (hli : LinearIndependent ℝ f) (ε : Fin n → ℝ) (lam : ℝ) :
    (∀ j, lam * gramForm (∑ i, ε i • f i) (f j) = dirichletForm (∑ i, ε i • f i) (f j)) ↔
      ((bilinMatrix gramForm f)⁻¹ * bilinMatrix dirichletForm f) *ᵥ ε = lam • ε :=
  weakEigen_iff_inv_mul_mulVec hgram hdir f (bilinMatrix_isUnit hgram hpos hli) ε lam

end MatrixReduction

section ManifoldRayleighRitz

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H]

section Helpers
variable {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
private lemma mgrad_add (u v : ContMDiffMap I 𝓘(ℝ) M ℝ 2) (x : M) :
    mgradient I (⇑(u + v)) x = mgradient I u x + mgradient I v x := congrFun
  (mgradient_add (u.contMDiff.mdifferentiable (by norm_num))
    (v.contMDiff.mdifferentiable (by norm_num))) x
private lemma mgrad_smul (c : ℝ) (v : ContMDiffMap I 𝓘(ℝ) M ℝ 2) (x : M) :
    mgradient I (⇑(c • v)) x = c • mgradient I v x := by
  rw [ContMDiffMap.coe_smul, mgradient_smul, Pi.smul_apply]
variable [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
private lemma int_mul (u v : ContMDiffMap I 𝓘(ℝ) M ℝ 2) :
    Integrable (fun x ↦ u x * v x) (riemannianVolume I M) :=
  (u.contMDiff.continuous.mul v.contMDiff.continuous).integrable_of_hasCompactSupport
    (.of_compactSpace _)
private lemma int_grad (u v : ContMDiffMap I 𝓘(ℝ) M ℝ 2) :
    Integrable (fun x ↦ inner ℝ (mgradient I u x) (mgradient I v x)) (riemannianVolume I M) :=
  (continuous_inner_mgradient (u.contMDiff.of_le (by norm_num))
    (v.contMDiff.of_le (by norm_num))).integrable_of_hasCompactSupport (.of_compactSpace _)
end Helpers

/-- `L²` Gram bilinear form on `C^2` functions on a compact Riemannian manifold. -/
def riemannianGramForm (I : ModelWithCorners ℝ E H) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [MeasurableSpace M] [BorelSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] :
    LinearMap.BilinForm ℝ (ContMDiffMap I 𝓘(ℝ) M ℝ 2) :=
  LinearMap.mk₂ ℝ (fun u v ↦ ∫ x, u x * v x ∂riemannianVolume I M)
    (fun u₁ u₂ v ↦ by simpa [add_mul] using integral_add (int_mul u₁ v) (int_mul u₂ v))
    (fun c u v ↦ by simpa [smul_eq_mul, mul_assoc] using integral_const_mul c _)
    (fun u v w ↦ by simpa [mul_add] using integral_add (int_mul u v) (int_mul u w))
    (fun c u v ↦ by simpa [smul_eq_mul, mul_left_comm (u _)] using integral_const_mul c _)

/-- Dirichlet energy bilinear form `∫ ⟪∇u, ∇v⟫ dV` on `C^2` functions on a compact manifold. -/
def riemannianDirichletForm (I : ModelWithCorners ℝ E H) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [MeasurableSpace M] [BorelSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] :
    LinearMap.BilinForm ℝ (ContMDiffMap I 𝓘(ℝ) M ℝ 2) :=
  LinearMap.mk₂ ℝ
    (fun u v ↦ ∫ x, inner ℝ (mgradient I u x) (mgradient I v x) ∂riemannianVolume I M)
    (fun u₁ u₂ v ↦ by
      rw [← integral_add (int_grad u₁ v) (int_grad u₂ v)]
      exact integral_congr_ae (.of_forall fun x ↦ by dsimp only; rw [mgrad_add, inner_add_left]))
    (fun c u v ↦ by
      rw [smul_eq_mul, ← integral_const_mul]
      exact integral_congr_ae (.of_forall fun x ↦ by
        dsimp only; rw [mgrad_smul, real_inner_smul_left]))
    (fun u v w ↦ by
      rw [← integral_add (int_grad u v) (int_grad u w)]
      exact integral_congr_ae (.of_forall fun x ↦ by dsimp only; rw [mgrad_add, inner_add_right]))
    (fun c u v ↦ by
      rw [smul_eq_mul, ← integral_const_mul]
      exact integral_congr_ae (.of_forall fun x ↦ by
        dsimp only; rw [mgrad_smul, real_inner_smul_right]))

section
variable {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] [BorelSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- Unfolding lemma for `riemannianGramForm`. -/
theorem riemannianGramForm_def :
    (fun u v : ContMDiffMap I 𝓘(ℝ) M ℝ 2 ↦ riemannianGramForm I M u v) =
      fun u v ↦ ∫ x, u x * v x ∂riemannianVolume I M := (rfl)
/-- Evaluation formula for `riemannianGramForm`. -/
@[simp, grind =] theorem riemannianGramForm_apply (u v : ContMDiffMap I 𝓘(ℝ) M ℝ 2) :
    riemannianGramForm I M u v = ∫ x, u x * v x ∂riemannianVolume I M := (rfl)
/-- Symmetry of `riemannianGramForm`. -/
theorem riemannianGramForm_isSymm : (riemannianGramForm I M).IsSymm :=
  ⟨fun _ _ ↦ integral_congr_ae (.of_forall fun _ ↦ mul_comm _ _)⟩
/-- Strict positivity of `riemannianGramForm u u` for any nonzero `u` on a compact manifold. -/
theorem riemannianGramForm_pos {u : ContMDiffMap I 𝓘(ℝ) M ℝ 2} (hu : u ≠ 0) :
    0 < riemannianGramForm I M u u := by
  obtain ⟨x₀, hx₀⟩ : ∃ x, u x * u x ≠ 0 := by
    by_contra h0; push Not at h0; exact hu (by ext x; exact mul_self_eq_zero.mp (h0 x))
  exact (integral_pos_iff_support_of_nonneg_ae (.of_forall fun _ ↦ mul_self_nonneg _)
    (int_mul u u)).mpr ((u.contMDiff.continuous.mul
      u.contMDiff.continuous).isOpen_support.measure_pos (riemannianVolume I M) ⟨x₀, hx₀⟩)
/-- Unfolding lemma for `riemannianDirichletForm`. -/
theorem riemannianDirichletForm_def :
    (fun u v : ContMDiffMap I 𝓘(ℝ) M ℝ 2 ↦ riemannianDirichletForm I M u v) =
      fun u v : ContMDiffMap I 𝓘(ℝ) M ℝ 2 ↦
        ∫ x, inner ℝ (mgradient I u x) (mgradient I v x) ∂riemannianVolume I M := (rfl)
/-- Evaluation formula for `riemannianDirichletForm`. -/
@[simp, grind =] theorem riemannianDirichletForm_apply (u v : ContMDiffMap I 𝓘(ℝ) M ℝ 2) :
    riemannianDirichletForm I M u v =
      ∫ x, inner ℝ (mgradient I u x) (mgradient I v x) ∂riemannianVolume I M := (rfl)
/-- Symmetry of `riemannianDirichletForm`. -/
theorem riemannianDirichletForm_isSymm : (riemannianDirichletForm I M).IsSymm :=
  ⟨fun _ _ ↦ integral_congr_ae (.of_forall fun _ ↦ real_inner_comm _ _)⟩
/-- End-to-end Rayleigh--Ritz matrix eigenvalue conclusion on a compact boundaryless manifold. -/
theorem rayleighRitz_manifold_eigen_mulVec [I.Boundaryless] [T2Space M]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    {n : ℕ} (f : Fin n → ContMDiffMap I 𝓘(ℝ) M ℝ 2) (hli : LinearIndependent ℝ f)
    (ε : Fin n → ℝ) (lam : ℝ)
    (heig : ∀ x, -laplaceBeltrami I (⇑(∑ i, ε i • f i)) x = lam * (∑ i, ε i • f i) x) :
    ((bilinMatrix (riemannianGramForm I M) f)⁻¹ *
      bilinMatrix (riemannianDirichletForm I M) f) *ᵥ ε = lam • ε := by
  refine (weakEigen_iff_inv_mul_mulVec_of_posDef riemannianGramForm_isSymm
    riemannianDirichletForm_isSymm (fun v _ hv ↦ riemannianGramForm_pos hv) hli ε lam).mp
    fun j ↦ ?_
  rw [riemannianGramForm_apply, riemannianDirichletForm_apply]
  exact rayleighRitz_weak_eq (∑ i, ε i • f i).contMDiff ((f j).contMDiff.of_le (by norm_num)) heig

end
end ManifoldRayleighRitz

/-! ### Conformal Invariance of the Two-Dimensional Dirichlet Integral -/

section ConformalInvariance

/-- Conformal invariance of the Dirichlet integral in dimension two on smooth Riemannian
2-manifolds under positive conformal rescaling `g ↦ φ · g`. -/
theorem integral_inner_mgradient_rescale_dim_two
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E = 2)
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {n : ℕ∞ω}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [LindelofSpace M]
    (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x))
    {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) n φ) (hφ_pos : ∀ x, 0 < φ x) (u w : M → ℝ) :
    ∫ x : TauCeti.WithMetric (g.rescale φ hφ hφ_pos),
        inner ℝ (mgradient I (u ∘ TauCeti.WithMetric.ofWithMetric) x)
          (mgradient I (w ∘ TauCeti.WithMetric.ofWithMetric) x)
        ∂riemannianVolume I (TauCeti.WithMetric (g.rescale φ hφ hφ_pos)) =
      ∫ x : TauCeti.WithMetric g,
        inner ℝ (mgradient I (u ∘ TauCeti.WithMetric.ofWithMetric) x)
          (mgradient I (w ∘ TauCeti.WithMetric.ofWithMetric) x)
        ∂riemannianVolume I (TauCeti.WithMetric g) := by
  let ψ : M → ℝ := fun y ↦ inner ℝ (mgradient I (u ∘ TauCeti.WithMetric.ofWithMetric)
      (TauCeti.WithMetric.toWithMetric (g.rescale φ hφ hφ_pos) y))
    (mgradient I (w ∘ TauCeti.WithMetric.ofWithMetric)
      (TauCeti.WithMetric.toWithMetric (g.rescale φ hφ hφ_pos) y))
  change (∫ x : TauCeti.WithMetric (g.rescale φ hφ hφ_pos), ψ x.ofWithMetric
      ∂riemannianVolume I (TauCeti.WithMetric (g.rescale φ hφ hφ_pos))) = _
  rw [TauCeti.WithMetric.integral_riemannianVolume_rescale (hf := hφ) (hf_pos := hφ_pos) ψ]
  refine integral_congr_ae (.of_forall fun x ↦ ?_); dsimp only [ψ]
  rw [TauCeti.WithMetric.inner_mgradient_rescale (g := g) (hf := hφ) (hf_pos := hφ_pos), hdim,
    show ((2 : ℕ) : ℝ) / 2 = 1 by norm_num, Real.rpow_one, smul_eq_mul,
    mul_inv_cancel_left₀ (hφ_pos x.ofWithMetric).ne',
    TauCeti.WithMetric.toWithMetric_ofWithMetric]

section PlanarConformal

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- Conformal planar metric bilinear form `ρ(p) ⟪v, w⟫` on `ℝ²`. -/
def conformalPlanarForm (ρ : ℝ² → ℝ) (p : ℝ²) : LinearMap.BilinForm ℝ ℝ² :=
  LinearMap.mk₂ ℝ (fun v w ↦ ρ p * inner ℝ v w)
    (fun _ _ _ ↦ by rw [inner_add_left, mul_add])
    (fun _ _ _ ↦ by rw [real_inner_smul_left, smul_eq_mul]; ring)
    (fun _ _ _ ↦ by rw [inner_add_right, mul_add])
    (fun _ _ _ ↦ by rw [real_inner_smul_right, smul_eq_mul]; ring)
/-- Unfolding lemma for `conformalPlanarForm`. -/
theorem conformalPlanarForm_def (ρ : ℝ² → ℝ) (p : ℝ²) :
    (fun v w : ℝ² ↦ conformalPlanarForm ρ p v w) = fun v w ↦ ρ p * inner ℝ v w := (rfl)
/-- Evaluation formula for `conformalPlanarForm`. -/
@[simp, grind =] theorem conformalPlanarForm_apply (ρ : ℝ² → ℝ) (p v w : ℝ²) :
    conformalPlanarForm ρ p v w = ρ p * inner ℝ v w := (rfl)
/-- Symmetry of `conformalPlanarForm`. -/
theorem conformalPlanarForm_isSymm (ρ : ℝ² → ℝ) (p : ℝ²) : (conformalPlanarForm ρ p).IsSymm :=
  ⟨fun _ _ ↦ by simp only [conformalPlanarForm_apply, real_inner_comm]⟩
/-- Positive definiteness of `conformalPlanarForm` when `0 < ρ p`. -/
theorem conformalPlanarForm_posDef {ρ : ℝ² → ℝ} {p : ℝ²} (hρ : 0 < ρ p) {v : ℝ²} (hv : v ≠ 0) :
    0 < conformalPlanarForm ρ p v v := by
  rw [conformalPlanarForm_apply, real_inner_self_eq_norm_sq]
  exact mul_pos hρ (pow_pos (norm_pos_iff.mpr hv) 2)
/-- Coordinate Gram matrix `ρ(p) I₂` of a planar conformal metric `ρ(p) (dx² + dy²)`. -/
def conformalPlanarGram (ρ : ℝ² → ℝ) (p : ℝ²) : Matrix (Fin 2) (Fin 2) ℝ := ρ p • 1
/-- Unfolding lemma for `conformalPlanarGram`. -/
theorem conformalPlanarGram_def (ρ : ℝ² → ℝ) (p : ℝ²) :
    conformalPlanarGram ρ p = ρ p • (1 : Matrix (Fin 2) (Fin 2) ℝ) := (rfl)
/-- Entry formula for `conformalPlanarGram`. -/
@[simp, grind =] theorem conformalPlanarGram_apply (ρ : ℝ² → ℝ) (p : ℝ²) (i j : Fin 2) :
    conformalPlanarGram ρ p i j = if i = j then ρ p else 0 := by
  change (ρ p • (1 : Matrix (Fin 2) (Fin 2) ℝ)) i j = _; by_cases hij : i = j <;> simp [hij]
/-- Determinant of `conformalPlanarGram ρ p` equals `ρ(p)²`. -/
theorem conformalPlanarGram_det (ρ : ℝ² → ℝ) (p : ℝ²) :
    (conformalPlanarGram ρ p).det = ρ p ^ 2 := by
  rw [conformalPlanarGram_def, Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one]
/-- Positive definiteness of `conformalPlanarGram ρ p` when `0 < ρ p`. -/
theorem conformalPlanarGram_posDef {ρ : ℝ² → ℝ} {p : ℝ²} (hρ : 0 < ρ p) :
    (conformalPlanarGram ρ p).PosDef := by
  rw [conformalPlanarGram_def]; exact (Matrix.PosDef.one (n := Fin 2) (R := ℝ)).smul hρ
/-- 2D Riemannian volume factor `√(det g)` for the planar conformal metric `ρ(p) (dx² + dy²)`. -/
def conformalPlanarVolumeFactor (ρ : ℝ² → ℝ) (p : ℝ²) : ℝ :=
  Real.sqrt ((conformalPlanarGram ρ p).det)
/-- Unfolding lemma for `conformalPlanarVolumeFactor`. -/
theorem conformalPlanarVolumeFactor_def (ρ : ℝ² → ℝ) (p : ℝ²) :
    conformalPlanarVolumeFactor ρ p = Real.sqrt ((conformalPlanarGram ρ p).det) := (rfl)
/-- For `0 ≤ ρ p`, `conformalPlanarVolumeFactor ρ p = ρ p`. -/
@[simp] theorem conformalPlanarVolumeFactor_of_nonneg {ρ : ℝ² → ℝ} {p : ℝ²} (hρ : 0 ≤ ρ p) :
    conformalPlanarVolumeFactor ρ p = ρ p := by
  rw [conformalPlanarVolumeFactor_def, conformalPlanarGram_det, Real.sqrt_sq hρ]
/-- Pointwise inverse-metric gradient inner product `(ρ p)⁻¹ * ⟪∇u p, ∇v p⟫`. -/
def conformalPlanarGradInner (ρ : ℝ² → ℝ) (u v : ℝ² → ℝ) (p : ℝ²) : ℝ :=
  (ρ p)⁻¹ * inner ℝ (∇ u p) (∇ v p)
/-- Unfolding lemma for `conformalPlanarGradInner`. -/
theorem conformalPlanarGradInner_def (ρ : ℝ² → ℝ) (u v : ℝ² → ℝ) (p : ℝ²) :
    conformalPlanarGradInner ρ u v p = (ρ p)⁻¹ * inner ℝ (∇ u p) (∇ v p) := (rfl)
/-- Evaluation formula for `conformalPlanarGradInner`. -/
@[simp, grind =] theorem conformalPlanarGradInner_apply (ρ : ℝ² → ℝ) (u v : ℝ² → ℝ) (p : ℝ²) :
    conformalPlanarGradInner ρ u v p = (ρ p)⁻¹ * inner ℝ (∇ u p) (∇ v p) := (rfl)
/-- `conformalPlanarGradInner` equals the conformal pairing of `(ρ p)⁻¹ • ∇u p` and
`(ρ p)⁻¹ • ∇v p`. -/
theorem conformalPlanarGradInner_eq_form {ρ : ℝ² → ℝ} {p : ℝ²} (hρ : 0 < ρ p) (u v : ℝ² → ℝ) :
    conformalPlanarForm ρ p ((ρ p)⁻¹ • ∇ u p) ((ρ p)⁻¹ • ∇ v p) =
      conformalPlanarGradInner ρ u v p := by
  rw [conformalPlanarForm_apply, conformalPlanarGradInner_apply, real_inner_smul_left,
    real_inner_smul_right, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hρ.ne', one_mul]
/-- Pointwise 2D conformal cancellation: `g(∇_g u, ∇_g v) √(det g) = ⟪∇u, ∇v⟫`. -/
theorem conformalPlanarGradInner_mul_volumeFactor {ρ : ℝ² → ℝ} {p : ℝ²} (hρ : 0 < ρ p)
    (u v : ℝ² → ℝ) :
    conformalPlanarGradInner ρ u v p * conformalPlanarVolumeFactor ρ p =
      inner ℝ (∇ u p) (∇ v p) := by
  rw [conformalPlanarGradInner_apply, conformalPlanarVolumeFactor_of_nonneg hρ.le, mul_assoc,
    mul_comm (inner ℝ (∇ u p) (∇ v p)), ← mul_assoc, inv_mul_cancel₀ hρ.ne', one_mul]
/-- Integral 2D conformal invariance on `ℝ²` for any positive conformal density `ρ`. -/
theorem integral_conformalPlanarGradInner_mul_volumeFactor {ρ : ℝ² → ℝ} (hρ : ∀ p, 0 < ρ p)
    (u v : ℝ² → ℝ) :
    ∫ p : ℝ², conformalPlanarGradInner ρ u v p * conformalPlanarVolumeFactor ρ p =
      ∫ p : ℝ², inner ℝ (∇ u p) (∇ v p) :=
  integral_congr_ae (.of_forall fun p ↦ conformalPlanarGradInner_mul_volumeFactor (hρ p) u v)

end PlanarConformal
end ConformalInvariance

/-! ### Spherical Harmonics `X, Y, Z` and `f₀..f₈` -/

section SphericalHarmonics

/-- First stereographic coordinate function `X(z) = 2 Re(z) / (1 + |z|²)`. -/
def coordX (z : ℂ) : ℝ := 2 * z.re / (1 + ‖z‖ ^ 2)
/-- Unfolding lemma for `coordX`. -/
theorem coordX_def (z : ℂ) : coordX z = 2 * z.re / (1 + ‖z‖ ^ 2) := (rfl)
/-- Evaluation formula for `coordX`. -/
@[simp, grind =] theorem coordX_apply (z : ℂ) : coordX z = 2 * z.re / (1 + ‖z‖ ^ 2) := (rfl)
/-- Second stereographic coordinate function `Y(z) = 2 Im(z) / (1 + |z|²)`. -/
def coordY (z : ℂ) : ℝ := 2 * z.im / (1 + ‖z‖ ^ 2)
/-- Unfolding lemma for `coordY`. -/
theorem coordY_def (z : ℂ) : coordY z = 2 * z.im / (1 + ‖z‖ ^ 2) := (rfl)
/-- Evaluation formula for `coordY`. -/
@[simp, grind =] theorem coordY_apply (z : ℂ) : coordY z = 2 * z.im / (1 + ‖z‖ ^ 2) := (rfl)
/-- Third stereographic coordinate function `Z(z) = (1 - |z|²) / (1 + |z|²)`. -/
def coordZ (z : ℂ) : ℝ := (1 - ‖z‖ ^ 2) / (1 + ‖z‖ ^ 2)
/-- Unfolding lemma for `coordZ`. -/
theorem coordZ_def (z : ℂ) : coordZ z = (1 - ‖z‖ ^ 2) / (1 + ‖z‖ ^ 2) := (rfl)
/-- Evaluation formula for `coordZ`. -/
@[simp, grind =] theorem coordZ_apply (z : ℂ) : coordZ z = (1 - ‖z‖ ^ 2) / (1 + ‖z‖ ^ 2) := (rfl)

/-- Stereographic coordinates lie on the unit sphere: `X(z)² + Y(z)² + Z(z)² = 1`. -/
theorem coordX_sq_add_coordY_sq_add_coordZ_sq (z : ℂ) :
    coordX z ^ 2 + coordY z ^ 2 + coordZ z ^ 2 = 1 := by
  have hden : 1 + ‖z‖ ^ 2 ≠ 0 := by positivity
  have hnorm : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  simp only [coordX_apply, coordY_apply, coordZ_apply]; field_simp; rw [hnorm]; ring

/-- Inverse stereographic map `Φ₁(z) = (X(z), Y(z), Z(z)) ∈ S² ⊂ ℝ³`. -/
def stereoInvS2 (z : ℂ) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨WithLp.toLp 2 ![coordX z, coordY z, coordZ z], by
    have h : ∀ t : ℝ, ‖t‖ ^ 2 = t ^ 2 := fun t ↦ by rw [Real.norm_eq_abs, sq_abs]
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three, h, h, h]
    change Real.sqrt (coordX z ^ 2 + coordY z ^ 2 + coordZ z ^ 2) = 1
    rw [coordX_sq_add_coordY_sq_add_coordZ_sq]; norm_num⟩
/-- Unfolding lemma for `stereoInvS2`. -/
theorem stereoInvS2_def (z : ℂ) : (stereoInvS2 z : EuclideanSpace ℝ (Fin 3)) =
    WithLp.toLp 2 ![coordX z, coordY z, coordZ z] := (rfl)
/-- Zeroth coordinate of `stereoInvS2`. -/
@[simp, grind =] theorem coe_stereoInvS2_zero (z : ℂ) :
    (stereoInvS2 z : EuclideanSpace ℝ (Fin 3)) 0 = coordX z := (rfl)
/-- First coordinate of `stereoInvS2`. -/
@[simp, grind =] theorem coe_stereoInvS2_one (z : ℂ) :
    (stereoInvS2 z : EuclideanSpace ℝ (Fin 3)) 1 = coordY z := (rfl)
/-- Second coordinate of `stereoInvS2`. -/
@[simp, grind =] theorem coe_stereoInvS2_two (z : ℂ) :
    (stereoInvS2 z : EuclideanSpace ℝ (Fin 3)) 2 = coordZ z := (rfl)
/-- `stereoInvS2` matches `WeierstrassMinimalSurface.weierstrassNormal` up to sign of `x₂`. -/
theorem stereoInvS2_coords_eq_weierstrassNormal (z : ℂ) :
    coordX z = WeierstrassMinimalSurface.weierstrassNormal z 0 ∧
      coordY z = WeierstrassMinimalSurface.weierstrassNormal z 1 ∧
      coordZ z = -WeierstrassMinimalSurface.weierstrassNormal z 2 :=
  ⟨rfl, rfl, by rw [coordZ_apply, WeierstrassMinimalSurface.weierstrassNormal_apply_two]; ring⟩

/-- The first nine spherical harmonic trial functions `ℂ → ℝ`. -/
def harmonicTestFun (i : Fin 9) (z : ℂ) : ℝ :=
  ![fun _ ↦ 1, coordX, coordY, coordZ, fun w ↦ coordX w ^ 2 - coordY w ^ 2,
    fun w ↦ coordX w * coordY w, fun w ↦ coordX w * coordZ w, fun w ↦ coordY w * coordZ w,
    fun w ↦ 3 * coordZ w ^ 2 - 1] i z
/-- Unfolding lemma for `harmonicTestFun`. -/
theorem harmonicTestFun_def (i : Fin 9) (z : ℂ) :
    harmonicTestFun i z = ![fun _ ↦ 1, coordX, coordY, coordZ,
      fun w ↦ coordX w ^ 2 - coordY w ^ 2, fun w ↦ coordX w * coordY w,
      fun w ↦ coordX w * coordZ w, fun w ↦ coordY w * coordZ w,
      fun w ↦ 3 * coordZ w ^ 2 - 1] i z := (rfl)
/-- Constant spherical harmonic trial function. -/
@[simp, grind =] theorem harmonicTestFun_zero (z : ℂ) : harmonicTestFun 0 z = 1 := (rfl)
/-- Linear `X` spherical harmonic trial function. -/
@[simp, grind =] theorem harmonicTestFun_one (z : ℂ) : harmonicTestFun 1 z = coordX z := (rfl)
/-- Linear `Y` spherical harmonic trial function. -/
@[simp, grind =] theorem harmonicTestFun_two (z : ℂ) : harmonicTestFun 2 z = coordY z := (rfl)
/-- Linear `Z` spherical harmonic trial function. -/
@[simp, grind =] theorem harmonicTestFun_three (z : ℂ) : harmonicTestFun 3 z = coordZ z := (rfl)
/-- Quadratic `X² - Y²` spherical harmonic trial function. -/
@[simp, grind =] theorem harmonicTestFun_four (z : ℂ) :
    harmonicTestFun 4 z = coordX z ^ 2 - coordY z ^ 2 := (rfl)
/-- Quadratic `XY` spherical harmonic trial function. -/
@[simp, grind =] theorem harmonicTestFun_five (z : ℂ) :
    harmonicTestFun 5 z = coordX z * coordY z := (rfl)
/-- Quadratic `XZ` spherical harmonic trial function. -/
@[simp, grind =] theorem harmonicTestFun_six (z : ℂ) :
    harmonicTestFun 6 z = coordX z * coordZ z := (rfl)
/-- Quadratic `YZ` spherical harmonic trial function. -/
@[simp, grind =] theorem harmonicTestFun_seven (z : ℂ) :
    harmonicTestFun 7 z = coordY z * coordZ z := (rfl)
/-- Quadratic `3Z² - 1` spherical harmonic trial function. -/
@[simp, grind =] theorem harmonicTestFun_eight (z : ℂ) :
    harmonicTestFun 8 z = 3 * coordZ z ^ 2 - 1 := (rfl)

/-- Homogeneous harmonic polynomials in `ℝ[X₀, X₁, X₂]` lifting the trial functions to `S²`. -/
def harmonicPoly3 (i : Fin 9) : MvPolynomial (Fin 3) ℝ :=
  ![1, MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2,
    MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 ^ 2, MvPolynomial.X 0 * MvPolynomial.X 1,
    MvPolynomial.X 0 * MvPolynomial.X 2, MvPolynomial.X 1 * MvPolynomial.X 2,
    2 * MvPolynomial.X 2 ^ 2 - MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 ^ 2] i
/-- Unfolding lemma for `harmonicPoly3`. -/
theorem harmonicPoly3_def (i : Fin 9) :
    harmonicPoly3 i = ![1, MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2,
      MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 ^ 2, MvPolynomial.X 0 * MvPolynomial.X 1,
      MvPolynomial.X 0 * MvPolynomial.X 2, MvPolynomial.X 1 * MvPolynomial.X 2,
      2 * MvPolynomial.X 2 ^ 2 - MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 ^ 2] i := (rfl)
/-- Constant harmonic polynomial lift. -/
@[simp, grind =] theorem harmonicPoly3_zero : harmonicPoly3 0 = 1 := (rfl)
/-- First coordinate harmonic polynomial lift. -/
@[simp, grind =] theorem harmonicPoly3_one : harmonicPoly3 1 = MvPolynomial.X 0 := (rfl)
/-- Second coordinate harmonic polynomial lift. -/
@[simp, grind =] theorem harmonicPoly3_two : harmonicPoly3 2 = MvPolynomial.X 1 := (rfl)
/-- Third coordinate harmonic polynomial lift. -/
@[simp, grind =] theorem harmonicPoly3_three : harmonicPoly3 3 = MvPolynomial.X 2 := (rfl)
/-- Quadratic difference harmonic polynomial lift. -/
@[simp, grind =] theorem harmonicPoly3_four :
    harmonicPoly3 4 = MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 ^ 2 := (rfl)
/-- Mixed `X₀ X₁` harmonic polynomial lift. -/
@[simp, grind =] theorem harmonicPoly3_five :
    harmonicPoly3 5 = MvPolynomial.X 0 * MvPolynomial.X 1 := (rfl)
/-- Mixed `X₀ X₂` harmonic polynomial lift. -/
@[simp, grind =] theorem harmonicPoly3_six :
    harmonicPoly3 6 = MvPolynomial.X 0 * MvPolynomial.X 2 := (rfl)
/-- Mixed `X₁ X₂` harmonic polynomial lift. -/
@[simp, grind =] theorem harmonicPoly3_seven :
    harmonicPoly3 7 = MvPolynomial.X 1 * MvPolynomial.X 2 := (rfl)
/-- Zonal quadratic harmonic polynomial lift. -/
@[simp, grind =] theorem harmonicPoly3_eight : harmonicPoly3 8 =
    2 * MvPolynomial.X 2 ^ 2 - MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 ^ 2 := (rfl)

/-- Polynomial degrees `![0, 1, 1, 1, 2, 2, 2, 2, 2]` of the first nine spherical harmonics. -/
def harmonicDeg : Fin 9 → ℕ := ![0, 1, 1, 1, 2, 2, 2, 2, 2]
/-- Unfolding lemma for `harmonicDeg`. -/
theorem harmonicDeg_def : harmonicDeg = ![0, 1, 1, 1, 2, 2, 2, 2, 2] := (rfl)
/-- Spherical Laplace--Beltrami eigenvalues `![0, 2, 2, 2, 6, 6, 6, 6, 6]`. -/
def harmonicEig : Fin 9 → ℝ := ![0, 2, 2, 2, 6, 6, 6, 6, 6]
/-- Unfolding lemma for `harmonicEig`. -/
theorem harmonicEig_def : harmonicEig = ![0, 2, 2, 2, 6, 6, 6, 6, 6] := (rfl)

private lemma fin9_cases_eq (i : Fin 9) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 := by
  fin_cases i <;> simp
private lemma sub_sq_mem_harmonicSubmodule_fin3 {a b : Fin 3} :
    (MvPolynomial.X a ^ 2 - MvPolynomial.X b ^ 2 : MvPolynomial (Fin 3) ℝ) ∈
      harmonicSubmodule (Fin 3) ℝ 2 := by
  refine mem_harmonicSubmodule_iff.mpr
    ⟨((isHomogeneous_X ℝ a).pow 2).sub ((isHomogeneous_X ℝ b).pow 2), ?_⟩
  have hsq (c : Fin 3) : laplacian (MvPolynomial.X c ^ 2 : MvPolynomial (Fin 3) ℝ) = 2 := by
    rw [laplacian_apply, Fin.sum_univ_three]; fin_cases c <;> simp [sq, pderiv_X] <;> ring
  rw [map_sub, hsq a, hsq b, sub_self]
private lemma mul_X_mem_harmonicSubmodule_fin3 {a b : Fin 3} (hab : a ≠ b) :
    (MvPolynomial.X a * MvPolynomial.X b : MvPolynomial (Fin 3) ℝ) ∈
      harmonicSubmodule (Fin 3) ℝ 2 := by
  refine mem_harmonicSubmodule_iff.mpr
    ⟨(by simpa using (isHomogeneous_X ℝ a).mul (isHomogeneous_X ℝ b)), ?_⟩
  rw [laplacian_mul, laplacian_X, laplacian_X, mul_zero, zero_mul, zero_add, add_zero,
    Fin.sum_univ_three]; fin_cases a <;> fin_cases b <;> simp_all [pderiv_X]

/-- Every `harmonicPoly3 i` lies in
`MvPolynomial.harmonicSubmodule (Fin 3) ℝ (harmonicDeg i)`. -/
theorem harmonicPoly3_mem_harmonicSubmodule (i : Fin 9) :
    harmonicPoly3 i ∈ harmonicSubmodule (Fin 3) ℝ (harmonicDeg i) := by
  rcases fin9_cases_eq i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | exact mem_harmonicSubmodule_iff.mpr
        ⟨isHomogeneous_one _ _, by simpa using laplacian_C (σ := Fin 3) (1 : ℝ)⟩
    | exact mem_harmonicSubmodule_iff.mpr ⟨isHomogeneous_X ℝ _, laplacian_X _⟩
    | exact sub_sq_mem_harmonicSubmodule_fin3 | exact mul_X_mem_harmonicSubmodule_fin3 (by decide)
    | (have h8 : harmonicPoly3 8 = (MvPolynomial.X 2 ^ 2 - MvPolynomial.X 0 ^ 2) +
          (MvPolynomial.X 2 ^ 2 - MvPolynomial.X 1 ^ 2) := by
          simp only [harmonicPoly3_eight]; ring
       rw [h8]
       exact Submodule.add_mem _ sub_sq_mem_harmonicSubmodule_fin3
         sub_sq_mem_harmonicSubmodule_fin3)

/-- Each `sphereEval (harmonicPoly3 i)` is an eigenfunction of `laplaceBeltrami (𝓡 2)` on `S²`. -/
theorem laplaceBeltrami_sphereEval_harmonicPoly3 (i : Fin 9)
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    laplaceBeltrami (𝓡 2)
        (sphereEval (harmonicPoly3 i) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ) p =
      -(harmonicEig i) * sphereEval (harmonicPoly3 i) p := by
  rw [laplaceBeltrami_sphereEval_of_mem_harmonicSubmodule (n := 2)
    (harmonicPoly3_mem_harmonicSubmodule i) p,
    show ((harmonicDeg i : ℝ) * ((harmonicDeg i : ℝ) + (2 : ℕ) - 1)) = harmonicEig i from by
      rcases fin9_cases_eq i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        norm_num [harmonicDeg_def, harmonicEig_def]]

/-- Function-level eigenvalue identity for `sphereEval (harmonicPoly3 i)`. -/
theorem laplaceBeltrami_sphereEval_harmonicPoly3_fun (i : Fin 9) :
    laplaceBeltrami (𝓡 2)
        (sphereEval (harmonicPoly3 i) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ) =
      -(harmonicEig i) •
        (sphereEval (harmonicPoly3 i) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ) :=
  funext fun p ↦ laplaceBeltrami_sphereEval_harmonicPoly3 i p

/-- Every stereographic test function agrees with `sphereEval (harmonicPoly3 i) ∘ stereoInvS2`. -/
theorem harmonicTestFun_eq_sphereEval (i : Fin 9) (z : ℂ) :
    harmonicTestFun i z = sphereEval (harmonicPoly3 i) (stereoInvS2 z) := by
  have h1 := coordX_sq_add_coordY_sq_add_coordZ_sq z
  simp only [coordX_apply, coordY_apply, coordZ_apply] at h1
  rcases fin9_cases_eq i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [sphereEval_apply]; linarith

/-- Smoothness (`C^∞` over `ℝ`) of every stereographic test function `harmonicTestFun i`. -/
theorem contDiff_harmonicTestFun (i : Fin 9) : ContDiff ℝ ∞ (harmonicTestFun i) := by
  have hsq : ContDiff ℝ ∞ (fun z : ℂ ↦ ‖z‖ ^ 2) := by
    rw [show (fun z : ℂ ↦ ‖z‖ ^ 2) = fun z ↦ Complex.reCLM z ^ 2 + Complex.imCLM z ^ 2 from
      funext fun z ↦ by simp [Complex.sq_norm, Complex.normSq_apply]; ring]
    exact (Complex.reCLM.contDiff.pow 2).add (Complex.imCLM.contDiff.pow 2)
  have hden : ContDiff ℝ ∞ (fun z : ℂ ↦ 1 + ‖z‖ ^ 2) := contDiff_const.add hsq
  have hne : ∀ z : ℂ, 1 + ‖z‖ ^ 2 ≠ 0 := fun z ↦ by positivity
  have hX : ContDiff ℝ ∞ coordX := (contDiff_const.mul Complex.reCLM.contDiff).div hden hne
  have hY : ContDiff ℝ ∞ coordY := (contDiff_const.mul Complex.imCLM.contDiff).div hden hne
  have hZ : ContDiff ℝ ∞ coordZ := (contDiff_const.sub hsq).div hden hne
  rcases fin9_cases_eq i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | exact contDiff_const | exact hX | exact hY | exact hZ
    | exact (hX.pow 2).sub (hY.pow 2) | exact hX.mul hY | exact hX.mul hZ | exact hY.mul hZ
    | exact (contDiff_const.mul (hZ.pow 2)).sub contDiff_const

end SphericalHarmonics

/-! ### Stiffness Matrix Evaluation and Planar-to-Sphere Bridge -/

section StiffnessMatrix

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- `(i, j)`-entry of the spherical stiffness matrix `∫_{S²} ⟪∇fᵢ, ∇fⱼ⟫ dV_{S²}`. -/
def stiffnessEntry (i j : Fin 9) : ℝ :=
  ∫ x : Metric.sphere (0 : ℝ³) 1, inner ℝ
    (mgradient (𝓡 2) (sphereEval (harmonicPoly3 i) : Metric.sphere (0 : ℝ³) 1 → ℝ) x)
    (mgradient (𝓡 2) (sphereEval (harmonicPoly3 j) : Metric.sphere (0 : ℝ³) 1 → ℝ) x)
    ∂riemannianVolume (𝓡 2) (Metric.sphere (0 : ℝ³) 1)
/-- Unfolding lemma for `stiffnessEntry`. -/
theorem stiffnessEntry_def (i j : Fin 9) : stiffnessEntry i j =
    ∫ x : Metric.sphere (0 : ℝ³) 1, inner ℝ
      (mgradient (𝓡 2) (sphereEval (harmonicPoly3 i) : Metric.sphere (0 : ℝ³) 1 → ℝ) x)
      (mgradient (𝓡 2) (sphereEval (harmonicPoly3 j) : Metric.sphere (0 : ℝ³) 1 → ℝ) x)
      ∂riemannianVolume (𝓡 2) (Metric.sphere (0 : ℝ³) 1) := (rfl)
/-- Spherical Rayleigh--Ritz stiffness matrix of the first nine spherical harmonics on `S²`. -/
def stiffnessMatrix : Matrix (Fin 9) (Fin 9) ℝ := Matrix.of stiffnessEntry
/-- Unfolding lemma for `stiffnessMatrix`. -/
theorem stiffnessMatrix_def : stiffnessMatrix = Matrix.of stiffnessEntry := (rfl)
/-- Entry formula for `stiffnessMatrix`. -/
@[simp, grind =]
theorem stiffnessMatrix_apply (i j : Fin 9) : stiffnessMatrix i j = stiffnessEntry i j := (rfl)

/-- Total Riemannian area of the unit 2-sphere `S² ⊂ ℝ³` equals `4 π`. -/
theorem riemannianTotalVolume_sphere_two :
    riemannianTotalVolume (𝓡 2) (Metric.sphere (0 : ℝ³) 1) = 4 * Real.pi := by
  have hsqpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  rw [TauCeti.riemannianTotalVolume_sphere (by norm_num : 0 < 2),
    TauCeti.roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma,
    show (((2 : ℕ) + 1 : ℝ) / 2) = 1 + 1 / 2 by norm_num, Real.rpow_add Real.pi_pos,
    Real.rpow_one, ← Real.sqrt_eq_rpow, show (1 + 1 / 2 : ℝ) = 1 / 2 + 1 by norm_num,
    Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]; field_simp; ring

private lemma stiffnessEntry_symm (i j : Fin 9) : stiffnessEntry i j = stiffnessEntry j i :=
  integral_congr_ae (.of_forall fun _ ↦ real_inner_comm _ _)
private lemma stiffnessEntry_eq_eig_mul_uniform (i j : Fin 9) : stiffnessEntry i j =
    (4 * Real.pi) * harmonicEig j * ∫ x : Metric.sphere (0 : ℝ³) 1,
      sphereEval (harmonicPoly3 i) x * sphereEval (harmonicPoly3 j) x
      ∂uniformSphereMeasure ℝ³ := by
  rw [stiffnessEntry_symm i j, stiffnessEntry_def,
    ← integral_neg_laplaceBeltrami_mul (I := 𝓡 2)
      ((contMDiff_sphereEval (harmonicPoly3 j)).of_le (by simp))
      ((contMDiff_sphereEval (harmonicPoly3 i)).of_le (by simp)),
    integral_riemannianVolume_sphere_eq_mul_uniformSphereMeasure,
    riemannianTotalVolume_sphere_two, smul_eq_mul]
  have hlap (x : Metric.sphere (0 : ℝ³) 1) :
      (-laplaceBeltrami (𝓡 2) (sphereEval (harmonicPoly3 j) : Metric.sphere (0 : ℝ³) 1 → ℝ) x)
        * sphereEval (harmonicPoly3 i) x =
      harmonicEig j * (sphereEval (harmonicPoly3 i) x * sphereEval (harmonicPoly3 j) x) := by
    rw [laplaceBeltrami_sphereEval_harmonicPoly3]; ring
  rw [integral_congr_ae (.of_forall hlap), integral_const_mul]; ring
private lemma integral_coordReflection_odd_eq_zero (k : Fin 3) {φ : Metric.sphere (0 : ℝ³) 1 → ℝ}
    (hodd : ∀ x, φ (coordReflectionSphereIsometry (d := 2) k x) = -φ x) :
    ∫ x : Metric.sphere (0 : ℝ³) 1, φ x ∂uniformSphereMeasure ℝ³ = 0 := by
  have heq := (isometry_reflection_coord_sphere (d := 2) k).2.2.1.integral_comp
    (coordReflectionSphereIsometry (d := 2) k).toDiffeomorph.toHomeomorph.measurableEmbedding φ
  simp_rw [hodd, integral_neg] at heq; linarith
private lemma continuous_coord_sphere (k : Fin 3) :
    Continuous (fun x : Metric.sphere (0 : ℝ³) 1 ↦ (x : ℝ³) k) :=
  (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) k).comp continuous_subtype_val
private lemma sphereInt {φ : Metric.sphere (0 : ℝ³) 1 → ℝ} (hφ : Continuous φ) :
    Integrable φ (uniformSphereMeasure ℝ³) :=
  hφ.integrable_of_hasCompactSupport (.of_compactSpace _)
private lemma integral_sphere_X_sq (a : Fin 3) : ∫ x : Metric.sphere (0 : ℝ³) 1,
    sphereEval (MvPolynomial.X a) x * sphereEval (MvPolynomial.X a) x
    ∂uniformSphereMeasure ℝ³ = 1 / 3 := by
  simp_rw [sphereEval_apply, eval_X, ← sq]
  rw [integral_coord_sq_uniformSphereMeasure (d := 2)]; norm_num
private lemma integral_sphere_X_mul_X_sq {a b : Fin 3} (hab : a ≠ b) :
    ∫ x : Metric.sphere (0 : ℝ³) 1, sphereEval (MvPolynomial.X a * MvPolynomial.X b) x *
      sphereEval (MvPolynomial.X a * MvPolynomial.X b) x ∂uniformSphereMeasure ℝ³ = 1 / 15 := by
  have h (x : Metric.sphere (0 : ℝ³) 1) : sphereEval (MvPolynomial.X a * MvPolynomial.X b) x *
      sphereEval (MvPolynomial.X a * MvPolynomial.X b) x = (x : ℝ³) a ^ 2 * (x : ℝ³) b ^ 2 := by
    simp [sphereEval_apply]; ring
  simp_rw [h, integral_coord_sq_mul_coord_sq_uniformSphereMeasure (d := 2) hab]; norm_num
private lemma integral_sphereEval_poly4_poly8 : ∫ x : Metric.sphere (0 : ℝ³) 1,
    sphereEval (harmonicPoly3 4) x * sphereEval (harmonicPoly3 8) x
    ∂uniformSphereMeasure ℝ³ = 0 := by
  have hc := continuous_coord_sphere
  rw [show (fun x : Metric.sphere (0 : ℝ³) 1 ↦ sphereEval (harmonicPoly3 4) x *
        sphereEval (harmonicPoly3 8) x) = fun x : Metric.sphere (0 : ℝ³) 1 ↦
      2 * ((x : ℝ³) 0 ^ 2 * (x : ℝ³) 2 ^ 2) - (x : ℝ³) 0 ^ 4 -
        2 * ((x : ℝ³) 1 ^ 2 * (x : ℝ³) 2 ^ 2) + (x : ℝ³) 1 ^ 4 from
      funext fun _ ↦ by simp [sphereEval_apply]; ring,
    integral_add (sphereInt (by fun_prop)) (sphereInt (by fun_prop)),
    integral_sub (sphereInt (by fun_prop)) (sphereInt (by fun_prop)),
    integral_sub (sphereInt (by fun_prop)) (sphereInt (by fun_prop)),
    integral_const_mul, integral_const_mul,
    integral_coord_sq_mul_coord_sq_uniformSphereMeasure (d := 2) (by decide : (0 : Fin 3) ≠ 2),
    integral_coord_pow_four_uniformSphereMeasure (d := 2) 0,
    integral_coord_sq_mul_coord_sq_uniformSphereMeasure (d := 2) (by decide : (1 : Fin 3) ≠ 2),
    integral_coord_pow_four_uniformSphereMeasure (d := 2) 1]; norm_num
private lemma integral_uniform_sphereEval_off_diag {i j : Fin 9} (hlt : i < j) :
    ∫ x : Metric.sphere (0 : ℝ³) 1, sphereEval (harmonicPoly3 i) x *
      sphereEval (harmonicPoly3 j) x ∂uniformSphereMeasure ℝ³ = 0 := by
  by_cases hdeg : harmonicDeg i = harmonicDeg j
  · rcases fin9_cases_eq i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases fin9_cases_eq j with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
        | exact absurd hlt (by decide) | exact absurd hdeg (by decide)
        | (refine integral_coordReflection_odd_eq_zero 0 fun _ ↦ ?_;
            simp [sphereEval_apply, coe_coordReflectionSphereIsometry_apply]; done)
        | (refine integral_coordReflection_odd_eq_zero 1 fun _ ↦ ?_;
            simp [sphereEval_apply, coe_coordReflectionSphereIsometry_apply]; done)
        | exact integral_sphereEval_poly4_poly8
  · exact integral_sphereEval_mul_uniformSphereMeasure_eq_zero_of_ne
      (harmonicPoly3_mem_harmonicSubmodule i) (harmonicPoly3_mem_harmonicSubmodule j) hdeg
private lemma stiffnessEntry_off_diag {i j : Fin 9} (hij : i ≠ j) : stiffnessEntry i j = 0 := by
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · rw [stiffnessEntry_eq_eig_mul_uniform i j, integral_uniform_sphereEval_off_diag hlt, mul_zero]
  · exact absurd rfl hij
  · rw [stiffnessEntry_symm i j, stiffnessEntry_eq_eig_mul_uniform j i,
      integral_uniform_sphereEval_off_diag hgt, mul_zero]
private lemma stiffnessEntry_diag_val (i : Fin 9) : stiffnessEntry i i =
    (![0, 8 * Real.pi / 3, 8 * Real.pi / 3, 8 * Real.pi / 3, 32 * Real.pi / 5, 8 * Real.pi / 5,
      8 * Real.pi / 5, 8 * Real.pi / 5, 96 * Real.pi / 5] : Fin 9 → ℝ) i := by
  rw [stiffnessEntry_eq_eig_mul_uniform i i]; have hc := continuous_coord_sphere
  rcases fin9_cases_eq i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [harmonicEig_def]
  · rw [harmonicPoly3_one, integral_sphere_X_sq 0]; simp [harmonicEig_def]; ring
  · rw [harmonicPoly3_two, integral_sphere_X_sq 1]; simp [harmonicEig_def]; ring
  · rw [harmonicPoly3_three, integral_sphere_X_sq 2]; simp [harmonicEig_def]; ring
  · rw [show (fun x : Metric.sphere (0 : ℝ³) 1 ↦ sphereEval (harmonicPoly3 4) x *
          sphereEval (harmonicPoly3 4) x) = fun x : Metric.sphere (0 : ℝ³) 1 ↦ (x : ℝ³) 0 ^ 4 -
          2 * ((x : ℝ³) 0 ^ 2 * (x : ℝ³) 1 ^ 2) + (x : ℝ³) 1 ^ 4 from
        funext fun _ ↦ by simp [sphereEval_apply]; ring,
      integral_add (sphereInt (by fun_prop)) (sphereInt (by fun_prop)),
      integral_sub (sphereInt (by fun_prop)) (sphereInt (by fun_prop)), integral_const_mul,
      integral_coord_pow_four_uniformSphereMeasure (d := 2) 0,
      integral_coord_sq_mul_coord_sq_uniformSphereMeasure (d := 2) (by decide : (0 : Fin 3) ≠ 1),
      integral_coord_pow_four_uniformSphereMeasure (d := 2) 1]; simp [harmonicEig_def]; ring
  · rw [harmonicPoly3_five, integral_sphere_X_mul_X_sq (by decide)]; simp [harmonicEig_def]; ring
  · rw [harmonicPoly3_six, integral_sphere_X_mul_X_sq (by decide)]; simp [harmonicEig_def]; ring
  · rw [harmonicPoly3_seven, integral_sphere_X_mul_X_sq (by decide)]; simp [harmonicEig_def]; ring
  · have h8_pt (x : Metric.sphere (0 : ℝ³) 1) :
        sphereEval (harmonicPoly3 8) x = 3 * (x : ℝ³) 2 ^ 2 - 1 := by
      have h1 : (x : ℝ³) 0 ^ 2 + (x : ℝ³) 1 ^ 2 + (x : ℝ³) 2 ^ 2 = 1 := by
        have hn : inner ℝ (x : ℝ³) (x : ℝ³) = 1 := by
          rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere x, one_pow]
        rw [PiLp.inner_apply, Fin.sum_univ_three] at hn; simpa [sq] using hn
      rw [harmonicPoly3_eight, sphereEval_apply]; simp [map_sub, map_mul, map_pow]; linarith
    rw [show (fun x : Metric.sphere (0 : ℝ³) 1 ↦ sphereEval (harmonicPoly3 8) x *
          sphereEval (harmonicPoly3 8) x) = fun x : Metric.sphere (0 : ℝ³) 1 ↦
          9 * (x : ℝ³) 2 ^ 4 - 6 * (x : ℝ³) 2 ^ 2 + 1 from funext fun x ↦ by rw [h8_pt x]; ring,
      integral_add (sphereInt (by fun_prop)) (sphereInt continuous_const),
      integral_sub (sphereInt (by fun_prop)) (sphereInt (by fun_prop)),
      integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul,
      integral_coord_pow_four_uniformSphereMeasure (d := 2) 2,
      integral_coord_sq_uniformSphereMeasure (d := 2) 2]; simp [harmonicEig_def]; ring

/-- Diagonal evaluation of the spherical stiffness matrix of the first nine spherical
harmonics. -/
theorem stiffnessMatrix_eq_diagonal :
    stiffnessMatrix = Matrix.diagonal ![0, 8 * Real.pi / 3, 8 * Real.pi / 3, 8 * Real.pi / 3,
      32 * Real.pi / 5, 8 * Real.pi / 5, 8 * Real.pi / 5, 8 * Real.pi / 5,
      96 * Real.pi / 5] := by
  ext i j; rw [stiffnessMatrix_apply, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij; simp [stiffnessEntry_diag_val]
  · simp [hij, stiffnessEntry_off_diag hij]

/-- Standard linear isometry equivalence `EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ`. -/
def eucl2ToComplex : ℝ² ≃ₗᵢ[ℝ] ℂ where
  toFun p := ⟨p 0, p 1⟩
  invFun z := WithLp.toLp 2 ![z.re, z.im]
  map_add' _ _ := by apply Complex.ext <;> simp
  map_smul' _ _ := by apply Complex.ext <;> simp
  left_inv p := by ext i; fin_cases i <;> rfl
  right_inv z := by apply Complex.ext <;> rfl
  norm_map' p := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Complex.norm_def, Complex.normSq_apply]
    simp [sq]
/-- Unfolding lemma for `eucl2ToComplex`. -/
theorem eucl2ToComplex_def : (eucl2ToComplex : ℝ² → ℂ) = fun p ↦ ⟨p 0, p 1⟩ := (rfl)
/-- Forward coordinate formula for `eucl2ToComplex`. -/
@[simp, grind =] theorem eucl2ToComplex_apply (p : ℝ²) : eucl2ToComplex p = ⟨p 0, p 1⟩ := (rfl)
/-- Inverse coordinate formula for `eucl2ToComplex`. -/
@[simp, grind =] theorem eucl2ToComplex_symm_apply (z : ℂ) :
    eucl2ToComplex.symm z = WithLp.toLp 2 ![z.re, z.im] := (rfl)

private def southPoleS2 : Metric.sphere (0 : ℝ³) 1 :=
  ⟨-EuclideanSpace.single (2 : Fin 3) (1 : ℝ), by
    rw [mem_sphere_zero_iff_norm, norm_neg, EuclideanSpace.norm_eq, Fin.sum_univ_three]; simp⟩
private lemma mem_orthogonal_southPole_iff (x : ℝ³) :
    x ∈ (ℝ ∙ (southPoleS2 : ℝ³))ᗮ ↔ x 2 = 0 := by
  rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
  simp [southPoleS2, inner_neg_right, EuclideanSpace.inner_single_right]
private def eucl2EquivOrthSouthPole : ℝ² ≃ₗᵢ[ℝ] (ℝ ∙ (southPoleS2 : ℝ³))ᗮ where
  toFun p := ⟨WithLp.toLp 2 ![p 0, p 1, 0], (mem_orthogonal_southPole_iff _).mpr (by simp)⟩
  invFun x := WithLp.toLp 2 ![(x : ℝ³) 0, (x : ℝ³) 1]
  map_add' _ _ := by apply Subtype.ext; ext k; fin_cases k <;> simp
  map_smul' _ _ := by apply Subtype.ext; ext k; fin_cases k <;> simp
  left_inv p := by ext i; fin_cases i <;> rfl
  right_inv x := by
    apply Subtype.ext; ext k; fin_cases k <;> simp [(mem_orthogonal_southPole_iff _).mp x.2]
  norm_map' p := by
    change ‖WithLp.toLp 2 ![p 0, p 1, 0]‖ = ‖p‖
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_three, Fin.sum_univ_two]
    simp
private lemma southPoleS2_ne_zero : (southPoleS2 : ℝ³) ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [norm_eq_of_mem_sphere southPoleS2]; exact one_ne_zero)
private def southPoleStereoRot : ℝ² ≃ₗᵢ[ℝ] ℝ² := eucl2EquivOrthSouthPole.trans
  (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) 2 southPoleS2_ne_zero).repr
private lemma equatorialStereoInv_southPoleStereoRot (p : ℝ²) :
    equatorialStereoInv southPoleS2 (southPoleStereoRot p) = stereoInvS2 (eucl2ToComplex p) := by
  apply Subtype.ext
  have hcoe := congrFun (TauCeti.coe_comp_stereographic'_symm southPoleS2)
    ((2 : ℝ) • southPoleStereoRot p)
  dsimp only [Function.comp_apply] at hcoe
  rw [TauCeti.equatorialStereoInv_apply, hcoe, map_smul]
  dsimp only [southPoleStereoRot, LinearIsometryEquiv.trans_apply]
  rw [LinearIsometryEquiv.symm_apply_apply, Submodule.coe_smul, stereoInvFunAux_apply,
    stereoInvS2_def]
  have hnorm_2p :
      ‖(2 : ℝ) • (eucl2EquivOrthSouthPole p : ℝ³)‖ ^ 2 = 4 * (p 0 ^ 2 + p 1 ^ 2) := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), mul_pow,
      show ‖(eucl2EquivOrthSouthPole p : ℝ³)‖ = ‖p‖ from eucl2EquivOrthSouthPole.norm_map p,
      EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sq_sqrt (by positivity)]
    simp only [Real.norm_eq_abs, sq_abs]; ring
  have hnc : ‖({ re := p 0, im := p 1 } : ℂ)‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hden : 4 * (p 0 ^ 2 + p 1 ^ 2) + 4 ≠ 0 := by positivity
  have hden1 : 1 + (p 0 ^ 2 + p 1 ^ 2) ≠ 0 := by positivity
  rw [hnorm_2p,
    show (eucl2EquivOrthSouthPole p : ℝ³) = WithLp.toLp 2 ![p 0, p 1, 0] from rfl]
  have hsp0 : (southPoleS2 : ℝ³) 0 = 0 := by simp [southPoleS2]
  have hsp1 : (southPoleS2 : ℝ³) 1 = 0 := by simp [southPoleS2]
  have hsp2 : (southPoleS2 : ℝ³) 2 = -1 := by simp [southPoleS2]
  ext k; fin_cases k
  · suffices h : (4 * (p 0 ^ 2 + p 1 ^ 2) + 4)⁻¹ * (4 * (2 * p 0)) =
        2 * p 0 / (1 + (p 0 ^ 2 + p 1 ^ 2)) by
      simpa [hsp0, eucl2ToComplex_apply, coordX_apply, hnc] using h
    field_simp; ring
  · suffices h : (4 * (p 0 ^ 2 + p 1 ^ 2) + 4)⁻¹ * (4 * (2 * p 1)) =
        2 * p 1 / (1 + (p 0 ^ 2 + p 1 ^ 2)) by
      simpa [hsp1, eucl2ToComplex_apply, coordY_apply, hnc] using h
    field_simp; ring
  · suffices h : (4 * (p 0 ^ 2 + p 1 ^ 2) + 4)⁻¹ * ((4 * (p 0 ^ 2 + p 1 ^ 2) - 4) * (-1)) =
        (1 - (p 0 ^ 2 + p 1 ^ 2)) / (1 + (p 0 ^ 2 + p 1 ^ 2)) by
      simpa [hsp2, eucl2ToComplex_apply, coordZ_apply, hnc] using h
    field_simp; ring
private lemma integral_inner_gradient_comp_linearIsometryEquiv {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F] [MeasureSpace F] [BorelSpace F] (L : ℝ² ≃ₗᵢ[ℝ] F)
    (hmp : MeasurePreserving L) (f g : F → ℝ) :
    ∫ p : ℝ², inner ℝ (∇ (f ∘ L) p) (∇ (g ∘ L) p) = ∫ y : F, inner ℝ (∇ f y) (∇ g y) := by
  have hgrad (p : ℝ²) :
      inner ℝ (∇ (f ∘ L) p) (∇ (g ∘ L) p) = inner ℝ (∇ f (L p)) (∇ g (L p)) := by
    rw [TauCeti.gradient_comp_linearIsometryEquiv_right L,
      TauCeti.gradient_comp_linearIsometryEquiv_right L, L.symm.inner_map_map]
  simp_rw [hgrad]
  exact hmp.integral_comp L.toHomeomorph.measurableEmbedding fun y : F ↦ inner ℝ (∇ f y) (∇ g y)

/-- Equality between the Euclidean planar Dirichlet inner product over `ℝ²` of the stereographic
trial functions and the spherical `stiffnessEntry i j`. -/
theorem euclDirichletIntegral_harmonicTestFun_eq_stiffnessEntry (i j : Fin 9) :
    ∫ p : ℝ², inner ℝ (∇ (harmonicTestFun i ∘ eucl2ToComplex) p)
        (∇ (harmonicTestFun j ∘ eucl2ToComplex) p) = stiffnessEntry i j := by
  have hmd (k : Fin 9) :=
    (contMDiff_sphereEval (n := 2) (harmonicPoly3 k)).mdifferentiable (by simp)
  have hsphere : stiffnessEntry i j =
      ∫ y : ℝ², inner ℝ (∇ (sphereEval (harmonicPoly3 i) ∘ equatorialStereoInv southPoleS2) y)
        (∇ (sphereEval (harmonicPoly3 j) ∘ equatorialStereoInv southPoleS2) y) := by
    rw [stiffnessEntry_def,
      TauCeti.integral_comp_equatorialStereoInv (by norm_num : 0 < 2) southPoleS2]
    refine integral_congr_ae (.of_forall fun y ↦ ?_); dsimp only
    rw [TauCeti.inner_mgradient_equatorialStereoInv southPoleS2 (hmd i _) (hmd j _), ← mul_assoc,
      _root_.zpow_neg, zpow_ofNat, mul_inv_cancel₀ (pow_ne_zero 2 (by positivity)), one_mul]
  have hcomp (k : Fin 9) : harmonicTestFun k ∘ eucl2ToComplex =
      (sphereEval (harmonicPoly3 k) ∘ equatorialStereoInv southPoleS2) ∘ southPoleStereoRot :=
    funext fun p ↦ by
      dsimp; rw [equatorialStereoInv_southPoleStereoRot, harmonicTestFun_eq_sphereEval]
  rw [hsphere, hcomp i, hcomp j]
  exact integral_inner_gradient_comp_linearIsometryEquiv southPoleStereoRot
    southPoleStereoRot.measurePreserving _ _

/-- Equality between the planar Dirichlet inner product over `ℂ` of `harmonicTestFun` and the
spherical `stiffnessEntry i j`. -/
theorem planarDirichletIntegral_harmonicTestFun_eq_stiffnessEntry (i j : Fin 9) :
    ∫ z : ℂ, inner ℝ (∇ (harmonicTestFun i) z) (∇ (harmonicTestFun j) z) =
      stiffnessEntry i j := by
  rw [← euclDirichletIntegral_harmonicTestFun_eq_stiffnessEntry i j]
  exact (integral_inner_gradient_comp_linearIsometryEquiv eucl2ToComplex
    eucl2ToComplex.measurePreserving _ _).symm

/-- Equality between the conformal planar Dirichlet integral for any positive conformal density
`ρ : ℝ² → ℝ` and `stiffnessEntry i j`. -/
theorem conformalPlanarDirichletIntegral_harmonicTestFun_eq_stiffnessEntry
    {ρ : ℝ² → ℝ} (hρ : ∀ p, 0 < ρ p) (i j : Fin 9) :
    ∫ p : ℝ², conformalPlanarGradInner ρ (harmonicTestFun i ∘ eucl2ToComplex)
        (harmonicTestFun j ∘ eucl2ToComplex) p * conformalPlanarVolumeFactor ρ p =
      stiffnessEntry i j := by
  rw [integral_conformalPlanarGradInner_mul_volumeFactor hρ,
    euclDirichletIntegral_harmonicTestFun_eq_stiffnessEntry]

/-- Conformal planar stiffness matrix evaluation for any positive planar conformal metric
`g = ρ (dx² + dy²)`. -/
theorem proposition_stiffnessMatrix {ρ : ℝ² → ℝ} (hρ : ∀ p, 0 < ρ p) :
    Matrix.of (fun i j : Fin 9 ↦
        ∫ p : ℝ², conformalPlanarGradInner ρ (harmonicTestFun i ∘ eucl2ToComplex)
            (harmonicTestFun j ∘ eucl2ToComplex) p * conformalPlanarVolumeFactor ρ p) =
      Matrix.diagonal ![0, 8 * Real.pi / 3, 8 * Real.pi / 3, 8 * Real.pi / 3,
        32 * Real.pi / 5, 8 * Real.pi / 5, 8 * Real.pi / 5, 8 * Real.pi / 5,
        96 * Real.pi / 5] := by
  rw [← stiffnessMatrix_eq_diagonal, stiffnessMatrix_def]
  ext i j; exact conformalPlanarDirichletIntegral_harmonicTestFun_eq_stiffnessEntry hρ i j

/-- Conformal invariance of the spherical stiffness matrix under smooth positive rescaling. -/
theorem stiffnessMatrix_rescale_sphere_eq {n : ℕ∞ω}
    (g : ContMDiffRiemannianMetric (𝓡 2) n ℝ² (fun x : Metric.sphere (0 : ℝ³) 1 ↦
      TangentSpace (𝓡 2) x))
    {φ : Metric.sphere (0 : ℝ³) 1 → ℝ} (hφ : ContMDiff (𝓡 2) 𝓘(ℝ) n φ)
    (hφ_pos : ∀ x, 0 < φ x) :
    Matrix.of (fun i j : Fin 9 ↦
        ∫ x : TauCeti.WithMetric (g.rescale φ hφ hφ_pos), inner ℝ
          (mgradient (𝓡 2) (sphereEval (harmonicPoly3 i) ∘ TauCeti.WithMetric.ofWithMetric) x)
          (mgradient (𝓡 2) (sphereEval (harmonicPoly3 j) ∘ TauCeti.WithMetric.ofWithMetric) x)
          ∂riemannianVolume (𝓡 2) (TauCeti.WithMetric (g.rescale φ hφ hφ_pos))) =
      Matrix.of (fun i j : Fin 9 ↦ ∫ x : TauCeti.WithMetric g, inner ℝ
          (mgradient (𝓡 2) (sphereEval (harmonicPoly3 i) ∘ TauCeti.WithMetric.ofWithMetric) x)
          (mgradient (𝓡 2) (sphereEval (harmonicPoly3 j) ∘ TauCeti.WithMetric.ofWithMetric) x)
          ∂riemannianVolume (𝓡 2) (TauCeti.WithMetric g)) := by
  ext i j; simp only [Matrix.of_apply]
  exact integral_inner_mgradient_rescale_dim_two (finrank_euclideanSpace_fin) g hφ hφ_pos _ _

end StiffnessMatrix

end Papers.arxiv_2201_04230
end
