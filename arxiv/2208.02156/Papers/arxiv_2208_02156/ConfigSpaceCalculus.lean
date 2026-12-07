module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Ariel Caticha, "Entropic Dynamics and Quantum \"Measurement\"", arXiv:2208.02156 (v1),
   https://arxiv.org/abs/2208.02156. Original paper copyright (c) 2022 Ariel Caticha, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Prod

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Configuration-Space Differential Calculus and Integration by Parts (`arXiv:2208.02156`, Section 2)

This module sets up the $3N$-dimensional Euclidean configuration space
$\mathcal{X} = (\mathbb{R}^3)^N$ and $L^2(\mathcal{X}, \mathbb{C})$ Hilbert space used throughout
Section 2 of Ariel Caticha, *Entropic Dynamics and Quantum "Measurement"* (`arXiv:2208.02156v1`),
together with partial derivatives, particle-wise gradients and Laplacians, configuration-space
divergence, and compactly supported integration by parts:

1. **Configuration spaces and coordinate basis**: `ConfigSpace N`, `ConfigL2Space N`, and
   orthonormal coordinate basis vectors `coordVec N n a`.
2. **Differential operators**: `partialDeriv`, `particleGrad`, `particleLaplacian`, and `configDiv`
   with linearity, product rule, and real-to-complex coercion identities.
3. **Divergence theorem and integration by parts**:
   `integral_partialDeriv_eq_zero_of_hasCompactSupport`, `integral_mul_partialDeriv_eq_neg`, and
   `integral_mul_particleLaplacian_eq`.

## Source correspondence

Corresponds to the configuration-space calculus underlying Section 2 of
`main.tex` (lines 173–274).

## Formalization notes

None in Section 2.
-/

public section

open MeasureTheory Filter Topology
open scoped InnerProductSpace Real

namespace Papers.arxiv_2208_02156

section ConfigSpaceGeometry

/-- The $3N$-dimensional Euclidean configuration space $\mathcal{X} = (\mathbb{R}^3)^N$ of $N$
particles in $3$-dimensional physical space, equipped with the $\ell^2$ inner product. -/
abbrev ConfigSpace (N : ℕ) : Type :=
  PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin 3))

/-- The complex Hilbert space $L^2(\mathcal{X}, \mathbb{C})$ of square-integrable
configuration-space wave functions with respect to Lebesgue volume measure. -/
abbrev ConfigL2Space (N : ℕ) : Type :=
  MeasureTheory.Lp ℂ 2 (volume : Measure (ConfigSpace N))

/-- The standard unit coordinate vector $e_{(n, a)} \in \mathrm{ConfigSpace}(N)$ for particle
$n \in \mathrm{Fin}\,N$ and spatial axis $a \in \mathrm{Fin}\,3$. -/
@[expose]
noncomputable def coordVec (N : ℕ) (n : Fin N) (a : Fin 3) : ConfigSpace N :=
  WithLp.toLp 2 (fun m ↦ if m = n then EuclideanSpace.single a (1 : ℝ) else 0)

/-- Definitional expansion of `coordVec`. -/
lemma coordVec_def (N : ℕ) (n : Fin N) (a : Fin 3) :
    coordVec N n a =
      WithLp.toLp 2 (fun m ↦ if m = n then EuclideanSpace.single a (1 : ℝ) else 0) :=
  rfl

/-- Evaluating `coordVec N n a` at particle index `m` and spatial index `b`. -/
@[simp, grind =]
lemma coordVec_apply (N : ℕ) (n m : Fin N) (a b : Fin 3) :
    (coordVec N n a) m b = if m = n ∧ b = a then 1 else 0 := by
  rw [coordVec_def, WithLp.ofLp_toLp]
  by_cases hmn : m = n
  · subst hmn
    simp [PiLp.single_apply, eq_comm]
  · simp [hmn]

/-- Inner product of any configuration vector $x$ with `coordVec N n a` extracts the $(n, a)$
coordinate $x_{n,a}$. -/
@[simp]
lemma inner_coordVec_right {N : ℕ} (x : ConfigSpace N) (n : Fin N) (a : Fin 3) :
    ⟪x, coordVec N n a⟫_ℝ = x n a := by
  rw [PiLp.inner_apply]
  have hterm : ∀ m : Fin N, ⟪x m, (coordVec N n a) m⟫_ℝ = if m = n then x n a else 0 := by
    intro m
    by_cases hmn : m = n
    · subst hmn
      simp [coordVec_def, EuclideanSpace.inner_single_right]
    · have hzero : (coordVec N n a) m = 0 := by
        ext b
        simp [hmn]
      simp [hmn, hzero]
  simp [hterm]

/-- Inner product of `coordVec N n a` on the left with $x$ extracts $x_{n,a}$. -/
@[simp]
lemma inner_coordVec_left {N : ℕ} (n : Fin N) (a : Fin 3) (x : ConfigSpace N) :
    ⟪coordVec N n a, x⟫_ℝ = x n a := by
  rw [real_inner_comm, inner_coordVec_right]

/-- The norm of every standard coordinate vector `coordVec N n a` equals $1$. -/
@[simp]
lemma norm_coordVec (N : ℕ) (n : Fin N) (a : Fin 3) : ‖coordVec N n a‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow,
    ← real_inner_self_eq_norm_sq (coordVec N n a), inner_coordVec_right, coordVec_apply]
  simp

/-- Any configuration vector $x \in \mathrm{ConfigSpace}(N)$ expands in the coordinate basis
`coordVec N n a`. -/
lemma eq_sum_coordVec {N : ℕ} (x : ConfigSpace N) :
    x = ∑ n : Fin N, ∑ a : Fin 3, (x n a) • coordVec N n a := by
  ext m b
  simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    coordVec_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single m]
  · simp
  · intro n _ hnm
    simp [hnm.symm]
  · simp

/-- The partial derivative $\partial_A f(x) = \partial f(x) / \partial x^{(n,a)}$ along the $(n, a)$
coordinate direction in $\mathrm{ConfigSpace}(N)$, defined via the Fréchet derivative `fderiv ℝ`. -/
@[expose]
noncomputable def partialDeriv {N : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ConfigSpace N → F) (n : Fin N) (a : Fin 3) (x : ConfigSpace N) : F :=
  fderiv ℝ f x (coordVec N n a)

/-- Definitional expansion of `partialDeriv`. -/
lemma partialDeriv_def {N : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ConfigSpace N → F) (n : Fin N) (a : Fin 3) (x : ConfigSpace N) :
    partialDeriv f n a x = fderiv ℝ f x (coordVec N n a) :=
  rfl

/-- Additivity of `partialDeriv` for functions differentiable at $x$. -/
lemma partialDeriv_add {N : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : ConfigSpace N → F} {x : ConfigSpace N}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (n : Fin N) (a : Fin 3) :
    partialDeriv (fun y ↦ f y + g y) n a x = partialDeriv f n a x + partialDeriv g n a x := by
  simp only [partialDeriv_def]
  rw [fderiv_fun_add hf hg, add_apply]

/-- Scalar homogeneity of `partialDeriv` for a function differentiable at $x$. -/
lemma partialDeriv_const_smul {N : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (c : ℝ) {f : ConfigSpace N → F} {x : ConfigSpace N}
    (hf : DifferentiableAt ℝ f x) (n : Fin N) (a : Fin 3) :
    partialDeriv (fun y ↦ c • f y) n a x = c • partialDeriv f n a x := by
  simp only [partialDeriv_def]
  rw [fderiv_fun_const_smul hf c, smul_apply]

/-- Product rule for `partialDeriv` of a product of scalar-valued functions. -/
lemma partialDeriv_mul {N : ℕ} {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜]
    {f g : ConfigSpace N → 𝕜} {x : ConfigSpace N}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (n : Fin N) (a : Fin 3) :
    partialDeriv (fun y ↦ f y * g y) n a x =
      partialDeriv f n a x * g x + f x * partialDeriv g n a x := by
  simp only [partialDeriv_def]
  rw [fderiv_fun_mul hf hg, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    mul_comm (g x), add_comm]

/-- Partial derivative of a real-coerced scalar function commutes with `(· : ℂ)`. -/
lemma partialDeriv_ofReal {N : ℕ} {f : ConfigSpace N → ℝ} {x : ConfigSpace N}
    (hf : DifferentiableAt ℝ f x) (n : Fin N) (a : Fin 3) :
    partialDeriv (fun y ↦ (f y : ℂ)) n a x = (partialDeriv (F := ℝ) f n a x : ℂ) := by
  simp only [partialDeriv_def]
  have h : fderiv ℝ (fun y ↦ (f y : ℂ)) x = Complex.ofRealCLM.comp (fderiv ℝ f x) :=
    (Complex.ofRealCLM.hasFDerivAt.comp x hf.hasFDerivAt).fderiv
  rw [h, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply]

/-- The $3$-vector spatial gradient $\nabla_n f(x) \in \mathbb{R}^3$ of a scalar function
$f : \mathrm{ConfigSpace}(N) \to \mathbb{R}$ with respect to the coordinates of particle $n$. -/
@[expose]
noncomputable def particleGrad {N : ℕ} (f : ConfigSpace N → ℝ) (n : Fin N)
    (x : ConfigSpace N) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (fun a : Fin 3 ↦ partialDeriv f n a x)

/-- Definitional expansion of `particleGrad`. -/
lemma particleGrad_def {N : ℕ} (f : ConfigSpace N → ℝ) (n : Fin N) (x : ConfigSpace N) :
    particleGrad f n x = WithLp.toLp 2 (fun a : Fin 3 ↦ partialDeriv f n a x) :=
  rfl

/-- Coordinate evaluation of `particleGrad f n x`. -/
@[simp, grind =]
lemma particleGrad_apply {N : ℕ} (f : ConfigSpace N → ℝ) (n : Fin N) (x : ConfigSpace N)
    (a : Fin 3) :
    particleGrad f n x a = partialDeriv f n a x :=
  rfl

/-- Inner product of two particle gradients
$\langle \nabla_n f(x), \nabla_n g(x) \rangle_{\mathbb{R}} =
\sum_{a=0}^2 \partial_{(n,a)} f(x)\, \partial_{(n,a)} g(x)$. -/
lemma inner_particleGrad {N : ℕ} (f g : ConfigSpace N → ℝ) (n : Fin N) (x : ConfigSpace N) :
    ⟪particleGrad f n x, particleGrad g n x⟫_ℝ =
      ∑ a : Fin 3, partialDeriv f n a x * partialDeriv g n a x := by
  simp [PiLp.inner_apply, mul_comm]

/-- Squared Euclidean norm $\|\nabla_n f(x)\|^2 = \sum_{a=0}^2 (\partial_{(n,a)} f(x))^2$. -/
lemma norm_sq_particleGrad {N : ℕ} (f : ConfigSpace N → ℝ) (n : Fin N) (x : ConfigSpace N) :
    ‖particleGrad f n x‖ ^ 2 = ∑ a : Fin 3, partialDeriv f n a x ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_particleGrad]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  ring

/-- The $n$-particle spatial Laplacian $\nabla_n^2 f(x) = \sum_{a=0}^2 \partial_{(n,a)}^2 f(x)$
on $\mathrm{ConfigSpace}(N)$. -/
@[expose]
noncomputable def particleLaplacian {N : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ConfigSpace N → F) (n : Fin N) (x : ConfigSpace N) : F :=
  ∑ a : Fin 3, partialDeriv (fun y ↦ partialDeriv f n a y) n a x

/-- Definitional expansion of `particleLaplacian`. -/
lemma particleLaplacian_def {N : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ConfigSpace N → F) (n : Fin N) (x : ConfigSpace N) :
    particleLaplacian f n x = ∑ a : Fin 3, partialDeriv (fun y ↦ partialDeriv f n a y) n a x :=
  rfl

/-- The configuration-space divergence
$\partial_A J^A(x) = \sum_{n,a} \partial_{(n,a)} J^{(n,a)}(x)$
of a vector field $J : \mathrm{ConfigSpace}(N) \to \mathrm{ConfigSpace}(N)$. -/
@[expose]
noncomputable def configDiv {N : ℕ} (J : ConfigSpace N → ConfigSpace N) (x : ConfigSpace N) : ℝ :=
  ∑ n : Fin N, ∑ a : Fin 3, (partialDeriv J n a x) n a

/-- Definitional expansion of `configDiv`. -/
lemma configDiv_def {N : ℕ} (J : ConfigSpace N → ConfigSpace N) (x : ConfigSpace N) :
    configDiv J x = ∑ n : Fin N, ∑ a : Fin 3, (partialDeriv J n a x) n a :=
  rfl

/-- Coordinate decomposition of `ConfigSpace N` separating the `(n₀, a₀)` axis from the orthogonal
complement `(ℝ ∙ coordVec N n₀ a₀)ᗮ`. -/
private noncomputable def splitConfigAxis {N : ℕ} (n₀ : Fin N) (a₀ : Fin 3) :
    ConfigSpace N ≃ₗᵢ[ℝ] WithLp 2 ((ℝ ∙ coordVec N n₀ a₀) × (ℝ ∙ coordVec N n₀ a₀)ᗮ) :=
  Submodule.orthogonalDecomposition (ℝ ∙ coordVec N n₀ a₀)

private lemma partialDeriv_support_subset {N : ℕ} {F : ConfigSpace N → ℝ}
    (hsupp : HasCompactSupport F) (n₀ : Fin N) (a₀ : Fin 3) :
    HasCompactSupport (fun x ↦ partialDeriv F n₀ a₀ x) := by
  refine HasCompactSupport.of_support_subset_isCompact hsupp.isCompact fun x hx ↦ ?_
  by_contra hx'
  have hzero : ∀ᶠ y in 𝓝 x, F y = 0 := by
    filter_upwards [(isOpen_compl_iff.mpr hsupp.isClosed).mem_nhds hx'] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  have hfd : fderiv ℝ F x = 0 := (EventuallyEq.fderiv_eq hzero).trans (by simp)
  rw [Function.mem_support] at hx
  exact hx (by simp [partialDeriv_def, hfd])

private noncomputable def splitConfigCoord {N : ℕ} (n₀ : Fin N) (a₀ : Fin 3) :
    ConfigSpace N ≃ᵐ ℝ × (ℝ ∙ coordVec N n₀ a₀)ᗮ :=
  let v : ConfigSpace N := coordVec N n₀ a₀
  let e₁ := splitConfigAxis n₀ a₀
  let e₂ := (MeasurableEquiv.toLp 2 ((ℝ ∙ v) × (ℝ ∙ v)ᗮ)).symm
  let e₃ : ℝ ≃ₗᵢ[ℝ] (ℝ ∙ v) :=
    LinearIsometryEquiv.toSpanUnitSingleton v (norm_coordVec N n₀ a₀)
  (e₁.toMeasurableEquiv.trans e₂).trans
    (e₃.symm.toMeasurableEquiv.prodCongr (MeasurableEquiv.refl (ℝ ∙ v)ᗮ))

private lemma splitConfigCoord_measurePreserving {N : ℕ} (n₀ : Fin N) (a₀ : Fin 3) :
    MeasurePreserving (splitConfigCoord n₀ a₀) volume volume := by
  let v : ConfigSpace N := coordVec N n₀ a₀
  let e₁ := splitConfigAxis n₀ a₀
  let e₂ := (MeasurableEquiv.toLp 2 ((ℝ ∙ v) × (ℝ ∙ v)ᗮ)).symm
  let e₃ : ℝ ≃ₗᵢ[ℝ] (ℝ ∙ v) :=
    LinearIsometryEquiv.toSpanUnitSingleton v (norm_coordVec N n₀ a₀)
  have mp₁ : MeasurePreserving e₁.toMeasurableEquiv volume volume :=
    ⟨e₁.toMeasurableEquiv.measurable,
      by rw [e₁.coe_toMeasurableEquiv]; exact e₁.measurePreserving.map_eq⟩
  have mp₂ : MeasurePreserving e₂ volume volume :=
    WithLp.volume_preserving_symm_measurableEquiv_toLp_prod (ℝ ∙ v) (ℝ ∙ v)ᗮ
  have hm₃ : MeasurePreserving e₃.symm.toMeasurableEquiv volume volume :=
    ⟨e₃.symm.toMeasurableEquiv.measurable,
      by rw [e₃.symm.coe_toMeasurableEquiv]; exact e₃.symm.measurePreserving.map_eq⟩
  have mp₃ : MeasurePreserving (e₃.symm.toMeasurableEquiv.prodCongr
      (MeasurableEquiv.refl (ℝ ∙ v)ᗮ)) volume volume :=
    hm₃.prod (MeasurePreserving.id volume)
  exact (mp₁.trans mp₂).trans mp₃

private lemma splitConfigCoord_symm_apply {N : ℕ} (n₀ : Fin N) (a₀ : Fin 3)
    (t : ℝ) (y : (ℝ ∙ coordVec N n₀ a₀)ᗮ) :
    (splitConfigCoord n₀ a₀).symm (t, y) = t • coordVec N n₀ a₀ + (y : ConfigSpace N) := by
  let v : ConfigSpace N := coordVec N n₀ a₀
  let e₁ := splitConfigAxis n₀ a₀
  let e₃ : ℝ ≃ₗᵢ[ℝ] (ℝ ∙ v) :=
    LinearIsometryEquiv.toSpanUnitSingleton v (norm_coordVec N n₀ a₀)
  have hprod :
      (e₃.symm.toMeasurableEquiv.prodCongr (MeasurableEquiv.refl (ℝ ∙ v)ᗮ)).symm (t, y) =
        (e₃ t, y) := by
    change (e₃.symm.toMeasurableEquiv.symm t, (MeasurableEquiv.refl (ℝ ∙ v)ᗮ).symm y) = _
    rw [e₃.symm.coe_symm_toMeasurableEquiv, LinearIsometryEquiv.symm_symm]
    rfl
  change e₁.toMeasurableEquiv.symm
      (WithLp.toLp 2 ((e₃.symm.toMeasurableEquiv.prodCongr
        (MeasurableEquiv.refl (ℝ ∙ v)ᗮ)).symm (t, y))) =
    t • v + (y : ConfigSpace N)
  rw [hprod, e₁.coe_symm_toMeasurableEquiv]
  simp [e₁, splitConfigAxis, e₃, v]

/-- Integral of a directional partial derivative of any compactly supported $C^1$ function on
`ConfigSpace N` vanishes (`∫ x, partialDeriv F n₀ a₀ x = 0`). -/
theorem integral_partialDeriv_eq_zero_of_hasCompactSupport {N : ℕ} {F : ConfigSpace N → ℝ}
    (hsupp : HasCompactSupport F) (hF : ContDiff ℝ 1 F) (n₀ : Fin N) (a₀ : Fin 3) :
    ∫ x, partialDeriv F n₀ a₀ x = 0 := by
  let v : ConfigSpace N := coordVec N n₀ a₀
  have hv_norm : ‖v‖ = 1 := norm_coordVec N n₀ a₀
  let Ψ : ConfigSpace N ≃ᵐ ℝ × (ℝ ∙ v)ᗮ := splitConfigCoord n₀ a₀
  have mpΨ : MeasurePreserving Ψ volume volume := splitConfigCoord_measurePreserving n₀ a₀
  have hΨ_symm : ∀ t (y : (ℝ ∙ v)ᗮ), Ψ.symm (t, y) = t • v + (y : ConfigSpace N) :=
    splitConfigCoord_symm_apply n₀ a₀
  have hint_all : Integrable (fun x ↦ partialDeriv F n₀ a₀ x) := by
    have hcont : Continuous (fun x ↦ partialDeriv F n₀ a₀ x) := by
      simp only [partialDeriv_def]
      exact (hF.continuous_fderiv one_ne_zero).clm_apply continuous_const
    exact hcont.integrable_of_hasCompactSupport (partialDeriv_support_subset hsupp n₀ a₀)
  rw [← mpΨ.symm.integral_comp' (g := fun x ↦ partialDeriv F n₀ a₀ x)]
  have hint_prod : Integrable (fun p : ℝ × (ℝ ∙ v)ᗮ ↦ partialDeriv F n₀ a₀ (Ψ.symm p)) :=
    (mpΨ.symm.integrable_comp_emb Ψ.symm.measurableEmbedding).mpr hint_all
  have hprod : ∫ p : ℝ × (ℝ ∙ v)ᗮ, partialDeriv F n₀ a₀ (Ψ.symm p) =
      ∫ y : (ℝ ∙ v)ᗮ, ∫ t : ℝ, partialDeriv F n₀ a₀ (Ψ.symm (t, y)) :=
    integral_prod_symm _ hint_prod
  rw [hprod]
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  let g : ℝ → ℝ := fun t ↦ F (t • v + (y : ConfigSpace N))
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (partialDeriv F n₀ a₀ (Ψ.symm (t, y))) t := by
    intro t
    rw [hΨ_symm, partialDeriv_def]
    have hline : HasDerivAt (fun s : ℝ ↦ s • v + (y : ConfigSpace N)) v t := by
      simpa using ((hasDerivAt_id t).smul_const v).add_const (y : ConfigSpace N)
    exact (hF.differentiable one_ne_zero (t • v + (y : ConfigSpace N))).hasFDerivAt.comp_hasDerivAt
      t hline
  have hg_supp : HasCompactSupport g := by
    obtain ⟨R, hR⟩ := hsupp.isBounded.subset_closedBall 0
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a := -(R + ‖(y : ConfigSpace N)‖)) (b := R + ‖(y : ConfigSpace N)‖))
      fun t ht ↦ ?_
    rw [Function.mem_support] at ht
    have hmem : t • v + (y : ConfigSpace N) ∈ Metric.closedBall (0 : ConfigSpace N) R :=
      hR (subset_tsupport F ht)
    rw [mem_closedBall_zero_iff] at hmem
    have hle : |t| ≤ R + ‖(y : ConfigSpace N)‖ := by
      have h1 : ‖t • v‖ = |t| := by rw [norm_smul, Real.norm_eq_abs, hv_norm, mul_one]
      have h2 : ‖t • v‖ = ‖(t • v + (y : ConfigSpace N)) - (y : ConfigSpace N)‖ :=
        congrArg norm (add_sub_cancel_right (t • v) (y : ConfigSpace N)).symm
      have h3 : ‖(t • v + (y : ConfigSpace N)) - (y : ConfigSpace N)‖ ≤
          ‖t • v + (y : ConfigSpace N)‖ + ‖(y : ConfigSpace N)‖ := norm_sub_le _ _
      linarith
    exact abs_le.mp hle
  obtain ⟨M, hM⟩ := hg_supp.isBounded.subset_closedBall (0 : ℝ)
  have hbot : Tendsto g atBot (𝓝 0) := by
    refine tendsto_nhds_of_eventually_eq ?_
    filter_upwards [eventually_lt_atBot (-M)] with t ht
    by_contra hne
    have hm : t ∈ Metric.closedBall (0 : ℝ) M := hM (subset_tsupport g hne)
    rw [Real.closedBall_eq_Icc, zero_sub, zero_add] at hm
    linarith [hm.1]
  have htop : Tendsto g atTop (𝓝 0) := by
    refine tendsto_nhds_of_eventually_eq ?_
    filter_upwards [eventually_gt_atTop M] with t ht
    by_contra hne
    have hm : t ∈ Metric.closedBall (0 : ℝ) M := hM (subset_tsupport g hne)
    rw [Real.closedBall_eq_Icc, zero_sub, zero_add] at hm
    linarith [hm.2]
  have hcont_g' : Continuous (fun t : ℝ ↦ partialDeriv F n₀ a₀ (Ψ.symm (t, y))) := by
    have hcont_F' : Continuous (fun x ↦ partialDeriv F n₀ a₀ x) := by
      simp only [partialDeriv_def]
      exact (hF.continuous_fderiv one_ne_zero).clm_apply continuous_const
    refine hcont_F'.comp ?_
    simp_rw [hΨ_symm]
    fun_prop
  have hg_int' : Integrable (fun t : ℝ ↦ partialDeriv F n₀ a₀ (Ψ.symm (t, y))) := by
    refine hcont_g'.integrable_of_hasCompactSupport ?_
    refine HasCompactSupport.of_support_subset_isCompact hg_supp.isCompact fun t ht ↦ ?_
    by_contra ht'
    have hzero : ∀ᶠ s in 𝓝 t, g s = 0 := by
      filter_upwards [(isOpen_compl_iff.mpr hg_supp.isClosed).mem_nhds ht'] with s hs
      exact image_eq_zero_of_notMem_tsupport hs
    have hd0 : deriv g t = 0 := (EventuallyEq.deriv_eq hzero).trans (deriv_const t 0)
    rw [Function.mem_support] at ht
    exact ht (by rw [← (hg_deriv t).deriv]; exact hd0)
  simpa using integral_of_hasDerivAt_of_tendsto hg_deriv hg_int' hbot htop

/-- Integration by parts on `ConfigSpace N`: for any
$u \in C^1(\mathrm{ConfigSpace}(N), \mathbb{R})$ and
$\eta \in C_c^1(\mathrm{ConfigSpace}(N), \mathbb{R})$,
$\int u(x)\, \partial_{(n,a)}\eta(x)\,dx = -\int \partial_{(n,a)} u(x)\, \eta(x)\,dx$. -/
theorem integral_mul_partialDeriv_eq_neg {N : ℕ} {u η : ConfigSpace N → ℝ}
    (hu : ContDiff ℝ 1 u) (hsupp : HasCompactSupport η) (hη : ContDiff ℝ 1 η)
    (n : Fin N) (a : Fin 3) :
    ∫ x, u x * partialDeriv η n a x = - ∫ x, partialDeriv u n a x * η x := by
  have huv_supp : HasCompactSupport (fun x ↦ u x * η x) := hsupp.mul_left
  have huv_cd : ContDiff ℝ 1 (fun x ↦ u x * η x) := hu.mul hη
  have hzero := integral_partialDeriv_eq_zero_of_hasCompactSupport huv_supp huv_cd n a
  have hprod : (fun x ↦ partialDeriv (fun y ↦ u y * η y) n a x) =
      (fun x ↦ partialDeriv u n a x * η x + u x * partialDeriv η n a x) := by
    ext x
    exact partialDeriv_mul (hu.differentiable one_ne_zero x) (hη.differentiable one_ne_zero x) n a
  rw [hprod] at hzero
  have hint₁ : Integrable (fun x ↦ partialDeriv u n a x * η x) := by
    have hc : Continuous (fun x ↦ partialDeriv u n a x * η x) := by
      simp only [partialDeriv_def]
      exact ((hu.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul hη.continuous
    exact hc.integrable_of_hasCompactSupport hsupp.mul_left
  have hint₂ : Integrable (fun x ↦ u x * partialDeriv η n a x) := by
    have hc : Continuous (fun x ↦ u x * partialDeriv η n a x) := by
      simp only [partialDeriv_def]
      exact hu.continuous.mul ((hη.continuous_fderiv one_ne_zero).clm_apply continuous_const)
    exact hc.integrable_of_hasCompactSupport (partialDeriv_support_subset hsupp n a).mul_left
  rw [integral_add hint₁ hint₂] at hzero
  linarith

/-- Second-order integration by parts (Green's identity) for the single-particle Laplacian on
`ConfigSpace N`: for $u \in C^2$ and $\eta \in C_c^2$,
$\int u(x)\, \nabla_n^2 \eta(x)\,dx = \int \nabla_n^2 u(x)\, \eta(x)\,dx$. -/
theorem integral_mul_particleLaplacian_eq {N : ℕ} {u η : ConfigSpace N → ℝ}
    (hu : ContDiff ℝ 2 u) (hsupp : HasCompactSupport η) (hη : ContDiff ℝ 2 η) (n : Fin N) :
    ∫ x, u x * particleLaplacian η n x = ∫ x, particleLaplacian u n x * η x := by
  have hu1 : ContDiff ℝ 1 u := hu.of_le one_le_two
  have hη1 : ContDiff ℝ 1 η := hη.of_le one_le_two
  have hdu_cd : ∀ a : Fin 3, ContDiff ℝ 1 (fun y ↦ partialDeriv u n a y) := by
    intro a
    simp only [partialDeriv_def]
    exact ((contDiff_succ_iff_fderiv (n := 1)).mp hu).2.2.clm_apply contDiff_const
  have hdη_cd : ∀ a : Fin 3, ContDiff ℝ 1 (fun y ↦ partialDeriv η n a y) := by
    intro a
    simp only [partialDeriv_def]
    exact ((contDiff_succ_iff_fderiv (n := 1)).mp hη).2.2.clm_apply contDiff_const
  have hdη_supp : ∀ a : Fin 3, HasCompactSupport (fun y ↦ partialDeriv η n a y) :=
    fun a ↦ partialDeriv_support_subset hsupp n a
  have hint_l : ∀ a : Fin 3,
      Integrable (fun x ↦ u x * partialDeriv (fun y ↦ partialDeriv η n a y) n a x) := by
    intro a
    have hc : Continuous (fun x ↦ u x * partialDeriv (fun y ↦ partialDeriv η n a y) n a x) := by
      simp only [partialDeriv_def]
      exact hu.continuous.mul
        (((hdη_cd a).continuous_fderiv one_ne_zero).clm_apply continuous_const)
    exact hc.integrable_of_hasCompactSupport (partialDeriv_support_subset (hdη_supp a) n a).mul_left
  have hint_r : ∀ a : Fin 3,
      Integrable (fun x ↦ partialDeriv (fun y ↦ partialDeriv u n a y) n a x * η x) := by
    intro a
    have hc : Continuous (fun x ↦ partialDeriv (fun y ↦ partialDeriv u n a y) n a x * η x) := by
      simp only [partialDeriv_def]
      exact (((hdu_cd a).continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
        hη.continuous
    exact hc.integrable_of_hasCompactSupport hsupp.mul_left
  have hlhs : (fun x ↦ u x * particleLaplacian η n x) =
      fun x ↦ ∑ a : Fin 3, u x * partialDeriv (fun y ↦ partialDeriv η n a y) n a x := by
    ext x
    simp [particleLaplacian_def, Finset.mul_sum]
  have hrhs : (fun x ↦ particleLaplacian u n x * η x) =
      fun x ↦ ∑ a : Fin 3, partialDeriv (fun y ↦ partialDeriv u n a y) n a x * η x := by
    ext x
    simp [particleLaplacian_def, Finset.sum_mul]
  rw [hlhs, hrhs, integral_finsetSum _ fun a _ ↦ hint_l a,
    integral_finsetSum _ fun a _ ↦ hint_r a]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [integral_mul_partialDeriv_eq_neg hu1 (hdη_supp a) (hdη_cd a) n a,
    integral_mul_partialDeriv_eq_neg (hdu_cd a) hsupp hη1 n a, neg_neg]

end ConfigSpaceGeometry

end Papers.arxiv_2208_02156
