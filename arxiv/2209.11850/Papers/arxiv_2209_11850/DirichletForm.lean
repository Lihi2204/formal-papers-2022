module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ira Herbst, "Griffiths inequalities for
   non-interacting rotors", arXiv:2209.11850 (v1), https://arxiv.org/abs/2209.11850. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Riemannian.SphereLaplacian
public import Papers.arxiv_2209_11850.RotorCone
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Gradient

import PaperLib.Geometry.Riemannian.SphereSobolev.Volume
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem
import TauCeti.Geometry.Manifold.Riemannian.Gradient.ChainRule
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Spherical Gradient, Orthogonal Projection Identity, and Dirichlet Form Non-Negativity

On the unit sphere $\mathbb{S}^d \subset \mathbb{R}^{d+1}$ (`RotorSphere (d + 1)` with manifold
model `𝓡 d`), we push forward the intrinsic Riemannian gradient `TauCeti.Manifold.mgradient (𝓡 d)`
along the ambient inclusion $\mathbb{S}^d \hookrightarrow \mathbb{R}^{d+1}$ to define the
embedded spherical gradient `sphereGrad d` and its multi-site counterpart `siteSphereGrad d N r`.

Using `TauCeti.mvfderiv_coe_mgradient_inner_coe_sphere`, we establish the orthogonal projection
formulas $\nabla_\sigma \langle a, \sigma \rangle = (I - P_\sigma) a$ and
$\langle \nabla_{\sigma_1}(\sigma_1 \cdot \sigma_i),
\nabla_{\sigma_1}(\sigma_1 \cdot \sigma_j) \rangle =
\langle \sigma_i, \sigma_j \rangle -
\langle \sigma_1, \sigma_i \rangle \langle \sigma_1, \sigma_j \rangle$.
Via an explicit Householder reflection linear isometry `householderToPole` rotating $\sigma_r$
to the pole $e_0 = (1, 0, \dots, 0)$ together with $O(d+1)$-invariance of the uniform sphere
measure (`LinearIsometryEquiv.map_uniformSphereMeasure`), we prove non-negativity of the integral
$J \ge 0$ in equation (`\label{integral}`), deduce the Leibniz expansion of `siteSphereGrad` on
pair-inner-product monomials, and prove non-negativity of the Dirichlet form
$\int \sum_{r=1}^N \langle \nabla_r f, \nabla_r h \rangle \, d\sigma_1 \cdots d\sigma_N \ge 0$
for all $f, h \in \mathcal{E}$, as well as single-site integration by parts against the spherical
Laplace--Beltrami operator `TauCeti.Manifold.laplaceBeltrami (𝓡 d)`.

## Main declarations

- `sphereGrad`, `sphereGrad_inner_eq`, `inner_sphereGrad_inner_eq`: ambient-embedded single-site
  spherical gradient and orthogonal projection identities (Section 2, lines 412–413).
- `householderToPole`, `householderToPole_apply_self`, `integral_projOrth_mul_rotorMonomial_nonneg`:
  Householder rotation to $e_0$ and non-negativity of $J$ in equation (`\label{integral}`).
- `siteSphereGrad`, `siteSphereGrad_rotorMonomial`, `dirichletForm_rotorCone_nonneg`: multi-site
  spherical gradient, monomial Leibniz expansion, and Dirichlet form non-negativity on
  $\mathcal{E}$.
- `integral_inner_sphereGrad_eq_neg_integral_mul_laplaceBeltrami`: single-site Green's first
  identity linking the spherical Dirichlet form to `TauCeti.Manifold.laplaceBeltrami (𝓡 d)`.

## Source correspondence

- `main.tex` (`arXiv:2209.11850v1`, Section 2, lines 411–426):
  - Single-site gradient and orthogonal projection identity (lines 412–413): `sphereGrad`,
    `sphereGrad_inner_eq`, `inner_sphereGrad_inner_eq`.
  - Equation (`\label{integral}`) and rotation-to-pole reduction (lines 416–426):
    `householderToPole`, `integral_projOrth_mul_rotorMonomial_nonneg`.
  - Dirichlet form non-negativity $\int \nabla f \cdot \nabla h \, d\sigma \ge 0$ on $\mathcal{E}$
    (lines 411–415): `siteSphereGrad`, `siteSphereGrad_rotorMonomial`,
    `dirichletForm_rotorCone_nonneg`.
  - Integration by parts $\int \nabla f \cdot \nabla h \, d\sigma = -\int (\Delta f) h \, d\sigma$
    (line 411): `integral_inner_sphereGrad_eq_neg_integral_mul_laplaceBeltrami`.
-/

@[expose] public section

noncomputable section

open Bundle MeasureTheory Metric ProbabilityTheory Set Finset
open scoped ContDiff ENNReal BigOperators Manifold RealInnerProductSpace Topology

namespace Papers.arxiv_2209_11850

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

/-! ### 1. Single-Site Spherical Gradient and Orthogonal Projection Identity -/

/-- Ambient-embedded spherical gradient $\nabla_{\mathbb{S}^d} f(\sigma) \in \mathbb{R}^{d+1}$,
defined as the pushforward of `TauCeti.Manifold.mgradient (𝓡 d) f σ` along the sphere inclusion. -/
def sphereGrad (d : ℕ) (f : RotorSphere (d + 1) → ℝ) (σ : RotorSphere (d + 1)) :
    EuclideanSpace ℝ (Fin (d + 1)) :=
  mvfderiv (𝓡 d) ((↑) : RotorSphere (d + 1) → EuclideanSpace ℝ (Fin (d + 1))) σ
    (TauCeti.Manifold.mgradient (𝓡 d) f σ)

/-- Definitional unfolding of `sphereGrad`. -/
theorem sphereGrad_def (d : ℕ) (f : RotorSphere (d + 1) → ℝ) (σ : RotorSphere (d + 1)) :
    sphereGrad d f σ =
      mvfderiv (𝓡 d) ((↑) : RotorSphere (d + 1) → EuclideanSpace ℝ (Fin (d + 1))) σ
        (TauCeti.Manifold.mgradient (𝓡 d) f σ) :=
  rfl

/-- The Euclidean inner product of two embedded spherical gradients equals the Riemannian inner
product of the intrinsic gradients on $\mathbb{S}^d$. -/
theorem inner_sphereGrad_eq (d : ℕ) (f g : RotorSphere (d + 1) → ℝ) (σ : RotorSphere (d + 1)) :
    ⟪sphereGrad d f σ, sphereGrad d g σ⟫ =
      inner ℝ (TauCeti.Manifold.mgradient (𝓡 d) f σ)
        (TauCeti.Manifold.mgradient (𝓡 d) g σ) := by
  rw [sphereGrad_def, sphereGrad_def, ← TauCeti.inner_tangentSpace_sphere]

@[simp]
theorem sphereGrad_const (d : ℕ) (c : ℝ) (σ : RotorSphere (d + 1)) :
    sphereGrad d (fun _ : RotorSphere (d + 1) ↦ c) σ = 0 := by
  simp only [sphereGrad_def, TauCeti.Manifold.mgradient_const, Pi.zero_apply, map_zero]

@[simp]
theorem sphereGrad_smul (d : ℕ) (c : ℝ) (f : RotorSphere (d + 1) → ℝ)
    (σ : RotorSphere (d + 1)) :
    sphereGrad d (c • f) σ = c • sphereGrad d f σ := by
  simp only [sphereGrad_def, TauCeti.Manifold.mgradient_smul, Pi.smul_apply, map_smul]

theorem sphereGrad_add (d : ℕ) {f g : RotorSphere (d + 1) → ℝ}
    (hf : MDifferentiable (𝓡 d) 𝓘(ℝ) f) (hg : MDifferentiable (𝓡 d) 𝓘(ℝ) g)
    (σ : RotorSphere (d + 1)) :
    sphereGrad d (f + g) σ = sphereGrad d f σ + sphereGrad d g σ := by
  simp only [sphereGrad_def, TauCeti.Manifold.mgradient_add hf hg, Pi.add_apply, map_add]

theorem sphereGrad_mul (d : ℕ) {f g : RotorSphere (d + 1) → ℝ}
    (hf : MDifferentiable (𝓡 d) 𝓘(ℝ) f) (hg : MDifferentiable (𝓡 d) 𝓘(ℝ) g)
    (σ : RotorSphere (d + 1)) :
    sphereGrad d (f * g) σ = f σ • sphereGrad d g σ + g σ • sphereGrad d f σ := by
  simp only [sphereGrad_def, TauCeti.Manifold.mgradient_mul hf hg, map_add, map_smul]

theorem sphereGrad_pow (d : ℕ) {f : RotorSphere (d + 1) → ℝ}
    (hf : MDifferentiable (𝓡 d) 𝓘(ℝ) f) (k : ℕ) (σ : RotorSphere (d + 1)) :
    sphereGrad d (fun u ↦ f u ^ k) σ =
      ((k : ℝ) * f σ ^ (k - 1)) • sphereGrad d f σ := by
  have hcomp : (fun u ↦ f u ^ k) = (fun x : ℝ ↦ x ^ k) ∘ f := rfl
  rw [sphereGrad_def, hcomp,
    TauCeti.Manifold.mgradient_comp_hasDerivAt (hasDerivAt_pow k (f σ)) (hf σ),
    map_smul]
  rfl

private lemma mdifferentiable_finset_sum (d : ℕ) {ι : Type*} (s : Finset ι)
    (f : ι → RotorSphere (d + 1) → ℝ) (hf : ∀ k ∈ s, MDifferentiable (𝓡 d) 𝓘(ℝ) (f k)) :
    MDifferentiable (𝓡 d) 𝓘(ℝ) (fun u ↦ ∑ k ∈ s, f k u) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using mdifferentiable_const
  | insert a t ha ih =>
    have hfa := hf a (mem_insert_self a t)
    have hft := ih fun k hk ↦ hf k (mem_insert_of_mem hk)
    have heq : (fun u ↦ ∑ k ∈ insert a t, f k u) = (f a) + (fun u ↦ ∑ k ∈ t, f k u) := by
      ext u; simp [Finset.sum_insert ha]
    rw [heq]
    exact fun u ↦ (hfa u).add (hft u)

private lemma mdifferentiable_finset_prod (d : ℕ) {ι : Type*} (s : Finset ι)
    (f : ι → RotorSphere (d + 1) → ℝ) (hf : ∀ k ∈ s, MDifferentiable (𝓡 d) 𝓘(ℝ) (f k)) :
    MDifferentiable (𝓡 d) 𝓘(ℝ) (fun u ↦ ∏ k ∈ s, f k u) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using mdifferentiable_const
  | insert a t ha ih =>
    have hfa := hf a (mem_insert_self a t)
    have hft := ih fun k hk ↦ hf k (mem_insert_of_mem hk)
    have heq : (fun u ↦ ∏ k ∈ insert a t, f k u) = (f a) * (fun u ↦ ∏ k ∈ t, f k u) := by
      ext u; simp [Finset.prod_insert ha]
    rw [heq]
    exact fun u ↦ (hfa u).mul (hft u)

theorem sphereGrad_finset_sum (d : ℕ) {ι : Type*} (s : Finset ι)
    (f : ι → RotorSphere (d + 1) → ℝ) (hf : ∀ k ∈ s, MDifferentiable (𝓡 d) 𝓘(ℝ) (f k))
    (σ : RotorSphere (d + 1)) :
    sphereGrad d (fun u ↦ ∑ k ∈ s, f k u) σ = ∑ k ∈ s, sphereGrad d (f k) σ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have hfa : MDifferentiable (𝓡 d) 𝓘(ℝ) (f a) := hf a (mem_insert_self a t)
    have hft : ∀ k ∈ t, MDifferentiable (𝓡 d) 𝓘(ℝ) (f k) :=
      fun k hk ↦ hf k (mem_insert_of_mem hk)
    have hsum_md := mdifferentiable_finset_sum d t f hft
    have heq : (fun u ↦ ∑ k ∈ insert a t, f k u) = f a + fun u ↦ ∑ k ∈ t, f k u := by
      ext u; simp [Finset.sum_insert ha]
    rw [heq, sphereGrad_add d hfa hsum_md, ih hft, Finset.sum_insert ha]

theorem sphereGrad_finset_prod (d : ℕ) {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → RotorSphere (d + 1) → ℝ) (hf : ∀ k ∈ s, MDifferentiable (𝓡 d) 𝓘(ℝ) (f k))
    (σ : RotorSphere (d + 1)) :
    sphereGrad d (fun u ↦ ∏ k ∈ s, f k u) σ =
      ∑ k ∈ s, (∏ l ∈ s.erase k, f l σ) • sphereGrad d (f k) σ := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have hfa : MDifferentiable (𝓡 d) 𝓘(ℝ) (f a) := hf a (mem_insert_self a t)
    have hft : ∀ k ∈ t, MDifferentiable (𝓡 d) 𝓘(ℝ) (f k) :=
      fun k hk ↦ hf k (mem_insert_of_mem hk)
    have hprod_md := mdifferentiable_finset_prod d t f hft
    have heq : (fun u ↦ ∏ k ∈ insert a t, f k u) = f a * fun u ↦ ∏ k ∈ t, f k u := by
      ext u; simp [Finset.prod_insert ha]
    rw [heq, sphereGrad_mul d hfa hprod_md, ih hft, Finset.sum_insert ha, Finset.smul_sum,
      add_comm (∑ k ∈ t, _)]
    have herase_a : (∏ l ∈ (insert a t).erase a, f l σ) = ∏ l ∈ t, f l σ := by
      simp [Finset.erase_insert ha]
    conv_rhs => lhs; rw [herase_a]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hka : k ≠ a := fun h ↦ ha (h ▸ hk)
    have ha_not_erase : a ∉ t.erase k := fun h ↦ ha (Finset.mem_of_mem_erase h)
    have herase_k : (∏ l ∈ (insert a t).erase k, f l σ) =
        ∏ l ∈ insert a (t.erase k), f l σ := by
      simp [Finset.erase_insert_of_ne hka.symm]
    rw [herase_k, Finset.prod_insert ha_not_erase, mul_smul]

/-- **Orthogonal projection formula for the spherical gradient** (Section 2, line 412):
for any $a \in \mathbb{R}^{d+1}$,
$\nabla_\sigma \langle a, \sigma \rangle = a - \langle a, \sigma \rangle \sigma
= (I - P_\sigma) a$. -/
theorem sphereGrad_inner_eq (d : ℕ) (a : EuclideanSpace ℝ (Fin (d + 1)))
    (σ : RotorSphere (d + 1)) :
    sphereGrad d (fun q : RotorSphere (d + 1) ↦
        ⟪a, (q : EuclideanSpace ℝ (Fin (d + 1)))⟫) σ =
      a - ⟪a, (σ : EuclideanSpace ℝ (Fin (d + 1)))⟫ •
        (σ : EuclideanSpace ℝ (Fin (d + 1))) :=
  TauCeti.mvfderiv_coe_mgradient_inner_coe_sphere (n := d) a σ

/-- Symmetric variant of `sphereGrad_inner_eq` with the sphere point in the first slot. -/
theorem sphereGrad_inner_left_eq (d : ℕ) (a : EuclideanSpace ℝ (Fin (d + 1)))
    (σ : RotorSphere (d + 1)) :
    sphereGrad d (fun q : RotorSphere (d + 1) ↦
        ⟪(q : EuclideanSpace ℝ (Fin (d + 1))), a⟫) σ =
      a - ⟪a, (σ : EuclideanSpace ℝ (Fin (d + 1)))⟫ •
        (σ : EuclideanSpace ℝ (Fin (d + 1))) := by
  have heq : (fun q : RotorSphere (d + 1) ↦ ⟪(q : EuclideanSpace ℝ (Fin (d + 1))), a⟫) =
      fun q : RotorSphere (d + 1) ↦ ⟪a, (q : EuclideanSpace ℝ (Fin (d + 1)))⟫ :=
    funext fun q ↦ real_inner_comm _ _
  rw [heq, sphereGrad_inner_eq]

/-- **Inner product of spherical gradients of pair inner products** (Section 2, line 413):
$\langle \nabla_{\sigma_1}(\sigma_1 \cdot \sigma_i),
\nabla_{\sigma_1}(\sigma_1 \cdot \sigma_j) \rangle
= \langle \sigma_i, \sigma_j \rangle -
\langle \sigma_1, \sigma_i \rangle \langle \sigma_1, \sigma_j \rangle$. -/
theorem inner_sphereGrad_inner_eq (d : ℕ) (σ₁ σᵢ σⱼ : RotorSphere (d + 1)) :
    ⟪sphereGrad d (fun q : RotorSphere (d + 1) ↦
          ⟪(q : EuclideanSpace ℝ (Fin (d + 1))),
            (σᵢ : EuclideanSpace ℝ (Fin (d + 1)))⟫) σ₁,
        sphereGrad d (fun q : RotorSphere (d + 1) ↦
          ⟪(q : EuclideanSpace ℝ (Fin (d + 1))),
            (σⱼ : EuclideanSpace ℝ (Fin (d + 1)))⟫) σ₁⟫ =
      ⟪(σᵢ : EuclideanSpace ℝ (Fin (d + 1))), (σⱼ : EuclideanSpace ℝ (Fin (d + 1)))⟫ -
        ⟪(σ₁ : EuclideanSpace ℝ (Fin (d + 1))), (σᵢ : EuclideanSpace ℝ (Fin (d + 1)))⟫ *
          ⟪(σ₁ : EuclideanSpace ℝ (Fin (d + 1))), (σⱼ : EuclideanSpace ℝ (Fin (d + 1)))⟫ := by
  rw [sphereGrad_inner_left_eq, sphereGrad_inner_left_eq]
  set x₁ : EuclideanSpace ℝ (Fin (d + 1)) := (σ₁ : EuclideanSpace ℝ (Fin (d + 1)))
  set xᵢ : EuclideanSpace ℝ (Fin (d + 1)) := (σᵢ : EuclideanSpace ℝ (Fin (d + 1)))
  set xⱼ : EuclideanSpace ℝ (Fin (d + 1)) := (σⱼ : EuclideanSpace ℝ (Fin (d + 1)))
  have hx₁ : ⟪x₁, x₁⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere σ₁, one_pow]
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    hx₁, mul_one]
  rw [real_inner_comm xᵢ x₁, real_inner_comm xⱼ x₁]
  ring

/-! ### 2. $O(d+1)$ Rotation Invariance and Non-Negativity of Equation (`\label{integral}`) -/

/-- Explicit Householder reflection linear isometry on $\mathbb{R}^{d+1}$ sending
`u : RotorSphere (d + 1)` to $e_0 = (1, 0, \dots, 0)$ (the identity when $u = e_0$, and
reflection across $(u - e_0)^\perp$ otherwise). -/
def householderToPole (d : ℕ) (u : RotorSphere (d + 1)) :
    EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1)) :=
  Submodule.reflection
    (ℝ ∙ ((u : EuclideanSpace ℝ (Fin (d + 1))) - EuclideanSpace.single 0 1))ᗮ

/-- `householderToPole d u` sends `u` to the pole `EuclideanSpace.single 0 1`. -/
theorem householderToPole_apply_self (d : ℕ) (u : RotorSphere (d + 1)) :
    householderToPole d u (u : EuclideanSpace ℝ (Fin (d + 1))) =
      EuclideanSpace.single 0 1 := by
  refine Submodule.reflection_sub ?_
  rw [norm_eq_of_mem_sphere u]
  simp

/-- When `u` already equals `EuclideanSpace.single 0 1`, `householderToPole d u` is the identity. -/
theorem householderToPole_eq_refl_of_eq (d : ℕ) (u : RotorSphere (d + 1))
    (hu : (u : EuclideanSpace ℝ (Fin (d + 1))) = EuclideanSpace.single 0 1) :
    householderToPole d u = LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin (d + 1))) := by
  ext x
  simp [householderToPole, hu, Submodule.reflection_mem_subspace_eq_self]

private def poleSphere (d : ℕ) : RotorSphere (d + 1) :=
  ⟨EuclideanSpace.single 0 1, by simp⟩

private def sphereIsom {d : ℕ}
    (R : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1)))
    (u : RotorSphere (d + 1)) : RotorSphere (d + 1) :=
  Subtype.map R (fun x hx ↦ by simpa using hx) u

private lemma measurePreserving_sphereIsom {d : ℕ}
    (R : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1))) :
    MeasurePreserving (sphereIsom R) (rotorSphereMeasure (d + 1)) (rotorSphereMeasure (d + 1)) := by
  refine ⟨R.continuous.measurable.subtype_map (fun x hx ↦ by simpa using hx), ?_⟩
  unfold sphereIsom
  rw [rotorSphereMeasure_def, R.map_uniformSphereMeasure]

private lemma measurePreserving_pi_sphereIsom {d : ℕ} {ι : Type*} [Fintype ι]
    (R : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1))) :
    MeasurePreserving (fun (ξ : ι → RotorSphere (d + 1)) (k : ι) ↦ sphereIsom R (ξ k))
      (Measure.pi (fun _ : ι ↦ rotorSphereMeasure (d + 1)))
      (Measure.pi (fun _ : ι ↦ rotorSphereMeasure (d + 1))) := by
  have hmeas : Measurable (fun (ξ : ι → RotorSphere (d + 1)) (k : ι) ↦ sphereIsom R (ξ k)) :=
    measurable_pi_iff.mpr fun k ↦
      (measurePreserving_sphereIsom R).measurable.comp (measurable_pi_apply k)
  refine ⟨hmeas, ?_⟩
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  have hpre : (fun (ξ : ι → RotorSphere (d + 1)) (k : ι) ↦ sphereIsom R (ξ k)) ⁻¹'
      (Set.univ.pi s) = Set.univ.pi (fun k ↦ (sphereIsom R) ⁻¹' s k) := by
    ext ξ; simp
  rw [hpre, Measure.pi_pi]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [← Measure.map_apply (measurePreserving_sphereIsom R).measurable (hs k),
    (measurePreserving_sphereIsom R).map_eq]

private lemma integral_pole_coord_monomial_nonneg {d N : ℕ} (r : Fin N)
    (a : Fin N → Fin (d + 1) → ℕ) :
    0 ≤ ∫ ξ : {k : Fin N // k ≠ r} → RotorSphere (d + 1),
      (∏ l : Fin N, ∏ α : Fin (d + 1),
        (((Equiv.piSplitAt r (fun _ : Fin N ↦ RotorSphere (d + 1))).symm (poleSphere d, ξ) l :
          EuclideanSpace ℝ (Fin (d + 1))).ofLp α) ^ a l α)
      ∂Measure.pi (fun _ : {k : Fin N // k ≠ r} ↦ rotorSphereMeasure (d + 1)) := by
  classical
  let σ₀ : ({k : Fin N // k ≠ r} → RotorSphere (d + 1)) → RotorConfig (d + 1) N :=
    fun ξ ↦ (Equiv.piSplitAt r (fun _ : Fin N ↦ RotorSphere (d + 1))).symm (poleSphere d, ξ)
  let cr : ℝ := ∏ α : Fin (d + 1),
    ((poleSphere d : EuclideanSpace ℝ (Fin (d + 1))).ofLp α) ^ a r α
  have hcr : 0 ≤ cr := by
    refine Finset.prod_nonneg fun α _ ↦ ?_
    have hval : (poleSphere d : EuclideanSpace ℝ (Fin (d + 1))).ofLp α =
        if α = 0 then 1 else 0 := by
      change Pi.single (M := fun _ : Fin (d + 1) ↦ ℝ) 0 (1 : ℝ) α = if α = 0 then 1 else 0
      simp [Pi.single_apply]
    rw [hval]
    split_ifs <;> positivity
  have hsplit : ∀ ξ : {k : Fin N // k ≠ r} → RotorSphere (d + 1),
      (∏ l : Fin N, ∏ α : Fin (d + 1), ((σ₀ ξ l : EuclideanSpace ℝ (Fin (d + 1))).ofLp α) ^ a l α) =
        cr * ∏ k : {k : Fin N // k ≠ r}, ∏ α : Fin (d + 1),
          ((ξ k : EuclideanSpace ℝ (Fin (d + 1))).ofLp α) ^ a k.1 α := by
    intro ξ
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r)]
    have hr_val : σ₀ ξ r = poleSphere d := by simp [σ₀]
    rw [hr_val]
    congr 1
    refine (Finset.prod_bij
      (s := (Finset.univ : Finset {k : Fin N // k ≠ r}))
      (t := Finset.univ.erase r)
      (fun k _ ↦ k.1)
      (fun k _ ↦ Finset.mem_erase.mpr ⟨k.2, Finset.mem_univ k.1⟩)
      (fun k₁ _ k₂ _ h ↦ Subtype.ext h)
      (fun l hl ↦ ⟨⟨l, (Finset.mem_erase.mp hl).1⟩, Finset.mem_univ _, rfl⟩)
      (fun k _ ↦ ?_)).symm
    have hk_val : σ₀ ξ k.1 = ξ k := by
      dsimp only [σ₀]
      simp [Equiv.piSplitAt_symm_apply, k.2]
    rw [hk_val]
  change 0 ≤ ∫ ξ : {k : Fin N // k ≠ r} → RotorSphere (d + 1),
    (∏ l : Fin N, ∏ α : Fin (d + 1), ((σ₀ ξ l : EuclideanSpace ℝ (Fin (d + 1))).ofLp α) ^ a l α)
    ∂Measure.pi (fun _ : {k : Fin N // k ≠ r} ↦ rotorSphereMeasure (d + 1))
  simp_rw [hsplit, integral_const_mul]
  refine mul_nonneg hcr ?_
  rw [MeasureTheory.integral_fintype_prod_eq_prod
    (μ := fun _ : {k : Fin N // k ≠ r} ↦ rotorSphereMeasure (d + 1))
    (f := fun (k : {k : Fin N // k ≠ r}) (u : RotorSphere (d + 1)) ↦
      ∏ α : Fin (d + 1), ((u : EuclideanSpace ℝ (Fin (d + 1))).ofLp α) ^ a k.1 α)]
  exact Finset.prod_nonneg fun k _ ↦ integral_prod_coord_pow_nonneg (a k.1)

private lemma mul_prod_prod_pow_eq {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [DecidableEq ι₁] [DecidableEq ι₂] (x : ι₁ → ι₂ → ℝ) (e : ι₁ → ι₂ → ℕ)
    (i₀ : ι₁) (α₀ : ι₂) :
    x i₀ α₀ * (∏ l : ι₁, ∏ β : ι₂, x l β ^ e l β) =
      ∏ l : ι₁, ∏ β : ι₂, x l β ^ (e l β + if l = i₀ ∧ β = α₀ then 1 else 0) := by
  calc x i₀ α₀ * (∏ l : ι₁, ∏ β : ι₂, x l β ^ e l β)
      = x i₀ α₀ * ((∏ β : ι₂, x i₀ β ^ e i₀ β) *
          ∏ l ∈ Finset.univ.erase i₀, ∏ β : ι₂, x l β ^ e l β) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
    _ = (x i₀ α₀ * (x i₀ α₀ ^ e i₀ α₀ *
          ∏ β ∈ Finset.univ.erase α₀, x i₀ β ^ e i₀ β)) *
          ∏ l ∈ Finset.univ.erase i₀, ∏ β : ι₂, x l β ^ e l β := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ α₀)]
        ring
    _ = ((x i₀ α₀ ^ (e i₀ α₀ + 1)) *
          ∏ β ∈ Finset.univ.erase α₀, x i₀ β ^ e i₀ β) *
          ∏ l ∈ Finset.univ.erase i₀, ∏ β : ι₂, x l β ^ e l β := by
        rw [pow_succ']
        ring
    _ = (∏ β : ι₂, x i₀ β ^ (e i₀ β + if i₀ = i₀ ∧ β = α₀ then 1 else 0)) *
          ∏ l ∈ Finset.univ.erase i₀,
            ∏ β : ι₂, x l β ^ (e l β + if l = i₀ ∧ β = α₀ then 1 else 0) := by
        congr 1
        · rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ α₀)]
          congr 1
          · simp
          · refine Finset.prod_congr rfl fun β hβ ↦ ?_
            have hβα : β ≠ α₀ := (Finset.mem_erase.mp hβ).1
            simp [hβα]
        · refine Finset.prod_congr rfl fun l hl ↦ ?_
          have hli : l ≠ i₀ := (Finset.mem_erase.mp hl).1
          refine Finset.prod_congr rfl fun β _ ↦ ?_
          simp [hli]
    _ = ∏ l : ι₁, ∏ β : ι₂, x l β ^ (e l β + if l = i₀ ∧ β = α₀ then 1 else 0) := by
        rw [Finset.mul_prod_erase Finset.univ
          (fun l : ι₁ ↦ ∏ β : ι₂, x l β ^ (e l β + if l = i₀ ∧ β = α₀ then 1 else 0))
          (Finset.mem_univ i₀)]

/-- **Non-negativity of the projected-inner-product monomial integral**
(equation `\label{integral}`, Section 2, lines 416–426): for every site `r : Fin N`, indices
`i ≠ r` and `j ≠ r`, and exponent matrix `m : Fin N → Fin N → ℕ`,
$$0 \le \int \bigl(\langle \sigma_i, \sigma_j \rangle - \langle \sigma_r, \sigma_i \rangle
\langle \sigma_r, \sigma_j \rangle\bigr) \prod_{l < k} \langle \sigma_l, \sigma_k \rangle^{m_{l,k}}
\, d\sigma_1 \cdots d\sigma_N.$$ -/
theorem integral_projOrth_mul_rotorMonomial_nonneg {d N : ℕ} (r : Fin N)
    {i j : Fin N} (_hi : i ≠ r) (_hj : j ≠ r) (m : Fin N → Fin N → ℕ) :
    0 ≤ ∫ σ : RotorConfig (d + 1) N,
      (⟪(σ i : EuclideanSpace ℝ (Fin (d + 1))), (σ j : EuclideanSpace ℝ (Fin (d + 1)))⟫ -
        ⟪(σ r : EuclideanSpace ℝ (Fin (d + 1))), (σ i : EuclideanSpace ℝ (Fin (d + 1)))⟫ *
          ⟪(σ r : EuclideanSpace ℝ (Fin (d + 1))), (σ j : EuclideanSpace ℝ (Fin (d + 1)))⟫) *
        rotorMonomial m σ ∂rotorProductMeasure (d + 1) N := by
  classical
  let E := EuclideanSpace ℝ (Fin (d + 1))
  let F : RotorConfig (d + 1) N → ℝ := fun σ ↦
    (⟪(σ i : E), (σ j : E)⟫ - ⟪(σ r : E), (σ i : E)⟫ * ⟪(σ r : E), (σ j : E)⟫) *
      rotorMonomial m σ
  have hF_cont : Continuous F := by
    have h1 : Continuous (fun σ : RotorConfig (d + 1) N ↦ ⟪(σ i : E), (σ j : E)⟫ -
        ⟪(σ r : E), (σ i : E)⟫ * ⟪(σ r : E), (σ j : E)⟫) := by fun_prop
    exact h1.mul (continuous_rotorMonomial m)
  have hF_rot : ∀ (R : E ≃ₗᵢ[ℝ] E) (σ : RotorConfig (d + 1) N),
      F (fun k ↦ sphereIsom R (σ k)) = F σ := by
    intro R σ
    have hinner : ∀ a b : Fin N,
        ⟪(sphereIsom R (σ a) : E), (sphereIsom R (σ b) : E)⟫ = ⟪(σ a : E), (σ b : E)⟫ :=
      fun a b ↦ R.inner_map_map (σ a : E) (σ b : E)
    have hmon : rotorMonomial m (fun k ↦ sphereIsom R (σ k)) = rotorMonomial m σ := by
      simp only [rotorMonomial_def]
      refine Finset.prod_congr rfl fun p _ ↦ ?_
      rw [hinner p.1 p.2]
    simp only [F, hinner, hmon]
  let μ₀ := rotorSphereMeasure (d + 1)
  let μ_rest := Measure.pi (fun _ : {k : Fin N // k ≠ r} ↦ rotorSphereMeasure (d + 1))
  let splitEquiv := Equiv.piSplitAt r (fun _ : Fin N ↦ RotorSphere (d + 1))
  have hsplit_mp : MeasurePreserving splitEquiv (rotorProductMeasure (d + 1) N) (μ₀.prod μ_rest) :=
    TauCeti.measurePreserving_piSplitAt (fun _ : Fin N ↦ rotorSphereMeasure (d + 1)) r
  have hsplit_symm_cont : Continuous splitEquiv.symm := by
    refine continuous_pi fun l ↦ ?_
    by_cases hl : l = r
    · subst hl
      have heq : (fun p : RotorSphere (d + 1) × ({k : Fin N // k ≠ l} → RotorSphere (d + 1)) ↦
          splitEquiv.symm p l) = Prod.fst := by
        ext p; simp [splitEquiv]
      rw [heq]; exact continuous_fst
    · have heq : (fun p : RotorSphere (d + 1) × ({k : Fin N // k ≠ r} → RotorSphere (d + 1)) ↦
          splitEquiv.symm p l) = fun p ↦ p.2 ⟨l, hl⟩ := by
        ext p; simp [splitEquiv, Equiv.piSplitAt_symm_apply, hl]
      rw [heq]; exact (continuous_apply _).comp continuous_snd
  have hF_prod_cont : Continuous (fun p : RotorSphere (d + 1) × ({k : Fin N // k ≠ r} →
      RotorSphere (d + 1)) ↦ F (splitEquiv.symm p)) := hF_cont.comp hsplit_symm_cont
  have hF_prod_int : Integrable (fun p : RotorSphere (d + 1) × ({k : Fin N // k ≠ r} →
      RotorSphere (d + 1)) ↦ F (splitEquiv.symm p)) (μ₀.prod μ_rest) := by
    obtain ⟨C, hC⟩ := (isCompact_univ (X := RotorSphere (d + 1) × ({k : Fin N // k ≠ r} →
      RotorSphere (d + 1)))).exists_bound_of_continuousOn hF_prod_cont.continuousOn
    exact Integrable.of_bound hF_prod_cont.aestronglyMeasurable C
      (Filter.Eventually.of_forall fun p ↦ hC p trivial)
  have hstep1 : ∫ σ : RotorConfig (d + 1) N, F σ ∂rotorProductMeasure (d + 1) N =
      ∫ u : RotorSphere (d + 1), ∫ ξ : {k : Fin N // k ≠ r} → RotorSphere (d + 1),
        F (splitEquiv.symm (u, ξ)) ∂μ_rest ∂μ₀ := by
    have hcomp : ∫ p : RotorSphere (d + 1) × ({k : Fin N // k ≠ r} → RotorSphere (d + 1)),
        F (splitEquiv.symm p) ∂(μ₀.prod μ_rest) =
        ∫ σ : RotorConfig (d + 1) N, F σ ∂rotorProductMeasure (d + 1) N := by
      rw [← hsplit_mp.map_eq, integral_map hsplit_mp.measurable.aemeasurable
        hF_prod_cont.aestronglyMeasurable]
      refine integral_congr_ae (Filter.Eventually.of_forall fun σ ↦ ?_)
      simp
    rw [← hcomp, MeasureTheory.integral_prod _ hF_prod_int]
  have hstep2 : ∀ u : RotorSphere (d + 1),
      ∫ ξ : {k : Fin N // k ≠ r} → RotorSphere (d + 1), F (splitEquiv.symm (u, ξ)) ∂μ_rest =
        ∫ ξ : {k : Fin N // k ≠ r} → RotorSphere (d + 1),
          F (splitEquiv.symm (poleSphere d, ξ)) ∂μ_rest := by
    intro u
    let R := householderToPole d u
    let ψ : ({k : Fin N // k ≠ r} → RotorSphere (d + 1)) →
        ({k : Fin N // k ≠ r} → RotorSphere (d + 1)) := fun ξ k ↦ sphereIsom R (ξ k)
    have hψ_mp : MeasurePreserving ψ μ_rest μ_rest := measurePreserving_pi_sphereIsom R
    have hrot_eq : ∀ ξ : {k : Fin N // k ≠ r} → RotorSphere (d + 1),
        F (splitEquiv.symm (poleSphere d, ψ ξ)) = F (splitEquiv.symm (u, ξ)) := by
      intro ξ
      have hcfg : splitEquiv.symm (poleSphere d, ψ ξ) =
          fun k ↦ sphereIsom R (splitEquiv.symm (u, ξ) k) := by
        funext k
        by_cases hk : k = r
        · subst hk
          simp only [splitEquiv, Equiv.piSplitAt_symm_apply, ↓reduceDIte]
          exact Subtype.ext (householderToPole_apply_self d u).symm
        · simp [splitEquiv, Equiv.piSplitAt_symm_apply, hk, ψ]
      rw [hcfg, hF_rot R]
    have hslice_cont : Continuous (fun ξ : {k : Fin N // k ≠ r} → RotorSphere (d + 1) ↦
        F (splitEquiv.symm (poleSphere d, ξ))) :=
      hF_prod_cont.comp (continuous_const.prodMk continuous_id)
    conv_rhs => rw [← hψ_mp.map_eq]
    rw [integral_map hψ_mp.measurable.aemeasurable hslice_cont.aestronglyMeasurable]
    simp_rw [hrot_eq]
  rw [hstep1]
  simp_rw [hstep2]
  rw [integral_const, probReal_univ, one_smul]
  obtain ⟨κ, _, w, a, hw, hexp⟩ := exists_coord_expansion_rotorMonomial (n := d + 1) m
  have hexpand : ∀ ξ : {k : Fin N // k ≠ r} → RotorSphere (d + 1),
      F (splitEquiv.symm (poleSphere d, ξ)) =
        ∑ α ∈ Finset.univ.erase (0 : Fin (d + 1)), ∑ k : κ,
          w k * ∏ l : Fin N, ∏ β : Fin (d + 1),
            ((splitEquiv.symm (poleSphere d, ξ) l : E).ofLp β) ^
              (a k l β + (if l = i ∧ β = α then 1 else 0) +
                (if l = j ∧ β = α then 1 else 0)) := by
    intro ξ
    set σ₀ := splitEquiv.symm (poleSphere d, ξ)
    have hσ₀r : (σ₀ r : E) = EuclideanSpace.single 0 1 := by
      have : σ₀ r = poleSphere d := by simp [σ₀, splitEquiv]
      rw [this]; rfl
    have hproj : ⟪(σ₀ i : E), (σ₀ j : E)⟫ -
        ⟪(σ₀ r : E), (σ₀ i : E)⟫ * ⟪(σ₀ r : E), (σ₀ j : E)⟫ =
        ∑ α ∈ Finset.univ.erase (0 : Fin (d + 1)),
          (σ₀ i : E).ofLp α * (σ₀ j : E).ofLp α := by
      have hri : ⟪(σ₀ r : E), (σ₀ i : E)⟫ = (σ₀ i : E).ofLp 0 := by
        rw [hσ₀r, EuclideanSpace.inner_single_left]; simp
      have hrj : ⟪(σ₀ r : E), (σ₀ j : E)⟫ = (σ₀ j : E).ofLp 0 := by
        rw [hσ₀r, EuclideanSpace.inner_single_left]; simp
      have hij : ⟪(σ₀ i : E), (σ₀ j : E)⟫ =
          (σ₀ i : E).ofLp 0 * (σ₀ j : E).ofLp 0 +
            ∑ α ∈ Finset.univ.erase (0 : Fin (d + 1)),
              (σ₀ i : E).ofLp α * (σ₀ j : E).ofLp α := by
        rw [PiLp.inner_apply,
          ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin (d + 1)))]
        simp only [RCLike.inner_apply, conj_trivial]
        rw [mul_comm ((σ₀ j : E).ofLp 0)]
        congr 1
        refine Finset.sum_congr rfl fun α _ ↦ mul_comm _ _
      rw [hij, hri, hrj]
      ring
    have hF_eq : F σ₀ =
        (∑ α ∈ Finset.univ.erase (0 : Fin (d + 1)), (σ₀ i : E).ofLp α * (σ₀ j : E).ofLp α) *
          (∑ k : κ, w k * ∏ l : Fin N, ∏ β : Fin (d + 1),
            ((σ₀ l : E).ofLp β) ^ a k l β) := by
      dsimp only [F]
      rw [hproj, hexp σ₀]
    rw [hF_eq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hpow_i := mul_prod_prod_pow_eq
      (fun (l : Fin N) (β : Fin (d + 1)) ↦ (σ₀ l : E).ofLp β) (a k) i α
    have hpow_j := mul_prod_prod_pow_eq
      (fun (l : Fin N) (β : Fin (d + 1)) ↦ (σ₀ l : E).ofLp β)
      (fun l β ↦ a k l β + if l = i ∧ β = α then 1 else 0) j α
    calc (σ₀ i : E).ofLp α * (σ₀ j : E).ofLp α *
          (w k * ∏ l : Fin N, ∏ β : Fin (d + 1), ((σ₀ l : E).ofLp β) ^ a k l β)
        = w k * ((σ₀ j : E).ofLp α * ((σ₀ i : E).ofLp α *
            ∏ l : Fin N, ∏ β : Fin (d + 1), ((σ₀ l : E).ofLp β) ^ a k l β)) := by ring
      _ = w k * ∏ l : Fin N, ∏ β : Fin (d + 1),
            ((σ₀ l : E).ofLp β) ^
              (a k l β + (if l = i ∧ β = α then 1 else 0) + (if l = j ∧ β = α then 1 else 0)) := by
          rw [hpow_i, hpow_j]
  have hint_term : ∀ (α : Fin (d + 1)) (k : κ),
      Integrable (fun ξ : {k : Fin N // k ≠ r} → RotorSphere (d + 1) ↦
        w k * ∏ l : Fin N, ∏ β : Fin (d + 1),
          ((splitEquiv.symm (poleSphere d, ξ) l : E).ofLp β) ^
            (a k l β + (if l = i ∧ β = α then 1 else 0) +
              (if l = j ∧ β = α then 1 else 0))) μ_rest := by
    intro α k
    have hcont_t : Continuous (fun ξ : {k : Fin N // k ≠ r} → RotorSphere (d + 1) ↦
        w k * ∏ l : Fin N, ∏ β : Fin (d + 1),
          ((splitEquiv.symm (poleSphere d, ξ) l : E).ofLp β) ^
            (a k l β + (if l = i ∧ β = α then 1 else 0) +
              (if l = j ∧ β = α then 1 else 0))) := by
      have hsplit_cont : Continuous (fun ξ : {k : Fin N // k ≠ r} → RotorSphere (d + 1) ↦
          splitEquiv.symm (poleSphere d, ξ)) :=
        hsplit_symm_cont.comp (continuous_const.prodMk continuous_id)
      fun_prop
    obtain ⟨C, hC⟩ := (isCompact_univ (X := {k : Fin N // k ≠ r} →
      RotorSphere (d + 1))).exists_bound_of_continuousOn hcont_t.continuousOn
    exact Integrable.of_bound hcont_t.aestronglyMeasurable C
      (Filter.Eventually.of_forall fun ξ ↦ hC ξ trivial)
  simp_rw [hexpand]
  rw [integral_finsetSum _ fun α _ ↦ integrable_finsetSum _ fun k _ ↦ hint_term α k]
  refine Finset.sum_nonneg fun α _ ↦ ?_
  rw [integral_finsetSum _ fun k _ ↦ hint_term α k]
  refine Finset.sum_nonneg fun k _ ↦ ?_
  rw [integral_const_mul]
  exact mul_nonneg (hw k) (integral_pole_coord_monomial_nonneg r _)

/-! ### 3. Multi-Site Spherical Gradient, Monomial Leibniz Rule, and Dirichlet Form -/

/-- Spherical gradient $\nabla_r f(\sigma) \in \mathbb{R}^{d+1}$ of a function
$f : (\mathbb{S}^d)^N \to \mathbb{R}$ with respect to the $r$-th rotor coordinate. -/
def siteSphereGrad (d N : ℕ) (r : Fin N) (f : RotorConfig (d + 1) N → ℝ)
    (σ : RotorConfig (d + 1) N) : EuclideanSpace ℝ (Fin (d + 1)) :=
  sphereGrad d (fun u ↦ f (Function.update σ r u)) (σ r)

/-- Definitional unfolding of `siteSphereGrad`. -/
theorem siteSphereGrad_def (d N : ℕ) (r : Fin N) (f : RotorConfig (d + 1) N → ℝ)
    (σ : RotorConfig (d + 1) N) :
    siteSphereGrad d N r f σ =
      sphereGrad d (fun u ↦ f (Function.update σ r u)) (σ r) :=
  rfl

@[simp]
theorem siteSphereGrad_const (d N : ℕ) (r : Fin N) (c : ℝ) (σ : RotorConfig (d + 1) N) :
    siteSphereGrad d N r (fun _ : RotorConfig (d + 1) N ↦ c) σ = 0 :=
  sphereGrad_const d c (σ r)

@[simp]
theorem siteSphereGrad_smul (d N : ℕ) (r : Fin N) (c : ℝ) (f : RotorConfig (d + 1) N → ℝ)
    (σ : RotorConfig (d + 1) N) :
    siteSphereGrad d N r (c • f) σ = c • siteSphereGrad d N r f σ :=
  sphereGrad_smul d c (fun u ↦ f (Function.update σ r u)) (σ r)

theorem siteSphereGrad_add (d N : ℕ) (r : Fin N) {f g : RotorConfig (d + 1) N → ℝ}
    (hf : ∀ σ, MDifferentiable (𝓡 d) 𝓘(ℝ) (fun u ↦ f (Function.update σ r u)))
    (hg : ∀ σ, MDifferentiable (𝓡 d) 𝓘(ℝ) (fun u ↦ g (Function.update σ r u)))
    (σ : RotorConfig (d + 1) N) :
    siteSphereGrad d N r (f + g) σ = siteSphereGrad d N r f σ + siteSphereGrad d N r g σ :=
  sphereGrad_add d (hf σ) (hg σ) (σ r)

theorem siteSphereGrad_finset_sum (d N : ℕ) (r : Fin N) {ι : Type*} (s : Finset ι)
    (f : ι → RotorConfig (d + 1) N → ℝ)
    (hf : ∀ k ∈ s, ∀ σ, MDifferentiable (𝓡 d) 𝓘(ℝ) (fun u ↦ f k (Function.update σ r u)))
    (σ : RotorConfig (d + 1) N) :
    siteSphereGrad d N r (fun τ ↦ ∑ k ∈ s, f k τ) σ =
      ∑ k ∈ s, siteSphereGrad d N r (f k) σ :=
  sphereGrad_finset_sum d s (fun k u ↦ f k (Function.update σ r u))
    (fun k hk ↦ hf k hk σ) (σ r)

private lemma mdifferentiable_inner_const_sphere (d : ℕ)
    (a : EuclideanSpace ℝ (Fin (d + 1))) :
    MDifferentiable (𝓡 d) 𝓘(ℝ)
      (fun u : RotorSphere (d + 1) ↦ ⟪a, (u : EuclideanSpace ℝ (Fin (d + 1)))⟫) :=
  ((innerSL ℝ a).contDiff.contMDiff.comp contMDiff_coe_sphere).mdifferentiable one_ne_zero

private lemma mdifferentiable_rotorMonomial_slice {d N : ℕ} (r : Fin N)
    (m : Fin N → Fin N → ℕ) (σ : RotorConfig (d + 1) N) :
    MDifferentiable (𝓡 d) 𝓘(ℝ) (fun u : RotorSphere (d + 1) ↦
      rotorMonomial m (Function.update σ r u)) := by
  classical
  let E := EuclideanSpace ℝ (Fin (d + 1))
  let E_pairs := Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2)
  refine mdifferentiable_finset_prod d E_pairs
    (fun p u ↦ ⟪(Function.update σ r u p.1 : E), (Function.update σ r u p.2 : E)⟫ ^ m p.1 p.2)
    (fun p hp ↦ ?_)
  have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
  intro u
  have hfactor : MDifferentiable (𝓡 d) 𝓘(ℝ) (fun v : RotorSphere (d + 1) ↦
      ⟪(Function.update σ r v p.1 : E), (Function.update σ r v p.2 : E)⟫) := by
    by_cases hp1 : p.1 = r
    · have hp2 : p.2 ≠ r := by omega
      have hf_eq : (fun v : RotorSphere (d + 1) ↦
          ⟪(Function.update σ r v p.1 : E), (Function.update σ r v p.2 : E)⟫) =
          fun v : RotorSphere (d + 1) ↦ ⟪(σ p.2 : E), (v : E)⟫ := by
        ext v; simp [hp1, Function.update_of_ne hp2, real_inner_comm]
      rw [hf_eq]
      exact mdifferentiable_inner_const_sphere d _
    · by_cases hp2 : p.2 = r
      · have hf_eq : (fun v : RotorSphere (d + 1) ↦
            ⟪(Function.update σ r v p.1 : E), (Function.update σ r v p.2 : E)⟫) =
            fun v : RotorSphere (d + 1) ↦ ⟪(σ p.1 : E), (v : E)⟫ := by
          ext v; simp [hp2, Function.update_of_ne hp1]
        rw [hf_eq]
        exact mdifferentiable_inner_const_sphere d _
      · have hf_eq : (fun v : RotorSphere (d + 1) ↦
            ⟪(Function.update σ r v p.1 : E), (Function.update σ r v p.2 : E)⟫) =
            fun _ : RotorSphere (d + 1) ↦ ⟪(σ p.1 : E), (σ p.2 : E)⟫ := by
          ext v; simp [Function.update_of_ne hp1, Function.update_of_ne hp2]
        rw [hf_eq]
        exact mdifferentiable_const
  exact (hfactor u).pow (m p.1 p.2)

/-- Exponent matrix obtained by decrementing the edge `p = (p.1, p.2)` by `1`. -/
def decEdge {N : ℕ} (m : Fin N → Fin N → ℕ) (p : Fin N × Fin N) : Fin N → Fin N → ℕ :=
  fun a b ↦ if a = p.1 ∧ b = p.2 then m p.1 p.2 - 1 else m a b

/-- The endpoint of an edge `p` incident to site `r` opposite to `r`. -/
def otherEndpoint {N : ℕ} (r : Fin N) (p : Fin N × Fin N) : Fin N :=
  if p.1 = r then p.2 else p.1

private lemma otherEndpoint_ne {N : ℕ} {r : Fin N} {p : Fin N × Fin N}
    (hlt : p.1 < p.2) (hmem : p.1 = r ∨ p.2 = r) :
    otherEndpoint r p ≠ r := by
  unfold otherEndpoint
  rcases hmem with h1 | h2
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h)]; omega
  · have h1 : p.1 ≠ r := by omega
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1)]; exact h1

/-- **Leibniz rule for `siteSphereGrad` on pair-inner-product monomials**:
$$\nabla_r \prod_{i < j} \langle \sigma_i, \sigma_j \rangle^{m_{i,j}}
= \sum_{\substack{p = (p_1, p_2) \\ p_1 < p_2,\, r \in \{p_1, p_2\}}}
m_{p_1, p_2} \, \text{rotorMonomial}(\text{decEdge}(m, p))(\sigma) \,
\nabla_{\sigma_r} \langle \sigma_r, \sigma_{\text{other}(r, p)} \rangle.$$ -/
theorem siteSphereGrad_rotorMonomial {d N : ℕ} (r : Fin N)
    (m : Fin N → Fin N → ℕ) (σ : RotorConfig (d + 1) N) :
    siteSphereGrad d N r (rotorMonomial m) σ =
      ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2 ∧ (p.1 = r ∨ p.2 = r)),
        ((m p.1 p.2 : ℝ) * rotorMonomial (decEdge m p) σ) •
          sphereGrad d (fun u : RotorSphere (d + 1) ↦
            ⟪(u : EuclideanSpace ℝ (Fin (d + 1))),
              (σ (otherEndpoint r p) : EuclideanSpace ℝ (Fin (d + 1)))⟫) (σ r) := by
  classical
  let E := EuclideanSpace ℝ (Fin (d + 1))
  let E_pairs := Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2)
  let factor (p : Fin N × Fin N) (u : RotorSphere (d + 1)) : ℝ :=
    ⟪(Function.update σ r u p.1 : E), (Function.update σ r u p.2 : E)⟫ ^ m p.1 p.2
  have hfactor_eq_of_mem {p : Fin N × Fin N} (hp : p ∈ E_pairs) (hmem : p.1 = r ∨ p.2 = r) :
      factor p = fun u : RotorSphere (d + 1) ↦
        ⟪(u : E), (σ (otherEndpoint r p) : E)⟫ ^ m p.1 p.2 := by
    have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    ext u
    dsimp only [factor, otherEndpoint]
    rcases hmem with h1 | h2
    · have h2ne : p.2 ≠ r := by omega
      simp [h1, Function.update_of_ne h2ne]
    · have h1ne : p.1 ≠ r := by omega
      simp [h2, h1ne, real_inner_comm]
  have hfactor_const_of_not_mem {p : Fin N × Fin N} (hnot : ¬(p.1 = r ∨ p.2 = r)) :
      factor p = fun _ ↦ ⟪(σ p.1 : E), (σ p.2 : E)⟫ ^ m p.1 p.2 := by
    push Not at hnot
    ext u
    simp [factor, Function.update_of_ne hnot.1, Function.update_of_ne hnot.2]
  have hfactor_md {p : Fin N × Fin N} (hp : p ∈ E_pairs) :
      MDifferentiable (𝓡 d) 𝓘(ℝ) (factor p) := by
    by_cases hmem : p.1 = r ∨ p.2 = r
    · rw [hfactor_eq_of_mem hp hmem]
      intro u
      have hlin : MDifferentiable (𝓡 d) 𝓘(ℝ)
          (fun v : RotorSphere (d + 1) ↦ ⟪(v : E), (σ (otherEndpoint r p) : E)⟫) := by
        have heq : (fun v : RotorSphere (d + 1) ↦ ⟪(v : E), (σ (otherEndpoint r p) : E)⟫) =
            fun v : RotorSphere (d + 1) ↦ ⟪(σ (otherEndpoint r p) : E), (v : E)⟫ :=
          funext fun v ↦ real_inner_comm _ _
        rw [heq]
        exact mdifferentiable_inner_const_sphere d _
      exact (hlin u).pow (m p.1 p.2)
    · rw [hfactor_const_of_not_mem hmem]
      exact mdifferentiable_const
  rw [siteSphereGrad_def]
  have hmon_slice : (fun u ↦ rotorMonomial m (Function.update σ r u)) =
      fun u ↦ ∏ p ∈ E_pairs, factor p u := rfl
  rw [hmon_slice, sphereGrad_finset_prod d E_pairs factor (fun p hp ↦ hfactor_md hp) (σ r)]
  have hfilter : Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2 ∧ (p.1 = r ∨ p.2 = r)) =
      E_pairs.filter (fun p : Fin N × Fin N ↦ p.1 = r ∨ p.2 = r) := by
    ext p; simp [E_pairs]
  rw [hfilter]
  conv_rhs => rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  split_ifs with hmem
  · have hlin : MDifferentiable (𝓡 d) 𝓘(ℝ)
        (fun u : RotorSphere (d + 1) ↦ ⟪(u : E), (σ (otherEndpoint r p) : E)⟫) := by
      have heq : (fun u : RotorSphere (d + 1) ↦ ⟪(u : E), (σ (otherEndpoint r p) : E)⟫) =
          fun u : RotorSphere (d + 1) ↦ ⟪(σ (otherEndpoint r p) : E), (u : E)⟫ :=
        funext fun u ↦ real_inner_comm _ _
      rw [heq]
      exact mdifferentiable_inner_const_sphere d _
    rw [hfactor_eq_of_mem hp hmem, sphereGrad_pow d hlin (m p.1 p.2) (σ r), smul_smul]
    congr 1
    by_cases hm0 : m p.1 p.2 = 0
    · simp [hm0]
    · have hother_val : (σ r : E) = (σ p.1 : E) ∧ (σ (otherEndpoint r p) : E) = (σ p.2 : E) ∨
          (σ r : E) = (σ p.2 : E) ∧ (σ (otherEndpoint r p) : E) = (σ p.1 : E) := by
        have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
        unfold otherEndpoint
        rcases hmem with h1 | h2
        · left; rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h), h1]; exact ⟨rfl, rfl⟩
        · right; have h1 : p.1 ≠ r := by omega
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1), h2]; exact ⟨rfl, rfl⟩
      have hinner_p : ⟪(σ r : E), (σ (otherEndpoint r p) : E)⟫ = ⟪(σ p.1 : E), (σ p.2 : E)⟫ := by
        rcases hother_val with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2]
        · rw [h1, h2, real_inner_comm]
      have herase_prod : (∏ l ∈ E_pairs.erase p, factor l (σ r)) =
          ∏ l ∈ E_pairs.erase p, ⟪(σ l.1 : E), (σ l.2 : E)⟫ ^ m l.1 l.2 := by
        refine Finset.prod_congr rfl fun l _ ↦ ?_
        simp [factor]
      have hdec_prod : rotorMonomial (decEdge m p) σ =
          ⟪(σ p.1 : E), (σ p.2 : E)⟫ ^ (m p.1 p.2 - 1) *
            ∏ l ∈ E_pairs.erase p, ⟪(σ l.1 : E), (σ l.2 : E)⟫ ^ m l.1 l.2 := by
        rw [rotorMonomial_def, ← Finset.mul_prod_erase E_pairs _ hp]
        congr 1
        · simp [decEdge]
        · refine Finset.prod_congr rfl fun l hl ↦ ?_
          have hlp : l ≠ p := (Finset.mem_erase.mp hl).1
          have hnot_eq : ¬(l.1 = p.1 ∧ l.2 = p.2) := fun h ↦ hlp (Prod.ext h.1 h.2)
          simp [decEdge, hnot_eq]
      rw [hinner_p, herase_prod, hdec_prod]
      ring
  · rw [hfactor_const_of_not_mem hmem, sphereGrad_const, smul_zero]

private theorem integral_inner_siteSphereGrad_rotorMonomial_nonneg {d N : ℕ} (r : Fin N)
    (m₁ m₂ : Fin N → Fin N → ℕ) :
    0 ≤ ∫ σ : RotorConfig (d + 1) N,
      ⟪siteSphereGrad d N r (rotorMonomial m₁) σ,
        siteSphereGrad d N r (rotorMonomial m₂) σ⟫
      ∂rotorProductMeasure (d + 1) N := by
  classical
  let E := EuclideanSpace ℝ (Fin (d + 1))
  let Er := Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2 ∧ (p.1 = r ∨ p.2 = r))
  have hexp : ∀ σ : RotorConfig (d + 1) N,
      ⟪siteSphereGrad d N r (rotorMonomial m₁) σ,
        siteSphereGrad d N r (rotorMonomial m₂) σ⟫ =
        ∑ p ∈ Er, ∑ q ∈ Er,
          ((m₁ p.1 p.2 : ℝ) * (m₂ q.1 q.2 : ℝ)) *
            ((⟪(σ (otherEndpoint r p) : E), (σ (otherEndpoint r q) : E)⟫ -
                ⟪(σ r : E), (σ (otherEndpoint r p) : E)⟫ *
                  ⟪(σ r : E), (σ (otherEndpoint r q) : E)⟫) *
              rotorMonomial (decEdge m₁ p + decEdge m₂ q) σ) := by
    intro σ
    rw [siteSphereGrad_rotorMonomial (m := m₁), siteSphereGrad_rotorMonomial (m := m₂),
      sum_inner]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [real_inner_smul_left, real_inner_smul_right, inner_sphereGrad_inner_eq, rotorMonomial_add]
    ring
  have hint_pq : ∀ p q : Fin N × Fin N,
      Integrable (fun σ : RotorConfig (d + 1) N ↦
        ((m₁ p.1 p.2 : ℝ) * (m₂ q.1 q.2 : ℝ)) *
          ((⟪(σ (otherEndpoint r p) : E), (σ (otherEndpoint r q) : E)⟫ -
              ⟪(σ r : E), (σ (otherEndpoint r p) : E)⟫ *
                ⟪(σ r : E), (σ (otherEndpoint r q) : E)⟫) *
            rotorMonomial (decEdge m₁ p + decEdge m₂ q) σ))
        (rotorProductMeasure (d + 1) N) := by
    intro p q
    refine integrable_of_continuous_rotorConfig ?_
    have hcont_mon : Continuous (rotorMonomial (n := d + 1) (decEdge m₁ p + decEdge m₂ q)) :=
      continuous_rotorMonomial _
    fun_prop
  simp_rw [hexp]
  rw [integral_finsetSum _ fun p _ ↦ integrable_finsetSum _ fun q _ ↦ hint_pq p q]
  refine Finset.sum_nonneg fun p hp ↦ ?_
  rw [integral_finsetSum _ fun q _ ↦ hint_pq p q]
  refine Finset.sum_nonneg fun q hq ↦ ?_
  rw [integral_const_mul]
  have hp_mem := Finset.mem_filter.mp hp
  have hq_mem := Finset.mem_filter.mp hq
  refine mul_nonneg (by positivity) ?_
  exact integral_projOrth_mul_rotorMonomial_nonneg r
    (otherEndpoint_ne hp_mem.2.1 hp_mem.2.2)
    (otherEndpoint_ne hq_mem.2.1 hq_mem.2.2)
    (decEdge m₁ p + decEdge m₂ q)

private lemma continuous_finset_sum_of_mem {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [AddCommMonoid β] [ContinuousAdd β] {ι : Type*} (s : Finset ι)
    (f : ι → α → β) (hf : ∀ k ∈ s, Continuous (f k)) :
    Continuous (fun x ↦ ∑ k ∈ s, f k x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a t ha ih =>
    have heq : (fun x ↦ ∑ k ∈ insert a t, f k x) = f a + fun x ↦ ∑ k ∈ t, f k x := by
      ext x; simp [Finset.sum_insert ha]
    rw [heq]
    exact (hf a (mem_insert_self a t)).add (ih fun k hk ↦ hf k (mem_insert_of_mem hk))

private lemma continuous_siteSphereGrad_rotorMonomial {d N : ℕ} (r : Fin N)
    (m : Fin N → Fin N → ℕ) :
    Continuous (siteSphereGrad d N r (rotorMonomial m)) := by
  classical
  let E := EuclideanSpace ℝ (Fin (d + 1))
  let Er := Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2 ∧ (p.1 = r ∨ p.2 = r))
  have heq : siteSphereGrad d N r (rotorMonomial m) = fun σ : RotorConfig (d + 1) N ↦
      ∑ p ∈ Er,
        ((m p.1 p.2 : ℝ) * rotorMonomial (decEdge m p) σ) •
          ((σ (otherEndpoint r p) : E) -
            ⟪(σ (otherEndpoint r p) : E), (σ r : E)⟫ • (σ r : E)) := by
    funext σ
    rw [siteSphereGrad_rotorMonomial]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [sphereGrad_inner_left_eq]
  rw [heq]
  refine continuous_finset_sum_of_mem Er _ fun p _ ↦ ?_
  have hmon_c : Continuous (rotorMonomial (n := d + 1) (decEdge m p)) :=
    continuous_rotorMonomial _
  fun_prop

/-- **Non-negativity of the Dirichlet form on the cone $\mathcal{E}$** (Section 2, line 412):
for all $f, h \in \mathcal{E}$,
$$0 \le \int_{(\mathbb{S}^d)^N} \sum_{r=1}^N \langle \nabla_r f(\sigma), \nabla_r h(\sigma) \rangle
\, d\sigma_1 \cdots d\sigma_N.$$ -/
theorem dirichletForm_rotorCone_nonneg (d N : ℕ)
    {f h : RotorConfig (d + 1) N → ℝ}
    (hf : f ∈ RotorCone (d + 1) N) (hh : h ∈ RotorCone (d + 1) N) :
    0 ≤ ∫ σ : RotorConfig (d + 1) N,
      ∑ r : Fin N, ⟪siteSphereGrad d N r f σ, siteSphereGrad d N r h σ⟫
      ∂rotorProductMeasure (d + 1) N := by
  classical
  obtain ⟨ι₁, _, c₁, m₁, hc₁, hfeq⟩ := hf
  obtain ⟨ι₂, _, c₂, m₂, hc₂, hheq⟩ := hh
  have hf_fun : f = fun σ ↦ ∑ k₁ : ι₁, c₁ k₁ * rotorMonomial (m₁ k₁) σ := funext hfeq
  have hh_fun : h = fun σ ↦ ∑ k₂ : ι₂, c₂ k₂ * rotorMonomial (m₂ k₂) σ := funext hheq
  have hgrad_f : ∀ (r : Fin N) (σ : RotorConfig (d + 1) N),
      siteSphereGrad d N r f σ =
        ∑ k₁ : ι₁, c₁ k₁ • siteSphereGrad d N r (rotorMonomial (m₁ k₁)) σ := by
    intro r σ
    rw [hf_fun, siteSphereGrad_finset_sum d N r Finset.univ
      (fun k₁ τ ↦ c₁ k₁ * rotorMonomial (m₁ k₁) τ)
      (fun k₁ _ τ ↦ (mdifferentiable_rotorMonomial_slice r (m₁ k₁) τ).const_smul (c₁ k₁))]
    refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
    exact siteSphereGrad_smul d N r (c₁ k₁) (rotorMonomial (m₁ k₁)) σ
  have hgrad_h : ∀ (r : Fin N) (σ : RotorConfig (d + 1) N),
      siteSphereGrad d N r h σ =
        ∑ k₂ : ι₂, c₂ k₂ • siteSphereGrad d N r (rotorMonomial (m₂ k₂)) σ := by
    intro r σ
    rw [hh_fun, siteSphereGrad_finset_sum d N r Finset.univ
      (fun k₂ τ ↦ c₂ k₂ * rotorMonomial (m₂ k₂) τ)
      (fun k₂ _ τ ↦ (mdifferentiable_rotorMonomial_slice r (m₂ k₂) τ).const_smul (c₂ k₂))]
    refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
    exact siteSphereGrad_smul d N r (c₂ k₂) (rotorMonomial (m₂ k₂)) σ
  have hexp : ∀ σ : RotorConfig (d + 1) N,
      ∑ r : Fin N, ⟪siteSphereGrad d N r f σ, siteSphereGrad d N r h σ⟫ =
        ∑ r : Fin N, ∑ k₁ : ι₁, ∑ k₂ : ι₂,
          (c₁ k₁ * c₂ k₂) *
            ⟪siteSphereGrad d N r (rotorMonomial (m₁ k₁)) σ,
              siteSphereGrad d N r (rotorMonomial (m₂ k₂)) σ⟫ := by
    intro σ
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [hgrad_f r σ, hgrad_h r σ, sum_inner]
    refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
    rw [real_inner_smul_left, real_inner_smul_right, mul_assoc]
  have hint_term : ∀ (r : Fin N) (k₁ : ι₁) (k₂ : ι₂),
      Integrable (fun σ : RotorConfig (d + 1) N ↦
        (c₁ k₁ * c₂ k₂) *
          ⟪siteSphereGrad d N r (rotorMonomial (m₁ k₁)) σ,
            siteSphereGrad d N r (rotorMonomial (m₂ k₂)) σ⟫)
        (rotorProductMeasure (d + 1) N) := by
    intro r k₁ k₂
    refine integrable_of_continuous_rotorConfig ?_
    exact continuous_const.mul ((continuous_siteSphereGrad_rotorMonomial r (m₁ k₁)).inner
      (continuous_siteSphereGrad_rotorMonomial r (m₂ k₂)))
  simp_rw [hexp]
  rw [integral_finsetSum _ fun r _ ↦
    integrable_finsetSum _ fun k₁ _ ↦
      integrable_finsetSum _ fun k₂ _ ↦ hint_term r k₁ k₂]
  refine Finset.sum_nonneg fun r _ ↦ ?_
  rw [integral_finsetSum _ fun k₁ _ ↦
    integrable_finsetSum _ fun k₂ _ ↦ hint_term r k₁ k₂]
  refine Finset.sum_nonneg fun k₁ _ ↦ ?_
  rw [integral_finsetSum _ fun k₂ _ ↦ hint_term r k₁ k₂]
  refine Finset.sum_nonneg fun k₂ _ ↦ ?_
  rw [integral_const_mul]
  exact mul_nonneg (mul_nonneg (hc₁ k₁) (hc₂ k₂))
    (integral_inner_siteSphereGrad_rotorMonomial_nonneg r (m₁ k₁) (m₂ k₂))

/-! ### 4. Single-Site Green's First Identity on $\mathbb{S}^d$ -/

/-- **Single-site integration by parts (Green's first identity) on $\mathbb{S}^d$**
(Section 2, line 411): for smooth functions $f, h : \mathbb{S}^d \to \mathbb{R}$,
$$\int_{\mathbb{S}^d} \langle \nabla_{\mathbb{S}^d} f(u), \nabla_{\mathbb{S}^d} h(u) \rangle
\, d\sigma(u) = -\int_{\mathbb{S}^d} (\Delta_{\mathbb{S}^d} f)(u) \, h(u) \, d\sigma(u).$$ -/
theorem integral_inner_sphereGrad_eq_neg_integral_mul_laplaceBeltrami
    (d : ℕ) {f h : RotorSphere (d + 1) → ℝ}
    (hf : ContMDiff (𝓡 d) 𝓘(ℝ) 2 f) (hh : ContMDiff (𝓡 d) 𝓘(ℝ) 1 h) :
    ∫ u : RotorSphere (d + 1), ⟪sphereGrad d f u, sphereGrad d h u⟫
        ∂rotorSphereMeasure (d + 1) =
      -∫ u : RotorSphere (d + 1),
        TauCeti.Manifold.laplaceBeltrami (𝓡 d) f u * h u
        ∂rotorSphereMeasure (d + 1) := by
  have hgreen := TauCeti.Manifold.integral_mul_laplaceBeltrami (I := 𝓡 d)
    hh (HasCompactSupport.of_compactSpace h) hf
  have hmeas : rotorSphereMeasure (d + 1) =
      ((volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere Set.univ)⁻¹ •
        TauCeti.riemannianVolume (𝓡 d) (RotorSphere (d + 1)) := by
    rw [rotorSphereMeasure_def, TauCeti.Probability.uniformSphereMeasure_def,
      TauCeti.riemannianVolume_sphere_eq_toSphere]
  rw [hmeas, integral_smul_measure, integral_smul_measure]
  have hlhs : ∫ u : RotorSphere (d + 1), ⟪sphereGrad d f u, sphereGrad d h u⟫
      ∂TauCeti.riemannianVolume (𝓡 d) (RotorSphere (d + 1)) =
      ∫ u : RotorSphere (d + 1),
        inner ℝ (TauCeti.Manifold.mgradient (𝓡 d) h u)
          (TauCeti.Manifold.mgradient (𝓡 d) f u)
        ∂TauCeti.riemannianVolume (𝓡 d) (RotorSphere (d + 1)) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
    dsimp only
    rw [inner_sphereGrad_eq, real_inner_comm]
  have hrhs : ∫ u : RotorSphere (d + 1),
      TauCeti.Manifold.laplaceBeltrami (𝓡 d) f u * h u
      ∂TauCeti.riemannianVolume (𝓡 d) (RotorSphere (d + 1)) =
      ∫ u : RotorSphere (d + 1),
        h u * TauCeti.Manifold.laplaceBeltrami (𝓡 d) f u
        ∂TauCeti.riemannianVolume (𝓡 d) (RotorSphere (d + 1)) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ mul_comm _ _)
  rw [hlhs, hrhs, hgreen]
  ring

end Papers.arxiv_2209_11850
end
