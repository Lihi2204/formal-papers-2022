module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: V. Manuilov,
"Inverse semigroups of metrics on doubles related to certain subsets",
arXiv:2212.01863 (v1), https://arxiv.org/abs/2212.01863. Original paper
copyright (c) 2022 V. Manuilov, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied.
See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2212_01863.GeodesicRay

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic

/-!
# Geodesic Rays, Angles, and Partial Sphere Isometries on $\mathbb{R}^n$

Formalization of the first half of Section 5 of V. Manuilov, *Inverse semigroups
of metrics on doubles related to certain subsets* (`arXiv:2212.01863v1`, standard Lean axioms):

- Identification of geodesic rays starting at $0 \in \mathbb{R}^n$ and the visual boundary
  $\partial \mathbb{R}^n$ with the unit sphere $\mathbb{S}^{n-1}$.
- Lemma 5.1: preservation of spherical distance and inner product between
  unit-speed geodesic rays under the action of $s \in M(\mathbb{R}^n)_r$.
- Extension of partial sphere isometries on $\mathbb{S}^{n-1}$ to orthogonal operators in $O(n)$,
  and construction of the inverse semigroup $PI(\mathbb{S}^{n-1})$ of partial orthogonal
  isometries with $F_\sigma$ domains.
- Construction of the forward semigroup homomorphism
  $\psi : M(\mathbb{R}^n)_r \to PI(\mathbb{S}^{n-1})$ (Theorem 5.2).

## Main declarations

- `Papers.arxiv_2212_01863.geodesicRay_euclidean_apply`,
  `Papers.arxiv_2212_01863.uniqueRayRepresentatives_euclidean`,
  `Papers.arxiv_2212_01863.euclideanVisualBoundaryHomeomorph`: ray formula, uniqueness of ray
  representatives, and homeomorphism $\partial \mathbb{R}^n \simeq_t \mathbb{S}^{n-1}$.
- `Papers.arxiv_2212_01863.dist_sphere_eq_of_rayDoubleMetricSemigroup`,
  `inner_sphere_eq_of_rayDoubleMetricSemigroup`: Lemma 5.1 proving equality of spherical
  distances and angles.
- `Papers.arxiv_2212_01863.IsFσSubset`,
  `Papers.arxiv_2212_01863.exists_linearIsometryEquiv_of_isometryOn_sphere`,
  `Papers.arxiv_2212_01863.PartialSphereIsometry`: $F_\sigma$ subsets, orthogonal extension,
  and the inverse semigroup $PI(\mathbb{S}^{n-1})$.
- `Papers.arxiv_2212_01863.euclideanRayForwardHom`: forward homomorphism
  $\psi : M(\mathbb{R}^n)_r \to PI(\mathbb{S}^{n-1})$.

## Source correspondence

- `main.tex`, Section 5 (`\label{Rn}`, lines 346–380, including
  Lemma 5.1 `\label{angle}`).
-/

public section

namespace Papers.arxiv_2212_01863

/-! ### 1. Geodesic Rays and Visual Boundary of $\mathbb{R}^n$ -/

section EuclideanVisualBoundary

/-- Every unit-speed geodesic ray in $\mathbb{R}^n$ starting at $0$ is a radial ray
$t \mapsto t \cdot r(1)$. -/
theorem geodesicRay_euclidean_apply (n : ℕ)
    (r : Metric.GeodesicRay (0 : EuclideanSpace ℝ (Fin n))) (t : Set.Ici (0 : ℝ)) :
    r t = (t : ℝ) • r ⟨1, zero_le_one⟩ := by
  let u : EuclideanSpace ℝ (Fin n) := r ⟨1, zero_le_one⟩
  have hu : ‖u‖ = 1 := by simpa [u, dist_zero_right] using r.dist_apply_base ⟨1, zero_le_one⟩
  let r₀ : Metric.GeodesicRay (0 : EuclideanSpace ℝ (Fin n)) :=
    ⟨⟨fun s : Set.Ici (0 : ℝ) ↦ (s : ℝ) • u, continuous_subtype_val.smul continuous_const⟩,
      by simp, fun a b ↦ by
        dsimp only [ContinuousMap.coe_mk]
        rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs, hu, mul_one]⟩
  exact (DFunLike.congr_fun
    (Metric.GeodesicRay.ext_one (show r₀ ⟨1, zero_le_one⟩ = r ⟨1, zero_le_one⟩ by
      dsimp only [r₀, ContinuousMap.coe_mk, u]; exact one_smul ℝ (r ⟨1, zero_le_one⟩))) t).symm

/-- Evaluation of `Metric.GeodesicRay.ofSphere 0 v` at time $t \ge 0$ in $\mathbb{R}^n$. -/
@[simp]
theorem ofSphere_euclidean_apply (n : ℕ)
    (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) (t : Set.Ici (0 : ℝ)) :
    Metric.GeodesicRay.ofSphere (0 : EuclideanSpace ℝ (Fin n)) v t = (t : ℝ) • v.1 := by
  rw [geodesicRay_euclidean_apply, Metric.GeodesicRay.ofSphere_apply_one]

/-- Every asymptotic equivalence class in $\partial \mathbb{R}^n$ is represented by a unique
unit-speed geodesic ray starting at $0$. -/
theorem uniqueRayRepresentatives_euclidean (n : ℕ) :
    UniqueRayRepresentatives (EuclideanSpace ℝ (Fin n)) 0 := by
  intro r₁ r₂ ⟨C, hC, hbd⟩
  apply Metric.GeodesicRay.ext_one; by_contra hne
  have hd_pos : 0 < dist (r₁ ⟨1, zero_le_one⟩) (r₂ ⟨1, zero_le_one⟩) := dist_pos.mpr hne
  let R : ℝ := C / dist (r₁ ⟨1, zero_le_one⟩) (r₂ ⟨1, zero_le_one⟩) + 1
  have hR : 0 ≤ R := by positivity
  have hlt := hbd ⟨R, hR⟩
  rw [geodesicRay_euclidean_apply n r₁, geodesicRay_euclidean_apply n r₂,
    dist_smul₀, Real.norm_eq_abs, abs_of_nonneg hR] at hlt
  have hval : R * dist (r₁ ⟨1, zero_le_one⟩) (r₂ ⟨1, zero_le_one⟩) =
      C + dist (r₁ ⟨1, zero_le_one⟩) (r₂ ⟨1, zero_le_one⟩) := by
    dsimp [R]; field_simp [hd_pos.ne']
  linarith

/-- Canonical homeomorphism $\partial \mathbb{R}^n \simeq_t \mathbb{S}^{n-1}$ identifying the
visual boundary of $\mathbb{R}^n$ with the unit sphere. -/
@[expose] noncomputable def euclideanVisualBoundaryHomeomorph (n : ℕ) :
    VisualBoundary (EuclideanSpace ℝ (Fin n)) 0 ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
  (visualBoundaryHomeomorphOfUnique (EuclideanSpace ℝ (Fin n)) 0
    (uniqueRayRepresentatives_euclidean n)).symm.trans
    (Metric.GeodesicRay.evalOneHomeomorph (0 : EuclideanSpace ℝ (Fin n)))

/-- Forward evaluation of `euclideanVisualBoundaryHomeomorph` on a ray class $[r]$. -/
@[simp]
theorem euclideanVisualBoundaryHomeomorph_apply (n : ℕ)
    (r : Metric.GeodesicRay (0 : EuclideanSpace ℝ (Fin n))) :
    (euclideanVisualBoundaryHomeomorph n (visualBoundaryMk 0 r) :
      EuclideanSpace ℝ (Fin n)) = r ⟨1, zero_le_one⟩ := rfl

/-- Inverse evaluation of `euclideanVisualBoundaryHomeomorph` on a unit vector
$v \in \mathbb{S}^{n-1}$. -/
@[simp]
theorem euclideanVisualBoundaryHomeomorph_symm_apply (n : ℕ)
    (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    (euclideanVisualBoundaryHomeomorph n).symm v =
      visualBoundaryMk 0 (Metric.GeodesicRay.ofSphere 0 v) := rfl

end EuclideanVisualBoundary

/-! ### 2. Lemma 5.1: Preservation of Spherical Distance and Angles -/

section Lemma51

private lemma rayIdempotentFamily_eq_subsetFamily_euclidean (n : ℕ) :
    rayIdempotentFamily (EuclideanSpace ℝ (Fin n)) 0 =
      subsetFamily (Set.range fun r : Metric.GeodesicRay (0 : EuclideanSpace ℝ (Fin n)) ↦
        (r : Set.Ici (0 : ℝ) → EuclideanSpace ℝ (Fin n))) := by
  ext e; rw [mem_rayIdempotentFamily_iff, mem_subsetFamily_iff]
  exact ⟨fun ⟨r, hr⟩ ↦ ⟨_, ⟨r, rfl⟩, Set.range_nonempty r, hr.symm⟩,
    fun ⟨_, ⟨r, rfl⟩, _, hr⟩ ↦ ⟨r, hr.symm⟩⟩

private lemma exists_cross_smul_lt_of_ray_action {n : ℕ}
    {s : RayDoubleMetricSubsemigroup (EuclideanSpace ℝ (Fin n)) 0}
    {ρ : CompatibleDoubleMetric (EuclideanSpace ℝ (Fin n))}
    (hρ : Quotient.mk (doubleCoarseSetoid (EuclideanSpace ℝ (Fin n))) ρ = s.1)
    {r t : Metric.GeodesicRay (0 : EuclideanSpace ℝ (Fin n))}
    (hne : raySubsetDoubleMetricClass 0 r * star s.1 * s.1 ≠ 0)
    (hse : s.1 * raySubsetDoubleMetricClass 0 r = raySubsetDoubleMetricClass 0 t * s.1)
    (hfs : raySubsetDoubleMetricClass 0 t * s.1 * star s.1 = raySubsetDoubleMetricClass 0 t) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ R : ℝ, 0 ≤ R →
      ρ.cross (R • r ⟨1, zero_le_one⟩) (R • t ⟨1, zero_le_one⟩) < C' := by
  classical
  let E := EuclideanSpace ℝ (Fin n)
  let Ψ : Set (Set.Ici (0 : ℝ) → E) :=
    Set.range fun r' : Metric.GeodesicRay (0 : E) ↦ (r' : Set.Ici (0 : ℝ) → E)
  have hΦ : IsIdempotentFamily (subsetFamily Ψ) := by
    rw [← rayIdempotentFamily_eq_subsetFamily_euclidean]
    exact isIdempotentFamily_rayIdempotentFamily E 0
  have hsΦ : s.1 ∈ idempotentSubsemigroup (subsetFamily Ψ) hΦ := by
    rw [mem_idempotentSubsemigroup_iff, ← rayIdempotentFamily_eq_subsetFamily_euclidean]
    exact mem_rayDoubleMetricSemigroup_iff.mp s.2
  obtain ⟨_, ⟨t', rfl⟩, _, hse', hft', hex⟩ :=
    exists_almostIsometry_of_mul_star_ne_zero (Ψ := Ψ) (hΦ := hΦ)
      (ψ := (r : Set.Ici (0 : ℝ) → E)) ⟨r, rfl⟩ (Set.range_nonempty r) ⟨s.1, hsΦ⟩ hne
  have ht_eq : t' = t := uniqueRayRepresentatives_euclidean n t' t
    (rayEquiv_iff_raySubsetDoubleMetricClass_eq.mpr
      (eq_of_mul_idempotent_eq (raySubsetDoubleMetricClass_mem_idempotents 0 t')
        (raySubsetDoubleMetricClass_mem_idempotents 0 t) ⟨hse', hft'⟩ ⟨hse, hfs⟩))
  subst ht_eq
  obtain ⟨C, f, _, hC_pos, hf_ai, _, hcross, _⟩ := hex ρ hρ
  have hex_time : ∀ a : Set.Ici (0 : ℝ), ∃ b : Set.Ici (0 : ℝ),
      t' b = (f ⟨r a, ⟨a, rfl⟩⟩).1 := fun a ↦ (f ⟨r a, ⟨a, rfl⟩⟩).2
  let f₀ : Set.Ici (0 : ℝ) → Set.Ici (0 : ℝ) := fun a ↦ Classical.choose (hex_time a)
  have hf₀_spec : ∀ a : Set.Ici (0 : ℝ), t' (f₀ a) = (f ⟨r a, ⟨a, rfl⟩⟩).1 :=
    fun a ↦ Classical.choose_spec (hex_time a)
  have hf₀_ai : IsAlmostIsometric f₀ := by
    obtain ⟨C₀, hC₀, hf_ai⟩ := isAlmostIsometric_iff.mp hf_ai
    refine isAlmostIsometric_iff.mpr ⟨C₀, hC₀, fun a b ↦ ?_⟩
    have h1 := hf_ai ⟨r a, ⟨a, rfl⟩⟩ ⟨r b, ⟨b, rfl⟩⟩
    simp only [Subtype.dist_eq] at h1
    rw [← hf₀_spec a, ← hf₀_spec b, t'.dist_apply, r.dist_apply] at h1
    rw [Subtype.dist_eq, Real.dist_eq]
    exact h1
  obtain ⟨C₁, hC₁, hf₀_bd⟩ := hf₀_ai.exists_dist_apply_lt_of_Ici
  refine ⟨C + C₁, add_pos hC_pos hC₁, fun R hR ↦ ?_⟩
  let a : Set.Ici (0 : ℝ) := ⟨R, hR⟩
  have h1 : ρ.cross (r a) (t' (f₀ a)) < C := by
    have hc := hcross ⟨r a, ⟨a, rfl⟩⟩
    rwa [← hf₀_spec a] at hc
  have h2 : dist (t' (f₀ a)) (t' a) < C₁ := by
    have hb := hf₀_bd a
    rw [Subtype.dist_eq, Real.dist_eq] at hb
    rw [t'.dist_apply]; exact hb
  have htri := ρ.cross_le_cross_add_dist (r a) (t' (f₀ a)) (t' a)
  rw [geodesicRay_euclidean_apply n r a, geodesicRay_euclidean_apply n t' a] at htri
  rw [geodesicRay_euclidean_apply n r a] at h1
  rw [geodesicRay_euclidean_apply n t' a] at h2
  exact htri.trans_lt (add_lt_add h1 h2)

/-- **Lemma 5.1 (`\label{angle}`, spherical distance)**: if $s \in M(\mathbb{R}^n)_r$ maps rays
$r_1, r_2$ to $t_1, t_2$ ($e_i s^* s \neq 0$, $s e_i = f_i s$, $f_i s s^* = f_i$), then
$d_{\mathbb{S}^{n-1}}(t_1, t_2) = d_{\mathbb{S}^{n-1}}(r_1, r_2)$. -/
theorem dist_sphere_eq_of_rayDoubleMetricSemigroup (n : ℕ)
    (s : RayDoubleMetricSubsemigroup (EuclideanSpace ℝ (Fin n)) 0)
    (ρ : CompatibleDoubleMetric (EuclideanSpace ℝ (Fin n)))
    (hρ : Quotient.mk (doubleCoarseSetoid (EuclideanSpace ℝ (Fin n))) ρ = s.1)
    (r₁ r₂ t₁ t₂ : Metric.GeodesicRay (0 : EuclideanSpace ℝ (Fin n)))
    (hne₁ : raySubsetDoubleMetricClass 0 r₁ * star s.1 * s.1 ≠ 0)
    (hne₂ : raySubsetDoubleMetricClass 0 r₂ * star s.1 * s.1 ≠ 0)
    (hse₁ : s.1 * raySubsetDoubleMetricClass 0 r₁ = raySubsetDoubleMetricClass 0 t₁ * s.1)
    (hfs₁ : raySubsetDoubleMetricClass 0 t₁ * s.1 * star s.1 = raySubsetDoubleMetricClass 0 t₁)
    (hse₂ : s.1 * raySubsetDoubleMetricClass 0 r₂ = raySubsetDoubleMetricClass 0 t₂ * s.1)
    (hfs₂ : raySubsetDoubleMetricClass 0 t₂ * s.1 * star s.1 = raySubsetDoubleMetricClass 0 t₂) :
    dist (t₁ ⟨1, zero_le_one⟩) (t₂ ⟨1, zero_le_one⟩) =
      dist (r₁ ⟨1, zero_le_one⟩) (r₂ ⟨1, zero_le_one⟩) := by
  obtain ⟨C₁, hC₁, hbd₁⟩ := exists_cross_smul_lt_of_ray_action hρ hne₁ hse₁ hfs₁
  obtain ⟨C₂, hC₂, hbd₂⟩ := exists_cross_smul_lt_of_ray_action hρ hne₂ hse₂ hfs₂
  let u₁ := r₁ ⟨1, zero_le_one⟩; let u₂ := r₂ ⟨1, zero_le_one⟩
  let v₁ := t₁ ⟨1, zero_le_one⟩; let v₂ := t₂ ⟨1, zero_le_one⟩
  change dist v₁ v₂ = dist u₁ u₂; by_contra hne
  have hdiff_pos : 0 < |dist v₁ v₂ - dist u₁ u₂| := abs_pos.mpr (sub_ne_zero.mpr hne)
  let R : ℝ := (C₁ + C₂) / |dist v₁ v₂ - dist u₁ u₂| + 1
  have hR : 0 ≤ R := by positivity
  have h1 := hbd₁ R hR; have h2 := hbd₂ R hR
  have htri₁ : dist (R • v₁) (R • v₂) ≤
      ρ.cross (R • u₁) (R • v₁) + dist (R • u₁) (R • u₂) + ρ.cross (R • u₂) (R • v₂) := by
    have ha := ρ.dist_triangle (R • v₁, true) (R • u₁, false) (R • u₂, false)
    have hb := ρ.dist_triangle (R • v₁, true) (R • u₂, false) (R • v₂, true)
    simp only [CompatibleDoubleMetric.toDist_eq] at ha hb; linarith
  have htri₂ : dist (R • u₁) (R • u₂) ≤
      ρ.cross (R • u₁) (R • v₁) + dist (R • v₁) (R • v₂) + ρ.cross (R • u₂) (R • v₂) := by
    have ha := ρ.dist_triangle (R • u₁, false) (R • v₁, true) (R • v₂, true)
    have hb := ρ.dist_triangle (R • u₁, false) (R • v₂, true) (R • u₂, false)
    simp only [CompatibleDoubleMetric.toDist_eq] at ha hb; linarith
  rw [dist_smul₀, dist_smul₀, Real.norm_eq_abs, abs_of_nonneg hR] at htri₁ htri₂
  have habs_lt : R * |dist v₁ v₂ - dist u₁ u₂| < C₁ + C₂ := by
    rw [← abs_of_nonneg hR, ← abs_mul, mul_sub, abs_lt]; constructor <;> linarith
  have hval : R * |dist v₁ v₂ - dist u₁ u₂| = C₁ + C₂ + |dist v₁ v₂ - dist u₁ u₂| := by
    dsimp [R]; field_simp [hdiff_pos.ne']
  linarith

/-- **Lemma 5.1 (`\label{angle}`, inner product / angle)**: under the hypotheses of
`dist_sphere_eq_of_rayDoubleMetricSemigroup`, the inner products (and hence angles) satisfy
$\langle t_1(1), t_2(1) \rangle = \langle r_1(1), r_2(1) \rangle$. -/
theorem inner_sphere_eq_of_rayDoubleMetricSemigroup (n : ℕ)
    (s : RayDoubleMetricSubsemigroup (EuclideanSpace ℝ (Fin n)) 0)
    (ρ : CompatibleDoubleMetric (EuclideanSpace ℝ (Fin n)))
    (hρ : Quotient.mk (doubleCoarseSetoid (EuclideanSpace ℝ (Fin n))) ρ = s.1)
    (r₁ r₂ t₁ t₂ : Metric.GeodesicRay (0 : EuclideanSpace ℝ (Fin n)))
    (hne₁ : raySubsetDoubleMetricClass 0 r₁ * star s.1 * s.1 ≠ 0)
    (hne₂ : raySubsetDoubleMetricClass 0 r₂ * star s.1 * s.1 ≠ 0)
    (hse₁ : s.1 * raySubsetDoubleMetricClass 0 r₁ = raySubsetDoubleMetricClass 0 t₁ * s.1)
    (hfs₁ : raySubsetDoubleMetricClass 0 t₁ * s.1 * star s.1 = raySubsetDoubleMetricClass 0 t₁)
    (hse₂ : s.1 * raySubsetDoubleMetricClass 0 r₂ = raySubsetDoubleMetricClass 0 t₂ * s.1)
    (hfs₂ : raySubsetDoubleMetricClass 0 t₂ * s.1 * star s.1 = raySubsetDoubleMetricClass 0 t₂) :
    inner ℝ (t₁ ⟨1, zero_le_one⟩) (t₂ ⟨1, zero_le_one⟩) =
      inner ℝ (r₁ ⟨1, zero_le_one⟩) (r₂ ⟨1, zero_le_one⟩) := by
  have hdist := dist_sphere_eq_of_rayDoubleMetricSemigroup n s ρ hρ r₁ r₂ t₁ t₂
    hne₁ hne₂ hse₁ hfs₁ hse₂ hfs₂
  have hu₁ : ‖r₁ ⟨1, zero_le_one⟩‖ = 1 := by
    simpa [dist_zero_right] using r₁.dist_apply_base ⟨1, zero_le_one⟩
  have hu₂ : ‖r₂ ⟨1, zero_le_one⟩‖ = 1 := by
    simpa [dist_zero_right] using r₂.dist_apply_base ⟨1, zero_le_one⟩
  have hv₁ : ‖t₁ ⟨1, zero_le_one⟩‖ = 1 := by
    simpa [dist_zero_right] using t₁.dist_apply_base ⟨1, zero_le_one⟩
  have hv₂ : ‖t₂ ⟨1, zero_le_one⟩‖ = 1 := by
    simpa [dist_zero_right] using t₂.dist_apply_base ⟨1, zero_le_one⟩
  have hsq : ‖t₁ ⟨1, zero_le_one⟩ - t₂ ⟨1, zero_le_one⟩‖ ^ 2 =
      ‖r₁ ⟨1, zero_le_one⟩ - r₂ ⟨1, zero_le_one⟩‖ ^ 2 := by
    rw [dist_eq_norm, dist_eq_norm] at hdist
    exact congrArg (fun x : ℝ ↦ x ^ 2) hdist
  rw [norm_sub_sq_real, norm_sub_sq_real, hv₁, hv₂, hu₁, hu₂] at hsq; linarith

end Lemma51

/-! ### 3. $F_\sigma$ Sets, Orthogonal Extension, and $PI(\mathbb{S}^{n-1})$ -/

section PartialSphereIsometrySection

/-- A subset $A$ of a topological space $X$ is an $F_\sigma$ set if it is a countable union of
closed subsets. -/
@[expose] def IsFσSubset {X : Type*} [TopologicalSpace X] (A : Set X) : Prop :=
  ∃ F : ℕ → Set X, (∀ m, IsClosed (F m)) ∧ A = ⋃ m, F m

/-- Definitional characterization of `IsFσSubset`. -/
@[simp, grind =]
theorem isFσSubset_iff {X : Type*} [TopologicalSpace X] {A : Set X} :
    IsFσSubset A ↔ ∃ F : ℕ → Set X, (∀ m, IsClosed (F m)) ∧ A = ⋃ m, F m := Iff.rfl

/-- Every closed set is an $F_\sigma$ set. -/
theorem isFσSubset_of_isClosed {X : Type*} [TopologicalSpace X] {A : Set X} (hA : IsClosed A) :
    IsFσSubset A := ⟨fun _ ↦ A, fun _ ↦ hA, (Set.iUnion_const A).symm⟩

/-- The empty set is an $F_\sigma$ set. -/
theorem isFσSubset_empty {X : Type*} [TopologicalSpace X] : IsFσSubset (∅ : Set X) :=
  isFσSubset_of_isClosed isClosed_empty

/-- The whole space is an $F_\sigma$ set. -/
theorem isFσSubset_univ {X : Type*} [TopologicalSpace X] : IsFσSubset (Set.univ : Set X) :=
  isFσSubset_of_isClosed isClosed_univ

/-- Finite intersections of $F_\sigma$ sets are $F_\sigma$. -/
theorem IsFσSubset.inter {X : Type*} [TopologicalSpace X] {A B : Set X}
    (hA : IsFσSubset A) (hB : IsFσSubset B) : IsFσSubset (A ∩ B) := by
  rcases hA with ⟨F, hF, rfl⟩; rcases hB with ⟨G, hG, rfl⟩
  refine ⟨fun k ↦ F (Nat.unpair k).1 ∩ G (Nat.unpair k).2, fun k ↦ (hF _).inter (hG _), ?_⟩
  ext x; simp only [Set.mem_inter_iff, Set.mem_iUnion]
  exact ⟨fun ⟨⟨m, hm⟩, ⟨l, hl⟩⟩ ↦ ⟨Nat.pair m l, by simpa [Nat.unpair_pair] using And.intro hm hl⟩,
    fun ⟨k, hk⟩ ↦ ⟨⟨(Nat.unpair k).1, hk.1⟩, ⟨(Nat.unpair k).2, hk.2⟩⟩⟩

/-- Continuous preimages of $F_\sigma$ sets are $F_\sigma$. -/
theorem IsFσSubset.preimage {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hf : Continuous f) {B : Set Y} (hB : IsFσSubset B) : IsFσSubset (f ⁻¹' B) := by
  rcases hB with ⟨G, hG, rfl⟩
  exact ⟨fun m ↦ f ⁻¹' G m, fun m ↦ (hG m).preimage hf, Set.preimage_iUnion⟩

/-- Homeomorphic images of $F_\sigma$ sets are $F_\sigma$. -/
theorem IsFσSubset.image_homeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) {A : Set X} (hA : IsFσSubset A) : IsFσSubset (e '' A) := by
  rcases hA with ⟨F, hF, rfl⟩
  exact ⟨fun m ↦ e '' F m, fun m ↦ e.isClosedMap _ (hF m), Set.image_iUnion⟩

/-- Every $F_\sigma$ set admits a nested (monotone) exhaustion by closed subsets. -/
theorem IsFσSubset.exists_monotone_closed_iUnion {X : Type*} [TopologicalSpace X]
    {A : Set X} (hA : IsFσSubset A) :
    ∃ F : ℕ → Set X, Monotone F ∧ (∀ m, IsClosed (F m)) ∧ A = ⋃ m, F m := by
  rcases hA with ⟨F₀, hF₀, rfl⟩
  refine ⟨fun m ↦ ⋃ k ≤ m, F₀ k,
    fun _ _ hml ↦ Set.biUnion_mono (Set.Iic_subset_Iic.mpr hml) (fun _ _ ↦ Set.Subset.rfl),
    fun m ↦ (Set.finite_le_nat m).isClosed_biUnion fun k _ ↦ hF₀ k, ?_⟩
  ext x; simp only [Set.mem_iUnion, exists_prop]
  exact ⟨fun ⟨m, hm⟩ ↦ ⟨m, m, le_rfl, hm⟩, fun ⟨_, k, _, hk⟩ ↦ ⟨k, hk⟩⟩

/-- Every distance-preserving map $f : A \to \mathbb{S}^{n-1}$ on a subset
$A \subseteq \mathbb{S}^{n-1}$ extends to a linear isometry equivalence
$u : \mathbb{R}^n \simeq_{\mathrm{li}} \mathbb{R}^n$ in $O(n)$. -/
theorem exists_linearIsometryEquiv_of_isometryOn_sphere (n : ℕ)
    (A : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1))
    (f : A → Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    (hf : ∀ x y : A, dist (f x) (f y) = dist x y) :
    ∃ u : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n),
      ∀ x : A, (f x : EuclideanSpace ℝ (Fin n)) = u (x.1 : EuclideanSpace ℝ (Fin n)) := by
  have hinner : ∀ x y : A,
      inner ℝ ((f x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) : EuclideanSpace ℝ (Fin n))
        ((f y : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) : EuclideanSpace ℝ (Fin n)) =
      inner ℝ (x.1 : EuclideanSpace ℝ (Fin n)) (y.1 : EuclideanSpace ℝ (Fin n)) := by
    intro x y
    have hsq : ‖((f x).1 : EuclideanSpace ℝ (Fin n)) - (f y).1‖ ^ 2 =
        ‖(x.1 : EuclideanSpace ℝ (Fin n)) - y.1‖ ^ 2 := by
      have hd : dist ((f x).1 : EuclideanSpace ℝ (Fin n)) (f y).1 =
          dist (x.1 : EuclideanSpace ℝ (Fin n)) y.1 := hf x y
      rw [dist_eq_norm, dist_eq_norm] at hd
      exact congrArg (fun t : ℝ ↦ t ^ 2) hd
    have hx : ‖(x.1 : EuclideanSpace ℝ (Fin n))‖ = 1 := by simp
    have hy : ‖(y.1 : EuclideanSpace ℝ (Fin n))‖ = 1 := by simp
    have hfx : ‖((f x).1 : EuclideanSpace ℝ (Fin n))‖ = 1 := by simp
    have hfy : ‖((f y).1 : EuclideanSpace ℝ (Fin n))‖ = 1 := by simp
    rw [norm_sub_sq_real, norm_sub_sq_real, hfx, hfy, hx, hy] at hsq; linarith
  let φ : (A →₀ ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    Finsupp.linearCombination ℝ (fun x : A ↦ (x.1 : EuclideanSpace ℝ (Fin n)))
  let ψ : (A →₀ ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    Finsupp.linearCombination ℝ (fun x : A ↦ ((f x).1 : EuclideanSpace ℝ (Fin n)))
  have hinner_comb : ∀ c d : A →₀ ℝ, inner ℝ (ψ c) (ψ d) = inner ℝ (φ c) (φ d) := by
    intro c d
    simp only [ψ, φ, Finsupp.linearCombination_apply, Finsupp.sum, sum_inner, inner_sum]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
      real_inner_smul_right, hinner y x]
  have hnorm_comb : ∀ c : A →₀ ℝ, ‖ψ c‖ = ‖φ c‖ := fun c ↦ by
    have hsq : ‖ψ c‖ ^ 2 = ‖φ c‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hinner_comb c c]
    nlinarith [norm_nonneg (ψ c), norm_nonneg (φ c)]
  have hker : LinearMap.ker φ ≤ LinearMap.ker ψ := fun c hc ↦ by
    rw [LinearMap.mem_ker] at hc ⊢
    have hn := hnorm_comb c; rw [hc, norm_zero, norm_eq_zero] at hn; exact hn
  let S : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := LinearMap.range φ
  let L₀ : S →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    (Submodule.liftQ (LinearMap.ker φ) ψ hker).comp φ.quotKerEquivRange.symm.toLinearMap
  have hL₀_apply : ∀ c : A →₀ ℝ, L₀ (φ.rangeRestrict c) = ψ c := fun c ↦ by
    have hq : φ.quotKerEquivRange.symm (φ.rangeRestrict c) = Submodule.Quotient.mk c :=
      φ.quotKerEquivRange.injective (by rw [LinearEquiv.apply_symm_apply]; rfl)
    change Submodule.liftQ (LinearMap.ker φ) ψ hker
      (φ.quotKerEquivRange.symm (φ.rangeRestrict c)) = ψ c
    rw [hq, Submodule.liftQ_apply]
  let L : S →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toLinearMap := L₀
      norm_map' := fun v ↦ by
        obtain ⟨c, rfl⟩ := φ.surjective_rangeRestrict v; rw [hL₀_apply c, hnorm_comb c]; rfl }
  let u : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
    L.extend.toLinearIsometryEquiv rfl
  refine ⟨u, fun x ↦ ?_⟩
  have hxS : (x.1 : EuclideanSpace ℝ (Fin n)) ∈ S :=
    ⟨Finsupp.single x 1, by rw [Finsupp.linearCombination_single, one_smul]⟩
  have hL_single : L ⟨(x.1 : EuclideanSpace ℝ (Fin n)), hxS⟩ = (f x).1 := by
    have hφ1 : φ.rangeRestrict (Finsupp.single x 1) =
        ⟨(x.1 : EuclideanSpace ℝ (Fin n)), hxS⟩ :=
      Subtype.ext (by
        change φ (Finsupp.single x 1) = (x.1 : EuclideanSpace ℝ (Fin n))
        rw [Finsupp.linearCombination_single, one_smul])
    have hψ1 : ψ (Finsupp.single x 1) = (f x).1 := by
      change Finsupp.linearCombination ℝ
        (fun y : A ↦ ((f y).1 : EuclideanSpace ℝ (Fin n))) (Finsupp.single x 1) = (f x).1
      rw [Finsupp.linearCombination_single, one_smul]
    change L₀ ⟨(x.1 : EuclideanSpace ℝ (Fin n)), hxS⟩ = (f x).1
    rw [← hφ1, hL₀_apply, hψ1]
  exact ((LinearIsometry.extend_apply L ⟨(x.1 : EuclideanSpace ℝ (Fin n)), hxS⟩).trans
    hL_single).symm

/-- The inverse semigroup $PI(\mathbb{S}^{n-1})$ of partial orthogonal isometries of
$\mathbb{S}^{n-1}$ whose domain is an $F_\sigma$ subset. -/
@[expose] def PartialSphereIsometry (n : ℕ) : Type _ :=
  {p : PartialBijection (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) //
    IsFσSubset p.dom ∧
      ∃ u : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n),
        ∀ x ∈ p.dom, ∀ y, y ∈ p.toPEquiv x → (y : EuclideanSpace ℝ (Fin n)) = u x.1}

namespace PartialSphereIsometry

/-- Restriction of a linear isometry equivalence on $\mathbb{R}^n$ to a homeomorphism of
$\mathbb{S}^{n-1}$. -/
noncomputable def sphereHomeomorphOfLinearIsometryEquiv {n : ℕ}
    (u : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 where
  toFun x := ⟨u x.1, by simp [norm_map]⟩
  invFun y := ⟨u.symm y.1, by simp [norm_map]⟩
  left_inv x := Subtype.ext (u.symm_apply_apply x.1)
  right_inv y := Subtype.ext (u.apply_symm_apply y.1)
  continuous_toFun := (u.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (u.symm.continuous.comp continuous_subtype_val).subtype_mk _

/-- Underlying vector evaluation of `sphereHomeomorphOfLinearIsometryEquiv`. -/
@[simp] theorem sphereHomeomorphOfLinearIsometryEquiv_apply {n : ℕ}
    (u : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    ((sphereHomeomorphOfLinearIsometryEquiv u x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
      EuclideanSpace ℝ (Fin n)) = u x.1 := by rfl

/-- Extensionality for `PartialSphereIsometry n` via underlying `PartialBijection`. -/
@[ext] theorem ext {n : ℕ} {p q : PartialSphereIsometry n} (h : p.1 = q.1) : p = q := Subtype.ext h

/-- Graph-membership extensionality for `PartialSphereIsometry n`. -/
theorem ext_mem_iff {n : ℕ} {p q : PartialSphereIsometry n}
    (h : ∀ x y : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      y ∈ p.1.toPEquiv x ↔ y ∈ q.1.toPEquiv x) : p = q :=
  Subtype.ext (PartialBijection.ext_mem_iff h)

/-- Multiplication on `PartialSphereIsometry n` inherited from `PartialBijection`. -/
noncomputable instance instMul (n : ℕ) : Mul (PartialSphereIsometry n) where
  mul p q :=
    ⟨p.1 * q.1, by
      rcases p.2 with ⟨hp_dom, u_p, hu_p⟩; rcases q.2 with ⟨hq_dom, u_q, hu_q⟩
      let e_q := sphereHomeomorphOfLinearIsometryEquiv u_q
      have hdom_eq : (p.1 * q.1).dom = q.1.dom ∩ e_q ⁻¹' p.1.dom := by
        ext x
        simp only [PartialBijection.mem_dom_iff, PartialBijection.toPEquiv_mul, PEquiv.mem_trans,
          Set.mem_inter_iff, Set.mem_preimage]
        refine ⟨fun ⟨z, ⟨y, hyx, hzy⟩⟩ ↦ ?_, fun ⟨⟨y, hyx⟩, heq_dom⟩ ↦ ?_⟩
        · have hx_q : x ∈ q.1.dom := PartialBijection.mem_dom_iff.mpr ⟨y, hyx⟩
          have hy_eq : e_q x = y := Subtype.ext (hu_q x hx_q y hyx).symm
          exact ⟨⟨y, hyx⟩, hy_eq ▸ ⟨z, hzy⟩⟩
        · have hx_q : x ∈ q.1.dom := PartialBijection.mem_dom_iff.mpr ⟨y, hyx⟩
          have hy_eq : e_q x = y := Subtype.ext (hu_q x hx_q y hyx).symm
          obtain ⟨z, hzy⟩ := hy_eq ▸ heq_dom
          exact ⟨z, ⟨y, hyx, hzy⟩⟩
      refine ⟨hdom_eq ▸ hq_dom.inter (hp_dom.preimage e_q.continuous), u_q.trans u_p, ?_⟩
      intro x _ z hxz
      rcases (PEquiv.mem_trans _ _ _ _).mp hxz with ⟨y, hyx, hzy⟩
      have hx_q : x ∈ q.1.dom := PartialBijection.mem_dom_iff.mpr ⟨y, hyx⟩
      have hy_p : y ∈ p.1.dom := PartialBijection.mem_dom_iff.mpr ⟨z, hzy⟩
      calc (z : EuclideanSpace ℝ (Fin n)) = u_p y.1 := hu_p y hy_p z hzy
        _ = u_p (u_q x.1) := by rw [hu_q x hx_q y hyx]
        _ = (u_q.trans u_p) x.1 := rfl⟩

/-- Definitional underlying `PartialBijection` of `p * q`. -/
@[simp, grind =] theorem coe_mul {n : ℕ} (p q : PartialSphereIsometry n) :
    (p * q).1 = p.1 * q.1 := rfl

/-- Total identity element `1` in `PartialSphereIsometry n`. -/
noncomputable instance instOne (n : ℕ) : One (PartialSphereIsometry n) where
  one :=
    ⟨1, by
      rw [PartialBijection.dom_one]
      refine ⟨isFσSubset_univ, LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin n)),
        fun x _ y hy ↦ ?_⟩
      simp only [PartialBijection.toPEquiv_one, PEquiv.refl_apply, Option.mem_def,
        Option.some.injEq] at hy
      exact congrArg Subtype.val hy.symm⟩

/-- Definitional underlying `PartialBijection` of `1`. -/
@[simp] theorem coe_one (n : ℕ) : (1 : PartialSphereIsometry n).1 = 1 := rfl

/-- Empty partial sphere isometry `0` in `PartialSphereIsometry n`. -/
noncomputable instance instZero (n : ℕ) : Zero (PartialSphereIsometry n) where
  zero :=
    ⟨0, by
      rw [PartialBijection.dom_zero]
      exact ⟨isFσSubset_empty, LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin n)),
        fun _ hx ↦ False.elim hx⟩⟩

/-- Definitional underlying `PartialBijection` of `0`. -/
@[simp] theorem coe_zero (n : ℕ) : (0 : PartialSphereIsometry n).1 = 0 := rfl

/-- Partial inversion `star` on `PartialSphereIsometry n`. -/
noncomputable instance instStar (n : ℕ) : Star (PartialSphereIsometry n) where
  star p :=
    ⟨star p.1, by
      rcases p.2 with ⟨hp_dom, u, hu⟩
      let e_u := sphereHomeomorphOfLinearIsometryEquiv u
      have hran_eq : (star p.1).dom = e_u '' p.1.dom := by
        rw [PartialBijection.dom_star]; ext y
        simp only [PartialBijection.mem_ran_iff, PartialBijection.mem_dom_iff, Set.mem_image]
        refine ⟨fun ⟨x, hyx⟩ ↦ ?_, fun ⟨x, ⟨y', hy'x⟩, hxy⟩ ↦ ?_⟩
        · have hx_p : x ∈ p.1.dom := PartialBijection.mem_dom_iff.mpr ⟨y, hyx⟩
          exact ⟨x, ⟨y, hyx⟩, Subtype.ext (hu x hx_p y hyx).symm⟩
        · have hx_p : x ∈ p.1.dom := PartialBijection.mem_dom_iff.mpr ⟨y', hy'x⟩
          have heq : e_u x = y' := Subtype.ext (hu x hx_p y' hy'x).symm
          exact ⟨x, (heq.symm.trans hxy) ▸ hy'x⟩
      refine ⟨hran_eq ▸ hp_dom.image_homeomorph e_u, u.symm, fun y _ x hxy ↦ ?_⟩
      have hyx : y ∈ p.1.toPEquiv x := (PEquiv.mem_iff_mem p.1.toPEquiv).mp hxy
      have hx_p : x ∈ p.1.dom := PartialBijection.mem_dom_iff.mpr ⟨y, hyx⟩
      rw [hu x hx_p y hyx, u.symm_apply_apply]⟩

/-- Definitional underlying `PartialBijection` of `star p`. -/
@[simp, grind =] theorem coe_star {n : ℕ} (p : PartialSphereIsometry n) :
    (star p).1 = star p.1 := rfl

/-- `InverseSemigroup` structure on `PartialSphereIsometry n`. -/
noncomputable instance instInverseSemigroup (n : ℕ) :
    InverseSemigroup (PartialSphereIsometry n) where
  mul_assoc a b c := Subtype.ext (mul_assoc a.1 b.1 c.1)
  star_involutive a := Subtype.ext (star_involutive a.1)
  star_mul a b := Subtype.ext (star_mul a.1 b.1)
  mul_star_mul_self a := Subtype.ext (InverseSemigroup.mul_star_mul_self a.1)
  comm_of_idempotent he hf :=
    Subtype.ext (InverseSemigroup.comm_of_idempotent (congrArg Subtype.val he)
      (congrArg Subtype.val hf))

/-- `1` is a two-sided multiplicative identity on `PartialSphereIsometry n`. -/
instance instIsOneIdentity (n : ℕ) : IsOneIdentity (PartialSphereIsometry n) where
  one_mul a := Subtype.ext (one_mul a.1)
  mul_one a := Subtype.ext (mul_one a.1)

/-- `0` is a two-sided absorbing element on `PartialSphereIsometry n`. -/
instance instIsZeroAbsorbing (n : ℕ) : IsZeroAbsorbing (PartialSphereIsometry n) where
  zero_mul a := Subtype.ext (zero_mul a.1)
  mul_zero a := Subtype.ext (mul_zero a.1)

/-- Canonical injective semigroup homomorphism
$PI(\mathbb{S}^{n-1}) \hookrightarrow PB(\mathbb{S}^{n-1})$. -/
@[expose] def subtypeMulHom (n : ℕ) :
    PartialSphereIsometry n →ₙ*
      PartialBijection (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) where
  toFun p := p.1
  map_mul' _ _ := rfl

/-- Evaluation of `PartialSphereIsometry.subtypeMulHom`. -/
@[simp] theorem subtypeMulHom_apply {n : ℕ} (p : PartialSphereIsometry n) :
    subtypeMulHom n p = p.1 := rfl

/-- Injectivity of the embedding $PI(\mathbb{S}^{n-1}) \hookrightarrow PB(\mathbb{S}^{n-1})$. -/
theorem subtypeMulHom_injective (n : ℕ) : Function.Injective (subtypeMulHom n) :=
  Subtype.val_injective

end PartialSphereIsometry

end PartialSphereIsometrySection

/-! ### 4. Theorem 5.2: Split Semigroup Surjection $M(\mathbb{R}^n)_r \to PI(\mathbb{S}^{n-1})$ -/

section Theorem52

/-- Canonical map sending $v \in \mathbb{S}^{n-1}$ to the ray idempotent class
$[\rho_{r_v([0,\infty))}] \in \Phi$. -/
@[expose] noncomputable def rayClassOfSphere (n : ℕ)
    (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    rayIdempotentFamily (EuclideanSpace ℝ (Fin n)) 0 :=
  ⟨raySubsetDoubleMetricClass 0 (Metric.GeodesicRay.ofSphere 0 v), ⟨_, rfl⟩⟩

theorem rayClassOfSphere_bijective (n : ℕ) : Function.Bijective (rayClassOfSphere n) := by
  refine ⟨fun v₁ v₂ h ↦ ?_, fun ⟨e, ⟨r, hr⟩⟩ ↦ ?_⟩
  · have hray : Metric.GeodesicRay.ofSphere (0 : EuclideanSpace ℝ (Fin n)) v₁ =
        Metric.GeodesicRay.ofSphere (0 : EuclideanSpace ℝ (Fin n)) v₂ :=
      uniqueRayRepresentatives_euclidean n _ _
        (rayEquiv_iff_raySubsetDoubleMetricClass_eq.mpr (congrArg Subtype.val h))
    apply Subtype.ext
    have h1 := congrArg (fun r : Metric.GeodesicRay (0 : EuclideanSpace ℝ (Fin n)) ↦
      r ⟨1, zero_le_one⟩) hray
    rwa [Metric.GeodesicRay.ofSphere_apply_one, Metric.GeodesicRay.ofSphere_apply_one] at h1
  · refine ⟨⟨r ⟨1, zero_le_one⟩, r.apply_one_mem_sphere⟩, Subtype.ext ?_⟩
    dsimp [rayClassOfSphere]; rw [Metric.GeodesicRay.ofSphere_evalOne, hr]

/-- Canonical equivalence $\Phi \simeq \mathbb{S}^{n-1}$ between ray idempotents at $0$ and the
unit sphere. -/
@[expose] noncomputable def rayIdempotentEquivSphere (n : ℕ) :
    rayIdempotentFamily (EuclideanSpace ℝ (Fin n)) 0 ≃
      Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
  (Equiv.ofBijective (rayClassOfSphere n) (rayClassOfSphere_bijective n)).symm

/-- Semigroup homomorphism $M(\mathbb{R}^n)_r \to PB(\mathbb{S}^{n-1})$ obtained by transporting
$\alpha : M(\mathbb{R}^n)_r \to PB(\Phi)$ along $\Phi \simeq \mathbb{S}^{n-1}$. -/
@[expose] noncomputable def euclideanRayToPartialBijection (n : ℕ) :
    RayDoubleMetricSubsemigroup (EuclideanSpace ℝ (Fin n)) 0 →ₙ*
      PartialBijection (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
  (PartialBijection.congr (rayIdempotentEquivSphere n)).toMulHom.comp
    (alphaHom (rayIdempotentFamily (EuclideanSpace ℝ (Fin n)) 0)
      (isIdempotentFamily_rayIdempotentFamily (EuclideanSpace ℝ (Fin n)) 0))

/-- Graph-membership characterization for `euclideanRayToPartialBijection n s`. -/
theorem mem_toPEquiv_euclideanRayToPartialBijection_iff {n : ℕ}
    {s : RayDoubleMetricSubsemigroup (EuclideanSpace ℝ (Fin n)) 0}
    {v w : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1} :
    w ∈ (euclideanRayToPartialBijection n s).toPEquiv v ↔
      raySubsetDoubleMetricClass 0 (Metric.GeodesicRay.ofSphere 0 v) * star s.1 * s.1 =
        raySubsetDoubleMetricClass 0 (Metric.GeodesicRay.ofSphere 0 v) ∧
      s.1 * raySubsetDoubleMetricClass 0 (Metric.GeodesicRay.ofSphere 0 v) =
        raySubsetDoubleMetricClass 0 (Metric.GeodesicRay.ofSphere 0 w) * s.1 ∧
      raySubsetDoubleMetricClass 0 (Metric.GeodesicRay.ofSphere 0 w) * s.1 * star s.1 =
        raySubsetDoubleMetricClass 0 (Metric.GeodesicRay.ofSphere 0 w) := by
  let α₀ := alphaHom (rayIdempotentFamily (EuclideanSpace ℝ (Fin n)) 0)
    (isIdempotentFamily_rayIdempotentFamily (EuclideanSpace ℝ (Fin n)) 0)
  let s' : idempotentSubsemigroup (rayIdempotentFamily (EuclideanSpace ℝ (Fin n)) 0)
      (isIdempotentFamily_rayIdempotentFamily (EuclideanSpace ℝ (Fin n)) 0) :=
    ⟨s.1, mem_idempotentSubsemigroup_iff.mpr (mem_rayDoubleMetricSemigroup_iff.mp s.2)⟩
  change w ∈ PEquiv.trans (rayIdempotentEquivSphere n).symm.toPEquiv
    (PEquiv.trans (α₀ s').toPEquiv (rayIdempotentEquivSphere n).toPEquiv) v ↔ _
  rw [PEquiv.mem_trans]
  simp only [Option.mem_def, Equiv.toPEquiv_apply, Option.some.injEq, exists_eq_left']
  rw [← Option.mem_def, PEquiv.mem_trans]
  simp only [Option.mem_def, Equiv.toPEquiv_apply, Option.some.injEq]
  refine ⟨fun ⟨b, hb, hw⟩ ↦ ?_, fun h ↦ ⟨(rayIdempotentEquivSphere n).symm w,
    mem_toPEquiv_alphaHom_iff.mpr h, Equiv.apply_symm_apply _ _⟩⟩
  have hb_eq : b = (rayIdempotentEquivSphere n).symm w := by rw [← hw, Equiv.symm_apply_apply]
  subst hb_eq; exact mem_toPEquiv_alphaHom_iff.mp hb

private lemma dom_euclideanRayToPartialBijection_eq {n : ℕ}
    (s : RayDoubleMetricSubsemigroup (EuclideanSpace ℝ (Fin n)) 0)
    (ρ : CompatibleDoubleMetric (EuclideanSpace ℝ (Fin n)))
    (hρ : Quotient.mk (doubleCoarseSetoid (EuclideanSpace ℝ (Fin n))) ρ = s.1) :
    (euclideanRayToPartialBijection n s).dom =
      (Metric.GeodesicRay.evalOneHomeomorph (0 : EuclideanSpace ℝ (Fin n))) ''
        rayActiveSet ρ 0 := by
  have hsρ : Quotient.mk (doubleCoarseSetoid (EuclideanSpace ℝ (Fin n))) ρ ∈
      rayDoubleMetricSemigroup (EuclideanSpace ℝ (Fin n)) 0 := by rw [hρ]; exact s.2
  ext v
  simp only [PartialBijection.mem_dom_iff, mem_toPEquiv_euclideanRayToPartialBijection_iff,
    Set.mem_image, mem_rayActiveSet_iff]
  refine ⟨fun ⟨w, hv, _, _⟩ ↦ ⟨Metric.GeodesicRay.ofSphere 0 v, ?_,
    Subtype.ext (Metric.GeodesicRay.ofSphere_apply_one 0 v)⟩, fun ⟨r, hr, hrv⟩ ↦ ?_⟩
  · have hact : raySubsetDoubleMetricClass 0 (Metric.GeodesicRay.ofSphere 0 v) *
        star (Quotient.mk (doubleCoarseSetoid _) ρ) *
          Quotient.mk (doubleCoarseSetoid _) ρ =
        raySubsetDoubleMetricClass 0 (Metric.GeodesicRay.ofSphere 0 v) := by rw [hρ]; exact hv
    exact (rayLimsupCross_lt_top_iff_raySupCross_lt_top_of_mem_rayDoubleMetricSemigroup
      hsρ (Metric.GeodesicRay.ofSphere 0 v)).1.mpr
      ((rayLimsupCross_lt_top_iff_raySupCross_lt_top_of_mem_rayDoubleMetricSemigroup
        hsρ (Metric.GeodesicRay.ofSphere 0 v)).2.mpr hact)
  · have hr_eq : r = Metric.GeodesicRay.ofSphere 0 v := Metric.GeodesicRay.ext_one
      (by rw [Metric.GeodesicRay.ofSphere_apply_one]; exact congrArg Subtype.val hrv)
    subst hr_eq
    have hact : raySubsetDoubleMetricClass 0 (Metric.GeodesicRay.ofSphere 0 v) *
        star s.1 * s.1 = raySubsetDoubleMetricClass 0 (Metric.GeodesicRay.ofSphere 0 v) := by
      rw [← hρ]
      exact (rayLimsupCross_lt_top_iff_raySupCross_lt_top_of_mem_rayDoubleMetricSemigroup
        hsρ (Metric.GeodesicRay.ofSphere 0 v)).2.mp
        ((rayLimsupCross_lt_top_iff_raySupCross_lt_top_of_mem_rayDoubleMetricSemigroup
          hsρ (Metric.GeodesicRay.ofSphere 0 v)).1.mp hr)
    obtain ⟨f, ⟨hf_mem, hse, hfs⟩, -⟩ := existsUnique_of_mem_rightIdealizer
      (isIdempotentFamily_rayIdempotentFamily (EuclideanSpace ℝ (Fin n)) 0)
      (mem_rayDoubleMetricSemigroup_iff.mp s.2).1
      (raySubsetDoubleMetricClass_mem_rayIdempotentFamily 0 (Metric.GeodesicRay.ofSphere 0 v))
      hact
    rcases hf_mem with ⟨t, ht⟩
    let w : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
      ⟨t ⟨1, zero_le_one⟩, t.apply_one_mem_sphere⟩
    have htw : Metric.GeodesicRay.ofSphere 0 w = t := Metric.GeodesicRay.ofSphere_evalOne t
    exact ⟨w, hact, by rw [htw, ht]; exact hse, by rw [htw, ht]; exact hfs⟩

/-- **Theorem 5.2 (forward homomorphism)**: the canonical semigroup homomorphism
$\psi : M(\mathbb{R}^n)_r \to PI(\mathbb{S}^{n-1})$. -/
@[expose] noncomputable def euclideanRayForwardHom (n : ℕ) :
    RayDoubleMetricSubsemigroup (EuclideanSpace ℝ (Fin n)) 0 →ₙ*
      PartialSphereIsometry n where
  toFun s :=
    ⟨euclideanRayToPartialBijection n s, by
      classical
      let _ : Nonempty (EuclideanSpace ℝ (Fin n)) := ⟨0⟩
      obtain ⟨ρ, hρ⟩ := Quotient.exists_rep s.1
      have hsρ : Quotient.mk (doubleCoarseSetoid (EuclideanSpace ℝ (Fin n))) ρ ∈
          rayDoubleMetricSemigroup (EuclideanSpace ℝ (Fin n)) 0 := by rw [hρ]; exact s.2
      have hdom_fσ : IsFσSubset (euclideanRayToPartialBijection n s).dom := by
        rw [dom_euclideanRayToPartialBijection_eq s ρ hρ]
        refine IsFσSubset.image_homeomorph (Metric.GeodesicRay.evalOneHomeomorph 0) ?_
        obtain ⟨heq, hcl⟩ := rayActiveSet_eq_iUnion_closed hsρ; exact ⟨_, hcl, heq⟩
      refine ⟨hdom_fσ, ?_⟩
      let p := euclideanRayToPartialBijection n s
      have hex_map : ∀ v : p.dom, ∃ w : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          w ∈ p.toPEquiv v.1 := fun v ↦ PartialBijection.mem_dom_iff.mp v.2
      let f : p.dom → Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
        fun v ↦ Classical.choose (hex_map v)
      have hf_mem : ∀ v : p.dom, f v ∈ p.toPEquiv v.1 :=
        fun v ↦ Classical.choose_spec (hex_map v)
      have hf_iso : ∀ v₁ v₂ : p.dom, dist (f v₁) (f v₂) = dist v₁ v₂ := by
        intro v₁ v₂
        rcases mem_toPEquiv_euclideanRayToPartialBijection_iff.mp (hf_mem v₁) with
          ⟨hv₁, hse₁, hfs₁⟩
        rcases mem_toPEquiv_euclideanRayToPartialBijection_iff.mp (hf_mem v₂) with
          ⟨hv₂, hse₂, hfs₂⟩
        have hne₁ : raySubsetDoubleMetricClass 0 (Metric.GeodesicRay.ofSphere 0 v₁.1) *
            star s.1 * s.1 ≠ 0 := by rw [hv₁]; exact raySubsetDoubleMetricClass_ne_zero 0 _
        have hne₂ : raySubsetDoubleMetricClass 0 (Metric.GeodesicRay.ofSphere 0 v₂.1) *
            star s.1 * s.1 ≠ 0 := by rw [hv₂]; exact raySubsetDoubleMetricClass_ne_zero 0 _
        simpa [Subtype.dist_eq] using dist_sphere_eq_of_rayDoubleMetricSemigroup n s ρ hρ
          (Metric.GeodesicRay.ofSphere 0 v₁.1) (Metric.GeodesicRay.ofSphere 0 v₂.1)
          (Metric.GeodesicRay.ofSphere 0 (f v₁)) (Metric.GeodesicRay.ofSphere 0 (f v₂))
          hne₁ hne₂ hse₁ hfs₁ hse₂ hfs₂
      obtain ⟨u, hu⟩ := exists_linearIsometryEquiv_of_isometryOn_sphere n p.dom f hf_iso
      exact ⟨u, fun v hv w hvw ↦ by
        have hw_eq : w = f ⟨v, hv⟩ := Option.some.inj
          ((Option.mem_def.mp hvw).symm.trans (Option.mem_def.mp (hf_mem ⟨v, hv⟩)))
        rw [hw_eq, hu ⟨v, hv⟩]⟩⟩
  map_mul' s t := Subtype.ext (map_mul (euclideanRayToPartialBijection n) s t)

/-- Underlying `PartialBijection` of `euclideanRayForwardHom n s`. -/
@[simp] theorem coe_euclideanRayForwardHom (n : ℕ)
    (s : RayDoubleMetricSubsemigroup (EuclideanSpace ℝ (Fin n)) 0) :
    (euclideanRayForwardHom n s).1 = euclideanRayToPartialBijection n s := rfl

/-- `euclideanRayForwardHom` preserves the inverse semigroup involution `star`. -/
@[simp] theorem euclideanRayForwardHom_star (n : ℕ)
    (s : RayDoubleMetricSubsemigroup (EuclideanSpace ℝ (Fin n)) 0) :
    euclideanRayForwardHom n (star s) = star (euclideanRayForwardHom n s) :=
  InverseSemigroup.map_star (euclideanRayForwardHom n) s

/-- `euclideanRayForwardHom` maps `0` to `0`. -/
@[simp] theorem euclideanRayForwardHom_zero (n : ℕ) :
    euclideanRayForwardHom n
      (⟨0, zero_mem_idempotentSubsemigroup
        (rayIdempotentFamily (EuclideanSpace ℝ (Fin n)) 0)
        (isIdempotentFamily_rayIdempotentFamily (EuclideanSpace ℝ (Fin n)) 0)⟩ :
        RayDoubleMetricSubsemigroup (EuclideanSpace ℝ (Fin n)) 0) = 0 :=
  Subtype.ext <| by
    rw [coe_euclideanRayForwardHom]
    change (PartialBijection.congr (rayIdempotentEquivSphere n))
      (alphaHom (rayIdempotentFamily (EuclideanSpace ℝ (Fin n)) 0)
        (isIdempotentFamily_rayIdempotentFamily (EuclideanSpace ℝ (Fin n)) 0) 0) = 0
    rw [alphaHom_zero, PartialBijection.congr_zero]

/-- `euclideanRayForwardHom` maps `1` to `1`. -/
@[simp] theorem euclideanRayForwardHom_one (n : ℕ) :
    euclideanRayForwardHom n
      (⟨1, one_mem_idempotentSubsemigroup
        (rayIdempotentFamily (EuclideanSpace ℝ (Fin n)) 0)
        (isIdempotentFamily_rayIdempotentFamily (EuclideanSpace ℝ (Fin n)) 0)⟩ :
        RayDoubleMetricSubsemigroup (EuclideanSpace ℝ (Fin n)) 0) = 1 :=
  Subtype.ext <| by
    rw [coe_euclideanRayForwardHom]
    change (PartialBijection.congr (rayIdempotentEquivSphere n))
      (alphaHom (rayIdempotentFamily (EuclideanSpace ℝ (Fin n)) 0)
        (isIdempotentFamily_rayIdempotentFamily (EuclideanSpace ℝ (Fin n)) 0) 1) = 1
    rw [alphaHom_one, PartialBijection.congr_one]

end Theorem52
end Papers.arxiv_2212_01863
