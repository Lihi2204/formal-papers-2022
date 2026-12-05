module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olgun Durmaz, Aydin Gezer, "Conjugate
   Connections and their Applications on Pure Metallic Metric Geometries", arXiv:2206.00957,
   https://arxiv.org/abs/2206.00957. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Geometry.AffineDifferentialGeometry.ConjugateConnection
public import Papers.arxiv_2206_00957.Structures
public import Papers.arxiv_2206_00957.TwinMetric

import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Musical
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Metallic-Like Pseudo-Riemannian Manifolds and Conjugate Connections

This module formalizes Section 5 of *Conjugate Connections and their Applications on Pure Metallic
Metric Geometries* by Olgun Durmaz and Aydin Gezer (`arXiv:2206.00957`).

Given a smooth symmetric nondegenerate metric $g$ and a metallic structure $J$, a smooth tangent
bundle endomorphism $J^*$ satisfying $g(JX, Y) = g(X, J^* Y)$ defines a metallic-like
pseudo-Riemannian manifold $(M, J, g)$. We formalize adjoint pairs of endomorphisms, the
constructive metric adjoint $A^*$ via the musical isomorphism of $g$, the induced metallic
structure on $J^*$, properties of $J^*$ and its inverse under $\nabla$ and $\nabla^*$,
interchange identities for parallel and Codazzi-coupled endomorphisms, cubic tensor transformation
identities for $C = \nabla g$ and $C^* = \nabla^* g$, and the vanishing theorem for
$(\Phi_{J^*} g + \Phi_J g)(X, Y, Z)$.

## Main declarations

- `IsAdjointEndoPair`: adjointness $g(A u, v) = g(u, B v)$ for smooth endomorphisms $A, B$, with
  symmetry, uniqueness, and self-adjoint characterization.
- `metricAdjoint`, `adjointMetallicStructure`: constructive $g$-adjoint of a smooth endomorphism
  and the induced adjoint metallic structure $J^*$.
- `toMetallicStructureOfIsAdjointEndoPair`: metallic structure on any smooth $g$-adjoint $J^*$
  of $J$, together with `(J*)^2 = p J* + q I`, inverse formula (guarded by `J.q ≠ 0`), adjointness
  of `(J⁻¹, (J*)⁻¹)`, and covariant derivative pairing formulas for `∇` and `∇*`.
- `isParallelEndo_adjoint_iff_conjugateConnection`,
  `isParallelEndo_iff_conjugateConnection_adjoint`: parallelness equivalences between
  $(\nabla, \nabla^*)$ and $(J, J^*)$.
- `hom_adjoint_eq_of_isCodazziEndo`, `hom_conjugateConnection_adjoint_eq_of_isCodazziEndo`:
  equalities $\nabla J^* = \nabla^* J$ and $\nabla^* J^* = \nabla J$ under Codazzi coupling.
- `derivBilinearTensor_adjoint_left`, `derivBilinearTensor_conjugateConnection_adjoint_left`,
  `derivBilinearTensor_eq_of_isAdjointEndoPair_of_isParallelEndo`: cubic tensor transformation
  laws for $C = \nabla g$ and $C^* = \nabla^* g$.
- `tachibanaOp_adjoint_eq_of_isParallelEndo`,
  `tachibanaOp_eq_of_isAdjointEndoPair_of_isParallelEndo`,
  `tachibanaOp_adjoint_add_tachibanaOp_eq_zero`: Tachibana operator formulas and vanishing of
  $\Phi_{J^*} g + \Phi_J g$ when $\nabla J = 0$, $\nabla J^* = 0$, and $(g, \nabla)$ is Codazzi.

## Source correspondence

All declarations live in `Papers.arxiv_2206_00957` and correspond to
`main.tex` (Section 5, lines 1041–1223):

- Lines 1046–1055 (Definition 7): `IsAdjointEndoPair`, `metricAdjoint`,
  `toMetallicStructureOfIsAdjointEndoPair`, `adjointMetallicStructure`.
- Lines 1059–1078 (Proposition 21): `isAdjointEndoPair_sq_eq`,
  `isAdjointEndoPair_inv_eq_of_q_ne_zero` (with `J.q ≠ 0` guarding division by `q`),
  `isAdjointEndoPair_inv`, `apply_eq_add_of_isAdjointEndoPair`, `apply_hom_adjoint_eq`,
  `apply_hom_conjugateConnection_adjoint_eq`.
- Lines 1080–1112 (Proposition 22): `isParallelEndo_adjoint_iff_conjugateConnection`,
  `isParallelEndo_iff_conjugateConnection_adjoint`.
- Lines 1114–1141 (Proposition 23): `hom_adjoint_eq_of_isCodazziEndo`,
  `hom_conjugateConnection_adjoint_eq_of_isCodazziEndo`.
- Lines 1143–1183 (Proposition 24 and remark): `derivBilinearTensor_adjoint_left`,
  `derivBilinearTensor_conjugateConnection_adjoint_left`,
  `derivBilinearTensor_eq_of_isAdjointEndoPair_of_isParallelEndo`.
- Lines 1185–1223 (Theorem 2): `tachibanaOp_adjoint_eq_of_isParallelEndo`,
  `tachibanaOp_eq_of_isAdjointEndoPair_of_isParallelEndo`,
  `tachibanaOp_adjoint_add_tachibanaOp_eq_zero`.
-/

public section

open Bundle FiberBundle VectorField TauCeti.Manifold
open scoped ContDiff Manifold

noncomputable section

namespace Papers.arxiv_2206_00957

section AdjointAndMetallicLike

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Two smooth tangent bundle endomorphisms `A` and `B` form a `g`-adjoint pair when
`g x (A x u) v = g x u (B x v)` at every point `x` and for all tangent vectors `u, v`. -/
def IsAdjointEndoPair (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (A B : Cₛ^∞⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯) : Prop :=
  ∀ (x : M) (u v : TangentSpace I x), g x (A x u) v = g x u (B x v)

/-- Unfolding lemma for `IsAdjointEndoPair`. -/
theorem isAdjointEndoPair_def (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (A B : Cₛ^∞⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯) :
    IsAdjointEndoPair g A B ↔
      ∀ (x : M) (u v : TangentSpace I x), g x (A x u) v = g x u (B x v) :=
  Iff.rfl

/-- Pointwise characterization of `IsAdjointEndoPair`. -/
theorem isAdjointEndoPair_iff (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (A B : Cₛ^∞⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯) :
    IsAdjointEndoPair g A B ↔
      ∀ (x : M) (u v : TangentSpace I x), g x (A x u) v = g x u (B x v) :=
  Iff.rfl

/-- Applying a `g`-adjoint pair moves between the two arguments of `g`. -/
theorem IsAdjointEndoPair.apply_eq
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {A B : Cₛ^∞⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯}
    (h : IsAdjointEndoPair g A B) (x : M) (u v : TangentSpace I x) :
    g x (A x u) v = g x u (B x v) :=
  h x u v

/-- Because `g` is symmetric, the `g`-adjoint relation is symmetric in `A` and `B`. -/
theorem IsAdjointEndoPair.symm
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {A B : Cₛ^∞⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯}
    (h : IsAdjointEndoPair g A B) : IsAdjointEndoPair g B A := by
  intro x u v
  rw [g.apply_comm x (B x u) v, ← h x v u, g.apply_comm]

/-- Symmetry equivalence for `IsAdjointEndoPair`. -/
theorem isAdjointEndoPair_comm (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (A B : Cₛ^∞⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯) :
    IsAdjointEndoPair g A B ↔ IsAdjointEndoPair g B A :=
  ⟨IsAdjointEndoPair.symm, IsAdjointEndoPair.symm⟩

/-- By nondegeneracy of `g`, any `g`-adjoint of an endomorphism `A` is unique. -/
theorem IsAdjointEndoPair.eq
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {A B₁ B₂ : Cₛ^∞⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯}
    (h1 : IsAdjointEndoPair g A B₁) (h2 : IsAdjointEndoPair g A B₂) : B₁ = B₂ := by
  apply ContMDiffSection.ext
  intro x
  ext v
  rw [← sub_eq_zero]
  refine (g.nondegenerate x).2 _ fun u ↦ ?_
  change g x u (B₁ x v - B₂ x v) = 0
  rw [map_sub, ← h1 x u v, ← h2 x u v, sub_self]

/-- An endomorphism is `g`-self-adjoint iff it forms a `g`-adjoint pair with itself. -/
theorem isSelfAdjointEndo_iff_isAdjointEndoPair_self
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (A : Cₛ^∞⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯) :
    IsSelfAdjointEndo g A ↔ IsAdjointEndoPair g A A := by
  rw [isSelfAdjointEndo_iff, isAdjointEndoPair_iff]

private lemma isAdjointEndoPair_sq_aux
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {J : MetallicStructure I M}
    {JStar : Cₛ^∞⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯}
    (hAdj : IsAdjointEndoPair g J.toContMDiffSection JStar)
    (x : M) (v : TangentSpace I x) :
    JStar x (JStar x v) = J.p • JStar x v + J.q • v := by
  rw [← sub_eq_zero]
  refine (g.nondegenerate x).2 _ fun u ↦ ?_
  change g x u (JStar x (JStar x v) - (J.p • JStar x v + J.q • v)) = 0
  have h1 := hAdj x (J x u) v
  have h2 := hAdj x u (JStar x v)
  have h3 := hAdj x u v
  simp only [MetallicStructure.toContMDiffSection_apply, J.apply_apply, map_add, map_smul,
    add_apply, smul_apply, smul_eq_mul] at h1 h2 h3
  rw [h3] at h1
  rw [map_sub, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  linarith

/-- Promote any smooth `g`-adjoint `JStar` of a metallic structure `J` to a `MetallicStructure`
with the same polynomial parameters `J.p` and `J.q`. -/
def toMetallicStructureOfIsAdjointEndoPair
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (J : MetallicStructure I M)
    (JStar : Cₛ^∞⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯)
    (hAdj : IsAdjointEndoPair g J.toContMDiffSection JStar) : MetallicStructure I M where
  toContMDiffSection := JStar
  bijective x := by
    by_cases hq : J.q = 0
    · have hEq : JStar x = J x := by
        ext v
        rw [← sub_eq_zero]
        refine (g.nondegenerate x).2 _ fun u ↦ ?_
        change g x u (JStar x v - J x v) = 0
        rw [map_sub, ← hAdj x u v]
        simp only [MetallicStructure.toContMDiffSection_apply,
          J.apply_eq_p_smul_of_q_eq_zero hq, map_smul, smul_apply, g.apply_comm x u, sub_self]
      rw [hEq]
      exact J.bijective x
    · refine Function.bijective_iff_has_inverse.mpr
        ⟨fun v ↦ J.q⁻¹ • (JStar x v - J.p • v), ?_, ?_⟩
      · intro v
        dsimp only
        rw [isAdjointEndoPair_sq_aux hAdj x v, add_sub_cancel_left, smul_smul,
          inv_mul_cancel₀ hq, one_smul]
      · intro v
        dsimp only
        rw [map_smul, map_sub, map_smul, isAdjointEndoPair_sq_aux hAdj x v]
        simp only [smul_sub, smul_add, smul_smul, inv_mul_cancel₀ hq, one_smul]
        module
  p := J.p
  q := J.q
  sq_eq x v := isAdjointEndoPair_sq_aux hAdj x v

/-- Underlying smooth endomorphism section of `toMetallicStructureOfIsAdjointEndoPair`. -/
theorem toMetallicStructureOfIsAdjointEndoPair_toContMDiffSection
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (J : MetallicStructure I M)
    (JStar : Cₛ^∞⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯)
    (hAdj : IsAdjointEndoPair g J.toContMDiffSection JStar) :
    (toMetallicStructureOfIsAdjointEndoPair g J JStar hAdj).toContMDiffSection = JStar := by
  rw [toMetallicStructureOfIsAdjointEndoPair]

@[simp]
theorem toMetallicStructureOfIsAdjointEndoPair_apply
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (J : MetallicStructure I M)
    (JStar : Cₛ^∞⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯)
    (hAdj : IsAdjointEndoPair g J.toContMDiffSection JStar) (x : M) :
    toMetallicStructureOfIsAdjointEndoPair g J JStar hAdj x = JStar x := by
  rw [toMetallicStructureOfIsAdjointEndoPair]

@[simp]
theorem toMetallicStructureOfIsAdjointEndoPair_p
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (J : MetallicStructure I M)
    (JStar : Cₛ^∞⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯)
    (hAdj : IsAdjointEndoPair g J.toContMDiffSection JStar) :
    (toMetallicStructureOfIsAdjointEndoPair g J JStar hAdj).p = J.p := by
  rw [toMetallicStructureOfIsAdjointEndoPair]

@[simp]
theorem toMetallicStructureOfIsAdjointEndoPair_q
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (J : MetallicStructure I M)
    (JStar : Cₛ^∞⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯)
    (hAdj : IsAdjointEndoPair g J.toContMDiffSection JStar) :
    (toMetallicStructureOfIsAdjointEndoPair g J JStar hAdj).q = J.q := by
  rw [toMetallicStructureOfIsAdjointEndoPair]

/-- Every `g`-adjoint `JStar` of a metallic structure `J` satisfies the same quadratic polynomial
identity `(J*)^2 = p J* + q I`. -/
theorem isAdjointEndoPair_sq_eq
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (J : MetallicStructure I M)
    (JStar : Cₛ^∞⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯)
    (hAdj : IsAdjointEndoPair g J.toContMDiffSection JStar)
    (x : M) (v : TangentSpace I x) :
    JStar x (JStar x v) = J.p • JStar x v + J.q • v :=
  isAdjointEndoPair_sq_aux hAdj x v

/-- Pairing `J x u` and `JStar x v` satisfies
`g x (J x u) (JStar x v) = J.p * g x u (JStar x v) + J.q * g x u v`. -/
theorem apply_eq_add_of_isAdjointEndoPair
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (J : MetallicStructure I M)
    (JStar : Cₛ^∞⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯)
    (hAdj : IsAdjointEndoPair g J.toContMDiffSection JStar)
    (x : M) (u v : TangentSpace I x) :
    g x (J x u) (JStar x v) = J.p * g x u (JStar x v) + J.q * g x u v := by
  rw [hAdj x u (JStar x v), isAdjointEndoPair_sq_eq g J JStar hAdj x v, map_add, map_smul,
    map_smul, smul_eq_mul, smul_eq_mul]

private lemma mdifferentiableAt_endoSection
    (A : Cₛ^∞⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯) (x : M) :
    MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun z ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y (A y)) x :=
  A.contMDiff.mdifferentiableAt (by simp)

end AdjointAndMetallicLike

section FiniteDimensional

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- The constructive `g`-adjoint `A*` of a smooth tangent bundle endomorphism `A`, defined
pointwise via the musical inverse of `g` by `v ↦ (g x).inverse ((g x v).comp (A x))`. -/
def metricAdjoint (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (A : Cₛ^∞⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯) :
    Cₛ^∞⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯ where
  toFun x := (g x).inverse.comp ((ContinuousLinearMap.precomp ℝ (A x)).comp (g x))
  contMDiff_toFun := by
    have := FiniteDimensional.completeSpace ℝ E
    refine (TauCeti.contMDiff_hom_bundle_iff (IB := I) (F₁ := E) (F₂ := E) (n := ∞)
      (E₁ := TangentSpace I) (E₂ := TangentSpace I) _).2 ?_
    have hp1 : ContMDiff (I.prod 𝓘(ℝ, E)) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
        (fun p : TotalSpace E (TangentSpace I) ↦
          TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun y ↦ TangentSpace I y →L[ℝ] ℝ) p.proj
            (g p.proj p.2)) :=
      (g.contMDiff.comp (contMDiff_proj (TangentSpace I))).clm_bundle_apply contMDiff_id
    have hp2 : ContMDiff (I.prod 𝓘(ℝ, E)) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
        (fun p : TotalSpace E (TangentSpace I) ↦
          TotalSpace.mk' (E →L[ℝ] E) (E := fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y)
            p.proj (A p.proj)) :=
      A.contMDiff.comp (contMDiff_proj (TangentSpace I))
    have hp3 : ContMDiff (I.prod 𝓘(ℝ, E)) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
        (fun p : TotalSpace E (TangentSpace I) ↦
          TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun y ↦ TangentSpace I y →L[ℝ] ℝ) p.proj
            ((g p.proj p.2).comp (A p.proj))) :=
      ContMDiff.clm_bundle_comp (V₃ := Bundle.Trivial M ℝ) hp1 hp2
    have hpInv : ContMDiff (I.prod 𝓘(ℝ, E)) (I.prod 𝓘(ℝ, (E →L[ℝ] ℝ) →L[ℝ] E)) ∞
        (fun p : TotalSpace E (TangentSpace I) ↦
          TotalSpace.mk' ((E →L[ℝ] ℝ) →L[ℝ] E)
            (E := fun y ↦ (TangentSpace I y →L[ℝ] ℝ) →L[ℝ] TangentSpace I y)
            p.proj (g p.proj).inverse) :=
      g.contMDiff_inverse.comp (contMDiff_proj (TangentSpace I))
    exact ContMDiff.clm_bundle_apply
      (F₁ := E →L[ℝ] ℝ) (E₁ := fun y ↦ TangentSpace I y →L[ℝ] ℝ)
      (F₂ := E) (E₂ := TangentSpace I) hpInv hp3

/-- Pointwise operator formula for `metricAdjoint`. -/
theorem metricAdjoint_apply (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (A : Cₛ^∞⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯) (x : M) :
    metricAdjoint g A x =
      (g x).inverse.comp ((ContinuousLinearMap.precomp ℝ (A x)).comp (g x)) := by
  rw [metricAdjoint]
  rfl

/-- Pairing with `metricAdjoint` in the second argument moves `A` to the first argument. -/
@[simp]
theorem apply_metricAdjoint_right (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (A : Cₛ^∞⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯)
    (x : M) (u v : TangentSpace I x) :
    g x u (metricAdjoint g A x v) = g x (A x u) v := by
  rw [metricAdjoint_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    g.inverse_apply, g.apply_apply_sharp]
  exact g.apply_comm x v (A x u)

/-- Pairing with `metricAdjoint` in the first argument moves `A` to the second argument. -/
theorem apply_metricAdjoint_left (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (A : Cₛ^∞⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯)
    (x : M) (u v : TangentSpace I x) :
    g x (metricAdjoint g A x u) v = g x u (A x v) := by
  rw [g.apply_comm, apply_metricAdjoint_right, g.apply_comm]

/-- Any smooth endomorphism `A` forms a `g`-adjoint pair with `metricAdjoint g A`. -/
theorem isAdjointEndoPair_metricAdjoint (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (A : Cₛ^∞⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯) :
    IsAdjointEndoPair g A (metricAdjoint g A) :=
  fun x u v ↦ (apply_metricAdjoint_right g A x u v).symm

/-- Taking the `g`-adjoint twice recovers the original endomorphism. -/
@[simp]
theorem metricAdjoint_metricAdjoint (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (A : Cₛ^∞⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯) :
    metricAdjoint g (metricAdjoint g A) = A :=
  (isAdjointEndoPair_metricAdjoint g (metricAdjoint g A)).eq
    (isAdjointEndoPair_metricAdjoint g A).symm

/-- Any smooth `g`-adjoint `B` of `A` equals `metricAdjoint g A`. -/
theorem IsAdjointEndoPair.eq_metricAdjoint
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {A B : Cₛ^∞⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯}
    (h : IsAdjointEndoPair g A B) : B = metricAdjoint g A :=
  h.eq (isAdjointEndoPair_metricAdjoint g A)

/-- An endomorphism is `g`-self-adjoint iff it equals its own `metricAdjoint`. -/
theorem isSelfAdjointEndo_iff_metricAdjoint_eq
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (A : Cₛ^∞⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯) :
    IsSelfAdjointEndo g A ↔ metricAdjoint g A = A := by
  rw [isSelfAdjointEndo_iff_isAdjointEndoPair_self]
  refine ⟨fun h ↦ h.eq_metricAdjoint.symm, fun h x u v ↦ ?_⟩
  conv_lhs => rw [← h]
  exact apply_metricAdjoint_left g A x u v

/-- The canonical adjoint metallic structure `J*` associated to a metallic structure `J` and a
smooth nondegenerate metric `g`. -/
def adjointMetallicStructure (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (J : MetallicStructure I M) : MetallicStructure I M :=
  toMetallicStructureOfIsAdjointEndoPair g J (metricAdjoint g J.toContMDiffSection)
    (isAdjointEndoPair_metricAdjoint g J.toContMDiffSection)

/-- Underlying smooth endomorphism section of `adjointMetallicStructure`. -/
theorem adjointMetallicStructure_toContMDiffSection
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (J : MetallicStructure I M) :
    (adjointMetallicStructure g J).toContMDiffSection = metricAdjoint g J.toContMDiffSection := by
  rw [adjointMetallicStructure, toMetallicStructureOfIsAdjointEndoPair_toContMDiffSection]

@[simp]
theorem adjointMetallicStructure_apply
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (J : MetallicStructure I M) (x : M) :
    adjointMetallicStructure g J x = metricAdjoint g J.toContMDiffSection x := by
  rw [adjointMetallicStructure, toMetallicStructureOfIsAdjointEndoPair_apply]

@[simp]
theorem adjointMetallicStructure_p
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (J : MetallicStructure I M) :
    (adjointMetallicStructure g J).p = J.p := by
  rw [adjointMetallicStructure, toMetallicStructureOfIsAdjointEndoPair_p]

@[simp]
theorem adjointMetallicStructure_q
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (J : MetallicStructure I M) :
    (adjointMetallicStructure g J).q = J.q := by
  rw [adjointMetallicStructure, toMetallicStructureOfIsAdjointEndoPair_q]

/-- `J` and `adjointMetallicStructure g J` form a `g`-adjoint pair. -/
theorem isAdjointEndoPair_adjointMetallicStructure
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (J : MetallicStructure I M) :
    IsAdjointEndoPair g J.toContMDiffSection (adjointMetallicStructure g J).toContMDiffSection :=
  isAdjointEndoPair_metricAdjoint g J.toContMDiffSection

/-- Taking `adjointMetallicStructure g` twice recovers `J`. -/
@[simp]
theorem adjointMetallicStructure_adjointMetallicStructure
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (J : MetallicStructure I M) :
    adjointMetallicStructure g (adjointMetallicStructure g J) = J := by
  ext x v
  · exact congr($(metricAdjoint_metricAdjoint g J.toContMDiffSection) x v)
  · simp
  · simp

/-- When `J.q ≠ 0`, the inverse of the adjoint metallic structure `J*` is
`(J*)⁻¹ = J.q⁻¹ • J* - (J.p / J.q) • I`. -/
theorem isAdjointEndoPair_inv_eq_of_q_ne_zero
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (J : MetallicStructure I M)
    (JStar : Cₛ^∞⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯)
    (hAdj : IsAdjointEndoPair g J.toContMDiffSection JStar) (hq : J.q ≠ 0)
    (x : M) (v : TangentSpace I x) :
    (toMetallicStructureOfIsAdjointEndoPair g J JStar hAdj).inv x v =
      J.q⁻¹ • JStar x v - (J.p / J.q) • v := by
  let JStarM := toMetallicStructureOfIsAdjointEndoPair g J JStar hAdj
  change JStarM.inv x v = _
  have hq' : JStarM.q ≠ 0 := hq
  rw [JStarM.inv_apply_of_q_ne_zero hq' x v]
  simp only [JStarM, toMetallicStructureOfIsAdjointEndoPair_apply,
    toMetallicStructureOfIsAdjointEndoPair_p, toMetallicStructureOfIsAdjointEndoPair_q,
    smul_sub, smul_smul, div_eq_mul_inv, mul_comm J.p J.q⁻¹]

/-- When `J.q = 0`, the inverse of the adjoint metallic structure `J*` is `J.p⁻¹ • I`. -/
theorem isAdjointEndoPair_inv_eq_of_q_eq_zero
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (J : MetallicStructure I M)
    (JStar : Cₛ^∞⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯)
    (hAdj : IsAdjointEndoPair g J.toContMDiffSection JStar) (hq : J.q = 0)
    (x : M) (v : TangentSpace I x) :
    (toMetallicStructureOfIsAdjointEndoPair g J JStar hAdj).inv x v = J.p⁻¹ • v :=
  (toMetallicStructureOfIsAdjointEndoPair g J JStar hAdj).inv_apply_of_q_eq_zero hq x v

/-- The inverses of a `g`-adjoint metallic pair form a `g`-adjoint pair (for both `J.q ≠ 0` and
`J.q = 0`). -/
theorem isAdjointEndoPair_inv
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (J : MetallicStructure I M)
    (JStar : Cₛ^∞⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯)
    (hAdj : IsAdjointEndoPair g J.toContMDiffSection JStar) :
    IsAdjointEndoPair g J.inv.toContMDiffSection
      (toMetallicStructureOfIsAdjointEndoPair g J JStar hAdj).inv.toContMDiffSection := by
  let JStarM := toMetallicStructureOfIsAdjointEndoPair g J JStar hAdj
  intro x u v
  simp only [MetallicStructure.toContMDiffSection_apply]
  calc g x (J.inv x u) v
      = g x (J.inv x u) (JStarM x (JStarM.inv x v)) := by rw [JStarM.apply_inv_apply]
    _ = g x (J x (J.inv x u)) (JStarM.inv x v) := (hAdj x (J.inv x u) (JStarM.inv x v)).symm
    _ = g x u (JStarM.inv x v) := by rw [J.apply_inv_apply]

private lemma apply_hom_adjoint_aux
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    {A B : Cₛ^∞⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯}
    (hAdj : IsAdjointEndoPair g A B) (x : M) (u v w : TangentSpace I x) :
    g x (cov.hom cov B x u v) w =
      g x v ((g.conjugateConnection cov).hom (g.conjugateConnection cov) A x u w) := by
  have := FiniteDimensional.completeSpace ℝ E
  let V : Π y : M, TangentSpace I y := extend E v
  let W : Π y : M, TangentSpace I y := extend E w
  have hV : MDiffAt (T% V) x := mdifferentiableAt_extend ..
  have hW : MDiffAt (T% W) x := mdifferentiableAt_extend ..
  have hAmd := mdifferentiableAt_endoSection A x
  have hBmd := mdifferentiableAt_endoSection B x
  have hBV : MDiffAt (T% fun y ↦ B y (V y)) x := hBmd.clm_bundle_apply hV
  have hAW : MDiffAt (T% fun y ↦ A y (W y)) x := hAmd.clm_bundle_apply hW
  let covStar := g.conjugateConnection cov
  have hconj := (g.areConjugateConnections_iff cov covStar).mp
    (g.areConjugateConnections_conjugateConnection cov)
  have h1 : mvfderiv I (fun y ↦ g y (B y (V y)) (W y)) x u =
      g x (cov (fun y ↦ B y (V y)) x u) w + g x (B x v) (covStar W x u) := by
    simpa [V, W] using hconj hBV hW u
  have h2 : mvfderiv I (fun y ↦ g y (V y) (A y (W y))) x u =
      g x (cov V x u) (A x w) + g x v (covStar (fun y ↦ A y (W y)) x u) := by
    simpa [V, W] using hconj hV hAW u
  have hpair : (fun y ↦ g y (B y (V y)) (W y)) = fun y ↦ g y (V y) (A y (W y)) :=
    funext fun y ↦ hAdj.symm.apply_eq y (V y) (W y)
  have hcov : cov.hom cov B x u v = cov (fun y ↦ B y (V y)) x u - B x (cov V x u) := by
    simpa [V] using cov.hom_apply cov hBmd hV u
  have hcovStar : covStar.hom covStar A x u w =
      covStar (fun y ↦ A y (W y)) x u - A x (covStar W x u) := by
    simpa [W] using covStar.hom_apply covStar hAmd hW u
  rw [hcov, hcovStar, map_sub, sub_apply, map_sub]
  have h12 : g x (cov (fun y ↦ B y (V y)) x u) w + g x (B x v) (covStar W x u) =
      g x (cov V x u) (A x w) + g x v (covStar (fun y ↦ A y (W y)) x u) := by
    rw [← h1, hpair, h2]
  rw [hAdj.symm.apply_eq x (cov V x u) w]
  rw [hAdj.symm.apply_eq x v (covStar W x u)] at h12
  linarith

/-- Pairing `(∇_u J*) v` with `w` under `g` equals pairing `v` with `(∇*_u J) w`. -/
theorem apply_hom_adjoint_eq
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (J : MetallicStructure I M)
    (JStar : Cₛ^∞⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯)
    (hAdj : IsAdjointEndoPair g J.toContMDiffSection JStar)
    (x : M) (u v w : TangentSpace I x) :
    g x (cov.hom cov JStar x u v) w =
      g x v ((g.conjugateConnection cov).hom (g.conjugateConnection cov)
        J.toContMDiffSection x u w) :=
  apply_hom_adjoint_aux g cov hAdj x u v w

/-- Pairing `(∇*_u J*) v` with `w` under `g` equals pairing `v` with `(∇_u J) w`. -/
theorem apply_hom_conjugateConnection_adjoint_eq
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (J : MetallicStructure I M)
    (JStar : Cₛ^∞⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯)
    (hAdj : IsAdjointEndoPair g J.toContMDiffSection JStar)
    (x : M) (u v w : TangentSpace I x) :
    g x ((g.conjugateConnection cov).hom (g.conjugateConnection cov) JStar x u v) w =
      g x v (cov.hom cov J.toContMDiffSection x u w) := by
  simpa only [g.conjugateConnection_conjugateConnection cov] using
    apply_hom_adjoint_eq g (g.conjugateConnection cov) J JStar hAdj x u v w

private lemma isParallelEndo_iff_conjugateConnection_aux
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    {A B : Cₛ^∞⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯}
    (hAdj : IsAdjointEndoPair g A B) :
    IsParallelEndo cov B ↔ IsParallelEndo (g.conjugateConnection cov) A := by
  rw [isParallelEndo_def, isParallelEndo_def]
  constructor
  · intro h x
    ext u w
    refine (g.nondegenerate x).2 _ fun v ↦ ?_
    change g x v ((g.conjugateConnection cov).hom (g.conjugateConnection cov) A x u w) = 0
    rw [← apply_hom_adjoint_aux g cov hAdj x u v w, h x]
    simp
  · intro h x
    ext u v
    refine (g.nondegenerate x).1 _ fun w ↦ ?_
    change g x (cov.hom cov B x u v) w = 0
    rw [apply_hom_adjoint_aux g cov hAdj x u v w, h x]
    simp

/-- `cov` is a `J*`-connection (`∇ J* = 0`) iff `g.conjugateConnection cov` is a `J`-connection
(`∇* J = 0`). -/
theorem isParallelEndo_adjoint_iff_conjugateConnection
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (J : MetallicStructure I M)
    (JStar : Cₛ^∞⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯)
    (hAdj : IsAdjointEndoPair g J.toContMDiffSection JStar) :
    IsParallelEndo cov JStar ↔ IsParallelEndo (g.conjugateConnection cov) J.toContMDiffSection :=
  isParallelEndo_iff_conjugateConnection_aux g cov hAdj

/-- `cov` is a `J`-connection (`∇ J = 0`) iff `g.conjugateConnection cov` is a `J*`-connection
(`∇* J* = 0`). -/
theorem isParallelEndo_iff_conjugateConnection_adjoint
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (J : MetallicStructure I M)
    (JStar : Cₛ^∞⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯)
    (hAdj : IsAdjointEndoPair g J.toContMDiffSection JStar) :
    IsParallelEndo cov J.toContMDiffSection ↔ IsParallelEndo (g.conjugateConnection cov) JStar := by
  simpa only [g.conjugateConnection_conjugateConnection cov] using
    (isParallelEndo_adjoint_iff_conjugateConnection g (g.conjugateConnection cov)
      J JStar hAdj).symm

/-- If both `(∇, J*)` and `(∇*, J)` are Codazzi-coupled, then `∇ J* = ∇* J`. -/
theorem hom_adjoint_eq_of_isCodazziEndo
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (J : MetallicStructure I M)
    (JStar : Cₛ^∞⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯)
    (hAdj : IsAdjointEndoPair g J.toContMDiffSection JStar)
    (h1 : IsCodazziEndo cov JStar)
    (h2 : IsCodazziEndo (g.conjugateConnection cov) J.toContMDiffSection)
    (x : M) :
    cov.hom cov JStar x =
      (g.conjugateConnection cov).hom (g.conjugateConnection cov) J.toContMDiffSection x := by
  ext u v
  rw [← sub_eq_zero]
  refine (g.nondegenerate x).1 _ fun w ↦ ?_
  change g x (cov.hom cov JStar x u v -
    (g.conjugateConnection cov).hom (g.conjugateConnection cov) J.toContMDiffSection x u v) w = 0
  rw [map_sub, sub_apply, sub_eq_zero]
  let covStar := g.conjugateConnection cov
  have ha := apply_hom_adjoint_eq g cov J JStar hAdj x
  calc g x (cov.hom cov JStar x u v) w
      = g x v (covStar.hom covStar J.toContMDiffSection x u w) := ha u v w
    _ = g x v (covStar.hom covStar J.toContMDiffSection x w u) := by rw [h2.hom_comm x u w]
    _ = g x (cov.hom cov JStar x w v) u := (ha w v u).symm
    _ = g x (cov.hom cov JStar x v w) u := by rw [h1.hom_comm x w v]
    _ = g x w (covStar.hom covStar J.toContMDiffSection x v u) := ha v w u
    _ = g x w (covStar.hom covStar J.toContMDiffSection x u v) := by rw [h2.hom_comm x v u]
    _ = g x (covStar.hom covStar J.toContMDiffSection x u v) w := g.apply_comm ..

/-- If both `(∇*, J*)` and `(∇, J)` are Codazzi-coupled, then `∇* J* = ∇ J`. -/
theorem hom_conjugateConnection_adjoint_eq_of_isCodazziEndo
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (J : MetallicStructure I M)
    (JStar : Cₛ^∞⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯)
    (hAdj : IsAdjointEndoPair g J.toContMDiffSection JStar)
    (h1 : IsCodazziEndo (g.conjugateConnection cov) JStar)
    (h2 : IsCodazziEndo cov J.toContMDiffSection)
    (x : M) :
    (g.conjugateConnection cov).hom (g.conjugateConnection cov) JStar x =
      cov.hom cov J.toContMDiffSection x := by
  simpa only [g.conjugateConnection_conjugateConnection cov] using
    hom_adjoint_eq_of_isCodazziEndo g (g.conjugateConnection cov) J JStar hAdj h1
      (by simpa only [g.conjugateConnection_conjugateConnection cov] using h2) x

private lemma derivBilinearTensor_adjoint_left_aux
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    {A B : Cₛ^∞⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯}
    (hAdj : IsAdjointEndoPair g A B)
    (x : M) (u v w : TangentSpace I x) :
    cov.derivBilinearTensor g x (A x u) v w =
      cov.derivBilinearTensor g x u (B x v) w +
        g x v ((g.conjugateConnection cov).hom (g.conjugateConnection cov) A x w u -
          cov.hom cov A x w u) := by
  have := FiniteDimensional.completeSpace ℝ E
  let U : Π y : M, TangentSpace I y := extend E u
  let V : Π y : M, TangentSpace I y := extend E v
  have hU : MDiffAt (T% U) x := mdifferentiableAt_extend ..
  have hV : MDiffAt (T% V) x := mdifferentiableAt_extend ..
  have hAmd := mdifferentiableAt_endoSection A x
  have hBmd := mdifferentiableAt_endoSection B x
  have hAU : MDiffAt (T% fun y ↦ A y (U y)) x := hAmd.clm_bundle_apply hU
  have hBV : MDiffAt (T% fun y ↦ B y (V y)) x := hBmd.clm_bundle_apply hV
  have hpair : (fun y ↦ g y (A y (U y)) (V y)) = fun y ↦ g y (U y) (B y (V y)) :=
    funext fun y ↦ hAdj.apply_eq y (U y) (V y)
  have hc1 : cov.derivBilinearTensor g x (A x u) v w =
      mvfderiv I (fun y ↦ g y (A y (U y)) (V y)) x w -
        g x (cov (fun y ↦ A y (U y)) x w) v - g x (A x u) (cov V x w) := by
    simpa [U, V] using cov.derivBilinearTensor_apply (fun _ _ ↦ g.mdifferentiableAt_apply) hAU hV w
  have hc2 : cov.derivBilinearTensor g x u (B x v) w =
      mvfderiv I (fun y ↦ g y (U y) (B y (V y))) x w -
        g x (cov U x w) (B x v) - g x u (cov (fun y ↦ B y (V y)) x w) := by
    simpa [U, V] using cov.derivBilinearTensor_apply (fun _ _ ↦ g.mdifferentiableAt_apply) hU hBV w
  have hhomA : cov.hom cov A x w u = cov (fun y ↦ A y (U y)) x w - A x (cov U x w) := by
    simpa [U] using cov.hom_apply cov hAmd hU w
  have hhomB : cov.hom cov B x w v = cov (fun y ↦ B y (V y)) x w - B x (cov V x w) := by
    simpa [V] using cov.hom_apply cov hBmd hV w
  have hadjB := apply_hom_adjoint_aux g cov hAdj x w v u
  have heq1 : g x (cov U x w) (B x v) = g x (A x (cov U x w)) v :=
    (hAdj.apply_eq x (cov U x w) v).symm
  have heq2 : g x (A x u) (cov V x w) = g x u (B x (cov V x w)) :=
    hAdj.apply_eq x u (cov V x w)
  have heq3 : g x v (cov.hom cov A x w u) =
      g x (cov (fun y ↦ A y (U y)) x w) v - g x (A x (cov U x w)) v := by
    rw [hhomA, map_sub, g.apply_comm x v, g.apply_comm x v]
  have heq4 : g x v ((g.conjugateConnection cov).hom (g.conjugateConnection cov) A x w u) =
      g x u (cov (fun y ↦ B y (V y)) x w) - g x u (B x (cov V x w)) := by
    rw [← hadjB, hhomB, map_sub, sub_apply, g.apply_comm x _ u, g.apply_comm x _ u]
  rw [hc1, hc2, hpair, map_sub]
  linarith

/-- Cubic tensor transformation identity for `C = cov.derivBilinearTensor g`:
`C(J u, v, w) = C(u, J* v, w) + g(v, (∇*_w J) u - (∇_w J) u)`. -/
theorem derivBilinearTensor_adjoint_left
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (J : MetallicStructure I M)
    (JStar : Cₛ^∞⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯)
    (hAdj : IsAdjointEndoPair g J.toContMDiffSection JStar)
    (x : M) (u v w : TangentSpace I x) :
    cov.derivBilinearTensor g x (J x u) v w =
      cov.derivBilinearTensor g x u (JStar x v) w +
        g x v ((g.conjugateConnection cov).hom (g.conjugateConnection cov)
          J.toContMDiffSection x w u - cov.hom cov J.toContMDiffSection x w u) :=
  derivBilinearTensor_adjoint_left_aux g cov hAdj x u v w

/-- Cubic tensor transformation identity for
`C* = (g.conjugateConnection cov).derivBilinearTensor g`:
`C*(J u, v, w) = C*(u, J* v, w) + g(u, (∇*_w J*) v - (∇_w J*) v)`. -/
theorem derivBilinearTensor_conjugateConnection_adjoint_left
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (J : MetallicStructure I M)
    (JStar : Cₛ^∞⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯)
    (hAdj : IsAdjointEndoPair g J.toContMDiffSection JStar)
    (x : M) (u v w : TangentSpace I x) :
    (g.conjugateConnection cov).derivBilinearTensor g x (J x u) v w =
      (g.conjugateConnection cov).derivBilinearTensor g x u (JStar x v) w +
        g x u ((g.conjugateConnection cov).hom (g.conjugateConnection cov) JStar x w v -
          cov.hom cov JStar x w v) := by
  simp only [g.derivBilinearTensor_conjugateConnection, neg_apply]
  have hmain := derivBilinearTensor_adjoint_left g cov J JStar hAdj x u v w
  have h1 := apply_hom_conjugateConnection_adjoint_eq g cov J JStar hAdj x w v u
  have h2 := apply_hom_adjoint_eq g cov J JStar hAdj x w v u
  rw [map_sub] at hmain
  rw [map_sub, g.apply_comm x u, g.apply_comm x u, h1, h2]
  linarith

/-- When `∇ J = 0` and `∇ J* = 0`, we have
`C(J u, v, w) = C(u, J* v, w) = -C*(J u, v, w) = -C*(u, J* v, w)`. -/
theorem derivBilinearTensor_eq_of_isAdjointEndoPair_of_isParallelEndo
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (J : MetallicStructure I M)
    (JStar : Cₛ^∞⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯)
    (hAdj : IsAdjointEndoPair g J.toContMDiffSection JStar)
    (hparJ : IsParallelEndo cov J.toContMDiffSection)
    (hparJStar : IsParallelEndo cov JStar)
    (x : M) (u v w : TangentSpace I x) :
    cov.derivBilinearTensor g x (J x u) v w = cov.derivBilinearTensor g x u (JStar x v) w ∧
      cov.derivBilinearTensor g x u (JStar x v) w =
        -(g.conjugateConnection cov).derivBilinearTensor g x (J x u) v w ∧
      -(g.conjugateConnection cov).derivBilinearTensor g x (J x u) v w =
        -(g.conjugateConnection cov).derivBilinearTensor g x u (JStar x v) w := by
  have hparStarJ : IsParallelEndo (g.conjugateConnection cov) J.toContMDiffSection :=
    (isParallelEndo_adjoint_iff_conjugateConnection g cov J JStar hAdj).mp hparJStar
  have h1 : cov.derivBilinearTensor g x (J x u) v w =
      cov.derivBilinearTensor g x u (JStar x v) w := by
    rw [derivBilinearTensor_adjoint_left g cov J JStar hAdj x u v w,
      hparStarJ.hom_eq_zero x, hparJ.hom_eq_zero x]
    simp
  have h2 : cov.derivBilinearTensor g x u (JStar x v) w =
      -(g.conjugateConnection cov).derivBilinearTensor g x (J x u) v w := by
    simp only [g.derivBilinearTensor_conjugateConnection, neg_apply, neg_neg]
    exact h1.symm
  have h3 : -(g.conjugateConnection cov).derivBilinearTensor g x (J x u) v w =
      -(g.conjugateConnection cov).derivBilinearTensor g x u (JStar x v) w := by
    simp only [g.derivBilinearTensor_conjugateConnection, neg_apply, neg_neg]
    exact h1
  exact ⟨h1, h2, h3⟩

private lemma tachibanaOp_of_isAdjointEndoPair_of_isParallelEndo
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {A B : Cₛ^∞⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯}
    (hAdj : IsAdjointEndoPair g B A)
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    (ht : cov.IsTorsionFree) (hparA : IsParallelEndo cov A) (hparB : IsParallelEndo cov B)
    (hcod : g.IsCodazziPair cov)
    {X Y Z : Π x : M, TangentSpace I x} {x : M}
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) (hZ : MDiffAt (T% Z) x) :
    tachibanaOp g A X Y Z x = g x (Y x) (A x (cov Z x (X x)) - B x (cov Z x (X x))) := by
  have := FiniteDimensional.completeSpace ℝ E
  have hAX : MDiffAt (T% fun y ↦ A y (X y)) x :=
    (mdifferentiableAt_endoSection A x).clm_bundle_apply hX
  have hBZ : MDiffAt (T% fun y ↦ B y (Z y)) x :=
    (mdifferentiableAt_endoSection B x).clm_bundle_apply hZ
  have hpair : (fun y ↦ g y (A y (Y y)) (Z y)) = fun y ↦ g y (Y y) (B y (Z y)) :=
    funext fun y ↦ hAdj.symm.apply_eq y (Y y) (Z y)
  have hm1 := cov.derivBilinearTensor_apply (fun _ _ ↦ g.mdifferentiableAt_apply) hY hZ (A x (X x))
  have hm2 := cov.derivBilinearTensor_apply (fun _ _ ↦ g.mdifferentiableAt_apply) hY hBZ (X x)
  have hbr (W : Π y : M, TangentSpace I y) (hW : MDiffAt (T% W) x) :
      mlieBracket I W (fun y ↦ A y (X y)) x - A x (mlieBracket I W X x) =
        A x (cov W x (X x)) - cov W x (A x (X x)) := by
    rw [← (CovariantDerivative.isTorsionFree_iff cov).mp ht hW hAX,
      ← (CovariantDerivative.isTorsionFree_iff cov).mp ht hW hX,
      map_sub, (isParallelEndo_iff_forall cov A).mp hparA hX (W x)]
    abel
  have hparStarB : IsParallelEndo (g.conjugateConnection cov) B :=
    (isParallelEndo_iff_conjugateConnection_aux g cov hAdj).mp hparA
  have hCeq1 : cov.derivBilinearTensor g x (B x (Z x)) (X x) (Y x) =
      cov.derivBilinearTensor g x (Z x) (A x (X x)) (Y x) := by
    rw [derivBilinearTensor_adjoint_left_aux g cov hAdj x (Z x) (X x) (Y x),
      hparStarB.hom_eq_zero x, hparB.hom_eq_zero x]
    simp
  have hCeq : cov.derivBilinearTensor g x (Y x) (Z x) (A x (X x)) =
      cov.derivBilinearTensor g x (Y x) (B x (Z x)) (X x) := by
    calc cov.derivBilinearTensor g x (Y x) (Z x) (A x (X x))
        = cov.derivBilinearTensor g x (Z x) (Y x) (A x (X x)) :=
            congr($(cov.derivBilinearTensor_apply_comm g.apply_comm (Y x) (Z x)) (A x (X x)))
      _ = cov.derivBilinearTensor g x (Z x) (A x (X x)) (Y x) :=
            isCodazziPair_derivBilinearTensor_swap_second_third hcod x (Z x) (Y x) (A x (X x))
      _ = cov.derivBilinearTensor g x (B x (Z x)) (X x) (Y x) := hCeq1.symm
      _ = cov.derivBilinearTensor g x (Y x) (X x) (B x (Z x)) :=
            isCodazziPair_derivBilinearTensor_swap_first_third hcod x (B x (Z x)) (X x) (Y x)
      _ = cov.derivBilinearTensor g x (Y x) (B x (Z x)) (X x) :=
            isCodazziPair_derivBilinearTensor_swap_second_third hcod x (Y x) (X x) (B x (Z x))
  have hm1' : mvfderiv I (fun y ↦ g y (Y y) (Z y)) x (A x (X x)) =
      cov.derivBilinearTensor g x (Y x) (Z x) (A x (X x)) +
        g x (cov Y x (A x (X x))) (Z x) + g x (Y x) (cov Z x (A x (X x))) := by
    linarith
  have hm2' : mvfderiv I (fun y ↦ g y (Y y) (B y (Z y))) x (X x) =
      cov.derivBilinearTensor g x (Y x) (B x (Z x)) (X x) +
        g x (cov Y x (X x)) (B x (Z x)) + g x (Y x) (B x (cov Z x (X x))) := by
    rw [(isParallelEndo_iff_forall cov B).mp hparB hZ (X x)] at hm2
    linarith
  have hcovY : g x (cov Y x (X x)) (B x (Z x)) = g x (A x (cov Y x (X x))) (Z x) :=
    (hAdj.symm.apply_eq x (cov Y x (X x)) (Z x)).symm
  rw [tachibanaOp_def, hpair, hbr Y hY, hbr Z hZ, hm1', hm2', hCeq, hcovY]
  simp only [map_sub, sub_apply]
  ring

/-- Expression for `Φ_{J*} g` when `∇ J = 0`, `∇ J* = 0`, `∇` is torsion-free, and `(g, ∇)` is
Codazzi-coupled. -/
theorem tachibanaOp_adjoint_eq_of_isParallelEndo
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (J : MetallicStructure I M)
    (JStar : Cₛ^∞⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯)
    (hAdj : IsAdjointEndoPair g J.toContMDiffSection JStar)
    (ht : cov.IsTorsionFree) (hparJ : IsParallelEndo cov J.toContMDiffSection)
    (hparJStar : IsParallelEndo cov JStar) (hcod : g.IsCodazziPair cov)
    {X Y Z : Π x : M, TangentSpace I x} {x : M}
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) (hZ : MDiffAt (T% Z) x) :
    tachibanaOp g JStar X Y Z x = g x (Y x) (JStar x (cov Z x (X x)) - J x (cov Z x (X x))) :=
  tachibanaOp_of_isAdjointEndoPair_of_isParallelEndo g hAdj ht hparJStar hparJ hcod hX hY hZ

/-- Expression for `Φ_J g` when `∇ J = 0`, `∇ J* = 0`, `∇` is torsion-free, and `(g, ∇)` is
Codazzi-coupled. -/
theorem tachibanaOp_eq_of_isAdjointEndoPair_of_isParallelEndo
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (J : MetallicStructure I M)
    (JStar : Cₛ^∞⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯)
    (hAdj : IsAdjointEndoPair g J.toContMDiffSection JStar)
    (ht : cov.IsTorsionFree) (hparJ : IsParallelEndo cov J.toContMDiffSection)
    (hparJStar : IsParallelEndo cov JStar) (hcod : g.IsCodazziPair cov)
    {X Y Z : Π x : M, TangentSpace I x} {x : M}
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) (hZ : MDiffAt (T% Z) x) :
    tachibanaOp g J.toContMDiffSection X Y Z x =
      g x (Y x) (J x (cov Z x (X x)) - JStar x (cov Z x (X x))) :=
  tachibanaOp_of_isAdjointEndoPair_of_isParallelEndo g hAdj.symm ht hparJ hparJStar hcod hX hY hZ

/-- On a metallic-like pseudo-Riemannian manifold `(M, J, g)` with a torsion-free connection `∇`
such that `∇ J = 0`, `∇ J* = 0`, and `(g, ∇)` is Codazzi-coupled,
`(Φ_{J*} g)(X, Y, Z) + (Φ_J g)(X, Y, Z) = 0`. -/
theorem tachibanaOp_adjoint_add_tachibanaOp_eq_zero
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (J : MetallicStructure I M)
    (JStar : Cₛ^∞⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯)
    (hAdj : IsAdjointEndoPair g J.toContMDiffSection JStar)
    (ht : cov.IsTorsionFree) (hparJ : IsParallelEndo cov J.toContMDiffSection)
    (hparJStar : IsParallelEndo cov JStar) (hcod : g.IsCodazziPair cov)
    {X Y Z : Π x : M, TangentSpace I x} {x : M}
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) (hZ : MDiffAt (T% Z) x) :
    tachibanaOp g JStar X Y Z x + tachibanaOp g J.toContMDiffSection X Y Z x = 0 := by
  rw [tachibanaOp_adjoint_eq_of_isParallelEndo g cov J JStar hAdj ht hparJ hparJStar hcod hX hY hZ,
    tachibanaOp_eq_of_isAdjointEndoPair_of_isParallelEndo g cov J JStar hAdj ht hparJ hparJStar hcod
      hX hY hZ,
    ← map_add, sub_add_sub_cancel, sub_self, map_zero]

end FiniteDimensional

end Papers.arxiv_2206_00957

end
