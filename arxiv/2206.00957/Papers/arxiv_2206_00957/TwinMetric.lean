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
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Existence

import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Twin Metallic Metrics, Cubic Tensors, and the Tachibana Operator

This module formalizes Section 1 (Definition 4 and Proposition 1) and all
of Section 3 of *Conjugate Connections and their Applications on Pure Metallic Metric Geometries*
by Olgun Durmaz and Aydin Gezer (`arXiv:2206.00957`).

Given a smooth symmetric nondegenerate metric $g$ and a $g$-self-adjoint metallic structure $J$,
the twin metallic metric $G(X, Y) = g(J X, Y)$ is again a smooth symmetric nondegenerate metric
with respect to which both $J$ and $J^{-1}$ are self-adjoint. We relate the cubic tensors
$C = \nabla g$ and $\Gamma = \nabla G$, establish five-way and six-way Codazzi equivalences for
conjugate connections $\nabla^{*,g}$ and $\nabla^{\dag,G}$, show how parallelness of $J$ passes
to both conjugates, and characterize locally metallic and quasi-metallic pseudo-Riemannian
manifolds via the Tachibana operator $\Phi_J g$.

## Main declarations

- `IsSelfAdjointEndo`: symmetry of a smooth tangent bundle endomorphism $A$ with respect to $g$,
  together with `IsSelfAdjointEndo.inv` for $J^{-1}$.
- `twinMetric`: the twin metallic nondegenerate metric $G(u, v) = g(J u, v)$, with self-adjointness
  for $J$ and $J^{-1}$.
- `derivBilinearTensor_twinMetric`: the identity
  $\Gamma(u, v, w) = C(u, J v, w) + g(u, (\nabla_w J)v)$.
- `tfae_isCodazziPair_twinMetric`: five-way equivalence of Codazzi coupling for $(\nabla, G)$
  and $(\nabla^\dag, G)$, total symmetry of $\Gamma$ and $\Gamma^\dag$, and
  $T^\nabla = T^{\nabla^\dag}$.
- `hom_twinConjugateConnection_sub_swap`,
  `isCodazziEndo_conjugateConnection_of_isCodazziPair`,
  `hom_conjugateConnection_eq_of_isCodazziEndo`, `hom_twinConjugateConnection_eq_of_isCodazziEndo`:
  Codazzi coupling interactions between $\nabla$, $\nabla^*$, $\nabla^\dag$, and $J$.
- `IsParallelEndo.conjugateConnection`, `IsParallelEndo.twinConjugateConnection`,
  `derivBilinearTensor_eq_of_isParallelEndo`, `tfae_isCodazziPair_of_isParallelEndo`,
  `derivBilinearTensor_swap_structure_of_isParallelEndo`: properties when $\nabla J = 0$.
- `tachibanaOp`, `IsLocallyMetallic`, `IsQuasiMetallic`: the Tachibana operator $\Phi_A g$ on
  vector fields, locally metallic manifolds, quasi-metallic manifolds, and their characterizations.

## Source correspondence

All declarations live in `Papers.arxiv_2206_00957` and correspond to
`main.tex`:

- Lines 181–190 (Definition 4): `IsSelfAdjointEndo`, `IsLocallyMetallic`.
- Lines 197–208 (Proposition 1): `tachibanaOp`, `tachibanaOp_add_swap_eq_of_leviCivita`,
  `isLocallyMetallic_iff_tachibanaOp_eq_zero`,
  `isLocallyMetallic_iff_tachibanaOp_eq_zero_of_contMDiff`.
- Lines 403–431 (Proposition 6): `twinMetric`, `twinMetric_comm`, `isSelfAdjointEndo_twinMetric`,
  `IsSelfAdjointEndo.inv`, `isSelfAdjointEndo_twinMetric_inv`.
- Lines 433–475 (Eqs. (3.1)–(3.5)):
  `derivBilinearTensor_eq_apply_conjugateConnection_sub`, `derivBilinearTensor_twinMetric`,
  `IsParallelEndo.derivBilinearTensor_twinMetric`.
- Lines 480–495 (Proposition 7): `isCodazziPair_iff_torsion_conjugateConnection`,
  `tfae_isCodazziPair_twinMetric`.
- Lines 502–538 (Proposition 8): `hom_twinConjugateConnection_sub_swap`.
- Lines 540–570 (Proposition 9): `isCodazziEndo_conjugateConnection_of_isCodazziPair`.
- Lines 572–603 (Proposition 10): `hom_conjugateConnection_eq_of_isCodazziEndo`,
  `hom_twinConjugateConnection_eq_of_isCodazziEndo`.
- Lines 605–626 (Proposition 11): `IsParallelEndo.conjugateConnection`,
  `IsParallelEndo.twinConjugateConnection`.
- Lines 628–674 (Proposition 12, Eq. (3.6)): `derivBilinearTensor_eq_of_isParallelEndo`.
- Lines 679–689 (Proposition 13): `tfae_isCodazziPair_of_isParallelEndo`.
- Lines 691–728 (Proposition 14): `IsParallelEndo.derivBilinearTensor_apply_left_eq_right`,
  `derivBilinearTensor_swap_structure_of_isParallelEndo`.
- Lines 741–774 (Proposition 15): `tachibanaOp_eq_of_isTorsionFree`.
- Lines 787–809 (Theorem 1): `tachibanaOp_eq_zero_of_isParallelEndo_of_isCodazziPair`,
  `isLocallyMetallic_of_isParallelEndo_of_isCodazziPair`.
- Lines 829–888 (Proposition 16 and Corollary 1): `IsQuasiMetallic`, `tachibanaOp_cyclic_eq`,
  `isQuasiMetallic_iff`, `isQuasiMetallic_iff_of_contMDiff`.
-/

public section

open Bundle FiberBundle VectorField TauCeti.Manifold
open scoped ContDiff Manifold

noncomputable section

namespace Papers.arxiv_2206_00957

section SelfAdjointAndTwinMetric

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A smooth tangent bundle endomorphism `A` is `g`-self-adjoint (or `g`-symmetric) when
`g x (A x u) v = g x u (A x v)` at every point `x` and all tangent vectors `u, v`. -/
def IsSelfAdjointEndo (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (A : Cₛ^∞⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯) : Prop :=
  ∀ (x : M) (u v : TangentSpace I x), g x (A x u) v = g x u (A x v)

/-- Unfolding lemma for `IsSelfAdjointEndo`. -/
theorem isSelfAdjointEndo_def (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (A : Cₛ^∞⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯) :
    IsSelfAdjointEndo g A ↔ ∀ (x : M) (u v : TangentSpace I x), g x (A x u) v = g x u (A x v) :=
  Iff.rfl

/-- Characterization of `IsSelfAdjointEndo` as pointwise `g`-symmetry. -/
theorem isSelfAdjointEndo_iff (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (A : Cₛ^∞⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯) :
    IsSelfAdjointEndo g A ↔ ∀ (x : M) (u v : TangentSpace I x), g x (A x u) v = g x u (A x v) :=
  Iff.rfl

/-- Applying a `g`-self-adjoint endomorphism moves between the two arguments of `g`. -/
theorem IsSelfAdjointEndo.apply_eq
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {A : Cₛ^∞⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯}
    (hA : IsSelfAdjointEndo g A) (x : M) (u v : TangentSpace I x) :
    g x (A x u) v = g x u (A x v) :=
  hA x u v

/-- The twin metallic pseudo-Riemannian metric `G(u, v) = g(J u, v)` associated to a
`g`-self-adjoint metallic structure `J`. -/
def twinMetric (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (J : MetallicStructure I M)
    (hJ : IsSelfAdjointEndo g J.toContMDiffSection) :
    ContMDiffNondegenerateMetric (I := I) (M := M) where
  toContMDiffSection :=
    ⟨fun x ↦ (g x).comp (J x), g.contMDiff.clm_bundle_comp J.contMDiff⟩
  symm x := ⟨fun u v ↦ by
    change g x (J x u) v = g x (J x v) u
    rw [hJ.apply_eq x u v, g.apply_comm]⟩
  nondegenerate x := by
    constructor
    · intro u hu
      have hu' : ∀ v, g x (J x u) v = 0 := fun v ↦ by
        simpa [ContMDiffSection.coeFn_mk] using hu v
      exact (J.bijective x).injective (((g.nondegenerate x).1 (J x u) hu').trans (map_zero _).symm)
    · intro v hv
      refine (g.nondegenerate x).2 v fun w ↦ ?_
      obtain ⟨u, rfl⟩ := (J.bijective x).surjective w
      simpa [ContMDiffSection.coeFn_mk] using hv u

/-- Pointwise evaluation of the twin metallic metric: `twinMetric g J hJ x u v = g x (J x u) v`. -/
@[simp]
theorem twinMetric_apply (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (J : MetallicStructure I M) (hJ : IsSelfAdjointEndo g J.toContMDiffSection)
    (x : M) (u v : TangentSpace I x) :
    twinMetric g J hJ x u v = g x (J x u) v := by
  rw [twinMetric]
  rfl

/-- Alternate evaluation of the twin metallic metric in the second argument:
`twinMetric g J hJ x u v = g x u (J x v)`. -/
theorem twinMetric_apply_right (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (J : MetallicStructure I M) (hJ : IsSelfAdjointEndo g J.toContMDiffSection)
    (x : M) (u v : TangentSpace I x) :
    twinMetric g J hJ x u v = g x u (J x v) := by
  rw [twinMetric_apply, hJ.apply_eq]

/-- Symmetry of the twin metallic metric. -/
theorem twinMetric_comm (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (J : MetallicStructure I M) (hJ : IsSelfAdjointEndo g J.toContMDiffSection)
    (x : M) (u v : TangentSpace I x) :
    twinMetric g J hJ x u v = twinMetric g J hJ x v u :=
  (twinMetric g J hJ).apply_comm x u v

/-- A metallic structure `J` is self-adjoint with respect to its twin metric `G`. -/
theorem isSelfAdjointEndo_twinMetric (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (J : MetallicStructure I M) (hJ : IsSelfAdjointEndo g J.toContMDiffSection) :
    IsSelfAdjointEndo (twinMetric g J hJ) J.toContMDiffSection := by
  intro x u v
  simp only [twinMetric_apply, MetallicStructure.toContMDiffSection_apply]
  exact hJ.apply_eq x (J x u) v

section FiniteDimensional

variable [FiniteDimensional ℝ E]

/-- If `J` is `g`-self-adjoint, then its inverse `J⁻¹` is also `g`-self-adjoint (for both
`J.q ≠ 0` and `J.q = 0`). -/
theorem IsSelfAdjointEndo.inv
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {J : MetallicStructure I M} (hJ : IsSelfAdjointEndo g J.toContMDiffSection) :
    IsSelfAdjointEndo g J.inv.toContMDiffSection := by
  intro x u v
  simp only [MetallicStructure.toContMDiffSection_apply]
  calc g x (J.inv x u) v = g x (J.inv x u) (J x (J.inv x v)) := by rw [J.apply_inv_apply]
    _ = g x (J x (J.inv x u)) (J.inv x v) := (hJ.apply_eq x (J.inv x u) (J.inv x v)).symm
    _ = g x u (J.inv x v) := by rw [J.apply_inv_apply]

/-- The inverse `J⁻¹` of a `g`-self-adjoint metallic structure is self-adjoint with respect to the
twin metric `G`. -/
theorem isSelfAdjointEndo_twinMetric_inv (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (J : MetallicStructure I M) (hJ : IsSelfAdjointEndo g J.toContMDiffSection) :
    IsSelfAdjointEndo (twinMetric g J hJ) J.inv.toContMDiffSection :=
  (isSelfAdjointEndo_twinMetric g J hJ).inv

/-- Taking the twin metric of `twinMetric g J hJ` with respect to `J⁻¹` recovers `g`. -/
@[simp]
theorem twinMetric_twinMetric_inv (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (J : MetallicStructure I M) (hJ : IsSelfAdjointEndo g J.toContMDiffSection) :
    twinMetric (twinMetric g J hJ) J.inv (isSelfAdjointEndo_twinMetric_inv g J hJ) = g := by
  ext x u v
  simp

end FiniteDimensional

end SelfAdjointAndTwinMetric

section CubicTensorsAndConjugates

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- For a Codazzi pair `(g, cov)`, `cov.derivBilinearTensor g` is symmetric in its first and third
arguments. -/
theorem isCodazziPair_derivBilinearTensor_swap_first_third
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    (h : g.IsCodazziPair cov) (x : M) (u v w : TangentSpace I x) :
    cov.derivBilinearTensor g x u v w = cov.derivBilinearTensor g x w v u :=
  (g.isCodazziPair_iff cov).mp h x w u v

/-- For a Codazzi pair `(g, cov)`, `cov.derivBilinearTensor g` is symmetric in its second and third
arguments. -/
theorem isCodazziPair_derivBilinearTensor_swap_second_third
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    (h : g.IsCodazziPair cov) (x : M) (u v w : TangentSpace I x) :
    cov.derivBilinearTensor g x u v w = cov.derivBilinearTensor g x u w v := by
  rw [cov.derivBilinearTensor_apply_comm g.apply_comm u v,
    isCodazziPair_derivBilinearTensor_swap_first_third h x v u w,
    cov.derivBilinearTensor_apply_comm g.apply_comm w u]

/-- Relation `C(u, v, w) = g(u, (∇* - ∇)_w v)` via the conjugate difference `1`-form. -/
theorem derivBilinearTensor_eq_apply_conjugateDiffOneForm
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (x : M) (u v w : TangentSpace I x) :
    cov.derivBilinearTensor g x u v w = g x u (g.conjugateDiffOneForm cov x v w) :=
  (g.apply_conjugateDiffOneForm cov x u v w).symm

/-- Relation `C(u, v, w) = g(u, (∇* - ∇)_w v)` evaluated on the local extension of `v`. -/
theorem derivBilinearTensor_eq_apply_conjugateConnection_sub
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (x : M) (u v w : TangentSpace I x) :
    cov.derivBilinearTensor g x u v w =
      g x u (g.conjugateConnection cov (extend E v) x w - cov (extend E v) x w) := by
  rw [g.conjugateConnection_apply, extend_apply_self, add_sub_cancel_left,
    g.apply_conjugateDiffOneForm]

/-- Relation `C(u, Y x, w) = g(u, ∇*_w Y - ∇_w Y)` for any vector field `Y`. -/
theorem derivBilinearTensor_eq_apply_conjugateConnection_sub_vectorField
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (Y : Π y : M, TangentSpace I y) (x : M) (u w : TangentSpace I x) :
    cov.derivBilinearTensor g x u (Y x) w =
      g x u (g.conjugateConnection cov Y x w - cov Y x w) := by
  rw [g.conjugateConnection_apply, add_sub_cancel_left, g.apply_conjugateDiffOneForm]

/-- Relationship between the cubic tensors of `g` and its twin metric `G`:
`Γ(u, v, w) = C(u, J v, w) + g(u, (∇_w J) v)`. -/
theorem derivBilinearTensor_twinMetric
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (J : MetallicStructure I M)
    (hJ : IsSelfAdjointEndo g J.toContMDiffSection) (x : M) (u v w : TangentSpace I x) :
    cov.derivBilinearTensor (twinMetric g J hJ) x u v w =
      cov.derivBilinearTensor g x u (J x v) w + g x u (cov.hom cov J.toContMDiffSection x w v) := by
  have := FiniteDimensional.completeSpace ℝ E
  let X : Π y : M, TangentSpace I y := extend E u
  let Y : Π y : M, TangentSpace I y := extend E v
  have hX : MDiffAt (T% X) x := mdifferentiableAt_extend ..
  have hY : MDiffAt (T% Y) x := mdifferentiableAt_extend ..
  have hJY : MDiffAt (T% fun y ↦ J y (Y y)) x := J.mdifferentiableAt_apply hY
  let G := twinMetric g J hJ
  have hpair : (fun y ↦ G y (X y) (Y y)) = fun y ↦ g y (X y) (J y (Y y)) := by
    ext y
    exact twinMetric_apply_right g J hJ y (X y) (Y y)
  have hG : cov.derivBilinearTensor G x u v w =
      mvfderiv I (fun y ↦ G y (X y) (Y y)) x w - G x (cov X x w) v - G x u (cov Y x w) := by
    simpa [X, Y] using cov.derivBilinearTensor_apply (fun _ _ ↦ G.mdifferentiableAt_apply) hX hY w
  have hg : cov.derivBilinearTensor g x u (J x v) w =
      mvfderiv I (fun y ↦ g y (X y) (J y (Y y))) x w - g x (cov X x w) (J x v) -
        g x u (cov (fun y ↦ J y (Y y)) x w) := by
    simpa [X, Y] using
      cov.derivBilinearTensor_apply (fun _ _ ↦ g.mdifferentiableAt_apply) hX hJY w
  have hhom : cov.hom cov J.toContMDiffSection x w v =
      cov (fun y ↦ J y (Y y)) x w - J x (cov Y x w) := by
    simpa [Y] using cov.hom_apply cov (J.mdifferentiableAt x) hY w
  rw [hG, hpair, hg, hhom, map_sub]
  simp only [G, twinMetric_apply_right g J hJ]
  ring

/-- When `cov` is a `J`-connection (`∇ J = 0`), `Γ(u, v, w) = C(u, J v, w)`. -/
theorem IsParallelEndo.derivBilinearTensor_twinMetric
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) {J : MetallicStructure I M}
    (hJ : IsSelfAdjointEndo g J.toContMDiffSection)
    (hpar : IsParallelEndo cov J.toContMDiffSection) (x : M) (u v w : TangentSpace I x) :
    cov.derivBilinearTensor (twinMetric g J hJ) x u v w =
      cov.derivBilinearTensor g x u (J x v) w := by
  rw [Papers.arxiv_2206_00957.derivBilinearTensor_twinMetric, hpar.hom_eq_zero x]
  simp

/-- Pairing the difference of torsions `T^{∇*} - T^∇` with `w` yields
`(∇_u g)(w, v) - (∇_v g)(w, u)`. -/
theorem apply_torsion_conjugateConnection_sub
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (x : M) (u v w : TangentSpace I x) :
    g x w ((g.conjugateConnection cov).torsion x u v - cov.torsion x u v) =
      cov.derivBilinearTensor g x v w u - cov.derivBilinearTensor g x u w v := by
  have := FiniteDimensional.completeSpace ℝ E
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let X : Π y : M, TangentSpace I y := extend E u
  let Y : Π y : M, TangentSpace I y := extend E v
  have hX : MDiffAt (T% X) x := mdifferentiableAt_extend ..
  have hY : MDiffAt (T% Y) x := mdifferentiableAt_extend ..
  have ht1 := (g.conjugateConnection cov).torsion_apply hX hY
  have ht2 := cov.torsion_apply hX hY
  simp only [X, Y, extend_apply_self, g.conjugateConnection_apply] at ht1 ht2
  rw [ht1, ht2]
  have hsub : (cov Y x u + g.conjugateDiffOneForm cov x v u -
        (cov X x v + g.conjugateDiffOneForm cov x u v) - mlieBracket I X Y x) -
      (cov Y x u - cov X x v - mlieBracket I X Y x) =
      g.conjugateDiffOneForm cov x v u - g.conjugateDiffOneForm cov x u v := by
    abel
  rw [hsub, map_sub, g.apply_conjugateDiffOneForm, g.apply_conjugateDiffOneForm,
    cov.derivBilinearTensor_apply_comm g.apply_comm w v,
    cov.derivBilinearTensor_apply_comm g.apply_comm w u]

/-- A pair `(g, cov)` is Codazzi-coupled if and only if `cov` and `g.conjugateConnection cov`
have equal torsion tensors. -/
theorem isCodazziPair_iff_torsion_conjugateConnection
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) :
    g.IsCodazziPair cov ↔ cov.torsion = (g.conjugateConnection cov).torsion := by
  rw [g.isCodazziPair_iff]
  constructor
  · intro h
    ext x u v
    rw [← sub_eq_zero, ← neg_eq_zero, neg_sub]
    refine (g.nondegenerate x).2 _ fun w ↦ ?_
    change g x w ((g.conjugateConnection cov).torsion x u v - cov.torsion x u v) = 0
    rw [apply_torsion_conjugateConnection_sub, h x u v w, sub_self]
  · intro h x u v w
    have ht := apply_torsion_conjugateConnection_sub g cov x u v w
    rw [← h, sub_self, map_zero] at ht
    exact sub_eq_zero.mp ht.symm

/-- Five-way equivalence for the twin metric `G = twinMetric g J hJ`, any connection `cov`, and
its `G`-conjugate `∇† = G.conjugateConnection cov`:
(1) `(G, cov)` is a Codazzi pair;
(2) `(G, ∇†)` is a Codazzi pair;
(3) `Γ = cov.derivBilinearTensor G` is totally symmetric;
(4) `Γ† = ∇†.derivBilinearTensor G` is totally symmetric;
(5) `cov.torsion = ∇†.torsion`. -/
theorem tfae_isCodazziPair_twinMetric
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (J : MetallicStructure I M)
    (hJ : IsSelfAdjointEndo g J.toContMDiffSection) :
    let G := twinMetric g J hJ
    let covDag := G.conjugateConnection cov
    List.TFAE
      [G.IsCodazziPair cov,
       G.IsCodazziPair covDag,
       ∀ (x : M) (u v w : TangentSpace I x),
         cov.derivBilinearTensor G x u v w = cov.derivBilinearTensor G x v u w ∧
           cov.derivBilinearTensor G x u v w = cov.derivBilinearTensor G x u w v ∧
           cov.derivBilinearTensor G x u v w = cov.derivBilinearTensor G x w v u,
       ∀ (x : M) (u v w : TangentSpace I x),
         covDag.derivBilinearTensor G x u v w = covDag.derivBilinearTensor G x v u w ∧
           covDag.derivBilinearTensor G x u v w = covDag.derivBilinearTensor G x u w v ∧
           covDag.derivBilinearTensor G x u v w = covDag.derivBilinearTensor G x w v u,
       cov.torsion = covDag.torsion] := by
  intro G covDag
  tfae_have 1 ↔ 2 := by
    simp only [covDag, G.isCodazziPair_iff, G.derivBilinearTensor_conjugateConnection, neg_apply,
      neg_inj]
  tfae_have 1 ↔ 3 := by
    refine ⟨fun h x u v w ↦ ⟨congr($(cov.derivBilinearTensor_apply_comm G.apply_comm u v) w),
      isCodazziPair_derivBilinearTensor_swap_second_third h x u v w,
      isCodazziPair_derivBilinearTensor_swap_first_third h x u v w⟩,
      fun h ↦ (G.isCodazziPair_iff cov).mpr fun x u v w ↦ (h x v w u).2.2⟩
  tfae_have 2 ↔ 4 := by
    refine ⟨fun h x u v w ↦ ⟨congr($(covDag.derivBilinearTensor_apply_comm G.apply_comm u v) w),
      isCodazziPair_derivBilinearTensor_swap_second_third h x u v w,
      isCodazziPair_derivBilinearTensor_swap_first_third h x u v w⟩,
      fun h ↦ (G.isCodazziPair_iff covDag).mpr fun x u v w ↦ (h x v w u).2.2⟩
  tfae_have 1 ↔ 5 := isCodazziPair_iff_torsion_conjugateConnection G cov
  tfae_finish

/-- `(twinMetric g J hJ).IsCodazziPair cov` iff `cov` and its `G`-conjugate have equal torsion. -/
theorem isCodazziPair_twinMetric_iff_torsion_eq
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (J : MetallicStructure I M)
    (hJ : IsSelfAdjointEndo g J.toContMDiffSection) :
    (twinMetric g J hJ).IsCodazziPair cov ↔
      cov.torsion = ((twinMetric g J hJ).conjugateConnection cov).torsion :=
  (tfae_isCodazziPair_twinMetric cov g J hJ).out 1 5

/-- `(twinMetric g J hJ).IsCodazziPair cov` iff it holds for the `G`-conjugate connection. -/
theorem isCodazziPair_twinMetric_iff_conjugateConnection
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (J : MetallicStructure I M)
    (hJ : IsSelfAdjointEndo g J.toContMDiffSection) :
    (twinMetric g J hJ).IsCodazziPair cov ↔
      (twinMetric g J hJ).IsCodazziPair ((twinMetric g J hJ).conjugateConnection cov) :=
  (tfae_isCodazziPair_twinMetric cov g J hJ).out 1 2

/-- Characterization of `g'.IsCodazziPair cov` as total symmetry of `g'.cubicForm cov`. -/
theorem isCodazziPair_iff_totallySymmetric_cubicForm
    (g' : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) :
    g'.IsCodazziPair cov ↔
      ∀ (x : M) (u v w : TangentSpace I x),
        g'.cubicForm cov x u v w = g'.cubicForm cov x v u w ∧
          g'.cubicForm cov x u v w = g'.cubicForm cov x u w v ∧
          g'.cubicForm cov x u v w = g'.cubicForm cov x w v u := by
  constructor
  · intro h x u v w
    exact ⟨h.cubicForm_swap_first_second x u v w,
      g'.cubicForm_swap_second_third cov x u v w,
      h.cubicForm_swap_first_third x u v w⟩
  · intro h
    rw [g'.isCodazziPair_def cov]
    exact fun x u v w ↦ (h x u v w).1

/-- Pairing `(∇_u A) v` with `w` under `g` equals pairing `v` with `(∇*_u A) w` whenever `A` is
`g`-self-adjoint. -/
theorem apply_hom_eq_apply_hom_conjugateConnection
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (A : Cₛ^∞⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯)
    (hA : IsSelfAdjointEndo g A) (x : M) (u v w : TangentSpace I x) :
    g x (cov.hom cov A x u v) w =
      g x v ((g.conjugateConnection cov).hom (g.conjugateConnection cov) A x u w) := by
  have := FiniteDimensional.completeSpace ℝ E
  let V : Π y : M, TangentSpace I y := extend E v
  let W : Π y : M, TangentSpace I y := extend E w
  have hV : MDiffAt (T% V) x := mdifferentiableAt_extend ..
  have hW : MDiffAt (T% W) x := mdifferentiableAt_extend ..
  have hAmd : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun z ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y (A y)) x :=
    A.contMDiff.mdifferentiableAt (by simp)
  have hAV : MDiffAt (T% fun y ↦ A y (V y)) x := hAmd.clm_bundle_apply hV
  have hAW : MDiffAt (T% fun y ↦ A y (W y)) x := hAmd.clm_bundle_apply hW
  let covStar := g.conjugateConnection cov
  have hconj := (g.areConjugateConnections_iff cov covStar).mp
    (g.areConjugateConnections_conjugateConnection cov)
  have h1 : mvfderiv I (fun y ↦ g y (A y (V y)) (W y)) x u =
      g x (cov (fun y ↦ A y (V y)) x u) w + g x (A x v) (covStar W x u) := by
    simpa [V, W] using hconj hAV hW u
  have h2 : mvfderiv I (fun y ↦ g y (V y) (A y (W y))) x u =
      g x (cov V x u) (A x w) + g x v (covStar (fun y ↦ A y (W y)) x u) := by
    simpa [V, W] using hconj hV hAW u
  have hpair : (fun y ↦ g y (A y (V y)) (W y)) = fun y ↦ g y (V y) (A y (W y)) :=
    funext fun y ↦ hA.apply_eq y (V y) (W y)
  have hcov : cov.hom cov A x u v = cov (fun y ↦ A y (V y)) x u - A x (cov V x u) := by
    simpa [V] using cov.hom_apply cov hAmd hV u
  have hcovStar : covStar.hom covStar A x u w =
      covStar (fun y ↦ A y (W y)) x u - A x (covStar W x u) := by
    simpa [W] using covStar.hom_apply covStar hAmd hW u
  rw [hcov, hcovStar, map_sub, sub_apply, map_sub]
  have h12 : g x (cov (fun y ↦ A y (V y)) x u) w + g x (A x v) (covStar W x u) =
      g x (cov V x u) (A x w) + g x v (covStar (fun y ↦ A y (W y)) x u) := by
    rw [← h1, hpair, h2]
  rw [hA.apply_eq x (cov V x u) w]
  rw [hA.apply_eq x v (covStar W x u)] at h12
  linarith

/-- Difference between `(∇*_u J) v` and `(∇_u J) v` in terms of `A = g.conjugateDiffOneForm cov`. -/
private lemma hom_conjugateConnection_apply_eq
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (J : MetallicStructure I M) (x : M) (u v : TangentSpace I x) :
    (g.conjugateConnection cov).hom (g.conjugateConnection cov) J.toContMDiffSection x u v =
      cov.hom cov J.toContMDiffSection x u v + g.conjugateDiffOneForm cov x (J x v) u -
        J x (g.conjugateDiffOneForm cov x v u) := by
  have := FiniteDimensional.completeSpace ℝ E
  let V : Π y : M, TangentSpace I y := extend E v
  have hV : MDiffAt (T% V) x := mdifferentiableAt_extend ..
  let covStar := g.conjugateConnection cov
  have hcov : cov.hom cov J.toContMDiffSection x u v =
      cov (fun y ↦ J y (V y)) x u - J x (cov V x u) := by
    simpa [V] using cov.hom_apply cov (J.mdifferentiableAt x) hV u
  have hcovStar : covStar.hom covStar J.toContMDiffSection x u v =
      covStar (fun y ↦ J y (V y)) x u - J x (covStar V x u) := by
    simpa [V] using covStar.hom_apply covStar (J.mdifferentiableAt x) hV u
  rw [hcovStar, hcov]
  simp only [covStar, g.conjugateConnection_apply, V, extend_apply_self, map_add]
  abel

/-- Identity relating `∇†` and `∇` on `J` when `(cov, J)` and `(cov, G)` are Codazzi-coupled. -/
theorem hom_twinConjugateConnection_sub_swap
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (J : MetallicStructure I M)
    (hJ : IsSelfAdjointEndo g J.toContMDiffSection)
    (hcodJ : IsCodazziEndo cov J.toContMDiffSection)
    (hcodG : (twinMetric g J hJ).IsCodazziPair cov)
    (x : M) (u v w : TangentSpace I x) :
    let G := twinMetric g J hJ
    let covDag := G.conjugateConnection cov
    G x (covDag.hom covDag J.toContMDiffSection x u v -
        covDag.hom covDag J.toContMDiffSection x v u) w =
      G x v (cov.hom cov J.toContMDiffSection x w u -
        covDag.hom covDag J.toContMDiffSection x w u) := by
  intro G covDag
  have hGJ : IsSelfAdjointEndo G J.toContMDiffSection := isSelfAdjointEndo_twinMetric g J hJ
  have hLHS1 := hom_conjugateConnection_apply_eq G cov J x u v
  have hLHS2 := hom_conjugateConnection_apply_eq G cov J x v u
  have hRHS := hom_conjugateConnection_apply_eq G cov J x w u
  have hhom : cov.hom cov J.toContMDiffSection x u v = cov.hom cov J.toContMDiffSection x v u :=
    hcodJ.hom_comm x u v
  have hhom_sub :
      (cov.hom cov J.toContMDiffSection x u v + G.conjugateDiffOneForm cov x (J x v) u -
          J x (G.conjugateDiffOneForm cov x v u)) -
        (cov.hom cov J.toContMDiffSection x v u + G.conjugateDiffOneForm cov x (J x u) v -
          J x (G.conjugateDiffOneForm cov x u v)) =
        (G.conjugateDiffOneForm cov x (J x v) u - G.conjugateDiffOneForm cov x (J x u) v) -
          J x (G.conjugateDiffOneForm cov x v u - G.conjugateDiffOneForm cov x u v) := by
    rw [hhom, map_sub]
    abel
  have hsub2 :
      cov.hom cov J.toContMDiffSection x w u -
          (cov.hom cov J.toContMDiffSection x w u + G.conjugateDiffOneForm cov x (J x u) w -
            J x (G.conjugateDiffOneForm cov x u w)) =
        J x (G.conjugateDiffOneForm cov x u w) - G.conjugateDiffOneForm cov x (J x u) w := by
    abel
  rw [hLHS1, hLHS2, hRHS, hhom_sub, hsub2, map_sub, sub_apply, map_sub, sub_apply,
    hGJ.apply_eq x _ w, map_sub, sub_apply, G.apply_conjugateDiffOneForm_left,
    G.apply_conjugateDiffOneForm_left, G.apply_conjugateDiffOneForm_left,
    G.apply_conjugateDiffOneForm_left, map_sub, ← hGJ.apply_eq x v _, G.apply_conjugateDiffOneForm,
    G.apply_conjugateDiffOneForm]
  have hc1 := isCodazziPair_derivBilinearTensor_swap_second_third hcodG x (J x w) v u
  have hc2 := isCodazziPair_derivBilinearTensor_swap_first_third hcodG x w (J x v) u
  have hc3 := isCodazziPair_derivBilinearTensor_swap_first_third hcodG x w (J x u) v
  have hc4 := congr($(cov.derivBilinearTensor_apply_comm G.apply_comm (J x v) u) w)
  linarith

/-- If both `(g, cov)` and `(twinMetric g J hJ, cov)` are Codazzi pairs, then
`(g.conjugateConnection cov, J)` is Codazzi-coupled. -/
theorem isCodazziEndo_conjugateConnection_of_isCodazziPair
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (J : MetallicStructure I M)
    (hJ : IsSelfAdjointEndo g J.toContMDiffSection)
    (hg : g.IsCodazziPair cov) (hG : (twinMetric g J hJ).IsCodazziPair cov) :
    IsCodazziEndo (g.conjugateConnection cov) J.toContMDiffSection := by
  rw [isCodazziEndo_def]
  intro x u v
  rw [← sub_eq_zero]
  refine (g.nondegenerate x).2 _ fun y ↦ ?_
  change g x y ((g.conjugateConnection cov).hom (g.conjugateConnection cov) J.toContMDiffSection
    x u v - (g.conjugateConnection cov).hom (g.conjugateConnection cov) J.toContMDiffSection
    x v u) = 0
  rw [map_sub, ← apply_hom_eq_apply_hom_conjugateConnection g cov J.toContMDiffSection hJ x u y v,
    ← apply_hom_eq_apply_hom_conjugateConnection g cov J.toContMDiffSection hJ x v y u]
  have hGD8_1 := derivBilinearTensor_twinMetric cov g J hJ x v y u
  have hGD8_2 := derivBilinearTensor_twinMetric cov g J hJ x u y v
  have hC := isCodazziPair_derivBilinearTensor_swap_first_third hg x v (J x y) u
  have hG1 := isCodazziPair_derivBilinearTensor_swap_first_third hG x v y u
  rw [g.apply_comm x v _] at hGD8_1
  rw [g.apply_comm x u _] at hGD8_2
  linarith

/-- If `J` is `g`-self-adjoint and both `(cov, J)` and `(g.conjugateConnection cov, J)` are
Codazzi-coupled, then `(g.conjugateConnection cov).hom · J = cov.hom · J`. -/
theorem hom_conjugateConnection_eq_of_isCodazziEndo
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (J : MetallicStructure I M)
    (hJ : IsSelfAdjointEndo g J.toContMDiffSection)
    (h1 : IsCodazziEndo cov J.toContMDiffSection)
    (h2 : IsCodazziEndo (g.conjugateConnection cov) J.toContMDiffSection) (x : M) :
    (g.conjugateConnection cov).hom (g.conjugateConnection cov) J.toContMDiffSection x =
      cov.hom cov J.toContMDiffSection x := by
  ext u v
  rw [← sub_eq_zero]
  refine (g.nondegenerate x).1 _ fun w ↦ ?_
  change g x ((g.conjugateConnection cov).hom (g.conjugateConnection cov) J.toContMDiffSection
    x u v - cov.hom cov J.toContMDiffSection x u v) w = 0
  rw [map_sub, sub_apply, sub_eq_zero]
  let covStar := g.conjugateConnection cov
  have ha := apply_hom_eq_apply_hom_conjugateConnection g cov J.toContMDiffSection hJ x
  calc g x (covStar.hom covStar J.toContMDiffSection x u v) w
      = g x v (cov.hom cov J.toContMDiffSection x u w) := by
          have hb := ha u w v
          rw [g.apply_comm x w (covStar.hom covStar J.toContMDiffSection x u v),
            g.apply_comm x (cov.hom cov J.toContMDiffSection x u w) v] at hb
          exact hb.symm
    _ = g x (cov.hom cov J.toContMDiffSection x u w) v := g.apply_comm ..
    _ = g x (cov.hom cov J.toContMDiffSection x w u) v := by rw [h1.hom_comm x u w]
    _ = g x u (covStar.hom covStar J.toContMDiffSection x w v) := ha w u v
    _ = g x u (covStar.hom covStar J.toContMDiffSection x v w) := by rw [h2.hom_comm x w v]
    _ = g x (cov.hom cov J.toContMDiffSection x v u) w := (ha v u w).symm
    _ = g x (cov.hom cov J.toContMDiffSection x u v) w := by rw [h1.hom_comm x v u]

/-- For the twin metric `G`, if `J` is `g`-self-adjoint and both `(cov, J)` and
`(G.conjugateConnection cov, J)` are Codazzi-coupled, then
`(G.conjugateConnection cov).hom · J = cov.hom · J`. -/
theorem hom_twinConjugateConnection_eq_of_isCodazziEndo
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (J : MetallicStructure I M)
    (hJ : IsSelfAdjointEndo g J.toContMDiffSection)
    (h1 : IsCodazziEndo cov J.toContMDiffSection)
    (h2 : IsCodazziEndo ((twinMetric g J hJ).conjugateConnection cov) J.toContMDiffSection)
    (x : M) :
    ((twinMetric g J hJ).conjugateConnection cov).hom
        ((twinMetric g J hJ).conjugateConnection cov) J.toContMDiffSection x =
      cov.hom cov J.toContMDiffSection x :=
  hom_conjugateConnection_eq_of_isCodazziEndo cov (twinMetric g J hJ) J
    (isSelfAdjointEndo_twinMetric g J hJ) h1 h2 x

/-- If `cov` is a `J`-connection and `J` is `g`-self-adjoint, then `g.conjugateConnection cov`
is also a `J`-connection. -/
theorem IsParallelEndo.conjugateConnection
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) {J : MetallicStructure I M}
    (hJ : IsSelfAdjointEndo g J.toContMDiffSection)
    (hpar : IsParallelEndo cov J.toContMDiffSection) :
    IsParallelEndo (g.conjugateConnection cov) J.toContMDiffSection := by
  rw [isParallelEndo_def]
  intro x
  ext u v
  refine (g.nondegenerate x).2 _ fun w ↦ ?_
  change g x w ((g.conjugateConnection cov).hom (g.conjugateConnection cov) J.toContMDiffSection
    x u v) = 0
  have h := apply_hom_eq_apply_hom_conjugateConnection g cov J.toContMDiffSection hJ x u w v
  rw [hpar.hom_eq_zero x] at h
  simpa only [zero_apply, map_zero] using h.symm

/-- If `cov` is a `J`-connection and `J` is `g`-self-adjoint, then the twin conjugate connection
`G.conjugateConnection cov` is also a `J`-connection. -/
theorem IsParallelEndo.twinConjugateConnection
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) {J : MetallicStructure I M}
    (hJ : IsSelfAdjointEndo g J.toContMDiffSection)
    (hpar : IsParallelEndo cov J.toContMDiffSection) :
    IsParallelEndo ((twinMetric g J hJ).conjugateConnection cov) J.toContMDiffSection :=
  hpar.conjugateConnection (twinMetric g J hJ) (isSelfAdjointEndo_twinMetric g J hJ)

/-- When `cov` is a `J`-connection and `J` is `g`-self-adjoint, all six cubic tensors
`C, -C*, -C†, Γ, -Γ†, -Γ*` agree upon inserting `J` in the second slot of the `g`-cubic tensors. -/
theorem derivBilinearTensor_eq_of_isParallelEndo
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (J : MetallicStructure I M)
    (hJ : IsSelfAdjointEndo g J.toContMDiffSection)
    (hpar : IsParallelEndo cov J.toContMDiffSection) (x : M) (u v w : TangentSpace I x) :
    let G := twinMetric g J hJ
    let covStar := g.conjugateConnection cov
    let covDag := G.conjugateConnection cov
    cov.derivBilinearTensor g x u (J x v) w = -covStar.derivBilinearTensor g x u (J x v) w ∧
      cov.derivBilinearTensor g x u (J x v) w = -covDag.derivBilinearTensor g x u (J x v) w ∧
      cov.derivBilinearTensor g x u (J x v) w = cov.derivBilinearTensor G x u v w ∧
      cov.derivBilinearTensor G x u v w = -covDag.derivBilinearTensor G x u v w ∧
      cov.derivBilinearTensor G x u v w = -covStar.derivBilinearTensor G x u v w := by
  intro G covStar covDag
  have hparStar : IsParallelEndo covStar J.toContMDiffSection := hpar.conjugateConnection g hJ
  have hparDag : IsParallelEndo covDag J.toContMDiffSection := hpar.twinConjugateConnection g hJ
  have h1 : cov.derivBilinearTensor g x u (J x v) w =
      -covStar.derivBilinearTensor g x u (J x v) w := by
    simp [covStar]
  have h3 : cov.derivBilinearTensor g x u (J x v) w = cov.derivBilinearTensor G x u v w :=
    (hpar.derivBilinearTensor_twinMetric g hJ x u v w).symm
  have h4 : cov.derivBilinearTensor G x u v w = -covDag.derivBilinearTensor G x u v w := by
    simp [covDag]
  have h5 : cov.derivBilinearTensor G x u v w = -covStar.derivBilinearTensor G x u v w := by
    rw [hparStar.derivBilinearTensor_twinMetric g hJ x u v w, ← h1, h3]
  have h2 : cov.derivBilinearTensor g x u (J x v) w =
      -covDag.derivBilinearTensor g x u (J x v) w := by
    rw [h3, h4, hparDag.derivBilinearTensor_twinMetric g hJ x u v w]
  exact ⟨h1, h2, h3, h4, h5⟩

/-- When `cov` is a `J`-connection and `J` is `g`-self-adjoint, the Codazzi condition holds for one
of the six pairs `(g, ∇), (g, ∇*), (g, ∇†), (G, ∇), (G, ∇†), (G, ∇*)` iff it holds for all. -/
theorem tfae_isCodazziPair_of_isParallelEndo
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (J : MetallicStructure I M)
    (hJ : IsSelfAdjointEndo g J.toContMDiffSection)
    (hpar : IsParallelEndo cov J.toContMDiffSection) :
    let G := twinMetric g J hJ
    let covStar := g.conjugateConnection cov
    let covDag := G.conjugateConnection cov
    List.TFAE
      [g.IsCodazziPair cov,
       g.IsCodazziPair covStar,
       g.IsCodazziPair covDag,
       G.IsCodazziPair cov,
       G.IsCodazziPair covDag,
       G.IsCodazziPair covStar] := by
  intro G covStar covDag
  have heq := derivBilinearTensor_eq_of_isParallelEndo cov g J hJ hpar
  tfae_have 1 ↔ 2 := by
    simp only [covStar, g.isCodazziPair_iff, g.derivBilinearTensor_conjugateConnection, neg_apply,
      neg_inj]
  tfae_have 4 ↔ 5 := by
    simp only [covDag, G.isCodazziPair_iff, G.derivBilinearTensor_conjugateConnection, neg_apply,
      neg_inj]
  tfae_have 1 ↔ 4 := by
    rw [g.isCodazziPair_iff, G.isCodazziPair_iff]
    constructor
    · intro h x u v w
      rw [← (heq x v w u).2.2.1, ← (heq x u w v).2.2.1]
      exact h x u v (J x w)
    · intro h x u v w
      have h' := h x u v (J.inv x w)
      rw [← (heq x v (J.inv x w) u).2.2.1, ← (heq x u (J.inv x w) v).2.2.1,
        J.apply_inv_apply] at h'
      exact h'
  tfae_have 4 ↔ 3 := by
    rw [G.isCodazziPair_iff, g.isCodazziPair_iff]
    constructor
    · intro h x u v w
      have h' := h x u v (J.inv x w)
      have h2 := (heq x v (J.inv x w) u).2.1.symm.trans (heq x v (J.inv x w) u).2.2.1
      have h3 := (heq x u (J.inv x w) v).2.1.symm.trans (heq x u (J.inv x w) v).2.2.1
      rw [J.apply_inv_apply, neg_eq_iff_eq_neg] at h2 h3
      rw [h2, h3, h']
    · intro h x u v w
      have h' := h x u v (J x w)
      have h2 := (heq x v w u).2.1.symm.trans (heq x v w u).2.2.1
      have h3 := (heq x u w v).2.1.symm.trans (heq x u w v).2.2.1
      linarith
  tfae_have 4 ↔ 6 := by
    rw [G.isCodazziPair_iff, G.isCodazziPair_iff]
    constructor
    · intro h x u v w
      have h2 := (heq x v w u).2.2.2.2
      have h3 := (heq x u w v).2.2.2.2
      have h' := h x u v w
      linarith
    · intro h x u v w
      have h2 := (heq x v w u).2.2.2.2
      have h3 := (heq x u w v).2.2.2.2
      have h' := h x u v w
      linarith
  tfae_finish

/-- If `c` is a `J`-connection and `J` is `g'`-self-adjoint, then `J` commutes between the first
two arguments of `c.derivBilinearTensor g'`. -/
theorem IsParallelEndo.derivBilinearTensor_apply_left_eq_right
    {c : CovariantDerivative I E (TangentSpace I : M → Type _)}
    {g' : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {J : MetallicStructure I M} (hg' : IsSelfAdjointEndo g' J.toContMDiffSection)
    (hc : IsParallelEndo c J.toContMDiffSection) (x : M) (u v w : TangentSpace I x) :
    c.derivBilinearTensor g' x (J x u) v w = c.derivBilinearTensor g' x u (J x v) w := by
  calc c.derivBilinearTensor g' x (J x u) v w
      = c.derivBilinearTensor g' x v (J x u) w :=
          congr($(c.derivBilinearTensor_apply_comm g'.apply_comm (J x u) v) w)
    _ = c.derivBilinearTensor (twinMetric g' J hg') x v u w :=
          (hc.derivBilinearTensor_twinMetric g' hg' x v u w).symm
    _ = c.derivBilinearTensor (twinMetric g' J hg') x u v w :=
          congr($(c.derivBilinearTensor_apply_comm (twinMetric g' J hg').apply_comm v u) w)
    _ = c.derivBilinearTensor g' x u (J x v) w :=
          hc.derivBilinearTensor_twinMetric g' hg' x u v w

/-- All six `J`-interchange identities `T(J u, v, w) = T(u, J v, w)` for
`T ∈ {C, Γ, C*, Γ*, C†, Γ†}` when `cov` is a `J`-connection and `J` is `g`-self-adjoint. -/
theorem derivBilinearTensor_swap_structure_of_isParallelEndo
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (J : MetallicStructure I M)
    (hJ : IsSelfAdjointEndo g J.toContMDiffSection)
    (hpar : IsParallelEndo cov J.toContMDiffSection) (x : M) (u v w : TangentSpace I x) :
    let G := twinMetric g J hJ
    let covStar := g.conjugateConnection cov
    let covDag := G.conjugateConnection cov
    cov.derivBilinearTensor g x (J x u) v w = cov.derivBilinearTensor g x u (J x v) w ∧
      cov.derivBilinearTensor G x (J x u) v w = cov.derivBilinearTensor G x u (J x v) w ∧
      covStar.derivBilinearTensor g x (J x u) v w = covStar.derivBilinearTensor g x u (J x v) w ∧
      covStar.derivBilinearTensor G x (J x u) v w = covStar.derivBilinearTensor G x u (J x v) w ∧
      covDag.derivBilinearTensor g x (J x u) v w = covDag.derivBilinearTensor g x u (J x v) w ∧
      covDag.derivBilinearTensor G x (J x u) v w = covDag.derivBilinearTensor G x u (J x v) w := by
  intro G covStar covDag
  have hJG := isSelfAdjointEndo_twinMetric g J hJ
  have hparStar := hpar.conjugateConnection g hJ
  have hparDag := hpar.twinConjugateConnection g hJ
  exact ⟨hpar.derivBilinearTensor_apply_left_eq_right hJ x u v w,
    hpar.derivBilinearTensor_apply_left_eq_right hJG x u v w,
    hparStar.derivBilinearTensor_apply_left_eq_right hJ x u v w,
    hparStar.derivBilinearTensor_apply_left_eq_right hJG x u v w,
    hparDag.derivBilinearTensor_apply_left_eq_right hJ x u v w,
    hparDag.derivBilinearTensor_apply_left_eq_right hJG x u v w⟩

end CubicTensorsAndConjugates

section TachibanaAndMetallic

section TachibanaDef

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The Tachibana operator `(Φ_A g)(X, Y, Z)` applied to a smooth nondegenerate metric `g` and a
smooth tangent bundle endomorphism `A` on vector fields `X, Y, Z` at `x`. -/
def tachibanaOp (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (A : Cₛ^∞⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯)
    (X Y Z : Π x : M, TangentSpace I x) (x : M) : ℝ :=
  mvfderiv I (fun y ↦ g y (Y y) (Z y)) x (A x (X x)) -
    mvfderiv I (fun y ↦ g y (A y (Y y)) (Z y)) x (X x) +
    g x (mlieBracket I Y (fun y ↦ A y (X y)) x - A x (mlieBracket I Y X x)) (Z x) +
    g x (Y x) (mlieBracket I Z (fun y ↦ A y (X y)) x - A x (mlieBracket I Z X x))

/-- Definitional formula for the Tachibana operator `tachibanaOp`. -/
theorem tachibanaOp_def (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (A : Cₛ^∞⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯)
    (X Y Z : Π x : M, TangentSpace I x) (x : M) :
    tachibanaOp g A X Y Z x =
      mvfderiv I (fun y ↦ g y (Y y) (Z y)) x (A x (X x)) -
        mvfderiv I (fun y ↦ g y (A y (Y y)) (Z y)) x (X x) +
        g x (mlieBracket I Y (fun y ↦ A y (X y)) x - A x (mlieBracket I Y X x)) (Z x) +
        g x (Y x) (mlieBracket I Z (fun y ↦ A y (X y)) x - A x (mlieBracket I Z X x)) := by
  rw [tachibanaOp]

end TachibanaDef

section FiniteDimensional

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- A metallic structure `J` together with a nondegenerate metric `g` is locally metallic when
the Levi-Civita connection of `g` makes `J` parallel (`∇^g J = 0`). -/
def IsLocallyMetallic (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (J : MetallicStructure I M) : Prop :=
  IsParallelEndo g.leviCivitaConnection J.toContMDiffSection

/-- Unfolding lemma for `IsLocallyMetallic`. -/
theorem isLocallyMetallic_def (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (J : MetallicStructure I M) :
    IsLocallyMetallic g J ↔ IsParallelEndo g.leviCivitaConnection J.toContMDiffSection :=
  Iff.rfl

/-- Characterization of `IsLocallyMetallic` in terms of `g.leviCivitaConnection.hom`. -/
theorem isLocallyMetallic_iff (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (J : MetallicStructure I M) :
    IsLocallyMetallic g J ↔
      ∀ x : M, g.leviCivitaConnection.hom g.leviCivitaConnection J.toContMDiffSection x = 0 :=
  isParallelEndo_def g.leviCivitaConnection J.toContMDiffSection

/-- For a metric-compatible connection `cov` and a `g`-self-adjoint endomorphism `A`,
`cov.hom cov A x u` is itself `g`-self-adjoint. -/
theorem apply_hom_eq_apply_hom_of_isMetricCompatible
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    (hmc : g.IsMetricCompatible cov)
    {A : Cₛ^∞⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯}
    (hA : IsSelfAdjointEndo g A) (x : M) (u v w : TangentSpace I x) :
    g x (cov.hom cov A x u v) w = g x v (cov.hom cov A x u w) := by
  have := FiniteDimensional.completeSpace ℝ E
  let V : Π y : M, TangentSpace I y := extend E v
  let W : Π y : M, TangentSpace I y := extend E w
  have hV : MDiffAt (T% V) x := mdifferentiableAt_extend ..
  have hW : MDiffAt (T% W) x := mdifferentiableAt_extend ..
  have hAmd : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun z ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y (A y)) x :=
    A.contMDiff.mdifferentiableAt (by simp)
  have hAV : MDiffAt (T% fun y ↦ A y (V y)) x := hAmd.clm_bundle_apply hV
  have hAW : MDiffAt (T% fun y ↦ A y (W y)) x := hAmd.clm_bundle_apply hW
  have h1 := hmc.mvfderiv_eq hAV hW u
  have h2 := hmc.mvfderiv_eq hV hAW u
  have hpair : (fun y ↦ g y (A y (V y)) (W y)) = fun y ↦ g y (V y) (A y (W y)) :=
    funext fun y ↦ hA.apply_eq y (V y) (W y)
  have hcov : cov.hom cov A x u v = cov (fun y ↦ A y (V y)) x u - A x (cov V x u) := by
    simpa [V] using cov.hom_apply cov hAmd hV u
  have hcov' : cov.hom cov A x u w = cov (fun y ↦ A y (W y)) x u - A x (cov W x u) := by
    simpa [W] using cov.hom_apply cov hAmd hW u
  rw [hcov, hcov', map_sub, sub_apply, map_sub]
  simp only [V, W, extend_apply_self] at h1 h2
  have h12 : g x (cov (fun y ↦ A y (V y)) x u) w + g x (A x v) (cov W x u) =
      g x (cov V x u) (A x w) + g x v (cov (fun y ↦ A y (W y)) x u) := by
    rw [← h1, hpair, h2]
  rw [hA.apply_eq x (cov V x u) w]
  rw [hA.apply_eq x v (cov W x u)] at h12
  linarith

/-- Tachibana operator identity in terms of a torsion-free connection `cov` and the cubic tensors
of `g` and its twin metric `G`. -/
theorem tachibanaOp_eq_of_isTorsionFree
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (J : MetallicStructure I M)
    (hJ : IsSelfAdjointEndo g J.toContMDiffSection)
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)} (ht : cov.IsTorsionFree)
    {X Y Z : Π x : M, TangentSpace I x} {x : M}
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) (hZ : MDiffAt (T% Z) x) :
    tachibanaOp g J.toContMDiffSection X Y Z x =
      cov.derivBilinearTensor g x (Y x) (Z x) (J x (X x)) -
        cov.derivBilinearTensor (twinMetric g J hJ) x (Y x) (Z x) (X x) +
        g x (cov.hom cov J.toContMDiffSection x (Y x) (X x)) (Z x) +
        g x (cov.hom cov J.toContMDiffSection x (Z x) (X x)) (Y x) := by
  have := FiniteDimensional.completeSpace ℝ E
  have hJX : MDiffAt (T% fun y ↦ J y (X y)) x := J.mdifferentiableAt_apply hX
  let G := twinMetric g J hJ
  have hGpair : (fun y ↦ g y (J y (Y y)) (Z y)) = fun y ↦ G y (Y y) (Z y) := by
    ext y
    exact (twinMetric_apply g J hJ y (Y y) (Z y)).symm
  have hm1 := cov.derivBilinearTensor_apply (fun _ _ ↦ g.mdifferentiableAt_apply) hY hZ (J x (X x))
  have hm2 := cov.derivBilinearTensor_apply (fun _ _ ↦ G.mdifferentiableAt_apply) hY hZ (X x)
  have hbr (W : Π y : M, TangentSpace I y) (hW : MDiffAt (T% W) x) :
      mlieBracket I W (fun y ↦ J y (X y)) x - J x (mlieBracket I W X x) =
        cov.hom cov J.toContMDiffSection x (W x) (X x) - cov W x (J x (X x)) +
          J x (cov W x (X x)) := by
    rw [← (CovariantDerivative.isTorsionFree_iff cov).mp ht hW hJX,
      ← (CovariantDerivative.isTorsionFree_iff cov).mp ht hW hX,
      cov.hom_apply cov (J.mdifferentiableAt x) hX (W x), map_sub]
    abel
  rw [tachibanaOp_def, hGpair, hbr Y hY, hbr Z hZ]
  have hm1' : mvfderiv I (fun y ↦ g y (Y y) (Z y)) x (J x (X x)) =
      cov.derivBilinearTensor g x (Y x) (Z x) (J x (X x)) +
        g x (cov Y x (J x (X x))) (Z x) + g x (Y x) (cov Z x (J x (X x))) := by
    linarith
  have hm2' : mvfderiv I (fun y ↦ G y (Y y) (Z y)) x (X x) =
      cov.derivBilinearTensor G x (Y x) (Z x) (X x) +
        G x (cov Y x (X x)) (Z x) + G x (Y x) (cov Z x (X x)) := by
    linarith
  simp only [MetallicStructure.toContMDiffSection_apply] at hm1' ⊢
  rw [hm1', hm2']
  simp only [map_add, map_sub, add_apply, sub_apply, G, twinMetric_apply,
    hJ.apply_eq x (Y x) (cov Z x (X x)), g.apply_comm x (Y x) (cov.hom cov J.toContMDiffSection
    x (Z x) (X x))]
  ring

/-- Expression for `tachibanaOp` using the Levi-Civita connection `g.leviCivitaConnection`. -/
theorem tachibanaOp_eq_of_leviCivita
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (J : MetallicStructure I M)
    (hJ : IsSelfAdjointEndo g J.toContMDiffSection)
    {X Y Z : Π x : M, TangentSpace I x} {x : M}
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) (hZ : MDiffAt (T% Z) x) :
    let cov := g.leviCivitaConnection
    tachibanaOp g J.toContMDiffSection X Y Z x =
      -g x (cov.hom cov J.toContMDiffSection x (X x) (Y x)) (Z x) +
        g x (cov.hom cov J.toContMDiffSection x (Y x) (X x)) (Z x) +
        g x (cov.hom cov J.toContMDiffSection x (Z x) (X x)) (Y x) := by
  intro cov
  have := FiniteDimensional.completeSpace ℝ E
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  have hlc := g.isLeviCivitaConnection_leviCivitaConnection
  have ht : cov.IsTorsionFree :=
    (CovariantDerivative.isTorsionFree_iff_torsion_eq_zero cov).mpr hlc.torsion
  rw [tachibanaOp_eq_of_isTorsionFree g J hJ ht hX hY hZ,
    derivBilinearTensor_twinMetric cov g J hJ x (Y x) (Z x) (X x),
    hlc.derivBilinearTensor_eq_zero x]
  simp only [zero_apply, zero_add, zero_sub]
  rw [apply_hom_eq_apply_hom_of_isMetricCompatible hlc.isMetricCompatible hJ x (X x) (Y x) (Z x)]

/-- Key symmetry identity for the Tachibana operator with respect to the Levi-Civita connection:
`(Φ_J g)(X, Y, Z) + (Φ_J g)(Y, X, Z) = 2 g((∇^g_Z J) X, Y)`. -/
theorem tachibanaOp_add_swap_eq_of_leviCivita
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (J : MetallicStructure I M)
    (hJ : IsSelfAdjointEndo g J.toContMDiffSection)
    {X Y Z : Π x : M, TangentSpace I x} {x : M}
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) (hZ : MDiffAt (T% Z) x) :
    let cov := g.leviCivitaConnection
    tachibanaOp g J.toContMDiffSection X Y Z x +
        tachibanaOp g J.toContMDiffSection Y X Z x =
      2 * g x (cov.hom cov J.toContMDiffSection x (Z x) (X x)) (Y x) := by
  intro cov
  have hlc := g.isLeviCivitaConnection_leviCivitaConnection
  rw [tachibanaOp_eq_of_leviCivita g J hJ hX hY hZ,
    tachibanaOp_eq_of_leviCivita g J hJ hY hX hZ,
    g.apply_comm x (cov.hom cov J.toContMDiffSection x (Z x) (Y x)) (X x),
    ← apply_hom_eq_apply_hom_of_isMetricCompatible hlc.isMetricCompatible hJ x (Z x) (X x) (Y x)]
  ring

/-- A metallic pseudo-Riemannian manifold `(M, J, g)` is locally metallic (`∇^g J = 0`) if and
only if its Tachibana operator `Φ_J g` vanishes on all differentiable vector fields. -/
theorem isLocallyMetallic_iff_tachibanaOp_eq_zero
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (J : MetallicStructure I M)
    (hJ : IsSelfAdjointEndo g J.toContMDiffSection) :
    IsLocallyMetallic g J ↔
      ∀ ⦃X Y Z : Π x : M, TangentSpace I x⦄ ⦃x : M⦄,
        MDiffAt (T% X) x → MDiffAt (T% Y) x → MDiffAt (T% Z) x →
          tachibanaOp g J.toContMDiffSection X Y Z x = 0 := by
  constructor
  · intro h X Y Z x hX hY hZ
    rw [tachibanaOp_eq_of_leviCivita g J hJ hX hY hZ, h.hom_eq_zero x]
    simp
  · intro h
    rw [isLocallyMetallic_iff]
    intro x
    ext u v
    refine (g.nondegenerate x).1 _ fun w ↦ ?_
    change g x (g.leviCivitaConnection.hom g.leviCivitaConnection J.toContMDiffSection x u v) w = 0
    have hsum := tachibanaOp_add_swap_eq_of_leviCivita g J hJ
      (mdifferentiableAt_extend I E v) (mdifferentiableAt_extend I E w)
      (mdifferentiableAt_extend I E u)
    rw [h (mdifferentiableAt_extend ..) (mdifferentiableAt_extend ..) (mdifferentiableAt_extend ..),
      h (mdifferentiableAt_extend ..) (mdifferentiableAt_extend ..) (mdifferentiableAt_extend ..),
      extend_apply_self, extend_apply_self, extend_apply_self] at hsum
    linarith

/-- On a Hausdorff manifold, `IsLocallyMetallic g J` is equivalent to vanishing of `Φ_J g` on all
globally smooth vector fields. -/
theorem isLocallyMetallic_iff_tachibanaOp_eq_zero_of_contMDiff [T2Space M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (J : MetallicStructure I M)
    (hJ : IsSelfAdjointEndo g J.toContMDiffSection) :
    IsLocallyMetallic g J ↔
      ∀ ⦃X Y Z : Π x : M, TangentSpace I x⦄,
        CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) → CMDiff ∞ (T% Z) →
          ∀ x : M, tachibanaOp g J.toContMDiffSection X Y Z x = 0 := by
  constructor
  · intro h X Y Z hX hY hZ x
    exact (isLocallyMetallic_iff_tachibanaOp_eq_zero g J hJ).mp h
      (hX.mdifferentiableAt (by simp)) (hY.mdifferentiableAt (by simp))
      (hZ.mdifferentiableAt (by simp))
  · intro h
    rw [isLocallyMetallic_iff]
    intro x
    ext u v
    refine (g.nondegenerate x).1 _ fun w ↦ ?_
    change g x (g.leviCivitaConnection.hom g.leviCivitaConnection J.toContMDiffSection x u v) w = 0
    obtain ⟨X, hX, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
    obtain ⟨Y, hY, rfl⟩ := exists_contMDiff_section_eq I E ∞ w
    obtain ⟨Z, hZ, rfl⟩ := exists_contMDiff_section_eq I E ∞ u
    have hsum := tachibanaOp_add_swap_eq_of_leviCivita g J hJ
      (hX.mdifferentiable (by simp) x) (hY.mdifferentiable (by simp) x)
      (hZ.mdifferentiable (by simp) x)
    rw [h hX hY hZ x, h hY hX hZ x] at hsum
    linarith

/-- If `cov` is torsion-free, `cov` is a `J`-connection, and `(g, cov)` is Codazzi-coupled, then
the Tachibana operator `Φ_J g` vanishes identically. -/
theorem tachibanaOp_eq_zero_of_isParallelEndo_of_isCodazziPair
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (J : MetallicStructure I M)
    (hJ : IsSelfAdjointEndo g J.toContMDiffSection)
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)} (ht : cov.IsTorsionFree)
    (hpar : IsParallelEndo cov J.toContMDiffSection) (hcod : g.IsCodazziPair cov)
    ⦃X Y Z : Π x : M, TangentSpace I x⦄ ⦃x : M⦄
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) (hZ : MDiffAt (T% Z) x) :
    tachibanaOp g J.toContMDiffSection X Y Z x = 0 := by
  rw [tachibanaOp_eq_of_isTorsionFree g J hJ ht hX hY hZ,
    hpar.derivBilinearTensor_twinMetric g hJ, hpar.hom_eq_zero x]
  simp only [zero_apply, map_zero, add_zero]
  have h1 : cov.derivBilinearTensor g x (Y x) (Z x) (J x (X x)) =
      cov.derivBilinearTensor g x (J x (X x)) (Z x) (Y x) :=
    isCodazziPair_derivBilinearTensor_swap_first_third hcod x (Y x) (Z x) (J x (X x))
  have h2 : cov.derivBilinearTensor g x (J x (X x)) (Z x) (Y x) =
      cov.derivBilinearTensor g x (X x) (J x (Z x)) (Y x) :=
    hpar.derivBilinearTensor_apply_left_eq_right hJ x (X x) (Z x) (Y x)
  have h3 : cov.derivBilinearTensor g x (X x) (J x (Z x)) (Y x) =
      cov.derivBilinearTensor g x (Y x) (J x (Z x)) (X x) :=
    isCodazziPair_derivBilinearTensor_swap_first_third hcod x (X x) (J x (Z x)) (Y x)
  linarith

/-- If a torsion-free `J`-connection `cov` forms a Codazzi pair with `g`, then `(M, J, g)` is a
locally metallic pseudo-Riemannian manifold. -/
theorem isLocallyMetallic_of_isParallelEndo_of_isCodazziPair
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (J : MetallicStructure I M)
    (hJ : IsSelfAdjointEndo g J.toContMDiffSection)
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)} (ht : cov.IsTorsionFree)
    (hpar : IsParallelEndo cov J.toContMDiffSection) (hcod : g.IsCodazziPair cov) :
    IsLocallyMetallic g J :=
  (isLocallyMetallic_iff_tachibanaOp_eq_zero g J hJ).mpr
    (tachibanaOp_eq_zero_of_isParallelEndo_of_isCodazziPair g J hJ ht hpar hcod)

/-- A non-integrable metallic manifold `(M, J, g)` is quasi-metallic when the cyclic sum of
`(Φ_J g)(X, Y, Z)` vanishes on all differentiable vector fields. -/
def IsQuasiMetallic (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (J : MetallicStructure I M) : Prop :=
  ¬ IsIntegrable J.toContMDiffSection ∧
    ∀ ⦃X Y Z : Π x : M, TangentSpace I x⦄ ⦃x : M⦄,
      MDiffAt (T% X) x → MDiffAt (T% Y) x → MDiffAt (T% Z) x →
        tachibanaOp g J.toContMDiffSection X Y Z x +
          tachibanaOp g J.toContMDiffSection Y Z X x +
          tachibanaOp g J.toContMDiffSection Z X Y x = 0

/-- Unfolding lemma for `IsQuasiMetallic`. -/
theorem isQuasiMetallic_def (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (J : MetallicStructure I M) :
    IsQuasiMetallic g J ↔
      ¬ IsIntegrable J.toContMDiffSection ∧
        ∀ ⦃X Y Z : Π x : M, TangentSpace I x⦄ ⦃x : M⦄,
          MDiffAt (T% X) x → MDiffAt (T% Y) x → MDiffAt (T% Z) x →
            tachibanaOp g J.toContMDiffSection X Y Z x +
              tachibanaOp g J.toContMDiffSection Y Z X x +
              tachibanaOp g J.toContMDiffSection Z X Y x = 0 :=
  Iff.rfl

/-- Cyclic Tachibana identity for any torsion-free connection `cov` forming a Codazzi pair with
`g`: `(Φ_J g)(X, Y, Z) + (Φ_J g)(Y, Z, X) + (Φ_J g)(Z, X, Y) =`
`g((∇_X J)Y, Z) + g((∇_Y J)Z, X) + g((∇_Z J)X, Y)`. -/
theorem tachibanaOp_cyclic_eq
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (J : MetallicStructure I M)
    (hJ : IsSelfAdjointEndo g J.toContMDiffSection)
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)} (ht : cov.IsTorsionFree)
    (hcod : g.IsCodazziPair cov)
    {X Y Z : Π x : M, TangentSpace I x} {x : M}
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) (hZ : MDiffAt (T% Z) x) :
    tachibanaOp g J.toContMDiffSection X Y Z x +
        tachibanaOp g J.toContMDiffSection Y Z X x +
        tachibanaOp g J.toContMDiffSection Z X Y x =
      g x (cov.hom cov J.toContMDiffSection x (X x) (Y x)) (Z x) +
        g x (cov.hom cov J.toContMDiffSection x (Y x) (Z x)) (X x) +
        g x (cov.hom cov J.toContMDiffSection x (Z x) (X x)) (Y x) := by
  rw [tachibanaOp_eq_of_isTorsionFree g J hJ ht hX hY hZ,
    tachibanaOp_eq_of_isTorsionFree g J hJ ht hY hZ hX,
    tachibanaOp_eq_of_isTorsionFree g J hJ ht hZ hX hY,
    derivBilinearTensor_twinMetric cov g J hJ x (Y x) (Z x) (X x),
    derivBilinearTensor_twinMetric cov g J hJ x (Z x) (X x) (Y x),
    derivBilinearTensor_twinMetric cov g J hJ x (X x) (Y x) (Z x)]
  have hswap (a b c : TangentSpace I x) :
      cov.derivBilinearTensor g x a b c = cov.derivBilinearTensor g x b c a := by
    calc cov.derivBilinearTensor g x a b c
        = cov.derivBilinearTensor g x b a c :=
            congr($(cov.derivBilinearTensor_apply_comm g.apply_comm a b) c)
      _ = cov.derivBilinearTensor g x b c a :=
            isCodazziPair_derivBilinearTensor_swap_second_third hcod x b a c
  have h1 := hswap (Y x) (Z x) (J x (X x))
  have h2 := hswap (Z x) (X x) (J x (Y x))
  have h3 := hswap (X x) (Y x) (J x (Z x))
  have g1 := g.apply_comm x (Y x) (cov.hom cov J.toContMDiffSection x (X x) (Z x))
  have g2 := g.apply_comm x (Z x) (cov.hom cov J.toContMDiffSection x (Y x) (X x))
  have g3 := g.apply_comm x (X x) (cov.hom cov J.toContMDiffSection x (Z x) (Y x))
  linarith

/-- Characterization of quasi-metallic pseudo-Riemannian manifolds via any torsion-free
connection `cov` forming a Codazzi pair with `g`. -/
theorem isQuasiMetallic_iff
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (J : MetallicStructure I M)
    (hJ : IsSelfAdjointEndo g J.toContMDiffSection)
    (hni : ¬ IsIntegrable J.toContMDiffSection)
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)} (ht : cov.IsTorsionFree)
    (hcod : g.IsCodazziPair cov) :
    IsQuasiMetallic g J ↔
      ∀ (x : M) (u v w : TangentSpace I x),
        g x (cov.hom cov J.toContMDiffSection x u v) w +
          g x (cov.hom cov J.toContMDiffSection x v w) u +
          g x (cov.hom cov J.toContMDiffSection x w u) v = 0 := by
  constructor
  · intro ⟨_, h⟩ x u v w
    have heq := tachibanaOp_cyclic_eq g J hJ ht hcod
      (mdifferentiableAt_extend I E u) (mdifferentiableAt_extend I E v)
      (mdifferentiableAt_extend I E w)
    rw [h (mdifferentiableAt_extend ..) (mdifferentiableAt_extend ..)
      (mdifferentiableAt_extend ..)] at heq
    simpa only [extend_apply_self] using heq.symm
  · intro h
    refine ⟨hni, fun X Y Z x hX hY hZ ↦ ?_⟩
    rw [tachibanaOp_cyclic_eq g J hJ ht hcod hX hY hZ]
    exact h x (X x) (Y x) (Z x)

/-- On a Hausdorff manifold, `IsQuasiMetallic g J` is equivalent to non-integrability of `J`
together with vanishing of the cyclic Tachibana sum on globally smooth vector fields. -/
theorem isQuasiMetallic_iff_of_contMDiff [T2Space M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (J : MetallicStructure I M)
    (hJ : IsSelfAdjointEndo g J.toContMDiffSection) :
    IsQuasiMetallic g J ↔
      ¬ IsIntegrable J.toContMDiffSection ∧
        ∀ ⦃X Y Z : Π x : M, TangentSpace I x⦄,
          CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) → CMDiff ∞ (T% Z) →
            ∀ x : M,
              tachibanaOp g J.toContMDiffSection X Y Z x +
                tachibanaOp g J.toContMDiffSection Y Z X x +
                tachibanaOp g J.toContMDiffSection Z X Y x = 0 := by
  have := FiniteDimensional.completeSpace ℝ E
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let cov := g.leviCivitaConnection
  have hlc := g.isLeviCivitaConnection_leviCivitaConnection
  have ht : cov.IsTorsionFree :=
    (CovariantDerivative.isTorsionFree_iff_torsion_eq_zero cov).mpr hlc.torsion
  have hcod : g.IsCodazziPair cov := (g.isCodazziPair_iff cov).mpr fun x u v w ↦ by
    simp only [cov, hlc.derivBilinearTensor_eq_zero x, zero_apply]
  constructor
  · intro ⟨hni, h⟩
    refine ⟨hni, fun X Y Z hX hY hZ x ↦ h (hX.mdifferentiableAt (by simp))
      (hY.mdifferentiableAt (by simp)) (hZ.mdifferentiableAt (by simp))⟩
  · intro ⟨hni, h⟩
    refine ⟨hni, fun X Y Z x hX hY hZ ↦ ?_⟩
    obtain ⟨X', hX', hX'x⟩ := exists_contMDiff_section_eq I E ∞ (X x)
    obtain ⟨Y', hY', hY'x⟩ := exists_contMDiff_section_eq I E ∞ (Y x)
    obtain ⟨Z', hZ', hZ'x⟩ := exists_contMDiff_section_eq I E ∞ (Z x)
    have h1 := tachibanaOp_cyclic_eq g J hJ ht hcod hX hY hZ
    have h2 := tachibanaOp_cyclic_eq g J hJ ht hcod
      (hX'.mdifferentiable (by simp) x) (hY'.mdifferentiable (by simp) x)
      (hZ'.mdifferentiable (by simp) x)
    rw [hX'x, hY'x, hZ'x, ← h1] at h2
    rw [← h2]
    exact h hX' hY' hZ' x

end FiniteDimensional

end TachibanaAndMetallic

end Papers.arxiv_2206_00957

end
