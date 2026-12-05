module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Esra Erkan, Kazuhiko Takano, Mehmet
   Gülbahar, "Locally Product-like Statistical Manifolds and Their Hypersurfaces",
   arXiv:2212.02862v1, https://arxiv.org/abs/2212.02862v1. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.AffineDifferentialGeometry.StatisticalConnection
public import TauCeti.Geometry.Manifold.Riemannian.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Hom

import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Musical
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Almost Product-like, Locally Product-like, and Para Contact-like Structures

Core structures and foundational lemmas from Sections 2, 3, and 6 of Erkan--Takano--Gülbahar:
constant-curvature statistical manifolds, almost product-like Riemannian manifolds, locally
product-like statistical manifolds, product space form curvature condition `(o)`, almost para
contact-like and para contact-like metric structures, and duality lemmas `Takano:lemma:1` and
`Takano:lemma:2`.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_02862

open Bundle CovariantDerivative FiberBundle Manifold TauCeti.Manifold
open scoped ContDiff Manifold Topology

/-! ### 1. Constant-Curvature Statistical Manifolds (§2) -/

section StatisticalCurvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

/-- A statistical manifold `(M, g, ∇)` has constant curvature `c` (`main.tex:99–102`) when its
curvature tensor satisfies `R(X, Y) Z = c (g(Y, Z) X - g(X, Z) Y)`. -/
def IsConstantCurvature
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞] (c : ℝ) : Prop :=
  ∀ (x : M) (u v w : TangentSpace I x),
    cov.curvatureTensor x u v w = c • (g.inner x v w • u - g.inner x u w • v)

/-- Definitional unfolding lemma for `IsConstantCurvature`. -/
theorem isConstantCurvature_def
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞] (c : ℝ) :
    IsConstantCurvature g cov c ↔
      ∀ (x : M) (u v w : TangentSpace I x),
        cov.curvatureTensor x u v w = c • (g.inner x v w • u - g.inner x u w • v) := by
  rw [IsConstantCurvature]

/-- Characterization of `IsConstantCurvature`. -/
@[simp]
theorem isConstantCurvature_iff
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞] (c : ℝ) :
    IsConstantCurvature g cov c ↔
      ∀ (x : M) (u v w : TangentSpace I x),
        cov.curvatureTensor x u v w = c • (g.inner x v w • u - g.inner x u w • v) :=
  isConstantCurvature_def g cov c

/-- Dual curvature skew-pairing (`main.tex:96`):
`g(R(X, Y) Z, W) = -g(Z, R^*(X, Y) W)`. -/
theorem inner_curvatureTensor_eq_neg_dual
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞]
    (x : M) (u v z w : TangentSpace I x) :
    g.inner x (cov.curvatureTensor x u v z) w =
      -g.inner x z ((g.toNondegenerateMetric.conjugateConnection cov).curvatureTensor x u v w) := by
  have h := (g.toNondegenerateMetric.areConjugateConnections_conjugateConnection
    cov).apply_curvatureTensor_add_eq_zero x u v z w
  simp only [ContMDiffRiemannianMetric.toNondegenerateMetric_apply] at h
  linarith

/-- Flatness duality (`main.tex:98`): `R` vanishes identically iff `R^*` vanishes identically. -/
theorem forall_curvatureTensor_eq_zero_iff_dual
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞] :
    (∀ x : M, cov.curvatureTensor x = 0) ↔
      ∀ x : M, (g.toNondegenerateMetric.conjugateConnection cov).curvatureTensor x = 0 :=
  (g.toNondegenerateMetric.areConjugateConnections_conjugateConnection
    cov).forall_curvatureTensor_eq_zero_iff

/-- Constant-curvature duality (`main.tex:96–102`): `(M, g, ∇)` has constant curvature `c` iff
`(M, g, ∇^*)` has constant curvature `c`. -/
theorem isConstantCurvature_dual_iff
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞] (c : ℝ) :
    IsConstantCurvature g (g.toNondegenerateMetric.conjugateConnection cov) c ↔
      IsConstantCurvature g cov c := by
  suffices ∀ {c₁ c₂ : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
      [ContMDiffCovariantDerivative c₁ ∞] [ContMDiffCovariantDerivative c₂ ∞],
      g.toNondegenerateMetric.AreConjugateConnections c₁ c₂ →
      IsConstantCurvature g c₁ c → IsConstantCurvature g c₂ c by
    refine ⟨this ((g.toNondegenerateMetric.areConjugateConnections_comm _ _).mp
        (g.toNondegenerateMetric.areConjugateConnections_conjugateConnection cov)),
      this (g.toNondegenerateMetric.areConjugateConnections_conjugateConnection cov)⟩
  intro c₁ c₂ _ _ hconj hc x u v w
  rw [← sub_eq_zero]
  refine (g.toNondegenerateMetric.nondegenerate x).2 _ fun z ↦ ?_
  have horth := hconj.apply_curvatureTensor_add_eq_zero x u v z w
  simp only [ContMDiffRiemannianMetric.toNondegenerateMetric_apply, hc x u v z,
    map_smul, map_sub, smul_apply, sub_apply, smul_eq_mul] at horth
  change (g.toNondegenerateMetric x) z
    (c₂.curvatureTensor x u v w - c • (g.inner x v w • u - g.inner x u w • v)) = 0
  rw [ContMDiffRiemannianMetric.toNondegenerateMetric_apply, map_sub, map_smul, map_sub, map_smul,
    map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, g.symm x z u, g.symm x z v]
  linarith

end StatisticalCurvature

/-! ### 2. Almost Product and Almost Product-like Riemannian Structures (§2–§3) -/

/-- Smooth almost product structure `F` on `M` (`main.tex:110–113`): `F^2 = I`. -/
structure AlmostProductStructure
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] where
  /-- The underlying smooth `(1, 1)`-tensor field `F`. -/
  F : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x
  /-- Smoothness of `F` as a section of `End(TM)`. -/
  contMDiff_F : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
    (fun x ↦ TotalSpace.mk' (E →L[ℝ] E) (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y)
      x (F x))
  /-- Involution property `F^2 = I` (`eq1`). -/
  F_sq : ∀ (x : M) (v : TangentSpace I x), F x (F x v) = v

section AlmostProductLike

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Predicate expressing that `(M, g, F, F*)` is an almost product-like Riemannian manifold
(`main.tex:154–160`): `F` and `F*` are smooth `(1, 1)`-tensors with `F^2 = I` and
`g(F X, Y) = g(X, F* Y)` (`eq6`). -/
def IsAlmostProductLike (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (F FStar : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x) : Prop :=
  ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
    (fun x ↦ TotalSpace.mk' (E →L[ℝ] E) (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y)
      x (F x)) ∧
  ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
    (fun x ↦ TotalSpace.mk' (E →L[ℝ] E) (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y)
      x (FStar x)) ∧
  (∀ (x : M) (v : TangentSpace I x), F x (F x v) = v) ∧
  (∀ (x : M) (u v : TangentSpace I x), g.inner x (F x u) v = g.inner x u (FStar x v))

/-- Unfolding lemma for `IsAlmostProductLike`. -/
theorem isAlmostProductLike_def
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (F FStar : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x) :
    IsAlmostProductLike g F FStar ↔
      ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
        (fun x ↦ TotalSpace.mk' (E →L[ℝ] E)
          (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) x (F x)) ∧
      ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
        (fun x ↦ TotalSpace.mk' (E →L[ℝ] E)
          (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) x (FStar x)) ∧
      (∀ (x : M) (v : TangentSpace I x), F x (F x v) = v) ∧
      (∀ (x : M) (u v : TangentSpace I x), g.inner x (F x u) v = g.inner x u (FStar x v)) := by
  rw [IsAlmostProductLike]

end AlmostProductLike

/-- Smooth almost product-like Riemannian structure `(M, g, F, F*)` (`main.tex:154–160`). -/
structure AlmostProductLikeStructure
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) where
  /-- The almost product `(1, 1)`-tensor field `F`. -/
  F : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x
  /-- The `g`-adjoint `(1, 1)`-tensor field `F*`. -/
  FStar : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x
  /-- Smoothness of `F`. -/
  contMDiff_F : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
    (fun x ↦ TotalSpace.mk' (E →L[ℝ] E) (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y)
      x (F x))
  /-- Smoothness of `F*`. -/
  contMDiff_FStar : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
    (fun x ↦ TotalSpace.mk' (E →L[ℝ] E) (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y)
      x (FStar x))
  /-- Involution property `F^2 = I` (`eq1`). -/
  F_sq : ∀ (x : M) (v : TangentSpace I x), F x (F x v) = v
  /-- Adjointness relation `g(F X, Y) = g(X, F* Y)` (`eq6`). -/
  inner_F_eq : ∀ (x : M) (u v : TangentSpace I x), g.inner x (F x u) v = g.inner x u (FStar x v)

section AlmostProductLikeDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

namespace AlmostProductLikeStructure

variable {g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}

/-- Extensionality for `AlmostProductLikeStructure`. -/
@[ext]
theorem ext {S₁ S₂ : AlmostProductLikeStructure I M g}
    (hF : ∀ x, S₁.F x = S₂.F x) (hFStar : ∀ x, S₁.FStar x = S₂.FStar x) : S₁ = S₂ := by
  cases S₁; cases S₂; simp only [mk.injEq]
  exact ⟨funext hF, funext hFStar⟩

/-- Pointwise involution `(F_x)^2 = I`. -/
@[simp]
theorem F_apply_F (S : AlmostProductLikeStructure I M g) (x : M) (v : TangentSpace I x) :
    S.F x (S.F x v) = v :=
  S.F_sq x v

/-- Dual adjoint relation `g(u, F v) = g(F* u, v)`. -/
theorem inner_eq_FStar (S : AlmostProductLikeStructure I M g) (x : M)
    (u v : TangentSpace I x) :
    g.inner x u (S.F x v) = g.inner x (S.FStar x u) v := by
  rw [g.symm x u (S.F x v), S.inner_F_eq x v u, g.symm x v (S.FStar x u)]

/-- Involution of the adjoint tensor `(F*)^2 = I` (`main.tex:162`). -/
@[simp]
theorem FStar_sq (S : AlmostProductLikeStructure I M g) (x : M) (v : TangentSpace I x) :
    S.FStar x (S.FStar x v) = v := by
  rw [← sub_eq_zero]
  refine (g.toNondegenerateMetric.nondegenerate x).1 _ fun w ↦ ?_
  change (g.toNondegenerateMetric x) (S.FStar x (S.FStar x v) - v) w = 0
  rw [ContMDiffRiemannianMetric.toNondegenerateMetric_apply, map_sub, sub_apply,
    ← S.inner_eq_FStar, ← S.inner_eq_FStar, S.F_sq, sub_self]

/-- Compatibility `g(F X, F* Y) = g(X, Y)` (`eq7`, `main.tex:164`). -/
@[simp]
theorem inner_F_FStar (S : AlmostProductLikeStructure I M g) (x : M)
    (u v : TangentSpace I x) :
    g.inner x (S.F x u) (S.FStar x v) = g.inner x u v := by
  rw [S.inner_F_eq, S.FStar_sq]

/-- Uniqueness of the `g`-adjoint tensor `F*`. -/
theorem FStar_unique (S : AlmostProductLikeStructure I M g) (x : M)
    (G : TangentSpace I x →L[ℝ] TangentSpace I x)
    (hG : ∀ u v, g.inner x (S.F x u) v = g.inner x u (G v)) :
    G = S.FStar x := by
  ext v; rw [← sub_eq_zero]
  refine (g.toNondegenerateMetric.nondegenerate x).2 _ fun u ↦ ?_
  change (g.toNondegenerateMetric x) u (G v - S.FStar x v) = 0
  rw [ContMDiffRiemannianMetric.toNondegenerateMetric_apply, map_sub, ← hG u v,
    S.inner_F_eq, sub_self]

/-- Swapping `(F, F*)` produces the dual almost product-like structure (`main.tex:162, 167`). -/
def dual (S : AlmostProductLikeStructure I M g) : AlmostProductLikeStructure I M g where
  F := S.FStar
  FStar := S.F
  contMDiff_F := S.contMDiff_FStar
  contMDiff_FStar := S.contMDiff_F
  F_sq := S.FStar_sq
  inner_F_eq x u v := (S.inner_eq_FStar x u v).symm

/-- Definitional unfolding of `dual.F`. -/
@[simp]
theorem dual_F (S : AlmostProductLikeStructure I M g) : S.dual.F = S.FStar := by
  rw [dual]

/-- Definitional unfolding of `dual.FStar`. -/
@[simp]
theorem dual_FStar (S : AlmostProductLikeStructure I M g) : S.dual.FStar = S.F := by
  rw [dual]

/-- Biduality `(F*)* = F` (`main.tex:162`). -/
@[simp]
theorem dual_dual (S : AlmostProductLikeStructure I M g) : S.dual.dual = S := by
  ext x <;> simp

/-- Smoothness of `x ↦ F_x(X x)` for any smooth vector field `X`. -/
theorem contMDiff_F_apply (S : AlmostProductLikeStructure I M g)
    {X : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) :
    CMDiff ∞ (T% fun x ↦ S.F x (X x)) :=
  fun x ↦ (S.contMDiff_F x).clm_bundle_apply (hX x)

/-- Smoothness of `x ↦ F*_x(X x)` for any smooth vector field `X`. -/
theorem contMDiff_FStar_apply (S : AlmostProductLikeStructure I M g)
    {X : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) :
    CMDiff ∞ (T% fun x ↦ S.FStar x (X x)) :=
  S.dual.contMDiff_F_apply hX

/-- Differentiability of `F` at `x`. -/
theorem mdifferentiableAt_F (S : AlmostProductLikeStructure I M g) (x : M) :
    MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y (S.F y)) x :=
  (S.contMDiff_F x).mdifferentiableAt (by simp)

/-- Differentiability of `F*` at `x`. -/
theorem mdifferentiableAt_FStar (S : AlmostProductLikeStructure I M g) (x : M) :
    MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y (S.FStar y)) x :=
  (S.contMDiff_FStar x).mdifferentiableAt (by simp)

/-- Differentiability of `y ↦ F_y(X y)` at `x`. -/
theorem mdifferentiableAt_F_apply (S : AlmostProductLikeStructure I M g)
    {X : Π y : M, TangentSpace I y} {x : M} (hX : MDiffAt (T% X) x) :
    MDiffAt (T% fun y ↦ S.F y (X y)) x :=
  (S.mdifferentiableAt_F x).clm_bundle_apply hX

/-- Differentiability of `y ↦ F*_y(X y)` at `x`. -/
theorem mdifferentiableAt_FStar_apply (S : AlmostProductLikeStructure I M g)
    {X : Π y : M, TangentSpace I y} {x : M} (hX : MDiffAt (T% X) x) :
    MDiffAt (T% fun y ↦ S.FStar y (X y)) x :=
  S.dual.mdifferentiableAt_F_apply hX

/-- Eigen-projection `P = (I + F) / 2` (`main.tex:115–119`). -/
def projPos (S : AlmostProductLikeStructure I M g) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x :=
  (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ (TangentSpace I x) + S.F x)

/-- Eigen-projection `Q = (I - F) / 2` (`main.tex:115–119`). -/
def projNeg (S : AlmostProductLikeStructure I M g) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x :=
  (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ (TangentSpace I x) - S.F x)

/-- Decomposition `F = P - Q` (`main.tex:117`). -/
theorem projPos_sub_projNeg (S : AlmostProductLikeStructure I M g) (x : M) :
    S.projPos x - S.projNeg x = S.F x := by
  ext v
  simp only [projPos, projNeg, sub_apply, smul_apply, add_apply, ContinuousLinearMap.id_apply]
  module

/-- Resolution of the identity `P + Q = I` (`main.tex:115`). -/
theorem projPos_add_projNeg (S : AlmostProductLikeStructure I M g) (x : M) :
    S.projPos x + S.projNeg x = ContinuousLinearMap.id ℝ (TangentSpace I x) := by
  ext v
  simp only [projPos, projNeg, add_apply, smul_apply, sub_apply, ContinuousLinearMap.id_apply]
  module

/-- Idempotence `P^2 = P`. -/
theorem projPos_sq (S : AlmostProductLikeStructure I M g) (x : M) (v : TangentSpace I x) :
    S.projPos x (S.projPos x v) = S.projPos x v := by
  simp only [projPos, smul_apply, add_apply, ContinuousLinearMap.id_apply, map_smul, map_add,
    S.F_sq]
  module

/-- Idempotence `Q^2 = Q`. -/
theorem projNeg_sq (S : AlmostProductLikeStructure I M g) (x : M) (v : TangentSpace I x) :
    S.projNeg x (S.projNeg x v) = S.projNeg x v := by
  simp only [projNeg, smul_apply, sub_apply, ContinuousLinearMap.id_apply, map_smul, map_sub,
    S.F_sq]
  module

/-- Orthogonality `P Q = 0`. -/
theorem projPos_comp_projNeg (S : AlmostProductLikeStructure I M g) (x : M)
    (v : TangentSpace I x) : S.projPos x (S.projNeg x v) = 0 := by
  simp only [projPos, projNeg, smul_apply, add_apply, sub_apply, ContinuousLinearMap.id_apply,
    map_smul, map_sub, S.F_sq]
  module

/-- Orthogonality `Q P = 0`. -/
theorem projNeg_comp_projPos (S : AlmostProductLikeStructure I M g) (x : M)
    (v : TangentSpace I x) : S.projNeg x (S.projPos x v) = 0 := by
  simp only [projPos, projNeg, smul_apply, add_apply, sub_apply, ContinuousLinearMap.id_apply,
    map_smul, map_add, S.F_sq]
  module

/-- Characterization `F_x = I ↔ P_x = I ∧ Q_x = 0` (`main.tex:119`). -/
theorem F_eq_id_iff (S : AlmostProductLikeStructure I M g) (x : M) :
    S.F x = ContinuousLinearMap.id ℝ (TangentSpace I x) ↔
      S.projPos x = ContinuousLinearMap.id ℝ (TangentSpace I x) ∧ S.projNeg x = 0 := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩ <;> ext v <;>
      simp [projPos, projNeg, h]; module
  · rintro ⟨hp, hq⟩; rw [← S.projPos_sub_projNeg x, hp, hq, sub_zero]

/-- Characterization `F_x = -I ↔ P_x = 0 ∧ Q_x = I` (`main.tex:119`). -/
theorem F_eq_neg_id_iff (S : AlmostProductLikeStructure I M g) (x : M) :
    S.F x = -ContinuousLinearMap.id ℝ (TangentSpace I x) ↔
      S.projPos x = 0 ∧ S.projNeg x = ContinuousLinearMap.id ℝ (TangentSpace I x) := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩ <;> ext v <;>
      simp [projPos, projNeg, h]; module
  · rintro ⟨hp, hq⟩; rw [← S.projPos_sub_projNeg x, hp, hq, zero_sub]

/-- Standing global non-triviality hypothesis `F ≠ ±I` (`main.tex:119`). -/
def IsNontrivial (S : AlmostProductLikeStructure I M g) : Prop :=
  (∃ x : M, S.F x ≠ ContinuousLinearMap.id ℝ (TangentSpace I x)) ∧
  (∃ x : M, S.F x ≠ -ContinuousLinearMap.id ℝ (TangentSpace I x))

/-- Definitional unfolding lemma for `AlmostProductLikeStructure.IsNontrivial`. -/
theorem isNontrivial_def (S : AlmostProductLikeStructure I M g) :
    S.IsNontrivial ↔
      (∃ x : M, S.F x ≠ ContinuousLinearMap.id ℝ (TangentSpace I x)) ∧
      (∃ x : M, S.F x ≠ -ContinuousLinearMap.id ℝ (TangentSpace I x)) := by
  rw [IsNontrivial]

/-- Characterization of `AlmostProductLikeStructure.IsNontrivial`. -/
@[simp]
theorem isNontrivial_iff (S : AlmostProductLikeStructure I M g) :
    S.IsNontrivial ↔
      (∃ x : M, S.F x ≠ ContinuousLinearMap.id ℝ (TangentSpace I x)) ∧
      (∃ x : M, S.F x ≠ -ContinuousLinearMap.id ℝ (TangentSpace I x)) :=
  S.isNontrivial_def

/-- Pointwise non-triviality `F_x ≠ ±I` at every point `x : M`. -/
def IsPointwiseNontrivial (S : AlmostProductLikeStructure I M g) : Prop :=
  ∀ x : M, S.F x ≠ ContinuousLinearMap.id ℝ (TangentSpace I x) ∧
    S.F x ≠ -ContinuousLinearMap.id ℝ (TangentSpace I x)

/-- Definitional unfolding lemma for `AlmostProductLikeStructure.IsPointwiseNontrivial`. -/
theorem isPointwiseNontrivial_def (S : AlmostProductLikeStructure I M g) :
    S.IsPointwiseNontrivial ↔
      ∀ x : M, S.F x ≠ ContinuousLinearMap.id ℝ (TangentSpace I x) ∧
        S.F x ≠ -ContinuousLinearMap.id ℝ (TangentSpace I x) := by
  rw [IsPointwiseNontrivial]

/-- Characterization of `AlmostProductLikeStructure.IsPointwiseNontrivial`. -/
@[simp]
theorem isPointwiseNontrivial_iff (S : AlmostProductLikeStructure I M g) :
    S.IsPointwiseNontrivial ↔
      ∀ x : M, S.F x ≠ ContinuousLinearMap.id ℝ (TangentSpace I x) ∧
        S.F x ≠ -ContinuousLinearMap.id ℝ (TangentSpace I x) :=
  S.isPointwiseNontrivial_def

/-- Canonical construction of an `AlmostProductLikeStructure` from an `AlmostProductStructure`
by taking `F*` to be the `g`-adjoint of `F`. -/
def ofAlmostProduct [FiniteDimensional ℝ E] [T2Space M]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (A : AlmostProductStructure I M) : AlmostProductLikeStructure I M g :=
  let FStar : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x := fun x ↦
    LinearMap.toContinuousLinearMap
      { toFun := fun v ↦ g.toNondegenerateMetric.sharp x ((g.inner x v).comp (A.F x))
        map_add' := fun v₁ v₂ ↦ by rw [← map_add]; congr 1; ext u; simp
        map_smul' := fun r v ↦ by rw [← map_smul]; congr 1; ext u; simp }
  have hadj : ∀ (x : M) (u v : TangentSpace I x), g.inner x (A.F x u) v = g.inner x u (FStar x v) :=
    fun x u v ↦ by
      have h := g.toNondegenerateMetric.apply_apply_sharp x ((g.inner x v).comp (A.F x)) u
      rw [ContMDiffRiemannianMetric.toNondegenerateMetric_apply] at h
      change g.inner x (A.F x u) v = g.inner x u
        (g.toNondegenerateMetric.sharp x ((g.inner x v).comp (A.F x)))
      rw [h]; simp [g.symm x]
  have hFStar : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) x (FStar x)) := by
    refine (TauCeti.Manifold.contMDiff_hom_iff (I := I) (F := E) (V := TangentSpace I)
      (G := E) (W := TangentSpace I) FStar).2 fun V hV ↦ ?_
    let Φ : ∀ x : M, TangentSpace I x →L[ℝ] ℝ := fun x ↦ (g.inner x (V x)).comp (A.F x)
    have hΦ : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
        (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
          (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x (Φ x)) := by
      refine (TauCeti.Manifold.contMDiff_hom_iff (I := I) (F := E) (V := TangentSpace I)
        (G := ℝ) (W := Bundle.Trivial M ℝ)
        (fun x ↦ (Φ x : TangentSpace I x →L[ℝ] Bundle.Trivial M ℝ x))).2 fun U hU ↦ ?_
      have hFU : CMDiff ∞ (T% fun x ↦ A.F x (U x)) :=
        fun x ↦ (A.contMDiff_F x).clm_bundle_apply (hU x)
      intro x; rw [contMDiffAt_totalSpace_iff]; refine ⟨contMDiffAt_id, ?_⟩
      have hpair : ContMDiffAt I 𝓘(ℝ) ∞ (fun y ↦ g.inner y (V y) (A.F y (U y))) x := by
        simpa using (contMDiffAt_totalSpace_iff.mp
          ((g.contMDiff x).clm_bundle_apply₂ (hV x) (hFU x))).2
      exact hpair.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ rfl)
    refine (g.toNondegenerateMetric.contMDiff_sharp le_rfl hΦ).congr fun x ↦ ?_
    rfl
  { F := A.F, FStar := FStar, contMDiff_F := A.contMDiff_F, contMDiff_FStar := hFStar,
    F_sq := A.F_sq, inner_F_eq := hadj }

end AlmostProductLikeStructure

/-- `Takano:lemma:1` (`main.tex:167–169`): `(M, g, F)` is an almost product-like Riemannian
manifold (with dual `F*`) if and only if `(M, g, F*)` is an almost product-like Riemannian
manifold (with dual `F`). -/
theorem lemma_1_almostProductLike_iff_dual
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (F FStar : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x) :
    IsAlmostProductLike g F FStar ↔ IsAlmostProductLike g FStar F := by
  suffices ∀ A B : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x,
      IsAlmostProductLike g A B → IsAlmostProductLike g B A from
    ⟨this F FStar, this FStar F⟩
  intro A B ⟨hA, hB, hAsq, hadj⟩
  let S : AlmostProductLikeStructure I M g :=
    { F := A, FStar := B, contMDiff_F := hA, contMDiff_FStar := hB,
      F_sq := hAsq, inner_F_eq := hadj }
  exact ⟨S.dual.contMDiff_F, S.dual.contMDiff_FStar, S.dual.F_sq, S.dual.inner_F_eq⟩

end AlmostProductLikeDefs

/-! ### 3. Locally Product-like Statistical Manifolds & Product Space Forms (§3) -/

section LocallyProductLike

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Locally product-like statistical manifold (`main.tex:202–204`): `(M, g, ∇)` is a statistical
manifold and `F` is parallel with respect to `∇` (`∇ F = 0`). -/
def IsLocallyProductLike {g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    (S : AlmostProductLikeStructure I M g)
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) : Prop :=
  g.toNondegenerateMetric.IsStatisticalConnection cov ∧
    ∀ x : M, cov.hom cov S.F x = 0

/-- Definitional unfolding lemma for `IsLocallyProductLike`. -/
theorem isLocallyProductLike_def
    {g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    (S : AlmostProductLikeStructure I M g)
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) :
    IsLocallyProductLike S cov ↔
      g.toNondegenerateMetric.IsStatisticalConnection cov ∧ ∀ x : M, cov.hom cov S.F x = 0 := by
  rw [IsLocallyProductLike]

/-- Characterization of `IsLocallyProductLike` via covariant derivatives of `F(Y)`. -/
@[simp]
theorem isLocallyProductLike_iff
    {g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    (S : AlmostProductLikeStructure I M g)
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) :
    IsLocallyProductLike S cov ↔
      g.toNondegenerateMetric.IsStatisticalConnection cov ∧
        ∀ (Y : Π x : M, TangentSpace I x) (x : M) (v : TangentSpace I x),
          MDiffAt (T% Y) x →
            cov (fun y ↦ S.F y (Y y)) x v = S.F x (cov Y x v) := by
  rw [isLocallyProductLike_def]
  refine and_congr Iff.rfl ⟨fun hpar Y x v hY ↦ ?_, fun hcov x ↦ ?_⟩
  · have h := congr($(hpar x) v (Y x))
    rw [cov.hom_apply cov (S.mdifferentiableAt_F x) hY v] at h
    exact sub_eq_zero.mp h
  · ext v u
    have h := hcov (extend E u) x v (mdifferentiableAt_extend I E u)
    rw [cov.hom_apply_eq_extend cov (S.mdifferentiableAt_F x) v u,
      h, sub_self]; rfl

/-- Parallelism pairing identity (`main.tex:207–209`):
`g((∇_X F) Y, Z) = g(Y, (∇*_X F*) Z)`. -/
theorem inner_hom_F_eq_dual
    {g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    (S : AlmostProductLikeStructure I M g)
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (x : M) (v u w : TangentSpace I x) :
    g.inner x (cov.hom cov S.F x v u) w =
      g.inner x u ((g.toNondegenerateMetric.conjugateConnection cov).hom
        (g.toNondegenerateMetric.conjugateConnection cov) S.FStar x v w) := by
  let U : Π y : M, TangentSpace I y := extend E u
  let W : Π y : M, TangentSpace I y := extend E w
  have hU : MDiffAt (T% U) x := mdifferentiableAt_extend I E u
  have hW : MDiffAt (T% W) x := mdifferentiableAt_extend I E w
  have hu : U x = u := extend_apply_self E u
  have hw : W x = w := extend_apply_self E w
  let covDual := g.toNondegenerateMetric.conjugateConnection cov
  have hconj := (g.toNondegenerateMetric.areConjugateConnections_iff cov covDual).mp
    (g.toNondegenerateMetric.areConjugateConnections_conjugateConnection cov)
  have h1 := hconj (S.mdifferentiableAt_F_apply hU) hW v
  have h2 := hconj hU (S.mdifferentiableAt_FStar_apply hW) v
  have hfun : (fun y ↦ g.toNondegenerateMetric y (S.F y (U y)) (W y)) =
      fun y ↦ g.toNondegenerateMetric y (U y) (S.FStar y (W y)) := by
    funext y
    simp only [ContMDiffRiemannianMetric.toNondegenerateMetric_apply]
    exact S.inner_F_eq y (U y) (W y)
  rw [hfun] at h1
  have heq := h1.symm.trans h2
  simp only [ContMDiffRiemannianMetric.toNondegenerateMetric_apply, hu, hw] at heq
  rw [cov.hom_apply_eq_extend cov (S.mdifferentiableAt_F x) v u,
    covDual.hom_apply_eq_extend covDual (S.mdifferentiableAt_FStar x) v w,
    show extend E u = U from rfl, show extend E w = W from rfl, map_sub,
    ContinuousLinearMap.map_sub, sub_apply]
  have hp1 : g.inner x (S.F x (cov U x v)) w =
      g.inner x (cov U x v) (S.FStar x w) := S.inner_F_eq x _ _
  have hp2 : g.inner x (S.F x u) (covDual W x v) =
      g.inner x u (S.FStar x (covDual W x v)) := S.inner_F_eq x _ _
  linarith

/-- `Takano:lemma:2` (`main.tex:211–213`): `(M, g, ∇, F)` is a locally product-like statistical
manifold if and only if `(M, g, ∇*, F*)` is a locally product-like statistical manifold. -/
theorem lemma_2_locallyProductLike_iff_dual
    {g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    (S : AlmostProductLikeStructure I M g)
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) :
    IsLocallyProductLike S cov ↔
      IsLocallyProductLike S.dual (g.toNondegenerateMetric.conjugateConnection cov) := by
  suffices ∀ {S' : AlmostProductLikeStructure I M g}
      {c : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)},
      IsLocallyProductLike S' c →
        IsLocallyProductLike S'.dual (g.toNondegenerateMetric.conjugateConnection c) by
    refine ⟨this, fun h ↦ ?_⟩
    simpa only [S.dual_dual, g.toNondegenerateMetric.conjugateConnection_conjugateConnection]
      using this h
  intro S' c hlc
  rw [isLocallyProductLike_def] at hlc ⊢
  obtain ⟨hstat, hpar⟩ := hlc
  refine ⟨(g.toNondegenerateMetric.isStatisticalConnection_conjugateConnection_iff c).mpr hstat,
    fun x ↦ ?_⟩
  ext v w
  refine (g.toNondegenerateMetric.nondegenerate x).2 _ fun u ↦ ?_
  change (g.toNondegenerateMetric x) u
    ((g.toNondegenerateMetric.conjugateConnection c).hom
      (g.toNondegenerateMetric.conjugateConnection c) S'.dual.F x v w) = 0
  rw [ContMDiffRiemannianMetric.toNondegenerateMetric_apply, S'.dual_F,
    ← inner_hom_F_eq_dual S' c x v u w, hpar x, zero_apply, zero_apply, map_zero, zero_apply]

/-- Product-space-form curvature condition `(o)` (`main.tex:613–615`):
`R(X, Y) Z = c [g(Y, Z) X - g(X, Z) Y + g(Y, F Z) F X - g(X, F Z) F Y +`
`(g(F X, Y) - g(X, F Y)) F Z]`. -/
def SatisfiesProductSpaceForm [T2Space M]
    {g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    (S : AlmostProductLikeStructure I M g)
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞] (c : ℝ) : Prop :=
  ∀ (x : M) (u v w : TangentSpace I x),
    cov.curvatureTensor x u v w =
      c • (g.inner x v w • u - g.inner x u w • v +
        g.inner x v (S.F x w) • S.F x u - g.inner x u (S.F x w) • S.F x v +
        (g.inner x (S.F x u) v - g.inner x u (S.F x v)) • S.F x w)

/-- Definitional unfolding lemma for `SatisfiesProductSpaceForm`. -/
theorem satisfiesProductSpaceForm_def [T2Space M]
    {g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    (S : AlmostProductLikeStructure I M g)
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞] (c : ℝ) :
    SatisfiesProductSpaceForm S cov c ↔
      ∀ (x : M) (u v w : TangentSpace I x),
        cov.curvatureTensor x u v w =
          c • (g.inner x v w • u - g.inner x u w • v +
            g.inner x v (S.F x w) • S.F x u - g.inner x u (S.F x w) • S.F x v +
            (g.inner x (S.F x u) v - g.inner x u (S.F x v)) • S.F x w) := by
  rw [SatisfiesProductSpaceForm]

/-- Characterization of `SatisfiesProductSpaceForm`. -/
@[simp]
theorem satisfiesProductSpaceForm_iff [T2Space M]
    {g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    (S : AlmostProductLikeStructure I M g)
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞] (c : ℝ) :
    SatisfiesProductSpaceForm S cov c ↔
      ∀ (x : M) (u v w : TangentSpace I x),
        cov.curvatureTensor x u v w =
          c • (g.inner x v w • u - g.inner x u w • v +
            g.inner x v (S.F x w) • S.F x u - g.inner x u (S.F x w) • S.F x v +
            (g.inner x (S.F x u) v - g.inner x u (S.F x v)) • S.F x w) :=
  satisfiesProductSpaceForm_def S cov c

end LocallyProductLike

/-! ### 4. Almost Para Contact-like and Para Contact-like Metric Structures (§6) -/

/-- Smooth almost para contact-like structure `(φ, φ*, ξ, ξ*, η, η*)` (`Defn:para1`,
`main.tex:1041–1052`). -/
structure AlmostParaContactLikeStructure
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] where
  /-- Primal `(1, 1)`-tensor field `φ`. -/
  φ : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x
  /-- Dual `(1, 1)`-tensor field `φ*`. -/
  φStar : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x
  /-- Primal characteristic vector field `ξ`. -/
  ξ : Π x : M, TangentSpace I x
  /-- Dual characteristic vector field `ξ*`. -/
  ξStar : Π x : M, TangentSpace I x
  /-- Primal `1`-form `η`. -/
  η : ∀ x : M, TangentSpace I x →L[ℝ] ℝ
  /-- Dual `1`-form `η*`. -/
  ηStar : ∀ x : M, TangentSpace I x →L[ℝ] ℝ
  /-- Smoothness of `φ`. -/
  contMDiff_φ : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
    (fun x ↦ TotalSpace.mk' (E →L[ℝ] E) (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y)
      x (φ x))
  /-- Smoothness of `φ*`. -/
  contMDiff_φStar : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
    (fun x ↦ TotalSpace.mk' (E →L[ℝ] E) (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y)
      x (φStar x))
  /-- Smoothness of `ξ`. -/
  contMDiff_ξ : CMDiff ∞ (T% ξ)
  /-- Smoothness of `ξ*`. -/
  contMDiff_ξStar : CMDiff ∞ (T% ξStar)
  /-- Smoothness of `η`. -/
  contMDiff_η : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
    (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x (η x))
  /-- Smoothness of `η*`. -/
  contMDiff_ηStar : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
    (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x (ηStar x))
  /-- `φ^2 = I - η* ⊗ ξ`. -/
  φ_sq : ∀ (x : M) (v : TangentSpace I x), φ x (φ x v) = v - ηStar x v • ξ x
  /-- `φ ξ = 0`. -/
  φ_ξ : ∀ x : M, φ x (ξ x) = 0
  /-- `η ξ* = 1`. -/
  η_ξStar : ∀ x : M, η x (ξStar x) = 1
  /-- `η ∘ φ* = 0`. -/
  η_φStar : ∀ (x : M) (v : TangentSpace I x), η x (φStar x v) = 0
  /-- `(φ*)^2 = I - η ⊗ ξ*`. -/
  φStar_sq : ∀ (x : M) (v : TangentSpace I x), φStar x (φStar x v) = v - η x v • ξStar x
  /-- `φ* ξ* = 0`. -/
  φStar_ξStar : ∀ x : M, φStar x (ξStar x) = 0
  /-- `η* ξ = 1`. -/
  ηStar_ξ : ∀ x : M, ηStar x (ξ x) = 1
  /-- `η* ∘ φ = 0`. -/
  ηStar_φ : ∀ (x : M) (v : TangentSpace I x), ηStar x (φ x v) = 0

section ParaContactLike

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

namespace AlmostParaContactLikeStructure

/-- Extensionality for `AlmostParaContactLikeStructure`. -/
@[ext]
theorem ext {S₁ S₂ : AlmostParaContactLikeStructure I M}
    (hφ : ∀ x, S₁.φ x = S₂.φ x) (hφStar : ∀ x, S₁.φStar x = S₂.φStar x)
    (hξ : ∀ x, S₁.ξ x = S₂.ξ x) (hξStar : ∀ x, S₁.ξStar x = S₂.ξStar x)
    (hη : ∀ x, S₁.η x = S₂.η x) (hηStar : ∀ x, S₁.ηStar x = S₂.ηStar x) :
    S₁ = S₂ := by
  cases S₁; cases S₂; simp only [mk.injEq]
  exact ⟨funext hφ, funext hφStar, funext hξ, funext hξStar, funext hη, funext hηStar⟩

/-- Swapping starred and unstarred data produces the dual almost para contact-like structure. -/
def dual (S : AlmostParaContactLikeStructure I M) : AlmostParaContactLikeStructure I M where
  φ := S.φStar
  φStar := S.φ
  ξ := S.ξStar
  ξStar := S.ξ
  η := S.ηStar
  ηStar := S.η
  contMDiff_φ := S.contMDiff_φStar
  contMDiff_φStar := S.contMDiff_φ
  contMDiff_ξ := S.contMDiff_ξStar
  contMDiff_ξStar := S.contMDiff_ξ
  contMDiff_η := S.contMDiff_ηStar
  contMDiff_ηStar := S.contMDiff_η
  φ_sq := S.φStar_sq
  φ_ξ := S.φStar_ξStar
  η_ξStar := S.ηStar_ξ
  η_φStar := S.ηStar_φ
  φStar_sq := S.φ_sq
  φStar_ξStar := S.φ_ξ
  ηStar_ξ := S.η_ξStar
  ηStar_φ := S.η_φStar

/-- Para contact-like metric condition (`Defn:para2`, `main.tex:1054–1060`):
`g(φ X, φ* Y) = g(X, Y) - η*(X) η(Y)`. -/
def IsMetric (S : AlmostParaContactLikeStructure I M)
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) : Prop :=
  ∀ (x : M) (u v : TangentSpace I x),
    g.inner x (S.φ x u) (S.φStar x v) = g.inner x u v - S.ηStar x u * S.η x v

/-- Characterization of `AlmostParaContactLikeStructure.IsMetric`. -/
@[simp]
theorem isMetric_iff (S : AlmostParaContactLikeStructure I M)
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) :
    S.IsMetric g ↔ ∀ (x : M) (u v : TangentSpace I x),
      g.inner x (S.φ x u) (S.φStar x v) = g.inner x u v - S.ηStar x u * S.η x v := by
  rw [IsMetric]

/-- From `g(φ u, φ* v) = g(u, v) - η*(u) η(v)`, evaluating at `v = ξ*` yields `η*(u) = g(u, ξ*)`. -/
theorem IsMetric.ηStar_eq_inner_ξStar {S : AlmostParaContactLikeStructure I M}
    {g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    (hm : S.IsMetric g) (x : M) (u : TangentSpace I x) :
    S.ηStar x u = g.inner x u (S.ξStar x) := by
  have h := hm x u (S.ξStar x)
  rw [S.φStar_ξStar, map_zero, S.η_ξStar, mul_one] at h
  linarith

/-- Evaluating `IsMetric` at `u = ξ` yields `η(v) = g(ξ, v) = g(v, ξ)`. -/
theorem IsMetric.η_eq_inner_ξ {S : AlmostParaContactLikeStructure I M}
    {g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    (hm : S.IsMetric g) (x : M) (v : TangentSpace I x) :
    S.η x v = g.inner x v (S.ξ x) := by
  have h := hm x (S.ξ x) v
  rw [S.φ_ξ, map_zero, zero_apply, S.ηStar_ξ, one_mul, g.symm x] at h
  linarith

/-- Adjointness `g(φ u, v) = g(u, φ* v)` follows from `IsMetric`. -/
theorem IsMetric.inner_φ_left {S : AlmostParaContactLikeStructure I M}
    {g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    (hm : S.IsMetric g) (x : M) (u v : TangentSpace I x) :
    g.inner x (S.φ x u) v = g.inner x u (S.φStar x v) := by
  have h := hm x u (S.φStar x v)
  rw [S.φStar_sq, S.η_φStar, mul_zero, sub_zero, map_sub, map_smul, smul_eq_mul,
    ← hm.ηStar_eq_inner_ξStar x (S.φ x u), S.ηStar_φ, mul_zero, sub_zero] at h
  exact h

/-- `IsMetric` is preserved under duality `(φ, ξ, η) ↔ (φ*, ξ*, η*)`. -/
theorem isMetric_dual_iff (S : AlmostParaContactLikeStructure I M)
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) :
    S.dual.IsMetric g ↔ S.IsMetric g := by
  rw [isMetric_iff, isMetric_iff]
  constructor <;> intro hm x u v
  · have h := hm x v u
    simp only [dual] at h
    rw [g.symm x (S.φStar x v) (S.φ x u), g.symm x v u, mul_comm] at h
    exact h
  · have h := hm x v u
    simp only [dual]
    rw [g.symm x (S.φ x v) (S.φStar x u), g.symm x v u, mul_comm] at h
    exact h

end AlmostParaContactLikeStructure

end ParaContactLike

end Papers.arxiv_2212_02862

end
