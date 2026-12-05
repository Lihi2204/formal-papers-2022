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
public import TauCeti.Geometry.Manifold.DifferentialForm.DegreeOne

import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Musical
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Generalized Conjugate Connections and Dual-Projective Equivalence

This module formalizes Section 4 of *Conjugate Connections and their Applications on Pure Metallic
Metric Geometries* by Olgun Durmaz and Aydin Gezer (`arXiv:2206.00957`).

Given a smooth symmetric nondegenerate metric $g$ and a smooth $1$-form $\tau$, two connections
$\nabla$ and $\nabla^{*\prime}$ are generalized conjugate with respect to $(g, \tau)$ when
$X g(Y, Z) = g(\nabla_X Y, Z) + g(Y, \nabla^{*\prime}_X Z) - \tau(X)\,g(Y, Z)$.
We construct the canonical generalized conjugate connection $\nabla^{*\prime}$ explicitly, prove its
exact involutivity $(\nabla^{*\prime})^{*\prime} = \nabla$, show preservation of parallelness of a
$g$-self-adjoint metallic structure $J$, compare generalized conjugates with respect to $g$ and
the twin metric $G$, relate generalized conjugation to the $J$-conjugate connection $\nabla^J$, and
prove that dual-projective equivalence $\nabla'_X Y = \nabla_X Y - g(X, Y)\,\tau^\sharp$ preserves
Codazzi coupling with $J$ and $J^{-1}$ for both $\nabla$ and $\nabla^J$.

## Main declarations

- `AreGenConjugateConnections`: generalized conjugacy of two connections with respect to
  $(g, \tau)$, with symmetry `areGenConjugateConnections_comm`.
- `genConjugateConnection`: the constructive generalized conjugate connection, with exact
  involutivity `genConjugateConnection_genConjugateConnection`, reduction to `g.conjugateConnection`
  at $\tau = 0$ (`genConjugateConnection_zero`), and smoothness
  `instContMDiffCovariantDerivativeGenConjugate`.
- `AreGenConjugateConnections.isParallelEndo_iff`, `isParallelEndo_genConjugateConnection_iff`:
  $\nabla$ is a $J$-connection if and only if $\nabla^{*\prime}$ is a $J$-connection.
- `AreGenConjugateConnections.apply_hom_add_apply_sub_eq_zero`,
  `AreGenConjugateConnections.apply_eq_twin`,
  `genConjugateConnection_twinMetric_eq_of_isParallelEndo`: coincidence of generalized conjugates
  for $g$ and $G$ when $\nabla J = 0$.
- `AreGenConjugateConnections.twinMetric_jConjugateConnection`,
  `genConjugateConnection_twinMetric_jConjugateConnection_apply`: if $(\nabla, \nabla^{*\prime})$
  are generalized $(g, \tau)$-conjugate, then $(\nabla^J, \nabla^{*\prime})$ are generalized
  $(G, \tau)$-conjugate.
- `dualProjEquivConnection`, `AreDualProjEquivalent`: dual-projective equivalence of connections
  with respect to $(g, \tau)$.
- `IsCodazziEndo.inv`, `IsCodazziEndo.of_areDualProjEquivalent`,
  `isCodazziEndo_of_areDualProjEquivalent`, `isCodazziEndo_dualProjEquivConnection`: preservation of
  Codazzi coupling for $(\nabla', J)$, $(\nabla', J^{-1})$, $((\nabla^J)', J)$, and
  $((\nabla^J)', J^{-1})$.

## Source correspondence

All declarations live in `Papers.arxiv_2206_00957` and correspond to Section 4 of
`main.tex` (lines 890–1039):

- Lines 896–909 (Definition 5): `AreGenConjugateConnections`, `areGenConjugateConnections_comm`,
  `genConjugateConnection`, `areGenConjugateConnections_genConjugateConnection`,
  `AreGenConjugateConnections.apply_eq_genConjugateConnection`,
  `genConjugateConnection_genConjugateConnection`.
- Lines 911–942 (Proposition 17): `AreGenConjugateConnections.isParallelEndo_iff`,
  `isParallelEndo_genConjugateConnection_iff`.
- Lines 944–978 (Proposition 18): `AreGenConjugateConnections.apply_hom_add_apply_sub_eq_zero`,
  `AreGenConjugateConnections.apply_eq_twin`,
  `AreGenConjugateConnections.difference_eq_zero_twin`,
  `genConjugateConnection_twinMetric_eq_of_isParallelEndo`.
- Lines 980–997 (Proposition 19): `AreGenConjugateConnections.twinMetric_jConjugateConnection`,
  `genConjugateConnection_twinMetric_jConjugateConnection_apply`,
  `difference_genConjugateConnection_twinMetric_jConjugateConnection_eq_zero`.
- Lines 999–1011 (Definition 6): `dualProjEquivConnection`, `AreDualProjEquivalent`.
- Lines 1015–1039 (Proposition 20): `IsCodazziEndo.inv`, `IsCodazziEndo.of_areDualProjEquivalent`,
  `isCodazziEndo_of_areDualProjEquivalent`, `isCodazziEndo_dualProjEquivConnection`.
-/

public section

open Bundle FiberBundle VectorField TauCeti.Manifold
open scoped ContDiff Manifold

noncomputable section

namespace Papers.arxiv_2206_00957

section GeneralizedConjugateBasic

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Two connections `cov` and `covDual` on `TM` are generalized conjugate connections with
respect to `g` and a smooth `1`-form `τ` when
`v (g(Y, Z)) = g(cov_v Y, Z) + g(Y, covDual_v Z) - τ(v) * g(Y, Z)` for all `x : M`,
`v : TangentSpace I x`, and vector fields `Y, Z` differentiable at `x`. -/
def AreGenConjugateConnections (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov covDual : CovariantDerivative I E (TangentSpace I : M → Type _))
    (τ : TauCeti.SmoothForm I M ℝ 1) : Prop :=
  ∀ ⦃x : M⦄ ⦃Y Z : Π y : M, TangentSpace I y⦄, MDiffAt (T% Y) x → MDiffAt (T% Z) x →
    ∀ v : TangentSpace I x,
      mvfderiv I (fun y ↦ g y (Y y) (Z y)) x v =
        g x (cov Y x v) (Z x) + g x (Y x) (covDual Z x v) - τ.1 x ![v] * g x (Y x) (Z x)

/-- Definitional unfolding lemma for `AreGenConjugateConnections`. -/
theorem areGenConjugateConnections_def (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov covDual : CovariantDerivative I E (TangentSpace I : M → Type _))
    (τ : TauCeti.SmoothForm I M ℝ 1) :
    AreGenConjugateConnections g cov covDual τ ↔
      ∀ ⦃x : M⦄ ⦃Y Z : Π y : M, TangentSpace I y⦄, MDiffAt (T% Y) x → MDiffAt (T% Z) x →
        ∀ v : TangentSpace I x,
          mvfderiv I (fun y ↦ g y (Y y) (Z y)) x v =
            g x (cov Y x v) (Z x) + g x (Y x) (covDual Z x v) - τ.1 x ![v] * g x (Y x) (Z x) :=
  Iff.rfl

/-- Characterization of `AreGenConjugateConnections` via the generalized Leibniz pairing rule along
differentiable vector fields. -/
@[simp, grind =]
theorem areGenConjugateConnections_iff (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov covDual : CovariantDerivative I E (TangentSpace I : M → Type _))
    (τ : TauCeti.SmoothForm I M ℝ 1) :
    AreGenConjugateConnections g cov covDual τ ↔
      ∀ ⦃x : M⦄ ⦃Y Z : Π y : M, TangentSpace I y⦄, MDiffAt (T% Y) x → MDiffAt (T% Z) x →
        ∀ v : TangentSpace I x,
          mvfderiv I (fun y ↦ g y (Y y) (Z y)) x v =
            g x (cov Y x v) (Z x) + g x (Y x) (covDual Z x v) - τ.1 x ![v] * g x (Y x) (Z x) :=
  Iff.rfl

/-- Generalized conjugacy with respect to `(g, τ)` tested along differentiable vector fields
`X`. -/
theorem areGenConjugateConnections_iff_vectorField
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov covDual : CovariantDerivative I E (TangentSpace I : M → Type _))
    (τ : TauCeti.SmoothForm I M ℝ 1) :
    AreGenConjugateConnections g cov covDual τ ↔
      ∀ ⦃x : M⦄ ⦃X Y Z : Π y : M, TangentSpace I y⦄,
        MDiffAt (T% X) x → MDiffAt (T% Y) x → MDiffAt (T% Z) x →
        mvfderiv I (fun y ↦ g y (Y y) (Z y)) x (X x) =
          g x (cov Y x (X x)) (Z x) + g x (Y x) (covDual Z x (X x)) -
            τ.1 x ![X x] * g x (Y x) (Z x) := by
  refine ⟨fun h _ X _ _ _ hY hZ ↦ h hY hZ (X _), fun h x Y Z hY hZ v ↦ ?_⟩
  simpa only [extend_apply_self] using h (mdifferentiableAt_extend I E v) hY hZ

/-- Generalized conjugacy with respect to `(g, τ)` is symmetric in the two connections. -/
theorem areGenConjugateConnections_comm (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov covDual : CovariantDerivative I E (TangentSpace I : M → Type _))
    (τ : TauCeti.SmoothForm I M ℝ 1) :
    AreGenConjugateConnections g cov covDual τ ↔ AreGenConjugateConnections g covDual cov τ := by
  suffices ∀ {c₁ c₂}, AreGenConjugateConnections g c₁ c₂ τ →
      AreGenConjugateConnections g c₂ c₁ τ from ⟨this, this⟩
  intro c₁ c₂ h x Y Z hY hZ v
  have hswap : (fun y ↦ g y (Y y) (Z y)) = fun y ↦ g y (Z y) (Y y) :=
    funext fun y ↦ g.apply_comm y (Y y) (Z y)
  rw [hswap, h hZ hY v, g.apply_comm x (c₁ Z x v) (Y x), g.apply_comm x (Z x) (c₂ Y x v),
    g.apply_comm x (Z x) (Y x)]
  ring

/-- Symmetry of `AreGenConjugateConnections` in dot-notation form. -/
theorem AreGenConjugateConnections.symm
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov covDual : CovariantDerivative I E (TangentSpace I : M → Type _)}
    {τ : TauCeti.SmoothForm I M ℝ 1}
    (h : AreGenConjugateConnections g cov covDual τ) :
    AreGenConjugateConnections g covDual cov τ :=
  (areGenConjugateConnections_comm g cov covDual τ).mp h

/-- Generalized conjugacy with respect to `(g, 0)` coincides with ordinary `g`-conjugacy. -/
theorem areGenConjugateConnections_zero_iff
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov covDual : CovariantDerivative I E (TangentSpace I : M → Type _)) :
    AreGenConjugateConnections g cov covDual 0 ↔ g.AreConjugateConnections cov covDual := by
  simp [AreGenConjugateConnections]

end GeneralizedConjugateBasic

section GeneralizedConjugateConstructive

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private def genConjugateDiffOneForm (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (τ : TauCeti.SmoothForm I M ℝ 1) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x :=
  g.conjugateDiffOneForm cov x +
    (LinearMap.toContinuousBilinearMap <| LinearMap.mk₂ ℝ
      (fun z v ↦ TauCeti.SmoothForm.degreeOneEquiv τ x v • z)
      (fun _ _ _ ↦ smul_add _ _ _)
      (fun _ _ _ ↦ smul_comm _ _ _)
      (fun _ _ _ ↦ by rw [map_add, add_smul])
      (fun _ _ _ ↦ by rw [map_smul, smul_eq_mul, mul_smul]))

/-- The constructive generalized conjugate connection `∇*'` of `cov` with respect to `g` and a
smooth `1`-form `τ`, defined by `∇*'_v Z = ∇_v Z + A^{g,∇}_v(Z) + τ(v) Z`. -/
def genConjugateConnection (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (τ : TauCeti.SmoothForm I M ℝ 1) :
    CovariantDerivative I E (TangentSpace I : M → Type _) :=
  cov.addOneForm (genConjugateDiffOneForm g cov τ)

/-- Pointwise evaluation of `genConjugateConnection g cov τ` on a vector field `Z` at `x` along
`v`. -/
@[simp]
theorem genConjugateConnection_apply (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (τ : TauCeti.SmoothForm I M ℝ 1) (Z : Π x : M, TangentSpace I x) (x : M)
    (v : TangentSpace I x) :
    genConjugateConnection g cov τ Z x v =
      cov Z x v + g.conjugateDiffOneForm cov x (Z x) v + τ.1 x ![v] • Z x := by
  rw [genConjugateConnection, CovariantDerivative.addOneForm_apply]
  simp only [add_apply, genConjugateDiffOneForm, LinearMap.toContinuousBilinearMap_apply,
    LinearMap.mk₂_apply, TauCeti.SmoothForm.degreeOneEquiv_apply_apply_vec]
  abel

/-- Every connection `cov` and `genConjugateConnection g cov τ` are generalized conjugate
connections with respect to `(g, τ)`. -/
theorem areGenConjugateConnections_genConjugateConnection
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (τ : TauCeti.SmoothForm I M ℝ 1) :
    AreGenConjugateConnections g cov (genConjugateConnection g cov τ) τ := by
  intro x Y Z hY hZ v
  rw [genConjugateConnection_apply, map_add, map_add, map_smul, smul_eq_mul,
    g.apply_conjugateDiffOneForm,
    cov.derivBilinearTensor_apply (fun _ _ ↦ g.mdifferentiableAt_apply) hY hZ]
  ring

/-- Uniqueness of the generalized conjugate connection on vector fields differentiable at `x`. -/
theorem AreGenConjugateConnections.apply_eq_genConjugateConnection
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov covDual : CovariantDerivative I E (TangentSpace I : M → Type _)}
    {τ : TauCeti.SmoothForm I M ℝ 1} (h : AreGenConjugateConnections g cov covDual τ)
    {x : M} {Z : Π y : M, TangentSpace I y} (hZ : MDiffAt (T% Z) x) (v : TangentSpace I x) :
    covDual Z x v = genConjugateConnection g cov τ Z x v := by
  refine g.injective_apply_mdifferentiableAt_vectorField x ?_
  ext Y hY
  dsimp only
  have h1 := h hY hZ v
  have h2 := areGenConjugateConnections_genConjugateConnection g cov τ hY hZ v
  rw [g.apply_comm x (covDual Z x v) (Y x),
    g.apply_comm x (genConjugateConnection g cov τ Z x v) (Y x)]
  linarith

/-- Any generalized `(g, τ)`-conjugate connection of `cov` has zero `CovariantDerivative.difference`
from `genConjugateConnection g cov τ`. -/
theorem AreGenConjugateConnections.difference_eq_zero
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov covDual : CovariantDerivative I E (TangentSpace I : M → Type _)}
    {τ : TauCeti.SmoothForm I M ℝ 1} (h : AreGenConjugateConnections g cov covDual τ) :
    covDual.difference (genConjugateConnection g cov τ) = 0 :=
  CovariantDerivative.difference_eq_zero_of_forall fun _ _ hZ ↦
    ContinuousLinearMap.ext (h.apply_eq_genConjugateConnection hZ)

/-- Covariant derivative of `g` along `genConjugateConnection g cov τ`. -/
theorem derivBilinearTensor_genConjugateConnection
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (τ : TauCeti.SmoothForm I M ℝ 1) (x : M) (y z v : TangentSpace I x) :
    (genConjugateConnection g cov τ).derivBilinearTensor g x y z v =
      -cov.derivBilinearTensor g x y z v - 2 * τ.1 x ![v] * g x y z := by
  have hb : ∀ ⦃σ ρ : Π w : M, TangentSpace I w⦄, MDiffAt (T% σ) x → MDiffAt (T% ρ) x →
      MDiffAt (fun w ↦ g w (σ w) (ρ w)) x := fun _ _ ↦ g.mdifferentiableAt_apply
  have hcomm := congr($(cov.derivBilinearTensor_apply_comm g.apply_comm y z) v)
  have hb_eq := cov.derivBilinearTensor_apply_eq_extend hb y z v
  rw [(genConjugateConnection g cov τ).derivBilinearTensor_apply_eq_extend hb]
  simp only [genConjugateConnection_apply, extend_apply_self, map_add, map_smul, add_apply,
    smul_apply, smul_eq_mul, g.apply_conjugateDiffOneForm, g.apply_conjugateDiffOneForm_left]
  rw [← hcomm, hb_eq]
  ring

/-- Conjugate difference `1`-form of `genConjugateConnection g cov τ`. -/
theorem conjugateDiffOneForm_genConjugateConnection
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (τ : TauCeti.SmoothForm I M ℝ 1) (x : M) (z v : TangentSpace I x) :
    g.conjugateDiffOneForm (genConjugateConnection g cov τ) x z v =
      -g.conjugateDiffOneForm cov x z v - (2 * τ.1 x ![v]) • z := by
  rw [← sub_eq_zero]
  refine (g.nondegenerate x).2 _ fun y ↦ ?_
  change g x y (g.conjugateDiffOneForm (genConjugateConnection g cov τ) x z v -
    (-g.conjugateDiffOneForm cov x z v - (2 * τ.1 x ![v]) • z)) = 0
  simp only [map_sub, map_neg, map_smul, smul_eq_mul, g.apply_conjugateDiffOneForm,
    derivBilinearTensor_genConjugateConnection]
  ring

/-- **Exact involutivity** of the generalized conjugate connection: `(∇*')*' = ∇`. -/
@[simp]
theorem genConjugateConnection_genConjugateConnection
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (τ : TauCeti.SmoothForm I M ℝ 1) :
    genConjugateConnection g (genConjugateConnection g cov τ) τ = cov := by
  ext Z x v
  rw [genConjugateConnection_apply, genConjugateConnection_apply,
    conjugateDiffOneForm_genConjugateConnection]
  module

/-- When `τ = 0`, `genConjugateConnection g cov 0` reduces to `g.conjugateConnection cov`. -/
@[simp]
theorem genConjugateConnection_zero
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) :
    genConjugateConnection g cov 0 = g.conjugateConnection cov := by
  ext Z x v
  simp

/-- On a Hausdorff smooth manifold, the generalized conjugate connection of a smooth connection
with respect to `(g, τ)` is smooth. -/
instance instContMDiffCovariantDerivativeGenConjugate [T2Space M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (τ : TauCeti.SmoothForm I M ℝ 1) :
    (genConjugateConnection g cov τ).ContMDiffCovariantDerivative ∞ where
  contMDiff.contMDiff {Z} hZ := by
    let _ : NormedAddCommGroup (E →L[ℝ] E) := ContinuousLinearMap.toNormedAddCommGroup
    let _ : NormedSpace ℝ (E →L[ℝ] E) := ContinuousLinearMap.toNormedSpace
    rw [contMDiffOn_univ] at hZ ⊢
    have hZ' : CMDiff ∞ (T% Z) := by simpa using hZ
    refine (TauCeti.Manifold.contMDiff_hom_iff (I := I) (F := E) (V := TangentSpace I)
      (G := E) (W := TangentSpace I) (fun y : M ↦ genConjugateConnection g cov τ Z y)).2
      fun X hX ↦ ?_
    have hconj : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
        (fun y ↦ TotalSpace.mk' E y (g.conjugateConnection cov Z y (X y))) :=
      (g.conjugateConnection cov).contMDiff_apply hX hZ'
    have hτX_tot : ContMDiff I (I.prod 𝓘(ℝ, ℝ)) ∞
        (fun y ↦ TotalSpace.mk' ℝ y (τ.1 y ![X y])) := by
      have hsec := (TauCeti.SmoothForm.degreeOneEquiv τ).contMDiff.clm_bundle_apply hX
      refine hsec.congr fun y ↦ ?_
      simp [TauCeti.SmoothForm.degreeOneEquiv_apply_apply_vec]
    have hτX : ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ τ.1 y ![X y]) := fun y ↦
      (contMDiffAt_totalSpace_iff.mp (hτX_tot y)).2
    have hsmul : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
        (fun y ↦ TotalSpace.mk' E y (τ.1 y ![X y] • Z y)) :=
      hτX.smul_section hZ'
    exact (hconj.add_section hsmul).congr fun y ↦ congrArg (TotalSpace.mk' E y) (by
      simp [genConjugateConnection_apply, g.conjugateConnection_apply])

end GeneralizedConjugateConstructive

section GeneralizedConjugateResults

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- If `cov` and `covDual` are generalized `(g, τ)`-conjugate connections and `J` is
`g`-self-adjoint, then `cov` is a `J`-connection iff `covDual` is a `J`-connection. -/
theorem AreGenConjugateConnections.isParallelEndo_iff
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov covDual : CovariantDerivative I E (TangentSpace I : M → Type _)}
    {τ : TauCeti.SmoothForm I M ℝ 1} {J : MetallicStructure I M}
    (hJ : IsSelfAdjointEndo g J.toContMDiffSection)
    (hconj : AreGenConjugateConnections g cov covDual τ) :
    IsParallelEndo cov J.toContMDiffSection ↔ IsParallelEndo covDual J.toContMDiffSection := by
  suffices ∀ {c₁ c₂ : CovariantDerivative I E (TangentSpace I : M → Type _)},
      AreGenConjugateConnections g c₁ c₂ τ →
      IsParallelEndo c₁ J.toContMDiffSection → IsParallelEndo c₂ J.toContMDiffSection from
    ⟨this hconj, this hconj.symm⟩
  intro c₁ c₂ hc hpar
  rw [isParallelEndo_iff_forall]
  intro x Z hZ v
  refine g.injective_apply_mdifferentiableAt_vectorField x ?_
  ext Y hY
  dsimp only
  have hJY : MDiffAt (T% fun y ↦ J y (Y y)) x := J.mdifferentiableAt_apply hY
  have hJZ : MDiffAt (T% fun y ↦ J y (Z y)) x := J.mdifferentiableAt_apply hZ
  have h1 := hc hY hJZ v
  have h2 := hc hJY hZ v
  have hpair : (fun y ↦ g y (Y y) (J y (Z y))) = fun y ↦ g y (J y (Y y)) (Z y) :=
    funext fun y ↦ (hJ.apply_eq y (Y y) (Z y)).symm
  have hparJY := hpar.apply_eq hY v
  simp only [MetallicStructure.toContMDiffSection_apply] at hparJY
  rw [hpair, h2, hparJY, hJ.apply_eq x (c₁ Y x v) (Z x),
    hJ.apply_eq x (Y x) (c₂ Z x v), hJ.apply_eq x (Y x) (Z x)] at h1
  rw [g.apply_comm x (c₂ (fun y ↦ J y (Z y)) x v) (Y x),
    g.apply_comm x (J x (c₂ Z x v)) (Y x)]
  linarith

/-- A connection `cov` is a `J`-connection iff `genConjugateConnection g cov τ` is a
`J`-connection. -/
theorem isParallelEndo_genConjugateConnection_iff
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (τ : TauCeti.SmoothForm I M ℝ 1) {J : MetallicStructure I M}
    (hJ : IsSelfAdjointEndo g J.toContMDiffSection) :
    IsParallelEndo cov J.toContMDiffSection ↔
      IsParallelEndo (genConjugateConnection g cov τ) J.toContMDiffSection :=
  (areGenConjugateConnections_genConjugateConnection g cov τ).isParallelEndo_iff hJ

/-- Discrepancy identity comparing generalized `(g, τ)`-conjugates and `(G, τ)`-conjugates of a
connection `cov`:
`g((∇_v J) Y, Z) + g(J Y, ∇*'_v Z - ∇†'_v Z) = 0`. -/
theorem AreGenConjugateConnections.apply_hom_add_apply_sub_eq_zero
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov covStar covDag : CovariantDerivative I E (TangentSpace I : M → Type _)}
    {τ : TauCeti.SmoothForm I M ℝ 1} {J : MetallicStructure I M}
    (hJ : IsSelfAdjointEndo g J.toContMDiffSection)
    (hg : AreGenConjugateConnections g cov covStar τ)
    (hG : AreGenConjugateConnections (twinMetric g J hJ) cov covDag τ)
    {x : M} {Y Z : Π y : M, TangentSpace I y}
    (hY : MDiffAt (T% Y) x) (hZ : MDiffAt (T% Z) x) (v : TangentSpace I x) :
    g x (cov.hom cov J.toContMDiffSection x v (Y x)) (Z x) +
      g x (J x (Y x)) (covStar Z x v - covDag Z x v) = 0 := by
  have hJY : MDiffAt (T% fun y ↦ J y (Y y)) x := J.mdifferentiableAt_apply hY
  have h1 := hg hJY hZ v
  have h2 := hG hY hZ v
  have hhom : cov.hom cov J.toContMDiffSection x v (Y x) =
      cov (fun y ↦ J y (Y y)) x v - J x (cov Y x v) :=
    cov.hom_apply cov (J.mdifferentiableAt x) hY v
  simp only [twinMetric_apply] at h2
  rw [hhom, map_sub, sub_apply, map_sub]
  linarith

/-- If `cov` is a `J`-connection, then its generalized `(g, τ)`-conjugate and `(G, τ)`-conjugate
agree on every vector field differentiable at `x`. -/
theorem AreGenConjugateConnections.apply_eq_twin
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov covStar covDag : CovariantDerivative I E (TangentSpace I : M → Type _)}
    {τ : TauCeti.SmoothForm I M ℝ 1} {J : MetallicStructure I M}
    (hJ : IsSelfAdjointEndo g J.toContMDiffSection)
    (hg : AreGenConjugateConnections g cov covStar τ)
    (hG : AreGenConjugateConnections (twinMetric g J hJ) cov covDag τ)
    (hpar : IsParallelEndo cov J.toContMDiffSection)
    {x : M} {Z : Π y : M, TangentSpace I y} (hZ : MDiffAt (T% Z) x) (v : TangentSpace I x) :
    covStar Z x v = covDag Z x v := by
  rw [← sub_eq_zero]
  refine (g.nondegenerate x).2 _ fun w ↦ ?_
  have h := hg.apply_hom_add_apply_sub_eq_zero hJ hG (mdifferentiableAt_extend I E (J.inv x w)) hZ v
  simp only [hpar.hom_eq_zero x, zero_apply, map_zero, zero_add,
    extend_apply_self, J.apply_inv_apply] at h
  exact h

/-- If `cov` is a `J`-connection, then its generalized `(g, τ)`-conjugate and `(G, τ)`-conjugate
have zero `CovariantDerivative.difference`. -/
theorem AreGenConjugateConnections.difference_eq_zero_twin
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov covStar covDag : CovariantDerivative I E (TangentSpace I : M → Type _)}
    {τ : TauCeti.SmoothForm I M ℝ 1} {J : MetallicStructure I M}
    (hJ : IsSelfAdjointEndo g J.toContMDiffSection)
    (hg : AreGenConjugateConnections g cov covStar τ)
    (hG : AreGenConjugateConnections (twinMetric g J hJ) cov covDag τ)
    (hpar : IsParallelEndo cov J.toContMDiffSection) :
    covStar.difference covDag = 0 :=
  CovariantDerivative.difference_eq_zero_of_forall fun _ _ hZ ↦
    ContinuousLinearMap.ext (hg.apply_eq_twin hJ hG hpar hZ)

/-- Constructive coincidence of generalized conjugate connections with respect to `g` and `G` when
`cov` is a `J`-connection. -/
theorem genConjugateConnection_twinMetric_eq_of_isParallelEndo
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (τ : TauCeti.SmoothForm I M ℝ 1) {J : MetallicStructure I M}
    (hJ : IsSelfAdjointEndo g J.toContMDiffSection)
    (hpar : IsParallelEndo cov J.toContMDiffSection) :
    genConjugateConnection g cov τ = genConjugateConnection (twinMetric g J hJ) cov τ := by
  ext Z x v
  have hdiff : g.conjugateDiffOneForm cov x (Z x) v =
      (twinMetric g J hJ).conjugateDiffOneForm cov x (Z x) v := by
    have heq := (areGenConjugateConnections_genConjugateConnection g cov τ).apply_eq_twin hJ
      (areGenConjugateConnections_genConjugateConnection (twinMetric g J hJ) cov τ) hpar
      (mdifferentiableAt_extend I E (Z x)) v
    simp only [genConjugateConnection_apply, extend_apply_self] at heq
    exact add_left_cancel (add_right_cancel heq)
  simp only [genConjugateConnection_apply, hdiff]

/-- If `cov` and `covDual` are generalized conjugate connections with respect to `(g, τ)`, then
`jConjugateConnection cov J` and `covDual` are generalized conjugate connections with respect to
`(twinMetric g J hJ, τ)`. -/
theorem AreGenConjugateConnections.twinMetric_jConjugateConnection
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov covDual : CovariantDerivative I E (TangentSpace I : M → Type _)}
    {τ : TauCeti.SmoothForm I M ℝ 1} {J : MetallicStructure I M}
    (hJ : IsSelfAdjointEndo g J.toContMDiffSection)
    (h : AreGenConjugateConnections g cov covDual τ) :
    AreGenConjugateConnections (twinMetric g J hJ) (jConjugateConnection cov J) covDual τ := by
  intro x Y Z hY hZ v
  have hJY : MDiffAt (T% fun y ↦ J y (Y y)) x := J.mdifferentiableAt_apply hY
  have hpair : (fun y ↦ twinMetric g J hJ y (Y y) (Z y)) =
      fun y ↦ g y (J y (Y y)) (Z y) :=
    funext fun y ↦ twinMetric_apply g J hJ y (Y y) (Z y)
  rw [hpair, h hJY hZ v, twinMetric_apply, twinMetric_apply, twinMetric_apply,
    jConjugateConnection_apply, J.apply_inv_apply]

/-- Constructive evaluation equality on differentiable vector fields:
the generalized `(G, τ)`-conjugate of `∇^J` agrees with the generalized `(g, τ)`-conjugate of `∇`
on every vector field differentiable at `x`. -/
theorem genConjugateConnection_twinMetric_jConjugateConnection_apply
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (τ : TauCeti.SmoothForm I M ℝ 1) (J : MetallicStructure I M)
    (hJ : IsSelfAdjointEndo g J.toContMDiffSection)
    {x : M} {Z : Π y : M, TangentSpace I y} (hZ : MDiffAt (T% Z) x) (v : TangentSpace I x) :
    genConjugateConnection (twinMetric g J hJ) (jConjugateConnection cov J) τ Z x v =
      genConjugateConnection g cov τ Z x v :=
  (((areGenConjugateConnections_genConjugateConnection g cov τ).twinMetric_jConjugateConnection
    hJ).apply_eq_genConjugateConnection hZ v).symm

/-- Vanishing of `CovariantDerivative.difference` between the generalized `(G, τ)`-conjugate of
`∇^J` and the generalized `(g, τ)`-conjugate of `∇`. -/
theorem difference_genConjugateConnection_twinMetric_jConjugateConnection_eq_zero
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (τ : TauCeti.SmoothForm I M ℝ 1) (J : MetallicStructure I M)
    (hJ : IsSelfAdjointEndo g J.toContMDiffSection) :
    (genConjugateConnection (twinMetric g J hJ) (jConjugateConnection cov J) τ).difference
      (genConjugateConnection g cov τ) = 0 :=
  CovariantDerivative.difference_eq_zero_of_forall fun _ _ hZ ↦
    ContinuousLinearMap.ext (genConjugateConnection_twinMetric_jConjugateConnection_apply
      g cov τ J hJ hZ)

end GeneralizedConjugateResults

section DualProjectiveEquivalence

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private def dualProjOneForm (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (τ : TauCeti.SmoothForm I M ℝ 1) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x :=
  LinearMap.toContinuousBilinearMap <| LinearMap.mk₂ ℝ
    (fun y v ↦ -(g x v y • g.sharp x (TauCeti.SmoothForm.degreeOneEquiv τ x)))
    (fun _ _ _ ↦ by rw [map_add, add_smul, neg_add])
    (fun _ _ _ ↦ by rw [map_smul, smul_eq_mul, mul_smul, smul_neg])
    (fun _ _ _ ↦ by rw [map_add, add_apply, add_smul, neg_add])
    (fun _ _ _ ↦ by rw [map_smul, smul_apply, smul_eq_mul, mul_smul, smul_neg])

/-- The dual-projectively equivalent connection `∇'` of `cov` with respect to `g` and a smooth
`1`-form `τ`, defined by `∇'_v Y = ∇_v Y - g(v, Y) τ^♯`. -/
def dualProjEquivConnection (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (τ : TauCeti.SmoothForm I M ℝ 1) :
    CovariantDerivative I E (TangentSpace I : M → Type _) :=
  cov.addOneForm (dualProjOneForm g τ)

/-- Pointwise evaluation of `dualProjEquivConnection g cov τ`. -/
@[simp]
theorem dualProjEquivConnection_apply (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (τ : TauCeti.SmoothForm I M ℝ 1) (Z : Π x : M, TangentSpace I x) (x : M)
    (v : TangentSpace I x) :
    dualProjEquivConnection g cov τ Z x v =
      cov Z x v - g x v (Z x) • g.sharp x (TauCeti.SmoothForm.degreeOneEquiv τ x) := by
  rw [dualProjEquivConnection, CovariantDerivative.addOneForm_apply]
  simp only [add_apply, dualProjOneForm, LinearMap.toContinuousBilinearMap_apply,
    LinearMap.mk₂_apply]
  rw [sub_eq_add_neg]

/-- When `τ = 0`, `dualProjEquivConnection g cov 0 = cov`. -/
@[simp]
theorem dualProjEquivConnection_zero (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) :
    dualProjEquivConnection g cov 0 = cov := by
  ext Z x v
  simp

/-- On a Hausdorff smooth manifold, `dualProjEquivConnection g cov τ` is smooth when `cov` is
smooth. -/
instance instContMDiffCovariantDerivativeDualProjEquiv [T2Space M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (τ : TauCeti.SmoothForm I M ℝ 1) :
    (dualProjEquivConnection g cov τ).ContMDiffCovariantDerivative ∞ where
  contMDiff.contMDiff {Z} hZ := by
    let _ : NormedAddCommGroup (E →L[ℝ] E) := ContinuousLinearMap.toNormedAddCommGroup
    let _ : NormedSpace ℝ (E →L[ℝ] E) := ContinuousLinearMap.toNormedSpace
    rw [contMDiffOn_univ] at hZ ⊢
    have hZ' : CMDiff ∞ (T% Z) := by simpa using hZ
    refine (TauCeti.Manifold.contMDiff_hom_iff (I := I) (F := E) (V := TangentSpace I)
      (G := E) (W := TangentSpace I) (fun y : M ↦ dualProjEquivConnection g cov τ Z y)).2
      fun X hX ↦ ?_
    have hcov : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
        (fun y ↦ TotalSpace.mk' E y (cov Z y (X y))) :=
      cov.contMDiff_apply hX hZ'
    have hgXZ : ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ g y (X y) (Z y)) := fun y ↦ by
      have hg := (g.contMDiff y).clm_bundle_apply₂ (hX y) (hZ' y)
      simpa using (contMDiffAt_totalSpace_iff.mp hg).2
    have hsharp : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
        (fun y ↦ TotalSpace.mk' E y (g.sharp y (TauCeti.SmoothForm.degreeOneEquiv τ y))) :=
      g.contMDiff_sharp le_rfl (TauCeti.SmoothForm.degreeOneEquiv τ).contMDiff
    have hsub := hcov.sub_section (hgXZ.smul_section hsharp)
    exact hsub.congr fun y ↦ congrArg (TotalSpace.mk' E y) (by
      simp [dualProjEquivConnection_apply])

/-- Two connections `cov` and `cov'` on `TM` are dual-projectively equivalent with respect to `g`
when there exists a smooth `1`-form `τ` such that
`cov'_v Y = cov_v Y - g(v, Y) τ^♯` for all `x : M`, `v : TangentSpace I x`, and vector fields `Y`
differentiable at `x`. -/
def AreDualProjEquivalent (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov cov' : CovariantDerivative I E (TangentSpace I : M → Type _)) : Prop :=
  ∃ τ : TauCeti.SmoothForm I M ℝ 1, ∀ ⦃x : M⦄ ⦃Y : Π y : M, TangentSpace I y⦄,
    MDiffAt (T% Y) x → ∀ v : TangentSpace I x,
      cov' Y x v = cov Y x v - g x v (Y x) • g.sharp x (TauCeti.SmoothForm.degreeOneEquiv τ x)

/-- Definitional unfolding lemma for `AreDualProjEquivalent`. -/
theorem areDualProjEquivalent_def (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov cov' : CovariantDerivative I E (TangentSpace I : M → Type _)) :
    AreDualProjEquivalent g cov cov' ↔
      ∃ τ : TauCeti.SmoothForm I M ℝ 1, ∀ ⦃x : M⦄ ⦃Y : Π y : M, TangentSpace I y⦄,
        MDiffAt (T% Y) x → ∀ v : TangentSpace I x,
          cov' Y x v =
            cov Y x v - g x v (Y x) • g.sharp x (TauCeti.SmoothForm.degreeOneEquiv τ x) :=
  Iff.rfl

/-- Characterization of `AreDualProjEquivalent` via vanishing `CovariantDerivative.difference`
from `dualProjEquivConnection`. -/
theorem areDualProjEquivalent_iff (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov cov' : CovariantDerivative I E (TangentSpace I : M → Type _)) :
    AreDualProjEquivalent g cov cov' ↔
      ∃ τ : TauCeti.SmoothForm I M ℝ 1,
        cov'.difference (dualProjEquivConnection g cov τ) = 0 := by
  constructor
  · rintro ⟨τ, hτ⟩
    refine ⟨τ, CovariantDerivative.difference_eq_zero_of_forall fun x Y hY ↦ ?_⟩
    exact ContinuousLinearMap.ext fun v ↦ by
      rw [hτ hY v, dualProjEquivConnection_apply]
  · rintro ⟨τ, hdiff⟩
    refine ⟨τ, fun x Y hY v ↦ ?_⟩
    have h0 := congrArg (fun L : TangentSpace I x →L[ℝ] TangentSpace I x ↦ L v)
      (cov'.difference_apply (dualProjEquivConnection g cov τ) hY)
    rw [hdiff] at h0
    simp only [Pi.zero_apply, zero_apply, sub_apply, dualProjEquivConnection_apply] at h0
    exact sub_eq_zero.mp h0.symm

/-- `cov` and `dualProjEquivConnection g cov τ` are dual-projectively equivalent. -/
theorem areDualProjEquivalent_dualProjEquivConnection
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (τ : TauCeti.SmoothForm I M ℝ 1) :
    AreDualProjEquivalent g cov (dualProjEquivConnection g cov τ) :=
  ⟨τ, fun _ _ _ v ↦ dualProjEquivConnection_apply g cov τ _ _ v⟩

/-- Reflexivity of `AreDualProjEquivalent`. -/
theorem AreDualProjEquivalent.refl (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) :
    AreDualProjEquivalent g cov cov :=
  ⟨0, fun _ _ _ _ ↦ by simp⟩

/-- Symmetry of `AreDualProjEquivalent`. -/
theorem AreDualProjEquivalent.symm
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov cov' : CovariantDerivative I E (TangentSpace I : M → Type _)}
    (h : AreDualProjEquivalent g cov cov') :
    AreDualProjEquivalent g cov' cov := by
  obtain ⟨τ, hτ⟩ := h
  refine ⟨-τ, fun x Y hY v ↦ ?_⟩
  have hneg : (TauCeti.SmoothForm.degreeOneEquiv (-τ) x : TangentSpace I x →ₗ[ℝ] ℝ) =
      -(TauCeti.SmoothForm.degreeOneEquiv τ x : TangentSpace I x →ₗ[ℝ] ℝ) := by
    ext w
    simp [TauCeti.SmoothForm.degreeOneEquiv_apply_apply_vec]
  rw [hτ hY v, hneg, map_neg, smul_neg, sub_neg_eq_add, sub_add_cancel]

/-- Transitivity of `AreDualProjEquivalent`. -/
theorem AreDualProjEquivalent.trans
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov₁ cov₂ cov₃ : CovariantDerivative I E (TangentSpace I : M → Type _)}
    (h₁₂ : AreDualProjEquivalent g cov₁ cov₂) (h₂₃ : AreDualProjEquivalent g cov₂ cov₃) :
    AreDualProjEquivalent g cov₁ cov₃ := by
  obtain ⟨τ₁, h₁⟩ := h₁₂
  obtain ⟨τ₂, h₂⟩ := h₂₃
  refine ⟨τ₁ + τ₂, fun x Y hY v ↦ ?_⟩
  have hadd : (TauCeti.SmoothForm.degreeOneEquiv (τ₁ + τ₂) x : TangentSpace I x →ₗ[ℝ] ℝ) =
      (TauCeti.SmoothForm.degreeOneEquiv τ₁ x : TangentSpace I x →ₗ[ℝ] ℝ) +
        (TauCeti.SmoothForm.degreeOneEquiv τ₂ x : TangentSpace I x →ₗ[ℝ] ℝ) := by
    ext w
    simp [TauCeti.SmoothForm.degreeOneEquiv_apply_apply_vec]
  rw [h₂ hY v, h₁ hY v, hadd, map_add, smul_add]
  abel

/-- If `(c, J)` is Codazzi-coupled for a metallic structure `J`, then `(c, J⁻¹)` is also
Codazzi-coupled (handling both `J.q = 0` and `J.q ≠ 0`). -/
theorem IsCodazziEndo.inv
    {c : CovariantDerivative I E (TangentSpace I : M → Type _)} {J : MetallicStructure I M}
    (hcod : IsCodazziEndo c J.toContMDiffSection) :
    IsCodazziEndo c J.inv.toContMDiffSection := by
  rw [isCodazziEndo_def]
  intro x u v
  by_cases hq : J.q = 0
  · simp [hom_eq_zero_of_q_eq_zero c J.inv (J.inv_q_of_eq_zero hq) x]
  · have hhom (a b : TangentSpace I x) :
        c.hom c J.inv.toContMDiffSection x a b =
          J.q⁻¹ • c.hom c J.toContMDiffSection x a b := by
      have := FiniteDimensional.completeSpace ℝ E
      let Y : Π y : M, TangentSpace I y := extend E b
      have hY : MDiffAt (T% Y) x := mdifferentiableAt_extend ..
      have hJY : MDiffAt (T% fun y ↦ J y (Y y)) x := J.mdifferentiableAt_apply hY
      have hinv_sec : (fun y ↦ J.inv y (Y y)) =
          J.q⁻¹ • ((fun y ↦ J y (Y y)) + (-J.p) • Y) := by
        ext y
        simp [J.inv_apply_of_q_ne_zero hq, sub_eq_add_neg]
      have hcov_inv : c (fun y ↦ J.inv y (Y y)) x a =
          J.q⁻¹ • (c (fun y ↦ J y (Y y)) x a - J.p • c Y x a) := by
        rw [hinv_sec, c.isCovariantDerivativeOnUniv.smul_const J.q⁻¹
            (mdifferentiableAt_add_section hJY hY.smul_const_section),
          smul_apply, c.isCovariantDerivativeOnUniv.add hJY hY.smul_const_section,
          add_apply, c.isCovariantDerivativeOnUniv.smul_const (-J.p) hY, smul_apply, neg_smul,
          sub_eq_add_neg]
      have ha1 := c.hom_apply c (J.inv.mdifferentiableAt x) hY a
      have ha2 := c.hom_apply c (J.mdifferentiableAt x) hY a
      simp only [Y, extend_apply_self] at ha1 ha2
      rw [ha1, ha2, hcov_inv, J.inv_apply_of_q_ne_zero hq]
      module
    rw [hhom u v, hhom v u, hcod.hom_comm x u v]

/-- Dual-projective equivalence preserves Codazzi coupling with any `g`-self-adjoint smooth
endomorphism `A`. -/
theorem IsCodazziEndo.of_areDualProjEquivalent
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {c c' : CovariantDerivative I E (TangentSpace I : M → Type _)}
    {A : Cₛ^∞⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯}
    (hA : IsSelfAdjointEndo g A) (hcod : IsCodazziEndo c A)
    (hdp : AreDualProjEquivalent g c c') :
    IsCodazziEndo c' A := by
  have := FiniteDimensional.completeSpace ℝ E
  obtain ⟨τ, hτ⟩ := hdp
  rw [isCodazziEndo_def]
  intro x u v
  let X : Π y : M, TangentSpace I y := extend E u
  let Y : Π y : M, TangentSpace I y := extend E v
  have hX : MDiffAt (T% X) x := mdifferentiableAt_extend ..
  have hY : MDiffAt (T% Y) x := mdifferentiableAt_extend ..
  have hXx : X x = u := extend_apply_self ..
  have hYx : Y x = v := extend_apply_self ..
  have hAmd : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun z ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y (A y)) x :=
    A.contMDiff.mdifferentiableAt (by simp)
  have hAX : MDiffAt (T% fun y ↦ A y (X y)) x := hAmd.clm_bundle_apply hX
  have hAY : MDiffAt (T% fun y ↦ A y (Y y)) x := hAmd.clm_bundle_apply hY
  have hc'uv : c'.hom c' A x u v = c.hom c A x u v -
      g x u (A x v) • g.sharp x (TauCeti.SmoothForm.degreeOneEquiv τ x) +
      g x u v • A x (g.sharp x (TauCeti.SmoothForm.degreeOneEquiv τ x)) := by
    have ha1 := c'.hom_apply c' hAmd hY u
    have ha2 := c.hom_apply c hAmd hY u
    simp only [Y, extend_apply_self] at ha1 ha2
    rw [ha1, hτ hAY u, hτ hY u, hYx, ha2, map_sub, map_smul]
    abel
  have hc'vu : c'.hom c' A x v u = c.hom c A x v u -
      g x v (A x u) • g.sharp x (TauCeti.SmoothForm.degreeOneEquiv τ x) +
      g x v u • A x (g.sharp x (TauCeti.SmoothForm.degreeOneEquiv τ x)) := by
    have ha1 := c'.hom_apply c' hAmd hX v
    have ha2 := c.hom_apply c hAmd hX v
    simp only [X, extend_apply_self] at ha1 ha2
    rw [ha1, hτ hAX v, hτ hX v, hXx, ha2, map_sub, map_smul]
    abel
  rw [hc'uv, hc'vu, hcod.hom_comm x u v, g.apply_comm x u (A x v), hA.apply_eq x v u,
    g.apply_comm x u v]

/-- If `(cov, J)` is Codazzi-coupled and `cov'` is dual-projectively equivalent to `cov`, then
`(cov', J)` is Codazzi-coupled. -/
theorem IsCodazziEndo.dualProjEquiv
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov cov' : CovariantDerivative I E (TangentSpace I : M → Type _)}
    {J : MetallicStructure I M} (hJ : IsSelfAdjointEndo g J.toContMDiffSection)
    (hcod : IsCodazziEndo cov J.toContMDiffSection) (hdp : AreDualProjEquivalent g cov cov') :
    IsCodazziEndo cov' J.toContMDiffSection :=
  hcod.of_areDualProjEquivalent hJ hdp

/-- If `(cov, J)` is Codazzi-coupled and `cov'` is dual-projectively equivalent to `cov`, then
`(cov', J⁻¹)` is Codazzi-coupled. -/
theorem IsCodazziEndo.dualProjEquiv_inv
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov cov' : CovariantDerivative I E (TangentSpace I : M → Type _)}
    {J : MetallicStructure I M} (hJ : IsSelfAdjointEndo g J.toContMDiffSection)
    (hcod : IsCodazziEndo cov J.toContMDiffSection) (hdp : AreDualProjEquivalent g cov cov') :
    IsCodazziEndo cov' J.inv.toContMDiffSection :=
  (hcod.dualProjEquiv hJ hdp).inv

/-- If `(cov, J)` is Codazzi-coupled and `covJ'` is dual-projectively equivalent to `cov^J`, then
`(covJ', J)` is Codazzi-coupled. -/
theorem IsCodazziEndo.jConjugate_dualProjEquiv
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov covJ' : CovariantDerivative I E (TangentSpace I : M → Type _)}
    {J : MetallicStructure I M} (hJ : IsSelfAdjointEndo g J.toContMDiffSection)
    (hcod : IsCodazziEndo cov J.toContMDiffSection)
    (hdpJ : AreDualProjEquivalent g
      (Papers.arxiv_2206_00957.jConjugateConnection cov J) covJ') :
    IsCodazziEndo covJ' J.toContMDiffSection :=
  hcod.jConjugateConnection.of_areDualProjEquivalent hJ hdpJ

/-- If `(cov, J)` is Codazzi-coupled and `covJ'` is dual-projectively equivalent to `cov^J`, then
`(covJ', J⁻¹)` is Codazzi-coupled. -/
theorem IsCodazziEndo.jConjugate_dualProjEquiv_inv
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov covJ' : CovariantDerivative I E (TangentSpace I : M → Type _)}
    {J : MetallicStructure I M} (hJ : IsSelfAdjointEndo g J.toContMDiffSection)
    (hcod : IsCodazziEndo cov J.toContMDiffSection)
    (hdpJ : AreDualProjEquivalent g
      (Papers.arxiv_2206_00957.jConjugateConnection cov J) covJ') :
    IsCodazziEndo covJ' J.inv.toContMDiffSection :=
  (hcod.jConjugate_dualProjEquiv hJ hdpJ).inv

/-- Bundled preservation of Codazzi coupling under dual-projective equivalence: if `(cov, J)` is
Codazzi-coupled with `J` self-adjoint with respect to `g`, then each of `(cov', J)`, `(cov', J⁻¹)`,
`(covJ', J)`, and `(covJ', J⁻¹)` is Codazzi-coupled. -/
theorem isCodazziEndo_of_areDualProjEquivalent
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov cov' covJ' : CovariantDerivative I E (TangentSpace I : M → Type _)}
    {J : MetallicStructure I M} (hJ : IsSelfAdjointEndo g J.toContMDiffSection)
    (hcod : IsCodazziEndo cov J.toContMDiffSection)
    (hdp : AreDualProjEquivalent g cov cov')
    (hdpJ : AreDualProjEquivalent g (jConjugateConnection cov J) covJ') :
    IsCodazziEndo cov' J.toContMDiffSection ∧
      IsCodazziEndo cov' J.inv.toContMDiffSection ∧
      IsCodazziEndo covJ' J.toContMDiffSection ∧
      IsCodazziEndo covJ' J.inv.toContMDiffSection :=
  ⟨hcod.dualProjEquiv hJ hdp, hcod.dualProjEquiv_inv hJ hdp,
    hcod.jConjugate_dualProjEquiv hJ hdpJ, hcod.jConjugate_dualProjEquiv_inv hJ hdpJ⟩

/-- Constructive dual-projective preservation of Codazzi coupling for explicit smooth `1`-forms
`τ₁` and `τ₂`. -/
theorem isCodazziEndo_dualProjEquivConnection
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (τ₁ τ₂ : TauCeti.SmoothForm I M ℝ 1) {J : MetallicStructure I M}
    (hJ : IsSelfAdjointEndo g J.toContMDiffSection)
    (hcod : IsCodazziEndo cov J.toContMDiffSection) :
    IsCodazziEndo (dualProjEquivConnection g cov τ₁) J.toContMDiffSection ∧
      IsCodazziEndo (dualProjEquivConnection g cov τ₁) J.inv.toContMDiffSection ∧
      IsCodazziEndo (dualProjEquivConnection g (jConjugateConnection cov J) τ₂)
        J.toContMDiffSection ∧
      IsCodazziEndo (dualProjEquivConnection g (jConjugateConnection cov J) τ₂)
        J.inv.toContMDiffSection :=
  isCodazziEndo_of_areDualProjEquivalent hJ hcod
    (areDualProjEquivalent_dualProjEquivConnection g cov τ₁)
    (areDualProjEquivalent_dualProjEquivConnection g (jConjugateConnection cov J) τ₂)

end DualProjectiveEquivalence

end Papers.arxiv_2206_00957

end
