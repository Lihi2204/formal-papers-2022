module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiming Huang, Weijun Lu, Fuhong Su, "The
   extended quasi-Einstein manifolds with generalised Ricci solitons", arXiv:2209.11921,
   https://arxiv.org/abs/2209.11921. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.DifferentialGeometry.RicciSolitonCalculus
public import PaperLib.Geometry.Riemannian.CurvatureDecomposition
public import TauCeti.Geometry.Manifold.IntegralCurve.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.ContractedBianchi
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Riesz

import TauCeti.Geometry.Manifold.IntegralCurve.Maximal
import TauCeti.Geometry.Manifold.IntegralCurve.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Pullback

/-!
# Core Definitions and Contraction Identities for Extended Quasi-Einstein Manifolds

This module formalizes the core definitions and fundamental contraction identities of
Zhiming Huang, Weijun Lu, and Fuhong Su, *"The extended quasi-Einstein manifolds with generalised
Ricci solitons"* (`arXiv:2209.11921`):

1. **Einstein and quasi-Einstein hierarchy**:
   - `IsEinsteinManifold`, `IsNearlyQuasiEinstein` ($E^n_{\mathrm{NQ}}$),
     `IsMixedQuasiEinstein` ($E^n_{\mathrm{MQ}}$), and
     `IsPseudoQuasiEinstein` ($E^n_{\mathrm{PQ}}$) (Section 1, equations (1.1)–(1.5)).
   - `ExtendedQuasiEinsteinForm`, `ExtendedQuasiEinstein`, and `IsExtendedQuasiEinstein`
     ($E^n_{\mathrm{EQ}}$, Definition 2.1, equations (2.1)–(2.3)).
   - `IsMixedGeneralizedQuasiEinsteinWith` and `IsMixedGeneralizedQuasiEinstein`
     (Section 2.5, equation (2.43)).
2. **Ricci endomorphism and Hilbert–Schmidt norm**:
   - `ricciOperator` ($Q$), `ricciSqTensor` ($\mathrm{Ric}^2$), and `ricciLengthSq` ($l^2$,
     equations (2.14)–(2.15)).
3. **Geometric and soliton predicates**:
   - `HasCyclicParallelRicci` (equation (2.22)), `IsRicciRecurrent` (equation (2.25)),
     `IsConcurrentFieldWith`, `IsConcurrentField`, `IsParallelField`,
     `IsRicciSemiSymmetric` (equations (2.33)–(2.34)).
   - `IsGeneralisedRicciSoliton` (equation (3.1)), `IsRiemannSoliton` (equation (3.2)),
     `IsPhiRicciFieldWith`, `IsProperPhiRicciFieldWith`, `IsPhiRicciField` (equation (3.3)),
     and `HasGeodesicIntegralCurves`.
4. **Contraction identities and automatic regularity** (Section 2.2, equations (2.10)–(2.16)):
   - Orthonormality annihilations (`A_V`, `A_T`, `B_U`, `B_T`, `D_U`, `D_V`), Ricci contractions
     (`ricci_apply_U`, `ricci_apply_V`, `ricci_apply_T`, `ricci_U_U`, `ricci_V_V`, `ricci_T_T`,
     `ricci_U_V`, `ricci_U_T`, `ricci_T_V`), scalar curvature formula
     `scalarCurvature_eq` ($r = n a + b$), dimension lower bound `three_le_finrank_of_nonempty`,
     non-flatness (`ricciTensor_ne_zero`, `curvatureTensor_ne_zero`), and smoothness of the
     associated scalars (`contMDiff_a`, `contMDiff_b`, `contMDiff_c`).

## Main declarations

- `Papers.arxiv_2209_11921.IsEinsteinManifold`,
  `Papers.arxiv_2209_11921.isEinsteinManifold_def`,
  `Papers.arxiv_2209_11921.isEinsteinManifold_iff_isEinstein`,
  `Papers.arxiv_2209_11921.IsNearlyQuasiEinstein`,
  `Papers.arxiv_2209_11921.isNearlyQuasiEinstein_def`,
  `Papers.arxiv_2209_11921.IsMixedQuasiEinstein`,
  `Papers.arxiv_2209_11921.isMixedQuasiEinstein_def`,
  `Papers.arxiv_2209_11921.IsPseudoQuasiEinstein`,
  `Papers.arxiv_2209_11921.isPseudoQuasiEinstein_def`: Section 1 manifold classes.
- `Papers.arxiv_2209_11921.ExtendedQuasiEinsteinForm`,
  `Papers.arxiv_2209_11921.ExtendedQuasiEinstein`,
  `Papers.arxiv_2209_11921.IsExtendedQuasiEinstein`,
  `Papers.arxiv_2209_11921.isExtendedQuasiEinstein_def`,
  `Papers.arxiv_2209_11921.IsMixedGeneralizedQuasiEinsteinWith`,
  `Papers.arxiv_2209_11921.IsMixedGeneralizedQuasiEinstein`,
  `Papers.arxiv_2209_11921.isMixedGeneralizedQuasiEinstein_def`: extended and mixed generalized
  quasi-Einstein structures.
- `Papers.arxiv_2209_11921.ricciOperator`,
  `Papers.arxiv_2209_11921.inner_ricciOperator`,
  `Papers.arxiv_2209_11921.ricciOperator_selfAdjoint`,
  `Papers.arxiv_2209_11921.ricciSqTensor`,
  `Papers.arxiv_2209_11921.ricciSqTensor_apply`,
  `Papers.arxiv_2209_11921.ricciLengthSq`,
  `Papers.arxiv_2209_11921.ricciLengthSq_eq_sum_ricciOperator`: Ricci operator and squared norm.
- `Papers.arxiv_2209_11921.HasCyclicParallelRicci`,
  `Papers.arxiv_2209_11921.hasCyclicParallelRicci_def`,
  `Papers.arxiv_2209_11921.IsRicciRecurrent`,
  `Papers.arxiv_2209_11921.isRicciRecurrent_def`,
  `Papers.arxiv_2209_11921.IsConcurrentFieldWith`,
  `Papers.arxiv_2209_11921.IsConcurrentField`,
  `Papers.arxiv_2209_11921.IsParallelField`,
  `Papers.arxiv_2209_11921.IsRicciSemiSymmetric`,
  `Papers.arxiv_2209_11921.isRicciSemiSymmetric_def`,
  `Papers.arxiv_2209_11921.IsGeneralisedRicciSoliton`,
  `Papers.arxiv_2209_11921.isGeneralisedRicciSoliton_def`,
  `Papers.arxiv_2209_11921.IsRiemannSoliton`,
  `Papers.arxiv_2209_11921.isRiemannSoliton_def`,
  `Papers.arxiv_2209_11921.IsPhiRicciFieldWith`,
  `Papers.arxiv_2209_11921.IsProperPhiRicciFieldWith`,
  `Papers.arxiv_2209_11921.IsPhiRicciField`,
  `Papers.arxiv_2209_11921.HasGeodesicIntegralCurves`,
  `Papers.arxiv_2209_11921.hasGeodesicIntegralCurves_iff_covariantDerivative_self_eq_zero`:
  geometric, soliton, and geodesic-flow predicates.
- `Papers.arxiv_2209_11921.ExtendedQuasiEinsteinForm.scalarCurvature_eq`,
  `Papers.arxiv_2209_11921.ExtendedQuasiEinstein.three_le_finrank_of_nonempty`,
  `Papers.arxiv_2209_11921.ExtendedQuasiEinstein.curvatureTensor_ne_zero`: contraction and
  regularity lemmas for `ExtendedQuasiEinsteinForm` and `ExtendedQuasiEinstein`.

## Source correspondence

- `main.tex`:
  - Section 1, equations (1.1)–(1.5): `IsEinsteinManifold`, `IsNearlyQuasiEinstein`,
    `IsMixedQuasiEinstein`, `IsPseudoQuasiEinstein`.
  - Section 2, Definition 2.1, equations (2.1)–(2.3): `ExtendedQuasiEinsteinForm`,
    `ExtendedQuasiEinstein`, `IsExtendedQuasiEinstein`.
  - Section 2.1, equation (2.4): `ricciOperator`, `ricciSqTensor`.
  - Section 2.2, equations (2.10)–(2.16): `ExtendedQuasiEinsteinForm.*` contraction lemmas and
    `ricciLengthSq`.
  - Section 2.3–2.7: `HasCyclicParallelRicci`, `IsRicciRecurrent`, `IsConcurrentFieldWith`,
    `IsConcurrentField`, `IsParallelField`, `IsMixedGeneralizedQuasiEinstein`,
    `IsRicciSemiSymmetric`.
  - Section 3, equations (3.1)–(3.3): `IsGeneralisedRicciSoliton`, `IsRiemannSoliton`,
    `IsPhiRicciFieldWith`, `IsProperPhiRicciFieldWith`, `IsPhiRicciField`,
    `HasGeodesicIntegralCurves`.
-/

public section

open Bundle CovariantDerivative FiberBundle LinearMap.BilinForm Manifold Metric Module Set
  TauCeti.Manifold
open LinearMap (BilinForm)
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2209_11921

section Definitions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- **Einstein manifold** (equation (1.1)): $\mathrm{Ric}(X, Y) = \frac{r}{n} g(X, Y)$ at every
point $x \in M$ and for all tangent vectors $X, Y \in T_x M$. -/
@[expose, nolint defsWithUnderscore] def IsEinsteinManifold : Prop :=
  ∀ (x : M) (u v : TangentSpace I x),
    (leviCivitaConnection I M).ricciTensor x u v =
      ((leviCivitaConnection I M).scalarCurvature x /
        (Module.finrank ℝ (TangentSpace I x) : ℝ)) * inner ℝ u v

theorem isEinsteinManifold_def :
    IsEinsteinManifold I M ↔
      ∀ (x : M) (u v : TangentSpace I x),
        (leviCivitaConnection I M).ricciTensor x u v =
          ((leviCivitaConnection I M).scalarCurvature x /
            (Module.finrank ℝ (TangentSpace I x) : ℝ)) * inner ℝ u v :=
  Iff.rfl

@[simp]
theorem isEinsteinManifold_iff_isEinstein :
    IsEinsteinManifold I M ↔ (leviCivitaConnection I M).IsEinstein := by
  rw [isEinsteinManifold_def, CovariantDerivative.isEinstein_iff]
  refine forall_congr' fun x ↦ ?_
  rw [(leviCivitaConnection I M).isEinsteinAt_iff_ricciTensor_eq_scalarCurvature_div_smul x]
  refine ⟨fun h ↦ by ext u v; simpa using h u v, fun h u v ↦ ?_⟩
  simpa using congrArg (fun B : BilinForm ℝ (TangentSpace I x) ↦ B u v) h

/-- **Nearly quasi-Einstein manifold** $E^n_{\mathrm{NQ}}$ (equation (1.2)):
$\mathrm{Ric} \not\equiv 0$ and $\mathrm{Ric} = a g + b E$ with $a, b$ non-zero scalars and
$E$ a non-zero $(0, 2)$-tensor. -/
@[nolint defsWithUnderscore] def IsNearlyQuasiEinstein : Prop :=
  ∃ (a b : M → ℝ) (E : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ),
    (∀ x : M, a x ≠ 0) ∧ (∀ x : M, b x ≠ 0) ∧ (∃ x : M, E x ≠ 0) ∧
    (∃ x : M, (leviCivitaConnection I M).ricciTensor x ≠ 0) ∧
    ∀ (x : M) (u v : TangentSpace I x),
      (leviCivitaConnection I M).ricciTensor x u v = a x * inner ℝ u v + b x * E x u v

theorem isNearlyQuasiEinstein_def :
    IsNearlyQuasiEinstein I M ↔
      ∃ (a b : M → ℝ) (E : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ),
        (∀ x : M, a x ≠ 0) ∧ (∀ x : M, b x ≠ 0) ∧ (∃ x : M, E x ≠ 0) ∧
        (∃ x : M, (leviCivitaConnection I M).ricciTensor x ≠ 0) ∧
        ∀ (x : M) (u v : TangentSpace I x),
          (leviCivitaConnection I M).ricciTensor x u v = a x * inner ℝ u v + b x * E x u v :=
  Iff.rfl

/-- **Mixed quasi-Einstein manifold** $E^n_{\mathrm{MQ}}$ (equations (1.3)–(1.4)):
$\mathrm{Ric}(X, Y) = a g(X, Y) + b [A(X) B(Y) + B(X) A(Y)]$ for orthonormal unit generators
$U, V$ with $b \ne 0$ and $\mathrm{Ric} \not\equiv 0$. -/
@[nolint defsWithUnderscore] def IsMixedQuasiEinstein : Prop :=
  ∃ (a b : M → ℝ) (U V : Π x : M, TangentSpace I x),
    CMDiff ∞ (T% U) ∧ CMDiff ∞ (T% V) ∧
    (∀ x : M, inner ℝ (U x) (U x) = 1) ∧
    (∀ x : M, inner ℝ (V x) (V x) = 1) ∧
    (∀ x : M, inner ℝ (U x) (V x) = 0) ∧
    (∀ x : M, b x ≠ 0) ∧
    (∃ x : M, (leviCivitaConnection I M).ricciTensor x ≠ 0) ∧
    ∀ (x : M) (u v : TangentSpace I x),
      (leviCivitaConnection I M).ricciTensor x u v =
        a x * inner ℝ u v +
          b x * (inner ℝ u (U x) * inner ℝ v (V x) + inner ℝ u (V x) * inner ℝ v (U x))

theorem isMixedQuasiEinstein_def :
    IsMixedQuasiEinstein I M ↔
      ∃ (a b : M → ℝ) (U V : Π x : M, TangentSpace I x),
        CMDiff ∞ (T% U) ∧ CMDiff ∞ (T% V) ∧
        (∀ x : M, inner ℝ (U x) (U x) = 1) ∧
        (∀ x : M, inner ℝ (V x) (V x) = 1) ∧
        (∀ x : M, inner ℝ (U x) (V x) = 0) ∧
        (∀ x : M, b x ≠ 0) ∧
        (∃ x : M, (leviCivitaConnection I M).ricciTensor x ≠ 0) ∧
        ∀ (x : M) (u v : TangentSpace I x),
          (leviCivitaConnection I M).ricciTensor x u v =
            a x * inner ℝ u v +
              b x * (inner ℝ u (U x) * inner ℝ v (V x) + inner ℝ u (V x) * inner ℝ v (U x)) :=
  Iff.rfl

/-- **Pseudo quasi-Einstein manifold** $E^n_{\mathrm{PQ}}$ (equation (1.5)):
$\mathrm{Ric}(X, Y) = a g(X, Y) + b A(X) A(Y) + c E(X, Y)$ where $U$ is a unit generator,
$c \ne 0$, and $E$ is a symmetric trace-free $(0, 2)$-tensor satisfying $E(X, U) = 0$. -/
@[nolint defsWithUnderscore] def IsPseudoQuasiEinstein : Prop :=
  ∃ (a b c : M → ℝ) (U : Π x : M, TangentSpace I x)
    (E : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ),
    CMDiff ∞ (T% U) ∧
    (∀ x : M, inner ℝ (U x) (U x) = 1) ∧
    (∀ x : M, c x ≠ 0) ∧
    (∀ (x : M) (u v : TangentSpace I x), E x u v = E x v u) ∧
    (∀ x : M, TauCeti.bilinFormTrace (E x).toBilinForm = 0) ∧
    (∀ (x : M) (u : TangentSpace I x), E x u (U x) = 0) ∧
    (∃ x : M, (leviCivitaConnection I M).ricciTensor x ≠ 0) ∧
    ∀ (x : M) (u v : TangentSpace I x),
      (leviCivitaConnection I M).ricciTensor x u v =
        a x * inner ℝ u v + b x * (inner ℝ u (U x) * inner ℝ v (U x)) + c x * E x u v

theorem isPseudoQuasiEinstein_def :
    IsPseudoQuasiEinstein I M ↔
      ∃ (a b c : M → ℝ) (U : Π x : M, TangentSpace I x)
        (E : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ),
        CMDiff ∞ (T% U) ∧
        (∀ x : M, inner ℝ (U x) (U x) = 1) ∧
        (∀ x : M, c x ≠ 0) ∧
        (∀ (x : M) (u v : TangentSpace I x), E x u v = E x v u) ∧
        (∀ x : M, TauCeti.bilinFormTrace (E x).toBilinForm = 0) ∧
        (∀ (x : M) (u : TangentSpace I x), E x u (U x) = 0) ∧
        (∃ x : M, (leviCivitaConnection I M).ricciTensor x ≠ 0) ∧
        ∀ (x : M) (u v : TangentSpace I x),
          (leviCivitaConnection I M).ricciTensor x u v =
            a x * inner ℝ u v + b x * (inner ℝ u (U x) * inner ℝ v (U x)) + c x * E x u v :=
  Iff.rfl

/-- An **extended quasi-Einstein decomposition** (equations (2.1)–(2.3)) on $(M, g)$ without
requiring $c \ne 0$: smooth orthonormal generators $U, V, T$ and associated scalars $a, b, c$
satisfying $\mathrm{Ric}(X, Y) = a g(X, Y) + b A(X) A(Y) + c [B(X) D(Y) + D(X) B(Y)]$. -/
@[ext]
structure ExtendedQuasiEinsteinForm where
  /-- First associated scalar $a$. -/
  a : M → ℝ
  /-- Second associated scalar $b$. -/
  b : M → ℝ
  /-- Third associated scalar $c$. -/
  c : M → ℝ
  /-- First unit generator $U$ (dual to $A$). -/
  U : Π x : M, TangentSpace I x
  /-- Second unit generator $V$ (dual to $B$). -/
  V : Π x : M, TangentSpace I x
  /-- Third unit generator $T$ (dual to $D$). -/
  T : Π x : M, TangentSpace I x
  /-- Smoothness of the generator $U$. -/
  smooth_U : CMDiff ∞ (T% U)
  /-- Smoothness of the generator $V$. -/
  smooth_V : CMDiff ∞ (T% V)
  /-- Smoothness of the generator $T$. -/
  smooth_T : CMDiff ∞ (T% T)
  /-- Unit-norm condition $g(U, U) = 1$. -/
  inner_U_U : ∀ x : M, inner ℝ (U x) (U x) = 1
  /-- Unit-norm condition $g(V, V) = 1$. -/
  inner_V_V : ∀ x : M, inner ℝ (V x) (V x) = 1
  /-- Unit-norm condition $g(T, T) = 1$. -/
  inner_T_T : ∀ x : M, inner ℝ (T x) (T x) = 1
  /-- Orthogonality $g(U, V) = 0$. -/
  inner_U_V : ∀ x : M, inner ℝ (U x) (V x) = 0
  /-- Orthogonality $g(U, T) = 0$. -/
  inner_U_T : ∀ x : M, inner ℝ (U x) (T x) = 0
  /-- Orthogonality $g(V, T) = 0$. -/
  inner_V_T : ∀ x : M, inner ℝ (V x) (T x) = 0
  /-- Defining Ricci decomposition (equation (2.1)). -/
  ricci_eq : ∀ (x : M) (u v : TangentSpace I x),
    (leviCivitaConnection I M).ricciTensor x u v =
      a x * inner ℝ u v + b x * (inner ℝ u (U x) * inner ℝ v (U x)) +
        c x * (inner ℝ u (V x) * inner ℝ v (T x) + inner ℝ u (T x) * inner ℝ v (V x))

attribute [nolint defsWithUnderscore]
  ExtendedQuasiEinsteinForm.a ExtendedQuasiEinsteinForm.b ExtendedQuasiEinsteinForm.c
  ExtendedQuasiEinsteinForm.U ExtendedQuasiEinsteinForm.V ExtendedQuasiEinsteinForm.T

/-- An **extended quasi-Einstein structure** $E^n_{\mathrm{EQ}}$ (Definition 2.1): an extended
quasi-Einstein decomposition with non-vanishing associated scalar $c \ne 0$. -/
@[ext]
structure ExtendedQuasiEinstein extends ExtendedQuasiEinsteinForm I M where
  /-- Non-vanishing condition $c \ne 0$ (Definition 2.1). -/
  c_ne_zero : ∀ x : M, c x ≠ 0

/-- Predicate asserting that $(M, g)$ admits an extended quasi-Einstein structure
$E^n_{\mathrm{EQ}}$ (Definition 2.1). -/
@[expose, nolint defsWithUnderscore] def IsExtendedQuasiEinstein : Prop :=
  Nonempty (ExtendedQuasiEinstein I M)

theorem isExtendedQuasiEinstein_def :
    IsExtendedQuasiEinstein I M ↔ Nonempty (ExtendedQuasiEinstein I M) :=
  Iff.rfl

/-- **Mixed generalized quasi-Einstein decomposition** with respect to mutually orthogonal unit
generators $V, T$ (equation (2.43)):
$\mathrm{Ric}(X, Y) = a_1 g(X, Y) + a_2 B(X) B(Y) + a_3 D(X) D(Y) + a_4 [B(X) D(Y) + D(X) B(Y)]$. -/
@[expose, nolint defsWithUnderscore]
def IsMixedGeneralizedQuasiEinsteinWith (V T : Π x : M, TangentSpace I x) : Prop :=
  CMDiff ∞ (T% V) ∧ CMDiff ∞ (T% T) ∧
  (∀ x : M, inner ℝ (V x) (V x) = 1) ∧
  (∀ x : M, inner ℝ (T x) (T x) = 1) ∧
  (∀ x : M, inner ℝ (V x) (T x) = 0) ∧
  ∃ (a₁ a₂ a₃ a₄ : M → ℝ),
    ∀ (x : M) (u v : TangentSpace I x),
      (leviCivitaConnection I M).ricciTensor x u v =
        a₁ x * inner ℝ u v +
        a₂ x * (inner ℝ u (V x) * inner ℝ v (V x)) +
        a₃ x * (inner ℝ u (T x) * inner ℝ v (T x)) +
        a₄ x * (inner ℝ u (V x) * inner ℝ v (T x) + inner ℝ u (T x) * inner ℝ v (V x))

/-- Predicate asserting that $(M, g)$ is a **mixed generalized quasi-Einstein manifold**
(equation (2.43)). -/
@[expose, nolint defsWithUnderscore] def IsMixedGeneralizedQuasiEinstein : Prop :=
  ∃ (V T : Π x : M, TangentSpace I x), IsMixedGeneralizedQuasiEinsteinWith I M V T

theorem isMixedGeneralizedQuasiEinstein_def :
    IsMixedGeneralizedQuasiEinstein I M ↔
      ∃ (V T : Π x : M, TangentSpace I x), IsMixedGeneralizedQuasiEinsteinWith I M V T :=
  Iff.rfl

/-- The **Ricci operator** $Q_x : T_x M \to_L T_x M$ determined by
$g(Q_x u, v) = \mathrm{Ric}_x(u, v)$ (equations (2.4) and (2.14)). -/
@[expose, nolint defsWithUnderscore]
def ricciOperator (x : M) : TangentSpace I x →L[ℝ] TangentSpace I x :=
  let cov := leviCivitaConnection I M
  let L : TangentSpace I x →ₗ[ℝ] TangentSpace I x :=
    { toFun := fun u ↦
        Riemannian.Tensor.rieszDual (I := I) x (cov.ricciTensor x u).toContinuousLinearMap
      map_add' := fun u₁ u₂ ↦ by
        refine ext_inner_right ℝ fun w ↦ ?_
        rw [inner_add_left, Riemannian.Tensor.inner_rieszDual, Riemannian.Tensor.inner_rieszDual,
          Riemannian.Tensor.inner_rieszDual]
        simp
      map_smul' := fun r u ↦ by
        refine ext_inner_right ℝ fun w ↦ ?_
        rw [real_inner_smul_left, Riemannian.Tensor.inner_rieszDual,
          Riemannian.Tensor.inner_rieszDual]
        simp }
  L.toContinuousLinearMap

variable {I M}

/-- Defining inner-product identity $g(Q_x u, v) = \mathrm{Ric}_x(u, v)$ for `ricciOperator`. -/
@[simp]
theorem inner_ricciOperator (x : M) (u v : TangentSpace I x) :
    inner ℝ (ricciOperator I M x u) v = (leviCivitaConnection I M).ricciTensor x u v := by
  simp [ricciOperator]

/-- Self-adjointness of the Ricci operator: $g(Q_x u, v) = g(u, Q_x v)$. -/
theorem ricciOperator_selfAdjoint (x : M) (u v : TangentSpace I x) :
    inner ℝ (ricciOperator I M x u) v = inner ℝ u (ricciOperator I M x v) := by
  rw [inner_ricciOperator, real_inner_comm, inner_ricciOperator]
  exact IsMetricCompatible.ricciTensor_comm (leviCivitaConnection I M)
    (isMetricCompatible_leviCivitaConnection (I := I) (M := M))
    (torsion_leviCivitaConnection_eq_zero (I := I) (M := M)) x u v

variable (I M)

/-- The **squared Ricci tensor** $\mathrm{Ric}^2(u, v) = \mathrm{Ric}(Q u, v) = g(Q u, Q v)$
(equation (2.4)). -/
@[expose, nolint defsWithUnderscore]
def ricciSqTensor (x : M) : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  let L : TangentSpace I x →ₗ[ℝ] TangentSpace I x →L[ℝ] ℝ :=
    { toFun := fun u ↦
        ((leviCivitaConnection I M).ricciTensor x (ricciOperator I M x u)).toContinuousLinearMap
      map_add' := fun u₁ u₂ ↦ by ext v; simp
      map_smul' := fun r u ↦ by ext v; simp }
  L.toContinuousLinearMap

variable {I M}

@[simp]
theorem ricciSqTensor_apply (x : M) (u v : TangentSpace I x) :
    ricciSqTensor I M x u v =
      (leviCivitaConnection I M).ricciTensor x (ricciOperator I M x u) v := by
  simp [ricciSqTensor]

theorem ricciSqTensor_eq_inner (x : M) (u v : TangentSpace I x) :
    ricciSqTensor I M x u v = inner ℝ (ricciOperator I M x u) (ricciOperator I M x v) := by
  rw [ricciSqTensor_apply, ← inner_ricciOperator, ricciOperator_selfAdjoint]

variable (I M)

/-- The **squared length of the Ricci tensor** $l^2 = \|\mathrm{Ric}\|_g^2$ (equation (2.15)). -/
@[expose, nolint defsWithUnderscore] def ricciLengthSq (x : M) : ℝ :=
  LinearMap.BilinForm.hilbertSchmidtNormSq ((leviCivitaConnection I M).ricciTensor x)

variable {I M}

theorem ricciLengthSq_def (x : M) :
    ricciLengthSq I M x =
      LinearMap.BilinForm.hilbertSchmidtNormSq ((leviCivitaConnection I M).ricciTensor x) :=
  rfl

/-- Orthonormal-basis contraction formula $l^2 = \sum_{i=1}^n \mathrm{Ric}(Q e_i, e_i)$
(equation (2.15)). -/
theorem ricciLengthSq_eq_sum_ricciOperator {ι : Type*} [Fintype ι] (x : M)
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    ricciLengthSq I M x =
      ∑ i, (leviCivitaConnection I M).ricciTensor x (ricciOperator I M x (b i)) (b i) := by
  rw [ricciLengthSq, LinearMap.BilinForm.hilbertSchmidtNormSq_eq_sum _ b]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hparseval : ∑ j, inner ℝ (b j) (ricciOperator I M x (b i)) ^ 2 =
      inner ℝ (ricciOperator I M x (b i)) (ricciOperator I M x (b i)) :=
    (b.sum_sq_inner_right (ricciOperator I M x (b i))).trans (real_inner_self_eq_norm_sq _).symm
  rw [← inner_ricciOperator, ricciOperator_selfAdjoint, ← hparseval]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← inner_ricciOperator, real_inner_comm]

variable (I M)

/-- **Cyclic parallel Ricci tensor** (equation (2.22)):
$(\nabla_X \mathrm{Ric})(Y, Z) + (\nabla_Y \mathrm{Ric})(Z, X) +
(\nabla_Z \mathrm{Ric})(X, Y) = 0$. -/
@[expose, nolint defsWithUnderscore] def HasCyclicParallelRicci : Prop :=
  ∀ (x : M) (u v w : TangentSpace I x),
    (leviCivitaConnection I M).derivRicciTensor x v w u +
      (leviCivitaConnection I M).derivRicciTensor x w u v +
      (leviCivitaConnection I M).derivRicciTensor x u v w = 0

theorem hasCyclicParallelRicci_def :
    HasCyclicParallelRicci I M ↔
      ∀ (x : M) (u v w : TangentSpace I x),
        (leviCivitaConnection I M).derivRicciTensor x v w u +
          (leviCivitaConnection I M).derivRicciTensor x w u v +
          (leviCivitaConnection I M).derivRicciTensor x u v w = 0 :=
  Iff.rfl

/-- **Ricci-recurrent manifold** (equation (2.25)): $\mathrm{Ric} \not\equiv 0$ and there exists
a non-zero $1$-form $\alpha$ such that
$(\nabla_X \mathrm{Ric})(Y, Z) = \alpha(X) \mathrm{Ric}(Y, Z)$. -/
@[expose, nolint defsWithUnderscore] def IsRicciRecurrent : Prop :=
  (∃ x : M, (leviCivitaConnection I M).ricciTensor x ≠ 0) ∧
  ∃ (α : Π x : M, TangentSpace I x →L[ℝ] ℝ),
    (∃ x : M, α x ≠ 0) ∧
    ∀ (x : M) (u v w : TangentSpace I x),
      (leviCivitaConnection I M).derivRicciTensor x u v w =
        α x w * (leviCivitaConnection I M).ricciTensor x u v

theorem isRicciRecurrent_def :
    IsRicciRecurrent I M ↔
      (∃ x : M, (leviCivitaConnection I M).ricciTensor x ≠ 0) ∧
      ∃ (α : Π x : M, TangentSpace I x →L[ℝ] ℝ),
        (∃ x : M, α x ≠ 0) ∧
        ∀ (x : M) (u v w : TangentSpace I x),
          (leviCivitaConnection I M).derivRicciTensor x u v w =
            α x w * (leviCivitaConnection I M).ricciTensor x u v :=
  Iff.rfl

/-- **Concurrent vector field** with constant $\alpha \ne 0$ (Section 2.5):
$\nabla_X \xi = \alpha X$. -/
@[expose, nolint defsWithUnderscore]
def IsConcurrentFieldWith (ξ : Π x : M, TangentSpace I x) (α : ℝ) : Prop :=
  α ≠ 0 ∧ ∀ (x : M) (u : TangentSpace I x), leviCivitaConnection I M ξ x u = α • u

/-- Predicate asserting that $\xi$ is a concurrent vector field for some nonzero constant
$\alpha$ (Section 2.5). -/
@[expose, nolint defsWithUnderscore]
def IsConcurrentField (ξ : Π x : M, TangentSpace I x) : Prop :=
  ∃ α : ℝ, IsConcurrentFieldWith I M ξ α

/-- **Parallel vector field** (Section 2.4): $\nabla_X \xi = 0$ everywhere on $M$. -/
@[expose, nolint defsWithUnderscore]
def IsParallelField (ξ : Π x : M, TangentSpace I x) : Prop :=
  ∀ (x : M) (u : TangentSpace I x), leviCivitaConnection I M ξ x u = 0

/-- **Ricci-semisymmetric manifold** (equations (2.33)–(2.34)): $R \cdot \mathrm{Ric} = 0$, i.e.,
$\mathrm{Ric}(R(X, Y) Z, W) + \mathrm{Ric}(Z, R(X, Y) W) = 0$. -/
@[expose, nolint defsWithUnderscore] def IsRicciSemiSymmetric : Prop :=
  ∀ (x : M) (u v w z : TangentSpace I x),
    (leviCivitaConnection I M).ricciTensor x
        ((leviCivitaConnection I M).curvatureTensor x u v w) z +
      (leviCivitaConnection I M).ricciTensor x w
        ((leviCivitaConnection I M).curvatureTensor x u v z) = 0

theorem isRicciSemiSymmetric_def :
    IsRicciSemiSymmetric I M ↔
      ∀ (x : M) (u v w z : TangentSpace I x),
        (leviCivitaConnection I M).ricciTensor x
            ((leviCivitaConnection I M).curvatureTensor x u v w) z +
          (leviCivitaConnection I M).ricciTensor x w
            ((leviCivitaConnection I M).curvatureTensor x u v z) = 0 :=
  Iff.rfl

/-- **Generalised Ricci soliton** $(g, X)$ with parameters $(c_1, c_2, \lambda)$ (equation (3.1)):
$X$ is smooth, $X^\flat \not\equiv 0$, and
$(\mathcal{L}_X g)(Y, Z) + 2 c_1 g(X, Y) g(X, Z) = 2 c_2 \mathrm{Ric}(Y, Z) + 2 \lambda g(Y, Z)$. -/
@[expose, nolint defsWithUnderscore]
def IsGeneralisedRicciSoliton (X : Π x : M, TangentSpace I x) (c₁ c₂ lam : ℝ) : Prop :=
  CMDiff ∞ (T% X) ∧ (∃ x : M, X x ≠ 0) ∧
  ∀ (x : M) (u v : TangentSpace I x),
    lieDerivMetric I X x u v + 2 * c₁ * (inner ℝ (X x) u * inner ℝ (X x) v) =
      2 * c₂ * (leviCivitaConnection I M).ricciTensor x u v + 2 * lam * inner ℝ u v

theorem isGeneralisedRicciSoliton_def (X : Π x : M, TangentSpace I x) (c₁ c₂ lam : ℝ) :
    IsGeneralisedRicciSoliton I M X c₁ c₂ lam ↔
      CMDiff ∞ (T% X) ∧ (∃ x : M, X x ≠ 0) ∧
      ∀ (x : M) (u v : TangentSpace I x),
        lieDerivMetric I X x u v + 2 * c₁ * (inner ℝ (X x) u * inner ℝ (X x) v) =
          2 * c₂ * (leviCivitaConnection I M).ricciTensor x u v + 2 * lam * inner ℝ u v :=
  Iff.rfl

/-- **Riemann soliton** $(g, V)$ with constant $\lambda$ (equations (3.2) and (3.19)):
$V$ is smooth and $R + \frac{1}{2} \mathcal{L}_V g \odot g = \frac{\lambda}{2} g \odot g$. -/
@[expose, nolint defsWithUnderscore]
def IsRiemannSoliton (V : Π x : M, TangentSpace I x) (lam : ℝ) : Prop :=
  CMDiff ∞ (T% V) ∧
  ∀ (x : M) (u v w z : TangentSpace I x),
    2 * (leviCivitaConnection I M).riemannCurvatureTensor x u v w z +
      kulkarniNomizu (lieDerivMetric I V x).toBilinForm (innerₗ (TangentSpace I x)) u v w z =
        lam * kulkarniNomizu (innerₗ (TangentSpace I x)) (innerₗ (TangentSpace I x)) u v w z

theorem isRiemannSoliton_def (V : Π x : M, TangentSpace I x) (lam : ℝ) :
    IsRiemannSoliton I M V lam ↔
      CMDiff ∞ (T% V) ∧
      ∀ (x : M) (u v w z : TangentSpace I x),
        2 * (leviCivitaConnection I M).riemannCurvatureTensor x u v w z +
          kulkarniNomizu (lieDerivMetric I V x).toBilinForm (innerₗ (TangentSpace I x)) u v w z =
            lam * kulkarniNomizu (innerₗ (TangentSpace I x)) (innerₗ (TangentSpace I x)) u v w z :=
  Iff.rfl

/-- **$\varphi(\mathrm{Ric})$-vector field** with constant $\mu$ (equation (3.3)):
$\varphi$ is smooth and $\nabla_X \varphi = \mu Q X$ everywhere on $M$. -/
@[expose, nolint defsWithUnderscore]
def IsPhiRicciFieldWith (φ : Π x : M, TangentSpace I x) (μ : ℝ) : Prop :=
  CMDiff ∞ (T% φ) ∧
  ∀ (x : M) (u : TangentSpace I x), leviCivitaConnection I M φ x u = μ • ricciOperator I M x u

/-- **Proper $\varphi(\mathrm{Ric})$-vector field** with constant $\mu \ne 0$ (equation (3.3)). -/
@[expose, nolint defsWithUnderscore]
def IsProperPhiRicciFieldWith (φ : Π x : M, TangentSpace I x) (μ : ℝ) : Prop :=
  μ ≠ 0 ∧ IsPhiRicciFieldWith I M φ μ

/-- Existential predicate asserting that $\varphi$ is a $\varphi(\mathrm{Ric})$-vector field for
some constant $\mu \in \mathbb{R}$ (equation (3.3)). -/
@[expose, nolint defsWithUnderscore]
def IsPhiRicciField (φ : Π x : M, TangentSpace I x) : Prop :=
  ∃ μ : ℝ, IsPhiRicciFieldWith I M φ μ

variable {I M}

@[simp]
theorem isPhiRicciFieldWith_iff_inner (φ : Π x : M, TangentSpace I x) (μ : ℝ) :
    IsPhiRicciFieldWith I M φ μ ↔
      CMDiff ∞ (T% φ) ∧
      ∀ (x : M) (u v : TangentSpace I x),
        inner ℝ (leviCivitaConnection I M φ x u) v =
          μ * (leviCivitaConnection I M).ricciTensor x u v := by
  refine and_congr_right fun _ ↦ ⟨fun h x u v ↦ ?_, fun h x u ↦ ?_⟩
  · rw [h x u, real_inner_smul_left, inner_ricciOperator]
  · refine ext_inner_right ℝ fun v ↦ ?_
    rw [h x u v, real_inner_smul_left, inner_ricciOperator]

variable (I M)

/-- Predicate asserting that every integral curve of $V$ on an open interval (in the interior
of $M$) is a geodesic of $(M, g)$. -/
@[expose, nolint defsWithUnderscore]
def HasGeodesicIntegralCurves (V : Π x : M, TangentSpace I x) : Prop :=
  ∀ (γ : ℝ → M) (s : Set ℝ), IsOpen s → IsMIntegralCurveOn γ V s →
    (∀ t ∈ s, I.IsInteriorPoint (γ t)) → IsGeodesicCurveOn I γ s

variable {I M}

omit [T2Space M] in
private theorem accelerationWithin_eq_covariantDerivative_of_isMIntegralCurveOn
    {V : Π x : M, TangentSpace I x} (hV : CMDiff ∞ (T% V))
    {γ : ℝ → M} {s : Set ℝ} (hs : IsOpen s) (hγ : IsMIntegralCurveOn γ V s)
    {t : ℝ} (ht : t ∈ s) :
    accelerationWithin (leviCivitaConnection I M) γ s t =
      leviCivitaConnection I M V (γ t) (V (γ t)) := by
  have hvel : ∀ r ∈ s, curveVelocityWithin I γ s r = V (γ r) := fun r hr ↦
    curveVelocityWithin_eq_of_hasMFDerivWithinAt (hγ r hr) (hs.uniqueDiffOn r hr)
  have hEq : curveVelocityWithin I γ s =ᶠ[𝓝[s] t] fun r ↦ V (γ r) :=
    eventuallyEq_nhdsWithin_of_eqOn hvel
  have halong := alongCurveWithin_congr (leviCivitaConnection I M) γ
    (curveVelocityWithin I γ s) hEq (hvel t ht)
  have hpull := alongCurveWithin_pullback (leviCivitaConnection I M) γ V
    (hs.uniqueDiffOn t ht) (hγ t ht) ((hV (γ t)).mdifferentiableAt (by simp))
  rw [accelerationWithin_def, halong, hpull]

/-- A smooth vector field $V$ on a boundaryless manifold has geodesic integral curves if and only if
$\nabla_V V = 0$ identically. -/
theorem hasGeodesicIntegralCurves_iff_covariantDerivative_self_eq_zero
    [BoundarylessManifold I M] {V : Π x : M, TangentSpace I x} (hV : CMDiff ∞ (T% V)) :
    HasGeodesicIntegralCurves I M V ↔
      ∀ x : M, leviCivitaConnection I M V x (V x) = 0 := by
  refine ⟨fun hgeod x ↦ ?_, fun hVV γ s hs hγ hint ↦ ?_⟩
  · have hcomp : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
    set γ := maximalIntegralCurve V x
    set s := maximalIntegralCurveInterval V x
    have hs : IsOpen s := isOpen_maximalIntegralCurveInterval
    have h0 : (0 : ℝ) ∈ s := zero_mem_maximalIntegralCurveInterval ((hV x).of_le (by simp))
    have hγ : IsMIntegralCurveOn γ V s :=
      isMIntegralCurveOn_maximalIntegralCurve (hV.of_le (by simp))
    have hgeod_s : IsGeodesicCurveOn I γ s :=
      hgeod γ s hs hγ (fun _ _ ↦ BoundarylessManifold.isInteriorPoint)
    have hacc := hgeod_s.accelerationWithin_eq_zero 0 h0
    rw [accelerationWithin_eq_covariantDerivative_of_isMIntegralCurveOn hV hs hγ h0] at hacc
    have hγ0 : γ 0 = x := maximalIntegralCurve_zero
    rwa [hγ0] at hacc
  · refine ⟨hs.uniqueDiffOn, ?_, fun t ht ↦ ?_⟩
    · exact contMDiffOn_succ_of_isMIntegralCurveOn 1 hs.uniqueDiffOn hγ hint
        (fun r _ ↦ (hV (γ r)).of_le (by simp))
    · rw [accelerationWithin_eq_covariantDerivative_of_isMIntegralCurveOn hV hs hγ ht]
      exact hVV (γ t)

end Definitions

namespace ExtendedQuasiEinsteinForm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  (h : ExtendedQuasiEinsteinForm I M)

/-- Associated $1$-form $A(X) = g(X, U)$ (equation (2.2)). -/
@[expose, nolint defsWithUnderscore] def A (x : M) : TangentSpace I x →L[ℝ] ℝ :=
  (innerSL ℝ (h.U x)).comp (ContinuousLinearMap.id ℝ _)

/-- Associated $1$-form $B(X) = g(X, V)$ (equation (2.2)). -/
@[expose, nolint defsWithUnderscore] def B (x : M) : TangentSpace I x →L[ℝ] ℝ :=
  (innerSL ℝ (h.V x)).comp (ContinuousLinearMap.id ℝ _)

/-- Associated $1$-form $D(X) = g(X, T)$ (equation (2.2)). -/
@[expose, nolint defsWithUnderscore] def D (x : M) : TangentSpace I x →L[ℝ] ℝ :=
  (innerSL ℝ (h.T x)).comp (ContinuousLinearMap.id ℝ _)

@[simp]
theorem A_apply (x : M) (u : TangentSpace I x) : h.A x u = inner ℝ u (h.U x) := by
  simp [A, real_inner_comm]

@[simp]
theorem B_apply (x : M) (u : TangentSpace I x) : h.B x u = inner ℝ u (h.V x) := by
  simp [B, real_inner_comm]

@[simp]
theorem D_apply (x : M) (u : TangentSpace I x) : h.D x u = inner ℝ u (h.T x) := by
  simp [D, real_inner_comm]

theorem A_U (x : M) : h.A x (h.U x) = 1 := by rw [A_apply, h.inner_U_U]

theorem B_V (x : M) : h.B x (h.V x) = 1 := by rw [B_apply, h.inner_V_V]

theorem D_T (x : M) : h.D x (h.T x) = 1 := by rw [D_apply, h.inner_T_T]

/-- Orthonormality contractions $A(V) = A(T) = B(U) = B(T) = D(U) = D(V) = 0$ (equation (2.10)). -/
theorem A_V (x : M) : h.A x (h.V x) = 0 := by
  rw [A_apply, real_inner_comm, h.inner_U_V]

theorem A_T (x : M) : h.A x (h.T x) = 0 := by
  rw [A_apply, real_inner_comm, h.inner_U_T]

theorem B_U (x : M) : h.B x (h.U x) = 0 := by
  rw [B_apply, h.inner_U_V]

theorem B_T (x : M) : h.B x (h.T x) = 0 := by
  rw [B_apply, real_inner_comm, h.inner_V_T]

theorem D_U (x : M) : h.D x (h.U x) = 0 := by
  rw [D_apply, h.inner_U_T]

theorem D_V (x : M) : h.D x (h.V x) = 0 := by
  rw [D_apply, h.inner_V_T]

/-- Equation (2.11): $\mathrm{Ric}(X, U) = (a + b) A(X)$. -/
theorem ricci_apply_U (x : M) (u : TangentSpace I x) :
    (leviCivitaConnection I M).ricciTensor x u (h.U x) = (h.a x + h.b x) * h.A x u := by
  rw [h.ricci_eq, h.inner_U_U, h.inner_U_V, h.inner_U_T, h.A_apply]
  ring

/-- Equation (2.12): $\mathrm{Ric}(X, V) = a B(X) + c D(X)$. -/
theorem ricci_apply_V (x : M) (u : TangentSpace I x) :
    (leviCivitaConnection I M).ricciTensor x u (h.V x) = h.a x * h.B x u + h.c x * h.D x u := by
  rw [h.ricci_eq, real_inner_comm (h.U x) (h.V x), h.inner_U_V, h.inner_V_V, h.inner_V_T,
    h.B_apply, h.D_apply]
  ring

/-- Equation (2.13): $\mathrm{Ric}(X, T) = a D(X) + c B(X)$. -/
theorem ricci_apply_T (x : M) (u : TangentSpace I x) :
    (leviCivitaConnection I M).ricciTensor x u (h.T x) = h.a x * h.D x u + h.c x * h.B x u := by
  rw [h.ricci_eq, real_inner_comm (h.U x) (h.T x), h.inner_U_T,
    real_inner_comm (h.V x) (h.T x), h.inner_V_T, h.inner_T_T, h.B_apply, h.D_apply]
  ring

/-- Equation (2.14a): $\mathrm{Ric}(U, U) = a + b$. -/
theorem ricci_U_U (x : M) :
    (leviCivitaConnection I M).ricciTensor x (h.U x) (h.U x) = h.a x + h.b x := by
  rw [h.ricci_apply_U, h.A_U, mul_one]

/-- Equation (2.14b): $\mathrm{Ric}(V, V) = a$. -/
theorem ricci_V_V (x : M) :
    (leviCivitaConnection I M).ricciTensor x (h.V x) (h.V x) = h.a x := by
  rw [h.ricci_apply_V, h.B_V, h.D_V, mul_one, mul_zero, add_zero]

/-- Equation (2.14c): $\mathrm{Ric}(T, T) = a$. -/
theorem ricci_T_T (x : M) :
    (leviCivitaConnection I M).ricciTensor x (h.T x) (h.T x) = h.a x := by
  rw [h.ricci_apply_T, h.D_T, h.B_T, mul_one, mul_zero, add_zero]

/-- Equation (2.15a): $\mathrm{Ric}(U, V) = 0$. -/
theorem ricci_U_V (x : M) :
    (leviCivitaConnection I M).ricciTensor x (h.U x) (h.V x) = 0 := by
  rw [h.ricci_apply_V, h.B_U, h.D_U, mul_zero, mul_zero, add_zero]

/-- Equation (2.15b): $\mathrm{Ric}(U, T) = 0$. -/
theorem ricci_U_T (x : M) :
    (leviCivitaConnection I M).ricciTensor x (h.U x) (h.T x) = 0 := by
  rw [h.ricci_apply_T, h.D_U, h.B_U, mul_zero, mul_zero, add_zero]

/-- Equation (2.15c): $\mathrm{Ric}(T, V) = c$. -/
theorem ricci_T_V (x : M) :
    (leviCivitaConnection I M).ricciTensor x (h.T x) (h.V x) = h.c x := by
  rw [h.ricci_apply_V, h.B_T, h.D_T, mul_zero, mul_one, zero_add]

/-- Symmetry companion of equation (2.15c): $\mathrm{Ric}(V, T) = c$. -/
theorem ricci_V_T (x : M) :
    (leviCivitaConnection I M).ricciTensor x (h.V x) (h.T x) = h.c x := by
  rw [h.ricci_apply_T, h.D_V, h.B_V, mul_zero, mul_one, zero_add]

/-- Ricci operator action on $U$: $Q U = (a + b) U$. -/
@[simp]
theorem ricciOperator_U (x : M) :
    ricciOperator I M x (h.U x) = (h.a x + h.b x) • h.U x := by
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [inner_ricciOperator, real_inner_smul_left,
    IsMetricCompatible.ricciTensor_comm (leviCivitaConnection I M)
      (isMetricCompatible_leviCivitaConnection (I := I) (M := M))
      (torsion_leviCivitaConnection_eq_zero (I := I) (M := M)) x (h.U x) v,
    h.ricci_apply_U x v, h.A_apply x v, real_inner_comm]

/-- Ricci operator action on $V$: $Q V = a V + c T$. -/
@[simp]
theorem ricciOperator_V (x : M) :
    ricciOperator I M x (h.V x) = h.a x • h.V x + h.c x • h.T x := by
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [inner_ricciOperator, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    IsMetricCompatible.ricciTensor_comm (leviCivitaConnection I M)
      (isMetricCompatible_leviCivitaConnection (I := I) (M := M))
      (torsion_leviCivitaConnection_eq_zero (I := I) (M := M)) x (h.V x) v,
    h.ricci_apply_V x v, h.B_apply x v, h.D_apply x v,
    real_inner_comm v (h.V x), real_inner_comm v (h.T x)]

/-- Ricci operator action on $T$: $Q T = a T + c V$. -/
@[simp]
theorem ricciOperator_T (x : M) :
    ricciOperator I M x (h.T x) = h.a x • h.T x + h.c x • h.V x := by
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [inner_ricciOperator, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    IsMetricCompatible.ricciTensor_comm (leviCivitaConnection I M)
      (isMetricCompatible_leviCivitaConnection (I := I) (M := M))
      (torsion_leviCivitaConnection_eq_zero (I := I) (M := M)) x (h.T x) v,
    h.ricci_apply_T x v, h.D_apply x v, h.B_apply x v,
    real_inner_comm v (h.T x), real_inner_comm v (h.V x)]

/-- Equation (2.16): scalar curvature $r = n a + b$. -/
theorem scalarCurvature_eq (x : M) :
    (leviCivitaConnection I M).scalarCurvature x =
      (Module.finrank ℝ (TangentSpace I x) : ℝ) * h.a x + h.b x := by
  let bOnb := stdOrthonormalBasis ℝ (TangentSpace I x)
  rw [(leviCivitaConnection I M).scalarCurvature_eq_sum x bOnb]
  simp_rw [h.ricci_eq, Finset.sum_add_distrib, ← Finset.mul_sum]
  have htrace : ∑ i, inner ℝ (bOnb i) (bOnb i) = (Module.finrank ℝ (TangentSpace I x) : ℝ) := by
    simp only [orthonormal_iff_ite.mp bOnb.orthonormal, ↓reduceIte, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hnormU : ∑ i, inner ℝ (bOnb i) (h.U x) * inner ℝ (bOnb i) (h.U x) = 1 := by
    simpa only [sq] using
      (bOnb.sum_sq_inner_right (h.U x)).trans (by rw [← real_inner_self_eq_norm_sq, h.inner_U_U])
  have hinnerVT : ∑ i, (inner ℝ (bOnb i) (h.V x) * inner ℝ (bOnb i) (h.T x) +
      inner ℝ (bOnb i) (h.T x) * inner ℝ (bOnb i) (h.V x)) = 0 := by
    rw [Finset.sum_add_distrib]
    have h1 : ∑ i, inner ℝ (bOnb i) (h.V x) * inner ℝ (bOnb i) (h.T x) = 0 := by
      simpa only [real_inner_comm (bOnb _)] using
        (bOnb.sum_inner_mul_inner (h.V x) (h.T x)).trans (h.inner_V_T x)
    have h2 : ∑ i, inner ℝ (bOnb i) (h.T x) * inner ℝ (bOnb i) (h.V x) = 0 := by
      simpa only [real_inner_comm (bOnb _)] using
        (bOnb.sum_inner_mul_inner (h.T x) (h.V x)).trans
          (by rw [real_inner_comm, h.inner_V_T x])
    rw [h1, h2, add_zero]
  rw [htrace, hnormU, hinnerVT]
  ring

/-- Smoothness of the associated scalar $a = \mathrm{Ric}(V, V)$. -/
theorem contMDiff_a : ContMDiff I 𝓘(ℝ) ∞ h.a := by
  intro x
  have ha : h.a = fun y ↦ (leviCivitaConnection I M).ricciTensor y (h.V y) (h.V y) :=
    funext fun y ↦ (h.ricci_V_V y).symm
  rw [ha]
  exact (leviCivitaConnection I M).contMDiffAt_ricciTensor_apply (h.smooth_V x) (h.smooth_V x)

/-- Smoothness of the associated scalar $b = \mathrm{Ric}(U, U) - a$. -/
theorem contMDiff_b : ContMDiff I 𝓘(ℝ) ∞ h.b := by
  intro x
  have hb : h.b = fun y ↦ (leviCivitaConnection I M).ricciTensor y (h.U y) (h.U y) - h.a y :=
    funext fun y ↦ by rw [h.ricci_U_U y]; ring
  rw [hb]
  exact ((leviCivitaConnection I M).contMDiffAt_ricciTensor_apply (h.smooth_U x) (h.smooth_U x)).sub
    (h.contMDiff_a x)

/-- Smoothness of the associated scalar $c = \mathrm{Ric}(T, V)$. -/
theorem contMDiff_c : ContMDiff I 𝓘(ℝ) ∞ h.c := by
  intro x
  have hc : h.c = fun y ↦ (leviCivitaConnection I M).ricciTensor y (h.T y) (h.V y) :=
    funext fun y ↦ (h.ricci_T_V y).symm
  rw [hc]
  exact (leviCivitaConnection I M).contMDiffAt_ricciTensor_apply (h.smooth_T x) (h.smooth_V x)

/-- Orthonormal frame of the three generators $(U_x, V_x, T_x)$ at $x \in M$. -/
@[expose, nolint defsWithUnderscore] def generatorFrame (x : M) : Fin 3 → TangentSpace I x
  | 0 => h.U x
  | 1 => h.V x
  | 2 => h.T x

theorem orthonormal_generatorFrame (x : M) : Orthonormal ℝ (h.generatorFrame x) := by
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [generatorFrame, h.inner_U_U, h.inner_V_V, h.inner_T_T,
      h.inner_U_V, h.inner_U_T, h.inner_V_T, real_inner_comm] <;> norm_num

include h in
/-- Since $U_x, V_x, T_x$ are orthonormal in $T_x M$, every tangent space has dimension at
least $3$. -/
theorem three_le_finrank (x : M) : 3 ≤ Module.finrank ℝ (TangentSpace I x) := by
  have hli : LinearIndependent ℝ (h.generatorFrame x) :=
    (h.orthonormal_generatorFrame x).linearIndependent
  simpa only [Fintype.card_fin] using hli.fintype_card_le_finrank

end ExtendedQuasiEinsteinForm

namespace ExtendedQuasiEinstein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  (h : ExtendedQuasiEinstein I M)

include h in
/-- When $M$ is nonempty, $\dim M \ge 3$ automatically from the orthonormal generators $U, V, T$. -/
theorem three_le_finrank_of_nonempty [Nonempty M] : 3 ≤ Module.finrank ℝ E := by
  obtain ⟨x⟩ := ‹Nonempty M›
  exact h.toExtendedQuasiEinsteinForm.three_le_finrank x

include h in
/-- Since $\mathrm{Ric}_x(T_x, V_x) = c(x) \ne 0$, the Ricci tensor is nonvanishing at every
point. -/
theorem ricciTensor_ne_zero (x : M) : (leviCivitaConnection I M).ricciTensor x ≠ 0 := by
  intro h0
  have hTV := h.toExtendedQuasiEinsteinForm.ricci_T_V x
  rw [h0, LinearMap.zero_apply, LinearMap.zero_apply] at hTV
  exact h.c_ne_zero x hTV.symm

include h in
/-- Since $\mathrm{Ric}_x \ne 0$, the Riemann curvature tensor is nonvanishing at every point, so
every extended quasi-Einstein manifold is automatically non-flat. -/
theorem curvatureTensor_ne_zero (x : M) :
    (leviCivitaConnection I M).curvatureTensor x ≠ 0 := by
  intro h0
  exact h.ricciTensor_ne_zero x
    ((leviCivitaConnection I M).ricciTensor_eq_zero_of_curvatureTensor_eq_zero x h0)

end ExtendedQuasiEinstein

end Papers.arxiv_2209_11921
