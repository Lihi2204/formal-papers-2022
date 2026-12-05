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

public import Papers.arxiv_2212_02862.SubmanifoldConn

import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Coordinate.Frame
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Musical
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Statistical Submanifolds: Second Fundamental Form, Shape Operator, Gauss and Weingarten Formulas

Second fundamental form `σ`, normal connection `D`, shape operator `A`, Gauss and Weingarten
formulas, `Takano:lemma:4`, `Takano:cor:1`, dual involutions `(σ*)* = σ`, `(A*)* = A`,
`(D*)* = D`, `(∇*)* = ∇`, normality-preserving connection duality for `D`/`D*`, smoothness, and
totally geodesic submanifolds (`main.tex:249–273`).
-/

public section

noncomputable section

namespace Papers.arxiv_2212_02862

open Bundle CovariantDerivative FiberBundle Manifold TauCeti.Manifold VectorField
open scoped ContDiff Manifold Topology

section GaussWeingarten

variable {E_M : Type*} [NormedAddCommGroup E_M] [NormedSpace ℝ E_M] [FiniteDimensional ℝ E_M]
  {H_M : Type*} [TopologicalSpace H_M] {I : ModelWithCorners ℝ E_M H_M}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H_M M] [IsManifold I ∞ M]
  {E_N : Type*} [NormedAddCommGroup E_N] [NormedSpace ℝ E_N] [FiniteDimensional ℝ E_N]
  {H_N : Type*} [TopologicalSpace H_N] {J : ModelWithCorners ℝ E_N H_N}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H_N N] [IsManifold J ∞ N]

/-! ### 1. Second Fundamental Form `σ` and Gauss Formula -/

private lemma normalProj_pullback_mfderiv_eq
    (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
    (ι : C^∞⟮I, M; J, N⟯) (hinj : ∀ x : M, Function.Injective (mfderiv I J ι x))
    (covN : CovariantDerivative J E_N (fun y : N ↦ TangentSpace J y))
    {Y : Π x : M, TangentSpace I x} {x : M} (hY : MDiffAt (T% Y) x)
    (u : TangentSpace I x) :
    let e := trivializationAt E_M (TangentSpace I) x
    let b := Module.finBasis ℝ E_M
    normalProj gN ι hinj x ((covN.pullback I ι)
        (fun y : M ↦ (mfderiv I J ι y (Y y) :
          ((ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y)) x u) =
      ∑ i : Fin (Module.finrank ℝ E_M),
        b.coord i (e.continuousLinearMapAt ℝ x (Y x)) •
          normalProj gN ι hinj x ((covN.pullback I ι)
            (fun y : M ↦ (mfderiv I J ι y (e.localFrame b i y) :
              ((ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y)) x u) := by
  have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold I (1 + 1) M := IsManifold.of_le (n := ∞) (by simp)
  have : ContMDiffVectorBundle 1 E_M (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  let e := trivializationAt E_M (TangentSpace I) x
  let b := Module.finBasis ℝ E_M
  let pb := covN.pullback I ι
  have hxM : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt E_M (TangentSpace I) x
  let fr (i : Fin (Module.finrank ℝ E_M)) : Π y : M, TangentSpace I y := e.localFrame b i
  have hfr (i : Fin (Module.finrank ℝ E_M)) : MDiffAt (T% (fr i)) x :=
    ((e.contMDiffOn_localFrame_baseSet 1 b i).mdifferentiableOn one_ne_zero).mdifferentiableAt
      (e.open_baseSet.mem_nhds hxM)
  let dfr (i : Fin (Module.finrank ℝ E_M)) :
      Π y : M, ((ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y :=
    fun y ↦ mfderiv I J ι y (fr i y)
  have hdfr (i : Fin (Module.finrank ℝ E_M)) :
      MDifferentiableAt I (I.prod 𝓘(ℝ, E_N))
        (fun y ↦ TotalSpace.mk' E_N
          (E := (ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y (dfr i y)) x :=
    mdifferentiableAt_mfderiv_comp ι (hfr i)
  let c (i : Fin (Module.finrank ℝ E_M)) (y : M) : ℝ :=
    b.coord i (e.continuousLinearMapAt ℝ y (Y y))
  have hc (i : Fin (Module.finrank ℝ E_M)) : MDiffAt (c i) x := by
    have hclm : MDiffAt (fun y ↦ e.continuousLinearMapAt ℝ y (Y y)) x := by
      refine (((mdifferentiableAt_section (IB := I) (F := E_M)
          (s := Y)).mp hY).congr_of_eventuallyEq ?_)
      filter_upwards [e.open_baseSet.mem_nhds hxM] with y hy
      exact e.continuousLinearMapAt_apply_of_mem ℝ hy (Y y)
    exact (LinearMap.toContinuousLinearMap (b.coord i)).mdifferentiableAt.comp x hclm
  have hY_ev : ∀ᶠ y in 𝓝 x, Y y = (∑ i, c i • fr i) y := by
    filter_upwards [e.open_baseSet.mem_nhds hxM] with y hy
    simp only [Finset.sum_apply]
    exact b.eq_sum_repr_continuousLinearMapAt_smul_localFrame (e := e) hy (Y y)
  let dY : Π y : M, ((ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y :=
    fun y ↦ mfderiv I J ι y (Y y)
  have hdY : MDifferentiableAt I (I.prod 𝓘(ℝ, E_N))
      (fun y ↦ TotalSpace.mk' E_N
        (E := (ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y (dY y)) x :=
    mdifferentiableAt_mfderiv_comp ι hY
  have hdY_ev : ∀ᶠ y in 𝓝 x, dY y = (∑ i, c i • dfr i) y := by
    filter_upwards [hY_ev] with y hy
    have h1 : mfderiv I J ι y (Y y) = mfderiv I J ι y (∑ i, c i y • fr i y) := by
      rw [hy, Finset.sum_apply]; rfl
    have h2 : (mfderiv I J ι y (∑ i, c i y • fr i y) :
        ((ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y) =
        ∑ i, c i y • dfr i y := by
      rw [map_sum]
      simp only [map_smul]; rfl
    change (dY y : TangentSpace J (ι y)) = ((∑ i, c i • dfr i) y : TangentSpace J (ι y))
    rw [Finset.sum_apply]
    exact h1.trans h2
  have hterm (i) := (hc i).smul_section (hdfr i)
  have hsum : MDifferentiableAt I (I.prod 𝓘(ℝ, E_N))
      (fun y ↦ TotalSpace.mk' E_N
        (E := (ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y
        ((∑ i, c i • dfr i) y)) x := by
    simpa [Finset.sum_apply] using MDifferentiableAt.sum_section (s := Finset.univ)
      fun i _ ↦ hterm i
  have h0 := congrArg (fun L : TangentSpace I x →L[ℝ]
      ((ι : M → N) *ᵖ (TangentSpace J : N → Type _)) x ↦ (L u : TangentSpace J (ι x)))
    (pb.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hdY hsum Filter.univ_mem hdY_ev)
  rw [TauCeti.Manifold.covariantDerivative_sum pb.isCovariantDerivativeOnUniv (Set.mem_univ x)
      fun i _ ↦ hterm i] at h0
  let fi (i : Fin (Module.finrank ℝ E_M)) : TangentSpace J (ι x) := pb (c i • dfr i) x u
  have hsumu : ((∑ i, pb (c i • dfr i) x) u : TangentSpace J (ι x)) = ∑ i, fi i := by
    rw [FunLike.coe_sum, Finset.sum_apply]; rfl
  change (pb dY x u : TangentSpace J (ι x)) =
    ((∑ i, pb (c i • dfr i) x) u : TangentSpace J (ι x)) at h0
  rw [h0, hsumu, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hleb := congrArg (fun L : TangentSpace I x →L[ℝ]
      ((ι : M → N) *ᵖ (TangentSpace J : N → Type _)) x ↦ L u)
    (pb.isCovariantDerivativeOnUniv.leibniz (hdfr i) (hc i) (Set.mem_univ x))
  rw [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply] at hleb
  let u1 : TangentSpace J (ι x) := pb (dfr i) x u
  let u2 : TangentSpace J (ι x) := mfderiv I J ι x (fr i x)
  change (pb (c i • dfr i) x u : TangentSpace J (ι x)) =
    c i x • u1 + mvfderiv I (c i) x u • u2 at hleb
  change normalProj gN ι hinj x (pb (c i • dfr i) x u) = c i x • normalProj gN ι hinj x u1
  rw [hleb, map_add, map_smul, map_smul, show u2 = mfderiv I J ι x (fr i x) from rfl,
    normalProj_mfderiv, smul_zero, add_zero]

/-- Second fundamental form `σ(X, Y) = (∇~_X (dι(Y)))^⊥` of an immersed submanifold `M` in
`(N, gN, covN)`. -/
def secondFundForm (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
    (ι : C^∞⟮I, M; J, N⟯) (hinj : ∀ x : M, Function.Injective (mfderiv I J ι x))
    (covN : CovariantDerivative J E_N (fun y : N ↦ TangentSpace J y)) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace J (ι x) :=
  let eval (u v : TangentSpace I x) : TangentSpace J (ι x) :=
    normalProj gN ι hinj x ((covN.pullback I ι)
      (fun y : M ↦ (mfderiv I J ι y (FiberBundle.extend E_M v y) :
        ((ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y)) x u)
  let heval (v : TangentSpace I x) (u : TangentSpace I x) :
      eval u v = ∑ i : Fin (Module.finrank ℝ E_M),
        (Module.finBasis ℝ E_M).coord i
          ((trivializationAt E_M (TangentSpace I) x).continuousLinearMapAt ℝ x v) •
          normalProj gN ι hinj x ((covN.pullback I ι)
            (fun y : M ↦ (mfderiv I J ι y ((trivializationAt E_M (TangentSpace I) x).localFrame
              (Module.finBasis ℝ E_M) i y) :
              ((ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y)) x u) := by
    have h := normalProj_pullback_mfderiv_eq gN ι hinj covN
      (FiberBundle.mdifferentiableAt_extend I E_M v) u
    simpa only [FiberBundle.extend_apply_self] using h
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ LinearMap.toContinuousLinearMap
        { toFun := fun v ↦ eval u v
          map_add' := fun v₁ v₂ ↦ by
            rw [heval (v₁ + v₂) u, heval v₁ u, heval v₂ u, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [map_add, map_add, add_smul]
          map_smul' := fun r v ↦ by
            rw [heval (r • v) u, heval v u, Finset.smul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [map_smul, map_smul, smul_assoc]; rfl }
      map_add' := fun u₁ u₂ ↦ by
        ext v
        let s : Π y : M, ((ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y :=
          fun y ↦ mfderiv I J ι y (FiberBundle.extend E_M v y)
        let a : TangentSpace J (ι x) := (covN.pullback I ι) s x u₁
        let b : TangentSpace J (ι x) := (covN.pullback I ι) s x u₂
        have hadd : ((covN.pullback I ι) s x (u₁ + u₂) : TangentSpace J (ι x)) = a + b :=
          map_add ((covN.pullback I ι) s x) u₁ u₂
        change normalProj gN ι hinj x ((covN.pullback I ι) s x (u₁ + u₂)) =
          normalProj gN ι hinj x a + normalProj gN ι hinj x b
        rw [hadd, map_add]
      map_smul' := fun r u ↦ by
        ext v
        let s : Π y : M, ((ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y :=
          fun y ↦ mfderiv I J ι y (FiberBundle.extend E_M v y)
        let a : TangentSpace J (ι x) := (covN.pullback I ι) s x u
        have hsmul : ((covN.pullback I ι) s x (r • u) : TangentSpace J (ι x)) = r • a :=
          map_smul ((covN.pullback I ι) s x) r u
        change normalProj gN ι hinj x ((covN.pullback I ι) s x (r • u)) =
          r • normalProj gN ι hinj x a
        rw [hsmul, map_smul] }

/-- Pointwise evaluation of `secondFundForm` using `FiberBundle.extend`. -/
theorem secondFundForm_def
    (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
    (ι : C^∞⟮I, M; J, N⟯) (hinj : ∀ x : M, Function.Injective (mfderiv I J ι x))
    (covN : CovariantDerivative J E_N (fun y : N ↦ TangentSpace J y))
    (x : M) (u v : TangentSpace I x) :
    secondFundForm gN ι hinj covN x u v =
      normalProj gN ι hinj x ((covN.pullback I ι)
        (fun y : M ↦ (mfderiv I J ι y (FiberBundle.extend E_M v y) :
          ((ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y)) x u) := by
  rw [secondFundForm]; rfl

/-- Evaluation of `secondFundForm` on any differentiable vector field `Y`:
`σ(u, Y_x) = ((ι^* ∇~)_u (dι(Y)))^⊥`. -/
theorem secondFundForm_apply_eq
    (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
    (ι : C^∞⟮I, M; J, N⟯) (hinj : ∀ x : M, Function.Injective (mfderiv I J ι x))
    (covN : CovariantDerivative J E_N (fun y : N ↦ TangentSpace J y))
    {Y : Π x : M, TangentSpace I x} {x : M} (hY : MDiffAt (T% Y) x)
    (u : TangentSpace I x) :
    secondFundForm gN ι hinj covN x u (Y x) =
      normalProj gN ι hinj x ((covN.pullback I ι)
        (fun y : M ↦ (mfderiv I J ι y (Y y) :
          ((ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y)) x u) := by
  have h1 := normalProj_pullback_mfderiv_eq gN ι hinj covN hY u
  have h2 := normalProj_pullback_mfderiv_eq gN ι hinj covN
    (FiberBundle.mdifferentiableAt_extend I E_M (Y x)) u
  rw [FiberBundle.extend_apply_self] at h2
  rw [secondFundForm_def, h1, h2]

/-- Every value of `secondFundForm` is a normal vector (`σ(u, v) ∈ (T_x M)^⊥`). -/
theorem isNormalVector_secondFundForm
    (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
    (ι : C^∞⟮I, M; J, N⟯) (hinj : ∀ x : M, Function.Injective (mfderiv I J ι x))
    (covN : CovariantDerivative J E_N (fun y : N ↦ TangentSpace J y))
    (x : M) (u v : TangentSpace I x) :
    IsNormalVector gN ι x (secondFundForm gN ι hinj covN x u v) := by
  rw [secondFundForm_def]
  exact isNormalVector_normalProj gN ι hinj x _

/-- Tangential projection of `secondFundForm` vanishes. -/
@[simp]
theorem tanProj_secondFundForm
    (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
    (ι : C^∞⟮I, M; J, N⟯) (hinj : ∀ x : M, Function.Injective (mfderiv I J ι x))
    (covN : CovariantDerivative J E_N (fun y : N ↦ TangentSpace J y))
    (x : M) (u v : TangentSpace I x) :
    tanProj gN ι hinj x (secondFundForm gN ι hinj covN x u v) = 0 :=
  (isNormalVector_secondFundForm gN ι hinj covN x u v).tanProj_eq_zero

/-- Orthogonality of `secondFundForm` with pushed-forward tangent vectors. -/
@[simp]
theorem inner_mfderiv_secondFundForm
    (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
    (ι : C^∞⟮I, M; J, N⟯) (hinj : ∀ x : M, Function.Injective (mfderiv I J ι x))
    (covN : CovariantDerivative J E_N (fun y : N ↦ TangentSpace J y))
    (x : M) (w u v : TangentSpace I x) :
    gN.inner (ι x) (mfderiv I J ι x w) (secondFundForm gN ι hinj covN x u v) = 0 :=
  (isNormalVector_secondFundForm gN ι hinj covN x u v).inner_mfderiv_eq_zero w

/-- **Gauss formula** (`main.tex:251, 253`): for any differentiable tangent vector field `Y`,
`∇~_X (dι(Y)) = dι(∇_X Y) + σ(X, Y)`. -/
theorem gaussFormula
    (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
    (ι : C^∞⟮I, M; J, N⟯) (hinj : ∀ x : M, Function.Injective (mfderiv I J ι x))
    (covN : CovariantDerivative J E_N (fun y : N ↦ TangentSpace J y))
    {Y : Π x : M, TangentSpace I x} {x : M} (hY : MDiffAt (T% Y) x)
    (u : TangentSpace I x) :
    ((covN.pullback I ι)
        (fun y : M ↦ (mfderiv I J ι y (Y y) :
          ((ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y)) x u : TangentSpace J (ι x)) =
      mfderiv I J ι x (inducedCov gN ι hinj covN Y x u) +
        secondFundForm gN ι hinj covN x u (Y x) := by
  rw [inducedCov_apply, secondFundForm_apply_eq gN ι hinj covN hY u]
  exact (mfderiv_tanProj_add_normalProj gN ι hinj x _).symm

/-- **Symmetry of the second fundamental form** (`main.tex:256`): when `covN` is torsion-free,
`σ(X, Y) = σ(Y, X)`. -/
theorem secondFundForm_comm
    (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
    (ι : C^∞⟮I, M; J, N⟯) (hinj : ∀ x : M, Function.Injective (mfderiv I J ι x))
    {covN : CovariantDerivative J E_N (fun y : N ↦ TangentSpace J y)}
    (htor : covN.IsTorsionFree) (x : M) (u v : TangentSpace I x) :
    secondFundForm gN ι hinj covN x u v = secondFundForm gN ι hinj covN x v u := by
  let U : Π y : M, TangentSpace I y := FiberBundle.extend E_M u
  let V : Π y : M, TangentSpace I y := FiberBundle.extend E_M v
  have hU : MDiffAt (T% U) x := FiberBundle.mdifferentiableAt_extend I E_M u
  have hV : MDiffAt (T% V) x := FiberBundle.mdifferentiableAt_extend I E_M v
  have hu : U x = u := FiberBundle.extend_apply_self E_M u
  have hv : V x = v := FiberBundle.extend_apply_self E_M v
  let dU : Π y : M, ((ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y :=
    fun y ↦ mfderiv I J ι y (U y)
  let dV : Π y : M, ((ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y :=
    fun y ↦ mfderiv I J ι y (V y)
  let a : TangentSpace J (ι x) := (covN.pullback I ι) dV x (U x)
  let b : TangentSpace J (ι x) := (covN.pullback I ι) dU x (V x)
  have h1 : secondFundForm gN ι hinj covN x u v = normalProj gN ι hinj x a := by
    rw [← hu, ← hv]; exact secondFundForm_apply_eq gN ι hinj covN hV (U x)
  have h2 : secondFundForm gN ι hinj covN x v u = normalProj gN ι hinj x b := by
    rw [← hu, ← hv]; exact secondFundForm_apply_eq gN ι hinj covN hU (V x)
  have hsub : a - b = mfderiv I J ι x (mlieBracket I U V x) :=
    pullback_mfderiv_sub_comm ι htor hU hV
  rw [h1, h2, ← sub_eq_zero, ← map_sub, hsub, normalProj_mfderiv]

/-- Smoothness of `x ↦ σ_x(X x, Y x)` for smooth vector fields `X, Y`. -/
theorem contMDiff_secondFundForm_apply [T2Space M] [T2Space N]
    (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
    (ι : C^∞⟮I, M; J, N⟯) (hinj : ∀ x : M, Function.Injective (mfderiv I J ι x))
    (covN : CovariantDerivative J E_N (fun y : N ↦ TangentSpace J y))
    [ContMDiffCovariantDerivative covN ∞]
    {X Y : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) :
    ContMDiff I (I.prod 𝓘(ℝ, E_N)) ∞
      (fun x : M ↦ TotalSpace.mk' E_N
        (E := (ι : M → N) *ᵖ (TangentSpace J : N → Type _)) x
        (secondFundForm gN ι hinj covN x (X x) (Y x))) := by
  let pb := covN.pullback I ι
  have hdY := contMDiff_mfderiv_comp_section ι hY
  have hpb : ContMDiff I (I.prod 𝓘(ℝ, E_M →L[ℝ] E_N)) ∞
      (fun x ↦ TotalSpace.mk' (E_M →L[ℝ] E_N)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ]
          ((ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y) x
        (pb (fun y ↦ mfderiv I J ι y (Y y)) x)) :=
    contMDiffOn_univ.mp <|
      (ContMDiffCovariantDerivative.contMDiff (k := ∞)).contMDiff (contMDiffOn_univ.mpr hdY)
  have hsec := contMDiff_normalProj_apply gN ι hinj (hpb.clm_bundle_apply hX)
  exact hsec.congr fun x ↦ congrArg
    (TotalSpace.mk' E_N (E := (ι : M → N) *ᵖ (TangentSpace J : N → Type _)) x)
    (secondFundForm_apply_eq gN ι hinj covN ((hY x).mdifferentiableAt (by simp)) (X x))

/-- `secondFundForm` is a smooth bilinear bundle section `TM →L TM →L ι *ᵖ TN`. -/
theorem contMDiff_secondFundForm [T2Space M] [T2Space N]
    (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
    (ι : C^∞⟮I, M; J, N⟯) (hinj : ∀ x : M, Function.Injective (mfderiv I J ι x))
    (covN : CovariantDerivative J E_N (fun y : N ↦ TangentSpace J y))
    [ContMDiffCovariantDerivative covN ∞] :
    ContMDiff I (I.prod 𝓘(ℝ, E_M →L[ℝ] E_M →L[ℝ] E_N)) ∞
      (fun x : M ↦ TotalSpace.mk' (E_M →L[ℝ] E_M →L[ℝ] E_N)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ]
          ((ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y) x
        (secondFundForm gN ι hinj covN x)) := by
  refine (TauCeti.Manifold.contMDiff_hom_iff (I := I) (F := E_M) (V := TangentSpace I)
    (G := E_M →L[ℝ] E_N)
    (W := fun y : M ↦ TangentSpace I y →L[ℝ] ((ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y)
    (fun x ↦ secondFundForm gN ι hinj covN x)).2 fun X hX ↦ ?_
  exact (TauCeti.Manifold.contMDiff_hom_iff (I := I) (F := E_M) (V := TangentSpace I)
    (G := E_N) (W := (ι : M → N) *ᵖ (TangentSpace J : N → Type _))
    (fun x ↦ secondFundForm gN ι hinj covN x (X x))).2 fun Y hY ↦
      contMDiff_secondFundForm_apply gN ι hinj covN hX hY

/-! ### 2. Shape Operator `A`, `Takano:lemma:4`, `Takano:cor:1`, Normal Connection `D`,
Weingarten -/

/-- Shape operator `A_V X` (`main.tex:252, 262`), defined as the `gM`-musical adjoint of `σ*(X, ·)`
against `V`, i.e., `g(A_V X, Y) = g~(σ*(X, Y), V)`. -/
def shapeOp (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
    (ι : C^∞⟮I, M; J, N⟯) (hinj : ∀ x : M, Function.Injective (mfderiv I J ι x))
    (covN : CovariantDerivative J E_N (fun y : N ↦ TangentSpace J y)) (x : M) :
    TangentSpace J (ι x) →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x :=
  let gM := inducedMetric gN ι hinj
  let covN' := gN.toNondegenerateMetric.conjugateConnection covN
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ LinearMap.toContinuousLinearMap
        { toFun := fun u ↦ gM.toNondegenerateMetric.sharp x
            ((gN.inner (ι x) v).comp (secondFundForm gN ι hinj covN' x u))
          map_add' := fun u₁ u₂ ↦ by
            rw [← map_add]; congr 1; ext w; simp
          map_smul' := fun r u ↦ by
            rw [← map_smul]; congr 1; ext w; simp }
      map_add' := fun v₁ v₂ ↦ by
        ext u
        change gM.toNondegenerateMetric.sharp x
            ((gN.inner (ι x) (v₁ + v₂)).comp (secondFundForm gN ι hinj covN' x u)) =
          gM.toNondegenerateMetric.sharp x
              ((gN.inner (ι x) v₁).comp (secondFundForm gN ι hinj covN' x u)) +
            gM.toNondegenerateMetric.sharp x
              ((gN.inner (ι x) v₂).comp (secondFundForm gN ι hinj covN' x u))
        rw [← map_add]; congr 1; ext w
        simp [map_add]
      map_smul' := fun r v ↦ by
        ext u
        change gM.toNondegenerateMetric.sharp x
            ((gN.inner (ι x) (r • v)).comp (secondFundForm gN ι hinj covN' x u)) =
          r • gM.toNondegenerateMetric.sharp x
            ((gN.inner (ι x) v).comp (secondFundForm gN ι hinj covN' x u))
        rw [← map_smul]; congr 1; ext w
        simp }

/-- Definitional evaluation formula for `shapeOp`. -/
theorem shapeOp_apply
    (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
    (ι : C^∞⟮I, M; J, N⟯) (hinj : ∀ x : M, Function.Injective (mfderiv I J ι x))
    (covN : CovariantDerivative J E_N (fun y : N ↦ TangentSpace J y))
    (x : M) (v : TangentSpace J (ι x)) (u : TangentSpace I x) :
    shapeOp gN ι hinj covN x v u =
      (inducedMetric gN ι hinj).toNondegenerateMetric.sharp x
        ((gN.inner (ι x) v).comp
          (secondFundForm gN ι hinj (gN.toNondegenerateMetric.conjugateConnection covN) x u)) := by
  rw [shapeOp]; rfl

/-- `Takano:lemma:4` (second equation, `main.tex:262`):
`g~(σ*(X, Y), V) = g(Y, A_V X)`. -/
theorem inner_secondFundForm_dual_eq_shapeOp
    (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
    (ι : C^∞⟮I, M; J, N⟯) (hinj : ∀ x : M, Function.Injective (mfderiv I J ι x))
    (covN : CovariantDerivative J E_N (fun y : N ↦ TangentSpace J y))
    (x : M) (u w : TangentSpace I x) (v : TangentSpace J (ι x)) :
    gN.inner (ι x) (secondFundForm gN ι hinj
        (gN.toNondegenerateMetric.conjugateConnection covN) x u w) v =
      (inducedMetric gN ι hinj).inner x w (shapeOp gN ι hinj covN x v u) := by
  have h := (inducedMetric gN ι hinj).toNondegenerateMetric.apply_apply_sharp x
    ((gN.inner (ι x) v).comp (secondFundForm gN ι hinj
      (gN.toNondegenerateMetric.conjugateConnection covN) x u)) w
  rw [ContMDiffRiemannianMetric.toNondegenerateMetric_apply] at h
  rw [shapeOp_apply, h]
  exact gN.symm (ι x) _ _

/-- `Takano:lemma:4` (first equation, `main.tex:261`):
`g~(σ(X, Y), V) = g(Y, A*_V X)`. -/
theorem inner_secondFundForm_eq_shapeOp_dual
    (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
    (ι : C^∞⟮I, M; J, N⟯) (hinj : ∀ x : M, Function.Injective (mfderiv I J ι x))
    (covN : CovariantDerivative J E_N (fun y : N ↦ TangentSpace J y))
    (x : M) (u w : TangentSpace I x) (v : TangentSpace J (ι x)) :
    gN.inner (ι x) (secondFundForm gN ι hinj covN x u w) v =
      (inducedMetric gN ι hinj).inner x w
        (shapeOp gN ι hinj (gN.toNondegenerateMetric.conjugateConnection covN) x v u) := by
  have h := inner_secondFundForm_dual_eq_shapeOp gN ι hinj
    (gN.toNondegenerateMetric.conjugateConnection covN) x u w v
  rwa [gN.toNondegenerateMetric.conjugateConnection_conjugateConnection] at h

/-- `Takano:lemma:4` vanishing equivalence (`main.tex:264`):
`σ* = 0 ↔ A = 0`. -/
theorem secondFundForm_dual_eq_zero_iff_shapeOp_eq_zero
    (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
    (ι : C^∞⟮I, M; J, N⟯) (hinj : ∀ x : M, Function.Injective (mfderiv I J ι x))
    (covN : CovariantDerivative J E_N (fun y : N ↦ TangentSpace J y)) :
    (∀ x, secondFundForm gN ι hinj (gN.toNondegenerateMetric.conjugateConnection covN) x = 0) ↔
      ∀ x, shapeOp gN ι hinj covN x = 0 := by
  constructor
  · intro h x; ext v u
    simp only [shapeOp_apply, h x, zero_apply, ContinuousLinearMap.comp_zero]
    exact map_zero _
  · intro h x; ext u w
    rw [← sub_eq_zero]
    refine (gN.toNondegenerateMetric.nondegenerate (ι x)).1 _ fun v ↦ ?_
    change (gN.toNondegenerateMetric (ι x)) (secondFundForm gN ι hinj
        (gN.toNondegenerateMetric.conjugateConnection covN) x u w - 0) v = 0
    rw [ContMDiffRiemannianMetric.toNondegenerateMetric_apply, sub_zero,
      inner_secondFundForm_dual_eq_shapeOp, h x, zero_apply, zero_apply, map_zero]

/-- `Takano:lemma:4` vanishing equivalence (`main.tex:264`):
`σ = 0 ↔ A* = 0`. -/
theorem secondFundForm_eq_zero_iff_shapeOp_dual_eq_zero
    (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
    (ι : C^∞⟮I, M; J, N⟯) (hinj : ∀ x : M, Function.Injective (mfderiv I J ι x))
    (covN : CovariantDerivative J E_N (fun y : N ↦ TangentSpace J y)) :
    (∀ x, secondFundForm gN ι hinj covN x = 0) ↔
      ∀ x, shapeOp gN ι hinj (gN.toNondegenerateMetric.conjugateConnection covN) x = 0 := by
  have h := secondFundForm_dual_eq_zero_iff_shapeOp_eq_zero gN ι hinj
    (gN.toNondegenerateMetric.conjugateConnection covN)
  rwa [gN.toNondegenerateMetric.conjugateConnection_conjugateConnection] at h

/-- `Takano:cor:1` (`main.tex:266–272`): when `covN*` is torsion-free, `A_V` is self-adjoint with
respect to `g`. -/
theorem shapeOp_self_adjoint
    (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
    (ι : C^∞⟮I, M; J, N⟯) (hinj : ∀ x : M, Function.Injective (mfderiv I J ι x))
    {covN : CovariantDerivative J E_N (fun y : N ↦ TangentSpace J y)}
    (htorDual : (gN.toNondegenerateMetric.conjugateConnection covN).IsTorsionFree)
    (x : M) (v : TangentSpace J (ι x)) (u w : TangentSpace I x) :
    (inducedMetric gN ι hinj).inner x (shapeOp gN ι hinj covN x v u) w =
      (inducedMetric gN ι hinj).inner x u (shapeOp gN ι hinj covN x v w) := by
  rw [(inducedMetric gN ι hinj).symm x _ w, ← inner_secondFundForm_dual_eq_shapeOp,
    secondFundForm_comm gN ι hinj htorDual x u w, inner_secondFundForm_dual_eq_shapeOp]

/-- `Takano:cor:1` (`main.tex:266–272`): when `covN` is torsion-free, `A*_V` is self-adjoint with
respect to `g`. -/
theorem shapeOp_dual_self_adjoint
    (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
    (ι : C^∞⟮I, M; J, N⟯) (hinj : ∀ x : M, Function.Injective (mfderiv I J ι x))
    {covN : CovariantDerivative J E_N (fun y : N ↦ TangentSpace J y)}
    (htor : covN.IsTorsionFree)
    (x : M) (v : TangentSpace J (ι x)) (u w : TangentSpace I x) :
    (inducedMetric gN ι hinj).inner x
        (shapeOp gN ι hinj (gN.toNondegenerateMetric.conjugateConnection covN) x v u) w =
      (inducedMetric gN ι hinj).inner x u
        (shapeOp gN ι hinj (gN.toNondegenerateMetric.conjugateConnection covN) x v w) := by
  refine shapeOp_self_adjoint gN ι hinj ?_ x v u w
  rwa [gN.toNondegenerateMetric.conjugateConnection_conjugateConnection]

/-- Smoothness of `x ↦ A_{V x} (X x)` for smooth `V` and `X`. -/
theorem contMDiff_shapeOp_apply [T2Space M] [T2Space N]
    (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
    (ι : C^∞⟮I, M; J, N⟯) (hinj : ∀ x : M, Function.Injective (mfderiv I J ι x))
    (covN : CovariantDerivative J E_N (fun y : N ↦ TangentSpace J y))
    [ContMDiffCovariantDerivative covN ∞]
    {V : Π x : M, TangentSpace J (ι x)}
    (hV : ContMDiff I (I.prod 𝓘(ℝ, E_N)) ∞
      (fun x : M ↦ TotalSpace.mk' E_N
        (E := (ι : M → N) *ᵖ (TangentSpace J : N → Type _)) x (V x)))
    {X : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) :
    CMDiff ∞ (T% fun x ↦ shapeOp gN ι hinj covN x (V x) (X x)) := by
  let gM := inducedMetric gN ι hinj
  let covN' := gN.toNondegenerateMetric.conjugateConnection covN
  let Φ : ∀ x : M, TangentSpace I x →L[ℝ] ℝ := fun x ↦
    (gN.inner (ι x) (V x)).comp (secondFundForm gN ι hinj covN' x (X x))
  have hΦ : ContMDiff I (I.prod 𝓘(ℝ, E_M →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (E_M →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x (Φ x)) := by
    refine (TauCeti.Manifold.contMDiff_hom_iff (I := I) (F := E_M) (V := TangentSpace I)
      (G := ℝ) (W := Bundle.Trivial M ℝ)
      (fun x ↦ (Φ x : TangentSpace I x →L[ℝ] Bundle.Trivial M ℝ x))).2 fun W hW ↦ ?_
    have hVlift : ContMDiff I (J.prod 𝓘(ℝ, E_N)) ∞
        (fun x ↦ TotalSpace.mk' E_N (E := TangentSpace J) (ι x) (V x)) :=
      (Bundle.Pullback.contMDiff_lift ι ι.contMDiff).comp hV
    have hS : ContMDiff I (J.prod 𝓘(ℝ, E_N)) ∞
        (fun x ↦ TotalSpace.mk' E_N (E := TangentSpace J) (ι x)
          (secondFundForm gN ι hinj covN' x (X x) (W x))) :=
      (Bundle.Pullback.contMDiff_lift ι ι.contMDiff).comp
        (contMDiff_secondFundForm_apply gN ι hinj covN' hX hW)
    have hgN : ∀ x : M, ContMDiffAt I (J.prod 𝓘(ℝ, E_N →L[ℝ] E_N →L[ℝ] ℝ)) ∞
        (fun y ↦ TotalSpace.mk' (E_N →L[ℝ] E_N →L[ℝ] ℝ)
          (E := fun z ↦ TangentSpace J z →L[ℝ] TangentSpace J z →L[ℝ] ℝ)
          (ι y) (gN.inner (ι y))) x :=
      fun x ↦ (gN.contMDiff (ι x)).comp x ι.contMDiff.contMDiffAt
    intro x; rw [contMDiffAt_totalSpace_iff]; refine ⟨contMDiffAt_id, ?_⟩
    have hpair : ContMDiffAt I 𝓘(ℝ) ∞
        (fun y ↦ gN.inner (ι y) (V y) (secondFundForm gN ι hinj covN' y (X y) (W y))) x := by
      have h1 := ContMDiffAt.clm_bundle_apply₂ (F₃ := ℝ) (E₃ := fun _ : N ↦ ℝ)
        (hgN x) (hVlift x) (hS x)
      simpa using (contMDiffAt_totalSpace_iff.mp h1).2
    exact hpair.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ rfl)
  exact (gM.toNondegenerateMetric.contMDiff_sharp le_rfl hΦ).congr fun x ↦
    congrArg (TotalSpace.mk' E_M x) (shapeOp_apply gN ι hinj covN x (V x) (X x)).symm

/-- Smoothness of `shapeOp` as a bundle morphism `ι *ᵖ TN →L End(TM)`. -/
theorem contMDiff_shapeOp [T2Space M] [T2Space N]
    (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
    (ι : C^∞⟮I, M; J, N⟯) (hinj : ∀ x : M, Function.Injective (mfderiv I J ι x))
    (covN : CovariantDerivative J E_N (fun y : N ↦ TangentSpace J y))
    [ContMDiffCovariantDerivative covN ∞] :
    ContMDiff I (I.prod 𝓘(ℝ, E_N →L[ℝ] E_M →L[ℝ] E_M)) ∞
      (fun x : M ↦ TotalSpace.mk' (E_N →L[ℝ] E_M →L[ℝ] E_M)
        (E := fun y : M ↦ ((ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y →L[ℝ]
          TangentSpace I y →L[ℝ] TangentSpace I y) x
        (shapeOp gN ι hinj covN x)) := by
  refine (TauCeti.Manifold.contMDiff_hom_iff (I := I) (F := E_N)
    (V := (ι : M → N) *ᵖ (TangentSpace J : N → Type _)) (G := E_M →L[ℝ] E_M)
    (W := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y)
    (shapeOp gN ι hinj covN)).2 fun V hV ↦ ?_
  exact (TauCeti.Manifold.contMDiff_hom_iff (I := I) (F := E_M) (V := TangentSpace I)
    (G := E_M) (W := TangentSpace I) (fun x ↦ shapeOp gN ι hinj covN x (V x))).2 fun X hX ↦
      contMDiff_shapeOp_apply gN ι hinj covN hV hX

/-- Normal connection `D` on sections along `ι`: `D_X V = ((ι^* ∇~)_X V)^⊥`. -/
def normalCov (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
    (ι : C^∞⟮I, M; J, N⟯) (hinj : ∀ x : M, Function.Injective (mfderiv I J ι x))
    (covN : CovariantDerivative J E_N (fun y : N ↦ TangentSpace J y))
    (V : Π x : M, TangentSpace J (ι x)) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace J (ι x) :=
  let V' : Π y : M, ((ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y := V
  (normalProj gN ι hinj x).comp ((covN.pullback I ι) V' x)

/-- Pointwise evaluation of `normalCov`. -/
theorem normalCov_apply
    (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
    (ι : C^∞⟮I, M; J, N⟯) (hinj : ∀ x : M, Function.Injective (mfderiv I J ι x))
    (covN : CovariantDerivative J E_N (fun y : N ↦ TangentSpace J y))
    (V : Π x : M, TangentSpace J (ι x)) (x : M) (u : TangentSpace I x) :
    normalCov gN ι hinj covN V x u =
      normalProj gN ι hinj x ((covN.pullback I ι)
        (V : Π y : M, ((ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y) x u) := by
  rw [normalCov]; rfl

/-- `normalCov` always takes values in normal vectors. -/
theorem isNormalVector_normalCov
    (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
    (ι : C^∞⟮I, M; J, N⟯) (hinj : ∀ x : M, Function.Injective (mfderiv I J ι x))
    (covN : CovariantDerivative J E_N (fun y : N ↦ TangentSpace J y))
    (V : Π x : M, TangentSpace J (ι x)) (x : M) (u : TangentSpace I x) :
    IsNormalVector gN ι x (normalCov gN ι hinj covN V x u) := by
  rw [normalCov_apply]
  exact isNormalVector_normalProj gN ι hinj x _

/-- Additivity of `normalCov` on differentiable sections. -/
theorem normalCov_add
    (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
    (ι : C^∞⟮I, M; J, N⟯) (hinj : ∀ x : M, Function.Injective (mfderiv I J ι x))
    (covN : CovariantDerivative J E_N (fun y : N ↦ TangentSpace J y))
    {V W : Π x : M, TangentSpace J (ι x)} {x : M}
    (hV : MDifferentiableAt I (I.prod 𝓘(ℝ, E_N))
      (fun y ↦ TotalSpace.mk' E_N
        (E := (ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y (V y)) x)
    (hW : MDifferentiableAt I (I.prod 𝓘(ℝ, E_N))
      (fun y ↦ TotalSpace.mk' E_N
        (E := (ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y (W y)) x)
    (u : TangentSpace I x) :
    normalCov gN ι hinj covN (V + W) x u =
      normalCov gN ι hinj covN V x u + normalCov gN ι hinj covN W x u := by
  simp only [normalCov_apply]
  let V' : Π y : M, ((ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y := V
  let W' : Π y : M, ((ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y := W
  let a : TangentSpace J (ι x) := (covN.pullback I ι) V' x u
  let b : TangentSpace J (ι x) := (covN.pullback I ι) W' x u
  have hab : ((covN.pullback I ι) (V' + W') x u : TangentSpace J (ι x)) = a + b := by
    rw [(covN.pullback I ι).isCovariantDerivativeOnUniv.add hV hW (Set.mem_univ x)]
    rfl
  change normalProj gN ι hinj x ((covN.pullback I ι) (V' + W') x u) =
    normalProj gN ι hinj x a + normalProj gN ι hinj x b
  rw [hab, map_add]

/-- Leibniz rule for `normalCov` on any differentiable section (general form). -/
theorem normalCov_leibniz_general
    (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
    (ι : C^∞⟮I, M; J, N⟯) (hinj : ∀ x : M, Function.Injective (mfderiv I J ι x))
    (covN : CovariantDerivative J E_N (fun y : N ↦ TangentSpace J y))
    {V : Π x : M, TangentSpace J (ι x)} {f : M → ℝ} {x : M}
    (hV : MDifferentiableAt I (I.prod 𝓘(ℝ, E_N))
      (fun y ↦ TotalSpace.mk' E_N
        (E := (ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y (V y)) x)
    (hf : MDiffAt f x) (u : TangentSpace I x) :
    normalCov gN ι hinj covN (f • V) x u =
      f x • normalCov gN ι hinj covN V x u +
        mvfderiv I f x u • normalProj gN ι hinj x (V x) := by
  simp only [normalCov_apply]
  let V' : Π y : M, ((ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y := V
  let a : TangentSpace J (ι x) := (covN.pullback I ι) V' x u
  let b : TangentSpace J (ι x) := V x
  have hab : ((covN.pullback I ι) (f • V') x u : TangentSpace J (ι x)) =
      f x • a + mvfderiv I f x u • b := by
    rw [(covN.pullback I ι).isCovariantDerivativeOnUniv.leibniz hV hf (Set.mem_univ x)]
    rfl
  change normalProj gN ι hinj x ((covN.pullback I ι) (f • V') x u) =
    f x • normalProj gN ι hinj x a + mvfderiv I f x u • normalProj gN ι hinj x b
  rw [hab, map_add, map_smul, map_smul]

/-- Leibniz rule for `normalCov` on a normal vector field `V`. -/
theorem normalCov_smul
    (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
    (ι : C^∞⟮I, M; J, N⟯) (hinj : ∀ x : M, Function.Injective (mfderiv I J ι x))
    (covN : CovariantDerivative J E_N (fun y : N ↦ TangentSpace J y))
    {V : Π x : M, TangentSpace J (ι x)} {f : M → ℝ} {x : M}
    (hV : MDifferentiableAt I (I.prod 𝓘(ℝ, E_N))
      (fun y ↦ TotalSpace.mk' E_N
        (E := (ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y (V y)) x)
    (hf : MDiffAt f x) (hVn : IsNormalVector gN ι x (V x)) (u : TangentSpace I x) :
    normalCov gN ι hinj covN (f • V) x u =
      f x • normalCov gN ι hinj covN V x u + mvfderiv I f x u • V x := by
  rw [normalCov_leibniz_general gN ι hinj covN hV hf u, hVn.normalProj_eq_self]

/-- Congruence of `normalCov` on locally equal differentiable sections. -/
theorem normalCov_congr_of_eventuallyEq
    (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
    (ι : C^∞⟮I, M; J, N⟯) (hinj : ∀ x : M, Function.Injective (mfderiv I J ι x))
    (covN : CovariantDerivative J E_N (fun y : N ↦ TangentSpace J y))
    {V W : Π x : M, TangentSpace J (ι x)} {x : M}
    (hV : MDifferentiableAt I (I.prod 𝓘(ℝ, E_N))
      (fun y ↦ TotalSpace.mk' E_N
        (E := (ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y (V y)) x)
    (hW : MDifferentiableAt I (I.prod 𝓘(ℝ, E_N))
      (fun y ↦ TotalSpace.mk' E_N
        (E := (ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y (W y)) x)
    (heq : V =ᶠ[𝓝 x] W) :
    normalCov gN ι hinj covN V x = normalCov gN ι hinj covN W x := by
  let V' : Π y : M, ((ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y := V
  let W' : Π y : M, ((ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y := W
  have heq' : V' =ᶠ[𝓝 x] W' := heq
  ext u
  change normalProj gN ι hinj x ((covN.pullback I ι) V' x u) =
    normalProj gN ι hinj x ((covN.pullback I ι) W' x u)
  rw [(covN.pullback I ι).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    hV hW Filter.univ_mem heq']

/-- Smoothness of `x ↦ D_{X x} V` for smooth `V` and `X`. -/
theorem contMDiff_normalCov_apply [T2Space M] [T2Space N]
    (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
    (ι : C^∞⟮I, M; J, N⟯) (hinj : ∀ x : M, Function.Injective (mfderiv I J ι x))
    (covN : CovariantDerivative J E_N (fun y : N ↦ TangentSpace J y))
    [ContMDiffCovariantDerivative covN ∞]
    {V : Π x : M, TangentSpace J (ι x)}
    (hV : ContMDiff I (I.prod 𝓘(ℝ, E_N)) ∞
      (fun x : M ↦ TotalSpace.mk' E_N
        (E := (ι : M → N) *ᵖ (TangentSpace J : N → Type _)) x (V x)))
    {X : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) :
    ContMDiff I (I.prod 𝓘(ℝ, E_N)) ∞
      (fun x : M ↦ TotalSpace.mk' E_N
        (E := (ι : M → N) *ᵖ (TangentSpace J : N → Type _)) x
        (normalCov gN ι hinj covN V x (X x))) := by
  let pb := covN.pullback I ι
  let V' : Π y : M, ((ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y := V
  have hpb : ContMDiff I (I.prod 𝓘(ℝ, E_M →L[ℝ] E_N)) ∞
      (fun x ↦ TotalSpace.mk' (E_M →L[ℝ] E_N)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ]
          ((ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y) x
        (pb V' x)) :=
    contMDiffOn_univ.mp <|
      (ContMDiffCovariantDerivative.contMDiff (k := ∞)).contMDiff (contMDiffOn_univ.mpr hV)
  exact (contMDiff_normalProj_apply gN ι hinj (hpb.clm_bundle_apply hX)).congr fun x ↦
    congrArg (TotalSpace.mk' E_N (E := (ι : M → N) *ᵖ (TangentSpace J : N → Type _)) x)
      (normalCov_apply gN ι hinj covN V x (X x)).symm

/-- Smoothness of `D V` as a section of `TM →L ι *ᵖ TN`. -/
theorem contMDiff_normalCov [T2Space M] [T2Space N]
    (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
    (ι : C^∞⟮I, M; J, N⟯) (hinj : ∀ x : M, Function.Injective (mfderiv I J ι x))
    (covN : CovariantDerivative J E_N (fun y : N ↦ TangentSpace J y))
    [ContMDiffCovariantDerivative covN ∞]
    {V : Π x : M, TangentSpace J (ι x)}
    (hV : ContMDiff I (I.prod 𝓘(ℝ, E_N)) ∞
      (fun x : M ↦ TotalSpace.mk' E_N
        (E := (ι : M → N) *ᵖ (TangentSpace J : N → Type _)) x (V x))) :
    ContMDiff I (I.prod 𝓘(ℝ, E_M →L[ℝ] E_N)) ∞
      (fun x : M ↦ TotalSpace.mk' (E_M →L[ℝ] E_N)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ]
          ((ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y) x
        (normalCov gN ι hinj covN V x)) :=
  (TauCeti.Manifold.contMDiff_hom_iff (I := I) (F := E_M) (V := TangentSpace I)
    (G := E_N) (W := (ι : M → N) *ᵖ (TangentSpace J : N → Type _))
    (normalCov gN ι hinj covN V)).2 fun _ hX ↦
      contMDiff_normalCov_apply gN ι hinj covN hV hX

/-- Duality of the normal connections `D` and `D*` (`main.tex:256`):
`X(g~(U, V)) = g~(D_X U, V) + g~(U, D*_X V)` for differentiable sections `U, V` normal at `x`. -/
theorem mvfderiv_inner_normal
    (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
    (ι : C^∞⟮I, M; J, N⟯) (hinj : ∀ x : M, Function.Injective (mfderiv I J ι x))
    (covN : CovariantDerivative J E_N (fun y : N ↦ TangentSpace J y))
    {U V : Π x : M, TangentSpace J (ι x)} {x : M}
    (hU : MDifferentiableAt I (I.prod 𝓘(ℝ, E_N))
      (fun y ↦ TotalSpace.mk' E_N
        (E := (ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y (U y)) x)
    (hV : MDifferentiableAt I (I.prod 𝓘(ℝ, E_N))
      (fun y ↦ TotalSpace.mk' E_N
        (E := (ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y (V y)) x)
    (hUn : IsNormalVector gN ι x (U x)) (hVn : IsNormalVector gN ι x (V x))
    (u : TangentSpace I x) :
    mvfderiv I (fun y ↦ gN.inner (ι y) (U y) (V y)) x u =
      gN.inner (ι x) (normalCov gN ι hinj covN U x u) (V x) +
        gN.inner (ι x) (U x)
          (normalCov gN ι hinj (gN.toNondegenerateMetric.conjugateConnection covN) V x u) := by
  let U' : Π y : M, ((ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y := U
  let V' : Π y : M, ((ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y := V
  rw [mvfderiv_inner_pullback gN ι covN (σ := U') (τ := V') hU hV u,
    normalCov_apply, normalCov_apply]
  let pU : TangentSpace J (ι x) := (covN.pullback I ι) U' x u
  let pV : TangentSpace J (ι x) :=
    ((gN.toNondegenerateMetric.conjugateConnection covN).pullback I ι) V' x u
  change gN.inner (ι x) pU (V x) + gN.inner (ι x) (U x) pV =
    gN.inner (ι x) (normalProj gN ι hinj x pU) (V x) +
      gN.inner (ι x) (U x) (normalProj gN ι hinj x pV)
  conv_lhs =>
    rw [← mfderiv_tanProj_add_normalProj gN ι hinj x pU,
      ← mfderiv_tanProj_add_normalProj gN ι hinj x pV, map_add, add_apply, map_add,
      hVn.inner_mfderiv_eq_zero, zero_add,
      gN.symm (ι x) (U x) (mfderiv I J ι x (tanProj gN ι hinj x pV)),
      hUn.inner_mfderiv_eq_zero, zero_add]

/-- Tangential part of the Weingarten formula: `(∇~_X V)^⊤ = -A_V X`. -/
theorem tanProj_pullback_normal_eq_neg_shapeOp
    (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
    (ι : C^∞⟮I, M; J, N⟯) (hinj : ∀ x : M, Function.Injective (mfderiv I J ι x))
    (covN : CovariantDerivative J E_N (fun y : N ↦ TangentSpace J y))
    {V : Π x : M, TangentSpace J (ι x)} {x : M}
    (hV : MDifferentiableAt I (I.prod 𝓘(ℝ, E_N))
      (fun y ↦ TotalSpace.mk' E_N
        (E := (ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y (V y)) x)
    (hVn : ∀ᶠ y in 𝓝 x, IsNormalVector gN ι y (V y))
    (u : TangentSpace I x) :
    tanProj gN ι hinj x ((covN.pullback I ι)
        (V : Π y : M, ((ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y) x u) =
      -shapeOp gN ι hinj covN x (V x) u := by
  let gM := inducedMetric gN ι hinj
  let covN' := gN.toNondegenerateMetric.conjugateConnection covN
  let V' : Π y : M, ((ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y := V
  let pV : TangentSpace J (ι x) := (covN.pullback I ι) V' x u
  rw [eq_neg_iff_add_eq_zero]
  refine (gM.toNondegenerateMetric.nondegenerate x).2 _ fun w ↦ ?_
  change (gM.toNondegenerateMetric x) w
    (tanProj gN ι hinj x pV + shapeOp gN ι hinj covN x (V x) u) = 0
  rw [ContMDiffRiemannianMetric.toNondegenerateMetric_apply, map_add,
    inner_inducedMetric_tanProj_right, ← inner_secondFundForm_dual_eq_shapeOp]
  let W : Π y : M, TangentSpace I y := FiberBundle.extend E_M w
  let dW : Π y : M, ((ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y :=
    fun y ↦ mfderiv I J ι y (W y)
  have hW : MDiffAt (T% W) x := FiberBundle.mdifferentiableAt_extend I E_M w
  have hdW : MDifferentiableAt I (I.prod 𝓘(ℝ, E_N))
      (fun y ↦ TotalSpace.mk' E_N
        (E := (ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y (dW y)) x :=
    mdifferentiableAt_mfderiv_comp ι hW
  have hzero : (fun y ↦ gN.inner (ι y) (dW y) (V y)) =ᶠ[𝓝 x] 0 := by
    filter_upwards [hVn] with y hy
    exact hy.inner_mfderiv_eq_zero (W y)
  have hderiv : mvfderiv I (fun y ↦ gN.inner (ι y) (dW y) (V y)) x u = 0 := by
    rw [hzero.mvfderiv_eq]; simp
  rw [mvfderiv_inner_pullback gN ι covN' (σ := dW) (τ := V') hdW hV u,
    gN.toNondegenerateMetric.conjugateConnection_conjugateConnection] at hderiv
  have hVx : IsNormalVector gN ι x (V x) := hVn.self_of_nhds
  let pdW : TangentSpace J (ι x) := (covN'.pullback I ι) dW x u
  let dwx : TangentSpace J (ι x) := dW x
  have hdwx : dwx = mfderiv I J ι x w := by
    dsimp only [dwx, dW, W]; rw [FiberBundle.extend_apply_self]
  change gN.inner (ι x) pdW (V x) + gN.inner (ι x) dwx pV = 0 at hderiv
  have hgauss : pdW =
      mfderiv I J ι x (inducedCov gN ι hinj covN' W x u) +
        secondFundForm gN ι hinj covN' x u (W x) :=
    gaussFormula gN ι hinj covN' hW u
  have hWx : W x = w := FiberBundle.extend_apply_self E_M w
  rw [hgauss, hdwx, map_add, add_apply, hVx.inner_mfderiv_eq_zero, zero_add, hWx] at hderiv
  linarith

/-- **Weingarten formula** (`main.tex:252, 254`): for any differentiable normal vector field `V`,
`∇~_X V = -dι(A_V X) + D_X V`. -/
theorem weingartenFormula
    (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
    (ι : C^∞⟮I, M; J, N⟯) (hinj : ∀ x : M, Function.Injective (mfderiv I J ι x))
    (covN : CovariantDerivative J E_N (fun y : N ↦ TangentSpace J y))
    {V : Π x : M, TangentSpace J (ι x)} {x : M}
    (hV : MDifferentiableAt I (I.prod 𝓘(ℝ, E_N))
      (fun y ↦ TotalSpace.mk' E_N
        (E := (ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y (V y)) x)
    (hVn : ∀ᶠ y in 𝓝 x, IsNormalVector gN ι y (V y))
    (u : TangentSpace I x) :
    ((covN.pullback I ι)
        (V : Π y : M, ((ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y) x u :
          TangentSpace J (ι x)) =
      -mfderiv I J ι x (shapeOp gN ι hinj covN x (V x) u) +
        normalCov gN ι hinj covN V x u := by
  let V' : Π y : M, ((ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y := V
  let pV : TangentSpace J (ι x) := (covN.pullback I ι) V' x u
  change pV = -mfderiv I J ι x (shapeOp gN ι hinj covN x (V x) u) + normalCov gN ι hinj covN V x u
  rw [← mfderiv_tanProj_add_normalProj gN ι hinj x pV,
    tanProj_pullback_normal_eq_neg_shapeOp gN ι hinj covN hV hVn u, map_neg, normalCov_apply]

/-! ### 3. Biduality Involutions and Totally Geodesic Submanifolds -/

/-- `(∇*)* = ∇` (`main.tex:256`). -/
theorem inducedCov_conjugate_conjugate
    (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
    (ι : C^∞⟮I, M; J, N⟯) (hinj : ∀ x : M, Function.Injective (mfderiv I J ι x))
    (covN : CovariantDerivative J E_N (fun y : N ↦ TangentSpace J y)) :
    inducedCov gN ι hinj (gN.toNondegenerateMetric.conjugateConnection
        (gN.toNondegenerateMetric.conjugateConnection covN)) =
      inducedCov gN ι hinj covN := by
  rw [gN.toNondegenerateMetric.conjugateConnection_conjugateConnection]

/-- `(σ*)* = σ` (`main.tex:256`). -/
theorem secondFundForm_conjugate_conjugate
    (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
    (ι : C^∞⟮I, M; J, N⟯) (hinj : ∀ x : M, Function.Injective (mfderiv I J ι x))
    (covN : CovariantDerivative J E_N (fun y : N ↦ TangentSpace J y)) :
    secondFundForm gN ι hinj (gN.toNondegenerateMetric.conjugateConnection
        (gN.toNondegenerateMetric.conjugateConnection covN)) =
      secondFundForm gN ι hinj covN := by
  rw [gN.toNondegenerateMetric.conjugateConnection_conjugateConnection]

/-- `(A*)* = A` (`main.tex:256`). -/
theorem shapeOp_conjugate_conjugate
    (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
    (ι : C^∞⟮I, M; J, N⟯) (hinj : ∀ x : M, Function.Injective (mfderiv I J ι x))
    (covN : CovariantDerivative J E_N (fun y : N ↦ TangentSpace J y)) :
    shapeOp gN ι hinj (gN.toNondegenerateMetric.conjugateConnection
        (gN.toNondegenerateMetric.conjugateConnection covN)) =
      shapeOp gN ι hinj covN := by
  rw [gN.toNondegenerateMetric.conjugateConnection_conjugateConnection]

/-- `(D*)* = D` (`main.tex:256`). -/
theorem normalCov_conjugate_conjugate
    (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
    (ι : C^∞⟮I, M; J, N⟯) (hinj : ∀ x : M, Function.Injective (mfderiv I J ι x))
    (covN : CovariantDerivative J E_N (fun y : N ↦ TangentSpace J y)) :
    normalCov gN ι hinj (gN.toNondegenerateMetric.conjugateConnection
        (gN.toNondegenerateMetric.conjugateConnection covN)) =
      normalCov gN ι hinj covN := by
  rw [gN.toNondegenerateMetric.conjugateConnection_conjugateConnection]

/-- A submanifold `M` is totally geodesic with respect to `covN` (`main.tex:256–257`) when its
second fundamental form `σ` vanishes identically. -/
def IsTotallyGeodesic
    (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
    (ι : C^∞⟮I, M; J, N⟯) (hinj : ∀ x : M, Function.Injective (mfderiv I J ι x))
    (covN : CovariantDerivative J E_N (fun y : N ↦ TangentSpace J y)) : Prop :=
  ∀ x : M, secondFundForm gN ι hinj covN x = 0

/-- Characterization of `IsTotallyGeodesic`. -/
@[simp]
theorem isTotallyGeodesic_iff
    (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
    (ι : C^∞⟮I, M; J, N⟯) (hinj : ∀ x : M, Function.Injective (mfderiv I J ι x))
    (covN : CovariantDerivative J E_N (fun y : N ↦ TangentSpace J y)) :
    IsTotallyGeodesic gN ι hinj covN ↔ ∀ x : M, secondFundForm gN ι hinj covN x = 0 := by
  rw [IsTotallyGeodesic]

/-- `M` is totally geodesic with respect to `covN` iff `A* = 0`. -/
theorem isTotallyGeodesic_iff_shapeOp_dual_eq_zero
    (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
    (ι : C^∞⟮I, M; J, N⟯) (hinj : ∀ x : M, Function.Injective (mfderiv I J ι x))
    (covN : CovariantDerivative J E_N (fun y : N ↦ TangentSpace J y)) :
    IsTotallyGeodesic gN ι hinj covN ↔
      ∀ x : M, shapeOp gN ι hinj (gN.toNondegenerateMetric.conjugateConnection covN) x = 0 := by
  rw [isTotallyGeodesic_iff]
  exact secondFundForm_eq_zero_iff_shapeOp_dual_eq_zero gN ι hinj covN

end GaussWeingarten

end Papers.arxiv_2212_02862

end
