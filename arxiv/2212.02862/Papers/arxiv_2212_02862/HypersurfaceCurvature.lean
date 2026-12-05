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

public import Papers.arxiv_2212_02862.HypersurfaceDecomp
public import Papers.arxiv_2212_02862.SubmanifoldCurvatureEqs

import PaperLib.Geometry.Riemannian.PullbackConnection
import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.Geometry.Manifold.Riemannian.Section
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Hypersurface Curvature Equations, Condition `(o)`, and Total Geodesicity

Section 5 curvature results (`main.tex:916–1010`) for tangential hypersurfaces of locally
product-like statistical manifolds:

- Normal curvature `R^⊥(X, Y) N = (dκ)(X, Y) • N`, Weingarten identity
  `A_{\widetilde{\nabla}_X N} Y = A_{D_X N} Y`, and the curvature propositions (`main.tex:918–947`,
  `prop.new:Takano` `main.tex:951–965`, `main.tex:968–974`).
- Condition `(o)` tangential hypersurface equations `(Tk:1)`–`(Tk:4)` (`main.tex:976–993`),
  where `tk_1_repaired` repairs `main.tex:979` (`R(X, Y) Z` instead of `R(X, Y)(φ Z)`).
- Theorem `main.tex:1006–1010`: sharp flatness theorem `thm_1006_sharp` / `thm_1006_sharp_flat`
  under `2 ≤ Module.finrank ℝ E_M` (noting `main.tex:994` cites `(Tk:3)` for `(Tk:2)` and
  `main.tex:1005` writes `dim M > 2`). Counterexamples to literal `(Tk:1)` and `Thm 1006–1010`
  live in `HypersurfaceCurvatureCounterexamples.lean`.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_02862

open Bundle CovariantDerivative FiberBundle Manifold TauCeti.Manifold VectorField
open scoped ContDiff Manifold Topology

/-! ### 1. Hypersurface Curvature Propositions (`main.tex:916–975`) -/

section SharedSpaces

variable {E_M : Type*} [NormedAddCommGroup E_M] [NormedSpace ℝ E_M] [FiniteDimensional ℝ E_M]
  {H_M : Type*} [TopologicalSpace H_M] {I : ModelWithCorners ℝ E_M H_M} {M : Type*}
  [TopologicalSpace M] [ChartedSpace H_M M] [IsManifold I ∞ M] {E_N : Type*}
  [NormedAddCommGroup E_N] [NormedSpace ℝ E_N] [FiniteDimensional ℝ E_N] {H_N : Type*}
  [TopologicalSpace H_N] {J : ModelWithCorners ℝ E_N H_N} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H_N N] [IsManifold J ∞ N]

private abbrev Pb (ι : C^∞⟮I, M; J, N⟯) := (ι : M → N) *ᵖ (TangentSpace J : N → Type _)
private abbrev PbMk (ι : C^∞⟮I, M; J, N⟯) (V : Π y : M, TangentSpace J (ι y)) (y : M) :
    TotalSpace E_N (Pb ι) := TotalSpace.mk' E_N (E := Pb ι) y (V y)

section KappaAndShape
variable [T2Space M] [T2Space N]
  (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
  (ι : C^∞⟮I, M; J, N⟯) (hinj : ∀ x : M, Function.Injective (mfderiv I J ι x))
  (covN : CovariantDerivative J E_N (fun y : N ↦ TangentSpace J y))
  (Nvec : Π x : M, TangentSpace J (ι x))

/-- Covariant derivative `(∇_X κ)(Y) = X(κ(Y)) - κ(∇_X Y)` (`main.tex:930`). -/
def covDerivKappa (X Y : Π y : M, TangentSpace I y) (x : M) : ℝ :=
  mvfderiv I (fun y ↦ kappaForm gN ι hinj covN Nvec y (Y y)) x (X x) -
    kappaForm gN ι hinj covN Nvec x (inducedCov gN ι hinj covN Y x (X x))
omit [T2Space M] [T2Space N] in
/-- Definitional unfolding of `covDerivKappa`. -/
theorem covDerivKappa_def (X Y : Π y : M, TangentSpace I y) (x : M) :
    covDerivKappa gN ι hinj covN Nvec X Y x =
      mvfderiv I (fun y ↦ kappaForm gN ι hinj covN Nvec y (Y y)) x (X x) -
        kappaForm gN ι hinj covN Nvec x (inducedCov gN ι hinj covN Y x (X x)) := by
  rw [covDerivKappa]
/-- Exterior derivative `(dκ)(X, Y) = X(κ(Y)) - Y(κ(X)) - κ([X, Y])` (`main.tex:923`). -/
def extDerivKappa (X Y : Π y : M, TangentSpace I y) (x : M) : ℝ :=
  mvfderiv I (fun y ↦ kappaForm gN ι hinj covN Nvec y (Y y)) x (X x) -
    mvfderiv I (fun y ↦ kappaForm gN ι hinj covN Nvec y (X y)) x (Y x) -
    kappaForm gN ι hinj covN Nvec x (mlieBracket I X Y x)
omit [T2Space M] [T2Space N] in
/-- Definitional unfolding of `extDerivKappa`. -/
theorem extDerivKappa_def (X Y : Π y : M, TangentSpace I y) (x : M) :
    extDerivKappa gN ι hinj covN Nvec X Y x =
      mvfderiv I (fun y ↦ kappaForm gN ι hinj covN Nvec y (Y y)) x (X x) -
        mvfderiv I (fun y ↦ kappaForm gN ι hinj covN Nvec y (X y)) x (Y x) -
        kappaForm gN ι hinj covN Nvec x (mlieBracket I X Y x) := by rw [extDerivKappa]
omit [T2Space M] [T2Space N] in
/-- Torsion-free identity `(dκ)(X, Y) = (∇_X κ)(Y) - (∇_Y κ)(X)` (`main.tex:923, 930`). -/
theorem extDerivKappa_eq_sub_covDerivKappa (htor : covN.IsTorsionFree)
    {X Y : Π y : M, TangentSpace I y} {x : M} (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) :
    extDerivKappa gN ι hinj covN Nvec X Y x =
      covDerivKappa gN ι hinj covN Nvec X Y x - covDerivKappa gN ι hinj covN Nvec Y X x := by
  rw [extDerivKappa_def, covDerivKappa_def, covDerivKappa_def,
    ← (CovariantDerivative.isTorsionFree_iff (inducedCov gN ι hinj covN)).mp
      (isTorsionFree_inducedCov gN ι hinj htor) hX hY, map_sub]; ring
omit [T2Space M] [T2Space N] in
private theorem extDerivKappa_dual (hNdiff : ContMDiff I (I.prod 𝓘(ℝ, E_N)) ∞ (PbMk ι Nvec))
    (hNn : ∀ y, IsNormalVector gN ι y (Nvec y))
    (hNunit : ∀ y, gN.inner (ι y) (Nvec y) (Nvec y) = 1)
    (X Y : Π y : M, TangentSpace I y) (x : M) :
    extDerivKappa gN ι hinj (gN.toNondegenerateMetric.conjugateConnection covN) Nvec X Y x =
      -extDerivKappa gN ι hinj covN Nvec X Y x := by
  have hk (Z : Π y : M, TangentSpace I y) : (fun y ↦ kappaForm gN ι hinj
      (gN.toNondegenerateMetric.conjugateConnection covN) Nvec y (Z y)) = fun y ↦ -kappaForm gN ι
      hinj covN Nvec y (Z y) := funext fun y ↦ kappaForm_dual gN ι hinj covN
    ((hNdiff y).mdifferentiableAt (by simp)) (hNn y) hNunit (Z y)
  rw [extDerivKappa_def, extDerivKappa_def, hk Y, hk X, kappaForm_dual gN ι hinj covN
    ((hNdiff x).mdifferentiableAt (by simp)) (hNn x) hNunit, mvfderiv_fun_neg, mvfderiv_fun_neg,
    neg_apply, neg_apply]; ring
private theorem mdifferentiableAt_kappaForm_apply [ContMDiffCovariantDerivative covN ∞]
    (hNdiff : ContMDiff I (I.prod 𝓘(ℝ, E_N)) ∞ (PbMk ι Nvec))
    {Y : Π y : M, TangentSpace I y} {x : M} (hY : MDiffAt (T% Y) x) :
    MDiffAt (fun y ↦ kappaForm gN ι hinj covN Nvec y (Y y)) x :=
  ((mdifferentiableAt_totalSpace I _).mp
    ((contMDiff_kappaForm gN ι hinj covN Nvec hNdiff x |>.mdifferentiableAt (by simp) :
      MDiffAt (fun y ↦ TotalSpace.mk' (E_M →L[ℝ] ℝ)
        (E := fun z ↦ TangentSpace I z →L[ℝ] Bundle.Trivial M ℝ z) y
        (kappaForm gN ι hinj covN Nvec y)) x).clm_bundle_apply hY)).2
/-- Hypersurface normal curvature formula `R^⊥(X, Y) N = (dκ)(X, Y) • N` (`main.tex:923`). -/
theorem normalCurvatureOp_unitNormal_eq [ContMDiffCovariantDerivative covN ∞]
    (hdim : Module.finrank ℝ E_N = Module.finrank ℝ E_M + 1)
    (hNdiff : ContMDiff I (I.prod 𝓘(ℝ, E_N)) ∞ (fun y : M ↦ TotalSpace.mk' E_N
      (E := (ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y (Nvec y)))
    (hNn : ∀ y, IsNormalVector gN ι y (Nvec y))
    (hNunit : ∀ y, gN.inner (ι y) (Nvec y) (Nvec y) = 1)
    {X Y : Π y : M, TangentSpace I y} {x : M} (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) :
    normalCurvatureOp gN ι hinj covN X Y Nvec x =
      extDerivKappa gN ι hinj covN Nvec X Y x • Nvec x := by
  have hNx := (hNdiff x).mdifferentiableAt (by simp)
  have hD (Z : Π y : M, TangentSpace I y) : (fun y ↦ normalCov gN ι hinj covN Nvec y (Z y)) =
      (fun y ↦ kappaForm gN ι hinj covN Nvec y (Z y)) • Nvec :=
    funext fun y ↦ normalCov_unitNormal gN ι hinj covN hdim Nvec (hNn y) (hNunit y) (Z y)
  rw [normalCurvatureOp_def, hD Y, hD X, normalCov_smul gN ι hinj covN hNx
      (mdifferentiableAt_kappaForm_apply gN ι hinj covN Nvec hNdiff hY) (hNn x) (X x),
    normalCov_smul gN ι hinj covN hNx
      (mdifferentiableAt_kappaForm_apply gN ι hinj covN Nvec hNdiff hX) (hNn x) (Y x),
    extDerivKappa_def]
  simp_rw [normalCov_unitNormal gN ι hinj covN hdim Nvec (hNn x) (hNunit x)]; module
omit [T2Space M] [T2Space N] in
private theorem shapeOp_mfderiv_eq_zero (x : M) (u : TangentSpace I x) :
    shapeOp gN ι hinj covN x (mfderiv I J ι x u) = 0 := by
  ext v; rw [zero_apply, ← sub_eq_zero, sub_zero]
  refine ((inducedMetric gN ι hinj).toNondegenerateMetric.nondegenerate x).2 _ fun w ↦ ?_
  change ((inducedMetric gN ι hinj).toNondegenerateMetric x) w _ = 0
  rw [ContMDiffRiemannianMetric.toNondegenerateMetric_apply, ← inner_secondFundForm_dual_eq_shapeOp,
    gN.symm]; exact (isNormalVector_secondFundForm gN ι hinj _ x v w).inner_mfderiv_eq_zero u
omit [T2Space M] [T2Space N] in
/-- Weingarten shape identity `A_{\widetilde{\nabla}_X N} Y = A_{D_X N} Y` (`main.tex:929`). -/
theorem shapeOp_pullback_unitNormal_eq_shapeOp_normalCov {x : M}
    (hNx : MDifferentiableAt I (I.prod 𝓘(ℝ, E_N)) (fun y : M ↦ TotalSpace.mk' E_N
      (E := (ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y (Nvec y)) x)
    (hNn : ∀ᶠ y in 𝓝 x, IsNormalVector gN ι y (Nvec y)) (u : TangentSpace I x) :
    shapeOp gN ι hinj covN x ((covN.pullback I ι) (Nvec : Π y : M,
        ((ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y) x u) =
      shapeOp gN ι hinj covN x (normalCov gN ι hinj covN Nvec x u) := by
  rw [weingartenFormula gN ι hinj covN hNx hNn u, map_add, map_neg, shapeOp_mfderiv_eq_zero,
    neg_zero, zero_add]
end KappaAndShape

section CurvaturePropositions
variable [T2Space M] [T2Space N]
  (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
  (ι : C^∞⟮I, M; J, N⟯) (hinj : ∀ x : M, Function.Injective (mfderiv I J ι x))
  (hdim : Module.finrank ℝ E_N = Module.finrank ℝ E_M + 1)
  (covN : CovariantDerivative J E_N (fun y : N ↦ TangentSpace J y))
  [ContMDiffCovariantDerivative covN ∞] (S : AlmostProductLikeStructure J N gN)
  (hloc : IsLocallyProductLike S covN) (Nvec : Π x : M, TangentSpace J (ι x))
  (hNdiff : ContMDiff I (I.prod 𝓘(ℝ, E_N)) ∞ (fun y : M ↦ TotalSpace.mk' E_N
    (E := (ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y (Nvec y)))
  (hNn : ∀ y, IsNormalVector gN ι y (Nvec y))
  (hNunit : ∀ y, gN.inner (ι y) (Nvec y) (Nvec y) = 1)
  (htan : IsTangentialHypersurface gN ι S Nvec)

private theorem inducedCov_dual_curvatureTensor (x : M) :
    (inducedCov gN ι hinj (gN.toNondegenerateMetric.conjugateConnection covN)).curvatureTensor x =
      ((inducedMetric gN ι hinj).toNondegenerateMetric.conjugateConnection
        (inducedCov gN ι hinj covN)).curvatureTensor x :=
  CovariantDerivative.curvatureTensor_congr _
    (fun σ _ y ↦ congrArg (fun c ↦ c σ y) (inducedCov_conjugateConnection gN ι hinj covN)) x
omit [T2Space M] [T2Space N] in
private theorem inducedCov_zero_apply
    (cov : CovariantDerivative J E_N (fun y : N ↦ TangentSpace J y)) (x : M)
    (u : TangentSpace I x) : inducedCov gN ι hinj cov (0 : Π y : M, TangentSpace I y) x u = 0 := by
  have hzM := (contMDiff_zeroSection (F := E_M) (IB := I) (n := 1) ℝ
    (TangentSpace I) x).mdifferentiableAt one_ne_zero
  have h0 := congrArg (fun L : TangentSpace I x →L[ℝ] TangentSpace I x ↦ L u)
    ((inducedCov gN ι hinj cov).isCovariantDerivativeOnUniv.add hzM hzM (Set.mem_univ x))
  change inducedCov gN ι hinj cov (0 + 0) x u = _ at h0; rw [zero_add, add_apply] at h0
  exact add_left_cancel (h0.symm.trans (add_zero _).symm)
omit [T2Space M] [T2Space N] [ContMDiffCovariantDerivative covN ∞] in
private theorem covDerivShape_zero_normal (Y : Π y : M, TangentSpace I y) (x : M)
    (u : TangentSpace I x) :
    covDerivShape gN ι hinj covN (0 : Π y : M, TangentSpace J (ι y)) Y x u = 0 := by
  have hz : MDifferentiableAt I (I.prod 𝓘(ℝ, E_N)) (PbMk ι (0 : Π y : M, Pb ι y)) x :=
    (contMDiff_zeroSection (F := E_N) (IB := I) (n := 1) ℝ (Pb ι) x).mdifferentiableAt one_ne_zero
  have hnz := normalCov_add gN ι hinj covN hz hz u
  change normalCov gN ι hinj covN (0 + 0) x u = _ at hnz; rw [zero_add] at hnz
  have h0 : normalCov gN ι hinj covN (0 : Π y : M, TangentSpace J (ι y)) x u = 0 :=
    add_left_cancel (hnz.symm.trans (add_zero _).symm)
  rw [covDerivShape_apply, show (fun y ↦ shapeOp gN ι hinj covN y ((0 : Π z : M,
      TangentSpace J (ι z)) y) (Y y)) = 0 from funext fun _ ↦ by simp,
    inducedCov_zero_apply gN ι hinj covN x u, h0]; simp
omit [T2Space M] [T2Space N] [ContMDiffCovariantDerivative covN ∞] in
private theorem inner_shapeOp_comm (htor : covN.IsTorsionFree)
    (htor' : (gN.toNondegenerateMetric.conjugateConnection covN).IsTorsionFree)
    (x : M) (u v : TangentSpace I x) :
    (inducedMetric gN ι hinj).inner x (shapeOp gN ι hinj
          (gN.toNondegenerateMetric.conjugateConnection covN) x (Nvec x) u)
        (shapeOp gN ι hinj covN x (Nvec x) v) -
      (inducedMetric gN ι hinj).inner x (shapeOp gN ι hinj
          (gN.toNondegenerateMetric.conjugateConnection covN) x (Nvec x) v)
        (shapeOp gN ι hinj covN x (Nvec x) u) =
    (inducedMetric gN ι hinj).inner x (shapeOp gN ι hinj covN x (Nvec x)
        (shapeOp gN ι hinj (gN.toNondegenerateMetric.conjugateConnection covN) x (Nvec x) u) -
      shapeOp gN ι hinj (gN.toNondegenerateMetric.conjugateConnection covN) x (Nvec x)
        (shapeOp gN ι hinj covN x (Nvec x) u)) v := by
  let gM := inducedMetric gN ι hinj; let A := shapeOp gN ι hinj covN
  let A' := shapeOp gN ι hinj (gN.toNondegenerateMetric.conjugateConnection covN)
  have h1 : gM.inner x (A' x (Nvec x) u) (A x (Nvec x) v) =
      gM.inner x (A x (Nvec x) (A' x (Nvec x) u)) v := by
    rw [gM.symm x (A' x (Nvec x) u), shapeOp_self_adjoint gN ι hinj htor' x (Nvec x), gM.symm]
  have h2 : gM.inner x (A' x (Nvec x) v) (A x (Nvec x) u) =
      gM.inner x (A' x (Nvec x) (A x (Nvec x) u)) v := by
    rw [shapeOp_dual_self_adjoint gN ι hinj htor x (Nvec x), gM.symm]
  change gM.inner x (A' x (Nvec x) u) (A x (Nvec x) v) - gM.inner x (A' x (Nvec x) v)
      (A x (Nvec x) u) = gM.inner x (A x (Nvec x) (A' x (Nvec x) u) - A' x (Nvec x)
      (A x (Nvec x) u)) v; rw [h1, h2, map_sub, sub_apply]
include hdim hloc hNdiff hNn hNunit in
private theorem covDerivSigma_diff_eq_covDerivShape (x : M) {X Y : Π y : M, TangentSpace I y}
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (z : TangentSpace I x) :
    covDerivSigma gN ι hinj covN x (X x) (Y x) z - covDerivSigma gN ι hinj covN x (Y x) (X x) z =
      ((inducedMetric gN ι hinj).inner x (covDerivShape gN ι hinj
            (gN.toNondegenerateMetric.conjugateConnection covN) Nvec Y x (X x)) z -
          (inducedMetric gN ι hinj).inner x (covDerivShape gN ι hinj
            (gN.toNondegenerateMetric.conjugateConnection covN) Nvec X x (Y x)) z) • Nvec x := by
  let gM := inducedMetric gN ι hinj; let covN' := gN.toNondegenerateMetric.conjugateConnection covN
  let covM := inducedCov gN ι hinj covN; let covM' := inducedCov gN ι hinj covN'
  let A' := shapeOp gN ι hinj covN'; let Z := FiberBundle.extend E_M z
  have hZ := FiberBundle.mdifferentiableAt_extend I E_M z
  have hz := FiberBundle.extend_apply_self E_M z
  have hXd := (hX x).mdifferentiableAt (by simp); have hYd := (hY x).mdifferentiableAt (by simp)
  have hstat := ((isLocallyProductLike_def S covN).mp hloc).1
  have htor' := ((gN.toNondegenerateMetric.isStatisticalConnection_conjugateConnection_iff
    covN).mpr hstat).isTorsionFree
  have hconj' := (gM.toNondegenerateMetric.areConjugateConnections_iff covM' covM).mp <| by
    rw [show covM' = gM.toNondegenerateMetric.conjugateConnection covM from
      inducedCov_conjugateConnection gN ι hinj covN]
    exact (gM.toNondegenerateMetric.areConjugateConnections_comm covM _).mp
      (gM.toNondegenerateMetric.areConjugateConnections_conjugateConnection covM)
  have hNx := (hNdiff x).mdifferentiableAt (by simp)
  have hterm (U V : Π y : M, TangentSpace I y) (hU : MDiffAt (T% U) x) (hV : MDiffAt (T% V) x)
      (hVinf : CMDiff ∞ (T% V)) : covDerivSigma gN ι hinj covN x (U x) (V x) z =
        (gM.inner x (covM' (fun y ↦ A' y (Nvec y) (V y)) x (U x)) z +
          kappaForm gN ι hinj covN Nvec x (U x) * gM.inner x (A' x (Nvec x) (V x)) z -
          gM.inner x (A' x (Nvec x) (covM V x (U x))) z) • Nvec x := by
    let f : M → ℝ := fun y ↦ gM.inner y (A' y (Nvec y) (V y)) (Z y)
    have hA'Vd : MDiffAt (T% fun y ↦ A' y (Nvec y) (V y)) x :=
      ((contMDiff_shapeOp_apply gN ι hinj covN' hNdiff hVinf) x).mdifferentiableAt (by simp)
    have hf : MDiffAt f x := by
      simpa only [f, ContMDiffRiemannianMetric.toNondegenerateMetric_apply] using
        gM.toNondegenerateMetric.mdifferentiableAt_apply hA'Vd hZ
    have hmv : mvfderiv I f x (U x) = gM.inner x (covM' (fun y ↦ A' y (Nvec y) (V y)) x (U x)) z +
        gM.inner x (A' x (Nvec x) (V x)) (covM Z x (U x)) := by
      simpa only [ContMDiffRiemannianMetric.toNondegenerateMetric_apply, hz] using
        hconj' hA'Vd hZ (U x)
    rw [← hz, covDerivSigma_apply_eq gN ι hinj covN hV hZ (U x), show (fun y ↦ secondFundForm gN ι
        hinj covN y (V y) (Z y)) = f • Nvec from funext fun y ↦
        secondFundForm_eq_hypScalarSecondFund_smul gN ι hinj covN hdim (hNn y) (hNunit y) _ _,
      normalCov_smul gN ι hinj covN hNx hf (hNn x) (U x),
      normalCov_unitNormal gN ι hinj covN hdim Nvec (hNn x) (hNunit x) (U x), hmv, hz]
    simp_rw [secondFundForm_eq_hypScalarSecondFund_smul gN ι hinj covN hdim (hNn x) (hNunit x)]
    dsimp only [f, Z]; rw [hz, smul_smul]; module
  have hlie := ((CovariantDerivative.isTorsionFree_iff covM).mp
    (isTorsionFree_inducedCov gN ι hinj hstat.isTorsionFree) hXd hYd).trans
    ((CovariantDerivative.isTorsionFree_iff covM').mp
      (isTorsionFree_inducedCov gN ι hinj htor') hXd hYd).symm
  have hDx (U V : Π y : M, TangentSpace I y) : A' x (normalCov gN ι hinj covN' Nvec x (U x))
      (V x) = -kappaForm gN ι hinj covN Nvec x (U x) • A' x (Nvec x) (V x) := by
    rw [normalCov_unitNormal gN ι hinj covN' hdim Nvec (hNn x) (hNunit x),
      kappaForm_dual gN ι hinj covN hNx (hNn x) hNunit, map_smul, smul_apply, neg_smul]
  rw [hterm X Y hXd hYd hY, hterm Y X hYd hXd hX, covDerivShape_apply, covDerivShape_apply,
    hDx X Y, hDx Y X]
  have hin : gM.inner x (A' x (Nvec x) (covM Y x (X x) - covM X x (Y x))) z =
      gM.inner x (A' x (Nvec x) (covM' Y x (X x) - covM' X x (Y x))) z := by rw [hlie]
  simp only [map_sub, sub_apply, map_smul, smul_apply, smul_eq_mul] at hin ⊢
  rw [← sub_smul]; congr 1; linarith
include hdim hloc hNdiff hNn hNunit htan
/-- `Prop L918–932` primal curvature identity for `R(X, Y) ξ` (`main.tex:922–923`). -/
theorem prop_918_R_xi {X Y : Π y : M, TangentSpace I y} {x : M}
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) :
    let gM := inducedMetric gN ι hinj; let covM := inducedCov gN ι hinj covN
    let A := shapeOp gN ι hinj covN; let φ := hypPhi gN ι hinj S
    let A' := shapeOp gN ι hinj (gN.toNondegenerateMetric.conjugateConnection covN)
    let ξ := hypXi gN ι hinj S Nvec; let ηStar := hypEtaStar gN ι hinj S Nvec
    covM.curvatureTensor x (X x) (Y x) (ξ x) =
      -φ x (covDerivShape gN ι hinj covN Nvec Y x (X x)) +
        φ x (covDerivShape gN ι hinj covN Nvec X x (Y x)) -
        ηStar x (A x (Nvec x) (Y x)) • A x (Nvec x) (X x) +
        ηStar x (A x (Nvec x) (X x)) • A x (Nvec x) (Y x) -
        (gM.inner x (A x (Nvec x) (A' x (Nvec x) (X x)) - A' x (Nvec x) (A x (Nvec x) (X x)))
            (Y x) - extDerivKappa gN ι hinj covN Nvec X Y x) • ξ x := by
  have hstat := ((isLocallyProductLike_def S covN).mp hloc).1
  have htor' := ((gN.toNondegenerateMetric.isStatisticalConnection_conjugateConnection_iff
    covN).mpr hstat).isTorsionFree
  have h1e := prop_1e_3 gN ι hinj S hloc (x := x) hX hY hNdiff (Filter.Eventually.of_forall hNn)
  have hσξ (u : TangentSpace I x) : secondFundForm gN ι hinj covN x u (hypXi gN ι hinj S Nvec x) =
      -hypEtaStar gN ι hinj S Nvec x (shapeOp gN ι hinj covN x (Nvec x) u) • Nvec x := by
    have h1 := eq33ab_1 gN ι hinj hdim covN S hloc hNdiff hNn hNunit htan x u
    rw [hypEta_apply] at h1
    rw [secondFundForm_eq_hypScalarSecondFund_smul gN ι hinj covN hdim (hNn x) (hNunit x),
      show (inducedMetric gN ι hinj).inner x (shapeOp gN ι hinj
        (gN.toNondegenerateMetric.conjugateConnection covN) x (Nvec x) u) (hypXi gN ι hinj S Nvec
        x) = -hypEtaStar gN ι hinj S Nvec x (shapeOp gN ι hinj covN x (Nvec x) u) by linarith]
  dsimp only at h1e ⊢
  rw [show (fun y ↦ submS gN ι hinj S y (Nvec y)) = 0 from funext fun y ↦
      (isTangentialHypersurface_iff_submS_eq_zero gN ι hinj hdim S Nvec hNn hNunit).mp htan y _
        (hNn y), covDerivShape_zero_normal, covDerivShape_zero_normal, sub_zero, add_zero,
    ← hypPhi_def, ← hypXi_apply, hσξ, hσξ, normalCurvatureOp_unitNormal_eq gN ι hinj covN Nvec hdim
      hNdiff hNn hNunit ((hX x).mdifferentiableAt (by simp)) ((hY x).mdifferentiableAt (by simp))]
    at h1e
  simp_rw [secondFundForm_eq_hypScalarSecondFund_smul gN ι hinj covN hdim (hNn x) (hNunit x)] at h1e
  simp only [map_smul, map_neg, neg_smul, smul_apply, neg_apply, ← hypXi_apply] at h1e
  apply eq_of_sub_eq_zero; rw [← sub_eq_zero.mpr h1e,
    ← inner_shapeOp_comm gN ι hinj covN Nvec hstat.isTorsionFree htor' x (X x) (Y x), sub_smul]
  module
/-- `Prop L918–932` dual curvature identity for `R*(X, Y) ξ*` (`main.tex:924–925`). -/
theorem prop_918_RStar_xiStar {X Y : Π y : M, TangentSpace I y} {x : M}
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) :
    let covN' := gN.toNondegenerateMetric.conjugateConnection covN
    let covM' := (inducedMetric gN ι hinj).toNondegenerateMetric.conjugateConnection
      (inducedCov gN ι hinj covN)
    let gM := inducedMetric gN ι hinj; let A := shapeOp gN ι hinj covN
    let A' := shapeOp gN ι hinj covN'; let φStar := hypPhi gN ι hinj S.dual
    let ξStar := hypXi gN ι hinj S.dual Nvec; let η := hypEta gN ι hinj S Nvec
    covM'.curvatureTensor x (X x) (Y x) (ξStar x) =
      -φStar x (covDerivShape gN ι hinj covN' Nvec Y x (X x)) +
        φStar x (covDerivShape gN ι hinj covN' Nvec X x (Y x)) -
        η x (A' x (Nvec x) (Y x)) • A' x (Nvec x) (X x) +
        η x (A' x (Nvec x) (X x)) • A' x (Nvec x) (Y x) +
        (gM.inner x (A x (Nvec x) (A' x (Nvec x) (X x)) - A' x (Nvec x) (A x (Nvec x) (X x)))
            (Y x) - extDerivKappa gN ι hinj covN Nvec X Y x) • ξStar x := by
  have h := prop_918_R_xi gN ι hinj hdim (gN.toNondegenerateMetric.conjugateConnection covN) S.dual
    ((lemma_2_locallyProductLike_iff_dual S covN).mp hloc) Nvec hNdiff hNn hNunit
    ((isTangentialHypersurface_iff_dual gN ι S Nvec).mp htan) (x := x) hX hY
  dsimp only at h ⊢; rw [inducedCov_dual_curvatureTensor,
    gN.toNondegenerateMetric.conjugateConnection_conjugateConnection, hypEtaStar_dual_eq,
    extDerivKappa_dual gN ι hinj covN Nvec hNdiff hNn hNunit] at h
  rw [h, map_sub]; simp only [sub_smul, neg_smul, map_sub, sub_apply]; module
omit htan in
/-- `Prop L934–947` tangential primal ambient curvature decomposition (`main.tex:938–939`). -/
theorem prop_934_R_tan {X Y : Π y : M, TangentSpace I y} {x : M}
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (z : TangentSpace I x) :
    let gM := inducedMetric gN ι hinj; let covM := inducedCov gN ι hinj covN
    let A := shapeOp gN ι hinj covN
    let A' := shapeOp gN ι hinj (gN.toNondegenerateMetric.conjugateConnection covN)
    covN.curvatureTensor (ι x) (mfderiv I J ι x (X x)) (mfderiv I J ι x (Y x))
        (mfderiv I J ι x z) =
      mfderiv I J ι x (covM.curvatureTensor x (X x) (Y x) z -
          gM.inner x (A' x (Nvec x) (Y x)) z • A x (Nvec x) (X x) +
          gM.inner x (A' x (Nvec x) (X x)) z • A x (Nvec x) (Y x)) +
        (gM.inner x (covDerivShape gN ι hinj (gN.toNondegenerateMetric.conjugateConnection covN)
            Nvec Y x (X x)) z -
          gM.inner x (covDerivShape gN ι hinj (gN.toNondegenerateMetric.conjugateConnection covN)
            Nvec X x (Y x)) z) • Nvec x := by
  rw [curvatureTensor_tangent_eq gN ι hinj ((isLocallyProductLike_def S covN).mp
      hloc).1.isTorsionFree x (X x) (Y x) z, covDerivSigma_diff_eq_covDerivShape gN ι hinj hdim
      covN S hloc Nvec hNdiff hNn hNunit x hX hY z]
  simp_rw [secondFundForm_eq_hypScalarSecondFund_smul gN ι hinj covN hdim (hNn x) (hNunit x)]
  simp only [map_smul, smul_apply]
omit htan in
/-- `Prop L934–947` normal primal ambient curvature decomposition (`main.tex:940–941`). -/
theorem prop_934_R_normal {X Y : Π y : M, TangentSpace I y} {x : M}
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) :
    let gM := inducedMetric gN ι hinj; let A := shapeOp gN ι hinj covN
    let A' := shapeOp gN ι hinj (gN.toNondegenerateMetric.conjugateConnection covN)
    covN.curvatureTensor (ι x) (mfderiv I J ι x (X x)) (mfderiv I J ι x (Y x)) (Nvec x) =
      mfderiv I J ι x (-covDerivShape gN ι hinj covN Nvec Y x (X x) +
          covDerivShape gN ι hinj covN Nvec X x (Y x)) -
        (gM.inner x (A x (Nvec x) (A' x (Nvec x) (X x)) - A' x (Nvec x) (A x (Nvec x) (X x)))
            (Y x) - extDerivKappa gN ι hinj covN Nvec X Y x) • Nvec x := by
  have hstat := ((isLocallyProductLike_def S covN).mp hloc).1
  have htor' := ((gN.toNondegenerateMetric.isStatisticalConnection_conjugateConnection_iff
    covN).mpr hstat).isTorsionFree
  rw [curvatureTensor_normal_eq gN ι hinj hstat.isTorsionFree hX hY hNdiff
      (Filter.Eventually.of_forall hNn), normalCurvatureOp_unitNormal_eq gN ι hinj covN Nvec hdim
      hNdiff hNn hNunit ((hX x).mdifferentiableAt (by simp)) ((hY x).mdifferentiableAt (by simp))]
  simp_rw [secondFundForm_eq_hypScalarSecondFund_smul gN ι hinj covN hdim (hNn x) (hNunit x)]
  apply eq_of_sub_eq_zero
  rw [← inner_shapeOp_comm gN ι hinj covN Nvec hstat.isTorsionFree htor' x (X x) (Y x)]; module
omit htan in
/-- `Prop L934–947` tangential dual ambient curvature decomposition (`main.tex:942–943`). -/
theorem prop_934_RStar_tan {X Y : Π y : M, TangentSpace I y} {x : M}
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (z : TangentSpace I x) :
    let covN' := gN.toNondegenerateMetric.conjugateConnection covN
    let covM' := (inducedMetric gN ι hinj).toNondegenerateMetric.conjugateConnection
      (inducedCov gN ι hinj covN)
    let gM := inducedMetric gN ι hinj; let A := shapeOp gN ι hinj covN
    let A' := shapeOp gN ι hinj covN'
    covN'.curvatureTensor (ι x) (mfderiv I J ι x (X x)) (mfderiv I J ι x (Y x))
        (mfderiv I J ι x z) =
      mfderiv I J ι x (covM'.curvatureTensor x (X x) (Y x) z -
          gM.inner x (A x (Nvec x) (Y x)) z • A' x (Nvec x) (X x) +
          gM.inner x (A x (Nvec x) (X x)) z • A' x (Nvec x) (Y x)) +
        (gM.inner x (covDerivShape gN ι hinj covN Nvec Y x (X x)) z -
          gM.inner x (covDerivShape gN ι hinj covN Nvec X x (Y x)) z) • Nvec x := by
  simpa only [inducedCov_dual_curvatureTensor,
    gN.toNondegenerateMetric.conjugateConnection_conjugateConnection] using
    prop_934_R_tan gN ι hinj hdim (gN.toNondegenerateMetric.conjugateConnection covN) S.dual
      ((lemma_2_locallyProductLike_iff_dual S covN).mp hloc) Nvec hNdiff hNn hNunit hX hY z
omit htan in
/-- `Prop L934–947` normal dual ambient curvature decomposition (`main.tex:944–946`). -/
theorem prop_934_RStar_normal {X Y : Π y : M, TangentSpace I y} {x : M}
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) :
    let covN' := gN.toNondegenerateMetric.conjugateConnection covN
    let gM := inducedMetric gN ι hinj; let A := shapeOp gN ι hinj covN
    let A' := shapeOp gN ι hinj covN'
    covN'.curvatureTensor (ι x) (mfderiv I J ι x (X x)) (mfderiv I J ι x (Y x)) (Nvec x) =
      mfderiv I J ι x (-covDerivShape gN ι hinj covN' Nvec Y x (X x) +
          covDerivShape gN ι hinj covN' Nvec X x (Y x)) +
        (gM.inner x (A x (Nvec x) (A' x (Nvec x) (X x)) - A' x (Nvec x) (A x (Nvec x) (X x)))
            (Y x) - extDerivKappa gN ι hinj covN Nvec X Y x) • Nvec x := by
  have h := prop_934_R_normal gN ι hinj hdim (gN.toNondegenerateMetric.conjugateConnection covN)
    S.dual ((lemma_2_locallyProductLike_iff_dual S covN).mp hloc) Nvec hNdiff hNn hNunit (x := x)
    hX hY
  dsimp only at h ⊢; rw [gN.toNondegenerateMetric.conjugateConnection_conjugateConnection,
    extDerivKappa_dual gN ι hinj covN Nvec hNdiff hNn hNunit] at h
  rw [h]; simp only [map_sub, sub_apply]; module
/-- `prop.new:Takano` primal curvature compatibility equation (`main.tex:955–958`). -/
theorem prop_new_Takano_primal {X Y : Π y : M, TangentSpace I y} {x : M}
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (z : TangentSpace I x) :
    let gM := inducedMetric gN ι hinj; let covM := inducedCov gN ι hinj covN
    let covN' := gN.toNondegenerateMetric.conjugateConnection covN
    let A := shapeOp gN ι hinj covN; let A' := shapeOp gN ι hinj covN'
    let φ := hypPhi gN ι hinj S; let ξ := hypXi gN ι hinj S Nvec
    let ηStar := hypEtaStar gN ι hinj S Nvec
    covM.curvatureTensor x (X x) (Y x) (φ x z) +
        gM.inner x (A' x (Nvec x) (X x)) (φ x z) • A x (Nvec x) (Y x) -
        gM.inner x (A' x (Nvec x) (Y x)) (φ x z) • A x (Nvec x) (X x) -
        ηStar x z • (covDerivShape gN ι hinj covN Nvec Y x (X x) -
          covDerivShape gN ι hinj covN Nvec X x (Y x)) =
      φ x (covM.curvatureTensor x (X x) (Y x) z) -
        gM.inner x (A' x (Nvec x) (Y x)) z • φ x (A x (Nvec x) (X x)) +
        gM.inner x (A' x (Nvec x) (X x)) z • φ x (A x (Nvec x) (Y x)) +
        (gM.inner x (covDerivShape gN ι hinj covN' Nvec Y x (X x)) z -
          gM.inner x (covDerivShape gN ι hinj covN' Nvec X x (Y x)) z) • ξ x := by
  have hcomm := (hloc.F_curvatureTensor (ι x) (mfderiv I J ι x (X x)) (mfderiv I J ι x (Y x))
    (mfderiv I J ι x z)).symm
  rw [eq15 gN ι hinj hdim S (hNn x) (hNunit x) z, map_add, map_smul,
    prop_934_R_tan gN ι hinj hdim covN S hloc Nvec hNdiff hNn hNunit hX hY (hypPhi gN ι hinj S x z),
    prop_934_R_normal gN ι hinj hdim covN S hloc Nvec hNdiff hNn hNunit hX hY,
    prop_934_R_tan gN ι hinj hdim covN S hloc Nvec hNdiff hNn hNunit hX hY z, map_add (S.F (ι x)),
    eq15 gN ι hinj hdim S (hNn x) (hNunit x), map_smul, (eq14 gN ι hinj hdim S hNn hNunit htan x).1]
    at hcomm
  have htanp := congrArg (tanProj gN ι hinj x) hcomm
  simp only [map_add, map_sub, map_smul, tanProj_mfderiv, (hNn x).tanProj_eq_zero, smul_zero,
    add_zero, sub_zero] at htanp
  dsimp only; exact eq_of_sub_eq_zero (by rw [← sub_eq_zero.mpr htanp]; module)
/-- `prop.new:Takano` dual curvature compatibility equation (`main.tex:961–964`). -/
theorem prop_new_Takano_dual {X Y : Π y : M, TangentSpace I y} {x : M}
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (z : TangentSpace I x) :
    let covN' := gN.toNondegenerateMetric.conjugateConnection covN
    let covM' := (inducedMetric gN ι hinj).toNondegenerateMetric.conjugateConnection
      (inducedCov gN ι hinj covN)
    let gM := inducedMetric gN ι hinj; let A := shapeOp gN ι hinj covN
    let A' := shapeOp gN ι hinj covN'; let φStar := hypPhi gN ι hinj S.dual
    let ξStar := hypXi gN ι hinj S.dual Nvec; let η := hypEta gN ι hinj S Nvec
    covM'.curvatureTensor x (X x) (Y x) (φStar x z) +
        gM.inner x (A x (Nvec x) (X x)) (φStar x z) • A' x (Nvec x) (Y x) -
        gM.inner x (A x (Nvec x) (Y x)) (φStar x z) • A' x (Nvec x) (X x) -
        η x z • (covDerivShape gN ι hinj covN' Nvec Y x (X x) -
          covDerivShape gN ι hinj covN' Nvec X x (Y x)) =
      φStar x (covM'.curvatureTensor x (X x) (Y x) z) +
        (gM.inner x (covDerivShape gN ι hinj covN Nvec Y x (X x)) z -
          gM.inner x (covDerivShape gN ι hinj covN Nvec X x (Y x)) z) • ξStar x -
        gM.inner x (A x (Nvec x) (Y x)) z • φStar x (A' x (Nvec x) (X x)) +
        gM.inner x (A x (Nvec x) (X x)) z • φStar x (A' x (Nvec x) (Y x)) := by
  have h := prop_new_Takano_primal gN ι hinj hdim
    (gN.toNondegenerateMetric.conjugateConnection covN) S.dual
    ((lemma_2_locallyProductLike_iff_dual S covN).mp hloc) Nvec hNdiff hNn hNunit
    ((isTangentialHypersurface_iff_dual gN ι S Nvec).mp htan) hX hY z
  dsimp only at h ⊢; rw [inducedCov_dual_curvatureTensor,
    gN.toNondegenerateMetric.conjugateConnection_conjugateConnection, hypEtaStar_dual_eq] at h
  rw [h]; module
/-- `Prop L968–974` normal Codazzi symmetry (`main.tex:971–973`). -/
theorem prop_968 {X Y : Π y : M, TangentSpace I y} {x : M}
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) :
    let covN' := gN.toNondegenerateMetric.conjugateConnection covN
    let η := hypEta gN ι hinj S Nvec; let ηStar := hypEtaStar gN ι hinj S Nvec
    η x (covDerivShape gN ι hinj covN' Nvec Y x (X x)) -
        η x (covDerivShape gN ι hinj covN' Nvec X x (Y x)) =
      -ηStar x (covDerivShape gN ι hinj covN Nvec Y x (X x)) +
        ηStar x (covDerivShape gN ι hinj covN Nvec X x (Y x)) := by
  have hcomm := (hloc.F_curvatureTensor (ι x) (mfderiv I J ι x (X x)) (mfderiv I J ι x (Y x))
    (Nvec x)).symm
  rw [(eq14 gN ι hinj hdim S hNn hNunit htan x).1, prop_934_R_tan gN ι hinj hdim covN S hloc Nvec
      hNdiff hNn hNunit hX hY (hypXi gN ι hinj S Nvec x), prop_934_R_normal gN ι hinj hdim covN S
      hloc Nvec hNdiff hNn hNunit hX hY, map_sub, eq15 gN ι hinj hdim S (hNn x) (hNunit x),
    map_smul, (eq14 gN ι hinj hdim S hNn hNunit htan x).1] at hcomm
  have hin := congrArg (fun v ↦ gN.inner (ι x) v (Nvec x)) hcomm
  simp only [map_add, map_sub, map_neg, map_smul, add_apply, sub_apply, neg_apply, smul_apply,
    smul_eq_mul, (hNn x).inner_mfderiv_eq_zero, hNunit x, mul_one, mul_zero, neg_zero] at hin
  dsimp only; rw [hypEta_apply, hypEta_apply]; linarith
end CurvaturePropositions

/-! ### 2. Condition `(o)` Hypersurface Equations `(Tk:1)`–`(Tk:4)` (`main.tex:976–993`) -/

section HypersurfaceConditionO
variable [T2Space M] [T2Space N]
  (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
  (ι : C^∞⟮I, M; J, N⟯) (hinj : ∀ x : M, Function.Injective (mfderiv I J ι x))
  (hdim : Module.finrank ℝ E_N = Module.finrank ℝ E_M + 1)
  {covN : CovariantDerivative J E_N (fun y : N ↦ TangentSpace J y)}
  [ContMDiffCovariantDerivative covN ∞] (S : AlmostProductLikeStructure J N gN)
  (hloc : IsLocallyProductLike S covN) {c : ℝ} (ho : SatisfiesProductSpaceForm S covN c)
  (Nvec : Π x : M, TangentSpace J (ι x))
  (hNdiff : ContMDiff I (I.prod 𝓘(ℝ, E_N)) ∞ (fun y : M ↦ TotalSpace.mk' E_N
    (E := (ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y (Nvec y)))
  (hNn : ∀ y, IsNormalVector gN ι y (Nvec y))
  (hNunit : ∀ y, gN.inner (ι y) (Nvec y) (Nvec y) = 1)
  (htan : IsTangentialHypersurface gN ι S Nvec)

include hloc ho in
/-- Repaired Condition `(o)` hypersurface equation `(Tk:1)` (`main.tex:979–982`): the LHS is
`R(X, Y) Z` rather than `R(X, Y)(φ Z)`. -/
theorem tk_1_repaired (hdim : Module.finrank ℝ E_N = Module.finrank ℝ E_M + 1)
    (hNn : ∀ y, IsNormalVector gN ι y (Nvec y))
    (hNunit : ∀ y, gN.inner (ι y) (Nvec y) (Nvec y) = 1) (x : M) (u v w : TangentSpace I x) :
    let gM := inducedMetric gN ι hinj; let covM := inducedCov gN ι hinj covN
    let A := shapeOp gN ι hinj covN; let φ := hypPhi gN ι hinj S x
    let A' := shapeOp gN ι hinj (gN.toNondegenerateMetric.conjugateConnection covN)
    covM.curvatureTensor x u v w =
      c • (gM.inner x v w • u - gM.inner x u w • v + gM.inner x v (φ w) • φ u -
          gM.inner x u (φ w) • φ v + (gM.inner x (φ u) v - gM.inner x u (φ v)) • φ w) +
        gM.inner x (A' x (Nvec x) v) w • A x (Nvec x) u -
        gM.inner x (A' x (Nvec x) u) w • A x (Nvec x) v := by
  have h1 := subm_o_eq_1 gN ι hinj ((isLocallyProductLike_def S covN).mp hloc).1.isTorsionFree
    S ho x u v w; dsimp only at h1
  simp_rw [secondFundForm_eq_hypScalarSecondFund_smul gN ι hinj covN hdim (hNn x) (hNunit x)] at h1
  simpa only [map_smul, smul_apply, ← hypPhi_apply] using h1
include hdim hloc ho hNdiff hNn hNunit in
/-- Condition `(o)` hypersurface equation `(Tk:2)` (`main.tex:984–986`). -/
theorem tk_2 {X Y : Π y : M, TangentSpace I y} {x : M}
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (z : TangentSpace I x) :
    let covN' := gN.toNondegenerateMetric.conjugateConnection covN
    let gM := inducedMetric gN ι hinj; let φ := hypPhi gN ι hinj S
    let ηStar := hypEtaStar gN ι hinj S Nvec
    gM.inner x (covDerivShape gN ι hinj covN' Nvec Y x (X x)) z -
        gM.inner x (covDerivShape gN ι hinj covN' Nvec X x (Y x)) z =
      c * (ηStar x (X x) * gM.inner x (Y x) (φ x z) -
          ηStar x (Y x) * gM.inner x (X x) (φ x z) +
          ηStar x z * (gM.inner x (φ x (X x)) (Y x) - gM.inner x (X x) (φ x (Y x)))) := by
  have h2 := subm_o_eq_2 gN ι hinj ((isLocallyProductLike_def S covN).mp hloc).1.isTorsionFree
    S ho x (X x) (Y x) z; dsimp only at h2
  simp_rw [covDerivSigma_diff_eq_covDerivShape gN ι hinj hdim covN S hloc Nvec hNdiff hNn hNunit x
      hX hY z, submH_eq_hypEtaStar_smul gN ι hinj hdim S (hNn x) (hNunit x)] at h2
  have hin := congrArg (fun v ↦ gN.inner (ι x) v (Nvec x)) h2
  simp only [map_smul, map_add, map_sub, smul_apply, add_apply, sub_apply, smul_eq_mul,
    hNunit x, mul_one, ← hypPhi_apply] at hin; dsimp only; rw [hin]; ring
include hloc ho hNdiff hNn in
/-- Condition `(o)` hypersurface equation `(Tk:3)` (`main.tex:988–990`). -/
theorem tk_3 {X Y : Π y : M, TangentSpace I y} {x : M}
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) :
    let gM := inducedMetric gN ι hinj; let φ := hypPhi gN ι hinj S
    let ξ := hypXi gN ι hinj S Nvec; let η := hypEta gN ι hinj S Nvec
    covDerivShape gN ι hinj covN Nvec Y x (X x) - covDerivShape gN ι hinj covN Nvec X x (Y x) =
      c • (η x (X x) • φ x (Y x) - η x (Y x) • φ x (X x) +
        (gM.inner x (X x) (φ x (Y x)) - gM.inner x (φ x (X x)) (Y x)) • ξ x) := by
  have h3 := subm_o_eq_3 gN ι hinj ((isLocallyProductLike_def S covN).mp hloc).1.isTorsionFree
    S ho (x := x) hX hY hNdiff (Filter.Eventually.of_forall hNn); dsimp only at h3
  simp only [← hypXi_apply, ← hypPhi_apply, ← hypEta_apply] at h3; rw [h3]; dsimp only; module
include hdim hloc ho hNdiff hNn hNunit htan in
/-- Condition `(o)` hypersurface equation `(Tk:4)` (`main.tex:991–993`). -/
theorem tk_4 {X Y : Π y : M, TangentSpace I y} {x : M}
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) :
    let covN' := gN.toNondegenerateMetric.conjugateConnection covN
    let gM := inducedMetric gN ι hinj; let A := shapeOp gN ι hinj covN
    let A' := shapeOp gN ι hinj covN'; let η := hypEta gN ι hinj S Nvec
    let ηStar := hypEtaStar gN ι hinj S Nvec
    gM.inner x (A x (Nvec x) (A' x (Nvec x) (X x)) - A' x (Nvec x) (A x (Nvec x) (X x))) (Y x) -
        extDerivKappa gN ι hinj covN Nvec X Y x =
      c * (η x (X x) * ηStar x (Y x) - η x (Y x) * ηStar x (X x)) := by
  have hstat := ((isLocallyProductLike_def S covN).mp hloc).1
  have htor' := ((gN.toNondegenerateMetric.isStatisticalConnection_conjugateConnection_iff
    covN).mpr hstat).isTorsionFree
  have h4 := subm_o_eq_4 gN ι hinj hstat.isTorsionFree S ho (x := x) hX hY hNdiff
    (Filter.Eventually.of_forall hNn); dsimp only at h4
  simp_rw [normalCurvatureOp_unitNormal_eq gN ι hinj covN Nvec hdim hNdiff hNn hNunit
      ((hX x).mdifferentiableAt (by simp)) ((hY x).mdifferentiableAt (by simp)),
    secondFundForm_eq_hypScalarSecondFund_smul gN ι hinj covN hdim (hNn x) (hNunit x),
    (isTangentialHypersurface_iff_submS_eq_zero gN ι hinj hdim S Nvec hNn hNunit).mp htan x _
      (hNn x), submH_eq_hypEtaStar_smul gN ι hinj hdim S (hNn x) (hNunit x)] at h4
  simp only [smul_zero, add_zero, ← hypXi_apply, ← hypEta_apply] at h4
  have hin := congrArg (fun v ↦ gN.inner (ι x) v (Nvec x)) h4
  simp only [map_sub, map_add, map_smul, sub_apply, add_apply, smul_apply, smul_eq_mul,
    hNunit x, mul_one] at hin
  have hcomm := inner_shapeOp_comm gN ι hinj covN Nvec hstat.isTorsionFree htor' x (X x) (Y x)
  dsimp only; linarith
end HypersurfaceConditionO

/-! ### 3. Sharp Total Geodesicity Theorem (`main.tex:1006–1010`) -/

section Theorem1006Sharp
private theorem covDerivShape_eq_zero_of_shapeOp_eq_zero
    (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
    (ι : C^∞⟮I, M; J, N⟯) (hinj : ∀ x : M, Function.Injective (mfderiv I J ι x))
    (covN : CovariantDerivative J E_N (fun y : N ↦ TangentSpace J y))
    (hA : ∀ y : M, shapeOp gN ι hinj covN y = 0) (V : Π y : M, TangentSpace J (ι y))
    (Y : Π y : M, TangentSpace I y) (x : M) (u : TangentSpace I x) :
    covDerivShape gN ι hinj covN V Y x u = 0 := by
  rw [covDerivShape_apply, show (fun y ↦ shapeOp gN ι hinj covN y (V y) (Y y)) = 0 from
    funext fun y ↦ by simp [hA y], inducedCov_zero_apply gN ι hinj covN x u, hA x]; simp
/-- Sharp repair of `Thm 1006–1010` (`main.tex:1006–1010`): if `(M, g)` is a nonempty totally
geodesic tangential hypersurface of dimension `≥ 2` in a locally product-like product space form
`SatisfiesProductSpaceForm S covN c`, then `c = 0`. -/
theorem thm_1006_sharp [T2Space M] [T2Space N]
    (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
    (ι : C^∞⟮I, M; J, N⟯) (hinj : ∀ x : M, Function.Injective (mfderiv I J ι x))
    (hdim : Module.finrank ℝ E_N = Module.finrank ℝ E_M + 1)
    {covN : CovariantDerivative J E_N (fun y : N ↦ TangentSpace J y)}
    [ContMDiffCovariantDerivative covN ∞] (S : AlmostProductLikeStructure J N gN)
    (hloc : IsLocallyProductLike S covN) {c : ℝ} (ho : SatisfiesProductSpaceForm S covN c)
    (Nvec : Π x : M, TangentSpace J (ι x))
    (hNdiff : ContMDiff I (I.prod 𝓘(ℝ, E_N)) ∞ (fun y : M ↦ TotalSpace.mk' E_N
      (E := (ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y (Nvec y)))
    (hNn : ∀ y, IsNormalVector gN ι y (Nvec y))
    (hNunit : ∀ y, gN.inner (ι y) (Nvec y) (Nvec y) = 1)
    (htan : IsTangentialHypersurface gN ι S Nvec) [Nonempty M]
    (hdimM : 2 ≤ Module.finrank ℝ E_M) (htg : IsTotallyGeodesic gN ι hinj covN) : c = 0 := by
  by_contra hc; obtain ⟨x⟩ := ‹Nonempty M›
  let gM := inducedMetric gN ι hinj; let φ := hypPhi gN ι hinj S x
  let ξ := hypXi gN ι hinj S Nvec x; let ηStar := hypEtaStar gN ι hinj S Nvec x
  have hA' := (isTotallyGeodesic_iff_shapeOp_dual_eq_zero gN ι hinj covN).mp htg
  have heq (u v z : TangentSpace I x) : ηStar u * gM.inner x v (φ z) -
      ηStar v * gM.inner x u (φ z) + ηStar z * (gM.inner x (φ u) v - gM.inner x u (φ v)) = 0 := by
    obtain ⟨X, hX, rfl⟩ := exists_contMDiff_section_eq I E_M ∞ u
    obtain ⟨Y, hY, rfl⟩ := exists_contMDiff_section_eq I E_M ∞ v
    have h2 := tk_2 gN ι hinj hdim S hloc ho Nvec hNdiff hNn hNunit hX hY z; dsimp only at h2
    rw [covDerivShape_eq_zero_of_shapeOp_eq_zero gN ι hinj _ hA',
      covDerivShape_eq_zero_of_shapeOp_eq_zero gN ι hinj _ hA', map_zero, sub_self, eq_comm] at h2
    exact (mul_eq_zero.mp h2).resolve_left hc
  have hηξ : ηStar ξ = 1 := hypEtaStar_hypXi gN ι hinj hdim S hNn hNunit htan x
  have hφξ : φ ξ = 0 := (eq25 gN ι hinj hdim S hNn hNunit htan x).1
  have hξ_φ (a : TangentSpace I x) : gM.inner x ξ (φ a) = 0 := by
    have h := heq ξ a ξ; simp only [hηξ, hφξ, map_zero, zero_apply] at h; linarith
  have hφ0 (w : TangentSpace I x) : φ w = 0 := by_contra fun hne ↦ (gM.pos x (φ w) hne).ne' <| by
    have h := heq ξ (φ w) w; simp only [hηξ, hφξ, hξ_φ w, hξ_φ (φ w), map_zero, zero_apply] at h
    linarith
  have hspan : Submodule.span ℝ ({ξ} : Set (TangentSpace I x)) = ⊤ := eq_top_iff.mpr fun w _ ↦
    Submodule.mem_span_singleton.mpr ⟨ηStar w, by
      have hsq := eq21 gN ι hinj hdim S (hNn x) (hNunit x) w
      change φ (φ w) = w - ηStar w • ξ at hsq; rw [hφ0 w, hφ0 0] at hsq
      exact (sub_eq_zero.mp hsq.symm).symm⟩
  have hξ_ne : ξ ≠ 0 := fun h0 ↦ by
    have h1 : ηStar ξ = 1 := hηξ; rw [h0, map_zero] at h1; norm_num at h1
  have hle : Module.finrank ℝ (TangentSpace I x) ≤ 1 := by
    rw [← finrank_top ℝ (TangentSpace I x), ← hspan, finrank_span_singleton hξ_ne]
  rw [(tangentSpaceCastModel I x).toLinearEquiv.finrank_eq] at hle; omega
/-- Flatness corollary of `thm_1006_sharp` (`main.tex:1006–1010`): under `2 ≤ Module.finrank ℝ E_M`
and `[Nonempty M]`, a totally geodesic tangential hypersurface forces `covN` to be flat. -/
theorem thm_1006_sharp_flat [T2Space M] [T2Space N]
    (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
    (ι : C^∞⟮I, M; J, N⟯) (hinj : ∀ x : M, Function.Injective (mfderiv I J ι x))
    (hdim : Module.finrank ℝ E_N = Module.finrank ℝ E_M + 1)
    {covN : CovariantDerivative J E_N (fun y : N ↦ TangentSpace J y)}
    [ContMDiffCovariantDerivative covN ∞] (S : AlmostProductLikeStructure J N gN)
    (hloc : IsLocallyProductLike S covN) {c : ℝ} (ho : SatisfiesProductSpaceForm S covN c)
    (Nvec : Π x : M, TangentSpace J (ι x))
    (hNdiff : ContMDiff I (I.prod 𝓘(ℝ, E_N)) ∞ (fun y : M ↦ TotalSpace.mk' E_N
      (E := (ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y (Nvec y)))
    (hNn : ∀ y, IsNormalVector gN ι y (Nvec y))
    (hNunit : ∀ y, gN.inner (ι y) (Nvec y) (Nvec y) = 1)
    (htan : IsTangentialHypersurface gN ι S Nvec) [Nonempty M]
    (hdimM : 2 ≤ Module.finrank ℝ E_M) (htg : IsTotallyGeodesic gN ι hinj covN) :
    ∀ y : N, covN.curvatureTensor y = 0 := by
  have hc0 := thm_1006_sharp gN ι hinj hdim S hloc ho Nvec hNdiff hNn hNunit htan hdimM htg
  subst hc0; rw [satisfiesProductSpaceForm_iff] at ho; intro y; ext u v w; simp [ho y u v w]
end Theorem1006Sharp
end SharedSpaces

end Papers.arxiv_2212_02862

end
