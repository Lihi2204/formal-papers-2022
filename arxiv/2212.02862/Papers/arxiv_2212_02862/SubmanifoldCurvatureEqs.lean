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

public import Papers.arxiv_2212_02862.AmbientCurvature
public import Papers.arxiv_2212_02862.SubmanifoldDecomp

import PaperLib.Geometry.Riemannian.PullbackConnection
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Geometry.Manifold.VectorBundle.Tensoriality
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Statistical Submanifolds: Gauss, Codazzi, Ricci, Product Curvature, and Condition `(o)`

Curvature decomposition and fundamental equations (`main.tex:506–679`): `covDerivSigma` (`D_X σ`),
`covDerivShape` (`(∇_X A)_V`), `normalCurvatureOp` (`R^⊥`), curvature splits and Gauss/Codazzi/Ricci
(`Takano:prop:1a`–`1d`), `Takano:prop:1e` + dual `Corollary`, Condition `(o)` equations
(`subm_o_eq_1`–`4`), and sharp classifications (`thm_646_sharp`, `cor_655_sharp`, `cor_663_sharp`,
`cor_672_sharp`) under `2 ≤ Module.finrank ℝ E_M` and `[ConnectedSpace M]`.
-/

public section
noncomputable section
namespace Papers.arxiv_2212_02862

open Bundle CovariantDerivative FiberBundle Manifold TauCeti.Manifold VectorField
open scoped ContDiff Manifold Topology

section SubmanifoldCurvature

variable {E_M : Type*} [NormedAddCommGroup E_M] [NormedSpace ℝ E_M] [FiniteDimensional ℝ E_M]
  {H_M : Type*} [TopologicalSpace H_M] {I : ModelWithCorners ℝ E_M H_M}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H_M M] [IsManifold I ∞ M]
  {E_N : Type*} [NormedAddCommGroup E_N] [NormedSpace ℝ E_N] [FiniteDimensional ℝ E_N]
  {H_N : Type*} [TopologicalSpace H_N] {J : ModelWithCorners ℝ E_N H_N}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H_N N] [IsManifold J ∞ N]

private abbrev Pb (ι : C^∞⟮I, M; J, N⟯) := (ι : M → N) *ᵖ (TangentSpace J : N → Type _)

private abbrev PbMk (ι : C^∞⟮I, M; J, N⟯) (V : Π y : M, TangentSpace J (ι y)) (y : M) :
    TotalSpace E_N (Pb ι) := TotalSpace.mk' E_N (E := Pb ι) y (V y)

omit [FiniteDimensional ℝ E_M] [IsManifold I ∞ M] [FiniteDimensional ℝ E_N] in
private theorem IsNormalVector.sub
    {gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y)} {ι : C^∞⟮I, M; J, N⟯}
    {x : M} {u v : TangentSpace J (ι x)} (hu : IsNormalVector gN ι x u)
    (hv : IsNormalVector gN ι x v) : IsNormalVector gN ι x (u - v) := by
  simpa only [sub_eq_add_neg, neg_one_smul] using hu.add (hv.smul (-1 : ℝ))

private theorem normalProj_mfderiv_add_normal
    {gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y)}
    {ι : C^∞⟮I, M; J, N⟯} {hinj : ∀ x : M, Function.Injective (mfderiv I J ι x)}
    {x : M} (u : TangentSpace I x) {n : TangentSpace J (ι x)} (hn : IsNormalVector gN ι x n) :
    normalProj gN ι hinj x (mfderiv I J ι x u + n) = n := by
  rw [map_add, normalProj_mfderiv, zero_add, hn.normalProj_eq_self]

/-! ### 1. Operators `D σ`, `∇ A`, and `R^⊥` (`main.tex:515–520, 551–556`) -/

section Operators

variable (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
  (ι : C^∞⟮I, M; J, N⟯) (hinj : ∀ x : M, Function.Injective (mfderiv I J ι x))
  (covN : CovariantDerivative J E_N (fun y : N ↦ TangentSpace J y))

private theorem mdiff_σ [T2Space M] [T2Space N] [ContMDiffCovariantDerivative covN ∞]
    {Y Z : Π y : M, TangentSpace I y} {x : M} (hY : MDiffAt (T% Y) x) (hZ : MDiffAt (T% Z) x) :
    MDifferentiableAt I (I.prod 𝓘(ℝ, E_N))
      (PbMk ι fun y ↦ secondFundForm gN ι hinj covN y (Y y) (Z y)) x :=
  ((contMDiff_secondFundForm gN ι hinj covN x).mdifferentiableAt (by simp)).clm_bundle_apply₂
    (F₁ := E_M) (F₂ := E_M) (F₃ := E_N) (E₁ := TangentSpace I) (E₂ := TangentSpace I)
    (E₃ := Pb ι) hY hZ

private theorem ind_smul {Y : Π y : M, TangentSpace I y} {f : M → ℝ}
    {x : M} (hf : MDiffAt f x) (hY : MDiffAt (T% Y) x) (u : TangentSpace I x) :
    inducedCov gN ι hinj covN (f • Y) x u =
      f x • inducedCov gN ι hinj covN Y x u + mvfderiv I f x u • Y x := by
  simpa only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply] using congrArg
    (· u) ((inducedCov gN ι hinj covN).isCovariantDerivativeOnUniv.leibniz hY hf (Set.mem_univ x))

private theorem ind_add {Y₁ Y₂ : Π y : M, TangentSpace I y} {x : M}
    (hY₁ : MDiffAt (T% Y₁) x) (hY₂ : MDiffAt (T% Y₂) x) (u : TangentSpace I x) :
    inducedCov gN ι hinj covN (Y₁ + Y₂) x u =
      inducedCov gN ι hinj covN Y₁ x u + inducedCov gN ι hinj covN Y₂ x u := by
  simpa only [add_apply] using congrArg (· u)
    ((inducedCov gN ι hinj covN).isCovariantDerivativeOnUniv.add hY₁ hY₂ (Set.mem_univ x))

private def σAux
    (x : M) (u : TangentSpace I x) (Y Z : Π y : M, TangentSpace I y) : TangentSpace J (ι x) :=
  normalCov gN ι hinj covN (fun y ↦ secondFundForm gN ι hinj covN y (Y y) (Z y)) x u -
    secondFundForm gN ι hinj covN x (inducedCov gN ι hinj covN Y x u) (Z x) -
    secondFundForm gN ι hinj covN x (Y x) (inducedCov gN ι hinj covN Z x u)

private theorem tensorial_σ_l [T2Space M] [T2Space N] [ContMDiffCovariantDerivative covN ∞]
    {x : M} (u : TangentSpace I x) {Z : Π y : M, TangentSpace I y} (hZ : MDiffAt (T% Z) x) :
    TensorialAt I E_M (fun Y ↦ σAux gN ι hinj covN x u Y Z) x :=
  let σ := secondFundForm gN ι hinj covN
  { smul := @fun f Y hf hY ↦ by
      rw [σAux, σAux, show (fun y ↦ σ y ((f • Y) y) (Z y)) = f • fun y ↦ σ y (Y y) (Z y) from
          funext fun _ ↦ by simp only [Pi.smul_apply', map_smul, smul_apply],
        normalCov_smul gN ι hinj covN (mdiff_σ gN ι hinj covN hY hZ) hf
          (isNormalVector_secondFundForm ..) u, ind_smul gN ι hinj covN hf hY u]
      simp only [Pi.smul_apply', map_add, map_smul, add_apply, smul_apply]; module
    add := @fun Y₁ Y₂ hY₁ hY₂ ↦ by
      rw [σAux, σAux, σAux, show (fun y ↦ σ y ((Y₁ + Y₂) y) (Z y)) = (fun y ↦ σ y (Y₁ y) (Z y)) +
          fun y ↦ σ y (Y₂ y) (Z y) from funext fun _ ↦ by simp only [Pi.add_apply, map_add,
            add_apply], normalCov_add gN ι hinj covN (mdiff_σ gN ι hinj covN hY₁ hZ)
          (mdiff_σ gN ι hinj covN hY₂ hZ) u, ind_add gN ι hinj covN hY₁ hY₂ u]
      simp only [Pi.add_apply, map_add, add_apply]; module }

private theorem tensorial_σ_r [T2Space M] [T2Space N] [ContMDiffCovariantDerivative covN ∞]
    {x : M} (u : TangentSpace I x) {Y : Π y : M, TangentSpace I y} (hY : MDiffAt (T% Y) x) :
    TensorialAt I E_M (fun Z ↦ σAux gN ι hinj covN x u Y Z) x :=
  let σ := secondFundForm gN ι hinj covN
  { smul := @fun f Z hf hZ ↦ by
      rw [σAux, σAux, show (fun y ↦ σ y (Y y) ((f • Z) y)) = f • fun y ↦ σ y (Y y) (Z y) from
          funext fun _ ↦ by simp only [Pi.smul_apply', map_smul],
        normalCov_smul gN ι hinj covN (mdiff_σ gN ι hinj covN hY hZ) hf
          (isNormalVector_secondFundForm ..) u, ind_smul gN ι hinj covN hf hZ u]
      simp only [Pi.smul_apply', map_add, map_smul]; module
    add := @fun Z₁ Z₂ hZ₁ hZ₂ ↦ by
      rw [σAux, σAux, σAux, show (fun y ↦ σ y (Y y) ((Z₁ + Z₂) y)) = (fun y ↦ σ y (Y y) (Z₁ y)) +
          fun y ↦ σ y (Y y) (Z₂ y) from funext fun _ ↦ by simp only [Pi.add_apply, map_add],
        normalCov_add gN ι hinj covN (mdiff_σ gN ι hinj covN hY hZ₁)
          (mdiff_σ gN ι hinj covN hY hZ₂) u, ind_add gN ι hinj covN hZ₁ hZ₂ u]
      simp only [Pi.add_apply, map_add]; module }

/-- Covariant derivative `(D_X σ)(Y, Z) = D_X(σ(Y, Z)) - σ(∇_X Y, Z) - σ(Y, ∇_X Z)` of the
second fundamental form (`main.tex:516`). -/
def covDerivSigma [T2Space M] [T2Space N] [ContMDiffCovariantDerivative covN ∞] (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace J (ι x) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ TensorialAt.mkHom₂ (σAux gN ι hinj covN x u) x
        (fun _ hZ ↦ tensorial_σ_l gN ι hinj covN u hZ)
        (fun _ hY ↦ tensorial_σ_r gN ι hinj covN u hY)
      map_add' := fun _ _ ↦ by
        ext v w; simp only [TensorialAt.mkHom₂_apply_eq_extend, σAux, map_add, add_apply]; module
      map_smul' := fun _ _ ↦ by
        ext v w; simp only [TensorialAt.mkHom₂_apply_eq_extend, σAux, RingHom.id_apply, map_smul,
          smul_apply]; module }

/-- Pointwise evaluation of `covDerivSigma` on differentiable vector fields (`main.tex:516`). -/
theorem covDerivSigma_apply_eq [T2Space M] [T2Space N] [ContMDiffCovariantDerivative covN ∞]
    {Y Z : Π y : M, TangentSpace I y} {x : M} (hY : MDiffAt (T% Y) x) (hZ : MDiffAt (T% Z) x)
    (u : TangentSpace I x) :
    covDerivSigma gN ι hinj covN x u (Y x) (Z x) =
      normalCov gN ι hinj covN (fun y ↦ secondFundForm gN ι hinj covN y (Y y) (Z y)) x u -
        secondFundForm gN ι hinj covN x (inducedCov gN ι hinj covN Y x u) (Z x) -
        secondFundForm gN ι hinj covN x (Y x) (inducedCov gN ι hinj covN Z x u) := by
  rw [covDerivSigma]; exact TensorialAt.mkHom₂_apply
    (fun _ hZ' ↦ tensorial_σ_l gN ι hinj covN u hZ')
    (fun _ hY' ↦ tensorial_σ_r gN ι hinj covN u hY') hY hZ

/-- Values of `covDerivSigma` are always normal vectors. -/
theorem isNormalVector_covDerivSigma [T2Space M] [T2Space N] [ContMDiffCovariantDerivative covN ∞]
    (x : M) (u v w : TangentSpace I x) :
    IsNormalVector gN ι x (covDerivSigma gN ι hinj covN x u v w) := by
  rw [← FiberBundle.extend_apply_self E_M v, ← FiberBundle.extend_apply_self E_M w,
    covDerivSigma_apply_eq gN ι hinj covN (FiberBundle.mdifferentiableAt_extend I E_M v)
      (FiberBundle.mdifferentiableAt_extend I E_M w) u]
  exact ((isNormalVector_normalCov ..).sub (isNormalVector_secondFundForm ..)).sub
    (isNormalVector_secondFundForm ..)

/-- Tangential projection of `covDerivSigma` vanishes. -/
@[simp] theorem tanProj_covDerivSigma [T2Space M] [T2Space N] [ContMDiffCovariantDerivative covN ∞]
    (x : M) (u v w : TangentSpace I x) :
    tanProj gN ι hinj x (covDerivSigma gN ι hinj covN x u v w) = 0 :=
  (isNormalVector_covDerivSigma gN ι hinj covN x u v w).tanProj_eq_zero

/-- Covariant derivative `(∇_X A)_V Y = ∇_X(A_V Y) - A_{D_X V} Y - A_V(∇_X Y)` (`main.tex:552`). -/
def covDerivShape (V : Π y : M, TangentSpace J (ι y)) (Y : Π y : M, TangentSpace I y) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x :=
  inducedCov gN ι hinj covN (fun y ↦ shapeOp gN ι hinj covN y (V y) (Y y)) x -
    LinearMap.toContinuousLinearMap
      { toFun := fun u ↦ shapeOp gN ι hinj covN x (normalCov gN ι hinj covN V x u) (Y x)
        map_add' := fun _ _ ↦ by simp only [map_add, add_apply]
        map_smul' := fun _ _ ↦ by simp only [map_smul, smul_apply, RingHom.id_apply] } -
    (shapeOp gN ι hinj covN x (V x)).comp (inducedCov gN ι hinj covN Y x)

/-- Pointwise evaluation of `covDerivShape` (`main.tex:552`). -/
theorem covDerivShape_apply (V : Π y : M, TangentSpace J (ι y)) (Y : Π y : M, TangentSpace I y)
    (x : M) (u : TangentSpace I x) :
    covDerivShape gN ι hinj covN V Y x u =
      inducedCov gN ι hinj covN (fun y ↦ shapeOp gN ι hinj covN y (V y) (Y y)) x u -
        shapeOp gN ι hinj covN x (normalCov gN ι hinj covN V x u) (Y x) -
        shapeOp gN ι hinj covN x (V x) (inducedCov gN ι hinj covN Y x u) := by
  rw [covDerivShape]; rfl

/-- `C^∞(M)`-linearity of `covDerivShape` in a differentiable normal vector field `V`:
`(∇_X A)_{f V} Y = f (∇_X A)_V Y`. -/
theorem covDerivShape_smul_normal [T2Space M] [T2Space N] [ContMDiffCovariantDerivative covN ∞]
    {V : Π y : M, TangentSpace J (ι y)} {Y : Π y : M, TangentSpace I y} {f : M → ℝ} {x : M}
    (hV : MDifferentiableAt I (I.prod 𝓘(ℝ, E_N)) (fun y : M ↦ TotalSpace.mk' E_N
      (E := (ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y (V y)) x)
    (hVn : IsNormalVector gN ι x (V x)) (hY : MDiffAt (T% Y) x) (hf : MDiffAt f x)
    (u : TangentSpace I x) :
    covDerivShape gN ι hinj covN (f • V) Y x u = f x • covDerivShape gN ι hinj covN V Y x u := by
  let A := shapeOp gN ι hinj covN; have hA : MDiffAt (T% fun y ↦ A y (V y) (Y y)) x :=
    ((contMDiff_shapeOp gN ι hinj covN x).mdifferentiableAt (by simp)).clm_bundle_apply₂
      (F₁ := E_N) (F₂ := E_M) (F₃ := E_M) (E₁ := Pb ι) (E₂ := TangentSpace I)
      (E₃ := TangentSpace I) hV hY
  rw [covDerivShape_apply, covDerivShape_apply, show (fun y ↦ A y ((f • V) y) (Y y)) = f •
      fun y ↦ A y (V y) (Y y) from funext fun _ ↦ by simp only [Pi.smul_apply', map_smul,
        smul_apply], ind_smul gN ι hinj covN hf hA u, normalCov_smul gN ι hinj covN hV hf hVn u]
  simp only [Pi.smul_apply', map_add, map_smul, add_apply, smul_apply]; module

/-- Normal curvature operator `R^⊥(X, Y) V = D_X(D_Y V) - D_Y(D_X V) - D_{[X, Y]} V`
(`main.tex:553`). -/
def normalCurvatureOp (X Y : Π y : M, TangentSpace I y) (V : Π y : M, TangentSpace J (ι y))
    (x : M) : TangentSpace J (ι x) :=
  normalCov gN ι hinj covN (fun y ↦ normalCov gN ι hinj covN V y (Y y)) x (X x) -
    normalCov gN ι hinj covN (fun y ↦ normalCov gN ι hinj covN V y (X y)) x (Y x) -
    normalCov gN ι hinj covN V x (mlieBracket I X Y x)

/-- Pointwise evaluation of `normalCurvatureOp` (`main.tex:553`). -/
theorem normalCurvatureOp_def (X Y : Π y : M, TangentSpace I y) (V : Π y : M, TangentSpace J (ι y))
    (x : M) :
    normalCurvatureOp gN ι hinj covN X Y V x =
      normalCov gN ι hinj covN (fun y ↦ normalCov gN ι hinj covN V y (Y y)) x (X x) -
        normalCov gN ι hinj covN (fun y ↦ normalCov gN ι hinj covN V y (X y)) x (Y x) -
        normalCov gN ι hinj covN V x (mlieBracket I X Y x) := by rw [normalCurvatureOp]

/-- Values of `normalCurvatureOp` are always normal vectors. -/
theorem isNormalVector_normalCurvatureOp (X Y : Π y : M, TangentSpace I y)
    (V : Π y : M, TangentSpace J (ι y)) (x : M) :
    IsNormalVector gN ι x (normalCurvatureOp gN ι hinj covN X Y V x) :=
  ((isNormalVector_normalCov ..).sub (isNormalVector_normalCov ..)).sub
    (isNormalVector_normalCov ..)

/-- Tangential projection of `normalCurvatureOp` vanishes. -/
@[simp] theorem tanProj_normalCurvatureOp (X Y : Π y : M, TangentSpace I y)
    (V : Π y : M, TangentSpace J (ι y)) (x : M) :
    tanProj gN ι hinj x (normalCurvatureOp gN ι hinj covN X Y V x) = 0 :=
  (isNormalVector_normalCurvatureOp gN ι hinj covN X Y V x).tanProj_eq_zero

/-- Antisymmetry `R^⊥(X, Y) V = -R^⊥(Y, X) V`. -/
theorem normalCurvatureOp_antisymm (X Y : Π y : M, TangentSpace I y)
    (V : Π y : M, TangentSpace J (ι y)) (x : M) :
    normalCurvatureOp gN ι hinj covN X Y V x = -normalCurvatureOp gN ι hinj covN Y X V x := by
  simp only [normalCurvatureOp_def, mlieBracket_swap_apply (V := X) (W := Y), map_neg]; abel

end Operators

/-! ### 2. Curvature Splits and Gauss, Codazzi, Ricci (`Takano:prop:1a`–`1d`, `main.tex:506–571`) -/

section GaussCodazziRicci

variable [T2Space M] [T2Space N]
  (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
  (ι : C^∞⟮I, M; J, N⟯) (hinj : ∀ x : M, Function.Injective (mfderiv I J ι x))

private theorem add_sub_group_rearrange {G : Type*} [AddCommGroup G] (a b c d e f g h : G) :
    (a + b + c) - (d + e + f) - (g + h) = (a - d - g) + (c - f + b - e - h) := by abel

private theorem sub_add_group_rearrange {G : Type*} [AddCommGroup G] (a b c d e f g h : G) :
    (a - b + c) - (d - e + f) - (-g + h) = (a - d + g) + (c - f - h) - b + e := by abel

private theorem inducedCov_dual_curvatureTensor
    (covN : CovariantDerivative J E_N (fun y : N ↦ TangentSpace J y))
    [ContMDiffCovariantDerivative covN ∞] (x : M) :
    (inducedCov gN ι hinj (gN.toNondegenerateMetric.conjugateConnection covN)).curvatureTensor x =
      ((inducedMetric gN ι hinj).toNondegenerateMetric.conjugateConnection
        (inducedCov gN ι hinj covN)).curvatureTensor x :=
  CovariantDerivative.curvatureTensor_congr _
    (fun σ _ y ↦ congrArg (fun c ↦ c σ y) (inducedCov_conjugateConnection gN ι hinj covN)) x

private theorem pullback_gauss_iterated
    (covN : CovariantDerivative J E_N (fun y : N ↦ TangentSpace J y))
    [ContMDiffCovariantDerivative covN ∞] {U W Z : Π y : M, TangentSpace I y}
    (hW : CMDiff ∞ (T% W)) (hZ : CMDiff ∞ (T% Z)) (x : M) :
    ((covN.pullback I ι) (fun y ↦ (covN.pullback I ι)
        (fun z ↦ (mfderiv I J ι z (Z z) : Pb ι z)) y (W y)) x (U x) : TangentSpace J (ι x)) =
      mfderiv I J ι x (inducedCov gN ι hinj covN (fun y ↦ inducedCov gN ι hinj covN Z y (W y)) x
          (U x) - shapeOp gN ι hinj covN x (secondFundForm gN ι hinj covN x (W x) (Z x)) (U x)) +
        secondFundForm gN ι hinj covN x (U x) (inducedCov gN ι hinj covN Z x (W x)) +
        normalCov gN ι hinj covN (fun y ↦ secondFundForm gN ι hinj covN y (W y) (Z y)) x (U x) := by
  let pb := covN.pullback I ι
  let dMW : Π y : M, Pb ι y := fun y ↦ mfderiv I J ι y (inducedCov gN ι hinj covN Z y (W y))
  let sig : Π y : M, Pb ι y := fun y ↦ secondFundForm gN ι hinj covN y (W y) (Z y)
  have hcov := (inducedCov gN ι hinj covN).contMDiff_apply hW hZ
  have hsig := (contMDiff_secondFundForm_apply gN ι hinj covN hW hZ x).mdifferentiableAt (by simp)
  have hadd : (pb (dMW + sig) x (U x) : TangentSpace J (ι x)) =
      (pb dMW x (U x) : TangentSpace J (ι x)) + (pb sig x (U x) : TangentSpace J (ι x)) :=
    congrArg (fun L : TangentSpace I x →L[ℝ] Pb ι x ↦ (L (U x) : TangentSpace J (ι x)))
      (pb.isCovariantDerivativeOnUniv.add ((contMDiff_mfderiv_comp_section ι
        hcov x).mdifferentiableAt (by simp)) hsig (Set.mem_univ x))
  rw [show (fun y ↦ (pb (fun z ↦ (mfderiv I J ι z (Z z) : Pb ι z)) y (W y) : Pb ι y)) = dMW + sig
      from funext fun y ↦ gaussFormula gN ι hinj covN ((hZ y).mdifferentiableAt (by simp)) (W y),
    show ((pb (dMW + sig) x (U x) : Pb ι x) : TangentSpace J (ι x)) = _ from hadd,
    gaussFormula gN ι hinj covN ((hcov x).mdifferentiableAt (by simp)) (U x), weingartenFormula
      gN ι hinj covN hsig (Filter.Eventually.of_forall fun y ↦ isNormalVector_secondFundForm ..) _,
    map_sub]; abel

/-- Ambient-tangential curvature split (`main.tex:508`). -/
theorem curvatureTensor_tangent_eq
    {covN : CovariantDerivative J E_N (fun y : N ↦ TangentSpace J y)}
    [ContMDiffCovariantDerivative covN ∞] (htor : covN.IsTorsionFree)
    (x : M) (u v w : TangentSpace I x) :
    covN.curvatureTensor (ι x) (mfderiv I J ι x u) (mfderiv I J ι x v) (mfderiv I J ι x w) =
      mfderiv I J ι x ((inducedCov gN ι hinj covN).curvatureTensor x u v w -
          shapeOp gN ι hinj covN x (secondFundForm gN ι hinj covN x v w) u +
          shapeOp gN ι hinj covN x (secondFundForm gN ι hinj covN x u w) v) +
        (covDerivSigma gN ι hinj covN x u v w - covDerivSigma gN ι hinj covN x v u w) := by
  let covM := inducedCov gN ι hinj covN; let pb := covN.pullback I ι
  obtain ⟨X, hX, rfl⟩ := exists_contMDiff_section_eq I E_M ∞ u
  obtain ⟨Y, hY, rfl⟩ := exists_contMDiff_section_eq I E_M ∞ v
  obtain ⟨Z, hZ, rfl⟩ := exists_contMDiff_section_eq I E_M ∞ w
  let dZ : Π y : M, Pb ι y := fun y ↦ mfderiv I J ι y (Z y)
  have hX' := (hX x).mdifferentiableAt (by simp); have hY' := (hY x).mdifferentiableAt (by simp)
  have hZ' := (hZ x).mdifferentiableAt (by simp)
  have hpb := CovariantDerivative.curvatureTensor_pullback_apply covN ι x (X x) (Y x) (dZ x)
  rw [pb.curvatureTensor_apply x hX hY (σ := dZ) (contMDiff_mfderiv_comp_section ι hZ),
    pb.curvatureOperator_apply X Y dZ x] at hpb
  have hlie := (CovariantDerivative.isTorsionFree_iff covM).mp
    (isTorsionFree_inducedCov gN ι hinj htor) hX' hY'
  rw [hpb.symm.trans (congrArg₂ (fun a b : TangentSpace J (ι x) ↦ a - b)
      (congrArg₂ (fun a b : TangentSpace J (ι x) ↦ a - b)
        (pullback_gauss_iterated gN ι hinj covN (U := X) hY hZ x)
        (pullback_gauss_iterated gN ι hinj covN (U := Y) hX hZ x))
      (gaussFormula gN ι hinj covN hZ' (mlieBracket I X Y x))),
    add_sub_group_rearrange, ← map_sub, ← map_sub]
  refine congrArg₂ (· + ·) (congrArg (mfderiv I J ι x) (by
    rw [covM.curvatureTensor_apply x hX hY hZ, covM.curvatureOperator_apply]; abel)) ?_
  rw [← hlie, map_sub, sub_apply, covDerivSigma_apply_eq gN ι hinj covN hY' hZ' (X x),
    covDerivSigma_apply_eq gN ι hinj covN hX' hZ' (Y x)]; abel

/-- Dual ambient-tangential curvature split (`main.tex:511–512`). -/
theorem curvatureTensor_dual_tangent_eq
    (covN : CovariantDerivative J E_N (fun y : N ↦ TangentSpace J y))
    [ContMDiffCovariantDerivative covN ∞]
    (htorDual : (gN.toNondegenerateMetric.conjugateConnection covN).IsTorsionFree)
    (x : M) (u v w : TangentSpace I x) :
    let covN' := gN.toNondegenerateMetric.conjugateConnection covN
    let covM' := (inducedMetric gN ι hinj).toNondegenerateMetric.conjugateConnection
      (inducedCov gN ι hinj covN)
    covN'.curvatureTensor (ι x) (mfderiv I J ι x u) (mfderiv I J ι x v) (mfderiv I J ι x w) =
      mfderiv I J ι x (covM'.curvatureTensor x u v w -
          shapeOp gN ι hinj covN' x (secondFundForm gN ι hinj covN' x v w) u +
          shapeOp gN ι hinj covN' x (secondFundForm gN ι hinj covN' x u w) v) +
        (covDerivSigma gN ι hinj covN' x u v w - covDerivSigma gN ι hinj covN' x v u w) := by
  simpa only [inducedCov_dual_curvatureTensor] using
    curvatureTensor_tangent_eq gN ι hinj htorDual x u v w

/-- `Takano:prop:1a` (Gauss equation relative to `∇~`, `main.tex:526–527`). -/
theorem prop_1a_gauss {covN : CovariantDerivative J E_N (fun y : N ↦ TangentSpace J y)}
    [ContMDiffCovariantDerivative covN ∞] (htor : covN.IsTorsionFree)
    (x : M) (u v w z : TangentSpace I x) :
    gN.inner (ι x) (covN.curvatureTensor (ι x) (mfderiv I J ι x u) (mfderiv I J ι x v)
          (mfderiv I J ι x w)) (mfderiv I J ι x z) =
      (inducedMetric gN ι hinj).inner x ((inducedCov gN ι hinj covN).curvatureTensor x u v w) z -
        gN.inner (ι x) (secondFundForm gN ι hinj covN x v w)
          (secondFundForm gN ι hinj (gN.toNondegenerateMetric.conjugateConnection covN) x u z) +
        gN.inner (ι x) (secondFundForm gN ι hinj covN x u w)
          (secondFundForm gN ι hinj (gN.toNondegenerateMetric.conjugateConnection covN) x v z) := by
  rw [curvatureTensor_tangent_eq gN ι hinj htor x u v w, map_add, add_apply,
    gN.symm (ι x) (covDerivSigma gN ι hinj covN x u v w - _) (mfderiv I J ι x z),
    ((isNormalVector_covDerivSigma ..).sub
      (isNormalVector_covDerivSigma ..)).inner_mfderiv_eq_zero z, add_zero,
    ← inducedMetric_inner gN ι hinj, map_add, add_apply, map_sub, sub_apply,
    (inducedMetric gN ι hinj).symm x (shapeOp gN ι hinj covN x _ u) z,
    (inducedMetric gN ι hinj).symm x (shapeOp gN ι hinj covN x _ v) z,
    ← inner_secondFundForm_dual_eq_shapeOp, ← inner_secondFundForm_dual_eq_shapeOp,
    gN.symm (ι x) (secondFundForm gN ι hinj _ x u z),
    gN.symm (ι x) (secondFundForm gN ι hinj _ x v z)]

/-- `Takano:prop:1a` (Codazzi equation relative to `∇~`, `main.tex:528`). -/
theorem prop_1a_codazzi {covN : CovariantDerivative J E_N (fun y : N ↦ TangentSpace J y)}
    [ContMDiffCovariantDerivative covN ∞] (htor : covN.IsTorsionFree)
    (x : M) (u v w : TangentSpace I x) : normalProj gN ι hinj x (covN.curvatureTensor (ι x)
        (mfderiv I J ι x u) (mfderiv I J ι x v) (mfderiv I J ι x w)) =
      covDerivSigma gN ι hinj covN x u v w - covDerivSigma gN ι hinj covN x v u w := by
  rw [curvatureTensor_tangent_eq gN ι hinj htor x u v w, normalProj_mfderiv_add_normal _
    ((isNormalVector_covDerivSigma ..).sub (isNormalVector_covDerivSigma ..))]

/-- `Takano:prop:1b` (Gauss equation relative to `∇~*`, `main.tex:535–536`). -/
theorem prop_1b_gauss (covN : CovariantDerivative J E_N (fun y : N ↦ TangentSpace J y))
    [ContMDiffCovariantDerivative covN ∞]
    (htorDual : (gN.toNondegenerateMetric.conjugateConnection covN).IsTorsionFree)
    (x : M) (u v w z : TangentSpace I x) :
    let covN' := gN.toNondegenerateMetric.conjugateConnection covN
    let covM' := (inducedMetric gN ι hinj).toNondegenerateMetric.conjugateConnection
      (inducedCov gN ι hinj covN)
    gN.inner (ι x) (covN'.curvatureTensor (ι x) (mfderiv I J ι x u) (mfderiv I J ι x v)
          (mfderiv I J ι x w)) (mfderiv I J ι x z) =
      (inducedMetric gN ι hinj).inner x (covM'.curvatureTensor x u v w) z -
        gN.inner (ι x) (secondFundForm gN ι hinj covN' x v w)
          (secondFundForm gN ι hinj covN x u z) +
        gN.inner (ι x) (secondFundForm gN ι hinj covN' x u w)
          (secondFundForm gN ι hinj covN x v z) := by
  simpa only [gN.toNondegenerateMetric.conjugateConnection_conjugateConnection,
    inducedCov_dual_curvatureTensor] using prop_1a_gauss gN ι hinj htorDual x u v w z

/-- `Takano:prop:1b` (Codazzi equation relative to `∇~*`, `main.tex:537`). -/
theorem prop_1b_codazzi (covN : CovariantDerivative J E_N (fun y : N ↦ TangentSpace J y))
    [ContMDiffCovariantDerivative covN ∞]
    (htorDual : (gN.toNondegenerateMetric.conjugateConnection covN).IsTorsionFree)
    (x : M) (u v w : TangentSpace I x) :
    let covN' := gN.toNondegenerateMetric.conjugateConnection covN
    normalProj gN ι hinj x (covN'.curvatureTensor (ι x)
        (mfderiv I J ι x u) (mfderiv I J ι x v) (mfderiv I J ι x w)) =
      covDerivSigma gN ι hinj covN' x u v w - covDerivSigma gN ι hinj covN' x v u w :=
  prop_1a_codazzi gN ι hinj htorDual x u v w

private theorem pullback_weingarten_iterated
    (covN : CovariantDerivative J E_N (fun y : N ↦ TangentSpace J y))
    [ContMDiffCovariantDerivative covN ∞] {U W : Π y : M, TangentSpace I y}
    {V : Π y : M, TangentSpace J (ι y)} (hW : CMDiff ∞ (T% W))
    (hV : ContMDiff I (I.prod 𝓘(ℝ, E_N)) ∞ (PbMk ι V))
    {x : M} (hVn : ∀ᶠ y in 𝓝 x, IsNormalVector gN ι y (V y)) :
    ((covN.pullback I ι) (fun y ↦ (covN.pullback I ι) (V : Π z : M, Pb ι z) y (W y)) x (U x) :
        TangentSpace J (ι x)) =
      mfderiv I J ι x (-inducedCov gN ι hinj covN
          (fun y ↦ shapeOp gN ι hinj covN y (V y) (W y)) x (U x) -
          shapeOp gN ι hinj covN x (normalCov gN ι hinj covN V x (W x)) (U x)) -
        secondFundForm gN ι hinj covN x (U x) (shapeOp gN ι hinj covN x (V x) (W x)) +
        normalCov gN ι hinj covN (fun y ↦ normalCov gN ι hinj covN V y (W y)) x (U x) := by
  let pb := covN.pullback I ι; let V' : Π y : M, Pb ι y := V
  let dA : Π y : M, Pb ι y := fun y ↦ mfderiv I J ι y (shapeOp gN ι hinj covN y (V y) (W y))
  let nS : Π y : M, Pb ι y := fun y ↦ normalCov gN ι hinj covN V y (W y)
  have hA := contMDiff_shapeOp_apply gN ι hinj covN hV hW
  have hdA := (contMDiff_mfderiv_comp_section ι hA x).mdifferentiableAt (by simp)
  have hnS := (contMDiff_normalCov_apply gN ι hinj covN hV hW x).mdifferentiableAt (by simp)
  let ev (L : TangentSpace I x →L[ℝ] Pb ι x) : TangentSpace J (ι x) := L (U x)
  have hcongr : (pb (fun y ↦ pb V' y (W y)) x (U x) : TangentSpace J (ι x)) =
      (pb (-dA + nS) x (U x) : TangentSpace J (ι x)) :=
    congrArg ev (pb.isCovariantDerivativeOnUniv.congr_of_eventuallyEq (((pb.contMDiff_apply hW
      (hV : ContMDiff I (I.prod 𝓘(ℝ, E_N)) ∞ (PbMk ι V'))) x).mdifferentiableAt (by simp))
      (mdifferentiableAt_add_section (mdifferentiableAt_neg_section hdA) hnS) Filter.univ_mem
      ((eventually_eventually_nhds.2 hVn).mono fun y hy ↦
        weingartenFormula gN ι hinj covN ((hV y).mdifferentiableAt (by simp)) hy (W y)))
  have hadd : (pb (-dA + nS) x (U x) : TangentSpace J (ι x)) =
      (pb (-dA) x (U x) : TangentSpace J (ι x)) + (pb nS x (U x) : TangentSpace J (ι x)) :=
    congrArg ev (pb.isCovariantDerivativeOnUniv.add
      (mdifferentiableAt_neg_section hdA) hnS (Set.mem_univ x))
  have hneg : (pb (-dA) x (U x) : TangentSpace J (ι x)) = -(pb dA x (U x) : TangentSpace J (ι x)) :=
    congrArg ev (pb.isCovariantDerivativeOnUniv.neg hdA (Set.mem_univ x))
  rw [show ((pb (fun y ↦ pb V' y (W y)) x (U x) : Pb ι x) : TangentSpace J (ι x)) = _ from hcongr,
    hadd, hneg, gaussFormula gN ι hinj covN ((hA x).mdifferentiableAt (by simp)) (U x),
    weingartenFormula gN ι hinj covN hnS (Filter.Eventually.of_forall fun y ↦
      isNormalVector_normalCov ..) (U x), map_sub, map_neg]; abel

/-- Ambient-normal curvature split (`main.tex:542–544`). -/
theorem curvatureTensor_normal_eq {covN : CovariantDerivative J E_N (fun y : N ↦ TangentSpace J y)}
    [ContMDiffCovariantDerivative covN ∞] (htor : covN.IsTorsionFree)
    {X Y : Π y : M, TangentSpace I y} {V : Π y : M, TangentSpace J (ι y)} {x : M}
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y))
    (hV : ContMDiff I (I.prod 𝓘(ℝ, E_N)) ∞ (fun y : M ↦ TotalSpace.mk' E_N
      (E := (ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y (V y)))
    (hVn : ∀ᶠ y in 𝓝 x, IsNormalVector gN ι y (V y)) :
    covN.curvatureTensor (ι x) (mfderiv I J ι x (X x)) (mfderiv I J ι x (Y x)) (V x) =
      mfderiv I J ι x (-covDerivShape gN ι hinj covN V Y x (X x) +
          covDerivShape gN ι hinj covN V X x (Y x)) + normalCurvatureOp gN ι hinj covN X Y V x -
        secondFundForm gN ι hinj covN x (X x) (shapeOp gN ι hinj covN x (V x) (Y x)) +
        secondFundForm gN ι hinj covN x (Y x) (shapeOp gN ι hinj covN x (V x) (X x)) := by
  let covM := inducedCov gN ι hinj covN; let pb := covN.pullback I ι; let V' : Π y : M, Pb ι y := V
  have hpb := CovariantDerivative.curvatureTensor_pullback_apply covN ι x (X x) (Y x) (V' x)
  rw [pb.curvatureTensor_apply x hX hY (σ := V') hV, pb.curvatureOperator_apply X Y V' x] at hpb
  have hlie := (CovariantDerivative.isTorsionFree_iff covM).mp
    (isTorsionFree_inducedCov gN ι hinj htor) ((hX x).mdifferentiableAt (by simp))
    ((hY x).mdifferentiableAt (by simp))
  rw [hpb.symm.trans (congrArg₂ (fun a b : TangentSpace J (ι x) ↦ a - b)
      (congrArg₂ (fun a b : TangentSpace J (ι x) ↦ a - b)
        (pullback_weingarten_iterated gN ι hinj covN (U := X) hY hV hVn)
        (pullback_weingarten_iterated gN ι hinj covN (U := Y) hX hV hVn))
      (weingartenFormula gN ι hinj covN ((hV x).mdifferentiableAt (by simp)) hVn
        (mlieBracket I X Y x))),
    sub_add_group_rearrange, ← map_sub, ← map_add, normalCurvatureOp_def]
  congr 3; congr 1; rw [covDerivShape_apply, covDerivShape_apply, ← hlie, map_sub]; abel

/-- Dual ambient-normal curvature split (`main.tex:547–548`). -/
theorem curvatureTensor_dual_normal_eq
    (covN : CovariantDerivative J E_N (fun y : N ↦ TangentSpace J y))
    [ContMDiffCovariantDerivative covN ∞]
    (htorDual : (gN.toNondegenerateMetric.conjugateConnection covN).IsTorsionFree)
    {X Y : Π y : M, TangentSpace I y} {V : Π y : M, TangentSpace J (ι y)} {x : M}
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y))
    (hV : ContMDiff I (I.prod 𝓘(ℝ, E_N)) ∞ (fun y : M ↦ TotalSpace.mk' E_N
      (E := (ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y (V y)))
    (hVn : ∀ᶠ y in 𝓝 x, IsNormalVector gN ι y (V y)) :
    let covN' := gN.toNondegenerateMetric.conjugateConnection covN
    covN'.curvatureTensor (ι x) (mfderiv I J ι x (X x)) (mfderiv I J ι x (Y x)) (V x) =
      mfderiv I J ι x (-covDerivShape gN ι hinj covN' V Y x (X x) +
          covDerivShape gN ι hinj covN' V X x (Y x)) + normalCurvatureOp gN ι hinj covN' X Y V x -
        secondFundForm gN ι hinj covN' x (X x) (shapeOp gN ι hinj covN' x (V x) (Y x)) +
        secondFundForm gN ι hinj covN' x (Y x) (shapeOp gN ι hinj covN' x (V x) (X x)) :=
  curvatureTensor_normal_eq gN ι hinj htorDual hX hY hV hVn

/-- `Takano:prop:1c` (Ricci equation relative to `∇~`, `main.tex:559–563`). -/
theorem prop_1c_ricci {covN : CovariantDerivative J E_N (fun y : N ↦ TangentSpace J y)}
    [ContMDiffCovariantDerivative covN ∞] (htor : covN.IsTorsionFree)
    (htorDual : (gN.toNondegenerateMetric.conjugateConnection covN).IsTorsionFree)
    {X Y : Π y : M, TangentSpace I y} {V : Π y : M, TangentSpace J (ι y)} {x : M}
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y))
    (hV : ContMDiff I (I.prod 𝓘(ℝ, E_N)) ∞ (fun y : M ↦ TotalSpace.mk' E_N
      (E := (ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y (V y)))
    (hVn : ∀ᶠ y in 𝓝 x, IsNormalVector gN ι y (V y))
    {U : TangentSpace J (ι x)} (hU : IsNormalVector gN ι x U) :
    let covN' := gN.toNondegenerateMetric.conjugateConnection covN
    let gM := inducedMetric gN ι hinj
    gN.inner (ι x)
        (covN.curvatureTensor (ι x) (mfderiv I J ι x (X x)) (mfderiv I J ι x (Y x)) (V x)) U =
      gN.inner (ι x) (normalCurvatureOp gN ι hinj covN X Y V x) U +
        gM.inner x (shapeOp gN ι hinj covN' x U (shapeOp gN ι hinj covN x (V x) (X x)) -
          shapeOp gN ι hinj covN x (V x) (shapeOp gN ι hinj covN' x U (X x))) (Y x) := by
  intro covN' gM; rw [curvatureTensor_normal_eq gN ι hinj htor hX hY hV hVn]
  simp only [map_add, map_sub, add_apply, sub_apply, hU.inner_mfderiv_eq_zero, zero_add,
    inner_secondFundForm_eq_shapeOp_dual]
  rw [shapeOp_self_adjoint gN ι hinj htorDual, gM.symm x (Y x),
    gM.symm x (shapeOp gN ι hinj covN x (V x) (X x)), shapeOp_dual_self_adjoint gN ι hinj htor,
    gM.symm x (Y x)]; ring

/-- `Takano:prop:1d` (Ricci equation relative to `∇~*`, `main.tex:566–570`). -/
theorem prop_1d_ricci {covN : CovariantDerivative J E_N (fun y : N ↦ TangentSpace J y)}
    [ContMDiffCovariantDerivative covN ∞] (htor : covN.IsTorsionFree)
    (htorDual : (gN.toNondegenerateMetric.conjugateConnection covN).IsTorsionFree)
    {X Y : Π y : M, TangentSpace I y} {V : Π y : M, TangentSpace J (ι y)} {x : M}
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y))
    (hV : ContMDiff I (I.prod 𝓘(ℝ, E_N)) ∞ (fun y : M ↦ TotalSpace.mk' E_N
      (E := (ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y (V y)))
    (hVn : ∀ᶠ y in 𝓝 x, IsNormalVector gN ι y (V y))
    {U : TangentSpace J (ι x)} (hU : IsNormalVector gN ι x U) :
    let covN' := gN.toNondegenerateMetric.conjugateConnection covN
    let gM := inducedMetric gN ι hinj
    gN.inner (ι x)
        (covN'.curvatureTensor (ι x) (mfderiv I J ι x (X x)) (mfderiv I J ι x (Y x)) (V x)) U =
      gN.inner (ι x) (normalCurvatureOp gN ι hinj covN' X Y V x) U +
        gM.inner x (shapeOp gN ι hinj covN x U (shapeOp gN ι hinj covN' x (V x) (X x)) -
          shapeOp gN ι hinj covN' x (V x) (shapeOp gN ι hinj covN x U (X x))) (Y x) := by
  have h := prop_1c_ricci gN ι hinj htorDual
    (by rwa [gN.toNondegenerateMetric.conjugateConnection_conjugateConnection]) hX hY hV hVn hU
  rwa [gN.toNondegenerateMetric.conjugateConnection_conjugateConnection] at h

end GaussCodazziRicci

/-! ### 3. Product-Structure Curvature Equations (`Takano:prop:1e` & Dual `Corollary`) -/

section ProductSubmanifoldCurvature

variable [T2Space M] [T2Space N]
  (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
  (ι : C^∞⟮I, M; J, N⟯) (hinj : ∀ x : M, Function.Injective (mfderiv I J ι x))
  {covN : CovariantDerivative J E_N (fun y : N ↦ TangentSpace J y)}
  [ContMDiffCovariantDerivative covN ∞] (S : AlmostProductLikeStructure J N gN)
  (hloc : IsLocallyProductLike S covN)

include S hloc

/-- `Takano:prop:1e`, equation 1 (`main.tex:578–580`). -/
theorem prop_1e_1 {X Y Z : Π y : M, TangentSpace I y} {x : M}
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z)) :
    let covM := inducedCov gN ι hinj covN; let σ := secondFundForm gN ι hinj covN
    let A := shapeOp gN ι hinj covN; let f := submF gN ι hinj S; let h := submH gN ι hinj S
    let t := submT gN ι hinj S; let hZsec : Π y : M, TangentSpace J (ι y) := fun y ↦ h y (Z y)
    covM.curvatureTensor x (X x) (Y x) (f x (Z x)) - A x (σ x (Y x) (f x (Z x))) (X x) +
        A x (σ x (X x) (f x (Z x))) (Y x) - covDerivShape gN ι hinj covN hZsec Y x (X x) +
        covDerivShape gN ι hinj covN hZsec X x (Y x) =
      f x (covM.curvatureTensor x (X x) (Y x) (Z x)) - f x (A x (σ x (Y x) (Z x)) (X x)) +
        f x (A x (σ x (X x) (Z x)) (Y x)) + t x (covDerivSigma gN ι hinj covN x (X x) (Y x) (Z x) -
          covDerivSigma gN ι hinj covN x (Y x) (X x) (Z x)) := by
  have htor := ((isLocallyProductLike_def S covN).mp hloc).1.isTorsionFree
  have hcomm := (hloc.F_curvatureTensor (ι x) (mfderiv I J ι x (X x)) (mfderiv I J ι x (Y x))
    (mfderiv I J ι x (Z x))).symm; rw [F_mfderiv_eq_submF_add_submH gN ι hinj S x (Z x), map_add,
    curvatureTensor_tangent_eq gN ι hinj htor x (X x) (Y x) (submF gN ι hinj S x (Z x)),
    curvatureTensor_normal_eq (x := x) (V := fun y ↦ submH gN ι hinj S y (Z y)) gN ι hinj htor hX
      hY ((contMDiff_submH gN ι hinj S).clm_bundle_apply (F₁ := E_M) (F₂ := E_N)
        (E₁ := TangentSpace I) (E₂ := Pb ι) hZ)
      (Filter.Eventually.of_forall fun y ↦ isNormalVector_submH gN ι hinj S y (Z y)),
    curvatureTensor_tangent_eq gN ι hinj htor x (X x) (Y x) (Z x), map_add (S.F (ι x)),
    F_mfderiv_eq_submF_add_submH gN ι hinj S x, F_eq_submT_add_submS gN ι hinj S x] at hcomm
  have htan := congrArg (tanProj gN ι hinj x) hcomm
  simp only [map_add, map_sub, map_neg, tanProj_mfderiv, tanProj_normalCurvatureOp,
    tanProj_secondFundForm, tanProj_covDerivSigma, tanProj_submH, tanProj_submS,
    add_zero, sub_zero] at htan
  dsimp only; rw [map_sub]; exact eq_of_sub_eq_zero (by rw [← sub_eq_zero.mpr htan]; module)

/-- `Takano:prop:1e`, equation 2 (`main.tex:581–583`). -/
theorem prop_1e_2 {X Y Z : Π y : M, TangentSpace I y} {x : M}
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z)) :
    let covM := inducedCov gN ι hinj covN; let σ := secondFundForm gN ι hinj covN
    let A := shapeOp gN ι hinj covN; let f := submF gN ι hinj S; let h := submH gN ι hinj S
    let s := submS gN ι hinj S; let hZsec : Π y : M, TangentSpace J (ι y) := fun y ↦ h y (Z y)
    normalCurvatureOp gN ι hinj covN X Y hZsec x - σ x (X x) (A x (h x (Z x)) (Y x)) +
        σ x (Y x) (A x (h x (Z x)) (X x)) + covDerivSigma gN ι hinj covN x (X x) (Y x) (f x (Z x)) -
        covDerivSigma gN ι hinj covN x (Y x) (X x) (f x (Z x)) =
      h x (covM.curvatureTensor x (X x) (Y x) (Z x)) - h x (A x (σ x (Y x) (Z x)) (X x)) +
        h x (A x (σ x (X x) (Z x)) (Y x)) + s x (covDerivSigma gN ι hinj covN x (X x) (Y x) (Z x) -
          covDerivSigma gN ι hinj covN x (Y x) (X x) (Z x)) := by
  have htor := ((isLocallyProductLike_def S covN).mp hloc).1.isTorsionFree
  have hcomm := (hloc.F_curvatureTensor (ι x) (mfderiv I J ι x (X x)) (mfderiv I J ι x (Y x))
    (mfderiv I J ι x (Z x))).symm; rw [F_mfderiv_eq_submF_add_submH gN ι hinj S x (Z x), map_add,
    curvatureTensor_tangent_eq gN ι hinj htor x (X x) (Y x) (submF gN ι hinj S x (Z x)),
    curvatureTensor_normal_eq (x := x) (V := fun y ↦ submH gN ι hinj S y (Z y)) gN ι hinj htor hX
      hY ((contMDiff_submH gN ι hinj S).clm_bundle_apply (F₁ := E_M) (F₂ := E_N)
        (E₁ := TangentSpace I) (E₂ := Pb ι) hZ)
      (Filter.Eventually.of_forall fun y ↦ isNormalVector_submH gN ι hinj S y (Z y)),
    curvatureTensor_tangent_eq gN ι hinj htor x (X x) (Y x) (Z x), map_add (S.F (ι x)),
    F_mfderiv_eq_submF_add_submH gN ι hinj S x, F_eq_submT_add_submS gN ι hinj S x] at hcomm
  have hnorm := congrArg (normalProj gN ι hinj x) hcomm
  simp only [map_add, map_sub, normalProj_mfderiv, zero_add, add_zero, sub_zero,
    (isNormalVector_normalCurvatureOp ..).normalProj_eq_self,
    (isNormalVector_submH ..).normalProj_eq_self, (isNormalVector_submS ..).normalProj_eq_self,
    (isNormalVector_secondFundForm ..).normalProj_eq_self,
    (isNormalVector_covDerivSigma ..).normalProj_eq_self] at hnorm
  dsimp only; rw [map_sub]; exact eq_of_sub_eq_zero (by rw [← sub_eq_zero.mpr hnorm]; module)

/-- `Takano:prop:1e`, equation 3 (`main.tex:584–586`). -/
theorem prop_1e_3 {X Y : Π y : M, TangentSpace I y} {V : Π y : M, TangentSpace J (ι y)} {x : M}
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y))
    (hV : ContMDiff I (I.prod 𝓘(ℝ, E_N)) ∞ (fun y : M ↦ TotalSpace.mk' E_N
      (E := (ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y (V y)))
    (hVn : ∀ᶠ y in 𝓝 x, IsNormalVector gN ι y (V y)) :
    let covM := inducedCov gN ι hinj covN; let σ := secondFundForm gN ι hinj covN
    let A := shapeOp gN ι hinj covN; let f := submF gN ι hinj S; let t := submT gN ι hinj S
    let s := submS gN ι hinj S; let sVsec : Π y : M, TangentSpace J (ι y) := fun y ↦ s y (V y)
    covM.curvatureTensor x (X x) (Y x) (t x (V x)) - A x (σ x (Y x) (t x (V x))) (X x) +
        A x (σ x (X x) (t x (V x))) (Y x) - covDerivShape gN ι hinj covN sVsec Y x (X x) +
        covDerivShape gN ι hinj covN sVsec X x (Y x) =
      -f x (covDerivShape gN ι hinj covN V Y x (X x)) +
        f x (covDerivShape gN ι hinj covN V X x (Y x)) +
        t x (normalCurvatureOp gN ι hinj covN X Y V x) -
        t x (σ x (X x) (A x (V x) (Y x))) + t x (σ x (Y x) (A x (V x) (X x))) := by
  have htor := ((isLocallyProductLike_def S covN).mp hloc).1.isTorsionFree
  have hcomm := (hloc.F_curvatureTensor (ι x) (mfderiv I J ι x (X x)) (mfderiv I J ι x (Y x))
    (V x)).symm; rw [F_eq_submT_add_submS gN ι hinj S x (V x), map_add,
    curvatureTensor_tangent_eq gN ι hinj htor x (X x) (Y x) (submT gN ι hinj S x (V x)),
    curvatureTensor_normal_eq (x := x) (V := fun y ↦ submS gN ι hinj S y (V y)) gN ι hinj htor hX
      hY ((contMDiff_submS gN ι hinj S).clm_bundle_apply (F₁ := E_N) (F₂ := E_N)
        (E₁ := Pb ι) (E₂ := Pb ι) hV)
      (Filter.Eventually.of_forall fun y ↦ isNormalVector_submS gN ι hinj S y (V y)),
    curvatureTensor_normal_eq gN ι hinj htor hX hY hV hVn, map_add (S.F (ι x)),
    map_sub (S.F (ι x)), map_add (S.F (ι x)), F_mfderiv_eq_submF_add_submH gN ι hinj S x,
    F_eq_submT_add_submS gN ι hinj S x, F_eq_submT_add_submS gN ι hinj S x,
    F_eq_submT_add_submS gN ι hinj S x] at hcomm; have htan := congrArg (tanProj gN ι hinj x) hcomm
  simp only [map_add, map_sub, map_neg, tanProj_mfderiv, tanProj_normalCurvatureOp,
    tanProj_secondFundForm, tanProj_covDerivSigma, tanProj_submH, tanProj_submS,
    add_zero, sub_zero, neg_zero] at htan
  exact eq_of_sub_eq_zero (by rw [← sub_eq_zero.mpr htan]; module)

/-- `Takano:prop:1e`, equation 4 (`main.tex:587–589`). -/
theorem prop_1e_4 {X Y : Π y : M, TangentSpace I y} {V : Π y : M, TangentSpace J (ι y)} {x : M}
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y))
    (hV : ContMDiff I (I.prod 𝓘(ℝ, E_N)) ∞ (fun y : M ↦ TotalSpace.mk' E_N
      (E := (ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y (V y)))
    (hVn : ∀ᶠ y in 𝓝 x, IsNormalVector gN ι y (V y)) :
    let σ := secondFundForm gN ι hinj covN; let A := shapeOp gN ι hinj covN
    let h := submH gN ι hinj S; let t := submT gN ι hinj S; let s := submS gN ι hinj S
    let sVsec : Π y : M, TangentSpace J (ι y) := fun y ↦ s y (V y)
    normalCurvatureOp gN ι hinj covN X Y sVsec x - σ x (X x) (A x (s x (V x)) (Y x)) +
        σ x (Y x) (A x (s x (V x)) (X x)) + covDerivSigma gN ι hinj covN x (X x) (Y x) (t x (V x)) -
        covDerivSigma gN ι hinj covN x (Y x) (X x) (t x (V x)) =
      s x (normalCurvatureOp gN ι hinj covN X Y V x) - s x (σ x (X x) (A x (V x) (Y x))) +
        s x (σ x (Y x) (A x (V x) (X x))) - h x (covDerivShape gN ι hinj covN V Y x (X x)) +
        h x (covDerivShape gN ι hinj covN V X x (Y x)) := by
  have htor := ((isLocallyProductLike_def S covN).mp hloc).1.isTorsionFree
  have hcomm := (hloc.F_curvatureTensor (ι x) (mfderiv I J ι x (X x)) (mfderiv I J ι x (Y x))
    (V x)).symm; rw [F_eq_submT_add_submS gN ι hinj S x (V x), map_add,
    curvatureTensor_tangent_eq gN ι hinj htor x (X x) (Y x) (submT gN ι hinj S x (V x)),
    curvatureTensor_normal_eq (x := x) (V := fun y ↦ submS gN ι hinj S y (V y)) gN ι hinj htor hX
      hY ((contMDiff_submS gN ι hinj S).clm_bundle_apply (F₁ := E_N) (F₂ := E_N)
        (E₁ := Pb ι) (E₂ := Pb ι) hV)
      (Filter.Eventually.of_forall fun y ↦ isNormalVector_submS gN ι hinj S y (V y)),
    curvatureTensor_normal_eq gN ι hinj htor hX hY hV hVn, map_add (S.F (ι x)),
    map_sub (S.F (ι x)), map_add (S.F (ι x)), F_mfderiv_eq_submF_add_submH gN ι hinj S x,
    F_eq_submT_add_submS gN ι hinj S x, F_eq_submT_add_submS gN ι hinj S x,
    F_eq_submT_add_submS gN ι hinj S x] at hcomm
  have hnorm := congrArg (normalProj gN ι hinj x) hcomm
  simp only [map_add, map_sub, map_neg, normalProj_mfderiv, zero_add, add_zero, sub_zero, neg_zero,
    (isNormalVector_normalCurvatureOp ..).normalProj_eq_self,
    (isNormalVector_submH ..).normalProj_eq_self, (isNormalVector_submS ..).normalProj_eq_self,
    (isNormalVector_secondFundForm ..).normalProj_eq_self,
    (isNormalVector_covDerivSigma ..).normalProj_eq_self] at hnorm
  exact eq_of_sub_eq_zero (by rw [← sub_eq_zero.mpr hnorm]; module)

/-- Dual `Corollary` to `Takano:prop:1e`, equation 1 (`main.tex:596–598`). -/
theorem cor_prop_1e_1 {X Y Z : Π y : M, TangentSpace I y} {x : M}
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z)) :
    let covN' := gN.toNondegenerateMetric.conjugateConnection covN
    let covM' := (inducedMetric gN ι hinj).toNondegenerateMetric.conjugateConnection
      (inducedCov gN ι hinj covN)
    let σ' := secondFundForm gN ι hinj covN'; let A' := shapeOp gN ι hinj covN'
    let f' := submF gN ι hinj S.dual; let h' := submH gN ι hinj S.dual
    let t' := submT gN ι hinj S.dual; let hZsec := fun y ↦ h' y (Z y)
    covM'.curvatureTensor x (X x) (Y x) (f' x (Z x)) - A' x (σ' x (Y x) (f' x (Z x))) (X x) +
        A' x (σ' x (X x) (f' x (Z x))) (Y x) - covDerivShape gN ι hinj covN' hZsec Y x (X x) +
        covDerivShape gN ι hinj covN' hZsec X x (Y x) =
      f' x (covM'.curvatureTensor x (X x) (Y x) (Z x)) - f' x (A' x (σ' x (Y x) (Z x)) (X x)) +
        f' x (A' x (σ' x (X x) (Z x)) (Y x)) + t' x (covDerivSigma gN ι hinj covN' x (X x) (Y x)
          (Z x) - covDerivSigma gN ι hinj covN' x (Y x) (X x) (Z x)) := by
  simpa only [inducedCov_dual_curvatureTensor] using prop_1e_1 (x := x) gN ι hinj S.dual
    ((lemma_2_locallyProductLike_iff_dual S covN).mp hloc) hX hY hZ

/-- Dual `Corollary` to `Takano:prop:1e`, equation 2 (`main.tex:599–601`). -/
theorem cor_prop_1e_2 {X Y Z : Π y : M, TangentSpace I y} {x : M}
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z)) :
    let covN' := gN.toNondegenerateMetric.conjugateConnection covN
    let covM' := (inducedMetric gN ι hinj).toNondegenerateMetric.conjugateConnection
      (inducedCov gN ι hinj covN)
    let σ' := secondFundForm gN ι hinj covN'; let A' := shapeOp gN ι hinj covN'
    let f' := submF gN ι hinj S.dual; let h' := submH gN ι hinj S.dual
    let s' := submS gN ι hinj S.dual; let hZsec := fun y ↦ h' y (Z y)
    normalCurvatureOp gN ι hinj covN' X Y hZsec x - σ' x (X x) (A' x (h' x (Z x)) (Y x)) +
        σ' x (Y x) (A' x (h' x (Z x)) (X x)) +
        covDerivSigma gN ι hinj covN' x (X x) (Y x) (f' x (Z x)) -
        covDerivSigma gN ι hinj covN' x (Y x) (X x) (f' x (Z x)) =
      h' x (covM'.curvatureTensor x (X x) (Y x) (Z x)) - h' x (A' x (σ' x (Y x) (Z x)) (X x)) +
        h' x (A' x (σ' x (X x) (Z x)) (Y x)) + s' x (covDerivSigma gN ι hinj covN' x (X x) (Y x)
          (Z x) - covDerivSigma gN ι hinj covN' x (Y x) (X x) (Z x)) := by
  simpa only [inducedCov_dual_curvatureTensor] using prop_1e_2 (x := x) gN ι hinj S.dual
    ((lemma_2_locallyProductLike_iff_dual S covN).mp hloc) hX hY hZ

/-- Dual `Corollary` to `Takano:prop:1e`, equation 3 (`main.tex:602–604`, noting `(R^\perp)^*` in
`main.tex:604` stands for `(R^*)^\perp`). -/
theorem cor_prop_1e_3 {X Y : Π y : M, TangentSpace I y} {V : Π y : M, TangentSpace J (ι y)} {x : M}
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y))
    (hV : ContMDiff I (I.prod 𝓘(ℝ, E_N)) ∞ (fun y : M ↦ TotalSpace.mk' E_N
      (E := (ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y (V y)))
    (hVn : ∀ᶠ y in 𝓝 x, IsNormalVector gN ι y (V y)) :
    let covN' := gN.toNondegenerateMetric.conjugateConnection covN
    let covM' := (inducedMetric gN ι hinj).toNondegenerateMetric.conjugateConnection
      (inducedCov gN ι hinj covN)
    let σ' := secondFundForm gN ι hinj covN'; let A' := shapeOp gN ι hinj covN'
    let f' := submF gN ι hinj S.dual; let t' := submT gN ι hinj S.dual
    let s' := submS gN ι hinj S.dual; let sVsec := fun y ↦ s' y (V y)
    covM'.curvatureTensor x (X x) (Y x) (t' x (V x)) - A' x (σ' x (Y x) (t' x (V x))) (X x) +
        A' x (σ' x (X x) (t' x (V x))) (Y x) - covDerivShape gN ι hinj covN' sVsec Y x (X x) +
        covDerivShape gN ι hinj covN' sVsec X x (Y x) =
      -f' x (covDerivShape gN ι hinj covN' V Y x (X x)) +
        f' x (covDerivShape gN ι hinj covN' V X x (Y x)) +
        t' x (normalCurvatureOp gN ι hinj covN' X Y V x) -
        t' x (σ' x (X x) (A' x (V x) (Y x))) + t' x (σ' x (Y x) (A' x (V x) (X x))) := by
  simpa only [inducedCov_dual_curvatureTensor] using prop_1e_3 (x := x) gN ι hinj S.dual
    ((lemma_2_locallyProductLike_iff_dual S covN).mp hloc) hX hY hV hVn

/-- Dual `Corollary` to `Takano:prop:1e`, equation 4 (`main.tex:605–607`, noting the minor source
typo `s^*((R^*)^\perp(X,Y),V)` in `main.tex:606` with an extraneous comma inside the application
of `s^*`). -/
theorem cor_prop_1e_4 {X Y : Π y : M, TangentSpace I y} {V : Π y : M, TangentSpace J (ι y)} {x : M}
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y))
    (hV : ContMDiff I (I.prod 𝓘(ℝ, E_N)) ∞ (fun y : M ↦ TotalSpace.mk' E_N
      (E := (ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y (V y)))
    (hVn : ∀ᶠ y in 𝓝 x, IsNormalVector gN ι y (V y)) :
    let covN' := gN.toNondegenerateMetric.conjugateConnection covN
    let σ' := secondFundForm gN ι hinj covN'; let A' := shapeOp gN ι hinj covN'
    let h' := submH gN ι hinj S.dual; let t' := submT gN ι hinj S.dual
    let s' := submS gN ι hinj S.dual; let sVsec := fun y ↦ s' y (V y)
    normalCurvatureOp gN ι hinj covN' X Y sVsec x - σ' x (X x) (A' x (s' x (V x)) (Y x)) +
        σ' x (Y x) (A' x (s' x (V x)) (X x)) +
        covDerivSigma gN ι hinj covN' x (X x) (Y x) (t' x (V x)) -
        covDerivSigma gN ι hinj covN' x (Y x) (X x) (t' x (V x)) =
      s' x (normalCurvatureOp gN ι hinj covN' X Y V x) - s' x (σ' x (X x) (A' x (V x) (Y x))) +
        s' x (σ' x (Y x) (A' x (V x) (X x))) - h' x (covDerivShape gN ι hinj covN' V Y x (X x)) +
        h' x (covDerivShape gN ι hinj covN' V X x (Y x)) :=
  prop_1e_4 gN ι hinj S.dual ((lemma_2_locallyProductLike_iff_dual S covN).mp hloc) hX hY hV hVn

end ProductSubmanifoldCurvature

/-! ### 4. Condition `(o)` Submanifold Equations and Sharp Classification (`main.tex:623–678`) -/

section ConditionO

variable (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
  (ι : C^∞⟮I, M; J, N⟯) (hinj : ∀ x : M, Function.Injective (mfderiv I J ι x))

private theorem inner_mfderiv_F_mfderiv (S : AlmostProductLikeStructure J N gN) (x : M)
    (a b : TangentSpace I x) : gN.inner (ι x) (mfderiv I J ι x a) (S.F (ι x) (mfderiv I J ι x b)) =
      (inducedMetric gN ι hinj).inner x a (submF gN ι hinj S x b) := by
  rw [F_mfderiv_eq_submF_add_submH gN ι hinj S x b, map_add,
    (isNormalVector_submH gN ι hinj S x b).inner_mfderiv_eq_zero, add_zero, inducedMetric_inner]

private theorem inner_F_mfderiv_mfderiv (S : AlmostProductLikeStructure J N gN) (x : M)
    (a b : TangentSpace I x) : gN.inner (ι x) (S.F (ι x) (mfderiv I J ι x a)) (mfderiv I J ι x b) =
      (inducedMetric gN ι hinj).inner x (submF gN ι hinj S x a) b := by
  rw [gN.symm, inner_mfderiv_F_mfderiv, (inducedMetric gN ι hinj).symm]

private theorem productSpaceFormTensor_mfderiv_eval
    (S : AlmostProductLikeStructure J N gN) (c : ℝ) (x : M) (u v w : TangentSpace I x) :
    let gM := inducedMetric gN ι hinj; let f := submF gN ι hinj S x; let h := submH gN ι hinj S x
    productSpaceFormTensor S c (ι x) (mfderiv I J ι x u) (mfderiv I J ι x v) (mfderiv I J ι x w) =
      mfderiv I J ι x (c • (gM.inner x v w • u - gM.inner x u w • v +
          gM.inner x v (f w) • f u - gM.inner x u (f w) • f v +
          (gM.inner x (f u) v - gM.inner x u (f v)) • f w)) +
        c • (gM.inner x v (f w) • h u - gM.inner x u (f w) • h v +
          (gM.inner x (f u) v - gM.inner x u (f v)) • h w) := by
  have hF := inner_mfderiv_F_mfderiv gN ι hinj S x
  rw [productSpaceFormTensor_apply, hF, hF, hF, inner_F_mfderiv_mfderiv gN ι hinj S x,
    ← inducedMetric_inner gN ι hinj, ← inducedMetric_inner gN ι hinj,
    F_mfderiv_eq_submF_add_submH gN ι hinj S x u, F_mfderiv_eq_submF_add_submH gN ι hinj S x v,
    F_mfderiv_eq_submF_add_submH gN ι hinj S x w]
  simp only [map_smul, map_add, map_sub, smul_add, smul_sub]; module

private theorem productSpaceFormTensor_normal_eval
    (S : AlmostProductLikeStructure J N gN) (c : ℝ) {x : M} (u v : TangentSpace I x)
    {w : TangentSpace J (ι x)} (hw : IsNormalVector gN ι x w) :
    let gM := inducedMetric gN ι hinj; let f := submF gN ι hinj S x
    let h := submH gN ι hinj S x; let t := submT gN ι hinj S x; let s := submS gN ι hinj S x
    productSpaceFormTensor S c (ι x) (mfderiv I J ι x u) (mfderiv I J ι x v) w =
      mfderiv I J ι x (c • (gM.inner x v (t w) • f u - gM.inner x u (t w) • f v +
          (gM.inner x (f u) v - gM.inner x u (f v)) • t w)) +
        c • (gM.inner x v (t w) • h u - gM.inner x u (t w) • h v +
          (gM.inner x (f u) v - gM.inner x u (f v)) • s w) := by
  have hFw (a : TangentSpace I x) : gN.inner (ι x) (mfderiv I J ι x a) (S.F (ι x) w) =
      (inducedMetric gN ι hinj).inner x a (submT gN ι hinj S x w) := by
    rw [F_eq_submT_add_submS gN ι hinj S x w, map_add,
      (isNormalVector_submS gN ι hinj S x w).inner_mfderiv_eq_zero, add_zero, inducedMetric_inner]
  rw [productSpaceFormTensor_apply, hw.inner_mfderiv_eq_zero v, hw.inner_mfderiv_eq_zero u,
    zero_smul, zero_smul, sub_zero, zero_add, hFw, hFw, inner_mfderiv_F_mfderiv gN ι hinj S x,
    inner_F_mfderiv_mfderiv gN ι hinj S x, F_mfderiv_eq_submF_add_submH gN ι hinj S x u,
    F_mfderiv_eq_submF_add_submH gN ι hinj S x v, F_eq_submT_add_submS gN ι hinj S x w]
  simp only [map_smul, map_add, map_sub, smul_add, smul_sub]; module

section ConditionOEquations

variable [T2Space M] [T2Space N] {covN : CovariantDerivative J E_N (fun y : N ↦ TangentSpace J y)}
  [ContMDiffCovariantDerivative covN ∞] (htor : covN.IsTorsionFree)
  (S : AlmostProductLikeStructure J N gN) {c : ℝ} (ho : SatisfiesProductSpaceForm S covN c)

include htor ho

/-- Condition `(o)` submanifold equation 1 (`main.tex:626–627`). -/
theorem subm_o_eq_1 (x : M) (u v w : TangentSpace I x) :
    let gM := inducedMetric gN ι hinj; let covM := inducedCov gN ι hinj covN
    let σ := secondFundForm gN ι hinj covN; let A := shapeOp gN ι hinj covN
    let f := submF gN ι hinj S x
    covM.curvatureTensor x u v w =
      c • (gM.inner x v w • u - gM.inner x u w • v + gM.inner x v (f w) • f u -
          gM.inner x u (f w) • f v + (gM.inner x (f u) v - gM.inner x u (f v)) • f w) +
        A x (σ x v w) u - A x (σ x u w) v := by
  have hcurv := curvatureTensor_tangent_eq gN ι hinj htor x u v w
  rw [(satisfiesProductSpaceForm_iff_eq_tensor S covN c).mp ho (ι x),
    productSpaceFormTensor_mfderiv_eval gN ι hinj S c x u v w] at hcurv
  have htan := congrArg (tanProj gN ι hinj x) hcurv
  simp only [map_add, map_sub, map_smul, tanProj_mfderiv, tanProj_submH, tanProj_covDerivSigma,
    smul_zero, add_zero, sub_zero] at htan
  exact eq_of_sub_eq_zero (by rw [← sub_eq_zero.mpr htan.symm]; module)

/-- Condition `(o)` submanifold equation 2 (`main.tex:628–629`). -/
theorem subm_o_eq_2 (x : M) (u v w : TangentSpace I x) :
    let gM := inducedMetric gN ι hinj; let f := submF gN ι hinj S x; let h := submH gN ι hinj S x
    covDerivSigma gN ι hinj covN x u v w - covDerivSigma gN ι hinj covN x v u w =
      c • (gM.inner x v (f w) • h u - gM.inner x u (f w) • h v +
        (gM.inner x (f u) v - gM.inner x u (f v)) • h w) := by
  have hcod := prop_1a_codazzi gN ι hinj htor x u v w
  rw [(satisfiesProductSpaceForm_iff_eq_tensor S covN c).mp ho (ι x),
    productSpaceFormTensor_mfderiv_eval gN ι hinj S c x u v w, normalProj_mfderiv_add_normal _
      ((((isNormalVector_submH ..).smul _).sub ((isNormalVector_submH ..).smul _)).add
        ((isNormalVector_submH ..).smul _) |>.smul c)] at hcod; exact hcod.symm

/-- Condition `(o)` submanifold equation 3 (`main.tex:630–631`). -/
theorem subm_o_eq_3 {X Y : Π y : M, TangentSpace I y} {V : Π y : M, TangentSpace J (ι y)} {x : M}
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y))
    (hV : ContMDiff I (I.prod 𝓘(ℝ, E_N)) ∞ (fun y : M ↦ TotalSpace.mk' E_N
      (E := (ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y (V y)))
    (hVn : ∀ᶠ y in 𝓝 x, IsNormalVector gN ι y (V y)) :
    let gM := inducedMetric gN ι hinj; let f := submF gN ι hinj S x; let t := submT gN ι hinj S x
    covDerivShape gN ι hinj covN V Y x (X x) - covDerivShape gN ι hinj covN V X x (Y x) =
      c • (-gM.inner x (Y x) (t (V x)) • f (X x) + gM.inner x (X x) (t (V x)) • f (Y x) -
        (gM.inner x (f (X x)) (Y x) - gM.inner x (X x) (f (Y x))) • t (V x)) := by
  have hcurv := curvatureTensor_normal_eq gN ι hinj htor hX hY hV hVn
  rw [(satisfiesProductSpaceForm_iff_eq_tensor S covN c).mp ho (ι x),
    productSpaceFormTensor_normal_eval gN ι hinj S c (X x) (Y x) hVn.self_of_nhds] at hcurv
  have htan := congrArg (tanProj gN ι hinj x) hcurv
  simp only [map_add, map_sub, map_smul, tanProj_mfderiv, tanProj_submH, tanProj_submS,
    tanProj_normalCurvatureOp, tanProj_secondFundForm, smul_zero, add_zero, sub_zero] at htan
  exact eq_of_sub_eq_zero (by rw [← sub_eq_zero.mpr htan]; module)

/-- Condition `(o)` submanifold equation 4 (`main.tex:632–633`, noting that `main.tex:632`
omitted the `-` sign between `R^\perp(X, Y) V` and `\sigma(X, A_V Y)`). -/
theorem subm_o_eq_4 {X Y : Π y : M, TangentSpace I y} {V : Π y : M, TangentSpace J (ι y)} {x : M}
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y))
    (hV : ContMDiff I (I.prod 𝓘(ℝ, E_N)) ∞ (fun y : M ↦ TotalSpace.mk' E_N
      (E := (ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y (V y)))
    (hVn : ∀ᶠ y in 𝓝 x, IsNormalVector gN ι y (V y)) :
    let gM := inducedMetric gN ι hinj; let σ := secondFundForm gN ι hinj covN
    let A := shapeOp gN ι hinj covN; let f := submF gN ι hinj S x
    let h := submH gN ι hinj S x; let t := submT gN ι hinj S x; let s := submS gN ι hinj S x
    normalCurvatureOp gN ι hinj covN X Y V x - σ x (X x) (A x (V x) (Y x)) +
        σ x (Y x) (A x (V x) (X x)) =
      c • (gM.inner x (Y x) (t (V x)) • h (X x) - gM.inner x (X x) (t (V x)) • h (Y x) +
        (gM.inner x (f (X x)) (Y x) - gM.inner x (X x) (f (Y x))) • s (V x)) := by
  have hcurv := curvatureTensor_normal_eq gN ι hinj htor hX hY hV hVn
  rw [(satisfiesProductSpaceForm_iff_eq_tensor S covN c).mp ho (ι x),
    productSpaceFormTensor_normal_eval gN ι hinj S c (X x) (Y x) hVn.self_of_nhds] at hcurv
  simpa only [map_add, map_sub, map_smul, normalProj_mfderiv, smul_zero, zero_add, add_zero,
    sub_zero, (isNormalVector_normalCurvatureOp ..).normalProj_eq_self,
    (isNormalVector_secondFundForm ..).normalProj_eq_self,
    (isNormalVector_submH ..).normalProj_eq_self,
    (isNormalVector_submS ..).normalProj_eq_self] using
      (congrArg (normalProj gN ι hinj x) hcurv).symm

end ConditionOEquations

private theorem pointwise_submH_or_submF_eq_zero
    (S : AlmostProductLikeStructure J N gN) (hdim : 2 ≤ Module.finrank ℝ E_M) (p : M)
    (heq : let gM := inducedMetric gN ι hinj; let f := submF gN ι hinj S p
      let h := submH gN ι hinj S p; ∀ u v w : TangentSpace I p,
        gM.inner p v (f w) • h u - gM.inner p u (f w) • h v +
          (gM.inner p (f u) v - gM.inner p u (f v)) • h w = 0) :
    submH gN ι hinj S p = 0 ∨ submF gN ι hinj S p = 0 := by
  by_cases hH : submH gN ι hinj S p = 0; · exact Or.inl hH
  right; obtain ⟨u₀, hu₀⟩ := not_forall.mp (mt ContinuousLinearMap.ext hH)
  simp only [zero_apply] at hu₀
  let gM := inducedMetric gN ι hinj; let f := submF gN ι hinj S p; let h := submH gN ι hinj S p
  have hinj_h : Function.Injective h := (injective_iff_map_eq_zero h).mpr fun y hy ↦ by_contra
    fun hy_ne ↦ by
      have h0 := submH_submF_add_submS_submH gN ι hinj S p y
      have hfy : f (f y) = y := by dsimp only [f]; rw [submF_sq_apply, hy, map_zero, sub_zero]
      have hhfy : h (f y) = 0 := by dsimp only [f, h] at hy ⊢; rwa [hy, map_zero, add_zero] at h0
      have hs := heq u₀ y (f y); rw [hfy, hy, hhfy, smul_zero, sub_zero, smul_zero, add_zero] at hs
      exact (smul_eq_zero.mp hs).elim (fun hg ↦ (gM.pos p y hy_ne).ne' hg) hu₀
  have hT (u v w : TangentSpace I p) : gM.inner p v (f w) • u - gM.inner p u (f w) • v +
      (gM.inner p (f u) v - gM.inner p u (f v)) • w = 0 :=
    hinj_h (by simpa only [map_add, map_sub, map_smul, map_zero] using heq u v w)
  have hind (u v : TangentSpace I p) (hli : LinearIndependent ℝ ![u, v]) :
      gM.inner p v (f v) = 0 ∧ gM.inner p (f u) v = 2 * gM.inner p u (f v) :=
    have hc := (Fintype.linearIndependent_iff.mp hli)
      ![gM.inner p v (f v), gM.inner p (f u) v - 2 * gM.inner p u (f v)] (by
        simpa [Fin.sum_univ_two] using (show gM.inner p v (f v) • u +
          (gM.inner p (f u) v - 2 * gM.inner p u (f v)) • v = 0 by rw [← hT u v v]; module))
    ⟨hc 0, sub_eq_zero.mp (hc 1)⟩
  have hdep {a b : TangentSpace I p} (hb : b ≠ 0) (hnl : ¬LinearIndependent ℝ ![a, b]) :
      ∃ r : ℝ, a = r • b := by
    rw [Fintype.linearIndependent_iff] at hnl; push Not at hnl; obtain ⟨c, hc, i₀, hi₀⟩ := hnl
    have hc' : c 0 • a + c 1 • b = 0 := by simpa [Fin.sum_univ_two] using hc
    have hc0 : c 0 ≠ 0 := fun hz ↦ by
      rw [hz, zero_smul, zero_add] at hc'
      have := (smul_eq_zero.mp hc').resolve_right hb; fin_cases i₀ <;> contradiction
    exact ⟨-((c 0)⁻¹ * c 1), by rw [← inv_smul_smul₀ hc0 a, eq_neg_of_add_eq_zero_left hc',
      smul_neg, smul_smul, neg_smul]⟩
  have hquad (v : TangentSpace I p) : gM.inner p v (f v) = 0 := by
    by_cases hv0 : v = 0; · subst hv0; simp
    obtain ⟨w, hw⟩ : ∃ w, w ∉ Submodule.span ℝ ({v} : Set (TangentSpace I p)) := by
      by_contra hall; push Not at hall; have h1 := (finrank_span_singleton (K := ℝ) hv0).le
      have h2 := (tangentSpaceCastModel I p).toLinearEquiv.finrank_eq
      rw [show Submodule.span ℝ ({v} : Set (TangentSpace I p)) = ⊤ from
        eq_top_iff.mpr fun w _ ↦ hall w, finrank_top] at h1; omega
    exact (hind w v (by_contra fun hnl ↦ hw (Submodule.mem_span_singleton.mpr
      (let ⟨r, hr⟩ := hdep hv0 hnl; ⟨r, hr.symm⟩)))).1
  have hiz (u v : TangentSpace I p) : gM.inner p u (f v) = 0 := by
    by_cases hli : LinearIndependent ℝ ![u, v]
    · have hfun : ![u, v] ∘ Equiv.swap (0 : Fin 2) 1 = ![v, u] := by ext i; fin_cases i <;> rfl
      have h2 := (hind v u (hfun ▸ hli.comp _ (Equiv.swap (0 : Fin 2) 1).injective)).2
      rw [gM.symm p (f v) u, gM.symm p v (f u)] at h2; linarith [(hind u v hli).2]
    · by_cases hv0 : v = 0; · subst hv0; simp
      obtain ⟨r, hr⟩ := hdep hv0 hli; rw [hr, map_smul, smul_apply, hquad v, smul_zero]
  ext v; rw [zero_apply]; by_contra hne; exact (gM.pos p (f v) hne).ne' (hiz (f v) v)

variable [T2Space M] [T2Space N]

omit [T2Space N] in
private theorem isClosed_submH_eq_zero (S : AlmostProductLikeStructure J N gN) :
    IsClosed {p : M | submH gN ι hinj S p = 0} := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]; intro p₀ hp₀
  obtain ⟨u₀, hu₀⟩ := not_forall.mp (mt ContinuousLinearMap.ext hp₀); simp only [zero_apply] at hu₀
  obtain ⟨U, hU, hUp₀⟩ := exists_contMDiff_section_eq I E_M ∞ u₀
  have hH : ContMDiff I (J.prod 𝓘(ℝ, E_N)) ∞
      (fun y : M ↦ TotalSpace.mk' E_N (E := TangentSpace J) (ι y) (submH gN ι hinj S y (U y))) :=
    (Bundle.Pullback.contMDiff_lift ι ι.contMDiff).comp ((contMDiff_submH gN ι hinj
      S).clm_bundle_apply (F₁ := E_M) (F₂ := E_N) (E₁ := TangentSpace I) (E₂ := Pb ι) hU)
  have hf : ContMDiffAt I 𝓘(ℝ) ∞
      (fun y ↦ gN.inner (ι y) (submH gN ι hinj S y (U y)) (submH gN ι hinj S y (U y))) p₀ := by
    simpa using (contMDiffAt_totalSpace_iff.mp (ContMDiffAt.clm_bundle_apply₂
      (F₃ := ℝ) (E₃ := fun _ : N ↦ ℝ) ((gN.contMDiff (ι p₀)).comp p₀ ι.contMDiff.contMDiffAt)
      (hH p₀) (hH p₀))).2
  filter_upwards [hf.continuousAt.eventually_ne (gN.pos (ι p₀) _ (by rwa [hUp₀])).ne'] with y hy hz
  exact hy (by simp only [Set.mem_ofPred_eq] at hz; simp only [hz, zero_apply, map_zero])

omit [T2Space N] in
private theorem isClosed_submF_eq_zero (S : AlmostProductLikeStructure J N gN) :
    IsClosed {p : M | submF gN ι hinj S p = 0} := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]; intro p₀ hp₀
  obtain ⟨u₀, hu₀⟩ := not_forall.mp (mt ContinuousLinearMap.ext hp₀); simp only [zero_apply] at hu₀
  obtain ⟨U, hU, hUp₀⟩ := exists_contMDiff_section_eq I E_M ∞ u₀
  let gM := inducedMetric gN ι hinj; have hFU := (contMDiff_submF gN ι hinj S).clm_bundle_apply hU
  have hf : ContMDiffAt I 𝓘(ℝ) ∞
      (fun y ↦ gM.inner y (submF gN ι hinj S y (U y)) (submF gN ι hinj S y (U y))) p₀ := by
    simpa using (contMDiffAt_totalSpace_iff.mp (ContMDiffAt.clm_bundle_apply₂ (F₃ := ℝ)
      (E₃ := fun _ : M ↦ ℝ) (gM.contMDiff p₀) (hFU p₀) (hFU p₀))).2
  filter_upwards [hf.continuousAt.eventually_ne (gM.pos p₀ _ (by rwa [hUp₀])).ne'] with y hy hz
  exact hy (by simp only [Set.mem_ofPred_eq] at hz; simp only [hz, zero_apply, map_zero])

section SharpClassification

variable {covN : CovariantDerivative J E_N (fun y : N ↦ TangentSpace J y)}
  [ContMDiffCovariantDerivative covN ∞] (S : AlmostProductLikeStructure J N gN) {c : ℝ}
  (hloc : IsLocallyProductLike S covN) (ho : SatisfiesProductSpaceForm S covN c)
  [ConnectedSpace M] (hdim : 2 ≤ Module.finrank ℝ E_M)

include hloc ho hdim

/-- Sharp classification under parallel second fundamental form (`main.tex:646–653`) assuming
`2 ≤ Module.finrank ℝ E_M` and `[ConnectedSpace M]`: `c = 0`, `M` is `F`-invariant, or `M` is
`F`-anti-invariant. -/
theorem thm_646_sharp
    (hpar : ∀ (x : M) (u v w : TangentSpace I x), covDerivSigma gN ι hinj covN x u v w = 0) :
    c = 0 ∨ IsFInvariant gN ι S ∨ IsFAntiInvariant gN ι S := by
  by_cases hc : c = 0; · exact Or.inl hc
  right; have htor := ((isLocallyProductLike_def S covN).mp hloc).1.isTorsionFree
  let A : Set M := {p | submH gN ι hinj S p = 0}; let B : Set M := {p | submF gN ι hinj S p = 0}
  have hpt : ∀ p : M, p ∈ A ∨ p ∈ B := fun p ↦
    pointwise_submH_or_submF_eq_zero gN ι hinj S hdim p fun u v w ↦ by
      have h2 := subm_o_eq_2 gN ι hinj htor S ho p u v w
      rw [hpar, hpar, sub_self, eq_comm] at h2; exact (smul_eq_zero.mp h2).resolve_left hc
  have hdisj : ∀ p : M, ¬ (p ∈ A ∧ p ∈ B) := fun p ⟨hHp, hFp⟩ ↦ by
    dsimp only [A, B, Set.mem_ofPred_eq] at hHp hFp
    have : Nontrivial (TangentSpace I p) := Module.finrank_pos_iff.mp (by
      rw [(tangentSpaceCastModel I p).toLinearEquiv.finrank_eq]; omega)
    obtain ⟨u, hu⟩ := exists_ne (0 : TangentSpace I p); have hsq := submF_sq_apply gN ι hinj S p u
    simp only [hHp, hFp, zero_apply, map_zero, sub_zero] at hsq; exact hu hsq.symm
  have hcomp : Aᶜ = B :=
    Set.ext fun p ↦ ⟨fun hpA ↦ (hpt p).resolve_left hpA, fun hpB hpA ↦ hdisj p ⟨hpA, hpB⟩⟩
  have hcl : IsClopen A := ⟨isClosed_submH_eq_zero gN ι hinj S,
    isClosed_compl_iff.mp (hcomp ▸ isClosed_submF_eq_zero gN ι hinj S)⟩
  rcases isClopen_iff.mp hcl with hAe | hAu
  · exact Or.inr ((isFAntiInvariant_iff_submF_eq_zero gN ι hinj S).mpr fun p ↦
      (hcomp ▸ hAe ▸ Set.mem_compl (Set.notMem_empty p) : p ∈ B))
  · exact Or.inl ((isFInvariant_iff_submH_eq_zero gN ι hinj S).mpr fun p ↦
      (hAu ▸ Set.mem_univ p : p ∈ A))

/-- Sharp corollary under total geodesicity (`main.tex:655–662`) assuming
`2 ≤ Module.finrank ℝ E_M` and `[ConnectedSpace M]`. -/
theorem cor_655_sharp (htg : IsTotallyGeodesic gN ι hinj covN) : c = 0 ∨ IsFInvariant gN ι S ∨
      (IsFAntiInvariant gN ι S ∧
        IsConstantCurvature (inducedMetric gN ι hinj) (inducedCov gN ι hinj covN) c) := by
  have hσ := (isTotallyGeodesic_iff gN ι hinj covN).mp htg
  have hpar : ∀ (x : M) (u v w : TangentSpace I x),
      covDerivSigma gN ι hinj covN x u v w = 0 := fun x u v w ↦ by
    have hz : MDifferentiableAt I (I.prod 𝓘(ℝ, E_N))
        (PbMk ι (0 : Π z : M, TangentSpace J (ι z))) x :=
      (contMDiff_zeroSection (IB := I) (n := 1) ℝ (Pb ι) x).mdifferentiableAt one_ne_zero
    have hnz : normalCov gN ι hinj covN (0 : Π y : M, TangentSpace J (ι y)) x u = 0 := by
      have h := normalCov_add gN ι hinj covN hz hz u; rw [zero_add] at h
      exact add_left_cancel (h.symm.trans (add_zero _).symm)
    rw [← FiberBundle.extend_apply_self E_M v, ← FiberBundle.extend_apply_self E_M w,
      covDerivSigma_apply_eq gN ι hinj covN (FiberBundle.mdifferentiableAt_extend I E_M v)
        (FiberBundle.mdifferentiableAt_extend I E_M w) u,
      show (fun y ↦ secondFundForm gN ι hinj covN y (FiberBundle.extend E_M v y)
        (FiberBundle.extend E_M w y)) = 0 from funext fun y ↦ by simp [hσ y], hnz, hσ x]; simp
  refine (thm_646_sharp gN ι hinj S hloc ho hdim hpar).imp_right (Or.imp_right fun hanti ↦
    ⟨hanti, ?_⟩); rw [isFAntiInvariant_iff_submF_eq_zero gN ι hinj] at hanti
  rw [isConstantCurvature_iff]; intro x u v w
  simpa only [hanti x, hσ x, zero_apply, map_zero, smul_zero, add_zero, sub_zero] using
    subm_o_eq_1 gN ι hinj ((isLocallyProductLike_def S covN).mp hloc).1.isTorsionFree S ho x u v w

/-- Dual sharp classification (`main.tex:663–671`) under `2 ≤ Module.finrank ℝ E_M` and
`[ConnectedSpace M]`. -/
theorem cor_663_sharp (hparDual : ∀ (x : M) (u v w : TangentSpace I x),
      covDerivSigma gN ι hinj (gN.toNondegenerateMetric.conjugateConnection covN) x u v w = 0) :
    c = 0 ∨ IsFInvariant gN ι S.dual ∨ IsFAntiInvariant gN ι S.dual :=
  thm_646_sharp gN ι hinj S.dual ((lemma_2_locallyProductLike_iff_dual S covN).mp hloc)
    ((satisfiesProductSpaceForm_dual_iff S covN c).mpr ho) hdim hparDual

/-- Dual sharp corollary under dual total geodesicity (`main.tex:672–678`) under
`2 ≤ Module.finrank ℝ E_M` and `[ConnectedSpace M]`. -/
theorem cor_672_sharp
    (htgDual : IsTotallyGeodesic gN ι hinj (gN.toNondegenerateMetric.conjugateConnection covN)) :
    let covM' := (inducedMetric gN ι hinj).toNondegenerateMetric.conjugateConnection
      (inducedCov gN ι hinj covN)
    c = 0 ∨ IsFInvariant gN ι S.dual ∨
      (IsFAntiInvariant gN ι S.dual ∧ IsConstantCurvature (inducedMetric gN ι hinj) covM' c) := by
  refine (cor_655_sharp gN ι hinj S.dual ((lemma_2_locallyProductLike_iff_dual S covN).mp hloc)
      ((satisfiesProductSpaceForm_dual_iff S covN c).mpr ho) hdim htgDual).imp_right
    (Or.imp_right fun ⟨hanti, hcc⟩ ↦ ⟨hanti, ?_⟩); rw [isConstantCurvature_iff] at hcc ⊢
  intro x u v w; simpa only [inducedCov_dual_curvatureTensor gN ι hinj covN x] using hcc x u v w

end SharpClassification

end ConditionO

end SubmanifoldCurvature

end Papers.arxiv_2212_02862

end
