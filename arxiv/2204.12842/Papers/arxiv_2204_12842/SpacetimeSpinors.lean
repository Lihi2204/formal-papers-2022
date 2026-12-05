module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roger Plymen, "$2$-Spinors via Linear
   Algebra", arXiv:2204.12842 (v1), https://arxiv.org/abs/2204.12842. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Lorentzian.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import Mathlib.LinearAlgebra.CliffordAlgebra.Basic
public import Mathlib.LinearAlgebra.CliffordAlgebra.Grading
public import Mathlib.RingTheory.SimpleModule.Basic
public import Mathlib.RingTheory.TensorProduct.Basic
public import Papers.arxiv_2204_12842.CliffordAlgebra
public import Papers.arxiv_2204_12842.CliffordSpinors
public import Papers.arxiv_2204_12842.ConjugateSpace
public import Papers.arxiv_2204_12842.SymplecticForm
public import Papers.arxiv_2204_12842.WorldMetric
public import TauCeti.Geometry.Manifold.VectorBundle.Hom
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Signature
public import TauCeti.Geometry.Manifold.VectorBundle.RealForm
public import TauCeti.Geometry.Manifold.VectorBundle.Subbundle
public import TauCeti.Topology.VectorBundle.FiniteRank.Basic
public import TauCeti.Topology.VectorBundle.FiniteRank.Biproduct
public import TauCeti.Topology.VectorBundle.FiniteRank.Conjugate
public import TauCeti.Topology.VectorBundle.FiniteRank.Tensor
public import TauCeti.Topology.VectorBundle.RestrictScalars

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.ToLin
import TauCeti.Geometry.Manifold.VectorBundle.FiniteRank.Basic
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame
import TauCeti.Geometry.Manifold.VectorBundle.Trivialization
import TauCeti.LinearAlgebra.CliffordAlgebra.Functoriality
import TauCeti.Topology.Algebra.Module.FiniteDimension
import TauCeti.Topology.VectorBundle.Core.Basic

/-!
# Spinor Bundles, Lorentz Metrics, and Spinor Fields on Spacetime

Formalization of Section 4 (*The transition to spinor fields on space-time*, lines 1016--1035) of
Roger Plymen, "$2$-Spinors via Linear Algebra" (`arXiv:2204.12842v1`). Over a smooth real
$4$-manifold $\mathfrak{M}$, constructs $\overline{S}$, $S \otimes_\mathbb{C} \overline{S}$,
$\mathfrak{S} = S \oplus \overline{S}$ (`IsSmoothOverReal`), conjugation $J$ (`spinorBundleConj`),
real subbundle $V = \mathrm{Fix}(J)$ (`worldSubbundle`), Lorentz metric $g = \varepsilon \otimes
\overline{\varepsilon}$ (`spacetimeMetric`), spinor fields (`fourSpinorFieldEquiv`), graded simple
Clifford modules, and a Minkowski witness.

## Source correspondence

- `main.tex` lines 1016--1035.

## Formalization Notes

None.
-/

public section
noncomputable section
open Bundle FiberBundle CategoryTheory Set WithConv
open scoped Manifold ContDiff TensorProduct
namespace Papers.arxiv_2204_12842
open ConjugateSpace TauCeti.Manifold
open TauCeti (FiniteRankBundleCore)

/-! ### 1. Smooth complex finite-rank bundles over real $4$-manifolds -/
section SmoothComplexBundles
section CoreConstructions
variable {M : Type*} [TopologicalSpace M]
/-- The conjugate complex vector bundle $\overline{S}$ (`main.tex` line 1020). -/
@[expose] def conjSpinorCore (A : FiniteRankBundleCore ℂ M) : FiniteRankBundleCore ℂ M :=
  (FiniteRankBundleCore.conjugate M).obj A
theorem rank_conjSpinorCore (A : FiniteRankBundleCore ℂ M) :
    (conjSpinorCore A).rank = A.rank := (rfl)
/-- The tensor-product bundle $S \otimes_\mathbb{C} \overline{S}$ (`main.tex` line 1020). -/
@[expose] def tensorSpinorCore (A : FiniteRankBundleCore ℂ M) : FiniteRankBundleCore ℂ M :=
  FiniteRankBundleCore.tensor A (conjSpinorCore A)
theorem rank_tensorSpinorCore (A : FiniteRankBundleCore ℂ M) :
    (tensorSpinorCore A).rank = A.rank * A.rank := (rfl)
/-- Whitney-sum bundle $\mathfrak{S} = S \oplus \overline{S}$ (`main.tex` 1019, 1032). -/
@[expose] def diracSpinorCore (A : FiniteRankBundleCore ℂ M) : FiniteRankBundleCore ℂ M :=
  FiniteRankBundleCore.whitneySum A (conjSpinorCore A)
theorem rank_diracSpinorCore (A : FiniteRankBundleCore ℂ M) :
    (diracSpinorCore A).rank = A.rank + A.rank := (rfl)
end CoreConstructions
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
/-- Smoothness over `(M, 𝓡 4)` of a complex finite-rank bundle core (`main.tex` 1018--1020). -/
def IsSmoothOverReal (A : FiniteRankBundleCore ℂ M) : Prop :=
  ∀ i j : M, ContMDiffOn (𝓡 4) 𝓘(ℝ, (Fin A.rank → ℂ) →L[ℂ] (Fin A.rank → ℂ)) ∞
    (A.core.coordChange i j) (A.core.baseSet i ∩ A.core.baseSet j)
theorem isSmoothOverReal_def (A : FiniteRankBundleCore ℂ M) : IsSmoothOverReal A ↔
    ∀ i j : M, ContMDiffOn (𝓡 4) 𝓘(ℝ, (Fin A.rank → ℂ) →L[ℂ] (Fin A.rank → ℂ)) ∞
      (A.core.coordChange i j) (A.core.baseSet i ∩ A.core.baseSet j) := Iff.rfl
@[simp] theorem isSmoothOverReal_iff (A : FiniteRankBundleCore ℂ M) : IsSmoothOverReal A ↔
    ∀ i j : M, ContMDiffOn (𝓡 4) 𝓘(ℝ, (Fin A.rank → ℂ) →L[ℂ] (Fin A.rank → ℂ)) ∞
      (A.core.coordChange i j) (A.core.baseSet i ∩ A.core.baseSet j) := Iff.rfl
/-- Any complex core smooth over `(M, 𝓡 4)` is a smooth real bundle via scalar restriction. -/
theorem contMDiffVectorBundle_of_isSmoothOverReal {A : FiniteRankBundleCore ℂ M}
    (hA : IsSmoothOverReal A) :
    let : ∀ x, Module ℝ (A.core.Fiber x) := fun _ ↦ inferInstanceAs (Module ℝ (Fin A.rank → ℂ))
    let : ∀ x, IsScalarTower ℝ ℂ (A.core.Fiber x) := fun _ ↦ inferInstanceAs _
    let : VectorBundle ℝ (Fin A.rank → ℂ) A.core.Fiber := VectorBundle.restrictScalars ℝ ℂ _ _
    ContMDiffVectorBundle ∞ (Fin A.rank → ℂ) A.core.Fiber (𝓡 4) := by
  intro _ _ _; refine ⟨fun e e' he he' ↦ ?_⟩; obtain ⟨i, hi⟩ := he.out; obtain ⟨j, hj⟩ := he'.out
  have hi' : (A.core.localTriv i : Trivialization (Fin A.rank → ℂ) TotalSpace.proj) = e := hi
  have hj' : (A.core.localTriv j : Trivialization (Fin A.rank → ℂ) TotalSpace.proj) = e' := hj
  have hbase : e.baseSet ∩ e'.baseSet = A.core.baseSet i ∩ A.core.baseSet j := hi' ▸ hj' ▸ rfl
  let R := ContinuousLinearMap.restrictScalarsL ℂ (Fin A.rank → ℂ) (Fin A.rank → ℂ) ℝ ℝ
  refine ((R.contDiff (n := ∞)).contMDiff.comp_contMDiffOn ((hA i j).mono hbase.le)).congr
    fun b hb ↦ ContinuousLinearMap.ext fun v ↦ ?_
  change (e.coordChangeL ℝ e' b : _ →L[ℝ] _) v = A.core.coordChange i j b v
  rw [← Trivialization.restrictScalars_coordChangeL ℝ ℂ e e',
    ContinuousLinearMap.coe_restrictScalars', ContinuousLinearEquiv.coe_coe,
    Trivialization.coordChangeL_apply' e e' hb, ← hi', ← hj',
    ← (A.core.localTriv i).mk_symm (hbase ▸ hb).1 v,
    A.core.localTriv_symm_apply i (hbase ▸ hb).1 v, A.core.localTriv_apply,
    A.core.coordChange_comp i (A.core.indexAt b) j b
      ⟨⟨(hbase ▸ hb).1, A.core.mem_baseSet_at b⟩, (hbase ▸ hb).2⟩]
/-- Native complex rank-$2$ bundle smooth over `(M, 𝓡 4)` yields a smooth rank-$2$ core. -/
theorem isSmoothOverReal_ofBundle (E : M → Type*) [∀ x, AddCommMonoid (E x)]
    [∀ x, Module ℂ (E x)] [∀ x, Module ℝ (E x)] [∀ x, IsScalarTower ℝ ℂ (E x)]
    [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace (Fin 2 → ℂ) E)]
    [FiberBundle (Fin 2 → ℂ) E] [VectorBundle ℂ (Fin 2 → ℂ) E]
    (hE : let : VectorBundle ℝ (Fin 2 → ℂ) E := VectorBundle.restrictScalars ℝ ℂ _ _
      ContMDiffVectorBundle ∞ (Fin 2 → ℂ) E (𝓡 4)) :
    IsSmoothOverReal (FiniteRankBundleCore.ofBundle ℂ 2 E) := by
  let : VectorBundle ℝ (Fin 2 → ℂ) E := VectorBundle.restrictScalars ℝ ℂ _ _
  let jL := ContinuousLinearMap.restrictScalarsL ℂ (Fin 2 → ℂ) (Fin 2 → ℂ) ℝ ℝ
  obtain ⟨R, hRJ⟩ := jL.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr
    (ContinuousLinearMap.restrictScalarsIsometry ℂ (Fin 2 → ℂ) (Fin 2 → ℂ) ℝ ℝ).injective)
  intro i j; have hcomp := (R.toContinuousLinearMap.contDiff (n := ∞)).contMDiff.comp_contMDiffOn
    (contMDiffOn_coordChangeL (𝕜 := ℝ) (IB := 𝓡 4) (n := ∞)
      (trivializationAt (Fin 2 → ℂ) E i) (trivializationAt (Fin 2 → ℂ) E j))
  simp only [← TauCeti.pointIndexedCore_localTriv_baseSet (𝕜 := ℂ), ← VectorBundleCore.baseSet_at,
    ← FiniteRankBundleCore.core_ofBundle] at hcomp; refine hcomp.congr fun x _ ↦ ?_
  change (FiniteRankBundleCore.ofBundle ℂ 2 E).core.coordChange i j x = R
    (((trivializationAt (Fin 2 → ℂ) E i).coordChangeL ℝ (trivializationAt (Fin 2 → ℂ) E j) x :
      (Fin 2 → ℂ) →L[ℝ] (Fin 2 → ℂ)))
  rw [FiniteRankBundleCore.core_ofBundle, TauCeti.pointIndexedCore_coordChange,
    ← Trivialization.restrictScalars_coordChangeL ℝ ℂ]; exact (LinearMap.congr_fun hRJ _).symm
theorem isSmoothOverReal_conjSpinorCore {A : FiniteRankBundleCore ℂ M}
    (hA : IsSmoothOverReal A) : IsSmoothOverReal (conjSpinorCore A) :=
  let starMap : ((Fin A.rank → ℂ) →L[ℂ] (Fin A.rank → ℂ)) →ₗ[ℝ]
      ((Fin A.rank → ℂ) →L[ℂ] (Fin A.rank → ℂ)) :=
    { toFun f := (star (toConv f)).ofConv, map_smul' _ _ := by ext; simp [Complex.real_smul]
      map_add' f g := congrArg ofConv (star_add (toConv f) (toConv g)) }
  fun i j ↦ ((starMap.toContinuousLinearMap.contDiff (n := ∞)).contMDiff.comp_contMDiffOn
    (hA i j)).congr fun _ _ ↦ rfl
theorem isSmoothOverReal_tensorSpinorCore {A : FiniteRankBundleCore ℂ M}
    (hA : IsSmoothOverReal A) : IsSmoothOverReal (tensorSpinorCore A) := by
  let K := (ContinuousLinearMap.restrictScalarsL ℂ ((Fin A.rank → ℂ) →L[ℂ] (Fin A.rank → ℂ))
      ((Fin (A.rank * A.rank) → ℂ) →L[ℂ] (Fin (A.rank * A.rank) → ℂ)) ℝ ℝ).comp
    ((ContinuousLinearMap.kroneckerL ℂ A.rank A.rank A.rank A.rank).restrictScalars ℝ)
  refine fun i j ↦ (((K.contDiff (n := ∞)).contMDiff.comp_contMDiffOn ((hA i j).mono
    (inter_subset_inter inter_subset_left inter_subset_left))).clm_apply
    ((isSmoothOverReal_conjSpinorCore hA i j).mono
      (inter_subset_inter inter_subset_right inter_subset_right))).congr fun x _ ↦ ?_
  dsimp only [tensorSpinorCore]; rw [FiniteRankBundleCore.coordChange_tensor]
  exact (ContinuousLinearMap.kroneckerL_apply _ _).symm
theorem isSmoothOverReal_diracSpinorCore {A : FiniteRankBundleCore ℂ M}
    (hA : IsSmoothOverReal A) : IsSmoothOverReal (diracSpinorCore A) :=
  let e := TauCeti.splitCoords (𝕜 := ℂ) (M := ℂ) A.rank A.rank
  let combine : (((Fin A.rank → ℂ) →L[ℂ] (Fin A.rank → ℂ)) ×
      ((Fin A.rank → ℂ) →L[ℂ] (Fin A.rank → ℂ))) →ₗ[ℝ]
      ((Fin (A.rank + A.rank) → ℂ) →L[ℂ] (Fin (A.rank + A.rank) → ℂ)) :=
    { toFun p :=
        e.symm.toContinuousLinearMap.comp ((p.1.prodMap p.2).comp e.toContinuousLinearMap)
      map_add' _ _ := ContinuousLinearMap.ext fun _ ↦ e.injective (by simp [Prod.ext_iff])
      map_smul' r p := ContinuousLinearMap.ext fun v ↦ by
        change e.symm ((r • p.1) (e v).1, (r • p.2) (e v).2) =
          r • e.symm (p.1 (e v).1, p.2 (e v).2)
        rw [← algebraMap_smul ℂ r (e.symm _), ← e.symm.map_smul, Prod.smul_mk,
          algebraMap_smul, algebraMap_smul]; rfl }
  fun i j ↦ ((combine.toContinuousLinearMap.contDiff (n := ∞)).contMDiff.comp_contMDiffOn
    (((hA i j).mono (inter_subset_inter inter_subset_left inter_subset_left)).prodMk_space
      ((isSmoothOverReal_conjSpinorCore hA i j).mono
        (inter_subset_inter inter_subset_right inter_subset_right)))).congr fun _ _ ↦ rfl
theorem conjSpinorCore_contMDiffVectorBundle {A : FiniteRankBundleCore ℂ M}
    (hA : IsSmoothOverReal A) :
    let : ∀ x, Module ℝ ((conjSpinorCore A).core.Fiber x) := fun _ ↦ inferInstanceAs _
    let : ∀ x, IsScalarTower ℝ ℂ ((conjSpinorCore A).core.Fiber x) := fun _ ↦ inferInstanceAs _
    let : VectorBundle ℝ (Fin (conjSpinorCore A).rank → ℂ) (conjSpinorCore A).core.Fiber :=
      VectorBundle.restrictScalars ℝ ℂ _ _
    ContMDiffVectorBundle ∞ (Fin (conjSpinorCore A).rank → ℂ) (conjSpinorCore A).core.Fiber
      (𝓡 4) := contMDiffVectorBundle_of_isSmoothOverReal (isSmoothOverReal_conjSpinorCore hA)
theorem tensorSpinorCore_contMDiffVectorBundle {A : FiniteRankBundleCore ℂ M}
    (hA : IsSmoothOverReal A) :
    let : ∀ x, Module ℝ ((tensorSpinorCore A).core.Fiber x) := fun _ ↦ inferInstanceAs _
    let : ∀ x, IsScalarTower ℝ ℂ ((tensorSpinorCore A).core.Fiber x) := fun _ ↦ inferInstanceAs _
    let : VectorBundle ℝ (Fin (tensorSpinorCore A).rank → ℂ) (tensorSpinorCore A).core.Fiber :=
      VectorBundle.restrictScalars ℝ ℂ _ _
    ContMDiffVectorBundle ∞ (Fin (tensorSpinorCore A).rank → ℂ) (tensorSpinorCore A).core.Fiber
      (𝓡 4) := contMDiffVectorBundle_of_isSmoothOverReal (isSmoothOverReal_tensorSpinorCore hA)
theorem diracSpinorCore_contMDiffVectorBundle {A : FiniteRankBundleCore ℂ M}
    (hA : IsSmoothOverReal A) :
    let : ∀ x, Module ℝ ((diracSpinorCore A).core.Fiber x) := fun _ ↦ inferInstanceAs _
    let : ∀ x, IsScalarTower ℝ ℂ ((diracSpinorCore A).core.Fiber x) := fun _ ↦ inferInstanceAs _
    let : VectorBundle ℝ (Fin (diracSpinorCore A).rank → ℂ) (diracSpinorCore A).core.Fiber :=
      VectorBundle.restrictScalars ℝ ℂ _ _
    ContMDiffVectorBundle ∞ (Fin (diracSpinorCore A).rank → ℂ) (diracSpinorCore A).core.Fiber
      (𝓡 4) := contMDiffVectorBundle_of_isSmoothOverReal (isSmoothOverReal_diracSpinorCore hA)
end SmoothComplexBundles

/-! ### 2. Fiberwise maps, conjugation $J$, and real subbundle $V = \mathrm{Fix}(J)$ -/
section CoordinateIdentifications
/-- Canonical $\mathbb{C}$-linear equivalence `(Fin n → ℂ) ≃L[ℂ] ConjugateSpace (Fin n → ℂ)`. -/
def conjCoordEquiv (n : ℕ) : (Fin n → ℂ) ≃L[ℂ] ConjugateSpace (Fin n → ℂ) :=
  ({ toFun v := toConj (fun i ↦ starRingEnd ℂ (v i)), invFun x i := starRingEnd ℂ (x.ofConj i)
     map_add' _ _ := ConjugateSpace.ext (by ext; simp)
     map_smul' _ _ := ConjugateSpace.ext (by ext; simp)
     left_inv _ := by ext; simp, right_inv _ := ConjugateSpace.ext (by ext; simp) } :
    (Fin n → ℂ) ≃ₗ[ℂ] ConjugateSpace (Fin n → ℂ)).toContinuousLinearEquiv
@[simp] theorem conjCoordEquiv_apply (n : ℕ) (v : Fin n → ℂ) :
    conjCoordEquiv n v = toConj (fun i ↦ starRingEnd ℂ (v i)) := (rfl)
@[simp] theorem conjCoordEquiv_symm_apply (n : ℕ) (x : ConjugateSpace (Fin n → ℂ)) :
    (conjCoordEquiv n).symm x = fun i ↦ starRingEnd ℂ (x.ofConj i) := (rfl)
theorem conjCoordEquiv_intrinsicStar {m n : ℕ} (f : (Fin m → ℂ) →L[ℂ] (Fin n → ℂ))
    (v : Fin m → ℂ) : conjCoordEquiv n ((star (toConv f)).ofConv v) =
      conjLinearMap f.toLinearMap (conjCoordEquiv m v) :=
  ConjugateSpace.ext (by ext; simp [ContinuousLinearMap.intrinsicStar_apply,
    show star v = fun j ↦ starRingEnd ℂ (v j) from rfl])
/-- Canonical `(Fin (m * n) → ℂ) ≃ₗ[ℂ] (Fin m → ℂ) ⊗[ℂ] ConjugateSpace (Fin n → ℂ)`. -/
def coordTensorEquiv (m n : ℕ) :
    (Fin (m * n) → ℂ) ≃ₗ[ℂ] (Fin m → ℂ) ⊗[ℂ] ConjugateSpace (Fin n → ℂ) :=
  (((Pi.basisFun ℂ (Fin m)).tensorProduct (conjBasis (Pi.basisFun ℂ (Fin n)))).reindex
    finProdFinEquiv).equivFun.symm
@[simp] theorem coordTensorEquiv_single (m n : ℕ) (i : Fin m) (j : Fin n) :
    coordTensorEquiv m n (Pi.single (finProdFinEquiv (i, j)) 1) =
      Pi.basisFun ℂ (Fin m) i ⊗ₜ[ℂ] toConj (Pi.basisFun ℂ (Fin n) j) := by
  dsimp only [coordTensorEquiv]; rw [Module.Basis.equivFun_symm_apply,
    Finset.sum_eq_single (finProdFinEquiv (i, j)) (fun _ _ hk ↦ by simp [hk]) (by simp)]; simp
private theorem coordTensorEquiv_symm_tmul (r s : ℕ) (x : Fin r → ℂ) (y : Fin s → ℂ) i j :
    (coordTensorEquiv r s).symm (x ⊗ₜ[ℂ] toConj y) (finProdFinEquiv (i, j)) =
      x i * starRingEnd ℂ (y j) := by
  simp [coordTensorEquiv, Module.Basis.tensorProduct_repr_tmul_apply, mul_comm]
theorem coordTensorEquiv_kronecker {m n m' n' : ℕ}
    (f : (Fin m → ℂ) →L[ℂ] (Fin m' → ℂ)) (g : (Fin n → ℂ) →L[ℂ] (Fin n' → ℂ))
    (v : Fin (m * n) → ℂ) : coordTensorEquiv m' n' ((f.kronecker (star (toConv g)).ofConv) v) =
      TensorProduct.map f.toLinearMap (conjLinearMap g.toLinearMap) (coordTensorEquiv m n v) := by
  suffices h : (coordTensorEquiv m' n').toLinearMap.comp
      (f.kronecker (star (toConv g)).ofConv).toLinearMap =
      (TensorProduct.map f.toLinearMap (conjLinearMap g.toLinearMap)).comp
        (coordTensorEquiv m n).toLinearMap from LinearMap.congr_fun h v
  refine (Pi.basisFun ℂ (Fin (m * n))).ext fun k ↦ ?_
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective k
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, ContinuousLinearMap.coe_coe,
    Pi.basisFun_apply, coordTensorEquiv_single, TensorProduct.map_tmul, conjLinearMap_apply,
    ofConj_toConj, ← (coordTensorEquiv m' n').eq_symm_apply]
  ext k'; obtain ⟨⟨a, b⟩, rfl⟩ := finProdFinEquiv.surjective k'
  rw [ContinuousLinearMap.kronecker_apply, coordTensorEquiv_symm_tmul]
  have hr (c : Fin m) : (fun d : Fin n ↦ (Pi.single (M := fun _ ↦ ℂ) (finProdFinEquiv (i, j)) 1)
      (finProdFinEquiv (c, d))) = if c = i then Pi.basisFun ℂ (Fin n) j else 0 := by
    ext d; by_cases h : c = i <;> simp [h, Pi.single_apply, Pi.basisFun_apply]
  have hc : (fun c : Fin m ↦ ((star (toConv g)).ofConv
      (if c = i then Pi.basisFun ℂ (Fin n) j else 0)) b) =
      starRingEnd ℂ (g (Pi.basisFun ℂ (Fin n) j) b) • Pi.basisFun ℂ (Fin m) i := by
    ext c; by_cases hci : c = i <;>
      simp [hci, ContinuousLinearMap.intrinsicStar_apply, Pi.basisFun_apply]
  simp_rw [hr, hc, map_smul, Pi.smul_apply, smul_eq_mul, Pi.basisFun_apply, mul_comm]
/-- Entrywise conjugate-transpose involution on `Fin (n * n) → ℂ`. -/
def coordConj (n : ℕ) (v : Fin (n * n) → ℂ) : Fin (n * n) → ℂ := fun k ↦
  starRingEnd ℂ (v (finProdFinEquiv ((finProdFinEquiv.symm k).2, (finProdFinEquiv.symm k).1)))
@[simp] theorem coordConj_apply (n : ℕ) (v : Fin (n * n) → ℂ) (i j : Fin n) :
    coordConj n v (finProdFinEquiv (i, j)) = starRingEnd ℂ (v (finProdFinEquiv (j, i))) := by
  simp [coordConj]
theorem coordConj_involutive (n : ℕ) : Function.Involutive (coordConj n) := fun v ↦ by
  ext k; obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective k; simp
/-- Continuous `ℝ`-linear equivalence given by the coordinate conjugation `coordConj n`. -/
def coordConjCLM (n : ℕ) : (Fin (n * n) → ℂ) ≃L[ℝ] (Fin (n * n) → ℂ) :=
  ({ toFun := coordConj n, invFun := coordConj n, map_add' _ _ := by ext; simp [coordConj]
     map_smul' _ _ := by ext; simp [coordConj, Complex.real_smul]
     left_inv := coordConj_involutive n, right_inv := coordConj_involutive n } :
    (Fin (n * n) → ℂ) ≃ₗ[ℝ] (Fin (n * n) → ℂ)).toContinuousLinearEquiv
@[simp] theorem coordConjCLM_apply (n : ℕ) (v : Fin (n * n) → ℂ) :
    coordConjCLM n v = coordConj n v := (rfl)
@[simp] theorem coordConjCLM_symm (n : ℕ) : (coordConjCLM n).symm = coordConjCLM n := (rfl)
theorem coordConj_smul_complex (n : ℕ) (c : ℂ) (v : Fin (n * n) → ℂ) :
    coordConj n (c • v) = starRingEnd ℂ c • coordConj n v := by ext; simp [coordConj]
theorem coordTensorEquiv_coordConj (n : ℕ) (v : Fin (n * n) → ℂ) :
    coordTensorEquiv n n (coordConj n v) = spinorConj (Fin n → ℂ) (coordTensorEquiv n n v) := by
  dsimp only [coordTensorEquiv]
  rw [Module.Basis.equivFun_symm_apply, Module.Basis.equivFun_symm_apply, map_sum]
  let swap := finProdFinEquiv.symm.trans ((Equiv.prodComm (Fin n) (Fin n)).trans finProdFinEquiv)
  refine (Fintype.sum_equiv swap _ _ fun k ↦ ?_).symm
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective k; simp [swap, map_smulₛₗ]
theorem spinorConj_tensorMap {S₁ S₂ : Type*} [AddCommGroup S₁] [Module ℂ S₁]
    [AddCommGroup S₂] [Module ℂ S₂] (f : S₁ →ₗ[ℂ] S₂) (u : S₁ ⊗[ℂ] ConjugateSpace S₁) :
    spinorConj S₂ (TensorProduct.map f (conjLinearMap f) u) =
      TensorProduct.map f (conjLinearMap f) (spinorConj S₁ u) := by
  induction u using TensorProduct.inductionOn with
  | tmul x y => obtain ⟨y, rfl⟩ : ∃ y₀, toConj y₀ = y := ⟨y.ofConj, toConj_ofConj y⟩; simp
  | add u₁ u₂ h₁ h₂ => simp [map_add, h₁, h₂]
theorem coordConj_kronecker_comm {n : ℕ} (f : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ))
    (v : Fin (n * n) → ℂ) : coordConj n ((f.kronecker (star (toConv f)).ofConv) v) =
      (f.kronecker (star (toConv f)).ofConv) (coordConj n v) :=
  (coordTensorEquiv n n).injective (by
    simp only [coordTensorEquiv_coordConj, coordTensorEquiv_kronecker, spinorConj_tensorMap])
end CoordinateIdentifications

section SpinorBundleLocal
variable {M : Type*} [TopologicalSpace M]
/-- Real scalar restriction module on fibers of a `FiniteRankBundleCore ℂ M`. -/
local instance instCoreFiberModuleReal (Z : FiniteRankBundleCore ℂ M) (y : M) :
    Module ℝ (Z.core.Fiber y) := inferInstanceAs (Module ℝ (Fin Z.rank → ℂ))
local instance instCoreFiberScalarTower (Z : FiniteRankBundleCore ℂ M) (y : M) :
    IsScalarTower ℝ ℂ (Z.core.Fiber y) := inferInstanceAs (IsScalarTower ℝ ℂ (Fin Z.rank → ℂ))
local instance instCoreFiberVectorBundleReal (Z : FiniteRankBundleCore ℂ M) :
    VectorBundle ℝ (Fin Z.rank → ℂ) Z.core.Fiber := VectorBundle.restrictScalars ℝ ℂ _ _
local instance instCoreFiberTopologicalAddGroup (Z : FiniteRankBundleCore ℂ M) (y : M) :
    IsTopologicalAddGroup (Z.core.Fiber y) := inferInstanceAs _
local instance instCoreFiberContinuousSMulReal (Z : FiniteRankBundleCore ℂ M) (y : M) :
    ContinuousSMul ℝ (Z.core.Fiber y) := inferInstanceAs (ContinuousSMul ℝ (Fin Z.rank → ℂ))
local instance instCoreFiberT2Space (Z : FiniteRankBundleCore ℂ M) (y : M) :
    T2Space (Z.core.Fiber y) := inferInstanceAs (T2Space (Fin Z.rank → ℂ))
local instance instCoreFiberFiniteDimensionalReal (Z : FiniteRankBundleCore ℂ M) (y : M) :
    FiniteDimensional ℝ (Z.core.Fiber y) :=
  inferInstanceAs (FiniteDimensional ℝ (Fin Z.rank → ℂ))
local instance instCoreFiberFiniteDimensionalComplex (Z : FiniteRankBundleCore ℂ M) (y : M) :
    FiniteDimensional ℂ (Z.core.Fiber y) :=
  inferInstanceAs (FiniteDimensional ℂ (Fin Z.rank → ℂ))
private theorem core_trivializationAt (Z : FiniteRankBundleCore ℂ M) (a : M) :
    trivializationAt (Fin Z.rank → ℂ) Z.core.Fiber a = Z.core.localTriv a := by
  rw [Z.core.trivializationAt a, ← Z.core.localTrivAt_def, Z.indexAt_eq a]
private theorem core_trivializationAt_apply (Z : FiniteRankBundleCore ℂ M) (x₀ x : M)
    (v : Z.core.Fiber x) : (trivializationAt (Fin Z.rank → ℂ) Z.core.Fiber x₀ ⟨x, v⟩).2 =
      Z.core.coordChange x x₀ x v := by
  rw [core_trivializationAt, Z.core.localTriv_apply, Z.indexAt_eq x]
private theorem finrank_coreFiber (A : FiniteRankBundleCore ℂ M) (hA2 : A.rank = 2) (x : M) :
    Module.finrank ℂ (A.core.Fiber x) = 2 := by
  change Module.finrank ℂ (Fin A.rank → ℂ) = 2; rw [Module.finrank_fin_fun, hA2]
/-- Fiberwise `(conjSpinorCore A).core.Fiber x ≃ₗ[ℂ] ConjugateSpace (A.core.Fiber x)`. -/
def conjFiberEquiv (A : FiniteRankBundleCore ℂ M) (x : M) :
    (conjSpinorCore A).core.Fiber x ≃ₗ[ℂ] ConjugateSpace (A.core.Fiber x) :=
  (conjCoordEquiv A.rank).toLinearEquiv
@[simp] theorem conjFiberEquiv_apply (A : FiniteRankBundleCore ℂ M) (x : M)
    (v : (conjSpinorCore A).core.Fiber x) :
    conjFiberEquiv A x v = toConj (fun i ↦ starRingEnd ℂ (v i)) := conjCoordEquiv_apply A.rank v
theorem conjFiberEquiv_coordChange (A : FiniteRankBundleCore ℂ M) (i j x : M)
    (v : (conjSpinorCore A).core.Fiber x) :
    conjFiberEquiv A x (((conjSpinorCore A).core.coordChange i j x) v) =
      conjLinearMap (A.core.coordChange i j x).toLinearMap (conjFiberEquiv A x v) :=
  conjCoordEquiv_intrinsicStar (A.core.coordChange i j x) v
/-- Fiberwise $(S \otimes \overline{S})_x \simeq S_x \otimes_\mathbb{C} \overline{S_x}$. -/
def tensorFiberEquiv (A : FiniteRankBundleCore ℂ M) (x : M) :
    (tensorSpinorCore A).core.Fiber x ≃ₗ[ℂ]
      (A.core.Fiber x) ⊗[ℂ] ConjugateSpace (A.core.Fiber x) := coordTensorEquiv A.rank A.rank
theorem tensorFiberEquiv_coordChange (A : FiniteRankBundleCore ℂ M) (i j x : M)
    (v : (tensorSpinorCore A).core.Fiber x) :
    tensorFiberEquiv A x (((tensorSpinorCore A).core.coordChange i j x) v) =
      TensorProduct.map (A.core.coordChange i j x).toLinearMap
        (conjLinearMap (A.core.coordChange i j x).toLinearMap) (tensorFiberEquiv A x v) :=
  coordTensorEquiv_kronecker (A.core.coordChange i j x) (A.core.coordChange i j x) v
/-- Fiberwise conjugation $J_x$ on `(tensorSpinorCore A).core.Fiber x`. -/
def fiberSpinorConj (A : FiniteRankBundleCore ℂ M) (x : M) :
    (tensorSpinorCore A).core.Fiber x ≃L[ℝ] (tensorSpinorCore A).core.Fiber x :=
  coordConjCLM A.rank
@[simp] theorem fiberSpinorConj_apply (A : FiniteRankBundleCore ℂ M) (x : M)
    (v : (tensorSpinorCore A).core.Fiber x) :
    (fiberSpinorConj A x v : Fin (A.rank * A.rank) → ℂ) = coordConj A.rank v := (rfl)
@[simp] theorem fiberSpinorConj_symm (A : FiniteRankBundleCore ℂ M) (x : M) :
    (fiberSpinorConj A x).symm = fiberSpinorConj A x := (rfl)
theorem fiberSpinorConj_smul (A : FiniteRankBundleCore ℂ M) (x : M) (c : ℂ)
    (v : (tensorSpinorCore A).core.Fiber x) :
    fiberSpinorConj A x (c • v) = starRingEnd ℂ c • fiberSpinorConj A x v :=
  coordConj_smul_complex A.rank c v
/-- Real world-vector subspace $V_x = \mathrm{Fix}(J_x)$ (`main.tex` line 1020). -/
def worldSubbundle (A : FiniteRankBundleCore ℂ M) (x : M) :
    Submodule ℝ ((tensorSpinorCore A).core.Fiber x) where
  carrier := {v | fiberSpinorConj A x v = v}
  add_mem' hu hv := by rw [Set.mem_ofPred_eq, map_add, hu, hv]
  zero_mem' := map_zero (fiberSpinorConj A x)
  smul_mem' _ _ hu := by rw [Set.mem_ofPred_eq, map_smul, hu]
/-- Complexification topology on `ℂ ⊗[ℝ] worldSubbundle A y`. -/
local instance instWorldSubbundleComplexificationTop (A : FiniteRankBundleCore ℂ M) (y : M) :
    TopologicalSpace (ℂ ⊗[ℝ] worldSubbundle A y) :=
  TauCeti.complexificationTopology (worldSubbundle A y)
theorem mem_worldSubbundle_iff (A : FiniteRankBundleCore ℂ M) (x : M)
    (v : (tensorSpinorCore A).core.Fiber x) :
    v ∈ worldSubbundle A x ↔ fiberSpinorConj A x v = v := Iff.rfl
theorem mem_worldSubbundle_iff_tensor (A : FiniteRankBundleCore ℂ M) (x : M)
    (v : (tensorSpinorCore A).core.Fiber x) :
    v ∈ worldSubbundle A x ↔ tensorFiberEquiv A x v ∈ worldSubspace (A.core.Fiber x) := by
  rw [mem_worldSubbundle_iff, mem_worldSubspace, ← (tensorFiberEquiv A x).injective.eq_iff]
  change coordTensorEquiv A.rank A.rank (fiberSpinorConj A x v) = _ ↔ _
  rw [fiberSpinorConj_apply, show coordTensorEquiv A.rank A.rank (coordConj A.rank v) =
    spinorConj _ (tensorFiberEquiv A x v) from coordTensorEquiv_coordConj _ v]; rfl
/-- Canonical `ℝ`-linear equivalence `worldSubbundle A x ≃ₗ[ℝ] worldSubspace (A.core.Fiber x)`. -/
def worldSubbundleFiberEquiv (A : FiniteRankBundleCore ℂ M) (x : M) :
    worldSubbundle A x ≃ₗ[ℝ] worldSubspace (A.core.Fiber x) where
  toFun v := ⟨tensorFiberEquiv A x v.1, (mem_worldSubbundle_iff_tensor A x v.1).mp v.2⟩
  invFun w :=
    ⟨(tensorFiberEquiv A x).symm w.1, (mem_worldSubbundle_iff_tensor A x _).mpr (by simp)⟩
  map_add' _ _ := Subtype.ext (map_add (tensorFiberEquiv A x) _ _)
  map_smul' r v := Subtype.ext (map_smul (tensorFiberEquiv A x) (r : ℂ) v.1)
  left_inv v := Subtype.ext ((tensorFiberEquiv A x).symm_apply_apply v.1)
  right_inv w := Subtype.ext ((tensorFiberEquiv A x).apply_symm_apply w.1)
@[simp] theorem worldSubbundleFiberEquiv_apply (A : FiniteRankBundleCore ℂ M) (x : M)
    (v : worldSubbundle A x) :
    (worldSubbundleFiberEquiv A x v : (A.core.Fiber x) ⊗[ℂ] ConjugateSpace (A.core.Fiber x)) =
      tensorFiberEquiv A x v.1 := (rfl)
theorem finrank_worldSubbundle (A : FiniteRankBundleCore ℂ M) (hA2 : A.rank = 2) (x : M) :
    Module.finrank ℝ (worldSubbundle A x) = 4 := (worldSubbundleFiberEquiv A x).finrank_eq.trans
  (finrank_worldSubspace (A.core.Fiber x) (finrank_coreFiber A hA2 x))
theorem worldSubbundle_isMaximalTotallyReal (A : FiniteRankBundleCore ℂ M) (x : M) :
    TauCeti.IsMaximalTotallyReal
      ((LinearMap.lsmul ℂ ((tensorSpinorCore A).core.Fiber x) Complex.I).restrictScalars ℝ)
      (worldSubbundle A x) := by
  rw [TauCeti.isMaximalTotallyReal_iff]
  refine ⟨disjoint_iff_inf_le.mpr fun v ⟨hv, hIv⟩ ↦ ?_, codisjoint_iff_le_sup.mpr fun v _ ↦ ?_⟩
  · obtain ⟨w, hw, rfl⟩ := (Submodule.mem_map (R := ℝ)).mp hIv
    have h1 : fiberSpinorConj A x (Complex.I • w) = Complex.I • w := hv
    rw [fiberSpinorConj_smul, (mem_worldSubbundle_iff A x w).mp hw,
      Complex.conj_I, neg_smul] at h1
    exact (smul_eq_zero.mp (two_smul ℂ (Complex.I • w) ▸
      add_eq_zero_iff_eq_neg.mpr h1.symm)).resolve_left (by norm_num)
  · let K : ((tensorSpinorCore A).core.Fiber x) →ₛₗ[starRingEnd ℂ] _ :=
      ⟨⟨fiberSpinorConj A x, map_add _⟩, fiberSpinorConj_smul A x⟩
    have hK : Function.Involutive K := coordConj_involutive A.rank
    rw [← TauCeti.conjRealPart_add_I_smul_conjImaginaryPart (K := K) v]
    exact Submodule.add_mem_sup (TauCeti.mem_realPoints.mp (TauCeti.conjRealPart_mem hK v))
      (Submodule.mem_map_of_mem (TauCeti.mem_realPoints.mp (TauCeti.conjImaginaryPart_mem hK v)))
private def worldTetradCoordRank {A : FiniteRankBundleCore ℂ M} (hA2 : A.rank = 2) (k : Fin 4) :
    Fin (tensorSpinorCore A).rank → ℂ :=
  (coordTensorEquiv 2 2).symm (worldTetradTensor (Pi.basisFun ℂ (Fin 2)) k) ∘
    finCongr (show (tensorSpinorCore A).rank = 4 by rw [rank_tensorSpinorCore, hA2])
/-- Smooth local frame of `worldSubbundle A` transporting the Penrose--Rindler tetrad. -/
def worldLocalFrame (A : FiniteRankBundleCore ℂ M) (hA2 : A.rank = 2) (x₀ : M) (k : Fin 4)
    (y : M) : (tensorSpinorCore A).core.Fiber y :=
  ((tensorSpinorCore A).core.localTriv x₀).symm y (worldTetradCoordRank hA2 k)
private def localSpinorEquiv (A : FiniteRankBundleCore ℂ M) (x₀ : M) {y : M}
    (hy : y ∈ (tensorSpinorCore A).core.baseSet x₀) : (Fin A.rank → ℂ) ≃ₗ[ℂ] A.core.Fiber y :=
  LinearEquiv.ofLinearMap (A.core.coordChange x₀ y y).toLinearMap
    (A.core.coordChange y x₀ y).toLinearMap
    (LinearMap.ext fun v ↦ (A.core.coordChange_comp y x₀ y y ⟨⟨A.mem_baseSet_self y, hy.1⟩,
      A.mem_baseSet_self y⟩ v).trans (A.core.coordChange_self y y (A.mem_baseSet_self y) v))
    (LinearMap.ext fun v ↦ (A.core.coordChange_comp x₀ y x₀ y ⟨⟨hy.1, A.mem_baseSet_self y⟩,
      hy.1⟩ v).trans (A.core.coordChange_self x₀ y hy.1 v))
private def localSpinorBasis (A : FiniteRankBundleCore ℂ M) (hA2 : A.rank = 2) (x₀ : M)
    {y : M} (hy : y ∈ (tensorSpinorCore A).core.baseSet x₀) :
    Module.Basis (Fin 2) ℂ (A.core.Fiber y) :=
  ((Pi.basisFun ℂ (Fin A.rank)).reindex (finCongr hA2)).map (localSpinorEquiv A x₀ hy)
private theorem localSpinorBasis_apply (A : FiniteRankBundleCore ℂ M) (hA2 : A.rank = 2) (x₀ : M)
    {y : M} (hy : y ∈ (tensorSpinorCore A).core.baseSet x₀) (a : Fin 2) :
    localSpinorBasis A hA2 x₀ hy a =
      (A.core.localTriv x₀).symm y (Pi.basisFun ℂ (Fin A.rank) ((finCongr hA2).symm a)) := by
  simp only [localSpinorBasis, Module.Basis.map_apply, Module.Basis.reindex_apply]
  change A.core.coordChange x₀ y y _ = _; rw [A.core.localTriv_symm_apply x₀ hy.1, A.indexAt_eq y]
private theorem coordTensorEquiv_worldTetradCoordRank {r : ℕ} (hr : r = 2) (k : Fin 4) :
    coordTensorEquiv r r ((coordTensorEquiv 2 2).symm
        (worldTetradTensor (Pi.basisFun ℂ (Fin 2)) k) ∘ finCongr (by rw [hr])) =
      worldTetradTensor ((Pi.basisFun ℂ (Fin r)).reindex (finCongr hr)) k := by
  subst hr; change coordTensorEquiv 2 2 ((coordTensorEquiv 2 2).symm _) = _
  rw [LinearEquiv.apply_symm_apply]; congr 1; ext i; simp
private theorem tensorFiberEquiv_worldLocalFrame (A : FiniteRankBundleCore ℂ M) (hA2 : A.rank = 2)
    (x₀ : M) {y : M} (hy : y ∈ (tensorSpinorCore A).core.baseSet x₀) (k : Fin 4) :
    tensorFiberEquiv A y (worldLocalFrame A hA2 x₀ k y) =
      worldTetradTensor (localSpinorBasis A hA2 x₀ hy) k := by
  have h1 : (worldLocalFrame A hA2 x₀ k y : Fin (A.rank * A.rank) → ℂ) =
      ((A.core.coordChange x₀ y y).kronecker (star (toConv (A.core.coordChange x₀ y y))).ofConv)
        (worldTetradCoordRank hA2 k) := by
    rw [worldLocalFrame, (tensorSpinorCore A).core.localTriv_symm_apply (i := x₀) hy,
      (tensorSpinorCore A).indexAt_eq y]; rfl
  refine (congrArg (coordTensorEquiv A.rank A.rank) h1).trans
    ((coordTensorEquiv_kronecker _ _ _).trans ?_)
  change TensorProduct.map (localSpinorEquiv A x₀ hy).toLinearMap
      (conjLinearMap (localSpinorEquiv A x₀ hy).toLinearMap) (coordTensorEquiv A.rank A.rank
        ((coordTensorEquiv 2 2).symm _ ∘ finCongr (by rw [hA2]))) = _
  rw [coordTensorEquiv_worldTetradCoordRank hA2 k]
  fin_cases k <;> simp [worldTetradTensor_zero, worldTetradTensor_one, worldTetradTensor_two,
    worldTetradTensor_three, map_smul, map_add, map_sub, localSpinorBasis]
theorem worldLocalFrame_mem_worldSubbundle (A : FiniteRankBundleCore ℂ M) (hA2 : A.rank = 2)
    (x₀ : M) {y : M} (hy : y ∈ (tensorSpinorCore A).core.baseSet x₀) (k : Fin 4) :
    worldLocalFrame A hA2 x₀ k y ∈ worldSubbundle A y := by
  rw [mem_worldSubbundle_iff_tensor, tensorFiberEquiv_worldLocalFrame A hA2 x₀ hy k]
  exact worldTetradTensor_mem_worldSubspace _ k

section SmoothConjugationAndSubbundle
variable [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
private theorem tensorCMVB {A : FiniteRankBundleCore ℂ M} (hA : IsSmoothOverReal A) :
    ContMDiffVectorBundle ∞ (Fin (tensorSpinorCore A).rank → ℂ)
      (tensorSpinorCore A).core.Fiber (𝓡 4) :=
  contMDiffVectorBundle_of_isSmoothOverReal (isSmoothOverReal_tensorSpinorCore hA)
omit [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] in
private theorem fiberSpinorConj_inCoordinates (A : FiniteRankBundleCore ℂ M) (a x : M)
    (hx : x ∈ (tensorSpinorCore A).core.baseSet a) :
    ContinuousLinearMap.inCoordinates (Fin (tensorSpinorCore A).rank → ℂ)
      (tensorSpinorCore A).core.Fiber (Fin (tensorSpinorCore A).rank → ℂ)
      (tensorSpinorCore A).core.Fiber a x a x ((fiberSpinorConj A x).toContinuousLinearMap) =
      (coordConjCLM A.rank).toContinuousLinearMap := by
  refine ContinuousLinearMap.ext fun w ↦ ?_
  rw [ContinuousLinearMap.inCoordinates_eq (by rwa [core_trivializationAt])
    (by rwa [core_trivializationAt])]
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearEquiv.coe_coe,
    Trivialization.continuousLinearEquivAt_apply,
    Trivialization.continuousLinearEquivAt_symm_apply, core_trivializationAt,
    (tensorSpinorCore A).core.localTriv_symm_apply (i := a) hx w,
    (tensorSpinorCore A).core.localTriv_apply, (tensorSpinorCore A).indexAt_eq x]
  change (tensorSpinorCore A).core.coordChange x a x
    (coordConj A.rank ((tensorSpinorCore A).core.coordChange a x x w)) = coordConj A.rank w
  rw [show coordConj A.rank ((tensorSpinorCore A).core.coordChange a x x w) =
    (tensorSpinorCore A).core.coordChange a x x (coordConj A.rank w) from
    coordConj_kronecker_comm (A.core.coordChange a x x) w]
  exact ((tensorSpinorCore A).core.coordChange_comp a x a x
    ⟨⟨hx, (tensorSpinorCore A).mem_baseSet_self x⟩, hx⟩ _).trans
    ((tensorSpinorCore A).core.coordChange_self a x hx _)
/-- Global smooth conjugation $J$ on $S \otimes_\mathbb{C} \overline{S}$ (`main.tex` 1020). -/
def spinorBundleConj {A : FiniteRankBundleCore ℂ M} (_hA : IsSmoothOverReal A) :
    TotalSpace (Fin (tensorSpinorCore A).rank → ℂ) (tensorSpinorCore A).core.Fiber ≃ₘ^∞⟮
      (𝓡 4).prod 𝓘(ℝ, Fin (tensorSpinorCore A).rank → ℂ),
      (𝓡 4).prod 𝓘(ℝ, Fin (tensorSpinorCore A).rank → ℂ)⟯
      TotalSpace (Fin (tensorSpinorCore A).rank → ℂ) (tensorSpinorCore A).core.Fiber :=
  TauCeti.bundleDiffeomorph (fiberSpinorConj A)
    ((TauCeti.contMDiff_hom_bundle_iff (fun x ↦ (fiberSpinorConj A x).toContinuousLinearMap)).mp
      (TauCeti.contMDiff_hom_bundle_of_inCoordinates_eq_const
        (c := fun _ ↦ (coordConjCLM A.rank).toContinuousLinearMap) fun a x hx _ ↦
          fiberSpinorConj_inCoordinates A a x (by rwa [core_trivializationAt] at hx)))
@[simp] theorem spinorBundleConj_apply {A : FiniteRankBundleCore ℂ M} (hA : IsSmoothOverReal A)
    (p : TotalSpace (Fin (tensorSpinorCore A).rank → ℂ) (tensorSpinorCore A).core.Fiber) :
    spinorBundleConj hA p = ⟨p.proj, fiberSpinorConj A p.proj p.2⟩ :=
  TauCeti.bundleDiffeomorph_apply _ _ p
theorem spinorBundleConj_involutive {A : FiniteRankBundleCore ℂ M} (hA : IsSmoothOverReal A) :
    Function.Involutive (spinorBundleConj hA) := fun ⟨x, v⟩ ↦ by
  simp only [spinorBundleConj_apply, TotalSpace.mk.injEq, heq_eq_eq, true_and]
  exact coordConj_involutive A.rank v
theorem isSubbundleFrameOn_worldLocalFrame {A : FiniteRankBundleCore ℂ M}
    (hA : IsSmoothOverReal A) (hA2 : A.rank = 2) (x₀ : M) :
    TauCeti.IsSubbundleFrameOn (Fin (tensorSpinorCore A).rank → ℂ) (worldSubbundle A)
      (worldLocalFrame A hA2 x₀) ((tensorSpinorCore A).core.baseSet x₀) := by
  have := tensorCMVB hA
  have : MemTrivializationAtlas ((tensorSpinorCore A).core.localTriv x₀) := ⟨⟨x₀, rfl⟩⟩
  have hφ {y} (hy : y ∈ (tensorSpinorCore A).core.baseSet x₀) :
      (fun k ↦ worldLocalFrame A hA2 x₀ k y) =
        ((worldSubbundle A y).subtype.comp (worldSubbundleFiberEquiv A y).symm.toLinearMap) ∘
          worldBasis (localSpinorBasis A hA2 x₀ hy) := funext fun k ↦
    (tensorFiberEquiv A y).injective <| (tensorFiberEquiv_worldLocalFrame A hA2 x₀ hy k).trans <|
      by rw [← coe_worldTetrad, ← worldBasis_apply,
        ← (worldSubbundleFiberEquiv A y).apply_symm_apply
          (worldBasis (localSpinorBasis A hA2 x₀ hy) k)]; rfl
  refine ⟨fun k ↦ (contMDiffOn_symm_baseSet (I := 𝓡 4) (n := ∞)
      (e := (tensorSpinorCore A).core.localTriv x₀) (worldTetradCoordRank hA2 k)).continuousOn,
    fun {y} hy ↦ ?_, fun {y} hy ↦ ?_⟩
  · rw [hφ hy]; exact (worldBasis (localSpinorBasis A hA2 x₀ hy)).linearIndependent.map' _
      (LinearMap.ker_eq_bot.mpr (Subtype.val_injective.comp
        (worldSubbundleFiberEquiv A y).symm.injective))
  · rw [hφ hy, Set.range_comp, ← Submodule.map_span,
      (worldBasis (localSpinorBasis A hA2 x₀ hy)).span_eq, Submodule.map_comp, Submodule.map_top,
      LinearEquiv.range, Submodule.map_top, Submodule.range_subtype]
theorem hasLocalContMDiffSubbundleFrames_worldSubbundle {A : FiniteRankBundleCore ℂ M}
    (hA : IsSmoothOverReal A) (hA2 : A.rank = 2) :
    TauCeti.HasLocalContMDiffSubbundleFrames (𝓡 4) ∞ (Fin (tensorSpinorCore A).rank → ℂ)
      (Fin 4) (worldSubbundle A) := by
  have := tensorCMVB hA; rw [TauCeti.hasLocalContMDiffSubbundleFrames_iff]
  intro x₀; have : MemTrivializationAtlas ((tensorSpinorCore A).core.localTriv x₀) := ⟨⟨x₀, rfl⟩⟩
  exact ⟨(tensorSpinorCore A).core.baseSet x₀, (tensorSpinorCore A).core.isOpen_baseSet x₀,
    (tensorSpinorCore A).mem_baseSet_self x₀, worldLocalFrame A hA2 x₀,
    isSubbundleFrameOn_worldLocalFrame hA hA2 x₀, fun k ↦ contMDiffOn_symm_baseSet (I := 𝓡 4)
      (n := ∞) (e := (tensorSpinorCore A).core.localTriv x₀) (worldTetradCoordRank hA2 k)⟩
theorem worldSubbundle_contMDiffVectorBundle {A : FiniteRankBundleCore ℂ M}
    (hA : IsSmoothOverReal A) (hA2 : A.rank = 2) :
    let hV := hasLocalContMDiffSubbundleFrames_worldSubbundle hA hA2
    let : TopologicalSpace (TotalSpace (Fin 4 → ℝ) fun x ↦ worldSubbundle A x) :=
      TauCeti.subbundleTopology (Fin (tensorSpinorCore A).rank → ℂ) (worldSubbundle A)
    let : FiberBundle (Fin 4 → ℝ) _ := hV.fiberBundle; let : VectorBundle ℝ _ _ := hV.vectorBundle
    ContMDiffVectorBundle ∞ (Fin 4 → ℝ) (fun x ↦ worldSubbundle A x) (𝓡 4) :=
  let := tensorCMVB hA
  (hasLocalContMDiffSubbundleFrames_worldSubbundle hA hA2).contMDiffVectorBundle
theorem spinorBundleConj_eq_maximalRealFormConjugationDiffeomorph
    {A : FiniteRankBundleCore ℂ M} (hA : IsSmoothOverReal A) (hA2 : A.rank = 2)
    (p : TotalSpace (Fin (tensorSpinorCore A).rank → ℂ) (tensorSpinorCore A).core.Fiber) :
    let hV := hasLocalContMDiffSubbundleFrames_worldSubbundle hA hA2
    let : TopologicalSpace (TotalSpace (Fin 4 → ℝ) fun x ↦ worldSubbundle A x) :=
      TauCeti.subbundleTopology (Fin (tensorSpinorCore A).rank → ℂ) (worldSubbundle A)
    let : FiberBundle (Fin 4 → ℝ) _ := hV.fiberBundle; let : VectorBundle ℝ _ _ := hV.vectorBundle
    let : ContMDiffVectorBundle ∞ (Fin (tensorSpinorCore A).rank → ℂ)
        (tensorSpinorCore A).core.Fiber (𝓡 4) :=
      contMDiffVectorBundle_of_isSmoothOverReal (isSmoothOverReal_tensorSpinorCore hA)
    spinorBundleConj hA p = TauCeti.maximalRealFormConjugationDiffeomorph (IB := 𝓡 4) (n := ∞)
        (F := Fin 4 → ℝ) (G := Fin (tensorSpinorCore A).rank → ℂ)
        (W := fun x ↦ worldSubbundle A x) (V := (tensorSpinorCore A).core.Fiber)
        (fun x ↦ (worldSubbundle A x).subtypeL) hV.contMDiff_totalSpace_inclusion
        (fun _ ↦ Subtype.val_injective) (fun x ↦ by simpa only [Submodule.toLinearMap_subtypeL,
          Submodule.range_subtype] using worldSubbundle_isMaximalTotallyReal A x) p := by
  intro hV _ _ _ _; rw [spinorBundleConj_apply]
  exact (TauCeti.maximalRealFormConjugationDiffeomorph_unique (IB := 𝓡 4) (n := ∞)
    (fun x ↦ (worldSubbundle A x).subtypeL) hV.contMDiff_totalSpace_inclusion
    (fun _ ↦ Subtype.val_injective) (fun x ↦ by simpa only [Submodule.toLinearMap_subtypeL,
      Submodule.range_subtype] using worldSubbundle_isMaximalTotallyReal A x)
    (fun x ↦ ⟨⟨fiberSpinorConj A x, map_add _⟩, fiberSpinorConj_smul A x⟩)
    (fun x w ↦ (mem_worldSubbundle_iff A x w.1).mp w.2) p).symm
theorem spinorBundleConj_eq_self_iff {A : FiniteRankBundleCore ℂ M} (hA : IsSmoothOverReal A)
    (p : TotalSpace (Fin (tensorSpinorCore A).rank → ℂ) (tensorSpinorCore A).core.Fiber) :
    spinorBundleConj hA p = p ↔ p.2 ∈ worldSubbundle A p.proj := by
  rcases p with ⟨x, v⟩; rw [spinorBundleConj_apply, TotalSpace.mk.injEq, heq_eq_eq]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨rfl, h⟩⟩
end SmoothConjugationAndSubbundle

/-! ### 3. Symplectic form $\varepsilon$, metric $g = \varepsilon \otimes \overline{\varepsilon}$,
and soldering $T\mathfrak{M} \simeq V$ -/
section SymplecticAndWorldMetric
variable [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
private theorem contMDiffAt_bilin_of_localFrame {F G ι : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [Finite ι]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {E : M → Type*} [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)]
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [FiberBundle F E] [VectorBundle ℝ F E]
    [ContMDiffVectorBundle ∞ F E (𝓡 4)]
    (β : ∀ x, E x →L[ℝ] E x →L[ℝ] G) (b : Module.Basis ι ℝ F)
    {x₀ : M} (e : Trivialization F (TotalSpace.proj : TotalSpace F E → M))
    [MemTrivializationAtlas e] (hx₀ : x₀ ∈ e.baseSet)
    (hβ : ∀ j k, ContMDiffOn (𝓡 4) 𝓘(ℝ, G) ∞
      (fun y ↦ β y (e.localFrame b j y) (e.localFrame b k y)) e.baseSet) :
    ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, F →L[ℝ] F →L[ℝ] G)) ∞
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] F →L[ℝ] G) (E := fun y ↦ E y →L[ℝ] E y →L[ℝ] G) x (β x))
      x₀ := by
  let := Fintype.ofFinite ι; let e' := trivializationAt (F →L[ℝ] G) (fun y ↦ E y →L[ℝ] G) x₀
  let e'' := trivializationAt G (Bundle.Trivial M G) x₀
  exact (contMDiffOn_hom_of_localFrame (b := b) (e := e) (e' := e') (u := e.baseSet ∩ e'.baseSet)
      contMDiffOn_id (mapsTo_id _) fun j ↦ contMDiffOn_hom_of_localFrame (b := b) (e := e)
        (e' := e'') (f := id) (u := e.baseSet ∩ e'.baseSet) contMDiffOn_id
        (fun _ hy ↦ ⟨hy.1, by simp [e'']⟩) fun k ↦
        (e''.contMDiffOn_iff fun _ _ ↦ e''.mem_source.mpr (Set.mem_univ _)).mpr
          ⟨contMDiffOn_id, (hβ j k).mono inter_subset_left⟩).contMDiffAt
    ((e.open_baseSet.inter e'.open_baseSet).mem_nhds
      ⟨hx₀, FiberBundle.mem_baseSet_trivializationAt' x₀⟩)
/-- Smooth symplectic form $\varepsilon$ on $S \to \mathfrak{M}$ (`main.tex` line 1020). -/
structure FiberSymplecticData (A : FiniteRankBundleCore ℂ M) where
  /-- Fiberwise complex volume isomorphism $\bigwedge^2 S_x \simeq \mathbb{C}$. -/
  wedgeIso : ∀ x : M, (⋀[ℂ]^2 (A.core.Fiber x)) ≃ₗ[ℂ] ℂ
  smooth : ∀ a : M, ∀ u v : Fin A.rank → ℂ, ContMDiffOn (𝓡 4) 𝓘(ℝ, ℂ) ∞
    (fun x ↦ symplecticForm (wedgeIso x) ((A.core.localTriv a).symm x u)
      ((A.core.localTriv a).symm x v)) (A.core.baseSet a)
namespace FiberSymplecticData
variable {A : FiniteRankBundleCore ℂ M} (ε : FiberSymplecticData A)
/-- The continuous `ℂ`-bilinear symplectic form $\varepsilon_x$ on `A.core.Fiber x`. -/
def form (x : M) : A.core.Fiber x →L[ℂ] A.core.Fiber x →L[ℂ] ℂ :=
  (symplecticForm (ε.wedgeIso x)).toContinuousBilinearMap
@[simp] theorem form_apply (x : M) (u v : A.core.Fiber x) :
    ε.form x u v = symplecticForm (ε.wedgeIso x) u v := (rfl)
theorem form_skew (x : M) (u v : A.core.Fiber x) : ε.form x u v = -ε.form x v u :=
  symplecticForm_skew (ε.wedgeIso x) u v
theorem form_nondegenerate (hA2 : A.rank = 2) (x : M) : (ε.form x).toBilinForm.Nondegenerate :=
  (show (ε.form x).toBilinForm = symplecticForm (ε.wedgeIso x) from LinearMap.ext₂ fun _ _ ↦ rfl)
    ▸ symplecticForm_nondegenerate (finrank_coreFiber A hA2 x) (ε.wedgeIso x)
/-- Scalar restriction of `ε.form x` to an `ℝ`-bilinear continuous form. -/
def realForm (x : M) : A.core.Fiber x →L[ℝ] A.core.Fiber x →L[ℝ] ℂ :=
  (ContinuousLinearMap.restrictScalarsL ℂ _ ℂ ℝ ℝ).comp ((ε.form x).restrictScalars ℝ)
@[simp] theorem realForm_apply (x : M) (u v : A.core.Fiber x) :
    ε.realForm x u v = symplecticForm (ε.wedgeIso x) u v := (rfl)
theorem contMDiff (hA : IsSmoothOverReal A) :
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, (Fin A.rank → ℂ) →L[ℝ] (Fin A.rank → ℂ) →L[ℝ] ℂ)) ∞
      (fun x ↦ TotalSpace.mk' ((Fin A.rank → ℂ) →L[ℝ] (Fin A.rank → ℂ) →L[ℝ] ℂ)
        (E := fun y ↦ A.core.Fiber y →L[ℝ] A.core.Fiber y →L[ℝ] ℂ) x (ε.realForm x)) := by
  intro x₀
  have : ContMDiffVectorBundle ∞ (Fin A.rank → ℂ) A.core.Fiber (𝓡 4) :=
    contMDiffVectorBundle_of_isSmoothOverReal hA
  let e : Trivialization (Fin A.rank → ℂ) TotalSpace.proj := A.core.localTriv x₀
  have : MemTrivializationAtlas e := ⟨⟨x₀, rfl⟩⟩; let b := Module.finBasis ℝ (Fin A.rank → ℂ)
  refine contMDiffAt_bilin_of_localFrame ε.realForm b e (A.mem_baseSet_self x₀) fun j k ↦
    (ε.smooth x₀ (b j) (b k)).congr fun y hy ↦ ?_
  change symplecticForm (ε.wedgeIso y) (e.localFrame b j y) (e.localFrame b k y) = _
  rw [← symmL_basis_eq_localFrame b hy, ← symmL_basis_eq_localFrame b hy, e.symmL_apply hy,
    e.symmL_apply hy]
end FiberSymplecticData
private theorem bilin_nondegenerate_of_equiv {V W : Type*} [AddCommMonoid V] [Module ℝ V]
    [AddCommMonoid W] [Module ℝ W] {B : LinearMap.BilinForm ℝ V} (hB : B.Nondegenerate)
    (e : W ≃ₗ[ℝ] V) : (B.compl₁₂ e.toLinearMap e.toLinearMap).Nondegenerate :=
  ⟨fun _ hv ↦ e.injective ((hB.1 _ fun u ↦ by simpa using hv (e.symm u)).trans e.map_zero.symm),
   fun _ hw ↦ e.injective ((hB.2 _ fun u ↦ by simpa using hw (e.symm u)).trans e.map_zero.symm)⟩
/-- Fiberwise real metric $g_x = (\varepsilon_x \otimes \overline{\varepsilon}_x)|_{V_x}$. -/
def worldMetricBilin {A : FiniteRankBundleCore ℂ M} (ε : FiberSymplecticData A) (x : M) :
    LinearMap.BilinForm ℝ (worldSubbundle A x) := (worldBilinReal (ε.wedgeIso x)).compl₁₂
  (worldSubbundleFiberEquiv A x).toLinearMap (worldSubbundleFiberEquiv A x).toLinearMap
/-- Continuous fiberwise bilinear form $g_x$ on `worldSubbundle A x`. -/
def worldMetricFiber {A : FiniteRankBundleCore ℂ M} (ε : FiberSymplecticData A) (x : M) :
    worldSubbundle A x →L[ℝ] worldSubbundle A x →L[ℝ] ℝ :=
  (worldMetricBilin ε x).toContinuousBilinearMap
@[simp] theorem worldMetricFiber_apply {A : FiniteRankBundleCore ℂ M} (ε : FiberSymplecticData A)
    (x : M) (u v : worldSubbundle A x) : worldMetricFiber ε x u v =
      worldBilinReal (ε.wedgeIso x) (worldSubbundleFiberEquiv A x u)
        (worldSubbundleFiberEquiv A x v) := (rfl)
theorem worldMetricFiber_isSymm {A : FiniteRankBundleCore ℂ M} (ε : FiberSymplecticData A)
    (x : M) : (worldMetricFiber ε x).toBilinForm.IsSymm :=
  ⟨fun _ _ ↦ (worldBilinReal_isSymm (ε.wedgeIso x)).eq _ _⟩
theorem worldMetricFiber_nondegenerate {A : FiniteRankBundleCore ℂ M} (hA2 : A.rank = 2)
    (ε : FiberSymplecticData A) (x : M) : (worldMetricFiber ε x).toBilinForm.Nondegenerate :=
  bilin_nondegenerate_of_equiv (worldBilinReal_nondegenerate (finrank_coreFiber A hA2 x) _)
    (worldSubbundleFiberEquiv A x)
private def worldMetricFiberIsometry {A : FiniteRankBundleCore ℂ M} (ε : FiberSymplecticData A)
    (x : M) : (worldMetricFiber ε x).toBilinForm.toQuadraticMap.IsometryEquiv
      (worldQuadraticForm (ε.wedgeIso x)) where
  toLinearEquiv := worldSubbundleFiberEquiv A x
  map_app' u := by simp [worldQuadraticForm_apply, worldMetricFiber_apply]
theorem worldMetricFiber_sigPos {A : FiniteRankBundleCore ℂ M} (hA2 : A.rank = 2)
    (ε : FiberSymplecticData A) (x : M) :
    _root_.sigPos (worldMetricFiber ε x).toBilinForm.toQuadraticMap = 1 :=
  (QuadraticMap.Equivalent.sigPos_eq ⟨worldMetricFiberIsometry ε x⟩).trans
    (sigPos_worldQuadraticForm (finrank_coreFiber A hA2 x) (ε.wedgeIso x))
theorem worldMetricFiber_sigNeg {A : FiniteRankBundleCore ℂ M} (hA2 : A.rank = 2)
    (ε : FiberSymplecticData A) (x : M) :
    _root_.sigNeg (worldMetricFiber ε x).toBilinForm.toQuadraticMap = 3 :=
  (QuadraticMap.Equivalent.sigNeg_eq ⟨worldMetricFiberIsometry ε x⟩).trans
    (sigNeg_worldQuadraticForm (finrank_coreFiber A hA2 x) (ε.wedgeIso x))
private def worldTetradCoeff : Fin 4 → Fin 2 → Fin 2 → ℂ
  | 0, 0, 0 | 0, 1, 1 | 1, 0, 1 | 1, 1, 0 | 3, 0, 0 => ((Real.sqrt 2)⁻¹ : ℝ)
  | 2, 0, 1 => ((Real.sqrt 2)⁻¹ : ℝ) * Complex.I
  | 2, 1, 0 => -(((Real.sqrt 2)⁻¹ : ℝ) * Complex.I)
  | 3, 1, 1 => -(((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
  | _, _, _ => 0
private theorem worldBilinComplex_worldTetradTensor_eq_sum {S : Type*} [AddCommGroup S]
    [Module ℂ S] (φ : (⋀[ℂ]^2 S) ≃ₗ[ℂ] ℂ) (e : Module.Basis (Fin 2) ℂ S) (i j : Fin 4) :
    worldBilinComplex φ (worldTetradTensor e i) (worldTetradTensor e j) =
      ∑ a : Fin 2, ∑ b : Fin 2, ∑ c : Fin 2, ∑ d : Fin 2,
        (worldTetradCoeff i a b * worldTetradCoeff j c d) *
          (symplecticForm φ (e a) (e c) * starRingEnd ℂ (symplecticForm φ (e b) (e d))) := by
  have ht k : worldTetradTensor e k =
      ∑ a : Fin 2, ∑ b : Fin 2, worldTetradCoeff k a b • (e a ⊗ₜ[ℂ] toConj (e b)) := by
    fin_cases k <;> simp [Fin.sum_univ_two, worldTetradCoeff, worldTetradTensor_zero,
      worldTetradTensor_one, worldTetradTensor_two, worldTetradTensor_three, smul_add, smul_smul,
      sub_eq_add_neg]
  rw [ht i]; simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply]
  simp only [ht j, map_sum, map_smul, smul_eq_mul, worldBilinComplex_tmul,
    conjSymplecticForm_toConj, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
private theorem contMDiffOn_sum_fin2 {u : Set M} {f : Fin 2 → M → ℂ}
    (hf : ∀ i, ContMDiffOn (𝓡 4) 𝓘(ℝ, ℂ) ∞ (f i) u) :
    ContMDiffOn (𝓡 4) 𝓘(ℝ, ℂ) ∞ (fun y ↦ ∑ i : Fin 2, f i y) u :=
  ((hf 0).add (hf 1)).congr fun y _ ↦ Fin.sum_univ_two fun i ↦ f i y
private theorem contMDiffOn_mul_complex {u : Set M} {f g : M → ℂ}
    (hf : ContMDiffOn (𝓡 4) 𝓘(ℝ, ℂ) ∞ f u) (hg : ContMDiffOn (𝓡 4) 𝓘(ℝ, ℂ) ∞ g u) :
    ContMDiffOn (𝓡 4) 𝓘(ℝ, ℂ) ∞ (fun y ↦ f y * g y) u :=
  ((contMDiffOn_const (c := ContinuousLinearMap.mul ℝ ℂ)).clm_apply hf).clm_apply hg
/-- Smooth metric $g = \varepsilon \otimes \overline{\varepsilon}$ on $V$ (`main.tex` 1021). -/
def worldMetricSection {A : FiniteRankBundleCore ℂ M} (hA : IsSmoothOverReal A) (hA2 : A.rank = 2)
    (ε : FiberSymplecticData A) :
    let hV := hasLocalContMDiffSubbundleFrames_worldSubbundle hA hA2
    let : TopologicalSpace (TotalSpace (Fin 4 → ℝ) fun x ↦ worldSubbundle A x) :=
      TauCeti.subbundleTopology (Fin (tensorSpinorCore A).rank → ℂ) (worldSubbundle A)
    let : FiberBundle (Fin 4 → ℝ) _ := hV.fiberBundle; let : VectorBundle ℝ _ _ := hV.vectorBundle
    Cₛ^∞⟮𝓡 4; (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) →L[ℝ] ℝ,
      fun x ↦ worldSubbundle A x →L[ℝ] worldSubbundle A x →L[ℝ] ℝ⟯ := by
  let hV := hasLocalContMDiffSubbundleFrames_worldSubbundle hA hA2
  let : TopologicalSpace (TotalSpace (Fin 4 → ℝ) fun x ↦ worldSubbundle A x) :=
    TauCeti.subbundleTopology (Fin (tensorSpinorCore A).rank → ℂ) (worldSubbundle A)
  let : FiberBundle (Fin 4 → ℝ) _ := hV.fiberBundle; let : VectorBundle ℝ _ _ := hV.vectorBundle
  have := tensorCMVB hA; have := hV.contMDiffVectorBundle
  refine ⟨fun x ↦ worldMetricFiber ε x, fun x₀ ↦ ?_⟩
  have : MemTrivializationAtlas ((tensorSpinorCore A).core.localTriv x₀) := ⟨⟨x₀, rfl⟩⟩
  let hX := isSubbundleFrameOn_worldLocalFrame hA hA2 x₀
  let eV := hX.trivialization ((tensorSpinorCore A).core.isOpen_baseSet x₀)
  have : MemTrivializationAtlas eV := ⟨(hV.mem_trivializationAtlas_fiberBundle_iff _).mpr
    ⟨_, (tensorSpinorCore A).core.isOpen_baseSet x₀, _, hX, fun k ↦ contMDiffOn_symm_baseSet
      (I := 𝓡 4) (n := ∞) (e := (tensorSpinorCore A).core.localTriv x₀)
      (worldTetradCoordRank hA2 k), rfl⟩⟩
  let b := Pi.basisFun ℝ (Fin 4)
  refine contMDiffAt_bilin_of_localFrame (worldMetricFiber ε) b eV (by
    rw [hX.trivialization_baseSet]; exact (tensorSpinorCore A).mem_baseSet_self x₀) fun j k ↦ ?_
  have heV_sub : eV.baseSet ⊆ A.core.baseSet x₀ := by
    rw [hX.trivialization_baseSet]; exact inter_subset_left
  let b0 (a : Fin 2) := Pi.basisFun ℂ (Fin A.rank) ((finCongr hA2).symm a)
  refine ((Complex.reCLM.contDiff (n := ∞)).contMDiff.comp_contMDiffOn
    (contMDiffOn_sum_fin2 fun a ↦ contMDiffOn_sum_fin2 fun b₁ ↦
      contMDiffOn_sum_fin2 fun c ↦ contMDiffOn_sum_fin2 fun d ↦ contMDiffOn_mul_complex
        (contMDiffOn_const (c := worldTetradCoeff j a b₁ * worldTetradCoeff k c d))
        (contMDiffOn_mul_complex ((ε.smooth x₀ (b0 a) (b0 c)).mono heV_sub)
          ((Complex.conjCLE.contDiff (n := ∞)).contMDiff.comp_contMDiffOn
            ((ε.smooth x₀ (b0 b₁) (b0 d)).mono heV_sub))))).congr fun y hy ↦ ?_
  have hy' : y ∈ (tensorSpinorCore A).core.baseSet x₀ := hX.trivialization_baseSet _ ▸ hy
  have he r : (eV.localFrame b r y : (tensorSpinorCore A).core.Fiber y) =
      worldLocalFrame A hA2 x₀ r y := by
    rw [← symmL_basis_eq_localFrame b hy, eV.symmL_apply hy]
    have hmk := (eV.mk_symm hy (b r)).trans
      (hX.trivialization_symm_apply ((tensorSpinorCore A).core.isOpen_baseSet x₀) hy')
    rw [TotalSpace.mk.injEq, heq_eq_eq] at hmk
    rw [hmk.2, hX.coe_basis_equivFun_symm hy']; simp [b]
  rw [worldMetricFiber_apply, ← Complex.ofReal_re (worldBilinReal _ _ _), worldBilinReal_apply]
  simp only [worldSubbundleFiberEquiv_apply, he, tensorFiberEquiv_worldLocalFrame A hA2 x₀ hy',
    worldBilinComplex_worldTetradTensor_eq_sum, localSpinorBasis_apply]; rfl
@[simp] theorem worldMetricSection_apply {A : FiniteRankBundleCore ℂ M}
    (hA : IsSmoothOverReal A) (hA2 : A.rank = 2) (ε : FiberSymplecticData A)
    (x : M) (u v : worldSubbundle A x) :
    worldMetricSection hA hA2 ε x u v = worldMetricFiber ε x u v := (rfl)
/-- Soldering isomorphism $\Theta : T\mathfrak{M} \simeq V$ (`main.tex` lines 1026--1031). -/
structure SpacetimeSoldering [IsManifold (𝓡 4) ∞ M] (A : FiniteRankBundleCore ℂ M) where
  /-- Fiberwise `ℝ`-linear isomorphism $T_x \mathfrak{M} \simeq_{\mathbb{R}} V_x$. -/
  toEquiv : ∀ x : M, TangentSpace (𝓡 4) x ≃L[ℝ] worldSubbundle A x
  smooth : ContMDiff ((𝓡 4).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)))
    ((𝓡 4).prod 𝓘(ℝ, Fin (tensorSpinorCore A).rank → ℂ)) ∞
    (fun p : TotalSpace (EuclideanSpace ℝ (Fin 4)) (TangentSpace (𝓡 4)) ↦
      TotalSpace.mk' (Fin (tensorSpinorCore A).rank → ℂ) p.proj
        (toEquiv p.proj p.2 : (tensorSpinorCore A).core.Fiber p.proj))
theorem SpacetimeSoldering.contMDiff_subbundle [IsManifold (𝓡 4) ∞ M]
    {A : FiniteRankBundleCore ℂ M} (hA : IsSmoothOverReal A) (hA2 : A.rank = 2)
    (Θ : SpacetimeSoldering A) :
    let hV := hasLocalContMDiffSubbundleFrames_worldSubbundle hA hA2
    let : TopologicalSpace (TotalSpace (Fin 4 → ℝ) fun x ↦ worldSubbundle A x) :=
      TauCeti.subbundleTopology (Fin (tensorSpinorCore A).rank → ℂ) (worldSubbundle A)
    let : FiberBundle (Fin 4 → ℝ) _ := hV.fiberBundle; let : VectorBundle ℝ _ _ := hV.vectorBundle
    ContMDiff ((𝓡 4).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) ((𝓡 4).prod 𝓘(ℝ, Fin 4 → ℝ)) ∞
      (fun p : TotalSpace (EuclideanSpace ℝ (Fin 4)) (TangentSpace (𝓡 4)) ↦
        TotalSpace.mk' (Fin 4 → ℝ) (E := fun x ↦ worldSubbundle A x) p.proj
          (Θ.toEquiv p.proj p.2)) :=
  let hV := hasLocalContMDiffSubbundleFrames_worldSubbundle hA hA2; let := tensorCMVB hA
  fun p ↦ hV.contMDiffAt_totalSpace_mk le_rfl (Θ.smooth p) (fun q ↦ (Θ.toEquiv q.proj q.2).2)
private def spacetimeMetricFiber [IsManifold (𝓡 4) ∞ M] {A : FiniteRankBundleCore ℂ M}
    (ε : FiberSymplecticData A) (Θ : SpacetimeSoldering A) (x : M) :
    TangentSpace (𝓡 4) x →L[ℝ] TangentSpace (𝓡 4) x →L[ℝ] ℝ :=
  (ContinuousLinearMap.precomp ℝ (Θ.toEquiv x).toContinuousLinearMap).comp
    ((worldMetricFiber ε x).comp (Θ.toEquiv x).toContinuousLinearMap)
private theorem spacetimeMetric_contMDiff [IsManifold (𝓡 4) ∞ M]
    {A : FiniteRankBundleCore ℂ M} (hA : IsSmoothOverReal A) (hA2 : A.rank = 2)
    (ε : FiberSymplecticData A) (Θ : SpacetimeSoldering A) :
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 4) →L[ℝ]
      EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ)
        (E := fun y ↦ TangentSpace (𝓡 4) y →L[ℝ] TangentSpace (𝓡 4) y →L[ℝ] ℝ)
        x (spacetimeMetricFiber ε Θ x)) := fun x₀ ↦ by
  let hV := hasLocalContMDiffSubbundleFrames_worldSubbundle hA hA2
  let : TopologicalSpace (TotalSpace (Fin 4 → ℝ) fun x ↦ worldSubbundle A x) :=
    TauCeti.subbundleTopology (Fin (tensorSpinorCore A).rank → ℂ) (worldSubbundle A)
  let : FiberBundle (Fin 4 → ℝ) _ := hV.fiberBundle; let : VectorBundle ℝ _ _ := hV.vectorBundle
  have := tensorCMVB hA; have := hV.contMDiffVectorBundle
  let eT := trivializationAt (EuclideanSpace ℝ (Fin 4)) (TangentSpace (𝓡 4)) x₀
  let e'' := trivializationAt ℝ (Bundle.Trivial M ℝ) x₀
  let bT := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  refine contMDiffAt_bilin_of_localFrame (spacetimeMetricFiber ε Θ) bT eT
    (FiberBundle.mem_baseSet_trivializationAt' x₀) fun j k ↦ ?_
  have hsec r : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, Fin 4 → ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (Fin 4 → ℝ) (E := fun z ↦ worldSubbundle A z) y
        (Θ.toEquiv y (eT.localFrame bT r y))) eT.baseSet :=
    ((Θ.contMDiff_subbundle hA hA2).comp_contMDiffOn (contMDiffOn_symm_baseSet (I := 𝓡 4)
      (n := ∞) (e := eT) (bT r))).congr fun y hy ↦ by
        dsimp only [Function.comp_apply]
        rw [← symmL_basis_eq_localFrame bT hy, eT.symmL_apply hy]
  exact ((e''.contMDiffOn_iff fun _ _ ↦ e''.mem_source.mpr (Set.mem_univ _)).mp
    ((worldMetricSection hA hA2 ε).contMDiff.contMDiffOn.clm_bundle_apply₂ (hsec j) (hsec k))).2
/-- Spacetime Lorentz metric $g_{\mathfrak{M}} = \Theta^*(g)$ (`main.tex` 1021--1031). -/
def spacetimeMetric [IsManifold (𝓡 4) ∞ M] {A : FiniteRankBundleCore ℂ M}
    (hA : IsSmoothOverReal A) (hA2 : A.rank = 2) (ε : FiberSymplecticData A)
    (Θ : SpacetimeSoldering A) : ContMDiffNondegenerateMetric (I := 𝓡 4) (M := M) where
  toContMDiffSection := ⟨fun x ↦ spacetimeMetricFiber ε Θ x, spacetimeMetric_contMDiff hA hA2 ε Θ⟩
  symm x := ⟨fun _ _ ↦ (worldMetricFiber_isSymm ε x).eq _ _⟩
  nondegenerate x := bilin_nondegenerate_of_equiv
    (worldMetricFiber_nondegenerate hA2 ε x) (Θ.toEquiv x).toLinearEquiv
@[simp] theorem spacetimeMetric_apply [IsManifold (𝓡 4) ∞ M]
    {A : FiniteRankBundleCore ℂ M} (hA : IsSmoothOverReal A) (hA2 : A.rank = 2)
    (ε : FiberSymplecticData A) (Θ : SpacetimeSoldering A) (x : M) (v w : TangentSpace (𝓡 4) x) :
    spacetimeMetric hA hA2 ε Θ x v w = worldMetricFiber ε x (Θ.toEquiv x v) (Θ.toEquiv x w) :=
  (rfl)
/-- **Signature theorem (`main.tex` 1021)**: $g_{\mathfrak{M}}$ has signature `(1, 3)`. -/
theorem spacetimeMetric_signature [IsManifold (𝓡 4) ∞ M] {A : FiniteRankBundleCore ℂ M}
    (hA : IsSmoothOverReal A) (hA2 : A.rank = 2) (ε : FiberSymplecticData A)
    (Θ : SpacetimeSoldering A) (x : M) : (spacetimeMetric hA hA2 ε Θ).signature x = (1, 3) :=
  have heq : (spacetimeMetric hA hA2 ε Θ x).toBilinForm.toQuadraticMap.Equivalent
      (worldMetricFiber ε x).toBilinForm.toQuadraticMap :=
    ⟨{ toLinearEquiv := (Θ.toEquiv x).toLinearEquiv, map_app' := fun v ↦ by simp }⟩
  Prod.ext (by simp [heq.sigPos_eq, worldMetricFiber_sigPos hA2 ε x])
    (by simp [heq.sigNeg_eq, worldMetricFiber_sigNeg hA2 ε x])
/-- The negated spacetime metric $-g_{\mathfrak{M}}$ in the `(-, +, +, +)` convention. -/
def negSpacetimeMetric [IsManifold (𝓡 4) ∞ M] {A : FiniteRankBundleCore ℂ M}
    (hA : IsSmoothOverReal A) (hA2 : A.rank = 2) (ε : FiberSymplecticData A)
    (Θ : SpacetimeSoldering A) : ContMDiffNondegenerateMetric (I := 𝓡 4) (M := M) where
  toContMDiffSection := -(spacetimeMetric hA hA2 ε Θ).toContMDiffSection
  symm x := ⟨fun v w ↦ congrArg Neg.neg (((spacetimeMetric hA hA2 ε Θ).symm x).eq v w)⟩
  nondegenerate x :=
    ⟨fun v hv ↦ ((spacetimeMetric hA hA2 ε Θ).nondegenerate x).1 v fun w ↦ neg_eq_zero.mp (hv w),
     fun w hw ↦ ((spacetimeMetric hA hA2 ε Θ).nondegenerate x).2 w fun v ↦ neg_eq_zero.mp (hw v)⟩
@[simp] theorem negSpacetimeMetric_apply [IsManifold (𝓡 4) ∞ M]
    {A : FiniteRankBundleCore ℂ M} (hA : IsSmoothOverReal A) (hA2 : A.rank = 2)
    (ε : FiberSymplecticData A) (Θ : SpacetimeSoldering A) (x : M) (v w : TangentSpace (𝓡 4) x) :
    negSpacetimeMetric hA hA2 ε Θ x v w = -(spacetimeMetric hA hA2 ε Θ x v w) := (rfl)
/-- Under sign reversal to `(-, +, +, +)`, `-g` satisfies `IsLorentzianMetric 3` globally. -/
theorem negSpacetimeMetric_isLorentzian [IsManifold (𝓡 4) ∞ M] {A : FiniteRankBundleCore ℂ M}
    (hA : IsSmoothOverReal A) (hA2 : A.rank = 2) (ε : FiberSymplecticData A)
    (Θ : SpacetimeSoldering A) : IsLorentzianMetric 3 (negSpacetimeMetric hA hA2 ε Θ) := by
  rw [isLorentzianMetric_iff]; intro x
  have hq : (negSpacetimeMetric hA hA2 ε Θ x).toBilinForm.toQuadraticMap =
      -(spacetimeMetric hA hA2 ε Θ x).toBilinForm.toQuadraticMap := by ext; rfl
  have h := Prod.ext_iff.mp (spacetimeMetric_signature hA hA2 ε Θ x)
  exact Prod.ext (by simpa [hq, sigPos_neg] using h.2) (by simpa [hq, sigNeg_neg] using h.1)
end SymplecticAndWorldMetric

/-! ### 4. $2$-spinor fields, $4$-spinor fields, and fiberwise Clifford module -/
section SpinorFieldsAndClifford
/-- Fiberwise `(diracSpinorCore A).core.Fiber x ≃ₗ[ℂ] DiracSpinorSpace (A.core.Fiber x)`. -/
def diracFiberEquiv (A : FiniteRankBundleCore ℂ M) (x : M) :
    (diracSpinorCore A).core.Fiber x ≃ₗ[ℂ] DiracSpinorSpace (A.core.Fiber x) :=
  (TauCeti.splitCoords (𝕜 := ℂ) A.rank (conjSpinorCore A).rank).toLinearEquiv.trans
    ((LinearEquiv.refl ℂ (A.core.Fiber x)).prodCongr (conjFiberEquiv A x))
@[simp] theorem diracFiberEquiv_apply (A : FiniteRankBundleCore ℂ M) (x : M)
    (v : (diracSpinorCore A).core.Fiber x) : diracFiberEquiv A x v =
      ((TauCeti.splitCoords (𝕜 := ℂ) A.rank (conjSpinorCore A).rank v).1,
        conjFiberEquiv A x (TauCeti.splitCoords (𝕜 := ℂ) A.rank (conjSpinorCore A).rank v).2) :=
  (rfl)
theorem diracFiberEquiv_coordChange (A : FiniteRankBundleCore ℂ M) (i j x : M)
    (v : (diracSpinorCore A).core.Fiber x) :
    diracFiberEquiv A x (((diracSpinorCore A).core.coordChange i j x) v) =
      (A.core.coordChange i j x (diracFiberEquiv A x v).1,
        conjLinearMap (A.core.coordChange i j x).toLinearMap (diracFiberEquiv A x v).2) := by
  have hs := FiniteRankBundleCore.splitCoords_coordChange_whitneySum A (conjSpinorCore A) i j x v
  rw [diracFiberEquiv_apply A x (((diracSpinorCore A).core.coordChange i j x) v),
    diracFiberEquiv_apply]; have h1 := congrArg Prod.fst hs
  exact Prod.ext h1 ((congrArg (conjFiberEquiv A x) (congrArg Prod.snd hs)).trans
    (conjFiberEquiv_coordChange A i j x _))
/-- Fiberwise $\mathbb{Z}/2\mathbb{Z}$-grading on `(diracSpinorCore A).core.Fiber x`. -/
def diracGradingFiber (A : FiniteRankBundleCore ℂ M) (x : M) (i : ZMod 2) :
    Submodule ℂ ((diracSpinorCore A).core.Fiber x) :=
  (diracGrading (A.core.Fiber x) i).comap (diracFiberEquiv A x).toLinearMap
variable [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
/-- Smooth $2$-spinor fields over $\mathfrak{M}$ (`main.tex` line 1031). -/
abbrev TwoSpinorField (A : FiniteRankBundleCore ℂ M) := Cₛ^∞⟮𝓡 4; Fin A.rank → ℂ, A.core.Fiber⟯
/-- Smooth conjugate $2$-spinor fields over $\mathfrak{M}$ (`main.tex` lines 1020, 1031). -/
abbrev ConjugateTwoSpinorField (A : FiniteRankBundleCore ℂ M) :=
  Cₛ^∞⟮𝓡 4; Fin (conjSpinorCore A).rank → ℂ, (conjSpinorCore A).core.Fiber⟯
/-- Smooth $4$-spinor fields over $\mathfrak{M}$ (`main.tex` line 1032). -/
abbrev FourSpinorField (A : FiniteRankBundleCore ℂ M) :=
  Cₛ^∞⟮𝓡 4; Fin (diracSpinorCore A).rank → ℂ, (diracSpinorCore A).core.Fiber⟯
private def splitProjSection {A Z : FiniteRankBundleCore ℂ M}
    (f : (Fin (diracSpinorCore A).rank → ℂ) →L[ℝ] Fin Z.rank → ℂ)
    (hf : ∀ x x₀ v, Z.core.coordChange x x₀ x (f v) =
      f ((diracSpinorCore A).core.coordChange x x₀ x v)) (Ψ : FourSpinorField A) :
    Cₛ^∞⟮𝓡 4; Fin Z.rank → ℂ, Z.core.Fiber⟯ :=
  ⟨fun x ↦ f (Ψ x), fun x₀ ↦ (Bundle.contMDiffAt_section_iff x₀).mpr
    (((f.contDiff (n := ∞)).contMDiff.contMDiffAt.comp x₀
      ((Bundle.contMDiffAt_section_iff x₀).mp (Ψ.contMDiff x₀))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x ↦ (core_trivializationAt_apply Z x₀ x _).trans <|
        (hf x x₀ (Ψ x)).trans (congrArg f (core_trivializationAt_apply _ x₀ x _).symm)))⟩
/-- Smooth splitting `FourSpinorField A ≃ₗ[ℝ] TwoSpinorField A × ConjugateTwoSpinorField A`. -/
def fourSpinorFieldEquiv (A : FiniteRankBundleCore ℂ M) :
    FourSpinorField A ≃ₗ[ℝ] (TwoSpinorField A × ConjugateTwoSpinorField A) :=
  let sp := TauCeti.splitCoords (𝕜 := ℂ) (M := ℂ) A.rank (conjSpinorCore A).rank
  let spR := sp.toContinuousLinearMap.restrictScalars ℝ
  let spRS := sp.symm.toContinuousLinearMap.restrictScalars ℝ
  let hsp x x₀ v := FiniteRankBundleCore.splitCoords_coordChange_whitneySum A _ x x₀ x v
  { toFun Ψ := (splitProjSection ((ContinuousLinearMap.fst ℝ (Fin A.rank → ℂ) _).comp spR)
        (fun x x₀ v ↦ (congrArg Prod.fst (hsp x x₀ v)).symm) Ψ,
       splitProjSection ((ContinuousLinearMap.snd ℝ (Fin A.rank → ℂ) _).comp spR)
        (fun x x₀ v ↦ (congrArg Prod.snd (hsp x x₀ v)).symm) Ψ)
    invFun p := ⟨fun x ↦ sp.symm (p.1 x, p.2 x), fun x₀ ↦ (Bundle.contMDiffAt_section_iff x₀).mpr
      (((spRS.contDiff (n := ∞)).contMDiff.contMDiffAt.comp x₀
        (((Bundle.contMDiffAt_section_iff x₀).mp (p.1.contMDiff x₀)).prodMk_space
          ((Bundle.contMDiffAt_section_iff x₀).mp (p.2.contMDiff x₀)))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun x ↦ by
          have hs := hsp x x₀ (sp.symm (p.1 x, p.2 x)); rw [sp.apply_symm_apply] at hs
          refine (core_trivializationAt_apply (diracSpinorCore A) x₀ x _).trans
            (sp.injective (hs.trans ?_))
          change _ = sp (sp.symm _); rw [sp.apply_symm_apply]
          exact Prod.ext (core_trivializationAt_apply A x₀ x (p.1 x)).symm
            (core_trivializationAt_apply (conjSpinorCore A) x₀ x (p.2 x)).symm))⟩
    map_add' _ _ := Prod.ext (ContMDiffSection.ext fun _ ↦ congrArg Prod.fst (sp.map_add _ _))
      (ContMDiffSection.ext fun _ ↦ congrArg Prod.snd (sp.map_add _ _))
    map_smul' r _ := Prod.ext (ContMDiffSection.ext fun _ ↦ congrArg Prod.fst (spR.map_smul r _))
      (ContMDiffSection.ext fun _ ↦ congrArg Prod.snd (spR.map_smul r _))
    left_inv Ψ := ContMDiffSection.ext fun x ↦ sp.symm_apply_apply (Ψ x)
    right_inv p := Prod.ext
      (ContMDiffSection.ext fun x ↦ congrArg Prod.fst (sp.apply_symm_apply (p.1 x, p.2 x)))
      (ContMDiffSection.ext fun x ↦ congrArg Prod.snd (sp.apply_symm_apply (p.1 x, p.2 x))) }
/-- Quadratic form of the world-vector metric $g_x$ on `worldSubbundle A x`. -/
abbrev worldCliffordQuadratic {A : FiniteRankBundleCore ℂ M} (ε : FiberSymplecticData A)
    (x : M) : QuadraticForm ℝ (worldSubbundle A x) :=
  (worldMetricFiber ε x).toBilinForm.toQuadraticMap
private def worldCliffordIso {A : FiniteRankBundleCore ℂ M} (ε : FiberSymplecticData A) (x : M) :
    CliffordAlgebra (worldCliffordQuadratic ε x) ≃ₐ[ℝ]
      CliffordAlgebra (worldQuadraticForm (ε.wedgeIso x)) :=
  CliffordAlgebra.equivOfIsometry (worldMetricFiberIsometry ε x)
private def diracEndIso (A : FiniteRankBundleCore ℂ M) (x : M) :
    Module.End ℂ (DiracSpinorSpace (A.core.Fiber x)) ≃ₐ[ℂ]
      Module.End ℂ ((diracSpinorCore A).core.Fiber x) := (diracFiberEquiv A x).symm.conjAlgEquiv ℂ
/-- Fiberwise Clifford map $V_x \to \mathrm{End}_\mathbb{C}(\mathfrak{S}_x)$ (`main.tex` 1034). -/
def worldCliffordMap {A : FiniteRankBundleCore ℂ M} (ε : FiberSymplecticData A) (x : M) :
    worldSubbundle A x →ₗ[ℝ] Module.End ℂ ((diracSpinorCore A).core.Fiber x) where
  toFun v :=
    diracEndIso A x (cliffordMapComplex (ε.wedgeIso x) (worldSubbundleFiberEquiv A x v).1)
  map_add' _ _ := by simp [map_add]
  map_smul' r v := by simp only [RingHom.id_apply, map_smul, Submodule.coe_smul,
    ← algebraMap_smul ℂ r, Complex.coe_algebraMap]
theorem worldCliffordMap_anticomm {A : FiniteRankBundleCore ℂ M} (hA2 : A.rank = 2)
    (ε : FiberSymplecticData A) (x : M) (u v : worldSubbundle A x) :
    worldCliffordMap ε x u * worldCliffordMap ε x v +
      worldCliffordMap ε x v * worldCliffordMap ε x u =
      (2 * worldMetricFiber ε x u v) • (1 : Module.End ℂ ((diracSpinorCore A).core.Fiber x)) := by
  simp only [worldCliffordMap, LinearMap.coe_mk, AddHom.coe_mk, ← map_mul, ← map_add,
    cliffordMapComplex_anticomm (finrank_coreFiber A hA2 x) (ε.wedgeIso x),
    ← worldBilinReal_apply, map_smul, map_one, ← Complex.coe_algebraMap,
    ← algebraMap_smul ℂ (2 * worldMetricFiber ε x u v) (1 : Module.End ℂ _)]
  simp [Complex.coe_algebraMap]
/-- Fiberwise Clifford action $\mathcal{C}\ell(V_x, Q_x) \to_{\mathbb{R}}
\mathrm{End}_\mathbb{C}(\mathfrak{S}_x)$ (`main.tex` line 1034). -/
def worldCliffordLift {A : FiniteRankBundleCore ℂ M} (hA2 : A.rank = 2)
    (ε : FiberSymplecticData A) (x : M) : CliffordAlgebra (worldCliffordQuadratic ε x) →ₐ[ℝ]
      Module.End ℂ ((diracSpinorCore A).core.Fiber x) :=
  ((diracEndIso A x).restrictScalars ℝ).toAlgHom.comp
    ((cliffordRealLift (finrank_coreFiber A hA2 x) (ε.wedgeIso x)).comp
      (worldCliffordIso ε x).toAlgHom)
@[simp] theorem worldCliffordLift_ι {A : FiniteRankBundleCore ℂ M} (hA2 : A.rank = 2)
    (ε : FiberSymplecticData A) (x : M) (v : worldSubbundle A x) :
    worldCliffordLift hA2 ε x (CliffordAlgebra.ι (worldCliffordQuadratic ε x) v) =
      worldCliffordMap ε x v := by
  simp [worldCliffordLift, worldCliffordIso, worldCliffordMap, worldMetricFiberIsometry]; rfl
/-- Complexified Clifford isomorphism $\mathcal{C}\ell(V_x, Q_x) \otimes_\mathbb{R} \mathbb{C}
\simeq_\mathbb{C} \mathrm{End}_\mathbb{C}(\mathfrak{S}_x)$ (`main.tex` line 1034). -/
def worldCliffordAlgebraTensorComplexEquiv {A : FiniteRankBundleCore ℂ M} (hA2 : A.rank = 2)
    (ε : FiberSymplecticData A) (x : M) :
    let : Algebra ℂ (CliffordAlgebra (worldCliffordQuadratic ε x) ⊗[ℝ] ℂ) :=
      Algebra.TensorProduct.rightAlgebra
    (CliffordAlgebra (worldCliffordQuadratic ε x) ⊗[ℝ] ℂ) ≃ₐ[ℂ]
      Module.End ℂ ((diracSpinorCore A).core.Fiber x) :=
  let : Algebra ℂ (CliffordAlgebra (worldCliffordQuadratic ε x) ⊗[ℝ] ℂ) :=
    Algebra.TensorProduct.rightAlgebra
  let : Algebra ℂ (CliffordAlgebra (worldQuadraticForm (ε.wedgeIso x)) ⊗[ℝ] ℂ) :=
    Algebra.TensorProduct.rightAlgebra
  let eR := Algebra.TensorProduct.congr (worldCliffordIso ε x) (AlgEquiv.refl (R := ℝ) (A₁ := ℂ))
  AlgEquiv.trans
    { toRingEquiv := eR.toRingEquiv
      commutes' c := by change eR (1 ⊗ₜ[ℝ] c) = 1 ⊗ₜ[ℝ] c; simp [eR] }
    ((cliffordAlgebraTensorComplexEquiv (finrank_coreFiber A hA2 x) (ε.wedgeIso x)).trans
      (diracEndIso A x))
private theorem diracFiberEquiv_worldCliffordLift {A : FiniteRankBundleCore ℂ M}
    (hA2 : A.rank = 2) (ε : FiberSymplecticData A) (x : M)
    (a : CliffordAlgebra (worldCliffordQuadratic ε x)) (v : (diracSpinorCore A).core.Fiber x) :
    diracFiberEquiv A x (worldCliffordLift hA2 ε x a v) =
      cliffordRealLift (finrank_coreFiber A hA2 x) (ε.wedgeIso x) (worldCliffordIso ε x a)
        (diracFiberEquiv A x v) := by
  simp [worldCliffordLift, diracEndIso, LinearEquiv.conjAlgEquiv_apply]
theorem diracSpinorFiber_graded_clifford_module {A : FiniteRankBundleCore ℂ M}
    (hA2 : A.rank = 2) (ε : FiberSymplecticData A) (x : M) {i j : ZMod 2}
    {a : CliffordAlgebra (worldCliffordQuadratic ε x)}
    (ha : a ∈ CliffordAlgebra.evenOdd (worldCliffordQuadratic ε x) i)
    {v : (diracSpinorCore A).core.Fiber x} (hv : v ∈ diracGradingFiber A x j) :
    worldCliffordLift hA2 ε x a v ∈ diracGradingFiber A x (i + j) := by
  change diracFiberEquiv A x (worldCliffordLift hA2 ε x a v) ∈ diracGrading (A.core.Fiber x) _
  rw [diracFiberEquiv_worldCliffordLift]
  exact diracSpinorSpace_graded_clifford_module (finrank_coreFiber A hA2 x) (ε.wedgeIso x)
    ((CliffordAlgebra.equivOfIsometry_mem_evenOdd_iff (worldMetricFiberIsometry ε x)).mpr ha) hv
private theorem isSimpleModule_of_equiv {R₁ R₂ M₁ M₂ : Type*} [Ring R₁] [Ring R₂]
    [AddCommGroup M₁] [AddCommGroup M₂] [Module R₁ M₁] [Module R₂ M₂] (eR : R₁ ≃+* R₂)
    (eM : M₁ ≃+ M₂) (hsm : ∀ r m, eM (r • m) = eR r • eM m) [IsSimpleModule R₂ M₂] :
    IsSimpleModule R₁ M₁ := let : RingHomSurjective eR.toRingHom := ⟨eR.surjective⟩
  (LinearMap.isSimpleModule_iff_of_bijective
    (⟨⟨eM, map_add eM⟩, hsm⟩ : M₁ →ₛₗ[eR.toRingHom] M₂) eM.bijective).mpr inferInstance
theorem diracSpinorFiber_isSimpleModule_real {A : FiniteRankBundleCore ℂ M} (hA2 : A.rank = 2)
    (ε : FiberSymplecticData A) (x : M) :
    let : Module (CliffordAlgebra (worldCliffordQuadratic ε x))
        ((diracSpinorCore A).core.Fiber x) :=
      Module.compHom ((diracSpinorCore A).core.Fiber x) (worldCliffordLift hA2 ε x).toRingHom
    IsSimpleModule (CliffordAlgebra (worldCliffordQuadratic ε x))
      ((diracSpinorCore A).core.Fiber x) := by
  intro _; let : Module (CliffordAlgebra (worldQuadraticForm (ε.wedgeIso x)))
      (DiracSpinorSpace (A.core.Fiber x)) :=
    Module.compHom _ (cliffordRealLift (finrank_coreFiber A hA2 x) (ε.wedgeIso x)).toRingHom
  have := diracSpinorSpace_isSimpleModule_real (finrank_coreFiber A hA2 x) (ε.wedgeIso x)
  exact isSimpleModule_of_equiv (worldCliffordIso ε x).toRingEquiv
    (diracFiberEquiv A x).toAddEquiv (diracFiberEquiv_worldCliffordLift hA2 ε x)
/-- Quadratic form of `spacetimeMetric` on $T_x \mathfrak{M}$. -/
abbrev spacetimeQuadratic [IsManifold (𝓡 4) ∞ M] {A : FiniteRankBundleCore ℂ M}
    (hA : IsSmoothOverReal A) (hA2 : A.rank = 2) (ε : FiberSymplecticData A)
    (Θ : SpacetimeSoldering A) (x : M) : QuadraticForm ℝ (TangentSpace (𝓡 4) x) :=
  (spacetimeMetric hA hA2 ε Θ x).toBilinForm.toQuadraticMap
/-- Tangent-bundle Clifford map
$T_x \mathfrak{M} \to_{\mathbb{R}} \mathrm{End}_\mathbb{C}(\mathfrak{S}_x)$ (`main.tex` 1034). -/
def spacetimeCliffordMap [IsManifold (𝓡 4) ∞ M] {A : FiniteRankBundleCore ℂ M}
    (ε : FiberSymplecticData A) (Θ : SpacetimeSoldering A) (x : M) :
    TangentSpace (𝓡 4) x →ₗ[ℝ] Module.End ℂ ((diracSpinorCore A).core.Fiber x) :=
  (worldCliffordMap ε x).comp (Θ.toEquiv x).toLinearMap
theorem spacetimeCliffordMap_anticomm [IsManifold (𝓡 4) ∞ M]
    {A : FiniteRankBundleCore ℂ M} (hA : IsSmoothOverReal A) (hA2 : A.rank = 2)
    (ε : FiberSymplecticData A) (Θ : SpacetimeSoldering A) (x : M) (u v : TangentSpace (𝓡 4) x) :
    spacetimeCliffordMap ε Θ x u * spacetimeCliffordMap ε Θ x v +
      spacetimeCliffordMap ε Θ x v * spacetimeCliffordMap ε Θ x u =
      (2 * spacetimeMetric hA hA2 ε Θ x u v) •
        (1 : Module.End ℂ ((diracSpinorCore A).core.Fiber x)) :=
  worldCliffordMap_anticomm hA2 ε x (Θ.toEquiv x u) (Θ.toEquiv x v)
private def spacetimeCliffordIso [IsManifold (𝓡 4) ∞ M] {A : FiniteRankBundleCore ℂ M}
    (hA : IsSmoothOverReal A) (hA2 : A.rank = 2) (ε : FiberSymplecticData A)
    (Θ : SpacetimeSoldering A) (x : M) : CliffordAlgebra (spacetimeQuadratic hA hA2 ε Θ x) ≃ₐ[ℝ]
      CliffordAlgebra (worldCliffordQuadratic ε x) :=
  CliffordAlgebra.equivOfIsometry ⟨(Θ.toEquiv x).toLinearEquiv, fun v ↦ by simp⟩
/-- Spacetime Clifford algebra representation $\mathcal{C}\ell(T_x \mathfrak{M}, g_x)
\to_{\mathbb{R}} \mathrm{End}_\mathbb{C}(\mathfrak{S}_x)$ (`main.tex` line 1034). -/
def spacetimeCliffordLift [IsManifold (𝓡 4) ∞ M] {A : FiniteRankBundleCore ℂ M}
    (hA : IsSmoothOverReal A) (hA2 : A.rank = 2) (ε : FiberSymplecticData A)
    (Θ : SpacetimeSoldering A) (x : M) : CliffordAlgebra (spacetimeQuadratic hA hA2 ε Θ x) →ₐ[ℝ]
      Module.End ℂ ((diracSpinorCore A).core.Fiber x) :=
  (worldCliffordLift hA2 ε x).comp (spacetimeCliffordIso hA hA2 ε Θ x).toAlgHom
theorem diracSpinorFiber_spacetime_isSimpleModule_real [IsManifold (𝓡 4) ∞ M]
    {A : FiniteRankBundleCore ℂ M} (hA : IsSmoothOverReal A) (hA2 : A.rank = 2)
    (ε : FiberSymplecticData A) (Θ : SpacetimeSoldering A) (x : M) :
    let : Module (CliffordAlgebra (spacetimeQuadratic hA hA2 ε Θ x))
        ((diracSpinorCore A).core.Fiber x) :=
      Module.compHom _ (spacetimeCliffordLift hA hA2 ε Θ x).toRingHom
    IsSimpleModule (CliffordAlgebra (spacetimeQuadratic hA hA2 ε Θ x))
      ((diracSpinorCore A).core.Fiber x) := by
  intro _; let : Module (CliffordAlgebra (worldCliffordQuadratic ε x))
      ((diracSpinorCore A).core.Fiber x) := Module.compHom _ (worldCliffordLift hA2 ε x).toRingHom
  have := diracSpinorFiber_isSimpleModule_real hA2 ε x
  exact isSimpleModule_of_equiv (spacetimeCliffordIso hA hA2 ε Θ x).toRingEquiv
    (AddEquiv.refl _) fun _ _ ↦ rfl
end SpinorFieldsAndClifford

/-! ### 5. Flat Minkowski spacetime witness -/
section MinkowskiWitness
/-- The trivial rank-$2$ complex spinor bundle over flat Minkowski spacetime. -/
def minkowskiSpinorCore : FiniteRankBundleCore ℂ (EuclideanSpace ℝ (Fin 4)) :=
  FiniteRankBundleCore.trivial ℂ (EuclideanSpace ℝ (Fin 4)) 2
theorem rank_minkowskiSpinorCore : minkowskiSpinorCore.rank = 2 := (rfl)
theorem isSmoothOverReal_minkowskiSpinorCore : IsSmoothOverReal minkowskiSpinorCore := fun i j ↦
  (contMDiffOn_const (c := ContinuousLinearMap.id ℂ (Fin minkowskiSpinorCore.rank → ℂ))).congr
    fun x _ ↦ (FiniteRankBundleCore.coordChange_trivial 2 i j x).symm
/-- Standard constant symplectic form $\varepsilon_0 = \det$ on `minkowskiSpinorCore`. -/
def minkowskiSymplecticData : FiberSymplecticData minkowskiSpinorCore where
  wedgeIso _ := basisSymplecticIso (Pi.basisFun ℂ (Fin 2))
  smooth a u v := (contMDiffOn_const (c := symplecticForm
      (basisSymplecticIso (Pi.basisFun ℂ (Fin 2))) u v)).congr fun x hx ↦ by
    have htr w : (minkowskiSpinorCore.core.localTriv a).symm x w = w :=
      (minkowskiSpinorCore.core.localTriv_symm_apply a hx w).trans
        (by rw [minkowskiSpinorCore.indexAt_eq x]; rfl)
    simp only [htr]; rfl
private def minkowskiSolderingLinear : EuclideanSpace ℝ (Fin 4) ≃ₗ[ℝ] worldSubspace (Fin 2 → ℂ) :=
  (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.equiv (worldBasis (Pi.basisFun ℂ (Fin 2)))
    (Equiv.refl (Fin 4))
private def minkowskiSolderingAmbient :
    EuclideanSpace ℝ (Fin 4) →L[ℝ] Fin (tensorSpinorCore minkowskiSpinorCore).rank → ℂ :=
  ((coordTensorEquiv 2 2).symm.restrictScalars ℝ |>.toLinearMap.comp
    ((worldSubspace (Fin 2 → ℂ)).subtype.comp minkowskiSolderingLinear.toLinearMap))
    |>.toContinuousLinearMap
/-- Standard Penrose--Rindler soldering isomorphism over flat Minkowski spacetime. -/
def minkowskiSoldering : SpacetimeSoldering minkowskiSpinorCore where
  toEquiv x := (minkowskiSolderingLinear.trans
    (worldSubbundleFiberEquiv minkowskiSpinorCore x).symm).toContinuousLinearEquiv
  smooth p₀ := by
    rw [Bundle.contMDiffAt_totalSpace_iff]; refine ⟨contMDiffAt_proj _,
      ((minkowskiSolderingAmbient.contDiff (n := ∞)).contMDiff.contMDiffAt.comp p₀
        (Bundle.contMDiffAt_totalSpace_iff.mp (contMDiffAt_id (x := p₀))).2).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun p ↦ ?_)⟩
    have htr : (trivializationAt (EuclideanSpace ℝ (Fin 4)) (TangentSpace (𝓡 4)) p₀.proj p).2 =
        p.2 := by rw [TangentBundle.trivializationAt_apply]; simp [chartAt_self_eq]; rfl
    dsimp only [Function.comp_apply, id_eq]; rw [htr, core_trivializationAt_apply]
    have hcc : (tensorSpinorCore minkowskiSpinorCore).core.coordChange p.proj p₀.proj p.proj =
        ContinuousLinearMap.id ℂ _ := by
      ext v k; change (((ContinuousLinearMap.id ℂ _).kronecker
        (star (toConv (ContinuousLinearMap.id ℂ (Fin 2 → ℂ)))).ofConv) v) k = v k; simp; rfl
    rw [hcc]; rfl
/-- Flat Minkowski metric $g = \varepsilon_0 \otimes \overline{\varepsilon}_0$ (`(1, 3)`). -/
def minkowskiMetric : ContMDiffNondegenerateMetric (I := 𝓡 4) (M := EuclideanSpace ℝ (Fin 4)) :=
  spacetimeMetric isSmoothOverReal_minkowskiSpinorCore rank_minkowskiSpinorCore
    minkowskiSymplecticData minkowskiSoldering
@[simp] theorem minkowskiMetric_apply (x v w : EuclideanSpace ℝ (Fin 4)) :
    minkowskiMetric x v w = v 0 * w 0 - v 1 * w 1 - v 2 * w 2 - v 3 * w 3 := by
  have he (u : EuclideanSpace ℝ (Fin 4)) :
      worldSubbundleFiberEquiv minkowskiSpinorCore x (minkowskiSoldering.toEquiv x u) =
        ∑ i : Fin 4, u i • worldBasis (Pi.basisFun ℂ (Fin 2)) i := by
    refine ((worldSubbundleFiberEquiv minkowskiSpinorCore x).apply_symm_apply
      (minkowskiSolderingLinear u)).trans ?_
    rw [← (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.sum_repr u, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, minkowskiSolderingLinear, Module.Basis.equiv_apply]
    simp [EuclideanSpace.basisFun_repr, Pi.single_apply]; rfl
  change worldBilinReal (basisSymplecticIso (Pi.basisFun ℂ (Fin 2)))
    (worldSubbundleFiberEquiv minkowskiSpinorCore x (minkowskiSoldering.toEquiv x v))
    (worldSubbundleFiberEquiv minkowskiSpinorCore x (minkowskiSoldering.toEquiv x w)) = _
  rw [he v, he w]; simp only [Fin.sum_univ_four, map_add, LinearMap.add_apply, map_smul,
    LinearMap.smul_apply, smul_eq_mul, worldBasis_apply, worldBilinReal_worldTetrad]
  norm_num; ring
theorem minkowskiMetric_signature (x : EuclideanSpace ℝ (Fin 4)) : minkowskiMetric.signature x =
    (1, 3) := spacetimeMetric_signature isSmoothOverReal_minkowskiSpinorCore
  rank_minkowskiSpinorCore minkowskiSymplecticData minkowskiSoldering x
theorem negMinkowskiMetric_isLorentzian : IsLorentzianMetric 3 (negSpacetimeMetric
    isSmoothOverReal_minkowskiSpinorCore rank_minkowskiSpinorCore
    minkowskiSymplecticData minkowskiSoldering) := negSpacetimeMetric_isLorentzian _ _ _ _
end MinkowskiWitness
end SpinorBundleLocal
end Papers.arxiv_2204_12842
