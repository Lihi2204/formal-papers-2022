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

public import PaperLib.Topology.VectorBundle.Equivariant
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Geometry.Manifold.VectorBundle.Basic
public import Papers.arxiv_2204_12842.CliffordAlgebra
public import Papers.arxiv_2204_12842.CliffordSpinors
public import Papers.arxiv_2204_12842.ConjugateSpace
public import Papers.arxiv_2204_12842.MassShell
public import Papers.arxiv_2204_12842.MomentumSpace
public import Papers.arxiv_2204_12842.SymplecticForm
public import Papers.arxiv_2204_12842.WorldMetric
public import TauCeti.Algebra.Quaternion.ComplexMatrix
public import TauCeti.Geometry.Manifold.Instances.SpecialLinearGroup
public import TauCeti.Geometry.Manifold.PullbackGroupoid
public import TauCeti.Geometry.Manifold.VectorBundle.Subbundle
public import TauCeti.Topology.VectorBundle.Subbundle

import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.Immersion
import TauCeti.Analysis.Matrix.Normed
import TauCeti.Geometry.Manifold.Algebra.LieGroup
import TauCeti.Geometry.Manifold.ContMDiff.RestrictScalars
import TauCeti.Geometry.Manifold.IsManifold.RestrictScalars
import TauCeti.Geometry.Manifold.ModelWithCorners.RestrictScalars.Basic
import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic

/-!
# The Trivial $\mathrm{SL}_2(\mathbb{C})$-Bundle and the Dirac Subbundle $\mathfrak{B}_m$

Formalization of Section 3.1 (lines 773--828) of Roger Plymen, "$2$-Spinors via Linear Algebra"
(`arXiv:2204.12842v1`), constructing the trivial $\mathrm{SL}_2(\mathbb{C})$-bundle
$X_m \times \mathfrak{S} \to X_m$ and the rank-$2$ $\mathrm{SL}_2(\mathbb{C})$-equivariant Dirac
subbundle $\mathfrak{B}_m = \{(p, \Psi) : \phi(p)\Psi = m\Psi\} \to X_m$.

## Main declarations

- `Papers.arxiv_2204_12842.sl2DiracCLM`,
  `Papers.arxiv_2204_12842.sl2DiracTrivialAction`: continuous/smooth representation $\tau$ and
  trivial $\mathrm{SL}_2(\mathbb{C})$-bundle $X_m \times \mathfrak{S}$.
- `Papers.arxiv_2204_12842.diracFiber`,
  `Papers.arxiv_2204_12842.finrank_diracFiber`,
  `Papers.arxiv_2204_12842.diracBundle_hasLocalContMDiffSubbundleFrames`: the rank-$2$ Dirac
  fiber family and its global smooth frame.
- `Papers.arxiv_2204_12842.DiracBundle`,
  `Papers.arxiv_2204_12842.DiracBundle.diracBundleAction`: dedicated smooth complex vector bundle
  carrier $\mathfrak{B}_m \to X_m$ and its $\mathrm{SL}_2(\mathbb{C})$-bundle action.

## Source correspondence

- `main.tex` lines 773--828.
-/

public section

open scoped Manifold ContDiff Matrix MatrixGroups Quaternion
open Bundle TauCeti Topology

namespace Papers.arxiv_2204_12842

open ConjugateSpace

/-! ### 1. Trivial $\mathrm{SL}_2(\mathbb{C})$-bundle $X_m \times \mathfrak{S} \to X_m$ -/

section TrivialBundle

lemma continuous_sl_coe : Continuous
    (fun A : Matrix.SpecialLinearGroup (Fin 2) ℂ ↦ (A : Matrix (Fin 2) (Fin 2) ℂ)) :=
  continuous_induced_dom

/-- Real-linear map extracting quaternionic coordinates from a $2 \times 2$ complex matrix. -/
noncomputable def complexMatrixToQuaternionLM : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℝ] ℍ[ℝ] where
  toFun M := ⟨(M 0 0).re, (M 0 0).im, (M 0 1).re, (M 0 1).im⟩
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp [Complex.real_smul]

lemma complexMatrixToQuaternionLM_toComplexMatrix (q : ℍ[ℝ]) :
    complexMatrixToQuaternionLM (Quaternion.toComplexMatrix q) = q := by
  rw [Quaternion.toComplexMatrix_apply]; ext <;> simp [complexMatrixToQuaternionLM]

section SpinorAlgebra
variable {S : Type*} [AddCommGroup S] [Module ℂ S]

/-- Finite-dimensionality of $S$ from a $2$-element basis. -/
theorem finite_spinor_db (e : Module.Basis (Fin 2) ℂ S) : FiniteDimensional ℂ S :=
  Module.finite_of_finrank_pos (by rw [finrank_eq_two_of_basis e]; decide)

/-- Finite-dimensionality of $\overline{S}$ from a $2$-element basis of $S$. -/
theorem finite_conjSpinor_db (e : Module.Basis (Fin 2) ℂ S) :
    FiniteDimensional ℂ (ConjugateSpace S) :=
  have _ := finite_spinor_db e; finite_iff_finite_conjugateSpace.mpr inferInstance

private lemma finite_diracSpinor_db (e : Module.Basis (Fin 2) ℂ S) :
    FiniteDimensional ℂ (DiracSpinorSpace S) :=
  have _ := finite_spinor_db e; have _ := finite_conjSpinor_db e; inferInstance

/-- Finite-dimensionality of $\mathfrak{S}_+$ from a $2$-element basis of $S$. -/
theorem finite_diracPlus_db [TopologicalSpace (worldSubspace S)]
    [IsTopologicalAddGroup (worldSubspace S)] [ContinuousSMul ℝ (worldSubspace S)]
    [T2Space (worldSubspace S)] (e : Module.Basis (Fin 2) ℂ S) :
    FiniteDimensional ℂ (diracPlusSubspace e) :=
  Module.finite_of_finrank_pos (by rw [finrank_diracPlusSubspace e]; decide)

lemma toLin_sl2_eq (e : Module.Basis (Fin 2) ℂ S)
    (M : Matrix.SpecialLinearGroup (Fin 2) ℂ) (x : S) :
    Matrix.toLin e e M.1 x = sl2EquivSpecialLinearS e M • x := by
  rw [specialLinearS_smul_def]; refine LinearMap.congr_fun (e.ext fun j ↦ ?_) x
  rw [Matrix.toLin_self]; exact (sl2EquivSpecialLinearS_apply_basis e M j).symm

/-- Non-instance distributive $\mathrm{SL}_2(\mathbb{C})$-action on $\mathfrak{S}$. -/
@[expose, instance_reducible]
noncomputable def sl2DiracDistribMulAction (e : Module.Basis (Fin 2) ℂ S) :
    DistribMulAction (Matrix.SpecialLinearGroup (Fin 2) ℂ) (DiracSpinorSpace S) where
  smul M Ψ := sl2DiracRep e M • Ψ
  one_smul Ψ := show sl2DiracRep e 1 • Ψ = Ψ by rw [map_one, one_smul]
  mul_smul M N Ψ := show sl2DiracRep e (M * N) • Ψ =
    sl2DiracRep e M • sl2DiracRep e N • Ψ by rw [map_mul, mul_smul]
  smul_zero _ := show sl2DiracRep e _ • (0 : DiracSpinorSpace S) = 0 from smul_zero _
  smul_add _ _ _ := show sl2DiracRep e _ • (_ + _) = _ from smul_add _ _ _

lemma sl2DiracDistribMulAction_smul_def (e : Module.Basis (Fin 2) ℂ S)
    (M : Matrix.SpecialLinearGroup (Fin 2) ℂ) (Ψ : DiracSpinorSpace S) :
    let _ := sl2DiracDistribMulAction e; M • Ψ = sl2DiracRep e M • Ψ := rfl

theorem sl2DiracDistribMulAction_smulCommClass (e : Module.Basis (Fin 2) ℂ S) :
    let _ := sl2DiracDistribMulAction e
    SMulCommClass (Matrix.SpecialLinearGroup (Fin 2) ℂ) ℂ (DiracSpinorSpace S) :=
  let _ := sl2DiracDistribMulAction e
  ⟨fun M c Ψ ↦ show sl2DiracRep e M • (c • Ψ) = c • (sl2DiracRep e M • Ψ) from
    (sl2DiracRep e M).toLinearEquiv.map_smul c Ψ⟩
end SpinorAlgebra

section DiracRepSmooth
variable {S : Type*} [NormedAddCommGroup S] [NormedSpace ℂ S]

/-- Continuous $\mathbb{C}$-linear representation operator $\tau(M)$ on $\mathfrak{S}$. -/
noncomputable def sl2DiracCLM (e : Module.Basis (Fin 2) ℂ S)
    (M : Matrix.SpecialLinearGroup (Fin 2) ℂ) : DiracSpinorSpace S →L[ℂ] DiracSpinorSpace S :=
  have _ := finite_diracSpinor_db e
  ((sl2DiracRep e M : LinearMap.GeneralLinearGroup ℂ (DiracSpinorSpace S)) :
    DiracSpinorSpace S →ₗ[ℂ] DiracSpinorSpace S).toContinuousLinearMap

@[simp] theorem sl2DiracCLM_apply (e : Module.Basis (Fin 2) ℂ S)
    (M : Matrix.SpecialLinearGroup (Fin 2) ℂ) (Ψ : DiracSpinorSpace S) :
    sl2DiracCLM e M Ψ = sl2DiracRep e M • Ψ := by rfl

/-- Continuous $\mathbb{C}$-linear automorphism $\tau(M)$ on $\mathfrak{S}$. -/
noncomputable def sl2DiracCLE (e : Module.Basis (Fin 2) ℂ S)
    (M : Matrix.SpecialLinearGroup (Fin 2) ℂ) : DiracSpinorSpace S ≃L[ℂ] DiracSpinorSpace S where
  toLinearMap := (sl2DiracCLM e M).toLinearMap; invFun := sl2DiracCLM e M⁻¹
  left_inv _ := by simp [← mul_smul]
  right_inv _ := by simp [← mul_smul]
  continuous_toFun := (sl2DiracCLM e M).continuous
  continuous_invFun := (sl2DiracCLM e M⁻¹).continuous

@[simp] theorem sl2DiracCLE_apply (e : Module.Basis (Fin 2) ℂ S)
    (M : Matrix.SpecialLinearGroup (Fin 2) ℂ) (Ψ : DiracSpinorSpace S) :
    sl2DiracCLE e M Ψ = sl2DiracRep e M • Ψ := by rfl
end DiracRepSmooth

section SL2MatrixSmoothness
open scoped Matrix.Norms.Operator
attribute [local instance] Matrix.linftyOpTopologicalSpace

lemma sl2IsManifoldReal : IsManifold 𝓘(ℝ, Matrix.SpecialLinearGroup.Model (Fin 2) ℂ) ω
    (Matrix.SpecialLinearGroup (Fin 2) ℂ) :=
  (Matrix.SpecialLinearGroup.instIsManifold (n := Fin 2) (𝕜 := ℂ)).restrictScalars ℝ

theorem isSmoothEmbedding_sl_subtypeVal_real :
    Manifold.IsSmoothEmbedding 𝓘(ℝ, Matrix.SpecialLinearGroup.Model (Fin 2) ℂ)
      𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) ω
      (fun A : Matrix.SpecialLinearGroup (Fin 2) ℂ ↦ (A : Matrix (Fin 2) (Fin 2) ℂ)) := by
  have hC := Matrix.SpecialLinearGroup.isSmoothEmbedding_subtypeVal (n := (Fin 2)) (𝕜 := ℂ)
  let F := hC.isImmersion.complement
  have hF := hC.isImmersion.isImmersionOfComplement_complement
  let _ : NormedSpace ℝ F := NormedSpace.restrictScalars ℝ ℂ F
  refine ⟨Manifold.IsImmersionOfComplement.isImmersion (F := F)
    (I := 𝓘(ℝ, Matrix.SpecialLinearGroup.Model (Fin 2) ℂ))
    (J := 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ)) (n := ω)
    (f := fun A : Matrix.SpecialLinearGroup (Fin 2) ℂ ↦ (A : Matrix (Fin 2) (Fin 2) ℂ))
    fun A ↦
      let eC := (hF A).equiv
      let eR : (Matrix.SpecialLinearGroup.Model (Fin 2) ℂ × F) ≃L[ℝ]
          Matrix (Fin 2) (Fin 2) ℂ :=
        { toLinearEquiv := eC.toLinearEquiv.restrictScalars ℝ
          continuous_toFun := eC.continuous
          continuous_invFun := eC.symm.continuous }
      Manifold.IsImmersionAtOfComplement.mk_of_charts
        eR (hF A).domChart (hF A).codChart
        (hF A).mem_domChart_source (hF A).mem_codChart_source
        (IsManifold.maximalAtlas_subset_restrictScalars ℝ (hF A).domChart_mem_maximalAtlas)
        (IsManifold.maximalAtlas_subset_restrictScalars ℝ (hF A).codChart_mem_maximalAtlas)
        (hF A).source_subset_preimage_source fun x hy ↦ by
          have h := (hF A).writtenInCharts hy
          simp only [OpenPartialHomeomorph.extend] at h
          exact h,
    hC.isEmbedding⟩

theorem contMDiff_sl_subtypeVal_real {k : ℕ∞ω} :
    ContMDiff 𝓘(ℝ, Matrix.SpecialLinearGroup.Model (Fin 2) ℂ) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) k
      (fun A : Matrix.SpecialLinearGroup (Fin 2) ℂ ↦ (A : Matrix (Fin 2) (Fin 2) ℂ)) :=
  isSmoothEmbedding_sl_subtypeVal_real.contMDiff.of_le le_top

lemma sl2LieGroupReal {n : ℕ∞ω} : LieGroup
    𝓘(ℝ, Matrix.SpecialLinearGroup.Model (Fin 2) ℂ) n (Matrix.SpecialLinearGroup (Fin 2) ℂ) := by
  have _ := sl2IsManifoldReal
  have _ : ContMDiffMul 𝓘(ℝ, Matrix.SpecialLinearGroup.Model (Fin 2) ℂ) ω
      (Matrix.SpecialLinearGroup (Fin 2) ℂ) := ⟨by
    simpa only [ModelWithCorners.restrictScalars_prod, modelWithCornersSelf_restrictScalars] using
      (contMDiff_mul (I := 𝓘(ℂ, Matrix.SpecialLinearGroup.Model (Fin 2) ℂ))
        (G := Matrix.SpecialLinearGroup (Fin 2) ℂ) ω).restrictScalars ℝ⟩
  exact (⟨by
    simpa only [modelWithCornersSelf_restrictScalars] using
      (contMDiff_inv (I := 𝓘(ℂ, Matrix.SpecialLinearGroup.Model (Fin 2) ℂ))
        (G := Matrix.SpecialLinearGroup (Fin 2) ℂ) ω).restrictScalars ℝ⟩ :
    LieGroup 𝓘(ℝ, Matrix.SpecialLinearGroup.Model (Fin 2) ℂ) ω _).of_le le_top

theorem contMDiff_sl_of_quat {EM HM M : Type*} [NormedAddCommGroup EM]
    [NormedSpace ℝ EM] [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM} [TopologicalSpace M]
    [ChartedSpace HM M] {n : ℕ∞ω} {f : M → Matrix.SpecialLinearGroup (Fin 2) ℂ} {g : M → ℍ[ℝ]}
    (hg : ContMDiff IM 𝓘(ℝ, ℍ[ℝ]) n g)
    (hfg : ∀ x, (f x : Matrix (Fin 2) (Fin 2) ℂ) = Quaternion.toComplexMatrix (g x)) :
    ContMDiff IM 𝓘(ℝ, Matrix.SpecialLinearGroup.Model (Fin 2) ℂ) n f := by
  rw [(isSmoothEmbedding_sl_subtypeVal_real.of_le le_top).contMDiff_iff_comp]
  exact ((Quaternion.toComplexMatrix.toLinearMap.toContinuousLinearMap.contDiff.contMDiff.of_le
    le_top).comp hg).congr hfg

theorem contMDiff_quat_of_sl {EM HM M : Type*} [NormedAddCommGroup EM]
    [NormedSpace ℝ EM] [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM} [TopologicalSpace M]
    [ChartedSpace HM M] {n : ℕ∞ω} {f : M → Matrix.SpecialLinearGroup (Fin 2) ℂ}
    (hf : ContMDiff IM 𝓘(ℝ, Matrix.SpecialLinearGroup.Model (Fin 2) ℂ) n f) : ContMDiff IM
    𝓘(ℝ, ℍ[ℝ]) n (fun x ↦ complexMatrixToQuaternionLM (f x : Matrix (Fin 2) (Fin 2) ℂ)) :=
  (complexMatrixToQuaternionLM.toContinuousLinearMap.contDiff.contMDiff.of_le le_top).comp
    (contMDiff_sl_subtypeVal_real.comp hf)

section SpinorMaps
variable {S : Type*} [NormedAddCommGroup S] [NormedSpace ℂ S]

/-- $\mathbb{R}$-linear embedding of $2 \times 2$ complex matrices into $\mathrm{End}_\mathbb{C}(S)$
with respect to basis $e$. -/
noncomputable def sl2SpinorMatrixMap (e : Module.Basis (Fin 2) ℂ S) :
    Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℝ] (S →L[ℂ] S) :=
  have _ := finite_spinor_db e
  (LinearMap.toContinuousLinearMap.toLinearMap.comp (Matrix.toLin e e).toLinearMap).restrictScalars
    ℝ

lemma sl2SpinorMatrixMap_apply (e : Module.Basis (Fin 2) ℂ S)
    (M : Matrix.SpecialLinearGroup (Fin 2) ℂ) (a : S) :
    sl2SpinorMatrixMap e (M : Matrix (Fin 2) (Fin 2) ℂ) a = sl2EquivSpecialLinearS e M • a := by
  have _ := finite_spinor_db e
  change (Matrix.toLin e e (M : Matrix (Fin 2) (Fin 2) ℂ)) a = _
  exact toLin_sl2_eq e M a

/-- $\mathbb{R}$-linear embedding of $2 \times 2$ complex matrices into
$\mathrm{End}_\mathbb{C}(\overline{S})$ via entrywise complex conjugation. -/
noncomputable def sl2ConjMatrixMap (e : Module.Basis (Fin 2) ℂ S) :
    Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℝ] (ConjugateSpace S →L[ℂ] ConjugateSpace S) where
  toFun M := have _ := finite_conjSpinor_db e
    (conjLinearMap (Matrix.toLin e e M)).toContinuousLinearMap
  map_add' _ _ := ContinuousLinearMap.ext fun _ ↦ by have _ := finite_conjSpinor_db e; simp
  map_smul' r M := ContinuousLinearMap.ext fun _ ↦ by
    have _ := finite_conjSpinor_db e
    have hsm : (r : ℝ) • M = (r : ℂ) • M := by
      rw [← algebraMap_smul ℂ r M, Complex.coe_algebraMap]
    simp only [RingHom.id_apply, smul_apply, LinearMap.coe_toContinuousLinearMap', hsm, map_smul,
      conjLinearMap_smul, Complex.conj_ofReal]
    rw [← algebraMap_smul ℂ r, Complex.coe_algebraMap]

lemma sl2ConjMatrixMap_apply (e : Module.Basis (Fin 2) ℂ S)
    (M : Matrix.SpecialLinearGroup (Fin 2) ℂ) (w : ConjugateSpace S) :
    sl2ConjMatrixMap e (M : Matrix (Fin 2) (Fin 2) ℂ) w =
      conjSL S (sl2EquivSpecialLinearS e M) • w := by
  have _ := finite_conjSpinor_db e
  dsimp only [sl2ConjMatrixMap, LinearMap.coe_mk, AddHom.coe_mk,
    LinearMap.coe_toContinuousLinearMap']
  rw [← toConj_ofConj w, conjLinearMap_apply, ofConj_toConj, toLin_sl2_eq e M w.ofConj,
    conjSL_smul_toConj]

theorem contMDiff_sl2DiracCLM (e : Module.Basis (Fin 2) ℂ S) {n : ℕ∞ω} :
    ContMDiff 𝓘(ℝ, Matrix.SpecialLinearGroup.Model (Fin 2) ℂ)
      𝓘(ℝ, DiracSpinorSpace S →L[ℂ] DiracSpinorSpace S) n (sl2DiracCLM e) := by
  have _ := finite_spinor_db e
  let dMap : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℝ] (DiracSpinorSpace S →L[ℂ] DiracSpinorSpace S) :=
    { toFun := fun M ↦ (sl2SpinorMatrixMap e M).prodMap (sl2ConjMatrixMap e M)
      map_add' := fun _ _ ↦ ContinuousLinearMap.ext fun ⟨_, _⟩ ↦ by simp
      map_smul' := fun _ _ ↦ ContinuousLinearMap.ext fun ⟨_, _⟩ ↦ by simp }
  rw [show sl2DiracCLM e = fun M : Matrix.SpecialLinearGroup (Fin 2) ℂ ↦
      dMap (M : Matrix (Fin 2) (Fin 2) ℂ) from funext fun M ↦ ContinuousLinearMap.ext
    fun ⟨a, b⟩ ↦ by
      change sl2DiracRep e M • (a, b) = (sl2SpinorMatrixMap e (M : Matrix (Fin 2) (Fin 2) ℂ) a,
        sl2ConjMatrixMap e (M : Matrix (Fin 2) (Fin 2) ℂ) b)
      rw [sl2SpinorMatrixMap_apply e M a, sl2ConjMatrixMap_apply e M b, sl2DiracRep_apply,
        diracSpinorRep_smul]]
  exact (dMap.toContinuousLinearMap.contDiff.contMDiff.comp contMDiff_sl_subtypeVal_real).of_le
    le_top

theorem continuous_sl2DiracCLM (e : Module.Basis (Fin 2) ℂ S) : Continuous (sl2DiracCLM e) :=
  (contMDiff_sl2DiracCLM e (n := 0)).continuous
end SpinorMaps
end SL2MatrixSmoothness

section TrivialBundleAction
variable {S : Type*} [NormedAddCommGroup S] [NormedSpace ℂ S]
  [TopologicalSpace (worldSubspace S)] [IsTopologicalAddGroup (worldSubspace S)]
  [ContinuousSMul ℝ (worldSubspace S)] [T2Space (worldSubspace S)]

/-- Trivial $\mathrm{SL}_2(\mathbb{C})$-equivariant complex vector bundle
$X_m \times \mathfrak{S} \to X_m$. -/
noncomputable def sl2DiracTrivialAction (m : ℝ) (e : Module.Basis (Fin 2) ℂ S) :
    EquivariantBundleAction (Matrix.SpecialLinearGroup (Fin 2) ℂ) ℂ (DiracSpinorSpace S)
      (Bundle.Trivial (MassShell S m e) (DiracSpinorSpace S)) where
  fiberEquiv M _ := sl2DiracCLE e M
  mk_fiberEquiv_one p _ := TotalSpace.ext (one_smul _ p) <| heq_of_eq <| by simp
  mk_fiberEquiv_mul M N p _ := TotalSpace.ext (mul_smul M N p) <| heq_of_eq <| by simp [mul_smul]
  continuous_totalSpace M := continuous_iff_continuousAt.mpr fun _ ↦
    (FiberBundle.continuousAt_totalSpace (DiracSpinorSpace S) _).mpr
      ⟨((continuous_const_smul M).comp (FiberBundle.continuous_proj _ _)).continuousAt,
       ((sl2DiracCLM e M).continuous.comp (continuous_iff_continuousAt.mpr fun _ ↦
        ((FiberBundle.continuousAt_totalSpace (DiracSpinorSpace S) _).mp
          continuousAt_id).2)).continuousAt⟩

@[simp] theorem sl2DiracTrivialAction_fiberEquiv_apply {m : ℝ} (e : Module.Basis (Fin 2) ℂ S)
    (M : Matrix.SpecialLinearGroup (Fin 2) ℂ) (p : MassShell S m e)
    (Ψ : Bundle.Trivial (MassShell S m e) (DiracSpinorSpace S) p) :
    (sl2DiracTrivialAction m e).fiberEquiv M p Ψ = sl2DiracRep e M • Ψ := by rfl

theorem proj_sl2DiracTrivialAction_totalSpaceHomeomorph {m : ℝ} (e : Module.Basis (Fin 2) ℂ S)
    (M : Matrix.SpecialLinearGroup (Fin 2) ℂ) (x : TotalSpace (DiracSpinorSpace S)
      (Bundle.Trivial (MassShell S m e) (DiracSpinorSpace S))) :
    ((sl2DiracTrivialAction m e).totalSpaceHomeomorph M x).proj = M • x.proj :=
  (sl2DiracTrivialAction m e).proj_totalSpaceHomeomorph M x

theorem contMDiff_sl2DiracTrivialAction_totalSpaceHomeomorph {m : ℝ} [Fact (0 < m)]
    (e : Module.Basis (Fin 2) ℂ S) {n : ℕ∞ω} (M : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    ContMDiff ((𝓡 3).prod 𝓘(ℝ, DiracSpinorSpace S)) ((𝓡 3).prod 𝓘(ℝ, DiracSpinorSpace S)) n
      ((sl2DiracTrivialAction m e).totalSpaceHomeomorph M) := fun x₀ ↦
  Bundle.contMDiffAt_totalSpace_iff.mpr
    ⟨(((contMDiff_smul (I := 𝓘(ℝ, Matrix.SpecialLinearGroup.Model (Fin 2) ℂ))
      (I' := 𝓡 3)).of_le le_top).comp (contMDiff_const.prodMk (Bundle.contMDiff_proj _))) x₀,
     (((sl2DiracCLM e M).restrictScalars ℝ).contDiff.contMDiff.of_le le_top).contMDiffAt.comp
      x₀ (Bundle.contMDiffAt_totalSpace_iff.mp contMDiffAt_id).2⟩
end TrivialBundleAction
end TrivialBundle

/-! ### 2. The Dirac subbundle $\mathfrak{B}_m \to X_m$ -/

section DiracSubbundle
section FiberDef
variable {S : Type*} [AddCommGroup S] [Module ℂ S]
  [TopologicalSpace (worldSubspace S)] [IsTopologicalAddGroup (worldSubspace S)]
  [ContinuousSMul ℝ (worldSubspace S)] [T2Space (worldSubspace S)]

lemma boost_smul_basepoint_eq {m : ℝ} (hm : 0 < m) (e : Module.Basis (Fin 2) ℂ S)
    (p : MassShell S m e) : MassShell.boostSection hm e p •
      (⟨massShellBasepoint m e, massShellBasepoint_mem_massShellSet m e⟩ : MassShell S m e) = p :=
  MassShell.ext (MassShell.boostSection_smul_basepoint hm e p)

/-- The Dirac fiber $\mathfrak{B}_{m,p} = \{\Psi \in \mathfrak{S} : \phi(p)\Psi = m\Psi\}$. -/
noncomputable def diracFiber {m : ℝ} (e : Module.Basis (Fin 2) ℂ S) (p : MassShell S m e) :
    Submodule ℂ (DiracSpinorSpace S) :=
  LinearMap.ker (momentumCliffordMap (finrank_eq_two_of_basis e) (basisSymplecticIso e) p.val -
    (m : ℂ) • (1 : Module.End ℂ (DiracSpinorSpace S)))

@[simp] theorem mem_diracFiber_iff {m : ℝ} (e : Module.Basis (Fin 2) ℂ S) (p : MassShell S m e)
    {Ψ : DiracSpinorSpace S} : Ψ ∈ diracFiber e p ↔
      momentumCliffordMap (finrank_eq_two_of_basis e) (basisSymplecticIso e) p.val Ψ =
        (m : ℂ) • Ψ := by
  simp [diracFiber, sub_eq_zero]

/-- At $p_0 = (m, 0, 0, 0)$, the fiber of $\mathfrak{B}_m$ equals $\mathfrak{S}_+$. -/
theorem diracFiber_basepoint_eq {m : ℝ} (hm : m ≠ 0) (e : Module.Basis (Fin 2) ℂ S) :
    diracFiber e ⟨massShellBasepoint m e, massShellBasepoint_mem_massShellSet m e⟩ =
      diracPlusSubspace e := by
  have hγ : momentumCliffordMap (finrank_eq_two_of_basis e) (basisSymplecticIso e)
      (momentumBasis e 0) = gammaMatrix e 0 := by
    rw [gammaMatrix_eq_cliffordMapComplex, momentumCliffordMap_apply]; simp [momentumBasis_apply]
  ext Ψ; rw [mem_diracFiber_iff, mem_diracPlusSubspace_iff]; dsimp only
  rw [massShellBasepoint_def, LinearMap.map_smul, LinearMap.smul_apply, ← algebraMap_smul ℂ m,
    Complex.coe_algebraMap, hγ]; exact smul_right_inj (Complex.ofReal_ne_zero.mpr hm)

/-- Transport law $\phi(Ap)(\tau(A)\Psi) = m\tau(A)\Psi$ along $\mathrm{SL}_2(\mathbb{C})$-orbits.
-/
theorem diracFiber_isEquivariantFiberFamily {m : ℝ} (e : Module.Basis (Fin 2) ℂ S) :
    let _ := sl2DiracDistribMulAction e
    IsEquivariantFiberFamily (Matrix.SpecialLinearGroup (Fin 2) ℂ) (diracFiber (m := m) e) := by
  dsimp only; let _ := sl2DiracDistribMulAction e; intro M p Ψ hΨ
  rw [mem_diracFiber_iff] at hΨ ⊢
  rw [sl2DiracDistribMulAction_smul_def, MassShell.coe_smul, momentumCliffordMap_sl2MomentumRep,
    mul_apply_eq_comp, mul_apply_eq_comp]
  change sl2DiracRep e M • momentumCliffordMap (finrank_eq_two_of_basis e) (basisSymplecticIso e)
    p.val (sl2DiracRep e M⁻¹ • (sl2DiracRep e M • Ψ)) = _
  rw [← mul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul, hΨ]
  exact (sl2DiracRep e M).toLinearEquiv.map_smul (m : ℂ) Ψ

/-- Every fiber of $\mathfrak{B}_m$ has complex dimension $2$. -/
theorem finrank_diracFiber {m : ℝ} (hm : 0 < m) (e : Module.Basis (Fin 2) ℂ S)
    (p : MassShell S m e) : Module.finrank ℂ (diracFiber e p) = 2 := by
  let _ := sl2DiracDistribMulAction e; have _ := sl2DiracDistribMulAction_smulCommClass e
  rw [← boost_smul_basepoint_eq hm e p,
    (diracFiber_isEquivariantFiberFamily e).finrank_fiber_eq_of_orbit,
    diracFiber_basepoint_eq hm.ne' e, finrank_diracPlusSubspace e]
end FiberDef

section SubbundleFrames
variable {S : Type*} [NormedAddCommGroup S] [NormedSpace ℂ S]
  [TopologicalSpace (worldSubspace S)] [IsTopologicalAddGroup (worldSubspace S)]
  [ContinuousSMul ℝ (worldSubspace S)] [T2Space (worldSubspace S)]
  {m : ℝ} [Fact (0 < m)]

/-- Global smooth frame spanning $\mathfrak{B}_{m, p}$ at every $p \in X_m$. -/
noncomputable def diracBundleFrame (hm : 0 < m) (e : Module.Basis (Fin 2) ℂ S)
    (i : Fin 2) (p : MassShell S m e) :
    Bundle.Trivial (MassShell S m e) (DiracSpinorSpace S) p :=
  sl2DiracRep e (MassShell.boostSection hm e p) • (diracPlusBasis e i : DiracSpinorSpace S)

omit [Fact (0 < m)] in
@[simp] theorem diracBundleFrame_apply (hm : 0 < m) (e : Module.Basis (Fin 2) ℂ S)
    (i : Fin 2) (p : MassShell S m e) :
    diracBundleFrame hm e i p =
      sl2DiracRep e (MassShell.boostSection hm e p) • (diracPlusBasis e i : DiracSpinorSpace S)
        := by
  rfl

omit [Fact (0 < m)] in
theorem diracBundleFrame_mem (hm : 0 < m) (e : Module.Basis (Fin 2) ℂ S)
    (i : Fin 2) (p : MassShell S m e) : diracBundleFrame hm e i p ∈ diracFiber e p := by
  let _ := sl2DiracDistribMulAction e
  have hmem := diracFiber_isEquivariantFiberFamily e (MassShell.boostSection hm e p) _
    (by rw [diracFiber_basepoint_eq hm.ne' e]; exact (diracPlusBasis e i).2)
  rwa [sl2DiracDistribMulAction_smul_def, boost_smul_basepoint_eq hm e p] at hmem

theorem contMDiff_diracBundleFrame (e : Module.Basis (Fin 2) ℂ S) (i : Fin 2) :
    ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, DiracSpinorSpace S)) ∞
      (fun p : MassShell S m e ↦
        TotalSpace.mk' (DiracSpinorSpace S) p (diracBundleFrame (Fact.out : 0 < m) e i p)) :=
  fun p ↦ (Bundle.contMDiffAt_section_iff _).mpr
    ((((((ContinuousLinearMap.restrictScalarsIsometry ℂ (DiracSpinorSpace S)
      (DiracSpinorSpace S) ℝ ℝ).toContinuousLinearMap.contDiff.contMDiff.comp
      (contMDiff_sl2DiracCLM e)).comp (MassShell.contMDiff_boostSection e)).clm_apply
      contMDiff_const)).contMDiffAt (x := p))

theorem diracBundleFrame_isSubbundleFrameOn (e : Module.Basis (Fin 2) ℂ S) :
    IsSubbundleFrameOn (DiracSpinorSpace S) (diracFiber (m := m) e)
      (diracBundleFrame (Fact.out : 0 < m) e) Set.univ where
  continuousOn i := (contMDiff_diracBundleFrame e i).continuous.continuousOn
  linearIndependent {p} _ := ((diracPlusBasis e).linearIndependent.map'
    (diracPlusSubspace e).subtype (Submodule.ker_subtype _)).map'
    ((sl2DiracRep e (MassShell.boostSection Fact.out e p)).toLinearEquiv.toLinearMap)
    (LinearEquiv.ker _)
  span_eq {p} _ := by
    let _ := sl2DiracDistribMulAction e; have _ := sl2DiracDistribMulAction_smulCommClass e
    have himg : (diracPlusSubspace e).map (DistribSMul.toLinearMap ℂ (DiracSpinorSpace S)
        (MassShell.boostSection Fact.out e p)) = diracFiber e p := by
      rw [← diracFiber_basepoint_eq (Fact.out : 0 < m).ne' e,
        (diracFiber_isEquivariantFiberFamily e).map_toLinearMap_eq, boost_smul_basepoint_eq]
    have hspan0 : Submodule.span ℂ (Set.range fun i : Fin 2 ↦
        (diracPlusBasis e i : DiracSpinorSpace S)) = diracPlusSubspace e := by
      rw [show (fun i : Fin 2 ↦ (diracPlusBasis e i : DiracSpinorSpace S)) =
        (diracPlusSubspace e).subtype ∘ diracPlusBasis e from rfl, Set.range_comp,
        ← Submodule.map_span, (diracPlusBasis e).span_eq, Submodule.map_top,
        Submodule.range_subtype]
    rw [← himg, ← hspan0, Submodule.map_span, ← Set.range_comp]
    rfl

/-- The Dirac subbundle family has global $C^\infty$ local frames of rank $2$ over $X_m$. -/
theorem diracBundle_hasLocalContMDiffSubbundleFrames (e : Module.Basis (Fin 2) ℂ S) :
    HasLocalContMDiffSubbundleFrames (𝓡 3) ∞ (DiracSpinorSpace S) (Fin 2)
      (diracFiber (m := m) e) :=
  hasLocalContMDiffSubbundleFrames_iff.mpr fun _ ↦
    ⟨Set.univ, isOpen_univ, Set.mem_univ _, diracBundleFrame Fact.out e,
      diracBundleFrame_isSubbundleFrameOn e, fun i ↦ (contMDiff_diracBundleFrame e i).contMDiffOn⟩
end SubbundleFrames
end DiracSubbundle

/-! ### Dedicated `DiracBundle` carrier and $\mathrm{SL}_2(\mathbb{C})$ action -/

section DiracBundleCarrier
/-- Dedicated carrier for the Dirac bundle $\mathfrak{B}_m \to X_m$, whose fiber over
$p \in X_m$ consists of $4$-spinors $\Psi \in \mathfrak{S}$ satisfying $\phi(p)\Psi = m\Psi$. -/
@[ext] structure DiracBundle (S : Type*) [AddCommGroup S] [Module ℂ S]
    [TopologicalSpace (worldSubspace S)] [IsTopologicalAddGroup (worldSubspace S)]
    [ContinuousSMul ℝ (worldSubspace S)] [T2Space (worldSubspace S)]
    (m : ℝ) (e : Module.Basis (Fin 2) ℂ S) (p : MassShell S m e) where
  /-- The underlying $4$-spinor in $\mathfrak{S}$. -/
  val : DiracSpinorSpace S
  /-- Membership in the Dirac eigenspace $\ker(\phi(p) - m I)$. -/
  mem : val ∈ diracFiber e p

namespace DiracBundle
/-- Canonical inclusion $\mathfrak{B}_m \hookrightarrow X_m \times \mathfrak{S}$. -/
def inclusion (S : Type*) [AddCommGroup S] [Module ℂ S]
    [TopologicalSpace (worldSubspace S)] [IsTopologicalAddGroup (worldSubspace S)]
    [ContinuousSMul ℝ (worldSubspace S)] [T2Space (worldSubspace S)]
    (m : ℝ) (e : Module.Basis (Fin 2) ℂ S) (x : TotalSpace (Fin 2 → ℂ) (DiracBundle S m e)) :
    TotalSpace (DiracSpinorSpace S) (Bundle.Trivial (MassShell S m e) (DiracSpinorSpace S)) :=
  ⟨x.proj, x.2.val⟩

section Algebraic
variable {S : Type*} [AddCommGroup S] [Module ℂ S]
  [TopologicalSpace (worldSubspace S)] [IsTopologicalAddGroup (worldSubspace S)]
  [ContinuousSMul ℝ (worldSubspace S)] [T2Space (worldSubspace S)]
  {m : ℝ} {e : Module.Basis (Fin 2) ℂ S} {p : MassShell S m e}
theorem val_injective : Function.Injective (val : DiracBundle S m e p → DiracSpinorSpace S) :=
  fun _ _ h ↦ DiracBundle.ext h
instance instZero : Zero (DiracBundle S m e p) := ⟨⟨0, Submodule.zero_mem _⟩⟩
instance instAdd : Add (DiracBundle S m e p) :=
  ⟨fun x y ↦ ⟨x.val + y.val, Submodule.add_mem _ x.mem y.mem⟩⟩
instance instNeg : Neg (DiracBundle S m e p) := ⟨fun x ↦ ⟨-x.val, Submodule.neg_mem _ x.mem⟩⟩
instance instSub : Sub (DiracBundle S m e p) :=
  ⟨fun x y ↦ ⟨x.val - y.val, Submodule.sub_mem _ x.mem y.mem⟩⟩
instance instNSMul : SMul ℕ (DiracBundle S m e p) :=
  ⟨fun n x ↦ ⟨n • x.val, Nat.cast_smul_eq_nsmul ℂ n x.val ▸ Submodule.smul_mem _ _ x.mem⟩⟩
instance instZSMul : SMul ℤ (DiracBundle S m e p) :=
  ⟨fun k x ↦ ⟨k • x.val, Int.cast_smul_eq_zsmul ℂ k x.val ▸ Submodule.smul_mem _ _ x.mem⟩⟩
instance instSMulComplex : SMul ℂ (DiracBundle S m e p) :=
  ⟨fun c x ↦ ⟨c • x.val, Submodule.smul_mem _ c x.mem⟩⟩
instance instSMulReal : SMul ℝ (DiracBundle S m e p) :=
  ⟨fun r x ↦ ⟨(r : ℂ) • x.val, Submodule.smul_mem _ (r : ℂ) x.mem⟩⟩
@[simp] theorem val_zero : (0 : DiracBundle S m e p).val = 0 := by rfl
@[simp] theorem val_add (x y : DiracBundle S m e p) : (x + y).val = x.val + y.val := by rfl
@[simp] theorem val_neg (x : DiracBundle S m e p) : (-x).val = -x.val := by rfl
@[simp] theorem val_sub (x y : DiracBundle S m e p) : (x - y).val = x.val - y.val := by rfl
@[simp] theorem val_smul (c : ℂ) (x : DiracBundle S m e p) : (c • x).val = c • x.val := by rfl
@[simp] theorem val_real_smul (r : ℝ) (x : DiracBundle S m e p) : (r • x).val = r • x.val := by
  change (r : ℂ) • x.val = r • x.val; rw [← algebraMap_smul ℂ r x.val, Complex.coe_algebraMap]
instance instAddCommGroup : AddCommGroup (DiracBundle S m e p) :=
  val_injective.addCommGroup _ val_zero val_add val_neg val_sub (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
instance instModuleComplex : Module ℂ (DiracBundle S m e p) :=
  val_injective.module ℂ ⟨⟨val, val_zero⟩, val_add⟩ val_smul
instance instModuleReal : Module ℝ (DiracBundle S m e p) :=
  val_injective.module ℝ ⟨⟨val, val_zero⟩, val_add⟩ val_real_smul
instance instIsScalarTowerRealComplex : IsScalarTower ℝ ℂ (DiracBundle S m e p) where
  smul_assoc _ _ _ := val_injective (by rw [val_smul, val_real_smul, val_smul, smul_assoc])
@[simp] theorem inclusion_proj (x : TotalSpace (Fin 2 → ℂ) (DiracBundle S m e)) :
    (inclusion S m e x).proj = x.proj := by rfl
@[simp] theorem inclusion_snd (x : TotalSpace (Fin 2 → ℂ) (DiracBundle S m e)) :
    (inclusion S m e x).2 = x.2.val := by rfl
@[simp] theorem inclusion_mk (p : MassShell S m e) (v : DiracBundle S m e p) :
    inclusion S m e ⟨p, v⟩ = ⟨p, v.val⟩ := by rfl
theorem inclusion_injective : Function.Injective (inclusion S m e) := by
  rintro ⟨p, v⟩ ⟨q, w⟩ h; obtain rfl : p = q := congrArg TotalSpace.proj h
  exact congrArg (TotalSpace.mk p) (val_injective (eq_of_heq (TotalSpace.mk.inj h).2))
end Algebraic

section TopologicalAndSmooth
variable {S : Type*} [NormedAddCommGroup S] [NormedSpace ℂ S]
  [TopologicalSpace (worldSubspace S)] [IsTopologicalAddGroup (worldSubspace S)]
  [ContinuousSMul ℝ (worldSubspace S)] [T2Space (worldSubspace S)]
  {m : ℝ} {e : Module.Basis (Fin 2) ℂ S}

noncomputable instance instTopologicalSpaceFiber {p : MassShell S m e} :
    TopologicalSpace (DiracBundle S m e p) := TopologicalSpace.induced val inferInstance
theorem isEmbedding_val {p : MassShell S m e} :
    IsEmbedding (val : DiracBundle S m e p → DiracSpinorSpace S) := ⟨⟨rfl⟩, val_injective⟩
noncomputable instance instTopologicalSpaceTotalSpace :
    TopologicalSpace (TotalSpace (Fin 2 → ℂ) (DiracBundle S m e)) :=
  TopologicalSpace.induced (inclusion S m e) inferInstance
theorem isEmbedding_inclusion : IsEmbedding (inclusion S m e) := ⟨⟨rfl⟩, inclusion_injective⟩

private noncomputable def diracCoordCLM (e : Module.Basis (Fin 2) ℂ S) :
    DiracSpinorSpace S →L[ℂ] (Fin 2 → ℂ) := have _ := finite_diracSpinor_db e
  (e.equivFun.toLinearMap.comp (LinearMap.fst ℂ S (ConjugateSpace S))).toContinuousLinearMap
private noncomputable def diracPlusSymmCLM (e : Module.Basis (Fin 2) ℂ S) :
    (Fin 2 → ℂ) →L[ℂ] DiracSpinorSpace S :=
  have _ := finite_spinor_db e; have _ := finite_diracPlus_db e
  (diracPlusSubspace e).subtypeL.comp ((diracPlusEquivSpinorCLE e).symm.toContinuousLinearMap.comp
    e.equivFun.symm.toLinearMap.toContinuousLinearMap)

/-- Global trivialization of `DiracBundle S m e` over $X_m$ induced by $L(p)$. -/
noncomputable def globalTriv (hm : 0 < m) (e : Module.Basis (Fin 2) ℂ S) :
    Trivialization (Fin 2 → ℂ) (π (Fin 2 → ℂ) (DiracBundle S m e)) where
  toFun x := (x.proj, diracCoordCLM e
    (sl2DiracRep e (MassShell.boostSection hm e x.proj)⁻¹ • x.2.val))
  invFun y := ⟨y.1, ⟨sl2DiracRep e (MassShell.boostSection hm e y.1) • diracPlusSymmCLM e y.2, by
    let _ := sl2DiracDistribMulAction e
    have hmem := diracFiber_isEquivariantFiberFamily e (MassShell.boostSection hm e y.1) _
      (by rw [diracFiber_basepoint_eq hm.ne' e]
          exact ((diracPlusEquivSpinorCLE e).symm (e.equivFun.symm y.2)).2)
    rwa [sl2DiracDistribMulAction_smul_def, boost_smul_basepoint_eq hm e y.1] at hmem⟩⟩
  source := Set.univ; target := Set.univ
  map_source' _ _ := Set.mem_univ _; map_target' _ _ := Set.mem_univ _
  left_inv' x _ := TotalSpace.ext rfl <| heq_of_eq <| val_injective <| by
    let _ := sl2DiracDistribMulAction e
    have hΦ : sl2DiracRep e (MassShell.boostSection hm e x.proj)⁻¹ • x.2.val ∈
        diracPlusSubspace e := by
      rw [← diracFiber_basepoint_eq hm.ne' e, ← sl2DiracDistribMulAction_smul_def e]
      exact (diracFiber_isEquivariantFiberFamily e).inv_smul_mem_of_mem
        (MassShell.boostSection hm e x.proj) _
        ((boost_smul_basepoint_eq hm e x.proj).symm ▸ x.2.mem)
    dsimp only; simp only [diracCoordCLM, diracPlusSymmCLM, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, Submodule.coe_subtypeL, Submodule.coe_subtype,
      LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearMap.fst_apply, LinearEquiv.symm_apply_apply]
    rw [← diracPlusEquivSpinor_apply e ⟨_, hΦ⟩, ← diracPlusEquivSpinorCLE_apply e ⟨_, hΦ⟩,
      ContinuousLinearEquiv.symm_apply_apply, ← mul_smul, ← map_mul, mul_inv_cancel, map_one,
      one_smul]
  right_inv' y _ := Prod.ext rfl <| by
    dsimp only; rw [← mul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul]
    have h := (diracPlusEquivSpinorCLE e).apply_symm_apply (e.equivFun.symm y.2)
    rw [diracPlusEquivSpinorCLE_apply, diracPlusEquivSpinor_apply] at h
    dsimp only [diracCoordCLM, diracPlusSymmCLM, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, Submodule.coe_subtypeL, Submodule.coe_subtype,
      LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearMap.fst_apply]
    rw [h, e.equivFun.apply_symm_apply]
  open_source := isOpen_univ; open_target := isOpen_univ
  continuousOn_toFun := by
    rw [continuousOn_univ]; have _ : Fact (0 < m) := ⟨hm⟩
    have hproj : Continuous (fun x : TotalSpace (Fin 2 → ℂ) (DiracBundle S m e) ↦ x.proj) :=
      (FiberBundle.continuous_proj (DiracSpinorSpace S) _).comp isEmbedding_inclusion.continuous
    have hval : Continuous (fun x : TotalSpace (Fin 2 → ℂ) (DiracBundle S m e) ↦ x.2.val) :=
      continuous_iff_continuousAt.mpr fun _ ↦ ((FiberBundle.continuousAt_totalSpace
        (DiracSpinorSpace S) _).mp isEmbedding_inclusion.continuous.continuousAt).2
    exact hproj.prodMk ((diracCoordCLM e).continuous.comp (((continuous_sl2DiracCLM e).comp
      (continuous_inv.comp ((MassShell.contMDiff_boostSection e (n := 0)).continuous.comp
        hproj))).clm_apply hval))
  continuousOn_invFun := by
    rw [continuousOn_univ, isEmbedding_inclusion.continuous_iff]; have _ : Fact (0 < m) := ⟨hm⟩
    refine continuous_iff_continuousAt.mpr fun _ ↦
      (FiberBundle.continuousAt_totalSpace (DiracSpinorSpace S) _).mpr ⟨continuousAt_fst, ?_⟩
    exact (((continuous_sl2DiracCLM e).comp
      ((MassShell.contMDiff_boostSection e (n := 0)).continuous.comp continuous_fst)).clm_apply
        ((diracPlusSymmCLM e).continuous.comp continuous_snd)).continuousAt
  baseSet := Set.univ; open_baseSet := isOpen_univ
  source_eq := rfl; target_eq := Set.univ_prod_univ.symm; proj_toFun _ _ := rfl

@[simp] theorem globalTriv_baseSet (hm : 0 < m) (e : Module.Basis (Fin 2) ℂ S) :
    (globalTriv hm e).baseSet = Set.univ := by rfl
@[simp] theorem globalTriv_source (hm : 0 < m) (e : Module.Basis (Fin 2) ℂ S) :
    (globalTriv hm e).source = Set.univ := by rfl
@[simp] theorem globalTriv_target (hm : 0 < m) (e : Module.Basis (Fin 2) ℂ S) :
    (globalTriv hm e).target = Set.univ := by rfl
@[simp] theorem globalTriv_apply (hm : 0 < m) (e : Module.Basis (Fin 2) ℂ S)
    (x : TotalSpace (Fin 2 → ℂ) (DiracBundle S m e)) : globalTriv hm e x =
      (x.proj, e.equivFun (sl2DiracRep e (MassShell.boostSection hm e x.proj)⁻¹ • x.2.val).1) := by
  rfl

noncomputable instance instFiberBundle [Fact (0 < m)] :
    FiberBundle (Fin 2 → ℂ) (DiracBundle S m e) where
  totalSpaceMk_isInducing' p := isEmbedding_inclusion.isInducing.of_comp_iff.mp <| by
    rw [show inclusion S m e ∘ TotalSpace.mk p = TotalSpace.mk p ∘ val from rfl]
    exact (FiberBundle.totalSpaceMk_isInducing (DiracSpinorSpace S)
      (Bundle.Trivial (MassShell S m e) (DiracSpinorSpace S)) p).comp isEmbedding_val.isInducing
  trivializationAtlas' := {globalTriv Fact.out e}; trivializationAt' _ := globalTriv Fact.out e
  mem_baseSet_trivializationAt' _ := by rw [globalTriv_baseSet]; exact Set.mem_univ _
  trivialization_mem_atlas' _ := Set.mem_singleton _

@[simp] theorem trivializationAt_eq [Fact (0 < m)] (p : MassShell S m e) :
    trivializationAt (Fin 2 → ℂ) (DiracBundle S m e) p = globalTriv Fact.out e := by rfl
theorem mem_trivializationAtlas_iff [Fact (0 < m)]
    {tr : Trivialization (Fin 2 → ℂ) (π (Fin 2 → ℂ) (DiracBundle S m e))} :
    tr ∈ trivializationAtlas (Fin 2 → ℂ) (DiracBundle S m e) ↔ tr = globalTriv Fact.out e := by
  rfl

private instance instIsLinearGlobalTriv (hm : 0 < m) (e : Module.Basis (Fin 2) ℂ S) :
    (globalTriv hm e).IsLinear ℂ where
  linear p _ :=
    { map_add := fun _ _ ↦ by simp [smul_add]
      map_smul := fun c x ↦ by
        simp only [globalTriv_apply, val_smul]
        rw [show sl2DiracRep e (MassShell.boostSection hm e p)⁻¹ • (c • x.val) =
              c • (sl2DiracRep e (MassShell.boostSection hm e p)⁻¹ • x.val) from
            (sl2DiracRep e (MassShell.boostSection hm e p)⁻¹).toLinearEquiv.map_smul c x.val,
          Prod.smul_fst, map_smul] }

noncomputable instance instVectorBundleComplex [Fact (0 < m)] :
    VectorBundle ℂ (Fin 2 → ℂ) (DiracBundle S m e) where
  trivialization_linear' tr htr := by
    have h := htr.out; rw [mem_trivializationAtlas_iff] at h; subst h; infer_instance
  continuousOn_coordChange' tr₁ tr₂ htr₁ htr₂ := by
    have h₁ := htr₁.out; have h₂ := htr₂.out; rw [mem_trivializationAtlas_iff] at h₁ h₂
    subst h₁; subst h₂
    refine (continuousOn_const (c := (ContinuousLinearEquiv.refl ℂ (Fin 2 → ℂ) :
      (Fin 2 → ℂ) →L[ℂ] Fin 2 → ℂ))).congr fun p hp ↦ ContinuousLinearMap.ext fun c ↦ ?_
    rw [ContinuousLinearEquiv.coe_coe, Trivialization.coordChangeL_apply' _ _ hp,
      (globalTriv Fact.out e).apply_symm_apply
        (by rw [globalTriv_target]; exact Set.mem_univ _)]
    rfl

noncomputable instance instVectorBundleReal [Fact (0 < m)] :
    VectorBundle ℝ (Fin 2 → ℂ) (DiracBundle S m e) :=
  VectorBundle.restrictScalars ℝ ℂ (Fin 2 → ℂ) (DiracBundle S m e)

noncomputable instance instContMDiffVectorBundle [Fact (0 < m)] {n : ℕ∞ω} :
    ContMDiffVectorBundle n (Fin 2 → ℂ) (DiracBundle S m e) (𝓡 3) where
  contMDiffOn_coordChangeL tr₁ tr₂ htr₁ htr₂ := by
    have h₁ := htr₁.out; have h₂ := htr₂.out; rw [mem_trivializationAtlas_iff] at h₁ h₂
    subst h₁; subst h₂
    refine (contMDiffOn_const (c := ContinuousLinearMap.id ℝ (Fin 2 → ℂ))).congr
      fun p hp ↦ ContinuousLinearMap.ext fun c ↦ ?_
    rw [← Trivialization.restrictScalars_coordChangeL ℝ ℂ,
      ContinuousLinearMap.coe_restrictScalars', ContinuousLinearEquiv.coe_coe,
      Trivialization.coordChangeL_apply' _ _ hp,
      (globalTriv Fact.out e).apply_symm_apply
        (by rw [globalTriv_target]; exact Set.mem_univ _)]
    rfl

/-- The inclusion $\mathfrak{B}_m \hookrightarrow X_m \times \mathfrak{S}$ is $C^n$-smooth. -/
theorem contMDiff_inclusion [Fact (0 < m)] (e : Module.Basis (Fin 2) ℂ S) {n : ℕ∞ω} :
    ContMDiff ((𝓡 3).prod 𝓘(ℝ, Fin 2 → ℂ)) ((𝓡 3).prod 𝓘(ℝ, DiracSpinorSpace S)) n
      (inclusion S m e) := fun x₀ ↦ by
  rw [Bundle.contMDiffAt_totalSpace_iff]
  refine ⟨(Bundle.contMDiff_proj (DiracBundle S m e)).contMDiffAt, ?_⟩
  let tr := globalTriv (Fact.out : 0 < m) e
  have _ : MemTrivializationAtlas tr := ⟨mem_trivializationAtlas_iff.mpr rfl⟩
  have hcoord := (contMDiff_snd (I := 𝓡 3) (J := 𝓘(ℝ, Fin 2 → ℂ))).comp <| contMDiffOn_univ.mp <|
    (globalTriv_source (Fact.out : 0 < m) e) ▸
      tr.contMDiffOn (𝕜 := ℝ) (IB := 𝓡 3) (n := n)
  have hboost : ContMDiff ((𝓡 3).prod 𝓘(ℝ, Fin 2 → ℂ))
      𝓘(ℝ, DiracSpinorSpace S →L[ℝ] DiracSpinorSpace S) n
      (fun x : TotalSpace (Fin 2 → ℂ) (DiracBundle S m e) ↦
        (sl2DiracCLM e (MassShell.boostSection Fact.out e x.proj)).restrictScalars ℝ) :=
    (((ContinuousLinearMap.restrictScalarsIsometry ℂ (DiracSpinorSpace S)
      (DiracSpinorSpace S) ℝ ℝ).toContinuousLinearMap.contDiff.contMDiff.comp
      (contMDiff_sl2DiracCLM e)).comp ((MassShell.contMDiff_boostSection e).comp
        (Bundle.contMDiff_proj (F := Fin 2 → ℂ) (DiracBundle S m e))))
  have heq : (fun x : TotalSpace (Fin 2 → ℂ) (DiracBundle S m e) ↦
        (trivializationAt (DiracSpinorSpace S)
          (Bundle.Trivial (MassShell S m e) (DiracSpinorSpace S))
          (inclusion S m e x₀).proj (inclusion S m e x)).2) =
      fun x ↦ (sl2DiracCLM e (MassShell.boostSection Fact.out e x.proj)).restrictScalars ℝ
        ((diracPlusSymmCLM e).restrictScalars ℝ (tr x).2) := funext fun x ↦
    (congrArg (fun z : TotalSpace (Fin 2 → ℂ) (DiracBundle S m e) ↦ z.2.val)
      (tr.left_inv (show x ∈ tr.source by rw [globalTriv_source]; exact Set.mem_univ x))).symm
  rw [heq]; exact (hboost.clm_apply
    (((diracPlusSymmCLM e).restrictScalars ℝ).contDiff.contMDiff.comp hcoord)).contMDiffAt

/-- A map into `DiracBundle` is $C^n$-smooth iff its inclusion into $X_m \times \mathfrak{S}$
is $C^n$-smooth. -/
theorem contMDiff_iff_comp_inclusion {EM HM M : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM} [TopologicalSpace M] [ChartedSpace HM M]
    [Fact (0 < m)] (e : Module.Basis (Fin 2) ℂ S) {n : ℕ∞ω}
    {f : M → TotalSpace (Fin 2 → ℂ) (DiracBundle S m e)} :
    ContMDiff IM ((𝓡 3).prod 𝓘(ℝ, Fin 2 → ℂ)) n f ↔
      ContMDiff IM ((𝓡 3).prod 𝓘(ℝ, DiracSpinorSpace S)) n (inclusion S m e ∘ f) := by
  refine ⟨(contMDiff_inclusion e).comp, fun hinc ↦ ?_⟩
  let tr := globalTriv (Fact.out : 0 < m) e
  have _ : MemTrivializationAtlas tr := ⟨mem_trivializationAtlas_iff.mpr rfl⟩
  rw [tr.contMDiff_iff (𝕜 := ℝ) (IB := 𝓡 3) (F := Fin 2 → ℂ) (E := DiracBundle S m e)
    (fun _ ↦ by rw [tr.source_eq, globalTriv_baseSet]; exact Set.mem_univ _)]
  have hproj :=
    (Bundle.contMDiff_proj (Bundle.Trivial (MassShell S m e) (DiracSpinorSpace S))).comp hinc
  let _ := sl2LieGroupReal (n := n)
  have hclm := (((ContinuousLinearMap.restrictScalarsIsometry ℂ (DiracSpinorSpace S)
    (DiracSpinorSpace S) ℝ ℝ).toContinuousLinearMap.contDiff.contMDiff.comp
    (contMDiff_sl2DiracCLM e)).comp ((contMDiff_inv (I := 𝓘(ℝ, Matrix.SpecialLinearGroup.Model
    (Fin 2) ℂ)) (G := Matrix.SpecialLinearGroup (Fin 2) ℂ) n).comp
    ((MassShell.contMDiff_boostSection e).comp hproj)))
  exact ⟨hproj, ((diracCoordCLM e).restrictScalars ℝ).contDiff.contMDiff.comp
    (hclm.clm_apply fun x₀ ↦ (Bundle.contMDiffAt_totalSpace_iff.mp (hinc x₀)).2)⟩

private noncomputable def diracBundleFiberCLE (e : Module.Basis (Fin 2) ℂ S)
    (M : Matrix.SpecialLinearGroup (Fin 2) ℂ) (p : MassShell S m e) :
    DiracBundle S m e p ≃L[ℂ] DiracBundle S m e (M • p) where
  toFun Ψ := ⟨sl2DiracRep e M • Ψ.val, by
    let _ := sl2DiracDistribMulAction e; simpa only [sl2DiracDistribMulAction_smul_def] using
      diracFiber_isEquivariantFiberFamily e M p Ψ.mem⟩
  invFun Φ := ⟨sl2DiracRep e M⁻¹ • Φ.val, by
    let _ := sl2DiracDistribMulAction e; simpa only [sl2DiracDistribMulAction_smul_def] using
      (diracFiber_isEquivariantFiberFamily e).inv_smul_mem_of_mem M p Φ.mem⟩
  map_add' _ _ := val_injective (smul_add _ _ _)
  map_smul' c x := val_injective ((sl2DiracRep e M).toLinearEquiv.map_smul c x.val)
  left_inv x := val_injective <| by simp [← mul_smul]
  right_inv y := val_injective <| by simp [← mul_smul]
  continuous_toFun := isEmbedding_val.continuous_iff.mpr <|
    (sl2DiracCLM e M).continuous.comp isEmbedding_val.continuous
  continuous_invFun := isEmbedding_val.continuous_iff.mpr <|
    (sl2DiracCLM e M⁻¹).continuous.comp isEmbedding_val.continuous

private lemma diracBundle_heq_of_val_eq {p q : MassShell S m e} (hpq : p = q)
    {x : DiracBundle S m e p} {y : DiracBundle S m e q} (hval : x.val = y.val) : x ≍ y := by
  subst hpq; exact heq_of_eq (val_injective hval)

/-- Equivariant left $\mathrm{SL}_2(\mathbb{C})$-bundle action on $\mathfrak{B}_m \to X_m$. -/
noncomputable def diracBundleAction (e : Module.Basis (Fin 2) ℂ S) :
    EquivariantBundleAction (Matrix.SpecialLinearGroup (Fin 2) ℂ) ℂ (Fin 2 → ℂ)
      (DiracBundle S m e) where
  fiberEquiv := diracBundleFiberCLE e
  mk_fiberEquiv_one p x := TotalSpace.ext (one_smul _ p) <|
    diracBundle_heq_of_val_eq (one_smul _ p) <| by
      change sl2DiracRep e 1 • x.val = x.val; rw [map_one, one_smul]
  mk_fiberEquiv_mul M N p x := TotalSpace.ext (mul_smul M N p) <|
    diracBundle_heq_of_val_eq (mul_smul M N p) <| by
      change sl2DiracRep e (M * N) • x.val = sl2DiracRep e M • (sl2DiracRep e N • x.val)
      rw [map_mul, mul_smul]
  continuous_totalSpace M := by
    rw [isEmbedding_inclusion.continuous_iff]
    have hcomp : inclusion S m e ∘ (fun x : TotalSpace (Fin 2 → ℂ) (DiracBundle S m e) ↦
          (⟨M • x.proj, diracBundleFiberCLE e M x.proj x.2⟩ :
            TotalSpace (Fin 2 → ℂ) (DiracBundle S m e))) =
        (sl2DiracTrivialAction m e).totalSpaceHomeomorph M ∘ inclusion S m e :=
      funext fun x ↦ TotalSpace.ext rfl <|
        heq_of_eq (sl2DiracTrivialAction_fiberEquiv_apply e M x.proj x.2.val).symm
    rw [hcomp]; exact ((sl2DiracTrivialAction m e).totalSpaceHomeomorph M).continuous.comp
      isEmbedding_inclusion.continuous

@[simp] theorem diracBundleAction_fiberEquiv_apply (e : Module.Basis (Fin 2) ℂ S)
    (M : Matrix.SpecialLinearGroup (Fin 2) ℂ) (p : MassShell S m e) (x : DiracBundle S m e p) :
    ((diracBundleAction e).fiberEquiv M p x).val = sl2DiracRep e M • x.val := by rfl

theorem proj_diracBundleAction_totalSpaceHomeomorph (e : Module.Basis (Fin 2) ℂ S)
    (M : Matrix.SpecialLinearGroup (Fin 2) ℂ) (x : TotalSpace (Fin 2 → ℂ) (DiracBundle S m e)) :
    ((diracBundleAction e).totalSpaceHomeomorph M x).proj = M • x.proj :=
  (diracBundleAction e).proj_totalSpaceHomeomorph M x

theorem contMDiff_diracBundleAction_totalSpaceHomeomorph [Fact (0 < m)]
    (e : Module.Basis (Fin 2) ℂ S) {n : ℕ∞ω} (M : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    ContMDiff ((𝓡 3).prod 𝓘(ℝ, Fin 2 → ℂ)) ((𝓡 3).prod 𝓘(ℝ, Fin 2 → ℂ)) n
      ((diracBundleAction (m := m) e).totalSpaceHomeomorph M) := by
  have heq : inclusion S m e ∘ (diracBundleAction (m := m) e).totalSpaceHomeomorph M =
      (sl2DiracTrivialAction m e).totalSpaceHomeomorph M ∘ inclusion S m e :=
    funext fun x ↦ TotalSpace.ext rfl <| heq_of_eq <| by simp
  rw [contMDiff_iff_comp_inclusion (m := m) e, heq]
  exact (contMDiff_sl2DiracTrivialAction_totalSpaceHomeomorph (m := m) e M).comp
    (contMDiff_inclusion (m := m) e)
end TopologicalAndSmooth
end DiracBundle
end DiracBundleCarrier

end Papers.arxiv_2204_12842
