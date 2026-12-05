module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Beard, A. Stefan, R. Viator, A. Welters,
   "Effective operators and their variational principles for discrete electrical network
   problems", arXiv:2210.05761, https://arxiv.org/abs/2210.05761, DOI:
   https://doi.org/10.1063/5.0130429. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_05761.ContinuumPeriodicL2
public import Papers.arxiv_2210_05761.HilbertZProblem

/-!
# Continuum Periodic Conductivity Z-Problem and Fourier-Helmholtz Hodge Decomposition

Formalization of the continuum periodic electrical conductivity `Z`-problem and its
Fourier-Helmholtz orthogonal triple decomposition on periodic square-integrable vector fields on
the `d`-torus `UnitAddTorus (Fin d)` over any `RCLike` scalar field `𝕜` (`ℝ` or `ℂ`) from
Section I (Example 1 and Remarks 2–3) of Beard, Stefan, Viator Jr., and Welters (2023),
*Effective operators and their variational principles for discrete electrical network problems*
(`arXiv:2210.05761`), under standard Lean axioms.

## Main declarations

* `continuumVecAvg`, `continuumConstVec`, `continuumCellAvgOp`: cell-average functional,
  isometric constant-field embedding, and self-adjoint idempotent cell-average projection on
  `ContinuumPeriodicL2Vec 𝕜 d`.
* `freqVec`, `vecFourierCoeff`, `continuumU`, `continuumE`, `continuumJ`,
  `continuumU_eq_range_continuumConstVec`, `finrank_continuumU`, `mem_continuumE_iff_curlFree`:
  Fourier frequency and mode vectors, uniform, mean-zero curl-free, and mean-zero divergence-free
  subspaces, dimension `d` of `continuumU 𝕜 d`, and curl-free Fourier characterization.
* `isOrthogonalTriple_continuum`, `continuumU_sup_continuumJ_eq_continuumDivFree`,
  `continuumU_sup_continuumE_eq_continuumPotentialGrad`, `mem_continuumU_sup_continuumJ_iff`,
  `mem_continuumU_sup_continuumE_iff`, `not_finiteDimensional_continuumE`,
  `not_finiteDimensional_continuumJ`: orthogonal triple decomposition `H = U ⊕⊥ E ⊕⊥ J`,
  divergence-free and potential-gradient sum characterizations, and infinite-dimensionality of `E`
  (`1 ≤ d`) and `J` (`2 ≤ d`).
* `continuumVecAvg_add_of_mem`, `continuumCellAvgOp_add_of_mem_continuumE`,
  `continuumCellAvgOp_add_of_mem_continuumJ`, `isEffectiveOp_continuum_iff`,
  `isEffectiveOp_continuum_iff_sup`: cell-average identities and equivalence between
  `IsEffectiveOp` and the continuum effective constitutive relation `⟨J₀ + J⟩ = σ_* ⟨E₀ + E⟩`.

## Source correspondence

Cites `aipsamp.tex` (`arXiv:2210.05761`):
* `ExContinuumPeriodicCondZProb` (`HodgeDecompPeriodContinuumCond`,
  `HodgeDecompPeriodContinuumCond1`--`HodgeDecompPeriodContinuumCond3`,
  `ExContinuumPeriodicCondZProbRealInnerProdAndAvg`, `DefZProbContConductivity`,
  `DefZProbContEffConductivity`), Remark 2 (`aipsamp.tex:171-173`), and Section I.A (line 227):
  `ContinuumPeriodicL2Vec`, `inner_continuumPeriodicL2Vec`, `continuumVecAvg`,
  `continuumConstVec`, `continuumCellAvgOp`, `continuumU`, `continuumE`, `continuumJ`,
  `isOrthogonalTriple_continuum`, `not_finiteDimensional_continuumE`,
  `not_finiteDimensional_continuumJ`, `continuumVecAvg_add_of_mem`,
  `isEffectiveOp_continuum_iff`, `isEffectiveOp_continuum_iff_sup`.
* `rem:DefPreciseSpacesContinuum` (`DefPreciseUSpaceContinuum`--`PreciseUEAndUJSpaceContinuum`):
  `continuumU_eq_range_continuumConstVec`, `mem_continuumE_iff_curlFree`,
  `continuumU_sup_continuumJ_eq_continuumDivFree`,
  `continuumU_sup_continuumE_eq_continuumPotentialGrad`,
  `mem_continuumU_sup_continuumJ_iff`, `mem_continuumU_sup_continuumE_iff`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2210_05761

open MeasureTheory ComplexConjugate
open scoped ENNReal InnerProductSpace lp

/-! ### 1. Cell Average and Constant Embedding on `ContinuumPeriodicL2Vec` -/

private def avgCoordCLM (𝕜 : Type*) [RCLike 𝕜] (d : ℕ) (i : Fin d) :
    ContinuumPeriodicL2Vec 𝕜 d →L[𝕜] 𝕜 :=
  innerSL 𝕜 (constLp 𝕜 d 1) ∘L
    ContinuousLinearMap.proj
      (R := 𝕜) (φ := fun _ : Fin d ↦ Lp 𝕜 2 (volume : Measure (UnitAddTorus (Fin d)))) i ∘L
    (PiLp.continuousLinearEquiv 2 𝕜
      (fun _ : Fin d ↦ Lp 𝕜 2 (volume : Measure (UnitAddTorus (Fin d))))).toContinuousLinearMap

private theorem avgCoordCLM_apply {𝕜 : Type*} [RCLike 𝕜] {d : ℕ} (i : Fin d)
    (F : ContinuumPeriodicL2Vec 𝕜 d) :
    avgCoordCLM 𝕜 d i F = ∫ x : UnitAddTorus (Fin d), F i x :=
  inner_constLp_one (F i)

/-- Continuous linear cell-average map
`⟨·⟩ : ContinuumPeriodicL2Vec 𝕜 d →L[𝕜] EuclideanSpace 𝕜 (Fin d)` integrating each vector-field
component over `UnitAddTorus (Fin d)`. -/
def continuumVecAvg (𝕜 : Type*) [RCLike 𝕜] (d : ℕ) :
    ContinuumPeriodicL2Vec 𝕜 d →L[𝕜] EuclideanSpace 𝕜 (Fin d) where
  toFun F := WithLp.toLp 2 fun i ↦ ∫ x : UnitAddTorus (Fin d), F i x
  map_add' F G := by
    apply WithLp.ofLp_injective 2; ext i
    change ∫ x : UnitAddTorus (Fin d), (F + G) i x =
      (∫ x : UnitAddTorus (Fin d), F i x) + ∫ x : UnitAddTorus (Fin d), G i x
    simp only [← avgCoordCLM_apply i]
    exact map_add (avgCoordCLM 𝕜 d i) F G
  map_smul' c F := by
    apply WithLp.ofLp_injective 2; ext i
    change ∫ x : UnitAddTorus (Fin d), (c • F) i x = c * ∫ x : UnitAddTorus (Fin d), F i x
    simp only [← avgCoordCLM_apply i]
    exact map_smul (avgCoordCLM 𝕜 d i) c F
  cont := by
    let L : ContinuumPeriodicL2Vec 𝕜 d →L[𝕜] EuclideanSpace 𝕜 (Fin d) :=
      (PiLp.continuousLinearEquiv 2 𝕜 fun _ : Fin d ↦ 𝕜).symm.toContinuousLinearMap ∘L
        ContinuousLinearMap.pi fun i ↦ avgCoordCLM 𝕜 d i
    refine L.continuous.congr fun F ↦ ?_
    apply WithLp.ofLp_injective 2; ext i
    exact avgCoordCLM_apply i F

theorem continuumVecAvg_def (𝕜 : Type*) [RCLike 𝕜] (d : ℕ) :
    ⇑(continuumVecAvg 𝕜 d) =
      fun F ↦ WithLp.toLp 2 fun i ↦ ∫ x : UnitAddTorus (Fin d), F i x := by
  rfl

theorem continuumVecAvg_eq_toLp {𝕜 : Type*} [RCLike 𝕜] {d : ℕ} (F : ContinuumPeriodicL2Vec 𝕜 d) :
    continuumVecAvg 𝕜 d F = WithLp.toLp 2 fun i ↦ ∫ x : UnitAddTorus (Fin d), F i x := by rfl

@[simp, grind =]
theorem continuumVecAvg_apply {𝕜 : Type*} [RCLike 𝕜] {d : ℕ} (F : ContinuumPeriodicL2Vec 𝕜 d)
    (i : Fin d) :
    continuumVecAvg 𝕜 d F i = ∫ x : UnitAddTorus (Fin d), F i x := by rfl

/-- Each component of `continuumVecAvg 𝕜 d F` maps via `continuumToComplex 𝕜` to the
zero-frequency Fourier coefficient `UnitAddTorus.mFourierCoeff (continuumToComplexLp d (F i)) 0`. -/
theorem continuumVecAvg_eq_mFourierCoeff_zero {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    (F : ContinuumPeriodicL2Vec 𝕜 d) (i : Fin d) :
    continuumToComplex 𝕜 (continuumVecAvg 𝕜 d F i) =
      UnitAddTorus.mFourierCoeff (continuumToComplexLp d (F i)) 0 := by
  rw [continuumVecAvg_apply, ← integral_continuumToComplexLp (F i), integral_eq_mFourierCoeff_zero]

/-- Isometric linear embedding of constant vectors `EuclideanSpace 𝕜 (Fin d)` into
`ContinuumPeriodicL2Vec 𝕜 d`. -/
def continuumConstVec (𝕜 : Type*) [RCLike 𝕜] (d : ℕ) :
    EuclideanSpace 𝕜 (Fin d) →ₗᵢ[𝕜] ContinuumPeriodicL2Vec 𝕜 d where
  toFun v := WithLp.toLp 2 fun i ↦ v i • constLp 𝕜 d 1
  map_add' v w := by apply WithLp.ofLp_injective 2; ext1 i; exact add_smul (v i) (w i) _
  map_smul' c v := by apply WithLp.ofLp_injective 2; ext1 i; exact mul_smul c (v i) _
  norm_map' v := by
    have hnorm0 : ‖constLp 𝕜 d 1‖ = 1 := norm_constLp_one 𝕜 d
    have hsq :
        ‖(WithLp.toLp 2 fun i ↦ v i • constLp 𝕜 d 1 : ContinuumPeriodicL2Vec 𝕜 d)‖ ^ 2 =
          ‖v‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change ‖v i • constLp 𝕜 d 1‖ ^ 2 = ‖v i‖ ^ 2
      rw [norm_smul, hnorm0, mul_one]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

theorem continuumConstVec_def (𝕜 : Type*) [RCLike 𝕜] (d : ℕ) :
    ⇑(continuumConstVec 𝕜 d) = fun v ↦ WithLp.toLp 2 fun i ↦
      ContinuousMap.toLp (E := 𝕜) 2 (volume : Measure (UnitAddTorus (Fin d))) 𝕜
        (ContinuousMap.const (UnitAddTorus (Fin d)) (v i)) := by
  ext1 v; apply WithLp.ofLp_injective 2; ext1 i
  change v i • constLp 𝕜 d 1 = _
  rw [constLp_def, ← map_smul]; congr 1; ext x; simp

@[simp, grind =]
theorem continuumConstVec_apply {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    (v : EuclideanSpace 𝕜 (Fin d)) (i : Fin d) :
    continuumConstVec 𝕜 d v i =
      ContinuousMap.toLp (E := 𝕜) 2 (volume : Measure (UnitAddTorus (Fin d))) 𝕜
        (ContinuousMap.const (UnitAddTorus (Fin d)) (v i)) := by
  rw [continuumConstVec_def]

/-- Almost-everywhere constant evaluation of `continuumConstVec 𝕜 d v`. -/
theorem coeFn_continuumConstVec {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    (v : EuclideanSpace 𝕜 (Fin d)) (i : Fin d) :
    (continuumConstVec 𝕜 d v i : UnitAddTorus (Fin d) → 𝕜) =ᵐ[volume]
      Function.const (UnitAddTorus (Fin d)) (v i) := by
  rw [continuumConstVec_apply]
  exact ContinuousMap.coeFn_toLp (E := 𝕜) (p := 2) (𝕜 := 𝕜)
    (volume : Measure (UnitAddTorus (Fin d))) (ContinuousMap.const (UnitAddTorus (Fin d)) (v i))

/-- Adjoint duality `⟪continuumConstVec 𝕜 d v, F⟫ = ⟪v, continuumVecAvg 𝕜 d F⟫`. -/
theorem inner_continuumConstVec_left {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    (v : EuclideanSpace 𝕜 (Fin d)) (F : ContinuumPeriodicL2Vec 𝕜 d) :
    ⟪continuumConstVec 𝕜 d v, F⟫_𝕜 = ⟪v, continuumVecAvg 𝕜 d F⟫_𝕜 := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change ⟪v i • constLp 𝕜 d 1, F i⟫_𝕜 = ⟪v i, continuumVecAvg 𝕜 d F i⟫_𝕜
  rw [inner_smul_left, inner_constLp_one, continuumVecAvg_apply, RCLike.inner_apply, mul_comm]

@[simp, grind =]
theorem adjoint_continuumConstVec (𝕜 : Type*) [RCLike 𝕜] (d : ℕ) :
    ContinuousLinearMap.adjoint (continuumConstVec 𝕜 d).toContinuousLinearMap =
      continuumVecAvg 𝕜 d := by
  symm; rw [ContinuousLinearMap.eq_adjoint_iff]; intro F v
  rw [← inner_conj_symm, ← inner_continuumConstVec_left, inner_conj_symm]; rfl

@[simp, grind =]
theorem adjoint_continuumVecAvg (𝕜 : Type*) [RCLike 𝕜] (d : ℕ) :
    ContinuousLinearMap.adjoint (continuumVecAvg 𝕜 d) =
      (continuumConstVec 𝕜 d).toContinuousLinearMap := by
  rw [← adjoint_continuumConstVec, ContinuousLinearMap.adjoint_adjoint]

/-- Left-inverse identity `⟨continuumConstVec 𝕜 d v⟩ = v`. -/
@[simp, grind =]
theorem continuumVecAvg_continuumConstVec {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    (v : EuclideanSpace 𝕜 (Fin d)) :
    continuumVecAvg 𝕜 d (continuumConstVec 𝕜 d v) = v := by
  apply ext_inner_left 𝕜 fun w ↦ ?_
  rw [← inner_continuumConstVec_left, (continuumConstVec 𝕜 d).inner_map_map]

/-- Continuous linear cell-average operator on `ContinuumPeriodicL2Vec 𝕜 d`, projecting a periodic
field onto its constant cell-average vector field. -/
def continuumCellAvgOp (𝕜 : Type*) [RCLike 𝕜] (d : ℕ) :
    ContinuumPeriodicL2Vec 𝕜 d →L[𝕜] ContinuumPeriodicL2Vec 𝕜 d :=
  (continuumConstVec 𝕜 d).toContinuousLinearMap ∘L continuumVecAvg 𝕜 d

theorem continuumCellAvgOp_def (𝕜 : Type*) [RCLike 𝕜] (d : ℕ) :
    continuumCellAvgOp 𝕜 d =
      (continuumConstVec 𝕜 d).toContinuousLinearMap ∘L continuumVecAvg 𝕜 d := by
  rfl

@[simp, grind =]
theorem continuumCellAvgOp_apply {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    (F : ContinuumPeriodicL2Vec 𝕜 d) :
    continuumCellAvgOp 𝕜 d F = continuumConstVec 𝕜 d (continuumVecAvg 𝕜 d F) := by rfl

@[grind =]
theorem continuumVecAvg_continuumCellAvgOp {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    (F : ContinuumPeriodicL2Vec 𝕜 d) :
    continuumVecAvg 𝕜 d (continuumCellAvgOp 𝕜 d F) = continuumVecAvg 𝕜 d F := by
  rw [continuumCellAvgOp_apply, continuumVecAvg_continuumConstVec]

@[grind =]
theorem continuumCellAvgOp_continuumConstVec {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    (v : EuclideanSpace 𝕜 (Fin d)) :
    continuumCellAvgOp 𝕜 d (continuumConstVec 𝕜 d v) = continuumConstVec 𝕜 d v := by
  rw [continuumCellAvgOp_apply, continuumVecAvg_continuumConstVec]

@[simp, grind =]
theorem continuumCellAvgOp_comp_self (𝕜 : Type*) [RCLike 𝕜] (d : ℕ) :
    continuumCellAvgOp 𝕜 d ∘L continuumCellAvgOp 𝕜 d = continuumCellAvgOp 𝕜 d := by ext1 F; simp

theorem isIdempotentElem_continuumCellAvgOp (𝕜 : Type*) [RCLike 𝕜] (d : ℕ) :
    IsIdempotentElem (continuumCellAvgOp 𝕜 d) := continuumCellAvgOp_comp_self 𝕜 d

@[simp, grind =]
theorem adjoint_continuumCellAvgOp (𝕜 : Type*) [RCLike 𝕜] (d : ℕ) :
    ContinuousLinearMap.adjoint (continuumCellAvgOp 𝕜 d) = continuumCellAvgOp 𝕜 d := by
  rw [continuumCellAvgOp_def, ContinuousLinearMap.adjoint_comp, adjoint_continuumConstVec,
    adjoint_continuumVecAvg]

theorem isSelfAdjoint_continuumCellAvgOp (𝕜 : Type*) [RCLike 𝕜] (d : ℕ) :
    IsSelfAdjoint (continuumCellAvgOp 𝕜 d) :=
  ContinuousLinearMap.isSelfAdjoint_iff'.mpr (adjoint_continuumCellAvgOp 𝕜 d)

/-! ### 2. Fourier Mode Vectors and Hodge Subspaces `continuumU`, `continuumE`, `continuumJ` -/

/-- Complex frequency vector `k ∈ ℂ^d` in `EuclideanSpace ℂ (Fin d)` for `k : Fin d → ℤ`. -/
def freqVec {d : ℕ} (k : Fin d → ℤ) : EuclideanSpace ℂ (Fin d) :=
  WithLp.toLp 2 fun j ↦ (k j : ℂ)

theorem freqVec_def {d : ℕ} (k : Fin d → ℤ) :
    freqVec k = WithLp.toLp 2 fun j ↦ (k j : ℂ) := by rfl

@[simp, grind =]
theorem freqVec_apply {d : ℕ} (k : Fin d → ℤ) (j : Fin d) : freqVec k j = (k j : ℂ) := by rfl

@[simp, grind =]
theorem freqVec_zero {d : ℕ} : freqVec (0 : Fin d → ℤ) = 0 := by
  apply WithLp.ofLp_injective 2; ext j; simp

@[simp, grind =]
theorem freqVec_eq_zero_iff {d : ℕ} {k : Fin d → ℤ} : freqVec k = 0 ↔ k = 0 := by
  refine ⟨fun h ↦ funext fun j ↦ ?_, fun h ↦ h ▸ freqVec_zero⟩
  have hj : freqVec k j = 0 := by rw [h]; rfl
  rw [Pi.zero_apply]; simpa only [freqVec_apply, Int.cast_eq_zero] using hj

theorem freqVec_ne_zero {d : ℕ} {k : Fin d → ℤ} (hk : k ≠ 0) : freqVec k ≠ 0 :=
  freqVec_eq_zero_iff.not.mpr hk

private theorem freqVec_neg {d : ℕ} (k : Fin d → ℤ) : freqVec (-k) = -freqVec k := by
  apply WithLp.ofLp_injective 2; ext j; simp

/-- Vector-valued `k`-th Fourier coefficient of `F : ContinuumPeriodicL2Vec 𝕜 d` in
`EuclideanSpace ℂ (Fin d)`. -/
def vecFourierCoeff {𝕜 : Type*} [RCLike 𝕜] {d : ℕ} (F : ContinuumPeriodicL2Vec 𝕜 d)
    (k : Fin d → ℤ) : EuclideanSpace ℂ (Fin d) :=
  WithLp.toLp 2 fun j ↦ UnitAddTorus.mFourierCoeff (continuumToComplexLp d (F j)) k

theorem vecFourierCoeff_def {𝕜 : Type*} [RCLike 𝕜] {d : ℕ} (F : ContinuumPeriodicL2Vec 𝕜 d)
    (k : Fin d → ℤ) :
    vecFourierCoeff F k =
      WithLp.toLp 2 fun j ↦ UnitAddTorus.mFourierCoeff (continuumToComplexLp d (F j)) k := by
  rfl

@[simp, grind =]
theorem vecFourierCoeff_apply {𝕜 : Type*} [RCLike 𝕜] {d : ℕ} (F : ContinuumPeriodicL2Vec 𝕜 d)
    (k : Fin d → ℤ) (j : Fin d) :
    vecFourierCoeff F k j = UnitAddTorus.mFourierCoeff (continuumToComplexLp d (F j)) k := by
  rfl

private def vecFourierCoordCLM (𝕜 : Type*) [RCLike 𝕜] (d : ℕ) (k : Fin d → ℤ) (i : Fin d) :
    ContinuumPeriodicL2Vec 𝕜 d →L[ℝ] ℂ :=
  ((innerSL ℂ (torusFourierLp (d := d) k)).restrictScalars ℝ).comp
    ((continuumToComplexLp (𝕜 := 𝕜) d).comp
      (((ContinuousLinearMap.proj (R := 𝕜)
          (φ := fun _ : Fin d ↦ Lp 𝕜 2 (volume : Measure (UnitAddTorus (Fin d)))) i).comp
        (PiLp.continuousLinearEquiv 2 𝕜
          (fun _ : Fin d ↦
            Lp 𝕜 2 (volume : Measure (UnitAddTorus (Fin d))))).toContinuousLinearMap
        |>.restrictScalars ℝ)))

private theorem vecFourierCoordCLM_apply {𝕜 : Type*} [RCLike 𝕜] {d : ℕ} (k : Fin d → ℤ) (i : Fin d)
    (F : ContinuumPeriodicL2Vec 𝕜 d) :
    vecFourierCoordCLM 𝕜 d k i F = UnitAddTorus.mFourierCoeff (continuumToComplexLp d (F i)) k :=
  (mFourierCoeff_eq_inner_torusFourierLp (continuumToComplexLp d (F i)) k).symm

private def vecFourierCoeffCLM (𝕜 : Type*) [RCLike 𝕜] (d : ℕ) (k : Fin d → ℤ) :
    ContinuumPeriodicL2Vec 𝕜 d →L[ℝ] EuclideanSpace ℂ (Fin d) :=
  ((PiLp.continuousLinearEquiv 2 ℂ fun _ : Fin d ↦ ℂ).symm.toContinuousLinearMap.restrictScalars
    ℝ) ∘L ContinuousLinearMap.pi fun j ↦ vecFourierCoordCLM 𝕜 d k j

private theorem vecFourierCoeffCLM_apply {𝕜 : Type*} [RCLike 𝕜] {d : ℕ} (k : Fin d → ℤ)
    (F : ContinuumPeriodicL2Vec 𝕜 d) :
    vecFourierCoeffCLM 𝕜 d k F = vecFourierCoeff F k := by
  apply WithLp.ofLp_injective 2; ext j; exact vecFourierCoordCLM_apply k j F

@[simp, grind =]
theorem vecFourierCoeff_zero {𝕜 : Type*} [RCLike 𝕜] {d : ℕ} (k : Fin d → ℤ) :
    vecFourierCoeff (0 : ContinuumPeriodicL2Vec 𝕜 d) k = 0 := by
  rw [← vecFourierCoeffCLM_apply, map_zero]

@[simp, grind =]
theorem vecFourierCoeff_add {𝕜 : Type*} [RCLike 𝕜] {d : ℕ} (E F : ContinuumPeriodicL2Vec 𝕜 d)
    (k : Fin d → ℤ) :
    vecFourierCoeff (E + F) k = vecFourierCoeff E k + vecFourierCoeff F k := by
  simp only [← vecFourierCoeffCLM_apply, map_add]

@[simp, grind =]
theorem vecFourierCoeff_sub {𝕜 : Type*} [RCLike 𝕜] {d : ℕ} (E F : ContinuumPeriodicL2Vec 𝕜 d)
    (k : Fin d → ℤ) :
    vecFourierCoeff (E - F) k = vecFourierCoeff E k - vecFourierCoeff F k := by
  simp only [← vecFourierCoeffCLM_apply, map_sub]

@[simp, grind =]
theorem vecFourierCoeff_smul {𝕜 : Type*} [RCLike 𝕜] {d : ℕ} (c : 𝕜)
    (F : ContinuumPeriodicL2Vec 𝕜 d) (k : Fin d → ℤ) :
    vecFourierCoeff (c • F) k = continuumToComplex 𝕜 c • vecFourierCoeff F k := by
  apply WithLp.ofLp_injective 2; ext j
  change UnitAddTorus.mFourierCoeff (continuumToComplexLp d (c • F j)) k =
    continuumToComplex 𝕜 c * vecFourierCoeff F k j
  rw [continuumToComplexLp_smul, mFourierCoeff_smul_lp, vecFourierCoeff_apply]

@[simp, grind =]
theorem vecFourierCoeff_zero_freq {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    (F : ContinuumPeriodicL2Vec 𝕜 d) :
    vecFourierCoeff F 0 = WithLp.toLp 2 fun j ↦ continuumToComplex 𝕜 (continuumVecAvg 𝕜 d F j) := by
  apply WithLp.ofLp_injective 2; ext j
  exact (continuumVecAvg_eq_mFourierCoeff_zero F j).symm

theorem vecFourierCoeff_zero_freq_eq_zero_iff {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    (F : ContinuumPeriodicL2Vec 𝕜 d) :
    vecFourierCoeff F 0 = 0 ↔ continuumVecAvg 𝕜 d F = 0 := by
  rw [vecFourierCoeff_zero_freq]
  constructor
  · intro h
    apply WithLp.ofLp_injective 2; ext j
    have hj : continuumToComplex 𝕜 (continuumVecAvg 𝕜 d F j) = 0 := by
      have := congrArg (fun v : EuclideanSpace ℂ (Fin d) ↦ v j) h
      simpa using this
    exact continuumToComplex_injective 𝕜 (hj.trans (map_zero _).symm)
  · intro h
    apply WithLp.ofLp_injective 2; ext j
    simp [h]

theorem vecFourierCoeff_neg_of_I_eq_zero {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    (hI : (RCLike.I : 𝕜) = 0) (F : ContinuumPeriodicL2Vec 𝕜 d) (k : Fin d → ℤ) :
    vecFourierCoeff F (-k) = WithLp.toLp 2 fun j ↦ conj (vecFourierCoeff F k j) := by
  apply WithLp.ofLp_injective 2; ext j
  dsimp only
  rw [vecFourierCoeff_apply, vecFourierCoeff_apply,
    TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
    TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume, ← integral_conj]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_continuumToComplexLp (F j)] with x hx
  have hconj : conj (continuumToComplex 𝕜 (F j x)) = continuumToComplex 𝕜 (F j x) := by
    apply Complex.ext
    · simp
    · simp only [Complex.conj_im, continuumToComplex_im]
      rw [← RCLike.I_im (F j x), hI, map_zero, mul_zero, neg_zero]
  rw [smul_eq_mul, smul_eq_mul, map_mul, neg_neg, UnitAddTorus.mFourier_neg,
    starRingEnd_self_apply, hx, hconj]

theorem continuous_vecFourierCoeff {𝕜 : Type*} [RCLike 𝕜] {d : ℕ} (k : Fin d → ℤ) :
    Continuous fun F : ContinuumPeriodicL2Vec 𝕜 d ↦ vecFourierCoeff F k :=
  (vecFourierCoeffCLM 𝕜 d k).continuous.congr (vecFourierCoeffCLM_apply k)

theorem vecFourierCoeff_continuumConstVec {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    (v : EuclideanSpace 𝕜 (Fin d)) (k : Fin d → ℤ) :
    vecFourierCoeff (continuumConstVec 𝕜 d v) k =
      if k = 0 then WithLp.toLp 2 fun j ↦ continuumToComplex 𝕜 (v j) else 0 := by
  classical
  apply WithLp.ofLp_injective 2; ext j
  change UnitAddTorus.mFourierCoeff (continuumToComplexLp d (v j • constLp 𝕜 d 1)) k =
    (if k = 0 then WithLp.toLp 2 fun j ↦ continuumToComplex 𝕜 (v j) else 0) j
  rw [continuumToComplexLp_smul, continuumToComplexLp_constLp, mFourierCoeff_smul_lp,
    map_one, one_smul, mFourierCoeff_torusFourierLp]
  by_cases hk : k = 0
  · subst hk; simp
  · simp [hk]

/-- Vector-valued Plancherel/Parseval identity for `ContinuumPeriodicL2Vec 𝕜 d`. -/
theorem hasSum_inner_vecFourierCoeff {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    (E F : ContinuumPeriodicL2Vec 𝕜 d) :
    HasSum (fun k : Fin d → ℤ ↦ ⟪vecFourierCoeff E k, vecFourierCoeff F k⟫_ℂ)
      (continuumToComplex 𝕜 ⟪E, F⟫_𝕜) := by
  rw [PiLp.inner_apply, map_sum]
  have hsum :
      HasSum (fun k : Fin d → ℤ ↦
          ∑ j : Fin d, ⟪vecFourierCoeff E k j, vecFourierCoeff F k j⟫_ℂ)
        (∑ j : Fin d, continuumToComplex 𝕜 ⟪E j, F j⟫_𝕜) := by
    refine hasSum_sum fun j _ ↦ ?_
    rw [← continuumToComplexLp_inner]
    refine (hasSum_inner_lp_mFourierCoeff (continuumToComplexLp d (E j))
      (continuumToComplexLp d (F j))).congr_fun fun k ↦ ?_
    rw [vecFourierCoeff_apply, vecFourierCoeff_apply, RCLike.inner_apply, mul_comm]
  refine hsum.congr_fun fun k ↦ ?_
  rw [PiLp.inner_apply]

/-- Two periodic `L²` vector fields are equal when all their vector Fourier coefficients agree. -/
theorem ext_vecFourierCoeff {𝕜 : Type*} [RCLike 𝕜] {d : ℕ} {E F : ContinuumPeriodicL2Vec 𝕜 d}
    (h : ∀ k : Fin d → ℤ, vecFourierCoeff E k = vecFourierCoeff F k) : E = F := by
  apply sub_eq_zero.mp; apply inner_self_eq_zero (𝕜 := 𝕜).mp
  apply continuumToComplex_injective 𝕜; rw [map_zero]
  have hs := hasSum_inner_vecFourierCoeff (E - F) (E - F)
  have h0 :
      (fun k : Fin d → ℤ ↦ ⟪vecFourierCoeff (E - F) k, vecFourierCoeff (E - F) k⟫_ℂ) = 0 := by
    ext k; simp [h k]
  rw [h0] at hs; exact hs.unique hasSum_zero

/-- The subspace `U = {U ∈ H : ⟨U⟩ = U}` of uniform (constant) periodic vector fields. -/
def continuumU (𝕜 : Type*) [RCLike 𝕜] (d : ℕ) : Submodule 𝕜 (ContinuumPeriodicL2Vec 𝕜 d) where
  carrier := {U | continuumCellAvgOp 𝕜 d U = U}
  zero_mem' := map_zero _
  add_mem' {a b} ha hb := by change continuumCellAvgOp 𝕜 d (a + b) = a + b; rw [map_add, ha, hb]
  smul_mem' c {a} ha := by change continuumCellAvgOp 𝕜 d (c • a) = c • a; rw [map_smul, ha]

@[simp, grind =]
theorem mem_continuumU_iff {𝕜 : Type*} [RCLike 𝕜] {d : ℕ} {U : ContinuumPeriodicL2Vec 𝕜 d} :
    U ∈ continuumU 𝕜 d ↔ continuumCellAvgOp 𝕜 d U = U := by rfl

@[simp, grind =]
theorem continuumConstVec_continuumVecAvg_coe_continuumU {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    (U : ↥(continuumU 𝕜 d)) :
    continuumConstVec 𝕜 d (continuumVecAvg 𝕜 d U) = (U : ContinuumPeriodicL2Vec 𝕜 d) := U.2

theorem continuumCellAvgOp_mem_continuumU (𝕜 : Type*) [RCLike 𝕜] (d : ℕ)
    (F : ContinuumPeriodicL2Vec 𝕜 d) :
    continuumCellAvgOp 𝕜 d F ∈ continuumU 𝕜 d := by simp [mem_continuumU_iff]

/-- `continuumU 𝕜 d` coincides with the range of `continuumConstVec 𝕜 d`. -/
theorem continuumU_eq_range_continuumConstVec (𝕜 : Type*) [RCLike 𝕜] (d : ℕ) :
    continuumU 𝕜 d = LinearMap.range (continuumConstVec 𝕜 d).toLinearMap := by
  ext U; simp only [mem_continuumU_iff, LinearMap.mem_range, LinearIsometry.coe_toLinearMap]
  exact ⟨fun hU ↦ ⟨continuumVecAvg 𝕜 d U, hU⟩,
    fun ⟨v, hv⟩ ↦ hv ▸ continuumCellAvgOp_continuumConstVec v⟩

/-- Fourier characterization of `continuumU 𝕜 d`: all nonzero Fourier modes vanish. -/
theorem mem_continuumU_iff_vecFourierCoeff_eq_zero {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    {F : ContinuumPeriodicL2Vec 𝕜 d} :
    F ∈ continuumU 𝕜 d ↔ ∀ k : Fin d → ℤ, k ≠ 0 → vecFourierCoeff F k = 0 := by
  refine ⟨fun hF k hk ↦ ?_, fun hF ↦ ?_⟩
  · rw [← mem_continuumU_iff.mp hF, continuumCellAvgOp_apply, vecFourierCoeff_continuumConstVec]
    exact ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hk
  · rw [mem_continuumU_iff]; apply ext_vecFourierCoeff fun k ↦ ?_
    rw [continuumCellAvgOp_apply, vecFourierCoeff_continuumConstVec]
    split_ifs with hk
    · subst hk; exact (vecFourierCoeff_zero_freq F).symm
    · exact (hF k hk).symm

/-- Isometric isomorphism `EuclideanSpace 𝕜 (Fin d) ≃ₗᵢ[𝕜] ↥(continuumU 𝕜 d)` onto uniform
fields. -/
def continuumUEquiv (𝕜 : Type*) [RCLike 𝕜] (d : ℕ) :
    EuclideanSpace 𝕜 (Fin d) ≃ₗᵢ[𝕜] ↥(continuumU 𝕜 d) :=
  LinearIsometryEquiv.ofLinearIsometry
    { toLinearMap := (continuumConstVec 𝕜 d).toLinearMap.codRestrict (continuumU 𝕜 d) fun v ↦
        continuumCellAvgOp_continuumConstVec v
      norm_map' := fun v ↦ (continuumConstVec 𝕜 d).norm_map v }
    ((continuumVecAvg 𝕜 d).toLinearMap ∘ₗ (continuumU 𝕜 d).subtype)
    (by ext1 ⟨U, hU⟩; exact Subtype.ext hU)
    (by ext1 v; exact continuumVecAvg_continuumConstVec v)

@[simp, grind =]
theorem coe_continuumUEquiv_apply {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    (v : EuclideanSpace 𝕜 (Fin d)) :
    (continuumUEquiv 𝕜 d v : ContinuumPeriodicL2Vec 𝕜 d) = continuumConstVec 𝕜 d v := by rfl

@[simp, grind =]
theorem continuumUEquiv_symm_apply {𝕜 : Type*} [RCLike 𝕜] {d : ℕ} (U : ↥(continuumU 𝕜 d)) :
    (continuumUEquiv 𝕜 d).symm U = continuumVecAvg 𝕜 d U := by rfl

/-- Uniform periodic vector fields form a finite-dimensional subspace. -/
instance finiteDimensional_continuumU (𝕜 : Type*) [RCLike 𝕜] (d : ℕ) :
    FiniteDimensional 𝕜 ↥(continuumU 𝕜 d) :=
  FiniteDimensional.of_injective (continuumUEquiv 𝕜 d).symm.toLinearMap
    (continuumUEquiv 𝕜 d).symm.injective

/-- The uniform-field subspace `continuumU 𝕜 d` has `𝕜`-dimension `d`. -/
theorem finrank_continuumU (𝕜 : Type*) [RCLike 𝕜] (d : ℕ) :
    Module.finrank 𝕜 ↥(continuumU 𝕜 d) = d := by
  rw [← (continuumUEquiv 𝕜 d).toLinearEquiv.finrank_eq, finrank_euclideanSpace_fin]

/-- The subspace `E` of mean-zero periodic potential-gradient (curl-free) vector fields, whose
`k`-th Fourier mode lies in `ℂ ∙ freqVec k` for every frequency `k`. -/
def continuumE (𝕜 : Type*) [RCLike 𝕜] (d : ℕ) : Submodule 𝕜 (ContinuumPeriodicL2Vec 𝕜 d) where
  carrier :=
    {E | continuumVecAvg 𝕜 d E = 0 ∧ ∀ k : Fin d → ℤ, vecFourierCoeff E k ∈ ℂ ∙ freqVec k}
  zero_mem' := ⟨map_zero _, fun _ ↦ by simp⟩
  add_mem' {a b} ha hb := ⟨by simp [ha.1, hb.1], fun k ↦ by
    rw [vecFourierCoeff_add]; exact Submodule.add_mem _ (ha.2 k) (hb.2 k)⟩
  smul_mem' c {a} ha := ⟨by simp [ha.1], fun k ↦ by
    rw [vecFourierCoeff_smul]
    exact Submodule.smul_mem _ (continuumToComplex 𝕜 c) (ha.2 k)⟩

@[simp, grind =]
theorem mem_continuumE_iff {𝕜 : Type*} [RCLike 𝕜] {d : ℕ} {E : ContinuumPeriodicL2Vec 𝕜 d} :
    E ∈ continuumE 𝕜 d ↔
      continuumVecAvg 𝕜 d E = 0 ∧ ∀ k : Fin d → ℤ, vecFourierCoeff E k ∈ ℂ ∙ freqVec k := by
  rfl

/-- For nonzero frequency `k ≠ 0`, collinearity `v ∈ ℂ ∙ freqVec k` is equivalent to the pairwise
curl-free relation `k_i v_j = k_j v_i`. -/
theorem mem_span_freqVec_iff_curlFree {d : ℕ} {k : Fin d → ℤ} (hk : k ≠ 0)
    (v : EuclideanSpace ℂ (Fin d)) :
    v ∈ ℂ ∙ freqVec k ↔ ∀ i j : Fin d, (k i : ℂ) * v j = (k j : ℂ) * v i := by
  rw [Submodule.mem_span_singleton]
  refine ⟨fun ⟨c, hc⟩ i j ↦ by
      subst hc; simp only [PiLp.smul_apply, freqVec_apply, smul_eq_mul]; ring,
    fun hcurl ↦ ?_⟩
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hk
  have hi₀C : (k i₀ : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hi₀
  refine ⟨v i₀ / (k i₀ : ℂ), ?_⟩
  apply WithLp.ofLp_injective 2; ext j
  change v i₀ / (k i₀ : ℂ) * (k j : ℂ) = v j
  rw [div_mul_eq_mul_div, mul_comm (v i₀), ← hcurl i₀ j, mul_div_cancel_left₀ _ hi₀C]

/-- Equivalence between `continuumE 𝕜 d` and the Fourier curl-free and zero-mean conditions
`⟨E⟩ = 0` and `k_i Ê_j(k) = k_j Ê_i(k)` for all `k, i, j`. -/
theorem mem_continuumE_iff_curlFree {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    {E : ContinuumPeriodicL2Vec 𝕜 d} :
    E ∈ continuumE 𝕜 d ↔
      continuumVecAvg 𝕜 d E = 0 ∧
        ∀ (k : Fin d → ℤ) (i j : Fin d),
          (k i : ℂ) * vecFourierCoeff E k j = (k j : ℂ) * vecFourierCoeff E k i := by
  rw [mem_continuumE_iff]
  refine and_congr_right fun havg ↦ ⟨fun hspan k i j ↦ ?_, fun hcurl k ↦ ?_⟩
  · by_cases hk : k = 0
    · subst hk; simp
    · exact (mem_span_freqVec_iff_curlFree hk (vecFourierCoeff E k)).mp (hspan k) i j
  · by_cases hk : k = 0
    · subst hk
      rw [(vecFourierCoeff_zero_freq_eq_zero_iff E).mpr havg]
      exact Submodule.zero_mem _
    · exact (mem_span_freqVec_iff_curlFree hk (vecFourierCoeff E k)).mpr (hcurl k)

/-- The subspace `J` of mean-zero periodic divergence-free vector fields, satisfying `⟨J⟩ = 0` and
`⟪freqVec k, vecFourierCoeff J k⟫ = 0` for every frequency `k`. -/
def continuumJ (𝕜 : Type*) [RCLike 𝕜] (d : ℕ) : Submodule 𝕜 (ContinuumPeriodicL2Vec 𝕜 d) where
  carrier :=
    {J | continuumVecAvg 𝕜 d J = 0 ∧ ∀ k : Fin d → ℤ, ⟪freqVec k, vecFourierCoeff J k⟫_ℂ = 0}
  zero_mem' := ⟨map_zero _, fun _ ↦ by simp⟩
  add_mem' {a b} ha hb := ⟨by simp [ha.1, hb.1], fun k ↦ by
    rw [vecFourierCoeff_add, inner_add_right, ha.2 k, hb.2 k, add_zero]⟩
  smul_mem' c {a} ha := ⟨by simp [ha.1], fun k ↦ by
    rw [vecFourierCoeff_smul, inner_smul_right, ha.2 k, mul_zero]⟩

@[simp, grind =]
theorem mem_continuumJ_iff {𝕜 : Type*} [RCLike 𝕜] {d : ℕ} {J : ContinuumPeriodicL2Vec 𝕜 d} :
    J ∈ continuumJ 𝕜 d ↔
      continuumVecAvg 𝕜 d J = 0 ∧ ∀ k : Fin d → ℤ, ⟪freqVec k, vecFourierCoeff J k⟫_ℂ = 0 := by
  rfl

/-! ### 3. Fourier-Helmholtz Orthogonal Triple Decomposition and Infinite Dimension -/

theorem isClosed_continuumU (𝕜 : Type*) [RCLike 𝕜] (d : ℕ) :
    IsClosed (continuumU 𝕜 d : Set (ContinuumPeriodicL2Vec 𝕜 d)) :=
  isClosed_eq (continuumCellAvgOp 𝕜 d).continuous continuous_id

theorem isClosed_continuumE (𝕜 : Type*) [RCLike 𝕜] (d : ℕ) :
    IsClosed (continuumE 𝕜 d : Set (ContinuumPeriodicL2Vec 𝕜 d)) := by
  have heq : (continuumE 𝕜 d : Set (ContinuumPeriodicL2Vec 𝕜 d)) =
      {E | continuumVecAvg 𝕜 d E = 0} ∩
        ⋂ k : Fin d → ℤ, (fun E ↦ vecFourierCoeff E k) ⁻¹'
          ((ℂ ∙ freqVec k : Submodule ℂ (EuclideanSpace ℂ (Fin d))) : Set _) := by
    ext E; simp [mem_continuumE_iff]
  rw [heq]
  exact (isClosed_eq (continuumVecAvg 𝕜 d).continuous continuous_const).inter
    (isClosed_iInter fun k ↦
      (Submodule.isClosed_of_finiteDimensional _).preimage (continuous_vecFourierCoeff k))

theorem isClosed_continuumJ (𝕜 : Type*) [RCLike 𝕜] (d : ℕ) :
    IsClosed (continuumJ 𝕜 d : Set (ContinuumPeriodicL2Vec 𝕜 d)) := by
  have heq : (continuumJ 𝕜 d : Set (ContinuumPeriodicL2Vec 𝕜 d)) =
      {J | continuumVecAvg 𝕜 d J = 0} ∩
        ⋂ k : Fin d → ℤ, {J | ⟪freqVec k, vecFourierCoeff J k⟫_ℂ = 0} := by
    ext J; simp [mem_continuumJ_iff]
  rw [heq]
  exact (isClosed_eq (continuumVecAvg 𝕜 d).continuous continuous_const).inter
    (isClosed_iInter fun k ↦
      isClosed_eq (continuous_const.inner (continuous_vecFourierCoeff k)) continuous_const)

private theorem isOrtho_of_vecFourierCoeff {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    {A B : Submodule 𝕜 (ContinuumPeriodicL2Vec 𝕜 d)}
    (h : ∀ a ∈ A, ∀ b ∈ B, ∀ k : Fin d → ℤ, ⟪vecFourierCoeff a k, vecFourierCoeff b k⟫_ℂ = 0) :
    A ⟂ B := by
  rw [Submodule.isOrtho_iff_le]; intro a ha b hb; rw [← inner_eq_zero_symm]
  apply continuumToComplex_injective 𝕜; rw [map_zero]
  have hs := hasSum_inner_vecFourierCoeff a b
  have h0 : (fun k : Fin d → ℤ ↦ ⟪vecFourierCoeff a k, vecFourierCoeff b k⟫_ℂ) = 0 :=
    funext (h a ha b hb)
  rw [h0] at hs; exact hs.unique hasSum_zero

theorem isOrtho_continuumU_continuumE (𝕜 : Type*) [RCLike 𝕜] (d : ℕ) :
    continuumU 𝕜 d ⟂ continuumE 𝕜 d :=
  isOrtho_of_vecFourierCoeff fun U hU E hE k ↦ by
    by_cases hk : k = 0
    · subst hk; simp [(vecFourierCoeff_zero_freq_eq_zero_iff E).mpr hE.1]
    · simp [mem_continuumU_iff_vecFourierCoeff_eq_zero.mp hU k hk]

theorem isOrtho_continuumU_continuumJ (𝕜 : Type*) [RCLike 𝕜] (d : ℕ) :
    continuumU 𝕜 d ⟂ continuumJ 𝕜 d :=
  isOrtho_of_vecFourierCoeff fun U hU J hJ k ↦ by
    by_cases hk : k = 0
    · subst hk; simp [(vecFourierCoeff_zero_freq_eq_zero_iff J).mpr hJ.1]
    · simp [mem_continuumU_iff_vecFourierCoeff_eq_zero.mp hU k hk]

theorem isOrtho_continuumE_continuumJ (𝕜 : Type*) [RCLike 𝕜] (d : ℕ) :
    continuumE 𝕜 d ⟂ continuumJ 𝕜 d :=
  isOrtho_of_vecFourierCoeff fun E hE J hJ k ↦ by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hE.2 k)
    rw [← hc, inner_smul_left, hJ.2 k, mul_zero]

private theorem hasOrthogonalProjection_span_freqVec {d : ℕ} (k : Fin d → ℤ) :
    (ℂ ∙ freqVec k).HasOrthogonalProjection :=
  @Submodule.HasOrthogonalProjection.ofCompleteSpace ℂ (EuclideanSpace ℂ (Fin d)) _ _ _
    (ℂ ∙ freqVec k) (Submodule.isClosed_of_finiteDimensional _).completeSpace_coe

private theorem memℓp_coord_of_norm_le {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    (F : ContinuumPeriodicL2Vec 𝕜 d) (g : (Fin d → ℤ) → EuclideanSpace ℂ (Fin d))
    (hg : ∀ k, ‖g k‖ ≤ ‖vecFourierCoeff F k‖) (j : Fin d) : Memℓp (fun k ↦ g k j) 2 := by
  have htwo : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  rw [memℓp_gen_iff (by rw [htwo]; positivity)]
  have hdom : Summable fun k : Fin d → ℤ ↦
      ∑ i : Fin d, ‖UnitAddTorus.mFourierCoeff (continuumToComplexLp d (F i)) k‖ ^ (2 : ℝ) :=
    summable_sum fun i _ ↦ by
      have hi := (memℓp_gen_iff (by rw [htwo]; positivity)).mp
        (memℓp_mFourierCoeff (continuumToComplexLp d (F i)))
      exact hi.congr fun k ↦ by rw [htwo]
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) hdom
  rw [htwo, Real.rpow_two]
  refine (pow_le_pow_left₀ (norm_nonneg _) ((PiLp.norm_apply_le (g k) j).trans (hg k)) 2).trans ?_
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_le_sum fun i _ ↦ by rw [Real.rpow_two, vecFourierCoeff_apply]

private def conjVec {d : ℕ} (v : EuclideanSpace ℂ (Fin d)) : EuclideanSpace ℂ (Fin d) :=
  WithLp.toLp 2 fun j ↦ conj (v j)

private theorem conjVec_apply {d : ℕ} (v : EuclideanSpace ℂ (Fin d)) (j : Fin d) :
    conjVec v j = conj (v j) := by rfl

private theorem conjVec_sub {d : ℕ} (u v : EuclideanSpace ℂ (Fin d)) :
    conjVec (u - v) = conjVec u - conjVec v := by
  apply WithLp.ofLp_injective 2; ext j; simp [conjVec_apply]

private theorem conjVec_smul {d : ℕ} (c : ℂ) (v : EuclideanSpace ℂ (Fin d)) :
    conjVec (c • v) = conj c • conjVec v := by
  apply WithLp.ofLp_injective 2; ext j; simp [conjVec_apply]

private theorem conjVec_freqVec {d : ℕ} (k : Fin d → ℤ) : conjVec (freqVec k) = freqVec k := by
  apply WithLp.ofLp_injective 2; ext j; simp [conjVec_apply, freqVec_apply]

private theorem inner_conjVec {d : ℕ} (u v : EuclideanSpace ℂ (Fin d)) :
    ⟪conjVec u, conjVec v⟫_ℂ = conj ⟪u, v⟫_ℂ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [conjVec_apply, RCLike.inner_apply]

private theorem starProjection_span_freqVec_neg {d : ℕ} (k : Fin d → ℤ)
    (v : EuclideanSpace ℂ (Fin d)) :
    have := hasOrthogonalProjection_span_freqVec (-k)
    have := hasOrthogonalProjection_span_freqVec k
    (ℂ ∙ freqVec (-k)).starProjection (conjVec v) =
      conjVec ((ℂ ∙ freqVec k).starProjection v) := by
  have := hasOrthogonalProjection_span_freqVec (-k)
  have := hasOrthogonalProjection_span_freqVec k
  let u := (ℂ ∙ freqVec k).starProjection v
  have hu_mem : conjVec u ∈ ℂ ∙ freqVec (-k) := by
    obtain ⟨c, hc⟩ :=
      Submodule.mem_span_singleton.mp (Submodule.starProjection_apply_mem (ℂ ∙ freqVec k) v)
    rw [Submodule.mem_span_singleton]
    refine ⟨-conj c, ?_⟩
    change (-conj c) • freqVec (-k) = conjVec ((ℂ ∙ freqVec k).starProjection v)
    rw [← hc, conjVec_smul, conjVec_freqVec, freqVec_neg, smul_neg, neg_smul, neg_neg]
  have hw_orth : conjVec (v - u) ∈ (ℂ ∙ freqVec (-k))ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro w hw
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hw
    have ha' : conjVec w = (-conj a) • freqVec k := by
      rw [← ha, conjVec_smul, conjVec_freqVec, freqVec_neg, smul_neg, neg_smul]
    have hwu : ⟪conjVec w, v - u⟫_ℂ = 0 := by
      have hw' : conjVec w ∈ ℂ ∙ freqVec k := Submodule.mem_span_singleton.mpr ⟨-conj a, ha'.symm⟩
      exact (Submodule.mem_orthogonal _ _).mp
        (Submodule.sub_starProjection_mem_orthogonal (K := ℂ ∙ freqVec k) v) (conjVec w) hw'
    have hconjw : conjVec (conjVec w) = w := by
      apply WithLp.ofLp_injective 2; ext j; simp [conjVec_apply]
    calc
      ⟪w, conjVec (v - u)⟫_ℂ = ⟪conjVec (conjVec w), conjVec (v - u)⟫_ℂ := by rw [hconjw]
      _ = conj ⟪conjVec w, v - u⟫_ℂ := inner_conjVec _ _
      _ = 0 := by rw [hwu, map_zero]
  have hsum : conjVec v = conjVec u + conjVec (v - u) := by
    rw [conjVec_sub, add_sub_cancel]
  dsimp only
  conv_lhs => rw [hsum]
  rw [map_add, Submodule.starProjection_eq_self_iff.mpr hu_mem,
    (Submodule.starProjection_apply_eq_zero_iff (ℂ ∙ freqVec (-k))).mpr hw_orth, add_zero]

private def reconstructFromModes {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    (g : (Fin d → ℤ) → EuclideanSpace ℂ (Fin d)) (hg : ∀ j : Fin d, Memℓp (fun k ↦ g k j) 2)
    (hconj : (RCLike.I : 𝕜) = 0 → ∀ k : Fin d → ℤ, g (-k) = conjVec (g k)) :
    ContinuumPeriodicL2Vec 𝕜 d :=
  WithLp.toLp 2 fun j ↦
    (exists_lp_mFourierCoeff_eq (𝕜 := 𝕜) (fun k ↦ g k j) (hg j)
      (fun hI k ↦ congrArg (fun v : EuclideanSpace ℂ (Fin d) ↦ v j) (hconj hI k))).choose

private theorem vecFourierCoeff_reconstructFromModes {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    (g : (Fin d → ℤ) → EuclideanSpace ℂ (Fin d)) (hg : ∀ j : Fin d, Memℓp (fun k ↦ g k j) 2)
    (hconj : (RCLike.I : 𝕜) = 0 → ∀ k : Fin d → ℤ, g (-k) = conjVec (g k)) (k : Fin d → ℤ) :
    vecFourierCoeff (reconstructFromModes g hg hconj) k = g k := by
  apply WithLp.ofLp_injective 2; ext j
  exact (exists_lp_mFourierCoeff_eq (𝕜 := 𝕜) (fun k ↦ g k j) (hg j)
    (fun hI k ↦ congrArg (fun v : EuclideanSpace ℂ (Fin d) ↦ v j) (hconj hI k))).choose_spec k

/-- Every periodic `L²` vector field decomposes into
`continuumU 𝕜 d ⊔ continuumE 𝕜 d ⊔ continuumJ 𝕜 d`. -/
theorem continuumU_sup_continuumE_sup_continuumJ_eq_top (𝕜 : Type*) [RCLike 𝕜] (d : ℕ) :
    continuumU 𝕜 d ⊔ continuumE 𝕜 d ⊔ continuumJ 𝕜 d = ⊤ := by
  classical
  rw [eq_top_iff]; intro F _
  let projE : (Fin d → ℤ) → EuclideanSpace ℂ (Fin d) := fun k ↦
    if k = 0 then 0 else
      have := hasOrthogonalProjection_span_freqVec k
      (ℂ ∙ freqVec k).starProjection (vecFourierCoeff F k)
  let projJ : (Fin d → ℤ) → EuclideanSpace ℂ (Fin d) := fun k ↦
    if k = 0 then 0 else
      have := hasOrthogonalProjection_span_freqVec k
      vecFourierCoeff F k - (ℂ ∙ freqVec k).starProjection (vecFourierCoeff F k)
  have hnormE : ∀ k, ‖projE k‖ ≤ ‖vecFourierCoeff F k‖ := fun k ↦ by
    dsimp only [projE]; split_ifs
    · simp
    · have := hasOrthogonalProjection_span_freqVec k
      exact Submodule.norm_starProjection_apply_le _ _
  have hnormJ : ∀ k, ‖projJ k‖ ≤ ‖vecFourierCoeff F k‖ := fun k ↦ by
    dsimp only [projJ]; split_ifs
    · simp
    · have := hasOrthogonalProjection_span_freqVec k
      let u := (ℂ ∙ freqVec k).starProjection (vecFourierCoeff F k)
      let w := vecFourierCoeff F k - u
      have horth : ⟪u, w⟫_ℂ = 0 :=
        (Submodule.mem_orthogonal _ w).mp (Submodule.sub_starProjection_mem_orthogonal _)
          u (Submodule.starProjection_apply_mem _ _)
      have hpyth : ‖vecFourierCoeff F k‖ * ‖vecFourierCoeff F k‖ = ‖u‖ * ‖u‖ + ‖w‖ * ‖w‖ := by
        rw [← add_sub_cancel u (vecFourierCoeff F k),
          norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero u w horth]
      exact (mul_self_le_mul_self_iff (norm_nonneg _) (norm_nonneg _)).mpr
        (by linarith [mul_self_nonneg ‖u‖])
  have hconjE : (RCLike.I : 𝕜) = 0 → ∀ k : Fin d → ℤ, projE (-k) = conjVec (projE k) := by
    intro hI k
    dsimp only [projE]
    by_cases hk : k = 0
    · subst hk; simp only [neg_zero, ↓reduceIte]
      apply WithLp.ofLp_injective 2; ext j; simp [conjVec_apply]
    · have hnk : -k ≠ 0 := neg_ne_zero.mpr hk
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnk, ite_eq_right_iff.mpr fun h ↦ absurd h hk,
        vecFourierCoeff_neg_of_I_eq_zero hI F k]
      exact starProjection_span_freqVec_neg k (vecFourierCoeff F k)
  have hconjJ : (RCLike.I : 𝕜) = 0 → ∀ k : Fin d → ℤ, projJ (-k) = conjVec (projJ k) := by
    intro hI k
    dsimp only [projJ]
    by_cases hk : k = 0
    · subst hk; simp only [neg_zero, ↓reduceIte]
      apply WithLp.ofLp_injective 2; ext j; simp [conjVec_apply]
    · have hnk : -k ≠ 0 := neg_ne_zero.mpr hk
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnk, ite_eq_right_iff.mpr fun h ↦ absurd h hk,
        vecFourierCoeff_neg_of_I_eq_zero hI F k]
      have hcf : (WithLp.toLp 2 fun j ↦ conj (vecFourierCoeff F k j)) =
          conjVec (vecFourierCoeff F k) := rfl
      rw [hcf, starProjection_span_freqVec_neg k (vecFourierCoeff F k), ← conjVec_sub]
  let E_F : ContinuumPeriodicL2Vec 𝕜 d :=
    reconstructFromModes projE (memℓp_coord_of_norm_le F projE hnormE) hconjE
  let J_F : ContinuumPeriodicL2Vec 𝕜 d :=
    reconstructFromModes projJ (memℓp_coord_of_norm_le F projJ hnormJ) hconjJ
  have hEF : E_F ∈ continuumE 𝕜 d := by
    rw [mem_continuumE_iff, ← vecFourierCoeff_zero_freq_eq_zero_iff]
    refine ⟨by rw [vecFourierCoeff_reconstructFromModes]; simp [projE], fun k ↦ ?_⟩
    rw [vecFourierCoeff_reconstructFromModes]; dsimp only [projE]; split_ifs
    · exact Submodule.zero_mem _
    · have := hasOrthogonalProjection_span_freqVec k; exact Submodule.starProjection_apply_mem _ _
  have hJF : J_F ∈ continuumJ 𝕜 d := by
    rw [mem_continuumJ_iff, ← vecFourierCoeff_zero_freq_eq_zero_iff]
    refine ⟨by rw [vecFourierCoeff_reconstructFromModes]; simp [projJ], fun k ↦ ?_⟩
    rw [vecFourierCoeff_reconstructFromModes]; dsimp only [projJ]; split_ifs
    · simp
    · have := hasOrthogonalProjection_span_freqVec k
      exact (Submodule.mem_orthogonal _ _).mp
        (Submodule.sub_starProjection_mem_orthogonal (K := ℂ ∙ freqVec k) (vecFourierCoeff F k))
        (freqVec k) (Submodule.mem_span_singleton_self _)
  have hsum : continuumCellAvgOp 𝕜 d F + E_F + J_F = F := by
    apply ext_vecFourierCoeff fun k ↦ ?_
    rw [vecFourierCoeff_add, vecFourierCoeff_add, continuumCellAvgOp_apply,
      vecFourierCoeff_continuumConstVec, vecFourierCoeff_reconstructFromModes,
      vecFourierCoeff_reconstructFromModes]
    dsimp only [projE, projJ]; split_ifs with hk
    · subst hk; simp [vecFourierCoeff_zero_freq]
    · simp
  rw [← hsum]
  exact Submodule.add_mem_sup
    (Submodule.add_mem_sup (continuumCellAvgOp_mem_continuumU 𝕜 d F) hEF) hJF

/-- The continuum periodic Fourier-Helmholtz Hodge subspaces `(continuumU 𝕜 d, continuumE 𝕜 d,
continuumJ 𝕜 d)` form an orthogonal triple decomposition of `ContinuumPeriodicL2Vec 𝕜 d`. -/
theorem isOrthogonalTriple_continuum (𝕜 : Type*) [RCLike 𝕜] (d : ℕ) :
    IsOrthogonalTriple (continuumU 𝕜 d) (continuumE 𝕜 d) (continuumJ 𝕜 d) :=
  ⟨isClosed_continuumU 𝕜 d, isClosed_continuumE 𝕜 d, isClosed_continuumJ 𝕜 d,
    isOrtho_continuumU_continuumE 𝕜 d, isOrtho_continuumU_continuumJ 𝕜 d,
    isOrtho_continuumE_continuumJ 𝕜 d, continuumU_sup_continuumE_sup_continuumJ_eq_top 𝕜 d⟩

/-- The orthogonal projection onto `continuumU 𝕜 d` coincides with `continuumCellAvgOp 𝕜 d`. -/
@[simp, grind =]
theorem starProjection_continuumU (𝕜 : Type*) [RCLike 𝕜] (d : ℕ) :
    (continuumU 𝕜 d).starProjection = continuumCellAvgOp 𝕜 d := by
  ext1 F
  have hmemOrth : F - continuumCellAvgOp 𝕜 d F ∈ (continuumU 𝕜 d)ᗮ := by
    rw [Submodule.mem_orthogonal]; intro U hU
    have hU' : U = continuumConstVec 𝕜 d (continuumVecAvg 𝕜 d U) := (mem_continuumU_iff.mp hU).symm
    rw [inner_sub_right, sub_eq_zero, hU', inner_continuumConstVec_left,
      inner_continuumConstVec_left, continuumVecAvg_continuumCellAvgOp]
  conv_lhs => rw [(add_sub_cancel (continuumCellAvgOp 𝕜 d F) F).symm]
  rw [map_add, Submodule.starProjection_eq_self_iff.mpr (continuumCellAvgOp_mem_continuumU 𝕜 d F),
    (Submodule.starProjection_apply_eq_zero_iff (continuumU 𝕜 d)).mpr hmemOrth, add_zero]

/-- Subspace of all periodic divergence-free `L²` vector fields (`k · F̂(k) = 0` for all `k`). -/
def continuumDivFree (𝕜 : Type*) [RCLike 𝕜] (d : ℕ) : Submodule 𝕜 (ContinuumPeriodicL2Vec 𝕜 d) where
  carrier := {F | ∀ k : Fin d → ℤ, ⟪freqVec k, vecFourierCoeff F k⟫_ℂ = 0}
  zero_mem' _ := by simp
  add_mem' {a b} ha hb k := by rw [vecFourierCoeff_add, inner_add_right, ha k, hb k, add_zero]
  smul_mem' c {a} ha k := by rw [vecFourierCoeff_smul, inner_smul_right, ha k, mul_zero]

@[simp, grind =]
theorem mem_continuumDivFree_iff {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    {F : ContinuumPeriodicL2Vec 𝕜 d} :
    F ∈ continuumDivFree 𝕜 d ↔ ∀ k : Fin d → ℤ, ⟪freqVec k, vecFourierCoeff F k⟫_ℂ = 0 := by rfl

/-- Subspace of all periodic potential-gradient `L²` vector fields (`F̂(k) ∈ ℂ ∙ k` for
`k ≠ 0`). -/
def continuumPotentialGrad (𝕜 : Type*) [RCLike 𝕜] (d : ℕ) :
    Submodule 𝕜 (ContinuumPeriodicL2Vec 𝕜 d) where
  carrier := {F | ∀ k : Fin d → ℤ, k ≠ 0 → vecFourierCoeff F k ∈ ℂ ∙ freqVec k}
  zero_mem' _ _ := by simp
  add_mem' {a b} ha hb k hk := by
    rw [vecFourierCoeff_add]; exact Submodule.add_mem _ (ha k hk) (hb k hk)
  smul_mem' c {a} ha k hk := by
    rw [vecFourierCoeff_smul]
    exact Submodule.smul_mem _ (continuumToComplex 𝕜 c) (ha k hk)

@[simp, grind =]
theorem mem_continuumPotentialGrad_iff {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    {F : ContinuumPeriodicL2Vec 𝕜 d} :
    F ∈ continuumPotentialGrad 𝕜 d ↔
      ∀ k : Fin d → ℤ, k ≠ 0 → vecFourierCoeff F k ∈ ℂ ∙ freqVec k := by rfl

/-- `continuumU 𝕜 d ⊔ continuumJ 𝕜 d` equals the space of all periodic divergence-free
fields. -/
theorem continuumU_sup_continuumJ_eq_continuumDivFree (𝕜 : Type*) [RCLike 𝕜] (d : ℕ) :
    continuumU 𝕜 d ⊔ continuumJ 𝕜 d = continuumDivFree 𝕜 d := by
  have hle : continuumU 𝕜 d ⊔ continuumJ 𝕜 d ≤ continuumDivFree 𝕜 d :=
    sup_le (fun U hU k ↦ by
      by_cases hk : k = 0
      · subst hk; simp
      · simp [mem_continuumU_iff_vecFourierCoeff_eq_zero.mp hU k hk]) fun _ hJ k ↦ hJ.2 k
  refine le_antisymm hle fun F hF ↦ ?_
  have htop : F ∈ continuumU 𝕜 d ⊔ continuumJ 𝕜 d ⊔ continuumE 𝕜 d := by
    rw [(isOrthogonalTriple_continuum 𝕜 d).swap23.sup_eq_top]; trivial
  obtain ⟨UJ, hUJ, E, hE, rfl⟩ := Submodule.mem_sup.mp htop
  have hE0 : E = 0 := ext_vecFourierCoeff fun k ↦ by
    rw [vecFourierCoeff_zero]
    refine Submodule.disjoint_def.mp (Submodule.orthogonal_disjoint (ℂ ∙ freqVec k)) _ (hE.2 k) ?_
    rw [Submodule.mem_orthogonal]; intro w hw
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
    have hk := hF k
    rw [vecFourierCoeff_add, inner_add_right, hle hUJ k, zero_add] at hk
    rw [inner_smul_left, hk, mul_zero]
  simpa only [hE0, add_zero] using hUJ

/-- Membership characterization of `continuumU 𝕜 d ⊔ continuumJ 𝕜 d` as periodic divergence-free
vector fields. -/
theorem mem_continuumU_sup_continuumJ_iff {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    {F : ContinuumPeriodicL2Vec 𝕜 d} :
    F ∈ continuumU 𝕜 d ⊔ continuumJ 𝕜 d ↔
      ∀ k : Fin d → ℤ, ⟪freqVec k, vecFourierCoeff F k⟫_ℂ = 0 := by
  rw [continuumU_sup_continuumJ_eq_continuumDivFree, mem_continuumDivFree_iff]

/-- `continuumU 𝕜 d ⊔ continuumE 𝕜 d` equals the space of all periodic potential-gradient
fields. -/
theorem continuumU_sup_continuumE_eq_continuumPotentialGrad (𝕜 : Type*) [RCLike 𝕜] (d : ℕ) :
    continuumU 𝕜 d ⊔ continuumE 𝕜 d = continuumPotentialGrad 𝕜 d := by
  have hle : continuumU 𝕜 d ⊔ continuumE 𝕜 d ≤ continuumPotentialGrad 𝕜 d :=
    sup_le (fun U hU k hk ↦ by
      rw [mem_continuumU_iff_vecFourierCoeff_eq_zero.mp hU k hk]; exact Submodule.zero_mem _)
      fun _ hE k _ ↦ hE.2 k
  refine le_antisymm hle fun F hF ↦ ?_
  have htop : F ∈ continuumU 𝕜 d ⊔ continuumE 𝕜 d ⊔ continuumJ 𝕜 d := by
    rw [continuumU_sup_continuumE_sup_continuumJ_eq_top]; trivial
  obtain ⟨UE, hUE, J, hJ, rfl⟩ := Submodule.mem_sup.mp htop
  have hJ0 : J = 0 := ext_vecFourierCoeff fun k ↦ by
    rw [vecFourierCoeff_zero]
    by_cases hk : k = 0
    · subst hk; rw [(vecFourierCoeff_zero_freq_eq_zero_iff J).mpr hJ.1]
    · have hspan : vecFourierCoeff J k ∈ ℂ ∙ freqVec k := by
        have heq : vecFourierCoeff J k = vecFourierCoeff (UE + J) k - vecFourierCoeff UE k := by
          rw [vecFourierCoeff_add, add_sub_cancel_left]
        rw [heq]; exact Submodule.sub_mem _ (hF k hk) (hle hUE k hk)
      refine Submodule.disjoint_def.mp (Submodule.orthogonal_disjoint (ℂ ∙ freqVec k))
        _ hspan ?_
      rw [Submodule.mem_orthogonal]; intro w hw
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
      rw [inner_smul_left, hJ.2 k, mul_zero]
  simpa only [hJ0, add_zero] using hUE

/-- Membership characterization of `continuumU 𝕜 d ⊔ continuumE 𝕜 d` as periodic potential-gradient
vector fields. -/
theorem mem_continuumU_sup_continuumE_iff {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    {F : ContinuumPeriodicL2Vec 𝕜 d} :
    F ∈ continuumU 𝕜 d ⊔ continuumE 𝕜 d ↔
      ∀ k : Fin d → ℤ, k ≠ 0 → vecFourierCoeff F k ∈ ℂ ∙ freqVec k := by
  rw [continuumU_sup_continuumE_eq_continuumPotentialGrad, mem_continuumPotentialGrad_iff]

private def rawModeVec (𝕜 : Type*) [RCLike 𝕜] {d : ℕ} (i : Fin d) (k : Fin d → ℤ) :
    ContinuumPeriodicL2Vec 𝕜 d :=
  WithLp.toLp 2 (Pi.single i (continuumFromComplexLp 𝕜 d (torusFourierLp (d := d) k)))

private theorem vecFourierCoeff_rawModeVec {𝕜 : Type*} [RCLike 𝕜] {d : ℕ} (i : Fin d)
    (k₀ k : Fin d → ℤ) :
    vecFourierCoeff (rawModeVec 𝕜 i k₀) k =
      (if (RCLike.I : 𝕜) = 0 then
        (2 : ℂ)⁻¹ * ((if k = k₀ then 1 else 0) + (if k = -k₀ then 1 else 0))
      else if k = k₀ then 1 else 0) • EuclideanSpace.single i (1 : ℂ) := by
  classical
  apply WithLp.ofLp_injective 2; ext j
  change UnitAddTorus.mFourierCoeff (continuumToComplexLp d
      ((Pi.single i (continuumFromComplexLp 𝕜 d (torusFourierLp (d := d) k₀)) : Fin d → _) j)) k =
    _
  by_cases hji : j = i
  · subst hji
    rw [Pi.single_eq_same, mFourierCoeff_continuumFromComplexLp_torusFourierLp]
    split_ifs <;> simp [EuclideanSpace.single]
  · rw [Pi.single_eq_of_ne hji, map_zero, TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
    split_ifs <;> simp [EuclideanSpace.single, hji]

private theorem not_finiteDimensional_of_axisModeMem {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    {S : Submodule 𝕜 (ContinuumPeriodicL2Vec 𝕜 d)} (iAxis iDir : Fin d)
    (hmem : ∀ n : ℕ+, rawModeVec 𝕜 iDir (Pi.single iAxis (n : ℤ)) ∈ S) :
    ¬ FiniteDimensional 𝕜 ↥S := by
  intro _
  let kSeq : ℕ+ → (Fin d → ℤ) := fun n ↦ Pi.single iAxis (n : ℤ)
  have hk_pos : ∀ n : ℕ+, (kSeq n iAxis) > 0 := fun n ↦ by
    simp [kSeq, Pi.single_eq_same, n.pos]
  have hmode_disj : ∀ m n : ℕ+, m ≠ n →
      ∀ k : Fin d → ℤ, ¬ ((k = kSeq m ∨ k = -kSeq m) ∧ (k = kSeq n ∨ k = -kSeq n)) := by
    intro m n hmn k ⟨hm, hn⟩
    have hm' : |k iAxis| = (m : ℤ) := by
      rcases hm with rfl | rfl <;> simp [kSeq, Pi.single_eq_same]
    have hn' : |k iAxis| = (n : ℤ) := by
      rcases hn with rfl | rfl <;> simp [kSeq, Pi.single_eq_same]
    have hmnZ : (m : ℤ) = (n : ℤ) := hm'.symm.trans hn'
    exact hmn (Subtype.ext (Int.ofNat.inj hmnZ))
  have hraw_ne : ∀ n : ℕ+, rawModeVec 𝕜 iDir (kSeq n) ≠ 0 := fun n h0 ↦ by
    have hv := congrArg (fun F ↦ vecFourierCoeff F (kSeq n) iDir) h0
    rw [vecFourierCoeff_rawModeVec, vecFourierCoeff_zero] at hv
    have hneq : kSeq n ≠ -kSeq n := fun h ↦ by
      have h' := congr_fun h iAxis
      simp only [Pi.neg_apply] at h'
      linarith [hk_pos n]
    simp only [PiLp.smul_apply, smul_eq_mul, EuclideanSpace.single, PiLp.single_apply,
      PiLp.zero_apply] at hv
    split_ifs at hv with hI
    · simp at hv
    · norm_num at hv
  let fam : ℕ+ → ↥S := fun n ↦
    ⟨(‖rawModeVec 𝕜 iDir (kSeq n)‖⁻¹ : 𝕜) • rawModeVec 𝕜 iDir (kSeq n),
      S.smul_mem _ (hmem n)⟩
  have horth : Orthonormal 𝕜 fam := by
    rw [orthonormal_iff_ite]; intro m n
    by_cases hmn : m = n
    · subst hmn; rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      have hnorm : ‖rawModeVec 𝕜 iDir (kSeq m)‖ ≠ 0 := norm_ne_zero_iff.mpr (hraw_ne m)
      change ⟪(‖rawModeVec 𝕜 iDir (kSeq m)‖⁻¹ : 𝕜) • rawModeVec 𝕜 iDir (kSeq m),
          (‖rawModeVec 𝕜 iDir (kSeq m)‖⁻¹ : 𝕜) • rawModeVec 𝕜 iDir (kSeq m)⟫_𝕜 = 1
      rw [inner_smul_left, inner_smul_right, map_inv₀, RCLike.conj_ofReal,
        inner_self_eq_norm_sq_to_K]
      rw [← RCLike.ofReal_inv, ← RCLike.ofReal_pow, ← RCLike.ofReal_mul, ← RCLike.ofReal_mul]
      have hreal : (‖rawModeVec 𝕜 iDir (kSeq m)‖⁻¹ *
          (‖rawModeVec 𝕜 iDir (kSeq m)‖⁻¹ * ‖rawModeVec 𝕜 iDir (kSeq m)‖ ^ 2) : ℝ) = 1 := by
        field_simp [hnorm]
      rw [hreal, RCLike.ofReal_one]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hmn]
      change ⟪(‖rawModeVec 𝕜 iDir (kSeq m)‖⁻¹ : 𝕜) • rawModeVec 𝕜 iDir (kSeq m),
          (‖rawModeVec 𝕜 iDir (kSeq n)‖⁻¹ : 𝕜) • rawModeVec 𝕜 iDir (kSeq n)⟫_𝕜 = 0
      rw [inner_smul_left, inner_smul_right]
      have hzero : ⟪rawModeVec 𝕜 iDir (kSeq m), rawModeVec 𝕜 iDir (kSeq n)⟫_𝕜 = 0 := by
        apply continuumToComplex_injective 𝕜; rw [map_zero]
        have hs := hasSum_inner_vecFourierCoeff
          (rawModeVec 𝕜 iDir (kSeq m)) (rawModeVec 𝕜 iDir (kSeq n))
        have h0 : (fun k : Fin d → ℤ ↦
            ⟪vecFourierCoeff (rawModeVec 𝕜 iDir (kSeq m)) k,
              vecFourierCoeff (rawModeVec 𝕜 iDir (kSeq n)) k⟫_ℂ) = 0 := by
          ext k
          by_cases hkm : k = kSeq m ∨ k = -kSeq m
          · have hkn : ¬ (k = kSeq n ∨ k = -kSeq n) := fun h ↦ hmode_disj m n hmn k ⟨hkm, h⟩
            push Not at hkn
            have hv0 : vecFourierCoeff (rawModeVec 𝕜 iDir (kSeq n)) k = 0 := by
              rw [vecFourierCoeff_rawModeVec, ite_eq_right_iff.mpr fun h ↦ absurd h hkn.1,
                ite_eq_right_iff.mpr fun h ↦ absurd h hkn.2]
              split_ifs <;> simp
            simp [hv0]
          · push Not at hkm
            have hv0 : vecFourierCoeff (rawModeVec 𝕜 iDir (kSeq m)) k = 0 := by
              rw [vecFourierCoeff_rawModeVec, ite_eq_right_iff.mpr fun h ↦ absurd h hkm.1,
                ite_eq_right_iff.mpr fun h ↦ absurd h hkm.2]
              split_ifs <;> simp
            simp [hv0]
        rw [h0] at hs; exact hs.unique hasSum_zero
      rw [hzero, mul_zero, mul_zero]
  have : Finite ℕ+ := horth.linearIndependent.finite
  exact not_finite ℕ+

/-- For `1 ≤ d` (in particular for `d = 2` and `d = 3`), the potential-gradient subspace
`continuumE 𝕜 d` is infinite-dimensional. -/
theorem not_finiteDimensional_continuumE (𝕜 : Type*) [RCLike 𝕜] {d : ℕ} (hd : 1 ≤ d) :
    ¬ FiniteDimensional 𝕜 ↥(continuumE 𝕜 d) := by
  let i₀ : Fin d := ⟨0, by omega⟩
  refine not_finiteDimensional_of_axisModeMem i₀ i₀ fun n ↦ ?_
  let k₀ : Fin d → ℤ := Pi.single i₀ (n : ℤ)
  have hk_ne : k₀ ≠ 0 := fun h0 ↦ n.ne_zero (by simpa [k₀] using congr_fun h0 i₀)
  have hnk_ne : -k₀ ≠ 0 := neg_ne_zero.mpr hk_ne
  rw [mem_continuumE_iff, ← vecFourierCoeff_zero_freq_eq_zero_iff]
  refine ⟨by
      rw [vecFourierCoeff_rawModeVec, ite_eq_right_iff.mpr fun h ↦ absurd h hk_ne.symm,
        ite_eq_right_iff.mpr fun h ↦ absurd h hnk_ne.symm]
      split_ifs <;> simp,
    fun k ↦ ?_⟩
  rw [vecFourierCoeff_rawModeVec]
  by_cases hk : k = k₀ ∨ k = -k₀
  · suffices h : EuclideanSpace.single i₀ (1 : ℂ) ∈ ℂ ∙ freqVec k from Submodule.smul_mem _ _ h
    rw [Submodule.mem_span_singleton]
    have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.ne_zero
    rcases hk with rfl | rfl
    · refine ⟨(n : ℂ)⁻¹, WithLp.ofLp_injective 2 <| funext fun j ↦ ?_⟩
      change (n : ℂ)⁻¹ * (((Pi.single i₀ (n : ℤ) : Fin d → ℤ) j : ℤ) : ℂ) =
        EuclideanSpace.single i₀ (1 : ℂ) j
      by_cases hji : j = i₀
      · subst hji; simp [hn0]
      · simp [hji]
    · refine ⟨-((n : ℂ)⁻¹), WithLp.ofLp_injective 2 <| funext fun j ↦ ?_⟩
      change -((n : ℂ)⁻¹) * (((-Pi.single i₀ (n : ℤ) : Fin d → ℤ) j : ℤ) : ℂ) =
        EuclideanSpace.single i₀ (1 : ℂ) j
      by_cases hji : j = i₀
      · subst hji; simp [hn0]
      · simp [hji]
  · push Not at hk
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk.1, ite_eq_right_iff.mpr fun h ↦ absurd h hk.2]
    split_ifs <;> simp

/-- For `2 ≤ d` (in particular for `d = 2` and `d = 3`), the divergence-free subspace
`continuumJ 𝕜 d` is infinite-dimensional. -/
theorem not_finiteDimensional_continuumJ (𝕜 : Type*) [RCLike 𝕜] {d : ℕ} (hd : 2 ≤ d) :
    ¬ FiniteDimensional 𝕜 ↥(continuumJ 𝕜 d) := by
  let i₀ : Fin d := ⟨0, by omega⟩
  let i₁ : Fin d := ⟨1, by omega⟩
  have hi₁₀ : i₁ ≠ i₀ := fun h ↦ by have := congrArg Fin.val h; simp [i₀, i₁] at this
  refine not_finiteDimensional_of_axisModeMem i₀ i₁ fun n ↦ ?_
  let k₀ : Fin d → ℤ := Pi.single i₀ (n : ℤ)
  have hk_ne : k₀ ≠ 0 := fun h0 ↦ n.ne_zero (by simpa [k₀] using congr_fun h0 i₀)
  have hnk_ne : -k₀ ≠ 0 := neg_ne_zero.mpr hk_ne
  rw [mem_continuumJ_iff, ← vecFourierCoeff_zero_freq_eq_zero_iff]
  refine ⟨by
      rw [vecFourierCoeff_rawModeVec, ite_eq_right_iff.mpr fun h ↦ absurd h hk_ne.symm,
        ite_eq_right_iff.mpr fun h ↦ absurd h hnk_ne.symm]
      split_ifs <;> simp,
    fun k ↦ ?_⟩
  rw [vecFourierCoeff_rawModeVec, inner_smul_right, EuclideanSpace.inner_single_right]
  by_cases hk : k = k₀ ∨ k = -k₀
  · rcases hk with rfl | rfl <;> simp [k₀, freqVec_apply, Pi.single_eq_of_ne hi₁₀]
  · push Not at hk
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk.1, ite_eq_right_iff.mpr fun h ↦ absurd h hk.2]
    split_ifs <;> simp

/-! ### 4. Continuum Conductivity Z-Problem and Effective Constitutive Relation -/

/-- Any field in `continuumE 𝕜 d ⊔ continuumJ 𝕜 d` has zero cell average. -/
theorem continuumVecAvg_eq_zero_of_mem_sup {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    {G : ContinuumPeriodicL2Vec 𝕜 d} (hG : G ∈ continuumE 𝕜 d ⊔ continuumJ 𝕜 d) :
    continuumVecAvg 𝕜 d G = 0 :=
  (sup_le (fun _ hE ↦ hE.1) (fun _ hJ ↦ hJ.1) :
    continuumE 𝕜 d ⊔ continuumJ 𝕜 d ≤ LinearMap.ker (continuumVecAvg 𝕜 d).toLinearMap) hG

/-- Adding a mean-zero fluctuation `G ∈ continuumE 𝕜 d ⊔ continuumJ 𝕜 d` to a uniform field
`U₀ ∈ continuumU 𝕜 d` preserves its cell average `⟨U₀ + G⟩ = U₀`. -/
theorem continuumVecAvg_add_of_mem {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    {U₀ G : ContinuumPeriodicL2Vec 𝕜 d}
    (hU₀ : U₀ ∈ continuumU 𝕜 d) (hG : G ∈ continuumE 𝕜 d ⊔ continuumJ 𝕜 d) :
    continuumCellAvgOp 𝕜 d (U₀ + G) = U₀ := by
  rw [map_add, mem_continuumU_iff.mp hU₀, continuumCellAvgOp_apply,
    continuumVecAvg_eq_zero_of_mem_sup hG, map_zero, add_zero]

@[grind =]
theorem continuumCellAvgOp_add_of_mem_continuumE {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    (E₀ : ↥(continuumU 𝕜 d)) (E : ↥(continuumE 𝕜 d)) :
    continuumCellAvgOp 𝕜 d ((E₀ : ContinuumPeriodicL2Vec 𝕜 d) + E) = E₀ :=
  continuumVecAvg_add_of_mem E₀.2 (Submodule.mem_sup_left E.2)

@[grind =]
theorem continuumCellAvgOp_add_of_mem_continuumJ {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    (J₀ : ↥(continuumU 𝕜 d)) (J : ↥(continuumJ 𝕜 d)) :
    continuumCellAvgOp 𝕜 d ((J₀ : ContinuumPeriodicL2Vec 𝕜 d) + J) = J₀ :=
  continuumVecAvg_add_of_mem J₀.2 (Submodule.mem_sup_right J.2)

@[simp, grind =]
theorem continuumVecAvg_add_mem_continuumE {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    (E₀ : ↥(continuumU 𝕜 d)) (E : ↥(continuumE 𝕜 d)) :
    continuumVecAvg 𝕜 d ((E₀ : ContinuumPeriodicL2Vec 𝕜 d) + E) = continuumVecAvg 𝕜 d E₀ := by
  rw [map_add, E.2.1, add_zero]

@[simp, grind =]
theorem continuumVecAvg_add_mem_continuumJ {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    (J₀ : ↥(continuumU 𝕜 d)) (J : ↥(continuumJ 𝕜 d)) :
    continuumVecAvg 𝕜 d ((J₀ : ContinuumPeriodicL2Vec 𝕜 d) + J) = continuumVecAvg 𝕜 d J₀ := by
  rw [map_add, J.2.1, add_zero]

/-- Equivalence between `IsEffectiveOp` for the continuum periodic conductivity `Z`-problem and the
cell-average effective constitutive relation `⟨J₀ + J⟩ = σ_* ⟨E₀ + E⟩` across all Ohm's-law
solutions `J₀ + J = σ (E₀ + E)`. -/
theorem isEffectiveOp_continuum_iff {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    (σ : ContinuumPeriodicL2Vec 𝕜 d →L[𝕜] ContinuumPeriodicL2Vec 𝕜 d)
    (σ_star : ↥(continuumU 𝕜 d) →L[𝕜] ↥(continuumU 𝕜 d)) :
    IsEffectiveOp (isOrthogonalTriple_continuum 𝕜 d) σ σ_star ↔
      ∀ (E₀ J₀ : ↥(continuumU 𝕜 d)) (E : ↥(continuumE 𝕜 d)) (J : ↥(continuumJ 𝕜 d)),
        (J₀ : ContinuumPeriodicL2Vec 𝕜 d) + J = σ ((E₀ : ContinuumPeriodicL2Vec 𝕜 d) + E) →
          continuumCellAvgOp 𝕜 d ((J₀ : ContinuumPeriodicL2Vec 𝕜 d) + J) =
            (σ_star ⟨continuumCellAvgOp 𝕜 d ((E₀ : ContinuumPeriodicL2Vec 𝕜 d) + E),
              continuumCellAvgOp_mem_continuumU 𝕜 d _⟩ : ContinuumPeriodicL2Vec 𝕜 d) := by
  rw [isEffectiveOp_iff]
  refine forall₄_congr fun E₀ J₀ E J ↦ ?_
  rw [isZSolution_iff]
  refine imp_congr_right fun _ ↦ ?_
  have hE : (⟨continuumCellAvgOp 𝕜 d ((E₀ : ContinuumPeriodicL2Vec 𝕜 d) + E),
      continuumCellAvgOp_mem_continuumU 𝕜 d _⟩ : ↥(continuumU 𝕜 d)) = E₀ :=
    Subtype.ext (continuumCellAvgOp_add_of_mem_continuumE E₀ E)
  rw [continuumCellAvgOp_add_of_mem_continuumJ J₀ J, hE, Subtype.ext_iff]

/-- Total-field formulation of the continuum effective constitutive relation over periodic
potential-gradient fields `E_tot ∈ U ⊕⊥ E` and divergence-free fields `J_tot ∈ U ⊕⊥ J` related by
Ohm's law `J_tot = σ E_tot`. -/
theorem isEffectiveOp_continuum_iff_sup {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    (σ : ContinuumPeriodicL2Vec 𝕜 d →L[𝕜] ContinuumPeriodicL2Vec 𝕜 d)
    (σ_star : ↥(continuumU 𝕜 d) →L[𝕜] ↥(continuumU 𝕜 d)) :
    IsEffectiveOp (isOrthogonalTriple_continuum 𝕜 d) σ σ_star ↔
      ∀ (E_tot J_tot : ContinuumPeriodicL2Vec 𝕜 d),
        E_tot ∈ continuumU 𝕜 d ⊔ continuumE 𝕜 d →
        J_tot ∈ continuumU 𝕜 d ⊔ continuumJ 𝕜 d →
        J_tot = σ E_tot →
          continuumCellAvgOp 𝕜 d J_tot =
            (σ_star ⟨continuumCellAvgOp 𝕜 d E_tot,
              continuumCellAvgOp_mem_continuumU 𝕜 d E_tot⟩ : ContinuumPeriodicL2Vec 𝕜 d) := by
  rw [isEffectiveOp_continuum_iff]
  refine ⟨fun h E_tot J_tot hE_tot hJ_tot hOhm ↦ ?_,
    fun h E₀ J₀ E J hOhm ↦
      h _ _ (Submodule.add_mem_sup E₀.2 E.2) (Submodule.add_mem_sup J₀.2 J.2) hOhm⟩
  obtain ⟨E₀, hE₀, E, hE, rfl⟩ := Submodule.mem_sup.mp hE_tot
  obtain ⟨J₀, hJ₀, J, hJ, rfl⟩ := Submodule.mem_sup.mp hJ_tot
  exact h ⟨E₀, hE₀⟩ ⟨J₀, hJ₀⟩ ⟨E, hE⟩ ⟨J, hJ⟩ hOhm

end Papers.arxiv_2210_05761
