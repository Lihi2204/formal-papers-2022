module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad A. Nazari, Gonzalo Seco-Granados,
   Pontus Johannisson, Henk Wymeersch, "MmWave 6D Radio Localization with a Snapshot Observation
   from a Single BS", arXiv:2204.05189 (v2), https://arxiv.org/abs/2204.05189. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_05189.GeometryModel
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import TauCeti.Analysis.SpecialFunctions.Complex.Arg

import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Partial Derivatives of AoAs, AoDs, and ToAs and the Localization Jacobian

Formalizes Appendix A (Eqs. (33)–(38)) and the channel-to-localization Jacobian matrix `Υ` of
Section V-B (Eqs. (25)–(26)) from Mohammad A. Nazari, Gonzalo Seco-Granados, Pontus Johannisson,
and Henk Wymeersch, *MmWave 6D Radio Localization with a Snapshot Observation from a Single BS*
(`arXiv:2204.05189v2`), proved in Lean with standard Lean axioms.

## Main declarations

* `auxUnitA`, `auxUnitD`, `stdBasisVec`, `matCol`: auxiliary unit direction vectors, standard
  basis vectors, and matrix columns (Eq. (33)) with Eqs. (35a–b) reformulating `aoaAz`, `aoaEl`,
  `aodAz`, `aodEl`.
* `hasFDerivAt_dotProduct_transpose_mulVec`, `hasFDerivAt_inner_right`, `hasFDerivAt_arccos_comp`,
  `hasFDerivAt_arctan2_comp`, `hasFDerivAt_unitNormalize_sub`, `hasFDerivAt_norm_sub`: the six
  core Fréchet derivative identities (Eqs. (34a–f)).
* `aoaElMat`, `aoaAzMat`, `dAoaElDRUE`, `dAoaAzDRUE`, `hasFDerivAt_aoaElMat_R`,
  `hasFDerivAt_aoaAzMat_R`: ambient matrix-valued AoA extensions and derivatives w.r.t. `R_UE`
  (Eqs. (36a–b)).
* `gradElU`, `gradAzU`, and partial Fréchet derivatives w.r.t. `p_UE`, `p_n`, and `b`
  (Eqs. (37)–(38), Appendices A-5, A-6, A-7).
* `ChanIdx`, `LocIdx`, `chanIdxEquiv`, `locIdxEquiv`, `chanMap`, `localizationJacobian`,
  `hasFDerivAt_chanMap`: the `5(M+1) × (3(M+1)+10)` Jacobian matrix `Υ` and total `HasFDerivAt`
  theorem on non-singular localization configurations.
-/

@[expose] public section

namespace Papers.arxiv_2204_05189

open scoped Real Matrix InnerProductSpace Matrix.Norms.Frobenius

/-! ### 1. Auxiliary Variables and Reformulation of AoAs and AoDs (Appendix A-1, A-3) -/

section AuxiliaryVariables

/-- Auxiliary unit direction vector `u_{A,m}` from UE to BS (`m = 0`) or IP (`m = m'.succ`). -/
noncomputable def auxUnitA {M : ℕ} (pBS pUE : EuclideanSpace ℝ (Fin 3))
    (pIP : Fin M → EuclideanSpace ℝ (Fin 3)) (m : Fin (M + 1)) : EuclideanSpace ℝ (Fin 3) :=
  unitNormalize (pathArrivalTarget pBS pIP m - pUE)

theorem auxUnitA_def {M : ℕ} (pBS pUE : EuclideanSpace ℝ (Fin 3))
    (pIP : Fin M → EuclideanSpace ℝ (Fin 3)) (m : Fin (M + 1)) :
    auxUnitA pBS pUE pIP m = unitNormalize (pathArrivalTarget pBS pIP m - pUE) := rfl

@[simp] theorem auxUnitA_zero {M : ℕ} (pBS pUE : EuclideanSpace ℝ (Fin 3))
    (pIP : Fin M → EuclideanSpace ℝ (Fin 3)) :
    auxUnitA pBS pUE pIP 0 = unitNormalize (pBS - pUE) := rfl

@[simp] theorem auxUnitA_succ {M : ℕ} (pBS pUE : EuclideanSpace ℝ (Fin 3))
    (pIP : Fin M → EuclideanSpace ℝ (Fin 3)) (m : Fin M) :
    auxUnitA pBS pUE pIP m.succ = unitNormalize (pIP m - pUE) := rfl

/-- Auxiliary unit direction vector `u_{D,m}` from BS to UE (`m = 0`) or IP (`m = m'.succ`). -/
noncomputable def auxUnitD {M : ℕ} (pBS pUE : EuclideanSpace ℝ (Fin 3))
    (pIP : Fin M → EuclideanSpace ℝ (Fin 3)) (m : Fin (M + 1)) : EuclideanSpace ℝ (Fin 3) :=
  unitNormalize (pathDepartureTarget pUE pIP m - pBS)

theorem auxUnitD_def {M : ℕ} (pBS pUE : EuclideanSpace ℝ (Fin 3))
    (pIP : Fin M → EuclideanSpace ℝ (Fin 3)) (m : Fin (M + 1)) :
    auxUnitD pBS pUE pIP m = unitNormalize (pathDepartureTarget pUE pIP m - pBS) := rfl

@[simp] theorem auxUnitD_zero {M : ℕ} (pBS pUE : EuclideanSpace ℝ (Fin 3))
    (pIP : Fin M → EuclideanSpace ℝ (Fin 3)) :
    auxUnitD pBS pUE pIP 0 = unitNormalize (pUE - pBS) := rfl

@[simp] theorem auxUnitD_succ {M : ℕ} (pBS pUE : EuclideanSpace ℝ (Fin 3))
    (pIP : Fin M → EuclideanSpace ℝ (Fin 3)) (m : Fin M) :
    auxUnitD pBS pUE pIP m.succ = unitNormalize (pIP m - pBS) := rfl

/-- Standard basis vector `u_i` (`i : Fin 3`) in `EuclideanSpace ℝ (Fin 3)`. -/
def stdBasisVec (i : Fin 3) : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (Pi.single i 1)

theorem stdBasisVec_def (i : Fin 3) : stdBasisVec i = WithLp.toLp 2 (Pi.single i 1) := rfl

@[simp, grind =] theorem stdBasisVec_apply (i j : Fin 3) :
    stdBasisVec i j = (Pi.single i 1 : Fin 3 → ℝ) j := rfl

/-- The `i`-th column of a `3 × 3` real matrix `R` as a vector in `EuclideanSpace ℝ (Fin 3)`. -/
def matCol (R : Matrix (Fin 3) (Fin 3) ℝ) (i : Fin 3) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (fun j ↦ R j i)

theorem matCol_def (R : Matrix (Fin 3) (Fin 3) ℝ) (i : Fin 3) :
    matCol R i = WithLp.toLp 2 (fun j ↦ R j i) := rfl

@[simp, grind =] theorem matCol_apply (R : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    matCol R i j = R j i := rfl

/-- Matrix-column identity `R u_i = r_i`. -/
theorem toLp_mulVec_stdBasisVec (R : Matrix (Fin 3) (Fin 3) ℝ) (i : Fin 3) :
    WithLp.toLp 2 (R *ᵥ (stdBasisVec i).ofLp) = matCol R i := by
  ext j; simp [Matrix.mulVec, dotProduct, stdBasisVec_apply, Pi.single_apply]

/-- Transpose-multiplication entry identity `(Rᵀ u)_i = ⟪r_i, u⟫_ℝ`. -/
theorem transpose_mulVec_apply_eq_inner (R : Matrix (Fin 3) (Fin 3) ℝ)
    (u : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) : (Rᵀ *ᵥ u.ofLp) i = ⟪matCol R i, u⟫_ℝ := by
  simp [Matrix.mulVec, dotProduct, EuclideanSpace.inner_eq_star_dotProduct, mul_comm]

/-- Arrival direction entries via columns of `R_UE`: `(d_{A,m})_i = ⟪r_{UE,i}, u_{A,m}⟫_ℝ`. -/
theorem arrivalDir_apply_eq_inner {M : ℕ} (pBS pUE : EuclideanSpace ℝ (Fin 3))
    (RUE : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (pIP : Fin M → EuclideanSpace ℝ (Fin 3)) (m : Fin (M + 1)) (i : Fin 3) :
    arrivalDir pBS pUE RUE pIP m i =
      ⟪matCol (RUE : Matrix (Fin 3) (Fin 3) ℝ) i, auxUnitA pBS pUE pIP m⟫_ℝ := by
  rw [arrivalDir_def, ← auxUnitA_def, actSO3_inv_eq_transpose]
  exact transpose_mulVec_apply_eq_inner _ _ i

/-- Departure direction entries via columns of `R_BS`: `(d_{D,m})_i = ⟪r_{BS,i}, u_{D,m}⟫_ℝ`. -/
theorem departureDir_apply_eq_inner {M : ℕ} (pBS pUE : EuclideanSpace ℝ (Fin 3))
    (RBS : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (pIP : Fin M → EuclideanSpace ℝ (Fin 3)) (m : Fin (M + 1)) (i : Fin 3) :
    departureDir pBS pUE RBS pIP m i =
      ⟪matCol (RBS : Matrix (Fin 3) (Fin 3) ℝ) i, auxUnitD pBS pUE pIP m⟫_ℝ := by
  rw [departureDir_def, ← auxUnitD_def, actSO3_inv_eq_transpose]
  exact transpose_mulVec_apply_eq_inner _ _ i

/-- Reformulation of `aoaAz` (Eq. (35a)):
`θ_{A,m}^{az} = atan2(r_{UE,2}ᵀ u_{A,m}, r_{UE,1}ᵀ u_{A,m})`. -/
theorem aoaAz_eq_arctan2_inner {M : ℕ} (pBS pUE : EuclideanSpace ℝ (Fin 3))
    (RUE : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (pIP : Fin M → EuclideanSpace ℝ (Fin 3)) (m : Fin (M + 1)) :
    aoaAz pBS pUE RUE pIP m = Real.arctan2
      ⟪matCol (RUE : Matrix (Fin 3) (Fin 3) ℝ) 1, auxUnitA pBS pUE pIP m⟫_ℝ
      ⟪matCol (RUE : Matrix (Fin 3) (Fin 3) ℝ) 0, auxUnitA pBS pUE pIP m⟫_ℝ := by
  rw [aoaAz_def, vecAz_def, arrivalDir_apply_eq_inner, arrivalDir_apply_eq_inner]

/-- Reformulation of `aoaEl` (Eq. (35a)): `θ_{A,m}^{el} = arccos(r_{UE,3}ᵀ u_{A,m})`. -/
theorem aoaEl_eq_arccos_inner {M : ℕ} (pBS pUE : EuclideanSpace ℝ (Fin 3))
    (RUE : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (pIP : Fin M → EuclideanSpace ℝ (Fin 3)) (m : Fin (M + 1)) :
    aoaEl pBS pUE RUE pIP m =
      Real.arccos ⟪matCol (RUE : Matrix (Fin 3) (Fin 3) ℝ) 2, auxUnitA pBS pUE pIP m⟫_ℝ := by
  rw [aoaEl_def, vecEl_def, arrivalDir_apply_eq_inner]

/-- Reformulation of `aodAz` (Eq. (35b)):
`θ_{D,m}^{az} = atan2(r_{BS,2}ᵀ u_{D,m}, r_{BS,1}ᵀ u_{D,m})`. -/
theorem aodAz_eq_arctan2_inner {M : ℕ} (pBS pUE : EuclideanSpace ℝ (Fin 3))
    (RBS : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (pIP : Fin M → EuclideanSpace ℝ (Fin 3)) (m : Fin (M + 1)) :
    aodAz pBS pUE RBS pIP m = Real.arctan2
      ⟪matCol (RBS : Matrix (Fin 3) (Fin 3) ℝ) 1, auxUnitD pBS pUE pIP m⟫_ℝ
      ⟪matCol (RBS : Matrix (Fin 3) (Fin 3) ℝ) 0, auxUnitD pBS pUE pIP m⟫_ℝ := by
  rw [aodAz_def, vecAz_def, departureDir_apply_eq_inner, departureDir_apply_eq_inner]

/-- Reformulation of `aodEl` (Eq. (35b)): `θ_{D,m}^{el} = arccos(r_{BS,3}ᵀ u_{D,m})`. -/
theorem aodEl_eq_arccos_inner {M : ℕ} (pBS pUE : EuclideanSpace ℝ (Fin 3))
    (RBS : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (pIP : Fin M → EuclideanSpace ℝ (Fin 3)) (m : Fin (M + 1)) :
    aodEl pBS pUE RBS pIP m =
      Real.arccos ⟪matCol (RBS : Matrix (Fin 3) (Fin 3) ℝ) 2, auxUnitD pBS pUE pIP m⟫_ℝ := by
  rw [aodEl_def, vecEl_def, departureDir_apply_eq_inner]

end AuxiliaryVariables

/-! ### 2. Core Derivative Identities (Appendix A-2, Eqs. (34a)–(34f)) -/

section CoreDerivatives

/-- Frobenius inner product pairing `Δ ↦ ∑ i j, G i j * Δ i j` as a continuous linear functional
on `Matrix (Fin 3) (Fin 3) ℝ`. -/
noncomputable def frobInnerCLM (G : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun Δ ↦ ∑ i : Fin 3, ∑ j : Fin 3, G i j * Δ i j
      map_add' := fun _ _ ↦ by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by simp [mul_left_comm, Finset.mul_sum] }
    (∑ i : Fin 3, ∑ j : Fin 3, |G i j|)
    fun Δ ↦ by
      calc |∑ i : Fin 3, ∑ j : Fin 3, G i j * Δ i j|
          ≤ ∑ i : Fin 3, |∑ j : Fin 3, G i j * Δ i j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin 3, ∑ j : Fin 3, |G i j * Δ i j| :=
            Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i : Fin 3, ∑ j : Fin 3, |G i j| * |Δ i j| := by simp [abs_mul]
        _ ≤ ∑ i : Fin 3, ∑ j : Fin 3, |G i j| * ‖Δ‖ :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
              mul_le_mul_of_nonneg_left (Matrix.norm_apply_le_frobenius_norm Δ i j) (abs_nonneg _)
        _ = (∑ i : Fin 3, ∑ j : Fin 3, |G i j|) * ‖Δ‖ := by simp [← Finset.sum_mul]

@[simp, grind =]
theorem frobInnerCLM_apply (G Δ : Matrix (Fin 3) (Fin 3) ℝ) :
    frobInnerCLM G Δ = ∑ i : Fin 3, ∑ j : Fin 3, G i j * Δ i j := rfl

theorem frobInnerCLM_smul (c : ℝ) (G : Matrix (Fin 3) (Fin 3) ℝ) :
    frobInnerCLM (c • G) = c • frobInnerCLM G := by
  ext Δ; simp [Finset.mul_sum, mul_assoc]

theorem frobInnerCLM_sub (G₁ G₂ : Matrix (Fin 3) (Fin 3) ℝ) :
    frobInnerCLM (G₁ - G₂) = frobInnerCLM G₁ - frobInnerCLM G₂ := by
  ext Δ; simp [sub_mul, Finset.sum_sub_distrib]

/-- Continuous linear map extracting the `i`-th column `matCol · i` of a `3 × 3` matrix. -/
noncomputable def matColCLM (i : Fin 3) :
    Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.mkContinuous
    { toFun := fun R ↦ matCol R i
      map_add' := fun _ _ ↦ by ext j; simp
      map_smul' := fun _ _ ↦ by ext j; simp }
    2
    fun R ↦ by
      rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.norm_sq_eq]
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      have hle : ∀ j : Fin 3, ‖matCol R i j‖ ^ 2 ≤ ‖R‖ ^ 2 := fun j ↦
        pow_le_pow_left₀ (norm_nonneg _) (Matrix.norm_apply_le_frobenius_norm R j i) 2
      have hsum : (∑ j : Fin 3, ‖matCol R i j‖ ^ 2) ≤ 3 * ‖R‖ ^ 2 := by
        rw [Fin.sum_univ_three]; linarith [hle 0, hle 1, hle 2]
      nlinarith [sq_nonneg ‖R‖]

@[simp, grind =]
theorem matColCLM_apply (i : Fin 3) (R : Matrix (Fin 3) (Fin 3) ℝ) :
    matColCLM i R = matCol R i := rfl

/-- `frobInnerCLM (vecMulVec b.ofLp a.ofLp) Δ` equals `a.ofLp ⬝ᵥ (Δᵀ *ᵥ b.ofLp)`. -/
theorem frobInnerCLM_vecMulVec_eq (a b : EuclideanSpace ℝ (Fin 3))
    (Δ : Matrix (Fin 3) (Fin 3) ℝ) :
    frobInnerCLM (Matrix.vecMulVec b.ofLp a.ofLp) Δ = a.ofLp ⬝ᵥ (Δᵀ *ᵥ b.ofLp) := by
  simp only [frobInnerCLM_apply, Matrix.vecMulVec_apply, dotProduct, Matrix.mulVec,
    Matrix.transpose_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

private lemma frobInnerCLM_vecMulVec_stdBasis (k : Fin 3) (u : EuclideanSpace ℝ (Fin 3))
    (Δ : Matrix (Fin 3) (Fin 3) ℝ) :
    frobInnerCLM (Matrix.vecMulVec u.ofLp (stdBasisVec k).ofLp) Δ = ⟪matCol Δ k, u⟫_ℝ := by
  rw [frobInnerCLM_vecMulVec_eq, ← transpose_mulVec_apply_eq_inner]
  simp [dotProduct, stdBasisVec_apply, Pi.single_apply]

/-- **Eq. (34a)**: `X ↦ aᵀ Xᵀ b` has Fréchet derivative
`Δ ↦ aᵀ Δᵀ b = ∑ i j, (b aᵀ)_{ij} Δ_{ij}`. -/
theorem hasFDerivAt_dotProduct_transpose_mulVec (a b : EuclideanSpace ℝ (Fin 3))
    (X : Matrix (Fin 3) (Fin 3) ℝ) :
    HasFDerivAt (fun Y : Matrix (Fin 3) (Fin 3) ℝ ↦ a.ofLp ⬝ᵥ (Yᵀ *ᵥ b.ofLp))
      (frobInnerCLM (Matrix.vecMulVec b.ofLp a.ofLp)) X := by
  have hfun : (fun Y : Matrix (Fin 3) (Fin 3) ℝ ↦ a.ofLp ⬝ᵥ (Yᵀ *ᵥ b.ofLp)) =
      frobInnerCLM (Matrix.vecMulVec b.ofLp a.ofLp) :=
    funext fun Y ↦ (frobInnerCLM_vecMulVec_eq a b Y).symm
  rw [hfun]; exact (frobInnerCLM (Matrix.vecMulVec b.ofLp a.ofLp)).hasFDerivAt

/-- **Eq. (34b)**: `x ↦ ⟪a, x⟫_ℝ` has Fréchet derivative `innerSL ℝ a`. -/
theorem hasFDerivAt_inner_right (a x : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ ⟪a, y⟫_ℝ) (innerSL ℝ a) x :=
  (innerSL ℝ a).hasFDerivAt

/-- **Eq. (34c)** (general chain rule): if `HasFDerivAt v v' x` and `v x ∈ Set.Ioo (-1) 1`,
then `y ↦ arccos (v y)` has Fréchet derivative `-(1 / √(1 - (v x)²)) • v'`. -/
theorem hasFDerivAt_arccos_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : E → ℝ} {v' : E →L[ℝ] ℝ} {x : E} (hv : HasFDerivAt v v' x)
    (hIoo : v x ∈ Set.Ioo (-1) 1) :
    HasFDerivAt (fun y ↦ Real.arccos (v y)) ((-(1 / Real.sqrt (1 - (v x) ^ 2))) • v') x := by
  simpa [Function.comp_def, smul_smul] using
    (Real.hasDerivAt_arccos (ne_of_gt hIoo.1) (ne_of_lt hIoo.2)).comp_hasFDerivAt x hv

/-- Characterization of `Complex.slitPlane` for `(x : ℂ) + (y : ℂ) * I`. -/
theorem ofReal_add_ofReal_mul_I_mem_slitPlane_iff (x y : ℝ) :
    (x : ℂ) + (y : ℂ) * Complex.I ∈ Complex.slitPlane ↔ 0 < x ∨ y ≠ 0 := by
  rw [Complex.mem_slitPlane_iff]
  simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]

/-- **Eq. (34d)** (general chain rule): if `HasFDerivAt v v' x`, `HasFDerivAt w w' x`, and
`(w x : ℂ) + (v x : ℂ) * I ∈ Complex.slitPlane`, then `y ↦ arctan2 (v y) (w y)` has Fréchet
derivative `(w x / ((v x)² + (w x)²)) • v' - (v x / ((v x)² + (w x)²)) • w'`. -/
theorem hasFDerivAt_arctan2_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v w : E → ℝ} {v' w' : E →L[ℝ] ℝ} {x : E}
    (hv : HasFDerivAt v v' x) (hw : HasFDerivAt w w' x)
    (hslit : (w x : ℂ) + (v x : ℂ) * Complex.I ∈ Complex.slitPlane) :
    HasFDerivAt (fun y ↦ Real.arctan2 (v y) (w y))
      ((w x / ((v x) ^ 2 + (w x) ^ 2)) • v' - (v x / ((v x) ^ 2 + (w x) ^ 2)) • w') x := by
  set z : ℂ := (w x : ℂ) + (v x : ℂ) * Complex.I
  have hnz : 0 < (v x) ^ 2 + (w x) ^ 2 := by
    rcases (ofReal_add_ofReal_mul_I_mem_slitPlane_iff (w x) (v x)).mp hslit with hx | hy
    · positivity
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hy) (sq_nonneg _)
  have hwC : HasFDerivAt (fun y ↦ (w y : ℂ)) (w'.smulRight (1 : ℂ)) x := by
    simpa [Complex.real_smul, mul_one] using hw.smul_const (1 : ℂ)
  have hvC : HasFDerivAt (fun y ↦ (v y : ℂ) * Complex.I) (v'.smulRight Complex.I) x := by
    simpa [Complex.real_smul] using hv.smul_const Complex.I
  have harg := ((hasDerivAt_id z).hasFDerivAt_arg hslit).comp x (hwC.add hvC)
  change HasFDerivAt (fun y ↦ Real.arctan2 (v y) (w y)) _ x at harg
  refine harg.congr_fderiv ?_
  ext Δ
  have hnsq : Complex.normSq z = (v x) ^ 2 + (w x) ^ 2 := by
    simp [z, Complex.normSq_apply, sq]; ring
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.toSpanSingleton_apply, add_apply, ContinuousLinearMap.smulRight_apply,
    sub_apply, smul_apply, smul_eq_mul, Complex.imCLM_apply, Complex.real_smul, mul_one,
    one_div, id_eq]
  rw [Complex.mul_im, Complex.inv_re, Complex.inv_im, hnsq]
  simp only [z, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero, zero_add]
  have hne : (v x) ^ 2 + (w x) ^ 2 ≠ 0 := ne_of_gt hnz
  field_simp [hne]; ring

/-- Jacobian operator `(‖u‖⁻¹) • (Δ - ⟪unitNormalize u, Δ⟫_ℝ • unitNormalize u)` representing
`(I - û ûᵀ) / ‖u‖` for Eq. (34e). -/
noncomputable def unitNormalizeJacobian (u : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  ‖u‖⁻¹ • (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) -
    (innerSL ℝ (unitNormalize u)).smulRight (unitNormalize u))

theorem unitNormalizeJacobian_def (u : EuclideanSpace ℝ (Fin 3)) :
    unitNormalizeJacobian u = ‖u‖⁻¹ • (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) -
      (innerSL ℝ (unitNormalize u)).smulRight (unitNormalize u)) := rfl

@[simp, grind =]
theorem unitNormalizeJacobian_apply (u Δ : EuclideanSpace ℝ (Fin 3)) :
    unitNormalizeJacobian u Δ = ‖u‖⁻¹ • (Δ - ⟪unitNormalize u, Δ⟫_ℝ • unitNormalize u) := rfl

/-- Symmetry (self-adjointness) of `unitNormalizeJacobian u`. -/
theorem unitNormalizeJacobian_symm (u v w : EuclideanSpace ℝ (Fin 3)) :
    ⟪v, unitNormalizeJacobian u w⟫_ℝ = ⟪unitNormalizeJacobian u v, w⟫_ℝ := by
  simp only [unitNormalizeJacobian_apply, inner_smul_right, inner_smul_left,
    inner_sub_right, inner_sub_left, starRingEnd_apply, star_trivial, real_inner_comm]
  ring

@[simp]
theorem unitNormalizeJacobian_neg (u : EuclideanSpace ℝ (Fin 3)) :
    unitNormalizeJacobian (-u) = unitNormalizeJacobian u := by
  ext Δ i
  simp [unitNormalizeJacobian_apply, norm_neg, unitNormalize_neg, inner_neg_left, smul_neg]

/-- **Eq. (34f)** (general chain rule): if `HasFDerivAt f f' x` and `f x ≠ 0`, then
`y ↦ ‖f y‖` has Fréchet derivative `(innerSL ℝ (unitNormalize (f x))).comp f'`. -/
theorem hasFDerivAt_norm_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → EuclideanSpace ℝ (Fin 3)} {f' : E →L[ℝ] EuclideanSpace ℝ (Fin 3)} {x : E}
    (hf : HasFDerivAt f f' x) (hne : f x ≠ 0) :
    HasFDerivAt (fun y ↦ ‖f y‖) ((innerSL ℝ (unitNormalize (f x))).comp f') x := by
  have hn : ‖f x‖ ≠ 0 := norm_ne_zero_iff.mpr hne
  have hs := (hf.norm_sq.sqrt (pow_ne_zero 2 hn)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y ↦ (Real.sqrt_sq (norm_nonneg (f y))).symm)
  refine hs.congr_fderiv ?_
  ext Δ
  simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    Real.sqrt_sq (norm_nonneg _), unitNormalize_def, real_inner_smul_left, smul_eq_mul,
    nsmul_eq_mul, Nat.cast_ofNat]
  rw [one_div, mul_inv_rev, mul_assoc, inv_mul_cancel_left₀ (by norm_num)]

/-- **Eq. (34f)**: `y ↦ ‖y - a‖` has Fréchet derivative `innerSL ℝ (unitNormalize (x - a))`
for `x ≠ a`. -/
theorem hasFDerivAt_norm_sub {a x : EuclideanSpace ℝ (Fin 3)} (hne : x ≠ a) :
    HasFDerivAt (fun y ↦ ‖y - a‖) (innerSL ℝ (unitNormalize (x - a))) x := by
  simpa [ContinuousLinearMap.comp_id] using
    hasFDerivAt_norm_comp (hasFDerivAt_sub_const a) (sub_ne_zero.mpr hne)

/-- **Eq. (34e)** (general chain rule): if `HasFDerivAt f f' x` and `f x ≠ 0`, then
`y ↦ unitNormalize (f y)` has Fréchet derivative `(unitNormalizeJacobian (f x)).comp f'`. -/
theorem hasFDerivAt_unitNormalize_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → EuclideanSpace ℝ (Fin 3)} {f' : E →L[ℝ] EuclideanSpace ℝ (Fin 3)} {x : E}
    (hf : HasFDerivAt f f' x) (hne : f x ≠ 0) :
    HasFDerivAt (fun y ↦ unitNormalize (f y)) ((unitNormalizeJacobian (f x)).comp f') x := by
  have hn : ‖f x‖ ≠ 0 := norm_ne_zero_iff.mpr hne
  have hsmul := ((hasDerivAt_inv hn).comp_hasFDerivAt x (hasFDerivAt_norm_comp hf hne)).smul hf
  have hfun : ((fun y ↦ y⁻¹) ∘ fun y ↦ ‖f y‖) • f = fun y ↦ unitNormalize (f y) := rfl
  rw [hfun] at hsmul
  refine hsmul.congr_fderiv ?_
  ext Δ i
  simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply, unitNormalizeJacobian_apply,
    unitNormalize_def, Function.comp_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
    smul_eq_mul]
  field_simp [hn]; ring

/-- **Eq. (34e)**: `y ↦ unitNormalize (y - a)` has Fréchet derivative
`unitNormalizeJacobian (x - a)` for `x ≠ a`. -/
theorem hasFDerivAt_unitNormalize_sub {a x : EuclideanSpace ℝ (Fin 3)} (hne : x ≠ a) :
    HasFDerivAt (fun y ↦ unitNormalize (y - a)) (unitNormalizeJacobian (x - a)) x := by
  simpa [ContinuousLinearMap.comp_id] using
    hasFDerivAt_unitNormalize_comp (hasFDerivAt_sub_const a) (sub_ne_zero.mpr hne)

end CoreDerivatives

/-! ### 3. Derivatives with respect to UE Rotation Matrix `R_UE` (Appendix A-4, Eqs. (36a–b)) -/

section RotationDerivatives

/-- Ambient extension of `aoaEl` to an arbitrary `3 × 3` matrix `R`. -/
noncomputable def aoaElMat {M : ℕ} (pBS pUE : EuclideanSpace ℝ (Fin 3))
    (R : Matrix (Fin 3) (Fin 3) ℝ) (pIP : Fin M → EuclideanSpace ℝ (Fin 3))
    (m : Fin (M + 1)) : ℝ :=
  Real.arccos ⟪matCol R 2, auxUnitA pBS pUE pIP m⟫_ℝ

theorem aoaElMat_def {M : ℕ} (pBS pUE : EuclideanSpace ℝ (Fin 3))
    (R : Matrix (Fin 3) (Fin 3) ℝ) (pIP : Fin M → EuclideanSpace ℝ (Fin 3))
    (m : Fin (M + 1)) :
    aoaElMat pBS pUE R pIP m = Real.arccos ⟪matCol R 2, auxUnitA pBS pUE pIP m⟫_ℝ := rfl

@[simp]
theorem aoaElMat_coe_SO3 {M : ℕ} (pBS pUE : EuclideanSpace ℝ (Fin 3))
    (RUE : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (pIP : Fin M → EuclideanSpace ℝ (Fin 3)) (m : Fin (M + 1)) :
    aoaElMat pBS pUE (RUE : Matrix (Fin 3) (Fin 3) ℝ) pIP m = aoaEl pBS pUE RUE pIP m :=
  (aoaEl_eq_arccos_inner pBS pUE RUE pIP m).symm

/-- Ambient extension of `aoaAz` to an arbitrary `3 × 3` matrix `R`. -/
noncomputable def aoaAzMat {M : ℕ} (pBS pUE : EuclideanSpace ℝ (Fin 3))
    (R : Matrix (Fin 3) (Fin 3) ℝ) (pIP : Fin M → EuclideanSpace ℝ (Fin 3))
    (m : Fin (M + 1)) : ℝ :=
  Real.arctan2 ⟪matCol R 1, auxUnitA pBS pUE pIP m⟫_ℝ ⟪matCol R 0, auxUnitA pBS pUE pIP m⟫_ℝ

theorem aoaAzMat_def {M : ℕ} (pBS pUE : EuclideanSpace ℝ (Fin 3))
    (R : Matrix (Fin 3) (Fin 3) ℝ) (pIP : Fin M → EuclideanSpace ℝ (Fin 3))
    (m : Fin (M + 1)) :
    aoaAzMat pBS pUE R pIP m = Real.arctan2
      ⟪matCol R 1, auxUnitA pBS pUE pIP m⟫_ℝ ⟪matCol R 0, auxUnitA pBS pUE pIP m⟫_ℝ := rfl

@[simp]
theorem aoaAzMat_coe_SO3 {M : ℕ} (pBS pUE : EuclideanSpace ℝ (Fin 3))
    (RUE : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (pIP : Fin M → EuclideanSpace ℝ (Fin 3)) (m : Fin (M + 1)) :
    aoaAzMat pBS pUE (RUE : Matrix (Fin 3) (Fin 3) ℝ) pIP m = aoaAz pBS pUE RUE pIP m :=
  (aoaAz_eq_arctan2_inner pBS pUE RUE pIP m).symm

/-- Frobenius gradient matrix `∂θ_{A,m}^{el} / ∂R_UE` (Eq. (36a)). -/
noncomputable def dAoaElDRUE {M : ℕ} (pBS pUE : EuclideanSpace ℝ (Fin 3))
    (R : Matrix (Fin 3) (Fin 3) ℝ) (pIP : Fin M → EuclideanSpace ℝ (Fin 3))
    (m : Fin (M + 1)) : Matrix (Fin 3) (Fin 3) ℝ :=
  let u := auxUnitA pBS pUE pIP m
  (-(1 / Real.sqrt (1 - ⟪matCol R 2, u⟫_ℝ ^ 2))) • Matrix.vecMulVec u.ofLp (stdBasisVec 2).ofLp

/-- Frobenius gradient matrix `∂θ_{A,m}^{az} / ∂R_UE` (Eq. (36b)). -/
noncomputable def dAoaAzDRUE {M : ℕ} (pBS pUE : EuclideanSpace ℝ (Fin 3))
    (R : Matrix (Fin 3) (Fin 3) ℝ) (pIP : Fin M → EuclideanSpace ℝ (Fin 3))
    (m : Fin (M + 1)) : Matrix (Fin 3) (Fin 3) ℝ :=
  let u := auxUnitA pBS pUE pIP m
  let c0 := ⟪matCol R 0, u⟫_ℝ
  let c1 := ⟪matCol R 1, u⟫_ℝ
  (c0 ^ 2 + c1 ^ 2)⁻¹ •
    (c0 • Matrix.vecMulVec u.ofLp (stdBasisVec 1).ofLp -
      c1 • Matrix.vecMulVec u.ofLp (stdBasisVec 0).ofLp)

private lemma frob_dAoaElDRUE {M : ℕ} (pBS pUE : EuclideanSpace ℝ (Fin 3))
    (R ΔR : Matrix (Fin 3) (Fin 3) ℝ) (pIP : Fin M → EuclideanSpace ℝ (Fin 3))
    (m : Fin (M + 1)) :
    frobInnerCLM (dAoaElDRUE pBS pUE R pIP m) ΔR =
      -(1 / Real.sqrt (1 - ⟪matCol R 2, auxUnitA pBS pUE pIP m⟫_ℝ ^ 2)) *
        ⟪matCol ΔR 2, auxUnitA pBS pUE pIP m⟫_ℝ := by
  rw [dAoaElDRUE, frobInnerCLM_smul, smul_apply, smul_eq_mul, frobInnerCLM_vecMulVec_stdBasis]

private lemma frob_dAoaAzDRUE {M : ℕ} (pBS pUE : EuclideanSpace ℝ (Fin 3))
    (R ΔR : Matrix (Fin 3) (Fin 3) ℝ) (pIP : Fin M → EuclideanSpace ℝ (Fin 3))
    (m : Fin (M + 1)) :
    frobInnerCLM (dAoaAzDRUE pBS pUE R pIP m) ΔR =
      (⟪matCol R 0, auxUnitA pBS pUE pIP m⟫_ℝ ^ 2 +
          ⟪matCol R 1, auxUnitA pBS pUE pIP m⟫_ℝ ^ 2)⁻¹ *
        (⟪matCol R 0, auxUnitA pBS pUE pIP m⟫_ℝ * ⟪matCol ΔR 1, auxUnitA pBS pUE pIP m⟫_ℝ -
          ⟪matCol R 1, auxUnitA pBS pUE pIP m⟫_ℝ * ⟪matCol ΔR 0, auxUnitA pBS pUE pIP m⟫_ℝ) := by
  simp only [dAoaAzDRUE, frobInnerCLM_smul, frobInnerCLM_sub, smul_apply, sub_apply, smul_eq_mul,
    frobInnerCLM_vecMulVec_stdBasis]

private lemma hasFDerivAt_inner_matCol_const (i : Fin 3) (u : EuclideanSpace ℝ (Fin 3))
    (R : Matrix (Fin 3) (Fin 3) ℝ) :
    HasFDerivAt (fun X : Matrix (Fin 3) (Fin 3) ℝ ↦ ⟪matCol X i, u⟫_ℝ)
      (frobInnerCLM (Matrix.vecMulVec u.ofLp (stdBasisVec i).ofLp)) R := by
  have hfun : (fun X : Matrix (Fin 3) (Fin 3) ℝ ↦ ⟪matCol X i, u⟫_ℝ) =
      fun X ↦ (stdBasisVec i).ofLp ⬝ᵥ (Xᵀ *ᵥ u.ofLp) := funext fun X ↦ by
    simp [dotProduct, stdBasisVec_apply, transpose_mulVec_apply_eq_inner, Pi.single_apply]
  rw [hfun]; exact hasFDerivAt_dotProduct_transpose_mulVec (stdBasisVec i) u R

/-- **Eq. (36a)**: Fréchet derivative of `R ↦ aoaElMat pBS pUE R pIP m`. -/
theorem hasFDerivAt_aoaElMat_R {M : ℕ} (pBS pUE : EuclideanSpace ℝ (Fin 3))
    (R : Matrix (Fin 3) (Fin 3) ℝ) (pIP : Fin M → EuclideanSpace ℝ (Fin 3)) (m : Fin (M + 1))
    (hIoo : ⟪matCol R 2, auxUnitA pBS pUE pIP m⟫_ℝ ∈ Set.Ioo (-1) 1) :
    HasFDerivAt (fun X ↦ aoaElMat pBS pUE X pIP m)
      (frobInnerCLM (dAoaElDRUE pBS pUE R pIP m)) R := by
  refine (hasFDerivAt_arccos_comp
    (hasFDerivAt_inner_matCol_const 2 (auxUnitA pBS pUE pIP m) R) hIoo).congr_fderiv ?_
  rw [dAoaElDRUE, frobInnerCLM_smul]; rfl

/-- **Eq. (36b)**: Fréchet derivative of `R ↦ aoaAzMat pBS pUE R pIP m`. -/
theorem hasFDerivAt_aoaAzMat_R {M : ℕ} (pBS pUE : EuclideanSpace ℝ (Fin 3))
    (R : Matrix (Fin 3) (Fin 3) ℝ) (pIP : Fin M → EuclideanSpace ℝ (Fin 3)) (m : Fin (M + 1))
    (hslit : (⟪matCol R 0, auxUnitA pBS pUE pIP m⟫_ℝ : ℂ) +
      (⟪matCol R 1, auxUnitA pBS pUE pIP m⟫_ℝ : ℂ) * Complex.I ∈ Complex.slitPlane) :
    HasFDerivAt (fun X ↦ aoaAzMat pBS pUE X pIP m)
      (frobInnerCLM (dAoaAzDRUE pBS pUE R pIP m)) R := by
  let u := auxUnitA pBS pUE pIP m
  let c0 := ⟪matCol R 0, u⟫_ℝ
  let c1 := ⟪matCol R 1, u⟫_ℝ
  have hclm :
      (c0 / (c1 ^ 2 + c0 ^ 2)) •
        frobInnerCLM (Matrix.vecMulVec u.ofLp (stdBasisVec 1).ofLp) -
      (c1 / (c1 ^ 2 + c0 ^ 2)) •
        frobInnerCLM (Matrix.vecMulVec u.ofLp (stdBasisVec 0).ofLp) =
      frobInnerCLM (dAoaAzDRUE pBS pUE R pIP m) := by
    ext Δ
    simp only [sub_apply, smul_apply, smul_eq_mul, frobInnerCLM_vecMulVec_stdBasis,
      frob_dAoaAzDRUE, div_eq_mul_inv, c0, c1, u]
    ring
  exact (hasFDerivAt_arctan2_comp (hasFDerivAt_inner_matCol_const 1 u R)
    (hasFDerivAt_inner_matCol_const 0 u R) hslit).congr_fderiv hclm

theorem hasFDerivAt_aodEl_R {M : ℕ} (pBS pUE : EuclideanSpace ℝ (Fin 3))
    (RBS : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (pIP : Fin M → EuclideanSpace ℝ (Fin 3))
    (m : Fin (M + 1)) (R : Matrix (Fin 3) (Fin 3) ℝ) :
    HasFDerivAt (fun _ : Matrix (Fin 3) (Fin 3) ℝ ↦ aodEl pBS pUE RBS pIP m)
      (0 : Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] ℝ) R :=
  hasFDerivAt_const (𝕜 := ℝ) (aodEl pBS pUE RBS pIP m) R

theorem hasFDerivAt_aodAz_R {M : ℕ} (pBS pUE : EuclideanSpace ℝ (Fin 3))
    (RBS : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (pIP : Fin M → EuclideanSpace ℝ (Fin 3))
    (m : Fin (M + 1)) (R : Matrix (Fin 3) (Fin 3) ℝ) :
    HasFDerivAt (fun _ : Matrix (Fin 3) (Fin 3) ℝ ↦ aodAz pBS pUE RBS pIP m)
      (0 : Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] ℝ) R :=
  hasFDerivAt_const (𝕜 := ℝ) (aodAz pBS pUE RBS pIP m) R

theorem hasFDerivAt_toa_R {M : ℕ} (c : ℝ) (pBS pUE : EuclideanSpace ℝ (Fin 3))
    (pIP : Fin M → EuclideanSpace ℝ (Fin 3)) (b : ℝ) (m : Fin (M + 1))
    (R : Matrix (Fin 3) (Fin 3) ℝ) :
    HasFDerivAt (fun _ : Matrix (Fin 3) (Fin 3) ℝ ↦ toa c pBS pUE pIP b m)
      (0 : Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] ℝ) R :=
  hasFDerivAt_const (𝕜 := ℝ) (toa c pBS pUE pIP b m) R

end RotationDerivatives

/-! ### 4. Derivatives w.r.t. `p_UE`, `p_n`, and `b` (Appendix A-5, A-6, A-7, Eqs. (37)–(38)) -/

section PositionAndBiasDerivatives

/-- Gradient `∂θ^{el}/∂u = -(1 / √(1 - (r₃ᵀ u)²)) r₃` (Appendix A-5). -/
noncomputable def gradElU (c₂ u : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (-(1 / Real.sqrt (1 - ⟪c₂, u⟫_ℝ ^ 2))) • c₂

/-- Gradient `∂θ^{az}/∂u = ((r₁ᵀ u) r₂ - (r₂ᵀ u) r₁) / ((r₁ᵀ u)² + (r₂ᵀ u)²)` (Appendix A-5). -/
noncomputable def gradAzU (c₀ c₁ u : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (⟪c₀, u⟫_ℝ ^ 2 + ⟪c₁, u⟫_ℝ ^ 2)⁻¹ • (⟪c₀, u⟫_ℝ • c₁ - ⟪c₁, u⟫_ℝ • c₀)

private lemma inner_gradElU (c₂ u w : EuclideanSpace ℝ (Fin 3)) :
    ⟪gradElU c₂ u, w⟫_ℝ = -(1 / Real.sqrt (1 - ⟪c₂, u⟫_ℝ ^ 2)) * ⟪c₂, w⟫_ℝ := by
  simp [gradElU, inner_smul_left]

private lemma inner_gradAzU (c₀ c₁ u w : EuclideanSpace ℝ (Fin 3)) :
    ⟪gradAzU c₀ c₁ u, w⟫_ℝ =
      (⟪c₀, u⟫_ℝ ^ 2 + ⟪c₁, u⟫_ℝ ^ 2)⁻¹ * (⟪c₀, u⟫_ℝ * ⟪c₁, w⟫_ℝ - ⟪c₁, u⟫_ℝ * ⟪c₀, w⟫_ℝ) := by
  simp [gradAzU, inner_smul_left, inner_sub_left]

/-- Derivative of `pUE ↦ auxUnitA pBS pUE pIP m` (`-(I - u uᵀ)/‖q_m - pUE‖`, Eq. (37a–b)). -/
theorem hasFDerivAt_auxUnitA_pUE {M : ℕ} (pBS pUE : EuclideanSpace ℝ (Fin 3))
    (pIP : Fin M → EuclideanSpace ℝ (Fin 3)) (m : Fin (M + 1))
    (hne : pathArrivalTarget pBS pIP m ≠ pUE) :
    HasFDerivAt (fun y ↦ auxUnitA pBS y pIP m)
      (-unitNormalizeJacobian (pathArrivalTarget pBS pIP m - pUE)) pUE := by
  have hsub : HasFDerivAt (fun y ↦ pathArrivalTarget pBS pIP m - y)
      (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) pUE :=
    (hasFDerivAt_id pUE).const_sub (pathArrivalTarget pBS pIP m)
  simpa [auxUnitA_def, ContinuousLinearMap.comp_neg, ContinuousLinearMap.comp_id] using
    hasFDerivAt_unitNormalize_comp hsub (sub_ne_zero.mpr hne)

/-- Derivative of `pUE ↦ auxUnitD pBS pUE pIP 0` (`(I - u uᵀ)/‖pUE - pBS‖`, Eq. (37c)). -/
theorem hasFDerivAt_auxUnitD_pUE_zero {M : ℕ} (pBS pUE : EuclideanSpace ℝ (Fin 3))
    (pIP : Fin M → EuclideanSpace ℝ (Fin 3)) (hne : pUE ≠ pBS) :
    HasFDerivAt (fun y ↦ auxUnitD pBS y pIP 0) (unitNormalizeJacobian (pUE - pBS)) pUE := by
  simpa [auxUnitD_def, pathDepartureTarget_zero] using
    hasFDerivAt_unitNormalize_sub (a := pBS) hne

theorem hasFDerivAt_auxUnitD_pUE_succ {M : ℕ} (pBS pUE : EuclideanSpace ℝ (Fin 3))
    (pIP : Fin M → EuclideanSpace ℝ (Fin 3)) (j : Fin M) :
    HasFDerivAt (fun y ↦ auxUnitD pBS y pIP j.succ)
      (0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) pUE := by
  simpa [auxUnitD_def] using hasFDerivAt_const (𝕜 := ℝ) (unitNormalize (pIP j - pBS)) pUE

private lemma hasFDerivAt_arccos_inner_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c₂ : EuclideanSpace ℝ (Fin 3)) {u : E → EuclideanSpace ℝ (Fin 3)}
    {u' : E →L[ℝ] EuclideanSpace ℝ (Fin 3)} {x : E}
    (hu : HasFDerivAt u u' x) (hIoo : ⟪c₂, u x⟫_ℝ ∈ Set.Ioo (-1) 1) :
    HasFDerivAt (fun y ↦ Real.arccos ⟪c₂, u y⟫_ℝ) ((innerSL ℝ (gradElU c₂ (u x))).comp u') x := by
  refine (hasFDerivAt_arccos_comp ((hasFDerivAt_inner_right c₂ (u x)).comp x hu)
    hIoo).congr_fderiv ?_
  ext Δ; simp [inner_gradElU]

private lemma hasFDerivAt_arctan2_inner_comp {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (c₀ c₁ : EuclideanSpace ℝ (Fin 3))
    {u : E → EuclideanSpace ℝ (Fin 3)} {u' : E →L[ℝ] EuclideanSpace ℝ (Fin 3)} {x : E}
    (hu : HasFDerivAt u u' x)
    (hslit : (⟪c₀, u x⟫_ℝ : ℂ) + (⟪c₁, u x⟫_ℝ : ℂ) * Complex.I ∈ Complex.slitPlane) :
    HasFDerivAt (fun y ↦ Real.arctan2 ⟪c₁, u y⟫_ℝ ⟪c₀, u y⟫_ℝ)
      ((innerSL ℝ (gradAzU c₀ c₁ (u x))).comp u') x := by
  refine (hasFDerivAt_arctan2_comp ((hasFDerivAt_inner_right c₁ (u x)).comp x hu)
    ((hasFDerivAt_inner_right c₀ (u x)).comp x hu) hslit).congr_fderiv ?_
  ext Δ
  simp only [ContinuousLinearMap.comp_apply, sub_apply, smul_apply, smul_eq_mul,
    innerSL_apply_apply, Function.comp_apply, inner_gradAzU]
  ring

private lemma innerSL_comp_neg_unitNormalizeJacobian (q p v : EuclideanSpace ℝ (Fin 3)) :
    (innerSL ℝ v).comp (-unitNormalizeJacobian (q - p)) =
      innerSL ℝ (-unitNormalizeJacobian (q - p) v) := by
  ext Δ
  rw [ContinuousLinearMap.comp_apply, neg_apply, innerSL_apply_apply,
    innerSL_apply_apply, inner_neg_right, unitNormalizeJacobian_symm, inner_neg_left]

private lemma innerSL_comp_unitNormalizeJacobian (q p v : EuclideanSpace ℝ (Fin 3)) :
    (innerSL ℝ v).comp (unitNormalizeJacobian (q - p)) =
      innerSL ℝ (unitNormalizeJacobian (q - p) v) := by
  ext Δ
  rw [ContinuousLinearMap.comp_apply, innerSL_apply_apply, innerSL_apply_apply,
    unitNormalizeJacobian_symm]

/-- Gradient of `aoaElMat` w.r.t. `p_UE`. -/
theorem hasFDerivAt_aoaElMat_pUE {M : ℕ} (pBS pUE : EuclideanSpace ℝ (Fin 3))
    (R : Matrix (Fin 3) (Fin 3) ℝ) (pIP : Fin M → EuclideanSpace ℝ (Fin 3))
    (m : Fin (M + 1)) (hne : pathArrivalTarget pBS pIP m ≠ pUE)
    (hIoo : ⟪matCol R 2, auxUnitA pBS pUE pIP m⟫_ℝ ∈ Set.Ioo (-1) 1) :
    HasFDerivAt (fun y ↦ aoaElMat pBS y R pIP m)
      (innerSL ℝ (-unitNormalizeJacobian (pathArrivalTarget pBS pIP m - pUE)
        (gradElU (matCol R 2) (auxUnitA pBS pUE pIP m)))) pUE :=
  (hasFDerivAt_arccos_inner_comp (matCol R 2)
    (hasFDerivAt_auxUnitA_pUE pBS pUE pIP m hne) hIoo).congr_fderiv
    (innerSL_comp_neg_unitNormalizeJacobian _ _ _)

/-- Gradient of `aoaAzMat` w.r.t. `p_UE`. -/
theorem hasFDerivAt_aoaAzMat_pUE {M : ℕ} (pBS pUE : EuclideanSpace ℝ (Fin 3))
    (R : Matrix (Fin 3) (Fin 3) ℝ) (pIP : Fin M → EuclideanSpace ℝ (Fin 3))
    (m : Fin (M + 1)) (hne : pathArrivalTarget pBS pIP m ≠ pUE)
    (hslit : (⟪matCol R 0, auxUnitA pBS pUE pIP m⟫_ℝ : ℂ) +
      (⟪matCol R 1, auxUnitA pBS pUE pIP m⟫_ℝ : ℂ) * Complex.I ∈ Complex.slitPlane) :
    HasFDerivAt (fun y ↦ aoaAzMat pBS y R pIP m)
      (innerSL ℝ (-unitNormalizeJacobian (pathArrivalTarget pBS pIP m - pUE)
        (gradAzU (matCol R 0) (matCol R 1) (auxUnitA pBS pUE pIP m)))) pUE :=
  (hasFDerivAt_arctan2_inner_comp (matCol R 0) (matCol R 1)
    (hasFDerivAt_auxUnitA_pUE pBS pUE pIP m hne) hslit).congr_fderiv
    (innerSL_comp_neg_unitNormalizeJacobian _ _ _)

/-- Gradient of `aodEl` w.r.t. `p_UE` at `m = 0` (`(I - u uᵀ)/‖pUE - pBS‖ * gradElU`). -/
theorem hasFDerivAt_aodEl_pUE_zero {M : ℕ} (pBS pUE : EuclideanSpace ℝ (Fin 3))
    (RBS : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (pIP : Fin M → EuclideanSpace ℝ (Fin 3)) (hne : pUE ≠ pBS)
    (hIoo : ⟪matCol (RBS : Matrix (Fin 3) (Fin 3) ℝ) 2,
      auxUnitD pBS pUE pIP 0⟫_ℝ ∈ Set.Ioo (-1) 1) :
    HasFDerivAt (fun y ↦ aodEl pBS y RBS pIP 0)
      (innerSL ℝ (unitNormalizeJacobian (pUE - pBS)
        (gradElU (matCol (RBS : Matrix (Fin 3) (Fin 3) ℝ) 2)
          (auxUnitD pBS pUE pIP 0)))) pUE := by
  have hfun : (fun y ↦ aodEl pBS y RBS pIP 0) = fun y ↦ Real.arccos
      ⟪matCol (RBS : Matrix (Fin 3) (Fin 3) ℝ) 2, auxUnitD pBS y pIP 0⟫_ℝ :=
    funext fun y ↦ aodEl_eq_arccos_inner pBS y RBS pIP 0
  rw [hfun]
  exact (hasFDerivAt_arccos_inner_comp (matCol (RBS : Matrix (Fin 3) (Fin 3) ℝ) 2)
    (hasFDerivAt_auxUnitD_pUE_zero pBS pUE pIP hne) hIoo).congr_fderiv
    (innerSL_comp_unitNormalizeJacobian _ _ _)

/-- Gradient of `aodAz` w.r.t. `p_UE` at `m = 0`. -/
theorem hasFDerivAt_aodAz_pUE_zero {M : ℕ} (pBS pUE : EuclideanSpace ℝ (Fin 3))
    (RBS : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (pIP : Fin M → EuclideanSpace ℝ (Fin 3)) (hne : pUE ≠ pBS)
    (hslit : (⟪matCol (RBS : Matrix (Fin 3) (Fin 3) ℝ) 0, auxUnitD pBS pUE pIP 0⟫_ℝ : ℂ) +
      (⟪matCol (RBS : Matrix (Fin 3) (Fin 3) ℝ) 1, auxUnitD pBS pUE pIP 0⟫_ℝ : ℂ) *
        Complex.I ∈ Complex.slitPlane) :
    HasFDerivAt (fun y ↦ aodAz pBS y RBS pIP 0)
      (innerSL ℝ (unitNormalizeJacobian (pUE - pBS)
        (gradAzU (matCol (RBS : Matrix (Fin 3) (Fin 3) ℝ) 0)
          (matCol (RBS : Matrix (Fin 3) (Fin 3) ℝ) 1) (auxUnitD pBS pUE pIP 0)))) pUE := by
  have hfun : (fun y ↦ aodAz pBS y RBS pIP 0) = fun y ↦ Real.arctan2
      ⟪matCol (RBS : Matrix (Fin 3) (Fin 3) ℝ) 1, auxUnitD pBS y pIP 0⟫_ℝ
      ⟪matCol (RBS : Matrix (Fin 3) (Fin 3) ℝ) 0, auxUnitD pBS y pIP 0⟫_ℝ :=
    funext fun y ↦ aodAz_eq_arctan2_inner pBS y RBS pIP 0
  rw [hfun]
  exact (hasFDerivAt_arctan2_inner_comp (matCol (RBS : Matrix (Fin 3) (Fin 3) ℝ) 0)
    (matCol (RBS : Matrix (Fin 3) (Fin 3) ℝ) 1)
    (hasFDerivAt_auxUnitD_pUE_zero pBS pUE pIP hne) hslit).congr_fderiv
    (innerSL_comp_unitNormalizeJacobian _ _ _)

theorem hasFDerivAt_aodEl_pUE_succ {M : ℕ} (pBS pUE : EuclideanSpace ℝ (Fin 3))
    (RBS : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (pIP : Fin M → EuclideanSpace ℝ (Fin 3)) (j : Fin M) :
    HasFDerivAt (fun y ↦ aodEl pBS y RBS pIP j.succ)
      (0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) pUE := by
  have hfun : (fun y ↦ aodEl pBS y RBS pIP j.succ) = fun _ ↦ aodEl pBS pUE RBS pIP j.succ :=
    funext fun y ↦ by simp [aodEl_eq_arccos_inner, auxUnitD_succ]
  rw [hfun]; exact hasFDerivAt_const (𝕜 := ℝ) (aodEl pBS pUE RBS pIP j.succ) pUE

theorem hasFDerivAt_aodAz_pUE_succ {M : ℕ} (pBS pUE : EuclideanSpace ℝ (Fin 3))
    (RBS : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (pIP : Fin M → EuclideanSpace ℝ (Fin 3)) (j : Fin M) :
    HasFDerivAt (fun y ↦ aodAz pBS y RBS pIP j.succ)
      (0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) pUE := by
  have hfun : (fun y ↦ aodAz pBS y RBS pIP j.succ) = fun _ ↦ aodAz pBS pUE RBS pIP j.succ :=
    funext fun y ↦ by simp [aodAz_eq_arctan2_inner, auxUnitD_succ]
  rw [hfun]; exact hasFDerivAt_const (𝕜 := ℝ) (aodAz pBS pUE RBS pIP j.succ) pUE

/-- **Eq. (38)**: derivative of `pUE ↦ toa c pBS pUE pIP b m`. -/
theorem hasFDerivAt_toa_pUE {M : ℕ} (c : ℝ) (pBS pUE : EuclideanSpace ℝ (Fin 3))
    (pIP : Fin M → EuclideanSpace ℝ (Fin 3)) (b : ℝ) (m : Fin (M + 1))
    (hne : pUE ≠ pathArrivalTarget pBS pIP m) :
    HasFDerivAt (fun y ↦ toa c pBS y pIP b m)
      (c⁻¹ • innerSL ℝ (unitNormalize (pUE - pathArrivalTarget pBS pIP m))) pUE := by
  induction m using Fin.cases with
  | zero =>
      have hfun : (fun y ↦ toa c pBS y pIP b 0) = fun y ↦ ‖y - pBS‖ * c⁻¹ + b :=
        funext fun y ↦ by simp [toa_zero, div_eq_mul_inv]
      rw [hfun]
      exact (((hasFDerivAt_norm_sub (a := pBS) hne).mul_const c⁻¹).add_const b).congr_fderiv
        (by ext Δ; simp)
  | succ j =>
      have hfun : (fun y ↦ toa c pBS y pIP b j.succ) =
          fun y ↦ (‖pIP j - pBS‖ + ‖y - pIP j‖) * c⁻¹ + b :=
        funext fun y ↦ by simp [toa_succ, div_eq_mul_inv]
      rw [hfun]
      exact ((((hasFDerivAt_norm_sub (a := pIP j) hne).const_add
        ‖pIP j - pBS‖).mul_const c⁻¹).add_const b).congr_fderiv (by ext Δ; simp)

/-- Derivative of `pIP n ↦ auxUnitA pBS pUE (Function.update pIP n y) m`. -/
theorem hasFDerivAt_auxUnitA_pIP {M : ℕ} (pBS pUE : EuclideanSpace ℝ (Fin 3))
    (pIP : Fin M → EuclideanSpace ℝ (Fin 3)) (n : Fin M) (m : Fin (M + 1))
    (hne : m = n.succ → pIP n ≠ pUE) :
    HasFDerivAt (fun y ↦ auxUnitA pBS pUE (Function.update pIP n y) m)
      (if m = n.succ then unitNormalizeJacobian (pIP n - pUE) else 0) (pIP n) := by
  induction m using Fin.cases with
  | zero =>
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h.symm (Fin.succ_ne_zero n)]
      exact hasFDerivAt_const (𝕜 := ℝ) (auxUnitA pBS pUE pIP 0) (pIP n)
  | succ j =>
      by_cases hjn : j = n
      · subst hjn
        have hfun : (fun y ↦ auxUnitA pBS pUE (Function.update pIP j y) j.succ) =
            fun y ↦ unitNormalize (y - pUE) := funext fun y ↦ by simp [auxUnitA_succ]
        rw [hfun, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
        exact hasFDerivAt_unitNormalize_sub (a := pUE) (hne rfl)
      · have hne' : j.succ ≠ n.succ := fun h ↦ hjn (Fin.succ_inj.mp h)
        have hfun : (fun y ↦ auxUnitA pBS pUE (Function.update pIP n y) j.succ) =
            fun _ ↦ unitNormalize (pIP j - pUE) :=
          funext fun y ↦ by simp [auxUnitA_succ, Function.update_of_ne hjn]
        rw [hfun, ite_eq_right_iff.mpr fun h ↦ (hne' h).elim]
        exact hasFDerivAt_const (𝕜 := ℝ) (unitNormalize (pIP j - pUE)) (pIP n)

/-- Derivative of `pIP n ↦ auxUnitD pBS pUE (Function.update pIP n y) m`. -/
theorem hasFDerivAt_auxUnitD_pIP {M : ℕ} (pBS pUE : EuclideanSpace ℝ (Fin 3))
    (pIP : Fin M → EuclideanSpace ℝ (Fin 3)) (n : Fin M) (m : Fin (M + 1))
    (hne : m = n.succ → pIP n ≠ pBS) :
    HasFDerivAt (fun y ↦ auxUnitD pBS pUE (Function.update pIP n y) m)
      (if m = n.succ then unitNormalizeJacobian (pIP n - pBS) else 0) (pIP n) := by
  induction m using Fin.cases with
  | zero =>
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h.symm (Fin.succ_ne_zero n)]
      exact hasFDerivAt_const (𝕜 := ℝ) (auxUnitD pBS pUE pIP 0) (pIP n)
  | succ j =>
      by_cases hjn : j = n
      · subst hjn
        have hfun : (fun y ↦ auxUnitD pBS pUE (Function.update pIP j y) j.succ) =
            fun y ↦ unitNormalize (y - pBS) := funext fun y ↦ by simp [auxUnitD_succ]
        rw [hfun, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
        exact hasFDerivAt_unitNormalize_sub (a := pBS) (hne rfl)
      · have hne' : j.succ ≠ n.succ := fun h ↦ hjn (Fin.succ_inj.mp h)
        have hfun : (fun y ↦ auxUnitD pBS pUE (Function.update pIP n y) j.succ) =
            fun _ ↦ unitNormalize (pIP j - pBS) :=
          funext fun y ↦ by simp [auxUnitD_succ, Function.update_of_ne hjn]
        rw [hfun, ite_eq_right_iff.mpr fun h ↦ (hne' h).elim]
        exact hasFDerivAt_const (𝕜 := ℝ) (unitNormalize (pIP j - pBS)) (pIP n)

private lemma auxUnitA_update_const {M : ℕ} (pBS pUE : EuclideanSpace ℝ (Fin 3))
    (pIP : Fin M → EuclideanSpace ℝ (Fin 3)) {n : Fin M} {m : Fin (M + 1)} (hm : m ≠ n.succ)
    (y : EuclideanSpace ℝ (Fin 3)) :
    auxUnitA pBS pUE (Function.update pIP n y) m = auxUnitA pBS pUE pIP m := by
  induction m using Fin.cases with
  | zero => rfl
  | succ j => simp [auxUnitA_succ, Function.update_of_ne (fun h ↦ hm (congrArg Fin.succ h))]

private lemma auxUnitD_update_const {M : ℕ} (pBS pUE : EuclideanSpace ℝ (Fin 3))
    (pIP : Fin M → EuclideanSpace ℝ (Fin 3)) {n : Fin M} {m : Fin (M + 1)} (hm : m ≠ n.succ)
    (y : EuclideanSpace ℝ (Fin 3)) :
    auxUnitD pBS pUE (Function.update pIP n y) m = auxUnitD pBS pUE pIP m := by
  induction m using Fin.cases with
  | zero => rfl
  | succ j => simp [auxUnitD_succ, Function.update_of_ne (fun h ↦ hm (congrArg Fin.succ h))]

/-- Derivative of `aoaElMat` w.r.t. the `n`-th IP position `p_n` (Appendix A-6). -/
theorem hasFDerivAt_aoaElMat_pIP {M : ℕ} (pBS pUE : EuclideanSpace ℝ (Fin 3))
    (R : Matrix (Fin 3) (Fin 3) ℝ) (pIP : Fin M → EuclideanSpace ℝ (Fin 3))
    (n : Fin M) (m : Fin (M + 1)) (hne : m = n.succ → pIP n ≠ pUE)
    (hIoo : m = n.succ → ⟪matCol R 2, auxUnitA pBS pUE pIP m⟫_ℝ ∈ Set.Ioo (-1) 1) :
    HasFDerivAt (fun y ↦ aoaElMat pBS pUE R (Function.update pIP n y) m)
      (if m = n.succ then innerSL ℝ (unitNormalizeJacobian (pIP n - pUE)
        (gradElU (matCol R 2) (auxUnitA pBS pUE pIP m))) else 0) (pIP n) := by
  by_cases hm : m = n.succ
  · subst hm
    have hu : HasFDerivAt (fun y ↦ auxUnitA pBS pUE (Function.update pIP n y) n.succ)
        (unitNormalizeJacobian (pIP n - pUE)) (pIP n) := by
      simpa using hasFDerivAt_auxUnitA_pIP pBS pUE pIP n n.succ hne
    rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
    exact (hasFDerivAt_arccos_inner_comp (matCol R 2) hu (by simpa using hIoo rfl)).congr_fderiv
      (by simpa [auxUnitA_succ] using innerSL_comp_unitNormalizeJacobian (pIP n) pUE _)
  · rw [ite_eq_right_iff.mpr fun h ↦ (hm h).elim]
    exact (hasFDerivAt_const (𝕜 := ℝ) (aoaElMat pBS pUE R pIP m)
      (pIP n)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ by
        simp [aoaElMat_def, auxUnitA_update_const pBS pUE pIP hm y])

/-- Derivative of `aoaAzMat` w.r.t. `p_n` (Appendix A-6). -/
theorem hasFDerivAt_aoaAzMat_pIP {M : ℕ} (pBS pUE : EuclideanSpace ℝ (Fin 3))
    (R : Matrix (Fin 3) (Fin 3) ℝ) (pIP : Fin M → EuclideanSpace ℝ (Fin 3))
    (n : Fin M) (m : Fin (M + 1)) (hne : m = n.succ → pIP n ≠ pUE)
    (hslit : m = n.succ → (⟪matCol R 0, auxUnitA pBS pUE pIP m⟫_ℝ : ℂ) +
      (⟪matCol R 1, auxUnitA pBS pUE pIP m⟫_ℝ : ℂ) * Complex.I ∈ Complex.slitPlane) :
    HasFDerivAt (fun y ↦ aoaAzMat pBS pUE R (Function.update pIP n y) m)
      (if m = n.succ then innerSL ℝ (unitNormalizeJacobian (pIP n - pUE)
        (gradAzU (matCol R 0) (matCol R 1) (auxUnitA pBS pUE pIP m))) else 0) (pIP n) := by
  by_cases hm : m = n.succ
  · subst hm
    have hu : HasFDerivAt (fun y ↦ auxUnitA pBS pUE (Function.update pIP n y) n.succ)
        (unitNormalizeJacobian (pIP n - pUE)) (pIP n) := by
      simpa using hasFDerivAt_auxUnitA_pIP pBS pUE pIP n n.succ hne
    rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
    exact (hasFDerivAt_arctan2_inner_comp (matCol R 0) (matCol R 1) hu
      (by simpa using hslit rfl)).congr_fderiv
      (by simpa [auxUnitA_succ] using innerSL_comp_unitNormalizeJacobian (pIP n) pUE _)
  · rw [ite_eq_right_iff.mpr fun h ↦ (hm h).elim]
    exact (hasFDerivAt_const (𝕜 := ℝ) (aoaAzMat pBS pUE R pIP m)
      (pIP n)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ by
        simp [aoaAzMat_def, auxUnitA_update_const pBS pUE pIP hm y])

/-- Derivative of `aodEl` w.r.t. `p_n` (Appendix A-6). -/
theorem hasFDerivAt_aodEl_pIP {M : ℕ} (pBS pUE : EuclideanSpace ℝ (Fin 3))
    (RBS : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (pIP : Fin M → EuclideanSpace ℝ (Fin 3))
    (n : Fin M) (m : Fin (M + 1)) (hne : m = n.succ → pIP n ≠ pBS)
    (hIoo : m = n.succ → ⟪matCol (RBS : Matrix (Fin 3) (Fin 3) ℝ) 2,
      auxUnitD pBS pUE pIP m⟫_ℝ ∈ Set.Ioo (-1) 1) :
    HasFDerivAt (fun y ↦ aodEl pBS pUE RBS (Function.update pIP n y) m)
      (if m = n.succ then innerSL ℝ (unitNormalizeJacobian (pIP n - pBS)
        (gradElU (matCol (RBS : Matrix (Fin 3) (Fin 3) ℝ) 2)
          (auxUnitD pBS pUE pIP m))) else 0) (pIP n) := by
  by_cases hm : m = n.succ
  · subst hm
    have hu : HasFDerivAt (fun y ↦ auxUnitD pBS pUE (Function.update pIP n y) n.succ)
        (unitNormalizeJacobian (pIP n - pBS)) (pIP n) := by
      simpa using hasFDerivAt_auxUnitD_pIP pBS pUE pIP n n.succ hne
    have hfun : (fun y ↦ aodEl pBS pUE RBS (Function.update pIP n y) n.succ) = fun y ↦
        Real.arccos ⟪matCol (RBS : Matrix (Fin 3) (Fin 3) ℝ) 2,
          auxUnitD pBS pUE (Function.update pIP n y) n.succ⟫_ℝ :=
      funext fun y ↦ aodEl_eq_arccos_inner pBS pUE RBS (Function.update pIP n y) n.succ
    rw [hfun, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
    exact (hasFDerivAt_arccos_inner_comp (matCol (RBS : Matrix (Fin 3) (Fin 3) ℝ) 2) hu
      (by simpa using hIoo rfl)).congr_fderiv
      (by simpa [auxUnitD_succ] using innerSL_comp_unitNormalizeJacobian (pIP n) pBS _)
  · rw [ite_eq_right_iff.mpr fun h ↦ (hm h).elim]
    exact (hasFDerivAt_const (𝕜 := ℝ) (aodEl pBS pUE RBS pIP m)
      (pIP n)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ by
        simp [aodEl_eq_arccos_inner, auxUnitD_update_const pBS pUE pIP hm y])

/-- Derivative of `aodAz` w.r.t. `p_n` (Appendix A-6). -/
theorem hasFDerivAt_aodAz_pIP {M : ℕ} (pBS pUE : EuclideanSpace ℝ (Fin 3))
    (RBS : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (pIP : Fin M → EuclideanSpace ℝ (Fin 3))
    (n : Fin M) (m : Fin (M + 1)) (hne : m = n.succ → pIP n ≠ pBS)
    (hslit : m = n.succ →
      (⟪matCol (RBS : Matrix (Fin 3) (Fin 3) ℝ) 0, auxUnitD pBS pUE pIP m⟫_ℝ : ℂ) +
        (⟪matCol (RBS : Matrix (Fin 3) (Fin 3) ℝ) 1, auxUnitD pBS pUE pIP m⟫_ℝ : ℂ) *
          Complex.I ∈ Complex.slitPlane) :
    HasFDerivAt (fun y ↦ aodAz pBS pUE RBS (Function.update pIP n y) m)
      (if m = n.succ then innerSL ℝ (unitNormalizeJacobian (pIP n - pBS)
        (gradAzU (matCol (RBS : Matrix (Fin 3) (Fin 3) ℝ) 0)
          (matCol (RBS : Matrix (Fin 3) (Fin 3) ℝ) 1) (auxUnitD pBS pUE pIP m))) else 0)
      (pIP n) := by
  by_cases hm : m = n.succ
  · subst hm
    have hu : HasFDerivAt (fun y ↦ auxUnitD pBS pUE (Function.update pIP n y) n.succ)
        (unitNormalizeJacobian (pIP n - pBS)) (pIP n) := by
      simpa using hasFDerivAt_auxUnitD_pIP pBS pUE pIP n n.succ hne
    have hfun : (fun y ↦ aodAz pBS pUE RBS (Function.update pIP n y) n.succ) = fun y ↦
        Real.arctan2
          ⟪matCol (RBS : Matrix (Fin 3) (Fin 3) ℝ) 1,
            auxUnitD pBS pUE (Function.update pIP n y) n.succ⟫_ℝ
          ⟪matCol (RBS : Matrix (Fin 3) (Fin 3) ℝ) 0,
            auxUnitD pBS pUE (Function.update pIP n y) n.succ⟫_ℝ :=
      funext fun y ↦ aodAz_eq_arctan2_inner pBS pUE RBS (Function.update pIP n y) n.succ
    rw [hfun, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
    exact (hasFDerivAt_arctan2_inner_comp (matCol (RBS : Matrix (Fin 3) (Fin 3) ℝ) 0)
      (matCol (RBS : Matrix (Fin 3) (Fin 3) ℝ) 1) hu (by simpa using hslit rfl)).congr_fderiv
      (by simpa [auxUnitD_succ] using innerSL_comp_unitNormalizeJacobian (pIP n) pBS _)
  · rw [ite_eq_right_iff.mpr fun h ↦ (hm h).elim]
    exact (hasFDerivAt_const (𝕜 := ℝ) (aodAz pBS pUE RBS pIP m)
      (pIP n)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ by
        simp [aodAz_eq_arctan2_inner, auxUnitD_update_const pBS pUE pIP hm y])

/-- Derivative of `toa` w.r.t. `p_n` (Appendix A-6). -/
theorem hasFDerivAt_toa_pIP {M : ℕ} (c : ℝ) (pBS pUE : EuclideanSpace ℝ (Fin 3))
    (pIP : Fin M → EuclideanSpace ℝ (Fin 3)) (b : ℝ) (n : Fin M) (m : Fin (M + 1))
    (hneBS : m = n.succ → pIP n ≠ pBS) (hneUE : m = n.succ → pIP n ≠ pUE) :
    HasFDerivAt (fun y ↦ toa c pBS pUE (Function.update pIP n y) b m)
      (if m = n.succ then
        c⁻¹ • innerSL ℝ (unitNormalize (pIP n - pBS) + unitNormalize (pIP n - pUE))
      else 0) (pIP n) := by
  by_cases hm : m = n.succ
  · subst hm
    have hfun : (fun y ↦ toa c pBS pUE (Function.update pIP n y) b n.succ) =
        fun y ↦ (‖y - pBS‖ + ‖y - pUE‖) * c⁻¹ + b :=
      funext fun y ↦ by simp [toa_succ, div_eq_mul_inv, norm_sub_rev pUE y]
    rw [hfun, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
    exact ((((hasFDerivAt_norm_sub (a := pBS) (hneBS rfl)).add
      (hasFDerivAt_norm_sub (a := pUE) (hneUE rfl))).mul_const c⁻¹).add_const b).congr_fderiv
      (by ext Δ; simp)
  · rw [ite_eq_right_iff.mpr fun h ↦ (hm h).elim]
    exact (hasFDerivAt_const (𝕜 := ℝ) (toa c pBS pUE pIP b m) (pIP n)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by
        induction m using Fin.cases with
        | zero => rfl
        | succ j => simp [toa_succ, Function.update_of_ne (fun h ↦ hm (congrArg Fin.succ h))])

/-- **Appendix A-7**: derivative of `toa` w.r.t. clock bias `b` equals `1`, while all angles
have derivative `0` w.r.t. `b`. -/
theorem hasDerivAt_toa_bias {M : ℕ} (c : ℝ) (pBS pUE : EuclideanSpace ℝ (Fin 3))
    (pIP : Fin M → EuclideanSpace ℝ (Fin 3)) (b : ℝ) (m : Fin (M + 1)) :
    HasDerivAt (fun b' ↦ toa c pBS pUE pIP b' m) 1 b :=
  ((hasDerivAt_id b).const_add (toa c pBS pUE pIP 0 m)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun b' ↦ by simp [toa_def])

theorem hasDerivAt_aoaElMat_bias {M : ℕ} (pBS pUE : EuclideanSpace ℝ (Fin 3))
    (R : Matrix (Fin 3) (Fin 3) ℝ) (pIP : Fin M → EuclideanSpace ℝ (Fin 3))
    (b : ℝ) (m : Fin (M + 1)) :
    HasDerivAt (fun _ : ℝ ↦ aoaElMat pBS pUE R pIP m) 0 b := hasDerivAt_const b _

theorem hasDerivAt_aoaAzMat_bias {M : ℕ} (pBS pUE : EuclideanSpace ℝ (Fin 3))
    (R : Matrix (Fin 3) (Fin 3) ℝ) (pIP : Fin M → EuclideanSpace ℝ (Fin 3))
    (b : ℝ) (m : Fin (M + 1)) :
    HasDerivAt (fun _ : ℝ ↦ aoaAzMat pBS pUE R pIP m) 0 b := hasDerivAt_const b _

theorem hasDerivAt_aodEl_bias {M : ℕ} (pBS pUE : EuclideanSpace ℝ (Fin 3))
    (RBS : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (pIP : Fin M → EuclideanSpace ℝ (Fin 3))
    (b : ℝ) (m : Fin (M + 1)) :
    HasDerivAt (fun _ : ℝ ↦ aodEl pBS pUE RBS pIP m) 0 b := hasDerivAt_const b _

theorem hasDerivAt_aodAz_bias {M : ℕ} (pBS pUE : EuclideanSpace ℝ (Fin 3))
    (RBS : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (pIP : Fin M → EuclideanSpace ℝ (Fin 3))
    (b : ℝ) (m : Fin (M + 1)) :
    HasDerivAt (fun _ : ℝ ↦ aodAz pBS pUE RBS pIP m) 0 b := hasDerivAt_const b _

end PositionAndBiasDerivatives

/-! ### 5. Channel-to-Localization Parameterization and Jacobian `Υ` (Eqs. (25)–(26)) -/

section ChannelLocalizationJacobian

/-- Index type for the `5(M + 1)` channel parameters `η = [θ_A, θ_D, τ]` (Eq. (25)). -/
abbrev ChanIdx (M : ℕ) : Type :=
  (Fin (M + 1) × Fin 2) ⊕ (Fin (M + 1) × Fin 2) ⊕ Fin (M + 1)

/-- Index type for the `3(M + 1) + 10` localization unknowns
`ξ = [vec(R_UE), p_UE, p_1, ..., p_M, b]` (Eq. (22)), column-major `(j, i) : Fin 3 × Fin 3`. -/
abbrev LocIdx (M : ℕ) : Type := (Fin 3 × Fin 3) ⊕ Fin 3 ⊕ (Fin M × Fin 3) ⊕ Unit

theorem card_chanIdx (M : ℕ) : Fintype.card (ChanIdx M) = 5 * (M + 1) := by
  simp [ChanIdx, Fintype.card_sum, Fintype.card_prod]; ring

theorem card_locIdx (M : ℕ) : Fintype.card (LocIdx M) = 3 * (M + 1) + 10 := by
  simp [LocIdx, Fintype.card_sum, Fintype.card_prod]; ring

/-- Explicit equivalence `ChanIdx M ≃ Fin (5 * (M + 1))`. -/
def chanIdxEquiv (M : ℕ) : ChanIdx M ≃ Fin (5 * (M + 1)) :=
  let eA : Fin (M + 1) × Fin 2 ≃ Fin ((M + 1) * 2) := finProdFinEquiv
  let eDT : (Fin (M + 1) × Fin 2) ⊕ Fin (M + 1) ≃ Fin ((M + 1) * 2 + (M + 1)) :=
    (eA.sumCongr (Equiv.refl (Fin (M + 1)))).trans finSumFinEquiv
  ((eA.sumCongr eDT).trans finSumFinEquiv).trans
    (finCongr (show (M + 1) * 2 + ((M + 1) * 2 + (M + 1)) = 5 * (M + 1) by ring))

/-- Explicit equivalence `LocIdx M ≃ Fin (3 * (M + 1) + 10)`. -/
def locIdxEquiv (M : ℕ) : LocIdx M ≃ Fin (3 * (M + 1) + 10) :=
  let eR : Fin 3 × Fin 3 ≃ Fin (3 * 3) := finProdFinEquiv
  let eIPB : (Fin M × Fin 3) ⊕ Unit ≃ Fin (M * 3 + 1) :=
    (finProdFinEquiv.sumCongr (Equiv.ofUnique Unit (Fin 1))).trans finSumFinEquiv
  let eRest : Fin 3 ⊕ ((Fin M × Fin 3) ⊕ Unit) ≃ Fin (3 + (M * 3 + 1)) :=
    ((Equiv.refl (Fin 3)).sumCongr eIPB).trans finSumFinEquiv
  ((eR.sumCongr eRest).trans finSumFinEquiv).trans
    (finCongr (show 3 * 3 + (3 + (M * 3 + 1)) = 3 * (M + 1) + 10 by ring))

/-- Extract the `3 × 3` rotation block `R` from `ξ : LocIdx M → ℝ` (column-major). -/
def locR {M : ℕ} (ξ : LocIdx M → ℝ) : Matrix (Fin 3) (Fin 3) ℝ := fun i j ↦ ξ (Sum.inl (j, i))

/-- Extract the UE position `p_UE` from `ξ : LocIdx M → ℝ`. -/
def locPUE {M : ℕ} (ξ : LocIdx M → ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (fun i ↦ ξ (Sum.inr (Sum.inl i)))

/-- Extract the `n`-th IP position `p_n` from `ξ : LocIdx M → ℝ`. -/
def locPIP {M : ℕ} (ξ : LocIdx M → ℝ) (n : Fin M) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (fun i ↦ ξ (Sum.inr (Sum.inr (Sum.inl (n, i)))))

/-- Extract the clock bias `b` from `ξ : LocIdx M → ℝ`. -/
def locB {M : ℕ} (ξ : LocIdx M → ℝ) : ℝ := ξ (Sum.inr (Sum.inr (Sum.inr ())))

@[simp, grind =] theorem locR_apply {M : ℕ} (ξ : LocIdx M → ℝ) (i j : Fin 3) :
    locR ξ i j = ξ (Sum.inl (j, i)) := rfl
@[simp, grind =] theorem locPUE_apply {M : ℕ} (ξ : LocIdx M → ℝ) (i : Fin 3) :
    locPUE ξ i = ξ (Sum.inr (Sum.inl i)) := rfl
@[simp, grind =] theorem locPIP_apply {M : ℕ} (ξ : LocIdx M → ℝ) (n : Fin M) (i : Fin 3) :
    locPIP ξ n i = ξ (Sum.inr (Sum.inr (Sum.inl (n, i)))) := rfl
@[simp, grind =] theorem locB_apply {M : ℕ} (ξ : LocIdx M → ℝ) :
    locB ξ = ξ (Sum.inr (Sum.inr (Sum.inr ()))) := rfl

/-- Continuous linear extraction of `locR`. -/
noncomputable def locRCLM (M : ℕ) : (LocIdx M → ℝ) →L[ℝ] Matrix (Fin 3) (Fin 3) ℝ :=
  LinearMap.mkContinuous
    { toFun := locR, map_add' := fun _ _ ↦ by ext i j; rfl
      map_smul' := fun _ _ ↦ by ext i j; rfl } 3 fun ξ ↦ by
    rw [Matrix.frobenius_norm_def]
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    have hle : ∀ i j : Fin 3, ‖locR ξ i j‖ ^ (2 : ℝ) ≤ ‖ξ‖ ^ (2 : ℝ) := fun i j ↦
      Real.rpow_le_rpow (norm_nonneg _) (norm_le_pi_norm ξ (Sum.inl (j, i))) (by norm_num)
    have hrow : ∀ i : Fin 3, (∑ j : Fin 3, ‖locR ξ i j‖ ^ (2 : ℝ)) ≤ 3 * ‖ξ‖ ^ (2 : ℝ) :=
      fun i ↦ by rw [Fin.sum_univ_three]; linarith [hle i 0, hle i 1, hle i 2]
    have hsum : (∑ i : Fin 3, ∑ j : Fin 3, ‖locR ξ i j‖ ^ (2 : ℝ)) ≤ 9 * ‖ξ‖ ^ (2 : ℝ) := by
      rw [Fin.sum_univ_three]; linarith [hrow 0, hrow 1, hrow 2]
    have hrpow : (∑ i : Fin 3, ∑ j : Fin 3, ‖locR ξ i j‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤
        (9 * ‖ξ‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) hsum (by norm_num)
    have h9 : (9 * ‖ξ‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) = 3 * ‖ξ‖ := by
      rw [Real.mul_rpow (by norm_num) (by positivity)]
      have h3 : (9 : ℝ) ^ (1 / 2 : ℝ) = 3 := by
        rw [show (9 : ℝ) = 3 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
      rw [h3, ← Real.rpow_mul (norm_nonneg _)]; norm_num
    linarith

/-- Continuous linear extraction of `locPUE`. -/
noncomputable def locPUECLM (M : ℕ) : (LocIdx M → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.mkContinuous
    { toFun := locPUE, map_add' := fun _ _ ↦ by ext i; simp
      map_smul' := fun _ _ ↦ by ext i; simp } 2 fun ξ ↦ by
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.norm_sq_eq]
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    have hle : ∀ i : Fin 3, ‖locPUE ξ i‖ ^ 2 ≤ ‖ξ‖ ^ 2 := fun i ↦
      pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm ξ (Sum.inr (Sum.inl i))) 2
    have hsum : (∑ i : Fin 3, ‖locPUE ξ i‖ ^ 2) ≤ 3 * ‖ξ‖ ^ 2 := by
      rw [Fin.sum_univ_three]; linarith [hle 0, hle 1, hle 2]
    nlinarith [sq_nonneg ‖ξ‖]

/-- Continuous linear extraction of `locPIP · n`. -/
noncomputable def locPIPCLM {M : ℕ} (n : Fin M) : (LocIdx M → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.mkContinuous
    { toFun := fun ξ ↦ locPIP ξ n, map_add' := fun _ _ ↦ by ext i; simp
      map_smul' := fun _ _ ↦ by ext i; simp } 2 fun ξ ↦ by
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.norm_sq_eq]
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    have hle : ∀ i : Fin 3, ‖locPIP ξ n i‖ ^ 2 ≤ ‖ξ‖ ^ 2 := fun i ↦
      pow_le_pow_left₀ (norm_nonneg _)
        (norm_le_pi_norm ξ (Sum.inr (Sum.inr (Sum.inl (n, i))))) 2
    have hsum : (∑ i : Fin 3, ‖locPIP ξ n i‖ ^ 2) ≤ 3 * ‖ξ‖ ^ 2 := by
      rw [Fin.sum_univ_three]; linarith [hle 0, hle 1, hle 2]
    nlinarith [sq_nonneg ‖ξ‖]

/-- Continuous linear extraction of `locB`. -/
noncomputable def locBCLM (M : ℕ) : (LocIdx M → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (Sum.inr (Sum.inr (Sum.inr ())))

@[simp] theorem locRCLM_apply {M : ℕ} (ξ : LocIdx M → ℝ) : locRCLM M ξ = locR ξ := rfl
@[simp] theorem locPUECLM_apply {M : ℕ} (ξ : LocIdx M → ℝ) : locPUECLM M ξ = locPUE ξ := rfl
@[simp] theorem locPIPCLM_apply {M : ℕ} (n : Fin M) (ξ : LocIdx M → ℝ) :
    locPIPCLM n ξ = locPIP ξ n := rfl
@[simp] theorem locBCLM_apply {M : ℕ} (ξ : LocIdx M → ℝ) : locBCLM M ξ = locB ξ := rfl

/-- Channel parameter map `η(ξ) = [θ_A(ξ), θ_D(ξ), τ(ξ)] : ℝ^{3(M+1)+10} → ℝ^{5(M+1)}`. -/
noncomputable def chanMap {M : ℕ} (c : ℝ) (pBS : EuclideanSpace ℝ (Fin 3))
    (RBS : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (ξ : LocIdx M → ℝ) : ChanIdx M → ℝ
  | Sum.inl (m, 0) => aoaAzMat pBS (locPUE ξ) (locR ξ) (locPIP ξ) m
  | Sum.inl (m, 1) => aoaElMat pBS (locPUE ξ) (locR ξ) (locPIP ξ) m
  | Sum.inr (Sum.inl (m, 0)) => aodAz pBS (locPUE ξ) RBS (locPIP ξ) m
  | Sum.inr (Sum.inl (m, 1)) => aodEl pBS (locPUE ξ) RBS (locPIP ξ) m
  | Sum.inr (Sum.inr m) => toa c pBS (locPUE ξ) (locPIP ξ) (locB ξ) m

/-- On `RUE ∈ SO(3)`, `chanMap` agrees identically with `aoaAz`, `aoaEl`, `aodAz`, `aodEl`,
and `toa`. -/
theorem chanMap_eq_of_SO3 {M : ℕ} (c : ℝ) (pBS : EuclideanSpace ℝ (Fin 3))
    (RBS RUE : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (ξ : LocIdx M → ℝ)
    (hR : locR ξ = (RUE : Matrix (Fin 3) (Fin 3) ℝ)) :
    (∀ m, chanMap c pBS RBS ξ (Sum.inl (m, 0)) = aoaAz pBS (locPUE ξ) RUE (locPIP ξ) m) ∧
    (∀ m, chanMap c pBS RBS ξ (Sum.inl (m, 1)) = aoaEl pBS (locPUE ξ) RUE (locPIP ξ) m) ∧
    (∀ m, chanMap c pBS RBS ξ (Sum.inr (Sum.inl (m, 0))) =
      aodAz pBS (locPUE ξ) RBS (locPIP ξ) m) ∧
    (∀ m, chanMap c pBS RBS ξ (Sum.inr (Sum.inl (m, 1))) =
      aodEl pBS (locPUE ξ) RBS (locPIP ξ) m) ∧
    (∀ m, chanMap c pBS RBS ξ (Sum.inr (Sum.inr m)) =
      toa c pBS (locPUE ξ) (locPIP ξ) (locB ξ) m) := by
  refine ⟨fun m ↦ ?_, fun m ↦ ?_, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩ <;> simp [chanMap, hR]

/-- Explicit `5(M+1) × (3(M+1)+10)` Jacobian matrix `Υ = ∂η / ∂ξ` (Eq. (26)). -/
noncomputable def localizationJacobian {M : ℕ} (c : ℝ) (pBS : EuclideanSpace ℝ (Fin 3))
    (RBS : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (ξ : LocIdx M → ℝ) :
    Matrix (ChanIdx M) (LocIdx M) ℝ :=
  fun row col ↦
    let R := locR ξ; let pUE := locPUE ξ; let pIP := locPIP ξ
    let rBS0 := matCol (RBS : Matrix (Fin 3) (Fin 3) ℝ) 0
    let rBS1 := matCol (RBS : Matrix (Fin 3) (Fin 3) ℝ) 1
    let rBS2 := matCol (RBS : Matrix (Fin 3) (Fin 3) ℝ) 2
    match row, col with
    | Sum.inl (m, k), Sum.inl (j, i) =>
        if k = 0 then dAoaAzDRUE pBS pUE R pIP m i j else dAoaElDRUE pBS pUE R pIP m i j
    | Sum.inl (m, k), Sum.inr (Sum.inl i) =>
        if k = 0 then (-unitNormalizeJacobian (pathArrivalTarget pBS pIP m - pUE)
          (gradAzU (matCol R 0) (matCol R 1) (auxUnitA pBS pUE pIP m))) i
        else (-unitNormalizeJacobian (pathArrivalTarget pBS pIP m - pUE)
          (gradElU (matCol R 2) (auxUnitA pBS pUE pIP m))) i
    | Sum.inl (m, k), Sum.inr (Sum.inr (Sum.inl (n, i))) => if m = n.succ then
        if k = 0 then (unitNormalizeJacobian (pIP n - pUE)
          (gradAzU (matCol R 0) (matCol R 1) (auxUnitA pBS pUE pIP m))) i
        else (unitNormalizeJacobian (pIP n - pUE)
          (gradElU (matCol R 2) (auxUnitA pBS pUE pIP m))) i else 0
    | Sum.inl (_, _), Sum.inr (Sum.inr (Sum.inr ())) => 0
    | Sum.inr (Sum.inl (_, _)), Sum.inl _ => 0
    | Sum.inr (Sum.inl (m, k)), Sum.inr (Sum.inl i) => Fin.cases (if k = 0 then
        (unitNormalizeJacobian (pUE - pBS) (gradAzU rBS0 rBS1 (auxUnitD pBS pUE pIP 0))) i
      else (unitNormalizeJacobian (pUE - pBS) (gradElU rBS2 (auxUnitD pBS pUE pIP 0))) i)
      (fun _ ↦ 0) m
    | Sum.inr (Sum.inl (m, k)), Sum.inr (Sum.inr (Sum.inl (n, i))) => if m = n.succ then
        if k = 0 then (unitNormalizeJacobian (pIP n - pBS)
          (gradAzU rBS0 rBS1 (auxUnitD pBS pUE pIP m))) i
        else (unitNormalizeJacobian (pIP n - pBS)
          (gradElU rBS2 (auxUnitD pBS pUE pIP m))) i else 0
    | Sum.inr (Sum.inl (_, _)), Sum.inr (Sum.inr (Sum.inr ())) => 0
    | Sum.inr (Sum.inr _), Sum.inl _ => 0
    | Sum.inr (Sum.inr m), Sum.inr (Sum.inl i) =>
        c⁻¹ * unitNormalize (pUE - pathArrivalTarget pBS pIP m) i
    | Sum.inr (Sum.inr m), Sum.inr (Sum.inr (Sum.inl (n, i))) =>
        if m = n.succ then c⁻¹ * (unitNormalize (pIP n - pBS) + unitNormalize (pIP n - pUE)) i
        else 0
    | Sum.inr (Sum.inr _), Sum.inr (Sum.inr (Sum.inr ())) => 1

private lemma hasFDerivAt_auxUnitA_loc {M : ℕ} (pBS : EuclideanSpace ℝ (Fin 3))
    (ξ : LocIdx M → ℝ) (m : Fin (M + 1))
    (hpBS : locPUE ξ ≠ pBS) (hpIP_UE : ∀ n : Fin M, locPIP ξ n ≠ locPUE ξ) :
    HasFDerivAt (fun η ↦ auxUnitA pBS (locPUE η) (locPIP η) m)
      (Fin.cases (-(unitNormalizeJacobian (pBS - locPUE ξ)).comp (locPUECLM M))
        (fun j ↦ (unitNormalizeJacobian (locPIP ξ j - locPUE ξ)).comp
          (locPIPCLM j - locPUECLM M)) m) ξ := by
  induction m using Fin.cases with
  | zero =>
      have hsub := ((locPUECLM M).hasFDerivAt (x := ξ)).const_sub pBS
      simpa [auxUnitA_zero, ContinuousLinearMap.comp_neg] using
        hasFDerivAt_unitNormalize_comp hsub (sub_ne_zero.mpr hpBS.symm)
  | succ j =>
      have hsub := ((locPIPCLM j).hasFDerivAt (x := ξ)).sub ((locPUECLM M).hasFDerivAt (x := ξ))
      simpa [auxUnitA_succ] using hasFDerivAt_unitNormalize_comp hsub (sub_ne_zero.mpr (hpIP_UE j))

private lemma hasFDerivAt_auxUnitD_loc {M : ℕ} (pBS : EuclideanSpace ℝ (Fin 3))
    (ξ : LocIdx M → ℝ) (m : Fin (M + 1))
    (hpBS : locPUE ξ ≠ pBS) (hpIP_BS : ∀ n : Fin M, locPIP ξ n ≠ pBS) :
    HasFDerivAt (fun η ↦ auxUnitD pBS (locPUE η) (locPIP η) m)
      (Fin.cases ((unitNormalizeJacobian (locPUE ξ - pBS)).comp (locPUECLM M))
        (fun j ↦ (unitNormalizeJacobian (locPIP ξ j - pBS)).comp (locPIPCLM j)) m) ξ := by
  induction m using Fin.cases with
  | zero =>
      have hsub := ((locPUECLM M).hasFDerivAt (x := ξ)).sub_const pBS
      simpa [auxUnitD_zero] using hasFDerivAt_unitNormalize_comp hsub (sub_ne_zero.mpr hpBS)
  | succ j =>
      have hsub := ((locPIPCLM j).hasFDerivAt (x := ξ)).sub_const pBS
      simpa [auxUnitD_succ] using hasFDerivAt_unitNormalize_comp hsub (sub_ne_zero.mpr (hpIP_BS j))

private lemma sum_locIdx_eq {M : ℕ} (f : LocIdx M → ℝ) :
    (∑ col : LocIdx M, f col) =
      (∑ j : Fin 3, ∑ i : Fin 3, f (Sum.inl (j, i))) +
      (∑ i : Fin 3, f (Sum.inr (Sum.inl i))) +
      (∑ n : Fin M, ∑ i : Fin 3, f (Sum.inr (Sum.inr (Sum.inl (n, i))))) +
      f (Sum.inr (Sum.inr (Sum.inr ()))) := by
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_unique, add_assoc]

private lemma sum_inner_euclidean (v Δ : EuclideanSpace ℝ (Fin 3)) :
    (∑ i : Fin 3, v i * Δ i) = ⟪v, Δ⟫_ℝ := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]

private lemma sum_pUE_eq {M : ℕ} (v : EuclideanSpace ℝ (Fin 3)) (Δ : LocIdx M → ℝ) :
    (∑ i : Fin 3, v i * Δ (Sum.inr (Sum.inl i))) = ⟪v, locPUE Δ⟫_ℝ :=
  sum_inner_euclidean v (locPUE Δ)

private lemma sum_grad_R_eq {M : ℕ} (G : Matrix (Fin 3) (Fin 3) ℝ) (Δ : LocIdx M → ℝ) :
    (∑ j : Fin 3, ∑ i : Fin 3, G i j * Δ (Sum.inl (j, i))) = frobInnerCLM G (locR Δ) := by
  rw [frobInnerCLM_apply, Finset.sum_comm]; rfl

private lemma sum_pIP_ite_eq {M : ℕ} (j : Fin M) (v : Fin M → EuclideanSpace ℝ (Fin 3))
    (Δ : LocIdx M → ℝ) :
    (∑ n : Fin M, ∑ i : Fin 3,
      (if j.succ = n.succ then v n i else 0) * Δ (Sum.inr (Sum.inr (Sum.inl (n, i))))) =
      ⟪v j, locPIP Δ j⟫_ℝ := by
  have hterm : ∀ n : Fin M, (∑ i : Fin 3,
      (if j.succ = n.succ then v n i else 0) * Δ (Sum.inr (Sum.inr (Sum.inl (n, i))))) =
      if n = j then ⟪v j, locPIP Δ j⟫_ℝ else 0 := fun n ↦ by
    by_cases hnj : n = j
    · subst hnj
      simp only [ite_true]
      exact sum_inner_euclidean (v n) (locPIP Δ n)
    · have hne : j.succ ≠ n.succ := fun h ↦ hnj (Fin.succ_inj.mp h).symm
      simp [hne, hnj]
  simp_rw [hterm]; simp

private lemma sum_pIP_zero_ite_eq {M : ℕ} (f : Fin M → Fin 3 → ℝ) (Δ : LocIdx M → ℝ) :
    (∑ n : Fin M, ∑ i : Fin 3,
      (if (0 : Fin (M + 1)) = n.succ then f n i else 0) *
        Δ (Sum.inr (Sum.inr (Sum.inl (n, i))))) = 0 := by
  have hne (n : Fin M) : (0 : Fin (M + 1)) ≠ n.succ := (Fin.succ_ne_zero n).symm
  simp [hne]

private lemma fin2_one_ne_zero : (1 : Fin 2) ≠ 0 := by decide

private lemma hasFDerivAt_chanMap_aoaAz {M : ℕ} (c : ℝ) (pBS : EuclideanSpace ℝ (Fin 3))
    (RBS : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (ξ : LocIdx M → ℝ) (m : Fin (M + 1))
    (hpBS : locPUE ξ ≠ pBS) (hpIP_UE : ∀ n : Fin M, locPIP ξ n ≠ locPUE ξ)
    (hAoaAz : (⟪matCol (locR ξ) 0, auxUnitA pBS (locPUE ξ) (locPIP ξ) m⟫_ℝ : ℂ) +
      (⟪matCol (locR ξ) 1, auxUnitA pBS (locPUE ξ) (locPIP ξ) m⟫_ℝ : ℂ) *
        Complex.I ∈ Complex.slitPlane) :
    HasFDerivAt (fun η ↦ chanMap c pBS RBS η (Sum.inl (m, 0)))
      ((ContinuousLinearMap.proj (Sum.inl (m, 0))).comp
        ((localizationJacobian c pBS RBS ξ).mulVecLin.toContinuousLinearMap)) ξ := by
  have hInnerA : ∀ k : Fin 3,
      HasFDerivAt (fun η ↦ ⟪matCol (locR η) k, auxUnitA pBS (locPUE η) (locPIP η) m⟫_ℝ)
        ((fderivInnerCLM ℝ (matCol (locR ξ) k, auxUnitA pBS (locPUE ξ) (locPIP ξ) m)).comp
          (((matColCLM k).comp (locRCLM M)).prod
            (Fin.cases (-(unitNormalizeJacobian (pBS - locPUE ξ)).comp (locPUECLM M))
              (fun j ↦ (unitNormalizeJacobian (locPIP ξ j - locPUE ξ)).comp
                (locPIPCLM j - locPUECLM M)) m))) ξ :=
    fun k ↦ (((matColCLM k).comp (locRCLM M)).hasFDerivAt (x := ξ)).inner ℝ
      (hasFDerivAt_auxUnitA_loc pBS ξ m hpBS hpIP_UE)
  have h0 := hasFDerivAt_arctan2_comp (hInnerA 1) (hInnerA 0) hAoaAz
  change HasFDerivAt (fun η ↦ chanMap c pBS RBS η (Sum.inl (m, 0))) _ ξ at h0
  refine h0.congr_fderiv ?_
  ext Δ
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
    sub_apply, smul_apply, smul_eq_mul, fderivInnerCLM_apply, ContinuousLinearMap.prod_apply,
    matColCLM_apply, locRCLM_apply]
  rw [sum_locIdx_eq]
  simp only [localizationJacobian, ite_true, zero_mul, add_zero, sum_grad_R_eq,
    frob_dAoaAzDRUE]
  induction m using Fin.cases with
  | zero =>
      rw [sum_pIP_zero_ite_eq, add_zero, sum_pUE_eq]
      simp only [Fin.cases_zero, neg_apply, ContinuousLinearMap.comp_apply, locPUECLM_apply,
        pathArrivalTarget_zero, inner_neg_left, inner_neg_right, ← unitNormalizeJacobian_symm]
      rw [inner_gradAzU]; ring
  | succ j =>
      rw [sum_pUE_eq, sum_pIP_ite_eq]
      simp only [Fin.cases_succ, ContinuousLinearMap.comp_apply, sub_apply, locPIPCLM_apply,
        locPUECLM_apply, pathArrivalTarget_succ, inner_neg_left, ← unitNormalizeJacobian_symm,
        map_sub, inner_sub_right]
      rw [inner_gradAzU, inner_gradAzU]; ring

private lemma hasFDerivAt_chanMap_aoaEl {M : ℕ} (c : ℝ) (pBS : EuclideanSpace ℝ (Fin 3))
    (RBS : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (ξ : LocIdx M → ℝ) (m : Fin (M + 1))
    (hpBS : locPUE ξ ≠ pBS) (hpIP_UE : ∀ n : Fin M, locPIP ξ n ≠ locPUE ξ)
    (hAoaEl : ⟪matCol (locR ξ) 2, auxUnitA pBS (locPUE ξ) (locPIP ξ) m⟫_ℝ ∈ Set.Ioo (-1) 1) :
    HasFDerivAt (fun η ↦ chanMap c pBS RBS η (Sum.inl (m, 1)))
      ((ContinuousLinearMap.proj (Sum.inl (m, 1))).comp
        ((localizationJacobian c pBS RBS ξ).mulVecLin.toContinuousLinearMap)) ξ := by
  have hInnerA := (((matColCLM 2).comp (locRCLM M)).hasFDerivAt (x := ξ)).inner ℝ
    (hasFDerivAt_auxUnitA_loc pBS ξ m hpBS hpIP_UE)
  have h1 := hasFDerivAt_arccos_comp hInnerA hAoaEl
  change HasFDerivAt (fun η ↦ chanMap c pBS RBS η (Sum.inl (m, 1))) _ ξ at h1
  refine h1.congr_fderiv ?_; ext Δ
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
    smul_apply, smul_eq_mul, fderivInnerCLM_apply, ContinuousLinearMap.prod_apply,
    matColCLM_apply, locRCLM_apply]
  rw [sum_locIdx_eq]
  simp only [localizationJacobian, fin2_one_ne_zero, ite_false, zero_mul, add_zero,
    sum_grad_R_eq, frob_dAoaElDRUE]
  induction m using Fin.cases with
  | zero =>
      rw [sum_pIP_zero_ite_eq, add_zero, sum_pUE_eq]
      simp only [Fin.cases_zero, neg_apply, ContinuousLinearMap.comp_apply, locPUECLM_apply,
        pathArrivalTarget_zero, inner_neg_left, inner_neg_right, ← unitNormalizeJacobian_symm]
      rw [inner_gradElU]; ring
  | succ j =>
      rw [sum_pUE_eq, sum_pIP_ite_eq]
      simp only [Fin.cases_succ, ContinuousLinearMap.comp_apply, sub_apply, locPIPCLM_apply,
        locPUECLM_apply, pathArrivalTarget_succ, inner_neg_left, ← unitNormalizeJacobian_symm,
        map_sub, inner_sub_right]
      rw [inner_gradElU, inner_gradElU]; ring

private lemma hasFDerivAt_chanMap_aodAz {M : ℕ} (c : ℝ) (pBS : EuclideanSpace ℝ (Fin 3))
    (RBS : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (ξ : LocIdx M → ℝ) (m : Fin (M + 1))
    (hpBS : locPUE ξ ≠ pBS) (hpIP_BS : ∀ n : Fin M, locPIP ξ n ≠ pBS)
    (hAodAz : (⟪matCol (RBS : Matrix (Fin 3) (Fin 3) ℝ) 0,
      auxUnitD pBS (locPUE ξ) (locPIP ξ) m⟫_ℝ : ℂ) +
      (⟪matCol (RBS : Matrix (Fin 3) (Fin 3) ℝ) 1,
        auxUnitD pBS (locPUE ξ) (locPIP ξ) m⟫_ℝ : ℂ) * Complex.I ∈ Complex.slitPlane) :
    HasFDerivAt (fun η ↦ chanMap c pBS RBS η (Sum.inr (Sum.inl (m, 0))))
      ((ContinuousLinearMap.proj (Sum.inr (Sum.inl (m, 0)))).comp
        ((localizationJacobian c pBS RBS ξ).mulVecLin.toContinuousLinearMap)) ξ := by
  have hInnerD : ∀ k : Fin 3,
      HasFDerivAt (fun η ↦ ⟪matCol (RBS : Matrix (Fin 3) (Fin 3) ℝ) k,
          auxUnitD pBS (locPUE η) (locPIP η) m⟫_ℝ)
        ((innerSL ℝ (matCol (RBS : Matrix (Fin 3) (Fin 3) ℝ) k)).comp
          (Fin.cases ((unitNormalizeJacobian (locPUE ξ - pBS)).comp (locPUECLM M))
            (fun j ↦ (unitNormalizeJacobian (locPIP ξ j - pBS)).comp (locPIPCLM j)) m)) ξ :=
    fun k ↦ (hasFDerivAt_inner_right _ _).comp ξ
      (hasFDerivAt_auxUnitD_loc pBS ξ m hpBS hpIP_BS)
  have h0 := hasFDerivAt_arctan2_comp (hInnerD 1) (hInnerD 0) hAodAz
  have hfun : (fun η : LocIdx M → ℝ ↦ chanMap c pBS RBS η (Sum.inr (Sum.inl (m, 0)))) =
      fun η ↦ Real.arctan2
        ⟪matCol (RBS : Matrix (Fin 3) (Fin 3) ℝ) 1, auxUnitD pBS (locPUE η) (locPIP η) m⟫_ℝ
        ⟪matCol (RBS : Matrix (Fin 3) (Fin 3) ℝ) 0, auxUnitD pBS (locPUE η) (locPIP η) m⟫_ℝ :=
    funext fun η ↦ aodAz_eq_arctan2_inner pBS (locPUE η) RBS (locPIP η) m
  rw [hfun]; refine h0.congr_fderiv ?_; ext Δ
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
    sub_apply, smul_apply, smul_eq_mul, innerSL_apply_apply]
  rw [sum_locIdx_eq]
  simp only [localizationJacobian, ite_true, zero_mul, Finset.sum_const_zero, zero_add, add_zero]
  induction m using Fin.cases with
  | zero =>
      simp only [Fin.cases_zero]
      rw [sum_pIP_zero_ite_eq, add_zero, sum_pUE_eq]
      simp only [ContinuousLinearMap.comp_apply, locPUECLM_apply, ← unitNormalizeJacobian_symm]
      rw [inner_gradAzU]; ring
  | succ j =>
      rw [sum_pIP_ite_eq]
      simp only [Fin.cases_succ, zero_mul, Finset.sum_const_zero, zero_add,
        ContinuousLinearMap.comp_apply, locPIPCLM_apply, ← unitNormalizeJacobian_symm]
      rw [inner_gradAzU]; ring

private lemma hasFDerivAt_chanMap_aodEl {M : ℕ} (c : ℝ) (pBS : EuclideanSpace ℝ (Fin 3))
    (RBS : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (ξ : LocIdx M → ℝ) (m : Fin (M + 1))
    (hpBS : locPUE ξ ≠ pBS) (hpIP_BS : ∀ n : Fin M, locPIP ξ n ≠ pBS)
    (hAodEl : ⟪matCol (RBS : Matrix (Fin 3) (Fin 3) ℝ) 2,
      auxUnitD pBS (locPUE ξ) (locPIP ξ) m⟫_ℝ ∈ Set.Ioo (-1) 1) :
    HasFDerivAt (fun η ↦ chanMap c pBS RBS η (Sum.inr (Sum.inl (m, 1))))
      ((ContinuousLinearMap.proj (Sum.inr (Sum.inl (m, 1)))).comp
        ((localizationJacobian c pBS RBS ξ).mulVecLin.toContinuousLinearMap)) ξ := by
  have hInnerD := (hasFDerivAt_inner_right (matCol (RBS : Matrix (Fin 3) (Fin 3) ℝ) 2) _).comp
    ξ (hasFDerivAt_auxUnitD_loc pBS ξ m hpBS hpIP_BS)
  have h1 := hasFDerivAt_arccos_comp hInnerD hAodEl
  have hfun : (fun η : LocIdx M → ℝ ↦ chanMap c pBS RBS η (Sum.inr (Sum.inl (m, 1)))) =
      fun η ↦ Real.arccos
        ⟪matCol (RBS : Matrix (Fin 3) (Fin 3) ℝ) 2, auxUnitD pBS (locPUE η) (locPIP η) m⟫_ℝ :=
    funext fun η ↦ aodEl_eq_arccos_inner pBS (locPUE η) RBS (locPIP η) m
  rw [hfun]; refine h1.congr_fderiv ?_; ext Δ
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
    smul_apply, smul_eq_mul, innerSL_apply_apply, Function.comp_apply]
  rw [sum_locIdx_eq]
  simp only [localizationJacobian, fin2_one_ne_zero, ite_false, zero_mul, Finset.sum_const_zero,
    zero_add, add_zero]
  induction m using Fin.cases with
  | zero =>
      simp only [Fin.cases_zero]
      rw [sum_pIP_zero_ite_eq, add_zero, sum_pUE_eq]
      simp only [ContinuousLinearMap.comp_apply, locPUECLM_apply, ← unitNormalizeJacobian_symm]
      rw [inner_gradElU]
  | succ j =>
      rw [sum_pIP_ite_eq]
      simp only [Fin.cases_succ, zero_mul, Finset.sum_const_zero, zero_add,
        ContinuousLinearMap.comp_apply, locPIPCLM_apply, ← unitNormalizeJacobian_symm]
      rw [inner_gradElU]

private lemma hasFDerivAt_chanMap_toa {M : ℕ} (c : ℝ) (pBS : EuclideanSpace ℝ (Fin 3))
    (RBS : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (ξ : LocIdx M → ℝ) (m : Fin (M + 1))
    (hpBS : locPUE ξ ≠ pBS) (hpIP_UE : ∀ n : Fin M, locPIP ξ n ≠ locPUE ξ)
    (hpIP_BS : ∀ n : Fin M, locPIP ξ n ≠ pBS) :
    HasFDerivAt (fun η ↦ chanMap c pBS RBS η (Sum.inr (Sum.inr m)))
      ((ContinuousLinearMap.proj (Sum.inr (Sum.inr m))).comp
        ((localizationJacobian c pBS RBS ξ).mulVecLin.toContinuousLinearMap)) ξ := by
  induction m using Fin.cases with
  | zero =>
      have hfun : (fun η : LocIdx M → ℝ ↦ chanMap c pBS RBS η (Sum.inr (Sum.inr 0))) =
          fun η ↦ ‖locPUE η - pBS‖ * c⁻¹ + locB η :=
        funext fun η ↦ by simp [chanMap, toa_zero, div_eq_mul_inv]
      rw [hfun]
      have hsub := ((locPUECLM M).hasFDerivAt (x := ξ)).sub_const pBS
      have h := ((hasFDerivAt_norm_comp hsub (sub_ne_zero.mpr hpBS)).mul_const c⁻¹).add
        ((locBCLM M).hasFDerivAt (x := ξ))
      refine h.congr_fderiv ?_; ext Δ
      simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
        locPUECLM_apply, locBCLM_apply, ContinuousLinearMap.proj_apply, locB_apply,
        LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
        smul_eq_mul]
      rw [sum_locIdx_eq]
      simp only [localizationJacobian, pathArrivalTarget_zero, zero_mul, Finset.sum_const_zero,
        zero_add, one_mul, sum_pIP_zero_ite_eq, add_zero, mul_assoc, ← Finset.mul_sum, sum_pUE_eq]
  | succ j =>
      have hfun : (fun η : LocIdx M → ℝ ↦ chanMap c pBS RBS η (Sum.inr (Sum.inr j.succ))) =
          fun η ↦ (‖locPIP η j - pBS‖ + ‖locPIP η j - locPUE η‖) * c⁻¹ + locB η :=
        funext fun η ↦ by
          simp [chanMap, toa_succ, div_eq_mul_inv, norm_sub_rev (locPUE η) (locPIP η j)]
      rw [hfun]
      have h1 := hasFDerivAt_norm_comp (((locPIPCLM j).hasFDerivAt (x := ξ)).sub_const pBS)
        (sub_ne_zero.mpr (hpIP_BS j))
      have h2 := hasFDerivAt_norm_comp
        (((locPIPCLM j).hasFDerivAt (x := ξ)).sub ((locPUECLM M).hasFDerivAt (x := ξ)))
        (sub_ne_zero.mpr (hpIP_UE j))
      have h := ((h1.add h2).mul_const c⁻¹).add ((locBCLM M).hasFDerivAt (x := ξ))
      refine h.congr_fderiv ?_; ext Δ
      simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
        sub_apply, Pi.sub_apply, locPIPCLM_apply, locPUECLM_apply, locBCLM_apply, locB_apply,
        ContinuousLinearMap.proj_apply, LinearMap.coe_toContinuousLinearMap',
        Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, smul_eq_mul]
      rw [sum_locIdx_eq]
      simp only [localizationJacobian, pathArrivalTarget_succ, zero_mul, Finset.sum_const_zero,
        zero_add, one_mul]
      have hterm : ∀ n : Fin M, (∑ i : Fin 3,
          (if j.succ = n.succ then
            c⁻¹ * (unitNormalize (locPIP ξ n - pBS) + unitNormalize (locPIP ξ n - locPUE ξ)) i
          else 0) * Δ (Sum.inr (Sum.inr (Sum.inl (n, i))))) =
          if n = j then c⁻¹ *
            ⟪unitNormalize (locPIP ξ j - pBS) + unitNormalize (locPIP ξ j - locPUE ξ),
              locPIP Δ j⟫_ℝ
          else 0 := fun n ↦ by
        by_cases hnj : n = j
        · subst hnj; simp only [ite_true, mul_assoc, ← Finset.mul_sum]
          congr 1; exact sum_inner_euclidean _ (locPIP Δ n)
        · have hne : j.succ ≠ n.succ := fun h ↦ hnj (Fin.succ_inj.mp h).symm
          simp [hne, hnj]
      simp_rw [hterm]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, mul_assoc, ← Finset.mul_sum]
      rw [sum_pUE_eq]
      simp only [inner_add_left, inner_sub_right, ← neg_sub (locPUE ξ) (locPIP ξ j),
        unitNormalize_neg, inner_neg_left]
      ring

/-- **Master Jacobian Theorem (Eq. (26))**: at any non-singular geometry configuration `ξ`,
`chanMap` is Fréchet differentiable with derivative
`Matrix.mulVecLin (localizationJacobian ...)`. -/
theorem hasFDerivAt_chanMap {M : ℕ} (c : ℝ) (pBS : EuclideanSpace ℝ (Fin 3))
    (RBS : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (ξ : LocIdx M → ℝ)
    (hpBS : locPUE ξ ≠ pBS) (hpIP_UE : ∀ n : Fin M, locPIP ξ n ≠ locPUE ξ)
    (hpIP_BS : ∀ n : Fin M, locPIP ξ n ≠ pBS)
    (hAoaEl : ∀ m : Fin (M + 1),
      ⟪matCol (locR ξ) 2, auxUnitA pBS (locPUE ξ) (locPIP ξ) m⟫_ℝ ∈ Set.Ioo (-1) 1)
    (hAoaAz : ∀ m : Fin (M + 1),
      (⟪matCol (locR ξ) 0, auxUnitA pBS (locPUE ξ) (locPIP ξ) m⟫_ℝ : ℂ) +
        (⟪matCol (locR ξ) 1, auxUnitA pBS (locPUE ξ) (locPIP ξ) m⟫_ℝ : ℂ) *
          Complex.I ∈ Complex.slitPlane)
    (hAodEl : ∀ m : Fin (M + 1),
      ⟪matCol (RBS : Matrix (Fin 3) (Fin 3) ℝ) 2,
        auxUnitD pBS (locPUE ξ) (locPIP ξ) m⟫_ℝ ∈ Set.Ioo (-1) 1)
    (hAodAz : ∀ m : Fin (M + 1),
      (⟪matCol (RBS : Matrix (Fin 3) (Fin 3) ℝ) 0,
        auxUnitD pBS (locPUE ξ) (locPIP ξ) m⟫_ℝ : ℂ) +
        (⟪matCol (RBS : Matrix (Fin 3) (Fin 3) ℝ) 1,
          auxUnitD pBS (locPUE ξ) (locPIP ξ) m⟫_ℝ : ℂ) *
          Complex.I ∈ Complex.slitPlane) :
    HasFDerivAt (chanMap c pBS RBS)
      ((localizationJacobian c pBS RBS ξ).mulVecLin.toContinuousLinearMap) ξ := by
  rw [hasFDerivAt_pi']
  rintro (⟨m, k⟩ | ⟨m, k⟩ | m)
  · fin_cases k <;> dsimp
    · exact hasFDerivAt_chanMap_aoaAz c pBS RBS ξ m hpBS hpIP_UE (hAoaAz m)
    · exact hasFDerivAt_chanMap_aoaEl c pBS RBS ξ m hpBS hpIP_UE (hAoaEl m)
  · fin_cases k <;> dsimp
    · exact hasFDerivAt_chanMap_aodAz c pBS RBS ξ m hpBS hpIP_BS (hAodAz m)
    · exact hasFDerivAt_chanMap_aodEl c pBS RBS ξ m hpBS hpIP_BS (hAodEl m)
  · exact hasFDerivAt_chanMap_toa c pBS RBS ξ m hpBS hpIP_UE hpIP_BS

end ChannelLocalizationJacobian

end Papers.arxiv_2204_05189
