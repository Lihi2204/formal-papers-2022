module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satyabrata Majee, Amit Maji, "Wold-type
   decomposition for Un-twisted contractions", arXiv:2207.02115,
   https://arxiv.org/abs/2207.02115, DOI: https://doi.org/10.1016/j.jmaa.2023.127148. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OperatorDilation.HardyMultiplier
public import Papers.arxiv_2207_02115.TwistedTuple

import TauCeti.Analysis.InnerProductSpace.HilbertSum
import TauCeti.Analysis.Normed.Lp.Reindex

/-!
# Vector-Valued Bidisk Hardy-Space Model and Bilateral Shift (`arXiv:2207.02115`, §3)

Formalization of Example 3.5 (lines 693–767) of Satyabrata Majee and Amit Maji,
*Wold-type decomposition for $\mathcal{U}_n$-twisted contractions* (`arXiv:2207.02115`),
constructed on the canonical vector-valued bidisk Hardy space `HardyMultidisk.HardySpace (Fin 2) E`
and sequence space `lp (fun _ : ℤ ↦ ℂ) 2` under standard Lean axioms:

* Weighted coordinate shifts `bidiskWeightedShiftFst` ($M_{z_1}^{\alpha_1}$) and
  `bidiskWeightedShiftSnd` ($M_{z_2}^{\alpha_2}$), diagonal unitary power `diagUnitaryPow`
  ($D[U]$), constant fiber twist `widetildeU` ($I_{H^2(\mathbb{D}^2)} \otimes U^*$), and
  twisted shift `twistedBidiskSnd` ($M_{z_2}^{\alpha_2} D[U]$), proving
  `IsDoublyTwistedWith`, `IsDoublyTwistedContraction` for `‖α₁‖ ≤ 1, ‖α₂‖ ≤ 1`, and
  `IsDoublyTwistedIsometry` for `‖α₁‖ = 1, ‖α₂‖ = 1`.
* Concrete non-commuting instantiation on $\ell^2(\mathbb{Z})$ via the bilateral shift
  `bilateralShiftZ`.

## Main declarations

* `Papers.«arxiv-2207.02115».bidiskWeightedShiftFst`,
  `Papers.«arxiv-2207.02115».bidiskWeightedShiftSnd`,
  `Papers.«arxiv-2207.02115».diagUnitaryPow`,
  `Papers.«arxiv-2207.02115».widetildeU`,
  `Papers.«arxiv-2207.02115».twistedBidiskSnd`,
  `Papers.«arxiv-2207.02115».isDoublyTwistedWith_vectorBidisk`,
  `Papers.«arxiv-2207.02115».isDoublyTwistedContraction_vectorBidisk`,
  `Papers.«arxiv-2207.02115».isDoublyTwistedIsometry_vectorBidisk`.
* `Papers.«arxiv-2207.02115».bilateralShiftZ`,
  `Papers.«arxiv-2207.02115».bilateralShiftZ_mem_unitary`,
  `Papers.«arxiv-2207.02115».isDoublyTwistedContraction_bilateralShiftBidisk`,
  `Papers.«arxiv-2207.02115».bilateralShiftBidisk_not_commute`.

## Source correspondence

Corresponds to `main.tex` (Section 3, Example 3.5, lines 693–767):
* Example 3.5 (lines 693–767): `bidiskWeightedShiftFst`, `bidiskWeightedShiftSnd`,
  `diagUnitaryPow`, `widetildeU`, `twistedBidiskSnd`,
  `bidiskWeightedShiftFst_comp_twistedBidiskSnd`,
  `bidiskWeightedShiftFst_adjoint_comp_twistedBidiskSnd`,
  `isDoublyTwistedWith_vectorBidisk`, `isDoublyTwistedContraction_vectorBidisk`,
  `isDoublyTwistedIsometry_vectorBidisk`, `bilateralShiftZ`,
  `isDoublyTwistedContraction_bilateralShiftBidisk`, `bilateralShiftBidisk_not_commute`.
-/

public section

namespace Papers.arxiv_2207_02115

open ContinuousLinearMap HardyMultidisk OperatorDilation
open scoped ENNReal InnerProduct InnerProductSpace lp

section Helpers

private lemma one_comp_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A : H →L[ℂ] H) : (1 : H →L[ℂ] H) ∘L A = A := one_mul A

private lemma comp_one_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A : H →L[ℂ] H) : A ∘L (1 : H →L[ℂ] H) = A := mul_one A

private lemma adjoint_smul_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (c : ℂ) (A : H →L[ℂ] H) : (c • A)† = star c • (A†) := by
  rw [← star_eq_adjoint, star_smul, star_eq_adjoint]

private lemma opNorm_le_one_of_isometry {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {V : E →L[ℂ] F} (hV : Isometry V) : ‖V‖ ≤ 1 :=
  opNorm_le_bound V zero_le_one fun x ↦ by rw [one_mul, hV.norm_map_of_map_zero (map_zero V)]

private lemma opNorm_le_one_of_mem_unitary {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {U : H →L[ℂ] H}
    (hU : U ∈ unitary (H →L[ℂ] H)) : ‖U‖ ≤ 1 := by
  have h1 : U† ∘L U = 1 := by
    have h := (Unitary.mem_iff.mp hU).1
    rwa [star_eq_adjoint, ContinuousLinearMap.mul_def] at h
  exact opNorm_le_one_of_isometry ((isometry_iff_adjoint_comp_self U).mpr h1)

private lemma isometry_smul_of_norm_eq_one {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {α : ℂ} (hα : ‖α‖ = 1) {V : E →L[ℂ] F}
    (hV : Isometry V) : Isometry (α • V) :=
  AddMonoidHomClass.isometry_of_norm (α • V) fun x ↦ by
    rw [smul_apply, norm_smul, hα, one_mul, hV.norm_map_of_map_zero (map_zero V)]


end Helpers

section MapCoeffHelpers

private lemma mapCoeffCLM_eq_ampliation {ι E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] (T : E₁ →L[ℂ] E₂) :
    mapCoeffCLM ι T = lp.ampliation (ι →₀ ℕ) 2 T := by
  ext f α; simp

private lemma mapCoeffCLM_comp {ι E₁ E₂ E₃ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂]
    [NormedAddCommGroup E₃] [InnerProductSpace ℂ E₃]
    (A : E₂ →L[ℂ] E₃) (B : E₁ →L[ℂ] E₂) :
    mapCoeffCLM ι (A ∘L B) = mapCoeffCLM ι A ∘L mapCoeffCLM ι B := by
  ext f α; simp

private lemma mapCoeffCLM_one {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] :
    mapCoeffCLM ι (1 : E →L[ℂ] E) = 1 := by
  ext f α; simp

private lemma adjoint_mapCoeffCLM {ι E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] [CompleteSpace E₂]
    (T : E₁ →L[ℂ] E₂) : (mapCoeffCLM ι T)† = mapCoeffCLM ι (T†) := by
  rw [mapCoeffCLM_eq_ampliation, mapCoeffCLM_eq_ampliation, lp.adjoint_ampliation]


end MapCoeffHelpers

section VectorBidiskExample

/-- First weighted coordinate shift `M_{z₁}^{α₁} := α₁ • coordShift (Fin 2) E 0` on
`HardySpace (Fin 2) E`. -/
noncomputable def bidiskWeightedShiftFst (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (α₁ : ℂ) : HardySpace (Fin 2) E →L[ℂ] HardySpace (Fin 2) E :=
  α₁ • coordShift (Fin 2) E 0

/-- Second weighted coordinate shift `M_{z₂}^{α₂} := α₂ • coordShift (Fin 2) E 1` on
`HardySpace (Fin 2) E`. -/
noncomputable def bidiskWeightedShiftSnd (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (α₂ : ℂ) : HardySpace (Fin 2) E →L[ℂ] HardySpace (Fin 2) E :=
  α₂ • coordShift (Fin 2) E 1

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Diagonal unitary power operator `D[U]` on `HardySpace (Fin 2) E`, sending
`z₁^{m₁} z₂^{m₂} η ↦ z₁^{m₁} z₂^{m₂} (U^{m₁} η)`. -/
noncomputable def diagUnitaryPow (U : E →L[ℂ] E) (hU : U ∈ unitary (E →L[ℂ] E)) :
    HardySpace (Fin 2) E →L[ℂ] HardySpace (Fin 2) E :=
  lp.mapCLM 2 (fun m : Fin 2 →₀ ℕ ↦ U ^ (m 0)) zero_le_one
    fun m ↦ opNorm_le_one_of_mem_unitary (Submonoid.pow_mem _ hU (m 0))

@[simp, grind =]
theorem diagUnitaryPow_apply_coe (U : E →L[ℂ] E) (hU : U ∈ unitary (E →L[ℂ] E))
    (f : HardySpace (Fin 2) E) (m : Fin 2 →₀ ℕ) :
    diagUnitaryPow U hU f m = (U ^ (m 0)) (f m) := by rfl

@[simp, grind =]
theorem diagUnitaryPow_monomialVec (U : E →L[ℂ] E) (hU : U ∈ unitary (E →L[ℂ] E))
    (m : Fin 2 →₀ ℕ) (η : E) :
    diagUnitaryPow U hU (monomialVec (Fin 2) m η) = monomialVec (Fin 2) m ((U ^ (m 0)) η) := by
  classical
  rw [diagUnitaryPow, monomialVec_def, monomialVec_def, lp.mapCLM_single]

/-- `diagUnitaryPow U hU` is unitary on `HardySpace (Fin 2) E`. -/
theorem diagUnitaryPow_mem_unitary (U : E →L[ℂ] E) (hU : U ∈ unitary (E →L[ℂ] E)) :
    diagUnitaryPow U hU ∈ unitary (HardySpace (Fin 2) E →L[ℂ] HardySpace (Fin 2) E) := by
  have hbound : ∀ m : Fin 2 →₀ ℕ, ‖U ^ (m 0)‖ ≤ 1 :=
    fun m ↦ opNorm_le_one_of_mem_unitary (Submonoid.pow_mem _ hU (m 0))
  have hadj_bound : ∀ m : Fin 2 →₀ ℕ, ‖(U ^ (m 0))†‖ ≤ 1 := fun m ↦ by
    simpa only [ContinuousLinearMap.adjoint.norm_map] using hbound m
  rw [Unitary.mem_iff, star_eq_adjoint]
  dsimp only [diagUnitaryPow]
  rw [lp.adjoint_mapCLM _ zero_le_one hbound zero_le_one hadj_bound]
  have hc1 : ∀ m : Fin 2 →₀ ℕ, ‖(U ^ (m 0))† ∘L (U ^ (m 0))‖ ≤ 1 := fun m ↦
    (opNorm_comp_le _ _).trans
      ((mul_le_mul (hadj_bound m) (hbound m) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))
  have hc2 : ∀ m : Fin 2 →₀ ℕ, ‖(U ^ (m 0)) ∘L (U ^ (m 0))†‖ ≤ 1 := fun m ↦
    (opNorm_comp_le _ _).trans
      ((mul_le_mul (hbound m) (hadj_bound m) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))
  constructor
  · rw [ContinuousLinearMap.mul_def,
      ← lp.mapCLM_comp _ _ zero_le_one hadj_bound zero_le_one hbound zero_le_one hc1]
    refine (lp.mapCLM_congr (funext fun m ↦ ?_) zero_le_one hc1 zero_le_one
      fun _ ↦ norm_id_le).trans (lp.mapCLM_id zero_le_one fun _ ↦ norm_id_le)
    have hm := (Unitary.mem_iff.mp (Submonoid.pow_mem _ hU (m 0))).1
    rwa [star_eq_adjoint, ContinuousLinearMap.mul_def] at hm
  · rw [ContinuousLinearMap.mul_def,
      ← lp.mapCLM_comp _ _ zero_le_one hbound zero_le_one hadj_bound zero_le_one hc2]
    refine (lp.mapCLM_congr (funext fun m ↦ ?_) zero_le_one hc2 zero_le_one
      fun _ ↦ norm_id_le).trans (lp.mapCLM_id zero_le_one fun _ ↦ norm_id_le)
    have hm := (Unitary.mem_iff.mp (Submonoid.pow_mem _ hU (m 0))).2
    rwa [star_eq_adjoint, ContinuousLinearMap.mul_def] at hm

/-- Constant fiber twist operator `widetildeU U := I_{H²(𝔻²)} ⊗ U† = mapCoeffCLM (Fin 2) (U†)` on
`HardySpace (Fin 2) E`. -/
noncomputable def widetildeU (U : E →L[ℂ] E) : HardySpace (Fin 2) E →L[ℂ] HardySpace (Fin 2) E :=
  mapCoeffCLM (Fin 2) (U†)

theorem widetildeU_def (U : E →L[ℂ] E) : widetildeU U = mapCoeffCLM (Fin 2) (U†) := by rfl

@[simp, grind =]
theorem widetildeU_apply_coe (U : E →L[ℂ] E) (f : HardySpace (Fin 2) E) (m : Fin 2 →₀ ℕ) :
    widetildeU U f m = (U†) (f m) := by
  rw [widetildeU_def, mapCoeffCLM_apply_coe]

@[simp, grind =]
theorem widetildeU_monomialVec (U : E →L[ℂ] E) (m : Fin 2 →₀ ℕ) (η : E) :
    widetildeU U (monomialVec (Fin 2) m η) = monomialVec (Fin 2) m ((U†) η) :=
  mapCoeffCLM_monomialVec (U†) m η

@[simp]
theorem widetildeU_adjoint (U : E →L[ℂ] E) : (widetildeU U)† = mapCoeffCLM (Fin 2) U := by
  rw [widetildeU_def, adjoint_mapCoeffCLM, adjoint_adjoint]

/-- When `U` is unitary on `E`, `widetildeU U` is unitary on `HardySpace (Fin 2) E`. -/
theorem widetildeU_mem_unitary {U : E →L[ℂ] E} (hU : U ∈ unitary (E →L[ℂ] E)) :
    widetildeU U ∈ unitary (HardySpace (Fin 2) E →L[ℂ] HardySpace (Fin 2) E) := by
  obtain ⟨h₁, h₂⟩ := Unitary.mem_iff.mp hU
  rw [star_eq_adjoint, ContinuousLinearMap.mul_def] at h₁ h₂
  rw [Unitary.mem_iff, star_eq_adjoint, widetildeU_adjoint, widetildeU_def,
    ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def, ← mapCoeffCLM_comp,
    ← mapCoeffCLM_comp, h₁, h₂, mapCoeffCLM_one]
  exact ⟨rfl, rfl⟩

/-- Twisted second operator `T₂ := M_{z₂}^{α₂} ∘L D[U]` on `HardySpace (Fin 2) E`. -/
noncomputable def twistedBidiskSnd (α₂ : ℂ) (U : E →L[ℂ] E) (hU : U ∈ unitary (E →L[ℂ] E)) :
    HardySpace (Fin 2) E →L[ℂ] HardySpace (Fin 2) E :=
  bidiskWeightedShiftSnd E α₂ ∘L diagUnitaryPow U hU

theorem twistedBidiskSnd_def (α₂ : ℂ) (U : E →L[ℂ] E) (hU : U ∈ unitary (E →L[ℂ] E)) :
    twistedBidiskSnd α₂ U hU = bidiskWeightedShiftSnd E α₂ ∘L diagUnitaryPow U hU := by rfl

@[simp]
theorem twistedBidiskSnd_monomialVec (α₂ : ℂ) (U : E →L[ℂ] E) (hU : U ∈ unitary (E →L[ℂ] E))
    (m : Fin 2 →₀ ℕ) (η : E) :
    twistedBidiskSnd α₂ U hU (monomialVec (Fin 2) m η) =
      α₂ • monomialVec (Fin 2) (m + Finsupp.single 1 1) ((U ^ (m 0)) η) := by
  rw [twistedBidiskSnd_def, comp_apply, diagUnitaryPow_monomialVec, bidiskWeightedShiftSnd,
    smul_apply, coordShift_monomialVec]

/-- Twist relation `T₁ T₂ = widetildeU T₂ T₁` on `HardySpace (Fin 2) E`. -/
theorem bidiskWeightedShiftFst_comp_twistedBidiskSnd (α₁ α₂ : ℂ) (U : E →L[ℂ] E)
    (hU : U ∈ unitary (E →L[ℂ] E)) :
    bidiskWeightedShiftFst E α₁ ∘L twistedBidiskSnd α₂ U hU =
      widetildeU U ∘L twistedBidiskSnd α₂ U hU ∘L bidiskWeightedShiftFst E α₁ := by
  have hU_left : U† ∘L U = 1 := by
    have h := (Unitary.mem_iff.mp hU).1
    rwa [star_eq_adjoint, ContinuousLinearMap.mul_def] at h
  refine ContinuousLinearMap.ext_on dense_span_monomialVec ?_
  rintro _ ⟨m, η, rfl⟩
  have hm0 : (m + Finsupp.single (0 : Fin 2) 1 : Fin 2 →₀ ℕ) 0 = m 0 + 1 := by simp
  have hcancel : (U†) ((U ^ (m 0 + 1)) η) = (U ^ (m 0)) η := by
    change (U† ∘L (U ^ (m 0 + 1))) η = (U ^ (m 0)) η
    rw [pow_succ', ContinuousLinearMap.mul_def, ← comp_assoc, hU_left, one_comp_eq]
  simp only [comp_apply, twistedBidiskSnd_monomialVec, bidiskWeightedShiftFst, smul_apply,
    coordShift_monomialVec, map_smul, widetildeU_monomialVec, smul_smul, mul_comm,
    add_right_comm]
  rw [hm0, hcancel]

/-- Adjoint twist relation `T₁† T₂ = widetildeU† T₂ T₁†` on `HardySpace (Fin 2) E`. -/
theorem bidiskWeightedShiftFst_adjoint_comp_twistedBidiskSnd (α₁ α₂ : ℂ) (U : E →L[ℂ] E)
    (hU : U ∈ unitary (E →L[ℂ] E)) :
    (bidiskWeightedShiftFst E α₁)† ∘L twistedBidiskSnd α₂ U hU =
      (widetildeU U)† ∘L twistedBidiskSnd α₂ U hU ∘L (bidiskWeightedShiftFst E α₁)† := by
  refine ContinuousLinearMap.ext_on dense_span_monomialVec ?_
  rintro _ ⟨m, η, rfl⟩
  rw [bidiskWeightedShiftFst, adjoint_smul_eq, widetildeU_adjoint]
  simp only [comp_apply, smul_apply, twistedBidiskSnd_monomialVec, map_smul,
    coordShift_adjoint_monomialVec]
  have hm1 : (m + Finsupp.single (1 : Fin 2) 1 : Fin 2 →₀ ℕ) 0 = m 0 := by simp
  rw [hm1]
  by_cases hm : 1 ≤ m 0
  · have hsub0 : (m - Finsupp.single (0 : Fin 2) 1 : Fin 2 →₀ ℕ) 0 = m 0 - 1 := by simp
    have hidx : m + Finsupp.single (1 : Fin 2) 1 - Finsupp.single 0 1 =
        m - Finsupp.single 0 1 + Finsupp.single 1 1 := by
      ext i; fin_cases i <;> simp
    have hpow : U ((U ^ (m 0 - 1)) η) = (U ^ (m 0)) η := by
      have hk : m 0 - 1 + 1 = m 0 := Nat.sub_add_cancel hm
      conv_rhs => rw [← hk, pow_succ', ContinuousLinearMap.mul_def, comp_apply]
    simp only [hm, ↓reduceIte, map_smul, twistedBidiskSnd_monomialVec, mapCoeffCLM_monomialVec,
      hsub0, hidx, hpow, smul_smul, mul_comm]
  · simp [hm]

/-- `bidiskWeightedShiftFst E α₁` commutes with `widetildeU U`. -/
theorem bidiskWeightedShiftFst_comm_widetildeU (α₁ : ℂ) (U : E →L[ℂ] E) :
    bidiskWeightedShiftFst E α₁ ∘L widetildeU U = widetildeU U ∘L bidiskWeightedShiftFst E α₁ := by
  rw [bidiskWeightedShiftFst, widetildeU_def, smul_comp, comp_smul, ← mapCoeffCLM_comp_coordShift]

/-- `twistedBidiskSnd α₂ U hU` commutes with `widetildeU U`. -/
theorem twistedBidiskSnd_comm_widetildeU (α₂ : ℂ) (U : E →L[ℂ] E) (hU : U ∈ unitary (E →L[ℂ] E)) :
    twistedBidiskSnd α₂ U hU ∘L widetildeU U = widetildeU U ∘L twistedBidiskSnd α₂ U hU := by
  have hcomm_U : Commute U (U†) := by
    obtain ⟨h₁, h₂⟩ := Unitary.mem_iff.mp hU
    rw [star_eq_adjoint] at h₁ h₂
    exact h₂.trans h₁.symm
  have hD_comm : diagUnitaryPow U hU ∘L widetildeU U = widetildeU U ∘L diagUnitaryPow U hU := by
    ext f m
    rw [comp_apply, comp_apply, diagUnitaryPow_apply_coe, widetildeU_apply_coe,
      widetildeU_apply_coe, diagUnitaryPow_apply_coe, ← comp_apply, ← comp_apply,
      ← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.mul_def, (hcomm_U.pow_left (m 0)).eq]
  rw [twistedBidiskSnd_def, comp_assoc, hD_comm, ← comp_assoc, bidiskWeightedShiftSnd,
    widetildeU_def, smul_comp, ← mapCoeffCLM_comp_coordShift, ← comp_smul, comp_assoc]

/-- On `HardySpace (Fin 2) E`, `(M_{z₁}^{α₁}, M_{z₂}^{α₂} D[U])` is doubly twisted with respect to
`widetildeU U = I ⊗ U†`. -/
theorem isDoublyTwistedWith_vectorBidisk (α₁ α₂ : ℂ) (U : E →L[ℂ] E)
    (hU : U ∈ unitary (E →L[ℂ] E)) :
    IsDoublyTwistedWith (widetildeU U) (bidiskWeightedShiftFst E α₁)
      (twistedBidiskSnd α₂ U hU) :=
  ⟨widetildeU_mem_unitary hU,
   bidiskWeightedShiftFst_comp_twistedBidiskSnd α₁ α₂ U hU,
   bidiskWeightedShiftFst_adjoint_comp_twistedBidiskSnd α₁ α₂ U hU,
   bidiskWeightedShiftFst_comm_widetildeU α₁ U,
   twistedBidiskSnd_comm_widetildeU α₂ U hU⟩

/-- When `‖α₁‖ ≤ 1` and `‖α₂‖ ≤ 1`, `(M_{z₁}^{α₁}, M_{z₂}^{α₂} D[U])` is a doubly twisted
contraction on `HardySpace (Fin 2) E`. -/
theorem isDoublyTwistedContraction_vectorBidisk {α₁ α₂ : ℂ} (hα₁ : ‖α₁‖ ≤ 1) (hα₂ : ‖α₂‖ ≤ 1)
    (U : E →L[ℂ] E) (hU : U ∈ unitary (E →L[ℂ] E)) :
    IsDoublyTwistedContraction (bidiskWeightedShiftFst E α₁) (twistedBidiskSnd α₂ U hU) := by
  have h1 : ‖bidiskWeightedShiftFst E α₁‖ ≤ 1 := by
    rw [bidiskWeightedShiftFst, norm_smul]
    exact (mul_le_mul hα₁ (opNorm_le_one_of_isometry (isometry_coordShift 0))
      (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have h2 : ‖twistedBidiskSnd α₂ U hU‖ ≤ 1 := by
    rw [twistedBidiskSnd_def]
    have hs : ‖bidiskWeightedShiftSnd E α₂‖ ≤ 1 := by
      rw [bidiskWeightedShiftSnd, norm_smul]
      exact (mul_le_mul hα₂ (opNorm_le_one_of_isometry (isometry_coordShift 1))
        (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
    have hd : ‖diagUnitaryPow U hU‖ ≤ 1 :=
      opNorm_le_one_of_mem_unitary (diagUnitaryPow_mem_unitary U hU)
    exact (opNorm_comp_le _ _).trans
      ((mul_le_mul hs hd (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))
  exact ⟨h1, h2, widetildeU U, isDoublyTwistedWith_vectorBidisk α₁ α₂ U hU⟩

/-- Equivalently, `![M_{z₁}^{α₁}, M_{z₂}^{α₂} D[U]]` is a $\mathcal{U}_2$-twisted contraction. -/
theorem isTwistedContraction_vectorBidisk {α₁ α₂ : ℂ} (hα₁ : ‖α₁‖ ≤ 1) (hα₂ : ‖α₂‖ ≤ 1)
    (U : E →L[ℂ] E) (hU : U ∈ unitary (E →L[ℂ] E)) :
    IsTwistedContraction ![bidiskWeightedShiftFst E α₁, twistedBidiskSnd α₂ U hU] :=
  isTwistedContraction_fin_two_iff.mpr (isDoublyTwistedContraction_vectorBidisk hα₁ hα₂ U hU)

/-- When `‖α₁‖ = 1` and `‖α₂‖ = 1`, `(M_{z₁}^{α₁}, M_{z₂}^{α₂} D[U])` is a doubly twisted
isometry on `HardySpace (Fin 2) E`. -/
theorem isDoublyTwistedIsometry_vectorBidisk {α₁ α₂ : ℂ} (hα₁ : ‖α₁‖ = 1) (hα₂ : ‖α₂‖ = 1)
    (U : E →L[ℂ] E) (hU : U ∈ unitary (E →L[ℂ] E)) :
    IsDoublyTwistedIsometry (bidiskWeightedShiftFst E α₁) (twistedBidiskSnd α₂ U hU) := by
  have hisoD : Isometry (diagUnitaryPow U hU) := by
    have hm := (Unitary.mem_iff.mp (diagUnitaryPow_mem_unitary U hU)).1
    rw [star_eq_adjoint, ContinuousLinearMap.mul_def] at hm
    exact (isometry_iff_adjoint_comp_self _).mpr hm
  exact ⟨isometry_smul_of_norm_eq_one hα₁ (isometry_coordShift 0),
    (isometry_smul_of_norm_eq_one hα₂ (isometry_coordShift 1)).comp hisoD,
    widetildeU U, isDoublyTwistedWith_vectorBidisk α₁ α₂ U hU⟩

/-- Bilateral shift `W` on `ℓ²(ℤ) = lp (fun _ : ℤ ↦ ℂ) 2`, defined by `(W c) k = c (k - 1)`. -/
noncomputable def bilateralShiftZ : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun c ↦ ⟨fun k ↦ c (k - 1), by
        have hinj : Set.InjOn (fun k : ℤ ↦ k - 1) Set.univ := fun _ _ _ _ h ↦ sub_left_inj.mp h
        have hm := (lp.memℓp c).indicator_comp hinj
        rw [Set.indicator_univ] at hm
        exact hm⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 fun c ↦ by
      rw [one_mul]
      exact lp.norm_le_of_forall_eq_indicator_comp
        (s := Set.univ) (g := fun k : ℤ ↦ k - 1) (fun _ _ _ _ h ↦ sub_left_inj.mp h)
        fun k ↦ by change c (k - 1) = Set.univ.indicator (⇑c ∘ fun j ↦ j - 1) k; simp

@[simp, grind =]
theorem bilateralShiftZ_apply (c : lp (fun _ : ℤ ↦ ℂ) 2) (k : ℤ) :
    bilateralShiftZ c k = c (k - 1) := by rfl

private noncomputable def bilateralShiftZInv : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun c ↦ ⟨fun k ↦ c (k + 1), by
        have hinj : Set.InjOn (fun k : ℤ ↦ k + 1) Set.univ := fun _ _ _ _ h ↦ add_right_cancel h
        have hm := (lp.memℓp c).indicator_comp hinj
        rw [Set.indicator_univ] at hm
        exact hm⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 fun c ↦ by
      rw [one_mul]
      exact lp.norm_le_of_forall_eq_indicator_comp
        (s := Set.univ) (g := fun k : ℤ ↦ k + 1) (fun _ _ _ _ h ↦ add_right_cancel h)
        fun k ↦ by change c (k + 1) = Set.univ.indicator (⇑c ∘ fun j ↦ j + 1) k; simp

private lemma bilateralShiftZInv_apply (c : lp (fun _ : ℤ ↦ ℂ) 2) (k : ℤ) :
    bilateralShiftZInv c k = c (k + 1) := rfl

/-- `bilateralShiftZ` is a unitary operator on `ℓ²(ℤ)`. -/
theorem bilateralShiftZ_mem_unitary :
    bilateralShiftZ ∈ unitary (lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2) := by
  have hadj : bilateralShiftZ† = bilateralShiftZInv := by
    refine ContinuousLinearMap.ext fun x ↦ ext_inner_right ℂ fun y ↦ ?_
    let σ : ℤ ≃ ℤ :=
      { toFun := fun k ↦ k + 1
        invFun := fun k ↦ k - 1
        left_inv := fun k ↦ add_sub_cancel_right k 1
        right_inv := fun k ↦ sub_add_cancel k 1 }
    rw [adjoint_inner_left, lp.inner_eq_tsum, lp.inner_eq_tsum, ← Equiv.tsum_eq σ]
    refine tsum_congr fun k ↦ ?_
    rw [bilateralShiftZ_apply, bilateralShiftZInv_apply]
    have hσ : σ k = k + 1 := rfl
    rw [hσ, add_sub_cancel_right]
  rw [Unitary.mem_iff, star_eq_adjoint, hadj]
  constructor
  · ext c k; simp [bilateralShiftZInv_apply, bilateralShiftZ_apply]
  · ext c k; simp [bilateralShiftZInv_apply, bilateralShiftZ_apply]

/-- Concrete specialization on `H²_{ℓ²(ℤ)}(𝔻²)` with bilateral shift twist `I ⊗ W†`. -/
theorem isDoublyTwistedContraction_bilateralShiftBidisk {α₁ α₂ : ℂ}
    (hα₁ : ‖α₁‖ ≤ 1) (hα₂ : ‖α₂‖ ≤ 1) :
    IsDoublyTwistedWith (widetildeU bilateralShiftZ)
      (bidiskWeightedShiftFst (lp (fun _ : ℤ ↦ ℂ) 2) α₁)
      (twistedBidiskSnd α₂ bilateralShiftZ bilateralShiftZ_mem_unitary) ∧
    IsDoublyTwistedContraction
      (bidiskWeightedShiftFst (lp (fun _ : ℤ ↦ ℂ) 2) α₁)
      (twistedBidiskSnd α₂ bilateralShiftZ bilateralShiftZ_mem_unitary) :=
  ⟨isDoublyTwistedWith_vectorBidisk α₁ α₂ bilateralShiftZ bilateralShiftZ_mem_unitary,
   isDoublyTwistedContraction_vectorBidisk hα₁ hα₂ bilateralShiftZ bilateralShiftZ_mem_unitary⟩

/-- Genuine non-commutativity of the bilateral-shift bidisk pair whenever `α₁ ≠ 0` and `α₂ ≠ 0`. -/
theorem bilateralShiftBidisk_not_commute {α₁ α₂ : ℂ} (hα₁ : α₁ ≠ 0) (hα₂ : α₂ ≠ 0) :
    bidiskWeightedShiftFst (lp (fun _ : ℤ ↦ ℂ) 2) α₁ ∘L
        twistedBidiskSnd α₂ bilateralShiftZ bilateralShiftZ_mem_unitary ≠
      twistedBidiskSnd α₂ bilateralShiftZ bilateralShiftZ_mem_unitary ∘L
        bidiskWeightedShiftFst (lp (fun _ : ℤ ↦ ℂ) 2) α₁ := by
  intro heq
  let e₀ : lp (fun _ : ℤ ↦ ℂ) 2 := lp.single 2 (0 : ℤ) (1 : ℂ)
  let m₁₁ : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
  have heval := congrArg (fun f : HardySpace (Fin 2) (lp (fun _ : ℤ ↦ ℂ) 2) ↦ f m₁₁ (0 : ℤ))
    (DFunLike.congr_fun heq (monomialVec (Fin 2) 0 e₀))
  simp only [comp_apply, twistedBidiskSnd_monomialVec, bidiskWeightedShiftFst, smul_apply,
    coordShift_monomialVec, map_smul, zero_add, Finsupp.coe_zero, Pi.zero_apply, pow_zero,
    Finsupp.single_eq_same, pow_one, one_apply_eq_self] at heval
  have hswap : Finsupp.single (1 : Fin 2) 1 + Finsupp.single 0 1 = m₁₁ := add_comm _ _
  rw [hswap] at heval
  simp only [lp.coeFn_smul, Pi.smul_apply, monomialVec_apply_self, m₁₁, bilateralShiftZ_apply,
    zero_sub, e₀, lp.single_apply, Pi.single_eq_same,
    Pi.single_eq_of_ne (by decide : (-1 : ℤ) ≠ 0), smul_eq_mul, mul_one, mul_zero] at heval
  exact mul_ne_zero hα₂ hα₁ heval

end VectorBidiskExample

end Papers.arxiv_2207_02115
