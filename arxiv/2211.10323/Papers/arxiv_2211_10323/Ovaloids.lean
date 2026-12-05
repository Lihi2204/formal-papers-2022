module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Antônio do Couto Fernandes,
   "Möbius inversion of surfaces in the Minkowski 3-space", arXiv:2211.10323,
   https://arxiv.org/abs/2211.10323. Original paper copyright (c) 2022 the author,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2211_10323.ClosedSurfaces
public import TauCeti.Analysis.Calculus.Morse.Basic
public import TauCeti.Analysis.Calculus.Morse.Index

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.InnerProductSpace.SecondFundamentalForm

/-!
# Ovaloids, $A_1^+$ Contact, and Spheres (`\ref{teo:ovaloide}`, `\ref{cor:mSac_ov}`)

This module formalizes $A_1^+$ tangent-plane contact, ovaloids, Remark `\ref{teo:ovaloide}`,
Euclidean spheres as ovaloids, and Corollary `\ref{cor:mSac_ov}` from Section 4 of Marco Antônio
do Couto Fernandes, "Möbius inversion of surfaces in the Minkowski 3-space" (`arXiv:2211.10323`):

1. **$A_1^+$ contact & ovaloids**: `HasA1PlusContactAt`,
   `hasA1PlusContactAt_iff_gaussCurvature_pos`, `hasA1PlusContactAt_iff_morseIndex_of_unitNormal`,
   `IsOvaloid`, and second-derivative local extremum criteria
   `hessianQuadraticForm_nonpos_of_isLocalMax` and `hessianQuadraticForm_nonneg_of_isLocalMin`.
2. **Parabolic characterization (`\ref{teo:ovaloide}`)**: `isOvaloid_iff_parabolicSet_eq_empty`
   (`IsOvaloid S ↔ parabolicSet S = ∅` for any closed surface `S`).
3. **Spheres & inverted spheres (`\ref{cor:mSac_ov}`)**: `isClosedSurface_euclidSphere`,
   `isOvaloid_euclidSphere`, and `isOvaloid_invertedSphere_iff`.

## Main declarations

- `Papers.arxiv_2211_10323.HasA1PlusContactAt`, `Papers.arxiv_2211_10323.IsOvaloid`
- `Papers.arxiv_2211_10323.hasA1PlusContactAt_iff_gaussCurvature_pos`,
  `Papers.arxiv_2211_10323.hasA1PlusContactAt_iff_morseIndex_of_unitNormal`
- `Papers.arxiv_2211_10323.hessianQuadraticForm_height_eq`,
  `Papers.arxiv_2211_10323.hessianQuadraticForm_nonpos_of_isLocalMax`,
  `Papers.arxiv_2211_10323.hessianQuadraticForm_nonneg_of_isLocalMin`
- `Papers.arxiv_2211_10323.isOvaloid_iff_parabolicSet_eq_empty` (Remark `\ref{teo:ovaloide}`)
- `Papers.arxiv_2211_10323.isClosedSurface_euclidSphere`,
  `Papers.arxiv_2211_10323.isOvaloid_euclidSphere`
- `Papers.arxiv_2211_10323.isOvaloid_invertedSphere_iff` (Corollary `\ref{cor:mSac_ov}`)

## Source correspondence

- `arXiv:2211.10323`, Section 4: `HasA1PlusContactAt`, `IsOvaloid`,
  `isOvaloid_iff_parabolicSet_eq_empty`, `isOvaloid_euclidSphere`.
- `arXiv:2211.10323`, Section 4: `isOvaloid_invertedSphere_iff`.
-/

public section

open ParametricSurface
open scoped BigOperators ContDiff InnerProductSpace Manifold Matrix Topology

namespace Papers.arxiv_2211_10323

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. $A_1^+$ Contact, Second Fundamental Form Positivity, and Local Extrema -/

section A1PlusContact

private lemma isHermitian_of_isSymm {n : Type*} {M : Matrix n n ℝ} (hM : M.IsSymm) :
    M.IsHermitian := by
  ext i j
  simp [Matrix.conjTranspose_apply, hM.apply j i]

private lemma posDef_or_neg_posDef_iff_det_pos {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : M.IsSymm) : M.PosDef ∨ (-M).PosDef ↔ 0 < M.det := by
  constructor
  · rintro (hpos | hneg)
    · exact hpos.det_pos
    · have h := hneg.det_pos
      simpa [Matrix.det_neg, Fintype.card_fin] using h
  · intro hdet
    have h10 : M 1 0 = M 0 1 := hM.apply 0 1
    rw [Matrix.det_fin_two, h10] at hdet
    have h00_ne : M 0 0 ≠ 0 := fun h0 ↦ by
      rw [h0, zero_mul, zero_sub] at hdet
      linarith [sq_nonneg (M 0 1)]
    have hquad : ∀ x : Fin 2 → ℝ, x ≠ 0 →
        M 0 0 * (x ⬝ᵥ (M *ᵥ x)) =
          (M 0 0 * x 0 + M 0 1 * x 1) ^ 2 + (M 0 0 * M 1 1 - M 0 1 * M 0 1) * x 1 ^ 2 := by
      intro x _
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, h10]
      ring
    have hquad_pos : ∀ x : Fin 2 → ℝ, x ≠ 0 → 0 < M 0 0 * (x ⬝ᵥ (M *ᵥ x)) := fun x hx ↦ by
      rw [hquad x hx]
      by_cases hx1 : x 1 = 0
      · have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (by ext i; fin_cases i <;> simp [h0, hx1])
        have hsq : 0 < (M 0 0 * x 0 + M 0 1 * x 1) ^ 2 :=
          sq_pos_of_ne_zero (by simp [hx1, h00_ne, hx0])
        linarith [mul_nonneg hdet.le (sq_nonneg (x 1))]
      · have hsq2 : 0 < (M 0 0 * M 1 1 - M 0 1 * M 0 1) * x 1 ^ 2 :=
          mul_pos hdet (sq_pos_of_ne_zero hx1)
        linarith [sq_nonneg (M 0 0 * x 0 + M 0 1 * x 1)]
    rcases lt_or_gt_of_ne h00_ne with h00_neg | h00_pos
    · right
      refine Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_of_isSymm hM.neg) fun x hx ↦ ?_
      have hmul : 0 < (-M 0 0) * (star x ⬝ᵥ ((-M) *ᵥ x)) := by
        have heq : (-M 0 0) * (star x ⬝ᵥ ((-M) *ᵥ x)) = M 0 0 * (x ⬝ᵥ (M *ᵥ x)) := by
          simp [Matrix.neg_mulVec, dotProduct_neg]
          ring
        rw [heq]
        exact hquad_pos x hx
      exact pos_of_mul_pos_right hmul (by linarith)
    · left
      refine Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_of_isSymm hM) fun x hx ↦ ?_
      simpa using pos_of_mul_pos_right (hquad_pos x hx) h00_pos.le

private lemma fderiv_heightFun_eq_zero {φ : ℝ² → ℝ³} {p : ℝ²} {ν : ℝ³}
    (hφ : DifferentiableAt ℝ φ p) (hν : ν ∈ (fderiv ℝ φ p).rangeᗮ) :
    fderiv ℝ (fun u ↦ ⟪φ u - φ p, ν⟫_ℝ) p = 0 := by
  let ℓ : ℝ³ →L[ℝ] ℝ := innerSL ℝ ν
  have hfun : (fun u ↦ ⟪φ u - φ p, ν⟫_ℝ) = fun u ↦ ℓ (φ u) - ⟪φ p, ν⟫_ℝ := by
    ext u
    simp [ℓ, inner_sub_left, real_inner_comm]
  rw [hfun]
  have hd : HasFDerivAt (fun u ↦ ℓ (φ u) - ⟪φ p, ν⟫_ℝ) (ℓ.comp (fderiv ℝ φ p)) p :=
    (ℓ.hasFDerivAt.comp p hφ.hasFDerivAt).sub_const ⟪φ p, ν⟫_ℝ
  rw [hd.fderiv]
  ext v
  simp only [ContinuousLinearMap.comp_apply, zero_apply, ℓ, innerSL_apply_apply]
  rw [Submodule.mem_orthogonal] at hν
  rw [real_inner_comm]
  exact hν (fderiv ℝ φ p v) ⟨v, rfl⟩

/-- The Hessian quadratic form of a height function `u ↦ ⟪φ u - φ p, ν⟫_ℝ` equals
`s * (ofLp v ⬝ᵥ (secondFundFormMat φ p *ᵥ ofLp v))` where `ν = s • unitNormal φ p`. -/
theorem hessianQuadraticForm_height_eq {φ : ℝ² → ℝ³} {p : ℝ²} {ν : ℝ³}
    (hφ : ContDiffAt ℝ 2 φ p) (hnc : normalCross φ p ≠ 0)
    (hν : ν ∈ (fderiv ℝ φ p).rangeᗮ) (v : ℝ²) :
    TauCeti.hessianQuadraticForm (fun u ↦ ⟪φ u - φ p, ν⟫_ℝ) p v =
      ⟪unitNormal φ p, ν⟫_ℝ * (WithLp.ofLp v ⬝ᵥ (secondFundFormMat φ p *ᵥ WithLp.ofLp v)) := by
  let ℓ : ℝ³ →L[ℝ] ℝ := innerSL ℝ ν
  have hfun : (fun u ↦ ⟪φ u - φ p, ν⟫_ℝ) = fun u ↦ ℓ (φ u) - ⟪φ p, ν⟫_ℝ := by
    ext u
    simp only [ℓ, innerSL_apply_apply, real_inner_comm, inner_sub_left]
  have hf_sub : fderiv ℝ (fun u ↦ ℓ (φ u) - ⟪φ p, ν⟫_ℝ) = fderiv ℝ (ℓ ∘ φ) := by
    ext u w
    rw [fderiv_sub_const]
    rfl
  have hhess : TauCeti.hessianQuadraticForm (fun u ↦ ⟪φ u - φ p, ν⟫_ℝ) p v =
      ⟪ν, fderiv ℝ (fderiv ℝ φ) p v v⟫_ℝ := by
    rw [hfun, TauCeti.hessianQuadraticForm_apply, hf_sub,
      ← TauCeti.hessianQuadraticForm_apply, ℓ.hessianQuadraticForm_comp_left_apply hφ v]
    rfl
  have hν_eq : ν = ⟪unitNormal φ p, ν⟫_ℝ • unitNormal φ p :=
    eq_smul_unitNormal_of_mem_orthogonal hnc hν
  have hv_repr : v = v 0 • EuclideanSpace.single 0 1 + v 1 • EuclideanSpace.single 1 1 := by
    have hrep := (EuclideanSpace.basisFun (Fin 2) ℝ).sum_repr v
    rw [Fin.sum_univ_two] at hrep
    simpa [EuclideanSpace.basisFun_apply] using hrep.symm
  rw [hhess]
  conv_lhs => rw [hν_eq, real_inner_smul_left]
  congr 1
  conv_lhs => rw [hv_repr]
  simp only [map_add, map_smul, add_apply, smul_apply,
    inner_add_right, real_inner_smul_right,
    ← paramSecondDeriv_eq_fderiv_fderiv hφ 0 0,
    ← paramSecondDeriv_eq_fderiv_fderiv hφ 0 1,
    ← paramSecondDeriv_eq_fderiv_fderiv hφ 1 0,
    ← paramSecondDeriv_eq_fderiv_fderiv hφ 1 1]
  simp only [secondFundFormMat_apply, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  simp_rw [real_inner_comm (unitNormal φ p)]
  ring

private lemma isNondegenerateCriticalPoint_height_iff_posDef_or_neg {φ : ℝ² → ℝ³} {p : ℝ²}
    {ν : ℝ³} (hφ : ContDiffAt ℝ 2 φ p) (hnc : normalCross φ p ≠ 0)
    (hν : ν ∈ (fderiv ℝ φ p).rangeᗮ) (hν_norm : ‖ν‖ = 1) :
    let h := fun u ↦ ⟪φ u - φ p, ν⟫_ℝ
    (TauCeti.IsNondegenerateCriticalPoint h p ∧
      (TauCeti.morseIndex h p = 0 ∨ TauCeti.morseIndex h p = 2)) ↔
      (secondFundFormMat φ p).PosDef ∨ (-secondFundFormMat φ p).PosDef := by
  intro h
  have hφd := hφ.differentiableAt (by norm_num)
  have hcont_h : ContDiffAt ℝ 2 h p :=
    (hφ.sub contDiffAt_const).inner ℝ contDiffAt_const
  have hcrit : fderiv ℝ h p = 0 := fderiv_heightFun_eq_zero hφd hν
  set s : ℝ := ⟪unitNormal φ p, ν⟫_ℝ
  have hν_eq : ν = s • unitNormal φ p := eq_smul_unitNormal_of_mem_orthogonal hnc hν
  have hs_sq : s ^ 2 = 1 := by
    have h1 : ‖ν‖ ^ 2 = 1 := by rw [hν_norm, one_pow]
    rw [← real_inner_self_eq_norm_sq, hν_eq, real_inner_smul_left, real_inner_smul_right,
      inner_self_unitNormal_of_ne_zero hnc] at h1
    linarith
  have hs_cases : s = 1 ∨ s = -1 := sq_eq_one_iff.mp hs_sq
  have hdim : Module.finrank ℝ ℝ² = 2 := by simp
  have hQ_eq : ∀ v : ℝ², TauCeti.hessianQuadraticForm h p v =
      s * (WithLp.ofLp v ⬝ᵥ (secondFundFormMat φ p *ᵥ WithLp.ofLp v)) := fun v ↦
    hessianQuadraticForm_height_eq hφ hnc hν v
  have hPos_iff : ∀ M : Matrix (Fin 2) (Fin 2) ℝ, M.IsSymm →
      ((∀ v : ℝ², v ≠ 0 → 0 < WithLp.ofLp v ⬝ᵥ (M *ᵥ WithLp.ofLp v)) ↔ M.PosDef) := by
    intro M hMsym
    constructor
    · intro hp
      refine Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_of_isSymm hMsym) fun x hx ↦ ?_
      let v : ℝ² := WithLp.toLp 2 x
      have hv : v ≠ 0 := fun h0 ↦ hx (congrArg WithLp.ofLp h0)
      simpa [v] using hp v hv
    · intro hMpd v hv
      have hx : WithLp.ofLp v ≠ 0 := fun h0 ↦ hv (by ext i; exact congrFun h0 i)
      exact hMpd.dotProduct_mulVec_pos hx
  have hSymm : (secondFundFormMat φ p).IsSymm := secondFundFormMat_isSymm hφ
  have hQ_pd : (TauCeti.hessianQuadraticForm h p).PosDef ↔
      (if s = 1 then secondFundFormMat φ p else -secondFundFormMat φ p).PosDef := by
    have hsym_if : (if s = 1 then secondFundFormMat φ p else -secondFundFormMat φ p).IsSymm := by
      split_ifs <;> [exact hSymm; exact hSymm.neg]
    rw [← hPos_iff _ hsym_if]
    constructor
    · intro hpd v hv
      have hpos : 0 < TauCeti.hessianQuadraticForm h p v := by
        have hnn := hpd.nonneg v
        have hne : TauCeti.hessianQuadraticForm h p v ≠ 0 := fun h0 ↦
          hv (hpd.anisotropic v h0)
        exact lt_of_le_of_ne hnn hne.symm
      rw [hQ_eq v] at hpos
      rcases hs_cases with hs1 | hsm1
      · simpa [hs1] using hpos
      · simpa [hsm1, show (-1 : ℝ) ≠ 1 by norm_num, Matrix.neg_mulVec, dotProduct_neg] using hpos
    · intro hp
      rw [QuadraticMap.posDef_iff_nonneg]
      refine ⟨fun v ↦ ?_, fun v hv ↦ ?_⟩
      · by_cases hv0 : v = 0
        · simp [hv0]
        · have h1 := hp v hv0
          rw [hQ_eq v]
          rcases hs_cases with hs1 | hsm1
          · simpa [hs1] using h1.le
          · simpa [hsm1, show (-1 : ℝ) ≠ 1 by norm_num, Matrix.neg_mulVec, dotProduct_neg] using
              h1.le
      · by_contra hv0
        have h1 := hp v hv0
        rw [hQ_eq v] at hv
        rcases hs_cases with hs1 | hsm1
        · simp only [hs1, one_mul, ↓reduceIte] at h1 hv; linarith
        · simp only [hsm1, show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte,
            Matrix.neg_mulVec, dotProduct_neg] at h1
          rw [hsm1] at hv
          linarith
  have hnegQ_pd : (-TauCeti.hessianQuadraticForm h p).PosDef ↔
      (if s = 1 then -secondFundFormMat φ p else secondFundFormMat φ p).PosDef := by
    have hsym_if : (if s = 1 then -secondFundFormMat φ p else secondFundFormMat φ p).IsSymm := by
      split_ifs <;> [exact hSymm.neg; exact hSymm]
    rw [← hPos_iff _ hsym_if]
    constructor
    · intro hpd v hv
      have hpos : 0 < (-TauCeti.hessianQuadraticForm h p) v := by
        have hnn := hpd.nonneg v
        have hne : (-TauCeti.hessianQuadraticForm h p) v ≠ 0 := fun h0 ↦
          hv (hpd.anisotropic v h0)
        exact lt_of_le_of_ne hnn hne.symm
      simp only [neg_apply, hQ_eq v] at hpos
      rcases hs_cases with hs1 | hsm1
      · simpa [hs1, Matrix.neg_mulVec, dotProduct_neg] using hpos
      · simpa [hsm1, show (-1 : ℝ) ≠ 1 by norm_num] using hpos
    · intro hp
      rw [QuadraticMap.posDef_iff_nonneg]
      refine ⟨fun v ↦ ?_, fun v hv ↦ ?_⟩
      · by_cases hv0 : v = 0
        · simp [hv0]
        · have h1 := hp v hv0
          simp only [neg_apply, hQ_eq v]
          rcases hs_cases with hs1 | hsm1
          · simpa [hs1, Matrix.neg_mulVec, dotProduct_neg] using h1.le
          · simpa [hsm1, show (-1 : ℝ) ≠ 1 by norm_num] using h1.le
      · by_contra hv0
        have h1 := hp v hv0
        simp only [neg_apply, hQ_eq v] at hv
        rcases hs_cases with hs1 | hsm1
        · simp only [hs1, ↓reduceIte, Matrix.neg_mulVec, dotProduct_neg] at h1
          rw [hs1] at hv
          linarith
        · simp only [hsm1, show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte] at h1
          rw [hsm1] at hv
          linarith
  have hpos_morse :
      (TauCeti.IsNondegenerateCriticalPoint h p ∧ TauCeti.morseIndex h p = 0) ↔
        (TauCeti.hessianQuadraticForm h p).PosDef := by
    refine ⟨fun ⟨hnd, hm0⟩ ↦ hnd.hessianQuadraticForm_posDef_iff_morseIndex_eq_zero.mpr hm0, ?_⟩
    intro hpd
    have hnd_Q : (TauCeti.hessianQuadraticForm h p).Nondegenerate := hpd.anisotropic.nondegenerate
    have hnd : TauCeti.IsNondegenerateCriticalPoint h p :=
      TauCeti.isNondegenerateCriticalPoint_iff_hessianQuadraticForm_nondegenerate.mpr
        ⟨hcont_h, hcrit, hnd_Q⟩
    exact ⟨hnd, hnd.hessianQuadraticForm_posDef_iff_morseIndex_eq_zero.mp hpd⟩
  have hneg_morse :
      (TauCeti.IsNondegenerateCriticalPoint h p ∧ TauCeti.morseIndex h p = 2) ↔
        (-TauCeti.hessianQuadraticForm h p).PosDef := by
    refine ⟨fun ⟨_, hm2⟩ ↦ ?_, fun hpd ↦ ?_⟩
    · exact TauCeti.neg_hessianQuadraticForm_posDef_iff_morseIndex_eq_finrank.mpr
        (by rw [hm2, hdim])
    · have hnd_Qneg : (-TauCeti.hessianQuadraticForm h p).Nondegenerate :=
        hpd.anisotropic.nondegenerate
      have hnd_neg : TauCeti.IsNondegenerateCriticalPoint (-h) p := by
        rw [TauCeti.isNondegenerateCriticalPoint_iff_hessianQuadraticForm_nondegenerate]
        refine ⟨hcont_h.neg, ?_, by simpa using hnd_Qneg⟩
        have hneg_fd : fderiv ℝ (-h) p = -fderiv ℝ h p := fderiv_neg
        rw [hneg_fd, hcrit, neg_zero]
      have hnd : TauCeti.IsNondegenerateCriticalPoint h p :=
        TauCeti.isNondegenerateCriticalPoint_neg.mp hnd_neg
      have hm2 : TauCeti.morseIndex h p = 2 := by
        have hm := TauCeti.neg_hessianQuadraticForm_posDef_iff_morseIndex_eq_finrank.mp hpd
        rwa [hdim] at hm
      exact ⟨hnd, hm2⟩
  calc (TauCeti.IsNondegenerateCriticalPoint h p ∧
          (TauCeti.morseIndex h p = 0 ∨ TauCeti.morseIndex h p = 2))
      ↔ (TauCeti.IsNondegenerateCriticalPoint h p ∧ TauCeti.morseIndex h p = 0) ∨
          (TauCeti.IsNondegenerateCriticalPoint h p ∧ TauCeti.morseIndex h p = 2) := and_or_left
    _ ↔ (TauCeti.hessianQuadraticForm h p).PosDef ∨
          (-TauCeti.hessianQuadraticForm h p).PosDef := or_congr hpos_morse hneg_morse
    _ ↔ (if s = 1 then secondFundFormMat φ p else -secondFundFormMat φ p).PosDef ∨
          (if s = 1 then -secondFundFormMat φ p else secondFundFormMat φ p).PosDef :=
        or_congr hQ_pd hnegQ_pd
    _ ↔ (secondFundFormMat φ p).PosDef ∨ (-secondFundFormMat φ p).PosDef := by
        rcases hs_cases with hs1 | hsm1
        · simp [hs1]
        · have hne : (-1 : ℝ) ≠ 1 := by norm_num
          simp [hsm1, hne, or_comm]

/-- A surface `S ⊆ ℝ³` has **$A_1^+$ contact** with its tangent plane at `p ∈ S` if there exists a
regular `C²` local parametrization `φ` around `p` (`φ 0 = p`) whose normal height function
`u ↦ ⟪φ u - φ 0, unitNormal φ 0⟫_ℝ` has a nondegenerate Morse singularity of index `0` or `2`
at `0`. -/
@[expose] def HasA1PlusContactAt (S : Set ℝ³) (p : ℝ³) : Prop :=
  p ∈ S ∧ ∃ φ : ℝ² → ℝ³,
    ContDiffAt ℝ 2 φ 0 ∧ φ 0 = p ∧ normalCross φ 0 ≠ 0 ∧ (∀ᶠ u in 𝓝 0, φ u ∈ S) ∧
      let h := fun u ↦ ⟪φ u - φ 0, unitNormal φ 0⟫_ℝ
      TauCeti.IsNondegenerateCriticalPoint h 0 ∧
        (TauCeti.morseIndex h 0 = 0 ∨ TauCeti.morseIndex h 0 = 2)

/-- Definitional unfolding of `HasA1PlusContactAt`. -/
theorem hasA1PlusContactAt_def (S : Set ℝ³) (p : ℝ³) :
    HasA1PlusContactAt S p =
      (p ∈ S ∧ ∃ φ : ℝ² → ℝ³,
        ContDiffAt ℝ 2 φ 0 ∧ φ 0 = p ∧ normalCross φ 0 ≠ 0 ∧ (∀ᶠ u in 𝓝 0, φ u ∈ S) ∧
          let h := fun u ↦ ⟪φ u - φ 0, unitNormal φ 0⟫_ℝ
          TauCeti.IsNondegenerateCriticalPoint h 0 ∧
            (TauCeti.morseIndex h 0 = 0 ∨ TauCeti.morseIndex h 0 = 2)) := rfl

/-- On any `C^r` (`2 ≤ r`) `2`-dimensional embedded submanifold `S ⊆ ℝ³`, `HasA1PlusContactAt S p`
holds iff `0 < gaussCurvature φ 0` in ANY regular `C²` local parametrization `φ` at `p`. -/
theorem hasA1PlusContactAt_iff_gaussCurvature_pos {r : ℕ∞ω} (hr : 2 ≤ r) {S : Set ℝ³}
    (hS : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, ℝ³) r 2 S) {p : ℝ³} {φ : ℝ² → ℝ³}
    (hφ : ContDiffAt ℝ 2 φ 0) (hφ0 : φ 0 = p) (hφnc : normalCross φ 0 ≠ 0)
    (hφS : ∀ᶠ u in 𝓝 0, φ u ∈ S) :
    HasA1PlusContactAt S p ↔ 0 < gaussCurvature φ 0 := by
  have hpS : p ∈ S := hφ0 ▸ hφS.self_of_nhds
  have hchart : ∀ {ψ : ℝ² → ℝ³}, ContDiffAt ℝ 2 ψ 0 → normalCross ψ 0 ≠ 0 →
      ((let h := fun u ↦ ⟪ψ u - ψ 0, unitNormal ψ 0⟫_ℝ
        TauCeti.IsNondegenerateCriticalPoint h 0 ∧
          (TauCeti.morseIndex h 0 = 0 ∨ TauCeti.morseIndex h 0 = 2)) ↔
        0 < gaussCurvature ψ 0) := fun {ψ} hψ hψnc ↦ by
    have hnd := isNondegenerateCriticalPoint_height_iff_posDef_or_neg hψ hψnc
      (unitNormal_mem_orthogonal_range_fderiv ψ 0) (norm_unitNormal_of_ne_zero hψnc)
    dsimp only at hnd ⊢
    rw [hnd, posDef_or_neg_posDef_iff_det_pos (secondFundFormMat_isSymm hψ),
      gaussCurvature_eq_det_div hψnc]
    have hIpos : 0 < (firstFundForm ψ 0).det := (firstFundForm_det_pos_iff ψ 0).mpr hψnc
    exact ⟨fun hd ↦ div_pos hd hIpos, fun hk ↦ by
      have hmul := mul_pos hk hIpos
      rwa [div_mul_cancel₀ _ hIpos.ne'] at hmul⟩
  constructor
  · rintro ⟨_, ψ, hψ, hψ0, hψnc, hψS, hm⟩
    have hK := (hchart hψ hψnc).mp hm
    rwa [gaussCurvature_eq_of_submanifold hr hS hφ hφ0 hφnc hφS hψ hψ0 hψnc hψS]
  · intro hK
    exact ⟨hpS, φ, hφ, hφ0, hφnc, hφS, (hchart hφ hφnc).mpr hK⟩

/-- On a `C^r` (`2 ≤ r`) `2`-dimensional embedded submanifold `S`, `HasA1PlusContactAt S p` is
equivalently characterized using the height function along ANY unit normal vector `ν` orthogonal to
the tangent plane. -/
theorem hasA1PlusContactAt_iff_morseIndex_of_unitNormal {r : ℕ∞ω} (hr : 2 ≤ r) {S : Set ℝ³}
    (hS : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, ℝ³) r 2 S) {p : ℝ³} {φ : ℝ² → ℝ³}
    (hφ : ContDiffAt ℝ 2 φ 0) (hφ0 : φ 0 = p) (hφnc : normalCross φ 0 ≠ 0)
    (hφS : ∀ᶠ u in 𝓝 0, φ u ∈ S) {ν : ℝ³} (hν : ν ∈ (fderiv ℝ φ 0).rangeᗮ)
    (hν_norm : ‖ν‖ = 1) :
    HasA1PlusContactAt S p ↔
      let h := fun u ↦ ⟪φ u - p, ν⟫_ℝ
      TauCeti.IsNondegenerateCriticalPoint h 0 ∧
        (TauCeti.morseIndex h 0 = 0 ∨ TauCeti.morseIndex h 0 = 2) := by
  rw [hasA1PlusContactAt_iff_gaussCurvature_pos hr hS hφ hφ0 hφnc hφS,
    gaussCurvature_eq_det_div hφnc]
  have h1 := isNondegenerateCriticalPoint_height_iff_posDef_or_neg hφ hφnc hν hν_norm
  rw [posDef_or_neg_posDef_iff_det_pos (secondFundFormMat_isSymm hφ)] at h1
  have hIpos : 0 < (firstFundForm φ 0).det := (firstFundForm_det_pos_iff φ 0).mpr hφnc
  have hdet_iff : 0 < (secondFundFormMat φ 0).det / (firstFundForm φ 0).det ↔
      0 < (secondFundFormMat φ 0).det :=
    ⟨fun hk ↦ by have hm := mul_pos hk hIpos; rwa [div_mul_cancel₀ _ hIpos.ne'] at hm,
      fun hd ↦ div_pos hd hIpos⟩
  dsimp only at h1 ⊢
  rw [← hφ0]
  exact hdet_iff.trans h1.symm

/-- An **ovaloid** in `ℝ³` is a closed surface having $A_1^+$ contact with its tangent plane at
every point. -/
@[expose] def IsOvaloid (S : Set ℝ³) : Prop :=
  IsClosedSurface S ∧ ∀ p ∈ S, HasA1PlusContactAt S p

/-- Definitional unfolding of `IsOvaloid`. -/
theorem isOvaloid_def (S : Set ℝ³) :
    IsOvaloid S = (IsClosedSurface S ∧ ∀ p ∈ S, HasA1PlusContactAt S p) := rfl

/-- Every ovaloid is a closed surface. -/
theorem IsOvaloid.isClosedSurface {S : Set ℝ³} (hS : IsOvaloid S) : IsClosedSurface S := hS.1

/-- Nonemptiness of an ovaloid. -/
theorem IsOvaloid.nonempty {S : Set ℝ³} (hS : IsOvaloid S) : S.Nonempty := hS.1.nonempty

/-- Compactness of an ovaloid. -/
theorem IsOvaloid.isCompact {S : Set ℝ³} (hS : IsOvaloid S) : IsCompact S := hS.1.isCompact

/-- Connectedness of an ovaloid. -/
theorem IsOvaloid.isConnected {S : Set ℝ³} (hS : IsOvaloid S) : IsConnected S := hS.1.isConnected

/-- Embedded smooth `2`-submanifold structure of an ovaloid. -/
theorem IsOvaloid.isEmbeddedSubmanifold {S : Set ℝ³} (hS : IsOvaloid S) :
    Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, ℝ³) ∞ 2 S := hS.1.isEmbeddedSubmanifold

/-- Every point of an ovaloid has $A_1^+$ tangent-plane contact. -/
theorem IsOvaloid.hasA1PlusContactAt {S : Set ℝ³} (hS : IsOvaloid S) {p : ℝ³} (hp : p ∈ S) :
    HasA1PlusContactAt S p := hS.2 p hp

/-- At a local maximum of a `C²` function `f : E → ℝ`, the Hessian quadratic form is
non-positive semidefinite. -/
theorem hessianQuadraticForm_nonpos_of_isLocalMax {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x) (hmax : IsLocalMax f x)
    (v : E) :
    TauCeti.hessianQuadraticForm f x v ≤ 0 := by
  by_contra hlt
  push Not at hlt
  let γ : ℝ → E := fun t ↦ x + t • v
  let g : ℝ → ℝ := f ∘ γ
  have hγ0 : γ 0 = x := by simp [γ]
  have hγ_cd : ContDiff ℝ ⊤ γ := contDiff_const.add (contDiff_id.smul contDiff_const)
  have hγ_d : ∀ t : ℝ, HasDerivAt γ v t := fun t ↦ by
    change HasDerivAt (fun t ↦ x + t • v) v t
    simpa using ((hasDerivAt_id t).smul_const v).const_add x
  have hγ_deriv : deriv γ = fun _ ↦ v := funext fun t ↦ (hγ_d t).deriv
  have hγ_d2 : iteratedDeriv 2 γ 0 = 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hγ_deriv, deriv_const]
  have hg_cd : ContDiffAt ℝ 2 g 0 :=
    (hγ0 ▸ hf).comp 0 ((hγ_cd.contDiffAt (x := 0)).of_le (by simp))
  have hg_d2 : iteratedDeriv 2 g 0 = TauCeti.hessianQuadraticForm f x v := by
    rw [TauCeti.hessianQuadraticForm_apply, TauCeti.iteratedDeriv_two_comp (hγ0 ▸ hf)
      ((hγ_cd.contDiffAt (x := 0)).of_le (by simp)), hγ_deriv, hγ_d2, map_zero, add_zero, hγ0]
  have hg_max : IsLocalMax g 0 :=
    (hγ0 ▸ hmax).comp_of_tendsto hγ_cd.continuous.continuousAt.tendsto
  have hg_d0 : deriv g 0 = 0 := hg_max.deriv_eq_zero
  have hg_nhds : ∀ᶠ t in 𝓝 (0 : ℝ), ContDiffAt ℝ 2 g t := hg_cd.eventually (by norm_num)
  have hdd : HasDerivAt (deriv g) (iteratedDeriv 2 g 0) 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hf1 : ContDiffAt ℝ 1 (fderiv ℝ g) 0 := by
      have hsucc := (contDiffAt_succ_iff_hasFDerivAt (n := 1)).mp hg_cd
      obtain ⟨f', ⟨u, hu, huf'⟩, hf'_cd⟩ := hsucc
      have heq : fderiv ℝ g =ᶠ[𝓝 0] f' :=
        Filter.eventually_of_mem hu fun t ht ↦ (huf' t ht).fderiv
      exact hf'_cd.congr_of_eventuallyEq heq
    have hd_clm : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) 0) 0 :=
      (hf1.differentiableAt (by norm_num)).hasFDerivAt
    have hclm := (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).hasFDerivAt.comp 0 hd_clm
    have hd1 : HasDerivAt (deriv g)
        (((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).comp (fderiv ℝ (fderiv ℝ g) 0)) 1) 0 := by
      have heq_dg : deriv g = ⇑(ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)) ∘ fderiv ℝ g :=
        funext fun _ ↦ rfl
      exact heq_dg ▸ hclm.hasDerivAt
    rw [hd1.deriv]
    exact hd1
  have hsl : Filter.Tendsto (fun t : ℝ ↦ t⁻¹ * deriv g t) (𝓝[≠] 0) (𝓝 (iteratedDeriv 2 g 0)) := by
    have h0 := hdd.tendsto_slope_zero
    simpa [hg_d0, smul_eq_mul] using h0
  have hsl_pos : ∀ᶠ t in 𝓝[≠] (0 : ℝ), 0 < t⁻¹ * deriv g t :=
    hsl.eventually (lt_mem_nhds (hg_d2 ▸ hlt))
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.eventually_nhds_iff.mp hg_nhds
  obtain ⟨r₂, hr₂_pos, hr₂⟩ := Metric.eventually_nhds_iff.mp (hg_max : ∀ᶠ t in 𝓝 (0 : ℝ), g t ≤ g 0)
  obtain ⟨r₃, hr₃_pos, hr₃⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hsl_pos)
  let δ : ℝ := min r₁ (min r₂ r₃) / 2
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt1 : δ < r₁ := by
    dsimp only [δ]
    linarith [min_le_left r₁ (min r₂ r₃)]
  have hδ_lt2 : δ < r₂ := by
    dsimp only [δ]
    linarith [min_le_right r₁ (min r₂ r₃), min_le_left r₂ r₃]
  have hδ_lt3 : δ < r₃ := by
    dsimp only [δ]
    linarith [min_le_right r₁ (min r₂ r₃), min_le_right r₂ r₃]
  have hmvt : ∃ c ∈ Set.Ioo 0 δ, deriv g c = (g δ - g 0) / (δ - 0) := by
    refine exists_hasDerivAt_eq_slope g (deriv g) hδ_pos ?_ fun c hc ↦ ?_
    · intro t ht
      have htr : dist t 0 < r₁ := by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
        linarith [ht.2, hδ_lt1]
      exact ((hr₁ htr).continuousAt).continuousWithinAt
    · have hc1 : dist c 0 < r₁ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hc.1]
        linarith [hc.2, hδ_lt1]
      exact ((hr₁ hc1).differentiableAt (by norm_num)).hasDerivAt
  obtain ⟨c, hc, hce⟩ := hmvt
  have hc3 : dist c 0 < r₃ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hc.1]
    linarith [hc.2, hδ_lt3]
  have hderiv_pos : 0 < deriv g c := by
    have hmul := hr₃ hc3 hc.1.ne'
    have h1 : 0 < c * (c⁻¹ * deriv g c) := mul_pos hc.1 hmul
    rwa [mul_inv_cancel_left₀ hc.1.ne'] at h1
  have hg_le : g δ ≤ g 0 := by
    apply hr₂
    rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]
    exact hδ_lt2
  have hslope_le : (g δ - g 0) / (δ - 0) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hg_le) (by linarith)
  linarith

/-- At a local minimum of a `C²` function `f : E → ℝ`, the Hessian quadratic form is
non-negative semidefinite. -/
theorem hessianQuadraticForm_nonneg_of_isLocalMin {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x) (hmin : IsLocalMin f x)
    (v : E) :
    0 ≤ TauCeti.hessianQuadraticForm f x v := by
  have h := hessianQuadraticForm_nonpos_of_isLocalMax hf.neg hmin.neg v
  change (TauCeti.hessianQuadraticForm (-f) x) v ≤ 0 at h
  rw [TauCeti.hessianQuadraticForm_neg, neg_apply, neg_nonpos] at h
  exact h

end A1PlusContact

/-! ### 2. Parabolic Characterization (`\ref{teo:ovaloide}`) and Spheres (`\ref{cor:mSac_ov}`) -/

section RemarkOvaloid

private lemma continuousOn_gaussCurvature {φ : ℝ² → ℝ³} {U : Set ℝ²} (hU : IsOpen U)
    (hφ : ∀ u ∈ U, ContDiffAt ℝ 2 φ u) (hnc : ∀ u ∈ U, normalCross φ u ≠ 0) :
    ContinuousOn (gaussCurvature φ) U := by
  have hφ_on : ContDiffOn ℝ 2 φ U := fun u hu ↦ (hφ u hu).contDiffWithinAt
  have hd1 : ContDiffOn ℝ 1 (fderiv ℝ φ) U := hφ_on.fderiv_of_isOpen hU (by norm_num)
  have htan_cd : ∀ i : Fin 2, ContDiffOn ℝ 1 (fun u ↦ paramTangent φ u i) U := fun i ↦ by
    have hcomp : (fun u ↦ paramTangent φ u i) =
        (ContinuousLinearMap.apply ℝ ℝ³ (EuclideanSpace.single i 1)) ∘ (fderiv ℝ φ) := by
      ext u j; simp [paramTangent_def]
    rw [hcomp]
    exact (ContinuousLinearMap.apply ℝ ℝ³ (EuclideanSpace.single i 1)).contDiff.comp_contDiffOn
      hd1
  have htan : ∀ i : Fin 2, ContinuousOn (fun u ↦ paramTangent φ u i) U := fun i ↦
    (htan_cd i).continuousOn
  have hsec : ∀ i j : Fin 2, ContinuousOn (fun u ↦ paramSecondDeriv φ u i j) U := fun i j ↦ by
    have hfd : ContinuousOn (fderiv ℝ (fun u ↦ paramTangent φ u j)) U :=
      (htan_cd j).continuousOn_fderiv_of_isOpen hU le_rfl
    have hcomp : (fun u ↦ paramSecondDeriv φ u i j) =
        (ContinuousLinearMap.apply ℝ ℝ³ (EuclideanSpace.single i 1)) ∘
          (fderiv ℝ (fun u ↦ paramTangent φ u j)) := by
      ext u k; simp [paramSecondDeriv_def]
    rw [hcomp]
    exact (ContinuousLinearMap.apply ℝ ℝ³ (EuclideanSpace.single i 1)).continuous.comp_continuousOn
      hfd
  have hcoord : ∀ (f : ℝ² → ℝ³), ContinuousOn f U → ∀ k : Fin 3, ContinuousOn (fun u ↦ f u k) U :=
    fun f hf k ↦ (EuclideanSpace.proj k).continuous.comp_continuousOn hf
  have hnc_cont : ContinuousOn (normalCross φ) U := by
    have h0 := htan 0
    have h1 := htan 1
    have hnc_pi : ContinuousOn (fun u (k : Fin 3) ↦ normalCross φ u k) U := by
      refine continuousOn_pi.mpr fun k ↦ ?_
      fin_cases k
      · dsimp
        have heq : (fun u ↦ normalCross φ u 0) = fun u ↦
            paramTangent φ u 0 1 * paramTangent φ u 1 2 -
              paramTangent φ u 0 2 * paramTangent φ u 1 1 := by
          ext u; simp [normalCross_def, crossProduct]
        rw [heq]
        exact ((hcoord _ h0 1).mul (hcoord _ h1 2)).sub ((hcoord _ h0 2).mul (hcoord _ h1 1))
      · dsimp
        have heq : (fun u ↦ normalCross φ u 1) = fun u ↦
            paramTangent φ u 0 2 * paramTangent φ u 1 0 -
              paramTangent φ u 0 0 * paramTangent φ u 1 2 := by
          ext u; simp [normalCross_def, crossProduct]
        rw [heq]
        exact ((hcoord _ h0 2).mul (hcoord _ h1 0)).sub ((hcoord _ h0 0).mul (hcoord _ h1 2))
      · dsimp
        have heq : (fun u ↦ normalCross φ u 2) = fun u ↦
            paramTangent φ u 0 0 * paramTangent φ u 1 1 -
              paramTangent φ u 0 1 * paramTangent φ u 1 0 := by
          ext u; simp [normalCross_def, crossProduct]
        rw [heq]
        exact ((hcoord _ h0 0).mul (hcoord _ h1 1)).sub ((hcoord _ h0 1).mul (hcoord _ h1 0))
    exact ((EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp_continuousOn hnc_pi).congr
      fun u _ ↦ by ext k; rfl
  have hun_cont : ContinuousOn (unitNormal φ) U := by
    have hinv : ContinuousOn (fun u ↦ (‖normalCross φ u‖)⁻¹) U :=
      (continuous_norm.comp_continuousOn hnc_cont).inv₀ fun u hu ↦
        norm_ne_zero_iff.mpr (hnc u hu)
    exact hinv.smul hnc_cont
  have hI_cont : ∀ i j : Fin 2, ContinuousOn (fun u ↦ firstFundForm φ u i j) U := fun i j ↦ by
    simp_rw [firstFundForm_apply]
    exact (htan i).inner (htan j)
  have hII_cont : ∀ i j : Fin 2, ContinuousOn (fun u ↦ secondFundFormMat φ u i j) U :=
    fun i j ↦ by
      simp_rw [secondFundFormMat_apply]
      exact (hsec i j).inner hun_cont
  have hdetI_cont : ContinuousOn (fun u ↦ (firstFundForm φ u).det) U := by
    simp_rw [Matrix.det_fin_two]
    exact ((hI_cont 0 0).mul (hI_cont 1 1)).sub ((hI_cont 0 1).mul (hI_cont 1 0))
  have hdetII_cont : ContinuousOn (fun u ↦ (secondFundFormMat φ u).det) U := by
    simp_rw [Matrix.det_fin_two]
    exact ((hII_cont 0 0).mul (hII_cont 1 1)).sub ((hII_cont 0 1).mul (hII_cont 1 0))
  have hdiv : ContinuousOn (fun u ↦ (secondFundFormMat φ u).det / (firstFundForm φ u).det) U :=
    hdetII_cont.div hdetI_cont fun u hu ↦ ((firstFundForm_det_pos_iff φ u).mpr (hnc u hu)).ne'
  exact hdiv.congr fun u hu ↦ gaussCurvature_eq_det_div (hnc u hu)

private lemma gaussCurvature_comp_add {φ : ℝ² → ℝ³} {u : ℝ²} (hφ : ContDiffAt ℝ 2 φ u) :
    gaussCurvature (fun v ↦ φ (u + v)) 0 = gaussCurvature φ u := by
  have hu0 : u + (0 : ℝ²) = u := add_zero u
  have hfd : ∀ w : ℝ², ContDiffAt ℝ 2 φ (u + w) →
      fderiv ℝ (fun v ↦ φ (u + v)) w = fderiv ℝ φ (u + w) := fun w hw ↦ by
    have hd : HasFDerivAt (fun v ↦ φ (u + v))
        ((fderiv ℝ φ (u + w)).comp (ContinuousLinearMap.id ℝ ℝ²)) w :=
      (hw.differentiableAt (by norm_num)).hasFDerivAt.comp w ((hasFDerivAt_id w).const_add u)
    simpa using hd.fderiv
  have hpt : ∀ i : Fin 2, paramTangent (fun v ↦ φ (u + v)) 0 i = paramTangent φ u i := fun i ↦ by
    simp [paramTangent_def, hfd 0 (by simpa using hφ)]
  have hnc : normalCross (fun v ↦ φ (u + v)) 0 = normalCross φ u := by
    simp [normalCross_def, hpt 0, hpt 1]
  have hun : unitNormal (fun v ↦ φ (u + v)) 0 = unitNormal φ u := by
    simp [unitNormal_def, hnc]
  have hI : firstFundForm (fun v ↦ φ (u + v)) 0 = firstFundForm φ u := by
    ext i j; simp [firstFundForm_apply, hpt]
  have hsec : ∀ i j : Fin 2, paramSecondDeriv (fun v ↦ φ (u + v)) 0 i j =
      paramSecondDeriv φ u i j := fun i j ↦ by
    have hev : (fun w ↦ paramTangent (fun v ↦ φ (u + v)) w j) =ᶠ[𝓝 0]
        fun w ↦ paramTangent φ (u + w) j := by
      have hnh : ∀ᶠ z in 𝓝 u, ContDiffAt ℝ 2 φ z := hφ.eventually (by norm_num)
      have hnh0 : ∀ᶠ w in 𝓝 (0 : ℝ²), ContDiffAt ℝ 2 φ (u + w) := by
        have hca : ContinuousAt (fun w : ℝ² ↦ u + w) 0 := continuousAt_const.add continuousAt_id
        have ht : Filter.Tendsto (fun w : ℝ² ↦ u + w) (𝓝 0) (𝓝 u) := by
          simpa [hu0] using hca.tendsto
        exact ht.eventually hnh
      filter_upwards [hnh0] with w hw
      simp [paramTangent_def, hfd w hw]
    rw [paramSecondDeriv_def, hev.fderiv_eq]
    have htan_d : DifferentiableAt ℝ (fun z ↦ paramTangent φ z j) u := by
      have hf1 : ContDiffAt ℝ 1 (fderiv ℝ φ) u := by
        obtain ⟨f', ⟨s, hs, hsf'⟩, hf'_cd⟩ := (contDiffAt_succ_iff_hasFDerivAt (n := 1)).mp hφ
        exact hf'_cd.congr_of_eventuallyEq
          (Filter.eventually_of_mem hs fun z hz ↦ (hsf' z hz).fderiv)
      exact ((ContinuousLinearMap.apply ℝ ℝ³ (EuclideanSpace.single j 1)).contDiff.contDiffAt.comp
        u hf1).differentiableAt (by norm_num)
    have hcd : HasFDerivAt (fun w ↦ paramTangent φ (u + w) j)
        ((fderiv ℝ (fun z ↦ paramTangent φ z j) (u + 0)).comp (ContinuousLinearMap.id ℝ ℝ²)) 0 :=
      (hu0 ▸ htan_d).hasFDerivAt.comp (0 : ℝ²) ((hasFDerivAt_id (0 : ℝ²)).const_add u)
    simpa [paramSecondDeriv_def, hu0] using
      congrArg (fun L : ℝ² →L[ℝ] ℝ³ ↦ L (EuclideanSpace.single i 1)) hcd.fderiv
  have hII : secondFundFormMat (fun v ↦ φ (u + v)) 0 = secondFundFormMat φ u := by
    ext i j; simp [secondFundFormMat_apply, hsec, hun]
  simp [gaussCurvature_def, weingartenMatrix_def, hI, hII]

private lemma exists_hasA1PlusContactAt_of_isClosedSurface {S : Set ℝ³} (hS : IsClosedSurface S) :
    ∃ p₀ ∈ S, HasA1PlusContactAt S p₀ := by
  obtain ⟨p₀, hp₀S, hp₀max⟩ :=
    hS.isCompact.exists_isMaxOn hS.nonempty (continuous_norm.pow 2).continuousOn
  have hS2 : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, ℝ³) 2 2 S :=
    Manifold.isEmbeddedSubmanifold_mono_regularity (by simp) hS.isEmbeddedSubmanifold
  obtain ⟨φ, δ, W, hδ_pos, _, _, hφ0, hφ_cd, hφ_nc, hφ_bij, _⟩ :=
    exists_sliceChart_param le_rfl hS2 hp₀S
  have hφ_cd0 := hφ_cd 0 (Metric.mem_ball_self hδ_pos)
  have hφ_nc0 := hφ_nc 0 (Metric.mem_ball_self hδ_pos)
  have hφS : ∀ᶠ u in 𝓝 0, φ u ∈ S :=
    Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hδ_pos) fun u hu ↦ (hφ_bij.mapsTo hu).1
  have hmax_loc : IsLocalMax (fun u ↦ ‖φ u‖ ^ 2) 0 := by
    filter_upwards [Metric.ball_mem_nhds 0 hδ_pos] with u hu
    rw [hφ0]
    exact hp₀max (hφ_bij.mapsTo hu).1
  have hnorm_cd : ContDiffAt ℝ 2 (fun u ↦ ‖φ u‖ ^ 2) 0 :=
    (contDiff_id.norm_sq ℝ).contDiffAt.comp 0 hφ_cd0
  have hp₀_orth : p₀ ∈ (fderiv ℝ φ 0).rangeᗮ := by
    rw [Submodule.mem_orthogonal]
    rintro _ ⟨v, rfl⟩
    have hd : HasFDerivAt (fun u ↦ ‖φ u‖ ^ 2)
        ((2 : ℕ) • (innerSL ℝ p₀).comp (fderiv ℝ φ 0)) 0 := by
      have hd0 := (hφ_cd0.differentiableAt (by norm_num)).hasFDerivAt.norm_sq
      simpa [hφ0] using hd0
    have hzero := hmax_loc.hasFDerivAt_eq_zero hd
    have hv := congrArg (fun L : ℝ² →L[ℝ] ℝ ↦ L v) hzero
    simp only [nsmul_eq_mul, Nat.cast_ofNat, smul_apply, ContinuousLinearMap.comp_apply,
      innerSL_apply_apply, zero_apply] at hv
    have hv' : ⟪p₀, fderiv ℝ φ 0 v⟫_ℝ = 0 := mul_left_cancel₀ two_ne_zero (by simpa using hv)
    change ⟪(fderiv ℝ φ 0) v, p₀⟫_ℝ = 0
    rwa [real_inner_comm]
  have hhess_neg : ∀ v : ℝ², v ≠ 0 →
      ⟪p₀, fderiv ℝ (fderiv ℝ φ) 0 v v⟫_ℝ < 0 := fun v hv ↦ by
    have hle := hessianQuadraticForm_nonpos_of_isLocalMax hnorm_cd hmax_loc v
    let γ : ℝ → ℝ² := fun t ↦ t • v
    let ψ : ℝ → ℝ³ := φ ∘ γ
    have hγ0 : γ 0 = 0 := by simp [γ]
    have hγ_cd : ContDiff ℝ ⊤ γ := contDiff_id.smul contDiff_const
    have hγ_d : ∀ t : ℝ, HasDerivAt γ v t := fun t ↦ by
      change HasDerivAt (fun t ↦ t • v) v t
      simpa using (hasDerivAt_id t).smul_const v
    have hγ_deriv : deriv γ = fun _ ↦ v := funext fun t ↦ (hγ_d t).deriv
    have hγ_d2 : iteratedDeriv 2 γ 0 = 0 := by
      rw [iteratedDeriv_succ, iteratedDeriv_one, hγ_deriv, deriv_const]
    have hψ_cd : ContDiffAt ℝ 2 ψ 0 :=
      (hγ0 ▸ hφ_cd0).comp 0 ((hγ_cd.contDiffAt (x := 0)).of_le (by simp))
    have hψ_d0 : deriv ψ 0 = fderiv ℝ φ 0 v := by
      have hd := ((hγ0 ▸ hφ_cd0).differentiableAt (by norm_num)).hasFDerivAt.comp 0
        (hγ_d 0).hasFDerivAt
      simpa [ψ, ContinuousLinearMap.comp_apply, hγ0] using hd.hasDerivAt.deriv
    have hψ_d2 : iteratedDeriv 2 ψ 0 = fderiv ℝ (fderiv ℝ φ) 0 v v := by
      rw [TauCeti.iteratedDeriv_two_comp (hγ0 ▸ hφ_cd0)
        ((hγ_cd.contDiffAt (x := 0)).of_le (by simp)), hγ_deriv, hγ_d2, map_zero, add_zero, hγ0]
    have hnorm_eq : (fun t ↦ ‖ψ t‖ ^ 2) = (fun u ↦ ‖φ u‖ ^ 2) ∘ γ := rfl
    have hid2 : iteratedDeriv 2 (fun t ↦ ‖ψ t‖ ^ 2) 0 =
        TauCeti.hessianQuadraticForm (fun u ↦ ‖φ u‖ ^ 2) 0 v := by
      rw [hnorm_eq, TauCeti.iteratedDeriv_two_comp (hγ0 ▸ hnorm_cd)
        ((hγ_cd.contDiffAt (x := 0)).of_le (by simp)), hγ_deriv, hγ_d2, map_zero, add_zero, hγ0,
        TauCeti.hessianQuadraticForm_apply]
    have hψ_nhds : ∀ᶠ t in 𝓝 (0 : ℝ), ContDiffAt ℝ 2 ψ t := hψ_cd.eventually (by norm_num)
    have hderiv_sq : deriv (fun t ↦ ‖ψ t‖ ^ 2) =ᶠ[𝓝 0]
        fun t ↦ 2 * ⟪ψ t, deriv ψ t⟫_ℝ := by
      filter_upwards [hψ_nhds] with t ht
      have hdt : HasDerivAt ψ (deriv ψ t) t :=
        (ht.differentiableAt (by norm_num)).hasDerivAt
      have hdin : HasDerivAt (fun s ↦ ⟪ψ s, ψ s⟫_ℝ) (⟪ψ t, deriv ψ t⟫_ℝ + ⟪deriv ψ t, ψ t⟫_ℝ) t :=
        hdt.inner ℝ hdt
      have hsq : (fun s ↦ ‖ψ s‖ ^ 2) = fun s ↦ ⟪ψ s, ψ s⟫_ℝ :=
        funext fun s ↦ (real_inner_self_eq_norm_sq _).symm
      rw [hsq, hdin.deriv, real_inner_comm (deriv ψ t) (ψ t)]
      ring
    have hderiv_ψ1 : ContDiffAt ℝ 1 (deriv ψ) 0 := by
      have heq : deriv ψ = fun t ↦ fderiv ℝ ψ t 1 := funext fun t ↦ rfl
      rw [heq]
      obtain ⟨f', ⟨s, hs, hsf'⟩, hf'_cd⟩ := (contDiffAt_succ_iff_hasFDerivAt (n := 1)).mp hψ_cd
      exact ((ContinuousLinearMap.apply ℝ ℝ³ (1 : ℝ)).contDiff.contDiffAt.comp 0
        (hf'_cd.congr_of_eventuallyEq
          (Filter.eventually_of_mem hs fun t ht ↦ (hsf' t ht).fderiv)))
    have hd_dd : HasDerivAt (fun t ↦ 2 * ⟪ψ t, deriv ψ t⟫_ℝ)
        (2 * (⟪deriv ψ 0, deriv ψ 0⟫_ℝ + ⟪ψ 0, deriv (deriv ψ) 0⟫_ℝ)) 0 := by
      have hd1 : HasDerivAt ψ (deriv ψ 0) 0 :=
        (hψ_cd.differentiableAt (by norm_num)).hasDerivAt
      have hd2 : HasDerivAt (deriv ψ) (deriv (deriv ψ) 0) 0 :=
        (hderiv_ψ1.differentiableAt (by norm_num)).hasDerivAt
      simpa [add_comm] using (hd1.inner ℝ hd2).const_mul (2 : ℝ)
    have hid2_val : iteratedDeriv 2 (fun t ↦ ‖ψ t‖ ^ 2) 0 =
        2 * (‖fderiv ℝ φ 0 v‖ ^ 2 + ⟪p₀, fderiv ℝ (fderiv ℝ φ) 0 v v⟫_ℝ) := by
      rw [iteratedDeriv_succ, iteratedDeriv_one, hderiv_sq.deriv_eq, hd_dd.deriv, hψ_d0,
        show ψ 0 = p₀ by simp [ψ, γ, hφ0], real_inner_self_eq_norm_sq,
        ← iteratedDeriv_one (f := ψ), ← iteratedDeriv_succ, hψ_d2]
    have hinj : Function.Injective (fderiv ℝ φ 0) :=
      (injective_fderiv_iff_normalCross_ne_zero φ 0).mpr hφ_nc0
    have hfv_ne : fderiv ℝ φ 0 v ≠ 0 := fun h0 ↦ hv (hinj (by rw [h0, map_zero]))
    have hnorm_pos : 0 < ‖fderiv ℝ φ 0 v‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hfv_ne)
    linarith [hle, hid2, hid2_val, hnorm_pos]
  set s : ℝ := ⟪unitNormal φ 0, p₀⟫_ℝ
  have hp₀_eq : p₀ = s • unitNormal φ 0 := eq_smul_unitNormal_of_mem_orthogonal hφ_nc0 hp₀_orth
  have hneg_posDef : ((-s) • secondFundFormMat φ 0).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (isHermitian_of_isSymm ((secondFundFormMat_isSymm hφ_cd0).smul (-s))) fun x hx ↦ ?_
    let v : ℝ² := WithLp.toLp 2 x
    have hv : v ≠ 0 := fun h0 ↦ hx (congrArg WithLp.ofLp h0)
    have hht := hessianQuadraticForm_height_eq hφ_cd0 hφ_nc0 hp₀_orth v
    have hht_eq : TauCeti.hessianQuadraticForm (fun u ↦ ⟪φ u - φ 0, p₀⟫_ℝ) 0 v =
        ⟪p₀, fderiv ℝ (fderiv ℝ φ) 0 v v⟫_ℝ := by
      let ℓ : ℝ³ →L[ℝ] ℝ := innerSL ℝ p₀
      have hfun : (fun u ↦ ⟪φ u - φ 0, p₀⟫_ℝ) = fun u ↦ ℓ (φ u) - ⟪φ 0, p₀⟫_ℝ := by
        ext u; simp [ℓ, inner_sub_left, real_inner_comm]
      have hf_sub : fderiv ℝ (fun u ↦ ℓ (φ u) - ⟪φ 0, p₀⟫_ℝ) = fderiv ℝ (ℓ ∘ φ) := by
        ext u w; rw [fderiv_sub_const]; rfl
      rw [hfun, TauCeti.hessianQuadraticForm_apply, hf_sub,
        ← TauCeti.hessianQuadraticForm_apply, ℓ.hessianQuadraticForm_comp_left_apply hφ_cd0 v]
      rfl
    have hneg_lt : s * (x ⬝ᵥ (secondFundFormMat φ 0 *ᵥ x)) < 0 := by
      have hx' : WithLp.ofLp v = x := rfl
      change TauCeti.hessianQuadraticForm (fun u ↦ ⟪φ u - φ 0, p₀⟫_ℝ) 0 v =
        s * (WithLp.ofLp v ⬝ᵥ (secondFundFormMat φ 0 *ᵥ WithLp.ofLp v)) at hht
      rw [hht_eq, hx'] at hht
      rw [← hht]
      exact hhess_neg v hv
    simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, neg_mul]
    exact neg_pos.mpr hneg_lt
  have hs_ne : s ≠ 0 := fun hs0 ↦ by
    have hdet := hneg_posDef.det_pos
    simp [hs0] at hdet
  have hdet_pos : 0 < (secondFundFormMat φ 0).det := by
    have hdet := hneg_posDef.det_pos
    rw [Matrix.det_smul, Fintype.card_fin] at hdet
    have hpow : 0 < (-s) ^ 2 := sq_pos_of_ne_zero (neg_ne_zero.mpr hs_ne)
    exact pos_of_mul_pos_right hdet hpow.le
  have hK_pos : 0 < gaussCurvature φ 0 := by
    rw [gaussCurvature_eq_det_div hφ_nc0]
    exact div_pos hdet_pos ((firstFundForm_det_pos_iff φ 0).mpr hφ_nc0)
  exact ⟨p₀, hp₀S, (hasA1PlusContactAt_iff_gaussCurvature_pos le_rfl hS2 hφ_cd0 hφ0 hφ_nc0
    hφS).mpr hK_pos⟩

private lemma isOpen_gaussCurvature_set {S : Set ℝ³}
    (hS2 : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, ℝ³) 2 2 S) {P : ℝ → Prop}
    (hP : IsOpen {x : ℝ | P x}) :
    IsOpen {p : ↥S | ∃ φ : ℝ² → ℝ³,
      ContDiffAt ℝ 2 φ 0 ∧ φ 0 = p.1 ∧ normalCross φ 0 ≠ 0 ∧ (∀ᶠ u in 𝓝 0, φ u ∈ S) ∧
        P (gaussCurvature φ 0)} := by
  rw [isOpen_iff_mem_nhds]
  rintro p ⟨ψ, hψ, hψ0, hψnc, hψS, hPψ⟩
  obtain ⟨φ, δ, W, hδ_pos, hW_open, hpW, hφ0, hφ_cd, hφ_nc, hφ_bij, τ, hτ_cont, hτ_φ, hφ_τ⟩ :=
    exists_sliceChart_param le_rfl hS2 p.2
  have hφ_cd0 := hφ_cd 0 (Metric.mem_ball_self hδ_pos)
  have hφ_nc0 := hφ_nc 0 (Metric.mem_ball_self hδ_pos)
  have hφS0 : ∀ᶠ u in 𝓝 0, φ u ∈ S :=
    Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hδ_pos) fun u hu ↦ (hφ_bij.mapsTo hu).1
  have hKeq : gaussCurvature φ 0 = gaussCurvature ψ 0 :=
    gaussCurvature_eq_of_submanifold le_rfl hS2 hφ_cd0 hφ0 hφ_nc0 hφS0 hψ hψ0 hψnc hψS
  have hP0 : P (gaussCurvature φ 0) := hKeq ▸ hPψ
  have hcont_K := continuousOn_gaussCurvature Metric.isOpen_ball hφ_cd hφ_nc
  have hnh_K : {u | P (gaussCurvature φ u)} ∈ 𝓝 (0 : ℝ²) :=
    (hcont_K.continuousAt (Metric.ball_mem_nhds 0 hδ_pos)).preimage_mem_nhds
      (hP.mem_nhds hP0)
  obtain ⟨η, hη_pos, hη_sub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hnh_K
    (Metric.ball_mem_nhds 0 hδ_pos))
  have hτ0 : τ p.1 = 0 := by rw [← hφ0]; exact hτ_φ 0 (Metric.mem_ball_self hδ_pos)
  have hτ_nhd : W ∩ τ ⁻¹' Metric.ball 0 η ∈ 𝓝 p.1 :=
    Filter.inter_mem (hW_open.mem_nhds hpW)
      ((hτ_cont.continuousAt (hW_open.mem_nhds hpW)).preimage_mem_nhds
        (by rw [hτ0]; exact Metric.ball_mem_nhds 0 hη_pos))
  filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds hτ_nhd] with q ⟨hqW, hqη⟩
  set u := τ q.1
  have hu0 : u + (0 : ℝ²) = u := add_zero u
  have hu_ball : u ∈ Metric.ball 0 δ := (hη_sub hqη).2
  have hPu : P (gaussCurvature φ u) := (hη_sub hqη).1
  have hφ_cdu := hφ_cd u hu_ball
  have hφ_ncu := hφ_nc u hu_ball
  refine ⟨fun v ↦ φ (u + v), ?_, ?_, ?_, ?_, ?_⟩
  · exact (hu0 ▸ hφ_cdu).comp 0 ((contDiff_const.add contDiff_id).contDiffAt)
  · simpa using hφ_τ q.1 ⟨q.2, hqW⟩
  · have hfd : fderiv ℝ (fun v ↦ φ (u + v)) 0 = fderiv ℝ φ u := by
      have hd : HasFDerivAt (fun v ↦ φ (u + v))
          ((fderiv ℝ φ (u + 0)).comp (ContinuousLinearMap.id ℝ ℝ²)) 0 :=
        ((hu0 ▸ hφ_cdu).differentiableAt (by norm_num)).hasFDerivAt.comp (0 : ℝ²)
          ((hasFDerivAt_id (0 : ℝ²)).const_add u)
      simpa [hu0] using hd.fderiv
    have hpt : ∀ i : Fin 2, paramTangent (fun v ↦ φ (u + v)) 0 i = paramTangent φ u i :=
      fun i ↦ by simp [paramTangent_def, hfd]
    simpa [normalCross_def, hpt 0, hpt 1] using hφ_ncu
  · have ht : Filter.Tendsto (fun v : ℝ² ↦ u + v) (𝓝 0) (𝓝 u) := by
      have hca : ContinuousAt (fun v : ℝ² ↦ u + v) 0 := continuousAt_const.add continuousAt_id
      simpa [hu0] using hca.tendsto
    have hnh_u : ∀ᶠ v in 𝓝 (0 : ℝ²), u + v ∈ Metric.ball 0 δ :=
      ht.eventually (Metric.isOpen_ball.mem_nhds hu_ball)
    filter_upwards [hnh_u] with v hv
    exact (hφ_bij.mapsTo hv).1
  · rwa [gaussCurvature_comp_add hφ_cdu]

/-- **Remark `\ref{teo:ovaloide}`**: A closed surface `S ⊆ ℝ³` is an ovaloid if and only if its
parabolic set is empty. -/
theorem isOvaloid_iff_parabolicSet_eq_empty {S : Set ℝ³} (hS : IsClosedSurface S) :
    IsOvaloid S ↔ parabolicSet S = ∅ := by
  have hS2 : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, ℝ³) 2 2 S :=
    Manifold.isEmbeddedSubmanifold_mono_regularity (by simp) hS.isEmbeddedSubmanifold
  constructor
  · intro hOv
    ext p
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hp
    obtain ⟨hpS, φ, hφ, hφ0, hφnc, hφS, hpar⟩ := mem_parabolicSet_iff.mp hp
    have hA1 := hOv.2 p hpS
    have hK_pos := (hasA1PlusContactAt_iff_gaussCurvature_pos le_rfl hS2 hφ hφ0 hφnc hφS).mp hA1
    have hK_zero := (extParabolicFun_eq_zero_iff_gaussCurvature_eq_zero hφ hφnc).mp hpar
    linarith
  · intro hemp
    refine ⟨hS, ?_⟩
    let Upos : Set ↥S := {p | ∃ φ : ℝ² → ℝ³,
      ContDiffAt ℝ 2 φ 0 ∧ φ 0 = p.1 ∧ normalCross φ 0 ≠ 0 ∧ (∀ᶠ u in 𝓝 0, φ u ∈ S) ∧
        0 < gaussCurvature φ 0}
    let Uneg : Set ↥S := {p | ∃ φ : ℝ² → ℝ³,
      ContDiffAt ℝ 2 φ 0 ∧ φ 0 = p.1 ∧ normalCross φ 0 ≠ 0 ∧ (∀ᶠ u in 𝓝 0, φ u ∈ S) ∧
        gaussCurvature φ 0 < 0}
    have hdisj : Disjoint Upos Uneg := by
      rw [Set.disjoint_left]
      rintro p ⟨φ, hφ, hφ0, hφnc, hφS, hK_pos⟩ ⟨ψ, hψ, hψ0, hψnc, hψS, hK_neg⟩
      have hK_eq := gaussCurvature_eq_of_submanifold le_rfl hS2 hφ hφ0 hφnc hφS hψ hψ0 hψnc hψS
      linarith
    have hcover : (Set.univ : Set ↥S) ⊆ Upos ∪ Uneg := fun p _ ↦ by
      obtain ⟨φ, δ, _, hδ_pos, _, _, hφ0, hφ_cd, hφ_nc, hφ_bij, _⟩ :=
        exists_sliceChart_param le_rfl hS2 p.2
      have hφ_cd0 := hφ_cd 0 (Metric.mem_ball_self hδ_pos)
      have hφ_nc0 := hφ_nc 0 (Metric.mem_ball_self hδ_pos)
      have hφS : ∀ᶠ u in 𝓝 0, φ u ∈ S :=
        Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hδ_pos) fun u hu ↦ (hφ_bij.mapsTo hu).1
      have hne0 : gaussCurvature φ 0 ≠ 0 := fun hz ↦ by
        have hmem : p.1 ∈ parabolicSet S :=
          (mem_parabolicSet_iff_of_submanifold le_rfl hS2 hφ_cd0 hφ0 hφ_nc0 hφS).mpr
            ((extParabolicFun_eq_zero_iff_gaussCurvature_eq_zero hφ_cd0 hφ_nc0).mpr hz)
        rw [hemp] at hmem
        exact hmem
      rcases lt_or_gt_of_ne hne0 with hlt | hgt
      · exact Or.inr ⟨φ, hφ_cd0, hφ0, hφ_nc0, hφS, hlt⟩
      · exact Or.inl ⟨φ, hφ_cd0, hφ0, hφ_nc0, hφS, hgt⟩
    have hopen_pos : IsOpen Upos := isOpen_gaussCurvature_set hS2 isOpen_Ioi
    have hopen_neg : IsOpen Uneg := isOpen_gaussCurvature_set hS2 isOpen_Iio
    obtain ⟨p₀, hp₀S, hp₀A1⟩ := exists_hasA1PlusContactAt_of_isClosedSurface hS
    have hp₀_Upos : (⟨p₀, hp₀S⟩ : ↥S) ∈ Upos := by
      obtain ⟨φ, δ, _, hδ_pos, _, _, hφ0, hφ_cd, hφ_nc, hφ_bij, _⟩ :=
        exists_sliceChart_param le_rfl hS2 hp₀S
      have hφ_cd0 := hφ_cd 0 (Metric.mem_ball_self hδ_pos)
      have hφ_nc0 := hφ_nc 0 (Metric.mem_ball_self hδ_pos)
      have hφS : ∀ᶠ u in 𝓝 0, φ u ∈ S :=
        Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hδ_pos) fun u hu ↦ (hφ_bij.mapsTo hu).1
      exact ⟨φ, hφ_cd0, hφ0, hφ_nc0, hφS,
        (hasA1PlusContactAt_iff_gaussCurvature_pos le_rfl hS2 hφ_cd0 hφ0 hφ_nc0 hφS).mp hp₀A1⟩
    have hpre : IsPreconnected (Set.univ : Set ↥S) :=
      (isConnected_iff_connectedSpace.mp hS.isConnected).isPreconnected_univ
    have hsub : Set.univ ⊆ Upos :=
      hpre.subset_left_of_subset_union hopen_pos hopen_neg hdisj hcover
        ⟨⟨p₀, hp₀S⟩, trivial, hp₀_Upos⟩
    intro p hp
    have hmem : (⟨p, hp⟩ : ↥S) ∈ Upos := hsub trivial
    obtain ⟨φ, hφ, hφ0, hφnc, hφS, hK_pos⟩ := hmem
    exact (hasA1PlusContactAt_iff_gaussCurvature_pos le_rfl hS2 hφ hφ0 hφnc hφS).mpr hK_pos

end RemarkOvaloid

/-! ### 3. Euclidean Spheres and Inverted Spheres (`\ref{cor:mSac_ov}`) -/

section SpheresOvaloids

/-- Every Euclidean sphere `euclidSphere p₀ r` (`r > 0`) is a closed surface. -/
theorem isClosedSurface_euclidSphere (p₀ : ℝ³) {r : ℝ} (hr : 0 < r) :
    IsClosedSurface (euclidSphere p₀ r) := by
  refine ⟨⟨p₀ + r • !₂[1, 0, 0], ?_⟩, isCompact_euclidSphere p₀ r, ?_,
    isEmbeddedSubmanifold_euclidSphere p₀ hr⟩
  · rw [mem_euclidSphere_iff, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hr.le]
    have hsq : ‖(!₂[1, 0, 0] : ℝ³)‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_three]
      norm_num
    have h1 : ‖(!₂[1, 0, 0] : ℝ³)‖ = 1 := by nlinarith [norm_nonneg (!₂[1, 0, 0] : ℝ³)]
    rw [h1, mul_one]
  · have hrank : 1 < Module.rank ℝ ℝ³ := by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
      norm_num
    exact isConnected_sphere hrank p₀ hr.le

/-- Every Euclidean sphere `euclidSphere p₀ r` (`r > 0`) is an ovaloid. -/
theorem isOvaloid_euclidSphere (p₀ : ℝ³) {r : ℝ} (hr : 0 < r) :
    IsOvaloid (euclidSphere p₀ r) :=
  (isOvaloid_iff_parabolicSet_eq_empty (isClosedSurface_euclidSphere p₀ hr)).mpr
    (parabolicSet_euclidSphere_eq_empty p₀ hr)

/-- **Corollary `\ref{cor:mSac_ov}`**: For any center `p₀ : ℝ³` and radius `r > 0`, the inverted
sphere `invertedSphere p₀ r` is an ovaloid if and only if
`2 * r + √(p₀ 2 ^ 2 + r ^ 2) < √(p₀ 0 ^ 2 + p₀ 1 ^ 2)` or
`2 * r + √(p₀ 0 ^ 2 + p₀ 1 ^ 2 + r ^ 2) < |p₀ 2|`. -/
theorem isOvaloid_invertedSphere_iff (p₀ : ℝ³) {r : ℝ} (hr : 0 < r) :
    IsOvaloid (invertedSphere p₀ r) ↔
      2 * r + Real.sqrt (p₀ 2 ^ 2 + r ^ 2) < Real.sqrt (p₀ 0 ^ 2 + p₀ 1 ^ 2) ∨
      2 * r + Real.sqrt (p₀ 0 ^ 2 + p₀ 1 ^ 2 + r ^ 2) < |p₀ 2| := by
  constructor
  · intro hOv
    have hdisj : Disjoint (euclidSphere p₀ r) lightCone :=
      (isBounded_mobiusInvSet_iff_disjoint_lightCone (isCompact_euclidSphere p₀ r)
        (Manifold.isEmbeddedSubmanifold_mono_regularity (by simp)
          (isEmbeddedSubmanifold_euclidSphere p₀ hr))).mp hOv.isCompact.isBounded
    have hlt := (disjoint_euclidSphere_lightCone_iff p₀ hr).mp hdisj
    have hp₀ : p₀ ≠ 0 := fun h0 ↦ by
      rw [h0] at hlt
      norm_num at hlt
      linarith [sq_pos_of_ne_zero hr.ne']
    have hemp := (isOvaloid_iff_parabolicSet_eq_empty hOv.isClosedSurface).mp hOv
    exact (parabolicSet_invertedSphere_empty_iff hp₀ hr).mp hemp
  · intro hcond
    have hp₀ : p₀ ≠ 0 := fun h0 ↦ by
      rw [h0] at hcond
      rcases hcond with h1 | h1 <;>
        · simp only [Fin.isValue, PiLp.zero_apply, ne_eq, OfNat.ofNat_ne_zero,
            not_false_eq_true, zero_pow, zero_add, add_zero, Real.sqrt_sq hr.le, Real.sqrt_zero,
            abs_zero] at h1
          linarith
    have hlt : 2 * r ^ 2 < (Real.sqrt (p₀ 0 ^ 2 + p₀ 1 ^ 2) - |p₀ 2|) ^ 2 := by
      set s₀ := Real.sqrt (p₀ 0 ^ 2 + p₀ 1 ^ 2)
      set c := |p₀ 2|
      rcases hcond with h1 | h2
      · have hc_le : c ≤ Real.sqrt (p₀ 2 ^ 2 + r ^ 2) := by
          dsimp only [c]
          rw [← Real.sqrt_sq (abs_nonneg (p₀ 2)), sq_abs]
          exact Real.sqrt_le_sqrt (by linarith [sq_nonneg r])
        have hdiff : 2 * r < s₀ - c := by linarith
        nlinarith
      · have hs_le : s₀ ≤ Real.sqrt (p₀ 0 ^ 2 + p₀ 1 ^ 2 + r ^ 2) :=
          Real.sqrt_le_sqrt (by linarith [sq_nonneg r])
        have hdiff : 2 * r < c - s₀ := by linarith
        nlinarith
    obtain ⟨e⟩ := (homeomorph_invertedSphere_iff p₀ hr).mpr hlt
    have hclosed_sph := isClosedSurface_euclidSphere p₀ hr
    have hconn_sph : ConnectedSpace ↥(euclidSphere p₀ r) :=
      isConnected_iff_connectedSpace.mp hclosed_sph.isConnected
    have hconn_inv : IsConnected (invertedSphere p₀ r) := by
      rw [isConnected_iff_connectedSpace]
      exact e.symm.surjective.connectedSpace e.symm.continuous
    have hne_inv : (invertedSphere p₀ r).Nonempty := by
      obtain ⟨p, hp⟩ := hclosed_sph.nonempty
      exact ⟨(e.symm ⟨p, hp⟩).1, (e.symm ⟨p, hp⟩).2⟩
    have hcomp_inv : IsCompact (invertedSphere p₀ r) := by
      have himg : (Subtype.val ∘ e.symm) '' Set.univ = invertedSphere p₀ r := by
        rw [Set.image_univ, Set.range_comp, e.symm.surjective.range_eq, Set.image_univ,
          Subtype.range_coe]
      rw [← himg]
      exact (isCompact_iff_isCompact_univ.mp hclosed_sph.isCompact).image
        (continuous_subtype_val.comp e.symm.continuous)
    have hclosed_inv : IsClosedSurface (invertedSphere p₀ r) :=
      ⟨hne_inv, hcomp_inv, hconn_inv, isEmbeddedSubmanifold_invertedSphere p₀ hr⟩
    exact (isOvaloid_iff_parabolicSet_eq_empty hclosed_inv).mpr
      ((parabolicSet_invertedSphere_empty_iff hp₀ hr).mpr hcond)

end SpheresOvaloids

end Papers.arxiv_2211_10323
