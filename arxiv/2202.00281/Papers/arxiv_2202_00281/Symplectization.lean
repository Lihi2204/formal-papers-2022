/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Urs Frauenfelder, "The Gradient flow
   equation of Rabinowitz action functional in a symplectization", arXiv:2202.00281,
   https://arxiv.org/abs/2202.00281. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Geometry.Contact.Reeb
public import TauCeti.Geometry.Contact.Standard
public import TauCeti.Geometry.Contact.Symplectization.Basic
public import TauCeti.Geometry.Symplectic.Manifold.JHolomorphic

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Geometry.Contact.Symplectization.Hamiltonian

/-!
# Symplectization of a Contact Manifold and SFT-Like Almost Complex Structures

Formalizes the geometric setup of Sections 1–2 of Urs Frauenfelder, *"The Gradient flow equation
of Rabinowitz action functional in a symplectization"* (`arXiv:2202.00281`):

1. **Symplectization `(ℝ × M, ω = d(e^r α))` and Hamiltonian `H(r, x) = e^r - 1`**:
   `symplectizationOmega`, `symplectizationHam`, `symplectizationHamField`, the zero-level
   characterization `H⁻¹(0) = {0} × M`, and the Hamiltonian vector field identity `dH = ω(·, X_H)`
   showing `X_H = (0, R_α)`.
2. **`ℝ`-translation action `(r₁)_* (r₂, x) = (r₁ + r₂, x)`**: `rShift`, `rShiftTangent`,
   differential pushforward `mfderiv_rShift_apply`, and shift transformation identities for `H`
   and `ω`.
3. **SFT-like time-dependent almost complex structures**: `IsSFTLikeFamily` encoding `1`-periodicity
   in `t`, `ω`-compatibility, `ℝ`-invariance, `J_t R_α = -∂_r`, `J_t ∂_r = R_α`, and preservation of
   the contact distribution `ξ = ker α`, together with an explicit non-degenerate witness
   `stdSFTLikeFamily` on the symplectization of `(ℝ³, dz - x dy)`.

## Main declarations

* `Papers.arxiv_2202_00281.symplectizationOmega`,
  `Papers.arxiv_2202_00281.isSymplectic_symplectizationOmega`
* `Papers.arxiv_2202_00281.symplectizationHam`,
  `Papers.arxiv_2202_00281.symplectizationHamField`,
  `Papers.arxiv_2202_00281.eval₂_symplectizationOmega_symplectizationHamField_eq_mvfderiv`,
  `Papers.arxiv_2202_00281.eq_symplectizationHamField_of_eval₂_eq`
* `Papers.arxiv_2202_00281.rShift`, `Papers.arxiv_2202_00281.rShiftTangent`,
  `Papers.arxiv_2202_00281.symplectizationHam_rShift`,
  `Papers.arxiv_2202_00281.symplectizationHam_neg_rShift`
* `Papers.arxiv_2202_00281.IsSFTLikeFamily`,
  `Papers.arxiv_2202_00281.stdSFTLikeFamily`,
  `Papers.arxiv_2202_00281.isSFTLikeFamily_stdSFTLikeFamily`

## Source correspondence

* Section 1 (`arXiv:2202.00281`, lines 121–139): `rShift`, `symplectizationHam_rShift`.
* Section 2 (`arXiv:2202.00281`, lines 164–209, ): `symplectizationOmega`,
  `liouvilleTangent`, `symplectizationHam`, `symplectizationHamField`, `IsSFTLikeFamily`.

## Formalization Notes

* None in Section 2 (see `README.md#formalization-notes` for the sign discrepancy in the
  explicit logarithmic formula for `σ_u(s)` in Sections 1 and 5).
-/

public section

noncomputable section

open Manifold TauCeti
open scoped ContDiff Manifold

namespace Papers.arxiv_2202_00281

section BaseProduct

variable {M : Type*}

/-- The radial Hamiltonian `H : ℝ × M → ℝ`, `(r, x) ↦ e^r - 1`. -/
def symplectizationHam (p : ℝ × M) : ℝ :=
  Real.exp p.1 - 1

/-- Definitional expansion of `symplectizationHam`. -/
theorem symplectizationHam_def (p : ℝ × M) :
    symplectizationHam p = Real.exp p.1 - 1 :=
  (rfl)

@[simp]
theorem symplectizationHam_mk (r : ℝ) (x : M) :
    symplectizationHam (r, x) = Real.exp r - 1 :=
  (rfl)

/-- `H(r, x) > -1` everywhere on `ℝ × M`. -/
theorem symplectizationHam_gt_neg_one (p : ℝ × M) :
    -1 < symplectizationHam p := by
  rw [symplectizationHam_def]
  linarith [Real.exp_pos p.1]

/-- `H(r, x) + 1 = e^r > 0` everywhere on `ℝ × M`. -/
theorem symplectizationHam_add_one (p : ℝ × M) :
    symplectizationHam p + 1 = Real.exp p.1 := by
  rw [symplectizationHam_def]
  ring

/-- The zero level set `H⁻¹(0)` is `{0} × M`. -/
theorem symplectizationHam_eq_zero_iff (p : ℝ × M) :
    symplectizationHam p = 0 ↔ p.1 = 0 := by
  rw [symplectizationHam_def, sub_eq_zero, Real.exp_eq_one_iff]

/-- The `ℝ`-action on `ℝ × M` by translation of the first coordinate: `c_* (r, x) = (c + r, x)`. -/
def rShift (c : ℝ) (p : ℝ × M) : ℝ × M :=
  (c + p.1, p.2)

@[simp]
theorem rShift_apply (c : ℝ) (p : ℝ × M) :
    rShift c p = (c + p.1, p.2) :=
  (rfl)

theorem rShift_fst (c : ℝ) (p : ℝ × M) :
    (rShift c p).1 = c + p.1 :=
  (rfl)

theorem rShift_snd (c : ℝ) (p : ℝ × M) :
    (rShift c p).2 = p.2 :=
  (rfl)

theorem rShift_zero (p : ℝ × M) :
    rShift 0 p = p := by
  ext <;> simp

theorem rShift_add (c₁ c₂ : ℝ) (p : ℝ × M) :
    rShift (c₁ + c₂) p = rShift c₁ (rShift c₂ p) := by
  ext <;> simp [add_assoc]

theorem rShift_neg_rShift (c : ℝ) (p : ℝ × M) :
    rShift (-c) (rShift c p) = p := by
  rw [← rShift_add, neg_add_cancel, rShift_zero]

/-- Transformation of `H(r, x) = e^r - 1` under `c_*`: `H(c_* p) = e^c (H(p) + 1) - 1`. -/
theorem symplectizationHam_rShift (c : ℝ) (p : ℝ × M) :
    symplectizationHam (rShift c p) = Real.exp c * (symplectizationHam p + 1) - 1 := by
  simp only [symplectizationHam_def, rShift_fst, Real.exp_add]
  ring

/-- Transformation of `H` under `(-ρ)_*`: `H((-ρ)_* p) = e^{-ρ} H(p) + e^{-ρ} - 1`. -/
theorem symplectizationHam_neg_rShift (ρ : ℝ) (p : ℝ × M) :
    symplectizationHam (rShift (-ρ) p) =
      Real.exp (-ρ) * symplectizationHam p + Real.exp (-ρ) - 1 := by
  rw [symplectizationHam_rShift]
  ring

end BaseProduct

section ChartedSetup

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]

/-- Smoothness of `H(r, x) = e^r - 1` on `ℝ × M`. -/
theorem contMDiff_symplectizationHam :
    ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (symplectizationHam (M := M)) :=
  (Real.contDiff_exp.contMDiff.comp contMDiff_fst).sub contMDiff_const

/-- Smoothness of `rShift c` on `ℝ × M`. -/
theorem contMDiff_rShift (c : ℝ) :
    ContMDiff (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) ∞ (rShift c (M := M)) :=
  (contMDiff_const.add contMDiff_fst).prodMk contMDiff_snd

variable (I) in
/-- The Liouville unit radial vector field `∂_r = (1, 0)` on the symplectization `ℝ × M`. -/
def liouvilleTangent (p : ℝ × M) : TangentSpace (𝓘(ℝ).prod I) p :=
  (Manifold.tangentSpaceProdEquiv p).symm ((NormedSpace.fromTangentSpace p.1).symm 1, 0)

theorem tangentSpaceProdEquiv_liouvilleTangent (p : ℝ × M) :
    Manifold.tangentSpaceProdEquiv p (liouvilleTangent I p) =
      ((NormedSpace.fromTangentSpace p.1).symm 1, 0) :=
  ContinuousLinearEquiv.apply_symm_apply _ _

/-- Pointwise differential of `H(r, x) = e^r - 1` along a tangent vector `v` at `p`. -/
theorem mvfderiv_symplectizationHam_apply (p : ℝ × M)
    (v : TangentSpace (𝓘(ℝ).prod I) p) :
    mvfderiv (𝓘(ℝ).prod I) (symplectizationHam (M := M)) p v =
      Real.exp p.1 * NormedSpace.fromTangentSpace p.1 (Manifold.tangentSpaceProdEquiv p v).1 := by
  have hd : HasDerivAt (fun r : ℝ ↦ Real.exp r - 1) (Real.exp p.1) p.1 :=
    (Real.hasDerivAt_exp p.1).sub_const 1
  have hcomp : symplectizationHam (M := M) = (fun r : ℝ ↦ Real.exp r - 1) ∘ Prod.fst := rfl
  rw [hcomp, hd.mvfderiv_comp_fst_apply (J := I) v, Manifold.tangentSpaceProdEquiv_apply,
    mul_comm, smul_eq_mul]

variable (I) in
/-- The canonical tangent-space pushforward `d(c_*)_p : T_p(ℝ × M) →L[ℝ] T_{c_* p}(ℝ × M)`. -/
def rShiftTangent (c : ℝ) (p : ℝ × M) :
    TangentSpace (𝓘(ℝ).prod I) p →L[ℝ] TangentSpace (𝓘(ℝ).prod I) (rShift c p) :=
  let firstMap : TangentSpace 𝓘(ℝ) p.1 →L[ℝ] TangentSpace 𝓘(ℝ) (rShift c p).1 :=
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) (rShift c p).1).symm.toContinuousLinearMap.comp
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) p.1).toContinuousLinearMap
  let secondMap : TangentSpace I p.2 →L[ℝ] TangentSpace I (rShift c p).2 :=
    ContinuousLinearMap.id ℝ (TangentSpace I p.2)
  (Manifold.tangentSpaceProdEquiv (rShift c p)).symm.toContinuousLinearMap.comp
    ((firstMap.prodMap secondMap).comp
      (Manifold.tangentSpaceProdEquiv p).toContinuousLinearMap)

theorem tangentSpaceProdEquiv_rShiftTangent (c : ℝ) (p : ℝ × M)
    (v : TangentSpace (𝓘(ℝ).prod I) p) :
    Manifold.tangentSpaceProdEquiv (rShift c p) (rShiftTangent I c p v) =
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (rShift c p).1).symm
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) p.1 (Manifold.tangentSpaceProdEquiv p v).1),
       (Manifold.tangentSpaceProdEquiv p v).2) := by
  rw [rShiftTangent]
  dsimp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
  rw [ContinuousLinearEquiv.apply_symm_apply]
  rfl

@[simp]
theorem rShiftTangent_liouvilleTangent (c : ℝ) (p : ℝ × M) :
    rShiftTangent I c p (liouvilleTangent I p) = liouvilleTangent I (rShift c p) := by
  apply (Manifold.tangentSpaceProdEquiv (rShift c p)).injective
  simp only [tangentSpaceProdEquiv_rShiftTangent, tangentSpaceProdEquiv_liouvilleTangent]
  rfl

/-- The manifold derivative of `rShift c` at `p` equals `rShiftTangent I c p`. -/
theorem mfderiv_rShift_apply (c : ℝ) (p : ℝ × M) (v : TangentSpace (𝓘(ℝ).prod I) p) :
    mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (rShift c) p v = rShiftTangent I c p v := by
  apply (Manifold.tangentSpaceProdEquiv (rShift c p)).injective
  have h1 : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) (fun r : ℝ ↦ c + r) p.1 :=
    (contMDiffAt_const.add contMDiffAt_id : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ) ∞ _ p.1).mdifferentiableAt
      (by simp)
  have h2 : MDifferentiableAt I I (id : M → M) p.2 := mdifferentiableAt_id
  have hv_eq : v = (Manifold.tangentSpaceProdEquiv p).symm (Manifold.tangentSpaceProdEquiv p v) :=
    ((Manifold.tangentSpaceProdEquiv p).symm_apply_apply v).symm
  have hmap : Prod.map (fun r : ℝ ↦ c + r) (id : M → M) = rShift c := rfl
  have hprod : mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (rShift c) p v =
      (Manifold.tangentSpaceProdEquiv (rShift c p)).symm
        (mfderiv 𝓘(ℝ) 𝓘(ℝ) (fun r : ℝ ↦ c + r) p.1 (Manifold.tangentSpaceProdEquiv p v).1,
         mfderiv I I (id : M → M) p.2 (Manifold.tangentSpaceProdEquiv p v).2) := by
    conv_lhs => rw [hv_eq, ← hmap]
    exact Manifold.mfderiv_prodMap_apply (p := (p.1, p.2)) h1 h2
      (Manifold.tangentSpaceProdEquiv p v)
  rw [hprod, ContinuousLinearEquiv.apply_symm_apply, tangentSpaceProdEquiv_rShiftTangent]
  refine Prod.ext ?_ (by simp [mfderiv_id]; rfl)
  have hf : HasDerivAt (fun r : ℝ ↦ c + r) 1 p.1 := (hasDerivAt_id p.1).const_add c
  have hmf : mfderiv 𝓘(ℝ) 𝓘(ℝ) (fun r : ℝ ↦ c + r) p.1 =
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (rShift c p).1).symm.toContinuousLinearMap.comp
        ((ContinuousLinearMap.id ℝ ℝ).comp
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) p.1).toContinuousLinearMap) := by
    have hfd : HasFDerivAt (fun r : ℝ ↦ c + r) (ContinuousLinearMap.id ℝ ℝ) p.1 := by
      convert hf.hasFDerivAt using 1
      exact ContinuousLinearMap.ext fun x ↦ by simp
    rw [mfderiv_eq_fderiv, hfd.fderiv]
    rfl
  rw [hmf]
  simp
  rfl

end ChartedSetup

section SmoothManifoldForms

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

variable (I) in
/-- The canonical symplectic two-form `ω = d(e^r α)` on the symplectization `ℝ × M`. -/
def symplectizationOmega (α : SmoothForm I M ℝ 1) :
    SmoothTwoForm (𝓘(ℝ).prod I) (ℝ × M) :=
  mextDerivₗ (𝓘(ℝ).prod I) 1 α.symplectization

/-- Definitional expansion of `symplectizationOmega`. -/
theorem symplectizationOmega_def (α : SmoothForm I M ℝ 1) :
    symplectizationOmega I α = mextDerivₗ (𝓘(ℝ).prod I) 1 α.symplectization :=
  (rfl)

/-- When `α` is a contact form, `ω = d(e^r α)` is a symplectic two-form on `ℝ × M`. -/
theorem isSymplectic_symplectizationOmega {α : SmoothForm I M ℝ 1} (hα : α.IsContactForm) :
    (symplectizationOmega I α).IsSymplectic :=
  hα.isSymplectic_mextDerivₗ_symplectization

variable (I) in
/-- The Hamiltonian vector field `X_H = (0, R_α)` of `H(r, x) = e^r - 1` on `ℝ × M`. -/
def symplectizationHamField (α : SmoothForm I M ℝ 1) (p : ℝ × M) :
    TangentSpace (𝓘(ℝ).prod I) p :=
  (Manifold.tangentSpaceProdEquiv p).symm (0, α.reebVectorField p.2)

theorem tangentSpaceProdEquiv_symplectizationHamField (α : SmoothForm I M ℝ 1) (p : ℝ × M) :
    Manifold.tangentSpaceProdEquiv p (symplectizationHamField I α p) =
      (0, α.reebVectorField p.2) :=
  ContinuousLinearEquiv.apply_symm_apply _ _

@[simp]
theorem rShiftTangent_symplectizationHamField (α : SmoothForm I M ℝ 1) (c : ℝ) (p : ℝ × M) :
    rShiftTangent I c p (symplectizationHamField I α p) =
      symplectizationHamField I α (rShift c p) := by
  apply (Manifold.tangentSpaceProdEquiv (rShift c p)).injective
  simp only [tangentSpaceProdEquiv_rShiftTangent, tangentSpaceProdEquiv_symplectizationHamField,
    map_zero]
  rfl

/-- Rescaling of `ω = d(e^r α)` under `rShift c`: `(c_*)^* ω = e^c ω`. -/
theorem eval₂_symplectizationOmega_rShiftTangent (α : SmoothForm I M ℝ 1) (c : ℝ) (p : ℝ × M)
    (v w : TangentSpace (𝓘(ℝ).prod I) p) :
    (symplectizationOmega I α).eval₂ (rShift c p) (rShiftTangent I c p v)
        (rShiftTangent I c p w) =
      Real.exp c * (symplectizationOmega I α).eval₂ p v w := by
  rw [symplectizationOmega_def, SmoothForm.eval₂_mextDerivₗ_symplectization,
    SmoothForm.eval₂_mextDerivₗ_symplectization]
  simp only [tangentSpaceProdEquiv_rShiftTangent, rShift_fst, Real.exp_add,
    ContinuousLinearEquiv.apply_symm_apply]
  dsimp only [rShift]
  exact mul_assoc _ _ _

end SmoothManifoldForms

section ContactSymplectization

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- **Hamiltonian vector field equation `dH = ω(·, X_H)`**: for a contact form `α`,
`X_H = (0, R_α)` satisfies `ω(v, X_H(p)) = dH_p(v)` for all `v ∈ T_p(ℝ × M)`. -/
theorem eval₂_symplectizationOmega_symplectizationHamField_eq_mvfderiv
    {α : SmoothForm I M ℝ 1} (hα : α.IsContactForm) (p : ℝ × M)
    (v : TangentSpace (𝓘(ℝ).prod I) p) :
    (symplectizationOmega I α).eval₂ p v (symplectizationHamField I α p) =
      mvfderiv (𝓘(ℝ).prod I) (symplectizationHam (M := M)) p v := by
  rw [symplectizationOmega_def, SmoothForm.eval₂_mextDerivₗ_symplectization,
    tangentSpaceProdEquiv_symplectizationHamField, mvfderiv_symplectizationHam_apply]
  simp [hα.apply_reebVectorField, hα.mextDeriv_reebVectorField_right]

/-- Uniqueness of the Hamiltonian vector field `X_H` defined by `dH = ω(·, X_H)`. -/
theorem eq_symplectizationHamField_of_eval₂_eq
    {α : SmoothForm I M ℝ 1} (hα : α.IsContactForm) (p : ℝ × M)
    {w : TangentSpace (𝓘(ℝ).prod I) p}
    (hw : ∀ v, (symplectizationOmega I α).eval₂ p v w =
      mvfderiv (𝓘(ℝ).prod I) (symplectizationHam (M := M)) p v) :
    w = symplectizationHamField I α p := by
  have hnondeg := (isSymplectic_symplectizationOmega hα).isNondegenerate
  refine (hnondeg.isInvertible_flat p).injective (ContinuousLinearMap.ext fun v ↦ ?_)
  rw [SmoothTwoForm.flat_apply, SmoothTwoForm.flat_apply]
  have h1 := hw v
  have h2 := eval₂_symplectizationOmega_symplectizationHamField_eq_mvfderiv hα p v
  have halt := SmoothForm.isAlt_bilinFormAt (symplectizationOmega I α) p
  have halt_skew : ∀ a b : TangentSpace (𝓘(ℝ).prod I) p,
      (symplectizationOmega I α).eval₂ p a b = -(symplectizationOmega I α).eval₂ p b a := by
    intro a b
    have h0 : (symplectizationOmega I α).bilinFormAt p (a + b) (a + b) = 0 := halt (a + b)
    simp only [map_add, LinearMap.add_apply, halt a, halt b, zero_add, add_zero] at h0
    rw [← SmoothForm.bilinFormAt_apply, ← SmoothForm.bilinFormAt_apply]
    linarith
  have hflip1 := halt_skew w v
  have hflip2 := halt_skew (symplectizationHamField I α p) v
  linarith

/-! ### SFT-like time-dependent almost complex structures -/

variable (I) in
/-- A `1`-periodic family `J : ℝ → SmoothAlmostComplexStructure (𝓘(ℝ).prod I) (ℝ × M)` is
**SFT-like** on the symplectization `(ℝ × M, ω = d(e^r α))` when it is smooth, `ω`-compatible at
every `(t, p)`, invariant under the `ℝ`-translation action, exchanges the Reeb and Liouville
vector fields (`J_t R_α = -∂_r`, `J_t ∂_r = R_α`), and preserves the contact distribution
`ξ = ker α`. -/
structure IsSFTLikeFamily (α : SmoothForm I M ℝ 1) (hα : α.IsContactForm)
    (J : ℝ → SmoothAlmostComplexStructure (𝓘(ℝ).prod I) (ℝ × M)) : Prop where
  /-- `1`-periodicity in `t ∈ S¹ = ℝ / ℤ`. -/
  periodic : ∀ t : ℝ, J (t + 1) = J t
  /-- Smooth dependence on `t` along any tangent vector `(p, v)`. -/
  smooth_time : ∀ (p : ℝ × M) (v : TangentSpace (𝓘(ℝ).prod I) p),
    ContMDiff 𝓘(ℝ) (𝓘(ℝ).prod I).tangent ∞
      (fun t : ℝ ↦ Bundle.TotalSpace.mk' (ℝ × E) p ((J t) p v))
  /-- `ω`-compatibility at every `(t, p)`. -/
  compatible : ∀ (t : ℝ) (p : ℝ × M),
    (SmoothTwoForm.IsNondegenerate.symplecticFormAt
      (isSymplectic_symplectizationOmega hα).isNondegenerate p).Compatible
      ((J t).almostComplexStructureAt p)
  /-- Invariance under the `ℝ`-action `c_* (r, x) = (c + r, x)`. -/
  rInvariant : ∀ (t c : ℝ) (p : ℝ × M) (v : TangentSpace (𝓘(ℝ).prod I) p),
    J t (rShift c p) (rShiftTangent I c p v) = rShiftTangent I c p (J t p v)
  /-- `J_t R_α = -∂_r`. -/
  map_reeb : ∀ (t : ℝ) (p : ℝ × M),
    J t p (symplectizationHamField I α p) = -liouvilleTangent I p
  /-- `J_t ∂_r = R_α`. -/
  map_liouville : ∀ (t : ℝ) (p : ℝ × M),
    J t p (liouvilleTangent I p) = symplectizationHamField I α p
  /-- Preservation of the contact hyperplane distribution `ξ = ker α`. -/
  preserves_ker : ∀ (t : ℝ) (p : ℝ × M) (v : TangentSpace (𝓘(ℝ).prod I) p),
    (Manifold.tangentSpaceProdEquiv p v).1 = 0 →
      (Manifold.tangentSpaceProdEquiv p v).2 ∈ α.kerDistribution p.2 →
      (Manifold.tangentSpaceProdEquiv p (J t p v)).1 = 0 ∧
        (Manifold.tangentSpaceProdEquiv p (J t p v)).2 ∈ α.kerDistribution p.2

namespace IsSFTLikeFamily

variable {α : SmoothForm I M ℝ 1} {hα : α.IsContactForm}
  {J : ℝ → SmoothAlmostComplexStructure (𝓘(ℝ).prod I) (ℝ × M)}
  (hJ : IsSFTLikeFamily I α hα J)
include hJ

omit [FiniteDimensional ℝ E] in
/-- Nonnegativity of the Riemannian metric energy density `ω(v, J_t(p) v) ≥ 0`. -/
theorem eval₂_symplectizationOmega_J_self_nonneg (t : ℝ) (p : ℝ × M)
    (v : TangentSpace (𝓘(ℝ).prod I) p) :
    0 ≤ (symplectizationOmega I α).eval₂ p v (J t p v) := by
  by_cases hv : v = 0
  · subst hv
    simp
  · have ht := (hJ.compatible t p).tames v hv
    rw [SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply,
      SmoothAlmostComplexStructure.almostComplexStructureAt_apply] at ht
    exact le_of_lt ht

omit [FiniteDimensional ℝ E] in
/-- Strict positivity of `ω(v, J_t(p) v)` for `v ≠ 0`. -/
theorem eval₂_symplectizationOmega_J_self_pos (t : ℝ) (p : ℝ × M)
    {v : TangentSpace (𝓘(ℝ).prod I) p} (hv : v ≠ 0) :
    0 < (symplectizationOmega I α).eval₂ p v (J t p v) := by
  have ht := (hJ.compatible t p).tames v hv
  rw [SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply,
    SmoothAlmostComplexStructure.almostComplexStructureAt_apply] at ht
  exact ht

omit [FiniteDimensional ℝ E] in
/-- `ω(v, J_t(p) v) = 0` iff `v = 0`. -/
theorem eval₂_symplectizationOmega_J_self_eq_zero_iff (t : ℝ) (p : ℝ × M)
    (v : TangentSpace (𝓘(ℝ).prod I) p) :
    (symplectizationOmega I α).eval₂ p v (J t p v) = 0 ↔ v = 0 := by
  refine ⟨fun h0 ↦ ?_, fun hv ↦ by subst hv; simp⟩
  by_contra hv
  exact (hJ.eval₂_symplectizationOmega_J_self_pos t p hv).ne' h0

omit [FiniteDimensional ℝ E] in
/-- `J_t`-invariance of `ω`: `ω(J_t v, J_t w) = ω(v, w)`. -/
theorem eval₂_symplectizationOmega_J_apply_J (t : ℝ) (p : ℝ × M)
    (v w : TangentSpace (𝓘(ℝ).prod I) p) :
    (symplectizationOmega I α).eval₂ p (J t p v) (J t p w) =
      (symplectizationOmega I α).eval₂ p v w := by
  have hinv := (SymplecticForm.invariant_iff _ _).mp (hJ.compatible t p).invariant v w
  rw [SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply,
    SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply,
    SmoothAlmostComplexStructure.almostComplexStructureAt_apply,
    SmoothAlmostComplexStructure.almostComplexStructureAt_apply] at hinv
  exact hinv

end IsSFTLikeFamily

end ContactSymplectization

/-! ### Explicit non-degenerate SFT-like witness on `ℝ × ℝ³` -/

section StandardWitness

private def stdSFTBaseCLM :
    (ℝ × (ℝ × ℝ × ℝ)) →L[ℝ] (ℝ × (ℝ × ℝ × ℝ)) where
  toFun v := (-v.2.2.2, (v.2.2.1, -v.2.1, v.1))
  map_add' _ _ := by ext <;> simp <;> ring
  map_smul' _ _ := by ext <;> simp
  cont := by fun_prop

private def stdSFTDriftCLM :
    (ℝ × (ℝ × ℝ × ℝ)) →L[ℝ] (ℝ × (ℝ × ℝ × ℝ)) where
  toFun v := (v.2.2.1, (0, 0, -v.2.1))
  map_add' _ _ := by ext <;> simp; ring
  map_smul' _ _ := by ext <;> simp
  cont := by fun_prop

/-- Linear model endomorphism of `ℝ × (ℝ × ℝ × ℝ)` at `(r, (x, y, z))` sending
`(s, (a, b, c)) ↦ (-(c - x b), (b, -a, s - x a))`. -/
def stdSFTLinearMap (p : ℝ × (ℝ × ℝ × ℝ)) :
    (ℝ × (ℝ × ℝ × ℝ)) →L[ℝ] (ℝ × (ℝ × ℝ × ℝ)) :=
  stdSFTBaseCLM + p.2.1 • stdSFTDriftCLM

@[simp]
theorem stdSFTLinearMap_apply (p : ℝ × (ℝ × ℝ × ℝ)) (v : ℝ × (ℝ × ℝ × ℝ)) :
    stdSFTLinearMap p v =
      (-(v.2.2.2 - p.2.1 * v.2.2.1), (v.2.2.1, -v.2.1, v.1 - p.2.1 * v.2.1)) := by
  simp only [stdSFTLinearMap, add_apply, smul_apply,
    stdSFTBaseCLM, stdSFTDriftCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
    Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk]
  ext <;> simp <;> ring

theorem stdSFTLinearMap_comp_self (p : ℝ × (ℝ × ℝ × ℝ)) :
    (stdSFTLinearMap p).comp (stdSFTLinearMap p) = -ContinuousLinearMap.id ℝ _ := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, stdSFTLinearMap_apply, neg_apply,
    ContinuousLinearMap.id_apply]
  ext <;> simp

private lemma contMDiffAt_stdSFTLinearMap (p : ℝ × (ℝ × ℝ × ℝ)) :
    ContMDiffAt (𝓘(ℝ).prod 𝓘(ℝ, ℝ × ℝ × ℝ))
      𝓘(ℝ, (ℝ × (ℝ × ℝ × ℝ)) →L[ℝ] (ℝ × (ℝ × ℝ × ℝ))) ∞ stdSFTLinearMap p := by
  have hx : ContMDiffAt (𝓘(ℝ).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) 𝓘(ℝ) ∞
      (fun q : ℝ × (ℝ × ℝ × ℝ) ↦ q.2.1) p :=
    ((contDiff_fst (E := ℝ) (F := ℝ × ℝ)).contMDiff.comp
      (contMDiff_snd (I := 𝓘(ℝ)) (J := 𝓘(ℝ, ℝ × ℝ × ℝ)))).contMDiffAt
  exact contMDiffAt_const.add (hx.smul contMDiffAt_const)

/-- Smooth SFT-like almost complex structure on the symplectization `ℝ × ℝ³` of
`(ℝ³, dz - x dy)`. -/
def stdSFTAlmostComplex :
    SmoothAlmostComplexStructure (𝓘(ℝ).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) (ℝ × (ℝ × ℝ × ℝ)) where
  toEndomorphism :=
    ⟨fun p ↦ stdSFTLinearMap p, by
      intro p
      rw [contMDiffAt_hom_bundle]
      refine ⟨contMDiffAt_id, ?_⟩
      let endMap : (x : ℝ × (ℝ × ℝ × ℝ)) →
          TangentSpace (𝓘(ℝ).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) x →L[ℝ]
            TangentSpace (𝓘(ℝ).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) x :=
        fun x ↦ stdSFTLinearMap x
      have hcoord :
          (fun x ↦ ContinuousLinearMap.inCoordinates (ℝ × (ℝ × ℝ × ℝ))
            (TangentSpace (𝓘(ℝ).prod 𝓘(ℝ, ℝ × ℝ × ℝ))) (ℝ × (ℝ × ℝ × ℝ))
            (TangentSpace (𝓘(ℝ).prod 𝓘(ℝ, ℝ × ℝ × ℝ))) p x p x (endMap x)) =
          stdSFTLinearMap := by
        ext1 x
        refine ContinuousLinearMap.ext fun v ↦ ?_
        have hsymm : ∀ w : ℝ × (ℝ × ℝ × ℝ), (trivializationAt (ℝ × (ℝ × ℝ × ℝ))
            (TangentSpace (𝓘(ℝ).prod 𝓘(ℝ, ℝ × ℝ × ℝ))) p).symmL ℝ x w = w := by
          intro w
          let w' : TangentSpace (𝓘(ℝ).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) x := w
          apply (Manifold.tangentSpaceProdEquiv x).injective
          change (Manifold.tangentSpaceProdEquiv x)
            ((trivializationAt (ℝ × (ℝ × ℝ × ℝ))
              (TangentSpace (𝓘(ℝ).prod 𝓘(ℝ, ℝ × ℝ × ℝ))) p).symmL ℝ x w') =
            (Manifold.tangentSpaceProdEquiv x) w'
          rw [Manifold.tangentSpaceProdEquiv_symmL_trivializationAt
            (I := 𝓘(ℝ)) (J := 𝓘(ℝ, ℝ × ℝ × ℝ)) (by simp) w',
            Manifold.tangentSpaceProdEquiv_apply]
          simp only [TangentBundle.symmL_model_space]
          exact Prod.ext rfl rfl
        have hfwd : (trivializationAt (ℝ × (ℝ × ℝ × ℝ))
            (TangentSpace (𝓘(ℝ).prod 𝓘(ℝ, ℝ × ℝ × ℝ))) p).continuousLinearMapAt ℝ x
              (stdSFTLinearMap x v) = stdSFTLinearMap x v := by
          calc (trivializationAt (ℝ × (ℝ × ℝ × ℝ))
                (TangentSpace (𝓘(ℝ).prod 𝓘(ℝ, ℝ × ℝ × ℝ))) p).continuousLinearMapAt ℝ x
                  (stdSFTLinearMap x v)
              = (trivializationAt (ℝ × (ℝ × ℝ × ℝ))
                  (TangentSpace (𝓘(ℝ).prod 𝓘(ℝ, ℝ × ℝ × ℝ))) p).continuousLinearMapAt ℝ x
                    ((trivializationAt (ℝ × (ℝ × ℝ × ℝ))
                      (TangentSpace (𝓘(ℝ).prod 𝓘(ℝ, ℝ × ℝ × ℝ))) p).symmL ℝ x
                        (stdSFTLinearMap x v)) := by rw [hsymm]
            _ = stdSFTLinearMap x v :=
                (trivializationAt (ℝ × (ℝ × ℝ × ℝ))
                  (TangentSpace (𝓘(ℝ).prod 𝓘(ℝ, ℝ × ℝ × ℝ))) p).continuousLinearMapAt_symmL
                    (by simp) _
        dsimp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply]
        change (trivializationAt (ℝ × (ℝ × ℝ × ℝ))
          (TangentSpace (𝓘(ℝ).prod 𝓘(ℝ, ℝ × ℝ × ℝ))) p).continuousLinearMapAt ℝ x
          (stdSFTLinearMap x ((trivializationAt (ℝ × (ℝ × ℝ × ℝ))
            (TangentSpace (𝓘(ℝ).prod 𝓘(ℝ, ℝ × ℝ × ℝ))) p).symmL ℝ x v)) =
          stdSFTLinearMap x v
        rw [hsymm v, hfwd]
      rw [hcoord]
      exact contMDiffAt_stdSFTLinearMap p⟩
  square_neg p := stdSFTLinearMap_comp_self p

@[simp]
theorem stdSFTAlmostComplex_apply (p : ℝ × (ℝ × ℝ × ℝ))
    (v : TangentSpace (𝓘(ℝ).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) p) :
    stdSFTAlmostComplex p v = stdSFTLinearMap p v :=
  (rfl)

/-- Constant-in-`t` SFT-like family on the symplectization of `(ℝ³, dz - x dy)`. -/
def stdSFTLikeFamily (_t : ℝ) :
    SmoothAlmostComplexStructure (𝓘(ℝ).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) (ℝ × (ℝ × ℝ × ℝ)) :=
  stdSFTAlmostComplex

private lemma stdSFTLikeFamily_eval_tangent (t : ℝ) (p : ℝ × (ℝ × ℝ × ℝ))
    (v : TangentSpace (𝓘(ℝ).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) p) :
    (Manifold.tangentSpaceProdEquiv p (stdSFTLikeFamily t p v) : ℝ × (ℝ × ℝ × ℝ)) =
      let vp : ℝ × (ℝ × ℝ × ℝ) := Manifold.tangentSpaceProdEquiv p v
      (-(vp.2.2.2 - p.2.1 * vp.2.2.1), (vp.2.2.1, -vp.2.1, vp.1 - p.2.1 * vp.2.1)) := by
  let w : TangentSpace (𝓘(ℝ).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) p := stdSFTLinearMap p v
  change Manifold.tangentSpaceProdEquiv p w = _
  rw [Manifold.tangentSpaceProdEquiv_apply, Manifold.tangentSpaceProdEquiv_apply]
  exact stdSFTLinearMap_apply p v

private lemma stdSymplecticOmega_eval₂ (p : ℝ × (ℝ × ℝ × ℝ))
    (v w : TangentSpace (𝓘(ℝ).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) p) :
    (symplectizationOmega 𝓘(ℝ, ℝ × ℝ × ℝ) standardContactForm).eval₂ p v w =
      let vp : ℝ × (ℝ × ℝ × ℝ) := Manifold.tangentSpaceProdEquiv p v
      let wp : ℝ × (ℝ × ℝ × ℝ) := Manifold.tangentSpaceProdEquiv p w
      Real.exp p.1 *
        (vp.1 * (wp.2.2.2 - p.2.1 * wp.2.2.1) - wp.1 * (vp.2.2.2 - p.2.1 * vp.2.2.1) +
          (wp.2.1 * vp.2.2.1 - vp.2.1 * wp.2.2.1)) := by
  rw [symplectizationOmega_def, SmoothForm.eval₂_mextDerivₗ_symplectization,
    SmoothBundleForm.eval₂_apply, mextDerivₗ_apply,
    mextDeriv_standardContactForm_apply, standardContactForm_apply, standardContactForm_apply,
    Manifold.tangentSpaceProdEquiv_apply, Manifold.tangentSpaceProdEquiv_apply,
    NormedSpace.fromTangentSpace_apply, NormedSpace.fromTangentSpace_apply]

/-- Verification that `stdSFTLikeFamily` is an SFT-like `ω`-compatible `1`-periodic family
on the symplectization of `(ℝ³, standardContactForm)`. -/
theorem isSFTLikeFamily_stdSFTLikeFamily :
    IsSFTLikeFamily 𝓘(ℝ, ℝ × ℝ × ℝ) standardContactForm
      isContactForm_standardContactForm stdSFTLikeFamily where
  periodic _ := rfl
  smooth_time p v :=
    contMDiff_const (c := Bundle.TotalSpace.mk' (ℝ × (ℝ × ℝ × ℝ)) p (stdSFTAlmostComplex p v))
  compatible t p := by
    refine SymplecticForm.Compatible.of_tames
      ((SymplecticForm.invariant_iff _ _).mpr fun v w ↦ ?_) (fun v hv ↦ ?_)
    · rw [SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply,
        SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply,
        SmoothAlmostComplexStructure.almostComplexStructureAt_apply,
        SmoothAlmostComplexStructure.almostComplexStructureAt_apply]
      simp only [stdSymplecticOmega_eval₂, stdSFTLikeFamily_eval_tangent]
      congr 1
      ring
    · let w : ℝ × (ℝ × ℝ × ℝ) := Manifold.tangentSpaceProdEquiv p v
      have hw : w ≠ 0 := fun h ↦ hv (by
        apply (Manifold.tangentSpaceProdEquiv p).injective
        rw [map_zero]
        exact h)
      have hsum_pos :
          0 < w.1 ^ 2 + (w.2.2.2 - p.2.1 * w.2.2.1) ^ 2 + w.2.1 ^ 2 + w.2.2.1 ^ 2 := by
        by_contra hle
        push Not at hle
        have h1 : w.1 = 0 := by
          nlinarith [sq_nonneg w.1, sq_nonneg (w.2.2.2 - p.2.1 * w.2.2.1),
            sq_nonneg w.2.1, sq_nonneg w.2.2.1]
        have h2 : w.2.1 = 0 := by
          nlinarith [sq_nonneg w.1, sq_nonneg (w.2.2.2 - p.2.1 * w.2.2.1),
            sq_nonneg w.2.1, sq_nonneg w.2.2.1]
        have h3 : w.2.2.1 = 0 := by
          nlinarith [sq_nonneg w.1, sq_nonneg (w.2.2.2 - p.2.1 * w.2.2.1),
            sq_nonneg w.2.1, sq_nonneg w.2.2.1]
        have h4 : w.2.2.2 - p.2.1 * w.2.2.1 = 0 := by
          nlinarith [sq_nonneg w.1, sq_nonneg (w.2.2.2 - p.2.1 * w.2.2.1),
            sq_nonneg w.2.1, sq_nonneg w.2.2.1]
        rw [h3, mul_zero, sub_zero] at h4
        exact hw (Prod.ext h1 (Prod.ext h2 (Prod.ext h3 h4)))
      rw [SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply,
        SmoothAlmostComplexStructure.almostComplexStructureAt_apply]
      simp only [stdSymplecticOmega_eval₂, stdSFTLikeFamily_eval_tangent]
      change 0 < Real.exp p.1 *
        (w.1 * ((w.1 - p.2.1 * w.2.1) - p.2.1 * -w.2.1) -
          -(w.2.2.2 - p.2.1 * w.2.2.1) * (w.2.2.2 - p.2.1 * w.2.2.1) +
          (w.2.2.1 * w.2.2.1 - w.2.1 * -w.2.1))
      have hring :
          (w.1 * ((w.1 - p.2.1 * w.2.1) - p.2.1 * -w.2.1) -
            -(w.2.2.2 - p.2.1 * w.2.2.1) * (w.2.2.2 - p.2.1 * w.2.2.1) +
            (w.2.2.1 * w.2.2.1 - w.2.1 * -w.2.1)) =
          w.1 ^ 2 + (w.2.2.2 - p.2.1 * w.2.2.1) ^ 2 + w.2.1 ^ 2 + w.2.2.1 ^ 2 := by
        ring
      rw [hring]
      exact mul_pos (Real.exp_pos p.1) hsum_pos
  rInvariant t c p v := by
    apply (Manifold.tangentSpaceProdEquiv (rShift c p)).injective
    simp only [stdSFTLikeFamily_eval_tangent, tangentSpaceProdEquiv_rShiftTangent,
      NormedSpace.fromTangentSpace_apply, NormedSpace.fromTangentSpace_symm_apply]
    rfl
  map_reeb t p := by
    apply (Manifold.tangentSpaceProdEquiv p).injective
    let lhs : ℝ × (ℝ × ℝ × ℝ) := Manifold.tangentSpaceProdEquiv p
      (stdSFTLikeFamily t p (symplectizationHamField 𝓘(ℝ, ℝ × ℝ × ℝ) standardContactForm p))
    let rhs : ℝ × (ℝ × ℝ × ℝ) := Manifold.tangentSpaceProdEquiv p
      (-liouvilleTangent 𝓘(ℝ, ℝ × ℝ × ℝ) p)
    change lhs = rhs
    have h1 : lhs = (-1, (0, 0, 0)) := by
      dsimp only [lhs]
      rw [stdSFTLikeFamily_eval_tangent, tangentSpaceProdEquiv_symplectizationHamField,
        reebVectorField_standardContactForm, standardReebField_apply]
      dsimp only
      change (-(1 - p.2.1 * 0), (0, -0, (0 : ℝ) - p.2.1 * 0)) = (-1, (0, 0, 0))
      ext <;> norm_num
    have h2 : rhs = (-1, (0, 0, 0)) := by
      dsimp only [rhs]
      rw [map_neg, tangentSpaceProdEquiv_liouvilleTangent, NormedSpace.fromTangentSpace_symm_apply]
      refine Prod.ext (by simp; rfl) (by simp; rfl)
    exact h1.trans h2.symm
  map_liouville t p := by
    apply (Manifold.tangentSpaceProdEquiv p).injective
    let lhs : ℝ × (ℝ × ℝ × ℝ) := Manifold.tangentSpaceProdEquiv p
      (stdSFTLikeFamily t p (liouvilleTangent 𝓘(ℝ, ℝ × ℝ × ℝ) p))
    let rhs : ℝ × (ℝ × ℝ × ℝ) := Manifold.tangentSpaceProdEquiv p
      (symplectizationHamField 𝓘(ℝ, ℝ × ℝ × ℝ) standardContactForm p)
    change lhs = rhs
    have h1 : lhs = (0, (0, 0, 1)) := by
      dsimp only [lhs]
      rw [stdSFTLikeFamily_eval_tangent, tangentSpaceProdEquiv_liouvilleTangent,
        NormedSpace.fromTangentSpace_symm_apply]
      have h0 : (0 : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p.2) = ((0, 0, 0) : ℝ × ℝ × ℝ) := rfl
      rw [h0]
      dsimp only
      ext <;> simp
    have h2 : rhs = (0, (0, 0, 1)) := by
      dsimp only [rhs]
      rw [tangentSpaceProdEquiv_symplectizationHamField, reebVectorField_standardContactForm,
        standardReebField_apply]
      rfl
    exact h1.trans h2.symm
  preserves_ker t p v hv1 hv2 := by
    rw [SmoothForm.mem_kerDistribution, standardContactForm_apply, sub_eq_zero] at hv2 ⊢
    let vp : ℝ × (ℝ × ℝ × ℝ) := Manifold.tangentSpaceProdEquiv p v
    let jvp : ℝ × (ℝ × ℝ × ℝ) := Manifold.tangentSpaceProdEquiv p (stdSFTLikeFamily t p v)
    have h1 : vp.1 = 0 := hv1
    have h2 : vp.2.2.2 = p.2.1 * vp.2.2.1 := hv2
    have hev : jvp = (-(vp.2.2.2 - p.2.1 * vp.2.2.1), (vp.2.2.1, -vp.2.1, vp.1 - p.2.1 * vp.2.1)) :=
      stdSFTLikeFamily_eval_tangent t p v
    change jvp.1 = 0 ∧ jvp.2.2.2 = p.2.1 * jvp.2.2.1
    rw [hev]
    refine ⟨by dsimp only; linarith, ?_⟩
    dsimp only
    rw [h1]
    ring

end StandardWitness

attribute [nolint defsWithUnderscore]
  symplectizationHam
  rShift
  liouvilleTangent
  rShiftTangent
  symplectizationOmega
  symplectizationHamField
  stdSFTLinearMap
  stdSFTAlmostComplex
  stdSFTLikeFamily

end Papers.arxiv_2202_00281
