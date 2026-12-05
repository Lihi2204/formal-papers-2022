module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Dale, Alicia Herrero, Juan Antonio
   Morales-Lladosa, "Essential Fierz identities for a fermionic field", arXiv:2206.00639 (v1),
   https://arxiv.org/abs/2206.00639, DOI: https://doi.org/10.1088/1402-4896/ace1b3. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.BilinearForm.LorentzianSpectrum
public import PaperLib.LinearAlgebra.ExteriorAlgebra.HodgeStar.Discriminant
public import PaperLib.LinearAlgebra.ExteriorAlgebra.PluckerQuadric.Basic
public import Mathlib.LinearAlgebra.CrossProduct

import PaperLib.LinearAlgebra.ExteriorAlgebra.HodgeStar.Algebra
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.ExteriorPower.WedgePairing
import TauCeti.LinearAlgebra.Matrix.Determinant.FinFour

/-!
# 4D Minkowski Space, Exterior Algebra, Hodge Star, and 3+1 Primitives

This module establishes the 4-dimensional Minkowski spacetime algebra, exterior-power Hodge dual,
interior product, quadratic 2-form invariants, and observer 3+1 primitives used throughout the
formalization of Dale–Herrero–Morales-Lladosa (`arXiv:2206.00639v1`), built on
`LinearMap.BilinForm.lorentzForm`, `exteriorPower.hodgeStar`, and `TauCeti.koszulDifferential`.

## Main declarations

- `MinkowskiVec`, `minkowskiBilin`, `fin4EquivMinkowski`, `minkowskiBasis`, `minkowskiVol`.
- `hodgeStarTwo`, `hodgeStarThree`, `hodgeStarTwo_hodgeStarTwo`.
- `wedgeOne`, `interiorProd`, `twoFormOp`, `trSq`, `trMulHodgeStar`, `invariantA`, `invariantB`.
- `IsTimelikeUnit`, `observerTime`, `observerSpace`, `observerCross`, `electricPart`,
  `magneticPart`.
- `twoForm_eq_wedge_sub_hodgeStar_wedge`, `hodgeStar_twoForm_eq_wedge_add`.

## Source correspondence

- `main.tex` (`\label{sec:2}`, items (i), (iii)–(v)):
  - `\label{trSS}`, `\label{S-dual1}`.

## Formalization Notes

None in this module (see `README.md#formalization-notes` for downstream items).
-/

public section

namespace Papers.arxiv_2206_00639

open scoped Matrix
open LinearMap (BilinForm)
open exteriorPower

/-- Canonical 4-dimensional Minkowski vector space `ℝ × (Fin 3 → ℝ)` with signature
`(-, +, +, +)`. -/
abbrev MinkowskiVec : Type := ℝ × (Fin 3 → ℝ)

/-- Canonical Minkowski bilinear form of signature `(-, +, +, +)` on `MinkowskiVec`, defined as
`-LinearMap.BilinForm.lorentzForm ℝ 3`. -/
def minkowskiBilin : BilinForm ℝ MinkowskiVec :=
  -(LinearMap.BilinForm.lorentzForm ℝ 3)

theorem minkowskiBilin_def :
    minkowskiBilin = -(LinearMap.BilinForm.lorentzForm ℝ 3) := by rfl

@[simp]
theorem minkowskiBilin_apply (u v : MinkowskiVec) :
    minkowskiBilin u v = -(u.1 * v.1) + ∑ i : Fin 3, u.2 i * v.2 i := by
  rw [minkowskiBilin_def, LinearMap.neg_apply, LinearMap.neg_apply]
  simp only [LinearMap.BilinForm.lorentzForm_apply]
  ring

theorem minkowskiBilin_comm (u v : MinkowskiVec) :
    minkowskiBilin u v = minkowskiBilin v u := by
  simp [mul_comm]

theorem isSymm_minkowskiBilin : LinearMap.IsSymm minkowskiBilin :=
  ⟨minkowskiBilin_comm⟩

theorem bijective_minkowskiBilin : Function.Bijective minkowskiBilin := by
  have hnd := LinearMap.BilinForm.nondegenerate_lorentzForm ℝ 3
  refine ⟨fun u v h ↦ ?_, fun φ ↦ ?_⟩
  · apply sub_eq_zero.mp
    apply hnd.1 (u - v) fun w ↦ ?_
    have hw := LinearMap.congr_fun h w
    rw [map_sub, LinearMap.sub_apply, sub_eq_zero]
    simp only [minkowskiBilin_def, LinearMap.neg_apply, neg_inj] at hw
    exact hw
  · refine ⟨(-φ (1, 0), fun i ↦ φ (0, Pi.single i 1)), LinearMap.ext fun x ↦ ?_⟩
    have hx : x = x.1 • ((1 : ℝ), 0) + ∑ i : Fin 3, x.2 i • ((0 : ℝ), Pi.single i 1) := by
      ext
      · simp [Prod.fst_sum]
      · rename_i j
        fin_cases j <;> simp [Fin.sum_univ_three]
    rw [minkowskiBilin_apply]
    conv_rhs => rw [hx, map_add, map_smul, map_sum]
    simp only [map_smul, smul_eq_mul, neg_mul, neg_neg]
    simp only [mul_comm _ (x.2 _)]
    ring

/-- Linear equivalence identifying `Fin 4 → ℝ` with `MinkowskiVec`. -/
def fin4EquivMinkowski : (Fin 4 → ℝ) ≃ₗ[ℝ] MinkowskiVec where
  toFun v := (v 0, fun i : Fin 3 ↦ v i.succ)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun u := Fin.cons u.1 u.2
  left_inv v := by
    ext i
    cases i using Fin.cases <;> rfl
  right_inv _ := rfl

theorem fin4EquivMinkowski_def :
    fin4EquivMinkowski =
      { toFun := fun v ↦ (v 0, fun i : Fin 3 ↦ v i.succ)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        invFun := fun u ↦ Fin.cons u.1 u.2
        left_inv := fun v ↦ by ext i; cases i using Fin.cases <;> rfl
        right_inv := fun _ ↦ rfl } := by rfl

@[simp]
theorem fin4EquivMinkowski_apply (v : Fin 4 → ℝ) :
    fin4EquivMinkowski v = (v 0, fun i : Fin 3 ↦ v i.succ) := by rfl

@[simp]
theorem fin4EquivMinkowski_symm_apply (u : MinkowskiVec) :
    fin4EquivMinkowski.symm u = Fin.cons u.1 u.2 := by rfl

/-- Standard orthonormal basis `{e_0, e_1, e_2, e_3}` of `MinkowskiVec`. -/
noncomputable def minkowskiBasis : Module.Basis (Fin 4) ℝ MinkowskiVec :=
  (Pi.basisFun ℝ (Fin 4)).map fin4EquivMinkowski

theorem minkowskiBasis_def :
    minkowskiBasis = (Pi.basisFun ℝ (Fin 4)).map fin4EquivMinkowski := by rfl

theorem minkowskiBasis_zero : minkowskiBasis 0 = ((1 : ℝ), 0) := by
  ext i <;> simp [minkowskiBasis_def, Pi.basisFun_apply]

theorem minkowskiBasis_succ (k : Fin 3) :
    minkowskiBasis k.succ = ((0 : ℝ), Pi.single k 1) := by
  ext
  · simp [minkowskiBasis_def, Pi.basisFun_apply]
  · rename_i j
    simp [minkowskiBasis_def, Pi.basisFun_apply, Pi.single_apply]

theorem minkowskiBasis_one : minkowskiBasis 1 = ((0 : ℝ), Pi.single 0 1) :=
  minkowskiBasis_succ 0

theorem minkowskiBasis_two : minkowskiBasis 2 = ((0 : ℝ), Pi.single 1 1) :=
  minkowskiBasis_succ 1

theorem minkowskiBasis_three : minkowskiBasis 3 = ((0 : ℝ), Pi.single 2 1) :=
  minkowskiBasis_succ 2

theorem minkowskiBasis_coord_zero (u : MinkowskiVec) :
    minkowskiBasis.coord 0 u = u.1 := by
  simp [minkowskiBasis_def, Pi.basisFun_repr]

theorem minkowskiBasis_coord_succ (k : Fin 3) (u : MinkowskiVec) :
    minkowskiBasis.coord k.succ u = u.2 k := by
  simp [minkowskiBasis_def, Pi.basisFun_repr]

@[simp]
theorem minkowskiBasis_repr_zero (u : MinkowskiVec) :
    minkowskiBasis.repr u 0 = u.1 :=
  minkowskiBasis_coord_zero u

@[simp]
theorem minkowskiBasis_repr_succ (k : Fin 3) (u : MinkowskiVec) :
    minkowskiBasis.repr u k.succ = u.2 k :=
  minkowskiBasis_coord_succ k u

theorem minkowskiBilin_basis (i j : Fin 4) :
    minkowskiBilin (minkowskiBasis i) (minkowskiBasis j) =
      if i = j then (if i = 0 then -1 else 1) else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [minkowskiBasis_zero, minkowskiBasis_one, minkowskiBasis_two, minkowskiBasis_three,
      Fin.sum_univ_three]

/-- `Module.finrank ℝ MinkowskiVec = 4`. -/
theorem finrank_minkowskiVec : Module.finrank ℝ MinkowskiVec = 4 := by
  rw [Module.finrank_prod, Module.finrank_self, Module.finrank_fin_fun]

private noncomputable def negLinearEquiv : ℝ ≃ₗ[ℝ] ℝ where
  toFun := Neg.neg
  map_add' := neg_add
  map_smul' r x := by simp [smul_eq_mul]
  invFun := Neg.neg
  left_inv := neg_neg
  right_inv := neg_neg

private noncomputable def minkowskiVol4 : ⋀[ℝ]^4 MinkowskiVec ≃ₗ[ℝ] ℝ :=
  minkowskiBasis.exteriorPowerTopEquiv.trans negLinearEquiv

private lemma minkowskiVol4_apply_ιMulti (v : Fin 4 → MinkowskiVec) :
    minkowskiVol4 (exteriorPower.ιMulti ℝ 4 v) = -minkowskiBasis.det v := by
  simp [minkowskiVol4, negLinearEquiv]

/-- Standard spacetime volume isomorphism `⋀[ℝ]^(finrank ℝ MinkowskiVec) MinkowskiVec ≃ₗ[ℝ] ℝ`
satisfying `minkowskiVol (e_0 ∧ e_1 ∧ e_2 ∧ e_3) = -1` (corresponding to `η_{0123} = -1`). -/
noncomputable def minkowskiVol :
    ⋀[ℝ]^(Module.finrank ℝ MinkowskiVec) MinkowskiVec ≃ₗ[ℝ] ℝ :=
  (LinearEquiv.ofEq (⋀[ℝ]^(Module.finrank ℝ MinkowskiVec) MinkowskiVec)
    (⋀[ℝ]^4 MinkowskiVec) (congrArg (⋀[ℝ]^· MinkowskiVec) finrank_minkowskiVec)).trans
    minkowskiVol4

theorem minkowskiVol_apply (ω : ⋀[ℝ]^(Module.finrank ℝ MinkowskiVec) MinkowskiVec) :
    minkowskiVol ω =
      -minkowskiBasis.exteriorPowerTopEquiv
        (LinearEquiv.ofEq (⋀[ℝ]^(Module.finrank ℝ MinkowskiVec) MinkowskiVec)
          (⋀[ℝ]^4 MinkowskiVec) (congrArg (⋀[ℝ]^· MinkowskiVec) finrank_minkowskiVec) ω) := by
  rfl

theorem minkowskiVol_ofEq_ιMulti (v : Fin 4 → MinkowskiVec) :
    minkowskiVol
        (LinearEquiv.ofEq (⋀[ℝ]^4 MinkowskiVec)
          (⋀[ℝ]^(Module.finrank ℝ MinkowskiVec) MinkowskiVec)
          (congrArg (⋀[ℝ]^· MinkowskiVec) finrank_minkowskiVec.symm)
          (exteriorPower.ιMulti ℝ 4 v)) =
      -minkowskiBasis.det v := by
  rw [minkowskiVol_apply]
  have hid :
      (LinearEquiv.ofEq (⋀[ℝ]^(Module.finrank ℝ MinkowskiVec) MinkowskiVec) (⋀[ℝ]^4 MinkowskiVec)
        (congrArg (⋀[ℝ]^· MinkowskiVec) finrank_minkowskiVec))
        ((LinearEquiv.ofEq (⋀[ℝ]^4 MinkowskiVec) (⋀[ℝ]^(Module.finrank ℝ MinkowskiVec) MinkowskiVec)
          (congrArg (⋀[ℝ]^· MinkowskiVec) finrank_minkowskiVec.symm))
          (exteriorPower.ιMulti ℝ 4 v)) = exteriorPower.ιMulti ℝ 4 v :=
    (LinearEquiv.ofEq (⋀[ℝ]^(Module.finrank ℝ MinkowskiVec) MinkowskiVec) (⋀[ℝ]^4 MinkowskiVec)
      (congrArg (⋀[ℝ]^· MinkowskiVec) finrank_minkowskiVec)).apply_symm_apply
      (exteriorPower.ιMulti ℝ 4 v)
  rw [hid, Module.Basis.exteriorPowerTopEquiv_apply_ιMulti]

@[simp]
theorem minkowskiVol_symm_one :
    (minkowskiVol.symm 1 : ExteriorAlgebra ℝ MinkowskiVec) =
      -(ExteriorAlgebra.ιMulti ℝ 4 minkowskiBasis) := by
  have hs : minkowskiVol.symm 1 =
      LinearEquiv.ofEq (⋀[ℝ]^4 MinkowskiVec) (⋀[ℝ]^(Module.finrank ℝ MinkowskiVec) MinkowskiVec)
        (congrArg (⋀[ℝ]^· MinkowskiVec) finrank_minkowskiVec.symm)
        ((-1 : ℝ) • exteriorPower.ιMulti ℝ 4 minkowskiBasis) := by
    rw [minkowskiVol, LinearEquiv.trans_symm, LinearEquiv.trans_apply]
    have h1 : minkowskiVol4.symm 1 = (-1 : ℝ) • exteriorPower.ιMulti ℝ 4 minkowskiBasis := by
      simp [minkowskiVol4, negLinearEquiv]
    rw [h1, LinearEquiv.ofEq_symm]
  rw [hs, map_smul, exteriorPower.ofEq_ιMulti finrank_minkowskiVec.symm, neg_one_smul,
    Submodule.coe_neg, exteriorPower.ιMulti_apply_coe, TauCeti.ExteriorAlgebra.ιMulti_comp_cast]

@[simp]
theorem volumeDiscriminant_minkowski :
    volumeDiscriminant minkowskiBilin minkowskiVol = -1 := by
  rw [← exteriorAlgebra_vol_symm_one, minkowskiVol_symm_one]
  simp only [map_neg, LinearMap.neg_apply, neg_neg,
    minkowskiBilin.exteriorAlgebra_ιMulti_ιMulti]
  have hmat : Matrix.of (fun i j : Fin 4 ↦ minkowskiBilin (minkowskiBasis i) (minkowskiBasis j)) =
      Matrix.diagonal ![-1, 1, 1, 1] := by
    ext i j
    simp only [Matrix.of_apply, minkowskiBilin_basis, Matrix.diagonal_apply]
    fin_cases i <;> fin_cases j <;> simp
  rw [hmat, Matrix.det_diagonal, Fin.prod_univ_four]
  norm_num

/-- Two-form Hodge star operator `*: ⋀[ℝ]^2 MinkowskiVec ≃ₗ[ℝ] ⋀[ℝ]^2 MinkowskiVec`. -/
noncomputable def hodgeStarTwo :
    ⋀[ℝ]^2 MinkowskiVec ≃ₗ[ℝ] ⋀[ℝ]^2 MinkowskiVec :=
  exteriorPower.hodgeStar minkowskiBilin bijective_minkowskiBilin minkowskiVol
    (by rw [finrank_minkowskiVec])

theorem hodgeStarTwo_def :
    hodgeStarTwo =
      exteriorPower.hodgeStar minkowskiBilin bijective_minkowskiBilin minkowskiVol
        (by rw [finrank_minkowskiVec]) := by rfl

/-- Three-form-to-one-form Hodge star operator `⋀[ℝ]^3 MinkowskiVec ≃ₗ[ℝ] ⋀[ℝ]^1 MinkowskiVec`
following Mathlib's pairing convention `g(*ω, w) = vol(ω ∧ w)`. -/
noncomputable def hodgeStarThree :
    ⋀[ℝ]^3 MinkowskiVec ≃ₗ[ℝ] ⋀[ℝ]^1 MinkowskiVec :=
  exteriorPower.hodgeStar minkowskiBilin bijective_minkowskiBilin minkowskiVol
    (by rw [finrank_minkowskiVec])

theorem hodgeStarThree_def :
    hodgeStarThree =
      exteriorPower.hodgeStar minkowskiBilin bijective_minkowskiBilin minkowskiVol
        (by rw [finrank_minkowskiVec]) := by rfl

/-- Double Hodge star on spacetime 2-forms satisfies `*(*S) = -S`. -/
@[simp]
theorem hodgeStarTwo_hodgeStarTwo (S : ⋀[ℝ]^2 MinkowskiVec) :
    hodgeStarTwo (hodgeStarTwo S) = -S := by
  have h := volumeDiscriminant_smul_hodgeStar_hodgeStar bijective_minkowskiBilin
    isSymm_minkowskiBilin minkowskiVol (k := 2) (l := 2)
    (by rw [finrank_minkowskiVec]) (by rw [finrank_minkowskiVec]) S
  have hs : exteriorPower.hodgeStar minkowskiBilin bijective_minkowskiBilin minkowskiVol
      (by rw [finrank_minkowskiVec]) = hodgeStarTwo := by rw [hodgeStarTwo_def]
  have hneg : (-1 : ℝ) • hodgeStarTwo (hodgeStarTwo S) = -hodgeStarTwo (hodgeStarTwo S) := by
    module
  rw [hs, volumeDiscriminant_minkowski, hneg] at h
  have hpow : (-1 : ℝ) ^ (2 * 2) = 1 := by norm_num
  rw [hpow, one_smul] at h
  exact neg_eq_iff_eq_neg.mp h

/-- Wedge product `u ∧ v` in `⋀[ℝ]^2 MinkowskiVec`. -/
noncomputable def wedgeOne :
    MinkowskiVec →ₗ[ℝ] MinkowskiVec →ₗ[ℝ] ⋀[ℝ]^2 MinkowskiVec :=
  LinearMap.mk₂ ℝ (fun u v ↦ exteriorPower.ιMulti ℝ 2 ![u, v])
    (fun u₁ u₂ v ↦ by
      have h := (exteriorPower.ιMulti ℝ 2 :
        AlternatingMap ℝ MinkowskiVec (⋀[ℝ]^2 MinkowskiVec) (Fin 2)).map_update_add
        ![u₁, v] 0 u₁ u₂
      have h0 : Function.update ![u₁, v] 0 (u₁ + u₂) = ![u₁ + u₂, v] := by
        funext i; fin_cases i <;> rfl
      have h1 : Function.update ![u₁, v] 0 u₁ = ![u₁, v] := by
        funext i; fin_cases i <;> rfl
      have h2 : Function.update ![u₁, v] 0 u₂ = ![u₂, v] := by
        funext i; fin_cases i <;> rfl
      rw [h0, h1, h2] at h; exact h)
    (fun c u v ↦ by
      have h := (exteriorPower.ιMulti ℝ 2 :
        AlternatingMap ℝ MinkowskiVec (⋀[ℝ]^2 MinkowskiVec) (Fin 2)).map_update_smul
        ![u, v] 0 c u
      have h0 : Function.update ![u, v] 0 (c • u) = ![c • u, v] := by
        funext i; fin_cases i <;> rfl
      have h1 : Function.update ![u, v] 0 u = ![u, v] := by
        funext i; fin_cases i <;> rfl
      rw [h0, h1] at h; exact h)
    (fun u v₁ v₂ ↦ by
      have h := (exteriorPower.ιMulti ℝ 2 :
        AlternatingMap ℝ MinkowskiVec (⋀[ℝ]^2 MinkowskiVec) (Fin 2)).map_update_add
        ![u, v₁] 1 v₁ v₂
      have h0 : Function.update ![u, v₁] 1 (v₁ + v₂) = ![u, v₁ + v₂] := by
        funext i; fin_cases i <;> rfl
      have h1 : Function.update ![u, v₁] 1 v₁ = ![u, v₁] := by
        funext i; fin_cases i <;> rfl
      have h2 : Function.update ![u, v₁] 1 v₂ = ![u, v₂] := by
        funext i; fin_cases i <;> rfl
      rw [h0, h1, h2] at h; exact h)
    (fun c u v ↦ by
      have h := (exteriorPower.ιMulti ℝ 2 :
        AlternatingMap ℝ MinkowskiVec (⋀[ℝ]^2 MinkowskiVec) (Fin 2)).map_update_smul
        ![u, v] 1 c v
      have h0 : Function.update ![u, v] 1 (c • v) = ![u, c • v] := by
        funext i; fin_cases i <;> rfl
      have h1 : Function.update ![u, v] 1 v = ![u, v] := by
        funext i; fin_cases i <;> rfl
      rw [h0, h1] at h; exact h)

theorem wedgeOne_def (u v : MinkowskiVec) :
    wedgeOne u v = exteriorPower.ιMulti ℝ 2 ![u, v] := by rfl

theorem wedgeOne_apply (u v : MinkowskiVec) :
    wedgeOne u v = exteriorPower.ιMulti ℝ 2 ![u, v] := by rfl

theorem wedgeOne_self (u : MinkowskiVec) : wedgeOne u u = 0 := by
  rw [wedgeOne_apply]
  exact AlternatingMap.map_eq_zero_of_eq _ _ (i := 0) (j := 1) rfl (by decide)

theorem wedgeOne_swap (u v : MinkowskiVec) : wedgeOne v u = -wedgeOne u v := by
  rw [wedgeOne_apply, wedgeOne_apply]
  have h := (exteriorPower.ιMulti ℝ 2 :
    AlternatingMap ℝ MinkowskiVec (⋀[ℝ]^2 MinkowskiVec) (Fin 2)).map_swap ![u, v]
    (i := 0) (j := 1) (by decide)
  have hs : ![v, u] = ![u, v] ∘ Equiv.swap 0 1 := by
    funext k; fin_cases k <;> rfl
  rw [hs]; exact h

theorem wedgeOne_eq_wedgeLeft (u v : MinkowskiVec) :
    wedgeOne u v =
      TauCeti.ExteriorAlgebra.wedgeLeft u 1 ((exteriorPower.oneEquiv ℝ _).symm v) := by
  have hv : (fun _ : Fin 1 ↦ v) = ![v] := by
    funext i; fin_cases i; rfl
  rw [exteriorPower.oneEquiv_symm_apply, hv, TauCeti.ExteriorAlgebra.wedgeLeft_ιMulti,
    wedgeOne_apply]
  congr 1

private lemma minkowskiBilin_exteriorPower_one (x y : ⋀[ℝ]^1 MinkowskiVec) :
    minkowskiBilin.exteriorPower 1 x y =
      minkowskiBilin (exteriorPower.oneEquiv ℝ MinkowskiVec x)
        (exteriorPower.oneEquiv ℝ MinkowskiVec y) := by
  have hx : x = exteriorPower.ιMulti ℝ 1 (fun _ ↦ exteriorPower.oneEquiv ℝ MinkowskiVec x) := by
    rw [← exteriorPower.oneEquiv_symm_apply, LinearEquiv.symm_apply_apply]
  have hy : y = exteriorPower.ιMulti ℝ 1 (fun _ ↦ exteriorPower.oneEquiv ℝ MinkowskiVec y) := by
    rw [← exteriorPower.oneEquiv_symm_apply, LinearEquiv.symm_apply_apply]
  nth_rw 1 [hx, hy]
  rw [LinearMap.BilinForm.exteriorPower_ιMulti_ιMulti]
  simp [Matrix.det_unique]

/-- Interior product `i(u) S` of a vector `u` with a 2-form `S`, returning the metrically
equivalent vector `[i(u) S]^ν = u^μ S_μ{}^ν`. -/
noncomputable def interiorProd :
    MinkowskiVec →ₗ[ℝ] ⋀[ℝ]^2 MinkowskiVec →ₗ[ℝ] MinkowskiVec where
  toFun u := (exteriorPower.oneEquiv ℝ MinkowskiVec).toLinearMap.comp
    (TauCeti.koszulDifferential (minkowskiBilin u) 1)
  map_add' u₁ u₂ := by
    refine LinearMap.ext fun S ↦ ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.add_apply]
    rw [← map_add]
    apply congrArg (exteriorPower.oneEquiv ℝ MinkowskiVec)
    have hlin : TauCeti.koszulDifferential (minkowskiBilin (u₁ + u₂)) 1 =
        TauCeti.koszulDifferential (minkowskiBilin u₁) 1 +
          TauCeti.koszulDifferential (minkowskiBilin u₂) 1 := by
      refine exteriorPower.linearMap_ext ?_
      refine AlternatingMap.ext fun v ↦ ?_
      simp only [LinearMap.compAlternatingMap_apply, LinearMap.add_apply,
        TauCeti.koszulDifferential_ιMulti, map_add]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_add, add_smul]
    exact LinearMap.congr_fun hlin S
  map_smul' c u := by
    refine LinearMap.ext fun S ↦ ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.smul_apply,
      RingHom.id_apply]
    rw [← map_smul]
    apply congrArg (exteriorPower.oneEquiv ℝ MinkowskiVec)
    have hlin : TauCeti.koszulDifferential (minkowskiBilin (c • u)) 1 =
        c • TauCeti.koszulDifferential (minkowskiBilin u) 1 := by
      refine exteriorPower.linearMap_ext ?_
      refine AlternatingMap.ext fun v ↦ ?_
      simp only [LinearMap.compAlternatingMap_apply, LinearMap.smul_apply,
        TauCeti.koszulDifferential_ιMulti]
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_smul]
      congr 1
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
      ring
    exact LinearMap.congr_fun hlin S

theorem interiorProd_def (u : MinkowskiVec) (S : ⋀[ℝ]^2 MinkowskiVec) :
    interiorProd u S =
      exteriorPower.oneEquiv ℝ MinkowskiVec
        (TauCeti.koszulDifferential (minkowskiBilin u) 1 S) := by rfl

@[simp]
theorem interiorProd_wedgeOne (u x y : MinkowskiVec) :
    interiorProd u (wedgeOne x y) =
      minkowskiBilin u x • y - minkowskiBilin u y • x := by
  rw [interiorProd_def, wedgeOne_apply]
  exact TauCeti.oneEquiv_koszulDifferential_one (minkowskiBilin u) ![x, y]

theorem minkowskiBilin_interiorProd (u v : MinkowskiVec) (S : ⋀[ℝ]^2 MinkowskiVec) :
    minkowskiBilin v (interiorProd u S) =
      minkowskiBilin.exteriorPower 2 (wedgeOne u v) S := by
  rw [wedgeOne_eq_wedgeLeft, minkowskiBilin.exteriorPower_wedgeLeft_left,
    interiorProd_def, minkowskiBilin_exteriorPower_one, LinearEquiv.apply_symm_apply,
    minkowskiBilin_comm]

theorem minkowskiBilin_interiorProd_self (u : MinkowskiVec) (S : ⋀[ℝ]^2 MinkowskiVec) :
    minkowskiBilin u (interiorProd u S) = 0 := by
  rw [minkowskiBilin_interiorProd, wedgeOne_self, map_zero, LinearMap.zero_apply]

theorem minkowskiBilin_interiorProd_skew (u v : MinkowskiVec) (S : ⋀[ℝ]^2 MinkowskiVec) :
    minkowskiBilin v (interiorProd u S) = -minkowskiBilin u (interiorProd v S) := by
  rw [minkowskiBilin_interiorProd, minkowskiBilin_interiorProd, wedgeOne_swap, map_neg,
    LinearMap.neg_apply]

/-- Mixed `(1,1)` linear operator on `MinkowskiVec` induced by a 2-form `S`, acting by
`x ↦ i(x) S` (`(twoFormOp S x)^ν = x^μ S_μ{}^ν`). -/
noncomputable def twoFormOp (S : ⋀[ℝ]^2 MinkowskiVec) : MinkowskiVec →ₗ[ℝ] MinkowskiVec where
  toFun x := interiorProd x S
  map_add' x y := by rw [map_add, LinearMap.add_apply]
  map_smul' c x := by rw [map_smul, LinearMap.smul_apply, RingHom.id_apply]

theorem twoFormOp_def (S : ⋀[ℝ]^2 MinkowskiVec) (x : MinkowskiVec) :
    twoFormOp S x = interiorProd x S := by rfl

@[simp]
theorem twoFormOp_apply (S : ⋀[ℝ]^2 MinkowskiVec) (x : MinkowskiVec) :
    twoFormOp S x = interiorProd x S := by rfl

theorem minkowskiBilin_twoFormOp_skew (S : ⋀[ℝ]^2 MinkowskiVec) (x y : MinkowskiVec) :
    minkowskiBilin y (twoFormOp S x) = -minkowskiBilin x (twoFormOp S y) :=
  minkowskiBilin_interiorProd_skew x y S

/-- Quadratic trace invariant `tr(S^2) = -S_{μν} S^{μν} = -2 B^{∧2}(S, S)`. -/
noncomputable def trSq (S : ⋀[ℝ]^2 MinkowskiVec) : ℝ :=
  -2 * minkowskiBilin.exteriorPower 2 S S

theorem trSq_def (S : ⋀[ℝ]^2 MinkowskiVec) :
    trSq S = -2 * minkowskiBilin.exteriorPower 2 S S := by rfl

/-- Pseudo-scalar trace invariant `tr(S × *S) = -S_{μν} (*S)^{μν} = -2 B^{∧2}(S, *S)`. -/
noncomputable def trMulHodgeStar (S : ⋀[ℝ]^2 MinkowskiVec) : ℝ :=
  -2 * minkowskiBilin.exteriorPower 2 S (hodgeStarTwo S)

theorem trMulHodgeStar_def (S : ⋀[ℝ]^2 MinkowskiVec) :
    trMulHodgeStar S = -2 * minkowskiBilin.exteriorPower 2 S (hodgeStarTwo S) := by rfl

/-- First quadratic algebraic scalar `A = (1/2) tr(S^2)`. -/
noncomputable def invariantA (S : ⋀[ℝ]^2 MinkowskiVec) : ℝ :=
  (1 / 2 : ℝ) * trSq S

theorem invariantA_def (S : ⋀[ℝ]^2 MinkowskiVec) :
    invariantA S = (1 / 2 : ℝ) * trSq S := by rfl

theorem invariantA_eq (S : ⋀[ℝ]^2 MinkowskiVec) :
    invariantA S = -minkowskiBilin.exteriorPower 2 S S := by
  rw [invariantA_def, trSq_def]; ring

/-- Second quadratic algebraic scalar `B = (1/2) tr(S × *S)`. -/
noncomputable def invariantB (S : ⋀[ℝ]^2 MinkowskiVec) : ℝ :=
  (1 / 2 : ℝ) * trMulHodgeStar S

theorem invariantB_def (S : ⋀[ℝ]^2 MinkowskiVec) :
    invariantB S = (1 / 2 : ℝ) * trMulHodgeStar S := by rfl

theorem invariantB_eq (S : ⋀[ℝ]^2 MinkowskiVec) :
    invariantB S = -minkowskiBilin.exteriorPower 2 S (hodgeStarTwo S) := by
  rw [invariantB_def, trMulHodgeStar_def]; ring

@[simp]
theorem minkowskiBilin_exteriorPower_hodgeStarTwo (S T : ⋀[ℝ]^2 MinkowskiVec) :
    minkowskiBilin.exteriorPower 2 (hodgeStarTwo S) (hodgeStarTwo T) =
      -minkowskiBilin.exteriorPower 2 S T := by
  have h := volumeDiscriminant_mul_exteriorPower_hodgeStar bijective_minkowskiBilin
    isSymm_minkowskiBilin minkowskiVol (k := 2) (l := 2)
    (by rw [finrank_minkowskiVec]) S T
  have hs : exteriorPower.hodgeStar minkowskiBilin bijective_minkowskiBilin minkowskiVol
      (by rw [finrank_minkowskiVec]) = hodgeStarTwo := by rw [hodgeStarTwo_def]
  rw [hs, volumeDiscriminant_minkowski, neg_one_mul] at h
  exact neg_eq_iff_eq_neg.mp h

@[simp]
theorem invariantA_hodgeStarTwo (S : ⋀[ℝ]^2 MinkowskiVec) :
    invariantA (hodgeStarTwo S) = -invariantA S := by
  rw [invariantA_eq, invariantA_eq, minkowskiBilin_exteriorPower_hodgeStarTwo, neg_neg]

@[simp]
theorem invariantB_hodgeStarTwo (S : ⋀[ℝ]^2 MinkowskiVec) :
    invariantB (hodgeStarTwo S) = -invariantB S := by
  have hsym := (isSymm_minkowskiBilin.exteriorPower 2).eq (hodgeStarTwo S) S
  simp only [RingHom.id_apply] at hsym
  simp only [invariantB_eq, hodgeStarTwo_hodgeStarTwo, map_neg, neg_neg]
  exact hsym

/-- Predicate for a unit timelike observer vector `u` (`g(u, u) = -1`). -/
def IsTimelikeUnit (u : MinkowskiVec) : Prop :=
  minkowskiBilin u u = -1

theorem isTimelikeUnit_def (u : MinkowskiVec) :
    IsTimelikeUnit u ↔ minkowskiBilin u u = -1 := by rfl

theorem isTimelikeUnit_basis_zero : IsTimelikeUnit (minkowskiBasis 0) := by
  simp [IsTimelikeUnit, minkowskiBasis_zero]

theorem isTimelikeUnit_neg {u : MinkowskiVec} (hu : IsTimelikeUnit u) :
    IsTimelikeUnit (-u) := by
  rw [isTimelikeUnit_def, minkowskiBilin_apply] at hu ⊢
  simpa using hu

theorem IsTimelikeUnit.time_sq_eq {u : MinkowskiVec} (hu : IsTimelikeUnit u) :
    u.1 ^ 2 = 1 + ∑ i : Fin 3, u.2 i ^ 2 := by
  rw [isTimelikeUnit_def, minkowskiBilin_apply] at hu
  have h1 : u.1 * u.1 = u.1 ^ 2 := (sq u.1).symm
  have h2 : ∑ i : Fin 3, u.2 i * u.2 i = ∑ i : Fin 3, u.2 i ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ (sq (u.2 i)).symm
  linarith

theorem IsTimelikeUnit.time_ne_zero {u : MinkowskiVec} (hu : IsTimelikeUnit u) :
    u.1 ≠ 0 := by
  have hsq : 1 ≤ u.1 ^ 2 := by
    have hnn : 0 ≤ ∑ i : Fin 3, u.2 i ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith [hu.time_sq_eq]
  intro h0
  rw [h0, sq, mul_zero] at hsq
  linarith

/-- Time component `x^0 = -g(x, u)` of `x` relative to a unit timelike observer `u`. -/
def observerTime (u x : MinkowskiVec) : ℝ :=
  -minkowskiBilin x u

theorem observerTime_def (u x : MinkowskiVec) :
    observerTime u x = -minkowskiBilin x u := by rfl

theorem observerTime_basis_zero (x : MinkowskiVec) :
    observerTime (minkowskiBasis 0) x = x.1 := by
  simp [observerTime_def, minkowskiBasis_zero]

/-- Spatial projection `x⃗ = x - x^0 u` of `x` orthogonal to `u`. -/
def observerSpace (u x : MinkowskiVec) : MinkowskiVec :=
  x - observerTime u x • u

theorem observerSpace_def (u x : MinkowskiVec) :
    observerSpace u x = x - observerTime u x • u := by rfl

theorem observerSpace_basis_zero (x : MinkowskiVec) :
    observerSpace (minkowskiBasis 0) x = (0, x.2) := by
  rw [observerSpace_def, observerTime_basis_zero, minkowskiBasis_zero]
  ext i <;> simp

theorem eq_observerTime_smul_add_observerSpace (u x : MinkowskiVec) :
    x = observerTime u x • u + observerSpace u x := by
  rw [observerSpace_def]; abel

theorem minkowskiBilin_observerSpace {u : MinkowskiVec} (hu : IsTimelikeUnit u)
    (x : MinkowskiVec) : minkowskiBilin u (observerSpace u x) = 0 := by
  rw [observerSpace_def, observerTime_def, map_sub, map_smul, smul_eq_mul,
    (isTimelikeUnit_def u).mp hu, minkowskiBilin_comm x u]
  ring

/-- Observer cross product `x ×_u y = *(u ∧ x ∧ y)` (with the paper's volume-element sign). -/
noncomputable def observerCross (u : MinkowskiVec) :
    MinkowskiVec →ₗ[ℝ] MinkowskiVec →ₗ[ℝ] MinkowskiVec :=
  LinearMap.mk₂ ℝ
    (fun x y ↦ -(exteriorPower.oneEquiv ℝ MinkowskiVec
      (hodgeStarThree (exteriorPower.ιMulti ℝ 3 ![u, x, y]))))
    (fun x₁ x₂ y ↦ by
      have h := (exteriorPower.ιMulti ℝ 3 :
        AlternatingMap ℝ MinkowskiVec (⋀[ℝ]^3 MinkowskiVec) (Fin 3)).map_update_add
        ![u, x₁, y] 1 x₁ x₂
      have h' : Function.update ![u, x₁, y] 1 (x₁ + x₂) = ![u, x₁ + x₂, y] := by
        funext i; fin_cases i <;> rfl
      have h1 : Function.update ![u, x₁, y] 1 x₁ = ![u, x₁, y] := by
        funext i; fin_cases i <;> rfl
      have h2 : Function.update ![u, x₁, y] 1 x₂ = ![u, x₂, y] := by
        funext i; fin_cases i <;> rfl
      rw [h', h1, h2] at h
      rw [h, map_add, map_add]
      abel)
    (fun c x y ↦ by
      have h := (exteriorPower.ιMulti ℝ 3 :
        AlternatingMap ℝ MinkowskiVec (⋀[ℝ]^3 MinkowskiVec) (Fin 3)).map_update_smul
        ![u, x, y] 1 c x
      have h' : Function.update ![u, x, y] 1 (c • x) = ![u, c • x, y] := by
        funext i; fin_cases i <;> rfl
      have h1 : Function.update ![u, x, y] 1 x = ![u, x, y] := by
        funext i; fin_cases i <;> rfl
      rw [h', h1] at h
      rw [h, map_smul, map_smul, smul_neg])
    (fun x y₁ y₂ ↦ by
      have h := (exteriorPower.ιMulti ℝ 3 :
        AlternatingMap ℝ MinkowskiVec (⋀[ℝ]^3 MinkowskiVec) (Fin 3)).map_update_add
        ![u, x, y₁] 2 y₁ y₂
      have h' : Function.update ![u, x, y₁] 2 (y₁ + y₂) = ![u, x, y₁ + y₂] := by
        funext i; fin_cases i <;> rfl
      have h1 : Function.update ![u, x, y₁] 2 y₁ = ![u, x, y₁] := by
        funext i; fin_cases i <;> rfl
      have h2 : Function.update ![u, x, y₁] 2 y₂ = ![u, x, y₂] := by
        funext i; fin_cases i <;> rfl
      rw [h', h1, h2] at h
      rw [h, map_add, map_add]
      abel)
    (fun c x y ↦ by
      have h := (exteriorPower.ιMulti ℝ 3 :
        AlternatingMap ℝ MinkowskiVec (⋀[ℝ]^3 MinkowskiVec) (Fin 3)).map_update_smul
        ![u, x, y] 2 c y
      have h' : Function.update ![u, x, y] 2 (c • y) = ![u, x, c • y] := by
        funext i; fin_cases i <;> rfl
      have h1 : Function.update ![u, x, y] 2 y = ![u, x, y] := by
        funext i; fin_cases i <;> rfl
      rw [h', h1] at h
      rw [h, map_smul, map_smul, smul_neg])

theorem observerCross_def (u x y : MinkowskiVec) :
    observerCross u x y = -(exteriorPower.oneEquiv ℝ MinkowskiVec
      (hodgeStarThree (exteriorPower.ιMulti ℝ 3 ![u, x, y]))) := by rfl

private lemma hodgeStarThree_apply_basis (v : Fin 3 → MinkowskiVec) (w : MinkowskiVec) :
    minkowskiBilin (exteriorPower.oneEquiv ℝ MinkowskiVec
      (hodgeStarThree (exteriorPower.ιMulti ℝ 3 v))) w =
      minkowskiVol4 (exteriorPower.ιMulti ℝ 4 (Fin.snoc v w)) := by
  have hp := exteriorPower_hodgeStar_apply minkowskiBilin bijective_minkowskiBilin minkowskiVol
    (k := 3) (l := 1) (by rw [finrank_minkowskiVec]) (exteriorPower.ιMulti ℝ 3 v)
    ((exteriorPower.oneEquiv ℝ MinkowskiVec).symm w)
  have hs : exteriorPower.hodgeStar minkowskiBilin bijective_minkowskiBilin minkowskiVol
      (by rw [finrank_minkowskiVec]) = hodgeStarThree := by rw [hodgeStarThree_def]
  rw [hs, minkowskiBilin_exteriorPower_one, LinearEquiv.apply_symm_apply] at hp
  rw [hp]
  let z : ⋀[ℝ]^(Module.finrank ℝ MinkowskiVec) MinkowskiVec :=
    LinearEquiv.ofEq _ _ (congrArg (⋀[ℝ]^· MinkowskiVec) finrank_minkowskiVec.symm)
      (exteriorPower.ιMulti ℝ 4 (Fin.snoc v w))
  have hz_coe : ((exteriorPower.ιMulti ℝ 3 v : ExteriorAlgebra ℝ MinkowskiVec) *
      (((exteriorPower.oneEquiv ℝ MinkowskiVec).symm w : ⋀[ℝ]^1 MinkowskiVec) :
        ExteriorAlgebra ℝ MinkowskiVec)) = (z : ExteriorAlgebra ℝ MinkowskiVec) := by
    have h1 : (exteriorPower.oneEquiv ℝ MinkowskiVec).symm w =
        exteriorPower.ιMulti ℝ 1 ![w] := by
      rw [exteriorPower.oneEquiv_symm_apply]
      congr 1; funext i; fin_cases i; rfl
    have hmul : (exteriorPower.ιMulti ℝ 3 v : ExteriorAlgebra ℝ MinkowskiVec) *
        ((exteriorPower.ιMulti ℝ 1 ![w] : ⋀[ℝ]^1 MinkowskiVec) :
          ExteriorAlgebra ℝ MinkowskiVec) = ExteriorAlgebra.ιMulti ℝ 4 (Fin.snoc v w) := by
      have hw := exteriorPower.wedge_ιMulti (R := ℝ) (M := MinkowskiVec) v ![w]
      have hval := congrArg Subtype.val hw
      simp only [exteriorPower.coe_wedge, exteriorPower.ιMulti_apply_coe] at hval
      have hsnoc : Fin.append v ![w] = Fin.snoc v w ∘ Fin.cast (rfl : 3 + Nat.succ 0 = 4) := by
        funext i
        fin_cases i <;> rfl
      change (ExteriorAlgebra.ιMulti ℝ 3 v) * (ExteriorAlgebra.ιMulti ℝ 1 ![w]) = _
      rw [hval, hsnoc, TauCeti.ExteriorAlgebra.ιMulti_comp_cast]
    have hz1 : (z : ExteriorAlgebra ℝ MinkowskiVec) =
        ExteriorAlgebra.ιMulti ℝ 4 (Fin.snoc v w) := by
      simp only [z, exteriorPower.ofEq_ιMulti finrank_minkowskiVec.symm,
        exteriorPower.ιMulti_apply_coe, TauCeti.ExteriorAlgebra.ιMulti_comp_cast]
    rw [h1, hmul, hz1]
  rw [wedgePairing_apply_eq_of_coe_mul_eq minkowskiVol (by rw [finrank_minkowskiVec]) _ _ z hz_coe]
  exact (minkowskiVol_ofEq_ιMulti (Fin.snoc v w)).trans (minkowskiVol4_apply_ιMulti _).symm

theorem minkowskiBilin_observerCross_eq_vol (u x y w : MinkowskiVec) :
    minkowskiBilin (observerCross u x y) w = -minkowskiBasis.det ![w, u, x, y] := by
  rw [observerCross_def, map_neg, LinearMap.neg_apply, hodgeStarThree_apply_basis,
    minkowskiVol4_apply_ιMulti]
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 3 * Equiv.swap 1 3 * Equiv.swap 2 3
  have hperm : (![w, u, x, y] : Fin 4 → MinkowskiVec) = Fin.snoc ![u, x, y] w ∘ σ := by
    funext i; fin_cases i <;> rfl
  rw [hperm, minkowskiBasis.det.map_perm, Units.smul_def, Equiv.Perm.sign_mul,
    Equiv.Perm.sign_mul]
  simp [Equiv.Perm.sign_swap (by decide : (0 : Fin 4) ≠ 3),
    Equiv.Perm.sign_swap (by decide : (1 : Fin 4) ≠ 3),
    Equiv.Perm.sign_swap (by decide : (2 : Fin 4) ≠ 3)]

theorem observerCross_basis_zero (a b : Fin 3 → ℝ) :
    observerCross (minkowskiBasis 0) ((0 : ℝ), a) ((0 : ℝ), b) = ((0 : ℝ), a ⨯₃ b) := by
  apply bijective_minkowskiBilin.1
  refine LinearMap.ext fun w ↦ ?_
  rw [minkowskiBilin_observerCross_eq_vol, Module.Basis.det_apply]
  let f : Fin 4 → MinkowskiVec := ![w, minkowskiBasis 0, ((0 : ℝ), a), ((0 : ℝ), b)]
  change -(Matrix.of fun i j : Fin 4 ↦ minkowskiBasis.repr (f j) i).det =
    minkowskiBilin ((0 : ℝ), a ⨯₃ b) w
  have hr0 : ∀ v : MinkowskiVec, minkowskiBasis.repr v 0 = v.1 := minkowskiBasis_coord_zero
  have hr1 : ∀ v : MinkowskiVec, minkowskiBasis.repr v 1 = v.2 0 := minkowskiBasis_coord_succ 0
  have hr2 : ∀ v : MinkowskiVec, minkowskiBasis.repr v 2 = v.2 1 := minkowskiBasis_coord_succ 1
  have hr3 : ∀ v : MinkowskiVec, minkowskiBasis.repr v 3 = v.2 2 := minkowskiBasis_coord_succ 2
  have hf0 : f 0 = w := rfl
  have hf1 : f 1 = ((1 : ℝ), 0) := minkowskiBasis_zero
  have hf2 : f 2 = ((0 : ℝ), a) := rfl
  have hf3 : f 3 = ((0 : ℝ), b) := rfl
  have hc0 : (a ⨯₃ b) 0 = a 1 * b 2 - a 2 * b 1 := by simp [cross_apply]
  have hc1 : (a ⨯₃ b) 1 = a 2 * b 0 - a 0 * b 2 := by simp [cross_apply]
  have hc2 : (a ⨯₃ b) 2 = a 0 * b 1 - a 1 * b 0 := by simp [cross_apply]
  rw [Matrix.det_fin_four, minkowskiBilin_apply]
  simp only [Matrix.of_apply, hr0, hr1, hr2, hr3, hf0, hf1, hf2, hf3,
    Pi.zero_apply, Fin.sum_univ_three, hc0, hc1, hc2]
  ring

@[simp]
theorem observerCross_self (u x : MinkowskiVec) : observerCross u x x = 0 := by
  rw [observerCross_def]
  have h0 : exteriorPower.ιMulti ℝ 3 ![u, x, x] = 0 :=
    AlternatingMap.map_eq_zero_of_eq _ _ (i := 1) (j := 2) rfl (by decide)
  rw [h0, map_zero, map_zero, neg_zero]

theorem observerCross_anticomm (u x y : MinkowskiVec) :
    observerCross u y x = -observerCross u x y := by
  rw [observerCross_def, observerCross_def]
  have hswap : (![u, y, x] : Fin 3 → MinkowskiVec) = ![u, x, y] ∘ Equiv.swap 1 2 := by
    funext i; fin_cases i <;> rfl
  rw [hswap, AlternatingMap.map_swap _ _ (by decide), map_neg, map_neg, neg_neg]

theorem minkowskiBilin_observerCross_left (u x y : MinkowskiVec) :
    minkowskiBilin x (observerCross u x y) = 0 := by
  rw [minkowskiBilin_comm, minkowskiBilin_observerCross_eq_vol]
  have h0 : minkowskiBasis.det ![x, u, x, y] = 0 :=
    AlternatingMap.map_eq_zero_of_eq _ _ (i := 0) (j := 2) rfl (by decide)
  rw [h0, neg_zero]

theorem minkowskiBilin_observerCross_right (u x y : MinkowskiVec) :
    minkowskiBilin y (observerCross u x y) = 0 := by
  rw [observerCross_anticomm, map_neg, minkowskiBilin_observerCross_left, neg_zero]

theorem minkowskiBilin_observerCross_observer (u x y : MinkowskiVec) :
    minkowskiBilin u (observerCross u x y) = 0 := by
  rw [minkowskiBilin_comm, minkowskiBilin_observerCross_eq_vol]
  have h0 : minkowskiBasis.det ![u, u, x, y] = 0 :=
    AlternatingMap.map_eq_zero_of_eq _ _ (i := 0) (j := 1) rfl (by decide)
  rw [h0, neg_zero]

/-- Electric part `e = -i(u) S` of a 2-form `S` relative to a unit timelike observer `u`. -/
noncomputable def electricPart (u : MinkowskiVec) (S : ⋀[ℝ]^2 MinkowskiVec) : MinkowskiVec :=
  -interiorProd u S

theorem electricPart_def (u : MinkowskiVec) (S : ⋀[ℝ]^2 MinkowskiVec) :
    electricPart u S = -interiorProd u S := by rfl

/-- Magnetic part `h = -i(u) *S` of a 2-form `S` relative to a unit timelike observer `u`. -/
noncomputable def magneticPart (u : MinkowskiVec) (S : ⋀[ℝ]^2 MinkowskiVec) : MinkowskiVec :=
  -interiorProd u (hodgeStarTwo S)

theorem magneticPart_def (u : MinkowskiVec) (S : ⋀[ℝ]^2 MinkowskiVec) :
    magneticPart u S = -interiorProd u (hodgeStarTwo S) := by rfl

@[simp]
theorem electricPart_hodgeStarTwo (u : MinkowskiVec) (S : ⋀[ℝ]^2 MinkowskiVec) :
    electricPart u (hodgeStarTwo S) = magneticPart u S := by rfl

@[simp]
theorem magneticPart_hodgeStarTwo (u : MinkowskiVec) (S : ⋀[ℝ]^2 MinkowskiVec) :
    magneticPart u (hodgeStarTwo S) = -electricPart u S := by
  simp [magneticPart_def, electricPart_def]

theorem minkowskiBilin_electricPart {u : MinkowskiVec} (S : ⋀[ℝ]^2 MinkowskiVec) :
    minkowskiBilin u (electricPart u S) = 0 := by
  rw [electricPart_def, map_neg, minkowskiBilin_interiorProd_self, neg_zero]

theorem minkowskiBilin_magneticPart {u : MinkowskiVec} (S : ⋀[ℝ]^2 MinkowskiVec) :
    minkowskiBilin u (magneticPart u S) = 0 := by
  rw [magneticPart_def, map_neg, minkowskiBilin_interiorProd_self, neg_zero]

/-- **3+1 decomposition of a 2-form** (Eq. `\ref{eh}`): `S = u ∧ e - *(u ∧ h)`. -/
theorem twoForm_eq_wedge_sub_hodgeStar_wedge {u : MinkowskiVec} (hu : IsTimelikeUnit u)
    (S : ⋀[ℝ]^2 MinkowskiVec) :
    S = wedgeOne u (electricPart u S) - hodgeStarTwo (wedgeOne u (magneticPart u S)) := by
  have hcomp := LinearMap.congr_fun
    (TauCeti.wedgeLeft_comp_koszulDifferential_add (minkowskiBilin u) u 1) S
  have huu : minkowskiBilin u u = (-1 : ℝ) := (isTimelikeUnit_def u).mp hu
  rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearMap.smul_apply, LinearMap.id_apply, huu, neg_one_smul] at hcomp
  have h1 : TauCeti.ExteriorAlgebra.wedgeLeft u 1
      (TauCeti.koszulDifferential (minkowskiBilin u) 1 S) = -wedgeOne u (electricPart u S) := by
    rw [electricPart_def, interiorProd_def, map_neg, wedgeOne_eq_wedgeLeft,
      LinearEquiv.symm_apply_apply]
    simp
  have h2 : TauCeti.koszulDifferential (minkowskiBilin u) 2
      (TauCeti.ExteriorAlgebra.wedgeLeft u 2 S) =
      hodgeStarTwo (wedgeOne u (magneticPart u S)) := by
    have hk := exteriorPower.koszulDifferential_eq_volumeDiscriminant_smul
      bijective_minkowskiBilin isSymm_minkowskiBilin minkowskiVol u
      (k := 2) (l := 1) (by rw [finrank_minkowskiVec]) (by rw [finrank_minkowskiVec])
      (TauCeti.ExteriorAlgebra.wedgeLeft u 2 S)
    have hs2 : exteriorPower.hodgeStar minkowskiBilin bijective_minkowskiBilin minkowskiVol
        (by rw [finrank_minkowskiVec]) = hodgeStarTwo := by rw [hodgeStarTwo_def]
    have hstar_wedge : exteriorPower.hodgeStar minkowskiBilin bijective_minkowskiBilin minkowskiVol
        (by rw [finrank_minkowskiVec]) (TauCeti.ExteriorAlgebra.wedgeLeft u 2 S) =
        TauCeti.koszulDifferential (minkowskiBilin u) 1 (hodgeStarTwo S) := by
      have hk2 := exteriorPower.koszulDifferential_hodgeStar bijective_minkowskiBilin
        isSymm_minkowskiBilin minkowskiVol u (k := 2) (l := 1)
        (by rw [finrank_minkowskiVec]) (by rw [finrank_minkowskiVec]) S
      rw [hs2] at hk2
      simp only [show (-1 : ℝ) ^ 2 = 1 by norm_num, one_smul] at hk2
      exact hk2.symm
    have hpow : (-1 : ℝ) ^ (Module.finrank ℝ MinkowskiVec * 2) = 1 := by
      rw [finrank_minkowskiVec]; norm_num
    rw [hstar_wedge, hpow, one_smul, volumeDiscriminant_minkowski] at hk
    have hmag : (exteriorPower.oneEquiv ℝ MinkowskiVec).symm (magneticPart u S) =
        -TauCeti.koszulDifferential (minkowskiBilin u) 1 (hodgeStarTwo S) := by
      rw [magneticPart_def, interiorProd_def, map_neg, LinearEquiv.symm_apply_apply]
    rw [hk, hs2, wedgeOne_eq_wedgeLeft, hmag, map_neg, map_neg]
    module
  rw [h1, h2] at hcomp
  exact neg_inj.mp (by rw [← hcomp]; abel)

/-- **Dual 3+1 decomposition** (Eq. `\ref{dual-eh}`): `*S = u ∧ h + *(u ∧ e)`. -/
theorem hodgeStar_twoForm_eq_wedge_add {u : MinkowskiVec} (hu : IsTimelikeUnit u)
    (S : ⋀[ℝ]^2 MinkowskiVec) :
    hodgeStarTwo S =
      wedgeOne u (magneticPart u S) + hodgeStarTwo (wedgeOne u (electricPart u S)) := by
  have h := twoForm_eq_wedge_sub_hodgeStar_wedge hu (hodgeStarTwo S)
  rw [electricPart_hodgeStarTwo, magneticPart_hodgeStarTwo, map_neg, map_neg,
    sub_neg_eq_add] at h
  exact h

end Papers.arxiv_2206_00639
