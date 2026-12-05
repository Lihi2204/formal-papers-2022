/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew J. S. Hamilton, "The Supergeometric
   Algebra", arXiv:2212.11998, https://arxiv.org/abs/2212.11998, DOI:
   https://doi.org/10.1007/s00006-022-01256-6. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_11998.OddDimensions
public import TauCeti.LinearAlgebra.CliffordAlgebra.Dirac.Covariance
public import TauCeti.LinearAlgebra.Matrix.Pauli

import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Concrete Examples: Pauli (`N = 2, 3`) and Dirac (`N = 3 + 1`) Supergeometric Algebras

Formalizes Appendices A and B of Hamilton (*The Supergeometric Algebra*, arXiv:2212.11998),
together with canonical bridges to `TauCeti.pauli`, `TauCeti.pauliCoord`, `TauCeti.diracEpsilon`,
`TauCeti.diracGamma`, `TauCeti.diracChirality`, and `TauCeti.diracClifford`.

## Main declarations

- **Appendix A (`N = 2, 3`, `n = 1`)**: Pauli basis spinors `pauliUp`, `pauliDown`; exact match
  between `gammaPlusMat 1 0`, `gammaMinusMat 1 0`, `oddBasisVecMat 1 2`, `oddRealRepHom 1`, and
  `TauCeti.pauli` / `TauCeti.pauliCoord`; 2D/3D pseudoscalars and bivectors; chiral Pauli vectors;
  `evenAltSpinorMetric 1 = TauCeti.diracEpsilon`; singlet and triplet spinor outer products; and
  the conjugation operator `pauliConjOp` commuting with `Spin(3)` rotors.
- **Appendix B (`N = 3 + 1`, `n = 2`)**: Dirac basis spinors (`diracUpUp`, `diracDownDown`,
  `diracDownUp`, `diracUpDown`); Dirac gamma matrices (`diracGamma1`, `diracGamma2`, `diracGamma3`,
  `diracGamma0`) and chiral Newman--Penrose vectors (`diracChiral1`, `diracChiralBar1`,
  `diracChiral2`, `diracChiralBar2`); chiral wedge bivectors `diracChiralWedge`; all 16 spinor
  outer-product identities; Dirac conjugation (`diracBigGamma`, `diracConjOp`, symmetry
  `diracConjOpᵀ = diracConjOp`, involution `diracConjOp * diracConjOp.map conj = 1`, and
  equivariance for `diracRealRepHom`); and the unitary intertwiner `diracIntertwiner` connecting
  the paper's Dirac matrices and chiral operator to `TauCeti.diracGamma`, `TauCeti.diracChirality`,
  and `TauCeti.diracClifford`.

## Source correspondence

- Appendix A (`\label{Pauli}`--`\label{CPauli}`): `pauliUp`, `pauliDown`,
  `oddRealRepHom_one_ι_eq_pauli`, `pauliCoord_oddRealRepHom_one_ι`, `pauli_singlet`,
  `pauli_triplet_up_up`, `pauli_triplet_up_down`, `pauli_triplet_down_down`, `pauliConjOp`.
- Appendix B (`\label{gammadiracpm}`--`\label{quadrupletpseudodirac}`): `diracGamma1`,
  `diracGamma2`, `diracGamma3`, `diracGamma0`, `diracChiral1`, `dirac_singletR`,
  `dirac_bivectorR_1`, `dirac_quadruplet_dirac1`, `dirac_quadruplet_pseudo0`, `diracConjOp`,
  `diracIntertwiner`.

## Formalization Notes

In `N = 3`, Appendix A (`\label{egamma2}`, L3357--3363) equates Eqs. `(\ref{pspinormetricp})` and
`(\ref{altpspinormetricp})` with `i \bgamma_1^- = TauCeti.diracEpsilon`; `evenAltSpinorMetric 1`
equals `TauCeti.diracEpsilon`, while `oddSpinorMetric 1 = -TauCeti.diracEpsilon` (see `Errata` and
`README.md#formalization-notes` Item 5).
-/

public section

namespace Papers.arxiv_2212_11998

open Complex Matrix
open scoped Matrix ComplexConjugate

/-! ### Helper Entrywise Evaluation Lemmas -/

private theorem finSplit_zero_inl : finSplit 0 (.inl 0) = 0 := by
  apply Fin.ext; rw [finSplit_inl_val]; rfl

private theorem finSplit_zero_inr : finSplit 0 (.inr 0) = 1 := by
  apply Fin.ext; rw [finSplit_inr_val]; rfl

private theorem finSplit_one_inl_zero : finSplit 1 (.inl 0) = 0 := by
  apply Fin.ext; rw [finSplit_inl_val]; rfl

private theorem finSplit_one_inl_one : finSplit 1 (.inl 1) = 1 := by
  apply Fin.ext; rw [finSplit_inl_val]; rfl

private theorem finSplit_one_inr_zero : finSplit 1 (.inr 0) = 2 := by
  apply Fin.ext; rw [finSplit_inr_val]; rfl

private theorem finSplit_one_inr_one : finSplit 1 (.inr 1) = 3 := by
  apply Fin.ext; rw [finSplit_inr_val]; rfl

private theorem blockMat_zero_eval (A B C D : Matrix (Fin 1) (Fin 1) ℂ)
    (i j : Fin (2 ^ 1)) :
    blockMat A B C D i j =
      if i = 0 then (if j = 0 then A 0 0 else B 0 0)
      else (if j = 0 then C 0 0 else D 0 0) := by
  obtain ⟨x, rfl⟩ := (finSplit 0).surjective i
  obtain ⟨y, rfl⟩ := (finSplit 0).surjective j
  rcases x with x | x <;> rcases y with y | y
  · obtain rfl : x = 0 := Fin.ext (by omega)
    obtain rfl : y = 0 := Fin.ext (by omega)
    rw [blockMat_inl_inl, finSplit_zero_inl]; simp
  · obtain rfl : x = 0 := Fin.ext (by omega)
    obtain rfl : y = 0 := Fin.ext (by omega)
    rw [blockMat_inl_inr, finSplit_zero_inl, finSplit_zero_inr]; simp
  · obtain rfl : x = 0 := Fin.ext (by omega)
    obtain rfl : y = 0 := Fin.ext (by omega)
    rw [blockMat_inr_inl, finSplit_zero_inr, finSplit_zero_inl]; simp
  · obtain rfl : x = 0 := Fin.ext (by omega)
    obtain rfl : y = 0 := Fin.ext (by omega)
    rw [blockMat_inr_inr, finSplit_zero_inr]; simp

private theorem blockMat_one_eval (A B C D : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ)
    (i j : Fin (2 ^ 2)) :
    blockMat A B C D i j =
      if hi : i.val < 2 then
        (if hj : j.val < 2 then A ⟨i.val, hi⟩ ⟨j.val, hj⟩
        else B ⟨i.val, hi⟩ ⟨j.val - 2, by omega⟩)
      else
        (if hj : j.val < 2 then C ⟨i.val - 2, by omega⟩ ⟨j.val, hj⟩
        else D ⟨i.val - 2, by omega⟩ ⟨j.val - 2, by omega⟩) := by
  obtain ⟨x, rfl⟩ := (finSplit 1).surjective i
  obtain ⟨y, rfl⟩ := (finSplit 1).surjective j
  rcases x with x | x <;> rcases y with y | y
  · have hx : (finSplit 1 (.inl x)).val < 2 := by rw [finSplit_inl_val]; exact x.isLt
    have hy : (finSplit 1 (.inl y)).val < 2 := by rw [finSplit_inl_val]; exact y.isLt
    rw [blockMat_inl_inl]
    split_ifs <;> first
      | contradiction
      | exact congrArg₂ A (Fin.ext (finSplit_inl_val 1 x).symm)
          (Fin.ext (finSplit_inl_val 1 y).symm)
  · have hx : (finSplit 1 (.inl x)).val < 2 := by rw [finSplit_inl_val]; exact x.isLt
    have hy : ¬(finSplit 1 (.inr y)).val < 2 := by
      rw [finSplit_inr_val]; change ¬(2 + y.val < 2); omega
    rw [blockMat_inl_inr]
    split_ifs <;> first
      | contradiction
      | exact congrArg₂ B (Fin.ext (finSplit_inl_val 1 x).symm)
          (Fin.ext (by
            have h : (finSplit 1 (.inr y)).val = 2 + y.val := finSplit_inr_val 1 y
            dsimp only; rw [h, Nat.add_sub_cancel_left]))
  · have hx : ¬(finSplit 1 (.inr x)).val < 2 := by
      rw [finSplit_inr_val]; change ¬(2 + x.val < 2); omega
    have hy : (finSplit 1 (.inl y)).val < 2 := by rw [finSplit_inl_val]; exact y.isLt
    rw [blockMat_inr_inl]
    split_ifs <;> first
      | contradiction
      | exact congrArg₂ C
          (Fin.ext (by
            have h : (finSplit 1 (.inr x)).val = 2 + x.val := finSplit_inr_val 1 x
            dsimp only; rw [h, Nat.add_sub_cancel_left]))
          (Fin.ext (finSplit_inl_val 1 y).symm)
  · have hx : ¬(finSplit 1 (.inr x)).val < 2 := by
      rw [finSplit_inr_val]; change ¬(2 + x.val < 2); omega
    have hy : ¬(finSplit 1 (.inr y)).val < 2 := by
      rw [finSplit_inr_val]; change ¬(2 + y.val < 2); omega
    rw [blockMat_inr_inr]
    split_ifs <;> first
      | contradiction
      | exact congrArg₂ D
          (Fin.ext (by
            have h : (finSplit 1 (.inr x)).val = 2 + x.val := finSplit_inr_val 1 x
            dsimp only; rw [h, Nat.add_sub_cancel_left]))
          (Fin.ext (by
            have h : (finSplit 1 (.inr y)).val = 2 + y.val := finSplit_inr_val 1 y
            dsimp only; rw [h, Nat.add_sub_cancel_left]))

private theorem bitcodeEquiv_one_true : bitcodeEquiv 1 (fun _ ↦ true) = 0 := by
  rw [bitcodeEquiv_succ_true _ rfl,
    show bitcodeEquiv 0 (fun _ ↦ true) = 0 from Fin.ext rfl, finSplit_zero_inl]

private theorem bitcodeEquiv_one_false : bitcodeEquiv 1 (fun _ ↦ false) = 1 := by
  rw [bitcodeEquiv_succ_false _ rfl,
    show bitcodeEquiv 0 (fun _ ↦ false) = 0 from Fin.ext rfl, finSplit_zero_inr]

private theorem sum_fin_pow_two_two {M : Type*} [AddCommMonoid M]
    (f : Fin (2 ^ 2) → M) :
    ∑ i : Fin (2 ^ 2), f i = f 0 + f 1 + f 2 + f 3 :=
  Fin.sum_univ_four f

private theorem bitcodeEquiv_two_tt : bitcodeEquiv 2 (fun _ ↦ true) = 0 := by
  rw [bitcodeEquiv_succ_true _ rfl, show (fun k : Fin 1 ↦ true) = fun _ ↦ true from rfl,
    bitcodeEquiv_one_true, finSplit_one_inl_zero]

private theorem bitcodeEquiv_two_ft :
    bitcodeEquiv 2 (fun i ↦ if i = 0 then false else true) = 1 := by
  rw [bitcodeEquiv_succ_true _ (by decide),
    show (fun k : Fin 1 ↦ if k.castSucc = (0 : Fin 2) then false else true) = fun _ ↦ false
      from funext fun k ↦ by fin_cases k; rfl,
    bitcodeEquiv_one_false, finSplit_one_inl_one]

private theorem bitcodeEquiv_two_tf :
    bitcodeEquiv 2 (fun i ↦ if i = 0 then true else false) = 2 := by
  rw [bitcodeEquiv_succ_false _ (by decide),
    show (fun k : Fin 1 ↦ if k.castSucc = (0 : Fin 2) then true else false) = fun _ ↦ true
      from funext fun k ↦ by fin_cases k; rfl,
    bitcodeEquiv_one_true, finSplit_one_inr_zero]

private theorem bitcodeEquiv_two_ff : bitcodeEquiv 2 (fun _ ↦ false) = 3 := by
  rw [bitcodeEquiv_succ_false _ rfl, show (fun k : Fin 1 ↦ false) = fun _ ↦ false from rfl,
    bitcodeEquiv_one_false, finSplit_one_inr_one]

/-! ### 1. Appendix A: The Pauli Supergeometric Algebra (`N = 2, 3`, `n = 1`) -/

/-- Spin-up Pauli basis spinor `\bepsilon_\uparrow = (1, 0)^\top`. -/
def pauliUp : Fin (2 ^ 1) → ℂ := basisSpinor 1 (fun _ ↦ true)

/-- Unfolding lemma for `pauliUp`. -/
theorem pauliUp_def : pauliUp = basisSpinor 1 (fun _ ↦ true) := (rfl)

/-- Entrywise evaluation of `pauliUp`. -/
@[simp] theorem pauliUp_apply (i : Fin (2 ^ 1)) : pauliUp i = if i = 0 then 1 else 0 := by
  rw [pauliUp_def, basisSpinor_apply, bitcodeEquiv_one_true]

/-- Spin-down Pauli basis spinor `\bepsilon_\downarrow = (0, 1)^\top`. -/
def pauliDown : Fin (2 ^ 1) → ℂ := basisSpinor 1 (fun _ ↦ false)

/-- Unfolding lemma for `pauliDown`. -/
theorem pauliDown_def : pauliDown = basisSpinor 1 (fun _ ↦ false) := (rfl)

/-- Entrywise evaluation of `pauliDown`. -/
@[simp] theorem pauliDown_apply (i : Fin (2 ^ 1)) : pauliDown i = if i = 1 then 1 else 0 := by
  rw [pauliDown_def, basisSpinor_apply, bitcodeEquiv_one_false]

/-- `pauliUp` as a standard basis vector `Pi.single 0 1`. -/
theorem pauliUp_eq_single : pauliUp = Pi.single 0 1 := by
  ext i; fin_cases i <;> simp

/-- `pauliDown` as a standard basis vector `Pi.single 1 1`. -/
theorem pauliDown_eq_single : pauliDown = Pi.single 1 1 := by
  ext i; fin_cases i <;> simp

/-- Action of the 2D chiral operator `\varkappa_2` on `pauliUp`. -/
theorem evenChiralOpMat_one_mulVec_pauliUp :
    evenChiralOpMat 1 *ᵥ pauliUp = pauliUp := by
  rw [pauliUp_def, evenChiralOpMat_mulVec_basisSpinor]
  simp

/-- Action of the 2D chiral operator `\varkappa_2` on `pauliDown`. -/
theorem evenChiralOpMat_one_mulVec_pauliDown :
    evenChiralOpMat 1 *ᵥ pauliDown = -pauliDown := by
  rw [pauliDown_def, evenChiralOpMat_mulVec_basisSpinor]
  simp

/-- The first orthonormal Pauli matrix `\bgamma_1^+ = \sigma_1` equals `TauCeti.pauli e_0`. -/
theorem gammaPlusMat_one_eq_pauli : gammaPlusMat 1 0 = TauCeti.pauli (Pi.single 0 1) := by
  change gammaPlusMat 1 (Fin.last 0) = _
  rw [gammaPlusMat_succ_last]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [blockMat_zero_eval, TauCeti.pauli_apply]

/-- The second orthonormal Pauli matrix `\bgamma_1^- = \sigma_2` equals `TauCeti.pauli e_1`. -/
theorem gammaMinusMat_one_eq_pauli : gammaMinusMat 1 0 = TauCeti.pauli (Pi.single 1 1) := by
  change gammaMinusMat 1 (Fin.last 0) = _
  rw [gammaMinusMat_succ_last]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [blockMat_zero_eval, TauCeti.pauli_apply]

/-- The third orthonormal Pauli matrix `\bgamma_3 = \sigma_3` equals `TauCeti.pauli e_2`. -/
theorem oddBasisVecMat_one_two_eq_pauli :
    oddBasisVecMat 1 2 = TauCeti.pauli (Pi.single 2 1) := by
  change oddBasisVecMat 1 (Fin.last 2) = _
  rw [oddBasisVecMat_last, evenChiralOpMat_succ, evenChiralOpMat_zero]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [blockMat_zero_eval, TauCeti.pauli_apply]

/-- First Pauli vector in `oddBasisVecMat 1` equals `TauCeti.pauli (Pi.single 0 1)`. -/
theorem oddBasisVecMat_one_zero_eq_pauli :
    oddBasisVecMat 1 0 = TauCeti.pauli (Pi.single 0 1) := by
  conv_lhs =>
    rw [show (0 : Fin 3) = Fin.castAdd 1 0 from rfl, oddBasisVecMat_castAdd,
      show (0 : Fin 2) = ⟨2 * (0 : Fin 1).val, by decide⟩ from rfl,
      evenBasisVecMat_two_mul]
  exact gammaPlusMat_one_eq_pauli

/-- Second Pauli vector in `oddBasisVecMat 1` equals `TauCeti.pauli (Pi.single 1 1)`. -/
theorem oddBasisVecMat_one_one_eq_pauli :
    oddBasisVecMat 1 1 = TauCeti.pauli (Pi.single 1 1) := by
  conv_lhs =>
    rw [show (1 : Fin 3) = Fin.castAdd 1 1 from rfl, oddBasisVecMat_castAdd,
      show (1 : Fin 2) = ⟨2 * (0 : Fin 1).val + 1, by decide⟩ from rfl,
      evenBasisVecMat_two_mul_add_one]
  exact gammaMinusMat_one_eq_pauli

/-- On 3D real vectors, `oddRealRepHom 1` coincides with `TauCeti.pauli`. -/
theorem oddRealRepHom_one_ι_eq_pauli (v : Fin 3 → ℝ) :
    oddRealRepHom 1 (CliffordAlgebra.ι (TauCeti.realCliffordForm 3 0) v) = TauCeti.pauli v := by
  rw [oddRealRepHom_ι, Fin.sum_univ_three, oddBasisVecMat_one_zero_eq_pauli,
    oddBasisVecMat_one_one_eq_pauli, oddBasisVecMat_one_two_eq_pauli]
  have hv : v = v 0 • Pi.single 0 1 + v 1 • Pi.single 1 1 + v 2 • Pi.single 2 1 := by
    ext i; fin_cases i <;> simp
  conv_rhs => rw [hv]
  simp only [map_add, map_smul, Complex.coe_smul]

/-- `TauCeti.pauliCoord` recovers `v : Fin 3 → ℝ` from `oddRealRepHom 1 (ι _ v)`. -/
theorem pauliCoord_oddRealRepHom_one_ι (v : Fin 3 → ℝ) :
    TauCeti.pauliCoord (oddRealRepHom 1 (CliffordAlgebra.ι (TauCeti.realCliffordForm 3 0) v)) =
      v := by
  rw [oddRealRepHom_one_ι_eq_pauli, TauCeti.pauliCoord_pauli]

/-- Every traceless Hermitian `2 × 2` matrix is realized by `oddRealRepHom 1` via
`TauCeti.pauliCoord`. -/
theorem oddRealRepHom_one_ι_pauliCoord {A : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : A.IsHermitian) (htr : A.trace = 0) :
    oddRealRepHom 1 (CliffordAlgebra.ι (TauCeti.realCliffordForm 3 0) (TauCeti.pauliCoord A)) =
      A := by
  rw [oddRealRepHom_one_ι_eq_pauli, TauCeti.pauli_pauliCoord hA htr]

/-- The 2D pseudoscalar `I_2 = \bgamma_1^+ \bgamma_1^-` equals `i \bgamma_3`. -/
theorem evenPseudoscalarMat_one_eq :
    evenPseudoscalarMat 1 = Complex.I • oddBasisVecMat 1 2 := by
  rw [evenPseudoscalarMat_eq 1, pow_one Complex.I]
  change Complex.I • evenChiralOpMat 1 = Complex.I • oddBasisVecMat 1 (Fin.last 2)
  rw [oddBasisVecMat_last]

/-- The third Pauli vector satisfies `\bgamma_3 = -i I_2`. -/
theorem oddBasisVecMat_one_two_eq_neg_I_pseudoscalar :
    oddBasisVecMat 1 2 = (-Complex.I) • evenPseudoscalarMat 1 := by
  rw [evenPseudoscalarMat_one_eq, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]

/-- The 3D pseudoscalar `I_3` equals `i • 1`. -/
theorem oddPseudoscalarMat_one_eq :
    oddPseudoscalarMat 1 = Complex.I • (1 : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ) := by
  rw [oddPseudoscalarMat_eq 1, pow_one Complex.I]

/-- Bivectors of the 3D Pauli algebra are pseudovectors `I_3 \sigma_a = i \sigma_a`. -/
theorem oddPseudoscalarMat_one_mul_pauli (v : Fin 3 → ℝ) :
    oddPseudoscalarMat 1 * TauCeti.pauli v = Complex.I • TauCeti.pauli v := by
  rw [oddPseudoscalarMat_one_eq, smul_mul_assoc, one_mul]

/-- The chiral Pauli vector `\bgamma_1 = (\sigma_1 + i \sigma_2) / \sqrt{2}`. -/
theorem chiralVecMat_one_eq_pauli :
    chiralVecMat 1 0 = (1 / (Real.sqrt 2 : ℂ)) •
      (TauCeti.pauli (Pi.single 0 1) + Complex.I • TauCeti.pauli (Pi.single 1 1)) := by
  rw [chiralVecMat_def, gammaPlusMat_one_eq_pauli, gammaMinusMat_one_eq_pauli]

/-- Entrywise evaluation of `\bgamma_1`. -/
theorem chiralVecMat_one_apply (i j : Fin (2 ^ 1)) :
    chiralVecMat 1 0 i j = if i = 0 ∧ j = 1 then (Real.sqrt 2 : ℂ) else 0 := by
  change chiralVecMat 1 (Fin.last 0) i j = _
  rw [chiralVecMat_succ_last]
  fin_cases i <;> fin_cases j <;> simp [blockMat_zero_eval]

/-- The conjugate chiral Pauli vector `\bgamma_{\bar 1} = (\sigma_1 - i \sigma_2) / \sqrt{2}`. -/
theorem chiralBarVecMat_one_eq_pauli :
    chiralBarVecMat 1 0 = (1 / (Real.sqrt 2 : ℂ)) •
      (TauCeti.pauli (Pi.single 0 1) - Complex.I • TauCeti.pauli (Pi.single 1 1)) := by
  rw [chiralBarVecMat_def, gammaPlusMat_one_eq_pauli, gammaMinusMat_one_eq_pauli]

/-- Entrywise evaluation of `\bgamma_{\bar 1}`. -/
theorem chiralBarVecMat_one_apply (i j : Fin (2 ^ 1)) :
    chiralBarVecMat 1 0 i j = if i = 1 ∧ j = 0 then (Real.sqrt 2 : ℂ) else 0 := by
  change chiralBarVecMat 1 (Fin.last 0) i j = _
  rw [chiralBarVecMat_succ_last]
  fin_cases i <;> fin_cases j <;> simp [blockMat_zero_eval]

/-- The 3D spinor metric `\varepsilon = i \bgamma_1^-` equals `TauCeti.diracEpsilon`. -/
theorem evenAltSpinorMetric_one_eq_diracEpsilon :
    evenAltSpinorMetric 1 = TauCeti.diracEpsilon := by
  rw [evenAltSpinorMetric_succ, evenAltSpinorMetric_zero, TauCeti.diracEpsilon_def]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [blockMat_zero_eval]

/-- The Pauli singlet identity `[\bepsilon_\downarrow, \bepsilon_\uparrow] \cdot = 1`. -/
theorem pauli_singlet :
    spinorAntiOuter (evenAltSpinorMetric 1) pauliDown pauliUp = 1 := by
  rw [evenAltSpinorMetric_one_eq_diracEpsilon]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [spinorAntiOuter_def, rowSpinor_def, Matrix.vecMul, dotProduct,
      TauCeti.diracEpsilon_def]

/-- First Pauli triplet identity
`\{\bepsilon_\uparrow, \bepsilon_\uparrow\} \cdot = \sqrt{2} \bgamma_1`. -/
theorem pauli_triplet_up_up :
    spinorSymOuter (evenAltSpinorMetric 1) pauliUp pauliUp =
      (Real.sqrt 2 : ℂ) • chiralVecMat 1 0 := by
  rw [evenAltSpinorMetric_one_eq_diracEpsilon]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [spinorSymOuter_def, rowSpinor_def, Matrix.vecMul, dotProduct,
      TauCeti.diracEpsilon_def, chiralVecMat_one_apply,
      ← two_mul, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

/-- Second Pauli triplet identity `\{\bepsilon_\uparrow, \bepsilon_\downarrow\} \cdot =
-\bgamma_3`. -/
theorem pauli_triplet_up_down :
    spinorSymOuter (evenAltSpinorMetric 1) pauliUp pauliDown = -(oddBasisVecMat 1 2) := by
  rw [evenAltSpinorMetric_one_eq_diracEpsilon, oddBasisVecMat_one_two_eq_pauli]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [spinorSymOuter_def, rowSpinor_def, Matrix.vecMul, dotProduct,
      TauCeti.diracEpsilon_def, TauCeti.pauli_apply]

/-- Third Pauli triplet identity
`\{\bepsilon_\downarrow, \bepsilon_\downarrow\} \cdot = -\sqrt{2} \bgamma_{\bar 1}`. -/
theorem pauli_triplet_down_down :
    spinorSymOuter (evenAltSpinorMetric 1) pauliDown pauliDown =
      -((Real.sqrt 2 : ℂ) • chiralBarVecMat 1 0) := by
  rw [evenAltSpinorMetric_one_eq_diracEpsilon]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [spinorSymOuter_def, rowSpinor_def, Matrix.vecMul, dotProduct,
      TauCeti.diracEpsilon_def, chiralBarVecMat_one_apply,
      ← two_mul, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

/-- Conjugation operator `C = \varepsilon` in the 3D Pauli algebra. -/
def pauliConjOp : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ := evenAltSpinorMetric 1

/-- Unfolding lemma for `pauliConjOp`. -/
theorem pauliConjOp_def : pauliConjOp = evenAltSpinorMetric 1 := (rfl)

/-- Entrywise evaluation of `pauliConjOp`. -/
@[simp] theorem pauliConjOp_apply (i j : Fin (2 ^ 1)) :
    pauliConjOp i j = if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0 := by
  rw [pauliConjOp_def, evenAltSpinorMetric_one_eq_diracEpsilon, TauCeti.diracEpsilon_def]
  fin_cases i <;> fin_cases j <;> simp

/-- Antisymmetry `C^\top = -C` of the Pauli conjugation operator. -/
theorem pauliConjOp_transpose : pauliConjOpᵀ = -pauliConjOp := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Double-conjugation identity `C C^\ast = -1` for Pauli spinors. -/
theorem pauliConjOp_mul_conj : pauliConjOp * pauliConjOp.map (starRingEnd ℂ) = -1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

/-- Equivariance `C R^\ast = R C` for every rotor `R \in \mathrm{Spin}(3)`. -/
theorem pauliConjOp_mul_rotor_conj (R : spinGroup (TauCeti.realCliffordForm 3 0)) :
    pauliConjOp * (oddSpinMatrixRep 1 R).map (starRingEnd ℂ) =
      oddSpinMatrixRep 1 R * pauliConjOp := by
  have hinv := oddSpinMatrixRep_transpose_mul_evenAltSpinorMetric 1 R⁻¹
  have hT : (oddSpinMatrixRep 1 R⁻¹)ᵀ = (oddSpinMatrixRep 1 R).map (starRingEnd ℂ) := by
    rw [oddSpinMatrixRep_inv, oddRealRepHom_reverse, ← oddSpinMatrixRep_def]
    ext i j; simp
  have hrev : oddRealRepHom 1 (CliffordAlgebra.reverse ((R⁻¹ : _) : CliffordAlgebra _)) =
      oddSpinMatrixRep 1 R := by
    rw [← oddSpinMatrixRep_inv, inv_inv]
  rw [hT, hrev, ← pauliConjOp_def] at hinv
  have hsq : pauliConjOp * pauliConjOp = -1 := by
    rw [pauliConjOp_def, evenAltSpinorMetric_mul_self 1]; simp
  calc pauliConjOp * (oddSpinMatrixRep 1 R).map (starRingEnd ℂ)
      = -(pauliConjOp * (oddSpinMatrixRep 1 R).map (starRingEnd ℂ) * (-1)) := by simp
    _ = -(pauliConjOp * ((oddSpinMatrixRep 1 R).map (starRingEnd ℂ) * pauliConjOp) *
          pauliConjOp) := by
        rw [← hsq]; simp only [Matrix.mul_assoc]
    _ = -(pauliConjOp * (pauliConjOp * oddSpinMatrixRep 1 R) * pauliConjOp) := by
        rw [hinv]
    _ = -((-1) * (oddSpinMatrixRep 1 R * pauliConjOp)) := by
        rw [← hsq]; simp only [Matrix.mul_assoc]
    _ = oddSpinMatrixRep 1 R * pauliConjOp := by simp

/-! ### 2. Appendix B: The Dirac Supergeometric Algebra (`N = 3 + 1`, `n = 2`) -/

/-- Right-handed up-up Dirac basis spinor `\bepsilon_{\Uparrow\uparrow}`
(`a 0 = true, a 1 = true`). -/
def diracUpUp : Fin (2 ^ 2) → ℂ := basisSpinor 2 (fun _ ↦ true)

/-- Right-handed down-down Dirac basis spinor `\bepsilon_{\Downarrow\downarrow}`
(`a 0 = false, a 1 = false`). -/
def diracDownDown : Fin (2 ^ 2) → ℂ := basisSpinor 2 (fun _ ↦ false)

/-- Left-handed down-up Dirac basis spinor `\bepsilon_{\Downarrow\uparrow}`
(`a 0 = false, a 1 = true`). -/
def diracDownUp : Fin (2 ^ 2) → ℂ := basisSpinor 2 (fun i ↦ if i = 0 then false else true)

/-- Left-handed up-down Dirac basis spinor `\bepsilon_{\Uparrow\downarrow}`
(`a 0 = true, a 1 = false`). -/
def diracUpDown : Fin (2 ^ 2) → ℂ := basisSpinor 2 (fun i ↦ if i = 0 then true else false)

/-- Unfolding lemma for `diracUpUp`. -/
theorem diracUpUp_def : diracUpUp = basisSpinor 2 (fun _ ↦ true) := (rfl)

/-- Unfolding lemma for `diracDownDown`. -/
theorem diracDownDown_def : diracDownDown = basisSpinor 2 (fun _ ↦ false) := (rfl)

/-- Unfolding lemma for `diracDownUp`. -/
theorem diracDownUp_def : diracDownUp = basisSpinor 2 (fun i ↦ if i = 0 then false else true) :=
  (rfl)

/-- Unfolding lemma for `diracUpDown`. -/
theorem diracUpDown_def : diracUpDown = basisSpinor 2 (fun i ↦ if i = 0 then true else false) :=
  (rfl)

/-- Entrywise evaluation of `diracUpUp`. -/
@[simp] theorem diracUpUp_apply (i : Fin (2 ^ 2)) : diracUpUp i = if i = 0 then 1 else 0 := by
  rw [diracUpUp_def, basisSpinor_apply, bitcodeEquiv_two_tt]

/-- Entrywise evaluation of `diracDownUp`. -/
@[simp] theorem diracDownUp_apply (i : Fin (2 ^ 2)) : diracDownUp i = if i = 1 then 1 else 0 := by
  rw [diracDownUp_def, basisSpinor_apply, bitcodeEquiv_two_ft]

/-- Entrywise evaluation of `diracUpDown`. -/
@[simp] theorem diracUpDown_apply (i : Fin (2 ^ 2)) : diracUpDown i = if i = 2 then 1 else 0 := by
  rw [diracUpDown_def, basisSpinor_apply, bitcodeEquiv_two_tf]

/-- Entrywise evaluation of `diracDownDown`. -/
@[simp] theorem diracDownDown_apply (i : Fin (2 ^ 2)) :
    diracDownDown i = if i = 3 then 1 else 0 := by
  rw [diracDownDown_def, basisSpinor_apply, bitcodeEquiv_two_ff]

/-- Action of `\varkappa_4` on `diracUpUp` (right-handed, `+1`). -/
theorem evenChiralOpMat_two_mulVec_diracUpUp :
    evenChiralOpMat 2 *ᵥ diracUpUp = diracUpUp := by
  rw [diracUpUp_def, evenChiralOpMat_mulVec_basisSpinor]; simp

/-- Action of `\varkappa_4` on `diracDownDown` (right-handed, `+1`). -/
theorem evenChiralOpMat_two_mulVec_diracDownDown :
    evenChiralOpMat 2 *ᵥ diracDownDown = diracDownDown := by
  rw [diracDownDown_def, evenChiralOpMat_mulVec_basisSpinor]; simp

/-- Action of `\varkappa_4` on `diracDownUp` (left-handed, `-1`). -/
theorem evenChiralOpMat_two_mulVec_diracDownUp :
    evenChiralOpMat 2 *ᵥ diracDownUp = -diracDownUp := by
  rw [diracDownUp_def, evenChiralOpMat_mulVec_basisSpinor]
  have h : (Finset.univ.filter fun k : Fin 2 ↦ k = 0).card = 1 := by decide
  simp [h]

/-- Action of `\varkappa_4` on `diracUpDown` (left-handed, `-1`). -/
theorem evenChiralOpMat_two_mulVec_diracUpDown :
    evenChiralOpMat 2 *ᵥ diracUpDown = -diracUpDown := by
  rw [diracUpDown_def, evenChiralOpMat_mulVec_basisSpinor]
  have h : (Finset.univ.filter fun k : Fin 2 ↦ ¬k = 0).card = 1 := by decide
  simp [h]

/-- First spatial Dirac basis vector `\bgamma_1 = \bgamma_1^+` (spin pair `k = 1`). -/
def diracGamma1 : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ := gammaPlusMat 2 1

/-- Second spatial Dirac basis vector `\bgamma_2 = \bgamma_1^-` (spin pair `k = 1`). -/
def diracGamma2 : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ := gammaMinusMat 2 1

/-- Third spatial Dirac basis vector `\bgamma_3 = \bgamma_2^+` (boost pair `k = 0`). -/
def diracGamma3 : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ := gammaPlusMat 2 0

/-- Timelike Dirac basis vector `\bgamma_0 = i \bgamma_2^-` (boost pair `k = 0`). -/
def diracGamma0 : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ := Complex.I • gammaMinusMat 2 0

/-- First chiral Dirac vector `\bgamma_1` (spin pair `k = 1`). -/
noncomputable def diracChiral1 : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ := chiralVecMat 2 1

/-- Conjugate of first chiral Dirac vector `\bgamma_{\bar 1}` (spin pair `k = 1`). -/
noncomputable def diracChiralBar1 : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ := chiralBarVecMat 2 1

/-- Second chiral Dirac vector `\bgamma_2` (boost pair `k = 0`). -/
noncomputable def diracChiral2 : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ := chiralVecMat 2 0

/-- Conjugate of second chiral Dirac vector `\bgamma_{\bar 2}` (boost pair `k = 0`). -/
noncomputable def diracChiralBar2 : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ := chiralBarVecMat 2 0

/-- Chiral wedge bivector `\bgamma_k \wedge \bgamma_{\bar k} =
\tfrac{1}{2}(\bgamma_k \bgamma_{\bar k} - \bgamma_{\bar k} \bgamma_k)` (`k = 1` for
`\bgamma_{1\bar 1}`, `k = 0` for `\bgamma_{2\bar 2}`). -/
noncomputable def diracChiralWedge (k : Fin 2) : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ :=
  (1 / 2 : ℂ) • (chiralVecMat 2 k * chiralBarVecMat 2 k - chiralBarVecMat 2 k * chiralVecMat 2 k)

/-- Unfolding lemma for `diracGamma1`. -/
theorem diracGamma1_def : diracGamma1 = gammaPlusMat 2 1 := (rfl)

/-- Unfolding lemma for `diracGamma2`. -/
theorem diracGamma2_def : diracGamma2 = gammaMinusMat 2 1 := (rfl)

/-- Unfolding lemma for `diracGamma3`. -/
theorem diracGamma3_def : diracGamma3 = gammaPlusMat 2 0 := (rfl)

/-- Unfolding lemma for `diracGamma0`. -/
theorem diracGamma0_def : diracGamma0 = Complex.I • gammaMinusMat 2 0 := (rfl)

/-- Unfolding lemma for `diracChiral1`. -/
theorem diracChiral1_def : diracChiral1 = chiralVecMat 2 1 := (rfl)

/-- Unfolding lemma for `diracChiralBar1`. -/
theorem diracChiralBar1_def : diracChiralBar1 = chiralBarVecMat 2 1 := (rfl)

/-- Unfolding lemma for `diracChiral2`. -/
theorem diracChiral2_def : diracChiral2 = chiralVecMat 2 0 := (rfl)

/-- Unfolding lemma for `diracChiralBar2`. -/
theorem diracChiralBar2_def : diracChiralBar2 = chiralBarVecMat 2 0 := (rfl)

/-- Unfolding lemma for `diracChiralWedge`. -/
theorem diracChiralWedge_def (k : Fin 2) :
    diracChiralWedge k = (1 / 2 : ℂ) •
      (chiralVecMat 2 k * chiralBarVecMat 2 k - chiralBarVecMat 2 k * chiralVecMat 2 k) := (rfl)

/-- Entrywise evaluation of `diracGamma1`. -/
@[simp] theorem diracGamma1_apply (i j : Fin (2 ^ 2)) :
    diracGamma1 i j =
      if (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 3) ∨ (i = 2 ∧ j = 0) ∨ (i = 3 ∧ j = 1) then 1
      else 0 := by
  have hm : diracGamma1 = blockMat (0 : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ) 1 1 0 := by
    rw [diracGamma1_def]; exact gammaPlusMat_succ_last 1
  rw [hm]
  fin_cases i <;> fin_cases j <;> simp [blockMat_one_eval, Matrix.one_apply]

/-- Entrywise evaluation of `diracGamma2`. -/
@[simp] theorem diracGamma2_apply (i j : Fin (2 ^ 2)) :
    diracGamma2 i j =
      if (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 3) then -Complex.I
      else if (i = 2 ∧ j = 0) ∨ (i = 3 ∧ j = 1) then Complex.I else 0 := by
  have hm : diracGamma2 = blockMat 0 ((-Complex.I) • (1 : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ))
      (Complex.I • 1) 0 := by
    rw [diracGamma2_def]; exact gammaMinusMat_succ_last 1
  rw [hm]
  fin_cases i <;> fin_cases j <;> simp [blockMat_one_eval]

/-- Entrywise evaluation of `diracGamma3`. -/
@[simp] theorem diracGamma3_apply (i j : Fin (2 ^ 2)) :
    diracGamma3 i j =
      if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1
      else if (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then -1 else 0 := by
  have hm : diracGamma3 = blockMat (blockMat (0 : Matrix (Fin 1) (Fin 1) ℂ) 1 1 0) 0 0
      (-(blockMat (0 : Matrix (Fin 1) (Fin 1) ℂ) 1 1 0)) := by
    rw [diracGamma3_def]
    change gammaPlusMat 2 (Fin.castSucc 0) = _
    rw [gammaPlusMat_succ_castSucc]
    change liftSignedMat (-1) (gammaPlusMat 1 0) = _
    rw [liftSignedMat_def, show (0 : Fin 1) = Fin.last 0 from rfl,
      gammaPlusMat_succ_last, neg_one_smul]
  rw [hm]
  fin_cases i <;> fin_cases j <;> simp [blockMat_one_eval, blockMat_zero_eval]

/-- Entrywise evaluation of `diracGamma0`. -/
@[simp] theorem diracGamma0_apply (i j : Fin (2 ^ 2)) :
    diracGamma0 i j =
      if (i = 0 ∧ j = 1) ∨ (i = 3 ∧ j = 2) then 1
      else if (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 3) then -1 else 0 := by
  have hm : diracGamma0 = Complex.I • blockMat
      (blockMat (0 : Matrix (Fin 1) (Fin 1) ℂ) ((-Complex.I) • 1) (Complex.I • 1) 0) 0 0
      (-(blockMat (0 : Matrix (Fin 1) (Fin 1) ℂ) ((-Complex.I) • 1) (Complex.I • 1) 0)) := by
    rw [diracGamma0_def]
    change Complex.I • gammaMinusMat 2 (Fin.castSucc 0) = _
    rw [gammaMinusMat_succ_castSucc]
    change Complex.I • liftSignedMat (-1) (gammaMinusMat 1 0) = _
    rw [liftSignedMat_def, show (0 : Fin 1) = Fin.last 0 from rfl,
      gammaMinusMat_succ_last, neg_one_smul]
  rw [hm]
  fin_cases i <;> fin_cases j <;> simp [blockMat_one_eval, blockMat_zero_eval]

/-- Entrywise evaluation of `diracChiral1`. -/
@[simp] theorem diracChiral1_apply (i j : Fin (2 ^ 2)) :
    diracChiral1 i j =
      if (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 3) then (Real.sqrt 2 : ℂ) else 0 := by
  have hm : diracChiral1 =
      blockMat 0 ((Real.sqrt 2 : ℂ) • (1 : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ)) 0 0 := by
    rw [diracChiral1_def]; exact chiralVecMat_succ_last 1
  rw [hm]
  fin_cases i <;> fin_cases j <;> simp [blockMat_one_eval]

/-- Entrywise evaluation of `diracChiralBar1`. -/
@[simp] theorem diracChiralBar1_apply (i j : Fin (2 ^ 2)) :
    diracChiralBar1 i j =
      if (i = 2 ∧ j = 0) ∨ (i = 3 ∧ j = 1) then (Real.sqrt 2 : ℂ) else 0 := by
  have hm : diracChiralBar1 =
      blockMat 0 0 ((Real.sqrt 2 : ℂ) • (1 : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ)) 0 := by
    rw [diracChiralBar1_def]; exact chiralBarVecMat_succ_last 1
  rw [hm]
  fin_cases i <;> fin_cases j <;> simp [blockMat_one_eval]

/-- Entrywise evaluation of `diracChiral2`. -/
@[simp] theorem diracChiral2_apply (i j : Fin (2 ^ 2)) :
    diracChiral2 i j =
      if i = 0 ∧ j = 1 then (Real.sqrt 2 : ℂ)
      else if i = 2 ∧ j = 3 then -(Real.sqrt 2 : ℂ) else 0 := by
  have hm : diracChiral2 = blockMat
      (blockMat (0 : Matrix (Fin 1) (Fin 1) ℂ) ((Real.sqrt 2 : ℂ) • 1) 0 0) 0 0
      (-(blockMat (0 : Matrix (Fin 1) (Fin 1) ℂ) ((Real.sqrt 2 : ℂ) • 1) 0 0)) := by
    rw [diracChiral2_def]
    change chiralVecMat 2 (Fin.castSucc 0) = _
    rw [chiralVecMat_succ_castSucc]
    change liftSignedMat (-1) (chiralVecMat 1 0) = _
    rw [liftSignedMat_def, show (0 : Fin 1) = Fin.last 0 from rfl,
      chiralVecMat_succ_last, neg_one_smul]
  rw [hm]
  fin_cases i <;> fin_cases j <;> simp [blockMat_one_eval, blockMat_zero_eval]

/-- Entrywise evaluation of `diracChiralBar2`. -/
@[simp] theorem diracChiralBar2_apply (i j : Fin (2 ^ 2)) :
    diracChiralBar2 i j =
      if i = 1 ∧ j = 0 then (Real.sqrt 2 : ℂ)
      else if i = 3 ∧ j = 2 then -(Real.sqrt 2 : ℂ) else 0 := by
  have hm : diracChiralBar2 = blockMat
      (blockMat (0 : Matrix (Fin 1) (Fin 1) ℂ) 0 ((Real.sqrt 2 : ℂ) • 1) 0) 0 0
      (-(blockMat (0 : Matrix (Fin 1) (Fin 1) ℂ) 0 ((Real.sqrt 2 : ℂ) • 1) 0)) := by
    rw [diracChiralBar2_def]
    change chiralBarVecMat 2 (Fin.castSucc 0) = _
    rw [chiralBarVecMat_succ_castSucc]
    change liftSignedMat (-1) (chiralBarVecMat 1 0) = _
    rw [liftSignedMat_def, show (0 : Fin 1) = Fin.last 0 from rfl,
      chiralBarVecMat_succ_last, neg_one_smul]
  rw [hm]
  fin_cases i <;> fin_cases j <;> simp [blockMat_one_eval, blockMat_zero_eval]

/-- Entrywise evaluation of `diracChiralWedge k`. -/
@[simp] theorem diracChiralWedge_apply (k : Fin 2) (i j : Fin (2 ^ 2)) :
    diracChiralWedge k i j =
      if k = 0 then
        (if i = j then (if i = 0 ∨ i = 2 then 1 else -1) else 0)
      else
        (if i = j then (if i = 0 ∨ i = 1 then 1 else -1) else 0) := by
  rw [diracChiralWedge_def]
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, ← diracChiral1_def, ← diracChiralBar1_def,
      ← diracChiral2_def, ← diracChiralBar2_def, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

/-- Entrywise evaluation of `evenChiralOpMat 2` (`\varkappa_4`). -/
private theorem evenChiralOpMat_two_apply (i j : Fin (2 ^ 2)) :
    evenChiralOpMat 2 i j =
      if i = j then (if i = 0 ∨ i = 3 then 1 else -1) else 0 := by
  rw [evenChiralOpMat_succ, evenChiralOpMat_succ, evenChiralOpMat_zero]
  fin_cases i <;> fin_cases j <;> simp [blockMat_one_eval, blockMat_zero_eval]

/-- Entrywise evaluation of `evenSpinorMetric 2` (`\varepsilon_4`). -/
private theorem evenSpinorMetric_two_apply (i j : Fin (2 ^ 2)) :
    evenSpinorMetric 2 i j =
      if (i = 0 ∧ j = 3) ∨ (i = 1 ∧ j = 2) then 1
      else if (i = 2 ∧ j = 1) ∨ (i = 3 ∧ j = 0) then -1 else 0 := by
  rw [evenSpinorMetric_succ, evenSpinorMetric_succ, evenSpinorMetric_zero]
  fin_cases i <;> fin_cases j <;> simp [blockMat_one_eval, blockMat_zero_eval]

/-! #### Newman--Penrose Chiral Vector Correspondence -/

/-- First Newman--Penrose identity `\bgamma_+ = (\bgamma_1 + i \bgamma_2)/\sqrt{2} = \bgamma_1`. -/
theorem diracChiral1_eq_newmanPenrose :
    diracChiral1 = (1 / (Real.sqrt 2 : ℂ)) • (diracGamma1 + Complex.I • diracGamma2) := by
  rw [diracChiral1_def, chiralVecMat_def, diracGamma1_def, diracGamma2_def]

/-- Second Newman--Penrose identity
`\bgamma_- = (\bgamma_1 - i \bgamma_2)/\sqrt{2} = \bgamma_{\bar 1}`. -/
theorem diracChiralBar1_eq_newmanPenrose :
    diracChiralBar1 = (1 / (Real.sqrt 2 : ℂ)) • (diracGamma1 - Complex.I • diracGamma2) := by
  rw [diracChiralBar1_def, chiralBarVecMat_def, diracGamma1_def, diracGamma2_def]

/-- Third Newman--Penrose identity `\bgamma_v = (\bgamma_0 + \bgamma_3)/\sqrt{2} = \bgamma_2`. -/
theorem diracChiral2_eq_newmanPenrose :
    diracChiral2 = (1 / (Real.sqrt 2 : ℂ)) • (diracGamma0 + diracGamma3) := by
  rw [diracChiral2_def, chiralVecMat_def, diracGamma0_def, diracGamma3_def, add_comm]

/-- Fourth Newman--Penrose identity
`\bgamma_u = (\bgamma_0 - \bgamma_3)/\sqrt{2} = -\bgamma_{\bar 2}`. -/
theorem neg_diracChiralBar2_eq_newmanPenrose :
    -diracChiralBar2 = (1 / (Real.sqrt 2 : ℂ)) • (diracGamma0 - diracGamma3) := by
  rw [diracChiralBar2_def, chiralBarVecMat_def, diracGamma0_def, diracGamma3_def, ← smul_neg]
  congr 1; module

/-- Equivalent form `\bgamma_{\bar 2} = (\bgamma_3 - \bgamma_0)/\sqrt{2}`. -/
theorem diracChiralBar2_eq_sub :
    diracChiralBar2 = (1 / (Real.sqrt 2 : ℂ)) • (diracGamma3 - diracGamma0) := by
  rw [diracChiralBar2_def, chiralBarVecMat_def, diracGamma0_def, diracGamma3_def]

/-! #### Sixteen Dirac Spinor Outer-Product Identities
(`\label{singletR}`--`\label{quadrupletpseudodirac}`) -/

/-- Right-handed scalar singlet
`[\bepsilon_{\Downarrow\downarrow}, \bepsilon_{\Uparrow\uparrow}]\cdot =
\tfrac{1}{2}(1 + \varkappa_4)`. -/
theorem dirac_singletR :
    spinorAntiOuter (evenSpinorMetric 2) diracDownDown diracUpUp =
      (1 / 2 : ℂ) • (1 + evenChiralOpMat 2) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [spinorAntiOuter_def, rowSpinor_def, Matrix.vecMul, dotProduct,
      -evenSpinorMetric_succ, -evenChiralOpMat_succ, evenSpinorMetric_two_apply,
      evenChiralOpMat_two_apply] <;> norm_num

/-- Left-handed scalar singlet
`[\bepsilon_{\Uparrow\downarrow}, \bepsilon_{\Downarrow\uparrow}]\cdot =
\tfrac{1}{2}(1 - \varkappa_4)`. -/
theorem dirac_singletL :
    spinorAntiOuter (evenSpinorMetric 2) diracUpDown diracDownUp =
      (1 / 2 : ℂ) • (1 - evenChiralOpMat 2) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [spinorAntiOuter_def, rowSpinor_def, Matrix.vecMul, dotProduct,
      -evenSpinorMetric_succ, -evenChiralOpMat_succ, evenSpinorMetric_two_apply,
      evenChiralOpMat_two_apply] <;> norm_num

/-- Right-handed bivector 1: `\{\bepsilon_{\Uparrow\uparrow}, \bepsilon_{\Uparrow\uparrow}\}\cdot
= -\bgamma_{12}`. -/
theorem dirac_bivectorR_upUp :
    spinorSymOuter (evenSpinorMetric 2) diracUpUp diracUpUp = -(diracChiral1 * diracChiral2) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [spinorSymOuter_def, rowSpinor_def, Matrix.vecMul, dotProduct, Matrix.mul_apply,
      -evenSpinorMetric_succ, evenSpinorMetric_two_apply, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num

/-- Right-handed bivector 2:
`\{\bepsilon_{\Uparrow\uparrow}, \bepsilon_{\Downarrow\downarrow}\}\cdot =
-\tfrac{1}{2}(\bgamma_{1\bar 1} + \bgamma_{2\bar 2})`. -/
theorem dirac_bivectorR_upDown :
    spinorSymOuter (evenSpinorMetric 2) diracUpUp diracDownDown =
      -(1 / 2 : ℂ) • (diracChiralWedge 1 + diracChiralWedge 0) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [spinorSymOuter_def, rowSpinor_def, Matrix.vecMul, dotProduct,
      -evenSpinorMetric_succ, evenSpinorMetric_two_apply] <;> norm_num

/-- Right-handed bivector 3:
`\{\bepsilon_{\Downarrow\downarrow}, \bepsilon_{\Downarrow\downarrow}\}\cdot =
-\bgamma_{\bar 1 \bar 2}`. -/
theorem dirac_bivectorR_downDown :
    spinorSymOuter (evenSpinorMetric 2) diracDownDown diracDownDown =
      -(diracChiralBar1 * diracChiralBar2) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [spinorSymOuter_def, rowSpinor_def, Matrix.vecMul, dotProduct, Matrix.mul_apply,
      -evenSpinorMetric_succ, evenSpinorMetric_two_apply, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num

/-- Left-handed bivector 1:
`\{\bepsilon_{\Downarrow\uparrow}, \bepsilon_{\Downarrow\uparrow}\}\cdot =
-\bgamma_{1\bar 2}`. -/
theorem dirac_bivectorL_downUp :
    spinorSymOuter (evenSpinorMetric 2) diracDownUp diracDownUp =
      -(diracChiral1 * diracChiralBar2) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [spinorSymOuter_def, rowSpinor_def, Matrix.vecMul, dotProduct, Matrix.mul_apply,
      -evenSpinorMetric_succ, evenSpinorMetric_two_apply, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num

/-- Left-handed bivector 2:
`\{\bepsilon_{\Downarrow\uparrow}, \bepsilon_{\Uparrow\downarrow}\}\cdot =
-\tfrac{1}{2}(\bgamma_{1\bar 1} - \bgamma_{2\bar 2})`. -/
theorem dirac_bivectorL_mixed :
    spinorSymOuter (evenSpinorMetric 2) diracDownUp diracUpDown =
      -(1 / 2 : ℂ) • (diracChiralWedge 1 - diracChiralWedge 0) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [spinorSymOuter_def, rowSpinor_def, Matrix.vecMul, dotProduct,
      -evenSpinorMetric_succ, evenSpinorMetric_two_apply] <;> norm_num

/-- Left-handed bivector 3:
`\{\bepsilon_{\Uparrow\downarrow}, \bepsilon_{\Uparrow\downarrow}\}\cdot =
-\bgamma_{\bar 1 2}`. -/
theorem dirac_bivectorL_upDown :
    spinorSymOuter (evenSpinorMetric 2) diracUpDown diracUpDown =
      -(diracChiralBar1 * diracChiral2) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [spinorSymOuter_def, rowSpinor_def, Matrix.vecMul, dotProduct, Matrix.mul_apply,
      -evenSpinorMetric_succ, evenSpinorMetric_two_apply, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num

/-- Dirac vector quadruplet 1:
`\{\bepsilon_{\Uparrow\uparrow}, \bepsilon_{\Downarrow\uparrow}\}\cdot =
\tfrac{1}{\sqrt{2}} \bgamma_1`. -/
theorem dirac_quadruplet_dirac1 :
    spinorSymOuter (evenSpinorMetric 2) diracUpUp diracDownUp =
      (1 / (Real.sqrt 2 : ℂ)) • diracChiral1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [spinorSymOuter_def, rowSpinor_def, Matrix.vecMul, dotProduct,
      -evenSpinorMetric_succ, evenSpinorMetric_two_apply]

/-- Dirac vector quadruplet 2:
`\{\bepsilon_{\Downarrow\downarrow}, \bepsilon_{\Uparrow\downarrow}\}\cdot =
-\tfrac{1}{\sqrt{2}} \bgamma_{\bar 1}`. -/
theorem dirac_quadruplet_diracBar1 :
    spinorSymOuter (evenSpinorMetric 2) diracDownDown diracUpDown =
      -(1 / (Real.sqrt 2 : ℂ)) • diracChiralBar1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [spinorSymOuter_def, rowSpinor_def, Matrix.vecMul, dotProduct,
      -evenSpinorMetric_succ, evenSpinorMetric_two_apply]

/-- Dirac vector quadruplet 3:
`\{\bepsilon_{\Uparrow\uparrow}, \bepsilon_{\Uparrow\downarrow}\}\cdot =
-\tfrac{1}{\sqrt{2}} \bgamma_2`. -/
theorem dirac_quadruplet_dirac2 :
    spinorSymOuter (evenSpinorMetric 2) diracUpUp diracUpDown =
      -(1 / (Real.sqrt 2 : ℂ)) • diracChiral2 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [spinorSymOuter_def, rowSpinor_def, Matrix.vecMul, dotProduct,
      -evenSpinorMetric_succ, evenSpinorMetric_two_apply]

/-- Dirac vector quadruplet 4:
`\{\bepsilon_{\Downarrow\downarrow}, \bepsilon_{\Downarrow\uparrow}\}\cdot =
-\tfrac{1}{\sqrt{2}} \bgamma_{\bar 2}`. -/
theorem dirac_quadruplet_diracBar2 :
    spinorSymOuter (evenSpinorMetric 2) diracDownDown diracDownUp =
      -(1 / (Real.sqrt 2 : ℂ)) • diracChiralBar2 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [spinorSymOuter_def, rowSpinor_def, Matrix.vecMul, dotProduct,
      -evenSpinorMetric_succ, evenSpinorMetric_two_apply]

/-- Dirac pseudovector quadruplet 1:
`[\bepsilon_{\Uparrow\uparrow}, \bepsilon_{\Downarrow\uparrow}]\cdot =
\tfrac{1}{\sqrt{2}} \varkappa_4 \bgamma_1`. -/
theorem dirac_quadruplet_pseudo1 :
    spinorAntiOuter (evenSpinorMetric 2) diracUpUp diracDownUp =
      (1 / (Real.sqrt 2 : ℂ)) • (evenChiralOpMat 2 * diracChiral1) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [spinorAntiOuter_def, rowSpinor_def, Matrix.vecMul, dotProduct, Matrix.mul_apply,
      -evenSpinorMetric_succ, -evenChiralOpMat_succ, evenSpinorMetric_two_apply,
      evenChiralOpMat_two_apply]

/-- Dirac pseudovector quadruplet 2:
`[\bepsilon_{\Downarrow\downarrow}, \bepsilon_{\Uparrow\downarrow}]\cdot =
-\tfrac{1}{\sqrt{2}} \varkappa_4 \bgamma_{\bar 1}`. -/
theorem dirac_quadruplet_pseudoBar1 :
    spinorAntiOuter (evenSpinorMetric 2) diracDownDown diracUpDown =
      -(1 / (Real.sqrt 2 : ℂ)) • (evenChiralOpMat 2 * diracChiralBar1) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [spinorAntiOuter_def, rowSpinor_def, Matrix.vecMul, dotProduct, Matrix.mul_apply,
      -evenSpinorMetric_succ, -evenChiralOpMat_succ, evenSpinorMetric_two_apply,
      evenChiralOpMat_two_apply]

/-- Dirac pseudovector quadruplet 3:
`[\bepsilon_{\Uparrow\uparrow}, \bepsilon_{\Uparrow\downarrow}]\cdot =
-\tfrac{1}{\sqrt{2}} \varkappa_4 \bgamma_2`. -/
theorem dirac_quadruplet_pseudo2 :
    spinorAntiOuter (evenSpinorMetric 2) diracUpUp diracUpDown =
      -(1 / (Real.sqrt 2 : ℂ)) • (evenChiralOpMat 2 * diracChiral2) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [spinorAntiOuter_def, rowSpinor_def, Matrix.vecMul, dotProduct, Matrix.mul_apply,
      -evenSpinorMetric_succ, -evenChiralOpMat_succ, evenSpinorMetric_two_apply,
      evenChiralOpMat_two_apply]

/-- Dirac pseudovector quadruplet 4:
`[\bepsilon_{\Downarrow\downarrow}, \bepsilon_{\Downarrow\uparrow}]\cdot =
-\tfrac{1}{\sqrt{2}} \varkappa_4 \bgamma_{\bar 2}`. -/
theorem dirac_quadruplet_pseudoBar2 :
    spinorAntiOuter (evenSpinorMetric 2) diracDownDown diracDownUp =
      -(1 / (Real.sqrt 2 : ℂ)) • (evenChiralOpMat 2 * diracChiralBar2) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [spinorAntiOuter_def, rowSpinor_def, Matrix.vecMul, dotProduct, Matrix.mul_apply,
      -evenSpinorMetric_succ, -evenChiralOpMat_succ, evenSpinorMetric_two_apply,
      evenChiralOpMat_two_apply]

/-! #### Dirac Conjugation Operator and `Cl(3, 1)` Representation -/

/-- Timelike conjugation factor `\bGamma = -i \bgamma_0`. -/
def diracBigGamma : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ := (-Complex.I) • diracGamma0

/-- Unfolding lemma for `diracBigGamma`. -/
theorem diracBigGamma_def : diracBigGamma = (-Complex.I) • diracGamma0 := (rfl)

/-- `\bGamma` coincides with `gammaMinusMat 2 0`. -/
theorem diracBigGamma_eq_gammaMinusMat : diracBigGamma = gammaMinusMat 2 0 := by
  rw [diracBigGamma_def, diracGamma0_def, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]

/-- Entrywise evaluation of `diracBigGamma`. -/
@[simp] theorem diracBigGamma_apply (i j : Fin (2 ^ 2)) :
    diracBigGamma i j =
      if (i = 0 ∧ j = 1) ∨ (i = 3 ∧ j = 2) then -Complex.I
      else if (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 3) then Complex.I else 0 := by
  rw [diracBigGamma_def]
  fin_cases i <;> fin_cases j <;> simp

/-- `\bGamma^2 = 1`. -/
theorem diracBigGamma_mul_self : diracBigGamma * diracBigGamma = 1 := by
  rw [diracBigGamma_eq_gammaMinusMat, gammaMinusMat_mul_self]

/-- `\bGamma` is Hermitian. -/
theorem diracBigGamma_isHermitian : diracBigGamma.IsHermitian := by
  rw [diracBigGamma_eq_gammaMinusMat]
  exact gammaMinusMat_isHermitian 2 0

/-- Dirac conjugation operator `C = \varepsilon_4 \bGamma^\top`. -/
def diracConjOp : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ :=
  evenSpinorMetric 2 * diracBigGammaᵀ

/-- Unfolding lemma for `diracConjOp`. -/
theorem diracConjOp_def : diracConjOp = evenSpinorMetric 2 * diracBigGammaᵀ := (rfl)

/-- Entrywise evaluation of `diracConjOp`. -/
@[simp] theorem diracConjOp_apply (i j : Fin (2 ^ 2)) :
    diracConjOp i j =
      if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then Complex.I
      else if (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) then -Complex.I else 0 := by
  rw [diracConjOp_def]
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, blockMat_one_eval, blockMat_zero_eval]

/-- Symmetry `C^\top = C` of the Dirac conjugation operator. -/
theorem diracConjOp_transpose : diracConjOpᵀ = diracConjOp := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Double-conjugation identity `C C^\ast = 1` ensuring `\conj{\conj{\psi}} = \psi`. -/
theorem diracConjOp_mul_conj : diracConjOp * diracConjOp.map (starRingEnd ℂ) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

/-- Unitarity `C^\dagger C = 1` of the Dirac conjugation operator. -/
theorem diracConjOp_conjTranspose_mul : diracConjOpᴴ * diracConjOp = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

/-- Unitarity `C C^\dagger = 1` of the Dirac conjugation operator. -/
theorem diracConjOp_mul_conjTranspose : diracConjOp * diracConjOpᴴ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

/-- Real linear map sending `Fin 4 → ℝ` to the Dirac gamma combination
`v 0 \bgamma_1 + v 1 \bgamma_2 + v 2 \bgamma_3 + v 3 \bgamma_0`. -/
def diracVecLinear : (Fin 4 → ℝ) →ₗ[ℝ] Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ where
  toFun v := (v 0 : ℂ) • diracGamma1 + (v 1 : ℂ) • diracGamma2 +
    (v 2 : ℂ) • diracGamma3 + (v 3 : ℂ) • diracGamma0
  map_add' u v := by
    simp only [Pi.add_apply, Complex.ofReal_add, add_smul]; module
  map_smul' r v := by
    simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, RingHom.id_apply]
    rw [← algebraMap_smul ℂ r]; simp only [Complex.coe_algebraMap, smul_add, smul_smul]

/-- Unfolding lemma for `diracVecLinear`. -/
theorem diracVecLinear_def (v : Fin 4 → ℝ) :
    diracVecLinear v = (v 0 : ℂ) • diracGamma1 + (v 1 : ℂ) • diracGamma2 +
      (v 2 : ℂ) • diracGamma3 + (v 3 : ℂ) • diracGamma0 := (rfl)

/-- Entrywise evaluation of `diracVecLinear`. -/
@[simp] theorem diracVecLinear_apply (v : Fin 4 → ℝ) (i j : Fin (2 ^ 2)) :
    diracVecLinear v i j =
      ((v 0 : ℂ) • diracGamma1 + (v 1 : ℂ) • diracGamma2 +
        (v 2 : ℂ) • diracGamma3 + (v 3 : ℂ) • diracGamma0) i j := (rfl)

/-- Clifford squaring identity `diracVecLinear v ^ 2 = Q_{3,1}(v) • 1`. -/
theorem diracVecLinear_mul_self (v : Fin 4 → ℝ) :
    diracVecLinear v * diracVecLinear v =
      algebraMap ℝ (Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ)
        (TauCeti.realCliffordForm 3 1 v) := by
  rw [diracVecLinear_def, Algebra.algebraMap_eq_smul_one,
    ← algebraMap_smul ℂ (TauCeti.realCliffordForm 3 1 v),
    Complex.coe_algebraMap, TauCeti.realCliffordForm_apply, Fin.sum_univ_four]
  have hw0 : TauCeti.realCliffordWeight 3 1 0 = 1 := TauCeti.realCliffordWeight_of_lt (by decide)
  have hw1 : TauCeti.realCliffordWeight 3 1 1 = 1 := TauCeti.realCliffordWeight_of_lt (by decide)
  have hw2 : TauCeti.realCliffordWeight 3 1 2 = 1 := TauCeti.realCliffordWeight_of_lt (by decide)
  have hw3 : TauCeti.realCliffordWeight 3 1 3 = -1 := TauCeti.realCliffordWeight_of_le (by decide)
  rw [hw0, hw1, hw2, hw3]
  ext i j
  simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, diracGamma1_apply, diracGamma2_apply, diracGamma3_apply, diracGamma0_apply]
  rw [sum_fin_pow_two_two]
  fin_cases i <;> fin_cases j <;> simp <;> ring_nf
  all_goals rw [Complex.I_sq]; ring

/-- Real Clifford algebra representation of `Cl(3, 1)` onto the paper's `4 × 4` Dirac matrices. -/
noncomputable def diracRealRepHom :
    CliffordAlgebra (TauCeti.realCliffordForm 3 1) →ₐ[ℝ]
      Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ :=
  CliffordAlgebra.lift (TauCeti.realCliffordForm 3 1) ⟨diracVecLinear, diracVecLinear_mul_self⟩

/-- Unfolding lemma for `diracRealRepHom`. -/
theorem diracRealRepHom_def :
    diracRealRepHom = CliffordAlgebra.lift (TauCeti.realCliffordForm 3 1)
      ⟨diracVecLinear, diracVecLinear_mul_self⟩ := (rfl)

/-- Evaluation of `diracRealRepHom` on Clifford vectors. -/
@[simp] theorem diracRealRepHom_ι (v : Fin 4 → ℝ) :
    diracRealRepHom (CliffordAlgebra.ι (TauCeti.realCliffordForm 3 1) v) =
      diracVecLinear v := by
  rw [diracRealRepHom_def, CliffordAlgebra.lift_ι_apply]

/-- Reality of all four Dirac basis vectors under `diracConjOp`: `C \bgamma_m^\ast = \bgamma_m
C`, lifted to all `x \in Cl(3, 1)` and hence all `Spin(3, 1)` rotors. -/
theorem diracConjOp_mul_diracRealRepHom_conj (x : CliffordAlgebra (TauCeti.realCliffordForm 3 1)) :
    diracConjOp * (diracRealRepHom x).map (starRingEnd ℂ) = diracRealRepHom x * diracConjOp := by
  have hgen : ∀ a : Fin 4, diracConjOp * (diracRealRepHom (CliffordAlgebra.ι _
      (Pi.single a 1))).map (starRingEnd ℂ) =
      diracRealRepHom (CliffordAlgebra.ι _ (Pi.single a 1)) * diracConjOp := fun a ↦ by
    rw [diracRealRepHom_ι, diracVecLinear_def]
    rcases (by fin_cases a <;> simp : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3) with
      rfl | rfl | rfl | rfl <;>
      ext i j <;> fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
  induction x using CliffordAlgebra.induction with
  | algebraMap r =>
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one,
      ← algebraMap_smul ℂ r, Complex.coe_algebraMap]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply] <;> ring
  | ι v =>
    have hv : v = ∑ a : Fin 4, v a • Pi.single a 1 := by
      ext i; simp [Pi.single_apply]
    conv_lhs => rw [hv]
    conv_rhs => rw [hv]
    simp only [map_sum, map_smul, diracRealRepHom_ι]
    have hsm : ∀ (r : ℝ) (M : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ),
        r • M = (r : ℂ) • M := fun r M ↦ by
      rw [← algebraMap_smul ℂ r, Complex.coe_algebraMap]
    simp_rw [hsm]
    have hadd : ∀ (A B : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ),
        (A + B).map (starRingEnd ℂ) = A.map (starRingEnd ℂ) + B.map (starRingEnd ℂ) := by
      intro A B; ext i j; simp
    have hsc : ∀ (c : ℝ) (A : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ),
        ((c : ℂ) • A).map (starRingEnd ℂ) = (c : ℂ) • A.map (starRingEnd ℂ) := by
      intro c A; ext i j; simp
    simp only [Fin.sum_univ_four, hadd, hsc, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_smul, Matrix.smul_mul]
    have h0 := hgen 0; have h1 := hgen 1; have h2 := hgen 2; have h3 := hgen 3
    simp only [diracRealRepHom_ι] at h0 h1 h2 h3
    rw [h0, h1, h2, h3]
  | add x y hx hy =>
    have hadd : ∀ (A B : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ),
        (A + B).map (starRingEnd ℂ) = A.map (starRingEnd ℂ) + B.map (starRingEnd ℂ) := by
      intro A B; ext i j; simp
    rw [map_add, hadd, Matrix.mul_add, Matrix.add_mul, hx, hy]
  | mul x y hx hy =>
    have hmul : ∀ (A B : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ),
        (A * B).map (starRingEnd ℂ) = A.map (starRingEnd ℂ) * B.map (starRingEnd ℂ) := by
      intro A B
      change ((starRingEnd ℂ).mapMatrix (A * B)) = _
      rw [map_mul]; rfl
    rw [map_mul, hmul, ← Matrix.mul_assoc, hx, Matrix.mul_assoc, hy, ← Matrix.mul_assoc]

/-! #### Unitary Bridge to `TauCeti.diracGamma`, `TauCeti.diracChirality`, and
`TauCeti.diracClifford` -/

/-- Unitary change-of-basis matrix `U : Fin (2 ^ 2) × (Fin 2 ⊕ Fin 2) → ℂ` intertwining the
paper's Dirac spinor basis with `TauCeti`'s Weyl basis (`ℂ² ⊕ ℂ²`):
`.inl 0 ↦ e_0`, `.inl 1 ↦ -e_3`, `.inr 0 ↦ -i e_1`, `.inr 1 ↦ i e_2`. -/
def diracIntertwiner : Matrix (Fin (2 ^ 2)) (Fin 2 ⊕ Fin 2) ℂ :=
  Matrix.of fun i j ↦ match j with
    | .inl k => if k = 0 then diracUpUp i else -diracDownDown i
    | .inr k => if k = 0 then ((-Complex.I) • diracDownUp) i else (Complex.I • diracUpDown) i

/-- Unfolding lemma for `diracIntertwiner`. -/
theorem diracIntertwiner_def :
    diracIntertwiner = Matrix.of fun i j ↦ match j with
      | .inl k => if k = 0 then diracUpUp i else -diracDownDown i
      | .inr k => if k = 0 then ((-Complex.I) • diracDownUp) i else (Complex.I • diracUpDown) i :=
  (rfl)

/-- Entrywise evaluation of `diracIntertwiner`. -/
@[simp] theorem diracIntertwiner_apply (i : Fin (2 ^ 2)) (j : Fin 2 ⊕ Fin 2) :
    diracIntertwiner i j = match j with
      | .inl k => if k = 0 then (if i = 0 then 1 else 0) else (if i = 3 then -1 else 0)
      | .inr k =>
        if k = 0 then (if i = 1 then -Complex.I else 0) else (if i = 2 then Complex.I else 0) := by
  rw [diracIntertwiner_def]
  rcases j with k | k <;> fin_cases k <;> simp; split_ifs <;> simp

/-- Left unitarity `Uᴴ U = 1` of `diracIntertwiner`. -/
theorem diracIntertwiner_conjTranspose_mul :
    diracIntertwinerᴴ * diracIntertwiner = 1 := by
  ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply]

/-- Right unitarity `U Uᴴ = 1` of `diracIntertwiner`. -/
theorem diracIntertwiner_mul_conjTranspose :
    diracIntertwiner * diracIntertwinerᴴ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two]

/-- Intertwining of `\bgamma_0` with `TauCeti.diracGamma 0`: `Uᴴ (i \bgamma_0) U = \Gamma^0`. -/
theorem diracIntertwiner_diracGamma0 :
    diracIntertwinerᴴ * (Complex.I • diracGamma0) * diracIntertwiner = TauCeti.diracGamma 0 := by
  rw [TauCeti.diracGamma_zero]
  ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply]

/-- Intertwining of `\bgamma_3` with `TauCeti.diracGamma 1`: `Uᴴ (i \bgamma_3) U = -\Gamma^1`. -/
theorem diracIntertwiner_diracGamma3 :
    diracIntertwinerᴴ * (Complex.I • diracGamma3) * diracIntertwiner = -(TauCeti.diracGamma 1) := by
  rw [TauCeti.diracGamma_one]
  ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply]

/-- Intertwining of `\bgamma_1` with `TauCeti.diracGamma 2`: `Uᴴ (i \bgamma_1) U = \Gamma^2`. -/
theorem diracIntertwiner_diracGamma1 :
    diracIntertwinerᴴ * (Complex.I • diracGamma1) * diracIntertwiner = TauCeti.diracGamma 2 := by
  rw [TauCeti.diracGamma_two]
  ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply]

/-- Intertwining of `\bgamma_2` with `TauCeti.diracGamma 3`: `Uᴴ (i \bgamma_2) U = \Gamma^3`. -/
theorem diracIntertwiner_diracGamma2 :
    diracIntertwinerᴴ * (Complex.I • diracGamma2) * diracIntertwiner = TauCeti.diracGamma 3 := by
  rw [TauCeti.diracGamma_three]
  ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply]

/-- Intertwining of `\varkappa_4` with `TauCeti.diracChirality`:
`Uᴴ \varkappa_4 U = \Gamma^5`. -/
theorem diracIntertwiner_diracChirality :
    diracIntertwinerᴴ * evenChiralOpMat 2 * diracIntertwiner = TauCeti.diracChirality := by
  rw [TauCeti.diracChirality_eq]
  ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, -evenChiralOpMat_succ, evenChiralOpMat_two_apply]

/-- Spatial frame isometry of `TauCeti.realCliffordForm 3 1` aligning `diracRealRepHom` with
`TauCeti.diracClifford`. -/
def diracNativePerm :
    (TauCeti.realCliffordForm 3 1).IsometryEquiv (TauCeti.realCliffordForm 3 1) where
  toFun x := fun i ↦ if i = 0 then -(x 1) else if i = 1 then x 0 else x i
  invFun v := fun i ↦ if i = 0 then v 1 else if i = 1 then -(v 0) else v i
  map_add' x y := by
    ext i; fin_cases i <;> simp [add_comm]
  map_smul' r x := by
    ext i; fin_cases i <;> simp
  left_inv x := by
    ext i; fin_cases i <;> simp
  right_inv v := by
    ext i; fin_cases i <;> simp
  map_app' x := by
    rw [TauCeti.realCliffordForm_apply, TauCeti.realCliffordForm_apply,
      Fin.sum_univ_four, Fin.sum_univ_four]
    have hw0 : TauCeti.realCliffordWeight 3 1 0 = 1 := TauCeti.realCliffordWeight_of_lt (by decide)
    have hw1 : TauCeti.realCliffordWeight 3 1 1 = 1 := TauCeti.realCliffordWeight_of_lt (by decide)
    have hw2 : TauCeti.realCliffordWeight 3 1 2 = 1 := TauCeti.realCliffordWeight_of_lt (by decide)
    have hw3 : TauCeti.realCliffordWeight 3 1 3 = -1 := TauCeti.realCliffordWeight_of_le (by decide)
    rw [hw0, hw1, hw2, hw3]
    simp; ring

/-- Unfolding lemma for `diracNativePerm`. -/
theorem diracNativePerm_def (x : Fin 4 → ℝ) :
    diracNativePerm x = fun i ↦ if i = 0 then -(x 1) else if i = 1 then x 0 else x i := (rfl)

/-- Coordinate evaluation of `diracNativePerm`. -/
@[simp] theorem diracNativePerm_apply (x : Fin 4 → ℝ) (i : Fin 4) :
    diracNativePerm x i = if i = 0 then -(x 1) else if i = 1 then x 0 else x i := (rfl)

/-- Full Clifford-algebra intertwiner: conjugating `diracRealRepHom x` by `diracIntertwiner`
reproduces `TauCeti.diracClifford` composed with `diracNativePerm`. -/
theorem diracIntertwiner_diracRealRepHom (x : CliffordAlgebra (TauCeti.realCliffordForm 3 1)) :
    diracIntertwinerᴴ * diracRealRepHom x * diracIntertwiner =
      TauCeti.diracClifford (CliffordAlgebra.map diracNativePerm.toIsometry x) := by
  have hgen : ∀ a : Fin 4, diracIntertwinerᴴ *
      diracRealRepHom (CliffordAlgebra.ι _ (Pi.single a 1)) * diracIntertwiner =
      TauCeti.diracClifford (CliffordAlgebra.map diracNativePerm.toIsometry
        (CliffordAlgebra.ι _ (Pi.single a 1))) := fun a ↦ by
    rw [diracRealRepHom_ι, CliffordAlgebra.map_apply_ι,
      QuadraticMap.IsometryEquiv.toIsometry_apply, TauCeti.diracClifford_ι]
    have h0 : TauCeti.diracVector (Pi.single 0 1) = -(TauCeti.diracGamma 3) := by
      have h : (Pi.single 0 1 : Fin 4 → ℝ) = TauCeti.timeFirstToNative (Pi.single 3 1) := by
        ext i; fin_cases i <;> simp
      rw [h, TauCeti.diracGamma_def, TauCeti.realCliffordWeight_of_le (by decide),
        neg_one_smul, neg_neg]
    have h1 : TauCeti.diracVector (Pi.single 1 1) = TauCeti.diracGamma 2 := by
      have h : (Pi.single 1 1 : Fin 4 → ℝ) = TauCeti.timeFirstToNative (-Pi.single 2 1) := by
        ext i; fin_cases i <;> simp
      rw [h, map_neg, map_neg, TauCeti.diracGamma_def, TauCeti.realCliffordWeight_of_le (by decide),
        neg_one_smul]
    have h2 : TauCeti.diracVector (Pi.single 2 1) = -(TauCeti.diracGamma 1) := by
      have h : (Pi.single 2 1 : Fin 4 → ℝ) = TauCeti.timeFirstToNative (Pi.single 1 1) := by
        ext i; fin_cases i <;> simp
      rw [h, TauCeti.diracGamma_def, TauCeti.realCliffordWeight_of_le (by decide),
        neg_one_smul, neg_neg]
    have h3 : TauCeti.diracVector (Pi.single 3 1) = TauCeti.diracGamma 0 := by
      have h : (Pi.single 3 1 : Fin 4 → ℝ) = TauCeti.timeFirstToNative (Pi.single 0 1) := by
        ext i; fin_cases i <;> simp
      rw [h, TauCeti.diracGamma_def, TauCeti.realCliffordWeight_of_lt (by decide), one_smul]
    have hsm : ∀ (M : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ),
        diracIntertwinerᴴ * M * diracIntertwiner =
          (-Complex.I) • (diracIntertwinerᴴ * (Complex.I • M) * diracIntertwiner) := fun M ↦ by
      rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
    rcases (by fin_cases a <;> simp : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3) with
      rfl | rfl | rfl | rfl
    · have hp : diracNativePerm (Pi.single 0 1) = Pi.single 1 1 := by
        ext i; fin_cases i <;> simp
      have hv : diracVecLinear (Pi.single 0 1) = diracGamma1 := by
        rw [diracVecLinear_def]; simp
      rw [hp, h1, hv, hsm diracGamma1, diracIntertwiner_diracGamma1]
    · have hp : diracNativePerm (Pi.single 1 1) = -Pi.single 0 1 := by
        ext i; fin_cases i <;> simp
      have hv : diracVecLinear (Pi.single 1 1) = diracGamma2 := by
        rw [diracVecLinear_def]; simp
      rw [hp, map_neg, h0, neg_neg, hv, hsm diracGamma2, diracIntertwiner_diracGamma2]
    · have hp : diracNativePerm (Pi.single 2 1) = Pi.single 2 1 := by
        ext i; fin_cases i <;> simp
      have hv : diracVecLinear (Pi.single 2 1) = diracGamma3 := by
        rw [diracVecLinear_def]; simp
      rw [hp, h2, hv, hsm diracGamma3, diracIntertwiner_diracGamma3]
    · have hp : diracNativePerm (Pi.single 3 1) = Pi.single 3 1 := by
        ext i; fin_cases i <;> simp
      have hv : diracVecLinear (Pi.single 3 1) = diracGamma0 := by
        rw [diracVecLinear_def]; simp
      rw [hp, h3, hv, hsm diracGamma0, diracIntertwiner_diracGamma0]
  induction x using CliffordAlgebra.induction with
  | algebraMap r =>
    rw [AlgHom.commutes, AlgHom.commutes, AlgHom.commutes, Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      diracIntertwiner_conjTranspose_mul]
  | ι v =>
    have hv : v = ∑ a : Fin 4, v a • Pi.single a 1 := by
      ext i; simp [Pi.single_apply]
    conv_lhs => rw [hv]
    conv_rhs => rw [hv]
    simp only [map_sum, map_smul]
    rw [Matrix.mul_sum, Matrix.sum_mul]
    have hsmL : ∀ (r : ℝ) (M : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ),
        diracIntertwinerᴴ * (r • M) * diracIntertwiner =
          r • (diracIntertwinerᴴ * M * diracIntertwiner) := fun r M ↦ by
      rw [← algebraMap_smul ℂ r, Matrix.mul_smul, Matrix.smul_mul, algebraMap_smul]
    simp_rw [hsmL]
    exact Finset.sum_congr rfl fun a _ ↦ congrArg (v a • ·) (hgen a)
  | add x y hx hy =>
    simp only [map_add, Matrix.mul_add, Matrix.add_mul, hx, hy]
  | mul x y hx hy =>
    simp only [map_mul]
    calc diracIntertwinerᴴ * (diracRealRepHom x * diracRealRepHom y) * diracIntertwiner
        = diracIntertwinerᴴ * (diracRealRepHom x *
            ((diracIntertwiner * diracIntertwinerᴴ) * diracRealRepHom y)) * diracIntertwiner := by
          rw [diracIntertwiner_mul_conjTranspose, Matrix.one_mul]
      _ = (diracIntertwinerᴴ * diracRealRepHom x * diracIntertwiner) *
            (diracIntertwinerᴴ * diracRealRepHom y * diracIntertwiner) := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hx, hy]

end Papers.arxiv_2212_11998
