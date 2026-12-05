module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. R. Filimoshina, D. S. Shirokov, "On
   generalization of Lipschitz groups and spin groups", arXiv:2205.06045,
   https://arxiv.org/abs/2205.06045, DOI: https://doi.org/10.1002/mma.8530. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.CliffordAlgebra.Grade
public import Mathlib.Analysis.Complex.Basic
public import TauCeti.LinearAlgebra.QuadraticForm.Diagonal.Basic

import Mathlib.LinearAlgebra.QuadraticForm.IsometryEquiv
import TauCeti.LinearAlgebra.CliffordAlgebra.Center
import TauCeti.LinearAlgebra.CliffordAlgebra.Dimension
import TauCeti.LinearAlgebra.CliffordAlgebra.Grading
import TauCeti.LinearAlgebra.CliffordAlgebra.OrthogonalBasis
import TauCeti.LinearAlgebra.CliffordAlgebra.VolumeElement.Basic
import TauCeti.LinearAlgebra.QuadraticForm.OrthogonalBasis

/-!
# Complex Clifford Forms, Quaternion-Type Subspaces, and Grade Pairs

This module defines the complex Clifford quadratic form `complexCliffordForm n`, the
quaternion-type subspaces `quatSubspace Q k` (`k : ZMod 4`) and their projections `quatProj Q k`,
their internal direct-sum decomposition, their identification with fixed-grade sums, and grade
pairs `gradePair Q k l` (`C^k ⊕ C^l`).

## Main declarations

* `Papers.arxiv_2205_06045.complexCliffordForm`: the standard complex quadratic form on `ℂⁿ`.
* `Papers.arxiv_2205_06045.quatSubspace` and `quatProj`: quaternion-type subspaces
  `C^{\overline{k}}` and their projections.
* `Papers.arxiv_2205_06045.isInternal_quatSubspace`: internal direct-sum decomposition over
  `ZMod 4`.
* `Papers.arxiv_2205_06045.quatSubspace_eq_iSup_gradeSubmodule`: description as sums of grades
  `j ≡ k (mod 4)`.
* `Papers.arxiv_2205_06045.gradePair`: direct sum `C^k ⊕ C^l` of two fixed-grade subspaces.

## Source correspondence

Corresponds to Equations `(\ref{gener})`, `(\ref{qtdef})`, and `(\ref{center})` in
`wileyNJD-Doc.tex` (Section 1).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2205_06045

open CliffordAlgebra Module

/-! ### Complex Clifford quadratic form -/

section QuadraticForms

/-- The standard nondegenerate complex quadratic form `∑ i, v i ^ 2` on `Fin n → ℂ`
corresponding to the complex geometric algebra `Cℓ(ℂⁿ)`. -/
def complexCliffordForm (n : ℕ) : QuadraticForm ℂ (Fin n → ℂ) :=
  QuadraticMap.weightedSumSquares ℂ (1 : Fin n → ℂ)

private theorem complexCliffordForm_def_aux (n : ℕ) :
    complexCliffordForm n = QuadraticMap.weightedSumSquares ℂ (1 : Fin n → ℂ) :=
  rfl

theorem complexCliffordForm_def (n : ℕ) :
    complexCliffordForm n = QuadraticMap.weightedSumSquares ℂ (1 : Fin n → ℂ) :=
  complexCliffordForm_def_aux n

theorem complexCliffordForm_apply (n : ℕ) (v : Fin n → ℂ) :
    complexCliffordForm n v = ∑ i : Fin n, v i * v i := by
  rw [complexCliffordForm_def, QuadraticMap.weightedSumSquares_apply]
  simp only [Pi.one_apply, smul_eq_mul, one_mul]

/-- The standard complex Clifford quadratic form is nondegenerate. -/
theorem nondegenerate_complexCliffordForm (n : ℕ) : (complexCliffordForm n).Nondegenerate := by
  rw [complexCliffordForm_def]
  exact QuadraticMap.nondegenerate_weightedSumSquares fun _ ↦ isRegular_one

@[simp]
theorem complexCliffordForm_apply_single (n : ℕ) (i : Fin n) (z : ℂ) :
    complexCliffordForm n (Pi.single i z) = z ^ 2 := by
  rw [complexCliffordForm_apply, Finset.sum_eq_single i]
  · simp [pow_two]
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp

/-- Distinct standard basis vectors are orthogonal for `complexCliffordForm n`. -/
theorem isOrtho_complexCliffordForm_single {n : ℕ} {i j : Fin n} (hij : i ≠ j) (x y : ℂ) :
    (complexCliffordForm n).IsOrtho (Pi.single i x) (Pi.single j y) := by
  rw [QuadraticMap.isOrtho_def, complexCliffordForm_apply_single, complexCliffordForm_apply_single,
    complexCliffordForm_apply]
  have hsingle (k : Fin n) :
      ((Pi.single i x + Pi.single j y : Fin n → ℂ) k) *
          ((Pi.single i x + Pi.single j y : Fin n → ℂ) k) =
        (if k = i then x ^ 2 else 0) + (if k = j then y ^ 2 else 0) := by
    simp only [Pi.add_apply, Pi.single_apply]
    by_cases hki : k = i <;> by_cases hkj : k = j
    · exact False.elim (hij (hki.symm.trans hkj))
    · subst hki; simp [hij, pow_two]
    · subst hkj; simp [hij.symm, pow_two]
    · simp [hki, hkj]
  simp_rw [hsingle, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The standard basis of `Fin n → ℂ` is orthogonal for `QuadraticMap.associated` of
`complexCliffordForm n`. -/
theorem isOrthoᵢ_associated_complexCliffordForm (n : ℕ) :
    (QuadraticMap.associated (complexCliffordForm n)).IsOrthoᵢ (Pi.basisFun ℂ (Fin n)) := by
  intro i j hij
  exact QuadraticMap.associated_isOrtho.mpr
    (by simpa only [Pi.basisFun_apply] using isOrtho_complexCliffordForm_single hij 1 1)

end QuadraticForms

/-! ### Quaternion-type subspaces and grade pairs -/

section Subspaces

open scoped DirectSum

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] (Q : QuadraticForm R M)

/-- The quaternion-type subspace `C^{\overline{k}}` (`k : ZMod 4`) characterized by the
eigenvalues of the grade involution and reversion. -/
def quatSubspace (k : ZMod 4) : Submodule R (CliffordAlgebra Q) where
  carrier := {U | involute U = (-1 : R) ^ k.val • U ∧
    reverse U = (-1 : R) ^ (k.val.choose 2) • U}
  add_mem' {a b} ha hb := by
    refine ⟨?_, ?_⟩
    · rw [map_add, ha.1, hb.1, smul_add]
    · rw [map_add, ha.2, hb.2, smul_add]
  zero_mem' := by simp
  smul_mem' c {a} ha := by
    refine ⟨?_, ?_⟩
    · rw [map_smul, ha.1, smul_comm]
    · rw [map_smul, ha.2, smul_comm]

private theorem mem_quatSubspace_iff_aux {k : ZMod 4} {x : CliffordAlgebra Q} :
    x ∈ quatSubspace Q k ↔ involute x = (-1 : R) ^ k.val • x ∧
      reverse x = (-1 : R) ^ (k.val.choose 2) • x :=
  Iff.rfl

variable {Q} in
theorem mem_quatSubspace_iff {k : ZMod 4} {x : CliffordAlgebra Q} :
    x ∈ quatSubspace Q k ↔ involute x = (-1 : R) ^ k.val • x ∧
      reverse x = (-1 : R) ^ (k.val.choose 2) • x :=
  mem_quatSubspace_iff_aux Q

variable {Q} in
@[simp]
theorem mem_quatSubspace_zero_iff {x : CliffordAlgebra Q} :
    x ∈ quatSubspace Q 0 ↔ involute x = x ∧ reverse x = x := by
  simp [mem_quatSubspace_iff]

variable {Q} in
@[simp]
theorem mem_quatSubspace_one_iff {x : CliffordAlgebra Q} :
    x ∈ quatSubspace Q 1 ↔ involute x = -x ∧ reverse x = x := by
  simp [mem_quatSubspace_iff, show (1 : ZMod 4).val = 1 from rfl]

variable {Q} in
@[simp]
theorem mem_quatSubspace_two_iff {x : CliffordAlgebra Q} :
    x ∈ quatSubspace Q 2 ↔ involute x = x ∧ reverse x = -x := by
  simp [mem_quatSubspace_iff, show (2 : ZMod 4).val = 2 from rfl]

variable {Q} in
@[simp]
theorem mem_quatSubspace_three_iff {x : CliffordAlgebra Q} :
    x ∈ quatSubspace Q 3 ↔ involute x = -x ∧ reverse x = -x := by
  simp [mem_quatSubspace_iff, show (3 : ZMod 4).val = 3 from rfl,
    Odd.neg_one_pow (by decide : Odd 3)]

private lemma involute_reverse_comm (x : CliffordAlgebra Q) :
    involute (reverse x) = reverse (involute x) :=
  (star_def' x).symm.trans (star_def x)

private lemma neg_one_pow_eq_of_mod_four {j k : ℕ} (hjk : (j : ZMod 4) = (k : ZMod 4)) :
    (-1 : R) ^ j = (-1 : R) ^ k ∧ (-1 : R) ^ (j.choose 2) = (-1 : R) ^ (k.choose 2) := by
  have hmod : j % 4 = k % 4 := by
    simpa [ZMod.val_natCast] using congrArg ZMod.val hjk
  have hpow (m : ℕ) : (-1 : R) ^ m = (-1 : R) ^ (m % 4) := by
    conv_lhs => rw [← Nat.div_add_mod m 4, pow_add, pow_mul, show (-1 : R) ^ 4 = 1 by norm_num,
      one_pow, one_mul]
  have hstep (m : ℕ) : (-1 : R) ^ ((m + 4).choose 2) = (-1 : R) ^ (m.choose 2) := by
    have hch : (m + 4).choose 2 = m.choose 2 + 2 * (2 * m + 3) := by
      simp only [Nat.choose_succ_succ, Nat.choose_one_right, Nat.choose_zero_right]
      ring
    rw [hch, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
  have hmul4 (m q : ℕ) : (-1 : R) ^ ((m + 4 * q).choose 2) = (-1 : R) ^ (m.choose 2) := by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.mul_succ, ← add_assoc, hstep, ih]
  have hchoose (m : ℕ) : (-1 : R) ^ (m.choose 2) = (-1 : R) ^ ((m % 4).choose 2) := by
    conv_lhs => rw [← Nat.mod_add_div m 4]
    exact hmul4 (m % 4) (m / 4)
  exact ⟨by rw [hpow j, hpow k, hmod], by rw [hchoose j, hchoose k, hmod]⟩

private lemma reverse_eq_involute_of_star_eq {x : CliffordAlgebra Q} (hx : star x = x) :
    reverse x = involute x := by
  rw [← involute_involute (reverse x), ← star_def', hx]

private lemma reverse_eq_neg_involute_of_star_eq_neg {x : CliffordAlgebra Q} (hx : star x = -x) :
    reverse x = -involute x := by
  rw [← involute_involute (reverse x), ← star_def', hx, map_neg]

section WithInvTwo

variable [Invertible (2 : R)]

/-- Projection onto the quaternion-type subspace `quatSubspace Q k`. -/
noncomputable def quatProj (k : ZMod 4) : CliffordAlgebra Q →ₗ[R] CliffordAlgebra Q where
  toFun x := (⅟(2 : R) * ⅟(2 : R)) • (x + (-1 : R) ^ k.val • involute x +
    (-1 : R) ^ (k.val.choose 2) • reverse x +
    (-1 : R) ^ ((k.val + 1).choose 2) • star x)
  map_add' x y := by
    simp only [map_add, star_add, smul_add]
    abel_nf
  map_smul' r x := by
    simp only [RingHom.id_apply, map_smul, CliffordAlgebra.star_smul]
    module

private theorem quatProj_apply_aux (k : ZMod 4) (x : CliffordAlgebra Q) :
    quatProj Q k x = (⅟(2 : R) * ⅟(2 : R)) • (x + (-1 : R) ^ k.val • involute x +
      (-1 : R) ^ (k.val.choose 2) • reverse x +
      (-1 : R) ^ ((k.val + 1).choose 2) • star x) :=
  rfl

theorem quatProj_apply (k : ZMod 4) (x : CliffordAlgebra Q) :
    quatProj Q k x = (⅟(2 : R) * ⅟(2 : R)) • (x + (-1 : R) ^ k.val • involute x +
      (-1 : R) ^ (k.val.choose 2) • reverse x +
      (-1 : R) ^ ((k.val + 1).choose 2) • star x) :=
  quatProj_apply_aux Q k x

private lemma quatProj_zero_eq (x : CliffordAlgebra Q) :
    quatProj Q 0 x = (⅟(2 : R) * ⅟(2 : R)) • (x + involute x + reverse x + star x) := by
  rw [quatProj_apply, ZMod.val_zero]
  norm_num

private lemma quatProj_one_eq (x : CliffordAlgebra Q) :
    quatProj Q 1 x = (⅟(2 : R) * ⅟(2 : R)) • (x - involute x + reverse x - star x) := by
  rw [quatProj_apply, show (1 : ZMod 4).val = 1 from rfl]
  norm_num
  module

private lemma quatProj_two_eq (x : CliffordAlgebra Q) :
    quatProj Q 2 x = (⅟(2 : R) * ⅟(2 : R)) • (x + involute x - reverse x - star x) := by
  rw [quatProj_apply, show (2 : ZMod 4).val = 2 from rfl]
  norm_num
  module

private lemma quatProj_three_eq (x : CliffordAlgebra Q) :
    quatProj Q 3 x = (⅟(2 : R) * ⅟(2 : R)) • (x - involute x - reverse x + star x) := by
  rw [quatProj_apply, show (3 : ZMod 4).val = 3 from rfl, show Nat.choose 4 2 = 6 from rfl]
  norm_num
  module

private lemma quatSubspace_zmod4_cases : ∀ k : ZMod 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by
  decide

/-- Projection `quatProj Q k x` lies in `quatSubspace Q k`. -/
theorem quatProj_mem (k : ZMod 4) (x : CliffordAlgebra Q) :
    quatProj Q k x ∈ quatSubspace Q k := by
  rcases quatSubspace_zmod4_cases k with rfl | rfl | rfl | rfl
  · rw [mem_quatSubspace_zero_iff, quatProj_zero_eq]
    refine ⟨?_, ?_⟩ <;>
      simp only [map_add, map_smul, involute_involute, reverse_reverse, star_def,
        ← involute_reverse_comm] <;> module
  · rw [mem_quatSubspace_one_iff, quatProj_one_eq]
    refine ⟨?_, ?_⟩ <;>
      simp only [map_add, map_sub, map_smul, involute_involute, reverse_reverse, star_def,
        ← involute_reverse_comm] <;> module
  · rw [mem_quatSubspace_two_iff, quatProj_two_eq]
    refine ⟨?_, ?_⟩ <;>
      simp only [map_add, map_sub, map_smul, involute_involute, reverse_reverse, star_def,
        ← involute_reverse_comm] <;> module
  · rw [mem_quatSubspace_three_iff, quatProj_three_eq]
    refine ⟨?_, ?_⟩ <;>
      simp only [map_add, map_sub, map_smul, involute_involute, reverse_reverse, star_def,
        ← involute_reverse_comm] <;> module

/-- The sum of the four quaternion-type projections equals the original element. -/
theorem sum_quatProj_eq_self (x : CliffordAlgebra Q) :
    ∑ k : ZMod 4, quatProj Q k x = x := by
  have huniv : (Finset.univ : Finset (ZMod 4)) = {0, 1, 2, 3} := by decide
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton, quatProj_zero_eq, quatProj_one_eq,
    quatProj_two_eq, quatProj_three_eq]
  have h4 : (⅟(2 : R) * ⅟(2 : R)) • ((2 * 2 : R) • x) = x := by
    rw [smul_smul]; simp [mul_assoc]
  linear_combination (norm := module) h4

private lemma quatProj_eq_self_of_mem {k : ZMod 4} {x : CliffordAlgebra Q}
    (hx : x ∈ quatSubspace Q k) : quatProj Q k x = x := by
  have h4 : (⅟(2 : R) * ⅟(2 : R)) • ((2 * 2 : R) • x) = x := by
    rw [smul_smul]; simp [mul_assoc]
  rcases quatSubspace_zmod4_cases k with rfl | rfl | rfl | rfl
  · rcases mem_quatSubspace_zero_iff.mp hx with ⟨hi, hr⟩
    rw [quatProj_zero_eq, star_def, hi, hr]
    linear_combination (norm := module) h4
  · rcases mem_quatSubspace_one_iff.mp hx with ⟨hi, hr⟩
    rw [quatProj_one_eq, star_def, hi, map_neg, hr]
    linear_combination (norm := module) h4
  · rcases mem_quatSubspace_two_iff.mp hx with ⟨hi, hr⟩
    rw [quatProj_two_eq, star_def, hi, hr]
    linear_combination (norm := module) h4
  · rcases mem_quatSubspace_three_iff.mp hx with ⟨hi, hr⟩
    rw [quatProj_three_eq, star_def, hi, map_neg, hr]
    linear_combination (norm := module) h4

private lemma quatProj_eq_zero_of_mem {j k : ZMod 4} (hjk : j ≠ k) {x : CliffordAlgebra Q}
    (hx : x ∈ quatSubspace Q j) : quatProj Q k x = 0 := by
  rcases quatSubspace_zmod4_cases j with rfl | rfl | rfl | rfl <;>
    rcases quatSubspace_zmod4_cases k with rfl | rfl | rfl | rfl
  all_goals try exact absurd rfl hjk
  · rcases mem_quatSubspace_zero_iff.mp hx with ⟨hi, hr⟩
    rw [quatProj_one_eq, star_def, hi, hr]; module
  · rcases mem_quatSubspace_zero_iff.mp hx with ⟨hi, hr⟩
    rw [quatProj_two_eq, star_def, hi, hr]; module
  · rcases mem_quatSubspace_zero_iff.mp hx with ⟨hi, hr⟩
    rw [quatProj_three_eq, star_def, hi, hr]; module
  · rcases mem_quatSubspace_one_iff.mp hx with ⟨hi, hr⟩
    rw [quatProj_zero_eq, star_def, hi, map_neg, hr]; module
  · rcases mem_quatSubspace_one_iff.mp hx with ⟨hi, hr⟩
    rw [quatProj_two_eq, star_def, hi, map_neg, hr]; module
  · rcases mem_quatSubspace_one_iff.mp hx with ⟨hi, hr⟩
    rw [quatProj_three_eq, star_def, hi, map_neg, hr]; module
  · rcases mem_quatSubspace_two_iff.mp hx with ⟨hi, hr⟩
    rw [quatProj_zero_eq, star_def, hi, hr]; module
  · rcases mem_quatSubspace_two_iff.mp hx with ⟨hi, hr⟩
    rw [quatProj_one_eq, star_def, hi, hr]; module
  · rcases mem_quatSubspace_two_iff.mp hx with ⟨hi, hr⟩
    rw [quatProj_three_eq, star_def, hi, hr]; module
  · rcases mem_quatSubspace_three_iff.mp hx with ⟨hi, hr⟩
    rw [quatProj_zero_eq, star_def, hi, map_neg, hr]; module
  · rcases mem_quatSubspace_three_iff.mp hx with ⟨hi, hr⟩
    rw [quatProj_one_eq, star_def, hi, map_neg, hr]; module
  · rcases mem_quatSubspace_three_iff.mp hx with ⟨hi, hr⟩
    rw [quatProj_two_eq, star_def, hi, map_neg, hr]; module

/-- The Clifford algebra decomposes internally as the direct sum of its four quaternion-type
subspaces `quatSubspace Q k` (`k : ZMod 4`). -/
theorem isInternal_quatSubspace : DirectSum.IsInternal (quatSubspace Q) := by
  refine ⟨?_, ?_⟩
  · intro f g hfg
    ext k
    have hk := congrArg (quatProj Q k) hfg
    change quatProj Q k (DirectSum.coeLinearMap (quatSubspace Q) f) =
        quatProj Q k (DirectSum.coeLinearMap (quatSubspace Q) g) at hk
    have hproj (a : ⨁ j : ZMod 4, quatSubspace Q j) :
        quatProj Q k (DirectSum.coeLinearMap (quatSubspace Q) a) = (a k : CliffordAlgebra Q) := by
      induction a using DirectSum.induction_on with
      | zero => simp
      | @of j z =>
        rw [DirectSum.coeLinearMap_of]
        by_cases hjk : j = k
        · subst hjk
          rw [quatProj_eq_self_of_mem Q z.2, DirectSum.of_eq_same]
        · have hzero : (DirectSum.of (fun i ↦ ↥(quatSubspace Q i)) j z) k = 0 :=
            DirectSum.of_eq_of_ne (β := fun i ↦ ↥(quatSubspace Q i)) j k z (Ne.symm hjk)
          rw [quatProj_eq_zero_of_mem Q hjk z.2, hzero, ZeroMemClass.coe_zero]
      | add a b ha hb => simp only [map_add, DirectSum.add_apply, Submodule.coe_add, ha, hb]
    rwa [hproj f, hproj g] at hk
  · intro x
    refine ⟨∑ k : ZMod 4, DirectSum.of (fun j ↦ ↥(quatSubspace Q j)) k
      ⟨quatProj Q k x, quatProj_mem Q k x⟩, ?_⟩
    simp only [map_sum, DirectSum.coeAddMonoidHom_of]
    exact sum_quatProj_eq_self Q x

/-- Distinct quaternion-type subspaces meet trivially. -/
theorem quatSubspace_inf_eq_bot {j k : ZMod 4} (hjk : j ≠ k) :
    quatSubspace Q j ⊓ quatSubspace Q k = ⊥ := by
  rw [eq_bot_iff]
  intro x ⟨hj, hk⟩
  rw [Submodule.mem_bot, ← quatProj_eq_self_of_mem Q hj, quatProj_eq_zero_of_mem Q hjk.symm hk]

/-- Every fixed-grade subspace of degree `j` lies in `quatSubspace Q (j : ZMod 4)`. -/
theorem gradeSubmodule_le_quatSubspace (j : ℕ) :
    gradeSubmodule Q j ≤ quatSubspace Q (j : ZMod 4) := by
  intro x hx
  rw [mem_quatSubspace_iff]
  have hmod : (j : ZMod 4).val = j % 4 := ZMod.val_natCast (n := 4) j
  have hsame : ((j % 4 : ℕ) : ZMod 4) = (j : ZMod 4) := by simp
  have hsign := neg_one_pow_eq_of_mod_four (R := R) hsame
  rw [hmod]
  exact ⟨(involute_eq_of_mem_gradeSubmodule hx).trans (by rw [← hsign.1]),
    (reverse_eq_of_mem_gradeSubmodule hx).trans (by rw [← hsign.2])⟩

/-- The quaternion-type subspace `quatSubspace Q k` is the supremum of all fixed-grade subspaces
whose degree is congruent to `k` modulo `4`. -/
theorem quatSubspace_eq_iSup_gradeSubmodule (k : ZMod 4) :
    quatSubspace Q k = ⨆ j : {j : ℕ // (j : ZMod 4) = k}, gradeSubmodule Q j.1 := by
  classical
  refine le_antisymm ?_
    (iSup_le fun j ↦ le_trans (gradeSubmodule_le_quatSubspace Q j.1)
      (le_of_eq (congrArg (quatSubspace Q) j.2)))
  intro x hx
  have hsum : ∑ j ∈ (gradeDecomposeEquiv Q x).support, gradeProj Q j x = x := by
    have hcoe := congrArg (DirectSum.coeLinearMap (gradeSubmodule Q))
      (DirectSum.sum_support_of (gradeDecomposeEquiv Q x))
    have hcoe_eq : DirectSum.coeLinearMap (gradeSubmodule Q) (gradeDecomposeEquiv Q x) = x :=
      (gradeDecomposeEquiv Q).symm_apply_apply x
    rw [map_sum, hcoe_eq] at hcoe
    refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans hcoe
    rw [DirectSum.coeLinearMap_of, coe_gradeDecomposeEquiv_apply]
  rw [← hsum]
  refine Submodule.sum_mem _ fun j hj ↦ ?_
  have hne : gradeProj Q j x ≠ 0 := by
    rw [← coe_gradeDecomposeEquiv_apply Q x j]
    exact ZeroMemClass.coe_eq_zero.not.mpr (DFinsupp.mem_support_iff.mp hj)
  have hjk : (j : ZMod 4) = k := by
    by_contra hcon
    have hmem1 : gradeProj Q j x ∈ quatSubspace Q (j : ZMod 4) :=
      gradeSubmodule_le_quatSubspace Q j (gradeProj_mem Q j x)
    have hcomm_inv : involute (gradeProj Q j x) = gradeProj Q j (involute x) := by
      rw [involute_gradeProj, gradeProj_involute]
    have hcomm_rev : reverse (gradeProj Q j x) = gradeProj Q j (reverse x) := by
      rw [reverse_gradeProj, gradeProj_reverse]
    have hmem2 : gradeProj Q j x ∈ quatSubspace Q k := by
      rw [mem_quatSubspace_iff, hcomm_inv, hcomm_rev,
        (mem_quatSubspace_iff.mp hx).1, (mem_quatSubspace_iff.mp hx).2, map_smul, map_smul]
      exact ⟨rfl, rfl⟩
    have hbot : gradeProj Q j x ∈ quatSubspace Q (j : ZMod 4) ⊓ quatSubspace Q k := ⟨hmem1, hmem2⟩
    rw [quatSubspace_inf_eq_bot Q hcon, Submodule.mem_bot] at hbot
    exact hne hbot
  exact Submodule.mem_iSup_of_mem ⟨j, hjk⟩ (gradeProj_mem Q j x)

variable {Q} in
@[simp]
theorem mem_quatSubspace_zero_sup_one_iff {x : CliffordAlgebra Q} :
    x ∈ quatSubspace Q 0 ⊔ quatSubspace Q 1 ↔ reverse x = x := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx
    rw [map_add, (mem_quatSubspace_zero_iff.mp ha).2, (mem_quatSubspace_one_iff.mp hb).2]
  · refine Submodule.mem_sup.mpr ⟨(⅟(2 : R)) • (x + involute x), ?_,
      (⅟(2 : R)) • (x - involute x), ?_, ?_⟩
    · rw [mem_quatSubspace_zero_iff, map_smul, map_add, involute_involute, add_comm,
        map_smul, map_add, ← involute_reverse_comm, hx]
      exact ⟨rfl, rfl⟩
    · rw [mem_quatSubspace_one_iff, map_smul, map_sub, involute_involute, ← smul_neg,
        neg_sub, map_smul, map_sub, ← involute_reverse_comm, hx]
      exact ⟨rfl, rfl⟩
    · rw [← smul_add]
      have h2 : x + involute x + (x - involute x) = (2 : R) • x := by module
      rw [h2, smul_smul, invOf_mul_self, one_smul]

variable {Q} in
@[simp]
theorem mem_quatSubspace_two_sup_three_iff {x : CliffordAlgebra Q} :
    x ∈ quatSubspace Q 2 ⊔ quatSubspace Q 3 ↔ reverse x = -x := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx
    rw [map_add, (mem_quatSubspace_two_iff.mp ha).2, (mem_quatSubspace_three_iff.mp hb).2,
      neg_add]
  · refine Submodule.mem_sup.mpr ⟨(⅟(2 : R)) • (x + involute x), ?_,
      (⅟(2 : R)) • (x - involute x), ?_, ?_⟩
    · rw [mem_quatSubspace_two_iff, map_smul, map_add, involute_involute,
        map_smul, map_add, ← involute_reverse_comm, hx, map_neg]
      exact ⟨by module, by module⟩
    · rw [mem_quatSubspace_three_iff, map_smul, map_sub, involute_involute,
        map_smul, map_sub, ← involute_reverse_comm, hx, map_neg]
      exact ⟨by module, by module⟩
    · rw [← smul_add]
      have h2 : x + involute x + (x - involute x) = (2 : R) • x := by module
      rw [h2, smul_smul, invOf_mul_self, one_smul]

variable {Q} in
@[simp]
theorem mem_quatSubspace_zero_sup_three_iff {x : CliffordAlgebra Q} :
    x ∈ quatSubspace Q 0 ⊔ quatSubspace Q 3 ↔ star x = x := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx
    rw [star_add, star_def, (mem_quatSubspace_zero_iff.mp ha).1,
      (mem_quatSubspace_zero_iff.mp ha).2, star_def, (mem_quatSubspace_three_iff.mp hb).1,
      map_neg, (mem_quatSubspace_three_iff.mp hb).2, neg_neg]
  · refine Submodule.mem_sup.mpr ⟨(⅟(2 : R)) • (x + involute x), ?_,
      (⅟(2 : R)) • (x - involute x), ?_, ?_⟩
    · have hrev := reverse_eq_involute_of_star_eq Q hx
      rw [mem_quatSubspace_zero_iff, map_smul, map_add, involute_involute,
        map_smul, map_add, ← involute_reverse_comm, hrev, involute_involute]
      exact ⟨by module, by module⟩
    · have hrev := reverse_eq_involute_of_star_eq Q hx
      rw [mem_quatSubspace_three_iff, map_smul, map_sub, involute_involute,
        map_smul, map_sub, ← involute_reverse_comm, hrev, involute_involute]
      exact ⟨by module, by module⟩
    · rw [← smul_add]
      have h2 : x + involute x + (x - involute x) = (2 : R) • x := by module
      rw [h2, smul_smul, invOf_mul_self, one_smul]

variable {Q} in
@[simp]
theorem mem_quatSubspace_one_sup_two_iff {x : CliffordAlgebra Q} :
    x ∈ quatSubspace Q 1 ⊔ quatSubspace Q 2 ↔ star x = -x := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx
    rw [star_add, star_def, (mem_quatSubspace_one_iff.mp ha).1, map_neg,
      (mem_quatSubspace_one_iff.mp ha).2, star_def, (mem_quatSubspace_two_iff.mp hb).1,
      (mem_quatSubspace_two_iff.mp hb).2, neg_add]
  · refine Submodule.mem_sup.mpr ⟨(⅟(2 : R)) • (x - involute x), ?_,
      (⅟(2 : R)) • (x + involute x), ?_, ?_⟩
    · have hrev := reverse_eq_neg_involute_of_star_eq_neg Q hx
      rw [mem_quatSubspace_one_iff, map_smul, map_sub, involute_involute,
        map_smul, map_sub, ← involute_reverse_comm, hrev, map_neg, involute_involute]
      exact ⟨by module, by module⟩
    · have hrev := reverse_eq_neg_involute_of_star_eq_neg Q hx
      rw [mem_quatSubspace_two_iff, map_smul, map_add, involute_involute,
        map_smul, map_add, ← involute_reverse_comm, hrev, map_neg, involute_involute]
      exact ⟨by module, by module⟩
    · rw [← smul_add]
      have h2 : x - involute x + (x + involute x) = (2 : R) • x := by module
      rw [h2, smul_smul, invOf_mul_self, one_smul]

/-- `quatSubspace Q 0 ⊔ quatSubspace Q 2` equals the even subspace `evenOdd Q 0`. -/
theorem quatSubspace_zero_sup_two : quatSubspace Q 0 ⊔ quatSubspace Q 2 = evenOdd Q 0 := by
  ext x
  rw [← involute_eq_self_iff]
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx
    rw [map_add, (mem_quatSubspace_zero_iff.mp ha).1, (mem_quatSubspace_two_iff.mp hb).1]
  · refine Submodule.mem_sup.mpr ⟨(⅟(2 : R)) • (x + reverse x), ?_,
      (⅟(2 : R)) • (x - reverse x), ?_, ?_⟩
    · rw [mem_quatSubspace_zero_iff, map_smul, map_add, involute_reverse_comm, hx,
        map_smul, map_add, reverse_reverse, add_comm]
      exact ⟨rfl, rfl⟩
    · rw [mem_quatSubspace_two_iff, map_smul, map_sub, involute_reverse_comm, hx,
        map_smul, map_sub, reverse_reverse]
      exact ⟨by module, by module⟩
    · rw [← smul_add]
      have h2 : x + reverse x + (x - reverse x) = (2 : R) • x := by module
      rw [h2, smul_smul, invOf_mul_self, one_smul]

/-- `quatSubspace Q 1 ⊔ quatSubspace Q 3` equals the odd subspace `evenOdd Q 1`. -/
theorem quatSubspace_one_sup_three : quatSubspace Q 1 ⊔ quatSubspace Q 3 = evenOdd Q 1 := by
  ext x
  rw [← involute_eq_neg_iff]
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx
    rw [map_add, (mem_quatSubspace_one_iff.mp ha).1, (mem_quatSubspace_three_iff.mp hb).1,
      neg_add]
  · refine Submodule.mem_sup.mpr ⟨(⅟(2 : R)) • (x + reverse x), ?_,
      (⅟(2 : R)) • (x - reverse x), ?_, ?_⟩
    · rw [mem_quatSubspace_one_iff, map_smul, map_add, involute_reverse_comm, hx, map_neg]
      refine ⟨by module, ?_⟩
      rw [map_smul, map_add, reverse_reverse]
      module
    · rw [mem_quatSubspace_three_iff, map_smul, map_sub, involute_reverse_comm, hx, map_neg]
      refine ⟨by module, ?_⟩
      rw [map_smul, map_sub, reverse_reverse]
      module
    · rw [← smul_add]
      have h2 : x + reverse x + (x - reverse x) = (2 : R) • x := by module
      rw [h2, smul_smul, invOf_mul_self, one_smul]

/-- The direct sum `C^k ⊕ C^l` of two fixed-grade subspaces. -/
def gradePair (k l : ℕ) : Submodule R (CliffordAlgebra Q) :=
  gradeSubmodule Q k ⊔ gradeSubmodule Q l

private theorem gradePair_def_aux (k l : ℕ) :
    gradePair Q k l = gradeSubmodule Q k ⊔ gradeSubmodule Q l :=
  rfl

theorem gradePair_def (k l : ℕ) :
    gradePair Q k l = gradeSubmodule Q k ⊔ gradeSubmodule Q l :=
  gradePair_def_aux Q k l

private theorem mem_gradePair_iff_aux {k l : ℕ} {x : CliffordAlgebra Q} :
    x ∈ gradePair Q k l ↔ x ∈ gradeSubmodule Q k ⊔ gradeSubmodule Q l :=
  Iff.rfl

variable {Q} in
@[simp]
theorem mem_gradePair_iff {k l : ℕ} {x : CliffordAlgebra Q} :
    x ∈ gradePair Q k l ↔ x ∈ gradeSubmodule Q k ⊔ gradeSubmodule Q l :=
  mem_gradePair_iff_aux Q

end WithInvTwo

end Subspaces

section CenterVolume

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  (Q : QuadraticForm K V) [Invertible (2 : K)] [FiniteDimensional K V]

/-- For a nondegenerate quadratic form in odd dimension `n`, `gradePair Q 0 n` equals the center
`Subalgebra.center K (CliffordAlgebra Q)`. -/
theorem gradePair_zero_top_eq_center (hQ : Q.Nondegenerate) (hodd : Odd (finrank K V)) :
    gradePair Q 0 (finrank K V) = (Subalgebra.center K (CliffordAlgebra Q)).toSubmodule := by
  obtain ⟨l, hl, hlen, hspan, hQl⟩ := hQ.exists_list_pairwise_isOrtho
  have hodd_len : Odd l.length := hlen ▸ hodd
  let b : Basis (Fin l.length) K V :=
    Basis.mk (by
      have hortho : LinearMap.BilinForm.iIsOrtho Q.polarBilin fun i : Fin l.length ↦ l[i] := by
        intro i j hij
        refine QuadraticMap.isOrtho_polarBilin.mpr ?_
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
        · exact List.pairwise_iff_getElem.mp hl i j i.isLt j.isLt h
        · exact QuadraticMap.isOrtho_comm.mp
            (List.pairwise_iff_getElem.mp hl j i j.isLt i.isLt h)
      have hself : ∀ i : Fin l.length, Q.polarBilin l[i] l[i] ≠ 0 := fun i ↦ by
        rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, two_smul, ← two_mul]
        exact mul_ne_zero (Invertible.ne_zero 2) (hQl _ (List.getElem_mem _))
      exact LinearMap.BilinForm.linearIndependent_of_iIsOrtho hortho hself)
    (by
      have hrange : Set.range (fun i : Fin l.length ↦ l[i]) = {x : V | x ∈ l} := by
        ext x; simp [List.mem_iff_getElem, Fin.exists_iff]
      rw [hrange, hspan])
  have hb_coe : ∀ i : Fin l.length, b i = l[i] := fun i ↦ by simp [b]
  have hprod_eq : basis Q b Finset.univ = (l.map (ι Q)).prod := by
    have hb_ortho : (QuadraticMap.associated Q).IsOrthoᵢ b := by
      intro i j hij
      refine QuadraticMap.associated_isOrtho.mpr ?_
      rw [hb_coe i, hb_coe j]
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
      · exact List.pairwise_iff_getElem.mp hl i j i.isLt j.isLt h
      · exact QuadraticMap.isOrtho_comm.mp
          (List.pairwise_iff_getElem.mp hl j i j.isLt i.isLt h)
    rw [basis_eq_prod_map_sort hb_ortho]
    have hsort : (Finset.univ : Finset (Fin l.length)).sort = List.finRange l.length := by
      rw [← List.toFinset_finRange]
      exact (List.toFinset_sort (· ≤ ·) (List.nodup_finRange l.length)).mpr
        ((List.sortedLT_finRange l.length).pairwise.imp le_of_lt)
    rw [hsort]
    congr 1
    rw [List.map_map]
    exact List.ext_getElem (by simp) fun i hi1 hi2 ↦ by simp [hb_coe]
  ext x
  rw [mem_gradePair_iff, gradeSubmodule_zero, Submodule.mem_sup, Subalgebra.mem_toSubmodule,
    mem_center_iff_exists_eq_add_smul_volume hl hodd_len hspan hQl]
  simp only [Submodule.mem_one]
  refine ⟨?_, ?_⟩
  · rintro ⟨s, ⟨a, rfl⟩, v, hv, rfl⟩
    have hspan_n : gradeSubmodule Q (finrank K V) = K ∙ (l.map (ι Q)).prod := by
      rw [gradeSubmodule_eq_span_basis Q b (finrank K V)]
      have hset : (Set.range fun s : Set.powersetCard (Fin l.length) (finrank K V) ↦
          basis Q b s.1) = {basis Q b Finset.univ} := by
        ext y
        simp only [Set.mem_range, Set.mem_singleton_iff]
        refine ⟨?_, fun h ↦ ⟨⟨Finset.univ, by simp [hlen]⟩, h.symm⟩⟩
        rintro ⟨⟨s, hs⟩, rfl⟩
        have hs_univ : s = Finset.univ :=
          Finset.eq_univ_of_card s (by simpa [hlen] using hs)
        exact congrArg (basis Q b) hs_univ
      rw [hset, hprod_eq]
    rw [hspan_n, Submodule.mem_span_singleton] at hv
    obtain ⟨c, rfl⟩ := hv
    exact ⟨a, c, rfl⟩
  · rintro ⟨a, c, rfl⟩
    refine ⟨algebraMap K _ a, ⟨a, rfl⟩, c • (l.map (ι Q)).prod, ?_, rfl⟩
    rw [← hprod_eq]
    have hmem_univ : basis Q b Finset.univ ∈ gradeSubmodule Q (finrank K V) := by
      simpa [hlen] using basis_mem_gradeSubmodule Q b Finset.univ
    exact Submodule.smul_mem _ c hmem_univ

end CenterVolume

end Papers.arxiv_2205_06045
