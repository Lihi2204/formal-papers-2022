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

public import Mathlib.LinearAlgebra.CliffordAlgebra.SpinGroup
public import Papers.arxiv_2212_11998.OddDimensions
public import TauCeti.LinearAlgebra.CliffordAlgebra.Lipschitz.Action
public import TauCeti.LinearAlgebra.CliffordAlgebra.Lipschitz.Basic
public import TauCeti.LinearAlgebra.CliffordAlgebra.Spin.Action
public import TauCeti.LinearAlgebra.CliffordAlgebra.Spin.Map
public import TauCeti.LinearAlgebra.CliffordAlgebra.Spin.SpecialOrthogonal
public import TauCeti.LinearAlgebra.QuadraticForm.OrthogonalGroup.Basic

import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.CliffordAlgebra.Reversal.Basic

/-!
# Parity, Time Reversal, and Odd-Dimensional Embeddings in Signature `(K, M)`

Formalizes Sections 4.3--4.4 of Hamilton (*The Supergeometric Algebra*, arXiv:2212.11998):
discrete `P` and `T` axis-flip operators in general signature `(K, M)`, all 4 rows of Table 4,
the odd-`N` impossibility of pure `P` and `T` (`det = 1` for untwisted Lipschitz conjugation),
and the version-2 embeddings of `Spin(K, M)` into `Spin(K + 1, M)` (spacelike scalar axis) and
`Spin(K, M + 1)` (timelike scalar axis), realizing pure `P` (`Odd K`) or pure `T` (`Even K`).

## Main declarations

- `Papers.arxiv_2212_11998.sigBasisUnit`, `Papers.arxiv_2212_11998.sigProd`,
  `Papers.arxiv_2212_11998.HasParityFlip`, `Papers.arxiv_2212_11998.HasTimeFlip`:
  unitary basis products, conjugation axis-flip counts, and parity / time-reversal classification.
- `Papers.arxiv_2212_11998.table4_spacelike_rows`,
  `Papers.arxiv_2212_11998.table4_timelike_rows`,
  `Papers.arxiv_2212_11998.lipschitzGroup_untwisted_conj_eq_orthogonal`: Table 4 classification
  and odd-dimensional untwisted Lipschitz determinant obstruction.
- `Papers.arxiv_2212_11998.skipSpaceIsometry`, `Papers.arxiv_2212_11998.skipSpaceSpinHom`,
  `Papers.arxiv_2212_11998.skipTimeIsometry`, `Papers.arxiv_2212_11998.skipTimeSpinHom`:
  general-signature `(K, M)` embeddings into `(K + 1, M)` and `(K, M + 1)` fixing the scalar
  axis, with scalar-axis negation (`scalarSpaceAxis_conj_skipSpace`,
  `scalarTimeAxis_conj_skipTime`) and pure `P` / `T` realizations.
- `Papers.arxiv_2212_11998.skipAxisIsometry`, `Papers.arxiv_2212_11998.skipAxisSpinHom`,
  `Papers.arxiv_2212_11998.scalarEmbedSkipOddSpin`,
  `Papers.arxiv_2212_11998.scalarEmbedSkipEvenSpin`: Euclidean `N ↦ N + 1` skip embeddings
  used in Appendix C and Section 5.

## Source correspondence

- `\label{paritytime-sec}`, Table 4:
  `sigProd_conj_ι_single`, `table4_spacelike_rows`, `table4_timelike_rows`,
  `hasParityFlip_iff_hasTimeFlip_of_odd`, `lipschitzGroup_untwisted_conj_eq_orthogonal`.
- `\label{oddN2-sec}`, `\label{sgmaarbitrarydimensionparitydef}`: `skipSpaceIsometry`,
  `skipSpaceSpinHom`, `skipTimeIsometry`, `skipTimeSpinHom`,
  `spinVectorAction_skipSpaceSpinHom_self`, `spinVectorAction_skipTimeSpinHom_self`,
  `scalarSpaceAxis_conj_skipSpace`, `scalarTimeAxis_conj_skipTime`,
  `skipSpace_scalarAxis_parity_of_odd`, `skipSpace_scalarAxis_time_of_even`,
  `skipTime_scalarAxis_parity_of_odd`, `skipTime_scalarAxis_time_of_even`,
  `scalarEmbedSkipOddSpin`, `scalarEmbedSkipEvenSpin`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_11998

open Complex Matrix
open scoped Matrix ComplexConjugate

/-! ### 1. Section 4.3: Parity and Time Reversal in General Signature `(K, M)` -/

/-- Basis vector `ι (Pi.single i 1)` as a unit of `CliffordAlgebra (realCliffordForm K M)`,
with inverse `realCliffordWeight K M i • ι (Pi.single i 1)`. -/
def sigBasisUnit (K M : ℕ) (i : Fin (K + M)) :
    (CliffordAlgebra (TauCeti.realCliffordForm K M))ˣ where
  val := CliffordAlgebra.ι (TauCeti.realCliffordForm K M) (Pi.single i 1)
  inv := TauCeti.realCliffordWeight K M i •
    CliffordAlgebra.ι (TauCeti.realCliffordForm K M) (Pi.single i 1)
  val_inv := by
    rw [mul_smul_comm, CliffordAlgebra.ι_sq_scalar, TauCeti.realCliffordForm_apply_single,
      one_pow, mul_one, Algebra.algebraMap_eq_smul_one, smul_smul,
      TauCeti.realCliffordWeight_mul_self, one_smul]
  inv_val := by
    rw [smul_mul_assoc, CliffordAlgebra.ι_sq_scalar, TauCeti.realCliffordForm_apply_single,
      one_pow, mul_one, Algebra.algebraMap_eq_smul_one, smul_smul,
      TauCeti.realCliffordWeight_mul_self, one_smul]

@[simp]
theorem sigBasisUnit_val (K M : ℕ) (i : Fin (K + M)) :
    (sigBasisUnit K M i : CliffordAlgebra (TauCeti.realCliffordForm K M)) =
      CliffordAlgebra.ι (TauCeti.realCliffordForm K M) (Pi.single i 1) := (rfl)

/-- Every basis unit `sigBasisUnit K M i` lies in `lipschitzGroup (TauCeti.realCliffordForm K M)`.
-/
theorem sigBasisUnit_mem_lipschitzGroup (K M : ℕ) (i : Fin (K + M)) :
    sigBasisUnit K M i ∈ lipschitzGroup (TauCeti.realCliffordForm K M) :=
  Subgroup.subset_closure ⟨Pi.single i 1, rfl⟩

/-- Ordered product of basis vectors indexed by `S` in `CliffordAlgebra (realCliffordForm K M)`. -/
def sigProd (K M : ℕ) (S : Finset (Fin (K + M))) :
    CliffordAlgebra (TauCeti.realCliffordForm K M) :=
  ((S.sort (· ≤ ·)).map fun i ↦
    CliffordAlgebra.ι (TauCeti.realCliffordForm K M) (Pi.single i 1)).prod

/-- Unfolding lemma for `sigProd`. -/
theorem sigProd_def (K M : ℕ) (S : Finset (Fin (K + M))) :
    sigProd K M S = ((S.sort (· ≤ ·)).map fun i ↦
      CliffordAlgebra.ι (TauCeti.realCliffordForm K M) (Pi.single i 1)).prod := (rfl)

/-- `sigProd K M S` packaged as a unit of `CliffordAlgebra (realCliffordForm K M)`. -/
def sigProdUnit (K M : ℕ) (S : Finset (Fin (K + M))) :
    (CliffordAlgebra (TauCeti.realCliffordForm K M))ˣ :=
  ((S.sort (· ≤ ·)).map (sigBasisUnit K M)).prod

/-- Unfolding lemma for `sigProdUnit`. -/
theorem sigProdUnit_def (K M : ℕ) (S : Finset (Fin (K + M))) :
    sigProdUnit K M S = ((S.sort (· ≤ ·)).map (sigBasisUnit K M)).prod := (rfl)

private theorem list_prod_sigBasisUnit_val (K M : ℕ) (l : List (Fin (K + M))) :
    (((l.map (sigBasisUnit K M)).prod :
        (CliffordAlgebra (TauCeti.realCliffordForm K M))ˣ) :
        CliffordAlgebra (TauCeti.realCliffordForm K M)) =
      (l.map fun i ↦ CliffordAlgebra.ι (TauCeti.realCliffordForm K M) (Pi.single i 1)).prod := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

@[simp]
theorem sigProdUnit_val (K M : ℕ) (S : Finset (Fin (K + M))) :
    (sigProdUnit K M S : CliffordAlgebra (TauCeti.realCliffordForm K M)) = sigProd K M S :=
  list_prod_sigBasisUnit_val K M (S.sort (· ≤ ·))

/-- Every ordered basis product `sigProd K M S` is a unit. -/
theorem sigProd_isUnit (K M : ℕ) (S : Finset (Fin (K + M))) : IsUnit (sigProd K M S) :=
  ⟨sigProdUnit K M S, sigProdUnit_val K M S⟩

/-- Identification of `sigProdUnit K M S` with `(sigProd_isUnit K M S).unit`. -/
theorem sigProdUnit_eq_isUnit_unit (K M : ℕ) (S : Finset (Fin (K + M))) :
    sigProdUnit K M S = (sigProd_isUnit K M S).unit :=
  Units.ext (by simp)

/-- Every ordered basis product unit `sigProdUnit K M S` belongs to `lipschitzGroup`. -/
theorem sigProdUnit_mem_lipschitzGroup (K M : ℕ) (S : Finset (Fin (K + M))) :
    sigProdUnit K M S ∈ lipschitzGroup (TauCeti.realCliffordForm K M) := by
  rw [sigProdUnit_def]
  exact list_prod_mem fun u hu ↦ by
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hu
    exact sigBasisUnit_mem_lipschitzGroup K M i

@[simp]
theorem sigProd_empty (K M : ℕ) : sigProd K M ∅ = 1 := by simp [sigProd_def]

@[simp]
theorem sigProd_singleton (K M : ℕ) (a : Fin (K + M)) :
    sigProd K M {a} = CliffordAlgebra.ι (TauCeti.realCliffordForm K M) (Pi.single a 1) := by
  simp [sigProd_def]

private theorem sigBasisUnit_conj_ι_single (K M : ℕ) (a j : Fin (K + M)) :
    (sigBasisUnit K M a : CliffordAlgebra (TauCeti.realCliffordForm K M)) *
        CliffordAlgebra.ι (TauCeti.realCliffordForm K M) (Pi.single j 1) *
        ((sigBasisUnit K M a)⁻¹).val =
      (if a = j then (1 : ℝ) else -1) •
        CliffordAlgebra.ι (TauCeti.realCliffordForm K M) (Pi.single j 1) := by
  by_cases haj : a = j
  · subst haj
    simp only [↓reduceIte, one_smul, sigBasisUnit_val, mul_assoc]
    have hmul : CliffordAlgebra.ι (TauCeti.realCliffordForm K M) (Pi.single a 1) *
        ((sigBasisUnit K M a)⁻¹).val = 1 := by
      simp [sigBasisUnit_val]
    rw [hmul, mul_one]
  · simp only [haj, ↓reduceIte, neg_one_smul, sigBasisUnit_val]
    have hanti : CliffordAlgebra.ι (TauCeti.realCliffordForm K M) (Pi.single a 1) *
        CliffordAlgebra.ι (TauCeti.realCliffordForm K M) (Pi.single j 1) =
        -(CliffordAlgebra.ι (TauCeti.realCliffordForm K M) (Pi.single j 1) *
          CliffordAlgebra.ι (TauCeti.realCliffordForm K M) (Pi.single a 1)) :=
      CliffordAlgebra.ι_mul_ι_comm_of_isOrtho
        (TauCeti.isOrtho_realCliffordForm_single haj 1 1)
    have hmul : CliffordAlgebra.ι (TauCeti.realCliffordForm K M) (Pi.single a 1) *
        ((sigBasisUnit K M a)⁻¹).val = 1 := by
      simp [sigBasisUnit_val]
    rw [hanti, neg_mul, mul_assoc, hmul, mul_one]

private theorem list_prod_sigBasisUnit_conj (K M : ℕ) (l : List (Fin (K + M))) (hl : l.Nodup)
    (j : Fin (K + M)) :
    ((l.map (sigBasisUnit K M)).prod).val *
        CliffordAlgebra.ι (TauCeti.realCliffordForm K M) (Pi.single j 1) *
        ((l.map (sigBasisUnit K M)).prod⁻¹).val =
      (if j ∈ l then (-1 : ℝ) ^ (l.length - 1) else (-1 : ℝ) ^ l.length) •
        CliffordAlgebra.ι (TauCeti.realCliffordForm K M) (Pi.single j 1) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    set U := (l.map (sigBasisUnit K M)).prod
    have hmul : (((a :: l).map (sigBasisUnit K M)).prod).val *
          (CliffordAlgebra.ι (TauCeti.realCliffordForm K M) (Pi.single j 1) *
          ((((a :: l).map (sigBasisUnit K M)).prod)⁻¹).val) =
        (sigBasisUnit K M a).val *
          (U.val * CliffordAlgebra.ι (TauCeti.realCliffordForm K M) (Pi.single j 1) *
            (U⁻¹).val) *
          ((sigBasisUnit K M a)⁻¹).val := by
      simp only [List.map_cons, List.prod_cons, Units.val_mul, _root_.mul_inv_rev, mul_assoc, U]
    rw [mul_assoc, hmul, ih hl.2, mul_smul_comm, smul_mul_assoc, sigBasisUnit_conj_ι_single,
      smul_smul]
    congr 1
    by_cases haj : a = j
    · subst haj
      have ha_not : a ∉ l := hl.1
      simp [ha_not]
    · by_cases hjl : j ∈ l
      · have hpos : 1 ≤ l.length := List.length_pos_of_mem hjl
        simp only [haj, hjl, Ne.symm haj, List.mem_cons, false_or, ↓reduceIte, List.length_cons,
          Nat.add_sub_cancel]
        rw [show (-1 : ℝ) ^ l.length = (-1 : ℝ) ^ ((l.length - 1) + 1) by congr 1; omega,
          pow_succ, mul_neg_one]
      · simp [haj, hjl, Ne.symm haj, pow_succ']

/-- Conjugation formula for `sigProd K M S` on every basis vector:
`X * ι(e_j) * X⁻¹ = (-1)^{|S|-1} ι(e_j)` for `j ∈ S` and `(-1)^{|S|} ι(e_j)` for `j ∉ S`. -/
theorem sigProd_conj_ι_single (K M : ℕ) (S : Finset (Fin (K + M))) (j : Fin (K + M)) :
    sigProd K M S * CliffordAlgebra.ι (TauCeti.realCliffordForm K M) (Pi.single j 1) *
        ((sigProdUnit K M S)⁻¹).val =
      (if j ∈ S then (-1 : ℝ) ^ (S.card - 1) else (-1 : ℝ) ^ S.card) •
        CliffordAlgebra.ι (TauCeti.realCliffordForm K M) (Pi.single j 1) := by
  simpa [sigProd_def, sigProdUnit_def, list_prod_sigBasisUnit_val] using
    list_prod_sigBasisUnit_conj K M (S.sort (· ≤ ·)) (S.sort_nodup _) j

private theorem neg_one_pow_sig_eq_neg_one_iff {K M : ℕ} (S : Finset (Fin (K + M)))
    (j : Fin (K + M)) :
    (if j ∈ S then (-1 : ℝ) ^ (S.card - 1) else (-1 : ℝ) ^ S.card) = -1 ↔
      (if j ∈ S then S.card % 2 = 0 else S.card % 2 = 1) := by
  by_cases hj : j ∈ S
  · have hpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨j, hj⟩
    simp only [hj, ↓reduceIte]
    rcases Nat.even_or_odd S.card with hev | hodd
    · have h1 : Odd (S.card - 1) := Nat.Even.sub_odd hpos hev odd_one
      simp [h1.neg_one_pow, Nat.even_iff.mp hev]
    · have h1 : Even (S.card - 1) := Nat.Odd.sub_odd hodd odd_one
      rw [h1.neg_one_pow, Nat.odd_iff.mp hodd]
      norm_num
  · simp only [hj, ↓reduceIte]
    rcases Nat.even_or_odd S.card with hev | hodd
    · rw [hev.neg_one_pow, Nat.even_iff.mp hev]; norm_num
    · simp [hodd.neg_one_pow, Nat.odd_iff.mp hodd]

/-- Exact criterion for `sigProd K M S` to negate basis vector `ι (Pi.single j 1)`. -/
theorem sigProd_conj_ι_single_eq_neg_iff (K M : ℕ) (S : Finset (Fin (K + M))) (j : Fin (K + M)) :
    sigProd K M S * CliffordAlgebra.ι (TauCeti.realCliffordForm K M) (Pi.single j 1) *
        ((sigProdUnit K M S)⁻¹).val =
        -(CliffordAlgebra.ι (TauCeti.realCliffordForm K M) (Pi.single j 1)) ↔
      (if j ∈ S then S.card % 2 = 0 else S.card % 2 = 1) := by
  rw [sigProd_conj_ι_single, ← neg_one_smul ℝ (CliffordAlgebra.ι _ (Pi.single j 1))]
  have hne : CliffordAlgebra.ι (TauCeti.realCliffordForm K M) (Pi.single j 1) ≠ 0 := by
    intro h
    have h0 : (Pi.single j (1 : ℝ) : Fin (K + M) → ℝ) = 0 :=
      (CliffordAlgebra.ι_eq_zero_iff (TauCeti.realCliffordForm K M) _).mp h
    have hj := congrFun h0 j
    rw [Pi.single_eq_same, Pi.zero_apply] at hj
    exact one_ne_zero hj
  constructor
  · intro h
    exact (neg_one_pow_sig_eq_neg_one_iff S j).mp ((smul_left_injective ℝ hne) h)
  · intro h
    rw [(neg_one_pow_sig_eq_neg_one_iff S j).mpr h]

/-- Spatial axes (`j.val < K`) flipped by `sigProd K M S`. -/
def parityFlippedAxes (K M : ℕ) (S : Finset (Fin (K + M))) : Finset (Fin (K + M)) :=
  Finset.univ.filter fun j ↦ j.val < K ∧ if j ∈ S then S.card % 2 = 0 else S.card % 2 = 1

/-- Unfolding lemma for `parityFlippedAxes`. -/
theorem parityFlippedAxes_def (K M : ℕ) (S : Finset (Fin (K + M))) :
    parityFlippedAxes K M S =
      Finset.univ.filter fun j ↦ j.val < K ∧ if j ∈ S then S.card % 2 = 0 else S.card % 2 = 1 :=
  (rfl)

/-- Timelike axes (`K ≤ j.val`) flipped by `sigProd K M S`. -/
def timeFlippedAxes (K M : ℕ) (S : Finset (Fin (K + M))) : Finset (Fin (K + M)) :=
  Finset.univ.filter fun j ↦ K ≤ j.val ∧ if j ∈ S then S.card % 2 = 0 else S.card % 2 = 1

/-- Unfolding lemma for `timeFlippedAxes`. -/
theorem timeFlippedAxes_def (K M : ℕ) (S : Finset (Fin (K + M))) :
    timeFlippedAxes K M S =
      Finset.univ.filter fun j ↦ K ≤ j.val ∧ if j ∈ S then S.card % 2 = 0 else S.card % 2 = 1 :=
  (rfl)

/-- `sigProd K M S` performs a parity reversal `P` iff it flips an odd number of spatial axes. -/
def HasParityFlip (K M : ℕ) (S : Finset (Fin (K + M))) : Prop :=
  Odd (parityFlippedAxes K M S).card

/-- `sigProd K M S` performs a time reversal `T` iff it flips an odd number of timelike axes. -/
def HasTimeFlip (K M : ℕ) (S : Finset (Fin (K + M))) : Prop :=
  Odd (timeFlippedAxes K M S).card

theorem hasParityFlip_def (K M : ℕ) (S : Finset (Fin (K + M))) :
    HasParityFlip K M S ↔ Odd (parityFlippedAxes K M S).card := Iff.rfl

theorem hasTimeFlip_def (K M : ℕ) (S : Finset (Fin (K + M))) :
    HasTimeFlip K M S ↔ Odd (timeFlippedAxes K M S).card := Iff.rfl

theorem mem_parityFlippedAxes_iff (K M : ℕ) (S : Finset (Fin (K + M))) (j : Fin (K + M)) :
    j ∈ parityFlippedAxes K M S ↔ j.val < K ∧
      sigProd K M S * CliffordAlgebra.ι (TauCeti.realCliffordForm K M) (Pi.single j 1) *
          ((sigProdUnit K M S)⁻¹).val =
        -(CliffordAlgebra.ι (TauCeti.realCliffordForm K M) (Pi.single j 1)) := by
  rw [parityFlippedAxes_def, Finset.mem_filter, and_iff_right (Finset.mem_univ j),
    sigProd_conj_ι_single_eq_neg_iff]

theorem mem_timeFlippedAxes_iff (K M : ℕ) (S : Finset (Fin (K + M))) (j : Fin (K + M)) :
    j ∈ timeFlippedAxes K M S ↔ K ≤ j.val ∧
      sigProd K M S * CliffordAlgebra.ι (TauCeti.realCliffordForm K M) (Pi.single j 1) *
          ((sigProdUnit K M S)⁻¹).val =
        -(CliffordAlgebra.ι (TauCeti.realCliffordForm K M) (Pi.single j 1)) := by
  rw [timeFlippedAxes_def, Finset.mem_filter, and_iff_right (Finset.mem_univ j),
    sigProd_conj_ι_single_eq_neg_iff]

/-- The sets of flipped spatial axes and flipped timelike axes are disjoint. -/
theorem parityFlippedAxes_disjoint_timeFlippedAxes (K M : ℕ) (S : Finset (Fin (K + M))) :
    Disjoint (parityFlippedAxes K M S) (timeFlippedAxes K M S) := by
  rw [Finset.disjoint_left]
  intro j hj1 hj2
  rw [parityFlippedAxes_def, Finset.mem_filter] at hj1
  rw [timeFlippedAxes_def, Finset.mem_filter] at hj2
  omega

/-- Total number of flipped axes is always even when `N = K + M` is odd. -/
theorem even_card_parityFlippedAxes_add_timeFlippedAxes {K M : ℕ} (hKM : Odd (K + M))
    (S : Finset (Fin (K + M))) :
    Even ((parityFlippedAxes K M S).card + (timeFlippedAxes K M S).card) := by
  rw [← Finset.card_union_of_disjoint (parityFlippedAxes_disjoint_timeFlippedAxes K M S)]
  rcases Nat.mod_two_eq_zero_or_one S.card with hpar | hpar
  · have hunion : parityFlippedAxes K M S ∪ timeFlippedAxes K M S = S := by
      ext j
      simp only [Finset.mem_union, parityFlippedAxes_def, timeFlippedAxes_def, Finset.mem_filter,
        Finset.mem_univ, true_and]
      by_cases hj : j ∈ S <;> [simp [hj, hpar, lt_or_ge j.val K]; simp [hj, hpar]]
    rw [hunion]
    exact Nat.even_iff.mpr hpar
  · have hunion : parityFlippedAxes K M S ∪ timeFlippedAxes K M S = Sᶜ := by
      ext j
      simp only [Finset.mem_union, parityFlippedAxes_def, timeFlippedAxes_def, Finset.mem_filter,
        Finset.mem_univ, true_and, Finset.mem_compl]
      by_cases hj : j ∈ S <;> [simp [hj, hpar]; simp [hj, hpar, lt_or_ge j.val K]]
    rw [hunion, Finset.card_compl, Fintype.card_fin]
    have hle : S.card ≤ K + M := by simpa using S.card_le_univ
    obtain ⟨a, ha⟩ := hKM
    obtain ⟨b, hb⟩ : ∃ b, S.card = 2 * b + 1 := ⟨S.card / 2, by omega⟩
    exact ⟨a - b, by omega⟩

/-- Odd-`N` impossibility: when `Odd (K + M)`, for ANY basis product
`S`, parity flip occurs iff time reversal occurs; pure `P` and pure `T` are both impossible. -/
theorem hasParityFlip_iff_hasTimeFlip_of_odd {K M : ℕ} (hKM : Odd (K + M))
    (S : Finset (Fin (K + M))) :
    HasParityFlip K M S ↔ HasTimeFlip K M S := by
  rw [hasParityFlip_def, hasTimeFlip_def]
  have hev := even_card_parityFlippedAxes_add_timeFlippedAxes hKM S
  rcases Nat.even_or_odd (parityFlippedAxes K M S).card with hp | hp <;>
    rcases Nat.even_or_odd (timeFlippedAxes K M S).card with ht | ht
  · exact iff_of_false (Nat.not_odd_iff_even.mpr hp) (Nat.not_odd_iff_even.mpr ht)
  · exfalso; obtain ⟨p, hp'⟩ := hp; obtain ⟨t, ht'⟩ := ht; obtain ⟨c, hc⟩ := hev; omega
  · exfalso; obtain ⟨p, hp'⟩ := hp; obtain ⟨t, ht'⟩ := ht; obtain ⟨c, hc⟩ := hev; omega
  · exact iff_of_true hp ht

/-- Pure parity reversal `P` (without `T`) is impossible in odd total dimension `K + M`. -/
theorem not_pure_parity_of_odd {K M : ℕ} (hKM : Odd (K + M)) (S : Finset (Fin (K + M))) :
    ¬ (HasParityFlip K M S ∧ ¬HasTimeFlip K M S) :=
  fun h ↦ h.2 ((hasParityFlip_iff_hasTimeFlip_of_odd hKM S).mp h.1)

/-- Pure time reversal `T` (without `P`) is impossible in odd total dimension `K + M`. -/
theorem not_pure_time_of_odd {K M : ℕ} (hKM : Odd (K + M)) (S : Finset (Fin (K + M))) :
    ¬ (¬HasParityFlip K M S ∧ HasTimeFlip K M S) :=
  fun h ↦ h.1 ((hasParityFlip_iff_hasTimeFlip_of_odd hKM S).mpr h.2)

private theorem card_filter_lt_left (K M : ℕ) :
    (Finset.univ.filter fun j : Fin (K + M) ↦ j.val < K).card = K := by
  have heq : (Finset.univ.filter fun j : Fin (K + M) ↦ j.val < K) =
      Finset.univ.image (Fin.castAdd M) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨fun hj ↦ ⟨⟨j.val, hj⟩, Fin.ext rfl⟩, by rintro ⟨i, rfl⟩; exact i.isLt⟩
  rw [heq, Finset.card_image_of_injective _ (Fin.castAdd_injective K M), Finset.card_fin]

private theorem card_filter_le_right (K M : ℕ) :
    (Finset.univ.filter fun j : Fin (K + M) ↦ K ≤ j.val).card = M := by
  have heq : (Finset.univ.filter fun j : Fin (K + M) ↦ K ≤ j.val) =
      Finset.univ.image (Fin.natAdd K) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨fun hj ↦ ⟨⟨j.val - K, by omega⟩, Fin.ext (by dsimp; omega)⟩,
      by rintro ⟨i, rfl⟩; simp⟩
  rw [heq, Finset.card_image_of_injective _ (Fin.natAdd_injective M K), Finset.card_fin]

/-- A spacelike vector `X = γ_a` flips all `K - 1` other spatial axes. -/
theorem card_parityFlippedAxes_singleton_spacelike {K M : ℕ} {a : Fin (K + M)} (ha : a.val < K) :
    (parityFlippedAxes K M {a}).card = K - 1 := by
  have hset : parityFlippedAxes K M {a} =
      (Finset.univ.filter fun j : Fin (K + M) ↦ j.val < K).erase a := by
    ext j
    simp only [parityFlippedAxes_def, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton, Finset.card_singleton, Finset.mem_erase]
    by_cases hja : j = a <;> simp [hja, and_comm]
  rw [hset, Finset.card_erase_of_mem (by simp [ha]), card_filter_lt_left]

/-- A spacelike vector `X = γ_a` flips all `M` timelike axes. -/
theorem card_timeFlippedAxes_singleton_spacelike {K M : ℕ} {a : Fin (K + M)} (ha : a.val < K) :
    (timeFlippedAxes K M {a}).card = M := by
  have hset : timeFlippedAxes K M {a} = Finset.univ.filter fun j : Fin (K + M) ↦ K ≤ j.val := by
    ext j
    simp only [timeFlippedAxes_def, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton, Finset.card_singleton]
    constructor
    · exact fun h ↦ h.1
    · intro hj; refine ⟨hj, ?_⟩; have hne : j ≠ a := fun e ↦ by subst e; omega
      simp [hne]
  rw [hset, card_filter_le_right]

theorem hasParityFlip_singleton_spacelike_iff {K M : ℕ} {a : Fin (K + M)} (ha : a.val < K) :
    HasParityFlip K M {a} ↔ Even K := by
  rw [hasParityFlip_def, card_parityFlippedAxes_singleton_spacelike ha]
  have hK : 1 ≤ K := by omega
  rcases Nat.even_or_odd' K with ⟨q, hq | hq⟩
  · have hodd : Odd (K - 1) := ⟨q - 1, by omega⟩
    exact iff_of_true hodd ⟨q, by omega⟩
  · have hev : Even (K - 1) := ⟨q, by omega⟩
    exact iff_of_false (Nat.not_odd_iff_even.mpr hev) (Nat.not_even_iff_odd.mpr ⟨q, hq⟩)

theorem hasTimeFlip_singleton_spacelike_iff {K M : ℕ} {a : Fin (K + M)} (ha : a.val < K) :
    HasTimeFlip K M {a} ↔ Odd M := by
  rw [hasTimeFlip_def, card_timeFlippedAxes_singleton_spacelike ha]

/-- A timelike vector `X = γ_m` flips all `K` spatial axes. -/
theorem card_parityFlippedAxes_singleton_timelike {K M : ℕ} {a : Fin (K + M)} (ha : K ≤ a.val) :
    (parityFlippedAxes K M {a}).card = K := by
  have hset : parityFlippedAxes K M {a} = Finset.univ.filter fun j : Fin (K + M) ↦ j.val < K := by
    ext j
    simp only [parityFlippedAxes_def, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton, Finset.card_singleton]
    constructor
    · exact fun h ↦ h.1
    · intro hj; refine ⟨hj, ?_⟩; have hne : j ≠ a := fun e ↦ by subst e; omega
      simp [hne]
  rw [hset, card_filter_lt_left]

/-- A timelike vector `X = γ_m` flips all `M - 1` other timelike axes. -/
theorem card_timeFlippedAxes_singleton_timelike {K M : ℕ} {a : Fin (K + M)} (ha : K ≤ a.val) :
    (timeFlippedAxes K M {a}).card = M - 1 := by
  have hset : timeFlippedAxes K M {a} =
      (Finset.univ.filter fun j : Fin (K + M) ↦ K ≤ j.val).erase a := by
    ext j
    simp only [timeFlippedAxes_def, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton, Finset.card_singleton, Finset.mem_erase]
    by_cases hja : j = a <;> simp [hja, and_comm]
  rw [hset, Finset.card_erase_of_mem (by simp [ha]), card_filter_le_right]

theorem hasParityFlip_singleton_timelike_iff {K M : ℕ} {a : Fin (K + M)} (ha : K ≤ a.val) :
    HasParityFlip K M {a} ↔ Odd K := by
  rw [hasParityFlip_def, card_parityFlippedAxes_singleton_timelike ha]

theorem hasTimeFlip_singleton_timelike_iff {K M : ℕ} {a : Fin (K + M)} (ha : K ≤ a.val) :
    HasTimeFlip K M {a} ↔ Even M := by
  rw [hasTimeFlip_def, card_timeFlippedAxes_singleton_timelike ha]
  have hM : 1 ≤ M := by omega
  rcases Nat.even_or_odd' M with ⟨q, hq | hq⟩
  · have hodd : Odd (M - 1) := ⟨q - 1, by omega⟩
    exact iff_of_true hodd ⟨q, by omega⟩
  · have hev : Even (M - 1) := ⟨q, by omega⟩
    exact iff_of_false (Nat.not_odd_iff_even.mpr hev) (Nat.not_even_iff_odd.mpr ⟨q, hq⟩)

/-- All 4 rows of Table 4 for a spacelike vector `X = γ_a`. -/
theorem table4_spacelike_rows {K M : ℕ} {a : Fin (K + M)} (ha : a.val < K) :
    ((Even K ∧ Even M) → (HasParityFlip K M {a} ∧ ¬HasTimeFlip K M {a})) ∧
    ((Odd K ∧ Odd M) → (¬HasParityFlip K M {a} ∧ HasTimeFlip K M {a})) ∧
    ((Even K ∧ Odd M) → (HasParityFlip K M {a} ∧ HasTimeFlip K M {a})) ∧
    ((Odd K ∧ Even M) → (¬HasParityFlip K M {a} ∧ ¬HasTimeFlip K M {a})) := by
  rw [hasParityFlip_singleton_spacelike_iff ha, hasTimeFlip_singleton_spacelike_iff ha]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨hK, hM⟩; exact ⟨hK, Nat.not_odd_iff_even.mpr hM⟩
  · rintro ⟨hK, hM⟩; exact ⟨Nat.not_even_iff_odd.mpr hK, hM⟩
  · exact fun h ↦ h
  · rintro ⟨hK, hM⟩; exact ⟨Nat.not_even_iff_odd.mpr hK, Nat.not_odd_iff_even.mpr hM⟩

/-- All 4 rows of Table 4 for a timelike vector `X = γ_m`. -/
theorem table4_timelike_rows {K M : ℕ} {a : Fin (K + M)} (ha : K ≤ a.val) :
    ((Even K ∧ Even M) → (¬HasParityFlip K M {a} ∧ HasTimeFlip K M {a})) ∧
    ((Odd K ∧ Odd M) → (HasParityFlip K M {a} ∧ ¬HasTimeFlip K M {a})) ∧
    ((Even K ∧ Odd M) → (¬HasParityFlip K M {a} ∧ ¬HasTimeFlip K M {a})) ∧
    ((Odd K ∧ Even M) → (HasParityFlip K M {a} ∧ HasTimeFlip K M {a})) := by
  rw [hasParityFlip_singleton_timelike_iff ha, hasTimeFlip_singleton_timelike_iff ha]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨hK, hM⟩; exact ⟨Nat.not_odd_iff_even.mpr hK, hM⟩
  · rintro ⟨hK, hM⟩; exact ⟨hK, Nat.not_even_iff_odd.mpr hM⟩
  · rintro ⟨hK, hM⟩; exact ⟨Nat.not_odd_iff_even.mpr hK, Nat.not_even_iff_odd.mpr hM⟩
  · exact fun h ↦ h

/-- Conceptual odd-`N` obstruction: untwisted conjugation `v ↦ u * ι v * u⁻¹` by any element
`u ∈ lipschitzGroup (realCliffordForm K M)` acts on vectors via an orthogonal transformation `g`,
whose determinant is ALWAYS `1` when `Odd (K + M)`. -/
theorem lipschitzGroup_untwisted_conj_eq_orthogonal {K M : ℕ}
    (u : lipschitzGroup (TauCeti.realCliffordForm K M)) :
    ∃ g : TauCeti.QuadraticMap.orthogonalGroup (TauCeti.realCliffordForm K M),
      (∀ v : Fin (K + M) → ℝ,
        ((u : (CliffordAlgebra (TauCeti.realCliffordForm K M))ˣ) : CliffordAlgebra _) *
            CliffordAlgebra.ι (TauCeti.realCliffordForm K M) v *
            ((((u : (CliffordAlgebra (TauCeti.realCliffordForm K M))ˣ)⁻¹ :
              (CliffordAlgebra _)ˣ) : CliffordAlgebra _)) =
          CliffordAlgebra.ι (TauCeti.realCliffordForm K M)
            ((g : (Fin (K + M) → ℝ) ≃ₗ[ℝ] (Fin (K + M) → ℝ)) v)) ∧
      (Odd (K + M) → QuadraticMap.orthogonalDet (TauCeti.realCliffordForm K M) g = 1) := by
  let _ : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
  obtain ⟨p, hp⟩ := lipschitzGroup.exists_mem_evenOdd u.2
  fin_cases p
  · have hev : ((u : (CliffordAlgebra (TauCeti.realCliffordForm K M))ˣ) :
        CliffordAlgebra (TauCeti.realCliffordForm K M)) ∈
        CliffordAlgebra.even (TauCeti.realCliffordForm K M) := by
      rw [← Subalgebra.mem_toSubmodule, CliffordAlgebra.even_toSubmodule]
      exact hp
    refine ⟨CliffordAlgebra.lipschitzToOrthogonal (TauCeti.realCliffordForm K M) u,
      fun v ↦ ?_, fun _ ↦ ?_⟩
    · rw [CliffordAlgebra.coe_lipschitzToOrthogonal_apply,
        CliffordAlgebra.ι_lipschitzVectorAction_apply, CliffordAlgebra.involute_eq_of_mem_even hp]
    · exact CliffordAlgebra.det_lipschitzToOrthogonal_eq_one_of_mem_even
        (TauCeti.realCliffordForm K M) u hev
  · refine ⟨QuadraticMap.negOrthogonal (TauCeti.realCliffordForm K M) *
        CliffordAlgebra.lipschitzToOrthogonal (TauCeti.realCliffordForm K M) u,
      fun v ↦ ?_, fun hodd ↦ ?_⟩
    · rw [Subgroup.coe_mul, mul_apply_eq_comp, QuadraticMap.coe_negOrthogonal,
        LinearEquiv.neg_apply, map_neg, CliffordAlgebra.coe_lipschitzToOrthogonal_apply,
        CliffordAlgebra.ι_lipschitzVectorAction_apply,
        CliffordAlgebra.involute_eq_of_mem_odd hp, neg_mul, neg_mul, neg_neg]
    · have hsep : (TauCeti.realCliffordForm K M).polarBilin.SeparatingLeft :=
        (QuadraticMap.nondegenerate_polar_iff.mpr
          (TauCeti.nondegenerate_realCliffordForm K M)).1
      have hsq := TauCeti.QuadraticMap.orthogonalDet_sq hsep
        (CliffordAlgebra.lipschitzToOrthogonal (TauCeti.realCliffordForm K M) u)
      have hsq_val : ((QuadraticMap.orthogonalDet (TauCeti.realCliffordForm K M)
          (CliffordAlgebra.lipschitzToOrthogonal (TauCeti.realCliffordForm K M) u) :
          ℝˣ) : ℝ) ^ 2 = 1 := by
        simpa [Units.ext_iff] using hsq
      have hne1 : QuadraticMap.orthogonalDet (TauCeti.realCliffordForm K M)
          (CliffordAlgebra.lipschitzToOrthogonal (TauCeti.realCliffordForm K M) u) ≠ 1 := by
        intro hdet
        have hev : ((u : (CliffordAlgebra (TauCeti.realCliffordForm K M))ˣ) :
            CliffordAlgebra (TauCeti.realCliffordForm K M)) ∈
            CliffordAlgebra.even (TauCeti.realCliffordForm K M) :=
          CliffordAlgebra.mem_even_of_det_lipschitzToOrthogonal_eq_one
            (TauCeti.realCliffordForm K M) u hdet
        have hmem0 : ((u : (CliffordAlgebra (TauCeti.realCliffordForm K M))ˣ) :
            CliffordAlgebra (TauCeti.realCliffordForm K M)) ∈
            CliffordAlgebra.evenOdd (TauCeti.realCliffordForm K M) 0 := by
          rw [← Subalgebra.mem_toSubmodule, CliffordAlgebra.even_toSubmodule] at hev
          exact hev
        have hzero : ((u : (CliffordAlgebra (TauCeti.realCliffordForm K M))ˣ) :
            CliffordAlgebra (TauCeti.realCliffordForm K M)) = 0 :=
          (Submodule.mem_bot ℝ).mp
            ((CliffordAlgebra.evenOdd_isCompl
              (TauCeti.realCliffordForm K M)).disjoint.le_bot ⟨hmem0, hp⟩)
        have h1 : (1 : CliffordAlgebra (TauCeti.realCliffordForm K M)) = 0 := by
          simpa [hzero] using (u : (CliffordAlgebra (TauCeti.realCliffordForm K M))ˣ).inv_mul
        have hfin : 0 < Module.finrank ℝ (CliffordAlgebra (TauCeti.realCliffordForm K M)) := by
          rw [TauCeti.finrank_cliffordAlgebra_realCliffordForm]; positivity
        have : Nontrivial (CliffordAlgebra (TauCeti.realCliffordForm K M)) :=
          Module.nontrivial_of_finrank_pos hfin
        exact one_ne_zero h1
      have hdetu : QuadraticMap.orthogonalDet (TauCeti.realCliffordForm K M)
          (CliffordAlgebra.lipschitzToOrthogonal (TauCeti.realCliffordForm K M) u) = -1 := by
        rcases sq_eq_one_iff.mp hsq_val with h | h
        · exact absurd (Units.ext h) hne1
        · exact Units.ext h
      have hdet_neg : QuadraticMap.orthogonalDet (TauCeti.realCliffordForm K M)
          (QuadraticMap.negOrthogonal (TauCeti.realCliffordForm K M)) = -1 := by
        apply Units.ext
        rw [QuadraticMap.orthogonalDet_apply, QuadraticMap.coe_negOrthogonal, LinearEquiv.coe_det]
        change LinearMap.det (-(LinearMap.id :
            (Fin (K + M) → ℝ) →ₗ[ℝ] (Fin (K + M) → ℝ))) = _
        rw [← neg_one_smul ℝ (LinearMap.id : (Fin (K + M) → ℝ) →ₗ[ℝ] (Fin (K + M) → ℝ)),
          LinearMap.det_smul, LinearMap.det_id, Module.finrank_pi,
          Fintype.card_fin, hodd.neg_one_pow, mul_one, Units.val_neg, Units.val_one]
      rw [map_mul, hdet_neg, hdetu, neg_mul_neg, one_mul]

/-! ### 2. Section 4.4: Odd-Dimensional Embeddings into `N + 1` in Arbitrary Signature `(K, M)` -/

/-- Index injection of `Fin (K + M)` into `Fin ((K + 1) + M)` skipping the spacelike scalar axis
`⟨K, by omega⟩`, preserving spacelike (`< K`) vs timelike (`≥ K`) indices. -/
def skipSpaceIdx (K M : ℕ) (i : Fin (K + M)) : Fin ((K + 1) + M) :=
  if i.val < K then ⟨i.val, by omega⟩ else ⟨i.val + 1, by omega⟩

private theorem skipSpaceIdx_ne (K M : ℕ) (i : Fin (K + M)) :
    skipSpaceIdx K M i ≠ ⟨K, by omega⟩ := by
  intro h
  have hv := congrArg Fin.val h
  simp only [skipSpaceIdx] at hv
  split_ifs at hv <;> simp at hv <;> omega

private theorem skipSpaceIdx_injective (K M : ℕ) : Function.Injective (skipSpaceIdx K M) := by
  intro i j hij
  have hv := congrArg Fin.val hij
  simp only [skipSpaceIdx] at hv
  split_ifs at hv <;> simp at hv <;> exact Fin.ext (by omega)

private theorem realCliffordWeight_skipSpaceIdx (K M : ℕ) (i : Fin (K + M)) :
    TauCeti.realCliffordWeight (K + 1) M (skipSpaceIdx K M i) =
      TauCeti.realCliffordWeight K M i := by
  dsimp [skipSpaceIdx]
  by_cases hi : i.val < K
  · simp only [hi, ↓reduceIte]
    rw [TauCeti.realCliffordWeight_of_lt hi,
      TauCeti.realCliffordWeight_of_lt (show (⟨i.val, by omega⟩ : Fin ((K + 1) + M)).val < K + 1
        by simp; omega)]
  · simp only [hi, ↓reduceIte]
    rw [TauCeti.realCliffordWeight_of_le (Nat.le_of_not_lt hi),
      TauCeti.realCliffordWeight_of_le (show K + 1 ≤ (⟨i.val + 1, by omega⟩ :
        Fin ((K + 1) + M)).val by simp; omega)]

private def skipSpaceEquiv (K M : ℕ) : Option (Fin (K + M)) ≃ Fin ((K + 1) + M) where
  toFun
    | none => ⟨K, by omega⟩
    | some i => skipSpaceIdx K M i
  invFun j :=
    if hlt : j.val < K then some ⟨j.val, by omega⟩
    else if heq : j.val = K then none
    else some ⟨j.val - 1, by omega⟩
  left_inv x := by
    cases x with
    | none => simp
    | some i =>
      dsimp [skipSpaceIdx]
      by_cases hi : i.val < K
      · simp [hi]
      · have hlt1 : ¬ (i.val + 1 < K) := by omega
        have heq1 : ¬ (i.val + 1 = K) := by omega
        simp [hi, hlt1, heq1]
  right_inv j := by
    simp only [skipSpaceIdx]
    by_cases hlt : j.val < K
    · simp [hlt]
    · by_cases heq : j.val = K
      · simp [heq, Fin.ext_iff]
      · have hk1 : ¬ (j.val - 1 < K) := by omega
        simp [hlt, heq, hk1, Fin.ext_iff]; omega

/-- Linear embedding of `Fin (K + M) → ℝ` into `Fin ((K + 1) + M) → ℝ` inserting a spacelike
scalar coordinate at index `K`. -/
def skipSpaceLinear (K M : ℕ) : (Fin (K + M) → ℝ) →ₗ[ℝ] (Fin ((K + 1) + M) → ℝ) where
  toFun v := ∑ i : Fin (K + M), v i • Pi.single (skipSpaceIdx K M i) 1
  map_add' u v := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c v := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul]

theorem skipSpaceLinear_def (K M : ℕ) (v : Fin (K + M) → ℝ) :
    skipSpaceLinear K M v = ∑ i : Fin (K + M), v i • Pi.single (skipSpaceIdx K M i) 1 := (rfl)

@[simp]
theorem skipSpaceLinear_apply_idx (K M : ℕ) (v : Fin (K + M) → ℝ) (i : Fin (K + M)) :
    skipSpaceLinear K M v (skipSpaceIdx K M i) = v i := by
  rw [skipSpaceLinear_def, Finset.sum_apply, Finset.sum_eq_single i]
  · simp
  · intro b _ hb
    simp [((skipSpaceIdx_injective K M).ne hb).symm]
  · intro h; exact absurd (Finset.mem_univ i) h

@[simp]
theorem skipSpaceLinear_apply_self (K M : ℕ) (v : Fin (K + M) → ℝ) :
    skipSpaceLinear K M v ⟨K, by omega⟩ = 0 := by
  rw [skipSpaceLinear_def, Finset.sum_apply]
  exact Finset.sum_eq_zero fun i _ ↦ by simp [(skipSpaceIdx_ne K M i).symm]

@[simp]
theorem skipSpaceLinear_single (K M : ℕ) (i : Fin (K + M)) (c : ℝ) :
    skipSpaceLinear K M (Pi.single i c) = Pi.single (skipSpaceIdx K M i) c := by
  rw [skipSpaceLinear_def, Finset.sum_eq_single i]
  · ext j; simp [Pi.single_apply]
  · intro b _ hb; simp [hb]
  · intro h; exact absurd (Finset.mem_univ i) h

/-- Quadratic isometry embedding `TauCeti.realCliffordForm K M` into
`TauCeti.realCliffordForm (K + 1) M` skipping the spacelike scalar axis `⟨K, by omega⟩`. -/
def skipSpaceIsometry (K M : ℕ) :
    TauCeti.realCliffordForm K M →qᵢ TauCeti.realCliffordForm (K + 1) M where
  toLinearMap := skipSpaceLinear K M
  map_app' v := by
    change TauCeti.realCliffordForm (K + 1) M (skipSpaceLinear K M v) =
      TauCeti.realCliffordForm K M v
    rw [TauCeti.realCliffordForm_apply, TauCeti.realCliffordForm_apply,
      ← Fintype.sum_equiv (skipSpaceEquiv K M) (fun x ↦
        TauCeti.realCliffordWeight (K + 1) M (skipSpaceEquiv K M x) *
          (skipSpaceLinear K M v (skipSpaceEquiv K M x) *
            skipSpaceLinear K M v (skipSpaceEquiv K M x))) _ (fun _ ↦ rfl),
      Fintype.sum_option]
    dsimp [skipSpaceEquiv]
    simp only [skipSpaceLinear_apply_self, mul_zero, zero_add, skipSpaceLinear_apply_idx,
      realCliffordWeight_skipSpaceIdx]

theorem skipSpaceIsometry_apply (K M : ℕ) (v : Fin (K + M) → ℝ) :
    skipSpaceIsometry K M v = skipSpaceLinear K M v := (rfl)

/-- Group homomorphism `Spin(K, M) →* Spin(K + 1, M)` fixing the spacelike scalar axis `K`. -/
def skipSpaceSpinHom (K M : ℕ) :
    spinGroup (TauCeti.realCliffordForm K M) →*
      spinGroup (TauCeti.realCliffordForm (K + 1) M) :=
  (skipSpaceIsometry K M).spinGroupMap

theorem skipSpaceSpinHom_def (K M : ℕ) :
    skipSpaceSpinHom K M = (skipSpaceIsometry K M).spinGroupMap := (rfl)

private theorem isOrtho_skipSpace_scalarAxis (K M : ℕ) (v : Fin (K + M) → ℝ) :
    (TauCeti.realCliffordForm (K + 1) M).IsOrtho
      (skipSpaceIsometry K M v) (Pi.single ⟨K, by omega⟩ 1) := by
  rw [QuadraticMap.isOrtho_def, TauCeti.realCliffordForm_apply, TauCeti.realCliffordForm_apply,
    TauCeti.realCliffordForm_apply]
  have hsum : ∀ f : Fin ((K + 1) + M) → ℝ,
      ∑ j : Fin ((K + 1) + M), f j =
        f ⟨K, by omega⟩ + ∑ i : Fin (K + M), f (skipSpaceIdx K M i) := fun f ↦ by
    rw [← Fintype.sum_equiv (skipSpaceEquiv K M) (fun x ↦ f (skipSpaceEquiv K M x)) _
      (fun _ ↦ rfl), Fintype.sum_option]
    rfl
  rw [hsum, hsum, hsum]
  have hδ : ∀ i : Fin (K + M),
      (Pi.single ⟨K, by omega⟩ (1 : ℝ) : Fin ((K + 1) + M) → ℝ) (skipSpaceIdx K M i) = 0 :=
    fun i ↦ by simp [skipSpaceIdx_ne K M i]
  simp only [Pi.add_apply, skipSpaceIsometry_apply, skipSpaceLinear_apply_self, zero_add,
    skipSpaceLinear_apply_idx, Pi.single_eq_same, hδ, Finset.sum_const_zero, add_zero, mul_zero,
    mul_one, add_comm]

/-- Under `skipSpaceSpinHom K M`, every embedded `Spin(K, M)` rotor fixes the spacelike scalar
basis vector `Pi.single ⟨K, by omega⟩ 1`. -/
theorem spinVectorAction_skipSpaceSpinHom_self (K M : ℕ)
    (R : spinGroup (TauCeti.realCliffordForm K M)) :
    let _ : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
    CliffordAlgebra.spinVectorAction (TauCeti.realCliffordForm (K + 1) M)
        (skipSpaceSpinHom K M R) (Pi.single ⟨K, by omega⟩ 1) =
      Pi.single ⟨K, by omega⟩ 1 := by
  let _ : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
  apply CliffordAlgebra.spinVectorAction_eq_of_mul_ι_eq
  rw [skipSpaceSpinHom_def, QuadraticMap.Isometry.coe_spinGroupMap_apply]
  have hx : (R : CliffordAlgebra (TauCeti.realCliffordForm K M)) ∈
      CliffordAlgebra.even (TauCeti.realCliffordForm K M) := spinGroup.mem_even R.2
  rw [← Subalgebra.mem_toSubmodule, CliffordAlgebra.even_toSubmodule] at hx
  let sAx : Fin ((K + 1) + M) := ⟨K, by omega⟩
  have hanti : ∀ m : Fin (K + M) → ℝ,
      CliffordAlgebra.ι (TauCeti.realCliffordForm (K + 1) M) (skipSpaceIsometry K M m) *
        CliffordAlgebra.ι _ (Pi.single sAx 1) =
        -(CliffordAlgebra.ι _ (Pi.single sAx 1) *
          CliffordAlgebra.ι _ (skipSpaceIsometry K M m)) := fun m ↦
    CliffordAlgebra.ι_mul_ι_comm_of_isOrtho (isOrtho_skipSpace_scalarAxis K M m)
  revert hx
  generalize (R : CliffordAlgebra (TauCeti.realCliffordForm K M)) = r0
  intro hx
  change CliffordAlgebra.map (skipSpaceIsometry K M) r0 *
      CliffordAlgebra.ι (TauCeti.realCliffordForm (K + 1) M) (Pi.single sAx 1) =
    CliffordAlgebra.ι (TauCeti.realCliffordForm (K + 1) M) (Pi.single sAx 1) *
      CliffordAlgebra.map (skipSpaceIsometry K M) r0
  induction r0, hx using CliffordAlgebra.even_induction with
  | algebraMap r => simp [Algebra.commutes]
  | add x y _ _ ihx ihy => simp [map_add, add_mul, mul_add, ihx, ihy]
  | ι_mul_ι_mul m₁ m₂ x _ ih =>
    simp only [map_mul, CliffordAlgebra.map_apply_ι]
    calc _ = (CliffordAlgebra.ι _ (skipSpaceIsometry K M m₁) *
            CliffordAlgebra.ι _ (skipSpaceIsometry K M m₂)) *
            (CliffordAlgebra.map (skipSpaceIsometry K M) x *
              CliffordAlgebra.ι _ (Pi.single sAx 1)) := by simp only [mul_assoc]
      _ = (CliffordAlgebra.ι _ (skipSpaceIsometry K M m₁) *
            CliffordAlgebra.ι _ (skipSpaceIsometry K M m₂)) *
            (CliffordAlgebra.ι _ (Pi.single sAx 1) *
              CliffordAlgebra.map (skipSpaceIsometry K M) x) := by rw [ih]
      _ = CliffordAlgebra.ι _ (Pi.single sAx 1) *
            ((CliffordAlgebra.ι _ (skipSpaceIsometry K M m₁) *
              CliffordAlgebra.ι _ (skipSpaceIsometry K M m₂)) *
              CliffordAlgebra.map (skipSpaceIsometry K M) x) := by
          rw [← mul_assoc _ (CliffordAlgebra.ι _ (Pi.single sAx 1)),
            mul_assoc (CliffordAlgebra.ι _ (skipSpaceIsometry K M m₁)), hanti m₂, mul_neg,
            ← mul_assoc, hanti m₁]
          simp only [neg_mul, neg_neg, mul_assoc]

/-- Conjugating any vector embedded via `skipSpaceIsometry K M` by the spacelike scalar axis unit
`sigBasisUnit (K + 1) M ⟨K, by omega⟩` negates it.
-/
theorem scalarSpaceAxis_conj_skipSpace (K M : ℕ) (v : Fin (K + M) → ℝ) :
    (sigBasisUnit (K + 1) M ⟨K, by omega⟩ :
        CliffordAlgebra (TauCeti.realCliffordForm (K + 1) M)) *
        CliffordAlgebra.ι (TauCeti.realCliffordForm (K + 1) M) (skipSpaceIsometry K M v) *
        ((sigBasisUnit (K + 1) M ⟨K, by omega⟩)⁻¹).val =
      -(CliffordAlgebra.ι (TauCeti.realCliffordForm (K + 1) M) (skipSpaceIsometry K M v)) := by
  have hanti : CliffordAlgebra.ι (TauCeti.realCliffordForm (K + 1) M) (Pi.single ⟨K, by omega⟩ 1) *
      CliffordAlgebra.ι (TauCeti.realCliffordForm (K + 1) M) (skipSpaceIsometry K M v) =
      -(CliffordAlgebra.ι _ (skipSpaceIsometry K M v) *
        CliffordAlgebra.ι _ (Pi.single ⟨K, by omega⟩ 1)) :=
    CliffordAlgebra.ι_mul_ι_comm_of_isOrtho (isOrtho_skipSpace_scalarAxis K M v).symm
  have hmul : CliffordAlgebra.ι (TauCeti.realCliffordForm (K + 1) M) (Pi.single ⟨K, by omega⟩ 1) *
      ((sigBasisUnit (K + 1) M ⟨K, by omega⟩)⁻¹).val = 1 := by
    simp [sigBasisUnit_val]
  rw [sigBasisUnit_val, hanti, neg_mul, mul_assoc, hmul, mul_one]

/-- Index injection of `Fin (K + M)` into `Fin (K + (M + 1))` skipping the timelike scalar axis
`⟨K + M, by omega⟩`. -/
def skipTimeIdx (K M : ℕ) (i : Fin (K + M)) : Fin (K + (M + 1)) :=
  ⟨i.val, by omega⟩

private theorem skipTimeIdx_ne (K M : ℕ) (i : Fin (K + M)) :
    skipTimeIdx K M i ≠ ⟨K + M, by omega⟩ := by
  intro h
  have hv := congrArg Fin.val h
  simp only [skipTimeIdx] at hv
  omega

private theorem skipTimeIdx_injective (K M : ℕ) : Function.Injective (skipTimeIdx K M) := by
  intro i j hij
  exact Fin.ext (by simpa [skipTimeIdx] using congrArg Fin.val hij)

private theorem realCliffordWeight_skipTimeIdx (K M : ℕ) (i : Fin (K + M)) :
    TauCeti.realCliffordWeight K (M + 1) (skipTimeIdx K M i) =
      TauCeti.realCliffordWeight K M i := by
  dsimp [skipTimeIdx]
  by_cases hi : i.val < K
  · rw [TauCeti.realCliffordWeight_of_lt hi,
      TauCeti.realCliffordWeight_of_lt (show (⟨i.val, by omega⟩ : Fin (K + (M + 1))).val < K
        by simp; omega)]
  · rw [TauCeti.realCliffordWeight_of_le (Nat.le_of_not_lt hi),
      TauCeti.realCliffordWeight_of_le (show K ≤ (⟨i.val, by omega⟩ : Fin (K + (M + 1))).val
        by simp; omega)]

private def skipTimeEquiv (K M : ℕ) : Option (Fin (K + M)) ≃ Fin (K + (M + 1)) where
  toFun
    | none => ⟨K + M, by omega⟩
    | some i => skipTimeIdx K M i
  invFun j := if hlt : j.val < K + M then some ⟨j.val, hlt⟩ else none
  left_inv x := by
    cases x with
    | none => simp
    | some i => simp only [skipTimeIdx]; simp [i.isLt]
  right_inv j := by
    simp only [skipTimeIdx]
    by_cases hlt : j.val < K + M
    · simp [hlt]
    · simp [hlt, Fin.ext_iff]; omega

/-- Linear embedding of `Fin (K + M) → ℝ` into `Fin (K + (M + 1)) → ℝ` inserting a timelike
scalar coordinate at index `K + M`. -/
def skipTimeLinear (K M : ℕ) : (Fin (K + M) → ℝ) →ₗ[ℝ] (Fin (K + (M + 1)) → ℝ) where
  toFun v := ∑ i : Fin (K + M), v i • Pi.single (skipTimeIdx K M i) 1
  map_add' u v := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c v := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul]

theorem skipTimeLinear_def (K M : ℕ) (v : Fin (K + M) → ℝ) :
    skipTimeLinear K M v = ∑ i : Fin (K + M), v i • Pi.single (skipTimeIdx K M i) 1 := (rfl)

@[simp]
theorem skipTimeLinear_apply_idx (K M : ℕ) (v : Fin (K + M) → ℝ) (i : Fin (K + M)) :
    skipTimeLinear K M v (skipTimeIdx K M i) = v i := by
  rw [skipTimeLinear_def, Finset.sum_apply, Finset.sum_eq_single i]
  · simp
  · intro b _ hb
    simp [((skipTimeIdx_injective K M).ne hb).symm]
  · intro h; exact absurd (Finset.mem_univ i) h

@[simp]
theorem skipTimeLinear_apply_self (K M : ℕ) (v : Fin (K + M) → ℝ) :
    skipTimeLinear K M v ⟨K + M, by omega⟩ = 0 := by
  rw [skipTimeLinear_def, Finset.sum_apply]
  exact Finset.sum_eq_zero fun i _ ↦ by simp [(skipTimeIdx_ne K M i).symm]

@[simp]
theorem skipTimeLinear_single (K M : ℕ) (i : Fin (K + M)) (c : ℝ) :
    skipTimeLinear K M (Pi.single i c) = Pi.single (skipTimeIdx K M i) c := by
  rw [skipTimeLinear_def, Finset.sum_eq_single i]
  · ext j; simp [Pi.single_apply]
  · intro b _ hb; simp [hb]
  · intro h; exact absurd (Finset.mem_univ i) h

/-- Quadratic isometry embedding `TauCeti.realCliffordForm K M` into
`TauCeti.realCliffordForm K (M + 1)` skipping the timelike scalar axis `⟨K + M, by omega⟩`. -/
def skipTimeIsometry (K M : ℕ) :
    TauCeti.realCliffordForm K M →qᵢ TauCeti.realCliffordForm K (M + 1) where
  toLinearMap := skipTimeLinear K M
  map_app' v := by
    change TauCeti.realCliffordForm K (M + 1) (skipTimeLinear K M v) =
      TauCeti.realCliffordForm K M v
    rw [TauCeti.realCliffordForm_apply, TauCeti.realCliffordForm_apply,
      ← Fintype.sum_equiv (skipTimeEquiv K M) (fun x ↦
        TauCeti.realCliffordWeight K (M + 1) (skipTimeEquiv K M x) *
          (skipTimeLinear K M v (skipTimeEquiv K M x) *
            skipTimeLinear K M v (skipTimeEquiv K M x))) _ (fun _ ↦ rfl),
      Fintype.sum_option]
    dsimp [skipTimeEquiv]
    simp only [skipTimeLinear_apply_self, mul_zero, zero_add, skipTimeLinear_apply_idx,
      realCliffordWeight_skipTimeIdx]

theorem skipTimeIsometry_apply (K M : ℕ) (v : Fin (K + M) → ℝ) :
    skipTimeIsometry K M v = skipTimeLinear K M v := (rfl)

/-- Group homomorphism `Spin(K, M) →* Spin(K, M + 1)` fixing the timelike scalar axis `K + M`. -/
def skipTimeSpinHom (K M : ℕ) :
    spinGroup (TauCeti.realCliffordForm K M) →*
      spinGroup (TauCeti.realCliffordForm K (M + 1)) :=
  (skipTimeIsometry K M).spinGroupMap

theorem skipTimeSpinHom_def (K M : ℕ) :
    skipTimeSpinHom K M = (skipTimeIsometry K M).spinGroupMap := (rfl)

private theorem isOrtho_skipTime_scalarAxis (K M : ℕ) (v : Fin (K + M) → ℝ) :
    (TauCeti.realCliffordForm K (M + 1)).IsOrtho
      (skipTimeIsometry K M v) (Pi.single ⟨K + M, by omega⟩ 1) := by
  rw [QuadraticMap.isOrtho_def, TauCeti.realCliffordForm_apply, TauCeti.realCliffordForm_apply,
    TauCeti.realCliffordForm_apply]
  have hsum : ∀ f : Fin (K + (M + 1)) → ℝ,
      ∑ j : Fin (K + (M + 1)), f j =
        f ⟨K + M, by omega⟩ + ∑ i : Fin (K + M), f (skipTimeIdx K M i) := fun f ↦ by
    rw [← Fintype.sum_equiv (skipTimeEquiv K M) (fun x ↦ f (skipTimeEquiv K M x)) _
      (fun _ ↦ rfl), Fintype.sum_option]
    rfl
  rw [hsum, hsum, hsum]
  have hδ : ∀ i : Fin (K + M),
      (Pi.single ⟨K + M, by omega⟩ (1 : ℝ) : Fin (K + (M + 1)) → ℝ) (skipTimeIdx K M i) = 0 :=
    fun i ↦ by simp [skipTimeIdx_ne K M i]
  simp only [Pi.add_apply, skipTimeIsometry_apply, skipTimeLinear_apply_self, zero_add,
    skipTimeLinear_apply_idx, Pi.single_eq_same, hδ, Finset.sum_const_zero, add_zero, mul_zero,
    mul_one, add_comm]

/-- Under `skipTimeSpinHom K M`, every embedded `Spin(K, M)` rotor fixes the timelike scalar
basis vector `Pi.single ⟨K + M, by omega⟩ 1`. -/
theorem spinVectorAction_skipTimeSpinHom_self (K M : ℕ)
    (R : spinGroup (TauCeti.realCliffordForm K M)) :
    let _ : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
    CliffordAlgebra.spinVectorAction (TauCeti.realCliffordForm K (M + 1))
        (skipTimeSpinHom K M R) (Pi.single ⟨K + M, by omega⟩ 1) =
      Pi.single ⟨K + M, by omega⟩ 1 := by
  let _ : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
  apply CliffordAlgebra.spinVectorAction_eq_of_mul_ι_eq
  rw [skipTimeSpinHom_def, QuadraticMap.Isometry.coe_spinGroupMap_apply]
  have hx : (R : CliffordAlgebra (TauCeti.realCliffordForm K M)) ∈
      CliffordAlgebra.even (TauCeti.realCliffordForm K M) := spinGroup.mem_even R.2
  rw [← Subalgebra.mem_toSubmodule, CliffordAlgebra.even_toSubmodule] at hx
  let tAx : Fin (K + (M + 1)) := ⟨K + M, by omega⟩
  have hanti : ∀ m : Fin (K + M) → ℝ,
      CliffordAlgebra.ι (TauCeti.realCliffordForm K (M + 1)) (skipTimeIsometry K M m) *
        CliffordAlgebra.ι _ (Pi.single tAx 1) =
        -(CliffordAlgebra.ι _ (Pi.single tAx 1) *
          CliffordAlgebra.ι _ (skipTimeIsometry K M m)) := fun m ↦
    CliffordAlgebra.ι_mul_ι_comm_of_isOrtho (isOrtho_skipTime_scalarAxis K M m)
  revert hx
  generalize (R : CliffordAlgebra (TauCeti.realCliffordForm K M)) = r0
  intro hx
  change CliffordAlgebra.map (skipTimeIsometry K M) r0 *
      CliffordAlgebra.ι (TauCeti.realCliffordForm K (M + 1)) (Pi.single tAx 1) =
    CliffordAlgebra.ι (TauCeti.realCliffordForm K (M + 1)) (Pi.single tAx 1) *
      CliffordAlgebra.map (skipTimeIsometry K M) r0
  induction r0, hx using CliffordAlgebra.even_induction with
  | algebraMap r => simp [Algebra.commutes]
  | add x y _ _ ihx ihy => simp [map_add, add_mul, mul_add, ihx, ihy]
  | ι_mul_ι_mul m₁ m₂ x _ ih =>
    simp only [map_mul, CliffordAlgebra.map_apply_ι]
    calc _ = (CliffordAlgebra.ι _ (skipTimeIsometry K M m₁) *
            CliffordAlgebra.ι _ (skipTimeIsometry K M m₂)) *
            (CliffordAlgebra.map (skipTimeIsometry K M) x *
              CliffordAlgebra.ι _ (Pi.single tAx 1)) := by simp only [mul_assoc]
      _ = (CliffordAlgebra.ι _ (skipTimeIsometry K M m₁) *
            CliffordAlgebra.ι _ (skipTimeIsometry K M m₂)) *
            (CliffordAlgebra.ι _ (Pi.single tAx 1) *
              CliffordAlgebra.map (skipTimeIsometry K M) x) := by rw [ih]
      _ = CliffordAlgebra.ι _ (Pi.single tAx 1) *
            ((CliffordAlgebra.ι _ (skipTimeIsometry K M m₁) *
              CliffordAlgebra.ι _ (skipTimeIsometry K M m₂)) *
              CliffordAlgebra.map (skipTimeIsometry K M) x) := by
          rw [← mul_assoc _ (CliffordAlgebra.ι _ (Pi.single tAx 1)),
            mul_assoc (CliffordAlgebra.ι _ (skipTimeIsometry K M m₁)), hanti m₂, mul_neg,
            ← mul_assoc, hanti m₁]
          simp only [neg_mul, neg_neg, mul_assoc]

/-- Conjugating any vector embedded via `skipTimeIsometry K M` by the timelike scalar axis unit
`sigBasisUnit K (M + 1) ⟨K + M, by omega⟩` negates it. -/
theorem scalarTimeAxis_conj_skipTime (K M : ℕ) (v : Fin (K + M) → ℝ) :
    (sigBasisUnit K (M + 1) ⟨K + M, by omega⟩ :
        CliffordAlgebra (TauCeti.realCliffordForm K (M + 1))) *
        CliffordAlgebra.ι (TauCeti.realCliffordForm K (M + 1)) (skipTimeIsometry K M v) *
        ((sigBasisUnit K (M + 1) ⟨K + M, by omega⟩)⁻¹).val =
      -(CliffordAlgebra.ι (TauCeti.realCliffordForm K (M + 1)) (skipTimeIsometry K M v)) := by
  have hanti :
      CliffordAlgebra.ι (TauCeti.realCliffordForm K (M + 1)) (Pi.single ⟨K + M, by omega⟩ 1) *
        CliffordAlgebra.ι (TauCeti.realCliffordForm K (M + 1)) (skipTimeIsometry K M v) =
      -(CliffordAlgebra.ι _ (skipTimeIsometry K M v) *
        CliffordAlgebra.ι _ (Pi.single ⟨K + M, by omega⟩ 1)) :=
    CliffordAlgebra.ι_mul_ι_comm_of_isOrtho (isOrtho_skipTime_scalarAxis K M v).symm
  have hmul :
      CliffordAlgebra.ι (TauCeti.realCliffordForm K (M + 1)) (Pi.single ⟨K + M, by omega⟩ 1) *
        ((sigBasisUnit K (M + 1) ⟨K + M, by omega⟩)⁻¹).val = 1 := by
    simp [sigBasisUnit_val]
  rw [sigBasisUnit_val, hanti, neg_mul, mul_assoc, hmul, mul_one]

/-- When `K + M` is odd and `K` is odd (`M` even), the spacelike scalar axis `⟨K, by omega⟩` in
`Cl(K + 1, M)` realizes a pure parity reversal `P` (`HasParityFlip ∧ ¬HasTimeFlip`). -/
theorem skipSpace_scalarAxis_parity_of_odd {K M : ℕ} (hKM : Odd (K + M)) (hK : Odd K) :
    HasParityFlip (K + 1) M {⟨K, by omega⟩} ∧ ¬HasTimeFlip (K + 1) M {⟨K, by omega⟩} := by
  have hM : Even M := by obtain ⟨a, ha⟩ := hKM; obtain ⟨b, hb⟩ := hK; exact ⟨a - b, by omega⟩
  have hK1 : Even (K + 1) := by obtain ⟨b, hb⟩ := hK; exact ⟨b + 1, by omega⟩
  exact (table4_spacelike_rows (K := K + 1) (M := M) (a := ⟨K, by omega⟩) (by simp)).1
    ⟨hK1, hM⟩

/-- When `K + M` is odd and `K` is even (`M` odd), the spacelike scalar axis `⟨K, by omega⟩` in
`Cl(K + 1, M)` realizes a pure time reversal `T` (`¬HasParityFlip ∧ HasTimeFlip`). -/
theorem skipSpace_scalarAxis_time_of_even {K M : ℕ} (hKM : Odd (K + M)) (hK : Even K) :
    ¬HasParityFlip (K + 1) M {⟨K, by omega⟩} ∧ HasTimeFlip (K + 1) M {⟨K, by omega⟩} := by
  have hM : Odd M := by obtain ⟨a, ha⟩ := hKM; obtain ⟨b, hb⟩ := hK; exact ⟨a - b, by omega⟩
  have hK1 : Odd (K + 1) := by obtain ⟨b, hb⟩ := hK; exact ⟨b, by omega⟩
  exact (table4_spacelike_rows (K := K + 1) (M := M) (a := ⟨K, by omega⟩) (by simp)).2.1
    ⟨hK1, hM⟩

/-- When `K + M` is odd and `K` is odd (`M` even), the timelike scalar axis `⟨K + M, by omega⟩`
in `Cl(K, M + 1)` realizes a pure parity reversal `P` (`HasParityFlip ∧ ¬HasTimeFlip`). -/
theorem skipTime_scalarAxis_parity_of_odd {K M : ℕ} (hKM : Odd (K + M)) (hK : Odd K) :
    HasParityFlip K (M + 1) {⟨K + M, by omega⟩} ∧
      ¬HasTimeFlip K (M + 1) {⟨K + M, by omega⟩} := by
  have hM : Even M := by obtain ⟨a, ha⟩ := hKM; obtain ⟨b, hb⟩ := hK; exact ⟨a - b, by omega⟩
  have hM1 : Odd (M + 1) := by obtain ⟨b, hb⟩ := hM; exact ⟨b, by omega⟩
  exact (table4_timelike_rows (K := K) (M := M + 1) (a := ⟨K + M, by omega⟩) (by simp)).2.1
    ⟨hK, hM1⟩

/-- When `K + M` is odd and `K` is even (`M` odd), the timelike scalar axis `⟨K + M, by omega⟩`
in `Cl(K, M + 1)` realizes a pure time reversal `T` (`¬HasParityFlip ∧ HasTimeFlip`). -/
theorem skipTime_scalarAxis_time_of_even {K M : ℕ} (hKM : Odd (K + M)) (hK : Even K) :
    ¬HasParityFlip K (M + 1) {⟨K + M, by omega⟩} ∧
      HasTimeFlip K (M + 1) {⟨K + M, by omega⟩} := by
  have hM : Odd M := by obtain ⟨a, ha⟩ := hKM; obtain ⟨b, hb⟩ := hK; exact ⟨a - b, by omega⟩
  have hM1 : Even (M + 1) := by obtain ⟨b, hb⟩ := hM; exact ⟨b + 1, by omega⟩
  exact (table4_timelike_rows (K := K) (M := M + 1) (a := ⟨K + M, by omega⟩) (by simp)).1
    ⟨hK, hM1⟩

/-- Linear embedding of `Fin N → ℝ` into `Fin (N + 1) → ℝ` skipping coordinate `skip`. -/
def skipAxisLinear (N : ℕ) (skip : Fin (N + 1)) : (Fin N → ℝ) →ₗ[ℝ] (Fin (N + 1) → ℝ) where
  toFun v := ∑ i : Fin N, v i • Pi.single (skip.succAbove i) 1
  map_add' u v := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c v := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul]

theorem skipAxisLinear_def (N : ℕ) (skip : Fin (N + 1)) (v : Fin N → ℝ) :
    skipAxisLinear N skip v = ∑ i : Fin N, v i • Pi.single (skip.succAbove i) 1 := (rfl)

@[simp]
theorem skipAxisLinear_apply_succAbove (N : ℕ) (skip : Fin (N + 1)) (v : Fin N → ℝ) (i : Fin N) :
    skipAxisLinear N skip v (skip.succAbove i) = v i := by
  rw [skipAxisLinear_def, Finset.sum_apply, Finset.sum_eq_single i]
  · simp
  · intro b _ hb
    simp [(Fin.succAbove_right_injective.ne hb).symm]
  · intro h; exact absurd (Finset.mem_univ i) h

@[simp]
theorem skipAxisLinear_apply_self (N : ℕ) (skip : Fin (N + 1)) (v : Fin N → ℝ) :
    skipAxisLinear N skip v skip = 0 := by
  rw [skipAxisLinear_def, Finset.sum_apply]
  exact Finset.sum_eq_zero fun i _ ↦ by
    simp [(Fin.succAbove_ne skip i).symm]

@[simp]
theorem skipAxisLinear_single (N : ℕ) (skip : Fin (N + 1)) (i : Fin N) (c : ℝ) :
    skipAxisLinear N skip (Pi.single i c) = Pi.single (skip.succAbove i) c := by
  rw [skipAxisLinear_def, Finset.sum_eq_single i]
  · ext j; simp [Pi.single_apply]
  · intro b _ hb; simp [hb]
  · intro h; exact absurd (Finset.mem_univ i) h

/-- Quadratic isometry embedding `(Fin N → ℝ)` into `(Fin (N + 1) → ℝ)` skipping `skip`. -/
def skipAxisIsometry (N : ℕ) (skip : Fin (N + 1)) :
    TauCeti.realCliffordForm N 0 →qᵢ TauCeti.realCliffordForm (N + 1) 0 where
  toLinearMap := skipAxisLinear N skip
  map_app' v := by
    change TauCeti.realCliffordForm (N + 1) 0 (skipAxisLinear N skip v) =
      TauCeti.realCliffordForm N 0 v
    rw [TauCeti.realCliffordForm_apply, TauCeti.realCliffordForm_apply,
      Fin.sum_univ_succAbove _ skip, skipAxisLinear_apply_self, mul_zero, mul_zero, zero_add]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [TauCeti.realCliffordWeight_of_lt (by omega), TauCeti.realCliffordWeight_of_lt (by omega),
      skipAxisLinear_apply_succAbove]

theorem skipAxisIsometry_apply (N : ℕ) (skip : Fin (N + 1)) (v : Fin N → ℝ) :
    skipAxisIsometry N skip v = skipAxisLinear N skip v := (rfl)

/-- Induced group homomorphism `Spin(N) →* Spin(N + 1)` fixing the axis `skip`. -/
def skipAxisSpinHom (N : ℕ) (skip : Fin (N + 1)) :
    spinGroup (TauCeti.realCliffordForm N 0) →*
      spinGroup (TauCeti.realCliffordForm (N + 1) 0) :=
  (skipAxisIsometry N skip).spinGroupMap

theorem skipAxisSpinHom_def (N : ℕ) (skip : Fin (N + 1)) :
    skipAxisSpinHom N skip = (skipAxisIsometry N skip).spinGroupMap := (rfl)

/-- Embedding of `Spin(2n + 1)` into `Spin(2n + 2)` treating `γ_N` (`2n`) as a scalar axis. -/
def scalarEmbedSkipOddIsometry (n : ℕ) :
    TauCeti.realCliffordForm (2 * n + 1) 0 →qᵢ TauCeti.realCliffordForm (2 * (n + 1)) 0 :=
  skipAxisIsometry (2 * n + 1) ⟨2 * n, by omega⟩

/-- Embedding of `Spin(2n + 1)` into `Spin(2n + 2)` treating `γ_{N+1}` (`2n + 1`) as scalar. -/
def scalarEmbedSkipEvenIsometry (n : ℕ) :
    TauCeti.realCliffordForm (2 * n + 1) 0 →qᵢ TauCeti.realCliffordForm (2 * (n + 1)) 0 :=
  skipAxisIsometry (2 * n + 1) ⟨2 * n + 1, by omega⟩

/-- `Spin(2n + 1) →* Spin(2n + 2)` avoiding the odd axis `2 * n` (`γ_N`). -/
def scalarEmbedSkipOddSpin (n : ℕ) :
    spinGroup (TauCeti.realCliffordForm (2 * n + 1) 0) →*
      spinGroup (TauCeti.realCliffordForm (2 * (n + 1)) 0) :=
  (scalarEmbedSkipOddIsometry n).spinGroupMap

/-- `Spin(2n + 1) →* Spin(2n + 2)` avoiding the extra axis `2 * n + 1` (`γ_{N+1}`). -/
def scalarEmbedSkipEvenSpin (n : ℕ) :
    spinGroup (TauCeti.realCliffordForm (2 * n + 1) 0) →*
      spinGroup (TauCeti.realCliffordForm (2 * (n + 1)) 0) :=
  (scalarEmbedSkipEvenIsometry n).spinGroupMap

theorem scalarEmbedSkipOddIsometry_def (n : ℕ) :
    scalarEmbedSkipOddIsometry n = skipAxisIsometry (2 * n + 1) ⟨2 * n, by omega⟩ := (rfl)

theorem scalarEmbedSkipEvenIsometry_def (n : ℕ) :
    scalarEmbedSkipEvenIsometry n = skipAxisIsometry (2 * n + 1) ⟨2 * n + 1, by omega⟩ := (rfl)

theorem scalarEmbedSkipOddSpin_def (n : ℕ) :
    scalarEmbedSkipOddSpin n = (scalarEmbedSkipOddIsometry n).spinGroupMap := (rfl)

theorem scalarEmbedSkipEvenSpin_def (n : ℕ) :
    scalarEmbedSkipEvenSpin n = (scalarEmbedSkipEvenIsometry n).spinGroupMap := (rfl)

/-- Under `skipAxisSpinHom`, every embedded rotor fixes the scalar basis vector `Pi.single skip
1`. -/
theorem spinVectorAction_skipAxisSpinHom_self (N : ℕ) (skip : Fin (N + 1))
    (R : spinGroup (TauCeti.realCliffordForm N 0)) :
    let _ : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
    CliffordAlgebra.spinVectorAction (TauCeti.realCliffordForm (N + 1) 0)
        (skipAxisSpinHom N skip R) (Pi.single skip 1) =
      Pi.single skip 1 := by
  let _ : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
  apply CliffordAlgebra.spinVectorAction_eq_of_mul_ι_eq
  rw [skipAxisSpinHom_def, QuadraticMap.Isometry.coe_spinGroupMap_apply]
  have hx : (R : CliffordAlgebra (TauCeti.realCliffordForm N 0)) ∈
      CliffordAlgebra.even (TauCeti.realCliffordForm N 0) := spinGroup.mem_even R.2
  rw [← Subalgebra.mem_toSubmodule, CliffordAlgebra.even_toSubmodule] at hx
  have hw : ∀ j : Fin (N + 1 + 0), TauCeti.realCliffordWeight (N + 1) 0 j = 1 :=
    fun j ↦ TauCeti.realCliffordWeight_of_lt j.isLt
  have hanti : ∀ m : Fin N → ℝ,
      CliffordAlgebra.ι (TauCeti.realCliffordForm (N + 1) 0) (skipAxisIsometry N skip m) *
        CliffordAlgebra.ι _ (Pi.single skip 1) =
        -(CliffordAlgebra.ι _ (Pi.single skip 1) *
          CliffordAlgebra.ι _ (skipAxisIsometry N skip m)) := fun m ↦ by
    refine CliffordAlgebra.ι_mul_ι_comm_of_isOrtho ?_
    rw [QuadraticMap.isOrtho_def, TauCeti.realCliffordForm_apply, TauCeti.realCliffordForm_apply,
      TauCeti.realCliffordForm_apply]
    simp only [Pi.add_apply]
    simp_rw [hw]
    rw [Fin.sum_univ_succAbove _ skip, Fin.sum_univ_succAbove _ skip,
      Fin.sum_univ_succAbove _ skip]
    simp [skipAxisIsometry_apply]; ring
  revert hx
  generalize (R : CliffordAlgebra (TauCeti.realCliffordForm N 0)) = r0
  intro hx
  induction r0, hx using CliffordAlgebra.even_induction with
  | algebraMap r => simp [Algebra.commutes]
  | add x y _ _ ihx ihy => simp [map_add, add_mul, mul_add, ihx, ihy]
  | ι_mul_ι_mul m₁ m₂ x _ ih =>
    simp only [map_mul, CliffordAlgebra.map_apply_ι]
    calc _ = (CliffordAlgebra.ι _ (skipAxisIsometry N skip m₁) *
            CliffordAlgebra.ι _ (skipAxisIsometry N skip m₂)) *
            (CliffordAlgebra.map (skipAxisIsometry N skip) x *
              CliffordAlgebra.ι _ (Pi.single skip 1)) := by simp only [mul_assoc]
      _ = (CliffordAlgebra.ι _ (skipAxisIsometry N skip m₁) *
            CliffordAlgebra.ι _ (skipAxisIsometry N skip m₂)) *
            (CliffordAlgebra.ι _ (Pi.single skip 1) *
              CliffordAlgebra.map (skipAxisIsometry N skip) x) := by rw [ih]
      _ = CliffordAlgebra.ι _ (Pi.single skip 1) *
            ((CliffordAlgebra.ι _ (skipAxisIsometry N skip m₁) *
              CliffordAlgebra.ι _ (skipAxisIsometry N skip m₂)) *
              CliffordAlgebra.map (skipAxisIsometry N skip) x) := by
          rw [← mul_assoc _ (CliffordAlgebra.ι _ (Pi.single skip 1)),
            mul_assoc (CliffordAlgebra.ι _ (skipAxisIsometry N skip m₁)), hanti m₂, mul_neg,
            ← mul_assoc, hanti m₁]
          simp only [neg_mul, neg_neg, mul_assoc]

/-- Conjugating any embedded vector by the scalar axis `γ_{skip}` negates it, yielding a
parity/time operator in odd `N`. -/
theorem scalarAxis_conj_skipAxis (N : ℕ) (skip : Fin (N + 1)) (v : Fin N → ℝ) :
    (sigBasisUnit (N + 1) 0 skip : CliffordAlgebra (TauCeti.realCliffordForm (N + 1) 0)) *
        CliffordAlgebra.ι (TauCeti.realCliffordForm (N + 1) 0) (skipAxisIsometry N skip v) *
        ((sigBasisUnit (N + 1) 0 skip)⁻¹).val =
      -(CliffordAlgebra.ι (TauCeti.realCliffordForm (N + 1) 0) (skipAxisIsometry N skip v)) := by
  have hw : ∀ j : Fin (N + 1 + 0), TauCeti.realCliffordWeight (N + 1) 0 j = 1 :=
    fun j ↦ TauCeti.realCliffordWeight_of_lt j.isLt
  have hanti : CliffordAlgebra.ι (TauCeti.realCliffordForm (N + 1) 0) (Pi.single skip 1) *
      CliffordAlgebra.ι (TauCeti.realCliffordForm (N + 1) 0) (skipAxisIsometry N skip v) =
      -(CliffordAlgebra.ι _ (skipAxisIsometry N skip v) *
        CliffordAlgebra.ι _ (Pi.single skip 1)) := by
    refine CliffordAlgebra.ι_mul_ι_comm_of_isOrtho ?_
    rw [QuadraticMap.isOrtho_def, TauCeti.realCliffordForm_apply, TauCeti.realCliffordForm_apply,
      TauCeti.realCliffordForm_apply]
    simp only [Pi.add_apply]
    simp_rw [hw]
    rw [Fin.sum_univ_succAbove _ skip, Fin.sum_univ_succAbove _ skip,
      Fin.sum_univ_succAbove _ skip]
    simp [skipAxisIsometry_apply]
  have hmul : CliffordAlgebra.ι (TauCeti.realCliffordForm (N + 1) 0) (Pi.single skip 1) *
      ((sigBasisUnit (N + 1) 0 skip)⁻¹).val = 1 := by
    simp [sigBasisUnit_val]
  rw [sigBasisUnit_val, hanti, neg_mul, mul_assoc, hmul, mul_one]

end Papers.arxiv_2212_11998
