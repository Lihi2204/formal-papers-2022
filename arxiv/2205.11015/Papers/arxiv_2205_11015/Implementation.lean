module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thi Xinh Dinh, Luu Y Nhi Nguyen, Lakshmi J.
   Mohan, Serdar Boztas, Tran Thi Luong, Son Hoang Dau, "Practical Considerations in Repairing
   Reed-Solomon Codes", arXiv:2205.11015 (v1), https://arxiv.org/abs/2205.11015. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.TraceRepair
public import Mathlib.Data.Finset.Sort
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2205_11015.FieldsAndBytes

import PaperLib.InformationTheory.Coding.CauchyGRS
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FinCases

/-!
# Practical Implementation of Naive (ISA-L) and Trace Repair over $\mathbb{F}_{256}$

This module formalizes Section 5 of Dinh, Nguyen, Mohan, Boztas,
Luong, and Dau (`arXiv:2205.11015v1`), comparing the standard ISA-L naive erasure-repair
algorithm against the precomputed C lookup-table implementation of trace repair over
$\mathbb{F}_{256}$ under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `systematicSplit`, `systematicGeneratorMatrix`: systematic generator matrix
  $G = [I_k \mid P] \in F^{k \times n}$ (`k ≤ n`) with information coordinates `0, ..., k - 1` and
  parity coordinates `k, ..., n - 1`.
* `isalNaiveParityRepair`, `isalNaiveParityRepair_eq`: Section 5.1 parity-node repair by
  downloading the `k` systematic symbols and re-encoding via `P`.
* `helperSubmatrix`, `isUnit_helperSubmatrix_of_isMDS`, `isalNaiveDataRepair`,
  `isalNaiveDataRepair_eq`, `isalNaiveBatchRepair`, `isalNaiveBatchRepair_eq`: Section 5.1
  data-node repair by inverting the `k × k` helper column submatrix $G[I]$ once and multiplying
  across `T` codewords, together with invertibility of $G[I]$ for every `k`-subset $I$ of an MDS
  code.
* `exists_isalNaiveRepair_witness_f256`: concrete `[4, 2]` systematic Cauchy MDS code witness
  over $\mathbb{F}_{256}$ verifying parity repair and helper-inversion data repair.
* `parityByte`, `parityByte_and_eq_innerProduct`, `f256TraceInnerProduct`, `traceDualMask`,
  `parityByte_and_traceDualMask`: Section 5.2 `Parity[m]` XOR-sum lookup table (`m ∈ [0, 255]`),
  bitwise-AND inner-product identity, and Riesz representation byte mask for
  $x \mapsto \mathrm{Tr}_{\mathbb{F}_{256}/\mathbb{F}_2}(x \cdot g)$.
* `decBits`, `TraceLookupTables`, `buildTraceLookupTables`, `senderRepairTraces`,
  `receiverColumnTraces`, `receiverReconstruct`: Section 5.2 precomputed lookup tables
  $(H, R, D)$, bit-packing helper $\mathsf{Dec}$, sender `RepairTrace_i[s]` computation, and
  receiver `ColumnTrace_i[s]` / dual-basis reconstruction.
* `TraceLookupTables.exact_recovery`, `traceLookupTables_exact_recovery`,
  `traceRepair_sender_communication_bits`: exact recovery for every codeword $c \in C$ and exact
  sender communication bit count $\sum_{i \neq j^*} r_i = \mathrm{bw}(g, j^*)$.
* `exists_traceLookupTables_witness_f256`: concrete `[4, 2]` Reed–Solomon lookup-table witness
  over $\mathbb{F}_{256}$ verifying exact recovery and `16`-bit sender communication.

## Source correspondence

* `V2-ISIT-RS-PracticalConsiderations.tex` (`arXiv:2205.11015v1`,
  Section 5 ):
  * Section 5.1 (`ISA-L Implementation`): `systematicGeneratorMatrix`, `isalNaiveParityRepair`,
    `isalNaiveParityRepair_eq`, `helperSubmatrix`, `isUnit_helperSubmatrix_of_isMDS`,
    `isalNaiveDataRepair`, `isalNaiveDataRepair_eq`, `isalNaiveBatchRepair`,
    `isalNaiveBatchRepair_eq`, `exists_isalNaiveRepair_witness_f256`.
  * Section 5.2 (`Our Implementation`): `parityByte`, `parityByte_and_eq_innerProduct`,
    `f256TraceInnerProduct`, `traceDualMask`, `parityByte_and_traceDualMask`, `decBits`,
    `TraceLookupTables`, `buildTraceLookupTables`, `senderRepairTraces`, `receiverColumnTraces`,
    `receiverReconstruct`, `traceLookupTables_exact_recovery`,
    `traceRepair_sender_communication_bits`, `exists_traceLookupTables_witness_f256`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2205_11015

open PaperLib
open scoped Matrix

/-! ### Section 5.1: ISA-L Naive Repair of Systematic Linear and MDS Codes -/

section IsalNaiveRepair

/-- Canonical coordinate equivalence `Fin n ≃ Fin k ⊕ Fin (n - k)` splitting the first `k`
systematic data coordinates from the last `n - k` parity coordinates. -/
@[expose] def systematicSplit {k n : ℕ} (hk : k ≤ n) : Fin n ≃ Fin k ⊕ Fin (n - k) :=
  (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hk))).symm

private lemma systematicSplit_apply_lt {k n : ℕ} (hk : k ≤ n) (j : Fin n) (hj : j.1 < k) :
    systematicSplit hk j = Sum.inl ⟨j.1, hj⟩ := by
  apply (systematicSplit hk).symm.injective
  simp only [systematicSplit, Equiv.symm_symm, Equiv.apply_symm_apply, Equiv.trans_apply,
    finSumFinEquiv_apply_left, finCongr_apply]
  exact Fin.ext rfl

private lemma systematicSplit_apply_ge {k n : ℕ} (hk : k ≤ n) (j : Fin n) (hj : k ≤ j.1) :
    systematicSplit hk j = Sum.inr ⟨j.1 - k, by omega⟩ := by
  apply (systematicSplit hk).symm.injective
  simp only [systematicSplit, Equiv.symm_symm, Equiv.apply_symm_apply, Equiv.trans_apply,
    finSumFinEquiv_apply_right, finCongr_apply]
  exact Fin.ext (Nat.add_sub_of_le hj).symm

/-- Systematic generator matrix `G = [I_k | P] : Matrix (Fin k) (Fin n) F` (`k ≤ n`) whose first
`k` columns form the identity matrix `1` and whose last `n - k` columns are `P`. -/
@[expose] def systematicGeneratorMatrix {F : Type*} [Field F] {k n : ℕ} (hk : k ≤ n)
    (P : Matrix (Fin k) (Fin (n - k)) F) : Matrix (Fin k) (Fin n) F :=
  (Matrix.fromCols (1 : Matrix (Fin k) (Fin k) F) P).submatrix id (systematicSplit hk)

/-- Definitional equation for `systematicGeneratorMatrix`. -/
theorem systematicGeneratorMatrix_def {F : Type*} [Field F] {k n : ℕ} (hk : k ≤ n)
    (P : Matrix (Fin k) (Fin (n - k)) F) :
    systematicGeneratorMatrix hk P =
      (Matrix.fromCols (1 : Matrix (Fin k) (Fin k) F) P).submatrix id (systematicSplit hk) := rfl

/-- On systematic data columns `j.1 < k`, `systematicGeneratorMatrix hk P` agrees with `I_k`. -/
theorem systematicGeneratorMatrix_apply_lt {F : Type*} [Field F] {k n : ℕ} (hk : k ≤ n)
    (P : Matrix (Fin k) (Fin (n - k)) F) (i : Fin k) (j : Fin n) (hj : j.1 < k) :
    systematicGeneratorMatrix hk P i j = (1 : Matrix (Fin k) (Fin k) F) i ⟨j.1, hj⟩ := by
  rw [systematicGeneratorMatrix_def, Matrix.submatrix_apply, id_eq,
    systematicSplit_apply_lt hk j hj, Matrix.fromCols_apply_inl]

/-- On parity columns `k ≤ j.1`, `systematicGeneratorMatrix hk P` agrees with `P`. -/
theorem systematicGeneratorMatrix_apply_ge {F : Type*} [Field F] {k n : ℕ} (hk : k ≤ n)
    (P : Matrix (Fin k) (Fin (n - k)) F) (i : Fin k) (j : Fin n) (hj : k ≤ j.1) :
    systematicGeneratorMatrix hk P i j = P i ⟨j.1 - k, by omega⟩ := by
  rw [systematicGeneratorMatrix_def, Matrix.submatrix_apply, id_eq,
    systematicSplit_apply_ge hk j hj, Matrix.fromCols_apply_inr]

private lemma vecMul_systematicGeneratorMatrix_lt {F : Type*} [Field F] {k n : ℕ} (hk : k ≤ n)
    (P : Matrix (Fin k) (Fin (n - k)) F) (u : Fin k → F) (j : Fin n) (hj : j.1 < k) :
    (u ᵥ* systematicGeneratorMatrix hk P) j = u ⟨j.1, hj⟩ := by
  rw [Matrix.vecMul_apply, dotProduct]
  have hterm : ∀ i : Fin k, u i * systematicGeneratorMatrix hk P i j =
      if i = ⟨j.1, hj⟩ then u ⟨j.1, hj⟩ else 0 := by
    intro i
    rw [systematicGeneratorMatrix_apply_lt hk P i j hj, Matrix.one_apply]
    by_cases hi : i = ⟨j.1, hj⟩
    · subst hi; simp
    · simp [hi]
  simp [hterm]

private lemma vecMul_systematicGeneratorMatrix_ge {F : Type*} [Field F] {k n : ℕ} (hk : k ≤ n)
    (P : Matrix (Fin k) (Fin (n - k)) F) (u : Fin k → F) (j : Fin n) (hj : k ≤ j.1) :
    (u ᵥ* systematicGeneratorMatrix hk P) j = ∑ i : Fin k, u i * P i ⟨j.1 - k, by omega⟩ := by
  change ∑ i : Fin k, u i * systematicGeneratorMatrix hk P i j =
    ∑ i : Fin k, u i * P i ⟨j.1 - k, by omega⟩
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [systematicGeneratorMatrix_apply_ge hk P i j hj]

/-- The rows of `systematicGeneratorMatrix hk P` are linearly independent over `F`. -/
theorem linearIndependent_row_systematicGeneratorMatrix {F : Type*} [Field F] {k n : ℕ}
    (hk : k ≤ n) (P : Matrix (Fin k) (Fin (n - k)) F) :
    LinearIndependent F (systematicGeneratorMatrix hk P).row := by
  rw [Fintype.linearIndependent_iff]
  intro u hu i
  have hcol := congrFun hu ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩
  rw [Finset.sum_apply] at hcol
  have hsum : (∑ r : Fin k, u r * systematicGeneratorMatrix hk P r
      ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩) = 0 := by
    simpa only [Pi.smul_apply, Matrix.row_apply, smul_eq_mul, Pi.zero_apply] using hcol
  have hvec : (u ᵥ* systematicGeneratorMatrix hk P) ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩ = 0 := by
    rw [Matrix.vecMul_apply, dotProduct]
    exact hsum
  rw [vecMul_systematicGeneratorMatrix_lt hk P u _ i.2] at hvec
  exact hvec

/-- **ISA-L naive parity repair**: to repair a lost parity component `jStar` (`k ≤ jStar.1`),
download the `k` systematic data components `c ⟨i.1, _⟩` (`i : Fin k`) and re-encode via column
`jStar.1 - k` of `P`. -/
@[expose] def isalNaiveParityRepair {F : Type*} [Field F] {k n : ℕ} (hk : k ≤ n)
    (P : Matrix (Fin k) (Fin (n - k)) F) (jStar : Fin n) (hjStar : k ≤ jStar.1)
    (c : Fin n → F) : F :=
  ∑ i : Fin k, c ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩ * P i ⟨jStar.1 - k, by omega⟩

/-- Definitional equation for `isalNaiveParityRepair`. -/
theorem isalNaiveParityRepair_def {F : Type*} [Field F] {k n : ℕ} (hk : k ≤ n)
    (P : Matrix (Fin k) (Fin (n - k)) F) (jStar : Fin n) (hjStar : k ≤ jStar.1)
    (c : Fin n → F) :
    isalNaiveParityRepair hk P jStar hjStar c =
      ∑ i : Fin k, c ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩ * P i ⟨jStar.1 - k, by omega⟩ := rfl

/-- Exactness of `isalNaiveParityRepair` for every codeword
`c ∈ (systematicGeneratorMatrix hk P).generatedBy`. -/
theorem isalNaiveParityRepair_eq {F : Type*} [Field F] {k n : ℕ} (hk : k ≤ n)
    (P : Matrix (Fin k) (Fin (n - k)) F) (jStar : Fin n) (hjStar : k ≤ jStar.1)
    {c : Fin n → F} (hc : c ∈ (systematicGeneratorMatrix hk P).generatedBy) :
    isalNaiveParityRepair hk P jStar hjStar c = c jStar := by
  obtain ⟨u, rfl⟩ := Matrix.mem_generatedBy_iff.mp hc
  rw [isalNaiveParityRepair_def, vecMul_systematicGeneratorMatrix_ge hk P u jStar hjStar]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [vecMul_systematicGeneratorMatrix_lt hk P u _ i.2]

/-- Square `k × k` submatrix `G[I]` formed by the columns of `G` indexed by a `k`-element helper
set `I : Finset (Fin n)` in canonical increasing order. -/
@[expose] def helperSubmatrix {F : Type*} {k n : ℕ} (G : Matrix (Fin k) (Fin n) F)
    (I : Finset (Fin n)) (hI : I.card = k) : Matrix (Fin k) (Fin k) F :=
  G.submatrix id (fun r : Fin k ↦ (I.orderIsoOfFin hI r).1)

/-- Definitional equation for `helperSubmatrix`. -/
theorem helperSubmatrix_def {F : Type*} {k n : ℕ} (G : Matrix (Fin k) (Fin n) F)
    (I : Finset (Fin n)) (hI : I.card = k) :
    helperSubmatrix G I hI = G.submatrix id (fun r : Fin k ↦ (I.orderIsoOfFin hI r).1) := rfl

/-- For any full-row-rank generator matrix `G` of an MDS code `G.generatedBy`, every `k`-element
subset `I` of columns induces an invertible `k × k` helper submatrix `helperSubmatrix G I hI`. -/
theorem isUnit_helperSubmatrix_of_isMDS {F : Type*} [Field F] [DecidableEq F] {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) F) (hrow : LinearIndependent F G.row)
    (hmds : TauCeti.IsMDS G.generatedBy) (I : Finset (Fin n)) (hI : I.card = k) :
    IsUnit (helperSubmatrix G I hI) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have h1 : helperSubmatrix G I hI = 1 := Subsingleton.elim _ _
    rw [h1]
    exact isUnit_one
  · have hne : G.generatedBy ≠ ⊥ := by
      intro hbot
      have hmem : G.row ⟨0, hk⟩ ∈ G.generatedBy := G.row_mem_generatedBy ⟨0, hk⟩
      rw [hbot, Submodule.mem_bot] at hmem
      exact hrow.ne_zero ⟨0, hk⟩ hmem
    have hfinrank : Module.finrank F G.generatedBy = k := by
      rw [Matrix.generatedBy_eq_span_rows, finrank_span_eq_card hrow, Fintype.card_fin]
    have hgen : G.generatedBy.IsGeneratorMatrix G :=
      (TauCeti.LinearCode.isGeneratorMatrix_def G.generatedBy G).mpr rfl
    have hcols := ((TauCeti.isMDS_iff_forall_isGeneratorMatrix_linearIndepOn_col hne).mp hmds)
      (Fin k) G hgen hrow (I : Set (Fin n)) (by rw [Set.ncard_coe_finset, hI, hfinrank])
    have hcol_li : LinearIndependent F (helperSubmatrix G I hI).col := by
      have hcomp : (helperSubmatrix G I hI).col =
          (fun x : (I : Set (Fin n)) ↦ G.col x.1) ∘ (I.orderIsoOfFin hI) := rfl
      rw [hcomp]
      exact hcols.comp _ (I.orderIsoOfFin hI).injective
    have hker : LinearMap.ker (helperSubmatrix G I hI).mulVecLin = ⊥ :=
      Matrix.ker_mulVecLin_eq_bot_iff.mpr fun v hv ↦
        (Matrix.mulVec_injective_iff.mpr hcol_li) (hv.trans (Matrix.mulVec_zero _).symm)
    obtain ⟨⟨f, g, hfg, hgf⟩, hfA⟩ :=
      (LinearMap.isUnit_iff_ker_eq_bot (helperSubmatrix G I hI).mulVecLin).mpr hker
    change f = (helperSubmatrix G I hI).mulVecLin at hfA
    refine ⟨⟨helperSubmatrix G I hI, LinearMap.toMatrix' g, ?_, ?_⟩, rfl⟩
    · apply Matrix.toLin'.injective
      rw [Matrix.toLin'_mul, Matrix.toLin'_one, Matrix.toLin'_toMatrix', Matrix.toLin'_apply',
        ← hfA]
      exact hfg
    · apply Matrix.toLin'.injective
      rw [Matrix.toLin'_mul, Matrix.toLin'_one, Matrix.toLin'_toMatrix', Matrix.toLin'_apply',
        ← hfA]
      exact hgf

/-- Specialization of `isUnit_helperSubmatrix_of_isMDS` to a systematic MDS generator matrix. -/
theorem isUnit_helperSubmatrix_systematic_of_isMDS {F : Type*} [Field F] [DecidableEq F]
    {k n : ℕ} (hk : k ≤ n) (P : Matrix (Fin k) (Fin (n - k)) F)
    (hmds : TauCeti.IsMDS (systematicGeneratorMatrix hk P).generatedBy)
    (I : Finset (Fin n)) (hI : I.card = k) :
    IsUnit (helperSubmatrix (systematicGeneratorMatrix hk P) I hI) :=
  isUnit_helperSubmatrix_of_isMDS (systematicGeneratorMatrix hk P)
    (linearIndependent_row_systematicGeneratorMatrix hk P) hmds I hI

/-- **ISA-L naive data repair**: to repair a lost systematic data component `jStar` (`jStar.1 < k`)
from a `k`-element helper set `I`, invert `G[I]` to recover the message vector
`u = c_I ᵥ* (G[I])⁻¹` and read entry `jStar`. -/
@[expose] noncomputable def isalNaiveDataRepair {F : Type*} [Field F] {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) F) (jStar : Fin n) (hjStar : jStar.1 < k)
    (I : Finset (Fin n)) (hI : I.card = k) (c : Fin n → F) : F :=
  ((fun r : Fin k ↦ c (I.orderIsoOfFin hI r).1) ᵥ* (helperSubmatrix G I hI)⁻¹) ⟨jStar.1, hjStar⟩

/-- Definitional equation for `isalNaiveDataRepair`. -/
theorem isalNaiveDataRepair_def {F : Type*} [Field F] {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) F) (jStar : Fin n) (hjStar : jStar.1 < k)
    (I : Finset (Fin n)) (hI : I.card = k) (c : Fin n → F) :
    isalNaiveDataRepair G jStar hjStar I hI c =
      ((fun r : Fin k ↦ c (I.orderIsoOfFin hI r).1) ᵥ* (helperSubmatrix G I hI)⁻¹)
        ⟨jStar.1, hjStar⟩ := rfl

private lemma restrict_vecMul_eq_vecMul_helperSubmatrix {F : Type*} [Field F] {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) F) (I : Finset (Fin n)) (hI : I.card = k) (u : Fin k → F) :
    (fun r : Fin k ↦ (u ᵥ* G) (I.orderIsoOfFin hI r).1) = u ᵥ* helperSubmatrix G I hI := by
  ext r
  rfl

/-- Exactness of `isalNaiveDataRepair` whenever `G = systematicGeneratorMatrix hk P` and
`helperSubmatrix G I hI` is invertible. -/
theorem isalNaiveDataRepair_eq {F : Type*} [Field F] {k n : ℕ} (hk : k ≤ n)
    (P : Matrix (Fin k) (Fin (n - k)) F) (jStar : Fin n) (hjStar : jStar.1 < k)
    (I : Finset (Fin n)) (hI : I.card = k)
    (hUnit : IsUnit (helperSubmatrix (systematicGeneratorMatrix hk P) I hI))
    {c : Fin n → F} (hc : c ∈ (systematicGeneratorMatrix hk P).generatedBy) :
    isalNaiveDataRepair (systematicGeneratorMatrix hk P) jStar hjStar I hI c = c jStar := by
  obtain ⟨u, rfl⟩ := Matrix.mem_generatedBy_iff.mp hc
  rw [isalNaiveDataRepair_def, restrict_vecMul_eq_vecMul_helperSubmatrix,
    Matrix.vecMul_vecMul,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hUnit), Matrix.vecMul_one,
    vecMul_systematicGeneratorMatrix_lt hk P u jStar hjStar]

/-- **ISA-L batched naive data repair**: repairs coordinate `jStar` (`jStar.1 < k`) across `T`
codewords `c : Fin T → Fin n → F` by computing `(G[I])⁻¹` once and applying it to each of the
`T` restricted helper vectors. -/
@[expose] noncomputable def isalNaiveBatchRepair {F : Type*} [Field F] {k n T : ℕ}
    (G : Matrix (Fin k) (Fin n) F) (jStar : Fin n) (hjStar : jStar.1 < k)
    (I : Finset (Fin n)) (hI : I.card = k) (c : Fin T → Fin n → F) : Fin T → F :=
  let invGI := (helperSubmatrix G I hI)⁻¹
  fun t : Fin T ↦ ((fun r : Fin k ↦ c t (I.orderIsoOfFin hI r).1) ᵥ* invGI) ⟨jStar.1, hjStar⟩

/-- Exactness of `isalNaiveBatchRepair` across all `T` codewords. -/
theorem isalNaiveBatchRepair_eq {F : Type*} [Field F] {k n T : ℕ} (hk : k ≤ n)
    (P : Matrix (Fin k) (Fin (n - k)) F) (jStar : Fin n) (hjStar : jStar.1 < k)
    (I : Finset (Fin n)) (hI : I.card = k)
    (hUnit : IsUnit (helperSubmatrix (systematicGeneratorMatrix hk P) I hI))
    (c : Fin T → Fin n → F) (hc : ∀ t : Fin T, c t ∈ (systematicGeneratorMatrix hk P).generatedBy) :
    ∀ t : Fin T,
      isalNaiveBatchRepair (systematicGeneratorMatrix hk P) jStar hjStar I hI c t = c t jStar :=
  fun t ↦ isalNaiveDataRepair_eq hk P jStar hjStar I hI hUnit (hc t)

private lemma systematicGeneratorMatrix_two_four_eq {F : Type*} [Field F]
    (P : Matrix (Fin 2) (Fin 2) F) :
    systematicGeneratorMatrix (by decide : 2 ≤ 4) P = Matrix.systematicParityCheck P := by
  ext i j
  by_cases hj : j.1 < 2
  · rw [systematicGeneratorMatrix_apply_lt (by decide : 2 ≤ 4) P i j hj,
      Matrix.systematicParityCheck_apply_lt P i hj, Matrix.one_apply]
    simp [Fin.ext_iff]
  · have hge : 2 ≤ j.1 := Nat.le_of_not_lt hj
    rw [systematicGeneratorMatrix_apply_ge (by decide : 2 ≤ 4) P i j hge,
      Matrix.systematicParityCheck_apply_ge P i hge]

/-- Concrete Section 5.1 non-vacuity witness over $\mathbb{F}_{256}$: a `[4, 2]` systematic
Cauchy MDS code with a nonzero codeword satisfying exact parity repair and helper-inversion data
repair from helper set `{1, 2}`. -/
theorem exists_isalNaiveRepair_witness_f256 :
    ∃ (P : Matrix (Fin 2) (Fin 2) F256) (c : Fin 4 → F256),
      TauCeti.IsMDS (systematicGeneratorMatrix (by decide : 2 ≤ 4) P).generatedBy ∧
        c ≠ 0 ∧
        c ∈ (systematicGeneratorMatrix (by decide : 2 ≤ 4) P).generatedBy ∧
        isalNaiveParityRepair (by decide : 2 ≤ 4) P 2 (by decide) c = c 2 ∧
        (0 : Fin 4) ∉ ({1, 2} : Finset (Fin 4)) ∧
        ({1, 2} : Finset (Fin 4)).card = 2 ∧
        IsUnit (helperSubmatrix (systematicGeneratorMatrix (by decide : 2 ≤ 4) P)
          ({1, 2} : Finset (Fin 4)) (by decide)) ∧
        isalNaiveDataRepair (systematicGeneratorMatrix (by decide : 2 ≤ 4) P)
          0 (by decide) ({1, 2} : Finset (Fin 4)) (by decide) c = c 0 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : CharP F256 2 :=
    charP_of_injective_algebraMap (algebraMap (ZMod 2) F256).injective 2
  let x : Fin 2 → F256 := ![byteToF256 0, byteToF256 1]
  let y : Fin 2 → F256 := ![byteToF256 2, byteToF256 3]
  have hx : Function.Injective x := by
    intro i j h
    fin_cases i <;> fin_cases j <;> dsimp only [x] at h
    · rfl
    · exact absurd (byteToF256.injective h) (by decide)
    · exact absurd (byteToF256.injective h) (by decide)
    · rfl
  have hy : Function.Injective y := by
    intro i j h
    fin_cases i <;> fin_cases j <;> dsimp only [y] at h
    · rfl
    · exact absurd (byteToF256.injective h) (by decide)
    · exact absurd (byteToF256.injective h) (by decide)
    · rfl
  have hxy : ∀ i j : Fin 2, x i + y j ≠ 0 := by
    intro i j h0
    fin_cases i <;> fin_cases j <;> dsimp only [x, y] at h0
    all_goals exact absurd (byteToF256.injective (CharTwo.add_eq_zero.mp h0)) (by decide)
  let P : Matrix (Fin 2) (Fin 2) F256 := Matrix.cauchy x y
  have hmds : TauCeti.IsMDS (systematicGeneratorMatrix (by decide : 2 ≤ 4) P).generatedBy := by
    rw [systematicGeneratorMatrix_two_four_eq P]
    exact InformationTheory.isMDS_generatedBy_systematicParityCheck_cauchy
      (by decide : 0 < 2) hx hy hxy
  let u : Fin 2 → F256 := ![1, 0]
  let c : Fin 4 → F256 := u ᵥ* systematicGeneratorMatrix (by decide : 2 ≤ 4) P
  have hc_mem : c ∈ (systematicGeneratorMatrix (by decide : 2 ≤ 4) P).generatedBy :=
    Matrix.mem_generatedBy_iff.mpr ⟨u, rfl⟩
  have hc_ne : c ≠ 0 := by
    intro h0
    have h00 := congrFun h0 0
    dsimp only [c] at h00
    rw [Pi.zero_apply, vecMul_systematicGeneratorMatrix_lt (by decide : 2 ≤ 4) P u 0
      (by decide)] at h00
    exact one_ne_zero h00
  have hpar : isalNaiveParityRepair (by decide : 2 ≤ 4) P 2 (by decide) c = c 2 :=
    isalNaiveParityRepair_eq (by decide : 2 ≤ 4) P 2 (by decide) hc_mem
  have hunit : IsUnit (helperSubmatrix (systematicGeneratorMatrix (by decide : 2 ≤ 4) P)
      ({1, 2} : Finset (Fin 4)) (by decide)) :=
    isUnit_helperSubmatrix_systematic_of_isMDS (by decide : 2 ≤ 4) P hmds
      ({1, 2} : Finset (Fin 4)) (by decide)
  have hdata : isalNaiveDataRepair (systematicGeneratorMatrix (by decide : 2 ≤ 4) P)
      0 (by decide) ({1, 2} : Finset (Fin 4)) (by decide) c = c 0 :=
    isalNaiveDataRepair_eq (by decide : 2 ≤ 4) P 0 (by decide)
      ({1, 2} : Finset (Fin 4)) (by decide) hunit hc_mem
  exact ⟨P, c, hmds, hc_ne, hc_mem, hpar, by decide, by decide, hunit, hdata⟩

end IsalNaiveRepair

/-! ### Section 5.2: Lookup-Table Trace Repair Implementation over $\mathbb{F}_{256}$ -/

section TraceLookupImplementation

/-- Precomputed `Parity[m]` table (`m ∈ [0, 255]`): XOR-sum (sum in $\mathbb{F}_2$) of the 8 bits
of byte `m`. -/
@[expose] def parityByte (m : Fin 256) : ZMod 2 :=
  ∑ s : Fin 8, if m.1.testBit s.1 then 1 else 0

/-- Definitional equation for `parityByte`. -/
theorem parityByte_def (m : Fin 256) :
    parityByte m = ∑ s : Fin 8, if m.1.testBit s.1 then 1 else 0 := rfl

private lemma bit_and_eq_mul_zmod2 (p q : Bool) :
    (if (p && q) = true then (1 : ZMod 2) else 0) =
      (if p = true then (1 : ZMod 2) else 0) * (if q = true then 1 else 0) := by
  cases p <;> cases q <;> decide

/-- Bitwise AND followed by `Parity` computes the $\mathbb{F}_2$-inner product of two 8-bit
vectors: `Parity[a & b] = ∑_{s=0}^7 a_s * b_s`. -/
theorem parityByte_and_eq_innerProduct (a b : Fin 256) :
    parityByte ⟨a.1 &&& b.1, Nat.and_lt_two_pow a.1 (show b.1 < 2 ^ 8 from b.2)⟩ =
      ∑ s : Fin 8,
        (if a.1.testBit s.1 then (1 : ZMod 2) else 0) *
          (if b.1.testBit s.1 then 1 else 0) := by
  rw [parityByte_def]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Nat.testBit_and, bit_and_eq_mul_zmod2]

/-- The $\mathbb{F}_2$-bilinear trace inner product
`(a, b) ↦ Tr_{F256/F2}(byteToF256 a * byteToF256 b)` on byte representations `[0, 255]`. -/
@[expose] noncomputable def f256TraceInnerProduct (a b : Fin 256) : ZMod 2 :=
  Algebra.trace (ZMod 2) F256 (byteToF256 a * byteToF256 b)

/-- Definitional equation for `f256TraceInnerProduct`. -/
theorem f256TraceInnerProduct_def (a b : Fin 256) :
    f256TraceInnerProduct a b = Algebra.trace (ZMod 2) F256 (byteToF256 a * byteToF256 b) := rfl

/-- Any `r`-bit binary sum `∑ t : Fin r, f t * 2 ^ t.1` (`f t < 2`) is strictly less than
`2 ^ r`. -/
theorem sum_fin_two_pow_lt {r : ℕ} (f : Fin r → ℕ) (hf : ∀ t, f t < 2) :
    (∑ t : Fin r, f t * 2 ^ t.1) < 2 ^ r := by
  induction r with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc, pow_succ]
    have hlow := ih (fun t ↦ f t.castSucc) (fun t ↦ hf t.castSucc)
    have hlast : f (Fin.last k) ≤ 1 := by have := hf (Fin.last k); omega
    have hmul : f (Fin.last k) * 2 ^ k ≤ 1 * 2 ^ k := Nat.mul_le_mul_right _ hlast
    simp only [Fin.val_castSucc, Fin.val_last] at hlow hmul ⊢
    omega

private lemma testBit_sum_fin_two_pow {r : ℕ} (f : Fin r → ℕ) (hf : ∀ t, f t < 2) (s : Fin r) :
    (∑ t : Fin r, f t * 2 ^ t.1).testBit s.1 = (f s == 1) := by
  induction r with
  | zero => exact Fin.elim0 s
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    refine Fin.lastCases ?_ ?_ s
    · simp only [Fin.val_last]
      have hlow : (∑ t : Fin k, f t.castSucc * 2 ^ t.1) < 2 ^ k :=
        sum_fin_two_pow_lt (fun t ↦ f t.castSucc) (fun t ↦ hf t.castSucc)
      simp only [Nat.testBit_eq_decide_div_mod_eq]
      rw [Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hlow, zero_add]
      have hfk := hf (Fin.last k)
      interval_cases hval : f (Fin.last k) <;> decide
    · intro j
      simp only [Fin.val_castSucc]
      obtain ⟨q, hq⟩ : 2 ^ (j.1 + 1) ∣ f (Fin.last k) * 2 ^ k :=
        dvd_mul_of_dvd_right (pow_dvd_pow 2 (by omega)) _
      have hq' : f (Fin.last k) * 2 ^ k = (2 * q) * 2 ^ j.1 := by
        rw [hq, pow_succ]
        ring
      simp only [Nat.testBit_eq_decide_div_mod_eq]
      rw [hq', Nat.add_mul_div_right _ _ (by positivity), Nat.add_mul_mod_self_left]
      have hih := ih (fun t ↦ f t.castSucc) (fun t ↦ hf t.castSucc) j
      simp only [Nat.testBit_eq_decide_div_mod_eq] at hih
      exact hih

private lemma ite_testBit_sum_fin_zmod2 {r : ℕ} (bits : Fin r → ZMod 2) (s : Fin r) :
    (if (∑ t : Fin r, (bits t).val * 2 ^ t.1).testBit s.1 then (1 : ZMod 2) else 0) = bits s := by
  rw [testBit_sum_fin_two_pow _ (fun t ↦ (bits t).val_lt) s]
  generalize hb : bits s = b
  fin_cases b <;> rfl

private def prefixByte (a : Fin 256) (k : ℕ) (hk : k ≤ 8) : Fin 256 :=
  ⟨a.1 % 2 ^ k, (Nat.mod_lt _ (Nat.two_pow_pos k)).trans_le
    (Nat.pow_le_pow_right (by decide) hk)⟩

private lemma prefixByte_zero (a : Fin 256) : prefixByte a 0 (by decide) = 0 := by
  ext
  simp [prefixByte, Nat.mod_one]

private lemma prefixByte_eight (a : Fin 256) : prefixByte a 8 le_rfl = a := by
  ext
  dsimp only [prefixByte]
  exact Nat.mod_eq_of_lt a.2

private lemma byteToF256_two_pow (k : Fin 8) :
    byteToF256 ⟨2 ^ k.1, Nat.pow_lt_pow_right (by decide) k.2⟩ = z256 ^ k.1 := by
  fin_cases k <;>
    · rw [byteToF256_apply, byteToF256Fun_def, Fin.sum_univ_eight]
      simp only [Nat.testBit_eq_decide_div_mod_eq]
      norm_num

private lemma prefixByte_succ_eq (a : Fin 256) (k : Fin 8) :
    prefixByte a (k.1 + 1) k.2 =
      ⟨((prefixByte a k.1 (by omega)).1 ^^^ (if a.1.testBit k.1 then 2 ^ k.1 else 0)) % 256,
        Nat.mod_lt _ (by decide)⟩ := by
  revert a k
  decide +kernel

private lemma byteToF256_prefixByte (a : Fin 256) : ∀ (k : ℕ) (hk : k ≤ 8),
    byteToF256 (prefixByte a k hk) =
      ∑ t ∈ Finset.range k, if a.1.testBit t then z256 ^ t else 0 := by
  intro k
  induction k with
  | zero =>
    intro hk
    rw [prefixByte_zero, byteToF256_zero, Finset.sum_range_zero]
  | succ m ih =>
    intro hm
    let kFin : Fin 8 := ⟨m, by omega⟩
    rw [prefixByte_succ_eq a kFin, Finset.sum_range_succ, ← ih (by omega)]
    let term : Fin 256 :=
      ⟨if a.1.testBit m then 2 ^ m else 0, by
        split_ifs
        · exact Nat.pow_lt_pow_right (by decide) (show m < 8 by omega)
        · decide⟩
    change byteToF256
      ⟨((prefixByte a m (by omega)).1 ^^^ term.1) % 256, Nat.mod_lt _ (by decide)⟩ = _
    rw [byteToF256_apply, byteToF256Fun_xor, ← byteToF256_apply (prefixByte a m (by omega)),
      ← byteToF256_apply term]
    congr 1
    by_cases hbit : a.1.testBit m
    · have hterm : term = ⟨2 ^ kFin.1, Nat.pow_lt_pow_right (by decide) kFin.2⟩ := by
        ext
        simp [term, hbit, kFin]
      rw [ite_eq_left hbit, hterm, byteToF256_two_pow kFin]
    · have hterm : term = 0 := by
        ext
        simp [term, hbit]
      rw [ite_eq_right hbit, hterm, byteToF256_zero]

private lemma byteToF256_eq_sum_bits (a : Fin 256) :
    byteToF256 a = ∑ t : Fin 8, if a.1.testBit t.1 then z256 ^ t.1 else 0 := by
  have h8 := byteToF256_prefixByte a 8 le_rfl
  rw [prefixByte_eight] at h8
  rw [h8, ← Fin.sum_univ_eq_sum_range]

/-- Riesz-representation byte mask `traceDualMask g : Fin 256` encoding the $\mathbb{F}_2$-linear
functional `x ↦ Tr_{F256/F2}(x * g)` via `Parity[traceDualMask g & byteToF256.symm x]`. -/
@[expose] noncomputable def traceDualMask (g : F256) : Fin 256 :=
  ⟨∑ t : Fin 8, (Algebra.trace (ZMod 2) F256 (z256 ^ t.1 * g)).val * 2 ^ t.1,
    sum_fin_two_pow_lt _ (fun t ↦ (Algebra.trace (ZMod 2) F256 (z256 ^ t.1 * g)).val_lt)⟩

/-- `Parity[traceDualMask g & a]` equals `Tr_{F256/F2}(byteToF256 a * g)` for all bytes `a`. -/
theorem parityByte_and_traceDualMask (g : F256) (a : Fin 256) :
    parityByte ⟨(traceDualMask g).1 &&& a.1,
        Nat.and_lt_two_pow (traceDualMask g).1 (show a.1 < 2 ^ 8 from a.2)⟩ =
      Algebra.trace (ZMod 2) F256 (byteToF256 a * g) := by
  rw [parityByte_and_eq_innerProduct]
  have hmask : ∀ t : Fin 8,
      (if (traceDualMask g).1.testBit t.1 then (1 : ZMod 2) else 0) =
        Algebra.trace (ZMod 2) F256 (z256 ^ t.1 * g) :=
    fun t ↦ ite_testBit_sum_fin_zmod2
      (fun s : Fin 8 ↦ Algebra.trace (ZMod 2) F256 (z256 ^ s.1 * g)) t
  simp_rw [hmask]
  rw [byteToF256_eq_sum_bits a, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  by_cases ha : a.1.testBit t.1
  · simp [ha]
  · simp [ha]

/-- `Parity[traceDualMask (byteToF256 g) & a]` equals `f256TraceInnerProduct a g`. -/
theorem parityByte_and_traceDualMask_byte (g a : Fin 256) :
    parityByte ⟨(traceDualMask (byteToF256 g)).1 &&& a.1,
        Nat.and_lt_two_pow (traceDualMask (byteToF256 g)).1 (show a.1 < 2 ^ 8 from a.2)⟩ =
      f256TraceInnerProduct a g :=
  parityByte_and_traceDualMask (byteToF256 g) a

/-- Packs `r` bits (`r ≤ 8`) into a byte in `[0, 255]`, modeling `Dec(RepairTrace_i)`. -/
@[expose] def decBits {r : ℕ} (hr : r ≤ 8) (bits : Fin r → ZMod 2) : Fin 256 :=
  ⟨∑ t : Fin r, (bits t).val * 2 ^ t.1,
    (sum_fin_two_pow_lt _ (fun t ↦ (bits t).val_lt)).trans_le (Nat.pow_le_pow_right (by decide) hr)⟩

/-- Bit `t < r` of `decBits hr bits` recovers `bits t`. -/
theorem decBits_testBit_lt {r : ℕ} (hr : r ≤ 8) (bits : Fin r → ZMod 2) (t : Fin r) :
    (if (decBits hr bits).1.testBit t.1 then (1 : ZMod 2) else 0) = bits t :=
  ite_testBit_sum_fin_zmod2 bits t

/-- Bits at positions `k ≥ r` of `decBits hr bits` are zero (`false`). -/
theorem decBits_testBit_ge {r : ℕ} (hr : r ≤ 8) (bits : Fin r → ZMod 2) (k : Fin 8)
    (hk : r ≤ k.1) :
    (decBits hr bits).1.testBit k.1 = false := by
  have hlt : (decBits hr bits).1 < 2 ^ k.1 :=
    (sum_fin_two_pow_lt _ (fun t ↦ (bits t).val_lt)).trans_le
      (Nat.pow_le_pow_right (by decide) hk)
  exact Nat.testBit_lt_two_pow hlt

/-- Bitwise AND of two bit-packed bytes `decBits hr u` and `decBits hr v` followed by `Parity`
computes the `r`-bit $\mathbb{F}_2$-inner product `∑ t : Fin r, u t * v t`. -/
theorem parityByte_and_decBits_eq_innerProduct {r : ℕ} (hr : r ≤ 8) (u v : Fin r → ZMod 2) :
    parityByte ⟨(decBits hr u).1 &&& (decBits hr v).1,
        Nat.and_lt_two_pow (decBits hr u).1 (show (decBits hr v).1 < 2 ^ 8 from (decBits hr v).2)⟩ =
      ∑ t : Fin r, u t * v t := by
  rw [parityByte_and_eq_innerProduct]
  have hsplit : (∑ k : Fin 8,
      (if (decBits hr u).1.testBit k.1 then (1 : ZMod 2) else 0) *
        (if (decBits hr v).1.testBit k.1 then 1 else 0)) =
      ∑ k : Fin 8,
        if hk : k.1 < r then u ⟨k.1, hk⟩ * v ⟨k.1, hk⟩ else 0 := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : k.1 < r
    · rw [dite_eq_left hk, decBits_testBit_lt hr u ⟨k.1, hk⟩,
        decBits_testBit_lt hr v ⟨k.1, hk⟩]
    · rw [dite_eq_right hk, decBits_testBit_ge hr u k (by omega),
        decBits_testBit_ge hr v k (by omega)]
      simp
  rw [hsplit]
  let emb : Fin r ↪ Fin 8 :=
    ⟨fun t ↦ ⟨t.1, Nat.lt_of_lt_of_le t.2 hr⟩, fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩
  have hsub : (∑ k : Fin 8, if hk : k.1 < r then u ⟨k.1, hk⟩ * v ⟨k.1, hk⟩ else 0) =
      ∑ k ∈ Finset.univ.map emb,
        if hk : k.1 < r then u ⟨k.1, hk⟩ * v ⟨k.1, hk⟩ else 0 := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun k _ hk_not ↦ ?_).symm
    have hnot : ¬ k.1 < r := by
      intro hlt
      exact hk_not (Finset.mem_map.mpr ⟨⟨k.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    exact dite_eq_right hnot
  rw [hsub, Finset.sum_map]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  dsimp only [emb, Function.Embedding.coeFn_mk]
  exact dite_eq_left t.2

/-- Precomputed C lookup tables `(H, R, D)` for repairing node `jStar` of an `n`-node code over
$\mathbb{F}_{256}$:
* `rank i` (`H[i][j*][0] = r_i ≤ 8`) is the helper trace rank at node `i`;
* `helperMask i s` (`H[i][j*][1..r_i]`) is the Riesz byte mask for the `s`-th helper basis element;
* `recoverMask i s` (`R[i][j*][1..8]`) packs the combination coefficients reconstructing `g_s(i)`;
* `dualBasis s` (`D[1..8]`) is the trace-dual basis of `{g_1(j*), ..., g_8(j*)}`. -/
structure TraceLookupTables (n : ℕ) (jStar : Fin n) where
  /-- Helper trace ranks `r_i = H[i][j*][0]`. -/
  rank : Fin n → ℕ
  /-- Each helper sends at most `8` bits (`[F256 : F2] = 8`). -/
  rank_le : ∀ i : Fin n, rank i ≤ 8
  /-- Helper byte masks `H[i][j*][1..r_i]`. -/
  helperMask : ∀ i : Fin n, Fin (rank i) → Fin 256
  /-- Receiver column-trace byte masks `R[i][j*][1..8]`. -/
  recoverMask : Fin n → Fin 8 → Fin 256
  /-- Trace-dual basis elements `D[1..8] ∈ F256`. -/
  dualBasis : Fin 8 → F256
  /-- Underlying dual-codeword trace repair family `g : Fin 8 → Fin n → F256`. -/
  scheme : Fin 8 → Fin n → F256
  /-- `rank i` equals `helperTraceRank (ZMod 2) scheme i`. -/
  rank_eq : ∀ i : Fin n, rank i = InformationTheory.helperTraceRank (ZMod 2) scheme i
  /-- $\mathbb{F}_2$-basis elements of `span {scheme s i : s : Fin 8}` at helper `i`. -/
  helperSpanBasis : ∀ i : Fin n, Fin (rank i) → F256
  /-- `helperMask i t` is the Riesz mask `traceDualMask (helperSpanBasis i t)`. -/
  helperMask_eq : ∀ (i : Fin n) (t : Fin (rank i)),
    helperMask i t = traceDualMask (helperSpanBasis i t)
  /-- Expansion coefficients of `scheme s i` in `helperSpanBasis i`. -/
  recoverCoeff : ∀ i : Fin n, Fin 8 → Fin (rank i) → ZMod 2
  /-- Linear expansion `scheme s i = ∑ t, recoverCoeff i s t • helperSpanBasis i t`. -/
  scheme_eq_sum_helperSpanBasis : ∀ (i : Fin n) (s : Fin 8),
    scheme s i = ∑ t : Fin (rank i), recoverCoeff i s t • helperSpanBasis i t
  /-- `recoverMask i s` bit-packs `recoverCoeff i s`. -/
  recoverMask_eq : ∀ (i : Fin n) (s : Fin 8),
    recoverMask i s = decBits (rank_le i) (recoverCoeff i s)
  /-- Trace-dual basis reconstruction `x = ∑ s, Tr(x * scheme s jStar) • dualBasis s`. -/
  traceDual_reconstruct : ∀ x : F256,
    x = ∑ s : Fin 8, Algebra.trace (ZMod 2) F256 (x * scheme s jStar) • dualBasis s

/-- Constructive precomputation of the lookup tables `(H, R, D)` from any trace repair scheme
`g : Fin 8 → Fin n → F256` (`hg : C.IsTraceRepairScheme (ZMod 2) jStar g`). -/
@[expose] noncomputable def buildTraceLookupTables {n : ℕ} {C : TauCeti.LinearCode F256 (Fin n)}
    {jStar : Fin n} {g : Fin 8 → Fin n → F256}
    (hg : C.IsTraceRepairScheme (ZMod 2) jStar g) : TraceLookupTables n jStar :=
  let V : Fin n → Submodule (ZMod 2) F256 := fun i ↦
    Submodule.span (ZMod 2) (Set.range fun s : Fin 8 ↦ g s i)
  let u : ∀ i : Fin n,
      Module.Basis (Fin (InformationTheory.helperTraceRank (ZMod 2) g i)) (ZMod 2) (V i) :=
    fun i ↦ Module.finBasis (ZMod 2) (V i)
  have hrank_le : ∀ i : Fin n, InformationTheory.helperTraceRank (ZMod 2) g i ≤ 8 := fun i ↦
    (InformationTheory.helperTraceRank_le (ZMod 2) g i).trans_eq finrank_f256
  let coeff : ∀ (i : Fin n) (s : Fin 8),
      Fin (InformationTheory.helperTraceRank (ZMod 2) g i) → ZMod 2 := fun i s t ↦
    (u i).repr ⟨g s i, Submodule.subset_span ⟨s, rfl⟩⟩ t
  { rank := fun i ↦ InformationTheory.helperTraceRank (ZMod 2) g i
    rank_le := hrank_le
    helperMask := fun i t ↦ traceDualMask (u i t : F256)
    recoverMask := fun i s ↦ decBits (hrank_le i) (coeff i s)
    dualBasis := fun s ↦ hg.basis.traceDual s
    scheme := g
    rank_eq := fun _ ↦ rfl
    helperSpanBasis := fun i t ↦ (u i t : F256)
    helperMask_eq := fun _ _ ↦ rfl
    recoverCoeff := coeff
    scheme_eq_sum_helperSpanBasis := fun i s ↦ by
      have hs := congrArg Subtype.val ((u i).sum_repr ⟨g s i, Submodule.subset_span ⟨s, rfl⟩⟩)
      simpa only [Submodule.coe_sum, SetLike.val_smul] using hs.symm
    recoverMask_eq := fun _ _ ↦ rfl
    traceDual_reconstruct := fun x ↦ by
      refine Eq.trans ((hg.basis.traceDual).sum_repr x).symm (Finset.sum_congr rfl fun s _ ↦ ?_)
      rw [Module.Basis.traceDual_repr_apply, Algebra.traceForm_apply, hg.basis_apply] }

/-- Sender-side C operation at helper node `i`: computes the `r_i` repair trace bits
`RepairTrace_i[s] = Parity[H[i][j*][s] & c_i]` for `s ∈ [0, r_i - 1]`. -/
@[expose] def senderRepairTraces {n : ℕ} {jStar : Fin n} (tbl : TraceLookupTables n jStar)
    (i : Fin n) (ci : Fin 256) : Fin (tbl.rank i) → ZMod 2 :=
  fun s ↦ parityByte ⟨(tbl.helperMask i s).1 &&& ci.1,
    Nat.and_lt_two_pow (tbl.helperMask i s).1 (show ci.1 < 2 ^ 8 from ci.2)⟩

/-- Receiver-side column trace computation for helper `i`: computes the 8 column trace bits
`ColumnTrace_i[s] = Parity[R[i][j*][s] & Dec(RepairTrace_i)]` for `s ∈ [0, 7]`. -/
@[expose] def receiverColumnTraces {n : ℕ} {jStar : Fin n} (tbl : TraceLookupTables n jStar)
    (i : Fin n) (rt : Fin (tbl.rank i) → ZMod 2) : Fin 8 → ZMod 2 :=
  fun s ↦ parityByte ⟨(tbl.recoverMask i s).1 &&& (decBits (tbl.rank_le i) rt).1,
    Nat.and_lt_two_pow (tbl.recoverMask i s).1
      (show (decBits (tbl.rank_le i) rt).1 < 2 ^ 8 from (decBits (tbl.rank_le i) rt).2)⟩

/-- Receiver-side final reconstruction in $\mathbb{F}_{256}$:
`c_{j*} = ⊕_{s=1}^8 ((⊕_{i ≠ j*} ColumnTrace_i[s]) × D[s])`. -/
@[expose] noncomputable def receiverReconstruct {n : ℕ} {jStar : Fin n}
    (tbl : TraceLookupTables n jStar) (rts : ∀ i : Fin n, Fin (tbl.rank i) → ZMod 2) : F256 :=
  ∑ s : Fin 8,
    (∑ i ∈ Finset.univ.erase jStar, receiverColumnTraces tbl i (rts i) s) • tbl.dualBasis s

private lemma receiverColumnTraces_senderRepairTraces_eq {n : ℕ} {jStar : Fin n}
    (tbl : TraceLookupTables n jStar) (c : Fin n → F256) (i : Fin n) (s : Fin 8) :
    receiverColumnTraces tbl i (senderRepairTraces tbl i (byteToF256.symm (c i))) s =
      Algebra.trace (ZMod 2) F256 (c i * tbl.scheme s i) := by
  have hrt : senderRepairTraces tbl i (byteToF256.symm (c i)) =
      fun t : Fin (tbl.rank i) ↦
        Algebra.trace (ZMod 2) F256 (c i * tbl.helperSpanBasis i t) := by
    ext t
    have hbyte : (⟨(tbl.helperMask i t).1 &&& (byteToF256.symm (c i)).1,
        Nat.and_lt_two_pow (tbl.helperMask i t).1
          (show (byteToF256.symm (c i)).1 < 2 ^ 8 from (byteToF256.symm (c i)).2)⟩ : Fin 256) =
        ⟨(traceDualMask (tbl.helperSpanBasis i t)).1 &&& (byteToF256.symm (c i)).1,
          Nat.and_lt_two_pow (traceDualMask (tbl.helperSpanBasis i t)).1
            (show (byteToF256.symm (c i)).1 < 2 ^ 8 from (byteToF256.symm (c i)).2)⟩ :=
      Fin.ext (by rw [tbl.helperMask_eq i t])
    dsimp only [senderRepairTraces]
    rw [hbyte, parityByte_and_traceDualMask, byteToF256.apply_symm_apply]
  have hrec : (⟨(tbl.recoverMask i s).1 &&&
      (decBits (tbl.rank_le i) (senderRepairTraces tbl i (byteToF256.symm (c i)))).1,
      Nat.and_lt_two_pow (tbl.recoverMask i s).1
        (show (decBits (tbl.rank_le i) (senderRepairTraces tbl i (byteToF256.symm (c i)))).1 <
          2 ^ 8 from (decBits (tbl.rank_le i)
            (senderRepairTraces tbl i (byteToF256.symm (c i)))).2)⟩ : Fin 256) =
      ⟨(decBits (tbl.rank_le i) (tbl.recoverCoeff i s)).1 &&&
        (decBits (tbl.rank_le i) (senderRepairTraces tbl i (byteToF256.symm (c i)))).1,
        Nat.and_lt_two_pow (decBits (tbl.rank_le i) (tbl.recoverCoeff i s)).1
          (show (decBits (tbl.rank_le i) (senderRepairTraces tbl i (byteToF256.symm (c i)))).1 <
            2 ^ 8 from (decBits (tbl.rank_le i)
              (senderRepairTraces tbl i (byteToF256.symm (c i)))).2)⟩ :=
    Fin.ext (by rw [tbl.recoverMask_eq i s])
  dsimp only [receiverColumnTraces]
  rw [hrec, hrt, parityByte_and_decBits_eq_innerProduct,
    tbl.scheme_eq_sum_helperSpanBasis i s, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [mul_smul_comm, map_smul, smul_eq_mul]

/-- Exact recovery for any valid `TraceLookupTables n jStar` whose underlying scheme consists of
dual codewords of `C`. -/
theorem TraceLookupTables.exact_recovery {n : ℕ} {C : TauCeti.LinearCode F256 (Fin n)}
    {jStar : Fin n} (tbl : TraceLookupTables n jStar)
    (hdual : ∀ s : Fin 8, tbl.scheme s ∈ Submodule.euclideanDual C)
    {c : Fin n → F256} (hc : c ∈ C) :
    receiverReconstruct tbl (fun i ↦ senderRepairTraces tbl i (byteToF256.symm (c i))) =
      c jStar := by
  dsimp only [receiverReconstruct]
  simp_rw [receiverColumnTraces_senderRepairTraces_eq tbl c]
  have hsum : ∀ s : Fin 8,
      (∑ i ∈ Finset.univ.erase jStar, Algebra.trace (ZMod 2) F256 (c i * tbl.scheme s i)) =
        Algebra.trace (ZMod 2) F256 (c jStar * tbl.scheme s jStar) := by
    intro s
    have hsplit : c jStar * tbl.scheme s jStar +
        ∑ i ∈ Finset.univ.erase jStar, c i * tbl.scheme s i = 0 := by
      rw [Finset.add_sum_erase Finset.univ (fun i ↦ c i * tbl.scheme s i) (Finset.mem_univ jStar)]
      exact Submodule.mem_euclideanDual.mp (hdual s) c hc
    have htrace : Algebra.trace (ZMod 2) F256 (c jStar * tbl.scheme s jStar) +
        ∑ i ∈ Finset.univ.erase jStar, Algebra.trace (ZMod 2) F256 (c i * tbl.scheme s i) = 0 := by
      rw [← map_sum, ← map_add, hsplit, map_zero]
    exact (CharTwo.add_eq_zero.mp htrace).symm
  simp_rw [hsum]
  exact (tbl.traceDual_reconstruct (c jStar)).symm

/-- **Exact recovery of the Section 5.2 lookup-table trace repair implementation**: for every
codeword `c ∈ C` and any trace repair scheme `g`, the sender/receiver lookup-table pipeline
reconstructs `c jStar` exactly. -/
theorem traceLookupTables_exact_recovery {n : ℕ} {C : TauCeti.LinearCode F256 (Fin n)}
    {jStar : Fin n} {g : Fin 8 → Fin n → F256}
    (hg : C.IsTraceRepairScheme (ZMod 2) jStar g)
    {c : Fin n → F256} (hc : c ∈ C) :
    receiverReconstruct (buildTraceLookupTables hg)
      (fun i ↦ senderRepairTraces (buildTraceLookupTables hg) i (byteToF256.symm (c i))) =
      c jStar :=
  (buildTraceLookupTables hg).exact_recovery hg.1 hc

/-- **Sender communication complexity**: the total number of bits transmitted by all helper nodes
`i ≠ jStar` in `buildTraceLookupTables hg` equals
`InformationTheory.traceRepairBandwidth (ZMod 2) jStar g`. -/
theorem traceRepair_sender_communication_bits {n : ℕ} {C : TauCeti.LinearCode F256 (Fin n)}
    {jStar : Fin n} {g : Fin 8 → Fin n → F256}
    (hg : C.IsTraceRepairScheme (ZMod 2) jStar g) :
    (∑ i ∈ Finset.univ.erase jStar, (buildTraceLookupTables hg).rank i) =
      InformationTheory.traceRepairBandwidth (ZMod 2) jStar g := by
  rw [InformationTheory.traceRepairBandwidth_def]
  exact Finset.sum_congr rfl fun i _ ↦ (buildTraceLookupTables hg).rank_eq i

/-- Concrete Section 5.2 non-vacuity witness over $\mathbb{F}_{256}$: on a `[4, 2]`
Reed–Solomon code, `buildTraceLookupTables` applied to the 16-bit naive polynomial repair
scheme reconstructs lost symbol `c 0` from a nonzero codeword `c` using `16` helper bits. -/
theorem exists_traceLookupTables_witness_f256 :
    let α : Fin 4 → F256 := ![byteToF256 0, byteToF256 1, byteToF256 2, byteToF256 3]
    let C : TauCeti.LinearCode F256 (Fin 4) := TauCeti.reedSolomonCode α 2
    ∃ (g : Fin 8 → Fin 4 → F256)
      (hg : C.IsTraceRepairScheme (ZMod 2) 0 g)
      (c : Fin 4 → F256),
      TauCeti.IsMDS C ∧
        c ≠ 0 ∧
        c ∈ C ∧
        receiverReconstruct (buildTraceLookupTables hg)
          (fun i ↦ senderRepairTraces (buildTraceLookupTables hg) i
            (byteToF256.symm (c i))) = c 0 ∧
        (∑ i ∈ Finset.univ.erase (0 : Fin 4), (buildTraceLookupTables hg).rank i) = 16 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  dsimp only
  let α : Fin 4 → F256 := ![byteToF256 0, byteToF256 1, byteToF256 2, byteToF256 3]
  have hα : Function.Injective α := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> dsimp only [α] at hij
    all_goals first
      | rfl
      | exact absurd (byteToF256.injective hij) (by decide)
  have hmds : TauCeti.IsMDS (TauCeti.reedSolomonCode α 2) :=
    TauCeti.isMDS_reedSolomonCode hα (by decide : 1 ≤ 2) (by decide : 2 ≤ Fintype.card (Fin 4))
  let b : Module.Basis (Fin 8) (ZMod 2) F256 :=
    Module.finBasisOfFinrankEq (ZMod 2) F256 finrank_f256
  let S : Finset (Fin 4) := {1, 2}
  have h0S : (0 : Fin 4) ∉ S := by decide
  have hScard : S.card = 2 := by decide
  have hpoly : InformationTheory.IsPolyTraceRepairScheme (ZMod 2) α 2 0
      (InformationTheory.naivePolyRepair α 0 S b) :=
    InformationTheory.isPolyTraceRepairScheme_naivePolyRepair hα h0S hScard b
  let g : Fin 8 → Fin 4 → F256 :=
    InformationTheory.polyDualWords hα 1 (InformationTheory.naivePolyRepair α 0 S b)
  have hg : (TauCeti.reedSolomonCode α 2).IsTraceRepairScheme (ZMod 2) 0 g :=
    hpoly.isTraceRepairScheme_reedSolomonCode hα (by decide : 2 ≤ Fintype.card (Fin 4))
  let c : Fin 4 → F256 := fun _ ↦ 1
  have hc_ne : c ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
  have hc_mem : c ∈ TauCeti.reedSolomonCode α 2 :=
    TauCeti.mem_reedSolomonCode.mpr
      ⟨1, Polynomial.mem_degreeLT.mpr (by simp), fun _ ↦ Polynomial.eval_one⟩
  have hrec : receiverReconstruct (buildTraceLookupTables hg)
      (fun i ↦ senderRepairTraces (buildTraceLookupTables hg) i (byteToF256.symm (c i))) = c 0 :=
    traceLookupTables_exact_recovery hg hc_mem
  have hbw : (∑ i ∈ Finset.univ.erase (0 : Fin 4), (buildTraceLookupTables hg).rank i) = 16 := by
    rw [traceRepair_sender_communication_bits hg,
      InformationTheory.traceRepairBandwidth_polyDualWords,
      InformationTheory.polyRepairBandwidth_naivePolyRepair hα h0S hScard b]
  exact ⟨g, hg, c, hmds, hc_ne, hc_mem, hrec, hbw⟩

end TraceLookupImplementation

end Papers.arxiv_2205_11015
