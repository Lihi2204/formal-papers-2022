module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eoghan McDowell, "Large $p$-core
   $p'$-partitions and walks on the additive residue graph", arXiv:2207.01824,
   https://arxiv.org/abs/2207.01824. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_01824.Basic
public import Mathlib.Data.ZMod.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rightmost Abaci, Row Multiplicities, and Abacus Residue Sequences

This module formalizes Section 2.2 (Definition 2.4) and Section 2.3 (Definition 2.5) of Eoghan
McDowell, *Large $p$-core $p'$-partitions and walks on the additive residue graph*
(`arXiv:2207.01824`):

- **Rightmost beads (`IsRightmostAbacus`) and row multiplicities (`rowMult`)**:
  Characterizes $p$-core partitions whose beads are all rightmost in their rows as those with
  weakly increasing bead multiplicities $b_1 \le b_2 \le \dots \le b_{p-1}$, defines the $i$-th row
  multiplicity $m_i = b_i - b_{i-1}$ (Definition 2.4), and establishes bijective reconstruction
  `ofRowMult`.
- **Abacus residue sequence (`abacusResidueSeq`)**:
  Formalizes Definition 2.5 as the list of partial sums modulo $p$ obtained by adding $i$ a total of
  $m_i$ times for $i = 1, \dots, p - 1$, proving that a rightmost $p$-core partition is a
  $p'$-partition if and only if $0$ does not appear in its abacus residue sequence.
- **Row-multiplicity monotonicity (`card_ofRowMult_le_of_le`, `card_ofRowMult_lt_of_le_of_lt`)**:
  Proves that enlarging row multiplicities strictly increases the size of the reconstructed
  partition.

## Main declarations

- `Papers.«arxiv-2207.01824».IsRightmostAbacus`: predicate that all beads are rightmost in their
  rows.
- `Papers.«arxiv-2207.01824».rowMult`, `Papers.«arxiv-2207.01824».beadMultOfRowMult`,
  `Papers.«arxiv-2207.01824».ofRowMult`: row multiplicities and reconstruction (Definition 2.4).
- `Papers.«arxiv-2207.01824».abacusResidueSeqOfRowMult`,
  `Papers.«arxiv-2207.01824».abacusResidueSeq`,
  `Papers.«arxiv-2207.01824».isPPrimePartition_iff_zero_notMem_abacusResidueSeq`: abacus residue
  sequence and $p'$-partition characterization (Definition 2.5).
- `Papers.«arxiv-2207.01824».card_ofRowMult_le_of_le`,
  `Papers.«arxiv-2207.01824».card_ofRowMult_lt_of_le_of_lt`: monotonicity of partition size in row
  multiplicities.
- `Papers.«arxiv-2207.01824».fig_abacus_parameters_five`: concrete verification of Figure 2.1 at
  $p = 5$.

## Source correspondence

Source file: `p-core_pprime-partitions_arxiv2.tex`
(`arXiv:2207.01824v2`):

- Section 2.2, `\label{def:row_multiplicities}`: `IsRightmostAbacus`, `rowMult`, `rowMult_def`,
  `ofRowMult`.
- Section 2.3, `\label{def:abacus residue sequence}`: `abacusResidueSeqOfRowMult`,
  `abacusResidueSeq`, `isPPrimePartition_iff_zero_notMem_abacusResidueSeq`.
- Figure 2.1 (`\label{fig:abacus_parameters}`): `fig_abacus_parameters_five`.
-/

@[expose] public section

open scoped BigOperators Finset

namespace Papers.arxiv_2207_01824

/-! ### Rightmost beads and row multiplicities (Definition 2.4) -/

/-- A $p$-core partition `μ` has **all beads rightmost in their rows** if its bead multiplicities
are weakly increasing on `1 ≤ i < p` (equivalently, every row with a bead on runner `i` also has a
bead on every runner `j` with `i ≤ j < p`). -/
def IsRightmostAbacus (p : ℕ) {n : ℕ} (μ : Nat.Partition n) : Prop :=
  MonotoneOn (beadMult p μ) (Set.Ico 1 p)

/-- Characterization of `IsRightmostAbacus`. -/
@[simp]
theorem isRightmostAbacus_iff {p n : ℕ} {μ : Nat.Partition n} :
    IsRightmostAbacus p μ ↔ MonotoneOn (beadMult p μ) (Set.Ico 1 p) :=
  Iff.rfl

/-- Row-wise characterization of `IsRightmostAbacus` for a $p$-core partition: for `1 ≤ i ≤ j < p`
and any row `k`, if `(k, i)` has a bead then `(k, j)` has a bead. -/
theorem isRightmostAbacus_iff_row_rightmost {p n : ℕ} (hp : 1 ≤ p) {μ : Nat.Partition n}
    (hcore : μ.IsCore p) :
    IsRightmostAbacus p μ ↔
      ∀ i ∈ Set.Ico 1 p, ∀ j ∈ Set.Ico 1 p, i ≤ j → ∀ k : ℕ,
        k * p + i ∈ μ.betaSet → k * p + j ∈ μ.betaSet := by
  constructor
  · intro hrm i hi j hj hij k hk
    have hki : k < beadMult p μ i := by
      obtain ⟨i', hi', k', hk', heq⟩ := (mem_betaSet_iff_of_isCore hp hcore).mp hk
      obtain ⟨_, hip⟩ := Finset.mem_Ico.mp hi'
      have hmod := congrArg (· % p) heq
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hi.2,
        Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hip] at hmod
      subst hmod
      have hkeq : k = k' := by nlinarith
      rwa [hkeq]
    exact (mem_betaSet_iff_of_isCore hp hcore).mpr
      ⟨j, Finset.mem_Ico.mpr hj, k, hki.trans_le (hrm hi hj hij), rfl⟩
  · intro hrow i hi j hj hij
    by_contra hlt
    have hgt : beadMult p μ j < beadMult p μ i := Nat.lt_of_not_ge hlt
    have hmem_i : beadMult p μ j * p + i ∈ μ.betaSet :=
      (mem_betaSet_iff_of_isCore hp hcore).mpr
        ⟨i, Finset.mem_Ico.mpr hi, beadMult p μ j, hgt, rfl⟩
    have hmem_j := hrow i hi j hj hij (beadMult p μ j) hmem_i
    obtain ⟨j', hj', k', hk', heq⟩ := (mem_betaSet_iff_of_isCore hp hcore).mp hmem_j
    obtain ⟨_, hjp⟩ := Finset.mem_Ico.mp hj'
    have hmod := congrArg (· % p) heq
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hj.2,
      Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hjp] at hmod
    subst hmod
    have hkeq : beadMult p μ j = k' := by nlinarith
    omega

/-- **Definition 2.4**: The **$i$-th row multiplicity** `rowMult p μ i` of a $p$-core partition
with beads rightmost within their rows, equal to `beadMult p μ i - beadMult p μ (i - 1)`. -/
def rowMult (p : ℕ) {n : ℕ} (μ : Nat.Partition n) (i : ℕ) : ℕ :=
  beadMult p μ i - beadMult p μ (i - 1)

/-- Definitional formula for `rowMult`. -/
theorem rowMult_def (p : ℕ) {n : ℕ} (μ : Nat.Partition n) (i : ℕ) :
    rowMult p μ i = beadMult p μ i - beadMult p μ (i - 1) :=
  rfl

/-- For `1 ≤ p` and a $p$-core partition `μ`, the first row multiplicity equals the first bead
multiplicity. -/
theorem rowMult_one_eq_beadMult_one {p n : ℕ} (hp : 1 ≤ p) {μ : Nat.Partition n}
    (hcore : μ.IsCore p) :
    rowMult p μ 1 = beadMult p μ 1 := by
  rw [rowMult_def, Nat.sub_self, beadMult_zero_eq_zero hp hcore, Nat.sub_zero]

/-- For `1 ≤ p` and a rightmost $p$-core partition `μ`, each bead multiplicity `beadMult p μ i`
(`1 ≤ i < p`) is the cumulative sum of row multiplicities `∑ j ∈ Finset.Icc 1 i, rowMult p μ j`. -/
theorem beadMult_eq_sum_rowMult {p n i : ℕ} (hp : 1 ≤ p) (hi1 : 1 ≤ i) (hip : i < p)
    {μ : Nat.Partition n} (hcore : μ.IsCore p) (hrm : IsRightmostAbacus p μ) :
    beadMult p μ i = ∑ j ∈ Finset.Icc 1 i, rowMult p μ j := by
  induction i, hi1 using Nat.le_induction with
  | base =>
    simp [rowMult_one_eq_beadMult_one hp hcore]
  | succ k hk ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ← ih (by omega), rowMult_def, Nat.add_sub_cancel]
    have hle : beadMult p μ k ≤ beadMult p μ (k + 1) :=
      hrm ⟨hk, by omega⟩ ⟨by omega, hip⟩ (Nat.le_succ k)
    omega

/-- Cumulative bead multiplicities `b i = ∑ j ∈ Finset.Icc 1 i, m j` defined by row multiplicities
`m : ℕ → ℕ`. -/
def beadMultOfRowMult (m : ℕ → ℕ) (i : ℕ) : ℕ :=
  ∑ j ∈ Finset.Icc 1 i, m j

/-- Definitional formula for `beadMultOfRowMult`. -/
theorem beadMultOfRowMult_def (m : ℕ → ℕ) (i : ℕ) :
    beadMultOfRowMult m i = ∑ j ∈ Finset.Icc 1 i, m j :=
  rfl

/-- At `i = 0`, `beadMultOfRowMult m 0 = 0`. -/
@[simp]
theorem beadMultOfRowMult_zero (m : ℕ → ℕ) : beadMultOfRowMult m 0 = 0 := by
  simp [beadMultOfRowMult_def]

/-- Recurrence for `beadMultOfRowMult`:
`beadMultOfRowMult m (i + 1) = beadMultOfRowMult m i + m (i + 1)`. -/
theorem beadMultOfRowMult_succ (m : ℕ → ℕ) (i : ℕ) :
    beadMultOfRowMult m (i + 1) = beadMultOfRowMult m i + m (i + 1) := by
  simp [beadMultOfRowMult_def, Finset.sum_Icc_succ_top]

/-- `beadMultOfRowMult m` is monotone on `ℕ`. -/
theorem monotone_beadMultOfRowMult (m : ℕ → ℕ) : Monotone (beadMultOfRowMult m) := by
  intro a b hab
  simp only [beadMultOfRowMult_def]
  exact Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_right hab)

/-- The rightmost $p$-core partition reconstructed from row multiplicities `m : ℕ → ℕ`. -/
def ofRowMult (p : ℕ) (m : ℕ → ℕ) : Σ n : ℕ, Nat.Partition n :=
  ofBeadMult p (beadMultOfRowMult m)

/-- Definitional formula for `ofRowMult`. -/
theorem ofRowMult_def (p : ℕ) (m : ℕ → ℕ) :
    ofRowMult p m = ofBeadMult p (beadMultOfRowMult m) :=
  rfl

/-- For `1 ≤ p`, `ofRowMult p m` is a $p$-core partition. -/
theorem isCore_ofRowMult {p : ℕ} (hp : 1 ≤ p) (m : ℕ → ℕ) : (ofRowMult p m).2.IsCore p :=
  isCore_ofBeadMult hp (beadMultOfRowMult m)

/-- `ofRowMult p m` has all beads rightmost in their rows. -/
theorem isRightmost_ofRowMult (p : ℕ) (m : ℕ → ℕ) :
    IsRightmostAbacus p (ofRowMult p m).2 := by
  intro i hi j hj hij
  rw [ofRowMult_def, beadMult_ofBeadMult (Finset.mem_Ico.mpr hi),
    beadMult_ofBeadMult (Finset.mem_Ico.mpr hj)]
  exact monotone_beadMultOfRowMult m hij

/-- For `1 ≤ p` and `i ∈ Finset.Ico 1 p`, `rowMult p (ofRowMult p m).2 i = m i`. -/
theorem rowMult_ofRowMult {p i : ℕ} (hp : 1 ≤ p) (hi : i ∈ Finset.Ico 1 p) (m : ℕ → ℕ) :
    rowMult p (ofRowMult p m).2 i = m i := by
  obtain ⟨hi1, hip⟩ := Finset.mem_Ico.mp hi
  rw [rowMult_def, ofRowMult_def, beadMult_ofBeadMult hi]
  rcases eq_or_lt_of_le hi1 with rfl | hgt
  · rw [Nat.sub_self, beadMult_zero_eq_zero hp (isCore_ofBeadMult hp _), beadMultOfRowMult_succ]
    simp
  · have hi_pred : i - 1 ∈ Finset.Ico 1 p := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    rw [beadMult_ofBeadMult hi_pred]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (by omega : 2 ≤ i)
    have hsub : 2 + k - 1 = k + 1 := by omega
    have heq : 2 + k = (k + 1) + 1 := by omega
    rw [hsub, heq, beadMultOfRowMult_succ, Nat.add_sub_cancel_left]

/-- Every rightmost $p$-core partition is recovered by `ofRowMult p (rowMult p μ)`. -/
theorem ofRowMult_rowMult {p n : ℕ} (hp : 1 ≤ p) {μ : Nat.Partition n} (hcore : μ.IsCore p)
    (hrm : IsRightmostAbacus p μ) :
    ofRowMult p (rowMult p μ) = ⟨n, μ⟩ := by
  have hβ : abacusBetaSet p (beadMultOfRowMult (rowMult p μ)) = μ.betaSet := by
    ext h
    rw [mem_abacusBetaSet_iff, mem_betaSet_iff_of_isCore hp hcore]
    refine exists_congr fun i ↦ and_congr_right fun hi ↦ ?_
    obtain ⟨hi1, hip⟩ := Finset.mem_Ico.mp hi
    rw [beadMultOfRowMult_def, ← beadMult_eq_sum_rowMult hp hi1 hip hcore hrm]
  have hdiag : YoungDiagram.ofBetaSet (abacusBetaSet p (beadMultOfRowMult (rowMult p μ))) =
      YoungDiagram.ofPartition μ := by
    rw [hβ, Nat.Partition.betaSet_def, YoungDiagram.ofBetaSet_betaSet]
  have hcard : (YoungDiagram.ofBetaSet (abacusBetaSet p (beadMultOfRowMult (rowMult p μ)))).card =
      n := by
    rw [hdiag, YoungDiagram.card_ofPartition]
  rw [ofRowMult_def, ofBeadMult_def]
  revert hdiag hcard
  generalize YoungDiagram.ofBetaSet (abacusBetaSet p (beadMultOfRowMult (rowMult p μ))) = D
  rintro hdiag rfl
  refine Sigma.ext rfl (heq_of_eq (Nat.Partition.ext ?_))
  change (D.toPartition rfl).parts = μ.parts
  have hrow : (D.rowLens : Multiset ℕ) =
      ((YoungDiagram.ofPartition μ).rowLens : Multiset ℕ) :=
    congrArg (fun E : YoungDiagram ↦ (E.rowLens : Multiset ℕ)) hdiag
  rw [YoungDiagram.toPartition_parts, hrow, YoungDiagram.rowLens_ofPartition_eq_sort_parts,
    Multiset.sort_eq]

/-- Integer size formula for `ofBeadMult p b`. -/
theorem two_mul_card_ofBeadMult_int {p : ℕ} (hp : 1 ≤ p) (b : ℕ → ℕ) :
    2 * ((ofBeadMult p b).1 : ℤ) =
      (∑ i ∈ Finset.Ico 1 p, (b i : ℤ)) * (1 - (∑ i ∈ Finset.Ico 1 p, (b i : ℤ)) - (p : ℤ)) +
        (p : ℤ) * ∑ i ∈ Finset.Ico 1 p, (b i : ℤ) ^ 2 +
        2 * ∑ i ∈ Finset.Ico 1 p, (i : ℤ) * (b i : ℤ) := by
  have hcore := isCore_ofBeadMult hp b
  have h2 := two_mul_card_eq_of_isCore hp hcore
  have hlen : ((ofBeadMult p b).2.parts.card : ℤ) = ∑ i ∈ Finset.Ico 1 p, (b i : ℤ) := by
    rw [card_parts_eq_sum_beadMult hp hcore, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [beadMult_ofBeadMult hi]
  have hsq : ∑ i ∈ Finset.Ico 1 p, (beadMult p (ofBeadMult p b).2 i : ℤ) ^ 2 =
      ∑ i ∈ Finset.Ico 1 p, (b i : ℤ) ^ 2 := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [beadMult_ofBeadMult hi]
  have hlin : ∑ i ∈ Finset.Ico 1 p, (i : ℤ) * (beadMult p (ofBeadMult p b).2 i : ℤ) =
      ∑ i ∈ Finset.Ico 1 p, (i : ℤ) * (b i : ℤ) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [beadMult_ofBeadMult hi]
  rw [h2, hlen, hsq, hlin]

/-! ### Part sizes of a $p$-core partition and the abacus residue sequence (Definition 2.5) -/

/-- The list of row gap counts `[1, ..., 1, 2, ..., 2, ..., p - 1, ..., p - 1]` determined by row
multiplicities `m : ℕ → ℕ`. -/
def gapSeqOfRowMult (p : ℕ) (m : ℕ → ℕ) : List ℕ :=
  (List.range' 1 (p - 1)).flatMap fun i ↦ List.replicate (m i) i

/-- Definitional formula for `gapSeqOfRowMult`. -/
theorem gapSeqOfRowMult_def (p : ℕ) (m : ℕ → ℕ) :
    gapSeqOfRowMult p m = (List.range' 1 (p - 1)).flatMap fun i ↦ List.replicate (m i) i :=
  rfl

/-- **Definition 2.5**: The **abacus residue sequence** generated by row multiplicities `m`,
obtained by starting at `0 : ZMod p` and successively adding each entry of `gapSeqOfRowMult p m`. -/
def abacusResidueSeqOfRowMult (p : ℕ) (m : ℕ → ℕ) : List (ZMod p) :=
  ((gapSeqOfRowMult p m).scanl (fun (acc : ZMod p) (x : ℕ) ↦ acc + (x : ZMod p)) 0).tail

/-- Definitional formula for `abacusResidueSeqOfRowMult`. -/
theorem abacusResidueSeqOfRowMult_def (p : ℕ) (m : ℕ → ℕ) :
    abacusResidueSeqOfRowMult p m =
      ((gapSeqOfRowMult p m).scanl (fun (acc : ZMod p) (x : ℕ) ↦ acc + (x : ZMod p)) 0).tail :=
  rfl

/-- **Definition 2.5**: The **abacus residue sequence** of a partition `μ`. -/
def abacusResidueSeq (p : ℕ) {n : ℕ} (μ : Nat.Partition n) : List (ZMod p) :=
  abacusResidueSeqOfRowMult p (rowMult p μ)

/-- Definitional formula for `abacusResidueSeq`. -/
theorem abacusResidueSeq_def (p : ℕ) {n : ℕ} (μ : Nat.Partition n) :
    abacusResidueSeq p μ = abacusResidueSeqOfRowMult p (rowMult p μ) :=
  rfl

private theorem sum_map_range'_eq (m : ℕ → ℕ) (a n : ℕ) :
    ((List.range' a n).map m).sum = ∑ i ∈ Finset.Ico a (a + n), m i := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    rw [List.range'_succ, List.map_cons, List.sum_cons, ih (a + 1)]
    have hico : Finset.Ico a (a + (n + 1)) = insert a (Finset.Ico (a + 1) (a + 1 + n)) := by
      ext x
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    rw [hico, Finset.sum_insert (by simp)]

/-- Prefix sums of a `List ℕ` in `ZMod p` via `List.scanl`. -/
theorem scanl_add_nat_tail_getElem (l : List ℕ) (p : ℕ) (r : ℕ)
    (hr : r < (((l.scanl (fun (acc : ZMod p) (x : ℕ) ↦ acc + (x : ZMod p)) 0).tail).length)) :
    ((l.scanl (fun (acc : ZMod p) (x : ℕ) ↦ acc + (x : ZMod p)) 0).tail)[r] =
      (((l.take (r + 1)).sum : ℕ) : ZMod p) := by
  have hshift : ∀ (s : List ℕ) (z : ZMod p) (k : ℕ)
      (hk : k < (s.scanl (fun (acc : ZMod p) (x : ℕ) ↦ acc + (x : ZMod p)) z).length),
      (s.scanl (fun (acc : ZMod p) (x : ℕ) ↦ acc + (x : ZMod p)) z)[k] =
        z + (((s.take k).sum : ℕ) : ZMod p) := by
    intro s
    induction s with
    | nil =>
      intro z k hk
      simp only [List.scanl_nil, List.length_singleton] at hk
      obtain rfl : k = 0 := by omega
      simp
    | cons b s' ihs =>
      intro z k hk
      cases k with
      | zero => simp [List.scanl_cons]
      | succ k' =>
        simp only [List.scanl_cons, List.getElem_cons_succ, List.take_succ_cons, List.sum_cons,
          Nat.cast_add]
        simp only [List.scanl_cons, List.length_cons, List.length_scanl] at hk
        rw [ihs (z + (b : ZMod p)) k' (by rw [List.length_scanl]; omega)]
        ring
  cases l with
  | nil => simp [List.scanl_nil] at hr
  | cons a t =>
    have hscan :
        ((a :: t).scanl (fun (acc : ZMod p) (x : ℕ) ↦ acc + (x : ZMod p)) 0).tail =
          t.scanl (fun (acc : ZMod p) (x : ℕ) ↦ acc + (x : ZMod p)) ((a : ℕ) : ZMod p) := by
      simp [List.scanl_cons]
    simp only [hscan] at hr ⊢
    rw [hshift t ((a : ℕ) : ZMod p) r hr]
    simp [add_comm]

/-- Length of `gapSeqOfRowMult p m`. -/
theorem length_gapSeqOfRowMult (p : ℕ) (m : ℕ → ℕ) :
    (gapSeqOfRowMult p m).length = beadMultOfRowMult m (p - 1) := by
  rw [gapSeqOfRowMult_def, List.length_flatMap]
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp [beadMultOfRowMult_def]
  · rw [List.map_congr_left (g := m) (fun x _ ↦ List.length_replicate),
      sum_map_range'_eq, beadMultOfRowMult_def]
    congr 1
    ext x
    simp only [Finset.mem_Ico, Finset.mem_Icc]
    omega

/-- Membership characterization for `μ.parts` via `μ.betaSet`. -/
theorem mem_parts_iff_exists_betaSet {n a : ℕ} (μ : Nat.Partition n) :
    a ∈ μ.parts ↔ ∃ h ∈ μ.betaSet,
      a = #{x ∈ Finset.range h | x ∉ μ.betaSet} := by
  set D := YoungDiagram.ofPartition μ
  have hparts : μ.parts = (D.rowLens : Multiset ℕ) := by
    rw [YoungDiagram.rowLens_ofPartition_eq_sort_parts, Multiset.sort_eq]
  rw [hparts, Multiset.mem_coe, YoungDiagram.rowLens, List.mem_map]
  have hrow_formula : ∀ r : ℕ, r < D.colLen 0 →
      D.rowLen r = #{x ∈ Finset.range (D.firstColHook r) | x ∉ D.betaSet} := by
    intro r hr
    set h := D.firstColHook r
    have hsplit : #{x ∈ Finset.range h | x ∈ D.betaSet} +
        #{x ∈ Finset.range h | x ∉ D.betaSet} = (Finset.range h).card :=
      Finset.card_filter_add_card_filter_not (p := (· ∈ D.betaSet))
    have hbefore : {x ∈ Finset.range h | x ∈ D.betaSet} =
        (Finset.Ioo r (D.colLen 0)).image D.firstColHook := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_range, YoungDiagram.mem_betaSet_iff,
        Finset.mem_image, Finset.mem_Ioo]
      constructor
      · rintro ⟨hxlt, ⟨j, hj, rfl⟩⟩
        refine ⟨j, ⟨?_, hj⟩, rfl⟩
        by_contra hle
        rcases eq_or_lt_of_le (not_lt.mp hle) with rfl | hlt
        · exact lt_irrefl _ hxlt
        · exact (D.firstColHook_lt_firstColHook hlt hr).not_gt hxlt
      · rintro ⟨j, ⟨hrj, hj⟩, rfl⟩
        exact ⟨D.firstColHook_lt_firstColHook hrj hj, ⟨j, hj, rfl⟩⟩
    have hcard_before : #{x ∈ Finset.range h | x ∈ D.betaSet} = D.colLen 0 - 1 - r := by
      rw [hbefore, Finset.card_image_of_injOn, Nat.card_Ioo]
      · omega
      · intro u hu v hv huv
        rw [Finset.mem_coe, Finset.mem_Ioo] at hu hv
        exact D.injOn_firstColHook hu.2 hv.2 huv
    rw [Finset.card_range, hcard_before] at hsplit
    have hhook : h = D.rowLen r + (D.colLen 0 - 1 - r) := D.firstColHook_eq_rowLen_add hr
    omega
  constructor
  · rintro ⟨r, hr, rfl⟩
    rw [List.mem_range] at hr
    exact ⟨D.firstColHook r, D.firstColHook_mem_betaSet hr, hrow_formula r hr⟩
  · rintro ⟨h, hh, rfl⟩
    obtain ⟨r, hr, rfl⟩ := YoungDiagram.mem_betaSet_iff.mp hh
    exact ⟨r, List.mem_range.mpr hr, hrow_formula r hr⟩

private theorem gaps_before_row_bead {p r c : ℕ} (hp : 2 ≤ p) {b : ℕ → ℕ}
    (hb : MonotoneOn b (Set.Ico 1 p)) (hc1 : 1 ≤ c) (hcp : c < p)
    (hmem : r * p + c ∈ abacusBetaSet p b) :
    #{x ∈ Finset.range (r * p + c) | x ∉ abacusBetaSet p b} =
      ∑ s ∈ Finset.range (r + 1), (p - #{j ∈ Finset.Ico 1 p | s < b j}) := by
  have hrc : r < b c := by
    obtain ⟨j, hj, k, hk, heq⟩ := mem_abacusBetaSet_iff.mp hmem
    obtain ⟨_, hjp⟩ := Finset.mem_Ico.mp hj
    have hmod := congrArg (· % p) heq
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hcp,
      Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hjp] at hmod
    subst hmod
    have : r = k := by nlinarith
    rwa [this]
  have hrange_split : Finset.range (r * p + c) =
      ((Finset.range r).biUnion fun s ↦ (Finset.range p).image fun j ↦ s * p + j) ∪
        ((Finset.range c).image fun j ↦ r * p + j) := by
    ext x
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image]
    constructor
    · intro hx
      have hdiv : (x / p) * p + x % p = x := by rw [Nat.mul_comm]; exact Nat.div_add_mod x p
      have hmod_lt : x % p < p := Nat.mod_lt x (by omega)
      by_cases hxr : x / p < r
      · exact Or.inl ⟨x / p, hxr, x % p, hmod_lt, hdiv⟩
      · have hle_div : x / p ≤ r :=
          Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (by omega)).mpr (by nlinarith))
        have hxeq : x / p = r := le_antisymm hle_div (not_lt.mp hxr)
        exact Or.inr ⟨x % p, by nlinarith, by rw [← hxeq, hdiv]⟩
    · rintro (⟨s, hs, j, hj, rfl⟩ | ⟨j, hj, rfl⟩)
      · nlinarith
      · omega
  have hdisj : Disjoint
      ((Finset.range r).biUnion fun s ↦ (Finset.range p).image fun j ↦ s * p + j)
      ((Finset.range c).image fun j ↦ r * p + j) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_image] at hx1 hx2
    obtain ⟨s, hs, j₁, hj₁, rfl⟩ := hx1
    obtain ⟨j₂, hj₂, heq⟩ := hx2
    nlinarith
  have hpwd : ((Finset.range r : Set ℕ)).PairwiseDisjoint
      fun s ↦ (Finset.range p).image fun j ↦ s * p + j := by
    intro s₁ _ s₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_image, Finset.mem_range] at hx1 hx2
    obtain ⟨j₁, hj₁, rfl⟩ := hx1
    obtain ⟨j₂, hj₂, heq⟩ := hx2
    have : s₁ = s₂ := by nlinarith
    exact hne this
  rw [hrange_split, Finset.filter_union, Finset.card_union_of_disjoint
    (Finset.disjoint_filter_filter hdisj), Finset.filter_biUnion,
    Finset.card_biUnion fun s₁ hs₁ s₂ hs₂ hne ↦
      Finset.disjoint_filter_filter (hpwd hs₁ hs₂ hne)]
  have hrow_prev : ∀ s < r,
      #{x ∈ (Finset.range p).image (fun j ↦ s * p + j) | x ∉ abacusBetaSet p b} =
        p - #{j ∈ Finset.Ico 1 p | s < b j} := by
    intro s _
    have hfilt : {x ∈ (Finset.range p).image (fun j ↦ s * p + j) | x ∉ abacusBetaSet p b} =
        ((Finset.range p).filter fun j ↦ s * p + j ∉ abacusBetaSet p b).image
          (fun j ↦ s * p + j) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range]
      aesop
    rw [hfilt, Finset.card_image_of_injective _ (fun a d had ↦ by omega)]
    have hsplit_p : #{j ∈ Finset.range p | s * p + j ∈ abacusBetaSet p b} +
        #{j ∈ Finset.range p | s * p + j ∉ abacusBetaSet p b} = (Finset.range p).card :=
      Finset.card_filter_add_card_filter_not (p := fun j ↦ s * p + j ∈ abacusBetaSet p b)
    have hbeads_s : {j ∈ Finset.range p | s * p + j ∈ abacusBetaSet p b} =
        {j ∈ Finset.Ico 1 p | s < b j} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range, mem_abacusBetaSet_iff]
      constructor
      · rintro ⟨hjp, j', hj', k', hk', heq⟩
        obtain ⟨hj'1, hj'p⟩ := Finset.mem_Ico.mp hj'
        have hmod := congrArg (· % p) heq
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hjp,
          Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hj'p] at hmod
        subst hmod
        have : s = k' := by nlinarith
        exact ⟨Finset.mem_Ico.mpr ⟨hj'1, hjp⟩, this ▸ hk'⟩
      · rintro ⟨hj_ico, hsb⟩
        obtain ⟨_, hjp⟩ := Finset.mem_Ico.mp hj_ico
        exact ⟨hjp, j, hj_ico, s, hsb, rfl⟩
    rw [Finset.card_range, hbeads_s] at hsplit_p
    omega
  have hrow_curr :
      #{x ∈ (Finset.range c).image (fun j ↦ r * p + j) | x ∉ abacusBetaSet p b} =
        p - #{j ∈ Finset.Ico 1 p | r < b j} := by
    have hmin_ne : ({j ∈ Finset.Ico 1 p | r < b j}).Nonempty :=
      ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hc1, hcp⟩, hrc⟩⟩
    set c₀ := ({j ∈ Finset.Ico 1 p | r < b j}).min' hmin_ne
    have hc₀_mem : c₀ ∈ {j ∈ Finset.Ico 1 p | r < b j} := Finset.min'_mem _ hmin_ne
    obtain ⟨hc₀_ico, hrc₀⟩ := Finset.mem_filter.mp hc₀_mem
    obtain ⟨hc₀_1, hc₀_p⟩ := Finset.mem_Ico.mp hc₀_ico
    have hc₀_le_c : c₀ ≤ c :=
      Finset.min'_le _ c (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hc1, hcp⟩, hrc⟩)
    have hbeads_r : {j ∈ Finset.Ico 1 p | r < b j} = Finset.Ico c₀ p := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_Ico]
      refine ⟨fun ⟨⟨hj1, hjp⟩, hrj⟩ ↦ ⟨?_, hjp⟩, fun ⟨hc₀j, hjp⟩ ↦ ⟨⟨by omega, hjp⟩, ?_⟩⟩
      · exact Finset.min'_le _ j (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hj1, hjp⟩, hrj⟩)
      · exact hrc₀.trans_le (hb ⟨hc₀_1, hc₀_p⟩ ⟨by omega, hjp⟩ hc₀j)
    have hfilt : {x ∈ (Finset.range c).image (fun j ↦ r * p + j) | x ∉ abacusBetaSet p b} =
        (Finset.range c₀).image (fun j ↦ r * p + j) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨⟨j, hjc, rfl⟩, hnot⟩
        refine ⟨j, ?_, rfl⟩
        by_contra hge
        exact hnot (mem_abacusBetaSet_iff.mpr ⟨j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, r,
          hrc₀.trans_le (hb ⟨hc₀_1, hc₀_p⟩ ⟨by omega, by omega⟩ (by omega)), rfl⟩)
      · rintro ⟨j, hjc₀, rfl⟩
        refine ⟨⟨j, by omega, rfl⟩, ?_⟩
        rw [mem_abacusBetaSet_iff]
        rintro ⟨j', hj', k', hk', heq⟩
        obtain ⟨hj'1, hj'p⟩ := Finset.mem_Ico.mp hj'
        have hmod := congrArg (· % p) heq
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega : j < p),
          Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hj'p] at hmod
        subst hmod
        have hrk : r = k' := by nlinarith
        subst hrk
        have hj_mem : j ∈ {u ∈ Finset.Ico 1 p | r < b u} :=
          Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hj'1, hj'p⟩, hk'⟩
        have hle := Finset.min'_le _ j hj_mem
        omega
    rw [hfilt, Finset.card_image_of_injective _ (fun a d had ↦ by omega), Finset.card_range,
      hbeads_r, Nat.card_Ico]
    omega
  rw [Finset.sum_range_succ, Finset.sum_congr rfl fun s hs ↦ hrow_prev s (Finset.mem_range.mp hs),
    hrow_curr]

private theorem getElem_gapSeqOfRowMult_eq {p r : ℕ} (hp : 2 ≤ p) (m : ℕ → ℕ)
    (hr : r < (gapSeqOfRowMult p m).length) :
    (gapSeqOfRowMult p m)[r] =
      p - #{j ∈ Finset.Ico 1 p | r < beadMultOfRowMult m j} := by
  have hr_lt : r < beadMultOfRowMult m (p - 1) := by
    rwa [length_gapSeqOfRowMult] at hr
  set b := beadMultOfRowMult m
  have hb : Monotone b := monotone_beadMultOfRowMult m
  have hnonempty : ({j ∈ Finset.Ico 1 p | r < b j}).Nonempty :=
    ⟨p - 1, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hr_lt⟩⟩
  set c₀ := ({j ∈ Finset.Ico 1 p | r < b j}).min' hnonempty
  have hc₀_mem : c₀ ∈ {j ∈ Finset.Ico 1 p | r < b j} := Finset.min'_mem _ hnonempty
  obtain ⟨hc₀_ico, hrc₀⟩ := Finset.mem_filter.mp hc₀_mem
  obtain ⟨hc₀_1, hc₀_p⟩ := Finset.mem_Ico.mp hc₀_ico
  have hbeads_r : {j ∈ Finset.Ico 1 p | r < b j} = Finset.Ico c₀ p := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_Ico]
    refine ⟨fun ⟨⟨hj1, hjp⟩, hrj⟩ ↦ ⟨?_, hjp⟩, fun ⟨hc₀j, hjp⟩ ↦ ⟨⟨by omega, hjp⟩, ?_⟩⟩
    · exact Finset.min'_le _ j (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hj1, hjp⟩, hrj⟩)
    · exact hrc₀.trans_le (hb hc₀j)
  have hprev : b (c₀ - 1) ≤ r := by
    by_contra hlt
    have hgt : r < b (c₀ - 1) := Nat.lt_of_not_ge hlt
    rcases eq_or_lt_of_le hc₀_1 with h1 | h2
    · have hz : b (c₀ - 1) = 0 := by
        simp only [b, ← h1, Nat.sub_self, beadMultOfRowMult_zero]
      omega
    · obtain ⟨c', hc'⟩ := Nat.exists_eq_add_of_le (by omega : 2 ≤ c₀)
      have hc₀_sub : c₀ - 1 = 1 + c' := by omega
      have hmem_prev : c₀ - 1 ∈ {j ∈ Finset.Ico 1 p | r < b j} :=
        Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hgt⟩
      have hle := Finset.min'_le _ (c₀ - 1) hmem_prev
      omega
  have hsplit_range : List.range' 1 (p - 1) =
      List.range' 1 (c₀ - 1) ++ (c₀ :: List.range' (c₀ + 1) (p - 1 - c₀)) := by
    obtain ⟨c', hc'⟩ := Nat.exists_eq_add_of_le hc₀_1
    have hsub1 : c₀ - 1 = c' := by omega
    rw [hsub1]
    have h1 : p - 1 = c' + (1 + (p - 1 - c₀)) := by omega
    conv_lhs => rw [h1]
    rw [← List.range'_append]
    have h3 : 1 + 1 * c' = c₀ := by omega
    rw [h3, ← List.range'_append, List.range'_one]
    simp [Nat.add_comm]
  have hgap_eq : gapSeqOfRowMult p m =
      ((List.range' 1 (c₀ - 1)).flatMap fun i ↦ List.replicate (m i) i) ++
        (List.replicate (m c₀) c₀ ++
          ((List.range' (c₀ + 1) (p - 1 - c₀)).flatMap fun i ↦ List.replicate (m i) i)) := by
    rw [gapSeqOfRowMult_def, hsplit_range, List.flatMap_append, List.flatMap_cons]
  have hlen_left :
      ((List.range' 1 (c₀ - 1)).flatMap fun i ↦ List.replicate (m i) i).length = b (c₀ - 1) := by
    rw [List.length_flatMap, List.map_congr_left (g := m) (fun x _ ↦ List.length_replicate),
      sum_map_range'_eq]
    rcases eq_or_lt_of_le hc₀_1 with h1 | hgt
    · simp [b, ← h1]
    · simp only [b, beadMultOfRowMult_def]
      congr 1
      ext x
      simp only [Finset.mem_Ico, Finset.mem_Icc]
      omega
  have hmc₀ : m c₀ = b c₀ - b (c₀ - 1) := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hc₀_1
    have hsub : c₀ - 1 = k := by omega
    have heq : c₀ = k + 1 := by omega
    rw [hsub, heq]
    simp only [b, beadMultOfRowMult_succ]
    omega
  rw [hbeads_r, Nat.card_Ico]
  have hrhs : p - (p - c₀) = c₀ := by omega
  rw [hrhs]
  have hr_sub : r - ((List.range' 1 (c₀ - 1)).flatMap fun i ↦ List.replicate (m i) i).length <
      (List.replicate (m c₀) c₀).length := by
    rw [List.length_replicate]
    omega
  simp only [hgap_eq]
  rw [List.getElem_append_right (by omega), List.getElem_append_left hr_sub,
    List.getElem_replicate]

/-- Partial sums of `gapSeqOfRowMult p m` equal the cumulative preceding gap counts of rows
`0, ..., r`. -/
theorem take_sum_gapSeqOfRowMult_eq {p r : ℕ} (hp : 2 ≤ p) (m : ℕ → ℕ)
    (hr : r < beadMultOfRowMult m (p - 1)) :
    ((gapSeqOfRowMult p m).take (r + 1)).sum =
      ∑ s ∈ Finset.range (r + 1), (p - #{j ∈ Finset.Ico 1 p | s < beadMultOfRowMult m j}) := by
  have hlen : (gapSeqOfRowMult p m).length = beadMultOfRowMult m (p - 1) :=
    length_gapSeqOfRowMult p m
  induction r with
  | zero =>
    have h0 : 0 < (gapSeqOfRowMult p m).length := by omega
    have hne : gapSeqOfRowMult p m ≠ [] := List.ne_nil_of_length_pos h0
    cases hseq : gapSeqOfRowMult p m with
    | nil => exact absurd hseq hne
    | cons hd tl =>
      have hhd : hd = (gapSeqOfRowMult p m)[0] := by simp [hseq]
      simp [hhd, getElem_gapSeqOfRowMult_eq hp m h0]
  | succ r' ih =>
    have hr' : r' < beadMultOfRowMult m (p - 1) := by omega
    have hsucc_lt : r' + 1 < (gapSeqOfRowMult p m).length := by omega
    rw [List.take_succ_eq_append_getElem hsucc_lt, List.sum_append, List.sum_singleton,
      Finset.sum_range_succ, ih hr', getElem_gapSeqOfRowMult_eq hp m hsucc_lt]

/-- Part-size characterization of `ofRowMult p m` in terms of prefix sums of
`gapSeqOfRowMult p m`. -/
theorem mem_parts_ofRowMult_iff {p a : ℕ} (hp : 2 ≤ p) (m : ℕ → ℕ) :
    a ∈ (ofRowMult p m).2.parts ↔
      ∃ r < beadMultOfRowMult m (p - 1), a = ((gapSeqOfRowMult p m).take (r + 1)).sum := by
  have hβ : (ofRowMult p m).2.betaSet = abacusBetaSet p (beadMultOfRowMult m) := by
    rw [Nat.Partition.betaSet_def, ofRowMult_def, ofBeadMult_def,
      YoungDiagram.ofPartition_toPartition,
      YoungDiagram.betaSet_ofBetaSet (fun _ hx ↦ pos_of_mem_abacusBetaSet hx)]
  have hb_mono : MonotoneOn (beadMultOfRowMult m) (Set.Ico 1 p) :=
    fun _ _ _ _ hab ↦ monotone_beadMultOfRowMult m hab
  rw [mem_parts_iff_exists_betaSet, hβ]
  constructor
  · rintro ⟨h, hh, rfl⟩
    obtain ⟨c, hc, r, hr, rfl⟩ := mem_abacusBetaSet_iff.mp hh
    obtain ⟨hc1, hcp⟩ := Finset.mem_Ico.mp hc
    have hr_lt : r < beadMultOfRowMult m (p - 1) :=
      hr.trans_le (monotone_beadMultOfRowMult m (by omega))
    refine ⟨r, hr_lt, ?_⟩
    rw [take_sum_gapSeqOfRowMult_eq hp m hr_lt, gaps_before_row_bead hp hb_mono hc1 hcp hh]
  · rintro ⟨r, hr, rfl⟩
    have hh : r * p + (p - 1) ∈ abacusBetaSet p (beadMultOfRowMult m) :=
      mem_abacusBetaSet_iff.mpr
        ⟨p - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, r, hr, rfl⟩
    refine ⟨r * p + (p - 1), hh, ?_⟩
    rw [take_sum_gapSeqOfRowMult_eq hp m hr,
      gaps_before_row_bead hp hb_mono (by omega) (by omega) hh]

/-- **Definition 2.5 characterization**: For `2 ≤ p` and any row-multiplicity sequence
`m : ℕ → ℕ`, the rightmost $p$-core partition `ofRowMult p m` is a $p'$-partition if and only if
`0 : ZMod p` does not occur in `abacusResidueSeqOfRowMult p m`. -/
theorem isPPrimePartition_ofRowMult_iff {p : ℕ} (hp : 2 ≤ p) (m : ℕ → ℕ) :
    IsPPrimePartition p (ofRowMult p m).2 ↔
      (0 : ZMod p) ∉ abacusResidueSeqOfRowMult p m := by
  have : NeZero p := ⟨by omega⟩
  rw [isPPrimePartition_iff, abacusResidueSeqOfRowMult_def, List.mem_iff_getElem]
  simp_rw [mem_parts_ofRowMult_iff hp m]
  have hlen :
      (((gapSeqOfRowMult p m).scanl
        (fun (acc : ZMod p) (x : ℕ) ↦ acc + (x : ZMod p)) 0).tail).length =
        beadMultOfRowMult m (p - 1) := by
    rw [List.length_tail, List.length_scanl, length_gapSeqOfRowMult]
    omega
  constructor
  · rintro hnot ⟨r, hr, heq⟩
    apply hnot ((gapSeqOfRowMult p m).take (r + 1)).sum ⟨r, by omega, rfl⟩
    rw [← CharP.cast_eq_zero_iff (ZMod p) p, ← scanl_add_nat_tail_getElem _ p r hr, heq]
  · rintro hnot a ⟨r, hr, rfl⟩ hdvd
    apply hnot
    refine ⟨r, by omega, ?_⟩
    rw [scanl_add_nat_tail_getElem _ p r (by omega), CharP.cast_eq_zero_iff (ZMod p) p]
    exact hdvd

/-- **Definition 2.5 characterization**: For `2 ≤ p` and a rightmost $p$-core partition `μ`,
`μ` is a $p'$-partition if and only if `0 : ZMod p` does not occur in `abacusResidueSeq p μ`. -/
theorem isPPrimePartition_iff_zero_notMem_abacusResidueSeq {p n : ℕ} (hp : 2 ≤ p)
    {μ : Nat.Partition n} (hcore : μ.IsCore p) (hrm : IsRightmostAbacus p μ) :
    IsPPrimePartition p μ ↔ (0 : ZMod p) ∉ abacusResidueSeq p μ := by
  rw [abacusResidueSeq_def, ← isPPrimePartition_ofRowMult_iff hp (rowMult p μ)]
  have hrec := ofRowMult_rowMult (by omega : 1 ≤ p) hcore hrm
  generalize hpair : ofRowMult p (rowMult p μ) = q at hrec ⊢
  obtain ⟨m', μ'⟩ := q
  injection hrec with hm hμ
  subst hm
  have heq : μ' = μ := eq_of_heq hμ
  subst heq
  rfl

/-! ### Monotonicity of partition size in row multiplicities -/

/-- Exact change in `2 * |ofRowMult p m|` when incrementing a single row multiplicity `m k`
(`1 ≤ k < p`) by `1`. -/
theorem delta_rowMult_two_mul_card {p k : ℕ} (hp : 2 ≤ p) (hk1 : 1 ≤ k) (hkp : k < p)
    (m : ℕ → ℕ) :
    let m' := fun j ↦ if j = k then m j + 1 else m j
    2 * ((ofRowMult p m').1 : ℤ) - 2 * ((ofRowMult p m).1 : ℤ) =
      2 * ((k : ℤ) * ∑ j ∈ Finset.Ico k p, (beadMultOfRowMult m j : ℤ) -
        ((p : ℤ) - (k : ℤ)) * ∑ j ∈ Finset.Ico 1 k, (beadMultOfRowMult m j : ℤ)) +
        2 * (k : ℤ) * ((p : ℤ) - (k : ℤ)) := by
  intro m'
  have hp1 : 1 ≤ p := by omega
  set b := beadMultOfRowMult m
  set b' := beadMultOfRowMult m'
  have hb'_eq : ∀ j ∈ Finset.Ico 1 p,
      (b' j : ℤ) = (b j : ℤ) + if k ≤ j then 1 else 0 := by
    intro j hj
    obtain ⟨hj1, _⟩ := Finset.mem_Ico.mp hj
    simp only [b', b, beadMultOfRowMult_def, m']
    split_ifs with hkj
    · have hk_mem : k ∈ Finset.Icc 1 j := Finset.mem_Icc.mpr ⟨hk1, hkj⟩
      rw [← Finset.add_sum_erase _ _ hk_mem, ← Finset.add_sum_erase _ _ hk_mem]
      have her : ∑ x ∈ (Finset.Icc 1 j).erase k, (if x = k then m x + 1 else m x) =
          ∑ x ∈ (Finset.Icc 1 j).erase k, m x := by
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        simp [(Finset.mem_erase.mp hx).1]
      rw [her]
      simp only [↓reduceIte]
      omega
    · have hsum_eq : ∑ x ∈ Finset.Icc 1 j, (if x = k then m x + 1 else m x) =
          ∑ x ∈ Finset.Icc 1 j, m x := by
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hne : x ≠ k := by
          have := (Finset.mem_Icc.mp hx).2
          omega
        simp [hne]
      rw [hsum_eq]
      ring
  rw [ofRowMult_def, ofRowMult_def, two_mul_card_ofBeadMult_int hp1 b',
    two_mul_card_ofBeadMult_int hp1 b]
  have hsum_b' : ∑ j ∈ Finset.Ico 1 p, (b' j : ℤ) =
      (∑ j ∈ Finset.Ico 1 p, (b j : ℤ)) + ((p : ℤ) - (k : ℤ)) := by
    rw [Finset.sum_congr rfl hb'_eq, Finset.sum_add_distrib]
    congr 1
    have hset : {j ∈ Finset.Ico 1 p | k ≤ j} = Finset.Ico k p := by
      ext j; simp only [Finset.mem_filter, Finset.mem_Ico]; omega
    have hite : ∑ j ∈ Finset.Ico 1 p, (if k ≤ j then (1 : ℤ) else 0) =
        ∑ _ ∈ Finset.Ico k p, (1 : ℤ) := by
      rw [← Finset.sum_filter, hset]
    rw [hite, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one, Nat.cast_sub (by omega)]
  have hsum_sq : ∑ j ∈ Finset.Ico 1 p, (b' j : ℤ) ^ 2 =
      (∑ j ∈ Finset.Ico 1 p, (b j : ℤ) ^ 2) +
        2 * (∑ j ∈ Finset.Ico k p, (b j : ℤ)) + ((p : ℤ) - (k : ℤ)) := by
    have hterm : ∀ j ∈ Finset.Ico 1 p,
        (b' j : ℤ) ^ 2 = (b j : ℤ) ^ 2 + (if k ≤ j then 2 * (b j : ℤ) + 1 else 0) := by
      intro j hj
      rw [hb'_eq j hj]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    have hset : {j ∈ Finset.Ico 1 p | k ≤ j} = Finset.Ico k p := by
      ext j; simp only [Finset.mem_filter, Finset.mem_Ico]; omega
    have hite : ∑ j ∈ Finset.Ico 1 p, (if k ≤ j then 2 * (b j : ℤ) + 1 else 0) =
        ∑ j ∈ Finset.Ico k p, (2 * (b j : ℤ) + 1) := by
      rw [← Finset.sum_filter, hset]
    rw [hite, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Ico,
      nsmul_eq_mul, mul_one, Nat.cast_sub (by omega)]
    ring
  have hsum_lin : 2 * ∑ j ∈ Finset.Ico 1 p, (j : ℤ) * (b' j : ℤ) =
      2 * (∑ j ∈ Finset.Ico 1 p, (j : ℤ) * (b j : ℤ)) +
        ((p : ℤ) - (k : ℤ)) * ((p : ℤ) + (k : ℤ) - 1) := by
    have hterm : ∀ j ∈ Finset.Ico 1 p,
        (j : ℤ) * (b' j : ℤ) = (j : ℤ) * (b j : ℤ) + (if k ≤ j then (j : ℤ) else 0) := by
      intro j hj
      rw [hb'_eq j hj]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    have hset : {j ∈ Finset.Ico 1 p | k ≤ j} = Finset.Ico k p := by
      ext j; simp only [Finset.mem_filter, Finset.mem_Ico]; omega
    have hite : ∑ j ∈ Finset.Ico 1 p, (if k ≤ j then (j : ℤ) else 0) =
        ∑ j ∈ Finset.Ico k p, (j : ℤ) := by
      rw [← Finset.sum_filter, hset]
    rw [hite]
    have h2sum_j : 2 * ∑ j ∈ Finset.Ico k p, (j : ℤ) =
        ((p : ℤ) - (k : ℤ)) * ((p : ℤ) + (k : ℤ) - 1) := by
      have hnat : 2 * ∑ j ∈ Finset.Ico k p, j = (p - k) * (p + k - 1) := by
        have h1 := Finset.sum_Ico_add' (fun x ↦ x) 0 (p - k) k
        simp only [zero_add] at h1
        have hpk : p - k + k = p := by omega
        rw [hpk, Nat.Ico_zero_eq_range] at h1
        rw [← h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]
        have htri := Finset.sum_range_id_mul_two (p - k)
        zify at htri ⊢
        rw [Nat.cast_sub (by omega : 1 ≤ p - k)] at htri
        rw [Nat.cast_sub hkp.le] at htri ⊢
        rw [Nat.cast_sub (by omega : 1 ≤ p + k)]
        push_cast at htri ⊢
        linarith
      have hcast : ((2 * ∑ j ∈ Finset.Ico k p, j : ℕ) : ℤ) = (((p - k) * (p + k - 1) : ℕ) : ℤ) := by
        exact_mod_cast hnat
      push_cast at hcast
      rw [Nat.cast_sub hkp.le, Nat.cast_sub (by omega : 1 ≤ p + k)] at hcast
      push_cast at hcast
      exact hcast
    linarith
  have hsplit_L : ∑ j ∈ Finset.Ico 1 p, (b j : ℤ) =
      (∑ j ∈ Finset.Ico 1 k, (b j : ℤ)) + ∑ j ∈ Finset.Ico k p, (b j : ℤ) := by
    have h1 := Finset.sum_Ico_consecutive (fun j ↦ (b j : ℤ)) hk1 hkp.le
    exact h1.symm
  rw [hsum_b', hsum_sq, hsum_lin, hsplit_L]
  ring

/-- Incrementing a single row multiplicity `m k` (`1 ≤ k < p`) strictly increases partition size. -/
theorem card_ofRowMult_lt_succ_single {p k : ℕ} (hp : 2 ≤ p) (hk1 : 1 ≤ k) (hkp : k < p)
    (m : ℕ → ℕ) :
    (ofRowMult p m).1 < (ofRowMult p (fun j ↦ if j = k then m j + 1 else m j)).1 := by
  have hdelta := delta_rowMult_two_mul_card hp hk1 hkp m
  dsimp only at hdelta
  have hmono := monotone_beadMultOfRowMult m
  have hsum1 : ((k - 1 : ℕ) : ℤ) * (beadMultOfRowMult m k : ℤ) ≥
      ∑ j ∈ Finset.Ico 1 k, (beadMultOfRowMult m j : ℤ) := by
    calc ∑ j ∈ Finset.Ico 1 k, (beadMultOfRowMult m j : ℤ)
      _ ≤ ∑ _ ∈ Finset.Ico 1 k, (beadMultOfRowMult m k : ℤ) := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        exact_mod_cast hmono (Finset.mem_Ico.mp hj).2.le
      _ = ((k - 1 : ℕ) : ℤ) * (beadMultOfRowMult m k : ℤ) := by
        simp [Nat.card_Ico]
  have hsum2 : ((p - k : ℕ) : ℤ) * (beadMultOfRowMult m k : ℤ) ≤
      ∑ j ∈ Finset.Ico k p, (beadMultOfRowMult m j : ℤ) := by
    calc ((p - k : ℕ) : ℤ) * (beadMultOfRowMult m k : ℤ)
      _ = ∑ _ ∈ Finset.Ico k p, (beadMultOfRowMult m k : ℤ) := by simp [Nat.card_Ico]
      _ ≤ ∑ j ∈ Finset.Ico k p, (beadMultOfRowMult m j : ℤ) := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        exact_mod_cast hmono (Finset.mem_Ico.mp hj).1
  have hpk1 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by
    rw [Nat.cast_sub hk1]; simp
  have hpk2 : ((p - k : ℕ) : ℤ) = (p : ℤ) - (k : ℤ) := by
    rw [Nat.cast_sub hkp.le]
  rw [hpk1] at hsum1
  rw [hpk2] at hsum2
  have hp_gt_k : (k : ℤ) < (p : ℤ) := by exact_mod_cast hkp
  have hb_nonneg : (0 : ℤ) ≤ (beadMultOfRowMult m k : ℤ) := Nat.cast_nonneg _
  have hpos_diff : (0 : ℤ) <
      2 * ((ofRowMult p (fun j ↦ if j = k then m j + 1 else m j)).1 : ℤ) -
        2 * ((ofRowMult p m).1 : ℤ) := by
    nlinarith
  omega

/-- Monotonicity of `(ofRowMult p m).1` under entrywise `m i ≤ M i` on `1 ≤ i < p`. -/
theorem card_ofRowMult_le_of_le {p : ℕ} (hp : 2 ≤ p) (m M : ℕ → ℕ)
    (hle : ∀ i ∈ Finset.Ico 1 p, m i ≤ M i) :
    (ofRowMult p m).1 ≤ (ofRowMult p M).1 := by
  generalize hd : ∑ i ∈ Finset.Ico 1 p, (M i - m i) = d
  induction d generalizing m with
  | zero =>
    have hβ : abacusBetaSet p (beadMultOfRowMult m) = abacusBetaSet p (beadMultOfRowMult M) := by
      rw [abacusBetaSet_def, abacusBetaSet_def]
      refine Finset.biUnion_congr rfl fun i hi ↦ ?_
      have hbi : beadMultOfRowMult m i = beadMultOfRowMult M i := by
        simp only [beadMultOfRowMult_def]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj_ico : j ∈ Finset.Ico 1 p := by
          simp only [Finset.mem_Icc, Finset.mem_Ico] at hj hi ⊢; omega
        have hdiff : M j - m j = 0 :=
          Finset.sum_eq_zero_iff.mp hd j hj_ico
        have := hle j hj_ico
        omega
      rw [hbi]
    have heq : ofRowMult p m = ofRowMult p M := by
      rw [ofRowMult_def, ofRowMult_def, ofBeadMult_def, ofBeadMult_def, hβ]
    rw [heq]
  | succ d' ih =>
    have hex : ∃ k ∈ Finset.Ico 1 p, m k < M k := by
      by_contra hall
      push Not at hall
      have hzero : ∑ i ∈ Finset.Ico 1 p, (M i - m i) = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have := hall i hi
        omega
      omega
    obtain ⟨k, hk, hmk⟩ := hex
    obtain ⟨hk1, hkp⟩ := Finset.mem_Ico.mp hk
    let m' : ℕ → ℕ := fun j ↦ if j = k then m j + 1 else m j
    have hle' : ∀ i ∈ Finset.Ico 1 p, m' i ≤ M i := by
      intro i hi
      simp only [m']
      split_ifs with hik
      · subst hik; omega
      · exact hle i hi
    have hd' : ∑ i ∈ Finset.Ico 1 p, (M i - m' i) = d' := by
      have hsum_eq : ∑ i ∈ Finset.Ico 1 p, (M i - m i) =
          (∑ i ∈ Finset.Ico 1 p, (M i - m' i)) + 1 := by
        rw [← Finset.add_sum_erase _ _ hk, ← Finset.add_sum_erase _ _ hk]
        have herase : ∑ i ∈ (Finset.Ico 1 p).erase k, (M i - m i) =
            ∑ i ∈ (Finset.Ico 1 p).erase k, (M i - m' i) := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hne : i ≠ k := (Finset.mem_erase.mp hi).1
          simp [m', hne]
        rw [herase]
        simp only [m', ↓reduceIte]
        omega
      omega
    exact (card_ofRowMult_lt_succ_single hp hk1 hkp m).le.trans (ih m' hle' hd')

/-- Strict monotonicity of `(ofRowMult p m).1` under `m ≤ M` with strict inequality at some
`k ∈ Finset.Ico 1 p`. -/
theorem card_ofRowMult_lt_of_le_of_lt {p : ℕ} (hp : 2 ≤ p) (m M : ℕ → ℕ)
    (hle : ∀ i ∈ Finset.Ico 1 p, m i ≤ M i) {k : ℕ} (hk : k ∈ Finset.Ico 1 p)
    (hlt : m k < M k) :
    (ofRowMult p m).1 < (ofRowMult p M).1 := by
  obtain ⟨hk1, hkp⟩ := Finset.mem_Ico.mp hk
  let m' : ℕ → ℕ := fun j ↦ if j = k then m j + 1 else m j
  have hle' : ∀ i ∈ Finset.Ico 1 p, m' i ≤ M i := by
    intro i hi
    simp only [m']
    split_ifs with hik
    · subst hik; omega
    · exact hle i hi
  exact (card_ofRowMult_lt_succ_single hp hk1 hkp m).trans_le (card_ofRowMult_le_of_le hp m' M hle')

/-! ### Figure 2.1 concrete verification at $p = 5$ -/

/-- **Figure 2.1 verification**: At $p = 5$, the $5$-core partition with row multiplicities
$(4, 2, 2, 3)$ has bead multiplicities $(4, 6, 8, 11)$, abacus residue sequence
$[1, 2, 3, 4, 1, 3, 1, 4, 3, 2, 1]$ (with no $0$), and size $198$. -/
theorem fig_abacus_parameters_five :
    let m : ℕ → ℕ := fun i ↦ if i = 1 then 4 else if i = 2 then 2 else if i = 3 then 2
      else if i = 4 then 3 else 0
    let μ := (ofRowMult 5 m).2
    IsPCorePPrime 5 μ ∧
      (ofRowMult 5 m).1 = 198 ∧
      (List.range' 1 4).map (beadMult 5 μ) = [4, 6, 8, 11] ∧
      abacusResidueSeq 5 μ = [1, 2, 3, 4, 1, 3, 1, 4, 3, 2, 1] := by
  intro m μ
  have habacus : abacusResidueSeq 5 μ = [1, 2, 3, 4, 1, 3, 1, 4, 3, 2, 1] := by
    rw [abacusResidueSeq_def]
    have hm_eq : ∀ i ∈ Finset.Ico 1 5, rowMult 5 μ i = m i := fun i hi ↦
      rowMult_ofRowMult (by omega) hi m
    have hgap : gapSeqOfRowMult 5 (rowMult 5 μ) = gapSeqOfRowMult 5 m := by
      simp only [gapSeqOfRowMult_def]
      refine List.flatMap_congr fun i hi ↦ ?_
      obtain ⟨k, hk, rfl⟩ := List.mem_range'.mp hi
      exact congrArg (fun u ↦ List.replicate u (1 + 1 * k))
        (hm_eq (1 + 1 * k) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩))
    have hgap_val : gapSeqOfRowMult 5 m = [1, 1, 1, 1, 2, 2, 3, 3, 4, 4, 4] := by
      simp only [gapSeqOfRowMult_def, List.range'_succ, List.range'_zero, List.flatMap_cons,
        List.flatMap_nil]
      decide
    rw [abacusResidueSeqOfRowMult_def, hgap, hgap_val]
    simp only [List.scanl_cons, List.scanl_nil, List.tail_cons]
    decide
  have hpprime : IsPPrimePartition 5 μ := by
    rw [isPPrimePartition_iff_zero_notMem_abacusResidueSeq (by omega)
      (isCore_ofRowMult (by omega) m) (isRightmost_ofRowMult 5 m), habacus]
    decide
  have hbeads : (List.range' 1 4).map (beadMult 5 μ) = [4, 6, 8, 11] := by
    have hball : ∀ i ∈ Finset.Ico 1 5, beadMult 5 μ i = beadMultOfRowMult m i := fun i hi ↦
      beadMult_ofBeadMult hi (beadMultOfRowMult m)
    have h1 : beadMult 5 μ 1 = 4 := by rw [hball 1 (by decide)]; decide
    have h2 : beadMult 5 μ 2 = 6 := by rw [hball 2 (by decide)]; decide
    have h3 : beadMult 5 μ 3 = 8 := by rw [hball 3 (by decide)]; decide
    have h4 : beadMult 5 μ 4 = 11 := by rw [hball 4 (by decide)]; decide
    simp [List.range', h1, h2, h3, h4]
  have hcard : (ofRowMult 5 m).1 = 198 := by
    have h2 := two_mul_card_ofBeadMult_int (by omega : 1 ≤ 5) (beadMultOfRowMult m)
    have hs1 : ∑ i ∈ Finset.Ico (1 : ℕ) 5, ((beadMultOfRowMult m i : ℕ) : ℤ) = 29 := by decide
    have hs2 : ∑ i ∈ Finset.Ico (1 : ℕ) 5, ((beadMultOfRowMult m i : ℕ) : ℤ) ^ 2 = 237 := by
      decide
    have hs3 : ∑ i ∈ Finset.Ico (1 : ℕ) 5, (i : ℤ) * ((beadMultOfRowMult m i : ℕ) : ℤ) = 84 := by
      decide
    rw [hs1, hs2, hs3] at h2
    norm_num at h2
    change (ofBeadMult 5 (beadMultOfRowMult m)).1 = 198
    omega
  exact ⟨⟨isCore_ofRowMult (by omega) m, hpprime⟩, hcard, hbeads, habacus⟩

end Papers.arxiv_2207_01824
