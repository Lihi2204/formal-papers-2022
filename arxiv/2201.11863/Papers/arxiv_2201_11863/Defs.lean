module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Baker, Bhumika Mittal, Haran Mouli,
   Eric Tang, "On the existence of balanced generalized de Bruijn sequences", arXiv:2201.11863,
   https://arxiv.org/abs/2201.11863, DOI: https://doi.org/10.1016/j.disc.2023.113487. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Words.CyclicDeBruijn

/-!
# Definitions for Balanced and Almost-Balanced Generalized de Bruijn Sequences

This module defines the combinatorial and graph-theoretic notions for binary cyclic sequences
(`Cycle (Fin 2)`) and edge-colored de Bruijn digraphs (`deBruijnDigraph (Fin 2) (l - 1)`),
reusing `Cycle.cyclicSubwords`, `Cycle.pairs`, `Digraph.IsCircuit`, `Digraph.IsSimpleCycle`,
`Digraph.deBruijnPairToVertex`, and `Digraph.arcCount` from
`PaperLib.Combinatorics.Words.CyclicDeBruijn`:

1. **Binary counts and bitwise complement**: `Cycle.zeroCount`, `Cycle.oneCount`, `Cycle.bitFlip`,
   and the bit-flip equivalence `deBruijnBitFlipEquiv` on `DeBruijnVertex (Fin 2) l` relating
   `Cycle.bitFlip s` and `s`.
2. **Sequence predicates**: `Cycle.IsBalancedSeq`, `Cycle.IsAlmostBalancedSeq`,
   `Cycle.IsGenDeBruijnSeq`, and `Cycle.IsClassicalDeBruijnSeq`, together with parity, monotonicity,
   complement-invariance, and counting-sum characterizations.
3. **Edge-colored de Bruijn subgraphs**: `deBruijnVertexLastBit`, `Digraph.redArcCount`,
   `Digraph.blueArcCount`, `Digraph.IsColorBalancedSubgraph`, and
   `Digraph.IsAlmostColorBalancedSubgraph`.
4. **Colored circuits and simple cycles**: `Cycle.redCount`, `Cycle.blueCount`,
   `Cycle.IsBalancedCircuit`, `Cycle.IsAlmostBalancedCircuit`, `Cycle.IsBalancedCycle`, and
   `Cycle.IsAlmostBalancedCycle`.
5. **Nontrivial binary witnesses**: concrete `Fin 2` witnesses for balanced `(2, 2, 1)` and
   wraparound `(2, 4, 1)` sequences, an almost-balanced non-balanced `(3, 2, 1)` sequence, and
   balanced versus almost-balanced subgraphs, circuits, and simple cycles.

## Main declarations

* `Cycle.zeroCount`, `Cycle.oneCount`, `Cycle.zeroCount_add_oneCount`, `Cycle.bitFlip`,
  `deBruijnBitFlipEquiv`, `Cycle.bitFlip_map_deBruijnVertex`, `Cycle.cyclicSubwords_bitFlip`.
* `Cycle.IsBalancedSeq`, `Cycle.IsAlmostBalancedSeq`, `Cycle.IsGenDeBruijnSeq`,
  `Cycle.IsClassicalDeBruijnSeq`, `Cycle.isClassicalDeBruijnSeq_iff_count_le_one`.
* `deBruijnVertexLastBit`, `deBruijnVertexLastBit_deBruijnPairToVertex`, `Digraph.redArcCount`,
  `Digraph.blueArcCount`, `Digraph.redArcCount_add_blueArcCount`,
  `Digraph.IsColorBalancedSubgraph`, `Digraph.IsAlmostColorBalancedSubgraph`.
* `Cycle.redCount`, `Cycle.blueCount`, `Cycle.redCount_add_blueCount`,
  `Cycle.IsBalancedCircuit`, `Cycle.IsAlmostBalancedCircuit`, `Cycle.IsBalancedCycle`,
  `Cycle.IsAlmostBalancedCycle`.

## Source correspondence

Corresponds to the definitions and foundational properties in
`template.tex` (`arXiv:2201.11863v1`, Sections 1–2, lines 98–241),
supporting , , , , ,
and :

* Classical de Bruijn sequences of order `m`: `Cycle.IsClassicalDeBruijnSeq`,
  `Cycle.isClassicalDeBruijnSeq_iff_count_le_one`, `Cycle.IsClassicalDeBruijnSeq.isGenDeBruijnSeq`.
* Generalized and balanced de Bruijn sequences `(n, l, k)`: `Cycle.zeroCount`, `Cycle.oneCount`,
  `Cycle.IsBalancedSeq`, `Cycle.IsGenDeBruijnSeq`.
* Red/blue arc coloring and balanced subgraphs of `deBruijnDigraph (Fin 2) (l - 1)`:
  `deBruijnVertexLastBit`, `Digraph.redArcCount`, `Digraph.blueArcCount`,
  `Digraph.IsColorBalancedSubgraph`.
* Balanced circuits and simple cycles: `Cycle.redCount`, `Cycle.blueCount`,
  `Cycle.IsBalancedCircuit`, `Cycle.IsBalancedCycle`.
* Almost-balanced sequences, subgraphs, circuits, cycles, and complementation: `Cycle.bitFlip`,
  `Cycle.IsAlmostBalancedSeq`, `Digraph.IsAlmostColorBalancedSubgraph`,
  `Cycle.IsAlmostBalancedCircuit`, `Cycle.IsAlmostBalancedCycle`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2201_11863

open Digraph

/-! ### Bit-flip equivalence on binary de Bruijn vertices -/

section BitFlipVertex

private theorem finTwo_one_sub_one_sub (b : Fin 2) : 1 - (1 - b) = b := by
  fin_cases b <;> rfl

private theorem finTwo_one_sub_eq_zero_iff (b : Fin 2) : 1 - b = 0 ↔ b = 1 := by
  fin_cases b <;> decide

private theorem finTwo_one_sub_eq_one_iff (b : Fin 2) : 1 - b = 1 ↔ b = 0 := by
  fin_cases b <;> decide

/-- Bitwise complement equivalence `b ↦ 1 - b` on `DeBruijnVertex (Fin 2) l`. -/
def deBruijnBitFlipEquiv (l : ℕ) :
    DeBruijnVertex (Fin 2) l ≃ DeBruijnVertex (Fin 2) l where
  toFun w := DeBruijnVertex.mk (w.val.map fun b ↦ 1 - b) (by simp)
  invFun w := DeBruijnVertex.mk (w.val.map fun b ↦ 1 - b) (by simp)
  left_inv w := DeBruijnVertex.ext (by simp [List.map_map])
  right_inv w := DeBruijnVertex.ext (by simp [List.map_map])

/-- Definitional action of `deBruijnBitFlipEquiv`. -/
theorem deBruijnBitFlipEquiv_apply (l : ℕ) (w : DeBruijnVertex (Fin 2) l) :
    deBruijnBitFlipEquiv l w = DeBruijnVertex.mk (w.val.map fun b ↦ 1 - b) (by simp) := rfl

/-- Underlying word of `deBruijnBitFlipEquiv l w`. -/
@[simp, grind =]
theorem deBruijnBitFlipEquiv_apply_val (l : ℕ) (w : DeBruijnVertex (Fin 2) l) :
    (deBruijnBitFlipEquiv l w).val = w.val.map fun b ↦ 1 - b := rfl

/-- `deBruijnBitFlipEquiv l` is self-inverse. -/
@[simp, grind =]
theorem deBruijnBitFlipEquiv_symm (l : ℕ) :
    (deBruijnBitFlipEquiv l).symm = deBruijnBitFlipEquiv l := rfl

/-- Applying `deBruijnBitFlipEquiv l` twice returns the original vertex. -/
@[simp]
theorem deBruijnBitFlipEquiv_self (l : ℕ) (w : DeBruijnVertex (Fin 2) l) :
    deBruijnBitFlipEquiv l (deBruijnBitFlipEquiv l w) = w :=
  (deBruijnBitFlipEquiv l).left_inv w

end BitFlipVertex

/-! ### Binary counts, bitwise complement, and cyclic sequence predicates -/

namespace Cycle

section BinaryCountsAndBitFlip

/-- Number of `0` bits in a binary cyclic sequence `s : Cycle (Fin 2)`. -/
def zeroCount (s : _root_.Cycle (Fin 2)) : ℕ := s.toMultiset.count 0

/-- Definitional unfolding of `Cycle.zeroCount`. -/
theorem zeroCount_def (s : _root_.Cycle (Fin 2)) : zeroCount s = s.toMultiset.count 0 := rfl

/-- The empty cyclic sequence contains `0` zeros. -/
@[simp]
theorem zeroCount_nil : zeroCount (@_root_.Cycle.nil (Fin 2)) = 0 := rfl

/-- Evaluation of `Cycle.zeroCount` on a coerced binary list. -/
@[simp]
theorem zeroCount_coe (l : List (Fin 2)) : zeroCount (l : _root_.Cycle (Fin 2)) = l.count 0 := by
  rw [zeroCount_def, _root_.Cycle.coe_toMultiset, Multiset.coe_count]

/-- Number of `1` bits in a binary cyclic sequence `s : Cycle (Fin 2)`. -/
def oneCount (s : _root_.Cycle (Fin 2)) : ℕ := s.toMultiset.count 1

/-- Definitional unfolding of `Cycle.oneCount`. -/
theorem oneCount_def (s : _root_.Cycle (Fin 2)) : oneCount s = s.toMultiset.count 1 := rfl

/-- The empty cyclic sequence contains `0` ones. -/
@[simp]
theorem oneCount_nil : oneCount (@_root_.Cycle.nil (Fin 2)) = 0 := rfl

/-- Evaluation of `Cycle.oneCount` on a coerced binary list. -/
@[simp]
theorem oneCount_coe (l : List (Fin 2)) : oneCount (l : _root_.Cycle (Fin 2)) = l.count 1 := by
  rw [oneCount_def, _root_.Cycle.coe_toMultiset, Multiset.coe_count]

/-- The counts of `0` and `1` in `s : Cycle (Fin 2)` sum to `s.length`. -/
theorem zeroCount_add_oneCount (s : _root_.Cycle (Fin 2)) :
    zeroCount s + oneCount s = s.length := by
  rw [zeroCount_def, oneCount_def, ← Fin.sum_univ_two fun b ↦ s.toMultiset.count b,
    Multiset.sum_count_eq_card (fun a _ ↦ Finset.mem_univ a), _root_.Cycle.card_toMultiset]

/-- Bitwise complement of a binary cyclic sequence `s : Cycle (Fin 2)`, sending `b ↦ 1 - b`. -/
def bitFlip (s : _root_.Cycle (Fin 2)) : _root_.Cycle (Fin 2) := s.map (fun b ↦ 1 - b)

/-- Definitional unfolding of `Cycle.bitFlip`. -/
theorem bitFlip_def (s : _root_.Cycle (Fin 2)) : bitFlip s = s.map (fun b ↦ 1 - b) := rfl

/-- Bitwise complement of the empty cyclic sequence is empty. -/
@[simp]
theorem bitFlip_nil : bitFlip (@_root_.Cycle.nil (Fin 2)) = _root_.Cycle.nil := rfl

/-- Bitwise complement of a coerced binary list. -/
@[simp]
theorem bitFlip_coe (l : List (Fin 2)) :
    bitFlip (l : _root_.Cycle (Fin 2)) = ↑(l.map fun b ↦ 1 - b) := rfl

/-- Bitwise complement preserves cycle length. -/
@[simp]
theorem length_bitFlip (s : _root_.Cycle (Fin 2)) : (bitFlip s).length = s.length := by
  induction s using Quotient.inductionOn' with
  | _ l => simp [_root_.Cycle.mk''_eq_coe]

/-- Bitwise complement is an involution on `Cycle (Fin 2)`. -/
@[simp]
theorem bitFlip_bitFlip (s : _root_.Cycle (Fin 2)) : bitFlip (bitFlip s) = s := by
  induction s using Quotient.inductionOn' with
  | _ l => simp [_root_.Cycle.mk''_eq_coe, List.map_map]

/-- Bitwise complement swaps `zeroCount` into `oneCount`. -/
@[simp]
theorem zeroCount_bitFlip (s : _root_.Cycle (Fin 2)) : zeroCount (bitFlip s) = oneCount s := by
  induction s using Quotient.inductionOn' with
  | _ l =>
    rw [_root_.Cycle.mk''_eq_coe, bitFlip_coe, zeroCount_coe, oneCount_coe]
    induction l with
    | nil => rfl
    | cons b bs ih =>
      simp only [List.map_cons, List.count_cons, beq_iff_eq, finTwo_one_sub_eq_zero_iff, ih]

/-- Bitwise complement swaps `oneCount` into `zeroCount`. -/
@[simp]
theorem oneCount_bitFlip (s : _root_.Cycle (Fin 2)) : oneCount (bitFlip s) = zeroCount s := by
  induction s using Quotient.inductionOn' with
  | _ l =>
    rw [_root_.Cycle.mk''_eq_coe, bitFlip_coe, oneCount_coe, zeroCount_coe]
    induction l with
    | nil => rfl
    | cons b bs ih =>
      simp only [List.map_cons, List.count_cons, beq_iff_eq, finTwo_one_sub_eq_one_iff, ih]

private theorem cyclicVertexList_map_bitFlip (l : ℕ) (w : List (Fin 2)) :
    (w.map fun b ↦ 1 - b).cyclicVertexList l =
      (w.cyclicVertexList l).map (deBruijnBitFlipEquiv l) := by
  rcases w with - | ⟨a, rest⟩
  · simp [List.cyclicVertexList_nil]
  · let u := a :: rest
    have hu : 0 < u.length := by simp [u]
    have hmu : 0 < (u.map fun b : Fin 2 ↦ 1 - b).length := by simpa using hu
    apply List.ext_getElem (by simp)
    intro i h₁ _
    have hi : i < u.length := by
      rw [List.length_cyclicVertexList, List.length_map] at h₁
      exact h₁
    rw [List.getElem_cyclicVertexList hmu l i h₁, List.getElem_map,
      List.getElem_cyclicVertexList hu l i (by rw [List.length_cyclicVertexList]; exact hi)]
    apply DeBruijnVertex.ext
    rw [DeBruijnVertex.val_mk, deBruijnBitFlipEquiv_apply_val, DeBruijnVertex.val_mk]
    apply List.ext_getElem
      (by simp [List.length_cyclicFactor _ hmu, List.length_cyclicFactor _ hu])
    intro j hj₁ _
    have hj : j < l := by simpa [List.length_cyclicFactor _ hmu] using hj₁
    rw [List.getElem_cyclicFactor _ hmu i l j hj, List.getElem_map, List.getElem_map,
      List.getElem_cyclicFactor _ hu i l j hj]
    simp [u]

/-- Bitwise complement commutes with `Cycle.cyclicWordToVertices` via `deBruijnBitFlipEquiv`. -/
theorem bitFlip_map_deBruijnVertex (l : ℕ) (s : _root_.Cycle (Fin 2)) :
    (bitFlip s).cyclicWordToVertices l =
      (s.cyclicWordToVertices l).map (deBruijnBitFlipEquiv l) := by
  induction s using Quotient.inductionOn' with
  | _ w =>
    rw [_root_.Cycle.mk''_eq_coe, bitFlip_coe, _root_.Cycle.cyclicWordToVertices_coe,
      _root_.Cycle.cyclicWordToVertices_coe, _root_.Cycle.map_coe, cyclicVertexList_map_bitFlip]

/-- Length-`l` cyclic subwords of `bitFlip s` are the image of `s.cyclicSubwords l` under
`deBruijnBitFlipEquiv l`. -/
theorem cyclicSubwords_bitFlip (l : ℕ) (s : _root_.Cycle (Fin 2)) :
    (bitFlip s).cyclicSubwords l = (s.cyclicSubwords l).map (deBruijnBitFlipEquiv l) := by
  induction s using Quotient.inductionOn' with
  | _ w =>
    rw [_root_.Cycle.mk''_eq_coe, bitFlip_coe, _root_.Cycle.cyclicSubwords_coe,
      _root_.Cycle.cyclicSubwords_coe, Multiset.map_coe, cyclicVertexList_map_bitFlip]

/-- Counting a flipped vertex `deBruijnBitFlipEquiv l w` in `(bitFlip s).cyclicSubwords l` equals
counting `w` in `s.cyclicSubwords l`. -/
@[simp]
theorem count_cyclicSubwords_bitFlip (l : ℕ) (s : _root_.Cycle (Fin 2))
    (w : DeBruijnVertex (Fin 2) l) :
    ((bitFlip s).cyclicSubwords l).count (deBruijnBitFlipEquiv l w) =
      (s.cyclicSubwords l).count w := by
  rw [cyclicSubwords_bitFlip, Multiset.count_map]
  simp only [← Equiv.eq_symm_apply, deBruijnBitFlipEquiv_symm, deBruijnBitFlipEquiv_self]
  rw [eq_comm]
  simp [← Multiset.count_eq_card_filter_eq]

end BinaryCountsAndBitFlip

section SequencePredicates

/-- A binary cyclic sequence `s : Cycle (Fin 2)` is balanced if it has equally many `0`s and
`1`s. -/
def IsBalancedSeq (s : _root_.Cycle (Fin 2)) : Prop := zeroCount s = oneCount s

/-- Definitional unfolding of `Cycle.IsBalancedSeq`. -/
theorem isBalancedSeq_def (s : _root_.Cycle (Fin 2)) :
    IsBalancedSeq s = (zeroCount s = oneCount s) := rfl

/-- Characterization of `Cycle.IsBalancedSeq`. -/
@[grind =]
theorem isBalancedSeq_iff {s : _root_.Cycle (Fin 2)} :
    IsBalancedSeq s ↔ zeroCount s = oneCount s := Iff.rfl

/-- A binary cyclic sequence is balanced iff twice its zero-count equals its length. -/
theorem isBalancedSeq_iff_zeroCount_mul_two {s : _root_.Cycle (Fin 2)} :
    IsBalancedSeq s ↔ zeroCount s * 2 = s.length := by
  have hsum := zeroCount_add_oneCount s
  rw [isBalancedSeq_iff]
  omega

/-- Every balanced binary cyclic sequence has even length. -/
theorem IsBalancedSeq.even_length {s : _root_.Cycle (Fin 2)} (hs : IsBalancedSeq s) :
    Even s.length := by
  refine ⟨zeroCount s, ?_⟩
  have hmul := isBalancedSeq_iff_zeroCount_mul_two.mp hs
  omega

/-- A binary cyclic sequence `s : Cycle (Fin 2)` is almost-balanced if its counts of `0`s and `1`s
differ by at most `1`. -/
def IsAlmostBalancedSeq (s : _root_.Cycle (Fin 2)) : Prop :=
  Int.natAbs ((zeroCount s : ℤ) - (oneCount s : ℤ)) ≤ 1

/-- Definitional unfolding of `Cycle.IsAlmostBalancedSeq`. -/
theorem isAlmostBalancedSeq_def (s : _root_.Cycle (Fin 2)) :
    IsAlmostBalancedSeq s = (Int.natAbs ((zeroCount s : ℤ) - (oneCount s : ℤ)) ≤ 1) := rfl

/-- Characterization of `Cycle.IsAlmostBalancedSeq`. -/
@[grind =]
theorem isAlmostBalancedSeq_iff {s : _root_.Cycle (Fin 2)} :
    IsAlmostBalancedSeq s ↔ Int.natAbs ((zeroCount s : ℤ) - (oneCount s : ℤ)) ≤ 1 := Iff.rfl

/-- Natural-number inequality characterization of `Cycle.IsAlmostBalancedSeq`. -/
theorem isAlmostBalancedSeq_iff_le {s : _root_.Cycle (Fin 2)} :
    IsAlmostBalancedSeq s ↔ zeroCount s ≤ oneCount s + 1 ∧ oneCount s ≤ zeroCount s + 1 := by
  rw [isAlmostBalancedSeq_iff]
  omega

/-- Every balanced binary cyclic sequence is almost-balanced. -/
theorem IsBalancedSeq.isAlmostBalancedSeq {s : _root_.Cycle (Fin 2)} (hs : IsBalancedSeq s) :
    IsAlmostBalancedSeq s := by
  rw [isAlmostBalancedSeq_iff_le]
  rw [isBalancedSeq_iff] at hs
  omega

/-- An almost-balanced binary cyclic sequence of even length is balanced. -/
theorem isBalancedSeq_of_almost_of_even {s : _root_.Cycle (Fin 2)}
    (hs : IsAlmostBalancedSeq s) (heven : Even s.length) : IsBalancedSeq s := by
  rw [isAlmostBalancedSeq_iff_le] at hs
  rw [isBalancedSeq_iff]
  rcases heven with ⟨r, hr⟩
  have hsum := zeroCount_add_oneCount s
  omega

/-- Bitwise complement preserves and reflects `Cycle.IsBalancedSeq`. -/
@[simp]
theorem isBalancedSeq_bitFlip_iff {s : _root_.Cycle (Fin 2)} :
    IsBalancedSeq (bitFlip s) ↔ IsBalancedSeq s := by
  rw [isBalancedSeq_iff, isBalancedSeq_iff, zeroCount_bitFlip, oneCount_bitFlip, eq_comm]

/-- Bitwise complement preserves and reflects `Cycle.IsAlmostBalancedSeq`. -/
@[simp]
theorem isAlmostBalancedSeq_bitFlip_iff {s : _root_.Cycle (Fin 2)} :
    IsAlmostBalancedSeq (bitFlip s) ↔ IsAlmostBalancedSeq s := by
  rw [isAlmostBalancedSeq_iff_le, isAlmostBalancedSeq_iff_le, zeroCount_bitFlip,
    oneCount_bitFlip, and_comm]

/-- A binary cyclic sequence `s : Cycle (Fin 2)` is a generalized de Bruijn sequence with
parameters `(n, l, k)` if `s.length = n` and every length-`l` cyclic subword occurs at most `k`
times. -/
def IsGenDeBruijnSeq (n l k : ℕ) (s : _root_.Cycle (Fin 2)) : Prop :=
  s.length = n ∧ ∀ w : DeBruijnVertex (Fin 2) l, (s.cyclicSubwords l).count w ≤ k

/-- Definitional unfolding of `Cycle.IsGenDeBruijnSeq`. -/
theorem isGenDeBruijnSeq_def (n l k : ℕ) (s : _root_.Cycle (Fin 2)) :
    IsGenDeBruijnSeq n l k s =
      (s.length = n ∧ ∀ w : DeBruijnVertex (Fin 2) l, (s.cyclicSubwords l).count w ≤ k) := rfl

/-- Characterization of `Cycle.IsGenDeBruijnSeq`. -/
@[grind =]
theorem isGenDeBruijnSeq_iff {n l k : ℕ} {s : _root_.Cycle (Fin 2)} :
    IsGenDeBruijnSeq n l k s ↔
      s.length = n ∧ ∀ w : DeBruijnVertex (Fin 2) l, (s.cyclicSubwords l).count w ≤ k := Iff.rfl

/-- Being a generalized de Bruijn sequence is monotone in the multiplicity bound `k`. -/
theorem IsGenDeBruijnSeq.mono {n l k₁ k₂ : ℕ} {s : _root_.Cycle (Fin 2)}
    (hle : k₁ ≤ k₂) (hs : IsGenDeBruijnSeq n l k₁ s) : IsGenDeBruijnSeq n l k₂ s :=
  ⟨hs.1, fun w ↦ (hs.2 w).trans hle⟩

/-- Bitwise complement preserves and reflects `Cycle.IsGenDeBruijnSeq`. -/
@[simp]
theorem isGenDeBruijnSeq_bitFlip_iff {n l k : ℕ} {s : _root_.Cycle (Fin 2)} :
    IsGenDeBruijnSeq n l k (bitFlip s) ↔ IsGenDeBruijnSeq n l k s := by
  rw [isGenDeBruijnSeq_iff, isGenDeBruijnSeq_iff, length_bitFlip]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro h w
    simpa using h (deBruijnBitFlipEquiv l w)
  · intro h w
    have h' := h (deBruijnBitFlipEquiv l w)
    rw [← deBruijnBitFlipEquiv_self l w, count_cyclicSubwords_bitFlip]
    exact h'

/-- A binary cyclic sequence `s : Cycle (Fin 2)` is a classical de Bruijn sequence of order `m`
if `s.length = 2 ^ m` and every length-`m` cyclic subword occurs exactly once. -/
def IsClassicalDeBruijnSeq (m : ℕ) (s : _root_.Cycle (Fin 2)) : Prop :=
  s.length = 2 ^ m ∧ ∀ w : DeBruijnVertex (Fin 2) m, (s.cyclicSubwords m).count w = 1

/-- Definitional unfolding of `Cycle.IsClassicalDeBruijnSeq`. -/
theorem isClassicalDeBruijnSeq_def (m : ℕ) (s : _root_.Cycle (Fin 2)) :
    IsClassicalDeBruijnSeq m s =
      (s.length = 2 ^ m ∧ ∀ w : DeBruijnVertex (Fin 2) m, (s.cyclicSubwords m).count w = 1) := rfl

/-- Characterization of `Cycle.IsClassicalDeBruijnSeq`. -/
@[grind =]
theorem isClassicalDeBruijnSeq_iff {m : ℕ} {s : _root_.Cycle (Fin 2)} :
    IsClassicalDeBruijnSeq m s ↔
      s.length = 2 ^ m ∧ ∀ w : DeBruijnVertex (Fin 2) m, (s.cyclicSubwords m).count w = 1 :=
  Iff.rfl

/-- A length-`2 ^ m` binary cyclic sequence is a classical de Bruijn sequence of order `m` iff
every length-`m` cyclic subword occurs at most once. -/
theorem isClassicalDeBruijnSeq_iff_count_le_one {m : ℕ} {s : _root_.Cycle (Fin 2)} :
    IsClassicalDeBruijnSeq m s ↔
      s.length = 2 ^ m ∧ ∀ w : DeBruijnVertex (Fin 2) m, (s.cyclicSubwords m).count w ≤ 1 := by
  refine ⟨fun h ↦ ⟨h.1, fun w ↦ (h.2 w).le⟩, fun ⟨hlen, hle⟩ ↦ ⟨hlen, fun w ↦ ?_⟩⟩
  have hsum_count : ∑ u : DeBruijnVertex (Fin 2) m, (s.cyclicSubwords m).count u = 2 ^ m := by
    rw [Multiset.sum_count_eq_card (fun a _ ↦ Finset.mem_univ a), _root_.Cycle.card_cyclicSubwords,
      hlen]
  have hsum_one : ∑ _u : DeBruijnVertex (Fin 2) m, (1 : ℕ) = 2 ^ m := by
    rw [Finset.sum_const, Finset.card_univ, DeBruijnVertex.card, Fintype.card_fin, smul_eq_mul,
      mul_one]
  have hsum_eq : ∑ u ∈ (Finset.univ : Finset (DeBruijnVertex (Fin 2) m)),
      (s.cyclicSubwords m).count u =
      ∑ _u ∈ (Finset.univ : Finset (DeBruijnVertex (Fin 2) m)), 1 :=
    hsum_count.trans hsum_one.symm
  exact (Finset.sum_eq_sum_iff_of_le (fun u _ ↦ hle u)).mp hsum_eq w (Finset.mem_univ w)

/-- A binary cyclic sequence is a classical de Bruijn sequence of order `m` if and only if every
length-`m` cyclic subword occurs with multiplicity `1` (its length `2 ^ m` follows automatically).
-/
theorem isClassicalDeBruijnSeq_iff_forall_count_eq_one {m : ℕ} {s : _root_.Cycle (Fin 2)} :
    IsClassicalDeBruijnSeq m s ↔
      ∀ w : DeBruijnVertex (Fin 2) m, (s.cyclicSubwords m).count w = 1 := by
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  calc
    s.length = (s.cyclicSubwords m).card := (_root_.Cycle.card_cyclicSubwords m s).symm
    _ = ∑ u : DeBruijnVertex (Fin 2) m, (s.cyclicSubwords m).count u :=
      (Multiset.sum_count_eq_card (fun a _ ↦ Finset.mem_univ a)).symm
    _ = ∑ _u : DeBruijnVertex (Fin 2) m, 1 := Finset.sum_congr rfl fun u _ ↦ h u
    _ = 2 ^ m := by
      rw [Finset.sum_const, Finset.card_univ, DeBruijnVertex.card, Fintype.card_fin, smul_eq_mul,
        mul_one]

/-- Every classical de Bruijn sequence of order `m` is a generalized de Bruijn sequence with
parameters `(2 ^ m, m, 1)`. -/
theorem IsClassicalDeBruijnSeq.isGenDeBruijnSeq {m : ℕ} {s : _root_.Cycle (Fin 2)}
    (hs : IsClassicalDeBruijnSeq m s) : IsGenDeBruijnSeq (2 ^ m) m 1 s :=
  isClassicalDeBruijnSeq_iff_count_le_one.mp hs

end SequencePredicates

end Cycle

/-! ### Edge coloring, color-balanced subgraphs, and colored circuits / cycles -/

section VertexLastBit

/-- The terminal bit of a binary vertex `v : DeBruijnVertex (Fin 2) (l - 1)` for `2 ≤ l`,
determining the color (`0` = red, `1` = blue) of every arc entering `v`. -/
def deBruijnVertexLastBit {l : ℕ} (hl : 2 ≤ l) (v : DeBruijnVertex (Fin 2) (l - 1)) : Fin 2 :=
  v.val[l - 2]'(by rw [v.length_val]; omega)

/-- Definitional unfolding of `deBruijnVertexLastBit`. -/
theorem deBruijnVertexLastBit_def {l : ℕ} (hl : 2 ≤ l) (v : DeBruijnVertex (Fin 2) (l - 1)) :
    deBruijnVertexLastBit hl v = v.val[l - 2]'(by rw [v.length_val]; omega) := rfl

/-- The terminal bit of the lifted vertex `deBruijnPairToVertex _ p` coincides with
`deBruijnVertexLastBit hl p.2`. -/
theorem deBruijnVertexLastBit_deBruijnPairToVertex {l : ℕ} (hl : 2 ≤ l)
    (p : DeBruijnVertex (Fin 2) (l - 1) × DeBruijnVertex (Fin 2) (l - 1)) :
    (deBruijnPairToVertex (by omega : 1 ≤ l - 1) p).val[l - 1]'(by
      rw [(deBruijnPairToVertex _ p).length_val]; omega) =
      deBruijnVertexLastBit hl p.2 := by
  have h := getElem_last_deBruijnPairToVertex (α := Fin 2) (by omega : 1 ≤ l - 1) p
  rw [deBruijnVertexLastBit_def]
  simpa only [Nat.sub_sub] using h

end VertexLastBit

namespace Digraph

section ColorBalancedSubgraph

/-- Number of red arcs (arcs whose target has last bit `0`) in `H`. -/
noncomputable def redArcCount {l : ℕ} (hl : 2 ≤ l)
    (H : _root_.Digraph (DeBruijnVertex (Fin 2) (l - 1))) : ℕ := by
  classical
  exact (Finset.univ.filter fun p : DeBruijnVertex (Fin 2) (l - 1) ×
    DeBruijnVertex (Fin 2) (l - 1) ↦ H.Adj p.1 p.2 ∧ deBruijnVertexLastBit hl p.2 = 0).card

/-- Definitional `Set.ncard` characterization of `Digraph.redArcCount`. -/
theorem redArcCount_def {l : ℕ} (hl : 2 ≤ l)
    (H : _root_.Digraph (DeBruijnVertex (Fin 2) (l - 1))) :
    redArcCount hl H =
      {p : DeBruijnVertex (Fin 2) (l - 1) × DeBruijnVertex (Fin 2) (l - 1) |
        H.Adj p.1 p.2 ∧ deBruijnVertexLastBit hl p.2 = 0}.ncard := by
  classical
  rw [redArcCount, ← Set.ncard_coe_finset]
  congr 1; ext; simp

/-- Under a decidable adjacency relation, `redArcCount hl H` is the filtered `Finset` cardinality.
-/
theorem redArcCount_eq_card_filter {l : ℕ} (hl : 2 ≤ l)
    (H : _root_.Digraph (DeBruijnVertex (Fin 2) (l - 1))) [DecidableRel H.Adj] :
    redArcCount hl H =
      (Finset.univ.filter fun p : DeBruijnVertex (Fin 2) (l - 1) ×
        DeBruijnVertex (Fin 2) (l - 1) ↦
        H.Adj p.1 p.2 ∧ deBruijnVertexLastBit hl p.2 = 0).card := by
  rw [redArcCount]; congr

/-- The empty digraph `⊥` has `0` red arcs. -/
@[simp]
theorem redArcCount_bot {l : ℕ} (hl : 2 ≤ l) :
    redArcCount hl (⊥ : _root_.Digraph (DeBruijnVertex (Fin 2) (l - 1))) = 0 := by
  simp [redArcCount_def]

/-- Number of blue arcs (arcs whose target has last bit `1`) in `H`. -/
noncomputable def blueArcCount {l : ℕ} (hl : 2 ≤ l)
    (H : _root_.Digraph (DeBruijnVertex (Fin 2) (l - 1))) : ℕ := by
  classical
  exact (Finset.univ.filter fun p : DeBruijnVertex (Fin 2) (l - 1) ×
    DeBruijnVertex (Fin 2) (l - 1) ↦ H.Adj p.1 p.2 ∧ deBruijnVertexLastBit hl p.2 = 1).card

/-- Definitional `Set.ncard` characterization of `Digraph.blueArcCount`. -/
theorem blueArcCount_def {l : ℕ} (hl : 2 ≤ l)
    (H : _root_.Digraph (DeBruijnVertex (Fin 2) (l - 1))) :
    blueArcCount hl H =
      {p : DeBruijnVertex (Fin 2) (l - 1) × DeBruijnVertex (Fin 2) (l - 1) |
        H.Adj p.1 p.2 ∧ deBruijnVertexLastBit hl p.2 = 1}.ncard := by
  classical
  rw [blueArcCount, ← Set.ncard_coe_finset]
  congr 1; ext; simp

/-- Under a decidable adjacency relation, `blueArcCount hl H` is the filtered `Finset` cardinality.
-/
theorem blueArcCount_eq_card_filter {l : ℕ} (hl : 2 ≤ l)
    (H : _root_.Digraph (DeBruijnVertex (Fin 2) (l - 1))) [DecidableRel H.Adj] :
    blueArcCount hl H =
      (Finset.univ.filter fun p : DeBruijnVertex (Fin 2) (l - 1) ×
        DeBruijnVertex (Fin 2) (l - 1) ↦
        H.Adj p.1 p.2 ∧ deBruijnVertexLastBit hl p.2 = 1).card := by
  rw [blueArcCount]; congr

/-- The empty digraph `⊥` has `0` blue arcs. -/
@[simp]
theorem blueArcCount_bot {l : ℕ} (hl : 2 ≤ l) :
    blueArcCount hl (⊥ : _root_.Digraph (DeBruijnVertex (Fin 2) (l - 1))) = 0 := by
  simp [blueArcCount_def]

/-- The red and blue arc counts of `H` sum to `H.arcCount`. -/
theorem redArcCount_add_blueArcCount {l : ℕ} (hl : 2 ≤ l)
    (H : _root_.Digraph (DeBruijnVertex (Fin 2) (l - 1))) :
    redArcCount hl H + blueArcCount hl H = H.arcCount := by
  classical
  rw [redArcCount_eq_card_filter, blueArcCount_eq_card_filter,
    _root_.Digraph.arcCount_eq_card_filter]
  have hdisj : Disjoint
      (Finset.univ.filter fun p : DeBruijnVertex (Fin 2) (l - 1) ×
        DeBruijnVertex (Fin 2) (l - 1) ↦ H.Adj p.1 p.2 ∧ deBruijnVertexLastBit hl p.2 = 0)
      (Finset.univ.filter fun p : DeBruijnVertex (Fin 2) (l - 1) ×
        DeBruijnVertex (Fin 2) (l - 1) ↦ H.Adj p.1 p.2 ∧ deBruijnVertexLastBit hl p.2 = 1) :=
    Finset.disjoint_filter.mpr fun _ _ h0 h1 ↦ Fin.zero_ne_one (h0.2.symm.trans h1.2)
  rw [← Finset.card_union_of_disjoint hdisj]
  congr 1; ext p
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  · intro h
    rcases Fin.exists_fin_two.mp ⟨deBruijnVertexLastBit hl p.2, rfl⟩ with h0 | h1
    · exact .inl ⟨h, h0⟩
    · exact .inr ⟨h, h1⟩

/-- A spanning subgraph `H` of `deBruijnDigraph (Fin 2) (l - 1)` is color-balanced if it has
equally many red and blue arcs. -/
def IsColorBalancedSubgraph {l : ℕ} (hl : 2 ≤ l)
    (H : _root_.Digraph (DeBruijnVertex (Fin 2) (l - 1))) : Prop :=
  H ≤ deBruijnDigraph (Fin 2) (l - 1) ∧ redArcCount hl H = blueArcCount hl H

/-- Definitional unfolding of `Digraph.IsColorBalancedSubgraph`. -/
theorem isColorBalancedSubgraph_def {l : ℕ} (hl : 2 ≤ l)
    (H : _root_.Digraph (DeBruijnVertex (Fin 2) (l - 1))) :
    IsColorBalancedSubgraph hl H =
      (H ≤ deBruijnDigraph (Fin 2) (l - 1) ∧ redArcCount hl H = blueArcCount hl H) := rfl

/-- Characterization of `Digraph.IsColorBalancedSubgraph`. -/
@[grind =]
theorem isColorBalancedSubgraph_iff {l : ℕ} (hl : 2 ≤ l)
    {H : _root_.Digraph (DeBruijnVertex (Fin 2) (l - 1))} :
    IsColorBalancedSubgraph hl H ↔
      H ≤ deBruijnDigraph (Fin 2) (l - 1) ∧ redArcCount hl H = blueArcCount hl H := Iff.rfl

/-- A spanning subgraph `H` of `deBruijnDigraph (Fin 2) (l - 1)` is almost-color-balanced if its
red and blue arc counts differ by at most `1`. -/
def IsAlmostColorBalancedSubgraph {l : ℕ} (hl : 2 ≤ l)
    (H : _root_.Digraph (DeBruijnVertex (Fin 2) (l - 1))) : Prop :=
  H ≤ deBruijnDigraph (Fin 2) (l - 1) ∧
    Int.natAbs ((redArcCount hl H : ℤ) - (blueArcCount hl H : ℤ)) ≤ 1

/-- Definitional unfolding of `Digraph.IsAlmostColorBalancedSubgraph`. -/
theorem isAlmostColorBalancedSubgraph_def {l : ℕ} (hl : 2 ≤ l)
    (H : _root_.Digraph (DeBruijnVertex (Fin 2) (l - 1))) :
    IsAlmostColorBalancedSubgraph hl H =
      (H ≤ deBruijnDigraph (Fin 2) (l - 1) ∧
        Int.natAbs ((redArcCount hl H : ℤ) - (blueArcCount hl H : ℤ)) ≤ 1) := rfl

/-- Characterization of `Digraph.IsAlmostColorBalancedSubgraph`. -/
@[grind =]
theorem isAlmostColorBalancedSubgraph_iff {l : ℕ} (hl : 2 ≤ l)
    {H : _root_.Digraph (DeBruijnVertex (Fin 2) (l - 1))} :
    IsAlmostColorBalancedSubgraph hl H ↔
      H ≤ deBruijnDigraph (Fin 2) (l - 1) ∧
        Int.natAbs ((redArcCount hl H : ℤ) - (blueArcCount hl H : ℤ)) ≤ 1 := Iff.rfl

/-- Natural-number inequality characterization of `Digraph.IsAlmostColorBalancedSubgraph`. -/
theorem isAlmostColorBalancedSubgraph_iff_le {l : ℕ} (hl : 2 ≤ l)
    {H : _root_.Digraph (DeBruijnVertex (Fin 2) (l - 1))} :
    IsAlmostColorBalancedSubgraph hl H ↔
      H ≤ deBruijnDigraph (Fin 2) (l - 1) ∧
        redArcCount hl H ≤ blueArcCount hl H + 1 ∧
          blueArcCount hl H ≤ redArcCount hl H + 1 := by
  rw [isAlmostColorBalancedSubgraph_iff]
  exact and_congr_right fun _ ↦ by omega

/-- Every color-balanced subgraph of `deBruijnDigraph (Fin 2) (l - 1)` is almost-color-balanced.
-/
theorem IsColorBalancedSubgraph.isAlmostColorBalancedSubgraph {l : ℕ} {hl : 2 ≤ l}
    {H : _root_.Digraph (DeBruijnVertex (Fin 2) (l - 1))} (hH : IsColorBalancedSubgraph hl H) :
    IsAlmostColorBalancedSubgraph hl H := by
  rw [isAlmostColorBalancedSubgraph_iff_le]
  exact ⟨hH.1, by have := hH.2; omega⟩

/-- An almost-color-balanced subgraph with an even number of arcs is color-balanced. -/
theorem isColorBalancedSubgraph_of_almost_of_even {l : ℕ} {hl : 2 ≤ l}
    {H : _root_.Digraph (DeBruijnVertex (Fin 2) (l - 1))}
    (hH : IsAlmostColorBalancedSubgraph hl H) (heven : Even H.arcCount) :
    IsColorBalancedSubgraph hl H := by
  rw [isAlmostColorBalancedSubgraph_iff_le] at hH
  rcases heven with ⟨r, hr⟩
  have hsum := redArcCount_add_blueArcCount hl H
  exact ⟨hH.1, by omega⟩

end ColorBalancedSubgraph

end Digraph

namespace Cycle

section ColoredCircuitsAndCycles

/-- Number of red steps (consecutive pairs whose target ends in `0`) around `C`. -/
def redCount {l : ℕ} (hl : 2 ≤ l) (C : _root_.Cycle (DeBruijnVertex (Fin 2) (l - 1))) : ℕ :=
  (C.pairs.map fun p ↦ deBruijnVertexLastBit hl p.2).toMultiset.count 0

/-- Definitional unfolding of `Cycle.redCount`. -/
theorem redCount_def {l : ℕ} (hl : 2 ≤ l) (C : _root_.Cycle (DeBruijnVertex (Fin 2) (l - 1))) :
    redCount hl C = (C.pairs.map fun p ↦ deBruijnVertexLastBit hl p.2).toMultiset.count 0 := rfl

/-- The empty vertex cycle has `0` red steps. -/
@[simp]
theorem redCount_nil {l : ℕ} (hl : 2 ≤ l) :
    redCount hl (@_root_.Cycle.nil (DeBruijnVertex (Fin 2) (l - 1))) = 0 := rfl

/-- Number of blue steps (consecutive pairs whose target ends in `1`) around `C`. -/
def blueCount {l : ℕ} (hl : 2 ≤ l) (C : _root_.Cycle (DeBruijnVertex (Fin 2) (l - 1))) : ℕ :=
  (C.pairs.map fun p ↦ deBruijnVertexLastBit hl p.2).toMultiset.count 1

/-- Definitional unfolding of `Cycle.blueCount`. -/
theorem blueCount_def {l : ℕ} (hl : 2 ≤ l) (C : _root_.Cycle (DeBruijnVertex (Fin 2) (l - 1))) :
    blueCount hl C = (C.pairs.map fun p ↦ deBruijnVertexLastBit hl p.2).toMultiset.count 1 := rfl

/-- The empty vertex cycle has `0` blue steps. -/
@[simp]
theorem blueCount_nil {l : ℕ} (hl : 2 ≤ l) :
    blueCount hl (@_root_.Cycle.nil (DeBruijnVertex (Fin 2) (l - 1))) = 0 := rfl

private theorem map_pairs_snd_eq_map {α β : Type*} (C : _root_.Cycle α) (f : α → β) :
    C.pairs.map (fun p ↦ f p.2) = C.map f := by
  calc
    C.pairs.map (fun p ↦ f p.2) = (C.pairs.map Prod.snd).map f :=
      Quotient.inductionOn' C fun w ↦ by
        rw [_root_.Cycle.mk''_eq_coe, _root_.Cycle.pairs_coe, _root_.Cycle.map_coe,
          _root_.Cycle.map_coe, _root_.Cycle.map_coe, List.map_map]; rfl
    _ = C.map f := by rw [_root_.Cycle.map_snd_pairs]

/-- `redCount hl C` equals the multiplicity of `0` in
`(C.map (deBruijnVertexLastBit hl)).toMultiset`. -/
theorem redCount_eq_count_map {l : ℕ} (hl : 2 ≤ l)
    (C : _root_.Cycle (DeBruijnVertex (Fin 2) (l - 1))) :
    redCount hl C = (C.map (deBruijnVertexLastBit hl)).toMultiset.count 0 := by
  rw [redCount_def, map_pairs_snd_eq_map]

/-- `blueCount hl C` equals the multiplicity of `1` in
`(C.map (deBruijnVertexLastBit hl)).toMultiset`. -/
theorem blueCount_eq_count_map {l : ℕ} (hl : 2 ≤ l)
    (C : _root_.Cycle (DeBruijnVertex (Fin 2) (l - 1))) :
    blueCount hl C = (C.map (deBruijnVertexLastBit hl)).toMultiset.count 1 := by
  rw [blueCount_def, map_pairs_snd_eq_map]

/-- The red and blue counts around `C` sum to `C.length`. -/
theorem redCount_add_blueCount {l : ℕ} (hl : 2 ≤ l)
    (C : _root_.Cycle (DeBruijnVertex (Fin 2) (l - 1))) :
    redCount hl C + blueCount hl C = C.length := by
  rw [redCount_eq_count_map, blueCount_eq_count_map]
  have hsum := zeroCount_add_oneCount (C.map (deBruijnVertexLastBit hl))
  rw [zeroCount_def, oneCount_def] at hsum
  have hlen : (C.map (deBruijnVertexLastBit hl)).length = C.length :=
    Quotient.inductionOn' C fun w ↦ by simp
  exact hsum.trans hlen

/-- A directed circuit `C` in `deBruijnDigraph (Fin 2) (l - 1)` is balanced if it traverses
equally many red and blue arcs. -/
def IsBalancedCircuit {l : ℕ} (hl : 2 ≤ l)
    (C : _root_.Cycle (DeBruijnVertex (Fin 2) (l - 1))) : Prop :=
  (deBruijnDigraph (Fin 2) (l - 1)).IsCircuit C ∧ redCount hl C = blueCount hl C

/-- Definitional unfolding of `Cycle.IsBalancedCircuit`. -/
theorem isBalancedCircuit_def {l : ℕ} (hl : 2 ≤ l)
    (C : _root_.Cycle (DeBruijnVertex (Fin 2) (l - 1))) :
    IsBalancedCircuit hl C =
      ((deBruijnDigraph (Fin 2) (l - 1)).IsCircuit C ∧ redCount hl C = blueCount hl C) := rfl

/-- Characterization of `Cycle.IsBalancedCircuit`. -/
@[grind =]
theorem isBalancedCircuit_iff {l : ℕ} (hl : 2 ≤ l)
    {C : _root_.Cycle (DeBruijnVertex (Fin 2) (l - 1))} :
    IsBalancedCircuit hl C ↔
      (deBruijnDigraph (Fin 2) (l - 1)).IsCircuit C ∧ redCount hl C = blueCount hl C := Iff.rfl

/-- A directed circuit `C` in `deBruijnDigraph (Fin 2) (l - 1)` is almost-balanced if its red
and blue arc counts differ by at most `1`. -/
def IsAlmostBalancedCircuit {l : ℕ} (hl : 2 ≤ l)
    (C : _root_.Cycle (DeBruijnVertex (Fin 2) (l - 1))) : Prop :=
  (deBruijnDigraph (Fin 2) (l - 1)).IsCircuit C ∧
    Int.natAbs ((redCount hl C : ℤ) - (blueCount hl C : ℤ)) ≤ 1

/-- Definitional unfolding of `Cycle.IsAlmostBalancedCircuit`. -/
theorem isAlmostBalancedCircuit_def {l : ℕ} (hl : 2 ≤ l)
    (C : _root_.Cycle (DeBruijnVertex (Fin 2) (l - 1))) :
    IsAlmostBalancedCircuit hl C =
      ((deBruijnDigraph (Fin 2) (l - 1)).IsCircuit C ∧
        Int.natAbs ((redCount hl C : ℤ) - (blueCount hl C : ℤ)) ≤ 1) := rfl

/-- Characterization of `Cycle.IsAlmostBalancedCircuit`. -/
@[grind =]
theorem isAlmostBalancedCircuit_iff {l : ℕ} (hl : 2 ≤ l)
    {C : _root_.Cycle (DeBruijnVertex (Fin 2) (l - 1))} :
    IsAlmostBalancedCircuit hl C ↔
      (deBruijnDigraph (Fin 2) (l - 1)).IsCircuit C ∧
        Int.natAbs ((redCount hl C : ℤ) - (blueCount hl C : ℤ)) ≤ 1 := Iff.rfl

/-- Natural-number inequality characterization of `Cycle.IsAlmostBalancedCircuit`. -/
theorem isAlmostBalancedCircuit_iff_le {l : ℕ} (hl : 2 ≤ l)
    {C : _root_.Cycle (DeBruijnVertex (Fin 2) (l - 1))} :
    IsAlmostBalancedCircuit hl C ↔
      (deBruijnDigraph (Fin 2) (l - 1)).IsCircuit C ∧
        redCount hl C ≤ blueCount hl C + 1 ∧ blueCount hl C ≤ redCount hl C + 1 := by
  rw [isAlmostBalancedCircuit_iff]
  exact and_congr_right fun _ ↦ by omega

/-- Every balanced circuit in `deBruijnDigraph (Fin 2) (l - 1)` is almost-balanced. -/
theorem IsBalancedCircuit.isAlmostBalancedCircuit {l : ℕ} {hl : 2 ≤ l}
    {C : _root_.Cycle (DeBruijnVertex (Fin 2) (l - 1))} (hC : IsBalancedCircuit hl C) :
    IsAlmostBalancedCircuit hl C := by
  rw [isAlmostBalancedCircuit_iff_le]
  exact ⟨hC.1, by have := hC.2; omega⟩

/-- An almost-balanced circuit of even length is balanced. -/
theorem isBalancedCircuit_of_almost_of_even {l : ℕ} {hl : 2 ≤ l}
    {C : _root_.Cycle (DeBruijnVertex (Fin 2) (l - 1))}
    (hC : IsAlmostBalancedCircuit hl C) (heven : Even C.length) :
    IsBalancedCircuit hl C := by
  rw [isAlmostBalancedCircuit_iff_le] at hC
  rcases heven with ⟨r, hr⟩
  have hsum := redCount_add_blueCount hl C
  exact ⟨hC.1, by omega⟩

/-- A simple cycle `C` in `deBruijnDigraph (Fin 2) (l - 1)` is balanced if it has equally many
red and blue arcs. -/
def IsBalancedCycle {l : ℕ} (hl : 2 ≤ l)
    (C : _root_.Cycle (DeBruijnVertex (Fin 2) (l - 1))) : Prop :=
  (deBruijnDigraph (Fin 2) (l - 1)).IsSimpleCycle C ∧ redCount hl C = blueCount hl C

/-- Definitional unfolding of `Cycle.IsBalancedCycle`. -/
theorem isBalancedCycle_def {l : ℕ} (hl : 2 ≤ l)
    (C : _root_.Cycle (DeBruijnVertex (Fin 2) (l - 1))) :
    IsBalancedCycle hl C =
      ((deBruijnDigraph (Fin 2) (l - 1)).IsSimpleCycle C ∧ redCount hl C = blueCount hl C) := rfl

/-- Characterization of `Cycle.IsBalancedCycle`. -/
@[grind =]
theorem isBalancedCycle_iff {l : ℕ} (hl : 2 ≤ l)
    {C : _root_.Cycle (DeBruijnVertex (Fin 2) (l - 1))} :
    IsBalancedCycle hl C ↔
      (deBruijnDigraph (Fin 2) (l - 1)).IsSimpleCycle C ∧ redCount hl C = blueCount hl C := Iff.rfl

/-- A simple cycle `C` in `deBruijnDigraph (Fin 2) (l - 1)` is almost-balanced if its red and
blue arc counts differ by at most `1`. -/
def IsAlmostBalancedCycle {l : ℕ} (hl : 2 ≤ l)
    (C : _root_.Cycle (DeBruijnVertex (Fin 2) (l - 1))) : Prop :=
  (deBruijnDigraph (Fin 2) (l - 1)).IsSimpleCycle C ∧
    Int.natAbs ((redCount hl C : ℤ) - (blueCount hl C : ℤ)) ≤ 1

/-- Definitional unfolding of `Cycle.IsAlmostBalancedCycle`. -/
theorem isAlmostBalancedCycle_def {l : ℕ} (hl : 2 ≤ l)
    (C : _root_.Cycle (DeBruijnVertex (Fin 2) (l - 1))) :
    IsAlmostBalancedCycle hl C =
      ((deBruijnDigraph (Fin 2) (l - 1)).IsSimpleCycle C ∧
        Int.natAbs ((redCount hl C : ℤ) - (blueCount hl C : ℤ)) ≤ 1) := rfl

/-- Characterization of `Cycle.IsAlmostBalancedCycle`. -/
@[grind =]
theorem isAlmostBalancedCycle_iff {l : ℕ} (hl : 2 ≤ l)
    {C : _root_.Cycle (DeBruijnVertex (Fin 2) (l - 1))} :
    IsAlmostBalancedCycle hl C ↔
      (deBruijnDigraph (Fin 2) (l - 1)).IsSimpleCycle C ∧
        Int.natAbs ((redCount hl C : ℤ) - (blueCount hl C : ℤ)) ≤ 1 := Iff.rfl

/-- Every balanced simple cycle in `deBruijnDigraph (Fin 2) (l - 1)` is a balanced circuit. -/
theorem IsBalancedCycle.isBalancedCircuit {l : ℕ} {hl : 2 ≤ l}
    {C : _root_.Cycle (DeBruijnVertex (Fin 2) (l - 1))} (hC : IsBalancedCycle hl C) :
    IsBalancedCircuit hl C :=
  ⟨hC.1.isCircuit, hC.2⟩

/-- Every almost-balanced simple cycle in `deBruijnDigraph (Fin 2) (l - 1)` is an almost-balanced
circuit. -/
theorem IsAlmostBalancedCycle.isAlmostBalancedCircuit {l : ℕ} {hl : 2 ≤ l}
    {C : _root_.Cycle (DeBruijnVertex (Fin 2) (l - 1))} (hC : IsAlmostBalancedCycle hl C) :
    IsAlmostBalancedCircuit hl C :=
  ⟨hC.1.isCircuit, hC.2⟩

/-- Every balanced simple cycle in `deBruijnDigraph (Fin 2) (l - 1)` is an almost-balanced simple
cycle. -/
theorem IsBalancedCycle.isAlmostBalancedCycle {l : ℕ} {hl : 2 ≤ l}
    {C : _root_.Cycle (DeBruijnVertex (Fin 2) (l - 1))} (hC : IsBalancedCycle hl C) :
    IsAlmostBalancedCycle hl C := by
  refine ⟨hC.1, ?_⟩
  have := hC.2
  omega

end ColoredCircuitsAndCycles

end Cycle

/-! ### Nontrivial binary witnesses -/

section DeBruijnDefWitnesses

private theorem nodup_cyclicVertexList_of_map_val {w : List (Fin 2)} {l : ℕ}
    {L : List (List (Fin 2))} (heq : (w.cyclicVertexList l).map DeBruijnVertex.val = L)
    (hnd : L.Nodup) : (w.cyclicVertexList l).Nodup :=
  List.Nodup.of_map DeBruijnVertex.val (heq.symm ▸ hnd)

private theorem cyclicWindow_eq_of_list {w : List (Fin 2)} (hw : 0 < w.length)
    (l i : ℕ) (t : List (Fin 2)) (ht : t.length = l)
    (h : ∀ j (hj : j < l), w[(i + j) % w.length]'(Nat.mod_lt _ hw) = t[j]'(ht ▸ hj)) :
    w.cyclicFactor i l = t := by
  apply List.ext_getElem (by rw [List.length_cyclicFactor w hw, ht])
  intro j hj _
  have hjl : j < l := by rwa [List.length_cyclicFactor w hw] at hj
  rw [List.getElem_cyclicFactor w hw i l j hjl]
  exact h j hjl

private theorem map_val_cyclicVertexList_zero_one_two :
    ([(0 : Fin 2), 1].cyclicVertexList 2).map DeBruijnVertex.val = [[0, 1], [1, 0]] := by
  apply List.ext_getElem (by simp)
  intro i h₁ _
  rw [List.getElem_map, List.getElem_cyclicVertexList (by simp) 2 i (by simpa using h₁),
    DeBruijnVertex.val_mk]
  match i, h₁ with
  | 0, _ => exact cyclicWindow_eq_of_list (by simp) 2 0 [0, 1] rfl fun | 0, _ => rfl | 1, _ => rfl
  | 1, _ => exact cyclicWindow_eq_of_list (by simp) 2 1 [1, 0] rfl fun | 0, _ => rfl | 1, _ => rfl

private theorem map_val_cyclicVertexList_zero_one_four :
    ([(0 : Fin 2), 1].cyclicVertexList 4).map DeBruijnVertex.val =
      [[0, 1, 0, 1], [1, 0, 1, 0]] := by
  apply List.ext_getElem (by simp)
  intro i h₁ _
  rw [List.getElem_map, List.getElem_cyclicVertexList (by simp) 4 i (by simpa using h₁),
    DeBruijnVertex.val_mk]
  match i, h₁ with
  | 0, _ => exact cyclicWindow_eq_of_list (by simp) 4 0 [0, 1, 0, 1] rfl fun
    | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl
  | 1, _ => exact cyclicWindow_eq_of_list (by simp) 4 1 [1, 0, 1, 0] rfl fun
    | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl

private theorem map_val_cyclicVertexList_zero_zero_one :
    ([(0 : Fin 2), 0, 1].cyclicVertexList 2).map DeBruijnVertex.val =
      [[0, 0], [0, 1], [1, 0]] := by
  apply List.ext_getElem (by simp)
  intro i h₁ _
  rw [List.getElem_map, List.getElem_cyclicVertexList (by simp) 2 i (by simpa using h₁),
    DeBruijnVertex.val_mk]
  match i, h₁ with
  | 0, _ => exact cyclicWindow_eq_of_list (by simp) 2 0 [0, 0] rfl fun | 0, _ => rfl | 1, _ => rfl
  | 1, _ => exact cyclicWindow_eq_of_list (by simp) 2 1 [0, 1] rfl fun | 0, _ => rfl | 1, _ => rfl
  | 2, _ => exact cyclicWindow_eq_of_list (by simp) 2 2 [1, 0] rfl fun | 0, _ => rfl | 1, _ => rfl

/-- Concrete nontrivial binary sequence witnesses on `Fin 2`:
- `↑[(0 : Fin 2), 1]` is balanced and a generalized de Bruijn sequence with parameters `(2, 2, 1)`
  as well as wraparound `(2, 4, 1)`;
- `↑[(0 : Fin 2), 0, 1]` is almost-balanced, not balanced, and a generalized de Bruijn sequence
  with parameters `(3, 2, 1)`. -/
theorem exists_fin_two_seq_witnesses :
    let s₁ : _root_.Cycle (Fin 2) := ↑[(0 : Fin 2), 1]
    let s₂ : _root_.Cycle (Fin 2) := ↑[(0 : Fin 2), 0, 1]
    Cycle.IsBalancedSeq s₁ ∧ Cycle.IsGenDeBruijnSeq 2 2 1 s₁ ∧
      Cycle.IsGenDeBruijnSeq 2 4 1 s₁ ∧ Cycle.IsAlmostBalancedSeq s₂ ∧
      ¬ Cycle.IsBalancedSeq s₂ ∧ Cycle.IsGenDeBruijnSeq 3 2 1 s₂ := by
  let s₁ : _root_.Cycle (Fin 2) := ↑[(0 : Fin 2), 1]
  let s₂ : _root_.Cycle (Fin 2) := ↑[(0 : Fin 2), 0, 1]
  have hs₁_bal : Cycle.IsBalancedSeq s₁ := by
    rw [Cycle.isBalancedSeq_iff, Cycle.zeroCount_coe, Cycle.oneCount_coe]; decide
  have hs₁_221 : Cycle.IsGenDeBruijnSeq 2 2 1 s₁ := by
    refine ⟨rfl, fun w ↦ ?_⟩
    rw [_root_.Cycle.cyclicSubwords_coe]
    exact Multiset.nodup_iff_count_le_one.mp (Multiset.coe_nodup.mpr
      (nodup_cyclicVertexList_of_map_val map_val_cyclicVertexList_zero_one_two (by decide))) w
  have hs₁_241 : Cycle.IsGenDeBruijnSeq 2 4 1 s₁ := by
    refine ⟨rfl, fun w ↦ ?_⟩
    rw [_root_.Cycle.cyclicSubwords_coe]
    exact Multiset.nodup_iff_count_le_one.mp (Multiset.coe_nodup.mpr
      (nodup_cyclicVertexList_of_map_val map_val_cyclicVertexList_zero_one_four (by decide))) w
  have hs₂_almost : Cycle.IsAlmostBalancedSeq s₂ := by
    rw [Cycle.isAlmostBalancedSeq_iff_le, Cycle.zeroCount_coe, Cycle.oneCount_coe]; decide
  have hs₂_not_bal : ¬ Cycle.IsBalancedSeq s₂ := by
    rw [Cycle.isBalancedSeq_iff, Cycle.zeroCount_coe, Cycle.oneCount_coe]; decide
  have hs₂_321 : Cycle.IsGenDeBruijnSeq 3 2 1 s₂ := by
    refine ⟨rfl, fun w ↦ ?_⟩
    rw [_root_.Cycle.cyclicSubwords_coe]
    exact Multiset.nodup_iff_count_le_one.mp (Multiset.coe_nodup.mpr
      (nodup_cyclicVertexList_of_map_val map_val_cyclicVertexList_zero_zero_one (by decide))) w
  exact ⟨hs₁_bal, hs₁_221, hs₁_241, hs₂_almost, hs₂_not_bal, hs₂_321⟩

/-- Concrete nontrivial subgraph, circuit, and simple-cycle witnesses in
`deBruijnDigraph (Fin 2) 1` (`l = 2`). -/
theorem exists_fin_two_color_digraph_and_cycle_witnesses :
    let v₀ : DeBruijnVertex (Fin 2) 1 := DeBruijnVertex.mk [0] rfl
    let v₁ : DeBruijnVertex (Fin 2) 1 := DeBruijnVertex.mk [1] rfl
    let H₁ : _root_.Digraph (DeBruijnVertex (Fin 2) 1) := ⟨fun u v ↦ u = v₀ ∧ v = v₀⟩
    let C₁ : _root_.Cycle (DeBruijnVertex (Fin 2) 1) := ↑[v₀, v₁]
    let C₂ : _root_.Cycle (DeBruijnVertex (Fin 2) 1) := ↑[v₀, v₀, v₁, v₁]
    let C₃ : _root_.Cycle (DeBruijnVertex (Fin 2) 1) := ↑[v₀]
    Digraph.IsColorBalancedSubgraph le_rfl (deBruijnDigraph (Fin 2) 1) ∧
      Digraph.IsAlmostColorBalancedSubgraph le_rfl H₁ ∧
      ¬ Digraph.IsColorBalancedSubgraph le_rfl H₁ ∧
      Cycle.IsBalancedCycle le_rfl C₁ ∧
      Cycle.IsBalancedCircuit le_rfl C₂ ∧
      ¬ Cycle.IsBalancedCycle le_rfl C₂ ∧
      Cycle.IsAlmostBalancedCycle le_rfl C₃ ∧
      ¬ Cycle.IsBalancedCircuit le_rfl C₃ := by
  let v₀ : DeBruijnVertex (Fin 2) 1 := DeBruijnVertex.mk [0] rfl
  let v₁ : DeBruijnVertex (Fin 2) 1 := DeBruijnVertex.mk [1] rfl
  let H₁ : _root_.Digraph (DeBruijnVertex (Fin 2) 1) := ⟨fun u v ↦ u = v₀ ∧ v = v₀⟩
  let C₁ : _root_.Cycle (DeBruijnVertex (Fin 2) 1) := ↑[v₀, v₁]
  let C₂ : _root_.Cycle (DeBruijnVertex (Fin 2) 1) := ↑[v₀, v₀, v₁, v₁]
  let C₃ : _root_.Cycle (DeBruijnVertex (Fin 2) 1) := ↑[v₀]
  have hv01 : v₀ ≠ v₁ := by simp [v₀, v₁, DeBruijnVertex.ext_iff]
  have hbit0 : deBruijnVertexLastBit le_rfl v₀ = 0 := rfl
  have hbit1 : deBruijnVertexLastBit le_rfl v₁ = 1 := rfl
  have hG_adj : ∀ u v : DeBruijnVertex (Fin 2) 1, (deBruijnDigraph (Fin 2) 1).Adj u v := by
    intro u v
    rw [deBruijnDigraph_adj, deBruijnAdj_iff_drop_eq_take (le_refl 1),
      List.drop_eq_nil_iff.mpr (by simp [u.length_val]), List.take_zero]
  have hbit_flip : ∀ v : DeBruijnVertex (Fin 2) 1,
      deBruijnVertexLastBit le_rfl (deBruijnBitFlipEquiv 1 v) =
        1 - deBruijnVertexLastBit le_rfl v := by
    intro v
    simp only [deBruijnVertexLastBit_def, deBruijnBitFlipEquiv_apply_val, List.getElem_map]
  have hG_bal : Digraph.IsColorBalancedSubgraph le_rfl (deBruijnDigraph (Fin 2) 1) := by
    classical
    refine ⟨le_rfl, ?_⟩
    rw [Digraph.redArcCount_eq_card_filter, Digraph.blueArcCount_eq_card_filter]
    refine Finset.card_bij (fun p _ ↦ (p.1, deBruijnBitFlipEquiv 1 p.2)) ?_ ?_ ?_
    · rintro ⟨u, v⟩ hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact ⟨hG_adj u _, by rw [hbit_flip, hp.2]; rfl⟩
    · rintro ⟨u₁, v₁'⟩ _ ⟨u₂, v₂'⟩ _ heq
      simp only [Prod.mk.injEq] at heq
      exact Prod.ext heq.1 ((deBruijnBitFlipEquiv 1).injective heq.2)
    · rintro ⟨u, v⟩ hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      refine ⟨(u, deBruijnBitFlipEquiv 1 v), ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hG_adj u _, by rw [hbit_flip, hp.2]; rfl⟩
  have hH₁_le : H₁ ≤ deBruijnDigraph (Fin 2) 1 := fun u v _ ↦ hG_adj u v
  have hH₁_red : Digraph.redArcCount le_rfl H₁ = 1 := by
    classical
    rw [Digraph.redArcCount_eq_card_filter]
    have hset : (Finset.univ.filter fun p : DeBruijnVertex (Fin 2) 1 ×
        DeBruijnVertex (Fin 2) 1 ↦ H₁.Adj p.1 p.2 ∧ deBruijnVertexLastBit le_rfl p.2 = 0) =
        {(v₀, v₀)} := by
      ext ⟨u, v⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Prod.mk.injEq, H₁]
      exact ⟨fun ⟨h, _⟩ ↦ h, fun ⟨hu, hv⟩ ↦ ⟨⟨hu, hv⟩, hv ▸ hbit0⟩⟩
    rw [hset, Finset.card_singleton]
  have hH₁_blue : Digraph.blueArcCount le_rfl H₁ = 0 := by
    classical
    rw [Digraph.blueArcCount_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro ⟨u, v⟩ _ ⟨⟨rfl, rfl⟩, h1⟩
    rw [hbit0] at h1
    exact Fin.zero_ne_one h1
  have hH₁_almost : Digraph.IsAlmostColorBalancedSubgraph le_rfl H₁ := by
    rw [Digraph.isAlmostColorBalancedSubgraph_iff_le, hH₁_red, hH₁_blue]
    exact ⟨hH₁_le, by omega⟩
  have hH₁_not_bal : ¬ Digraph.IsColorBalancedSubgraph le_rfl H₁ := by
    rw [Digraph.isColorBalancedSubgraph_iff, hH₁_red, hH₁_blue]
    rintro ⟨_, h⟩; omega
  have hC₁_bal : Cycle.IsBalancedCycle le_rfl C₁ := by
    refine ⟨⟨by decide, ?_, by simp [C₁, hv01]⟩, ?_⟩
    · rw [_root_.Cycle.chain_coe_cons]
      exact .cons_cons (hG_adj v₀ v₁) (.cons_cons (hG_adj v₁ v₀) (.singleton _))
    · rw [Cycle.redCount_eq_count_map, Cycle.blueCount_eq_count_map]
      simp [C₁, hbit0, hbit1, Fin.zero_ne_one.symm]
  have hC₂_bal : Cycle.IsBalancedCircuit le_rfl C₂ := by
    refine ⟨⟨by decide, ?_, ?_⟩, ?_⟩
    · rw [_root_.Cycle.chain_coe_cons]
      exact .cons_cons (hG_adj v₀ v₀) (.cons_cons (hG_adj v₀ v₁)
        (.cons_cons (hG_adj v₁ v₁) (.cons_cons (hG_adj v₁ v₀) (.singleton _))))
    · rw [_root_.Cycle.pairs_coe, _root_.Cycle.nodup_coe_iff]
      simp [List.rotate, hv01, hv01.symm]
    · rw [Cycle.redCount_eq_count_map, Cycle.blueCount_eq_count_map]
      simp [C₂, hbit0, hbit1, Fin.zero_ne_one.symm]
  have hC₂_not_cycle : ¬ Cycle.IsBalancedCycle le_rfl C₂ := by
    rintro ⟨hsimp, _⟩
    have hnd : ([v₀, v₀, v₁, v₁] : List (DeBruijnVertex (Fin 2) 1)).Nodup := hsimp.nodup
    simp at hnd
  have hC₃_almost : Cycle.IsAlmostBalancedCycle le_rfl C₃ := by
    refine ⟨⟨by decide, ?_, List.nodup_singleton v₀⟩, ?_⟩
    · rw [_root_.Cycle.chain_coe_cons]
      exact .cons_cons (hG_adj v₀ v₀) (.singleton _)
    · rw [Cycle.redCount_eq_count_map, Cycle.blueCount_eq_count_map]
      simp [C₃, hbit0]
  have hC₃_not_bal : ¬ Cycle.IsBalancedCircuit le_rfl C₃ := by
    rintro ⟨_, h⟩
    rw [Cycle.redCount_eq_count_map, Cycle.blueCount_eq_count_map] at h
    simp [C₃, hbit0] at h
  exact ⟨hG_bal, hH₁_almost, hH₁_not_bal, hC₁_bal, hC₂_bal, hC₂_not_cycle, hC₃_almost,
    hC₃_not_bal⟩

end DeBruijnDefWitnesses

end Papers.arxiv_2201_11863
