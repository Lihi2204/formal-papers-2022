module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddhartha Siddhiprada Bhoi, Paramapalli
   Udaya, Abhay Kumar Singh, "Construction of Multiple Constrained DNA Codes", arXiv:2211.16096
   (v1), https://arxiv.org/abs/2211.16096. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.InformationTheory.Hamming
public import Mathlib.Algebra.Field.ZMod
public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic

/-!
# Core Definitions for DNA Codes over `ZMod 11`

This module defines the basic DNA alphabet, Watson–Crick and secondary complements, the
Nussinov–Jacobson interaction and minimum free energy recursion, secondary-structure stems,
homopolymer runs, the 11-element length-3 DNA base alphabet `S`, the bijection `phi0 : ZMod 11 → S`,
the induced metric `phiDist` on `Fin n → ZMod 11`, and the homopolymer deletion map `f`.

## Main declarations

* `Papers.arxiv_2211_16096.Nucleotide`: four-element DNA alphabet `{A, T, G, C}` with
  complement `Nucleotide.comp`, interaction energy `Nucleotide.interactionEnergy`, and
  secondary-complement relation `Nucleotide.IsSecComp`.
* `Papers.arxiv_2211_16096.reverseSeq`, `compSeq`, `revCompSeq`, `revMinDist`,
  `SatisfiesRevCompConstraint`: sequence-level DNA operations and reverse/reverse-complement
  distance predicates on `Fin n → Nucleotide`.
* `Papers.arxiv_2211_16096.IsDisjointSecCompSubseq`, `ValidSecondaryStructure`,
  `HasStemOfLength`, `HasSecondaryStructureStem`, `HasHomopolymerRun`, `nussinovEnergy0`,
  `nussinovEnergy`: secondary-structure, stem-length, homopolymer-run, and NJ free-energy defs.
* `Papers.arxiv_2211_16096.phi0`, `S`, `blockEquiv`, `SCode`, `phi`, `phiCoordDist`,
  `phiDist`, `phiMinDist`: length-3 DNA alphabet `S`, `n`-block language `S^n`, and map `φ`.
* `Papers.arxiv_2211_16096.runStart`, `runEnd`, `maxRunLenAt`, `homopolymerDelete`,
  `IsHomopolymerDeletionVariant`: homopolymer run bounds, deletion map `f`, and variant predicate.

## Source correspondence

* `DNA_Constraint_code.tex` (`arXiv:2211.16096v1`):
  Section 1 (DNA operations, homopolymers, reverse-complement constraint), Section 2 (Hamming
  parameters, `d_H^r`, `μ(x_i, x_j)`, `E_{i,j}`, `x^{sc}`, stem length), Section 3 (`S`, `φ`,
  `d`, `f`).

## Formalization notes

* For the reverse minimum distance `d_H^r` in Section 2, `revMinDist` uses the standard
  quantification `x, y ∈ C_DNA` with `x ≠ y^r` (the text writes `x, y^r ∈ C_DNA`).
* In Section 3.2, the prose mentions runs of length more than four and doubly even positions of `y`,
  while the symbolic rule uses `l ≥ 4` and `j mod 4 = 0`. Here `homopolymerDelete` implements the
  global doubly-even rule with threshold `l ≥ 4`, and `IsHomopolymerDeletionVariant` abstracts over
  all four combinations (`l ≥ 4` vs `l ≥ 5`, global vs run-relative indexing).
-/

public section

open Finset

namespace Papers.arxiv_2211_16096

/-! ### DNA nucleotide alphabet, complements, and NJ interaction energy -/

/-- The four-nucleotide DNA alphabet `{A, T, G, C}`. -/
inductive Nucleotide : Type
  | A | T | G | C
  deriving DecidableEq, Repr

namespace Nucleotide

/-- Universal list of the four DNA nucleotides. -/
@[expose] def allList : List Nucleotide := [.A, .T, .G, .C]

/-- Finite-type instance on `Nucleotide`. -/
instance instFintypeNucleotide : Fintype Nucleotide where
  elems := ⟨allList, by decide⟩
  complete x := by cases x <;> decide

/-- Card of `Nucleotide` is `4`. -/
@[simp]
theorem card_nucleotide : Fintype.card Nucleotide = 4 := by decide

/-- Watson–Crick nucleotide complement (`A ↔ T`, `C ↔ G`). -/
@[expose] def comp : Nucleotide → Nucleotide
  | .A => .T
  | .T => .A
  | .G => .C
  | .C => .G

@[simp] theorem comp_A : comp .A = .T := rfl
@[simp] theorem comp_T : comp .T = .A := rfl
@[simp] theorem comp_G : comp .G = .C := rfl
@[simp] theorem comp_C : comp .C = .G := rfl

/-- Watson–Crick complementation is an involution. -/
@[simp]
theorem comp_comp (x : Nucleotide) : x.comp.comp = x := by
  cases x <;> rfl

/-- Watson–Crick complementation is injective. -/
theorem comp_injective : Function.Injective comp :=
  Function.LeftInverse.injective comp_comp

/-- Nussinov–Jacobson pairwise interaction energy `μ(x, y)`:
`-5` for `{C, G}`, `-4` for `{A, T}`, `-1` for `{T, G}`, and `0` otherwise. -/
@[expose] def interactionEnergy : Nucleotide → Nucleotide → ℤ
  | .C, .G => -5
  | .G, .C => -5
  | .T, .A => -4
  | .A, .T => -4
  | .T, .G => -1
  | .G, .T => -1
  | _, _ => 0

@[simp] theorem interactionEnergy_C_G : interactionEnergy .C .G = -5 := rfl
@[simp] theorem interactionEnergy_G_C : interactionEnergy .G .C = -5 := rfl
@[simp] theorem interactionEnergy_T_A : interactionEnergy .T .A = -4 := rfl
@[simp] theorem interactionEnergy_A_T : interactionEnergy .A .T = -4 := rfl
@[simp] theorem interactionEnergy_T_G : interactionEnergy .T .G = -1 := rfl
@[simp] theorem interactionEnergy_G_T : interactionEnergy .G .T = -1 := rfl
@[simp] theorem interactionEnergy_A_A : interactionEnergy .A .A = 0 := rfl
@[simp] theorem interactionEnergy_A_G : interactionEnergy .A .G = 0 := rfl
@[simp] theorem interactionEnergy_A_C : interactionEnergy .A .C = 0 := rfl
@[simp] theorem interactionEnergy_T_T : interactionEnergy .T .T = 0 := rfl
@[simp] theorem interactionEnergy_T_C : interactionEnergy .T .C = 0 := rfl
@[simp] theorem interactionEnergy_G_G : interactionEnergy .G .G = 0 := rfl
@[simp] theorem interactionEnergy_C_A : interactionEnergy .C .A = 0 := rfl
@[simp] theorem interactionEnergy_C_T : interactionEnergy .C .T = 0 := rfl
@[simp] theorem interactionEnergy_C_C : interactionEnergy .C .C = 0 := rfl
@[simp] theorem interactionEnergy_G_A : interactionEnergy .G .A = 0 := rfl

/-- Symmetry of the NJ interaction energy `μ(x, y) = μ(y, x)`. -/
theorem interactionEnergy_comm (x y : Nucleotide) :
    interactionEnergy x y = interactionEnergy y x := by
  cases x <;> cases y <;> rfl

/-- Secondary-complement pairing relation on nucleotides (Boolean decision helper). -/
@[expose] def isSecCompBool : Nucleotide → Nucleotide → Bool
  | .A, .T => true
  | .T, .A => true
  | .C, .G => true
  | .G, .C => true
  | .T, .G => true
  | .G, .T => true
  | _, _ => false

/-- Secondary-complement pairing relation on nucleotides: `A` pairs with `T`, `C` with `G`,
`T` with `A` or `G`, and `G` with `C` or `T`. -/
@[expose] def IsSecComp (x y : Nucleotide) : Prop :=
  isSecCompBool x y = true

/-- Decidability of `IsSecComp`. -/
instance instDecidableRelIsSecComp : DecidableRel IsSecComp :=
  fun x y ↦ inferInstanceAs (Decidable (isSecCompBool x y = true))

/-- Secondary pairing equals having negative NJ interaction energy. -/
@[simp]
theorem interactionEnergy_lt_zero_iff (x y : Nucleotide) :
    interactionEnergy x y < 0 ↔ IsSecComp x y := by
  cases x <;> cases y <;> decide

/-- Symmetry of secondary-complement pairing. -/
theorem isSecComp_symm {x y : Nucleotide} (h : IsSecComp x y) : IsSecComp y x := by
  cases x <;> cases y <;> simp_all [IsSecComp, isSecCompBool]

/-- Characterization of `IsSecComp` when neither nucleotide is `G`: only `(A, T)` and `(T, A)`. -/
theorem isSecComp_of_ne_G {x y : Nucleotide} (hx : x ≠ .G) (hy : y ≠ .G) :
    IsSecComp x y ↔ (x = .A ∧ y = .T) ∨ (x = .T ∧ y = .A) := by
  cases x <;> cases y <;> simp_all [IsSecComp, isSecCompBool]

/-- Lower bound on interaction energy when neither nucleotide is `G`: `μ ≥ -4`, and `μ = 0` unless
at least one of `x, y` is `T`. -/
theorem interactionEnergy_ge_neg_four_of_ne_G {x y : Nucleotide} (hx : x ≠ .G) (hy : y ≠ .G) :
    -4 ≤ interactionEnergy x y ∧
      (interactionEnergy x y < 0 → x = .T ∨ y = .T) := by
  cases x <;> cases y <;> simp_all

end Nucleotide

/-! ### DNA sequence operations and code distances -/

section SequenceOps

/-- Reverse `X^r` of a DNA sequence of length `n`. -/
def reverseSeq {n : ℕ} (x : Fin n → Nucleotide) : Fin n → Nucleotide :=
  fun i ↦ x i.rev

/-- Pointwise evaluation of `reverseSeq`. -/
@[simp]
theorem reverseSeq_apply {n : ℕ} (x : Fin n → Nucleotide) (i : Fin n) :
    reverseSeq x i = x i.rev := (rfl)

/-- `reverseSeq` is an involution. -/
@[simp]
theorem reverseSeq_reverseSeq {n : ℕ} (x : Fin n → Nucleotide) :
    reverseSeq (reverseSeq x) = x := by
  ext i
  simp

/-- `reverseSeq` is injective. -/
theorem reverseSeq_injective {n : ℕ} : Function.Injective (@reverseSeq n) :=
  Function.LeftInverse.injective reverseSeq_reverseSeq

/-- Complement `X^c` of a DNA sequence of length `n`. -/
def compSeq {n : ℕ} (x : Fin n → Nucleotide) : Fin n → Nucleotide :=
  fun i ↦ (x i).comp

/-- Pointwise evaluation of `compSeq`. -/
@[simp]
theorem compSeq_apply {n : ℕ} (x : Fin n → Nucleotide) (i : Fin n) :
    compSeq x i = (x i).comp := (rfl)

/-- `compSeq` is an involution. -/
@[simp]
theorem compSeq_compSeq {n : ℕ} (x : Fin n → Nucleotide) :
    compSeq (compSeq x) = x := by
  ext i
  simp

/-- `compSeq` is injective. -/
theorem compSeq_injective {n : ℕ} : Function.Injective (@compSeq n) :=
  Function.LeftInverse.injective compSeq_compSeq

/-- Reverse complement `X^{rc}` of a DNA sequence of length `n`. -/
def revCompSeq {n : ℕ} (x : Fin n → Nucleotide) : Fin n → Nucleotide :=
  reverseSeq (compSeq x)

/-- Pointwise evaluation of `revCompSeq`. -/
@[simp]
theorem revCompSeq_apply {n : ℕ} (x : Fin n → Nucleotide) (i : Fin n) :
    revCompSeq x i = (x i.rev).comp := (rfl)

/-- `revCompSeq` commutes with `reverseSeq` and `compSeq`. -/
theorem revCompSeq_eq_comp_reverse {n : ℕ} (x : Fin n → Nucleotide) :
    revCompSeq x = compSeq (reverseSeq x) := by
  ext i
  simp

/-- `revCompSeq` is an involution. -/
@[simp]
theorem revCompSeq_revCompSeq {n : ℕ} (x : Fin n → Nucleotide) :
    revCompSeq (revCompSeq x) = x := by
  ext i
  simp

/-- `revCompSeq` is injective. -/
theorem revCompSeq_injective {n : ℕ} : Function.Injective (@revCompSeq n) :=
  Function.LeftInverse.injective revCompSeq_revCompSeq

/-- `compSeq` preserves Hamming distance. -/
@[simp]
theorem hammingDist_compSeq {n : ℕ} (x y : Fin n → Nucleotide) :
    hammingDist (compSeq x) (compSeq y) = hammingDist x y := by
  have hx : compSeq x = fun i ↦ (x i).comp := funext (compSeq_apply x)
  have hy : compSeq y = fun i ↦ (y i).comp := funext (compSeq_apply y)
  rw [hx, hy]
  exact hammingDist_comp (fun _ : Fin n ↦ Nucleotide.comp) (fun _ ↦ Nucleotide.comp_injective)

/-- `reverseSeq` preserves Hamming distance. -/
@[simp]
theorem hammingDist_reverseSeq {n : ℕ} (x y : Fin n → Nucleotide) :
    hammingDist (reverseSeq x) (reverseSeq y) = hammingDist x y := by
  simp only [hammingDist, reverseSeq_apply]
  refine Finset.card_nbij (fun i ↦ i.rev) (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ Fin.rev_injective h)
    (fun j hj ↦ ⟨j.rev, by simpa using hj, Fin.rev_rev j⟩)
  simpa using hi

/-- `revCompSeq` preserves Hamming distance. -/
@[simp]
theorem hammingDist_revCompSeq {n : ℕ} (x y : Fin n → Nucleotide) :
    hammingDist (revCompSeq x) (revCompSeq y) = hammingDist x y := by
  rw [revCompSeq_eq_comp_reverse, revCompSeq_eq_comp_reverse,
    hammingDist_compSeq, hammingDist_reverseSeq]

/-- Reverse minimum distance `d_H^r(C) = min { d_H(x, y^r) : x, y ∈ C, x ≠ y^r }`. -/
noncomputable def revMinDist {n : ℕ} (C : Set (Fin n → Nucleotide)) : ℕ :=
  sInf {d | ∃ x ∈ C, ∃ y ∈ C, x ≠ reverseSeq y ∧ hammingDist x (reverseSeq y) = d}

/-- Definition equation for `revMinDist`. -/
theorem revMinDist_def {n : ℕ} (C : Set (Fin n → Nucleotide)) :
    revMinDist C =
      sInf {d | ∃ x ∈ C, ∃ y ∈ C, x ≠ reverseSeq y ∧ hammingDist x (reverseSeq y) = d} := (rfl)

/-- Reverse-complement constraint for a DNA code `C`: every codeword is at Hamming distance at
least `d_H(C)` from the reverse complement of every codeword in `C`. -/
def SatisfiesRevCompConstraint {n : ℕ} (C : Set (Fin n → Nucleotide)) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, Set.hammingMinDist C ≤ hammingDist x (revCompSeq y)

/-- Characterization of `SatisfiesRevCompConstraint`. -/
theorem satisfiesRevCompConstraint_iff {n : ℕ} {C : Set (Fin n → Nucleotide)} :
    SatisfiesRevCompConstraint C ↔
      ∀ x ∈ C, ∀ y ∈ C, Set.hammingMinDist C ≤ hammingDist x (revCompSeq y) := (Iff.rfl)

end SequenceOps

/-! ### Secondary structures, stems, homopolymers, and NJ free energy -/

section SecondaryStructures

/-- `x` contains two disjoint secondary-complement contiguous subsequences of length `l`, i.e.
subsequences starting at `i` and `j` with `i + l ≤ j` and `j + l ≤ n` such that
`IsSecComp (x (i + t)) (x (j + l - 1 - t))` for all `t < l`. -/
def IsDisjointSecCompSubseq {n : ℕ} (x : Fin n → Nucleotide) (l : ℕ) : Prop :=
  ∃ (i j : ℕ) (hij : i + l ≤ j) (hjn : j + l ≤ n),
    ∀ t (ht : t < l),
      Nucleotide.IsSecComp (x ⟨i + t, by omega⟩) (x ⟨j + l - 1 - t, by omega⟩)

/-- Definition lemma for `IsDisjointSecCompSubseq`. -/
theorem isDisjointSecCompSubseq_def {n : ℕ} (x : Fin n → Nucleotide) (l : ℕ) :
    IsDisjointSecCompSubseq x l ↔
      ∃ (i j : ℕ) (hij : i + l ≤ j) (hjn : j + l ≤ n),
        ∀ t (ht : t < l),
          Nucleotide.IsSecComp (x ⟨i + t, by omega⟩) (x ⟨j + l - 1 - t, by omega⟩) := (Iff.rfl)

/-- Having a disjoint secondary complement of length `l₂` implies having one of length `l₁ ≤ l₂`. -/
theorem isDisjointSecCompSubseq_of_le {n : ℕ} {x : Fin n → Nucleotide} {l₁ l₂ : ℕ}
    (hl : l₁ ≤ l₂) (h : IsDisjointSecCompSubseq x l₂) :
    IsDisjointSecCompSubseq x l₁ := by
  rw [isDisjointSecCompSubseq_def] at h ⊢
  obtain ⟨i, j, hij, hjn, hcomp⟩ := h
  refine ⟨i, j + (l₂ - l₁), by omega, by omega, fun t ht ↦ ?_⟩
  have h1 := hcomp t (by omega)
  have hidx : j + (l₂ - l₁) + l₁ - 1 - t = j + l₂ - 1 - t := by omega
  simpa [hidx] using h1

/-- A valid secondary structure on a sequence `x : Fin n → Nucleotide` is a set of base pairs
`(i, j)` (`i < j`) with negative NJ interaction energy (`IsSecComp`), disjoint endpoints
(a matching), and no crossing pairs (`i₁ < i₂ < j₁ < j₂`). -/
structure ValidSecondaryStructure {n : ℕ} (x : Fin n → Nucleotide) where
  /-- Base pairs forming the secondary structure. -/
  pairs : Finset (Fin n × Fin n)
  /-- Left index strictly precedes right index for every pair. -/
  ordered : ∀ p ∈ pairs, p.1 < p.2
  /-- Every paired nucleotide pair has negative NJ interaction energy. -/
  pairing : ∀ p ∈ pairs, Nucleotide.IsSecComp (x p.1) (x p.2)
  /-- No nucleotide belongs to more than one pair (matching condition). -/
  disjoint : ∀ p ∈ pairs, ∀ q ∈ pairs, p ≠ q →
    p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2
  /-- Non-crossing condition (`¬(i₁ < i₂ < j₁ < j₂)`). -/
  noncrossing : ∀ p ∈ pairs, ∀ q ∈ pairs, ¬ (p.1 < q.1 ∧ q.1 < p.2 ∧ p.2 < q.2)

/-- A valid secondary structure `P` has a stem of length `l` if there exist `l` consecutive
pairs `p : Fin l → Fin n × Fin n` in `P.pairs` with `p (t+1).1 = p t.1 + 1` and consecutive
right coordinates (`p (t+1).2 + 1 = p t.2` or `p t.2 + 1 = p (t+1).2`). -/
def HasStemOfLength {n : ℕ} {x : Fin n → Nucleotide} (P : ValidSecondaryStructure x)
    (l : ℕ) : Prop :=
  ∃ p : Fin l → Fin n × Fin n,
    (∀ t : Fin l, p t ∈ P.pairs) ∧
    (∀ t (ht : t + 1 < l),
      ((p ⟨t + 1, ht⟩).1 : ℕ) = (p ⟨t, Nat.lt_of_succ_lt ht⟩).1 + 1 ∧
      (((p ⟨t + 1, ht⟩).2 : ℕ) + 1 = (p ⟨t, Nat.lt_of_succ_lt ht⟩).2 ∨
       ((p ⟨t, Nat.lt_of_succ_lt ht⟩).2 : ℕ) + 1 = (p ⟨t + 1, ht⟩).2))

/-- Characterization lemma for `HasStemOfLength`. -/
theorem hasStemOfLength_iff {n : ℕ} {x : Fin n → Nucleotide} (P : ValidSecondaryStructure x)
    (l : ℕ) :
    HasStemOfLength P l ↔
      ∃ p : Fin l → Fin n × Fin n,
        (∀ t : Fin l, p t ∈ P.pairs) ∧
        (∀ t (ht : t + 1 < l),
          ((p ⟨t + 1, ht⟩).1 : ℕ) = (p ⟨t, Nat.lt_of_succ_lt ht⟩).1 + 1 ∧
          (((p ⟨t + 1, ht⟩).2 : ℕ) + 1 = (p ⟨t, Nat.lt_of_succ_lt ht⟩).2 ∨
           ((p ⟨t, Nat.lt_of_succ_lt ht⟩).2 : ℕ) + 1 = (p ⟨t + 1, ht⟩).2)) := (Iff.rfl)

/-- Sequence `x` has a secondary structure of stem length at least `l`. -/
def HasSecondaryStructureStem {n : ℕ} (x : Fin n → Nucleotide) (l : ℕ) : Prop :=
  ∃ P : ValidSecondaryStructure x, HasStemOfLength P l

/-- Characterization lemma for `HasSecondaryStructureStem`. -/
theorem hasSecondaryStructureStem_iff {n : ℕ} (x : Fin n → Nucleotide) (l : ℕ) :
    HasSecondaryStructureStem x l ↔
      ∃ P : ValidSecondaryStructure x, HasStemOfLength P l := (Iff.rfl)

/-- Sequence `x` has a homopolymer run of length `l` (at least `l` consecutive identical
nucleotides). -/
def HasHomopolymerRun {n : ℕ} (x : Fin n → Nucleotide) (l : ℕ) : Prop :=
  ∃ (i : ℕ) (hin : i + l ≤ n), ∀ t (ht : t < l), x ⟨i + t, by omega⟩ = x ⟨i, by omega⟩

/-- Definition lemma for `HasHomopolymerRun`. -/
theorem hasHomopolymerRun_def {n : ℕ} (x : Fin n → Nucleotide) (l : ℕ) :
    HasHomopolymerRun x l ↔
      ∃ (i : ℕ) (hin : i + l ≤ n), ∀ t (ht : t < l), x ⟨i + t, by omega⟩ = x ⟨i, by omega⟩ :=
  (Iff.rfl)

/-- Half-open `[a, b)` Nussinov–Jacobson minimum free energy `nussinovEnergy0 x a b` for
subsequence `x[a .. b-1]`: returns `0` when `b ≤ a + 2` (covering `E_{l,l} = E_{l-1,l} = 0`),
and otherwise `min (E(a+1, b-1) + μ(x[a], x[b-1]), min_{a < k < b} (E(a, k) + E(k, b)))`. -/
def nussinovEnergy0 {N : ℕ} (x : Fin N → Nucleotide) (a b : ℕ) : ℤ :=
  if h : b ≤ a + 2 ∨ ¬ b ≤ N then 0
  else
    let pairVal : ℤ :=
      nussinovEnergy0 x (a + 1) (b - 1) +
        (x ⟨a, by omega⟩).interactionEnergy (x ⟨b - 1, by omega⟩)
    (Finset.Ico (a + 1) b).attach.fold min pairVal fun ⟨k, hk⟩ ↦
      have hk1 : a + 1 ≤ k := (Finset.mem_Ico.mp hk).1
      have hk2 : k < b := (Finset.mem_Ico.mp hk).2
      nussinovEnergy0 x a k + nussinovEnergy0 x k b
termination_by b - a
decreasing_by
  · omega
  · omega
  · omega

/-- Unfolding equation for `nussinovEnergy0` when `a + 2 < b` and `b ≤ N`. -/
theorem nussinovEnergy0_eq {N : ℕ} (x : Fin N → Nucleotide) {a b : ℕ}
    (hab : a + 2 < b) (hb : b ≤ N) :
    nussinovEnergy0 x a b =
      (Finset.Ico (a + 1) b).attach.fold min
        (nussinovEnergy0 x (a + 1) (b - 1) +
          (x ⟨a, by omega⟩).interactionEnergy (x ⟨b - 1, by omega⟩))
        (fun ⟨k, _⟩ ↦ nussinovEnergy0 x a k + nussinovEnergy0 x k b) := by
  conv_lhs => rw [nussinovEnergy0]
  split_ifs with h
  · exfalso
    omega
  · rfl

/-- Base-case equation for `nussinovEnergy0` when `b ≤ a + 2` or `N < b`. -/
theorem nussinovEnergy0_eq_zero {N : ℕ} (x : Fin N → Nucleotide) {a b : ℕ}
    (h : b ≤ a + 2 ∨ ¬ b ≤ N) :
    nussinovEnergy0 x a b = 0 := by
  conv_lhs => rw [nussinovEnergy0]
  split_ifs
  rfl

/-- 1-indexed Nussinov–Jacobson minimum free energy `E_{i, j}` for `1 ≤ i ≤ j ≤ N`. -/
def nussinovEnergy {N : ℕ} (x : Fin N → Nucleotide) (i j : ℕ) : ℤ :=
  if 1 ≤ i ∧ i ≤ j ∧ j ≤ N then nussinovEnergy0 x (i - 1) j else 0

/-- Definition equation relating `nussinovEnergy` to `nussinovEnergy0`. -/
theorem nussinovEnergy_def {N : ℕ} (x : Fin N → Nucleotide) (i j : ℕ) :
    nussinovEnergy x i j =
      if 1 ≤ i ∧ i ≤ j ∧ j ≤ N then nussinovEnergy0 x (i - 1) j else 0 := (rfl)

/-- When `1 ≤ N`, `nussinovEnergy x 1 N = nussinovEnergy0 x 0 N`. -/
@[simp]
theorem nussinovEnergy_one {N : ℕ} (hN : 1 ≤ N) (x : Fin N → Nucleotide) :
    nussinovEnergy x 1 N = nussinovEnergy0 x 0 N := by
  simp [nussinovEnergy_def, hN]

end SecondaryStructures

/-! ### Base alphabet `S`, bijection `phi0`, and `φ`-metric on `ZMod 11` -/

section BaseAlphabet

/-- Explicit nucleotide triple constructor for `Fin 3 → Nucleotide`. -/
@[expose] def mkTriplet (a b c : Nucleotide) : Fin 3 → Nucleotide
  | 0 => a
  | 1 => b
  | 2 => c

@[simp] theorem mkTriplet_zero (a b c : Nucleotide) : mkTriplet a b c 0 = a := rfl
@[simp] theorem mkTriplet_one (a b c : Nucleotide) : mkTriplet a b c 1 = b := rfl
@[simp] theorem mkTriplet_two (a b c : Nucleotide) : mkTriplet a b c 2 = c := rfl

/-- The explicit bijection `φ₀ : ZMod 11 → Fin 3 → Nucleotide` mapping `0..10` to the 11
length-3 DNA triplets of `S`. -/
@[expose] def phi0 (x : ZMod 11) : Fin 3 → Nucleotide :=
  match x.val with
  | 0 => mkTriplet .C .C .C
  | 1 => mkTriplet .C .C .A
  | 2 => mkTriplet .C .A .C
  | 3 => mkTriplet .C .A .A
  | 4 => mkTriplet .A .C .C
  | 5 => mkTriplet .A .C .A
  | 6 => mkTriplet .A .A .C
  | 7 => mkTriplet .A .A .A
  | 8 => mkTriplet .T .C .C
  | 9 => mkTriplet .C .T .C
  | _ => mkTriplet .T .C .A

@[simp] theorem phi0_zero : phi0 0 = mkTriplet .C .C .C := rfl
@[simp] theorem phi0_one : phi0 1 = mkTriplet .C .C .A := rfl
@[simp] theorem phi0_two : phi0 2 = mkTriplet .C .A .C := rfl
@[simp] theorem phi0_three : phi0 3 = mkTriplet .C .A .A := rfl
@[simp] theorem phi0_four : phi0 4 = mkTriplet .A .C .C := rfl
@[simp] theorem phi0_five : phi0 5 = mkTriplet .A .C .A := rfl
@[simp] theorem phi0_six : phi0 6 = mkTriplet .A .A .C := rfl
@[simp] theorem phi0_seven : phi0 7 = mkTriplet .A .A .A := rfl
@[simp] theorem phi0_eight : phi0 8 = mkTriplet .T .C .C := rfl
@[simp] theorem phi0_nine : phi0 9 = mkTriplet .C .T .C := rfl
@[simp] theorem phi0_ten : phi0 10 = mkTriplet .T .C .A := rfl

/-- `phi0` is injective on `ZMod 11`. -/
theorem phi0_injective : Function.Injective phi0 := by
  intro x y h
  fin_cases x <;> fin_cases y <;> first | rfl | exact absurd h (by decide)

/-- The 11-element length-3 DNA base alphabet `S = φ₀(ZMod 11)`. -/
def S : Finset (Fin 3 → Nucleotide) :=
  Finset.univ.image phi0

/-- `w ∈ S` iff `w` is in the image of `phi0`. -/
@[simp]
theorem mem_S_iff {w : Fin 3 → Nucleotide} : w ∈ S ↔ ∃ x : ZMod 11, phi0 x = w := by
  rw [S, Finset.mem_image]
  simp

/-- `S` has cardinality `11`. -/
@[simp]
theorem card_S : S.card = 11 := by
  rw [S, Finset.card_image_of_injective _ phi0_injective, Finset.card_univ, ZMod.card]

/-- Equivalence splitting a length-`3n` sequence into `n` blocks of length `3`. -/
def blockEquiv (n : ℕ) : (Fin n → Fin 3 → Nucleotide) ≃ (Fin (3 * n) → Nucleotide) where
  toFun f k := f ⟨k.1 / 3, Nat.div_lt_of_lt_mul (by omega)⟩ ⟨k.1 % 3, Nat.mod_lt _ (by omega)⟩
  invFun x i j := x ⟨3 * i.1 + j.1, by omega⟩
  left_inv f := by
    ext i j
    have h1 : (3 * i.1 + j.1) / 3 = i.1 := by omega
    have h2 : (3 * i.1 + j.1) % 3 = j.1 := by omega
    simp [h1, h2]
  right_inv x := by
    ext k
    have h : 3 * (k.1 / 3) + k.1 % 3 = k.1 := by omega
    simp [h]

@[simp]
theorem blockEquiv_apply {n : ℕ} (f : Fin n → Fin 3 → Nucleotide) (i : Fin n) (j : Fin 3) :
    blockEquiv n f ⟨3 * i.1 + j.1, by omega⟩ = f i j := by
  have h1 : (3 * i.1 + j.1) / 3 = i.1 := by omega
  have h2 : (3 * i.1 + j.1) % 3 = j.1 := by omega
  simp [blockEquiv, h1, h2]

/-- Direct coordinate evaluation of `blockEquiv` at any `k : Fin (3 * n)`. -/
theorem blockEquiv_apply_fin {n : ℕ} (f : Fin n → Fin 3 → Nucleotide) (k : Fin (3 * n)) :
    blockEquiv n f k =
      f ⟨k.1 / 3, Nat.div_lt_of_lt_mul (by omega)⟩ ⟨k.1 % 3, Nat.mod_lt _ (by omega)⟩ := (rfl)

@[simp]
theorem blockEquiv_symm_apply {n : ℕ} (x : Fin (3 * n) → Nucleotide) (i : Fin n) (j : Fin 3) :
    (blockEquiv n).symm x i j = x ⟨3 * i.1 + j.1, by omega⟩ := (rfl)

/-- The set `S^n ⊆ S_{DNA}^{3n}` of `3n`-length DNA sequences obtained by concatenating `n` blocks
from `S`. -/
def SCode (n : ℕ) : Set (Fin (3 * n) → Nucleotide) :=
  {x | ∀ i : Fin n, (blockEquiv n).symm x i ∈ S}

@[simp]
theorem mem_SCode_iff {n : ℕ} {x : Fin (3 * n) → Nucleotide} :
    x ∈ SCode n ↔ ∀ i : Fin n, (blockEquiv n).symm x i ∈ S := (Iff.rfl)

/-- Blockwise encoding map `φ : ZMod 11^n → S_{DNA}^{3n}`. -/
def phi {n : ℕ} (x : Fin n → ZMod 11) : Fin (3 * n) → Nucleotide :=
  blockEquiv n (fun i ↦ phi0 (x i))

/-- Definition lemma for `phi`. -/
theorem phi_def {n : ℕ} (x : Fin n → ZMod 11) :
    phi x = blockEquiv n (fun i ↦ phi0 (x i)) := (rfl)

@[simp]
theorem blockEquiv_symm_phi {n : ℕ} (x : Fin n → ZMod 11) :
    (blockEquiv n).symm (phi x) = fun i ↦ phi0 (x i) := by
  rw [phi_def, Equiv.symm_apply_apply]

@[simp]
theorem phi_apply_block {n : ℕ} (x : Fin n → ZMod 11) (i : Fin n) (j : Fin 3) :
    phi x ⟨3 * i.1 + j.1, by omega⟩ = phi0 (x i) j := by
  rw [phi_def, blockEquiv_apply]

/-- Direct coordinate evaluation of `phi` at any `k : Fin (3 * n)`. -/
theorem phi_apply_fin {n : ℕ} (x : Fin n → ZMod 11) (k : Fin (3 * n)) :
    phi x k =
      phi0 (x ⟨k.1 / 3, Nat.div_lt_of_lt_mul (by omega)⟩) ⟨k.1 % 3, Nat.mod_lt _ (by omega)⟩ :=
  (rfl)

/-- Every image `phi x` belongs to `S^n`. -/
theorem phi_mem_SCode {n : ℕ} (x : Fin n → ZMod 11) : phi x ∈ SCode n := by
  rw [mem_SCode_iff]
  intro i
  simp

/-- `phi` is injective on `Fin n → ZMod 11`. -/
theorem phi_injective {n : ℕ} : Function.Injective (@phi n) := by
  intro x y h
  ext i
  have h1 := congr_arg (fun z ↦ (blockEquiv n).symm z i) h
  simp only [blockEquiv_symm_phi] at h1
  exact phi0_injective h1

/-- Induced symbol distance `d(x, y) = d_H(φ₀(x), φ₀(y))` on `ZMod 11`. -/
def phiCoordDist (x y : ZMod 11) : ℕ :=
  hammingDist (phi0 x) (phi0 y)

/-- Definition lemma for `phiCoordDist`. -/
theorem phiCoordDist_def (x y : ZMod 11) :
    phiCoordDist x y = hammingDist (phi0 x) (phi0 y) := (rfl)

/-- Induced distance `d(x, y) = ∑ i, d(x_i, y_i)` on `Fin n → ZMod 11`. -/
def phiDist {n : ℕ} (x y : Fin n → ZMod 11) : ℕ :=
  ∑ i : Fin n, phiCoordDist (x i) (y i)

/-- Definition lemma for `phiDist`. -/
theorem phiDist_def {n : ℕ} (x y : Fin n → ZMod 11) :
    phiDist x y = ∑ i : Fin n, phiCoordDist (x i) (y i) := (rfl)

/-- Minimum `φ`-metric distance of a code `C ⊆ Fin n → ZMod 11`. -/
noncomputable def phiMinDist {n : ℕ} (C : Set (Fin n → ZMod 11)) : ℕ :=
  sInf {d | ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ phiDist x y = d}

/-- Definition lemma for `phiMinDist`. -/
theorem phiMinDist_def {n : ℕ} (C : Set (Fin n → ZMod 11)) :
    phiMinDist C = sInf {d | ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ phiDist x y = d} := (rfl)

end BaseAlphabet

/-! ### Homopolymer deletion map `f` and variants -/

section HomopolymerMap

/-- Leftmost index `a ≤ k` of the maximal constant-nucleotide run containing `k` in `y`. -/
noncomputable def runStart {N : ℕ} (y : Fin N → Nucleotide) (k : ℕ) : ℕ :=
  if hk : k < N then
    Nat.find (p := fun a ↦ a ≤ k ∧ ∀ m, a ≤ m → m ≤ k →
      ∃ hm : m < N, y ⟨m, hm⟩ = y ⟨k, hk⟩)
      ⟨k, le_rfl, fun m hm1 hm2 ↦ ⟨by omega, by
        have hmk : m = k := by omega
        subst hmk
        rfl⟩⟩
  else k

/-- One-past-the-rightmost index `b > k` of the maximal constant-nucleotide run containing `k`. -/
noncomputable def runEnd {N : ℕ} (y : Fin N → Nucleotide) (k : ℕ) : ℕ :=
  if hk : k < N then
    Nat.find (p := fun b ↦ k < b ∧ b ≤ N ∧ (b = N ∨ ∃ hb : b < N, y ⟨b, hb⟩ ≠ y ⟨k, hk⟩))
      ⟨N, hk, le_rfl, Or.inl rfl⟩
  else k

/-- Length of the maximal homopolymer run containing index `k` in `y`. -/
noncomputable def maxRunLenAt {N : ℕ} (y : Fin N → Nucleotide) (k : ℕ) : ℕ :=
  runEnd y k - runStart y k

/-- Definition equation for `maxRunLenAt`. -/
theorem maxRunLenAt_def {N : ℕ} (y : Fin N → Nucleotide) (k : ℕ) :
    maxRunLenAt y k = runEnd y k - runStart y k := (rfl)

/-- Specification of `runStart y k`. -/
theorem runStart_spec {N : ℕ} (y : Fin N → Nucleotide) {k : ℕ} (hk : k < N) :
    runStart y k ≤ k ∧
      (∀ m, runStart y k ≤ m → m ≤ k → ∃ hm : m < N, y ⟨m, hm⟩ = y ⟨k, hk⟩) ∧
      (runStart y k = 0 ∨ ∃ hp : runStart y k - 1 < N,
        y ⟨runStart y k - 1, hp⟩ ≠ y ⟨k, hk⟩) := by
  classical
  let P : ℕ → Prop := fun a ↦ a ≤ k ∧ ∀ m, a ≤ m → m ≤ k →
    ∃ hm : m < N, y ⟨m, hm⟩ = y ⟨k, hk⟩
  have hex : ∃ a, P a := ⟨k, le_rfl, fun m hm1 hm2 ↦ ⟨by omega, by
    have hmk : m = k := by omega
    subst hmk
    rfl⟩⟩
  have hspec := Nat.find_spec hex
  have hrun : runStart y k = Nat.find hex := by
    rw [runStart]
    split_ifs
    rfl
  rw [hrun]
  refine ⟨hspec.1, hspec.2, ?_⟩
  by_cases ha0 : Nat.find hex = 0
  · exact Or.inl ha0
  · right
    have hmin := Nat.find_min hex (Nat.sub_lt (Nat.pos_of_ne_zero ha0) Nat.one_pos)
    refine ⟨by omega, ?_⟩
    intro heq
    apply hmin
    refine ⟨by omega, fun m hm1 hm2 ↦ ?_⟩
    by_cases hm : m = Nat.find hex - 1
    · refine ⟨by omega, ?_⟩
      subst hm
      exact heq
    · exact hspec.2 m (by omega) hm2

/-- Specification of `runEnd y k`. -/
theorem runEnd_spec {N : ℕ} (y : Fin N → Nucleotide) {k : ℕ} (hk : k < N) :
    k < runEnd y k ∧ runEnd y k ≤ N ∧
      (runEnd y k = N ∨ ∃ hb : runEnd y k < N, y ⟨runEnd y k, hb⟩ ≠ y ⟨k, hk⟩) ∧
      (∀ m, k ≤ m → m < runEnd y k → ∃ hm : m < N, y ⟨m, hm⟩ = y ⟨k, hk⟩) := by
  classical
  let Q : ℕ → Prop := fun b ↦ k < b ∧ b ≤ N ∧
    (b = N ∨ ∃ hb : b < N, y ⟨b, hb⟩ ≠ y ⟨k, hk⟩)
  have hex : ∃ b, Q b := ⟨N, hk, le_rfl, Or.inl rfl⟩
  have hspec := Nat.find_spec hex
  have hrun : runEnd y k = Nat.find hex := by
    rw [runEnd]
    split_ifs
    rfl
  rw [hrun]
  refine ⟨hspec.1, hspec.2.1, hspec.2.2, fun m hm1 hm2 ↦ ?_⟩
  refine ⟨by omega, ?_⟩
  by_contra hne
  have hmin := Nat.find_min hex hm2
  apply hmin
  refine ⟨?_, by omega, Or.inr ⟨by omega, hne⟩⟩
  by_cases hmk : m = k
  · subst hmk
    exact absurd rfl hne
  · omega

/-- Every index in `[runStart y k, runEnd y k)` has the same nucleotide as `y ⟨k, hk⟩`. -/
theorem eq_of_mem_run {N : ℕ} (y : Fin N → Nucleotide) {k m : ℕ} (hk : k < N)
    (hm1 : runStart y k ≤ m) (hm2 : m < runEnd y k) :
    ∃ hm : m < N, y ⟨m, hm⟩ = y ⟨k, hk⟩ := by
  have hs := runStart_spec y hk
  have he := runEnd_spec y hk
  by_cases hmk : m ≤ k
  · exact hs.2.1 m hm1 hmk
  · exact he.2.2.2 m (by omega) hm2

/-- Maximally contiguous indices in the same run share the same `runStart`. -/
theorem runStart_eq_of_mem_run {N : ℕ} (y : Fin N → Nucleotide) {k m : ℕ} (hk : k < N)
    (hm1 : runStart y k ≤ m) (hm2 : m < runEnd y k) :
    runStart y m = runStart y k := by
  have ⟨hmN, hym⟩ := eq_of_mem_run y hk hm1 hm2
  have hsm := runStart_spec y hmN
  have hsk := runStart_spec y hk
  apply le_antisymm
  · by_contra hlt
    have h1 : runStart y k < runStart y m := by omega
    rcases hsm.2.2 with h0 | ⟨hp, hneq⟩
    · omega
    · obtain ⟨hp', hyeq⟩ := eq_of_mem_run y hk (m := runStart y m - 1) (by omega) (by omega)
      have hfin : (⟨runStart y m - 1, hp⟩ : Fin N) = ⟨runStart y m - 1, hp'⟩ := rfl
      rw [hfin] at hneq
      exact hneq (hyeq.trans hym.symm)
  · by_contra hlt
    have h1 : runStart y m < runStart y k := by omega
    rcases hsk.2.2 with h0 | ⟨hp, hneq⟩
    · omega
    · by_cases hle : runStart y k - 1 ≤ m
      · obtain ⟨hp', hyeq⟩ := hsm.2.1 (runStart y k - 1) (by omega) hle
        have hfin : (⟨runStart y k - 1, hp⟩ : Fin N) = ⟨runStart y k - 1, hp'⟩ := rfl
        rw [hfin] at hneq
        exact hneq (hyeq.trans hym)
      · obtain ⟨hp', hyeq⟩ := eq_of_mem_run y hk (m := runStart y k - 1) (by omega) (by omega)
        have hfin : (⟨runStart y k - 1, hp⟩ : Fin N) = ⟨runStart y k - 1, hp'⟩ := rfl
        rw [hfin] at hneq
        exact hneq hyeq

/-- Maximally contiguous indices in the same run share the same `runEnd`. -/
theorem runEnd_eq_of_mem_run {N : ℕ} (y : Fin N → Nucleotide) {k m : ℕ} (hk : k < N)
    (hm1 : runStart y k ≤ m) (hm2 : m < runEnd y k) :
    runEnd y m = runEnd y k := by
  have ⟨hmN, hym⟩ := eq_of_mem_run y hk hm1 hm2
  have hem := runEnd_spec y hmN
  have hek := runEnd_spec y hk
  apply le_antisymm
  · by_contra hlt
    have h1 : runEnd y k < runEnd y m := by omega
    rcases hek.2.2.1 with hN | ⟨hb, hneq⟩
    · omega
    · have hle : m ≤ runEnd y k := by omega
      obtain ⟨hb', hyeq⟩ := hem.2.2.2 (runEnd y k) hle h1
      have hfin : (⟨runEnd y k, hb⟩ : Fin N) = ⟨runEnd y k, hb'⟩ := rfl
      rw [hfin] at hneq
      exact hneq (hyeq.trans hym)
  · by_contra hlt
    have h1 : runEnd y m < runEnd y k := by omega
    rcases hem.2.2.1 with hN | ⟨hb, hneq⟩
    · omega
    · obtain ⟨hb', hyeq⟩ := eq_of_mem_run y hk (m := runEnd y m) (by omega) h1
      have hfin : (⟨runEnd y m, hb⟩ : Fin N) = ⟨runEnd y m, hb'⟩ := rfl
      rw [hfin] at hneq
      exact hneq (hyeq.trans hym.symm)

/-- Explicit evaluation lemma for `runStart`, `runEnd`, and `maxRunLenAt` on an identified
maximal constant interval `[a, b)`. -/
theorem run_bounds_eq {N : ℕ} (y : Fin N → Nucleotide) {a b k : ℕ}
    (ha : a ≤ k) (hb : k < b) (hbN : b ≤ N)
    (hconst : ∀ m (hm : m < N), a ≤ m → m < b → y ⟨m, hm⟩ = y ⟨k, by omega⟩)
    (hleft : a = 0 ∨ ∃ ha' : a - 1 < N, y ⟨a - 1, ha'⟩ ≠ y ⟨k, by omega⟩)
    (hright : b = N ∨ ∃ hb' : b < N, y ⟨b, hb'⟩ ≠ y ⟨k, by omega⟩) :
    runStart y k = a ∧ runEnd y k = b ∧ maxRunLenAt y k = b - a := by
  have hk : k < N := by omega
  have hsk := runStart_spec y hk
  have hek := runEnd_spec y hk
  have hs_eq : runStart y k = a := by
    apply le_antisymm
    · by_contra hlt
      have h1 : a < runStart y k := by omega
      rcases hsk.2.2 with h0 | ⟨hp, hneq⟩
      · omega
      · exact hneq (hconst (runStart y k - 1) hp (by omega) (by omega))
    · by_contra hlt
      have h1 : runStart y k < a := by omega
      rcases hleft with rfl | ⟨ha', hneq⟩
      · omega
      · obtain ⟨ha'', heq⟩ := hsk.2.1 (a - 1) (by omega) (by omega)
        have hfin : (⟨a - 1, ha'⟩ : Fin N) = ⟨a - 1, ha''⟩ := rfl
        rw [hfin] at hneq
        exact hneq heq
  have he_eq : runEnd y k = b := by
    apply le_antisymm
    · by_contra hlt
      have h1 : b < runEnd y k := by omega
      rcases hright with hN | ⟨hb', hneq⟩
      · omega
      · obtain ⟨hb'', heq⟩ := hek.2.2.2 b (by omega) h1
        have hfin : (⟨b, hb'⟩ : Fin N) = ⟨b, hb''⟩ := rfl
        rw [hfin] at hneq
        exact hneq heq
    · by_contra hlt
      have h1 : runEnd y k < b := by omega
      rcases hek.2.2.1 with hN | ⟨hb', hneq⟩
      · omega
      · exact hneq (hconst (runEnd y k) hb' (by omega) h1)
  refine ⟨hs_eq, he_eq, ?_⟩
  rw [maxRunLenAt, hs_eq, he_eq]

/-- The canonical homopolymer deletion map `f : S_{DNA}^N → S_{DNA}^N` from Section 3.2:
within any maximal homopolymer run of length `≥ 4`, flip nucleotides at doubly-even 1-indexed
positions `(k + 1) % 4 = 0` to `T`. -/
noncomputable def homopolymerDelete {N : ℕ} (y : Fin N → Nucleotide) : Fin N → Nucleotide :=
  fun k ↦ if 4 ≤ maxRunLenAt y k ∧ (k.1 + 1) % 4 = 0 then .T else y k

/-- Pointwise evaluation of `homopolymerDelete`. -/
@[simp]
theorem homopolymerDelete_apply {N : ℕ} (y : Fin N → Nucleotide) (k : Fin N) :
    homopolymerDelete y k =
      if 4 ≤ maxRunLenAt y k ∧ (k.1 + 1) % 4 = 0 then .T else y k := (rfl)

/-- Predicate satisfied by all four natural interpretations of the Section 3.2 definition of `f`:
threshold `l ≥ 4` or `l ≥ 5`, and global doubly-even indexing `(k + 1) % 4 = 0` or run-relative
doubly-even indexing `(k - runStart y k + 1) % 4 = 0`. -/
def IsHomopolymerDeletionVariant
    (f : ∀ {N : ℕ}, (Fin N → Nucleotide) → (Fin N → Nucleotide)) : Prop :=
  ∃ (thresh : ℕ) (isGlobal : Bool),
    (thresh = 4 ∨ thresh = 5) ∧
    ∀ {N : ℕ} (y : Fin N → Nucleotide) (k : Fin N),
      f y k =
        if thresh ≤ maxRunLenAt y k ∧
            ((if isGlobal then k.1 + 1 else k.1 - runStart y k + 1) % 4 = 0)
        then .T else y k

/-- Characterization lemma for `IsHomopolymerDeletionVariant`. -/
theorem isHomopolymerDeletionVariant_iff
    (f : ∀ {N : ℕ}, (Fin N → Nucleotide) → (Fin N → Nucleotide)) :
    IsHomopolymerDeletionVariant (@f) ↔
      ∃ (thresh : ℕ) (isGlobal : Bool),
        (thresh = 4 ∨ thresh = 5) ∧
        ∀ {N : ℕ} (y : Fin N → Nucleotide) (k : Fin N),
          f y k =
            if thresh ≤ maxRunLenAt y k ∧
                ((if isGlobal then k.1 + 1 else k.1 - runStart y k + 1) % 4 = 0)
            then .T else y k := (Iff.rfl)

/-- The canonical `homopolymerDelete` satisfies `IsHomopolymerDeletionVariant`. -/
theorem homopolymerDelete_isVariant :
    IsHomopolymerDeletionVariant (@homopolymerDelete) := by
  refine ⟨4, true, Or.inl rfl, fun y k ↦ by simp⟩

end HomopolymerMap

end Papers.arxiv_2211_16096
