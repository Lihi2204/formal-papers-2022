module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Ellis, Thotsaporn Aek Thanatipanonda,
   "The Arithmetic-Periodicity of \textsc{cut} for $\mathcal{C}=\{1,2c\}$", arXiv:2203.02457v1,
   https://arxiv.org/abs/2203.02457. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ImpartialGame.Grundy
public import Mathlib.Data.List.GetD
public import Mathlib.Data.Multiset.Fold
public import Mathlib.Order.Interval.Finset.Nat

import Batteries.Data.Nat.Bitwise.Lemmas
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Data.Nat.Bitwise

/-!
# The Partition Game `CUT`, Sprague–Grundy Digraph Bridge, and Target Nim-Sequence

This module formalizes the foundational definitions, game-digraph realization, power-of-two saltus
option decomposition, target arithmetic-periodic nim-sequence, row/parity observations, nim-sets,
entering/exiting partitions, partition floor/ceiling operations, and remainder-compression map for
the normal-play impartial partition game $\mathrm{CUT}$ with cut-set
$\mathcal{C} \subseteq \mathbb{N}$ under standard Lean axioms.

## Main declarations

- **Partitions, options, and single-pile nim-sequence**:
  `IsPartitionOf`, `IsCutOption`, `cutOptions`, `cutGrundy`, `optionNimVal`,
  `finite_image_optionNimVal`, `cutGrundy_eq_mex`, `cutGrundy_eq_iff`.
- **Multi-pile game digraph and Sprague–Grundy bridge**:
  `cutDigraph`, `cutDigraph_wellFounded_flip`, `cutDigraph_isOutLocallyFinite`,
  `grundy_cutDigraph_eq`, `grundy_cutDigraph_singleton`,
  `isPPosition_singleton_iff_cutGrundy_eq_zero`, `isNPosition_singleton_iff_cutGrundy_pos`.
- **Arithmetic-periodicity and power-of-two saltus decomposition**:
  `IsArithPeriodicWith`, `IsArithPeriodic`, `mul_two_pow_add_xor`,
  `optionNimVal_zipWith_mul_add_eq`, `optionNimVal_eq_iff_of_arithPeriodic_le`,
  `optionNimVal_eq_iff_of_arithPeriodic`.
- **Target nim-sequence, row evaluations, observations, and nim-sets**:
  `firstPeriodList`, `targetNimSeq`, `isArithPeriodicWith_targetNimSeq`,
  `targetNimSeq_succ_eq_xor_one`, `targetNimSeq_two_mul_xor_twelve_mul`,
  `targetNimSeq_four_mul_xor_ten_mul`, `targetNimSeq_six_mul_xor_eight_mul`,
  `targetNimSeq_ob3_1`, `targetNimSeq_ob3_2`, `targetNimSeq_ob3_3`, `targetNimSeq_ob3_4`,
  `nimSet`, `cutGrundy_eq_mex_iUnion_nimSet`, `cutGrundy_pair_eq_mex`.
- **Entering/exiting partitions, floor/ceiling equivalence, and $\phi_p$ correspondence**:
  `IsInnumber`, `IsOutnumber`, `IsEnteringPartition`, `IsExitingPartition`,
  `IsIntermediatePartition`, `inFloor`, `outCeil`, `inFloor_spec`, `outCeil_spec`,
  `partFloor`, `partCeil`, `PartEquiv`, `partEquiv_equivalence`, `remMap`, `phiMap`,
  `phiMap_mul_add`.

## Source correspondence

- `main.tex` (`arXiv:2203.02457v1`):
  - Section 1, Definition 1 & Definition 2, Sprague–Grundy
    recurrence and multi-pile normal-play $\mathrm{CUT}$ game: `IsPartitionOf`, `IsCutOption`,
    `cutOptions`, `cutGrundy`, `optionNimVal`, `cutDigraph`, `grundy_cutDigraph_eq`.
  - Section 2, arithmetic-periodicity, Theorem 3 ( target sequence), and
    Proposition 4: `IsArithPeriodicWith`, `IsArithPeriodic`,
    `firstPeriodList`, `targetNimSeq`, `optionNimVal_zipWith_mul_add_eq`,
    `optionNimVal_eq_iff_of_arithPeriodic_le`, `optionNimVal_eq_iff_of_arithPeriodic`.
  - Section 3, Table 2, Observations `(ob1)`–`(ob3.4)`
    (, , –), and Definition 5: `targetNimSeq_row0`–`targetNimSeq_row5`,
    `targetNimSeq_succ_eq_xor_one`, `targetNimSeq_two_mul_xor_twelve_mul`,
    `targetNimSeq_four_mul_xor_ten_mul`, `targetNimSeq_six_mul_xor_eight_mul`,
    `targetNimSeq_ob3_1`–`targetNimSeq_ob3_4`, `nimSet`, `cutGrundy_eq_mex_iUnion_nimSet`,
    `cutGrundy_pair_eq_mex`.
  - Section 4, Definition 6 and Definition 8:
    `IsInnumber`, `IsOutnumber`, `IsEnteringPartition`, `IsExitingPartition`,
    `IsIntermediatePartition`, `inFloor`, `outCeil`, `partFloor`, `partCeil`, `PartEquiv`.
  - Section 5, Definition 14: `remMap`, `phiMap`, `phiMap_mul_add`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2203_02457

/-! ### 1. Partitions, Cut Options, and Single-Pile Nim-Sequence -/

/-- `IsPartitionOf O n p` states that the list `O` of positive pile sizes has length `p`, positive
parts (`1 ≤ h` for every `h ∈ O`), and total sum `n`. -/
def IsPartitionOf (O : List ℕ) (n p : ℕ) : Prop :=
  O.length = p ∧ (∀ h ∈ O, 1 ≤ h) ∧ O.sum = n

/-- Definitional unfolding of `IsPartitionOf`. -/
lemma isPartitionOf_def (O : List ℕ) (n p : ℕ) :
    IsPartitionOf O n p = (O.length = p ∧ (∀ h ∈ O, 1 ≤ h) ∧ O.sum = n) := rfl

/-- Characterization of `IsPartitionOf` by length, positivity of parts, and sum. -/
@[simp, grind =]
theorem isPartitionOf_iff {O : List ℕ} {n p : ℕ} :
    IsPartitionOf O n p ↔ O.length = p ∧ (∀ h ∈ O, 1 ≤ h) ∧ O.sum = n := .rfl

/-- The number of parts in a `p`-part partition of `n` is `p`. -/
theorem IsPartitionOf.length_eq {O : List ℕ} {n p : ℕ} (hO : IsPartitionOf O n p) :
    O.length = p := hO.1

/-- Every part in a partition of `n` is at least `1`. -/
theorem IsPartitionOf.one_le {O : List ℕ} {n p h : ℕ} (hO : IsPartitionOf O n p) (hh : h ∈ O) :
    1 ≤ h := hO.2.1 h hh

/-- The sum of the parts in a partition of `n` equals `n`. -/
theorem IsPartitionOf.sum_eq {O : List ℕ} {n p : ℕ} (hO : IsPartitionOf O n p) :
    O.sum = n := hO.2.2

private lemma list_length_le_sum_of_one_le : ∀ {L : List ℕ}, (∀ x ∈ L, 1 ≤ x) → L.length ≤ L.sum
  | [], _ => Nat.zero_le _
  | a :: L, h => by
    simp only [List.length_cons, List.sum_cons]
    have ha := h a List.mem_cons_self
    have hL := list_length_le_sum_of_one_le (fun x hx ↦ h x (List.mem_cons_of_mem a hx))
    omega

/-- In any `p`-part positive partition of `n`, `p ≤ n`. -/
theorem IsPartitionOf.le_sum {O : List ℕ} {n p : ℕ} (hO : IsPartitionOf O n p) : p ≤ n := by
  rw [← hO.length_eq, ← hO.sum_eq]; exact list_length_le_sum_of_one_le hO.2.1

/-- A partition into `p ≥ 1` parts is nonempty. -/
theorem IsPartitionOf.ne_nil {O : List ℕ} {n p : ℕ} (hO : IsPartitionOf O n p) (hp : 1 ≤ p) :
    O ≠ [] := by
  rintro rfl; have hlen := hO.length_eq; simp at hlen; omega

/-- Every part `h` of a `p`-part partition of `n` satisfies `h + (p - 1) ≤ n`. -/
theorem IsPartitionOf.le_of_mem {O : List ℕ} {n p h : ℕ} (hO : IsPartitionOf O n p)
    (hh : h ∈ O) : h + (p - 1) ≤ n := by
  obtain ⟨L₁, L₂, rfl⟩ := List.append_of_mem hh
  have hlen := hO.length_eq
  have hsum := hO.sum_eq
  simp only [List.length_append, List.length_cons] at hlen
  simp only [List.sum_append, List.sum_cons] at hsum
  have h1 := list_length_le_sum_of_one_le (fun x hx ↦ hO.one_le (List.mem_append_left _ hx))
  have h2 := list_length_le_sum_of_one_le
    (fun x hx ↦ hO.one_le (List.mem_append_right _ (List.mem_cons_of_mem h hx)))
  omega

/-- Every part `h` of a partition of `n` into `p ≥ 2` parts is strictly smaller than `n`. -/
theorem IsPartitionOf.lt_of_mem {O : List ℕ} {n p h : ℕ} (hO : IsPartitionOf O n p) (hp : 2 ≤ p)
    (hh : h ∈ O) : h < n := by
  have hle := hO.le_of_mem hh; omega

/-- `IsPartitionOf` is invariant under list permutations. -/
theorem IsPartitionOf.perm {O₁ O₂ : List ℕ} {n p : ℕ} (hp : O₁.Perm O₂) :
    IsPartitionOf O₁ n p ↔ IsPartitionOf O₂ n p := by
  simp only [isPartitionOf_iff, hp.length_eq, hp.sum_eq]
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, fun x hx ↦ h2 x (hp.mem_iff.mpr hx), h3⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨h1, fun x hx ↦ h2 x (hp.mem_iff.mp hx), h3⟩⟩

/-- A single positive pile `[n]` forms a `1`-part partition of `n`. -/
theorem isPartitionOf_singleton {n : ℕ} (hn : 1 ≤ n) : IsPartitionOf [n] n 1 := by
  simp [IsPartitionOf, hn]

/-- Prepending a positive pile `a` extends a `p`-part partition of `n` to a `(p + 1)`-part
partition of `a + n`. -/
theorem isPartitionOf_cons {a : ℕ} {O : List ℕ} {n p : ℕ} (ha : 1 ≤ a)
    (hO : IsPartitionOf O n p) : IsPartitionOf (a :: O) (a + n) (p + 1) := by
  refine ⟨by simp [hO.length_eq], fun h hh ↦ ?_, by simp [hO.sum_eq]⟩
  rcases List.mem_cons.mp hh with rfl | hh'
  · exact ha
  · exact hO.one_le hh'

/-- `List.replicate p 1` is a `p`-part partition of `p`. -/
theorem isPartitionOf_replicate_one (p : ℕ) : IsPartitionOf (List.replicate p 1) p p :=
  ⟨List.length_replicate, fun _ hh ↦ List.eq_of_mem_replicate hh ▸ le_rfl, by simp⟩

/-- `IsCutOption C n O` states that `O` is a legal single-pile option from a pile of size `n` in
the game `CUT` with cut-set `C`, meaning `O` partitions `n` into `d + 1` positive parts for some
positive cut count `d ∈ C`. -/
def IsCutOption (C : Set ℕ) (n : ℕ) (O : List ℕ) : Prop :=
  ∃ d ∈ C, 1 ≤ d ∧ IsPartitionOf O n (d + 1)

/-- The set of all legal options from a single pile of size `n` in `CUT` with cut-set `C`. -/
def cutOptions (C : Set ℕ) (n : ℕ) : Set (List ℕ) :=
  {O | IsCutOption C n O}

/-- Definitional unfolding of `IsCutOption`. -/
lemma isCutOption_def (C : Set ℕ) (n : ℕ) (O : List ℕ) :
    IsCutOption C n O = (∃ d ∈ C, 1 ≤ d ∧ IsPartitionOf O n (d + 1)) := rfl

/-- Characterization of `IsCutOption`. -/
@[simp, grind =]
theorem isCutOption_iff {C : Set ℕ} {n : ℕ} {O : List ℕ} :
    IsCutOption C n O ↔ ∃ d ∈ C, 1 ≤ d ∧ IsPartitionOf O n (d + 1) := .rfl

/-- When every element of `C` is positive, `IsCutOption C n O` simplifies to `∃ d ∈ C,
IsPartitionOf O n (d + 1)`. -/
theorem isCutOption_iff_of_pos {C : Set ℕ} {n : ℕ} {O : List ℕ} (hC : ∀ d ∈ C, 1 ≤ d) :
    IsCutOption C n O ↔ ∃ d ∈ C, IsPartitionOf O n (d + 1) :=
  ⟨fun ⟨d, hd, _, hO⟩ ↦ ⟨d, hd, hO⟩, fun ⟨d, hd, hO⟩ ↦ ⟨d, hd, hC d hd, hO⟩⟩

/-- Definitional unfolding of `cutOptions`. -/
lemma cutOptions_def (C : Set ℕ) (n : ℕ) : cutOptions C n = {O | IsCutOption C n O} := rfl

/-- Membership in `cutOptions C n` is `IsCutOption C n O`. -/
@[simp, grind =]
theorem mem_cutOptions_iff {C : Set ℕ} {n : ℕ} {O : List ℕ} :
    O ∈ cutOptions C n ↔ IsCutOption C n O := .rfl

/-- Every part of a legal `CUT` option from `n` is strictly smaller than `n`. -/
theorem IsCutOption.lt_of_mem {C : Set ℕ} {n h : ℕ} {O : List ℕ} (hO : IsCutOption C n O)
    (hh : h ∈ O) : h < n := by
  obtain ⟨d, _, hd, hp⟩ := hO; exact hp.lt_of_mem (by omega) hh

private lemma foldr_xor_map_lt_two_pow {f : ℕ → ℕ} {B : ℕ} :
    ∀ {O : List ℕ}, (∀ h ∈ O, f h < 2 ^ B) → (O.map f).foldr (· ^^^ ·) 0 < 2 ^ B
  | [], _ => Nat.two_pow_pos B
  | a :: _, h =>
    Nat.xor_lt_two_pow (h a List.mem_cons_self)
      (foldr_xor_map_lt_two_pow (fun x hx ↦ h x (List.mem_cons_of_mem a hx)))

private lemma lt_two_pow_self : ∀ m : ℕ, m < 2 ^ m
  | 0 => by decide
  | m + 1 => by have := lt_two_pow_self m; rw [Nat.pow_succ]; omega

/-- For any family `S` of lists whose entries lie below `n`, the image under XOR-folding any
`f : ℕ → ℕ` is finite. -/
theorem finite_image_foldr_xor {S : Set (List ℕ)} {n : ℕ}
    (hS : ∀ O ∈ S, ∀ h ∈ O, h < n) (f : ℕ → ℕ) :
    ((fun O : List ℕ ↦ (O.map f).foldr (· ^^^ ·) 0) '' S).Finite := by
  let B := (Finset.range n).sup f + 1
  refine (Set.finite_lt_nat (2 ^ B)).subset ?_
  rintro _ ⟨O, hO, rfl⟩
  refine foldr_xor_map_lt_two_pow fun h hh ↦ ?_
  have hsup : f h ≤ (Finset.range n).sup f :=
    Finset.le_sup (f := f) (Finset.mem_range.mpr (hS O hO h hh))
  exact lt_of_le_of_lt (le_trans hsup (Nat.le_succ _)) (lt_two_pow_self B)

/-- The single-pile nim-sequence `cutGrundy C n` of normal-play `CUT` with cut-set `C`, defined by
strong recursion as the minimum excluded value of the XOR-sums of option pile values. -/
noncomputable def cutGrundy (C : Set ℕ) (n : ℕ) : ℕ :=
  Nat.strongRecOn n fun m ih ↦
    let g : ℕ → ℕ := fun k ↦ if hk : k < m then ih k hk else 0
    Nat.mex ((fun O : List ℕ ↦ (O.map g).foldr (· ^^^ ·) 0) '' cutOptions C m)
      (finite_image_foldr_xor (fun _ hO _ hh ↦ IsCutOption.lt_of_mem hO hh) g)

/-- The nim-value of a multi-pile option list `O`, defined as the bitwise XOR fold of
`cutGrundy C` across the piles in `O`. -/
noncomputable def optionNimVal (C : Set ℕ) (O : List ℕ) : ℕ :=
  (O.map (cutGrundy C)).foldr (· ^^^ ·) 0

/-- The nim-value of the empty pile list is `0`. -/
@[simp, grind =]
theorem optionNimVal_nil (C : Set ℕ) : optionNimVal C [] = 0 := rfl

/-- Cons-unfolding of `optionNimVal` via bitwise XOR. -/
@[simp, grind =]
theorem optionNimVal_cons (C : Set ℕ) (h : ℕ) (O : List ℕ) :
    optionNimVal C (h :: O) = cutGrundy C h ^^^ optionNimVal C O := rfl

/-- The nim-value of a singleton option `[h]` is `cutGrundy C h`. -/
@[grind =]
theorem optionNimVal_singleton (C : Set ℕ) (h : ℕ) :
    optionNimVal C [h] = cutGrundy C h :=
  Nat.xor_zero (cutGrundy C h)

/-- `optionNimVal` distributes over list concatenation via bitwise XOR. -/
@[simp, grind =]
theorem optionNimVal_append (C : Set ℕ) (O₁ O₂ : List ℕ) :
    optionNimVal C (O₁ ++ O₂) = optionNimVal C O₁ ^^^ optionNimVal C O₂ := by
  induction O₁ with
  | nil => simp
  | cons a O₁ ih => simp only [List.cons_append, optionNimVal_cons, ih, Nat.xor_assoc]

/-- `optionNimVal` is invariant under list permutations. -/
theorem optionNimVal_perm {C : Set ℕ} {O₁ O₂ : List ℕ} (hp : O₁.Perm O₂) :
    optionNimVal C O₁ = optionNimVal C O₂ := by
  induction hp with
  | nil => rfl
  | cons x _ ih => simp [ih]
  | swap x y l =>
    simp only [optionNimVal_cons, ← Nat.xor_assoc, Nat.xor_comm (cutGrundy C y) (cutGrundy C x)]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Pointwise congruence for `optionNimVal` on the parts of `O`. -/
theorem optionNimVal_congr_on {C₁ : Set ℕ} {O : List ℕ} {f : ℕ → ℕ}
    (h : ∀ x ∈ O, cutGrundy C₁ x = f x) :
    optionNimVal C₁ O = (O.map f).foldr (· ^^^ ·) 0 := by
  unfold optionNimVal; rw [List.map_congr_left h]

/-- The set of option nim-values from a pile of size `n` is finite for any cut-set `C`. -/
theorem finite_image_optionNimVal (C : Set ℕ) (n : ℕ) :
    (optionNimVal C '' cutOptions C n).Finite :=
  finite_image_foldr_xor (fun _ hO _ hh ↦ IsCutOption.lt_of_mem hO hh) (cutGrundy C)

/-- Recursive mex equation for `cutGrundy C n`. -/
theorem cutGrundy_eq_mex (C : Set ℕ) (n : ℕ) :
    cutGrundy C n = Nat.mex (optionNimVal C '' cutOptions C n) (finite_image_optionNimVal C n) := by
  conv_lhs => unfold cutGrundy; unfold Nat.strongRecOn; rw [WellFounded.fix_eq]
  refine Nat.mex_congr ?_; ext v; simp only [Set.mem_image]
  refine exists_congr fun O ↦ and_congr_right fun hO ↦ ?_
  have heq : optionNimVal C O =
      (O.map fun k ↦ if hk : k < n then cutGrundy C k else 0).foldr (· ^^^ ·) 0 :=
    optionNimVal_congr_on fun x hx ↦ by simp [IsCutOption.lt_of_mem hO hx]
  exact Eq.congr_left heq.symm

/-- Exclusion and attainment characterization of `cutGrundy C n = m`. -/
theorem cutGrundy_eq_iff {C : Set ℕ} {n m : ℕ} :
    cutGrundy C n = m ↔
      (∀ O ∈ cutOptions C n, optionNimVal C O ≠ m) ∧
        ∀ b < m, ∃ O ∈ cutOptions C n, optionNimVal C O = b := by
  rw [cutGrundy_eq_mex, Nat.mex_eq_iff]; simp only [Set.mem_image, not_exists, not_and]

/-- A pile of size `0` has `cutGrundy` value `0`. -/
@[simp, grind =]
theorem cutGrundy_zero (C : Set ℕ) : cutGrundy C 0 = 0 := by
  refine cutGrundy_eq_iff.mpr ⟨fun O ⟨d, _, hd, hp⟩ ↦ ?_, fun b hb ↦ (Nat.not_lt_zero b hb).elim⟩
  have hle := hp.le_sum; omega

/-- A pile of size `1` has `cutGrundy` value `0` (terminal pile). -/
@[simp, grind =]
theorem cutGrundy_one (C : Set ℕ) : cutGrundy C 1 = 0 := by
  refine cutGrundy_eq_iff.mpr ⟨fun O ⟨d, _, hd, hp⟩ ↦ ?_, fun b hb ↦ (Nat.not_lt_zero b hb).elim⟩
  have hle := hp.le_sum; omega

/-! ### 2. Multi-Pile Game Digraph and Sprague–Grundy Bridge -/

/-- The canonical normal-play game digraph `cutDigraph C` on finite multisets of pile sizes
`Multiset ℕ`, where a legal move selects a pile `n ∈ P` and replaces it with the piles of a legal
option `O ∈ cutOptions C n`. -/
def cutDigraph (C : Set ℕ) : Digraph (Multiset ℕ) where
  Adj P P' := ∃ n ∈ P, ∃ O ∈ cutOptions C n, P' = P.erase n + Multiset.ofList O

/-- Definitional unfolding of `cutDigraph`. -/
lemma cutDigraph_def (C : Set ℕ) :
    cutDigraph C =
      ⟨fun P P' ↦ ∃ n ∈ P, ∃ O ∈ cutOptions C n, P' = P.erase n + Multiset.ofList O⟩ := rfl

/-- Move adjacency in `cutDigraph C`. -/
@[simp, grind =]
theorem cutDigraph_adj_iff {C : Set ℕ} {P P' : Multiset ℕ} :
    (cutDigraph C).Adj P P' ↔
      ∃ n ∈ P, ∃ O ∈ cutOptions C n, P' = P.erase n + Multiset.ofList O := .rfl

private lemma list_sum_map_pred : ∀ {O : List ℕ}, (∀ h ∈ O, 1 ≤ h) →
    (O.map fun x ↦ x - 1).sum + O.length = O.sum
  | [], _ => rfl
  | a :: O, h => by
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have ha := h a List.mem_cons_self
    have ih := list_sum_map_pred (fun x hx ↦ h x (List.mem_cons_of_mem a hx))
    omega

/-- The reverse move relation of `cutDigraph C` is well-founded, witnessed by the potential
`∑_{x ∈ P} (x - 1)`, which decreases by `d ≥ 1` on every `d`-cut move. -/
theorem cutDigraph_wellFounded_flip (C : Set ℕ) : WellFounded (flip (cutDigraph C).Adj) := by
  refine Digraph.wellFounded_flip_of_measure (f := fun P : Multiset ℕ ↦ (P.map fun x ↦ x - 1).sum)
    fun {P P'} hP ↦ ?_
  obtain ⟨n, hnP, O, ⟨d, _, hd, hp⟩, rfl⟩ := hP
  conv_rhs => rw [(Multiset.cons_erase hnP).symm]
  simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_add, Multiset.sum_add]
  have hcoe : ((Multiset.ofList O).map fun x ↦ x - 1).sum = (O.map fun x ↦ x - 1).sum := by
    rw [Multiset.map_coe, Multiset.sum_coe]
  rw [hcoe]
  have hO := list_sum_map_pred hp.2.1
  rw [hp.length_eq, hp.sum_eq] at hO
  have hn : d + 1 ≤ n := hp.le_sum
  omega

private lemma finite_lists_bounded (n : ℕ) :
    ∀ k : ℕ, {O : List ℕ | O.length ≤ k ∧ ∀ h ∈ O, h < n}.Finite
  | 0 => (Set.finite_singleton []).subset fun _ ⟨hlen, _⟩ ↦
      Set.mem_singleton_iff.mpr (List.length_eq_zero_iff.mp (Nat.le_zero.mp hlen))
  | k + 1 => by
    let S := {O : List ℕ | O.length ≤ k ∧ ∀ h ∈ O, h < n}
    have ih : S.Finite := finite_lists_bounded n k
    have hfin : ({[]} ∪ ⋃ a ∈ Set.Iio n, (fun L ↦ a :: L) '' S).Finite :=
      (Set.finite_singleton []).union ((Set.finite_lt_nat n).biUnion fun a _ ↦ ih.image (a :: ·))
    refine hfin.subset ?_
    rintro (_ | ⟨a, L⟩) ⟨hlen, hall⟩
    · exact .inl rfl
    · refine .inr (Set.mem_biUnion (hall a List.mem_cons_self) ⟨L, ⟨?_, ?_⟩, rfl⟩)
      · simp only [List.length_cons] at hlen; omega
      · exact fun h hh ↦ hall h (List.mem_cons_of_mem a hh)

private lemma finite_cutOptions (C : Set ℕ) (n : ℕ) : (cutOptions C n).Finite := by
  refine (finite_lists_bounded n n).subset fun O ⟨d, _, hd, hp⟩ ↦ ?_
  exact ⟨hp.length_eq ▸ hp.le_sum, fun _ hh ↦ hp.lt_of_mem (by omega) hh⟩

/-- `cutDigraph C` is out-locally finite for every cut-set `C`. -/
theorem cutDigraph_isOutLocallyFinite (C : Set ℕ) : (cutDigraph C).IsOutLocallyFinite := by
  intro P
  refine (P.toFinset.finite_toSet.biUnion fun n _ ↦ (finite_cutOptions C n).image
      (fun O ↦ P.erase n + Multiset.ofList O)).subset ?_
  rintro P' ⟨n, hnP, O, hO, rfl⟩
  exact Set.mem_biUnion (Multiset.mem_toFinset.mpr hnP) ⟨O, hO, rfl⟩

private lemma multiset_xor_erase_lt {f : ℕ → ℕ} (P : Multiset ℕ) {b : ℕ}
    (hb : b < (P.map f).fold (· ^^^ · : ℕ → ℕ → ℕ) 0) :
    ∃ n ∈ P, b ^^^ ((P.erase n).map f).fold (· ^^^ · : ℕ → ℕ → ℕ) 0 < f n := by
  induction P using Multiset.induction_on generalizing b with
  | empty => exact (Nat.not_lt_zero _ hb).elim
  | cons a Q ih =>
    simp only [Multiset.map_cons, Multiset.fold_cons_left] at hb
    rcases Nat.lt_xor_cases hb with hba | hbQ
    · exact ⟨a, Multiset.mem_cons_self a Q, by simpa only [Multiset.erase_cons_head] using hba⟩
    · obtain ⟨n, hnQ, hnlt⟩ := ih hbQ
      refine ⟨n, Multiset.mem_cons_of_mem hnQ, ?_⟩
      rw [Multiset.erase_cons_tail_of_mem hnQ, Multiset.map_cons, Multiset.fold_cons_left]
      rwa [← Nat.xor_assoc]

/-- **Sprague–Grundy Theorem for Multi-Pile `CUT`.** The digraph Grundy value of any multi-pile
position `P : Multiset ℕ` in `cutDigraph C` equals the bitwise XOR fold of the single-pile
values `cutGrundy C` over the piles of `P`. -/
theorem grundy_cutDigraph_eq (C : Set ℕ) (P : Multiset ℕ) :
    (cutDigraph C).grundy (cutDigraph_wellFounded_flip C) (cutDigraph_isOutLocallyFinite C) P =
      (P.map (cutGrundy C)).fold (· ^^^ · : ℕ → ℕ → ℕ) 0 := by
  induction P using (cutDigraph_wellFounded_flip C).induction with
  | h P ih =>
    have hfold_add : ∀ (n : ℕ) (O : List ℕ),
        (((P.erase n).map (cutGrundy C) + (Multiset.ofList O).map (cutGrundy C)).fold
          (· ^^^ · : ℕ → ℕ → ℕ) 0) =
          ((P.erase n).map (cutGrundy C)).fold (· ^^^ · : ℕ → ℕ → ℕ) 0 ^^^
            optionNimVal C O := by
      intro n O
      have hcoe : (Multiset.ofList O).map (cutGrundy C) = ↑(O.map (cutGrundy C)) :=
        Multiset.map_coe (cutGrundy C) O
      have hlist : List.foldr (· ^^^ ·) 0 (O.map (cutGrundy C)) = optionNimVal C O := rfl
      rw [hcoe]
      have hadd := Multiset.fold_add (· ^^^ · : ℕ → ℕ → ℕ) 0 0 ((P.erase n).map (cutGrundy C))
        (O.map (cutGrundy C))
      rw [Nat.zero_xor, Multiset.coe_fold_r, hlist] at hadd
      exact hadd
    refine Digraph.grundy_eq_iff.mpr ⟨fun P' hadj ↦ ?_, fun b hb ↦ ?_⟩
    · rw [ih P' hadj]
      obtain ⟨n, hnP, O, hO, rfl⟩ := hadj
      rw [Multiset.map_add, hfold_add n O]
      conv_rhs => rw [(Multiset.cons_erase hnP).symm, Multiset.map_cons, Multiset.fold_cons_left]
      intro heq
      have hval : optionNimVal C O = cutGrundy C n := by
        have h1 := congrArg
          (((P.erase n).map (cutGrundy C)).fold (· ^^^ · : ℕ → ℕ → ℕ) 0 ^^^ ·) heq
        rwa [Nat.xor_xor_cancel_left, Nat.xor_comm (cutGrundy C n),
          Nat.xor_xor_cancel_left] at h1
      exact (cutGrundy_eq_iff.mp rfl).1 O hO hval
    · obtain ⟨n, hnP, hlt⟩ := multiset_xor_erase_lt P hb
      obtain ⟨O, hO, hOval⟩ := (cutGrundy_eq_iff.mp rfl).2 _ hlt
      let P' : Multiset ℕ := P.erase n + Multiset.ofList O
      have hadj : (cutDigraph C).Adj P P' := ⟨n, hnP, O, hO, rfl⟩
      refine ⟨P', hadj, ?_⟩
      rw [ih P' hadj, Multiset.map_add, hfold_add n O, hOval, Nat.xor_comm b,
        Nat.xor_xor_cancel_left]

/-- On a single-pile position `{n}`, the multi-pile digraph Grundy function coincides with
`cutGrundy C n`. -/
@[simp, grind =]
theorem grundy_cutDigraph_singleton (C : Set ℕ) (n : ℕ) :
    (cutDigraph C).grundy (cutDigraph_wellFounded_flip C) (cutDigraph_isOutLocallyFinite C) {n} =
      cutGrundy C n := by
  rw [grundy_cutDigraph_eq, Multiset.map_singleton, Multiset.fold_singleton]
  exact Nat.xor_zero (cutGrundy C n)

/-- A single-pile position `{n}` is a normal-play P-position of `cutDigraph C` if and only if
`cutGrundy C n = 0`. -/
theorem isPPosition_singleton_iff_cutGrundy_eq_zero (C : Set ℕ) (n : ℕ) :
    (cutDigraph C).IsPPosition (cutDigraph_wellFounded_flip C) {n} ↔ cutGrundy C n = 0 := by
  rw [← Digraph.grundy_eq_zero_iff_isPPosition (hfin := cutDigraph_isOutLocallyFinite C),
    grundy_cutDigraph_singleton]

/-- A single-pile position `{n}` is a normal-play N-position of `cutDigraph C` if and only if
`0 < cutGrundy C n`. -/
theorem isNPosition_singleton_iff_cutGrundy_pos (C : Set ℕ) (n : ℕ) :
    (cutDigraph C).IsNPosition (cutDigraph_wellFounded_flip C) {n} ↔ 0 < cutGrundy C n := by
  rw [← Digraph.grundy_pos_iff_isNPosition (hfin := cutDigraph_isOutLocallyFinite C),
    grundy_cutDigraph_singleton]

/-! ### 3. Arithmetic-Periodicity and Power-of-Two Saltus Option Decomposition -/

/-- `IsArithPeriodicWith G P s` states that `G : ℕ → ℕ` is arithmetic-periodic on positive inputs
with positive period `P` and positive saltus `s`: `G (n + P) = G n + s` for all `n > 0`. -/
def IsArithPeriodicWith (G : ℕ → ℕ) (P s : ℕ) : Prop :=
  0 < P ∧ 0 < s ∧ ∀ n > 0, G (n + P) = G n + s

/-- `IsArithPeriodic G` states that `G : ℕ → ℕ` is arithmetic-periodic on positive inputs for some
period `P` and positive saltus `s > 0`. -/
def IsArithPeriodic (G : ℕ → ℕ) : Prop :=
  ∃ P, ∃ s > 0, ∀ n > 0, G (n + P) = G n + s

/-- Definitional unfolding of `IsArithPeriodicWith`. -/
lemma isArithPeriodicWith_def (G : ℕ → ℕ) (P s : ℕ) :
    IsArithPeriodicWith G P s = (0 < P ∧ 0 < s ∧ ∀ n > 0, G (n + P) = G n + s) := rfl

/-- Characterization of `IsArithPeriodicWith`. -/
@[simp, grind =]
theorem isArithPeriodicWith_iff {G : ℕ → ℕ} {P s : ℕ} :
    IsArithPeriodicWith G P s ↔ 0 < P ∧ 0 < s ∧ ∀ n > 0, G (n + P) = G n + s := .rfl

/-- Definitional unfolding of `IsArithPeriodic`. -/
lemma isArithPeriodic_def (G : ℕ → ℕ) :
    IsArithPeriodic G = (∃ P, ∃ s > 0, ∀ n > 0, G (n + P) = G n + s) := rfl

/-- `IsArithPeriodic G` holds if and only if `IsArithPeriodicWith G P s` holds for some `P` and `s`
(since `s > 0` forces `P > 0` at `n = 1`). -/
theorem isArithPeriodic_iff_exists_isArithPeriodicWith {G : ℕ → ℕ} :
    IsArithPeriodic G ↔ ∃ P s, IsArithPeriodicWith G P s := by
  refine ⟨fun ⟨P, s, hs, hall⟩ ↦ ⟨P, s, ?_, hs, hall⟩, fun ⟨P, s, _, hs, hall⟩ ↦ ⟨P, s, hs, hall⟩⟩
  by_contra hP
  have hP0 : P = 0 := by omega
  subst hP0
  have h1 := hall 1 (by decide)
  rw [Nat.add_zero] at h1; omega

private lemma testBit_mul_two_pow_add {k a t : ℕ} (ha : a < 2 ^ t) (i : ℕ) :
    (k * 2 ^ t + a).testBit i = if i < t then a.testBit i else k.testBit (i - t) := by
  by_cases hit : i < t
  · simp only [hit, ↓reduceIte, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two]
    have hpow : 2 ^ t = 2 ^ i * 2 ^ (t - i) := by rw [← Nat.pow_add]; congr 1; omega
    have hmul : k * 2 ^ t + a = a + 2 ^ i * (k * 2 ^ (t - i)) := by rw [hpow]; ring
    rw [hmul, Nat.add_mul_div_left _ _ (Nat.two_pow_pos i)]
    obtain ⟨d, hd⟩ : ∃ d, t - i = d + 1 := ⟨t - i - 1, by omega⟩
    have hmul2 : k * 2 ^ (t - i) = 2 * (k * 2 ^ d) := by rw [hd, Nat.pow_succ]; ring
    rw [hmul2, Nat.add_mul_mod_self_left]
  · simp only [hit, ↓reduceIte, Nat.testBit, Nat.shiftRight_eq_div_pow]
    have hpow : 2 ^ i = 2 ^ t * 2 ^ (i - t) := by rw [← Nat.pow_add]; congr 1; omega
    rw [hpow, ← Nat.div_div_eq_div_mul,
      Nat.add_comm (k * 2 ^ t) a, Nat.add_mul_div_right _ _ (Nat.two_pow_pos t),
      Nat.div_eq_of_lt ha, Nat.zero_add]

/-- Bitwise XOR splits cleanly across high and low parts separated at `2 ^ t`: for `a, b < 2 ^ t`,
`(k₁ * 2 ^ t + a) ^^^ (k₂ * 2 ^ t + b) = (k₁ ^^^ k₂) * 2 ^ t + (a ^^^ b)`. -/
theorem mul_two_pow_add_xor {k₁ k₂ a b t : ℕ} (ha : a < 2 ^ t) (hb : b < 2 ^ t) :
    (k₁ * 2 ^ t + a) ^^^ (k₂ * 2 ^ t + b) = (k₁ ^^^ k₂) * 2 ^ t + (a ^^^ b) := by
  refine Nat.eq_of_testBit_eq fun i ↦ ?_
  rw [Nat.testBit_xor, testBit_mul_two_pow_add ha, testBit_mul_two_pow_add hb,
    testBit_mul_two_pow_add (Nat.xor_lt_two_pow ha hb)]
  split_ifs <;> simp [Nat.testBit_xor]

private lemma cutGrundy_mul_add_of_arithPeriodic_le {C : Set ℕ} {P N t : ℕ}
    (hbound : ∀ m, 1 ≤ m → m ≤ min P N → cutGrundy C m < 2 ^ t)
    (hstep : ∀ m, P < m → m ≤ N → cutGrundy C m = cutGrundy C (m - P) + 2 ^ t) :
    ∀ j {r : ℕ}, 1 ≤ r → r ≤ P → j * P + r ≤ N →
      cutGrundy C (j * P + r) = j * 2 ^ t + cutGrundy C r ∧ cutGrundy C r < 2 ^ t
  | 0, r, hr1, hr2, hle => by
    rw [Nat.zero_mul, Nat.zero_add] at hle ⊢
    rw [Nat.zero_mul, Nat.zero_add]
    exact ⟨rfl, hbound r hr1 (Nat.le_min.mpr ⟨hr2, hle⟩)⟩
  | j + 1, r, hr1, hr2, hle => by
    have hjle : j * P + r ≤ N := by rw [Nat.succ_mul] at hle; omega
    obtain ⟨ih1, ih2⟩ := cutGrundy_mul_add_of_arithPeriodic_le hbound hstep j hr1 hr2 hjle
    have hgt : P < (j + 1) * P + r := by rw [Nat.succ_mul]; omega
    have hsub : (j + 1) * P + r - P = j * P + r := by rw [Nat.succ_mul]; omega
    rw [hstep _ hgt hle, hsub, ih1]
    exact ⟨by ring, ih2⟩

/-- Bounded power-of-two saltus decomposition of `optionNimVal`: when `cutGrundy C` has period `P`
and saltus `2 ^ t` on `(0, N]` with first-period values `< 2 ^ t`, any option with parts
`kᵢ * P + rᵢ ≤ N` (`1 ≤ rᵢ ≤ P`) has nim-value `(⨁ kᵢ) * 2 ^ t + optionNimVal C r`. -/
theorem optionNimVal_zipWith_mul_add_eq {C : Set ℕ} {P N t : ℕ} {k r : List ℕ}
    (hbound : ∀ m, 1 ≤ m → m ≤ min P N → cutGrundy C m < 2 ^ t)
    (hstep : ∀ m, P < m → m ≤ N → cutGrundy C m = cutGrundy C (m - P) + 2 ^ t)
    (hlen : k.length = r.length) (hr : ∀ x ∈ r, 1 ≤ x ∧ x ≤ P)
    (hN : ∀ x ∈ List.zipWith (fun ki ri ↦ ki * P + ri) k r, x ≤ N) :
    optionNimVal C (List.zipWith (fun ki ri ↦ ki * P + ri) k r) =
      k.foldr (· ^^^ ·) 0 * 2 ^ t + optionNimVal C r := by
  have haux : optionNimVal C (List.zipWith (fun ki ri ↦ ki * P + ri) k r) =
      k.foldr (· ^^^ ·) 0 * 2 ^ t + optionNimVal C r ∧ optionNimVal C r < 2 ^ t := by
    induction k generalizing r with
    | nil =>
      cases r with
      | nil => exact ⟨by simp, Nat.two_pow_pos t⟩
      | cons _ _ => simp at hlen
    | cons ki ks ih =>
      cases r with
      | nil => simp at hlen
      | cons ri rs =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
        have hri := hr ri List.mem_cons_self
        have hrs : ∀ x ∈ rs, 1 ≤ x ∧ x ≤ P := fun x hx ↦ hr x (List.mem_cons_of_mem ri hx)
        obtain ⟨ih_eq, ih_lt⟩ := ih hlen hrs (fun x hx ↦ hN x (by simp [hx]))
        obtain ⟨hg_eq, hg_lt⟩ := cutGrundy_mul_add_of_arithPeriodic_le hbound hstep ki hri.1 hri.2
          (hN (ki * P + ri) (by simp))
        simp only [List.zipWith_cons_cons, optionNimVal_cons, List.foldr_cons, ih_eq, hg_eq]
        exact ⟨mul_two_pow_add_xor hg_lt ih_lt, Nat.xor_lt_two_pow hg_lt ih_lt⟩
  exact haux.1

/-- Bounded power-of-two saltus equivalence of option nim-values up to `N`: two options sharing
quotients `k` and having remainders `r, r'` in `[1, P]` have equal nim-values if and only if `r`
and `r'` have equal nim-values. -/
theorem optionNimVal_eq_iff_of_arithPeriodic_le {C : Set ℕ} {P N t : ℕ} {k r r' : List ℕ}
    (hbound : ∀ m, 1 ≤ m → m ≤ min P N → cutGrundy C m < 2 ^ t)
    (hstep : ∀ m, P < m → m ≤ N → cutGrundy C m = cutGrundy C (m - P) + 2 ^ t)
    (hlen₁ : k.length = r.length) (hlen₂ : r.length = r'.length)
    (hr : ∀ x ∈ r, 1 ≤ x ∧ x ≤ P) (hr' : ∀ x ∈ r', 1 ≤ x ∧ x ≤ P)
    (hN : ∀ x ∈ List.zipWith (fun ki ri ↦ ki * P + ri) k r, x ≤ N)
    (hN' : ∀ x ∈ List.zipWith (fun ki ri ↦ ki * P + ri) k r', x ≤ N) :
    optionNimVal C (List.zipWith (fun ki ri ↦ ki * P + ri) k r) =
      optionNimVal C (List.zipWith (fun ki ri ↦ ki * P + ri) k r') ↔
        optionNimVal C r = optionNimVal C r' := by
  rw [optionNimVal_zipWith_mul_add_eq hbound hstep hlen₁ hr hN,
    optionNimVal_zipWith_mul_add_eq hbound hstep (hlen₁.trans hlen₂) hr' hN',
    Nat.add_left_cancel_iff]

/-- Global power-of-two saltus equivalence of option nim-values: if `cutGrundy C` is bounded by
`2 ^ t` on `[1, P]` and satisfies `cutGrundy C m = cutGrundy C (m - P) + 2 ^ t` for all `m > P`,
then `optionNimVal` on `(kᵢ * P + rᵢ)` and `(kᵢ * P + r'ᵢ)` agrees if and only if it agrees on the
remainder lists `r` and `r'`. -/
theorem optionNimVal_eq_iff_of_arithPeriodic {C : Set ℕ} {P t : ℕ} {k r r' : List ℕ}
    (hbound : ∀ m, 1 ≤ m → m ≤ P → cutGrundy C m < 2 ^ t)
    (hstep : ∀ m > P, cutGrundy C m = cutGrundy C (m - P) + 2 ^ t)
    (hlen₁ : k.length = r.length) (hlen₂ : r.length = r'.length)
    (hr : ∀ x ∈ r, 1 ≤ x ∧ x ≤ P) (hr' : ∀ x ∈ r', 1 ≤ x ∧ x ≤ P) :
    optionNimVal C (List.zipWith (fun ki ri ↦ ki * P + ri) k r) =
      optionNimVal C (List.zipWith (fun ki ri ↦ ki * P + ri) k r') ↔
        optionNimVal C r = optionNimVal C r' := by
  let L₁ := List.zipWith (fun ki ri ↦ ki * P + ri) k r
  let L₂ := List.zipWith (fun ki ri ↦ ki * P + ri) k r'
  exact optionNimVal_eq_iff_of_arithPeriodic_le (N := L₁.sum + L₂.sum)
    (fun m hm1 hm2 ↦ hbound m hm1 (le_trans hm2 (Nat.min_le_left P _)))
    (fun m hm _ ↦ hstep m hm) hlen₁ hlen₂ hr hr'
    (fun _ hx ↦ le_trans (List.le_sum_of_mem hx) (Nat.le_add_right L₁.sum L₂.sum))
    (fun _ hx ↦ le_trans (List.le_sum_of_mem hx) (Nat.le_add_left L₂.sum L₁.sum))

/-! ### 4. Target Nim-Sequence, Row Evaluations, and Observations -/

/-- The `12 * c` entries of the first period of the target nim-sequence for `CUT` with cut-set
`{1, 2 * c}`: `(0, 1)^c (2, 3)^c, 1, 4, (5, 4)^{c - 1}, (3, 2)^c (4, 5)^c (6, 7)^c`. -/
def firstPeriodList (c : ℕ) : List ℕ :=
  (List.replicate c [0, 1]).flatten ++
    (List.replicate c [2, 3]).flatten ++
    [1, 4] ++
    (List.replicate (c - 1) [5, 4]).flatten ++
    (List.replicate c [3, 2]).flatten ++
    (List.replicate c [4, 5]).flatten ++
    (List.replicate c [6, 7]).flatten

private lemma length_flatten_replicate_pair (k a b : ℕ) :
    (List.replicate k [a, b]).flatten.length = 2 * k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [List.replicate_succ, List.flatten_cons, List.length_append, List.length_cons,
      List.length_nil, ih]; omega

private lemma getD_flatten_replicate_pair {a b : ℕ} :
    ∀ {k i : ℕ}, i < 2 * k →
      (List.replicate k [a, b]).flatten.getD i 0 = if i % 2 = 0 then a else b
  | 0, _, hi => by omega
  | k + 1, 0, _ => rfl
  | k + 1, 1, _ => rfl
  | k + 1, i + 2, hi => by
    simp only [List.replicate_succ, List.flatten_cons]
    rw [List.getD_append_right _ _ 0 (i + 2) (by simp)]
    change (List.replicate k [a, b]).flatten.getD i 0 = _
    rw [getD_flatten_replicate_pair (by omega), Nat.add_mod_right]

/-- For `1 ≤ c`, `firstPeriodList c` has length `12 * c`. -/
theorem length_firstPeriodList {c : ℕ} (hc : 1 ≤ c) :
    (firstPeriodList c).length = 12 * c := by
  unfold firstPeriodList
  simp only [List.length_append, length_flatten_replicate_pair, List.length_cons, List.length_nil]
  omega

/-- The target nim-sequence `targetNimSeq c n` for `CUT` with cut-set `{1, 2 * c}`: `0` when
`c = 0` or `n = 0`, and otherwise the `((n - 1) % (12 * c))`-th entry of `firstPeriodList c` plus
`8 * ((n - 1) / (12 * c))`. -/
def targetNimSeq (c n : ℕ) : ℕ :=
  if c = 0 ∨ n = 0 then 0
  else (firstPeriodList c).getD ((n - 1) % (12 * c)) 0 + 8 * ((n - 1) / (12 * c))

/-- At `n = 0`, `targetNimSeq c 0 = 0`. -/
@[simp, grind =]
theorem targetNimSeq_zero (c : ℕ) : targetNimSeq c 0 = 0 := by simp [targetNimSeq]

private lemma getD_firstPeriodList_eq {c m : ℕ} (hc : 1 ≤ c) (hm : m < 12 * c) :
    (firstPeriodList c).getD m 0 =
      if m < 2 * c then m % 2
      else if m < 4 * c then 2 + m % 2
      else if m = 4 * c then 1
      else if m < 6 * c then 5 - m % 2
      else if m < 8 * c then 3 - m % 2
      else if m < 10 * c then 4 + m % 2
      else 6 + m % 2 := by
  let R₀ := (List.replicate c [0, 1]).flatten
  let R₁ := (List.replicate c [2, 3]).flatten
  let R₂ := [1, 4] ++ (List.replicate (c - 1) [5, 4]).flatten
  let R₃ := (List.replicate c [3, 2]).flatten
  let R₄ := (List.replicate c [4, 5]).flatten
  let R₅ := (List.replicate c [6, 7]).flatten
  have hlen₀ : R₀.length = 2 * c := length_flatten_replicate_pair c 0 1
  have hlen₁ : R₁.length = 2 * c := length_flatten_replicate_pair c 2 3
  have hlen₂ : R₂.length = 2 * c := by
    simp only [R₂, List.length_append, List.length_cons, List.length_nil,
      length_flatten_replicate_pair]; omega
  have hlen₃ : R₃.length = 2 * c := length_flatten_replicate_pair c 3 2
  have hlen₄ : R₄.length = 2 * c := length_flatten_replicate_pair c 4 5
  rw [show firstPeriodList c = R₀ ++ (R₁ ++ (R₂ ++ (R₃ ++ (R₄ ++ R₅)))) by
    simp [firstPeriodList, R₀, R₁, R₂, R₃, R₄, R₅, List.append_assoc]]
  by_cases h0 : m < 2 * c
  · rw [List.getD_append _ _ 0 m (by omega), getD_flatten_replicate_pair h0]; split_ifs <;> omega
  · rw [List.getD_append_right _ _ 0 m (by omega), hlen₀]
    by_cases h1 : m < 4 * c
    · rw [List.getD_append _ _ 0 (m - 2 * c) (by omega), getD_flatten_replicate_pair (by omega)]
      split_ifs <;> omega
    · rw [List.getD_append_right _ _ 0 (m - 2 * c) (by omega), hlen₁,
        show m - 2 * c - 2 * c = m - 4 * c by omega]
      by_cases h2 : m < 6 * c
      · rw [List.getD_append _ _ 0 (m - 4 * c) (by omega)]
        by_cases h2a : m = 4 * c
        · subst h2a; rw [show R₂.getD (4 * c - 4 * c) 0 = 1 by simp [R₂]]; split_ifs <;> omega
        · by_cases h2b : m = 4 * c + 1
          · subst h2b; rw [show 4 * c + 1 - 4 * c = 1 by omega, show R₂.getD 1 0 = 4 from rfl]
            split_ifs; omega
          · dsimp only [R₂]
            rw [List.getD_append_right [1, 4] _ 0 (m - 4 * c) (by simp; omega)]
            change (List.replicate (c - 1) [5, 4]).flatten.getD (m - 4 * c - 2) 0 = _
            rw [getD_flatten_replicate_pair (by omega)]; split_ifs <;> omega
      · rw [List.getD_append_right _ _ 0 (m - 4 * c) (by omega), hlen₂,
          show m - 4 * c - 2 * c = m - 6 * c by omega]
        by_cases h3 : m < 8 * c
        · rw [List.getD_append _ _ 0 (m - 6 * c) (by omega),
            getD_flatten_replicate_pair (by omega)]; split_ifs <;> omega
        · rw [List.getD_append_right _ _ 0 (m - 6 * c) (by omega), hlen₃,
            show m - 6 * c - 2 * c = m - 8 * c by omega]
          by_cases h4 : m < 10 * c
          · rw [List.getD_append _ _ 0 (m - 8 * c) (by omega),
              getD_flatten_replicate_pair (by omega)]; split_ifs <;> omega
          · rw [List.getD_append_right _ _ 0 (m - 8 * c) (by omega), hlen₄,
              show m - 8 * c - 2 * c = m - 10 * c by omega,
              getD_flatten_replicate_pair (by omega)]; split_ifs <;> omega

private lemma targetNimSeq_firstPeriod_eq {c n : ℕ} (hc : 1 ≤ c) (hn1 : 1 ≤ n)
    (hn2 : n ≤ 12 * c) :
    targetNimSeq c n = (firstPeriodList c).getD (n - 1) 0 := by
  unfold targetNimSeq
  simp only [show ¬ (c = 0 ∨ n = 0) by omega, ↓reduceIte]
  have hlt : n - 1 < 12 * c := by omega
  rw [Nat.mod_eq_of_lt hlt, Nat.div_eq_of_lt hlt, Nat.mul_zero, Nat.add_zero]

/-- Row 0 evaluation of `targetNimSeq c` (`1 ≤ n ≤ 2 * c`): `targetNimSeq c (j + 1) = j % 2`. -/
theorem targetNimSeq_row0 {c j : ℕ} (hc : 1 ≤ c) (hj : j < 2 * c) :
    targetNimSeq c (j + 1) = j % 2 := by
  rw [targetNimSeq_firstPeriod_eq hc (by omega) (by omega), Nat.add_sub_cancel,
    getD_firstPeriodList_eq hc (by omega)]; split_ifs; omega

/-- At `n = 1` (for `1 ≤ c`), `targetNimSeq c 1 = 0`. -/
@[simp, grind =]
theorem targetNimSeq_one {c : ℕ} (hc : 1 ≤ c) : targetNimSeq c 1 = 0 :=
  targetNimSeq_row0 (j := 0) hc (by omega)

/-- Every entry in the first period `[1, 12 * c]` of `targetNimSeq c` is strictly less than `8`. -/
theorem targetNimSeq_lt_eight {c n : ℕ} (hc : 1 ≤ c) (hn1 : 1 ≤ n) (hn2 : n ≤ 12 * c) :
    targetNimSeq c n < 8 := by
  rw [targetNimSeq_firstPeriod_eq hc hn1 hn2, getD_firstPeriodList_eq hc (by omega)]
  split_ifs <;> omega

/-- Shifting `n ≥ 1` by one full period `12 * c` adds saltus `8` to `targetNimSeq c`. -/
theorem targetNimSeq_add_twelve_mul {c n : ℕ} (hc : 1 ≤ c) (hn : 1 ≤ n) :
    targetNimSeq c (n + 12 * c) = targetNimSeq c n + 8 := by
  unfold targetNimSeq
  simp only [show ¬ (c = 0 ∨ n + 12 * c = 0) by omega, show ¬ (c = 0 ∨ n = 0) by omega, ↓reduceIte]
  rw [show n + 12 * c - 1 = (n - 1) + 12 * c by omega, Nat.add_mod_right,
    Nat.add_div_right _ (by omega)]; ring

/-- Division-algorithm decomposition of `targetNimSeq c (k * (12 * c) + r)` for
`1 ≤ r ≤ 12 * c`. -/
theorem targetNimSeq_mul_twelve_add {c k r : ℕ} (hc : 1 ≤ c) (hr1 : 1 ≤ r) (hr2 : r ≤ 12 * c) :
    targetNimSeq c (k * (12 * c) + r) = 8 * k + targetNimSeq c r := by
  unfold targetNimSeq
  simp only [show ¬ (c = 0 ∨ k * (12 * c) + r = 0) by omega, show ¬ (c = 0 ∨ r = 0) by omega,
    ↓reduceIte]
  have hlt : r - 1 < 12 * c := by omega
  rw [show k * (12 * c) + r - 1 = (r - 1) + k * (12 * c) by omega, Nat.add_mul_mod_self_right,
    Nat.mod_eq_of_lt hlt, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hlt, Nat.zero_add]
  ring

/-- For `1 ≤ c`, `targetNimSeq c` is arithmetic-periodic with period `12 * c` and saltus `8`. -/
theorem isArithPeriodicWith_targetNimSeq {c : ℕ} (hc : 1 ≤ c) :
    IsArithPeriodicWith (targetNimSeq c) (12 * c) 8 :=
  ⟨by omega, by decide, fun n hn ↦ targetNimSeq_add_twelve_mul hc hn⟩

/-- Row 1 evaluation of `targetNimSeq c` (`2 * c + 1 ≤ n ≤ 4 * c`):
`targetNimSeq c (2 * c + j + 1) = 2 + j % 2`. -/
theorem targetNimSeq_row1 {c j : ℕ} (hc : 1 ≤ c) (hj : j < 2 * c) :
    targetNimSeq c (2 * c + j + 1) = 2 + j % 2 := by
  rw [targetNimSeq_firstPeriod_eq hc (by omega) (by omega), Nat.add_sub_cancel,
    getD_firstPeriodList_eq hc (by omega)]; split_ifs <;> omega

/-- Special bold entry at the start of Row 2: `targetNimSeq c (4 * c + 1) = 1`. -/
theorem targetNimSeq_four_mul_add_one {c : ℕ} (hc : 1 ≤ c) :
    targetNimSeq c (4 * c + 1) = 1 := by
  rw [targetNimSeq_firstPeriod_eq hc (by omega) (by omega), Nat.add_sub_cancel,
    getD_firstPeriodList_eq hc (by omega)]; split_ifs <;> omega

/-- Row 2 evaluation of `targetNimSeq c` after the initial entry (`1 ≤ j < 2 * c`):
`targetNimSeq c (4 * c + j + 1) = 5 - j % 2`. -/
theorem targetNimSeq_row2_pos {c j : ℕ} (hc : 1 ≤ c) (hj1 : 1 ≤ j) (hj2 : j < 2 * c) :
    targetNimSeq c (4 * c + j + 1) = 5 - j % 2 := by
  rw [targetNimSeq_firstPeriod_eq hc (by omega) (by omega), Nat.add_sub_cancel,
    getD_firstPeriodList_eq hc (by omega)]; split_ifs <;> omega

/-- Combined Row 2 evaluation of `targetNimSeq c` (`0 ≤ j < 2 * c`). -/
theorem targetNimSeq_row2 {c j : ℕ} (hc : 1 ≤ c) (hj : j < 2 * c) :
    targetNimSeq c (4 * c + j + 1) = if j = 0 then 1 else 5 - j % 2 := by
  by_cases hj0 : j = 0
  · subst hj0; simp [targetNimSeq_four_mul_add_one hc]
  · simp [hj0, targetNimSeq_row2_pos hc (by omega) hj]

/-- Row 3 evaluation of `targetNimSeq c` (`6 * c + 1 ≤ n ≤ 8 * c`):
`targetNimSeq c (6 * c + j + 1) = 3 - j % 2`. -/
theorem targetNimSeq_row3 {c j : ℕ} (hc : 1 ≤ c) (hj : j < 2 * c) :
    targetNimSeq c (6 * c + j + 1) = 3 - j % 2 := by
  rw [targetNimSeq_firstPeriod_eq hc (by omega) (by omega), Nat.add_sub_cancel,
    getD_firstPeriodList_eq hc (by omega)]; split_ifs <;> omega

/-- Row 4 evaluation of `targetNimSeq c` (`8 * c + 1 ≤ n ≤ 10 * c`):
`targetNimSeq c (8 * c + j + 1) = 4 + j % 2`. -/
theorem targetNimSeq_row4 {c j : ℕ} (hc : 1 ≤ c) (hj : j < 2 * c) :
    targetNimSeq c (8 * c + j + 1) = 4 + j % 2 := by
  rw [targetNimSeq_firstPeriod_eq hc (by omega) (by omega), Nat.add_sub_cancel,
    getD_firstPeriodList_eq hc (by omega)]; split_ifs <;> omega

/-- Row 5 evaluation of `targetNimSeq c` (`10 * c + 1 ≤ n ≤ 12 * c`):
`targetNimSeq c (10 * c + j + 1) = 6 + j % 2`. -/
theorem targetNimSeq_row5 {c j : ℕ} (hc : 1 ≤ c) (hj : j < 2 * c) :
    targetNimSeq c (10 * c + j + 1) = 6 + j % 2 := by
  rw [targetNimSeq_firstPeriod_eq hc (by omega) (by omega), Nat.add_sub_cancel,
    getD_firstPeriodList_eq hc (by omega)]; split_ifs <;> omega

/-- End of Row 0: `targetNimSeq c (2 * c) = 1` for `1 ≤ c`. -/
theorem targetNimSeq_two_mul {c : ℕ} (hc : 1 ≤ c) : targetNimSeq c (2 * c) = 1 := by
  rw [show 2 * c = (2 * c - 1) + 1 by omega, targetNimSeq_row0 hc (by omega)]; omega

/-- End of Row 1: `targetNimSeq c (4 * c) = 3` for `1 ≤ c`. -/
theorem targetNimSeq_four_mul {c : ℕ} (hc : 1 ≤ c) : targetNimSeq c (4 * c) = 3 := by
  rw [show 4 * c = 2 * c + (2 * c - 1) + 1 by omega, targetNimSeq_row1 hc (by omega)]; omega

/-- End of Row 2: `targetNimSeq c (6 * c) = 4` for `1 ≤ c`. -/
theorem targetNimSeq_six_mul {c : ℕ} (hc : 1 ≤ c) : targetNimSeq c (6 * c) = 4 := by
  rw [show 6 * c = 4 * c + (2 * c - 1) + 1 by omega,
    targetNimSeq_row2_pos hc (by omega) (by omega)]; omega

/-- End of Row 3: `targetNimSeq c (8 * c) = 2` for `1 ≤ c`. -/
theorem targetNimSeq_eight_mul {c : ℕ} (hc : 1 ≤ c) : targetNimSeq c (8 * c) = 2 := by
  rw [show 8 * c = 6 * c + (2 * c - 1) + 1 by omega, targetNimSeq_row3 hc (by omega)]; omega

/-- End of Row 4: `targetNimSeq c (10 * c) = 5` for `1 ≤ c`. -/
theorem targetNimSeq_ten_mul {c : ℕ} (hc : 1 ≤ c) : targetNimSeq c (10 * c) = 5 := by
  rw [show 10 * c = 8 * c + (2 * c - 1) + 1 by omega, targetNimSeq_row4 hc (by omega)]; omega

/-- End of Row 5: `targetNimSeq c (12 * c) = 7` for `1 ≤ c`. -/
theorem targetNimSeq_twelve_mul {c : ℕ} (hc : 1 ≤ c) : targetNimSeq c (12 * c) = 7 := by
  rw [show 12 * c = 10 * c + (2 * c - 1) + 1 by omega, targetNimSeq_row5 hc (by omega)]; omega

private lemma xor_one_adj_mod_two {j a : ℕ} (ha : a = 0 ∨ a = 2 ∨ a = 4 ∨ a = 6) :
    a + (j + 1) % 2 = (a + j % 2) ^^^ 1 := by
  rcases Nat.mod_two_eq_zero_or_one j with hj | hj
  · rw [hj, show (j + 1) % 2 = 1 by omega]; rcases ha with rfl | rfl | rfl | rfl <;> decide
  · rw [hj, show (j + 1) % 2 = 0 by omega]; rcases ha with rfl | rfl | rfl | rfl <;> decide

private lemma xor_one_sub_mod_two {j a : ℕ} (ha : a = 3 ∨ a = 5) :
    a - (j + 1) % 2 = (a - j % 2) ^^^ 1 := by
  rcases Nat.mod_two_eq_zero_or_one j with hj | hj
  · rw [hj, show (j + 1) % 2 = 1 by omega]; rcases ha with rfl | rfl <;> decide
  · rw [hj, show (j + 1) % 2 = 0 by omega]; rcases ha with rfl | rfl <;> decide

/-- For `2 ≤ c`, adjacent entries within any row of `targetNimSeq c` (except at row boundaries
`n % (2 * c) = 0` and at the special entry `n % (12 * c) = 4 * c + 1`) differ by bitwise XOR
with `1`. -/
theorem targetNimSeq_succ_eq_xor_one {c n : ℕ} (hc : 2 ≤ c) (hmod2 : n % (2 * c) ≠ 0)
    (hmod12 : n % (12 * c) ≠ 4 * c + 1) :
    targetNimSeq c (n + 1) = targetNimSeq c n ^^^ 1 := by
  have hc1 : 1 ≤ c := by omega
  let k := n / (12 * c); let r := n % (12 * c)
  have hdiv : n = k * (12 * c) + r := by
    have hdm := Nat.div_add_mod n (12 * c)
    change n = n / (12 * c) * (12 * c) + n % (12 * c)
    rw [Nat.mul_comm (n / (12 * c)) (12 * c)]; exact hdm.symm
  have hr_not_end : r % (2 * c) ≠ 0 := by
    rw [Nat.mod_mod_of_dvd n ⟨6, by ring⟩]; exact hmod2
  have hr1 : 1 ≤ r := by
    by_contra hr0; rw [show r = 0 by omega, Nat.zero_mod] at hr_not_end; exact hr_not_end rfl
  have hr2 : r < 12 * c := Nat.mod_lt n (by omega)
  have hr_ne : ∀ a ∈ ([1, 2, 3, 4, 5] : List ℕ), r ≠ a * (2 * c) :=
    fun a _ heq ↦ hr_not_end (by rw [heq, Nat.mul_mod_left])
  have hr_ne2 : r ≠ 2 * c := by simpa using hr_ne 1 (by decide)
  have hr_ne4 : r ≠ 4 * c := fun h ↦ hr_ne 2 (by decide) (by linarith)
  have hr_ne6 : r ≠ 6 * c := fun h ↦ hr_ne 3 (by decide) (by linarith)
  have hr_ne8 : r ≠ 8 * c := fun h ↦ hr_ne 4 (by decide) (by linarith)
  have hr_ne10 : r ≠ 10 * c := fun h ↦ hr_ne 5 (by decide) (by linarith)
  have hr_ne41 : r ≠ 4 * c + 1 := hmod12
  rw [show n + 1 = k * (12 * c) + (r + 1) by omega, hdiv,
    targetNimSeq_mul_twelve_add hc1 (by omega) (by omega),
    targetNimSeq_mul_twelve_add hc1 hr1 (by omega)]
  have hlt1 : targetNimSeq c r < 2 ^ 3 := targetNimSeq_lt_eight hc1 hr1 (by omega)
  have hxor : (8 * k + targetNimSeq c r) ^^^ 1 = 8 * k + (targetNimSeq c r ^^^ 1) := by
    have h := mul_two_pow_add_xor (k₁ := k) (k₂ := 0) (t := 3) hlt1 (b := 1) (by decide)
    rw [show k * 2 ^ 3 = 8 * k by ring, show (k ^^^ 0) * 2 ^ 3 = 8 * k by rw [Nat.xor_zero]; ring,
      show 0 * 2 ^ 3 + 1 = 1 from rfl] at h
    exact h
  rw [hxor]; congr 1
  by_cases h0 : r < 2 * c
  · let j := r - 1
    rw [show r + 1 = (j + 1) + 1 by omega, targetNimSeq_row0 hc1 (by omega),
      show r = j + 1 by omega, targetNimSeq_row0 hc1 (by omega)]
    simpa only [Nat.zero_add] using xor_one_adj_mod_two (j := j) (a := 0) (.inl rfl)
  · by_cases h1 : r < 4 * c
    · let j := r - 1 - 2 * c
      rw [show r + 1 = 2 * c + (j + 1) + 1 by omega, targetNimSeq_row1 hc1 (by omega),
        show r = 2 * c + j + 1 by omega, targetNimSeq_row1 hc1 (by omega)]
      exact xor_one_adj_mod_two (.inr (.inl rfl))
    · by_cases h2 : r < 6 * c
      · let j := r - 1 - 4 * c
        rw [show r + 1 = 4 * c + (j + 1) + 1 by omega,
          targetNimSeq_row2_pos hc1 (by omega) (by omega),
          show r = 4 * c + j + 1 by omega, targetNimSeq_row2_pos hc1 (by omega) (by omega)]
        exact xor_one_sub_mod_two (.inr rfl)
      · by_cases h3 : r < 8 * c
        · let j := r - 1 - 6 * c
          rw [show r + 1 = 6 * c + (j + 1) + 1 by omega, targetNimSeq_row3 hc1 (by omega),
            show r = 6 * c + j + 1 by omega, targetNimSeq_row3 hc1 (by omega)]
          exact xor_one_sub_mod_two (.inl rfl)
        · by_cases h4 : r < 10 * c
          · let j := r - 1 - 8 * c
            rw [show r + 1 = 8 * c + (j + 1) + 1 by omega, targetNimSeq_row4 hc1 (by omega),
              show r = 8 * c + j + 1 by omega, targetNimSeq_row4 hc1 (by omega)]
            exact xor_one_adj_mod_two (.inr (.inr (.inl rfl)))
          · let j := r - 1 - 10 * c
            rw [show r + 1 = 10 * c + (j + 1) + 1 by omega, targetNimSeq_row5 hc1 (by omega),
              show r = 10 * c + j + 1 by omega, targetNimSeq_row5 hc1 (by omega)]
            exact xor_one_adj_mod_two (.inr (.inr (.inr rfl)))

/-- For `2 ≤ c`, first-period row-end XOR identity:
`targetNimSeq c (2 * c) ^^^ targetNimSeq c (12 * c) = 6`. -/
theorem targetNimSeq_two_mul_xor_twelve_mul {c : ℕ} (hc : 2 ≤ c) :
    targetNimSeq c (2 * c) ^^^ targetNimSeq c (12 * c) = 6 := by
  rw [targetNimSeq_two_mul (by omega), targetNimSeq_twelve_mul (by omega)]; decide

/-- For `2 ≤ c`, first-period row-end XOR identity:
`targetNimSeq c (4 * c) ^^^ targetNimSeq c (10 * c) = 6`. -/
theorem targetNimSeq_four_mul_xor_ten_mul {c : ℕ} (hc : 2 ≤ c) :
    targetNimSeq c (4 * c) ^^^ targetNimSeq c (10 * c) = 6 := by
  rw [targetNimSeq_four_mul (by omega), targetNimSeq_ten_mul (by omega)]; decide

/-- For `2 ≤ c`, first-period row-end XOR identity:
`targetNimSeq c (6 * c) ^^^ targetNimSeq c (8 * c) = 6`. -/
theorem targetNimSeq_six_mul_xor_eight_mul {c : ℕ} (hc : 2 ≤ c) :
    targetNimSeq c (6 * c) ^^^ targetNimSeq c (8 * c) = 6 := by
  rw [targetNimSeq_six_mul (by omega), targetNimSeq_eight_mul (by omega)]; decide

/-- Paired cancellation identity for four-part options `(n, n, m + 1, m + 1)` and
`(n + 1, n + 1, m, m)`. -/
theorem targetNimSeq_ob3_1 (c n m : ℕ) :
    targetNimSeq c n ^^^ targetNimSeq c n ^^^
        targetNimSeq c (m + 1) ^^^ targetNimSeq c (m + 1) =
      targetNimSeq c (n + 1) ^^^ targetNimSeq c (n + 1) ^^^
        targetNimSeq c m ^^^ targetNimSeq c m := by simp

/-- For `2 ≤ c` and `1 ≤ a`, the last entry `2 * a * c` of any row equals the entry two steps
earlier `2 * a * c - 2`. -/
theorem targetNimSeq_two_mul_eq_sub_two {c a : ℕ} (hc : 2 ≤ c) (ha : 1 ≤ a) :
    targetNimSeq c (2 * a * c) = targetNimSeq c (2 * a * c - 2) := by
  have hc1 : 1 ≤ c := by omega
  let k := (a - 1) / 6; let b := (a - 1) % 6
  have ha_eq : a = 6 * k + (b + 1) := by dsimp only [k, b]; have := Nat.div_add_mod (a - 1) 6; omega
  have hb : b < 6 := Nat.mod_lt _ (by decide)
  have hb_lo : 4 ≤ 2 * (b + 1) * c := by nlinarith
  have hb_hi : 2 * (b + 1) * c ≤ 12 * c := by nlinarith
  have hmul : 2 * a * c = k * (12 * c) + 2 * (b + 1) * c := by rw [ha_eq]; ring
  rw [show targetNimSeq c (2 * a * c) = 8 * k + targetNimSeq c (2 * (b + 1) * c) by
      rw [hmul, targetNimSeq_mul_twelve_add hc1 (by omega) hb_hi],
    show targetNimSeq c (2 * a * c - 2) = 8 * k + targetNimSeq c (2 * (b + 1) * c - 2) by
      rw [show 2 * a * c - 2 = k * (12 * c) + (2 * (b + 1) * c - 2) by omega,
        targetNimSeq_mul_twelve_add hc1 (by omega) (by omega)]]
  congr 1
  rcases (by omega : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5) with
    hb0 | hb0 | hb0 | hb0 | hb0 | hb0 <;> rw [hb0]
  · simp only [Nat.zero_add, Nat.mul_one]
    rw [show 2 * c - 2 = (2 * c - 3) + 1 by omega, targetNimSeq_two_mul hc1,
      targetNimSeq_row0 hc1 (by omega)]; omega
  · rw [show 2 * (1 + 1) * c - 2 = 2 * c + (2 * c - 3) + 1 by omega,
      show 2 * (1 + 1) * c = 4 * c by ring, targetNimSeq_four_mul hc1,
      targetNimSeq_row1 hc1 (by omega)]; omega
  · rw [show 2 * (2 + 1) * c - 2 = 4 * c + (2 * c - 3) + 1 by omega,
      show 2 * (2 + 1) * c = 6 * c by ring, targetNimSeq_six_mul hc1,
      targetNimSeq_row2_pos hc1 (by omega) (by omega)]; omega
  · rw [show 2 * (3 + 1) * c - 2 = 6 * c + (2 * c - 3) + 1 by omega,
      show 2 * (3 + 1) * c = 8 * c by ring, targetNimSeq_eight_mul hc1,
      targetNimSeq_row3 hc1 (by omega)]; omega
  · rw [show 2 * (4 + 1) * c - 2 = 8 * c + (2 * c - 3) + 1 by omega,
      show 2 * (4 + 1) * c = 10 * c by ring, targetNimSeq_ten_mul hc1,
      targetNimSeq_row4 hc1 (by omega)]; omega
  · rw [show 2 * (5 + 1) * c - 2 = 10 * c + (2 * c - 3) + 1 by omega,
      show 2 * (5 + 1) * c = 12 * c by ring, targetNimSeq_twelve_mul hc1,
      targetNimSeq_row5 hc1 (by omega)]; omega

/-- For `2 ≤ c` and `1 ≤ a`, three-part row-end shift identity for `(n, n, 2 * a * c)` and
`(n + 1, n + 1, 2 * a * c - 2)`. -/
theorem targetNimSeq_ob3_2 {c a : ℕ} (hc : 2 ≤ c) (ha : 1 ≤ a) (n : ℕ) :
    targetNimSeq c n ^^^ targetNimSeq c n ^^^ targetNimSeq c (2 * a * c) =
      targetNimSeq c (n + 1) ^^^ targetNimSeq c (n + 1) ^^^ targetNimSeq c (2 * a * c - 2) := by
  simp [targetNimSeq_two_mul_eq_sub_two hc ha]

/-- For `2 ≤ c` and `a % 6 ≠ 2`, the first entry `2 * a * c + 1` of row `a` equals the entry two
steps later `2 * a * c + 3`. -/
theorem targetNimSeq_two_mul_add_one_eq_add_three {c a : ℕ} (hc : 2 ≤ c) (ha : a % 6 ≠ 2) :
    targetNimSeq c (2 * a * c + 1) = targetNimSeq c (2 * a * c + 3) := by
  have hc1 : 1 ≤ c := by omega
  let k := a / 6; let b := a % 6
  have ha_eq : a = 6 * k + b := by dsimp only [k, b]; have := Nat.div_add_mod a 6; linarith
  have hb : b ≤ 5 := by dsimp only [b]; omega
  rw [show 2 * a * c + 1 = k * (12 * c) + (2 * b * c + 1) by rw [ha_eq]; ring,
    show 2 * a * c + 3 = k * (12 * c) + (2 * b * c + 3) by rw [ha_eq]; ring,
    targetNimSeq_mul_twelve_add hc1 (by omega) (by nlinarith),
    targetNimSeq_mul_twelve_add hc1 (by omega) (by nlinarith)]
  congr 1
  rcases (by dsimp only [b] at ha ⊢; omega : b = 0 ∨ b = 1 ∨ b = 3 ∨ b = 4 ∨ b = 5) with
    hb0 | hb0 | hb0 | hb0 | hb0 <;> rw [hb0]
  · simp only [Nat.mul_zero, Nat.zero_mul, Nat.zero_add]
    rw [targetNimSeq_row0 hc1 (j := 0) (by omega), targetNimSeq_row0 hc1 (j := 2) (by omega)]
  · rw [show 2 * 1 * c + 1 = 2 * c + 0 + 1 by omega, show 2 * 1 * c + 3 = 2 * c + 2 + 1 by omega,
      targetNimSeq_row1 hc1 (j := 0) (by omega), targetNimSeq_row1 hc1 (j := 2) (by omega)]
  · rw [show 2 * 3 * c + 1 = 6 * c + 0 + 1 by omega, show 2 * 3 * c + 3 = 6 * c + 2 + 1 by omega,
      targetNimSeq_row3 hc1 (j := 0) (by omega), targetNimSeq_row3 hc1 (j := 2) (by omega)]
  · rw [show 2 * 4 * c + 1 = 8 * c + 0 + 1 by omega, show 2 * 4 * c + 3 = 8 * c + 2 + 1 by omega,
      targetNimSeq_row4 hc1 (j := 0) (by omega), targetNimSeq_row4 hc1 (j := 2) (by omega)]
  · rw [show 2 * 5 * c + 1 = 10 * c + 0 + 1 by omega, show 2 * 5 * c + 3 = 10 * c + 2 + 1 by omega,
      targetNimSeq_row5 hc1 (j := 0) (by omega), targetNimSeq_row5 hc1 (j := 2) (by omega)]

/-- For `2 ≤ c` and `a % 6 ≠ 2`, three-part row-start shift identity for `(n + 1, n + 1,
2 * a * c + 1)` and `(n, n, 2 * a * c + 3)`. -/
theorem targetNimSeq_ob3_3 {c a : ℕ} (hc : 2 ≤ c) (ha : a % 6 ≠ 2) (n : ℕ) :
    targetNimSeq c (n + 1) ^^^ targetNimSeq c (n + 1) ^^^ targetNimSeq c (2 * a * c + 1) =
      targetNimSeq c n ^^^ targetNimSeq c n ^^^ targetNimSeq c (2 * a * c + 3) := by
  simp [targetNimSeq_two_mul_add_one_eq_add_three hc ha]

/-- For `2 ≤ c` and `a % 6 = 2`, the second entry `2 * a * c + 2` of the third row of a period
equals the entry two steps later `2 * a * c + 4`. -/
theorem targetNimSeq_two_mul_add_two_eq_add_four {c a : ℕ} (hc : 2 ≤ c) (ha : a % 6 = 2) :
    targetNimSeq c (2 * a * c + 2) = targetNimSeq c (2 * a * c + 4) := by
  have hc1 : 1 ≤ c := by omega
  let k := a / 6
  have ha_eq : a = 6 * k + 2 := by dsimp only [k]; have := Nat.div_add_mod a 6; omega
  rw [show 2 * a * c + 2 = k * (12 * c) + (4 * c + 1 + 1) by rw [ha_eq]; ring,
    show 2 * a * c + 4 = k * (12 * c) + (4 * c + 3 + 1) by rw [ha_eq]; ring,
    targetNimSeq_mul_twelve_add hc1 (by omega) (by omega),
    targetNimSeq_mul_twelve_add hc1 (by omega) (by omega),
    targetNimSeq_row2_pos hc1 le_rfl (by omega),
    targetNimSeq_row2_pos hc1 (by decide) (by omega)]

/-- For `2 ≤ c` and `a % 6 = 2`, three-part shift identity on the second entry of the third row. -/
theorem targetNimSeq_ob3_4 {c a : ℕ} (hc : 2 ≤ c) (ha : a % 6 = 2) (n : ℕ) :
    targetNimSeq c (n + 1) ^^^ targetNimSeq c (n + 1) ^^^ targetNimSeq c (2 * a * c + 2) =
      targetNimSeq c n ^^^ targetNimSeq c n ^^^ targetNimSeq c (2 * a * c + 4) := by
  simp [targetNimSeq_two_mul_add_two_eq_add_four hc ha]

/-! ### 5. Nim-Sets -/

/-- The nim-set `nimSet n p C` ($\mathcal{N}(n, p, \mathcal{C})$), consisting of all option
nim-values arising from partitioning a pile of `n` tokens into `p` positive piles under cut-set
`C`. -/
def nimSet (n p : ℕ) (C : Set ℕ) : Set ℕ :=
  {v : ℕ | ∃ O : List ℕ, IsPartitionOf O n p ∧ optionNimVal C O = v}

/-- Definitional unfolding of `nimSet`. -/
lemma nimSet_def (n p : ℕ) (C : Set ℕ) :
    nimSet n p C = {v : ℕ | ∃ O : List ℕ, IsPartitionOf O n p ∧ optionNimVal C O = v} := rfl

/-- Membership characterization for `nimSet n p C`. -/
@[simp, grind =]
theorem mem_nimSet_iff {n p : ℕ} {C : Set ℕ} {v : ℕ} :
    v ∈ nimSet n p C ↔ ∃ O : List ℕ, IsPartitionOf O n p ∧ optionNimVal C O = v := .rfl

/-- When `n < p`, no `p`-part positive partition of `n` exists, so `nimSet n p C = ∅`. -/
theorem nimSet_eq_empty_of_lt {n p : ℕ} (C : Set ℕ) (h : n < p) : nimSet n p C = ∅ := by
  ext v; simp only [mem_nimSet_iff, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
  intro O hO; have hle := hO.le_sum; omega

/-- When `0 < n`, `nimSet n 0 C = ∅`. -/
theorem nimSet_zero_right {n : ℕ} (C : Set ℕ) (hn : 0 < n) : nimSet n 0 C = ∅ := by
  ext v; simp only [mem_nimSet_iff, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
  intro O ⟨hlen, _, hsum⟩; rw [List.length_eq_zero_iff] at hlen; subst hlen; simp at hsum; omega

/-- For `1 ≤ n`, `nimSet n 1 C` is the singleton `{cutGrundy C n}`. -/
@[simp, grind =]
theorem nimSet_one {n : ℕ} (C : Set ℕ) (hn : 1 ≤ n) : nimSet n 1 C = {cutGrundy C n} := by
  ext v; simp only [mem_nimSet_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨O, hO, hv⟩ ↦ ?_, fun hv ↦ ⟨[n], isPartitionOf_singleton hn, by simp [hv]⟩⟩
  obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hO.length_eq
  have hsum := hO.sum_eq; simp only [List.sum_cons, List.sum_nil, Nat.add_zero] at hsum
  subst hsum; simpa using hv.symm

/-- Every nim-set `nimSet n p C` is finite. -/
theorem finite_nimSet (n p : ℕ) (C : Set ℕ) : (nimSet n p C).Finite := by
  have heq : nimSet n p C = optionNimVal C '' {O : List ℕ | IsPartitionOf O n p} := by
    ext v; simp [nimSet]
  rw [heq]
  refine finite_image_foldr_xor (n := n + 1) ?_ (cutGrundy C)
  intro O hO h hh; have hle := List.le_sum_of_mem hh; rw [hO.sum_eq] at hle; omega

/-- The union `⋃ d ∈ C, nimSet n (d + 1) C` is finite for every cut-set `C`. -/
theorem finite_biUnion_nimSet (C : Set ℕ) (n : ℕ) :
    (⋃ d ∈ C, nimSet n (d + 1) C).Finite := by
  refine ((Finset.range (n + 1)).finite_toSet.biUnion fun p _ ↦ finite_nimSet n p C).subset ?_
  intro v hv; simp only [Set.mem_iUnion, exists_prop] at hv
  obtain ⟨d, _, O, hO, hval⟩ := hv; have hle := hO.le_sum
  exact Set.mem_biUnion (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega))) ⟨O, hO, hval⟩

/-- When every element of `C` is positive, `cutGrundy C n` is the `mex` of the union of nim-sets
`nimSet n (d + 1) C` over `d ∈ C`. -/
theorem cutGrundy_eq_mex_iUnion_nimSet {C : Set ℕ} (hC : ∀ d ∈ C, 1 ≤ d) (n : ℕ) :
    cutGrundy C n = Nat.mex (⋃ d ∈ C, nimSet n (d + 1) C) (finite_biUnion_nimSet C n) := by
  rw [cutGrundy_eq_mex]; refine Nat.mex_congr ?_; ext v
  simp only [Set.mem_image, mem_cutOptions_iff, isCutOption_iff_of_pos hC, Set.mem_iUnion,
    mem_nimSet_iff, exists_prop]
  exact ⟨fun ⟨O, ⟨d, hd, hO⟩, hv⟩ ↦ ⟨d, hd, O, hO, hv⟩,
    fun ⟨d, hd, O, hO, hv⟩ ↦ ⟨O, ⟨d, hd, hO⟩, hv⟩⟩

/-- For a two-element positive cut-set `{a, b}`, `cutGrundy {a, b} n` is the `mex` of
`nimSet n (a + 1) {a, b} ∪ nimSet n (b + 1) {a, b}`. -/
theorem cutGrundy_pair_eq_mex {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (n : ℕ) :
    cutGrundy {a, b} n =
      Nat.mex (nimSet n (a + 1) {a, b} ∪ nimSet n (b + 1) {a, b})
        ((finite_nimSet n (a + 1) {a, b}).union (finite_nimSet n (b + 1) {a, b})) := by
  have hpos : ∀ d ∈ ({a, b} : Set ℕ), 1 ≤ d := by rintro d (rfl | rfl) <;> assumption
  rw [cutGrundy_eq_mex_iUnion_nimSet hpos n]; refine Nat.mex_congr ?_; ext v; simp

/-! ### 6. Entering and Exiting Partitions, Floor/Ceiling, and Remainder Compression -/

/-- A positive integer `n` is an *innumber* for parameter `c` if `n ≡ 1 [MOD 2 * c]` or
`n ≡ 4 * c + 2 [MOD 12 * c]`. -/
def IsInnumber (c n : ℕ) : Prop :=
  0 < n ∧ (n % (2 * c) = 1 ∨ n % (12 * c) = 4 * c + 2)

/-- A positive integer `n` is an *outnumber* for parameter `c` if `n ≡ 0 [MOD 2 * c]` or
`n ≡ 4 * c + 1 [MOD 12 * c]`. -/
def IsOutnumber (c n : ℕ) : Prop :=
  0 < n ∧ (n % (2 * c) = 0 ∨ n % (12 * c) = 4 * c + 1)

/-- Computable decidability instance for `IsInnumber c n`. -/
instance instDecidableIsInnumber (c n : ℕ) : Decidable (IsInnumber c n) :=
  inferInstanceAs (Decidable (0 < n ∧ (n % (2 * c) = 1 ∨ n % (12 * c) = 4 * c + 2)))

/-- Computable decidability instance for `IsOutnumber c n`. -/
instance instDecidableIsOutnumber (c n : ℕ) : Decidable (IsOutnumber c n) :=
  inferInstanceAs (Decidable (0 < n ∧ (n % (2 * c) = 0 ∨ n % (12 * c) = 4 * c + 1)))

/-- An option `O` is an *entering partition* if every part of `O` is an innumber. -/
def IsEnteringPartition (c : ℕ) (O : List ℕ) : Prop :=
  ∀ h ∈ O, IsInnumber c h

/-- An option `O` is an *exiting partition* if every part of `O` is an outnumber. -/
def IsExitingPartition (c : ℕ) (O : List ℕ) : Prop :=
  ∀ h ∈ O, IsOutnumber c h

/-- An option `O` is an *intermediate partition* if it is neither entering nor exiting. -/
def IsIntermediatePartition (c : ℕ) (O : List ℕ) : Prop :=
  ¬ IsEnteringPartition c O ∧ ¬ IsExitingPartition c O

/-- Definitional unfolding of `IsInnumber`. -/
lemma isInnumber_def (c n : ℕ) :
    IsInnumber c n = (0 < n ∧ (n % (2 * c) = 1 ∨ n % (12 * c) = 4 * c + 2)) := rfl

/-- Characterization of `IsInnumber`. -/
@[simp, grind =]
theorem isInnumber_iff {c n : ℕ} :
    IsInnumber c n ↔ 0 < n ∧ (n % (2 * c) = 1 ∨ n % (12 * c) = 4 * c + 2) := .rfl

/-- Definitional unfolding of `IsOutnumber`. -/
lemma isOutnumber_def (c n : ℕ) :
    IsOutnumber c n = (0 < n ∧ (n % (2 * c) = 0 ∨ n % (12 * c) = 4 * c + 1)) := rfl

/-- Characterization of `IsOutnumber`. -/
@[simp, grind =]
theorem isOutnumber_iff {c n : ℕ} :
    IsOutnumber c n ↔ 0 < n ∧ (n % (2 * c) = 0 ∨ n % (12 * c) = 4 * c + 1) := .rfl

/-- Definitional unfolding of `IsEnteringPartition`. -/
lemma isEnteringPartition_def (c : ℕ) (O : List ℕ) :
    IsEnteringPartition c O = ∀ h ∈ O, IsInnumber c h := rfl

/-- Characterization of `IsEnteringPartition`. -/
@[simp, grind =]
theorem isEnteringPartition_iff {c : ℕ} {O : List ℕ} :
    IsEnteringPartition c O ↔ ∀ h ∈ O, IsInnumber c h := .rfl

/-- Definitional unfolding of `IsExitingPartition`. -/
lemma isExitingPartition_def (c : ℕ) (O : List ℕ) :
    IsExitingPartition c O = ∀ h ∈ O, IsOutnumber c h := rfl

/-- Characterization of `IsExitingPartition`. -/
@[simp, grind =]
theorem isExitingPartition_iff {c : ℕ} {O : List ℕ} :
    IsExitingPartition c O ↔ ∀ h ∈ O, IsOutnumber c h := .rfl

/-- Definitional unfolding of `IsIntermediatePartition`. -/
lemma isIntermediatePartition_def (c : ℕ) (O : List ℕ) :
    IsIntermediatePartition c O = (¬ IsEnteringPartition c O ∧ ¬ IsExitingPartition c O) := rfl

/-- Characterization of `IsIntermediatePartition`. -/
@[simp, grind =]
theorem isIntermediatePartition_iff {c : ℕ} {O : List ℕ} :
    IsIntermediatePartition c O ↔ ¬ IsEnteringPartition c O ∧ ¬ IsExitingPartition c O := .rfl

/-- For `2 ≤ c`, `1` is an innumber. -/
theorem isInnumber_one {c : ℕ} (hc : 2 ≤ c) : IsInnumber c 1 :=
  ⟨by decide, .inl (Nat.mod_eq_of_lt (by omega))⟩

/-- Every positive multiple `2 * a * c` (`1 ≤ c`, `1 ≤ a`) is an outnumber. -/
theorem isOutnumber_two_mul {c a : ℕ} (hc : 1 ≤ c) (ha : 1 ≤ a) :
    IsOutnumber c (2 * a * c) := by
  refine ⟨by nlinarith, .inl ?_⟩
  rw [show 2 * a * c = a * (2 * c) by ring, Nat.mul_mod_left]

/-- Nonemptiness witness for the filtered finset of innumbers in `[1, h]`. -/
lemma inFloor_nonempty {c h : ℕ} (hc : 2 ≤ c) (hh : 1 ≤ h) :
    ((Finset.Icc 1 h).filter (IsInnumber c)).Nonempty :=
  ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hh⟩, isInnumber_one hc⟩⟩

/-- Nonemptiness witness for the filtered finset of outnumbers in `[h, h + 2 * c]`. -/
lemma outCeil_nonempty {c h : ℕ} (hc : 2 ≤ c) (hh : 1 ≤ h) :
    ((Finset.Icc h (h + 2 * c)).filter (IsOutnumber c)).Nonempty := by
  let q := (h - 1) / (2 * c)
  refine ⟨2 * (q + 1) * c, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ?_,
    isOutnumber_two_mul (by omega) (Nat.le_add_left 1 q)⟩⟩
  have hdiv : 2 * c * q + (h - 1) % (2 * c) = h - 1 := Nat.div_add_mod (h - 1) (2 * c)
  have hmod : (h - 1) % (2 * c) < 2 * c := Nat.mod_lt _ (by omega)
  have hmul : 2 * (q + 1) * c = 2 * c * q + 2 * c := by ring
  omega

/-- Computable *innumber floor* `inFloor c h` ($\lfloor h \rfloor$): for `2 ≤ c` and `1 ≤ h`, the
greatest innumber `≤ h`, and `0` otherwise. -/
def inFloor (c h : ℕ) : ℕ :=
  if hch : 2 ≤ c ∧ 1 ≤ h then
    ((Finset.Icc 1 h).filter (IsInnumber c)).max' (inFloor_nonempty hch.1 hch.2)
  else 0

/-- Computable *outnumber ceiling* `outCeil c h` ($\lceil h \rceil$): for `2 ≤ c` and `1 ≤ h`, the
least outnumber `≥ h`, and `0` otherwise. -/
def outCeil (c h : ℕ) : ℕ :=
  if hch : 2 ≤ c ∧ 1 ≤ h then
    ((Finset.Icc h (h + 2 * c)).filter (IsOutnumber c)).min' (outCeil_nonempty hch.1 hch.2)
  else 0

/-- Extremal specification of `inFloor c h` for `2 ≤ c` and `1 ≤ h`: `inFloor c h` is an innumber
at most `h` and is greatest among all innumbers `≤ h`. -/
theorem inFloor_spec {c h : ℕ} (hc : 2 ≤ c) (hh : 1 ≤ h) :
    IsInnumber c (inFloor c h) ∧ inFloor c h ≤ h ∧
      ∀ m, IsInnumber c m → m ≤ h → m ≤ inFloor c h := by
  have heq : inFloor c h =
      ((Finset.Icc 1 h).filter (IsInnumber c)).max' (inFloor_nonempty hc hh) := by
    unfold inFloor
    split_ifs with hch
    · rfl
    · exact (hch ⟨hc, hh⟩).elim
  rw [heq]
  obtain ⟨hIcc, hin⟩ := Finset.mem_filter.mp
    (Finset.max'_mem ((Finset.Icc 1 h).filter (IsInnumber c)) (inFloor_nonempty hc hh))
  refine ⟨hin, (Finset.mem_Icc.mp hIcc).2, fun m hm hmh ↦ ?_⟩
  exact Finset.le_max' _ m (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm.1, hmh⟩, hm⟩)

/-- Extremal specification of `outCeil c h` for `2 ≤ c` and `1 ≤ h`: `outCeil c h` is an outnumber
at least `h` and is least among all outnumbers `≥ h`. -/
theorem outCeil_spec {c h : ℕ} (hc : 2 ≤ c) (hh : 1 ≤ h) :
    IsOutnumber c (outCeil c h) ∧ h ≤ outCeil c h ∧
      ∀ m, IsOutnumber c m → h ≤ m → outCeil c h ≤ m := by
  have heq : outCeil c h =
      ((Finset.Icc h (h + 2 * c)).filter (IsOutnumber c)).min' (outCeil_nonempty hc hh) := by
    unfold outCeil
    split_ifs with hch
    · rfl
    · exact (hch ⟨hc, hh⟩).elim
  rw [heq]
  obtain ⟨hIcc, hout⟩ := Finset.mem_filter.mp
    (Finset.min'_mem ((Finset.Icc h (h + 2 * c)).filter (IsOutnumber c)) (outCeil_nonempty hc hh))
  obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hIcc
  refine ⟨hout, hlo, fun m hm hhm ↦ ?_⟩
  by_cases hmhi : m ≤ h + 2 * c
  · exact Finset.min'_le _ m (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hhm, hmhi⟩, hm⟩)
  · omega

/-- The *partition floor* `partFloor c O` ($\lfloor O \rfloor$), mapping each part via `inFloor c`
with the three-part adjustment `[a - 1, b - 1, d]` whenever `[a, b, d] = O.map (inFloor c)` has all
three entries congruent to `2` modulo `2 * c`. -/
def partFloor (c : ℕ) (O : List ℕ) : List ℕ :=
  match O.map (inFloor c) with
  | [a, b, d] =>
    if a % (2 * c) = 2 ∧ b % (2 * c) = 2 ∧ d % (2 * c) = 2 then [a - 1, b - 1, d] else [a, b, d]
  | fl => fl

/-- The *partition ceiling* `partCeil c O` ($\lceil O \rceil$), mapping each part via
`outCeil c`. -/
def partCeil (c : ℕ) (O : List ℕ) : List ℕ :=
  O.map (outCeil c)

/-- Equivalence relation `PartEquiv c O₁ O₂` ($O_1 \sim O_2$) holding when `partFloor c O₁ =
partFloor c O₂`. -/
def PartEquiv (c : ℕ) (O₁ O₂ : List ℕ) : Prop :=
  partFloor c O₁ = partFloor c O₂

/-- Definitional unfolding of `partFloor`. -/
lemma partFloor_def (c : ℕ) (O : List ℕ) :
    partFloor c O =
      match O.map (inFloor c) with
      | [a, b, d] =>
        if a % (2 * c) = 2 ∧ b % (2 * c) = 2 ∧ d % (2 * c) = 2 then [a - 1, b - 1, d]
        else [a, b, d]
      | fl => fl := rfl

/-- Definitional unfolding of `partCeil`. -/
lemma partCeil_def (c : ℕ) (O : List ℕ) : partCeil c O = O.map (outCeil c) := rfl

/-- Definitional unfolding of `PartEquiv`. -/
lemma partEquiv_def (c : ℕ) (O₁ O₂ : List ℕ) :
    PartEquiv c O₁ O₂ = (partFloor c O₁ = partFloor c O₂) := rfl

/-- Characterization of `PartEquiv`. -/
@[simp, grind =]
theorem partEquiv_iff {c : ℕ} {O₁ O₂ : List ℕ} :
    PartEquiv c O₁ O₂ ↔ partFloor c O₁ = partFloor c O₂ := .rfl

/-- `PartEquiv c` is an equivalence relation on `List ℕ`. -/
theorem partEquiv_equivalence (c : ℕ) : Equivalence (PartEquiv c) where
  refl _ := rfl
  symm h := h.symm
  trans h₁ h₂ := h₁.trans h₂

/-- The remainder compression map `remMap c r` ($r \mapsto r'$) sending `[1, 2 * c]` onto
`{1, 2, 3, 4, 5, 6}` while preserving endpoints `1, 2, 2 * c - 1, 2 * c` and interior parity. -/
def remMap (c r : ℕ) : ℕ :=
  if r = 1 then 1
  else if r = 2 then 2
  else if r = 2 * c - 1 then 5
  else if r = 2 * c then 6
  else if r % 2 = 1 then 3
  else 4

/-- The shifted remainder-compression map `phiMap c p n` ($\phi_p(n)$) reducing `{1, 2 * c}` pile
totals with `p` parts to `{1, 6}` pile totals with `p` parts. -/
def phiMap (c p n : ℕ) : ℕ :=
  6 * ((n - p) / (2 * c)) + remMap c ((n - p) % (2 * c) + 1) + p - 1

/-- Definitional unfolding of `remMap`. -/
lemma remMap_def (c r : ℕ) :
    remMap c r =
      if r = 1 then 1
      else if r = 2 then 2
      else if r = 2 * c - 1 then 5
      else if r = 2 * c then 6
      else if r % 2 = 1 then 3
      else 4 := rfl

/-- Definitional unfolding of `phiMap`. -/
lemma phiMap_def (c p n : ℕ) :
    phiMap c p n = 6 * ((n - p) / (2 * c)) + remMap c ((n - p) % (2 * c) + 1) + p - 1 := rfl

/-- Evaluation of `phiMap c p` on `2 * c * q + r + p - 1` for `1 ≤ p` and `1 ≤ r ≤ 2 * c`. -/
theorem phiMap_mul_add {c p q r : ℕ} (hp : 1 ≤ p) (hr1 : 1 ≤ r) (hr2 : r ≤ 2 * c) :
    phiMap c p (2 * c * q + r + p - 1) = 6 * q + remMap c r + p - 1 := by
  unfold phiMap
  have harg : 2 * c * q + r + p - 1 = (r - 1 + 2 * c * q) + p := by
    have : 1 ≤ p ∧ 1 ≤ r := ⟨hp, hr1⟩
    omega
  have hlt : r - 1 < 2 * c := by omega
  rw [harg, Nat.add_sub_cancel, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hlt,
    Nat.zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt, Nat.sub_add_cancel hr1]

end Papers.arxiv_2203_02457
