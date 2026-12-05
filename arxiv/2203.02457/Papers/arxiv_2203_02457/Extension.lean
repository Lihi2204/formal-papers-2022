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

public import Papers.arxiv_2203_02457.KnownResults
public import Papers.arxiv_2203_02457.MainTheorem

import Mathlib.Order.Lattice.Nat

/-!
# Even Cut-Set Extension, Unconditional Partition Theorems, and Open Cut-Set Families

This module completes the formalization of `arXiv:2203.02457v1` under standard Lean axioms:

1. **Unconditional entering/exiting partition theorems and Lemma 12 counterexample**:
   discharges the inductive hypothesis on `cutGrundy {1, 2 * c}` across all Section 4 theorems using
   `cutGrundy_one_two_mul_eq_targetNimSeq`, including the unconditional counterexample
   `counterexample_entering_lemma` to the unguarded statement of Lemma 12 and its sharp repair
   `exists_nonEntering_or_mem_one_partition_eq_nimVal`.
2. **Section 6 extension to general even cut-sets**:
   proves the parity-two part-reduction inclusion `nimSet_add_two_subset` and the general collapse
   theorem `cutGrundy_insert_one_image_two_mul` / `cutGrundy_insert_one_range_two_mul` reducing
   $\mathcal{C}_1 = \{1, 2c_1, 2c_2, \dots\}$ ($c_i \ge 2$) to $\{1, 2c\}$ with $c = \min_i c_i$.
3. **Section 7 open problems and intended-domain non-vacuity**:
   defines the open `Prop` conjectures `FamilyAConjecture`, `FamilyBConjecture`, and
   `FamilyCConjecture` for the remaining unknown cut-set families, establishes unconditional special
   cases and conditional arithmetic-periodicity consequences, and verifies joint intended-domain
   inhabitation on the infinite cut-set $\{1, 4, 6, 8, \dots\}$.

## Main declarations

- **Unconditional Section 4 partition theorems (`2 ≤ c`)**:
  `exists_partition_nimVal_xor_one_of_not_entering`,
  `exists_partition_nimVal_xor_one_of_not_exiting`,
  `optionNimVal_eq_or_xor_one_of_partEquiv`,
  `exists_partition_optionNimVal_eq_of_between_floor_ceil`,
  `exists_nonExiting_partition_eq_nimVal`, `mem_nimSet_succ_xor_one`,
  `counterexample_entering_lemma`, `exists_nonEntering_or_mem_one_partition_eq_nimVal`,
  `nimSet_succ_succ_eq`.
- **Section 6 even cut-set extension**:
  `nimSet_add_two_subset`, `nimSet_add_two_mul_subset`,
  `cutGrundy_insert_one_image_two_mul`, `cutGrundy_insert_one_range_two_mul`,
  `cutGrundy_insert_one_even_set`, `isArithPeriodicWith_cutGrundy_insert_one_image_two_mul`.
- **Section 7 open conjectures & intended-domain checks**:
  `IsUltimatelyArithPeriodic`, `IsEvenCutPart`, `IsOddCutPart`,
  `FamilyAConjecture`, `cutGrundy_familyA_singleton`,
  `FamilyBConjecture`, `isArithPeriodicWith_of_familyBConjecture`,
  `FamilyCConjecture`, `intendedDomain_infiniteEvenCutSet_example`.

## Source correspondence

- `main.tex` (`arXiv:2203.02457v1`):
  - Section 4, Lemma 7, Corollary 9, Lemma 10, Corollary 11, Lemma 12, and
    Corollary 13, unconditional forms.
  - Section 6, Lemma 18 and Theorem 19:
    `nimSet_add_two_subset`, `cutGrundy_insert_one_image_two_mul`,
    `cutGrundy_insert_one_range_two_mul`, `cutGrundy_insert_one_even_set`.
  - Section 7, Family A Conjecture 1, Family B Conjecture 2, and Family C Conjecture 3:
    `FamilyAConjecture`, `FamilyBConjecture`, `FamilyCConjecture`.

## Formalization Notes

- Section 4, Lemma 12: `counterexample_entering_lemma` establishes
  unconditionally for every `c ≥ 2` that `O = [12 * c + 1, 24 * c + 1, 48 * c + 1, 96 * c + 1]` is a
  `4`-part entering partition of `15 * (12 * c) + 4` without `1` whose `optionNimVal {1, 2 * c}`
  value (`120`) is not attained by any non-entering `4`-part partition of `15 * (12 * c) + 4`. The
  sharp repaired theorem `exists_nonEntering_or_mem_one_partition_eq_nimVal` proves unconditionally
  that a distinct replacement partition exists that is either non-entering or contains `1`.
-/

@[expose] public section

namespace Papers.arxiv_2203_02457

/-! ### 1. Unconditional Entering/Exiting Partition Theorems and Lemma 12 Counterexample -/

/-- Unconditional form of the non-entering single-step shift: for `2 ≤ c` and `2 ≤ p`, every
non-entering `p`-part partition `O` of `n + 1` differs in nim-value by `^^^ 1` from some `p`-part
partition `O'` of `n`. -/
theorem exists_partition_nimVal_xor_one_of_not_entering {c n p : ℕ} {O : List ℕ}
    (hc : 2 ≤ c) (hp : 2 ≤ p) (hO : IsPartitionOf O (n + 1) p)
    (hnot : ¬ IsEnteringPartition c O) :
    ∃ O', IsPartitionOf O' n p ∧
      optionNimVal {1, 2 * c} O = optionNimVal {1, 2 * c} O' ^^^ 1 :=
  exists_partition_nimVal_xor_one_of_not_entering_le hc hp
    (fun _ hm _ ↦ cutGrundy_one_two_mul_eq_targetNimSeq hc hm) hO hnot

/-- Unconditional form of the non-exiting single-step shift: for `2 ≤ c` and `2 ≤ p`, every
non-exiting `p`-part partition `O` of `n` differs in nim-value by `^^^ 1` from some `p`-part
partition `O'` of `n + 1`. -/
theorem exists_partition_nimVal_xor_one_of_not_exiting {c n p : ℕ} {O : List ℕ}
    (hc : 2 ≤ c) (hp : 2 ≤ p) (hO : IsPartitionOf O n p) (hnot : ¬ IsExitingPartition c O) :
    ∃ O', IsPartitionOf O' (n + 1) p ∧
      optionNimVal {1, 2 * c} O' = optionNimVal {1, 2 * c} O ^^^ 1 :=
  exists_partition_nimVal_xor_one_of_not_exiting_le hc hp
    (fun _ hm _ ↦ cutGrundy_one_two_mul_eq_targetNimSeq hc hm) hO hnot

/-- Unconditional floor-equivalence nim-value law: for `2 ≤ c`, partitions `O` of `n` and `O'` of
`n'` with `PartEquiv c O O'` have the same number of parts, equal nim-values when `n % 2 = n' % 2`,
and nim-values differing by `^^^ 1` otherwise. -/
theorem optionNimVal_eq_or_xor_one_of_partEquiv {c n n' p p' : ℕ} {O O' : List ℕ}
    (hc : 2 ≤ c) (hO : IsPartitionOf O n p) (hO' : IsPartitionOf O' n' p')
    (heqv : PartEquiv c O O') :
    p = p' ∧ optionNimVal {1, 2 * c} O =
      if n % 2 = n' % 2 then optionNimVal {1, 2 * c} O' else optionNimVal {1, 2 * c} O' ^^^ 1 :=
  optionNimVal_eq_or_xor_one_of_partEquiv_le hc
    (fun _ hm _ ↦ cutGrundy_one_two_mul_eq_targetNimSeq hc hm) hO hO' heqv

/-- Unconditional floor-to-ceiling interpolation: for `2 ≤ c` and any `p`-part partition `O` of `n`,
every `n'` between `(partFloor c O).sum` and `(partCeil c O).sum` with `n' % 2 = n % 2` admits a
`p`-part partition `O'` with the same nim-value as `O`. -/
theorem exists_partition_optionNimVal_eq_of_between_floor_ceil {c n n' p : ℕ} {O : List ℕ}
    (hc : 2 ≤ c) (hO : IsPartitionOf O n p) (hlo : (partFloor c O).sum ≤ n')
    (hhi : n' ≤ (partCeil c O).sum) (hpar : n' % 2 = n % 2) :
    ∃ O', IsPartitionOf O' n' p ∧ optionNimVal {1, 2 * c} O' = optionNimVal {1, 2 * c} O :=
  exists_partition_optionNimVal_eq_of_between_floor_ceil_le hc
    (fun _ hm _ ↦ cutGrundy_one_two_mul_eq_targetNimSeq hc hm) hO hlo hhi hpar

/-- Unconditional exiting-partition replacement: for `2 ≤ c` and `4 ≤ p`, every exiting `p`-part
partition `O` of `n` has the same `{1, 2 * c}` nim-value as some non-exiting `p`-part partition
`O'` of `n`. -/
theorem exists_nonExiting_partition_eq_nimVal {c n p : ℕ} {O : List ℕ}
    (hc : 2 ≤ c) (hp : 4 ≤ p) (hO : IsPartitionOf O n p) (hext : IsExitingPartition c O) :
    ∃ O', IsPartitionOf O' n p ∧ ¬ IsExitingPartition c O' ∧
      optionNimVal {1, 2 * c} O' = optionNimVal {1, 2 * c} O :=
  exists_nonExiting_partition_eq_nimVal_le hc hp
    (fun _ hm _ ↦ cutGrundy_one_two_mul_eq_targetNimSeq hc hm) hO hext

/-- Unconditional nim-set persistence: for `2 ≤ c` and `4 ≤ p`, if `v ∈ nimSet n p {1, 2 * c}`,
then `v ^^^ 1 ∈ nimSet (n + 1) p {1, 2 * c}`. -/
theorem mem_nimSet_succ_xor_one {c n p v : ℕ} (hc : 2 ≤ c) (hp : 4 ≤ p)
    (hv : v ∈ nimSet n p {1, 2 * c}) :
    v ^^^ 1 ∈ nimSet (n + 1) p {1, 2 * c} :=
  mem_nimSet_succ_xor_one_le hc hp
    (fun _ hm _ ↦ cutGrundy_one_two_mul_eq_targetNimSeq hc hm) hv

/-- Unconditional counterexample to the literal statement of the entering-partition replacement
lemma: for every `2 ≤ c`, `O = [12 * c + 1, 24 * c + 1, 48 * c + 1, 96 * c + 1]` is an entering
`4`-part partition of `15 * (12 * c) + 4` with no part of size `1`, yet no non-entering `4`-part
partition of `15 * (12 * c) + 4` has the same `{1, 2 * c}` nim-value. -/
theorem counterexample_entering_lemma {c : ℕ} (hc : 2 ≤ c) :
    let O := [12 * c + 1, 24 * c + 1, 48 * c + 1, 96 * c + 1]
    IsPartitionOf O (15 * (12 * c) + 4) 4 ∧
      IsEnteringPartition c O ∧
      1 ∉ O ∧
      ¬ ∃ O', IsPartitionOf O' (15 * (12 * c) + 4) 4 ∧ ¬ IsEnteringPartition c O' ∧
        optionNimVal {1, 2 * c} O' = optionNimVal {1, 2 * c} O :=
  not_exists_nonEntering_partition_eq_nimVal_le hc
    (fun _ hm _ ↦ cutGrundy_one_two_mul_eq_targetNimSeq hc hm)

/-- Unconditional sharp repaired entering-partition replacement: for `2 ≤ c` and `4 ≤ p`, every
entering `p`-part partition `O` of `n` without a part of size `1` has the same `{1, 2 * c}`
nim-value as a distinct `p`-part partition `O'` of `n` that is either non-entering or contains a
part of size `1`. -/
theorem exists_nonEntering_or_mem_one_partition_eq_nimVal {c n p : ℕ} {O : List ℕ}
    (hc : 2 ≤ c) (hp : 4 ≤ p) (hO : IsPartitionOf O n p) (hent : IsEnteringPartition c O)
    (hno1 : 1 ∉ O) :
    ∃ O', IsPartitionOf O' n p ∧ O' ≠ O ∧ (¬ IsEnteringPartition c O' ∨ 1 ∈ O') ∧
      optionNimVal {1, 2 * c} O' = optionNimVal {1, 2 * c} O :=
  exists_nonEntering_or_mem_one_partition_eq_nimVal_le hc hp
    (fun _ hm _ ↦ cutGrundy_one_two_mul_eq_targetNimSeq hc hm) hO hent hno1

/-- Unconditional shift recursion for nim-sets: for `2 ≤ c` and `4 ≤ p`,
`nimSet (n + 1) (p + 1) {1, 2 * c} = nimSet n p {1, 2 * c}`. -/
theorem nimSet_succ_succ_eq {c n p : ℕ} (hc : 2 ≤ c) (hp : 4 ≤ p) :
    nimSet (n + 1) (p + 1) {1, 2 * c} = nimSet n p {1, 2 * c} :=
  nimSet_succ_succ_eq_le hc hp (fun _ hm _ ↦ cutGrundy_one_two_mul_eq_targetNimSeq hc hm)

/-! ### 2. Extension to Arbitrary Even Cut-Sets -/

/-- For `2 ≤ c` and `4 ≤ p`, `nimSet n (p + 2) {1, 2 * c} ⊆ nimSet n p {1, 2 * c}`. -/
theorem nimSet_add_two_subset {c n p : ℕ} (hc : 2 ≤ c) (hp : 4 ≤ p) :
    nimSet n (p + 2) {1, 2 * c} ⊆ nimSet n p {1, 2 * c} := by
  by_cases hlt : n < p + 2
  · rw [nimSet_eq_empty_of_lt _ hlt]
    exact Set.empty_subset _
  · have hge : p + 2 ≤ n := Nat.le_of_not_lt hlt
    have heq : nimSet n (p + 2) {1, 2 * c} = nimSet (n - 2) p {1, 2 * c} := by
      calc nimSet n (p + 2) {1, 2 * c}
          = nimSet ((n - 2) + 1 + 1) ((p + 1) + 1) {1, 2 * c} := by
            congr 1; omega
        _ = nimSet ((n - 2) + 1) (p + 1) {1, 2 * c} :=
            nimSet_succ_succ_eq hc (by omega)
        _ = nimSet (n - 2) p {1, 2 * c} :=
            nimSet_succ_succ_eq hc hp
    rw [heq]
    intro v hv
    have hv1 : v ^^^ 1 ∈ nimSet (n - 2 + 1) p {1, 2 * c} :=
      mem_nimSet_succ_xor_one hc hp hv
    have hv2 : (v ^^^ 1) ^^^ 1 ∈ nimSet (n - 2 + 1 + 1) p {1, 2 * c} :=
      mem_nimSet_succ_xor_one hc hp hv1
    have hxor : (v ^^^ 1) ^^^ 1 = v := by rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    rwa [hxor, show n - 2 + 1 + 1 = n by omega] at hv2

/-- Iterating `nimSet_add_two_subset` `k` times yields
`nimSet n (p + 2 * k) {1, 2 * c} ⊆ nimSet n p {1, 2 * c}` for `2 ≤ c` and `4 ≤ p`. -/
theorem nimSet_add_two_mul_subset {c n p : ℕ} (hc : 2 ≤ c) (hp : 4 ≤ p) :
    ∀ k : ℕ, nimSet n (p + 2 * k) {1, 2 * c} ⊆ nimSet n p {1, 2 * c}
  | 0 => Set.Subset.rfl
  | k + 1 => by
    rw [show p + 2 * (k + 1) = (p + 2 * k) + 2 by ring]
    exact Set.Subset.trans (nimSet_add_two_subset hc (by omega))
      (nimSet_add_two_mul_subset hc hp k)

/-- **Extension Theorem (Set Form).** For any nonempty set `S ⊆ ℕ` with `2 ≤ m` for every `m ∈ S`,
the game `CUT` with cut-set `insert 1 ((2 * ·) '' S)` has the exact same nim-sequence as `CUT` with
the two-element cut-set `{1, 2 * sInf S}`. -/
theorem cutGrundy_insert_one_image_two_mul {S : Set ℕ} (hSne : S.Nonempty)
    (hS : ∀ m ∈ S, 2 ≤ m) (n : ℕ) :
    cutGrundy (insert 1 ((2 * ·) '' S)) n = cutGrundy {1, 2 * sInf S} n := by
  let C₁ : Set ℕ := insert 1 ((2 * ·) '' S)
  let c : ℕ := sInf S
  let C₂ : Set ℕ := {1, 2 * c}
  have hc_mem : c ∈ S := Nat.sInf_mem hSne
  have hc : 2 ≤ c := hS c hc_mem
  have hC₁_pos : ∀ d ∈ C₁, 1 ≤ d := by
    rintro d (rfl | ⟨m, hm, rfl⟩)
    · exact le_rfl
    · dsimp only; have := hS m hm; omega
  have hC₂_pos : ∀ d ∈ C₂, 1 ≤ d := by
    rintro d (rfl | rfl) <;> omega
  change cutGrundy C₁ n = cutGrundy C₂ n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hnim_eq : ∀ p, 2 ≤ p → nimSet n p C₁ = nimSet n p C₂ := by
      intro p hp
      ext v
      simp only [mem_nimSet_iff]
      refine exists_congr fun O ↦ and_congr_right fun hO ↦ ?_
      rw [optionNimVal_congr_on (fun h hh ↦ ih h (hO.lt_of_mem hp hh))]
      rfl
    rw [cutGrundy_eq_mex_iUnion_nimSet hC₁_pos n, cutGrundy_eq_mex_iUnion_nimSet hC₂_pos n]
    refine Nat.mex_congr ?_
    apply Set.Subset.antisymm
    · intro v hv
      simp only [Set.mem_iUnion, exists_prop] at hv ⊢
      obtain ⟨d, hd, hvd⟩ := hv
      rcases hd with rfl | ⟨m, hm, rfl⟩
      · exact ⟨1, .inl rfl, (hnim_eq 2 (by decide)) ▸ hvd⟩
      · dsimp only at hvd
        have hm_ge : 2 ≤ m := hS m hm
        have hcm : c ≤ m := Nat.sInf_le hm
        rw [hnim_eq (2 * m + 1) (by omega)] at hvd
        refine ⟨2 * c, .inr rfl, ?_⟩
        rw [show 2 * m + 1 = (2 * c + 1) + 2 * (m - c) by omega] at hvd
        exact nimSet_add_two_mul_subset hc (by omega) (m - c) hvd
    · intro v hv
      simp only [Set.mem_iUnion, exists_prop] at hv ⊢
      obtain ⟨d, hd, hvd⟩ := hv
      rcases hd with rfl | rfl
      · exact ⟨1, .inl rfl, (hnim_eq 2 (by decide)).symm ▸ hvd⟩
      · exact ⟨2 * c, .inr ⟨c, hc_mem, rfl⟩, (hnim_eq (2 * c + 1) (by omega)).symm ▸ hvd⟩

/-- **Extension Theorem (Sequence Form).** For any sequence `cSeq : ℕ → ℕ` with `2 ≤ cSeq i` for all
`i`, `CUT` with cut-set `insert 1 {2 * cSeq i | i}` has the same nim-sequence as `CUT` with cut-set
`{1, 2 * sInf (Set.range cSeq)}`. -/
theorem cutGrundy_insert_one_range_two_mul {cSeq : ℕ → ℕ} (hc : ∀ i, 2 ≤ cSeq i) (n : ℕ) :
    cutGrundy (insert 1 (Set.range fun i ↦ 2 * cSeq i)) n =
      cutGrundy {1, 2 * sInf (Set.range cSeq)} n := by
  have hrange : (Set.range fun i ↦ 2 * cSeq i) = (2 * ·) '' Set.range cSeq := by
    ext x; simp
  rw [hrange]
  exact cutGrundy_insert_one_image_two_mul (Set.range_nonempty cSeq)
    (by rintro _ ⟨i, rfl⟩; exact hc i) n

/-- **Extension Theorem (Even-Set Form).** For any nonempty set `E ⊆ ℕ` of even integers `≥ 4`,
`CUT` with cut-set `insert 1 E` has the same nim-sequence as `CUT` with `{1, sInf E}`. -/
theorem cutGrundy_insert_one_even_set {E : Set ℕ} (hEne : E.Nonempty)
    (hE : ∀ e ∈ E, Even e ∧ 4 ≤ e) (n : ℕ) :
    cutGrundy (insert 1 E) n = cutGrundy {1, sInf E} n := by
  let S : Set ℕ := (· / 2) '' E
  have hSne : S.Nonempty := hEne.image _
  have hS : ∀ m ∈ S, 2 ≤ m := by
    rintro _ ⟨e, he, rfl⟩
    dsimp only; have := (hE e he).2; omega
  have himg : (2 * ·) '' S = E := by
    ext x
    simp only [S, Set.mem_image]
    constructor
    · rintro ⟨m, ⟨e, he, rfl⟩, rfl⟩
      obtain ⟨k, rfl⟩ := (hE e he).1
      rwa [show 2 * ((k + k) / 2) = k + k by omega]
    · intro hx
      refine ⟨x / 2, ⟨x, hx, rfl⟩, ?_⟩
      obtain ⟨k, rfl⟩ := (hE x hx).1
      omega
  have hsInf : 2 * sInf S = sInf E := by
    have hcS : sInf S ∈ S := Nat.sInf_mem hSne
    have heE : sInf E ∈ E := Nat.sInf_mem hEne
    obtain ⟨e₀, he₀, hs_eq⟩ := hcS
    dsimp only at hs_eq
    obtain ⟨k₀, rfl⟩ := (hE e₀ he₀).1
    obtain ⟨k₁, hk₁⟩ := (hE (sInf E) heE).1
    apply le_antisymm
    · have h1 : sInf S ≤ sInf E / 2 := Nat.sInf_le ⟨sInf E, heE, rfl⟩
      omega
    · have h2 : sInf E ≤ k₀ + k₀ := Nat.sInf_le he₀
      omega
  rw [← hsInf]
  conv_lhs => rw [← himg]
  exact cutGrundy_insert_one_image_two_mul hSne hS n

/-- Every game of `CUT` with cut-set `insert 1 ((2 * ·) '' S)` (`S.Nonempty`, `∀ m ∈ S, 2 ≤ m`) is
arithmetic-periodic with period `12 * sInf S` and saltus `8`. -/
theorem isArithPeriodicWith_cutGrundy_insert_one_image_two_mul {S : Set ℕ}
    (hSne : S.Nonempty) (hS : ∀ m ∈ S, 2 ≤ m) :
    IsArithPeriodicWith (cutGrundy (insert 1 ((2 * ·) '' S))) (12 * sInf S) 8 := by
  have hc : 2 ≤ sInf S := hS _ (Nat.sInf_mem hSne)
  obtain ⟨hP, hs, hstep⟩ := isArithPeriodicWith_cutGrundy_one_two_mul hc
  refine ⟨hP, hs, fun n hn ↦ ?_⟩
  rw [cutGrundy_insert_one_image_two_mul hSne hS (n + 12 * sInf S),
    cutGrundy_insert_one_image_two_mul hSne hS n]
  exact hstep n hn

/-! ### 3. Open Conjectures for the Remaining Cut-Set Families -/

/-- A sequence `G : ℕ → ℕ` is *ultimately arithmetic-periodic* if there exist a threshold `N₀ ≥ 1`,
a positive period `P > 0`, and a positive saltus `s > 0` such that `G (n + P) = G n + s` for all
`n ≥ N₀`. -/
def IsUltimatelyArithPeriodic (G : ℕ → ℕ) : Prop :=
  ∃ N₀ ≥ 1, ∃ P > 0, ∃ s > 0, ∀ n ≥ N₀, G (n + P) = G n + s

/-- Definitional unfolding of `IsUltimatelyArithPeriodic`. -/
lemma isUltimatelyArithPeriodic_def (G : ℕ → ℕ) :
    IsUltimatelyArithPeriodic G =
      (∃ N₀ ≥ 1, ∃ P > 0, ∃ s > 0, ∀ n ≥ N₀, G (n + P) = G n + s) := rfl

/-- Characterization of `IsUltimatelyArithPeriodic`. -/
@[simp, grind =]
theorem isUltimatelyArithPeriodic_iff {G : ℕ → ℕ} :
    IsUltimatelyArithPeriodic G ↔
      ∃ N₀ ≥ 1, ∃ P > 0, ∃ s > 0, ∀ n ≥ N₀, G (n + P) = G n + s := .rfl

/-- Every arithmetic-periodic sequence is ultimately arithmetic-periodic (with `N₀ = 1`). -/
theorem IsArithPeriodic.isUltimatelyArithPeriodic {G : ℕ → ℕ} (h : IsArithPeriodic G) :
    IsUltimatelyArithPeriodic G := by
  obtain ⟨P, s, hPs⟩ := isArithPeriodic_iff_exists_isArithPeriodicWith.mp h
  exact ⟨1, le_rfl, P, hPs.1, s, hPs.2.1, fun n hn ↦ hPs.2.2 n hn⟩

/-- `IsEvenCutPart X` states that `X` is a nonempty set of even integers, each at least `4`. -/
def IsEvenCutPart (X : Set ℕ) : Prop :=
  X.Nonempty ∧ ∀ x ∈ X, Even x ∧ 4 ≤ x

/-- `IsOddCutPart Y` states that `Y` is a nonempty set of odd integers, each at least `5`. -/
def IsOddCutPart (Y : Set ℕ) : Prop :=
  Y.Nonempty ∧ ∀ y ∈ Y, Odd y ∧ 5 ≤ y

/-- Definitional unfolding of `IsEvenCutPart`. -/
lemma isEvenCutPart_def (X : Set ℕ) :
    IsEvenCutPart X = (X.Nonempty ∧ ∀ x ∈ X, Even x ∧ 4 ≤ x) := rfl

/-- Characterization of `IsEvenCutPart`. -/
@[simp, grind =]
theorem isEvenCutPart_iff {X : Set ℕ} :
    IsEvenCutPart X ↔ X.Nonempty ∧ ∀ x ∈ X, Even x ∧ 4 ≤ x := .rfl

/-- Definitional unfolding of `IsOddCutPart`. -/
lemma isOddCutPart_def (Y : Set ℕ) :
    IsOddCutPart Y = (Y.Nonempty ∧ ∀ y ∈ Y, Odd y ∧ 5 ≤ y) := rfl

/-- Characterization of `IsOddCutPart`. -/
@[simp, grind =]
theorem isOddCutPart_iff {Y : Set ℕ} :
    IsOddCutPart Y ↔ Y.Nonempty ∧ ∀ y ∈ Y, Odd y ∧ 5 ≤ y := .rfl

/-- **Family A Conjecture** (Paul Ellis & Thotsaporn Aek Thanatipanonda, `arXiv:2203.02457v1`,
Family A): for every nonempty set `X` of even numbers `≥ 4` with minimum `x = 2 * c = sInf X`
and every nonempty set `Y` of odd numbers `≥ 5`, the nim-sequence of `CUT` with cut-set
`{1, 3} ∪ X` or `{1, 3} ∪ X ∪ Y` is `(0, 1)^c (+2)`, i.e.
`(n - 1) % 2 + 2 * ((n - 1) / sInf X)` for all `n ≥ 1`. -/
def FamilyAConjecture : Prop :=
  ∀ X : Set ℕ, IsEvenCutPart X →
    (∀ n ≥ 1, cutGrundy ({1, 3} ∪ X) n = (n - 1) % 2 + 2 * ((n - 1) / sInf X)) ∧
    ∀ Y : Set ℕ, IsOddCutPart Y →
      ∀ n ≥ 1, cutGrundy ({1, 3} ∪ X ∪ Y) n = (n - 1) % 2 + 2 * ((n - 1) / sInf X)

/-- Definitional unfolding of `FamilyAConjecture`. -/
lemma familyAConjecture_def :
    FamilyAConjecture =
      (∀ X : Set ℕ, IsEvenCutPart X →
        (∀ n ≥ 1, cutGrundy ({1, 3} ∪ X) n = (n - 1) % 2 + 2 * ((n - 1) / sInf X)) ∧
        ∀ Y : Set ℕ, IsOddCutPart Y →
          ∀ n ≥ 1, cutGrundy ({1, 3} ∪ X ∪ Y) n = (n - 1) % 2 + 2 * ((n - 1) / sInf X)) := rfl

/-- Characterization of `FamilyAConjecture`. -/
@[simp]
theorem familyAConjecture_iff :
    FamilyAConjecture ↔
      ∀ X : Set ℕ, IsEvenCutPart X →
        (∀ n ≥ 1, cutGrundy ({1, 3} ∪ X) n = (n - 1) % 2 + 2 * ((n - 1) / sInf X)) ∧
        ∀ Y : Set ℕ, IsOddCutPart Y →
          ∀ n ≥ 1, cutGrundy ({1, 3} ∪ X ∪ Y) n = (n - 1) % 2 + 2 * ((n - 1) / sInf X) := .rfl

/-- Unconditionally proved singleton special case of Family A (`X = {2 * c}`, `2 ≤ c`):
`cutGrundy ({1, 3} ∪ {2 * c}) n = (n - 1) % 2 + 2 * ((n - 1) / sInf {2 * c})` for all `n ≥ 1`. -/
theorem cutGrundy_familyA_singleton {c n : ℕ} (hc : 2 ≤ c) (hn : 1 ≤ n) :
    IsEvenCutPart {2 * c} ∧
      cutGrundy ({1, 3} ∪ {2 * c}) n = (n - 1) % 2 + 2 * ((n - 1) / sInf ({2 * c} : Set ℕ)) := by
  refine ⟨⟨⟨2 * c, rfl⟩, ?_⟩, ?_⟩
  · rintro _ rfl
    exact ⟨⟨c, by ring⟩, by omega⟩
  · have hset : ({1, 3} ∪ {2 * c} : Set ℕ) = {1, 3, 2 * c} := by
      ext x; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]; omega
    rw [hset, csInf_singleton]
    exact cutGrundy_one_three_two_mul (by omega) hn

/-- **Family B Conjecture** (Paul Ellis & Thotsaporn Aek Thanatipanonda, `arXiv:2203.02457v1`,
Family B): for every nonempty set `X` of even numbers `≥ 4` with `x = sInf X` and every nonempty
set `Y` of odd numbers `≥ 5` with `y = sInf Y`, if `3 * x < y`, then
`cutGrundy ({1} ∪ X ∪ Y) n = cutGrundy {1, x} n` for all `n ≥ 1`. -/
def FamilyBConjecture : Prop :=
  ∀ (X Y : Set ℕ), IsEvenCutPart X → IsOddCutPart Y → 3 * sInf X < sInf Y →
    ∀ n ≥ 1, cutGrundy ({1} ∪ X ∪ Y) n = cutGrundy {1, sInf X} n

/-- Definitional unfolding of `FamilyBConjecture`. -/
lemma familyBConjecture_def :
    FamilyBConjecture =
      (∀ (X Y : Set ℕ), IsEvenCutPart X → IsOddCutPart Y → 3 * sInf X < sInf Y →
        ∀ n ≥ 1, cutGrundy ({1} ∪ X ∪ Y) n = cutGrundy {1, sInf X} n) := rfl

/-- Characterization of `FamilyBConjecture`. -/
@[simp]
theorem familyBConjecture_iff :
    FamilyBConjecture ↔
      ∀ (X Y : Set ℕ), IsEvenCutPart X → IsOddCutPart Y → 3 * sInf X < sInf Y →
        ∀ n ≥ 1, cutGrundy ({1} ∪ X ∪ Y) n = cutGrundy {1, sInf X} n := .rfl

/-- Conditional arithmetic-periodicity consequence of `FamilyBConjecture`: under
`FamilyBConjecture`, whenever `IsEvenCutPart X`, `IsOddCutPart Y`, and `3 * sInf X < sInf Y`,
`cutGrundy ({1} ∪ X ∪ Y)` is arithmetic-periodic with period `6 * sInf X` and saltus `8`. -/
theorem isArithPeriodicWith_of_familyBConjecture (hB : FamilyBConjecture)
    {X Y : Set ℕ} (hX : IsEvenCutPart X) (hY : IsOddCutPart Y) (hlt : 3 * sInf X < sInf Y) :
    IsArithPeriodicWith (cutGrundy ({1} ∪ X ∪ Y)) (6 * sInf X) 8 := by
  have hx_mem : sInf X ∈ X := Nat.sInf_mem hX.1
  obtain ⟨⟨c, hc_eq⟩, hx4⟩ := hX.2 (sInf X) hx_mem
  have hx_mul : sInf X = 2 * c := by omega
  have hc2 : 2 ≤ c := by omega
  obtain ⟨hP, hs, hstep⟩ := isArithPeriodicWith_cutGrundy_one_two_mul hc2
  refine ⟨by omega, hs, fun n hn ↦ ?_⟩
  rw [hB X Y hX hY hlt (n + 6 * sInf X) (by omega), hB X Y hX hY hlt n hn,
    hx_mul, show 6 * (2 * c) = 12 * c by ring]
  exact hstep n hn

/-- **Family C Conjecture** (Paul Ellis & Thotsaporn Aek Thanatipanonda, `arXiv:2203.02457v1`,
Family C): for every positive cut-set `C` satisfying `{1, 2} ⊆ C`, `3 ∉ C`, and `C ≠ {1, 2}`,
the nim-sequence `cutGrundy C` is ultimately arithmetic-periodic. -/
def FamilyCConjecture : Prop :=
  ∀ C : Set ℕ, (∀ d ∈ C, 1 ≤ d) → ({1, 2} : Set ℕ) ⊆ C → 3 ∉ C → C ≠ {1, 2} →
    IsUltimatelyArithPeriodic (cutGrundy C)

/-- Definitional unfolding of `FamilyCConjecture`. -/
lemma familyCConjecture_def :
    FamilyCConjecture =
      (∀ C : Set ℕ, (∀ d ∈ C, 1 ≤ d) → ({1, 2} : Set ℕ) ⊆ C → 3 ∉ C → C ≠ {1, 2} →
        IsUltimatelyArithPeriodic (cutGrundy C)) := rfl

/-- Characterization of `FamilyCConjecture`. -/
@[simp]
theorem familyCConjecture_iff :
    FamilyCConjecture ↔
      ∀ C : Set ℕ, (∀ d ∈ C, 1 ≤ d) → ({1, 2} : Set ℕ) ⊆ C → 3 ∉ C → C ≠ {1, 2} →
        IsUltimatelyArithPeriodic (cutGrundy C) := .rfl

/-! ### 4. Intended-Domain Non-Vacuity on Infinite Even Cut-Sets -/

/-- Joint intended-domain witness on the infinite cut-set `C = {1, 4, 6, 8, ...}`
(`S = {m | 2 ≤ m}`): verifies that `S` is infinite with `sInf S = 2`, `cutGrundy C` is
arithmetic-periodic with period `24` and saltus `8`, evaluates concrete piles (`cutGrundy C 9 = 1`,
`cutGrundy C 10 = 4`, `cutGrundy C 24 = 7`, `cutGrundy C 48 = 15`), and exhibits normal-play P- and
N-positions on `cutDigraph C`. -/
theorem intendedDomain_infiniteEvenCutSet_example :
    let S : Set ℕ := {m : ℕ | 2 ≤ m}
    let C : Set ℕ := insert 1 ((2 * ·) '' S)
    S.Infinite ∧
      sInf S = 2 ∧
      IsArithPeriodicWith (cutGrundy C) 24 8 ∧
      cutGrundy C 9 = 1 ∧
      cutGrundy C 10 = 4 ∧
      cutGrundy C 24 = 7 ∧
      cutGrundy C 48 = 15 ∧
      (cutDigraph C).IsPPosition (cutDigraph_wellFounded_flip C) {1} ∧
      (cutDigraph C).IsPPosition (cutDigraph_wellFounded_flip C) {3} ∧
      (cutDigraph C).IsNPosition (cutDigraph_wellFounded_flip C) {9} := by
  intro S C
  have h2S : (2 : ℕ) ∈ S := by simp [S]
  have hSne : S.Nonempty := ⟨2, h2S⟩
  have hS : ∀ m ∈ S, 2 ≤ m := fun _ hm ↦ hm
  have hsInf : sInf S = 2 :=
    le_antisymm (Nat.sInf_le h2S) (hS _ (Nat.sInf_mem hSne))
  have hSinf : S.Infinite := by
    refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ ↦ k + 2)
      (fun a b h ↦ by dsimp only at h; omega) (fun k ↦ by simp [S])
  have hval : ∀ n, 1 ≤ n → cutGrundy C n = targetNimSeq 2 n := by
    intro n hn
    rw [cutGrundy_insert_one_image_two_mul hSne hS n, hsInf,
      cutGrundy_one_two_mul_eq_targetNimSeq (by decide) hn]
  have h9 : cutGrundy C 9 = 1 := by
    rw [hval 9 (by decide)]
    exact targetNimSeq_four_mul_add_one (c := 2) (by decide)
  have h10 : cutGrundy C 10 = 4 := by
    rw [hval 10 (by decide)]
    simpa using targetNimSeq_row2_pos (c := 2) (j := 1) (by decide) le_rfl (by decide)
  have h24 : cutGrundy C 24 = 7 := by
    rw [hval 24 (by decide)]
    exact targetNimSeq_twelve_mul (c := 2) (by decide)
  have h48 : cutGrundy C 48 = 15 := by
    rw [hval 48 (by decide), show (48 : ℕ) = 1 * (12 * 2) + 24 by decide,
      targetNimSeq_mul_twelve_add (c := 2) (by decide) (by decide) (by decide),
      targetNimSeq_twelve_mul (c := 2) (by decide)]
  have h3 : cutGrundy C 3 = 0 := by
    rw [hval 3 (by decide)]
    simpa using targetNimSeq_row0 (c := 2) (j := 2) (by decide) (by decide)
  refine ⟨hSinf, hsInf, ?_, h9, h10, h24, h48, ?_, ?_, ?_⟩
  · simpa [hsInf] using isArithPeriodicWith_cutGrundy_insert_one_image_two_mul hSne hS
  · exact (isPPosition_singleton_iff_cutGrundy_eq_zero C 1).mpr (cutGrundy_one C)
  · exact (isPPosition_singleton_iff_cutGrundy_eq_zero C 3).mpr h3
  · rw [isNPosition_singleton_iff_cutGrundy_pos, h9]; decide

end Papers.arxiv_2203_02457
