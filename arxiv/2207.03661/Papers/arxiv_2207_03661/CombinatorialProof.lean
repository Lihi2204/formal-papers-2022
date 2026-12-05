module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiyou Li, Sicheng Zhao, "Combinatorial
   meaning of the number of the even parts in a partition of $n$ into distinct parts",
   arXiv:2207.03661, https://arxiv.org/abs/2207.03661. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_03661.Defs

import Mathlib.Algebra.BigOperators.Ring.Multiset

/-!
# Combinatorial Proof of the Andrews--Merca Partition Identities (`arXiv:2207.03661`)

This module formalizes Section 3 of:

- **Title**: *Combinatorial meaning of the number of the even parts in a partition of $n$ into
  distinct parts*
- **Authors**: Jiyou Li, Sicheng Zhao
- **Source**: `arXiv:2207.03661` (2022)

## Main declarations

- `Papers.arxiv_2207_03661.OddDistinctBij`: an arbitrary family of bijections between odd and
  distinct partitions of `m` for every `m : ℕ`.
- `Papers.arxiv_2207_03661.equivBOddPrimeCOdd`,
  `Papers.arxiv_2207_03661.bPrimeOdd_eq_cOdd_combinatorial`: combinatorial bijection
  $B_o'(n) \simeq C_o(n)$ establishing `bPrimeOdd n = cOdd n`.
- `Papers.arxiv_2207_03661.equivBEvenPrimeCEven`,
  `Papers.arxiv_2207_03661.bPrimeEven_eq_cEven_combinatorial`: combinatorial bijection
  $B_e'(n) \simeq C_e(n)$ establishing `bPrimeEven n = cEven n`.
- `Papers.arxiv_2207_03661.equivBOddPrimeBEvenPrimeSumDistinctEven`,
  `Papers.arxiv_2207_03661.bPrimeOdd_eq_bPrimeEven_add_evenParts_combinatorial`,
  `Papers.arxiv_2207_03661.evenPartsInDistincts_eq_bPrimeDiff_combinatorial`: combinatorial
  bijection $B_o'(n) \simeq B_e'(n) \oplus A(n)$ establishing `a(n) = b'(n)`.
- `Papers.arxiv_2207_03661.equivUniqueEvenUniqueRepeated`,
  `Papers.arxiv_2207_03661.bOdd_add_bEven_eq_cOdd_add_cEven`: Beck's partition identity
  $b_o(n) + b_e(n) = c_o(n) + c_e(n)$ and its direct bijection.
- `Papers.arxiv_2207_03661.equivBOddCOddOfEven`,
  `Papers.arxiv_2207_03661.equivBOddCEvenOfOdd`,
  `Papers.arxiv_2207_03661.equivBEvenCEvenOfEven`,
  `Papers.arxiv_2207_03661.equivBEvenCOddOfOdd`,
  `Papers.arxiv_2207_03661.theorem_1_5_of_equiv`,
  `Papers.arxiv_2207_03661.theorem_1_6_of_equiv`,
  `Papers.arxiv_2207_03661.theorem_1_5`,
  `Papers.arxiv_2207_03661.theorem_1_6`: direct combinatorial proofs of Theorems 1.5 and 1.6,
  proved under standard Lean axioms.

## Source correspondence

- `main.tex:183`: `equivUniqueEvenUniqueRepeated`, `bOdd_add_bEven_eq_cOdd_add_cEven`.
- `main.tex:184-205, 323-336`: `equivBOddCOddOfEven`, `equivBOddCEvenOfOdd`,
  `equivBEvenCEvenOfEven`, `equivBEvenCOddOfOdd`, `theorem_1_5_of_equiv`, `theorem_1_6_of_equiv`,
  `theorem_1_5`, `theorem_1_6`.
- `main.tex:337-355`: `equivBOddPrimeCOdd`, `equivBOddPrimeCOdd_parts`,
  `equivBOddPrimeCOdd_symm_parts`, `bPrimeOdd_eq_cOdd_combinatorial`.
- `main.tex:356`: `equivBEvenPrimeCEven`, `equivBEvenPrimeCEven_parts`,
  `bPrimeEven_eq_cEven_combinatorial`.
- `main.tex:359-383`: `equivBOddPrimeBEvenPrimeSumDistinctEven`,
  `equivBOddPrimeBEvenPrimeSumDistinctEven_apply`,
  `bPrimeOdd_eq_bPrimeEven_add_evenParts_combinatorial`,
  `evenPartsInDistincts_eq_bPrimeDiff_combinatorial`.

## Formalization Notes

None for the general theorems and bijections in this module (for the `n = 24` worked example in
`main.tex:377`, see `Papers.arxiv_2207_03661.Examples` and `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2207_03661

open scoped Finset

/-- A family of bijections between odd partitions and distinct partitions of `m` for every
`m : ℕ`. -/
abbrev OddDistinctBij : Type :=
  ∀ m : ℕ, {p : m.Partition // p ∈ Nat.Partition.odds m} ≃
    {p : m.Partition // p ∈ Nat.Partition.distincts m}

/-! ### Arithmetic and Partition Decomposition Helpers -/

private theorem two_le_of_pos_of_even {e : ℕ} (hpos : 0 < e) (hev : Even e) : 2 ≤ e := by
  rw [Nat.even_iff] at hev; omega

private theorem three_le_of_odd_ne_one {m : ℕ} (ho : Odd m) (hne : m ≠ 1) : 3 ≤ m := by
  rw [Nat.odd_iff] at ho; omega

private theorem even_sub_one_of_odd {m : ℕ} (ho : Odd m) : Even (m - 1) := by
  rw [Nat.odd_iff] at ho; rw [Nat.even_iff]; omega

private theorem odd_sub_one_of_pos_of_even {t : ℕ} (hpos : 0 < t) (hev : Even t) : Odd (t - 1) := by
  rw [Nat.even_iff] at hev; rw [Nat.odd_iff]; omega

private theorem mul_sub_one_add {t e : ℕ} (ht : 1 ≤ t) : (t - 1) * e + e = t * e := by
  rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left e ht)]

private theorem arith_inc {m e n : ℕ} (hle : m * e ≤ n) (he : e ≤ n - m * e) :
    (m + 1) * e + ((n - m * e) - e) = n := by rw [Nat.add_mul, one_mul]; omega

private theorem arith_inc_idx {m e n : ℕ} : n - (m + 1) * e = (n - m * e) - e := by
  rw [Nat.add_mul, one_mul, Nat.sub_sub]

private theorem arith_dec {m e n : ℕ} (hm : 1 ≤ m) (hle : m * e ≤ n) :
    (m - 1) * e + (e + (n - m * e)) = n := by
  have hmul := mul_sub_one_add (t := m) (e := e) hm; omega

private theorem arith_dec_idx {m e n : ℕ} (hm : 1 ≤ m) (hle : m * e ≤ n) :
    n - (m - 1) * e = e + (n - m * e) := by
  have hmul := mul_sub_one_add (t := m) (e := e) hm; omega

private theorem arith_dec_sub {t r n : ℕ} (ht : 1 ≤ t) (hle : t * r ≤ n) :
    r + (n - t * r) = n - (t - 1) * r := by
  have hmul := mul_sub_one_add (t := t) (e := r) ht; omega

private theorem bij_parts_congr (φ : OddDistinctBij) {a b : ℕ} (h : a = b)
    {μ₁ : {p : a.Partition // p ∈ Nat.Partition.odds a}}
    {μ₂ : {p : b.Partition // p ∈ Nat.Partition.odds b}}
    (hparts : μ₁.1.parts = μ₂.1.parts) :
    (φ a μ₁).1.parts = (φ b μ₂).1.parts := by
  subst h
  exact congrArg (fun x ↦ x.1.parts) (congrArg (φ a) (Subtype.ext (Nat.Partition.ext hparts)))

private theorem bij_symm_parts_congr (φ : OddDistinctBij) {a b : ℕ} (h : a = b)
    {D₁ : {p : a.Partition // p ∈ Nat.Partition.distincts a}}
    {D₂ : {p : b.Partition // p ∈ Nat.Partition.distincts b}}
    (hparts : D₁.1.parts = D₂.1.parts) :
    ((φ a).symm D₁).1.parts = ((φ b).symm D₂).1.parts := by
  subst h
  exact congrArg (fun x ↦ x.1.parts)
    (congrArg (φ a).symm (Subtype.ext (Nat.Partition.ext hparts)))

private theorem filter_even_eq_replicate {n : ℕ} {p : n.Partition} (hp : HasUniqueEvenPart p) :
    p.parts.filter Even =
      Multiset.replicate (p.parts.count (uniqueEvenPart p)) (uniqueEvenPart p) := by
  ext x
  rw [Multiset.count_filter, Multiset.count_replicate]
  split_ifs with hxe hx1 hx2
  · subst hx1; rfl
  · by_cases hmem : x ∈ p.parts
    · exact absurd (eq_uniqueEvenPart_of_mem_of_even hp hmem hxe).symm hx1
    · exact Multiset.count_eq_zero.mpr hmem
  · exact absurd (hx2 ▸ even_uniqueEvenPart hp) hxe
  · rfl

private theorem count_mul_uniqueEvenPart_add_odd_sum {n : ℕ} {p : n.Partition}
    (hp : HasUniqueEvenPart p) :
    p.parts.count (uniqueEvenPart p) * uniqueEvenPart p +
      (p.parts.filter (fun x ↦ ¬ Even x)).sum = n := by
  have hsplit := congrArg Multiset.sum (Multiset.filter_add_not Even p.parts)
  rw [Multiset.sum_add, filter_even_eq_replicate hp, Multiset.sum_replicate, smul_eq_mul,
    p.parts_sum] at hsplit; exact hsplit

/-- Extracts the odd-part subpartition of a partition `p` having a unique even part. -/
@[expose]
def oddSubpartition {n : ℕ} {p : n.Partition} (hp : HasUniqueEvenPart p) :
    {q : (n - p.parts.count (uniqueEvenPart p) * uniqueEvenPart p).Partition //
      q ∈ Nat.Partition.odds (n - p.parts.count (uniqueEvenPart p) * uniqueEvenPart p)} :=
  ⟨{ parts := p.parts.filter (fun x ↦ ¬ Even x)
     parts_pos := fun hx ↦ p.parts_pos (Multiset.mem_filter.mp hx).1
     parts_sum := by have h := count_mul_uniqueEvenPart_add_odd_sum hp; omega },
   by simp only [Nat.Partition.odds, Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ,
        true_and, Multiset.mem_filter]; exact fun i hi ↦ hi.2⟩

@[simp] theorem oddSubpartition_parts {n : ℕ} {p : n.Partition} (hp : HasUniqueEvenPart p) :
    (oddSubpartition hp).1.parts = p.parts.filter (fun x ↦ ¬ Even x) := rfl

private theorem replicate_add_oddSubpartition {n : ℕ} {p : n.Partition}
    (hp : HasUniqueEvenPart p) :
    Multiset.replicate (p.parts.count (uniqueEvenPart p)) (uniqueEvenPart p) +
      (oddSubpartition hp).1.parts = p.parts := by
  rw [oddSubpartition_parts, ← filter_even_eq_replicate hp]
  exact Multiset.filter_add_not Even p.parts

private theorem count_uniqueEvenPart_mul_le {n : ℕ} {p : n.Partition}
    (hp : HasUniqueEvenPart p) : p.parts.count (uniqueEvenPart p) * uniqueEvenPart p ≤ n := by
  have h := count_mul_uniqueEvenPart_add_odd_sum hp; omega

private theorem count_uniqueEvenPart_pos {n : ℕ} {p : n.Partition}
    (hp : HasUniqueEvenPart p) : 0 < p.parts.count (uniqueEvenPart p) :=
  Multiset.count_pos.mpr (uniqueEvenPart_mem_parts hp)

private theorem filter_eq_uniqueRepeatedPart {n : ℕ} (p : n.Partition) :
    p.parts.filter (fun x ↦ x = uniqueRepeatedPart p) =
      Multiset.replicate (p.parts.count (uniqueRepeatedPart p)) (uniqueRepeatedPart p) := by
  ext x; rw [Multiset.count_filter, Multiset.count_replicate]
  split_ifs with hx1 hx2 hx3
  · subst hx1; rfl
  · exact absurd hx1.symm hx2
  · exact absurd hx3.symm hx1
  · rfl

private theorem count_mul_uniqueRepeatedPart_add_rest_sum {n : ℕ} (p : n.Partition) :
    p.parts.count (uniqueRepeatedPart p) * uniqueRepeatedPart p +
      (p.parts.filter (fun x ↦ x ≠ uniqueRepeatedPart p)).sum = n := by
  have hsplit := congrArg Multiset.sum
    (Multiset.filter_add_not (fun x ↦ x = uniqueRepeatedPart p) p.parts)
  rw [Multiset.sum_add, filter_eq_uniqueRepeatedPart p, Multiset.sum_replicate, smul_eq_mul,
    p.parts_sum] at hsplit; simpa [ne_eq] using hsplit

/-- Extracts the distinct subpartition avoiding `uniqueRepeatedPart p` from a partition `p`
having a unique repeated part. -/
@[expose]
def distinctSubpartition {n : ℕ} {p : n.Partition} (hp : HasUniqueRepeatedPart p) :
    {q : (n - p.parts.count (uniqueRepeatedPart p) * uniqueRepeatedPart p).Partition //
      q ∈ distinctAvoids (n - p.parts.count (uniqueRepeatedPart p) * uniqueRepeatedPart p)
        (uniqueRepeatedPart p)} :=
  ⟨{ parts := p.parts.filter (fun x ↦ x ≠ uniqueRepeatedPart p)
     parts_pos := fun hx ↦ p.parts_pos (Multiset.mem_filter.mp hx).1
     parts_sum := by have h := count_mul_uniqueRepeatedPart_add_rest_sum p; omega },
   by rw [mem_distinctAvoids]; refine ⟨?_, by simp⟩
      simp only [Nat.Partition.distincts, Finset.mem_filter, Finset.mem_univ, true_and,
        Multiset.nodup_iff_count_le_one]
      intro y; rw [Multiset.count_filter]
      split_ifs with hy
      · by_contra hgt; exact hy (eq_uniqueRepeatedPart_of_two_le_count hp (by omega))
      · exact Nat.zero_le 1⟩

@[simp]
theorem distinctSubpartition_parts {n : ℕ} {p : n.Partition} (hp : HasUniqueRepeatedPart p) :
    (distinctSubpartition hp).1.parts = p.parts.filter (fun x ↦ x ≠ uniqueRepeatedPart p) := rfl

private theorem replicate_add_distinctSubpartition {n : ℕ} {p : n.Partition}
    (hp : HasUniqueRepeatedPart p) :
    Multiset.replicate (p.parts.count (uniqueRepeatedPart p)) (uniqueRepeatedPart p) +
      (distinctSubpartition hp).1.parts = p.parts := by
  rw [distinctSubpartition_parts, ← filter_eq_uniqueRepeatedPart p]
  simpa [ne_eq] using Multiset.filter_add_not (fun x ↦ x = uniqueRepeatedPart p) p.parts

private theorem count_uniqueRepeatedPart_mul_le {n : ℕ} (p : n.Partition) :
    p.parts.count (uniqueRepeatedPart p) * uniqueRepeatedPart p ≤ n := by
  have h := count_mul_uniqueRepeatedPart_add_rest_sum p; omega

/-- Removes one occurrence of `a` from a distinct partition `D` containing `a`. -/
@[expose]
def eraseDistinctPart {m a : ℕ}
    (D : {q : m.Partition // q ∈ Nat.Partition.distincts m}) (ha : a ∈ D.1.parts) :
    {q : (m - a).Partition // q ∈ Nat.Partition.distincts (m - a)} :=
  ⟨{ parts := D.1.parts.erase a
     parts_pos := fun hx ↦ D.1.parts_pos (Multiset.erase_subset a D.1.parts hx)
     parts_sum := by
       have hs : a + (D.1.parts.erase a).sum = m := by
         simpa [D.1.parts_sum] using congrArg Multiset.sum (Multiset.cons_erase ha)
       omega },
   by
     have hnd := D.2
     simp only [Nat.Partition.distincts, Finset.mem_filter, Finset.mem_univ, true_and] at hnd ⊢
     exact hnd.erase a⟩

@[simp]
theorem eraseDistinctPart_parts {m a : ℕ}
    (D : {q : m.Partition // q ∈ Nat.Partition.distincts m}) (ha : a ∈ D.1.parts) :
    (eraseDistinctPart D ha).1.parts = D.1.parts.erase a := rfl

/-- After erasing `a` from a distinct partition `D`, `a` no longer occurs in the resulting
partition. -/
theorem notMem_eraseDistinctPart {m a : ℕ}
    (D : {q : m.Partition // q ∈ Nat.Partition.distincts m}) (ha : a ∈ D.1.parts) :
    a ∉ (eraseDistinctPart D ha).1.parts := by
  have hnd := D.2
  simp only [Nat.Partition.distincts, Finset.mem_filter, Finset.mem_univ, true_and] at hnd
  simpa using hnd.notMem_erase

/-- Inserts a positive part `a` not already present into a distinct partition `D`. -/
@[expose]
def insertDistinctPart {m a : ℕ} (ha_pos : 0 < a)
    (D : {q : m.Partition // q ∈ Nat.Partition.distincts m}) (ha : a ∉ D.1.parts) :
    {q : (a + m).Partition // q ∈ Nat.Partition.distincts (a + m)} :=
  ⟨{ parts := a ::ₘ D.1.parts
     parts_pos := fun hx ↦ by
       rcases Multiset.mem_cons.mp hx with rfl | hx'
       · exact ha_pos
       · exact D.1.parts_pos hx'
     parts_sum := by simp [D.1.parts_sum] },
   by
     have hnd := D.2
     simp only [Nat.Partition.distincts, Finset.mem_filter, Finset.mem_univ, true_and] at hnd ⊢
     exact Multiset.nodup_cons.mpr ⟨ha, hnd⟩⟩

@[simp]
theorem insertDistinctPart_parts {m a : ℕ} (ha_pos : 0 < a)
    (D : {q : m.Partition // q ∈ Nat.Partition.distincts m}) (ha : a ∉ D.1.parts) :
    (insertDistinctPart ha_pos D ha).1.parts = a ::ₘ D.1.parts := rfl

private def mkReplicateAddMultiset {n a t : ℕ} (ha : 0 < a) {s : Multiset ℕ}
    (hs_pos : ∀ x ∈ s, 0 < x) (hsum : t * a + s.sum = n) : n.Partition where
  parts := Multiset.replicate t a + s
  parts_pos hx := by
    rcases Multiset.mem_add.mp hx with hrep | hs
    · rw [(Multiset.mem_replicate.mp hrep).2]; exact ha
    · exact hs_pos _ hs
  parts_sum := by simpa [Multiset.sum_replicate, smul_eq_mul] using hsum

private theorem hasUniqueEvenPart_of_parts_eq {n e t : ℕ} (he_even : Even e) (ht_pos : 0 < t)
    {m : ℕ} (μ : {q : m.Partition // q ∈ Nat.Partition.odds m})
    {q : n.Partition} (hq : q.parts = Multiset.replicate t e + μ.1.parts) :
    HasUniqueEvenPart q ∧ uniqueEvenPart q = e ∧ q.parts.count e = t ∧
      ∀ hhas : HasUniqueEvenPart q, (oddSubpartition hhas).1.parts = μ.1.parts := by
  have hodd := μ.2
  simp only [Nat.Partition.odds, Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ,
    true_and] at hodd
  have he_mem : e ∈ q.parts := by
    rw [hq]; exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_replicate.mpr ⟨ht_pos.ne', rfl⟩))
  have huniq : ∀ x ∈ q.parts, Even x → x = e := by
    intro x hx hxe; rw [hq] at hx
    rcases Multiset.mem_add.mp hx with hrep | hxμ
    · exact (Multiset.mem_replicate.mp hrep).2
    · exact absurd hxe (hodd x hxμ)
  have hhas : HasUniqueEvenPart q := hasUniqueEvenPart_iff_exists.mpr ⟨e, he_mem, he_even, huniq⟩
  have hue : uniqueEvenPart q = e := uniqueEvenPart_eq_of he_mem he_even huniq
  have hnotmem : e ∉ μ.1.parts := fun h ↦ absurd he_even (hodd e h)
  have hcnt : q.parts.count e = t := by
    rw [hq, Multiset.count_add, Multiset.count_replicate_self,
      Multiset.count_eq_zero.mpr hnotmem, add_zero]
  refine ⟨hhas, hue, hcnt, fun _ ↦ ?_⟩
  rw [oddSubpartition_parts, hq, Multiset.filter_add]
  have hrep0 : (Multiset.replicate t e).filter (fun x ↦ ¬ Even x) = 0 := by
    rw [Multiset.filter_eq_nil]; intro x hx
    rw [(Multiset.mem_replicate.mp hx).2]; exact not_not.mpr he_even
  rw [hrep0, zero_add, Multiset.filter_eq_self.mpr hodd]

private theorem hasUniqueRepeatedPart_of_parts_eq {n r e : ℕ} (he_ge : 2 ≤ e)
    {m : ℕ} (D : {q : m.Partition // q ∈ Nat.Partition.distincts m})
    {q : n.Partition} (hq : q.parts = Multiset.replicate e r + D.1.parts) :
    HasUniqueRepeatedPart q ∧ uniqueRepeatedPart q = r ∧
      q.parts.count r = (if r ∉ D.1.parts then e else e + 1) ∧
      ∀ hhas : HasUniqueRepeatedPart q,
        (distinctSubpartition hhas).1.parts = D.1.parts.erase r := by
  have hnd := D.2
  simp only [Nat.Partition.distincts, Finset.mem_filter, Finset.mem_univ, true_and] at hnd
  have hr_mem : r ∈ q.parts := by
    rw [hq]; exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩))
  have hrcnt : 2 ≤ q.parts.count r := by
    rw [hq, Multiset.count_add, Multiset.count_replicate_self]; omega
  have huniq : ∀ y ∈ q.parts, 2 ≤ q.parts.count y → y = r := by
    intro y _ hy2; by_contra hne
    rw [hq, Multiset.count_add, Multiset.count_replicate,
      ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hne), zero_add] at hy2
    have hle1 : D.1.parts.count y ≤ 1 := Multiset.nodup_iff_count_le_one.mp hnd y
    omega
  have hhas : HasUniqueRepeatedPart q :=
    hasUniqueRepeatedPart_iff_exists.mpr ⟨r, hr_mem, hrcnt, huniq⟩
  have hur : uniqueRepeatedPart q = r := uniqueRepeatedPart_eq_of hr_mem hrcnt huniq
  have hcnt : q.parts.count r = if r ∉ D.1.parts then e else e + 1 := by
    rw [hq, Multiset.count_add, Multiset.count_replicate_self]
    by_cases hmem : r ∈ D.1.parts
    · have h1 : D.1.parts.count r = 1 :=
        Nat.le_antisymm (Multiset.nodup_iff_count_le_one.mp hnd r) (Multiset.count_pos.mpr hmem)
      simp [hmem, h1]
    · simp [hmem]
  refine ⟨hhas, hur, hcnt, fun _ ↦ ?_⟩
  rw [distinctSubpartition_parts, hur, hq, Multiset.filter_add]
  have hrep0 : (Multiset.replicate e r).filter (fun x ↦ x ≠ r) = 0 := by
    rw [Multiset.filter_eq_nil]; intro x hx; simpa using (Multiset.mem_replicate.mp hx).2
  rw [hrep0, zero_add]; ext x; rw [Multiset.count_filter]
  split_ifs with hx
  · exact (Multiset.count_erase_of_ne hx D.1.parts).symm
  · have hxx : x = r := not_not.mp hx; subst hxx; rw [Multiset.count_erase_self]
    have hle : D.1.parts.count x ≤ 1 := Multiset.nodup_iff_count_le_one.mp hnd x; omega

/-! ### Combinatorial Proofs of `(eq1)` and `(eq2)` (`main.tex:337-356`) -/

private def evenRoundDown (t : ℕ) : ℕ := if Even t then t else t - 1

private theorem evenRoundDown_of_even {t : ℕ} (ht : Even t) : evenRoundDown t = t :=
  ite_eq_left_iff.mpr (fun h ↦ absurd ht h)

private theorem evenRoundDown_of_not_even {t : ℕ} (ht : ¬ Even t) : evenRoundDown t = t - 1 :=
  ite_eq_right_iff.mpr (fun h ↦ absurd h ht)

private theorem evenRoundDown_pos {t : ℕ} (ht : 2 ≤ t) : 0 < evenRoundDown t := by
  dsimp only [evenRoundDown]; split_ifs <;> omega

private theorem evenRoundDown_even {t : ℕ} : Even (evenRoundDown t) := by
  dsimp only [evenRoundDown]; split_ifs with h <;> simp [Nat.even_iff] at h ⊢ <;> omega

private theorem evenRoundDown_le (t : ℕ) : evenRoundDown t ≤ t := by
  dsimp only [evenRoundDown]; split_ifs <;> omega

private def invRepeatedDistinct {n : ℕ} {q : n.Partition} (hq : HasUniqueRepeatedPart q) :
    {d : (n - evenRoundDown (q.parts.count (uniqueRepeatedPart q)) *
        uniqueRepeatedPart q).Partition //
      d ∈ Nat.Partition.distincts
        (n - evenRoundDown (q.parts.count (uniqueRepeatedPart q)) * uniqueRepeatedPart q)} :=
  let r := uniqueRepeatedPart q
  let t := q.parts.count r
  let D_rest := distinctSubpartition hq
  have hr_pos : 0 < r := q.parts_pos (uniqueRepeatedPart_mem_parts hq)
  have ht_ge : 2 ≤ t := two_le_count_uniqueRepeatedPart hq
  have hnd : D_rest.1.parts.Nodup := by
    have hm := (mem_distinctAvoids.mp D_rest.2).1
    simp only [Nat.Partition.distincts, Finset.mem_filter, Finset.mem_univ, true_and] at hm
    exact hm
  if ht : Even t then
    ⟨{ parts := D_rest.1.parts
       parts_pos := fun hx ↦ D_rest.1.parts_pos hx
       parts_sum := by rw [evenRoundDown_of_even ht]; exact D_rest.1.parts_sum },
     by
       simp only [Nat.Partition.distincts, Finset.mem_filter, Finset.mem_univ, true_and]
       exact hnd⟩
  else
    ⟨{ parts := r ::ₘ D_rest.1.parts
       parts_pos := fun hx ↦ by
         rcases Multiset.mem_cons.mp hx with rfl | hx'
         · exact hr_pos
         · exact D_rest.1.parts_pos hx'
       parts_sum := by
         rw [Multiset.sum_cons, D_rest.1.parts_sum, evenRoundDown_of_not_even ht]
         exact arith_dec_sub (Nat.le_trans (Nat.le_succ 1) ht_ge)
           (count_uniqueRepeatedPart_mul_le q) },
     by
       simp only [Nat.Partition.distincts, Finset.mem_filter, Finset.mem_univ, true_and]
       exact Multiset.nodup_cons.mpr ⟨(mem_distinctAvoids.mp D_rest.2).2, hnd⟩⟩

private theorem invRepeatedDistinct_parts_of_even {n : ℕ} {q : n.Partition}
    (hq : HasUniqueRepeatedPart q) (ht : Even (q.parts.count (uniqueRepeatedPart q))) :
    (invRepeatedDistinct hq).1.parts = (distinctSubpartition hq).1.parts := by
  dsimp only [invRepeatedDistinct]
  split_ifs
  rfl

private theorem invRepeatedDistinct_parts_of_not_even {n : ℕ} {q : n.Partition}
    (hq : HasUniqueRepeatedPart q) (ht : ¬ Even (q.parts.count (uniqueRepeatedPart q))) :
    (invRepeatedDistinct hq).1.parts =
      uniqueRepeatedPart q ::ₘ (distinctSubpartition hq).1.parts := by
  dsimp only [invRepeatedDistinct]
  split_ifs
  rfl

private def multToRepeated (φ : OddDistinctBij) (n : ℕ) (P : ℕ → Prop)
    (hP : ∀ r, P r → 0 < r)
    (p : {p : n.Partition // HasUniqueEvenPart p ∧ P (p.parts.count (uniqueEvenPart p))}) :
    {q : n.Partition // HasUniqueRepeatedPart q ∧ P (uniqueRepeatedPart q)} :=
  let e := uniqueEvenPart p.1
  let r := p.1.parts.count e
  let μ := oddSubpartition p.2.1
  let D := φ (n - r * e) μ
  have he_ge : 2 ≤ e :=
    two_le_of_pos_of_even (uniqueEvenPart_pos p.2.1) (even_uniqueEvenPart p.2.1)
  have hr_pos : 0 < r := hP r p.2.2
  have hle : r * e ≤ n := count_uniqueEvenPart_mul_le p.2.1
  let q := mkReplicateAddMultiset hr_pos (fun _ hx ↦ D.1.parts_pos hx)
    (by simpa [D.1.parts_sum, mul_comm] using Nat.add_sub_of_le hle)
  let hprop := hasUniqueRepeatedPart_of_parts_eq he_ge D (q := q) rfl
  ⟨q, hprop.1, by rw [hprop.2.1]; exact p.2.2⟩

private theorem multToRepeated_parts (φ : OddDistinctBij) (n : ℕ) (P : ℕ → Prop)
    (hP : ∀ r, P r → 0 < r)
    (p : {p : n.Partition // HasUniqueEvenPart p ∧ P (p.parts.count (uniqueEvenPart p))}) :
    (multToRepeated φ n P hP p).1.parts =
      Multiset.replicate (uniqueEvenPart p.1) (p.1.parts.count (uniqueEvenPart p.1)) +
        (φ (n - p.1.parts.count (uniqueEvenPart p.1) * uniqueEvenPart p.1)
          (oddSubpartition p.2.1)).1.parts :=
  rfl

private theorem multToRepeated_spec (φ : OddDistinctBij) (n : ℕ) (P : ℕ → Prop)
    (hP : ∀ r, P r → 0 < r)
    (p : {p : n.Partition // HasUniqueEvenPart p ∧ P (p.parts.count (uniqueEvenPart p))}) :
    let q := (multToRepeated φ n P hP p).1
    let e := uniqueEvenPart p.1
    let r := p.1.parts.count e
    let D := φ (n - r * e) (oddSubpartition p.2.1)
    let hq := (multToRepeated φ n P hP p).2.1
    uniqueRepeatedPart q = r ∧
      q.parts.count r = (if r ∉ D.1.parts then e else e + 1) ∧
      (distinctSubpartition hq).1.parts = D.1.parts.erase r := by
  have he_ge : 2 ≤ uniqueEvenPart p.1 :=
    two_le_of_pos_of_even (uniqueEvenPart_pos p.2.1) (even_uniqueEvenPart p.2.1)
  have hprop := hasUniqueRepeatedPart_of_parts_eq he_ge
    (φ (n - p.1.parts.count (uniqueEvenPart p.1) * uniqueEvenPart p.1) (oddSubpartition p.2.1))
    (multToRepeated_parts φ n P hP p)
  exact ⟨hprop.2.1, hprop.2.2.1, hprop.2.2.2 _⟩

private def repeatedToMult (φ : OddDistinctBij) (n : ℕ) (P : ℕ → Prop)
    (q : {q : n.Partition // HasUniqueRepeatedPart q ∧ P (uniqueRepeatedPart q)}) :
    {p : n.Partition // HasUniqueEvenPart p ∧ P (p.parts.count (uniqueEvenPart p))} :=
  let r := uniqueRepeatedPart q.1
  let t := q.1.parts.count r
  let e := evenRoundDown t
  have hr_pos : 0 < r := q.1.parts_pos (uniqueRepeatedPart_mem_parts q.2.1)
  have ht_ge : 2 ≤ t := two_le_count_uniqueRepeatedPart q.2.1
  have he_pos : 0 < e := evenRoundDown_pos ht_ge
  have her_le : e * r ≤ n :=
    le_trans (Nat.mul_le_mul_right r (evenRoundDown_le t)) (count_uniqueRepeatedPart_mul_le q.1)
  let μ := (φ (n - e * r)).symm (invRepeatedDistinct q.2.1)
  let p := mkReplicateAddMultiset he_pos (fun _ hx ↦ μ.1.parts_pos hx)
    (by simpa [μ.1.parts_sum, mul_comm] using Nat.add_sub_of_le her_le)
  let hprop := hasUniqueEvenPart_of_parts_eq evenRoundDown_even hr_pos μ (q := p) rfl
  ⟨p, hprop.1, by rw [hprop.2.1, hprop.2.2.1]; exact q.2.2⟩

private theorem repeatedToMult_parts (φ : OddDistinctBij) (n : ℕ) (P : ℕ → Prop)
    (q : {q : n.Partition // HasUniqueRepeatedPart q ∧ P (uniqueRepeatedPart q)}) :
    (repeatedToMult φ n P q).1.parts =
      Multiset.replicate (uniqueRepeatedPart q.1)
          (evenRoundDown (q.1.parts.count (uniqueRepeatedPart q.1))) +
        ((φ (n - evenRoundDown (q.1.parts.count (uniqueRepeatedPart q.1)) *
          uniqueRepeatedPart q.1)).symm (invRepeatedDistinct q.2.1)).1.parts :=
  rfl

private theorem repeatedToMult_spec (φ : OddDistinctBij) (n : ℕ) (P : ℕ → Prop)
    (q : {q : n.Partition // HasUniqueRepeatedPart q ∧ P (uniqueRepeatedPart q)}) :
    let p := (repeatedToMult φ n P q).1
    let r := uniqueRepeatedPart q.1
    let e := evenRoundDown (q.1.parts.count r)
    let μ := (φ (n - e * r)).symm (invRepeatedDistinct q.2.1)
    let hp := (repeatedToMult φ n P q).2.1
    uniqueEvenPart p = e ∧ p.parts.count e = r ∧
      (oddSubpartition hp).1.parts = μ.1.parts := by
  have hr_pos : 0 < uniqueRepeatedPart q.1 := q.1.parts_pos (uniqueRepeatedPart_mem_parts q.2.1)
  have hprop := hasUniqueEvenPart_of_parts_eq
    (evenRoundDown_even (t := q.1.parts.count (uniqueRepeatedPart q.1))) hr_pos
    ((φ (n - evenRoundDown (q.1.parts.count (uniqueRepeatedPart q.1)) *
      uniqueRepeatedPart q.1)).symm (invRepeatedDistinct q.2.1))
    (repeatedToMult_parts φ n P q)
  exact ⟨hprop.2.1, hprop.2.2.1, hprop.2.2.2 _⟩

private def equivMultToRepeated (φ : OddDistinctBij) (n : ℕ) (P : ℕ → Prop)
    (hP : ∀ r, P r → 0 < r) :
    {p : n.Partition // HasUniqueEvenPart p ∧ P (p.parts.count (uniqueEvenPart p))} ≃
      {q : n.Partition // HasUniqueRepeatedPart q ∧ P (uniqueRepeatedPart q)} where
  toFun := multToRepeated φ n P hP
  invFun := repeatedToMult φ n P
  left_inv p := by
    ext1
    apply Nat.Partition.ext
    rw [repeatedToMult_parts]
    set q := (multToRepeated φ n P hP p).1
    set hq := (multToRepeated φ n P hP p).2.1
    set e := uniqueEvenPart p.1
    set r := p.1.parts.count e
    set μ := oddSubpartition p.2.1
    set D := φ (n - r * e) μ
    have hs := multToRepeated_spec φ n P hP p
    have hq_ur : uniqueRepeatedPart q = r := hs.1
    have he_even : Even e := even_uniqueEvenPart p.2.1
    set t := q.parts.count (uniqueRepeatedPart q)
    have ht_eq : t = if r ∉ D.1.parts then e else e + 1 := by
      change q.parts.count (uniqueRepeatedPart q) = _
      rw [hq_ur]
      exact hs.2.1
    have hfin (he' : evenRoundDown t = e)
        (hD : (invRepeatedDistinct hq).1.parts = D.1.parts) :
        Multiset.replicate (uniqueRepeatedPart q) (evenRoundDown t) +
          ((φ (n - evenRoundDown t * uniqueRepeatedPart q)).symm
            (invRepeatedDistinct hq)).1.parts = p.1.parts := by
      have hidx : n - evenRoundDown t * uniqueRepeatedPart q = n - r * e := by
        rw [he', hq_ur, mul_comm]
      have hμ := bij_symm_parts_congr φ (D₁ := invRepeatedDistinct hq) (D₂ := D) hidx hD
      have hsymm : ((φ (n - r * e)).symm D).1.parts = μ.1.parts :=
        congrArg (fun x ↦ x.1.parts) ((φ (n - r * e)).symm_apply_apply μ)
      rw [hμ, hsymm, hq_ur, he']
      exact replicate_add_oddSubpartition p.2.1
    by_cases hmem : r ∈ D.1.parts
    · have ht_val : t = e + 1 := by simp [ht_eq, hmem]
      have ht_odd : ¬ Even t := by
        rw [ht_val, Nat.even_iff]
        rw [Nat.even_iff] at he_even
        omega
      have he' : evenRoundDown t = e := by rw [evenRoundDown_of_not_even ht_odd, ht_val]; simp
      have hD : (invRepeatedDistinct hq).1.parts = D.1.parts := by
        rw [invRepeatedDistinct_parts_of_not_even hq ht_odd, hs.2.2, hq_ur]
        exact Multiset.cons_erase hmem
      exact hfin he' hD
    · have ht_val : t = e := by simp [ht_eq, hmem]
      have ht_even : Even t := by rw [ht_val]; exact he_even
      have he' : evenRoundDown t = e := by rw [evenRoundDown_of_even ht_even, ht_val]
      have hD : (invRepeatedDistinct hq).1.parts = D.1.parts := by
        rw [invRepeatedDistinct_parts_of_even hq ht_even, hs.2.2]
        exact Multiset.erase_of_notMem hmem
      exact hfin he' hD
  right_inv q := by
    ext1
    apply Nat.Partition.ext
    rw [multToRepeated_parts]
    set p := (repeatedToMult φ n P q).1
    set hp := (repeatedToMult φ n P q).2.1
    set r := uniqueRepeatedPart q.1
    set t := q.1.parts.count r
    set e := evenRoundDown t
    have ht_ge : 2 ≤ t := two_le_count_uniqueRepeatedPart q.2.1
    set D := invRepeatedDistinct q.2.1
    set μ := (φ (n - e * r)).symm D
    have hs := repeatedToMult_spec φ n P q
    have hidx : n - p.parts.count (uniqueEvenPart p) * uniqueEvenPart p = n - e * r := by
      rw [hs.1, hs.2.1, mul_comm]
    have hD_fwd := bij_parts_congr φ (μ₁ := oddSubpartition hp) (μ₂ := μ) hidx hs.2.2
    have happly : (φ (n - e * r) μ).1.parts = D.1.parts :=
      congrArg (fun x ↦ x.1.parts) ((φ (n - e * r)).apply_symm_apply D)
    rw [hD_fwd, happly, hs.1, hs.2.1]
    by_cases ht : Even t
    · rw [invRepeatedDistinct_parts_of_even q.2.1 ht,
        evenRoundDown_of_even (t := q.1.parts.count (uniqueRepeatedPart q.1)) ht]
      exact replicate_add_distinctSubpartition q.2.1
    · rw [invRepeatedDistinct_parts_of_not_even q.2.1 ht,
        evenRoundDown_of_not_even (t := q.1.parts.count (uniqueRepeatedPart q.1)) ht,
        ← Multiset.singleton_add, ← add_assoc,
        add_comm (Multiset.replicate _ _) {uniqueRepeatedPart q.1}, Multiset.singleton_add,
        ← Multiset.replicate_succ, Nat.sub_add_cancel (Nat.le_trans (Nat.le_succ 1) ht_ge)]
      exact replicate_add_distinctSubpartition q.2.1

private theorem equivMultToRepeated_parts (φ : OddDistinctBij) (n : ℕ) (P : ℕ → Prop)
    (hP : ∀ r, P r → 0 < r)
    (p : {p : n.Partition // HasUniqueEvenPart p ∧ P (p.parts.count (uniqueEvenPart p))}) :
    let e := uniqueEvenPart p.1
    let m := p.1.parts.count e
    let D := (φ (n - m * e) (oddSubpartition p.2.1)).1
    (equivMultToRepeated φ n P hP p).1.parts =
      if m ∉ D.parts then Multiset.replicate e m + D.parts
      else Multiset.replicate (e + 1) m + D.parts.erase m := by
  change (multToRepeated φ n P hP p).1.parts = _
  rw [multToRepeated_parts]
  split_ifs with h1
  · rw [Multiset.replicate_succ, Multiset.cons_add, ← Multiset.add_cons, Multiset.cons_erase h1]
  · rfl

/-- Combinatorial bijection `B_o'(n) ≃ C_o(n)` parameterized by any odd-to-distinct bijection
`φ`. -/
def equivBOddPrimeCOdd (φ : OddDistinctBij) (n : ℕ) :
    {p : n.Partition // p ∈ uniqueEvenOddMult n} ≃
      {p : n.Partition // p ∈ uniqueRepeatedOdd n} :=
  (Equiv.subtypeEquivRight (fun _ ↦ mem_uniqueEvenOddMult)).trans
    ((equivMultToRepeated φ n Odd (fun _ h ↦ h.pos)).trans
      (Equiv.subtypeEquivRight (fun _ ↦ mem_uniqueRepeatedOdd.symm)))

/-- Explicit characterization of the output partition parts under `equivBOddPrimeCOdd`. -/
theorem equivBOddPrimeCOdd_parts (φ : OddDistinctBij) (n : ℕ)
    (p : {p : n.Partition // p ∈ uniqueEvenOddMult n}) :
    let e := uniqueEvenPart p.1
    let m := p.1.parts.count e
    let D := (φ (n - m * e) (oddSubpartition (mem_uniqueEvenOddMult.mp p.2).1)).1
    (equivBOddPrimeCOdd φ n p).1.parts =
      if m ∉ D.parts then Multiset.replicate e m + D.parts
      else Multiset.replicate (e + 1) m + D.parts.erase m :=
  equivMultToRepeated_parts φ n Odd (fun _ h ↦ h.pos) ⟨p.1, mem_uniqueEvenOddMult.mp p.2⟩

/-- Explicit characterization of the inverse map `(equivBOddPrimeCOdd φ n).symm` on partition
parts. -/
theorem equivBOddPrimeCOdd_symm_parts (φ : OddDistinctBij) (n : ℕ)
    (q : {q : n.Partition // q ∈ uniqueRepeatedOdd n}) :
    let r := uniqueRepeatedPart q.1
    let t := q.1.parts.count r
    let D_rest := distinctSubpartition (mem_uniqueRepeatedOdd.mp q.2).1
    ((equivBOddPrimeCOdd φ n).symm q).1.parts =
      if Even t then
        Multiset.replicate r t +
          ((φ (n - t * r)).symm ⟨D_rest.1, (mem_distinctAvoids.mp D_rest.2).1⟩).1.parts
      else
        Multiset.replicate r (t - 1) +
          ((φ (r + (n - t * r))).symm
            (insertDistinctPart (q.1.parts_pos (uniqueRepeatedPart_mem_parts
              (mem_uniqueRepeatedOdd.mp q.2).1))
              ⟨D_rest.1, (mem_distinctAvoids.mp D_rest.2).1⟩
              (mem_distinctAvoids.mp D_rest.2).2)).1.parts := by
  change (repeatedToMult φ n Odd ⟨q.1, mem_uniqueRepeatedOdd.mp q.2⟩).1.parts = _
  rw [repeatedToMult_parts]
  have hq := (mem_uniqueRepeatedOdd.mp q.2).1
  by_cases ht : Even (q.1.parts.count (uniqueRepeatedPart q.1))
  · have he := evenRoundDown_of_even ht
    have hD := bij_symm_parts_congr φ
      (D₂ := ⟨(distinctSubpartition hq).1, (mem_distinctAvoids.mp (distinctSubpartition hq).2).1⟩)
      (by rw [he]) (invRepeatedDistinct_parts_of_even hq ht)
    rw [hD, he, ite_eq_left_iff.mpr (fun h ↦ absurd ht h)]
  · have he := evenRoundDown_of_not_even ht
    have hle := count_uniqueRepeatedPart_mul_le q.1
    have ht_ge := two_le_count_uniqueRepeatedPart hq
    have hidx : n - evenRoundDown (q.1.parts.count (uniqueRepeatedPart q.1)) *
        uniqueRepeatedPart q.1 = uniqueRepeatedPart q.1 +
          (n - q.1.parts.count (uniqueRepeatedPart q.1) * uniqueRepeatedPart q.1) := by
      rw [he]; exact (arith_dec_sub (Nat.le_trans (Nat.le_succ 1) ht_ge) hle).symm
    have hD := bij_symm_parts_congr φ
      (D₂ := insertDistinctPart (q.1.parts_pos (uniqueRepeatedPart_mem_parts hq))
        ⟨(distinctSubpartition hq).1, (mem_distinctAvoids.mp (distinctSubpartition hq).2).1⟩
        (mem_distinctAvoids.mp (distinctSubpartition hq).2).2)
      hidx (by rw [invRepeatedDistinct_parts_of_not_even hq ht, insertDistinctPart_parts])
    rw [hD, he, ite_eq_right_iff.mpr (fun h ↦ absurd h ht)]

/-- Combinatorial proof of `b_o'(n) = c_o(n)` for any odd-to-distinct bijection `φ`. -/
theorem bPrimeOdd_eq_cOdd_combinatorial (φ : OddDistinctBij) (n : ℕ) : bPrimeOdd n = cOdd n := by
  rw [bPrimeOdd_def, cOdd_def]
  simpa only [Fintype.card_coe] using Fintype.card_congr (equivBOddPrimeCOdd φ n)

/-- Combinatorial bijection `B_e'(n) ≃ C_e(n)` parameterized by any odd-to-distinct bijection
`φ`. -/
def equivBEvenPrimeCEven (φ : OddDistinctBij) (n : ℕ) :
    {p : n.Partition // p ∈ uniqueEvenEvenMult n} ≃
      {p : n.Partition // p ∈ uniqueRepeatedEven n} :=
  (Equiv.subtypeEquivRight (fun _ ↦ by
    rw [mem_uniqueEvenEvenMult]
    exact ⟨fun ⟨hp, he⟩ ↦ ⟨hp, count_uniqueEvenPart_pos hp, he⟩,
      fun ⟨hp, _, he⟩ ↦ ⟨hp, he⟩⟩)).trans
    ((equivMultToRepeated φ n (fun r ↦ 0 < r ∧ Even r) (fun _ h ↦ h.1)).trans
      (Equiv.subtypeEquivRight (fun q ↦ by
        rw [mem_uniqueRepeatedEven]
        exact ⟨fun ⟨hq, _, he⟩ ↦ ⟨hq, he⟩,
          fun ⟨hq, he⟩ ↦ ⟨hq, q.parts_pos (uniqueRepeatedPart_mem_parts hq), he⟩⟩)))

/-- Explicit characterization of the output partition parts under `equivBEvenPrimeCEven`. -/
theorem equivBEvenPrimeCEven_parts (φ : OddDistinctBij) (n : ℕ)
    (p : {p : n.Partition // p ∈ uniqueEvenEvenMult n}) :
    let e := uniqueEvenPart p.1
    let m := p.1.parts.count e
    let D := (φ (n - m * e) (oddSubpartition (mem_uniqueEvenEvenMult.mp p.2).1)).1
    (equivBEvenPrimeCEven φ n p).1.parts =
      if m ∉ D.parts then Multiset.replicate e m + D.parts
      else Multiset.replicate (e + 1) m + D.parts.erase m :=
  equivMultToRepeated_parts φ n (fun r ↦ 0 < r ∧ Even r) (fun _ h ↦ h.1)
    ⟨p.1, (mem_uniqueEvenEvenMult.mp p.2).1,
      count_uniqueEvenPart_pos (mem_uniqueEvenEvenMult.mp p.2).1,
      (mem_uniqueEvenEvenMult.mp p.2).2⟩

/-- Combinatorial proof of `b_e'(n) = c_e(n)` for any odd-to-distinct bijection `φ`. -/
theorem bPrimeEven_eq_cEven_combinatorial (φ : OddDistinctBij) (n : ℕ) :
    bPrimeEven n = cEven n := by
  rw [bPrimeEven_def, cEven_def]
  simpa only [Fintype.card_coe] using Fintype.card_congr (equivBEvenPrimeCEven φ n)

/-! ### Combinatorial Proof of `(eq3)` (`main.tex:359-383`) -/

private def stepIncErase {n : ℕ} (φ : OddDistinctBij) (p : n.Partition)
    (hp : HasUniqueEvenPart p)
    (he : uniqueEvenPart p ∈ (φ (n - p.parts.count (uniqueEvenPart p) * uniqueEvenPart p)
      (oddSubpartition hp)).1.parts) : n.Partition :=
  let e := uniqueEvenPart p
  let m := p.parts.count e
  let D := φ (n - m * e) (oddSubpartition hp)
  let μ' := (φ ((n - m * e) - e)).symm (eraseDistinctPart D he)
  mkReplicateAddMultiset (uniqueEvenPart_pos hp) (fun _ hx ↦ μ'.1.parts_pos hx)
    (by
      rw [μ'.1.parts_sum]
      exact arith_inc (count_uniqueEvenPart_mul_le hp) (Nat.Partition.le_of_mem_parts he))

private theorem stepIncErase_parts {n : ℕ} (φ : OddDistinctBij) (p : n.Partition)
    (hp : HasUniqueEvenPart p)
    (he : uniqueEvenPart p ∈ (φ (n - p.parts.count (uniqueEvenPart p) * uniqueEvenPart p)
      (oddSubpartition hp)).1.parts) :
    (stepIncErase φ p hp he).parts =
      Multiset.replicate (p.parts.count (uniqueEvenPart p) + 1) (uniqueEvenPart p) +
        ((φ ((n - p.parts.count (uniqueEvenPart p) * uniqueEvenPart p) -
          uniqueEvenPart p)).symm (eraseDistinctPart
            (φ (n - p.parts.count (uniqueEvenPart p) * uniqueEvenPart p)
              (oddSubpartition hp)) he)).1.parts :=
  rfl

private def stepDecInsert {n : ℕ} (φ : OddDistinctBij) (p : n.Partition)
    (hp : HasUniqueEvenPart p) (hm : 2 ≤ p.parts.count (uniqueEvenPart p))
    (he : uniqueEvenPart p ∉ (φ (n - p.parts.count (uniqueEvenPart p) * uniqueEvenPart p)
      (oddSubpartition hp)).1.parts) : n.Partition :=
  let e := uniqueEvenPart p
  let m := p.parts.count e
  let D := φ (n - m * e) (oddSubpartition hp)
  let μ' := (φ (e + (n - m * e))).symm (insertDistinctPart (uniqueEvenPart_pos hp) D he)
  mkReplicateAddMultiset (uniqueEvenPart_pos hp) (fun _ hx ↦ μ'.1.parts_pos hx)
    (by
      rw [μ'.1.parts_sum]
      exact arith_dec (by omega) (count_uniqueEvenPart_mul_le hp))

private theorem stepDecInsert_parts {n : ℕ} (φ : OddDistinctBij) (p : n.Partition)
    (hp : HasUniqueEvenPart p) (hm : 2 ≤ p.parts.count (uniqueEvenPart p))
    (he : uniqueEvenPart p ∉ (φ (n - p.parts.count (uniqueEvenPart p) * uniqueEvenPart p)
      (oddSubpartition hp)).1.parts) :
    (stepDecInsert φ p hp hm he).parts =
      Multiset.replicate (p.parts.count (uniqueEvenPart p) - 1) (uniqueEvenPart p) +
        ((φ (uniqueEvenPart p + (n - p.parts.count (uniqueEvenPart p) *
          uniqueEvenPart p))).symm (insertDistinctPart (uniqueEvenPart_pos hp)
            (φ (n - p.parts.count (uniqueEvenPart p) * uniqueEvenPart p)
              (oddSubpartition hp)) he)).1.parts :=
  rfl

private theorem stepIncErase_spec {n : ℕ} (φ : OddDistinctBij) (p : n.Partition)
    (hp : HasUniqueEvenPart p)
    (he : uniqueEvenPart p ∈ (φ (n - p.parts.count (uniqueEvenPart p) * uniqueEvenPart p)
      (oddSubpartition hp)).1.parts) :
    let q := stepIncErase φ p hp he
    HasUniqueEvenPart q ∧ uniqueEvenPart q = uniqueEvenPart p ∧
      q.parts.count (uniqueEvenPart p) = p.parts.count (uniqueEvenPart p) + 1 ∧
      ∀ hq : HasUniqueEvenPart q,
        (oddSubpartition hq).1.parts =
          ((φ ((n - p.parts.count (uniqueEvenPart p) * uniqueEvenPart p) -
            uniqueEvenPart p)).symm (eraseDistinctPart
              (φ (n - p.parts.count (uniqueEvenPart p) * uniqueEvenPart p)
                (oddSubpartition hp)) he)).1.parts ∧
        uniqueEvenPart q ∉ (φ (n - q.parts.count (uniqueEvenPart q) * uniqueEvenPart q)
          (oddSubpartition hq)).1.parts := by
  set e := uniqueEvenPart p
  set m := p.parts.count e
  set D := φ (n - m * e) (oddSubpartition hp)
  set μ' := (φ ((n - m * e) - e)).symm (eraseDistinctPart D he)
  have hprop := hasUniqueEvenPart_of_parts_eq (even_uniqueEvenPart hp) (Nat.succ_pos m) μ'
    (stepIncErase_parts φ p hp he)
  refine ⟨hprop.1, hprop.2.1, hprop.2.2.1, fun hq ↦ ⟨hprop.2.2.2 hq, ?_⟩⟩
  have hidx : n - (stepIncErase φ p hp he).parts.count (uniqueEvenPart (stepIncErase φ p hp he)) *
      uniqueEvenPart (stepIncErase φ p hp he) = (n - m * e) - e := by
    rw [hprop.2.1, hprop.2.2.1]
    exact arith_inc_idx
  have hD := bij_parts_congr φ hidx (hprop.2.2.2 hq)
  have happly : (φ ((n - m * e) - e) μ').1.parts = (eraseDistinctPart D he).1.parts :=
    congrArg (fun x ↦ x.1.parts) ((φ ((n - m * e) - e)).apply_symm_apply (eraseDistinctPart D he))
  rw [hD, happly, hprop.2.1]
  exact notMem_eraseDistinctPart D he

private theorem stepDecInsert_spec {n : ℕ} (φ : OddDistinctBij) (p : n.Partition)
    (hp : HasUniqueEvenPart p) (hm : 2 ≤ p.parts.count (uniqueEvenPart p))
    (he : uniqueEvenPart p ∉ (φ (n - p.parts.count (uniqueEvenPart p) * uniqueEvenPart p)
      (oddSubpartition hp)).1.parts) :
    let q := stepDecInsert φ p hp hm he
    HasUniqueEvenPart q ∧ uniqueEvenPart q = uniqueEvenPart p ∧
      q.parts.count (uniqueEvenPart p) = p.parts.count (uniqueEvenPart p) - 1 ∧
      ∀ hq : HasUniqueEvenPart q,
        (oddSubpartition hq).1.parts =
          ((φ (uniqueEvenPart p + (n - p.parts.count (uniqueEvenPart p) *
            uniqueEvenPart p))).symm (insertDistinctPart (uniqueEvenPart_pos hp)
              (φ (n - p.parts.count (uniqueEvenPart p) * uniqueEvenPart p)
                (oddSubpartition hp)) he)).1.parts ∧
        uniqueEvenPart q ∈ (φ (n - q.parts.count (uniqueEvenPart q) * uniqueEvenPart q)
          (oddSubpartition hq)).1.parts := by
  set e := uniqueEvenPart p
  set m := p.parts.count e
  set D := φ (n - m * e) (oddSubpartition hp)
  set μ' := (φ (e + (n - m * e))).symm (insertDistinctPart (uniqueEvenPart_pos hp) D he)
  have hprop := hasUniqueEvenPart_of_parts_eq (even_uniqueEvenPart hp) (Nat.sub_pos_of_lt hm) μ'
    (stepDecInsert_parts φ p hp hm he)
  refine ⟨hprop.1, hprop.2.1, hprop.2.2.1, fun hq ↦ ⟨hprop.2.2.2 hq, ?_⟩⟩
  have hidx : n - (stepDecInsert φ p hp hm he).parts.count
      (uniqueEvenPart (stepDecInsert φ p hp hm he)) *
      uniqueEvenPart (stepDecInsert φ p hp hm he) = e + (n - m * e) := by
    rw [hprop.2.1, hprop.2.2.1]
    exact arith_dec_idx (Nat.le_trans (Nat.le_succ 1) hm) (count_uniqueEvenPart_mul_le hp)
  have hD := bij_parts_congr φ hidx (hprop.2.2.2 hq)
  have happly : (φ (e + (n - m * e)) μ').1.parts =
      (insertDistinctPart (uniqueEvenPart_pos hp) D he).1.parts :=
    congrArg (fun x ↦ x.1.parts)
      ((φ (e + (n - m * e))).apply_symm_apply (insertDistinctPart (uniqueEvenPart_pos hp) D he))
  rw [hD, happly, insertDistinctPart_parts, hprop.2.1]
  exact Multiset.mem_cons_self e D.1.parts

private theorem stepDecInsert_stepIncErase {n : ℕ} (φ : OddDistinctBij) (p : n.Partition)
    (hp : HasUniqueEvenPart p)
    (he : uniqueEvenPart p ∈ (φ (n - p.parts.count (uniqueEvenPart p) * uniqueEvenPart p)
      (oddSubpartition hp)).1.parts)
    (hq : HasUniqueEvenPart (stepIncErase φ p hp he))
    (hm : 2 ≤ (stepIncErase φ p hp he).parts.count (uniqueEvenPart (stepIncErase φ p hp he)))
    (hnot : uniqueEvenPart (stepIncErase φ p hp he) ∉
      (φ (n - (stepIncErase φ p hp he).parts.count
        (uniqueEvenPart (stepIncErase φ p hp he)) *
        uniqueEvenPart (stepIncErase φ p hp he)) (oddSubpartition hq)).1.parts) :
    stepDecInsert φ (stepIncErase φ p hp he) hq hm hnot = p := by
  have hs := stepIncErase_spec φ p hp he
  set q := stepIncErase φ p hp he
  set e := uniqueEvenPart p
  set m := p.parts.count e
  set D := φ (n - m * e) (oddSubpartition hp)
  have hq_ue : uniqueEvenPart q = e := hs.2.1
  have hq_cnt : q.parts.count e = m + 1 := hs.2.2.1
  have hidx_q : n - q.parts.count (uniqueEvenPart q) * uniqueEvenPart q = (n - m * e) - e := by
    rw [hq_ue, hq_cnt]
    exact arith_inc_idx
  have hD_q : (φ (n - q.parts.count (uniqueEvenPart q) * uniqueEvenPart q)
      (oddSubpartition hq)).1.parts = D.1.parts.erase e := by
    have hcon := bij_parts_congr φ hidx_q (hs.2.2.2 hq).1
    have happly := congrArg (fun x ↦ x.1.parts)
      ((φ ((n - m * e) - e)).apply_symm_apply (eraseDistinctPart D he))
    rw [hcon, happly, eraseDistinctPart_parts]
  have hD_rec : (insertDistinctPart (uniqueEvenPart_pos hq)
      (φ (n - q.parts.count (uniqueEvenPart q) * uniqueEvenPart q) (oddSubpartition hq))
      hnot).1.parts = D.1.parts := by
    rw [insertDistinctPart_parts, hD_q, hq_ue]; exact Multiset.cons_erase he
  have hidx_rec : uniqueEvenPart q +
      (n - q.parts.count (uniqueEvenPart q) * uniqueEvenPart q) = n - m * e := by
    have he_le := Nat.Partition.le_of_mem_parts he
    rw [hidx_q, hq_ue]; exact Nat.add_sub_of_le he_le
  have hμ_rec : ((φ (uniqueEvenPart q +
      (n - q.parts.count (uniqueEvenPart q) * uniqueEvenPart q))).symm
      (insertDistinctPart (uniqueEvenPart_pos hq) _ hnot)).1.parts =
      (oddSubpartition hp).1.parts := by
    have hcon := bij_symm_parts_congr φ (D₂ := D) hidx_rec hD_rec
    have hsymm := congrArg (fun x ↦ x.1.parts)
      ((φ (n - m * e)).symm_apply_apply (oddSubpartition hp))
    exact hcon.trans hsymm
  apply Nat.Partition.ext
  rw [stepDecInsert_parts, hμ_rec, hq_ue, hq_cnt, Nat.add_sub_cancel]
  exact replicate_add_oddSubpartition hp

private theorem stepIncErase_stepDecInsert {n : ℕ} (φ : OddDistinctBij) (p : n.Partition)
    (hp : HasUniqueEvenPart p) (hm : 2 ≤ p.parts.count (uniqueEvenPart p))
    (he : uniqueEvenPart p ∉ (φ (n - p.parts.count (uniqueEvenPart p) * uniqueEvenPart p)
      (oddSubpartition hp)).1.parts)
    (hq : HasUniqueEvenPart (stepDecInsert φ p hp hm he))
    (hmem : uniqueEvenPart (stepDecInsert φ p hp hm he) ∈
      (φ (n - (stepDecInsert φ p hp hm he).parts.count
        (uniqueEvenPart (stepDecInsert φ p hp hm he)) *
        uniqueEvenPart (stepDecInsert φ p hp hm he)) (oddSubpartition hq)).1.parts) :
    stepIncErase φ (stepDecInsert φ p hp hm he) hq hmem = p := by
  have hs := stepDecInsert_spec φ p hp hm he
  set q := stepDecInsert φ p hp hm he
  set e := uniqueEvenPart p
  set m := p.parts.count e
  set D := φ (n - m * e) (oddSubpartition hp)
  have hq_ue : uniqueEvenPart q = e := hs.2.1
  have hq_cnt : q.parts.count e = m - 1 := hs.2.2.1
  have hidx_q : n - q.parts.count (uniqueEvenPart q) * uniqueEvenPart q = e + (n - m * e) := by
    rw [hq_ue, hq_cnt]
    exact arith_dec_idx (Nat.le_trans (Nat.le_succ 1) hm) (count_uniqueEvenPart_mul_le hp)
  have hD_q : (φ (n - q.parts.count (uniqueEvenPart q) * uniqueEvenPart q)
      (oddSubpartition hq)).1.parts = e ::ₘ D.1.parts := by
    have hcon := bij_parts_congr φ hidx_q (hs.2.2.2 hq).1
    have happly := congrArg (fun x ↦ x.1.parts)
      ((φ (e + (n - m * e))).apply_symm_apply (insertDistinctPart (uniqueEvenPart_pos hp) D he))
    rw [hcon, happly, insertDistinctPart_parts]
  have hD_rec : (eraseDistinctPart
      (φ (n - q.parts.count (uniqueEvenPart q) * uniqueEvenPart q) (oddSubpartition hq))
      hmem).1.parts = D.1.parts := by
    rw [eraseDistinctPart_parts, hD_q, hq_ue]; exact Multiset.erase_cons_head e D.1.parts
  have hidx_rec : (n - q.parts.count (uniqueEvenPart q) * uniqueEvenPart q) -
      uniqueEvenPart q = n - m * e := by
    rw [hidx_q, hq_ue, Nat.add_sub_cancel_left]
  have hμ_rec : ((φ ((n - q.parts.count (uniqueEvenPart q) * uniqueEvenPart q) -
      uniqueEvenPart q)).symm (eraseDistinctPart _ hmem)).1.parts =
      (oddSubpartition hp).1.parts := by
    have hcon := bij_symm_parts_congr φ (D₂ := D) hidx_rec hD_rec
    have hsymm := congrArg (fun x ↦ x.1.parts)
      ((φ (n - m * e)).symm_apply_apply (oddSubpartition hp))
    exact hcon.trans hsymm
  apply Nat.Partition.ext
  rw [stepIncErase_parts, hμ_rec, hq_ue, hq_cnt,
    Nat.sub_add_cancel (Nat.le_trans (Nat.le_succ 1) hm)]
  exact replicate_add_oddSubpartition hp

private def forwardBOddPrimeSum (φ : OddDistinctBij) (n : ℕ)
    (p : {p : n.Partition // p ∈ uniqueEvenOddMult n}) :
    {q : n.Partition // q ∈ uniqueEvenEvenMult n} ⊕
      {x : n.Partition × ℕ // x ∈ distinctEvenPartPairs n} :=
  let hp := (mem_uniqueEvenOddMult.mp p.2).1
  let hodd := (mem_uniqueEvenOddMult.mp p.2).2
  let e := uniqueEvenPart p.1
  let m := p.1.parts.count e
  let D := φ (n - m * e) (oddSubpartition hp)
  if he : e ∈ D.1.parts then
    let hs := stepIncErase_spec φ p.1 hp he
    Sum.inl ⟨stepIncErase φ p.1 hp he,
      mem_uniqueEvenEvenMult.mpr ⟨hs.1, by rw [hs.2.1, hs.2.2.1]; exact hodd.add_one⟩⟩
  else if hm : m ≠ 1 then
    have hm3 : 3 ≤ m := three_le_of_odd_ne_one hodd hm
    have hm2 : 2 ≤ p.1.parts.count (uniqueEvenPart p.1) := by change 2 ≤ m; omega
    let hs := stepDecInsert_spec φ p.1 hp hm2 he
    Sum.inl ⟨stepDecInsert φ p.1 hp hm2 he,
      mem_uniqueEvenEvenMult.mpr ⟨hs.1, by rw [hs.2.1, hs.2.2.1]; exact even_sub_one_of_odd hodd⟩⟩
  else
    have hm1 : m = 1 := not_not.mp hm
    let L : n.Partition :=
      { parts := e ::ₘ D.1.parts
        parts_pos := fun hx ↦ by
          rcases Multiset.mem_cons.mp hx with rfl | hx'
          · exact uniqueEvenPart_pos hp
          · exact D.1.parts_pos hx'
        parts_sum := by
          have hle := count_uniqueEvenPart_mul_le hp; change m * e ≤ n at hle
          rw [hm1, one_mul] at hle; rw [Multiset.sum_cons, D.1.parts_sum, hm1, one_mul]
          exact Nat.add_sub_of_le hle }
    have hLdist : L ∈ Nat.Partition.distincts n := by
      have hnd := D.2
      simp only [Nat.Partition.distincts, Finset.mem_filter, Finset.mem_univ, true_and] at hnd ⊢
      exact Multiset.nodup_cons.mpr ⟨he, hnd⟩
    Sum.inr ⟨(L, e), mem_distinctEvenPartPairs.mpr ⟨hLdist, even_uniqueEvenPart hp, by simp [L]⟩⟩

private def backwardBOddPrimeSum (φ : OddDistinctBij) (n : ℕ) :
    {q : n.Partition // q ∈ uniqueEvenEvenMult n} ⊕
        {x : n.Partition × ℕ // x ∈ distinctEvenPartPairs n} →
      {p : n.Partition // p ∈ uniqueEvenOddMult n}
  | Sum.inl q =>
    let hq := (mem_uniqueEvenEvenMult.mp q.2).1
    let heven := (mem_uniqueEvenEvenMult.mp q.2).2
    let e := uniqueEvenPart q.1
    let t := q.1.parts.count e
    let D' := φ (n - t * e) (oddSubpartition hq)
    have ht_pos : 0 < t := count_uniqueEvenPart_pos hq
    have ht2 : 2 ≤ t := two_le_of_pos_of_even ht_pos heven
    if he : e ∈ D'.1.parts then
      let hs := stepIncErase_spec φ q.1 hq he
      ⟨stepIncErase φ q.1 hq he,
        mem_uniqueEvenOddMult.mpr ⟨hs.1, by rw [hs.2.1, hs.2.2.1]; exact Even.add_one heven⟩⟩
    else
      let hs := stepDecInsert_spec φ q.1 hq ht2 he
      ⟨stepDecInsert φ q.1 hq ht2 he,
        mem_uniqueEvenOddMult.mpr
          ⟨hs.1, by rw [hs.2.1, hs.2.2.1]; exact odd_sub_one_of_pos_of_even ht_pos heven⟩⟩
  | Sum.inr x =>
    have hx := mem_distinctEvenPartPairs.mp x.2
    let e := x.1.2
    have he_pos : 0 < e := x.1.1.parts_pos hx.2.2
    let μ := (φ (n - e)).symm (eraseDistinctPart ⟨x.1.1, hx.1⟩ hx.2.2)
    have hsum : 1 * e + (n - e) = n := by
      have he_le : e ≤ n := Nat.Partition.le_of_mem_parts hx.2.2; omega
    let p := mkReplicateAddMultiset he_pos (fun _ hx' ↦ μ.1.parts_pos hx')
      (by simpa [μ.1.parts_sum] using hsum)
    let hprop := hasUniqueEvenPart_of_parts_eq hx.2.1 (by omega : 0 < 1) μ (q := p) rfl
    ⟨p, mem_uniqueEvenOddMult.mpr ⟨hprop.1, by rw [hprop.2.1, hprop.2.2.1]; exact odd_one⟩⟩

/-- Combinatorial bijection `B_o'(n) ≃ B_e'(n) ⊕ A(n)` parameterized by any odd-to-distinct
bijection `φ`. -/
def equivBOddPrimeBEvenPrimeSumDistinctEven (φ : OddDistinctBij) (n : ℕ) :
    {p : n.Partition // p ∈ uniqueEvenOddMult n} ≃
      {q : n.Partition // q ∈ uniqueEvenEvenMult n} ⊕
        {x : n.Partition × ℕ // x ∈ distinctEvenPartPairs n} where
  toFun := forwardBOddPrimeSum φ n
  invFun := backwardBOddPrimeSum φ n
  left_inv p := by
    dsimp only [forwardBOddPrimeSum]
    set hp := (mem_uniqueEvenOddMult.mp p.2).1
    set hodd := (mem_uniqueEvenOddMult.mp p.2).2
    set e := uniqueEvenPart p.1
    set m := p.1.parts.count e
    set D := φ (n - m * e) (oddSubpartition hp)
    split_ifs with he hm
    · dsimp only [backwardBOddPrimeSum]
      have hs := stepIncErase_spec φ p.1 hp he
      have hm_inc : 2 ≤ (stepIncErase φ p.1 hp he).parts.count
          (uniqueEvenPart (stepIncErase φ p.1 hp he)) := by
        have hpos := count_uniqueEvenPart_pos hp
        rw [hs.2.1, hs.2.2.1]; omega
      split_ifs with he_1
      · exact absurd he_1 (hs.2.2.2 _).2
      · exact Subtype.ext (stepDecInsert_stepIncErase φ p.1 hp he hs.1 hm_inc _)
    · dsimp only [backwardBOddPrimeSum]
      have hm3 : 3 ≤ m := three_le_of_odd_ne_one hodd hm
      have hm2 : 2 ≤ p.1.parts.count (uniqueEvenPart p.1) := by change 2 ≤ m; omega
      have hs := stepDecInsert_spec φ p.1 hp hm2 he
      split_ifs with he_1
      · exact Subtype.ext (stepIncErase_stepDecInsert φ p.1 hp hm2 he hs.1 _)
      · exact absurd (hs.2.2.2 _).2 he_1
    · dsimp only [backwardBOddPrimeSum]
      have hm1 : m = 1 := not_not.mp hm
      ext1; apply Nat.Partition.ext
      change Multiset.replicate 1 e + ((φ (n - e)).symm _).1.parts = p.1.parts
      have hD_rec :
          (eraseDistinctPart
            (⟨{ parts := uniqueEvenPart p.1 ::ₘ D.1.parts,
                parts_pos := by
                  intro x hx; rcases Multiset.mem_cons.mp hx with rfl | hx
                  · exact uniqueEvenPart_pos hp
                  · exact D.1.parts_pos hx,
                parts_sum := by
                  rw [Multiset.sum_cons, D.1.parts_sum]
                  have he_le : e ≤ n := Nat.Partition.le_of_mem_parts
                    (Multiset.count_pos.mp (by change 0 < m; omega))
                  change e + (n - m * e) = n; rw [hm1, one_mul]; omega },
              by
                simp only [Nat.Partition.distincts, Finset.mem_filter, Finset.mem_univ, true_and,
                  Multiset.nodup_cons]
                exact ⟨he, (Finset.mem_filter.mp D.2).2⟩⟩ :
              { q : n.Partition // q ∈ Nat.Partition.distincts n })
            (Multiset.mem_cons_self _ _)).1.parts = D.1.parts := by
        rw [eraseDistinctPart_parts]
        exact Multiset.erase_cons_head _ _
      have hμ_rec := bij_symm_parts_congr φ (D₂ := D)
        (by change n - e = n - m * e; rw [hm1, one_mul]) hD_rec
      have hsymm := congrArg (fun x ↦ x.1.parts)
        ((φ (n - m * e)).symm_apply_apply (oddSubpartition hp))
      rw [hμ_rec, hsymm]
      have hrep := replicate_add_oddSubpartition hp
      change Multiset.replicate m e + (oddSubpartition hp).1.parts = p.1.parts at hrep
      rw [hm1] at hrep; exact hrep
  right_inv y := by
    rcases y with q | x
    · dsimp only [backwardBOddPrimeSum]
      set hq := (mem_uniqueEvenEvenMult.mp q.2).1
      set heven := (mem_uniqueEvenEvenMult.mp q.2).2
      set e := uniqueEvenPart q.1
      set t := q.1.parts.count e
      have ht_pos : 0 < t := count_uniqueEvenPart_pos hq
      have ht2 : 2 ≤ t := two_le_of_pos_of_even ht_pos heven
      split_ifs with he
      · dsimp only [forwardBOddPrimeSum]
        have hs := stepIncErase_spec φ q.1 hq he
        split_ifs with he_1 hm_1
        · exact absurd he_1 (hs.2.2.2 _).2
        · exact congrArg Sum.inl (Subtype.ext (stepDecInsert_stepIncErase φ q.1 hq he hs.1
            (by rw [hs.2.1, hs.2.2.1]; change 2 ≤ t + 1; omega) _))
        · exfalso; apply hm_1; rw [hs.2.1, hs.2.2.1]; change t + 1 ≠ 1; omega
      · dsimp only [forwardBOddPrimeSum]
        have hs := stepDecInsert_spec φ q.1 hq ht2 he
        split_ifs with he_1
        · exact congrArg Sum.inl (Subtype.ext (stepIncErase_stepDecInsert φ q.1 hq ht2 he hs.1 _))
        · exact absurd (hs.2.2.2 _).2 he_1
        · exact absurd (hs.2.2.2 _).2 he_1
    · dsimp only [backwardBOddPrimeSum]
      have hx := mem_distinctEvenPartPairs.mp x.2
      set e := x.1.2
      have he_pos : 0 < e := x.1.1.parts_pos hx.2.2
      set D := eraseDistinctPart ⟨x.1.1, hx.1⟩ hx.2.2
      set μ := (φ (n - e)).symm D
      have hsum : 1 * e + (n - e) = n := by
        have he_le : e ≤ n := Nat.Partition.le_of_mem_parts hx.2.2
        omega
      set p := mkReplicateAddMultiset (n := n) (t := 1) he_pos (fun _ hx' ↦ μ.1.parts_pos hx')
        (by rw [μ.1.parts_sum]; exact hsum)
      have hp := hasUniqueEvenPart_of_parts_eq hx.2.1 (by omega : 0 < 1) μ (q := p) rfl
      have hD_parts := bij_parts_congr φ (μ₂ := μ)
        (by rw [hp.2.1, hp.2.2.1, one_mul]) (hp.2.2.2 hp.1)
      have happly := congrArg (fun z ↦ z.1.parts) ((φ (n - e)).apply_symm_apply D)
      have hD_eq : (φ (n - p.parts.count (uniqueEvenPart p) * uniqueEvenPart p)
          (oddSubpartition hp.1)).1.parts = D.1.parts := hD_parts.trans happly
      have he_not : uniqueEvenPart p ∉
          (φ (n - p.parts.count (uniqueEvenPart p) * uniqueEvenPart p)
            (oddSubpartition hp.1)).1.parts := by
        rw [hD_eq, hp.2.1]
        exact notMem_eraseDistinctPart ⟨x.1.1, hx.1⟩ hx.2.2
      have hm_not : ¬ (p.parts.count (uniqueEvenPart p) ≠ 1) := by rw [hp.2.1, hp.2.2.1]; simp
      dsimp only [forwardBOddPrimeSum]
      split_ifs
      · contradiction
      · apply congrArg Sum.inr
        apply Subtype.ext
        refine Prod.ext (Nat.Partition.ext ?_) hp.2.1
        change uniqueEvenPart p ::ₘ
          (φ (n - p.parts.count (uniqueEvenPart p) * uniqueEvenPart p)
            (oddSubpartition hp.1)).1.parts = x.1.1.parts
        rw [hD_eq, hp.2.1, eraseDistinctPart_parts]
        exact Multiset.cons_erase hx.2.2

/-- Explicit piecewise characterization of `equivBOddPrimeBEvenPrimeSumDistinctEven`. -/
theorem equivBOddPrimeBEvenPrimeSumDistinctEven_apply (φ : OddDistinctBij) (n : ℕ)
    (p : {p : n.Partition // p ∈ uniqueEvenOddMult n}) :
    let hp := (mem_uniqueEvenOddMult.mp p.2).1
    let e := uniqueEvenPart p.1
    let m := p.1.parts.count e
    let D := φ (n - m * e) (oddSubpartition hp)
    Sum.map (fun q ↦ q.1.parts) (fun x ↦ (x.1.1.parts, x.1.2))
      (equivBOddPrimeBEvenPrimeSumDistinctEven φ n p) =
      if he : e ∈ D.1.parts then
        Sum.inl (Multiset.replicate (m + 1) e +
          ((φ ((n - m * e) - e)).symm (eraseDistinctPart D he)).1.parts)
      else if m ≠ 1 then
        Sum.inl (Multiset.replicate (m - 1) e +
          ((φ (e + (n - m * e))).symm
            (insertDistinctPart (uniqueEvenPart_pos hp) D he)).1.parts)
      else
        Sum.inr (e ::ₘ D.1.parts, e) := by
  dsimp only [equivBOddPrimeBEvenPrimeSumDistinctEven, Equiv.coe_fn_mk, forwardBOddPrimeSum,
    stepIncErase, stepDecInsert]
  split_ifs <;> rfl

/-- Combinatorial proof of `b_o'(n) = b_e'(n) + a(n)` for any odd-to-distinct bijection `φ`. -/
theorem bPrimeOdd_eq_bPrimeEven_add_evenParts_combinatorial
    (φ : OddDistinctBij) (n : ℕ) :
    bPrimeOdd n = bPrimeEven n + evenPartsInDistincts n := by
  rw [bPrimeOdd_def, bPrimeEven_def, ← card_distinctEvenPartPairs n]
  simpa only [Fintype.card_sum, Fintype.card_coe] using
    Fintype.card_congr (equivBOddPrimeBEvenPrimeSumDistinctEven φ n)

/-- Combinatorial proof of `a(n) = b'(n)` for any odd-to-distinct bijection `φ`. -/
theorem evenPartsInDistincts_eq_bPrimeDiff_combinatorial
    (φ : OddDistinctBij) (n : ℕ) :
    (evenPartsInDistincts n : ℤ) = bPrimeDiff n := by
  have h := bPrimeOdd_eq_bPrimeEven_add_evenParts_combinatorial φ n
  rw [bPrimeDiff_def]
  omega

/-! ### Direct Combinatorial Bijections and Main Identities -/

/-- Direct combinatorial bijection between partitions of `n` having a unique even part value and
partitions of `n` having a unique repeated part value, parameterized by any odd-to-distinct
bijection `φ`. -/
def equivUniqueEvenUniqueRepeated (φ : OddDistinctBij) (n : ℕ) :
    {p : n.Partition // HasUniqueEvenPart p} ≃
      {p : n.Partition // HasUniqueRepeatedPart p} :=
  (Equiv.subtypeEquivRight (fun _ ↦
    ⟨fun hp ↦ ⟨hp, count_uniqueEvenPart_pos hp⟩, fun ⟨hp, _⟩ ↦ hp⟩)).trans
    ((equivMultToRepeated φ n (fun r ↦ 0 < r) (fun _ h ↦ h)).trans
      (Equiv.subtypeEquivRight (fun q ↦
        ⟨fun ⟨hq, _⟩ ↦ hq, fun hq ↦ ⟨hq, q.parts_pos (uniqueRepeatedPart_mem_parts hq)⟩⟩)))

/-- Direct combinatorial bijection `B_o(n) ≃ C_o(n)` when `n` is even. -/
def equivBOddCOddOfEven (φ : OddDistinctBij) {n : ℕ} (hn : Even n) :
    {p : n.Partition // p ∈ uniqueEvenOddLen n} ≃
      {p : n.Partition // p ∈ uniqueRepeatedOdd n} :=
  (Equiv.subtypeEquivRight (fun p ↦ by rw [uniqueEvenOddLen_eq_of_even hn])).trans
    (equivBOddPrimeCOdd φ n)

/-- Direct combinatorial bijection `B_o(n) ≃ C_e(n)` when `n` is odd. -/
def equivBOddCEvenOfOdd (φ : OddDistinctBij) {n : ℕ} (hn : Odd n) :
    {p : n.Partition // p ∈ uniqueEvenOddLen n} ≃
      {p : n.Partition // p ∈ uniqueRepeatedEven n} :=
  (Equiv.subtypeEquivRight (fun p ↦ by rw [uniqueEvenOddLen_eq_of_odd hn])).trans
    (equivBEvenPrimeCEven φ n)

/-- Direct combinatorial bijection `B_e(n) ≃ C_e(n)` when `n` is even. -/
def equivBEvenCEvenOfEven (φ : OddDistinctBij) {n : ℕ} (hn : Even n) :
    {p : n.Partition // p ∈ uniqueEvenEvenLen n} ≃
      {p : n.Partition // p ∈ uniqueRepeatedEven n} :=
  (Equiv.subtypeEquivRight (fun p ↦ by rw [uniqueEvenEvenLen_eq_of_even hn])).trans
    (equivBEvenPrimeCEven φ n)

/-- Direct combinatorial bijection `B_e(n) ≃ C_o(n)` when `n` is odd. -/
def equivBEvenCOddOfOdd (φ : OddDistinctBij) {n : ℕ} (hn : Odd n) :
    {p : n.Partition // p ∈ uniqueEvenEvenLen n} ≃
      {p : n.Partition // p ∈ uniqueRepeatedOdd n} :=
  (Equiv.subtypeEquivRight (fun p ↦ by rw [uniqueEvenEvenLen_eq_of_odd hn])).trans
    (equivBOddPrimeCOdd φ n)

/-- Combinatorial proof of `a(n) = (-1)^n b(n) = c(n)` parameterized by any odd-to-distinct
bijection `φ`, valid for all `n : ℕ`. -/
theorem theorem_1_5_of_equiv (φ : OddDistinctBij) (n : ℕ) :
    (evenPartsInDistincts n : ℤ) = (-1 : ℤ) ^ n * bDiff n ∧
      (-1 : ℤ) ^ n * bDiff n = cDiff n := by
  have ha : (evenPartsInDistincts n : ℤ) = bPrimeDiff n :=
    evenPartsInDistincts_eq_bPrimeDiff_combinatorial φ n
  have hbp : (-1 : ℤ) ^ n * bDiff n = bPrimeDiff n :=
    neg_one_pow_mul_bDiff_eq_bPrimeDiff n
  have hbc : bPrimeDiff n = cDiff n := by
    rw [bPrimeDiff_def, cDiff_def, bPrimeOdd_eq_cOdd_combinatorial φ n,
      bPrimeEven_eq_cEven_combinatorial φ n]
  exact ⟨ha.trans hbp.symm, hbp.trans hbc⟩

/-- Combinatorial proof of the parity-split identities `(b_o(n), b_e(n)) = (c_o(n), c_e(n))` for
even `n` and `(c_e(n), c_o(n))` for odd `n`, parameterized by any odd-to-distinct bijection `φ`. -/
theorem theorem_1_6_of_equiv (φ : OddDistinctBij) (n : ℕ) :
    (Even n → bOdd n = cOdd n) ∧ (Odd n → bOdd n = cEven n) ∧
      (Even n → bEven n = cEven n) ∧ (Odd n → bEven n = cOdd n) := by
  refine ⟨fun hn ↦ ?_, fun hn ↦ ?_, fun hn ↦ ?_, fun hn ↦ ?_⟩
  · rw [bOdd_def, cOdd_def]
    simpa only [Fintype.card_coe] using Fintype.card_congr (equivBOddCOddOfEven φ hn)
  · rw [bOdd_def, cEven_def]
    simpa only [Fintype.card_coe] using Fintype.card_congr (equivBOddCEvenOfOdd φ hn)
  · rw [bEven_def, cEven_def]
    simpa only [Fintype.card_coe] using Fintype.card_congr (equivBEvenCEvenOfEven φ hn)
  · rw [bEven_def, cOdd_def]
    simpa only [Fintype.card_coe] using Fintype.card_congr (equivBEvenCOddOfOdd φ hn)

/-- Combinatorial proof of `a(n) = (-1)^n b(n) = c(n)` for all `n : ℕ`, instantiated with
Glaisher's bijection `Nat.Partition.glaisherOddDistinctEquiv`. -/
theorem theorem_1_5 (n : ℕ) :
    (evenPartsInDistincts n : ℤ) = (-1 : ℤ) ^ n * bDiff n ∧
      (-1 : ℤ) ^ n * bDiff n = cDiff n :=
  theorem_1_5_of_equiv Nat.Partition.glaisherOddDistinctEquiv n

/-- Combinatorial proof of the parity-split identities between `b_o(n), b_e(n)` and
`c_o(n), c_e(n)` for all `n : ℕ`, instantiated with Glaisher's bijection
`Nat.Partition.glaisherOddDistinctEquiv`. -/
theorem theorem_1_6 (n : ℕ) :
    (Even n → bOdd n = cOdd n) ∧ (Odd n → bOdd n = cEven n) ∧
      (Even n → bEven n = cEven n) ∧ (Odd n → bEven n = cOdd n) :=
  theorem_1_6_of_equiv Nat.Partition.glaisherOddDistinctEquiv n

/-- Beck's partition identity: the number of partitions of `n` in which the set of even parts has
cardinality `1` equals the number of partitions of `n` in which exactly one part is repeated,
`b_o(n) + b_e(n) = c_o(n) + c_e(n)`. -/
theorem bOdd_add_bEven_eq_cOdd_add_cEven (n : ℕ) :
    bOdd n + bEven n = cOdd n + cEven n := by
  have h := theorem_1_6 n
  rcases Nat.even_or_odd n with hn | hn
  · rw [h.1 hn, h.2.2.1 hn]
  · rw [h.2.1 hn, h.2.2.2 hn, add_comm]

end Papers.arxiv_2207_03661
