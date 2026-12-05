module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Zahraa Mohsen and Hussein Mourtada,
"Neighborly partitions and the numerators of Rogers-Ramanujan identities",
arXiv:2201.02481v1 (2022-01-07), https://arxiv.org/abs/2201.02481.
Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.Combinatorics.Enumerative.Partition.Basic

/-!
# Partition Families for Neighborly and Rogers-Ramanujan Identities

This module defines the integer partition families from Section 1 of Zahraa Mohsen and Hussein
Mourtada, *Neighborly partitions and the numerators of Rogers-Ramanujan identities*
(`arXiv:2201.02481v1`): partition size $\mathrm{size}(\lambda)$, the classical Rogers-Ramanujan
families $\mathcal{T}_i(n)$ and $\mathcal{E}_i(n)$, the neighborly partition family
$\mathcal{N}_i(n)$, and the distinct congruence partition family $\mathcal{R}_i(n)$.

## Main declarations

* `Papers.arxiv_2201_02481.partSize`: partition size $\mathrm{size}(\lambda)$ (number of parts
  counted with multiplicity).
* `Papers.arxiv_2201_02481.IsRogersRamanujanT`, `Papers.arxiv_2201_02481.rogersRamanujanT`,
  `Papers.arxiv_2201_02481.IsRogersRamanujanE`, `Papers.arxiv_2201_02481.rogersRamanujanE`:
  classical Rogers-Ramanujan partition families $\mathcal{T}_i(n)$ and $\mathcal{E}_i(n)$.
* `Papers.arxiv_2201_02481.IsNeighborly`, `Papers.arxiv_2201_02481.neighborlyPartitions`:
  neighborly partitions $\mathcal{N}_i(n)$ and their multiset characterization.
* `Papers.arxiv_2201_02481.IsRogersRamanujanR`, `Papers.arxiv_2201_02481.rogersRamanujanR`:
  partitions $\mathcal{R}_i(n)$ into distinct parts $\ge 3 - i$ congruent to $0, \pm i \pmod 5$.

## Source correspondence

* Section 1, line 59 and Theorem 1 (, `main.tex` lines 61–67):
  `Papers.arxiv_2201_02481.partSize`, `Papers.arxiv_2201_02481.IsRogersRamanujanT`,
  `Papers.arxiv_2201_02481.rogersRamanujanT`, `Papers.arxiv_2201_02481.IsRogersRamanujanE`,
  `Papers.arxiv_2201_02481.rogersRamanujanE`.
* Section 1, Definition 2 and line 130 (`main.tex` lines 76–87, 130–131):
  `Papers.arxiv_2201_02481.IsNeighborly`, `Papers.arxiv_2201_02481.neighborlyPartitions`,
  `Papers.arxiv_2201_02481.IsRogersRamanujanR`, `Papers.arxiv_2201_02481.rogersRamanujanR`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2201_02481

/-! ### Partition size and Rogers-Ramanujan partition families -/

/-- The size (number of parts, counted with multiplicity) of an integer partition `p`. -/
@[expose]
def partSize {n : ℕ} (p : n.Partition) : ℕ := p.parts.card

theorem partSize_def {n : ℕ} (p : n.Partition) : partSize p = p.parts.card := by rfl

@[simp, grind =]
theorem partSize_zero (p : (0 : ℕ).Partition) : partSize p = 0 := by simp [partSize]

@[simp, grind =]
theorem partSize_indiscrete_of_ne_zero {n : ℕ} (hn : n ≠ 0) :
    partSize (Nat.Partition.indiscrete n) = 1 := by simp [partSize, hn]

/-- Predicate for $\mathcal{T}_i(n)$: partitions without equal or consecutive parts in which `1`
appears at most `i - 1` times. -/
@[expose]
def IsRogersRamanujanT (i : ℕ) {n : ℕ} (p : n.Partition) : Prop :=
  (∀ a, p.parts.count a ≤ 1) ∧ (∀ a ∈ p.parts, a + 1 ∉ p.parts) ∧ p.parts.count 1 ≤ i - 1

theorem isRogersRamanujanT_def (i : ℕ) {n : ℕ} (p : n.Partition) :
    IsRogersRamanujanT i p ↔
      (∀ a, p.parts.count a ≤ 1) ∧ (∀ a ∈ p.parts, a + 1 ∉ p.parts) ∧
        p.parts.count 1 ≤ i - 1 := Iff.rfl

/-- Characterization of `IsRogersRamanujanT` using `Multiset.Nodup`. -/
theorem isRogersRamanujanT_iff_nodup {i n : ℕ} {p : n.Partition} :
    IsRogersRamanujanT i p ↔
      p.parts.Nodup ∧ (∀ a ∈ p.parts, a + 1 ∉ p.parts) ∧ p.parts.count 1 ≤ i - 1 := by
  rw [IsRogersRamanujanT, Multiset.nodup_iff_count_le_one]

/-- Decidability of `IsRogersRamanujanT`. -/
instance instDecidablePredIsRogersRamanujanT (i n : ℕ) :
    DecidablePred (IsRogersRamanujanT i (n := n)) := fun _ ↦
  decidable_of_iff' _ isRogersRamanujanT_iff_nodup

/-- The finite set $\mathcal{T}_i(n)$ of partitions of `n` without equal or consecutive parts in
which `1` appears at most `i - 1` times. -/
noncomputable def rogersRamanujanT (i n : ℕ) : Finset n.Partition :=
  Finset.univ.filter (IsRogersRamanujanT i)

theorem rogersRamanujanT_def (i n : ℕ) :
    rogersRamanujanT i n = Finset.univ.filter (IsRogersRamanujanT i) := by rfl

@[simp, grind =]
theorem mem_rogersRamanujanT {i n : ℕ} {p : n.Partition} :
    p ∈ rogersRamanujanT i n ↔ IsRogersRamanujanT i p := by simp [rogersRamanujanT]

@[simp, grind =]
theorem isRogersRamanujanT_one_iff {n : ℕ} {p : n.Partition} :
    IsRogersRamanujanT 1 p ↔
      (∀ a, p.parts.count a ≤ 1) ∧ (∀ a ∈ p.parts, a + 1 ∉ p.parts) ∧ 1 ∉ p.parts := by
  simp [IsRogersRamanujanT]

/-- Equivalent characterization of `IsRogersRamanujanT 1` via the lower bound `2 ≤ a` on parts. -/
theorem isRogersRamanujanT_one_iff_two_le {n : ℕ} {p : n.Partition} :
    IsRogersRamanujanT 1 p ↔
      (∀ a, p.parts.count a ≤ 1) ∧ (∀ a ∈ p.parts, a + 1 ∉ p.parts) ∧
        (∀ a ∈ p.parts, 2 ≤ a) := by
  rw [isRogersRamanujanT_one_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h1 a ha ↦ ?_, fun h2 h1 ↦ ?_⟩
  · have hpos := p.parts_pos ha
    have hne : a ≠ 1 := by rintro rfl; exact h1 ha
    omega
  · have := h2 1 h1; omega

@[simp, grind =]
theorem isRogersRamanujanT_two_iff {n : ℕ} {p : n.Partition} :
    IsRogersRamanujanT 2 p ↔
      (∀ a, p.parts.count a ≤ 1) ∧ (∀ a ∈ p.parts, a + 1 ∉ p.parts) := by
  rw [IsRogersRamanujanT]
  exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2, h1 1⟩⟩

/-- Predicate for $\mathcal{E}_i(n)$: partitions into parts congruent to $\pm(2 + i) \pmod 5$. -/
@[expose]
def IsRogersRamanujanE (i : ℕ) {n : ℕ} (p : n.Partition) : Prop :=
  ∀ a ∈ p.parts, a % 5 = (2 + i) % 5 ∨ a % 5 = (5 - (2 + i) % 5) % 5

theorem isRogersRamanujanE_def (i : ℕ) {n : ℕ} (p : n.Partition) :
    IsRogersRamanujanE i p ↔
      ∀ a ∈ p.parts, a % 5 = (2 + i) % 5 ∨ a % 5 = (5 - (2 + i) % 5) % 5 := Iff.rfl

/-- Decidability of `IsRogersRamanujanE`. -/
instance instDecidablePredIsRogersRamanujanE (i n : ℕ) :
    DecidablePred (IsRogersRamanujanE i (n := n)) := fun _ ↦ by
  unfold IsRogersRamanujanE; infer_instance

/-- The finite set $\mathcal{E}_i(n)$ of partitions of `n` into parts congruent to
$\pm(2 + i) \pmod 5$. -/
noncomputable def rogersRamanujanE (i n : ℕ) : Finset n.Partition :=
  Finset.univ.filter (IsRogersRamanujanE i)

theorem rogersRamanujanE_def (i n : ℕ) :
    rogersRamanujanE i n = Finset.univ.filter (IsRogersRamanujanE i) := by rfl

@[simp, grind =]
theorem mem_rogersRamanujanE {i n : ℕ} {p : n.Partition} :
    p ∈ rogersRamanujanE i n ↔ IsRogersRamanujanE i p := by simp [rogersRamanujanE]

@[simp, grind =]
theorem isRogersRamanujanE_one_iff {n : ℕ} {p : n.Partition} :
    IsRogersRamanujanE 1 p ↔ ∀ a ∈ p.parts, a % 5 = 3 ∨ a % 5 = 2 := Iff.rfl

@[simp, grind =]
theorem isRogersRamanujanE_two_iff {n : ℕ} {p : n.Partition} :
    IsRogersRamanujanE 2 p ↔ ∀ a ∈ p.parts, a % 5 = 4 ∨ a % 5 = 1 := Iff.rfl

/-! ### Neighborly partitions and distinct congruence partitions -/

/-- A partition `p` of `n` is `i`-neighborly if in its decreasingly sorted list of parts `l`,
every entry has another entry at a distinct index within distance `1`, every part appears at most
twice, and every part is at least `3 - i`. -/
@[expose]
def IsNeighborly (i : ℕ) {n : ℕ} (p : n.Partition) : Prop :=
  let l := p.parts.sort (· ≥ ·)
  (∀ j : Fin l.length, ∃ k : Fin l.length, k ≠ j ∧ Int.natAbs ((l[k] : ℤ) - l[j]) ≤ 1) ∧
    (∀ a, p.parts.count a ≤ 2) ∧ (∀ a ∈ p.parts, 3 - i ≤ a)

theorem isNeighborly_def (i : ℕ) {n : ℕ} (p : n.Partition) :
    IsNeighborly i p ↔
      (let l := p.parts.sort (· ≥ ·)
      (∀ j : Fin l.length, ∃ k : Fin l.length, k ≠ j ∧ Int.natAbs ((l[k] : ℤ) - l[j]) ≤ 1) ∧
        (∀ a, p.parts.count a ≤ 2) ∧ (∀ a ∈ p.parts, 3 - i ≤ a)) := Iff.rfl

private lemma two_le_count_iff_exists_ne_getElem :
    ∀ (l : List ℕ) (j : Fin l.length),
      2 ≤ l.count l[j] ↔ ∃ k : Fin l.length, k ≠ j ∧ l[k] = l[j]
  | [], j => Fin.elim0 j
  | x :: xs, j => by
    refine Fin.cases ?_ (fun j' ↦ ?_) j
    · simp only [Fin.getElem_fin, Fin.val_zero, List.getElem_cons_zero, List.count_cons_self]
      refine ⟨fun h ↦ ?_, fun ⟨k, hk0, hkx⟩ ↦ ?_⟩
      · have hpos : 0 < xs.count x := by omega
        obtain ⟨k, hk, hkx⟩ := List.getElem_of_mem (List.count_pos_iff.mp hpos)
        exact ⟨⟨k + 1, Nat.add_lt_add_right hk 1⟩, Fin.succ_ne_zero ⟨k, hk⟩, hkx⟩
      · obtain ⟨k', rfl⟩ := Fin.eq_succ_of_ne_zero hk0
        have hpos : 0 < xs.count x := List.count_pos_iff.mpr (hkx ▸ List.getElem_mem k'.isLt)
        omega
    · simp only [Fin.getElem_fin, Fin.val_succ, List.getElem_cons_succ]
      by_cases hxj : xs[j'.1] = x
      · refine ⟨fun _ ↦ ⟨0, (Fin.succ_ne_zero j').symm, hxj.symm⟩, fun _ ↦ ?_⟩
        have hpos : 0 < xs.count x := List.count_pos_iff.mpr (hxj ▸ List.getElem_mem j'.isLt)
        rw [hxj, List.count_cons_self]; omega
      · rw [List.count_cons_of_ne (Ne.symm hxj)]
        have ih := two_le_count_iff_exists_ne_getElem xs j'
        simp only [Fin.getElem_fin] at ih; rw [ih]
        refine ⟨fun ⟨k', hk', hkeq⟩ ↦ ⟨k'.succ, Fin.succ_inj.not.mpr hk', hkeq⟩, ?_⟩
        rintro ⟨k, hkj, hkeq⟩
        have hk0 : k ≠ 0 := by rintro rfl; exact hxj hkeq.symm
        obtain ⟨k', rfl⟩ := Fin.eq_succ_of_ne_zero hk0
        exact ⟨k', Fin.succ_inj.not.mp hkj, hkeq⟩

private lemma list_forall_fin_exists_ne_iff (l : List ℕ) :
    (∀ j : Fin l.length, ∃ k : Fin l.length, k ≠ j ∧ Int.natAbs ((l[k] : ℤ) - l[j]) ≤ 1) ↔
      ∀ a ∈ l, 2 ≤ l.count a ∨ ∃ b ∈ l, b ≠ a ∧ Int.natAbs ((b : ℤ) - a) ≤ 1 := by
  refine ⟨fun h a ha ↦ ?_, fun h j ↦ ?_⟩
  · obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem ha
    obtain ⟨k, hkj, hdist⟩ := h ⟨idx, hidx⟩
    by_cases hka : l[k] = l[idx]
    · exact .inl ((two_le_count_iff_exists_ne_getElem l ⟨idx, hidx⟩).mpr ⟨k, hkj, hka⟩)
    · exact .inr ⟨l[k], List.getElem_mem k.isLt, hka, hdist⟩
  · obtain hc | ⟨b, hb, hba, hdist⟩ := h l[j] (List.getElem_mem j.isLt)
    · obtain ⟨k, hkj, hka⟩ := (two_le_count_iff_exists_ne_getElem l j).mp hc
      exact ⟨k, hkj, by simp [hka]⟩
    · obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hb
      exact ⟨⟨idx, hidx⟩, fun heq ↦ hba (congrArg (fun t : Fin l.length ↦ l[t]) heq), hdist⟩

/-- Multiset characterization of neighborly partitions: every part has multiplicity at least `2`
or a distinct part within distance `1`, multiplicities are `≤ 2`, and parts are `≥ 3 - i`. -/
@[simp, grind =]
theorem isNeighborly_iff {i n : ℕ} {p : n.Partition} :
    IsNeighborly i p ↔
      (∀ a ∈ p.parts, 2 ≤ p.parts.count a ∨
          ∃ b ∈ p.parts, b ≠ a ∧ Int.natAbs ((b : ℤ) - a) ≤ 1) ∧
        (∀ a, p.parts.count a ≤ 2) ∧ (∀ a ∈ p.parts, 3 - i ≤ a) := by
  rw [IsNeighborly, list_forall_fin_exists_ne_iff]
  have hmem : ∀ x, x ∈ p.parts.sort (· ≥ ·) ↔ x ∈ p.parts := fun _ ↦ Multiset.mem_sort _
  have hcnt : ∀ x, (p.parts.sort (· ≥ ·)).count x = p.parts.count x := fun x ↦ by
    rw [← Multiset.coe_count, Multiset.sort_eq]
  simp only [hmem, hcnt]

/-- Decidability of `IsNeighborly`. -/
instance instDecidablePredIsNeighborly (i n : ℕ) :
    DecidablePred (IsNeighborly i (n := n)) := fun p ↦
  let _h1 : Decidable (∀ a ∈ p.parts, 2 ≤ p.parts.count a ∨
      ∃ b ∈ p.parts, b ≠ a ∧ Int.natAbs ((b : ℤ) - a) ≤ 1) :=
    @Multiset.decidableForallMultiset ℕ p.parts _ fun _ ↦
      @instDecidableOr _ _ _ (@Multiset.decidableExistsMultiset ℕ p.parts _ _)
  let _h2 : Decidable (∀ a ∈ p.parts, p.parts.count a ≤ 2) := Multiset.decidableForallMultiset
  let _h3 : Decidable (∀ a ∈ p.parts, 3 - i ≤ a) := Multiset.decidableForallMultiset
  decidable_of_iff
    ((∀ a ∈ p.parts, 2 ≤ p.parts.count a ∨
        ∃ b ∈ p.parts, b ≠ a ∧ Int.natAbs ((b : ℤ) - a) ≤ 1) ∧
      (∀ a ∈ p.parts, p.parts.count a ≤ 2) ∧ (∀ a ∈ p.parts, 3 - i ≤ a))
    (by
      rw [isNeighborly_iff]
      refine and_congr_right fun _ ↦ and_congr_left fun _ ↦ ⟨fun h a ↦ ?_, fun h a _ ↦ h a⟩
      by_cases ha : a ∈ p.parts
      · exact h a ha
      · simp [Multiset.count_eq_zero.mpr ha])

/-- The finite set $\mathcal{N}_i(n)$ of `i`-neighborly partitions of `n`. -/
noncomputable def neighborlyPartitions (i n : ℕ) : Finset n.Partition :=
  Finset.univ.filter (IsNeighborly i)

theorem neighborlyPartitions_def (i n : ℕ) :
    neighborlyPartitions i n = Finset.univ.filter (IsNeighborly i) := by rfl

@[simp, grind =]
theorem mem_neighborlyPartitions {i n : ℕ} {p : n.Partition} :
    p ∈ neighborlyPartitions i n ↔ IsNeighborly i p := by simp [neighborlyPartitions]

@[simp, grind =]
theorem neighborlyPartitions_zero (i : ℕ) :
    neighborlyPartitions i 0 = {default} := by ext p; simp [Subsingleton.elim p default]

/-- Predicate for $\mathcal{R}_i(n)$: partitions into distinct parts `≥ 3 - i` congruent to `0` or
`±i` modulo `5`. -/
@[expose]
def IsRogersRamanujanR (i : ℕ) {n : ℕ} (p : n.Partition) : Prop :=
  (∀ a ∈ p.parts, 3 - i ≤ a) ∧ p.parts.Nodup ∧
    (∀ a ∈ p.parts, a % 5 = 0 ∨ a % 5 = i % 5 ∨ a % 5 = (5 - i % 5) % 5)

theorem isRogersRamanujanR_def (i : ℕ) {n : ℕ} (p : n.Partition) :
    IsRogersRamanujanR i p ↔
      (∀ a ∈ p.parts, 3 - i ≤ a) ∧ p.parts.Nodup ∧
        (∀ a ∈ p.parts, a % 5 = 0 ∨ a % 5 = i % 5 ∨ a % 5 = (5 - i % 5) % 5) := Iff.rfl

/-- Decidability of `IsRogersRamanujanR`. -/
instance instDecidablePredIsRogersRamanujanR (i n : ℕ) :
    DecidablePred (IsRogersRamanujanR i (n := n)) := fun _ ↦ by
  unfold IsRogersRamanujanR; infer_instance

/-- The finite set $\mathcal{R}_i(n)$ of partitions of `n` into distinct parts `≥ 3 - i` congruent
to `0` or `±i` modulo `5`. -/
noncomputable def rogersRamanujanR (i n : ℕ) : Finset n.Partition :=
  Finset.univ.filter (IsRogersRamanujanR i)

theorem rogersRamanujanR_def (i n : ℕ) :
    rogersRamanujanR i n = Finset.univ.filter (IsRogersRamanujanR i) := by rfl

@[simp, grind =]
theorem mem_rogersRamanujanR {i n : ℕ} {p : n.Partition} :
    p ∈ rogersRamanujanR i n ↔ IsRogersRamanujanR i p := by simp [rogersRamanujanR]

@[simp, grind =]
theorem isRogersRamanujanR_one_iff {n : ℕ} {p : n.Partition} :
    IsRogersRamanujanR 1 p ↔
      (∀ a ∈ p.parts, 2 ≤ a) ∧ p.parts.Nodup ∧
        (∀ a ∈ p.parts, a % 5 = 0 ∨ a % 5 = 1 ∨ a % 5 = 4) := Iff.rfl

@[simp, grind =]
theorem isRogersRamanujanR_two_iff {n : ℕ} {p : n.Partition} :
    IsRogersRamanujanR 2 p ↔
      (∀ a ∈ p.parts, 1 ≤ a) ∧ p.parts.Nodup ∧
        (∀ a ∈ p.parts, a % 5 = 0 ∨ a % 5 = 2 ∨ a % 5 = 3) := Iff.rfl

@[simp, grind =]
theorem rogersRamanujanR_zero (i : ℕ) :
    rogersRamanujanR i 0 = {default} := by
  ext p; simp [IsRogersRamanujanR, Subsingleton.elim p default]

end Papers.arxiv_2201_02481

end
