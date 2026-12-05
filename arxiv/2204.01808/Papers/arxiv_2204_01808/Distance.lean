module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pengyu Liu and Jingzhou Na,
   "A Generalized Hamming Distance of Sequence Patterns", arXiv:2204.01808 (v1),
   https://arxiv.org/abs/2204.01808. Original paper copyright (c) 2022 Pengyu Liu and
   Jingzhou Na, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Perm
public import Mathlib.InformationTheory.Hamming
public import Papers.arxiv_2204_01808.Patterns

/-!
# Cross Sections, Generalized Hamming Distance, and Sequence Pattern Metric Spaces

Formalizes Section 3.1 and Section 3.2 of Pengyu Liu and Jingzhou Na, *"A Generalized Hamming
Distance of Sequence Patterns"*, `arXiv:2204.01808v1`.

## Main declarations

- `Papers.arxiv_2204_01808.CrossSection`, `Papers.arxiv_2204_01808.crossSection`,
  `Papers.arxiv_2204_01808.constCrossSectionCount`,
  `Papers.arxiv_2204_01808.seqTupleDist`,
  `Papers.arxiv_2204_01808.seqTupleDist_two_eq_hammingDist`:
  length-`k` level-`ℓ` cross sections of a `k`-tuple of sequences, constant cross-section count
  `s(Q)`, sequence-tuple Hamming distance `d(Q) = n - s(Q)`, permutation and diagonal relabeling
  invariances, and equivalence with Mathlib's `hammingDist` when `k = 2`.
- `Papers.arxiv_2204_01808.repTuples`, `Papers.arxiv_2204_01808.seqPatternTupleDist`,
  `Papers.arxiv_2204_01808.seqPatternTupleDist_toSeqPattern_eq_min_perm`,
  `Papers.arxiv_2204_01808.seqPatternTupleDist_toSeqPattern_eq_sub_max_constCrossSectionCount`:
  generalized Hamming distance for `k`-tuples of sequence patterns over representative tuples and
  over permutation tuples `Φ : Fin k → Equiv.Perm (Fin ℓ)`.
- `Papers.arxiv_2204_01808.exDiffSeq1`, `Papers.arxiv_2204_01808.exDiffSeq2`,
  `Papers.arxiv_2204_01808.exDiffSeq3`, `Papers.arxiv_2204_01808.exCrossTuple`,
  `Papers.arxiv_2204_01808.exPermTuple`,
  `Papers.arxiv_2204_01808.seqPatternTupleDist_exCrossTuple`:
  worked 3-sequence length-5 level-3 example verifying `s(Q) = 1`, `d(Q) = 4`,
  `s(Φ • Q) = 4`, `d(Φ • Q) = 1`, and `d(⟨Q⟩) = 1`.
- `Papers.arxiv_2204_01808.seqPatternDist`, `Papers.arxiv_2204_01808.seqPatternDist_eq_zero`,
  `Papers.arxiv_2204_01808.seqPatternDist_comm`,
  `Papers.arxiv_2204_01808.seqPatternDist_triangle`,
  `Papers.arxiv_2204_01808.seqPatternDist_toSeqPattern_eq_min_hammingDist`,
  `Papers.arxiv_2204_01808.instMetricSpaceSeqPattern`:
  pairwise generalized Hamming distance on `SeqPattern n ℓ` and its scoped `MetricSpace`
  instance.

## Source correspondence

Anchored to `main.tex` (`arXiv:2204.01808v1`):

- Section 3.1 (lines 198–268), , , ,
  , , :
  `Papers.arxiv_2204_01808.CrossSection`, `Papers.arxiv_2204_01808.crossSection`,
  `Papers.arxiv_2204_01808.constCrossSectionCount`,
  `Papers.arxiv_2204_01808.seqTupleDist`, `Papers.arxiv_2204_01808.seqTupleDist_eq_sub`,
  `Papers.arxiv_2204_01808.seqTupleDist_comp_perm`,
  `Papers.arxiv_2204_01808.seqTupleDist_two_eq_hammingDist`,
  `Papers.arxiv_2204_01808.seqPatternTupleDist`,
  `Papers.arxiv_2204_01808.seqPatternTupleDist_toSeqPattern_eq_min_perm`,
  `Papers.arxiv_2204_01808.seqPatternTupleDist_toSeqPattern_eq_sub_max_constCrossSectionCount`,
  `Papers.arxiv_2204_01808.exDiffSeq1`, `Papers.arxiv_2204_01808.exDiffSeq2`,
  `Papers.arxiv_2204_01808.exDiffSeq3`, `Papers.arxiv_2204_01808.exCrossTuple`,
  `Papers.arxiv_2204_01808.exPermTuple`,
  `Papers.arxiv_2204_01808.seqPatternTupleDist_exCrossTuple`.
- Section 3.2 (lines 272–292), :
  `Papers.arxiv_2204_01808.seqPatternDist`, `Papers.arxiv_2204_01808.seqPatternDist_self`,
  `Papers.arxiv_2204_01808.seqPatternDist_eq_zero`,
  `Papers.arxiv_2204_01808.seqPatternDist_comm`,
  `Papers.arxiv_2204_01808.seqPatternDist_triangle`,
  `Papers.arxiv_2204_01808.seqPatternDist_toSeqPattern_eq_min_hammingDist`,
  `Papers.arxiv_2204_01808.instMetricSpaceSeqPattern`,
  `Papers.arxiv_2204_01808.seqPattern_dist_eq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2204_01808

open scoped Finset Papers.arxiv_2204_01808

/-! ### Cross sections and sequence-tuple Hamming distance -/

/-- A length-`k` level-`ℓ` cross section, written horizontally as a function `Fin k → Fin ℓ`. -/
abbrev CrossSection (k ℓ : ℕ) : Type := Fin k → Fin ℓ

/-- The `i`-th cross section of a `k`-tuple of length-`n` level-`ℓ` sequences `Q`. -/
def crossSection {k n ℓ : ℕ} (Q : Fin k → Fin n → Fin ℓ) (i : Fin n) : CrossSection k ℓ :=
  fun j ↦ Q j i

/-- Unfolding characterization of `crossSection`. -/
theorem crossSection_def {k n ℓ : ℕ} (Q : Fin k → Fin n → Fin ℓ) (i : Fin n) :
    crossSection Q i = fun j ↦ Q j i :=
  rfl

/-- Coordinatewise evaluation of a cross section. -/
@[simp, grind =]
theorem crossSection_apply {k n ℓ : ℕ} (Q : Fin k → Fin n → Fin ℓ) (i : Fin n) (j : Fin k) :
    crossSection Q i j = Q j i :=
  rfl

/-- Cross sections under a `k`-tuple of symbol permutations `Φ • Q`. -/
@[simp, grind =]
theorem crossSection_smul {k n ℓ : ℕ} (Φ : Fin k → Equiv.Perm (Fin ℓ))
    (Q : Fin k → Fin n → Fin ℓ) (i : Fin n) :
    crossSection (Φ • Q) i = fun j ↦ Φ j (crossSection Q i j) :=
  rfl

/-- Cross sections under diagonal symbol relabeling `φ • Q`. -/
@[simp, grind =]
theorem crossSection_const_smul {k n ℓ : ℕ} (φ : Equiv.Perm (Fin ℓ))
    (Q : Fin k → Fin n → Fin ℓ) (i : Fin n) :
    crossSection (φ • Q) i = φ • crossSection Q i :=
  rfl

/-- Decidability of `IsConstSeq` on `Fin n → Fin ℓ`. -/
instance instDecidablePredIsConstSeq (n ℓ : ℕ) : DecidablePred (@IsConstSeq n ℓ) :=
  fun q ↦ decidable_of_iff (∀ i j : Fin n, q i = q j) (isConstSeq_iff q).symm

/-- The number `s(Q)` of constant cross sections in a `k`-tuple of length-`n` level-`ℓ`
sequences `Q`. -/
def constCrossSectionCount {k n ℓ : ℕ} (Q : Fin k → Fin n → Fin ℓ) : ℕ :=
  #{i : Fin n | IsConstSeq (crossSection Q i)}

/-- Unfolding characterization of `constCrossSectionCount`. -/
theorem constCrossSectionCount_def {k n ℓ : ℕ} (Q : Fin k → Fin n → Fin ℓ) :
    constCrossSectionCount Q = #{i : Fin n | IsConstSeq (crossSection Q i)} :=
  rfl

/-- The number of constant cross sections is at most the sequence length `n`. -/
theorem constCrossSectionCount_le {k n ℓ : ℕ} (Q : Fin k → Fin n → Fin ℓ) :
    constCrossSectionCount Q ≤ n :=
  (Finset.card_filter_le _ _).trans_eq (by simp)

/-- Reordering the `k` sequences in `Q` preserves the number of constant cross sections. -/
@[simp]
theorem constCrossSectionCount_comp_perm {k n ℓ : ℕ} (σ : Equiv.Perm (Fin k))
    (Q : Fin k → Fin n → Fin ℓ) :
    constCrossSectionCount (Q ∘ σ) = constCrossSectionCount Q := by
  rw [constCrossSectionCount_def, constCrossSectionCount_def]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, isConstSeq_iff,
    crossSection_apply, Function.comp_apply]
  exact ⟨fun h j₁ j₂ ↦ by simpa using h (σ⁻¹ j₁) (σ⁻¹ j₂), fun h j₁ j₂ ↦ h (σ j₁) (σ j₂)⟩

/-- Diagonal symbol relabeling preserves the number of constant cross sections. -/
@[simp]
theorem constCrossSectionCount_const_smul {k n ℓ : ℕ} (φ : Equiv.Perm (Fin ℓ))
    (Q : Fin k → Fin n → Fin ℓ) :
    constCrossSectionCount (fun j ↦ φ • Q j) = constCrossSectionCount Q := by
  rw [constCrossSectionCount_def, constCrossSectionCount_def]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact isConstSeq_smul φ (crossSection Q i)

/-- The generalized Hamming distance `d(Q)` of a `k`-tuple of length-`n` level-`ℓ` sequences `Q`,
defined as the number of non-constant cross sections of `Q`. -/
def seqTupleDist {k n ℓ : ℕ} (Q : Fin k → Fin n → Fin ℓ) : ℕ :=
  #{i : Fin n | ¬ IsConstSeq (crossSection Q i)}

/-- Unfolding characterization of `seqTupleDist`. -/
theorem seqTupleDist_def {k n ℓ : ℕ} (Q : Fin k → Fin n → Fin ℓ) :
    seqTupleDist Q = #{i : Fin n | ¬ IsConstSeq (crossSection Q i)} :=
  rfl

/-- The non-constant and constant cross-section counts sum to the sequence length `n`. -/
theorem seqTupleDist_add_constCrossSectionCount {k n ℓ : ℕ} (Q : Fin k → Fin n → Fin ℓ) :
    seqTupleDist Q + constCrossSectionCount Q = n := by
  rw [seqTupleDist_def, constCrossSectionCount_def, add_comm]
  exact (Finset.card_filter_add_card_filter_not
    (fun i : Fin n ↦ IsConstSeq (crossSection Q i))).trans (by simp)

/-- The sequence-tuple Hamming distance equals `n - s(Q)`. -/
theorem seqTupleDist_eq_sub {k n ℓ : ℕ} (Q : Fin k → Fin n → Fin ℓ) :
    seqTupleDist Q = n - constCrossSectionCount Q := by
  have h := seqTupleDist_add_constCrossSectionCount Q
  omega

/-- The distance of a `k`-tuple of length-`n` sequences is at most `n`. -/
theorem seqTupleDist_le {k n ℓ : ℕ} (Q : Fin k → Fin n → Fin ℓ) : seqTupleDist Q ≤ n := by
  rw [seqTupleDist_eq_sub]
  exact Nat.sub_le n _

/-- Reordering the `k` sequences in `Q` preserves `seqTupleDist Q`. -/
@[simp]
theorem seqTupleDist_comp_perm {k n ℓ : ℕ} (σ : Equiv.Perm (Fin k))
    (Q : Fin k → Fin n → Fin ℓ) :
    seqTupleDist (Q ∘ σ) = seqTupleDist Q := by
  rw [seqTupleDist_eq_sub, seqTupleDist_eq_sub, constCrossSectionCount_comp_perm]

/-- Diagonal symbol relabeling preserves `seqTupleDist Q`. -/
@[simp]
theorem seqTupleDist_const_smul {k n ℓ : ℕ} (φ : Equiv.Perm (Fin ℓ))
    (Q : Fin k → Fin n → Fin ℓ) :
    seqTupleDist (fun j ↦ φ • Q j) = seqTupleDist Q := by
  rw [seqTupleDist_eq_sub, seqTupleDist_eq_sub, constCrossSectionCount_const_smul]

/-- A `k`-tuple of sequences has distance `0` if and only if all sequences in the tuple are equal.
-/
theorem seqTupleDist_eq_zero_iff {k n ℓ : ℕ} (Q : Fin k → Fin n → Fin ℓ) :
    seqTupleDist Q = 0 ↔ ∀ j₁ j₂ : Fin k, Q j₁ = Q j₂ := by
  rw [seqTupleDist_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h j₁ j₂
    funext i
    have hi := h (Finset.mem_univ i)
    rw [not_not, isConstSeq_iff] at hi
    exact hi j₁ j₂
  · intro h i _
    rw [not_not, isConstSeq_iff]
    intro j₁ j₂
    exact congrFun (h j₁ j₂) i

/-- For a pair of sequences `![q, p]`, `seqTupleDist ![q, p]` coincides with Mathlib's
`hammingDist q p`. -/
@[simp]
theorem seqTupleDist_two_eq_hammingDist {n ℓ : ℕ} (q p : Fin n → Fin ℓ) :
    seqTupleDist ![q, p] = hammingDist q p := by
  rw [seqTupleDist_def, hammingDist]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, isConstSeq_iff, crossSection_apply]
  constructor
  · intro h hqp
    apply h
    intro j₁ j₂
    fin_cases j₁ <;> fin_cases j₂ <;> simp [hqp]
  · intro hqp h
    exact hqp (h 0 1)

/-! ### Generalized Hamming distance of sequence patterns -/

/-- The finset of all `k`-tuples of length-`n` level-`ℓ` sequences representing a `k`-tuple of
sequence patterns `T`. -/
def repTuples {k n ℓ : ℕ} (T : Fin k → SeqPattern n ℓ) : Finset (Fin k → Fin n → Fin ℓ) :=
  Finset.univ.filter fun Q ↦ ∀ j : Fin k, toSeqPattern (Q j) = T j

/-- Unfolding characterization of `repTuples`. -/
theorem repTuples_def {k n ℓ : ℕ} (T : Fin k → SeqPattern n ℓ) :
    repTuples T = Finset.univ.filter fun Q ↦ ∀ j : Fin k, toSeqPattern (Q j) = T j :=
  rfl

/-- Membership characterization for `repTuples`. -/
@[simp, grind =]
theorem mem_repTuples {k n ℓ : ℕ} (T : Fin k → SeqPattern n ℓ) (Q : Fin k → Fin n → Fin ℓ) :
    Q ∈ repTuples T ↔ ∀ j : Fin k, toSeqPattern (Q j) = T j := by
  simp [repTuples_def]

/-- Every `k`-tuple of sequence patterns has at least one representative sequence tuple. -/
theorem repTuples_nonempty {k n ℓ : ℕ} (T : Fin k → SeqPattern n ℓ) :
    (repTuples T).Nonempty := by
  have hrep : ∀ j : Fin k, ∃ q : Fin n → Fin ℓ, toSeqPattern q = T j :=
    fun j ↦ surjective_toSeqPattern n ℓ (T j)
  choose Q hQ using hrep
  exact ⟨Q, (mem_repTuples T Q).2 hQ⟩

/-- The generalized Hamming distance `d(T)` of a `k`-tuple of sequence patterns `T`, defined as
the minimum of `seqTupleDist Q` over all representative tuples `Q ∈ repTuples T`. -/
def seqPatternTupleDist {k n ℓ : ℕ} (T : Fin k → SeqPattern n ℓ) : ℕ :=
  ((repTuples T).image seqTupleDist).min' ((repTuples_nonempty T).image seqTupleDist)

/-- Unfolding characterization of `seqPatternTupleDist`. -/
theorem seqPatternTupleDist_def {k n ℓ : ℕ} (T : Fin k → SeqPattern n ℓ) :
    seqPatternTupleDist T =
      ((repTuples T).image seqTupleDist).min' ((repTuples_nonempty T).image seqTupleDist) :=
  rfl

/-- Any representative tuple `Q` of `T` bounds `seqPatternTupleDist T` from above by
`seqTupleDist Q`. -/
theorem seqPatternTupleDist_le_of_eq {k n ℓ : ℕ} {T : Fin k → SeqPattern n ℓ}
    {Q : Fin k → Fin n → Fin ℓ} (hQ : ∀ j : Fin k, toSeqPattern (Q j) = T j) :
    seqPatternTupleDist T ≤ seqTupleDist Q :=
  Finset.min'_le _ _ (Finset.mem_image_of_mem seqTupleDist ((mem_repTuples T Q).2 hQ))

/-- For any sequence tuple `Q`, the distance of the generated pattern tuple is at most
`seqTupleDist Q`. -/
theorem seqPatternTupleDist_toSeqPattern_le {k n ℓ : ℕ} (Q : Fin k → Fin n → Fin ℓ) :
    seqPatternTupleDist (fun j ↦ toSeqPattern (Q j)) ≤ seqTupleDist Q :=
  seqPatternTupleDist_le_of_eq fun _ ↦ rfl

/-- For any permutation tuple `Φ`, `seqPatternTupleDist (fun j ↦ toSeqPattern (Q j))` is at most
`seqTupleDist (Φ • Q)`. -/
theorem seqPatternTupleDist_le_seqTupleDist_smul {k n ℓ : ℕ} (Φ : Fin k → Equiv.Perm (Fin ℓ))
    (Q : Fin k → Fin n → Fin ℓ) :
    seqPatternTupleDist (fun j ↦ toSeqPattern (Q j)) ≤ seqTupleDist (Φ • Q) := by
  refine seqPatternTupleDist_le_of_eq fun j ↦ ?_
  rw [Pi.smul_apply', toSeqPattern_smul]

/-- There exists a representative tuple `Q` of `T` realizing
`seqTupleDist Q = seqPatternTupleDist T`. -/
theorem exists_seqTuple_eq_seqPatternTupleDist {k n ℓ : ℕ} (T : Fin k → SeqPattern n ℓ) :
    ∃ Q : Fin k → Fin n → Fin ℓ,
      (∀ j : Fin k, toSeqPattern (Q j) = T j) ∧ seqTupleDist Q = seqPatternTupleDist T := by
  obtain ⟨Q, hQ_mem, hQ_eq⟩ := Finset.mem_image.1
    (Finset.min'_mem ((repTuples T).image seqTupleDist) ((repTuples_nonempty T).image seqTupleDist))
  exact ⟨Q, (mem_repTuples T Q).1 hQ_mem, hQ_eq.trans (seqPatternTupleDist_def T).symm⟩

/-- The generalized Hamming distance of a `k`-tuple of length-`n` sequence patterns is at most `n`.
-/
theorem seqPatternTupleDist_le {k n ℓ : ℕ} (T : Fin k → SeqPattern n ℓ) :
    seqPatternTupleDist T ≤ n := by
  obtain ⟨Q, -, hQ⟩ := exists_seqTuple_eq_seqPatternTupleDist T
  exact hQ ▸ seqTupleDist_le Q

/-- Reordering the `k` patterns in `T` preserves `seqPatternTupleDist T`. -/
@[simp]
theorem seqPatternTupleDist_comp_perm {k n ℓ : ℕ} (σ : Equiv.Perm (Fin k))
    (T : Fin k → SeqPattern n ℓ) :
    seqPatternTupleDist (T ∘ σ) = seqPatternTupleDist T := by
  apply le_antisymm
  · obtain ⟨Q, hQ, hQd⟩ := exists_seqTuple_eq_seqPatternTupleDist T
    calc
      seqPatternTupleDist (T ∘ σ) ≤ seqTupleDist (Q ∘ σ) :=
        seqPatternTupleDist_le_of_eq fun j ↦ hQ (σ j)
      _ = seqPatternTupleDist T := (seqTupleDist_comp_perm σ Q).trans hQd
  · obtain ⟨Q, hQ, hQd⟩ := exists_seqTuple_eq_seqPatternTupleDist (T ∘ σ)
    calc
      seqPatternTupleDist T ≤ seqTupleDist (Q ∘ ⇑σ⁻¹) :=
        seqPatternTupleDist_le_of_eq fun j ↦ by simpa using hQ (σ⁻¹ j)
      _ = seqPatternTupleDist (T ∘ σ) := (seqTupleDist_comp_perm σ⁻¹ Q).trans hQd

/-- A `k`-tuple of sequence patterns has distance `0` if and only if all patterns in the tuple are
equal. -/
theorem seqPatternTupleDist_eq_zero_iff {k n ℓ : ℕ} (T : Fin k → SeqPattern n ℓ) :
    seqPatternTupleDist T = 0 ↔ ∀ j₁ j₂ : Fin k, T j₁ = T j₂ := by
  constructor
  · intro h j₁ j₂
    obtain ⟨Q, hQ, hQd⟩ := exists_seqTuple_eq_seqPatternTupleDist T
    have hzero : seqTupleDist Q = 0 := hQd.trans h
    have hq : Q j₁ = Q j₂ := (seqTupleDist_eq_zero_iff Q).1 hzero j₁ j₂
    rw [← hQ j₁, ← hQ j₂, hq]
  · intro h
    obtain ⟨Q, hQ, _⟩ := exists_seqTuple_eq_seqPatternTupleDist T
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have hzero : seqTupleDist Q = 0 := (seqTupleDist_eq_zero_iff Q).2 fun j₁ ↦ Fin.elim0 j₁
      exact Nat.eq_zero_of_le_zero ((seqPatternTupleDist_le_of_eq hQ).trans_eq hzero)
    · let q₀ := Q ⟨0, hk⟩
      have hQconst : ∀ j : Fin k, toSeqPattern q₀ = T j :=
        fun j ↦ (hQ ⟨0, hk⟩).trans (h ⟨0, hk⟩ j)
      have hle : seqPatternTupleDist T ≤ seqTupleDist (fun _ ↦ q₀) :=
        seqPatternTupleDist_le_of_eq hQconst
      have hzero : seqTupleDist (fun _ : Fin k ↦ q₀) = 0 :=
        (seqTupleDist_eq_zero_iff (fun _ ↦ q₀)).2 fun _ _ ↦ rfl
      exact Nat.eq_zero_of_le_zero (hle.trans_eq hzero)

/-- Permutation-tuple formula `\eqref{diffq}` for `seqPatternTupleDist`: the distance of a pattern
tuple generated by `Q` equals the minimum of `seqTupleDist (Φ • Q)` over all
`Φ : Fin k → Equiv.Perm (Fin ℓ)`. -/
theorem seqPatternTupleDist_toSeqPattern_eq_min_perm {k n ℓ : ℕ} (Q : Fin k → Fin n → Fin ℓ) :
    seqPatternTupleDist (fun j ↦ toSeqPattern (Q j)) =
      (Finset.univ.image fun Φ : Fin k → Equiv.Perm (Fin ℓ) ↦ seqTupleDist (Φ • Q)).min'
        (Finset.Nonempty.image Finset.univ_nonempty _) := by
  let S := Finset.univ.image fun Φ : Fin k → Equiv.Perm (Fin ℓ) ↦ seqTupleDist (Φ • Q)
  have hS : S.Nonempty := Finset.Nonempty.image Finset.univ_nonempty _
  apply le_antisymm
  · obtain ⟨Φ, -, hΦ⟩ := Finset.mem_image.1 (Finset.min'_mem S hS)
    exact hΦ ▸ seqPatternTupleDist_le_seqTupleDist_smul Φ Q
  · obtain ⟨P, hP, hPd⟩ := exists_seqTuple_eq_seqPatternTupleDist (fun j ↦ toSeqPattern (Q j))
    have hex : ∀ j : Fin k, ∃ φ : Equiv.Perm (Fin ℓ), φ • Q j = P j :=
      fun j ↦ toSeqPattern_eq_iff.1 (hP j).symm
    choose Φ hΦ using hex
    have hΦQ : Φ • Q = P := funext hΦ
    rw [← hPd, ← hΦQ]
    exact Finset.min'_le S _ (Finset.mem_image_of_mem _ (Finset.mem_univ Φ))

/-- There exists a permutation tuple `Φ` realizing `seqTupleDist (Φ • Q)` equal to
`seqPatternTupleDist (fun j ↦ toSeqPattern (Q j))`. -/
theorem exists_permTuple_smul_eq {k n ℓ : ℕ} (Q : Fin k → Fin n → Fin ℓ) :
    ∃ Φ : Fin k → Equiv.Perm (Fin ℓ),
      seqTupleDist (Φ • Q) = seqPatternTupleDist (fun j ↦ toSeqPattern (Q j)) := by
  rw [seqPatternTupleDist_toSeqPattern_eq_min_perm]
  let S := Finset.univ.image fun Φ : Fin k → Equiv.Perm (Fin ℓ) ↦ seqTupleDist (Φ • Q)
  have hS : S.Nonempty := Finset.Nonempty.image Finset.univ_nonempty _
  obtain ⟨Φ, -, hΦ⟩ := Finset.mem_image.1 (Finset.min'_mem S hS)
  exact ⟨Φ, hΦ⟩

/-- Constant-cross-section formula `\eqref{diffx}` for `seqPatternTupleDist`: the distance of a
pattern tuple generated by `Q` equals `n` minus the maximum of `constCrossSectionCount (Φ • Q)`
over all `Φ : Fin k → Equiv.Perm (Fin ℓ)`. -/
theorem seqPatternTupleDist_toSeqPattern_eq_sub_max_constCrossSectionCount {k n ℓ : ℕ}
    (Q : Fin k → Fin n → Fin ℓ) :
    seqPatternTupleDist (fun j ↦ toSeqPattern (Q j)) =
      n - (Finset.univ.image fun Φ : Fin k → Equiv.Perm (Fin ℓ) ↦
          constCrossSectionCount (Φ • Q)).max'
        (Finset.Nonempty.image Finset.univ_nonempty _) := by
  let Smax := Finset.univ.image fun Φ : Fin k → Equiv.Perm (Fin ℓ) ↦
    constCrossSectionCount (Φ • Q)
  have hSmax : Smax.Nonempty := Finset.Nonempty.image Finset.univ_nonempty _
  obtain ⟨Φmax, -, hΦmax⟩ := Finset.mem_image.1 (Finset.max'_mem Smax hSmax)
  obtain ⟨Φmin, hΦmin⟩ := exists_permTuple_smul_eq Q
  have hle_max : constCrossSectionCount (Φmin • Q) ≤ Smax.max' hSmax :=
    Finset.le_max' Smax _ (Finset.mem_image_of_mem _ (Finset.mem_univ Φmin))
  have hle_min : seqPatternTupleDist (fun j ↦ toSeqPattern (Q j)) ≤ seqTupleDist (Φmax • Q) :=
    seqPatternTupleDist_le_seqTupleDist_smul Φmax Q
  rw [← hΦmin, seqTupleDist_eq_sub]
  have hsub1 : n - Smax.max' hSmax ≤ n - constCrossSectionCount (Φmin • Q) :=
    Nat.sub_le_sub_left hle_max n
  have hsub2 : n - constCrossSectionCount (Φmin • Q) ≤ n - Smax.max' hSmax := by
    rw [← seqTupleDist_eq_sub, hΦmin]
    calc
      seqPatternTupleDist (fun j ↦ toSeqPattern (Q j)) ≤ seqTupleDist (Φmax • Q) := hle_min
      _ = n - constCrossSectionCount (Φmax • Q) := seqTupleDist_eq_sub _
      _ = n - Smax.max' hSmax := by rw [hΦmax]
  exact le_antisymm hsub2 hsub1

/-- There exists a permutation tuple `Φ` maximizing `constCrossSectionCount (Φ • Q)` such that
`seqPatternTupleDist (fun j ↦ toSeqPattern (Q j)) = n - constCrossSectionCount (Φ • Q)`. -/
theorem exists_permTuple_smul_eq_max_constCrossSectionCount {k n ℓ : ℕ}
    (Q : Fin k → Fin n → Fin ℓ) :
    ∃ Φ : Fin k → Equiv.Perm (Fin ℓ),
      constCrossSectionCount (Φ • Q) =
        (Finset.univ.image fun Ψ : Fin k → Equiv.Perm (Fin ℓ) ↦
          constCrossSectionCount (Ψ • Q)).max'
          (Finset.Nonempty.image Finset.univ_nonempty _) ∧
      seqPatternTupleDist (fun j ↦ toSeqPattern (Q j)) =
        n - constCrossSectionCount (Φ • Q) := by
  let Smax := Finset.univ.image fun Ψ : Fin k → Equiv.Perm (Fin ℓ) ↦
    constCrossSectionCount (Ψ • Q)
  have hSmax : Smax.Nonempty := Finset.Nonempty.image Finset.univ_nonempty _
  obtain ⟨Φ, -, hΦ⟩ := Finset.mem_image.1 (Finset.max'_mem Smax hSmax)
  refine ⟨Φ, hΦ, ?_⟩
  rw [seqPatternTupleDist_toSeqPattern_eq_sub_max_constCrossSectionCount, hΦ]

/-! ### Worked 3-sequence distance example -/

/-- First sequence `[1;1;3;2;1]` (0-indexed) in the cross-section distance example on
`Fin 5 → Fin 3`. -/
def exDiffSeq1 : Fin 5 → Fin 3 := ![0, 0, 2, 1, 0]

/-- Second sequence `[3;3;1;2;3]` (0-indexed) in the cross-section distance example on
`Fin 5 → Fin 3`. -/
def exDiffSeq2 : Fin 5 → Fin 3 := ![2, 2, 0, 1, 2]

/-- Third sequence `[1;1;2;2;1]` (0-indexed) in the cross-section distance example on
`Fin 5 → Fin 3`. -/
def exDiffSeq3 : Fin 5 → Fin 3 := ![0, 0, 1, 1, 0]

/-- Sequence tuple `Q = [q₁, q₂, q₃]` in the cross-section distance example. -/
def exCrossTuple : Fin 3 → Fin 5 → Fin 3 := ![exDiffSeq1, exDiffSeq2, exDiffSeq3]

/-- Permutation tuple `Φ = [(1), (1 3), (1)]` (0-indexed as `![1, Equiv.swap 0 2, 1]`) mapping
`exCrossTuple` to a tuple with `4` constant cross sections. -/
def exPermTuple : Fin 3 → Equiv.Perm (Fin 3) := ![1, Equiv.swap 0 2, 1]

/-- The original tuple `exCrossTuple` has `1` constant cross section (at index `3`). -/
theorem constCrossSectionCount_exCrossTuple : constCrossSectionCount exCrossTuple = 1 := by
  decide

/-- The original tuple `exCrossTuple` has sequence-tuple distance `4`. -/
theorem seqTupleDist_exCrossTuple : seqTupleDist exCrossTuple = 4 := by
  decide

/-- After applying `exPermTuple`, `exPermTuple • exCrossTuple` has `4` constant cross sections. -/
theorem constCrossSectionCount_exPermTuple_smul :
    constCrossSectionCount (exPermTuple • exCrossTuple) = 4 := by
  decide

/-- After applying `exPermTuple`, `exPermTuple • exCrossTuple` has sequence-tuple distance `1`. -/
theorem seqTupleDist_exPermTuple_smul : seqTupleDist (exPermTuple • exCrossTuple) = 1 := by
  decide

/-- The sequence patterns generated by `exCrossTuple` have generalized Hamming distance `1`. -/
theorem seqPatternTupleDist_exCrossTuple :
    seqPatternTupleDist (fun j ↦ toSeqPattern (exCrossTuple j)) = 1 := by
  apply le_antisymm
  · calc
      seqPatternTupleDist (fun j ↦ toSeqPattern (exCrossTuple j)) ≤
          seqTupleDist (exPermTuple • exCrossTuple) :=
        seqPatternTupleDist_le_seqTupleDist_smul exPermTuple exCrossTuple
      _ = 1 := seqTupleDist_exPermTuple_smul
  · by_contra hlt
    have hzero : seqPatternTupleDist (fun j ↦ toSeqPattern (exCrossTuple j)) = 0 := by omega
    have heq := (seqPatternTupleDist_eq_zero_iff _).1 hzero 0 2
    have hker := (toSeqPattern_eq_iff_forall_eq_iff.1 heq) 2 3
    have h2 : exCrossTuple 2 2 = exCrossTuple 2 3 := by decide
    have h0 : exCrossTuple 0 2 = exCrossTuple 0 3 := hker.2 h2
    exact absurd h0 (by decide)

/-! ### Pairwise pattern distance and metric space structure -/

/-- Pairwise generalized Hamming distance between two length-`n` level-`ℓ` sequence patterns
`t₁` and `t₂`, defined as `seqPatternTupleDist ![t₁, t₂]`. -/
def seqPatternDist {n ℓ : ℕ} (t₁ t₂ : SeqPattern n ℓ) : ℕ :=
  seqPatternTupleDist ![t₁, t₂]

/-- Unfolding characterization of `seqPatternDist`. -/
theorem seqPatternDist_def {n ℓ : ℕ} (t₁ t₂ : SeqPattern n ℓ) :
    seqPatternDist t₁ t₂ = seqPatternTupleDist ![t₁, t₂] :=
  rfl

/-- The pairwise pattern distance from a pattern to itself is `0`. -/
@[simp]
theorem seqPatternDist_self {n ℓ : ℕ} (t : SeqPattern n ℓ) : seqPatternDist t t = 0 := by
  rw [seqPatternDist_def, seqPatternTupleDist_eq_zero_iff]
  intro j₁ j₂
  fin_cases j₁ <;> fin_cases j₂ <;> rfl

/-- Two sequence patterns have distance `0` if and only if they are equal. -/
@[simp]
theorem seqPatternDist_eq_zero {n ℓ : ℕ} {t₁ t₂ : SeqPattern n ℓ} :
    seqPatternDist t₁ t₂ = 0 ↔ t₁ = t₂ := by
  rw [seqPatternDist_def, seqPatternTupleDist_eq_zero_iff]
  constructor
  · intro h
    exact h 0 1
  · rintro rfl j₁ j₂
    fin_cases j₁ <;> fin_cases j₂ <;> rfl

/-- Symmetry of the pairwise generalized Hamming distance on sequence patterns. -/
theorem seqPatternDist_comm {n ℓ : ℕ} (t₁ t₂ : SeqPattern n ℓ) :
    seqPatternDist t₁ t₂ = seqPatternDist t₂ t₁ := by
  rw [seqPatternDist_def, seqPatternDist_def]
  have hcomp : ![t₂, t₁] = ![t₁, t₂] ∘ Equiv.swap (0 : Fin 2) 1 := by
    ext j
    fin_cases j <;> rfl
  rw [hcomp, seqPatternTupleDist_comp_perm]

/-- Pairwise generalized Hamming distance is at most the sequence length `n`. -/
theorem seqPatternDist_le {n ℓ : ℕ} (t₁ t₂ : SeqPattern n ℓ) : seqPatternDist t₁ t₂ ≤ n :=
  seqPatternTupleDist_le ![t₁, t₂]

/-- Helper rewriting `Φ • ![q₁, q₂]` into `![Φ 0 • q₁, Φ 1 • q₂]`. -/
private lemma smul_vec2 {n ℓ : ℕ} (Φ : Fin 2 → Equiv.Perm (Fin ℓ)) (q₁ q₂ : Fin n → Fin ℓ) :
    Φ • ![q₁, q₂] = ![Φ 0 • q₁, Φ 1 • q₂] := by
  ext j i
  fin_cases j <;> rfl

/-- Helper rewriting `seqPatternTupleDist (fun j ↦ toSeqPattern (![q₁, q₂] j))` as
`seqPatternDist (toSeqPattern q₁) (toSeqPattern q₂)`. -/
private lemma seqPatternTupleDist_toSeqPattern_vec2 {n ℓ : ℕ} (q₁ q₂ : Fin n → Fin ℓ) :
    seqPatternTupleDist (fun j ↦ toSeqPattern (![q₁, q₂] j)) =
      seqPatternDist (toSeqPattern q₁) (toSeqPattern q₂) := by
  rw [seqPatternDist_def]
  congr 1
  ext j
  fin_cases j <;> rfl

/-- Upper bound on `seqPatternDist` from `hammingDist` on representatives. -/
theorem seqPatternDist_toSeqPattern_le_hammingDist {n ℓ : ℕ} (q₁ q₂ : Fin n → Fin ℓ) :
    seqPatternDist (toSeqPattern q₁) (toSeqPattern q₂) ≤ hammingDist q₁ q₂ := by
  rw [seqPatternDist_def, ← seqTupleDist_two_eq_hammingDist q₁ q₂]
  refine seqPatternTupleDist_le_of_eq fun j ↦ ?_
  fin_cases j <;> rfl

/-- Upper bound on `seqPatternDist` from `hammingDist` after relabeling one representative. -/
theorem seqPatternDist_toSeqPattern_le_hammingDist_smul {n ℓ : ℕ} (φ : Equiv.Perm (Fin ℓ))
    (q₁ q₂ : Fin n → Fin ℓ) :
    seqPatternDist (toSeqPattern q₁) (toSeqPattern q₂) ≤ hammingDist (φ • q₁) q₂ := by
  simpa [toSeqPattern_smul] using seqPatternDist_toSeqPattern_le_hammingDist (φ • q₁) q₂

/-- There exists a permutation `φ` realizing `seqPatternDist (toSeqPattern q₁) (toSeqPattern q₂) =
hammingDist (φ • q₁) q₂`. -/
theorem exists_perm_smul_hammingDist_eq_seqPatternDist {n ℓ : ℕ} (q₁ q₂ : Fin n → Fin ℓ) :
    ∃ φ : Equiv.Perm (Fin ℓ),
      hammingDist (φ • q₁) q₂ = seqPatternDist (toSeqPattern q₁) (toSeqPattern q₂) := by
  obtain ⟨Φ, hΦ⟩ := exists_permTuple_smul_eq ![q₁, q₂]
  rw [smul_vec2, seqTupleDist_two_eq_hammingDist, seqPatternTupleDist_toSeqPattern_vec2] at hΦ
  refine ⟨(Φ 1)⁻¹ * Φ 0, ?_⟩
  have hmul : Φ 1 • ((Φ 1)⁻¹ * Φ 0) • q₁ = Φ 0 • q₁ := by
    rw [← mul_smul, ← mul_assoc, mul_inv_cancel, one_mul]
  have hreg : ∀ _ : Fin n, IsSMulRegular (Fin ℓ) (Φ 1) :=
    fun _ _ _ hab ↦ (Φ 1).injective hab
  have hsmul : hammingDist (Φ 1 • ((Φ 1)⁻¹ * Φ 0) • q₁) (Φ 1 • q₂) =
      hammingDist (((Φ 1)⁻¹ * Φ 0) • q₁) q₂ :=
    hammingDist_smul (k := Φ 1) (x := ((Φ 1)⁻¹ * Φ 0) • q₁) (y := q₂) hreg
  rw [← hΦ, ← hsmul, hmul]

/-- Pairwise sequence pattern distance equals the minimum Hamming distance between `φ • q₁` and
`q₂` over all permutations `φ : Equiv.Perm (Fin ℓ)`. -/
theorem seqPatternDist_toSeqPattern_eq_min_hammingDist {n ℓ : ℕ} (q₁ q₂ : Fin n → Fin ℓ) :
    seqPatternDist (toSeqPattern q₁) (toSeqPattern q₂) =
      (Finset.univ.image fun φ : Equiv.Perm (Fin ℓ) ↦ hammingDist (φ • q₁) q₂).min'
        (Finset.Nonempty.image Finset.univ_nonempty _) := by
  let S := Finset.univ.image fun φ : Equiv.Perm (Fin ℓ) ↦ hammingDist (φ • q₁) q₂
  have hS : S.Nonempty := Finset.Nonempty.image Finset.univ_nonempty _
  apply le_antisymm
  · obtain ⟨φ, -, hφ⟩ := Finset.mem_image.1 (Finset.min'_mem S hS)
    exact hφ ▸ seqPatternDist_toSeqPattern_le_hammingDist_smul φ q₁ q₂
  · obtain ⟨φ, hφ⟩ := exists_perm_smul_hammingDist_eq_seqPatternDist q₁ q₂
    rw [← hφ]
    exact Finset.min'_le S _ (Finset.mem_image_of_mem _ (Finset.mem_univ φ))

/-- Triangle inequality for the pairwise generalized Hamming distance on sequence patterns. -/
theorem seqPatternDist_triangle {n ℓ : ℕ} (t₁ t₂ t₃ : SeqPattern n ℓ) :
    seqPatternDist t₁ t₂ ≤ seqPatternDist t₁ t₃ + seqPatternDist t₃ t₂ := by
  obtain ⟨q₁, rfl⟩ := surjective_toSeqPattern n ℓ t₁
  obtain ⟨q₂, rfl⟩ := surjective_toSeqPattern n ℓ t₂
  obtain ⟨q₃, rfl⟩ := surjective_toSeqPattern n ℓ t₃
  obtain ⟨φ₁, hφ₁⟩ := exists_perm_smul_hammingDist_eq_seqPatternDist q₁ q₃
  obtain ⟨φ₂, hφ₂⟩ := exists_perm_smul_hammingDist_eq_seqPatternDist q₂ q₃
  rw [← hφ₁, seqPatternDist_comm (toSeqPattern q₃) (toSeqPattern q₂), ← hφ₂,
    hammingDist_comm (φ₂ • q₂) q₃]
  calc
    seqPatternDist (toSeqPattern q₁) (toSeqPattern q₂) ≤ hammingDist (φ₁ • q₁) (φ₂ • q₂) := by
      simpa [toSeqPattern_smul] using
        seqPatternDist_toSeqPattern_le_hammingDist (φ₁ • q₁) (φ₂ • q₂)
    _ ≤ hammingDist (φ₁ • q₁) q₃ + hammingDist q₃ (φ₂ • q₂) :=
      hammingDist_triangle (φ₁ • q₁) q₃ (φ₂ • q₂)

/-- The metric space structure on `SeqPattern n ℓ` induced by the pairwise generalized Hamming
distance `seqPatternDist`, compatible with the pre-existing discrete quotient topology. -/
noncomputable scoped instance instMetricSpaceSeqPattern (n ℓ : ℕ) :
    MetricSpace (SeqPattern n ℓ) :=
  MetricSpace.ofDistTopology
    (fun t₁ t₂ ↦ (seqPatternDist t₁ t₂ : ℝ))
    (fun t ↦ by simp)
    (fun t₁ t₂ ↦ by rw [seqPatternDist_comm])
    (fun t₁ t₂ t₃ ↦ by exact_mod_cast seqPatternDist_triangle t₁ t₃ t₂)
    (fun s ↦ by
      refine ⟨fun _ x hx ↦ ⟨1 / 2, by norm_num, fun y hy ↦ ?_⟩, fun _ ↦ ?_⟩
      · have hy0 : seqPatternDist x y = 0 := by
          by_contra hne
          have h1 : (1 : ℝ) ≤ (seqPatternDist x y : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hne
          linarith
        rwa [← seqPatternDist_eq_zero.1 hy0]
      · rw [isOpen_coinduced]
        exact isOpen_discrete _)
    (fun t₁ t₂ h ↦ seqPatternDist_eq_zero.1 (Nat.cast_eq_zero.1 h))

/-- The metric-space distance on `SeqPattern n ℓ` equals `(seqPatternDist t₁ t₂ : ℝ)`. -/
@[scoped simp]
theorem seqPattern_dist_eq {n ℓ : ℕ} (t₁ t₂ : SeqPattern n ℓ) :
    dist t₁ t₂ = (seqPatternDist t₁ t₂ : ℝ) :=
  rfl

end Papers.arxiv_2204_01808
