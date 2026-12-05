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

public import Mathlib.Algebra.Group.Action.End
public import Mathlib.Combinatorics.Enumerative.Bell
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.Order.Partition.Finpartition

import PaperLib.Combinatorics.Enumerative.Twelvefold

/-!
# Sequence Patterns, Standard Representatives, and Set Partitions

Formalizes Section 1 and Sections 2.1–2.2 (up to standard sequences, canonical representatives,
and Bell/bounded-block enumeration) of Pengyu Liu and Jingzhou Na, *"A Generalized Hamming Distance
of Sequence Patterns"*, `arXiv:2204.01808v1`.

## Main declarations

- `Papers.arxiv_2204_01808.LevelSeq`, `Papers.arxiv_2204_01808.SeqRelabelEquiv`,
  `Papers.arxiv_2204_01808.SeqPattern`, `Papers.arxiv_2204_01808.toSeqPattern`,
  `Papers.arxiv_2204_01808.MemSeqPattern`, `Papers.arxiv_2204_01808.IsConstSeq`,
  `Papers.arxiv_2204_01808.IsConstSeqPattern`,
  `Papers.arxiv_2204_01808.existsUnique_isConstSeqPattern`:
  length-`n` level-`ℓ` sequences `Fin n → Fin ℓ`, symbol-relabeling equivalence under
  `Equiv.Perm (Fin ℓ)`, quotient sequence patterns, and constant sequence patterns.
- `Papers.arxiv_2204_01808.exEqSeq1`, `Papers.arxiv_2204_01808.exEqSeq2`,
  `Papers.arxiv_2204_01808.exEqSeq3`, `Papers.arxiv_2204_01808.exOrbitFinset`:
  concrete worked examples on `Fin 5 → Fin 3` and `Fin 3 → Fin 3`.
- `Papers.arxiv_2204_01808.IsStandardSeq`, `Papers.arxiv_2204_01808.standardSeqFinset`,
  `Papers.arxiv_2204_01808.exists_perm_smul_isStandardSeq`,
  `Papers.arxiv_2204_01808.eq_of_isStandardSeq_of_perm_smul`,
  `Papers.arxiv_2204_01808.existsUnique_isStandardSeq_of_seqPattern`,
  `Papers.arxiv_2204_01808.seqPatternEquivStandardSeq`,
  `Papers.arxiv_2204_01808.card_seqPattern_eq_card_standardSeqFinset`:
  0-indexed standard-order (restricted growth) sequences and unique orbit representatives.
- `Papers.arxiv_2204_01808.kernelFinpartition`,
  `Papers.arxiv_2204_01808.seqPatternEquivBoundedFinpartition`,
  `Papers.arxiv_2204_01808.card_seqPattern_eq_card_boundedFinpartition`,
  `Papers.arxiv_2204_01808.card_seqPattern_eq_sum_stirlingSecond`,
  `Papers.arxiv_2204_01808.card_seqPattern_eq_sum_Icc_stirlingSecond`,
  `Papers.arxiv_2204_01808.card_standardSeqFinset_eq_sum_Icc_stirlingSecond`,
  `Papers.arxiv_2204_01808.seqPatternEquivFinpartition`,
  `Papers.arxiv_2204_01808.card_seqPattern_eq_bell`,
  `Papers.arxiv_2204_01808.card_seqPattern_self`,
  `Papers.arxiv_2204_01808.exists_ne_apply_eq_of_lt`:
  bijection with finite set partitions having at most `ℓ` parts, Bell and Stirling enumerations,
  rhyme-scheme specialization, and pigeonhole symbol repetition for `ℓ < n`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2204.01808v1`):

- Section 1 (, lines 74–77):
  `Papers.arxiv_2204_01808.seqPatternEquivFinpartition`,
  `Papers.arxiv_2204_01808.card_seqPattern_self`,
  `Papers.arxiv_2204_01808.seqPatternEquivBoundedFinpartition`,
  `Papers.arxiv_2204_01808.exists_ne_apply_eq_of_lt`.
- Section 2.1 (, lines 85–121), , :
  `Papers.arxiv_2204_01808.LevelSeq`, `Papers.arxiv_2204_01808.SeqRelabelEquiv`,
  `Papers.arxiv_2204_01808.SeqPattern`, `Papers.arxiv_2204_01808.toSeqPattern`,
  `Papers.arxiv_2204_01808.MemSeqPattern`, `Papers.arxiv_2204_01808.IsConstSeq`,
  `Papers.arxiv_2204_01808.IsConstSeqPattern`,
  `Papers.arxiv_2204_01808.existsUnique_isConstSeqPattern`,
  `Papers.arxiv_2204_01808.exEqSeq1`, `Papers.arxiv_2204_01808.exEqSeq2`,
  `Papers.arxiv_2204_01808.exEqSeq3`, `Papers.arxiv_2204_01808.exOrbitFinset`.
- Section 2.2 (lines 125–132, 189–193): `Papers.arxiv_2204_01808.IsStandardSeq`,
  `Papers.arxiv_2204_01808.standardSeqFinset`,
  `Papers.arxiv_2204_01808.exists_perm_smul_isStandardSeq`,
  `Papers.arxiv_2204_01808.eq_of_isStandardSeq_of_perm_smul`,
  `Papers.arxiv_2204_01808.existsUnique_isStandardSeq_of_seqPattern`,
  `Papers.arxiv_2204_01808.seqPatternEquivStandardSeq`,
  `Papers.arxiv_2204_01808.card_seqPattern_eq_card_standardSeqFinset`,
  `Papers.arxiv_2204_01808.card_seqPattern_eq_card_boundedFinpartition`,
  `Papers.arxiv_2204_01808.card_seqPattern_eq_sum_stirlingSecond`,
  `Papers.arxiv_2204_01808.card_seqPattern_eq_sum_Icc_stirlingSecond`,
  `Papers.arxiv_2204_01808.card_standardSeqFinset_eq_sum_Icc_stirlingSecond`,
  `Papers.arxiv_2204_01808.card_seqPattern_eq_bell`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2204_01808

open scoped Finset

/-! ### Core carriers and relabeling equivalence -/

/-- A length-`n` level-`ℓ` sequence, represented in 0-indexed coordinates as `Fin n → Fin ℓ`. -/
abbrev LevelSeq (n ℓ : ℕ) : Type := Fin n → Fin ℓ

/-- Two length-`n` level-`ℓ` sequences are relabeling-equivalent if a permutation of `Fin ℓ` sends
the first pointwise to the second. -/
def SeqRelabelEquiv {n ℓ : ℕ} (q p : Fin n → Fin ℓ) : Prop :=
  ∃ φ : Equiv.Perm (Fin ℓ), φ • q = p

/-- Unfolding characterization of `SeqRelabelEquiv`. -/
theorem seqRelabelEquiv_def {n ℓ : ℕ} (q p : Fin n → Fin ℓ) :
    SeqRelabelEquiv q p ↔ ∃ φ : Equiv.Perm (Fin ℓ), φ • q = p :=
  Iff.rfl

/-- Characterization of `SeqRelabelEquiv` for simplification. -/
@[simp, grind =]
theorem seqRelabelEquiv_iff {n ℓ : ℕ} (q p : Fin n → Fin ℓ) :
    SeqRelabelEquiv q p ↔ ∃ φ : Equiv.Perm (Fin ℓ), φ • q = p :=
  Iff.rfl

/-- Relabeling equivalence is reflexive. -/
@[refl]
theorem seqRelabelEquiv_refl {n ℓ : ℕ} (q : Fin n → Fin ℓ) : SeqRelabelEquiv q q :=
  ⟨1, one_smul _ q⟩

/-- Relabeling equivalence is symmetric. -/
@[symm]
theorem seqRelabelEquiv_symm {n ℓ : ℕ} {q p : Fin n → Fin ℓ} (h : SeqRelabelEquiv q p) :
    SeqRelabelEquiv p q := by
  obtain ⟨φ, rfl⟩ := h
  exact ⟨φ⁻¹, inv_smul_smul φ q⟩

/-- Relabeling equivalence is transitive. -/
@[trans]
theorem seqRelabelEquiv_trans {n ℓ : ℕ} {q p r : Fin n → Fin ℓ}
    (hqp : SeqRelabelEquiv q p) (hpr : SeqRelabelEquiv p r) : SeqRelabelEquiv q r := by
  obtain ⟨φ, rfl⟩ := hqp
  obtain ⟨ψ, rfl⟩ := hpr
  exact ⟨ψ * φ, (mul_smul ψ φ q).symm⟩

/-- `SeqRelabelEquiv` is an equivalence relation on `Fin n → Fin ℓ`. -/
theorem seqRelabelEquiv_equivalence (n ℓ : ℕ) : Equivalence (@SeqRelabelEquiv n ℓ) :=
  ⟨seqRelabelEquiv_refl, fun h ↦ seqRelabelEquiv_symm h,
    fun h₁ h₂ ↦ seqRelabelEquiv_trans h₁ h₂⟩

/-- Relabeling equivalence coincides with `MulAction.orbitRel` for `Equiv.Perm (Fin ℓ)` acting
pointwise on `Fin n → Fin ℓ`. -/
theorem seqRelabelEquiv_iff_orbitRel {n ℓ : ℕ} (q p : Fin n → Fin ℓ) :
    SeqRelabelEquiv q p ↔ MulAction.orbitRel (Equiv.Perm (Fin ℓ)) (Fin n → Fin ℓ) q p := by
  rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨φ, rfl⟩
    exact ⟨φ⁻¹, inv_smul_smul φ q⟩
  · rintro ⟨φ, hφ⟩
    exact ⟨φ⁻¹, by rw [← hφ, inv_smul_smul]⟩

/-- Two sequences are relabeling-equivalent if and only if they have the same equality kernel on
indices `Fin n`. -/
theorem seqRelabelEquiv_iff_forall_eq_iff {n ℓ : ℕ} (q p : Fin n → Fin ℓ) :
    SeqRelabelEquiv q p ↔ ∀ i j : Fin n, q i = q j ↔ p i = p j := by
  constructor
  · rintro ⟨φ, rfl⟩ i j
    simp only [Pi.smul_apply, Equiv.Perm.smul_def, Equiv.apply_eq_iff_eq]
  · intro h
    classical
    let img := Finset.univ.image q
    have hex : ∀ y : img, ∃ i : Fin n, q i = y.1 := fun y ↦ by
      obtain ⟨i, -, hi⟩ := Finset.mem_image.1 y.2
      exact ⟨i, hi⟩
    choose idx hidx using hex
    let f : img → Fin ℓ := Subtype.val
    let g : img → Fin ℓ := fun y ↦ p (idx y)
    have hg : Function.Injective g := fun y₁ y₂ hy ↦ Subtype.ext <| by
      rw [← hidx y₁, ← hidx y₂]
      exact (h (idx y₁) (idx y₂)).2 hy
    obtain ⟨φ, hφ⟩ := Equiv.Perm.exists_extending_pair f g Subtype.val_injective hg
    refine ⟨φ, funext fun i ↦ ?_⟩
    let y : img := ⟨q i, Finset.mem_image_of_mem q (Finset.mem_univ i)⟩
    have hq_eq : q (idx y) = q i := hidx y
    have hp_eq : p (idx y) = p i := (h (idx y) i).1 hq_eq
    simpa [Pi.smul_apply, Equiv.Perm.smul_def, f, g, y, hp_eq] using hφ y

/-- The `MulAction.orbitRel` relation on `Fin n → Fin ℓ` under `Equiv.Perm (Fin ℓ)` holds if and
only if the two sequences have the same equality kernel on `Fin n`. -/
theorem orbitRel_iff_forall_eq_iff {n ℓ : ℕ} (q p : Fin n → Fin ℓ) :
    MulAction.orbitRel (Equiv.Perm (Fin ℓ)) (Fin n → Fin ℓ) q p ↔
      ∀ i j : Fin n, q i = q j ↔ p i = p j :=
  (seqRelabelEquiv_iff_orbitRel q p).symm.trans (seqRelabelEquiv_iff_forall_eq_iff q p)

/-- The canonical set of length-`n` level-`ℓ` sequence patterns, defined as orbits of
`Fin n → Fin ℓ` under pointwise action of `Equiv.Perm (Fin ℓ)`. -/
abbrev SeqPattern (n ℓ : ℕ) : Type :=
  MulAction.orbitRel.Quotient (Equiv.Perm (Fin ℓ)) (Fin n → Fin ℓ)

/-- Decidability of orbit equivalence on `Fin n → Fin ℓ` via equality-kernel comparison. -/
scoped instance instDecidableRelOrbitRel (n ℓ : ℕ) :
    DecidableRel (MulAction.orbitRel (Equiv.Perm (Fin ℓ)) (Fin n → Fin ℓ)).r :=
  fun q p ↦ decidable_of_iff (∀ i j : Fin n, q i = q j ↔ p i = p j)
    (orbitRel_iff_forall_eq_iff q p).symm

/-- The sequence pattern generated by a sequence `q : Fin n → Fin ℓ`. -/
def toSeqPattern {n ℓ : ℕ} (q : Fin n → Fin ℓ) : SeqPattern n ℓ :=
  Quotient.mk (MulAction.orbitRel (Equiv.Perm (Fin ℓ)) (Fin n → Fin ℓ)) q

/-- Unfolding characterization of `toSeqPattern`. -/
theorem toSeqPattern_def {n ℓ : ℕ} (q : Fin n → Fin ℓ) :
    toSeqPattern q =
      Quotient.mk (MulAction.orbitRel (Equiv.Perm (Fin ℓ)) (Fin n → Fin ℓ)) q :=
  rfl

/-- Applying a symbol permutation does not change the generated sequence pattern. -/
@[simp]
theorem toSeqPattern_smul {n ℓ : ℕ} (φ : Equiv.Perm (Fin ℓ)) (q : Fin n → Fin ℓ) :
    toSeqPattern (φ • q) = toSeqPattern q :=
  Quotient.sound ((seqRelabelEquiv_iff_orbitRel (φ • q) q).1 ⟨φ⁻¹, inv_smul_smul φ q⟩)

/-- Two sequences generate the same sequence pattern if and only if they are relabeling-equivalent.
-/
@[simp, grind =]
theorem toSeqPattern_eq_iff {n ℓ : ℕ} {q p : Fin n → Fin ℓ} :
    toSeqPattern q = toSeqPattern p ↔ ∃ φ : Equiv.Perm (Fin ℓ), φ • q = p := by
  rw [toSeqPattern_def, toSeqPattern_def, Quotient.eq]
  exact (seqRelabelEquiv_iff_orbitRel q p).symm

/-- Two sequences generate the same sequence pattern if and only if they have the same equality
kernel on `Fin n`. -/
theorem toSeqPattern_eq_iff_forall_eq_iff {n ℓ : ℕ} {q p : Fin n → Fin ℓ} :
    toSeqPattern q = toSeqPattern p ↔ ∀ i j : Fin n, q i = q j ↔ p i = p j :=
  toSeqPattern_eq_iff.trans (seqRelabelEquiv_iff_forall_eq_iff q p)

/-- Every sequence pattern is generated by some sequence. -/
theorem surjective_toSeqPattern (n ℓ : ℕ) : Function.Surjective (@toSeqPattern n ℓ) :=
  Quotient.mk_surjective

/-- Membership of a sequence `q` as a representative in a sequence pattern `t`. -/
def MemSeqPattern {n ℓ : ℕ} (q : Fin n → Fin ℓ) (t : SeqPattern n ℓ) : Prop :=
  toSeqPattern q = t

/-- Unfolding characterization of `MemSeqPattern`. -/
theorem memSeqPattern_def {n ℓ : ℕ} (q : Fin n → Fin ℓ) (t : SeqPattern n ℓ) :
    MemSeqPattern q t ↔ toSeqPattern q = t :=
  Iff.rfl

/-- Simplification characterization of `MemSeqPattern`. -/
@[simp, grind =]
theorem memSeqPattern_iff {n ℓ : ℕ} (q : Fin n → Fin ℓ) (t : SeqPattern n ℓ) :
    MemSeqPattern q t ↔ toSeqPattern q = t :=
  Iff.rfl

/-- A sequence is constant if all of its elements are equal. -/
def IsConstSeq {n ℓ : ℕ} (q : Fin n → Fin ℓ) : Prop :=
  ∀ i j : Fin n, q i = q j

/-- Unfolding characterization of `IsConstSeq`. -/
theorem isConstSeq_def {n ℓ : ℕ} (q : Fin n → Fin ℓ) :
    IsConstSeq q ↔ ∀ i j : Fin n, q i = q j :=
  Iff.rfl

/-- Simplification characterization of `IsConstSeq`. -/
@[simp, grind =]
theorem isConstSeq_iff {n ℓ : ℕ} (q : Fin n → Fin ℓ) :
    IsConstSeq q ↔ ∀ i j : Fin n, q i = q j :=
  Iff.rfl

/-- Permuting symbols preserves constancy of a sequence. -/
theorem isConstSeq_smul {n ℓ : ℕ} (φ : Equiv.Perm (Fin ℓ)) (q : Fin n → Fin ℓ) :
    IsConstSeq (φ • q) ↔ IsConstSeq q := by
  simp only [isConstSeq_iff, Pi.smul_apply, Equiv.Perm.smul_def, Equiv.apply_eq_iff_eq]

/-- Every constant function `Function.const (Fin n) c` is a constant sequence. -/
theorem isConstSeq_const {n ℓ : ℕ} (c : Fin ℓ) : IsConstSeq (Function.const (Fin n) c) :=
  fun _ _ ↦ rfl

/-- When `1 ≤ n`, a sequence is constant if and only if it equals `Function.const (Fin n) c`
for some symbol `c : Fin ℓ`. -/
theorem isConstSeq_iff_exists_const {n ℓ : ℕ} (hn : 1 ≤ n) (q : Fin n → Fin ℓ) :
    IsConstSeq q ↔ ∃ c : Fin ℓ, q = Function.const (Fin n) c := by
  constructor
  · intro hq
    refine ⟨q ⟨0, hn⟩, funext fun i ↦ hq i ⟨0, hn⟩⟩
  · rintro ⟨c, rfl⟩
    exact isConstSeq_const c

/-- A sequence pattern is constant if it contains a constant sequence. -/
def IsConstSeqPattern {n ℓ : ℕ} (t : SeqPattern n ℓ) : Prop :=
  ∃ q : Fin n → Fin ℓ, toSeqPattern q = t ∧ IsConstSeq q

/-- Unfolding characterization of `IsConstSeqPattern`. -/
theorem isConstSeqPattern_def {n ℓ : ℕ} (t : SeqPattern n ℓ) :
    IsConstSeqPattern t ↔ ∃ q : Fin n → Fin ℓ, toSeqPattern q = t ∧ IsConstSeq q :=
  Iff.rfl

/-- A generated sequence pattern `toSeqPattern q` is constant if and only if `q` is constant. -/
@[simp, grind =]
theorem isConstSeqPattern_toSeqPattern {n ℓ : ℕ} (q : Fin n → Fin ℓ) :
    IsConstSeqPattern (toSeqPattern q) ↔ IsConstSeq q := by
  constructor
  · rintro ⟨p, hp, hp_const⟩
    obtain ⟨φ, hφ⟩ := toSeqPattern_eq_iff.1 hp
    rwa [← isConstSeq_smul φ p, hφ] at hp_const
  · intro hq
    exact ⟨q, rfl, hq⟩

/-- Any two constant sequence patterns of the same length and level are equal. -/
theorem eq_of_isConstSeqPattern {n ℓ : ℕ} {t₁ t₂ : SeqPattern n ℓ}
    (h₁ : IsConstSeqPattern t₁) (h₂ : IsConstSeqPattern t₂) : t₁ = t₂ := by
  obtain ⟨q₁, rfl, hq₁⟩ := h₁
  obtain ⟨q₂, rfl, hq₂⟩ := h₂
  rw [toSeqPattern_eq_iff_forall_eq_iff]
  intro i j
  simp only [hq₁ i j, hq₂ i j]

/-- For `1 ≤ ℓ`, there is a unique constant length-`n` level-`ℓ` sequence pattern. -/
theorem existsUnique_isConstSeqPattern {n ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    ∃! t : SeqPattern n ℓ, IsConstSeqPattern t := by
  refine ⟨toSeqPattern (Function.const (Fin n) ⟨0, hℓ⟩), ?_, fun t ht ↦ ?_⟩
  · dsimp only
    rw [isConstSeqPattern_toSeqPattern]
    exact isConstSeq_const _
  · exact eq_of_isConstSeqPattern ht
      ((isConstSeqPattern_toSeqPattern _).2 (isConstSeq_const _))

/-! ### Concrete worked examples -/

/-- First sequence `[1;1;3;2;1]` (0-indexed) in the relabeling example on `Fin 5 → Fin 3`. -/
def exEqSeq1 : Fin 5 → Fin 3 := ![0, 0, 2, 1, 0]

/-- Second sequence `[2;2;1;3;2]` (0-indexed) in the relabeling example on `Fin 5 → Fin 3`. -/
def exEqSeq2 : Fin 5 → Fin 3 := ![1, 1, 0, 2, 1]

/-- Third sequence `[1;1;2;2;1]` (0-indexed) in the relabeling example on `Fin 5 → Fin 3`. -/
def exEqSeq3 : Fin 5 → Fin 3 := ![0, 0, 1, 1, 0]

/-- Applying the 3-cycle `(0 1 2)` (`finRotate 3`) maps `exEqSeq1` to `exEqSeq2`. -/
theorem finRotate_smul_exEqSeq1 : (finRotate 3) • exEqSeq1 = exEqSeq2 := by
  ext i
  fin_cases i <;> decide

/-- `exEqSeq1` and `exEqSeq2` generate the same sequence pattern. -/
theorem toSeqPattern_exEqSeq1_eq_exEqSeq2 :
    toSeqPattern exEqSeq1 = toSeqPattern exEqSeq2 := by
  rw [← finRotate_smul_exEqSeq1, toSeqPattern_smul]

/-- `exEqSeq1` and `exEqSeq3` do not generate the same sequence pattern. -/
theorem toSeqPattern_exEqSeq1_ne_exEqSeq3 :
    toSeqPattern exEqSeq1 ≠ toSeqPattern exEqSeq3 := by
  intro h
  have hkernel := (toSeqPattern_eq_iff_forall_eq_iff.1 h) 2 3
  have h3 : exEqSeq3 2 = exEqSeq3 3 := by decide
  have h1 : exEqSeq1 2 = exEqSeq1 3 := hkernel.2 h3
  exact absurd h1 (by decide)

/-- `exEqSeq2` and `exEqSeq3` do not generate the same sequence pattern. -/
theorem toSeqPattern_exEqSeq2_ne_exEqSeq3 :
    toSeqPattern exEqSeq2 ≠ toSeqPattern exEqSeq3 := by
  rw [← toSeqPattern_exEqSeq1_eq_exEqSeq2]
  exact toSeqPattern_exEqSeq1_ne_exEqSeq3

/-- First sequence `[1;1;2]` (0-indexed) in the 6-element orbit example on `Fin 3 → Fin 3`. -/
def exOrbitSeq1 : Fin 3 → Fin 3 := ![0, 0, 1]

/-- Second sequence `[1;1;3]` (0-indexed) in the 6-element orbit example on `Fin 3 → Fin 3`. -/
def exOrbitSeq2 : Fin 3 → Fin 3 := ![0, 0, 2]

/-- Third sequence `[2;2;1]` (0-indexed) in the 6-element orbit example on `Fin 3 → Fin 3`. -/
def exOrbitSeq3 : Fin 3 → Fin 3 := ![1, 1, 0]

/-- Fourth sequence `[2;2;3]` (0-indexed) in the 6-element orbit example on `Fin 3 → Fin 3`. -/
def exOrbitSeq4 : Fin 3 → Fin 3 := ![1, 1, 2]

/-- Fifth sequence `[3;3;1]` (0-indexed) in the 6-element orbit example on `Fin 3 → Fin 3`. -/
def exOrbitSeq5 : Fin 3 → Fin 3 := ![2, 2, 0]

/-- Sixth sequence `[3;3;2]` (0-indexed) in the 6-element orbit example on `Fin 3 → Fin 3`. -/
def exOrbitSeq6 : Fin 3 → Fin 3 := ![2, 2, 1]

/-- The 6-element orbit finset `{exOrbitSeq1, ..., exOrbitSeq6}` in `Fin 3 → Fin 3`. -/
def exOrbitFinset : Finset (Fin 3 → Fin 3) :=
  {exOrbitSeq1, exOrbitSeq2, exOrbitSeq3, exOrbitSeq4, exOrbitSeq5, exOrbitSeq6}

/-- The orbit finset `exOrbitFinset` has cardinality `6`. -/
theorem card_exOrbitFinset : exOrbitFinset.card = 6 := by
  decide

/-- The orbit of `exOrbitSeq1` in `Fin 3 → Fin 3` equals `exOrbitFinset`. -/
theorem filter_toSeqPattern_eq_exOrbitSeq1 :
    Finset.univ.filter (fun q : Fin 3 → Fin 3 ↦ toSeqPattern q = toSeqPattern exOrbitSeq1) =
      exOrbitFinset := by
  decide

/-! ### Standard order sequences and unique orbit representatives -/

/-- A 0-indexed sequence `q : Fin n → Fin ℓ` is in standard order (restricted growth) if every
nonzero symbol `(q i : ℕ) > 0` is preceded at some index `j < i` by `(q j : ℕ) + 1 = (q i : ℕ)`.
-/
def IsStandardSeq {n ℓ : ℕ} (q : Fin n → Fin ℓ) : Prop :=
  ∀ i : Fin n, 0 < (q i : ℕ) → ∃ j : Fin n, j < i ∧ (q j : ℕ) + 1 = (q i : ℕ)

/-- Unfolding characterization of `IsStandardSeq`. -/
theorem isStandardSeq_def {n ℓ : ℕ} (q : Fin n → Fin ℓ) :
    IsStandardSeq q ↔
      ∀ i : Fin n, 0 < (q i : ℕ) → ∃ j : Fin n, j < i ∧ (q j : ℕ) + 1 = (q i : ℕ) :=
  Iff.rfl

/-- Equivalence of `IsStandardSeq` with the subtraction formulation `(q j : ℕ) = (q i : ℕ) - 1`.
-/
theorem isStandardSeq_iff_sub_one {n ℓ : ℕ} (q : Fin n → Fin ℓ) :
    IsStandardSeq q ↔
      ∀ i : Fin n, 0 < (q i : ℕ) → ∃ j : Fin n, j < i ∧ (q j : ℕ) = (q i : ℕ) - 1 := by
  refine forall₂_congr fun i hi ↦ exists_congr fun j ↦ and_congr_right fun _ ↦ ?_
  omega

/-- Decidability of `IsStandardSeq` on `Fin n → Fin ℓ`. -/
instance instDecidablePredIsStandardSeq (n ℓ : ℕ) : DecidablePred (@IsStandardSeq n ℓ) :=
  fun q ↦ inferInstanceAs <|
    Decidable (∀ i : Fin n, 0 < (q i : ℕ) → ∃ j : Fin n, j < i ∧ (q j : ℕ) + 1 = (q i : ℕ))

/-- The finset $Q^*_{n,\ell}$ of all standard sequences of length `n` and level `ℓ`. -/
def standardSeqFinset (n ℓ : ℕ) : Finset (Fin n → Fin ℓ) :=
  Finset.univ.filter IsStandardSeq

/-- Membership characterization for `standardSeqFinset`. -/
@[simp, grind =]
theorem mem_standardSeqFinset {n ℓ : ℕ} (q : Fin n → Fin ℓ) :
    q ∈ standardSeqFinset n ℓ ↔ IsStandardSeq q := by
  simp [standardSeqFinset]

/-- Among `exEqSeq1`, `exEqSeq2`, `exEqSeq3`, only `exEqSeq3` is in standard order. -/
theorem isStandardSeq_exEqSeq :
    ¬ IsStandardSeq exEqSeq1 ∧ ¬ IsStandardSeq exEqSeq2 ∧ IsStandardSeq exEqSeq3 := by
  decide

/-- Filtering `{exEqSeq1, exEqSeq2, exEqSeq3}` by `IsStandardSeq` leaves `{exEqSeq3}`. -/
theorem filter_exEqFinset_isStandardSeq :
    ({exEqSeq1, exEqSeq2, exEqSeq3} : Finset (Fin 5 → Fin 3)).filter IsStandardSeq =
      {exEqSeq3} := by
  decide

/-- Filtering `exOrbitFinset` by `IsStandardSeq` leaves `{exOrbitSeq1}`. -/
theorem filter_exOrbitFinset_isStandardSeq :
    exOrbitFinset.filter IsStandardSeq = {exOrbitSeq1} := by
  decide

/-- An element of `exOrbitFinset` is in standard order if and only if it equals `exOrbitSeq1`. -/
theorem isStandardSeq_mem_exOrbitFinset_iff {q : Fin 3 → Fin 3} (hq : q ∈ exOrbitFinset) :
    IsStandardSeq q ↔ q = exOrbitSeq1 := by
  have h : exOrbitFinset.filter IsStandardSeq = {exOrbitSeq1} := filter_exOrbitFinset_isStandardSeq
  have hmem := Finset.ext_iff.1 h q
  simpa [Finset.mem_filter, Finset.mem_singleton, hq] using hmem

/-! ### Kernel partitions, standard representatives, and set-partition bijections -/

/-- The finite partition of `Finset.univ : Finset (Fin n)` into the nonempty fibers of
`q : Fin n → Fin ℓ`. -/
def kernelFinpartition {n ℓ : ℕ} (q : Fin n → Fin ℓ) :
    Finpartition (Finset.univ : Finset (Fin n)) where
  parts := (Finset.univ.image q).image fun c ↦ Finset.univ.filter (fun i ↦ q i = c)
  supIndep := Finset.supIndep_iff_pairwiseDisjoint.2 fun A hA B hB hne ↦ by
    obtain ⟨c₁, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hA)
    obtain ⟨c₂, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hB)
    exact Finset.disjoint_left.2 fun i hi₁ hi₂ ↦
      hne (by rw [((Finset.mem_filter.1 hi₁).2).symm.trans (Finset.mem_filter.1 hi₂).2])
  sup_parts := Finset.ext fun i ↦ by
    rw [Finset.mem_sup]
    refine ⟨fun _ ↦ Finset.mem_univ i, fun _ ↦ ?_⟩
    exact ⟨Finset.univ.filter (fun j ↦ q j = q i),
      Finset.mem_image_of_mem _ (Finset.mem_image_of_mem q (Finset.mem_univ i)),
      Finset.mem_filter.2 ⟨Finset.mem_univ i, rfl⟩⟩
  bot_notMem := by
    rw [Finset.bot_eq_empty, Finset.mem_image]
    rintro ⟨c, hc, hemp⟩
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hc
    exact Finset.ne_empty_of_mem
      (Finset.mem_filter.2 ⟨Finset.mem_univ i, (rfl : q i = q i)⟩) hemp

/-- Unfolding characterization of `(kernelFinpartition q).parts`. -/
theorem kernelFinpartition_parts {n ℓ : ℕ} (q : Fin n → Fin ℓ) :
    (kernelFinpartition q).parts =
      (Finset.univ.image q).image (fun c ↦ Finset.univ.filter fun i ↦ q i = c) :=
  rfl

/-- Characterization of the part of `kernelFinpartition q` containing index `i`. -/
theorem kernelFinpartition_part {n ℓ : ℕ} (q : Fin n → Fin ℓ) (i : Fin n) :
    (kernelFinpartition q).part i = Finset.univ.filter (fun j ↦ q j = q i) := by
  refine (kernelFinpartition q).part_eq_of_mem ?_ (Finset.mem_filter.2 ⟨Finset.mem_univ i, rfl⟩)
  rw [kernelFinpartition_parts]
  exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem q (Finset.mem_univ i))

/-- Membership characterization for `(kernelFinpartition q).part i`. -/
@[simp]
theorem mem_kernelFinpartition_part {n ℓ : ℕ} (q : Fin n → Fin ℓ) (i j : Fin n) :
    j ∈ (kernelFinpartition q).part i ↔ q j = q i := by
  rw [kernelFinpartition_part, Finset.mem_filter]
  exact and_iff_right (Finset.mem_univ j)

/-- The number of parts of `kernelFinpartition q` equals the cardinality of the image of `q`. -/
theorem card_parts_kernelFinpartition {n ℓ : ℕ} (q : Fin n → Fin ℓ) :
    #(kernelFinpartition q).parts = #(Finset.univ.image q) := by
  rw [kernelFinpartition_parts]
  refine Finset.card_image_of_injOn fun c₁ hc₁ c₂ hc₂ h ↦ ?_
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hc₁
  have hi : i ∈ Finset.univ.filter (fun j ↦ q j = c₂) :=
    h ▸ Finset.mem_filter.2 ⟨Finset.mem_univ i, rfl⟩
  exact (Finset.mem_filter.1 hi).2

/-- The number of parts of `kernelFinpartition q` is at most `ℓ`. -/
theorem card_parts_kernelFinpartition_le {n ℓ : ℕ} (q : Fin n → Fin ℓ) :
    #(kernelFinpartition q).parts ≤ ℓ := by
  rw [card_parts_kernelFinpartition]
  exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin ℓ)

/-- Relabeling a sequence by a symbol permutation leaves its kernel finpartition unchanged. -/
@[simp]
theorem kernelFinpartition_smul {n ℓ : ℕ} (φ : Equiv.Perm (Fin ℓ)) (q : Fin n → Fin ℓ) :
    kernelFinpartition (φ • q) = kernelFinpartition q := by
  refine Finpartition.ext (Finset.ext fun A ↦ ?_)
  simp only [kernelFinpartition_parts, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    refine ⟨q i, ⟨i, rfl⟩, Finset.ext fun j ↦ ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.smul_apply, Equiv.Perm.smul_def,
      Equiv.apply_eq_iff_eq]
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    refine ⟨(φ • q) i, ⟨i, rfl⟩, Finset.ext fun j ↦ ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.smul_apply, Equiv.Perm.smul_def,
      Equiv.apply_eq_iff_eq]

/-- Two sequences generate the same sequence pattern if and only if they have the same kernel
finpartition. -/
theorem toSeqPattern_eq_iff_kernelFinpartition_eq {n ℓ : ℕ} (q p : Fin n → Fin ℓ) :
    toSeqPattern q = toSeqPattern p ↔ kernelFinpartition q = kernelFinpartition p := by
  rw [toSeqPattern_eq_iff_forall_eq_iff]
  constructor
  · intro h
    refine Finpartition.ext (Finset.ext fun A ↦ ?_)
    simp only [kernelFinpartition_parts, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      refine ⟨p i, ⟨i, rfl⟩, Finset.ext fun j ↦ ?_⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (h j i).symm
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      refine ⟨q i, ⟨i, rfl⟩, Finset.ext fun j ↦ ?_⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact h j i
  · intro h i j
    have hpart : (kernelFinpartition q).part j = (kernelFinpartition p).part j :=
      congrArg (fun P ↦ P.part j) h
    have hmem := Finset.ext_iff.1 hpart i
    simpa [mem_kernelFinpartition_part] using hmem

private lemma partMin_mem {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin n))) (i : Fin n) :
    (P.part i).min' (P.part_nonempty.2 (Finset.mem_univ i)) ∈ P.part i :=
  Finset.min'_mem _ _

private lemma partMin_le {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin n))) (i : Fin n) :
    (P.part i).min' (P.part_nonempty.2 (Finset.mem_univ i)) ≤ i :=
  Finset.min'_le _ _ (P.mem_part (Finset.mem_univ i))

private lemma partMin_eq_iff_part_eq {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin n))) (i j : Fin n) :
    (P.part i).min' (P.part_nonempty.2 (Finset.mem_univ i)) =
        (P.part j).min' (P.part_nonempty.2 (Finset.mem_univ j)) ↔
      P.part i = P.part j := by
  constructor
  · intro h
    have hi : (P.part i).min' (P.part_nonempty.2 (Finset.mem_univ i)) ∈ P.part j :=
      h ▸ partMin_mem P j
    have hpi : P.part ((P.part i).min' (P.part_nonempty.2 (Finset.mem_univ i))) = P.part i :=
      P.part_eq_of_mem (P.part_mem.2 (Finset.mem_univ i)) (partMin_mem P i)
    have hpj : P.part ((P.part i).min' (P.part_nonempty.2 (Finset.mem_univ i))) = P.part j :=
      P.part_eq_of_mem (P.part_mem.2 (Finset.mem_univ j)) hi
    exact hpi.symm.trans hpj
  · intro h
    simp only [h]

private lemma partMin_partMin {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin n)))
    (i : Fin n) :
    (P.part ((P.part i).min' (P.part_nonempty.2 (Finset.mem_univ i)))).min'
        (P.part_nonempty.2 (Finset.mem_univ _)) =
      (P.part i).min' (P.part_nonempty.2 (Finset.mem_univ i)) := by
  have hpart : P.part ((P.part i).min' (P.part_nonempty.2 (Finset.mem_univ i))) = P.part i :=
    P.part_eq_of_mem (P.part_mem.2 (Finset.mem_univ i)) (partMin_mem P i)
  exact (partMin_eq_iff_part_eq P _ i).2 hpart

private lemma mem_partMinFinset {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin n)))
    (x : Fin n) :
    x ∈ Finset.univ.image (fun i ↦ (P.part i).min' (P.part_nonempty.2 (Finset.mem_univ i))) ↔
      (P.part x).min' (P.part_nonempty.2 (Finset.mem_univ x)) = x := by
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩
    exact partMin_partMin P i
  · intro hx
    exact ⟨x, hx⟩

/-- Canonical standard-order sequence associated to a finite partition `P` of `Finset.univ` with
at most `ℓ` parts, mapping each `i : Fin n` to the 0-based rank of `(P.part i).min'` among the
part minima. -/
def standardSeqOfFinpartition {n ℓ : ℕ} (P : Finpartition (Finset.univ : Finset (Fin n)))
    (hP : #P.parts ≤ ℓ) : Fin n → Fin ℓ := fun i ↦
  let minPart : Fin n → Fin n := fun j ↦ (P.part j).min' (P.part_nonempty.2 (Finset.mem_univ j))
  let M : Finset (Fin n) := Finset.univ.image minPart
  ⟨#{x ∈ M | x < minPart i}, by
    have hss : M.filter (fun x ↦ x < minPart i) ⊂ M := by
      rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
      refine ⟨minPart i, Finset.mem_image_of_mem _ (Finset.mem_univ i), ?_⟩
      simp [Finset.mem_filter]
    have hcard : M.card = #P.parts := by
      symm
      refine Finset.card_bij (fun A hA ↦ A.min' (P.nonempty_of_mem_parts hA))
        (fun A hA ↦ ?_) (fun A₁ hA₁ A₂ hA₂ heq ↦ ?_) (fun x hx ↦ ?_)
      · obtain ⟨x, hxA⟩ := P.nonempty_of_mem_parts hA
        have hpx : P.part x = A := P.part_eq_of_mem hA hxA
        refine Finset.mem_image.2 ⟨x, Finset.mem_univ x, ?_⟩
        simp [minPart, hpx]
      · exact P.eq_of_mem_parts hA₁ hA₂ (Finset.min'_mem _ _)
          (heq.symm ▸ Finset.min'_mem _ _)
      · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hx
        refine ⟨P.part j, P.part_mem.2 (Finset.mem_univ j), rfl⟩
    exact (Finset.card_lt_card hss).trans_le (hcard.le.trans hP)⟩

/-- `standardSeqOfFinpartition P hP` is always in standard order. -/
theorem isStandardSeq_standardSeqOfFinpartition {n ℓ : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin n))) (hP : #P.parts ≤ ℓ) :
    IsStandardSeq (standardSeqOfFinpartition P hP) := by
  intro i hi
  dsimp only [standardSeqOfFinpartition] at hi ⊢
  set minPart : Fin n → Fin n := fun j ↦ (P.part j).min' (P.part_nonempty.2 (Finset.mem_univ j))
  set M : Finset (Fin n) := Finset.univ.image minPart
  set Slt : Finset (Fin n) := M.filter (fun x ↦ x < minPart i)
  have hSlt_ne : Slt.Nonempty := Finset.card_pos.1 hi
  let j := Slt.max' hSlt_ne
  have hj_mem : j ∈ Slt := Finset.max'_mem Slt hSlt_ne
  have hj_M : j ∈ M := (Finset.mem_filter.1 hj_mem).1
  have hj_lt_min : j < minPart i := (Finset.mem_filter.1 hj_mem).2
  refine ⟨j, hj_lt_min.trans_le (partMin_le P i), ?_⟩
  have hj_fix : minPart j = j := (mem_partMinFinset P j).1 hj_M
  have hfilter : M.filter (fun x ↦ x < minPart j) = Slt.erase j := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_erase, Slt, hj_fix]
    constructor
    · rintro ⟨hxM, hxj⟩
      exact ⟨hxj.ne, hxM, hxj.trans hj_lt_min⟩
    · rintro ⟨hne, hxM, hxi⟩
      have hle : x ≤ j := Finset.le_max' Slt x (Finset.mem_filter.2 ⟨hxM, hxi⟩)
      exact ⟨hxM, lt_of_le_of_ne hle hne⟩
  rw [hfilter, Finset.card_erase_add_one hj_mem]

/-- Two indices receive the same value under `standardSeqOfFinpartition P hP` if and only if they
lie in the same part of `P`. -/
theorem standardSeqOfFinpartition_eq_iff {n ℓ : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin n))) (hP : #P.parts ≤ ℓ) (i j : Fin n) :
    standardSeqOfFinpartition P hP i = standardSeqOfFinpartition P hP j ↔ P.part i = P.part j := by
  rw [← partMin_eq_iff_part_eq P i j, Fin.ext_iff]
  dsimp only [standardSeqOfFinpartition]
  set minPart : Fin n → Fin n := fun k ↦ (P.part k).min' (P.part_nonempty.2 (Finset.mem_univ k))
  set M : Finset (Fin n) := Finset.univ.image minPart
  have hmono : ∀ a b : Fin n, a ∈ M → b ∈ M → a < b →
      #{x ∈ M | x < a} < #{x ∈ M | x < b} := fun a b ha _ hab ↦ by
    refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.2 ⟨a, ?_, ?_⟩)
    · intro x hx
      rw [Finset.mem_filter] at hx ⊢
      exact ⟨hx.1, hx.2.trans hab⟩
    · exact Finset.mem_filter.2 ⟨ha, hab⟩
    · simp [Finset.mem_filter]
  have hmi : minPart i ∈ M := Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have hmj : minPart j ∈ M := Finset.mem_image_of_mem _ (Finset.mem_univ j)
  constructor
  · intro heq
    rcases lt_trichotomy (minPart i) (minPart j) with hlt | heq' | hgt
    · exact absurd heq (hmono _ _ hmi hmj hlt).ne
    · exact heq'
    · exact absurd heq.symm (hmono _ _ hmj hmi hgt).ne
  · intro heq
    simp only [heq]

/-- The kernel finpartition of `standardSeqOfFinpartition P hP` recovers `P`. -/
theorem kernelFinpartition_standardSeqOfFinpartition {n ℓ : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin n))) (hP : #P.parts ≤ ℓ) :
    kernelFinpartition (standardSeqOfFinpartition P hP) = P := by
  refine Finpartition.ext (Finset.ext fun A ↦ ?_)
  simp only [kernelFinpartition_parts, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    have hA : Finset.univ.filter (fun j ↦ standardSeqOfFinpartition P hP j =
        standardSeqOfFinpartition P hP i) = P.part i := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        standardSeqOfFinpartition_eq_iff,
        (P.mem_part_iff_part_eq_part (Finset.mem_univ j) (Finset.mem_univ i)).symm]
    rw [hA]
    exact P.part_mem.2 (Finset.mem_univ i)
  · intro hA
    obtain ⟨i, hiA⟩ := P.nonempty_of_mem_parts hA
    refine ⟨standardSeqOfFinpartition P hP i, ⟨i, rfl⟩, Finset.ext fun j ↦ ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, standardSeqOfFinpartition_eq_iff]
    rw [← P.part_eq_of_mem hA hiA]
    exact (P.mem_part_iff_part_eq_part (Finset.mem_univ j) (Finset.mem_univ i)).symm

/-- Every sequence can be mapped to a standard sequence by a permutation of `Fin ℓ`. -/
theorem exists_perm_smul_isStandardSeq {n ℓ : ℕ} (q : Fin n → Fin ℓ) :
    ∃ φ : Equiv.Perm (Fin ℓ), IsStandardSeq (φ • q) := by
  let q' := standardSeqOfFinpartition (kernelFinpartition q) (card_parts_kernelFinpartition_le q)
  have hker : kernelFinpartition q' = kernelFinpartition q :=
    kernelFinpartition_standardSeqOfFinpartition _ _
  obtain ⟨φ, hφ⟩ :=
    toSeqPattern_eq_iff.1 ((toSeqPattern_eq_iff_kernelFinpartition_eq q q').2 hker.symm)
  refine ⟨φ, ?_⟩
  rw [hφ]
  exact isStandardSeq_standardSeqOfFinpartition _ _

private lemma exists_lt_val_eq_of_isStandardSeq {n ℓ : ℕ} {q : Fin n → Fin ℓ}
    (hq : IsStandardSeq q) :
    ∀ (m : ℕ) (i : Fin n), (q i : ℕ) = m → ∀ c < m, ∃ j : Fin n, j < i ∧ (q j : ℕ) = c := by
  intro m
  induction m with
  | zero =>
    intro i _ c hc
    exact absurd hc (Nat.not_lt_zero c)
  | succ m ih =>
    intro i him c hc
    have hpos : 0 < (q i : ℕ) := him ▸ Nat.succ_pos m
    obtain ⟨j, hji, hj⟩ := hq i hpos
    have hjm : (q j : ℕ) = m := by omega
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hc) with hcm | rfl
    · obtain ⟨j', hj'j, hj'⟩ := ih j hjm c hcm
      exact ⟨j', hj'j.trans hji, hj'⟩
    · exact ⟨j, hji, hjm⟩

/-- No nontrivial symbol permutation can carry one standard sequence to another: if `q` and `p`
are standard and `φ • q = p`, then `q = p`. -/
theorem eq_of_isStandardSeq_of_perm_smul {n ℓ : ℕ} {q p : Fin n → Fin ℓ}
    {φ : Equiv.Perm (Fin ℓ)} (hq : IsStandardSeq q) (hp : IsStandardSeq p) (hφ : φ • q = p) :
    q = p := by
  funext i
  have hstrong : ∀ k : ℕ, ∀ i : Fin n, (i : ℕ) = k → q i = p i := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro i rfl
      have hpre : ∀ j : Fin n, j < i → q j = p j := fun j hji ↦ ih j.1 hji j rfl
      rcases lt_trichotomy (q i : ℕ) (p i : ℕ) with hlt | heq | hgt
      · obtain ⟨j, hji, hj⟩ := exists_lt_val_eq_of_isStandardSeq hp (p i : ℕ) i rfl (q i : ℕ) hlt
        have hj_eq : q j = p j := hpre j hji
        have hqi_eq_qj : q i = q j := by rw [hj_eq]; exact Fin.ext hj.symm
        have hpi_eq_pj : p i = p j := by
          rw [← hφ, Pi.smul_apply, Pi.smul_apply, Equiv.Perm.smul_def, Equiv.Perm.smul_def,
            hqi_eq_qj]
        exact absurd ((congrArg Fin.val hpi_eq_pj).trans hj).symm hlt.ne
      · exact Fin.ext heq
      · obtain ⟨j, hji, hj⟩ := exists_lt_val_eq_of_isStandardSeq hq (q i : ℕ) i rfl (p i : ℕ) hgt
        have hj_eq : q j = p j := hpre j hji
        have hpi_eq_qj : p i = q j := Fin.ext hj.symm
        have hqj_eq : φ (q j) = φ (q i) := by
          have h1 : φ (q j) = p j := by
            simpa [Pi.smul_apply, Equiv.Perm.smul_def] using congrFun hφ j
          have h2 : φ (q i) = p i := by
            simpa [Pi.smul_apply, Equiv.Perm.smul_def] using congrFun hφ i
          rw [h1, h2, ← hj_eq, hpi_eq_qj]
        have hqij : q j = q i := φ.injective hqj_eq
        exact absurd (hj.symm.trans (congrArg Fin.val hqij)) hgt.ne
  exact hstrong i.1 i rfl

/-- Every sequence pattern `t : SeqPattern n ℓ` contains a unique standard sequence. -/
theorem existsUnique_isStandardSeq_of_seqPattern {n ℓ : ℕ} (t : SeqPattern n ℓ) :
    ∃! q : Fin n → Fin ℓ, toSeqPattern q = t ∧ IsStandardSeq q := by
  obtain ⟨r, rfl⟩ := surjective_toSeqPattern n ℓ t
  obtain ⟨φ, hφ⟩ := exists_perm_smul_isStandardSeq r
  refine ⟨φ • r, ⟨toSeqPattern_smul φ r, hφ⟩, ?_⟩
  rintro p ⟨hp_pat, hp_std⟩
  obtain ⟨ψ, hψ⟩ := toSeqPattern_eq_iff.1 (hp_pat.trans (toSeqPattern_smul φ r).symm)
  exact eq_of_isStandardSeq_of_perm_smul hp_std hφ hψ

/-- Explicit bijection between length-`n` level-`ℓ` sequence patterns and length-`n` level-`ℓ`
standard sequences. -/
def seqPatternEquivStandardSeq (n ℓ : ℕ) :
    SeqPattern n ℓ ≃ {q : Fin n → Fin ℓ // IsStandardSeq q} where
  toFun := Quotient.lift
    (fun q ↦ ⟨standardSeqOfFinpartition (kernelFinpartition q) (card_parts_kernelFinpartition_le q),
      isStandardSeq_standardSeqOfFinpartition _ _⟩)
    (fun q p hqp ↦ by
      have hpat : toSeqPattern q = toSeqPattern p :=
        Quotient.sound (s := MulAction.orbitRel (Equiv.Perm (Fin ℓ)) (Fin n → Fin ℓ)) hqp
      have hker : kernelFinpartition q = kernelFinpartition p :=
        (toSeqPattern_eq_iff_kernelFinpartition_eq q p).1 hpat
      congr 2)
  invFun q := toSeqPattern q.1
  left_inv t := by
    obtain ⟨q, rfl⟩ := surjective_toSeqPattern n ℓ t
    change toSeqPattern (standardSeqOfFinpartition (kernelFinpartition q)
      (card_parts_kernelFinpartition_le q)) = toSeqPattern q
    rw [toSeqPattern_eq_iff_kernelFinpartition_eq, kernelFinpartition_standardSeqOfFinpartition]
  right_inv q := by
    rcases q with ⟨q, hq⟩
    apply Subtype.ext
    change standardSeqOfFinpartition (kernelFinpartition q)
      (card_parts_kernelFinpartition_le q) = q
    have hker : kernelFinpartition
        (standardSeqOfFinpartition (kernelFinpartition q) (card_parts_kernelFinpartition_le q)) =
        kernelFinpartition q := kernelFinpartition_standardSeqOfFinpartition _ _
    obtain ⟨φ, hφ⟩ := toSeqPattern_eq_iff.1
      ((toSeqPattern_eq_iff_kernelFinpartition_eq _ q).2 hker)
    exact eq_of_isStandardSeq_of_perm_smul (isStandardSeq_standardSeqOfFinpartition _ _) hq hφ

/-- Unfolding of the inverse map of `seqPatternEquivStandardSeq`. -/
@[simp]
theorem seqPatternEquivStandardSeq_symm_apply (n ℓ : ℕ)
    (q : {q : Fin n → Fin ℓ // IsStandardSeq q}) :
    (seqPatternEquivStandardSeq n ℓ).symm q = toSeqPattern q.1 :=
  rfl

/-- Applying `seqPatternEquivStandardSeq` to `toSeqPattern q` for a standard sequence `q` returns
`q`. -/
theorem seqPatternEquivStandardSeq_apply_of_isStandardSeq {n ℓ : ℕ} {q : Fin n → Fin ℓ}
    (hq : IsStandardSeq q) :
    (seqPatternEquivStandardSeq n ℓ (toSeqPattern q)).1 = q := by
  have h := congrArg Subtype.val ((seqPatternEquivStandardSeq n ℓ).right_inv ⟨q, hq⟩)
  simpa [seqPatternEquivStandardSeq_symm_apply] using h

/-- The number of length-`n` level-`ℓ` sequence patterns equals the number of standard sequences
$|Q^*_{n,\ell}|$. -/
theorem card_seqPattern_eq_card_standardSeqFinset (n ℓ : ℕ) :
    Fintype.card (SeqPattern n ℓ) = (standardSeqFinset n ℓ).card := by
  rw [Fintype.card_congr (seqPatternEquivStandardSeq n ℓ), Fintype.card_subtype]
  rfl

/-- Explicit bijection between length-`n` level-`ℓ` sequence patterns and finite set partitions of
`Finset.univ : Finset (Fin n)` with at most `ℓ` parts. -/
def seqPatternEquivBoundedFinpartition (n ℓ : ℕ) :
    SeqPattern n ℓ ≃ {P : Finpartition (Finset.univ : Finset (Fin n)) // #P.parts ≤ ℓ} where
  toFun := Quotient.lift (fun q ↦ ⟨kernelFinpartition q, card_parts_kernelFinpartition_le q⟩)
    (fun q p hqp ↦ by
      have hpat : toSeqPattern q = toSeqPattern p :=
        Quotient.sound (s := MulAction.orbitRel (Equiv.Perm (Fin ℓ)) (Fin n → Fin ℓ)) hqp
      exact Subtype.ext ((toSeqPattern_eq_iff_kernelFinpartition_eq q p).1 hpat))
  invFun P := toSeqPattern (standardSeqOfFinpartition P.1 P.2)
  left_inv t := by
    obtain ⟨q, rfl⟩ := surjective_toSeqPattern n ℓ t
    change toSeqPattern (standardSeqOfFinpartition (kernelFinpartition q)
      (card_parts_kernelFinpartition_le q)) = toSeqPattern q
    rw [toSeqPattern_eq_iff_kernelFinpartition_eq, kernelFinpartition_standardSeqOfFinpartition]
  right_inv P := by
    rcases P with ⟨P, hP⟩
    exact Subtype.ext (kernelFinpartition_standardSeqOfFinpartition P hP)

/-- Evaluating `seqPatternEquivBoundedFinpartition` on a generated pattern `toSeqPattern q`. -/
@[simp]
theorem seqPatternEquivBoundedFinpartition_apply_toSeqPattern {n ℓ : ℕ} (q : Fin n → Fin ℓ) :
    (seqPatternEquivBoundedFinpartition n ℓ (toSeqPattern q)).1 = kernelFinpartition q :=
  rfl

/-- Evaluating the inverse map of `seqPatternEquivBoundedFinpartition`. -/
@[simp]
theorem seqPatternEquivBoundedFinpartition_symm_apply (n ℓ : ℕ)
    (P : {P : Finpartition (Finset.univ : Finset (Fin n)) // #P.parts ≤ ℓ}) :
    (seqPatternEquivBoundedFinpartition n ℓ).symm P =
      toSeqPattern (standardSeqOfFinpartition P.1 P.2) :=
  rfl

/-- The number of length-`n` level-`ℓ` sequence patterns equals the number of partitions of an
`n`-element set into at most `ℓ` parts. -/
theorem card_seqPattern_eq_card_boundedFinpartition (n ℓ : ℕ) :
    Fintype.card (SeqPattern n ℓ) =
      #{P : Finpartition (Finset.univ : Finset (Fin n)) | #P.parts ≤ ℓ} := by
  rw [Fintype.card_congr (seqPatternEquivBoundedFinpartition n ℓ), Fintype.card_subtype]

/-- The number of length-`n` level-`ℓ` sequence patterns equals
$\sum_{m=0}^{\ell} \genfrac{\{}{\}}{0pt}{}{n}{m}$. -/
theorem card_seqPattern_eq_sum_stirlingSecond (n ℓ : ℕ) :
    Fintype.card (SeqPattern n ℓ) = ∑ m ∈ Finset.range (ℓ + 1), n.stirlingSecond m := by
  rw [card_seqPattern_eq_card_boundedFinpartition]
  have hmaps : ∀ P ∈ ({P : Finpartition (Finset.univ : Finset (Fin n)) | #P.parts ≤ ℓ} :
      Finset _), #P.parts ∈ Finset.range (ℓ + 1) := fun P hP ↦
    Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.mem_filter.1 hP).2)
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmℓ : m ≤ ℓ := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
  have hfilt :
      (({P : Finpartition (Finset.univ : Finset (Fin n)) | #P.parts ≤ ℓ} : Finset _).filter
          fun P ↦ #P.parts = m) =
        ({P : Finpartition (Finset.univ : Finset (Fin n)) | #P.parts = m} : Finset _) := by
    ext P
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hmℓ, h⟩⟩
  rw [hfilt, Finpartition.card_filter_card_parts_eq, Finset.card_univ, Fintype.card_fin]

/-- For `1 ≤ n`, the number of length-`n` level-`ℓ` sequence patterns equals
$\sum_{m=1}^{\ell} \genfrac{\{}{\}}{0pt}{}{n}{m}$. -/
theorem card_seqPattern_eq_sum_Icc_stirlingSecond {n : ℕ} (hn : 1 ≤ n) (ℓ : ℕ) :
    Fintype.card (SeqPattern n ℓ) = ∑ m ∈ Finset.Icc 1 ℓ, n.stirlingSecond m := by
  rw [card_seqPattern_eq_sum_stirlingSecond]
  have hrange : Finset.range (ℓ + 1) = insert 0 (Finset.Icc 1 ℓ) := by
    ext m
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have h0_notMem : (0 : ℕ) ∉ Finset.Icc 1 ℓ := by simp
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [hrange, Finset.sum_insert h0_notMem, Nat.stirlingSecond_succ_zero, zero_add]

/-- For `1 ≤ n`, the number of standard sequences $|Q^*_{n,\ell}|$ equals
$\sum_{m=1}^{\ell} \genfrac{\{}{\}}{0pt}{}{n}{m}$. -/
theorem card_standardSeqFinset_eq_sum_Icc_stirlingSecond {n : ℕ} (hn : 1 ≤ n) (ℓ : ℕ) :
    (standardSeqFinset n ℓ).card = ∑ m ∈ Finset.Icc 1 ℓ, n.stirlingSecond m :=
  (card_seqPattern_eq_card_standardSeqFinset n ℓ).symm.trans
    (card_seqPattern_eq_sum_Icc_stirlingSecond hn ℓ)

/-- When `n ≤ ℓ`, length-`n` level-`ℓ` sequence patterns are in explicit bijection with all
finite set partitions of `Finset.univ : Finset (Fin n)`. -/
def seqPatternEquivFinpartition {n ℓ : ℕ} (hnℓ : n ≤ ℓ) :
    SeqPattern n ℓ ≃ Finpartition (Finset.univ : Finset (Fin n)) :=
  (seqPatternEquivBoundedFinpartition n ℓ).trans
    { toFun := Subtype.val
      invFun := fun P ↦ ⟨P, P.card_parts_le_card.trans
        ((Finset.card_univ.trans (Fintype.card_fin n)).le.trans hnℓ)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Evaluating `seqPatternEquivFinpartition` on a generated pattern `toSeqPattern q`. -/
@[simp]
theorem seqPatternEquivFinpartition_apply_toSeqPattern {n ℓ : ℕ} (hnℓ : n ≤ ℓ)
    (q : Fin n → Fin ℓ) :
    seqPatternEquivFinpartition hnℓ (toSeqPattern q) = kernelFinpartition q :=
  rfl

/-- Evaluating the inverse map of `seqPatternEquivFinpartition`. -/
@[simp]
theorem seqPatternEquivFinpartition_symm_apply {n ℓ : ℕ} (hnℓ : n ≤ ℓ)
    (P : Finpartition (Finset.univ : Finset (Fin n))) :
    (seqPatternEquivFinpartition hnℓ).symm P =
      toSeqPattern (standardSeqOfFinpartition P
        (P.card_parts_le_card.trans
          ((Finset.card_univ.trans (Fintype.card_fin n)).le.trans hnℓ))) :=
  rfl

/-- When `n ≤ ℓ`, the number of length-`n` level-`ℓ` sequence patterns equals the Bell number
`n.bell`. -/
theorem card_seqPattern_eq_bell {n ℓ : ℕ} (hnℓ : n ≤ ℓ) :
    Fintype.card (SeqPattern n ℓ) = n.bell := by
  rw [Fintype.card_congr (seqPatternEquivFinpartition hnℓ), Finpartition.card_finpartition,
    Finset.card_univ, Fintype.card_fin]

/-- The number of length-`n` level-`n` sequence patterns (rhyme schemes for an `n`-line stanza)
equals the Bell number `n.bell`. -/
theorem card_seqPattern_self (n : ℕ) : Fintype.card (SeqPattern n n) = n.bell :=
  card_seqPattern_eq_bell le_rfl

/-- When `ℓ < n`, every length-`n` level-`ℓ` sequence repeats at least one symbol at two distinct
positions. -/
theorem exists_ne_apply_eq_of_lt {n ℓ : ℕ} (h : ℓ < n) (q : Fin n → Fin ℓ) :
    ∃ i j : Fin n, i ≠ j ∧ q i = q j :=
  Fintype.exists_ne_map_eq_of_card_lt q (by simpa using h)

end Papers.arxiv_2204_01808
