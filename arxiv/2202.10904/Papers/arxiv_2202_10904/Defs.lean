module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asaf Levin, "The near exact bin covering
   problem", arXiv:2202.10904, https://arxiv.org/abs/2202.10904, DOI:
   https://doi.org/10.1007/s00453-024-01224-5. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Order.Partition.Finpartition
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Order.Partition.Finpartition

/-!
# Core Definitions for the Near Exact Bin Covering Problem (`arXiv:2202.10904v1`)

Defines the Near Exact Bin Covering problem ($\mathrm{NEBC}$), Maximum Exact Partition
($\mathrm{MEP}$), classical Bin Covering, optimal objective values on `Finpartition`, the
lossless reduction from unit-size items ($s_j \le 1$) to strictly sub-unit items ($s_j < 1$),
the equivalence between $\Delta\text{-}\mathrm{NEBC}$ for $\Delta \ge 1$ and Bin Covering, the
AFPTAS discretization parameter $\delta = 1 / \lceil 4 / \Delta \rceil$, the huge-item class
partition $\mathcal{H}_\psi$, and `Finpartition` coloring/splitting/combination helpers.

## Main declarations

- `IsValidSizes`, `IsStrictUnitSizes`, `binSize`, `IsNearExactBin`, `IsExactBin`,
  `IsGoodBinI1`, `IsGoodBinI2`, `IsBinCoveringBin`: problem validity and bin predicates.
- `partitionReward`, `nebcReward`, `mepReward`, `binCoveringReward`, `nebcOpt`,
  `binCoveringOpt`: objective functionals and optimal values.
- `nebcOpt_eq_binCoveringOpt_of_one_le`, `nebcOpt_eq_unitCard_add_strictOpt`:
  $\Delta \ge 1$ equivalence to bin covering and lossless size-1 reduction.
- `invDeltaNat`, `afptasDelta`, `isHuge`, `hugeClassCount`, `hugeClassIdx`,
  `hugeClassFinset`: AFPTAS scaling parameter $\delta$ and huge-item classes $\mathcal{H}_\psi$.
- `partitionOfColoring`, `splitBinsToSingletons`, `combineSubpartitions`:
  canonical `Finpartition` repacking combinators.

## Source correspondence

- `GRBC_arxiv.tex` (`arXiv:2202.10904v1`):
  Section 1 (problem definitions and bin covering equivalence), Section 3.1 (AFPTAS parameter
  $\delta$ and huge-item classification $\mathcal{H}_\psi$).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2202_10904

section ProblemDefs

/-- An item-size vector `s : Fin n → ℝ` is valid for $\mathrm{NEBC}$ if every item has size in
`(0, 1]`. -/
def IsValidSizes {n : ℕ} (s : Fin n → ℝ) : Prop :=
  ∀ j : Fin n, 0 < s j ∧ s j ≤ 1

/-- Definitional unfolding of `IsValidSizes`. -/
theorem isValidSizes_def {n : ℕ} (s : Fin n → ℝ) :
    IsValidSizes s = (∀ j : Fin n, 0 < s j ∧ s j ≤ 1) := by rfl

/-- Equivalence characterization of `IsValidSizes`. -/
@[simp]
theorem isValidSizes_iff {n : ℕ} {s : Fin n → ℝ} :
    IsValidSizes s ↔ ∀ j : Fin n, 0 < s j ∧ s j ≤ 1 := Iff.rfl

/-- An item-size vector `s : Fin n → ℝ` has strictly sub-unit sizes if every item has size in
`(0, 1)`. -/
def IsStrictUnitSizes {n : ℕ} (s : Fin n → ℝ) : Prop :=
  ∀ j : Fin n, 0 < s j ∧ s j < 1

/-- Definitional unfolding of `IsStrictUnitSizes`. -/
theorem isStrictUnitSizes_def {n : ℕ} (s : Fin n → ℝ) :
    IsStrictUnitSizes s = (∀ j : Fin n, 0 < s j ∧ s j < 1) := by rfl

/-- Equivalence characterization of `IsStrictUnitSizes`. -/
@[simp]
theorem isStrictUnitSizes_iff {n : ℕ} {s : Fin n → ℝ} :
    IsStrictUnitSizes s ↔ ∀ j : Fin n, 0 < s j ∧ s j < 1 := Iff.rfl

/-- Strictly sub-unit item sizes are valid item sizes. -/
theorem IsStrictUnitSizes.isValidSizes {n : ℕ} {s : Fin n → ℝ}
    (hs : IsStrictUnitSizes s) : IsValidSizes s :=
  fun j ↦ ⟨(hs j).1, (hs j).2.le⟩

/-- Total size of items packed in bin `B : Finset (Fin n)`. -/
def binSize {n : ℕ} (s : Fin n → ℝ) (B : Finset (Fin n)) : ℝ :=
  ∑ j ∈ B, s j

/-- Definitional unfolding of `binSize`. -/
theorem binSize_def {n : ℕ} (s : Fin n → ℝ) (B : Finset (Fin n)) :
    binSize s B = ∑ j ∈ B, s j := by rfl

@[simp]
theorem binSize_empty {n : ℕ} (s : Fin n → ℝ) : binSize s ∅ = 0 := by
  simp [binSize_def]

@[simp]
theorem binSize_singleton {n : ℕ} (s : Fin n → ℝ) (j : Fin n) : binSize s {j} = s j := by
  simp [binSize_def]

/-- Total size of `insert a B` when `a ∉ B`. -/
theorem binSize_insert {n : ℕ} (s : Fin n → ℝ) {a : Fin n} {B : Finset (Fin n)} (ha : a ∉ B) :
    binSize s (insert a B) = s a + binSize s B := by
  simp [binSize_def, Finset.sum_insert ha]

/-- Total size of `B.erase a` when `a ∈ B`. -/
theorem binSize_erase {n : ℕ} (s : Fin n → ℝ) {a : Fin n} {B : Finset (Fin n)} (ha : a ∈ B) :
    binSize s (B.erase a) = binSize s B - s a := by
  rw [binSize_def, binSize_def, ← Finset.add_sum_erase B s ha]
  ring

/-- Total size of the disjoint union `B₁ ∪ B₂`. -/
theorem binSize_union_disjoint {n : ℕ} (s : Fin n → ℝ) {B₁ B₂ : Finset (Fin n)}
    (hd : Disjoint B₁ B₂) :
    binSize s (B₁ ∪ B₂) = binSize s B₁ + binSize s B₂ := by
  simp [binSize_def, Finset.sum_union hd]

/-- Total size of a bin with nonnegative item sizes is nonnegative. -/
theorem binSize_nonneg {n : ℕ} {s : Fin n → ℝ} (hs : ∀ j, 0 ≤ s j) (B : Finset (Fin n)) :
    0 ≤ binSize s B :=
  Finset.sum_nonneg fun j _ ↦ hs j

/-- Monotonicity of `binSize` under subset inclusion for nonnegative item sizes. -/
theorem binSize_mono {n : ℕ} {s : Fin n → ℝ} (hs : ∀ j, 0 ≤ s j) {B₁ B₂ : Finset (Fin n)}
    (h : B₁ ⊆ B₂) :
    binSize s B₁ ≤ binSize s B₂ := by
  simp only [binSize_def]
  exact Finset.sum_le_sum_of_subset_of_nonneg h fun j _ _ ↦ hs j

/-- A bin `B` is near-exact covered for parameter `Δ` if `1 ≤ binSize s B < 1 + Δ`. -/
def IsNearExactBin {n : ℕ} (Δ : ℝ) (s : Fin n → ℝ) (B : Finset (Fin n)) : Prop :=
  1 ≤ binSize s B ∧ binSize s B < 1 + Δ

theorem isNearExactBin_def {n : ℕ} (Δ : ℝ) (s : Fin n → ℝ) (B : Finset (Fin n)) :
    IsNearExactBin Δ s B = (1 ≤ binSize s B ∧ binSize s B < 1 + Δ) := by rfl

@[simp]
theorem isNearExactBin_iff {n : ℕ} {Δ : ℝ} {s : Fin n → ℝ} {B : Finset (Fin n)} :
    IsNearExactBin Δ s B ↔ 1 ≤ binSize s B ∧ binSize s B < 1 + Δ := Iff.rfl

/-- A bin `B` is exact covered (for $\mathrm{MEP}$, $\Delta = 0$) if `binSize s B = 1`. -/
def IsExactBin {n : ℕ} (s : Fin n → ℝ) (B : Finset (Fin n)) : Prop :=
  binSize s B = 1

theorem isExactBin_def {n : ℕ} (s : Fin n → ℝ) (B : Finset (Fin n)) :
    IsExactBin s B = (binSize s B = 1) := by rfl

@[simp]
theorem isExactBin_iff {n : ℕ} {s : Fin n → ℝ} {B : Finset (Fin n)} :
    IsExactBin s B ↔ binSize s B = 1 := Iff.rfl

/-- A bin `B` is good for subproblem $I_1$ if `1 + δ ≤ binSize s B < 1 + Δ`. -/
def IsGoodBinI1 {n : ℕ} (Δ δ : ℝ) (s : Fin n → ℝ) (B : Finset (Fin n)) : Prop :=
  1 + δ ≤ binSize s B ∧ binSize s B < 1 + Δ

theorem isGoodBinI1_def {n : ℕ} (Δ δ : ℝ) (s : Fin n → ℝ) (B : Finset (Fin n)) :
    IsGoodBinI1 Δ δ s B = (1 + δ ≤ binSize s B ∧ binSize s B < 1 + Δ) := by rfl

@[simp]
theorem isGoodBinI1_iff {n : ℕ} {Δ δ : ℝ} {s : Fin n → ℝ} {B : Finset (Fin n)} :
    IsGoodBinI1 Δ δ s B ↔ 1 + δ ≤ binSize s B ∧ binSize s B < 1 + Δ := Iff.rfl

/-- A bin `B` is good for subproblem $I_2$ if `1 ≤ binSize s B < 1 + 3 * δ`. -/
def IsGoodBinI2 {n : ℕ} (δ : ℝ) (s : Fin n → ℝ) (B : Finset (Fin n)) : Prop :=
  1 ≤ binSize s B ∧ binSize s B < 1 + 3 * δ

theorem isGoodBinI2_def {n : ℕ} (δ : ℝ) (s : Fin n → ℝ) (B : Finset (Fin n)) :
    IsGoodBinI2 δ s B = (1 ≤ binSize s B ∧ binSize s B < 1 + 3 * δ) := by rfl

@[simp]
theorem isGoodBinI2_iff {n : ℕ} {δ : ℝ} {s : Fin n → ℝ} {B : Finset (Fin n)} :
    IsGoodBinI2 δ s B ↔ 1 ≤ binSize s B ∧ binSize s B < 1 + 3 * δ := Iff.rfl

/-- A bin `B` is covered for classical Bin Covering if `1 ≤ binSize s B`. -/
def IsBinCoveringBin {n : ℕ} (s : Fin n → ℝ) (B : Finset (Fin n)) : Prop :=
  1 ≤ binSize s B

theorem isBinCoveringBin_def {n : ℕ} (s : Fin n → ℝ) (B : Finset (Fin n)) :
    IsBinCoveringBin s B = (1 ≤ binSize s B) := by rfl

@[simp]
theorem isBinCoveringBin_iff {n : ℕ} {s : Fin n → ℝ} {B : Finset (Fin n)} :
    IsBinCoveringBin s B ↔ 1 ≤ binSize s B := Iff.rfl

/-- A good bin for $I_1$ (with `0 ≤ δ`) is near-exact covered. -/
theorem IsGoodBinI1.isNearExactBin {n : ℕ} {Δ δ : ℝ} {s : Fin n → ℝ} {B : Finset (Fin n)}
    (hδ : 0 ≤ δ) (h : IsGoodBinI1 Δ δ s B) : IsNearExactBin Δ s B :=
  ⟨by linarith [h.1], h.2⟩

/-- A good bin for $I_2$ (with `3 * δ ≤ Δ`) is near-exact covered. -/
theorem IsGoodBinI2.isNearExactBin {n : ℕ} {Δ δ : ℝ} {s : Fin n → ℝ} {B : Finset (Fin n)}
    (hδ : 3 * δ ≤ Δ) (h : IsGoodBinI2 δ s B) : IsNearExactBin Δ s B :=
  ⟨h.1, by linarith [h.2]⟩

/-- Every near-exact covered bin is bin-covering covered. -/
theorem IsNearExactBin.isBinCoveringBin {n : ℕ} {Δ : ℝ} {s : Fin n → ℝ} {B : Finset (Fin n)}
    (h : IsNearExactBin Δ s B) : IsBinCoveringBin s B :=
  h.1

/-- Number of bins in `P : Finpartition (Finset.univ : Finset (Fin n))` satisfying `pred`. -/
noncomputable def partitionReward {n : ℕ} (pred : Finset (Fin n) → Prop)
    (P : Finpartition (Finset.univ : Finset (Fin n))) : ℕ := by
  classical
  exact (P.parts.filter (fun B ↦ pred B)).card

theorem partitionReward_def {n : ℕ} (pred : Finset (Fin n) → Prop)
    (P : Finpartition (Finset.univ : Finset (Fin n))) :
    partitionReward pred P =
      @Finset.card (Finset (Fin n))
        (@Finset.filter (Finset (Fin n)) pred (Classical.decPred pred) P.parts) := by
  rfl

/-- Characterization of `partitionReward` as a `0/1` sum over `P.parts`. -/
theorem partitionReward_eq_sum {n : ℕ} (pred : Finset (Fin n) → Prop) [DecidablePred pred]
    (P : Finpartition (Finset.univ : Finset (Fin n))) :
    partitionReward pred P = ∑ B ∈ P.parts, if pred B then 1 else 0 := by
  classical
  have hfilt : @Finset.filter (Finset (Fin n)) pred (Classical.decPred pred) P.parts =
      P.parts.filter pred := by ext; simp
  rw [partitionReward_def, hfilt, Finset.card_filter]

/-- `partitionReward` is monotone under predicate implication on `P.parts`. -/
theorem partitionReward_mono {n : ℕ} {p₁ p₂ : Finset (Fin n) → Prop}
    (P : Finpartition (Finset.univ : Finset (Fin n)))
    (h : ∀ B ∈ P.parts, p₁ B → p₂ B) :
    partitionReward p₁ P ≤ partitionReward p₂ P := by
  classical
  rw [partitionReward_eq_sum, partitionReward_eq_sum]
  refine Finset.sum_le_sum fun B hB ↦ ?_
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (h B hB h1) h2
  · exact Nat.zero_le 1
  · exact le_rfl

/-- `partitionReward` is bounded above by the number of parts in `P`. -/
theorem partitionReward_le_parts_card {n : ℕ} (pred : Finset (Fin n) → Prop)
    (P : Finpartition (Finset.univ : Finset (Fin n))) :
    partitionReward pred P ≤ P.parts.card := by
  classical
  simpa only [partitionReward_def] using Finset.card_filter_le P.parts pred

/-- Every `Finpartition` of `Finset.univ : Finset (Fin n)` has at most `n` parts. -/
theorem parts_card_le {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin n))) :
    P.parts.card ≤ n := by
  have hsum : ∑ B : P.parts, B.1.card = n := by
    have h := Finpartition.sum_card_subtype (R := ℕ) P
    simpa [Finset.card_univ, Fintype.card_fin] using h
  calc P.parts.card
      = ∑ _B : P.parts, 1 := by simp
    _ ≤ ∑ B : P.parts, B.1.card := Finset.sum_le_sum fun B _ ↦
        Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr (P.ne_bot B.2))
    _ = n := hsum

/-- `partitionReward` is bounded above by `n`. -/
theorem partitionReward_le {n : ℕ} (pred : Finset (Fin n) → Prop)
    (P : Finpartition (Finset.univ : Finset (Fin n))) :
    partitionReward pred P ≤ n :=
  (partitionReward_le_parts_card pred P).trans (parts_card_le P)

/-- Reward of a partition `P` for $\Delta$-$\mathrm{NEBC}$. -/
noncomputable def nebcReward {n : ℕ} (Δ : ℝ) (s : Fin n → ℝ)
    (P : Finpartition (Finset.univ : Finset (Fin n))) : ℕ :=
  partitionReward (IsNearExactBin Δ s) P

theorem nebcReward_def {n : ℕ} (Δ : ℝ) (s : Fin n → ℝ)
    (P : Finpartition (Finset.univ : Finset (Fin n))) :
    nebcReward Δ s P = partitionReward (IsNearExactBin Δ s) P := by rfl

/-- Reward of a partition `P` for $\mathrm{MEP}$ ($\Delta = 0$). -/
noncomputable def mepReward {n : ℕ} (s : Fin n → ℝ)
    (P : Finpartition (Finset.univ : Finset (Fin n))) : ℕ :=
  partitionReward (IsExactBin s) P

theorem mepReward_def {n : ℕ} (s : Fin n → ℝ)
    (P : Finpartition (Finset.univ : Finset (Fin n))) :
    mepReward s P = partitionReward (IsExactBin s) P := by rfl

/-- Reward of a partition `P` for classical Bin Covering. -/
noncomputable def binCoveringReward {n : ℕ} (s : Fin n → ℝ)
    (P : Finpartition (Finset.univ : Finset (Fin n))) : ℕ :=
  partitionReward (IsBinCoveringBin s) P

theorem binCoveringReward_def {n : ℕ} (s : Fin n → ℝ)
    (P : Finpartition (Finset.univ : Finset (Fin n))) :
    binCoveringReward s P = partitionReward (IsBinCoveringBin s) P := by rfl

/-- Optimal $\Delta$-$\mathrm{NEBC}$ value on item sizes `s`. -/
noncomputable def nebcOpt {n : ℕ} (Δ : ℝ) (s : Fin n → ℝ) : ℕ :=
  Finset.univ.sup (nebcReward Δ s)

theorem nebcOpt_def {n : ℕ} (Δ : ℝ) (s : Fin n → ℝ) :
    nebcOpt Δ s = Finset.univ.sup (nebcReward Δ s) := by rfl

/-- Optimal classical Bin Covering value on item sizes `s`. -/
noncomputable def binCoveringOpt {n : ℕ} (s : Fin n → ℝ) : ℕ :=
  Finset.univ.sup (binCoveringReward s)

theorem binCoveringOpt_def {n : ℕ} (s : Fin n → ℝ) :
    binCoveringOpt s = Finset.univ.sup (binCoveringReward s) := by rfl

theorem nebcReward_le_nebcOpt {n : ℕ} (Δ : ℝ) (s : Fin n → ℝ)
    (P : Finpartition (Finset.univ : Finset (Fin n))) :
    nebcReward Δ s P ≤ nebcOpt Δ s :=
  Finset.le_sup (Finset.mem_univ P)

theorem binCoveringReward_le_binCoveringOpt {n : ℕ} (s : Fin n → ℝ)
    (P : Finpartition (Finset.univ : Finset (Fin n))) :
    binCoveringReward s P ≤ binCoveringOpt s :=
  Finset.le_sup (Finset.mem_univ P)

theorem exists_optimal_nebc {n : ℕ} (Δ : ℝ) (s : Fin n → ℝ) :
    ∃ P : Finpartition (Finset.univ : Finset (Fin n)), nebcReward Δ s P = nebcOpt Δ s := by
  obtain ⟨P, _, hP⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset
    (Finpartition (Finset.univ : Finset (Fin n)))) Finset.univ_nonempty (nebcReward Δ s)
  exact ⟨P, hP.symm⟩

theorem exists_optimal_binCovering {n : ℕ} (s : Fin n → ℝ) :
    ∃ P : Finpartition (Finset.univ : Finset (Fin n)),
      binCoveringReward s P = binCoveringOpt s := by
  obtain ⟨P, _, hP⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset
    (Finpartition (Finset.univ : Finset (Fin n)))) Finset.univ_nonempty (binCoveringReward s)
  exact ⟨P, hP.symm⟩

theorem nebcOpt_le {n : ℕ} (Δ : ℝ) (s : Fin n → ℝ) : nebcOpt Δ s ≤ n :=
  Finset.sup_le fun P _ ↦ partitionReward_le (IsNearExactBin Δ s) P

theorem nebcOpt_mono_delta {n : ℕ} {Δ₁ Δ₂ : ℝ} (hΔ : Δ₁ ≤ Δ₂) (s : Fin n → ℝ) :
    nebcOpt Δ₁ s ≤ nebcOpt Δ₂ s := by
  refine Finset.sup_le fun P _ ↦ ?_
  refine (partitionReward_mono P fun B _ hB ↦ ?_).trans (nebcReward_le_nebcOpt Δ₂ s P)
  exact ⟨hB.1, by linarith [hB.2]⟩

end ProblemDefs

section PartitionColoring

/-- Partition of `Finset.univ : Finset (Fin n)` induced by the nonempty fibers of a coloring
`c : Fin n → κ`. -/
noncomputable def partitionOfColoring {n : ℕ} {κ : Type*} (c : Fin n → κ) :
    Finpartition (Finset.univ : Finset (Fin n)) := by
  classical
  exact Finpartition.ofSetoid (Setoid.ker c)

/-- Characterization of parts of `partitionOfColoring c` as nonempty color fibers. -/
theorem mem_parts_partitionOfColoring_iff {n : ℕ} {κ : Type*} (c : Fin n → κ)
    (B : Finset (Fin n)) :
    B ∈ (partitionOfColoring c).parts ↔
      B.Nonempty ∧ ∃ k : κ, ∀ j : Fin n, j ∈ B ↔ c j = k := by
  classical
  dsimp only [partitionOfColoring]
  constructor
  · intro hB
    obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr
      ((Finpartition.ofSetoid (Setoid.ker c)).ne_bot hB)
    have hpart : B = (Finpartition.ofSetoid (Setoid.ker c)).part j :=
      ((Finpartition.ofSetoid (Setoid.ker c)).part_eq_of_mem hB hj).symm
    refine ⟨⟨j, hj⟩, c j, fun i ↦ ?_⟩
    rw [hpart, Finpartition.mem_part_ofSetoid_iff_rel]
    simp [Setoid.ker_def, eq_comm]
  · rintro ⟨⟨j, hj⟩, k, hk⟩
    have hcj : c j = k := (hk j).mp hj
    have hpart_mem : (Finpartition.ofSetoid (Setoid.ker c)).part j ∈
        (Finpartition.ofSetoid (Setoid.ker c)).parts :=
      (Finpartition.ofSetoid (Setoid.ker c)).part_mem.mpr (Finset.mem_univ j)
    have heq : B = (Finpartition.ofSetoid (Setoid.ker c)).part j := by
      ext i
      rw [hk i, Finpartition.mem_part_ofSetoid_iff_rel]
      simp [Setoid.ker_def, hcj, eq_comm]
    rwa [heq]

/-- Distinct nonempty color classes of `c : Fin n → κ` belong to `(partitionOfColoring c).parts`.
-/
theorem filter_fiber_mem_partitionOfColoring {n : ℕ} {κ : Type*} [DecidableEq κ]
    (c : Fin n → κ) (k : κ) (hne : (Finset.univ.filter (fun j ↦ c j = k)).Nonempty) :
    Finset.univ.filter (fun j ↦ c j = k) ∈ (partitionOfColoring c).parts := by
  rw [mem_parts_partitionOfColoring_iff]
  exact ⟨hne, k, fun j ↦ by simp⟩

/-- Split non-kept bins of `P` into singleton bins `{j}`, leaving every kept bin `B ∈ P.parts`
intact. -/
noncomputable def splitBinsToSingletons {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin n))) (keep : Finset (Fin n) → Prop) :
    Finpartition (Finset.univ : Finset (Fin n)) := by
  classical
  exact partitionOfColoring fun j : Fin n ↦
    if keep (P.part j) then Sum.inl (P.part j) else Sum.inr j

/-- Every kept bin `B ∈ P.parts` remains a part of `splitBinsToSingletons P keep`. -/
theorem kept_mem_splitBinsToSingletons {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin n))) (keep : Finset (Fin n) → Prop)
    {B : Finset (Fin n)} (hB : B ∈ P.parts) (hk : keep B) :
    B ∈ (splitBinsToSingletons P keep).parts := by
  classical
  dsimp only [splitBinsToSingletons]
  rw [mem_parts_partitionOfColoring_iff]
  refine ⟨Finset.nonempty_iff_ne_empty.mpr (P.ne_bot hB), Sum.inl B, fun j ↦ ?_⟩
  constructor
  · intro hj
    rw [P.part_eq_of_mem hB hj]
    simp [hk]
  · intro h
    by_cases hkp : keep (P.part j)
    · simp only [hkp, ↓reduceIte, Sum.inl.injEq] at h
      rw [← h]
      exact P.mem_part (Finset.mem_univ j)
    · simp [hkp] at h

/-- Every part of `splitBinsToSingletons P keep` is either a kept bin of `P` or a singleton `{j}`
from a non-kept bin. -/
theorem mem_splitBinsToSingletons_cases {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin n))) (keep : Finset (Fin n) → Prop)
    {B' : Finset (Fin n)} (hB' : B' ∈ (splitBinsToSingletons P keep).parts) :
    (B' ∈ P.parts ∧ keep B') ∨ ∃ j : Fin n, ¬ keep (P.part j) ∧ B' = {j} := by
  classical
  dsimp only [splitBinsToSingletons] at hB'
  rw [mem_parts_partitionOfColoring_iff] at hB'
  rcases hB' with ⟨⟨j₀, hj₀⟩, k, hk⟩
  have hcj0 := (hk j₀).mp hj₀
  cases k with
  | inl B =>
    by_cases hkp : keep (P.part j₀)
    · simp only [hkp, ↓reduceIte, Sum.inl.injEq] at hcj0
      have hBeq : B = P.part j₀ := hcj0.symm
      subst hBeq
      have hmem : P.part j₀ ∈ P.parts := P.part_mem.mpr (Finset.mem_univ j₀)
      have heq : B' = P.part j₀ := by
        ext j
        rw [hk j]
        constructor
        · intro h
          by_cases hkj : keep (P.part j)
          · simp only [hkj, ↓reduceIte, Sum.inl.injEq] at h
            rw [← h]
            exact P.mem_part (Finset.mem_univ j)
          · simp [hkj] at h
        · intro hj
          rw [P.part_eq_of_mem hmem hj]
          simp [hkp]
      rw [heq]
      exact Or.inl ⟨hmem, hkp⟩
    · simp [hkp] at hcj0
  | inr j₁ =>
    by_cases hkp : keep (P.part j₀)
    · simp [hkp] at hcj0
    · simp only [hkp, ↓reduceIte, Sum.inr.injEq] at hcj0
      subst hcj0
      have heq : B' = {j₀} := by
        ext j
        rw [hk j, Finset.mem_singleton]
        constructor
        · intro h
          by_cases hkj : keep (P.part j)
          · simp [hkj] at h
          · simp only [hkj, ↓reduceIte, Sum.inr.injEq] at h
            exact h
        · rintro rfl
          simp [hkp]
      rw [heq]
      exact Or.inr ⟨j₀, hkp, rfl⟩

/-- Splitting non-kept bins preserves at least the reward of kept bins satisfying `pred`. -/
theorem partitionReward_splitBinsToSingletons_ge {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin n))) (keep pred : Finset (Fin n) → Prop) :
    partitionReward (fun B ↦ pred B ∧ keep B) P ≤
      partitionReward pred (splitBinsToSingletons P keep) := by
  classical
  rw [partitionReward_def, partitionReward_def]
  refine Finset.card_le_card fun B hB ↦ ?_
  simp only [Finset.mem_filter] at hB ⊢
  exact ⟨kept_mem_splitBinsToSingletons P keep hB.1 hB.2.2, hB.2.1⟩

/-- If singleton bins do not satisfy `pred`, splitting non-kept bins preserves exact reward on kept
bins. -/
theorem partitionReward_splitBinsToSingletons_eq {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin n))) (keep pred : Finset (Fin n) → Prop)
    (hsing : ∀ j : Fin n, ¬ pred {j}) :
    partitionReward pred (splitBinsToSingletons P keep) =
      partitionReward (fun B ↦ pred B ∧ keep B) P := by
  classical
  refine le_antisymm ?_ (partitionReward_splitBinsToSingletons_ge P keep pred)
  rw [partitionReward_def, partitionReward_def]
  refine Finset.card_le_card fun B hB ↦ ?_
  simp only [Finset.mem_filter] at hB ⊢
  rcases mem_splitBinsToSingletons_cases P keep hB.1 with ⟨hmem, hk⟩ | ⟨j, _, rfl⟩
  · exact ⟨hmem, hB.2, hk⟩
  · exact absurd hB.2 (hsing j)

/-- Combine two sub-partitions `P₁ : Finpartition U` and `P₂ : Finpartition V` on disjoint item sets
`U, V : Finset (Fin n)` with singleton bins on `(U ∪ V)ᶜ`. -/
noncomputable def combineSubpartitions {n : ℕ} {U V : Finset (Fin n)} (_hdj : Disjoint U V)
    (P₁ : Finpartition U) (P₂ : Finpartition V) :
    Finpartition (Finset.univ : Finset (Fin n)) := by
  classical
  exact partitionOfColoring fun j : Fin n ↦
    if hjU : j ∈ U then Sum.inl (Sum.inl (P₁.part j))
    else if hjV : j ∈ V then Sum.inl (Sum.inr (P₂.part j))
    else Sum.inr j

/-- Every bin of `P₁` appears as a bin in `combineSubpartitions hdj P₁ P₂`. -/
theorem mem_combineSubpartitions_left {n : ℕ} {U V : Finset (Fin n)} (hdj : Disjoint U V)
    (P₁ : Finpartition U) (P₂ : Finpartition V) {B : Finset (Fin n)} (hB : B ∈ P₁.parts) :
    B ∈ (combineSubpartitions hdj P₁ P₂).parts := by
  classical
  unfold combineSubpartitions
  rw [mem_parts_partitionOfColoring_iff]
  refine ⟨Finset.nonempty_iff_ne_empty.mpr (P₁.ne_bot hB), Sum.inl (Sum.inl B), fun j ↦ ?_⟩
  constructor
  · intro hj
    have hjU : j ∈ U := P₁.le hB hj
    rw [dite_eq_left hjU, P₁.part_eq_of_mem hB hj]
  · intro h
    by_cases hjU : j ∈ U
    · rw [dite_eq_left hjU] at h
      rw [← Sum.inl.inj (Sum.inl.inj h)]
      exact P₁.mem_part hjU
    · rw [dite_eq_right hjU] at h
      by_cases hjV : j ∈ V
      · simp [hjV] at h
      · simp [hjV] at h

/-- Every bin of `P₂` appears as a bin in `combineSubpartitions hdj P₁ P₂`. -/
theorem mem_combineSubpartitions_right {n : ℕ} {U V : Finset (Fin n)} (hdj : Disjoint U V)
    (P₁ : Finpartition U) (P₂ : Finpartition V) {B : Finset (Fin n)} (hB : B ∈ P₂.parts) :
    B ∈ (combineSubpartitions hdj P₁ P₂).parts := by
  classical
  unfold combineSubpartitions
  rw [mem_parts_partitionOfColoring_iff]
  refine ⟨Finset.nonempty_iff_ne_empty.mpr (P₂.ne_bot hB), Sum.inl (Sum.inr B), fun j ↦ ?_⟩
  constructor
  · intro hj
    have hjV : j ∈ V := P₂.le hB hj
    have hjU : j ∉ U := Finset.disjoint_right.mp hdj hjV
    rw [dite_eq_right hjU, dite_eq_left hjV, P₂.part_eq_of_mem hB hj]
  · intro h
    by_cases hjU : j ∈ U
    · rw [dite_eq_left hjU] at h; cases h
    · rw [dite_eq_right hjU] at h
      by_cases hjV : j ∈ V
      · rw [dite_eq_left hjV] at h
        rw [← Sum.inr.inj (Sum.inl.inj h)]
        exact P₂.mem_part hjV
      · rw [dite_eq_right hjV] at h; cases h

/-- Every part of `combineSubpartitions hdj P₁ P₂` comes from `P₁`, `P₂`, or is a singleton outside
`U ∪ V`. -/
theorem mem_combineSubpartitions_cases {n : ℕ} {U V : Finset (Fin n)} (hdj : Disjoint U V)
    (P₁ : Finpartition U) (P₂ : Finpartition V) {B : Finset (Fin n)}
    (hB : B ∈ (combineSubpartitions hdj P₁ P₂).parts) :
    B ∈ P₁.parts ∨ B ∈ P₂.parts ∨ ∃ j : Fin n, j ∉ U ∧ j ∉ V ∧ B = {j} := by
  classical
  unfold combineSubpartitions at hB
  rw [mem_parts_partitionOfColoring_iff] at hB
  rcases hB with ⟨⟨j₀, hj₀⟩, k, hk⟩
  have hcj0 := (hk j₀).mp hj₀
  rcases k with (B₁ | B₂) | j₁
  · by_cases hj0U : j₀ ∈ U
    · rw [dite_eq_left hj0U] at hcj0
      have hBeq := (Sum.inl.inj (Sum.inl.inj hcj0)).symm
      subst hBeq
      have hmem := P₁.part_mem.mpr hj0U
      have heq : B = P₁.part j₀ := by
        ext j
        rw [hk j]
        constructor
        · intro h
          by_cases hjU : j ∈ U
          · rw [dite_eq_left hjU] at h
            rw [← Sum.inl.inj (Sum.inl.inj h)]
            exact P₁.mem_part hjU
          · rw [dite_eq_right hjU] at h
            by_cases hjV : j ∈ V <;> simp [hjV] at h
        · intro hj
          have hjU : j ∈ U := P₁.le hmem hj
          rw [dite_eq_left hjU, P₁.part_eq_of_mem hmem hj]
      rw [heq]
      exact Or.inl hmem
    · rw [dite_eq_right hj0U] at hcj0
      by_cases hj0V : j₀ ∈ V <;> simp [hj0V] at hcj0
  · by_cases hj0U : j₀ ∈ U
    · rw [dite_eq_left hj0U] at hcj0; cases hcj0
    · rw [dite_eq_right hj0U] at hcj0
      by_cases hj0V : j₀ ∈ V
      · rw [dite_eq_left hj0V] at hcj0
        have hBeq := (Sum.inr.inj (Sum.inl.inj hcj0)).symm
        subst hBeq
        have hmem := P₂.part_mem.mpr hj0V
        have heq : B = P₂.part j₀ := by
          ext j
          rw [hk j]
          constructor
          · intro h
            by_cases hjU : j ∈ U
            · rw [dite_eq_left hjU] at h; cases h
            · rw [dite_eq_right hjU] at h
              by_cases hjV : j ∈ V
              · rw [dite_eq_left hjV] at h
                rw [← Sum.inr.inj (Sum.inl.inj h)]
                exact P₂.mem_part hjV
              · rw [dite_eq_right hjV] at h; cases h
          · intro hj
            have hjV : j ∈ V := P₂.le hmem hj
            have hjU : j ∉ U := Finset.disjoint_right.mp hdj hjV
            rw [dite_eq_right hjU, dite_eq_left hjV, P₂.part_eq_of_mem hmem hj]
        rw [heq]
        exact Or.inr (Or.inl hmem)
      · rw [dite_eq_right hj0V] at hcj0; cases hcj0
  · by_cases hj0U : j₀ ∈ U
    · rw [dite_eq_left hj0U] at hcj0; cases hcj0
    · rw [dite_eq_right hj0U] at hcj0
      by_cases hj0V : j₀ ∈ V
      · rw [dite_eq_left hj0V] at hcj0; cases hcj0
      · rw [dite_eq_right hj0V] at hcj0
        have hj1 : j₀ = j₁ := Sum.inr.inj hcj0
        subst hj1
        have heq : B = {j₀} := by
          ext j
          rw [hk j, Finset.mem_singleton]
          constructor
          · intro h
            by_cases hjU : j ∈ U
            · rw [dite_eq_left hjU] at h; cases h
            · rw [dite_eq_right hjU] at h
              by_cases hjV : j ∈ V
              · rw [dite_eq_left hjV] at h; cases h
              · rw [dite_eq_right hjV] at h; exact Sum.inr.inj h
          · rintro rfl
            rw [dite_eq_right hj0U, dite_eq_right hj0V]
        rw [heq]
        exact Or.inr (Or.inr ⟨j₀, hj0U, hj0V, rfl⟩)

end PartitionColoring

section EquivalencesAndReductions

/-- For `Δ ≥ 1` and valid item sizes `s j ∈ (0, 1]`, `nebcOpt Δ s = binCoveringOpt s` (in
particular, `Δ = 1` is equivalent to classical Bin Covering, and `Δ > 1` reduces losslessly to
`Δ = 1`). -/
theorem nebcOpt_eq_binCoveringOpt_of_one_le {n : ℕ} {Δ : ℝ} (hΔ : 1 ≤ Δ)
    {s : Fin n → ℝ} (hs : IsValidSizes s) :
    nebcOpt Δ s = binCoveringOpt s := by
  classical
  refine le_antisymm ?_ ?_
  · refine Finset.sup_le fun P _ ↦ ?_
    exact (partitionReward_mono P fun B _ hB ↦ hB.isBinCoveringBin).trans
      (binCoveringReward_le_binCoveringOpt s P)
  · obtain ⟨P, hP⟩ := exists_optimal_binCovering s
    rw [← hP]
    have hsplit : ∀ B : Finset (Fin n), 1 ≤ binSize s B →
        ∃ B₀ ⊆ B, 1 ≤ binSize s B₀ ∧ binSize s B₀ < 2 := by
      intro B hB1
      induction B using Finset.induction_on with
      | empty => simp only [binSize_empty] at hB1; linarith
      | @insert a B' ha ih =>
        by_cases hB'1 : 1 ≤ binSize s B'
        · obtain ⟨B₀, hB0sub, hB0lo, hB0hi⟩ := ih hB'1
          exact ⟨B₀, hB0sub.trans (Finset.subset_insert a B'), hB0lo, hB0hi⟩
        · have hlt : binSize s B' < 1 := lt_of_not_ge hB'1
          refine ⟨insert a B', Finset.Subset.rfl, hB1, ?_⟩
          rw [binSize_insert s ha]
          linarith [(hs a).2]
    let pickSub : Finset (Fin n) → Finset (Fin n) := fun B ↦
      if h : 1 ≤ binSize s B then (hsplit B h).choose else ∅
    let Q : Finpartition (Finset.univ : Finset (Fin n)) := partitionOfColoring fun j : Fin n ↦
      if j ∈ pickSub (P.part j) then Sum.inl (P.part j) else Sum.inr j
    refine le_trans ?_ (nebcReward_le_nebcOpt Δ s Q)
    rw [binCoveringReward_def, nebcReward_def, partitionReward_def, partitionReward_def]
    refine Finset.card_le_card_of_injOn pickSub ?_ ?_
    · intro B hB
      rw [Finset.mem_coe, Finset.mem_filter] at hB ⊢
      have hspec := (hsplit B hB.2).choose_spec
      have hpick : pickSub B = (hsplit B hB.2).choose := dite_eq_left hB.2
      have hsub : pickSub B ⊆ B := hpick ▸ hspec.1
      have hlo : 1 ≤ binSize s (pickSub B) := hpick ▸ hspec.2.1
      have hhi : binSize s (pickSub B) < 2 := hpick ▸ hspec.2.2
      have hne : (pickSub B).Nonempty := by
        by_contra hmt
        rw [Finset.not_nonempty_iff_eq_empty] at hmt
        rw [hmt, binSize_empty] at hlo
        linarith
      have hmemQ : pickSub B ∈ Q.parts := by
        rw [mem_parts_partitionOfColoring_iff]
        refine ⟨hne, Sum.inl B, fun j ↦ ?_⟩
        constructor
        · intro hj
          rw [P.part_eq_of_mem hB.1 (hsub hj)]
          simp [hj]
        · intro hj
          by_cases hjc : j ∈ pickSub (P.part j)
          · simp only [hjc, ↓reduceIte, Sum.inl.injEq] at hj
            rw [hj] at hjc
            exact hjc
          · simp [hjc] at hj
      exact ⟨hmemQ, hlo, by linarith⟩
    · intro B₁ hB₁ B₂ hB₂ heq
      rw [Finset.mem_coe, Finset.mem_filter] at hB₁ hB₂
      have hspec1 := (hsplit B₁ hB₁.2).choose_spec
      have hpick1 : pickSub B₁ = (hsplit B₁ hB₁.2).choose := dite_eq_left hB₁.2
      have hlo1 : 1 ≤ binSize s (pickSub B₁) := hpick1 ▸ hspec1.2.1
      have hne1 : (pickSub B₁).Nonempty := by
        by_contra hmt
        rw [Finset.not_nonempty_iff_eq_empty] at hmt
        rw [hmt, binSize_empty] at hlo1; linarith
      obtain ⟨j, hj1⟩ := hne1
      have hj2 : j ∈ pickSub B₂ := heq ▸ hj1
      have hspec2 := (hsplit B₂ hB₂.2).choose_spec
      have hpick2 : pickSub B₂ = (hsplit B₂ hB₂.2).choose := dite_eq_left hB₂.2
      exact (P.part_eq_of_mem hB₁.1 ((hpick1 ▸ hspec1.1) hj1)).symm.trans
        (P.part_eq_of_mem hB₂.1 ((hpick2 ▸ hspec2.1) hj2))

/-- For `Δ ≥ 1`, `nebcOpt Δ s = nebcOpt 1 s`. -/
theorem nebcOpt_eq_nebcOpt_one_of_one_le {n : ℕ} {Δ : ℝ} (hΔ : 1 ≤ Δ)
    {s : Fin n → ℝ} (hs : IsValidSizes s) :
    nebcOpt Δ s = nebcOpt 1 s :=
  (nebcOpt_eq_binCoveringOpt_of_one_le hΔ hs).trans
    (nebcOpt_eq_binCoveringOpt_of_one_le le_rfl hs).symm

/-- Sub-unit item subset `{j | s j < 1}`. -/
noncomputable def strictSizeSubset {n : ℕ} (s : Fin n → ℝ) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun j ↦ s j < 1)

@[simp]
theorem mem_strictSizeSubset_iff {n : ℕ} {s : Fin n → ℝ} {j : Fin n} :
    j ∈ strictSizeSubset s ↔ s j < 1 := by
  classical
  simp [strictSizeSubset]

/-- Unit-size item subset `{j | s j = 1}`. -/
noncomputable def unitSizeSubset {n : ℕ} (s : Fin n → ℝ) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun j ↦ s j = 1)

@[simp]
theorem mem_unitSizeSubset_iff {n : ℕ} {s : Fin n → ℝ} {j : Fin n} :
    j ∈ unitSizeSubset s ↔ s j = 1 := by
  classical
  simp [unitSizeSubset]

/-- Optimal value on the sub-instance of items with `s j < 1` (packing every `s j = 1` item in a
singleton bin is lossless). -/
theorem nebcOpt_eq_unitCard_add_strictOpt {n : ℕ} {Δ : ℝ} (hΔ : 0 < Δ)
    {s : Fin n → ℝ} (hs : IsValidSizes s) :
    let m := (strictSizeSubset s).card
    ∃ e : Fin m ≃ {j : Fin n // j ∈ strictSizeSubset s},
      nebcOpt Δ s = (unitSizeSubset s).card + nebcOpt Δ (fun i ↦ s (e i).1) := by
  classical
  set m := (strictSizeSubset s).card
  let e : Fin m ≃ {j : Fin n // j ∈ strictSizeSubset s} := (strictSizeSubset s).equivFin.symm
  refine ⟨e, le_antisymm ?_ ?_⟩
  · obtain ⟨P, hP⟩ := exists_optimal_nebc Δ s
    rw [← hP]
    let goodNoUnit := P.parts.filter fun B ↦ IsNearExactBin Δ s B ∧ B ⊆ strictSizeSubset s
    let goodHasUnit := P.parts.filter fun B ↦
      IsNearExactBin Δ s B ∧ ¬ (B ⊆ strictSizeSubset s)
    have hsplit_card : nebcReward Δ s P = goodNoUnit.card + goodHasUnit.card := by
      rw [nebcReward_def, partitionReward_def]
      have hpart : P.parts.filter (IsNearExactBin Δ s) = goodNoUnit ∪ goodHasUnit := by
        ext B; simp only [goodNoUnit, goodHasUnit, Finset.mem_union, Finset.mem_filter]; tauto
      rw [hpart, Finset.card_union_of_disjoint]
      rw [Finset.disjoint_left]
      intro B h1 h2
      simp only [goodNoUnit, goodHasUnit, Finset.mem_filter] at h1 h2
      exact h2.2.2 h1.2.2
    have hunit_le : goodHasUnit.card ≤ (unitSizeSubset s).card := by
      by_cases hne : goodHasUnit.Nonempty
      · have hex : ∀ B : Finset (Fin n), B ∈ goodHasUnit →
            ∃ j : Fin n, j ∈ B ∧ j ∈ unitSizeSubset s := by
          intro B hB
          simp only [goodHasUnit, Finset.mem_filter, Finset.not_subset] at hB
          obtain ⟨j, hjB, hjnot⟩ := hB.2.2
          refine ⟨j, hjB, ?_⟩
          rw [mem_unitSizeSubset_iff]
          rw [mem_strictSizeSubset_iff, not_lt] at hjnot
          exact le_antisymm (hs j).2 hjnot
        obtain ⟨B₀, hB0⟩ := hne
        obtain ⟨j₀, _⟩ := hex B₀ hB0
        let f : Finset (Fin n) → Fin n := fun B ↦
          if h : B ∈ goodHasUnit then (hex B h).choose else j₀
        have hf_spec : ∀ B, (h : B ∈ goodHasUnit) →
            f B ∈ B ∧ f B ∈ unitSizeSubset s := by
          intro B h
          dsimp only [f]
          rw [dite_eq_left h]
          exact (hex B h).choose_spec
        refine Finset.card_le_card_of_injOn f (fun B hB ↦ (hf_spec B hB).2) ?_
        intro B₁ hB₁ B₂ hB₂ heq'
        have h1 : f B₁ ∈ B₁ := (hf_spec B₁ hB₁).1
        have h2 : f B₁ ∈ B₂ := heq' ▸ (hf_spec B₂ hB₂).1
        have hP1 : B₁ ∈ P.parts := (Finset.mem_filter.mp hB₁).1
        have hP2 : B₂ ∈ P.parts := (Finset.mem_filter.mp hB₂).1
        exact (P.part_eq_of_mem hP1 h1).symm.trans (P.part_eq_of_mem hP2 h2)
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        simp [hne]
    have hstrict_le : goodNoUnit.card ≤ nebcOpt Δ (fun i ↦ s (e i).1) := by
      let Q : Finpartition (Finset.univ : Finset (Fin m)) :=
        partitionOfColoring fun i : Fin m ↦
          if P.part (e i).1 ∈ goodNoUnit then Sum.inl (P.part (e i).1) else Sum.inr i
      refine le_trans ?_ (nebcReward_le_nebcOpt Δ (fun i ↦ s (e i).1) Q)
      rw [nebcReward_def, partitionReward_def]
      let g : Finset (Fin n) → Finset (Fin m) := fun B ↦ Finset.univ.filter fun i ↦ (e i).1 ∈ B
      refine Finset.card_le_card_of_injOn g ?_ ?_
      · intro B hB
        dsimp only [goodNoUnit] at hB
        rw [Finset.mem_coe, Finset.mem_filter] at hB ⊢
        have hBsub : B ⊆ strictSizeSubset s := hB.2.2
        have hBP : B ∈ P.parts := hB.1
        obtain ⟨j₀, hj0⟩ := Finset.nonempty_iff_ne_empty.mpr (P.ne_bot hBP)
        let i₀ : Fin m := e.symm ⟨j₀, hBsub hj0⟩
        have hi0 : i₀ ∈ g B := by
          simp only [g, Finset.mem_filter, Finset.mem_univ, true_and, i₀, Equiv.apply_symm_apply]
          exact hj0
        have hg_mem : g B ∈ Q.parts := by
          rw [mem_parts_partitionOfColoring_iff]
          refine ⟨⟨i₀, hi0⟩, Sum.inl B, fun i ↦ ?_⟩
          simp only [g, Finset.mem_filter, Finset.mem_univ, true_and]
          have hBmem : B ∈ goodNoUnit := by
            simp only [goodNoUnit, Finset.mem_filter]
            exact hB
          constructor
          · intro hi
            rw [P.part_eq_of_mem hBP hi]
            simp [hBmem]
          · intro hi
            by_cases hkp : P.part (e i).1 ∈ goodNoUnit
            · simp only [hkp, ↓reduceIte, Sum.inl.injEq] at hi
              rw [← hi]
              exact P.mem_part (Finset.mem_univ (e i).1)
            · simp [hkp] at hi
        have hsum_eq : binSize (fun i ↦ s (e i).1) (g B) = binSize s B := by
          simp only [binSize_def]
          refine Finset.sum_nbij' (fun i ↦ (e i).1)
            (fun j ↦ if hj : j ∈ strictSizeSubset s then e.symm ⟨j, hj⟩ else i₀)
            (fun i hi ↦ (Finset.mem_filter.mp hi).2)
            (fun j hj ↦ ?_) (fun i hi ↦ ?_) (fun j hj ↦ ?_) (fun i _ ↦ rfl)
          · have hjs : j ∈ strictSizeSubset s := hBsub hj
            simp only [g, Finset.mem_filter, Finset.mem_univ, true_and, dite_eq_left hjs,
              Equiv.apply_symm_apply]
            exact hj
          · simp only [dite_eq_left (e i).2, Subtype.coe_eta, Equiv.symm_apply_apply]
          · simp only [dite_eq_left (hBsub hj), Equiv.apply_symm_apply]
        refine ⟨hg_mem, ?_⟩
        rw [isNearExactBin_iff, hsum_eq]
        exact hB.2.1
      · intro B₁ hB₁ B₂ hB₂ heq'
        dsimp only [goodNoUnit] at hB₁ hB₂
        rw [Finset.mem_coe] at hB₁ hB₂
        ext j
        have hmem_iff : ∀ B ∈ goodNoUnit, ∀ j : Fin n,
            j ∈ B ↔ ∃ i : Fin m, (e i).1 = j ∧ i ∈ g B := by
          intro B hB j
          simp only [goodNoUnit, Finset.mem_filter] at hB
          constructor
          · intro hj
            refine ⟨e.symm ⟨j, hB.2.2 hj⟩, by simp, ?_⟩
            simp [g, hj]
          · rintro ⟨i, rfl, hi⟩
            exact (Finset.mem_filter.mp hi).2
        rw [hmem_iff B₁ hB₁ j, hmem_iff B₂ hB₂ j, heq']
    omega
  · obtain ⟨Q, hQ⟩ := exists_optimal_nebc Δ (fun i ↦ s (e i).1)
    rw [← hQ]
    let P : Finpartition (Finset.univ : Finset (Fin n)) := partitionOfColoring fun j : Fin n ↦
      if hj : j ∈ strictSizeSubset s then Sum.inl (Q.part (e.symm ⟨j, hj⟩)) else Sum.inr j
    refine le_trans ?_ (nebcReward_le_nebcOpt Δ s P)
    rw [nebcReward_def, nebcReward_def, partitionReward_def, partitionReward_def]
    let liftEmb : Fin m ↪ Fin n :=
      ⟨fun i ↦ (e i).1, fun i₁ i₂ h ↦ e.injective (Subtype.ext h)⟩
    let liftBin : Finset (Fin m) → Finset (Fin n) := fun B ↦ B.map liftEmb
    let goodQ := Q.parts.filter (IsNearExactBin Δ (fun i ↦ s (e i).1))
    let unitPart : Fin n → Finset (Fin n) := fun j ↦ {j}
    have hdisj : Disjoint (goodQ.image liftBin) ((unitSizeSubset s).image unitPart) := by
      rw [Finset.disjoint_left]
      intro B h1 h2
      rw [Finset.mem_image] at h1 h2
      rcases h1 with ⟨B₀, _, rfl⟩
      rcases h2 with ⟨j, hj, heq'⟩
      have hj_mem : j ∈ liftBin B₀ := heq'.symm ▸ Finset.mem_singleton_self j
      rw [Finset.mem_map] at hj_mem
      rcases hj_mem with ⟨i, _, hi⟩
      have hjs : (e i).1 ∈ strictSizeSubset s := (e i).2
      have hieq : (e i).1 = j := hi
      rw [hieq, mem_strictSizeSubset_iff] at hjs
      rw [mem_unitSizeSubset_iff] at hj
      linarith
    have hsub_P : goodQ.image liftBin ∪ (unitSizeSubset s).image unitPart ⊆
        P.parts.filter (IsNearExactBin Δ s) := by
      intro B hB
      rw [Finset.mem_union] at hB
      rw [Finset.mem_filter]
      rcases hB with hB | hB
      · rw [Finset.mem_image] at hB
        rcases hB with ⟨B₀, hB0, rfl⟩
        rw [Finset.mem_filter] at hB0
        have hne : (liftBin B₀).Nonempty := by
          obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr (Q.ne_bot hB0.1)
          exact ⟨(e i).1, Finset.mem_map.mpr ⟨i, hi, rfl⟩⟩
        have hmemP : liftBin B₀ ∈ P.parts := by
          rw [mem_parts_partitionOfColoring_iff]
          refine ⟨hne, Sum.inl B₀, fun j ↦ ?_⟩
          have hlift : ∀ i, liftEmb i = (e i).1 := fun _ ↦ rfl
          simp only [liftBin, Finset.mem_map]
          constructor
          · rintro ⟨i, hi, rfl⟩
            rw [hlift, dite_eq_left (e i).2]
            simp only [Subtype.coe_eta, Equiv.symm_apply_apply]
            rw [Q.part_eq_of_mem hB0.1 hi]
          · intro hj
            by_cases hjs : j ∈ strictSizeSubset s
            · rw [dite_eq_left hjs] at hj
              refine ⟨e.symm ⟨j, hjs⟩, ?_, ?_⟩
              · rw [← Sum.inl.inj hj]
                exact Q.mem_part (Finset.mem_univ _)
              · rw [hlift]; simp
            · rw [dite_eq_right hjs] at hj; cases hj
        have hsum : binSize s (liftBin B₀) = binSize (fun i ↦ s (e i).1) B₀ := by
          have hlift : ∀ i, liftEmb i = (e i).1 := fun _ ↦ rfl
          simp [binSize_def, liftBin, hlift]
        exact ⟨hmemP, by rw [isNearExactBin_iff, hsum]; exact hB0.2⟩
      · rw [Finset.mem_image] at hB
        rcases hB with ⟨j, hj, rfl⟩
        have hjs : j ∉ strictSizeSubset s := by
          rw [mem_unitSizeSubset_iff] at hj
          rw [mem_strictSizeSubset_iff, not_lt]
          exact le_of_eq hj.symm
        have hmemP : unitPart j ∈ P.parts := by
          rw [mem_parts_partitionOfColoring_iff]
          refine ⟨⟨j, Finset.mem_singleton_self j⟩, Sum.inr j, fun k ↦ ?_⟩
          simp only [unitPart, Finset.mem_singleton]
          constructor
          · rintro rfl; rw [dite_eq_right hjs]
          · intro hk
            by_cases hks : k ∈ strictSizeSubset s
            · rw [dite_eq_left hks] at hk; cases hk
            · rw [dite_eq_right hks] at hk; exact Sum.inr.inj hk
        have hsj : s j = 1 := mem_unitSizeSubset_iff.mp hj
        refine ⟨hmemP, ?_⟩
        rw [isNearExactBin_iff, binSize_singleton, hsj]
        exact ⟨le_rfl, by linarith⟩
    have hcard_union : (goodQ.image liftBin ∪ (unitSizeSubset s).image unitPart).card ≤
        (P.parts.filter (IsNearExactBin Δ s)).card := Finset.card_le_card hsub_P
    rw [Finset.card_union_of_disjoint hdisj] at hcard_union
    have h1 : (goodQ.image liftBin).card = goodQ.card := by
      refine Finset.card_image_of_injective goodQ fun B₁ B₂ h ↦ ?_
      ext i
      have hlift : ∀ x, liftEmb x = (e x).1 := fun _ ↦ rfl
      have hi_iff : ∀ B : Finset (Fin m), (e i).1 ∈ liftBin B ↔ i ∈ B := fun B ↦ by
        simp only [liftBin, Finset.mem_map, hlift]
        exact ⟨fun ⟨x, hx, hx'⟩ ↦ (e.injective (Subtype.ext hx')) ▸ hx, fun hi ↦ ⟨i, hi, rfl⟩⟩
      have heq_mem := congrArg (fun S : Finset (Fin n) ↦ (e i).1 ∈ S) h
      exact (hi_iff B₁).symm.trans ((eq_iff_iff.mp heq_mem).trans (hi_iff B₂))
    have h2 : ((unitSizeSubset s).image unitPart).card = (unitSizeSubset s).card :=
      Finset.card_image_of_injective _ fun j₁ j₂ h ↦ by
        have := congrArg (fun S : Finset (Fin n) ↦ j₁ ∈ S) h
        simpa [unitPart] using this
    rw [h1, h2] at hcard_union
    dsimp only [goodQ] at hcard_union
    omega

end EquivalencesAndReductions

section AFPTASParams

/-- Integer inverse of the AFPTAS discretization scale `δ`, namely `⌈4 / Δ⌉₊`. -/
noncomputable def invDeltaNat (Δ : ℝ) : ℕ :=
  Nat.ceil (4 / Δ)

theorem invDeltaNat_def (Δ : ℝ) : invDeltaNat Δ = Nat.ceil (4 / Δ) := by rfl

/-- AFPTAS scaling parameter `δ = 1 / ⌈4 / Δ⌉₊`, the largest reciprocal of a positive integer
at most `Δ / 4` (for `Δ ≤ 4`). -/
noncomputable def afptasDelta (Δ : ℝ) : ℝ :=
  1 / (invDeltaNat Δ : ℝ)

theorem afptasDelta_def (Δ : ℝ) : afptasDelta Δ = 1 / (invDeltaNat Δ : ℝ) := by rfl

theorem four_le_invDeltaNat {Δ : ℝ} (hΔpos : 0 < Δ) (hΔle : Δ ≤ 1) :
    4 ≤ invDeltaNat Δ := by
  rw [invDeltaNat_def, ← Nat.cast_le (α := ℝ)]
  have h4 : (4 : ℝ) ≤ 4 / Δ := by
    rw [le_div_iff₀ hΔpos]
    linarith
  exact h4.trans (Nat.le_ceil (4 / Δ))

theorem afptasDelta_pos {Δ : ℝ} (hΔpos : 0 < Δ) (hΔle : Δ ≤ 1) :
    0 < afptasDelta Δ := by
  have hk : 4 ≤ invDeltaNat Δ := four_le_invDeltaNat hΔpos hΔle
  rw [afptasDelta_def]
  positivity

theorem afptasDelta_le_div_four {Δ : ℝ} (hΔpos : 0 < Δ) (hΔle : Δ ≤ 1) :
    afptasDelta Δ ≤ Δ / 4 := by
  have hk : (4 : ℝ) ≤ invDeltaNat Δ := by exact_mod_cast four_le_invDeltaNat hΔpos hΔle
  have hceil : 4 / Δ ≤ invDeltaNat Δ := Nat.le_ceil (4 / Δ)
  rw [afptasDelta_def, div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : 4 ≤ (invDeltaNat Δ : ℝ) * Δ := (div_le_iff₀ hΔpos).mp hceil
  linarith

theorem afptasDelta_le_quarter {Δ : ℝ} (hΔpos : 0 < Δ) (hΔle : Δ ≤ 1) :
    afptasDelta Δ ≤ 1 / 4 :=
  (afptasDelta_le_div_four hΔpos hΔle).trans (by linarith)

theorem div_eight_lt_afptasDelta {Δ : ℝ} (hΔpos : 0 < Δ) (hΔle : Δ ≤ 1) :
    Δ / 8 < afptasDelta Δ := by
  rw [afptasDelta_def, div_lt_div_iff₀ (by positivity)
    (by exact_mod_cast Nat.lt_of_lt_of_le (by omega) (four_le_invDeltaNat hΔpos hΔle))]
  have hceil : (invDeltaNat Δ : ℝ) < 4 / Δ + 1 := Nat.ceil_lt_add_one (by positivity)
  have hmul : (invDeltaNat Δ : ℝ) * Δ < 4 + Δ := by
    calc (invDeltaNat Δ : ℝ) * Δ < (4 / Δ + 1) * Δ := mul_lt_mul_of_pos_right hceil hΔpos
    _ = 4 + Δ := by field_simp
  linarith

/-- An item `j` is huge relative to `δ` if `δ ≤ s j`. -/
def isHuge {n : ℕ} (δ : ℝ) (s : Fin n → ℝ) (j : Fin n) : Prop :=
  δ ≤ s j

theorem isHuge_def {n : ℕ} (δ : ℝ) (s : Fin n → ℝ) (j : Fin n) :
    isHuge δ s j = (δ ≤ s j) := by rfl

@[simp]
theorem isHuge_iff {n : ℕ} {δ : ℝ} {s : Fin n → ℝ} {j : Fin n} :
    isHuge δ s j ↔ δ ≤ s j := Iff.rfl

/-- Number of huge-item classes `k^3 - k^2 + 1` where `k = invDeltaNat Δ`. -/
def hugeClassCount (k : ℕ) : ℕ :=
  k ^ 3 - k ^ 2 + 1

theorem hugeClassCount_def (k : ℕ) : hugeClassCount k = k ^ 3 - k ^ 2 + 1 := by rfl

theorem hugeClassCount_pos (k : ℕ) : 0 < hugeClassCount k := by
  rw [hugeClassCount_def]; omega

/-- Class index `ψ ∈ {0, ..., k^3 - k^2}` of a huge item of size `x ∈ [1/k, 1]`. -/
noncomputable def hugeClassIdx (k : ℕ) (x : ℝ) : Fin (hugeClassCount k) :=
  let idx := Nat.floor ((x - 1 / (k : ℝ)) * (k : ℝ) ^ 3)
  if h : idx < hugeClassCount k then ⟨idx, h⟩ else ⟨hugeClassCount k - 1, by
    rw [hugeClassCount_def]; omega⟩

theorem hugeClassIdx_bounds {k : ℕ} (hk : 2 ≤ k) {x : ℝ} (hlo : 1 / (k : ℝ) ≤ x) (hhi : x ≤ 1) :
    let ψ := hugeClassIdx k x
    1 / (k : ℝ) + (ψ.1 : ℝ) / (k : ℝ) ^ 3 ≤ x ∧
      x < 1 / (k : ℝ) + ((ψ.1 : ℝ) + 1) / (k : ℝ) ^ 3 := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hk3pos : (0 : ℝ) < (k : ℝ) ^ 3 := by positivity
  have hnonneg : 0 ≤ (x - 1 / (k : ℝ)) * (k : ℝ) ^ 3 := by
    exact mul_nonneg (sub_nonneg.mpr hlo) hk3pos.le
  have hupper : (x - 1 / (k : ℝ)) * (k : ℝ) ^ 3 ≤ (k ^ 3 - k ^ 2 : ℕ) := by
    have hpow : k ^ 2 ≤ k ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
    rw [Nat.cast_sub hpow, Nat.cast_pow, Nat.cast_pow]
    calc (x - 1 / (k : ℝ)) * (k : ℝ) ^ 3
      ≤ (1 - 1 / (k : ℝ)) * (k : ℝ) ^ 3 := mul_le_mul_of_nonneg_right (sub_le_sub_right hhi _)
          hk3pos.le
    _ = (k : ℝ) ^ 3 - (k : ℝ) ^ 2 := by field_simp
  have hfl_le : Nat.floor ((x - 1 / (k : ℝ)) * (k : ℝ) ^ 3) ≤ k ^ 3 - k ^ 2 :=
    Nat.floor_le_of_le hupper
  have hlt : Nat.floor ((x - 1 / (k : ℝ)) * (k : ℝ) ^ 3) < hugeClassCount k := by
    rw [hugeClassCount_def]; omega
  dsimp only [hugeClassIdx]
  rw [dite_eq_left hlt]
  dsimp only
  constructor
  · have hf : (Nat.floor ((x - 1 / (k : ℝ)) * (k : ℝ) ^ 3) : ℝ) ≤
        (x - 1 / (k : ℝ)) * (k : ℝ) ^ 3 := Nat.floor_le hnonneg
    have hdiv : (Nat.floor ((x - 1 / (k : ℝ)) * (k : ℝ) ^ 3) : ℝ) / (k : ℝ) ^ 3 ≤
        x - 1 / (k : ℝ) := (div_le_iff₀ hk3pos).mpr hf
    linarith
  · have hf : (x - 1 / (k : ℝ)) * (k : ℝ) ^ 3 <
        (Nat.floor ((x - 1 / (k : ℝ)) * (k : ℝ) ^ 3) : ℝ) + 1 := Nat.lt_floor_add_one _
    rw [← sub_lt_iff_lt_add']
    exact (lt_div_iff₀ hk3pos).mpr hf

/-- Set of items belonging to huge-item class `ψ`. -/
noncomputable def hugeClassFinset (k : ℕ) {n : ℕ} (s : Fin n → ℝ)
    (ψ : Fin (hugeClassCount k)) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun j ↦ isHuge (1 / (k : ℝ)) s j ∧ hugeClassIdx k (s j) = ψ

@[simp]
theorem mem_hugeClassFinset_iff {k n : ℕ} {s : Fin n → ℝ} {ψ : Fin (hugeClassCount k)}
    {j : Fin n} :
    j ∈ hugeClassFinset k s ψ ↔ isHuge (1 / (k : ℝ)) s j ∧ hugeClassIdx k (s j) = ψ := by
  classical
  simp [hugeClassFinset]

theorem hugeClassFinset_pairwiseDisjoint (k : ℕ) {n : ℕ} (s : Fin n → ℝ) :
    (Set.univ : Set (Fin (hugeClassCount k))).PairwiseDisjoint (hugeClassFinset k s) := by
  intro ψ₁ _ ψ₂ _ hne
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro j h1 h2
  rw [mem_hugeClassFinset_iff] at h1 h2
  exact hne (h1.2.symm.trans h2.2)

theorem biUnion_hugeClassFinset (k : ℕ) {n : ℕ} (s : Fin n → ℝ) :
    Finset.univ.biUnion (hugeClassFinset k s) =
      @Finset.filter (Fin n) (isHuge (1 / (k : ℝ)) s) (Classical.decPred _) Finset.univ := by
  classical
  ext j
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_hugeClassFinset_iff,
    Finset.mem_filter]
  exact ⟨fun ⟨_, h⟩ ↦ h.1, fun h ↦ ⟨hugeClassIdx k (s j), h, rfl⟩⟩

/-- Every bin of total size `< 1 + Δ` (`Δ ≤ 1`) containing only huge items of size `≥ 1/k`
contains fewer than `2 * k` items. -/
theorem card_huge_lt_two_mul {k n : ℕ} (hk : 1 ≤ k) {Δ : ℝ} (hΔ : Δ ≤ 1)
    {s : Fin n → ℝ} {B : Finset (Fin n)}
    (hsize : binSize s B < 1 + Δ) (hhuge : ∀ j ∈ B, 1 / (k : ℝ) ≤ s j) :
    B.card < 2 * k := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hsum_lo : (B.card : ℝ) * (1 / (k : ℝ)) ≤ binSize s B := by
    calc (B.card : ℝ) * (1 / (k : ℝ)) = ∑ _j ∈ B, (1 / (k : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ j ∈ B, s j := Finset.sum_le_sum fun j hj ↦ hhuge j hj
    _ = binSize s B := by rfl
  have hlt : (B.card : ℝ) * (1 / (k : ℝ)) < 2 := by linarith
  have hlt2 : (B.card : ℝ) < 2 * (k : ℝ) := by
    rwa [mul_one_div, div_lt_iff₀ hkpos] at hlt
  exact_mod_cast hlt2

end AFPTASParams

end Papers.arxiv_2202_10904
