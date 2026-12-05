module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sam Spiro, Sam Adriaensen, Sam Mattheus,
   "Incidence-free sets and edge domination in incidence graphs", arXiv:2211.14339,
   https://arxiv.org/abs/2211.14339, DOI: https://doi.org/10.1002/jcd.21925. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Configuration.BlockDesign
public import PaperLib.Combinatorics.Configuration.IncidenceStructure
public import PaperLib.Combinatorics.Configuration.LeviGraph
public import PaperLib.Combinatorics.Domination.EdgeDomination
public import PaperLib.NumberTheory.LegendreSymbol.PaleyClique
public import Mathlib.LinearAlgebra.Matrix.HadamardMatrix
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Papers.arxiv_2211_14339.DesignBounds
public import Papers.arxiv_2211_14339.GeneralBounds
public import Papers.arxiv_2211_14339.Probabilistic
public import Papers.arxiv_2211_14339.SymmetricMatching

import PaperLib.FieldTheory.Finite.SubfieldLattice
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hadamard Designs and Paley Hadamard Designs `HD(q)`

Formalization of Section 6.2.1 of *Incidence-free sets and edge domination in incidence graphs*
(`arXiv:2211.14339v1`, `main.tex`, lines 806–910):

1. Normalized Hadamard matrices and the symmetric `(4u - 1, 2u - 1, u - 1)` Hadamard block design
   derived from `(N + J) / 2`, together with its canonical polarity when symmetric.
2. Edge-domination lower bound `4u - 2√u - 1 / (√u + 1) ≤ γ_e(D)` for every
   `(4u - 1, 2u - 1, u - 1)` Hadamard design (`2 ≤ u`).
3. The Jacobsthal matrix, Paley conference matrix, Paley Hadamard matrix, normalized symmetric
   Paley Hadamard matrix, and explicit block descriptions of the `(2q + 1, q, (q - 1) / 2)`
   Hadamard design `HD(q)` over any finite field `F` with `|F| ≡ 1 (mod 4)`.
4. Exact characterization of polarity cocliques of `HD(q)` via cliques in `FiniteField.paleyGraph`,
   yielding edge-dominating sets of size `2q + 1 - |C|` for `q ≥ 101`.
5. The subfield clique of size `√q` in `FiniteField.paleyGraph` when `q` is an odd square, giving
   the two-sided bound `γ_e(HD(q)) = 2q - Θ(√q)` for all odd squares `q ≥ 101`, together with
   concrete finite-field non-vacuity witnesses (`ZMod 5` and `GaloisField 11 2`).

## Main declarations

- `Papers.arxiv_2211_14339.IsNormalizedHadamard`, `Papers.arxiv_2211_14339.HadamardPoint`,
  `Papers.arxiv_2211_14339.HadamardBlock`,
  `Papers.arxiv_2211_14339.isBlockDesign_hadamardBlock`,
  `Papers.arxiv_2211_14339.hadamardPolarity`: normalized Hadamard designs and polarities.
- `Papers.arxiv_2211_14339.edgeDominationNumber_ge_of_hadamard_design`: Hadamard lower bound.
- `Papers.arxiv_2211_14339.jacobsthalMatrix`, `Papers.arxiv_2211_14339.paleyHadamardMatrix`,
  `Papers.arxiv_2211_14339.paleyNormalizedHadamard`,
  `Papers.arxiv_2211_14339.PaleyDesignPoint`, `Papers.arxiv_2211_14339.PaleyDesignBlock`,
  `Papers.arxiv_2211_14339.isBlockDesign_paleyDesign`,
  `Papers.arxiv_2211_14339.paleyPolarity`: Paley Hadamard matrix and design `HD(q)`.
- `Papers.arxiv_2211_14339.isPolarityCoclique_paleyPolarity_iff`,
  `Papers.arxiv_2211_14339.exists_isEdgeDominatingSet_paleyDesign_of_isClique`,
  `Papers.arxiv_2211_14339.edgeDominationNumber_paleyDesign_le_of_isClique`: polarity cocliques
  and clique upper bounds on `HD(q)`.
- `Papers.arxiv_2211_14339.isClique_paleyGraph_of_subfield`,
  `Papers.arxiv_2211_14339.exists_paleyGraph_clique_of_card_eq_sq`,
  `Papers.arxiv_2211_14339.edgeDominationNumber_paleyDesign_bounds_of_sq`,
  `Papers.arxiv_2211_14339.edgeDominationNumber_paleyDesign_theta_sqrt`: subfield cliques and
  two-sided `2q - Θ(√q)` bounds for odd square `q ≥ 101`.

## Source correspondence

Corresponds to `main.tex`, Section 6.2.1 (lines 806–910):
- Normalized Hadamard designs (lines 813–820): `IsNormalizedHadamard`, `HadamardPoint`,
  `HadamardBlock`, `isBlockDesign_hadamardBlock`.
- Hadamard lower bound lemma (lines 824–830): `edgeDominationNumber_ge_of_hadamard_design`.
- Paley Hadamard matrix and `HD(q)` (lines 832–888): `jacobsthalMatrix`, `paleyHadamardMatrix`,
  `paleyNormalizedHadamard`, `PaleyDesignPoint`, `PaleyDesignBlock`, `isBlockDesign_paleyDesign`,
  `mem_paleyDesignBlock_none_iff`, `mem_paleyDesignBlock_true_iff`,
  `mem_paleyDesignBlock_false_iff`.
- Paley polarity-coclique and edge-domination lemma (lines 890–902):
  `isPolarityCoclique_paleyPolarity_iff`, `exists_isEdgeDominatingSet_paleyDesign_of_isClique`,
  `edgeDominationNumber_paleyDesign_le_of_isClique`.
- Square-order subfield clique corollary (lines 904–908): `isClique_paleyGraph_of_subfield`,
  `exists_paleyGraph_clique_of_card_eq_sq`, `edgeDominationNumber_paleyDesign_bounds_of_sq`,
  `edgeDominationNumber_paleyDesign_theta_sqrt`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix Kronecker

namespace Papers.arxiv_2211_14339

open Configuration SimpleGraph

/-! ### Normalized Hadamard Matrices and Hadamard Designs -/

section NormalizedHadamard

/-- A Hadamard matrix indexed by `Option α` is *normalized* if its distinguished row `none` and
distinguished column `none` are identically `1`. -/
def IsNormalizedHadamard {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matrix (Option α) (Option α) ℤ) : Prop :=
  M.IsHadamard ∧ (∀ j, M none j = 1) ∧ (∀ i, M i none = 1)

/-- Definitional unfolding of `IsNormalizedHadamard`. -/
lemma isNormalizedHadamard_def {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matrix (Option α) (Option α) ℤ) :
    IsNormalizedHadamard M = (M.IsHadamard ∧ (∀ j, M none j = 1) ∧ (∀ i, M i none = 1)) := rfl

/-- Explicit characterization of `IsNormalizedHadamard`. -/
@[simp] lemma isNormalizedHadamard_iff {α : Type*} [Fintype α] [DecidableEq α]
    {M : Matrix (Option α) (Option α) ℤ} :
    IsNormalizedHadamard M ↔ M.IsHadamard ∧ (∀ j, M none j = 1) ∧ (∀ i, M i none = 1) := Iff.rfl

/-- Points of the Hadamard design associated with a normalized Hadamard matrix `M` on `Option α`,
indexed by `α`. -/
@[ext]
structure HadamardPoint {α : Type*} (M : Matrix (Option α) (Option α) ℤ) where
  /-- The underlying index in `α` identifying this point. -/
  val : α
deriving DecidableEq

/-- Equivalence between `HadamardPoint M` and its underlying index type `α`. -/
def hadamardPointEquiv {α : Type*} (M : Matrix (Option α) (Option α) ℤ) :
    HadamardPoint M ≃ α :=
  ⟨HadamardPoint.val, HadamardPoint.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩

instance instFintypeHadamardPoint {α : Type*} [Fintype α]
    (M : Matrix (Option α) (Option α) ℤ) : Fintype (HadamardPoint M) :=
  Fintype.ofEquiv α (hadamardPointEquiv M).symm

/-- `HadamardPoint M` has the same cardinality as `α`. -/
@[simp] lemma card_hadamardPoint {α : Type*} [Fintype α]
    (M : Matrix (Option α) (Option α) ℤ) :
    Fintype.card (HadamardPoint M) = Fintype.card α :=
  Fintype.card_congr (hadamardPointEquiv M)

/-- Blocks of the Hadamard design associated with a normalized Hadamard matrix `M` on `Option α`,
indexed by `α` with incidence `M (some p.val) (some b.val) = 1`. -/
@[ext]
structure HadamardBlock {α : Type*} (M : Matrix (Option α) (Option α) ℤ) where
  /-- The underlying index in `α` identifying this block. -/
  val : α
deriving DecidableEq

/-- Equivalence between `HadamardBlock M` and its underlying index type `α`. -/
def hadamardBlockEquiv {α : Type*} (M : Matrix (Option α) (Option α) ℤ) :
    HadamardBlock M ≃ α :=
  ⟨HadamardBlock.val, HadamardBlock.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩

instance instFintypeHadamardBlock {α : Type*} [Fintype α]
    (M : Matrix (Option α) (Option α) ℤ) : Fintype (HadamardBlock M) :=
  Fintype.ofEquiv α (hadamardBlockEquiv M).symm

/-- `HadamardBlock M` has the same cardinality as `α`. -/
@[simp] lemma card_hadamardBlock {α : Type*} [Fintype α]
    (M : Matrix (Option α) (Option α) ℤ) :
    Fintype.card (HadamardBlock M) = Fintype.card α :=
  Fintype.card_congr (hadamardBlockEquiv M)

instance instMembershipHadamardBlock {α : Type*} (M : Matrix (Option α) (Option α) ℤ) :
    Membership (HadamardPoint M) (HadamardBlock M) where
  mem b p := M (some p.val) (some b.val) = 1

/-- Dual membership instance for the Hadamard design `(HadamardPoint M, HadamardBlock M)`. -/
instance instMembershipDualHadamard {α : Type*} (M : Matrix (Option α) (Option α) ℤ) :
    Membership (Configuration.Dual (HadamardBlock M)) (Configuration.Dual (HadamardPoint M)) :=
  Configuration.instMembershipDual (HadamardPoint M) (HadamardBlock M)

/-- Incidence characterization in the Hadamard design `(HadamardPoint M, HadamardBlock M)`. -/
@[simp] lemma mem_hadamardBlock_iff {α : Type*} {M : Matrix (Option α) (Option α) ℤ}
    {p : HadamardPoint M} {b : HadamardBlock M} :
    p ∈ b ↔ M (some p.val) (some b.val) = 1 := Iff.rfl

instance instDecidableMemHadamardBlock {α : Type*} (M : Matrix (Option α) (Option α) ℤ)
    (p : HadamardPoint M) (b : HadamardBlock M) : Decidable (p ∈ b) :=
  inferInstanceAs (Decidable (M (some p.val) (some b.val) = 1))

private lemma hadamard_entry_eq_one_or_neg_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℤ} (hM : M.IsHadamard) (i j : ι) : M i j = 1 ∨ M i j = -1 :=
  Unitary.mem_iff_eq_one_or_eq_neg_one.mp (hM.apply_mem i j)

/-- For a normalized Hadamard matrix `M`, incidence `p ∈ b` agrees with
`(M (some p.val) (some b.val) + 1) / 2 = 1`. -/
lemma mem_hadamardBlock_iff_div_two {α : Type*} [Fintype α] [DecidableEq α]
    {M : Matrix (Option α) (Option α) ℤ} (hM : IsNormalizedHadamard M)
    (p : HadamardPoint M) (b : HadamardBlock M) :
    p ∈ b ↔ (M (some p.val) (some b.val) + 1) / 2 = 1 := by
  rw [mem_hadamardBlock_iff]
  rcases hadamard_entry_eq_one_or_neg_one hM.1 (some p.val) (some b.val) with h | h <;> simp [h]

private lemma sum_core_col_eq_neg_one {α : Type*} [Fintype α] [DecidableEq α]
    {M : Matrix (Option α) (Option α) ℤ} (hM : IsNormalizedHadamard M) (b : α) :
    ∑ p : α, M (some p) (some b) = -1 := by
  have horth : (Mᴴ * M) none (some b) = 0 := by rw [hM.1.conjTranspose_mul]; simp
  rw [Matrix.mul_apply, Fintype.sum_option] at horth
  simp only [Matrix.conjTranspose_apply, star_trivial, hM.2.2, hM.2.1, one_mul] at horth
  linarith

private lemma sum_core_row_eq_neg_one {α : Type*} [Fintype α] [DecidableEq α]
    {M : Matrix (Option α) (Option α) ℤ} (hM : IsNormalizedHadamard M) (p : α) :
    ∑ b : α, M (some p) (some b) = -1 := by
  have horth : (M * Mᴴ) (some p) none = 0 := by rw [hM.1.mul_conjTranspose]; simp
  rw [Matrix.mul_apply, Fintype.sum_option] at horth
  simp only [Matrix.conjTranspose_apply, star_trivial, hM.2.2, hM.2.1, mul_one] at horth
  linarith

private lemma sum_core_row_mul_eq_neg_one {α : Type*} [Fintype α] [DecidableEq α]
    {M : Matrix (Option α) (Option α) ℤ} (hM : IsNormalizedHadamard M)
    {p₁ p₂ : α} (hne : p₁ ≠ p₂) :
    ∑ b : α, M (some p₁) (some b) * M (some p₂) (some b) = -1 := by
  have horth : (M * Mᴴ) (some p₁) (some p₂) = 0 := by rw [hM.1.mul_conjTranspose]; simp [hne]
  rw [Matrix.mul_apply, Fintype.sum_option] at horth
  simp only [Matrix.conjTranspose_apply, star_trivial, hM.2.2, mul_one] at horth
  linarith

/-- Every normalized `4u × 4u` Hadamard matrix (`1 ≤ u`) induces a symmetric
`(4u - 1, 2u - 1, u - 1)`-block design `(HadamardPoint M, HadamardBlock M)`. -/
theorem isBlockDesign_hadamardBlock {α : Type*} [Fintype α] [DecidableEq α]
    {M : Matrix (Option α) (Option α) ℤ} {u : ℕ} (hu : 1 ≤ u)
    (hM : IsNormalizedHadamard M) (hcard : Fintype.card α = 4 * u - 1) :
    IsBlockDesign (HadamardPoint M) (HadamardBlock M) (2 * u - 1) (u - 1) where
  pointCount_eq b := by
    rw [pointCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hcard_eq : (Finset.univ.filter fun p : HadamardPoint M ↦ p ∈ b).card =
        (Finset.univ.filter fun p : α ↦ M (some p) (some b.val) = 1).card :=
      Finset.card_bij (fun p _ ↦ p.val) (fun p hp ↦ by simpa using hp)
        (fun _ _ _ _ h ↦ HadamardPoint.ext h) (fun p hp ↦ ⟨⟨p⟩, by simpa using hp, rfl⟩)
    rw [hcard_eq]
    have hsum : ∑ p : α, (1 + M (some p) (some b.val)) =
        2 * ((Finset.univ.filter fun p : α ↦ M (some p) (some b.val) = 1).card : ℤ) := by
      rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rcases hadamard_entry_eq_one_or_neg_one hM.1 (some p) (some b.val) with h | h <;> simp [h]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      sum_core_col_eq_neg_one hM b.val, hcard] at hsum
    have hcast : ((4 * u - 1 : ℕ) : ℤ) = 4 * (u : ℤ) - 1 := by omega
    rw [hcast] at hsum; omega
  pairLineCount_eq {p₁ p₂} hne := by
    have hne' : p₁.val ≠ p₂.val := fun h ↦ hne (HadamardPoint.ext h)
    rw [pairLineCount_def, Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hcard_eq : (Finset.univ.filter fun b : HadamardBlock M ↦ p₁ ∈ b ∧ p₂ ∈ b).card =
        (Finset.univ.filter fun b : α ↦
          M (some p₁.val) (some b) = 1 ∧ M (some p₂.val) (some b) = 1).card :=
      Finset.card_bij (fun b _ ↦ b.val) (fun b hb ↦ by simpa using hb)
        (fun _ _ _ _ h ↦ HadamardBlock.ext h) (fun b hb ↦ ⟨⟨b⟩, by simpa using hb, rfl⟩)
    rw [hcard_eq]
    have hsum : ∑ b : α, (1 + M (some p₁.val) (some b)) * (1 + M (some p₂.val) (some b)) =
        4 * ((Finset.univ.filter fun b : α ↦
          M (some p₁.val) (some b) = 1 ∧ M (some p₂.val) (some b) = 1).card : ℤ) := by
      rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rcases hadamard_entry_eq_one_or_neg_one hM.1 (some p₁.val) (some b) with h1 | h1 <;>
        rcases hadamard_entry_eq_one_or_neg_one hM.1 (some p₂.val) (some b) with h2 | h2 <;>
        simp [h1, h2]
    have hexpand : ∑ b : α, (1 + M (some p₁.val) (some b)) * (1 + M (some p₂.val) (some b)) =
        (Fintype.card α : ℤ) + (∑ b : α, M (some p₁.val) (some b)) +
          (∑ b : α, M (some p₂.val) (some b)) +
          ∑ b : α, M (some p₁.val) (some b) * M (some p₂.val) (some b) := by
      have hterm : ∀ b : α, (1 + M (some p₁.val) (some b)) * (1 + M (some p₂.val) (some b)) =
          (1 + M (some p₁.val) (some b) + M (some p₂.val) (some b)) +
            M (some p₁.val) (some b) * M (some p₂.val) (some b) := fun b ↦ by ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, mul_one]
    rw [hexpand, sum_core_row_eq_neg_one hM p₁.val, sum_core_row_eq_neg_one hM p₂.val,
      sum_core_row_mul_eq_neg_one hM hne', hcard] at hsum
    have hcast : ((4 * u - 1 : ℕ) : ℤ) = 4 * (u : ℤ) - 1 := by omega
    rw [hcast] at hsum; omega

/-- A symmetric normalized Hadamard matrix induces a canonical polarity `p ↦ ⟨p.val⟩` on its
Hadamard design `(HadamardPoint M, HadamardBlock M)`. -/
def hadamardPolarity {α : Type*} (M : Matrix (Option α) (Option α) ℤ) (hsym : Mᵀ = M) :
    Configuration.Iso (HadamardPoint M) (HadamardBlock M)
      (Configuration.Dual (HadamardBlock M)) (Configuration.Dual (HadamardPoint M)) where
  pointEquiv := ((hadamardPointEquiv M).trans (hadamardBlockEquiv M).symm).trans Dual.toDual
  lineEquiv := ((hadamardBlockEquiv M).trans (hadamardPointEquiv M).symm).trans Dual.toDual
  mem_iff' {p b} := by
    change M (some b.val) (some p.val) = 1 ↔ M (some p.val) (some b.val) = 1
    have h := congrFun (congrFun hsym (some b.val)) (some p.val)
    simp only [Matrix.transpose_apply] at h
    rw [← h]

/-- `hadamardPolarity M hsym` is an involutionary polarity. -/
lemma isPolarity_hadamardPolarity {α : Type*} (M : Matrix (Option α) (Option α) ℤ)
    (hsym : Mᵀ = M) : IsPolarity (hadamardPolarity M hsym) := fun _ ↦ rfl

/-- Adjacency in the polarity of a symmetric Hadamard design is given by the core matrix `M`. -/
@[simp] lemma polarityAdj_hadamardPolarity_iff {α : Type*}
    {M : Matrix (Option α) (Option α) ℤ} (hsym : Mᵀ = M) {p q : HadamardPoint M} :
    polarityAdj (hadamardPolarity M hsym) p q ↔ M (some p.val) (some q.val) = 1 := Iff.rfl

end NormalizedHadamard

/-! ### Edge-Domination Lower Bound for Hadamard Designs -/

section HadamardLowerBound

/-- Every symmetric `(4u - 1, 2u - 1, u - 1)` Hadamard design with `2 ≤ u` has edge domination
number at least `4u - 2√u - 1 / (√u + 1)`. -/
theorem edgeDominationNumber_ge_of_hadamard_design
    {P L : Type*} [Membership P L] [Fintype P] [Fintype L] {u : ℕ} (hu : 2 ≤ u)
    [Configuration.IsBlockDesign P L (2 * u - 1) (u - 1)]
    (hP : Fintype.card P = 4 * u - 1) (hL : Fintype.card L = 4 * u - 1) :
    4 * (u : ℝ) - 2 * Real.sqrt (u : ℝ) - 1 / (Real.sqrt (u : ℝ) + 1) ≤
      (edgeDominationNumber P L : ℝ) := by
  have hbound := edgeDominationNumber_ge_of_symmetric_design (P := P) (L := L)
    (k := 2 * u - 1) (lam := u - 1) (hP.trans hL.symm) (by omega) (by omega) (by omega)
  have hu_r : (2 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu
  have hsub1 : ((2 * u - 1 : ℕ) : ℝ) = 2 * (u : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  have hsub2 : ((u - 1 : ℕ) : ℝ) = (u : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [hsub1, hsub2, show (2 * (u : ℝ) - 1) - ((u : ℝ) - 1) = (u : ℝ) by ring] at hbound
  have hsqrt_sq : Real.sqrt (u : ℝ) ^ 2 = (u : ℝ) := Real.sq_sqrt (by linarith)
  have hden1 : (u : ℝ) - 1 ≠ 0 := by linarith
  have hden2 : Real.sqrt (u : ℝ) + 1 ≠ 0 := by positivity
  have halg : (2 * (u : ℝ) - 1) * ((2 * (u : ℝ) - 1 - Real.sqrt (u : ℝ)) / ((u : ℝ) - 1)) =
      4 * (u : ℝ) - 2 * Real.sqrt (u : ℝ) - 1 / (Real.sqrt (u : ℝ) + 1) := by
    field_simp [hden1, hden2]; nlinarith [hsqrt_sq]
  rwa [halg] at hbound

end HadamardLowerBound

/-! ### Jacobsthal Matrix, Paley Hadamard Matrix, and `HD(q)` -/

section PaleyDesign

/-- Reindexing equivalence between `Option (Option (F × Bool))` and `Option F × Bool` placing
`(none, true)` at `none` and `(none, false)` at `some none`. -/
def paleyIndexEquiv (F : Type*) : Option (Option (F × Bool)) ≃ Option F × Bool where
  toFun
    | none => (none, true)
    | some none => (none, false)
    | some (some (x, b)) => (some x, b)
  invFun
    | (none, true) => none
    | (none, false) => some none
    | (some x, b) => some (some (x, b))
  left_inv
    | none => rfl
    | some none => rfl
    | some (some (_, _)) => rfl
  right_inv
    | (none, true) => rfl
    | (none, false) => rfl
    | (some _, _) => rfl

/-- Auxiliary `2 × 2` block `[[1, 1], [1, -1]]` in the Paley Hadamard tensor formula. -/
def paleyBlockA : Matrix Bool Bool ℤ :=
  Matrix.of fun i j ↦ if i = false ∧ j = false then -1 else 1

/-- Auxiliary `2 × 2` block `[[1, -1], [-1, -1]]` in the Paley Hadamard tensor formula. -/
def paleyBlockB : Matrix Bool Bool ℤ :=
  Matrix.of fun i j ↦ if i = true ∧ j = true then 1 else -1

/-- Diagonal sign function negating row and column `(none, false)` to normalize the Paley matrix. -/
def paleySign {F : Type*} : Option F × Bool → ℤ
  | (none, false) => -1
  | _ => 1

private lemma paleySign_sq {F : Type*} (p : Option F × Bool) :
    paleySign p * paleySign p = 1 := by rcases p with ⟨_ | _, _ | _⟩ <;> rfl

/-- The Jacobsthal matrix `Q` of a finite field `F`, with entries `Q x y = quadraticChar F (x - y)`.
-/
def jacobsthalMatrix (F : Type*) [Field F] [Fintype F] [DecidableEq F] : Matrix F F ℤ :=
  Matrix.of fun x y ↦ quadraticChar F (x - y)

/-- Entry evaluation for `jacobsthalMatrix`. -/
@[simp] lemma jacobsthalMatrix_apply {F : Type*} [Field F] [Fintype F] [DecidableEq F] (x y : F) :
    jacobsthalMatrix F x y = quadraticChar F (x - y) := rfl

private lemma quadraticChar_neg_one_of_mod_four {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : Fintype.card F % 4 = 1) : quadraticChar F (-1) = 1 :=
  (quadraticChar_one_iff_isSquare (neg_ne_zero.mpr one_ne_zero)).mpr
    (FiniteField.isSquare_neg_one_iff.mpr (by omega))

private lemma quadraticChar_sub_comm {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : Fintype.card F % 4 = 1) (x y : F) :
    quadraticChar F (y - x) = quadraticChar F (x - y) := by
  rw [← neg_sub x y, ← neg_one_mul (x - y), map_mul, quadraticChar_neg_one_of_mod_four hF, one_mul]

/-- The Jacobsthal matrix over a finite field with `|F| ≡ 1 (mod 4)` is symmetric. -/
lemma jacobsthalMatrix_transpose {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : Fintype.card F % 4 = 1) :
    (jacobsthalMatrix F)ᵀ = jacobsthalMatrix F := by
  ext x y; exact quadraticChar_sub_comm hF x y

/-- Every row of `jacobsthalMatrix F` sums to `0` when `|F| ≡ 1 (mod 4)`. -/
lemma sum_quadraticChar_sub {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : Fintype.card F % 4 = 1) (x : F) :
    ∑ y : F, quadraticChar F (x - y) = 0 := by
  have hchar : ringChar F ≠ 2 := FiniteField.ringChar_ne_two_of_card_mod_four_eq_one hF
  simpa [Equiv.subLeft_apply] using
    (Equiv.sum_comp (Equiv.subLeft x) (fun z : F ↦ quadraticChar F z)).trans
      (quadraticChar_sum_zero hchar)

private lemma quadraticChar_inv_eq {F : Type*} [Field F] [Fintype F] [DecidableEq F] (a : F) :
    quadraticChar F a⁻¹ = quadraticChar F a := by
  by_cases ha : a = 0
  · simp [ha]
  · have hmul : quadraticChar F a⁻¹ * quadraticChar F a = 1 := by
      rw [← map_mul, inv_mul_cancel₀ ha, map_one]
    rcases quadraticChar_dichotomy ha with h | h <;> rw [h] at hmul <;> linarith

/-- Orthogonality of distinct rows of the Jacobsthal matrix:
`∑ y : F, quadraticChar F (x₁ - y) * quadraticChar F (x₂ - y) = -1` for `x₁ ≠ x₂`. -/
lemma sum_quadraticChar_sub_mul {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : Fintype.card F % 4 = 1) {x₁ x₂ : F} (hne : x₁ ≠ x₂) :
    ∑ y : F, quadraticChar F (x₁ - y) * quadraticChar F (x₂ - y) = -1 := by
  have hchar : ringChar F ≠ 2 := FiniteField.ringChar_ne_two_of_card_mod_four_eq_one hF
  have hdrop : ∑ y : F, quadraticChar F (x₁ - y) * quadraticChar F (x₂ - y) =
      ∑ y : {y : F // y ≠ x₂}, quadraticChar F ((x₁ - y.1) * (x₂ - y.1)⁻¹) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x₂), sub_self, MulChar.map_zero, mul_zero,
      zero_add]
    have hsub : ∑ y : {y : F // y ≠ x₂}, quadraticChar F ((x₁ - y.1) * (x₂ - y.1)⁻¹) =
        ∑ y ∈ Finset.univ.erase x₂, quadraticChar F ((x₁ - y) * (x₂ - y)⁻¹) :=
      (Finset.sum_subtype (Finset.univ.erase x₂)
        (fun _ ↦ Finset.mem_erase.trans (and_iff_left (Finset.mem_univ _)))
        (fun y ↦ quadraticChar F ((x₁ - y) * (x₂ - y)⁻¹))).symm
    rw [hsub]
    exact Finset.sum_congr rfl fun y _ ↦ by rw [map_mul, quadraticChar_inv_eq]
  rw [hdrop]
  let e : {y : F // y ≠ x₂} ≃ {z : F // z ≠ 1} :=
    { toFun := fun y ↦ ⟨(x₁ - y.1) * (x₂ - y.1)⁻¹, fun h ↦ by
        have hne0 : x₂ - y.1 ≠ 0 := sub_ne_zero.mpr y.2.symm
        have h1 : x₁ - y.1 = x₂ - y.1 := by
          simpa [mul_assoc, inv_mul_cancel₀ hne0] using congrArg (· * (x₂ - y.1)) h
        exact hne (sub_left_inj.mp h1)⟩
      invFun := fun z ↦ ⟨(z.1 * x₂ - x₁) * (z.1 - 1)⁻¹, fun h ↦ by
        have hz0 : z.1 - 1 ≠ 0 := sub_ne_zero.mpr z.2
        have h1 : z.1 * x₂ - x₁ = x₂ * (z.1 - 1) := by
          simpa [mul_assoc, inv_mul_cancel₀ hz0] using congrArg (· * (z.1 - 1)) h
        exact hne (by linear_combination -h1)⟩
      left_inv := fun y ↦ Subtype.ext <| by
        dsimp only
        have hne0 : x₂ - y.1 ≠ 0 := sub_ne_zero.mpr y.2.symm
        have hne1 : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hne
        have hsub : (x₁ - y.1) * (x₂ - y.1)⁻¹ - 1 = (x₁ - x₂) * (x₂ - y.1)⁻¹ := by
          field_simp [hne0]; ring
        have hnum : (x₁ - y.1) * (x₂ - y.1)⁻¹ * x₂ - x₁ = y.1 * ((x₁ - x₂) * (x₂ - y.1)⁻¹) := by
          field_simp [hne0]; ring
        rw [hsub, hnum, mul_assoc, mul_inv_cancel₀ (mul_ne_zero hne1 (inv_ne_zero hne0)), mul_one]
      right_inv := fun z ↦ Subtype.ext <| by
        dsimp only
        have hz0 : z.1 - 1 ≠ 0 := sub_ne_zero.mpr z.2
        have hne1 : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hne
        have h1 : x₁ - (z.1 * x₂ - x₁) * (z.1 - 1)⁻¹ = z.1 * ((x₁ - x₂) * (z.1 - 1)⁻¹) := by
          field_simp [hz0]; ring
        have h2 : x₂ - (z.1 * x₂ - x₁) * (z.1 - 1)⁻¹ = (x₁ - x₂) * (z.1 - 1)⁻¹ := by
          field_simp [hz0]; ring
        rw [h1, h2, mul_assoc, mul_inv_cancel₀ (mul_ne_zero hne1 (inv_ne_zero hz0)), mul_one] }
  have hcomp := Equiv.sum_comp e (fun z : {z : F // z ≠ 1} ↦ quadraticChar F z.1)
  dsimp only [e, Function.comp_def, Equiv.coe_fn_mk] at hcomp
  rw [hcomp]
  have htot := quadraticChar_sum_zero hchar
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : F)), map_one] at htot
  have hsub1 : ∑ z : {z : F // z ≠ 1}, quadraticChar F z.1 =
      ∑ z ∈ Finset.univ.erase (1 : F), quadraticChar F z :=
    (Finset.sum_subtype _ (fun _ ↦ by simp) _).symm
  rw [hsub1]
  linarith

private lemma sum_quadraticChar_sub_sq {F : Type*} [Field F] [Fintype F] [DecidableEq F] (x : F) :
    ∑ y : F, quadraticChar F (x - y) * quadraticChar F (x - y) = (Fintype.card F : ℤ) - 1 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x), sub_self, MulChar.map_zero, mul_zero,
    zero_add]
  have h1 : ∀ y ∈ Finset.univ.erase x,
      quadraticChar F (x - y) * quadraticChar F (x - y) = 1 := fun y hy ↦ by
    simpa [sq] using quadraticChar_sq_one (sub_ne_zero.mpr (Finset.mem_erase.mp hy).1.symm)
  rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ x),
    Finset.card_univ, nsmul_eq_mul, mul_one]
  have hpos : 1 ≤ Fintype.card F := Fintype.card_pos
  omega

/-- The `(q + 1) × (q + 1)` Paley conference matrix bordered by `0` and all-ones vectors. -/
def paleyConferenceMatrix (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    Matrix (Option F) (Option F) ℤ :=
  Matrix.of fun x y ↦ match x, y with
    | none, none => 0
    | none, some _ => 1
    | some _, none => 1
    | some a, some b => jacobsthalMatrix F a b

private lemma paleyConferenceMatrix_transpose {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : Fintype.card F % 4 = 1) :
    (paleyConferenceMatrix F)ᵀ = paleyConferenceMatrix F := by
  ext x y
  cases x <;> cases y <;>
    simp only [Matrix.transpose_apply, paleyConferenceMatrix, Matrix.of_apply,
      jacobsthalMatrix_apply]
  exact quadraticChar_sub_comm hF _ _

private lemma paleyConferenceMatrix_mul_self {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : Fintype.card F % 4 = 1) :
    paleyConferenceMatrix F * paleyConferenceMatrix F =
      (Fintype.card F : ℤ) • (1 : Matrix (Option F) (Option F) ℤ) := by
  ext x y
  rw [Matrix.mul_apply, Fintype.sum_option]
  cases x with
  | none =>
    cases y with
    | none => simp [paleyConferenceMatrix]
    | some b =>
      simp only [paleyConferenceMatrix, Matrix.of_apply, zero_mul, zero_add, one_mul,
        jacobsthalMatrix_apply, Matrix.smul_apply, Matrix.one_apply, reduceCtorEq, ↓reduceIte,
        smul_zero]
      simpa [quadraticChar_sub_comm hF] using sum_quadraticChar_sub hF b
  | some a =>
    cases y with
    | none =>
      simp only [paleyConferenceMatrix, Matrix.of_apply, mul_zero, zero_add, mul_one,
        jacobsthalMatrix_apply, Matrix.smul_apply, Matrix.one_apply, reduceCtorEq, ↓reduceIte,
        smul_zero]
      exact sum_quadraticChar_sub hF a
    | some b =>
      simp only [paleyConferenceMatrix, Matrix.of_apply, one_mul, jacobsthalMatrix_apply,
        Matrix.smul_apply, Matrix.one_apply, Option.some.injEq, smul_eq_mul]
      by_cases hab : a = b
      · subst hab; simp only [↓reduceIte, mul_one]
        have hsym : ∑ z : F, quadraticChar F (a - z) * quadraticChar F (z - a) =
            ∑ z : F, quadraticChar F (a - z) * quadraticChar F (a - z) :=
          Finset.sum_congr rfl fun z _ ↦ by rw [quadraticChar_sub_comm hF a z]
        rw [hsym, sum_quadraticChar_sub_sq a]; ring
      · simp only [hab, ↓reduceIte, mul_zero]
        have hsym : ∑ z : F, quadraticChar F (a - z) * quadraticChar F (z - b) =
            ∑ z : F, quadraticChar F (a - z) * quadraticChar F (b - z) :=
          Finset.sum_congr rfl fun z _ ↦ by rw [quadraticChar_sub_comm hF b z]
        rw [hsym, sum_quadraticChar_sub_mul hF hab]; ring

/-- The `2(q + 1) × 2(q + 1)` Paley Hadamard matrix over a finite field `F` with `|F| ≡ 1 (mod 4)`,
with `true` representing index `1` and `false` representing index `-1`. -/
def paleyHadamardMatrix (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    Matrix (Option F × Bool) (Option F × Bool) ℤ :=
  (paleyConferenceMatrix F) ⊗ₖ paleyBlockA +
    (1 : Matrix (Option F) (Option F) ℤ) ⊗ₖ paleyBlockB

/-- The Paley Hadamard matrix is symmetric when `|F| ≡ 1 (mod 4)`. -/
lemma paleyHadamardMatrix_transpose {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : Fintype.card F % 4 = 1) :
    (paleyHadamardMatrix F)ᵀ = paleyHadamardMatrix F := by
  ext ⟨x, i⟩ ⟨y, j⟩
  have hR := congrFun (congrFun (paleyConferenceMatrix_transpose hF) x) y
  have hA : paleyBlockA j i = paleyBlockA i j := by cases i <;> cases j <;> decide
  have hB : paleyBlockB j i = paleyBlockB i j := by cases i <;> cases j <;> decide
  simp only [Matrix.transpose_apply, paleyHadamardMatrix, Matrix.add_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply] at hR ⊢
  by_cases hxy : x = y
  · subst hxy; simp [hA, hB]
  · have hyx : y ≠ x := Ne.symm hxy
    simp [hR, hA, hB, hxy, hyx]

/-- The Paley matrix `paleyHadamardMatrix F` is a Hadamard matrix whenever `|F| ≡ 1 (mod 4)`. -/
theorem isHadamard_paleyHadamardMatrix {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : Fintype.card F % 4 = 1) :
    (paleyHadamardMatrix F).IsHadamard := by
  have hA2 : paleyBlockA * paleyBlockA = (2 : ℤ) • (1 : Matrix Bool Bool ℤ) := by
    ext i j; cases i <;> cases j <;> decide
  have hB2 : paleyBlockB * paleyBlockB = (2 : ℤ) • (1 : Matrix Bool Bool ℤ) := by
    ext i j; cases i <;> cases j <;> decide
  have hAB : paleyBlockA * paleyBlockB + paleyBlockB * paleyBlockA = 0 := by
    ext i j; cases i <;> cases j <;> decide
  have hentry : ∀ p q : Option F × Bool, paleyHadamardMatrix F p q ∈ unitary ℤ := by
    rintro ⟨x, i⟩ ⟨y, j⟩
    rw [Unitary.mem_iff_eq_one_or_eq_neg_one]
    simp only [paleyHadamardMatrix, Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
    by_cases hxy : x = y
    · subst hxy
      have h0 : paleyConferenceMatrix F x x = 0 := by cases x <;> simp [paleyConferenceMatrix]
      cases i <;> cases j <;> simp [h0, paleyBlockB]
    · have hR : paleyConferenceMatrix F x y = 1 ∨ paleyConferenceMatrix F x y = -1 := by
        cases x with
        | none => cases y with | none => exact absurd rfl hxy | some _ => exact Or.inl rfl
        | some a =>
          cases y with
          | none => exact Or.inl rfl
          | some b =>
            exact quadraticChar_dichotomy (sub_ne_zero.mpr (fun h ↦ hxy (congrArg some h)))
      rcases hR with hR | hR <;> cases i <;> cases j <;> simp [hxy, hR, paleyBlockA]
  have hH : (paleyHadamardMatrix F)ᴴ = paleyHadamardMatrix F := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using paleyHadamardMatrix_transpose hF
  have hmul : paleyHadamardMatrix F * (paleyHadamardMatrix F)ᴴ =
      (Fintype.card (Option F × Bool) : ℤ) • 1 := by
    rw [hH]
    dsimp only [paleyHadamardMatrix]
    rw [add_mul, mul_add, mul_add, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      paleyConferenceMatrix_mul_self hF, hA2, hB2]
    simp only [mul_one, one_mul]
    have hcross : paleyConferenceMatrix F ⊗ₖ (paleyBlockA * paleyBlockB) +
        paleyConferenceMatrix F ⊗ₖ (paleyBlockB * paleyBlockA) = 0 := by
      rw [← Matrix.kronecker_add, hAB, Matrix.kronecker_zero]
    have hcard : (Fintype.card (Option F × Bool) : ℤ) = (Fintype.card F : ℤ) * 2 + 2 := by
      simp [Fintype.card_prod, Fintype.card_option]; ring
    rw [hcard]
    calc ((Fintype.card F : ℤ) • (1 : Matrix (Option F) (Option F) ℤ)) ⊗ₖ
            ((2 : ℤ) • (1 : Matrix Bool Bool ℤ)) +
          paleyConferenceMatrix F ⊗ₖ (paleyBlockA * paleyBlockB) +
          (paleyConferenceMatrix F ⊗ₖ (paleyBlockB * paleyBlockA) +
            (1 : Matrix (Option F) (Option F) ℤ) ⊗ₖ ((2 : ℤ) • (1 : Matrix Bool Bool ℤ)))
        = (((Fintype.card F : ℤ) * 2) • (1 : Matrix (Option F × Bool) (Option F × Bool) ℤ) +
            (2 : ℤ) • (1 : Matrix (Option F × Bool) (Option F × Bool) ℤ)) +
          (paleyConferenceMatrix F ⊗ₖ (paleyBlockA * paleyBlockB) +
            paleyConferenceMatrix F ⊗ₖ (paleyBlockB * paleyBlockA)) := by
          rw [Matrix.smul_kronecker, Matrix.kronecker_smul, Matrix.one_kronecker_one, smul_smul]
          abel
      _ = ((Fintype.card F : ℤ) * 2 + 2) • 1 := by rw [hcross, add_zero, ← add_smul]
  refine ⟨hentry, hmul, ?_⟩
  rw [hH] at hmul ⊢; exact hmul

/-- The normalized symmetric `2(q + 1) × 2(q + 1)` Paley Hadamard matrix obtained by negating row
and column `(none, false)` and moving `(none, true)` to the distinguished border index `none`. -/
def paleyNormalizedHadamard (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    Matrix (Option (Option (F × Bool))) (Option (Option (F × Bool))) ℤ :=
  Matrix.of fun p q ↦
    paleySign (paleyIndexEquiv F p) *
      paleyHadamardMatrix F (paleyIndexEquiv F p) (paleyIndexEquiv F q) *
      paleySign (paleyIndexEquiv F q)

/-- `paleyNormalizedHadamard F` is symmetric when `|F| ≡ 1 (mod 4)`. -/
lemma paleyNormalizedHadamard_transpose {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : Fintype.card F % 4 = 1) :
    (paleyNormalizedHadamard F)ᵀ = paleyNormalizedHadamard F := by
  ext p q
  simp only [Matrix.transpose_apply, paleyNormalizedHadamard, Matrix.of_apply]
  have h := congrFun (congrFun (paleyHadamardMatrix_transpose hF) (paleyIndexEquiv F p))
    (paleyIndexEquiv F q)
  simp only [Matrix.transpose_apply] at h
  rw [← h]; ring

private lemma isHadamard_diag_scale {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℤ} (hM : M.IsHadamard) (s : ι → ℤ) (hs : ∀ i, s i * s i = 1) :
    (Matrix.of fun i j ↦ s i * M i j * s j).IsHadamard := by
  have hs_mem : ∀ i, s i ∈ unitary ℤ := fun i ↦
    Unitary.mem_iff_eq_one_or_eq_neg_one.mpr (sq_eq_one_iff.mp (by simpa [sq] using hs i))
  refine ⟨fun i j ↦ mul_mem (mul_mem (hs_mem i) (hM.apply_mem i j)) (hs_mem j), ?_, ?_⟩
  · ext i k
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial, Matrix.of_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    have hrew : ∑ j : ι, (s i * M i j * s j) * (s k * M k j * s j) =
        s i * s k * ∑ j : ι, M i j * M k j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      calc (s i * M i j * s j) * (s k * M k j * s j)
          = s i * s k * (M i j * M k j) * (s j * s j) := by ring
        _ = s i * s k * (M i j * M k j) := by rw [hs j, mul_one]
    have hM_ik := congrFun (congrFun hM.mul_conjTranspose i) k
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul] at hM_ik
    rw [hrew, hM_ik]; by_cases hik : i = k <;> simp [hik, hs]
  · ext i k
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial, Matrix.of_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    have hrew : ∑ j : ι, (s j * M j i * s i) * (s j * M j k * s k) =
        s i * s k * ∑ j : ι, M j i * M j k := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      calc (s j * M j i * s i) * (s j * M j k * s k)
          = s i * s k * (M j i * M j k) * (s j * s j) := by ring
        _ = s i * s k * (M j i * M j k) := by rw [hs j, mul_one]
    have hM_ik := congrFun (congrFun hM.conjTranspose_mul i) k
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul] at hM_ik
    rw [hrew, hM_ik]; by_cases hik : i = k <;> simp [hik, hs]

/-- `paleyNormalizedHadamard F` is a normalized Hadamard matrix whenever `|F| ≡ 1 (mod 4)`. -/
theorem isNormalizedHadamard_paleyNormalizedHadamard {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (hF : Fintype.card F % 4 = 1) :
    IsNormalizedHadamard (paleyNormalizedHadamard F) := by
  have hscaled := isHadamard_diag_scale (isHadamard_paleyHadamardMatrix hF) paleySign paleySign_sq
  have hhad : (paleyNormalizedHadamard F).IsHadamard := by
    have hsub : paleyNormalizedHadamard F =
        (Matrix.of fun p q : Option F × Bool ↦
          paleySign p * paleyHadamardMatrix F p q * paleySign q).submatrix
          (paleyIndexEquiv F) (paleyIndexEquiv F) := by ext p q; rfl
    rw [hsub, Matrix.isHadamard_submatrix_equiv_iff]; exact hscaled
  have hrow : ∀ q : Option (Option (F × Bool)), paleyNormalizedHadamard F none q = 1 := by
    rintro (_ | _ | ⟨y, _ | _⟩) <;>
      simp [paleyNormalizedHadamard, paleyIndexEquiv, paleySign, paleyHadamardMatrix,
        paleyConferenceMatrix, paleyBlockA, paleyBlockB]
  refine ⟨hhad, hrow, fun p ↦ ?_⟩
  have hsym := congrFun (congrFun (paleyNormalizedHadamard_transpose hF) none) p
  simp only [Matrix.transpose_apply] at hsym
  rw [hsym]; exact hrow p

/-- Points of the Paley Hadamard design `HD(q)`: `⟨none⟩` represents `∞`, `⟨some (x, true)⟩`
represents `(x, 1)`, and `⟨some (x, false)⟩` represents `(x, -1)`. -/
abbrev PaleyDesignPoint (F : Type*) [Field F] [Fintype F] [DecidableEq F] :=
  HadamardPoint (paleyNormalizedHadamard F)

/-- Blocks of the Paley Hadamard design `HD(q)`. -/
abbrev PaleyDesignBlock (F : Type*) [Field F] [Fintype F] [DecidableEq F] :=
  HadamardBlock (paleyNormalizedHadamard F)

/-- Cardinality of the point set of `HD(q)`: `2q + 1`. -/
lemma card_paleyDesignPoint {F : Type*} [Field F] [Fintype F] [DecidableEq F] :
    Fintype.card (PaleyDesignPoint F) = 2 * Fintype.card F + 1 := by
  simp [PaleyDesignPoint, Fintype.card_option, Fintype.card_prod]; ring

/-- `HD(q)` is a symmetric `(2q + 1, q, (q - 1) / 2)`-block design whenever `|F| ≡ 1 (mod 4)`. -/
theorem isBlockDesign_paleyDesign {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : Fintype.card F % 4 = 1) :
    IsBlockDesign (PaleyDesignPoint F) (PaleyDesignBlock F)
      (Fintype.card F) ((Fintype.card F - 1) / 2) := by
  have h1 : 1 < Fintype.card F := Fintype.one_lt_card
  set u : ℕ := (Fintype.card F + 1) / 2
  have h4u : Fintype.card (Option (F × Bool)) = 4 * u - 1 := by
    simp [Fintype.card_option, Fintype.card_prod]; omega
  have h := isBlockDesign_hadamardBlock (u := u) (by omega)
    (isNormalizedHadamard_paleyNormalizedHadamard hF) h4u
  rwa [show 2 * u - 1 = Fintype.card F by omega,
    show u - 1 = (Fintype.card F - 1) / 2 by omega] at h

/-- Explicit description of the block `B_∞` of `HD(q)`: `B_∞ = F × {-1}`. -/
lemma mem_paleyDesignBlock_none_iff {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (p : PaleyDesignPoint F) :
    p ∈ (⟨none⟩ : PaleyDesignBlock F) ↔ ∃ y : F, p = ⟨some (y, false)⟩ := by
  rw [mem_hadamardBlock_iff]
  simp only [HadamardPoint.ext_iff]
  rcases p with ⟨_ | ⟨y, _ | _⟩⟩ <;>
    simp [paleyNormalizedHadamard, paleyIndexEquiv, paleySign,
      paleyHadamardMatrix, paleyConferenceMatrix, paleyBlockA, paleyBlockB]

/-- Explicit description of the block `B_{(x, 1)}` of `HD(q)`:
`B_{(x, 1)} = {(y, i) | χ(x - y) = 1} ∪ {(x, 1)}`. -/
lemma mem_paleyDesignBlock_true_iff {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : Fintype.card F % 4 = 1) (p : PaleyDesignPoint F) (x : F) :
    p ∈ (⟨some (x, true)⟩ : PaleyDesignBlock F) ↔
      (∃ (y : F) (i : Bool), p = ⟨some (y, i)⟩ ∧ quadraticChar F (x - y) = 1) ∨
        p = ⟨some (x, true)⟩ := by
  rw [mem_hadamardBlock_iff]
  simp only [HadamardPoint.ext_iff]
  rcases p with ⟨_ | ⟨y, b⟩⟩
  · simp [paleyNormalizedHadamard, paleyIndexEquiv, paleySign,
      paleyHadamardMatrix, paleyConferenceMatrix, paleyBlockA, paleyBlockB]
  · by_cases hyx : y = x
    · subst hyx
      cases b <;>
        simp [paleyNormalizedHadamard, paleyIndexEquiv, paleySign,
          paleyHadamardMatrix, paleyConferenceMatrix, paleyBlockA, paleyBlockB]
    · have hne : (some y : Option F) ≠ some x := fun h ↦ hyx (Option.some.inj h)
      have hcomm : quadraticChar F (y - x) = quadraticChar F (x - y) :=
        quadraticChar_sub_comm hF x y
      cases b
      · simp [-quadraticChar_apply, paleyNormalizedHadamard,
          paleyIndexEquiv, paleySign, paleyHadamardMatrix, paleyConferenceMatrix, paleyBlockA,
          paleyBlockB, hne, hcomm]
      · simp [-quadraticChar_apply, paleyNormalizedHadamard,
          paleyIndexEquiv, paleySign, paleyHadamardMatrix, paleyConferenceMatrix, paleyBlockA,
          paleyBlockB, hne, hyx, hcomm]

/-- Explicit description of the block `B_{(x, -1)}` of `HD(q)`:
`B_{(x, -1)} = {(y, 1) | χ(y - x) = 1} ∪ {(y, -1) | χ(y - x) = -1} ∪ {∞}`. -/
lemma mem_paleyDesignBlock_false_iff {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (p : PaleyDesignPoint F) (x : F) :
    p ∈ (⟨some (x, false)⟩ : PaleyDesignBlock F) ↔
      (∃ y : F, p = ⟨some (y, true)⟩ ∧ quadraticChar F (y - x) = 1) ∨
        (∃ y : F, p = ⟨some (y, false)⟩ ∧ quadraticChar F (y - x) = -1) ∨
        p = ⟨none⟩ := by
  rw [mem_hadamardBlock_iff]
  simp only [HadamardPoint.ext_iff]
  rcases p with ⟨_ | ⟨y, b⟩⟩
  · simp [paleyNormalizedHadamard, paleyIndexEquiv, paleySign,
      paleyHadamardMatrix, paleyConferenceMatrix, paleyBlockA, paleyBlockB]
  · by_cases hyx : y = x
    · subst hyx
      cases b <;>
        simp [paleyNormalizedHadamard, paleyIndexEquiv, paleySign,
          paleyHadamardMatrix, paleyConferenceMatrix, paleyBlockA, paleyBlockB]
    · have hne : (some y : Option F) ≠ some x := fun h ↦ hyx (Option.some.inj h)
      cases b <;>
        simp [paleyNormalizedHadamard, paleyIndexEquiv, paleySign,
          paleyHadamardMatrix, paleyConferenceMatrix, paleyBlockA, paleyBlockB, hne,
          neg_eq_iff_eq_neg]

/-- Canonical polarity `P ↦ B_P` of the Paley Hadamard design `HD(q)`. -/
def paleyPolarity (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (hF : Fintype.card F % 4 = 1) :
    Configuration.Iso (PaleyDesignPoint F) (PaleyDesignBlock F)
      (Configuration.Dual (PaleyDesignBlock F)) (Configuration.Dual (PaleyDesignPoint F)) :=
  hadamardPolarity (paleyNormalizedHadamard F) (paleyNormalizedHadamard_transpose hF)

end PaleyDesign

/-! ### Polarity Cocliques and Edge-Dominating Sets of `HD(q)` -/

section PaleyPolarityAndCliques

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- `paleyPolarity F hF` is an involutionary polarity of `HD(q)`. -/
lemma isPolarity_paleyPolarity (hF : Fintype.card F % 4 = 1) :
    IsPolarity (paleyPolarity F hF) :=
  isPolarity_hadamardPolarity _ _

private lemma polarityAdj_paleyPolarity_iff (hF : Fintype.card F % 4 = 1)
    {p q : PaleyDesignPoint F} :
    polarityAdj (paleyPolarity F hF) p q ↔ p ∈ (⟨q.val⟩ : PaleyDesignBlock F) := Iff.rfl

/-- Exact characterization of polarity cocliques in `HD(q)`: a point set `C` is a polarity coclique
if and only if `C = {∞}` or `C = K × {-1}` for a clique `K` in `FiniteField.paleyGraph F hF`. -/
theorem isPolarityCoclique_paleyPolarity_iff (hF : Fintype.card F % 4 = 1)
    (C : Set (PaleyDesignPoint F)) :
    IsPolarityCoclique (paleyPolarity F hF) C ↔
      C = {⟨none⟩} ∨
        ∃ K : Set F, (FiniteField.paleyGraph F hF).IsClique K ∧
          C = (fun x : F ↦ (⟨some (x, false)⟩ : PaleyDesignPoint F)) '' K := by
  constructor
  · intro hC
    have hnot_true : ∀ x : F, (⟨some (x, true)⟩ : PaleyDesignPoint F) ∉ C := fun x hx ↦
      hC _ hx _ hx ((polarityAdj_paleyPolarity_iff hF).mpr
        ((mem_paleyDesignBlock_true_iff hF _ x).mpr (Or.inr rfl)))
    by_cases hnone : (⟨none⟩ : PaleyDesignPoint F) ∈ C
    · left; ext p; simp only [Set.mem_singleton_iff]
      refine ⟨fun hp ↦ ?_, fun hp ↦ hp ▸ hnone⟩
      rcases p with ⟨_ | ⟨x, _ | _⟩⟩
      · rfl
      · exact False.elim (hC ⟨none⟩ hnone ⟨some (x, false)⟩ hp
          ((polarityAdj_paleyPolarity_iff hF).mpr
            ((mem_paleyDesignBlock_false_iff ⟨none⟩ x).mpr (Or.inr (Or.inr rfl)))))
      · exact False.elim (hnot_true x hp)
    · right
      refine ⟨{x : F | (⟨some (x, false)⟩ : PaleyDesignPoint F) ∈ C}, ?_, ?_⟩
      · intro x hx y hy hxy
        rw [FiniteField.paleyGraph_adj_iff_quadraticChar_eq_one hF]
        have hnotinc : ¬ (⟨some (x, false)⟩ : PaleyDesignPoint F) ∈
            (⟨some (y, false)⟩ : PaleyDesignBlock F) :=
          fun h ↦ hC _ hx _ hy ((polarityAdj_paleyPolarity_iff hF).mpr h)
        rw [mem_paleyDesignBlock_false_iff] at hnotinc
        exact (quadraticChar_dichotomy (sub_ne_zero.mpr hxy)).resolve_right fun h ↦
          hnotinc (Or.inr (Or.inl ⟨x, rfl, h⟩))
      · ext p; simp only [Set.mem_image]
        refine ⟨fun hp ↦ ?_, fun ⟨x, hx, h⟩ ↦ h ▸ hx⟩
        rcases p with ⟨_ | ⟨x, _ | _⟩⟩
        · exact False.elim (hnone hp)
        · exact ⟨x, hp, rfl⟩
        · exact False.elim (hnot_true x hp)
  · rintro (rfl | ⟨K, hK, rfl⟩)
    · intro p hp q hq hadj
      rw [Set.mem_singleton_iff] at hp hq; subst hp; subst hq
      have hmem : (⟨none⟩ : PaleyDesignPoint F) ∈ (⟨none⟩ : PaleyDesignBlock F) :=
        (polarityAdj_paleyPolarity_iff hF).mp hadj
      rcases (mem_paleyDesignBlock_none_iff (F := F) ⟨none⟩).mp hmem with ⟨_, h⟩
      cases congrArg HadamardPoint.val h
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hadj
      have hmem : (⟨some (x, false)⟩ : PaleyDesignPoint F) ∈
          (⟨some (y, false)⟩ : PaleyDesignBlock F) :=
        (polarityAdj_paleyPolarity_iff hF).mp hadj
      rcases (mem_paleyDesignBlock_false_iff ⟨some (x, false)⟩ y).mp hmem with
          ⟨_, h, _⟩ | ⟨z, h, hχ⟩ | h
      · cases congrArg HadamardPoint.val h
      · obtain rfl : x = z :=
          (Prod.mk.inj (Option.some.inj (congrArg HadamardPoint.val h))).1
        have hxy : x ≠ y := by intro heq; subst heq; simp at hχ
        have h1 := (FiniteField.paleyGraph_adj_iff_quadraticChar_eq_one hF).mp (hK hx hy hxy)
        omega
      · cases congrArg HadamardPoint.val h

/-- Every clique `C` in the Paley graph of order `q ≥ 101` yields an edge-dominating set of the
Levi incidence graph of `HD(q)` of exact cardinality `2q + 1 - |C|`. -/
theorem exists_isEdgeDominatingSet_paleyDesign_of_isClique
    (hF : Fintype.card F % 4 = 1) (hq : 101 ≤ Fintype.card F)
    {C : Finset F} (hC : (FiniteField.paleyGraph F hF).IsClique (C : Set F)) :
    ∃ Γ : Finset (Sym2 (PaleyDesignPoint F ⊕ PaleyDesignBlock F)),
      (Configuration.leviGraph (PaleyDesignPoint F) (PaleyDesignBlock F)).IsEdgeDominatingSet
        (Γ : Set (Sym2 (PaleyDesignPoint F ⊕ PaleyDesignBlock F))) ∧
        Γ.card = 2 * Fintype.card F + 1 - C.card := by
  classical
  have : IsBlockDesign (PaleyDesignPoint F) (PaleyDesignBlock F)
      (Fintype.card F) ((Fintype.card F - 1) / 2) := isBlockDesign_paleyDesign hF
  let f : F → PaleyDesignPoint F := fun x ↦ ⟨some (x, false)⟩
  have hf_inj : Function.Injective f := fun _ _ h ↦
    (Prod.mk.inj (Option.some.inj (HadamardPoint.ext_iff.mp h))).1
  let X : Finset (PaleyDesignPoint F) := C.image f
  have hXcoclique : IsPolarityCoclique (paleyPolarity F hF) (X : Set (PaleyDesignPoint F)) :=
    (isPolarityCoclique_paleyPolarity_iff hF _).mpr (Or.inr ⟨(C : Set F), hC, by simp [X, f]⟩)
  let Y : Finset (PaleyDesignBlock F) :=
    X.image fun p ↦ Dual.ofDual ((paleyPolarity F hF).pointEquiv p)
  have hXY : IsEquinumerousIncidenceFree X Y :=
    isEquinumerousIncidenceFree_of_polarity_coclique hXcoclique
  obtain ⟨e, he⟩ := exists_perfect_matching_compl_of_symmetric_design
    (P := PaleyDesignPoint F) (L := PaleyDesignBlock F)
    (k := Fintype.card F) (lam := (Fintype.card F - 1) / 2)
    (by simp) (by omega) (by omega) hXY
  let g : {p : PaleyDesignPoint F // p ∉ X} → Sym2 (PaleyDesignPoint F ⊕ PaleyDesignBlock F) :=
    fun p ↦ s(Sum.inl p.1, Sum.inr (e p).1)
  have hg_inj : Function.Injective g := fun a b hab ↦ by
    have hmem : (Sum.inl a.1 : PaleyDesignPoint F ⊕ PaleyDesignBlock F) ∈ g b := by
      rw [← hab]; exact Sym2.mem_mk_left _ _
    rcases Sym2.mem_iff.mp hmem with h | h
    · exact Subtype.ext (Sum.inl.inj h)
    · exact False.elim (Sum.inl_ne_inr h)
  refine ⟨Finset.univ.image g, ?_, ?_⟩
  · have hcoe : ((Finset.univ.image g : Finset _) : Set _) =
        Set.range fun p : ({p : PaleyDesignPoint F | p ∉ X} : Set (PaleyDesignPoint F)) ↦
          s(Sum.inl p.1, Sum.inr (e ⟨p.1, p.2⟩).1) := by ext z; simp [g]
    rw [hcoe]
    exact SimpleGraph.isEdgeDominatingSet_of_bipartite_inj
      (G := leviGraph (PaleyDesignPoint F) (PaleyDesignBlock F))
      (fun _ _ ↦ not_leviGraph_adj_inl_inl) (fun _ _ ↦ not_leviGraph_adj_inr_inr)
      (S := {p : PaleyDesignPoint F | p ∉ X}) (f := fun p ↦ (e ⟨p.1, p.2⟩).1)
      (fun a b hab ↦ Subtype.ext (congrArg Subtype.val (e.injective (Subtype.ext hab))))
      (fun p ↦ leviGraph_adj_inl_inr.mpr (he ⟨p.1, p.2⟩))
      (fun p l hadj ↦ by
        by_cases hp : p ∈ X
        · right
          have hlY : l ∉ Y := fun hl ↦
            hXY.1 p (Finset.mem_coe.mpr hp) l (Finset.mem_coe.mpr hl) hadj
          exact ⟨⟨(e.symm ⟨l, hlY⟩).1, (e.symm ⟨l, hlY⟩).2⟩,
            congrArg Subtype.val (e.apply_symm_apply ⟨l, hlY⟩)⟩
        · exact Or.inl hp)
  · rw [Finset.card_image_of_injective _ hg_inj, Finset.card_univ, Fintype.card_subtype_compl,
      Fintype.card_coe, card_paleyDesignPoint, Finset.card_image_of_injective C hf_inj]

/-- Edge-domination upper bound for `HD(q)` from a Paley clique `C` (`q ≥ 101`). -/
theorem edgeDominationNumber_paleyDesign_le_of_isClique
    (hF : Fintype.card F % 4 = 1) (hq : 101 ≤ Fintype.card F)
    {C : Finset F} (hC : (FiniteField.paleyGraph F hF).IsClique (C : Set F)) :
    edgeDominationNumber (PaleyDesignPoint F) (PaleyDesignBlock F) ≤
      2 * Fintype.card F + 1 - C.card := by
  obtain ⟨Γ, hΓ, hΓcard⟩ := exists_isEdgeDominatingSet_paleyDesign_of_isClique hF hq hC
  exact hΓcard ▸ (leviGraph _ _).edgeDominationNumber_le_of_isEdgeDominatingSet hΓ

/-! ### Square-Order Subfield Cliques and `2q - Θ(√q)` Bounds -/

omit [DecidableEq F] in
/-- Every subfield `K` of cardinality `r` in a finite field `F` of odd square order `r ^ 2` forms
a clique in `FiniteField.paleyGraph F hF`. -/
theorem isClique_paleyGraph_of_subfield (hF : Fintype.card F % 4 = 1)
    {r : ℕ} (hr : Fintype.card F = r ^ 2) (K : Subfield F) (hK : Nat.card K = r) :
    (FiniteField.paleyGraph F hF).IsClique (K : Set F) := by
  have hchar : ringChar F ≠ 2 := FiniteField.ringChar_ne_two_of_card_mod_four_eq_one hF
  have hr_odd : r % 2 = 1 := by
    by_contra hne
    rcases Nat.dvd_of_mod_eq_zero (by omega : r % 2 = 0) with ⟨m, rfl⟩
    have h4 : (2 * m) ^ 2 % 4 = 0 := by
      rw [show (2 * m) ^ 2 = 4 * m ^ 2 by ring, Nat.mul_mod_right]
    omega
  have hr_ge : 3 ≤ r := by
    have h1 : 1 < Fintype.card F := Fintype.one_lt_card
    have hr2 : 1 < r ^ 2 := hr ▸ h1
    have hr1 : 1 < r := by nlinarith
    omega
  intro a ha b hb hab
  rw [FiniteField.paleyGraph_adj_iff]
  refine ⟨hab, ?_⟩
  have hsub_ne : a - b ≠ 0 := sub_ne_zero.mpr hab
  rw [FiniteField.isSquare_iff hchar hsub_ne]
  let _ : Fintype K := Fintype.ofFinite K
  have hpow : (a - b) ^ r = a - b := by
    have h := congrArg Subtype.val (FiniteField.pow_card (⟨a - b, K.sub_mem ha hb⟩ : K))
    rw [← Nat.card_eq_fintype_card, hK] at h; simpa using h
  have hpow1 : (a - b) ^ (r - 1) = 1 := by
    apply mul_right_cancel₀ hsub_ne
    rw [← pow_succ, Nat.sub_add_cancel (by omega), hpow, one_mul]
  have hhalf : Fintype.card F / 2 = (r - 1) * ((r + 1) / 2) := by
    rw [hr]
    obtain ⟨m, rfl⟩ : ∃ m, r = 2 * m + 1 := ⟨r / 2, by omega⟩
    rw [show (2 * m + 1) ^ 2 = 2 * (2 * m * (m + 1)) + 1 by ring,
      show (2 * m + 1 + 1) / 2 = m + 1 by omega,
      show 2 * m + 1 - 1 = 2 * m by omega]
    omega
  rw [hhalf, pow_mul, hpow1, one_pow]

omit [DecidableEq F] in
/-- Every finite field `F` of odd square cardinality `r ^ 2` contains a clique of cardinality `r`
in `FiniteField.paleyGraph F hF` (realized by its unique subfield of order `r`). -/
theorem exists_paleyGraph_clique_of_card_eq_sq (hF : Fintype.card F % 4 = 1)
    {r : ℕ} (hr : Fintype.card F = r ^ 2) :
    ∃ C : Finset F, (FiniteField.paleyGraph F hF).IsClique (C : Set F) ∧ C.card = r := by
  classical
  set p : ℕ := ringChar F
  have hp_prime : Fact (Nat.Prime p) := ⟨CharP.char_is_prime F p⟩
  have : CharP F p := ringChar.charP F
  let _ : Algebra (ZMod p) F := ZMod.algebra F p
  set d : ℕ := Module.finrank (ZMod p) F
  have hcard_pd : p ^ d = r ^ 2 := by
    have h1 : Nat.card F = Nat.card (ZMod p) ^ d := Module.natCard_eq_pow_finrank (K := ZMod p)
    rw [Nat.card_eq_fintype_card, Nat.card_zmod, hr] at h1; exact h1.symm
  set k : ℕ := r.factorization p
  have hd_eq : d = 2 * k := by
    have hfac := congrArg (fun n : ℕ ↦ n.factorization p) hcard_pd
    simpa [Nat.factorization_pow, hp_prime.out.factorization_self] using hfac
  have hpk_eq : p ^ k = r := (Nat.pow_left_inj (by decide : 2 ≠ 0)).mp <| by
    rw [← pow_mul, mul_comm k 2, ← hd_eq, hcard_pd]
  let K : Subfield F := (IntermediateField.frobeniusPow (ZMod p) F k).toSubfield
  have hK_card : Nat.card K = r := by
    change Nat.card (IntermediateField.frobeniusPow (ZMod p) F k) = r
    rw [IntermediateField.natCard_frobeniusPow_of_dvd (hd := ⟨2, by omega⟩), Nat.card_zmod, hpk_eq]
  refine ⟨Finset.univ.filter (· ∈ K), ?_, ?_⟩
  · have hcoe : ((Finset.univ.filter (· ∈ K) : Finset F) : Set F) = (K : Set F) := by ext; simp
    exact hcoe ▸ isClique_paleyGraph_of_subfield hF hr K hK_card
  · rw [← hK_card, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Two-sided edge-domination bounds for `HD(q)` when `q = r ^ 2 ≥ 101` is an odd square:
`2q - √(2(q + 1)) ≤ γ_e(HD(q)) ≤ 2q + 1 - √q`. -/
theorem edgeDominationNumber_paleyDesign_bounds_of_sq (hF : Fintype.card F % 4 = 1)
    {r : ℕ} (hr : Fintype.card F = r ^ 2) (hq : 101 ≤ Fintype.card F) :
    2 * (Fintype.card F : ℝ) - Real.sqrt (2 * ((Fintype.card F : ℝ) + 1)) ≤
        (edgeDominationNumber (PaleyDesignPoint F) (PaleyDesignBlock F) : ℝ) ∧
      (edgeDominationNumber (PaleyDesignPoint F) (PaleyDesignBlock F) : ℝ) ≤
        2 * (Fintype.card F : ℝ) + 1 - Real.sqrt (Fintype.card F : ℝ) := by
  have : IsBlockDesign (PaleyDesignPoint F) (PaleyDesignBlock F)
      (Fintype.card F) ((Fintype.card F - 1) / 2) := isBlockDesign_paleyDesign hF
  set q : ℕ := Fintype.card F
  set u : ℕ := (q + 1) / 2
  have h4u : Fintype.card (PaleyDesignPoint F) = 4 * u - 1 := by rw [card_paleyDesignPoint]; omega
  have : IsBlockDesign (PaleyDesignPoint F) (PaleyDesignBlock F) (2 * u - 1) (u - 1) := by
    rwa [show 2 * u - 1 = q by omega, show u - 1 = (q - 1) / 2 by omega]
  have hlower := edgeDominationNumber_ge_of_hadamard_design
    (P := PaleyDesignPoint F) (L := PaleyDesignBlock F) (by omega) h4u
    ((card_hadamardBlock _).trans (by simp [Fintype.card_option, Fintype.card_prod]; omega))
  have hu_real : (u : ℝ) = ((q : ℝ) + 1) / 2 := by
    have h2r : (2 : ℝ) * (u : ℝ) = (q : ℝ) + 1 := by exact_mod_cast (show 2 * u = q + 1 by omega)
    linarith
  have h2sqrt : 2 * Real.sqrt (u : ℝ) = Real.sqrt (2 * ((q : ℝ) + 1)) := by
    have h4 : (2 : ℝ) = Real.sqrt (2 ^ 2) := (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)).symm
    rw [hu_real]
    calc 2 * Real.sqrt (((q : ℝ) + 1) / 2)
        = Real.sqrt (2 ^ 2) * Real.sqrt (((q : ℝ) + 1) / 2) := by rw [← h4]
      _ = Real.sqrt (2 ^ 2 * (((q : ℝ) + 1) / 2)) :=
          (Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2 ^ 2) _).symm
      _ = Real.sqrt (2 * ((q : ℝ) + 1)) := by congr 1; ring
  have hfrac_le : 1 / (Real.sqrt (u : ℝ) + 1) ≤ 1 :=
    (div_le_one (by positivity)).mpr (by linarith [Real.sqrt_nonneg (u : ℝ)])
  rw [hu_real] at hfrac_le
  have hlow : 2 * (q : ℝ) - Real.sqrt (2 * ((q : ℝ) + 1)) ≤
      (edgeDominationNumber (PaleyDesignPoint F) (PaleyDesignBlock F) : ℝ) := by
    rw [h2sqrt, hu_real] at hlower; linarith
  obtain ⟨C, hCclique, hCcard⟩ := exists_paleyGraph_clique_of_card_eq_sq hF hr
  have hup_nat : edgeDominationNumber (PaleyDesignPoint F) (PaleyDesignBlock F) ≤ 2 * q + 1 - r :=
    hCcard ▸ edgeDominationNumber_paleyDesign_le_of_isClique hF hq hCclique
  have hsqrt_q : Real.sqrt (q : ℝ) = (r : ℝ) := by
    rw [show (q : ℝ) = (r : ℝ) ^ 2 by exact_mod_cast hr, Real.sqrt_sq (Nat.cast_nonneg r)]
  have hup : (edgeDominationNumber (PaleyDesignPoint F) (PaleyDesignBlock F) : ℝ) ≤
      2 * (q : ℝ) + 1 - Real.sqrt (q : ℝ) := by
    have hcast : (edgeDominationNumber (PaleyDesignPoint F) (PaleyDesignBlock F) : ℝ) ≤
        ((2 * q + 1 - r : ℕ) : ℝ) := by exact_mod_cast hup_nat
    rw [Nat.cast_sub (by nlinarith : r ≤ 2 * q + 1)] at hcast
    push_cast at hcast; rw [hsqrt_q]; linarith
  exact ⟨hlow, hup⟩

/-- Concrete `Θ(√q)` estimate for `2q - γ_e(HD(q))` over every finite field of odd square
cardinality `q ≥ 101`: `(1 / 2) * √q ≤ 2q - γ_e(HD(q)) ≤ 2 * √q`. -/
theorem edgeDominationNumber_paleyDesign_theta_sqrt (hF : Fintype.card F % 4 = 1)
    {r : ℕ} (hr : Fintype.card F = r ^ 2) (hq : 101 ≤ Fintype.card F) :
    (1 / 2 : ℝ) * Real.sqrt (Fintype.card F : ℝ) ≤
        2 * (Fintype.card F : ℝ) -
          (edgeDominationNumber (PaleyDesignPoint F) (PaleyDesignBlock F) : ℝ) ∧
      2 * (Fintype.card F : ℝ) -
          (edgeDominationNumber (PaleyDesignPoint F) (PaleyDesignBlock F) : ℝ) ≤
        2 * Real.sqrt (Fintype.card F : ℝ) := by
  obtain ⟨hlow, hup⟩ := edgeDominationNumber_paleyDesign_bounds_of_sq hF hr hq
  have hr_real : (11 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show 11 ≤ r by nlinarith)
  have hq_real : (101 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast hq
  have hsqrt_q : Real.sqrt (Fintype.card F : ℝ) = (r : ℝ) := by
    rw [show (Fintype.card F : ℝ) = (r : ℝ) ^ 2 by exact_mod_cast hr,
      Real.sqrt_sq (Nat.cast_nonneg r)]
  have hsqrt_le : Real.sqrt (2 * ((Fintype.card F : ℝ) + 1)) ≤
      2 * Real.sqrt (Fintype.card F : ℝ) := by
    have h4 : (2 : ℝ) = Real.sqrt (2 ^ 2) := (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)).symm
    calc Real.sqrt (2 * ((Fintype.card F : ℝ) + 1))
        ≤ Real.sqrt (2 ^ 2 * (Fintype.card F : ℝ)) := Real.sqrt_le_sqrt (by linarith)
      _ = Real.sqrt (2 ^ 2) * Real.sqrt (Fintype.card F : ℝ) :=
          Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2 ^ 2) _
      _ = 2 * Real.sqrt (Fintype.card F : ℝ) := by rw [← h4]
  exact ⟨by rw [hsqrt_q] at hup ⊢; linarith, by linarith⟩

end PaleyPolarityAndCliques

/-! ### Concrete Non-Vacuity Witnesses -/

section ConcreteWitnesses

/-- Concrete witness on `ZMod 5`: `HD(5)` is a symmetric `(11, 5, 2)` Hadamard design with a
polarity coclique of size `2` lifted from the Paley clique `{0, 1}`. -/
theorem paleyDesign_zmod5_witness :
    have _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    IsBlockDesign (PaleyDesignPoint (ZMod 5)) (PaleyDesignBlock (ZMod 5)) 5 2 ∧
      IsPolarityCoclique (paleyPolarity (ZMod 5) (by decide))
        ((({(0 : ZMod 5), 1} : Finset (ZMod 5)).image fun x ↦
          (⟨some (x, false)⟩ : PaleyDesignPoint (ZMod 5))) :
          Set (PaleyDesignPoint (ZMod 5))) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hF : Fintype.card (ZMod 5) % 4 = 1 := by decide
  refine ⟨by simpa [ZMod.card] using isBlockDesign_paleyDesign (F := ZMod 5) hF, ?_⟩
  rw [isPolarityCoclique_paleyPolarity_iff hF]
  refine Or.inr ⟨({(0 : ZMod 5), 1} : Finset (ZMod 5)), ?_, by simp⟩
  intro a ha b hb hab
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at ha hb
  rw [FiniteField.paleyGraph_adj_iff]
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact absurd rfl hab
  · exact ⟨hab, ⟨2, rfl⟩⟩
  · exact ⟨hab, ⟨1, rfl⟩⟩
  · exact absurd rfl hab

/-- Joint intended-domain non-vacuity witness for the square-order Paley corollary on
`GaloisField 11 2` (`q = 121 = 11^2 ≥ 101`). -/
theorem exists_paleyDesign_sq_witness :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : DecidableEq F),
      Fintype.card F = 121 ∧
      (11 / 2 : ℝ) ≤ 242 - (edgeDominationNumber (PaleyDesignPoint F) (PaleyDesignBlock F) : ℝ) ∧
      242 - (edgeDominationNumber (PaleyDesignPoint F) (PaleyDesignBlock F) : ℝ) ≤ 22 := by
  classical
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  let _ : Fintype (GaloisField 11 2) := Fintype.ofFinite (GaloisField 11 2)
  have hcard : Fintype.card (GaloisField 11 2) = 11 ^ 2 := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 11 2 (by decide)
  have hmod : Fintype.card (GaloisField 11 2) % 4 = 1 := by rw [hcard]; decide
  have h := edgeDominationNumber_paleyDesign_theta_sqrt (F := GaloisField 11 2)
    hmod hcard (by rw [hcard]; decide)
  rw [hcard] at h
  have hsqrt : Real.sqrt ((11 ^ 2 : ℕ) : ℝ) = 11 := by
    rw [Nat.cast_pow, Nat.cast_ofNat]
    exact Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 11)
  rw [hsqrt] at h
  norm_num at h
  exact ⟨GaloisField 11 2, inferInstance, inferInstance, inferInstance, by omega,
    by linarith [h.1], by linarith [h.2]⟩

/-- Standalone concrete witness for `edgeDominationNumber_ge_of_hadamard_design` on the
`(11, 5, 2)` Paley Hadamard design over `ZMod 5` (`u = 3`). -/
theorem edgeDominationNumber_ge_of_hadamard_design_zmod5_witness :
    have _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    4 * (3 : ℝ) - 2 * Real.sqrt 3 - 1 / (Real.sqrt 3 + 1) ≤
      (edgeDominationNumber (PaleyDesignPoint (ZMod 5)) (PaleyDesignBlock (ZMod 5)) : ℝ) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hF : Fintype.card (ZMod 5) % 4 = 1 := by decide
  have _ : IsBlockDesign (PaleyDesignPoint (ZMod 5)) (PaleyDesignBlock (ZMod 5))
      (2 * 3 - 1) (3 - 1) := by
    simpa [ZMod.card] using isBlockDesign_paleyDesign (F := ZMod 5) hF
  have hP : Fintype.card (PaleyDesignPoint (ZMod 5)) = 4 * 3 - 1 := by
    simp [ZMod.card]
  have hL : Fintype.card (PaleyDesignBlock (ZMod 5)) = 4 * 3 - 1 := by
    simp [PaleyDesignBlock, card_hadamardBlock, Fintype.card_option, Fintype.card_prod, ZMod.card]
  simpa using edgeDominationNumber_ge_of_hadamard_design (u := 3) (by decide) hP hL

end ConcreteWitnesses

end Papers.arxiv_2211_14339

end
