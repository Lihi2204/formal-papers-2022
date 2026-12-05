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
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.HadamardMatrix
public import Papers.arxiv_2211_14339.DesignBounds
public import Papers.arxiv_2211_14339.GeneralBounds
public import Papers.arxiv_2211_14339.Probabilistic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Regular Hadamard Matrices, Menon Designs, and Symmetric Bush-Type Hadamard Matrices

Formalization of Section 6.2.2 of *Incidence-free sets and edge domination in incidence graphs*
(`arXiv:2211.14339v1`, `main.tex`, lines 912–933):

1. Regular Hadamard matrices (constant row sum): automatic constant column sum, square order
   `|n| = s^2`, and `4h^2` parameterization for orders divisible by `4`.
2. Menon designs `(J + M) / 2` (`MenonPosBlock`) and `(J - M) / 2` (`MenonNegPoint`,
   `MenonNegBlock`) with symmetric block-design parameters `(4h^2, 2h^2 ± h, h^2 ± h)`, together
   with their edge-domination lower bounds `4h^2 - 2h` (`ε = -1`) and `4h^2 - 2h + 2 - 2 / (h + 1)`
   (`ε = +1`).
3. Bush-type Hadamard matrices of order `4h^2`: maximal `h`-arc partition giving the exact edge
   domination number `γ_e(D) = 4h^2 - 2h` (without requiring symmetry), and for symmetric Bush-type
   Hadamard matrices a polarity without absolute points partitioning the polarity graph into `2h`
   cocliques of size `2h`.
4. Explicit infinite Walsh-type family `bushWalshHadamard m` of symmetric Bush-type Hadamard
   matrices of order `4^m` (`h = 2^(m - 1)`), specializing at `m = 2` to a `16 × 16` witness
   `bushHadamard16` achieving `γ_e = 12`.

## Main declarations

- `Papers.arxiv_2211_14339.IsRegularHadamard`,
  `Papers.arxiv_2211_14339.IsRegularHadamard.card_eq_sq`,
  `Papers.arxiv_2211_14339.IsRegularHadamard.col_sum_eq`,
  `Papers.arxiv_2211_14339.IsRegularHadamard.exists_sq_of_four_mul`: regular Hadamard matrices.
- `Papers.arxiv_2211_14339.MenonPosBlock`, `Papers.arxiv_2211_14339.MenonNegPoint`,
  `Papers.arxiv_2211_14339.MenonNegBlock`,
  `Papers.arxiv_2211_14339.isBlockDesign_menonPosBlock`,
  `Papers.arxiv_2211_14339.isBlockDesign_menonNegBlock`: symmetric Menon designs.
- `Papers.arxiv_2211_14339.edgeDominationNumber_ge_of_menonNeg_design`,
  `Papers.arxiv_2211_14339.edgeDominationNumber_ge_of_menonPos_design`,
  `Papers.arxiv_2211_14339.edgeDominationNumber_ge_menonNegBlock`,
  `Papers.arxiv_2211_14339.edgeDominationNumber_ge_menonPosBlock`: Menon lower bounds.
- `Papers.arxiv_2211_14339.IsBushTypeHadamard`,
  `Papers.arxiv_2211_14339.IsBushTypeHadamard.isRegularHadamard`,
  `Papers.arxiv_2211_14339.menonNegPolarity`,
  `Papers.arxiv_2211_14339.isPolarityCoclique_bushBlockRow`,
  `Papers.arxiv_2211_14339.isMaximalArc_bushBlockRow`,
  `Papers.arxiv_2211_14339.edgeDominationNumber_menonNeg_of_isBushTypeHadamard`: Bush-type
  Hadamard matrices, symmetric polarities, and exact edge domination number `4h^2 - 2h`.
- `Papers.arxiv_2211_14339.bushWalshHadamard`, `Papers.arxiv_2211_14339.bushHadamard16`,
  `Papers.arxiv_2211_14339.isBushTypeHadamard_bushWalshHadamard`,
  `Papers.arxiv_2211_14339.edgeDominationNumber_menonNeg_bushHadamard16`: explicit infinite
  family and `16 × 16` non-vacuity witness.

## Source correspondence

Corresponds to `main.tex`, Section 6.2.2 (lines 912–933):
- Regular Hadamard matrices and Menon designs (lines 914–916): `IsRegularHadamard`,
  `IsRegularHadamard.exists_sq_of_four_mul`, `MenonPosBlock`, `MenonNegPoint`, `MenonNegBlock`,
  `isBlockDesign_menonPosBlock`, `isBlockDesign_menonNegBlock`.
- Menon edge-domination lower bounds (line 917): `edgeDominationNumber_ge_of_menonNeg_design`,
  `edgeDominationNumber_ge_of_menonPos_design`, `edgeDominationNumber_ge_menonNegBlock`,
  `edgeDominationNumber_ge_menonPosBlock`.
- Symmetric Bush-type Hadamard matrices and polarity coclique partition (lines 919–921):
  `IsBushTypeHadamard`, `menonNegPolarity`, `not_isAbsolutePoint_menonNegPolarity`,
  `bushBlockRow`, `isPolarityCoclique_bushBlockRow`, `isMaximalArc_bushBlockRow`.
- Exact edge domination proposition for Bush-type Menon designs (lines 923–929):
  `edgeDominationNumber_menonNeg_of_isBushTypeHadamard`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2211_14339

open Configuration SimpleGraph

/-! ### Regular Hadamard Matrices and Menon Designs -/

section RegularHadamard

/-- A Hadamard matrix over `ℤ` is *regular* with row sum `s` if every row sums to `s`. -/
def IsRegularHadamard {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℤ) (s : ℤ) : Prop :=
  M.IsHadamard ∧ ∀ i, ∑ j, M i j = s

/-- Definitional unfolding of `IsRegularHadamard`. -/
lemma isRegularHadamard_def {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℤ) (s : ℤ) :
    IsRegularHadamard M s = (M.IsHadamard ∧ ∀ i, ∑ j, M i j = s) := rfl

/-- Explicit characterization of `IsRegularHadamard`. -/
@[simp] lemma isRegularHadamard_iff {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℤ} {s : ℤ} :
    IsRegularHadamard M s ↔ M.IsHadamard ∧ ∀ i, ∑ j, M i j = s := Iff.rfl

/-- Every nonempty regular Hadamard matrix of row sum `s` has order `s ^ 2`. -/
theorem IsRegularHadamard.card_eq_sq {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {M : Matrix n n ℤ} {s : ℤ} (hM : IsRegularHadamard M s) :
    (Fintype.card n : ℤ) = s ^ 2 := by
  have hreg : IsRegular (Fintype.card n : ℤ) :=
    isRegular_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  simpa [star_trivial, sq] using hM.1.card_eq_star_mul_of_const_row_sum hreg hM.2

/-- In `ℕ`, the order of a nonempty regular Hadamard matrix equals `s.natAbs ^ 2`. -/
theorem IsRegularHadamard.card_eq_natAbs_sq {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {M : Matrix n n ℤ} {s : ℤ} (hM : IsRegularHadamard M s) :
    Fintype.card n = s.natAbs ^ 2 := by
  have hsq : ((s.natAbs ^ 2 : ℕ) : ℤ) = s ^ 2 := by rw [Nat.cast_pow, Int.natAbs_sq]
  exact_mod_cast hM.card_eq_sq.trans hsq.symm

/-- Every nonempty regular Hadamard matrix with constant row sum `s` also has constant column sum
`s`. -/
theorem IsRegularHadamard.col_sum_eq {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {M : Matrix n n ℤ} {s : ℤ} (hM : IsRegularHadamard M s) (j : n) :
    ∑ i, M i j = s := by
  have hcard : (Fintype.card n : ℤ) = s ^ 2 := hM.card_eq_sq
  have hs_ne : s ≠ 0 := by
    intro hs0
    rw [hs0, zero_pow (by decide)] at hcard
    exact (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) hcard
  have hmul : s * ∑ i, M i j = s * s := by
    calc s * ∑ i, M i j
        = ∑ i, M i j * s := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      _ = ∑ i, M i j * ∑ k, M i k := Finset.sum_congr rfl fun i _ ↦ by rw [hM.2 i]
      _ = ∑ i, ∑ k, M i j * M i k := Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
      _ = ∑ k, ∑ i, M i j * M i k := Finset.sum_comm
      _ = ∑ k, (Mᴴ * M) j k := Finset.sum_congr rfl fun k _ ↦ by simp [Matrix.mul_apply]
      _ = ∑ k, ((Fintype.card n : ℤ) • (1 : Matrix n n ℤ)) j k := by rw [hM.1.conjTranspose_mul]
      _ = (Fintype.card n : ℤ) := by simp [Matrix.smul_apply, Matrix.one_apply]
      _ = s * s := by rw [hcard, sq]
  exact mul_left_cancel₀ hs_ne hmul

/-- If a `4u × 4u` Hadamard matrix (`1 ≤ u`) is regular, then `u = h ^ 2` for some positive `h`
with `|s| = 2h`. -/
theorem IsRegularHadamard.exists_sq_of_four_mul {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℤ} {s : ℤ} {u : ℕ} (hu : 1 ≤ u)
    (hcard : Fintype.card n = 4 * u) (hM : IsRegularHadamard M s) :
    ∃ h : ℕ, 1 ≤ h ∧ s.natAbs = 2 * h ∧ u = h ^ 2 := by
  have : Nonempty n := Fintype.card_pos_iff.mp (by omega)
  have hsq : 4 * u = s.natAbs ^ 2 := hcard.symm.trans hM.card_eq_natAbs_sq
  have h2dvd : 2 ∣ s.natAbs ^ 2 := ⟨2 * u, by linarith⟩
  rcases Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2dvd with ⟨h, hh⟩
  refine ⟨h, ?_, hh, ?_⟩
  · by_contra h0; rw [hh, show h = 0 by omega] at hsq; omega
  · rw [hh] at hsq; nlinarith

/-- Blocks of the positive Menon design `(J + M) / 2` (incidence `M p b.val = 1`). -/
@[ext]
structure MenonPosBlock {n : Type*} (M : Matrix n n ℤ) where
  /-- The column index in `n` identifying this block. -/
  val : n
deriving DecidableEq

/-- Equivalence between `MenonPosBlock M` and `n`. -/
def menonPosBlockEquiv {n : Type*} (M : Matrix n n ℤ) : MenonPosBlock M ≃ n :=
  ⟨MenonPosBlock.val, MenonPosBlock.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩

instance instFintypeMenonPosBlock {n : Type*} [Fintype n] (M : Matrix n n ℤ) :
    Fintype (MenonPosBlock M) := Fintype.ofEquiv n (menonPosBlockEquiv M).symm

/-- `MenonPosBlock M` has the same cardinality as `n`. -/
@[simp] lemma card_menonPosBlock {n : Type*} [Fintype n] (M : Matrix n n ℤ) :
    Fintype.card (MenonPosBlock M) = Fintype.card n :=
  Fintype.card_congr (menonPosBlockEquiv M)

instance instMembershipMenonPosBlock {n : Type*} (M : Matrix n n ℤ) :
    Membership n (MenonPosBlock M) where
  mem b p := M p b.val = 1

/-- Incidence characterization in the positive Menon design `(n, MenonPosBlock M)`. -/
@[simp] lemma mem_menonPosBlock_iff {n : Type*} {M : Matrix n n ℤ}
    {p : n} {b : MenonPosBlock M} : p ∈ b ↔ M p b.val = 1 := Iff.rfl

instance instDecidableMemMenonPosBlock {n : Type*} (M : Matrix n n ℤ)
    (p : n) (b : MenonPosBlock M) : Decidable (p ∈ b) :=
  inferInstanceAs (Decidable (M p b.val = 1))

/-- Points of the negative Menon design `(J - M) / 2`. -/
@[ext]
structure MenonNegPoint {n : Type*} (M : Matrix n n ℤ) where
  /-- The row index in `n` identifying this point. -/
  val : n
deriving DecidableEq

/-- Equivalence between `MenonNegPoint M` and `n`. -/
def menonNegPointEquiv {n : Type*} (M : Matrix n n ℤ) : MenonNegPoint M ≃ n :=
  ⟨MenonNegPoint.val, MenonNegPoint.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩

instance instFintypeMenonNegPoint {n : Type*} [Fintype n] (M : Matrix n n ℤ) :
    Fintype (MenonNegPoint M) := Fintype.ofEquiv n (menonNegPointEquiv M).symm

/-- `MenonNegPoint M` has the same cardinality as `n`. -/
@[simp] lemma card_menonNegPoint {n : Type*} [Fintype n] (M : Matrix n n ℤ) :
    Fintype.card (MenonNegPoint M) = Fintype.card n :=
  Fintype.card_congr (menonNegPointEquiv M)

/-- Blocks of the negative Menon design `(J - M) / 2` (incidence `M p.val b.val = -1`). -/
@[ext]
structure MenonNegBlock {n : Type*} (M : Matrix n n ℤ) where
  /-- The column index in `n` identifying this block. -/
  val : n
deriving DecidableEq

/-- Equivalence between `MenonNegBlock M` and `n`. -/
def menonNegBlockEquiv {n : Type*} (M : Matrix n n ℤ) : MenonNegBlock M ≃ n :=
  ⟨MenonNegBlock.val, MenonNegBlock.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩

instance instFintypeMenonNegBlock {n : Type*} [Fintype n] (M : Matrix n n ℤ) :
    Fintype (MenonNegBlock M) := Fintype.ofEquiv n (menonNegBlockEquiv M).symm

/-- `MenonNegBlock M` has the same cardinality as `n`. -/
@[simp] lemma card_menonNegBlock {n : Type*} [Fintype n] (M : Matrix n n ℤ) :
    Fintype.card (MenonNegBlock M) = Fintype.card n :=
  Fintype.card_congr (menonNegBlockEquiv M)

instance instMembershipMenonNegBlock {n : Type*} (M : Matrix n n ℤ) :
    Membership (MenonNegPoint M) (MenonNegBlock M) where
  mem b p := M p.val b.val = -1

/-- Dual membership instance for the negative Menon design `(MenonNegPoint M, MenonNegBlock M)`. -/
instance instMembershipDualMenonNeg {n : Type*} (M : Matrix n n ℤ) :
    Membership (Configuration.Dual (MenonNegBlock M)) (Configuration.Dual (MenonNegPoint M)) :=
  Configuration.instMembershipDual (MenonNegPoint M) (MenonNegBlock M)

/-- Incidence characterization in the negative Menon design `(MenonNegPoint M, MenonNegBlock M)`. -/
@[simp] lemma mem_menonNegBlock_iff {n : Type*} {M : Matrix n n ℤ}
    {p : MenonNegPoint M} {b : MenonNegBlock M} : p ∈ b ↔ M p.val b.val = -1 := Iff.rfl

instance instDecidableMemMenonNegBlock {n : Type*} (M : Matrix n n ℤ)
    (p : MenonNegPoint M) (b : MenonNegBlock M) : Decidable (p ∈ b) :=
  inferInstanceAs (Decidable (M p.val b.val = -1))

private lemma hadamard_entry_dichotomy {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℤ} (hM : M.IsHadamard) (i j : n) : M i j = 1 ∨ M i j = -1 :=
  Unitary.mem_iff_eq_one_or_eq_neg_one.mp (hM.apply_mem i j)

private lemma hadamard_row_orth {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℤ} (hM : M.IsHadamard) {p₁ p₂ : n} (hne : p₁ ≠ p₂) :
    ∑ j : n, M p₁ j * M p₂ j = 0 := by
  have h := congrFun (congrFun hM.mul_conjTranspose p₁) p₂
  simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial, Matrix.one_apply, hne] using h

/-- For a nonempty regular Hadamard matrix `M` with row sum `2h`, the order is `4h^2`. -/
lemma IsRegularHadamard.card_eq_four_mul_sq {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {M : Matrix n n ℤ} {h : ℕ} (hM : IsRegularHadamard M (2 * (h : ℤ))) :
    Fintype.card n = 4 * h ^ 2 := by
  have hsq : (Fintype.card n : ℤ) = (2 * (h : ℤ)) ^ 2 := hM.card_eq_sq
  have h4 : (Fintype.card n : ℤ) = 4 * (h : ℤ) ^ 2 := by linarith
  exact_mod_cast h4

/-- Every regular Hadamard matrix `M` with constant row sum `2h` on a nonempty index type induces
a symmetric `(4h^2, 2h^2 + h, h^2 + h)`-block design `(n, MenonPosBlock M)`. -/
theorem isBlockDesign_menonPosBlock {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {M : Matrix n n ℤ} {h : ℕ} (hM : IsRegularHadamard M (2 * (h : ℤ))) :
    IsBlockDesign n (MenonPosBlock M) (2 * h ^ 2 + h) (h ^ 2 + h) where
  pointCount_eq b := by
    rw [pointCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hsum : ∑ p : n, (1 + M p b.val) =
        2 * ((Finset.univ.filter fun p : n ↦ p ∈ b).card : ℤ) := by
      rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rcases hadamard_entry_dichotomy hM.1 p b.val with hp | hp <;> simp [mem_menonPosBlock_iff, hp]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      hM.col_sum_eq b.val, hM.card_eq_four_mul_sq] at hsum
    have hEq : ((Finset.univ.filter fun p : n ↦ p ∈ b).card : ℤ) = ((2 * h ^ 2 + h : ℕ) : ℤ) := by
      push_cast at hsum ⊢; linarith
    exact_mod_cast hEq
  pairLineCount_eq {p₁ p₂} hne := by
    rw [pairLineCount_def, Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hcard_eq : (Finset.univ.filter fun b : MenonPosBlock M ↦ p₁ ∈ b ∧ p₂ ∈ b).card =
        (Finset.univ.filter fun j : n ↦ M p₁ j = 1 ∧ M p₂ j = 1).card :=
      Finset.card_bij (fun b _ ↦ b.val) (fun b hb ↦ by simpa using hb)
        (fun _ _ _ _ h ↦ MenonPosBlock.ext h) (fun j hj ↦ ⟨⟨j⟩, by simpa using hj, rfl⟩)
    rw [hcard_eq]
    have hsum : ∑ j : n, (1 + M p₁ j) * (1 + M p₂ j) =
        4 * ((Finset.univ.filter fun j : n ↦ M p₁ j = 1 ∧ M p₂ j = 1).card : ℤ) := by
      rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rcases hadamard_entry_dichotomy hM.1 p₁ j with h1 | h1 <;>
        rcases hadamard_entry_dichotomy hM.1 p₂ j with h2 | h2 <;> simp [h1, h2]
    have hexpand : ∑ j : n, (1 + M p₁ j) * (1 + M p₂ j) =
        (Fintype.card n : ℤ) + (∑ j : n, M p₁ j) + (∑ j : n, M p₂ j) +
          ∑ j : n, M p₁ j * M p₂ j := by
      have hterm : ∀ j : n, (1 + M p₁ j) * (1 + M p₂ j) =
          (1 + M p₁ j + M p₂ j) + M p₁ j * M p₂ j := fun j ↦ by ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, mul_one]
    rw [hexpand, hM.2 p₁, hM.2 p₂, hadamard_row_orth hM.1 hne, hM.card_eq_four_mul_sq] at hsum
    have hEq : ((Finset.univ.filter fun j : n ↦ M p₁ j = 1 ∧ M p₂ j = 1).card : ℤ) =
        ((h ^ 2 + h : ℕ) : ℤ) := by
      push_cast at hsum ⊢; linarith
    exact_mod_cast hEq

/-- Every regular Hadamard matrix `M` with constant row sum `2h` on a nonempty index type induces
a symmetric `(4h^2, 2h^2 - h, h^2 - h)`-block design `(MenonNegPoint M, MenonNegBlock M)`. -/
theorem isBlockDesign_menonNegBlock {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {M : Matrix n n ℤ} {h : ℕ} (hM : IsRegularHadamard M (2 * (h : ℤ))) :
    IsBlockDesign (MenonNegPoint M) (MenonNegBlock M) (2 * h ^ 2 - h) (h ^ 2 - h) where
  pointCount_eq b := by
    have hh1 : 1 ≤ h := by
      have h4 := hM.card_eq_four_mul_sq; have hpos : 0 < Fintype.card n := Fintype.card_pos
      nlinarith
    rw [pointCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hcard_eq : (Finset.univ.filter fun p : MenonNegPoint M ↦ p ∈ b).card =
        (Finset.univ.filter fun i : n ↦ M i b.val = -1).card :=
      Finset.card_bij (fun p _ ↦ p.val) (fun p hp ↦ by simpa using hp)
        (fun _ _ _ _ h ↦ MenonNegPoint.ext h) (fun i hi ↦ ⟨⟨i⟩, by simpa using hi, rfl⟩)
    rw [hcard_eq]
    have hsum : ∑ i : n, (1 - M i b.val) =
        2 * ((Finset.univ.filter fun i : n ↦ M i b.val = -1).card : ℤ) := by
      rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rcases hadamard_entry_dichotomy hM.1 i b.val with hi | hi <;> simp [hi]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      hM.col_sum_eq b.val, hM.card_eq_four_mul_sq] at hsum
    have hEq : ((Finset.univ.filter fun i : n ↦ M i b.val = -1).card : ℤ) =
        ((2 * h ^ 2 - h : ℕ) : ℤ) := by
      rw [Nat.cast_sub (by nlinarith)]; push_cast at hsum ⊢; linarith
    exact_mod_cast hEq
  pairLineCount_eq {p₁ p₂} hne := by
    have hne' : p₁.val ≠ p₂.val := fun h ↦ hne (MenonNegPoint.ext h)
    have hh1 : 1 ≤ h := by
      have h4 := hM.card_eq_four_mul_sq; have hpos : 0 < Fintype.card n := Fintype.card_pos
      nlinarith
    rw [pairLineCount_def, Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hcard_eq : (Finset.univ.filter fun b : MenonNegBlock M ↦ p₁ ∈ b ∧ p₂ ∈ b).card =
        (Finset.univ.filter fun j : n ↦ M p₁.val j = -1 ∧ M p₂.val j = -1).card :=
      Finset.card_bij (fun b _ ↦ b.val) (fun b hb ↦ by simpa using hb)
        (fun _ _ _ _ h ↦ MenonNegBlock.ext h) (fun j hj ↦ ⟨⟨j⟩, by simpa using hj, rfl⟩)
    rw [hcard_eq]
    have hsum : ∑ j : n, (1 - M p₁.val j) * (1 - M p₂.val j) =
        4 * ((Finset.univ.filter fun j : n ↦ M p₁.val j = -1 ∧ M p₂.val j = -1).card : ℤ) := by
      rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rcases hadamard_entry_dichotomy hM.1 p₁.val j with h1 | h1 <;>
        rcases hadamard_entry_dichotomy hM.1 p₂.val j with h2 | h2 <;> simp [h1, h2]
    have hexpand : ∑ j : n, (1 - M p₁.val j) * (1 - M p₂.val j) =
        (Fintype.card n : ℤ) - (∑ j : n, M p₁.val j) - (∑ j : n, M p₂.val j) +
          ∑ j : n, M p₁.val j * M p₂.val j := by
      have hterm : ∀ j : n, (1 - M p₁.val j) * (1 - M p₂.val j) =
          (1 - M p₁.val j - M p₂.val j) + M p₁.val j * M p₂.val j := fun j ↦ by ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, mul_one]
    rw [hexpand, hM.2 p₁.val, hM.2 p₂.val, hadamard_row_orth hM.1 hne',
      hM.card_eq_four_mul_sq] at hsum
    have hEq : ((Finset.univ.filter fun j : n ↦ M p₁.val j = -1 ∧ M p₂.val j = -1).card : ℤ) =
        ((h ^ 2 - h : ℕ) : ℤ) := by
      rw [Nat.cast_sub (by nlinarith)]; push_cast at hsum ⊢; linarith
    exact_mod_cast hEq

end RegularHadamard

/-! ### Edge-Domination Lower Bounds for Menon Designs -/

section MenonLowerBounds

private lemma menonNeg_bound_identity {h : ℕ} (hh : 2 ≤ h) :
    ((2 * h ^ 2 - h : ℕ) : ℝ) *
        ((((2 * h ^ 2 - h : ℕ) : ℝ) -
          Real.sqrt (((2 * h ^ 2 - h : ℕ) : ℝ) - ((h ^ 2 - h : ℕ) : ℝ))) /
          ((h ^ 2 - h : ℕ) : ℝ)) =
      4 * (h : ℝ) ^ 2 - 2 * (h : ℝ) := by
  have hk_sub : ((2 * h ^ 2 - h : ℕ) : ℝ) = 2 * (h : ℝ) ^ 2 - (h : ℝ) := by
    rw [Nat.cast_sub (by nlinarith)]; push_cast; ring
  have hlam_sub : ((h ^ 2 - h : ℕ) : ℝ) = (h : ℝ) ^ 2 - (h : ℝ) := by
    rw [Nat.cast_sub (by nlinarith)]; push_cast; ring
  rw [hk_sub, hlam_sub,
    show 2 * (h : ℝ) ^ 2 - (h : ℝ) - ((h : ℝ) ^ 2 - (h : ℝ)) = (h : ℝ) ^ 2 by ring,
    Real.sqrt_sq (Nat.cast_nonneg h)]
  have hh_r : (2 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
  have hden : (h : ℝ) ^ 2 - (h : ℝ) ≠ 0 := by nlinarith
  rw [show (2 * (h : ℝ) ^ 2 - (h : ℝ) - (h : ℝ)) = 2 * ((h : ℝ) ^ 2 - (h : ℝ)) by ring,
    mul_div_cancel_right₀ _ hden]
  ring

/-- Edge-domination lower bound for any symmetric `(4h^2, 2h^2 - h, h^2 - h)` Menon design
(`2 ≤ h`): `4h^2 - 2h ≤ γ_e(D)`. -/
theorem edgeDominationNumber_ge_of_menonNeg_design
    {P L : Type*} [Membership P L] [Fintype P] [Fintype L] {h : ℕ} (hh : 2 ≤ h)
    [Configuration.IsBlockDesign P L (2 * h ^ 2 - h) (h ^ 2 - h)]
    (hP : Fintype.card P = 4 * h ^ 2) (hL : Fintype.card L = 4 * h ^ 2) :
    4 * (h : ℝ) ^ 2 - 2 * (h : ℝ) ≤ (edgeDominationNumber P L : ℝ) := by
  have hsq : 2 * h ≤ h ^ 2 := by nlinarith
  have hbound := edgeDominationNumber_ge_of_symmetric_design (P := P) (L := L)
    (k := 2 * h ^ 2 - h) (lam := h ^ 2 - h) (hP.trans hL.symm) (by omega) (by omega) (by omega)
  rwa [menonNeg_bound_identity hh] at hbound

/-- Edge-domination lower bound for any symmetric `(4h^2, 2h^2 + h, h^2 + h)` Menon design
(`1 ≤ h`): `4h^2 - 2h + 2 - 2 / (h + 1) ≤ γ_e(D)`. -/
theorem edgeDominationNumber_ge_of_menonPos_design
    {P L : Type*} [Membership P L] [Fintype P] [Fintype L] {h : ℕ} (hh : 1 ≤ h)
    [Configuration.IsBlockDesign P L (2 * h ^ 2 + h) (h ^ 2 + h)]
    (hP : Fintype.card P = 4 * h ^ 2) (hL : Fintype.card L = 4 * h ^ 2) :
    4 * (h : ℝ) ^ 2 - 2 * (h : ℝ) + 2 - 2 / ((h : ℝ) + 1) ≤ (edgeDominationNumber P L : ℝ) := by
  have hbound := edgeDominationNumber_ge_of_symmetric_design (P := P) (L := L)
    (k := 2 * h ^ 2 + h) (lam := h ^ 2 + h) (hP.trans hL.symm)
    (by nlinarith) (by nlinarith) (by nlinarith)
  push_cast at hbound
  rw [show 2 * (h : ℝ) ^ 2 + (h : ℝ) - ((h : ℝ) ^ 2 + (h : ℝ)) = (h : ℝ) ^ 2 by ring,
    Real.sqrt_sq (Nat.cast_nonneg h)] at hbound
  have hh_r : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
  have hden1 : (h : ℝ) ^ 2 + (h : ℝ) ≠ 0 := by positivity
  have hden2 : (h : ℝ) + 1 ≠ 0 := by positivity
  have halg : (2 * (h : ℝ) ^ 2 + (h : ℝ)) *
        ((2 * (h : ℝ) ^ 2 + (h : ℝ) - (h : ℝ)) / ((h : ℝ) ^ 2 + (h : ℝ))) =
      4 * (h : ℝ) ^ 2 - 2 * (h : ℝ) + 2 - 2 / ((h : ℝ) + 1) := by
    field_simp [hden1, hden2]; ring
  rwa [halg] at hbound

/-- Edge-domination lower bound for the negative Menon design of a regular Hadamard matrix
(`2 ≤ h`). -/
theorem edgeDominationNumber_ge_menonNegBlock {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {M : Matrix n n ℤ} {h : ℕ} (hh : 2 ≤ h) (hM : IsRegularHadamard M (2 * (h : ℤ))) :
    4 * (h : ℝ) ^ 2 - 2 * (h : ℝ) ≤
      (edgeDominationNumber (MenonNegPoint M) (MenonNegBlock M) : ℝ) := by
  have : IsBlockDesign (MenonNegPoint M) (MenonNegBlock M) (2 * h ^ 2 - h) (h ^ 2 - h) :=
    isBlockDesign_menonNegBlock hM
  exact edgeDominationNumber_ge_of_menonNeg_design hh
    ((card_menonNegPoint M).trans hM.card_eq_four_mul_sq)
    ((card_menonNegBlock M).trans hM.card_eq_four_mul_sq)

/-- Edge-domination lower bound for the positive Menon design of a regular Hadamard matrix
(`1 ≤ h`). -/
theorem edgeDominationNumber_ge_menonPosBlock {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {M : Matrix n n ℤ} {h : ℕ} (hh : 1 ≤ h) (hM : IsRegularHadamard M (2 * (h : ℤ))) :
    4 * (h : ℝ) ^ 2 - 2 * (h : ℝ) + 2 - 2 / ((h : ℝ) + 1) ≤
      (edgeDominationNumber n (MenonPosBlock M) : ℝ) := by
  have : IsBlockDesign n (MenonPosBlock M) (2 * h ^ 2 + h) (h ^ 2 + h) :=
    isBlockDesign_menonPosBlock hM
  exact edgeDominationNumber_ge_of_menonPos_design hh hM.card_eq_four_mul_sq
    ((card_menonPosBlock M).trans hM.card_eq_four_mul_sq)

end MenonLowerBounds

/-! ### Symmetric Bush-Type Hadamard Matrices -/

section BushTypeHadamard

/-- A `4h^2 × 4h^2` Hadamard matrix on `ι × κ` is *of Bush type* with parameter `h` if
`|ι| = |κ| = 2h`, every diagonal `2h × 2h` block is all-ones, and every off-diagonal `2h × 2h`
block has zero row sums and zero column sums. -/
def IsBushTypeHadamard {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (h : ℕ) (M : Matrix (ι × κ) (ι × κ) ℤ) : Prop :=
  M.IsHadamard ∧ Fintype.card ι = 2 * h ∧ Fintype.card κ = 2 * h ∧
    (∀ i a b, M (i, a) (i, b) = 1) ∧
    (∀ i j, i ≠ j → (∀ a, ∑ b, M (i, a) (j, b) = 0) ∧ (∀ b, ∑ a, M (i, a) (j, b) = 0))

/-- Definitional unfolding of `IsBushTypeHadamard`. -/
lemma isBushTypeHadamard_def {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (h : ℕ) (M : Matrix (ι × κ) (ι × κ) ℤ) :
    IsBushTypeHadamard h M =
      (M.IsHadamard ∧ Fintype.card ι = 2 * h ∧ Fintype.card κ = 2 * h ∧
        (∀ i a b, M (i, a) (i, b) = 1) ∧
        (∀ i j, i ≠ j → (∀ a, ∑ b, M (i, a) (j, b) = 0) ∧ (∀ b, ∑ a, M (i, a) (j, b) = 0))) :=
  rfl

/-- Explicit characterization of `IsBushTypeHadamard`. -/
@[simp] lemma isBushTypeHadamard_iff {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {h : ℕ} {M : Matrix (ι × κ) (ι × κ) ℤ} :
    IsBushTypeHadamard h M ↔
      M.IsHadamard ∧ Fintype.card ι = 2 * h ∧ Fintype.card κ = 2 * h ∧
        (∀ i a b, M (i, a) (i, b) = 1) ∧
        (∀ i j, i ≠ j → (∀ a, ∑ b, M (i, a) (j, b) = 0) ∧ (∀ b, ∑ a, M (i, a) (j, b) = 0)) :=
  Iff.rfl

/-- Every Bush-type Hadamard matrix of parameter `h` is a regular Hadamard matrix with constant
row sum `2h`. -/
theorem IsBushTypeHadamard.isRegularHadamard {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {h : ℕ} {M : Matrix (ι × κ) (ι × κ) ℤ}
    (hM : IsBushTypeHadamard h M) : IsRegularHadamard M (2 * (h : ℤ)) := by
  refine ⟨hM.1, fun ⟨i, a⟩ ↦ ?_⟩
  rw [Fintype.sum_prod_type, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hdiag : ∑ b : κ, M (i, a) (i, b) = 2 * (h : ℤ) := by
    simp [hM.2.2.2.1 i a, hM.2.2.1]
  have hoff : ∑ j ∈ Finset.univ.erase i, ∑ b : κ, M (i, a) (j, b) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ (hM.2.2.2.2 i j (Finset.mem_erase.mp hj).1.symm).1 a
  rw [hdiag, hoff, add_zero]

/-- Canonical polarity `p ↦ ⟨p.val⟩` of the negative Menon design of a symmetric matrix `M`. -/
def menonNegPolarity {n : Type*} (M : Matrix n n ℤ) (hsym : Mᵀ = M) :
    Configuration.Iso (MenonNegPoint M) (MenonNegBlock M)
      (Configuration.Dual (MenonNegBlock M)) (Configuration.Dual (MenonNegPoint M)) where
  pointEquiv := ((menonNegPointEquiv M).trans (menonNegBlockEquiv M).symm).trans Dual.toDual
  lineEquiv := ((menonNegBlockEquiv M).trans (menonNegPointEquiv M).symm).trans Dual.toDual
  mem_iff' {p b} := by
    change M b.val p.val = -1 ↔ M p.val b.val = -1
    have h := congrFun (congrFun hsym b.val) p.val
    simp only [Matrix.transpose_apply] at h
    rw [← h]

/-- `menonNegPolarity M hsym` is an involutionary polarity. -/
lemma isPolarity_menonNegPolarity {n : Type*} (M : Matrix n n ℤ) (hsym : Mᵀ = M) :
    IsPolarity (menonNegPolarity M hsym) := fun _ ↦ rfl

/-- The polarity of the negative Menon design of a symmetric Bush-type Hadamard matrix has no
absolute points. -/
theorem not_isAbsolutePoint_menonNegPolarity {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {h : ℕ} {M : Matrix (ι × κ) (ι × κ) ℤ}
    (hM : IsBushTypeHadamard h M) (hsym : Mᵀ = M) (p : MenonNegPoint M) :
    ¬ IsAbsolutePoint (menonNegPolarity M hsym) p := by
  rcases p with ⟨⟨i, a⟩⟩
  change ¬ M (i, a) (i, a) = -1
  rw [hM.2.2.2.1 i a a]; decide

/-- The `i`-th Bush block row `{ ⟨(i, a)⟩ | a : κ }` in `MenonNegPoint M`. -/
def bushBlockRow {ι κ : Type*} [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (M : Matrix (ι × κ) (ι × κ) ℤ) (i : ι) : Finset (MenonNegPoint M) :=
  Finset.univ.image fun a : κ ↦ ⟨(i, a)⟩

/-- Cardinality of each Bush block row is `2h`. -/
lemma card_bushBlockRow {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {h : ℕ} {M : Matrix (ι × κ) (ι × κ) ℤ} (hM : IsBushTypeHadamard h M) (i : ι) :
    (bushBlockRow M i).card = 2 * h := by
  rw [bushBlockRow, Finset.card_image_of_injective _ (fun _ _ h ↦
      (Prod.mk.inj (congrArg MenonNegPoint.val h)).2), Finset.card_univ, hM.2.2.1]

/-- The Bush block rows `bushBlockRow M i` pairwise partition `MenonNegPoint M`. -/
lemma pairwise_disjoint_and_iUnion_bushBlockRow {ι κ : Type*} [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (M : Matrix (ι × κ) (ι × κ) ℤ) :
    Set.PairwiseDisjoint (Set.univ : Set ι)
        (fun i ↦ (bushBlockRow M i : Set (MenonNegPoint M))) ∧
      (⋃ i : ι, (bushBlockRow M i : Set (MenonNegPoint M))) = Set.univ := by
  refine ⟨fun i _ j _ hij ↦ Set.disjoint_left.mpr fun p hpi hpj ↦ ?_, ?_⟩
  · simp only [bushBlockRow, Finset.coe_image, Finset.coe_univ, Set.image_univ,
      Set.mem_range] at hpi hpj
    obtain ⟨a, rfl⟩ := hpi; obtain ⟨b, hab⟩ := hpj
    exact hij (Prod.mk.inj (congrArg MenonNegPoint.val hab)).1.symm
  · ext ⟨⟨i, a⟩⟩
    simp only [Set.mem_iUnion, bushBlockRow, Finset.coe_image, Finset.coe_univ, Set.image_univ,
      Set.mem_range, Set.mem_univ, iff_true]
    exact ⟨i, a, rfl⟩

/-- Each Bush block row `bushBlockRow M i` is a polarity coclique for `menonNegPolarity M hsym`. -/
theorem isPolarityCoclique_bushBlockRow {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {h : ℕ} {M : Matrix (ι × κ) (ι × κ) ℤ}
    (hM : IsBushTypeHadamard h M) (hsym : Mᵀ = M) (i : ι) :
    IsPolarityCoclique (menonNegPolarity M hsym) (bushBlockRow M i : Set (MenonNegPoint M)) := by
  intro p hp q hq hadj
  simp only [bushBlockRow, Finset.coe_image, Finset.coe_univ, Set.image_univ,
    Set.mem_range] at hp hq
  obtain ⟨a, rfl⟩ := hp; obtain ⟨b, rfl⟩ := hq
  change M (i, a) (i, b) = -1 at hadj
  rw [hM.2.2.2.1 i a b] at hadj; omega

/-- Each Bush block row `bushBlockRow M i` is a maximal `h`-arc in
`(MenonNegPoint M, MenonNegBlock M)` whenever `1 ≤ h`. -/
theorem isMaximalArc_bushBlockRow {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {h : ℕ} (hh : 1 ≤ h) {M : Matrix (ι × κ) (ι × κ) ℤ}
    (hM : IsBushTypeHadamard h M) (i : ι) :
    IsMaximalArc (MenonNegPoint M) (MenonNegBlock M)
      (bushBlockRow M i : Set (MenonNegPoint M)) h := by
  have : Nonempty κ := Fintype.card_pos_iff.mp (hM.2.2.1 ▸ by omega)
  refine ⟨?_, fun ⟨⟨j, c⟩⟩ ↦ ?_⟩
  · obtain ⟨a₀⟩ := ‹Nonempty κ›
    exact ⟨⟨(i, a₀)⟩, by simp [bushBlockRow]⟩
  · by_cases hij : i = j
    · subst hij; left; rw [Nat.card_eq_zero]; left
      refine ⟨fun ⟨p, hpS, hpb⟩ ↦ ?_⟩
      simp only [bushBlockRow, Finset.coe_image, Finset.coe_univ, Set.image_univ,
        Set.mem_range] at hpS
      obtain ⟨a, rfl⟩ := hpS
      rw [mem_menonNegBlock_iff, hM.2.2.2.1 i a c] at hpb; omega
    · right
      have he : {p : MenonNegPoint M // p ∈ (bushBlockRow M i : Set (MenonNegPoint M)) ∧
            p ∈ (⟨(j, c)⟩ : MenonNegBlock M)} ≃ {a : κ // M (i, a) (j, c) = -1} :=
        { toFun := fun x ↦ ⟨x.1.val.2, by
            have h1 := x.2.1
            simp only [bushBlockRow, Finset.coe_image, Finset.coe_univ, Set.image_univ,
              Set.mem_range] at h1
            obtain ⟨a, ha⟩ := h1
            have hmem : M (x.1.val.1, x.1.val.2) (j, c) = -1 := x.2.2
            rwa [(Prod.mk.inj (congrArg MenonNegPoint.val ha)).1.symm] at hmem⟩
          invFun := fun a ↦ ⟨⟨(i, a.1)⟩, by simp [bushBlockRow], a.2⟩
          left_inv := fun x ↦ Subtype.ext <| MenonNegPoint.ext <| by
            dsimp only
            have h1 := x.2.1
            simp only [bushBlockRow, Finset.coe_image, Finset.coe_univ, Set.image_univ,
              Set.mem_range] at h1
            obtain ⟨a, ha⟩ := h1
            exact Prod.ext (Prod.mk.inj (congrArg MenonNegPoint.val ha)).1 rfl
          right_inv := fun _ ↦ rfl }
      rw [Nat.card_congr he, Nat.card_eq_fintype_card, Fintype.card_subtype]
      have hsum : ∑ a : κ, (1 - M (i, a) (j, c)) =
          2 * ((Finset.univ.filter fun a : κ ↦ M (i, a) (j, c) = -1).card : ℤ) := by
        rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rcases hadamard_entry_dichotomy hM.1 (i, a) (j, c) with ha | ha <;> simp [ha]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
        (hM.2.2.2.2 i j hij).2 c, sub_zero, hM.2.2.1] at hsum
      push_cast at hsum; omega

/-- Exact edge domination number of the negative Menon design associated with a Bush-type Hadamard
matrix (`2 ≤ h`, matching the paper's standing `1 ≤ λ = h ^ 2 - h` convention):
`γ_e(D) = 4h^2 - 2h`. Symmetry `Mᵀ = M` is not required for this exact value (when `Mᵀ = M`, each
`bushBlockRow M i` is additionally a polarity coclique via `isPolarityCoclique_bushBlockRow`). -/
theorem edgeDominationNumber_menonNeg_of_isBushTypeHadamard
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {h : ℕ} (hh : 2 ≤ h) {M : Matrix (ι × κ) (ι × κ) ℤ}
    (hM : IsBushTypeHadamard h M) :
    edgeDominationNumber (MenonNegPoint M) (MenonNegBlock M) = 4 * h ^ 2 - 2 * h := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (hM.2.1 ▸ by omega)
  have : Nonempty κ := Fintype.card_pos_iff.mp (hM.2.2.1 ▸ by omega)
  have hreg : IsRegularHadamard M (2 * (h : ℤ)) := hM.isRegularHadamard
  have : IsBlockDesign (MenonNegPoint M) (MenonNegBlock M) (2 * h ^ 2 - h) (h ^ 2 - h) :=
    isBlockDesign_menonNegBlock hreg
  have hPcard : Fintype.card (MenonNegPoint M) = 4 * h ^ 2 :=
    (card_menonNegPoint M).trans hreg.card_eq_four_mul_sq
  have hsq : 2 * h ≤ h ^ 2 := by nlinarith
  have heq_iff := edgeDominationNumber_eq_iff_of_symmetric_design
    (P := MenonNegPoint M) (L := MenonNegBlock M) (k := 2 * h ^ 2 - h) (lam := h ^ 2 - h)
    ((card_menonNegPoint M).trans (card_menonNegBlock M).symm) (by omega) (by omega) (by omega)
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hma := isMaximalArc_bushBlockRow (by omega) hM i₀
  have hsqrt : (h : ℝ) =
      Real.sqrt (((2 * h ^ 2 - h : ℕ) : ℝ) - ((h ^ 2 - h : ℕ) : ℝ)) := by
    rw [Nat.cast_sub (by nlinarith), Nat.cast_sub (by nlinarith)]
    push_cast
    rw [show 2 * (h : ℝ) ^ 2 - (h : ℝ) - ((h : ℝ) ^ 2 - (h : ℝ)) = (h : ℝ) ^ 2 by ring,
      Real.sqrt_sq (Nat.cast_nonneg h)]
  have hreal : (edgeDominationNumber (MenonNegPoint M) (MenonNegBlock M) : ℝ) =
      4 * (h : ℝ) ^ 2 - 2 * (h : ℝ) := by
    rw [← menonNeg_bound_identity hh]
    exact heq_iff.mpr ⟨bushBlockRow M i₀, h, hsqrt, hma⟩
  have hcast : ((4 * h ^ 2 - 2 * h : ℕ) : ℝ) = 4 * (h : ℝ) ^ 2 - 2 * (h : ℝ) := by
    rw [Nat.cast_sub (by nlinarith)]; push_cast; ring
  rw [← hcast] at hreal
  exact_mod_cast hreal

/-- **Menon design and exact edge domination number from a Bush-type Hadamard matrix**
(Proposition 6.10): for `2 ≤ h` (matching the paper's standing `1 ≤ λ = h ^ 2 - h`
convention), the negative Menon incidence structure associated with a Bush-type Hadamard
matrix `M` of order `4h^2` is a symmetric `(4h^2, 2h^2 - h, h^2 - h)`-block design with
`γ_e(D) = 4h^2 - 2h`. -/
theorem isBlockDesign_and_edgeDominationNumber_menonNeg_of_isBushTypeHadamard
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {h : ℕ} (hh : 2 ≤ h) {M : Matrix (ι × κ) (ι × κ) ℤ}
    (hM : IsBushTypeHadamard h M) :
    IsBlockDesign (MenonNegPoint M) (MenonNegBlock M) (2 * h ^ 2 - h) (h ^ 2 - h) ∧
      Fintype.card (MenonNegPoint M) = 4 * h ^ 2 ∧
      Fintype.card (MenonNegBlock M) = 4 * h ^ 2 ∧
      edgeDominationNumber (MenonNegPoint M) (MenonNegBlock M) = 4 * h ^ 2 - 2 * h := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (hM.2.1 ▸ by omega)
  have : Nonempty κ := Fintype.card_pos_iff.mp (hM.2.2.1 ▸ by omega)
  have hreg : IsRegularHadamard M (2 * (h : ℤ)) := hM.isRegularHadamard
  exact ⟨isBlockDesign_menonNegBlock hreg,
    (card_menonNegPoint M).trans hreg.card_eq_four_mul_sq,
    (card_menonNegBlock M).trans hreg.card_eq_four_mul_sq,
    edgeDominationNumber_menonNeg_of_isBushTypeHadamard hh hM⟩

end BushTypeHadamard

/-! ### Explicit Infinite Family and `16 × 16` Symmetric Bush-Type Witness -/

section ConcreteBushWitness

/-- Walsh character sign `(-1) ^ (u ⬝ᵥ v)` on `Fin m → ZMod 2`. -/
def walshSign {m : ℕ} (u v : Fin m → ZMod 2) : ℤ :=
  (-1 : ℤ) ^ (u ⬝ᵥ v).val

private lemma neg_one_pow_zmod2_add (x y : ZMod 2) :
    (-1 : ℤ) ^ (x + y).val = (-1 : ℤ) ^ x.val * (-1 : ℤ) ^ y.val := by
  fin_cases x <;> fin_cases y <;> decide

private lemma walshSign_add_right {m : ℕ} (u v w : Fin m → ZMod 2) :
    walshSign u (v + w) = walshSign u v * walshSign u w := by
  simp only [walshSign, dotProduct_add, neg_one_pow_zmod2_add]

private lemma walshSign_add_left {m : ℕ} (u v w : Fin m → ZMod 2) :
    walshSign (u + v) w = walshSign u w * walshSign v w := by
  simp only [walshSign, add_dotProduct, neg_one_pow_zmod2_add]

private lemma walshSign_comm {m : ℕ} (u v : Fin m → ZMod 2) :
    walshSign u v = walshSign v u := by simp only [walshSign, dotProduct_comm]

private lemma walshSign_zero_left {m : ℕ} (v : Fin m → ZMod 2) : walshSign 0 v = 1 := by
  simp [walshSign]

private lemma zmod2_vec_add_self {m : ℕ} (u : Fin m → ZMod 2) : u + u = 0 := by
  ext k
  change u k + u k = 0
  generalize u k = x
  fin_cases x <;> decide

private lemma zmod2_vec_add_ne_zero {m : ℕ} {u v : Fin m → ZMod 2} (hne : u ≠ v) :
    u + v ≠ 0 := by
  intro h; apply hne
  calc u = u + (u + v) := by rw [h, add_zero]
    _ = (u + u) + v := by rw [add_assoc]
    _ = v := by rw [zmod2_vec_add_self, zero_add]

private lemma sum_walshSign_eq_zero {m : ℕ} {d : Fin m → ZMod 2} (hd : d ≠ 0) :
    ∑ x : Fin m → ZMod 2, walshSign d x = 0 := by
  have hex : ∃ k : Fin m, d k ≠ 0 := by
    by_contra hall; push Not at hall; exact hd (funext hall)
  obtain ⟨k, hk⟩ := hex
  have hdk : d k = 1 := by
    generalize d k = x at hk ⊢
    fin_cases x
    · exact absurd rfl hk
    · rfl
  let e : Fin m → ZMod 2 := Pi.single k 1
  have hde : walshSign d e = -1 := by
    simp only [walshSign, e, dotProduct_single, mul_one, hdk]; decide
  have hshift : ∑ x : Fin m → ZMod 2, walshSign d x =
      ∑ x : Fin m → ZMod 2, walshSign d (x + e) := by
    simpa [Equiv.addRight] using (Equiv.sum_comp (Equiv.addRight e) (walshSign d)).symm
  have hneg : ∑ x : Fin m → ZMod 2, walshSign d (x + e) =
      -(∑ x : Fin m → ZMod 2, walshSign d x) := by
    calc ∑ x : Fin m → ZMod 2, walshSign d (x + e)
        = ∑ x : Fin m → ZMod 2, walshSign d x * walshSign d e :=
          Finset.sum_congr rfl fun x _ ↦ walshSign_add_right d x e
      _ = (∑ x : Fin m → ZMod 2, walshSign d x) * (-1) := by rw [← Finset.sum_mul, hde]
      _ = -(∑ x : Fin m → ZMod 2, walshSign d x) := by ring
  linarith

/-- Explicit symmetric Bush-type Hadamard matrix of order `4 ^ m` indexed by
`(Fin m → ZMod 2) × (Fin m → ZMod 2)`: entry `((i, a), (j, b))` is `(-1) ^ ((i + j) ⬝ᵥ (a + b))`.
-/
def bushWalshHadamard (m : ℕ) :
    Matrix ((Fin m → ZMod 2) × (Fin m → ZMod 2))
      ((Fin m → ZMod 2) × (Fin m → ZMod 2)) ℤ :=
  Matrix.of fun p q ↦ walshSign (p.1 + q.1) (p.2 + q.2)

/-- `bushWalshHadamard m` is symmetric for every `m`. -/
lemma bushWalshHadamard_transpose (m : ℕ) :
    (bushWalshHadamard m)ᵀ = bushWalshHadamard m := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [Matrix.transpose_apply, bushWalshHadamard, Matrix.of_apply, add_comm]

/-- `bushWalshHadamard m` is a Bush-type Hadamard matrix of parameter `h = 2 ^ (m - 1)` for every
`1 ≤ m`. -/
theorem isBushTypeHadamard_bushWalshHadamard {m : ℕ} (hm : 1 ≤ m) :
    IsBushTypeHadamard (2 ^ (m - 1)) (bushWalshHadamard m) := by
  have hcardV : Fintype.card (Fin m → ZMod 2) = 2 * 2 ^ (m - 1) := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
    conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
  have hentry : ∀ p q, bushWalshHadamard m p q ∈ unitary ℤ := fun p q ↦ by
    rw [Unitary.mem_iff_eq_one_or_eq_neg_one]
    exact neg_one_pow_eq_or ℤ ((p.1 + q.1) ⬝ᵥ (p.2 + q.2)).val
  have hmul : bushWalshHadamard m * (bushWalshHadamard m)ᴴ =
      (Fintype.card ((Fin m → ZMod 2) × (Fin m → ZMod 2)) : ℤ) • 1 := by
    ext ⟨i₁, a₁⟩ ⟨i₂, a₂⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [Matrix.conjTranspose_apply, star_trivial, bushWalshHadamard, Matrix.of_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    have hfactor : ∀ j : Fin m → ZMod 2,
        ∑ b : Fin m → ZMod 2, walshSign (i₁ + j) (a₁ + b) * walshSign (i₂ + j) (a₂ + b) =
          walshSign (i₁ + j) a₁ * walshSign (i₂ + j) a₂ *
            ∑ b : Fin m → ZMod 2, walshSign (i₁ + i₂) b := fun j ↦ by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [walshSign_add_right, walshSign_add_right]
      have hadd : (i₁ + j) + (i₂ + j) = i₁ + i₂ := by
        calc (i₁ + j) + (i₂ + j) = (i₁ + i₂) + (j + j) := by abel
          _ = i₁ + i₂ := by rw [zmod2_vec_add_self, add_zero]
      calc walshSign (i₁ + j) a₁ * walshSign (i₁ + j) b *
              (walshSign (i₂ + j) a₂ * walshSign (i₂ + j) b)
          = walshSign (i₁ + j) a₁ * walshSign (i₂ + j) a₂ *
              (walshSign (i₁ + j) b * walshSign (i₂ + j) b) := by ring
        _ = walshSign (i₁ + j) a₁ * walshSign (i₂ + j) a₂ *
              walshSign ((i₁ + j) + (i₂ + j)) b := by rw [← walshSign_add_left (i₁ + j) (i₂ + j) b]
        _ = walshSign (i₁ + j) a₁ * walshSign (i₂ + j) a₂ * walshSign (i₁ + i₂) b := by rw [hadd]
    simp_rw [hfactor]
    by_cases hi : i₁ = i₂
    · subst hi; rw [zmod2_vec_add_self]
      simp only [walshSign_zero_left, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
        ← Finset.sum_mul, ← walshSign_add_right]
      have hshift : ∑ j : Fin m → ZMod 2, walshSign (i₁ + j) (a₁ + a₂) =
          ∑ d : Fin m → ZMod 2, walshSign (a₁ + a₂) d := by
        simpa [Equiv.addLeft, walshSign_comm] using
          Equiv.sum_comp (Equiv.addLeft i₁) (fun d ↦ walshSign d (a₁ + a₂))
      rw [hshift]
      by_cases ha : a₁ = a₂
      · subst ha; rw [zmod2_vec_add_self]; simp [walshSign_zero_left, Fintype.card_prod]
      · have hne : (i₁, a₁) ≠ (i₁, a₂) := fun h ↦ ha (Prod.mk.inj h).2
        simp [hne, sum_walshSign_eq_zero (zmod2_vec_add_ne_zero ha)]
    · have hne : (i₁, a₁) ≠ (i₂, a₂) := fun h ↦ hi (Prod.mk.inj h).1
      simp [hne, sum_walshSign_eq_zero (zmod2_vec_add_ne_zero hi)]
  have hhad : (bushWalshHadamard m).IsHadamard := by
    refine ⟨hentry, hmul, ?_⟩
    have hH : (bushWalshHadamard m)ᴴ = bushWalshHadamard m := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using bushWalshHadamard_transpose m
    rw [hH] at hmul ⊢; exact hmul
  refine ⟨hhad, hcardV, hcardV, fun i a b ↦ ?_, fun i j hij ↦ ⟨fun a ↦ ?_, fun b ↦ ?_⟩⟩
  · simp [bushWalshHadamard, zmod2_vec_add_self, walshSign_zero_left]
  · simp only [bushWalshHadamard, Matrix.of_apply, walshSign_add_right, ← Finset.mul_sum,
      sum_walshSign_eq_zero (zmod2_vec_add_ne_zero hij), mul_zero]
  · simp only [bushWalshHadamard, Matrix.of_apply, walshSign_add_right, ← Finset.sum_mul,
      sum_walshSign_eq_zero (zmod2_vec_add_ne_zero hij), zero_mul]

/-- The explicit `16 × 16` symmetric Bush-type Hadamard matrix (`h = 2`). -/
abbrev bushHadamard16 := bushWalshHadamard 2

/-- `bushHadamard16` is a symmetric Bush-type Hadamard matrix with `h = 2`. -/
theorem isBushTypeHadamard_bushHadamard16 :
    IsBushTypeHadamard 2 bushHadamard16 ∧ bushHadamard16ᵀ = bushHadamard16 :=
  ⟨by simpa using isBushTypeHadamard_bushWalshHadamard (m := 2) (by decide),
    bushWalshHadamard_transpose 2⟩

/-- Exact edge domination number for the `16 × 16` symmetric Bush-type Menon design: `γ_e = 12`. -/
theorem edgeDominationNumber_menonNeg_bushHadamard16 :
    edgeDominationNumber (MenonNegPoint bushHadamard16) (MenonNegBlock bushHadamard16) = 12 := by
  have h := edgeDominationNumber_menonNeg_of_isBushTypeHadamard (h := 2) le_rfl
    isBushTypeHadamard_bushHadamard16.1
  norm_num at h; exact h

end ConcreteBushWitness

end Papers.arxiv_2211_14339

end
