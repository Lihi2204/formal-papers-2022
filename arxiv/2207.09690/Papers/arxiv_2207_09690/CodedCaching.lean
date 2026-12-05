module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xianzhang Wu, Minquan Cheng, Li Chen,
   Congduan Li, Zifan Shi, "Design of Coded Caching Schemes with Linear Subpacketizations Based
   on Injective Arc Coloring of Regular Digraphs", arXiv:2207.09690 (v1),
   https://arxiv.org/abs/2207.09690. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.NetworkInformation.CodedCaching.Basic
public import PaperLib.InformationTheory.Coding.SingletonBound
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Rat.Init
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Vandermonde

import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Tactic

/-!
# Placement Delivery Arrays, Centralized Coded Caching, and MDS Coded Placement

This module formalizes the foundational definitions and realizations of Placement Delivery Arrays
(PDAs) for centralized coded caching systems in Wu, Cheng, Chen, Li, and Shi
(`arXiv:2207.09690v1`) under standard Lean axioms, including both the uncoded placement and
XOR/linear-combination delivery scheme and the reduced-subpacketization Maximum Distance
Separable (MDS) coded-placement scheme constructed by deleting useless stars in each column.

## Main declarations

* `Papers.arxiv_2207_09690.IsPDA`: placement delivery array conditions C1 (constant column star
  count `Z`), C2 (surjectivity onto time slots `Fin S`), and C3 (`2 × 2` diagonal subarray
  property for distinct occurrences of the same integer symbol).
* `Papers.arxiv_2207_09690.IsFinPDA`, `Papers.arxiv_2207_09690.IsParamPDA`: PDA predicates
  equipped with explicit positive parameters `(K, F, Z, S)`.
* `Papers.arxiv_2207_09690.IsPDA.row_injective_of_some`,
  `Papers.arxiv_2207_09690.IsPDA.col_injective_of_some`,
  `Papers.arxiv_2207_09690.IsPDA.nonstar_count_col`: row/column injectivity of non-star symbols
  and per-column non-star entry count `F - Z`.
* `Papers.arxiv_2207_09690.CodedCachingScheme`: centralized `F_div`-division `(K, M, N)` coded
  caching scheme over a packet alphabet `α` with explicit placement, delivery, decoding,
  exact reconstruction (`decodable`), memory ratio `Z_cached / F_div`, transmission rate
  `S / F_div`, and structurally constrained `servedUsers` (`decode_slot_local` and
  `decode_slot_sensitive`) defining `codingGain`.
* `Papers.arxiv_2207_09690.pdaPlacement`, `Papers.arxiv_2207_09690.pdaDelivery`,
  `Papers.arxiv_2207_09690.pdaDecode`, `Papers.arxiv_2207_09690.pdaScheme`,
  `Papers.arxiv_2207_09690.pdaDecode_correct`,
  `Papers.arxiv_2207_09690.lemma1_codedCaching_of_pda`: realization of a valid centralized coded
  caching scheme from any `(K, F, Z, S)` PDA.
* `Papers.arxiv_2207_09690.example1PDA`, `Papers.arxiv_2207_09690.isPDA_example1PDA`,
  `Papers.arxiv_2207_09690.isFinPDA_example1PDA`: the `(4, 4, 2, 4)` benchmark PDA and its
  explicit placement and four delivery signals for demand vector `d = (0, 1, 2, 3)`.
* `Papers.arxiv_2207_09690.IsUsefulStar`, `Papers.arxiv_2207_09690.IsUselessStar`,
  `Papers.arxiv_2207_09690.IsPDA.isUsefulStar_iff_subarray`,
  `Papers.arxiv_2207_09690.IsPDA.not_isUselessStar_of_same_symbol`: useful and useless stars in a
  PDA and the key property that off-diagonal positions of any C3-(b) `2 × 2` subarray are never
  useless stars.
* `Papers.arxiv_2207_09690.IsMDSGeneratorMatrix`,
  `Papers.arxiv_2207_09690.isMDSGeneratorMatrix_of_isMDS`,
  `Papers.arxiv_2207_09690.vandermondeGeneratorMatrix`,
  `Papers.arxiv_2207_09690.isMDSGeneratorMatrix_vandermonde`: MDS generator matrices, connection
  to `TauCeti.IsMDS`, and explicit Vandermonde MDS generator matrix construction.
* `Papers.arxiv_2207_09690.mdsCodedCachingScheme`,
  `Papers.arxiv_2207_09690.lemma4_codedCaching_of_useless_stars`,
  `Papers.arxiv_2207_09690.memoryRatio_mds_lt`,
  `Papers.arxiv_2207_09690.subpacketization_mds_lt`: the `(F - Z')`-division coded caching scheme
  with MDS coded placement obtained by deleting `Z'` useless stars per column, achieving memory
  ratio `(Z - Z') / (F - Z')`, transmission rate `S / (F - Z')`, and identical per-slot coding
  gains.

## Source correspondence

* `PDA_1_.tex`, Section II-A (lines 233–255): centralized coded
  caching system model.
* `PDA_1_.tex`, Section II-B, Definition 1 (lines 261–285):
  placement delivery array conditions C1, C2, C3.
* `PDA_1_.tex`, Section II-B, Algorithm 1 and Lemma 1
  (lines 299–334): PDA-based coded caching scheme and decodability.
* `PDA_1_.tex`, Section II-B, Example 1 (lines 339–364):
  `(4, 4, 2, 4)` PDA example and delivery signals.
* `PDA_1_.tex`, Section V-B, Lemma 4 (lines 872–889): useless
  stars, `[F, F - Z']` MDS coded placement, and reduced memory ratio and subpacketization level.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2207_09690

open scoped BigOperators Finset Matrix

universe u v w

/-! ### Placement Delivery Arrays -/

/-- A placement delivery array (PDA) `P : ι → κ → Option (Fin S)` with column star count `Z`,
where `none` represents the star symbol `*` and `some s` represents the integer index
`s : Fin S`:
* `c1_star_count`: `*` appears `Z` times in every column `k : κ`;
* `c2_surjective`: every index `s : Fin S` appears at least once in `P`;
* `c3_subarray`: any two distinct entries `(i₁, j₁) ≠ (i₂, j₂)` carrying the same index
  `some s` lie in distinct rows and distinct columns (`i₁ ≠ i₂ ∧ j₁ ≠ j₂`) and have stars at
  both off-diagonal positions (`P i₁ j₂ = none ∧ P i₂ j₁ = none`). -/
structure IsPDA {ι κ : Type*} [Fintype ι] [Fintype κ] {S : ℕ}
    (P : ι → κ → Option (Fin S)) (Z : ℕ) : Prop where
  /-- Each column contains `Z` occurrences of `none` (`*`). -/
  c1_star_count : ∀ k : κ, #(Finset.univ.filter (fun j : ι ↦ P j k = none)) = Z
  /-- Each time-slot symbol `s : Fin S` appears at least once in the array. -/
  c2_surjective : ∀ s : Fin S, ∃ j : ι, ∃ k : κ, P j k = some s
  /-- Any two distinct occurrences of the same integer `s : Fin S` lie in distinct rows and
  columns, with `none` (`*`) at the two opposite corners of their `2 × 2` subarray. -/
  c3_subarray : ∀ (i₁ i₂ : ι) (j₁ j₂ : κ) (s : Fin S),
    (i₁, j₁) ≠ (i₂, j₂) → P i₁ j₁ = some s → P i₂ j₂ = some s →
      (i₁ ≠ i₂ ∧ j₁ ≠ j₂) ∧ (P i₁ j₂ = none ∧ P i₂ j₁ = none)

/-- Definitional unfolding of `IsPDA`. -/
theorem isPDA_def {ι κ : Type*} [Fintype ι] [Fintype κ] {S : ℕ}
    (P : ι → κ → Option (Fin S)) (Z : ℕ) :
    IsPDA P Z ↔
      (∀ k : κ, #(Finset.univ.filter (fun j : ι ↦ P j k = none)) = Z) ∧
      (∀ s : Fin S, ∃ j : ι, ∃ k : κ, P j k = some s) ∧
      (∀ (i₁ i₂ : ι) (j₁ j₂ : κ) (s : Fin S),
        (i₁, j₁) ≠ (i₂, j₂) → P i₁ j₁ = some s → P i₂ j₂ = some s →
          (i₁ ≠ i₂ ∧ j₁ ≠ j₂) ∧ (P i₁ j₂ = none ∧ P i₂ j₁ = none)) :=
  ⟨fun h ↦ ⟨h.c1_star_count, h.c2_surjective, h.c3_subarray⟩,
   fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- Equivalence characterization of `IsPDA`. -/
@[simp, grind =]
theorem isPDA_iff {ι κ : Type*} [Fintype ι] [Fintype κ] {S : ℕ}
    (P : ι → κ → Option (Fin S)) (Z : ℕ) :
    IsPDA P Z ↔
      (∀ k : κ, #(Finset.univ.filter (fun j : ι ↦ P j k = none)) = Z) ∧
      (∀ s : Fin S, ∃ j : ι, ∃ k : κ, P j k = some s) ∧
      (∀ (i₁ i₂ : ι) (j₁ j₂ : κ) (s : Fin S),
        (i₁, j₁) ≠ (i₂, j₂) → P i₁ j₁ = some s → P i₂ j₂ = some s →
          (i₁ ≠ i₂ ∧ j₁ ≠ j₂) ∧ (P i₁ j₂ = none ∧ P i₂ j₁ = none)) :=
  isPDA_def P Z

/-- A `(K, F, Z, S)` placement delivery array indexed by `Fin F` and `Fin K` with positive integer
parameters `K, F, Z, S`. -/
def IsFinPDA (K F Z S : ℕ) (P : Fin F → Fin K → Option (Fin S)) : Prop :=
  0 < K ∧ 0 < F ∧ 0 < Z ∧ 0 < S ∧ IsPDA P Z

/-- Definitional unfolding of `IsFinPDA`. -/
theorem isFinPDA_def (K F Z S : ℕ) (P : Fin F → Fin K → Option (Fin S)) :
    IsFinPDA K F Z S P ↔ 0 < K ∧ 0 < F ∧ 0 < Z ∧ 0 < S ∧ IsPDA P Z :=
  Iff.rfl

/-- Simp characterization of `IsFinPDA`. -/
@[simp, grind =]
theorem isFinPDA_iff (K F Z S : ℕ) (P : Fin F → Fin K → Option (Fin S)) :
    IsFinPDA K F Z S P ↔ 0 < K ∧ 0 < F ∧ 0 < Z ∧ 0 < S ∧ IsPDA P Z :=
  Iff.rfl

/-- A placement delivery array `P : ι → κ → Option (Fin S)` on general finite row and column index
types `ι` and `κ` has positive parameters `(K, F, Z, S)` when `K, F, Z, S > 0`,
`Fintype.card κ = K`, `Fintype.card ι = F`, and `IsPDA P Z`. -/
def IsParamPDA {ι κ : Type*} [Fintype ι] [Fintype κ] (K F Z S : ℕ)
    (P : ι → κ → Option (Fin S)) : Prop :=
  0 < K ∧ 0 < F ∧ 0 < Z ∧ 0 < S ∧ Fintype.card κ = K ∧ Fintype.card ι = F ∧ IsPDA P Z

/-- Definitional unfolding of `IsParamPDA`. -/
theorem isParamPDA_def {ι κ : Type*} [Fintype ι] [Fintype κ] (K F Z S : ℕ)
    (P : ι → κ → Option (Fin S)) :
    IsParamPDA K F Z S P ↔
      0 < K ∧ 0 < F ∧ 0 < Z ∧ 0 < S ∧ Fintype.card κ = K ∧ Fintype.card ι = F ∧ IsPDA P Z :=
  Iff.rfl

/-- Simp characterization of `IsParamPDA`. -/
@[simp, grind =]
theorem isParamPDA_iff {ι κ : Type*} [Fintype ι] [Fintype κ] (K F Z S : ℕ)
    (P : ι → κ → Option (Fin S)) :
    IsParamPDA K F Z S P ↔
      0 < K ∧ 0 < F ∧ 0 < Z ∧ 0 < S ∧ Fintype.card κ = K ∧ Fintype.card ι = F ∧ IsPDA P Z :=
  Iff.rfl

/-- On `Fin F → Fin K → Option (Fin S)`, `IsParamPDA` and `IsFinPDA` coincide. -/
theorem isParamPDA_iff_isFinPDA (K F Z S : ℕ) (P : Fin F → Fin K → Option (Fin S)) :
    IsParamPDA K F Z S P ↔ IsFinPDA K F Z S P := by
  simp [IsParamPDA, IsFinPDA]

namespace IsPDA

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {S Z : ℕ} {P : ι → κ → Option (Fin S)}

/-- In a PDA, a given integer symbol `some s` can appear at most once in each row `i`. -/
theorem row_injective_of_some (hP : IsPDA P Z) {i : ι} {j₁ j₂ : κ} {s : Fin S}
    (h₁ : P i j₁ = some s) (h₂ : P i j₂ = some s) : j₁ = j₂ := by
  by_contra hne
  have hpair : (i, j₁) ≠ (i, j₂) := fun h ↦ hne (Prod.ext_iff.mp h).2
  exact (hP.c3_subarray i i j₁ j₂ s hpair h₁ h₂).1.1 rfl

/-- In a PDA, a given integer symbol `some s` can appear at most once in each column `j`. -/
theorem col_injective_of_some (hP : IsPDA P Z) {i₁ i₂ : ι} {j : κ} {s : Fin S}
    (h₁ : P i₁ j = some s) (h₂ : P i₂ j = some s) : i₁ = i₂ := by
  by_contra hne
  have hpair : (i₁, j) ≠ (i₂, j) := fun h ↦ hne (Prod.ext_iff.mp h).1
  exact (hP.c3_subarray i₁ i₂ j j s hpair h₁ h₂).1.2 rfl

/-- Distinct entries carrying the same integer symbol `some s` lie in distinct rows and distinct
columns. -/
theorem ne_and_ne_of_eq_some (hP : IsPDA P Z) {i₁ i₂ : ι} {j₁ j₂ : κ} {s : Fin S}
    (hne : (i₁, j₁) ≠ (i₂, j₂)) (h₁ : P i₁ j₁ = some s) (h₂ : P i₂ j₂ = some s) :
    i₁ ≠ i₂ ∧ j₁ ≠ j₂ :=
  (hP.c3_subarray i₁ i₂ j₁ j₂ s hne h₁ h₂).1

/-- Distinct entries carrying the same integer symbol `some s` have stars (`none`) at both
off-diagonal positions of their `2 × 2` subarray. -/
theorem off_diag_eq_none_of_eq_some (hP : IsPDA P Z) {i₁ i₂ : ι} {j₁ j₂ : κ} {s : Fin S}
    (hne : (i₁, j₁) ≠ (i₂, j₂)) (h₁ : P i₁ j₁ = some s) (h₂ : P i₂ j₂ = some s) :
    P i₁ j₂ = none ∧ P i₂ j₁ = none :=
  (hP.c3_subarray i₁ i₂ j₁ j₂ s hne h₁ h₂).2

/-- First off-diagonal star of a `2 × 2` subarray with identical integer symbols. -/
theorem off_diag_left_eq_none (hP : IsPDA P Z) {i₁ i₂ : ι} {j₁ j₂ : κ} {s : Fin S}
    (hne : (i₁, j₁) ≠ (i₂, j₂)) (h₁ : P i₁ j₁ = some s) (h₂ : P i₂ j₂ = some s) :
    P i₁ j₂ = none :=
  (hP.c3_subarray i₁ i₂ j₁ j₂ s hne h₁ h₂).2.1

/-- Second off-diagonal star of a `2 × 2` subarray with identical integer symbols. -/
theorem off_diag_right_eq_none (hP : IsPDA P Z) {i₁ i₂ : ι} {j₁ j₂ : κ} {s : Fin S}
    (hne : (i₁, j₁) ≠ (i₂, j₂)) (h₁ : P i₁ j₁ = some s) (h₂ : P i₂ j₂ = some s) :
    P i₂ j₁ = none :=
  (hP.c3_subarray i₁ i₂ j₁ j₂ s hne h₁ h₂).2.2

/-- If a column `k : κ` exists, the per-column star count `Z` does not exceed the row count
`Fintype.card ι`. -/
theorem le_card_of_col (hP : IsPDA P Z) (k : κ) : Z ≤ Fintype.card ι := by
  rw [← hP.c1_star_count k]
  exact Finset.card_filter_le _ _

/-- In every column `k : κ` of a PDA, the number of non-star (`Option.isSome`) entries is
`Fintype.card ι - Z`, and `Z ≤ Fintype.card ι`. -/
theorem nonstar_count_col (hP : IsPDA P Z) (k : κ) :
    #(Finset.univ.filter (fun j : ι ↦ (P j k).isSome)) = Fintype.card ι - Z ∧
      Z ≤ Fintype.card ι := by
  refine ⟨?_, hP.le_card_of_col k⟩
  have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset ι))
    (p := fun j : ι ↦ (P j k).isSome)
  have hnot : Finset.univ.filter (fun j : ι ↦ ¬(P j k).isSome) =
      Finset.univ.filter (fun j : ι ↦ P j k = none) := by
    ext j
    simp
  rw [hnot, hP.c1_star_count k, Finset.card_univ] at hsum
  omega

end IsPDA

/-- The set of array positions `(j, k) : ι × κ` carrying time-slot index `s : Fin S`. -/
def pdaSlotEntries {ι κ : Type*} [Fintype ι] [Fintype κ] {S : ℕ}
    (P : ι → κ → Option (Fin S)) (s : Fin S) : Finset (ι × κ) :=
  Finset.univ.filter (fun p : ι × κ ↦ P p.1 p.2 = some s)

/-- Membership in `pdaSlotEntries`. -/
@[simp, grind =]
theorem mem_pdaSlotEntries {ι κ : Type*} [Fintype ι] [Fintype κ] {S : ℕ}
    (P : ι → κ → Option (Fin S)) (s : Fin S) (p : ι × κ) :
    p ∈ pdaSlotEntries P s ↔ P p.1 p.2 = some s := by
  simp [pdaSlotEntries]

/-- The coding gain (number of occurrences of integer `s`) of a PDA `P` at time slot `s : Fin S`. -/
def pdaCodingGain {ι κ : Type*} [Fintype ι] [Fintype κ] {S : ℕ}
    (P : ι → κ → Option (Fin S)) (s : Fin S) : ℕ :=
  #(pdaSlotEntries P s)

/-- Definitional unfolding of `pdaCodingGain`. -/
theorem pdaCodingGain_def {ι κ : Type*} [Fintype ι] [Fintype κ] {S : ℕ}
    (P : ι → κ → Option (Fin S)) (s : Fin S) :
    pdaCodingGain P s = #(pdaSlotEntries P s) :=
  rfl

/-- The finset of users `k : κ` served at time slot `s : Fin S` of a PDA `P`. -/
def pdaServedUsers {ι κ : Type*} [Fintype ι] [Fintype κ] {S : ℕ}
    (P : ι → κ → Option (Fin S)) (s : Fin S) : Finset κ :=
  Finset.univ.filter fun k : κ ↦ ∃ j : ι, P j k = some s

/-- Membership in `pdaServedUsers`. -/
@[simp, grind =]
theorem mem_pdaServedUsers {ι κ : Type*} [Fintype ι] [Fintype κ] {S : ℕ}
    (P : ι → κ → Option (Fin S)) (s : Fin S) (k : κ) :
    k ∈ pdaServedUsers P s ↔ ∃ j : ι, P j k = some s := by
  simp [pdaServedUsers]

/-- For any PDA `P`, the number of users served at time slot `s` equals `pdaCodingGain P s`. -/
theorem IsPDA.card_pdaServedUsers_eq {ι κ : Type*} [Fintype ι] [Fintype κ] {S Z : ℕ}
    {P : ι → κ → Option (Fin S)} (hP : IsPDA P Z) (s : Fin S) :
    #(pdaServedUsers P s) = pdaCodingGain P s := by
  rw [pdaCodingGain_def]
  refine (Finset.card_bij (fun p _ ↦ p.2) ?_ ?_ ?_).symm
  · intro p hp
    exact (mem_pdaServedUsers P s p.2).mpr ⟨p.1, (mem_pdaSlotEntries P s p).mp hp⟩
  · intro p₁ hp₁ p₂ hp₂ h2
    have h₁ : P p₁.1 p₁.2 = some s := (mem_pdaSlotEntries P s p₁).mp hp₁
    have h₂ : P p₂.1 p₂.2 = some s := (mem_pdaSlotEntries P s p₂).mp hp₂
    exact Prod.ext (hP.col_injective_of_some h₁ (h2 ▸ h₂)) h2
  · intro k hk
    obtain ⟨j, hj⟩ := (mem_pdaServedUsers P s k).mp hk
    exact ⟨(j, k), (mem_pdaSlotEntries P s (j, k)).mpr hj, rfl⟩

/-- By condition C2 of a PDA, the coding gain at every time slot `s : Fin S` is strictly
positive. -/
theorem IsPDA.pdaCodingGain_pos {ι κ : Type*} [Fintype ι] [Fintype κ] {S Z : ℕ}
    {P : ι → κ → Option (Fin S)} (hP : IsPDA P Z) (s : Fin S) :
    0 < pdaCodingGain P s := by
  obtain ⟨j, k, hjk⟩ := hP.c2_surjective s
  rw [pdaCodingGain, Finset.card_pos]
  exact ⟨(j, k), by simp [hjk]⟩

/-! ### Centralized Coded Caching System and Uncoded PDA Realization -/

/-- A centralized `F_div`-division `(K, M, N)` coded caching scheme for user index type `κ`
(cardinality `K`), packet index type `ι_pkt` (cardinality `F_div`), file count `N`, per-file cached
packet count `Z_cached`, broadcast time-slot count `S`, and packet alphabet `α`:
* `place`: maps each user `k : κ` and file library `W : Fin N → ι_pkt → α` to user `k`'s cached
  contents `Fin N → CacheIdx k → α` (with `Fintype.card (CacheIdx k) = Z_cached` for all `k`),
  independently of the demand vector;
* `deliver`: maps the file library `W` and demand vector `d : κ → Fin N` to `S` broadcast coded
  packets `Fin S → α`;
* `decode`: allows each user `k : κ` to reconstruct all `F_div` packets of its requested file
  `W (d k) : ι_pkt → α` solely from `d`, its local cache `place k W`, and the broadcast signal
  `deliver W d`, using exactly the broadcast slots `s` with `k ∈ servedUsers s` (`decode_slot_local`
  and `decode_slot_sensitive`). -/
structure CodedCachingScheme (κ : Type u) (ι_pkt : Type v) [Fintype κ] [Fintype ι_pkt]
    (N F_div Z_cached S : ℕ) (α : Type w) where
  /-- Per-file cache index type for each user `k : κ`. -/
  CacheIdx : κ → Type u
  /-- Finite type instance on each user's per-file cache index type. -/
  [fintypeCacheIdx : ∀ k : κ, Fintype (CacheIdx k)]
  /-- The packet index type has cardinality `F_div`. -/
  card_pkt : Fintype.card ι_pkt = F_div
  /-- Every user caches `Z_cached` items per file. -/
  card_cache : ∀ k : κ, Fintype.card (CacheIdx k) = Z_cached
  /-- Placement phase: user `k`'s cache contents generated from the file library `W`. -/
  place : ∀ (k : κ), (Fin N → ι_pkt → α) → (Fin N → CacheIdx k → α)
  /-- Delivery phase: broadcast signal of length `S` generated from library `W` and demand `d`. -/
  deliver : (Fin N → ι_pkt → α) → (κ → Fin N) → (Fin S → α)
  /-- Decoding phase: user `k` reconstructs its requested file from `d`, its local cache, and the
  received broadcast signal. -/
  decode : ∀ (k : κ), (κ → Fin N) → (Fin N → CacheIdx k → α) → (Fin S → α) → (ι_pkt → α)
  /-- Users served by each broadcast time slot `s : Fin S`. -/
  servedUsers : Fin S → Finset κ
  /-- Slot locality: user `k`'s decoder reads only broadcast slots `s` with `k ∈ servedUsers s`. -/
  decode_slot_local : ∀ (k : κ) (d : κ → Fin N) (c : Fin N → CacheIdx k → α)
    (Y₁ Y₂ : Fin S → α), (∀ s : Fin S, k ∈ servedUsers s → Y₁ s = Y₂ s) →
    decode k d c Y₁ = decode k d c Y₂
  /-- Strict slot sensitivity: altering slot `s` changes the decoded output of every user
  `k ∈ servedUsers s`. -/
  decode_slot_sensitive : ∀ (s : Fin S) (k : κ), k ∈ servedUsers s →
    ∀ (d : κ → Fin N) (c : Fin N → CacheIdx k → α) (Y₁ Y₂ : Fin S → α),
    (∀ s' : Fin S, s' ≠ s → Y₁ s' = Y₂ s') → Y₁ s ≠ Y₂ s →
    decode k d c Y₁ ≠ decode k d c Y₂
  /-- Correctness of decoding: every user `k` exactly recovers all packets of `W (d k)`. -/
  decodable : ∀ (W : Fin N → ι_pkt → α) (d : κ → Fin N) (k : κ),
    decode k d (place k W) (deliver W d) = W (d k)

attribute [local instance] CodedCachingScheme.fintypeCacheIdx

namespace CodedCachingScheme

variable {κ : Type u} {ι_pkt : Type v} [Fintype κ] [Fintype ι_pkt]
  {N F_div Z_cached S : ℕ} {α : Type w}

/-- The normalized cache memory ratio `M / N = Z_cached / F_div` of a coded caching scheme. -/
def memoryRatio (_ : CodedCachingScheme κ ι_pkt N F_div Z_cached S α) : ℚ :=
  (Z_cached : ℚ) / (F_div : ℚ)

/-- Definitional unfolding of `CodedCachingScheme.memoryRatio`. -/
@[simp, grind =]
theorem memoryRatio_def (scheme : CodedCachingScheme κ ι_pkt N F_div Z_cached S α) :
    scheme.memoryRatio = (Z_cached : ℚ) / (F_div : ℚ) :=
  rfl

/-- The normalized delivery transmission rate `R = S / F_div` of a coded caching scheme. -/
def transmissionRate (_ : CodedCachingScheme κ ι_pkt N F_div Z_cached S α) : ℚ :=
  (S : ℚ) / (F_div : ℚ)

/-- Definitional unfolding of `CodedCachingScheme.transmissionRate`. -/
@[simp, grind =]
theorem transmissionRate_def (scheme : CodedCachingScheme κ ι_pkt N F_div Z_cached S α) :
    scheme.transmissionRate = (S : ℚ) / (F_div : ℚ) :=
  rfl

/-- The coding gain (number of served users) at time slot `s : Fin S`. -/
def codingGain (scheme : CodedCachingScheme κ ι_pkt N F_div Z_cached S α) (s : Fin S) : ℕ :=
  #(scheme.servedUsers s)

/-- Definitional unfolding of `CodedCachingScheme.codingGain`. -/
theorem codingGain_def (scheme : CodedCachingScheme κ ι_pkt N F_div Z_cached S α) (s : Fin S) :
    scheme.codingGain s = #(scheme.servedUsers s) :=
  rfl

section

open PaperLib

/-- Canonical embedding of an `F_div`-division packet-level `CodedCachingScheme` over a finite
packet alphabet `α` (`0 < F_div`) into the shared `PaperLib` entropy-level carrier
`InformationTheory.CachingScheme` with normalized per-user cache budget
`M = (N : ℝ) * (Z_cached : ℝ) / (F_div : ℝ)` and full demand set `Set.univ`. -/
noncomputable def toInformationTheoryCachingScheme [DecidableEq ι_pkt] [Fintype α]
    (scheme : CodedCachingScheme κ ι_pkt N F_div Z_cached S α) (hF : 0 < F_div) :
    InformationTheory.CachingScheme κ (Fin N) (ι_pkt → α)
      ((N : ℝ) * (Z_cached : ℝ) / (F_div : ℝ)) where
  cacheType k := Fin N → scheme.CacheIdx k → α
  instFintypeCache k := by classical exact inferInstance
  place k W := scheme.place k W
  cacheBound k := by
    classical
    have hcard_c : Fintype.card (Fin N → scheme.CacheIdx k → α) =
        (Fintype.card α) ^ (N * Z_cached) := by
      simp [scheme.card_cache k, ← pow_mul, mul_comm]
    have hcard_w : Fintype.card (ι_pkt → α) = (Fintype.card α) ^ F_div := by
      simp [scheme.card_pkt]
    rw [Fintype.card_congr (Equiv.refl _), hcard_c, hcard_w]
    push_cast
    rw [Real.log_pow, Real.log_pow]
    have hF_ne : (F_div : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hF.ne'
    exact le_of_eq (by push_cast; field_simp)
  msgType _ := Fin S → α
  instFintypeMsg _ := inferInstance
  deliver d W := scheme.deliver W d
  decode d k c Y := scheme.decode k d c Y
  admissible := Set.univ
  correct d _ k W := scheme.decodable W d k

/-- Every demand vector `d` under `scheme.toInformationTheoryCachingScheme hF` achieves normalized
delivery rate `(S : ℝ) / (F_div : ℝ)` whenever `2 ≤ Fintype.card α`. -/
theorem toInformationTheoryCachingScheme_rate [DecidableEq ι_pkt] [Fintype α]
    (scheme : CodedCachingScheme κ ι_pkt N F_div Z_cached S α) (hF : 0 < F_div)
    (hα : 2 ≤ Fintype.card α) (d : κ → Fin N) :
    (scheme.toInformationTheoryCachingScheme hF).rate d = (S : ℝ) / (F_div : ℝ) := by
  rw [InformationTheory.CachingScheme.rate_def]
  change Real.log (Fintype.card (Fin S → α) : ℝ) /
      Real.log (Fintype.card (ι_pkt → α) : ℝ) = (S : ℝ) / (F_div : ℝ)
  have hcard_m : Fintype.card (Fin S → α) = (Fintype.card α) ^ S := by simp
  have hcard_w : Fintype.card (ι_pkt → α) = (Fintype.card α) ^ F_div := by
    simp [scheme.card_pkt]
  rw [hcard_m, hcard_w]
  push_cast
  rw [Real.log_pow, Real.log_pow]
  have hlog : Real.log (Fintype.card α : ℝ) ≠ 0 :=
    ne_of_gt (Real.log_pos (by exact_mod_cast (by omega : 1 < Fintype.card α)))
  exact mul_div_mul_right _ _ hlog

/-- When `Nonempty (κ → Fin N)` and `2 ≤ Fintype.card α`, the peak normalized delivery rate of
`scheme.toInformationTheoryCachingScheme hF` equals `(S : ℝ) / (F_div : ℝ)`. -/
theorem toInformationTheoryCachingScheme_peakRate [DecidableEq ι_pkt] [Fintype α]
    (scheme : CodedCachingScheme κ ι_pkt N F_div Z_cached S α) (hF : 0 < F_div)
    (hα : 2 ≤ Fintype.card α) [Nonempty (κ → Fin N)] :
    (scheme.toInformationTheoryCachingScheme hF).peakRate = (S : ℝ) / (F_div : ℝ) := by
  rw [InformationTheory.CachingScheme.peakRate_def]
  have himg : (scheme.toInformationTheoryCachingScheme hF).rate ''
      (scheme.toInformationTheoryCachingScheme hF).admissible =
      {(S : ℝ) / (F_div : ℝ)} := by
    ext r
    simp only [Set.mem_image, Set.mem_singleton_iff]
    constructor
    · rintro ⟨d, _, rfl⟩
      exact scheme.toInformationTheoryCachingScheme_rate hF hα d
    · rintro rfl
      exact ⟨Classical.arbitrary _, trivial,
        scheme.toInformationTheoryCachingScheme_rate hF hα _⟩
  rw [himg, csSup_singleton]

end

end CodedCachingScheme

/-- The per-file cached packet index subtype `{j : ι // P j k = none}` for user `k : κ` under a
placement delivery array `P`. -/
abbrev PDACacheIdx {ι κ : Type*} {S : ℕ} (P : ι → κ → Option (Fin S)) (k : κ) : Type _ :=
  {j : ι // P j k = none}

/-- For a PDA `P` with parameter `Z`, the number of cached packets per file for user `k` is `Z`. -/
theorem card_pdaCacheIdx {ι κ : Type*} [Fintype ι] [Fintype κ] {S Z : ℕ}
    {P : ι → κ → Option (Fin S)} (hP : IsPDA P Z) (k : κ) :
    Fintype.card (PDACacheIdx P k) = Z := by
  rw [Fintype.card_subtype, hP.c1_star_count k]

/-- Uncoded PDA placement phase: user `k` caches packet `j` of every file `n : Fin N` whenever
`P j k = none` (`*`). -/
def pdaPlacement {ι κ : Type*} {S N : ℕ} {α : Type*}
    (P : ι → κ → Option (Fin S)) (k : κ) (W : Fin N → ι → α) :
    Fin N → PDACacheIdx P k → α :=
  fun n j ↦ W n j.1

/-- Evaluation of `pdaPlacement`. -/
@[simp, grind =]
theorem pdaPlacement_apply {ι κ : Type*} {S N : ℕ} {α : Type*}
    (P : ι → κ → Option (Fin S)) (k : κ) (W : Fin N → ι → α)
    (n : Fin N) (j : PDACacheIdx P k) :
    pdaPlacement P k W n j = W n j.1 :=
  rfl

/-- PDA delivery phase: at time slot `s : Fin S`, the server broadcasts the sum of all requested
packets `W (d k) j` over all positions `(j, k)` with `P j k = some s`. -/
def pdaDelivery {ι κ : Type*} [Fintype ι] [Fintype κ] {S N : ℕ} {α : Type*} [AddCommMonoid α]
    (P : ι → κ → Option (Fin S)) (W : Fin N → ι → α) (d : κ → Fin N) (s : Fin S) : α :=
  ∑ p ∈ pdaSlotEntries P s, W (d p.2) p.1

/-- Evaluation of `pdaDelivery`. -/
@[simp, grind =]
theorem pdaDelivery_apply {ι κ : Type*} [Fintype ι] [Fintype κ] {S N : ℕ} {α : Type*}
    [AddCommMonoid α] (P : ι → κ → Option (Fin S)) (W : Fin N → ι → α)
    (d : κ → Fin N) (s : Fin S) :
    pdaDelivery P W d s = ∑ p ∈ pdaSlotEntries P s, W (d p.2) p.1 :=
  rfl

/-- Helper lemma: for any PDA `P`, if `P j k = some s` and `p ∈ pdaSlotEntries P s` with
`p ≠ (j, k)`, then `P p.1 k = none`, so user `k` has cached packet `p.1` of every file. -/
theorem IsPDA.other_slot_entry_cached {ι κ : Type*} [Fintype ι] [Fintype κ] {S Z : ℕ}
    {P : ι → κ → Option (Fin S)} (hP : IsPDA P Z) {j : ι} {k : κ} {s : Fin S}
    (hjk : P j k = some s) {p : ι × κ} (hp : p ∈ pdaSlotEntries P s) (hne : p ≠ (j, k)) :
    P p.1 k = none :=
  hP.off_diag_left_eq_none hne (mem_pdaSlotEntries P s p |>.mp hp) hjk

/-- PDA decoding phase: to recover packet `j` of its requested file `W (d k)`, user `k` reads
`Z_k (d k) ⟨j, h⟩` directly from its cache if `P j k = none`, and otherwise (when
`P j k = some s`) subtracts from the broadcast signal `Y s` all other packets in time slot `s`,
each of which lies in user `k`'s cache by condition C3-(b). -/
def pdaDecode {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {S Z N : ℕ} {α : Type*} [AddCommGroup α] {P : ι → κ → Option (Fin S)} (hP : IsPDA P Z)
    (k : κ) (d : κ → Fin N) (Z_k : Fin N → PDACacheIdx P k → α) (Y : Fin S → α) (j : ι) : α :=
  match h : P j k with
  | none => Z_k (d k) ⟨j, h⟩
  | some s =>
      Y s - ∑ p ∈ (pdaSlotEntries P s).erase (j, k) |>.attach,
        Z_k (d p.1.2) ⟨p.1.1,
          hP.other_slot_entry_cached h (Finset.mem_of_mem_erase p.2) (Finset.ne_of_mem_erase p.2)⟩

/-- Slot locality of `pdaDecode`: `pdaDecode` depends only on slots `s` with
`k ∈ pdaServedUsers P s`. -/
theorem pdaDecode_slot_local {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {S Z N : ℕ} {α : Type*} [AddCommGroup α]
    {P : ι → κ → Option (Fin S)} (hP : IsPDA P Z) (k : κ) (d : κ → Fin N)
    (Z_k : Fin N → PDACacheIdx P k → α) (Y₁ Y₂ : Fin S → α)
    (hY : ∀ s : Fin S, k ∈ pdaServedUsers P s → Y₁ s = Y₂ s) :
    pdaDecode hP k d Z_k Y₁ = pdaDecode hP k d Z_k Y₂ := by
  ext j
  unfold pdaDecode
  split
  · rfl
  · rename_i s hjk
    have hk : k ∈ pdaServedUsers P s := (mem_pdaServedUsers P s k).mpr ⟨j, hjk⟩
    rw [hY s hk]

/-- Strict slot sensitivity of `pdaDecode`: altering broadcast slot `s` strictly alters the decoded
output for every user `k ∈ pdaServedUsers P s`. -/
theorem pdaDecode_slot_sensitive {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {S Z N : ℕ} {α : Type*} [AddCommGroup α]
    {P : ι → κ → Option (Fin S)} (hP : IsPDA P Z) (s : Fin S) (k : κ)
    (hk : k ∈ pdaServedUsers P s) (d : κ → Fin N) (Z_k : Fin N → PDACacheIdx P k → α)
    (Y₁ Y₂ : Fin S → α) (_ : ∀ s' : Fin S, s' ≠ s → Y₁ s' = Y₂ s') (hYs : Y₁ s ≠ Y₂ s) :
    pdaDecode hP k d Z_k Y₁ ≠ pdaDecode hP k d Z_k Y₂ := by
  obtain ⟨j, hjk⟩ := (mem_pdaServedUsers P s k).mp hk
  intro heq
  have hj := congrFun heq j
  unfold pdaDecode at hj
  split at hj
  · rename_i hnone
    rw [hjk] at hnone
    simp at hnone
  · rename_i s' hjk'
    rw [hjk] at hjk'
    cases hjk'
    exact hYs (sub_left_inj.mp hj)

/-- Correctness of PDA decoding: for every file library `W`, demand vector `d`, user `k`, and
packet `j`, `pdaDecode` reconstructs `W (d k) j` from user `k`'s cache `pdaPlacement P k W` and the
broadcast signal `pdaDelivery P W d`. -/
theorem pdaDecode_apply_correct {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {S Z N : ℕ} {α : Type*} [AddCommGroup α]
    {P : ι → κ → Option (Fin S)} (hP : IsPDA P Z)
    (W : Fin N → ι → α) (d : κ → Fin N) (k : κ) (j : ι) :
    pdaDecode hP k d (pdaPlacement P k W) (pdaDelivery P W d) j = W (d k) j := by
  unfold pdaDecode
  split
  · rfl
  · rename_i s hjk
    have hmem : (j, k) ∈ pdaSlotEntries P s := by simp [hjk]
    have hsum_attach :
        (∑ p ∈ (pdaSlotEntries P s).erase (j, k) |>.attach,
          pdaPlacement P k W (d p.1.2) ⟨p.1.1,
            hP.other_slot_entry_cached hjk
              (Finset.mem_of_mem_erase p.2) (Finset.ne_of_mem_erase p.2)⟩) =
        ∑ p ∈ (pdaSlotEntries P s).erase (j, k), W (d p.2) p.1 := by
      simpa [pdaPlacement] using
        (Finset.sum_attach ((pdaSlotEntries P s).erase (j, k)) (fun p : ι × κ ↦ W (d p.2) p.1))
    rw [hsum_attach, pdaDelivery_apply, ← Finset.add_sum_erase _ _ hmem, add_sub_cancel_right]

/-- Functional correctness of PDA decoding across all packets of user `k`'s requested file. -/
theorem pdaDecode_correct {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {S Z N : ℕ} {α : Type*} [AddCommGroup α]
    {P : ι → κ → Option (Fin S)} (hP : IsPDA P Z)
    (W : Fin N → ι → α) (d : κ → Fin N) (k : κ) :
    pdaDecode hP k d (pdaPlacement P k W) (pdaDelivery P W d) = W (d k) := by
  ext j
  exact pdaDecode_apply_correct hP W d k j

/-- The centralized coded caching scheme associated with a PDA `P : ι → κ → Option (Fin S)` of
column star count `Z` and row count `Fintype.card ι = F`. -/
def pdaScheme {ι κ : Type u} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {S Z F : ℕ} {P : ι → κ → Option (Fin S)} (hP : IsPDA P Z) (hF : Fintype.card ι = F)
    (N : ℕ) (α : Type v) [AddCommGroup α] :
    CodedCachingScheme κ ι N F Z S α where
  CacheIdx := PDACacheIdx P
  card_pkt := hF
  card_cache := card_pdaCacheIdx hP
  place := pdaPlacement P
  deliver := pdaDelivery P
  decode := pdaDecode hP
  servedUsers := pdaServedUsers P
  decode_slot_local := pdaDecode_slot_local hP
  decode_slot_sensitive := pdaDecode_slot_sensitive hP
  decodable := pdaDecode_correct hP

/-- The memory ratio of `pdaScheme` is `(Z : ℚ) / (F : ℚ)`. -/
@[simp, grind =]
theorem pdaScheme_memoryRatio {ι κ : Type u} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {S Z F : ℕ} {P : ι → κ → Option (Fin S)}
    (hP : IsPDA P Z) (hF : Fintype.card ι = F) (N : ℕ) (α : Type v) [AddCommGroup α] :
    (pdaScheme hP hF N α).memoryRatio = (Z : ℚ) / (F : ℚ) :=
  rfl

/-- The transmission rate of `pdaScheme` is `(S : ℚ) / (F : ℚ)`. -/
@[simp, grind =]
theorem pdaScheme_transmissionRate {ι κ : Type u} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {S Z F : ℕ} {P : ι → κ → Option (Fin S)}
    (hP : IsPDA P Z) (hF : Fintype.card ι = F) (N : ℕ) (α : Type v) [AddCommGroup α] :
    (pdaScheme hP hF N α).transmissionRate = (S : ℚ) / (F : ℚ) :=
  rfl

/-- The coding gain of `pdaScheme` at time slot `s` is `pdaCodingGain P s`. -/
@[simp, grind =]
theorem pdaScheme_codingGain {ι κ : Type u} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {S Z F : ℕ} {P : ι → κ → Option (Fin S)}
    (hP : IsPDA P Z) (hF : Fintype.card ι = F) (N : ℕ) (α : Type v) [AddCommGroup α] (s : Fin S) :
    (pdaScheme hP hF N α).codingGain s = pdaCodingGain P s :=
  hP.card_pdaServedUsers_eq s

/-- Given any `(K, F, Z, S)` placement delivery array `P : ι → κ → Option (Fin S)`, there exists an
`F`-division `(K, M, N)` coded caching scheme with memory ratio `Z / F` and transmission rate
`S / F`. -/
theorem lemma1_codedCaching_of_pda {ι κ : Type u} [Fintype ι] [Fintype κ]
    {K F Z S : ℕ} {P : ι → κ → Option (Fin S)}
    (hP : IsParamPDA K F Z S P) (N : ℕ) (α : Type v) [AddCommGroup α] :
    ∃ scheme : CodedCachingScheme κ ι N F Z S α,
      scheme.memoryRatio = (Z : ℚ) / (F : ℚ) ∧
      scheme.transmissionRate = (S : ℚ) / (F : ℚ) ∧
      ∀ s : Fin S, scheme.codingGain s = pdaCodingGain P s := by
  classical
  exact ⟨pdaScheme hP.2.2.2.2.2.2 hP.2.2.2.2.2.1 N α, rfl, rfl,
    pdaScheme_codingGain hP.2.2.2.2.2.2 hP.2.2.2.2.2.1 N α⟩

/-- Specialization of `lemma1_codedCaching_of_pda` to a `(K, F, Z, S)` PDA on
`Fin F → Fin K → Option (Fin S)`. -/
theorem lemma1_codedCaching_of_isFinPDA {K F Z S : ℕ} {P : Fin F → Fin K → Option (Fin S)}
    (hP : IsFinPDA K F Z S P) (N : ℕ) (α : Type v) [AddCommGroup α] :
    ∃ scheme : CodedCachingScheme (Fin K) (Fin F) N F Z S α,
      scheme.memoryRatio = (Z : ℚ) / (F : ℚ) ∧
      scheme.transmissionRate = (S : ℚ) / (F : ℚ) ∧
      ∀ s : Fin S, scheme.codingGain s = pdaCodingGain P s :=
  lemma1_codedCaching_of_pda ((isParamPDA_iff_isFinPDA K F Z S P).mpr hP) N α

/-! ### Benchmark `(4, 4, 2, 4)` PDA and Delivery Verification -/

/-- The `(4, 4, 2, 4)` placement delivery array:
```
  0  *  *  3
  *  1  2  *
  1  *  *  2
  *  0  3  *
```
realizing a `4`-division `(4, 2, 4)` coded caching scheme. -/
def example1PDA : Fin 4 → Fin 4 → Option (Fin 4)
  | 0, 0 => some 0
  | 0, 1 => none
  | 0, 2 => none
  | 0, 3 => some 3
  | 1, 0 => none
  | 1, 1 => some 1
  | 1, 2 => some 2
  | 1, 3 => none
  | 2, 0 => some 1
  | 2, 1 => none
  | 2, 2 => none
  | 2, 3 => some 2
  | 3, 0 => none
  | 3, 1 => some 0
  | 3, 2 => some 3
  | 3, 3 => none

/-- `example1PDA` is a valid placement delivery array with `Z = 2` stars per column. -/
theorem isPDA_example1PDA : IsPDA example1PDA 2 :=
  ⟨by decide, by decide, by decide⟩

/-- `example1PDA` is a `(4, 4, 2, 4)` placement delivery array. -/
theorem isFinPDA_example1PDA : IsFinPDA 4 4 2 4 example1PDA :=
  ⟨by decide, by decide, by decide, by decide, isPDA_example1PDA⟩

/-- The coded caching scheme realized from `example1PDA` has memory ratio `1 / 2` and transmission
rate `1`. -/
theorem example1_memoryRatio_and_rate (N : ℕ) (α : Type*) [AddCommGroup α] :
    (pdaScheme isPDA_example1PDA (Fintype.card_fin 4) N α).memoryRatio = 1 / 2 ∧
      (pdaScheme isPDA_example1PDA (Fintype.card_fin 4) N α).transmissionRate = 1 := by
  constructor <;> norm_num [pdaScheme_memoryRatio, pdaScheme_transmissionRate]

/-- For the demand vector `d = (0, 1, 2, 3)`, the four time-slot broadcast signals of `example1PDA`
are `W_{0,0} + W_{1,3}`, `W_{0,2} + W_{1,1}`, `W_{2,1} + W_{3,2}`, and `W_{2,3} + W_{3,0}`. -/
theorem example1_delivery_signals {α : Type*} [AddCommMonoid α] (W : Fin 4 → Fin 4 → α) :
    pdaDelivery example1PDA W id 0 = W 0 0 + W 1 3 ∧
    pdaDelivery example1PDA W id 1 = W 1 1 + W 0 2 ∧
    pdaDelivery example1PDA W id 2 = W 2 1 + W 3 2 ∧
    pdaDelivery example1PDA W id 3 = W 3 0 + W 2 3 := by
  have h0 : pdaSlotEntries example1PDA 0 = {(0, 0), (3, 1)} := by decide
  have h1 : pdaSlotEntries example1PDA 1 = {(1, 1), (2, 0)} := by decide
  have h2 : pdaSlotEntries example1PDA 2 = {(1, 2), (2, 3)} := by decide
  have h3 : pdaSlotEntries example1PDA 3 = {(0, 3), (3, 2)} := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [pdaDelivery_apply, h0, Finset.sum_pair (by decide)]; rfl
  · rw [pdaDelivery_apply, h1, Finset.sum_pair (by decide)]; rfl
  · rw [pdaDelivery_apply, h2, Finset.sum_pair (by decide)]; rfl
  · rw [pdaDelivery_apply, h3, Finset.sum_pair (by decide)]; rfl

/-! ### Useful and Useless Stars -/

/-- A star entry `P i j = none` is useful if it is contained in a `2 × 2` subarray with some integer
`s : Fin S` at the two adjacent corners `(i, j')` and `(i', j)`. -/
def IsUsefulStar {ι κ : Type*} {S : ℕ} (P : ι → κ → Option (Fin S)) (i : ι) (j : κ) : Prop :=
  P i j = none ∧ ∃ (i' : ι) (j' : κ) (s : Fin S), P i j' = some s ∧ P i' j = some s

/-- Definitional unfolding of `IsUsefulStar`. -/
theorem isUsefulStar_def {ι κ : Type*} {S : ℕ} (P : ι → κ → Option (Fin S)) (i : ι) (j : κ) :
    IsUsefulStar P i j ↔
      P i j = none ∧ ∃ (i' : ι) (j' : κ) (s : Fin S), P i j' = some s ∧ P i' j = some s :=
  Iff.rfl

/-- Simp characterization of `IsUsefulStar`. -/
@[simp, grind =]
theorem isUsefulStar_iff {ι κ : Type*} {S : ℕ} (P : ι → κ → Option (Fin S)) (i : ι) (j : κ) :
    IsUsefulStar P i j ↔
      P i j = none ∧ ∃ (i' : ι) (j' : κ) (s : Fin S), P i j' = some s ∧ P i' j = some s :=
  Iff.rfl

/-- In a PDA, `IsUsefulStar P i j` is equivalent to `(i, j)` appearing as an off-diagonal star in a
full C3-(b) `2 × 2` subarray with distinct rows `i' ≠ i`, distinct columns `j' ≠ j`,
`P i j' = some s`, `P i' j = some s`, and `P i j = P i' j' = none`. -/
theorem IsPDA.isUsefulStar_iff_subarray {ι κ : Type*} [Fintype ι] [Fintype κ] {S Z : ℕ}
    {P : ι → κ → Option (Fin S)} (hP : IsPDA P Z) (i : ι) (j : κ) :
    IsUsefulStar P i j ↔
      P i j = none ∧ ∃ (i' : ι) (j' : κ) (s : Fin S),
        i' ≠ i ∧ j' ≠ j ∧ P i j' = some s ∧ P i' j = some s ∧ P i' j' = none := by
  constructor
  · rintro ⟨hij, i', j', s, hij', hi'j⟩
    have hi' : i' ≠ i := by
      rintro rfl
      rw [hij] at hi'j
      simp at hi'j
    have hj' : j' ≠ j := by
      rintro rfl
      rw [hij] at hij'
      simp at hij'
    have hpair : (i, j') ≠ (i', j) := fun h ↦ hi' (Prod.ext_iff.mp h).1.symm
    have hnone : P i' j' = none := hP.off_diag_right_eq_none hpair hij' hi'j
    exact ⟨hij, i', j', s, hi', hj', hij', hi'j, hnone⟩
  · rintro ⟨hij, i', j', s, -, -, hij', hi'j, -⟩
    exact ⟨hij, i', j', s, hij', hi'j⟩

/-- A star entry `P i j = none` is useless if it is not contained in any C3-(b) `2 × 2` subarray,
so it never assists any user in cancelling interfering packets during delivery. -/
def IsUselessStar {ι κ : Type*} {S : ℕ} (P : ι → κ → Option (Fin S)) (i : ι) (j : κ) : Prop :=
  P i j = none ∧ ¬∃ (i' : ι) (j' : κ) (s : Fin S), P i j' = some s ∧ P i' j = some s

/-- Definitional unfolding of `IsUselessStar`. -/
theorem isUselessStar_def {ι κ : Type*} {S : ℕ} (P : ι → κ → Option (Fin S)) (i : ι) (j : κ) :
    IsUselessStar P i j ↔
      P i j = none ∧ ¬∃ (i' : ι) (j' : κ) (s : Fin S), P i j' = some s ∧ P i' j = some s :=
  Iff.rfl

/-- Simp characterization of `IsUselessStar`. -/
@[simp, grind =]
theorem isUselessStar_iff {ι κ : Type*} {S : ℕ} (P : ι → κ → Option (Fin S)) (i : ι) (j : κ) :
    IsUselessStar P i j ↔
      P i j = none ∧ ¬∃ (i' : ι) (j' : κ) (s : Fin S), P i j' = some s ∧ P i' j = some s :=
  Iff.rfl

/-- A useless star is in particular a star (`P i j = none`). -/
theorem IsUselessStar.eq_none {ι κ : Type*} {S : ℕ} {P : ι → κ → Option (Fin S)} {i : ι} {j : κ}
    (h : IsUselessStar P i j) : P i j = none :=
  h.1

/-- `IsUselessStar P i j` holds if and only if `P i j = none` and `¬IsUsefulStar P i j`. -/
theorem isUselessStar_iff_eq_none_and_not_isUsefulStar {ι κ : Type*} {S : ℕ}
    (P : ι → κ → Option (Fin S)) (i : ι) (j : κ) :
    IsUselessStar P i j ↔ P i j = none ∧ ¬IsUsefulStar P i j :=
  ⟨fun ⟨h₁, h₂⟩ ↦ ⟨h₁, fun ⟨_, h₃⟩ ↦ h₂ h₃⟩,
   fun ⟨h₁, h₂⟩ ↦ ⟨h₁, fun h₃ ↦ h₂ ⟨h₁, h₃⟩⟩⟩

/-- Every star entry `P i j = none` is either a useful star or a useless star. -/
theorem isUsefulStar_or_isUselessStar_of_eq_none {ι κ : Type*} {S : ℕ}
    {P : ι → κ → Option (Fin S)} {i : ι} {j : κ} (h : P i j = none) :
    IsUsefulStar P i j ∨ IsUselessStar P i j := by
  by_cases hex : ∃ (i' : ι) (j' : κ) (s : Fin S), P i j' = some s ∧ P i' j = some s
  · exact Or.inl ⟨h, hex⟩
  · exact Or.inr ⟨h, hex⟩

/-- No position can be simultaneously a useful star and a useless star. -/
theorem not_isUsefulStar_and_isUselessStar {ι κ : Type*} {S : ℕ}
    (P : ι → κ → Option (Fin S)) (i : ι) (j : κ) :
    ¬(IsUsefulStar P i j ∧ IsUselessStar P i j) :=
  fun ⟨h₁, h₂⟩ ↦ h₂.2 h₁.2

/-- If `P i₁ j₁ = some s` and `P i₂ j₂ = some s` at two distinct positions `(i₁, j₁) ≠ (i₂, j₂)` of
a PDA, then both off-diagonal positions `(i₁, j₂)` and `(i₂, j₁)` are useful stars and therefore
not useless stars. -/
theorem IsPDA.not_isUselessStar_of_same_symbol {ι κ : Type*} [Fintype ι] [Fintype κ] {S Z : ℕ}
    {P : ι → κ → Option (Fin S)} (hP : IsPDA P Z) {i₁ i₂ : ι} {j₁ j₂ : κ} {s : Fin S}
    (hne : (i₁, j₁) ≠ (i₂, j₂)) (h₁ : P i₁ j₁ = some s) (h₂ : P i₂ j₂ = some s) :
    ¬IsUselessStar P i₁ j₂ ∧ ¬IsUselessStar P i₂ j₁ := by
  have _ := hP.off_diag_eq_none_of_eq_some hne h₁ h₂
  refine ⟨fun hu ↦ hu.2 ⟨i₂, j₁, s, h₁, h₂⟩, fun hu ↦ hu.2 ⟨i₁, j₂, s, h₂, h₁⟩⟩

/-! ### MDS Generator Matrices and Coded Placement -/

/-- A matrix `G : Matrix (Fin k) ι Fq` over a field `Fq` is an `[F, k]` MDS generator matrix if
every `k`-element subset of columns of `G` is linearly independent over `Fq`. -/
def IsMDSGeneratorMatrix {ι Fq : Type*} [Field Fq] {k : ℕ} (G : Matrix (Fin k) ι Fq) : Prop :=
  ∀ A : Finset ι, #A = k → LinearIndepOn Fq G.col (A : Set ι)

/-- Definitional unfolding of `IsMDSGeneratorMatrix`. -/
theorem isMDSGeneratorMatrix_def {ι Fq : Type*} [Field Fq] {k : ℕ} (G : Matrix (Fin k) ι Fq) :
    IsMDSGeneratorMatrix G ↔ ∀ A : Finset ι, #A = k → LinearIndepOn Fq G.col (A : Set ι) :=
  Iff.rfl

/-- Simp characterization of `IsMDSGeneratorMatrix`. -/
@[simp, grind =]
theorem isMDSGeneratorMatrix_iff {ι Fq : Type*} [Field Fq] {k : ℕ} (G : Matrix (Fin k) ι Fq) :
    IsMDSGeneratorMatrix G ↔ ∀ A : Finset ι, #A = k → LinearIndepOn Fq G.col (A : Set ι) :=
  Iff.rfl

/-- Connection to `TauCeti.IsMDS`: any full-row-rank generator matrix `G : Matrix (Fin k) ι Fq` of
a Maximum Distance Separable linear code `C : TauCeti.LinearCode Fq ι` satisfies
`IsMDSGeneratorMatrix G`. -/
theorem isMDSGeneratorMatrix_of_isMDS {ι Fq : Type*} [Field Fq] [DecidableEq Fq] [Fintype ι]
    {k : ℕ} {C : TauCeti.LinearCode Fq ι} {G : Matrix (Fin k) ι Fq}
    (hMDS : TauCeti.IsMDS C) (hG : C.IsGeneratorMatrix G) (hli : LinearIndependent Fq G.row) :
    IsMDSGeneratorMatrix G := by
  have hk : k = Module.finrank Fq C := by
    simpa using TauCeti.LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent hG hli
  intro A hA
  have hncard : (A : Set ι).ncard = Module.finrank Fq C := by
    rw [Set.ncard_coe_finset, hA, hk]
  exact (TauCeti.LinearCode.isMDS_iff_linearIndepOn_col_of_isGeneratorMatrix hMDS.ne_bot hG hli).mp
    hMDS (A : Set ι) hncard

/-- Conversely, if `G : Matrix (Fin k) ι Fq` has linearly independent rows (`0 < k`) and satisfies
`IsMDSGeneratorMatrix G`, then the linear code `G.generatedBy` is Maximum Distance Separable
(`TauCeti.IsMDS G.generatedBy`). -/
theorem isMDS_generatedBy_of_isMDSGeneratorMatrix {ι Fq : Type*} [Field Fq] [DecidableEq Fq]
    [Fintype ι] {k : ℕ} (hk : 0 < k) {G : Matrix (Fin k) ι Fq}
    (hli : LinearIndependent Fq G.row) (hG : IsMDSGeneratorMatrix G) :
    TauCeti.IsMDS G.generatedBy := by
  classical
  have hgen : G.generatedBy.IsGeneratorMatrix G :=
    (TauCeti.LinearCode.isGeneratorMatrix_def G.generatedBy G).mpr rfl
  have hdim : Module.finrank Fq G.generatedBy = k := by
    simpa using
      (TauCeti.LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent hgen hli).symm
  have hne_bot : G.generatedBy ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hdim
    omega
  rw [TauCeti.LinearCode.isMDS_iff_linearIndepOn_col_of_isGeneratorMatrix hne_bot hgen hli]
  intro s hs
  have hcard : s.toFinset.card = k := by
    rw [← Set.ncard_eq_toFinset_card', hs, hdim]
  simpa using hG s.toFinset hcard

/-- The restricted encoding linear map `(Fin k → Fq) →ₗ[Fq] (A → Fq)` associated with a generator
matrix `G : Matrix (Fin k) ι Fq` and a coordinate subset `A : Finset ι`. -/
def mdsRestrictLinearMap {ι Fq : Type*} [Field Fq] {k : ℕ}
    (G : Matrix (Fin k) ι Fq) (A : Finset ι) : (Fin k → Fq) →ₗ[Fq] (A → Fq) :=
  (G.submatrix id (Subtype.val : A → ι)).vecMulLinear

/-- Evaluation of `mdsRestrictLinearMap`. -/
@[simp, grind =]
theorem mdsRestrictLinearMap_apply {ι Fq : Type*} [Field Fq] {k : ℕ}
    (G : Matrix (Fin k) ι Fq) (A : Finset ι) (w : Fin k → Fq) (j : A) :
    mdsRestrictLinearMap G A w j = (w ᵥ* G) j.1 := by
  simp [mdsRestrictLinearMap, Matrix.vecMul_apply, dotProduct]

/-- For an MDS generator matrix `G : Matrix (Fin k) ι Fq` and any coordinate subset `A : Finset ι`
of cardinality `#A = k`, the restricted encoding linear map `mdsRestrictLinearMap G A` is
bijective. -/
theorem IsMDSGeneratorMatrix.bijective_mdsRestrictLinearMap {ι Fq : Type*} [Field Fq] {k : ℕ}
    {G : Matrix (Fin k) ι Fq} (hG : IsMDSGeneratorMatrix G) {A : Finset ι} (hA : #A = k) :
    Function.Bijective (mdsRestrictLinearMap G A) := by
  let M : Matrix (Fin k) A Fq := G.submatrix id Subtype.val
  have hcard : Fintype.card A = k := by simpa using hA
  have hfin : Module.finrank Fq (Fin k → Fq) = Module.finrank Fq (A → Fq) := by
    simp [hcard]
  have hli : LinearIndependent Fq (fun i : A ↦ G.col i) := hG A hA
  have hcol : Mᵀ.row = fun i : A ↦ G.col i := rfl
  have hrk : M.rank = Fintype.card A := by
    rw [← Matrix.rank_transpose, Matrix.rank_eq_finrank_span_row, hcol]
    exact (linearIndependent_iff_card_eq_finrank_span.mp hli).symm
  have hrange : LinearMap.range M.vecMulLinear = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [← Matrix.generatedBy_def, Matrix.generatedBy_eq_span_rows,
      ← Matrix.rank_eq_finrank_span_row, hrk, Module.finrank_fintype_fun_eq_card]
  have hsurj : Function.Surjective M.vecMulLinear := LinearMap.range_eq_top.mp hrange
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mpr hsurj, hsurj⟩

/-- The linear equivalence `(Fin k → Fq) ≃ₗ[Fq] (A → Fq)` induced by an MDS generator matrix
`G : Matrix (Fin k) ι Fq` on any `k`-element coordinate subset `A : Finset ι`. -/
noncomputable def IsMDSGeneratorMatrix.restrictLinearEquiv {ι Fq : Type*} [Field Fq] {k : ℕ}
    {G : Matrix (Fin k) ι Fq} (hG : IsMDSGeneratorMatrix G) {A : Finset ι} (hA : #A = k) :
    (Fin k → Fq) ≃ₗ[Fq] (A → Fq) :=
  LinearEquiv.ofBijective (mdsRestrictLinearMap G A) (hG.bijective_mdsRestrictLinearMap hA)

/-- Applying `restrictLinearEquiv` evaluates `(w ᵥ* G)` on `A`. -/
@[simp, grind =]
theorem IsMDSGeneratorMatrix.restrictLinearEquiv_apply {ι Fq : Type*} [Field Fq] {k : ℕ}
    {G : Matrix (Fin k) ι Fq} (hG : IsMDSGeneratorMatrix G) {A : Finset ι} (hA : #A = k)
    (w : Fin k → Fq) (j : A) :
    hG.restrictLinearEquiv hA w j = (w ᵥ* G) j.1 :=
  mdsRestrictLinearMap_apply G A w j

/-- Explicit `[F, k]` Vandermonde generator matrix `G r j = (v j) ^ (r : ℕ)` associated with an
evaluation map `v : ι → Fq`. -/
def vandermondeGeneratorMatrix {ι Fq : Type*} [Field Fq] (k : ℕ) (v : ι → Fq) :
    Matrix (Fin k) ι Fq :=
  Matrix.of (fun (r : Fin k) (j : ι) ↦ (v j) ^ (r : ℕ))

/-- For any injective evaluation map `v : ι → Fq` into a field `Fq`, the `[F, k]` Vandermonde
matrix `vandermondeGeneratorMatrix k v` is an MDS generator matrix. -/
theorem isMDSGeneratorMatrix_vandermonde {ι Fq : Type*} [Field Fq] (k : ℕ) {v : ι → Fq}
    (hv : Function.Injective v) :
    IsMDSGeneratorMatrix (vandermondeGeneratorMatrix k v) := by
  intro A hA
  have hcard : Fintype.card A = Fintype.card (Fin k) := by simp [hA]
  let e : Fin k ≃ A := (Fintype.equivOfCardEq hcard).symm
  let V : Matrix (Fin k) (Fin k) Fq := Matrix.vandermonde (fun c : Fin k ↦ v (e c).1)
  have hV_det : V.det ≠ 0 := by
    rw [Matrix.det_vandermonde]
    refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_
    have hij : i ≠ j := ne_of_lt (Finset.mem_Ioi.mp hj)
    exact sub_ne_zero.mpr fun hveq ↦ hij (e.injective (Subtype.ext (hv hveq.symm)))
  have hli_V : LinearIndependent Fq V.row := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hmul : g ᵥ* V = (0 : Fin k → Fq) ᵥ* V := by
      rw [Matrix.zero_vecMul]
      ext c
      simpa [Matrix.vecMul_apply, dotProduct] using congrFun hg c
    have hV_unit : IsUnit V := (Matrix.isUnit_iff_isUnit_det V).mpr (isUnit_iff_ne_zero.mpr hV_det)
    exact congrFun (Matrix.vecMul_injective_of_isUnit hV_unit hmul) i
  have hV_eq : V.row = (fun c : Fin k ↦ (vandermondeGeneratorMatrix k v).col (e c)) := by
    ext c r
    rfl
  rw [hV_eq] at hli_V
  exact (linearIndependent_equiv e).mp hli_V

/-! ### Reduced-Subpacketization Coded Caching Scheme via Useless Stars -/

/-- In a PDA `P` with `Z` stars per column, if `U k : Finset ι` consists of useless stars in column
`k` and has cardinality `#(U k) = Z'`, then `U k` is a subset of the stars in column `k`. -/
theorem uselessStarFinset_subset_stars {ι κ : Type*} [Fintype ι] {S : ℕ}
    {P : ι → κ → Option (Fin S)} {U : κ → Finset ι}
    (hU : ∀ k : κ, ∀ i ∈ U k, IsUselessStar P i k) (k : κ) :
    U k ⊆ Finset.univ.filter (fun i : ι ↦ P i k = none) := by
  intro i hi
  simp [(hU k i hi).eq_none]

/-- The number `Z'` of useless stars in a column `k` cannot exceed the total number `Z` of stars in
column `k`. -/
theorem IsPDA.useless_card_le {ι κ : Type*} [Fintype ι] [Fintype κ] {S Z Z' : ℕ}
    {P : ι → κ → Option (Fin S)} (hP : IsPDA P Z) {U : κ → Finset ι}
    (hU : ∀ k : κ, ∀ i ∈ U k, IsUselessStar P i k) (hcard : ∀ k : κ, #(U k) = Z') (k : κ) :
    Z' ≤ Z := by
  rw [← hcard k, ← hP.c1_star_count k]
  exact Finset.card_le_card (uselessStarFinset_subset_stars hU k)

/-- The active (non-deleted) star indices `{i : ι // P i k = none ∧ i ∉ U k}` cached by user `k` in
the MDS coded-placement scheme after deleting the useless star set `U k`. -/
abbrev MDSCacheIdx {ι κ : Type*} {S : ℕ} (P : ι → κ → Option (Fin S))
    (U : κ → Finset ι) (k : κ) : Type _ :=
  {i : ι // P i k = none ∧ i ∉ U k}

/-- After deleting `Z'` useless stars `U k` from column `k` of a PDA with `Z` stars per column, user
`k` caches `Z - Z'` active stars per file. -/
theorem IsPDA.card_mdsCacheIdx {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] {S Z Z' : ℕ}
    {P : ι → κ → Option (Fin S)} (hP : IsPDA P Z) {U : κ → Finset ι}
    (hU : ∀ k : κ, ∀ i ∈ U k, IsUselessStar P i k) (hcard : ∀ k : κ, #(U k) = Z') (k : κ) :
    Fintype.card (MDSCacheIdx P U k) = Z - Z' := by
  rw [Fintype.card_subtype]
  have heq : Finset.univ.filter (fun i : ι ↦ P i k = none ∧ i ∉ U k) =
      (Finset.univ.filter (fun i : ι ↦ P i k = none)) \ U k := by
    ext i
    simp
  rw [heq, Finset.card_sdiff_of_subset (uselessStarFinset_subset_stars hU k),
    hP.c1_star_count k, hcard k]

/-- The finset `(U k)ᶜ` of non-deleted rows in column `k`. -/
def activeRowFinset {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (U : κ → Finset ι) (k : κ) : Finset ι :=
  (U k)ᶜ

/-- Membership in `activeRowFinset`. -/
@[simp, grind =]
theorem mem_activeRowFinset {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (U : κ → Finset ι) (k : κ) (i : ι) :
    i ∈ activeRowFinset U k ↔ i ∉ U k :=
  Finset.mem_compl

/-- The complement `activeRowFinset U k` of the `Z'` deleted useless stars in column `k` has
cardinality `F - Z'` whenever `Fintype.card ι = F`. -/
theorem card_activeRowFinset {ι κ : Type*} [Fintype ι] [DecidableEq ι] {F Z' : ℕ}
    (hF : Fintype.card ι = F) {U : κ → Finset ι} (hcard : ∀ k : κ, #(U k) = Z') (k : κ) :
    #(activeRowFinset U k) = F - Z' := by
  rw [activeRowFinset, Finset.card_compl, hF, hcard k]

/-- MDS coded placement: each file `W n : Fin (F - Z') → Fq` is encoded via `G` into `F` coded
packets `W n ᵥ* G : ι → Fq`, and user `k` caches `(W n ᵥ* G) j.1` for all active stars
`j : MDSCacheIdx P U k`. -/
def mdsPlacement {ι κ Fq : Type*} [Field Fq] {S F Z' N : ℕ}
    (P : ι → κ → Option (Fin S)) (U : κ → Finset ι) (G : Matrix (Fin (F - Z')) ι Fq)
    (k : κ) (W : Fin N → Fin (F - Z') → Fq) :
    Fin N → MDSCacheIdx P U k → Fq :=
  fun n j ↦ (W n ᵥ* G) j.1

/-- Evaluation of `mdsPlacement`. -/
@[simp, grind =]
theorem mdsPlacement_apply {ι κ Fq : Type*} [Field Fq] {S F Z' N : ℕ}
    (P : ι → κ → Option (Fin S)) (U : κ → Finset ι) (G : Matrix (Fin (F - Z')) ι Fq)
    (k : κ) (W : Fin N → Fin (F - Z') → Fq) (n : Fin N) (j : MDSCacheIdx P U k) :
    mdsPlacement P U G k W n j = (W n ᵥ* G) j.1 :=
  rfl

/-- MDS coded delivery: at time slot `s : Fin S`, the server broadcasts the sum of the MDS-encoded
packets `(W (d k) ᵥ* G) j` over all positions `(j, k)` with `P j k = some s`. -/
def mdsDelivery {ι κ Fq : Type*} [Fintype ι] [Fintype κ] [Field Fq] {S F Z' N : ℕ}
    (P : ι → κ → Option (Fin S)) (G : Matrix (Fin (F - Z')) ι Fq)
    (W : Fin N → Fin (F - Z') → Fq) (d : κ → Fin N) (s : Fin S) : Fq :=
  pdaDelivery P (fun n ↦ W n ᵥ* G) d s

/-- Evaluation of `mdsDelivery`. -/
@[simp, grind =]
theorem mdsDelivery_apply {ι κ Fq : Type*} [Fintype ι] [Fintype κ] [Field Fq] {S F Z' N : ℕ}
    (P : ι → κ → Option (Fin S)) (G : Matrix (Fin (F - Z')) ι Fq)
    (W : Fin N → Fin (F - Z') → Fq) (d : κ → Fin N) (s : Fin S) :
    mdsDelivery P G W d s = ∑ p ∈ pdaSlotEntries P s, (W (d p.2) ᵥ* G) p.1 :=
  rfl

/-- Key structural lemma for MDS coded decoding: if `P j k = some s` and `p ∈ pdaSlotEntries P s`
with `p ≠ (j, k)`, then `(p.1, k)` is a useful star in column `k`, and therefore `p.1` lies in user
`k`'s reduced cache `MDSCacheIdx P U k` (`P p.1 k = none ∧ p.1 ∉ U k`). -/
theorem IsPDA.other_slot_entry_mem_mdsCacheIdx {ι κ : Type*} [Fintype ι] [Fintype κ] {S Z : ℕ}
    {P : ι → κ → Option (Fin S)} (hP : IsPDA P Z) {U : κ → Finset ι}
    (hU : ∀ k : κ, ∀ i ∈ U k, IsUselessStar P i k) {j : ι} {k : κ} {s : Fin S}
    (hjk : P j k = some s) {p : ι × κ} (hp : p ∈ pdaSlotEntries P s) (hne : p ≠ (j, k)) :
    P p.1 k = none ∧ p.1 ∉ U k := by
  have hp_eq : P p.1 p.2 = some s := (mem_pdaSlotEntries P s p).mp hp
  refine ⟨hP.off_diag_left_eq_none hne hp_eq hjk, fun hmem ↦ ?_⟩
  exact (hP.not_isUselessStar_of_same_symbol hne hp_eq hjk).1 (hU k p.1 hmem)

/-- Recovery of the `F - Z'` non-deleted coded packets `(W (d k) ᵥ* G) j.1` for
`j : activeRowFinset U k` from user `k`'s reduced cache `Z_k` and the broadcast signal `Y`. -/
def mdsDecodeCodedPackets {ι κ Fq : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] [Field Fq] {S Z N : ℕ}
    {P : ι → κ → Option (Fin S)} (hP : IsPDA P Z) {U : κ → Finset ι}
    (hU : ∀ k : κ, ∀ i ∈ U k, IsUselessStar P i k)
    (k : κ) (d : κ → Fin N) (Z_k : Fin N → MDSCacheIdx P U k → Fq) (Y : Fin S → Fq)
    (j : activeRowFinset U k) : Fq :=
  match h : P j.1 k with
  | none => Z_k (d k) ⟨j.1, h, (mem_activeRowFinset U k j.1).mp j.2⟩
  | some s =>
      Y s - ∑ p ∈ (pdaSlotEntries P s).erase (j.1, k) |>.attach,
        Z_k (d p.1.2) ⟨p.1.1,
          hP.other_slot_entry_mem_mdsCacheIdx hU h
            (Finset.mem_of_mem_erase p.2) (Finset.ne_of_mem_erase p.2)⟩

/-- For every non-deleted row `j : activeRowFinset U k`, `mdsDecodeCodedPackets` exactly recovers
the encoded packet `(W (d k) ᵥ* G) j.1`. -/
theorem mdsDecodeCodedPackets_correct {ι κ Fq : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] [Field Fq] {S Z F Z' N : ℕ}
    {P : ι → κ → Option (Fin S)} (hP : IsPDA P Z) {U : κ → Finset ι}
    (hU : ∀ k : κ, ∀ i ∈ U k, IsUselessStar P i k) (G : Matrix (Fin (F - Z')) ι Fq)
    (W : Fin N → Fin (F - Z') → Fq) (d : κ → Fin N) (k : κ) (j : activeRowFinset U k) :
    mdsDecodeCodedPackets hP hU k d (mdsPlacement P U G k W) (mdsDelivery P G W d) j =
      (W (d k) ᵥ* G) j.1 := by
  unfold mdsDecodeCodedPackets
  split
  · rfl
  · rename_i s hjk
    have hmem : (j.1, k) ∈ pdaSlotEntries P s := by simp [hjk]
    have hsum_attach :
        (∑ p ∈ (pdaSlotEntries P s).erase (j.1, k) |>.attach,
          mdsPlacement P U G k W (d p.1.2) ⟨p.1.1,
            hP.other_slot_entry_mem_mdsCacheIdx hU hjk
              (Finset.mem_of_mem_erase p.2) (Finset.ne_of_mem_erase p.2)⟩) =
        ∑ p ∈ (pdaSlotEntries P s).erase (j.1, k), (W (d p.2) ᵥ* G) p.1 := by
      simpa [mdsPlacement] using
        (Finset.sum_attach ((pdaSlotEntries P s).erase (j.1, k))
          (fun p : ι × κ ↦ (W (d p.2) ᵥ* G) p.1))
    rw [hsum_attach, mdsDelivery_apply, ← Finset.add_sum_erase _ _ hmem, add_sub_cancel_right]

/-- Full MDS decoding map: user `k` first recovers the `F - Z'` coded packets indexed by
`activeRowFinset U k` via `mdsDecodeCodedPackets`, and then applies the inverse of the restricted
`[F, F - Z']` MDS encoding equivalence `hG.restrictLinearEquiv` to reconstruct
`W (d k) : Fin (F - Z') → Fq`. -/
noncomputable def mdsDecode {ι κ Fq : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] [Field Fq] {S Z F Z' N : ℕ}
    {P : ι → κ → Option (Fin S)} (hP : IsPDA P Z) (hF : Fintype.card ι = F)
    {U : κ → Finset ι} (hU : ∀ k : κ, ∀ i ∈ U k, IsUselessStar P i k)
    (hcard : ∀ k : κ, #(U k) = Z') {G : Matrix (Fin (F - Z')) ι Fq} (hG : IsMDSGeneratorMatrix G)
    (k : κ) (d : κ → Fin N) (Z_k : Fin N → MDSCacheIdx P U k → Fq) (Y : Fin S → Fq) :
    Fin (F - Z') → Fq :=
  (hG.restrictLinearEquiv (card_activeRowFinset hF hcard k)).symm
    (mdsDecodeCodedPackets hP hU k d Z_k Y)

/-- Slot locality of `mdsDecode`: `mdsDecode` depends only on broadcast slots `s` with
`k ∈ pdaServedUsers P s`. -/
theorem mdsDecode_slot_local {ι κ Fq : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] [Field Fq] {S Z F Z' N : ℕ}
    {P : ι → κ → Option (Fin S)} (hP : IsPDA P Z) (hF : Fintype.card ι = F)
    {U : κ → Finset ι} (hU : ∀ k : κ, ∀ i ∈ U k, IsUselessStar P i k)
    (hcard : ∀ k : κ, #(U k) = Z') {G : Matrix (Fin (F - Z')) ι Fq} (hG : IsMDSGeneratorMatrix G)
    (k : κ) (d : κ → Fin N) (Z_k : Fin N → MDSCacheIdx P U k → Fq) (Y₁ Y₂ : Fin S → Fq)
    (hY : ∀ s : Fin S, k ∈ pdaServedUsers P s → Y₁ s = Y₂ s) :
    mdsDecode hP hF hU hcard hG k d Z_k Y₁ = mdsDecode hP hF hU hcard hG k d Z_k Y₂ := by
  unfold mdsDecode
  congr 1
  ext j
  unfold mdsDecodeCodedPackets
  split
  · rfl
  · rename_i s hjk
    have hk : k ∈ pdaServedUsers P s := (mem_pdaServedUsers P s k).mpr ⟨j.1, hjk⟩
    rw [hY s hk]

/-- Strict slot sensitivity of `mdsDecode`: altering broadcast slot `s` strictly alters the MDS
decoded output for every user `k ∈ pdaServedUsers P s`, because every non-star entry
`P j k = some s` lies in `activeRowFinset U k`. -/
theorem mdsDecode_slot_sensitive {ι κ Fq : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] [Field Fq] {S Z F Z' N : ℕ}
    {P : ι → κ → Option (Fin S)} (hP : IsPDA P Z) (hF : Fintype.card ι = F)
    {U : κ → Finset ι} (hU : ∀ k : κ, ∀ i ∈ U k, IsUselessStar P i k)
    (hcard : ∀ k : κ, #(U k) = Z') {G : Matrix (Fin (F - Z')) ι Fq} (hG : IsMDSGeneratorMatrix G)
    (s : Fin S) (k : κ) (hk : k ∈ pdaServedUsers P s)
    (d : κ → Fin N) (Z_k : Fin N → MDSCacheIdx P U k → Fq) (Y₁ Y₂ : Fin S → Fq)
    (_ : ∀ s' : Fin S, s' ≠ s → Y₁ s' = Y₂ s') (hYs : Y₁ s ≠ Y₂ s) :
    mdsDecode hP hF hU hcard hG k d Z_k Y₁ ≠ mdsDecode hP hF hU hcard hG k d Z_k Y₂ := by
  obtain ⟨j, hjk⟩ := (mem_pdaServedUsers P s k).mp hk
  have hj_not_U : j ∉ U k := fun hmem ↦ by
    have hnone := (hU k j hmem).eq_none
    rw [hjk] at hnone
    simp at hnone
  have hj_mem : j ∈ activeRowFinset U k := (mem_activeRowFinset U k j).mpr hj_not_U
  intro heq
  unfold mdsDecode at heq
  have hcod := (hG.restrictLinearEquiv (card_activeRowFinset hF hcard k)).symm.injective heq
  have hj := congrFun hcod ⟨j, hj_mem⟩
  unfold mdsDecodeCodedPackets at hj
  split at hj
  · rename_i hnone
    rw [hjk] at hnone
    simp at hnone
  · rename_i s' hjk'
    rw [hjk] at hjk'
    cases hjk'
    exact hYs (sub_left_inj.mp hj)

/-- Correctness of MDS decoding: for every file library `W : Fin N → Fin (F - Z') → Fq`, demand
vector `d : κ → Fin N`, and user `k : κ`, `mdsDecode` reconstructs `W (d k)`. -/
theorem mdsDecode_correct {ι κ Fq : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] [Field Fq] {S Z F Z' N : ℕ}
    {P : ι → κ → Option (Fin S)} (hP : IsPDA P Z) (hF : Fintype.card ι = F)
    {U : κ → Finset ι} (hU : ∀ k : κ, ∀ i ∈ U k, IsUselessStar P i k)
    (hcard : ∀ k : κ, #(U k) = Z') {G : Matrix (Fin (F - Z')) ι Fq} (hG : IsMDSGeneratorMatrix G)
    (W : Fin N → Fin (F - Z') → Fq) (d : κ → Fin N) (k : κ) :
    mdsDecode hP hF hU hcard hG k d (mdsPlacement P U G k W) (mdsDelivery P G W d) = W (d k) := by
  unfold mdsDecode
  have heq : mdsDecodeCodedPackets hP hU k d (mdsPlacement P U G k W) (mdsDelivery P G W d) =
      hG.restrictLinearEquiv (card_activeRowFinset hF hcard k) (W (d k)) := by
    ext j
    exact mdsDecodeCodedPackets_correct hP hU G W d k j
  rw [heq, LinearEquiv.symm_apply_apply]

/-- The `(F - Z')`-division centralized coded caching scheme obtained by deleting `Z'` useless
stars `U k` per column of a PDA `P` and encoding each file with an `[F, F - Z']` MDS generator
matrix `G`. -/
noncomputable def mdsCodedCachingScheme {ι κ : Type u} {Fq : Type v} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] [Field Fq] {S Z F Z' : ℕ}
    {P : ι → κ → Option (Fin S)} (hP : IsPDA P Z) (hF : Fintype.card ι = F)
    {U : κ → Finset ι} (hU : ∀ k : κ, ∀ i ∈ U k, IsUselessStar P i k)
    (hcard : ∀ k : κ, #(U k) = Z') {G : Matrix (Fin (F - Z')) ι Fq} (hG : IsMDSGeneratorMatrix G)
    (N : ℕ) :
    CodedCachingScheme κ (Fin (F - Z')) N (F - Z') (Z - Z') S Fq where
  CacheIdx := MDSCacheIdx P U
  card_pkt := Fintype.card_fin (F - Z')
  card_cache := hP.card_mdsCacheIdx hU hcard
  place := mdsPlacement P U G
  deliver := mdsDelivery P G
  decode := mdsDecode hP hF hU hcard hG
  servedUsers := pdaServedUsers P
  decode_slot_local := mdsDecode_slot_local hP hF hU hcard hG
  decode_slot_sensitive := mdsDecode_slot_sensitive hP hF hU hcard hG
  decodable := mdsDecode_correct hP hF hU hcard hG

/-- The memory ratio of `mdsCodedCachingScheme` is `(Z - Z' : ℚ) / (F - Z' : ℚ)`. -/
@[simp, grind =]
theorem mdsCodedCachingScheme_memoryRatio {ι κ : Type u} {Fq : Type v} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] [Field Fq] {S Z F Z' : ℕ}
    {P : ι → κ → Option (Fin S)} (hP : IsPDA P Z) (hF : Fintype.card ι = F)
    {U : κ → Finset ι} (hU : ∀ k : κ, ∀ i ∈ U k, IsUselessStar P i k)
    (hcard : ∀ k : κ, #(U k) = Z') {G : Matrix (Fin (F - Z')) ι Fq} (hG : IsMDSGeneratorMatrix G)
    (N : ℕ) :
    (mdsCodedCachingScheme hP hF hU hcard hG N).memoryRatio =
      ((Z - Z' : ℕ) : ℚ) / ((F - Z' : ℕ) : ℚ) :=
  rfl

/-- The transmission rate of `mdsCodedCachingScheme` is `(S : ℚ) / (F - Z' : ℚ)`. -/
@[simp, grind =]
theorem mdsCodedCachingScheme_transmissionRate {ι κ : Type u} {Fq : Type v} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] [Field Fq] {S Z F Z' : ℕ}
    {P : ι → κ → Option (Fin S)} (hP : IsPDA P Z) (hF : Fintype.card ι = F)
    {U : κ → Finset ι} (hU : ∀ k : κ, ∀ i ∈ U k, IsUselessStar P i k)
    (hcard : ∀ k : κ, #(U k) = Z') {G : Matrix (Fin (F - Z')) ι Fq} (hG : IsMDSGeneratorMatrix G)
    (N : ℕ) :
    (mdsCodedCachingScheme hP hF hU hcard hG N).transmissionRate =
      (S : ℚ) / ((F - Z' : ℕ) : ℚ) :=
  rfl

/-- At every time slot `s : Fin S`, the coding gain of `mdsCodedCachingScheme` is identical to the
coding gain of the original uncoded scheme `pdaScheme`. -/
@[simp, grind =]
theorem mdsCodedCachingScheme_codingGain_eq {ι κ : Type u} {Fq : Type v} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] [Field Fq] {S Z F Z' : ℕ}
    {P : ι → κ → Option (Fin S)} (hP : IsPDA P Z) (hF : Fintype.card ι = F)
    {U : κ → Finset ι} (hU : ∀ k : κ, ∀ i ∈ U k, IsUselessStar P i k)
    (hcard : ∀ k : κ, #(U k) = Z') {G : Matrix (Fin (F - Z')) ι Fq} (hG : IsMDSGeneratorMatrix G)
    (N : ℕ) (s : Fin S) :
    (mdsCodedCachingScheme hP hF hU hcard hG N).codingGain s =
      (pdaScheme hP hF N Fq).codingGain s :=
  rfl

/-- For any `(K, F, Z, S)` PDA `P` having `Z'` useless stars in each column and any `[F, F - Z']`
MDS generator matrix `G` over a field `Fq`, there exists an `(F - Z')`-division `(K, M, N)` coded
caching scheme with memory ratio `(Z - Z') / (F - Z')`, transmission rate `S / (F - Z')`, and the
same coding gain at every time slot `s : Fin S` as the original PDA scheme. -/
theorem lemma4_codedCaching_of_useless_stars {ι κ : Type u} {Fq : Type v} [Fintype ι] [Fintype κ]
    [Field Fq] {K F Z S Z' : ℕ}
    {P : ι → κ → Option (Fin S)} (hP : IsParamPDA K F Z S P)
    {U : κ → Finset ι} (hU : ∀ k : κ, ∀ i ∈ U k, IsUselessStar P i k)
    (hcard : ∀ k : κ, #(U k) = Z') {G : Matrix (Fin (F - Z')) ι Fq} (hG : IsMDSGeneratorMatrix G)
    (N : ℕ) :
    ∃ scheme : CodedCachingScheme κ (Fin (F - Z')) N (F - Z') (Z - Z') S Fq,
      scheme.memoryRatio = (Z - Z' : ℚ) / (F - Z' : ℚ) ∧
      scheme.transmissionRate = (S : ℚ) / (F - Z' : ℚ) ∧
      ∀ s : Fin S, scheme.codingGain s = pdaCodingGain P s := by
  classical
  have hPDA : IsPDA P Z := hP.2.2.2.2.2.2
  have hF : Fintype.card ι = F := hP.2.2.2.2.2.1
  have hK_pos : 0 < Fintype.card κ := by rw [hP.2.2.2.2.1]; exact hP.1
  obtain ⟨k₀⟩ := Fintype.card_pos_iff.mp hK_pos
  have hZ'_le_Z : Z' ≤ Z := hPDA.useless_card_le hU hcard k₀
  have hZ_le_F : Z ≤ F := hF ▸ hPDA.le_card_of_col k₀
  have hZ'_le_F : Z' ≤ F := hZ'_le_Z.trans hZ_le_F
  refine ⟨mdsCodedCachingScheme hPDA hF hU hcard hG N, ?_, ?_, ?_⟩
  · simp [Nat.cast_sub hZ'_le_Z, Nat.cast_sub hZ'_le_F]
  · simp [Nat.cast_sub hZ'_le_F]
  · intro s
    rw [mdsCodedCachingScheme_codingGain_eq, pdaScheme_codingGain]

/-- Unconditional existence of the `(F - Z')`-division MDS coded caching scheme over any field `Fq`
admitting an injection `v : ι → Fq` (for example any finite field of size `q ≥ F` or any
characteristic-zero field), realized using the explicit Vandermonde MDS generator matrix. -/
theorem lemma4_codedCaching_of_useless_stars_of_injective {ι κ : Type u} {Fq : Type v}
    [Fintype ι] [Fintype κ] [Field Fq] {K F Z S Z' : ℕ}
    {P : ι → κ → Option (Fin S)} (hP : IsParamPDA K F Z S P)
    {U : κ → Finset ι} (hU : ∀ k : κ, ∀ i ∈ U k, IsUselessStar P i k)
    (hcard : ∀ k : κ, #(U k) = Z') {v : ι → Fq} (hv : Function.Injective v) (N : ℕ) :
    ∃ scheme : CodedCachingScheme κ (Fin (F - Z')) N (F - Z') (Z - Z') S Fq,
      scheme.memoryRatio = (Z - Z' : ℚ) / (F - Z' : ℚ) ∧
      scheme.transmissionRate = (S : ℚ) / (F - Z' : ℚ) ∧
      ∀ s : Fin S, scheme.codingGain s = pdaCodingGain P s :=
  lemma4_codedCaching_of_useless_stars hP hU hcard (isMDSGeneratorMatrix_vandermonde (F - Z') hv) N

/-- **Lemma 4 (unconditional prime-field existence, lines 878–882)**: for any `(K, F, Z, S)` PDA `P`
having `Z'` useless stars in each column, there exists a prime `q ≥ F` and an `(F - Z')`-division
`(K, M, N)` coded caching scheme over `ZMod q` with memory ratio `(Z - Z') / (F - Z')`,
transmission rate `S / (F - Z')`, and identical coding gain at every time slot `s : Fin S`. -/
theorem lemma4_codedCaching_of_useless_stars_exists_prime {ι κ : Type u}
    [Fintype ι] [Fintype κ] {K F Z S Z' : ℕ}
    {P : ι → κ → Option (Fin S)} (hP : IsParamPDA K F Z S P)
    {U : κ → Finset ι} (hU : ∀ k : κ, ∀ i ∈ U k, IsUselessStar P i k)
    (hcard : ∀ k : κ, #(U k) = Z') (N : ℕ) :
    ∃ (q : ℕ) (_ : Fact q.Prime)
      (scheme : CodedCachingScheme κ (Fin (F - Z')) N (F - Z') (Z - Z') S (ZMod q)),
      scheme.memoryRatio = (Z - Z' : ℚ) / (F - Z' : ℚ) ∧
      scheme.transmissionRate = (S : ℚ) / (F - Z' : ℚ) ∧
      ∀ s : Fin S, scheme.codingGain s = pdaCodingGain P s := by
  obtain ⟨q, hFq, hq_prime⟩ := Nat.exists_infinite_primes F
  have hfact : Fact q.Prime := ⟨hq_prime⟩
  have hcard_le : Fintype.card ι ≤ Fintype.card (ZMod q) := by
    rw [hP.2.2.2.2.2.1, ZMod.card]
    exact hFq
  let eι := Fintype.equivFin ι
  let eF := Fintype.equivFin (ZMod q)
  let v : ι → ZMod q := fun i ↦ eF.symm (Fin.castLE hcard_le (eι i))
  have hv : Function.Injective v :=
    eF.symm.injective.comp ((Fin.castLE_injective hcard_le).comp eι.injective)
  obtain ⟨scheme, hmem, hrate, hgain⟩ :=
    lemma4_codedCaching_of_useless_stars_of_injective hP hU hcard hv N
  exact ⟨q, hfact, scheme, hmem, hrate, hgain⟩

/-- When `0 < Z'` useless stars are deleted from each column of a PDA with `Z < F`, the resulting
MDS coded-placement scheme achieves a strictly smaller memory ratio
`(Z - Z') / (F - Z') < Z / F`. -/
theorem memoryRatio_mds_lt {F Z Z' : ℕ} (hZ' : 0 < Z') (hZ'_le : Z' ≤ Z) (hZF : Z < F) :
    (Z - Z' : ℚ) / (F - Z' : ℚ) < (Z : ℚ) / (F : ℚ) := by
  have hF_pos : (0 : ℚ) < (F : ℚ) := by exact_mod_cast (lt_of_lt_of_le hZ' hZ'_le |>.trans hZF)
  have hFZ'_pos : (0 : ℚ) < (F : ℚ) - (Z' : ℚ) := by
    have : (Z' : ℚ) < (F : ℚ) := by exact_mod_cast (lt_of_le_of_lt hZ'_le hZF)
    linarith
  rw [div_lt_div_iff₀ hFZ'_pos hF_pos]
  have hZ'_pos : (0 : ℚ) < (Z' : ℚ) := by exact_mod_cast hZ'
  have hZF_q : (Z : ℚ) < (F : ℚ) := by exact_mod_cast hZF
  nlinarith

/-- Deleting `0 < Z'` useless stars per column strictly reduces the subpacketization level
`F - Z' < F` whenever `0 < F`. -/
theorem subpacketization_mds_lt {F Z' : ℕ} (hF : 0 < F) (hZ' : 0 < Z') :
    F - Z' < F :=
  Nat.sub_lt hF hZ'

end Papers.arxiv_2207_09690
