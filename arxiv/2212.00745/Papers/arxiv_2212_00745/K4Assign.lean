module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Teeradej Kittipassorn, Thanaporn Sumalroj,
   "Multithreshold multipartite graphs with small parts", arXiv:2212.00745,
   https://arxiv.org/abs/2212.00745, DOI: https://doi.org/10.1016/j.disc.2024.113979. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Sort
public import Papers.arxiv_2212_00745.K4Matchings

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Canonical `(A, B)` and `(A, B, ε)` Rank Assignments on 4-Part Blocks

Block counts, piece-sum indexing, canonical vertex rank assignments `abRanks` and `abEpsRanks`,
Types I–IV classification, `ε`-shift identities, Case 3.2 cross-sum parity, and intra-block
pair-sum classification from Kittipassorn and Sumalroj, *Multithreshold multipartite graphs with
small parts* (`arXiv:2212.00745`, `main.tex`), proved under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2212_00745.abSize`, `Papers.arxiv_2212_00745.abEpsSize`,
  `Papers.arxiv_2212_00745.abEpsSize_eq_sum`, `Papers.arxiv_2212_00745.abPiece`,
  `Papers.arxiv_2212_00745.abEpsPiece`, `Papers.arxiv_2212_00745.abToAbEpsEmbed`,
  `Papers.arxiv_2212_00745.abRanks`, `Papers.arxiv_2212_00745.abEpsRanks`
* `Papers.arxiv_2212_00745.IsAbEpsTypeI`, `Papers.arxiv_2212_00745.IsAbEpsTypeII`,
  `Papers.arxiv_2212_00745.IsAbEpsTypeIII`, `Papers.arxiv_2212_00745.IsAbEpsTypeIV`,
  `Papers.arxiv_2212_00745.abEpsBlock_cases`
* `Papers.arxiv_2212_00745.abEpsRanks_eq_zero_of_typeI_II`,
  `Papers.arxiv_2212_00745.abEpsRanks_eq_zero_add_of_typeIII_IV`,
  `Papers.arxiv_2212_00745.abEpsTypeII_cross_sum`
* `Papers.arxiv_2212_00745.abEpsRanks_eq_form`, `Papers.arxiv_2212_00745.abRanks_eq_form`,
  `Papers.arxiv_2212_00745.abRanks_pairSum_mem`,
  `Papers.arxiv_2212_00745.abEpsRanks_pairSum_mem_zero`,
  `Papers.arxiv_2212_00745.abEpsRanks_pairSum_mem`

## Source correspondence

* `main.tex` (`arXiv:2212.00745`):
  - `(A, B)`-assignment and `(A, B, ε)`-assignment definitions, Types I–IV (L973–1014) —
    `Papers.arxiv_2212_00745.abSize`, `Papers.arxiv_2212_00745.abEpsSize`,
    `Papers.arxiv_2212_00745.abRanks`, `Papers.arxiv_2212_00745.abEpsRanks`,
    `Papers.arxiv_2212_00745.IsAbEpsTypeI`–`Papers.arxiv_2212_00745.IsAbEpsTypeIV`.
  - Case 3.2 cross-sum parity and Tables 1–2 (L1142–1233) —
    `Papers.arxiv_2212_00745.abEpsTypeII_cross_sum`.
  - Vertex-rank forms in `(A, B)` and `(A, B, ε)` assignments (L1052–1059, L1538, L1582, L1658) —
    `Papers.arxiv_2212_00745.abEpsRanks_eq_form`, `Papers.arxiv_2212_00745.abRanks_eq_form`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_00745

open SimpleGraph

section ABAssignments

/-- Canonical block count `2 * M + 2 * M.choose 3` of the `(A, B)`-assignment on `K_4` / `E_4`. -/
def abSize (M : ℕ) : ℕ := 2 * M + 2 * M.choose 3

theorem abSize_def (M : ℕ) : abSize M = 2 * M + 2 * M.choose 3 := by rfl

/-- Canonical block count `2 * M + 1 + M.choose 3 + (M + 1).choose 3` of the
`(A, B, ε)`-assignment on `K_4` / `E_4`. -/
def abEpsSize (M : ℕ) : ℕ := 2 * M + 1 + M.choose 3 + (M + 1).choose 3

theorem abEpsSize_def (M : ℕ) :
    abEpsSize M = 2 * M + 1 + M.choose 3 + (M + 1).choose 3 := by rfl

/-- Expanded form of `abEpsSize` showing the Type I, III, II, and IV block counts. -/
theorem abEpsSize_eq_sum (M : ℕ) :
    abEpsSize M = 2 * M + 1 + 2 * M.choose 3 + M.choose 2 := by
  have hch : (M + 1).choose 3 = M.choose 2 + M.choose 3 := Nat.choose_succ_succ M 2
  rw [abEpsSize_def, hch]
  omega

/-- Canonical indexing piece type for the `(A, B)`-assignment: two copies of `Fin M` (Type I) and
two copies of 3-element subsets of `Fin M` (Type II). -/
abbrev abPiece (M : ℕ) : Type :=
  (Fin M ⊕ Fin M) ⊕
    ((Finset.univ : Finset (Fin M)).powersetCard 3 ⊕
      (Finset.univ : Finset (Fin M)).powersetCard 3)

/-- Canonical indexing piece type for the `(A, B, ε)`-assignment: `abPiece M` (Types I and II)
together with one Type III unit block and 2-element subsets of `Fin M` (Type IV). -/
abbrev abEpsPiece (M : ℕ) : Type :=
  abPiece M ⊕ (Unit ⊕ (Finset.univ : Finset (Fin M)).powersetCard 2)

/-- Cardinality of `abPiece M` equals `abSize M`. -/
theorem card_abPiece (M : ℕ) : Fintype.card (abPiece M) = abSize M := by
  simp only [abPiece, Fintype.card_sum, Fintype.card_fin, Fintype.card_coe,
    Finset.card_powersetCard, Finset.card_univ, abSize_def]
  omega

/-- Cardinality of `abEpsPiece M` equals `abEpsSize M`. -/
theorem card_abEpsPiece (M : ℕ) : Fintype.card (abEpsPiece M) = abEpsSize M := by
  simp only [abEpsPiece, abPiece, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit,
    Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ]
  rw [abEpsSize_eq_sum]
  omega

/-- Canonical bijection between `abPiece M` and `Fin (abSize M)`. -/
noncomputable def abEquiv (M : ℕ) : abPiece M ≃ Fin (abSize M) :=
  Fintype.equivFinOfCardEq (card_abPiece M)

/-- Canonical bijection between `abEpsPiece M` and `Fin (abEpsSize M)`. -/
noncomputable def abEpsEquiv (M : ℕ) : abEpsPiece M ≃ Fin (abEpsSize M) :=
  Fintype.equivFinOfCardEq (card_abEpsPiece M)

/-- Canonical embedding of `(A, B)`-blocks into `(A, B, ε)`-blocks. -/
noncomputable def abToAbEpsEmbed (M : ℕ) : Fin (abSize M) ↪ Fin (abEpsSize M) :=
  ((abEquiv M).symm.toEmbedding.trans Function.Embedding.inl).trans (abEpsEquiv M).toEmbedding

/-- `abToAbEpsEmbed` is injective. -/
theorem abToAbEpsEmbed_injective (M : ℕ) : Function.Injective (abToAbEpsEmbed M) :=
  (abToAbEpsEmbed M).injective

@[simp]
theorem abEpsEquiv_symm_abToAbEpsEmbed (M : ℕ) (p : Fin (abSize M)) :
    (abEpsEquiv M).symm (abToAbEpsEmbed M p) = Sum.inl ((abEquiv M).symm p) := by
  simp [abToAbEpsEmbed]

/-- Piece-level `(A, B, ε)` rank assignment on `abEpsPiece M → Fin 4 → ℝ`. -/
noncomputable def abEpsPieceRanks {M : ℕ} (N : ℝ) (a b : Fin M → ℝ) (ε : ℝ) :
    abEpsPiece M → Fin 4 → ℝ
  | Sum.inl (Sum.inl (Sum.inl i)) =>
      k4RanksOfMatchings (a i) (a i) (a i) (a i) (a i) (a i)
  | Sum.inl (Sum.inl (Sum.inr i)) =>
      k4RanksOfMatchings (b i) (b i) (b i) (b i) (b i) (b i)
  | Sum.inl (Sum.inr (Sum.inl S)) =>
      let f := S.1.orderEmbOfFin (Finset.mem_powersetCard.mp S.2).2
      k4RanksOfMatchings (a (f 0)) (b (f 0)) (a (f 1)) (b (f 1)) (a (f 2)) (b (f 2))
  | Sum.inl (Sum.inr (Sum.inr S)) =>
      let f := S.1.orderEmbOfFin (Finset.mem_powersetCard.mp S.2).2
      k4RanksOfMatchings (a (f 0)) (b (f 0)) (a (f 1)) (b (f 1)) (b (f 2)) (a (f 2))
  | Sum.inr (Sum.inl ()) =>
      k4RanksOfMatchings
        (N / 2 + ε) (N / 2 + ε) (N / 2 + ε) (N / 2 + ε) (N / 2 + ε) (N / 2 + ε)
  | Sum.inr (Sum.inr S) =>
      let f := S.1.orderEmbOfFin (Finset.mem_powersetCard.mp S.2).2
      k4RanksOfMatchings
        (a (f 0) + ε) (b (f 0) + ε) (a (f 1) + ε) (b (f 1) + ε) (N / 2 + ε) (N / 2 + ε)

@[simp]
theorem abEpsPieceRanks_typeIa {M : ℕ} (N : ℝ) (a b : Fin M → ℝ) (ε : ℝ) (i : Fin M) :
    abEpsPieceRanks N a b ε (Sum.inl (Sum.inl (Sum.inl i))) =
      k4RanksOfMatchings (a i) (a i) (a i) (a i) (a i) (a i) := by rfl

@[simp]
theorem abEpsPieceRanks_typeIb {M : ℕ} (N : ℝ) (a b : Fin M → ℝ) (ε : ℝ) (i : Fin M) :
    abEpsPieceRanks N a b ε (Sum.inl (Sum.inl (Sum.inr i))) =
      k4RanksOfMatchings (b i) (b i) (b i) (b i) (b i) (b i) := by rfl

@[simp]
theorem abEpsPieceRanks_typeIIa {M : ℕ} (N : ℝ) (a b : Fin M → ℝ) (ε : ℝ)
    (S : (Finset.univ : Finset (Fin M)).powersetCard 3) :
    abEpsPieceRanks N a b ε (Sum.inl (Sum.inr (Sum.inl S))) =
      let f := S.1.orderEmbOfFin (Finset.mem_powersetCard.mp S.2).2
      k4RanksOfMatchings (a (f 0)) (b (f 0)) (a (f 1)) (b (f 1)) (a (f 2)) (b (f 2)) := by rfl

@[simp]
theorem abEpsPieceRanks_typeIIb {M : ℕ} (N : ℝ) (a b : Fin M → ℝ) (ε : ℝ)
    (S : (Finset.univ : Finset (Fin M)).powersetCard 3) :
    abEpsPieceRanks N a b ε (Sum.inl (Sum.inr (Sum.inr S))) =
      let f := S.1.orderEmbOfFin (Finset.mem_powersetCard.mp S.2).2
      k4RanksOfMatchings (a (f 0)) (b (f 0)) (a (f 1)) (b (f 1)) (b (f 2)) (a (f 2)) := by rfl

@[simp]
theorem abEpsPieceRanks_typeIII {M : ℕ} (N : ℝ) (a b : Fin M → ℝ) (ε : ℝ) :
    abEpsPieceRanks N a b ε (Sum.inr (Sum.inl ())) =
      k4RanksOfMatchings
        (N / 2 + ε) (N / 2 + ε) (N / 2 + ε) (N / 2 + ε) (N / 2 + ε) (N / 2 + ε) := by rfl

@[simp]
theorem abEpsPieceRanks_typeIV {M : ℕ} (N : ℝ) (a b : Fin M → ℝ) (ε : ℝ)
    (S : (Finset.univ : Finset (Fin M)).powersetCard 2) :
    abEpsPieceRanks N a b ε (Sum.inr (Sum.inr S)) =
      let f := S.1.orderEmbOfFin (Finset.mem_powersetCard.mp S.2).2
      k4RanksOfMatchings
        (a (f 0) + ε) (b (f 0) + ε) (a (f 1) + ε) (b (f 1) + ε)
        (N / 2 + ε) (N / 2 + ε) := by rfl

/-- Canonical `(A, B, ε)` rank assignment on `Fin (abEpsSize M) × Fin 4` built directly from
`k4RanksOfMatchings` on Types I–IV. -/
noncomputable def abEpsRanks {M : ℕ} (N : ℝ) (a b : Fin M → ℝ) (ε : ℝ) :
    Fin (abEpsSize M) × Fin 4 → ℝ :=
  fun x ↦ abEpsPieceRanks N a b ε ((abEpsEquiv M).symm x.1) x.2

theorem abEpsRanks_def {M : ℕ} (N : ℝ) (a b : Fin M → ℝ) (ε : ℝ) :
    abEpsRanks N a b ε = fun x ↦ abEpsPieceRanks N a b ε ((abEpsEquiv M).symm x.1) x.2 := by rfl

theorem abEpsRanks_apply {M : ℕ} (N : ℝ) (a b : Fin M → ℝ) (ε : ℝ)
    (p : Fin (abEpsSize M)) (u : Fin 4) :
    abEpsRanks N a b ε (p, u) = abEpsPieceRanks N a b ε ((abEpsEquiv M).symm p) u := by rfl

/-- Canonical `(A, B)` rank assignment on `Fin (abSize M) × Fin 4`, obtained by restricting
`abEpsRanks` at `ε = 0` along `abToAbEpsEmbed`. -/
noncomputable def abRanks {M : ℕ} (N : ℝ) (a b : Fin M → ℝ) :
    Fin (abSize M) × Fin 4 → ℝ :=
  fun x ↦ abEpsRanks N a b 0 (abToAbEpsEmbed M x.1, x.2)

theorem abRanks_def {M : ℕ} (N : ℝ) (a b : Fin M → ℝ) :
    abRanks N a b = fun x ↦ abEpsRanks N a b 0 (abToAbEpsEmbed M x.1, x.2) := by rfl

theorem abRanks_apply {M : ℕ} (N : ℝ) (a b : Fin M → ℝ) (p : Fin (abSize M)) (u : Fin 4) :
    abRanks N a b (p, u) = abEpsRanks N a b 0 (abToAbEpsEmbed M p, u) := by rfl

end ABAssignments

section BlockTypesAndStructure

/-- Block `p` of the `(A, B, ε)`-assignment has Type I (`K_4(aᵢ)` or `K_4(bᵢ)`). -/
def IsAbEpsTypeI {M : ℕ} (p : Fin (abEpsSize M)) : Prop :=
  ∃ x : Fin M ⊕ Fin M, (abEpsEquiv M).symm p = Sum.inl (Sum.inl x)

theorem isAbEpsTypeI_iff {M : ℕ} (p : Fin (abEpsSize M)) :
    IsAbEpsTypeI p ↔ ∃ x : Fin M ⊕ Fin M, (abEpsEquiv M).symm p = Sum.inl (Sum.inl x) := by rfl

/-- Block `p` of the `(A, B, ε)`-assignment has Type II (`K_4(aᵢ, bᵢ, aⱼ, bⱼ, aₖ, bₖ)` or
`K_4(aᵢ, bᵢ, aⱼ, bⱼ, bₖ, aₖ)`). -/
def IsAbEpsTypeII {M : ℕ} (p : Fin (abEpsSize M)) : Prop :=
  ∃ S : (Finset.univ : Finset (Fin M)).powersetCard 3 ⊕
      (Finset.univ : Finset (Fin M)).powersetCard 3,
    (abEpsEquiv M).symm p = Sum.inl (Sum.inr S)

theorem isAbEpsTypeII_iff {M : ℕ} (p : Fin (abEpsSize M)) :
    IsAbEpsTypeII p ↔
      ∃ S : (Finset.univ : Finset (Fin M)).powersetCard 3 ⊕
          (Finset.univ : Finset (Fin M)).powersetCard 3,
        (abEpsEquiv M).symm p = Sum.inl (Sum.inr S) := by rfl

/-- Block `p` of the `(A, B, ε)`-assignment has Type III (`K_4(N / 2 + ε)`). -/
def IsAbEpsTypeIII {M : ℕ} (p : Fin (abEpsSize M)) : Prop :=
  (abEpsEquiv M).symm p = Sum.inr (Sum.inl ())

theorem isAbEpsTypeIII_iff {M : ℕ} (p : Fin (abEpsSize M)) :
    IsAbEpsTypeIII p ↔ (abEpsEquiv M).symm p = Sum.inr (Sum.inl ()) := by rfl

/-- Block `p` of the `(A, B, ε)`-assignment has Type IV
(`K_4(aᵢ + ε, bᵢ + ε, aⱼ + ε, bⱼ + ε, N / 2 + ε, N / 2 + ε)`). -/
def IsAbEpsTypeIV {M : ℕ} (p : Fin (abEpsSize M)) : Prop :=
  ∃ S : (Finset.univ : Finset (Fin M)).powersetCard 2,
    (abEpsEquiv M).symm p = Sum.inr (Sum.inr S)

theorem isAbEpsTypeIV_iff {M : ℕ} (p : Fin (abEpsSize M)) :
    IsAbEpsTypeIV p ↔
      ∃ S : (Finset.univ : Finset (Fin M)).powersetCard 2,
        (abEpsEquiv M).symm p = Sum.inr (Sum.inr S) := by rfl

/-- Exhaustive partition of `Fin (abEpsSize M)` into Types I–IV. -/
theorem abEpsBlock_cases {M : ℕ} (p : Fin (abEpsSize M)) :
    IsAbEpsTypeI p ∨ IsAbEpsTypeII p ∨ IsAbEpsTypeIII p ∨ IsAbEpsTypeIV p := by
  rcases h : (abEpsEquiv M).symm p with (x | S) | (u | S)
  · exact Or.inl ⟨x, h⟩
  · exact Or.inr (Or.inl ⟨S, h⟩)
  · cases u; exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr ⟨S, h⟩))

theorem IsAbEpsTypeI.not_typeII {M : ℕ} {p : Fin (abEpsSize M)}
    (h1 : IsAbEpsTypeI p) (h2 : IsAbEpsTypeII p) : False := by
  rcases h1 with ⟨_, h1⟩; rcases h2 with ⟨_, h2⟩; simp_all

theorem IsAbEpsTypeI.not_typeIII {M : ℕ} {p : Fin (abEpsSize M)}
    (h1 : IsAbEpsTypeI p) (h3 : IsAbEpsTypeIII p) : False := by
  rcases h1 with ⟨_, h1⟩; change (abEpsEquiv M).symm p = _ at h3; rw [h1] at h3; cases h3

theorem IsAbEpsTypeI.not_typeIV {M : ℕ} {p : Fin (abEpsSize M)}
    (h1 : IsAbEpsTypeI p) (h4 : IsAbEpsTypeIV p) : False := by
  rcases h1 with ⟨_, h1⟩; rcases h4 with ⟨_, h4⟩; simp_all

theorem IsAbEpsTypeII.not_typeIII {M : ℕ} {p : Fin (abEpsSize M)}
    (h2 : IsAbEpsTypeII p) (h3 : IsAbEpsTypeIII p) : False := by
  rcases h2 with ⟨_, h2⟩; change (abEpsEquiv M).symm p = _ at h3; rw [h2] at h3; cases h3

theorem IsAbEpsTypeII.not_typeIV {M : ℕ} {p : Fin (abEpsSize M)}
    (h2 : IsAbEpsTypeII p) (h4 : IsAbEpsTypeIV p) : False := by
  rcases h2 with ⟨_, h2⟩; rcases h4 with ⟨_, h4⟩; simp_all

theorem IsAbEpsTypeIII.not_typeIV {M : ℕ} {p : Fin (abEpsSize M)}
    (h3 : IsAbEpsTypeIII p) (h4 : IsAbEpsTypeIV p) : False := by
  rcases h4 with ⟨_, h4⟩; change (abEpsEquiv M).symm p = _ at h3; rw [h3] at h4; cases h4

/-- The underlying 3-element subset of `Fin M` for a Type II block (and `∅` otherwise). -/
noncomputable def abEpsTypeIISet {M : ℕ} (p : Fin (abEpsSize M)) : Finset (Fin M) :=
  match (abEpsEquiv M).symm p with
  | Sum.inl (Sum.inr (Sum.inl S)) => S.1
  | Sum.inl (Sum.inr (Sum.inr S)) => S.1
  | _ => ∅

/-- Flip orientation of a Type II block (`false` for `(aᵢ, bᵢ, aⱼ, bⱼ, aₖ, bₖ)`, `true` for
`(aᵢ, bᵢ, aⱼ, bⱼ, bₖ, aₖ)`). -/
noncomputable def abEpsTypeIIFlip {M : ℕ} (p : Fin (abEpsSize M)) : Bool :=
  match (abEpsEquiv M).symm p with
  | Sum.inl (Sum.inr (Sum.inl _)) => false
  | Sum.inl (Sum.inr (Sum.inr _)) => true
  | _ => false

/-- The underlying 2-element subset of `Fin M` for a Type IV block (and `∅` otherwise). -/
noncomputable def abEpsTypeIVSet {M : ℕ} (p : Fin (abEpsSize M)) : Finset (Fin M) :=
  match (abEpsEquiv M).symm p with | Sum.inr (Sum.inr S) => S.1 | _ => ∅

/-- Type I and Type II ranks in `abEpsRanks` are independent of `ε`. -/
theorem abEpsRanks_eq_zero_of_typeI_II {M : ℕ} (N : ℝ) (a b : Fin M → ℝ) (ε : ℝ)
    {p : Fin (abEpsSize M)} (hp : IsAbEpsTypeI p ∨ IsAbEpsTypeII p) (u : Fin 4) :
    abEpsRanks N a b ε (p, u) = abEpsRanks N a b 0 (p, u) := by
  simp only [abEpsRanks_apply]
  rcases hp with ⟨x | x, h⟩ | ⟨S | S, h⟩ <;> simp [h]

/-- Type III and Type IV ranks in `abEpsRanks` shift from `ε = 0` by `+ ε / 2`. -/
theorem abEpsRanks_eq_zero_add_of_typeIII_IV {M : ℕ} (N : ℝ) (a b : Fin M → ℝ) (ε : ℝ)
    {p : Fin (abEpsSize M)} (hp : IsAbEpsTypeIII p ∨ IsAbEpsTypeIV p) (u : Fin 4) :
    abEpsRanks N a b ε (p, u) = abEpsRanks N a b 0 (p, u) + ε / 2 := by
  simp only [abEpsRanks_apply]
  rcases hp with h3 | ⟨S, hS⟩
  · change (abEpsEquiv M).symm p = Sum.inr (Sum.inl ()) at h3
    simp only [h3, abEpsPieceRanks_typeIII]
    fin_cases u <;> simp <;> ring
  · simp only [hS, abEpsPieceRanks_typeIV]
    fin_cases u <;> simp <;> ring

/-- Exact vertex rank formula on any Type I block. -/
theorem abEpsRanks_of_typeI {M : ℕ} {p : Fin (abEpsSize M)} (hp : IsAbEpsTypeI p)
    (N : ℝ) (a b : Fin M → ℝ) (ε : ℝ) :
    ∃ (i : Fin M) (side : Bool), ∀ u : Fin 4,
      abEpsRanks N a b ε (p, u) = (if side then a i else b i) / 2 := by
  rcases hp with ⟨i | i, hi⟩
  · refine ⟨i, true, fun u ↦ ?_⟩
    simp only [abEpsRanks_apply, hi, abEpsPieceRanks_typeIa]
    fin_cases u <;> simp
  · refine ⟨i, false, fun u ↦ ?_⟩
    simp only [abEpsRanks_apply, hi, abEpsPieceRanks_typeIb]
    fin_cases u <;> simp

/-- Distinct Type I blocks sharing the same index `i : Fin M` have opposite sides `a i` vs `b i`. -/
theorem abEpsTypeI_ne_block_imp {M : ℕ} {p q : Fin (abEpsSize M)}
    (hp : IsAbEpsTypeI p) (hq : IsAbEpsTypeI q) (hpq : p ≠ q)
    (N : ℝ) (a b : Fin M → ℝ) (ε : ℝ) :
    ∃ (i j : Fin M) (sp sq : Bool),
      (i = j → sp ≠ sq) ∧
      (∀ u : Fin 4, abEpsRanks N a b ε (p, u) = (if sp then a i else b i) / 2) ∧
      (∀ v : Fin 4, abEpsRanks N a b ε (q, v) = (if sq then a j else b j) / 2) := by
  rcases hp with ⟨x, hx⟩; rcases hq with ⟨y, hy⟩
  have hxy : x ≠ y := fun heq ↦ hpq ((abEpsEquiv M).symm.injective (by rw [hx, hy, heq]))
  have eval_side : ∀ {r : Fin (abEpsSize M)} {z : Fin M ⊕ Fin M},
      (abEpsEquiv M).symm r = Sum.inl (Sum.inl z) →
      ∀ u : Fin 4, abEpsRanks N a b ε (r, u) =
        (if z.isLeft then a (Sum.elim id id z) else b (Sum.elim id id z)) / 2 := by
    intro r z hz u
    simp only [abEpsRanks_apply, hz]
    cases z <;> fin_cases u <;> simp
  refine ⟨Sum.elim id id x, Sum.elim id id y, x.isLeft, y.isLeft, ?_, eval_side hx, eval_side hy⟩
  intro hij hsp; apply hxy; cases x <;> cases y <;> simp_all

/-- Cardinality of `abEpsTypeIISet p` on a Type II block is `3`. -/
theorem card_abEpsTypeIISet {M : ℕ} {p : Fin (abEpsSize M)} (hp : IsAbEpsTypeII p) :
    (abEpsTypeIISet p).card = 3 := by
  rcases hp with ⟨S | S, hS⟩ <;> simp [abEpsTypeIISet, hS, (Finset.mem_powersetCard.mp S.2).2]

/-- Distinct Type II blocks either have distinct 3-element subsets or the same 3-element subset
with opposite flip orientations. -/
theorem abEpsTypeII_ne_imp {M : ℕ} {p q : Fin (abEpsSize M)}
    (hp : IsAbEpsTypeII p) (hq : IsAbEpsTypeII q) (hpq : p ≠ q) :
    abEpsTypeIISet p ≠ abEpsTypeIISet q ∨
      (abEpsTypeIISet p = abEpsTypeIISet q ∧ abEpsTypeIIFlip p ≠ abEpsTypeIIFlip q) := by
  by_cases hset : abEpsTypeIISet p = abEpsTypeIISet q
  · refine Or.inr ⟨hset, fun hflip ↦ hpq ((abEpsEquiv M).symm.injective ?_)⟩
    rcases hp with ⟨S | S, hS⟩ <;> rcases hq with ⟨T | T, hT⟩
    · simp only [abEpsTypeIISet, hS, hT] at hset
      rw [hS, hT, Subtype.ext hset]
    · simp only [abEpsTypeIIFlip, hS, hT] at hflip
      cases hflip
    · simp only [abEpsTypeIIFlip, hS, hT] at hflip
      cases hflip
    · simp only [abEpsTypeIISet, hS, hT] at hset
      rw [hS, hT, Subtype.ext hset]
  · exact Or.inl hset

private lemma mem_orderEmbOfFin_iff {M k : ℕ} (S : Finset (Fin M)) (hS : S.card = k) (x : Fin M) :
    x ∈ S ↔ ∃ t : Fin k, S.orderEmbOfFin hS t = x := by
  rw [← Finset.mem_coe, ← Finset.range_orderEmbOfFin S (h := hS)]
  exact Set.mem_range.symm

private lemma range_orderEmbOfFin_three {M : ℕ} (S : Finset (Fin M)) (hS : S.card = 3) :
    let f := S.orderEmbOfFin hS
    f 0 ≠ f 1 ∧ f 0 ≠ f 2 ∧ f 1 ≠ f 2 ∧ S = {f 0, f 1, f 2} := by
  intro f
  refine ⟨f.injective.ne (by decide), f.injective.ne (by decide),
    f.injective.ne (by decide), Finset.ext fun x ↦ ?_⟩
  rw [mem_orderEmbOfFin_iff S hS]
  exact ⟨fun ⟨t, ht⟩ ↦ by fin_cases t <;> simp [f, ← ht], fun hx ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> exact ⟨_, rfl⟩⟩

private lemma k4RanksOfMatchings_typeII_form {M : ℕ} {N : ℝ} {a b : Fin M → ℝ}
    (hb : ∀ t, b t = N - a t) {i j k : Fin M} {x y : ℝ}
    (hx : x ∈ ({a k, b k} : Set ℝ)) (hy : y ∈ ({a k, b k} : Set ℝ)) (hxy : x + y = N)
    (u : Fin 4) :
    ∃ cᵢ ∈ ({a i, b i} : Set ℝ), ∃ cⱼ ∈ ({a j, b j} : Set ℝ), ∃ cₖ ∈ ({a k, b k} : Set ℝ),
      k4RanksOfMatchings (a i) (b i) (a j) (b j) x y u = (cᵢ + cⱼ - cₖ) / 2 := by
  have hi := hb i; have hj := hb j
  fin_cases u
  · exact ⟨a i, Or.inl rfl, a j, Or.inl rfl, y, hy, by simp⟩
  · exact ⟨a i, Or.inl rfl, b j, Or.inr rfl, x, hx, by simp; linarith⟩
  · exact ⟨b i, Or.inr rfl, a j, Or.inl rfl, x, hx, by simp; linarith⟩
  · exact ⟨b i, Or.inr rfl, b j, Or.inr rfl, y, hy, by simp⟩

/-- Exact vertex rank formula on any Type II block. -/
theorem abEpsRanks_of_typeII {M : ℕ} {p : Fin (abEpsSize M)} (hp : IsAbEpsTypeII p)
    {N : ℝ} {a b : Fin M → ℝ} (hb : ∀ t, b t = N - a t) (ε : ℝ) :
    ∃ i j k : Fin M, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ abEpsTypeIISet p = {i, j, k} ∧
      ∀ u : Fin 4, ∃ cᵢ ∈ ({a i, b i} : Set ℝ), ∃ cⱼ ∈ ({a j, b j} : Set ℝ),
        ∃ cₖ ∈ ({a k, b k} : Set ℝ), abEpsRanks N a b ε (p, u) = (cᵢ + cⱼ - cₖ) / 2 := by
  rcases hp with ⟨S | S, hS⟩ <;>
  · have hcard : S.1.card = 3 := (Finset.mem_powersetCard.mp S.2).2
    let f := S.1.orderEmbOfFin hcard
    obtain ⟨h01, h02, h12, hset⟩ := range_orderEmbOfFin_three S.1 hcard
    refine ⟨f 0, f 1, f 2, h01, h02, h12, by simpa [abEpsTypeIISet, hS] using hset, fun u ↦ ?_⟩
    simp only [abEpsRanks_apply, hS, abEpsPieceRanks_typeIIa, abEpsPieceRanks_typeIIb]
    first
    | exact k4RanksOfMatchings_typeII_form hb (Or.inl rfl) (Or.inr rfl) (by rw [hb (f 2)]; ring) u
    | exact k4RanksOfMatchings_typeII_form hb (Or.inr rfl) (Or.inl rfl) (by rw [hb (f 2)]; ring) u

private lemma typeII_cross_sum_core {M : ℕ} {N : ℝ} {a b : Fin M → ℝ}
    (hb : ∀ t, b t = N - a t) {i j k : Fin M} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (u v : Fin 4) :
    2 * (k4RanksOfMatchings (a i) (b i) (a j) (b j) (a k) (b k) u +
      k4RanksOfMatchings (a i) (b i) (a j) (b j) (b k) (a k) v) = N ∨
      ∃ (i₁ i₂ : Fin M) (s₁ s₂ m : ℤ),
        i₁ ≠ i₂ ∧ i₁ ∈ ({i, j, k} : Finset (Fin M)) ∧ i₂ ∈ ({i, j, k} : Finset (Fin M)) ∧
        (s₁ = 2 ∨ s₁ = -2) ∧ (s₂ = 2 ∨ s₂ = -2) ∧
        2 * (k4RanksOfMatchings (a i) (b i) (a j) (b j) (a k) (b k) u +
          k4RanksOfMatchings (a i) (b i) (a j) (b j) (b k) (a k) v) =
          (s₁ : ℝ) * a i₁ + (s₂ : ℝ) * a i₂ + (m : ℝ) * N := by
  fin_cases u <;> fin_cases v
  · exact Or.inr ⟨i, j, 2, 2, -1, hij, by simp, by simp, Or.inl rfl, Or.inl rfl, by simp [hb]; ring⟩
  · exact Or.inr ⟨i, k, 2, 2, -1, hik, by simp, by simp, Or.inl rfl, Or.inl rfl, by simp [hb]; ring⟩
  · exact Or.inr ⟨j, k, 2, 2, -1, hjk, by simp, by simp, Or.inl rfl, Or.inl rfl, by simp [hb]; ring⟩
  · exact Or.inl (by simp [hb]; ring)
  · exact Or.inr ⟨i, k, 2, -2, 1, hik, by simp, by simp, Or.inl rfl, Or.inr rfl, by simp [hb]; ring⟩
  · exact Or.inr ⟨i, j, 2, -2, 1, hij, by simp, by simp, Or.inl rfl, Or.inr rfl, by simp [hb]; ring⟩
  · exact Or.inl (by simp [hb]; ring)
  · exact Or.inr ⟨j, k, -2, -2, 3, hjk, by simp, by simp, Or.inr rfl, Or.inr rfl,
      by simp [hb]; ring⟩
  · exact Or.inr ⟨j, k, 2, -2, 1, hjk, by simp, by simp, Or.inl rfl, Or.inr rfl, by simp [hb]; ring⟩
  · exact Or.inl (by simp [hb]; ring)
  · exact Or.inr ⟨i, j, -2, 2, 1, hij, by simp, by simp, Or.inr rfl, Or.inl rfl, by simp [hb]; ring⟩
  · exact Or.inr ⟨i, k, -2, -2, 3, hik, by simp, by simp, Or.inr rfl, Or.inr rfl,
      by simp [hb]; ring⟩
  · exact Or.inl (by simp [hb]; ring)
  · exact Or.inr ⟨j, k, -2, 2, 1, hjk, by simp, by simp, Or.inr rfl, Or.inl rfl, by simp [hb]; ring⟩
  · exact Or.inr ⟨i, k, -2, 2, 1, hik, by simp, by simp, Or.inr rfl, Or.inl rfl, by simp [hb]; ring⟩
  · exact Or.inr ⟨i, j, -2, -2, 3, hij, by simp, by simp, Or.inr rfl, Or.inr rfl,
      by simp [hb]; ring⟩

/-- Cross-sum parity on Type II blocks sharing the same 3-element subset: for distinct Type II
blocks `p ≠ q` with `abEpsTypeIISet p = abEpsTypeIISet q`, twice any cross-block rank sum equals
either `N` or `(s₁ : ℝ) * a i₁ + (s₂ : ℝ) * a i₂ + (k : ℝ) * N` for distinct
`i₁, i₂ ∈ abEpsTypeIISet p` and `s₁, s₂ ∈ {2, -2}`. -/
theorem abEpsTypeII_cross_sum {M : ℕ} {p q : Fin (abEpsSize M)}
    (hp : IsAbEpsTypeII p) (hq : IsAbEpsTypeII q) (hpq : p ≠ q)
    (hS : abEpsTypeIISet p = abEpsTypeIISet q)
    {N : ℝ} {a b : Fin M → ℝ} (hb : ∀ i, b i = N - a i) (u v : Fin 4) :
    2 * (abEpsRanks N a b 0 (p, u) + abEpsRanks N a b 0 (q, v)) = N ∨
      ∃ (i₁ i₂ : Fin M) (s₁ s₂ k : ℤ),
        i₁ ≠ i₂ ∧ i₁ ∈ abEpsTypeIISet p ∧ i₂ ∈ abEpsTypeIISet p ∧
        (s₁ = 2 ∨ s₁ = -2) ∧ (s₂ = 2 ∨ s₂ = -2) ∧
        2 * (abEpsRanks N a b 0 (p, u) + abEpsRanks N a b 0 (q, v)) =
          (s₁ : ℝ) * a i₁ + (s₂ : ℝ) * a i₂ + (k : ℝ) * N := by
  rcases hp with ⟨S | S, hpS⟩ <;> rcases hq with ⟨T | T, hqT⟩
  · exfalso; apply hpq ((abEpsEquiv M).symm.injective _)
    simp only [abEpsTypeIISet, hpS, hqT] at hS; rw [hpS, hqT, Subtype.ext hS]
  · have hST : S = T := Subtype.ext (by simpa [abEpsTypeIISet, hpS, hqT] using hS)
    subst hST
    have hcard : S.1.card = 3 := (Finset.mem_powersetCard.mp S.2).2
    let f := S.1.orderEmbOfFin hcard
    obtain ⟨h01, h02, h12, hset⟩ := range_orderEmbOfFin_three S.1 hcard
    rw [show abEpsTypeIISet p = {f 0, f 1, f 2} by simpa [abEpsTypeIISet, hpS] using hset]
    simp only [abEpsRanks_apply, hpS, hqT, abEpsPieceRanks_typeIIa, abEpsPieceRanks_typeIIb]
    exact typeII_cross_sum_core hb h01 h02 h12 u v
  · have hST : T = S := Subtype.ext (by simpa [abEpsTypeIISet, hpS, hqT] using hS.symm)
    subst hST
    have hcard : T.1.card = 3 := (Finset.mem_powersetCard.mp T.2).2
    let f := T.1.orderEmbOfFin hcard
    obtain ⟨h01, h02, h12, hset⟩ := range_orderEmbOfFin_three T.1 hcard
    rw [show abEpsTypeIISet p = {f 0, f 1, f 2} by simpa [abEpsTypeIISet, hpS] using hset,
      add_comm (abEpsRanks N a b 0 (p, u))]
    simp only [abEpsRanks_apply, hpS, hqT, abEpsPieceRanks_typeIIa, abEpsPieceRanks_typeIIb]
    exact typeII_cross_sum_core hb h01 h02 h12 v u
  · exfalso; apply hpq ((abEpsEquiv M).symm.injective _)
    simp only [abEpsTypeIISet, hpS, hqT] at hS; rw [hpS, hqT, Subtype.ext hS]

/-- There is at most one Type III block in `Fin (abEpsSize M)`. -/
theorem abEpsTypeIII_unique {M : ℕ} {p q : Fin (abEpsSize M)}
    (hp : IsAbEpsTypeIII p) (hq : IsAbEpsTypeIII q) : p = q :=
  (abEpsEquiv M).symm.injective (hp.trans hq.symm)

/-- There exists a Type III block in `Fin (abEpsSize M)` for every `M : ℕ`. -/
theorem exists_isAbEpsTypeIII (M : ℕ) : ∃ p : Fin (abEpsSize M), IsAbEpsTypeIII p :=
  ⟨abEpsEquiv M (Sum.inr (Sum.inl ())), by simp [IsAbEpsTypeIII]⟩

/-- Exact vertex rank formula on the Type III block. -/
theorem abEpsRanks_of_typeIII {M : ℕ} {p : Fin (abEpsSize M)} (hp : IsAbEpsTypeIII p)
    (N : ℝ) (a b : Fin M → ℝ) (ε : ℝ) (u : Fin 4) :
    abEpsRanks N a b ε (p, u) = N / 4 + ε / 2 := by
  change (abEpsEquiv M).symm p = Sum.inr (Sum.inl ()) at hp
  simp only [abEpsRanks_apply, hp, abEpsPieceRanks_typeIII]
  fin_cases u <;> simp <;> ring

/-- Cardinality of `abEpsTypeIVSet p` on a Type IV block is `2`. -/
theorem card_abEpsTypeIVSet {M : ℕ} {p : Fin (abEpsSize M)} (hp : IsAbEpsTypeIV p) :
    (abEpsTypeIVSet p).card = 2 := by
  rcases hp with ⟨S, hS⟩; simp [abEpsTypeIVSet, hS, (Finset.mem_powersetCard.mp S.2).2]

/-- Distinct Type IV blocks have distinct 2-element subsets of `Fin M`. -/
theorem abEpsTypeIV_ne_imp {M : ℕ} {p q : Fin (abEpsSize M)}
    (hp : IsAbEpsTypeIV p) (hq : IsAbEpsTypeIV q) (hpq : p ≠ q) :
    abEpsTypeIVSet p ≠ abEpsTypeIVSet q := by
  intro hset; rcases hp with ⟨S, hS⟩; rcases hq with ⟨T, hT⟩
  simp only [abEpsTypeIVSet, hS, hT] at hset
  exact hpq ((abEpsEquiv M).symm.injective (by rw [hS, hT, Subtype.ext hset]))

private lemma range_orderEmbOfFin_two {M : ℕ} (S : Finset (Fin M)) (hS : S.card = 2) :
    let f := S.orderEmbOfFin hS
    f 0 ≠ f 1 ∧ S = {f 0, f 1} := by
  intro f
  refine ⟨f.injective.ne (by decide), Finset.ext fun x ↦ ?_⟩
  rw [mem_orderEmbOfFin_iff S hS]
  exact ⟨fun ⟨t, ht⟩ ↦ by fin_cases t <;> simp [f, ← ht], fun hx ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> exact ⟨_, rfl⟩⟩

/-- Exact vertex rank formula on any Type IV block. -/
theorem abEpsRanks_of_typeIV {M : ℕ} {p : Fin (abEpsSize M)} (hp : IsAbEpsTypeIV p)
    {N : ℝ} {a b : Fin M → ℝ} (hb : ∀ i, b i = N - a i) (ε : ℝ) :
    ∃ i j : Fin M, i ≠ j ∧ abEpsTypeIVSet p = {i, j} ∧
      ∀ u : Fin 4, ∃ cᵢ ∈ ({a i, b i} : Set ℝ), ∃ cⱼ ∈ ({a j, b j} : Set ℝ),
        abEpsRanks N a b ε (p, u) = (cᵢ + cⱼ - N / 2 + ε) / 2 := by
  rcases hp with ⟨S, hS⟩
  have hcard : S.1.card = 2 := (Finset.mem_powersetCard.mp S.2).2
  let f := S.1.orderEmbOfFin hcard
  obtain ⟨h01, hset⟩ := range_orderEmbOfFin_two S.1 hcard
  refine ⟨f 0, f 1, h01, by simpa [abEpsTypeIVSet, hS] using hset, fun u ↦ ?_⟩
  simp only [abEpsRanks_apply, hS, abEpsPieceRanks_typeIV]
  have h0 := hb (f 0); have h1 := hb (f 1)
  fin_cases u
  · exact ⟨a (f 0), Or.inl rfl, a (f 1), Or.inl rfl, by simp; ring⟩
  · exact ⟨a (f 0), Or.inl rfl, b (f 1), Or.inr rfl, by simp; linarith⟩
  · exact ⟨b (f 0), Or.inr rfl, a (f 1), Or.inl rfl, by simp; linarith⟩
  · exact ⟨b (f 0), Or.inr rfl, b (f 1), Or.inr rfl, by simp; ring⟩

private lemma mem_range_union_of_mem_pair {M : ℕ} {a b : Fin M → ℝ} (k : Fin M) {c : ℝ}
    (hc : c ∈ ({a k, b k} : Set ℝ)) : c ∈ Set.range a ∪ Set.range b := by
  rcases hc with rfl | rfl
  · exact Or.inl ⟨k, rfl⟩
  · exact Or.inr ⟨k, rfl⟩

/-- Unified vertex-rank form characterization for `abEpsRanks`. -/
theorem abEpsRanks_eq_form {M : ℕ} {N : ℝ} {a b : Fin M → ℝ} (hb : ∀ i, b i = N - a i)
    (ε : ℝ) (p : Fin (abEpsSize M)) (u : Fin 4) :
    (∃ c ∈ Set.range a ∪ Set.range b, abEpsRanks N a b ε (p, u) = c / 2) ∨
    (∃ c₁ ∈ Set.range a ∪ Set.range b, ∃ c₂ ∈ Set.range a ∪ Set.range b,
      ∃ c₃ ∈ Set.range a ∪ Set.range b,
      abEpsRanks N a b ε (p, u) = (c₁ + c₂ - c₃) / 2) ∨
    (abEpsRanks N a b ε (p, u) = N / 4 + ε / 2) ∨
    (∃ c₁ ∈ Set.range a ∪ Set.range b, ∃ c₂ ∈ Set.range a ∪ Set.range b,
      abEpsRanks N a b ε (p, u) = (c₁ + c₂ - N / 2 + ε) / 2) := by
  rcases abEpsBlock_cases p with hp | hp | hp | hp
  · obtain ⟨i, side, hform⟩ := abEpsRanks_of_typeI hp N a b ε
    refine Or.inl ⟨if side then a i else b i, ?_, hform u⟩
    cases side <;> simp
  · obtain ⟨i, j, k, _, _, _, _, hform⟩ := abEpsRanks_of_typeII hp hb ε
    obtain ⟨cᵢ, hci, cⱼ, hcj, cₖ, hck, hu⟩ := hform u
    exact Or.inr (Or.inl ⟨cᵢ, mem_range_union_of_mem_pair i hci,
      cⱼ, mem_range_union_of_mem_pair j hcj, cₖ, mem_range_union_of_mem_pair k hck, hu⟩)
  · exact Or.inr (Or.inr (Or.inl (abEpsRanks_of_typeIII hp N a b ε u)))
  · obtain ⟨i, j, _, _, hform⟩ := abEpsRanks_of_typeIV hp hb ε
    obtain ⟨cᵢ, hci, cⱼ, hcj, hu⟩ := hform u
    exact Or.inr (Or.inr (Or.inr ⟨cᵢ, mem_range_union_of_mem_pair i hci,
      cⱼ, mem_range_union_of_mem_pair j hcj, hu⟩))

/-- `abToAbEpsEmbed` lands in Type I or Type II blocks. -/
theorem isAbEpsTypeI_or_II_abToAbEpsEmbed {M : ℕ} (p : Fin (abSize M)) :
    IsAbEpsTypeI (abToAbEpsEmbed M p) ∨ IsAbEpsTypeII (abToAbEpsEmbed M p) := by
  rcases h : (abEquiv M).symm p with x | S
  · exact Or.inl ⟨x, by rw [abEpsEquiv_symm_abToAbEpsEmbed, h]⟩
  · exact Or.inr ⟨S, by rw [abEpsEquiv_symm_abToAbEpsEmbed, h]⟩

/-- `abEpsRanks` restricts along `abToAbEpsEmbed` to `abRanks` for every `ε : ℝ`. -/
theorem abEpsRanks_abToAbEpsEmbed {M : ℕ} (N : ℝ) (a b : Fin M → ℝ) (ε : ℝ)
    (p : Fin (abSize M)) (u : Fin 4) :
    abEpsRanks N a b ε (abToAbEpsEmbed M p, u) = abRanks N a b (p, u) := by
  rw [abRanks_apply]
  exact abEpsRanks_eq_zero_of_typeI_II N a b ε (isAbEpsTypeI_or_II_abToAbEpsEmbed p) u

/-- Unified vertex-rank form characterization for `abRanks`. -/
theorem abRanks_eq_form {M : ℕ} {N : ℝ} {a b : Fin M → ℝ} (hb : ∀ i, b i = N - a i)
    (p : Fin (abSize M)) (u : Fin 4) :
    (∃ c ∈ Set.range a ∪ Set.range b, abRanks N a b (p, u) = c / 2) ∨
    (∃ c₁ ∈ Set.range a ∪ Set.range b, ∃ c₂ ∈ Set.range a ∪ Set.range b,
      ∃ c₃ ∈ Set.range a ∪ Set.range b,
      abRanks N a b (p, u) = (c₁ + c₂ - c₃) / 2) := by
  rw [abRanks_apply]
  rcases isAbEpsTypeI_or_II_abToAbEpsEmbed p with h | h
  · obtain ⟨i, side, hform⟩ := abEpsRanks_of_typeI h N a b 0
    refine Or.inl ⟨if side then a i else b i, ?_, hform u⟩
    cases side <;> simp
  · obtain ⟨i, j, k, _, _, _, _, hform⟩ := abEpsRanks_of_typeII h hb 0
    obtain ⟨cᵢ, hci, cⱼ, hcj, cₖ, hck, hu⟩ := hform u
    exact Or.inr ⟨cᵢ, mem_range_union_of_mem_pair i hci, cⱼ, mem_range_union_of_mem_pair j hcj,
      cₖ, mem_range_union_of_mem_pair k hck, hu⟩

private lemma typeII_pairSum_mem {M : ℕ} {N : ℝ} {a b : Fin M → ℝ}
    (hb : ∀ i, b i = N - a i) {i j : Fin M} {x y : ℝ}
    (hx : x ∈ Set.range a ∪ Set.range b) (hy : y ∈ Set.range a ∪ Set.range b) (hxy : x + y = N)
    {u v : Fin 4} (huv : u ≠ v) :
    k4RanksOfMatchings (a i) (b i) (a j) (b j) x y u +
      k4RanksOfMatchings (a i) (b i) (a j) (b j) x y v ∈ Set.range a ∪ Set.range b := by
  have h12 : a i + b i = a j + b j := by rw [hb i, hb j]; ring
  have h23 : a j + b j = x + y := by rw [hb j, hxy]; ring
  rcases k4RanksOfMatchings_pairSum_mem h12 h23 huv with h | h | h | h | h | h <;> rw [h]
  · exact Or.inl ⟨i, rfl⟩
  · exact Or.inr ⟨i, rfl⟩
  · exact Or.inl ⟨j, rfl⟩
  · exact Or.inr ⟨j, rfl⟩
  · exact hx
  · exact hy

/-- Intra-block pair sums on Type I and Type II blocks lie in `Set.range a ∪ Set.range b`. -/
theorem abEpsRanks_pairSum_mem_of_typeI_II {M : ℕ} {N : ℝ} {a b : Fin M → ℝ}
    (hb : ∀ i, b i = N - a i) (ε : ℝ) {p : Fin (abEpsSize M)}
    (hp : IsAbEpsTypeI p ∨ IsAbEpsTypeII p) {u v : Fin 4} (huv : u ≠ v) :
    abEpsRanks N a b ε (p, u) + abEpsRanks N a b ε (p, v) ∈ Set.range a ∪ Set.range b := by
  simp only [abEpsRanks_apply]
  rcases hp with ⟨i | i, hi⟩ | ⟨S | S, hS⟩
  · have hsum : ∀ w : Fin 4,
        k4RanksOfMatchings (a i) (a i) (a i) (a i) (a i) (a i) w = a i / 2 :=
      fun w ↦ by fin_cases w <;> simp
    simp only [hi, abEpsPieceRanks_typeIa, hsum]
    exact Or.inl ⟨i, by ring⟩
  · have hsum : ∀ w : Fin 4,
        k4RanksOfMatchings (b i) (b i) (b i) (b i) (b i) (b i) w = b i / 2 :=
      fun w ↦ by fin_cases w <;> simp
    simp only [hi, abEpsPieceRanks_typeIb, hsum]
    exact Or.inr ⟨i, by ring⟩
  · let f := S.1.orderEmbOfFin (Finset.mem_powersetCard.mp S.2).2
    simp only [hS, abEpsPieceRanks_typeIIa]
    exact typeII_pairSum_mem hb (Or.inl ⟨f 2, rfl⟩) (Or.inr ⟨f 2, rfl⟩)
      (by rw [hb (f 2)]; ring) huv
  · let f := S.1.orderEmbOfFin (Finset.mem_powersetCard.mp S.2).2
    simp only [hS, abEpsPieceRanks_typeIIb]
    exact typeII_pairSum_mem hb (Or.inr ⟨f 2, rfl⟩) (Or.inl ⟨f 2, rfl⟩)
      (by rw [hb (f 2)]; ring) huv

/-- Intra-block pair sums on the Type III block equal `N / 2 + ε`. -/
theorem abEpsRanks_pairSum_eq_of_typeIII {M : ℕ} (N : ℝ) (a b : Fin M → ℝ) (ε : ℝ)
    {p : Fin (abEpsSize M)} (hp : IsAbEpsTypeIII p) (u v : Fin 4) :
    abEpsRanks N a b ε (p, u) + abEpsRanks N a b ε (p, v) = N / 2 + ε := by
  rw [abEpsRanks_of_typeIII hp N a b ε u, abEpsRanks_of_typeIII hp N a b ε v]
  ring

/-- Intra-block pair sums on Type IV blocks lie in
`{x + ε | x ∈ Set.range a ∪ Set.range b ∪ {N / 2}}`. -/
theorem abEpsRanks_pairSum_mem_of_typeIV {M : ℕ} {N : ℝ} {a b : Fin M → ℝ}
    (hb : ∀ i, b i = N - a i) (ε : ℝ) {p : Fin (abEpsSize M)}
    (hp : IsAbEpsTypeIV p) {u v : Fin 4} (huv : u ≠ v) :
    abEpsRanks N a b ε (p, u) + abEpsRanks N a b ε (p, v) ∈
      {x + ε | x ∈ Set.range a ∪ Set.range b ∪ {N / 2}} := by
  rcases hp with ⟨S, hS⟩
  let f := S.1.orderEmbOfFin (Finset.mem_powersetCard.mp S.2).2
  have h12 : (a (f 0) + ε) + (b (f 0) + ε) = (a (f 1) + ε) + (b (f 1) + ε) := by
    rw [hb (f 0), hb (f 1)]; ring
  have h23 : (a (f 1) + ε) + (b (f 1) + ε) = (N / 2 + ε) + (N / 2 + ε) := by
    rw [hb (f 1)]; ring
  simp only [abEpsRanks_apply, hS, abEpsPieceRanks_typeIV]
  rcases k4RanksOfMatchings_pairSum_mem h12 h23 huv with h | h | h | h | h | h
  · exact ⟨a (f 0), Or.inl (Or.inl ⟨f 0, rfl⟩), h.symm⟩
  · exact ⟨b (f 0), Or.inl (Or.inr ⟨f 0, rfl⟩), h.symm⟩
  · exact ⟨a (f 1), Or.inl (Or.inl ⟨f 1, rfl⟩), h.symm⟩
  · exact ⟨b (f 1), Or.inl (Or.inr ⟨f 1, rfl⟩), h.symm⟩
  · exact ⟨N / 2, Or.inr rfl, h.symm⟩
  · exact ⟨N / 2, Or.inr rfl, h.symm⟩

/-- Every intra-block pair sum of `abEpsRanks` at `ε = 0` belongs to
`Set.range a ∪ Set.range b ∪ {N / 2}`. -/
theorem abEpsRanks_pairSum_mem_zero {M : ℕ} {N : ℝ} {a b : Fin M → ℝ}
    (hb : ∀ i, b i = N - a i) (p : Fin (abEpsSize M)) {u v : Fin 4} (huv : u ≠ v) :
    abEpsRanks N a b 0 (p, u) + abEpsRanks N a b 0 (p, v) ∈
      Set.range a ∪ Set.range b ∪ {N / 2} := by
  rcases abEpsBlock_cases p with hp | hp | hp | hp
  · exact Or.inl (abEpsRanks_pairSum_mem_of_typeI_II hb 0 (Or.inl hp) huv)
  · exact Or.inl (abEpsRanks_pairSum_mem_of_typeI_II hb 0 (Or.inr hp) huv)
  · exact Or.inr (by simp [abEpsRanks_pairSum_eq_of_typeIII N a b 0 hp u v])
  · rcases abEpsRanks_pairSum_mem_of_typeIV hb 0 hp huv with ⟨x, hx, hsum⟩
    simpa [← hsum] using hx

/-- Classification of every intra-block pair sum of `abEpsRanks` by block type. -/
theorem abEpsRanks_pairSum_mem {M : ℕ} {N : ℝ} {a b : Fin M → ℝ}
    (hb : ∀ i, b i = N - a i) (ε : ℝ) (p : Fin (abEpsSize M)) {u v : Fin 4} (huv : u ≠ v) :
    ((IsAbEpsTypeI p ∨ IsAbEpsTypeII p) ∧
      abEpsRanks N a b ε (p, u) + abEpsRanks N a b ε (p, v) ∈ Set.range a ∪ Set.range b) ∨
    (IsAbEpsTypeIII p ∧
      abEpsRanks N a b ε (p, u) + abEpsRanks N a b ε (p, v) = N / 2 + ε) ∨
    (IsAbEpsTypeIV p ∧
      abEpsRanks N a b ε (p, u) + abEpsRanks N a b ε (p, v) ∈
        {x + ε | x ∈ Set.range a ∪ Set.range b ∪ {N / 2}}) := by
  rcases abEpsBlock_cases p with hp | hp | hp | hp
  · exact Or.inl ⟨Or.inl hp, abEpsRanks_pairSum_mem_of_typeI_II hb ε (Or.inl hp) huv⟩
  · exact Or.inl ⟨Or.inr hp, abEpsRanks_pairSum_mem_of_typeI_II hb ε (Or.inr hp) huv⟩
  · exact Or.inr (Or.inl ⟨hp, abEpsRanks_pairSum_eq_of_typeIII N a b ε hp u v⟩)
  · exact Or.inr (Or.inr ⟨hp, abEpsRanks_pairSum_mem_of_typeIV hb ε hp huv⟩)

/-- Every intra-block pair sum of `abRanks` belongs to `Set.range a ∪ Set.range b`. -/
theorem abRanks_pairSum_mem {M : ℕ} {N : ℝ} {a b : Fin M → ℝ}
    (hb : ∀ i, b i = N - a i) (p : Fin (abSize M)) {u v : Fin 4} (huv : u ≠ v) :
    abRanks N a b (p, u) + abRanks N a b (p, v) ∈ Set.range a ∪ Set.range b :=
  abEpsRanks_pairSum_mem_of_typeI_II hb 0 (isAbEpsTypeI_or_II_abToAbEpsEmbed p) huv

end BlockTypesAndStructure

end Papers.arxiv_2212_00745
