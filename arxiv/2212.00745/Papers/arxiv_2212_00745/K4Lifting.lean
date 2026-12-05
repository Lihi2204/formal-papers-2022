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

public import Papers.arxiv_2212_00745.K4Assign

import Mathlib.Tactic.FinCases

/-!
# Monotone Block-Lifting Embeddings for `(A, B)` and `(A, B, ε)` Assignments

Block-lifting embeddings `abLift` and `abEpsLift` from `M` to `M + 1` together with the new
extreme Type I blocks `abLastIa`, `abLastIb`, `abEpsLastIa`, and `abEpsLastIb`, used to adjoin
extreme-color blocks `K_4(a_last)` and `E_4(b_last)` in the upper-bound constructions of
Kittipassorn and Sumalroj, *Multithreshold multipartite graphs with small parts*
(`arXiv:2212.00745`, `main.tex`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2212_00745.abLift`, `Papers.arxiv_2212_00745.abLastIa`,
  `Papers.arxiv_2212_00745.abLastIb`
* `Papers.arxiv_2212_00745.abEpsLift`, `Papers.arxiv_2212_00745.abEpsLastIa`,
  `Papers.arxiv_2212_00745.abEpsLastIb`
* `Papers.arxiv_2212_00745.abRanks_abLift`, `Papers.arxiv_2212_00745.abRanks_abLastIa`,
  `Papers.arxiv_2212_00745.abRanks_abLastIb`
* `Papers.arxiv_2212_00745.abEpsRanks_abEpsLift`,
  `Papers.arxiv_2212_00745.abEpsRanks_abEpsLastIa`,
  `Papers.arxiv_2212_00745.abEpsRanks_abEpsLastIb`

## Source correspondence

* `main.tex` (`arXiv:2212.00745`):
  - Adjoining extreme-color blocks `K_4(a_{M+1})`, `E_4(a_{M+1})`, `E_4(b_{M+1})` in the proofs of
    Theorem `\label{Main theorem K4}` `(i)` & `(ii)` (L1515–1591, L1649–1710).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_00745

open SimpleGraph

section LiftingEmbeddings

/-- Canonical embedding lifting `k`-element subsets of `Fin M` to `Fin (M + 1)`. -/
def powersetCardLift {M k : ℕ} (S : (Finset.univ : Finset (Fin M)).powersetCard k) :
    (Finset.univ : Finset (Fin (M + 1))).powersetCard k :=
  ⟨S.1.map Fin.castSuccEmb, Finset.mem_powersetCard.mpr
    ⟨Finset.subset_univ _, by rw [Finset.card_map, (Finset.mem_powersetCard.mp S.2).2]⟩⟩

private lemma powersetCardLift_injective {M k : ℕ} :
    Function.Injective (powersetCardLift (M := M) (k := k)) :=
  fun _ _ h ↦ Subtype.ext (Finset.map_injective Fin.castSuccEmb (congrArg Subtype.val h))

private lemma orderEmbOfFin_powersetCardLift {M k : ℕ}
    (S : (Finset.univ : Finset (Fin M)).powersetCard k) (i : Fin k) :
    (powersetCardLift S).1.orderEmbOfFin
      (Finset.mem_powersetCard.mp (powersetCardLift S).2).2 i =
      (S.1.orderEmbOfFin (Finset.mem_powersetCard.mp S.2).2 i).castSucc := by
  have hcard : (powersetCardLift S).1.card = k :=
    (Finset.mem_powersetCard.mp (powersetCardLift S).2).2
  let g : Fin k → Fin (M + 1) :=
    fun t ↦ (S.1.orderEmbOfFin (Finset.mem_powersetCard.mp S.2).2 t).castSucc
  have hg_mem : ∀ t : Fin k, g t ∈ (powersetCardLift S).1 :=
    fun t ↦ Finset.mem_map_of_mem _ (Finset.orderEmbOfFin_mem S.1 _ t)
  have hg_mono : StrictMono g :=
    Fin.strictMono_castSucc.comp (S.1.orderEmbOfFin _).strictMono
  exact congrFun (Finset.orderEmbOfFin_unique hcard hg_mem hg_mono).symm i

/-- Underlying function lifting `abPiece M` to `abPiece (M + 1)`. -/
def abPieceLiftFun (M : ℕ) : abPiece M → abPiece (M + 1)
  | Sum.inl (Sum.inl i) => Sum.inl (Sum.inl i.castSucc)
  | Sum.inl (Sum.inr i) => Sum.inl (Sum.inr i.castSucc)
  | Sum.inr (Sum.inl S) => Sum.inr (Sum.inl (powersetCardLift S))
  | Sum.inr (Sum.inr S) => Sum.inr (Sum.inr (powersetCardLift S))

/-- Canonical embedding of `abPiece M` into `abPiece (M + 1)`. -/
def abPieceLift (M : ℕ) : abPiece M ↪ abPiece (M + 1) where
  toFun := abPieceLiftFun M
  inj' x y h := by
    rcases x with (i | i) | (S | S) <;> rcases y with (j | j) | (T | T) <;>
      simp only [abPieceLiftFun, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h
    · exact congrArg (Sum.inl ∘ Sum.inl) (Fin.castSucc_injective M h)
    · exact congrArg (Sum.inl ∘ Sum.inr) (Fin.castSucc_injective M h)
    · exact congrArg (Sum.inr ∘ Sum.inl) (powersetCardLift_injective h)
    · exact congrArg (Sum.inr ∘ Sum.inr) (powersetCardLift_injective h)

/-- Underlying function lifting `abEpsPiece M` to `abEpsPiece (M + 1)`. -/
def abEpsPieceLiftFun (M : ℕ) : abEpsPiece M → abEpsPiece (M + 1)
  | Sum.inl x => Sum.inl (abPieceLiftFun M x)
  | Sum.inr (Sum.inl u) => Sum.inr (Sum.inl u)
  | Sum.inr (Sum.inr S) => Sum.inr (Sum.inr (powersetCardLift S))

/-- Canonical embedding of `abEpsPiece M` into `abEpsPiece (M + 1)`. -/
def abEpsPieceLift (M : ℕ) : abEpsPiece M ↪ abEpsPiece (M + 1) where
  toFun := abEpsPieceLiftFun M
  inj' x y h := by
    rcases x with x | (u | S) <;> rcases y with y | (v | T) <;>
      simp only [abEpsPieceLiftFun, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h
    · exact congrArg Sum.inl ((abPieceLift M).injective h)
    · exact congrArg (Sum.inr ∘ Sum.inl) (Subsingleton.elim u v)
    · exact congrArg (Sum.inr ∘ Sum.inr) (powersetCardLift_injective h)

private lemma abPieceLift_apply (M : ℕ) (x : abPiece M) :
    abPieceLift M x = abPieceLiftFun M x := rfl

private lemma abEpsPieceLift_apply (M : ℕ) (x : abEpsPiece M) :
    abEpsPieceLift M x = abEpsPieceLiftFun M x := rfl

/-- Canonical block embedding from `Fin (abSize M)` into `Fin (abSize (M + 1))`. -/
noncomputable def abLift (M : ℕ) : Fin (abSize M) ↪ Fin (abSize (M + 1)) :=
  ((abEquiv M).symm.toEmbedding.trans (abPieceLift M)).trans (abEquiv (M + 1)).toEmbedding

/-- `abLift` is injective. -/
theorem abLift_injective (M : ℕ) : Function.Injective (abLift M) :=
  (abLift M).injective

/-- The Type I block `K_4(a (Fin.last M))` in `Fin (abSize (M + 1))`. -/
noncomputable def abLastIa (M : ℕ) : Fin (abSize (M + 1)) :=
  abEquiv (M + 1) (Sum.inl (Sum.inl (Fin.last M)))

/-- The Type I block `K_4(b (Fin.last M))` in `Fin (abSize (M + 1))`. -/
noncomputable def abLastIb (M : ℕ) : Fin (abSize (M + 1)) :=
  abEquiv (M + 1) (Sum.inl (Sum.inr (Fin.last M)))

/-- Canonical block embedding from `Fin (abEpsSize M)` into `Fin (abEpsSize (M + 1))`. -/
noncomputable def abEpsLift (M : ℕ) : Fin (abEpsSize M) ↪ Fin (abEpsSize (M + 1)) :=
  ((abEpsEquiv M).symm.toEmbedding.trans (abEpsPieceLift M)).trans (abEpsEquiv (M + 1)).toEmbedding

/-- `abEpsLift` is injective. -/
theorem abEpsLift_injective (M : ℕ) : Function.Injective (abEpsLift M) :=
  (abEpsLift M).injective

/-- The Type I block `K_4(a (Fin.last M))` in `Fin (abEpsSize (M + 1))`. -/
noncomputable def abEpsLastIa (M : ℕ) : Fin (abEpsSize (M + 1)) :=
  abEpsEquiv (M + 1) (Sum.inl (Sum.inl (Sum.inl (Fin.last M))))

/-- The Type I block `K_4(b (Fin.last M))` in `Fin (abEpsSize (M + 1))`. -/
noncomputable def abEpsLastIb (M : ℕ) : Fin (abEpsSize (M + 1)) :=
  abEpsEquiv (M + 1) (Sum.inl (Sum.inl (Sum.inr (Fin.last M))))

private lemma abPieceLiftFun_ne_inl_last (M : ℕ) (x : abPiece M) :
    abPieceLiftFun M x ≠ Sum.inl (Sum.inl (Fin.last M)) := by
  rcases x with (i | i) | (S | S) <;> simp only [abPieceLiftFun, ne_eq, Sum.inl.injEq,
    reduceCtorEq, not_false_eq_true]
  exact Fin.castSucc_ne_last i

private lemma abPieceLiftFun_ne_inr_last (M : ℕ) (x : abPiece M) :
    abPieceLiftFun M x ≠ Sum.inl (Sum.inr (Fin.last M)) := by
  rcases x with (i | i) | (S | S) <;> simp only [abPieceLiftFun, ne_eq, Sum.inl.injEq,
    Sum.inr.injEq, reduceCtorEq, not_false_eq_true]
  exact Fin.castSucc_ne_last i

/-- `abLastIa M` lies outside the range of `abLift M`. -/
theorem abLastIa_notMem_range_abLift (M : ℕ) : abLastIa M ∉ Set.range (abLift M) := by
  rintro ⟨p, hp⟩
  exact abPieceLiftFun_ne_inl_last M ((abEquiv M).symm p) ((abEquiv (M + 1)).injective hp)

/-- `abLastIb M` lies outside the range of `abLift M`. -/
theorem abLastIb_notMem_range_abLift (M : ℕ) : abLastIb M ∉ Set.range (abLift M) := by
  rintro ⟨p, hp⟩
  exact abPieceLiftFun_ne_inr_last M ((abEquiv M).symm p) ((abEquiv (M + 1)).injective hp)

/-- `abLastIa M` and `abLastIb M` are distinct blocks. -/
theorem abLastIa_ne_abLastIb (M : ℕ) : abLastIa M ≠ abLastIb M := by
  intro h; have heq := (abEquiv (M + 1)).injective h; simp at heq

/-- `abEpsLastIa M` lies outside the range of `abEpsLift M`. -/
theorem abEpsLastIa_notMem_range_abEpsLift (M : ℕ) :
    abEpsLastIa M ∉ Set.range (abEpsLift M) := by
  rintro ⟨p, hp⟩
  have h := (abEpsEquiv (M + 1)).injective hp
  change abEpsPieceLiftFun M ((abEpsEquiv M).symm p) =
    Sum.inl (Sum.inl (Sum.inl (Fin.last M))) at h
  rcases hq : (abEpsEquiv M).symm p with x | (u | S)
  · rw [hq, abEpsPieceLiftFun, Sum.inl.injEq] at h; exact abPieceLiftFun_ne_inl_last M x h
  · rw [hq, abEpsPieceLiftFun] at h; cases h
  · rw [hq, abEpsPieceLiftFun] at h; cases h

/-- `abEpsLastIb M` lies outside the range of `abEpsLift M`. -/
theorem abEpsLastIb_notMem_range_abEpsLift (M : ℕ) :
    abEpsLastIb M ∉ Set.range (abEpsLift M) := by
  rintro ⟨p, hp⟩
  have h := (abEpsEquiv (M + 1)).injective hp
  change abEpsPieceLiftFun M ((abEpsEquiv M).symm p) =
    Sum.inl (Sum.inl (Sum.inr (Fin.last M))) at h
  rcases hq : (abEpsEquiv M).symm p with x | (u | S)
  · rw [hq, abEpsPieceLiftFun, Sum.inl.injEq] at h; exact abPieceLiftFun_ne_inr_last M x h
  · rw [hq, abEpsPieceLiftFun] at h; cases h
  · rw [hq, abEpsPieceLiftFun] at h; cases h

/-- `abEpsLastIa M` and `abEpsLastIb M` are distinct blocks. -/
theorem abEpsLastIa_ne_abEpsLastIb (M : ℕ) : abEpsLastIa M ≠ abEpsLastIb M := by
  intro h; have heq := (abEpsEquiv (M + 1)).injective h; simp at heq

/-- `abEpsLastIa M` is a Type I block. -/
theorem isAbEpsTypeI_abEpsLastIa (M : ℕ) : IsAbEpsTypeI (abEpsLastIa M) := by
  rw [isAbEpsTypeI_iff]
  exact ⟨Sum.inl (Fin.last M), by simp [abEpsLastIa]⟩

/-- `abEpsLastIb M` is a Type I block. -/
theorem isAbEpsTypeI_abEpsLastIb (M : ℕ) : IsAbEpsTypeI (abEpsLastIb M) := by
  rw [isAbEpsTypeI_iff]
  exact ⟨Sum.inr (Fin.last M), by simp [abEpsLastIb]⟩

/-- Exact rank preservation along `abEpsLift`. -/
theorem abEpsRanks_abEpsLift {M : ℕ} (N : ℝ) (a b : Fin (M + 1) → ℝ) (ε : ℝ)
    (p : Fin (abEpsSize M)) (u : Fin 4) :
    abEpsRanks N a b ε (abEpsLift M p, u) =
      abEpsRanks N (a ∘ Fin.castSucc) (b ∘ Fin.castSucc) ε (p, u) := by
  have hsymm : (abEpsEquiv (M + 1)).symm (abEpsLift M p) =
      abEpsPieceLiftFun M ((abEpsEquiv M).symm p) := by
    simp [abEpsLift, abEpsPieceLift_apply]
  rw [abEpsRanks_apply, abEpsRanks_apply, hsymm]
  rcases (abEpsEquiv M).symm p with ((i | i) | (S | S)) | (w | S)
  · simp [abEpsPieceLiftFun, abPieceLiftFun]
  · simp [abEpsPieceLiftFun, abPieceLiftFun]
  · simp only [abEpsPieceLiftFun, abPieceLiftFun, abEpsPieceRanks_typeIIa]
    rw [orderEmbOfFin_powersetCardLift S 0, orderEmbOfFin_powersetCardLift S 1,
      orderEmbOfFin_powersetCardLift S 2]
    rfl
  · simp only [abEpsPieceLiftFun, abPieceLiftFun, abEpsPieceRanks_typeIIb]
    rw [orderEmbOfFin_powersetCardLift S 0, orderEmbOfFin_powersetCardLift S 1,
      orderEmbOfFin_powersetCardLift S 2]
    rfl
  · cases w; simp [abEpsPieceLiftFun]
  · simp only [abEpsPieceLiftFun, abEpsPieceRanks_typeIV]
    rw [orderEmbOfFin_powersetCardLift S 0, orderEmbOfFin_powersetCardLift S 1]
    rfl

/-- Exact rank evaluation at `abEpsLastIa`. -/
theorem abEpsRanks_abEpsLastIa {M : ℕ} (N : ℝ) (a b : Fin (M + 1) → ℝ) (ε : ℝ) (u : Fin 4) :
    abEpsRanks N a b ε (abEpsLastIa M, u) = a (Fin.last M) / 2 := by
  simp only [abEpsRanks_apply, abEpsLastIa, Equiv.symm_apply_apply, abEpsPieceRanks_typeIa]
  fin_cases u <;> simp

/-- Exact rank evaluation at `abEpsLastIb`. -/
theorem abEpsRanks_abEpsLastIb {M : ℕ} (N : ℝ) (a b : Fin (M + 1) → ℝ) (ε : ℝ) (u : Fin 4) :
    abEpsRanks N a b ε (abEpsLastIb M, u) = b (Fin.last M) / 2 := by
  simp only [abEpsRanks_apply, abEpsLastIb, Equiv.symm_apply_apply, abEpsPieceRanks_typeIb]
  fin_cases u <;> simp

private lemma abToAbEpsEmbed_abLift {M : ℕ} (p : Fin (abSize M)) :
    abToAbEpsEmbed (M + 1) (abLift M p) = abEpsLift M (abToAbEpsEmbed M p) :=
  (abEpsEquiv (M + 1)).symm.injective (by
    simp [abLift, abEpsLift, abPieceLift_apply, abEpsPieceLift_apply, abEpsPieceLiftFun])

private lemma abToAbEpsEmbed_abLastIa (M : ℕ) :
    abToAbEpsEmbed (M + 1) (abLastIa M) = abEpsLastIa M :=
  (abEpsEquiv (M + 1)).symm.injective (by simp [abLastIa, abEpsLastIa])

private lemma abToAbEpsEmbed_abLastIb (M : ℕ) :
    abToAbEpsEmbed (M + 1) (abLastIb M) = abEpsLastIb M :=
  (abEpsEquiv (M + 1)).symm.injective (by simp [abLastIb, abEpsLastIb])

/-- Exact rank preservation along `abLift`. -/
theorem abRanks_abLift {M : ℕ} (N : ℝ) (a b : Fin (M + 1) → ℝ)
    (p : Fin (abSize M)) (u : Fin 4) :
    abRanks N a b (abLift M p, u) =
      abRanks N (a ∘ Fin.castSucc) (b ∘ Fin.castSucc) (p, u) := by
  simp only [abRanks_apply, abToAbEpsEmbed_abLift, abEpsRanks_abEpsLift]

/-- Exact rank evaluation at `abLastIa`. -/
theorem abRanks_abLastIa {M : ℕ} (N : ℝ) (a b : Fin (M + 1) → ℝ) (u : Fin 4) :
    abRanks N a b (abLastIa M, u) = a (Fin.last M) / 2 := by
  simp only [abRanks_apply, abToAbEpsEmbed_abLastIa, abEpsRanks_abEpsLastIa]

/-- Exact rank evaluation at `abLastIb`. -/
theorem abRanks_abLastIb {M : ℕ} (N : ℝ) (a b : Fin (M + 1) → ℝ) (u : Fin 4) :
    abRanks N a b (abLastIb M, u) = b (Fin.last M) / 2 := by
  simp only [abRanks_apply, abToAbEpsEmbed_abLastIb, abEpsRanks_abEpsLastIb]

end LiftingEmbeddings

end Papers.arxiv_2212_00745
