module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Abigail Hickok, "Persistence Diagram Bundles: A
Multidimensional Generalization of Vineyards", arXiv:2210.05124 (v2),
https://arxiv.org/abs/2210.05124. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Papers.arxiv_2210_05124.SimplexPairing

import Mathlib.Topology.Connected.PathConnected

/-!
# Vineyard Adjacent-Transposition Updates, Reduced Chains, and Constant-Order Strata

Formalization of Section 2.4,
Remark `\label{rmk:nonunique}`, and Lemma 4.4 of Hickok
(`arXiv:2210.05124v2`), proved under standard Lean axioms.

## Main declarations
- `Papers.arxiv_2210_05124.swapEntry`,
  `Papers.arxiv_2210_05124.IsAdjacentTransposition`,
  `Papers.arxiv_2210_05124.not_subset_of_isAdjacentTransposition`,
  `Papers.arxiv_2210_05124.indexPairMult_eq_zero_of_isAdjacentTransposition`,
  `Papers.arxiv_2210_05124.birthDeathTemplate_eq_or_map_swapEntry_of_isAdjacentTransposition`,
  `Papers.arxiv_2210_05124.adjacentUpdateEquiv`,
  `Papers.arxiv_2210_05124.adjacentUpdateEquiv_eq_id_or_swapEntry`,
  `Papers.arxiv_2210_05124.adjacentUpdateEquiv_apply_of_disjoint`,
  `Papers.arxiv_2210_05124.evalBirthDeathEntry_adjacentUpdateEquiv_of_eq`,
  `Papers.arxiv_2210_05124.adjacentUpdateEquiv_not_id_of_ne`,
  `Papers.arxiv_2210_05124.adjacentUpdateEquiv_not_swap_of_eq_of_some`.
- `Papers.arxiv_2210_05124.TranspositionChain`,
  `Papers.arxiv_2210_05124.IsReducedTranspositionChain`,
  `Papers.arxiv_2210_05124.chainUpdateEquiv`,
  `Papers.arxiv_2210_05124.evalBirthDeathEntry_chainUpdateEquiv_of_eq`,
  `Papers.arxiv_2210_05124.evalBirthDeathEntry_chainUpdateEquiv_of_reduced`,
  `Papers.arxiv_2210_05124.exists_reducedTranspositionChain`.
- `Papers.arxiv_2210_05124.coincidenceLocus`,
  `Papers.arxiv_2210_05124.simplexOrder_eq_on_of_isPreconnected`,
  `Papers.arxiv_2210_05124.simplexOrder_eq_on_of_isPathConnected`.

## Source correspondence
- Source file: `theory.tex` (`arXiv:2210.05124v2`)
- `\label{sec:updates}`, `\label{eq:bijection_def}`: `swapEntry`, `IsAdjacentTransposition`,
  `indexPairMult_eq_zero_of_isAdjacentTransposition`,
  `birthDeathTemplate_eq_or_map_swapEntry_of_isAdjacentTransposition`, `adjacentUpdateEquiv`,
  `adjacentUpdateEquiv_eq_id_or_swapEntry`, `adjacentUpdateEquiv_apply_of_disjoint`,
  `evalBirthDeathEntry_adjacentUpdateEquiv_of_eq`, `TranspositionChain`,
  `IsReducedTranspositionChain`, `chainUpdateEquiv`, `exists_reducedTranspositionChain`,
  `evalBirthDeathEntry_chainUpdateEquiv_of_reduced`.
- `\label{eq:I_def}`, `\label{lem:constantorder}`: `coincidenceLocus`,
  `simplexOrder_eq_on_of_isPreconnected`, `simplexOrder_eq_on_of_isPathConnected`.

## Formalization notes
Unreduced adjacent-transposition chains in `\eqref{eq:bijection_def}` fail value-preservation
`evalBirthDeathEntry_chainUpdateEquiv_of_reduced` when intermediate steps invert non-inverted
simplices; see `IsReducedTranspositionChain` and `Papers/arxiv_2210_05124/README.md`
(`## Formalization Notes`).
-/

public section
namespace Papers.arxiv_2210_05124
open Set
universe u

/-! ### 1. Vineyard Adjacent-Transposition Update Bijection -/

section VineyardUpdates
variable {V : Type u} {N : ℕ} {K : PreAbstractSimplicialComplex V}

/-- Swap `σ` and `τ` inside a `BirthDeathEntry K` (leaving all other simplices fixed). -/
noncomputable def swapEntry (σ τ : TauCeti.SetLike.Face K) (e : BirthDeathEntry K) :
    BirthDeathEntry K := by
  classical exact (Equiv.swap σ τ e.1, e.2.map (Equiv.swap σ τ))

@[simp] lemma swapEntry_apply (σ τ : TauCeti.SetLike.Face K) (e : BirthDeathEntry K)
    [DecidableEq (TauCeti.SetLike.Face K)] :
    swapEntry σ τ e = (Equiv.swap σ τ e.1, e.2.map (Equiv.swap σ τ)) := by
  classical simp only [swapEntry]; congr!

theorem swapEntry_involutive (σ τ : TauCeti.SetLike.Face K) :
    Function.Involutive (swapEntry σ τ) := by
  classical rintro ⟨b, _ | d⟩ <;> simp [swapEntry, Equiv.swap_apply_self]

theorem swapEntry_injective (σ τ : TauCeti.SetLike.Face K) :
    Function.Injective (swapEntry σ τ) := (swapEntry_involutive σ τ).injective

lemma swapEntry_eq_self_of_disjoint {σ τ : TauCeti.SetLike.Face K} {e : BirthDeathEntry K}
    (hb : e.1 ≠ σ ∧ e.1 ≠ τ) (hd : ∀ d, e.2 = some d → d ≠ σ ∧ d ≠ τ) :
    swapEntry σ τ e = e := by
  classical
  rcases e with ⟨b, _ | d⟩
  · simp [swapEntry, Equiv.swap_apply_of_ne_of_ne hb.1 hb.2]
  · simp [swapEntry, Equiv.swap_apply_of_ne_of_ne hb.1 hb.2,
      Equiv.swap_apply_of_ne_of_ne (hd d rfl).1 (hd d rfl).2]

/-- Two indexings `idx₀, idx₁ : Face K ≃ Fin N` differ by an adjacent transposition swapping
`(σ, τ)` when `σ ≠ τ`, `(idx₀ σ : ℕ) + 1 = idx₀ τ`, and
`idx₁ = idx₀.trans (swap (idx₀ σ) (idx₀ τ))`. -/
def IsAdjacentTransposition (idx₀ idx₁ : TauCeti.SetLike.Face K ≃ Fin N)
    (σ τ : TauCeti.SetLike.Face K) : Prop :=
  σ ≠ τ ∧ (idx₀ σ : ℕ) + 1 = idx₀ τ ∧ idx₁ = idx₀.trans (Equiv.swap (idx₀ σ) (idx₀ τ))

/-- Logical characterization of `IsAdjacentTransposition`. -/
theorem isAdjacentTransposition_iff {idx₀ idx₁ : TauCeti.SetLike.Face K ≃ Fin N}
    {σ τ : TauCeti.SetLike.Face K} :
    IsAdjacentTransposition idx₀ idx₁ σ τ ↔
      σ ≠ τ ∧ (idx₀ σ : ℕ) + 1 = idx₀ τ ∧ idx₁ = idx₀.trans (Equiv.swap (idx₀ σ) (idx₀ τ)) :=
  Iff.rfl

lemma isAdjacentTransposition_symm {idx₀ idx₁ : TauCeti.SetLike.Face K ≃ Fin N}
    {σ τ : TauCeti.SetLike.Face K} (h : IsAdjacentTransposition idx₀ idx₁ σ τ) :
    IsAdjacentTransposition idx₁ idx₀ τ σ := by
  rcases h with ⟨hne, hadj, rfl⟩
  have h1 : idx₀.trans (Equiv.swap (idx₀ σ) (idx₀ τ)) τ = idx₀ σ := by simp
  have h2 : idx₀.trans (Equiv.swap (idx₀ σ) (idx₀ τ)) σ = idx₀ τ := by simp
  refine ⟨hne.symm, by rw [h1, h2]; exact hadj, Equiv.ext fun ρ ↦ ?_⟩
  simp only [Equiv.trans_apply, h1, h2]
  rw [Equiv.swap_comm (idx₀ σ) (idx₀ τ), Equiv.swap_apply_self]

lemma idx₁_apply_of_isAdjacentTransposition {idx₀ idx₁ : TauCeti.SetLike.Face K ≃ Fin N}
    {σ τ : TauCeti.SetLike.Face K} (h : IsAdjacentTransposition idx₀ idx₁ σ τ) :
    idx₁ τ = idx₀ σ ∧ idx₁ σ = idx₀ τ ∧ ∀ ρ, ρ ≠ σ → ρ ≠ τ → idx₁ ρ = idx₀ ρ := by
  rcases h with ⟨_, _, rfl⟩
  exact ⟨by simp, by simp, fun ρ hρσ hρτ ↦ by
    simp [Equiv.swap_apply_of_ne_of_ne (idx₀.injective.ne hρσ) (idx₀.injective.ne hρτ)]⟩

lemma prefixComplex_eq_of_isAdjacentTransposition
    {idx₀ idx₁ : TauCeti.SetLike.Face K ≃ Fin N} {σ τ : TauCeti.SetLike.Face K}
    (hidx₀ : IsFaceCompatibleOrder K idx₀) (hidx₁ : IsFaceCompatibleOrder K idx₁)
    (hadj : IsAdjacentTransposition idx₀ idx₁ σ τ) {m : ℕ} (hm : m ≠ (idx₀ σ : ℕ) + 1) :
    prefixComplex hidx₀ m = prefixComplex hidx₁ m := by
  obtain ⟨hτ, hσ, hother⟩ := idx₁_apply_of_isAdjacentTransposition hadj
  have hstep := hadj.2.1
  refine SetLike.ext fun ρ ↦ ?_; rw [mem_prefixComplex_iff, mem_prefixComplex_iff]
  refine ⟨fun ⟨hρ, hlt⟩ ↦ ⟨hρ, ?_⟩, fun ⟨hρ, hlt⟩ ↦ ⟨hρ, ?_⟩⟩
  · by_cases h1 : (⟨ρ, hρ⟩ : TauCeti.SetLike.Face K) = σ
    · rw [h1, hσ]; rw [h1] at hlt; omega
    · by_cases h2 : (⟨ρ, hρ⟩ : TauCeti.SetLike.Face K) = τ
      · rw [h2, hτ]; rw [h2] at hlt; omega
      · rw [hother _ h1 h2]; exact hlt
  · by_cases h1 : (⟨ρ, hρ⟩ : TauCeti.SetLike.Face K) = σ
    · rw [h1]; rw [h1, hσ] at hlt; omega
    · by_cases h2 : (⟨ρ, hρ⟩ : TauCeti.SetLike.Face K) = τ
      · rw [h2]; rw [h2, hτ] at hlt; omega
      · rw [← hother _ h1 h2]; exact hlt

lemma prefixBetti_eq_of_isAdjacentTransposition
    {idx₀ idx₁ : TauCeti.SetLike.Face K ≃ Fin N} {σ τ : TauCeti.SetLike.Face K}
    (hidx₀ : IsFaceCompatibleOrder K idx₀) (hidx₁ : IsFaceCompatibleOrder K idx₁)
    (hadj : IsAdjacentTransposition idx₀ idx₁ σ τ) (q : ℕ) {a b : ℕ}
    (ha : a ≠ (idx₀ σ : ℕ) + 1) (hb : b ≠ (idx₀ σ : ℕ) + 1) :
    prefixBetti hidx₀ q a b = prefixBetti hidx₁ q a b := by
  by_cases hab : a ≤ b
  · rw [prefixBetti_of_le hidx₀ q hab, prefixBetti_of_le hidx₁ q hab]
    exact inclusionBetti_congr
      (prefixComplex_eq_of_isAdjacentTransposition hidx₀ hidx₁ hadj ha)
      (prefixComplex_eq_of_isAdjacentTransposition hidx₀ hidx₁ hadj hb) _ _ q
  · rw [prefixBetti_of_not_le hidx₀ q hab, prefixBetti_of_not_le hidx₁ q hab]

/-- Adjacent simplices transposed across two face-compatible orders are incomparable under `⊆`. -/
theorem not_subset_of_isAdjacentTransposition
    {idx₀ idx₁ : TauCeti.SetLike.Face K ≃ Fin N} {σ τ : TauCeti.SetLike.Face K}
    (hidx₀ : IsFaceCompatibleOrder K idx₀) (hidx₁ : IsFaceCompatibleOrder K idx₁)
    (hadj : IsAdjacentTransposition idx₀ idx₁ σ τ) : ¬ (σ.1 ⊆ τ.1) ∧ ¬ (τ.1 ⊆ σ.1) := by
  obtain ⟨hτ, hσ, _⟩ := idx₁_apply_of_isAdjacentTransposition hadj
  have hstep := hadj.2.1
  refine ⟨fun hsub ↦ ?_, fun hsub ↦ ?_⟩
  · have hlt := hidx₁ σ τ (ssubset_iff_subset_ne.mpr ⟨hsub, fun h ↦ hadj.1 (Subtype.ext h)⟩)
    rw [hσ, hτ] at hlt; exact not_lt_of_gt (Fin.lt_def.mpr (by omega)) hlt
  · have hlt := hidx₀ τ σ (ssubset_iff_subset_ne.mpr ⟨hsub, fun h ↦ hadj.1 (Subtype.ext h.symm)⟩)
    exact not_lt_of_gt (Fin.lt_def.mpr (by omega)) hlt

/-- Non-pairing of adjacent independent simplices: two simplices exchanged
by an adjacent transposition are never paired with each other. -/
theorem indexPairMult_eq_zero_of_isAdjacentTransposition
    {idx₀ idx₁ : TauCeti.SetLike.Face K ≃ Fin N} {σ τ : TauCeti.SetLike.Face K}
    (hidx₀ : IsFaceCompatibleOrder K idx₀) (hidx₁ : IsFaceCompatibleOrder K idx₁)
    (hadj : IsAdjacentTransposition idx₀ idx₁ σ τ) (q : ℕ) :
    indexPairMult hidx₀ q (idx₀ σ) (idx₀ τ) = 0 :=
  indexPairMult_eq_zero_of_succ_not_subset hidx₀ hadj.2.1
    (not_subset_of_isAdjacentTransposition hidx₀ hidx₁ hadj).1 q

private lemma finset_map_swapEntry_eq_of_iff {T₀ T₁ : Finset (BirthDeathEntry K)}
    {σ τ : TauCeti.SetLike.Face K} (hiff : ∀ e, e ∈ T₁ ↔ swapEntry σ τ e ∈ T₀) :
    T₁ = T₀.map ⟨swapEntry σ τ, swapEntry_injective σ τ⟩ := by
  ext e; rw [Finset.mem_map]
  refine ⟨fun he ↦ ⟨swapEntry σ τ e, (hiff e).mp he, swapEntry_involutive σ τ e⟩, ?_⟩
  rintro ⟨e', he', heq⟩
  change swapEntry σ τ e' = e at heq
  exact (hiff e).mpr (by rw [← heq, swapEntry_involutive σ τ e']; exact he')

private lemma slot_swap_of_sum {α : Type*} {F₀ F₁ : TauCeti.SetLike.Face K → α → ℕ}
    {P : α → Prop} {σ τ : TauCeti.SetLike.Face K}
    (hle₀ : ∀ x a, F₀ x a ≤ 1) (hle₁ : ∀ x a, F₁ x a ≤ 1)
    (hsum : ∀ a, P a → F₁ τ a + F₁ σ a = F₀ σ a + F₀ τ a)
    (huniq₀ : ∀ x a₁ a₂, F₀ x a₁ = 1 → F₀ x a₂ = 1 → a₁ = a₂)
    (huniq₁ : ∀ x a₁ a₂, F₁ x a₁ = 1 → F₁ x a₂ = 1 → a₁ = a₂)
    (hne : ¬ ∀ a, P a → F₁ σ a = F₀ σ a ∧ F₁ τ a = F₀ τ a) :
    ∀ a, P a → F₁ σ a = F₀ τ a ∧ F₁ τ a = F₀ σ a := by
  have ⟨a₀, hPa₀, hne₀⟩ : ∃ a₀, P a₀ ∧ ¬ (F₁ σ a₀ = F₀ σ a₀ ∧ F₁ τ a₀ = F₀ τ a₀) := by
    by_contra h; exact hne fun a hPa ↦ by_contra fun hna ↦ h ⟨a, hPa, hna⟩
  have hsum₀ := hsum a₀ hPa₀
  have := hle₀ σ a₀; have := hle₀ τ a₀; have := hle₁ σ a₀; have := hle₁ τ a₀
  have hflip₀ : (F₀ σ a₀ = 1 ∧ F₁ τ a₀ = 1 ∧ F₀ τ a₀ = 0 ∧ F₁ σ a₀ = 0) ∨
      (F₀ τ a₀ = 1 ∧ F₁ σ a₀ = 1 ∧ F₀ σ a₀ = 0 ∧ F₁ τ a₀ = 0) := by omega
  intro a hPa
  have hsuma := hsum a hPa; have := hle₀ σ a; have := hle₀ τ a; have := hle₁ σ a; have := hle₁ τ a
  by_cases ha : a = a₀
  · subst ha; rcases hflip₀ with ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ <;> omega
  · rcases hflip₀ with ⟨hσ0, hτ1, _, _⟩ | ⟨hτ0, hσ1, _, _⟩
    · have : F₀ σ a = 0 := by by_contra h; exact ha (huniq₀ σ a a₀ (by omega) hσ0)
      have : F₁ τ a = 0 := by by_contra h; exact ha (huniq₁ τ a a₀ (by omega) hτ1)
      omega
    · have : F₀ τ a = 0 := by by_contra h; exact ha (huniq₀ τ a a₀ (by omega) hτ0)
      have : F₁ σ a = 0 := by by_contra h; exact ha (huniq₁ σ a a₀ (by omega) hσ1)
      omega

private lemma indexPairMult_adj_sum_left {idx : TauCeti.SetLike.Face K ≃ Fin N}
    (hidx : IsFaceCompatibleOrder K idx) (q : ℕ) {i₁ i₂ j : Fin N}
    (hstep : i₁.1 + 1 = i₂.1) (hlt : i₂ < j) :
    indexPairMult hidx q i₁ j + indexPairMult hidx q i₂ j =
      (prefixBetti hidx q (i₁.1 + 2) j.1 - prefixBetti hidx q i₁.1 j.1) -
        (prefixBetti hidx q (i₁.1 + 2) (j.1 + 1) - prefixBetti hidx q i₁.1 (j.1 + 1)) := by
  have hrect := indexPairMult_rect_sum hidx q (by omega : i₁.1 ≤ i₁.1 + 2)
    (by omega : i₁.1 + 2 ≤ j.1) (Nat.le_add_right j.1 1) (Nat.succ_le_of_lt j.2)
  have hfi : Finset.univ.filter (fun i : Fin N ↦ i₁.1 ≤ i.1 ∧ i.1 < i₁.1 + 2) = {i₁, i₂} := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Fin.ext_iff]; omega
  have hfj : Finset.univ.filter (fun y : Fin N ↦ j.1 ≤ y.1 ∧ y.1 < j.1 + 1) = {j} := by
    ext y; simp [Fin.ext_iff]; omega
  have hne : i₁ ≠ i₂ := fun h ↦ by rw [h] at hstep; omega
  rw [hfi, hfj, Finset.sum_pair hne, Finset.sum_singleton, Finset.sum_singleton] at hrect
  exact hrect

private lemma indexPairMult_adj_sum_right {idx : TauCeti.SetLike.Face K ≃ Fin N}
    (hidx : IsFaceCompatibleOrder K idx) (q : ℕ) {i j₁ j₂ : Fin N}
    (hstep : j₁.1 + 1 = j₂.1) (hlt : i < j₁) :
    indexPairMult hidx q i j₁ + indexPairMult hidx q i j₂ =
      (prefixBetti hidx q (i.1 + 1) j₁.1 - prefixBetti hidx q i.1 j₁.1) -
        (prefixBetti hidx q (i.1 + 1) (j₁.1 + 2) - prefixBetti hidx q i.1 (j₁.1 + 2)) := by
  have hrect := indexPairMult_rect_sum hidx q (Nat.le_add_right i.1 1) (Nat.succ_le_of_lt hlt)
    (by omega : j₁.1 ≤ j₁.1 + 2) (by have := j₂.2; omega)
  have hfi : Finset.univ.filter (fun x : Fin N ↦ i.1 ≤ x.1 ∧ x.1 < i.1 + 1) = {i} := by
    ext x; simp [Fin.ext_iff]; omega
  have hfj : Finset.univ.filter (fun j : Fin N ↦ j₁.1 ≤ j.1 ∧ j.1 < j₁.1 + 2) = {j₁, j₂} := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Fin.ext_iff]; omega
  have hne : j₁ ≠ j₂ := fun h ↦ by rw [h] at hstep; omega
  rw [hfi, hfj, Finset.sum_singleton, Finset.sum_pair hne] at hrect
  exact hrect

/-- Core Update Dichotomy: under an adjacent transposition exchanging
`(σ, τ)`, `birthDeathTemplate hidx₁ q` equals either `birthDeathTemplate hidx₀ q` or its
`swapEntry σ τ` image. -/
theorem birthDeathTemplate_eq_or_map_swapEntry_of_isAdjacentTransposition
    {idx₀ idx₁ : TauCeti.SetLike.Face K ≃ Fin N} {σ τ : TauCeti.SetLike.Face K}
    (hidx₀ : IsFaceCompatibleOrder K idx₀) (hidx₁ : IsFaceCompatibleOrder K idx₁)
    (hadj : IsAdjacentTransposition idx₀ idx₁ σ τ) (q : ℕ) :
    birthDeathTemplate hidx₁ q = birthDeathTemplate hidx₀ q ∨
      birthDeathTemplate hidx₁ q =
        (birthDeathTemplate hidx₀ q).map ⟨swapEntry σ τ, swapEntry_injective σ τ⟩ := by
  classical
  let k := (idx₀ σ : ℕ); have hstep : k + 1 = idx₀ τ := hadj.2.1
  have hk2 : k + 2 ≤ N := by have := (idx₀ τ).2; omega
  obtain ⟨hτ1, hσ1, hother1⟩ := idx₁_apply_of_isAdjacentTransposition hadj
  have hp0 := indexPairMult_eq_zero_of_isAdjacentTransposition hidx₀ hidx₁ hadj q
  have hp1 := indexPairMult_eq_zero_of_isAdjacentTransposition hidx₁ hidx₀
    (isAdjacentTransposition_symm hadj) q
  let T₀ := birthDeathTemplate hidx₀ q; let T₁ := birthDeathTemplate hidx₁ q
  have hne_k1 : ∀ ρ : TauCeti.SetLike.Face K, ρ ≠ σ → ρ ≠ τ →
      (idx₀ ρ : ℕ) ≠ k + 1 ∧ (idx₀ ρ : ℕ) + 1 ≠ k + 1 := fun ρ h1 h2 ↦ by
    have := idx₀.injective.ne h1; have := idx₀.injective.ne h2; omega
  have haway_some : ∀ b d, b ≠ σ → b ≠ τ → d ≠ σ → d ≠ τ →
      ((b, some d) ∈ T₁ ↔ (b, some d) ∈ T₀) := fun b d hb1 hb2 hd1 hd2 ↦ by
    obtain ⟨hbi, hbi1⟩ := hne_k1 b hb1 hb2; obtain ⟨hdi, hdi1⟩ := hne_k1 d hd1 hd2
    rw [mem_birthDeathTemplate_some_iff, mem_birthDeathTemplate_some_iff,
      hother1 b hb1 hb2, hother1 d hd1 hd2]
    by_cases hlt : idx₀ b < idx₀ d
    · rw [indexPairMult_of_lt hidx₁ q hlt, indexPairMult_of_lt hidx₀ q hlt,
        prefixBetti_eq_of_isAdjacentTransposition hidx₀ hidx₁ hadj q hbi1 hdi,
        prefixBetti_eq_of_isAdjacentTransposition hidx₀ hidx₁ hadj q hbi hdi,
        prefixBetti_eq_of_isAdjacentTransposition hidx₀ hidx₁ hadj q hbi1 hdi1,
        prefixBetti_eq_of_isAdjacentTransposition hidx₀ hidx₁ hadj q hbi hdi1]
    · rw [indexPairMult_of_not_lt hidx₁ q hlt, indexPairMult_of_not_lt hidx₀ q hlt]
  have haway_none : ∀ b, b ≠ σ → b ≠ τ → ((b, none) ∈ T₁ ↔ (b, none) ∈ T₀) :=
    fun b hb1 hb2 ↦ by
      obtain ⟨hbi, hbi1⟩ := hne_k1 b hb1 hb2
      rw [mem_birthDeathTemplate_none_iff, mem_birthDeathTemplate_none_iff, hother1 b hb1 hb2,
        indexUnpairedMult_def, indexUnpairedMult_def,
        prefixBetti_eq_of_isAdjacentTransposition hidx₀ hidx₁ hadj q hbi1 (by omega),
        prefixBetti_eq_of_isAdjacentTransposition hidx₀ hidx₁ hadj q hbi (by omega)]
  have hno_cross0 : (σ, some τ) ∉ T₀ ∧ (τ, some σ) ∉ T₀ ∧ (σ, some σ) ∉ T₀ ∧ (τ, some τ) ∉ T₀ :=
    ⟨by rw [mem_birthDeathTemplate_some_iff]; omega,
      fun h ↦ not_lt_of_gt (Fin.lt_def.mpr (by omega) : idx₀ σ < idx₀ τ)
        (idx_lt_and_cards_of_mem_birthDeathTemplate_some h).1,
      fun h ↦ lt_irrefl _ (idx_lt_and_cards_of_mem_birthDeathTemplate_some h).1,
      fun h ↦ lt_irrefl _ (idx_lt_and_cards_of_mem_birthDeathTemplate_some h).1⟩
  have hno_cross1 : (σ, some τ) ∉ T₁ ∧ (τ, some σ) ∉ T₁ ∧ (σ, some σ) ∉ T₁ ∧ (τ, some τ) ∉ T₁ :=
    ⟨fun h ↦ by
        have hlt := (idx_lt_and_cards_of_mem_birthDeathTemplate_some h).1
        rw [hσ1, hτ1] at hlt; exact not_lt_of_gt (Fin.lt_def.mpr (by omega)) hlt,
      by rw [mem_birthDeathTemplate_some_iff]; omega,
      fun h ↦ lt_irrefl _ (idx_lt_and_cards_of_mem_birthDeathTemplate_some h).1,
      fun h ↦ lt_irrefl _ (idx_lt_and_cards_of_mem_birthDeathTemplate_some h).1⟩
  let B0 (x : TauCeti.SetLike.Face K) (o : Option (TauCeti.SetLike.Face K)) : ℕ :=
    match o with
    | some d => indexPairMult hidx₀ q (idx₀ x) (idx₀ d)
    | none => indexUnpairedMult hidx₀ q (idx₀ x)
  let B1 (x : TauCeti.SetLike.Face K) (o : Option (TauCeti.SetLike.Face K)) : ℕ :=
    match o with
    | some d => indexPairMult hidx₁ q (idx₁ x) (idx₁ d)
    | none => indexUnpairedMult hidx₁ q (idx₁ x)
  have hB0_le : ∀ x o, B0 x o ≤ 1 := fun x o ↦ by
    rcases o with _ | d
    exacts [indexUnpairedMult_le_one hidx₀ q _, indexPairMult_le_one hidx₀ q _ _]
  have hB1_le : ∀ x o, B1 x o ≤ 1 := fun x o ↦ by
    rcases o with _ | d
    exacts [indexUnpairedMult_le_one hidx₁ q _, indexPairMult_le_one hidx₁ q _ _]
  have hB0_mem : ∀ x o, B0 x o = 1 ↔ (x, o) ∈ T₀ := fun x o ↦ by
    rcases o with _ | d
    exacts [(mem_birthDeathTemplate_none_iff hidx₀ q).symm,
      (mem_birthDeathTemplate_some_iff hidx₀ q).symm]
  have hB1_mem : ∀ x o, B1 x o = 1 ↔ (x, o) ∈ T₁ := fun x o ↦ by
    rcases o with _ | d
    exacts [(mem_birthDeathTemplate_none_iff hidx₁ q).symm,
      (mem_birthDeathTemplate_some_iff hidx₁ q).symm]
  have hB_sum : ∀ o : Option (TauCeti.SetLike.Face K), (∀ d, o = some d → d ≠ σ ∧ d ≠ τ) →
      B1 τ o + B1 σ o = B0 σ o + B0 τ o := by
    intro o ho; rcases o with _ | d
    · dsimp [B0, B1]; rw [hτ1, hσ1]; simp only [indexUnpairedMult_def, ← hstep]
      have hk_le : k ≤ k + 1 := Nat.le_add_right k 1
      have hk1_le : k + 1 ≤ k + 2 := Nat.le_add_right (k + 1) 1
      have hk1_N : k + 1 ≤ N := by omega
      have h0a := prefixBetti_mono_left hidx₀ q hk_le hk1_N
      have h0b := prefixBetti_mono_left hidx₀ q hk1_le hk2
      have h1a := prefixBetti_mono_left hidx₁ q hk_le hk1_N
      have h1b := prefixBetti_mono_left hidx₁ q hk1_le hk2
      have heq2 := prefixBetti_eq_of_isAdjacentTransposition hidx₀ hidx₁ hadj q
        (by omega : k + 2 ≠ k + 1) (by omega : N ≠ k + 1)
      have heq0 := prefixBetti_eq_of_isAdjacentTransposition hidx₀ hidx₁ hadj q
        (by omega : k ≠ k + 1) (by omega : N ≠ k + 1)
      change (prefixBetti hidx₁ q (k + 1) N - prefixBetti hidx₁ q k N) +
          (prefixBetti hidx₁ q (k + 2) N - prefixBetti hidx₁ q (k + 1) N) =
        (prefixBetti hidx₀ q (k + 1) N - prefixBetti hidx₀ q k N) +
          (prefixBetti hidx₀ q (k + 2) N - prefixBetti hidx₀ q (k + 1) N)
      omega
    · obtain ⟨hd1, hd2⟩ := ho d rfl
      dsimp [B0, B1]; rw [hτ1, hσ1, hother1 d hd1 hd2]
      by_cases hlt : idx₀ τ < idx₀ d
      · obtain ⟨hd0, hd1_ne⟩ := hne_k1 d hd1 hd2
        rw [indexPairMult_adj_sum_left hidx₁ q hstep hlt,
          indexPairMult_adj_sum_left hidx₀ q hstep hlt,
          prefixBetti_eq_of_isAdjacentTransposition hidx₀ hidx₁ hadj q (by omega) hd0,
          prefixBetti_eq_of_isAdjacentTransposition hidx₀ hidx₁ hadj q (by omega) hd0,
          prefixBetti_eq_of_isAdjacentTransposition hidx₀ hidx₁ hadj q (by omega) hd1_ne,
          prefixBetti_eq_of_isAdjacentTransposition hidx₀ hidx₁ hadj q (by omega) hd1_ne]
      · have hnot1 : ¬ idx₀ σ < idx₀ d := fun h ↦ hlt <| by
          have := idx₀.injective.ne hd1; have := idx₀.injective.ne hd2
          exact Fin.lt_def.mpr (by omega)
        rw [indexPairMult_of_not_lt hidx₁ q hlt, indexPairMult_of_not_lt hidx₁ q hnot1,
          indexPairMult_of_not_lt hidx₀ q hnot1, indexPairMult_of_not_lt hidx₀ q hlt]
  let D0 (x b : TauCeti.SetLike.Face K) : ℕ := indexPairMult hidx₀ q (idx₀ b) (idx₀ x)
  let D1 (x b : TauCeti.SetLike.Face K) : ℕ := indexPairMult hidx₁ q (idx₁ b) (idx₁ x)
  have hD0_le : ∀ x b, D0 x b ≤ 1 := fun x b ↦ indexPairMult_le_one hidx₀ q (idx₀ b) (idx₀ x)
  have hD1_le : ∀ x b, D1 x b ≤ 1 := fun x b ↦ indexPairMult_le_one hidx₁ q (idx₁ b) (idx₁ x)
  have hD_sum : ∀ b, b ≠ σ ∧ b ≠ τ → D1 τ b + D1 σ b = D0 σ b + D0 τ b := by
    rintro b ⟨hb1, hb2⟩; dsimp [D0, D1]; rw [hτ1, hσ1, hother1 b hb1 hb2]
    by_cases hlt : idx₀ b < idx₀ σ
    · obtain ⟨hb0, hb1_ne⟩ := hne_k1 b hb1 hb2
      rw [indexPairMult_adj_sum_right hidx₁ q hstep hlt,
        indexPairMult_adj_sum_right hidx₀ q hstep hlt,
        prefixBetti_eq_of_isAdjacentTransposition hidx₀ hidx₁ hadj q hb1_ne (by omega),
        prefixBetti_eq_of_isAdjacentTransposition hidx₀ hidx₁ hadj q hb0 (by omega),
        prefixBetti_eq_of_isAdjacentTransposition hidx₀ hidx₁ hadj q hb1_ne (by omega),
        prefixBetti_eq_of_isAdjacentTransposition hidx₀ hidx₁ hadj q hb0 (by omega)]
    · have hnot2 : ¬ idx₀ b < idx₀ τ := fun h ↦ hlt <| by
        have := idx₀.injective.ne hb1; have := idx₀.injective.ne hb2
        exact Fin.lt_def.mpr (by omega)
      rw [indexPairMult_of_not_lt hidx₁ q hlt, indexPairMult_of_not_lt hidx₁ q hnot2,
        indexPairMult_of_not_lt hidx₀ q hlt, indexPairMult_of_not_lt hidx₀ q hnot2]
  have hB0_card : ∀ x o, x.1.card ≠ q + 1 → B0 x o = 0 := fun x o hcx ↦ by
    by_contra hne; have := hB0_le x o
    exact hcx (card_birth_of_mem_birthDeathTemplate ((hB0_mem x o).mp (by omega)))
  have hB1_card : ∀ x o, x.1.card ≠ q + 1 → B1 x o = 0 := fun x o hcx ↦ by
    by_contra hne; have := hB1_le x o
    exact hcx (card_birth_of_mem_birthDeathTemplate ((hB1_mem x o).mp (by omega)))
  have hD0_card : ∀ x b, x.1.card ≠ q + 2 → D0 x b = 0 := fun x b hcx ↦ by
    by_contra hne; have h1 : D0 x b = 1 := by have := hD0_le x b; omega
    exact hcx (idx_lt_and_cards_of_mem_birthDeathTemplate_some
      ((mem_birthDeathTemplate_some_iff hidx₀ q).mpr h1)).2.2
  have hD1_card : ∀ x b, x.1.card ≠ q + 2 → D1 x b = 0 := fun x b hcx ↦ by
    by_contra hne; have h1 : D1 x b = 1 := by have := hD1_le x b; omega
    exact hcx (idx_lt_and_cards_of_mem_birthDeathTemplate_some
      ((mem_birthDeathTemplate_some_iff hidx₁ q).mpr h1)).2.2
  let PB (o : Option (TauCeti.SetLike.Face K)) : Prop := ∀ d, o = some d → d ≠ σ ∧ d ≠ τ
  let PD (b : TauCeti.SetLike.Face K) : Prop := b ≠ σ ∧ b ≠ τ
  have h_eq_of_agree : (∀ o, PB o → B1 σ o = B0 σ o ∧ B1 τ o = B0 τ o) →
      (∀ b, PD b → D1 σ b = D0 σ b ∧ D1 τ b = D0 τ b) → T₁ = T₀ := by
    intro hB_eq hD_eq; ext ⟨b, o⟩
    by_cases hbσ : b = σ
    · rw [hbσ]
      by_cases ho_σ : o = some σ
      · rw [ho_σ]; exact ⟨fun h ↦ (hno_cross1.2.2.1 h).elim, fun h ↦ (hno_cross0.2.2.1 h).elim⟩
      · by_cases ho_τ : o = some τ
        · rw [ho_τ]; exact ⟨fun h ↦ (hno_cross1.1 h).elim, fun h ↦ (hno_cross0.1 h).elim⟩
        · rw [← hB1_mem σ o, ← hB0_mem σ o, (hB_eq o fun d hd ↦
            ⟨fun h ↦ ho_σ (hd.trans (congrArg some h)),
              fun h ↦ ho_τ (hd.trans (congrArg some h))⟩).1]
    · by_cases hbτ : b = τ
      · rw [hbτ]
        by_cases ho_σ : o = some σ
        · rw [ho_σ]; exact ⟨fun h ↦ (hno_cross1.2.1 h).elim, fun h ↦ (hno_cross0.2.1 h).elim⟩
        · by_cases ho_τ : o = some τ
          · rw [ho_τ]; exact ⟨fun h ↦ (hno_cross1.2.2.2 h).elim, fun h ↦ (hno_cross0.2.2.2 h).elim⟩
          · rw [← hB1_mem τ o, ← hB0_mem τ o, (hB_eq o fun d hd ↦
              ⟨fun h ↦ ho_σ (hd.trans (congrArg some h)),
                fun h ↦ ho_τ (hd.trans (congrArg some h))⟩).2]
      · rcases o with _ | d
        · exact haway_none b hbσ hbτ
        · by_cases hdσ : d = σ
          · rw [hdσ, mem_birthDeathTemplate_some_iff, mem_birthDeathTemplate_some_iff]
            change D1 σ b = 1 ↔ D0 σ b = 1; rw [(hD_eq b ⟨hbσ, hbτ⟩).1]
          · by_cases hdτ : d = τ
            · rw [hdτ, mem_birthDeathTemplate_some_iff, mem_birthDeathTemplate_some_iff]
              change D1 τ b = 1 ↔ D0 τ b = 1; rw [(hD_eq b ⟨hbσ, hbτ⟩).2]
            · exact haway_some b d hbσ hbτ hdσ hdτ
  have h_swap_of_agree : (∀ o, PB o → B1 σ o = B0 τ o ∧ B1 τ o = B0 σ o) →
      (∀ b, PD b → D1 σ b = D0 τ b ∧ D1 τ b = D0 σ b) →
      T₁ = T₀.map ⟨swapEntry σ τ, swapEntry_injective σ τ⟩ := by
    intro hB_sw hD_sw; refine finset_map_swapEntry_eq_of_iff fun ⟨b, o⟩ ↦ ?_
    have ho_map_eq : ∀ (ho_σ : o ≠ some σ) (ho_τ : o ≠ some τ),
        PB o ∧ o.map (Equiv.swap σ τ) = o := fun ho_σ ho_τ ↦ by
      have ho : PB o := fun d hd ↦ ⟨fun h ↦ ho_σ (hd.trans (congrArg some h)),
        fun h ↦ ho_τ (hd.trans (congrArg some h))⟩
      refine ⟨ho, ?_⟩
      rcases o with _ | d; · rfl
      · simp [Equiv.swap_apply_of_ne_of_ne (ho d rfl).1 (ho d rfl).2]
    by_cases hbσ : b = σ
    · rw [hbσ]
      by_cases ho_σ : o = some σ
      · rw [ho_σ]; simp only [swapEntry_apply, Option.map_some, Equiv.swap_apply_left]
        exact ⟨fun h ↦ (hno_cross1.2.2.1 h).elim, fun h ↦ (hno_cross0.2.2.2 h).elim⟩
      · by_cases ho_τ : o = some τ
        · rw [ho_τ]; simp only [swapEntry_apply, Option.map_some, Equiv.swap_apply_left,
            Equiv.swap_apply_right]
          exact ⟨fun h ↦ (hno_cross1.1 h).elim, fun h ↦ (hno_cross0.2.1 h).elim⟩
        · obtain ⟨ho, hm⟩ := ho_map_eq ho_σ ho_τ
          simp only [swapEntry_apply, Equiv.swap_apply_left]; rw [hm, ← hB1_mem σ o,
            ← hB0_mem τ o, (hB_sw o ho).1]
    · by_cases hbτ : b = τ
      · rw [hbτ]
        by_cases ho_σ : o = some σ
        · rw [ho_σ]; simp only [swapEntry_apply, Option.map_some, Equiv.swap_apply_right,
            Equiv.swap_apply_left]
          exact ⟨fun h ↦ (hno_cross1.2.1 h).elim, fun h ↦ (hno_cross0.1 h).elim⟩
        · by_cases ho_τ : o = some τ
          · rw [ho_τ]; simp only [swapEntry_apply, Option.map_some, Equiv.swap_apply_right]
            exact ⟨fun h ↦ (hno_cross1.2.2.2 h).elim, fun h ↦ (hno_cross0.2.2.1 h).elim⟩
          · obtain ⟨ho, hm⟩ := ho_map_eq ho_σ ho_τ
            simp only [swapEntry_apply, Equiv.swap_apply_right]; rw [hm, ← hB1_mem τ o,
              ← hB0_mem σ o, (hB_sw o ho).2]
      · rcases o with _ | d
        · simp only [swapEntry_apply, Option.map_none, Equiv.swap_apply_of_ne_of_ne hbσ hbτ]
          exact haway_none b hbσ hbτ
        · by_cases hdσ : d = σ
          · rw [hdσ]; simp only [swapEntry_apply, Option.map_some,
              Equiv.swap_apply_of_ne_of_ne hbσ hbτ, Equiv.swap_apply_left]
            rw [mem_birthDeathTemplate_some_iff, mem_birthDeathTemplate_some_iff]
            change D1 σ b = 1 ↔ D0 τ b = 1; rw [(hD_sw b ⟨hbσ, hbτ⟩).1]
          · by_cases hdτ : d = τ
            · rw [hdτ]; simp only [swapEntry_apply, Option.map_some,
                Equiv.swap_apply_of_ne_of_ne hbσ hbτ, Equiv.swap_apply_right]
              rw [mem_birthDeathTemplate_some_iff, mem_birthDeathTemplate_some_iff]
              change D1 τ b = 1 ↔ D0 σ b = 1; rw [(hD_sw b ⟨hbσ, hbτ⟩).2]
            · simp only [swapEntry_apply, Option.map_some, Equiv.swap_apply_of_ne_of_ne hbσ hbτ,
                Equiv.swap_apply_of_ne_of_ne hdσ hdτ]
              exact haway_some b d hbσ hbτ hdσ hdτ
  by_cases hcard_eq : σ.1.card = τ.1.card
  · by_cases hcq1 : σ.1.card = q + 1
    · have hD_z : ∀ b, PD b → D1 σ b = D0 σ b ∧ D1 τ b = D0 τ b := fun b _ ↦ by
        rw [hD1_card σ b (by omega), hD0_card σ b (by omega),
          hD1_card τ b (by omega), hD0_card τ b (by omega)]; exact ⟨rfl, rfl⟩
      have hD_sw : ∀ b, PD b → D1 σ b = D0 τ b ∧ D1 τ b = D0 σ b := fun b _ ↦ by
        rw [hD1_card σ b (by omega), hD0_card τ b (by omega),
          hD1_card τ b (by omega), hD0_card σ b (by omega)]; exact ⟨rfl, rfl⟩
      by_cases hall_eq : ∀ o, PB o → B1 σ o = B0 σ o ∧ B1 τ o = B0 τ o
      · exact Or.inl (h_eq_of_agree hall_eq hD_z)
      · refine Or.inr (h_swap_of_agree (slot_swap_of_sum hB0_le hB1_le hB_sum
          (fun x o₁ o₂ h₁ h₂ ↦ ?_) (fun x o₁ o₂ h₁ h₂ ↦ ?_) hall_eq) hD_sw)
        · exact congrArg Prod.snd (eq_of_mem_birthDeathTemplate_of_appearsInEntry
            ((hB0_mem x o₁).mp h₁) ((hB0_mem x o₂).mp h₂) (Or.inl rfl) (Or.inl rfl))
        · exact congrArg Prod.snd (eq_of_mem_birthDeathTemplate_of_appearsInEntry
            ((hB1_mem x o₁).mp h₁) ((hB1_mem x o₂).mp h₂) (Or.inl rfl) (Or.inl rfl))
    · by_cases hcq2 : σ.1.card = q + 2
      · have hB_z : ∀ o, PB o → B1 σ o = B0 σ o ∧ B1 τ o = B0 τ o := fun o _ ↦ by
          rw [hB1_card σ o hcq1, hB0_card σ o hcq1,
            hB1_card τ o (by omega), hB0_card τ o (by omega)]; exact ⟨rfl, rfl⟩
        have hB_sw : ∀ o, PB o → B1 σ o = B0 τ o ∧ B1 τ o = B0 σ o := fun o _ ↦ by
          rw [hB1_card σ o hcq1, hB0_card τ o (by omega),
            hB1_card τ o (by omega), hB0_card σ o hcq1]; exact ⟨rfl, rfl⟩
        by_cases hall_eq : ∀ b, PD b → D1 σ b = D0 σ b ∧ D1 τ b = D0 τ b
        · exact Or.inl (h_eq_of_agree hB_z hall_eq)
        · refine Or.inr (h_swap_of_agree hB_sw (slot_swap_of_sum hD0_le hD1_le hD_sum
            (fun x b₁ b₂ h₁ h₂ ↦ ?_) (fun x b₁ b₂ h₁ h₂ ↦ ?_) hall_eq))
          · exact congrArg Prod.fst (eq_of_mem_birthDeathTemplate_of_appearsInEntry
              ((mem_birthDeathTemplate_some_iff hidx₀ q).mpr h₁)
              ((mem_birthDeathTemplate_some_iff hidx₀ q).mpr h₂) (Or.inr rfl) (Or.inr rfl))
          · exact congrArg Prod.fst (eq_of_mem_birthDeathTemplate_of_appearsInEntry
              ((mem_birthDeathTemplate_some_iff hidx₁ q).mpr h₁)
              ((mem_birthDeathTemplate_some_iff hidx₁ q).mpr h₂) (Or.inr rfl) (Or.inr rfl))
      · refine Or.inl (h_eq_of_agree (fun o _ ↦ ?_) (fun b _ ↦ ?_))
        · rw [hB1_card σ o hcq1, hB0_card σ o hcq1,
            hB1_card τ o (by omega), hB0_card τ o (by omega)]; exact ⟨rfl, rfl⟩
        · rw [hD1_card σ b hcq2, hD0_card σ b hcq2,
            hD1_card τ b (by omega), hD0_card τ b (by omega)]; exact ⟨rfl, rfl⟩
  · refine Or.inl (h_eq_of_agree (fun o ho ↦ ?_) (fun b hb ↦ ?_))
    · have hsum := hB_sum o ho
      by_cases hcσ : σ.1.card = q + 1
      · have hcτ : τ.1.card ≠ q + 1 := fun h ↦ hcard_eq (hcσ.trans h.symm)
        rw [hB1_card τ o hcτ, hB0_card τ o hcτ] at hsum ⊢; omega
      · rw [hB1_card σ o hcσ, hB0_card σ o hcσ] at hsum ⊢; omega
    · have hsum := hD_sum b hb
      by_cases hcσ : σ.1.card = q + 2
      · have hcτ : τ.1.card ≠ q + 2 := fun h ↦ hcard_eq (hcσ.trans h.symm)
        rw [hD1_card τ b hcτ, hD0_card τ b hcτ] at hsum ⊢; omega
      · rw [hD1_card σ b hcσ, hD0_card σ b hcσ] at hsum ⊢; omega

/-- Vineyard adjacent-transposition update bijection `ϕ^{idx₀, idx₁} : T₀ ≃ T₁`: identity if
templates coincide, else `swapEntry σ τ`. -/
noncomputable def adjacentUpdateEquiv
    {idx₀ idx₁ : TauCeti.SetLike.Face K ≃ Fin N} {σ τ : TauCeti.SetLike.Face K}
    (hidx₀ : IsFaceCompatibleOrder K idx₀) (hidx₁ : IsFaceCompatibleOrder K idx₁)
    (hadj : IsAdjacentTransposition idx₀ idx₁ σ τ) (q : ℕ) :
    {e : BirthDeathEntry K // e ∈ birthDeathTemplate hidx₀ q} ≃
      {e : BirthDeathEntry K // e ∈ birthDeathTemplate hidx₁ q} := by
  classical
  exact if h : birthDeathTemplate hidx₁ q = birthDeathTemplate hidx₀ q then
    Equiv.subtypeEquivRight fun e ↦ by rw [h]
  else
    have hmap := (birthDeathTemplate_eq_or_map_swapEntry_of_isAdjacentTransposition
      hidx₀ hidx₁ hadj q).resolve_left h
    Equiv.subtypeEquiv ⟨swapEntry σ τ, swapEntry σ τ, swapEntry_involutive σ τ,
      swapEntry_involutive σ τ⟩ fun e ↦ by
      rw [hmap, Finset.mem_map]
      exact ⟨fun he ↦ ⟨e, he, rfl⟩, fun ⟨_, he', heq⟩ ↦ (swapEntry_injective σ τ heq) ▸ he'⟩

/-- Dichotomy property of `adjacentUpdateEquiv`: either every element is fixed or every element is
mapped by `swapEntry σ τ`. -/
theorem adjacentUpdateEquiv_eq_id_or_swapEntry
    {idx₀ idx₁ : TauCeti.SetLike.Face K ≃ Fin N} {σ τ : TauCeti.SetLike.Face K}
    (hidx₀ : IsFaceCompatibleOrder K idx₀) (hidx₁ : IsFaceCompatibleOrder K idx₁)
    (hadj : IsAdjacentTransposition idx₀ idx₁ σ τ) (q : ℕ) :
    (∀ x, (adjacentUpdateEquiv hidx₀ hidx₁ hadj q x).1 = x.1) ∨
      (∀ x, (adjacentUpdateEquiv hidx₀ hidx₁ hadj q x).1 = swapEntry σ τ x.1) := by
  classical
  by_cases h : birthDeathTemplate hidx₁ q = birthDeathTemplate hidx₀ q
  · exact Or.inl fun x ↦ by simp [adjacentUpdateEquiv, h]
  · exact Or.inr fun x ↦ by
      simp only [adjacentUpdateEquiv, dite_eq_right h, Equiv.subtypeEquiv_apply]; rfl

/-- Any entry avoiding both `σ` and `τ` is fixed by `adjacentUpdateEquiv`. -/
theorem adjacentUpdateEquiv_apply_of_disjoint
    {idx₀ idx₁ : TauCeti.SetLike.Face K ≃ Fin N} {σ τ : TauCeti.SetLike.Face K}
    (hidx₀ : IsFaceCompatibleOrder K idx₀) (hidx₁ : IsFaceCompatibleOrder K idx₁)
    (hadj : IsAdjacentTransposition idx₀ idx₁ σ τ) (q : ℕ)
    (x : {e : BirthDeathEntry K // e ∈ birthDeathTemplate hidx₀ q})
    (hb : x.1.1 ≠ σ ∧ x.1.1 ≠ τ) (hd : ∀ d, x.1.2 = some d → d ≠ σ ∧ d ≠ τ) :
    (adjacentUpdateEquiv hidx₀ hidx₁ hadj q x).1 = x.1 := by
  rcases adjacentUpdateEquiv_eq_id_or_swapEntry hidx₀ hidx₁ hadj q with hid | hsw
  exacts [hid x, (hsw x).trans (swapEntry_eq_self_of_disjoint hb hd)]

/-- At a tie `f σ.1 = f τ.1`, `adjacentUpdateEquiv` preserves `evalBirthDeathEntry f`. -/
theorem evalBirthDeathEntry_adjacentUpdateEquiv_of_eq
    {idx₀ idx₁ : TauCeti.SetLike.Face K ≃ Fin N} {σ τ : TauCeti.SetLike.Face K}
    (hidx₀ : IsFaceCompatibleOrder K idx₀) (hidx₁ : IsFaceCompatibleOrder K idx₁)
    (hadj : IsAdjacentTransposition idx₀ idx₁ σ τ) (q : ℕ) (f : Finset V → ℝ)
    (hfeq : f σ.1 = f τ.1) (x : {e : BirthDeathEntry K // e ∈ birthDeathTemplate hidx₀ q}) :
    evalBirthDeathEntry f (adjacentUpdateEquiv hidx₀ hidx₁ hadj q x).1 =
      evalBirthDeathEntry f x.1 := by
  rcases adjacentUpdateEquiv_eq_id_or_swapEntry hidx₀ hidx₁ hadj q with hid | hsw
  · rw [hid x]
  · rw [hsw x]; classical
    have hswap : ∀ z : TauCeti.SetLike.Face K, f (Equiv.swap σ τ z).1 = f z.1 := fun z ↦ by
      rw [Equiv.swap_apply_def]; split_ifs with h1 h2; exacts [h1 ▸ hfeq.symm, h2 ▸ hfeq, rfl]
    rcases x with ⟨⟨b, _ | d⟩, _⟩ <;> simp [swapEntry_apply, hswap]

/-- Uniqueness on finite pairs: if `T₁ ≠ T₀`, the identity does not map `T₀` into `T₁`. -/
theorem adjacentUpdateEquiv_not_id_of_ne
    {idx₀ idx₁ : TauCeti.SetLike.Face K ≃ Fin N} {σ τ : TauCeti.SetLike.Face K}
    (hidx₀ : IsFaceCompatibleOrder K idx₀) (hidx₁ : IsFaceCompatibleOrder K idx₁)
    (hadj : IsAdjacentTransposition idx₀ idx₁ σ τ) (q : ℕ)
    (hne : birthDeathTemplate hidx₁ q ≠ birthDeathTemplate hidx₀ q)
    (hid : ∀ e ∈ birthDeathTemplate hidx₀ q, e ∈ birthDeathTemplate hidx₁ q) : False := by
  have hcard : (birthDeathTemplate hidx₁ q).card = (birthDeathTemplate hidx₀ q).card := by
    rcases birthDeathTemplate_eq_or_map_swapEntry_of_isAdjacentTransposition hidx₀ hidx₁ hadj q with
      h | h
    exacts [congrArg Finset.card h, by rw [h, Finset.card_map]]
  exact hne (Finset.eq_of_subset_of_card_le hid (by omega)).symm

/-- Uniqueness on finite pairs: if `T₁ = T₀` and `(σ_b, some σ_d) ∈ T₀` involves `σ` or `τ`, then
`swapEntry σ τ` does not map `T₀` into `T₁`. -/
theorem adjacentUpdateEquiv_not_swap_of_eq_of_some
    {idx₀ idx₁ : TauCeti.SetLike.Face K ≃ Fin N} {σ τ : TauCeti.SetLike.Face K}
    (hidx₀ : IsFaceCompatibleOrder K idx₀) (hidx₁ : IsFaceCompatibleOrder K idx₁)
    (hadj : IsAdjacentTransposition idx₀ idx₁ σ τ) (q : ℕ)
    (heq : birthDeathTemplate hidx₁ q = birthDeathTemplate hidx₀ q)
    {σ_b σ_d : TauCeti.SetLike.Face K}
    (hx : (σ_b, some σ_d) ∈ birthDeathTemplate hidx₀ q)
    (hinv : AppearsInEntry σ (σ_b, some σ_d) ∨ AppearsInEntry τ (σ_b, some σ_d))
    (hsw : ∀ e ∈ birthDeathTemplate hidx₀ q, swapEntry σ τ e ∈ birthDeathTemplate hidx₁ q) :
    False := by
  classical
  have hmem := heq ▸ hsw (σ_b, some σ_d) hx
  have hcards := idx_lt_and_cards_of_mem_birthDeathTemplate_some hx
  have hne_bd : σ_b ≠ σ_d := fun h ↦ by rw [h] at hcards; omega
  have hstep := hadj.2.1
  have h_not_pair : ¬ (σ_b = σ ∧ σ_d = τ) := by
    rintro ⟨rfl, rfl⟩
    have := indexPairMult_eq_zero_of_isAdjacentTransposition hidx₀ hidx₁ hadj q
    have := (mem_birthDeathTemplate_some_iff hidx₀ q).mp hx; omega
  have h_not_rev : ¬ (σ_b = τ ∧ σ_d = σ) := by
    rintro ⟨h1, h2⟩; rw [h1, h2] at hcards
    exact lt_asymm (Fin.lt_def.mpr (by omega) : idx₀ σ < idx₀ τ) hcards.1
  rcases hinv with (hb | hd) | (hb | hd)
  · dsimp only at hb
    have hsame := eq_of_mem_birthDeathTemplate_of_appearsInEntry hx hmem (Or.inr rfl)
      (Or.inr (by simp [swapEntry_apply,
        Equiv.swap_apply_of_ne_of_ne (hb ▸ hne_bd.symm) (fun h ↦ h_not_pair ⟨hb.symm, h⟩)]))
    have hfst := congrArg Prod.fst hsame
    simp only [swapEntry_apply, ← hb, Equiv.swap_apply_left] at hfst; exact hadj.1 hfst
  · dsimp only at hd; injection hd with hd'
    have hsame := eq_of_mem_birthDeathTemplate_of_appearsInEntry hx hmem (Or.inl rfl)
      (Or.inl (by simp [swapEntry_apply,
        Equiv.swap_apply_of_ne_of_ne (hd' ▸ hne_bd) (fun h ↦ h_not_rev ⟨h, hd'⟩)]))
    have hsnd := congrArg Prod.snd hsame
    simp only [swapEntry_apply, Option.map_some, hd', Equiv.swap_apply_left, Option.some.injEq]
      at hsnd
    exact hadj.1 hsnd
  · dsimp only at hb
    have hsame := eq_of_mem_birthDeathTemplate_of_appearsInEntry hx hmem (Or.inr rfl)
      (Or.inr (by simp [swapEntry_apply,
        Equiv.swap_apply_of_ne_of_ne (fun h ↦ h_not_rev ⟨hb.symm, h⟩) (hb ▸ hne_bd.symm)]))
    have hfst := congrArg Prod.fst hsame
    simp only [swapEntry_apply, ← hb, Equiv.swap_apply_right] at hfst; exact hadj.1 hfst.symm
  · dsimp only at hd; injection hd with hd'
    have hsame := eq_of_mem_birthDeathTemplate_of_appearsInEntry hx hmem (Or.inl rfl)
      (Or.inl (by simp [swapEntry_apply,
        Equiv.swap_apply_of_ne_of_ne (fun h ↦ h_not_pair ⟨h, hd'⟩) (hd' ▸ hne_bd)]))
    have hsnd := congrArg Prod.snd hsame
    simp only [swapEntry_apply, Option.map_some, hd', Equiv.swap_apply_right, Option.some.injEq]
      at hsnd
    exact hadj.1 hsnd.symm

end VineyardUpdates

/-! ### 2. Composed Transposition Chains, Reduced Chains, and Constant-Order Strata -/

section TranspositionChains
variable {V : Type u} {N : ℕ} {K : PreAbstractSimplicialComplex V}

/-- Face-compatible adjacent-transposition chain from `idx_start` to `idx_end`. -/
inductive TranspositionChain (K : PreAbstractSimplicialComplex V) :
    (idx_start idx_end : TauCeti.SetLike.Face K ≃ Fin N) → Type u
  | refl (idx : TauCeti.SetLike.Face K ≃ Fin N) (hidx : IsFaceCompatibleOrder K idx) :
      TranspositionChain K idx idx
  | step {idx₀ idx₁ idx₂ : TauCeti.SetLike.Face K ≃ Fin N}
      (hidx₀ : IsFaceCompatibleOrder K idx₀) (hidx₁ : IsFaceCompatibleOrder K idx₁)
      {σ τ : TauCeti.SetLike.Face K} (hadj : IsAdjacentTransposition idx₀ idx₁ σ τ)
      (tail : TranspositionChain K idx₁ idx₂) : TranspositionChain K idx₀ idx₂

/-- Initial `IsFaceCompatibleOrder` carried by a `TranspositionChain`. -/
theorem TranspositionChain.startCompatible {idx₀ idx₁ : TauCeti.SetLike.Face K ≃ Fin N} :
    TranspositionChain K idx₀ idx₁ → IsFaceCompatibleOrder K idx₀
  | .refl _ hidx => hidx
  | .step hidx₀ _ _ _ => hidx₀

/-- Terminal `IsFaceCompatibleOrder` carried by a `TranspositionChain`. -/
theorem TranspositionChain.endCompatible {idx₀ idx₁ : TauCeti.SetLike.Face K ≃ Fin N} :
    TranspositionChain K idx₀ idx₁ → IsFaceCompatibleOrder K idx₁
  | .refl _ hidx => hidx
  | .step _ _ _ tail => tail.endCompatible

/-- Reduced transposition chain: every step `(σ, τ)` resolves an inversion between
`idx_start` and `idx_end` (`idx_start σ < idx_start τ ∧ idx_end τ < idx_end σ`). -/
def IsReducedTranspositionChain {idx_start idx_end : TauCeti.SetLike.Face K ≃ Fin N} :
    {idx_cur : TauCeti.SetLike.Face K ≃ Fin N} → TranspositionChain K idx_cur idx_end → Prop
  | _, .refl _ _ => True
  | _, .step (σ := σ) (τ := τ) _ _ _ tail =>
      (idx_start σ < idx_start τ ∧ idx_end τ < idx_end σ) ∧
        IsReducedTranspositionChain (idx_start := idx_start) tail

/-- Reduced-chain criterion for a trivial `TranspositionChain.refl`. -/
@[simp] theorem isReducedTranspositionChain_refl
    {idx_start idx_end : TauCeti.SetLike.Face K ≃ Fin N}
    (hidx : IsFaceCompatibleOrder K idx_end) :
    IsReducedTranspositionChain (idx_start := idx_start)
      (TranspositionChain.refl idx_end hidx) := by
  rw [IsReducedTranspositionChain]; trivial

/-- Logical characterization of `IsReducedTranspositionChain` on `TranspositionChain.step`. -/
theorem isReducedTranspositionChain_step_iff
    {idx_start idx₀ idx₁ idx₂ : TauCeti.SetLike.Face K ≃ Fin N}
    (hidx₀ : IsFaceCompatibleOrder K idx₀) (hidx₁ : IsFaceCompatibleOrder K idx₁)
    {σ τ : TauCeti.SetLike.Face K} (hadj : IsAdjacentTransposition idx₀ idx₁ σ τ)
    (tail : TranspositionChain K idx₁ idx₂) :
    IsReducedTranspositionChain (idx_start := idx_start)
        (TranspositionChain.step hidx₀ hidx₁ hadj tail) ↔
      (idx_start σ < idx_start τ ∧ idx₂ τ < idx₂ σ) ∧
        IsReducedTranspositionChain (idx_start := idx_start) tail := by
  rw [IsReducedTranspositionChain]

/-- Composed update bijection `ϕ^{idx_start, idx_end}` along a
`TranspositionChain`. -/
noncomputable def chainUpdateEquiv {idx_start idx_end : TauCeti.SetLike.Face K ≃ Fin N}
    (q : ℕ) (c : TranspositionChain K idx_start idx_end) :
    {e : BirthDeathEntry K // e ∈ birthDeathTemplate c.startCompatible q} ≃
      {e : BirthDeathEntry K // e ∈ birthDeathTemplate c.endCompatible q} :=
  match c with
  | .refl _ _ => Equiv.refl _
  | .step hidx₀ hidx₁ hadj tail =>
      (adjacentUpdateEquiv hidx₀ hidx₁ hadj q).trans (chainUpdateEquiv q tail)

/-- Value of `chainUpdateEquiv` on `TranspositionChain.refl`. -/
@[simp] theorem chainUpdateEquiv_refl {idx : TauCeti.SetLike.Face K ≃ Fin N}
    (hidx : IsFaceCompatibleOrder K idx) (q : ℕ)
    (x : {e : BirthDeathEntry K //
      e ∈ birthDeathTemplate (TranspositionChain.refl idx hidx).startCompatible q}) :
    (chainUpdateEquiv q (TranspositionChain.refl idx hidx) x).1 = x.1 := by
  rw [chainUpdateEquiv]; rfl

/-- Step evaluation of `chainUpdateEquiv` on `TranspositionChain.step`. -/
@[simp] theorem chainUpdateEquiv_step
    {idx₀ idx₁ idx₂ : TauCeti.SetLike.Face K ≃ Fin N}
    (hidx₀ : IsFaceCompatibleOrder K idx₀) (hidx₁ : IsFaceCompatibleOrder K idx₁)
    {σ τ : TauCeti.SetLike.Face K} (hadj : IsAdjacentTransposition idx₀ idx₁ σ τ)
    (tail : TranspositionChain K idx₁ idx₂) (q : ℕ)
    (x : {e : BirthDeathEntry K //
      e ∈ birthDeathTemplate
        (TranspositionChain.step hidx₀ hidx₁ hadj tail).startCompatible q}) :
    (chainUpdateEquiv q (TranspositionChain.step hidx₀ hidx₁ hadj tail) x).1 =
      (chainUpdateEquiv q tail (adjacentUpdateEquiv hidx₀ hidx₁ hadj q x)).1 := by
  rw [chainUpdateEquiv, Equiv.trans_apply]

/-- Value-preservation along a `TranspositionChain`: if `f σ.1 = f τ.1` for all faces `σ, τ`,
then `chainUpdateEquiv q c` preserves `evalBirthDeathEntry f`. -/
theorem evalBirthDeathEntry_chainUpdateEquiv_of_eq
    {idx_start idx_end : TauCeti.SetLike.Face K ≃ Fin N} (q : ℕ)
    (c : TranspositionChain K idx_start idx_end) (f : Finset V → ℝ)
    (hfeq : ∀ σ τ : TauCeti.SetLike.Face K, f σ.1 = f τ.1) :
    ∀ x, evalBirthDeathEntry f (chainUpdateEquiv q c x).1 = evalBirthDeathEntry f x.1 := by
  induction c with
  | refl _ _ => exact fun _ ↦ rfl
  | step hidx₀ hidx₁ hadj tail ih =>
    intro x; rw [chainUpdateEquiv, Equiv.trans_apply, ih]
    exact evalBirthDeathEntry_adjacentUpdateEquiv_of_eq hidx₀ hidx₁ hadj q f (hfeq _ _) x

private lemma evalBirthDeathEntry_chainUpdateEquiv_of_reduced_aux
    {idx_start : TauCeti.SetLike.Face K ≃ Fin N} (q : ℕ) (f : Finset V → ℝ)
    {idx_cur idx_end : TauCeti.SetLike.Face K ≃ Fin N} (c : TranspositionChain K idx_cur idx_end)
    (hinv : ∀ σ τ : TauCeti.SetLike.Face K,
      idx_start σ < idx_start τ → idx_end τ < idx_end σ → f σ.1 = f τ.1)
    (hred : IsReducedTranspositionChain (idx_start := idx_start) c) :
    ∀ x, evalBirthDeathEntry f (chainUpdateEquiv q c x).1 = evalBirthDeathEntry f x.1 := by
  induction c with
  | refl _ _ => exact fun _ ↦ rfl
  | @step _ _ _ hidx₀ hidx₁ σ τ hadj tail ih =>
    rcases hred with ⟨⟨hs1, hs2⟩, htail⟩
    intro x; rw [chainUpdateEquiv, Equiv.trans_apply, ih hinv htail]
    exact evalBirthDeathEntry_adjacentUpdateEquiv_of_eq hidx₀ hidx₁ hadj q f (hinv σ τ hs1 hs2) x

/-- Value-preservation along a reduced `TranspositionChain` when `f` agrees on every inversion
`(σ, τ)` of `(idx_start, idx_end)`. -/
theorem evalBirthDeathEntry_chainUpdateEquiv_of_reduced
    {idx_start idx_end : TauCeti.SetLike.Face K ≃ Fin N} (q : ℕ)
    (c : TranspositionChain K idx_start idx_end)
    (hred : IsReducedTranspositionChain (idx_start := idx_start) c) (f : Finset V → ℝ)
    (hinv : ∀ σ τ : TauCeti.SetLike.Face K,
      idx_start σ < idx_start τ → idx_end τ < idx_end σ → f σ.1 = f τ.1) :
    ∀ x, evalBirthDeathEntry f (chainUpdateEquiv q c x).1 = evalBirthDeathEntry f x.1 :=
  evalBirthDeathEntry_chainUpdateEquiv_of_reduced_aux q f c hinv hred

private noncomputable def invPairs (idx_cur idx_end : TauCeti.SetLike.Face K ≃ Fin N) :
    Finset (TauCeti.SetLike.Face K × TauCeti.SetLike.Face K) := by
  classical
  let U := Finset.univ.image idx_end.symm
  exact (U ×ˢ U).filter fun p ↦ idx_cur p.1 < idx_cur p.2 ∧ idx_end p.2 < idx_end p.1

private lemma mem_invPairs_iff {idx_cur idx_end : TauCeti.SetLike.Face K ≃ Fin N}
    {σ τ : TauCeti.SetLike.Face K} :
    (σ, τ) ∈ invPairs idx_cur idx_end ↔ idx_cur σ < idx_cur τ ∧ idx_end τ < idx_end σ := by
  classical
  simp only [invPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_image, Finset.mem_univ,
    true_and]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦
    ⟨⟨⟨idx_end σ, idx_end.symm_apply_apply σ⟩, ⟨idx_end τ, idx_end.symm_apply_apply τ⟩⟩, h⟩⟩

private lemma fin_swap_adj_lt {k m : Fin N} (hkm : k.1 + 1 = m.1) {i j : Fin N}
    (hij : i < j) (hne : ¬ (i = k ∧ j = m)) : Equiv.swap k m i < Equiv.swap k m j := by
  simp only [Equiv.swap_apply_def]; split_ifs <;> simp only [Fin.lt_def, Fin.ext_iff] at * <;> omega

private lemma exists_reducedTranspositionChain_aux :
    ∀ (m : ℕ) (idx_cur idx_end : TauCeti.SetLike.Face K ≃ Fin N),
      (invPairs idx_cur idx_end).card = m →
      IsFaceCompatibleOrder K idx_cur → IsFaceCompatibleOrder K idx_end →
      ∃ c : TranspositionChain K idx_cur idx_end,
        ∀ (idx_s : TauCeti.SetLike.Face K ≃ Fin N),
          (∀ p ∈ invPairs idx_cur idx_end, p ∈ invPairs idx_s idx_end) →
          IsReducedTranspositionChain (idx_start := idx_s) c := by
  classical
  intro m; induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro idx_cur idx_end hcard hcur hend
    by_cases h_eq : idx_cur = idx_end
    · subst h_eq; exact ⟨TranspositionChain.refl idx_cur hcur, fun _ _ ↦ trivial⟩
    · let π : Equiv.Perm (Fin N) := idx_cur.symm.trans idx_end
      have hnot_mono : ¬ Monotone π := fun hm ↦ h_eq (Equiv.ext fun x ↦ by
        simpa [π] using (Equiv.congr_fun ((_root_.Equiv.Perm.monotone_iff π).mp hm)
          (idx_cur x)).symm)
      have hex_adj : ∃ k : ℕ, ∃ hk1 : k + 1 < N, π ⟨k + 1, hk1⟩ < π ⟨k, by omega⟩ := by
        by_contra hnone; push Not at hnone; apply hnot_mono; intro a b hab
        have hstep_le : ∀ j : ℕ, a.1 ≤ j → ∀ hj : j < N, π a ≤ π ⟨j, hj⟩ := fun j haj hj ↦ by
          induction j, haj using Nat.le_induction with
          | base => exact le_rfl
          | succ n _ ihn => exact (ihn (by omega)).trans (hnone n hj)
        exact hstep_le b.1 hab b.2
      rcases hex_adj with ⟨k, hk1, hπ_lt⟩
      let σ := idx_cur.symm ⟨k, by omega⟩; let τ := idx_cur.symm ⟨k + 1, hk1⟩
      have hne_στ : σ ≠ τ := fun h ↦ by simpa [σ, τ] using congrArg (fun x ↦ (idx_cur x : ℕ)) h
      have hadj_idx : (idx_cur σ : ℕ) + 1 = idx_cur τ := by simp [σ, τ]
      have hinv_στ : idx_end τ < idx_end σ := by simpa [π, σ, τ] using hπ_lt
      let idx_next := idx_cur.trans (Equiv.swap (idx_cur σ) (idx_cur τ))
      have hnext : IsFaceCompatibleOrder K idx_next := fun a b hab ↦
        fin_swap_adj_lt hadj_idx (hcur a b hab) fun ⟨ha, hb⟩ ↦
          not_lt_of_gt (hend a b hab) (idx_cur.injective ha ▸ idx_cur.injective hb ▸ hinv_στ)
      have hsub : invPairs idx_next idx_end ⊂ invPairs idx_cur idx_end := by
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨(σ, τ), mem_invPairs_iff.mpr ⟨Fin.lt_def.mpr (by omega), hinv_στ⟩, ?_⟩
          rw [mem_invPairs_iff]; simp only [idx_next, Equiv.trans_apply, Equiv.swap_apply_left,
            Equiv.swap_apply_right, not_and]
          exact fun hlt ↦ (not_lt_of_gt (Fin.lt_def.mpr (by omega)) hlt).elim
        · rintro ⟨a, b⟩ hab; rw [mem_invPairs_iff] at hab ⊢
          refine ⟨by_contra fun hle ↦ ?_, hab.2⟩
          rcases eq_or_lt_of_le (not_lt.mp hle) with heq | hlt_opp
          · exact lt_irrefl _ (idx_cur.injective heq.symm ▸ hab.2)
          · exact lt_asymm hab.1 (fin_swap_adj_lt hadj_idx hlt_opp fun ⟨hb, ha⟩ ↦
              lt_asymm hinv_στ (idx_cur.injective ha ▸ idx_cur.injective hb ▸ hab.2))
      obtain ⟨tail, htail⟩ :=
        ih _ (hcard ▸ Finset.card_lt_card hsub) idx_next idx_end rfl hnext hend
      exact ⟨TranspositionChain.step hcur hnext ⟨hne_στ, hadj_idx, rfl⟩ tail, fun idx_s hs ↦
        ⟨mem_invPairs_iff.mp
            (hs (σ, τ) (mem_invPairs_iff.mpr ⟨Fin.lt_def.mpr (by omega), hinv_στ⟩)),
          htail idx_s fun p hp ↦ hs p (hsub.subset hp)⟩⟩

/-- Existence of a reduced face-compatible transposition chain between any two face-compatible
indexings `idx_start` and `idx_end`. -/
theorem exists_reducedTranspositionChain
    {idx_start idx_end : TauCeti.SetLike.Face K ≃ Fin N}
    (hstart : IsFaceCompatibleOrder K idx_start) (hend : IsFaceCompatibleOrder K idx_end) :
    ∃ c : TranspositionChain K idx_start idx_end,
      IsReducedTranspositionChain (idx_start := idx_start) c := by
  obtain ⟨c, hc⟩ := exists_reducedTranspositionChain_aux _ idx_start idx_end rfl hstart hend
  exact ⟨c, hc idx_start fun _ h ↦ h⟩

end TranspositionChains

/-! ### 3. Coincidence Loci and Constancy of Simplex Order on Connected Subsets -/

section ConstantOrderStrata
variable {B V : Type*}

/-- Coincidence locus `I(σ, τ) = {p ∈ B | f σ p = f τ p}`. -/
def coincidenceLocus (f : Finset V → B → ℝ) (σ τ : Finset V) : Set B :=
  {p : B | f σ p = f τ p}

@[simp, grind =] lemma mem_coincidenceLocus_iff {f : Finset V → B → ℝ} {σ τ : Finset V} {p : B} :
    p ∈ coincidenceLocus f σ τ ↔ f σ p = f τ p := Iff.rfl

/-- Lemma 4.4 (`\label{lem:constantorder}`, preconnected form): if `IsContinuousFiltration K f`,
`Y ⊆ B` is preconnected, and every `coincidenceLocus f σ.1 τ.1 ∩ Y` is either `∅` or `Y`, then
`simplexOrder K (fun σ ↦ f σ y)` is constant on `Y`. -/
theorem simplexOrder_eq_on_of_isPreconnected [TopologicalSpace B]
    {K : PreAbstractSimplicialComplex V} {f : Finset V → B → ℝ}
    (hf : IsContinuousFiltration K f) {Y : Set B} (hY : IsPreconnected Y)
    (hcross : ∀ σ τ : TauCeti.SetLike.Face K,
      coincidenceLocus f σ.1 τ.1 ∩ Y = ∅ ∨ coincidenceLocus f σ.1 τ.1 ∩ Y = Y) :
    ∃ prec_Y : TauCeti.SetLike.Face K → TauCeti.SetLike.Face K → Prop,
      ∀ y ∈ Y, simplexOrder K (fun σ ↦ f σ y) = prec_Y := by
  by_cases hne : Y.Nonempty
  · obtain ⟨y₀, hy₀⟩ := hne
    refine ⟨simplexOrder K (fun σ ↦ f σ y₀), fun y hy ↦ funext fun σ ↦ funext fun τ ↦ propext ?_⟩
    rw [simplexOrder_iff, simplexOrder_iff]
    rcases hcross σ τ with hempty | huniv
    · have hneq : ∀ z ∈ Y, f σ.1 z ≠ f τ.1 z := fun z hz hfz ↦ by
        have hmem : z ∈ coincidenceLocus f σ.1 τ.1 ∩ Y := ⟨hfz, hz⟩
        rw [hempty] at hmem; exact hmem
      have hcont : ContinuousOn (fun z ↦ f σ.1 z - f τ.1 z) Y :=
        ((hf σ.1 σ.2).sub (hf τ.1 τ.2)).continuousOn
      have hsign : ∀ z₁ ∈ Y, ∀ z₂ ∈ Y, f σ.1 z₁ < f τ.1 z₁ → f σ.1 z₂ < f τ.1 z₂ :=
        fun z₁ hz₁ z₂ hz₂ hlt1 ↦ by_contra fun hnot ↦ by
          have := lt_of_le_of_ne (not_lt.mp hnot) (hneq z₂ hz₂).symm
          obtain ⟨z_mid, hz_midY, hz_mid⟩ := hY.intermediate_value hz₁ hz₂ hcont
            (⟨by linarith, by linarith⟩ :
              (0 : ℝ) ∈ Set.Icc (f σ.1 z₁ - f τ.1 z₁) (f σ.1 z₂ - f τ.1 z₂))
          exact hneq z_mid hz_midY (sub_eq_zero.mp hz_mid)
      exact ⟨hsign y hy y₀ hy₀, hsign y₀ hy₀ y hy⟩
    · have heq : ∀ z ∈ Y, f σ.1 z = f τ.1 z := fun z hz ↦ (huniv ▸ hz : z ∈ _ ∩ Y).1
      rw [heq y hy, heq y₀ hy₀]; simp only [lt_self_iff_false]
  · rw [Set.not_nonempty_iff_eq_empty] at hne; subst hne
    exact ⟨fun _ _ ↦ False, fun _ hy ↦ False.elim hy⟩

/-- Lemma 4.4 (`\label{lem:constantorder}`, path-connected form): if `IsContinuousFiltration K f`,
`Y ⊆ B` is path-connected, and every `coincidenceLocus f σ.1 τ.1 ∩ Y` is either `∅` or `Y`, then
`simplexOrder K (fun σ ↦ f σ y)` is constant on `Y`. -/
theorem simplexOrder_eq_on_of_isPathConnected [TopologicalSpace B]
    {K : PreAbstractSimplicialComplex V} {f : Finset V → B → ℝ}
    (hf : IsContinuousFiltration K f) {Y : Set B} (hY : IsPathConnected Y)
    (hcross : ∀ σ τ : TauCeti.SetLike.Face K,
      coincidenceLocus f σ.1 τ.1 ∩ Y = ∅ ∨ coincidenceLocus f σ.1 τ.1 ∩ Y = Y) :
    ∃ prec_Y : TauCeti.SetLike.Face K → TauCeti.SetLike.Face K → Prop,
      ∀ y ∈ Y, simplexOrder K (fun σ ↦ f σ y) = prec_Y :=
  simplexOrder_eq_on_of_isPreconnected hf hY.isConnected.isPreconnected hcross

end ConstantOrderStrata

end Papers.arxiv_2210_05124

end
