module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sylvain Guillemot, "Alternative
   polynomial-time algorithm for Bipartite Matching", arXiv:2211.00711,
   https://arxiv.org/abs/2211.00711. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2211_00711.RunningTime

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tightness of the `O(n²)` Iteration Bound (Proposition 4)

This module formalizes the tightness family `G'_n` (`2n + 1` vertices, `n² + 1` iterations)
from Proposition 4 (`\label{prop4}`, `main.tex:230-236`) of Sylvain Guillemot, *"Alternative
polynomial-time algorithm for Bipartite Matching"* (`arXiv:2211.00711`).

## Main definitions

* `Papers.«arxiv-2211.00711».TightVert` and `Papers.«arxiv-2211.00711».tightBipartiteGraph`:
  the bipartite graph `G_n` on `V₁ = {w₁, …, w_n}` and `V₂ = {v₂, …, v_n}` whose augmented
  graph `G'_n` has `2n + 1` vertices and `N_{G'_n}(v_i) = {w₁, …, w_{n - i + 1}}` (plus `v₀`
  for `i = 1`).
* `Papers.«arxiv-2211.00711».tightChoiceRule`: deterministic choice rule selecting the minimum
  vertex under the natural ordering `v₀ < v₁ < … < v_n < w₁ < … < w_n`.

## Main results

* `Papers.«arxiv-2211.00711».prop4_tight` (`\label{prop4}`, `main.tex:235`): for every `n ≥ 1`,
  `G'_n` has `2n + 1` vertices and Algorithm 1 executes for **exactly** `n² + 1` iterations
  (active at every step `s < n² + 1` and halted at step `n² + 1`).
* `Papers.«arxiv-2211.00711».prop4` (`\label{prop4}`, `main.tex:230-231`): combined statement of
  the `O(n²)` upper bound (`prop4_upper`) and the exact `n² + 1` tightness bound (`prop4_tight`).
-/

public section

namespace Papers.arxiv_2211_00711

section TightFamily

/-- Underlying vertex type `V₁ ⊔ V₂` of the bipartite graph `G_n` (`main.tex:235`), where
`Sum.inl j` represents `w_{j+1}` (`0 ≤ j < n`) and `Sum.inr i` represents `v_{i+2}`
(`0 ≤ i < n - 1`). -/
abbrev TightVert (n : ℕ) := Fin n ⊕ Fin (n - 1)

/-- The bipartite graph `G_n` whose augmented graph `G'_n` has `2n + 1` vertices and edges
`v_i w_j` for `i + j ≤ n + 1` (`main.tex:235`). -/
def tightBipartiteGraph (n : ℕ) : SimpleGraph (TightVert n) where
  Adj u v :=
    match u, v with
    | .inl j, .inr i => i.1 + j.1 + 2 ≤ n
    | .inr i, .inl j => i.1 + j.1 + 2 ≤ n
    | _, _ => False
  symm := ⟨fun u v h ↦ by cases u <;> cases v <;> exact h⟩
  loopless := ⟨fun u h ↦ by cases u <;> exact h⟩

@[simp]
theorem tightBipartiteGraph_adj_inl_inr (n : ℕ) (j : Fin n) (i : Fin (n - 1)) :
    (tightBipartiteGraph n).Adj (.inl j) (.inr i) ↔ i.1 + j.1 + 2 ≤ n := by
  rfl

@[simp]
theorem tightBipartiteGraph_adj_inr_inl (n : ℕ) (i : Fin (n - 1)) (j : Fin n) :
    (tightBipartiteGraph n).Adj (.inr i) (.inl j) ↔ i.1 + j.1 + 2 ≤ n := by
  rfl

@[simp]
theorem tightBipartiteGraph_adj_inl_inl (n : ℕ) (j₁ j₂ : Fin n) :
    ¬ (tightBipartiteGraph n).Adj (.inl j₁) (.inl j₂) := by
  intro h; exact h

@[simp]
theorem tightBipartiteGraph_adj_inr_inr (n : ℕ) (i₁ i₂ : Fin (n - 1)) :
    ¬ (tightBipartiteGraph n).Adj (.inr i₁) (.inr i₂) := by
  intro h; exact h

instance (n : ℕ) : DecidableRel (tightBipartiteGraph n).Adj := fun u v ↦
  match u, v with
  | .inl j₁, .inl j₂ => isFalse (tightBipartiteGraph_adj_inl_inl n j₁ j₂)
  | .inl j, .inr i =>
    decidable_of_iff (i.1 + j.1 + 2 ≤ n) (tightBipartiteGraph_adj_inl_inr n j i).symm
  | .inr i, .inl j =>
    decidable_of_iff (i.1 + j.1 + 2 ≤ n) (tightBipartiteGraph_adj_inr_inl n i j).symm
  | .inr i₁, .inr i₂ => isFalse (tightBipartiteGraph_adj_inr_inr n i₁ i₂)

/-- Left bipartition side `V₁ = {w₁, …, w_n}` of `tightBipartiteGraph n`. -/
def tightLeft (n : ℕ) : Set (TightVert n) :=
  Set.range Sum.inl

/-- Right bipartition side `V₂ = {v₂, …, v_n}` of `tightBipartiteGraph n`. -/
def tightRight (n : ℕ) : Set (TightVert n) :=
  Set.range Sum.inr

@[simp]
theorem mem_tightLeft_inl (n : ℕ) (j : Fin n) : Sum.inl j ∈ tightLeft n :=
  ⟨j, rfl⟩

@[simp]
theorem not_mem_tightLeft_inr (n : ℕ) (i : Fin (n - 1)) : Sum.inr i ∉ tightLeft n := by
  rintro ⟨j, h⟩; cases h

instance (n : ℕ) : DecidablePred (· ∈ tightLeft n) := fun u ↦
  match u with
  | .inl j => isTrue (mem_tightLeft_inl n j)
  | .inr i => isFalse (not_mem_tightLeft_inr n i)

/-- `tightBipartiteGraph n` is bipartite with bipartition `(tightLeft n, tightRight n)`. -/
theorem tightBipartiteGraph_isBipartiteWith (n : ℕ) :
    (tightBipartiteGraph n).IsBipartiteWith (tightLeft n) (tightRight n) where
  disjoint := by
    rw [Set.disjoint_left]
    rintro _ ⟨j, rfl⟩ ⟨i, h⟩
    cases h
  mem_of_adj u v h := by
    cases u <;> cases v
    · exact False.elim h
    · left; exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩
    · right; exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩
    · exact False.elim h

/-- For `n ≥ 1`, the augmented graph `G'_n` has exactly `2n + 1` vertices (`main.tex:235`). -/
theorem card_augVertex_tightVert {n : ℕ} (hn : 1 ≤ n) :
    Fintype.card (AugVertex (TightVert n)) = 2 * n + 1 := by
  rw [card_augVertex, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
  omega

/-- Canonical rank `v₀ ↦ 0`, `v₁ ↦ 1`, `v_{i+2} ↦ i + 2`, `w_{j+1} ↦ n + 1 + j` on `G'_n`. -/
def tightRank (n : ℕ) : AugVertex (TightVert n) → ℕ
  | .v₀ => 0
  | .v₁ => 1
  | .orig (.inr i) => i.1 + 2
  | .orig (.inl j) => n + 1 + j.1

/-- `tightRank n` is injective on `AugVertex (TightVert n)`. -/
theorem tightRank_injective (n : ℕ) : Function.Injective (tightRank n) := by
  intro x y h
  cases x with
  | v₀ =>
    cases y with
    | v₀ => rfl
    | v₁ => simp [tightRank] at h
    | orig u => cases u <;> simp [tightRank] at h; omega
  | v₁ =>
    cases y with
    | v₀ => simp [tightRank] at h
    | v₁ => rfl
    | orig u =>
      cases u with
      | inr _ => simp [tightRank] at h
      | inl _ => simp [tightRank] at h; omega
  | orig u =>
    cases u with
    | inr i =>
      cases y with
      | v₀ => simp [tightRank] at h
      | v₁ => simp [tightRank] at h
      | orig v =>
        cases v with
        | inr i' =>
          simp only [tightRank] at h
          exact congrArg (fun k ↦ AugVertex.orig (Sum.inr k)) (Fin.ext (by omega))
        | inl j => simp only [tightRank] at h; omega
    | inl j =>
      cases y with
      | v₀ => simp [tightRank] at h
      | v₁ => simp [tightRank] at h; omega
      | orig v =>
        cases v with
        | inr i => simp only [tightRank] at h; omega
        | inl j' =>
          simp only [tightRank] at h
          exact congrArg (fun k ↦ AugVertex.orig (Sum.inl k)) (Fin.ext (by omega))

/-- Deterministic choice rule on `G'_n` picking the element of `Z` minimizing `tightRank n`. -/
noncomputable def tightChoiceRule (n : ℕ) : ChoiceRule (AugVertex (TightVert n)) where
  choose S hS := (S.exists_min_image (tightRank n) hS).choose
  choose_mem S hS := (S.exists_min_image (tightRank n) hS).choose_spec.1

/-- If `z ∈ S` minimizes `tightRank n` on `S`, then `tightChoiceRule n` picks `z`. -/
private theorem tightChoiceRule_eq {n : ℕ} {S : Finset (AugVertex (TightVert n))}
    (hS : S.Nonempty) {z : AugVertex (TightVert n)} (hzS : z ∈ S)
    (hmin : ∀ u ∈ S, tightRank n z ≤ tightRank n u) :
    (tightChoiceRule n).choose S hS = z := by
  have hspec := (S.exists_min_image (tightRank n) hS).choose_spec
  exact tightRank_injective n (le_antisymm (hspec.2 z hzS) (hmin _ hspec.1))

/-- Proof-free helper constructor for vertex `v_i` (`0 ≤ i ≤ n`) of `G'_n`. -/
private def tv (n i : ℕ) : AugVertex (TightVert n) :=
  if hi : i ≤ n then
    match i with
    | 0 => .v₀
    | 1 => .v₁
    | k + 2 => .orig (.inr ⟨k, by omega⟩)
  else .v₀

/-- Proof-free helper constructor for vertex `w_j` (`1 ≤ j ≤ n`) of `G'_n`. -/
private def tw (n j : ℕ) : AugVertex (TightVert n) :=
  if hj : 1 ≤ j ∧ j ≤ n then
    .orig (.inl ⟨j - 1, by omega⟩)
  else .v₀

private theorem tv_zero (n : ℕ) : tv n 0 = .v₀ := by
  simp [tv]

private theorem tv_one {n : ℕ} (hn : 1 ≤ n) : tv n 1 = .v₁ := by
  simp [tv, hn]

private theorem tightRank_tv {n i : ℕ} (hi : i ≤ n) : tightRank n (tv n i) = i := by
  unfold tv
  simp only [hi, ↓reduceDIte]
  cases i with
  | zero => rfl
  | succ k => cases k with | zero => rfl | succ m => simp [tightRank]

private theorem tightRank_tw {n j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n) :
    tightRank n (tw n j) = n + j := by
  unfold tw
  split_ifs with h
  · simp only [tightRank]; omega
  · omega

private theorem tv_ne_tw {n i j : ℕ} (hi : i ≤ n) (hj1 : 1 ≤ j) (hjn : j ≤ n) :
    tv n i ≠ tw n j := by
  intro h
  have := congrArg (tightRank n) h
  rw [tightRank_tv hi, tightRank_tw hj1 hjn] at this
  omega

private theorem tv_inj {n i₁ i₂ : ℕ} (h₁ : i₁ ≤ n) (h₂ : i₂ ≤ n)
    (heq : tv n i₁ = tv n i₂) : i₁ = i₂ := by
  have := congrArg (tightRank n) heq
  rwa [tightRank_tv h₁, tightRank_tv h₂] at this

private theorem tw_inj {n j₁ j₂ : ℕ} (h₁a : 1 ≤ j₁) (h₁b : j₁ ≤ n)
    (h₂a : 1 ≤ j₂) (h₂b : j₂ ≤ n) (heq : tw n j₁ = tw n j₂) : j₁ = j₂ := by
  have := congrArg (tightRank n) heq
  rw [tightRank_tw h₁a h₁b, tightRank_tw h₂a h₂b] at this
  omega

/-- Every vertex of `G'_n` (`n ≥ 1`) is `tv n i` (`0 ≤ i ≤ n`) or `tw n j` (`1 ≤ j ≤ n`). -/
private theorem augVertex_cases {n : ℕ} (hn : 1 ≤ n) (u : AugVertex (TightVert n)) :
    (∃ i ≤ n, u = tv n i) ∨ (∃ j, 1 ≤ j ∧ j ≤ n ∧ u = tw n j) := by
  cases u with
  | v₀ => exact Or.inl ⟨0, Nat.zero_le n, (tv_zero n).symm⟩
  | v₁ => exact Or.inl ⟨1, hn, (tv_one hn).symm⟩
  | orig x =>
    cases x with
    | inl j =>
      refine Or.inr ⟨j.1 + 1, by omega, by omega, ?_⟩
      have h : 1 ≤ j.1 + 1 ∧ j.1 + 1 ≤ n := ⟨by omega, by omega⟩
      unfold tw; simp [h]
    | inr i =>
      refine Or.inl ⟨i.1 + 2, by omega, ?_⟩
      have h : i.1 + 2 ≤ n := by omega
      unfold tv; simp [h]

/-- Adjacency of `tv n i` and `tw n j` in `G'_n` (`1 ≤ i ≤ n`, `1 ≤ j ≤ n`). -/
private theorem tight_adj_tv_tw {n i j : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n)
    (hj1 : 1 ≤ j) (hjn : j ≤ n) :
    (augGraph (tightBipartiteGraph n) (tightLeft n)).Adj (tv n i) (tw n j) ↔
      i + j ≤ n + 1 := by
  unfold tv tw
  split_ifs <;> try omega
  cases i with
  | zero => omega
  | succ k =>
    cases k with
    | zero =>
      simp only [augGraph_adj_v₁_orig, mem_tightLeft_inl, true_iff]
      omega
    | succ m =>
      simp only [augGraph_adj_orig_orig, tightBipartiteGraph_adj_inr_inl]
      omega

/-- Neighbor classification of `tv n i` (`1 ≤ i ≤ n`) in `G'_n`. -/
private theorem tight_adj_tv_iff {n i : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n)
    (u : AugVertex (TightVert n)) :
    (augGraph (tightBipartiteGraph n) (tightLeft n)).Adj u (tv n i) ↔
      (i = 1 ∧ u = .v₀) ∨
      ∃ j, 1 ≤ j ∧ j ≤ n ∧ i + j ≤ n + 1 ∧ u = tw n j := by
  rcases augVertex_cases (by omega : 1 ≤ n) u with ⟨i', hi', rfl⟩ | ⟨j, hj1, hjn, rfl⟩
  · constructor
    · intro hadj
      unfold tv at hadj
      simp only [hin, hi', ↓reduceDIte] at hadj
      cases i with
      | zero => omega
      | succ k =>
        cases k with
        | zero =>
          cases i' with
          | zero => exact Or.inl ⟨rfl, tv_zero n⟩
          | succ k' =>
            cases k' with
            | zero => exact False.elim ((augGraph _ _).loopless.irrefl _ hadj)
            | succ m' =>
              exact False.elim (not_mem_tightLeft_inr n _ ((augGraph_adj_orig_v₁ _ _ _).mp hadj))
        | succ m =>
          cases i' with
          | zero => exact False.elim (augGraph_adj_v₀_orig _ _ _ hadj)
          | succ k' =>
            cases k' with
            | zero =>
              exact False.elim (not_mem_tightLeft_inr n _ ((augGraph_adj_v₁_orig _ _ _).mp hadj))
            | succ m' =>
              exact False.elim (tightBipartiteGraph_adj_inr_inr n _ _
                ((augGraph_adj_orig_orig _ _ _ _).mp hadj))
    · rintro (⟨rfl, h0⟩ | ⟨j, hj1, hjn, _, hcontr⟩)
      · rw [h0, tv_one hin]; exact augGraph_adj_v₀_v₁ _ _
      · exact False.elim (tv_ne_tw hi' hj1 hjn hcontr)
  · constructor
    · intro hadj
      exact Or.inr ⟨j, hj1, hjn, (tight_adj_tv_tw hi1 hin hj1 hjn).mp hadj.symm, rfl⟩
    · rintro (⟨_, hcontr⟩ | ⟨j', hj1', hjn', hsum, heq⟩)
      · exact False.elim (tv_ne_tw (Nat.zero_le n) hj1 hjn (tv_zero n ▸ hcontr.symm))
      · have hjj : j = j' := tw_inj hj1 hjn hj1' hjn' heq
        subst hjj
        exact ((tight_adj_tv_tw hi1 hin hj1 hjn).mpr hsum).symm

/-- Neighbor classification of `tw n j` (`1 ≤ j ≤ n`) in `G'_n`. -/
private theorem tight_adj_tw_iff {n j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n)
    (u : AugVertex (TightVert n)) :
    (augGraph (tightBipartiteGraph n) (tightLeft n)).Adj u (tw n j) ↔
      ∃ i, 1 ≤ i ∧ i ≤ n ∧ i + j ≤ n + 1 ∧ u = tv n i := by
  rcases augVertex_cases (by omega : 1 ≤ n) u with ⟨i, hin, rfl⟩ | ⟨j', hj1', hjn', rfl⟩
  · constructor
    · intro hadj
      cases i with
      | zero =>
        rw [tv_zero] at hadj
        unfold tw at hadj
        split_ifs at hadj <;> try omega
        exact False.elim (augGraph_adj_v₀_orig _ _ _ hadj)
      | succ k =>
        exact ⟨k + 1, by omega, hin, (tight_adj_tv_tw (by omega) hin hj1 hjn).mp hadj, rfl⟩
    · rintro ⟨i', hi1', hin', hsum, heq⟩
      have hii : i = i' := tv_inj hin hin' heq
      subst hii
      exact (tight_adj_tv_tw hi1' hin hj1 hjn).mpr hsum
  · constructor
    · intro hadj
      unfold tw at hadj
      split_ifs at hadj <;> try omega
      exact False.elim (tightBipartiteGraph_adj_inl_inl n _ _
        ((augGraph_adj_orig_orig _ _ _ _).mp hadj))
    · rintro ⟨i, _, hin, _, hcontr⟩
      exact False.elim (tv_ne_tw hin hj1' hjn' hcontr.symm)

/-- The alternating prefix stack of length `L` on `G'_n`:
`L = 1 ↦ [v₀]`, `L = 2 ↦ [v₁, v₀]`, `L = 3 ↦ [w₁, v₁, v₀]`, `L = 4 ↦ [v₂, w₁, v₁, v₀]`, etc. -/
private def altPrefix (n : ℕ) : ℕ → List (AugVertex (TightVert n))
  | 0 => []
  | 1 => [.v₀]
  | L + 2 =>
    if L % 2 = 0 then
      tv n (L / 2 + 1) :: altPrefix n (L + 1)
    else
      tw n ((L + 1) / 2) :: altPrefix n (L + 1)

private theorem altPrefix_length (n L : ℕ) : (altPrefix n L).length = L := by
  induction L with
  | zero => rfl
  | succ k ih =>
    cases k with
    | zero => rfl
    | succ m => unfold altPrefix; split <;> simp [ih]

private theorem altPrefix_cons_even {n L : ℕ} (hL2 : 2 ≤ L) (hLev : L % 2 = 0) :
    altPrefix n L = tv n (L / 2) :: altPrefix n (L - 1) := by
  cases L with
  | zero => omega
  | succ m =>
    cases m with
    | zero => omega
    | succ p =>
      have hp : p % 2 = 0 := by omega
      have h1 : p / 2 + 1 = (p + 2) / 2 := by omega
      have h2 : p + 1 = p + 2 - 1 := by omega
      change (if p % 2 = 0 then tv n (p / 2 + 1) :: altPrefix n (p + 1)
        else tw n ((p + 1) / 2) :: altPrefix n (p + 1)) = _
      simp only [hp, ↓reduceIte]
      exact congrArg₂ List.cons (congrArg (tv n) h1) (congrArg (altPrefix n) h2)

private theorem altPrefix_cons_odd {n L : ℕ} (hL2 : 2 ≤ L) (hLod : L % 2 ≠ 0) :
    altPrefix n L = tw n ((L - 1) / 2) :: altPrefix n (L - 1) := by
  cases L with
  | zero => omega
  | succ m =>
    cases m with
    | zero => omega
    | succ p =>
      have hp : ¬ p % 2 = 0 := by omega
      have h1 : (p + 1) / 2 = (p + 2 - 1) / 2 := by omega
      have h2 : p + 1 = p + 2 - 1 := by omega
      change (if p % 2 = 0 then tv n (p / 2 + 1) :: altPrefix n (p + 1)
        else tw n ((p + 1) / 2) :: altPrefix n (p + 1)) = _
      simp only [hp, ↓reduceIte]
      exact congrArg₂ List.cons (congrArg (tw n) h1) (congrArg (altPrefix n) h2)

private theorem altPrefix_ne_nil {n L : ℕ} (hL1 : 1 ≤ L) :
    ∃ a l, altPrefix n L = a :: l := by
  cases h : altPrefix n L with
  | nil =>
    have := altPrefix_length n L
    rw [h] at this; simp at this; omega
  | cons a l => exact ⟨a, l, rfl⟩

/-- Exact membership in `altPrefix n L`: contains `v_0`, `v_i` for `1 ≤ i ≤ L / 2`, and `w_j`
for `1 ≤ j ≤ (L - 1) / 2`. -/
private theorem mem_altPrefix_tv {n L i : ℕ} (hL1 : 1 ≤ L) (hL : L / 2 ≤ n) (hi : i ≤ n) :
    tv n i ∈ altPrefix n L ↔ i ≤ L / 2 := by
  induction L with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      simp only [altPrefix, List.mem_singleton]
      constructor
      · intro h; have : i = 0 := tv_inj hi (Nat.zero_le n) (h.trans (tv_zero n).symm); omega
      · intro h
        have hi0 : i = 0 := by omega
        rw [hi0, tv_zero]
    | succ m =>
      unfold altPrefix
      by_cases hm : m % 2 = 0
      · simp only [hm, ↓reduceIte, List.mem_cons]
        rw [ih (by omega) (by omega)]
        constructor
        · rintro (heq | hle)
          · have : i = m / 2 + 1 := tv_inj hi (by omega) heq; omega
          · omega
        · intro hle
          by_cases heq : i = m / 2 + 1
          · left; rw [heq]
          · right; omega
      · simp only [hm, ↓reduceIte, List.mem_cons]
        rw [ih (by omega) (by omega)]
        constructor
        · rintro (heq | hle)
          · exact False.elim (tv_ne_tw hi (by omega) (by omega) heq)
          · omega
        · intro hle; right; omega

private theorem mem_altPrefix_tw {n L j : ℕ} (hL1 : 1 ≤ L) (hL : L / 2 ≤ n)
    (hj1 : 1 ≤ j) (hjn : j ≤ n) :
    tw n j ∈ altPrefix n L ↔ j ≤ (L - 1) / 2 := by
  induction L with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      simp only [altPrefix, List.mem_singleton]
      constructor
      · intro h; exact False.elim (tv_ne_tw (Nat.zero_le n) hj1 hjn (tv_zero n ▸ h.symm))
      · intro h; omega
    | succ m =>
      unfold altPrefix
      by_cases hm : m % 2 = 0
      · simp only [hm, ↓reduceIte, List.mem_cons]
        rw [ih (by omega) (by omega)]
        constructor
        · rintro (heq | hle)
          · exact False.elim (tv_ne_tw (by omega) hj1 hjn heq.symm)
          · omega
        · intro hle; right; omega
      · simp only [hm, ↓reduceIte, List.mem_cons]
        rw [ih (by omega) (by omega)]
        constructor
        · rintro (heq | hle)
          · have : j = (m + 1) / 2 := tw_inj hj1 hjn (by omega) (by omega) heq; omega
          · omega
        · intro hle
          by_cases heq : j = (m + 1) / 2
          · left; rw [heq]
          · right; omega

/-- Helper: once `revP.length < 2` on `G'_n`, all subsequent steps stay halted. -/
private theorem tight_halted_mono {n s t : ℕ} (hst : s ≤ t)
    (hdone : (algoTrace (augGraph (tightBipartiteGraph n) (tightLeft n)) .v₀ .v₁
      (tightChoiceRule n) s).revP.length < 2) :
    (algoTrace (augGraph (tightBipartiteGraph n) (tightLeft n)) .v₀ .v₁
      (tightChoiceRule n) t).revP.length < 2 := by
  induction hst with
  | refl => exact hdone
  | @step m _ ih =>
    rw [Nat.succ_eq_add_one, algoTrace_succ]
    rcases algoStepWithEvent_cases (G' := augGraph (tightBipartiteGraph n) (tightLeft n))
      (tightChoiceRule n) (algoTrace (augGraph (tightBipartiteGraph n) (tightLeft n)) .v₀ .v₁
        (tightChoiceRule n) m) with
      ⟨_, hstep⟩ | ⟨_, _, _, hP, _, _⟩ | ⟨_, _, _, hP, _, _⟩
    · rw [hstep]; exact ih
    · rw [hP] at ih; simp at ih
    · rw [hP] at ih; simp at ih

/-- Helper: transition equation for a `DEL` step on `G'_n`. -/
private theorem step_del {n s : ℕ} {vk vkm1 : AugVertex (TightVert n)}
    {rest : List (AugVertex (TightVert n))}
    (hP : (algoTrace (augGraph (tightBipartiteGraph n) (tightLeft n)) .v₀ .v₁
      (tightChoiceRule n) s).revP = vk :: vkm1 :: rest)
    (hZ : ¬ (candSet (augGraph (tightBipartiteGraph n) (tightLeft n))
      (algoTrace (augGraph (tightBipartiteGraph n) (tightLeft n)) .v₀ .v₁
        (tightChoiceRule n) s) vk).Nonempty) :
    algoTrace (augGraph (tightBipartiteGraph n) (tightLeft n)) .v₀ .v₁
        (tightChoiceRule n) (s + 1) =
      AlgoState.mk rest
        (algoTrace (augGraph (tightBipartiteGraph n) (tightLeft n)) .v₀ .v₁
          (tightChoiceRule n) s).R
        (Function.update (Function.update
          (algoTrace (augGraph (tightBipartiteGraph n) (tightLeft n)) .v₀ .v₁
            (tightChoiceRule n) s).σ vkm1 (some vk)) vk none)
        (Function.update (Function.update
          (algoTrace (augGraph (tightBipartiteGraph n) (tightLeft n)) .v₀ .v₁
            (tightChoiceRule n) s).τ vk (some vkm1)) vkm1 none) := by
  set G' := augGraph (tightBipartiteGraph n) (tightLeft n)
  set st := algoTrace G' .v₀ .v₁ (tightChoiceRule n) s
  rw [algoTrace_succ]
  rcases algoStepWithEvent_cases (G' := G') (tightChoiceRule n) st with
    ⟨hlt, _⟩ | ⟨vk', vkm1', rest', hP', _, hstep⟩ | ⟨vk', _, _, hP', hZ', _⟩
  · rw [hP] at hlt; simp at hlt
  · rw [hP] at hP'
    obtain ⟨rfl, rfl, rfl⟩ : vk' = vk ∧ vkm1' = vkm1 ∧ rest' = rest := by simpa using hP'.symm
    rw [hstep]
  · rw [hP] at hP'; cases (List.cons.inj hP').1; exact False.elim (hZ hZ')

/-- Helper: transition equation for an `insSingle` step on `G'_n`. -/
private theorem step_insSingle {n s : ℕ} {vk vkm1 z : AugVertex (TightVert n)}
    {rest : List (AugVertex (TightVert n))}
    (hP : (algoTrace (augGraph (tightBipartiteGraph n) (tightLeft n)) .v₀ .v₁
      (tightChoiceRule n) s).revP = vk :: vkm1 :: rest)
    (hZ : (candSet (augGraph (tightBipartiteGraph n) (tightLeft n))
      (algoTrace (augGraph (tightBipartiteGraph n) (tightLeft n)) .v₀ .v₁
        (tightChoiceRule n) s) vk).Nonempty)
    (hch : (tightChoiceRule n).choose _ hZ = z)
    (hτ : (algoTrace (augGraph (tightBipartiteGraph n) (tightLeft n)) .v₀ .v₁
      (tightChoiceRule n) s).τ z = none) :
    algoTrace (augGraph (tightBipartiteGraph n) (tightLeft n)) .v₀ .v₁
        (tightChoiceRule n) (s + 1) =
      AlgoState.mk
        (z :: (algoTrace (augGraph (tightBipartiteGraph n) (tightLeft n)) .v₀ .v₁
          (tightChoiceRule n) s).revP)
        (insert z (algoTrace (augGraph (tightBipartiteGraph n) (tightLeft n)) .v₀ .v₁
          (tightChoiceRule n) s).R)
        (algoTrace (augGraph (tightBipartiteGraph n) (tightLeft n)) .v₀ .v₁
          (tightChoiceRule n) s).σ
        (algoTrace (augGraph (tightBipartiteGraph n) (tightLeft n)) .v₀ .v₁
          (tightChoiceRule n) s).τ := by
  set G' := augGraph (tightBipartiteGraph n) (tightLeft n)
  set st := algoTrace G' .v₀ .v₁ (tightChoiceRule n) s
  rw [algoTrace_succ]
  rcases algoStepWithEvent_cases (G' := G') (tightChoiceRule n) st with
    ⟨hlt, _⟩ | ⟨vk', _, _, hP', hZ', _⟩ |
      ⟨vk', _, _, hP', hZ', ⟨_, hstep⟩ | ⟨w', hτ', _⟩⟩
  · rw [hP] at hlt; simp at hlt
  · rw [hP] at hP'; cases (List.cons.inj hP').1; exact False.elim (hZ' hZ)
  · rw [hP] at hP'; cases (List.cons.inj hP').1; rw [hstep, hch]
  · rw [hP] at hP'; cases (List.cons.inj hP').1; rw [hch, hτ] at hτ'; cases hτ'

/-- Helper: transition equation for an `insPair` step on `G'_n`. -/
private theorem step_insPair {n s : ℕ} {vk vkm1 z w : AugVertex (TightVert n)}
    {rest : List (AugVertex (TightVert n))}
    (hP : (algoTrace (augGraph (tightBipartiteGraph n) (tightLeft n)) .v₀ .v₁
      (tightChoiceRule n) s).revP = vk :: vkm1 :: rest)
    (hZ : (candSet (augGraph (tightBipartiteGraph n) (tightLeft n))
      (algoTrace (augGraph (tightBipartiteGraph n) (tightLeft n)) .v₀ .v₁
        (tightChoiceRule n) s) vk).Nonempty)
    (hch : (tightChoiceRule n).choose _ hZ = z)
    (hτ : (algoTrace (augGraph (tightBipartiteGraph n) (tightLeft n)) .v₀ .v₁
      (tightChoiceRule n) s).τ z = some w) :
    algoTrace (augGraph (tightBipartiteGraph n) (tightLeft n)) .v₀ .v₁
        (tightChoiceRule n) (s + 1) =
      AlgoState.mk
        (w :: z :: (algoTrace (augGraph (tightBipartiteGraph n) (tightLeft n)) .v₀ .v₁
          (tightChoiceRule n) s).revP)
        (insert z (algoTrace (augGraph (tightBipartiteGraph n) (tightLeft n)) .v₀ .v₁
          (tightChoiceRule n) s).R)
        (algoTrace (augGraph (tightBipartiteGraph n) (tightLeft n)) .v₀ .v₁
          (tightChoiceRule n) s).σ
        (algoTrace (augGraph (tightBipartiteGraph n) (tightLeft n)) .v₀ .v₁
          (tightChoiceRule n) s).τ := by
  set G' := augGraph (tightBipartiteGraph n) (tightLeft n)
  set st := algoTrace G' .v₀ .v₁ (tightChoiceRule n) s
  rw [algoTrace_succ]
  rcases algoStepWithEvent_cases (G' := G') (tightChoiceRule n) st with
    ⟨hlt, _⟩ | ⟨vk', _, _, hP', hZ', _⟩ |
      ⟨vk', _, _, hP', hZ', ⟨hτ', _⟩ | ⟨w', hτ', hstep⟩⟩
  · rw [hP] at hlt; simp at hlt
  · rw [hP] at hP'; cases (List.cons.inj hP').1; exact False.elim (hZ' hZ)
  · rw [hP] at hP'; cases (List.cons.inj hP').1; rw [hch, hτ] at hτ'; cases hτ'
  · rw [hP] at hP'; cases (List.cons.inj hP').1
    rw [hch] at hτ' hstep
    have hw' : w' = w := Option.some.inj (hτ'.symm.trans hτ)
    rw [hstep, hw']

/-- Helper: descent phase of `G'_n` (`0 ≤ d ≤ n`): after `d` steps, `revP = altPrefix n (d + 2)`
and `σ = τ = none` everywhere. -/
private theorem tight_descent {n : ℕ} (hn : 1 ≤ n) :
    ∀ d ≤ n,
      let st := algoTrace (augGraph (tightBipartiteGraph n) (tightLeft n)) .v₀ .v₁
        (tightChoiceRule n) d
      st.revP = altPrefix n (d + 2) ∧ (∀ u, st.σ u = none) ∧ (∀ u, st.τ u = none) := by
  intro d
  induction d with
  | zero =>
    intro _
    exact ⟨by simp [altPrefix, tv_one hn], fun u ↦ by simp, fun u ↦ by simp⟩
  | succ d ih =>
    intro hd
    obtain ⟨hP, hσ, hτ⟩ := ih (by omega)
    set G' := augGraph (tightBipartiteGraph n) (tightLeft n)
    set st := algoTrace G' .v₀ .v₁ (tightChoiceRule n) d
    obtain ⟨vkm1, rest, hrest⟩ := altPrefix_ne_nil (n := n) (L := d + 1) (by omega)
    by_cases hpar : d % 2 = 0
    · set a := d / 2 + 1
      have ha1 : 1 ≤ a := by omega
      have han : a ≤ n := by omega
      have hPcons : st.revP = tv n a :: vkm1 :: rest := by
        rw [hP, altPrefix_cons_even (by omega) (by omega)]
        have h1 : (d + 2) / 2 = a := by omega
        have h2 : d + 2 - 1 = d + 1 := by omega
        rw [h1, h2, hrest]
      have hcand : ∀ u, u ∈ candSet G' st (tv n a) ↔
          ∃ j, 1 ≤ j ∧ j ≤ n ∧ a ≤ j ∧ a + j ≤ n + 1 ∧ u = tw n j := by
        intro u
        rw [mem_candSet, tight_adj_tv_iff ha1 han, hσ u, hP]
        constructor
        · rintro ⟨hnotP, (⟨_, rfl⟩ | ⟨j, hj1, hjn, hsum, rfl⟩), _⟩
          · exact False.elim (hnotP (tv_zero n ▸
              (mem_altPrefix_tv (by omega) (by omega) (Nat.zero_le n)).mpr (by omega)))
          · have hgt : ¬ j ≤ (d + 1) / 2 := fun hle ↦
              hnotP ((mem_altPrefix_tw (by omega) (by omega) hj1 hjn).mpr (by omega))
            exact ⟨j, hj1, hjn, by omega, hsum, rfl⟩
        · rintro ⟨j, hj1, hjn, hge, hsum, rfl⟩
          exact ⟨by rw [mem_altPrefix_tw (by omega) (by omega) hj1 hjn]; omega,
            Or.inr ⟨j, hj1, hjn, hsum, rfl⟩, rfl⟩
      have hz_mem : tw n a ∈ candSet G' st (tv n a) :=
        (hcand _).mpr ⟨a, ha1, han, le_rfl, by omega, rfl⟩
      have hZne : (candSet G' st (tv n a)).Nonempty := ⟨_, hz_mem⟩
      have hch : (tightChoiceRule n).choose _ hZne = tw n a :=
        tightChoiceRule_eq hZne hz_mem fun u hu ↦ by
          obtain ⟨j, hj1, hjn, hge, _, rfl⟩ := (hcand u).mp hu
          rw [tightRank_tw ha1 han, tightRank_tw hj1 hjn]; omega
      have hst1 := step_insSingle hPcons hZne hch (hτ _)
      refine ⟨?_, fun u ↦ by rw [hst1]; exact hσ u, fun u ↦ by rw [hst1]; exact hτ u⟩
      rw [hst1]; dsimp only; rw [hP]
      symm
      rw [altPrefix_cons_odd (by omega) (by omega)]
      have h1 : (d + 1 + 2 - 1) / 2 = a := by omega
      have h2 : d + 1 + 2 - 1 = d + 2 := by omega
      rw [h1, h2]
    · set b := (d + 1) / 2
      have hb1 : 1 ≤ b := by omega
      have hbn : b ≤ n := by omega
      have hPcons : st.revP = tw n b :: vkm1 :: rest := by
        rw [hP, altPrefix_cons_odd (by omega) (by omega)]
        have h1 : (d + 2 - 1) / 2 = b := by omega
        have h2 : d + 2 - 1 = d + 1 := by omega
        rw [h1, h2, hrest]
      have hcand : ∀ u, u ∈ candSet G' st (tw n b) ↔
          ∃ i, 1 ≤ i ∧ i ≤ n ∧ b + 1 ≤ i ∧ i + b ≤ n + 1 ∧ u = tv n i := by
        intro u
        rw [mem_candSet, tight_adj_tw_iff hb1 hbn, hσ u, hP]
        constructor
        · rintro ⟨hnotP, ⟨i, hi1, hin, hsum, rfl⟩, _⟩
          have hgt : ¬ i ≤ (d + 2) / 2 := fun hle ↦
            hnotP ((mem_altPrefix_tv (by omega) (by omega) hin).mpr hle)
          exact ⟨i, hi1, hin, by omega, hsum, rfl⟩
        · rintro ⟨i, hi1, hin, hge, hsum, rfl⟩
          exact ⟨by rw [mem_altPrefix_tv (by omega) (by omega) hin]; omega,
            ⟨i, hi1, hin, hsum, rfl⟩, rfl⟩
      have hz_mem : tv n (b + 1) ∈ candSet G' st (tw n b) :=
        (hcand _).mpr ⟨b + 1, by omega, by omega, le_rfl, by omega, rfl⟩
      have hZne : (candSet G' st (tw n b)).Nonempty := ⟨_, hz_mem⟩
      have hch : (tightChoiceRule n).choose _ hZne = tv n (b + 1) :=
        tightChoiceRule_eq hZne hz_mem fun u hu ↦ by
          obtain ⟨i, hi1, hin, hge, _, rfl⟩ := (hcand u).mp hu
          rw [tightRank_tv (by omega), tightRank_tv hin]; omega
      have hst1 := step_insSingle hPcons hZne hch (hτ _)
      refine ⟨?_, fun u ↦ by rw [hst1]; exact hσ u, fun u ↦ by rw [hst1]; exact hτ u⟩
      rw [hst1]; dsimp only; rw [hP]
      symm
      rw [altPrefix_cons_even (by omega) (by omega)]
      have h1 : (d + 1 + 2) / 2 = b + 1 := by omega
      have h2 : d + 1 + 2 - 1 = d + 2 := by omega
      rw [h1, h2]

/-- Phase state invariant at the end of ascent phase `r` (`0 ≤ r ≤ n - 1`, `L = n - r`):
`revP = altPrefix n L`, and on the `r + 1` matched antidiagonal pairs `{v_i, w_{n+1-i}}`,
`r` of them point into the next side to be flipped and the boundary pair points away. -/
private def AscentState (n r : ℕ) (st : AlgoState (AugVertex (TightVert n))) : Prop :=
  let L := n - r
  let a := L / 2
  let b := (L - 1) / 2
  st.revP = altPrefix n L ∧
  (∀ i ≤ n,
    if L % 2 = 0 then
      (if a < i ∧ i < n - b then
        st.σ (tv n i) = some (tw n (n + 1 - i)) ∧ st.τ (tv n i) = none
      else if i = n - b then
        st.σ (tv n i) = none ∧ st.τ (tv n i) = some (tw n (b + 1))
      else st.σ (tv n i) = none ∧ st.τ (tv n i) = none)
    else
      (if a + 1 < i ∧ i ≤ n - b then
        st.σ (tv n i) = none ∧ st.τ (tv n i) = some (tw n (n + 1 - i))
      else if i = a + 1 then
        st.σ (tv n i) = some (tw n (n - a)) ∧ st.τ (tv n i) = none
      else st.σ (tv n i) = none ∧ st.τ (tv n i) = none)) ∧
  (∀ j, 1 ≤ j → j ≤ n →
    if L % 2 = 0 then
      (if b + 1 < j ∧ j ≤ n - a then
        st.σ (tw n j) = none ∧ st.τ (tw n j) = some (tv n (n + 1 - j))
      else if j = b + 1 then
        st.σ (tw n j) = some (tv n (n - b)) ∧ st.τ (tw n j) = none
      else st.σ (tw n j) = none ∧ st.τ (tw n j) = none)
    else
      (if b < j ∧ j < n - a then
        st.σ (tw n j) = some (tv n (n + 1 - j)) ∧ st.τ (tw n j) = none
      else if j = n - a then
        st.σ (tw n j) = none ∧ st.τ (tw n j) = some (tv n (a + 1))
      else st.σ (tw n j) = none ∧ st.τ (tw n j) = none))

/-- Base of the ascent phase (`r = 0`, step `n + 1`): one deletion from the bottom of the descent
establishes `AscentState n 0`. -/
private theorem tight_ascent_base {n : ℕ} (hn : 1 ≤ n) :
    AscentState n 0
      (algoTrace (augGraph (tightBipartiteGraph n) (tightLeft n)) .v₀ .v₁
        (tightChoiceRule n) (n + 1)) := by
  obtain ⟨hP, hσ, hτ⟩ := tight_descent hn n le_rfl
  set G' := augGraph (tightBipartiteGraph n) (tightLeft n)
  set st := algoTrace G' .v₀ .v₁ (tightChoiceRule n) n
  have hL_eq : n - 0 = n := Nat.sub_zero n
  by_cases hpar : n % 2 = 0
  · set a := n / 2
    have hP' : st.revP = tv n (a + 1) :: tw n a :: altPrefix n n := by
      rw [hP, altPrefix_cons_even (by omega) (by omega),
        altPrefix_cons_odd (by omega) (by omega)]
      have h1 : (n + 2) / 2 = a + 1 := by omega
      have h2 : (n + 2 - 1 - 1) / 2 = a := by omega
      have h3 : n + 2 - 1 - 1 = n := by omega
      rw [h1, h2, h3]
    have hZempty : ¬ (candSet G' st (tv n (a + 1))).Nonempty := by
      rintro ⟨u, hu⟩
      obtain ⟨hnotP, hadj, _⟩ := mem_candSet.mp hu
      rw [tight_adj_tv_iff (by omega) (by omega)] at hadj
      rcases hadj with ⟨h1, rfl⟩ | ⟨j, hj1, hjn, hsum, rfl⟩
      · omega
      · exact hnotP (hP.symm ▸ (mem_altPrefix_tw (by omega) (by omega) hj1 hjn).mpr (by omega))
    have hnext := step_del hP' hZempty
    have hne_ab : tv n (a + 1) ≠ tw n a := tv_ne_tw (by omega) (by omega) (by omega)
    dsimp only [st, G'] at hσ hτ
    refine ⟨by rw [hnext]; simp, fun i hi ↦ ?_, fun j hj1 hjn ↦ ?_⟩
    · simp only [hL_eq, hpar, ↓reduceIte, hnext]
      split_ifs with h1 h2
      · omega
      · subst h2
        have hia : n - (n - 1) / 2 = a + 1 := by omega
        have hba : (n - 1) / 2 + 1 = a := by omega
        rw [hia, hba]; simp [hne_ab]
      · have hne1 : tv n i ≠ tv n (a + 1) := fun h ↦ by have := tv_inj hi (by omega) h; omega
        have hne2 : tv n i ≠ tw n a := tv_ne_tw hi (by omega) (by omega)
        simp [hne1, hne2, hσ, hτ]
    · simp only [hL_eq, hpar, ↓reduceIte, hnext]
      split_ifs with h1 h2
      · omega
      · subst h2
        have hia : n - (n - 1) / 2 = a + 1 := by omega
        have hba : (n - 1) / 2 + 1 = a := by omega
        rw [hia, hba]; simp [hne_ab.symm]
      · have hne1 : tw n j ≠ tv n (a + 1) := (tv_ne_tw (by omega) hj1 hjn).symm
        have hne2 : tw n j ≠ tw n a := fun h ↦ by
          have := tw_inj hj1 hjn (by omega) (by omega) h; omega
        simp [hne1, hne2, hσ, hτ]
  · set a := n / 2
    have hP' : st.revP = tw n (a + 1) :: tv n (a + 1) :: altPrefix n n := by
      rw [hP, altPrefix_cons_odd (by omega) (by omega),
        altPrefix_cons_even (by omega) (by omega)]
      have h1 : (n + 2 - 1) / 2 = a + 1 := by omega
      have h3 : n + 2 - 1 - 1 = n := by omega
      rw [h1, h3]
    have hZempty : ¬ (candSet G' st (tw n (a + 1))).Nonempty := by
      rintro ⟨u, hu⟩
      obtain ⟨hnotP, hadj, _⟩ := mem_candSet.mp hu
      rw [tight_adj_tw_iff (by omega) (by omega)] at hadj
      obtain ⟨i, hi1, hin, hsum, rfl⟩ := hadj
      exact hnotP (hP.symm ▸ (mem_altPrefix_tv (by omega) (by omega) hin).mpr (by omega))
    have hnext := step_del hP' hZempty
    have hne_ab : tv n (a + 1) ≠ tw n (a + 1) := tv_ne_tw (by omega) (by omega) (by omega)
    dsimp only [st, G'] at hσ hτ
    refine ⟨by rw [hnext]; simp, fun i hi ↦ ?_, fun j hj1 hjn ↦ ?_⟩
    · simp only [hL_eq, hpar, ↓reduceIte, hnext]
      split_ifs with h1 h2
      · omega
      · subst h2
        have hna : n - n / 2 = a + 1 := by omega
        have ha1 : n / 2 + 1 = a + 1 := rfl
        rw [hna, ha1]; simp [hne_ab]
      · have hne1 : tv n i ≠ tw n (a + 1) := tv_ne_tw hi (by omega) (by omega)
        have hne2 : tv n i ≠ tv n (a + 1) := fun h ↦ by have := tv_inj hi (by omega) h; omega
        simp [hne1, hne2, hσ, hτ]
    · simp only [hL_eq, hpar, ↓reduceIte, hnext]
      split_ifs with h1 h2
      · omega
      · subst h2
        have hna : n - n / 2 = a + 1 := by omega
        have ha1 : n / 2 + 1 = a + 1 := rfl
        rw [hna, ha1]; simp [hne_ab.symm]
      · have hne1 : tw n j ≠ tw n (a + 1) := fun h ↦ by
          have := tw_inj hj1 hjn (by omega) (by omega) h; omega
        have hne2 : tw n j ≠ tv n (a + 1) := (tv_ne_tw (by omega) hj1 hjn).symm
        simp [hne1, hne2, hσ, hτ]

/-- Helper: one 2-step flip of matched pair `(w_j, v_{n+1-j})` during an even-`L` ascent phase. -/
private theorem tight_flip_even {n L k : ℕ} (hL2 : 2 ≤ L) (hLn : L ≤ n) (hLev : L % 2 = 0)
    (hk : k < n - L) {s : ℕ} :
    let G' := augGraph (tightBipartiteGraph n) (tightLeft n)
    let st := algoTrace G' .v₀ .v₁ (tightChoiceRule n) s
    let a := L / 2
    let b := (L - 1) / 2
    let j₀ := b + 2 + k
    st.revP = altPrefix n L →
    (∀ j, 1 ≤ j → j ≤ n →
      if b + 1 ≤ j ∧ j < j₀ then
        st.σ (tw n j) = some (tv n (n + 1 - j)) ∧ st.τ (tw n j) = none
      else if j₀ ≤ j ∧ j ≤ n - a then
        st.σ (tw n j) = none ∧ st.τ (tw n j) = some (tv n (n + 1 - j))
      else st.σ (tw n j) = none ∧ st.τ (tw n j) = none) →
    (∀ i ≤ n,
      if n + 1 - j₀ < i ∧ i ≤ n - b then
        st.σ (tv n i) = none ∧ st.τ (tv n i) = some (tw n (n + 1 - i))
      else if a < i ∧ i ≤ n + 1 - j₀ then
        st.σ (tv n i) = some (tw n (n + 1 - i)) ∧ st.τ (tv n i) = none
      else st.σ (tv n i) = none ∧ st.τ (tv n i) = none) →
    let st2 := algoTrace G' .v₀ .v₁ (tightChoiceRule n) (s + 2)
    st2.revP = altPrefix n L ∧
    (∀ j, 1 ≤ j → j ≤ n →
      if b + 1 ≤ j ∧ j < j₀ + 1 then
        st2.σ (tw n j) = some (tv n (n + 1 - j)) ∧ st2.τ (tw n j) = none
      else if j₀ + 1 ≤ j ∧ j ≤ n - a then
        st2.σ (tw n j) = none ∧ st2.τ (tw n j) = some (tv n (n + 1 - j))
      else st2.σ (tw n j) = none ∧ st2.τ (tw n j) = none) ∧
    (∀ i ≤ n,
      if n + 1 - (j₀ + 1) < i ∧ i ≤ n - b then
        st2.σ (tv n i) = none ∧ st2.τ (tv n i) = some (tw n (n + 1 - i))
      else if a < i ∧ i ≤ n + 1 - (j₀ + 1) then
        st2.σ (tv n i) = some (tw n (n + 1 - i)) ∧ st2.τ (tv n i) = none
      else st2.σ (tv n i) = none ∧ st2.τ (tv n i) = none) := by
  intro G' st a b j₀ hP hw hv st2
  have ha1 : 1 ≤ a := by omega
  have han : a ≤ n := by omega
  have hj₀1 : 1 ≤ j₀ := by omega
  have hj₀n : j₀ ≤ n := by omega
  have hi₀n : n + 1 - j₀ ≤ n := by omega
  obtain ⟨vkm1, rest, hrest⟩ := altPrefix_ne_nil (n := n) (L := L - 1) (by omega)
  have hPcons : st.revP = tv n a :: vkm1 :: rest := by
    rw [hP, altPrefix_cons_even hL2 hLev, hrest]
  have hcand1 : ∀ u, u ∈ candSet G' st (tv n a) ↔
      ∃ j, 1 ≤ j ∧ j ≤ n ∧ j₀ ≤ j ∧ j ≤ n + 1 - a ∧ u = tw n j := by
    intro u
    rw [mem_candSet, tight_adj_tv_iff ha1 han, hP]
    constructor
    · rintro ⟨hnotP, (⟨_, rfl⟩ | ⟨j, hj1, hjn, hsum, rfl⟩), hσu⟩
      · exact False.elim (hnotP (tv_zero n ▸
          (mem_altPrefix_tv (by omega) (by omega) (Nat.zero_le n)).mpr (by omega)))
      · have hjb : ¬ j ≤ b := fun hle ↦
          hnotP ((mem_altPrefix_tw (by omega) (by omega) hj1 hjn).mpr hle)
        have hge : j₀ ≤ j := by
          by_contra hlt
          have hwj := hw j hj1 hjn
          have hc : b + 1 ≤ j ∧ j < j₀ := by omega
          simp only [hc, and_self, ↓reduceIte] at hwj
          rw [hwj.1] at hσu; cases hσu
        exact ⟨j, hj1, hjn, hge, by omega, rfl⟩
    · rintro ⟨j, hj1, hjn, hge, hle, rfl⟩
      refine ⟨by rw [mem_altPrefix_tw (by omega) (by omega) hj1 hjn]; omega,
        Or.inr ⟨j, hj1, hjn, by omega, rfl⟩, ?_⟩
      have hwj := hw j hj1 hjn
      have hc1 : ¬ (b + 1 ≤ j ∧ j < j₀) := by omega
      simp only [hc1, ↓reduceIte] at hwj
      split at hwj <;> exact hwj.1
  have hz1 : tw n j₀ ∈ candSet G' st (tv n a) :=
    (hcand1 _).mpr ⟨j₀, hj₀1, hj₀n, le_rfl, by omega, rfl⟩
  have hZne1 : (candSet G' st (tv n a)).Nonempty := ⟨_, hz1⟩
  have hch1 : (tightChoiceRule n).choose _ hZne1 = tw n j₀ :=
    tightChoiceRule_eq hZne1 hz1 fun u hu ↦ by
      obtain ⟨j, hj1, hjn, hge, _, rfl⟩ := (hcand1 u).mp hu
      rw [tightRank_tw hj₀1 hj₀n, tightRank_tw hj1 hjn]; omega
  have hτ1 : st.τ (tw n j₀) = some (tv n (n + 1 - j₀)) := by
    have hwj := hw j₀ hj₀1 hj₀n
    have hc1 : ¬ (b + 1 ≤ j₀ ∧ j₀ < j₀) := by omega
    have hc2 : j₀ ≤ j₀ ∧ j₀ ≤ n - a := by omega
    simp only [hc1, ↓reduceIte, hc2, and_self] at hwj
    exact hwj.2
  have hst1 := step_insPair hPcons hZne1 hch1 hτ1
  have hZempty2 : ¬ (candSet G' (algoTrace G' .v₀ .v₁ (tightChoiceRule n) (s + 1))
      (tv n (n + 1 - j₀))).Nonempty := by
    rintro ⟨u, hu⟩
    obtain ⟨hnotP, hadj, hσu⟩ := mem_candSet.mp hu
    rw [tight_adj_tv_iff (by omega) hi₀n] at hadj
    rw [hst1] at hnotP hσu; dsimp only at hnotP hσu
    rcases hadj with ⟨h1, rfl⟩ | ⟨j, hj1, hjn, hsum, rfl⟩
    · omega
    · by_cases hjb : j ≤ b
      · exact hnotP (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (hP.symm ▸ (mem_altPrefix_tw (by omega) (by omega) hj1 hjn).mpr hjb)))
      · by_cases hj_eq : j = j₀
        · subst hj_eq; exact hnotP (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        · have hwj := hw j hj1 hjn
          have hc : b + 1 ≤ j ∧ j < j₀ := by omega
          simp only [hc, and_self, ↓reduceIte] at hwj
          rw [hwj.1] at hσu; cases hσu
  have hst2_raw := step_del (n := n) (s := s + 1) (by rw [hst1]) hZempty2
  have hst2 : st2 = AlgoState.mk st.revP (insert (tw n j₀) st.R)
      (Function.update (Function.update st.σ (tw n j₀) (some (tv n (n + 1 - j₀))))
        (tv n (n + 1 - j₀)) none)
      (Function.update (Function.update st.τ (tv n (n + 1 - j₀)) (some (tw n j₀)))
        (tw n j₀) none) := by
    simpa only [st2, hst1] using hst2_raw
  have hne_pair : tw n j₀ ≠ tv n (n + 1 - j₀) := (tv_ne_tw hi₀n hj₀1 hj₀n).symm
  refine ⟨by rw [hst2]; exact hP, fun j hj1 hjn ↦ ?_, fun i hi ↦ ?_⟩
  · rw [hst2]; dsimp only
    by_cases hj_eq : j = j₀
    · subst hj_eq
      have hc : b + 1 ≤ j₀ ∧ j₀ < j₀ + 1 := by omega
      simp only [hc, and_self, ↓reduceIte]; simp [hne_pair]
    · have hne1 : tw n j ≠ tv n (n + 1 - j₀) := (tv_ne_tw hi₀n hj1 hjn).symm
      have hne2 : tw n j ≠ tw n j₀ := fun h ↦ hj_eq (tw_inj hj1 hjn hj₀1 hj₀n h)
      simp only [Function.update_of_ne hne1, Function.update_of_ne hne2]
      have hc1 : (b + 1 ≤ j ∧ j < j₀ + 1) ↔ (b + 1 ≤ j ∧ j < j₀) := by omega
      have hc2 : (j₀ + 1 ≤ j ∧ j ≤ n - a) ↔ (j₀ ≤ j ∧ j ≤ n - a) := by omega
      simpa only [hc1, hc2] using hw j hj1 hjn
  · rw [hst2]; dsimp only
    by_cases hi_eq : i = n + 1 - j₀
    · subst hi_eq
      have hc : n + 1 - (j₀ + 1) < n + 1 - j₀ ∧ n + 1 - j₀ ≤ n - b := by omega
      simp only [hc, and_self, ↓reduceIte]
      have hsub : n + 1 - (n + 1 - j₀) = j₀ := by omega
      rw [hsub]; simp [hne_pair.symm]
    · have hne1 : tv n i ≠ tv n (n + 1 - j₀) := fun h ↦ hi_eq (tv_inj hi hi₀n h)
      have hne2 : tv n i ≠ tw n j₀ := tv_ne_tw hi hj₀1 hj₀n
      simp only [Function.update_of_ne hne1, Function.update_of_ne hne2]
      have hc1 : (n + 1 - (j₀ + 1) < i ∧ i ≤ n - b) ↔ (n + 1 - j₀ < i ∧ i ≤ n - b) := by omega
      have hc2 : (a < i ∧ i ≤ n + 1 - (j₀ + 1)) ↔ (a < i ∧ i ≤ n + 1 - j₀) := by omega
      simpa only [hc1, hc2] using hv i hi

/-- Helper: one 2-step flip of matched pair `(v_i, w_{n+1-i})` during an odd-`L` ascent phase. -/
private theorem tight_flip_odd {n L k : ℕ} (hL2 : 2 ≤ L) (hLn : L ≤ n) (hLod : L % 2 ≠ 0)
    (hk : k < n - L) {s : ℕ} :
    let G' := augGraph (tightBipartiteGraph n) (tightLeft n)
    let st := algoTrace G' .v₀ .v₁ (tightChoiceRule n) s
    let a := L / 2
    let b := (L - 1) / 2
    let i₀ := a + 2 + k
    st.revP = altPrefix n L →
    (∀ i ≤ n,
      if a + 1 ≤ i ∧ i < i₀ then
        st.σ (tv n i) = some (tw n (n + 1 - i)) ∧ st.τ (tv n i) = none
      else if i₀ ≤ i ∧ i ≤ n - b then
        st.σ (tv n i) = none ∧ st.τ (tv n i) = some (tw n (n + 1 - i))
      else st.σ (tv n i) = none ∧ st.τ (tv n i) = none) →
    (∀ j, 1 ≤ j → j ≤ n →
      if n + 1 - i₀ < j ∧ j ≤ n - a then
        st.σ (tw n j) = none ∧ st.τ (tw n j) = some (tv n (n + 1 - j))
      else if b < j ∧ j ≤ n + 1 - i₀ then
        st.σ (tw n j) = some (tv n (n + 1 - j)) ∧ st.τ (tw n j) = none
      else st.σ (tw n j) = none ∧ st.τ (tw n j) = none) →
    let st2 := algoTrace G' .v₀ .v₁ (tightChoiceRule n) (s + 2)
    st2.revP = altPrefix n L ∧
    (∀ i ≤ n,
      if a + 1 ≤ i ∧ i < i₀ + 1 then
        st2.σ (tv n i) = some (tw n (n + 1 - i)) ∧ st2.τ (tv n i) = none
      else if i₀ + 1 ≤ i ∧ i ≤ n - b then
        st2.σ (tv n i) = none ∧ st2.τ (tv n i) = some (tw n (n + 1 - i))
      else st2.σ (tv n i) = none ∧ st2.τ (tv n i) = none) ∧
    (∀ j, 1 ≤ j → j ≤ n →
      if n + 1 - (i₀ + 1) < j ∧ j ≤ n - a then
        st2.σ (tw n j) = none ∧ st2.τ (tw n j) = some (tv n (n + 1 - j))
      else if b < j ∧ j ≤ n + 1 - (i₀ + 1) then
        st2.σ (tw n j) = some (tv n (n + 1 - j)) ∧ st2.τ (tw n j) = none
      else st2.σ (tw n j) = none ∧ st2.τ (tw n j) = none) := by
  intro G' st a b i₀ hP hv hw st2
  have hb1 : 1 ≤ b := by omega
  have hbn : b ≤ n := by omega
  have hi₀n : i₀ ≤ n := by omega
  have hj₀1 : 1 ≤ n + 1 - i₀ := by omega
  have hj₀n : n + 1 - i₀ ≤ n := by omega
  obtain ⟨vkm1, rest, hrest⟩ := altPrefix_ne_nil (n := n) (L := L - 1) (by omega)
  have hPcons : st.revP = tw n b :: vkm1 :: rest := by
    rw [hP, altPrefix_cons_odd hL2 hLod, hrest]
  have hcand1 : ∀ u, u ∈ candSet G' st (tw n b) ↔
      ∃ i, 1 ≤ i ∧ i ≤ n ∧ i₀ ≤ i ∧ i ≤ n + 1 - b ∧ u = tv n i := by
    intro u
    rw [mem_candSet, tight_adj_tw_iff hb1 hbn, hP]
    constructor
    · rintro ⟨hnotP, ⟨i, hi1, hin, hsum, rfl⟩, hσu⟩
      have hia : ¬ i ≤ a := fun hle ↦
        hnotP ((mem_altPrefix_tv (by omega) (by omega) hin).mpr hle)
      have hge : i₀ ≤ i := by
        by_contra hlt
        have hvi := hv i hin
        have hc : a + 1 ≤ i ∧ i < i₀ := by omega
        simp only [hc, and_self, ↓reduceIte] at hvi
        rw [hvi.1] at hσu; cases hσu
      exact ⟨i, hi1, hin, hge, by omega, rfl⟩
    · rintro ⟨i, hi1, hin, hge, hle, rfl⟩
      refine ⟨by rw [mem_altPrefix_tv (by omega) (by omega) hin]; omega,
        ⟨i, hi1, hin, by omega, rfl⟩, ?_⟩
      have hvi := hv i hin
      have hc1 : ¬ (a + 1 ≤ i ∧ i < i₀) := by omega
      simp only [hc1, ↓reduceIte] at hvi
      split at hvi <;> exact hvi.1
  have hz1 : tv n i₀ ∈ candSet G' st (tw n b) :=
    (hcand1 _).mpr ⟨i₀, by omega, hi₀n, le_rfl, by omega, rfl⟩
  have hZne1 : (candSet G' st (tw n b)).Nonempty := ⟨_, hz1⟩
  have hch1 : (tightChoiceRule n).choose _ hZne1 = tv n i₀ :=
    tightChoiceRule_eq hZne1 hz1 fun u hu ↦ by
      obtain ⟨i, _, hin, hge, _, rfl⟩ := (hcand1 u).mp hu
      rw [tightRank_tv hi₀n, tightRank_tv hin]; omega
  have hτ1 : st.τ (tv n i₀) = some (tw n (n + 1 - i₀)) := by
    have hvi := hv i₀ hi₀n
    have hc1 : ¬ (a + 1 ≤ i₀ ∧ i₀ < i₀) := by omega
    have hc2 : i₀ ≤ i₀ ∧ i₀ ≤ n - b := by omega
    simp only [hc1, ↓reduceIte, hc2, and_self] at hvi
    exact hvi.2
  have hst1 := step_insPair hPcons hZne1 hch1 hτ1
  have hZempty2 : ¬ (candSet G' (algoTrace G' .v₀ .v₁ (tightChoiceRule n) (s + 1))
      (tw n (n + 1 - i₀))).Nonempty := by
    rintro ⟨u, hu⟩
    obtain ⟨hnotP, hadj, hσu⟩ := mem_candSet.mp hu
    rw [tight_adj_tw_iff hj₀1 hj₀n] at hadj
    rw [hst1] at hnotP hσu; dsimp only at hnotP hσu
    obtain ⟨i, hi1, hin, hsum, rfl⟩ := hadj
    by_cases hia : i ≤ a
    · exact hnotP (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (hP.symm ▸ (mem_altPrefix_tv (by omega) (by omega) hin).mpr hia)))
    · by_cases hi_eq : i = i₀
      · subst hi_eq; exact hnotP (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      · have hvi := hv i hin
        have hc : a + 1 ≤ i ∧ i < i₀ := by omega
        simp only [hc, and_self, ↓reduceIte] at hvi
        rw [hvi.1] at hσu; cases hσu
  have hst2_raw := step_del (n := n) (s := s + 1) (by rw [hst1]) hZempty2
  have hst2 : st2 = AlgoState.mk st.revP (insert (tv n i₀) st.R)
      (Function.update (Function.update st.σ (tv n i₀) (some (tw n (n + 1 - i₀))))
        (tw n (n + 1 - i₀)) none)
      (Function.update (Function.update st.τ (tw n (n + 1 - i₀)) (some (tv n i₀)))
        (tv n i₀) none) := by
    simpa only [st2, hst1] using hst2_raw
  have hne_pair : tv n i₀ ≠ tw n (n + 1 - i₀) := tv_ne_tw hi₀n hj₀1 hj₀n
  refine ⟨by rw [hst2]; exact hP, fun i hi ↦ ?_, fun j hj1 hjn ↦ ?_⟩
  · rw [hst2]; dsimp only
    by_cases hi_eq : i = i₀
    · subst hi_eq
      have hc : a + 1 ≤ i₀ ∧ i₀ < i₀ + 1 := by omega
      simp only [hc, and_self, ↓reduceIte]; simp [hne_pair]
    · have hne1 : tv n i ≠ tw n (n + 1 - i₀) := tv_ne_tw hi hj₀1 hj₀n
      have hne2 : tv n i ≠ tv n i₀ := fun h ↦ hi_eq (tv_inj hi hi₀n h)
      simp only [Function.update_of_ne hne1, Function.update_of_ne hne2]
      have hc1 : (a + 1 ≤ i ∧ i < i₀ + 1) ↔ (a + 1 ≤ i ∧ i < i₀) := by omega
      have hc2 : (i₀ + 1 ≤ i ∧ i ≤ n - b) ↔ (i₀ ≤ i ∧ i ≤ n - b) := by omega
      simpa only [hc1, hc2] using hv i hi
  · rw [hst2]; dsimp only
    by_cases hj_eq : j = n + 1 - i₀
    · subst hj_eq
      have hc : n + 1 - (i₀ + 1) < n + 1 - i₀ ∧ n + 1 - i₀ ≤ n - a := by omega
      simp only [hc, and_self, ↓reduceIte]
      have hsub : n + 1 - (n + 1 - i₀) = i₀ := by omega
      rw [hsub]; simp [hne_pair.symm]
    · have hne1 : tw n j ≠ tw n (n + 1 - i₀) := fun h ↦ hj_eq (tw_inj hj1 hjn hj₀1 hj₀n h)
      have hne2 : tw n j ≠ tv n i₀ := (tv_ne_tw hi₀n hj1 hjn).symm
      simp only [Function.update_of_ne hne1, Function.update_of_ne hne2]
      have hc1 : (n + 1 - (i₀ + 1) < j ∧ j ≤ n - a) ↔ (n + 1 - i₀ < j ∧ j ≤ n - a) := by omega
      have hc2 : (b < j ∧ j ≤ n + 1 - (i₀ + 1)) ↔ (b < j ∧ j ≤ n + 1 - i₀) := by omega
      simpa only [hc1, hc2] using hw j hj1 hjn

/-- Helper: one full ascent phase `r → r + 1` takes `2 * (r + 1)` steps, stays active at step
`s + 2 * r + 1`, and advances `AscentState`. -/
private theorem tight_ascent_step {n r : ℕ} (hn : 1 ≤ n) (hr : r + 1 ≤ n - 1) {s : ℕ}
    (hAsc : AscentState n r
      (algoTrace (augGraph (tightBipartiteGraph n) (tightLeft n)) .v₀ .v₁
        (tightChoiceRule n) s)) :
    AscentState n (r + 1)
      (algoTrace (augGraph (tightBipartiteGraph n) (tightLeft n)) .v₀ .v₁
        (tightChoiceRule n) (s + 2 * (r + 1))) ∧
    2 ≤ (algoTrace (augGraph (tightBipartiteGraph n) (tightLeft n)) .v₀ .v₁
      (tightChoiceRule n) (s + 2 * r + 1)).revP.length := by
  set G' := augGraph (tightBipartiteGraph n) (tightLeft n)
  set L := n - r
  set a := L / 2
  set b := (L - 1) / 2
  have hL2 : 2 ≤ L := by omega
  have hLn : L ≤ n := by omega
  rcases hAsc with ⟨hP0, hv0, hw0⟩
  by_cases hLev : L % 2 = 0
  · have hflips : ∀ k ≤ r,
        let st := algoTrace G' .v₀ .v₁ (tightChoiceRule n) (s + 2 * k)
        st.revP = altPrefix n L ∧
        (∀ j, 1 ≤ j → j ≤ n →
          if b + 1 ≤ j ∧ j < b + 2 + k then
            st.σ (tw n j) = some (tv n (n + 1 - j)) ∧ st.τ (tw n j) = none
          else if b + 2 + k ≤ j ∧ j ≤ n - a then
            st.σ (tw n j) = none ∧ st.τ (tw n j) = some (tv n (n + 1 - j))
          else st.σ (tw n j) = none ∧ st.τ (tw n j) = none) ∧
        (∀ i ≤ n,
          if n + 1 - (b + 2 + k) < i ∧ i ≤ n - b then
            st.σ (tv n i) = none ∧ st.τ (tv n i) = some (tw n (n + 1 - i))
          else if a < i ∧ i ≤ n + 1 - (b + 2 + k) then
            st.σ (tv n i) = some (tw n (n + 1 - i)) ∧ st.τ (tv n i) = none
          else st.σ (tv n i) = none ∧ st.τ (tv n i) = none) := by
      intro k
      induction k with
      | zero =>
        intro _
        refine ⟨by simpa using hP0, fun j hj1 hjn ↦ ?_, fun i hi ↦ ?_⟩
        · have hwj := hw0 j hj1 hjn
          simp only [show (n - r) % 2 = 0 from hLev, ↓reduceIte] at hwj
          simp only [Nat.mul_zero, Nat.add_zero]
          split_ifs at hwj ⊢ <;> first
            | omega
            | (have hsub : n + 1 - j = n - (n - r - 1) / 2 := (by omega); rw [hsub]; exact hwj)
        · have hvi := hv0 i hi
          simp only [show (n - r) % 2 = 0 from hLev, ↓reduceIte] at hvi
          simp only [Nat.mul_zero, Nat.add_zero]
          split_ifs at hvi ⊢ <;> first
            | omega
            | (have hsub : n + 1 - i = (n - r - 1) / 2 + 1 := (by omega); rw [hsub]; exact hvi)
      | succ k ih =>
        intro hk
        obtain ⟨hPk, hwk, hvk⟩ := ih (by omega)
        have hstep := tight_flip_even hL2 hLn hLev (by omega : k < n - L) hPk hwk hvk
        dsimp only at hstep
        have hidx : s + 2 * k + 2 = s + 2 * (k + 1) := by omega
        have hjadd : b + 2 + k + 1 = b + 2 + (k + 1) := by omega
        rw [hidx, hjadd] at hstep
        exact hstep
    obtain ⟨hPr, hwr, hvr⟩ := hflips r le_rfl
    set st := algoTrace G' .v₀ .v₁ (tightChoiceRule n) (s + 2 * r)
    have hhead : st.revP = tv n a :: altPrefix n (L - 1) := by
      rw [hPr, altPrefix_cons_even hL2 hLev]
    obtain ⟨vkm1, rest, hrest⟩ := altPrefix_ne_nil (n := n) (L := L - 1) (by omega)
    have hPcons : st.revP = tv n a :: vkm1 :: rest := by rw [hhead, hrest]
    set j_new := n + 1 - a
    have hj_new1 : 1 ≤ j_new := by omega
    have hj_newn : j_new ≤ n := by omega
    have hcand : ∀ u, u ∈ candSet G' st (tv n a) ↔ u = tw n j_new := by
      intro u
      rw [mem_candSet, tight_adj_tv_iff (by omega) (by omega), hPr]
      constructor
      · rintro ⟨hnotP, (⟨_, rfl⟩ | ⟨j, hj1, hjn, hsum, rfl⟩), hσu⟩
        · exact False.elim (hnotP (tv_zero n ▸
            (mem_altPrefix_tv (by omega) (by omega) (Nat.zero_le n)).mpr (by omega)))
        · by_cases hj_eq : j = j_new
          · subst hj_eq; rfl
          · by_cases hjb : j ≤ b
            · exact False.elim (hnotP ((mem_altPrefix_tw (by omega) (by omega) hj1 hjn).mpr hjb))
            · have hwj := hwr j hj1 hjn
              have hc : b + 1 ≤ j ∧ j < b + 2 + r := by omega
              simp only [hc, and_self, ↓reduceIte] at hwj
              rw [hwj.1] at hσu; cases hσu
      · rintro rfl
        refine ⟨by rw [mem_altPrefix_tw (by omega) (by omega) hj_new1 hj_newn]; omega,
          Or.inr ⟨j_new, hj_new1, hj_newn, by omega, rfl⟩, ?_⟩
        have hwj := hwr j_new hj_new1 hj_newn
        have hc1 : ¬ (b + 1 ≤ j_new ∧ j_new < b + 2 + r) := by omega
        have hc2 : ¬ (b + 2 + r ≤ j_new ∧ j_new ≤ n - a) := by omega
        simp only [hc1, hc2, ↓reduceIte] at hwj; exact hwj.1
    have hZeq : candSet G' st (tv n a) = {tw n j_new} := by ext u; simp [hcand]
    have hZne : (candSet G' st (tv n a)).Nonempty := by rw [hZeq]; simp
    have hch : (tightChoiceRule n).choose _ hZne = tw n j_new :=
      Finset.mem_singleton.mp (hZeq ▸ (tightChoiceRule n).choose_mem _ hZne)
    have hτnew : st.τ (tw n j_new) = none := by
      have hwj := hwr j_new hj_new1 hj_newn
      have hc1 : ¬ (b + 1 ≤ j_new ∧ j_new < b + 2 + r) := by omega
      have hc2 : ¬ (b + 2 + r ≤ j_new ∧ j_new ≤ n - a) := by omega
      simp only [hc1, hc2, ↓reduceIte] at hwj; exact hwj.2
    have hst1 := step_insSingle hPcons hZne hch hτnew
    have hZempty2 : ¬ (candSet G' (algoTrace G' .v₀ .v₁ (tightChoiceRule n) (s + 2 * r + 1))
        (tw n j_new)).Nonempty := by
      rintro ⟨u, hu⟩
      obtain ⟨hnotP, hadj, _⟩ := mem_candSet.mp hu
      rw [tight_adj_tw_iff hj_new1 hj_newn] at hadj
      obtain ⟨i, hi1, hin, hsum, rfl⟩ := hadj
      rw [hst1] at hnotP
      exact hnotP (List.mem_cons_of_mem _ (hPr.symm ▸
        (mem_altPrefix_tv (by omega) (by omega) hin).mpr (by omega)))
    have hstep_idx : s + 2 * (r + 1) = s + 2 * r + 1 + 1 := by omega
    rw [hstep_idx]
    have hst2_raw := step_del (n := n) (s := s + 2 * r + 1) (by rw [hst1, hhead]) hZempty2
    set st2 := algoTrace G' .v₀ .v₁ (tightChoiceRule n) (s + 2 * r + 1 + 1)
    have hst2 : st2 = AlgoState.mk (altPrefix n (L - 1)) (insert (tw n j_new) st.R)
        (Function.update (Function.update st.σ (tv n a) (some (tw n j_new))) (tw n j_new) none)
        (Function.update (Function.update st.τ (tw n j_new) (some (tv n a))) (tv n a) none) := by
      simpa only [st2, hst1] using hst2_raw
    have hL'_eq : n - (r + 1) = L - 1 := by omega
    have hL'_odd : ¬ (n - (r + 1)) % 2 = 0 := by omega
    have hne_pair : tv n a ≠ tw n j_new := tv_ne_tw (by omega) hj_new1 hj_newn
    refine ⟨⟨by rw [hst2, hL'_eq], fun i hi ↦ ?_, fun j hj1 hjn ↦ ?_⟩, by rw [hst1, hhead]; simp⟩
    · simp only [hL'_odd, ↓reduceIte, hst2]
      by_cases hia : i = a
      · subst hia
        split_ifs <;> try omega
        have hna : n - (n - (r + 1)) / 2 = j_new := by omega
        rw [hna]; simp [hne_pair]
      · have hne1 : tv n i ≠ tw n j_new := tv_ne_tw hi hj_new1 hj_newn
        have hne2 : tv n i ≠ tv n a := fun h ↦ hia (tv_inj hi (by omega) h)
        simp only [Function.update_of_ne hne1, Function.update_of_ne hne2]
        have hc1 : ((n - (r + 1)) / 2 + 1 < i ∧ i ≤ n - (n - (r + 1) - 1) / 2) ↔
            (n + 1 - (b + 2 + r) < i ∧ i ≤ n - b) := by omega
        have hc2 : ¬ (a < i ∧ i ≤ n + 1 - (b + 2 + r)) := by omega
        have hc3 : i ≠ (n - (r + 1)) / 2 + 1 := by omega
        simp only [hc1, hc3, ↓reduceIte]; simpa only [hc2, ↓reduceIte] using hvr i hi
    · simp only [hL'_odd, ↓reduceIte, hst2]
      by_cases hj_eq : j = j_new
      · subst hj_eq
        split_ifs <;> try omega
        have ha' : (n - (r + 1)) / 2 + 1 = a := by omega
        rw [ha']; simp [hne_pair.symm]
      · have hne1 : tw n j ≠ tw n j_new := fun h ↦ hj_eq (tw_inj hj1 hjn hj_new1 hj_newn h)
        have hne2 : tw n j ≠ tv n a := (tv_ne_tw (by omega) hj1 hjn).symm
        simp only [Function.update_of_ne hne1, Function.update_of_ne hne2]
        have hc1 : ((n - (r + 1) - 1) / 2 < j ∧ j < n - (n - (r + 1)) / 2) ↔
            (b + 1 ≤ j ∧ j < b + 2 + r) := by omega
        have hc2 : ¬ (b + 2 + r ≤ j ∧ j ≤ n - a) := by omega
        have hc3 : j ≠ n - (n - (r + 1)) / 2 := by omega
        simp only [hc1, hc3, ↓reduceIte]; simpa only [hc2, ↓reduceIte] using hwr j hj1 hjn
  · have hflips : ∀ k ≤ r,
        let st := algoTrace G' .v₀ .v₁ (tightChoiceRule n) (s + 2 * k)
        st.revP = altPrefix n L ∧
        (∀ i ≤ n,
          if a + 1 ≤ i ∧ i < a + 2 + k then
            st.σ (tv n i) = some (tw n (n + 1 - i)) ∧ st.τ (tv n i) = none
          else if a + 2 + k ≤ i ∧ i ≤ n - b then
            st.σ (tv n i) = none ∧ st.τ (tv n i) = some (tw n (n + 1 - i))
          else st.σ (tv n i) = none ∧ st.τ (tv n i) = none) ∧
        (∀ j, 1 ≤ j → j ≤ n →
          if n + 1 - (a + 2 + k) < j ∧ j ≤ n - a then
            st.σ (tw n j) = none ∧ st.τ (tw n j) = some (tv n (n + 1 - j))
          else if b < j ∧ j ≤ n + 1 - (a + 2 + k) then
            st.σ (tw n j) = some (tv n (n + 1 - j)) ∧ st.τ (tw n j) = none
          else st.σ (tw n j) = none ∧ st.τ (tw n j) = none) := by
      intro k
      induction k with
      | zero =>
        intro _
        refine ⟨by simpa using hP0, fun i hi ↦ ?_, fun j hj1 hjn ↦ ?_⟩
        · have hvi := hv0 i hi
          simp only [show ¬ (n - r) % 2 = 0 from hLev, ↓reduceIte] at hvi
          simp only [Nat.mul_zero, Nat.add_zero]
          split_ifs at hvi ⊢ <;> first
            | omega
            | (have hsub : n + 1 - i = n - (n - r) / 2 := (by omega); rw [hsub]; exact hvi)
        · have hwj := hw0 j hj1 hjn
          simp only [show ¬ (n - r) % 2 = 0 from hLev, ↓reduceIte] at hwj
          simp only [Nat.mul_zero, Nat.add_zero]
          split_ifs at hwj ⊢ <;> first
            | omega
            | (have hsub : n + 1 - j = (n - r) / 2 + 1 := (by omega); rw [hsub]; exact hwj)
      | succ k ih =>
        intro hk
        obtain ⟨hPk, hvk, hwk⟩ := ih (by omega)
        have hstep := tight_flip_odd hL2 hLn hLev (by omega : k < n - L) hPk hvk hwk
        dsimp only at hstep
        have hidx : s + 2 * k + 2 = s + 2 * (k + 1) := by omega
        have hiadd : a + 2 + k + 1 = a + 2 + (k + 1) := by omega
        rw [hidx, hiadd] at hstep
        exact hstep
    obtain ⟨hPr, hvr, hwr⟩ := hflips r le_rfl
    set st := algoTrace G' .v₀ .v₁ (tightChoiceRule n) (s + 2 * r)
    have hhead : st.revP = tw n b :: altPrefix n (L - 1) := by
      rw [hPr, altPrefix_cons_odd hL2 hLev]
    obtain ⟨vkm1, rest, hrest⟩ := altPrefix_ne_nil (n := n) (L := L - 1) (by omega)
    have hPcons : st.revP = tw n b :: vkm1 :: rest := by rw [hhead, hrest]
    set i_new := n + 1 - b
    have hi_newn : i_new ≤ n := by omega
    have hcand : ∀ u, u ∈ candSet G' st (tw n b) ↔ u = tv n i_new := by
      intro u
      rw [mem_candSet, tight_adj_tw_iff (by omega) (by omega), hPr]
      constructor
      · rintro ⟨hnotP, ⟨i, hi1, hin, hsum, rfl⟩, hσu⟩
        by_cases hi_eq : i = i_new
        · subst hi_eq; rfl
        · by_cases hia : i ≤ a
          · exact False.elim (hnotP ((mem_altPrefix_tv (by omega) (by omega) hin).mpr hia))
          · have hvi := hvr i hin
            have hc : a + 1 ≤ i ∧ i < a + 2 + r := by omega
            simp only [hc, and_self, ↓reduceIte] at hvi
            rw [hvi.1] at hσu; cases hσu
      · rintro rfl
        refine ⟨by rw [mem_altPrefix_tv (by omega) (by omega) hi_newn]; omega,
          ⟨i_new, by omega, hi_newn, by omega, rfl⟩, ?_⟩
        have hvi := hvr i_new hi_newn
        have hc1 : ¬ (a + 1 ≤ i_new ∧ i_new < a + 2 + r) := by omega
        have hc2 : ¬ (a + 2 + r ≤ i_new ∧ i_new ≤ n - b) := by omega
        simp only [hc1, hc2, ↓reduceIte] at hvi; exact hvi.1
    have hZeq : candSet G' st (tw n b) = {tv n i_new} := by ext u; simp [hcand]
    have hZne : (candSet G' st (tw n b)).Nonempty := by rw [hZeq]; simp
    have hch : (tightChoiceRule n).choose _ hZne = tv n i_new :=
      Finset.mem_singleton.mp (hZeq ▸ (tightChoiceRule n).choose_mem _ hZne)
    have hτnew : st.τ (tv n i_new) = none := by
      have hvi := hvr i_new hi_newn
      have hc1 : ¬ (a + 1 ≤ i_new ∧ i_new < a + 2 + r) := by omega
      have hc2 : ¬ (a + 2 + r ≤ i_new ∧ i_new ≤ n - b) := by omega
      simp only [hc1, hc2, ↓reduceIte] at hvi; exact hvi.2
    have hst1 := step_insSingle hPcons hZne hch hτnew
    have hZempty2 : ¬ (candSet G' (algoTrace G' .v₀ .v₁ (tightChoiceRule n) (s + 2 * r + 1))
        (tv n i_new)).Nonempty := by
      rintro ⟨u, hu⟩
      obtain ⟨hnotP, hadj, _⟩ := mem_candSet.mp hu
      rw [tight_adj_tv_iff (by omega) hi_newn] at hadj
      rcases hadj with ⟨h1, rfl⟩ | ⟨j, hj1, hjn, hsum, rfl⟩
      · omega
      · rw [hst1] at hnotP
        exact hnotP (List.mem_cons_of_mem _ (hPr.symm ▸
          (mem_altPrefix_tw (by omega) (by omega) hj1 hjn).mpr (by omega)))
    have hstep_idx : s + 2 * (r + 1) = s + 2 * r + 1 + 1 := by omega
    rw [hstep_idx]
    have hst2_raw := step_del (n := n) (s := s + 2 * r + 1) (by rw [hst1, hhead]) hZempty2
    set st2 := algoTrace G' .v₀ .v₁ (tightChoiceRule n) (s + 2 * r + 1 + 1)
    have hst2 : st2 = AlgoState.mk (altPrefix n (L - 1)) (insert (tv n i_new) st.R)
        (Function.update (Function.update st.σ (tw n b) (some (tv n i_new))) (tv n i_new) none)
        (Function.update (Function.update st.τ (tv n i_new) (some (tw n b))) (tw n b) none) := by
      simpa only [st2, hst1] using hst2_raw
    have hL'_eq : n - (r + 1) = L - 1 := by omega
    have hL'_ev : (n - (r + 1)) % 2 = 0 := by omega
    have hne_pair : tw n b ≠ tv n i_new := (tv_ne_tw hi_newn (by omega) (by omega)).symm
    refine ⟨⟨by rw [hst2, hL'_eq], fun i hi ↦ ?_, fun j hj1 hjn ↦ ?_⟩, by rw [hst1, hhead]; simp⟩
    · simp only [hL'_ev, ↓reduceIte, hst2]
      by_cases hi_eq : i = i_new
      · subst hi_eq
        split_ifs <;> try omega
        have hb' : (n - (r + 1) - 1) / 2 + 1 = b := by omega
        rw [hb']; simp [hne_pair.symm]
      · have hne1 : tv n i ≠ tv n i_new := fun h ↦ hi_eq (tv_inj hi hi_newn h)
        have hne2 : tv n i ≠ tw n b := tv_ne_tw hi (by omega) (by omega)
        simp only [Function.update_of_ne hne1, Function.update_of_ne hne2]
        have hc1 : ((n - (r + 1)) / 2 < i ∧ i < n - (n - (r + 1) - 1) / 2) ↔
            (a + 1 ≤ i ∧ i < a + 2 + r) := by omega
        have hc2 : ¬ (a + 2 + r ≤ i ∧ i ≤ n - b) := by omega
        have hc3 : i ≠ n - (n - (r + 1) - 1) / 2 := by omega
        simp only [hc1, hc3, ↓reduceIte]; simpa only [hc2, ↓reduceIte] using hvr i hi
    · simp only [hL'_ev, ↓reduceIte, hst2]
      by_cases hjb : j = b
      · subst hjb
        split_ifs <;> try omega
        have hnb : n - (n - (r + 1) - 1) / 2 = i_new := by omega
        rw [hnb]; simp [hne_pair]
      · have hne1 : tw n j ≠ tv n i_new := (tv_ne_tw hi_newn hj1 hjn).symm
        have hne2 : tw n j ≠ tw n b := fun h ↦ hjb (tw_inj hj1 hjn (by omega) (by omega) h)
        simp only [Function.update_of_ne hne1, Function.update_of_ne hne2]
        have hc1 : ((n - (r + 1) - 1) / 2 + 1 < j ∧ j ≤ n - (n - (r + 1)) / 2) ↔
            (n + 1 - (a + 2 + r) < j ∧ j ≤ n - a) := by omega
        have hc2 : ¬ (b < j ∧ j ≤ n + 1 - (a + 2 + r)) := by omega
        have hc3 : j ≠ (n - (r + 1) - 1) / 2 + 1 := by omega
        simp only [hc1, hc3, ↓reduceIte]; simpa only [hc2, ↓reduceIte] using hwr j hj1 hjn

/-- **Proposition 4 (Tightness)** (`\label{prop4}`, `main.tex:230-236`): for every `n ≥ 1`,
the augmented bipartite graph `G'_n` has `2n + 1` vertices and Algorithm 1 (with the natural
ordering `tightChoiceRule n`) executes for **exactly** `n² + 1` iterations: every step
`s < n² + 1` is active (`revP.length ≥ 2`) and step `n² + 1` reaches the halted state `P = [v₀]`. -/
theorem prop4_tight {n : ℕ} (hn : 1 ≤ n) :
    Fintype.card (AugVertex (TightVert n)) = 2 * n + 1 ∧
    (∀ s < n ^ 2 + 1,
      2 ≤ (algoTrace (augGraph (tightBipartiteGraph n) (tightLeft n)) .v₀ .v₁
        (tightChoiceRule n) s).revP.length) ∧
    (algoTrace (augGraph (tightBipartiteGraph n) (tightLeft n)) .v₀ .v₁
      (tightChoiceRule n) (n ^ 2 + 1)).revP.length < 2 := by
  have hAsc : ∀ r ≤ n - 1,
      AscentState n r
        (algoTrace (augGraph (tightBipartiteGraph n) (tightLeft n)) .v₀ .v₁
          (tightChoiceRule n) (n + 1 + r * (r + 1))) := by
    intro r
    induction r with
    | zero => intro _; simpa using tight_ascent_base hn
    | succ r ih =>
      intro hr
      have hstep := (tight_ascent_step hn hr (ih (by omega))).1
      have hidx : n + 1 + r * (r + 1) + 2 * (r + 1) = n + 1 + (r + 1) * (r + 1 + 1) := by ring
      rwa [hidx] at hstep
  have hfinal_idx : n + 1 + (n - 1) * (n - 1 + 1) = n ^ 2 + 1 := by
    zify [hn]; ring
  refine ⟨card_augVertex_tightVert hn, ?_, ?_⟩
  · have hactive_sq : 2 ≤ (algoTrace (augGraph (tightBipartiteGraph n) (tightLeft n)) .v₀ .v₁
        (tightChoiceRule n) (n ^ 2)).revP.length := by
      by_cases hn1 : n = 1
      · subst hn1
        simp only [one_pow]
        rw [(tight_descent (by omega : 1 ≤ 1) 1 le_rfl).1, altPrefix_length]; omega
      · have h2 : 2 ≤ n := by omega
        have hstep := (tight_ascent_step hn (by omega : n - 2 + 1 ≤ n - 1)
          (hAsc (n - 2) (by omega))).2
        have hsq : n + 1 + (n - 2) * (n - 2 + 1) + 2 * (n - 2) + 1 = n ^ 2 := by
          zify [h2]; ring
        rwa [hsq] at hstep
    intro s hs
    by_contra hlt
    push Not at hlt
    have hmon := tight_halted_mono (n := n) (by omega : s ≤ n ^ 2) hlt
    omega
  · have hfinal := (hAsc (n - 1) le_rfl).1
    rw [hfinal_idx] at hfinal
    rw [hfinal, altPrefix_length]
    omega

/-- **Proposition 4** (`\label{prop4}`, `main.tex:230-236`): Algorithm 1 terminates within `O(n²)`
iterations (`≤ 2n²`) on every finite bipartite graph with `n = |V'|`, and this bound is tight up
to a constant factor: for every `m ≥ 1`, `G'_m` has `2m + 1` vertices and takes exactly `m² + 1`
iterations. -/
theorem prop4 :
    (∀ {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {V₁ V₂ : Set V}
        [DecidableRel G.Adj] [DecidablePred (· ∈ V₁)]
        (_ : G.IsBipartiteWith V₁ V₂) (rule : ChoiceRule (AugVertex V)),
      (algoTrace (augGraph G V₁) .v₀ .v₁ rule
        (2 * Fintype.card (AugVertex V) ^ 2)).revP.length < 2) ∧
    (∀ m ≥ 1,
      Fintype.card (AugVertex (TightVert m)) = 2 * m + 1 ∧
      (∀ s < m ^ 2 + 1,
        2 ≤ (algoTrace (augGraph (tightBipartiteGraph m) (tightLeft m)) .v₀ .v₁
          (tightChoiceRule m) s).revP.length) ∧
      (algoTrace (augGraph (tightBipartiteGraph m) (tightLeft m)) .v₀ .v₁
        (tightChoiceRule m) (m ^ 2 + 1)).revP.length < 2) :=
  ⟨fun hG rule ↦ prop4_upper hG rule, fun _ hm ↦ prop4_tight hm⟩

end TightFamily

end Papers.arxiv_2211_00711
