module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Balko, Marian Poljak, "On
   off-diagonal ordered Ramsey numbers of nested matchings", arXiv:2201.07637,
   https://arxiv.org/abs/2201.07637, DOI: https://doi.org/10.1016/j.disc.2022.113223. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.OrderedGraph.NestedMatching

/-!
# Counterexamples and Lower Bounds for `OR(NM_n^<, K_3^<)`

Formalization of the lower-bound constructions from Balko and Poljak,
*On off-diagonal ordered Ramsey numbers of nested matchings*, `arXiv:2201.07637`
(`main.tex`, lines 501–589), proved under standard Lean axioms:

1. For every `n ≥ 6`, the symmetric coloring `counterexampleGraph n` on `4 * n` vertices avoids
   a blue `K_3^<` and a red `NM_n^<` (via `n - 1` pairwise disjoint matrix routes), yielding
   `4 * n + 1 ≤ OR(NM_n^<, K_3^<)`.
2. Concrete 15-vertex (`chi1Graph`) and symmetric 19-vertex (`chi2Graph`) constructions avoiding
   blue `K_3^<` and red `NM_4^<` / `NM_5^<` respectively, yielding `16 ≤ OR(NM_4^<, K_3^<)` and
   `20 ≤ OR(NM_5^<, K_3^<)`.

## Main declarations

- **General `4 * n` construction (`n ≥ 6`)**: `isCounterexampleBlue`, `isCounterexampleBlue_def`,
  `isCounterexampleBlue_iff`, `counterexampleGraph`, `counterexampleGraph_def`,
  `counterexampleGraph_adj`, `reverseOrderedGraph_counterexampleGraph`,
  `orderedFree_top_three_compl_counterexampleGraph`,
  `orderedFree_nestedMatchingGraph_counterexampleGraph`, `four_mul_add_one_le_orderedRamseyNumber₂`.
- **Concrete 15- and 19-vertex constructions**: `chi1Blue`, `chi1Blue_def`, `chi1Graph`,
  `chi1Graph_def`, `chi1Graph_adj`, `orderedFree_top_three_compl_chi1Graph`,
  `orderedFree_nestedMatchingGraph_chi1Graph`,
  `sixteen_le_orderedRamseyNumber₂_nestedMatchingGraph_four_top_three`, `chi2Blue`, `chi2Blue_def`,
  `chi2Graph`, `chi2Graph_def`, `chi2Graph_adj`, `reverseOrderedGraph_chi2Graph`,
  `orderedFree_top_three_compl_chi2Graph`, `orderedFree_nestedMatchingGraph_chi2Graph`,
  `twenty_le_orderedRamseyNumber₂_nestedMatchingGraph_five_top_three`.

## Source correspondence

Source: `main.tex` (`arXiv:2201.07637`, Section 3.2, lines
501–589):
- Lines 505–552: `isCounterexampleBlue`, `counterexampleGraph`,
  `reverseOrderedGraph_counterexampleGraph`, `orderedFree_top_three_compl_counterexampleGraph`,
  `orderedFree_nestedMatchingGraph_counterexampleGraph`, `four_mul_add_one_le_orderedRamseyNumber₂`.
- Lines 557–589 & Figure 6 (`img/konstrukce15a19.pdf`): `chi1Blue`, `chi1Graph`, `chi2Blue`,
  `chi2Graph`, `reverseOrderedGraph_chi2Graph`, `orderedFree_top_three_compl_chi1Graph`,
  `orderedFree_top_three_compl_chi2Graph`, `orderedFree_nestedMatchingGraph_chi1Graph`,
  `orderedFree_nestedMatchingGraph_chi2Graph`,
  `sixteen_le_orderedRamseyNumber₂_nestedMatchingGraph_four_top_three`,
  `twenty_le_orderedRamseyNumber₂_nestedMatchingGraph_five_top_three`.

## Formalization Notes

None.
-/

@[expose] public section

open SimpleGraph

namespace Papers.arxiv_2201_07637

/-! ### 1. General polyline routes helper -/

section PolylineRoutes

private lemma ite_pos_of {α : Sort*} {c : Prop} [Decidable c] {a b : α} (hc : c) :
    (if c then a else b) = a := ite_eq_left_iff.mpr fun h ↦ absurd hc h

private lemma ite_neg_of {α : Sort*} {c : Prop} [Decidable c] {a b : α} (hc : ¬ c) :
    (if c then a else b) = b := ite_eq_right_iff.mpr fun h ↦ absurd h hc

private lemma apply_ite_prop {α : Sort*} (P : α → Prop) {c : Prop} [Decidable c] {a b : α}
    (ht : c → P a) (hf : ¬ c → P b) : P (if c then a else b) := by
  by_cases hc : c
  · rw [ite_pos_of hc]; exact ht hc
  · rw [ite_neg_of hc]; exact hf hc

private def IsValidPoly : List (ℕ × ℕ) → Prop
  | [] => False
  | [_] => True
  | (r₀, c₀) :: (r₁, c₁) :: rest =>
    r₀ + c₀ < r₁ + c₁ ∧ ((r₀ = r₁ ∧ c₀ < c₁) ∨ (c₀ = c₁ ∧ r₀ < r₁)) ∧
      IsValidPoly ((r₁, c₁) :: rest)

private lemma isValidPoly_cons_h {r c₀ c₁ : ℕ} {rest : List (ℕ × ℕ)} (hc : c₀ < c₁)
    (h : IsValidPoly ((r, c₁) :: rest)) : IsValidPoly ((r, c₀) :: (r, c₁) :: rest) :=
  ⟨by omega, Or.inl ⟨rfl, hc⟩, h⟩

private lemma isValidPoly_cons_v {r₀ r₁ c : ℕ} {rest : List (ℕ × ℕ)} (hr : r₀ < r₁)
    (h : IsValidPoly ((r₁, c) :: rest)) : IsValidPoly ((r₀, c) :: (r₁, c) :: rest) :=
  ⟨by omega, Or.inr ⟨rfl, hr⟩, h⟩

private def isValidPolyBool : List (ℕ × ℕ) → Bool
  | [] => false
  | [_] => true
  | (r₀, c₀) :: (r₁, c₁) :: rest =>
    Nat.blt (r₀ + c₀) (r₁ + c₁) &&
      ((r₀ == r₁ && Nat.blt c₀ c₁) || (c₀ == c₁ && Nat.blt r₀ r₁)) &&
      isValidPolyBool ((r₁, c₁) :: rest)

private lemma isValidPoly_of_bool :
    ∀ pts : List (ℕ × ℕ), isValidPolyBool pts = true → IsValidPoly pts
  | [], h => by simp [isValidPolyBool] at h
  | [_], _ => trivial
  | (r₀, c₀) :: (r₁, c₁) :: rest, h => by
    simp only [isValidPolyBool, Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, beq_iff_eq] at h
    exact ⟨h.1.1, h.1.2, isValidPoly_of_bool ((r₁, c₁) :: rest) h.2⟩

private def polyRow : List (ℕ × ℕ) → ℕ → ℕ
  | [], _ => 0
  | [(r, _)], _ => r
  | (r₀, c₀) :: (r₁, c₁) :: rest, s =>
    if s ≤ r₁ + c₁ then
      if r₀ = r₁ then r₀ else s - c₀
    else polyRow ((r₁, c₁) :: rest) s

private lemma polyRow_singleton (r c s : ℕ) : polyRow [(r, c)] s = r := rfl

private lemma polyRow_skip {r₀ c₀ r₁ c₁ : ℕ} {rest : List (ℕ × ℕ)} {s : ℕ}
    (h : r₁ + c₁ < s) :
    polyRow ((r₀, c₀) :: (r₁, c₁) :: rest) s = polyRow ((r₁, c₁) :: rest) s := by
  dsimp only [polyRow]; exact ite_neg_of (by omega)

private lemma polyRow_horiz {r₀ c₀ r₁ c₁ : ℕ} {rest : List (ℕ × ℕ)} {s : ℕ}
    (h : s ≤ r₁ + c₁ ∧ r₀ = r₁) :
    polyRow ((r₀, c₀) :: (r₁, c₁) :: rest) s = r₀ := by
  dsimp only [polyRow]; rw [ite_pos_of h.1, ite_pos_of h.2]

private lemma polyRow_vert {r₀ c₀ r₁ c₁ : ℕ} {rest : List (ℕ × ℕ)} {s : ℕ}
    (h : s ≤ r₁ + c₁ ∧ r₀ ≠ r₁) :
    polyRow ((r₀, c₀) :: (r₁, c₁) :: rest) s = s - c₀ := by
  dsimp only [polyRow]; rw [ite_pos_of h.1, ite_neg_of h.2]

private lemma poly_head_le_last : ∀ (pts : List (ℕ × ℕ)) (r₀ c₀ rl cl : ℕ),
    IsValidPoly ((r₀, c₀) :: pts) → ((r₀, c₀) :: pts).getLast? = some (rl, cl) →
    r₀ ≤ rl ∧ c₀ ≤ cl := by
  intro pts
  induction pts with
  | nil =>
    intro r₀ c₀ rl cl _ hlast
    simp only [List.getLast?_singleton, Option.some.injEq, Prod.mk.injEq] at hlast; omega
  | cons p rest ih =>
    intro r₀ c₀ rl cl hval hlast
    rcases p with ⟨r₁, c₁⟩
    rcases hval with ⟨_, hseg, hval'⟩
    have hlast' : ((r₁, c₁) :: rest).getLast? = some (rl, cl) := by
      simpa [List.getLast?_cons_cons] using hlast
    obtain ⟨hr, hc⟩ := ih r₁ c₁ rl cl hval' hlast'
    omega

private lemma polyRow_head (r₀ c₀ : ℕ) (rest : List (ℕ × ℕ))
    (hval : IsValidPoly ((r₀, c₀) :: rest)) :
    polyRow ((r₀, c₀) :: rest) (r₀ + c₀) = r₀ := by
  cases rest with
  | nil => rfl
  | cons p tail =>
    rcases p with ⟨r₁, c₁⟩; rcases hval with ⟨hs, hseg, _⟩
    dsimp only [polyRow]; split_ifs <;> omega

private lemma polyRow_last : ∀ (pts : List (ℕ × ℕ)) (rl cl : ℕ),
    IsValidPoly pts → pts.getLast? = some (rl, cl) → polyRow pts (rl + cl) = rl
  | [], _, _, hval, _ => False.elim hval
  | [(_, _)], rl, cl, _, hlast => by
    simp only [List.getLast?_singleton, Option.some.injEq, Prod.mk.injEq] at hlast
    dsimp only [polyRow]; exact hlast.1
  | (r₀, c₀) :: (r₁, c₁) :: rest, rl, cl, hval, hlast => by
    rcases hval with ⟨_, hseg, hval'⟩
    have hlast' : ((r₁, c₁) :: rest).getLast? = some (rl, cl) := by
      simpa [List.getLast?_cons_cons] using hlast
    cases rest with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq, Prod.mk.injEq] at hlast'
      dsimp only [polyRow]; split_ifs <;> omega
    | cons p₂ rest' =>
      rcases p₂ with ⟨r₂, c₂⟩
      have h12 : r₁ + c₁ < r₂ + c₂ := hval'.1
      have h2l := poly_head_le_last rest' r₂ c₂ rl cl hval'.2.2
        (by simpa [List.getLast?_cons_cons] using hlast')
      rw [polyRow_skip (by omega)]
      exact polyRow_last ((r₁, c₁) :: (r₂, c₂) :: rest') rl cl hval' hlast'

private lemma polyRow_bounds : ∀ (pts : List (ℕ × ℕ)) (r₀ c₀ rl cl s : ℕ),
    IsValidPoly ((r₀, c₀) :: pts) → ((r₀, c₀) :: pts).getLast? = some (rl, cl) →
    r₀ + c₀ ≤ s → s ≤ rl + cl →
    r₀ ≤ polyRow ((r₀, c₀) :: pts) s ∧ c₀ ≤ s - polyRow ((r₀, c₀) :: pts) s ∧
      polyRow ((r₀, c₀) :: pts) s ≤ rl ∧ s - polyRow ((r₀, c₀) :: pts) s ≤ cl ∧
      polyRow ((r₀, c₀) :: pts) s ≤ s := by
  intro pts
  induction pts with
  | nil =>
    intro r₀ c₀ rl cl s _ hlast hs1 hs2
    simp only [List.getLast?_singleton, Option.some.injEq, Prod.mk.injEq] at hlast
    dsimp only [polyRow]; omega
  | cons p rest ih =>
    intro r₀ c₀ rl cl s hval hlast hs1 hs2
    rcases p with ⟨r₁, c₁⟩
    rcases hval with ⟨hs, hseg, hval'⟩
    have hlast' : ((r₁, c₁) :: rest).getLast? = some (rl, cl) := by
      simpa [List.getLast?_cons_cons] using hlast
    have h1l := poly_head_le_last rest r₁ c₁ rl cl hval' hlast'
    dsimp only [polyRow]; split_ifs <;> try omega
    obtain ⟨hr1, hc1, hr2, hc2, hle⟩ := ih r₁ c₁ rl cl s hval' hlast' (by omega) hs2
    omega

private lemma polyRow_step : ∀ (pts : List (ℕ × ℕ)) (r₀ c₀ rl cl s : ℕ),
    IsValidPoly ((r₀, c₀) :: pts) → ((r₀, c₀) :: pts).getLast? = some (rl, cl) →
    r₀ + c₀ ≤ s → s < rl + cl →
    polyRow ((r₀, c₀) :: pts) (s + 1) = polyRow ((r₀, c₀) :: pts) s ∨
      polyRow ((r₀, c₀) :: pts) (s + 1) = polyRow ((r₀, c₀) :: pts) s + 1 := by
  intro pts
  induction pts with
  | nil =>
    intro r₀ c₀ rl cl s _ hlast hs1 hs2
    simp only [List.getLast?_singleton, Option.some.injEq, Prod.mk.injEq] at hlast; omega
  | cons p rest ih =>
    intro r₀ c₀ rl cl s hval hlast hs1 hs2
    rcases p with ⟨r₁, c₁⟩
    rcases hval with ⟨hs, hseg, hval'⟩
    have hlast' : ((r₁, c₁) :: rest).getLast? = some (rl, cl) := by
      simpa [List.getLast?_cons_cons] using hlast
    by_cases hle1 : s + 1 ≤ r₁ + c₁
    · have hle0 : s ≤ r₁ + c₁ := by omega
      dsimp only [polyRow]; rw [ite_pos_of hle1, ite_pos_of hle0]; split_ifs <;> omega
    · by_cases hle0 : s ≤ r₁ + c₁
      · cases rest with
        | nil =>
          simp only [List.getLast?_singleton, Option.some.injEq, Prod.mk.injEq] at hlast'; omega
        | cons p₂ rest' =>
          rcases p₂ with ⟨r₂, c₂⟩; rcases hval' with ⟨hs12, hseg12, _⟩
          have hle2 : s + 1 ≤ r₂ + c₂ := by omega
          dsimp only [polyRow]; rw [ite_neg_of hle1, ite_pos_of hle0]
          rw [ite_pos_of hle2]; split_ifs <;> omega
      · dsimp only [polyRow]; rw [ite_neg_of hle1, ite_neg_of hle0]
        exact ih r₁ c₁ rl cl s hval' hlast' (by omega) hs2

private def polyRouteSet (N k : ℕ) (pts : List (ℕ × ℕ)) : Set (Fin N × Fin N) :=
  { p | 2 * k ≤ p.1.1 + p.2.1 ∧ p.1.1 + p.2.1 ≤ 2 * N - 2 - 2 * k ∧
    p.1.1 = polyRow pts (p.1.1 + p.2.1) }

private lemma isMatrixRoute_polyRouteSet {N k : ℕ} (hk : 2 * k < N)
    (pts : List (ℕ × ℕ)) (hval : IsValidPoly pts)
    (hhead : pts.head? = some (k, k))
    (hlast : pts.getLast? = some (N - 1 - k, N - 1 - k)) :
    IsMatrixRoute N k (polyRouteSet N k pts) := by
  cases pts with
  | nil => exact False.elim hval
  | cons p₀ rest =>
    simp only [List.head?_cons, Option.some.injEq] at hhead; subst p₀
    have hb : ∀ s, 2 * k ≤ s → s ≤ 2 * N - 2 - 2 * k →
        polyRow ((k, k) :: rest) s < N ∧ s - polyRow ((k, k) :: rest) s < N ∧
        polyRow ((k, k) :: rest) s ≤ s := fun s hs1 hs2 ↦ by
      obtain ⟨_, _, h1, h2, h3⟩ := polyRow_bounds rest k k (N - 1 - k) (N - 1 - k) s
        hval hlast (by omega) (by omega)
      omega
    let path : Fin (2 * N - 4 * k - 1) → Fin N × Fin N := fun t ↦
      let s := 2 * k + t.1
      have hbounds := hb s (by omega) (by omega)
      (⟨polyRow ((k, k) :: rest) s, hbounds.1⟩, ⟨s - polyRow ((k, k) :: rest) s, hbounds.2.1⟩)
    refine isMatrixRoute_iff.mpr ⟨hk, path, ?_, ?_, ?_, ?_⟩
    · have hh := polyRow_head k k rest hval
      ext <;> dsimp [path]
      · rw [show 2 * k = k + k by omega, hh]
      · rw [show 2 * k = k + k by omega, hh]; omega
    · have hl := polyRow_last ((k, k) :: rest) (N - 1 - k) (N - 1 - k) hval hlast
      have heq : 2 * k + (2 * N - 4 * k - 2) = (N - 1 - k) + (N - 1 - k) := by omega
      ext <;> dsimp [path] <;> rw [heq, hl]; omega
    · intro t ht
      have hst := polyRow_step rest k k (N - 1 - k) (N - 1 - k) (2 * k + t)
        hval hlast (by omega) (by omega)
      have hb0 := hb (2 * k + t) (by omega) (by omega)
      have hb1 := hb (2 * k + t + 1) (by omega) (by omega)
      rcases hst with h | h
      · refine Or.inr ⟨Fin.ext ?_, ?_⟩
        · dsimp [path]; rw [show 2 * k + (t + 1) = 2 * k + t + 1 by omega, h]
        · dsimp [path]; rw [show 2 * k + (t + 1) = 2 * k + t + 1 by omega, h]; omega
      · refine Or.inl ⟨?_, Fin.ext ?_⟩
        · dsimp [path]; rw [show 2 * k + (t + 1) = 2 * k + t + 1 by omega, h]
        · dsimp [path]; rw [show 2 * k + (t + 1) = 2 * k + t + 1 by omega, h]; omega
    · ext ⟨u, v⟩
      simp only [polyRouteSet, Set.mem_ofPred_eq, Set.mem_range]
      refine ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨u.1 + v.1 - 2 * k, by omega⟩, ?_⟩, fun ⟨t, ht⟩ ↦ ?_⟩
      · ext <;> dsimp [path] <;> rw [show 2 * k + (u.1 + v.1 - 2 * k) = u.1 + v.1 by omega] <;>
          omega
      · have hb0 := hb (2 * k + t.1) (by omega) (by omega)
        have hu : u.1 = polyRow ((k, k) :: rest) (2 * k + t.1) := by
          simpa [path] using congrArg (fun x : Fin N × Fin N ↦ x.1.1) ht.symm
        have hv : v.1 = 2 * k + t.1 - polyRow ((k, k) :: rest) (2 * k + t.1) := by
          simpa [path] using congrArg (fun x : Fin N × Fin N ↦ x.2.1) ht.symm
        have huv : u.1 + v.1 = 2 * k + t.1 := by omega
        rw [huv]; exact ⟨by omega, by omega, hu⟩

private lemma disjoint_polyRouteSet {N k₁ k₂ : ℕ} {pts₁ pts₂ : List (ℕ × ℕ)}
    (hlt : ∀ s, 2 * k₂ ≤ s → s ≤ 2 * N - 2 - 2 * k₂ → polyRow pts₁ s < polyRow pts₂ s) :
    Disjoint (polyRouteSet N k₁ pts₁) (polyRouteSet N k₂ pts₂) := by
  rw [Set.disjoint_left]
  rintro ⟨u, v⟩ ⟨_, _, h1⟩ ⟨hk1, hk2, h2⟩
  have := hlt (u.1 + v.1) hk1 hk2; dsimp at h1 h2; omega

end PolylineRoutes

/-! ### 2. General `4 * n` construction (`6 ≤ n`) -/

section GeneralConstruction

/-- The 1-indexed blue edge predicate for the `4 * n`-vertex counterexample graph (`6 ≤ n`),
decomposing blue edges into `S ∪ L ∪ R₁ ∪ R₂ ∪ {e₁, e₂}`. -/
def isCounterexampleBlue (n i j : ℕ) : Prop :=
  ((4 ≤ i ∧ i ≤ 2 * n - 3) ∧ (2 * n + 4 ≤ j ∧ j ≤ 4 * n - 3)) ∨
  (((i = 1 ∨ i = 2) ∧ (2 * n + 4 ≤ j ∧ j ≤ 4 * n)) ∨
    ((1 ≤ i ∧ i ≤ 2 * n - 3) ∧ (j = 4 * n - 1 ∨ j = 4 * n))) ∨
  ((3 ≤ i ∧ i ≤ 9) ∧ (2 * n - 2 ≤ j ∧ j ≤ 2 * n)) ∨
  ((2 * n + 1 ≤ i ∧ i ≤ 2 * n + 3) ∧ (4 * n - 8 ≤ j ∧ j ≤ 4 * n - 2)) ∨
  (i = 3 ∧ j = 2 * n + 1) ∨
  (i = 2 * n ∧ j = 4 * n - 2)

/-- Decidability of `isCounterexampleBlue`. -/
instance instDecidableIsCounterexampleBlue (n i j : ℕ) :
    Decidable (isCounterexampleBlue n i j) := by
  unfold isCounterexampleBlue; infer_instance

/-- Definitional expansion of `isCounterexampleBlue`. -/
theorem isCounterexampleBlue_def (n i j : ℕ) :
    isCounterexampleBlue n i j = (
      ((4 ≤ i ∧ i ≤ 2 * n - 3) ∧ (2 * n + 4 ≤ j ∧ j ≤ 4 * n - 3)) ∨
      (((i = 1 ∨ i = 2) ∧ (2 * n + 4 ≤ j ∧ j ≤ 4 * n)) ∨
        ((1 ≤ i ∧ i ≤ 2 * n - 3) ∧ (j = 4 * n - 1 ∨ j = 4 * n))) ∨
      ((3 ≤ i ∧ i ≤ 9) ∧ (2 * n - 2 ≤ j ∧ j ≤ 2 * n)) ∨
      ((2 * n + 1 ≤ i ∧ i ≤ 2 * n + 3) ∧ (4 * n - 8 ≤ j ∧ j ≤ 4 * n - 2)) ∨
      (i = 3 ∧ j = 2 * n + 1) ∨
      (i = 2 * n ∧ j = 4 * n - 2)) := rfl

/-- Characterization of `isCounterexampleBlue`. -/
@[simp, grind =]
theorem isCounterexampleBlue_iff {n i j : ℕ} :
    isCounterexampleBlue n i j ↔
      ((4 ≤ i ∧ i ≤ 2 * n - 3) ∧ (2 * n + 4 ≤ j ∧ j ≤ 4 * n - 3)) ∨
      (((i = 1 ∨ i = 2) ∧ (2 * n + 4 ≤ j ∧ j ≤ 4 * n)) ∨
        ((1 ≤ i ∧ i ≤ 2 * n - 3) ∧ (j = 4 * n - 1 ∨ j = 4 * n))) ∨
      ((3 ≤ i ∧ i ≤ 9) ∧ (2 * n - 2 ≤ j ∧ j ≤ 2 * n)) ∨
      ((2 * n + 1 ≤ i ∧ i ≤ 2 * n + 3) ∧ (4 * n - 8 ≤ j ∧ j ≤ 4 * n - 2)) ∨
      (i = 3 ∧ j = 2 * n + 1) ∨
      (i = 2 * n ∧ j = 4 * n - 2) := Iff.rfl

/-- The red ordered graph on `Fin (4 * n)` avoiding `NM_n^<` in red and `K_3^<` in blue
for `6 ≤ n`. -/
def counterexampleGraph (n : ℕ) : SimpleGraph (Fin (4 * n)) where
  Adj u v := u ≠ v ∧ ¬ isCounterexampleBlue n (min u.1 v.1 + 1) (max u.1 v.1 + 1)
  symm.symm _ _ h := ⟨h.1.symm, by simpa only [min_comm, max_comm] using h.2⟩
  loopless.irrefl _ h := h.1 rfl

/-- Decidability of adjacency in `counterexampleGraph`. -/
instance instDecidableRelCounterexampleGraphAdj (n : ℕ) :
    DecidableRel (counterexampleGraph n).Adj :=
  fun u v ↦ inferInstanceAs
    (Decidable (u ≠ v ∧ ¬ isCounterexampleBlue n (min u.1 v.1 + 1) (max u.1 v.1 + 1)))

/-- Definitional expansion of `counterexampleGraph`. -/
theorem counterexampleGraph_def (n : ℕ) :
    counterexampleGraph n =
      SimpleGraph.mk
        (fun u v : Fin (4 * n) ↦
          u ≠ v ∧ ¬ isCounterexampleBlue n (min u.1 v.1 + 1) (max u.1 v.1 + 1))
        ⟨fun _ _ h ↦ ⟨h.1.symm, by simpa only [min_comm, max_comm] using h.2⟩⟩
        ⟨fun _ h ↦ h.1 rfl⟩ := rfl

/-- Characterization of adjacency in `counterexampleGraph`. -/
@[simp, grind =]
theorem counterexampleGraph_adj {n : ℕ} {u v : Fin (4 * n)} :
    (counterexampleGraph n).Adj u v ↔
      u ≠ v ∧ ¬ isCounterexampleBlue n (min u.1 v.1 + 1) (max u.1 v.1 + 1) := Iff.rfl

private lemma isCounterexampleBlue_rev_mp {n i j : ℕ} (hn : 6 ≤ n) (hi : 1 ≤ i)
    (hij : i < j) (hj : j ≤ 4 * n)
    (h : isCounterexampleBlue n (4 * n + 1 - j) (4 * n + 1 - i)) :
    isCounterexampleBlue n i j := by
  simp only [isCounterexampleBlue_iff] at h ⊢
  rcases h with hS | (hL1 | hL2) | hR1 | hR2 | he1 | he2
  · exact Or.inl (by omega)
  · exact Or.inr (Or.inl (Or.inr (by omega)))
  · exact Or.inr (Or.inl (Or.inl (by omega)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
  · exact Or.inr (Or.inr (Or.inl (by omega)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))

private lemma isCounterexampleBlue_rev_iff {n i j : ℕ} (hn : 6 ≤ n) (hi : 1 ≤ i)
    (hij : i < j) (hj : j ≤ 4 * n) :
    isCounterexampleBlue n (4 * n + 1 - j) (4 * n + 1 - i) ↔ isCounterexampleBlue n i j := by
  refine ⟨isCounterexampleBlue_rev_mp hn hi hij hj, fun h ↦ ?_⟩
  refine isCounterexampleBlue_rev_mp hn (i := 4 * n + 1 - j) (j := 4 * n + 1 - i)
    (by omega) (by omega) (by omega) ?_
  rwa [show 4 * n + 1 - (4 * n + 1 - i) = i by omega,
    show 4 * n + 1 - (4 * n + 1 - j) = j by omega]

/-- For `6 ≤ n`, the coloring `counterexampleGraph n` is symmetric under vertex-order reversal. -/
theorem reverseOrderedGraph_counterexampleGraph {n : ℕ} (hn : 6 ≤ n) :
    reverseOrderedGraph (counterexampleGraph n) = counterexampleGraph n := by
  ext u v
  simp only [reverseOrderedGraph_adj, counterexampleGraph_adj, Fin.val_rev, ne_eq, Fin.rev_inj]
  refine and_congr_right fun hne ↦ not_congr ?_
  rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
  · rw [show min (4 * n - (u.1 + 1)) (4 * n - (v.1 + 1)) + 1 = 4 * n + 1 - (v.1 + 1) by omega,
      show max (4 * n - (u.1 + 1)) (4 * n - (v.1 + 1)) + 1 = 4 * n + 1 - (u.1 + 1) by omega,
      min_eq_left hlt.le, max_eq_right hlt.le]
    exact isCounterexampleBlue_rev_iff hn (by omega) (by omega) (by omega)
  · rw [show min (4 * n - (u.1 + 1)) (4 * n - (v.1 + 1)) + 1 = 4 * n + 1 - (u.1 + 1) by omega,
      show max (4 * n - (u.1 + 1)) (4 * n - (v.1 + 1)) + 1 = 4 * n + 1 - (v.1 + 1) by omega,
      min_eq_right hlt.le, max_eq_left hlt.le]
    exact isCounterexampleBlue_rev_iff hn (by omega) (by omega) (by omega)

private lemma no_blue_triangle_e1 {n a b c : ℕ} (hn : 6 ≤ n)
    (ha : 1 ≤ a) (hab : a < b) (hbc : b < c) (hc : c ≤ 4 * n)
    (h1 : isCounterexampleBlue n a b) (h2 : isCounterexampleBlue n a c)
    (h3 : isCounterexampleBlue n b c)
    (he : (a = 3 ∧ b = 2 * n + 1) ∨ (a = 3 ∧ c = 2 * n + 1) ∨ (b = 3 ∧ c = 2 * n + 1)) :
    False := by
  simp only [isCounterexampleBlue_iff] at h1 h2 h3
  rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rcases h3 with h3 | (h3 | h3) | h3 | h3 | h3 | h3 <;> omega
  · rcases h1 with h1 | (h1 | h1) | h1 | h1 | h1 | h1 <;> omega
  · rcases h1 with h1 | (h1 | h1) | h1 | h1 | h1 | h1 <;> omega

private lemma isCounterexampleBlue_bounds {n x y : ℕ} (hn : 6 ≤ n)
    (h : isCounterexampleBlue n x y)
    (he1 : ¬ (x = 3 ∧ y = 2 * n + 1)) (he2 : ¬ (x = 2 * n ∧ y = 4 * n - 2)) :
    (x ≤ 2 * n - 3 ∨ (2 * n + 1 ≤ x ∧ x ≤ 2 * n + 3)) ∧
      ((2 * n - 2 ≤ y ∧ y ≤ 2 * n) ∨ 2 * n + 4 ≤ y) := by
  simp only [isCounterexampleBlue_iff] at h
  rcases h with hS | (hL1 | hL2) | hR1 | hR2 | h1 | h2
  · exact ⟨Or.inl (by omega), Or.inr (by omega)⟩
  · exact ⟨Or.inl (by omega), Or.inr (by omega)⟩
  · exact ⟨Or.inl (by omega), Or.inr (by omega)⟩
  · exact ⟨Or.inl (by omega), Or.inl (by omega)⟩
  · exact ⟨Or.inr (by omega), Or.inr (by omega)⟩
  · exact absurd h1 he1
  · exact absurd h2 he2

private lemma no_blue_triangle_aux {n a b c : ℕ} (hn : 6 ≤ n)
    (ha : 1 ≤ a) (hab : a < b) (hbc : b < c) (hc : c ≤ 4 * n)
    (h1 : isCounterexampleBlue n a b) (h2 : isCounterexampleBlue n a c)
    (h3 : isCounterexampleBlue n b c) : False := by
  have he1 : ¬ ((a = 3 ∧ b = 2 * n + 1) ∨ (a = 3 ∧ c = 2 * n + 1) ∨
      (b = 3 ∧ c = 2 * n + 1)) := fun h ↦
    no_blue_triangle_e1 hn ha hab hbc hc h1 h2 h3 h
  have h1' := (isCounterexampleBlue_rev_iff hn ha hab (by omega)).mpr h1
  have h2' := (isCounterexampleBlue_rev_iff hn ha (hab.trans hbc) hc).mpr h2
  have h3' := (isCounterexampleBlue_rev_iff hn (by omega) hbc hc).mpr h3
  have he2 : ¬ ((a = 2 * n ∧ b = 4 * n - 2) ∨ (a = 2 * n ∧ c = 4 * n - 2) ∨
      (b = 2 * n ∧ c = 4 * n - 2)) := fun h ↦ by
    apply no_blue_triangle_e1 hn (a := 4 * n + 1 - c) (b := 4 * n + 1 - b)
      (c := 4 * n + 1 - a) (by omega) (by omega) (by omega) (by omega) h3' h2' h1'
    omega
  have hb1 := (isCounterexampleBlue_bounds hn h1 (fun h ↦ he1 (Or.inl h))
    (fun h ↦ he2 (Or.inl h))).2
  have hb3 := (isCounterexampleBlue_bounds hn h3 (fun h ↦ he1 (Or.inr (Or.inr h)))
    (fun h ↦ he2 (Or.inr (Or.inr h)))).1
  omega

/-- For `6 ≤ n`, the complement of `counterexampleGraph n` is ordered triangle-free. -/
theorem orderedFree_top_three_compl_counterexampleGraph {n : ℕ} (hn : 6 ≤ n) :
    (⊤ : SimpleGraph (Fin 3)).OrderedFree (counterexampleGraph n)ᶜ := by
  rintro ⟨f⟩
  have h01 : (counterexampleGraph n)ᶜ.Adj (f 0) (f 1) := f.map_adj (by decide)
  have h02 : (counterexampleGraph n)ᶜ.Adj (f 0) (f 2) := f.map_adj (by decide)
  have h12 : (counterexampleGraph n)ᶜ.Adj (f 1) (f 2) := f.map_adj (by decide)
  have hf01 : (f 0).1 < (f 1).1 := f.strictMono (by decide)
  have hf12 : (f 1).1 < (f 2).1 := f.strictMono (by decide)
  simp only [compl_adj, counterexampleGraph_adj, not_and, not_not] at h01 h02 h12
  have hb01 := h01.2 h01.1; have hb02 := h02.2 h02.1; have hb12 := h12.2 h12.1
  rw [min_eq_left hf01.le, max_eq_right hf01.le] at hb01
  rw [min_eq_left (hf01.trans hf12).le, max_eq_right (hf01.trans hf12).le] at hb02
  rw [min_eq_left hf12.le, max_eq_right hf12.le] at hb12
  exact no_blue_triangle_aux hn (by omega) (by omega) (by omega) (by omega) hb01 hb02 hb12

private def ptsOne (n : ℕ) : List (ℕ × ℕ) :=
  [(0, 0), (0, 2 * n + 2), (2, 2 * n + 2), (2, 4 * n - 3), (2 * n - 3, 4 * n - 3),
    (2 * n - 3, 4 * n - 1), (4 * n - 1, 4 * n - 1)]

private def ptsTwo (n : ℕ) : List (ℕ × ℕ) :=
  [(1, 1), (1, 2 * n + 1), (3, 2 * n + 1), (3, 2 * n + 2), (2 * n - 3, 2 * n + 2),
    (2 * n - 3, 4 * n - 4), (2 * n - 2, 4 * n - 4), (2 * n - 2, 4 * n - 2),
    (4 * n - 2, 4 * n - 2)]

private def ptsThree (n : ℕ) : List (ℕ × ℕ) :=
  [(2, 2), (2, 2 * n - 4), (3, 2 * n - 4), (3, 2 * n), (4, 2 * n), (4, 2 * n + 1),
    (2 * n - 2, 2 * n + 1), (2 * n - 2, 4 * n - 5), (2 * n - 1, 4 * n - 5),
    (2 * n - 1, 4 * n - 4), (2 * n + 3, 4 * n - 4), (2 * n + 3, 4 * n - 3),
    (4 * n - 3, 4 * n - 3)]

private def ptsFour (n : ℕ) : List (ℕ × ℕ) :=
  [(3, 3), (3, 2 * n - 5), (4, 2 * n - 5), (4, 2 * n - 4), (5, 2 * n - 4), (5, 2 * n),
    (2 * n - 1, 2 * n), (2 * n - 1, 4 * n - 6), (2 * n + 3, 4 * n - 6),
    (2 * n + 3, 4 * n - 5), (2 * n + 4, 4 * n - 5), (2 * n + 4, 4 * n - 4),
    (4 * n - 4, 4 * n - 4)]

private def ptsFive (n k : ℕ) : List (ℕ × ℕ) :=
  [(k, k), (k, 2 * n - k - 2), (k + 1, 2 * n - k - 2), (k + 1, 2 * n - k - 1),
    (k + 2, 2 * n - k - 1), (k + 2, 2 * n - k), (k + 5, 2 * n - k), (k + 5, 2 * n + 3 - k),
    (2 * n + k - 4, 2 * n + 3 - k), (2 * n + k - 4, 4 * n - 6 - k),
    (2 * n + k - 1, 4 * n - 6 - k), (2 * n + k - 1, 4 * n - 3 - k),
    (2 * n + k, 4 * n - 3 - k), (2 * n + k, 4 * n - 2 - k),
    (2 * n + k + 1, 4 * n - 2 - k), (2 * n + k + 1, 4 * n - 1 - k),
    (4 * n - 1 - k, 4 * n - 1 - k)]

private def cePts : ℕ → ℕ → List (ℕ × ℕ)
  | n, 0 => ptsOne n
  | n, 1 => ptsTwo n
  | n, 2 => ptsThree n
  | n, 3 => ptsFour n
  | n, k => ptsFive n k

private lemma cePts_of_four_le {n k : ℕ} (hk : 4 ≤ k) : cePts n k = ptsFive n k := by
  rcases k with _ | _ | _ | _ | k <;> [omega; omega; omega; omega; rfl]

private def ceProfile (n s : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ :=
  if s ≤ 2 * n - 2 then (0, 1, 2, 3, 0)
  else if s ≤ 2 * n - 1 then (0, 1, s - (2 * n - 4), s - (2 * n - 5), s - (2 * n - 2))
  else if s ≤ 2 * n then (0, 1, 3, 4, 1)
  else if s ≤ 2 * n + 1 then (0, 1, 3, s - (2 * n - 4), s - (2 * n - 1))
  else if s ≤ 2 * n + 2 then (0, 1, 3, 5, 2)
  else if s ≤ 2 * n + 3 then (s - (2 * n + 2), s - (2 * n + 1), 3, 5, s - 2 * n)
  else if s ≤ 2 * n + 4 then (s - (2 * n + 2), s - (2 * n + 1), s - 2 * n, 5, s - 2 * n)
  else if s ≤ 2 * n + 5 then (2, 3, 4, 5, s - 2 * n)
  else if s ≤ 2 * n + 8 then (2, s - (2 * n + 2), s - (2 * n + 1), s - 2 * n, 5)
  else if s ≤ 4 * n - 1 then (2, s - (2 * n + 2), s - (2 * n + 1), s - 2 * n, s - (2 * n + 3))
  else if s ≤ 6 * n - 10 then (s - (4 * n - 3), 2 * n - 3, 2 * n - 2, 2 * n - 1, 2 * n - 4)
  else if s ≤ 6 * n - 7 then (s - (4 * n - 3), 2 * n - 3, 2 * n - 2, 2 * n - 1, s - (4 * n - 6))
  else if s ≤ 6 * n - 6 then
    (s - (4 * n - 3), s - (4 * n - 4), s - (4 * n - 5), s - (4 * n - 6), 2 * n - 1)
  else if s ≤ 6 * n - 5 then (2 * n - 3, 2 * n - 2, 2 * n - 1, s - (4 * n - 6), 2 * n - 1)
  else if s ≤ 6 * n - 4 then (2 * n - 3, 2 * n - 2, s - (4 * n - 4), s - (4 * n - 6), 2 * n - 1)
  else if s ≤ 6 * n - 3 then
    (s - (4 * n - 1), s - (4 * n - 2), s - (4 * n - 4), s - (4 * n - 6), s - (4 * n - 3))
  else if s ≤ 6 * n - 2 then (s - (4 * n - 1), s - (4 * n - 2), s - (4 * n - 4), 2 * n + 3, 2 * n)
  else if s ≤ 6 * n - 1 then
    (s - (4 * n - 1), s - (4 * n - 2), s - (4 * n - 4), s - (4 * n - 5), s - (4 * n - 2))
  else if s ≤ 6 * n then (s - (4 * n - 1), s - (4 * n - 2), 2 * n + 3, 2 * n + 4, 2 * n + 1)
  else (s - (4 * n - 1), s - (4 * n - 2), s - (4 * n - 3), s - (4 * n - 4), s - (4 * n - 1))

private lemma polyRow_ptsOne_eq {n s : ℕ} (hn : 6 ≤ n) (hs : s ≤ 8 * n - 2) :
    polyRow (ptsOne n) s = (ceProfile n s).1 := by
  let P : ℕ × ℕ × ℕ × ℕ × ℕ → Prop := fun p ↦ polyRow (ptsOne n) s = p.1
  change P _; dsimp only [ceProfile]
  repeat (refine apply_ite_prop P (fun _ ↦ ?_) (fun _ ↦ ?_); swap)
  all_goals
    dsimp only [P, ptsOne]
    repeat
      (first
        | rw [polyRow_horiz (by omega)]
        | rw [polyRow_vert (by omega)]
        | rw [polyRow_skip (by omega)])

private lemma polyRow_ptsTwo_eq {n s : ℕ} (hn : 6 ≤ n) (hs : s ≤ 8 * n - 4) :
    polyRow (ptsTwo n) s = (ceProfile n s).2.1 := by
  let P : ℕ × ℕ × ℕ × ℕ × ℕ → Prop := fun p ↦ polyRow (ptsTwo n) s = p.2.1
  change P _; dsimp only [ceProfile]
  repeat (refine apply_ite_prop P (fun _ ↦ ?_) (fun _ ↦ ?_); swap)
  all_goals
    dsimp only [P, ptsTwo]
    repeat
      (first
        | rw [polyRow_horiz (by omega)]
        | rw [polyRow_vert (by omega)]
        | rw [polyRow_skip (by omega)])

private lemma polyRow_ptsThree_eq {n s : ℕ} (hn : 6 ≤ n) (hs : s ≤ 8 * n - 6) :
    polyRow (ptsThree n) s = (ceProfile n s).2.2.1 := by
  let P : ℕ × ℕ × ℕ × ℕ × ℕ → Prop := fun p ↦ polyRow (ptsThree n) s = p.2.2.1
  change P _; dsimp only [ceProfile]
  repeat (refine apply_ite_prop P (fun _ ↦ ?_) (fun _ ↦ ?_); swap)
  all_goals
    dsimp only [P, ptsThree]
    repeat
      (first
        | rw [polyRow_horiz (by omega)]
        | rw [polyRow_vert (by omega)]
        | rw [polyRow_skip (by omega)])

private lemma polyRow_ptsFour_eq {n s : ℕ} (hn : 6 ≤ n) (hs : s ≤ 8 * n - 8) :
    polyRow (ptsFour n) s = (ceProfile n s).2.2.2.1 := by
  let P : ℕ × ℕ × ℕ × ℕ × ℕ → Prop := fun p ↦ polyRow (ptsFour n) s = p.2.2.2.1
  change P _; dsimp only [ceProfile]
  repeat (refine apply_ite_prop P (fun _ ↦ ?_) (fun _ ↦ ?_); swap)
  all_goals
    dsimp only [P, ptsFour]
    repeat
      (first
        | rw [polyRow_horiz (by omega)]
        | rw [polyRow_vert (by omega)]
        | rw [polyRow_skip (by omega)])

private lemma polyRow_ptsFive_eq {n k s : ℕ} (hn : 6 ≤ n) (hk1 : 4 ≤ k) (hk2 : k ≤ n - 2)
    (hs : s ≤ 8 * n - 2 - 2 * k) :
    polyRow (ptsFive n k) s = k + (ceProfile n s).2.2.2.2 := by
  let P : ℕ × ℕ × ℕ × ℕ × ℕ → Prop := fun p ↦ polyRow (ptsFive n k) s = k + p.2.2.2.2
  change P _; dsimp only [ceProfile]
  repeat (refine apply_ite_prop P (fun _ ↦ ?_) (fun _ ↦ ?_); swap)
  all_goals
    dsimp only [P, ptsFive]
    repeat
      (first
        | rw [polyRow_horiz (by omega)]
        | rw [polyRow_vert (by omega)]
        | rw [polyRow_skip (by omega)])
  all_goals omega

private lemma isValidPoly_cePts {n k : ℕ} (hn : 6 ≤ n) (hk : k ≤ n - 2) :
    IsValidPoly (cePts n k) := by
  rcases k with _ | _ | _ | _ | k <;>
    dsimp only [cePts, ptsOne, ptsTwo, ptsThree, ptsFour, ptsFive] <;>
    repeat (first | exact trivial | (apply isValidPoly_cons_h; omega) |
      (apply isValidPoly_cons_v; omega))

private lemma cePts_head {n k : ℕ} : (cePts n k).head? = some (k, k) := by
  rcases k with _ | _ | _ | _ | k <;> rfl

private lemma cePts_getLast {n k : ℕ} (hn : 6 ≤ n) (hk : k ≤ n - 2) :
    (cePts n k).getLast? = some (4 * n - 1 - k, 4 * n - 1 - k) := by
  rcases k with _ | _ | _ | _ | k <;>
    simp [cePts, ptsOne, ptsTwo, ptsThree, ptsFour, ptsFive] <;> omega

private lemma ceProfile_lt {n s : ℕ} (hn : 6 ≤ n) :
    (fun p : ℕ × ℕ × ℕ × ℕ × ℕ ↦
      p.1 < p.2.1 ∧ p.2.1 < p.2.2.1 ∧ p.2.2.1 < p.2.2.2.1 ∧ p.2.2.2.1 < 4 + p.2.2.2.2)
      (ceProfile n s) := by
  dsimp only [ceProfile]
  let P : ℕ × ℕ × ℕ × ℕ × ℕ → Prop := fun p ↦
    p.1 < p.2.1 ∧ p.2.1 < p.2.2.1 ∧ p.2.2.1 < p.2.2.2.1 ∧ p.2.2.2.1 < 4 + p.2.2.2.2
  change P _
  repeat (refine apply_ite_prop P (fun _ ↦ ?_) (fun _ ↦ ?_); swap)
  all_goals (dsimp only [P]; omega)

private lemma polyRow_cePts_lt_succ {n k s : ℕ} (hn : 6 ≤ n) (hk : k + 1 ≤ n - 2)
    (hs1 : 2 * (k + 1) ≤ s) (hs2 : s ≤ 8 * n - 2 - 2 * (k + 1)) :
    polyRow (cePts n k) s < polyRow (cePts n (k + 1)) s := by
  have hlt := ceProfile_lt (s := s) hn
  dsimp only at hlt
  rcases k with _ | _ | _ | _ | k
  · change polyRow (ptsOne n) s < polyRow (ptsTwo n) s
    rw [polyRow_ptsOne_eq hn (by omega), polyRow_ptsTwo_eq hn (by omega)]
    exact hlt.1
  · change polyRow (ptsTwo n) s < polyRow (ptsThree n) s
    rw [polyRow_ptsTwo_eq hn (by omega), polyRow_ptsThree_eq hn (by omega)]
    exact hlt.2.1
  · change polyRow (ptsThree n) s < polyRow (ptsFour n) s
    rw [polyRow_ptsThree_eq hn (by omega), polyRow_ptsFour_eq hn (by omega)]
    exact hlt.2.2.1
  · change polyRow (ptsFour n) s < polyRow (ptsFive n 4) s
    rw [polyRow_ptsFour_eq hn (by omega), polyRow_ptsFive_eq hn le_rfl hk (by omega)]
    exact hlt.2.2.2
  · rw [cePts_of_four_le (by omega), cePts_of_four_le (by omega),
      polyRow_ptsFive_eq hn (by omega) (by omega) (by omega),
      polyRow_ptsFive_eq hn (by omega) hk (by omega)]
    omega

private lemma polyRow_cePts_lt_of_lt {n k₁ k₂ s : ℕ} (hn : 6 ≤ n) (hlt : k₁ < k₂)
    (hk2 : k₂ ≤ n - 2) (hs1 : 2 * k₂ ≤ s) (hs2 : s ≤ 8 * n - 2 - 2 * k₂) :
    polyRow (cePts n k₁) s < polyRow (cePts n k₂) s := by
  induction k₂, Nat.succ_le_of_lt hlt using Nat.le_induction with
  | base => exact polyRow_cePts_lt_succ hn hk2 hs1 hs2
  | succ k hle ih =>
    exact Nat.lt_trans (ih (by omega) (by omega) (by omega) (by omega))
      (polyRow_cePts_lt_succ hn hk2 hs1 hs2)

private abbrev ceCoverTarget (n i j : ℕ) (p : ℕ × ℕ × ℕ × ℕ × ℕ) : Prop :=
  (i = p.1 ∧ i + j ≤ 8 * n - 2) ∨
  (i = p.2.1 ∧ 2 ≤ i + j ∧ i + j ≤ 8 * n - 4) ∨
  (i = p.2.2.1 ∧ 4 ≤ i + j ∧ i + j ≤ 8 * n - 6) ∨
  (i = p.2.2.2.1 ∧ 6 ≤ i + j ∧ i + j ≤ 8 * n - 8) ∨
  (4 + p.2.2.2.2 ≤ i ∧ i ≤ n - 2 + p.2.2.2.2 ∧
    2 * (i - p.2.2.2.2) ≤ i + j ∧ i + j ≤ 8 * n - 2 - 2 * (i - p.2.2.2.2))

private lemma ce_red_cover_split {n i j a b c d e : ℕ}
    (h : (i = a → i + j ≤ 8 * n - 2) ∧
      (i = b → 2 ≤ i + j ∧ i + j ≤ 8 * n - 4) ∧
      (i = c → 4 ≤ i + j ∧ i + j ≤ 8 * n - 6) ∧
      (i = d → 6 ≤ i + j ∧ i + j ≤ 8 * n - 8) ∧
      (i ≠ a → i ≠ b → i ≠ c → i ≠ d →
        4 + e ≤ i ∧ i ≤ n - 2 + e ∧
        2 * (i - e) ≤ i + j ∧ i + j ≤ 8 * n - 2 - 2 * (i - e))) :
    ceCoverTarget n i j (a, b, c, d, e) := by
  by_cases h1 : i = a
  · exact Or.inl ⟨h1, h.1 h1⟩
  by_cases h2 : i = b
  · exact Or.inr (Or.inl ⟨h2, h.2.1 h2⟩)
  by_cases h3 : i = c
  · exact Or.inr (Or.inr (Or.inl ⟨h3, h.2.2.1 h3⟩))
  by_cases h4 : i = d
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h4, h.2.2.2.1 h4⟩)))
  exact Or.inr (Or.inr (Or.inr (Or.inr (h.2.2.2.2 h1 h2 h3 h4))))

private lemma ce_red_cover_lo {n i j : ℕ} (hn : 6 ≤ n) (hij : i < j) (hs : i + j ≤ 2 * n + 8)
    (hS : ¬ ((4 ≤ i + 1 ∧ i + 1 ≤ 2 * n - 3) ∧ (2 * n + 4 ≤ j + 1 ∧ j + 1 ≤ 4 * n - 3)))
    (hL1 : ¬ ((i + 1 = 1 ∨ i + 1 = 2) ∧ (2 * n + 4 ≤ j + 1 ∧ j + 1 ≤ 4 * n)))
    (hR1 : ¬ ((3 ≤ i + 1 ∧ i + 1 ≤ 9) ∧ (2 * n - 2 ≤ j + 1 ∧ j + 1 ≤ 2 * n)))
    (he1 : ¬ (i + 1 = 3 ∧ j + 1 = 2 * n + 1)) :
    ceCoverTarget n i j (ceProfile n (i + j)) := by
  have hSL : j < 2 * n + 3 ∨ i = 2 := by clear hR1 he1; omega
  have hR1' : j < 2 * n - 3 ∨ 2 * n - 1 < j ∨ i < 2 ∨ 8 < i := by
    clear hS hL1 he1 hSL; omega
  have he1' : i ≠ 2 ∨ j ≠ 2 * n := by clear hS hL1 hR1 hSL hR1'; omega
  clear hS hL1 hR1 he1
  dsimp only [ceProfile]
  iterate 9 (refine apply_ite_prop (ceCoverTarget n i j) (fun _ ↦ ?_) (fun _ ↦ ?_); swap)
  · contradiction
  all_goals
    refine ce_red_cover_split ⟨fun _ ↦ by omega, fun _ ↦ by omega, fun _ ↦ by omega,
      fun _ ↦ by omega, fun _ _ _ _ ↦ by omega⟩

private lemma ce_red_cover_hi_lo {n i j : ℕ} (hn : 6 ≤ n) (hij : i < j) (hj : j < 4 * n)
    (hs1 : ¬ i + j ≤ 6 * n - 10) (hs2 : i + j ≤ 6 * n - 5)
    (hS : ¬ ((4 ≤ i + 1 ∧ i + 1 ≤ 2 * n - 3) ∧ (2 * n + 4 ≤ j + 1 ∧ j + 1 ≤ 4 * n - 3)))
    (hL2 : ¬ ((1 ≤ i + 1 ∧ i + 1 ≤ 2 * n - 3) ∧ (j + 1 = 4 * n - 1 ∨ j + 1 = 4 * n)))
    (hR2 : ¬ ((2 * n + 1 ≤ i + 1 ∧ i + 1 ≤ 2 * n + 3) ∧ (4 * n - 8 ≤ j + 1 ∧ j + 1 ≤ 4 * n - 2))) :
    ceCoverTarget n i j (ceProfile n (i + j)) := by
  have hSL : 2 * n - 4 < i ∨ j = 4 * n - 3 := by clear hR2; omega
  have hR2' : i < 2 * n ∨ 2 * n + 2 < i ∨ j < 4 * n - 9 ∨ 4 * n - 3 < j := by
    clear hS hL2 hSL; omega
  clear hS hL2 hR2
  dsimp only [ceProfile]
  repeat (rw [ite_neg_of]; swap; focus omega)
  refine apply_ite_prop (ceCoverTarget n i j) (fun _ ↦ ?_) (fun _ ↦ ?_)
  · refine ce_red_cover_split ⟨fun _ ↦ by omega, fun _ ↦ by omega, fun _ ↦ by omega,
      fun _ ↦ by omega, fun _ _ _ _ ↦ by omega⟩
  · refine apply_ite_prop (ceCoverTarget n i j) (fun _ ↦ ?_) (fun _ ↦ ?_)
    · refine ce_red_cover_split ⟨fun _ ↦ by omega, fun _ ↦ by omega, fun _ ↦ by omega,
        fun _ ↦ by omega, fun _ _ _ _ ↦ by omega⟩
    · rw [ite_pos_of hs2]
      refine ce_red_cover_split ⟨fun _ ↦ by omega, fun _ ↦ by omega, fun _ ↦ by omega,
        fun _ ↦ by omega, fun _ _ _ _ ↦ by omega⟩

private lemma ce_red_cover_hi_hi {n i j : ℕ} (hn : 6 ≤ n) (hij : i < j) (hj : j < 4 * n)
    (hs : ¬ i + j ≤ 6 * n - 5)
    (hS : ¬ ((4 ≤ i + 1 ∧ i + 1 ≤ 2 * n - 3) ∧ (2 * n + 4 ≤ j + 1 ∧ j + 1 ≤ 4 * n - 3)))
    (hL2 : ¬ ((1 ≤ i + 1 ∧ i + 1 ≤ 2 * n - 3) ∧ (j + 1 = 4 * n - 1 ∨ j + 1 = 4 * n)))
    (hR2 : ¬ ((2 * n + 1 ≤ i + 1 ∧ i + 1 ≤ 2 * n + 3) ∧ (4 * n - 8 ≤ j + 1 ∧ j + 1 ≤ 4 * n - 2)))
    (he2 : ¬ (i + 1 = 2 * n ∧ j + 1 = 4 * n - 2)) :
    ceCoverTarget n i j (ceProfile n (i + j)) := by
  have hi_lo : 2 * n - 4 < i := by omega
  have hR2' : i < 2 * n ∨ 2 * n + 2 < i ∨ j < 4 * n - 9 ∨ 4 * n - 3 < j := by
    clear hS hL2 he2 hi_lo; omega
  have he2' : i ≠ 2 * n - 1 ∨ j ≠ 4 * n - 3 := by clear hS hL2 hR2 hR2' hi_lo; omega
  clear hS hL2 hR2 he2
  dsimp only [ceProfile]
  repeat (rw [ite_neg_of]; swap; focus omega)
  repeat (refine apply_ite_prop (ceCoverTarget n i j) (fun _ ↦ ?_) (fun _ ↦ ?_); swap)
  all_goals
    refine ce_red_cover_split ⟨fun _ ↦ by omega, fun _ ↦ by omega, fun _ ↦ by omega,
      fun _ ↦ by omega, fun _ _ _ _ ↦ by omega⟩

private lemma ce_red_cover_aux {n i j : ℕ} (hn : 6 ≤ n) (hij : i < j) (hj : j < 4 * n)
    (hnb : ¬ isCounterexampleBlue n (i + 1) (j + 1)) :
    ceCoverTarget n i j (ceProfile n (i + j)) := by
  simp only [isCounterexampleBlue_iff, not_or] at hnb
  rcases hnb with ⟨hS, ⟨hL1, hL2⟩, hR1, hR2, he1, he2⟩
  by_cases hs1 : i + j ≤ 2 * n + 8
  · exact ce_red_cover_lo hn hij hs1 hS hL1 hR1 he1
  · by_cases hs2 : i + j ≤ 6 * n - 10
    · dsimp only [ceProfile]
      repeat (rw [ite_neg_of]; swap; focus omega)
      by_cases hs2a : i + j ≤ 4 * n - 1
      · rw [ite_pos_of hs2a]
        refine ce_red_cover_split ⟨fun _ ↦ by omega, fun _ ↦ by omega, fun _ ↦ by omega,
          fun _ ↦ by omega, fun _ _ _ _ ↦ by omega⟩
      · rw [ite_neg_of hs2a, ite_pos_of hs2]
        refine ce_red_cover_split ⟨fun _ ↦ by omega, fun _ ↦ by omega, fun _ ↦ by omega,
          fun _ ↦ by omega, fun _ _ _ _ ↦ by omega⟩
    · by_cases hs3 : i + j ≤ 6 * n - 5
      · exact ce_red_cover_hi_lo hn hij hj hs2 hs3 hS hL2 hR2
      · exact ce_red_cover_hi_hi hn hij hj hs3 hS hL2 hR2 he2

/-- For `6 ≤ n`, `counterexampleGraph n` is ordered `nestedMatchingGraph n`-free. -/
theorem orderedFree_nestedMatchingGraph_counterexampleGraph {n : ℕ} (hn : 6 ≤ n) :
    (nestedMatchingGraph n).OrderedFree (counterexampleGraph n) := by
  let R : Fin (n - 1) → Set (Fin (4 * n) × Fin (4 * n)) :=
    fun r ↦ polyRouteSet (4 * n) r.1 (cePts n r.1)
  refine orderedFree_nestedMatchingGraph_of_route_cover (by omega) (R := R) ?_ ?_ ?_
  · intro r
    exact isMatrixRoute_polyRouteSet (by omega) (cePts n r.1)
      (isValidPoly_cePts hn (by omega)) cePts_head (cePts_getLast hn (by omega))
  · intro r₁ r₂ hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · exact disjoint_polyRouteSet fun s hs1 hs2 ↦
        polyRow_cePts_lt_of_lt hn hlt (by omega) hs1 (by omega)
    · exact (disjoint_polyRouteSet fun s hs1 hs2 ↦
        polyRow_cePts_lt_of_lt hn hlt (by omega) hs1 (by omega)).symm
  · intro u v huv hadj
    rw [counterexampleGraph_adj] at hadj
    have hnb : ¬ isCounterexampleBlue n (u.1 + 1) (v.1 + 1) := by
      have h1 := hadj.2
      rwa [min_eq_left (Fin.val_le_of_le huv.le),
        max_eq_right (Fin.val_le_of_le huv.le)] at h1
    dsimp only [R, polyRouteSet, Set.mem_ofPred_eq]
    rcases ce_red_cover_aux hn huv v.isLt hnb with
      ⟨h0, hb0⟩ | ⟨h1, ha1, hb1⟩ | ⟨h2, ha2, hb2⟩ | ⟨h3, ha3, hb3⟩ | ⟨hlo, hhi, ha4, hb4⟩
    · refine ⟨⟨0, by omega⟩, by dsimp; omega, by dsimp; omega, ?_⟩
      change u.1 = polyRow (ptsOne n) (u.1 + v.1)
      rw [polyRow_ptsOne_eq hn hb0]; exact h0
    · refine ⟨⟨1, by omega⟩, by dsimp; omega, by dsimp; omega, ?_⟩
      change u.1 = polyRow (ptsTwo n) (u.1 + v.1)
      rw [polyRow_ptsTwo_eq hn hb1]; exact h1
    · refine ⟨⟨2, by omega⟩, by dsimp; omega, by dsimp; omega, ?_⟩
      change u.1 = polyRow (ptsThree n) (u.1 + v.1)
      rw [polyRow_ptsThree_eq hn hb2]; exact h2
    · refine ⟨⟨3, by omega⟩, by dsimp; omega, by dsimp; omega, ?_⟩
      change u.1 = polyRow (ptsFour n) (u.1 + v.1)
      rw [polyRow_ptsFour_eq hn hb3]; exact h3
    · refine ⟨⟨u.1 - (ceProfile n (u.1 + v.1)).2.2.2.2, by omega⟩,
        by dsimp; omega, by dsimp; omega, ?_⟩
      dsimp only
      rw [cePts_of_four_le (by omega), polyRow_ptsFive_eq hn (by omega) (by omega) (by omega)]
      omega

/-- For every `n ≥ 6`, `4 * n + 1 ≤ OR(NM_n^<, K_3^<)`. -/
theorem four_mul_add_one_le_orderedRamseyNumber₂ {n : ℕ} (hn : 6 ≤ n) :
    4 * n + 1 ≤ orderedRamseyNumber₂ (nestedMatchingGraph n) (⊤ : SimpleGraph (Fin 3)) := by
  refine Nat.succ_le_of_lt (lt_orderedRamseyNumber₂_iff.mpr ?_)
  rw [isOrderedRamsey₂_top_iff_compl]; push Not
  exact ⟨counterexampleGraph n, orderedFree_nestedMatchingGraph_counterexampleGraph hn,
    orderedFree_top_three_compl_counterexampleGraph hn⟩

end GeneralConstruction

/-! ### 3. Concrete 15- and 19-vertex constructions (Figure 6) -/

section SmallConstructions

/-- The 0-indexed list of blue edges of the 15-vertex counterexample `chi1Graph`. -/
def chi1BlueList : List (ℕ × ℕ) :=
  [(0, 10), (0, 11), (0, 12), (0, 13), (0, 14),
   (1, 6), (1, 7), (1, 8), (1, 13), (1, 14),
   (2, 9), (2, 10), (2, 11), (2, 13), (2, 14),
   (3, 6), (3, 7), (3, 11), (3, 13), (3, 14),
   (4, 7), (4, 8), (4, 9), (4, 13), (4, 14),
   (5, 8), (5, 9), (5, 10), (5, 13), (5, 14),
   (6, 9), (6, 10), (7, 10), (8, 11), (8, 12), (9, 12)]

/-- The 0-indexed set of blue edges of the 15-vertex counterexample `chi1Graph`. -/
def chi1Blue : Finset (ℕ × ℕ) :=
  Finset.mk (Multiset.ofList chi1BlueList) (by decide)

/-- Definitional expansion of `chi1Blue`. -/
theorem chi1Blue_def :
    chi1Blue = Finset.mk (Multiset.ofList chi1BlueList) (by decide) := rfl

private lemma mem_chi1Blue_iff {p : ℕ × ℕ} : p ∈ chi1Blue ↔ p ∈ chi1BlueList := Iff.rfl

/-- The 15-vertex red graph avoiding `NM_4^<` in red and `K_3^<` in blue. -/
def chi1Graph : SimpleGraph (Fin 15) where
  Adj u v := u ≠ v ∧ (min u.1 v.1, max u.1 v.1) ∉ chi1Blue
  symm.symm _ _ h := ⟨h.1.symm, by simpa only [min_comm, max_comm] using h.2⟩
  loopless.irrefl _ h := h.1 rfl

/-- Decidability of adjacency in `chi1Graph`. -/
instance instDecidableRelChi1GraphAdj : DecidableRel chi1Graph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧ (min u.1 v.1, max u.1 v.1) ∉ chi1Blue))

/-- Definitional expansion of `chi1Graph`. -/
theorem chi1Graph_def :
    chi1Graph = SimpleGraph.mk
      (fun u v : Fin 15 ↦ u ≠ v ∧ (min u.1 v.1, max u.1 v.1) ∉ chi1Blue)
      ⟨fun _ _ h ↦ ⟨h.1.symm, by simpa only [min_comm, max_comm] using h.2⟩⟩
      ⟨fun _ h ↦ h.1 rfl⟩ := rfl

/-- Characterization of adjacency in `chi1Graph`. -/
@[simp, grind =]
theorem chi1Graph_adj {u v : Fin 15} :
    chi1Graph.Adj u v ↔ u ≠ v ∧ (min u.1 v.1, max u.1 v.1) ∉ chi1Blue := Iff.rfl

/-- The 0-indexed list of blue edges of the symmetric 19-vertex counterexample `chi2Graph`. -/
def chi2BlueList : List (ℕ × ℕ) :=
  [(0, 12), (0, 13), (0, 14), (0, 15), (0, 16), (0, 17), (0, 18),
   (1, 12), (1, 13), (1, 14), (1, 15), (1, 16), (1, 17), (1, 18),
   (2, 7), (2, 8), (2, 9), (2, 17), (2, 18),
   (3, 12), (3, 13), (3, 14), (3, 15), (3, 17), (3, 18),
   (4, 7), (4, 8), (4, 13), (4, 14), (4, 15), (4, 17), (4, 18),
   (5, 8), (5, 9), (5, 14), (5, 15), (5, 17), (5, 18),
   (6, 9), (6, 10), (6, 15), (6, 17), (6, 18),
   (7, 10), (7, 11), (8, 11), (8, 12),
   (9, 12), (9, 13), (9, 16),
   (10, 13), (10, 14), (10, 16),
   (11, 14), (11, 16)]

/-- The 0-indexed set of blue edges of the symmetric 19-vertex counterexample `chi2Graph`. -/
def chi2Blue : Finset (ℕ × ℕ) :=
  Finset.mk (Multiset.ofList chi2BlueList) (by decide)

/-- Definitional expansion of `chi2Blue`. -/
theorem chi2Blue_def :
    chi2Blue = Finset.mk (Multiset.ofList chi2BlueList) (by decide) := rfl

private lemma mem_chi2Blue_iff {p : ℕ × ℕ} : p ∈ chi2Blue ↔ p ∈ chi2BlueList := Iff.rfl

/-- The symmetric 19-vertex red graph avoiding `NM_5^<` in red and `K_3^<` in blue. -/
def chi2Graph : SimpleGraph (Fin 19) where
  Adj u v := u ≠ v ∧ (min u.1 v.1, max u.1 v.1) ∉ chi2Blue
  symm.symm _ _ h := ⟨h.1.symm, by simpa only [min_comm, max_comm] using h.2⟩
  loopless.irrefl _ h := h.1 rfl

/-- Decidability of adjacency in `chi2Graph`. -/
instance instDecidableRelChi2GraphAdj : DecidableRel chi2Graph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧ (min u.1 v.1, max u.1 v.1) ∉ chi2Blue))

/-- Definitional expansion of `chi2Graph`. -/
theorem chi2Graph_def :
    chi2Graph = SimpleGraph.mk
      (fun u v : Fin 19 ↦ u ≠ v ∧ (min u.1 v.1, max u.1 v.1) ∉ chi2Blue)
      ⟨fun _ _ h ↦ ⟨h.1.symm, by simpa only [min_comm, max_comm] using h.2⟩⟩
      ⟨fun _ h ↦ h.1 rfl⟩ := rfl

/-- Characterization of adjacency in `chi2Graph`. -/
@[simp, grind =]
theorem chi2Graph_adj {u v : Fin 19} :
    chi2Graph.Adj u v ↔ u ≠ v ∧ (min u.1 v.1, max u.1 v.1) ∉ chi2Blue := Iff.rfl

private lemma chi2Blue_rev_mem {a b : ℕ} (h : (a, b) ∈ chi2BlueList) :
    (18 - b, 18 - a) ∈ chi2BlueList := by
  have hall : chi2BlueList.all (fun p ↦ decide ((18 - p.2, 18 - p.1) ∈ chi2BlueList)) = true :=
    by rfl
  exact of_decide_eq_true (List.all_eq_true.mp hall (a, b) h)

private lemma chi2Blue_lt_of_mem {a b : ℕ} (h : (a, b) ∈ chi2BlueList) : a < b ∧ b ≤ 18 := by
  have hall : chi2BlueList.all (fun p ↦ decide (p.1 < p.2 ∧ p.2 ≤ 18)) = true := by rfl
  exact of_decide_eq_true (List.all_eq_true.mp hall (a, b) h)

/-- The 19-vertex graph `chi2Graph` is invariant under vertex-order reversal. -/
theorem reverseOrderedGraph_chi2Graph : reverseOrderedGraph chi2Graph = chi2Graph := by
  ext u v
  simp only [reverseOrderedGraph_adj, chi2Graph_adj, Fin.val_rev, ne_eq, Fin.rev_inj]
  refine and_congr_right fun hne ↦ not_congr ?_
  simp only [mem_chi2Blue_iff]
  have hrev : ∀ x y : Fin 19, x < y →
      ((18 - y.1, 18 - x.1) ∈ chi2BlueList ↔ (x.1, y.1) ∈ chi2BlueList) := fun x y hxy ↦
    ⟨fun h ↦ by
      have hy := (chi2Blue_lt_of_mem h).2
      have h2 := chi2Blue_rev_mem h
      rwa [show 18 - (18 - x.1) = x.1 by omega, show 18 - (18 - y.1) = y.1 by omega] at h2,
    chi2Blue_rev_mem⟩
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · rw [show min (19 - (u.1 + 1)) (19 - (v.1 + 1)) = 18 - v.1 by omega,
      show max (19 - (u.1 + 1)) (19 - (v.1 + 1)) = 18 - u.1 by omega,
      min_eq_left (Fin.val_le_of_le hlt.le), max_eq_right (Fin.val_le_of_le hlt.le)]
    exact hrev u v hlt
  · rw [show min (19 - (u.1 + 1)) (19 - (v.1 + 1)) = 18 - u.1 by omega,
      show max (19 - (u.1 + 1)) (19 - (v.1 + 1)) = 18 - v.1 by omega,
      min_eq_right (Fin.val_le_of_le hlt.le), max_eq_left (Fin.val_le_of_le hlt.le)]
    exact hrev v u hlt

private lemma no_blue_k3_of_list (blue : List (ℕ × ℕ))
    (hall : blue.all (fun p ↦ blue.all (fun q ↦
      !decide (p.1 = q.1) || !decide (p.2 < q.2) || !blue.elem (p.2, q.2))) = true)
    {a b c : ℕ} (hbc : b < c) (h1 : (a, b) ∈ blue) (h2 : (a, c) ∈ blue)
    (h3 : (b, c) ∈ blue) : False := by
  have hp := List.all_eq_true.mp hall (a, b) h1
  have hq := List.all_eq_true.mp hp (a, c) h2
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, List.elem_eq_mem] at hq
  rcases hq with (hne | hle) | hnb
  · exact False.elim (hne trivial)
  · exact hle hbc
  · exact hnb h3

private lemma orderedFree_top_three_compl_of_list {N : ℕ} (blue : List (ℕ × ℕ))
    (G : SimpleGraph (Fin N))
    (hG : ∀ {u v : Fin N}, u < v → Gᶜ.Adj u v → (u.1, v.1) ∈ blue)
    (hall : blue.all (fun p ↦ blue.all (fun q ↦
      !decide (p.1 = q.1) || !decide (p.2 < q.2) || !blue.elem (p.2, q.2))) = true) :
    (⊤ : SimpleGraph (Fin 3)).OrderedFree Gᶜ := by
  rintro ⟨f⟩
  exact no_blue_k3_of_list blue hall (f.strictMono (by decide : (1 : Fin 3) < 2))
    (hG (f.strictMono (by decide : (0 : Fin 3) < 1))
      (f.map_adj (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 0 1)))
    (hG (f.strictMono (by decide : (0 : Fin 3) < 2))
      (f.map_adj (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 0 2)))
    (hG (f.strictMono (by decide : (1 : Fin 3) < 2))
      (f.map_adj (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 1 2)))

/-- The complement of `chi1Graph` is ordered triangle-free. -/
theorem orderedFree_top_three_compl_chi1Graph :
    (⊤ : SimpleGraph (Fin 3)).OrderedFree chi1Graphᶜ := by
  refine orderedFree_top_three_compl_of_list chi1BlueList chi1Graph (fun {u v} huv hadj ↦ ?_) rfl
  rw [compl_adj, chi1Graph_adj] at hadj
  have hmem := not_and.mp hadj.2 hadj.1
  rw [not_not, mem_chi1Blue_iff, min_eq_left (Fin.val_le_of_le huv.le),
    max_eq_right (Fin.val_le_of_le huv.le)] at hmem
  exact hmem

/-- The complement of `chi2Graph` is ordered triangle-free. -/
theorem orderedFree_top_three_compl_chi2Graph :
    (⊤ : SimpleGraph (Fin 3)).OrderedFree chi2Graphᶜ := by
  refine orderedFree_top_three_compl_of_list chi2BlueList chi2Graph (fun {u v} huv hadj ↦ ?_) rfl
  rw [compl_adj, chi2Graph_adj] at hadj
  have hmem := not_and.mp hadj.2 hadj.1
  rw [not_not, mem_chi2Blue_iff, min_eq_left (Fin.val_le_of_le huv.le),
    max_eq_right (Fin.val_le_of_le huv.le)] at hmem
  exact hmem

private lemma orderedFree_nestedMatchingGraph_of_polyList {N n : ℕ} (hn : 2 ≤ n)
    (hN : 2 * (n - 2) < N) (blue : List (ℕ × ℕ)) (G : SimpleGraph (Fin N))
    (hG : ∀ {u v : Fin N}, u < v → G.Adj u v → (u.1, v.1) ∉ blue)
    (polys : Fin (n - 1) → List (ℕ × ℕ))
    (hval : ∀ r, IsValidPoly (polys r))
    (hhead : ∀ r, (polys r).head? = some (r.1, r.1))
    (hlast : ∀ r, (polys r).getLast? = some (N - 1 - r.1, N - 1 - r.1))
    (hlt : ∀ r₁ r₂ : Fin (n - 1), r₁ < r₂ →
      (List.range (2 * N - 1 - 2 * r₂.1)).all (fun s ↦
        !decide (2 * r₂.1 ≤ s) ||
          Nat.blt (polyRow (polys r₁) s) (polyRow (polys r₂) s)) = true)
    (hcov : (List.range N).all (fun i ↦ (List.range N).all (fun j ↦
      !decide (i < j ∧ (i, j) ∉ blue) ||
        (List.finRange (n - 1)).any (fun r ↦
          decide (2 * r.1 ≤ i + j ∧ i + j ≤ 2 * N - 2 - 2 * r.1 ∧
            polyRow (polys r) (i + j) = i)))) = true) :
    (nestedMatchingGraph n).OrderedFree G := by
  let R : Fin (n - 1) → Set (Fin N × Fin N) := fun r ↦ polyRouteSet N r.1 (polys r)
  refine orderedFree_nestedMatchingGraph_of_route_cover (by omega) (R := R) ?_ ?_ ?_
  · intro r
    exact isMatrixRoute_polyRouteSet (by omega) (polys r) (hval r) (hhead r) (hlast r)
  · have hpair : ∀ r₁ r₂ : Fin (n - 1), r₁ < r₂ → Disjoint (R r₁) (R r₂) := fun r₁ r₂ hlt12 ↦ by
      refine disjoint_polyRouteSet fun s hs1 hs2 ↦ ?_
      have h1 := List.all_eq_true.mp (hlt r₁ r₂ hlt12) s (List.mem_range.mpr (by omega))
      simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_le,
        Nat.blt_eq] at h1
      rcases h1 with hbad | hok
      · omega
      · exact hok
    intro r₁ r₂ hne
    rcases lt_or_gt_of_ne hne with h12 | h21
    · exact hpair r₁ r₂ h12
    · exact (hpair r₂ r₁ h21).symm
  · intro u v huv hadj
    have hnb := hG huv hadj
    have hi := List.all_eq_true.mp hcov u.1 (List.mem_range.mpr u.isLt)
    have hj := List.all_eq_true.mp hi v.1 (List.mem_range.mpr v.isLt)
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, List.any_eq_true,
      List.mem_finRange, true_and, decide_eq_true_eq] at hj
    rcases hj with hbad | ⟨r, hr1, hr2, hr3⟩
    · exact absurd ⟨huv, hnb⟩ hbad
    · exact ⟨r, hr1, hr2, hr3.symm⟩

private def chi1Polys : Fin 3 → List (ℕ × ℕ)
  | 0 => [(0, 0), (0, 9), (1, 9), (1, 12), (6, 12), (6, 14), (14, 14)]
  | 1 => [(1, 1), (1, 5), (2, 5), (2, 8), (3, 8), (3, 10), (4, 10), (4, 11),
      (5, 11), (7, 11), (7, 13), (13, 13)]
  | 2 => [(2, 2), (2, 4), (3, 4), (3, 5), (4, 5), (4, 6), (5, 6), (5, 7),
      (6, 7), (6, 8), (7, 8), (7, 9), (8, 9), (8, 10), (9, 10), (9, 11),
      (10, 11), (10, 12), (12, 12)]

private def chi2Polys : Fin 4 → List (ℕ × ℕ)
  | 0 => [(0, 0), (0, 11), (2, 11), (2, 16), (7, 16), (7, 18), (18, 18)]
  | 1 => [(1, 1), (1, 10), (3, 10), (3, 11), (4, 11), (4, 12), (5, 12), (5, 13),
      (6, 13), (6, 14), (7, 14), (7, 15), (8, 15), (8, 17), (17, 17)]
  | 2 => [(2, 2), (2, 6), (3, 6), (3, 9), (4, 9), (4, 10), (5, 10), (5, 11),
      (6, 11), (6, 12), (7, 12), (7, 13), (8, 13), (8, 14), (9, 14), (9, 15),
      (10, 15), (12, 15), (12, 16), (16, 16)]
  | 3 => [(3, 3), (3, 5), (4, 5), (4, 6), (5, 6), (5, 7), (6, 7), (6, 8),
      (7, 8), (7, 9), (8, 9), (8, 10), (9, 10), (9, 11), (10, 11), (10, 12),
      (11, 12), (11, 13), (12, 13), (12, 14), (13, 14), (13, 15), (15, 15)]

/-- The 15-vertex graph `chi1Graph` is ordered `nestedMatchingGraph 4`-free. -/
theorem orderedFree_nestedMatchingGraph_chi1Graph :
    (nestedMatchingGraph 4).OrderedFree chi1Graph := by
  refine orderedFree_nestedMatchingGraph_of_polyList (N := 15) (n := 4)
    (by decide) (by decide) chi1BlueList chi1Graph (fun {u v} huv hadj ↦ ?_)
    chi1Polys ?_ ?_ ?_ ?_ (by rfl)
  · rw [chi1Graph_adj, min_eq_left (Fin.val_le_of_le huv.le),
      max_eq_right (Fin.val_le_of_le huv.le), mem_chi1Blue_iff] at hadj
    exact hadj.2
  · intro r; fin_cases r <;> exact isValidPoly_of_bool _ rfl
  · intro r; fin_cases r <;> rfl
  · intro r; fin_cases r <;> rfl
  · intro r₁ r₂ hlt; fin_cases r₁ <;> fin_cases r₂ <;> first | exact absurd hlt (by decide) | rfl

/-- The 19-vertex graph `chi2Graph` is ordered `nestedMatchingGraph 5`-free. -/
theorem orderedFree_nestedMatchingGraph_chi2Graph :
    (nestedMatchingGraph 5).OrderedFree chi2Graph := by
  refine orderedFree_nestedMatchingGraph_of_polyList (N := 19) (n := 5)
    (by decide) (by decide) chi2BlueList chi2Graph (fun {u v} huv hadj ↦ ?_)
    chi2Polys ?_ ?_ ?_ ?_ (by rfl)
  · rw [chi2Graph_adj, min_eq_left (Fin.val_le_of_le huv.le),
      max_eq_right (Fin.val_le_of_le huv.le), mem_chi2Blue_iff] at hadj
    exact hadj.2
  · intro r; fin_cases r <;> exact isValidPoly_of_bool _ rfl
  · intro r; fin_cases r <;> rfl
  · intro r; fin_cases r <;> rfl
  · intro r₁ r₂ hlt; fin_cases r₁ <;> fin_cases r₂ <;> first | exact absurd hlt (by decide) | rfl

/-- Lower bound `16 ≤ OR(NM_4^<, K_3^<)` witnessed by `chi1Graph`. -/
theorem sixteen_le_orderedRamseyNumber₂_nestedMatchingGraph_four_top_three :
    16 ≤ orderedRamseyNumber₂ (nestedMatchingGraph 4) (⊤ : SimpleGraph (Fin 3)) := by
  refine Nat.succ_le_of_lt (lt_orderedRamseyNumber₂_iff.mpr ?_)
  rw [isOrderedRamsey₂_top_iff_compl]; push Not
  exact ⟨chi1Graph, orderedFree_nestedMatchingGraph_chi1Graph,
    orderedFree_top_three_compl_chi1Graph⟩

/-- Lower bound `20 ≤ OR(NM_5^<, K_3^<)` witnessed by `chi2Graph`. -/
theorem twenty_le_orderedRamseyNumber₂_nestedMatchingGraph_five_top_three :
    20 ≤ orderedRamseyNumber₂ (nestedMatchingGraph 5) (⊤ : SimpleGraph (Fin 3)) := by
  refine Nat.succ_le_of_lt (lt_orderedRamseyNumber₂_iff.mpr ?_)
  rw [isOrderedRamsey₂_top_iff_compl]; push Not
  exact ⟨chi2Graph, orderedFree_nestedMatchingGraph_chi2Graph,
    orderedFree_top_three_compl_chi2Graph⟩

end SmallConstructions

end Papers.arxiv_2201_07637
