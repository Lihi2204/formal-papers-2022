module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: János Barát, Dániel Gerbner, Anastasia
   Halfpap, "On the number of $A$-transversals in hypergraphs", arXiv:2211.14101 (v1, 2022-11-25),
   https://arxiv.org/abs/2211.14101. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_14101.Defs

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Moon–Moser Theorem, Partiteness, and General $A$-Transversal Observations

Formalization under standard Lean axioms of three foundational parts of Barát–Gerbner–Halfpap
(`arXiv:2211.14101v1`):

1. **Moon–Moser–Miller–Muller theorem**: `G.misCount ≤ moonMoserNat |V|`, the exponential bound
   `(G.misCount : ℝ) ≤ 3 ^ (|V| / 3)`, matching extremal graphs, `misMax n = moonMoserNat n`, and
   the real-valued formula for `n ≠ 1` alongside the `n = 1` boundary evaluation.
2. **`{1}`-transversals and $k$-partiteness**: every `2`-uniform hypergraph with a `{1}`-transversal
   is `2`-partite, while `linkTriangleHypergraph` (`3`-uniform, `4` vertices, no isolated vertices)
   admits a `{1}`-transversal yet is not `3`-partite.
3. **General extremal observations**: parts (i)–(vii) for `{0}`, `r ∈ A`, `{r}`, `Set.Iic r`,
   `{0, r}`, `a ↦ r - a`, and `maxATransversalsNoIso {a} r n = maxMaximalATransversals {a} r n`
   (`a ≤ r ≤ n`), together with the `r < a` boundary evaluation and counterexample.

## Main declarations

- **Moon–Moser theorem**: `moonMoserNat_mono`, `mul_moonMoserNat_le`, `misCount_le_moonMoserNat`,
  `misCount_le_three_rpow_div_three`, `exists_misCount_eq_moonMoserNat`, `misMax_eq_moonMoserNat`,
  `cast_misMax_eq_moonMoserBound`, `cast_misMax_one_ne_moonMoserBound`.
- **Partiteness**: `isKPartite_two_of_isATransversal_singleton_one`, `linkTriangleHypergraph`,
  `hasNoIsolatedVertices_linkTriangleHypergraph`,
  `isATransversal_singleton_one_linkTriangleHypergraph`,
  `not_isKPartite_three_linkTriangleHypergraph`.
- **General extremal observations**: `maxATransversalsNoIso_singleton_zero`,
  `maxMaximalATransversals_singleton_zero`, `maxMaximalATransversals_eq_one_of_mem`,
  `maxATransversalsNoIso_singleton_self`, `maxATransversalsNoIso_Iic_self`,
  `maxATransversalsNoIso_zero_self`, `maxATransversalsNoIso_image_sub`,
  `maxATransversalsNoIso_singleton_eq_maxMaximalATransversals`,
  `maxATransversalsNoIso_singleton_of_gt`, `maxMaximalATransversals_singleton_of_gt`,
  `maxATransversalsNoIso_ne_maxMaximal_four_three_six`.

## Source correspondence

- `main.tex` (`arXiv:2211.14101v1`):
  - Section 1 Moon–Moser bound and  (`misCount_le_three_rpow_div_three`,
    `misMax_eq_moonMoserNat`, `cast_misMax_eq_moonMoserBound`).
  - Section 1 `{1}`-transversal partiteness remark
    (`isKPartite_two_of_isATransversal_singleton_one`, `linkTriangleHypergraph`,
    `not_isKPartite_three_linkTriangleHypergraph`).
  -  (i)–(vii) (`maxATransversalsNoIso_singleton_zero` through
    `maxATransversalsNoIso_singleton_eq_maxMaximalATransversals`).

## Formalization Notes

- **Moon–Moser at `n = 1`**: the `n ≡ 1 (mod 3)` branch evaluates in `ℝ` to `4 / 3`
  at `n = 1` whereas `misMax 1 = 1` (`cast_misMax_one_ne_moonMoserBound`).
- **Section 1 `{1}`-transversal remark**: holds for `r = 2`
  (`isKPartite_two_of_isATransversal_singleton_one`), fails for `r = 3` (`linkTriangleHypergraph`,
  `not_isKPartite_three_linkTriangleHypergraph`).
- **Equalizing `g` and `h` on `{a}` ( (vii))**: requires `a ≤ r`; for `r < a`,
  `maxATransversalsNoIso {a} r n = 0 ≠ 1 = maxMaximalATransversals {a} r n`
  (`maxATransversalsNoIso_ne_maxMaximal_four_three_six`).
-/

public section

namespace Papers.arxiv_2211_14101

open Finset TauCeti

private lemma card_compl_set_of_finset {V : Type*} [Fintype V] {T : Set V} {s : Finset V}
    (hT : T = (s : Set V)ᶜ) [Fintype T] : Fintype.card T = Fintype.card V - s.card := by
  classical
  have hc : Fintype.card T = (Finset.univ \ s).card := by
    rw [← Finset.card_univ]
    refine Finset.card_bij (fun x _ ↦ x.1)
      (fun x _ ↦ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Set.ext_iff.mp hT x.1).mp x.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun y hy ↦ ⟨⟨y, (Set.ext_iff.mp hT y).mpr (Finset.mem_sdiff.mp hy).2⟩,
        Finset.mem_univ _, rfl⟩)
  rw [hc, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]

/-! ### 1. The Moon–Moser–Miller–Muller Theorem -/

section MoonMoser

private lemma moonMoserNat_le_succ (n : ℕ) : moonMoserNat n ≤ moonMoserNat (n + 1) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases (by omega : n ≤ 3 ∨ n = 4 ∨ 5 ≤ n) with hn3 | rfl | hn5
    · rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3) with rfl | rfl | rfl | rfl <;> simp
    · rw [moonMoserNat_four, show (4 : ℕ) + 1 = 2 + 3 by rfl,
        moonMoserNat_add_three (by omega), moonMoserNat_two]; omega
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn5
      rw [show m + 2 + 3 = (m + 2) + 3 by rfl, show m + 2 + 3 + 1 = (m + 3) + 3 by rfl,
        moonMoserNat_add_three (by omega), moonMoserNat_add_three (by omega)]
      exact Nat.mul_le_mul_left 3 (ih (m + 2) (by omega))

/-- `moonMoserNat` is monotone non-decreasing on `ℕ`. -/
theorem moonMoserNat_mono : Monotone moonMoserNat :=
  monotone_nat_of_le_succ moonMoserNat_le_succ

private lemma le_moonMoserNat (n : ℕ) : n ≤ moonMoserNat n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases (by omega : n ≤ 4 ∨ 5 ≤ n) with hn4 | hn5
    · rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4) with
        rfl | rfl | rfl | rfl | rfl <;> simp
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn5
      rw [show m + 2 + 3 = (m + 2) + 3 by rfl, moonMoserNat_add_three (by omega)]
      have ihm := ih (m + 2) (by omega); omega

private lemma two_mul_moonMoserNat_le_add_two {m : ℕ} (hm : 2 ≤ m) :
    2 * moonMoserNat m ≤ moonMoserNat (m + 2) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases (by omega : m = 2 ∨ m = 3 ∨ m = 4 ∨ 5 ≤ m) with rfl | rfl | rfl | hm5
    · simp
    · rw [moonMoserNat_three, show (3 : ℕ) + 2 = 2 + 3 by rfl,
        moonMoserNat_add_three (by omega), moonMoserNat_two]
    · rw [moonMoserNat_four, show (4 : ℕ) + 2 = 3 + 3 by rfl,
        moonMoserNat_add_three (by omega), moonMoserNat_three]; omega
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm5
      have ihk := ih (k + 2) (by omega) (by omega)
      rw [show k + 2 + 2 = k + 4 by ring] at ihk
      rw [show k + 2 + 3 = (k + 2) + 3 by rfl, show k + 2 + 3 + 2 = (k + 4) + 3 by ring,
        moonMoserNat_add_three (by omega), moonMoserNat_add_three (by omega)]; omega

private lemma four_mul_moonMoserNat_le_add_four {m : ℕ} (hm : 2 ≤ m) :
    4 * moonMoserNat m ≤ moonMoserNat (m + 4) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases (by omega : m = 2 ∨ m = 3 ∨ m = 4 ∨ 5 ≤ m) with rfl | rfl | rfl | hm5
    · rw [moonMoserNat_two, show (2 : ℕ) + 4 = 3 + 3 by rfl,
        moonMoserNat_add_three (by omega), moonMoserNat_three]; omega
    · rw [moonMoserNat_three, show (3 : ℕ) + 4 = 4 + 3 by rfl,
        moonMoserNat_add_three (by omega), moonMoserNat_four]
    · rw [moonMoserNat_four, show (4 : ℕ) + 4 = (2 + 3) + 3 by rfl,
        moonMoserNat_add_three (by omega), moonMoserNat_add_three (by omega),
        moonMoserNat_two]; omega
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm5
      have ihk := ih (k + 2) (by omega) (by omega)
      rw [show k + 2 + 4 = k + 6 by ring] at ihk
      rw [show k + 2 + 3 = (k + 2) + 3 by rfl, show k + 2 + 3 + 4 = (k + 6) + 3 by ring,
        moonMoserNat_add_three (by omega), moonMoserNat_add_three (by omega)]; omega

/-- Fundamental Moon–Moser branching inequality: `d * moonMoserNat (n - d) ≤ moonMoserNat n`
for every `1 ≤ d ≤ n`. -/
theorem mul_moonMoserNat_le {n d : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n) :
    d * moonMoserNat (n - d) ≤ moonMoserNat n := by
  induction d using Nat.strong_induction_on generalizing n with
  | ind d ih =>
    by_cases h0 : n - d = 0
    · rw [h0, moonMoserNat_zero, mul_one]; exact (le_moonMoserNat n).trans' hdn
    · by_cases h1 : n - d = 1
      · rw [h1, moonMoserNat_one, mul_one]; exact (le_moonMoserNat n).trans' (by omega)
      · have hnd2 : 2 ≤ n - d := by omega
        rcases (by omega : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ 5 ≤ d) with
          rfl | rfl | rfl | rfl | hd5
        · rw [one_mul]; exact moonMoserNat_mono (by omega)
        · rw [show n = (n - 2) + 2 by omega, Nat.add_sub_cancel]
          exact two_mul_moonMoserNat_le_add_two hnd2
        · rw [show n = (n - 3) + 3 by omega, Nat.add_sub_cancel, moonMoserNat_add_three hnd2]
        · rw [show n = (n - 4) + 4 by omega, Nat.add_sub_cancel]
          exact four_mul_moonMoserNat_le_add_four hnd2
        · have ih3 := ih (d - 3) (by omega) (n := n - 3) (by omega) (by omega)
          rw [show (n - 3) - (d - 3) = n - d by omega] at ih3
          calc d * moonMoserNat (n - d)
              ≤ (3 * (d - 3)) * moonMoserNat (n - d) := Nat.mul_le_mul_right _ (by omega)
            _ = 3 * ((d - 3) * moonMoserNat (n - d)) := by ring
            _ ≤ 3 * moonMoserNat (n - 3) := Nat.mul_le_mul_left 3 ih3
            _ = moonMoserNat n := by
                conv_rhs => rw [show n = (n - 3) + 3 by omega, moonMoserNat_add_three (by omega)]

private lemma misCount_le_sum_closedNeighborFinset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (x : V) :
    G.misCount ≤ ∑ v ∈ G.closedNeighborFinset x, (G.induce (G.closedNeighborSet v)ᶜ).misCount := by
  classical
  have hsub : G.maximalIndepFinsets ⊆
      (G.closedNeighborFinset x).biUnion fun v ↦ G.maximalIndepFinsets.filter fun S ↦ v ∈ S := by
    intro S hS; have hmax := (G.mem_maximalIndepFinsets_iff S).mp hS
    by_contra hno; simp only [Finset.mem_biUnion, Finset.mem_filter, not_exists, not_and] at hno
    have hxS : x ∉ S := fun hx ↦ hno x (G.self_mem_closedNeighborFinset x) hS hx
    have hins : G.IsIndepSet (insert x (S : Set V)) := by
      rintro a (ha | ha) b (hb | hb) hab hadj
      · exact hab (ha.trans hb.symm)
      · rw [ha] at hadj; exact hno b ((G.mem_closedNeighborFinset x b).mpr (Or.inr hadj)) hS hb
      · rw [hb] at hadj
        exact hno a ((G.mem_closedNeighborFinset x a).mpr (Or.inr hadj.symm)) hS ha
      · exact hmax.1 ha hb hab hadj
    exact hxS (hmax.2 hins (Set.subset_insert x (S : Set V)) (Set.mem_insert x (S : Set V)))
  calc G.misCount = G.maximalIndepFinsets.card := G.misCount_def
    _ ≤ ((G.closedNeighborFinset x).biUnion
          fun v ↦ G.maximalIndepFinsets.filter fun S ↦ v ∈ S).card := Finset.card_le_card hsub
    _ ≤ ∑ v ∈ G.closedNeighborFinset x, (G.maximalIndepFinsets.filter fun S ↦ v ∈ S).card :=
        Finset.card_biUnion_le
    _ = ∑ v ∈ G.closedNeighborFinset x, (G.induce (G.closedNeighborSet v)ᶜ).misCount :=
        Finset.sum_congr rfl fun v _ ↦ G.card_filter_mem_maximalIndepFinsets v

/-- Every finite simple graph `G` has at most `moonMoserNat (Fintype.card V)` maximal independent
sets. -/
theorem misCount_le_moonMoserNat {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G.misCount ≤ moonMoserNat (Fintype.card V) := by
  classical
  suffices h : ∀ n : ℕ, ∀ {W : Type _} [Fintype W] (H : SimpleGraph W),
      Fintype.card W = n → H.misCount ≤ moonMoserNat n from h (Fintype.card V) G rfl
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W _ H hcard
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have : IsEmpty W := Fintype.card_eq_zero_iff.mp hcard
      rw [H.misCount_of_isEmpty, moonMoserNat_zero]
    · obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp (hcard ▸ hn)
      obtain ⟨x, -, hxmin⟩ := Finset.exists_min_image Finset.univ
        (fun v : W ↦ (H.closedNeighborFinset v).card) ⟨v₀, Finset.mem_univ v₀⟩
      let d := (H.closedNeighborFinset x).card
      have hd1 : 1 ≤ d := Finset.card_pos.mpr ⟨x, H.self_mem_closedNeighborFinset x⟩
      have hdn : d ≤ n := hcard ▸ (H.closedNeighborFinset x).card_le_univ
      calc H.misCount
          ≤ ∑ v ∈ H.closedNeighborFinset x, (H.induce (H.closedNeighborSet v)ᶜ).misCount :=
              misCount_le_sum_closedNeighborFinset H x
        _ ≤ ∑ _v ∈ H.closedNeighborFinset x, moonMoserNat (n - d) := by
              refine Finset.sum_le_sum fun v _ ↦ ?_
              have hle : d ≤ (H.closedNeighborFinset v).card := hxmin v (Finset.mem_univ v)
              have hc : Fintype.card ↥(H.closedNeighborSet v)ᶜ =
                  n - (H.closedNeighborFinset v).card := by
                rw [card_compl_set_of_finset (by rw [H.coe_closedNeighborFinset v]), hcard]
              exact (ih _ (by omega) (H.induce _) rfl).trans (moonMoserNat_mono (by omega))
        _ = d * moonMoserNat (n - d) := by simp [d]
        _ ≤ moonMoserNat n := mul_moonMoserNat_le hd1 hdn

private lemma misCount_comap_finCongr {m n : ℕ} (h : m = n) (G : SimpleGraph (Fin m)) :
    (G.comap (finCongr h.symm)).misCount = G.misCount := by
  let iso : G ≃g G.comap (finCongr h.symm) :=
    ⟨finCongr h, fun {u v} ↦ by
      change G.Adj ((finCongr h.symm) ((finCongr h) u))
        ((finCongr h.symm) ((finCongr h) v)) ↔ G.Adj u v; simp⟩
  exact (SimpleGraph.misCount_congr iso).symm

private lemma misCount_sum_fin {a b : ℕ} (G : SimpleGraph (Fin a)) (H : SimpleGraph (Fin b)) :
    ∃ K : SimpleGraph (Fin (a + b)), K.misCount = G.misCount * H.misCount := by
  let e : Fin a ⊕ Fin b ≃ Fin (a + b) := finSumFinEquiv
  let K : SimpleGraph (Fin (a + b)) := (G ⊕g H).comap e.symm
  let iso : (G ⊕g H) ≃g K :=
    ⟨e, fun {u v} ↦ by
      change (G ⊕g H).Adj (e.symm (e u)) (e.symm (e v)) ↔ (G ⊕g H).Adj u v; simp⟩
  exact ⟨K, (SimpleGraph.misCount_congr iso.symm).trans (SimpleGraph.misCount_sum G H)⟩

private lemma exists_misCount_three_mul_add {k m n : ℕ} (H : SimpleGraph (Fin m))
    (heq : 3 * k + m = n) : ∃ G : SimpleGraph (Fin n), G.misCount = 3 ^ k * H.misCount := by
  have h3 : ∀ t : ℕ, ∃ G : SimpleGraph (Fin (3 * t)), G.misCount = 3 ^ t := fun t ↦ by
    induction t with
    | zero => exact ⟨⊥, SimpleGraph.misCount_bot⟩
    | succ t ih =>
      obtain ⟨G, hG⟩ := ih
      obtain ⟨K, hK⟩ := misCount_sum_fin G (⊤ : SimpleGraph (Fin 3))
      rw [hG, SimpleGraph.misCount_top, Fintype.card_fin] at hK
      have hmul : 3 * t + 3 = 3 * (t + 1) := by ring
      exact ⟨K.comap (finCongr hmul.symm), by rw [misCount_comap_finCongr hmul, hK, pow_succ]⟩
  obtain ⟨G, hG⟩ := h3 k; obtain ⟨K, hK⟩ := misCount_sum_fin G H
  exact ⟨K.comap (finCongr heq.symm), by rw [misCount_comap_finCongr heq, hK, hG]⟩

/-- For every `n : ℕ`, there exists a simple graph on `Fin n` achieving `moonMoserNat n` maximal
independent sets. -/
theorem exists_misCount_eq_moonMoserNat (n : ℕ) :
    ∃ G : SimpleGraph (Fin n), G.misCount = moonMoserNat n := by
  rcases eq_or_ne n 1 with rfl | hn1
  · exact ⟨⊥, by simp [SimpleGraph.misCount_bot]⟩
  · rcases (by omega : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2) with h0 | h1 | h2
    · obtain ⟨G, hG⟩ := exists_misCount_three_mul_add (⊥ : SimpleGraph (Fin 0))
        (by omega : 3 * (n / 3) + 0 = n)
      exact ⟨G, by rw [hG, SimpleGraph.misCount_bot, mul_one, moonMoserNat_of_mod_eq_zero h0]⟩
    · obtain ⟨G, hG⟩ := exists_misCount_three_mul_add (⊤ : SimpleGraph (Fin 4))
        (by omega : 3 * (n / 3 - 1) + 4 = n)
      exact ⟨G, by rw [hG, SimpleGraph.misCount_top, Fintype.card_fin,
        moonMoserNat_of_mod_eq_one hn1 h1]; ring⟩
    · obtain ⟨G, hG⟩ := exists_misCount_three_mul_add (⊤ : SimpleGraph (Fin 2))
        (by omega : 3 * (n / 3) + 2 = n)
      exact ⟨G, by rw [hG, SimpleGraph.misCount_top, Fintype.card_fin,
        moonMoserNat_of_mod_eq_two h2]; ring⟩

/-- Exact determination of the maximum number of maximal independent sets on `n` vertices. -/
theorem misMax_eq_moonMoserNat (n : ℕ) : misMax n = moonMoserNat n :=
  misMax_eq_iff.mpr ⟨fun G ↦ by simpa using misCount_le_moonMoserNat G,
    exists_misCount_eq_moonMoserNat n⟩

/-- Real-valued Moon–Moser formula for `misMax n` whenever `n ≠ 1` (in particular for `2 ≤ n`). -/
theorem cast_misMax_eq_moonMoserBound {n : ℕ} (hn : n ≠ 1) :
    (misMax n : ℝ) = moonMoserBound n := by
  rw [misMax_eq_moonMoserNat, cast_moonMoserNat_eq_moonMoserBound hn]

/-- Boundary witness at `n = 1`: `misMax 1 = 1` whereas `moonMoserBound 1 = 4 / 3`. -/
theorem cast_misMax_one_ne_moonMoserBound : (misMax 1 : ℝ) ≠ moonMoserBound 1 := by
  rw [misMax_one, moonMoserBound_of_mod_eq_one (by norm_num)]; norm_num


/-- Miller–Muller / Moon–Moser exponential bound: every finite simple graph `G` has at most
`3 ^ (|V| / 3)` maximal independent sets. -/
theorem misCount_le_three_rpow_div_three {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (G.misCount : ℝ) ≤ (3 : ℝ) ^ ((Fintype.card V : ℝ) / 3) := by
  have hle : (G.misCount : ℝ) ≤ (moonMoserNat (Fintype.card V) : ℝ) := by
    exact_mod_cast misCount_le_moonMoserNat G
  refine hle.trans ?_
  set n := Fintype.card V
  by_cases hn1 : n = 1
  · rw [hn1, moonMoserNat_one, Nat.cast_one]
    exact Real.one_le_rpow (by norm_num) (by positivity)
  · rcases (show n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 by omega) with h0 | h1 | h2
    · rw [moonMoserNat_of_mod_eq_zero h0]
      have hexp : ((n : ℝ) / 3) = ((n / 3 : ℕ) : ℝ) := by
        have hm : n = 3 * (n / 3) := by omega
        conv_lhs => rw [hm]
        push_cast; ring
      rw [hexp, Real.rpow_natCast]; push_cast; rfl
    · rw [moonMoserNat_of_mod_eq_one hn1 h1]
      set k := n / 3 - 1
      have hm : n = 3 * k + 4 := by omega
      have hexp : ((n : ℝ) / 3) = (k : ℝ) + 4 / 3 := by
        rw [hm]; push_cast; ring
      have h4 : (4 : ℝ) ≤ (3 : ℝ) ^ ((4 : ℝ) / 3) := by
        have h64 : ((4 : ℝ) ^ (3 : ℝ)) ^ ((1 : ℝ) / 3) ≤
            ((3 : ℝ) ^ (4 : ℝ)) ^ ((1 : ℝ) / 3) :=
          Real.rpow_le_rpow (by positivity) (by norm_num) (by positivity)
        rw [← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)] at h64
        norm_num at h64 ⊢
        exact h64
      rw [hexp, Real.rpow_add (by norm_num), Real.rpow_natCast]
      push_cast
      have hk_pos : (0 : ℝ) < (3 : ℝ) ^ k := by positivity
      nlinarith
    · rw [moonMoserNat_of_mod_eq_two h2]
      set k := n / 3
      have hm : n = 3 * k + 2 := by omega
      have hexp : ((n : ℝ) / 3) = (k : ℝ) + 2 / 3 := by
        rw [hm]; push_cast; ring
      have h2_le : (2 : ℝ) ≤ (3 : ℝ) ^ ((2 : ℝ) / 3) := by
        have h8 : ((2 : ℝ) ^ (3 : ℝ)) ^ ((1 : ℝ) / 3) ≤
            ((3 : ℝ) ^ (2 : ℝ)) ^ ((1 : ℝ) / 3) :=
          Real.rpow_le_rpow (by positivity) (by norm_num) (by positivity)
        rw [← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)] at h8
        norm_num at h8 ⊢
        exact h8
      rw [hexp, Real.rpow_add (by norm_num), Real.rpow_natCast]
      push_cast
      have hk_pos : (0 : ℝ) < (3 : ℝ) ^ k := by positivity
      nlinarith

end MoonMoser

/-! ### 2. `{1}`-Transversals and $k$-Partiteness -/

section Partiteness

/-- Every `2`-uniform hypergraph admitting a `{1}`-transversal is `2`-partite. -/
theorem isKPartite_two_of_isATransversal_singleton_one {V : Type*} [Fintype V]
    {H : UniformHypergraph 2 V} {S : Finset V} (hS : IsATransversal H ({1} : Set ℕ) S) :
    IsKPartite H 2 := by
  classical
  rw [isKPartite_iff]; refine ⟨fun v ↦ if v ∈ S then 0 else 1, fun i ↦ ?_⟩
  rw [isStronglyIndep_iff]; intro e he
  have hcard1 : ((e : Set V) ∩ (S : Set V)).ncard = 1 :=
    Set.mem_singleton_iff.mp (isATransversal_iff.mp hS e he)
  fin_cases i
  · have hfilt : (Finset.univ.filter fun v : V ↦ (if v ∈ S then (0 : Fin 2) else 1) = 0) = S := by
      ext v; simp
    dsimp; rw [hfilt, hcard1]
  · have hfilt : (Finset.univ.filter fun v : V ↦ (if v ∈ S then (0 : Fin 2) else 1) = 1) =
        Finset.univ \ S := by ext v; simp
    dsimp; rw [hfilt, ncard_inter_sdiff_univ_of_mem_edges he S, hcard1]

/-- The `3`-uniform hypergraph on `4` vertices consisting of the three triples containing vertex
`0` (a `{1}`-transversal witness that is not `3`-partite). -/
def linkTriangleHypergraph : UniformHypergraph 3 (Fin 4) where
  edges := {{0, 1, 2}, {0, 1, 3}, {0, 2, 3}}
  edge_card e he := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl <;> decide

lemma linkTriangleHypergraph_def :
    linkTriangleHypergraph =
      ⟨{{0, 1, 2}, {0, 1, 3}, {0, 2, 3}}, fun e he ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl <;> decide⟩ := by rfl

lemma edges_linkTriangleHypergraph :
    linkTriangleHypergraph.edges = {{0, 1, 2}, {0, 1, 3}, {0, 2, 3}} := by rfl

/-- `linkTriangleHypergraph` has no isolated vertices. -/
theorem hasNoIsolatedVertices_linkTriangleHypergraph :
    HasNoIsolatedVertices linkTriangleHypergraph := by
  rw [hasNoIsolatedVertices_iff, edges_linkTriangleHypergraph]; intro v
  fin_cases v <;> first
    | exact ⟨{0, 1, 2}, by decide, by decide⟩
    | exact ⟨{0, 1, 3}, by decide, by decide⟩

/-- `{0}` is a `{1}`-transversal of `linkTriangleHypergraph`. -/
theorem isATransversal_singleton_one_linkTriangleHypergraph :
    IsATransversal linkTriangleHypergraph ({1} : Set ℕ) {0} := by
  rw [isATransversal_iff_card_inter, edges_linkTriangleHypergraph]; intro e he
  simp only [Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl <;> decide

/-- `linkTriangleHypergraph` is not `3`-partite (every pair of distinct vertices lies in a common
hyperedge). -/
theorem not_isKPartite_three_linkTriangleHypergraph :
    ¬ IsKPartite linkTriangleHypergraph 3 := by
  rw [isKPartite_iff]; rintro ⟨c, hc⟩
  obtain ⟨u, v, huv, hceq⟩ := Fintype.exists_ne_map_eq_of_card_lt c (by simp)
  have hsi := isStronglyIndep_iff_forall_pair.mp (hc (c u))
  have hpair : ∃ e ∈ linkTriangleHypergraph.edges, u ∈ e ∧ v ∈ e := by
    rw [edges_linkTriangleHypergraph]
    fin_cases u <;> fin_cases v <;> first
      | exact absurd rfl huv
      | exact ⟨{0, 1, 2}, by decide, by decide, by decide⟩
      | exact ⟨{0, 1, 3}, by decide, by decide, by decide⟩
      | exact ⟨{0, 2, 3}, by decide, by decide, by decide⟩
  obtain ⟨e, he, hue, hve⟩ := hpair
  exact hsi u (by simp) v (by simp [hceq]) huv e he ⟨hue, hve⟩

end Partiteness

/-! ### 3. General $A$-Transversal Extremal Properties -/

section PropObservations

private noncomputable def isolatedFinset {r : ℕ} {V : Type*} [Fintype V]
    (H : UniformHypergraph r V) : Finset V := by
  classical exact Finset.univ.filter fun v : V ↦ ∀ e ∈ H.edges, v ∉ e

private lemma mem_isolatedFinset_iff {r : ℕ} {V : Type*} [Fintype V]
    {H : UniformHypergraph r V} {v : V} : v ∈ isolatedFinset H ↔ ∀ e ∈ H.edges, v ∉ e := by
  classical simp [isolatedFinset]

private lemma hasNoIsolatedVertices_iff_isolatedFinset_eq_empty {r : ℕ} {V : Type*} [Fintype V]
    {H : UniformHypergraph r V} : HasNoIsolatedVertices H ↔ isolatedFinset H = ∅ := by
  rw [hasNoIsolatedVertices_iff, Finset.eq_empty_iff_forall_notMem]
  exact forall_congr' fun v ↦ by simp [mem_isolatedFinset_iff]

/-- In any hypergraph without isolated vertices, `∅` is the unique `{0}`-transversal. -/
theorem maxATransversalsNoIso_singleton_zero {r n : ℕ} (hr : 1 ≤ r) (hn : r ≤ n) :
    maxATransversalsNoIso ({0} : Set ℕ) r n = 1 := by
  classical
  have hunique : ∀ H : UniformHypergraph r (Fin n), HasNoIsolatedVertices H →
      aTransversalCount H ({0} : Set ℕ) = 1 := fun H hH ↦ by
    have hset : aTransversalFinsets H ({0} : Set ℕ) = {∅} := by
      ext S; simp only [mem_aTransversalFinsets_iff, isATransversal_iff_card_inter,
        Set.mem_singleton_iff, Finset.mem_singleton]
      refine ⟨fun hS ↦ Finset.eq_empty_iff_forall_notMem.mpr fun v hvS ↦ ?_,
        fun hS e _ ↦ by simp [hS]⟩
      obtain ⟨e, he, hve⟩ := hasNoIsolatedVertices_iff.mp hH v
      exact absurd (hS e he) (Finset.card_pos.mpr ⟨v, Finset.mem_inter.mpr ⟨hve, hvS⟩⟩).ne'
    rw [aTransversalCount_def, hset, Finset.card_singleton]
  have hcomp : HasNoIsolatedVertices (UniformHypergraph.complete r (Fin n)) :=
    hasNoIsolatedVertices_complete hr (by simpa using hn)
  exact (maxATransversalsNoIso_eq_iff (Or.inl ⟨hr, hn⟩)).mpr
    ⟨fun H hH ↦ (hunique H hH).le, UniformHypergraph.complete r (Fin n), hcomp, hunique _ hcomp⟩

/-- Every hypergraph has a unique maximal `{0}`-transversal (the set of isolated vertices). -/
theorem maxMaximalATransversals_singleton_zero (r n : ℕ) :
    maxMaximalATransversals ({0} : Set ℕ) r n = 1 := by
  classical
  refine maxMaximalATransversals_eq_iff.mpr ⟨fun H ↦ ?_, UniformHypergraph.empty r (Fin n),
    maximalATransversalCount_empty_hypergraph r _⟩
  have htr_iff : ∀ S : Finset (Fin n),
      IsATransversal H ({0} : Set ℕ) S ↔ S ⊆ isolatedFinset H := fun S ↦ by
    rw [isATransversal_iff_card_inter]
    refine ⟨fun h v hv ↦ mem_isolatedFinset_iff.mpr fun e he hve ↦
        absurd (h e he) (Finset.card_pos.mpr ⟨v, Finset.mem_inter.mpr ⟨hve, hv⟩⟩).ne',
      fun h e he ↦ Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun v hv ↦
        (mem_isolatedFinset_iff.mp (h (Finset.mem_inter.mp hv).2)) e he
          (Finset.mem_inter.mp hv).1)⟩
  have hset : maximalATransversalFinsets H ({0} : Set ℕ) = {isolatedFinset H} := by
    ext S; simp only [mem_maximalATransversalFinsets_iff, isMaximalATransversal_iff,
      Finset.mem_singleton]
    refine ⟨fun ⟨hS, hmax⟩ ↦ hmax ((htr_iff _).mpr Finset.Subset.rfl) ((htr_iff S).mp hS), ?_⟩
    rintro rfl
    exact ⟨(htr_iff _).mpr Finset.Subset.rfl, fun T hT hsub ↦
      Finset.Subset.antisymm hsub ((htr_iff T).mp hT)⟩
  rw [maximalATransversalCount_def, hset, Finset.card_singleton]

/-- Whenever `r ∈ A`, `Finset.univ` is the unique maximal `A`-transversal of every `r`-uniform
hypergraph. -/
theorem maxMaximalATransversals_eq_one_of_mem {A : Set ℕ} {r n : ℕ} (hr : r ∈ A) :
    maxMaximalATransversals A r n = 1 :=
  maxMaximalATransversals_eq_iff.mpr ⟨fun _ ↦ (maximalATransversalCount_of_mem hr).le,
    UniformHypergraph.empty r (Fin n), maximalATransversalCount_of_mem hr⟩

/-- In any hypergraph without isolated vertices, `Finset.univ` is the unique `{r}`-transversal. -/
theorem maxATransversalsNoIso_singleton_self {r n : ℕ} (hr : 1 ≤ r) (hn : r ≤ n) :
    maxATransversalsNoIso ({r} : Set ℕ) r n = 1 := by
  classical
  have hunique : ∀ H : UniformHypergraph r (Fin n), HasNoIsolatedVertices H →
      aTransversalCount H ({r} : Set ℕ) = 1 := fun H hH ↦ by
    have hset : aTransversalFinsets H ({r} : Set ℕ) = {Finset.univ} := by
      ext S; simp only [mem_aTransversalFinsets_iff, isATransversal_iff_card_inter,
        Set.mem_singleton_iff, Finset.mem_singleton]
      refine ⟨fun hS ↦ Finset.eq_univ_iff_forall.mpr fun v ↦ ?_,
        fun h e he ↦ by rw [h, Finset.inter_univ, H.edge_card e he]⟩
      obtain ⟨e, he, hve⟩ := hasNoIsolatedVertices_iff.mp hH v
      exact (Finset.inter_eq_left.mp <| Finset.eq_of_subset_of_card_le
        Finset.inter_subset_left (by rw [hS e he, H.edge_card e he])) hve
    rw [aTransversalCount_def, hset, Finset.card_singleton]
  have hcomp : HasNoIsolatedVertices (UniformHypergraph.complete r (Fin n)) :=
    hasNoIsolatedVertices_complete hr (by simpa using hn)
  exact (maxATransversalsNoIso_eq_iff (Or.inl ⟨hr, hn⟩)).mpr
    ⟨fun H hH ↦ (hunique H hH).le, UniformHypergraph.complete r (Fin n), hcomp, hunique _ hcomp⟩

/-- Every subset of vertices is a `{0, …, r}`-transversal. -/
theorem maxATransversalsNoIso_Iic_self {r n : ℕ} (hr : 1 ≤ r) (hn : r ≤ n) :
    maxATransversalsNoIso (Set.Iic r) r n = 2 ^ n := by
  refine le_antisymm (maxATransversalsNoIso_le_two_pow _ r n) ?_
  refine (le_maxATransversalsNoIso_iff (Or.inl ⟨hr, hn⟩)).mpr
    ⟨UniformHypergraph.complete r (Fin n), hasNoIsolatedVertices_complete hr (by simpa using hn),
      ?_⟩
  have hset : aTransversalFinsets (UniformHypergraph.complete r (Fin n)) (Set.Iic r) =
      Finset.univ := by
    ext S; rw [mem_aTransversalFinsets_iff]
    exact ⟨fun _ ↦ Finset.mem_univ _, fun _ ↦ isATransversal_Iic_r _ S⟩
  rw [aTransversalCount_def, hset, Finset.card_univ, Fintype.card_finset, Fintype.card_fin]

private def primalSimpleGraph {r : ℕ} {V : Type*} (H : UniformHypergraph r V) :
    SimpleGraph V where
  Adj u v := u ≠ v ∧ ∃ e ∈ H.edges, u ∈ e ∧ v ∈ e
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, let ⟨e, he, hu, hv⟩ := h.2; ⟨e, he, hv, hu⟩⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private lemma mem_iff_mem_of_reachable_zero_self {r : ℕ} {V : Type*}
    {H : UniformHypergraph r V} {S : Finset V} (hS : IsATransversal H ({0, r} : Set ℕ) S)
    {u v : V} (hreach : (primalSimpleGraph H).Reachable u v) : u ∈ S ↔ v ∈ S := by
  classical
  rw [isATransversal_iff_card_inter] at hS; obtain ⟨p⟩ := hreach
  induction p with
  | nil => rfl
  | @cons a b _ hab _ ih =>
    refine Iff.trans ?_ ih
    obtain ⟨-, e, he, hae, hbe⟩ := hab
    rcases hS e he with h0 | hr
    · have hemp : e ∩ S = ∅ := Finset.card_eq_zero.mp h0
      exact ⟨fun ha ↦ absurd (hemp ▸ Finset.mem_inter.mpr ⟨hae, ha⟩) (Finset.notMem_empty _),
        fun hb ↦ absurd (hemp ▸ Finset.mem_inter.mpr ⟨hbe, hb⟩) (Finset.notMem_empty _)⟩
    · have hsub : e ⊆ S := Finset.inter_eq_left.mp <| Finset.eq_of_subset_of_card_le
        Finset.inter_subset_left (by rw [hr, H.edge_card e he])
      exact ⟨fun _ ↦ hsub hbe, fun _ ↦ hsub hae⟩

private lemma aTransversalCount_complete_zero_self {r m : ℕ}
    (hm : (r = 1 ∧ m = 1) ∨ (2 ≤ r ∧ r ≤ m)) :
    aTransversalCount (UniformHypergraph.complete r (Fin m)) ({0, r} : Set ℕ) = 2 := by
  classical
  have hm_pos : 0 < m := by omega
  have hemp_ne : (∅ : Finset (Fin m)) ≠ Finset.univ := fun h ↦ by
    have hc := congrArg Finset.card h; simp only [Finset.card_empty, Finset.card_univ,
      Fintype.card_fin] at hc; omega
  have hset : aTransversalFinsets (UniformHypergraph.complete r (Fin m)) ({0, r} : Set ℕ) =
      {∅, Finset.univ} := by
    ext S; simp only [mem_aTransversalFinsets_iff, isATransversal_iff_card_inter,
      Set.mem_insert_iff, Set.mem_singleton_iff, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun hS ↦ ?_, fun h e he ↦ by
      rcases h with rfl | rfl
      · simp
      · rw [Finset.inter_univ, (UniformHypergraph.complete r (Fin m)).edge_card e he]
        exact Or.inr rfl⟩
    by_cases hemp : S = ∅; · exact Or.inl hemp
    by_cases huniv : S = Finset.univ; · exact Or.inr huniv
    exfalso
    obtain ⟨u, huS⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
    obtain ⟨v, -, hvS⟩ := Finset.not_subset.mp fun h ↦
      huniv (Finset.eq_univ_iff_forall.mpr fun x ↦ h (Finset.mem_univ x))
    have huv : u ≠ v := fun h ↦ hvS (h ▸ huS)
    rcases hm with ⟨rfl, rfl⟩ | ⟨hr2, hrm⟩
    · exact huv (Subsingleton.elim u v)
    · obtain ⟨e, hsub_e, her⟩ := Finset.exists_superset_card_eq
        ((Finset.card_pair huv).trans_le hr2) (by simpa using hrm)
      have hcard := hS e (UniformHypergraph.mem_edges_complete.mpr her)
      have hpos : 0 < #(e ∩ S) :=
        Finset.card_pos.mpr ⟨u, Finset.mem_inter.mpr ⟨hsub_e (by simp), huS⟩⟩
      have hspos : 0 < #(e \ S) :=
        Finset.card_pos.mpr ⟨v, Finset.mem_sdiff.mpr ⟨hsub_e (by simp), hvS⟩⟩
      have hpart := Finset.card_sdiff_add_card_inter e S
      rcases hcard with h0 | hr' <;> omega
  rw [aTransversalCount_def, hset, Finset.card_pair hemp_ne]

private lemma exists_noIso_zero_self_mul (r k : ℕ) (hr : 1 ≤ r) :
    ∃ H : UniformHypergraph r (Fin (k * r)),
      HasNoIsolatedVertices H ∧ aTransversalCount H ({0, r} : Set ℕ) = 2 ^ k := by
  classical
  induction k with
  | zero =>
    let H₀ := (UniformHypergraph.empty r (Fin 0)).mapEquiv (finCongr (Nat.zero_mul r).symm)
    exact ⟨H₀, (hasNoIsolatedVertices_mapEquiv_iff _ _).mpr (hasNoIsolatedVertices_of_isEmpty _),
      by rw [aTransversalCount_mapEquiv]; simp⟩
  | succ k ih =>
    obtain ⟨Hk, hHk_iso, hHk_cnt⟩ := ih
    let Hr := UniformHypergraph.complete r (Fin r)
    have hHr_cnt : aTransversalCount Hr ({0, r} : Set ℕ) = 2 := by
      refine aTransversalCount_complete_zero_self ?_
      rcases eq_or_lt_of_le hr with rfl | h
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨h, le_rfl⟩
    let φ : Fin (k * r) ⊕ Fin r ≃ Fin ((k + 1) * r) := finSumFinEquiv.trans (finCongr (by ring))
    exact ⟨(disjSumHypergraph Hk Hr).mapEquiv φ,
      (hasNoIsolatedVertices_mapEquiv_iff _ _).mpr
        (hasNoIsolatedVertices_disjSumHypergraph_iff.mpr
          ⟨hHk_iso, hasNoIsolatedVertices_complete hr (by simp)⟩),
      by rw [aTransversalCount_mapEquiv, aTransversalCount_disjSumHypergraph,
        hHk_cnt, hHr_cnt, pow_succ]⟩

/-- The maximum number of `{0, r}`-transversals in an `r`-uniform hypergraph on `n` vertices without
isolated vertices is `2 ^ (n / r)`. -/
theorem maxATransversalsNoIso_zero_self {r n : ℕ} (hr : 1 ≤ r) (hn : r ≤ n) :
    maxATransversalsNoIso ({0, r} : Set ℕ) r n = 2 ^ (n / r) := by
  classical
  refine (maxATransversalsNoIso_eq_iff (Or.inl ⟨hr, hn⟩)).mpr ⟨fun H hH ↦ ?_, ?_⟩
  · let G := primalSimpleGraph H
    let compOf : Fin n → G.ConnectedComponent := G.connectedComponentMk
    let Φ : Finset (Fin n) → Finset G.ConnectedComponent := fun S ↦ S.image compOf
    have hinj : Set.InjOn Φ (aTransversalFinsets H ({0, r} : Set ℕ)) := by
      intro S₁ hS₁ S₂ hS₂ hEq; ext v
      have hmem : ∀ {S}, S ∈ aTransversalFinsets H ({0, r} : Set ℕ) →
          (v ∈ S ↔ compOf v ∈ Φ S) := fun {S} hS ↦
        ⟨Finset.mem_image_of_mem compOf, fun h ↦ by
          obtain ⟨u, huS, huv⟩ := Finset.mem_image.mp h
          exact (mem_iff_mem_of_reachable_zero_self (mem_aTransversalFinsets_iff.mp hS)
            (SimpleGraph.ConnectedComponent.eq.mp huv)).mp huS⟩
      rw [hmem hS₁, hmem hS₂, hEq]
    have hcomp_card : ∀ c : G.ConnectedComponent,
        r ≤ #(Finset.univ.filter fun v : Fin n ↦ compOf v = c) := fun c ↦ by
      obtain ⟨v, hv⟩ := c.nonempty_supp; have hcv : compOf v = c := (c.mem_supp_iff v).mp hv
      obtain ⟨e, he, hve⟩ := hasNoIsolatedVertices_iff.mp hH v
      have hsub : e ⊆ Finset.univ.filter fun w : Fin n ↦ compOf w = c := fun w hwe ↦ by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ w, ?_⟩; rw [← hcv]
        by_cases hvw : v = w
        · rw [hvw]
        · exact SimpleGraph.ConnectedComponent.eq.mpr
            (SimpleGraph.Adj.reachable (G := G) ⟨hvw, e, he, hve, hwe⟩).symm
      rw [← H.edge_card e he]; exact Finset.card_le_card hsub
    have hsum : Fintype.card G.ConnectedComponent * r ≤ n := by
      have hfib : (∑ c : G.ConnectedComponent,
          #(Finset.univ.filter fun v : Fin n ↦ compOf v = c)) = n := by
        simpa [Fintype.card_fin] using (Finset.card_eq_sum_card_fiberwise
          (f := compOf) (s := Finset.univ) (t := Finset.univ) fun _ _ ↦ Finset.mem_univ _).symm
      calc Fintype.card G.ConnectedComponent * r = ∑ _c : G.ConnectedComponent, r := by simp
        _ ≤ ∑ c : G.ConnectedComponent, #(Finset.univ.filter fun v : Fin n ↦ compOf v = c) :=
            Finset.sum_le_sum fun c _ ↦ hcomp_card c
        _ = n := hfib
    rw [aTransversalCount_def]
    calc #(aTransversalFinsets H ({0, r} : Set ℕ))
        ≤ #(Finset.univ : Finset (Finset G.ConnectedComponent)) :=
            Finset.card_le_card_of_injOn Φ (fun _ _ ↦ Finset.mem_univ _) hinj
      _ = 2 ^ Fintype.card G.ConnectedComponent := by rw [Finset.card_univ, Fintype.card_finset]
      _ ≤ 2 ^ (n / r) := Nat.pow_le_pow_right (by omega) ((Nat.le_div_iff_mul_le hr).mpr hsum)
  · have hq_pos : 1 ≤ n / r := (Nat.le_div_iff_mul_le hr).mpr (by simpa using hn)
    obtain ⟨H₁, hH₁_iso, hH₁_cnt⟩ := exists_noIso_zero_self_mul r (n / r - 1) hr
    let rem := r + n % r; let H₂ := UniformHypergraph.complete r (Fin rem)
    have hH₂_cnt : aTransversalCount H₂ ({0, r} : Set ℕ) = 2 := by
      refine aTransversalCount_complete_zero_self ?_
      rcases eq_or_lt_of_le hr with rfl | h
      · exact Or.inl ⟨rfl, by dsimp [rem]; omega⟩
      · exact Or.inr ⟨h, by omega⟩
    have hmul : (n / r - 1) * r + r = n / r * r := by
      calc (n / r - 1) * r + r = (n / r - 1 + 1) * r := by ring
      _ = n / r * r := by rw [Nat.sub_add_cancel hq_pos]
    have heq : (n / r - 1) * r + rem = n := by dsimp [rem]; rw [← add_assoc, hmul, Nat.div_add_mod']
    let φ : Fin ((n / r - 1) * r) ⊕ Fin rem ≃ Fin n := finSumFinEquiv.trans (finCongr heq)
    exact ⟨(disjSumHypergraph H₁ H₂).mapEquiv φ,
      (hasNoIsolatedVertices_mapEquiv_iff _ _).mpr
        (hasNoIsolatedVertices_disjSumHypergraph_iff.mpr
          ⟨hH₁_iso, hasNoIsolatedVertices_complete hr (by simp [rem])⟩),
      by rw [aTransversalCount_mapEquiv, aTransversalCount_disjSumHypergraph, hH₁_cnt, hH₂_cnt,
        ← pow_succ, show n / r - 1 + 1 = n / r by omega]⟩

/-- Complement symmetry: for `A ⊆ {0, …, r}`, `g_A^{(r)}(n) = g_{r - A}^{(r)}(n)`. -/
theorem maxATransversalsNoIso_image_sub {A : Set ℕ} {r n : ℕ} (hA : A ⊆ Set.Iic r) :
    maxATransversalsNoIso A r n = maxATransversalsNoIso ((fun a ↦ r - a) '' A) r n := by
  classical
  have hcount : ∀ H : UniformHypergraph r (Fin n),
      aTransversalCount H A = aTransversalCount H ((fun a ↦ r - a) '' A) := fun H ↦ by
    rw [aTransversalCount_def, aTransversalCount_def]
    refine Finset.card_bij (fun S _ ↦ Finset.univ \ S) (fun S hS ↦ ?_)
      (fun S₁ _ S₂ _ hEq ↦ by
        rw [← Finset.sdiff_sdiff_eq_self (Finset.subset_univ S₁),
          ← Finset.sdiff_sdiff_eq_self (Finset.subset_univ S₂), hEq])
      (fun T hT ↦ ?_)
    · rw [mem_aTransversalFinsets_iff, isATransversal_iff] at hS ⊢
      intro e he; rw [ncard_inter_sdiff_univ_of_mem_edges he S]
      exact ⟨((e : Set (Fin n)) ∩ (S : Set (Fin n))).ncard, hS e he, rfl⟩
    · refine ⟨Finset.univ \ T, ?_, Finset.sdiff_sdiff_eq_self (Finset.subset_univ T)⟩
      rw [mem_aTransversalFinsets_iff, isATransversal_iff] at hT ⊢
      intro e he; rw [ncard_inter_sdiff_univ_of_mem_edges he T]
      obtain ⟨a, haA, haEq⟩ := hT e he; have har : a ≤ r := hA haA
      have hEq' : r - ((e : Set (Fin n)) ∩ (T : Set (Fin n))).ncard = a := by
        rw [← haEq]; dsimp only; omega
      rwa [hEq']
  rw [maxATransversalsNoIso_def, maxATransversalsNoIso_def]; congr 1; ext k
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  exact ⟨fun ⟨H, hH, hk⟩ ↦ ⟨H, hH, (hcount H).symm.trans hk⟩,
    fun ⟨H, hH, hk⟩ ↦ ⟨H, hH, (hcount H).trans hk⟩⟩

private lemma maxATransversal_contains_isolatedFinset {r n a : ℕ}
    {H : UniformHypergraph r (Fin n)} {T : Finset (Fin n)}
    (hT : IsMaximalATransversal H ({a} : Set ℕ) T) : isolatedFinset H ⊆ T := by
  classical
  intro v hvI; by_contra hvT
  have hins : IsATransversal H ({a} : Set ℕ) (insert v T) := by
    rw [isATransversal_iff_card_inter]; intro e he
    have hve : v ∉ e := mem_isolatedFinset_iff.mp hvI e he
    have heq : e ∩ insert v T = e ∩ T := by
      ext x; simp only [Finset.mem_inter, Finset.mem_insert]
      exact ⟨fun ⟨hxe, hx⟩ ↦ ⟨hxe, hx.resolve_left fun hxv ↦ hve (hxv ▸ hxe)⟩,
        fun ⟨hxe, hxT⟩ ↦ ⟨hxe, Or.inr hxT⟩⟩
    rw [heq]; exact isATransversal_iff_card_inter.mp hT.isATransversal e he
  exact hvT (by rw [(isMaximalATransversal_iff.mp hT).2 hins (Finset.subset_insert v T)]; simp)

private lemma inter_union_disjoint_eq {V : Type*} [DecidableEq V] {e S K : Finset V}
    (hd : Disjoint e K) : e ∩ (S ∪ K) = e ∩ S := by
  ext x; simp only [Finset.mem_inter, Finset.mem_union]
  exact ⟨fun ⟨hxe, hx⟩ ↦ ⟨hxe, hx.elim id fun hxK ↦ (Finset.disjoint_left.mp hd hxe hxK).elim⟩,
    fun ⟨hxe, hxS⟩ ↦ ⟨hxe, Or.inl hxS⟩⟩

private lemma inter_sdiff_union_eq {V : Type*} [DecidableEq V] {e T E₁ A₁ : Finset V}
    (hd : Disjoint e E₁) (hA₁ : A₁ ⊆ E₁) : e ∩ ((T \ E₁) ∪ A₁) = e ∩ T := by
  ext x; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
  exact ⟨fun ⟨hxe, hx⟩ ↦ ⟨hxe, hx.elim And.left fun hxA ↦
    (Finset.disjoint_left.mp hd hxe (hA₁ hxA)).elim⟩,
    fun ⟨hxe, hxT⟩ ↦ ⟨hxe, Or.inl ⟨hxT, fun hxE₁ ↦ Finset.disjoint_left.mp hd hxe hxE₁⟩⟩⟩

private lemma sdiff_inter_eq_inter_of_disjoint {V : Type*} [DecidableEq V] {e T I : Finset V}
    (hd : Disjoint e I) : (T \ I) ∩ e = e ∩ T := by
  ext x; simp only [Finset.mem_inter, Finset.mem_sdiff]
  exact ⟨fun ⟨⟨hxT, _⟩, hxe⟩ ↦ ⟨hxe, hxT⟩,
    fun ⟨hxe, hxT⟩ ↦ ⟨⟨hxT, fun hxI ↦ Finset.disjoint_left.mp hd hxe hxI⟩, hxe⟩⟩

/-- For `a ≤ r ≤ n` with `1 ≤ r`, `g_{\{a\}}^{(r)}(n) = h_{\{a\}}^{(r)}(n)`. -/
theorem maxATransversalsNoIso_singleton_eq_maxMaximalATransversals {a r n : ℕ} (hr : 1 ≤ r)
    (hn : r ≤ n) (ha : a ≤ r) :
    maxATransversalsNoIso ({a} : Set ℕ) r n = maxMaximalATransversals ({a} : Set ℕ) r n := by
  classical
  have hle : maxATransversalsNoIso ({a} : Set ℕ) r n ≤
      maxMaximalATransversals ({a} : Set ℕ) r n := by
    rw [maxATransversalsNoIso_le_iff]; intro H hH
    have heq : aTransversalFinsets H ({a} : Set ℕ) =
        maximalATransversalFinsets H ({a} : Set ℕ) := by
      ext S; simp only [mem_aTransversalFinsets_iff, mem_maximalATransversalFinsets_iff,
        isMaximalATransversal_iff]
      refine ⟨fun hS ↦ ⟨hS, fun T hT hST ↦ ?_⟩, And.left⟩
      by_contra hne
      obtain ⟨v, hvT, hvS⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨hST, hne⟩)
      obtain ⟨e, he, hve⟩ := hasNoIsolatedVertices_iff.mp hH v
      have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.inter_subset_inter_left hST, fun heq_inter ↦
          hvS (Finset.mem_inter.mp (heq_inter ▸ Finset.mem_inter.mpr ⟨hve, hvT⟩)).2⟩)
      have hSa := isATransversal_iff_card_inter.mp hS e he
      have hTa := isATransversal_iff_card_inter.mp hT e he
      simp only [Set.mem_singleton_iff] at hSa hTa; omega
    rw [aTransversalCount_def, heq, ← maximalATransversalCount_def]
    exact maximalATransversalCount_le_maxMaximalATransversals_fin H
  refine le_antisymm hle ?_
  rcases eq_or_lt_of_le (Nat.zero_le a) with rfl | ha0
  · rw [maxATransversalsNoIso_singleton_zero hr hn, maxMaximalATransversals_singleton_zero]
  rcases eq_or_lt_of_le ha with rfl | har
  · rw [maxATransversalsNoIso_singleton_self hr hn,
      maxMaximalATransversals_eq_one_of_mem (Set.mem_singleton _)]
  let S_iso : Set ℕ := {k | ∃ H : UniformHypergraph r (Fin n),
    maximalATransversalCount H ({a} : Set ℕ) = maxMaximalATransversals ({a} : Set ℕ) r n ∧
      #(isolatedFinset H) = k}
  have hS_ne : S_iso.Nonempty := by
    obtain ⟨H₀, hH₀⟩ := exists_maximalATransversalCount_eq_maxMaximalATransversals ({a} : Set ℕ) r n
    exact ⟨#(isolatedFinset H₀), H₀, hH₀, rfl⟩
  obtain ⟨H, hH_max, hH_min⟩ := Nat.sInf_mem hS_ne; let I := isolatedFinset H
  have hmin_bound : ∀ H' : UniformHypergraph r (Fin n),
      maximalATransversalCount H' ({a} : Set ℕ) = maxMaximalATransversals ({a} : Set ℕ) r n →
      #I ≤ #(isolatedFinset H') := fun H' hH' ↦ by
    rw [show #I = sInf S_iso from hH_min]; exact Nat.sInf_le ⟨H', hH', rfl⟩
  rcases Nat.eq_zero_or_pos #I with hi0 | hipos
  · rw [← hH_max]
    exact (maximalATransversalCount_le_aTransversalCount H _).trans
      (aTransversalCount_le_maxATransversalsNoIso_fin
        (hasNoIsolatedVertices_iff_isolatedFinset_eq_empty.mpr (Finset.card_eq_zero.mp hi0)))
  by_cases hri : r ≤ #I
  · exfalso
    obtain ⟨E₁, hE₁I, hE₁r⟩ := Finset.exists_subset_card_eq hri
    obtain ⟨A₁, hA₁E₁, hA₁a⟩ := Finset.exists_subset_card_eq (ha.trans_eq hE₁r.symm)
    let H' : UniformHypergraph r (Fin n) :=
      { edges := insert E₁ H.edges
        edge_card := fun e he ↦ (Finset.mem_insert.mp he).elim (· ▸ hE₁r) (H.edge_card e) }
    have hE₁_disj : ∀ e ∈ H.edges, Disjoint e E₁ := fun e he ↦
      Finset.disjoint_left.mpr fun v hve hvE₁ ↦ mem_isolatedFinset_iff.mp (hE₁I hvE₁) e he hve
    let f : Finset (Fin n) → Finset (Fin n) := fun T ↦ (T \ E₁) ∪ A₁
    have hcnt_le : maximalATransversalCount H ({a} : Set ℕ) ≤
        maximalATransversalCount H' ({a} : Set ℕ) := by
      rw [maximalATransversalCount_def, maximalATransversalCount_def]
      refine Finset.card_le_card_of_injOn f (fun T hT ↦ ?_) (fun T₁ hT₁ T₂ hT₂ hEq ↦ ?_)
      · have hTmax := mem_maximalATransversalFinsets_iff.mp hT
        have hf_tr : IsATransversal H' ({a} : Set ℕ) (f T) := by
          rw [isATransversal_iff_card_inter]; intro e he
          rcases Finset.mem_insert.mp he with heq | heH
          · have hinter : E₁ ∩ f T = A₁ := by
              ext x; simp only [f, Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
              exact ⟨fun ⟨hxE₁, hx⟩ ↦ hx.elim (fun h ↦ absurd hxE₁ h.2) id,
                fun hxA₁ ↦ ⟨hA₁E₁ hxA₁, Or.inr hxA₁⟩⟩
            rw [heq, hinter, hA₁a]; exact Set.mem_singleton a
          · rw [show f T = (T \ E₁) ∪ A₁ from rfl, inter_sdiff_union_eq (hE₁_disj e heH) hA₁E₁]
            exact isATransversal_iff_card_inter.mp hTmax.isATransversal e heH
        rw [Finset.mem_coe, mem_maximalATransversalFinsets_iff, isMaximalATransversal_iff]
        refine ⟨hf_tr, fun U hU hfU ↦ ?_⟩
        have hU_H : IsATransversal H ({a} : Set ℕ) (U ∪ E₁) := by
          rw [isATransversal_iff_card_inter]; intro e heH
          rw [inter_union_disjoint_eq (hE₁_disj e heH)]
          exact isATransversal_iff_card_inter.mp hU e (Finset.mem_insert_of_mem heH)
        have hTU : T ⊆ U ∪ E₁ := fun v hvT ↦
          if hvE₁ : v ∈ E₁ then Finset.mem_union_right _ hvE₁
          else Finset.mem_union_left _
            (hfU (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hvT, hvE₁⟩)))
        have hTEq := (isMaximalATransversal_iff.mp hTmax).2 hU_H hTU
        have hE₁U_card : #(E₁ ∩ U) = a := by
          simpa using isATransversal_iff_card_inter.mp hU E₁ (Finset.mem_insert_self _ _)
        have hE₁U_eq : E₁ ∩ U = A₁ := (Finset.eq_of_subset_of_card_le
          (fun x hxA₁ ↦ Finset.mem_inter.mpr ⟨hA₁E₁ hxA₁, hfU (Finset.mem_union_right _ hxA₁)⟩)
          (by omega)).symm
        ext x; by_cases hxE₁ : x ∈ E₁
        · rw [show x ∈ U ↔ x ∈ E₁ ∩ U by simp [hxE₁], hE₁U_eq,
            show x ∈ f T ↔ x ∈ A₁ by simp [f, hxE₁]]
        · have hxf : x ∈ f T ↔ x ∈ T := by
            simp only [f, Finset.mem_union, Finset.mem_sdiff, hxE₁, not_false_eq_true, and_true]
            exact ⟨fun h ↦ h.elim id fun hxA₁ ↦ (hxE₁ (hA₁E₁ hxA₁)).elim, Or.inl⟩
          rw [hxf, show x ∈ U ↔ x ∈ U ∪ E₁ by simp [hxE₁], ← hTEq]
      · have hf_rec : ∀ T, E₁ ⊆ T → f T ∪ E₁ = T := fun T hE₁T ↦ by
          ext x; simp only [f, Finset.mem_union, Finset.mem_sdiff]
          exact ⟨fun h ↦ h.elim (fun h' ↦ h'.elim And.left fun hxA ↦ hE₁T (hA₁E₁ hxA))
            (fun hxE ↦ hE₁T hxE),
            fun hxT ↦ if hxE : x ∈ E₁ then Or.inr hxE else Or.inl (Or.inl ⟨hxT, hxE⟩)⟩
        rw [← hf_rec T₁ (hE₁I.trans (maxATransversal_contains_isolatedFinset
            (mem_maximalATransversalFinsets_iff.mp hT₁))),
          ← hf_rec T₂ (hE₁I.trans (maxATransversal_contains_isolatedFinset
            (mem_maximalATransversalFinsets_iff.mp hT₂))), hEq]
    have hH'_max : maximalATransversalCount H' ({a} : Set ℕ) =
        maxMaximalATransversals ({a} : Set ℕ) r n :=
      le_antisymm (maxMaximalATransversals_le_iff.mp le_rfl H') (hH_max ▸ hcnt_le)
    have hI'_lt : #(isolatedFinset H') < #I := by
      have hle' := Finset.card_le_card (fun v hv ↦ by
        rw [mem_isolatedFinset_iff] at hv
        exact Finset.mem_sdiff.mpr ⟨mem_isolatedFinset_iff.mpr fun e he ↦
          hv e (Finset.mem_insert_of_mem he), hv E₁ (Finset.mem_insert_self _ _)⟩ :
          isolatedFinset H' ⊆ I \ E₁)
      rw [Finset.card_sdiff_of_subset hE₁I, hE₁r] at hle'; omega
    exact absurd (hmin_bound H' hH'_max) (by omega)
  · have hir : #I < r := by omega
    have hnot_iso : ∀ v ∉ I, ∃ e ∈ H.edges, v ∈ e := fun v hvI ↦ by
      by_contra h; push Not at h; exact hvI (mem_isolatedFinset_iff.mpr h)
    have hI_ne_univ : I ≠ Finset.univ := fun h ↦ by
      have hc := congrArg Finset.card h; rw [Finset.card_univ, Fintype.card_fin] at hc; omega
    obtain ⟨v₀, -, hv₀I⟩ := Finset.not_subset.mp fun h ↦
      hI_ne_univ (Finset.eq_univ_iff_forall.mpr fun x ↦ h (Finset.mem_univ x))
    obtain ⟨E₀, hE₀, _⟩ := hnot_iso v₀ hv₀I
    have hE₀r : #E₀ = r := H.edge_card E₀ hE₀
    have hE₀_disj : Disjoint E₀ I := Finset.disjoint_left.mpr fun v hvE₀ hvI ↦
      mem_isolatedFinset_iff.mp hvI E₀ hE₀ hvE₀
    obtain ⟨Q, hQE₀, hQr⟩ := Finset.exists_subset_card_eq (show r - #I ≤ #E₀ by omega)
    have hQIr : #(Q ∪ I) = r := by
      rw [Finset.card_union_of_disjoint (Disjoint.mono_left hQE₀ hE₀_disj), hQr]; omega
    let H'' : UniformHypergraph r (Fin n) :=
      { edges := insert (Q ∪ I) H.edges
        edge_card := fun e he ↦ (Finset.mem_insert.mp he).elim (· ▸ hQIr) (H.edge_card e) }
    have hH''_iso : HasNoIsolatedVertices H'' := by
      rw [hasNoIsolatedVertices_iff]; intro v
      by_cases hvI : v ∈ I
      · exact ⟨Q ∪ I, Finset.mem_insert_self _ _, Finset.mem_union_right _ hvI⟩
      · obtain ⟨e, heH, hve⟩ := hnot_iso v hvI; exact ⟨e, Finset.mem_insert_of_mem heH, hve⟩
    have hex_J : ∀ T : Finset (Fin n), ∃ J : Finset (Fin n),
        T ∈ maximalATransversalFinsets H ({a} : Set ℕ) → J ⊆ I ∧ #J = a - #((T \ I) ∩ Q) := by
      intro T; by_cases hT : T ∈ maximalATransversalFinsets H ({a} : Set ℕ)
      · have hTmax := mem_maximalATransversalFinsets_iff.mp hT
        have hSa : #((T \ I) ∩ E₀) = a := by
          rw [sdiff_inter_eq_inter_of_disjoint hE₀_disj]
          exact isATransversal_iff_card_inter.mp hTmax.isATransversal E₀ hE₀
        have hle_sum := (Finset.card_le_card (fun x hx ↦ by
          rw [Finset.mem_inter] at hx
          exact if hxQ : x ∈ Q then Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hx.1, hxQ⟩)
            else Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx.2, hxQ⟩) :
          (T \ I) ∩ E₀ ⊆ ((T \ I) ∩ Q) ∪ (E₀ \ Q))).trans (Finset.card_union_le _ _)
        rw [hSa, Finset.card_sdiff_of_subset hQE₀, hE₀r, hQr] at hle_sum
        obtain ⟨J, hJI, hJc⟩ := Finset.exists_subset_card_eq (show a - #((T \ I) ∩ Q) ≤ #I by omega)
        exact ⟨J, fun _ ↦ ⟨hJI, hJc⟩⟩
      · exact ⟨∅, fun h ↦ absurd h hT⟩
    let chooseJ : Finset (Fin n) → Finset (Fin n) := fun T ↦ Classical.choose (hex_J T)
    let g : Finset (Fin n) → Finset (Fin n) := fun T ↦ (T \ I) ∪ chooseJ T
    have hcnt_le : maximalATransversalCount H ({a} : Set ℕ) ≤
        aTransversalCount H'' ({a} : Set ℕ) := by
      rw [maximalATransversalCount_def, aTransversalCount_def]
      refine Finset.card_le_card_of_injOn g (fun T hT ↦ ?_) (fun T₁ hT₁ T₂ hT₂ hEq ↦ ?_)
      · have hTmax := mem_maximalATransversalFinsets_iff.mp hT
        obtain ⟨hJI, hJc⟩ := Classical.choose_spec (hex_J T) (Finset.mem_coe.mp hT)
        rw [Finset.mem_coe, mem_aTransversalFinsets_iff, isATransversal_iff_card_inter]; intro e he
        rcases Finset.mem_insert.mp he with heq | heH
        · have hinter : (Q ∪ I) ∩ g T = ((T \ I) ∩ Q) ∪ chooseJ T := by
            ext x; simp only [g, Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
            exact ⟨fun ⟨hxQI, hx⟩ ↦ hx.elim (fun ⟨hxT, hxI'⟩ ↦ Or.inl ⟨⟨hxT, hxI'⟩,
                hxQI.resolve_right hxI'⟩) Or.inr,
              fun h ↦ h.elim (fun ⟨h1, hxQ⟩ ↦ ⟨Or.inl hxQ, Or.inl h1⟩)
                (fun hxJ ↦ ⟨Or.inr (hJI hxJ), Or.inr hxJ⟩)⟩
          have hdisj_JQ : Disjoint ((T \ I) ∩ Q) (chooseJ T) :=
            Finset.disjoint_left.mpr fun x hx hxJ ↦
              (Finset.mem_sdiff.mp (Finset.mem_inter.mp hx).1).2 (hJI hxJ)
          have hle_a : #((T \ I) ∩ Q) ≤ a := by
            rw [← isATransversal_iff_card_inter.mp hTmax.isATransversal E₀ hE₀,
              ← sdiff_inter_eq_inter_of_disjoint hE₀_disj]
            exact Finset.card_le_card (Finset.inter_subset_inter_left hQE₀)
          rw [heq, hinter, Finset.card_union_of_disjoint hdisj_JQ, hJc, Nat.add_sub_of_le hle_a]
          exact Set.mem_singleton a
        · have hd : Disjoint e I := Finset.disjoint_left.mpr fun v hve hvI ↦
            mem_isolatedFinset_iff.mp hvI e heH hve
          rw [show g T = (T \ I) ∪ chooseJ T from rfl, inter_sdiff_union_eq hd hJI]
          exact isATransversal_iff_card_inter.mp hTmax.isATransversal e heH
      · have hsdiff_eq : ∀ {T}, T ∈ (maximalATransversalFinsets H ({a} : Set ℕ) : Set _) →
            g T \ I = T \ I := fun {T} hT ↦ by
          have hJ := (Classical.choose_spec (hex_J T) (Finset.mem_coe.mp hT)).1
          ext x; simp only [g, Finset.mem_sdiff, Finset.mem_union]
          exact ⟨fun ⟨hx, hxI⟩ ↦ ⟨hx.elim And.left fun hxJ ↦ (hxI (hJ hxJ)).elim, hxI⟩,
            fun ⟨hxT, hxI⟩ ↦ ⟨Or.inl ⟨hxT, hxI⟩, hxI⟩⟩
        have hsub_eq : T₁ \ I = T₂ \ I := by
          rw [← hsdiff_eq hT₁, ← hsdiff_eq hT₂, hEq]
        rw [← Finset.sdiff_union_of_subset (maxATransversal_contains_isolatedFinset
            (mem_maximalATransversalFinsets_iff.mp hT₁)),
          ← Finset.sdiff_union_of_subset (maxATransversal_contains_isolatedFinset
            (mem_maximalATransversalFinsets_iff.mp hT₂)), hsub_eq]
    rw [← hH_max]
    exact hcnt_le.trans (aTransversalCount_le_maxATransversalsNoIso_fin hH''_iso)

/-- Boundary behavior for `a > r`: no hypergraph without isolated vertices admits an
`{a}`-transversal, so `g_{\{a\}}^{(r)}(n) = 0`. -/
theorem maxATransversalsNoIso_singleton_of_gt {a r n : ℕ} (hr : 1 ≤ r) (hn : r ≤ n)
    (ha : r < a) : maxATransversalsNoIso ({a} : Set ℕ) r n = 0 := by
  classical
  refine Nat.eq_zero_of_le_zero (maxATransversalsNoIso_le_iff.mpr fun H hH ↦ ?_)
  obtain ⟨v₀⟩ :=
    Fintype.card_pos_iff.mp (by rw [Fintype.card_fin]; omega : 0 < Fintype.card (Fin n))
  obtain ⟨e, he, _⟩ := hasNoIsolatedVertices_iff.mp hH v₀
  have hset : aTransversalFinsets H ({a} : Set ℕ) = ∅ := by
    ext S
    simp only [mem_aTransversalFinsets_iff, isATransversal_iff, Finset.notMem_empty, iff_false]
    intro hS; have hle := ncard_inter_le_of_mem_edges he S
    have hEq := Set.mem_singleton_iff.mp (hS e he); omega
  rw [aTransversalCount_def, hset, Finset.card_empty]

/-- Boundary behavior for `a > r`: only the empty hypergraph admits a maximal `{a}`-transversal, so
`h_{\{a\}}^{(r)}(n) = 1`. -/
theorem maxMaximalATransversals_singleton_of_gt {a r n : ℕ} (ha : r < a) :
    maxMaximalATransversals ({a} : Set ℕ) r n = 1 := by
  refine maxMaximalATransversals_eq_iff.mpr ⟨fun H ↦ ?_, UniformHypergraph.empty r (Fin n),
    maximalATransversalCount_empty_hypergraph r _⟩
  rcases H.edges.eq_empty_or_nonempty with hemp | ⟨e, he⟩
  · rw [UniformHypergraph.ext (hemp.trans UniformHypergraph.edges_empty.symm),
      maximalATransversalCount_empty_hypergraph]
  · have hcnt0 : maximalATransversalCount H ({a} : Set ℕ) = 0 := by
      rw [maximalATransversalCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro S hS; have hle := ncard_inter_le_of_mem_edges he S
      have hEq := Set.mem_singleton_iff.mp
        (isATransversal_iff.mp (mem_maximalATransversalFinsets_iff.mp hS).isATransversal e he)
      omega
    omega

/-- Explicit `r < a` counterexample (`a = 4, r = 3, n = 6`) showing that `a ≤ r` is required when
equating `g_{\{a\}}^{(r)}(n)` with `h_{\{a\}}^{(r)}(n)`. -/
theorem maxATransversalsNoIso_ne_maxMaximal_four_three_six :
    maxATransversalsNoIso ({4} : Set ℕ) 3 6 = 0 ∧
      maxMaximalATransversals ({4} : Set ℕ) 3 6 = 1 ∧
      maxATransversalsNoIso ({4} : Set ℕ) 3 6 ≠ maxMaximalATransversals ({4} : Set ℕ) 3 6 :=
  ⟨maxATransversalsNoIso_singleton_of_gt (by omega) (by omega) (by omega),
    maxMaximalATransversals_singleton_of_gt (by omega), by
    rw [maxATransversalsNoIso_singleton_of_gt (by omega) (by omega) (by omega),
      maxMaximalATransversals_singleton_of_gt (by omega)]; omega⟩

end PropObservations

end Papers.arxiv_2211_14101
