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

import PaperLib.Combinatorics.GirthRamseyTheory.CycleGirth
import PaperLib.Combinatorics.GirthRamseyTheory.ErdosGirth
import PaperLib.Combinatorics.GirthRamseyTheory.ForestRamsey
import Mathlib.Data.Finset.Sort
import TauCeti.Combinatorics.SimpleGraph.Acyclic

/-!
# Ordered Ramsey Goodness, Expansion, and Monotone Caterpillars

Formalization of ordered Ramsey goodness from Balko and Poljak, *On off-diagonal ordered Ramsey
numbers of nested matchings*, `arXiv:2201.07637` (`main.tex`,
Subsections 2.2 and 4.1), proved under standard Lean axioms:

1. **Ordered Ramsey goodness (`IsOrderedRamseyGoodAt`, `IsOrderedRamseyGood`)**: `n`-goodness,
   goodness, downward monotonicity, Chvátal lower bound, order-iso and reversal invariance.
2. **Good ordered graphs are trees**: every good ordered graph is an ordered tree.
3. **Ordered stars and joins**: `orderedStarGraph`, `orderedJoin`, connectivity, tree
   preservation, associativity, and order-reversal duality.
4. **Rightmost-copy extraction and expansion theorem**: vertex peeling for rightmost copies and
   preservation of `n`-goodness under left and right joins with one-sided stars.
5. **Monotone caterpillars and witnesses**: `orderedStarJoinList`, `IsMonotoneCaterpillar`, join
   and reversal closure, stars/paths as caterpillars, goodness corollary, and witnesses.

## Main declarations

- `IsOrderedRamseyGoodAt`, `isOrderedRamseyGoodAt_def`, `isOrderedRamseyGoodAt_iff`,
  `IsOrderedRamseyGoodAt.{finite,connected,one_le,of_succ}`,
  `le_orderedRamseyNumber₂_top_of_connected`, `isOrderedRamseyGoodAt_iff_orderedRamseyNumber₂_le`,
  `isOrderedRamseyGoodAt_congr`, `isOrderedRamseyGoodAt_map_orderIso_iff`,
  `isOrderedRamseyGoodAt_reverseOrderedGraph_iff`.
- `IsOrderedRamseyGood`, `isOrderedRamseyGood_def`, `isOrderedRamseyGood_iff`,
  `IsOrderedRamseyGood.{finite,connected,isOrderedRamseyGoodAt,isTree}`,
  `isOrderedRamseyGood_congr`, `isOrderedRamseyGood_map_orderIso_iff`,
  `isOrderedRamseyGood_reverseOrderedGraph_iff`.
- `orderedStarGraph`, `orderedStarGraph_{def,adj,one_one}`, `connected_orderedStarGraph`,
  `isTree_orderedStarGraph`, `reverseOrderedGraph_orderedStarGraph`, `orderedJoin`,
  `orderedJoin_{def,adj,adj_left,adj_right,assoc}`, `connected_orderedJoin`, `isTree_orderedJoin`,
  `reverseOrderedGraph_orderedJoin`.
- `exists_finset_isRightmost_orderedCopy`,
  `IsOrderedRamseyGoodAt.orderedJoin_orderedStarGraph_one_right`,
  `IsOrderedRamseyGoodAt.orderedJoin_orderedStarGraph_left_one`,
  `IsOrderedRamseyGoodAt.orderedStarGraph_left_one_orderedJoin`,
  `IsOrderedRamseyGoodAt.orderedStarGraph_one_right_orderedJoin`,
  `IsOrderedRamseyGoodAt.orderedJoin_orderedStarGraph_expansion`.
- `orderedStarJoinList`, `IsMonotoneCaterpillar`,
  `isMonotoneCaterpillar_{def,iff,fin_iff,reverseOrderedGraph_iff,orderedStarGraph,pathGraph}`,
  `IsMonotoneCaterpillar.{finite,of_orderIso,orderedJoin,isTree,isOrderedRamseyGood}`,
  `isOrderedRamseyGood_{orderedStarGraph,pathGraph,pathGraph_three,orderedStarGraph_two_two}`,
  `not_isOrderedRamseyGood_cycleGraph_three`.

## Source correspondence

Source: `main.tex` (`arXiv:2201.07637`, Subsection 2.2
, lines 265–336, and Subsection 4.1, lines 675–723):
- Lines 278–286: `IsOrderedRamseyGoodAt`, `IsOrderedRamseyGood`, `IsOrderedRamseyGoodAt.of_succ`,
  `le_orderedRamseyNumber₂_top_of_connected`.
- Proposition  (lines 293–296): `IsOrderedRamseyGood.isTree`.
- Lines 301–306: `orderedStarGraph`, `orderedJoin`, `orderedJoin_assoc`, `connected_orderedJoin`.
- Lemma  (lines 681–685): `exists_finset_isRightmost_orderedCopy`.
- Theorem  (lines 316–319):
  `IsOrderedRamseyGoodAt.orderedJoin_orderedStarGraph_*`,
  `IsOrderedRamseyGoodAt.orderedStarGraph_*_orderedJoin`,
  `IsOrderedRamseyGoodAt.orderedJoin_orderedStarGraph_expansion`.
- Lines 323–330 & unlabelled Corollary (lines 328–330): `orderedStarJoinList`,
  `IsMonotoneCaterpillar`, `IsMonotoneCaterpillar.isOrderedRamseyGood`,
  `isOrderedRamseyGood_{orderedStarGraph,pathGraph}`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset SimpleGraph

namespace Papers.arxiv_2201_07637

private lemma map_castOrderIso_rfl {a : ℕ} (G : SimpleGraph (Fin a)) :
    G.map (Fin.castOrderIso rfl).toEquiv = G := by ext u v; simp

private lemma map_castOrderIso_comp {a b c : ℕ} (h₁ : a = b) (h₂ : b = c)
    (G : SimpleGraph (Fin a)) :
    (G.map (Fin.castOrderIso h₁).toEquiv).map (Fin.castOrderIso h₂).toEquiv =
      G.map (Fin.castOrderIso (h₁.trans h₂)).toEquiv := by subst h₁ h₂; ext u v; simp

private lemma map_castOrderIso_adj {a b : ℕ} (h : a = b) (G : SimpleGraph (Fin a))
    {u v : Fin b} :
    (G.map (Fin.castOrderIso h).toEquiv).Adj u v ↔ G.Adj ⟨u.1, by omega⟩ ⟨v.1, by omega⟩ := by
  subst h; simp

private lemma eq_map_castOrderIso_of_map_eq {a b : ℕ} (h : a = b) {G : SimpleGraph (Fin a)}
    {H : SimpleGraph (Fin b)} (heq : G.map (Fin.castOrderIso h).toEquiv = H) :
    H.map (Fin.castOrderIso h.symm).toEquiv = G := by
  subst h; simpa [map_castOrderIso_rfl] using heq.symm

private lemma rev_fin_val {k : ℕ} (u : Fin k) : u.rev.1 = k - 1 - u.1 := by
  simp only [Fin.val_rev]; omega

private lemma adj_fin_congr {a : ℕ} {G : SimpleGraph (Fin a)} {x y x' y' : Fin a}
    (hx : x.1 = x'.1) (hy : y.1 = y'.1) (h : G.Adj x' y') : G.Adj x y := by
  obtain rfl : x = x' := Fin.ext hx; obtain rfl : y = y' := Fin.ext hy; exact h

/-! ### 1. Ordered Ramsey goodness -/

section OrderedRamseyGoodness

/-- A finite linearly ordered graph `G` is `n`-good if it is connected and
`OR(G, K_n^<) = (|W| - 1) * (n - 1) + 1`. -/
def IsOrderedRamseyGoodAt {W : Type*} [LinearOrder W] (n : ℕ) (G : SimpleGraph W) : Prop :=
  Finite W ∧ G.Connected ∧
    orderedRamseyNumber₂ G (⊤ : SimpleGraph (Fin n)) = (Nat.card W - 1) * (n - 1) + 1

section GoodnessCoreAPI

variable {W W' : Type*} [LinearOrder W] [LinearOrder W']

/-- Definitional expansion of `IsOrderedRamseyGoodAt`. -/
theorem isOrderedRamseyGoodAt_def (n : ℕ) (G : SimpleGraph W) :
    IsOrderedRamseyGoodAt n G =
      (Finite W ∧ G.Connected ∧
        orderedRamseyNumber₂ G (⊤ : SimpleGraph (Fin n)) = (Nat.card W - 1) * (n - 1) + 1) :=
  rfl

/-- Characterization of `IsOrderedRamseyGoodAt`. -/
theorem isOrderedRamseyGoodAt_iff {n : ℕ} {G : SimpleGraph W} :
    IsOrderedRamseyGoodAt n G ↔
      Finite W ∧ G.Connected ∧
        orderedRamseyNumber₂ G (⊤ : SimpleGraph (Fin n)) = (Nat.card W - 1) * (n - 1) + 1 :=
  Iff.rfl

/-- An `n`-good ordered graph has finite vertex set. -/
theorem IsOrderedRamseyGoodAt.finite {n : ℕ} {G : SimpleGraph W}
    (hG : IsOrderedRamseyGoodAt n G) : Finite W := hG.1

/-- An `n`-good ordered graph is connected. -/
theorem IsOrderedRamseyGoodAt.connected {n : ℕ} {G : SimpleGraph W}
    (hG : IsOrderedRamseyGoodAt n G) : G.Connected := hG.2.1

/-- An `n`-good ordered graph satisfies `1 ≤ n`. -/
theorem IsOrderedRamseyGoodAt.one_le {n : ℕ} {G : SimpleGraph W}
    (hG : IsOrderedRamseyGoodAt n G) : 1 ≤ n := by
  have := hG.finite
  by_contra hlt; have hn0 : n = 0 := by omega
  subst hn0
  have hle : orderedRamseyNumber₂ G (⊤ : SimpleGraph (Fin 0)) ≤ 0 := by
    rw [orderedRamseyNumber₂_le_iff, isOrderedRamsey₂_top_iff_compl]
    exact fun _ ↦ Or.inr
      ⟨OrderedCopy.ofStrictMono Fin.elim0 (fun x ↦ Fin.elim0 x) (fun {u} ↦ Fin.elim0 u)⟩
  have heq := hG.2.2; simp only [Nat.zero_sub, mul_zero, zero_add] at heq; omega

/-- Order-preserving graph isomorphisms preserve `IsOrderedRamseyGoodAt`. -/
theorem isOrderedRamseyGoodAt_congr {n : ℕ} {G : SimpleGraph W} {G' : SimpleGraph W'}
    (e : W ≃o W') (he : ∀ u v, G.Adj u v ↔ G'.Adj (e u) (e v)) :
    IsOrderedRamseyGoodAt n G ↔ IsOrderedRamseyGoodAt n G' := by
  have hGG' : G ⊑ₒ G' := ⟨OrderedCopy.ofStrictMono e e.strictMono fun huv ↦ (he _ _).mp huv⟩
  have hG'G : G' ⊑ₒ G := ⟨OrderedCopy.ofStrictMono e.symm e.symm.strictMono fun {u v} huv ↦
    (he (e.symm u) (e.symm v)).mpr (by simpa using huv)⟩
  have hOR : orderedRamseyNumber₂ G (⊤ : SimpleGraph (Fin n)) =
      orderedRamseyNumber₂ G' (⊤ : SimpleGraph (Fin n)) := by
    simp only [orderedRamseyNumber₂_def]
    congr 1; ext N
    exact ⟨fun h ↦ h.mono_target hG'G IsOrderedContained.rfl,
      fun h ↦ h.mono_target hGG' IsOrderedContained.rfl⟩
  let φ : G ≃g G' := ⟨e.toEquiv, by intro u v; exact (he u v).symm⟩
  have hfin : Finite W ↔ Finite W' :=
    ⟨fun _ ↦ Finite.of_equiv W e.toEquiv, fun _ ↦ Finite.of_equiv W' e.symm.toEquiv⟩
  rw [isOrderedRamseyGoodAt_def, isOrderedRamseyGoodAt_def, hfin, φ.connected_iff, hOR,
    Nat.card_congr e.toEquiv]

/-- Pushing an ordered graph along an order isomorphism preserves `IsOrderedRamseyGoodAt`. -/
theorem isOrderedRamseyGoodAt_map_orderIso_iff {n : ℕ} (e : W ≃o W') (G : SimpleGraph W) :
    IsOrderedRamseyGoodAt n (G.map e.toEquiv) ↔ IsOrderedRamseyGoodAt n G :=
  (isOrderedRamseyGoodAt_congr e fun _ _ ↦ (Iso.map e.toEquiv G).map_adj_iff.symm).symm

/-- Order reversal on `Fin m` preserves `IsOrderedRamseyGoodAt`. -/
@[simp]
theorem isOrderedRamseyGoodAt_reverseOrderedGraph_iff {m n : ℕ} {G : SimpleGraph (Fin m)} :
    IsOrderedRamseyGoodAt n (reverseOrderedGraph G) ↔ IsOrderedRamseyGoodAt n G := by
  have hOR : orderedRamseyNumber₂ (reverseOrderedGraph G) (⊤ : SimpleGraph (Fin n)) =
      orderedRamseyNumber₂ G (⊤ : SimpleGraph (Fin n)) := by
    rw [← orderedRamseyNumber₂_reverseOrderedGraph G (⊤ : SimpleGraph (Fin n)),
      reverseOrderedGraph_top]
  rw [isOrderedRamseyGoodAt_def, isOrderedRamseyGoodAt_def,
    (reverseOrderedGraphIso G).connected_iff, hOR]

end GoodnessCoreAPI

section GoodnessAPI

variable {W : Type*} [Finite W] [LinearOrder W]

/-- Chvátal-style lower bound for connected ordered graphs versus complete graphs. -/
theorem le_orderedRamseyNumber₂_top_of_connected {G : SimpleGraph W} (hG : G.Connected)
    {n : ℕ} (hn : 1 ≤ n) :
    (Nat.card W - 1) * (n - 1) + 1 ≤ orderedRamseyNumber₂ G (⊤ : SimpleGraph (Fin n)) :=
  (hG.le_edgeRamseyNumber₂_completeGraph hn).trans (edgeRamseyNumber₂_le_orderedRamseyNumber₂ G _)

/-- For `1 ≤ n`, `n`-goodness reduces to connectivity and the upper bound on `OR(G, K_n^<)`. -/
theorem isOrderedRamseyGoodAt_iff_orderedRamseyNumber₂_le {n : ℕ} (hn : 1 ≤ n)
    {G : SimpleGraph W} :
    IsOrderedRamseyGoodAt n G ↔
      G.Connected ∧
        orderedRamseyNumber₂ G (⊤ : SimpleGraph (Fin n)) ≤ (Nat.card W - 1) * (n - 1) + 1 :=
  ⟨fun h ↦ ⟨h.2.1, h.2.2.le⟩,
   fun ⟨hc, hle⟩ ↦ ⟨‹Finite W›, hc,
     le_antisymm hle (le_orderedRamseyNumber₂_top_of_connected hc hn)⟩⟩

/-- Every connected finite linearly ordered graph is `1`-good. -/
@[simp]
theorem isOrderedRamseyGoodAt_one {G : SimpleGraph W} :
    IsOrderedRamseyGoodAt 1 G ↔ G.Connected := by
  rw [isOrderedRamseyGoodAt_iff_orderedRamseyNumber₂_le le_rfl]
  refine ⟨fun h ↦ h.1, fun hc ↦ ⟨hc, ?_⟩⟩
  simp only [tsub_self, mul_zero, zero_add, orderedRamseyNumber₂_le_iff,
    isOrderedRamsey₂_top_iff_compl]
  exact fun _ ↦ Or.inr ⟨OrderedCopy.ofStrictMono (fun _ ↦ (0 : Fin 1))
    (fun _ _ _ ↦ by omega) (fun {i j} hij ↦ absurd (Subsingleton.elim i j) hij)⟩

end GoodnessAPI

/-- For `1 ≤ n`, `(n + 1)`-goodness implies `n`-goodness. -/
theorem IsOrderedRamseyGoodAt.of_succ {W : Type*} [LinearOrder W] {n : ℕ} (hn : 1 ≤ n)
    {G : SimpleGraph W} (hG : IsOrderedRamseyGoodAt (n + 1) G) : IsOrderedRamseyGoodAt n G := by
  have := hG.finite
  rw [isOrderedRamseyGoodAt_iff_orderedRamseyNumber₂_le hn]
  refine ⟨hG.connected, ?_⟩
  rw [orderedRamseyNumber₂_le_iff, isOrderedRamsey₂_top_iff_compl]
  have hW : 1 ≤ Nat.card W := by have := hG.connected.nonempty; exact Nat.card_pos
  let M₀ := (Nat.card W - 1) * (n - 1) + 1
  intro R; by_contra hno; rw [not_or] at hno
  have hM₀_add : M₀ + (Nat.card W - 1) = (Nat.card W - 1) * n + 1 := by
    have hn_eq : n = (n - 1) + 1 := (Nat.sub_add_cancel hn).symm
    dsimp only [M₀]; conv_rhs => rw [hn_eq, mul_add, mul_one]
    omega
  let R' : SimpleGraph (Fin (M₀ + (Nat.card W - 1))) :=
    SimpleGraph.mk (fun u v ↦
        (∃ (hu : u.1 < M₀) (hv : v.1 < M₀), R.Adj ⟨u.1, hu⟩ ⟨v.1, hv⟩) ∨
          (M₀ ≤ u.1 ∧ M₀ ≤ v.1 ∧ u ≠ v))
      ⟨fun _ _ h ↦ h.imp (fun ⟨hu, hv, ha⟩ ↦ ⟨hv, hu, ha.symm⟩)
          (fun ⟨hu, hv, hne⟩ ↦ ⟨hv, hu, hne.symm⟩)⟩
      ⟨fun _ h ↦ h.elim (fun ⟨_, _, ha⟩ ↦ R.loopless.irrefl _ ha) (fun ⟨_, _, hne⟩ ↦ hne rfl)⟩
  have hG2 : orderedRamseyNumber₂ G (⊤ : SimpleGraph (Fin (n + 1))) =
      (Nat.card W - 1) * n + 1 := by simpa using hG.2.2
  have hRam : (⊤ : SimpleGraph (Fin (M₀ + (Nat.card W - 1)))).IsOrderedRamsey₂
      G (⊤ : SimpleGraph (Fin (n + 1))) := by
    rw [← orderedRamseyNumber₂_le_iff, hG2, ← hM₀_add]
  rcases isOrderedRamsey₂_top_iff_compl.mp hRam R' with ⟨⟨f⟩⟩ | ⟨⟨g⟩⟩
  · have hwalk : ∀ {x y : W}, G.Walk x y → ((f x).1 < M₀ ↔ (f y).1 < M₀) := fun p ↦ by
      induction p with
      | nil => rfl
      | @cons a b _ hab _ ih =>
        have hstep : (f a).1 < M₀ ↔ (f b).1 < M₀ := by
          rcases f.map_adj hab with ⟨ha, hb, _⟩ | ⟨ha, hb, _⟩
          · exact ⟨fun _ ↦ hb, fun _ ↦ ha⟩
          · exact ⟨fun h ↦ absurd h (not_lt.mpr ha), fun h ↦ absurd h (not_lt.mpr hb)⟩
        exact hstep.trans ih
    let w₀ : W := hG.connected.nonempty.some
    by_cases hw₀ : (f w₀).1 < M₀
    · have hlt : ∀ w : W, (f w).1 < M₀ := fun w ↦ (hwalk (hG.connected w₀ w).some).mp hw₀
      refine hno.1 ⟨OrderedCopy.ofStrictMono (fun w ↦ ⟨(f w).1, hlt w⟩)
        (fun _ _ h ↦ f.strictMono h) fun {a b} hab ↦ ?_⟩
      rcases f.map_adj hab with ⟨_, _, hadj⟩ | ⟨ha, _, _⟩
      · exact hadj
      · exact absurd (hlt a) (not_lt.mpr ha)
    · have hge : ∀ w : W, M₀ ≤ (f w).1 := fun w ↦
        not_lt.mp fun hlt ↦ hw₀ ((hwalk (hG.connected w₀ w).some).mpr hlt)
      have := Fintype.ofFinite W
      let φ : W → Fin (Nat.card W - 1) := fun w ↦
        ⟨(f w).1 - M₀, by have := (f w).isLt; have := hge w; omega⟩
      have hinj : Function.Injective φ := fun a b hab ↦ by
        have hval : (f a).1 - M₀ = (f b).1 - M₀ := congrArg Fin.val hab
        have := hge a; have := hge b; exact f.injective (Fin.ext (by omega))
      have hcard := Fintype.card_le_of_injective φ hinj
      rw [Fintype.card_fin, ← Nat.card_eq_fintype_card] at hcard; omega
  · have hlt : ∀ i : Fin n, (g i.castSucc).1 < M₀ := fun i ↦ by
      by_contra hnot; have hi : M₀ ≤ (g i.castSucc).1 := not_lt.mp hnot
      have hlast : M₀ ≤ (g (Fin.last n)).1 :=
        hi.trans (le_of_lt (g.strictMono (Fin.castSucc_lt_last i)))
      exact (g.map_adj (Fin.castSucc_lt_last i).ne).2
        (Or.inr ⟨hi, hlast, (g.strictMono (Fin.castSucc_lt_last i)).ne⟩)
    refine hno.2 ⟨OrderedCopy.ofStrictMono (fun i : Fin n ↦ ⟨(g i.castSucc).1, hlt i⟩)
      (fun i j hij ↦ g.strictMono (Fin.castSucc_lt_castSucc_iff.mpr hij)) fun {i j} hij ↦ ?_⟩
    refine ⟨fun hEq ↦ hij (Fin.castSucc_inj.mp (g.injective (Fin.ext
        (congrArg (Fin.val : Fin M₀ → ℕ) hEq)))),
      fun hR ↦ (g.map_adj (Fin.castSucc_inj.ne.mpr hij)).2 (Or.inl ⟨hlt i, hlt j, hR⟩)⟩

/-- A finite linearly ordered graph `G` is ordered Ramsey good if it is `n`-good for every
`n ≥ 1`. -/
def IsOrderedRamseyGood {W : Type*} [LinearOrder W] (G : SimpleGraph W) : Prop :=
  ∀ n : ℕ, 1 ≤ n → IsOrderedRamseyGoodAt n G

section GoodnessAllAPI

variable {W W' : Type*} [LinearOrder W] [LinearOrder W']

/-- Definitional expansion of `IsOrderedRamseyGood`. -/
theorem isOrderedRamseyGood_def (G : SimpleGraph W) :
    IsOrderedRamseyGood G = (∀ n : ℕ, 1 ≤ n → IsOrderedRamseyGoodAt n G) := rfl

/-- Characterization of `IsOrderedRamseyGood`. -/
theorem isOrderedRamseyGood_iff {G : SimpleGraph W} :
    IsOrderedRamseyGood G ↔ ∀ n : ℕ, 1 ≤ n → IsOrderedRamseyGoodAt n G := Iff.rfl

/-- Every ordered Ramsey good graph has a finite vertex set. -/
theorem IsOrderedRamseyGood.finite {G : SimpleGraph W} (hG : IsOrderedRamseyGood G) :
    Finite W := (hG 1 le_rfl).finite

/-- Every ordered Ramsey good graph is connected. -/
theorem IsOrderedRamseyGood.connected {G : SimpleGraph W} (hG : IsOrderedRamseyGood G) :
    G.Connected := (hG 1 le_rfl).connected

/-- Every ordered Ramsey good graph is `n`-good for each `1 ≤ n`. -/
theorem IsOrderedRamseyGood.isOrderedRamseyGoodAt {G : SimpleGraph W}
    (hG : IsOrderedRamseyGood G) {n : ℕ} (hn : 1 ≤ n) : IsOrderedRamseyGoodAt n G := hG n hn

/-- Order-preserving graph isomorphisms preserve `IsOrderedRamseyGood`. -/
theorem isOrderedRamseyGood_congr {G : SimpleGraph W} {G' : SimpleGraph W'}
    (e : W ≃o W') (he : ∀ u v, G.Adj u v ↔ G'.Adj (e u) (e v)) :
    IsOrderedRamseyGood G ↔ IsOrderedRamseyGood G' :=
  forall₂_congr fun _ _ ↦ isOrderedRamseyGoodAt_congr e he

/-- Pushing an ordered graph along an order isomorphism preserves `IsOrderedRamseyGood`. -/
theorem isOrderedRamseyGood_map_orderIso_iff (e : W ≃o W') (G : SimpleGraph W) :
    IsOrderedRamseyGood (G.map e.toEquiv) ↔ IsOrderedRamseyGood G :=
  (isOrderedRamseyGood_congr e fun _ _ ↦ (Iso.map e.toEquiv G).map_adj_iff.symm).symm

/-- Order reversal on `Fin m` preserves `IsOrderedRamseyGood`. -/
@[simp]
theorem isOrderedRamseyGood_reverseOrderedGraph_iff {m : ℕ} {G : SimpleGraph (Fin m)} :
    IsOrderedRamseyGood (reverseOrderedGraph G) ↔ IsOrderedRamseyGood G := by
  simp [isOrderedRamseyGood_iff]

end GoodnessAllAPI

end OrderedRamseyGoodness

/-! ### 2. Good ordered graphs are trees -/

section GoodAreTrees

/-- Every ordered Ramsey good graph is an ordered tree. -/
theorem IsOrderedRamseyGood.isTree {W : Type*} [LinearOrder W] {G : SimpleGraph W}
    (hG : IsOrderedRamseyGood G) : G.IsTree := by
  have := hG.finite
  refine ⟨hG.connected, ?_⟩
  by_contra hnot
  have hW : 1 ≤ Nat.card W := by have := hG.connected.nonempty; exact Nat.card_pos
  obtain ⟨N, H, hN, heg, hmul_lt⟩ :=
    exists_egirth_ge_and_mul_indepNum_lt (G.girth + 1) (k := Nat.card W) hW
  have hind_pos : 1 ≤ H.indepNum := by
    have hind : H.IsIndepSet (({(⟨0, hN⟩ : Fin N)} : Finset (Fin N)) : Set (Fin N)) := by
      simp [IsIndepSet]
    simpa using hind.card_le_indepNum
  set n := H.indepNum + 1
  have hG_free : G.OrderedFree H := by
    obtain ⟨a, w, hw, hlen⟩ := exists_girth_eq_length.mpr hnot
    have hcyc_G : cycleGraph G.girth ⊑ G :=
      (cycleGraph_isContained_iff (by have := hw.three_le_length; omega)).mpr ⟨a, w, hw, hlen.symm⟩
    have hcyc_free : (cycleGraph G.girth).Free H :=
      (le_egirth_iff_forall_free_cycleGraph.mp heg) G.girth (hlen ▸ hw.three_le_length)
        (Nat.lt_succ_self _)
    exact fun hc ↦ hcyc_free (hcyc_G.trans hc.isContained)
  have hK_free : (⊤ : SimpleGraph (Fin n)).OrderedFree Hᶜ := by
    rintro ⟨f⟩
    let S : Finset (Fin N) := Finset.univ.image f
    have hScard : #S = n := by
      rw [Finset.card_image_of_injective _ f.injective, Finset.card_univ, Fintype.card_fin]
    have hSind : H.IsIndepSet (S : Set (Fin N)) := by
      rw [isIndepSet_iff]; intro x hx y hy hne
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
      exact (f.map_adj (fun hEq ↦ hne (congrArg f hEq))).2
    have := hSind.card_le_indepNum; omega
  have hlt_OR : N < orderedRamseyNumber₂ G (⊤ : SimpleGraph (Fin n)) :=
    lt_orderedRamseyNumber₂_iff.mpr fun hRam ↦ by
      rw [isOrderedRamsey₂_top_iff_compl] at hRam; exact (hRam H).elim hG_free hK_free
  have hgood := (hG n (by omega)).2
  have hmul_le : (Nat.card W - 1) * (n - 1) + 1 ≤ Nat.card W * H.indepNum := by
    have := Nat.sub_add_cancel hW; have hsub : n - 1 = H.indepNum := Nat.add_sub_cancel _ 1
    rw [hsub]; nlinarith
  omega

end GoodAreTrees

/-! ### 3. Ordered star graphs and ordered joins -/

section OrderedStarsAndJoins

/-- The ordered star graph `S_{l, r}^<` on `l + r - 1` vertices: for `1 ≤ l` and `1 ≤ r`, the
`l`-th vertex (0-indexed `l - 1`) is adjacent to all other vertices and there are no other edges. -/
def orderedStarGraph (l r : ℕ) : SimpleGraph (Fin (l + r - 1)) where
  Adj u v := 1 ≤ l ∧ 1 ≤ r ∧ u ≠ v ∧ (u.1 + 1 = l ∨ v.1 + 1 = l)
  symm.symm _ _ h := ⟨h.1, h.2.1, h.2.2.1.symm, h.2.2.2.symm⟩
  loopless.irrefl _ h := h.2.2.1 rfl

/-- Adjacency in `orderedStarGraph l r` is decidable. -/
instance instDecidableRelOrderedStarGraphAdj (l r : ℕ) :
    DecidableRel (orderedStarGraph l r).Adj := fun u v ↦
  inferInstanceAs (Decidable (1 ≤ l ∧ 1 ≤ r ∧ u ≠ v ∧ (u.1 + 1 = l ∨ v.1 + 1 = l)))

/-- Definitional expansion of `orderedStarGraph`. -/
theorem orderedStarGraph_def (l r : ℕ) :
    orderedStarGraph l r =
      SimpleGraph.mk
        (fun u v : Fin (l + r - 1) ↦ 1 ≤ l ∧ 1 ≤ r ∧ u ≠ v ∧ (u.1 + 1 = l ∨ v.1 + 1 = l))
        ⟨fun _ _ h ↦ ⟨h.1, h.2.1, h.2.2.1.symm, h.2.2.2.symm⟩⟩ ⟨fun _ h ↦ h.2.2.1 rfl⟩ := rfl

/-- Adjacency characterization for `orderedStarGraph`. -/
@[simp, grind =]
theorem orderedStarGraph_adj (l r : ℕ) {u v : Fin (l + r - 1)} :
    (orderedStarGraph l r).Adj u v ↔ 1 ≤ l ∧ 1 ≤ r ∧ u ≠ v ∧ (u.1 + 1 = l ∨ v.1 + 1 = l) :=
  Iff.rfl

/-- The singleton ordered star `orderedStarGraph 1 1` equals `⊥` on `Fin 1`. -/
theorem orderedStarGraph_one_one : orderedStarGraph 1 1 = ⊥ := by
  ext u v; have : Subsingleton (Fin (1 + 1 - 1)) := inferInstanceAs (Subsingleton (Fin 1))
  simp [Subsingleton.elim u v]

/-- For `1 ≤ l` and `1 ≤ r`, `orderedStarGraph l r` is connected. -/
theorem connected_orderedStarGraph {l r : ℕ} (hl : 1 ≤ l) (hr : 1 ≤ r) :
    (orderedStarGraph l r).Connected := by
  let c : Fin (l + r - 1) := ⟨l - 1, by omega⟩
  have hreach : ∀ w : Fin (l + r - 1), (orderedStarGraph l r).Reachable c w := fun w ↦ by
    by_cases hwc : c = w
    · subst hwc; exact Reachable.refl _
    · exact ((orderedStarGraph_adj l r).mpr ⟨hl, hr, hwc, Or.inl (by dsimp [c]; omega)⟩).reachable
  exact { preconnected := fun u v ↦ (hreach u).symm.trans (hreach v), nonempty := ⟨c⟩ }

/-- For `1 ≤ l` and `1 ≤ r`, `orderedStarGraph l r` is an ordered tree. -/
theorem isTree_orderedStarGraph {l r : ℕ} (hl : 1 ≤ l) (hr : 1 ≤ r) :
    (orderedStarGraph l r).IsTree := by
  refine ⟨connected_orderedStarGraph hl hr, ?_⟩
  let c : Fin (l + r - 1) := ⟨l - 1, by omega⟩
  refine isAcyclic_of_forall_adj_le_eq (fun u : Fin (l + r - 1) ↦ if u = c then (0 : ℕ) else 1) ?_
  intro v u w hvu hvw hfu _
  by_cases hvc : v = c
  · subst hvc; simp only [↓reduceIte] at hfu
    have huc : u = c := by by_contra h; simp [h] at hfu
    exact absurd huc ((orderedStarGraph_adj l r).mp hvu).2.2.1.symm
  · have hc_of : ∀ x, (orderedStarGraph l r).Adj v x → x = c := fun x hvx ↦ by
      rcases ((orderedStarGraph_adj l r).mp hvx).2.2.2 with hv | hx
      · exact absurd (Fin.ext (by dsimp [c]; omega)) hvc
      · exact Fin.ext (by dsimp [c]; omega)
    exact (hc_of u hvu).trans (hc_of w hvw).symm

/-- Order reversal exchanges the two parameters of `orderedStarGraph`. -/
theorem reverseOrderedGraph_orderedStarGraph {l r : ℕ} (hl : 1 ≤ l) (hr : 1 ≤ r) :
    (reverseOrderedGraph (orderedStarGraph l r)).map
        (Fin.castOrderIso (by omega : l + r - 1 = r + l - 1)).toEquiv =
      orderedStarGraph r l := by
  ext u v
  rw [map_castOrderIso_adj, reverseOrderedGraph_adj, orderedStarGraph_adj, orderedStarGraph_adj]
  have hne : (⟨u.1, by omega⟩ : Fin (l + r - 1)).rev ≠
      (⟨v.1, by omega⟩ : Fin (l + r - 1)).rev ↔ u ≠ v :=
    not_congr ⟨fun h ↦ by
      have h' : (⟨u.1, by omega⟩ : Fin (l + r - 1)) = ⟨v.1, by omega⟩ := Fin.rev_inj.mp h
      exact Fin.ext (congrArg (Fin.val : Fin (l + r - 1) → ℕ) h'), fun h ↦ by subst h; rfl⟩
  have hu : (⟨u.1, by omega⟩ : Fin (l + r - 1)).rev.1 = l + r - 1 - 1 - u.1 := rev_fin_val _
  have hv : (⟨v.1, by omega⟩ : Fin (l + r - 1)).rev.1 = l + r - 1 - 1 - v.1 := rev_fin_val _
  rw [hne, hu, hv]
  constructor
  · rintro ⟨_, _, hne', hcen⟩; refine ⟨by omega, by omega, hne', ?_⟩
    rcases hcen with h1 | h2 <;> [exact Or.inl (by omega); exact Or.inr (by omega)]
  · rintro ⟨_, _, hne', hcen⟩; refine ⟨by omega, by omega, hne', ?_⟩
    rcases hcen with h1 | h2 <;> [exact Or.inl (by omega); exact Or.inr (by omega)]

/-- The ordered join `G + H` on `m + n - 1` vertices obtained by identifying the rightmost vertex of
`G` with the leftmost vertex of `H` (assuming `1 ≤ m` and `1 ≤ n`; otherwise `⊥`). -/
def orderedJoin {m n : ℕ} (G : SimpleGraph (Fin m)) (H : SimpleGraph (Fin n)) :
    SimpleGraph (Fin (m + n - 1)) where
  Adj u v :=
    ∃ (hm : 1 ≤ m) (hn : 1 ≤ n),
      (∃ (hu : u.1 < m) (hv : v.1 < m), G.Adj ⟨u.1, hu⟩ ⟨v.1, hv⟩) ∨
        (∃ (hu : m - 1 ≤ u.1) (hv : m - 1 ≤ v.1),
          H.Adj ⟨u.1 - (m - 1), by have := u.isLt; omega⟩
            ⟨v.1 - (m - 1), by have := v.isLt; omega⟩)
  symm.symm _ _ h := by
    rcases h with ⟨hm, hn, h⟩
    exact ⟨hm, hn, h.imp (fun ⟨hu, hv, ha⟩ ↦ ⟨hv, hu, ha.symm⟩)
      (fun ⟨hu, hv, ha⟩ ↦ ⟨hv, hu, ha.symm⟩)⟩
  loopless.irrefl _ h := by
    rcases h with ⟨_, _, h⟩
    exact h.elim (fun ⟨_, _, ha⟩ ↦ G.loopless.irrefl _ ha)
      (fun ⟨_, _, ha⟩ ↦ H.loopless.irrefl _ ha)

/-- Adjacency in `orderedJoin G H` is decidable when adjacency in `G` and `H` is decidable. -/
instance instDecidableRelOrderedJoinAdj {m n : ℕ} (G : SimpleGraph (Fin m))
    (H : SimpleGraph (Fin n)) [DecidableRel G.Adj] [DecidableRel H.Adj] :
    DecidableRel (orderedJoin G H).Adj := fun u v ↦
  if hmn : 1 ≤ m ∧ 1 ≤ n then
    decidable_of_iff
      ((if h : u.1 < m ∧ v.1 < m then G.Adj ⟨u.1, h.1⟩ ⟨v.1, h.2⟩ else False) ∨
        (if h : m - 1 ≤ u.1 ∧ m - 1 ≤ v.1 then
          H.Adj ⟨u.1 - (m - 1), by have := u.isLt; omega⟩
            ⟨v.1 - (m - 1), by have := v.isLt; omega⟩ else False))
      ⟨fun h ↦ ⟨hmn.1, hmn.2, h.imp
          (fun hG ↦ by split_ifs at hG with h'; exact ⟨h'.1, h'.2, hG⟩)
          (fun hH ↦ by split_ifs at hH with h'; exact ⟨h'.1, h'.2, hH⟩)⟩,
       fun ⟨_, _, h⟩ ↦ h.imp (fun ⟨hu, hv, hG⟩ ↦ by simp [hu, hv, hG])
        (fun ⟨hu, hv, hH⟩ ↦ by simp [hu, hv, hH])⟩
  else isFalse fun ⟨hm, hn, _⟩ ↦ hmn ⟨hm, hn⟩

/-- Definitional expansion of `orderedJoin`. -/
theorem orderedJoin_def {m n : ℕ} (G : SimpleGraph (Fin m)) (H : SimpleGraph (Fin n)) :
    orderedJoin G H =
      ({ Adj u v :=
          ∃ (hm : 1 ≤ m) (hn : 1 ≤ n),
            (∃ (hu : u.1 < m) (hv : v.1 < m), G.Adj ⟨u.1, hu⟩ ⟨v.1, hv⟩) ∨
              (∃ (hu : m - 1 ≤ u.1) (hv : m - 1 ≤ v.1),
                H.Adj ⟨u.1 - (m - 1), by have := u.isLt; omega⟩
                  ⟨v.1 - (m - 1), by have := v.isLt; omega⟩)
         symm.symm _ _ h := by
           rcases h with ⟨hm, hn, h⟩
           exact ⟨hm, hn, h.imp (fun ⟨hu, hv, ha⟩ ↦ ⟨hv, hu, ha.symm⟩)
             (fun ⟨hu, hv, ha⟩ ↦ ⟨hv, hu, ha.symm⟩)⟩
         loopless.irrefl _ h := by
           rcases h with ⟨_, _, h⟩
           exact h.elim (fun ⟨_, _, ha⟩ ↦ G.loopless.irrefl _ ha)
             (fun ⟨_, _, ha⟩ ↦ H.loopless.irrefl _ ha) } :
        SimpleGraph (Fin (m + n - 1))) := rfl

/-- Adjacency characterization for `orderedJoin`. -/
@[simp, grind =]
theorem orderedJoin_adj {m n : ℕ} (G : SimpleGraph (Fin m)) (H : SimpleGraph (Fin n))
    {u v : Fin (m + n - 1)} :
    (orderedJoin G H).Adj u v ↔
      ∃ (hm : 1 ≤ m) (hn : 1 ≤ n),
        (∃ (hu : u.1 < m) (hv : v.1 < m), G.Adj ⟨u.1, hu⟩ ⟨v.1, hv⟩) ∨
          (∃ (hu : m - 1 ≤ u.1) (hv : m - 1 ≤ v.1),
            H.Adj ⟨u.1 - (m - 1), by have := u.isLt; omega⟩
              ⟨v.1 - (m - 1), by have := v.isLt; omega⟩) :=
  Iff.rfl

/-- Adjacency on the left piece of an ordered join coincides with `G`. -/
theorem orderedJoin_adj_left {m n : ℕ} {G : SimpleGraph (Fin m)} {H : SimpleGraph (Fin n)}
    (hn : 1 ≤ n) {u v : Fin m} :
    (orderedJoin G H).Adj ⟨u.1, by have := u.isLt; omega⟩ ⟨v.1, by have := v.isLt; omega⟩ ↔
      G.Adj u v := by
  have hm : 1 ≤ m := by have := u.isLt; omega
  refine ⟨fun ⟨_, _, h⟩ ↦ ?_, fun huv ↦ ⟨hm, hn, Or.inl ⟨u.isLt, v.isLt, huv⟩⟩⟩
  rcases h with ⟨_, _, hadj⟩ | ⟨hu, hv, hadj⟩
  · exact hadj
  · simp only at hu hv; exact False.elim (H.ne_of_adj hadj (Fin.ext (by simp; omega)))

/-- Adjacency on the right piece of an ordered join coincides with `H`. -/
theorem orderedJoin_adj_right {m n : ℕ} {G : SimpleGraph (Fin m)} {H : SimpleGraph (Fin n)}
    (hm : 1 ≤ m) {u v : Fin n} :
    (orderedJoin G H).Adj ⟨m - 1 + u.1, by have := u.isLt; omega⟩
        ⟨m - 1 + v.1, by have := v.isLt; omega⟩ ↔ H.Adj u v := by
  have hn : 1 ≤ n := by have := u.isLt; omega
  refine ⟨fun ⟨_, _, h⟩ ↦ ?_, fun huv ↦ ⟨hm, hn, Or.inr ⟨by simp, by simp, ?_⟩⟩⟩
  · rcases h with ⟨hu, hv, hadj⟩ | ⟨_, _, hadj⟩
    · simp only at hu hv; exact False.elim (G.ne_of_adj hadj (Fin.ext (by simp; omega)))
    · exact adj_fin_congr (by simp) (by simp) hadj
  · exact adj_fin_congr (by simp) (by simp) huv

private lemma orderedJoin_map_left {m₁ m₂ n : ℕ} (hm : m₁ = m₂) (hn : 1 ≤ n)
    (G : SimpleGraph (Fin m₁)) (H : SimpleGraph (Fin n)) :
    (orderedJoin G H).map (Fin.castOrderIso (by omega : m₁ + n - 1 = m₂ + n - 1)).toEquiv =
      orderedJoin (G.map (Fin.castOrderIso hm).toEquiv) H := by
  subst hm; ext u v; simp

private lemma orderedJoin_map_right {m n₁ n₂ : ℕ} (hm : 1 ≤ m) (hn : n₁ = n₂)
    (G : SimpleGraph (Fin m)) (H : SimpleGraph (Fin n₁)) :
    (orderedJoin G H).map (Fin.castOrderIso (by omega : m + n₁ - 1 = m + n₂ - 1)).toEquiv =
      orderedJoin G (H.map (Fin.castOrderIso hn).toEquiv) := by
  subst hn; ext u v; simp

/-- Ordered join is associative up to canonical `Fin` reindexing. -/
theorem orderedJoin_assoc {m₁ m₂ m₃ : ℕ} (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂) (hm₃ : 1 ≤ m₃)
    (G₁ : SimpleGraph (Fin m₁)) (G₂ : SimpleGraph (Fin m₂)) (G₃ : SimpleGraph (Fin m₃)) :
    (orderedJoin (orderedJoin G₁ G₂) G₃).map
        (Fin.castOrderIso (by omega : (m₁ + m₂ - 1) + m₃ - 1 = m₁ + (m₂ + m₃ - 1) - 1)).toEquiv =
      orderedJoin G₁ (orderedJoin G₂ G₃) := by
  ext u v; have huL := u.isLt; have hvL := v.isLt
  rw [map_castOrderIso_adj, orderedJoin_adj, orderedJoin_adj]
  constructor
  · rintro ⟨_, _, ⟨ha, hb, ⟨_, _, h12⟩⟩ | ⟨ha, hb, hadj₃⟩⟩
    · have ha' : u.1 < m₁ + m₂ - 1 := ha; have hb' : v.1 < m₁ + m₂ - 1 := hb
      rcases h12 with ⟨ha₁, hb₁, hadj₁⟩ | ⟨ha₂, hb₂, hadj₂⟩
      · exact ⟨hm₁, by omega, Or.inl ⟨ha₁, hb₁, hadj₁⟩⟩
      · have ha₂' : m₁ - 1 ≤ u.1 := ha₂; have hb₂' : m₁ - 1 ≤ v.1 := hb₂
        exact ⟨hm₁, by omega, Or.inr ⟨ha₂', hb₂', ⟨hm₂, hm₃, Or.inl ⟨by dsimp only; omega,
          by dsimp only; omega, adj_fin_congr rfl rfl hadj₂⟩⟩⟩⟩
    · have ha' : m₁ + m₂ - 1 - 1 ≤ u.1 := ha; have hb' : m₁ + m₂ - 1 - 1 ≤ v.1 := hb
      exact ⟨hm₁, by omega, Or.inr ⟨by omega, by omega, ⟨hm₂, hm₃, Or.inr ⟨by dsimp only; omega,
        by dsimp only; omega, adj_fin_congr (by dsimp only; omega)
          (by dsimp only; omega) hadj₃⟩⟩⟩⟩
  · rintro ⟨_, _, ⟨hu, hv, hadj₁⟩ | ⟨hu, hv, ⟨_, _, h23⟩⟩⟩
    · exact ⟨by omega, hm₃, Or.inl ⟨by dsimp only; omega, by dsimp only; omega,
        ⟨hm₁, hm₂, Or.inl ⟨hu, hv, hadj₁⟩⟩⟩⟩
    · rcases h23 with ⟨hu₂, hv₂, hadj₂⟩ | ⟨hu₃, hv₃, hadj₃⟩
      · have hu₂' : u.1 - (m₁ - 1) < m₂ := hu₂; have hv₂' : v.1 - (m₁ - 1) < m₂ := hv₂
        exact ⟨by omega, hm₃, Or.inl ⟨by dsimp only; omega, by dsimp only; omega,
          ⟨hm₁, hm₂, Or.inr ⟨hu, hv, adj_fin_congr rfl rfl hadj₂⟩⟩⟩⟩
      · have hu₃' : m₂ - 1 ≤ u.1 - (m₁ - 1) := hu₃; have hv₃' : m₂ - 1 ≤ v.1 - (m₁ - 1) := hv₃
        exact ⟨by omega, hm₃, Or.inr ⟨by dsimp only; omega, by dsimp only; omega,
          adj_fin_congr (by dsimp only; omega) (by dsimp only; omega) hadj₃⟩⟩

/-- The ordered join of two connected graphs is connected. -/
theorem connected_orderedJoin {m n : ℕ} {G : SimpleGraph (Fin m)} {H : SimpleGraph (Fin n)}
    (hG : G.Connected) (hH : H.Connected) : (orderedJoin G H).Connected := by
  have hm : 1 ≤ m := Fin.pos_iff_nonempty.mpr hG.nonempty
  have hn : 1 ≤ n := Fin.pos_iff_nonempty.mpr hH.nonempty
  let ιL : G →g orderedJoin G H :=
    ⟨fun u ↦ ⟨u.1, by omega⟩, fun hadj ↦ (orderedJoin_adj_left hn).mpr hadj⟩
  let ιR : H →g orderedJoin G H :=
    ⟨fun v ↦ ⟨m - 1 + v.1, by have := v.isLt; omega⟩,
     fun hadj ↦ (orderedJoin_adj_right hm).mpr hadj⟩
  let p : Fin (m + n - 1) := ⟨m - 1, by omega⟩
  have hp : ∀ x : Fin (m + n - 1), (orderedJoin G H).Reachable x p := fun x ↦ by
    by_cases hx : x.1 < m
    · exact (hG ⟨x.1, hx⟩ ⟨m - 1, by omega⟩).map ιL
    · have hreach := (hH ⟨x.1 - (m - 1), by have := x.isLt; omega⟩ ⟨0, hn⟩).map ιR
      simpa [ιR, p, show m - 1 + (x.1 - (m - 1)) = x.1 by omega, Fin.ext_iff] using hreach
  exact { preconnected := fun u v ↦ (hp u).trans (hp v).symm, nonempty := ⟨p⟩ }

/-- The ordered join of two ordered trees is an ordered tree. -/
theorem isTree_orderedJoin {m n : ℕ} {G : SimpleGraph (Fin m)} {H : SimpleGraph (Fin n)}
    (hG : G.IsTree) (hH : H.IsTree) : (orderedJoin G H).IsTree := by
  classical
  have hm : 1 ≤ m := Fin.pos_iff_nonempty.mpr hG.connected.nonempty
  have hn : 1 ≤ n := Fin.pos_iff_nonempty.mpr hH.connected.nonempty
  rw [isTree_iff_connected_and_card]
  refine ⟨connected_orderedJoin hG.connected hH.connected, ?_⟩
  let ιL : Fin m ↪ Fin (m + n - 1) :=
    ⟨fun u ↦ ⟨u.1, by omega⟩, fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
  let ιR : Fin n ↪ Fin (m + n - 1) :=
    ⟨fun v ↦ ⟨m - 1 + v.1, by have := v.isLt; omega⟩,
     fun _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; simp at this; omega)⟩
  have hEq : (orderedJoin G H).edgeFinset =
      G.edgeFinset.map ιL.sym2Map ∪ H.edgeFinset.map ιR.sym2Map := by
    ext e; induction e using Sym2.ind with | _ u v =>
      simp only [mem_edgeFinset, mem_edgeSet, Finset.mem_union, Finset.mem_map,
        Function.Embedding.sym2Map_apply]
      constructor
      · rintro ⟨_, _, ⟨hu, hv, hadj⟩ | ⟨hu, hv, hadj⟩⟩
        · exact Or.inl ⟨s(⟨u.1, hu⟩, ⟨v.1, hv⟩), hadj,
            Sym2.eq_iff.mpr (Or.inl ⟨Fin.ext rfl, Fin.ext rfl⟩)⟩
        · refine Or.inr ⟨s(⟨u.1 - (m - 1), by have := u.isLt; omega⟩,
              ⟨v.1 - (m - 1), by have := v.isLt; omega⟩), hadj,
            Sym2.eq_iff.mpr (Or.inl ⟨Fin.ext ?_, Fin.ext ?_⟩)⟩
          · change m - 1 + (u.1 - (m - 1)) = u.1; omega
          · change m - 1 + (v.1 - (m - 1)) = v.1; omega
      · rintro (⟨e', he', hm'⟩ | ⟨e', he', hm'⟩)
        · induction e' using Sym2.ind with | _ a b =>
            rw [Sym2.map_mk, Sym2.eq_iff] at hm'
            rcases hm' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            exacts [(orderedJoin_adj_left hn).mpr he', ((orderedJoin_adj_left hn).mpr he').symm]
        · induction e' using Sym2.ind with | _ a b =>
            rw [Sym2.map_mk, Sym2.eq_iff] at hm'
            rcases hm' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            exacts [(orderedJoin_adj_right hm).mpr he', ((orderedJoin_adj_right hm).mpr he').symm]
  have hdisj : Disjoint (G.edgeFinset.map ιL.sym2Map) (H.edgeFinset.map ιR.sym2Map) := by
    refine Finset.disjoint_left.mpr fun e h1 h2 ↦ ?_
    obtain ⟨e₁, he₁, rfl⟩ := Finset.mem_map.mp h1
    obtain ⟨e₂, _, hm₂⟩ := Finset.mem_map.mp h2
    induction e₁ using Sym2.ind with | _ a₁ b₁ =>
      induction e₂ using Sym2.ind with | _ a₂ b₂ =>
        rw [Function.Embedding.sym2Map_apply, Function.Embedding.sym2Map_apply,
          Sym2.map_mk, Sym2.map_mk, Sym2.eq_iff] at hm₂
        have ha₁ := a₁.isLt; have hb₁ := b₁.isLt
        rcases hm₂ with ⟨hA, hB⟩ | ⟨hA, hB⟩
        · have hA' : m - 1 + a₂.1 = a₁.1 := congrArg Fin.val hA
          have hB' : m - 1 + b₂.1 = b₁.1 := congrArg Fin.val hB
          exact G.ne_of_adj (mem_edgeFinset.mp he₁) (Fin.ext (by dsimp only; omega))
        · have hA' : m - 1 + a₂.1 = b₁.1 := congrArg Fin.val hA
          have hB' : m - 1 + b₂.1 = a₁.1 := congrArg Fin.val hB
          exact G.ne_of_adj (mem_edgeFinset.mp he₁) (Fin.ext (by dsimp only; omega))
  have hcardG := hG.card_edgeFinset; have hcardH := hH.card_edgeFinset
  rw [Fintype.card_fin] at hcardG hcardH
  rw [Nat.card_eq_fintype_card, ← edgeFinset_card, hEq, Finset.card_union_of_disjoint hdisj,
    Finset.card_map, Finset.card_map, Nat.card_fin]
  omega

/-- Order reversal anti-distributes over `orderedJoin` up to canonical `Fin` reindexing. -/
theorem reverseOrderedGraph_orderedJoin {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (G : SimpleGraph (Fin m)) (H : SimpleGraph (Fin n)) :
    (reverseOrderedGraph (orderedJoin G H)).map
        (Fin.castOrderIso (by omega : m + n - 1 = n + m - 1)).toEquiv =
      orderedJoin (reverseOrderedGraph H) (reverseOrderedGraph G) := by
  ext u v; have huL := u.isLt; have hvL := v.isLt
  rw [map_castOrderIso_adj, reverseOrderedGraph_adj, orderedJoin_adj, orderedJoin_adj]
  constructor
  · rintro ⟨_, _, ⟨ha, hb, hadj⟩ | ⟨ha, hb, hadj⟩⟩
    · simp only [rev_fin_val] at ha hb
      refine ⟨hn, hm, Or.inr ⟨by omega, by omega, ?_⟩⟩
      rw [reverseOrderedGraph_adj]
      exact adj_fin_congr (by simp only [rev_fin_val]; omega)
        (by simp only [rev_fin_val]; omega) hadj
    · simp only [rev_fin_val] at ha hb
      refine ⟨hn, hm, Or.inl ⟨by omega, by omega, ?_⟩⟩
      rw [reverseOrderedGraph_adj]
      exact adj_fin_congr (by simp only [rev_fin_val]; omega)
        (by simp only [rev_fin_val]; omega) hadj
  · rintro ⟨_, _, ⟨hu, hv, hadj⟩ | ⟨hu, hv, hadj⟩⟩
    · rw [reverseOrderedGraph_adj] at hadj
      refine ⟨hm, hn, Or.inr ⟨by simp only [rev_fin_val]; omega,
        by simp only [rev_fin_val]; omega, ?_⟩⟩
      exact adj_fin_congr (by simp only [rev_fin_val]; omega)
        (by simp only [rev_fin_val]; omega) hadj
    · rw [reverseOrderedGraph_adj] at hadj
      refine ⟨hm, hn, Or.inl ⟨by simp only [rev_fin_val]; omega,
        by simp only [rev_fin_val]; omega, ?_⟩⟩
      exact adj_fin_congr (by simp only [rev_fin_val]; omega)
        (by simp only [rev_fin_val]; omega) hadj

private lemma orderedJoin_orderedStarGraph_left_right_eq {l r : ℕ} (hl : 1 ≤ l) (hr : 1 ≤ r) :
    (orderedJoin (orderedStarGraph l 1) (orderedStarGraph 1 r)).map
        (Fin.castOrderIso (by omega : (l + 1 - 1) + (1 + r - 1) - 1 = l + r - 1)).toEquiv =
      orderedStarGraph l r := by
  ext u v; have huL := u.isLt; have hvL := v.isLt
  rw [map_castOrderIso_adj, orderedJoin_adj, orderedStarGraph_adj]
  simp only [orderedStarGraph_adj, ne_eq]
  constructor
  · rintro ⟨_, _, ⟨_, _, _, _, hab, hcen⟩ | ⟨_, _, _, _, hab, hcen⟩⟩ <;>
      (refine ⟨hl, hr, fun h ↦ hab (by subst h; rfl), ?_⟩
       rcases hcen with h1 | h1 <;> [exact Or.inl (by omega); exact Or.inr (by omega)])
  · rintro ⟨_, _, huv, hcen⟩; refine ⟨by omega, by omega, ?_⟩
    rcases hcen with hu | hv
    · by_cases hv' : v.1 < l + 1 - 1
      · exact Or.inl ⟨by omega, hv', hl, le_rfl,
          fun h ↦ huv (Fin.ext (congrArg (Fin.val : Fin (l + 1 - 1) → ℕ) h)), Or.inl (by omega)⟩
      · exact Or.inr ⟨by omega, by omega, le_rfl, hr,
          fun h ↦ huv (Fin.ext (by
            have hval := congrArg (Fin.val : Fin (1 + r - 1) → ℕ) h
            dsimp only at hval; omega)),
          Or.inl (by omega)⟩
    · by_cases hu' : u.1 < l + 1 - 1
      · exact Or.inl ⟨hu', by omega, hl, le_rfl,
          fun h ↦ huv (Fin.ext (congrArg (Fin.val : Fin (l + 1 - 1) → ℕ) h)), Or.inr (by omega)⟩
      · exact Or.inr ⟨by omega, by omega, le_rfl, hr,
          fun h ↦ huv (Fin.ext (by
            have hval := congrArg (Fin.val : Fin (1 + r - 1) → ℕ) h
            dsimp only at hval; omega)),
          Or.inr (by omega)⟩

end OrderedStarsAndJoins

/-! ### 4. Rightmost copies and the expansion theorem -/

section ExpansionTheorem

/-- Vertex-peeling lemma for rightmost copies: for `G` on `Fin m` (`1 ≤ m`) with
`N = OR(G, K_n^<)`, every `R` on `Fin M` (`N ≤ M`) either contains `K_n^<` in `Rᶜ`, or has
`M - N + 1` vertices that are each the rightmost vertex of some ordered copy of `G` in `R`. -/
theorem exists_finset_isRightmost_orderedCopy {m n M : ℕ} (hm : 1 ≤ m)
    {G : SimpleGraph (Fin m)} (hNM : orderedRamseyNumber₂ G (⊤ : SimpleGraph (Fin n)) ≤ M)
    (R : SimpleGraph (Fin M)) :
    (⊤ : SimpleGraph (Fin n)) ⊑ₒ Rᶜ ∨
      ∃ W : Finset (Fin M),
        #W = M - orderedRamseyNumber₂ G (⊤ : SimpleGraph (Fin n)) + 1 ∧
          ∀ w ∈ W, ∃ f : OrderedCopy G R, f ⟨m - 1, by omega⟩ = w := by
  set N := orderedRamseyNumber₂ G (⊤ : SimpleGraph (Fin n))
  suffices h : ∀ k M' : ℕ, M' = N + k → ∀ R' : SimpleGraph (Fin M'),
      (⊤ : SimpleGraph (Fin n)) ⊑ₒ R'ᶜ ∨
        ∃ W : Finset (Fin M'), #W = k + 1 ∧
          ∀ w ∈ W, ∃ f : OrderedCopy G R', f ⟨m - 1, by omega⟩ = w from h (M - N) M (by omega) R
  intro k; induction k with
  | zero =>
    intro M' hM' R'
    have hRam : (⊤ : SimpleGraph (Fin M')).IsOrderedRamsey₂ G (⊤ : SimpleGraph (Fin n)) :=
      orderedRamseyNumber₂_le_iff.mp (by omega)
    rcases isOrderedRamsey₂_top_iff_compl.mp hRam R' with ⟨⟨f⟩⟩ | hK
    · refine Or.inr ⟨{f ⟨m - 1, by omega⟩}, Finset.card_singleton _, fun w hw ↦ ?_⟩
      rw [Finset.mem_singleton.mp hw]; exact ⟨f, rfl⟩
    · exact Or.inl hK
  | succ k ih =>
    intro M' hM' R'
    have hRam : (⊤ : SimpleGraph (Fin M')).IsOrderedRamsey₂ G (⊤ : SimpleGraph (Fin n)) :=
      orderedRamseyNumber₂_le_iff.mp (by omega)
    rcases isOrderedRamsey₂_top_iff_compl.mp hRam R' with ⟨⟨f₀⟩⟩ | hK
    · let v₁ : Fin M' := f₀ ⟨m - 1, by omega⟩
      let M'' := N + k; let eM : Fin (M'' + 1) ≃o Fin M' := Fin.castOrderIso (by omega)
      let v₁' : Fin (M'' + 1) := eM.symm v₁
      let ι : Fin M'' → Fin M' := fun x ↦ eM (v₁'.succAbove x)
      have hι_mono : StrictMono ι := fun _ _ hxy ↦ eM.strictMono (Fin.strictMono_succAbove v₁' hxy)
      have hι_ne : ∀ x : Fin M'', ι x ≠ v₁ := fun x hEq ↦
        Fin.succAbove_ne v₁' x (eM.injective (by simpa [ι, v₁'] using hEq))
      rcases ih M'' rfl (R'.comap ι) with ⟨⟨g⟩⟩ | ⟨W', hW'card, hW'⟩
      · refine Or.inl ⟨OrderedCopy.ofStrictMono (fun i ↦ ι (g i))
          (fun _ _ h ↦ hι_mono (g.strictMono h)) fun {i j} hij ↦ ?_⟩
        exact ⟨hι_mono.injective.ne (g.map_adj hij).1, (g.map_adj hij).2⟩
      · refine Or.inr ⟨insert v₁ (W'.image ι), ?_, fun w hw ↦ ?_⟩
        · have hv₁_not : v₁ ∉ W'.image ι := by
            rintro hmem; obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hmem; exact hι_ne x hx
          rw [Finset.card_insert_of_notMem hv₁_not,
            Finset.card_image_of_injective W' hι_mono.injective, hW'card]
        · rcases Finset.mem_insert.mp hw with rfl | hw'
          · exact ⟨f₀, rfl⟩
          · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hw'; obtain ⟨fx, hfx⟩ := hW' x hx
            refine ⟨(OrderedCopy.ofStrictMono ι hι_mono fun hadj ↦ hadj).comp fx, ?_⟩
            rw [OrderedCopy.comp_apply, hfx]; rfl
    · exact Or.inl hK

private lemma exists_isNClique_compl_of_right_in_deg_lt {M d k : ℕ} {R : SimpleGraph (Fin M)}
    [DecidableRel R.Adj] {W : Finset (Fin M)}
    (hdeg : ∀ w ∈ W, #(W.filter (fun u ↦ w < u ∧ R.Adj w u)) < d) :
    ∀ S ⊆ W, d * k + 1 ≤ #S → ∃ T ⊆ S, Rᶜ.IsNClique (k + 1) T := by
  induction k with
  | zero =>
    intro S _ hS; obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < #S)
    exact ⟨{w}, Finset.singleton_subset_iff.mpr hw, by simp⟩
  | succ k ih =>
    intro S hSW hS
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    let w := S.min' hSne; have hwS : w ∈ S := Finset.min'_mem S hSne
    let L := W.filter (fun u ↦ w < u ∧ R.Adj w u); have hdw : #L < d := hdeg w (hSW hwS)
    let S' := (S.erase w) \ L
    have hS'sub : S' ⊆ S := (Finset.sdiff_subset).trans (Finset.erase_subset w S)
    have hS'card : d * k + 1 ≤ #S' := by
      have := Finset.card_erase_of_mem hwS; have := Finset.card_sdiff_add_card_inter (S.erase w) L
      have : #(S.erase w ∩ L) ≤ #L := Finset.card_le_card Finset.inter_subset_right
      have : d * (k + 1) = d * k + d := by ring
      dsimp only [S']; omega
    obtain ⟨T', hT'S', hT'cl⟩ := ih S' (hS'sub.trans hSW) hS'card
    have hadj : ∀ u ∈ T', Rᶜ.Adj w u := fun u hu ↦ by
      have hu' := Finset.mem_sdiff.mp (hT'S' hu); have hne : u ≠ w := (Finset.mem_erase.mp hu'.1).1
      have hlt : w < u :=
        lt_of_le_of_ne (Finset.min'_le S u (Finset.mem_of_mem_erase hu'.1)) hne.symm
      exact ⟨hne.symm, fun hadjR ↦
        hu'.2 (Finset.mem_filter.mpr ⟨hSW (Finset.mem_of_mem_erase hu'.1), hlt, hadjR⟩)⟩
    exact ⟨insert w T', Finset.insert_subset hwS (hT'S'.trans hS'sub), hT'cl.insert hadj⟩

private lemma exists_isNClique_compl_of_left_in_deg_lt {M d k : ℕ} {R : SimpleGraph (Fin M)}
    [DecidableRel R.Adj] {W : Finset (Fin M)}
    (hdeg : ∀ w ∈ W, #(W.filter (fun u ↦ u < w ∧ R.Adj u w)) < d)
    (hk : d * k + 1 ≤ #W) : ∃ T ⊆ W, Rᶜ.IsNClique (k + 1) T := by
  let W' := W.image Fin.rev
  have hdeg' : ∀ w' ∈ W',
      #(W'.filter (fun u' ↦ w' < u' ∧ (reverseOrderedGraph R).Adj w' u')) < d := by
    intro w' hw'; obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hw'
    have himg : W'.filter (fun u' ↦ w.rev < u' ∧ (reverseOrderedGraph R).Adj w.rev u') =
        (W.filter (fun u ↦ u < w ∧ R.Adj u w)).image Fin.rev := by
      ext u'; simp only [W', Finset.mem_filter, Finset.mem_image, reverseOrderedGraph_adj]
      constructor
      · rintro ⟨⟨u, hu, rfl⟩, hlt, hadj⟩
        rw [Fin.rev_rev, Fin.rev_rev] at hadj
        exact ⟨u, ⟨hu, Fin.rev_lt_rev.mp hlt, hadj.symm⟩, rfl⟩
      · rintro ⟨u, ⟨hu, hlt, hadj⟩, rfl⟩
        exact ⟨⟨u, hu, rfl⟩, Fin.rev_lt_rev.mpr hlt, by simpa using hadj.symm⟩
    rw [himg, Finset.card_image_of_injective _ Fin.rev_injective]; exact hdeg w hw
  have hW'card : d * k + 1 ≤ #W' := by rwa [Finset.card_image_of_injective _ Fin.rev_injective]
  obtain ⟨T', hT'sub, hT'cl⟩ := exists_isNClique_compl_of_right_in_deg_lt
    (R := reverseOrderedGraph R) hdeg' W' Finset.Subset.rfl hW'card
  refine ⟨T'.image Fin.rev, fun x hx ↦ ?_, fun x hx y hy hne ↦ ?_, ?_⟩
  · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨w, hw, hyw⟩ := Finset.mem_image.mp (hT'sub hy); simpa [← hyw] using hw
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
    have hadj := hT'cl.isClique ha hb (fun hEq ↦ hne (congrArg Fin.rev hEq))
    rw [← reverseOrderedGraph_compl] at hadj; exact (reverseOrderedGraph_adj _).mp hadj
  · rw [Finset.card_image_of_injective _ Fin.rev_injective, hT'cl.card_eq]

private lemma isOrderedContained_top_of_isNClique {M n : ℕ} {R : SimpleGraph (Fin M)}
    {T : Finset (Fin M)} (hT : Rᶜ.IsNClique n T) : (⊤ : SimpleGraph (Fin n)) ⊑ₒ Rᶜ := by
  let e := T.orderEmbOfFin hT.card_eq
  refine ⟨OrderedCopy.ofStrictMono e e.strictMono fun {i j} hij ↦ ?_⟩
  exact hT.isClique (Finset.orderEmbOfFin_mem T hT.card_eq i)
    (Finset.orderEmbOfFin_mem T hT.card_eq j) (e.injective.ne hij)

private lemma exists_finset_isRightmost_orderedJoin_star {m n d M : ℕ} {G : SimpleGraph (Fin m)}
    (hG : IsOrderedRamseyGoodAt n G) (hM : M = (m + d - 2) * (n - 1) + 1) (hd : 1 ≤ d)
    (R : SimpleGraph (Fin M)) :
    (⊤ : SimpleGraph (Fin n)) ⊑ₒ Rᶜ ∨
      ∃ W : Finset (Fin M), (d - 1) * (n - 1) + 1 ≤ #W ∧
        ∀ w ∈ W, ∃ f : OrderedCopy G R,
          f ⟨m - 1, by have := Fin.pos_iff_nonempty.mpr hG.connected.nonempty; omega⟩ = w := by
  have hm : 1 ≤ m := Fin.pos_iff_nonempty.mpr hG.connected.nonempty
  have hOR : orderedRamseyNumber₂ G (⊤ : SimpleGraph (Fin n)) = (m - 1) * (n - 1) + 1 := by
    simpa [Nat.card_fin] using hG.2.2
  have hNM : orderedRamseyNumber₂ G (⊤ : SimpleGraph (Fin n)) ≤ M := by
    rw [hOR, hM]; exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) 1
  rcases exists_finset_isRightmost_orderedCopy hm hNM R with hK | ⟨W, hWcard, hW⟩
  · exact Or.inl hK
  · refine Or.inr ⟨W, ?_, hW⟩
    rw [hWcard, hOR, hM, show m + d - 2 = (m - 1) + (d - 1) by omega, Nat.add_mul]; omega

private lemma orderedJoin_orderedStarGraph_one_one {m : ℕ} (hm : 1 ≤ m)
    (G : SimpleGraph (Fin m)) :
    (orderedJoin G (orderedStarGraph 1 1)).map
        (Fin.castOrderIso (by omega : m + (1 + 1 - 1) - 1 = m)).toEquiv = G := by
  ext u v; rw [map_castOrderIso_adj, orderedJoin_adj]
  simp only [orderedStarGraph_one_one, bot_adj, exists_false, or_false]
  exact ⟨fun ⟨_, _, _, _, hadj⟩ ↦ hadj, fun hadj ↦ ⟨hm, le_rfl, u.isLt, v.isLt, hadj⟩⟩

/-- Expansion theorem (right join with `S_{1, r}^<`): if `G` is `n`-good and `1 ≤ r`, then
`orderedJoin G (orderedStarGraph 1 r)` is `n`-good. -/
theorem IsOrderedRamseyGoodAt.orderedJoin_orderedStarGraph_one_right {m n r : ℕ}
    {G : SimpleGraph (Fin m)} (hG : IsOrderedRamseyGoodAt n G) (hr : 1 ≤ r) :
    IsOrderedRamseyGoodAt n (orderedJoin G (orderedStarGraph 1 r)) := by
  classical
  have hm : 1 ≤ m := Fin.pos_iff_nonempty.mpr hG.connected.nonempty; have hn : 1 ≤ n := hG.one_le
  rw [isOrderedRamseyGoodAt_iff_orderedRamseyNumber₂_le hn]
  refine ⟨connected_orderedJoin hG.connected (connected_orderedStarGraph le_rfl hr), ?_⟩
  rw [orderedRamseyNumber₂_le_iff, isOrderedRamsey₂_top_iff_compl]
  intro R; rw [or_iff_not_imp_left]; intro hfree
  rcases exists_finset_isRightmost_orderedJoin_star hG
      (by rw [Nat.card_fin, show m + (1 + r - 1) - 1 - 1 = m + r - 2 by omega] :
        (Nat.card (Fin (m + (1 + r - 1) - 1)) - 1) * (n - 1) + 1 = (m + r - 2) * (n - 1) + 1)
      hr R with hK | ⟨W, hW', hW⟩
  · exact hK
  · have hdeg : ∀ w ∈ W, #(W.filter (fun u ↦ w < u ∧ R.Adj w u)) < r - 1 := by
      intro w hw; by_contra hge; push Not at hge
      have hcardR : r - 1 ≤ #(R.rightNeighborFinset w) := hge.trans (Finset.card_le_card fun u hu ↦
        (R.mem_rightNeighborFinset).mpr ⟨(Finset.mem_filter.mp hu).2.2,
          (Finset.mem_filter.mp hu).2.1⟩)
      obtain ⟨f, hfw⟩ := hW w hw; let eR := (R.rightNeighborFinset w).orderEmbOfFin rfl
      let g : Fin (m + (1 + r - 1) - 1) →
          Fin ((Nat.card (Fin (m + (1 + r - 1) - 1)) - 1) * (n - 1) + 1) :=
        fun x ↦ if hx : x.1 < m then f ⟨x.1, hx⟩ else eR ⟨x.1 - m, by have := x.isLt; omega⟩
      have hg_mono : StrictMono g := fun x y hxy ↦ by
        dsimp only [g]; by_cases hx : x.1 < m <;> by_cases hy : y.1 < m
        · simp only [hx, hy, ↓reduceDIte]; exact f.strictMono hxy
        · simp only [hx, hy, ↓reduceDIte]
          have hfx : f ⟨x.1, hx⟩ ≤ w := hfw ▸ f.monotone
            (show (⟨x.1, hx⟩ : Fin m) ≤ ⟨m - 1, by omega⟩ from by change x.1 ≤ m - 1; omega)
          exact hfx.trans_lt (R.mem_rightNeighborFinset.mp (Finset.orderEmbOfFin_mem
            (R.rightNeighborFinset w) rfl ⟨y.1 - m, by have := y.isLt; omega⟩)).2
        · exact absurd ((Fin.lt_def.mp hxy).trans hy) hx
        · simp only [hx, hy, ↓reduceDIte]
          exact eR.strictMono (Fin.lt_def.mpr (by dsimp; have := Fin.lt_def.mp hxy; omega))
      refine hfree ⟨OrderedCopy.ofStrictMono g hg_mono fun {a b} hab ↦ ?_⟩
      rcases (orderedJoin_adj _ _).mp hab with ⟨_, _, ⟨ha, hb, hGadj⟩ | ⟨ha, hb, hSadj⟩⟩
      · simpa only [g, ha, hb, ↓reduceDIte] using f.map_adj hGadj
      · have hS' := (orderedStarGraph_adj 1 r).mp hSadj
        have hne : a.1 ≠ b.1 := fun h ↦ hS'.2.2.1 (Fin.ext (by simp [h]))
        rcases hS'.2.2.2 with h0 | h0 <;> dsimp at h0
        · have ha_lt : a.1 < m := by omega
          simp only [g, ha_lt, show ¬ b.1 < m by omega, ↓reduceDIte]
          rw [show (⟨a.1, ha_lt⟩ : Fin m) = ⟨m - 1, by omega⟩ from Fin.ext (by simp; omega), hfw]
          exact (R.mem_rightNeighborFinset.mp (Finset.orderEmbOfFin_mem
            (R.rightNeighborFinset w) rfl ⟨b.1 - m, by have := b.isLt; omega⟩)).1
        · have hb_lt : b.1 < m := by omega
          simp only [g, show ¬ a.1 < m by omega, hb_lt, ↓reduceDIte]
          rw [show (⟨b.1, hb_lt⟩ : Fin m) = ⟨m - 1, by omega⟩ from Fin.ext (by simp; omega), hfw]
          exact (R.mem_rightNeighborFinset.mp (Finset.orderEmbOfFin_mem
            (R.rightNeighborFinset w) rfl ⟨a.1 - m, by have := a.isLt; omega⟩)).1.symm
    obtain ⟨T, _, hTcl⟩ := exists_isNClique_compl_of_right_in_deg_lt hdeg W Finset.Subset.rfl hW'
    rw [show n - 1 + 1 = n by omega] at hTcl
    exact isOrderedContained_top_of_isNClique hTcl

/-- Expansion theorem (right join with `S_{l, 1}^<`): if `G` is `n`-good and `1 ≤ l`, then
`orderedJoin G (orderedStarGraph l 1)` is `n`-good. -/
theorem IsOrderedRamseyGoodAt.orderedJoin_orderedStarGraph_left_one {m n l : ℕ}
    {G : SimpleGraph (Fin m)} (hG : IsOrderedRamseyGoodAt n G) (hl : 1 ≤ l) :
    IsOrderedRamseyGoodAt n (orderedJoin G (orderedStarGraph l 1)) := by
  classical
  have hm : 1 ≤ m := Fin.pos_iff_nonempty.mpr hG.connected.nonempty; have hn : 1 ≤ n := hG.one_le
  rcases eq_or_lt_of_le hl with rfl | hl2
  · rw [← isOrderedRamseyGoodAt_map_orderIso_iff
        (Fin.castOrderIso (by omega : m + (1 + 1 - 1) - 1 = m)),
      orderedJoin_orderedStarGraph_one_one hm G]
    exact hG
  rw [isOrderedRamseyGoodAt_iff_orderedRamseyNumber₂_le hn]
  refine ⟨connected_orderedJoin hG.connected (connected_orderedStarGraph hl le_rfl), ?_⟩
  rw [orderedRamseyNumber₂_le_iff, isOrderedRamsey₂_top_iff_compl]
  intro R; rw [or_iff_not_imp_left]; intro hfree
  rcases exists_finset_isRightmost_orderedJoin_star hG
      (by rw [Nat.card_fin, show m + (l + 1 - 1) - 1 - 1 = m + l - 2 by omega] :
        (Nat.card (Fin (m + (l + 1 - 1) - 1)) - 1) * (n - 1) + 1 = (m + l - 2) * (n - 1) + 1)
      hl R with hK | ⟨W, hW', hW⟩
  · exact hK
  · have hdeg : ∀ w ∈ W, #(W.filter (fun u ↦ u < w ∧ R.Adj u w)) < l - 1 := by
      intro w hw; by_contra hge; push Not at hge
      let L := W.filter (fun u ↦ u < w ∧ R.Adj u w)
      have hLcard : l - 1 ≤ #L := by simpa [L] using hge
      let eL := L.orderEmbOfFin rfl; let u₀ := eL ⟨0, by omega⟩
      obtain ⟨f, hfu₀⟩ :=
        hW u₀ (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem L rfl ⟨0, by omega⟩)).1
      let g : Fin (m + (l + 1 - 1) - 1) →
          Fin ((Nat.card (Fin (m + (l + 1 - 1) - 1)) - 1) * (n - 1) + 1) :=
        fun x ↦ if hx : x.1 < m then f ⟨x.1, hx⟩
          else if hx' : x.1 < m + l - 2 then eL ⟨x.1 - (m - 1), by omega⟩ else w
      have hg_mono : StrictMono g := fun x y hxy ↦ by
        dsimp only [g]; by_cases hx : x.1 < m <;> by_cases hy : y.1 < m
        · simp only [hx, hy, ↓reduceDIte]; exact f.strictMono hxy
        · have hfx : f ⟨x.1, hx⟩ ≤ u₀ := hfu₀ ▸ f.monotone
            (show (⟨x.1, hx⟩ : Fin m) ≤ ⟨m - 1, by omega⟩ from by change x.1 ≤ m - 1; omega)
          rcases (by have := y.isLt; omega : y.1 < m + l - 2 ∨ y.1 = m + l - 2) with hy1 | hy2
          · simp only [hx, hy, hy1, ↓reduceDIte]
            exact hfx.trans_lt (eL.strictMono (Fin.lt_def.mpr (by dsimp; omega)))
          · simp only [hx, hy, show ¬ y.1 < m + l - 2 by omega, ↓reduceDIte]
            exact hfx.trans_lt (Finset.mem_filter.mp
              (Finset.orderEmbOfFin_mem L rfl ⟨0, by omega⟩)).2.1
        · exact absurd ((Fin.lt_def.mp hxy).trans hy) hx
        · by_cases hx1 : x.1 < m + l - 2 <;> by_cases hy1 : y.1 < m + l - 2
          · simp only [hx, hy, hx1, hy1, ↓reduceDIte]
            exact eL.strictMono (Fin.lt_def.mpr (by dsimp; have := Fin.lt_def.mp hxy; omega))
          · simp only [hx, hy, hx1, hy1, ↓reduceDIte]
            exact (Finset.mem_filter.mp
              (Finset.orderEmbOfFin_mem L rfl ⟨x.1 - (m - 1), by omega⟩)).2.1
          · have := y.isLt; have := Fin.lt_def.mp hxy; omega
          · have := x.isLt; have := y.isLt; have := Fin.lt_def.mp hxy; omega
      have hgw : ∀ z : Fin (m + (l + 1 - 1) - 1), z.1 = m + l - 2 → g z = w := fun z _ ↦ by
        simp only [g, show ¬ z.1 < m by omega, show ¬ z.1 < m + l - 2 by omega, ↓reduceDIte]
      have hg_nbr : ∀ z : Fin (m + (l + 1 - 1) - 1), m - 1 ≤ z.1 → z.1 < m + l - 2 →
          R.Adj (g z) w := fun z _ hz2 ↦ by
        by_cases hzm : z.1 < m
        · simp only [g, hzm, ↓reduceDIte]
          rw [show (⟨z.1, hzm⟩ : Fin m) = ⟨m - 1, by omega⟩ from Fin.ext (by simp; omega), hfu₀]
          exact (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem L rfl ⟨0, by omega⟩)).2.2
        · simp only [g, hzm, hz2, ↓reduceDIte]
          exact (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem L rfl
            ⟨z.1 - (m - 1), by omega⟩)).2.2
      refine hfree ⟨OrderedCopy.ofStrictMono g hg_mono fun {a b} hab ↦ ?_⟩
      rcases (orderedJoin_adj _ _).mp hab with ⟨_, _, ⟨ha, hb, hGadj⟩ | ⟨ha, hb, hSadj⟩⟩
      · simpa only [g, ha, hb, ↓reduceDIte] using f.map_adj hGadj
      · have hS' := (orderedStarGraph_adj l 1).mp hSadj
        have hne : a.1 ≠ b.1 := fun h ↦ hS'.2.2.1 (Fin.ext (by simp [h]))
        rcases hS'.2.2.2 with h0 | h0 <;> dsimp at h0
        · rw [hgw a (by omega)]; exact (hg_nbr b hb (by have := b.isLt; omega)).symm
        · rw [hgw b (by omega)]; exact hg_nbr a ha (by have := a.isLt; omega)
    obtain ⟨T, _, hTcl⟩ := exists_isNClique_compl_of_left_in_deg_lt hdeg hW'
    rw [show n - 1 + 1 = n by omega] at hTcl
    exact isOrderedContained_top_of_isNClique hTcl

private lemma orderedRamseyGoodAt_left_join_of_right {m n k k' : ℕ}
    {G : SimpleGraph (Fin m)} {S : SimpleGraph (Fin k)} {S' : SimpleGraph (Fin k')}
    (hk : 1 ≤ k) (hkk' : k = k')
    (hrev : (reverseOrderedGraph S).map (Fin.castOrderIso hkk').toEquiv = S')
    (hG : IsOrderedRamseyGoodAt n G)
    (hR : IsOrderedRamseyGoodAt n (orderedJoin (reverseOrderedGraph G) S')) :
    IsOrderedRamseyGoodAt n (orderedJoin S G) := by
  have hm : 1 ≤ m := Fin.pos_iff_nonempty.mpr hG.connected.nonempty
  have hEq : (reverseOrderedGraph (orderedJoin S G)).map
      (Fin.castOrderIso (by omega : k + m - 1 = m + k' - 1)).toEquiv =
      orderedJoin (reverseOrderedGraph G) S' := by
    rw [← map_castOrderIso_comp (by omega : k + m - 1 = m + k - 1)
        (by omega : m + k - 1 = m + k' - 1),
      reverseOrderedGraph_orderedJoin hk hm, orderedJoin_map_right hm hkk', hrev]
  rw [← isOrderedRamseyGoodAt_reverseOrderedGraph_iff,
    ← isOrderedRamseyGoodAt_map_orderIso_iff
      (Fin.castOrderIso (by omega : k + m - 1 = m + k' - 1)), hEq]
  exact hR

/-- Expansion theorem (left join with `S_{l, 1}^<`): if `G` is `n`-good and `1 ≤ l`, then
`orderedJoin (orderedStarGraph l 1) G` is `n`-good. -/
theorem IsOrderedRamseyGoodAt.orderedStarGraph_left_one_orderedJoin {m n l : ℕ}
    {G : SimpleGraph (Fin m)} (hG : IsOrderedRamseyGoodAt n G) (hl : 1 ≤ l) :
    IsOrderedRamseyGoodAt n (orderedJoin (orderedStarGraph l 1) G) :=
  orderedRamseyGoodAt_left_join_of_right (by omega) (by omega)
    (reverseOrderedGraph_orderedStarGraph hl le_rfl) hG
    ((isOrderedRamseyGoodAt_reverseOrderedGraph_iff.mpr hG).orderedJoin_orderedStarGraph_one_right
      hl)

/-- Expansion theorem (left join with `S_{1, r}^<`): if `G` is `n`-good and `1 ≤ r`, then
`orderedJoin (orderedStarGraph 1 r) G` is `n`-good. -/
theorem IsOrderedRamseyGoodAt.orderedStarGraph_one_right_orderedJoin {m n r : ℕ}
    {G : SimpleGraph (Fin m)} (hG : IsOrderedRamseyGoodAt n G) (hr : 1 ≤ r) :
    IsOrderedRamseyGoodAt n (orderedJoin (orderedStarGraph 1 r) G) :=
  orderedRamseyGoodAt_left_join_of_right (by omega) (by omega)
    (reverseOrderedGraph_orderedStarGraph le_rfl hr) hG
    ((isOrderedRamseyGoodAt_reverseOrderedGraph_iff.mpr hG).orderedJoin_orderedStarGraph_left_one
      hr)

/-- Expansion theorem: if `G` is `n`-good and `1 ≤ l`, `1 ≤ r`, then `G + S_{1, r}^<`,
`G + S_{l, 1}^<`, `S_{l, 1}^< + G`, and `S_{1, r}^< + G` are all `n`-good. -/
theorem IsOrderedRamseyGoodAt.orderedJoin_orderedStarGraph_expansion {m n l r : ℕ}
    {G : SimpleGraph (Fin m)} (hG : IsOrderedRamseyGoodAt n G) (hl : 1 ≤ l) (hr : 1 ≤ r) :
    IsOrderedRamseyGoodAt n (orderedJoin G (orderedStarGraph 1 r)) ∧
      IsOrderedRamseyGoodAt n (orderedJoin G (orderedStarGraph l 1)) ∧
      IsOrderedRamseyGoodAt n (orderedJoin (orderedStarGraph l 1) G) ∧
      IsOrderedRamseyGoodAt n (orderedJoin (orderedStarGraph 1 r) G) :=
  ⟨hG.orderedJoin_orderedStarGraph_one_right hr, hG.orderedJoin_orderedStarGraph_left_one hl,
    hG.orderedStarGraph_left_one_orderedJoin hl, hG.orderedStarGraph_one_right_orderedJoin hr⟩

end ExpansionTheorem

/-! ### 5. Monotone caterpillar graphs and corollaries -/

section MonotoneCaterpillars

/-- Iterated ordered join of a list of ordered star graphs `S_{l_i, r_i}^<`. -/
def orderedStarJoinList : List (ℕ × ℕ) → Σ m, SimpleGraph (Fin m)
  | [] => ⟨0, ⊥⟩
  | [(l, r)] => ⟨l + r - 1, orderedStarGraph l r⟩
  | (l, r) :: p :: rest =>
    let ih := orderedStarJoinList (p :: rest)
    ⟨(l + r - 1) + ih.1 - 1, orderedJoin (orderedStarGraph l r) ih.2⟩

/-- Evaluation of `orderedStarJoinList` on the empty list. -/
@[simp]
theorem orderedStarJoinList_nil : orderedStarJoinList [] = ⟨0, ⊥⟩ := rfl

/-- Evaluation of `orderedStarJoinList` on a singleton list. -/
@[simp]
theorem orderedStarJoinList_singleton (p : ℕ × ℕ) :
    orderedStarJoinList [p] = ⟨p.1 + p.2 - 1, orderedStarGraph p.1 p.2⟩ := rfl

/-- Evaluation of `orderedStarJoinList` on a list of length at least two. -/
@[simp]
theorem orderedStarJoinList_cons_cons (p q : ℕ × ℕ) (rest : List (ℕ × ℕ)) :
    orderedStarJoinList (p :: q :: rest) =
      ⟨(p.1 + p.2 - 1) + (orderedStarJoinList (q :: rest)).1 - 1,
        orderedJoin (orderedStarGraph p.1 p.2) (orderedStarJoinList (q :: rest)).2⟩ := rfl

private lemma one_le_orderedStarJoinList_fst :
    ∀ L : List (ℕ × ℕ), L ≠ [] → (∀ p ∈ L, 1 ≤ p.1 ∧ 1 ≤ p.2) →
      1 ≤ (orderedStarJoinList L).1
  | [], h, _ => absurd rfl h
  | [(l, r)], _, hp => by have := hp (l, r) List.mem_cons_self; dsimp [orderedStarJoinList]; omega
  | (l, r) :: p :: rest, _, hp => by
    have := hp (l, r) List.mem_cons_self
    have := one_le_orderedStarJoinList_fst (p :: rest) (List.cons_ne_nil _ _)
      fun q hq ↦ hp q (List.mem_cons_of_mem _ hq)
    dsimp [orderedStarJoinList]; omega

private lemma orderedStarJoinList_append :
    ∀ L₁ L₂ : List (ℕ × ℕ), L₁ ≠ [] → L₂ ≠ [] →
      (∀ p ∈ L₁, 1 ≤ p.1 ∧ 1 ≤ p.2) → (∀ p ∈ L₂, 1 ≤ p.1 ∧ 1 ≤ p.2) →
      ∃ h : (orderedStarJoinList L₁).1 + (orderedStarJoinList L₂).1 - 1 =
          (orderedStarJoinList (L₁ ++ L₂)).1,
        (orderedJoin (orderedStarJoinList L₁).2 (orderedStarJoinList L₂).2).map
            (Fin.castOrderIso h).toEquiv =
          (orderedStarJoinList (L₁ ++ L₂)).2
  | [], _, h1, _, _, _ => absurd rfl h1
  | [(l, r)], p₂ :: r₂, _, _, _, _ => ⟨rfl, map_castOrderIso_rfl _⟩
  | (l, r) :: p₁ :: t₁, L₂, _, h2, hp₁, hp₂ => by
    have hlr := hp₁ (l, r) List.mem_cons_self; have hm₁ : 1 ≤ l + r - 1 := by omega
    have hp₁' : ∀ q ∈ p₁ :: t₁, 1 ≤ q.1 ∧ 1 ≤ q.2 := fun q hq ↦ hp₁ q (List.mem_cons_of_mem _ hq)
    have hm₂ := one_le_orderedStarJoinList_fst (p₁ :: t₁) (List.cons_ne_nil _ _) hp₁'
    have hm₃ := one_le_orderedStarJoinList_fst L₂ h2 hp₂
    obtain ⟨hih_eq, hih⟩ :=
      orderedStarJoinList_append (p₁ :: t₁) L₂ (List.cons_ne_nil _ _) h2 hp₁' hp₂
    dsimp only [List.cons_append] at hih_eq hih ⊢
    change ∃ h : ((l + r - 1) + (orderedStarJoinList (p₁ :: t₁)).1 - 1) +
        (orderedStarJoinList L₂).1 - 1 =
        (l + r - 1) + (orderedStarJoinList (p₁ :: (t₁ ++ L₂))).1 - 1,
      (orderedJoin (orderedJoin (orderedStarGraph l r) (orderedStarJoinList (p₁ :: t₁)).2)
        (orderedStarJoinList L₂).2).map (Fin.castOrderIso h).toEquiv =
        orderedJoin (orderedStarGraph l r) (orderedStarJoinList (p₁ :: (t₁ ++ L₂))).2
    have hdim : ((l + r - 1) + (orderedStarJoinList (p₁ :: t₁)).1 - 1) +
        (orderedStarJoinList L₂).1 - 1 =
        (l + r - 1) + (orderedStarJoinList (p₁ :: (t₁ ++ L₂))).1 - 1 := by omega
    refine ⟨hdim, ?_⟩
    rw [← map_castOrderIso_comp (by omega : ((l + r - 1) +
        (orderedStarJoinList (p₁ :: t₁)).1 - 1) + (orderedStarJoinList L₂).1 - 1 =
        (l + r - 1) + ((orderedStarJoinList (p₁ :: t₁)).1 + (orderedStarJoinList L₂).1 - 1) - 1)
        (by rw [hih_eq]),
      orderedJoin_assoc hm₁ hm₂ hm₃, orderedJoin_map_right hm₁ hih_eq, hih]

/-- A finite linearly ordered graph `G` is a monotone caterpillar graph if it is order-preservingly
isomorphic to an iterated ordered join of one-sided ordered star graphs. -/
def IsMonotoneCaterpillar {W : Type*} [LinearOrder W] (G : SimpleGraph W) : Prop :=
  ∃ L : List (ℕ × ℕ), L ≠ [] ∧ (∀ p ∈ L, 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ (p.1 = 1 ∨ p.2 = 1)) ∧
    ∃ e : W ≃o Fin (orderedStarJoinList L).1,
      ∀ u v, G.Adj u v ↔ (orderedStarJoinList L).2.Adj (e u) (e v)

section CaterpillarAPI

variable {W W' : Type*} [LinearOrder W] [LinearOrder W']

/-- Definitional expansion of `IsMonotoneCaterpillar`. -/
theorem isMonotoneCaterpillar_def (G : SimpleGraph W) :
    IsMonotoneCaterpillar G =
      (∃ L : List (ℕ × ℕ), L ≠ [] ∧ (∀ p ∈ L, 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ (p.1 = 1 ∨ p.2 = 1)) ∧
        ∃ e : W ≃o Fin (orderedStarJoinList L).1,
          ∀ u v, G.Adj u v ↔ (orderedStarJoinList L).2.Adj (e u) (e v)) := rfl

/-- Characterization of `IsMonotoneCaterpillar`. -/
theorem isMonotoneCaterpillar_iff {G : SimpleGraph W} :
    IsMonotoneCaterpillar G ↔
      ∃ L : List (ℕ × ℕ), L ≠ [] ∧ (∀ p ∈ L, 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ (p.1 = 1 ∨ p.2 = 1)) ∧
        ∃ e : W ≃o Fin (orderedStarJoinList L).1,
          ∀ u v, G.Adj u v ↔ (orderedStarJoinList L).2.Adj (e u) (e v) := Iff.rfl

/-- Every monotone caterpillar graph has a finite vertex set. -/
theorem IsMonotoneCaterpillar.finite {G : SimpleGraph W} (hG : IsMonotoneCaterpillar G) :
    Finite W :=
  let ⟨_, _, _, e, _⟩ := hG
  Finite.of_equiv _ e.symm.toEquiv

private lemma orderIso_fin_eq_castOrderIso {m k : ℕ} (e : Fin m ≃o Fin k) :
    m = k ∧ ∀ x : Fin m, (e x).1 = x.1 := by
  refine ⟨by simpa using Fintype.card_congr e.toEquiv, fun x ↦ ?_⟩
  have h1 : x.1 ≤ (e x).1 := val_le_of_strictMono_fin e.strictMono x
  have h2 : (e x).1 ≤ (e.symm (e x)).1 := val_le_of_strictMono_fin e.symm.strictMono (e x)
  rw [e.symm_apply_apply] at h2; exact le_antisymm h2 h1

/-- On `Fin m`, `IsMonotoneCaterpillar G` reduces to equality with some `(orderedStarJoinList L).2`
via `Fin.castOrderIso`. -/
theorem isMonotoneCaterpillar_fin_iff {m : ℕ} {G : SimpleGraph (Fin m)} :
    IsMonotoneCaterpillar G ↔
      ∃ L : List (ℕ × ℕ), L ≠ [] ∧ (∀ p ∈ L, 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ (p.1 = 1 ∨ p.2 = 1)) ∧
        ∃ h : m = (orderedStarJoinList L).1,
          G.map (Fin.castOrderIso h).toEquiv = (orderedStarJoinList L).2 := by
  constructor
  · rintro ⟨L, hLne, hL, e, he⟩; obtain ⟨h, hval⟩ := orderIso_fin_eq_castOrderIso e
    refine ⟨L, hLne, hL, h, ?_⟩; ext u v
    rw [map_castOrderIso_adj, he, show e ⟨u.1, by omega⟩ = u from Fin.ext (hval _),
      show e ⟨v.1, by omega⟩ = v from Fin.ext (hval _)]
  · rintro ⟨L, hLne, hL, h, hmap⟩
    refine ⟨L, hLne, hL, Fin.castOrderIso h, fun u v ↦ ?_⟩; rw [← hmap, map_castOrderIso_adj]; rfl

/-- Order-preserving graph isomorphisms preserve `IsMonotoneCaterpillar`. -/
theorem IsMonotoneCaterpillar.of_orderIso {G : SimpleGraph W} {G' : SimpleGraph W'}
    (hG : IsMonotoneCaterpillar G) (e : W ≃o W')
    (he : ∀ u v, G.Adj u v ↔ G'.Adj (e u) (e v)) : IsMonotoneCaterpillar G' := by
  obtain ⟨L, hLne, hL, e₀, he₀⟩ := hG
  refine ⟨L, hLne, hL, e.symm.trans e₀, fun u v ↦ ?_⟩
  simpa [he₀] using (he (e.symm u) (e.symm v)).symm

end CaterpillarAPI

/-- The ordered join of two monotone caterpillars is a monotone caterpillar. -/
theorem IsMonotoneCaterpillar.orderedJoin {m n : ℕ} {G : SimpleGraph (Fin m)}
    {H : SimpleGraph (Fin n)} (hG : IsMonotoneCaterpillar G) (hH : IsMonotoneCaterpillar H) :
    IsMonotoneCaterpillar (orderedJoin G H) := by
  rw [isMonotoneCaterpillar_fin_iff] at hG hH ⊢
  obtain ⟨L₁, hL₁ne, hL₁, h₁, hGmap⟩ := hG; obtain ⟨L₂, hL₂ne, hL₂, h₂, hHmap⟩ := hH
  have hL₁' : ∀ p ∈ L₁, 1 ≤ p.1 ∧ 1 ≤ p.2 := fun p hp ↦ ⟨(hL₁ p hp).1, (hL₁ p hp).2.1⟩
  have hL₂' : ∀ p ∈ L₂, 1 ≤ p.1 ∧ 1 ≤ p.2 := fun p hp ↦ ⟨(hL₂ p hp).1, (hL₂ p hp).2.1⟩
  have hm₁ := one_le_orderedStarJoinList_fst L₁ hL₁ne hL₁'
  have hn : 1 ≤ n := h₂.symm ▸ one_le_orderedStarJoinList_fst L₂ hL₂ne hL₂'
  obtain ⟨hcat_eq, hcat⟩ := orderedStarJoinList_append L₁ L₂ hL₁ne hL₂ne hL₁' hL₂'
  refine ⟨L₁ ++ L₂, List.append_ne_nil_of_left_ne_nil hL₁ne _, ?_,
    (by omega : m + n - 1 = (orderedStarJoinList L₁).1 + (orderedStarJoinList L₂).1 - 1).trans
      hcat_eq, ?_⟩
  · intro p hp; rcases List.mem_append.mp hp with hp₁ | hp₂; exacts [hL₁ p hp₁, hL₂ p hp₂]
  · rw [← map_castOrderIso_comp (by omega : m + n - 1 = (orderedStarJoinList L₁).1 + n - 1)
        ((by omega : (orderedStarJoinList L₁).1 + n - 1 =
          (orderedStarJoinList L₁).1 + (orderedStarJoinList L₂).1 - 1).trans hcat_eq),
      orderedJoin_map_left h₁ hn, hGmap,
      ← map_castOrderIso_comp (by omega : (orderedStarJoinList L₁).1 + n - 1 =
        (orderedStarJoinList L₁).1 + (orderedStarJoinList L₂).1 - 1) hcat_eq,
      orderedJoin_map_right hm₁ h₂, hHmap, hcat]

private lemma reverseOrderedGraph_map_castOrderIso {a b : ℕ} (h : a = b)
    (G : SimpleGraph (Fin a)) :
    (reverseOrderedGraph G).map (Fin.castOrderIso h).toEquiv =
      reverseOrderedGraph (G.map (Fin.castOrderIso h).toEquiv) := by subst h; ext u v; simp

private lemma reverseOrderedGraph_orderedStarJoinList :
    ∀ L : List (ℕ × ℕ), L ≠ [] →
      (∀ p ∈ L, 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ (p.1 = 1 ∨ p.2 = 1)) →
      ∃ L' : List (ℕ × ℕ), L' ≠ [] ∧ (∀ p ∈ L', 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ (p.1 = 1 ∨ p.2 = 1)) ∧
        ∃ h : (orderedStarJoinList L).1 = (orderedStarJoinList L').1,
          (reverseOrderedGraph (orderedStarJoinList L).2).map (Fin.castOrderIso h).toEquiv =
            (orderedStarJoinList L').2
  | [], h, _ => absurd rfl h
  | [(l, r)], _, hp => by
    have hp0 := hp (l, r) List.mem_cons_self
    refine ⟨[(r, l)], List.cons_ne_nil _ _, fun p hp' ↦ ?_, by dsimp [orderedStarJoinList]; omega,
      reverseOrderedGraph_orderedStarGraph hp0.1 hp0.2.1⟩
    rw [List.mem_singleton.mp hp']; omega
  | (l, r) :: q :: rest, _, hp => by
    have hp0 := hp (l, r) List.mem_cons_self
    have hrest : ∀ p ∈ q :: rest, 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ (p.1 = 1 ∨ p.2 = 1) :=
      fun p hp' ↦ hp p (List.mem_cons_of_mem _ hp')
    obtain ⟨L', hL'ne, hL', hih_eq, hih⟩ :=
      reverseOrderedGraph_orderedStarJoinList (q :: rest) (List.cons_ne_nil _ _) hrest
    have hm₁ : 1 ≤ l + r - 1 := by omega
    have hm₂ := one_le_orderedStarJoinList_fst (q :: rest) (List.cons_ne_nil _ _)
      fun p hp' ↦ ⟨(hrest p hp').1, (hrest p hp').2.1⟩
    have hmL' := one_le_orderedStarJoinList_fst L' hL'ne
      fun p hp' ↦ ⟨(hL' p hp').1, (hL' p hp').2.1⟩
    obtain ⟨hcat_eq, hcat⟩ := orderedStarJoinList_append L' [(r, l)] hL'ne (List.cons_ne_nil _ _)
      (fun p hp' ↦ ⟨(hL' p hp').1, (hL' p hp').2.1⟩) (fun p hp' ↦ by
        rw [List.mem_singleton.mp hp']; exact ⟨hp0.2.1, hp0.1⟩)
    dsimp only [orderedStarJoinList] at hcat_eq
    change ∃ L' : List (ℕ × ℕ), L' ≠ [] ∧ (∀ p ∈ L', 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ (p.1 = 1 ∨ p.2 = 1)) ∧
      ∃ h : (l + r - 1) + (orderedStarJoinList (q :: rest)).1 - 1 = (orderedStarJoinList L').1,
        (reverseOrderedGraph (orderedJoin (orderedStarGraph l r)
          (orderedStarJoinList (q :: rest)).2)).map (Fin.castOrderIso h).toEquiv =
          (orderedStarJoinList L').2
    have hdim : (l + r - 1) + (orderedStarJoinList (q :: rest)).1 - 1 =
        (orderedStarJoinList (L' ++ [(r, l)])).1 := by
      change (orderedStarJoinList L').1 + (r + l - 1) - 1 = _ at hcat_eq; omega
    refine ⟨L' ++ [(r, l)], List.append_ne_nil_of_left_ne_nil hL'ne _, fun p hp' ↦ ?_, hdim, ?_⟩
    · rcases List.mem_append.mp hp' with h1 | h2
      · exact hL' p h1
      · rw [List.mem_singleton.mp h2]; omega
    · have h1 : (l + r - 1) + (orderedStarJoinList (q :: rest)).1 - 1 =
          (orderedStarJoinList (q :: rest)).1 + (l + r - 1) - 1 := by omega
      have h2 : (orderedStarJoinList (q :: rest)).1 + (l + r - 1) - 1 =
          (orderedStarJoinList L').1 + (l + r - 1) - 1 := by omega
      have h3 : (orderedStarJoinList L').1 + (l + r - 1) - 1 =
          (orderedStarJoinList L').1 + (r + l - 1) - 1 := by omega
      rw [← map_castOrderIso_comp h1 ((h2.trans h3).trans hcat_eq),
        reverseOrderedGraph_orderedJoin hm₁ hm₂, ← map_castOrderIso_comp h2 (h3.trans hcat_eq),
        orderedJoin_map_left hih_eq hm₁, hih, ← map_castOrderIso_comp h3 hcat_eq,
        orderedJoin_map_right hmL' (by omega : l + r - 1 = r + l - 1),
        reverseOrderedGraph_orderedStarGraph hp0.1 hp0.2.1]
      exact hcat

/-- Order reversal preserves `IsMonotoneCaterpillar` on `Fin m`. -/
@[simp]
theorem isMonotoneCaterpillar_reverseOrderedGraph_iff {m : ℕ} {G : SimpleGraph (Fin m)} :
    IsMonotoneCaterpillar (reverseOrderedGraph G) ↔ IsMonotoneCaterpillar G := by
  have himp : ∀ F : SimpleGraph (Fin m),
      IsMonotoneCaterpillar F → IsMonotoneCaterpillar (reverseOrderedGraph F) := fun F hF ↦ by
    rw [isMonotoneCaterpillar_fin_iff] at hF ⊢
    obtain ⟨L, hLne, hL, h, hmap⟩ := hF
    obtain ⟨L', hL'ne, hL', h', hrev⟩ := reverseOrderedGraph_orderedStarJoinList L hLne hL
    refine ⟨L', hL'ne, hL', h.trans h', ?_⟩
    rw [← map_castOrderIso_comp h h', reverseOrderedGraph_map_castOrderIso h F, hmap]; exact hrev
  exact ⟨fun h ↦ by simpa using himp (reverseOrderedGraph G) h, himp G⟩

/-- Every monotone caterpillar graph is an ordered tree. -/
theorem IsMonotoneCaterpillar.isTree {W : Type*} [LinearOrder W] {G : SimpleGraph W}
    (hG : IsMonotoneCaterpillar G) : G.IsTree := by
  obtain ⟨L, hLne, hL, e, he⟩ := hG
  have htree : ∀ L' : List (ℕ × ℕ), L' ≠ [] →
      (∀ p ∈ L', 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ (p.1 = 1 ∨ p.2 = 1)) →
      (orderedStarJoinList L').2.IsTree := by
    intro L'; induction L' with
    | nil => intro h; exact absurd rfl h
    | cons p rest ih =>
      intro _ hp; have hp0 := hp p List.mem_cons_self
      cases rest with
      | nil => exact isTree_orderedStarGraph hp0.1 hp0.2.1
      | cons q rest' =>
        exact isTree_orderedJoin (isTree_orderedStarGraph hp0.1 hp0.2.1)
          (ih (List.cons_ne_nil _ _) fun x hx ↦ hp x (List.mem_cons_of_mem _ hx))
  let φ : G ≃g (orderedStarJoinList L).2 := ⟨e.toEquiv, by intro u v; exact (he u v).symm⟩
  exact φ.isTree_iff.mpr (htree L hLne hL)

/-- Every ordered star graph `orderedStarGraph l r` (`1 ≤ l`, `1 ≤ r`) is a monotone caterpillar. -/
theorem isMonotoneCaterpillar_orderedStarGraph {l r : ℕ} (hl : 1 ≤ l) (hr : 1 ≤ r) :
    IsMonotoneCaterpillar (orderedStarGraph l r) := by
  rw [isMonotoneCaterpillar_fin_iff]
  refine ⟨[(l, 1), (1, r)], List.cons_ne_nil _ _, ?_, by dsimp [orderedStarJoinList]; omega, ?_⟩
  · intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> omega
  · exact eq_map_castOrderIso_of_map_eq (by dsimp [orderedStarJoinList]; omega)
      (orderedJoin_orderedStarGraph_left_right_eq hl hr)

/-- Every monotone path `pathGraph m` (`1 ≤ m`) is a monotone caterpillar. -/
theorem isMonotoneCaterpillar_pathGraph {m : ℕ} (hm : 1 ≤ m) :
    IsMonotoneCaterpillar (pathGraph m) := by
  induction m, hm using Nat.le_induction with
  | base =>
    refine (isMonotoneCaterpillar_orderedStarGraph le_rfl le_rfl).of_orderIso (OrderIso.refl _)
      fun u v ↦ ?_
    have : Subsingleton (Fin 1) := inferInstance; simp [Subsingleton.elim u v]
  | succ m hm ih =>
    have hEq : orderedJoin (pathGraph m) (orderedStarGraph 1 2) = pathGraph (m + 1) := by
      ext u v; simp only [orderedJoin_adj, orderedStarGraph_adj, pathGraph_adj]
      constructor
      · rintro ⟨_, _, ⟨_, _, hadj⟩ | ⟨hu, hv, _, _, hne, hcen⟩⟩
        · exact hadj
        · have huv : u.1 ≠ v.1 := fun h ↦ hne (Fin.ext (by simp [h]))
          rcases hcen with h0 | h0 <;> (dsimp at h0; omega)
      · intro huv; refine ⟨hm, by decide, ?_⟩
        by_cases hlt : u.1 < m ∧ v.1 < m
        · exact Or.inl ⟨hlt.1, hlt.2, huv⟩
        · refine Or.inr ⟨by omega, by omega, by decide, by decide,
            fun h ↦ by have := congrArg Fin.val h; simp at this; omega, ?_⟩
          rcases huv with h | h <;> [exact Or.inl (by dsimp; omega); exact Or.inr (by dsimp; omega)]
    exact hEq ▸ ih.orderedJoin (isMonotoneCaterpillar_orderedStarGraph le_rfl (by decide))

private lemma isOrderedRamseyGood_orderedStarGraph_one_one :
    IsOrderedRamseyGood (orderedStarGraph 1 1) := fun n hn ↦ by
  rw [isOrderedRamseyGoodAt_iff_orderedRamseyNumber₂_le hn]
  refine ⟨connected_orderedStarGraph le_rfl le_rfl, ?_⟩
  rw [Nat.card_fin, orderedRamseyNumber₂_le_iff, isOrderedRamsey₂_top_iff_compl]; intro R
  let e : Fin (1 + 1 - 1) ≃o Fin ((1 + 1 - 1 - 1) * (n - 1) + 1) := Fin.castOrderIso (by simp)
  refine Or.inl ⟨OrderedCopy.ofStrictMono e e.strictMono fun {u v} huv ↦ ?_⟩
  rw [orderedStarGraph_one_one] at huv; exact False.elim huv

private lemma isOrderedRamseyGood_orderedStarGraph_one_right {r : ℕ} (hr : 1 ≤ r) :
    IsOrderedRamseyGood (orderedStarGraph 1 r) := fun n hn ↦ by
  have h1 :=
    (isOrderedRamseyGood_orderedStarGraph_one_one n hn).orderedJoin_orderedStarGraph_one_right hr
  have hiso := orderedJoin_orderedStarGraph_left_right_eq (l := 1) (r := r) le_rfl hr
  rwa [← hiso, isOrderedRamseyGoodAt_map_orderIso_iff]

/-- Every monotone caterpillar graph is ordered Ramsey good. -/
theorem IsMonotoneCaterpillar.isOrderedRamseyGood {W : Type*} [LinearOrder W]
    {G : SimpleGraph W} (hG : IsMonotoneCaterpillar G) : IsOrderedRamseyGood G := by
  obtain ⟨L, hLne, hL, e, he⟩ := hG
  have hgood : ∀ L' : List (ℕ × ℕ), L' ≠ [] →
      (∀ p ∈ L', 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ (p.1 = 1 ∨ p.2 = 1)) →
      IsOrderedRamseyGood (orderedStarJoinList L').2 := by
    intro L'; induction L' with
    | nil => intro h; exact absurd rfl h
    | cons p rest ih =>
      intro _ hp; have hp0 := hp p List.mem_cons_self
      have hstar : IsOrderedRamseyGood (orderedStarGraph p.1 p.2) := by
        rcases hp0.2.2 with hp1 | hp2
        · rw [hp1]; exact isOrderedRamseyGood_orderedStarGraph_one_right hp0.2.1
        · rw [hp2, ← isOrderedRamseyGood_reverseOrderedGraph_iff,
            ← isOrderedRamseyGood_map_orderIso_iff
              (Fin.castOrderIso (by omega : p.1 + 1 - 1 = 1 + p.1 - 1)),
            reverseOrderedGraph_orderedStarGraph hp0.1 le_rfl]
          exact isOrderedRamseyGood_orderedStarGraph_one_right hp0.1
      cases rest with
      | nil => exact hstar
      | cons q rest' =>
        have hih := ih (List.cons_ne_nil _ _) fun x hx ↦ hp x (List.mem_cons_of_mem _ hx)
        intro n hn
        rcases hp0.2.2 with hp1 | hp2
        · rw [orderedStarJoinList, hp1]
          exact (hih n hn).orderedStarGraph_one_right_orderedJoin hp0.2.1
        · rw [orderedStarJoinList, hp2]
          exact (hih n hn).orderedStarGraph_left_one_orderedJoin hp0.1
  exact (isOrderedRamseyGood_congr e he).mpr (hgood L hLne hL)

/-- Every ordered star graph `orderedStarGraph l r` (`1 ≤ l`, `1 ≤ r`) is ordered Ramsey good. -/
theorem isOrderedRamseyGood_orderedStarGraph {l r : ℕ} (hl : 1 ≤ l) (hr : 1 ≤ r) :
    IsOrderedRamseyGood (orderedStarGraph l r) :=
  (isMonotoneCaterpillar_orderedStarGraph hl hr).isOrderedRamseyGood

/-- Every monotone path `pathGraph m` (`1 ≤ m`) is ordered Ramsey good. -/
theorem isOrderedRamseyGood_pathGraph {m : ℕ} (hm : 1 ≤ m) :
    IsOrderedRamseyGood (pathGraph m) :=
  (isMonotoneCaterpillar_pathGraph hm).isOrderedRamseyGood

/-- Positive nontrivial witness: `pathGraph 3` is ordered Ramsey good. -/
theorem isOrderedRamseyGood_pathGraph_three : IsOrderedRamseyGood (pathGraph 3) :=
  isOrderedRamseyGood_pathGraph (by decide)

/-- Positive nontrivial witness: `orderedStarGraph 2 2` is ordered Ramsey good. -/
theorem isOrderedRamseyGood_orderedStarGraph_two_two :
    IsOrderedRamseyGood (orderedStarGraph 2 2) :=
  isOrderedRamseyGood_orderedStarGraph (by decide) (by decide)

/-- Negative nontrivial witness: `cycleGraph 3` is not ordered Ramsey good. -/
theorem not_isOrderedRamseyGood_cycleGraph_three : ¬ IsOrderedRamseyGood (cycleGraph 3) :=
  fun h ↦ not_isAcyclic_cycleGraph (by decide) h.isTree.isAcyclic

end MonotoneCaterpillars

end Papers.arxiv_2201_07637
