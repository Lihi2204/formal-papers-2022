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

public import Papers.arxiv_2201_07637.OrderedGoodness

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Finset.Sort

/-!
# Forbidden Ordered Subgraph Characterizations of Monotone Caterpillars

Formalization of the forbidden ordered subgraph characterizations of monotone caterpillar graphs
and the goodness characterization conjecture from Balko and Poljak, *On off-diagonal ordered Ramsey
numbers of nested matchings*, `arXiv:2201.07637` (`main.tex`,
lines 335–368, 391–394, and 725–749), proved under standard Lean axioms:

1. **Forbidden patterns (`forbCatB`, `forbCatC`) and `prop:forbidden_caterpillar`**: a connected
   finite linearly ordered graph is a monotone caterpillar iff it avoids `nestedMatchingGraph 2`,
   `forbCatB`, `forbCatC`, and `⊤ : SimpleGraph (Fin 3)` (for ordered trees, avoiding the first
   three suffices).
2. **Forbidden 4-vertex trees (`forbTreeA1`–`forbTreeC`) and `cor:caterpillar_char`**: an ordered
   tree is a monotone caterpillar iff it avoids the nine forbidden 4-vertex connected ordered trees,
   and a 4-vertex ordered tree fails to be a monotone caterpillar iff it equals one of those nine
   graphs.
3. **Goodness characterization conjecture**:
   `MonotoneCaterpillarGoodnessConjecture` and its universe-polymorphic finite linear-order
   equivalence.

## Main declarations

- **Figure 2 forbidden patterns**: `forbCatB`, `forbCatB_{def,adj}`, `forbCatC`,
  `forbCatC_{def,adj}`.
- **Proposition **: `isMonotoneCaterpillar_iff_orderedFree`,
  `IsTree.isMonotoneCaterpillar_iff_orderedFree`.
- **Figure 3 forbidden 4-vertex trees**: `forbTreeA1`, `forbTreeA1Prime`, `forbTreeA2`,
  `forbTreeA2Prime`, `forbTreeB1`, `forbTreeB2`, `forbTreeB3`, `forbTreeB3Prime`, `forbTreeC` with
  `_def` and `_adj` characterizations.
- **Corollary  & caption theorem**:
  `IsTree.isMonotoneCaterpillar_iff_orderedFree_trees`, `isTree_forbTrees`,
  `forall_fin_four_isTree_not_isMonotoneCaterpillar_iff`, `isMonotoneCaterpillar_pathGraph_four`,
  `not_isMonotoneCaterpillar_forbTreeA1`.
- **Conjecture **: `MonotoneCaterpillarGoodnessConjecture`,
  `monotoneCaterpillarGoodnessConjecture_def`, `monotoneCaterpillarGoodnessConjecture_iff`.

## Source correspondence

Source: `main.tex` (`arXiv:2201.07637`, Subsections 2.2, 2.3, and
4.2):
- Figure  (lines 343–348,
  `img/forbidden_caterpillar_graphs.pdf`): `nestedMatchingGraph 2` (`A`), `forbCatB` (`B`),
  `forbCatC` (`C`), `⊤ : SimpleGraph (Fin 3)` (`D`).
- Proposition  (lines 338–341 and 725–749) and tree remark
  (lines 351–352): `isMonotoneCaterpillar_iff_orderedFree`,
  `IsTree.isMonotoneCaterpillar_iff_orderedFree`.
- Figure  (lines 360–365,
  `img/forbidden_caterpillar_graphs2.pdf`) and Corollary
  (lines 355–358): `forbTreeA1`–`forbTreeC`, `IsTree.isMonotoneCaterpillar_iff_orderedFree_trees`,
  and caption claim (line 363) `isTree_forbTrees`,
  `forall_fin_four_isTree_not_isMonotoneCaterpillar_iff`.
- Conjecture  (lines 391–394):
  `MonotoneCaterpillarGoodnessConjecture` and `monotoneCaterpillarGoodnessConjecture_iff`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset SimpleGraph

namespace Papers.arxiv_2201_07637

/-! ### 1. Forbidden patterns `B` and `C` and Proposition  -/

section ForbiddenPatterns

/-- Forbidden 4-vertex ordered pattern `B` (edges `{0, 2}` and `{1, 3}`). -/
def forbCatB : SimpleGraph (Fin 4) where
  Adj u v := s(u, v) = s(0, 2) ∨ s(u, v) = s(1, 3)
  symm.symm _ _ h := by rw [Sym2.eq_swap]; exact h
  loopless.irrefl u := by fin_cases u <;> decide

/-- Adjacency in `forbCatB` is decidable. -/
instance instDecidableRelForbCatBAdj : DecidableRel forbCatB.Adj := fun u v ↦
  inferInstanceAs (Decidable (s(u, v) = s(0, 2) ∨ s(u, v) = s(1, 3)))

/-- Definitional expansion of `forbCatB`. -/
theorem forbCatB_def :
    forbCatB.Adj = fun u v : Fin 4 ↦ s(u, v) = s(0, 2) ∨ s(u, v) = s(1, 3) := rfl

/-- Adjacency characterization for `forbCatB`. -/
@[simp, grind =]
theorem forbCatB_adj {u v : Fin 4} :
    forbCatB.Adj u v ↔ s(u, v) = s(0, 2) ∨ s(u, v) = s(1, 3) := Iff.rfl

/-- Forbidden 4-vertex ordered pattern `C` (edges `{0, 1}`, `{0, 3}`, and `{2, 3}`). -/
def forbCatC : SimpleGraph (Fin 4) where
  Adj u v := s(u, v) = s(0, 1) ∨ s(u, v) = s(0, 3) ∨ s(u, v) = s(2, 3)
  symm.symm _ _ h := by rw [Sym2.eq_swap]; exact h
  loopless.irrefl u := by fin_cases u <;> decide

/-- Adjacency in `forbCatC` is decidable. -/
instance instDecidableRelForbCatCAdj : DecidableRel forbCatC.Adj := fun u v ↦
  inferInstanceAs (Decidable (s(u, v) = s(0, 1) ∨ s(u, v) = s(0, 3) ∨ s(u, v) = s(2, 3)))

/-- Definitional expansion of `forbCatC`. -/
theorem forbCatC_def :
    forbCatC.Adj = fun u v : Fin 4 ↦
      s(u, v) = s(0, 1) ∨ s(u, v) = s(0, 3) ∨ s(u, v) = s(2, 3) := rfl

/-- Adjacency characterization for `forbCatC`. -/
@[simp, grind =]
theorem forbCatC_adj {u v : Fin 4} :
    forbCatC.Adj u v ↔ s(u, v) = s(0, 1) ∨ s(u, v) = s(0, 3) ∨ s(u, v) = s(2, 3) := Iff.rfl

private lemma strictMono_four_vec {W : Type*} [LinearOrder W] {a b c d : W}
    (hab : a < b) (hbc : b < c) (hcd : c < d) :
    StrictMono (![a, b, c, d] : Fin 4 → W) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    first
    | exact absurd hij (by decide)
    | exact hab
    | exact hbc
    | exact hcd
    | exact hab.trans hbc
    | exact hbc.trans hcd
    | exact (hab.trans hbc).trans hcd

private lemma orderedCopy_forbCatA_of {W : Type*} [LinearOrder W] {G : SimpleGraph W}
    {a b c d : W} (hab : a < b) (hbc : b < c) (hcd : c < d)
    (h03 : G.Adj a d) (h12 : G.Adj b c) :
    nestedMatchingGraph 2 ⊑ₒ G := by
  refine ⟨OrderedCopy.ofStrictMono ![a, b, c, d] (strictMono_four_vec hab hbc hcd) fun {i j} hij ↦
    ?_⟩
  fin_cases i <;> fin_cases j <;> simp only [nestedMatchingGraph_adj] at hij <;>
    first | exact absurd hij (by decide) | exact h03 | exact h03.symm | exact h12 | exact h12.symm

private lemma orderedCopy_forbCatB_of {W : Type*} [LinearOrder W] {G : SimpleGraph W}
    {a b c d : W} (hab : a < b) (hbc : b < c) (hcd : c < d)
    (h02 : G.Adj a c) (h13 : G.Adj b d) :
    forbCatB ⊑ₒ G := by
  refine ⟨OrderedCopy.ofStrictMono ![a, b, c, d] (strictMono_four_vec hab hbc hcd) fun {i j} hij ↦
    ?_⟩
  fin_cases i <;> fin_cases j <;> simp only [forbCatB_adj] at hij <;>
    first | exact absurd hij (by decide) | exact h02 | exact h02.symm | exact h13 | exact h13.symm

private lemma orderedCopy_forbCatC_of {W : Type*} [LinearOrder W] {G : SimpleGraph W}
    {a b c d : W} (hab : a < b) (hbc : b < c) (hcd : c < d)
    (h01 : G.Adj a b) (h03 : G.Adj a d) (h23 : G.Adj c d) :
    forbCatC ⊑ₒ G := by
  refine ⟨OrderedCopy.ofStrictMono ![a, b, c, d] (strictMono_four_vec hab hbc hcd) fun {i j} hij ↦
    ?_⟩
  fin_cases i <;> fin_cases j <;> simp only [forbCatC_adj] at hij <;>
    first
    | exact absurd hij (by decide)
    | exact h01 | exact h01.symm
    | exact h03 | exact h03.symm
    | exact h23 | exact h23.symm

private lemma orderedCopy_top_three_of {W : Type*} [LinearOrder W] {G : SimpleGraph W}
    {a b c : W} (hab : a < b) (hbc : b < c)
    (h01 : G.Adj a b) (h12 : G.Adj b c) (h02 : G.Adj a c) :
    (⊤ : SimpleGraph (Fin 3)) ⊑ₒ G := by
  refine ⟨OrderedCopy.ofStrictMono ![a, b, c] (fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;>
      first | exact absurd hij (by decide) | exact hab | exact hbc | exact hab.trans hbc)
    fun {i j} hij ↦ ?_⟩
  fin_cases i <;> fin_cases j <;>
    first
    | exact absurd hij (by decide)
    | exact h01 | exact h01.symm
    | exact h12 | exact h12.symm
    | exact h02 | exact h02.symm

private lemma orderedFree_orderedStarGraph_of_disjoint_edges {P : SimpleGraph (Fin 4)}
    {l r : ℕ} (_hl : 1 ≤ l) (_hr : 1 ≤ r) (u₁ v₁ u₂ v₂ : Fin 4)
    (h1 : P.Adj u₁ v₁) (h2 : P.Adj u₂ v₂)
    (hd1 : u₁ ≠ u₂) (hd2 : u₁ ≠ v₂) (hd3 : v₁ ≠ u₂) (hd4 : v₁ ≠ v₂) :
    P.OrderedFree (orderedStarGraph l r) := by
  rintro ⟨f⟩
  have e1 := ((orderedStarGraph_adj l r).mp (f.map_adj h1)).2.2.2
  have e2 := ((orderedStarGraph_adj l r).mp (f.map_adj h2)).2.2.2
  rcases e1 with h | h <;> rcases e2 with h' | h'
  · exact hd1 (f.injective (Fin.ext (by omega)))
  · exact hd2 (f.injective (Fin.ext (by omega)))
  · exact hd3 (f.injective (Fin.ext (by omega)))
  · exact hd4 (f.injective (Fin.ext (by omega)))

private lemma orderedFree_orderedJoin_of_adj {P : SimpleGraph (Fin 4)}
    (hP : P.Adj 0 3 ∨ (P.Adj 0 2 ∧ P.Adj 1 3))
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {H₁ : SimpleGraph (Fin m)} {H₂ : SimpleGraph (Fin n)}
    (h₁ : P.OrderedFree H₁) (h₂ : P.OrderedFree H₂) :
    P.OrderedFree (orderedJoin H₁ H₂) := by
  rintro ⟨f⟩
  by_cases hleft : (f 3).1 < m
  · have hlt : ∀ x : Fin 4, (f x).1 < m := fun x ↦
      lt_of_le_of_lt (Fin.le_def.mp (f.monotone (Fin.le_last x))) hleft
    refine h₁ ⟨OrderedCopy.ofStrictMono (fun x ↦ ⟨(f x).1, hlt x⟩)
      (fun x y hxy ↦ f.strictMono hxy) fun {x y} hxy ↦ ?_⟩
    exact (orderedJoin_adj_left hn).mp (f.map_adj hxy)
  · by_cases hright : m - 1 ≤ (f 0).1
    · have hge : ∀ x : Fin 4, m - 1 ≤ (f x).1 := fun x ↦
        hright.trans (Fin.le_def.mp (f.monotone (Fin.zero_le x)))
      refine h₂ ⟨OrderedCopy.ofStrictMono (fun x ↦ ⟨(f x).1 - (m - 1), by
          have := (f x).isLt; omega⟩)
        (fun x y hxy ↦ Fin.lt_def.mpr (by
          dsimp; have h1 := Fin.lt_def.mp (f.strictMono hxy); have h0 := hge x; omega))
        fun {x y} hxy ↦ ?_⟩
      refine (orderedJoin_adj_right (G := H₁) hm).mp ?_
      have hx : (⟨m - 1 + ((f x).1 - (m - 1)), by have := (f x).isLt; omega⟩ :
          Fin (m + n - 1)) = f x := Fin.ext (by dsimp; have := hge x; omega)
      have hy : (⟨m - 1 + ((f y).1 - (m - 1)), by have := (f y).isLt; omega⟩ :
          Fin (m + n - 1)) = f y := Fin.ext (by dsimp; have := hge y; omega)
      rw [hx, hy]; exact f.map_adj hxy
    · have h0 : (f 0).1 < m - 1 := by omega
      have h3 : m ≤ (f 3).1 := by omega
      rcases hP with h03 | ⟨h02, h13⟩
      · rcases ((orderedJoin_adj H₁ H₂).mp (f.map_adj h03)).2.2 with
          ⟨_, hv, _⟩ | ⟨hu, _, _⟩
        · omega
        · omega
      · have h2lt : (f 2).1 < m := by
          rcases ((orderedJoin_adj H₁ H₂).mp (f.map_adj h02)).2.2 with
            ⟨_, hv, _⟩ | ⟨hu, _, _⟩
          · exact hv
          · omega
        have h1ge : m - 1 ≤ (f 1).1 := by
          rcases ((orderedJoin_adj H₁ H₂).mp (f.map_adj h13)).2.2 with
            ⟨_, hv, _⟩ | ⟨hu, _, _⟩
          · omega
          · exact hu
        have h12 : (f 1).1 < (f 2).1 := f.strictMono (by decide : (1 : Fin 4) < 2)
        omega

private lemma orderedFree_fin_four_of_isMonotoneCaterpillar {P : SimpleGraph (Fin 4)}
    (u₁ v₁ u₂ v₂ : Fin 4) (h1 : P.Adj u₁ v₁) (h2 : P.Adj u₂ v₂)
    (hd1 : u₁ ≠ u₂) (hd2 : u₁ ≠ v₂) (hd3 : v₁ ≠ u₂) (hd4 : v₁ ≠ v₂)
    (hP : P.Adj 0 3 ∨ (P.Adj 0 2 ∧ P.Adj 1 3))
    {W : Type*} [LinearOrder W] {G : SimpleGraph W} (hG : IsMonotoneCaterpillar G) :
    P.OrderedFree G := by
  have hfst : ∀ L' : List (ℕ × ℕ), L' ≠ [] →
      (∀ x ∈ L', 1 ≤ x.1 ∧ 1 ≤ x.2 ∧ (x.1 = 1 ∨ x.2 = 1)) →
      1 ≤ (orderedStarJoinList L').1 := by
    intro L'; induction L' with
    | nil => intro h; exact absurd rfl h
    | cons a t iht =>
      intro _ ht
      have ha := ht a List.mem_cons_self
      cases t with
      | nil => simp only [orderedStarJoinList_singleton]; omega
      | cons b t' =>
        have hsub := iht (List.cons_ne_nil _ _) fun z hz ↦ ht z (List.mem_cons_of_mem _ hz)
        simp only [orderedStarJoinList_cons_cons]; omega
  have hlist : ∀ L : List (ℕ × ℕ), L ≠ [] →
      (∀ p ∈ L, 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ (p.1 = 1 ∨ p.2 = 1)) →
      P.OrderedFree (orderedStarJoinList L).2 := by
    intro L; induction L with
    | nil => intro h; exact absurd rfl h
    | cons p rest ih =>
      intro _ hp
      have hp0 := hp p List.mem_cons_self
      cases rest with
      | nil =>
        exact orderedFree_orderedStarGraph_of_disjoint_edges hp0.1 hp0.2.1
          u₁ v₁ u₂ v₂ h1 h2 hd1 hd2 hd3 hd4
      | cons q rest' =>
        have hrest : ∀ x ∈ q :: rest', 1 ≤ x.1 ∧ 1 ≤ x.2 ∧ (x.1 = 1 ∨ x.2 = 1) :=
          fun x hx ↦ hp x (List.mem_cons_of_mem _ hx)
        have hm₁ : 1 ≤ p.1 + p.2 - 1 := by omega
        have hm₂ : 1 ≤ (orderedStarJoinList (q :: rest')).1 :=
          hfst (q :: rest') (List.cons_ne_nil _ _) hrest
        exact orderedFree_orderedJoin_of_adj hP hm₁ hm₂
          (orderedFree_orderedStarGraph_of_disjoint_edges hp0.1 hp0.2.1
            u₁ v₁ u₂ v₂ h1 h2 hd1 hd2 hd3 hd4)
          (ih (List.cons_ne_nil _ _) hrest)
  obtain ⟨L, hLne, hL, e, he⟩ := hG
  intro ⟨f⟩
  refine hlist L hLne hL ⟨OrderedCopy.ofStrictMono (fun i ↦ e (f i))
    (fun _ _ h ↦ e.strictMono (f.strictMono h)) fun h ↦ (he _ _).mp (f.map_adj h)⟩

private lemma orderedJoin_fin_eq {m n N : ℕ} (_hm : 1 ≤ m) (_hn : 1 ≤ n) (hN : N = m + n - 1)
    {G : SimpleGraph (Fin N)} {H₁ : SimpleGraph (Fin m)} {H₂ : SimpleGraph (Fin n)}
    (hadj : ∀ u v : Fin (m + n - 1),
      G.Adj ⟨u.1, by omega⟩ ⟨v.1, by omega⟩ ↔ (orderedJoin H₁ H₂).Adj u v) :
    G.map (Fin.castOrderIso hN).toEquiv = orderedJoin H₁ H₂ := by
  subst hN
  ext u v
  have h1 : (Fin.castOrderIso (rfl : m + n - 1 = m + n - 1)).toEquiv = Equiv.refl _ := by
    ext x; rfl
  rw [h1]
  simpa [SimpleGraph.map_adj] using hadj u v

private lemma isMonotoneCaterpillar_of_orderedFree_fin :
    ∀ N : ℕ, 1 ≤ N → ∀ G : SimpleGraph (Fin N), G.Connected →
      (nestedMatchingGraph 2).OrderedFree G →
      forbCatB.OrderedFree G →
      forbCatC.OrderedFree G →
      (⊤ : SimpleGraph (Fin 3)).OrderedFree G →
      IsMonotoneCaterpillar G := by
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro hN G hconn hA hB hC hD
    rcases eq_or_lt_of_le hN with rfl | hN2
    · have hEq : G = orderedStarGraph 1 1 := by
        ext u v; have : Subsingleton (Fin 1) := inferInstance
        simp [Subsingleton.elim u v, orderedStarGraph_one_one]
      rw [hEq]
      exact isMonotoneCaterpillar_orderedStarGraph le_rfl le_rfl
    · let last : Fin N := ⟨N - 1, by omega⟩
      let zero : Fin N := ⟨0, by omega⟩
      have hne : last ≠ zero := fun h ↦ by
        have := congrArg Fin.val h; dsimp [last, zero] at this; omega
      obtain ⟨w, hw⟩ : ∃ w : Fin N, G.Adj last w := by
        rcases hconn last zero with ⟨p⟩
        have hp : ∀ {x y : Fin N}, G.Walk x y → x ≠ y → ∃ z, G.Adj x z := by
          intro x y q hxy
          cases q with
          | nil => exact absurd rfl hxy
          | cons h _ => exact ⟨_, h⟩
        exact hp p hne
      obtain ⟨v, hv_adj, hv_min⟩ := exists_isLeftmostNeighbor_of_adj hw.symm
      have hv_lt : v < last := lt_of_le_of_ne
        (Fin.le_def.mpr (by change v.1 ≤ N - 1; have := v.isLt; omega))
        (G.ne_of_adj hv_adj)
      have hno_cross : ∀ ⦃y x : Fin N⦄, y < v → v < x → ¬ G.Adj y x := by
        intro y x hy hvx hyx
        rcases lt_trichotomy x last with hx_lt | rfl | hx_gt
        · exact hB (orderedCopy_forbCatB_of hy hvx hx_lt hyx hv_adj)
        · exact absurd (hv_min y hyx) (not_le_of_gt hy)
        · have : x.1 < N := x.isLt; change N - 1 < x.1 at hx_gt; omega
      let H : SimpleGraph (Fin (v.1 + 1)) :=
        { Adj := fun a b ↦ G.Adj ⟨a.1, by omega⟩ ⟨b.1, by omega⟩
          symm.symm := fun _ _ h ↦ h.symm
          loopless.irrefl := fun _ h ↦ G.loopless.irrefl _ h }
      have hH_le : H ⊑ₒ G := ⟨OrderedCopy.ofStrictMono (Fin.castLE (by omega))
        (Fin.strictMono_castLE (by omega)) fun h ↦ h⟩
      have hH_reach : ∀ {a c : Fin N} (p : G.Walk a c) (hc : c = v) (ha : a ≤ v),
          H.Reachable ⟨a.1, Nat.lt_succ_of_le ha⟩ ⟨v.1, Nat.lt_succ_self v.1⟩ := by
        intro a c p
        induction p with
        | nil => intro hc ha; subst hc; exact Reachable.refl _
        | @cons a b _ hab q ihq =>
          intro hc ha
          by_cases hb : b ≤ v
          · exact (SimpleGraph.Adj.reachable (show H.Adj ⟨a.1, Nat.lt_succ_of_le ha⟩
              ⟨b.1, Nat.lt_succ_of_le hb⟩ from hab)).trans (ihq hc hb)
          · have hav : a = v :=
              le_antisymm ha (not_lt.mp fun hlt ↦ hno_cross hlt (not_le.mp hb) hab)
            subst hav; exact Reachable.refl _
      have hH_conn : H.Connected :=
        { preconnected := fun a b ↦
            (hH_reach (hconn ⟨a.1, by omega⟩ v).some rfl
              (by have := a.isLt; exact Nat.le_of_lt_succ this)).trans
              (hH_reach (hconn ⟨b.1, by omega⟩ v).some rfl
                (by have := b.isLt; exact Nat.le_of_lt_succ this)).symm
          nonempty := ⟨⟨0, Nat.succ_pos _⟩⟩ }
      have hH_cat : IsMonotoneCaterpillar H :=
        ih (v.1 + 1) (by change v.1 < N - 1 at hv_lt; omega) (Nat.succ_pos _) H hH_conn
          (fun hc ↦ hA (hc.trans hH_le)) (fun hc ↦ hB (hc.trans hH_le))
          (fun hc ↦ hC (hc.trans hH_le)) (fun hc ↦ hD (hc.trans hH_le))
      have hI_adj : ∀ x : Fin N, v < x → x < last →
          (G.Adj v x ∨ G.Adj x last) ∧ ¬ (G.Adj v x ∧ G.Adj x last) := by
        intro x hvx hxl
        refine ⟨?_, fun ⟨hvx', hxl'⟩ ↦
          hD (orderedCopy_top_three_of hvx hxl hvx' hxl' hv_adj)⟩
        obtain ⟨y, hy⟩ : ∃ y : Fin N, G.Adj x y := by
          rcases hconn x v with ⟨p⟩
          cases p with
          | nil => exact absurd rfl hvx.ne'
          | cons h _ => exact ⟨_, h⟩
        rcases lt_trichotomy y v with hyv | rfl | hvy
        · exact False.elim (hno_cross hyv hvx hy.symm)
        · exact Or.inl hy.symm
        · rcases lt_trichotomy y last with hyl | rfl | hly
          · rcases lt_trichotomy x y with hxy | rfl | hyx
            · exact False.elim (hA (orderedCopy_forbCatA_of hvx hxy hyl hv_adj hy))
            · exact False.elim (G.loopless.irrefl _ hy)
            · exact False.elim (hA (orderedCopy_forbCatA_of hvy hyx hxl hv_adj hy.symm))
          · exact Or.inr hy
          · have : y.1 < N := y.isLt; change N - 1 < y.1 at hly; omega
      have hv_lt_val : v.1 < N - 1 := hv_lt
      by_cases hex : ∃ x₀ : Fin N, v < x₀ ∧ x₀ < last ∧ G.Adj v x₀
      · obtain ⟨x₀, hvx₀, hx₀l, hax₀⟩ := hex
        have hI_left : ∀ x : Fin N, v < x → x < last → G.Adj v x ∧ ¬ G.Adj x last := by
          intro x hvx hxl
          have hna : ¬ G.Adj x last := by
            intro hax
            rcases lt_trichotomy x x₀ with hxx₀ | rfl | hx₀x
            · exact hB (orderedCopy_forbCatB_of hvx hxx₀ hx₀l hax₀ hax)
            · exact (hI_adj x hvx hxl).2 ⟨hax₀, hax⟩
            · exact hC (orderedCopy_forbCatC_of hvx₀ hx₀x hxl hax₀ hv_adj hax)
          exact ⟨(hI_adj x hvx hxl).1.resolve_right hna, hna⟩
        have hdim : N = (v.1 + 1) + (1 + (N - v.1) - 1) - 1 := by omega
        have hmap : G.map (Fin.castOrderIso hdim).toEquiv =
            orderedJoin H (orderedStarGraph 1 (N - v.1)) := by
          refine orderedJoin_fin_eq (Nat.succ_pos _) (by omega) hdim fun x y ↦ ?_
          have hx_ub : x.1 < N := by have := x.isLt; omega
          have hy_ub : y.1 < N := by have := y.isLt; omega
          let x' : Fin N := ⟨x.1, hx_ub⟩
          let y' : Fin N := ⟨y.1, hy_ub⟩
          constructor
          · intro hxy
            by_cases hx : x.1 < v.1 + 1 <;> by_cases hy : y.1 < v.1 + 1
            · exact ⟨Nat.succ_pos _, by omega, Or.inl ⟨hx, hy, hxy⟩⟩
            · have hxle : x' ≤ v := Fin.le_def.mpr (by dsimp [x']; omega)
              have hvy : v < y' := Fin.lt_def.mpr (by dsimp [y']; omega)
              have hxv : x' = v :=
                le_antisymm hxle (not_lt.mp fun hlt ↦ hno_cross hlt hvy hxy)
              have hxv_val : x.1 = v.1 := congrArg Fin.val hxv
              refine ⟨Nat.succ_pos _, by omega, Or.inr ⟨by dsimp; omega, by dsimp; omega,
                le_rfl, by omega, fun hEq ↦ ?_, Or.inl (by dsimp; omega)⟩⟩
              have := congrArg Fin.val hEq; dsimp at this; omega
            · have hyle : y' ≤ v := Fin.le_def.mpr (by dsimp [y']; omega)
              have hvx : v < x' := Fin.lt_def.mpr (by dsimp [x']; omega)
              have hyv : y' = v :=
                le_antisymm hyle (not_lt.mp fun hlt ↦ hno_cross hlt hvx hxy.symm)
              have hyv_val : y.1 = v.1 := congrArg Fin.val hyv
              refine ⟨Nat.succ_pos _, by omega, Or.inr ⟨by dsimp; omega, by dsimp; omega,
                le_rfl, by omega, fun hEq ↦ ?_, Or.inr (by dsimp; omega)⟩⟩
              have := congrArg Fin.val hEq; dsimp at this; omega
            · exfalso
              have hvx : v < x' := Fin.lt_def.mpr (by dsimp [x']; omega)
              have hvy : v < y' := Fin.lt_def.mpr (by dsimp [y']; omega)
              rcases lt_or_gt_of_ne (G.ne_of_adj hxy) with hlt | hlt
              · rcases lt_trichotomy y' last with hyl | hyl | hly
                · exact hA (orderedCopy_forbCatA_of hvx hlt hyl hv_adj hxy)
                · exact (hI_left x' hvx (hyl ▸ hlt)).2 (hyl ▸ hxy)
                · change N - 1 < y'.1 at hly; omega
              · rcases lt_trichotomy x' last with hxl | hxl | hlx
                · exact hA (orderedCopy_forbCatA_of hvy hlt hxl hv_adj hxy.symm)
                · exact (hI_left y' hvy (hxl ▸ hlt)).2 (hxl ▸ hxy.symm)
                · change N - 1 < x'.1 at hlx; omega
          · rintro ⟨_, _, ⟨_, _, hadj⟩ | ⟨hx, hy, hadj⟩⟩
            · exact hadj
            · rw [orderedStarGraph_adj] at hadj
              have hne' : x.1 ≠ y.1 := fun hEq ↦
                hadj.2.2.1 (Fin.ext (by dsimp; omega))
              rcases hadj.2.2.2 with hx0 | hy0
              · dsimp at hx0
                have hxv : x' = v := Fin.ext (by dsimp [x']; omega)
                have hvy : v < y' := Fin.lt_def.mpr (by dsimp [y']; omega)
                change G.Adj x' y'; rw [hxv]
                rcases lt_trichotomy y' last with hyl | hyl | hly
                · exact (hI_left y' hvy hyl).1
                · rw [hyl]; exact hv_adj
                · change N - 1 < y'.1 at hly; omega
              · dsimp at hy0
                have hyv : y' = v := Fin.ext (by dsimp [y']; omega)
                have hvx : v < x' := Fin.lt_def.mpr (by dsimp [x']; omega)
                change G.Adj x' y'; rw [hyv]
                rcases lt_trichotomy x' last with hxl | hxl | hlx
                · exact (hI_left x' hvx hxl).1.symm
                · rw [hxl]; exact hv_adj.symm
                · change N - 1 < x'.1 at hlx; omega
        exact (hH_cat.orderedJoin
          (isMonotoneCaterpillar_orderedStarGraph le_rfl (by omega))).of_orderIso
          (Fin.castOrderIso hdim).symm fun a b ↦ by
            rw [← hmap]; exact (Iso.map (Fin.castOrderIso hdim).toEquiv G).symm.map_adj_iff.symm
      · have hI_right : ∀ x : Fin N, v < x → x < last → ¬ G.Adj v x ∧ G.Adj x last := by
          intro x hvx hxl
          have hna : ¬ G.Adj v x := fun hax ↦ hex ⟨x, hvx, hxl, hax⟩
          exact ⟨hna, (hI_adj x hvx hxl).1.resolve_left hna⟩
        have hdim : N = (v.1 + 1) + ((N - v.1) + 1 - 1) - 1 := by omega
        have hmap : G.map (Fin.castOrderIso hdim).toEquiv =
            orderedJoin H (orderedStarGraph (N - v.1) 1) := by
          refine orderedJoin_fin_eq (Nat.succ_pos _) (by omega) hdim fun x y ↦ ?_
          have hx_ub : x.1 < N := by have := x.isLt; omega
          have hy_ub : y.1 < N := by have := y.isLt; omega
          let x' : Fin N := ⟨x.1, hx_ub⟩
          let y' : Fin N := ⟨y.1, hy_ub⟩
          constructor
          · intro hxy
            by_cases hx : x.1 < v.1 + 1 <;> by_cases hy : y.1 < v.1 + 1
            · exact ⟨Nat.succ_pos _, by omega, Or.inl ⟨hx, hy, hxy⟩⟩
            · have hxle : x' ≤ v := Fin.le_def.mpr (by dsimp [x']; omega)
              have hvy : v < y' := Fin.lt_def.mpr (by dsimp [y']; omega)
              have hxv : x' = v :=
                le_antisymm hxle (not_lt.mp fun hlt ↦ hno_cross hlt hvy hxy)
              have hxv_val : x.1 = v.1 := congrArg Fin.val hxv
              have hyl : y' = last := by
                rcases lt_trichotomy y' last with hyl | hyl | hly
                · exfalso
                  have hxy' : G.Adj x' y' := hxy
                  rw [hxv] at hxy'; exact (hI_right y' hvy hyl).1 hxy'
                · exact hyl
                · change N - 1 < y'.1 at hly; omega
              have hyl_val : y.1 = N - 1 := congrArg Fin.val hyl
              refine ⟨Nat.succ_pos _, by omega, Or.inr ⟨by dsimp; omega, by dsimp; omega,
                by omega, le_rfl, fun hEq ↦ ?_, Or.inr (by dsimp; omega)⟩⟩
              have := congrArg Fin.val hEq; dsimp at this; omega
            · have hyle : y' ≤ v := Fin.le_def.mpr (by dsimp [y']; omega)
              have hvx : v < x' := Fin.lt_def.mpr (by dsimp [x']; omega)
              have hyv : y' = v :=
                le_antisymm hyle (not_lt.mp fun hlt ↦ hno_cross hlt hvx hxy.symm)
              have hyv_val : y.1 = v.1 := congrArg Fin.val hyv
              have hxl : x' = last := by
                rcases lt_trichotomy x' last with hxl | hxl | hlx
                · exfalso
                  have hyx' : G.Adj y' x' := hxy.symm
                  rw [hyv] at hyx'; exact (hI_right x' hvx hxl).1 hyx'
                · exact hxl
                · change N - 1 < x'.1 at hlx; omega
              have hxl_val : x.1 = N - 1 := congrArg Fin.val hxl
              refine ⟨Nat.succ_pos _, by omega, Or.inr ⟨by dsimp; omega, by dsimp; omega,
                by omega, le_rfl, fun hEq ↦ ?_, Or.inl (by dsimp; omega)⟩⟩
              have := congrArg Fin.val hEq; dsimp at this; omega
            · have hvx : v < x' := Fin.lt_def.mpr (by dsimp [x']; omega)
              have hvy : v < y' := Fin.lt_def.mpr (by dsimp [y']; omega)
              rcases lt_or_gt_of_ne (G.ne_of_adj hxy) with hlt | hlt
              · have hyl : y' = last := by
                  rcases lt_trichotomy y' last with hyl | hyl | hly
                  · exact False.elim (hA (orderedCopy_forbCatA_of hvx hlt hyl hv_adj hxy))
                  · exact hyl
                  · change N - 1 < y'.1 at hly; omega
                have hyl_val : y.1 = N - 1 := congrArg Fin.val hyl
                have hx_lt_y : x.1 < y.1 := hlt
                refine ⟨Nat.succ_pos _, by omega, Or.inr ⟨by dsimp; omega, by dsimp; omega,
                  by omega, le_rfl, fun hEq ↦ ?_, Or.inr (by dsimp; omega)⟩⟩
                have := congrArg Fin.val hEq; dsimp at this; omega
              · have hxl : x' = last := by
                  rcases lt_trichotomy x' last with hxl | hxl | hlx
                  · exact False.elim (hA (orderedCopy_forbCatA_of hvy hlt hxl hv_adj hxy.symm))
                  · exact hxl
                  · change N - 1 < x'.1 at hlx; omega
                have hxl_val : x.1 = N - 1 := congrArg Fin.val hxl
                have hy_lt_x : y.1 < x.1 := hlt
                refine ⟨Nat.succ_pos _, by omega, Or.inr ⟨by dsimp; omega, by dsimp; omega,
                  by omega, le_rfl, fun hEq ↦ ?_, Or.inl (by dsimp; omega)⟩⟩
                have := congrArg Fin.val hEq; dsimp at this; omega
          · rintro ⟨_, _, ⟨_, _, hadj⟩ | ⟨hx, hy, hadj⟩⟩
            · exact hadj
            · rw [orderedStarGraph_adj] at hadj
              have hne' : x.1 ≠ y.1 := fun hEq ↦
                hadj.2.2.1 (Fin.ext (by dsimp; omega))
              rcases hadj.2.2.2 with hx0 | hy0
              · dsimp at hx0
                have hxl : x' = last := Fin.ext (by dsimp [x', last]; omega)
                have hyl : y' < last := Fin.lt_def.mpr (by dsimp [y', last]; omega)
                change G.Adj x' y'; rw [hxl]
                rcases lt_trichotomy y' v with hyv | hyl' | hvy
                · change y.1 < v.1 at hyv; dsimp at hy; omega
                · rw [hyl']; exact hv_adj.symm
                · exact (hI_right y' hvy hyl).2.symm
              · dsimp at hy0
                have hyl : y' = last := Fin.ext (by dsimp [y', last]; omega)
                have hxl : x' < last := Fin.lt_def.mpr (by dsimp [x', last]; omega)
                change G.Adj x' y'; rw [hyl]
                rcases lt_trichotomy x' v with hxv | hxl' | hvx
                · change x.1 < v.1 at hxv; dsimp at hx; omega
                · rw [hxl']; exact hv_adj
                · exact (hI_right x' hvx hxl).2
        exact (hH_cat.orderedJoin
          (isMonotoneCaterpillar_orderedStarGraph (by omega) le_rfl)).of_orderIso
          (Fin.castOrderIso hdim).symm fun a b ↦ by
            rw [← hmap]; exact (Iso.map (Fin.castOrderIso hdim).toEquiv G).symm.map_adj_iff.symm

/-- Forbidden ordered subgraph characterization of monotone caterpillars: a connected finite
linearly ordered graph `G` is a monotone
caterpillar iff it avoids `nestedMatchingGraph 2`, `forbCatB`, `forbCatC`, and
`⊤ : SimpleGraph (Fin 3)`. -/
theorem isMonotoneCaterpillar_iff_orderedFree {W : Type*} [Finite W] [LinearOrder W]
    {G : SimpleGraph W} (hG : G.Connected) :
    IsMonotoneCaterpillar G ↔
      (nestedMatchingGraph 2).OrderedFree G ∧ forbCatB.OrderedFree G ∧
        forbCatC.OrderedFree G ∧ (⊤ : SimpleGraph (Fin 3)).OrderedFree G := by
  constructor
  · intro hcat
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact orderedFree_fin_four_of_isMonotoneCaterpillar 0 3 1 2
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (Or.inl (by decide)) hcat
    · exact orderedFree_fin_four_of_isMonotoneCaterpillar 0 2 1 3
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (Or.inr ⟨by decide, by decide⟩) hcat
    · exact orderedFree_fin_four_of_isMonotoneCaterpillar 0 1 2 3
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (Or.inl (by decide)) hcat
    · exact (cliqueFree_iff_free_top_fin.mp hcat.isTree.isAcyclic.cliqueFree_three).orderedFree
  · rintro ⟨hA, hB, hC, hD⟩
    have := Fintype.ofFinite W
    let N := Fintype.card W
    let e : W ≃o Fin N := (Fintype.orderIsoFinOfCardEq W rfl).symm
    let G' : SimpleGraph (Fin N) := G.map e.toEquiv
    have hN : 1 ≤ N := Fintype.card_pos_iff.mpr hG.nonempty
    have hconn' : G'.Connected := (Iso.map e.toEquiv G).connected_iff.mp hG
    have hcat' := isMonotoneCaterpillar_of_orderedFree_fin N hN G' hconn'
      ((orderedFree_map_orderIso_iff e).mpr hA) ((orderedFree_map_orderIso_iff e).mpr hB)
      ((orderedFree_map_orderIso_iff e).mpr hC) ((orderedFree_map_orderIso_iff e).mpr hD)
    exact hcat'.of_orderIso e.symm fun _ _ ↦ (Iso.map e.toEquiv G).symm.map_adj_iff.symm

/-- Tree specialization of `isMonotoneCaterpillar_iff_orderedFree`: for an ordered tree,
avoiding `nestedMatchingGraph 2`, `forbCatB`, and `forbCatC` suffices. -/
theorem IsTree.isMonotoneCaterpillar_iff_orderedFree {W : Type*} [Finite W] [LinearOrder W]
    {G : SimpleGraph W} (hG : G.IsTree) :
    IsMonotoneCaterpillar G ↔
      (nestedMatchingGraph 2).OrderedFree G ∧ forbCatB.OrderedFree G ∧ forbCatC.OrderedFree G := by
  rw [Papers.arxiv_2201_07637.isMonotoneCaterpillar_iff_orderedFree hG.connected]
  have hD : (⊤ : SimpleGraph (Fin 3)).OrderedFree G :=
    (cliqueFree_iff_free_top_fin.mp hG.isAcyclic.cliqueFree_three).orderedFree
  exact ⟨fun ⟨hA, hB, hC, _⟩ ↦ ⟨hA, hB, hC⟩, fun ⟨hA, hB, hC⟩ ↦ ⟨hA, hB, hC, hD⟩⟩

end ForbiddenPatterns

/-! ### 2. Forbidden 4-vertex connected trees and Corollary  -/

section ForbiddenTrees

/-- Forbidden 4-vertex ordered tree `A₁` (edges `{0, 3}`, `{1, 2}`, `{1, 3}`). -/
def forbTreeA1 : SimpleGraph (Fin 4) where
  Adj u v := s(u, v) = s(0, 3) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(1, 3)
  symm.symm _ _ h := by rw [Sym2.eq_swap]; exact h
  loopless.irrefl u := by fin_cases u <;> decide

/-- Adjacency in `forbTreeA1` is decidable. -/
instance instDecidableRelForbTreeA1Adj : DecidableRel forbTreeA1.Adj := fun u v ↦
  inferInstanceAs (Decidable (s(u, v) = s(0, 3) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(1, 3)))

/-- Definitional expansion of `forbTreeA1`. -/
theorem forbTreeA1_def :
    forbTreeA1.Adj = fun u v : Fin 4 ↦
      s(u, v) = s(0, 3) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(1, 3) := rfl

/-- Adjacency characterization for `forbTreeA1`. -/
@[simp, grind =]
theorem forbTreeA1_adj {u v : Fin 4} :
    forbTreeA1.Adj u v ↔ s(u, v) = s(0, 3) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(1, 3) := Iff.rfl

/-- Forbidden 4-vertex ordered tree `A₁'` (edges `{0, 3}`, `{1, 2}`, `{0, 2}`). -/
def forbTreeA1Prime : SimpleGraph (Fin 4) where
  Adj u v := s(u, v) = s(0, 3) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(0, 2)
  symm.symm _ _ h := by rw [Sym2.eq_swap]; exact h
  loopless.irrefl u := by fin_cases u <;> decide

/-- Adjacency in `forbTreeA1Prime` is decidable. -/
instance instDecidableRelForbTreeA1PrimeAdj : DecidableRel forbTreeA1Prime.Adj := fun u v ↦
  inferInstanceAs (Decidable (s(u, v) = s(0, 3) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(0, 2)))

/-- Definitional expansion of `forbTreeA1Prime`. -/
theorem forbTreeA1Prime_def :
    forbTreeA1Prime.Adj = fun u v : Fin 4 ↦
      s(u, v) = s(0, 3) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(0, 2) := rfl

/-- Adjacency characterization for `forbTreeA1Prime`. -/
@[simp, grind =]
theorem forbTreeA1Prime_adj {u v : Fin 4} :
    forbTreeA1Prime.Adj u v ↔ s(u, v) = s(0, 3) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(0, 2) :=
  Iff.rfl

/-- Forbidden 4-vertex ordered tree `A₂` (edges `{0, 3}`, `{1, 2}`, `{2, 3}`). -/
def forbTreeA2 : SimpleGraph (Fin 4) where
  Adj u v := s(u, v) = s(0, 3) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(2, 3)
  symm.symm _ _ h := by rw [Sym2.eq_swap]; exact h
  loopless.irrefl u := by fin_cases u <;> decide

/-- Adjacency in `forbTreeA2` is decidable. -/
instance instDecidableRelForbTreeA2Adj : DecidableRel forbTreeA2.Adj := fun u v ↦
  inferInstanceAs (Decidable (s(u, v) = s(0, 3) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(2, 3)))

/-- Definitional expansion of `forbTreeA2`. -/
theorem forbTreeA2_def :
    forbTreeA2.Adj = fun u v : Fin 4 ↦
      s(u, v) = s(0, 3) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(2, 3) := rfl

/-- Adjacency characterization for `forbTreeA2`. -/
@[simp, grind =]
theorem forbTreeA2_adj {u v : Fin 4} :
    forbTreeA2.Adj u v ↔ s(u, v) = s(0, 3) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(2, 3) := Iff.rfl

/-- Forbidden 4-vertex ordered tree `A₂'` (edges `{0, 3}`, `{1, 2}`, `{0, 1}`). -/
def forbTreeA2Prime : SimpleGraph (Fin 4) where
  Adj u v := s(u, v) = s(0, 3) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(0, 1)
  symm.symm _ _ h := by rw [Sym2.eq_swap]; exact h
  loopless.irrefl u := by fin_cases u <;> decide

/-- Adjacency in `forbTreeA2Prime` is decidable. -/
instance instDecidableRelForbTreeA2PrimeAdj : DecidableRel forbTreeA2Prime.Adj := fun u v ↦
  inferInstanceAs (Decidable (s(u, v) = s(0, 3) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(0, 1)))

/-- Definitional expansion of `forbTreeA2Prime`. -/
theorem forbTreeA2Prime_def :
    forbTreeA2Prime.Adj = fun u v : Fin 4 ↦
      s(u, v) = s(0, 3) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(0, 1) := rfl

/-- Adjacency characterization for `forbTreeA2Prime`. -/
@[simp, grind =]
theorem forbTreeA2Prime_adj {u v : Fin 4} :
    forbTreeA2Prime.Adj u v ↔ s(u, v) = s(0, 3) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(0, 1) :=
  Iff.rfl

/-- Forbidden 4-vertex ordered tree `B₁` (edges `{0, 2}`, `{1, 3}`, `{0, 3}`). -/
def forbTreeB1 : SimpleGraph (Fin 4) where
  Adj u v := s(u, v) = s(0, 2) ∨ s(u, v) = s(1, 3) ∨ s(u, v) = s(0, 3)
  symm.symm _ _ h := by rw [Sym2.eq_swap]; exact h
  loopless.irrefl u := by fin_cases u <;> decide

/-- Adjacency in `forbTreeB1` is decidable. -/
instance instDecidableRelForbTreeB1Adj : DecidableRel forbTreeB1.Adj := fun u v ↦
  inferInstanceAs (Decidable (s(u, v) = s(0, 2) ∨ s(u, v) = s(1, 3) ∨ s(u, v) = s(0, 3)))

/-- Definitional expansion of `forbTreeB1`. -/
theorem forbTreeB1_def :
    forbTreeB1.Adj = fun u v : Fin 4 ↦
      s(u, v) = s(0, 2) ∨ s(u, v) = s(1, 3) ∨ s(u, v) = s(0, 3) := rfl

/-- Adjacency characterization for `forbTreeB1`. -/
@[simp, grind =]
theorem forbTreeB1_adj {u v : Fin 4} :
    forbTreeB1.Adj u v ↔ s(u, v) = s(0, 2) ∨ s(u, v) = s(1, 3) ∨ s(u, v) = s(0, 3) := Iff.rfl

/-- Forbidden 4-vertex ordered tree `B₂` (edges `{0, 2}`, `{1, 3}`, `{1, 2}`). -/
def forbTreeB2 : SimpleGraph (Fin 4) where
  Adj u v := s(u, v) = s(0, 2) ∨ s(u, v) = s(1, 3) ∨ s(u, v) = s(1, 2)
  symm.symm _ _ h := by rw [Sym2.eq_swap]; exact h
  loopless.irrefl u := by fin_cases u <;> decide

/-- Adjacency in `forbTreeB2` is decidable. -/
instance instDecidableRelForbTreeB2Adj : DecidableRel forbTreeB2.Adj := fun u v ↦
  inferInstanceAs (Decidable (s(u, v) = s(0, 2) ∨ s(u, v) = s(1, 3) ∨ s(u, v) = s(1, 2)))

/-- Definitional expansion of `forbTreeB2`. -/
theorem forbTreeB2_def :
    forbTreeB2.Adj = fun u v : Fin 4 ↦
      s(u, v) = s(0, 2) ∨ s(u, v) = s(1, 3) ∨ s(u, v) = s(1, 2) := rfl

/-- Adjacency characterization for `forbTreeB2`. -/
@[simp, grind =]
theorem forbTreeB2_adj {u v : Fin 4} :
    forbTreeB2.Adj u v ↔ s(u, v) = s(0, 2) ∨ s(u, v) = s(1, 3) ∨ s(u, v) = s(1, 2) := Iff.rfl

/-- Forbidden 4-vertex ordered tree `B₃` (edges `{0, 2}`, `{1, 3}`, `{2, 3}`). -/
def forbTreeB3 : SimpleGraph (Fin 4) where
  Adj u v := s(u, v) = s(0, 2) ∨ s(u, v) = s(1, 3) ∨ s(u, v) = s(2, 3)
  symm.symm _ _ h := by rw [Sym2.eq_swap]; exact h
  loopless.irrefl u := by fin_cases u <;> decide

/-- Adjacency in `forbTreeB3` is decidable. -/
instance instDecidableRelForbTreeB3Adj : DecidableRel forbTreeB3.Adj := fun u v ↦
  inferInstanceAs (Decidable (s(u, v) = s(0, 2) ∨ s(u, v) = s(1, 3) ∨ s(u, v) = s(2, 3)))

/-- Definitional expansion of `forbTreeB3`. -/
theorem forbTreeB3_def :
    forbTreeB3.Adj = fun u v : Fin 4 ↦
      s(u, v) = s(0, 2) ∨ s(u, v) = s(1, 3) ∨ s(u, v) = s(2, 3) := rfl

/-- Adjacency characterization for `forbTreeB3`. -/
@[simp, grind =]
theorem forbTreeB3_adj {u v : Fin 4} :
    forbTreeB3.Adj u v ↔ s(u, v) = s(0, 2) ∨ s(u, v) = s(1, 3) ∨ s(u, v) = s(2, 3) := Iff.rfl

/-- Forbidden 4-vertex ordered tree `B₃'` (edges `{0, 2}`, `{1, 3}`, `{0, 1}`). -/
def forbTreeB3Prime : SimpleGraph (Fin 4) where
  Adj u v := s(u, v) = s(0, 2) ∨ s(u, v) = s(1, 3) ∨ s(u, v) = s(0, 1)
  symm.symm _ _ h := by rw [Sym2.eq_swap]; exact h
  loopless.irrefl u := by fin_cases u <;> decide

/-- Adjacency in `forbTreeB3Prime` is decidable. -/
instance instDecidableRelForbTreeB3PrimeAdj : DecidableRel forbTreeB3Prime.Adj := fun u v ↦
  inferInstanceAs (Decidable (s(u, v) = s(0, 2) ∨ s(u, v) = s(1, 3) ∨ s(u, v) = s(0, 1)))

/-- Definitional expansion of `forbTreeB3Prime`. -/
theorem forbTreeB3Prime_def :
    forbTreeB3Prime.Adj = fun u v : Fin 4 ↦
      s(u, v) = s(0, 2) ∨ s(u, v) = s(1, 3) ∨ s(u, v) = s(0, 1) := rfl

/-- Adjacency characterization for `forbTreeB3Prime`. -/
@[simp, grind =]
theorem forbTreeB3Prime_adj {u v : Fin 4} :
    forbTreeB3Prime.Adj u v ↔ s(u, v) = s(0, 2) ∨ s(u, v) = s(1, 3) ∨ s(u, v) = s(0, 1) :=
  Iff.rfl

/-- Forbidden 4-vertex ordered tree `C` (coincides with `forbCatC`). -/
def forbTreeC : SimpleGraph (Fin 4) := forbCatC

/-- Adjacency in `forbTreeC` is decidable. -/
instance instDecidableRelForbTreeCAdj : DecidableRel forbTreeC.Adj :=
  instDecidableRelForbCatCAdj

/-- Definitional expansion of `forbTreeC`. -/
theorem forbTreeC_def : forbTreeC = forbCatC := rfl

/-- Adjacency characterization for `forbTreeC`. -/
@[simp, grind =]
theorem forbTreeC_adj {u v : Fin 4} :
    forbTreeC.Adj u v ↔ s(u, v) = s(0, 1) ∨ s(u, v) = s(0, 3) ∨ s(u, v) = s(2, 3) :=
  forbCatC_adj

private def pairEq (a b x y : Fin 4) : Bool :=
  (a == x && b == y) || (a == y && b == x)

private lemma pairEq_symm : ∀ a b x y : Fin 4, pairEq a b x y = pairEq b a x y := by decide

private def pathStepEdge (p₀ p₁ p₂ p₃ a b : Fin 4) : Bool :=
  pairEq a b p₀ p₁ || pairEq a b p₁ p₂ || pairEq a b p₂ p₃

private def validPathPerm (p₀ p₁ p₂ p₃ : Fin 4) : Bool :=
  let e := pathStepEdge p₀ p₁ p₂ p₃
  (p₀ != p₁) && (p₀ != p₂) && (p₀ != p₃) && (p₁ != p₂) && (p₁ != p₃) && (p₂ != p₃) &&
    !(e 0 3 && e 1 2 && e 1 3) && !(e 0 3 && e 1 2 && e 0 2) &&
    !(e 0 3 && e 1 2 && e 2 3) && !(e 0 3 && e 1 2 && e 0 1) &&
    !(e 0 2 && e 1 3 && e 0 3) && !(e 0 2 && e 1 3 && e 1 2) &&
    !(e 0 2 && e 1 3 && e 2 3) && !(e 0 2 && e 1 3 && e 0 1) &&
    !(e 0 1 && e 0 3 && e 2 3)

private lemma fin_four_path_step_monotone :
    ∀ p₀ p₁ p₂ p₃ : Fin 4, validPathPerm p₀ p₁ p₂ p₃ = true →
      (p₁ < p₂ → max p₀ p₁ < min p₂ p₃) ∧ (p₂ < p₁ → max p₂ p₃ < min p₀ p₁) := by
  decide

private lemma orderedFree_four_path_monotone {W : Type*} [LinearOrder W] {G : SimpleGraph W}
    (h1 : forbTreeA1.OrderedFree G) (h1' : forbTreeA1Prime.OrderedFree G)
    (h2 : forbTreeA2.OrderedFree G) (h2' : forbTreeA2Prime.OrderedFree G)
    (hb1 : forbTreeB1.OrderedFree G) (hb2 : forbTreeB2.OrderedFree G)
    (hb3 : forbTreeB3.OrderedFree G) (hb3' : forbTreeB3Prime.OrderedFree G)
    (hc : forbTreeC.OrderedFree G)
    {x₀ x₁ x₂ x₃ : W}
    (hx₀₁ : x₀ ≠ x₁) (hx₀₂ : x₀ ≠ x₂) (hx₀₃ : x₀ ≠ x₃)
    (hx₁₂ : x₁ ≠ x₂) (hx₁₃ : x₁ ≠ x₃) (hx₂₃ : x₂ ≠ x₃)
    (ha01 : G.Adj x₀ x₁) (ha12 : G.Adj x₁ x₂) (ha23 : G.Adj x₂ x₃) :
    (x₁ < x₂ → max x₀ x₁ < min x₂ x₃) ∧ (x₂ < x₁ → max x₂ x₃ < min x₀ x₁) := by
  classical
  let S : Finset W := {x₀, x₁, x₂, x₃}
  have hS_card : #S = 4 := by
    dsimp [S]
    rw [Finset.card_insert_of_notMem (by simp [hx₀₁, hx₀₂, hx₀₃]),
      Finset.card_insert_of_notMem (by simp [hx₁₂, hx₁₃]),
      Finset.card_insert_of_notMem (by simp [hx₂₃]), Finset.card_singleton]
  let e : Fin 4 ↪o W := S.orderEmbOfFin hS_card
  have hmem : ∀ w ∈ S, ∃ p : Fin 4, e p = w := fun w hw ↦ by
    have hr : w ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hw
    exact hr
  obtain ⟨p₀, hp₀⟩ := hmem x₀ (by simp [S])
  obtain ⟨p₁, hp₁⟩ := hmem x₁ (by simp [S])
  obtain ⟨p₂, hp₂⟩ := hmem x₂ (by simp [S])
  obtain ⟨p₃, hp₃⟩ := hmem x₃ (by simp [S])
  have hp₀₁ : p₀ ≠ p₁ := fun h ↦ hx₀₁ (hp₀ ▸ hp₁ ▸ congrArg e h)
  have hp₀₂ : p₀ ≠ p₂ := fun h ↦ hx₀₂ (hp₀ ▸ hp₂ ▸ congrArg e h)
  have hp₀₃ : p₀ ≠ p₃ := fun h ↦ hx₀₃ (hp₀ ▸ hp₃ ▸ congrArg e h)
  have hp₁₂ : p₁ ≠ p₂ := fun h ↦ hx₁₂ (hp₁ ▸ hp₂ ▸ congrArg e h)
  have hp₁₃ : p₁ ≠ p₃ := fun h ↦ hx₁₃ (hp₁ ▸ hp₃ ▸ congrArg e h)
  have hp₂₃ : p₂ ≠ p₃ := fun h ↦ hx₂₃ (hp₂ ▸ hp₃ ▸ congrArg e h)
  have hpair : ∀ {a b x y : Fin 4}, pairEq a b x y = true ↔ s(a, b) = s(x, y) := by
    intro a b x y; simp [pairEq, Bool.or_eq_true, Bool.and_eq_true]
  have hpath_symm : ∀ {a b : Fin 4},
      pathStepEdge p₀ p₁ p₂ p₃ a b = pathStepEdge p₀ p₁ p₂ p₃ b a := by
    intro a b; simp [pathStepEdge, pairEq_symm]
  have hE_adj : ∀ {a b : Fin 4},
      pathStepEdge p₀ p₁ p₂ p₃ a b = true → G.Adj (e a) (e b) := by
    intro a b hab
    simp only [pathStepEdge, Bool.or_eq_true, hpair, Sym2.eq_iff] at hab
    rcases hab with (h | h) | h
    · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simpa only [hp₀, hp₁] using ha01
      · simpa only [hp₀, hp₁] using ha01.symm
    · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simpa only [hp₁, hp₂] using ha12
      · simpa only [hp₁, hp₂] using ha12.symm
    · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simpa only [hp₂, hp₃] using ha23
      · simpa only [hp₂, hp₃] using ha23.symm
  have hedge_of : ∀ {u v x y : Fin 4}, s(u, v) = s(x, y) →
      pathStepEdge p₀ p₁ p₂ p₃ x y = true → pathStepEdge p₀ p₁ p₂ p₃ u v = true := by
    intro u v x y h hx
    rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hx
    · rwa [hpath_symm]
  have mkForb : ∀ {T : SimpleGraph (Fin 4)} {a₁ b₁ a₂ b₂ a₃ b₃ : Fin 4},
      (∀ u v : Fin 4, T.Adj u v → s(u, v) = s(a₁, b₁) ∨ s(u, v) = s(a₂, b₂) ∨ s(u, v) = s(a₃, b₃)) →
      T.OrderedFree G →
      !(pathStepEdge p₀ p₁ p₂ p₃ a₁ b₁ && pathStepEdge p₀ p₁ p₂ p₃ a₂ b₂ &&
          pathStepEdge p₀ p₁ p₂ p₃ a₃ b₃) = true := by
    intro T a₁ b₁ a₂ b₂ a₃ b₃ hT hfree
    by_cases h1 : pathStepEdge p₀ p₁ p₂ p₃ a₁ b₁ = true <;>
      by_cases h2 : pathStepEdge p₀ p₁ p₂ p₃ a₂ b₂ = true <;>
      by_cases h3 : pathStepEdge p₀ p₁ p₂ p₃ a₃ b₃ = true
    · exfalso
      refine hfree ⟨OrderedCopy.ofStrictMono e e.strictMono fun {u v} huv ↦ hE_adj ?_⟩
      rcases hT u v huv with h | h | h
      · exact hedge_of h h1
      · exact hedge_of h h2
      · exact hedge_of h h3
    all_goals simp [h1, h2, h3]
  have hvalid : validPathPerm p₀ p₁ p₂ p₃ = true := by
    simp only [validPathPerm, Bool.and_eq_true, bne_iff_ne, ne_eq]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp₀₁, hp₀₂⟩, hp₀₃⟩, hp₁₂⟩, hp₁₃⟩, hp₂₃⟩,
      mkForb (fun _ _ ↦ forbTreeA1_adj.mp) h1⟩,
      mkForb (fun _ _ ↦ forbTreeA1Prime_adj.mp) h1'⟩,
      mkForb (fun _ _ ↦ forbTreeA2_adj.mp) h2⟩,
      mkForb (fun _ _ ↦ forbTreeA2Prime_adj.mp) h2'⟩,
      mkForb (fun _ _ ↦ forbTreeB1_adj.mp) hb1⟩,
      mkForb (fun _ _ ↦ forbTreeB2_adj.mp) hb2⟩,
      mkForb (fun _ _ ↦ forbTreeB3_adj.mp) hb3⟩,
      mkForb (fun _ _ ↦ forbTreeB3Prime_adj.mp) hb3'⟩,
      mkForb (fun _ _ ↦ forbTreeC_adj.mp) hc⟩
  have hstep := fin_four_path_step_monotone p₀ p₁ p₂ p₃ hvalid
  have emax : ∀ u v : Fin 4, e (max u v) = max (e u) (e v) := fun u v ↦ by
    rcases le_total u v with huv | hvu
    · rw [max_eq_right huv, max_eq_right (e.monotone huv)]
    · rw [max_eq_left hvu, max_eq_left (e.monotone hvu)]
  have emin : ∀ u v : Fin 4, e (min u v) = min (e u) (e v) := fun u v ↦ by
    rcases le_total u v with huv | hvu
    · rw [min_eq_left huv, min_eq_left (e.monotone huv)]
    · rw [min_eq_right hvu, min_eq_right (e.monotone hvu)]
  refine ⟨fun hlt ↦ ?_, fun hlt ↦ ?_⟩
  · have hlt' : p₁ < p₂ := e.lt_iff_lt.mp (by rw [hp₁, hp₂]; exact hlt)
    have hm := e.strictMono (hstep.1 hlt')
    rw [emax, emin, hp₀, hp₁, hp₂, hp₃] at hm; exact hm
  · have hlt' : p₂ < p₁ := e.lt_iff_lt.mp (by rw [hp₁, hp₂]; exact hlt)
    have hm := e.strictMono (hstep.2 hlt')
    rw [emax, emin, hp₀, hp₁, hp₂, hp₃] at hm; exact hm

private inductive IsAdjChain {W : Type*} (G : SimpleGraph W) : List W → Prop
  | nil : IsAdjChain G []
  | single (x : W) : IsAdjChain G [x]
  | cons {x y : W} {rest : List W} :
      G.Adj x y → IsAdjChain G (y :: rest) → IsAdjChain G (x :: y :: rest)

private def finalTwo {W : Type*} : W → W → List W → W × W
  | a, b, [] => (a, b)
  | _, b, c :: rest => finalTwo b c rest

private lemma finalTwo_support_append {W : Type*} {G : SimpleGraph W} :
    ∀ {u v : W} (p : G.Walk u v) (a b v' : W),
      finalTwo a b (p.support ++ [v']) = (v, v')
  | _, _, .nil, _, _, _ => rfl
  | _, _, .cons _ q, _, _, _ => finalTwo_support_append q _ _ _

private lemma walk_support_cons_tail {W : Type*} {G : SimpleGraph W} :
    ∀ {u v : W} (p : G.Walk u v), p.support = u :: p.support.tail
  | _, _, .nil => rfl
  | _, _, .cons _ _ => rfl

private lemma walk_dropUntil_lt {W : Type*} {G : SimpleGraph W} :
    ∀ {u v w : W} (p : G.Walk u v), w ∈ p.support → w ≠ u →
      ∃ q : G.Walk w v, q.length < p.length
  | _, _, _, .nil, hw, hne => by
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hw
    exact absurd hw hne
  | _, _, w, .cons (v := b) _ q, hw, hne => by
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hw
    rcases hw with rfl | hw'
    · exact absurd rfl hne
    · by_cases hwb : w = b
      · subst hwb; exact ⟨q, Nat.lt_succ_self _⟩
      · obtain ⟨q', hq'⟩ := walk_dropUntil_lt q hw' hwb
        exact ⟨q', Nat.lt_succ_of_lt hq'⟩

private lemma walk_takeUntil_lt {W : Type*} {G : SimpleGraph W} :
    ∀ {u v w : W} (p : G.Walk u v), w ∈ p.support → w ≠ v →
      ∃ q : G.Walk u w, q.length < p.length
  | _, _, _, .nil, hw, hne => by
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hw
    exact absurd hw hne
  | _, _, w, .cons (v := b) h q, hw, hne => by
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hw
    rcases hw with rfl | hw'
    · exact ⟨.nil, Nat.succ_pos _⟩
    · obtain ⟨q', hq'⟩ := walk_takeUntil_lt q hw' hne
      exact ⟨.cons h q', Nat.succ_lt_succ hq'⟩

private lemma minimal_walk_support_nodup {W : Type*} {G : SimpleGraph W} :
    ∀ {u v : W} (p : G.Walk u v), (∀ q : G.Walk u v, p.length ≤ q.length) → p.support.Nodup
  | _, _, .nil, _ => by simp
  | u, v, .cons (v := b) h q, hmin => by
    have hq_min : ∀ r : G.Walk b v, q.length ≤ r.length := fun r ↦ by
      have := hmin (.cons h r); simp at this; omega
    have hu_not : u ∉ q.support := fun hu ↦ by
      by_cases hub : u = b
      · subst hub; have := hmin q; simp at this
      · obtain ⟨q', hq'⟩ := walk_dropUntil_lt q hu hub
        have := hmin q'; simp at this; omega
    simp only [SimpleGraph.Walk.support_cons, List.nodup_cons]
    exact ⟨hu_not, minimal_walk_support_nodup q hq_min⟩

private lemma isAdjChain_snoc_walk {W : Type*} {G : SimpleGraph W} :
    ∀ {u v v' : W} (p : G.Walk u v), G.Adj v v' → IsAdjChain G (p.support ++ [v'])
  | _, _, _, .nil, h => IsAdjChain.cons h (IsAdjChain.single _)
  | u, _, v', .cons (v := b) h q, hv => by
    have hcons : (SimpleGraph.Walk.cons h q).support ++ [v'] = u :: (q.support ++ [v']) := rfl
    have hq : q.support ++ [v'] = b :: (q.support.tail ++ [v']) := by
      rw [← List.cons_append, ← walk_support_cons_tail q]
    rw [hcons, hq]
    exact IsAdjChain.cons h (hq ▸ isAdjChain_snoc_walk q hv)

private lemma chain_endpoints_separated {W : Type*} [LinearOrder W] {G : SimpleGraph W}
    (hstep : ∀ ⦃x₀ x₁ x₂ x₃ : W⦄,
      x₀ ≠ x₁ → x₀ ≠ x₂ → x₀ ≠ x₃ → x₁ ≠ x₂ → x₁ ≠ x₃ → x₂ ≠ x₃ →
      G.Adj x₀ x₁ → G.Adj x₁ x₂ → G.Adj x₂ x₃ →
      (x₁ < x₂ → max x₀ x₁ < min x₂ x₃) ∧ (x₂ < x₁ → max x₂ x₃ < min x₀ x₁)) :
    ∀ (rest : List W) (a b c d : W),
      IsAdjChain G (a :: b :: c :: d :: rest) →
      (a :: b :: c :: d :: rest).Nodup →
      (b < c → max a b < min (finalTwo c d rest).1 (finalTwo c d rest).2) ∧
        (c < b → max (finalTwo c d rest).1 (finalTwo c d rest).2 < min a b) := by
  intro rest
  induction rest with
  | nil =>
    intro a b c d hch hnd
    rcases hch with _ | _ | ⟨hab, hch1⟩
    rcases hch1 with _ | _ | ⟨hbc, hch2⟩
    rcases hch2 with _ | _ | ⟨hcd, _⟩
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
    exact hstep hnd.1.1 hnd.1.2.1 hnd.1.2.2 hnd.2.1.1 hnd.2.1.2 hnd.2.2.1 hab hbc hcd
  | cons e rest' ih =>
    intro a b c d hch hnd
    rcases hch with _ | _ | ⟨hab, hch1⟩
    have hch1' := hch1
    rcases hch1 with _ | _ | ⟨hbc, hch2⟩
    rcases hch2 with _ | _ | ⟨hcd, _⟩
    have hnd' := hnd
    simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
    have hloc := hstep hnd.1.1 hnd.1.2.1 hnd.1.2.2.1 hnd.2.1.1 hnd.2.1.2.1 hnd.2.2.1.1 hab hbc hcd
    have hih := ih b c d e hch1' (List.Nodup.of_cons hnd')
    rcases hch1' with _ | _ | ⟨_, hch2'⟩
    rcases hch2' with _ | _ | ⟨_, hch3'⟩
    rcases hch3' with _ | _ | ⟨hde, _⟩
    simp only [List.nodup_cons, List.mem_cons, not_or] at hnd'
    have hnd2 := hnd'.2
    have hloc2 := hstep hnd2.1.1 hnd2.1.2.1 hnd2.1.2.2.1 hnd2.2.1.1 hnd2.2.1.2.1 hnd2.2.2.1.1
      hbc hcd hde
    dsimp only [finalTwo] at hih ⊢
    refine ⟨fun hlt ↦ ?_, fun hlt ↦ ?_⟩
    · have hloc_ab := hloc.1 hlt
      have hcd_lt : c < d := by
        rcases lt_trichotomy c d with h1 | hEq | h2
        · exact h1
        · exact absurd hEq hnd.2.2.1.1
        · exfalso
          have hm := hloc2.2 h2
          exact lt_irrefl d (((((le_max_left d e).trans_lt hm).trans_le
            (min_le_left b c)).trans_le (le_max_right a b)).trans hloc_ab |>.trans_le
              (min_le_right c d))
      exact (lt_of_lt_of_le hloc_ab (min_le_left _ _)).trans
        ((le_max_right b c).trans_lt (hih.1 hcd_lt))
    · have hloc_cd := hloc.2 hlt
      have hdc_lt : d < c := by
        rcases lt_trichotomy d c with h1 | hEq | h2
        · exact h1
        · exact absurd hEq.symm hnd.2.2.1.1
        · exfalso
          have hm := hloc2.1 h2
          exact lt_irrefl b (((((le_max_left b c).trans_lt hm).trans_le
            (min_le_left d e)).trans_le (le_max_right c d)).trans hloc_cd |>.trans_le
              (min_le_right a b))
      exact ((hih.2 hdc_lt).trans_le (min_le_right b c)).trans
        ((le_max_left c d).trans_lt hloc_cd)

private lemma orderedFree_of_orderedFree_trees_aux {W : Type*} [LinearOrder W] {G : SimpleGraph W}
    (hconn : G.Connected)
    (h1 : forbTreeA1.OrderedFree G) (h1' : forbTreeA1Prime.OrderedFree G)
    (h2 : forbTreeA2.OrderedFree G) (h2' : forbTreeA2Prime.OrderedFree G)
    (hb1 : forbTreeB1.OrderedFree G) (hb2 : forbTreeB2.OrderedFree G)
    (hb3 : forbTreeB3.OrderedFree G) (hb3' : forbTreeB3Prime.OrderedFree G)
    (hc : forbTreeC.OrderedFree G)
    {u₀ u₁ v₀ v₁ : W} (hu : u₀ < u₁) (hv : v₀ < v₁)
    (hne00 : u₀ ≠ v₀) (hne01 : u₀ ≠ v₁) (hne10 : u₁ ≠ v₀) (hne11 : u₁ ≠ v₁)
    (hadj_u : G.Adj u₀ u₁) (hadj_v : G.Adj v₀ v₁) :
    max u₀ u₁ < min v₀ v₁ ∨ max v₀ v₁ < min u₀ u₁ := by
  classical
  have hex : ∃ k : ℕ, ∃ (u v : W), (u = u₀ ∨ u = u₁) ∧ (v = v₀ ∨ v = v₁) ∧
      ∃ p : G.Walk u v, p.length = k :=
    ⟨_, u₀, v₀, Or.inl rfl, Or.inl rfl, (hconn u₀ v₀).some, rfl⟩
  let k := Nat.find hex
  obtain ⟨u, v, hu_mem, hv_mem, p, hp_len⟩ := Nat.find_spec hex
  have hmin_k : ∀ (u' v' : W), (u' = u₀ ∨ u' = u₁) → (v' = v₀ ∨ v' = v₁) →
      ∀ q : G.Walk u' v', k ≤ q.length := fun u' v' hu' hv' q ↦
    Nat.find_min' hex ⟨u', v', hu', hv', q, rfl⟩
  have hp_min : ∀ q : G.Walk u v, p.length ≤ q.length := fun q ↦
    hp_len.symm ▸ hmin_k u v hu_mem hv_mem q
  have hp_nodup : p.support.Nodup := minimal_walk_support_nodup p hp_min
  let u' : W := if u = u₀ then u₁ else u₀
  let v' : W := if v = v₀ then v₁ else v₀
  have hu'_mem : u' = u₀ ∨ u' = u₁ := by dsimp [u']; split_ifs <;> simp
  have hv'_mem : v' = v₀ ∨ v' = v₁ := by dsimp [v']; split_ifs <;> simp
  have hadj_u' : G.Adj u' u := by
    dsimp [u']; rcases hu_mem with rfl | rfl
    · simp [hadj_u.symm]
    · simp [hu.ne.symm, hadj_u]
  have hadj_v' : G.Adj v v' := by
    dsimp [v']; rcases hv_mem with rfl | rfl
    · simp [hadj_v]
    · simp [hv.ne.symm, hadj_v.symm]
  have hu'_not : u' ∉ p.support := fun hm ↦ by
    obtain ⟨q, hq⟩ := walk_dropUntil_lt p hm (G.ne_of_adj hadj_u')
    have := hmin_k u' v hu'_mem hv_mem q; omega
  have hv'_not : v' ∉ p.support := fun hm ↦ by
    obtain ⟨q, hq⟩ := walk_takeUntil_lt p hm (G.ne_of_adj hadj_v').symm
    have := hmin_k u v' hu_mem hv'_mem q; omega
  have huv'_ne : u' ≠ v' := by
    rcases hu'_mem with h_u | h_u <;> rcases hv'_mem with h_v | h_v <;> rw [h_u, h_v]
    exacts [hne00, hne01, hne10, hne11]
  have hu_v_ne : u ≠ v := by
    rcases hu_mem with rfl | rfl <;> rcases hv_mem with rfl | rfl
    exacts [hne00, hne01, hne10, hne11]
  have hmax_u : max u' u = max u₀ u₁ := by
    dsimp [u']; rcases hu_mem with rfl | rfl
    · simp [max_comm]
    · simp [hu.ne.symm]
  have hmin_u : min u' u = min u₀ u₁ := by
    dsimp [u']; rcases hu_mem with rfl | rfl
    · simp [min_comm]
    · simp [hu.ne.symm]
  have hmax_v : max v v' = max v₀ v₁ := by
    dsimp [v']; rcases hv_mem with rfl | rfl
    · simp
    · simp [hv.ne.symm, max_comm]
  have hmin_v : min v v' = min v₀ v₁ := by
    dsimp [v']; rcases hv_mem with rfl | rfl
    · simp
    · simp [hv.ne.symm, min_comm]
  have hp_ch : IsAdjChain G (p.support ++ [v']) := isAdjChain_snoc_walk p hadj_v'
  have hp_head : p.support ++ [v'] = u :: (p.support.tail ++ [v']) := by
    rw [← List.cons_append, ← walk_support_cons_tail p]
  have hfull_ch : IsAdjChain G (u' :: (p.support ++ [v'])) := by
    rw [hp_head]; exact IsAdjChain.cons hadj_u' (hp_head ▸ hp_ch)
  have hfull_nd : (u' :: (p.support ++ [v'])).Nodup := by
    rw [List.nodup_cons, List.mem_append, List.mem_singleton]
    refine ⟨fun h ↦ h.elim hu'_not (fun h' ↦ huv'_ne h'), ?_⟩
    rw [List.nodup_append]
    refine ⟨hp_nodup, List.nodup_singleton v', fun x hx y hy hxy ↦ ?_⟩
    rw [List.mem_singleton] at hy; subst hy hxy; exact hv'_not hx
  have hstep : ∀ ⦃x₀ x₁ x₂ x₃ : W⦄,
      x₀ ≠ x₁ → x₀ ≠ x₂ → x₀ ≠ x₃ → x₁ ≠ x₂ → x₁ ≠ x₃ → x₂ ≠ x₃ →
      G.Adj x₀ x₁ → G.Adj x₁ x₂ → G.Adj x₂ x₃ →
      (x₁ < x₂ → max x₀ x₁ < min x₂ x₃) ∧ (x₂ < x₁ → max x₂ x₃ < min x₀ x₁) :=
    fun _ _ _ _ a b c d e f g h i ↦
      orderedFree_four_path_monotone h1 h1' h2 h2' hb1 hb2 hb3 hb3' hc a b c d e f g h i
  cases hp_eq : p with
  | nil => exact absurd rfl hu_v_ne
  | @cons _ b _ h_ub r =>
    rw [hp_eq] at hfull_ch hfull_nd
    cases hr_eq : r with
    | nil =>
      rw [hr_eq] at hfull_ch hfull_nd
      simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.cons_append,
        List.nil_append] at hfull_ch hfull_nd
      have hfin := chain_endpoints_separated hstep [] u' u v v' hfull_ch hfull_nd
      dsimp only [finalTwo] at hfin
      rw [hmax_u, hmin_u, hmax_v, hmin_v] at hfin
      rcases lt_or_gt_of_ne (G.ne_of_adj h_ub) with hlt | hlt
      · exact Or.inl (hfin.1 hlt)
      · exact Or.inr (hfin.2 hlt)
    | @cons _ c _ h_bc r' =>
      rw [hr_eq] at hfull_ch hfull_nd
      have hsup : u' :: ((SimpleGraph.Walk.cons h_ub (SimpleGraph.Walk.cons h_bc r')).support ++
          [v']) = u' :: u :: b :: c :: (r'.support.tail ++ [v']) := by
        simp only [SimpleGraph.Walk.support_cons, List.cons_append]
        congr 3; rw [← List.cons_append, ← walk_support_cons_tail r']
      rw [hsup] at hfull_ch hfull_nd
      have hfin := chain_endpoints_separated hstep (r'.support.tail ++ [v']) u' u b c
        hfull_ch hfull_nd
      have hft : finalTwo b c (r'.support.tail ++ [v']) = (v, v') := by
        have h1' : finalTwo b c (r'.support.tail ++ [v']) =
            finalTwo u b (c :: (r'.support.tail ++ [v'])) := rfl
        rw [h1', ← List.cons_append, ← walk_support_cons_tail r']
        exact finalTwo_support_append r' u b v'
      rw [hft] at hfin; dsimp only at hfin
      rw [hmax_u, hmin_u, hmax_v, hmin_v] at hfin
      rcases lt_or_gt_of_ne (G.ne_of_adj h_ub) with hlt | hlt
      · exact Or.inl (hfin.1 hlt)
      · exact Or.inr (hfin.2 hlt)

/-- Tree characterization via nine forbidden 4-vertex connected ordered trees: an ordered tree
`G` is a monotone caterpillar iff it avoids all
nine forbidden trees `forbTreeA1`, `forbTreeA1Prime`, `forbTreeA2`, `forbTreeA2Prime`,
`forbTreeB1`, `forbTreeB2`, `forbTreeB3`, `forbTreeB3Prime`, and `forbTreeC`. -/
theorem IsTree.isMonotoneCaterpillar_iff_orderedFree_trees {W : Type*} [Finite W] [LinearOrder W]
    {G : SimpleGraph W} (hG : G.IsTree) :
    IsMonotoneCaterpillar G ↔
      forbTreeA1.OrderedFree G ∧ forbTreeA1Prime.OrderedFree G ∧
        forbTreeA2.OrderedFree G ∧ forbTreeA2Prime.OrderedFree G ∧
        forbTreeB1.OrderedFree G ∧ forbTreeB2.OrderedFree G ∧
        forbTreeB3.OrderedFree G ∧ forbTreeB3Prime.OrderedFree G ∧
        forbTreeC.OrderedFree G := by
  rw [IsTree.isMonotoneCaterpillar_iff_orderedFree hG]
  constructor
  · rintro ⟨hA, hB, hC⟩
    have hleA : ∀ {T : SimpleGraph (Fin 4)} [DecidableRel T.Adj],
        (∀ u v : Fin 4, (nestedMatchingGraph 2).Adj u v → T.Adj u v) → T.OrderedFree G :=
      fun hle ↦ (IsOrderedContained.of_le hle).orderedFree hA
    have hleB : ∀ {T : SimpleGraph (Fin 4)} [DecidableRel T.Adj],
        (∀ u v : Fin 4, forbCatB.Adj u v → T.Adj u v) → T.OrderedFree G :=
      fun hle ↦ (IsOrderedContained.of_le hle).orderedFree hB
    refine ⟨hleA (by decide), hleA (by decide), hleA (by decide), hleA (by decide),
      hleB (by decide), hleB (by decide), hleB (by decide), hleB (by decide), hC⟩
  · rintro ⟨h1, h1', h2, h2', hb1, hb2, hb3, hb3', hc⟩
    refine ⟨?_, ?_, hc⟩
    · rintro ⟨f⟩
      have h03 := f.map_adj (by decide : (nestedMatchingGraph 2).Adj 0 3)
      have h12 := f.map_adj (by decide : (nestedMatchingGraph 2).Adj 1 2)
      have h01 := f.strictMono (by decide : (0 : Fin 4) < 1)
      have h12lt := f.strictMono (by decide : (1 : Fin 4) < 2)
      have h23 := f.strictMono (by decide : (2 : Fin 4) < 3)
      rcases orderedFree_of_orderedFree_trees_aux hG.connected h1 h1' h2 h2' hb1 hb2 hb3 hb3'
          hc (h01.trans (h12lt.trans h23)) h12lt
          h01.ne (h01.trans h12lt).ne (h12lt.trans h23).ne' h23.ne' h03 h12 with hL | hR
      · exact lt_irrefl (f 1) (((h12lt.trans h23).trans_le (le_max_right (f 0) (f 3))).trans
          (hL.trans_le (min_le_left (f 1) (f 2))))
      · exact lt_irrefl (f 0) (((h01.trans h12lt).trans_le (le_max_right (f 1) (f 2))).trans
          (hR.trans_le (min_le_left (f 0) (f 3))))
    · rintro ⟨f⟩
      have h02 := f.map_adj (by decide : forbCatB.Adj 0 2)
      have h13 := f.map_adj (by decide : forbCatB.Adj 1 3)
      have h01 := f.strictMono (by decide : (0 : Fin 4) < 1)
      have h12lt := f.strictMono (by decide : (1 : Fin 4) < 2)
      have h23 := f.strictMono (by decide : (2 : Fin 4) < 3)
      rcases orderedFree_of_orderedFree_trees_aux hG.connected h1 h1' h2 h2' hb1 hb2 hb3 hb3'
          hc (h01.trans h12lt) (h12lt.trans h23)
          h01.ne (h01.trans (h12lt.trans h23)).ne h12lt.ne' h23.ne h02 h13 with hL | hR
      · exact lt_irrefl (f 1) ((h12lt.trans_le (le_max_right (f 0) (f 2))).trans
          (hL.trans_le (min_le_left (f 1) (f 3))))
      · exact lt_irrefl (f 0) (((h01.trans (h12lt.trans h23)).trans_le
          (le_max_right (f 1) (f 3))).trans (hR.trans_le (min_le_left (f 0) (f 2))))

private lemma isTree_fin_four_of_connected_card {T : SimpleGraph (Fin 4)} [DecidableRel T.Adj]
    (h1 : T.Reachable 0 1) (h2 : T.Reachable 0 2) (h3 : T.Reachable 0 3)
    (hcard : #T.edgeFinset = 3) : T.IsTree := by
  rw [isTree_iff_connected_and_card, Nat.card_fin]
  have hncard : Nat.card T.edgeSet = #T.edgeFinset := by
    rw [Nat.card_eq_fintype_card, ← edgeFinset_card]
  refine ⟨{ preconnected := fun u v ↦ ?_, nonempty := ⟨0⟩ }, by omega⟩
  have h0 : ∀ w : Fin 4, T.Reachable 0 w := fun w ↦ by
    fin_cases w <;> first | exact Reachable.refl 0 | exact h1 | exact h2 | exact h3
  exact (h0 u).symm.trans (h0 v)

/-- All nine forbidden 4-vertex graphs `forbTreeA1`–`forbTreeC` are ordered trees. -/
theorem isTree_forbTrees :
    forbTreeA1.IsTree ∧ forbTreeA1Prime.IsTree ∧ forbTreeA2.IsTree ∧
      forbTreeA2Prime.IsTree ∧ forbTreeB1.IsTree ∧ forbTreeB2.IsTree ∧
      forbTreeB3.IsTree ∧ forbTreeB3Prime.IsTree ∧ forbTreeC.IsTree := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact isTree_fin_four_of_connected_card
      ((by decide : forbTreeA1.Adj 0 3).reachable.trans (by decide : forbTreeA1.Adj 3 1).reachable)
      (((by decide : forbTreeA1.Adj 0 3).reachable.trans
        (by decide : forbTreeA1.Adj 3 1).reachable).trans
          (by decide : forbTreeA1.Adj 1 2).reachable)
      (by decide : forbTreeA1.Adj 0 3).reachable (by decide)
  · exact isTree_fin_four_of_connected_card
      ((by decide : forbTreeA1Prime.Adj 0 2).reachable.trans
        (by decide : forbTreeA1Prime.Adj 2 1).reachable)
      (by decide : forbTreeA1Prime.Adj 0 2).reachable
      (by decide : forbTreeA1Prime.Adj 0 3).reachable (by decide)
  · exact isTree_fin_four_of_connected_card
      (((by decide : forbTreeA2.Adj 0 3).reachable.trans
        (by decide : forbTreeA2.Adj 3 2).reachable).trans
          (by decide : forbTreeA2.Adj 2 1).reachable)
      ((by decide : forbTreeA2.Adj 0 3).reachable.trans (by decide : forbTreeA2.Adj 3 2).reachable)
      (by decide : forbTreeA2.Adj 0 3).reachable (by decide)
  · exact isTree_fin_four_of_connected_card
      (by decide : forbTreeA2Prime.Adj 0 1).reachable
      ((by decide : forbTreeA2Prime.Adj 0 1).reachable.trans
        (by decide : forbTreeA2Prime.Adj 1 2).reachable)
      (by decide : forbTreeA2Prime.Adj 0 3).reachable (by decide)
  · exact isTree_fin_four_of_connected_card
      ((by decide : forbTreeB1.Adj 0 3).reachable.trans (by decide : forbTreeB1.Adj 3 1).reachable)
      (by decide : forbTreeB1.Adj 0 2).reachable
      (by decide : forbTreeB1.Adj 0 3).reachable (by decide)
  · exact isTree_fin_four_of_connected_card
      ((by decide : forbTreeB2.Adj 0 2).reachable.trans (by decide : forbTreeB2.Adj 2 1).reachable)
      (by decide : forbTreeB2.Adj 0 2).reachable
      (((by decide : forbTreeB2.Adj 0 2).reachable.trans
        (by decide : forbTreeB2.Adj 2 1).reachable).trans
          (by decide : forbTreeB2.Adj 1 3).reachable)
      (by decide)
  · exact isTree_fin_four_of_connected_card
      (((by decide : forbTreeB3.Adj 0 2).reachable.trans
        (by decide : forbTreeB3.Adj 2 3).reachable).trans
          (by decide : forbTreeB3.Adj 3 1).reachable)
      (by decide : forbTreeB3.Adj 0 2).reachable
      ((by decide : forbTreeB3.Adj 0 2).reachable.trans (by decide : forbTreeB3.Adj 2 3).reachable)
      (by decide)
  · exact isTree_fin_four_of_connected_card
      (by decide : forbTreeB3Prime.Adj 0 1).reachable
      (by decide : forbTreeB3Prime.Adj 0 2).reachable
      ((by decide : forbTreeB3Prime.Adj 0 1).reachable.trans
        (by decide : forbTreeB3Prime.Adj 1 3).reachable)
      (by decide)
  · exact isTree_fin_four_of_connected_card
      (by decide : forbTreeC.Adj 0 1).reachable
      ((by decide : forbTreeC.Adj 0 3).reachable.trans (by decide : forbTreeC.Adj 3 2).reachable)
      (by decide : forbTreeC.Adj 0 3).reachable (by decide)

private lemma fin_four_eq_of_orderedCopy {T G : SimpleGraph (Fin 4)} [DecidableRel T.Adj]
    (hT : #T.edgeFinset = 3) (hG : G.IsTree) (f : OrderedCopy T G) : G = T := by
  classical
  have hfix : ∀ x : Fin 4, f x = x := fun x ↦ Fin.ext (le_antisymm
    (by have := sub_le_sub_of_strictMono_fin f.strictMono x; omega)
    (val_le_of_strictMono_fin f.strictMono x))
  have hle : T ≤ G := fun u v huv ↦ by
    have hadj := f.map_adj huv; rwa [hfix u, hfix v] at hadj
  have hcardG : #G.edgeFinset = 3 := by
    have hc := hG.card_edgeFinset
    rw [Fintype.card_fin] at hc; omega
  have hsub : T.edgeFinset ⊆ G.edgeFinset := fun e he ↦ by
    induction e using Sym2.ind with | _ u v =>
      exact mem_edgeFinset.mpr (hle (mem_edgeFinset.mp he))
  have heq : T.edgeFinset = G.edgeFinset :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  ext u v
  rw [← mem_edgeSet, ← mem_edgeSet, ← coe_edgeFinset, ← coe_edgeFinset, heq]

/-- Characterization of all non-caterpillar ordered trees on 4 vertices (caption of Figure 3):
an ordered tree on `Fin 4` fails to be a monotone caterpillar iff it equals one of the nine
forbidden trees `forbTreeA1`–`forbTreeC`. -/
theorem forall_fin_four_isTree_not_isMonotoneCaterpillar_iff {G : SimpleGraph (Fin 4)}
    (hG : G.IsTree) :
    ¬ IsMonotoneCaterpillar G ↔
      G = forbTreeA1 ∨ G = forbTreeA1Prime ∨ G = forbTreeA2 ∨
        G = forbTreeA2Prime ∨ G = forbTreeB1 ∨ G = forbTreeB2 ∨
        G = forbTreeB3 ∨ G = forbTreeB3Prime ∨ G = forbTreeC := by
  constructor
  · intro hnot
    rw [IsTree.isMonotoneCaterpillar_iff_orderedFree_trees hG] at hnot
    by_cases h1 : forbTreeA1 ⊑ₒ G
    · exact Or.inl (fin_four_eq_of_orderedCopy (by decide) hG h1.some)
    by_cases h1' : forbTreeA1Prime ⊑ₒ G
    · exact Or.inr (Or.inl (fin_four_eq_of_orderedCopy (by decide) hG h1'.some))
    by_cases h2 : forbTreeA2 ⊑ₒ G
    · exact Or.inr (Or.inr (Or.inl (fin_four_eq_of_orderedCopy (by decide) hG h2.some)))
    by_cases h2' : forbTreeA2Prime ⊑ₒ G
    · exact Or.inr (Or.inr (Or.inr (Or.inl (fin_four_eq_of_orderedCopy (by decide) hG h2'.some))))
    by_cases hb1 : forbTreeB1 ⊑ₒ G
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        (fin_four_eq_of_orderedCopy (by decide) hG hb1.some)))))
    by_cases hb2 : forbTreeB2 ⊑ₒ G
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        (fin_four_eq_of_orderedCopy (by decide) hG hb2.some))))))
    by_cases hb3 : forbTreeB3 ⊑ₒ G
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        (fin_four_eq_of_orderedCopy (by decide) hG hb3.some)))))))
    by_cases hb3' : forbTreeB3Prime ⊑ₒ G
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        (fin_four_eq_of_orderedCopy (by decide) hG hb3'.some))))))))
    have hc : forbTreeC ⊑ₒ G := by
      by_contra hnc; exact hnot ⟨h1, h1', h2, h2', hb1, hb2, hb3, hb3', hnc⟩
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (fin_four_eq_of_orderedCopy (by decide) hG hc.some))))))))
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
      · rw [IsTree.isMonotoneCaterpillar_iff_orderedFree_trees hG]
        intro h
        first
        | exact h.1 IsOrderedContained.rfl
        | exact h.2.1 IsOrderedContained.rfl
        | exact h.2.2.1 IsOrderedContained.rfl
        | exact h.2.2.2.1 IsOrderedContained.rfl
        | exact h.2.2.2.2.1 IsOrderedContained.rfl
        | exact h.2.2.2.2.2.1 IsOrderedContained.rfl
        | exact h.2.2.2.2.2.2.1 IsOrderedContained.rfl
        | exact h.2.2.2.2.2.2.2.1 IsOrderedContained.rfl
        | exact h.2.2.2.2.2.2.2.2 IsOrderedContained.rfl

/-- Positive nontrivial witness: `pathGraph 4` is a monotone caterpillar graph. -/
theorem isMonotoneCaterpillar_pathGraph_four : IsMonotoneCaterpillar (pathGraph 4) :=
  isMonotoneCaterpillar_pathGraph (by decide)

/-- Negative nontrivial witness: `forbTreeA1` is an ordered tree that is not a monotone
caterpillar graph. -/
theorem not_isMonotoneCaterpillar_forbTreeA1 : ¬ IsMonotoneCaterpillar forbTreeA1 :=
  (forall_fin_four_isTree_not_isMonotoneCaterpillar_iff isTree_forbTrees.1).mpr (Or.inl rfl)

end ForbiddenTrees

/-! ### 3. Goodness characterization conjecture -/

section GoodnessConjecture

/-- Conjecture: a connected finite linearly ordered graph is ordered
Ramsey good iff it is a monotone caterpillar graph. -/
def MonotoneCaterpillarGoodnessConjecture : Prop :=
  ∀ (m : ℕ) (G : SimpleGraph (Fin m)), G.Connected →
    (IsOrderedRamseyGood G ↔ IsMonotoneCaterpillar G)

/-- Definitional expansion of `MonotoneCaterpillarGoodnessConjecture`. -/
theorem monotoneCaterpillarGoodnessConjecture_def :
    MonotoneCaterpillarGoodnessConjecture =
      (∀ (m : ℕ) (G : SimpleGraph (Fin m)), G.Connected →
        (IsOrderedRamseyGood G ↔ IsMonotoneCaterpillar G)) := rfl

universe u

/-- Universe-polymorphic equivalence: `MonotoneCaterpillarGoodnessConjecture` holds iff every
connected finite linearly ordered graph on an arbitrary type `W : Type u` is ordered Ramsey good
iff it is a monotone caterpillar. -/
theorem monotoneCaterpillarGoodnessConjecture_iff :
    MonotoneCaterpillarGoodnessConjecture ↔
      ∀ {W : Type u} [Finite W] [LinearOrder W] (G : SimpleGraph W),
        G.Connected → (IsOrderedRamseyGood G ↔ IsMonotoneCaterpillar G) := by
  constructor
  · intro hconj W _ _ G hconn
    have := Fintype.ofFinite W
    let m := Fintype.card W
    let e : W ≃o Fin m := (Fintype.orderIsoFinOfCardEq W rfl).symm
    have hres := hconj m (G.map e.toEquiv) ((Iso.map e.toEquiv G).connected_iff.mp hconn)
    have hG : IsOrderedRamseyGood G ↔ IsOrderedRamseyGood (G.map e.toEquiv) :=
      (isOrderedRamseyGood_map_orderIso_iff e G).symm
    have hC : IsMonotoneCaterpillar G ↔ IsMonotoneCaterpillar (G.map e.toEquiv) :=
      ⟨fun hc ↦ hc.of_orderIso e fun _ _ ↦ (Iso.map e.toEquiv G).map_adj_iff.symm,
       fun hc ↦ hc.of_orderIso e.symm fun _ _ ↦ (Iso.map e.toEquiv G).symm.map_adj_iff.symm⟩
    exact hG.trans (hres.trans hC.symm)
  · intro h m G hconn
    let instLin : LinearOrder (ULift.{u} (Fin m)) :=
      LinearOrder.lift' ULift.down ULift.down_injective
    let e : Fin m ≃o ULift.{u} (Fin m) :=
      @RelIso.mk _ _ (· ≤ ·) instLin.toLE.le Equiv.ulift.symm (fun {_ _} ↦ Iff.rfl)
    have hconn' : (G.map e.toEquiv).Connected := (Iso.map e.toEquiv G).connected_iff.mp hconn
    have hres := @h (ULift.{u} (Fin m)) inferInstance instLin (G.map e.toEquiv) hconn'
    have hG : IsOrderedRamseyGood G ↔ @IsOrderedRamseyGood (ULift.{u} (Fin m)) instLin
        (G.map e.toEquiv) :=
      @isOrderedRamseyGood_congr _ _ _ instLin G (G.map e.toEquiv) e
        fun _ _ ↦ (Iso.map e.toEquiv G).map_adj_iff.symm
    have hC : IsMonotoneCaterpillar G ↔ @IsMonotoneCaterpillar (ULift.{u} (Fin m)) instLin
        (G.map e.toEquiv) :=
      ⟨fun hc ↦ @IsMonotoneCaterpillar.of_orderIso _ _ _ instLin G (G.map e.toEquiv) hc e
        fun _ _ ↦ (Iso.map e.toEquiv G).map_adj_iff.symm,
       fun hc ↦ @IsMonotoneCaterpillar.of_orderIso _ _ instLin _ (G.map e.toEquiv) G hc e.symm
        fun _ _ ↦ (Iso.map e.toEquiv G).symm.map_adj_iff.symm⟩
    exact hG.trans (hres.trans hC.symm)

end GoodnessConjecture

end Papers.arxiv_2201_07637
