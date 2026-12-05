module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ademir Hujdurović, Đorđe Mitrović, "Some
   conditions implying stability of graphs", arXiv:2210.15249, https://arxiv.org/abs/2210.15249,
   DOI: https://doi.org/10.1002/jgt.23018. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.DoubleCover
public import PaperLib.Combinatorics.SimpleGraph.JohnsonMetric
public import PaperLib.Combinatorics.SimpleGraph.LexProductMetric
public import PaperLib.Combinatorics.SimpleGraph.PairStability.Basic
public import PaperLib.NumberTheory.PseudoCographsPolar.PseudoCograph

import PaperLib.Combinatorics.SimpleGraph.PairStability.BipartiteStability
import PaperLib.Combinatorics.SimpleGraph.PairStability.ProductCvn
import TauCeti.Combinatorics.SimpleGraph.Bipartite
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Preliminaries and Lexicographic-Product Counterexample Construction

This module formalizes the preliminary characterizations of expected automorphisms and stability of
canonical bipartite double covers together with the lexicographic-product counterexample family from
Ademir Hujdurović and Đorđe Mitrović, *Some conditions implying stability of graphs*
(`arXiv:2210.15249`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2210_15249.EveryEdgeInTriangle`,
  `Papers.arxiv_2210_15249.everyEdgeInTriangle_def`,
  `Papers.arxiv_2210_15249.everyEdgeInTriangle_iff`,
  `Papers.arxiv_2210_15249.EveryEdgeInTriangle.not_isBipartite_of_adj`,
  `Papers.arxiv_2210_15249.EveryEdgeInTriangle.exists_adj_and_not_isBipartite`,
  `Papers.arxiv_2210_15249.EveryEdgeInTriangle.not_isBipartite`: graphs in which every edge lies
  on a triangle, and non-bipartiteness on graphs with at least one edge or nontrivial connected
  graphs.
* `Papers.arxiv_2210_15249.mem_canonicalDoubleCoverAut_iff_forall_fiber`,
  `Papers.arxiv_2210_15249.isStable_iff_forall_aut_fiber`,
  `Papers.arxiv_2210_15249.completeGraph_fin_three_connected_not_isBipartite`: fiber-preservation
  characterization of expected automorphisms of `X.bipartiteDoubleCover`, stability for connected
  non-bipartite graphs, and non-vacuity on $K_3$.
* `Papers.arxiv_2210_15249.not_isStable_cycleGraph_iff_even`,
  `Papers.arxiv_2210_15249.not_isStable_completeGraph_iff`,
  `Papers.arxiv_2210_15249.not_isStable_completeGraph_fin_iff`,
  `Papers.arxiv_2210_15249.not_isStable_of_isBipartite_of_nontrivial_aut`,
  `Papers.arxiv_2210_15249.isGraphTriviallyUnstable_of_not_connected`,
  `Papers.arxiv_2210_15249.isGraphTriviallyUnstable_of_hasTwins`,
  `Papers.arxiv_2210_15249.isGraphTriviallyUnstable_of_isBipartite_of_nontrivial_aut`: cycle
  stability parity dichotomy, $K_n$ instability iff $n = 2$, and trivial instability criteria.
* `Papers.arxiv_2210_15249.completeGraph_fin_two_satisfies_lms_hypotheses`,
  `Papers.arxiv_2210_15249.isStable_cycleGraph_lexProd_completeGraph_fin_two`,
  `Papers.arxiv_2210_15249.isStable_cycleGraph_eight_lexProd_completeGraph_fin_two`,
  `Papers.arxiv_2210_15249.not_isGraphNontriviallyUnstable_cycleGraph_eight_lexProd_k2`,
  `Papers.arxiv_2210_15249.not_lms_counterexample_unrepaired`,
  `Papers.arxiv_2210_15249.not_lms_counterexample_unrepaired_conj`:
  counterexample showing that $H = K_2$ (`completeGraph (Fin 2)`) satisfies the literal hypotheses
  of the Lauri–Mizzi–Scapellato lexicographic-product construction while $C_m \wr K_2$ is stable
  for every $m \ge 5$ (in particular $C_8 \wr K_2$ is stable), and universal disproofs of the
  unrepaired statement.
* `Papers.arxiv_2210_15249.lms_counterexample_repaired`,
  `Papers.arxiv_2210_15249.lms_counterexample_of_three_le_card`,
  `Papers.arxiv_2210_15249.isGraphNontriviallyUnstable_cycleGraph_lexProd_iff`,
  `Papers.arxiv_2210_15249.cycleGraph_eight_lexProd_cycleGraph_six_lms`: sharp repaired
  lexicographic-product construction ($H \neq \top$, equivalently $|V(H)| \ge 3$ on finite graphs),
  full stability dichotomy across all finite nontrivial vertex-transitive twin-free bipartite
  factors $H$, and the concrete $C_8 \wr C_6$ witness.

## Source correspondence

* `StabilityConditions2.tex`:
  * `\label{lem:stability (x,0)(x,1)}` (lines 231–236):
    `mem_canonicalDoubleCoverAut_iff_forall_fiber`, `isStable_iff_forall_aut_fiber`,
    `completeGraph_fin_three_connected_not_isBipartite`.
  * Cycle parity remark (line 238): `SimpleGraph.isStable_cycleGraph_iff` and
    `not_isStable_cycleGraph_iff_even`.
  * `\label{CompStab}` (lines 240–242): `not_isStable_completeGraph_iff`,
    `not_isStable_completeGraph_fin_iff`.
  * `\label{LMScounterexample}` and $C_8 \wr C_6$ example (lines 254–260):
    `completeGraph_fin_two_satisfies_lms_hypotheses`,
    `isStable_cycleGraph_lexProd_completeGraph_fin_two`,
    `isStable_cycleGraph_eight_lexProd_completeGraph_fin_two`,
    `not_isGraphNontriviallyUnstable_cycleGraph_eight_lexProd_k2`,
    `not_lms_counterexample_unrepaired`, `not_lms_counterexample_unrepaired_conj`,
    `lms_counterexample_repaired`, `lms_counterexample_of_three_le_card`,
    `isGraphNontriviallyUnstable_cycleGraph_lexProd_iff`,
    `cycleGraph_eight_lexProd_cycleGraph_six_lms`.

## Formalization notes

* In `\label{LMScounterexample}` (lines 254–256 of `StabilityConditions2.tex`), $H$ is assumed to be
  a finite non-trivial vertex-transitive twin-free bipartite graph and $m \ge 8$. The two-vertex
  complete graph $H = K_2$ (`completeGraph (Fin 2)`) satisfies all of these assumptions
  (`completeGraph_fin_two_satisfies_lms_hypotheses`), yet $C_8 \wr K_2$ is stable
  (`isStable_cycleGraph_eight_lexProd_completeGraph_fin_two`) rather than non-trivially unstable,
  because $K_2$ admits no non-diagonal double-cover pair automorphism (TF-automorphism). Adding the
  necessary and sufficient condition $H \neq \top$ (equivalently $|V(H)| \ge 3$ for finite graphs)
  yields the sharp repaired statement (`lms_counterexample_repaired`,
  `lms_counterexample_of_three_le_card`, `isGraphNontriviallyUnstable_cycleGraph_lexProd_iff`).
-/

@[expose] public section

open SimpleGraph

namespace Papers.arxiv_2210_15249

/-! ### 1. Graphs Whose Every Edge Lies on a Triangle -/

section EveryEdgeInTriangle

variable {V : Type*} {X : SimpleGraph V}

/-- Every edge of the simple graph `X` lies on a triangle: for any adjacent vertices `u` and `v`,
there exists a common neighbor `w` adjacent to both `u` and `v`. -/
def EveryEdgeInTriangle (X : SimpleGraph V) : Prop :=
  ∀ ⦃u v : V⦄, X.Adj u v → ∃ w : V, X.Adj u w ∧ X.Adj v w

/-- Definitional unfolding of `EveryEdgeInTriangle`. -/
lemma everyEdgeInTriangle_def (X : SimpleGraph V) :
    EveryEdgeInTriangle X = ∀ ⦃u v : V⦄, X.Adj u v → ∃ w : V, X.Adj u w ∧ X.Adj v w := rfl

@[simp, grind =]
theorem everyEdgeInTriangle_iff {X : SimpleGraph V} :
    EveryEdgeInTriangle X ↔ ∀ ⦃u v : V⦄, X.Adj u v → ∃ w : V, X.Adj u w ∧ X.Adj v w := Iff.rfl

/-- Any graph in which every edge lies on a triangle and which possesses at least one edge is
non-bipartite. -/
theorem EveryEdgeInTriangle.not_isBipartite_of_adj (htri : EveryEdgeInTriangle X) {u v : V}
    (huv : X.Adj u v) : ¬ X.IsBipartite := by
  rintro ⟨c⟩
  obtain ⟨w, huw, hvw⟩ := htri huv
  have h1 : (c u).val ≠ (c v).val := fun h ↦ c.valid huv (Fin.ext h)
  have h2 : (c u).val ≠ (c w).val := fun h ↦ c.valid huw (Fin.ext h)
  have h3 : (c v).val ≠ (c w).val := fun h ↦ c.valid hvw (Fin.ext h)
  have cu_lt := (c u).isLt; have cv_lt := (c v).isLt; have cw_lt := (c w).isLt
  omega

/-- Every nontrivial connected graph satisfying `EveryEdgeInTriangle` contains at least one edge
and is non-bipartite. -/
theorem EveryEdgeInTriangle.exists_adj_and_not_isBipartite [Nontrivial V] (hconn : X.Connected)
    (htri : EveryEdgeInTriangle X) : (∃ u v : V, X.Adj u v) ∧ ¬ X.IsBipartite := by
  obtain ⟨u⟩ := hconn.nonempty
  obtain ⟨v, huv⟩ := hconn.neighborSet_nonempty u
  exact ⟨⟨u, v, huv⟩, htri.not_isBipartite_of_adj huv⟩

/-- Every nontrivial connected graph satisfying `EveryEdgeInTriangle` is non-bipartite. -/
theorem EveryEdgeInTriangle.not_isBipartite [Nontrivial V] (hconn : X.Connected)
    (htri : EveryEdgeInTriangle X) : ¬ X.IsBipartite :=
  (htri.exists_adj_and_not_isBipartite hconn).2

end EveryEdgeInTriangle

/-! ### 2. Fiber Characterization of Expected Automorphisms, Cycles, and Complete Graphs -/

section Preliminaries

variable {V : Type*} {X : SimpleGraph V}

/-- For a connected non-bipartite graph `X`, an automorphism `α` of `X.bipartiteDoubleCover`
belongs to the canonical subgroup `X.canonicalDoubleCoverAut` of expected automorphisms if and only
if `α` maps every vertex fiber `{.inl x, .inr x}` onto some vertex fiber `{.inl y, .inr y}`. -/
theorem mem_canonicalDoubleCoverAut_iff_forall_fiber (hconn : X.Connected) (hnb : ¬ X.IsBipartite)
    (α : X.bipartiteDoubleCover ≃g X.bipartiteDoubleCover) :
    α ∈ X.canonicalDoubleCoverAut ↔
      ∀ x : V, ∃ y : V, ({α (.inl x), α (.inr x)} : Set (V ⊕ V)) = {.inl y, .inr y} := by
  have : Nonempty V := hconn.nonempty
  constructor
  · intro hα x
    obtain ⟨ψ, rfl | rfl⟩ := (X.mem_canonicalDoubleCoverAut_iff α).mp hα
    · exact ⟨ψ x, rfl⟩
    · refine ⟨ψ x, ?_⟩
      change ({Sum.inr (ψ x), Sum.inl (ψ x)} : Set (V ⊕ V)) = {.inl (ψ x), .inr (ψ x)}
      exact Set.pair_comm _ _
  · intro hfib
    obtain ⟨g₁, g₂, hpair, hdecomp⟩ := X.bipartiteDoubleCover_aut_decomp hconn hnb α
    have hpair_eq : ∀ {a b y : V},
        ({Sum.inl a, Sum.inr b} : Set (V ⊕ V)) = {.inl y, .inr y} → a = b := fun {a b y} h ↦ by
      have ha : (Sum.inl a : V ⊕ V) ∈ ({.inl y, .inr y} : Set (V ⊕ V)) :=
        h ▸ Set.mem_insert _ _
      have hb : (Sum.inr b : V ⊕ V) ∈ ({.inl y, .inr y} : Set (V ⊕ V)) :=
        h ▸ Set.mem_insert_of_mem _ rfl
      have h1 : a = y := ha.elim Sum.inl.inj (fun e ↦ (Sum.inl_ne_inr e).elim)
      have h2 : b = y := hb.elim (fun e ↦ (Sum.inr_ne_inl e).elim) Sum.inr.inj
      exact h1.trans h2.symm
    have hg_eq : g₁ = g₂ := Equiv.ext fun x ↦ by
      obtain ⟨y, hy⟩ := hfib x
      rcases hdecomp with rfl | rfl
      · exact hpair_eq hy
      · change ({Sum.inr (g₁ x), Sum.inl (g₂ x)} : Set (V ⊕ V)) = {.inl y, .inr y} at hy
        rw [Set.pair_comm] at hy
        exact (hpair_eq hy).symm
    have hmem_pair : X.doubleCoverPairAut hpair ∈ X.canonicalDoubleCoverAut :=
      (X.mem_canonicalDoubleCoverAut_doubleCoverPairAut_iff hpair).mpr hg_eq
    rcases hdecomp with rfl | rfl
    · exact hmem_pair
    · obtain ⟨ψ, hψ | hψ⟩ := (X.mem_canonicalDoubleCoverAut_iff _).mp hmem_pair
      · rw [hψ, X.mem_canonicalDoubleCoverAut_iff]
        exact ⟨ψ, Or.inr rfl⟩
      · rw [hψ, ← mul_assoc, X.bipartiteDoubleCoverSwap_mul_self, one_mul,
          X.mem_canonicalDoubleCoverAut_iff]
        exact ⟨ψ, Or.inl rfl⟩

/-- A connected non-bipartite graph `X` is stable if and only if every automorphism of
`X.bipartiteDoubleCover` maps each fiber `{.inl x, .inr x}` onto a fiber `{.inl y, .inr y}`. -/
theorem isStable_iff_forall_aut_fiber (hconn : X.Connected) (hnb : ¬ X.IsBipartite) :
    X.IsStable ↔
      ∀ (α : X.bipartiteDoubleCover ≃g X.bipartiteDoubleCover) (x : V),
        ∃ y : V, ({α (.inl x), α (.inr x)} : Set (V ⊕ V)) = {.inl y, .inr y} := by
  rw [X.isStable_iff]
  exact forall_congr' fun α ↦ mem_canonicalDoubleCoverAut_iff_forall_fiber hconn hnb α

/-- For `3 ≤ m`, the cycle graph `cycleGraph m` is unstable if and only if `m` is even. -/
theorem not_isStable_cycleGraph_iff_even {m : ℕ} (hm : 3 ≤ m) :
    ¬ (cycleGraph m).IsStable ↔ Even m := by
  rw [isStable_cycleGraph_iff hm, Nat.not_odd_iff_even]

private lemma isStable_completeGraph_of_card_le_one [Fintype V] (hcard : Fintype.card V ≤ 1) :
    (completeGraph V).IsStable := by
  have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hcard
  refine isStable_of_zpowers_swap_eq_top (eq_top_iff.mpr fun α _ ↦ ?_)
  rw [mem_zpowers_bipartiteDoubleCoverSwap_iff]
  rcases isEmpty_or_nonempty V with hE | ⟨⟨v₀⟩⟩
  · left; ext x; exact isEmptyElim x
  · rcases hα0 : α (.inl v₀) with u | u
    · left
      obtain rfl : u = v₀ := Subsingleton.elim u v₀
      have hinr : α (.inr u) = .inr u := by
        rcases hα1 : α (.inr u) with w | w
        · obtain rfl : w = u := Subsingleton.elim w u
          exact (Sum.inl_ne_inr (α.injective (hα0.trans hα1.symm))).elim
        · exact congrArg Sum.inr (Subsingleton.elim w u)
      ext (v | v) <;> rw [Subsingleton.elim v u]
      · exact hα0
      · exact hinr
    · right
      obtain rfl : u = v₀ := Subsingleton.elim u v₀
      have hinr : α (.inr u) = .inl u := by
        rcases hα1 : α (.inr u) with w | w
        · exact congrArg Sum.inl (Subsingleton.elim w u)
        · obtain rfl : w = u := Subsingleton.elim w u
          exact (Sum.inr_ne_inl (α.injective (hα1.trans hα0.symm))).elim
      ext (v | v) <;> rw [Subsingleton.elim v u]
      · exact hα0
      · exact hinr

/-- On a finite vertex type `V`, the complete graph `completeGraph V` is unstable if and only if
`Fintype.card V = 2`. -/
theorem not_isStable_completeGraph_iff [Fintype V] :
    ¬ (completeGraph V).IsStable ↔ Fintype.card V = 2 := by
  rcases lt_trichotomy (Fintype.card V) 2 with hlt | heq | hgt
  · exact ⟨fun hns ↦ (hns (isStable_completeGraph_of_card_le_one (by omega))).elim,
      fun h2 ↦ by omega⟩
  · refine ⟨fun _ ↦ heq, fun _ ↦ ?_⟩
    let e : V ≃ Fin 2 := Fintype.equivOfCardEq (by simpa using heq)
    exact fun hstab ↦
      not_isStable_completeGraph_fin_two ((Iso.completeGraph e).isStable_iff.mp hstab)
  · refine ⟨fun hns ↦ (hns ?_).elim, fun h2 ↦ by omega⟩
    let e := (Fintype.equivFin V).symm
    have h01 : (⟨0, by omega⟩ : Fin (Fintype.card V)) ≠ ⟨1, by omega⟩ := by simp
    have h02 : (⟨0, by omega⟩ : Fin (Fintype.card V)) ≠ ⟨2, by omega⟩ := by simp
    have h12 : (⟨1, by omega⟩ : Fin (Fintype.card V)) ≠ ⟨2, by omega⟩ := by simp
    exact isStable_completeGraph V
      ⟨e ⟨0, by omega⟩, e ⟨1, by omega⟩, e ⟨2, by omega⟩,
        e.injective.ne h01, e.injective.ne h02, e.injective.ne h12⟩

/-- For every `n : ℕ`, the complete graph `completeGraph (Fin n)` is unstable if and only if
`n = 2`. -/
theorem not_isStable_completeGraph_fin_iff (n : ℕ) :
    ¬ (completeGraph (Fin n)).IsStable ↔ n = 2 := by
  simpa using not_isStable_completeGraph_iff (V := Fin n)

/-- Joint non-vacuity witness for `mem_canonicalDoubleCoverAut_iff_forall_fiber` and
`isStable_iff_forall_aut_fiber`: `completeGraph (Fin 3)` is connected, non-bipartite, and stable.
-/
theorem completeGraph_fin_three_connected_not_isBipartite :
    (completeGraph (Fin 3)).Connected ∧ ¬ (completeGraph (Fin 3)).IsBipartite ∧
      (completeGraph (Fin 3)).IsStable := by
  have htri : EveryEdgeInTriangle (completeGraph (Fin 3)) := fun u v huv ↦ by
    fin_cases u <;> fin_cases v <;> first
      | exact (huv rfl).elim
      | exact ⟨0, by decide, by decide⟩
      | exact ⟨1, by decide, by decide⟩
      | exact ⟨2, by decide, by decide⟩
  refine ⟨connected_top, htri.not_isBipartite connected_top, ?_⟩
  exact isStable_completeGraph (Fin 3) ⟨0, 1, 2, by decide, by decide, by decide⟩

/-- Every bipartite graph with a nontrivial automorphism group is unstable. -/
theorem not_isStable_of_isBipartite_of_nontrivial_aut (hbip : X.IsBipartite)
    (haut : Nontrivial (X ≃g X)) : ¬ X.IsStable :=
  fun hstab ↦ not_subsingleton_iff_nontrivial.mpr haut
    (subsingleton_aut_of_isStable_of_isBipartite hbip hstab)

/-- Every disconnected graph on a nonempty vertex type is trivially unstable. -/
theorem isGraphTriviallyUnstable_of_not_connected [Nonempty V] (hconn : ¬ X.Connected) :
    X.IsGraphTriviallyUnstable :=
  isGraphTriviallyUnstable_iff.mpr
    ⟨not_isStable_of_not_connected hconn,
      fun hnu ↦ hconn (isGraphNontriviallyUnstable_iff.mp hnu).2.1⟩

/-- Every graph admitting twin vertices is trivially unstable. -/
theorem isGraphTriviallyUnstable_of_hasTwins (htw : X.HasTwins) :
    X.IsGraphTriviallyUnstable :=
  isGraphTriviallyUnstable_iff.mpr
    ⟨not_isStable_of_hasTwins htw,
      fun hnu ↦ (hasTwins_iff_not_isTwinFree X).mp htw
        (isGraphNontriviallyUnstable_iff.mp hnu).2.2.1⟩

/-- Every bipartite graph with a nontrivial automorphism group is trivially unstable. -/
theorem isGraphTriviallyUnstable_of_isBipartite_of_nontrivial_aut (hbip : X.IsBipartite)
    (haut : Nontrivial (X ≃g X)) : X.IsGraphTriviallyUnstable :=
  isGraphTriviallyUnstable_iff.mpr
    ⟨not_isStable_of_isBipartite_of_nontrivial_aut hbip haut,
      fun hnu ↦ (isGraphNontriviallyUnstable_iff.mp hnu).2.2.2 hbip⟩

end Preliminaries

/-! ### 3. Stability of `C_m ≀ K_2` and the Repaired Lexicographic-Product Family -/

section LexProdCounterexample

private lemma two_fin_ne_zero {m : ℕ} [NeZero m] (hm : 3 ≤ m) : (1 + 1 : Fin m) ≠ 0 := by
  intro h
  have hv := congrArg Fin.val h
  change (1 % m + 1 % m) % m = 0 at hv
  rw [Nat.mod_eq_of_lt (by omega : 1 < m), Nat.mod_eq_of_lt (by omega : 2 < m)] at hv
  omega

private lemma three_fin_ne_zero {m : ℕ} [NeZero m] (hm : 4 ≤ m) : (1 + 1 + 1 : Fin m) ≠ 0 := by
  intro h
  have hv := congrArg Fin.val h
  change ((1 % m + 1 % m) % m + 1 % m) % m = 0 at hv
  rw [Nat.mod_eq_of_lt (by omega : 1 < m), Nat.mod_eq_of_lt (by omega : 2 < m),
    Nat.mod_eq_of_lt (by omega : 3 < m)] at hv
  omega

private lemma four_fin_ne_zero {m : ℕ} [NeZero m] (hm : 5 ≤ m) :
    (1 + 1 + 1 + 1 : Fin m) ≠ 0 := by
  intro h
  have hv := congrArg Fin.val h
  change (((1 % m + 1 % m) % m + 1 % m) % m + 1 % m) % m = 0 at hv
  rw [Nat.mod_eq_of_lt (by omega : 1 < m), Nat.mod_eq_of_lt (by omega : 2 < m),
    Nat.mod_eq_of_lt (by omega : 3 < m), Nat.mod_eq_of_lt (by omega : 4 < m)] at hv
  omega

private lemma cycleGraph_not_triangle {m : ℕ} (hm : 4 ≤ m) {i j k : Fin m}
    (hij : (cycleGraph m).Adj i j) (hik : (cycleGraph m).Adj i k)
    (hjk : (cycleGraph m).Adj j k) : False := by
  have : NeZero m := ⟨by omega⟩
  have hne_ij : i ≠ j := hij.ne
  have hne_ik : i ≠ k := hik.ne
  have hne_jk : j ≠ k := hjk.ne
  rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hij with hj | hi <;>
    rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hik with hk | hi' <;>
      rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hjk with hjk1 | hjk2
  · exact hne_jk (hj.trans hk.symm)
  · exact hne_jk (hj.trans hk.symm)
  · exact three_fin_ne_zero hm <| add_left_cancel (a := i) <| by
      calc i + (1 + 1 + 1) = ((i + 1) + 1) + 1 := by abel
        _ = i + 0 := by rw [← hj, ← hjk1, ← hi', add_zero]
  · exact hne_ij (hi'.trans hjk2.symm)
  · exact hne_ik (hi.trans hjk1.symm)
  · exact three_fin_ne_zero hm <| add_left_cancel (a := j) <| by
      calc j + (1 + 1 + 1) = ((j + 1) + 1) + 1 := by abel
        _ = j + 0 := by rw [← hi, ← hk, ← hjk2, add_zero]
  · exact hne_jk (add_right_cancel (hi.symm.trans hi'))
  · exact hne_jk (add_right_cancel (hi.symm.trans hi'))

private lemma cycleGraph_common_neighbor_unique {m : ℕ} (hm : 5 ≤ m) {i j k₁ k₂ : Fin m}
    (hij : i ≠ j) (hi1 : (cycleGraph m).Adj i k₁) (hj1 : (cycleGraph m).Adj j k₁)
    (hi2 : (cycleGraph m).Adj i k₂) (hj2 : (cycleGraph m).Adj j k₂) : k₁ = k₂ := by
  have : NeZero m := ⟨by omega⟩
  have hmid : ∀ {k : Fin m}, (cycleGraph m).Adj i k → (cycleGraph m).Adj j k →
      (j = i + (1 + 1) ∧ k = i + 1) ∨ (i = j + (1 + 1) ∧ k = j + 1) := fun hi hj ↦ by
    rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hi with ha | ha <;>
      rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hj with hb | hb
    · exact (hij (add_right_cancel (ha.symm.trans hb))).elim
    · exact Or.inl ⟨by rw [hb, ha, add_assoc], ha⟩
    · exact Or.inr ⟨by rw [ha, hb, add_assoc], hb⟩
    · exact (hij (ha.trans hb.symm)).elim
  rcases hmid hi1 hj1 with ⟨hj_eq, hk1⟩ | ⟨hi_eq, hk1⟩ <;>
    rcases hmid hi2 hj2 with ⟨hj_eq', hk2⟩ | ⟨hi_eq', hk2⟩
  · exact hk1.trans hk2.symm
  · exact (four_fin_ne_zero hm <| add_left_cancel (a := i) <| by
      calc i + (1 + 1 + 1 + 1) = (i + (1 + 1)) + (1 + 1) := by abel
        _ = i + 0 := by rw [← hj_eq, ← hi_eq', add_zero]).elim
  · exact (four_fin_ne_zero hm <| add_left_cancel (a := i) <| by
      calc i + (1 + 1 + 1 + 1) = (i + (1 + 1)) + (1 + 1) := by abel
        _ = i + 0 := by rw [← hj_eq', ← hi_eq, add_zero]).elim
  · exact hk1.trans hk2.symm

private lemma not_three_distinct_in_pair {α : Type*} {p q x₁ x₂ x₃ : α}
    (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h23 : x₂ ≠ x₃)
    (hx1 : x₁ = p ∨ x₁ = q) (hx2 : x₂ = p ∨ x₂ = q) (hx3 : x₃ = p ∨ x₃ = q) : False := by
  rcases hx1 with rfl | rfl <;> rcases hx2 with h2 | h2 <;> rcases hx3 with h3 | h3
  · exact h12 h2.symm
  · exact h12 h2.symm
  · exact h13 h3.symm
  · exact h23 (h2.trans h3.symm)
  · exact h23 (h2.trans h3.symm)
  · exact h13 h3.symm
  · exact h12 h2.symm
  · exact h12 h2.symm

/-- Every vertex `a : Fin 2` is adjacent to `1 - a` in `completeGraph (Fin 2)`. -/
lemma fin_two_adj_flip (a : Fin 2) : (completeGraph (Fin 2)).Adj a (1 - a) := by
  fin_cases a <;> decide

private lemma fin_two_eq_flip_of_adj {a b : Fin 2} (h : (completeGraph (Fin 2)).Adj a b) :
    b = 1 - a := by
  change a ≠ b at h
  fin_cases a <;> fin_cases b <;> simp_all

private lemma same_fst_of_three_common_neighbors_cycle_k2 {m : ℕ} (hm : 5 ≤ m)
    {u v w₁ w₂ w₃ : Fin m × Fin 2}
    (h12 : w₁ ≠ w₂) (h13 : w₁ ≠ w₃) (h23 : w₂ ≠ w₃)
    (hu1 : ((cycleGraph m).lexProd (completeGraph (Fin 2))).Adj u w₁)
    (hv1 : ((cycleGraph m).lexProd (completeGraph (Fin 2))).Adj v w₁)
    (hu2 : ((cycleGraph m).lexProd (completeGraph (Fin 2))).Adj u w₂)
    (hv2 : ((cycleGraph m).lexProd (completeGraph (Fin 2))).Adj v w₂)
    (hu3 : ((cycleGraph m).lexProd (completeGraph (Fin 2))).Adj u w₃)
    (hv3 : ((cycleGraph m).lexProd (completeGraph (Fin 2))).Adj v w₃) : u.1 = v.1 := by
  by_contra hne
  by_cases hadj : (cycleGraph m).Adj u.1 v.1
  · have hmem : ∀ {w : Fin m × Fin 2},
        ((cycleGraph m).lexProd (completeGraph (Fin 2))).Adj u w →
        ((cycleGraph m).lexProd (completeGraph (Fin 2))).Adj v w →
        w = (u.1, 1 - u.2) ∨ w = (v.1, 1 - v.2) := fun {w} huw hvw ↦ by
      rcases lexProd_adj.mp huw with hcu | ⟨hequ, hku⟩ <;>
        rcases lexProd_adj.mp hvw with hcv | ⟨heqv, hkv⟩
      · exact (cycleGraph_not_triangle (by omega) hadj hcu hcv).elim
      · exact Or.inr (Prod.ext heqv.symm (fin_two_eq_flip_of_adj hkv))
      · exact Or.inl (Prod.ext hequ.symm (fin_two_eq_flip_of_adj hku))
      · exact (hne (hequ.trans heqv.symm)).elim
    exact not_three_distinct_in_pair h12 h13 h23 (hmem hu1 hv1) (hmem hu2 hv2) (hmem hu3 hv3)
  · have hfst : ∀ {w : Fin m × Fin 2},
        ((cycleGraph m).lexProd (completeGraph (Fin 2))).Adj u w →
        ((cycleGraph m).lexProd (completeGraph (Fin 2))).Adj v w →
        (cycleGraph m).Adj u.1 w.1 ∧ (cycleGraph m).Adj v.1 w.1 := fun {w} huw hvw ↦ by
      rcases lexProd_adj.mp huw with hcu | ⟨hequ, _⟩ <;>
        rcases lexProd_adj.mp hvw with hcv | ⟨heqv, _⟩
      · exact ⟨hcu, hcv⟩
      · exact (hadj (heqv ▸ hcu)).elim
      · exact (hadj ((hequ ▸ hcv).symm)).elim
      · exact (hne (hequ.trans heqv.symm)).elim
    have hc1 := hfst hu1 hv1; have hc2 := hfst hu2 hv2; have hc3 := hfst hu3 hv3
    have hk2 : w₂.1 = w₁.1 := cycleGraph_common_neighbor_unique hm hne hc2.1 hc2.2 hc1.1 hc1.2
    have hk3 : w₃.1 = w₁.1 := cycleGraph_common_neighbor_unique hm hne hc3.1 hc3.2 hc1.1 hc1.2
    have hpair : ∀ x : Fin m × Fin 2, x.1 = w₁.1 → x = (w₁.1, 0) ∨ x = (w₁.1, 1) :=
      fun ⟨a, b⟩ ha ↦ by subst ha; fin_cases b <;> simp
    exact not_three_distinct_in_pair h12 h13 h23
      (hpair w₁ rfl) (hpair w₂ hk2) (hpair w₃ hk3)

/-- The two-vertex complete graph `completeGraph (Fin 2)` is nontrivial, vertex-transitive,
twin-free, and bipartite, satisfying all literal hypotheses on `H` in the lexicographic-product
statement. -/
theorem completeGraph_fin_two_satisfies_lms_hypotheses :
    Nontrivial (Fin 2) ∧ (completeGraph (Fin 2)).IsVertexTransitive ∧
      (completeGraph (Fin 2)).IsTwinFree ∧ (completeGraph (Fin 2)).IsBipartite :=
  ⟨inferInstance, fun u v ↦ ⟨Iso.completeGraph (Equiv.swap u v), Equiv.swap_apply_left u v⟩,
    isTwinFree_completeGraph (Fin 2), ⟨Coloring.mk id fun h ↦ h⟩⟩

/-- For every `m ≥ 5`, the lexicographic product `(cycleGraph m).lexProd (completeGraph (Fin 2))`
is stable. -/
theorem isStable_cycleGraph_lexProd_completeGraph_fin_two {m : ℕ} (hm : 5 ≤ m) :
    ((cycleGraph m).lexProd (completeGraph (Fin 2))).IsStable := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
  set X := (cycleGraph (n + 2)).lexProd (completeGraph (Fin 2))
  have hconn_c : (cycleGraph (n + 2)).Connected := connected_cycleGraph_add_one
  have hconn : X.Connected := hconn_c.lexProd connected_top
  have hadj01 : (cycleGraph (n + 2)).Adj 0 1 := by
    simpa using TauCeti.cycleGraph_adj_add_one (by omega : 3 ≤ n + 2) (0 : Fin (n + 2))
  have htri_edge : EveryEdgeInTriangle X := fun ⟨i₁, a₁⟩ ⟨i₂, _⟩ hadj ↦ by
    rcases lexProd_adj.mp hadj with hcyc | ⟨heq, _⟩
    · exact ⟨(i₁, 1 - a₁), Or.inr ⟨rfl, fin_two_adj_flip a₁⟩, Or.inl hcyc.symm⟩
    · subst heq
      have hc : (cycleGraph (n + 2)).Adj i₁ (i₁ + 1) :=
        TauCeti.cycleGraph_adj_add_one (by omega) i₁
      exact ⟨(i₁ + 1, a₁), Or.inl hc, Or.inl hc⟩
  have hnb : ¬ X.IsBipartite :=
    htri_edge.not_isBipartite_of_adj (u := (0, 0)) (v := (1, 0)) (Or.inl hadj01)
  by_contra hns
  obtain ⟨g₁, g₂, hne, hpair⟩ := (X.not_isStable_iff_exists_pairAut hconn hnb).mp hns
  have hpres_fiber : ∀ {f₁ f₂ : Equiv.Perm (Fin (n + 2) × Fin 2)},
      X.IsDoubleCoverPairAut f₁ f₂ → ∀ i : Fin (n + 2), (f₁ (i, 0)).1 = (f₁ (i, 1)).1 := by
    intro f₁ f₂ hf i
    let w₁ : Fin (n + 2) × Fin 2 := (i - 1, 0)
    let w₂ : Fin (n + 2) × Fin 2 := (i - 1, 1)
    let w₃ : Fin (n + 2) × Fin 2 := (i + 1, 0)
    have hm1_ne_p1 : i - 1 ≠ i + 1 := fun h ↦
      two_fin_ne_zero (m := n + 2) (by omega) <| by
        calc (1 + 1 : Fin (n + 2)) = (i + 1) - (i - 1) := by abel
          _ = 0 := sub_eq_zero.mpr h.symm
    have hw12 : f₂ w₁ ≠ f₂ w₂ := f₂.injective.ne fun h ↦ Fin.zero_ne_one (congrArg Prod.snd h)
    have hw13 : f₂ w₁ ≠ f₂ w₃ := f₂.injective.ne fun h ↦ hm1_ne_p1 (congrArg Prod.fst h)
    have hw23 : f₂ w₂ ≠ f₂ w₃ := f₂.injective.ne fun h ↦ hm1_ne_p1 (congrArg Prod.fst h)
    have hadj_m1 : (cycleGraph (n + 2)).Adj i (i - 1) := by
      have h := TauCeti.cycleGraph_adj_add_one (by omega : 3 ≤ n + 2) (i - 1)
      rw [sub_add_cancel] at h
      exact h.symm
    have hadj_p1 : (cycleGraph (n + 2)).Adj i (i + 1) :=
      TauCeti.cycleGraph_adj_add_one (by omega : 3 ≤ n + 2) i
    exact same_fst_of_three_common_neighbors_cycle_k2 hm hw12 hw13 hw23
      ((hf (i, 0) w₁).mpr (Or.inl hadj_m1)) ((hf (i, 1) w₁).mpr (Or.inl hadj_m1))
      ((hf (i, 0) w₂).mpr (Or.inl hadj_m1)) ((hf (i, 1) w₂).mpr (Or.inl hadj_m1))
      ((hf (i, 0) w₃).mpr (Or.inl hadj_p1)) ((hf (i, 1) w₃).mpr (Or.inl hadj_p1))
  have hg2_fiber : ∀ j : Fin (n + 2), (g₂ (j, 0)).1 = (g₂ (j, 1)).1 := hpres_fiber hpair.symm
  refine hne (Equiv.ext fun ⟨i, a⟩ ↦ ?_)
  have h_not_adj_self : ¬ X.Adj (g₁ (i, a)) (g₂ (i, a)) :=
    fun h ↦ X.irrefl ((hpair (i, a) (i, a)).mp h)
  have h_adj_other : X.Adj (g₁ (i, a)) (g₂ (i, 1 - a)) :=
    (hpair (i, a) (i, 1 - a)).mpr (Or.inr ⟨rfl, fin_two_adj_flip a⟩)
  have hsame_g2 : (g₂ (i, a)).1 = (g₂ (i, 1 - a)).1 := by
    fin_cases a <;> [exact hg2_fiber i; exact (hg2_fiber i).symm]
  have hfst_eq : (g₁ (i, a)).1 = (g₂ (i, a)).1 := by
    by_contra hne_fst
    rcases lexProd_adj.mp h_adj_other with hcyc | ⟨heq_fst, _⟩
    · exact h_not_adj_self (Or.inl (hsame_g2.symm ▸ hcyc))
    · exact hne_fst (heq_fst.trans hsame_g2.symm)
  have hsnd_eq : (g₁ (i, a)).2 = (g₂ (i, a)).2 :=
    by_contra fun hne_snd ↦ h_not_adj_self (Or.inr ⟨hfst_eq, hne_snd⟩)
  exact Prod.ext hfst_eq hsnd_eq

/-- For `m = 8` and `H = completeGraph (Fin 2)`, the lexicographic product `C_8 ≀ K_2` is stable.
-/
theorem isStable_cycleGraph_eight_lexProd_completeGraph_fin_two :
    ((cycleGraph 8).lexProd (completeGraph (Fin 2))).IsStable :=
  isStable_cycleGraph_lexProd_completeGraph_fin_two (by decide)

/-- The lexicographic product `C_8 ≀ K_2` is not non-trivially unstable. -/
theorem not_isGraphNontriviallyUnstable_cycleGraph_eight_lexProd_k2 :
    ¬ ((cycleGraph 8).lexProd (completeGraph (Fin 2))).IsGraphNontriviallyUnstable :=
  fun h ↦ h.1 isStable_cycleGraph_eight_lexProd_completeGraph_fin_two

/-- Literal universal disproof of the unrepaired Proposition 3.1:
assuming only that `H` is a finite nontrivial vertex-transitive twin-free bipartite graph
and `8 ≤ m` does not imply that `(cycleGraph m).lexProd H` is non-trivially unstable. -/
theorem not_lms_counterexample_unrepaired :
    ¬ (∀ (W : Type) [Fintype W] [Nontrivial W] (H : SimpleGraph W),
      H.IsVertexTransitive → H.IsTwinFree → H.IsBipartite →
      ∀ m : ℕ, 8 ≤ m → ((cycleGraph m).lexProd H).IsGraphNontriviallyUnstable) := by
  intro h
  have h0 := completeGraph_fin_two_satisfies_lms_hypotheses
  exact not_isGraphNontriviallyUnstable_cycleGraph_eight_lexProd_k2
    (h (Fin 2) (completeGraph (Fin 2)) h0.2.1 h0.2.2.1 h0.2.2.2 8 le_rfl)

/-- Literal 5-conclusion universal disproof of the unrepaired Proposition 3.1. -/
theorem not_lms_counterexample_unrepaired_conj :
    ¬ (∀ (W : Type) [Fintype W] [Nontrivial W] (H : SimpleGraph W),
      H.IsVertexTransitive → H.IsTwinFree → H.IsBipartite →
      ∀ m : ℕ, 8 ≤ m →
        ((cycleGraph m).lexProd H).Connected ∧
        ((cycleGraph m).lexProd H).IsGraphNontriviallyUnstable ∧
        ((cycleGraph m).lexProd H).IsVertexTransitive ∧
        4 ≤ ((cycleGraph m).lexProd H).diam ∧
        EveryEdgeInTriangle ((cycleGraph m).lexProd H)) :=
  fun h ↦ not_lms_counterexample_unrepaired fun W _ _ H hvt htf hbip m hm ↦
    (h W H hvt htf hbip m hm).2.1

/-- Cyclic wraparound distance on `Fin n`. -/
def cycDist {n : ℕ} (i j : Fin n) : ℕ := min (j - i).val (i - j).val

private lemma cycDist_zero_step_le {n : ℕ} [NeZero n] (hn : 2 ≤ n) (x : Fin n) :
    min (x + 1).val (-(x + 1)).val ≤ min x.val (-x).val + 1 ∧
      min x.val (-x).val ≤ min (x + 1).val (-(x + 1)).val + 1 := by
  have hneg : ∀ y : Fin n, (-y).val = if y.val = 0 then 0 else n - y.val := fun y ↦ by
    rw [Fin.val_neg]; split_ifs with h1 h2 h2
    · rfl
    · exact (h2 (by simp [h1])).elim
    · exact (h1 (Fin.ext h2)).elim
    · rfl
  have hadd : (x + 1).val = if x.val + 1 < n then x.val + 1 else 0 := by
    rw [Fin.val_add, Fin.val_one' n, Nat.mod_eq_of_lt (by omega : 1 < n)]
    by_cases h : x.val + 1 < n
    · simp [h, Nat.mod_eq_of_lt h]
    · have hlast : x.val + 1 = n := by omega
      simp [hlast]
  rw [hneg x, hneg (x + 1), hadd]
  by_cases h : x.val + 1 < n
  · have hne : x.val + 1 ≠ 0 := by omega
    simp only [h, hne, ↓reduceIte]
    by_cases hx0 : x.val = 0 <;> simp only [hx0, ↓reduceIte] <;> omega
  · have hlast : x.val + 1 = n := by omega
    have hx0 : x.val ≠ 0 := by omega
    simp only [h, hx0, ↓reduceIte]; omega

private lemma cycDist_le_walk_length {n : ℕ} (hn : 2 ≤ n) {i j : Fin n}
    (w : (cycleGraph n).Walk i j) : cycDist i j ≤ w.length := by
  have : NeZero n := ⟨by omega⟩
  induction w with
  | nil => simp [cycDist]
  | @cons a b c hadj w' ih =>
    rw [Walk.length_cons]
    rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with rfl | rfl
    · have h := (cycDist_zero_step_le hn (c - (a + 1))).1
      have hsub : c - (a + 1) + 1 = c - a := by abel
      have hneg1 : -(c - a) = a - c := by abel
      have hneg2 : -(c - (a + 1)) = a + 1 - c := by abel
      rw [hsub, hneg1, hneg2] at h
      exact h.trans (Nat.add_le_add_right ih 1)
    · have h := (cycDist_zero_step_le hn (c - (b + 1))).2
      have hsub : c - (b + 1) + 1 = c - b := by abel
      have hneg1 : -(c - b) = b - c := by abel
      have hneg2 : -(c - (b + 1)) = b + 1 - c := by abel
      rw [hsub, hneg1, hneg2] at h
      exact h.trans (Nat.add_le_add_right ih 1)

private lemma exists_walk_cycleGraph_add_nat {n : ℕ} [NeZero n] (hn : 3 ≤ n) :
    ∀ (k : ℕ) (i : Fin n), ∃ w : (cycleGraph n).Walk i (i + Fin.ofNat n k), w.length = k
  | 0, i => ⟨Walk.nil.copy rfl (by ext; simp), by simp⟩
  | k + 1, i => by
    obtain ⟨w', hw'⟩ := exists_walk_cycleGraph_add_nat hn k (i + 1)
    have hadj : (cycleGraph n).Adj i (i + 1) := TauCeti.cycleGraph_adj_add_one hn i
    have hEq : i + 1 + Fin.ofNat n k = i + Fin.ofNat n (k + 1) := by
      rw [add_assoc]; congr 1; ext
      simp only [Fin.val_add, Fin.val_ofNat, Fin.val_one' n, Nat.mod_eq_of_lt (by omega : 1 < n),
        Nat.add_mod_mod, Nat.add_comm 1 k]
    exact ⟨(Walk.cons hadj w').copy rfl hEq, by simp [hw']⟩

/-- Extended distance in `cycleGraph n` for `3 ≤ n` equals `cycDist`. -/
lemma edist_cycleGraph_of_three_le {n : ℕ} (hn : 3 ≤ n) (i j : Fin n) :
    (cycleGraph n).edist i j = cycDist i j := by
  have : NeZero n := ⟨by omega⟩
  refine le_antisymm ?_ (le_iInf fun w ↦ Nat.cast_le.mpr (cycDist_le_walk_length (by omega) w))
  have h1 : (cycleGraph n).edist i j ≤ (j - i).val := by
    obtain ⟨w, hw⟩ := exists_walk_cycleGraph_add_nat hn (j - i).val i
    have hEq : i + Fin.ofNat n (j - i).val = j := by
      have hfin : Fin.ofNat n (j - i).val = j - i := by ext; simp
      rw [hfin, add_sub_cancel]
    exact (edist_le (w.copy rfl hEq)).trans_eq (by simp [hw])
  have h2 : (cycleGraph n).edist i j ≤ (i - j).val := by
    obtain ⟨w, hw⟩ := exists_walk_cycleGraph_add_nat hn (i - j).val j
    have hEq : j + Fin.ofNat n (i - j).val = i := by
      have hfin : Fin.ofNat n (i - j).val = i - j := by ext; simp
      rw [hfin, add_sub_cancel]
    exact (edist_le (w.copy rfl hEq).reverse).trans_eq (by simp [hw])
  exact le_min h1 h2

/-- Distance in `cycleGraph n` for `3 ≤ n` equals `cycDist`. -/
lemma dist_cycleGraph_of_three_le {n : ℕ} (hn : 3 ≤ n) (i j : Fin n) :
    (cycleGraph n).dist i j = cycDist i j := by
  rw [SimpleGraph.dist, edist_cycleGraph_of_three_le hn, ENat.toNat_natCast]

/-- For `8 ≤ m`, `cycleGraph m` has diameter at least `4`. -/
lemma four_le_diam_cycleGraph {m : ℕ} (hm : 8 ≤ m) :
    4 ≤ (cycleGraph m).diam := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
  have hconn : (cycleGraph (n + 2)).Connected := connected_cycleGraph_add_one
  let u : Fin (n + 2) := ⟨0, by omega⟩
  let v : Fin (n + 2) := ⟨4, by omega⟩
  have hd : (cycleGraph (n + 2)).dist u v = 4 := by
    rw [dist_cycleGraph_of_three_le (by omega) u v]
    have hvu : v - u = v := sub_eq_self.mpr rfl
    have huv : u - v = -v := by simp [u]
    have hv_ne0 : v ≠ 0 := fun h ↦ by have := congrArg Fin.val h; simp [v] at this
    have h2 : (-v).val = n + 2 - 4 := by
      rw [Fin.val_neg]; simp only [hv_ne0, ↓reduceIte, v]
    simp only [cycDist, hvu, huv, h2, v]
    omega
  exact hd ▸ dist_le_diam (connected_iff_ediam_ne_top.mp hconn)

private lemma exists_three_distinct_of_isTwinFree_ne_top {W : Type*} [Nontrivial W]
    {H : SimpleGraph W} (htf : H.IsTwinFree) (hne_top : H ≠ ⊤) :
    ∃ a b c : W, a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne W
  by_contra hno; push Not at hno
  have htwo : ∀ w : W, w = a ∨ w = b := fun w ↦
    (eq_or_ne w a).imp_right fun hwa ↦ (hno a b w hab hwa.symm).symm
  obtain ⟨x, y, hxy, hnadj⟩ := ne_top_iff_exists_not_adj.mp hne_top
  have hab_nadj : ¬ H.Adj a b := by
    rcases htwo x with rfl | rfl <;> rcases htwo y with rfl | rfl
    · exact (hxy rfl).elim
    · exact hnadj
    · exact fun h ↦ hnadj h.symm
    · exact (hxy rfl).elim
  refine hab (htf <| Set.ext fun z ↦ ?_)
  simp only [mem_neighborSet]
  rcases htwo z with rfl | rfl
  · exact ⟨fun h ↦ (H.irrefl h).elim, fun h ↦ (hab_nadj h.symm).elim⟩
  · exact ⟨fun h ↦ (hab_nadj h).elim, fun h ↦ (H.irrefl h).elim⟩

private lemma exists_adj_of_isVertexTransitive_isTwinFree {W : Type*} [Nontrivial W]
    {H : SimpleGraph W} (hvt : H.IsVertexTransitive) (htf : H.IsTwinFree) (w : W) :
    ∃ z : W, H.Adj w z := by
  by_contra hno; push Not at hno
  obtain ⟨a, b, hab⟩ := exists_pair_ne W
  have hiso_all : ∀ x y : W, ¬ H.Adj x y := fun x y hxy ↦ by
    obtain ⟨φ, hφ⟩ := hvt x w
    exact hno (φ y) (hφ ▸ φ.map_adj_iff.mpr hxy)
  refine hab (htf <| Set.ext fun z ↦ ?_)
  simp only [mem_neighborSet]
  exact ⟨fun h ↦ (hiso_all a z h).elim, fun h ↦ (hiso_all b z h).elim⟩

private lemma exists_colorPreserving_aut_of_three {W : Type*} {H : SimpleGraph W}
    (hvt : H.IsVertexTransitive) (hbip : H.IsBipartite)
    (h3 : ∃ a b c : W, a ≠ b ∧ a ≠ c ∧ b ≠ c) :
    ∃ (c : H.Coloring Bool) (φ : H ≃g H), φ ≠ 1 ∧ ∀ w : W, c (φ w) = c w := by
  classical
  obtain ⟨c₀'⟩ := hbip
  let c₀ : H.Coloring Bool := H.recolorOfEquiv finTwoEquiv c₀'
  by_cases hpre : H.Preconnected
  · obtain ⟨a, b, d, hab, had, hbd⟩ := h3
    obtain ⟨ψb, hψb⟩ := hvt a b
    obtain ⟨ψd, hψd⟩ := hvt a d
    rcases Coloring.eq_or_eq_recolorOfEquiv_boolNot hpre c₀ (c₀.comp ψb.toHom) with hb_eq | hb_not
    · exact ⟨c₀, ψb, fun h1 ↦ hab ((DFunLike.congr_fun h1 a).symm.trans hψb),
        fun w ↦ DFunLike.congr_fun hb_eq w⟩
    · rcases Coloring.eq_or_eq_recolorOfEquiv_boolNot hpre c₀ (c₀.comp ψd.toHom) with
        hd_eq | hd_not
      · exact ⟨c₀, ψd, fun h1 ↦ had ((DFunLike.congr_fun h1 a).symm.trans hψd),
          fun w ↦ DFunLike.congr_fun hd_eq w⟩
      · refine ⟨c₀, ψb⁻¹ * ψd, fun h1 ↦ hbd ?_, fun w ↦ ?_⟩
        · have ha := congrArg ψb (DFunLike.congr_fun h1 a)
          change ψb (ψb.symm (ψd a)) = ψb a at ha
          rw [ψb.apply_symm_apply, hψd, hψb] at ha
          exact ha.symm
        · have h1 : c₀ (ψb ((ψb⁻¹ * ψd) w)) = !(c₀ ((ψb⁻¹ * ψd) w)) :=
            DFunLike.congr_fun hb_not ((ψb⁻¹ * ψd) w)
          have h2 : ψb ((ψb⁻¹ * ψd) w) = ψd w := ψb.apply_symm_apply (ψd w)
          have h3' : c₀ (ψd w) = !(c₀ w) := DFunLike.congr_fun hd_not w
          rw [h2, h3'] at h1
          exact Bool.not_inj h1.symm
  · rw [Preconnected] at hpre; push Not at hpre
    obtain ⟨u₁, u₂, hnr⟩ := hpre
    obtain ⟨ψ, hψ⟩ := hvt u₁ u₂
    let C₁ : Set W := {w | H.Reachable u₁ w}
    let C₂ : Set W := {w | H.Reachable u₂ w}
    have hdisj : ∀ {w : W}, w ∈ C₁ → w ∈ C₂ → False := fun hw1 hw2 ↦ hnr (hw1.trans hw2.symm)
    have hmap1 : ∀ {w : W}, w ∈ C₁ → ψ w ∈ C₂ := fun {w} hw1 ↦ by
      have hr : H.Reachable (ψ u₁) (ψ w) := hw1.map ψ.toHom
      rwa [hψ] at hr
    have hmap2 : ∀ {w : W}, w ∈ C₂ → ψ.symm w ∈ C₁ := fun {w} hw2 ↦ by
      have hr : H.Reachable (ψ.symm u₂) (ψ.symm w) := hw2.map ψ.symm.toHom
      rwa [← hψ, ψ.symm_apply_apply] at hr
    have hclosed1 : ∀ {x y : W}, H.Adj x y → (x ∈ C₁ ↔ y ∈ C₁) := fun hadj ↦
      ⟨fun hx ↦ hx.trans hadj.reachable, fun hy ↦ hy.trans hadj.symm.reachable⟩
    have hclosed2 : ∀ {x y : W}, H.Adj x y → (x ∈ C₂ ↔ y ∈ C₂) := fun hadj ↦
      ⟨fun hx ↦ hx.trans hadj.reachable, fun hy ↦ hy.trans hadj.symm.reachable⟩
    let τFun : W → W := fun w ↦ if w ∈ C₁ then ψ w else if w ∈ C₂ then ψ.symm w else w
    have hτ_inv : Function.Involutive τFun := fun w ↦ by
      by_cases hw1 : w ∈ C₁
      · have hψ2 : ψ w ∈ C₂ := hmap1 hw1
        have hψ1 : ψ w ∉ C₁ := fun h ↦ hdisj h hψ2
        simp [τFun, hw1, hψ1, hψ2]
      · by_cases hw2 : w ∈ C₂
        · simp [τFun, hw1, hw2, hmap2 hw2]
        · simp [τFun, hw1, hw2]
    have hτ_rel : ∀ x y : W, H.Adj (τFun x) (τFun y) ↔ H.Adj x y := fun x y ↦ by
      by_cases hx1 : x ∈ C₁ <;> by_cases hy1 : y ∈ C₁
      · simp [τFun, hx1, hy1, ψ.map_rel_iff]
      · have hxy : ¬ H.Adj x y := fun h ↦ hy1 ((hclosed1 h).mp hx1)
        by_cases hy2 : y ∈ C₂
        · have hτx : τFun x = ψ x := by simp [τFun, hx1]
          have hτy : τFun y = ψ.symm y := by simp [τFun, hy1, hy2]
          rw [hτx, hτy]
          exact ⟨fun h ↦ (hdisj (hmap2 hy2) ((hclosed2 h).mp (hmap1 hx1))).elim,
            fun h ↦ (hxy h).elim⟩
        · have hτx : τFun x = ψ x := by simp [τFun, hx1]
          have hτy : τFun y = y := by simp [τFun, hy1, hy2]
          rw [hτx, hτy]
          exact ⟨fun h ↦ (hy2 ((hclosed2 h).mp (hmap1 hx1))).elim, fun h ↦ (hxy h).elim⟩
      · have hxy : ¬ H.Adj x y := fun h ↦ hx1 ((hclosed1 h).mpr hy1)
        by_cases hx2 : x ∈ C₂
        · have hτx : τFun x = ψ.symm x := by simp [τFun, hx1, hx2]
          have hτy : τFun y = ψ y := by simp [τFun, hy1]
          rw [hτx, hτy]
          exact ⟨fun h ↦ (hdisj (hmap2 hx2) ((hclosed2 h).mpr (hmap1 hy1))).elim,
            fun h ↦ (hxy h).elim⟩
        · have hτx : τFun x = x := by simp [τFun, hx1, hx2]
          have hτy : τFun y = ψ y := by simp [τFun, hy1]
          rw [hτx, hτy]
          exact ⟨fun h ↦ (hx2 ((hclosed2 h).mpr (hmap1 hy1))).elim, fun h ↦ (hxy h).elim⟩
      · by_cases hx2 : x ∈ C₂ <;> by_cases hy2 : y ∈ C₂
        · simp [τFun, hx1, hy1, hx2, hy2, ψ.symm.map_rel_iff]
        · have hxy : ¬ H.Adj x y := fun h ↦ hy2 ((hclosed2 h).mp hx2)
          have hτx : τFun x = ψ.symm x := by simp [τFun, hx1, hx2]
          have hτy : τFun y = y := by simp [τFun, hy1, hy2]
          rw [hτx, hτy]
          exact ⟨fun h ↦ (hy1 ((hclosed1 h).mp (hmap2 hx2))).elim, fun h ↦ (hxy h).elim⟩
        · have hxy : ¬ H.Adj x y := fun h ↦ hx2 ((hclosed2 h).mpr hy2)
          have hτx : τFun x = x := by simp [τFun, hx1, hx2]
          have hτy : τFun y = ψ.symm y := by simp [τFun, hy1, hy2]
          rw [hτx, hτy]
          exact ⟨fun h ↦ (hx1 ((hclosed1 h).mpr (hmap2 hy2))).elim, fun h ↦ (hxy h).elim⟩
        · simp [τFun, hx1, hy1, hx2, hy2]
    let τ : H ≃g H :=
      { toEquiv := ⟨τFun, τFun, hτ_inv, hτ_inv⟩
        map_rel_iff' := fun {x y} ↦ hτ_rel x y }
    let cFun : W → Bool := fun w ↦ if w ∈ C₂ then c₀ (ψ.symm w) else c₀ w
    let c : H.Coloring Bool := Coloring.mk cFun fun {x y} hadj ↦ by
      by_cases hx2 : x ∈ C₂
      · have hy2 : y ∈ C₂ := (hclosed2 hadj).mp hx2
        simp only [cFun, hx2, hy2, ↓reduceIte]
        exact c₀.valid (ψ.symm.map_rel_iff.mpr hadj)
      · have hy2 : y ∉ C₂ := fun h ↦ hx2 ((hclosed2 hadj).mpr h)
        simp only [cFun, hx2, hy2, ↓reduceIte]
        exact c₀.valid hadj
    refine ⟨c, τ, fun h1 ↦ ?_, fun w ↦ ?_⟩
    · have hu : τFun u₁ = u₁ := DFunLike.congr_fun h1 u₁
      have hu_in1 : u₁ ∈ C₁ := Reachable.refl u₁
      have hτu : τFun u₁ = u₂ := by simp [τFun, hu_in1, hψ]
      have hu2_eq : u₂ = u₁ := hτu.symm.trans hu
      exact hdisj (hu2_eq.symm ▸ hu_in1) (Reachable.refl u₂)
    · change cFun (τFun w) = cFun w
      by_cases hw1 : w ∈ C₁
      · have hψ2 : ψ w ∈ C₂ := hmap1 hw1
        have hnw2 : w ∉ C₂ := fun h ↦ hdisj hw1 h
        simp [τFun, cFun, hw1, hψ2, hnw2]
      · by_cases hw2 : w ∈ C₂
        · have hψ1 : ψ.symm w ∈ C₁ := hmap2 hw2
          have hnw2 : ψ.symm w ∉ C₂ := fun h ↦ hdisj hψ1 h
          simp [τFun, cFun, hw1, hw2, hnw2]
        · simp [τFun, cFun, hw1, hw2]

private lemma exists_nondiagonal_pairAut_of_colorPreserving {W : Type*} {H : SimpleGraph W}
    (c : H.Coloring Bool) (φ : H ≃g H) (hφ_ne : φ ≠ 1) (hpres : ∀ w : W, c (φ w) = c w) :
    ∃ g₁ g₂ : Equiv.Perm W, g₁ ≠ g₂ ∧ H.IsDoubleCoverPairAut g₁ g₂ := by
  have hpres_symm : ∀ w : W, c (φ.symm w) = c w := fun w ↦ by
    have h := hpres (φ.symm w)
    rw [φ.apply_symm_apply] at h
    exact h.symm
  let g₁ : Equiv.Perm W :=
    { toFun := fun w ↦ if c w then w else φ w
      invFun := fun w ↦ if c w then w else φ.symm w
      left_inv := fun w ↦ by cases hcw : c w <;> simp [hcw, hpres]
      right_inv := fun w ↦ by cases hcw : c w <;> simp [hcw, hpres_symm] }
  let g₂ : Equiv.Perm W :=
    { toFun := fun w ↦ if c w then φ w else w
      invFun := fun w ↦ if c w then φ.symm w else w
      left_inv := fun w ↦ by cases hcw : c w <;> simp [hcw, hpres]
      right_inv := fun w ↦ by cases hcw : c w <;> simp [hcw, hpres_symm] }
  have hne : g₁ ≠ g₂ := fun heq ↦ hφ_ne <| RelIso.ext fun w ↦ by
    have hw := DFunLike.congr_fun heq w
    cases hcw : c w
    · simpa [g₁, g₂, hcw] using hw
    · simpa [g₁, g₂, hcw] using hw.symm
  refine ⟨g₁, g₂, hne, fun u v ↦ ?_⟩
  have hc1 : ∀ w, c (g₁ w) = c w := fun w ↦ by cases hcw : c w <;> simp [g₁, hcw, hpres]
  have hc2 : ∀ w, c (g₂ w) = c w := fun w ↦ by cases hcw : c w <;> simp [g₂, hcw, hpres]
  cases hcu : c u <;> cases hcv : c v
  · exact ⟨fun h ↦ absurd ((hc1 u).trans (hcu.trans (hcv.symm.trans (hc2 v).symm))) (c.valid h),
      fun h ↦ absurd (hcu.trans hcv.symm) (c.valid h)⟩
  · simp [g₁, g₂, hcu, hcv, φ.map_rel_iff]
  · simp [g₁, g₂, hcu, hcv]
  · exact ⟨fun h ↦ absurd ((hc1 u).trans (hcu.trans (hcv.symm.trans (hc2 v).symm))) (c.valid h),
      fun h ↦ absurd (hcu.trans hcv.symm) (c.valid h)⟩

private lemma not_isStable_lexProd_of_exists_pairAut {V W : Type*} [Nonempty V]
    (G : SimpleGraph V) {H : SimpleGraph W} {g₁ g₂ : Equiv.Perm W} (hne : g₁ ≠ g₂)
    (hpair : H.IsDoubleCoverPairAut g₁ g₂) : ¬ (G.lexProd H).IsStable := by
  classical
  obtain ⟨v₀⟩ := ‹Nonempty V›
  let G₁ : Equiv.Perm (V × W) :=
    { toFun := fun p ↦ if p.1 = v₀ then (p.1, g₁ p.2) else p
      invFun := fun p ↦ if p.1 = v₀ then (p.1, g₁.symm p.2) else p
      left_inv := fun ⟨v, w⟩ ↦ by by_cases hv : v = v₀ <;> simp [hv]
      right_inv := fun ⟨v, w⟩ ↦ by by_cases hv : v = v₀ <;> simp [hv] }
  let G₂ : Equiv.Perm (V × W) :=
    { toFun := fun p ↦ if p.1 = v₀ then (p.1, g₂ p.2) else p
      invFun := fun p ↦ if p.1 = v₀ then (p.1, g₂.symm p.2) else p
      left_inv := fun ⟨v, w⟩ ↦ by by_cases hv : v = v₀ <;> simp [hv]
      right_inv := fun ⟨v, w⟩ ↦ by by_cases hv : v = v₀ <;> simp [hv] }
  have hGne : G₁ ≠ G₂ := fun heq ↦ hne <| Equiv.ext fun w ↦ by
    have hw := DFunLike.congr_fun heq (v₀, w)
    simpa [G₁, G₂] using congrArg Prod.snd hw
  have hGpair : (G.lexProd H).IsDoubleCoverPairAut G₁ G₂ := fun ⟨u₁, w₁⟩ ⟨u₂, w₂⟩ ↦ by
    have hf1 : (G₁ (u₁, w₁)).1 = u₁ := by by_cases h : u₁ = v₀ <;> simp [G₁, h]
    have hf2 : (G₂ (u₂, w₂)).1 = u₂ := by by_cases h : u₂ = v₀ <;> simp [G₂, h]
    by_cases hu : u₁ = u₂
    · subst hu
      by_cases hv : u₁ = v₀
      · subst hv; simpa [G₁, G₂] using hpair w₁ w₂
      · simp [G₁, G₂, hv]
    · simp [lexProd_adj, hf1, hf2, hu]
  exact not_isStable_of_exists_pairAut hGne hGpair

/-- **Repaired Lauri–Mizzi–Scapellato lexicographic-product construction**: for any nontrivial
vertex-transitive twin-free bipartite graph `H` that is not complete (`H ≠ ⊤`, excluding `K_2`)
and any `m ≥ 8`, the lexicographic product `(cycleGraph m).lexProd H` is connected, non-trivially
unstable, and vertex-transitive, has diameter at least `4`, and has every edge on a triangle. -/
theorem lms_counterexample_repaired {W : Type*} [Nontrivial W] {H : SimpleGraph W}
    (hvt : H.IsVertexTransitive) (htf : H.IsTwinFree) (hbip : H.IsBipartite)
    (hnot_top : H ≠ ⊤) {m : ℕ} (hm : 8 ≤ m) :
    ((cycleGraph m).lexProd H).Connected ∧
      ((cycleGraph m).lexProd H).IsGraphNontriviallyUnstable ∧
      ((cycleGraph m).lexProd H).IsVertexTransitive ∧
      4 ≤ ((cycleGraph m).lexProd H).diam ∧
      EveryEdgeInTriangle ((cycleGraph m).lexProd H) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
  set X := (cycleGraph (n + 2)).lexProd H
  have : Nontrivial (Fin (n + 2)) := ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩
  have hconn_c : (cycleGraph (n + 2)).Connected := connected_cycleGraph_add_one
  have hconn : X.Connected := hconn_c.lexProd_of_nontrivial H
  have hvt_X : X.IsVertexTransitive := fun ⟨i₁, w₁⟩ ⟨i₂, w₂⟩ ↦ by
    obtain ⟨φ₁, hφ₁⟩ := isVertexTransitive_cycleGraph (n + 2) i₁ i₂
    obtain ⟨φ₂, hφ₂⟩ := hvt w₁ w₂
    exact ⟨Iso.lexProdCongr φ₁ φ₂, Prod.ext hφ₁ hφ₂⟩
  have hdiam_c : 4 ≤ (cycleGraph (n + 2)).diam := four_le_diam_cycleGraph hm
  have hdiam_X : 4 ≤ X.diam := by
    rw [diam_lexProd_of_two_le_diam hconn_c (by omega) H]
    exact hdiam_c
  have htri_X : EveryEdgeInTriangle X := fun ⟨i₁, w₁⟩ ⟨i₂, _⟩ hadj ↦ by
    rcases lexProd_adj.mp hadj with hcyc | ⟨heq, _⟩
    · obtain ⟨z, hz⟩ := exists_adj_of_isVertexTransitive_isTwinFree hvt htf w₁
      exact ⟨(i₁, z), Or.inr ⟨rfl, hz⟩, Or.inl hcyc.symm⟩
    · subst heq
      have hc : (cycleGraph (n + 2)).Adj i₁ (i₁ + 1) :=
        TauCeti.cycleGraph_adj_add_one (by omega) i₁
      exact ⟨(i₁ + 1, w₁), Or.inl hc, Or.inl hc⟩
  have htf_X : X.IsTwinFree := by
    rw [isTwinFree_iff]
    rintro ⟨i₁, w₁⟩ ⟨i₂, w₂⟩ hN
    by_cases hi : i₁ = i₂
    · subst hi
      refine Prod.ext rfl (htf <| Set.ext fun z ↦ ?_)
      simpa [X, mem_neighborSet] using Set.ext_iff.mp hN (i₁, z)
    · exfalso
      by_cases hadj : (cycleGraph (n + 2)).Adj i₁ i₂
      · have hset : (cycleGraph (n + 2)).neighborSet i₁ = {i₁ - 1, i₁ + 1} :=
          cycleGraph_neighborSet
        have hm1_ne_p1 : (i₁ - 1 : Fin (n + 2)) ≠ i₁ + 1 := fun h ↦
          two_fin_ne_zero (m := n + 2) (by omega) <| by
            calc (1 + 1 : Fin (n + 2)) = (i₁ + 1) - (i₁ - 1) := by abel
              _ = 0 := sub_eq_zero.mpr h.symm
        obtain ⟨k, hk_adj, hk_ne⟩ : ∃ k : Fin (n + 2),
            (cycleGraph (n + 2)).Adj i₁ k ∧ k ≠ i₂ := by
          by_cases h1 : i₁ - 1 = i₂
          · refine ⟨i₁ + 1, ?_, fun h2 ↦ hm1_ne_p1 (h1.trans h2.symm)⟩
            change i₁ + 1 ∈ (cycleGraph (n + 2)).neighborSet i₁
            rw [hset]; exact Set.mem_insert_of_mem _ rfl
          · refine ⟨i₁ - 1, ?_, h1⟩
            change i₁ - 1 ∈ (cycleGraph (n + 2)).neighborSet i₁
            rw [hset]; exact Set.mem_insert _ _
        have hmem_k : (k, w₁) ∈ X.neighborSet (i₂, w₂) := hN ▸ Or.inl hk_adj
        have hadj_2k : (cycleGraph (n + 2)).Adj i₂ k := by
          rcases lexProd_adj.mp hmem_k with hc | ⟨heq, _⟩
          · exact hc
          · exact (hk_ne heq.symm).elim
        exact cycleGraph_not_triangle (by omega) hadj hk_adj hadj_2k
      · have htf_c : (cycleGraph (n + 2)).IsTwinFree :=
          (isTwinFree_cycleGraph_iff (by omega)).mpr (by omega)
        refine hi (htf_c <| Set.ext fun k ↦ ?_)
        simp only [mem_neighborSet]
        constructor
        · intro hik
          have hmem : (k, w₁) ∈ X.neighborSet (i₂, w₂) := hN ▸ Or.inl hik
          rcases lexProd_adj.mp hmem with h2k | ⟨heq, _⟩
          · exact h2k
          · change i₂ = k at heq
            exact (hadj (heq ▸ hik)).elim
        · intro h2k
          have hmem : (k, w₂) ∈ X.neighborSet (i₁, w₁) := hN.symm ▸ Or.inl h2k
          rcases lexProd_adj.mp hmem with hik | ⟨heq, _⟩
          · exact hik
          · change i₁ = k at heq
            exact (hadj ((heq ▸ h2k).symm)).elim
  have h3 : ∃ a b c : W, a ≠ b ∧ a ≠ c ∧ b ≠ c :=
    exists_three_distinct_of_isTwinFree_ne_top htf hnot_top
  obtain ⟨c, φ, hφ_ne, hpres⟩ := exists_colorPreserving_aut_of_three hvt hbip h3
  obtain ⟨g₁, g₂, hgne, hgpair⟩ := exists_nondiagonal_pairAut_of_colorPreserving c φ hφ_ne hpres
  have hns_X : ¬ X.IsStable :=
    not_isStable_lexProd_of_exists_pairAut (cycleGraph (n + 2)) hgne hgpair
  have hnb_X : ¬ X.IsBipartite := htri_X.not_isBipartite hconn
  exact ⟨hconn, ⟨hns_X, hconn, htf_X, hnb_X⟩, hvt_X, hdiam_X, htri_X⟩

/-- Finite-cardinality form of the repaired Lauri–Mizzi–Scapellato construction: if `H` is a
finite vertex-transitive twin-free bipartite graph with `3 ≤ Fintype.card W` and `8 ≤ m`, then
`(cycleGraph m).lexProd H` is connected, non-trivially unstable, and vertex-transitive, has
diameter at least `4`, and has every edge on a triangle. -/
theorem lms_counterexample_of_three_le_card {W : Type*} [Fintype W] {H : SimpleGraph W}
    (hcard : 3 ≤ Fintype.card W) (hvt : H.IsVertexTransitive) (htf : H.IsTwinFree)
    (hbip : H.IsBipartite) {m : ℕ} (hm : 8 ≤ m) :
    ((cycleGraph m).lexProd H).Connected ∧
      ((cycleGraph m).lexProd H).IsGraphNontriviallyUnstable ∧
      ((cycleGraph m).lexProd H).IsVertexTransitive ∧
      4 ≤ ((cycleGraph m).lexProd H).diam ∧
      EveryEdgeInTriangle ((cycleGraph m).lexProd H) := by
  have : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hnot_top : H ≠ ⊤ := by
    rintro rfl
    let e := (Fintype.equivFin W).symm
    let a := e ⟨0, by omega⟩; let b := e ⟨1, by omega⟩; let d := e ⟨2, by omega⟩
    have hab : a ≠ b := e.injective.ne (by simp)
    have had : a ≠ d := e.injective.ne (by simp)
    have hbd : b ≠ d := e.injective.ne (by simp)
    obtain ⟨c⟩ := hbip
    have h1 : (c a).val ≠ (c b).val := fun h ↦ c.valid hab (Fin.ext h)
    have h2 : (c a).val ≠ (c d).val := fun h ↦ c.valid had (Fin.ext h)
    have h3 : (c b).val ≠ (c d).val := fun h ↦ c.valid hbd (Fin.ext h)
    have ca := (c a).isLt; have cb := (c b).isLt; have cd := (c d).isLt
    omega
  exact lms_counterexample_repaired hvt htf hbip hnot_top hm

/-- Complete dichotomy for finite nontrivial vertex-transitive twin-free bipartite factors `H` and
`8 ≤ m`: `(cycleGraph m).lexProd H` is non-trivially unstable if and only if
`3 ≤ Fintype.card W` (the unique stable case being `Fintype.card W = 2`, i.e., `H ≃g K_2`). -/
theorem isGraphNontriviallyUnstable_cycleGraph_lexProd_iff {W : Type*} [Fintype W] [Nontrivial W]
    {H : SimpleGraph W} (hvt : H.IsVertexTransitive) (htf : H.IsTwinFree) (hbip : H.IsBipartite)
    {m : ℕ} (hm : 8 ≤ m) :
    ((cycleGraph m).lexProd H).IsGraphNontriviallyUnstable ↔ 3 ≤ Fintype.card W := by
  refine ⟨fun hnu ↦ ?_,
    fun hcard ↦ (lms_counterexample_of_three_le_card hcard hvt htf hbip hm).2.1⟩
  by_contra hlt
  have h2 : Fintype.card W = 2 := by
    have hgt1 : 1 < Fintype.card W := Fintype.one_lt_card_iff_nontrivial.mpr inferInstance
    omega
  have htop : H = ⊤ := by
    by_contra hne_top
    obtain ⟨a, b, d, hab, had, hbd⟩ := exists_three_distinct_of_isTwinFree_ne_top htf hne_top
    classical
    have hle : ({a, b, d} : Finset W).card ≤ Fintype.card W := Finset.card_le_univ _
    rw [Finset.card_insert_of_notMem (by simp [hab, had]), Finset.card_pair hbd, h2] at hle
    omega
  subst htop
  let e : W ≃ Fin 2 := Fintype.equivOfCardEq (by simpa using h2)
  let isoProd := Iso.lexProdCongr (Iso.refl (G := cycleGraph m)) (Iso.completeGraph e)
  exact hnu.1
    (isoProd.isStable_iff.mpr (isStable_cycleGraph_lexProd_completeGraph_fin_two (by omega)))

/-- Concrete Lauri–Mizzi–Scapellato witness `C_8 ≀ C_6`: `(cycleGraph 8).lexProd (cycleGraph 6)` is
connected, non-trivially unstable, and vertex-transitive, has diameter at least `4`, and has every
edge on a triangle. -/
theorem cycleGraph_eight_lexProd_cycleGraph_six_lms :
    ((cycleGraph 8).lexProd (cycleGraph 6)).Connected ∧
      ((cycleGraph 8).lexProd (cycleGraph 6)).IsGraphNontriviallyUnstable ∧
      ((cycleGraph 8).lexProd (cycleGraph 6)).IsVertexTransitive ∧
      4 ≤ ((cycleGraph 8).lexProd (cycleGraph 6)).diam ∧
      EveryEdgeInTriangle ((cycleGraph 8).lexProd (cycleGraph 6)) :=
  lms_counterexample_of_three_le_card (by decide) (isVertexTransitive_cycleGraph 6)
    ((isTwinFree_cycleGraph_iff (by decide)).mpr (by decide))
    ((isBipartite_cycleGraph_iff (by decide)).mpr (by decide)) (by decide)

end LexProdCounterexample

end Papers.arxiv_2210_15249
