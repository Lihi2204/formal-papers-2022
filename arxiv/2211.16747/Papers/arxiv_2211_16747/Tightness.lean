module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Calvin Beideman, Karthekeyan
   Chandrasekaran, Weihang Wang, "Approximate minimum cuts and their enumeration",
   arXiv:2211.16747, https://arxiv.org/abs/2211.16747. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_16747.MainTheorem
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tightness on Cycle Graphs (Remark 1.2) and Non-Vacuity Witnesses

This module formalizes Remark 1.2 of Beideman, Chandrasekaran, and Wang (`arXiv:2211.16747`) on
the `n`-vertex cycle graph `SimpleGraph.cycleGraph n` with unit edge costs (`n ≥ 4α`, `α ∈ ℕ`,
`1 ≤ α`), together with:

- The exact characterization (`isUniqueMinTerminalCut_cycleGraph_iff`) of all terminal pairs
  `(S, T)` recovering a `2α`-cut `U` (whose `G - δ(U)` components all have size at least `2`) as
  the unique minimum `(S, T)`-terminal cut: precisely `S₀ ⊆ S ⊆ U` and `T₀ ⊆ T ⊆ Uᶜ`, where
  `S₀ = cutSourceEndpoints G U` and `T₀ = cutSinkEndpoints G U` each have cardinality `2α`;
- The lower bound `|S| ≥ 2α` and `|T| ≥ 2α` (`two_mul_le_card_of_isUniqueMinTerminalCut_cycleGraph`)
  showing that the `⌊2α⌋ + 1` bound of Theorem 1.1 is tight up to an additive constant of `1`;
- Literal uniqueness `(S, T) = (S₀, T₀)` when `n = 4α`
  (`isUniqueMinTerminalCut_cycleGraph_eq_of_card_eq`);
- Explicit existence of such a `2α`-cut `tightCycleCut α n` for every `1 ≤ α` and `4α ≤ n`
  (`tightCycleCut_spec`);
- A concrete counterexample on `cycleGraph 6` (`α = 1`, `U = {0, 1, 2}`) demonstrating that for
  `n > 4α` the strict superset `S = {0, 1, 2} ≠ {0, 2} = S₀` with `T = {3, 5} = T₀` also recovers
  `U` as the unique minimum `(S, T)`-terminal cut (`cycleGraph_six_nonunique_terminal_choice`),
  clarifying the wording of Remark 1.2 (see `README.md`, `## Formalization Notes`);
- Concrete joint non-vacuity witnesses on `cycleGraph 6` and `⊤ : SimpleGraph (Fin 4)` for
  Theorem 1.1, Theorem 2.1, Corollary 2.1, Lemma 1.1, and Remark 1.1.

## Main definitions

- `Papers.arxiv_2211_16747.cutSourceEndpoints`, `Papers.arxiv_2211_16747.cutSinkEndpoints`:
  endpoints in `U` and `Uᶜ` of edges in `δ(U)`.
- `Papers.arxiv_2211_16747.deleteCutEdges`: the graph `G - δ(U)`.
- `Papers.arxiv_2211_16747.HasLargeCutComponents`: every component of `G - δ(U)` has size `≥ 2`.
- `Papers.arxiv_2211_16747.tightCycleCut`: explicit `2α`-cut in `cycleGraph n` (`n ≥ 4α`).

## Main results

- `Papers.arxiv_2211_16747.minCutVal_cycleGraph`: `λ(C_n) = 2` for `n ≥ 3`.
- `Papers.arxiv_2211_16747.isUniqueMinTerminalCut_cycleGraph_iff`: sharp characterization of
  unique-recovery terminal pairs on `C_n`.
- `Papers.arxiv_2211_16747.two_mul_le_card_of_isUniqueMinTerminalCut_cycleGraph`: Remark 1.2
  lower bound `|S|, |T| ≥ 2α`.
- `Papers.arxiv_2211_16747.tightCycleCut_spec`: existence of a tight `2α`-cut for all `n ≥ 4α`.
- `Papers.arxiv_2211_16747.cycleGraph_six_nonunique_terminal_choice`: counterexample to literal
  uniqueness of `(S, T)` in Remark 1.2 when `n > 4α`.
-/

public section

open scoped Finset

namespace Papers.arxiv_2211_16747

section CutEndpointsAndComponents

variable {V : Type*}

/-- Source-side endpoints of edges crossing `(U, Uᶜ)`: `{v ∈ U | ∃ e ∈ δ(U), v ∈ e}`. -/
noncomputable def cutSourceEndpoints [Fintype V] (G : SimpleGraph V) (U : Finset V) :
    Finset V := by
  classical exact U.filter fun v ↦ ∃ e ∈ cutEdges G U, v ∈ e

/-- Sink-side endpoints of edges crossing `(U, Uᶜ)`: `{v ∈ Uᶜ | ∃ e ∈ δ(U), v ∈ e}`. -/
noncomputable def cutSinkEndpoints [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (U : Finset V) : Finset V := by
  classical exact Uᶜ.filter fun v ↦ ∃ e ∈ cutEdges G U, v ∈ e

/-- Membership characterization of `cutSourceEndpoints`. -/
theorem mem_cutSourceEndpoints_iff [Fintype V] {G : SimpleGraph V} {U : Finset V} {v : V} :
    v ∈ cutSourceEndpoints G U ↔ v ∈ U ∧ ∃ w : V, G.Adj v w ∧ w ∉ U := by
  classical
  unfold cutSourceEndpoints
  rw [Finset.mem_filter]
  refine and_congr_right fun hvU ↦ ?_
  constructor
  · rintro ⟨e, he, hve⟩
    induction e using Sym2.inductionOn with
    | _ x y =>
      rw [mk_mem_cutEdges_iff] at he
      rw [Sym2.mem_iff] at hve
      rcases hve with rfl | rfl
      · rcases he.2 with ⟨_, hy⟩ | ⟨_, hx⟩
        · exact ⟨y, he.1, hy⟩
        · exact absurd hvU hx
      · rcases he.2 with ⟨_, hy⟩ | ⟨_, hx⟩
        · exact absurd hvU hy
        · exact ⟨x, he.1.symm, hx⟩
  · rintro ⟨w, hadj, hwU⟩
    exact ⟨s(v, w), mk_mem_cutEdges_iff.mpr ⟨hadj, Or.inl ⟨hvU, hwU⟩⟩, Sym2.mem_mk_left v w⟩

/-- Membership characterization of `cutSinkEndpoints`. -/
theorem mem_cutSinkEndpoints_iff [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {U : Finset V} {v : V} :
    v ∈ cutSinkEndpoints G U ↔ v ∉ U ∧ ∃ u : V, G.Adj u v ∧ u ∈ U := by
  classical
  unfold cutSinkEndpoints
  rw [Finset.mem_filter, Finset.mem_compl]
  refine and_congr_right fun hvU ↦ ?_
  constructor
  · rintro ⟨e, he, hve⟩
    induction e using Sym2.inductionOn with
    | _ x y =>
      rw [mk_mem_cutEdges_iff] at he
      rw [Sym2.mem_iff] at hve
      rcases hve with rfl | rfl
      · rcases he.2 with ⟨hx, _⟩ | ⟨hy, _⟩
        · exact absurd hx hvU
        · exact ⟨y, he.1.symm, hy⟩
      · rcases he.2 with ⟨hx, _⟩ | ⟨hy, _⟩
        · exact ⟨x, he.1, hx⟩
        · exact absurd hy hvU
  · rintro ⟨u, hadj, huU⟩
    exact ⟨s(u, v), mk_mem_cutEdges_iff.mpr ⟨hadj, Or.inl ⟨huU, hvU⟩⟩, Sym2.mem_mk_right u v⟩

/-- `cutSinkEndpoints G U` equals `cutSourceEndpoints G Uᶜ`. -/
theorem cutSinkEndpoints_eq_cutSourceEndpoints_compl [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (U : Finset V) :
    cutSinkEndpoints G U = cutSourceEndpoints G Uᶜ := by
  ext v
  rw [mem_cutSinkEndpoints_iff, mem_cutSourceEndpoints_iff, Finset.mem_compl]
  refine and_congr_right fun _ ↦ exists_congr fun w ↦ ?_
  rw [SimpleGraph.adj_comm, Finset.mem_compl, not_not]

/-- The graph `G - δ(U)` obtained by deleting all edges crossing `(U, Uᶜ)`. -/
noncomputable def deleteCutEdges [Fintype V] (G : SimpleGraph V) (U : Finset V) : SimpleGraph V :=
  G.deleteEdges (cutEdges G U : Set (Sym2 V))

/-- Adjacency in `G - δ(U)`: edges of `G` with both endpoints on the same side of `U`. -/
theorem deleteCutEdges_adj_iff [Fintype V] {G : SimpleGraph V} {U : Finset V} {u v : V} :
    (deleteCutEdges G U).Adj u v ↔ G.Adj u v ∧ (u ∈ U ↔ v ∈ U) := by
  unfold deleteCutEdges
  rw [SimpleGraph.deleteEdges_adj, Finset.mem_coe, mk_mem_cutEdges_iff]
  constructor
  · rintro ⟨hadj, hnot⟩
    refine ⟨hadj, ⟨fun hu ↦ by_contra fun hv ↦ hnot ⟨hadj, Or.inl ⟨hu, hv⟩⟩,
      fun hv ↦ by_contra fun hu ↦ hnot ⟨hadj, Or.inr ⟨hv, hu⟩⟩⟩⟩
  · rintro ⟨hadj, hiff⟩
    refine ⟨hadj, fun ⟨_, h⟩ ↦ ?_⟩
    rcases h with ⟨hu, hv⟩ | ⟨hv, hu⟩
    · exact hv (hiff.mp hu)
    · exact hu (hiff.mpr hv)

/-- Every connected component of `G - δ(U)` has at least `2` vertices. -/
def HasLargeCutComponents [Fintype V] (G : SimpleGraph V) (U : Finset V) : Prop := by
  classical
  exact ∀ C : (deleteCutEdges G U).ConnectedComponent,
    2 ≤ #(Finset.univ.filter fun v : V ↦ (deleteCutEdges G U).connectedComponentMk v = C)

/-- Every component of `G - δ(U)` has at least `2` vertices iff every vertex has a neighbor on the
same side of `U`. -/
theorem hasLargeCutComponents_iff_exists_adj [Fintype V] {G : SimpleGraph V} {U : Finset V} :
    HasLargeCutComponents G U ↔ ∀ v : V, ∃ w : V, (deleteCutEdges G U).Adj v w := by
  classical
  unfold HasLargeCutComponents
  constructor
  · intro h v
    have hcard := h ((deleteCutEdges G U).connectedComponentMk v)
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (Nat.lt_of_lt_of_le Nat.one_lt_two hcard)
    rw [Finset.mem_filter] at ha hb
    obtain ⟨x, hx_ne, hx_reach⟩ : ∃ x : V, x ≠ v ∧ (deleteCutEdges G U).Reachable v x := by
      by_cases hav : a = v
      · exact ⟨b, hav ▸ hab.symm, SimpleGraph.ConnectedComponent.exact hb.2.symm⟩
      · exact ⟨a, hav, SimpleGraph.ConnectedComponent.exact ha.2.symm⟩
    obtain ⟨p⟩ := hx_reach
    cases p with
    | nil => exact absurd rfl hx_ne
    | cons hadj _ => exact ⟨_, hadj⟩
  · intro h C
    obtain ⟨v, rfl⟩ := C.exists_rep
    obtain ⟨w, hvw⟩ := h v
    have hne : v ≠ w := hvw.ne
    have hsub : {v, w} ⊆
        Finset.univ.filter fun x : V ↦
          (deleteCutEdges G U).connectedComponentMk x =
            (deleteCutEdges G U).connectedComponentMk v := by
      intro x hx
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · rfl
      · rw [Finset.mem_singleton.mp hx']
        exact SimpleGraph.ConnectedComponent.eq.mpr hvw.symm.reachable
    calc 2 = #({v, w} : Finset V) := (Finset.card_pair hne).symm
      _ ≤ _ := Finset.card_le_card hsub

/-- General sufficiency criterion on any connected graph: if `S₀ ⊆ S ⊆ U` and `T₀ ⊆ T ⊆ Uᶜ` where
`U` is a cut, then `U` is the unique minimum `(S, T)`-terminal cut under unit edge weights. -/
theorem isUniqueMinTerminalCut_of_endpoints_subset [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.Connected) {U S T : Finset V} (hU : IsCut U)
    (hS0 : cutSourceEndpoints G U ⊆ S) (hSU : S ⊆ U)
    (hT0 : cutSinkEndpoints G U ⊆ T) (hTU : T ⊆ Uᶜ) :
    IsUniqueMinTerminalCut G (fun _ ↦ 1) S T U := by
  obtain ⟨e₀, he₀⟩ := cutEdges_nonempty_of_connected hG hU
  obtain ⟨u₀, w₀, hS0_u0, hT0_w0⟩ :
      ∃ u₀ w₀ : V, u₀ ∈ cutSourceEndpoints G U ∧ w₀ ∈ cutSinkEndpoints G U := by
    induction e₀ using Sym2.inductionOn with
    | _ x y =>
      rw [mk_mem_cutEdges_iff] at he₀
      rcases he₀.2 with ⟨hx, hy⟩ | ⟨hy, hx⟩
      · exact ⟨x, y, mem_cutSourceEndpoints_iff.mpr ⟨hx, y, he₀.1, hy⟩,
          mem_cutSinkEndpoints_iff.mpr ⟨hy, x, he₀.1, hx⟩⟩
      · exact ⟨y, x, mem_cutSourceEndpoints_iff.mpr ⟨hy, x, he₀.1.symm, hx⟩,
          mem_cutSinkEndpoints_iff.mpr ⟨hx, y, he₀.1.symm, hy⟩⟩
  have hS_ne : S.Nonempty := ⟨u₀, hS0 hS0_u0⟩
  have hT_ne : T.Nonempty := ⟨w₀, hT0 hT0_w0⟩
  have hUT_disj : Disjoint U T := disjoint_compl_right.mono_right hTU
  have hU_term : IsTerminalCut S T U := isTerminalCut_iff.mpr ⟨hS_ne, hT_ne, hSU, hUT_disj⟩
  have hcut_sub : ∀ X : Finset V, IsTerminalCut S T X → cutEdges G U ⊆ cutEdges G X := by
    intro X hX e he
    induction e using Sym2.inductionOn with
    | _ x y =>
      rw [mk_mem_cutEdges_iff] at he ⊢
      refine ⟨he.1, ?_⟩
      rcases he.2 with ⟨hxU, hyU⟩ | ⟨hyU, hxU⟩
      · left
        have hxS0 : x ∈ cutSourceEndpoints G U := mem_cutSourceEndpoints_iff.mpr ⟨hxU, y, he.1, hyU⟩
        have hyT0 : y ∈ cutSinkEndpoints G U := mem_cutSinkEndpoints_iff.mpr ⟨hyU, x, he.1, hxU⟩
        exact ⟨hX.subset (hS0 hxS0), Finset.disjoint_right.mp hX.disjoint (hT0 hyT0)⟩
      · right
        have hyS0 : y ∈ cutSourceEndpoints G U :=
          mem_cutSourceEndpoints_iff.mpr ⟨hyU, x, he.1.symm, hxU⟩
        have hxT0 : x ∈ cutSinkEndpoints G U :=
          mem_cutSinkEndpoints_iff.mpr ⟨hxU, y, he.1.symm, hyU⟩
        exact ⟨hX.subset (hS0 hyS0), Finset.disjoint_right.mp hX.disjoint (hT0 hxT0)⟩
  have hU_min : IsMinTerminalCut G (fun _ ↦ 1) S T U := by
    refine isMinTerminalCut_iff.mpr ⟨hU_term, fun X hX ↦ ?_⟩
    rw [cutVal_one_eq_card_cutEdges, cutVal_one_eq_card_cutEdges]
    exact Nat.cast_le.mpr (Finset.card_le_card (hcut_sub X hX))
  have hreach_bdry : ∀ v : V, ∃ z : V, (deleteCutEdges G U).Reachable v z ∧
      (z ∈ cutSourceEndpoints G U ∨ z ∈ cutSinkEndpoints G U) := by
    have hwalk : ∀ {a b : V}, G.Walk a b →
        (b ∈ cutSourceEndpoints G U ∨ b ∈ cutSinkEndpoints G U) →
        ∃ z : V, (deleteCutEdges G U).Reachable a z ∧
          (z ∈ cutSourceEndpoints G U ∨ z ∈ cutSinkEndpoints G U) := by
      intro a b p
      induction p with
      | nil => intro hb; exact ⟨_, SimpleGraph.Reachable.refl _, hb⟩
      | @cons a b c hab _ ih =>
        intro hc
        by_cases hcross : s(a, b) ∈ cutEdges G U
        · rw [mk_mem_cutEdges_iff] at hcross
          rcases hcross.2 with ⟨haU, hbU⟩ | ⟨hbU, haU⟩
          · exact ⟨a, SimpleGraph.Reachable.refl a,
              Or.inl (mem_cutSourceEndpoints_iff.mpr ⟨haU, b, hab, hbU⟩)⟩
          · exact ⟨a, SimpleGraph.Reachable.refl a,
              Or.inr (mem_cutSinkEndpoints_iff.mpr ⟨haU, b, hab.symm, hbU⟩)⟩
        · obtain ⟨z, hbz, hz⟩ := ih hc
          have hab_del : (deleteCutEdges G U).Adj a b :=
            SimpleGraph.deleteEdges_adj.mpr ⟨hab, Finset.mem_coe.not.mpr hcross⟩
          exact ⟨z, hab_del.reachable.trans hbz, hz⟩
    intro v
    obtain ⟨p⟩ := hG v u₀
    exact hwalk p (Or.inl hS0_u0)
  refine isUniqueMinTerminalCut_iff.mpr ⟨hU_min, fun X hX ↦ ?_⟩
  have hsub := hcut_sub X hX.terminal
  have hle_card : #(cutEdges G X) ≤ #(cutEdges G U) := by
    have hle := hX.le hU_term
    rw [cutVal_one_eq_card_cutEdges, cutVal_one_eq_card_cutEdges] at hle
    exact Nat.cast_le.mp hle
  have hcut_eq : cutEdges G X = cutEdges G U :=
    (Finset.eq_of_subset_of_card_le hsub hle_card).symm
  have hmem_inv : ∀ a b : V, (deleteCutEdges G U).Reachable a b →
      ((a ∈ U ↔ b ∈ U) ∧ (a ∈ X ↔ b ∈ X)) := by
    intro a b hreach
    obtain ⟨p⟩ := hreach
    induction p with
    | nil => exact ⟨Iff.rfl, Iff.rfl⟩
    | @cons x y z hxy _ ih =>
      have hxyU := deleteCutEdges_adj_iff.mp hxy
      have hnotX : s(x, y) ∉ cutEdges G X := by
        rw [hcut_eq]
        exact Finset.mem_coe.not.mp (SimpleGraph.deleteEdges_adj.mp hxy).2
      have hxyX : x ∈ X ↔ y ∈ X := by
        constructor
        · intro hxX; by_contra hyX
          exact hnotX (mk_mem_cutEdges_iff.mpr ⟨hxyU.1, Or.inl ⟨hxX, hyX⟩⟩)
        · intro hyX; by_contra hxX
          exact hnotX (mk_mem_cutEdges_iff.mpr ⟨hxyU.1, Or.inr ⟨hyX, hxX⟩⟩)
      exact ⟨hxyU.2.trans ih.1, hxyX.trans ih.2⟩
  ext v
  obtain ⟨z, hvz, hz⟩ := hreach_bdry v
  obtain ⟨hUiff, hXiff⟩ := hmem_inv v z hvz
  rw [hUiff, hXiff]
  rcases hz with hzS | hzT
  · have hzU : z ∈ U := (mem_cutSourceEndpoints_iff.mp hzS).1
    have hzX : z ∈ X := hX.terminal.subset (hS0 hzS)
    exact iff_of_true hzX hzU
  · have hzU : z ∉ U := (mem_cutSinkEndpoints_iff.mp hzT).1
    have hzX : z ∉ X := Finset.disjoint_right.mp hX.terminal.disjoint (hT0 hzT)
    exact iff_of_false hzX hzU

end CutEndpointsAndComponents

section CycleGraphTightness

private lemma cycleGraph_connected_of_pos {n : ℕ} (hn : 1 ≤ n) :
    (SimpleGraph.cycleGraph n).Connected := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact SimpleGraph.connected_cycleGraph_add_one

private lemma cycleGraph_adj_iff_of_three_le {n : ℕ} [NeZero n] (hn : 3 ≤ n) {u v : Fin n} :
    (SimpleGraph.cycleGraph n).Adj u v ↔ v = u - 1 ∨ v = u + 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  rw [← SimpleGraph.mem_neighborSet, SimpleGraph.cycleGraph_neighborSet (n := m + 1) (v := u)]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]

private lemma fin_sub_one_ne_add_one {n : ℕ} [NeZero n] (hn : 3 ≤ n) (u : Fin n) :
    u - 1 ≠ u + 1 := by
  intro h
  have h' : u + 0 = u + (1 + 1) := by
    calc u + 0 = (u - 1) + 1 := by rw [add_zero, sub_add_cancel]
      _ = (u + 1) + 1 := by rw [h]
      _ = u + (1 + 1) := add_assoc u 1 1
  have h2 : (0 : Fin n) = 1 + 1 := add_left_cancel h'
  have hval := congrArg Fin.val h2
  have h1 : (1 : Fin n).val = 1 := by change 1 % n = 1; exact Nat.mod_eq_of_lt (by omega)
  rw [Fin.val_zero, Fin.val_add, h1, Nat.mod_eq_of_lt (by omega)] at hval
  omega

private lemma cycleGraph_adj_add_one {n : ℕ} [NeZero n] (hn : 3 ≤ n) (u : Fin n) :
    (SimpleGraph.cycleGraph n).Adj u (u + 1) :=
  (cycleGraph_adj_iff_of_three_le hn).mpr (Or.inr rfl)

private lemma cycleGraph_adj_sub_one {n : ℕ} [NeZero n] (hn : 3 ≤ n) (u : Fin n) :
    (SimpleGraph.cycleGraph n).Adj u (u - 1) :=
  (cycleGraph_adj_iff_of_three_le hn).mpr (Or.inl rfl)

private lemma cycleGraph_edge_mk_inj {n : ℕ} [NeZero n] (hn : 3 ≤ n) :
    Function.Injective (fun v : Fin n ↦ s(v, v + 1)) := by
  intro u v h
  rw [Sym2.eq_iff] at h
  rcases h with ⟨rfl, _⟩ | ⟨h1, h2⟩
  · rfl
  · exfalso
    have hsub : v = v + 1 + 1 := h2.symm.trans (congrArg (· + 1) h1)
    have hne := fin_sub_one_ne_add_one hn (v + 1)
    apply hne
    calc v + 1 - 1 = v := add_sub_cancel_right v 1
      _ = v + 1 + 1 := hsub

private lemma cycleGraph_cutEdges_eq_image {n : ℕ} [NeZero n] (hn : 3 ≤ n) (U : Finset (Fin n)) :
    cutEdges (SimpleGraph.cycleGraph n) U =
      (Finset.univ.filter fun v : Fin n ↦ (v ∈ U ∧ v + 1 ∉ U) ∨ (v ∉ U ∧ v + 1 ∈ U)).image
        fun v ↦ s(v, v + 1) := by
  ext e
  rw [Finset.mem_image]
  induction e using Sym2.inductionOn with
  | _ x y =>
    rw [mk_mem_cutEdges_iff]
    constructor
    · rintro ⟨hadj, hxy⟩
      rcases (cycleGraph_adj_iff_of_three_le hn).mp hadj with rfl | rfl
      · refine ⟨x - 1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · rw [sub_add_cancel]; tauto
        · rw [sub_add_cancel, Sym2.eq_swap]
      · refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy.imp id And.symm⟩, rfl⟩
    · rintro ⟨v, hv, heq⟩
      rw [Finset.mem_filter] at hv
      have hmem : s(v, v + 1) ∈ cutEdges (SimpleGraph.cycleGraph n) U :=
        mk_mem_cutEdges_iff.mpr ⟨cycleGraph_adj_add_one hn v, hv.2.imp id And.symm⟩
      exact mk_mem_cutEdges_iff.mp (heq ▸ hmem)

private lemma exists_leaving_step {n : ℕ} [NeZero n] {U : Finset (Fin n)}
    (hU : IsCut U) : ∃ v : Fin n, v ∈ U ∧ v + 1 ∉ U := by
  rcases isCut_iff_exists.mp hU with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
  have hsucc : ∀ k : ℕ, a + Fin.ofNat n (k + 1) = a + Fin.ofNat n k + 1 := by
    intro k
    apply Fin.ext
    change (a.1 + (k + 1) % n) % n = ((a.1 + k % n) % n + 1 % n) % n
    simp only [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
  have hstep : ∀ k : ℕ, (∀ j : ℕ, j < k → a + Fin.ofNat n j ∈ U) →
      a + Fin.ofNat n k ∉ U → ∃ v : Fin n, v ∈ U ∧ v + 1 ∉ U := by
    intro k
    cases k with
    | zero =>
      intro _ ha'
      have h0 : a + Fin.ofNat n 0 = a := by
        apply Fin.ext
        change (a.1 + 0 % n) % n = a.1
        simp [Nat.mod_eq_of_lt a.isLt]
      exact absurd ha (h0 ▸ ha')
    | succ k =>
      intro hall hnot
      refine ⟨a + Fin.ofNat n k, hall k (Nat.lt_succ_self k), ?_⟩
      rwa [← hsucc k]
  have hex : ∃ k : ℕ, a + Fin.ofNat n k ∉ U := by
    refine ⟨(b - a).val, ?_⟩
    have hcast : Fin.ofNat n (b - a).val = b - a :=
      Fin.ext (Nat.mod_eq_of_lt (b - a).isLt)
    rw [hcast, add_sub_cancel]
    exact hb
  classical
  let k := Nat.find hex
  exact hstep k (fun j hj ↦ by_contra fun hnot ↦ Nat.find_min hex hj hnot) (Nat.find_spec hex)

/-- Every cut in `cycleGraph n` (`n ≥ 3`) has at least `2` crossing edges. -/
theorem two_le_card_cutEdges_cycleGraph {n : ℕ} (hn : 3 ≤ n) {U : Finset (Fin n)} (hU : IsCut U) :
    2 ≤ #(cutEdges (SimpleGraph.cycleGraph n) U) := by
  have : NeZero n := ⟨by omega⟩
  rw [cycleGraph_cutEdges_eq_image hn, Finset.card_image_of_injective _ (cycleGraph_edge_mk_inj hn)]
  obtain ⟨a, haU, ha1⟩ := exists_leaving_step hU
  obtain ⟨b, hbUc, hb1⟩ := exists_leaving_step hU.compl
  rw [Finset.mem_compl] at hbUc hb1
  push Not at hb1
  have hab : a ≠ b := fun h ↦ hbUc (h ▸ haU)
  have hsub : {a, b} ⊆
      Finset.univ.filter fun v : Fin n ↦ (v ∈ U ∧ v + 1 ∉ U) ∨ (v ∉ U ∧ v + 1 ∈ U) := by
    intro x hx
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact Or.inl ⟨haU, ha1⟩
    · rw [Finset.mem_singleton.mp hx']; exact Or.inr ⟨hbUc, hb1⟩
  calc 2 = #({a, b} : Finset (Fin n)) := (Finset.card_pair hab).symm
    _ ≤ _ := Finset.card_le_card hsub

/-- The minimum cut value of `cycleGraph n` (`n ≥ 3`) with unit edge costs is `2`. -/
theorem minCutVal_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    minCutVal (SimpleGraph.cycleGraph n) (fun _ ↦ 1) = 2 := by
  have : NeZero n := ⟨by omega⟩
  have : Nontrivial (Fin n) :=
    ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, fun h ↦ by have := congrArg Fin.val h; simp at this⟩⟩
  refine le_antisymm ?_ ?_
  · let v0 : Fin n := ⟨0, by omega⟩
    let v1 : Fin n := ⟨1, by omega⟩
    have hv01 : v0 ≠ v1 := by intro h; have := congrArg Fin.val h; simp [v0, v1] at this
    have hcut0 : IsCut ({v0} : Finset (Fin n)) :=
      isCut_iff_exists.mpr ⟨⟨v0, Finset.mem_singleton_self v0⟩,
        ⟨v1, fun h ↦ hv01 (Finset.mem_singleton.mp h).symm⟩⟩
    have hle := minCutVal_le_cutVal (SimpleGraph.cycleGraph n) (fun _ ↦ 1) hcut0
    rw [cutVal_one_eq_card_cutEdges, cycleGraph_cutEdges_eq_image hn,
      Finset.card_image_of_injective _ (cycleGraph_edge_mk_inj hn)] at hle
    have hfilt :
        (Finset.univ.filter fun v : Fin n ↦
          (v ∈ ({v0} : Finset (Fin n)) ∧ v + 1 ∉ ({v0} : Finset (Fin n))) ∨
          (v ∉ ({v0} : Finset (Fin n)) ∧ v + 1 ∈ ({v0} : Finset (Fin n)))) ⊆ {v0, v0 - 1} := by
      intro v hv
      rw [Finset.mem_filter] at hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv ⊢
      rcases hv.2 with ⟨rfl, _⟩ | ⟨_, hadd⟩
      · exact Or.inl rfl
      · exact Or.inr (eq_sub_of_add_eq hadd)
    have hcard : #(Finset.univ.filter fun v : Fin n ↦
        (v ∈ ({v0} : Finset (Fin n)) ∧ v + 1 ∉ ({v0} : Finset (Fin n))) ∨
        (v ∉ ({v0} : Finset (Fin n)) ∧ v + 1 ∈ ({v0} : Finset (Fin n)))) ≤ 2 :=
      (Finset.card_le_card hfilt).trans Finset.card_le_two
    exact hle.trans (by exact_mod_cast hcard)
  · refine le_minCutVal_of_forall (SimpleGraph.cycleGraph n) (fun _ ↦ 1) fun U hU ↦ ?_
    rw [cutVal_one_eq_card_cutEdges]
    exact_mod_cast two_le_card_cutEdges_cycleGraph hn hU

private lemma cycleGraph_unique_cross_neighbor {n : ℕ} (hn : 3 ≤ n) {U : Finset (Fin n)}
    (hcomp : HasLargeCutComponents (SimpleGraph.cycleGraph n) U) {v w₁ w₂ : Fin n}
    (hvU : v ∈ U) (hw₁ : (SimpleGraph.cycleGraph n).Adj v w₁) (hw₁U : w₁ ∉ U)
    (hw₂ : (SimpleGraph.cycleGraph n).Adj v w₂) (hw₂U : w₂ ∉ U) : w₁ = w₂ := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨v', hv'⟩ := hasLargeCutComponents_iff_exists_adj.mp hcomp v
  rw [deleteCutEdges_adj_iff] at hv'
  have hv'U : v' ∈ U := hv'.2.mp hvU
  rcases (cycleGraph_adj_iff_of_three_le hn).mp hv'.1 with rfl | rfl <;>
    rcases (cycleGraph_adj_iff_of_three_le hn).mp hw₁ with rfl | rfl <;>
    rcases (cycleGraph_adj_iff_of_three_le hn).mp hw₂ with rfl | rfl <;>
    first | rfl | exact absurd hv'U hw₁U | exact absurd hv'U hw₂U

/-- When every component of `C_n - δ(U)` (`n ≥ 3`) has size at least `2`, the source-side endpoint
set `S₀` has the same cardinality as `δ(U)`. -/
theorem card_cutSourceEndpoints_cycleGraph {n : ℕ} (hn : 3 ≤ n) {U : Finset (Fin n)}
    (hcomp : HasLargeCutComponents (SimpleGraph.cycleGraph n) U) :
    #(cutSourceEndpoints (SimpleGraph.cycleGraph n) U) =
      #(cutEdges (SimpleGraph.cycleGraph n) U) := by
  classical
  let pick : Sym2 (Fin n) → Fin n := fun e ↦
    if h : ∃ v ∈ U, v ∈ e then h.choose else ⟨0, by omega⟩
  have hpick_mem : ∀ e ∈ cutEdges (SimpleGraph.cycleGraph n) U,
      pick e ∈ cutSourceEndpoints (SimpleGraph.cycleGraph n) U ∧ pick e ∈ e := by
    intro e he
    have hex : ∃ v ∈ U, v ∈ e := by
      induction e using Sym2.inductionOn with
      | _ x y =>
        rw [mk_mem_cutEdges_iff] at he
        rcases he.2 with ⟨hx, _⟩ | ⟨hy, _⟩
        · exact ⟨x, hx, Sym2.mem_mk_left x y⟩
        · exact ⟨y, hy, Sym2.mem_mk_right x y⟩
    simp only [pick, hex, ↓reduceDIte]
    have hch := hex.choose_spec
    refine ⟨mem_cutSourceEndpoints_iff.mpr ⟨hch.1, ?_⟩, hch.2⟩
    induction e using Sym2.inductionOn with
    | _ x y =>
      rw [mk_mem_cutEdges_iff] at he
      rcases Sym2.mem_iff.mp hch.2 with h | h
      · rw [h] at hch ⊢
        rcases he.2 with ⟨_, hy⟩ | ⟨_, hx⟩
        · exact ⟨y, he.1, hy⟩
        · exact absurd hch.1 hx
      · rw [h] at hch ⊢
        rcases he.2 with ⟨_, hy⟩ | ⟨_, hx⟩
        · exact absurd hch.1 hy
        · exact ⟨x, he.1.symm, hx⟩
  have hmaps : ∀ e ∈ cutEdges (SimpleGraph.cycleGraph n) U,
      pick e ∈ cutSourceEndpoints (SimpleGraph.cycleGraph n) U := fun e he ↦ (hpick_mem e he).1
  have hinj : Set.InjOn pick (cutEdges (SimpleGraph.cycleGraph n) U : Set (Sym2 (Fin n))) := by
    intro e₁ he₁ e₂ he₂ heq
    have h1 := hpick_mem e₁ he₁
    have h2 := hpick_mem e₂ he₂
    set v := pick e₁
    have hvU : v ∈ U := (mem_cutSourceEndpoints_iff.mp h1.1).1
    have hv1 : v ∈ e₁ := h1.2
    have hv2 : v ∈ e₂ := heq ▸ h2.2
    have hmk : ∀ e ∈ cutEdges (SimpleGraph.cycleGraph n) U, v ∈ e →
        ∃ w, w ∉ U ∧ (SimpleGraph.cycleGraph n).Adj v w ∧ e = s(v, w) := by
      intro e he hve
      induction e using Sym2.inductionOn with
      | _ x y =>
        rw [mk_mem_cutEdges_iff] at he
        rw [Sym2.mem_iff] at hve
        rcases hve with rfl | rfl
        · rcases he.2 with ⟨_, hy⟩ | ⟨_, hx⟩
          · exact ⟨y, hy, he.1, rfl⟩
          · exact absurd hvU hx
        · rcases he.2 with ⟨_, hy⟩ | ⟨_, hx⟩
          · exact absurd hvU hy
          · exact ⟨x, hx, he.1.symm, Sym2.eq_swap⟩
    obtain ⟨w₁, hw₁U, hadj₁, he₁_eq⟩ := hmk e₁ he₁ hv1
    obtain ⟨w₂, hw₂U, hadj₂, he₂_eq⟩ := hmk e₂ he₂ hv2
    rw [he₁_eq, he₂_eq, cycleGraph_unique_cross_neighbor hn hcomp hvU hadj₁ hw₁U hadj₂ hw₂U]
  have hsurj : (cutEdges (SimpleGraph.cycleGraph n) U).image pick =
      cutSourceEndpoints (SimpleGraph.cycleGraph n) U := by
    ext v
    rw [Finset.mem_image]
    constructor
    · rintro ⟨e, he, rfl⟩; exact hmaps e he
    · intro hv
      obtain ⟨hvU, w, hadj, hwU⟩ := mem_cutSourceEndpoints_iff.mp hv
      have he : s(v, w) ∈ cutEdges (SimpleGraph.cycleGraph n) U :=
        mk_mem_cutEdges_iff.mpr ⟨hadj, Or.inl ⟨hvU, hwU⟩⟩
      refine ⟨s(v, w), he, ?_⟩
      have hpm := hpick_mem s(v, w) he
      have hpu : pick s(v, w) ∈ U := (mem_cutSourceEndpoints_iff.mp hpm.1).1
      rcases Sym2.mem_iff.mp hpm.2 with h | h
      · exact h
      · exact absurd (h ▸ hpu) hwU
  rw [← hsurj, Finset.card_image_of_injOn hinj]

/-- When every component of `C_n - δ(U)` (`n ≥ 3`) has size at least `2`, the sink-side endpoint
set `T₀` has the same cardinality as `δ(U)`. -/
theorem card_cutSinkEndpoints_cycleGraph {n : ℕ} (hn : 3 ≤ n) {U : Finset (Fin n)}
    (hcomp : HasLargeCutComponents (SimpleGraph.cycleGraph n) U) :
    #(cutSinkEndpoints (SimpleGraph.cycleGraph n) U) =
      #(cutEdges (SimpleGraph.cycleGraph n) U) := by
  have hcomp_c : HasLargeCutComponents (SimpleGraph.cycleGraph n) Uᶜ := by
    rw [hasLargeCutComponents_iff_exists_adj] at hcomp ⊢
    intro v
    obtain ⟨w, hvw⟩ := hcomp v
    rw [deleteCutEdges_adj_iff] at hvw
    exact ⟨w, deleteCutEdges_adj_iff.mpr ⟨hvw.1, by simp [hvw.2]⟩⟩
  rw [cutSinkEndpoints_eq_cutSourceEndpoints_compl, card_cutSourceEndpoints_cycleGraph hn hcomp_c,
    cutEdges_compl]

private lemma cutSourceEndpoints_subset_of_unique_cycleGraph {n : ℕ} (hn : 3 ≤ n)
    {U S T : Finset (Fin n)} (hcomp : HasLargeCutComponents (SimpleGraph.cycleGraph n) U)
    (huniq : IsUniqueMinTerminalCut (SimpleGraph.cycleGraph n) (fun _ ↦ 1) S T U) :
    cutSourceEndpoints (SimpleGraph.cycleGraph n) U ⊆ S := by
  have : NeZero n := ⟨by omega⟩
  intro v hv
  by_contra hvS
  obtain ⟨hvU, w, hvw, hwU⟩ := mem_cutSourceEndpoints_iff.mp hv
  obtain ⟨v', hv'⟩ := hasLargeCutComponents_iff_exists_adj.mp hcomp v
  rw [deleteCutEdges_adj_iff] at hv'
  have hv'U : v' ∈ U := hv'.2.mp hvU
  have hv'ne : v' ≠ w := fun h ↦ hwU (h ▸ hv'U)
  let U' := U.erase v
  have hU'_term : IsTerminalCut S T U' := by
    refine isTerminalCut_iff.mpr ⟨huniq.isMin.terminal.source_nonempty,
      huniq.isMin.terminal.sink_nonempty, fun x hxS ↦ Finset.mem_erase.mpr
        ⟨fun h ↦ hvS (h ▸ hxS), huniq.isMin.terminal.subset hxS⟩,
      huniq.isMin.terminal.disjoint.mono_left (Finset.erase_subset v U)⟩
  have hcut_eq : cutEdges (SimpleGraph.cycleGraph n) U' =
      insert s(v, v') ((cutEdges (SimpleGraph.cycleGraph n) U).erase s(v, w)) := by
    ext e
    rw [Finset.mem_insert, Finset.mem_erase]
    induction e using Sym2.inductionOn with
    | _ x y =>
      rw [mk_mem_cutEdges_iff, mk_mem_cutEdges_iff]
      have hx_mem : ∀ z, z ∈ U' ↔ z ≠ v ∧ z ∈ U := fun _ ↦ Finset.mem_erase
      by_cases hve : v ∈ s(x, y)
      · rcases Sym2.mem_iff.mp hve with rfl | rfl
        · constructor
          · rintro ⟨hadj, hxy⟩
            have hyU : y ∈ U := by
              rcases hxy with ⟨h1, _⟩ | ⟨h2, _⟩
              · exact absurd rfl (hx_mem v |>.mp h1).1
              · exact (hx_mem y).mp h2 |>.2
            have hy_eq : y = v' := by
              rcases (cycleGraph_adj_iff_of_three_le hn).mp hvw with rfl | rfl <;>
                rcases (cycleGraph_adj_iff_of_three_le hn).mp hv'.1 with rfl | rfl <;>
                rcases (cycleGraph_adj_iff_of_three_le hn).mp hadj with rfl | rfl <;>
                first | rfl | exact absurd hv'U hwU | exact absurd hyU hwU
            exact Or.inl (by rw [hy_eq])
          · rintro (heq | ⟨hne, hadj, hxy⟩)
            · have hy_eq : y = v' := by
                rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨h1, _⟩
                · rfl
                · exact absurd h1 hv'.1.ne
              subst hy_eq
              exact ⟨hv'.1, Or.inr ⟨Finset.mem_erase.mpr ⟨hv'.1.ne.symm, hv'U⟩,
                Finset.notMem_erase v U⟩⟩
            · exfalso
              have hyU : y ∉ U := by
                rcases hxy with ⟨_, hy⟩ | ⟨_, hv'⟩
                · exact hy
                · exact absurd hvU hv'
              have hy_eq : y = w :=
                cycleGraph_unique_cross_neighbor hn hcomp hvU hadj hyU hvw hwU
              exact hne (by rw [hy_eq])
        · constructor
          · rintro ⟨hadj, hxy⟩
            have hxU : x ∈ U := by
              rcases hxy with ⟨h1, _⟩ | ⟨h2, _⟩
              · exact (hx_mem x).mp h1 |>.2
              · exact absurd rfl (hx_mem v |>.mp h2).1
            have hx_eq : x = v' := by
              rcases (cycleGraph_adj_iff_of_three_le hn).mp hvw with rfl | rfl <;>
                rcases (cycleGraph_adj_iff_of_three_le hn).mp hv'.1 with rfl | rfl <;>
                rcases (cycleGraph_adj_iff_of_three_le hn).mp hadj.symm with rfl | rfl <;>
                first | rfl | exact absurd hv'U hwU | exact absurd hxU hwU
            exact Or.inl (by rw [hx_eq, Sym2.eq_swap])
          · rintro (heq | ⟨hne, hadj, hxy⟩)
            · have hx_eq : x = v' := by
                rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨hx, _⟩
                · exact absurd h2 hv'.1.ne
                · exact hx
              subst hx_eq
              exact ⟨hv'.1.symm, Or.inl ⟨Finset.mem_erase.mpr ⟨hv'.1.ne.symm, hv'U⟩,
                Finset.notMem_erase v U⟩⟩
            · exfalso
              have hxU : x ∉ U := by
                rcases hxy with ⟨_, hv'⟩ | ⟨_, hx⟩
                · exact absurd hvU hv'
                · exact hx
              have hx_eq : x = w :=
                cycleGraph_unique_cross_neighbor hn hcomp hvU hadj.symm hxU hvw hwU
              exact hne (by rw [hx_eq, Sym2.eq_swap])
      · have hxv : x ≠ v := fun h ↦ hve (h ▸ Sym2.mem_mk_left x y)
        have hyv : y ≠ v := fun h ↦ hve (h ▸ Sym2.mem_mk_right x y)
        have hne1 : s(x, y) ≠ s(v, v') := fun h ↦ hve (h ▸ Sym2.mem_mk_left v v')
        have hne2 : s(x, y) ≠ s(v, w) := fun h ↦ hve (h ▸ Sym2.mem_mk_left v w)
        simp only [hne1, hne2, false_or, ne_eq, not_false_eq_true, true_and, hx_mem, hxv, hyv]
  have hvw_mem : s(v, w) ∈ cutEdges (SimpleGraph.cycleGraph n) U :=
    mk_mem_cutEdges_iff.mpr ⟨hvw, Or.inl ⟨hvU, hwU⟩⟩
  have hvv'_notMem : s(v, v') ∉ cutEdges (SimpleGraph.cycleGraph n) U := by
    rw [mk_mem_cutEdges_iff]
    rintro ⟨_, ⟨_, hv'not⟩ | ⟨_, hvnot⟩⟩
    · exact hv'not hv'U
    · exact hvnot hvU
  have hcard_eq : #(cutEdges (SimpleGraph.cycleGraph n) U') =
      #(cutEdges (SimpleGraph.cycleGraph n) U) := by
    rw [hcut_eq, Finset.card_insert_of_notMem (fun h ↦ hvv'_notMem (Finset.mem_of_mem_erase h)),
      Finset.card_erase_of_mem hvw_mem]
    have hpos : 0 < #(cutEdges (SimpleGraph.cycleGraph n) U) :=
      Finset.card_pos.mpr ⟨s(v, w), hvw_mem⟩
    omega
  have hU'_min : IsMinTerminalCut (SimpleGraph.cycleGraph n) (fun _ ↦ 1) S T U' := by
    refine isMinTerminalCut_iff.mpr ⟨hU'_term, fun W hW ↦ ?_⟩
    rw [cutVal_one_eq_card_cutEdges, hcard_eq, ← cutVal_one_eq_card_cutEdges]
    exact huniq.isMin.le hW
  have hU'_eq : U' = U := huniq.unique hU'_min
  have hvU' : v ∈ U' := by rw [hU'_eq]; exact hvU
  exact Finset.notMem_erase v U hvU'

/-- **Remark 1.2 (sharp characterization of unique-recovery terminal pairs on `C_n`)**:
for any cut `U` in `cycleGraph n` (`n ≥ 3`) whose `G - δ(U)` components all have size at least `2`,
`(U, Uᶜ)` is the unique minimum `(S, T)`-terminal cut (under unit costs) if and only if
`S₀ ⊆ S ⊆ U` and `T₀ ⊆ T ⊆ Uᶜ`, where `S₀ = cutSourceEndpoints G U` and `T₀ = cutSinkEndpoints G U`.
-/
theorem isUniqueMinTerminalCut_cycleGraph_iff {n : ℕ} (hn : 3 ≤ n) {U S T : Finset (Fin n)}
    (hU : IsCut U) (hcomp : HasLargeCutComponents (SimpleGraph.cycleGraph n) U) :
    IsUniqueMinTerminalCut (SimpleGraph.cycleGraph n) (fun _ ↦ 1) S T U ↔
      cutSourceEndpoints (SimpleGraph.cycleGraph n) U ⊆ S ∧ S ⊆ U ∧
      cutSinkEndpoints (SimpleGraph.cycleGraph n) U ⊆ T ∧ T ⊆ Uᶜ := by
  constructor
  · intro huniq
    have hS0 : cutSourceEndpoints (SimpleGraph.cycleGraph n) U ⊆ S :=
      cutSourceEndpoints_subset_of_unique_cycleGraph hn hcomp huniq
    have hcomp_c : HasLargeCutComponents (SimpleGraph.cycleGraph n) Uᶜ := by
      rw [hasLargeCutComponents_iff_exists_adj] at hcomp ⊢
      intro v; obtain ⟨w, hvw⟩ := hcomp v
      rw [deleteCutEdges_adj_iff] at hvw
      exact ⟨w, deleteCutEdges_adj_iff.mpr ⟨hvw.1, by simp [hvw.2]⟩⟩
    have hT0 : cutSinkEndpoints (SimpleGraph.cycleGraph n) U ⊆ T := by
      rw [cutSinkEndpoints_eq_cutSourceEndpoints_compl]
      exact cutSourceEndpoints_subset_of_unique_cycleGraph hn hcomp_c huniq.compl
    have hTU : T ⊆ Uᶜ := fun x hxT ↦
      Finset.mem_compl.mpr (Finset.disjoint_right.mp huniq.isMin.terminal.disjoint hxT)
    exact ⟨hS0, huniq.isMin.terminal.subset, hT0, hTU⟩
  · rintro ⟨hS0, hSU, hT0, hTU⟩
    exact isUniqueMinTerminalCut_of_endpoints_subset (cycleGraph_connected_of_pos (by omega))
      hU hS0 hSU hT0 hTU

/-- **Remark 1.2 (tightness lower bound)**: on `cycleGraph n` with unit edge costs (`α ≥ 1`,
`n ≥ 4α`), if `(U, Uᶜ)` is a cut with `d(U) = 2α` and each connected component of `G - δ(U)` has
at least `2` vertices, then any `(S, T)` making `(U, Uᶜ)` the unique minimum `(S, T)`-terminal cut
satisfies `2α ≤ |S|` and `2α ≤ |T|`. -/
theorem two_mul_le_card_of_isUniqueMinTerminalCut_cycleGraph {α n : ℕ} (hα : 1 ≤ α)
    (hn : 4 * α ≤ n) {U S T : Finset (Fin n)} (hU : IsCut U)
    (hdU : cutVal (SimpleGraph.cycleGraph n) (fun _ ↦ 1) U = (2 * α : ℝ))
    (hcomp : HasLargeCutComponents (SimpleGraph.cycleGraph n) U)
    (huniq : IsUniqueMinTerminalCut (SimpleGraph.cycleGraph n) (fun _ ↦ 1) S T U) :
    2 * α ≤ #S ∧ 2 * α ≤ #T := by
  have hn3 : 3 ≤ n := by omega
  have hcard_cut : #(cutEdges (SimpleGraph.cycleGraph n) U) = 2 * α := by
    rw [cutVal_one_eq_card_cutEdges] at hdU
    exact_mod_cast hdU
  obtain ⟨hS0, _, hT0, _⟩ := (isUniqueMinTerminalCut_cycleGraph_iff hn3 hU hcomp).mp huniq
  refine ⟨?_, ?_⟩
  · rw [← hcard_cut, ← card_cutSourceEndpoints_cycleGraph hn3 hcomp]
    exact Finset.card_le_card hS0
  · rw [← hcard_cut, ← card_cutSinkEndpoints_cycleGraph hn3 hcomp]
    exact Finset.card_le_card hT0

/-- **Remark 1.2 (literal uniqueness when `n = 4α`)**: when `n = 4α`, `(S₀, T₀)` is literally the
unique pair `(S, T)` making `(U, Uᶜ)` the unique minimum `(S, T)`-terminal cut. -/
theorem isUniqueMinTerminalCut_cycleGraph_eq_of_card_eq {α : ℕ} (hα : 1 ≤ α)
    {U S T : Finset (Fin (4 * α))} (hU : IsCut U)
    (hdU : cutVal (SimpleGraph.cycleGraph (4 * α)) (fun _ ↦ 1) U = (2 * α : ℝ))
    (hcomp : HasLargeCutComponents (SimpleGraph.cycleGraph (4 * α)) U)
    (huniq : IsUniqueMinTerminalCut (SimpleGraph.cycleGraph (4 * α)) (fun _ ↦ 1) S T U) :
    S = cutSourceEndpoints (SimpleGraph.cycleGraph (4 * α)) U ∧
      T = cutSinkEndpoints (SimpleGraph.cycleGraph (4 * α)) U := by
  have hn3 : 3 ≤ 4 * α := by omega
  have hcard_cut : #(cutEdges (SimpleGraph.cycleGraph (4 * α)) U) = 2 * α := by
    rw [cutVal_one_eq_card_cutEdges] at hdU
    exact_mod_cast hdU
  obtain ⟨hS0, hSU, hT0, hTU⟩ := (isUniqueMinTerminalCut_cycleGraph_iff hn3 hU hcomp).mp huniq
  have hS0_card : #(cutSourceEndpoints (SimpleGraph.cycleGraph (4 * α)) U) = 2 * α := by
    rw [card_cutSourceEndpoints_cycleGraph hn3 hcomp, hcard_cut]
  have hT0_card : #(cutSinkEndpoints (SimpleGraph.cycleGraph (4 * α)) U) = 2 * α := by
    rw [card_cutSinkEndpoints_cycleGraph hn3 hcomp, hcard_cut]
  have hS0_sub_U : cutSourceEndpoints (SimpleGraph.cycleGraph (4 * α)) U ⊆ U :=
    hS0.trans hSU
  have hT0_sub_Uc : cutSinkEndpoints (SimpleGraph.cycleGraph (4 * α)) U ⊆ Uᶜ :=
    hT0.trans hTU
  have hsum : #U + #Uᶜ = 4 * α := by
    rw [Finset.card_add_card_compl, Fintype.card_fin]
  have hU_ge : 2 * α ≤ #U := hS0_card ▸ Finset.card_le_card hS0_sub_U
  have hUc_ge : 2 * α ≤ #Uᶜ := hT0_card ▸ Finset.card_le_card hT0_sub_Uc
  have hU_eq : #U = 2 * α := by omega
  have hUc_eq : #Uᶜ = 2 * α := by omega
  have hS_le : #S ≤ #(cutSourceEndpoints (SimpleGraph.cycleGraph (4 * α)) U) := by
    rw [hS0_card, ← hU_eq]; exact Finset.card_le_card hSU
  have hT_le : #T ≤ #(cutSinkEndpoints (SimpleGraph.cycleGraph (4 * α)) U) := by
    rw [hT0_card, ← hUc_eq]; exact Finset.card_le_card hTU
  exact ⟨(Finset.eq_of_subset_of_card_le hS0 hS_le).symm,
    (Finset.eq_of_subset_of_card_le hT0 hT_le).symm⟩

/-- Explicit tight `2α`-cut in `cycleGraph n` (`n ≥ 4α`, `α ≥ 1`): the union of `α` alternating
blocks `{4k, 4k + 1}` for `0 ≤ k < α`. -/
def tightCycleCut (α n : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun v : Fin n ↦ v.1 < 4 * α ∧ (v.1 / 2) % 2 = 0

/-- Every `α ≥ 1` and `n ≥ 4α` admits the explicit `α`-approximate minimum cut `tightCycleCut α n`
in `cycleGraph n` satisfying all hypotheses of Remark 1.2: `d(U) = 2α = α λ` and every connected
component of `C_n - δ(U)` has at least `2` vertices. -/
theorem tightCycleCut_spec {α n : ℕ} (hα : 1 ≤ α) (hn : 4 * α ≤ n) :
    IsApproxMinCut (SimpleGraph.cycleGraph n) (fun _ ↦ 1) (α : ℝ) (tightCycleCut α n) ∧
      cutVal (SimpleGraph.cycleGraph n) (fun _ ↦ 1) (tightCycleCut α n) = (2 * α : ℝ) ∧
      HasLargeCutComponents (SimpleGraph.cycleGraph n) (tightCycleCut α n) := by
  have hn3 : 3 ≤ n := by omega
  have : NeZero n := ⟨by omega⟩
  have hmem : ∀ v : Fin n, v ∈ tightCycleCut α n ↔ v.1 < 4 * α ∧ (v.1 / 2) % 2 = 0 := by
    intro v; simp [tightCycleCut]
  have h1val : (1 : Fin n).1 = 1 := by change 1 % n = 1; exact Nat.mod_eq_of_lt (by omega)
  have hadd1_val : ∀ v : Fin n, (v + 1).1 = if v.1 + 1 < n then v.1 + 1 else 0 := by
    intro v
    rw [Fin.val_add, h1val]
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · have : v.1 + 1 = n := by omega
      rw [this, Nat.mod_self]
  have hsub1_val : ∀ v : Fin n, (v - 1).1 = if v.1 = 0 then n - 1 else v.1 - 1 := by
    intro v
    split_ifs with h0
    · have hv0 : v = 0 := Fin.ext (by simpa using h0)
      have heq : (0 : Fin n) - 1 = ⟨n - 1, by omega⟩ := by
        symm
        apply eq_sub_of_add_eq
        apply Fin.ext
        rw [Fin.val_add, h1val, Fin.val_zero]
        dsimp
        rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
      rw [hv0, heq]
    · rw [Fin.sub_val_of_le (Fin.le_def.mpr (by rw [h1val]; omega)), h1val]
  have hcut : IsCut (tightCycleCut α n) := by
    refine isCut_iff_exists.mpr ⟨⟨⟨0, by omega⟩, ?_⟩, ⟨⟨2, by omega⟩, ?_⟩⟩
    · rw [hmem]; dsimp; omega
    · rw [hmem]; dsimp; omega
  have hcomp : HasLargeCutComponents (SimpleGraph.cycleGraph n) (tightCycleCut α n) := by
    rw [hasLargeCutComponents_iff_exists_adj]
    intro v
    by_cases hv : v ∈ tightCycleCut α n
    · have hv' := (hmem v).mp hv
      by_cases heven : v.1 % 2 = 0
      · refine ⟨v + 1, deleteCutEdges_adj_iff.mpr ⟨cycleGraph_adj_add_one hn3 v,
          iff_of_true hv ((hmem (v + 1)).mpr ?_)⟩⟩
        rw [hadd1_val]; split_ifs <;> omega
      · refine ⟨v - 1, deleteCutEdges_adj_iff.mpr ⟨cycleGraph_adj_sub_one hn3 v,
          iff_of_true hv ((hmem (v - 1)).mpr ?_)⟩⟩
        rw [hsub1_val]; split_ifs <;> omega
    · by_cases hlt : v.1 < 4 * α
      · have hodd : (v.1 / 2) % 2 = 1 := by
          have := mt (hmem v).mpr hv; omega
        by_cases heven : v.1 % 2 = 0
        · refine ⟨v + 1, deleteCutEdges_adj_iff.mpr ⟨cycleGraph_adj_add_one hn3 v,
            iff_of_false hv fun h ↦ ?_⟩⟩
          have h' := (hmem (v + 1)).mp h
          rw [hadd1_val] at h'; split_ifs at h' <;> omega
        · refine ⟨v - 1, deleteCutEdges_adj_iff.mpr ⟨cycleGraph_adj_sub_one hn3 v,
            iff_of_false hv fun h ↦ ?_⟩⟩
          have h' := (hmem (v - 1)).mp h
          rw [hsub1_val] at h'; split_ifs at h' <;> omega
      · refine ⟨v - 1, deleteCutEdges_adj_iff.mpr ⟨cycleGraph_adj_sub_one hn3 v,
          iff_of_false hv fun h ↦ ?_⟩⟩
        have h' := (hmem (v - 1)).mp h
        rw [hsub1_val] at h'; split_ifs at h' <;> omega
  have hcard_cut : #(cutEdges (SimpleGraph.cycleGraph n) (tightCycleCut α n)) = 2 * α := by
    rw [cycleGraph_cutEdges_eq_image hn3,
      Finset.card_image_of_injective _ (cycleGraph_edge_mk_inj hn3)]
    let f : Fin (2 * α) → Fin n := fun i ↦
      if h1 : i.1 < α then ⟨4 * i.1 + 1, by omega⟩
      else if h2 : i.1 + 1 < 2 * α then ⟨4 * (i.1 - α) + 3, by omega⟩
      else ⟨n - 1, by omega⟩
    have hf_inj : Function.Injective f := by
      intro i j hij
      have hval := congrArg Fin.val hij
      dsimp only [f] at hval
      split_ifs at hval <;> dsimp only at hval <;> apply Fin.ext <;> omega
    have hfilt_eq :
        (Finset.univ.filter fun v : Fin n ↦
          (v ∈ tightCycleCut α n ∧ v + 1 ∉ tightCycleCut α n) ∨
          (v ∉ tightCycleCut α n ∧ v + 1 ∈ tightCycleCut α n)) =
        Finset.univ.image f := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, hmem]
      constructor
      · intro hv
        have h1 := hadd1_val v
        by_cases hlast : v.1 = n - 1
        · refine ⟨⟨2 * α - 1, by omega⟩, Fin.ext ?_⟩
          dsimp only [f]; split_ifs <;> dsimp only <;> omega
        · have hvlt : v.1 + 1 < n := by omega
          simp only [hvlt, ↓reduceIte] at h1
          rcases hv with ⟨⟨hv1, hv2⟩, hnot⟩ | ⟨hnot, ⟨hv1, hv2⟩⟩
          · have hmod : v.1 % 4 = 1 := by omega
            refine ⟨⟨v.1 / 4, by omega⟩, Fin.ext ?_⟩
            dsimp only [f]; split_ifs <;> dsimp only <;> omega
          · have hmod : v.1 % 4 = 3 := by omega
            have hv4 : v.1 / 4 + 1 < α := by omega
            refine ⟨⟨α + v.1 / 4, by omega⟩, Fin.ext ?_⟩
            dsimp only [f]; split_ifs <;> dsimp only <;> omega
      · rintro ⟨i, rfl⟩
        rw [hadd1_val]
        by_cases h1 : i.1 < α
        · simp only [f, h1, ↓reduceDIte, show 4 * i.1 + 1 + 1 < n by omega, ↓reduceIte]
          left; omega
        · by_cases h2 : i.1 + 1 < 2 * α
          · simp only [f, h1, h2, ↓reduceDIte, show 4 * (i.1 - α) + 3 + 1 < n by omega, ↓reduceIte]
            right; omega
          · simp only [f, h1, h2, ↓reduceDIte, show ¬(n - 1 + 1 < n) by omega, ↓reduceIte]
            right; exact ⟨fun ⟨hlt, hmod⟩ ↦ by omega, by omega, by decide⟩
    rw [hfilt_eq, Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
  have hdU : cutVal (SimpleGraph.cycleGraph n) (fun _ ↦ 1) (tightCycleCut α n) = (2 * α : ℝ) := by
    rw [cutVal_one_eq_card_cutEdges, hcard_cut]; push_cast; rfl
  refine ⟨isApproxMinCut_iff.mpr ⟨hcut, ?_⟩, hdU, hcomp⟩
  rw [hdU, minCutVal_cycleGraph hn3]
  linarith

/-- **Formalization Note witness (Remark 1.2, `main.tex:146-152`)**: on `cycleGraph 6` with `α = 1`
and `U = {0, 1, 2}`, all hypotheses of Remark 1.2 hold (`d(U) = 2 = 2α`, every component of
`C_6 - δ(U)` has size `3 ≥ 2`), yet `S = {0, 1, 2} ≠ {0, 2} = S₀` together with `T = {3, 5} = T₀`
also recovers `U` as the unique minimum `(S, T)`-terminal cut. Thus for `n > 4α`, `(S₀, T₀)` is
the unique inclusion-minimal choice rather than the literally only choice. -/
theorem cycleGraph_six_nonunique_terminal_choice :
    let G := SimpleGraph.cycleGraph 6
    let c : Sym2 (Fin 6) → ℝ := fun _ ↦ 1
    let U : Finset (Fin 6) := {0, 1, 2}
    let S₀ := cutSourceEndpoints G U
    let T₀ := cutSinkEndpoints G U
    IsApproxMinCut G c 1 U ∧
      cutVal G c U = 2 ∧
      HasLargeCutComponents G U ∧
      S₀ = {0, 2} ∧
      T₀ = {3, 5} ∧
      U ≠ S₀ ∧
      IsUniqueMinTerminalCut G c U T₀ U ∧
      IsUniqueMinTerminalCut G c S₀ T₀ U := by
  let G := SimpleGraph.cycleGraph 6
  let c : Sym2 (Fin 6) → ℝ := fun _ ↦ 1
  let U : Finset (Fin 6) := {0, 1, 2}
  have hU_cut : IsCut U := by
    refine isCut_iff_exists.mpr ⟨⟨0, by decide⟩, ⟨3, by decide⟩⟩
  have hcomp : HasLargeCutComponents G U := by
    rw [hasLargeCutComponents_iff_exists_adj]
    intro v
    fin_cases v
    · exact ⟨1, deleteCutEdges_adj_iff.mpr ⟨by decide, by decide⟩⟩
    · exact ⟨0, deleteCutEdges_adj_iff.mpr ⟨by decide, by decide⟩⟩
    · exact ⟨1, deleteCutEdges_adj_iff.mpr ⟨by decide, by decide⟩⟩
    · exact ⟨4, deleteCutEdges_adj_iff.mpr ⟨by decide, by decide⟩⟩
    · exact ⟨3, deleteCutEdges_adj_iff.mpr ⟨by decide, by decide⟩⟩
    · exact ⟨4, deleteCutEdges_adj_iff.mpr ⟨by decide, by decide⟩⟩
  have hS0 : cutSourceEndpoints G U = {0, 2} := by
    ext v
    rw [mem_cutSourceEndpoints_iff]
    fin_cases v
    · exact iff_of_true ⟨by decide, 5, by decide, by decide⟩ (by decide)
    · refine iff_of_false ?_ (by decide)
      rintro ⟨_, w, hadj, hw⟩
      fin_cases w <;> revert hadj hw <;> decide
    · exact iff_of_true ⟨by decide, 3, by decide, by decide⟩ (by decide)
    · exact iff_of_false (fun h ↦ (by decide : (3 : Fin 6) ∉ U) h.1) (by decide)
    · exact iff_of_false (fun h ↦ (by decide : (4 : Fin 6) ∉ U) h.1) (by decide)
    · exact iff_of_false (fun h ↦ (by decide : (5 : Fin 6) ∉ U) h.1) (by decide)
  have hT0 : cutSinkEndpoints G U = {3, 5} := by
    ext v
    rw [mem_cutSinkEndpoints_iff]
    fin_cases v
    · exact iff_of_false (fun h ↦ h.1 (by decide)) (by decide)
    · exact iff_of_false (fun h ↦ h.1 (by decide)) (by decide)
    · exact iff_of_false (fun h ↦ h.1 (by decide)) (by decide)
    · exact iff_of_true ⟨by decide, 2, by decide, by decide⟩ (by decide)
    · refine iff_of_false ?_ (by decide)
      rintro ⟨_, u, hadj, hu⟩
      fin_cases u <;> revert hadj hu <;> decide
    · exact iff_of_true ⟨by decide, 0, by decide, by decide⟩ (by decide)
  have hdU : cutVal G c U = 2 := by
    rw [cutVal_one_eq_card_cutEdges, ← card_cutSourceEndpoints_cycleGraph (by omega) hcomp, hS0]
    norm_num
  have happrox : IsApproxMinCut G c 1 U := by
    refine isApproxMinCut_iff.mpr ⟨hU_cut, ?_⟩
    rw [hdU, minCutVal_cycleGraph (by omega)]; norm_num
  have huniq_U : IsUniqueMinTerminalCut G c U (cutSinkEndpoints G U) U :=
    (isUniqueMinTerminalCut_cycleGraph_iff (by omega) hU_cut hcomp).mpr
      ⟨by rw [hS0]; decide, Finset.Subset.rfl, Finset.Subset.rfl, by rw [hT0]; decide⟩
  have huniq_S0 : IsUniqueMinTerminalCut G c (cutSourceEndpoints G U) (cutSinkEndpoints G U) U :=
    (isUniqueMinTerminalCut_cycleGraph_iff (by omega) hU_cut hcomp).mpr
      ⟨Finset.Subset.rfl, by rw [hS0]; decide, Finset.Subset.rfl, by rw [hT0]; decide⟩
  exact ⟨happrox, hdU, hcomp, hS0, hT0, by rw [hS0]; decide, huniq_U, huniq_S0⟩

end CycleGraphTightness

section NonVacuityWitnesses

/-- Concrete non-degenerate joint-hypothesis witness for **Theorem 1.1**, **Theorem 2.1**,
**Corollary 2.1**, and **Remark 1.1** on `cycleGraph 6` with unit weights and `α = 1`. -/
theorem witness_main_theorem_cycleGraph_six :
    let G := SimpleGraph.cycleGraph 6
    let c : Sym2 (Fin 6) → ℝ := fun _ ↦ 1
    let U : Finset (Fin 6) := {0, 1, 2}
    G.Connected ∧
      (∀ e ∈ G.edgeSet, 0 < c e) ∧
      (1 : ℝ) ≤ 1 ∧
      IsApproxMinCut G c 1 U ∧
      ∃ S T : Finset (Fin 6),
        S.Nonempty ∧ T.Nonempty ∧ Disjoint S T ∧
        S ⊆ U ∧ Disjoint T U ∧
        #S ≤ ⌊2 * (1 : ℝ)⌋₊ + 1 ∧ #T ≤ ⌊2 * (1 : ℝ)⌋₊ + 1 ∧
        IsUniqueMinTerminalCut G c S T U := by
  have h6 := cycleGraph_six_nonunique_terminal_choice
  have hG : (SimpleGraph.cycleGraph 6).Connected := cycleGraph_connected_of_pos (by omega)
  have hc : ∀ e ∈ (SimpleGraph.cycleGraph 6).edgeSet, (0 : ℝ) < 1 := fun _ _ ↦ by norm_num
  exact ⟨hG, hc, le_rfl, h6.1,
    exists_terminals_unique_min_cut hG hc le_rfl h6.1⟩

/-- Concrete non-degenerate joint-hypothesis witness for **Lemma 1.1** (`uncrossing_lemma`) with
`p = 2` on the complete graph `⊤ : SimpleGraph (Fin 4)` with non-constant positive weights
(`c s(1, 3) = c s(2, 3) = 5` and all other edges weight `1`), where the uncrossing bound holds
with exact equality `σ(Y₀, Y₁, W, Z) = 16 = d(A₀) + d(A₁)`. -/
theorem witness_uncrossing_lemma_k4 :
    let G : SimpleGraph (Fin 4) := ⊤
    let c : Sym2 (Fin 4) → ℝ := fun e ↦ if e = s(1, 3) ∨ e = s(2, 3) then 5 else 1
    let R : Finset (Fin 4) := {0}
    let U : Finset (Fin 4) := {0, 1, 2}
    let u : Fin 2 → Fin 4 := fun i ↦ if i = 0 then 1 else 2
    let A : Fin 2 → Finset (Fin 4) := fun i ↦ if i = 0 then {1, 3} else {2, 3}
    (∀ e ∈ G.edgeSet, 0 < c e) ∧
      R.Nonempty ∧
      U ≠ Finset.univ ∧
      (∀ i : Fin 2, u i ∈ U \ R) ∧
      (∀ i : Fin 2, IsMinTerminalCut G c (((Finset.univ.image u) ∪ R) \ {u i}) Uᶜ (A i)ᶜ) ∧
      (∀ i : Fin 2, u i ∈ A i ∧ ∀ j : Fin 2, j ≠ i → u i ∉ A j) ∧
      IsUncrossingPartition (uncrossingY A) (uncrossingW A) (uncrossingZ A) ∧
      sigmaVal G c (uncrossingY A) (uncrossingW A) (uncrossingZ A) ≤
        cutVal G c (A 0) + cutVal G c (A 1) := by
  let G : SimpleGraph (Fin 4) := ⊤
  let c : Sym2 (Fin 4) → ℝ := fun e ↦ if e = s(1, 3) ∨ e = s(2, 3) then 5 else 1
  let R : Finset (Fin 4) := {0}
  let U : Finset (Fin 4) := {0, 1, 2}
  let u : Fin 2 → Fin 4 := fun i ↦ if i = 0 then 1 else 2
  let A : Fin 2 → Finset (Fin 4) := fun i ↦ if i = 0 then {1, 3} else {2, 3}
  have hc : ∀ e ∈ G.edgeSet, 0 < c e := fun e _ ↦ by
    dsimp only [c]; split_ifs <;> norm_num
  have hUc : Uᶜ = {3} := by decide
  have hSR0 : ((Finset.univ.image u) ∪ R) \ {u 0} = {0, 2} := by decide
  have hSR1 : ((Finset.univ.image u) ∪ R) \ {u 1} = {0, 1} := by decide
  have hA0c : (A 0)ᶜ = {0, 2} := by decide
  have hA1c : (A 1)ᶜ = {0, 1} := by decide
  have hcut_calc : ∀ W : Finset (Fin 4),
      cutVal G c W =
        (if (0 : Fin 4) ∈ W ↔ (1 : Fin 4) ∉ W then (1 : ℝ) else 0) +
        (if (0 : Fin 4) ∈ W ↔ (2 : Fin 4) ∉ W then 1 else 0) +
        (if (0 : Fin 4) ∈ W ↔ (3 : Fin 4) ∉ W then 1 else 0) +
        (if (1 : Fin 4) ∈ W ↔ (2 : Fin 4) ∉ W then 1 else 0) +
        (if (1 : Fin 4) ∈ W ↔ (3 : Fin 4) ∉ W then 5 else 0) +
        (if (2 : Fin 4) ∈ W ↔ (3 : Fin 4) ∉ W then 5 else 0) := by
    intro W
    rw [cutVal_eq_sum_cutEdges]
    have hsub : cutEdges G W ⊆ {s(0, 1), s(0, 2), s(0, 3), s(1, 2), s(1, 3), s(2, 3)} := by
      intro e he
      induction e using Sym2.inductionOn with
      | _ x y =>
        rw [mk_mem_cutEdges_iff] at he
        fin_cases x <;> fin_cases y <;> simp_all [G]
    have hfilt : cutEdges G W =
        ({s(0, 1), s(0, 2), s(0, 3), s(1, 2), s(1, 3), s(2, 3)} : Finset (Sym2 (Fin 4))).filter
          (· ∈ cutEdges G W) := by
      ext e; simp only [Finset.mem_filter]
      exact ⟨fun h ↦ ⟨hsub h, h⟩, fun h ↦ h.2⟩
    rw [hfilt, Finset.sum_filter]
    have hnd : ({s(0, 1), s(0, 2), s(0, 3), s(1, 2), s(1, 3), s(2, 3)} : Finset (Sym2 (Fin 4))) =
        insert s(0, 1) (insert s(0, 2) (insert s(0, 3) (insert s(1, 2)
          (insert s(1, 3) {s(2, 3)})))) := rfl
    rw [hnd, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    have hpair : ∀ x y : Fin 4, x ≠ y →
        (s(x, y) ∈ cutEdges G W ↔ (x ∈ W ↔ y ∉ W)) := by
      intro x y hxy
      rw [mk_mem_cutEdges_iff]
      simp only [G, SimpleGraph.top_adj]
      tauto
    simp only [hpair 0 1 (by decide), hpair 0 2 (by decide), hpair 0 3 (by decide),
      hpair 1 2 (by decide), hpair 1 3 (by decide), hpair 2 3 (by decide), c]
    simp only [show ¬(s((0 : Fin 4), 1) = s(1, 3) ∨ s((0 : Fin 4), 1) = s(2, 3)) by decide,
      show ¬(s((0 : Fin 4), 2) = s(1, 3) ∨ s((0 : Fin 4), 2) = s(2, 3)) by decide,
      show ¬(s((0 : Fin 4), 3) = s(1, 3) ∨ s((0 : Fin 4), 3) = s(2, 3)) by decide,
      show ¬(s((1 : Fin 4), 2) = s(1, 3) ∨ s((1 : Fin 4), 2) = s(2, 3)) by decide,
      true_or, or_true, ↓reduceIte]
    ring
  have hAmin : ∀ i : Fin 2,
    IsMinTerminalCut G c (((Finset.univ.image u) ∪ R) \ {u i}) Uᶜ (A i)ᶜ := by
    intro i
    fin_cases i
    · change IsMinTerminalCut G c (((Finset.univ.image u) ∪ R) \ {u 0}) Uᶜ (A 0)ᶜ
      rw [hSR0, hUc, hA0c]
      refine isMinTerminalCut_iff.mpr
        ⟨isTerminalCut_iff.mpr ⟨by decide, by decide, by decide, by decide⟩, fun W hW ↦ ?_⟩
      have h0 : (0 : Fin 4) ∈ W := hW.subset (by decide)
      have h2 : (2 : Fin 4) ∈ W := hW.subset (by decide)
      have h3 : (3 : Fin 4) ∉ W := Finset.disjoint_right.mp hW.disjoint (by decide)
      rw [hcut_calc {0, 2}, hcut_calc W]
      by_cases h1 : (1 : Fin 4) ∈ W <;> simp [h0, h1, h2, h3]; norm_num
    · change IsMinTerminalCut G c (((Finset.univ.image u) ∪ R) \ {u 1}) Uᶜ (A 1)ᶜ
      rw [hSR1, hUc, hA1c]
      refine isMinTerminalCut_iff.mpr
        ⟨isTerminalCut_iff.mpr ⟨by decide, by decide, by decide, by decide⟩, fun W hW ↦ ?_⟩
      have h0 : (0 : Fin 4) ∈ W := hW.subset (by decide)
      have h1 : (1 : Fin 4) ∈ W := hW.subset (by decide)
      have h3 : (3 : Fin 4) ∉ W := Finset.disjoint_right.mp hW.disjoint (by decide)
      rw [hcut_calc {0, 1}, hcut_calc W]
      by_cases h2 : (2 : Fin 4) ∈ W <;> simp [h0, h1, h2, h3]; norm_num
  have hu_mem : ∀ i : Fin 2, u i ∈ U \ R := by intro i; fin_cases i <;> decide
  have huniq : ∀ i : Fin 2, u i ∈ A i ∧ ∀ j : Fin 2, j ≠ i → u i ∉ A j := by
    intro i; fin_cases i <;> refine ⟨by decide, fun j hj ↦ ?_⟩ <;> fin_cases j <;> simp_all [u, A]
  obtain ⟨hpart, hle⟩ :=
    uncrossing_lemma G (fun e he ↦ (hc e he).le) (by decide) (by decide : R.Nonempty)
      (by decide : U ≠ Finset.univ) hu_mem hAmin huniq
  exact ⟨hc, by decide, by decide, hu_mem, hAmin, huniq, hpart, hle 0 1 (by decide)⟩

end NonVacuityWitnesses

end Papers.arxiv_2211_16747
