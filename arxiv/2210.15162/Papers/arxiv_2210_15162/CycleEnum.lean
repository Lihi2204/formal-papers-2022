module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Lucas Blakeslee,
"On the Genus of Random Regular Graphs", arXiv:2210.15162 (v2),
https://arxiv.org/abs/2210.15162. Original paper copyright (c) 2022 Lucas Blakeslee,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode,
Section 5). Modifications: mathematical statements and proofs translated and
formalized in Lean 4; no endorsement by the original author is implied.
See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Unoriented Simple Cycles and Complete-Graph Cycle Enumeration

This module establishes the combinatorial API for unoriented simple cycles and exact complete-graph
`t`-cycle enumeration used in the asymptotic genus theory of random `d`-regular simple graphs:

- Unoriented simple cycle edge sets `Papers.arxiv_2210_15162.IsCycleEdgeSet` and bounded-length
  cycle counts `Papers.arxiv_2210_15162.shortCycleCount`.
- Characterization via injective `Fin t ↪ V` vertex orderings and length-stratified summation over
  `Finset.Icc 3 m`.
- Exact count `(n.choose t) * t! / (2 * t)` of `t`-cycles in the complete graph on `Fin n` via the
  dihedral symmetry fiber of cardinality `2 * t`, together with the triangle benchmark
  `shortCycleCount (cycleGraph 3) 3 = 1`.

## Main declarations

- `Papers.arxiv_2210_15162.IsCycleEdgeSet`, `Papers.arxiv_2210_15162.shortCycleCount`,
  `Papers.arxiv_2210_15162.IsCycleEdgeSet.finite`,
  `Papers.arxiv_2210_15162.IsCycleEdgeSet.ncard_eq_length`,
  `Papers.arxiv_2210_15162.IsCycleEdgeSet.three_le_ncard`,
  `Papers.arxiv_2210_15162.IsCycleEdgeSet.subset_edgeSet`,
  `Papers.arxiv_2210_15162.isCycleEdgeSet_iff_top_and_subset`,
  `Papers.arxiv_2210_15162.IsCycleEdgeSet.exists_injective_fin`,
  `Papers.arxiv_2210_15162.shortCycleCount_eq_zero_of_lt_three`,
  `Papers.arxiv_2210_15162.shortCycleCount_eq_sum_Icc`,
  `Papers.arxiv_2210_15162.two_mul_ncard_isCycleEdgeSet_top`,
  `Papers.arxiv_2210_15162.ncard_isCycleEdgeSet_top_cast`,
  `Papers.arxiv_2210_15162.shortCycleCount_cycleGraph_three`.

## Source correspondence

`arXiv:2210.15162v2`, Section 2 (Results):
- Unoriented cycles of length at most `m` and the exact count `(n.choose t) * t! / (2 * t)` of
  `t`-cycles on `n` vertices (Lemma 1, proof): `IsCycleEdgeSet`, `shortCycleCount`,
  `shortCycleCount_eq_sum_Icc`, `two_mul_ncard_isCycleEdgeSet_top`,
  `ncard_isCycleEdgeSet_top_cast`.
-/

public section

namespace Papers.arxiv_2210_15162

open SimpleGraph
open scoped BigOperators Finset

/-! ### Unoriented simple cycles and complete-graph cycle enumeration -/

section Cycles

/-- `IsCycleEdgeSet G s` holds when `s : Set (Sym2 V)` is the unoriented edge set of a simple
cycle walk in `G`. -/
def IsCycleEdgeSet {V : Type*} (G : SimpleGraph V) (s : Set (Sym2 V)) : Prop :=
  ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ {e | e ∈ p.edges} = s

/-- Definitional equality for `Papers.arxiv_2210_15162.IsCycleEdgeSet`. -/
theorem isCycleEdgeSet_def {V : Type*} (G : SimpleGraph V) (s : Set (Sym2 V)) :
    IsCycleEdgeSet G s =
      (∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ {e | e ∈ p.edges} = s) := by rfl

@[simp, grind =]
theorem isCycleEdgeSet_iff {V : Type*} {G : SimpleGraph V} {s : Set (Sym2 V)} :
    IsCycleEdgeSet G s ↔
      ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ {e | e ∈ p.edges} = s :=
  Iff.rfl

/-- The number of unoriented simple cycles of length at most `m` in a simple graph `G`
(`0` if infinitely many). -/
noncomputable def shortCycleCount {V : Type*} (G : SimpleGraph V) (m : ℕ) : ℕ :=
  {s : Set (Sym2 V) | IsCycleEdgeSet G s ∧ s.ncard ≤ m}.ncard

/-- Definitional equality for `Papers.arxiv_2210_15162.shortCycleCount`. -/
theorem shortCycleCount_def {V : Type*} (G : SimpleGraph V) (m : ℕ) :
    shortCycleCount G m = {s : Set (Sym2 V) | IsCycleEdgeSet G s ∧ s.ncard ≤ m}.ncard := by rfl

/-- Every cycle edge set is finite. -/
theorem IsCycleEdgeSet.finite {V : Type*} {G : SimpleGraph V} {s : Set (Sym2 V)}
    (hs : IsCycleEdgeSet G s) : s.Finite := by
  obtain ⟨_, p, -, rfl⟩ := hs
  exact p.edges.finite_toSet

/-- If `p : G.Walk v v` is a simple cycle whose edge set is `s`, then `s.ncard = p.length`. -/
theorem IsCycleEdgeSet.ncard_eq_length {V : Type*} {G : SimpleGraph V} {v : V}
    {p : G.Walk v v} {s : Set (Sym2 V)} (hp : p.IsCycle) (hs : {e | e ∈ p.edges} = s) :
    s.ncard = p.length := by
  classical
  subst hs
  have hcoe : {e : Sym2 V | e ∈ p.edges} = (p.edges.toFinset : Set (Sym2 V)) := by
    ext e; simp
  rw [hcoe, Set.ncard_coe_finset, List.toFinset_card_of_nodup hp.edges_nodup, Walk.length_edges]

/-- Every simple cycle edge set has cardinality at least `3`. -/
theorem IsCycleEdgeSet.three_le_ncard {V : Type*} {G : SimpleGraph V} {s : Set (Sym2 V)}
    (hs : IsCycleEdgeSet G s) : 3 ≤ s.ncard := by
  obtain ⟨_, p, hp, rfl⟩ := hs
  rw [IsCycleEdgeSet.ncard_eq_length hp rfl]
  exact hp.three_le_length

/-- Every cycle edge set of `G` is contained in `G.edgeSet`. -/
theorem IsCycleEdgeSet.subset_edgeSet {V : Type*} {G : SimpleGraph V} {s : Set (Sym2 V)}
    (hs : IsCycleEdgeSet G s) : s ⊆ G.edgeSet := by
  obtain ⟨_, p, -, rfl⟩ := hs
  exact fun _ he ↦ p.edges_subset_edgeSet he

/-- A set `s` of unordered pairs is a cycle edge set of `G` if and only if it is a cycle edge set
of the complete graph `⊤` and `s ⊆ G.edgeSet`. -/
theorem isCycleEdgeSet_iff_top_and_subset {V : Type*} {G : SimpleGraph V} {s : Set (Sym2 V)} :
    IsCycleEdgeSet G s ↔ IsCycleEdgeSet (⊤ : SimpleGraph V) s ∧ s ⊆ G.edgeSet := by
  constructor
  · intro hs
    obtain ⟨v, p, hp, rfl⟩ := hs
    refine ⟨⟨v, p.mapLe le_top, hp.mapLe le_top, ?_⟩, fun _ he ↦ p.edges_subset_edgeSet he⟩
    simp
  · rintro ⟨⟨v, p, hp, rfl⟩, hsub⟩
    refine ⟨v, p.transfer G (fun _ he ↦ hsub he), hp.transfer _, ?_⟩
    simp

private lemma walk_edges_set_eq_getVert {V : Type*} {G : SimpleGraph V} :
    ∀ {u w : V} (q : G.Walk u w),
      {e : Sym2 V | e ∈ q.edges} =
        {e | ∃ i : Fin q.length, e = s(q.getVert i.1, q.getVert (i.1 + 1))}
  | _, _, .nil => by
    ext e
    simp
  | u, _, .cons (v := v) _ q => by
    ext e
    simp only [Walk.edges_cons, List.mem_cons, Set.mem_ofPred_eq, Walk.length_cons,
      Fin.exists_fin_succ, Fin.val_zero, Walk.getVert_zero, Walk.getVert_cons_succ, Fin.val_succ]
    refine or_congr_right ?_
    have ih := Set.ext_iff.mp (walk_edges_set_eq_getVert q) e
    simpa only [Set.mem_ofPred_eq] using ih

/-- Every cycle edge set `s` of `G` of cardinality `t` satisfies `3 ≤ t` and arises from an
injective cyclic ordering `f : Fin t ↪ V` of its vertices. -/
theorem IsCycleEdgeSet.exists_injective_fin {V : Type*} {G : SimpleGraph V} {s : Set (Sym2 V)}
    {t : ℕ} (hs : IsCycleEdgeSet G s) (ht : s.ncard = t) :
    3 ≤ t ∧ ∃ f : Fin t ↪ V,
      s = {e | ∃ i : Fin t, e = s(f i, f ⟨(i.1 + 1) % t, Nat.mod_lt _ i.pos⟩)} := by
  have ht3 : 3 ≤ t := ht ▸ hs.three_le_ncard
  refine ⟨ht3, ?_⟩
  obtain ⟨v, p, hp, hpedges⟩ := hs
  subst hpedges
  have hlen : p.length = t := (IsCycleEdgeSet.ncard_eq_length hp rfl).symm.trans ht
  subst hlen
  clear ht
  let f : Fin p.length ↪ V :=
    { toFun := fun i ↦ p.getVert i.1
      inj' := fun i j hij ↦ Fin.ext <|
        hp.getVert_injOn' (by simp; omega) (by simp; omega) hij }
  have hf_apply (j : Fin p.length) : f j = p.getVert j.1 := rfl
  refine ⟨f, ?_⟩
  rw [walk_edges_set_eq_getVert p]
  ext e
  simp only [Set.mem_ofPred_eq, hf_apply]
  refine exists_congr fun i ↦ ?_
  by_cases hi : i.1 + 1 < p.length
  · rw [Nat.mod_eq_of_lt hi]
  · have heq : i.1 + 1 = p.length := by omega
    rw [heq, Nat.mod_self, Walk.getVert_length, Walk.getVert_zero]

/-- Any simple graph has zero simple cycles of length `< 3`. -/
theorem shortCycleCount_eq_zero_of_lt_three {V : Type*} (G : SimpleGraph V)
    {m : ℕ} (hm : m < 3) :
    shortCycleCount G m = 0 := by
  rw [shortCycleCount_def]
  have hempty : {s : Set (Sym2 V) | IsCycleEdgeSet G s ∧ s.ncard ≤ m} = ∅ := by
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hs _
    have h3 := hs.three_le_ncard
    omega
  rw [hempty, Set.ncard_empty]

/-- Decomposition of `shortCycleCount G m` by exact cycle length `t ∈ Finset.Icc 3 m`. -/
theorem shortCycleCount_eq_sum_Icc {V : Type*} [Finite V] (G : SimpleGraph V) (m : ℕ) :
    shortCycleCount G m =
      ∑ t ∈ Finset.Icc 3 m, {s : Set (Sym2 V) | IsCycleEdgeSet G s ∧ s.ncard = t}.ncard := by
  classical
  have : Fintype V := Fintype.ofFinite V
  rw [shortCycleCount_def]
  let S : Finset (Set (Sym2 V)) :=
    ({s : Set (Sym2 V) | IsCycleEdgeSet G s ∧ s.ncard ≤ m}.toFinite).toFinset
  let F : ℕ → Finset (Set (Sym2 V)) := fun t ↦
    ({s : Set (Sym2 V) | IsCycleEdgeSet G s ∧ s.ncard = t}.toFinite).toFinset
  have hS : {s : Set (Sym2 V) | IsCycleEdgeSet G s ∧ s.ncard ≤ m}.ncard = #S :=
    Set.ncard_eq_toFinset_card _ _
  have hF (t : ℕ) : {s : Set (Sym2 V) | IsCycleEdgeSet G s ∧ s.ncard = t}.ncard = #(F t) :=
    Set.ncard_eq_toFinset_card _ _
  rw [hS, Finset.sum_congr rfl fun t _ ↦ hF t, ← Finset.card_biUnion]
  · congr 1
    ext s
    simp only [S, F, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_biUnion,
      Finset.mem_Icc]
    exact ⟨fun ⟨hs, hle⟩ ↦ ⟨s.ncard, ⟨hs.three_le_ncard, hle⟩, hs, rfl⟩,
      fun ⟨_, ⟨_, hle⟩, hs, hcard⟩ ↦ ⟨hs, hcard ▸ hle⟩⟩
  · intro t₁ _ t₂ _ hne
    change Disjoint (F t₁) (F t₂)
    rw [Finset.disjoint_left]
    intro s hs₁ hs₂
    simp only [F, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hs₁ hs₂
    exact hne (hs₁.2.symm.trans hs₂.2)

/-! #### Dihedral fiber and complete-graph `t`-cycle enumeration -/

private def cycEdges {V : Type*} {t : ℕ} (f : Fin t ↪ V) : Set (Sym2 V) :=
  {e | ∃ i : Fin t, e = s(f i, f ⟨(i.1 + 1) % t, Nat.mod_lt _ i.pos⟩)}

private lemma fin_val_one_of_three (k : ℕ) : (1 : Fin (k + 3)).val = 1 :=
  (Fin.val_one' (k + 3)).trans (Nat.mod_eq_of_lt (by omega))

private lemma fin_add_one_eq_mod {k : ℕ} (i : Fin (k + 3)) :
    i + 1 = ⟨(i.1 + 1) % (k + 3), Nat.mod_lt _ (by omega)⟩ := by
  apply Fin.ext
  rw [Fin.val_add, fin_val_one_of_three]

private lemma fin_mk_add_one {k m : ℕ} (hm : m + 1 < k + 3) :
    (⟨m, by omega⟩ : Fin (k + 3)) + 1 = ⟨m + 1, hm⟩ := by
  apply Fin.ext
  rw [Fin.val_add, fin_val_one_of_three]
  exact Nat.mod_eq_of_lt hm

private lemma cycleGraph_edgeSet_eq {k : ℕ} :
    (cycleGraph (k + 3)).edgeSet =
      {e : Sym2 (Fin (k + 3)) | ∃ i : Fin (k + 3), e = s(i, i + 1)} := by
  ext e
  induction e using Sym2.ind with | _ u v =>
  simp only [mem_edgeSet]
  constructor
  · intro hadj
    rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with rfl | rfl
    · exact ⟨u, rfl⟩
    · exact ⟨v, Sym2.eq_swap⟩
  · rintro ⟨i, heq⟩
    have hadj : (cycleGraph (k + 3)).Adj i (i + 1) :=
      TauCeti.cycleGraph_adj_add_one (by omega) i
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hadj
    · exact hadj.symm

private lemma cycleGraph_ncard_edgeSet (k : ℕ) :
    (cycleGraph (k + 3)).edgeSet.ncard = k + 3 := by
  have hsum : ∑ v : Fin (k + 3), (cycleGraph (k + 3)).degree v =
      2 * #(cycleGraph (k + 3)).edgeFinset :=
    (cycleGraph (k + 3)).sum_degrees_eq_twice_card_edges
  have hdeg : ∑ v : Fin (k + 3), (cycleGraph (k + 3)).degree v = 2 * (k + 3) := by
    simp [cycleGraph_degree_three_le, Nat.mul_comm]
  have hcard : #(cycleGraph (k + 3)).edgeFinset = k + 3 := by omega
  rw [← Set.ncard_coe_finset (cycleGraph (k + 3)).edgeFinset, coe_edgeFinset] at hcard
  exact hcard

private lemma cycleGraph_cycle_edges_eq_edgeSet (k : ℕ) :
    {e : Sym2 (Fin (k + 3)) | e ∈ (cycleGraph.cycle k).edges} = (cycleGraph (k + 3)).edgeSet := by
  refine Set.eq_of_subset_of_ncard_le (fun _ he ↦ (cycleGraph.cycle k).edges_subset_edgeSet he) ?_
  rw [IsCycleEdgeSet.ncard_eq_length cycleGraph.isCycle_cycle rfl, cycleGraph.length_cycle,
    cycleGraph_ncard_edgeSet]

private lemma cycEdges_eq_image_edgeSet {V : Type*} {k : ℕ} (f : Fin (k + 3) ↪ V) :
    cycEdges f = Sym2.map f '' (cycleGraph (k + 3)).edgeSet := by
  rw [cycleGraph_edgeSet_eq]
  ext e
  simp only [cycEdges, Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨s(i, i + 1), ⟨i, rfl⟩, by rw [← fin_add_one_eq_mod]; rfl⟩
  · rintro ⟨e₀, ⟨i, rfl⟩, rfl⟩
    exact ⟨i, by rw [← fin_add_one_eq_mod]; rfl⟩

private lemma cycEdges_isCycleEdgeSet_top_and_ncard {V : Type*} {k : ℕ} (f : Fin (k + 3) ↪ V) :
    IsCycleEdgeSet (⊤ : SimpleGraph V) (cycEdges f) ∧ (cycEdges f).ncard = k + 3 := by
  let hom : cycleGraph (k + 3) →g (⊤ : SimpleGraph V) :=
    ⟨f, fun h ↦ f.injective.ne h.ne⟩
  have hcyc : ((cycleGraph.cycle k).map hom).IsCycle :=
    cycleGraph.isCycle_cycle.map f.injective
  have hedges : {e : Sym2 V | e ∈ ((cycleGraph.cycle k).map hom).edges} = cycEdges f := by
    rw [cycEdges_eq_image_edgeSet, ← cycleGraph_cycle_edges_eq_edgeSet]
    ext e
    simp [Walk.edges_map, hom]
  refine ⟨⟨f 0, (cycleGraph.cycle k).map hom, hcyc, hedges⟩, ?_⟩
  rw [IsCycleEdgeSet.ncard_eq_length hcyc hedges, Walk.length_map, cycleGraph.length_cycle]

private def dihPerm {k : ℕ} (p : Fin (k + 3) × Bool) : Equiv.Perm (Fin (k + 3)) :=
  if p.2 then
    { toFun := fun i ↦ p.1 + i
      invFun := fun j ↦ j - p.1
      left_inv := fun i ↦ add_sub_cancel_left p.1 i
      right_inv := fun j ↦ add_sub_cancel p.1 j }
  else
    { toFun := fun i ↦ p.1 - i
      invFun := fun j ↦ p.1 - j
      left_inv := fun i ↦ sub_sub_cancel p.1 i
      right_inv := fun j ↦ sub_sub_cancel p.1 j }

private lemma dihPerm_apply_true {k : ℕ} (a i : Fin (k + 3)) :
    dihPerm (a, true) i = a + i := rfl

private lemma dihPerm_apply_false {k : ℕ} (a i : Fin (k + 3)) :
    dihPerm (a, false) i = a - i := rfl

private lemma dihPerm_zero {k : ℕ} (p : Fin (k + 3) × Bool) :
    dihPerm p 0 = p.1 := by
  rcases p with ⟨a, _ | _⟩ <;> simp [dihPerm]

private lemma dihPerm_injective {k : ℕ} :
    Function.Injective (dihPerm (k := k)) := by
  rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
  have ha : a₁ = a₂ := by
    simpa only [dihPerm_zero] using DFunLike.congr_fun h 0
  subst ha
  by_cases hb : b₁ = b₂
  · subst hb; rfl
  · exfalso
    have h1 := DFunLike.congr_fun h 1
    have htwo : ((1 : Fin (k + 3)) + 1) = 0 := by
      cases b₁ <;> cases b₂
      · exact absurd rfl hb
      · simp only [dihPerm_apply_false, dihPerm_apply_true] at h1
        calc (1 : Fin (k + 3)) + 1 = (a₁ + 1) - (a₁ - 1) := by abel
          _ = 0 := sub_eq_zero.mpr h1.symm
      · simp only [dihPerm_apply_false, dihPerm_apply_true] at h1
        calc (1 : Fin (k + 3)) + 1 = (a₁ + 1) - (a₁ - 1) := by abel
          _ = 0 := sub_eq_zero.mpr h1
      · exact absurd rfl hb
    have hval : (((1 : Fin (k + 3)) + 1)).val = 0 := congrArg Fin.val htwo
    rw [Fin.val_add, fin_val_one_of_three] at hval
    have hmod : (1 + 1) % (k + 3) = 2 := Nat.mod_eq_of_lt (by omega)
    omega

private lemma dihPerm_preserves_adj {k : ℕ} (p : Fin (k + 3) × Bool) (i : Fin (k + 3)) :
    (cycleGraph (k + 3)).Adj (dihPerm p i) (dihPerm p (i + 1)) := by
  rcases p with ⟨a, _ | _⟩
  · rw [dihPerm_apply_false, dihPerm_apply_false, cycleGraph_adj]
    left
    abel
  · rw [dihPerm_apply_true, dihPerm_apply_true, cycleGraph_adj]
    right
    abel

private lemma dihPerm_image_edgeSet {k : ℕ} (p : Fin (k + 3) × Bool) :
    Sym2.map (dihPerm p) '' (cycleGraph (k + 3)).edgeSet = (cycleGraph (k + 3)).edgeSet := by
  refine Set.eq_of_subset_of_ncard_le ?_ ?_
  · rintro _ ⟨e, he, rfl⟩
    rw [cycleGraph_edgeSet_eq] at he
    obtain ⟨i, rfl⟩ := he
    exact dihPerm_preserves_adj p i
  · rw [Set.ncard_image_of_injective _ (Sym2.map.injective (dihPerm p).injective)]

private lemma eq_add_of_perm_preserves_adj {k : ℕ} (σ : Equiv.Perm (Fin (k + 3)))
    (hadj : ∀ i : Fin (k + 3), (cycleGraph (k + 3)).Adj (σ i) (σ (i + 1)))
    (h1 : σ 1 = σ 0 + 1) :
    ∀ (m : ℕ) (hm : m < k + 3), σ ⟨m, hm⟩ = σ 0 + ⟨m, hm⟩
  | 0, _ => by simp
  | 1, hm => by
    have hfin1 : (⟨1, hm⟩ : Fin (k + 3)) = 1 := Fin.ext (fin_val_one_of_three k).symm
    rw [hfin1, h1]
  | m + 2, hm => by
    have ih0 := eq_add_of_perm_preserves_adj σ hadj h1 m (by omega)
    have ih1 := eq_add_of_perm_preserves_adj σ hadj h1 (m + 1) (by omega)
    have hsucc1 : (⟨m + 1, by omega⟩ : Fin (k + 3)) + 1 = ⟨m + 2, hm⟩ := fin_mk_add_one hm
    have hsucc0 : (⟨m, by omega⟩ : Fin (k + 3)) + 1 = ⟨m + 1, by omega⟩ :=
      fin_mk_add_one (by omega)
    have hnb : σ ⟨m + 2, hm⟩ ∈ (cycleGraph (k + 3)).neighborSet (σ ⟨m + 1, by omega⟩) := by
      rw [← hsucc1]
      exact hadj ⟨m + 1, by omega⟩
    rw [cycleGraph_neighborSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hnb
    rcases hnb with hprev | hnext
    · exfalso
      have heq : σ ⟨m + 2, hm⟩ = σ ⟨m, by omega⟩ := by
        rw [hprev, ih1, ih0, ← hsucc0]
        abel
      have hidx := σ.injective heq
      have hval := congrArg Fin.val hidx
      dsimp only at hval
      omega
    · rw [hnext, ih1, ← hsucc1]
      abel

private lemma exists_dihPerm_of_preserves_adj {k : ℕ} (σ : Equiv.Perm (Fin (k + 3)))
    (hadj : ∀ i : Fin (k + 3), (cycleGraph (k + 3)).Adj (σ i) (σ (i + 1))) :
    ∃ p : Fin (k + 3) × Bool, σ = dihPerm p := by
  have h01 : σ 1 ∈ (cycleGraph (k + 3)).neighborSet (σ 0) := by
    simpa using hadj 0
  rw [cycleGraph_neighborSet, Set.mem_insert_iff, Set.mem_singleton_iff] at h01
  rcases h01 with hsub | hadd
  · refine ⟨(σ 0, false), Equiv.ext fun ⟨m, hm⟩ ↦ ?_⟩
    let τ : Equiv.Perm (Fin (k + 3)) := σ.trans (dihPerm (0, false))
    have hτ_adj : ∀ i : Fin (k + 3), (cycleGraph (k + 3)).Adj (τ i) (τ (i + 1)) := fun i ↦ by
      change (cycleGraph (k + 3)).Adj (0 - σ i) (0 - σ (i + 1))
      rcases cycleGraph_adj.mp (hadj i) with h | h
      · refine cycleGraph_adj.mpr (Or.inr ?_)
        calc (0 - σ (i + 1)) - (0 - σ i) = σ i - σ (i + 1) := by abel
          _ = 1 := h
      · refine cycleGraph_adj.mpr (Or.inl ?_)
        calc (0 - σ i) - (0 - σ (i + 1)) = σ (i + 1) - σ i := by abel
          _ = 1 := h
    have hτ1 : τ 1 = τ 0 + 1 := by
      change 0 - σ 1 = (0 - σ 0) + 1
      rw [hsub]
      abel
    have hm_eq := eq_add_of_perm_preserves_adj τ hτ_adj hτ1 m hm
    rw [dihPerm_apply_false]
    change 0 - σ ⟨m, hm⟩ = (0 - σ 0) + ⟨m, hm⟩ at hm_eq
    calc σ ⟨m, hm⟩ = 0 - (0 - σ ⟨m, hm⟩) := by abel
      _ = 0 - ((0 - σ 0) + ⟨m, hm⟩) := by rw [hm_eq]
      _ = σ 0 - ⟨m, hm⟩ := by abel
  · refine ⟨(σ 0, true), Equiv.ext fun ⟨m, hm⟩ ↦ ?_⟩
    rw [dihPerm_apply_true]
    exact eq_add_of_perm_preserves_adj σ hadj hadd m hm

private lemma mem_range_of_cycEdges_eq {V : Type*} {k : ℕ} {f f₀ : Fin (k + 3) ↪ V}
    (heq : cycEdges f = cycEdges f₀) (i : Fin (k + 3)) :
    f i ∈ Set.range f₀ := by
  have hmem :
      s(f i, f ⟨(i.1 + 1) % (k + 3), Nat.mod_lt _ i.pos⟩) ∈ cycEdges f₀ := by
    rw [← heq]
    exact ⟨i, rfl⟩
  obtain ⟨j, hj⟩ := hmem
  rcases Sym2.eq_iff.mp hj with ⟨h1, _⟩ | ⟨h1, _⟩
  · exact ⟨j, h1.symm⟩
  · exact ⟨⟨(j.1 + 1) % (k + 3), Nat.mod_lt _ j.pos⟩, h1.symm⟩

private lemma card_fiber_cycEdges {n k : ℕ} (f₀ : Fin (k + 3) ↪ Fin n) :
    #((Finset.univ : Finset (Fin (k + 3) ↪ Fin n)).filter
        (fun f ↦ cycEdges f = cycEdges f₀)) = 2 * (k + 3) := by
  have hbij :
      #((Finset.univ : Finset (Fin (k + 3) ↪ Fin n)).filter
          (fun f ↦ cycEdges f = cycEdges f₀)) =
        #(Finset.univ : Finset (Fin (k + 3) × Bool)) := by
    symm
    refine Finset.card_bij (fun p _ ↦ (dihPerm p).toEmbedding.trans f₀) ?_ ?_ ?_
    · intro p _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [cycEdges_eq_image_edgeSet, cycEdges_eq_image_edgeSet]
      have hmap : Sym2.map ((dihPerm p).toEmbedding.trans f₀) =
          Sym2.map f₀ ∘ Sym2.map (dihPerm p) := by
        ext e
        induction e using Sym2.ind with | _ a b => rfl
      rw [hmap, Set.image_comp, dihPerm_image_edgeSet]
    · intro p₁ _ p₂ _ hEq
      exact dihPerm_injective (Equiv.ext fun i ↦ f₀.injective (DFunLike.congr_fun hEq i))
    · intro f hf
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
      let g : Fin (k + 3) → Fin (k + 3) := fun i ↦ (mem_range_of_cycEdges_eq hf i).choose
      have hg_spec : ∀ i : Fin (k + 3), f₀ (g i) = f i := fun i ↦
        (mem_range_of_cycEdges_eq hf i).choose_spec
      have hg_inj : Function.Injective g := fun i j hij ↦
        f.injective (by rw [← hg_spec i, ← hg_spec j, hij])
      let σ : Equiv.Perm (Fin (k + 3)) :=
        Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hg_inj, rfl⟩)
      have hf_eq : f = σ.toEmbedding.trans f₀ :=
        DFunLike.ext _ _ fun i ↦ (hg_spec i).symm
      have hadj : ∀ i : Fin (k + 3), (cycleGraph (k + 3)).Adj (σ i) (σ (i + 1)) := by
        intro i
        have hedge : Sym2.map f₀ '' (Sym2.map σ '' (cycleGraph (k + 3)).edgeSet) =
            Sym2.map f₀ '' (cycleGraph (k + 3)).edgeSet := by
          have hcomp : Sym2.map f₀ '' (Sym2.map σ '' (cycleGraph (k + 3)).edgeSet) =
              Sym2.map (σ.toEmbedding.trans f₀) '' (cycleGraph (k + 3)).edgeSet := by
            rw [← Set.image_comp]
            congr 1; ext e; induction e using Sym2.ind with | _ a b => rfl
          rw [hcomp, ← hf_eq, ← cycEdges_eq_image_edgeSet, ← cycEdges_eq_image_edgeSet, hf]
        have hσedge : Sym2.map σ '' (cycleGraph (k + 3)).edgeSet =
            (cycleGraph (k + 3)).edgeSet :=
          Set.image_injective.mpr (Sym2.map.injective f₀.injective) hedge
        have hi_mem : s(i, i + 1) ∈ (cycleGraph (k + 3)).edgeSet :=
          TauCeti.cycleGraph_adj_add_one (by omega) i
        have hσi : s(σ i, σ (i + 1)) ∈ (cycleGraph (k + 3)).edgeSet := by
          rw [← hσedge]
          exact ⟨s(i, i + 1), hi_mem, rfl⟩
        exact hσi
      obtain ⟨p, hp⟩ := exists_dihPerm_of_preserves_adj σ hadj
      exact ⟨p, Finset.mem_univ p, by rw [← hp]; exact hf_eq.symm⟩
  rw [hbij, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Nat.mul_comm]

/-- **Exact complete-graph `t`-cycle count (`ℕ` identity)**: for `3 ≤ t ≤ n`, twice `t` times the
number of unoriented `t`-cycles in `(⊤ : SimpleGraph (Fin n))` equals `(n.choose t) * t!`. -/
theorem two_mul_ncard_isCycleEdgeSet_top {n t : ℕ} (ht3 : 3 ≤ t) (htn : t ≤ n) :
    2 * t * {s : Set (Sym2 (Fin n)) |
        IsCycleEdgeSet (⊤ : SimpleGraph (Fin n)) s ∧ s.ncard = t}.ncard =
      n.choose t * t.factorial := by
  classical
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, t = k + 3 := ⟨t - 3, by omega⟩
  let Cyc : Finset (Set (Sym2 (Fin n))) :=
    ({s : Set (Sym2 (Fin n)) |
      IsCycleEdgeSet (⊤ : SimpleGraph (Fin n)) s ∧ s.ncard = k + 3}.toFinite).toFinset
  have hncard : {s : Set (Sym2 (Fin n)) |
      IsCycleEdgeSet (⊤ : SimpleGraph (Fin n)) s ∧ s.ncard = k + 3}.ncard = #Cyc :=
    Set.ncard_eq_toFinset_card _ _
  have hmaps : Set.MapsTo cycEdges
      ((Finset.univ : Finset (Fin (k + 3) ↪ Fin n)) : Set (Fin (k + 3) ↪ Fin n))
      (Cyc : Set (Set (Sym2 (Fin n)))) := by
    intro f _
    simp only [Cyc, Finset.mem_coe, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    exact cycEdges_isCycleEdgeSet_top_and_ncard f
  have hsum : #(Finset.univ : Finset (Fin (k + 3) ↪ Fin n)) =
      ∑ s ∈ Cyc,
        #((Finset.univ : Finset (Fin (k + 3) ↪ Fin n)).filter
          (fun f ↦ cycEdges f = s)) :=
    Finset.card_eq_sum_card_fiberwise hmaps
  have hfib : ∀ s ∈ Cyc,
      #((Finset.univ : Finset (Fin (k + 3) ↪ Fin n)).filter
        (fun f ↦ cycEdges f = s)) = 2 * (k + 3) := by
    intro s hs
    simp only [Cyc, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hs
    obtain ⟨_, f₀, rfl⟩ := hs.1.exists_injective_fin hs.2
    exact card_fiber_cycEdges f₀
  have hdesc : n.descFactorial (k + 3) = n.choose (k + 3) * (k + 3).factorial := by
    apply Nat.mul_right_cancel (n - (k + 3)).factorial_pos
    rw [Nat.choose_mul_factorial_mul_factorial htn, ← Nat.factorial_mul_descFactorial htn,
      Nat.mul_comm]
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, Finset.card_univ,
    Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin, hdesc] at hsum
  rw [hncard]
  linarith

/-- **Exact complete-graph `t`-cycle count (real-cast form)**: for `3 ≤ t ≤ n`, the number of
unoriented `t`-cycles in `(⊤ : SimpleGraph (Fin n))` equals `(n.choose t) * (t! / (2 * t))` in
`ℝ`. -/
theorem ncard_isCycleEdgeSet_top_cast {n t : ℕ} (ht3 : 3 ≤ t) (htn : t ≤ n) :
    ({s : Set (Sym2 (Fin n)) |
        IsCycleEdgeSet (⊤ : SimpleGraph (Fin n)) s ∧ s.ncard = t}.ncard : ℝ) =
      (n.choose t : ℝ) * ((t.factorial : ℝ) / (2 * (t : ℝ))) := by
  have hnat := two_mul_ncard_isCycleEdgeSet_top ht3 htn
  have hreal : (2 : ℝ) * (t : ℝ) *
      ({s : Set (Sym2 (Fin n)) |
        IsCycleEdgeSet (⊤ : SimpleGraph (Fin n)) s ∧ s.ncard = t}.ncard : ℝ) =
      (n.choose t : ℝ) * (t.factorial : ℝ) := by
    exact_mod_cast hnat
  have htpos : (0 : ℝ) < 2 * (t : ℝ) := by positivity
  rw [← mul_div_assoc, eq_div_iff htpos.ne']
  linarith

/-- Benchmark check: the triangle `cycleGraph 3` has `shortCycleCount 3 = 1`. -/
@[simp]
theorem shortCycleCount_cycleGraph_three :
    shortCycleCount (cycleGraph 3) 3 = 1 := by
  rw [cycleGraph_three_eq_top, shortCycleCount_eq_sum_Icc, Finset.Icc_self, Finset.sum_singleton]
  have h := two_mul_ncard_isCycleEdgeSet_top (n := 3) (t := 3) (by omega) (by omega)
  have h6 : (3 : ℕ).choose 3 * (3 : ℕ).factorial = 6 := by decide
  rw [h6] at h
  omega

end Cycles

end Papers.arxiv_2210_15162
