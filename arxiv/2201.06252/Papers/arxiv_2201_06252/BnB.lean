module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianrong Zhou, Kun He, Jiongzhi Zheng,
   Chu-Min Li, Yanli Liu, "A Strengthened Branch and Bound Algorithm for the Maximum Common
   (Connected) Subgraph Problem", arXiv:2201.06252, https://arxiv.org/abs/2201.06252. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Rat.Defs
public import Papers.arxiv_2201_06252.Defs

import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Pairwise
import Mathlib.Tactic.Linarith

/-!
# Branch-and-Bound Framework, McSplit, McSplit+RL, and Long-Short Memory (LSM)

This module formalizes Sections 3.1, 3.2, and 4.2 of
Jianrong Zhou, Kun He, Jiongzhi Zheng, Chu-Min Li, and Yanli Liu,
*A Strengthened Branch and Bound Algorithm for the Maximum Common (Connected) Subgraph Problem*
(`arXiv:2201.06252`, `main.tex`):

* **Bidomain invariants & Eq. (1) upper bound** (`main.tex:279-309`):
  `isBidomainPartition_initBidomains`, `isBidomainPartition_divideBidomains`,
  `isBidomainPartition_removeLeftVertex`, and `size_le_add_overEstimate` proving that
  `|S_cur| + overEstimate(D)` upper-bounds every valid candidate extension of `(S_cur, D)`.
* **Eq. (2) bound-reduction reward** (`main.tex:334-337`): `boundReward`,
  `overEstimate_divideBidomains_le`, and `one_le_boundReward`.
* **Algorithm 1 (`mcsBnB`, `mcsSolve`, `main.tex:233-261`, `307`)**: exact terminating
  depth-first Branch-and-Bound algorithm parameterized over stateful branching heuristics, with
  full soundness and optimality proof `mcsSolve_isMCS`.
* **McSplit (`main.tex:318-324`), McSplit+RL (`main.tex:329-358`, Eq. (3)), and Long-Short Memory
  (`main.tex:398-429`, Eq. (4))**: concrete heuristic instances, independent row-decay and
  order-preservation theorems for LSM (`lsmUpdate`), and exact MCS optimality for all three
  solvers (`mcSplitSolve_isMCS`, `mcSplitRLSolve_isMCS`, `mcSplitLSMSolve_isMCS`).
-/

public section

namespace Papers.arxiv_2201_06252

/-! ### Bidomain Partition Invariants and Termination Measures -/

section BidomainInvariants

variable {V₀ V₁ : Type*} {G₀ : SimpleGraph V₀} {G₁ : SimpleGraph V₁}

/-- Initial bidomain list `{⟨V(G₀), V(G₁)⟩}` forms a valid partition for the empty matching
(`main.tex:307`). -/
theorem isBidomainPartition_initBidomains [Fintype V₀] [Fintype V₁] [DecidableEq V₀]
    [DecidableEq V₁] (G₀ : SimpleGraph V₀) (G₁ : SimpleGraph V₁) :
    IsBidomainPartition G₀ G₁ (CommonSubgraph.empty G₀ G₁) (initBidomains V₀ V₁) := by
  by_cases h0 : Nonempty V₀
  · by_cases h1 : Nonempty V₁
    · rw [initBidomains_eq_of_nonempty]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro d hd
        simp only [List.mem_singleton] at hd
        subst hd
        exact ⟨Finset.univ_nonempty, Finset.univ_nonempty⟩
      · intro d _
        simp
      · intro d _
        simp
      · exact List.pairwise_singleton _ _
      · exact List.pairwise_singleton _ _
      · intro _ _ _ _ _ _ _ _ hab
        simp at hab
      · intro i j hij
        exfalso
        apply hij
        ext
        have hi : i.1 < 1 := i.2
        have hj : j.1 < 1 := j.2
        omega
    · have : IsEmpty V₁ := not_nonempty_iff.mp h1
      rw [initBidomains_eq_nil_of_isEmpty_right]
      exact ⟨by simp, by simp, by simp, List.Pairwise.nil, List.Pairwise.nil, by simp,
        fun i ↦ Fin.elim0 i⟩
  · have : IsEmpty V₀ := not_nonempty_iff.mp h0
    rw [initBidomains_eq_nil_of_isEmpty_left]
    exact ⟨by simp, by simp, by simp, List.Pairwise.nil, List.Pairwise.nil, by simp,
      fun i ↦ Fin.elim0 i⟩

/-- Every common induced subgraph of `G₀` and `G₁` is a candidate extension of the initial
state `(∅, initBidomains V₀ V₁)` (`main.tex:307`). -/
theorem isCandidateExtension_initBidomains [Fintype V₀] [Fintype V₁] [DecidableEq V₀]
    [DecidableEq V₁] (T : CommonSubgraph G₀ G₁) :
    IsCandidateExtension (CommonSubgraph.empty G₀ G₁) (initBidomains V₀ V₁) T := by
  refine ⟨CommonSubgraph.empty_extends T, fun u v _ _ ↦ ?_⟩
  have : Nonempty V₀ := ⟨u⟩
  have : Nonempty V₁ := ⟨v⟩
  rw [initBidomains_eq_of_nonempty]
  simp

private lemma divideBidomain_left_subset [DecidableEq V₀] [DecidableEq V₁]
    [DecidableRel G₀.Adj] [DecidableRel G₁.Adj] {p : V₀} {q : V₁} {d d' : Bidomain V₀ V₁}
    (hd' : d' ∈ divideBidomain G₀ G₁ p q d) : d'.left ⊆ d.left.erase p := by
  rw [mem_divideBidomain_iff] at hd'
  rcases hd'.2 with rfl | rfl <;> exact Finset.filter_subset _ _

private lemma divideBidomain_right_subset [DecidableEq V₀] [DecidableEq V₁]
    [DecidableRel G₀.Adj] [DecidableRel G₁.Adj] {p : V₀} {q : V₁} {d d' : Bidomain V₀ V₁}
    (hd' : d' ∈ divideBidomain G₀ G₁ p q d) : d'.right ⊆ d.right.erase q := by
  rw [mem_divideBidomain_iff] at hd'
  rcases hd'.2 with rfl | rfl <;> exact Finset.filter_subset _ _

private lemma pairwise_flatMap_of_disjoint {α β : Type*} {L : List α} {f : α → List β}
    {R : β → β → Prop}
    (hinner : ∀ a ∈ L, (f a).Pairwise R)
    (houter : L.Pairwise (fun a₁ a₂ ↦ ∀ b₁ ∈ f a₁, ∀ b₂ ∈ f a₂, R b₁ b₂)) :
    (L.flatMap f).Pairwise R := by
  induction L with
  | nil => simp
  | cons a as ih =>
    simp only [List.flatMap_cons, List.pairwise_append]
    rw [List.pairwise_cons] at houter
    refine ⟨hinner a (List.mem_cons_self ..),
      ih (fun x hx ↦ hinner x (List.mem_cons_of_mem _ hx)) houter.2, ?_⟩
    intro b₁ hb₁ b₂ hb₂
    rw [List.mem_flatMap] at hb₂
    rcases hb₂ with ⟨a₂, ha₂, hb₂⟩
    exact houter.1 a₂ ha₂ b₁ hb₁ b₂ hb₂

private lemma pairwise_iff_getElem_ne {α : Type*} {L : List α} {R : α → α → Prop}
    (hR : ∀ ⦃x y⦄, R x y → R y x) :
    L.Pairwise R ↔ ∀ ⦃i j : Fin L.length⦄, i ≠ j → R L[i] L[j] := by
  rw [List.pairwise_iff_getElem]
  constructor
  · intro h i j hij
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · exact h i.1 j.1 i.2 j.2 hlt
    · exact hR (h j.1 i.1 j.2 i.2 hgt)
  · intro h i j hi hj hlt
    exact h (i := ⟨i, hi⟩) (j := ⟨j, hj⟩) (Fin.ne_of_val_ne (Nat.ne_of_lt hlt))

private lemma mem_divideBidomains_iff [DecidableEq V₀] [DecidableEq V₁]
    [DecidableRel G₀.Adj] [DecidableRel G₁.Adj] {D : List (Bidomain V₀ V₁)}
    {p : V₀} {q : V₁} {d' : Bidomain V₀ V₁} :
    d' ∈ divideBidomains G₀ G₁ D p q ↔ ∃ d ∈ D, d' ∈ divideBidomain G₀ G₁ p q d := by
  rw [divideBidomains_eq_flatMap, List.mem_flatMap]

/-- Dividing a valid bidomain partition by a newly matched pair `(p, q)` from one of its bidomains
preserves `IsBidomainPartition` (`main.tex:289`). -/
theorem isBidomainPartition_divideBidomains [DecidableEq V₀] [DecidableEq V₁]
    [DecidableRel G₀.Adj] [DecidableRel G₁.Adj]
    {S : CommonSubgraph G₀ G₁} {D : List (Bidomain V₀ V₁)}
    (hD : IsBidomainPartition G₀ G₁ S D) {d₀ : Bidomain V₀ V₁} (hd₀ : d₀ ∈ D)
    {p : V₀} {q : V₁} (hp : p ∈ d₀.left) (hq : q ∈ d₀.right) :
    IsBidomainPartition G₀ G₁
      (S.insertPair p q (canExtend_of_mem_bidomain hD hd₀ hp hq))
      (divideBidomains G₀ G₁ D p q) := by
  have hdisjL : (divideBidomains G₀ G₁ D p q).Pairwise (fun d₁ d₂ ↦ Disjoint d₁.left d₂.left) := by
    rw [divideBidomains_eq_flatMap]
    refine pairwise_flatMap_of_disjoint
      (fun d _ ↦ divideBidomain_pairwise_left (G₀ := G₀) (G₁ := G₁) p q d) ?_
    refine hD.pairwise_left.imp ?_
    intro d₁ d₂ hdisj b₁ hb₁ b₂ hb₂
    exact hdisj.mono
      ((divideBidomain_left_subset hb₁).trans (Finset.erase_subset _ _))
      ((divideBidomain_left_subset hb₂).trans (Finset.erase_subset _ _))
  have hdisjR : (divideBidomains G₀ G₁ D p q).Pairwise
      (fun d₁ d₂ ↦ Disjoint d₁.right d₂.right) := by
    rw [divideBidomains_eq_flatMap]
    refine pairwise_flatMap_of_disjoint
      (fun d _ ↦ divideBidomain_pairwise_right (G₀ := G₀) (G₁ := G₁) p q d) ?_
    refine hD.pairwise_right.imp ?_
    intro d₁ d₂ hdisj b₁ hb₁ b₂ hb₂
    exact hdisj.mono
      ((divideBidomain_right_subset hb₁).trans (Finset.erase_subset _ _))
      ((divideBidomain_right_subset hb₂).trans (Finset.erase_subset _ _))
  refine ⟨?_, ?_, ?_, hdisjL, hdisjR, ?_, ?_⟩
  · intro d' hd'
    obtain ⟨d, _, hd'⟩ := mem_divideBidomains_iff.mp hd'
    exact (mem_divideBidomain_iff.mp hd').1
  · intro d' hd'
    obtain ⟨d, hd, hd'⟩ := mem_divideBidomains_iff.mp hd'
    rw [CommonSubgraph.insertPair_dom, Finset.disjoint_right]
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl | huS
    · intro hmem
      exact (Finset.mem_erase.mp (divideBidomain_left_subset hd' hmem)).1 rfl
    · intro hmem
      exact Finset.disjoint_left.mp (hD.disjoint_dom d hd)
        (Finset.erase_subset _ _ (divideBidomain_left_subset hd' hmem)) huS
  · intro d' hd'
    obtain ⟨d, hd, hd'⟩ := mem_divideBidomains_iff.mp hd'
    rw [CommonSubgraph.insertPair_ran, Finset.disjoint_right]
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hvS
    · intro hmem
      exact (Finset.mem_erase.mp (divideBidomain_right_subset hd' hmem)).1 rfl
    · intro hmem
      exact Finset.disjoint_left.mp (hD.disjoint_ran d hd)
        (Finset.erase_subset _ _ (divideBidomain_right_subset hd' hmem)) hvS
  · intro d' hd' u hu v hv a b hab
    obtain ⟨d, hd, hd'⟩ := mem_divideBidomains_iff.mp hd'
    rw [CommonSubgraph.insertPair_pairs, Finset.mem_insert, Prod.mk.injEq] at hab
    rcases hab with ⟨rfl, rfl⟩ | hab
    · rcases (mem_divideBidomain_iff.mp hd').2 with rfl | rfl
      · have hu' := (Finset.mem_filter.mp hu).2
        have hv' := (Finset.mem_filter.mp hv).2
        simp [hu', hv']
      · have hu' := (Finset.mem_filter.mp hu).2
        have hv' := (Finset.mem_filter.mp hv).2
        simp [hu', hv']
    · exact hD.compat d hd u (Finset.erase_subset _ _ (divideBidomain_left_subset hd' hu))
        v (Finset.erase_subset _ _ (divideBidomain_right_subset hd' hv)) hab
  · intro i j hij u hu v hv
    have hi_mem : (divideBidomains G₀ G₁ D p q)[i] ∈ divideBidomains G₀ G₁ D p q :=
      List.getElem_mem i.2
    have hj_mem : (divideBidomains G₀ G₁ D p q)[j] ∈ divideBidomains G₀ G₁ D p q :=
      List.getElem_mem j.2
    obtain ⟨d₁, hd₁, hi_d₁⟩ := mem_divideBidomains_iff.mp hi_mem
    obtain ⟨d₂, hd₂, hj_d₂⟩ := mem_divideBidomains_iff.mp hj_mem
    obtain ⟨idx₁, hidx₁, rfl⟩ := List.getElem_of_mem hd₁
    obtain ⟨idx₂, hidx₂, rfl⟩ := List.getElem_of_mem hd₂
    have hu₁ : u ∈ D[idx₁].left :=
      Finset.erase_subset _ _ (divideBidomain_left_subset hi_d₁ hu)
    have hv₂ : v ∈ D[idx₂].right :=
      Finset.erase_subset _ _ (divideBidomain_right_subset hj_d₂ hv)
    by_cases hidx : (⟨idx₁, hidx₁⟩ : Fin D.length) = ⟨idx₂, hidx₂⟩
    · have hidx_eq : idx₁ = idx₂ := congrArg Fin.val hidx
      subst hidx_eq
      have hdisj_ij := (pairwise_iff_getElem_ne (fun _ _ h ↦ h.symm)).mp hdisjL hij
      rcases (mem_divideBidomain_iff.mp hi_d₁).2 with hi_eq | hi_eq <;>
      rcases (mem_divideBidomain_iff.mp hj_d₂).2 with hj_eq | hj_eq
      · exfalso
        rw [hi_eq, hj_eq] at hdisj_ij
        rw [hi_eq] at hu
        exact Finset.disjoint_left.mp hdisj_ij hu hu
      · refine ⟨p, q, ?_, ?_⟩
        · simp
        · rw [hi_eq] at hu; rw [hj_eq] at hv
          have hu' := (Finset.mem_filter.mp hu).2
          have hv' := (Finset.mem_filter.mp hv).2
          simp [hu', hv']
      · refine ⟨p, q, ?_, ?_⟩
        · simp
        · rw [hi_eq] at hu; rw [hj_eq] at hv
          have hu' := (Finset.mem_filter.mp hu).2
          have hv' := (Finset.mem_filter.mp hv).2
          simp [hu', hv']
      · exfalso
        rw [hi_eq, hj_eq] at hdisj_ij
        rw [hi_eq] at hu
        exact Finset.disjoint_left.mp hdisj_ij hu hu
    · obtain ⟨a, b, hab, hne⟩ := hD.complete hidx u hu₁ v hv₂
      exact ⟨a, b, by rw [CommonSubgraph.insertPair_pairs]; exact Finset.mem_insert_of_mem hab, hne⟩

/-- Removing a left vertex `p` from a valid bidomain partition preserves `IsBidomainPartition`
(`main.tex:257`). -/
theorem isBidomainPartition_removeLeftVertex [DecidableEq V₀] [DecidableEq V₁]
    {S : CommonSubgraph G₀ G₁} {D : List (Bidomain V₀ V₁)}
    (hD : IsBidomainPartition G₀ G₁ S D) (p : V₀) :
    IsBidomainPartition G₀ G₁ S (removeLeftVertex D p) := by
  have hdisjL := removeLeftVertex_pairwise_left hD.pairwise_left p
  have hdisjR := removeLeftVertex_pairwise_right hD.pairwise_right p
  refine ⟨?_, ?_, ?_, hdisjL, hdisjR, ?_, ?_⟩
  · intro d' hd'
    obtain ⟨_, _, _, hv⟩ := mem_removeLeftVertex_iff.mp hd'
    exact hv
  · intro d' hd'
    obtain ⟨d, hd, rfl, _⟩ := mem_removeLeftVertex_iff.mp hd'
    exact (hD.disjoint_dom d hd).mono_left (Finset.erase_subset _ _)
  · intro d' hd'
    obtain ⟨d, hd, rfl, _⟩ := mem_removeLeftVertex_iff.mp hd'
    exact hD.disjoint_ran d hd
  · intro d' hd' u hu v hv a b hab
    obtain ⟨d, hd, rfl, _⟩ := mem_removeLeftVertex_iff.mp hd'
    exact hD.compat d hd u (Finset.erase_subset _ _ hu) v hv hab
  · intro i j hij u hu v hv
    have hi_mem : (removeLeftVertex D p)[i] ∈ removeLeftVertex D p := List.getElem_mem i.2
    have hj_mem : (removeLeftVertex D p)[j] ∈ removeLeftVertex D p := List.getElem_mem j.2
    obtain ⟨d₁, hd₁, h₁, _⟩ := mem_removeLeftVertex_iff.mp hi_mem
    obtain ⟨d₂, hd₂, h₂, _⟩ := mem_removeLeftVertex_iff.mp hj_mem
    obtain ⟨idx₁, hidx₁, rfl⟩ := List.getElem_of_mem hd₁
    obtain ⟨idx₂, hidx₂, rfl⟩ := List.getElem_of_mem hd₂
    have hu₁ : u ∈ D[idx₁].left := by
      rw [h₁] at hu
      exact Finset.erase_subset _ _ hu
    have hv₂ : v ∈ D[idx₂].right := by
      rw [h₂] at hv
      exact hv
    have hidx : (⟨idx₁, hidx₁⟩ : Fin D.length) ≠ ⟨idx₂, hidx₂⟩ := by
      intro heq
      have hidx_eq : idx₁ = idx₂ := congrArg Fin.val heq
      subst hidx_eq
      have hdisj_ij := (pairwise_iff_getElem_ne (fun _ _ h ↦ h.symm)).mp hdisjL hij
      rw [h₁, h₂] at hdisj_ij
      rw [h₁] at hu
      exact Finset.disjoint_left.mp hdisj_ij hu hu
    exact hD.complete hidx u hu₁ v hv₂

/-- In a valid bidomain partition, any candidate pair `(u, v)` whose connectivity to `S` agrees
belongs to the same bidomain. -/
theorem exists_mem_same_bidomain_of_adj_iff [DecidableEq V₀] [DecidableEq V₁]
    {S : CommonSubgraph G₀ G₁} {D : List (Bidomain V₀ V₁)}
    (hD : IsBidomainPartition G₀ G₁ S D) {u : V₀} {v : V₁}
    (hu : u ∈ leftUnion D) (hv : v ∈ rightUnion D)
    (hadj : ∀ ⦃a : V₀⦄ ⦃b : V₁⦄, (a, b) ∈ S.pairs → (G₀.Adj u a ↔ G₁.Adj v b)) :
    ∃ d ∈ D, u ∈ d.left ∧ v ∈ d.right := by
  obtain ⟨d₁, hd₁, hu₁⟩ := mem_leftUnion_iff.mp hu
  obtain ⟨d₂, hd₂, hv₂⟩ := mem_rightUnion_iff.mp hv
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hd₁
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hd₂
  by_cases hij : (⟨i, hi⟩ : Fin D.length) = ⟨j, hj⟩
  · have hval : i = j := congrArg Fin.val hij
    subst hval
    exact ⟨D[i], List.getElem_mem hi, hu₁, hv₂⟩
  · exfalso
    obtain ⟨a, b, hab, hne⟩ := hD.complete hij u hu₁ v hv₂
    exact hne (hadj hab)

/-! ### Upper Bound Soundness (Equation 1) and Bound-Reduction Reward (Equation 2) -/

private lemma card_le_overEstimate_of_mem (D : List (Bidomain V₀ V₁)) (R : Finset (V₀ × V₁))
    (hl : ∀ ⦃u : V₀⦄ ⦃v₁ v₂ : V₁⦄, (u, v₁) ∈ R → (u, v₂) ∈ R → v₁ = v₂)
    (hr : ∀ ⦃u₁ u₂ : V₀⦄ ⦃v : V₁⦄, (u₁, v) ∈ R → (u₂, v) ∈ R → u₁ = u₂)
    (hmem : ∀ ⦃u : V₀⦄ ⦃v : V₁⦄, (u, v) ∈ R → ∃ d ∈ D, u ∈ d.left ∧ v ∈ d.right) :
    R.card ≤ overEstimate D := by
  classical
  induction D generalizing R with
  | nil =>
    have hR : R = ∅ := by
      ext ⟨u, v⟩
      simp only [Finset.notMem_empty, iff_false]
      intro huv
      obtain ⟨_, hd, _⟩ := hmem huv
      simp at hd
    simp [hR]
  | cons d ds ih =>
    set R₁ := R.filter (fun pq ↦ pq.1 ∈ d.left ∧ pq.2 ∈ d.right)
    set R₂ := R.filter (fun pq ↦ ¬ (pq.1 ∈ d.left ∧ pq.2 ∈ d.right))
    have hcard : R.card = R₁.card + R₂.card := by
      have := Finset.card_filter_add_card_filter_not (s := R)
        (p := fun pq : V₀ × V₁ ↦ pq.1 ∈ d.left ∧ pq.2 ∈ d.right)
      exact this.symm
    have hR₁_left : R₁.card ≤ d.left.card := by
      have hinj : Set.InjOn Prod.fst (R₁ : Set (V₀ × V₁)) := by
        intro x hx y hy hxy
        exact Prod.ext hxy (hl (Finset.mem_filter.mp hx).1 (hxy ▸ (Finset.mem_filter.mp hy).1))
      calc R₁.card = (R₁.image Prod.fst).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ d.left.card := Finset.card_le_card (by
          intro u hu
          rcases Finset.mem_image.mp hu with ⟨⟨a, b⟩, hab, rfl⟩
          exact (Finset.mem_filter.mp hab).2.1)
    have hR₁_right : R₁.card ≤ d.right.card := by
      have hinj : Set.InjOn Prod.snd (R₁ : Set (V₀ × V₁)) := by
        intro x hx y hy hxy
        exact Prod.ext (hr (Finset.mem_filter.mp hx).1 (hxy ▸ (Finset.mem_filter.mp hy).1)) hxy
      calc R₁.card = (R₁.image Prod.snd).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ d.right.card := Finset.card_le_card (by
          intro v hv
          rcases Finset.mem_image.mp hv with ⟨⟨a, b⟩, hab, rfl⟩
          exact (Finset.mem_filter.mp hab).2.2)
    have hR₁ : R₁.card ≤ d.bound := by
      rw [Bidomain.bound_eq_min]
      exact le_min hR₁_left hR₁_right
    have hR₂ : R₂.card ≤ overEstimate ds := by
      refine ih R₂
        (fun _ _ _ h₁ h₂ ↦ hl (Finset.mem_filter.mp h₁).1 (Finset.mem_filter.mp h₂).1)
        (fun _ _ _ h₁ h₂ ↦ hr (Finset.mem_filter.mp h₁).1 (Finset.mem_filter.mp h₂).1)
        (fun u v huv ↦ ?_)
      obtain ⟨huvR, hnotd⟩ := Finset.mem_filter.mp huv
      obtain ⟨d', hd', hu', hv'⟩ := hmem huvR
      rcases List.mem_cons.mp hd' with rfl | hd's
      · exact (hnotd ⟨hu', hv'⟩).elim
      · exact ⟨d', hd's, hu', hv'⟩
    rw [hcard, overEstimate_cons]
    exact Nat.add_le_add hR₁ hR₂

/-- **Upper Bound Soundness (Equation 1, `main.tex:302-305`)**: in any valid bidomain partition `D`
for `S`, every candidate extension `T` of `(S, D)` satisfies `|T| ≤ |S| + overEstimate(D)`. -/
theorem size_le_add_overEstimate [DecidableEq V₀] [DecidableEq V₁]
    {S T : CommonSubgraph G₀ G₁} {D : List (Bidomain V₀ V₁)}
    (hD : IsBidomainPartition G₀ G₁ S D) (hT : IsCandidateExtension S D T) :
    T.size ≤ S.size + overEstimate D := by
  set R := T.pairs \ S.pairs
  have hcard : T.size = S.size + R.card := by
    rw [CommonSubgraph.size_eq_card, CommonSubgraph.size_eq_card]
    have hsub : S.pairs ⊆ T.pairs := (CommonSubgraph.extends_iff S T).mp hT.extends_base
    have hsum : R.card + S.pairs.card = T.pairs.card := Finset.card_sdiff_add_card_eq_card hsub
    omega
  rw [hcard]
  refine Nat.add_le_add_left ?_ S.size
  refine card_le_overEstimate_of_mem D R
    (fun _ _ _ h₁ h₂ ↦ T.left_unique (Finset.mem_sdiff.mp h₁).1 (Finset.mem_sdiff.mp h₂).1)
    (fun _ _ _ h₁ h₂ ↦ T.right_unique (Finset.mem_sdiff.mp h₁).1 (Finset.mem_sdiff.mp h₂).1)
    (fun u v huv ↦ ?_)
  obtain ⟨huvT, huvS⟩ := Finset.mem_sdiff.mp huv
  obtain ⟨hu, hv⟩ := hT.mem_candidates huvT huvS
  exact exists_mem_same_bidomain_of_adj_iff hD hu hv
    (fun a b hab ↦ T.adj_iff huvT ((CommonSubgraph.extends_iff S T).mp hT.extends_base hab))

/-- The bound-reduction reward `r(p, q) = overEstimate(D) - overEstimate(D')` from Equation (2)
(`main.tex:336`). -/
def boundReward (G₀ : SimpleGraph V₀) (G₁ : SimpleGraph V₁) [DecidableEq V₀] [DecidableEq V₁]
    [DecidableRel G₀.Adj] [DecidableRel G₁.Adj] (D : List (Bidomain V₀ V₁)) (p : V₀) (q : V₁) :
    ℕ :=
  overEstimate D - overEstimate (divideBidomains G₀ G₁ D p q)

/-- Dividing a bidomain list never increases `overEstimate`. -/
theorem overEstimate_divideBidomains_le [DecidableEq V₀] [DecidableEq V₁]
    [DecidableRel G₀.Adj] [DecidableRel G₁.Adj] (D : List (Bidomain V₀ V₁)) (p : V₀) (q : V₁) :
    overEstimate (divideBidomains G₀ G₁ D p q) ≤ overEstimate D := by
  induction D with
  | nil => simp
  | cons d ds ih =>
    rw [divideBidomains_cons, overEstimate_append, overEstimate_cons]
    have hd : overEstimate (divideBidomain G₀ G₁ p q d) ≤ d.bound := by
      have h1 := overEstimate_divideBidomain_le (G₀ := G₀) (G₁ := G₁) p q d
      have hl : (d.left.erase p).card ≤ d.left.card := Finset.card_erase_le
      have hr : (d.right.erase q).card ≤ d.right.card := Finset.card_erase_le
      rw [Bidomain.bound_eq_min]
      omega
    exact Nat.add_le_add hd ih

/-- Matching a vertex pair `(p, q)` from some bidomain in `D` strictly decreases `overEstimate`
by at least `1`, so the Equation (2) reward `r(p, q)` is at least `1` (`main.tex:336`). -/
theorem one_le_boundReward [DecidableEq V₀] [DecidableEq V₁]
    [DecidableRel G₀.Adj] [DecidableRel G₁.Adj] {D : List (Bidomain V₀ V₁)}
    {d₀ : Bidomain V₀ V₁} (hd₀ : d₀ ∈ D) {p : V₀} {q : V₁}
    (hp : p ∈ d₀.left) (hq : q ∈ d₀.right) :
    1 ≤ boundReward G₀ G₁ D p q := by
  unfold boundReward
  have hlt : overEstimate (divideBidomains G₀ G₁ D p q) + 1 ≤ overEstimate D := by
    induction D with
    | nil => simp at hd₀
    | cons d ds ih =>
      rw [divideBidomains_cons, overEstimate_append, overEstimate_cons]
      rcases List.mem_cons.mp hd₀ with h_eq | hmem
      · subst h_eq
        have h1 := overEstimate_divideBidomain_le (G₀ := G₀) (G₁ := G₁) p q d₀
        have hl : (d₀.left.erase p).card + 1 = d₀.left.card := Finset.card_erase_add_one hp
        have hr : (d₀.right.erase q).card + 1 = d₀.right.card := Finset.card_erase_add_one hq
        have htail := overEstimate_divideBidomains_le (G₀ := G₀) (G₁ := G₁) ds p q
        rw [Bidomain.bound_eq_min]
        omega
      · have h1 := overEstimate_divideBidomain_le (G₀ := G₀) (G₁ := G₁) p q d
        have hl : (d.left.erase p).card ≤ d.left.card := Finset.card_erase_le
        have hr : (d.right.erase q).card ≤ d.right.card := Finset.card_erase_le
        have htail := ih hmem
        rw [Bidomain.bound_eq_min]
        omega
  omega

/-- The total upper bound `|S| + overEstimate(D)` is monotonically non-increasing when matching
any bidomain pair `(p, q)`. -/
theorem upperBound_divideBidomains_le [DecidableEq V₀] [DecidableEq V₁]
    [DecidableRel G₀.Adj] [DecidableRel G₁.Adj] {S : CommonSubgraph G₀ G₁}
    {D : List (Bidomain V₀ V₁)} {d₀ : Bidomain V₀ V₁} (hd₀ : d₀ ∈ D)
    {p : V₀} {q : V₁} (hp : p ∈ d₀.left) (hq : q ∈ d₀.right) :
    overEstimate (divideBidomains G₀ G₁ D p q) + (S.size + 1) ≤ overEstimate D + S.size := by
  have h1 := one_le_boundReward (G₀ := G₀) (G₁ := G₁) hd₀ hp hq
  have hle := overEstimate_divideBidomains_le (G₀ := G₀) (G₁ := G₁) D p q
  unfold boundReward at h1
  omega

/-! ### Termination Measure Lemmas for Algorithm 1 -/

lemma totalLeftCard_divideBidomains_le [DecidableEq V₀] [DecidableEq V₁]
    [DecidableRel G₀.Adj] [DecidableRel G₁.Adj] (D : List (Bidomain V₀ V₁)) (p : V₀) (q : V₁) :
    totalLeftCard (divideBidomains G₀ G₁ D p q) ≤ totalLeftCard D := by
  induction D with
  | nil => simp
  | cons d ds ih =>
    rw [divideBidomains_cons, totalLeftCard_append, totalLeftCard_cons]
    have h1 := totalLeftCard_divideBidomain_le (G₀ := G₀) (G₁ := G₁) p q d
    have h2 : (d.left.erase p).card ≤ d.left.card := Finset.card_erase_le
    omega

/-- Dividing a bidomain list by a pair whose left vertex lies in `D` strictly decreases
`totalLeftCard`. -/
theorem totalLeftCard_divideBidomains_lt [DecidableEq V₀] [DecidableEq V₁]
    [DecidableRel G₀.Adj] [DecidableRel G₁.Adj] {D : List (Bidomain V₀ V₁)}
    {d₀ : Bidomain V₀ V₁} (hd₀ : d₀ ∈ D) {p : V₀} (hp : p ∈ d₀.left) (q : V₁) :
    totalLeftCard (divideBidomains G₀ G₁ D p q) < totalLeftCard D := by
  induction D with
  | nil => simp at hd₀
  | cons d ds ih =>
    rw [divideBidomains_cons, totalLeftCard_append, totalLeftCard_cons]
    rcases List.mem_cons.mp hd₀ with h_eq | hmem
    · subst h_eq
      have h1 := totalLeftCard_divideBidomain_le (G₀ := G₀) (G₁ := G₁) p q d₀
      have h2 : (d₀.left.erase p).card + 1 = d₀.left.card := Finset.card_erase_add_one hp
      have h3 := totalLeftCard_divideBidomains_le (G₀ := G₀) (G₁ := G₁) ds p q
      omega
    · have h1 := totalLeftCard_divideBidomain_le (G₀ := G₀) (G₁ := G₁) p q d
      have h2 : (d.left.erase p).card ≤ d.left.card := Finset.card_erase_le
      have h3 := ih hmem
      omega

lemma totalLeftCard_removeLeftVertex_le [DecidableEq V₀] (D : List (Bidomain V₀ V₁)) (p : V₀) :
    totalLeftCard (removeLeftVertex D p) ≤ totalLeftCard D := by
  induction D with
  | nil => simp
  | cons d ds ih =>
    rw [removeLeftVertex_cons, totalLeftCard_append, totalLeftCard_cons]
    have h1 : (d.left.erase p).card ≤ d.left.card := Finset.card_erase_le
    split_ifs <;> simp only [totalLeftCard_nil, totalLeftCard_cons, Nat.add_zero] <;> omega

/-- Removing a left vertex `p` that belongs to some bidomain in `D` strictly decreases
`totalLeftCard`. -/
theorem totalLeftCard_removeLeftVertex_lt [DecidableEq V₀] {D : List (Bidomain V₀ V₁)}
    {d₀ : Bidomain V₀ V₁} (hd₀ : d₀ ∈ D) {p : V₀} (hp : p ∈ d₀.left) :
    totalLeftCard (removeLeftVertex D p) < totalLeftCard D := by
  induction D with
  | nil => simp at hd₀
  | cons d ds ih =>
    rw [removeLeftVertex_cons, totalLeftCard_append, totalLeftCard_cons]
    rcases List.mem_cons.mp hd₀ with h_eq | hmem
    · subst h_eq
      have h1 : (d₀.left.erase p).card + 1 = d₀.left.card := Finset.card_erase_add_one hp
      have h2 := totalLeftCard_removeLeftVertex_le ds p
      split_ifs <;> simp only [totalLeftCard_nil, totalLeftCard_cons, Nat.add_zero] <;> omega
    · have h1 : (d.left.erase p).card ≤ d.left.card := Finset.card_erase_le
      have h2 := ih hmem
      split_ifs <;> simp only [totalLeftCard_nil, totalLeftCard_cons, Nat.add_zero] <;> omega

lemma isCandidateExtension_divideBidomains [DecidableEq V₀] [DecidableEq V₁]
    [DecidableRel G₀.Adj] [DecidableRel G₁.Adj]
    {S T : CommonSubgraph G₀ G₁} {D : List (Bidomain V₀ V₁)}
    (hD : IsBidomainPartition G₀ G₁ S D) {d₀ : Bidomain V₀ V₁} (hd₀ : d₀ ∈ D)
    {p : V₀} {q : V₁} (hp : p ∈ d₀.left) (hq : q ∈ d₀.right)
    (hT : IsCandidateExtension S D T) (hpqT : (p, q) ∈ T.pairs) :
    IsCandidateExtension (S.insertPair p q (canExtend_of_mem_bidomain hD hd₀ hp hq))
      (divideBidomains G₀ G₁ D p q) T := by
  have hsubST : S.pairs ⊆ T.pairs := (CommonSubgraph.extends_iff S T).mp hT.extends_base
  refine ⟨?_, ?_⟩
  · rw [CommonSubgraph.extends_iff]
    intro x hx
    rw [CommonSubgraph.insertPair_pairs, Finset.mem_insert] at hx
    rcases hx with rfl | hxS
    · exact hpqT
    · exact hsubST hxS
  · intro u v huv huvS'
    rw [CommonSubgraph.insertPair_pairs] at huvS'
    have huvS : (u, v) ∉ S.pairs := fun h ↦ huvS' (Finset.mem_insert_of_mem h)
    have hne_pair : (u, v) ≠ (p, q) := fun h ↦ huvS' (h ▸ Finset.mem_insert_self _ _)
    have hup : u ≠ p := fun h ↦ hne_pair (Prod.ext h (T.left_unique (h ▸ huv) hpqT))
    have hvq : v ≠ q := fun h ↦ hne_pair (Prod.ext (T.right_unique (h ▸ huv) hpqT) h)
    obtain ⟨hu, hv⟩ := hT.mem_candidates huv huvS
    obtain ⟨d, hd, hud, hvd⟩ := exists_mem_same_bidomain_of_adj_iff hD hu hv
      (fun a b hab ↦ T.adj_iff huv (hsubST hab))
    have hadj : G₀.Adj u p ↔ G₁.Adj v q := T.adj_iff huv hpqT
    by_cases hup_adj : G₀.Adj u p
    · have hvq_adj : G₁.Adj v q := hadj.mp hup_adj
      let d1 : Bidomain V₀ V₁ :=
        ⟨(d.left.erase p).filter (fun x ↦ G₀.Adj x p),
         (d.right.erase q).filter (fun y ↦ G₁.Adj y q)⟩
      have hu1 : u ∈ d1.left := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hup, hud⟩, hup_adj⟩
      have hv1 : v ∈ d1.right := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hvq, hvd⟩, hvq_adj⟩
      have hd1_mem : d1 ∈ divideBidomains G₀ G₁ D p q :=
        mem_divideBidomains_iff.mpr ⟨d, hd, mem_divideBidomain_iff.mpr
          ⟨⟨⟨u, hu1⟩, ⟨v, hv1⟩⟩, Or.inr rfl⟩⟩
      exact ⟨mem_leftUnion_iff.mpr ⟨d1, hd1_mem, hu1⟩, mem_rightUnion_iff.mpr ⟨d1, hd1_mem, hv1⟩⟩
    · have hvq_adj : ¬ G₁.Adj v q := fun h ↦ hup_adj (hadj.mpr h)
      let d0 : Bidomain V₀ V₁ :=
        ⟨(d.left.erase p).filter (fun x ↦ ¬ G₀.Adj x p),
         (d.right.erase q).filter (fun y ↦ ¬ G₁.Adj y q)⟩
      have hu0 : u ∈ d0.left := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hup, hud⟩, hup_adj⟩
      have hv0 : v ∈ d0.right := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hvq, hvd⟩, hvq_adj⟩
      have hd0_mem : d0 ∈ divideBidomains G₀ G₁ D p q :=
        mem_divideBidomains_iff.mpr ⟨d, hd, mem_divideBidomain_iff.mpr
          ⟨⟨⟨u, hu0⟩, ⟨v, hv0⟩⟩, Or.inl rfl⟩⟩
      exact ⟨mem_leftUnion_iff.mpr ⟨d0, hd0_mem, hu0⟩, mem_rightUnion_iff.mpr ⟨d0, hd0_mem, hv0⟩⟩

lemma isCandidateExtension_removeLeftVertex [DecidableEq V₀] [DecidableEq V₁]
    {S T : CommonSubgraph G₀ G₁} {D : List (Bidomain V₀ V₁)}
    (hD : IsBidomainPartition G₀ G₁ S D) (hT : IsCandidateExtension S D T)
    {p : V₀} (hp : p ∉ T.dom) :
    IsCandidateExtension S (removeLeftVertex D p) T := by
  have hsubST : S.pairs ⊆ T.pairs := (CommonSubgraph.extends_iff S T).mp hT.extends_base
  refine ⟨hT.extends_base, fun u v huv huvS ↦ ?_⟩
  have hup : u ≠ p := fun h ↦ hp (h ▸ CommonSubgraph.fst_mem_dom huv)
  obtain ⟨hu, hv⟩ := hT.mem_candidates huv huvS
  obtain ⟨d, hd, hud, hvd⟩ := exists_mem_same_bidomain_of_adj_iff hD hu hv
    (fun a b hab ↦ T.adj_iff huv (hsubST hab))
  let d' : Bidomain V₀ V₁ := ⟨d.left.erase p, d.right⟩
  have hu' : u ∈ d'.left := Finset.mem_erase.mpr ⟨hup, hud⟩
  have hd'_mem : d' ∈ removeLeftVertex D p :=
    mem_removeLeftVertex_iff.mpr ⟨d, hd, rfl, ⟨⟨u, hu'⟩, ⟨v, hvd⟩⟩⟩
  exact ⟨mem_leftUnion_iff.mpr ⟨d', hd'_mem, hu'⟩, mem_rightUnion_iff.mpr ⟨d', hd'_mem, hvd⟩⟩

end BidomainInvariants

/-! ### Algorithm 1: General Stateful Branch-and-Bound for MCS (Section 3.1) -/

section Algorithm1

variable {V₀ V₁ σ : Type*}

/-- Branching heuristics `(α, β, γ)` together with a state transition `onMatch` invoked when a pair
`(p, q)` is matched with bound-reduction reward `r(p, q)` (`main.tex:236`, `313`, `336`, `402`). -/
structure StatefulHeuristics (V₀ V₁ σ : Type*) where
  /-- Heuristic `α`: selects a bidomain from a nonempty bidomain list. -/
  selectBidomain : σ → (D : List (Bidomain V₀ V₁)) → D ≠ [] → Bidomain V₀ V₁
  /-- The bidomain returned by `α` belongs to the input bidomain list. -/
  selectBidomain_mem : ∀ st D h, selectBidomain st D h ∈ D
  /-- Heuristic `β`: selects a left vertex from a nonempty bidomain left set. -/
  selectLeft : σ → (V_l : Finset V₀) → V_l.Nonempty → V₀
  /-- The vertex returned by `β` belongs to `V_l`. -/
  selectLeft_mem : ∀ st V_l h, selectLeft st V_l h ∈ V_l
  /-- Heuristic `γ`: selects the next right vertex to pair with `p` from a nonempty `V_r`. -/
  selectRight : σ → V₀ → (V_r : Finset V₁) → V_r.Nonempty → V₁
  /-- The vertex returned by `γ` belongs to `V_r`. -/
  selectRight_mem : ∀ st p V_r h, selectRight st p V_r h ∈ V_r
  /-- State update applied after matching `(p, q)` with bound-reduction reward `r(p, q)`. -/
  onMatch : σ → V₀ → V₁ → ℕ → σ

/-- Inner `for` loop of Algorithm 1 (`main.tex:247-256`): iteratively extracts every `q ∈ rem` via
`γ`, updates `S_best`, divides `D`, updates heuristic state, and calls `recurse`. -/
def mcsBnBLoop [DecidableEq V₀] [DecidableEq V₁]
    (G₀ : SimpleGraph V₀) (G₁ : SimpleGraph V₁) [DecidableRel G₀.Adj] [DecidableRel G₁.Adj]
    (H : StatefulHeuristics V₀ V₁ σ)
    (D : List (Bidomain V₀ V₁)) (S_cur : CommonSubgraph G₀ G₁)
    (hD : IsBidomainPartition G₀ G₁ S_cur D) {d : Bidomain V₀ V₁} (hd : d ∈ D)
    {p : V₀} (hp : p ∈ d.left)
    (recurse : (q : V₁) → q ∈ d.right → CommonSubgraph G₀ G₁ → σ →
      CommonSubgraph G₀ G₁ × σ)
    (rem : Finset V₁) (hsub : rem ⊆ d.right)
    (S_best : CommonSubgraph G₀ G₁) (st : σ) : CommonSubgraph G₀ G₁ × σ :=
  if hrem : rem.Nonempty then
    let q := H.selectRight st p rem hrem
    have hq_rem : q ∈ rem := H.selectRight_mem st p rem hrem
    have hq_dr : q ∈ d.right := hsub hq_rem
    let hExt := canExtend_of_mem_bidomain hD hd hp hq_dr
    let S_cur' := S_cur.insertPair p q hExt
    let S_best1 := if S_best.size < S_cur'.size then S_cur' else S_best
    let D' := divideBidomains G₀ G₁ D p q
    let r := overEstimate D - overEstimate D'
    let st1 := H.onMatch st p q r
    let res1 := recurse q hq_dr S_best1 st1
    mcsBnBLoop G₀ G₁ H D S_cur hD hd hp recurse (rem.erase q)
      ((Finset.erase_subset q rem).trans hsub) res1.1 res1.2
  else
    (S_best, st)
termination_by rem.card
decreasing_by exact Finset.card_erase_lt_of_mem hq_rem

/-- **Algorithm 1 (`MCS(D, α, β, γ, S_cur, S_best)`, `main.tex:233-261`)**: exact Branch-and-Bound
algorithm for the Maximum Common induced Subgraph problem, terminating structurally on
`totalLeftCard D`. -/
def mcsBnB [DecidableEq V₀] [DecidableEq V₁]
    (G₀ : SimpleGraph V₀) (G₁ : SimpleGraph V₁) [DecidableRel G₀.Adj] [DecidableRel G₁.Adj]
    (H : StatefulHeuristics V₀ V₁ σ)
    (D : List (Bidomain V₀ V₁)) (S_cur : CommonSubgraph G₀ G₁)
    (hD : IsBidomainPartition G₀ G₁ S_cur D)
    (S_best : CommonSubgraph G₀ G₁) (st : σ) : CommonSubgraph G₀ G₁ × σ :=
  if hne : D = [] then
    (S_best, st)
  else if overEstimate D + S_cur.size ≤ S_best.size then
    (S_best, st)
  else
    let d := H.selectBidomain st D hne
    have hd : d ∈ D := H.selectBidomain_mem st D hne
    have hd_valid : d.IsValid := hD.valid d hd
    let p := H.selectLeft st d.left hd_valid.left_nonempty
    have hp : p ∈ d.left := H.selectLeft_mem st d.left hd_valid.left_nonempty
    let res_loop := mcsBnBLoop G₀ G₁ H D S_cur hD hd hp
      (fun q hq S_b st_b ↦
        mcsBnB G₀ G₁ H (divideBidomains G₀ G₁ D p q)
          (S_cur.insertPair p q (canExtend_of_mem_bidomain hD hd hp hq))
          (isBidomainPartition_divideBidomains hD hd hp hq) S_b st_b)
      d.right Finset.Subset.rfl S_best st
    mcsBnB G₀ G₁ H (removeLeftVertex D p) S_cur
      (isBidomainPartition_removeLeftVertex hD p) res_loop.1 res_loop.2
termination_by totalLeftCard D
decreasing_by
  · exact totalLeftCard_divideBidomains_lt (G₀ := G₀) (G₁ := G₁) hd hp q
  · exact totalLeftCard_removeLeftVertex_lt hd hp

/-- Top-level call `MCS({⟨V(G₀), V(G₁)⟩}, α, β, γ, ∅, ∅)` from Section 3.1 (`main.tex:307`). -/
def mcsSolve [Fintype V₀] [Fintype V₁] [DecidableEq V₀] [DecidableEq V₁]
    (G₀ : SimpleGraph V₀) (G₁ : SimpleGraph V₁) [DecidableRel G₀.Adj] [DecidableRel G₁.Adj]
    (H : StatefulHeuristics V₀ V₁ σ) (st₀ : σ) : CommonSubgraph G₀ G₁ :=
  (mcsBnB G₀ G₁ H (initBidomains V₀ V₁) (CommonSubgraph.empty G₀ G₁)
    (isBidomainPartition_initBidomains G₀ G₁) (CommonSubgraph.empty G₀ G₁) st₀).1

private lemma mcsBnBLoop_mono [DecidableEq V₀] [DecidableEq V₁]
    {G₀ : SimpleGraph V₀} {G₁ : SimpleGraph V₁} [DecidableRel G₀.Adj] [DecidableRel G₁.Adj]
    (H : StatefulHeuristics V₀ V₁ σ)
    (D : List (Bidomain V₀ V₁)) (S_cur : CommonSubgraph G₀ G₁)
    (hD : IsBidomainPartition G₀ G₁ S_cur D) {d : Bidomain V₀ V₁} (hd : d ∈ D)
    {p : V₀} (hp : p ∈ d.left)
    (recurse : (q : V₁) → q ∈ d.right → CommonSubgraph G₀ G₁ → σ →
      CommonSubgraph G₀ G₁ × σ)
    (hrec_mono : ∀ q hq S_b st_b, S_b.size ≤ (recurse q hq S_b st_b).1.size)
    (rem : Finset V₁) (hsub : rem ⊆ d.right)
    (S_best : CommonSubgraph G₀ G₁) (st : σ) :
    S_best.size ≤ (mcsBnBLoop G₀ G₁ H D S_cur hD hd hp recurse rem hsub S_best st).1.size := by
  induction hn : rem.card using Nat.strong_induction_on generalizing rem S_best st with
  | ind n ih =>
    unfold mcsBnBLoop
    split_ifs with hrem
    · dsimp only
      set q₀ := H.selectRight st p rem hrem
      have hq₀_rem : q₀ ∈ rem := H.selectRight_mem st p rem hrem
      have hq₀_dr : q₀ ∈ d.right := hsub hq₀_rem
      set S_cur' := S_cur.insertPair p q₀ (canExtend_of_mem_bidomain hD hd hp hq₀_dr)
      set S_best1 := if S_best.size < S_cur'.size then S_cur' else S_best
      set st1 := H.onMatch st p q₀ (overEstimate D - overEstimate (divideBidomains G₀ G₁ D p q₀))
      set res1 := recurse q₀ hq₀_dr S_best1 st1
      have hbest_le1 : S_best.size ≤ S_best1.size := by
        dsimp only [S_best1]; split_ifs <;> omega
      have h1_le_res1 : S_best1.size ≤ res1.1.size := hrec_mono q₀ hq₀_dr S_best1 st1
      have hcard_lt : (rem.erase q₀).card < n := hn ▸ Finset.card_erase_lt_of_mem hq₀_rem
      exact hbest_le1.trans (h1_le_res1.trans (ih _ hcard_lt _ _ res1.1 res1.2 rfl))
    · exact le_rfl

/-- Unconditional monotonicity of the incumbent `S_best` across Algorithm 1. -/
theorem mcsBnB_mono [DecidableEq V₀] [DecidableEq V₁]
    (G₀ : SimpleGraph V₀) (G₁ : SimpleGraph V₁) [DecidableRel G₀.Adj] [DecidableRel G₁.Adj]
    (H : StatefulHeuristics V₀ V₁ σ)
    (D : List (Bidomain V₀ V₁)) (S_cur : CommonSubgraph G₀ G₁)
    (hD : IsBidomainPartition G₀ G₁ S_cur D)
    (S_best : CommonSubgraph G₀ G₁) (st : σ) :
    S_best.size ≤ (mcsBnB G₀ G₁ H D S_cur hD S_best st).1.size := by
  induction hn : totalLeftCard D using Nat.strong_induction_on generalizing D S_cur S_best st with
  | ind n ih =>
    unfold mcsBnB
    split_ifs with hne hprune
    · exact le_rfl
    · exact le_rfl
    · dsimp only
      set d := H.selectBidomain st D hne
      have hd : d ∈ D := H.selectBidomain_mem st D hne
      have hd_valid : d.IsValid := hD.valid d hd
      set p := H.selectLeft st d.left hd_valid.left_nonempty
      have hp : p ∈ d.left := H.selectLeft_mem st d.left hd_valid.left_nonempty
      set res_loop := mcsBnBLoop G₀ G₁ H D S_cur hD hd hp
          (fun q hq S_b st_b ↦
            mcsBnB G₀ G₁ H (divideBidomains G₀ G₁ D p q)
              (S_cur.insertPair p q (canExtend_of_mem_bidomain hD hd hp hq))
              (isBidomainPartition_divideBidomains hD hd hp hq) S_b st_b)
          d.right Finset.Subset.rfl S_best st
      have hloop : S_best.size ≤ res_loop.1.size :=
        mcsBnBLoop_mono H D S_cur hD hd hp _
          (fun q hq S_b st_b ↦
            ih _ (hn ▸ totalLeftCard_divideBidomains_lt (G₀ := G₀) (G₁ := G₁) hd hp q)
              _ _ _ S_b st_b rfl)
          d.right Finset.Subset.rfl S_best st
      have hrem : res_loop.1.size ≤
          (mcsBnB G₀ G₁ H (removeLeftVertex D p) S_cur
            (isBidomainPartition_removeLeftVertex hD p) res_loop.1 res_loop.2).1.size :=
        ih _ (hn ▸ totalLeftCard_removeLeftVertex_lt hd hp)
          (removeLeftVertex D p) S_cur (isBidomainPartition_removeLeftVertex hD p)
          res_loop.1 res_loop.2 rfl
      exact hloop.trans hrem

private lemma mcsBnBLoop_spec [DecidableEq V₀] [DecidableEq V₁]
    {G₀ : SimpleGraph V₀} {G₁ : SimpleGraph V₁} [DecidableRel G₀.Adj] [DecidableRel G₁.Adj]
    (H : StatefulHeuristics V₀ V₁ σ)
    (D : List (Bidomain V₀ V₁)) (S_cur : CommonSubgraph G₀ G₁)
    (hD : IsBidomainPartition G₀ G₁ S_cur D) {d : Bidomain V₀ V₁} (hd : d ∈ D)
    {p : V₀} (hp : p ∈ d.left)
    (recurse : (q : V₁) → q ∈ d.right → CommonSubgraph G₀ G₁ → σ →
      CommonSubgraph G₀ G₁ × σ)
    (hrec_mono : ∀ q hq S_b st_b, S_b.size ≤ (recurse q hq S_b st_b).1.size)
    (hrec_opt : ∀ q hq S_b st_b,
      (S_cur.insertPair p q (canExtend_of_mem_bidomain hD hd hp hq)).size ≤ S_b.size →
      ∀ T : CommonSubgraph G₀ G₁,
        IsCandidateExtension (S_cur.insertPair p q (canExtend_of_mem_bidomain hD hd hp hq))
          (divideBidomains G₀ G₁ D p q) T →
        T.size ≤ (recurse q hq S_b st_b).1.size)
    (rem : Finset V₁) (hsub : rem ⊆ d.right)
    (S_best : CommonSubgraph G₀ G₁) (st : σ) :
    S_best.size ≤ (mcsBnBLoop G₀ G₁ H D S_cur hD hd hp recurse rem hsub S_best st).1.size ∧
      ∀ q ∈ rem, ∀ T : CommonSubgraph G₀ G₁,
        IsCandidateExtension S_cur D T → (p, q) ∈ T.pairs →
        T.size ≤ (mcsBnBLoop G₀ G₁ H D S_cur hD hd hp recurse rem hsub S_best st).1.size := by
  induction hn : rem.card using Nat.strong_induction_on generalizing rem S_best st with
  | ind n ih =>
    unfold mcsBnBLoop
    split_ifs with hrem
    · dsimp only
      set q₀ := H.selectRight st p rem hrem
      have hq₀_rem : q₀ ∈ rem := H.selectRight_mem st p rem hrem
      have hq₀_dr : q₀ ∈ d.right := hsub hq₀_rem
      set S_cur' := S_cur.insertPair p q₀ (canExtend_of_mem_bidomain hD hd hp hq₀_dr)
      set S_best1 := if S_best.size < S_cur'.size then S_cur' else S_best
      set st1 := H.onMatch st p q₀ (overEstimate D - overEstimate (divideBidomains G₀ G₁ D p q₀))
      set res1 := recurse q₀ hq₀_dr S_best1 st1
      have hbest_le1 : S_best.size ≤ S_best1.size := by
        dsimp only [S_best1]
        split_ifs <;> omega
      have hcur'_le1 : S_cur'.size ≤ S_best1.size := by
        dsimp only [S_best1]
        split_ifs <;> omega
      have h1_le_res1 : S_best1.size ≤ res1.1.size := hrec_mono q₀ hq₀_dr S_best1 st1
      have hcard_lt : (rem.erase q₀).card < n := by
        rw [← hn]
        exact Finset.card_erase_lt_of_mem hq₀_rem
      have htail := ih (rem.erase q₀).card hcard_lt (rem.erase q₀)
        ((Finset.erase_subset q₀ rem).trans hsub) res1.1 res1.2 rfl
      refine ⟨hbest_le1.trans (h1_le_res1.trans htail.1), fun q hq T hT hpqT ↦ ?_⟩
      by_cases hqq₀ : q = q₀
      · subst hqq₀
        have hT' := isCandidateExtension_divideBidomains hD hd hp hq₀_dr hT hpqT
        exact (hrec_opt q₀ hq₀_dr S_best1 st1 hcur'_le1 T hT').trans htail.1
      · exact htail.2 q (Finset.mem_erase.mpr ⟨hqq₀, hq⟩) T hT hpqT
    · exact ⟨le_rfl, fun q hq ↦ (hrem ⟨q, hq⟩).elim⟩

/-- Exactness invariant for Algorithm 1 (`main.tex:233-261`, `307`): at every node with
`|S_cur| ≤ |S_best|`, `mcsBnB` returns a common induced subgraph at least as large as every
candidate extension `T` of `(S_cur, D)`. -/
theorem mcsBnB_spec [DecidableEq V₀] [DecidableEq V₁]
    (G₀ : SimpleGraph V₀) (G₁ : SimpleGraph V₁) [DecidableRel G₀.Adj] [DecidableRel G₁.Adj]
    (H : StatefulHeuristics V₀ V₁ σ)
    (D : List (Bidomain V₀ V₁)) (S_cur : CommonSubgraph G₀ G₁)
    (hD : IsBidomainPartition G₀ G₁ S_cur D)
    (S_best : CommonSubgraph G₀ G₁) (st : σ) (hcur : S_cur.size ≤ S_best.size) :
    ∀ T : CommonSubgraph G₀ G₁, IsCandidateExtension S_cur D T →
      T.size ≤ (mcsBnB G₀ G₁ H D S_cur hD S_best st).1.size := by
  induction hn : totalLeftCard D using Nat.strong_induction_on generalizing D S_cur S_best st with
  | ind n ih =>
    unfold mcsBnB
    split_ifs with hne hprune
    · intro T hT
      have hbound := size_le_add_overEstimate hD hT
      rw [hne, overEstimate_nil, Nat.add_zero] at hbound
      exact hbound.trans hcur
    · intro T hT
      have hbound := size_le_add_overEstimate hD hT
      dsimp only
      omega
    · dsimp only
      set d := H.selectBidomain st D hne
      have hd : d ∈ D := H.selectBidomain_mem st D hne
      have hd_valid : d.IsValid := hD.valid d hd
      set p := H.selectLeft st d.left hd_valid.left_nonempty
      have hp : p ∈ d.left := H.selectLeft_mem st d.left hd_valid.left_nonempty
      let recFn : (q : V₁) → q ∈ d.right → CommonSubgraph G₀ G₁ → σ →
          CommonSubgraph G₀ G₁ × σ := fun q hq S_b st_b ↦
        mcsBnB G₀ G₁ H (divideBidomains G₀ G₁ D p q)
          (S_cur.insertPair p q (canExtend_of_mem_bidomain hD hd hp hq))
          (isBidomainPartition_divideBidomains hD hd hp hq) S_b st_b
      have hloop := mcsBnBLoop_spec H D S_cur hD hd hp recFn
        (fun q hq S_b st_b ↦ mcsBnB_mono G₀ G₁ H _ _ _ S_b st_b)
        (fun q hq S_b st_b hcb T hT ↦
          ih _ (hn ▸ totalLeftCard_divideBidomains_lt (G₀ := G₀) (G₁ := G₁) hd hp q)
            _ _ _ S_b st_b hcb rfl T hT)
        d.right Finset.Subset.rfl S_best st
      set res_loop := mcsBnBLoop G₀ G₁ H D S_cur hD hd hp recFn
        d.right Finset.Subset.rfl S_best st
      have hrem_mono : res_loop.1.size ≤
          (mcsBnB G₀ G₁ H (removeLeftVertex D p) S_cur
            (isBidomainPartition_removeLeftVertex hD p) res_loop.1 res_loop.2).1.size :=
        mcsBnB_mono G₀ G₁ H _ _ _ res_loop.1 res_loop.2
      have hrem_opt := ih _ (hn ▸ totalLeftCard_removeLeftVertex_lt hd hp)
        (removeLeftVertex D p) S_cur (isBidomainPartition_removeLeftVertex hD p)
        res_loop.1 res_loop.2 (hcur.trans hloop.1) rfl
      intro T hT
      by_cases hpT : p ∈ T.dom
      · obtain ⟨q, hpqT⟩ := CommonSubgraph.mem_dom_iff.mp hpT
        have hpS : p ∉ S_cur.dom := Finset.disjoint_left.mp (hD.disjoint_dom d hd) hp
        have hpqS : (p, q) ∉ S_cur.pairs := fun h ↦ hpS (CommonSubgraph.fst_mem_dom h)
        obtain ⟨hpU, hqU⟩ := hT.mem_candidates hpqT hpqS
        have hsubST : S_cur.pairs ⊆ T.pairs :=
          (CommonSubgraph.extends_iff S_cur T).mp hT.extends_base
        obtain ⟨d', hd', hpd', hqd'⟩ := exists_mem_same_bidomain_of_adj_iff hD hpU hqU
          (fun a b hab ↦ T.adj_iff hpqT (hsubST hab))
        have hd_eq : d' = d := by
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hd'
          obtain ⟨j, hj, hDj⟩ := List.getElem_of_mem hd
          by_contra hne_d
          have hij : (⟨i, hi⟩ : Fin D.length) ≠ ⟨j, hj⟩ := by
            intro h
            have hval : i = j := congrArg Fin.val h
            subst hval
            exact hne_d hDj
          have hdisj := (pairwise_iff_getElem_ne (fun _ _ h ↦ h.symm)).mp hD.pairwise_left hij
          exact Finset.disjoint_left.mp hdisj hpd' (hDj.symm ▸ hp)
        subst hd_eq
        exact (hloop.2 q hqd' T hT hpqT).trans hrem_mono
      · exact hrem_opt T (isCandidateExtension_removeLeftVertex hD hT hpT)

/-- **Optimality of Algorithm 1 (`main.tex:307`)**: calling `MCS({⟨V(G₀), V(G₁)⟩}, α, β, γ, ∅, ∅)`
returns an exact Maximum Common induced Subgraph of `G₀` and `G₁` for any valid stateful
branching heuristics `(α, β, γ)`. -/
theorem mcsSolve_isMCS [Fintype V₀] [Fintype V₁] [DecidableEq V₀] [DecidableEq V₁]
    (G₀ : SimpleGraph V₀) (G₁ : SimpleGraph V₁) [DecidableRel G₀.Adj] [DecidableRel G₁.Adj]
    (H : StatefulHeuristics V₀ V₁ σ) (st₀ : σ) :
    CommonSubgraph.IsMCS G₀ G₁ (mcsSolve G₀ G₁ H st₀) := by
  rw [CommonSubgraph.isMCS_iff]
  intro T
  exact mcsBnB_spec G₀ G₁ H (initBidomains V₀ V₁) (CommonSubgraph.empty G₀ G₁)
    (isBidomainPartition_initBidomains G₀ G₁) (CommonSubgraph.empty G₀ G₁) st₀ le_rfl
    T (isCandidateExtension_initBidomains T)

end Algorithm1

/-! ### Concrete Heuristics: McSplit, McSplit+RL, and Long-Short Memory (Sections 3.2 & 4.2) -/

section ConcreteHeuristics

variable {V₀ V₁ : Type*}

/-- Choose an element maximizing a key function `f : α → β` on a nonempty `Finset`. -/
noncomputable def argMaxFinset {α β : Type*} [LinearOrder β] (s : Finset α) (hs : s.Nonempty)
    (f : α → β) : α :=
  (Finset.exists_max_image s f hs).choose

lemma argMaxFinset_mem {α β : Type*} [LinearOrder β] (s : Finset α) (hs : s.Nonempty)
    (f : α → β) : argMaxFinset s hs f ∈ s :=
  (Finset.exists_max_image s f hs).choose_spec.1

lemma le_argMaxFinset {α β : Type*} [LinearOrder β] (s : Finset α) (hs : s.Nonempty)
    (f : α → β) {x : α} (hx : x ∈ s) : f x ≤ f (argMaxFinset s hs f) :=
  (Finset.exists_max_image s f hs).choose_spec.2 x hx

/-- Maximum degree of a vertex in `V_l` (`0` if `V_l` is empty), used by McSplit's tie-breaker in
heuristic `α` (`main.tex:320`). -/
def maxDegreeIn [Fintype V₀] (G₀ : SimpleGraph V₀) [DecidableRel G₀.Adj] (V_l : Finset V₀) : ℕ :=
  V_l.sup (fun u ↦ G₀.degree u)

/-- McSplit bidomain selection heuristic `α` (`main.tex:320`): chooses a bidomain `⟨V_l, V_r⟩ ∈ D`
minimizing `max(|V_l|, |V_r|)`, breaking ties by maximizing `max_{u ∈ V_l} deg(u)`. -/
def mcSplitSelectBidomain [Fintype V₀] (G₀ : SimpleGraph V₀) [DecidableRel G₀.Adj] :
    (D : List (Bidomain V₀ V₁)) → D ≠ [] → Bidomain V₀ V₁
  | [], h => (h rfl).elim
  | [d], _ => d
  | d :: d' :: ds, _ =>
    let best := mcSplitSelectBidomain G₀ (d' :: ds) (List.cons_ne_nil d' ds)
    if d.maxSize < best.maxSize then d
    else if d.maxSize = best.maxSize ∧ maxDegreeIn G₀ best.left < maxDegreeIn G₀ d.left then d
    else best

lemma mcSplitSelectBidomain_mem [Fintype V₀] (G₀ : SimpleGraph V₀) [DecidableRel G₀.Adj]
    (D : List (Bidomain V₀ V₁)) (h : D ≠ []) : mcSplitSelectBidomain G₀ D h ∈ D := by
  match D, h with
  | [], h => exact (h rfl).elim
  | [d], _ => simp [mcSplitSelectBidomain]
  | d :: d' :: ds, _ =>
    unfold mcSplitSelectBidomain
    dsimp only
    split_ifs
    · exact List.mem_cons_self ..
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _
        (mcSplitSelectBidomain_mem G₀ (d' :: ds) (List.cons_ne_nil d' ds))

/-- `mcSplitSelectBidomain` minimizes `Bidomain.maxSize` over `D` (`main.tex:320`). -/
theorem mcSplitSelectBidomain_maxSize_le [Fintype V₀] (G₀ : SimpleGraph V₀) [DecidableRel G₀.Adj]
    (D : List (Bidomain V₀ V₁)) (h : D ≠ []) {d : Bidomain V₀ V₁} (hd : d ∈ D) :
    (mcSplitSelectBidomain G₀ D h).maxSize ≤ d.maxSize := by
  match D, h with
  | [], h => exact (h rfl).elim
  | [d₀], _ =>
    simp only [List.mem_singleton] at hd
    subst hd
    exact le_rfl
  | d₀ :: d₁ :: ds, _ =>
    unfold mcSplitSelectBidomain
    dsimp only
    set best := mcSplitSelectBidomain G₀ (d₁ :: ds) (List.cons_ne_nil d₁ ds)
    have hbest_le : ∀ x ∈ d₁ :: ds, best.maxSize ≤ x.maxSize :=
      fun _ hx ↦ mcSplitSelectBidomain_maxSize_le G₀ (d₁ :: ds) (List.cons_ne_nil d₁ ds) hx
    rcases List.mem_cons.mp hd with rfl | htail
    · split_ifs with h1 h2
      · exact le_rfl
      · exact le_rfl
      · omega
    · have hbd := hbest_le d htail
      split_ifs with h1 h2
      · omega
      · omega
      · exact hbd

/-- **McSplit heuristics** (`main.tex:318-324`): degree-based `(α, β, γ)` with trivial state
`Unit`. -/
noncomputable def mcSplitHeuristics [Fintype V₀] [Fintype V₁]
    (G₀ : SimpleGraph V₀) (G₁ : SimpleGraph V₁) [DecidableRel G₀.Adj] [DecidableRel G₁.Adj] :
    StatefulHeuristics V₀ V₁ Unit where
  selectBidomain _ D h := mcSplitSelectBidomain G₀ D h
  selectBidomain_mem _ D h := mcSplitSelectBidomain_mem G₀ D h
  selectLeft _ V_l h := argMaxFinset V_l h (fun u ↦ G₀.degree u)
  selectLeft_mem _ V_l h := argMaxFinset_mem V_l h (fun u ↦ G₀.degree u)
  selectRight _ _ V_r h := argMaxFinset V_r h (fun v ↦ G₁.degree v)
  selectRight_mem _ _ V_r h := argMaxFinset_mem V_r h (fun v ↦ G₁.degree v)
  onMatch _ _ _ _ := ()

/-- McSplit exact MCS solver (`main.tex:318-324`). -/
noncomputable def mcSplitSolve [Fintype V₀] [Fintype V₁] [DecidableEq V₀] [DecidableEq V₁]
    (G₀ : SimpleGraph V₀) (G₁ : SimpleGraph V₁) [DecidableRel G₀.Adj] [DecidableRel G₁.Adj] :
    CommonSubgraph G₀ G₁ :=
  mcsSolve G₀ G₁ (mcSplitHeuristics G₀ G₁) ()

theorem mcSplitSolve_isMCS [Fintype V₀] [Fintype V₁] [DecidableEq V₀] [DecidableEq V₁]
    (G₀ : SimpleGraph V₀) (G₁ : SimpleGraph V₁) [DecidableRel G₀.Adj] [DecidableRel G₁.Adj] :
    CommonSubgraph.IsMCS G₀ G₁ (mcSplitSolve G₀ G₁) :=
  mcsSolve_isMCS G₀ G₁ (mcSplitHeuristics G₀ G₁) ()

/-- Score state `(S₀, S₁)` maintained by McSplit+RL (`main.tex:340-347`, Eq. (3)). -/
@[ext]
structure RLState (V₀ V₁ : Type*) where
  /-- Accumulated bound-reduction rewards for vertices in `G₀`. -/
  s0 : V₀ → ℕ
  /-- Accumulated bound-reduction rewards for vertices in `G₁`. -/
  s1 : V₁ → ℕ

/-- Initial zero score state for McSplit+RL. -/
def RLState.init (V₀ V₁ : Type*) : RLState V₀ V₁ where
  s0 _ := 0
  s1 _ := 0

/-- McSplit+RL score update from Equation (3) (`main.tex:342-347`):
`S₀(p) ← S₀(p) + r(p, q)` and `S₁(q) ← S₁(q) + r(p, q)`. -/
def rlUpdate [DecidableEq V₀] [DecidableEq V₁] (st : RLState V₀ V₁) (p : V₀) (q : V₁) (r : ℕ) :
    RLState V₀ V₁ where
  s0 u := if u = p then st.s0 u + r else st.s0 u
  s1 v := if v = q then st.s1 v + r else st.s1 v

/-- **McSplit+RL heuristics** (`main.tex:329-358`): selects max-`S₀` vertex in `V_l`, enumerates
`V_r` in decreasing order of `S₁`, and accumulates bound-reduction rewards via `rlUpdate`. -/
noncomputable def mcSplitRLHeuristics [Fintype V₀] [DecidableEq V₀] [DecidableEq V₁]
    (G₀ : SimpleGraph V₀) [DecidableRel G₀.Adj] :
    StatefulHeuristics V₀ V₁ (RLState V₀ V₁) where
  selectBidomain _ D h := mcSplitSelectBidomain G₀ D h
  selectBidomain_mem _ D h := mcSplitSelectBidomain_mem G₀ D h
  selectLeft st V_l h := argMaxFinset V_l h st.s0
  selectLeft_mem st V_l h := argMaxFinset_mem V_l h st.s0
  selectRight st _ V_r h := argMaxFinset V_r h st.s1
  selectRight_mem st _ V_r h := argMaxFinset_mem V_r h st.s1
  onMatch st p q r := rlUpdate st p q r

/-- McSplit+RL exact MCS solver (`main.tex:329-358`). -/
noncomputable def mcSplitRLSolve [Fintype V₀] [Fintype V₁] [DecidableEq V₀] [DecidableEq V₁]
    (G₀ : SimpleGraph V₀) (G₁ : SimpleGraph V₁) [DecidableRel G₀.Adj] [DecidableRel G₁.Adj] :
    CommonSubgraph G₀ G₁ :=
  mcsSolve G₀ G₁ (mcSplitRLHeuristics G₀) (RLState.init V₀ V₁)

theorem mcSplitRLSolve_isMCS [Fintype V₀] [Fintype V₁] [DecidableEq V₀] [DecidableEq V₁]
    (G₀ : SimpleGraph V₀) (G₁ : SimpleGraph V₁) [DecidableRel G₀.Adj] [DecidableRel G₁.Adj] :
    CommonSubgraph.IsMCS G₀ G₁ (mcSplitRLSolve G₀ G₁) :=
  mcsSolve_isMCS G₀ G₁ (mcSplitRLHeuristics G₀) (RLState.init V₀ V₁)

/-- Threshold parameters `(T_s, T_l)` for the Long-Short Memory (LSM) branching heuristic
(`main.tex:426`, default `T_s = 10^5`, `T_l = 10^9`). -/
@[ext]
structure LSMParams where
  /-- Short-term threshold `T_s` triggering halving decay on `S₀(·)`. -/
  shortThreshold : ℚ
  /-- Long-term threshold `T_l` triggering independent row halving decay on `S_t(p, ·)`. -/
  longThreshold : ℚ

/-- Paper default thresholds `T_s = 10^5` and `T_l = 10^9` (`main.tex:426`, `466`). -/
def LSMParams.default : LSMParams where
  shortThreshold := (10 ^ 5 : ℕ)
  longThreshold := (10 ^ 9 : ℕ)

/-- Score state `(S₀, S_t)` maintained by the Long-Short Memory (LSM) branching heuristic
(`main.tex:402-428`, Eq. (4)). -/
@[ext]
structure LSMState (V₀ V₁ : Type*) where
  /-- Short-term vertex score list `S₀(·)` on `V(G₀)`. -/
  s0 : V₀ → ℚ
  /-- Long-term vertex-pair score table `S_t(·, ·)` viewed as `|V(G₀)|` independent row lists
  `S_t(p, ·)` (`main.tex:428`). -/
  st : V₀ → V₁ → ℚ

/-- Initial zero score state for LSM (`main.tex:402`). -/
def LSMState.init (V₀ V₁ : Type*) : LSMState V₀ V₁ where
  s0 _ := 0
  st _ _ := 0

/-- Single-step LSM score update with Equation (4) (`main.tex:405`) and independent halving decay
when `S₀(p) > T_s` or `S_t(p, q) > T_l` (`main.tex:426-428`). -/
def lsmUpdate [DecidableEq V₀] [DecidableEq V₁] (params : LSMParams) (state : LSMState V₀ V₁)
    (p : V₀) (q : V₁) (r : ℕ) : LSMState V₀ V₁ :=
  let s0Inc : V₀ → ℚ := fun u ↦ if u = p then state.s0 u + (r : ℚ) else state.s0 u
  let s0Next : V₀ → ℚ := if params.shortThreshold < s0Inc p then fun u ↦ s0Inc u / 2 else s0Inc
  let stRowInc : V₁ → ℚ := fun v ↦ if v = q then state.st p v + (r : ℚ) else state.st p v
  let stRowNext : V₁ → ℚ :=
    if params.longThreshold < stRowInc q then fun v ↦ stRowInc v / 2 else stRowInc
  { s0 := s0Next
    st := fun u v ↦ if u = p then stRowNext v else state.st u v }

/-- Explicit formula for the updated short-term score `(lsmUpdate ...).s0 u`. -/
lemma lsmUpdate_s0_eq [DecidableEq V₀] [DecidableEq V₁] (params : LSMParams)
    (state : LSMState V₀ V₁) (p : V₀) (q : V₁) (r : ℕ) (u : V₀) :
    (lsmUpdate params state p q r).s0 u =
      let inc := if u = p then state.s0 u + (r : ℚ) else state.s0 u
      if params.shortThreshold < state.s0 p + (r : ℚ) then inc / 2 else inc := by
  unfold lsmUpdate
  dsimp only
  simp only [↓reduceIte]
  by_cases h : params.shortThreshold < state.s0 p + (r : ℚ) <;> simp [h]

/-- Explicit formula for the updated long-term score `(lsmUpdate ...).st u v`. -/
lemma lsmUpdate_st_eq [DecidableEq V₀] [DecidableEq V₁] (params : LSMParams)
    (state : LSMState V₀ V₁) (p : V₀) (q : V₁) (r : ℕ) (u : V₀) (v : V₁) :
    (lsmUpdate params state p q r).st u v =
      if u = p then
        let inc := if v = q then state.st p v + (r : ℚ) else state.st p v
        if params.longThreshold < state.st p q + (r : ℚ) then inc / 2 else inc
      else state.st u v := by
  unfold lsmUpdate
  dsimp only
  simp only [↓reduceIte]
  by_cases hup : u = p
  · simp only [hup, ↓reduceIte]
    by_cases h : params.longThreshold < state.st p q + (r : ℚ) <;> simp [h]
  · simp [hup]

/-- LSM updates preserve nonnegativity of both `S₀` and `S_t`. -/
theorem lsmUpdate_nonneg [DecidableEq V₀] [DecidableEq V₁] (params : LSMParams)
    (state : LSMState V₀ V₁) (h0 : ∀ u, 0 ≤ state.s0 u) (ht : ∀ u v, 0 ≤ state.st u v)
    (p : V₀) (q : V₁) (r : ℕ) :
    (∀ u, 0 ≤ (lsmUpdate params state p q r).s0 u) ∧
      (∀ u v, 0 ≤ (lsmUpdate params state p q r).st u v) := by
  unfold lsmUpdate
  dsimp only
  simp only [↓reduceIte]
  have hr : (0 : ℚ) ≤ (r : ℚ) := Nat.cast_nonneg r
  constructor
  · intro u
    have hinc : 0 ≤ (if u = p then state.s0 u + (r : ℚ) else state.s0 u) := by
      by_cases hup : u = p
      · simp only [hup, ↓reduceIte]
        exact add_nonneg (h0 p) hr
      · simp only [hup, ↓reduceIte]
        exact h0 u
    by_cases hdec : params.shortThreshold < state.s0 p + (r : ℚ)
    · simp only [hdec, ↓reduceIte]
      linarith
    · simp only [hdec, ↓reduceIte]
      exact hinc
  · intro u v
    by_cases hup : u = p
    · subst hup
      have hinc : 0 ≤ (if v = q then state.st u v + (r : ℚ) else state.st u v) := by
        by_cases hvq : v = q
        · simp only [hvq, ↓reduceIte]
          exact add_nonneg (ht u q) hr
        · simp only [hvq, ↓reduceIte]
          exact ht u v
      by_cases hdec : params.longThreshold < state.st u q + (r : ℚ)
      · simp only [↓reduceIte, hdec]
        linarith
      · simp only [↓reduceIte, hdec]
        exact hinc
    · simp only [hup, ↓reduceIte]
      exact ht u v

/-- **Row independence of LSM long-term decay (`main.tex:428`)**: updating and optionally decaying
row `S_t(p, ·)` leaves every other row `S_t(u, ·)` (`u ≠ p`) completely unchanged. -/
theorem lsmUpdate_st_of_ne [DecidableEq V₀] [DecidableEq V₁] (params : LSMParams)
    (state : LSMState V₀ V₁) {p u : V₀} (hup : u ≠ p) (q v : V₁) (r : ℕ) :
    (lsmUpdate params state p q r).st u v = state.st u v := by
  simp [lsmUpdate, hup]

/-- Exact halving decay on `S₀(·)` strictly preserves relative order among all vertices not equal
to `p`. -/
theorem lsmUpdate_s0_le_iff_of_ne [DecidableEq V₀] [DecidableEq V₁] (params : LSMParams)
    (state : LSMState V₀ V₁) {p u₁ u₂ : V₀} (h₁ : u₁ ≠ p) (h₂ : u₂ ≠ p) (q : V₁) (r : ℕ) :
    (lsmUpdate params state p q r).s0 u₁ ≤ (lsmUpdate params state p q r).s0 u₂ ↔
      state.s0 u₁ ≤ state.s0 u₂ := by
  unfold lsmUpdate
  dsimp only
  simp only [↓reduceIte]
  by_cases hdec : params.shortThreshold < state.s0 p + (r : ℚ)
  · simp only [hdec, ↓reduceIte, h₁, h₂]
    constructor <;> intro h <;> linarith
  · simp only [hdec, ↓reduceIte, h₁, h₂]

/-- Exact halving decay on row `S_t(p, ·)` strictly preserves relative order among all right
vertices not equal to `q`. -/
theorem lsmUpdate_st_le_iff_of_ne [DecidableEq V₀] [DecidableEq V₁] (params : LSMParams)
    (state : LSMState V₀ V₁) (p : V₀) {q v₁ v₂ : V₁} (h₁ : v₁ ≠ q) (h₂ : v₂ ≠ q) (r : ℕ) :
    (lsmUpdate params state p q r).st p v₁ ≤ (lsmUpdate params state p q r).st p v₂ ↔
      state.st p v₁ ≤ state.st p v₂ := by
  unfold lsmUpdate
  dsimp only
  simp only [↓reduceIte]
  by_cases hdec : params.longThreshold < state.st p q + (r : ℚ)
  · simp only [hdec, ↓reduceIte, h₁, h₂]
    constructor <;> intro h <;> linarith
  · simp only [hdec, ↓reduceIte, h₁, h₂]

/-- **Long-Short Memory (LSM) branching heuristics (`main.tex:398-429`)**:
`α` as in McSplit, `β` picks maximum `S₀(p)` in `V_l`, `γ` enumerates `V_r` in decreasing order
of `S_t(p, q)`, and `onMatch` performs the Eq. (4) update with `(T_s, T_l)` halving decay. -/
noncomputable def lsmHeuristics [Fintype V₀] [DecidableEq V₀] [DecidableEq V₁]
    (G₀ : SimpleGraph V₀) [DecidableRel G₀.Adj] (params : LSMParams) :
    StatefulHeuristics V₀ V₁ (LSMState V₀ V₁) where
  selectBidomain _ D h := mcSplitSelectBidomain G₀ D h
  selectBidomain_mem _ D h := mcSplitSelectBidomain_mem G₀ D h
  selectLeft st V_l h := argMaxFinset V_l h st.s0
  selectLeft_mem st V_l h := argMaxFinset_mem V_l h st.s0
  selectRight st p V_r h := argMaxFinset V_r h (st.st p)
  selectRight_mem st p V_r h := argMaxFinset_mem V_r h (st.st p)
  onMatch st p q r := lsmUpdate params st p q r

/-- McSplit+LSM exact MCS solver (`main.tex:398-429`, `570`). -/
noncomputable def mcSplitLSMSolve [Fintype V₀] [Fintype V₁] [DecidableEq V₀] [DecidableEq V₁]
    (G₀ : SimpleGraph V₀) (G₁ : SimpleGraph V₁) [DecidableRel G₀.Adj] [DecidableRel G₁.Adj]
    (params : LSMParams) : CommonSubgraph G₀ G₁ :=
  mcsSolve G₀ G₁ (lsmHeuristics G₀ params) (LSMState.init V₀ V₁)

theorem mcSplitLSMSolve_isMCS [Fintype V₀] [Fintype V₁] [DecidableEq V₀] [DecidableEq V₁]
    (G₀ : SimpleGraph V₀) (G₁ : SimpleGraph V₁) [DecidableRel G₀.Adj] [DecidableRel G₁.Adj]
    (params : LSMParams) :
    CommonSubgraph.IsMCS G₀ G₁ (mcSplitLSMSolve G₀ G₁ params) :=
  mcsSolve_isMCS G₀ G₁ (lsmHeuristics G₀ params) (LSMState.init V₀ V₁)

end ConcreteHeuristics

end Papers.arxiv_2201_06252
