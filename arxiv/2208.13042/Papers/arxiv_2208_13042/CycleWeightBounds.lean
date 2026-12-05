module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Pinzauti, Daniela Bubboloni, "Power
   Graphs of Finite Groups", arXiv:2208.13042, https://arxiv.org/abs/2208.13042. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_13042.MaximalCycles
public import PaperLib.Combinatorics.GraphMinor.Contraction
public import PaperLib.GroupTheory.Order.MinMax
public import Mathlib.GroupTheory.SpecificGroups.Dihedral

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Cycle-Length Bounds, `N`-Weights, and Concrete Group Computations

This module formalizes the second half of Chapter 6 of
Pinzauti–Bubboloni, *Power Graphs of Finite Groups* (`arXiv:2208.13042`, dated `2022-08-27`;
version tag `vN` unstated in staged `SOURCE_LICENSE.txt`), using `Monoid.maxOrder` from
`PaperLib.GroupTheory.Order.MinMax`:

1. **Element-order lower bound (`\label{orderBound}`, repaired)**: `maxCycleLength`,
   `maxCycleLength_ge_maxOrder_repaired` (`Monoid.maxOrder G ≤ maxCycleLength` under
   `∃ x : G, 3 ≤ orderOf x`), and sharpness on groups of exponent dividing `2`
   (`not_exists_isSimpleCycle_of_orderOf_le_two`).
2. **Extending cycles by `N`-classes**: `cycle_extend_nClasses`.
3. **Quotient-path weights and lower bound (`\label{Weigth-length}`, repaired)**: `weightFun`,
   `setWeight`, `properNQuotientGraph`, `maxPathWeight`, `maxOrder_le_maxWeight_add_one` (Remark,
   proved directly by splitting prime-power vs non-prime-power element orders), and
   `maxCycleLength_ge_maxWeight_add_one_repaired` (inequality and equality condition).
4. **Cyclic and dihedral computations**: exact cycle lengths and weights for cyclic groups and
   `DihedralGroup n` (`3 ≤ n`), plus the `DihedralGroup 2` boundary witness
   (`dihedralTwo_no_cycle`).
-/

@[expose] public section

namespace Papers.arxiv_2208_13042

private lemma list_length_eq_natCard {α : Type*} [Finite α] {L : List α}
    (hnd : L.Nodup) (hall : ∀ x : α, x ∈ L) : L.length = Nat.card α := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  rw [← List.toFinset_card_of_nodup hnd, show L.toFinset = Finset.univ by ext x; simp [hall x],
    Finset.card_univ, Nat.card_eq_fintype_card]

private lemma list_length_eq_natCard_set {α : Type*} {L : List α} {S : Set α}
    (hnd : L.Nodup) (hmem : ∀ x, x ∈ L ↔ x ∈ S) : L.length = Nat.card S := by
  classical
  rw [← List.toFinset_card_of_nodup hnd, ← Set.ncard_coe_finset,
    show (L.toFinset : Set α) = S from Set.ext fun x ↦ by simp [hmem x], Nat.card_coe_set_eq]

private lemma sSup_empty_of_forall_notMem {s : Set ℕ} (hs : ∀ n, n ∉ s) : sSup s = 0 := by
  rw [Set.eq_empty_of_forall_notMem hs]; exact (csSup_empty (α := ℕ)).trans Nat.bot_eq_zero

private lemma exists_rotate_head_eq {α : Type*} {L : List α} {v : α} (hv : v ∈ L) :
    ∃ (k : ℕ) (xs : List α), L.rotate k = v :: xs := by
  obtain ⟨A, B, rfl⟩ := List.append_of_mem hv
  exact ⟨A.length, B ++ A, by rw [List.rotate_eq_drop_append_take (by simp)]; simp⟩

private lemma isChain_flatMap_of_isChain {α β : Type*} {R : α → α → Prop} {f : β → List α} :
    ∀ {L : List β},
      (∀ b ∈ L, f b ≠ [] ∧ (f b).IsChain R) →
      L.IsChain (fun b₁ b₂ ↦ ∀ x ∈ (f b₁).getLast?, ∀ y ∈ (f b₂).head?, R x y) →
      (L.flatMap f).IsChain R
  | [], _, _ => List.isChain_nil
  | [b], hf, _ => by simpa using (hf b List.mem_cons_self).2
  | b₁ :: b₂ :: _, hf, hL => by
    rw [List.flatMap_cons, List.isChain_append]
    obtain ⟨hb12, hrest⟩ := List.isChain_cons_cons.mp hL
    refine ⟨(hf b₁ List.mem_cons_self).2,
      isChain_flatMap_of_isChain (fun b hb ↦ hf b (List.mem_cons_of_mem b₁ hb)) hrest,
      fun x hx y hy ↦ hb12 x hx y (by
        rwa [List.flatMap_cons, List.head?_append_of_ne_nil _
          (hf b₂ (List.mem_cons_of_mem b₁ List.mem_cons_self)).1] at hy)⟩

private lemma isChain_imp_of_mem {α : Type*} {R S : α → α → Prop} :
    ∀ {L : List α}, L.IsChain R → (∀ ⦃a b : α⦄, a ∈ L → b ∈ L → R a b → S a b) → L.IsChain S
  | [], _, _ => List.isChain_nil
  | [a], _, _ => List.isChain_singleton a
  | a :: b :: t, hL, h =>
    let ⟨hab, hbt⟩ := List.isChain_cons_cons.mp hL
    List.isChain_cons_cons.mpr ⟨h List.mem_cons_self (by simp) hab,
      isChain_imp_of_mem hbt fun _ _ hx hy ↦
        h (List.mem_cons_of_mem a hx) (List.mem_cons_of_mem a hy)⟩

private lemma isChain_and_ne_of_nodup {α : Type*} {R : α → α → Prop} :
    ∀ {L : List α}, L.Nodup → L.IsChain R → L.IsChain (fun a b ↦ a ≠ b ∧ R a b)
  | [], _, _ => List.isChain_nil
  | [_], _, _ => List.isChain_singleton _
  | _ :: _ :: _, hnd, hch =>
    let ⟨hab, hbt⟩ := List.isChain_cons_cons.mp hch
    List.isChain_cons_cons.mpr ⟨⟨fun h ↦ (List.nodup_cons.mp hnd).1 (h ▸ List.mem_cons_self), hab⟩,
      isChain_and_ne_of_nodup hnd.of_cons hbt⟩

private lemma zpowers_le_of_orderOf_dvd_of_isCyclic {G : Type*} [Group G] [Finite G]
    [IsCyclic G] {u v : G} (hdvd : orderOf u ∣ orderOf v) :
    Subgroup.zpowers u ≤ Subgroup.zpowers v := by
  classical
  let H := Subgroup.zpowers v
  obtain ⟨w', hw'⟩ := exists_orderOf_eq_of_isCyclic (G := H) ((Nat.card_zpowers v).symm ▸ hdvd)
  have hwo : orderOf w'.1 = orderOf u := by simpa [Subgroup.orderOf_coe] using hw'
  let _ : Fintype G := Fintype.ofFinite G
  let W := (Set.toFinite (Subgroup.zpowers w'.1 : Set G)).toFinset
  have hsub : W ⊆ Finset.univ.filter (fun z : G ↦ z ^ orderOf u = 1) := fun z hz ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ z, orderOf_dvd_iff_pow_eq_one.mp
      (hwo ▸ orderOf_dvd_of_mem_zpowers (by simpa [W] using hz))⟩
  have hcard : W.card = orderOf u := by
    rw [← Set.ncard_coe_finset]; simp only [W, Set.Finite.coe_toFinset]
    rw [← Nat.card_coe_set_eq, SetLike.coe_sort_coe, Nat.card_zpowers, hwo]
  have hW_eq : W = Finset.univ.filter (fun z : G ↦ z ^ orderOf u = 1) :=
    Finset.eq_of_subset_of_card_le hsub
      ((IsCyclic.card_pow_eq_one_le (orderOf_pos u)).trans_eq hcard.symm)
  have hu : u ∈ Subgroup.zpowers w'.1 := by
    have huW : u ∈ W := hW_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ u, pow_orderOf_eq_one u⟩
    simpa [W] using huW
  exact (Subgroup.zpowers_le.mpr hu).trans (Subgroup.zpowers_le.mpr w'.2)

private lemma powerGraph_adj_of_orderOf_dvd_of_isCyclic {G : Type*} [Group G] [Finite G]
    [IsCyclic G] {u v : G} (hne : u ≠ v)
    (hdvd : orderOf u ∣ orderOf v ∨ orderOf v ∣ orderOf u) : (Group.powerGraph G).Adj u v :=
  ⟨hne, hdvd.elim (fun h ↦ .inl (zpowers_le_of_orderOf_dvd_of_isCyclic h (Subgroup.mem_zpowers u)))
    (fun h ↦ .inr (zpowers_le_of_orderOf_dvd_of_isCyclic h (Subgroup.mem_zpowers v)))⟩

/-! ### 1. Element-Order Lower Bound (`\label{orderBound}`, Repaired) -/

section OrderBound

/-- The maximum length of a simple cycle (`3 ≤ C.length`) in a simple graph `Γ`,
or `0` if `Γ` is acyclic (applied to finite graphs). -/
noncomputable def maxCycleLength {V : Type*} (Γ : SimpleGraph V) : ℕ :=
  sSup {n : ℕ | ∃ C : List V, IsSimpleCycle Γ C ∧ C.length = n}

private lemma bddAbove_cycleLengths {V : Type*} [Finite V] (Γ : SimpleGraph V) :
    BddAbove {n : ℕ | ∃ C : List V, IsSimpleCycle Γ C ∧ C.length = n} := by
  refine ⟨Nat.card V, fun _ ⟨C, hC, hlen⟩ ↦ ?_⟩
  classical
  let _ : Fintype V := Fintype.ofFinite V
  rw [← hlen, Nat.card_eq_fintype_card]; exact hC.2.1.length_le_card

/-- Every simple cycle of `Γ` has length at most `maxCycleLength Γ`. -/
theorem isSimpleCycle_length_le_maxCycleLength {V : Type*} [Finite V] {Γ : SimpleGraph V}
    {C : List V} (hC : IsSimpleCycle Γ C) : C.length ≤ maxCycleLength Γ :=
  le_csSup (bddAbove_cycleLengths Γ) ⟨C, hC, rfl⟩

/-- If `Γ` contains at least one simple cycle, then `maxCycleLength Γ` is attained by a cycle. -/
theorem exists_isSimpleCycle_length_eq_maxCycleLength {V : Type*} [Finite V] {Γ : SimpleGraph V}
    (hex : ∃ C : List V, IsSimpleCycle Γ C) :
    ∃ C : List V, IsSimpleCycle Γ C ∧ C.length = maxCycleLength Γ :=
  let ⟨C₀, hC₀⟩ := hex
  Nat.sSup_mem (s := {n : ℕ | ∃ C : List V, IsSimpleCycle Γ C ∧ C.length = n})
    ⟨C₀.length, C₀, hC₀, rfl⟩ (bddAbove_cycleLengths Γ)

/-- `maxCycleLength Γ` agrees with the supremum of lengths of `SimpleGraph.Walk.IsCycle`. -/
theorem maxCycleLength_eq_sSup_walk {V : Type*} (Γ : SimpleGraph V) :
    maxCycleLength Γ = sSup {n : ℕ | ∃ (u : V) (p : Γ.Walk u u), p.IsCycle ∧ p.length = n} := by
  rw [maxCycleLength]; congr 1; ext n
  refine ⟨fun ⟨C, hC, hlen⟩ ↦ ?_, fun ⟨u, p, hp, hlen⟩ ↦ ?_⟩
  · obtain ⟨u, p, hp, hdl⟩ := isSimpleCycle_iff_exists_walk_isCycle.mp hC
    exact ⟨u, p, hp, by rw [← hlen, ← hdl, List.length_dropLast, p.length_support]; omega⟩
  · exact ⟨p.support.dropLast, isSimpleCycle_iff_exists_walk_isCycle.mpr ⟨u, p, hp, rfl⟩,
      by rw [← hlen, List.length_dropLast, p.length_support]; omega⟩

private lemma finite_orderOf_le_monoid_maxOrder {G : Type*} [Group G] [Finite G] (x : G) :
    (orderOf x : ℕ∞) ≤ Monoid.maxOrder G := by
  simpa only [extOrderOf_of_isOfFinOrder (isOfFinOrder_of_finite x)] using
    Monoid.extOrderOf_le_maxOrder x

private lemma finite_exists_orderOf_eq_monoid_maxOrder (G : Type*) [Group G] [Finite G] :
    ∃ x : G, (orderOf x : ℕ∞) = Monoid.maxOrder G := by
  obtain ⟨x, _, hx⟩ := Monoid.exists_orderOf_eq_maxOrder
    (show Monoid.maxOrder G < ⊤ from
      Monoid.maxOrder_lt_top_iff_exponentExists.mpr Monoid.ExponentExists.of_finite)
  exact ⟨x, hx⟩

/-- Any element `x : G` with `3 ≤ orderOf x` produces a simple cycle of length `orderOf x` in
`Group.powerGraph G`. -/
theorem exists_isSimpleCycle_of_three_le_orderOf {G : Type*} [Group G] [Finite G]
    {x : G} (hx : 3 ≤ orderOf x) :
    ∃ C : List G, IsSimpleCycle (Group.powerGraph G) C ∧ C.length = orderOf x := by
  let H := Subgroup.zpowers x; have hH_cyc : IsCyclic H := Subgroup.isCyclic_zpowers x
  obtain ⟨CH, hCH_cyc, hCH_all⟩ :=
    cyclic_powerGraph_has_hamiltonianCycle (G := H) ((Nat.card_zpowers x).symm ▸ hx)
  have hCH_len : CH.length = orderOf x :=
    (list_length_eq_natCard hCH_cyc.2.1 hCH_all).trans (Nat.card_zpowers x)
  refine ⟨CH.map Subtype.val, ⟨List.map_eq_nil_iff.not.mpr hCH_cyc.1,
    hCH_cyc.2.1.map Subtype.val_injective, by simp [hCH_len, hx],
    by rw [List.isChain_map]
       exact hCH_cyc.2.2.2.1.imp fun u v huv ↦ by
         rwa [← powerGraph_induce_subgroup G H, SimpleGraph.induce_adj] at huv,
    by simp only [List.getLast_map, List.head_map]
       have huv := hCH_cyc.2.2.2.2
       rwa [← powerGraph_induce_subgroup G H, SimpleGraph.induce_adj] at huv⟩, by simp [hCH_len]⟩

/-- **Proposition (`\label{orderBound}`, repaired)**: in a finite group `G` containing an element
of order at least `3`, `Monoid.maxOrder G ≤ (maxCycleLength (Group.powerGraph G) : ℕ∞)`. -/
theorem maxCycleLength_ge_maxOrder_repaired {G : Type*} [Group G] [Finite G]
    (h3 : ∃ x : G, 3 ≤ orderOf x) :
    Monoid.maxOrder G ≤ (maxCycleLength (Group.powerGraph G) : ℕ∞) := by
  obtain ⟨x, hx⟩ := finite_exists_orderOf_eq_monoid_maxOrder G
  obtain ⟨y, hy3⟩ := h3
  have hy_le : (orderOf y : ℕ∞) ≤ (orderOf x : ℕ∞) :=
    hx.symm ▸ finite_orderOf_le_monoid_maxOrder y
  obtain ⟨C, hC_cyc, hC_len⟩ :=
    exists_isSimpleCycle_of_three_le_orderOf (hy3.trans (Nat.cast_le.mp hy_le))
  rw [← hx, Nat.cast_le, ← hC_len]
  exact isSimpleCycle_length_le_maxCycleLength hC_cyc

private lemma mem_zpowers_eq_one_or_self_of_orderOf_eq_two {G : Type*} [Group G] {a b : G}
    (hb : orderOf b = 2) (ha : a ∈ Subgroup.zpowers b) : a = 1 ∨ a = b := by
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp ha
  rw [← zpow_mod_orderOf, hb]
  have h0 := Int.emod_nonneg k (by decide : (2 : ℤ) ≠ 0)
  have h1 := Int.emod_lt_of_pos k (by decide : (0 : ℤ) < 2)
  rcases (by omega : k % 2 = 0 ∨ k % 2 = 1) with h | h <;> simp [h]

private lemma eq_one_or_eq_one_of_powerGraph_adj_of_orderOf_le_two {G : Type*} [Group G] [Finite G]
    (h2 : ∀ x : G, orderOf x ≤ 2) {u v : G} (huv : (Group.powerGraph G).Adj u v) :
    u = 1 ∨ v = 1 := by
  by_contra hneither; push Not at hneither
  have hpow2 : ∀ {a b : G}, a ≠ 1 → b ≠ 1 → a ∈ Subgroup.zpowers b → a = b :=
      fun {a b} ha hb hab ↦ by
    have hb2 : orderOf b = 2 := le_antisymm (h2 b)
      (by have := orderOf_pos b; by_contra hlt; exact hb (orderOf_eq_one_iff.mp (by omega)))
    exact (mem_zpowers_eq_one_or_self_of_orderOf_eq_two hb2 hab).resolve_left ha
  exact huv.1 (huv.2.elim (hpow2 hneither.1 hneither.2)
    fun h ↦ (hpow2 hneither.2 hneither.1 h).symm)

/-- **Sharpness of `\label{orderBound}` repair**: if every element of a finite group `G` has order
at most `2`, then `Group.powerGraph G` contains no simple cycles. -/
theorem not_exists_isSimpleCycle_of_orderOf_le_two {G : Type*} [Group G] [Finite G]
    (h2 : ∀ x : G, orderOf x ≤ 2) :
    ¬ ∃ C : List G, IsSimpleCycle (Group.powerGraph G) C := by
  rintro ⟨C, hC⟩
  have h1_or : ∃ v ∈ C, v ≠ 1 := by
    rcases hC with ⟨hne, hnd, hlen, _, _⟩
    rcases C with _ | ⟨a, _ | ⟨b, _⟩⟩
    · exact (hne rfl).elim
    · simp at hlen
    · by_cases ha1 : a = 1
      · exact ⟨b, by simp, fun hb ↦ (List.nodup_cons.mp hnd).1 (by simp [ha1, hb])⟩
      · exact ⟨a, by simp, ha1⟩
  obtain ⟨v, hvC, hv1⟩ := h1_or
  obtain ⟨u, w, huw, hvu, hvw⟩ := hC.two_distinct_neighbors hvC
  exact huw (((eq_one_or_eq_one_of_powerGraph_adj_of_orderOf_le_two h2 hvu).resolve_left hv1).trans
    ((eq_one_or_eq_one_of_powerGraph_adj_of_orderOf_le_two h2 hvw).resolve_left hv1).symm)

end OrderBound

/-! ### 2. Extending Cycles by `N`-Classes -/

section CycleExtendNClasses

/-- **Lemma**: any simple cycle `C` in `Group.powerGraph G` extends to
a simple cycle `C'` containing `C` and the entire `N`-class `[x]_N` of every `x ∈ C'`. -/
theorem cycle_extend_nClasses {G : Type*} [Group G] [Finite G] {C : List G}
    (hC : IsSimpleCycle (Group.powerGraph G) C) :
    ∃ C' : List G, IsSimpleCycle (Group.powerGraph G) C' ∧ C ⊆ C' ∧
      ∀ x ∈ C', nClass x ⊆ {v : G | v ∈ C'} := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  suffices hgen : ∀ (k : ℕ) (C : List G), IsSimpleCycle (Group.powerGraph G) C →
      Fintype.card G - C.length ≤ k → ∃ C' : List G, IsSimpleCycle (Group.powerGraph G) C' ∧
        C ⊆ C' ∧ ∀ x ∈ C', nClass x ⊆ {v : G | v ∈ C'} from
    hgen (Fintype.card G - C.length) C hC le_rfl
  intro k; induction k with
  | zero =>
    intro C hC hk
    have hfull : C.toFinset = Finset.univ := Finset.eq_univ_of_card _
      (by rw [List.toFinset_card_of_nodup hC.2.1]; have := hC.2.1.length_le_card; omega)
    exact ⟨C, hC, fun _ h ↦ h, fun _ _ y _ ↦ List.mem_toFinset.mp (hfull ▸ Finset.mem_univ y)⟩
  | succ k ih =>
    intro C hC hk
    by_cases hdone : ∀ x ∈ C, nClass x ⊆ {v : G | v ∈ C}
    · exact ⟨C, hC, fun _ h ↦ h, hdone⟩
    · push Not at hdone; obtain ⟨x, hxC, hnot_sub⟩ := hdone
      obtain ⟨y₀, hy₀_n, hy₀_notC⟩ := Set.not_subset.mp hnot_sub
      obtain ⟨r, xs, hrot⟩ := exists_rotate_head_eq hxC
      have hC₁ : IsSimpleCycle (Group.powerGraph G) (x :: xs) := hrot ▸ hC.rotate r
      let X : List G := (Set.toFinite (nClass x \ {v : G | v ∈ x :: xs})).toFinset.toList
      have hX_mem : ∀ z, z ∈ X ↔ z ∈ nClass x ∧ z ∉ x :: xs := fun z ↦ by simp [X]
      have hX_ne : X ≠ [] := List.ne_nil_of_mem ((hX_mem y₀).mpr
        ⟨hy₀_n, fun h ↦ hy₀_notC ((List.mem_rotate (n := r)).mp (hrot ▸ h))⟩)
      have hX_nd : X.Nodup := Finset.nodup_toList _
      have hX_ch : X.IsChain (Group.powerGraph G).Adj := (hX_nd.imp_of_mem fun ha hb hne ↦
        isClique_powerGraph_nClass x ((hX_mem _).mp ha).1 ((hX_mem _).mp hb).1 hne).isChain
      rcases xs with _ | ⟨x₂, xs'⟩
      · have := hC₁.2.2.1; simp at this
      let C₁ : List G := x :: (X ++ x₂ :: xs')
      have hC₁_nd : C₁.Nodup := List.nodup_cons.mpr ⟨fun hm ↦ (List.mem_append.mp hm).elim
        (fun hX ↦ ((hX_mem x).mp hX).2 List.mem_cons_self) (List.nodup_cons.mp hC₁.2.1).1,
        List.nodup_append.mpr ⟨hX_nd, hC₁.2.1.of_cons, fun z hzX _ hw hzw ↦
          ((hX_mem z).mp hzX).2 (hzw ▸ List.mem_cons_of_mem x hw)⟩⟩
      have hC₁_ch : C₁.IsChain (Group.powerGraph G).Adj := by
        refine List.isChain_cons.mpr ⟨fun v hv ↦ ?_, List.isChain_append.mpr ⟨hX_ch,
          (List.isChain_cons_cons.mp hC₁.2.2.2.1).2, fun u hu v hv ↦ ?_⟩⟩
        · rw [List.head?_append_of_ne_nil _ hX_ne] at hv
          have hm := (hX_mem v).mp (List.mem_of_head? hv)
          exact adj_of_nRel hm.1 fun h ↦ hm.2 (h ▸ List.mem_cons_self)
        · have hm := (hX_mem u).mp (List.mem_of_getLast? hu)
          have hx2 : x₂ ∈ (Group.powerGraph G).closedNeighborSet x :=
            Or.inr (List.isChain_cons_cons.mp hC₁.2.2.2.1).1
          rw [mem_nClass_iff.mp hm.1, SimpleGraph.mem_closedNeighborSet] at hx2
          rw [← (by simpa using hv : x₂ = v)]
          exact hx2.resolve_left fun h ↦ hm.2 (by simp [h.symm])
      have hC₁_close : (Group.powerGraph G).Adj (C₁.getLast (List.cons_ne_nil _ _))
          (C₁.head (List.cons_ne_nil _ _)) := by
        have hlast : C₁.getLast (List.cons_ne_nil _ _) =
            (x :: x₂ :: xs').getLast (List.cons_ne_nil _ _) := by
          simp [C₁, List.getLast_cons (List.append_ne_nil_of_right_ne_nil X
            (List.cons_ne_nil x₂ xs')), List.getLast_append_of_ne_nil _ (List.cons_ne_nil x₂ xs'),
            List.getLast_cons (List.cons_ne_nil x₂ xs')]
        exact hlast ▸ hC₁.2.2.2.2
      have hC₁_len : C.length < C₁.length := by
        have hlen_rot : (x :: x₂ :: xs').length = C.length := by rw [← hrot, List.length_rotate]
        have := List.length_pos_iff.mpr hX_ne
        simp only [C₁, List.length_cons, List.length_append] at *; omega
      have hsub_C : C ⊆ C₁ := fun z hz ↦ by
        rcases List.mem_cons.mp (hrot ▸ List.mem_rotate.mpr hz) with rfl | hzx
        exacts [List.mem_cons_self, List.mem_cons_of_mem x (List.mem_append_right X hzx)]
      obtain ⟨C', hC'_cyc, hC₁_sub, hC'_n⟩ := ih C₁
        ⟨List.cons_ne_nil _ _, hC₁_nd, by have := hC.2.2.1; omega, hC₁_ch, hC₁_close⟩
        (by have := hC₁_nd.length_le_card; omega)
      exact ⟨C', hC'_cyc, fun z hz ↦ hC₁_sub (hsub_C hz), hC'_n⟩

end CycleExtendNClasses

/-! ### 3. Weight Function, Order-Weight Inequality, and `\label{Weigth-length}` -/

section WeightBound

/-- **Definition (Ch 6)**: the `s`-weight function `w_s : Quotient s → ℕ`. -/
noncomputable def weightFun {V : Type*} (s : Setoid V) (c : Quotient s) : ℕ :=
  Nat.card (Quotient.mk s ⁻¹' {c})

/-- Evaluation formula for `weightFun`. -/
theorem weightFun_apply {V : Type*} (s : Setoid V) (c : Quotient s) :
    weightFun s c = Nat.card (Quotient.mk s ⁻¹' {c}) := rfl

/-- **Definition (Ch 6)**: the `s`-weight `w_s(X)` of a subset `X ⊆ Quotient s`. -/
noncomputable def setWeight {V : Type*} [Finite V] (s : Setoid V) (X : Set (Quotient s)) : ℕ := by
  classical exact (Set.toFinite X).toFinset.sum (weightFun s)

/-- Every equivalence class has positive weight. -/
theorem weightFun_pos {V : Type*} [Finite V] (s : Setoid V) (c : Quotient s) :
    0 < weightFun s c :=
  let ⟨x, hx⟩ := Quotient.exists_rep c
  Nat.card_pos_iff.mpr ⟨⟨x, hx⟩, inferInstance⟩

/-- `setWeight s {c | c ∈ W}` equals `(W.map (weightFun s)).sum` for duplicate-free `W`. -/
theorem setWeight_eq_sum_map {V : Type*} [Finite V] (s : Setoid V) {W : List (Quotient s)}
    (hW : W.Nodup) :
    setWeight s {c : Quotient s | c ∈ W} = (W.map (weightFun s)).sum := by
  classical
  have htoF : (Set.toFinite {c : Quotient s | c ∈ W}).toFinset = W.toFinset := by ext c; simp
  rw [setWeight, htoF, List.sum_toFinset _ hW]

/-- `setWeight s` is monotone with respect to subset inclusion. -/
theorem setWeight_mono {V : Type*} [Finite V] (s : Setoid V) {X Y : Set (Quotient s)}
    (hXY : X ⊆ Y) : setWeight s X ≤ setWeight s Y := by
  classical
  exact Finset.sum_le_sum_of_subset fun c hc ↦
    (Set.Finite.mem_toFinset (Set.toFinite Y)).mpr
      (hXY ((Set.Finite.mem_toFinset (Set.toFinite X)).mp hc))

/-- Additivity of `setWeight s` across set difference `X \ Y` and `Y` when `Y ⊆ X`. -/
theorem setWeight_sdiff {V : Type*} [Finite V] (s : Setoid V) {X Y : Set (Quotient s)}
    (hYX : Y ⊆ X) : setWeight s (X \ Y) + setWeight s Y = setWeight s X := by
  classical
  have hsub : (Set.toFinite Y).toFinset ⊆ (Set.toFinite X).toFinset := fun c hc ↦
    (Set.Finite.mem_toFinset (Set.toFinite X)).mpr
      (hYX ((Set.Finite.mem_toFinset (Set.toFinite Y)).mp hc))
  have hsdiff : (Set.toFinite (X \ Y)).toFinset =
      (Set.toFinite X).toFinset \ (Set.toFinite Y).toFinset := by ext c; simp
  rw [setWeight, setWeight, setWeight, hsdiff]
  exact Finset.sum_sdiff hsub

/-- `setWeight s` over `X` equals `Nat.card (Quotient.mk s ⁻¹' X)`. -/
theorem setWeight_eq_natCard_preimage {V : Type*} [Finite V] (s : Setoid V)
    (X : Set (Quotient s)) : setWeight s X = Nat.card (Quotient.mk s ⁻¹' X) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype (Quotient s) := Fintype.ofFinite (Quotient s)
  let XF : Finset (Quotient s) := (Set.toFinite X).toFinset
  have hpre : (Finset.univ.filter (fun v : V ↦ Quotient.mk s v ∈ XF)).card =
      ∑ c ∈ XF, (Finset.univ.filter (fun v : V ↦ Quotient.mk s v = c)).card := by
    rw [← Finset.card_biUnion (fun c₁ _ c₂ _ hne ↦ Finset.disjoint_left.mpr fun v h1 h2 ↦
      hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))]
    congr 1; ext v; simp
  rw [Nat.card_eq_fintype_card, ← Set.toFinset_card, show (Quotient.mk s ⁻¹' X).toFinset =
      Finset.univ.filter (fun v : V ↦ Quotient.mk s v ∈ XF) by ext v; simp [XF], hpre]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [weightFun, Nat.card_eq_fintype_card, ← Set.toFinset_card]; congr 1; ext v; simp

private abbrev nSubSetoid (G : Type*) [Group G] :=
  Setoid.comap (Subtype.val : {g : G // g ≠ 1} → G) (nSetoid G)

private abbrev NQuot (G : Type*) [Group G] := Quotient (nSubSetoid G)

/-- The `N`-quotient graph `P*(G) / N` of `properPowerGraph G`. -/
def properNQuotientGraph (G : Type*) [Group G] :
    SimpleGraph (Quotient (Setoid.comap (Subtype.val : {g : G // g ≠ 1} → G) (nSetoid G))) :=
  (properPowerGraph G).quotientGraph (Setoid.comap Subtype.val (nSetoid G))

/-- The maximum `N`-weight `w_G` of a simple path in `properNQuotientGraph G`. -/
noncomputable def maxPathWeight (G : Type*) [Group G] [Finite G] : ℕ :=
  sSup {n : ℕ | ∃ W : List (Quotient (Setoid.comap (Subtype.val : {g : G // g ≠ 1} → G)
    (nSetoid G))),
    IsSimplePath (properNQuotientGraph G) W ∧
      setWeight (Setoid.comap Subtype.val (nSetoid G)) {c | c ∈ W} = n}

private lemma bddAbove_pathWeights (G : Type*) [Group G] [Finite G] :
    BddAbove {n : ℕ | ∃ W : List (NQuot G),
      IsSimplePath (properNQuotientGraph G) W ∧ setWeight (nSubSetoid G) {c | c ∈ W} = n} := by
  refine ⟨Nat.card G, fun _ ⟨W, _, hW⟩ ↦ ?_⟩
  rw [← hW, setWeight_eq_natCard_preimage]
  exact Nat.card_le_card_of_injective (fun u ↦ u.1.1) fun _ _ h ↦ Subtype.ext (Subtype.ext h)

/-- Any simple path in `properNQuotientGraph G` has `N`-weight at most `maxPathWeight G`. -/
theorem setWeight_le_maxPathWeight {G : Type*} [Group G] [Finite G]
    {W : List (Quotient (Setoid.comap (Subtype.val : {g : G // g ≠ 1} → G) (nSetoid G)))}
    (hW : IsSimplePath (properNQuotientGraph G) W) :
    setWeight (Setoid.comap Subtype.val (nSetoid G)) {c | c ∈ W} ≤ maxPathWeight G :=
  le_csSup (bddAbove_pathWeights G) ⟨W, hW, rfl⟩

/-- When `G` is nontrivial and finite, `maxPathWeight G` is attained by a simple path. -/
theorem exists_isSimplePath_weight_eq_maxPathWeight (G : Type*) [Group G] [Finite G]
    [Nontrivial G] :
    ∃ W : List (Quotient (Setoid.comap (Subtype.val : {g : G // g ≠ 1} → G) (nSetoid G))),
      IsSimplePath (properNQuotientGraph G) W ∧
        setWeight (Setoid.comap Subtype.val (nSetoid G)) {c | c ∈ W} = maxPathWeight G := by
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  exact Nat.sSup_mem (s := {n : ℕ | ∃ W : List (NQuot G),
      IsSimplePath (properNQuotientGraph G) W ∧ setWeight (nSubSetoid G) {c | c ∈ W} = n})
    ⟨_, ⟨[Quotient.mk (nSubSetoid G) ⟨g, hg⟩],
      ⟨List.cons_ne_nil _ _, List.nodup_singleton _, List.isChain_singleton _⟩, rfl⟩⟩
    (bddAbove_pathWeights G)

private lemma properPowerGraph_adj_of_quotient_adj {G : Type*} [Group G] {c₁ c₂ : NQuot G}
    (hadj : (properNQuotientGraph G).Adj c₁ c₂)
    {u v : {g : G // g ≠ 1}} (hu : Quotient.mk _ u = c₁) (hv : Quotient.mk _ v = c₂) :
    (Group.powerGraph G).Adj u.1 v.1 := by
  obtain ⟨hcne, a, b, hab, ha, hb⟩ := SimpleGraph.quotientGraph_adj_iff.mp hadj
  have hne : u.1 ≠ v.1 := fun h ↦
    hcne (hu.symm.trans ((congrArg (Quotient.mk _) (Subtype.ext h)).trans hv))
  have hub : (Group.powerGraph G).Adj u.1 b.1 :=
    ((SimpleGraph.mem_closedNeighborSet _ _ _).mp (Quotient.exact (ha.trans hu.symm) ▸
      Or.inr (properPowerGraph_adj.mp hab))).resolve_left fun h ↦
      hcne (hu.symm.trans ((congrArg (Quotient.mk _) (Subtype.ext h.symm)).trans hb))
  exact (((SimpleGraph.mem_closedNeighborSet _ _ _).mp (Quotient.exact (hb.trans hv.symm) ▸
    Or.inr hub.symm)).resolve_left hne).symm

private lemma orderOf_dvd_or_dvd_of_mem_closedNeighborSet {H : Type*} [Group H]
    {c w : H} (hc : c ∈ (Group.powerGraph H).closedNeighborSet w) :
    orderOf c ∣ orderOf w ∨ orderOf w ∣ orderOf c :=
  ((SimpleGraph.mem_closedNeighborSet _ _ _).mp hc).elim (fun h ↦ h ▸ .inl dvd_rfl)
    fun hwc ↦ hwc.2.symm.imp orderOf_dvd_of_mem_zpowers orderOf_dvd_of_mem_zpowers

/-- In a finite cyclic group `H` of non-prime-power order, `N`-equivalence on `H \ {1}` coincides
with `◇`-equivalence. -/
theorem nRel_implies_diamondRel_of_isCyclic_of_not_isPrimePow {H : Type*} [Group H] [Finite H]
    [IsCyclic H] (hnp : ¬ IsPrimePow (Nat.card H)) {a b : H} (ha1 : a ≠ 1) (hb1 : b ≠ 1)
    (hN : nRel H a b) : diamondRel H a b := by
  by_cases hab : a = b
  · exact hab ▸ diamondRel_refl a
  · suffices hord_eq : orderOf a = orderOf b from ((sameOrderRel_tfae hab hord_eq).out 3 2).mp hN
    have half : ∀ {u v : H}, u ≠ 1 → v ≠ 1 → u ≠ v → nRel H u v → orderOf u ≤ orderOf v →
        orderOf u = orderOf v := by
      intro u v hu1 hv1 huv hNuv hle; by_contra hne_ord
      have hdvd : orderOf u ∣ orderOf v := (adj_of_nRel hNuv huv).2.elim
        orderOf_dvd_of_mem_zpowers fun h ↦ absurd (le_antisymm hle
          (Nat.le_of_dvd (orderOf_pos u) (orderOf_dvd_of_mem_zpowers h))) hne_ord
      have hu_gt1 : 1 < orderOf u :=
        Nat.lt_of_le_of_ne (orderOf_pos u) fun h ↦ hu1 (orderOf_eq_one_iff.mp h.symm)
      have hu_dvd_n := orderOf_dvd_natCard u; have hv_dvd_n := orderOf_dvd_natCard v
      by_cases hex_q : ∃ q : ℕ, q.Prime ∧ q ∣ Nat.card H ∧ ¬ q ∣ orderOf u
      · obtain ⟨q, hq, hqn, hq_u⟩ := hex_q
        by_cases hqv : q ∣ orderOf v
        · obtain ⟨c, hc⟩ := exists_orderOf_eq_of_isCyclic hqn
          have hc_ne_v : c ≠ v := fun h ↦ by
            have heq : q = orderOf v := hc.symm.trans (congrArg orderOf h)
            rcases (Nat.dvd_prime (heq ▸ hq)).mp hdvd with _ | h2
            exacts [by omega, hq_u (h2 ▸ heq ▸ dvd_rfl)]
          have hc_u : c ∈ (Group.powerGraph H).closedNeighborSet u := by
            rw [nRel_def] at hNuv; rw [hNuv]
            exact (SimpleGraph.mem_closedNeighborSet _ _ _).mpr (Or.inr
              (powerGraph_adj_of_orderOf_dvd_of_isCyclic hc_ne_v.symm (.inr (hc ▸ hqv))))
          rcases orderOf_dvd_or_dvd_of_mem_closedNeighborSet hc_u with h1 | h2
          · exact hq_u (hc ▸ h1)
          · rcases (Nat.dvd_prime hq).mp (hc ▸ h2) with _ | h3
            exacts [by omega, hq_u (h3 ▸ dvd_rfl)]
        · obtain ⟨c, hc⟩ := exists_orderOf_eq_of_isCyclic
            ((hq.coprime_iff_not_dvd.mpr hq_u).mul_dvd_of_dvd_of_dvd hqn hu_dvd_n)
          have hc_ne_u : c ≠ u := fun h ↦ by
            have : q * orderOf u = orderOf u := hc.symm.trans (congrArg orderOf h)
            have := hq.two_le; nlinarith
          have hc_v : c ∈ (Group.powerGraph H).closedNeighborSet v := by
            rw [nRel_def] at hNuv; rw [← hNuv]
            exact (SimpleGraph.mem_closedNeighborSet _ _ _).mpr (Or.inr
              (powerGraph_adj_of_orderOf_dvd_of_isCyclic hc_ne_u.symm
                (.inl (hc ▸ dvd_mul_left _ _))))
          rcases orderOf_dvd_or_dvd_of_mem_closedNeighborSet hc_v with hdv | hvd
          · rw [hc] at hdv; exact hqv ((dvd_mul_right q _).trans hdv)
          · rw [hc] at hvd
            have hle' := Nat.le_of_dvd (orderOf_pos u)
              ((hq.coprime_iff_not_dvd.mpr hqv).symm.dvd_of_dvd_mul_left hvd)
            omega
      · push Not at hex_q
        have hex_p : ∃ p : ℕ, (orderOf v).factorization p > (orderOf u).factorization p ∧
            p.Prime ∧ p ∣ orderOf v := by
          by_contra hall; push Not at hall
          have hdv : orderOf v ∣ orderOf u := (Nat.factorization_le_iff_dvd
            (orderOf_pos v).ne' (orderOf_pos u).ne').mp fun p ↦ by
            by_cases hpv : p ∈ (orderOf v).primeFactors
            · exact not_lt.mp fun hgt ↦ hall p hgt (Nat.prime_of_mem_primeFactors hpv)
                (Nat.dvd_of_mem_primeFactors hpv)
            · rw [Finsupp.notMem_support_iff.mp (Nat.support_factorization (orderOf v) ▸ hpv)]
              omega
          have := Nat.le_of_dvd (orderOf_pos u) hdv; omega
        obtain ⟨p, hfac, hp, hpv⟩ := hex_p; have hpn : p ∣ Nat.card H := hpv.trans hv_dvd_n
        have hex_q' : ∃ q : ℕ, q.Prime ∧ q ∣ Nat.card H ∧ q ≠ p := by
          by_contra hall; push Not at hall; apply hnp
          have hpf : (Nat.card H).primeFactors = {p} := by
            ext q; simp only [Nat.mem_primeFactors, ne_eq, (Nat.card_pos (α := H)).ne',
              not_false_eq_true, and_true, Finset.mem_singleton]
            exact ⟨fun ⟨hq, hqd⟩ ↦ hall q hq hqd, fun hqp ↦ hqp ▸ ⟨hp, hpn⟩⟩
          rw [isPrimePow_nat_iff]
          refine ⟨p, (Nat.card H).factorization p, hp,
            hp.factorization_pos_of_dvd (Nat.card_pos (α := H)).ne' hpn, ?_⟩
          have hprod := Nat.prod_factorization_pow_eq_self (Nat.card_pos (α := H)).ne'
          rwa [Finsupp.prod, Nat.support_factorization, hpf, Finset.prod_singleton] at hprod
        obtain ⟨q, hq, hqn, hqp⟩ := hex_q'; have hqu : q ∣ orderOf u := hex_q q hq hqn
        obtain ⟨c, hc⟩ :=
          exists_orderOf_eq_of_isCyclic ((Nat.ordProj_dvd (orderOf v) p).trans hv_dvd_n)
        have hc_ne_v : c ≠ v := fun h ↦
          hqp ((hp.dvd_iff_eq hq.ne_one).mp (hq.dvd_of_dvd_pow (hc ▸ h ▸ hqu.trans hdvd))).symm
        have hc_u : c ∈ (Group.powerGraph H).closedNeighborSet u := by
          rw [nRel_def] at hNuv; rw [hNuv]
          exact (SimpleGraph.mem_closedNeighborSet _ _ _).mpr (Or.inr
            (powerGraph_adj_of_orderOf_dvd_of_isCyclic hc_ne_v.symm
              (.inr (hc ▸ Nat.ordProj_dvd (orderOf v) p))))
        rcases orderOf_dvd_or_dvd_of_mem_closedNeighborSet hc_u with hpk | hupk
        · rw [hc] at hpk
          have hle' := (Nat.factorization_le_iff_dvd (pow_ne_zero _ hp.ne_zero)
            (orderOf_pos u).ne').mpr hpk p
          simp only [hp.factorization_pow, Finsupp.single_eq_same] at hle'; omega
        · rw [hc] at hupk
          exact hqp ((hp.dvd_iff_eq hq.ne_one).mp (hq.dvd_of_dvd_pow (hqu.trans hupk))).symm
    rcases le_total (orderOf a) (orderOf b) with h | h
    exacts [half ha1 hb1 hab hN h, (half hb1 ha1 (Ne.symm hab) (nRel_symm hN) h).symm]

/-- For every `x : G` in a finite group `G`, `orderOf x ≤ maxPathWeight G + 1`. -/
theorem orderOf_le_maxPathWeight_add_one {G : Type*} [Group G] [Finite G] (x : G) :
    orderOf x ≤ maxPathWeight G + 1 := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  by_cases hx1 : x = 1
  · rw [hx1, orderOf_one]; omega
  · have hx_ge2 : 2 ≤ orderOf x := by
      by_contra hlt; have := orderOf_pos x; exact hx1 (orderOf_eq_one_iff.mp (by omega))
    let H := Subgroup.zpowers x; have hH_cyc : IsCyclic H := Subgroup.isCyclic_zpowers x
    have hH_card : Nat.card H = orderOf x := Nat.card_zpowers x
    let XH : Set (NQuot G) :=
      {c | ∃ u : {g : G // g ≠ 1}, u.1 ∈ H ∧ Quotient.mk (nSubSetoid G) u = c}
    have hpre_card : orderOf x - 1 ≤ Nat.card (Quotient.mk (nSubSetoid G) ⁻¹' XH) := by
      have hSH : Nat.card ((H : Set G) \ {1} : Set G) = orderOf x - 1 := by
        rw [Nat.card_coe_set_eq, Set.ncard_sdiff_singleton_of_mem (one_mem H),
          ← Nat.card_coe_set_eq, SetLike.coe_sort_coe, hH_card]
      exact hSH ▸ Nat.card_le_card_of_injective
        (fun u ↦ ⟨⟨u.1, u.2.2⟩, ⟨⟨u.1, u.2.2⟩, u.2.1, rfl⟩⟩)
        fun _ _ h ↦ Subtype.ext (congrArg (fun z ↦ z.1.1) h)
    by_cases hpp : IsPrimePow (orderOf x)
    · let W : List (NQuot G) := (Set.toFinite XH).toFinset.toList
      have hW_mem : ∀ c, c ∈ W ↔ c ∈ XH := fun c ↦ by
        simp only [W, Finset.mem_toList, Set.Finite.mem_toFinset]
      have hW_ch : W.IsChain (properNQuotientGraph G).Adj := by
        refine ((Finset.nodup_toList _ : W.Nodup).imp_of_mem fun ha hb hne ↦ ?_).isChain
        obtain ⟨u₁, hu₁, hq₁⟩ := (hW_mem _).mp ha; obtain ⟨u₂, hu₂, hq₂⟩ := (hW_mem _).mp hb
        have hadj_H : (Group.powerGraph H).Adj ⟨u₁.1, hu₁⟩ ⟨u₂.1, hu₂⟩ := by
          rw [powerGraph_eq_top_iff_of_isCyclic.mpr (.inr (hH_card ▸ hpp))]
          exact fun h ↦ hne (hq₁.symm.trans ((congrArg (Quotient.mk (nSubSetoid G))
            (Subtype.ext (congrArg (Subtype.val : H → G) h))).trans hq₂))
        rw [← powerGraph_induce_subgroup G H, SimpleGraph.induce_adj] at hadj_H
        exact SimpleGraph.quotientGraph_adj_iff.mpr ⟨hne, u₁, u₂, hadj_H, hq₁, hq₂⟩
      have hW_wt := setWeight_le_maxPathWeight ⟨List.ne_nil_of_mem ((hW_mem _).mpr
        ⟨⟨x, hx1⟩, Subgroup.mem_zpowers x, rfl⟩), Finset.nodup_toList _, hW_ch⟩
      change setWeight (nSubSetoid G) {c | c ∈ W} ≤ maxPathWeight G at hW_wt
      rw [show ({c : NQuot G | c ∈ W} : Set (NQuot G)) = XH from Set.ext hW_mem,
        setWeight_eq_natCard_preimage] at hW_wt; omega
    · obtain ⟨L, hL_nd, hL_mem, hL_head, hL_ch⟩ := exists_divisors_snake (orderOf x) (orderOf_pos x)
      rcases L with _ | ⟨d₀, L'⟩
      · simp at hL_head
      · obtain rfl : d₀ = 1 := by simpa using hL_head
        have hL'_ne : L' ≠ [] := fun h ↦ by
          have := (hL_mem (orderOf x)).mpr dvd_rfl; rw [h, List.mem_singleton] at this; omega
        have hex_rep : ∀ d ∈ L', ∃ u : {g : G // g ≠ 1}, u.1 ∈ H ∧ orderOf u.1 = d := fun d hd ↦ by
          have hd1 : d ≠ 1 := fun h1 ↦ (List.nodup_cons.mp hL_nd).1 (h1 ▸ hd)
          obtain ⟨⟨u, hu⟩, hu_ord⟩ := exists_orderOf_eq_of_isCyclic (G := H)
            (hH_card ▸ (hL_mem d).mp (List.mem_cons_of_mem 1 hd))
          have ho : orderOf u = d := by simpa [Subgroup.orderOf_coe] using hu_ord
          exact ⟨⟨u, fun h1 ↦ hd1 (by rw [← ho, h1, orderOf_one])⟩, hu, ho⟩
        let rep : ℕ → {g : G // g ≠ 1} := fun d ↦
          if h : d ∈ L' then (hex_rep d h).choose else ⟨x, hx1⟩
        have hrep : ∀ {d}, d ∈ L' → (rep d).1 ∈ H ∧ orderOf (rep d).1 = d := fun {d} hd ↦ by
          simpa [rep, hd] using (hex_rep d hd).choose_spec
        let W : List (NQuot G) := L'.map fun d ↦ Quotient.mk (nSubSetoid G) (rep d)
        have hf_inj : ∀ {d₁ d₂}, d₁ ∈ L' → d₂ ∈ L' →
            Quotient.mk (nSubSetoid G) (rep d₁) =
              Quotient.mk (nSubSetoid G) (rep d₂) → d₁ = d₂ := by
          intro d₁ d₂ hd₁ hd₂ hfeq
          obtain ⟨hu1_H, hu1_ord⟩ := hrep hd₁; obtain ⟨hu2_H, hu2_ord⟩ := hrep hd₂
          have hNH : nRel H ⟨(rep d₁).1, hu1_H⟩ ⟨(rep d₂).1, hu2_H⟩ := by
            rw [nRel_def]; ext z; simp only [← Subtype.val_injective.mem_set_image,
              closedNeighborSet_powerGraph_subgroup]
            simp [show z.1 ∈ (Group.powerGraph G).closedNeighborSet (rep d₁).1 ↔
              z.1 ∈ (Group.powerGraph G).closedNeighborSet (rep d₂).1 by
                rw [Quotient.exact hfeq]]
          have hdiam := diamondRel_iff_zpowers_eq.mp
            (nRel_implies_diamondRel_of_isCyclic_of_not_isPrimePow (hH_card ▸ hpp)
              (fun h ↦ (rep d₁).2 (congrArg Subtype.val h))
              (fun h ↦ (rep d₂).2 (congrArg Subtype.val h)) hNH)
          simpa [Subgroup.orderOf_coe, hu1_ord, hu2_ord] using
            show orderOf (⟨(rep d₁).1, hu1_H⟩ : H) = orderOf (⟨(rep d₂).1, hu2_H⟩ : H) by
              rw [← Nat.card_zpowers, ← Nat.card_zpowers, hdiam]
        have hW_ch : W.IsChain (properNQuotientGraph G).Adj := by
          rw [List.isChain_map]
          refine isChain_imp_of_mem (isChain_and_ne_of_nodup hL_nd.of_cons hL_ch.tail)
            fun d₁ d₂ hd₁ hd₂ ⟨hne_d, hdvd⟩ ↦ ?_
          obtain ⟨hu1_H, hu1_ord⟩ := hrep hd₁; obtain ⟨hu2_H, hu2_ord⟩ := hrep hd₂
          have hadj_H := powerGraph_adj_of_orderOf_dvd_of_isCyclic (G := H)
            (u := ⟨(rep d₁).1, hu1_H⟩) (v := ⟨(rep d₂).1, hu2_H⟩)
            (fun h ↦ hne_d (by rw [← hu1_ord, congrArg (Subtype.val : H → G) h, hu2_ord]))
            (by simpa [Subgroup.orderOf_coe, hu1_ord, hu2_ord] using hdvd)
          rw [← powerGraph_induce_subgroup G H, SimpleGraph.induce_adj] at hadj_H
          exact SimpleGraph.quotientGraph_adj_iff.mpr
            ⟨fun h ↦ hne_d (hf_inj hd₁ hd₂ h), rep d₁, rep d₂, hadj_H, rfl, rfl⟩
        have hW_wt : Nat.card (Quotient.mk (nSubSetoid G) ⁻¹' {c : NQuot G | c ∈ W}) ≤
            maxPathWeight G := by
          have h := setWeight_le_maxPathWeight ⟨List.map_eq_nil_iff.not.mpr hL'_ne,
            (List.nodup_map_iff_inj_on hL_nd.of_cons).mpr fun _ hd₁ _ hd₂ ↦ hf_inj hd₁ hd₂, hW_ch⟩
          change setWeight (nSubSetoid G) {c : NQuot G | c ∈ W} ≤ maxPathWeight G at h
          rwa [setWeight_eq_natCard_preimage] at h
        have hsub_pre : Quotient.mk (nSubSetoid G) ⁻¹' XH ⊆
            Quotient.mk (nSubSetoid G) ⁻¹' {c : NQuot G | c ∈ W} := by
          rintro u ⟨v, hvH, hvu⟩
          have hv_in : orderOf v.1 ∈ L' := (List.mem_cons.mp ((hL_mem _).mpr
            ((Subgroup.orderOf_coe (⟨v.1, hvH⟩ : H)).symm ▸ hH_card ▸
              orderOf_dvd_natCard _))).resolve_left fun h1 ↦ v.2 (orderOf_eq_one_iff.mp h1)
          obtain ⟨hrH, hr_ord⟩ := hrep hv_in
          have hord_sub : orderOf (⟨v.1, hvH⟩ : H) =
              orderOf (⟨(rep (orderOf v.1)).1, hrH⟩ : H) := by
            simpa [Subgroup.orderOf_coe] using hr_ord.symm
          have hzp : ∀ {a b : H}, orderOf a = orderOf b → a.1 ∈ Subgroup.zpowers b.1 :=
            fun {a b} heq ↦ by
              obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp
                (zpowers_le_of_orderOf_dvd_of_isCyclic heq.dvd (Subgroup.mem_zpowers a))
              exact Subgroup.mem_zpowers_iff.mpr ⟨m, by simpa using congrArg Subtype.val hm⟩
          have hdiam_G : diamondRel G v.1 (rep (orderOf v.1)).1 :=
            diamondRel_iff_zpowers_eq.mpr (le_antisymm (Subgroup.zpowers_le.mpr (hzp hord_sub))
              (Subgroup.zpowers_le.mpr (hzp hord_sub.symm)))
          change Quotient.mk (nSubSetoid G) u ∈ {c : NQuot G | c ∈ W}
          rw [hvu.symm.trans (Quotient.sound (s := nSubSetoid G) (diamondRel_le_nRel hdiam_G))]
          exact List.mem_map.mpr ⟨orderOf v.1, hv_in, rfl⟩
        have hcard_le : Nat.card (Quotient.mk (nSubSetoid G) ⁻¹' XH) ≤
            Nat.card (Quotient.mk (nSubSetoid G) ⁻¹' {c : NQuot G | c ∈ W}) := by
          rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq]
          exact Set.ncard_le_ncard hsub_pre (Set.toFinite _)
        omega

/-- **Remark (Ch 6, after `\label{Weigth-length}`)**: in any finite group `G`,
`Monoid.maxOrder G ≤ (maxPathWeight G + 1 : ℕ∞)`. -/
theorem maxOrder_le_maxWeight_add_one (G : Type*) [Group G] [Finite G] :
    Monoid.maxOrder G ≤ (maxPathWeight G + 1 : ℕ∞) := by
  obtain ⟨x, hx⟩ := finite_exists_orderOf_eq_monoid_maxOrder G
  rw [← hx]
  exact_mod_cast orderOf_le_maxPathWeight_add_one x

private noncomputable def nClassList {G : Type*} [Group G] [Finite G] (c : NQuot G) : List G := by
  classical
  exact (Set.toFinite {g : G | ∃ h : g ≠ 1, Quotient.mk (nSubSetoid G) ⟨g, h⟩ = c}).toFinset.toList

private lemma mem_nClassList {G : Type*} [Group G] [Finite G] {c : NQuot G} {x : G} :
    x ∈ nClassList c ↔ ∃ h : x ≠ 1, Quotient.mk (nSubSetoid G) ⟨x, h⟩ = c := by
  classical simp only [nClassList, Finset.mem_toList, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]

private lemma nClassList_nodup {G : Type*} [Group G] [Finite G] (c : NQuot G) :
    (nClassList c).Nodup := by classical exact Finset.nodup_toList _

private lemma nClassList_length {G : Type*} [Group G] [Finite G] (c : NQuot G) :
    (nClassList c).length = weightFun (nSubSetoid G) c := by
  have hmem : ∀ x, x ∈ nClassList c ↔
      x ∈ {g : G | ∃ h : g ≠ 1, Quotient.mk (nSubSetoid G) ⟨g, h⟩ = c} :=
    fun _ ↦ mem_nClassList
  rw [list_length_eq_natCard_set (nClassList_nodup c) hmem, weightFun]
  exact Nat.card_congr ⟨fun ⟨g, hg⟩ ↦ ⟨⟨g, hg.1⟩, hg.2⟩, fun ⟨u, hu⟩ ↦ ⟨u.1, u.2, hu⟩,
    fun _ ↦ rfl, fun _ ↦ rfl⟩

private lemma nClassList_ne_nil {G : Type*} [Group G] [Finite G] (c : NQuot G) :
    nClassList c ≠ [] :=
  List.ne_nil_of_length_pos (by rw [nClassList_length]; exact weightFun_pos _ c)

private lemma nClassList_isChain {G : Type*} [Group G] [Finite G] (c : NQuot G) :
    (nClassList c).IsChain (Group.powerGraph G).Adj :=
  ((nClassList_nodup c).imp_of_mem fun {_ _} ha hb hne ↦
    adj_of_nRel (Quotient.exact ((mem_nClassList.mp ha).2.trans (mem_nClassList.mp hb).2.symm))
      hne).isChain

private lemma flatMap_nClassList_nodup {G : Type*} [Group G] [Finite G] {W : List (NQuot G)}
    (hW : W.Nodup) : (W.flatMap nClassList).Nodup :=
  List.nodup_flatMap.mpr ⟨fun _ _ ↦ nClassList_nodup _, hW.imp_of_mem fun _ _ hne _ hg₁ hg₂ ↦
    hne ((mem_nClassList.mp hg₁).2.symm.trans (mem_nClassList.mp hg₂).2)⟩

private lemma flatMap_nClassList_length {G : Type*} [Group G] [Finite G] {W : List (NQuot G)}
    (hW : W.Nodup) : (W.flatMap nClassList).length = setWeight (nSubSetoid G) {c | c ∈ W} := by
  rw [setWeight_eq_sum_map _ hW, List.length_flatMap]
  congr 1; exact List.map_congr_left fun c _ ↦ nClassList_length c

private lemma flatMap_nClassList_isChain {G : Type*} [Group G] [Finite G] {W : List (NQuot G)}
    (hW : W.IsChain (properNQuotientGraph G).Adj) :
    (W.flatMap nClassList).IsChain (Group.powerGraph G).Adj :=
  isChain_flatMap_of_isChain (fun c _ ↦ ⟨nClassList_ne_nil c, nClassList_isChain c⟩)
    (hW.imp fun _ _ hadj _ hx _ hy ↦ properPowerGraph_adj_of_quotient_adj hadj
      (mem_nClassList.mp (List.mem_of_getLast? hx)).2
      (mem_nClassList.mp (List.mem_of_head? hy)).2)

private lemma isSimpleCycle_one_cons {G : Type*} [Group G] {P : List G}
    (hP_len : 2 ≤ P.length) (h1 : (1 : G) ∉ P) (hP_nd : P.Nodup)
    (hP_ch : P.IsChain (Group.powerGraph G).Adj) :
    IsSimpleCycle (Group.powerGraph G) (1 :: P) := by
  rcases P with _ | ⟨x, t⟩
  · simp at hP_len
  · refine ⟨List.cons_ne_nil _ _, List.nodup_cons.mpr ⟨h1, hP_nd⟩, by simp at hP_len ⊢; omega,
      List.isChain_cons_cons.mpr ⟨Group.powerGraph_adj_one_left.mpr fun h ↦ h1 (by simp [h]),
        hP_ch⟩, ?_⟩
    rw [List.getLast_cons (List.cons_ne_nil x t), List.head_cons]
    exact Group.powerGraph_adj_one_right.mpr fun h ↦ h1 (h ▸ List.getLast_mem _)

private lemma maxPathWeight_eq_zero_of_subsingleton {G : Type*} [Group G] [Finite G]
    (hsub : Subsingleton G) : maxPathWeight G = 0 := by
  refine sSup_empty_of_forall_notMem ?_
  rintro _ ⟨W, ⟨hne, _⟩, _⟩; rcases W with _ | ⟨c, _⟩
  · exact hne rfl
  · obtain ⟨u, _⟩ := Quotient.exists_rep c; exact u.2 (Subsingleton.elim u.1 1)

private lemma natCard_ne_eq_sub_one {α : Type*} (a : α) :
    Nat.card {x : α // x ≠ a} = Nat.card α - 1 := by
  rw [Nat.card_congr (⟨fun x ↦ ⟨x.1, Set.mem_univ _, x.2⟩, fun x ↦ ⟨x.1, x.2.2⟩,
    fun _ ↦ rfl, fun _ ↦ rfl⟩ : {x : α // x ≠ a} ≃ ↥((Set.univ : Set α) \ {a})),
    Nat.card_coe_set_eq, Set.ncard_sdiff_singleton_of_mem (Set.mem_univ a), Set.ncard_univ]

private lemma mem_getLast?_flatMap_nClassList {G : Type*} [Group G] [Finite G] :
    ∀ {L : List (NQuot G)} {u : G}, u ∈ (L.flatMap nClassList).getLast? →
      ∃ d ∈ L.getLast?, ∃ hu : u ≠ 1, Quotient.mk (nSubSetoid G) ⟨u, hu⟩ = d
  | [], _, h => by simp at h
  | d₁ :: [], _, h => by
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at h
    exact ⟨d₁, by simp, mem_nClassList.mp (List.mem_of_getLast? h)⟩
  | _ :: a :: s, _, h => by
    have hne : ((a :: s).flatMap nClassList) ≠ [] := by
      rw [List.flatMap_cons]; exact List.append_ne_nil_of_left_ne_nil (nClassList_ne_nil a) _
    rw [List.flatMap_cons, List.getLast?_append_of_ne_nil _ hne] at h
    obtain ⟨d, hd, hu⟩ := mem_getLast?_flatMap_nClassList h
    exact ⟨d, by rwa [List.getLast?_cons_of_ne_nil (List.cons_ne_nil a s)], hu⟩

private lemma mem_head?_flatMap_nClassList {G : Type*} [Group G] [Finite G] :
    ∀ {L : List (NQuot G)} {v : G}, v ∈ (L.flatMap nClassList).head? →
      ∃ d ∈ L.head?, ∃ hv : v ≠ 1, Quotient.mk (nSubSetoid G) ⟨v, hv⟩ = d
  | [], _, h => by simp at h
  | d :: _, _, h => by
    rw [List.flatMap_cons, List.head?_append_of_ne_nil _ (nClassList_ne_nil d)] at h
    exact ⟨d, rfl, mem_nClassList.mp (List.mem_of_head? h)⟩

/-- **Proposition (`\label{Weigth-length}`, repaired, weight form)**: if `2 ≤ maxPathWeight G`,
then `maxPathWeight G + 1 ≤ maxCycleLength (Group.powerGraph G)`. -/
theorem maxCycleLength_ge_maxWeight_add_one_of_two_le {G : Type*} [Group G] [Finite G]
    (h2 : 2 ≤ maxPathWeight G) :
    maxPathWeight G + 1 ≤ maxCycleLength (Group.powerGraph G) := by
  have hnt : Nontrivial G := by
    by_contra hnot; rw [not_nontrivial_iff_subsingleton] at hnot
    have := maxPathWeight_eq_zero_of_subsingleton hnot; omega
  obtain ⟨W, hW, hW_wt⟩ := exists_isSimplePath_weight_eq_maxPathWeight G
  let P := W.flatMap nClassList
  have hP_len : P.length = maxPathWeight G := (flatMap_nClassList_length hW.2.1).trans hW_wt
  have h1 : (1 : G) ∉ P := fun h ↦ by
    obtain ⟨_, _, hm⟩ := List.mem_flatMap.mp h; exact (mem_nClassList.mp hm).1 rfl
  simpa [P, hP_len] using isSimpleCycle_length_le_maxCycleLength
    (isSimpleCycle_one_cons (hP_len ▸ h2) h1 (flatMap_nClassList_nodup hW.2.1)
      (flatMap_nClassList_isChain hW.2.2))

/-- **Proposition (`\label{Weigth-length}`, repaired, element-order form)**: if `G` has an
element of order at least `3`, then `maxPathWeight G + 1 ≤ maxCycleLength (Group.powerGraph G)`. -/
theorem maxCycleLength_ge_maxWeight_add_one_repaired {G : Type*} [Group G] [Finite G]
    (h3 : ∃ x : G, 3 ≤ orderOf x) :
    maxPathWeight G + 1 ≤ maxCycleLength (Group.powerGraph G) := by
  obtain ⟨x, hx⟩ := h3; have := orderOf_le_maxPathWeight_add_one x
  exact maxCycleLength_ge_maxWeight_add_one_of_two_le (by omega)

/-- **Proposition (`\label{Weigth-length}`, equality condition)**: if
`maxCycleLength (Group.powerGraph G) = maxPathWeight G + 1` and `W` is a maximum-weight simple
path in `properNQuotientGraph G`, then no vertex `c ∈ W` with `2 ≤ weightFun _ c` is adjacent in
`properNQuotientGraph G` to any vertex `y ∉ W` (yielding the thesis statement for interior
vertices and `2 ≤ weightFun _ y` as a direct specialization). -/
theorem maxCycleLength_eq_maxWeight_add_one_no_adj_outside {G : Type*} [Group G] [Finite G]
    (heq : maxCycleLength (Group.powerGraph G) = maxPathWeight G + 1)
    {W : List (Quotient (Setoid.comap (Subtype.val : {g : G // g ≠ 1} → G) (nSetoid G)))}
    (hW : IsSimplePath (properNQuotientGraph G) W)
    (hW_wt : setWeight (Setoid.comap Subtype.val (nSetoid G)) {c | c ∈ W} = maxPathWeight G)
    {c y : Quotient (Setoid.comap (Subtype.val : {g : G // g ≠ 1} → G) (nSetoid G))}
    (hcW : c ∈ W) (hc_wt : 2 ≤ weightFun (Setoid.comap Subtype.val (nSetoid G)) c)
    (hyW : y ∉ W) (hcy : (properNQuotientGraph G).Adj c y) : False := by
  obtain ⟨A, B, rfl⟩ := List.append_of_mem hcW
  have hLc_len : 2 ≤ (nClassList c).length := by rw [nClassList_length]; exact hc_wt
  rcases hLc_eq : nClassList c with _ | ⟨x₁, _ | ⟨x₂, rest⟩⟩
  · simp [hLc_eq] at hLc_len
  · simp [hLc_eq] at hLc_len
  · let Ly := nClassList y; let PA := A.flatMap nClassList; let PB := B.flatMap nClassList
    let M : List G := x₁ :: (Ly ++ x₂ :: rest); let P : List G := PA ++ M ++ PB
    have hperm : P.Perm ((A ++ c :: B).flatMap nClassList ++ Ly) := by
      rw [List.flatMap_append, List.flatMap_cons, hLc_eq]
      refine ((((List.Perm.refl PA).append (List.Perm.cons x₁
        (List.perm_append_comm (l₁ := Ly) (l₂ := x₂ :: rest)))).append (.refl PB)).trans ?_)
      simpa [List.append_assoc] using (List.Perm.refl (PA ++ (x₁ :: x₂ :: rest))).append
        (List.perm_append_comm (l₁ := Ly) (l₂ := PB))
    have hABy_nd : (A ++ c :: B ++ [y]).Nodup := List.nodup_append.mpr ⟨hW.2.1,
      List.nodup_singleton y, fun _ ha _ hb h ↦ hyW ((h.trans (List.mem_singleton.mp hb)) ▸ ha)⟩
    have hP_nd : P.Nodup := hperm.nodup_iff.mpr (by
      simpa [List.flatMap_append] using flatMap_nClassList_nodup hABy_nd)
    have h1 : (1 : G) ∉ P := fun h ↦ by
      rcases List.mem_append.mp (hperm.mem_iff.mp h) with hw | hy
      · obtain ⟨_, _, hm⟩ := List.mem_flatMap.mp hw; exact (mem_nClassList.mp hm).1 rfl
      · exact (mem_nClassList.mp hy).1 rfl
    have hP_len : P.length = maxPathWeight G + weightFun (nSubSetoid G) y := by
      rw [hperm.length_eq, List.length_append, flatMap_nClassList_length hW.2.1, hW_wt,
        nClassList_length]
    have hx₁ : x₁ ∈ nClassList c := by simp [hLc_eq]
    have hx₂ : x₂ ∈ nClassList c := by simp [hLc_eq]
    have hW_split := List.isChain_append.mp hW.2.2
    have hcB_split := List.isChain_cons.mp hW_split.2.1
    have hM_ch : M.IsChain (Group.powerGraph G).Adj := by
      refine List.isChain_cons.mpr ⟨fun v hv ↦ ?_, List.isChain_append.mpr ⟨nClassList_isChain y,
        (hLc_eq ▸ nClassList_isChain c).of_cons, fun u hu v hv ↦ ?_⟩⟩
      · rw [List.head?_append_of_ne_nil _ (nClassList_ne_nil y)] at hv
        exact properPowerGraph_adj_of_quotient_adj hcy (mem_nClassList.mp hx₁).2
          (mem_nClassList.mp (List.mem_of_head? hv)).2
      · rw [← (by simpa using hv : x₂ = v)]
        exact (properPowerGraph_adj_of_quotient_adj hcy (mem_nClassList.mp hx₂).2
          (mem_nClassList.mp (List.mem_of_getLast? hu)).2).symm
    have hPAM_ch : (PA ++ M).IsChain (Group.powerGraph G).Adj :=
      List.isChain_append.mpr ⟨flatMap_nClassList_isChain hW_split.1, hM_ch, fun _ hu v hv ↦ by
        obtain ⟨d, hd, _, hqd⟩ := mem_getLast?_flatMap_nClassList hu
        rw [← (by simpa [M] using hv : x₁ = v)]
        exact properPowerGraph_adj_of_quotient_adj (hW_split.2.2 d hd c rfl) hqd
          (mem_nClassList.mp hx₁).2⟩
    have hP_ch : P.IsChain (Group.powerGraph G).Adj :=
      List.isChain_append.mpr ⟨hPAM_ch, flatMap_nClassList_isChain hcB_split.2, fun u hu _ hv ↦ by
        have htail_ne : (Ly ++ x₂ :: rest) ≠ [] :=
          List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
        have hM_last : M.getLast? = (x₂ :: rest).getLast? := by
          rw [show M = x₁ :: (Ly ++ x₂ :: rest) from rfl,
            List.getLast?_cons_of_ne_nil htail_ne,
            List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
        rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), hM_last] at hu
        have hu_c : u ∈ nClassList c := by
          rw [hLc_eq]; exact List.mem_cons_of_mem x₁ (List.mem_of_getLast? hu)
        obtain ⟨d, hd, _, hqd⟩ := mem_head?_flatMap_nClassList hv
        exact properPowerGraph_adj_of_quotient_adj (hcB_split.1 d hd)
          (mem_nClassList.mp hu_c).2 hqd⟩
    have hP2 : 2 ≤ P.length := by
      rw [hperm.length_eq, List.length_append, List.flatMap_append, List.flatMap_cons,
        List.length_append, List.length_append, hLc_eq]
      simp; omega
    have hle := isSimpleCycle_length_le_maxCycleLength (isSimpleCycle_one_cons hP2 h1 hP_nd hP_ch)
    have hpos : 0 < weightFun (nSubSetoid G) y := weightFun_pos _ y
    simp only [List.length_cons, hP_len] at hle; omega

end WeightBound

/-! ### 4. Cyclic, Dihedral, and Exponent-2 (`DihedralGroup 2`) Computations -/

section ConcreteGroups

/-- Universal upper bound `maxPathWeight G ≤ Nat.card G - 1` for any finite group `G`. -/
theorem maxPathWeight_le_card_sub_one (G : Type*) [Group G] [Finite G] :
    maxPathWeight G ≤ Nat.card G - 1 := by
  by_cases hnt : Nontrivial G
  · obtain ⟨W, _, hW_wt⟩ := exists_isSimplePath_weight_eq_maxPathWeight G
    rw [← hW_wt, setWeight_eq_natCard_preimage]
    exact (Nat.card_le_card_of_injective
      (fun u : Quotient.mk (nSubSetoid G) ⁻¹' {c | c ∈ W} ↦ u.1)
      fun _ _ h ↦ Subtype.ext h).trans (natCard_ne_eq_sub_one (1 : G)).le
  · rw [not_nontrivial_iff_subsingleton] at hnt
    rw [maxPathWeight_eq_zero_of_subsingleton hnt]; exact Nat.zero_le _

/-- In a nontrivial finite group of exponent dividing `2`, `maxPathWeight G = 1`. -/
theorem maxPathWeight_eq_one_of_orderOf_le_two {G : Type*} [Group G] [Finite G] [Nontrivial G]
    (h2 : ∀ x : G, orderOf x ≤ 2) : maxPathWeight G = 1 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨W, hW, hW_wt⟩ := exists_isSimplePath_weight_eq_maxPathWeight G
    rcases W with _ | ⟨c, _ | ⟨c₂, t⟩⟩
    · exact (hW.1 rfl).elim
    · rw [← hW_wt, setWeight_eq_sum_map _ hW.2.1, List.map_singleton, List.sum_singleton, weightFun]
      exact Finite.card_le_one_iff_subsingleton.mpr ⟨fun ⟨u, hu⟩ ⟨v, hv⟩ ↦
        Subtype.ext (Subtype.ext (by_contra fun hne ↦
          (eq_one_or_eq_one_of_powerGraph_adj_of_orderOf_le_two h2
            (adj_of_nRel (Quotient.exact (hu.trans hv.symm)) hne)).elim u.2 v.2))⟩
    · obtain ⟨u, rfl⟩ := Quotient.exists_rep c; obtain ⟨v, rfl⟩ := Quotient.exists_rep c₂
      exact (eq_one_or_eq_one_of_powerGraph_adj_of_orderOf_le_two h2
        (properPowerGraph_adj_of_quotient_adj
          (List.isChain_cons_cons.mp hW.2.2).1 rfl rfl)).elim (fun h ↦ (u.2 h).elim)
        fun h ↦ (v.2 h).elim
  · obtain ⟨x, hx⟩ := exists_ne (1 : G)
    have hx2 : orderOf x = 2 := le_antisymm (h2 x)
      (by have := orderOf_pos x; by_contra hlt; exact hx (orderOf_eq_one_iff.mp (by omega)))
    have := orderOf_le_maxPathWeight_add_one x; omega

/-- `2 ≤ maxPathWeight G` holds if and only if `G` contains an element of order at least `3`. -/
theorem two_le_maxPathWeight_iff {G : Type*} [Group G] [Finite G] :
    2 ≤ maxPathWeight G ↔ ∃ x : G, 3 ≤ orderOf x := by
  refine ⟨fun h2 ↦ ?_, fun ⟨x, hx⟩ ↦ by have := orderOf_le_maxPathWeight_add_one x; omega⟩
  by_contra hno; push Not at hno
  by_cases hnt : Nontrivial G
  · have := maxPathWeight_eq_one_of_orderOf_le_two (fun x ↦ Nat.lt_succ_iff.mp (hno x)); omega
  · have := maxPathWeight_le_card_sub_one G
    rw [not_nontrivial_iff_subsingleton] at hnt; rw [Nat.card_unique] at this; omega

/-- **Chapter 6 Example (`C_n`)**: for any finite cyclic group `G` of order `≥ 3`,
`maxCycleLength (Group.powerGraph G) = Nat.card G`. -/
theorem cyclic_maxCycleLength_eq {G : Type*} [Group G] [Finite G] [IsCyclic G]
    (hcard : 3 ≤ Nat.card G) : maxCycleLength (Group.powerGraph G) = Nat.card G := by
  obtain ⟨C, hC, hC_all⟩ := cyclic_powerGraph_has_hamiltonianCycle hcard
  refine le_antisymm ?_
    ((list_length_eq_natCard hC.2.1 hC_all) ▸ isSimpleCycle_length_le_maxCycleLength hC)
  obtain ⟨C', hC', hlen'⟩ := exists_isSimpleCycle_length_eq_maxCycleLength ⟨C, hC⟩
  classical
  let _ : Fintype G := Fintype.ofFinite G
  rw [← hlen', Nat.card_eq_fintype_card]; exact hC'.2.1.length_le_card

/-- **Chapter 6 Example (`C_n`)**: for any finite cyclic group `G`,
`maxPathWeight G = Nat.card G - 1`. -/
theorem cyclic_maxPathWeight_eq {G : Type*} [Group G] [Finite G] [IsCyclic G] :
    maxPathWeight G = Nat.card G - 1 := by
  refine le_antisymm (maxPathWeight_le_card_sub_one G) ?_
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  have hord : orderOf g = Nat.card G := by
    rw [← Nat.card_zpowers, show Subgroup.zpowers g = ⊤ from top_le_iff.mp fun x _ ↦ hg x]
    exact Nat.card_congr ⟨fun x ↦ x.1, fun x ↦ ⟨x, trivial⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have := orderOf_le_maxPathWeight_add_one g; omega

/-- Every reflection `DihedralGroup.sr i` is adjacent only to `1` in `Group.powerGraph`. -/
theorem dihedral_sr_powerGraph_adj_eq_one {n : ℕ} {i : ZMod n} {y : DihedralGroup n}
    (hadj : (Group.powerGraph (DihedralGroup n)).Adj (DihedralGroup.sr i) y) : y = 1 := by
  rcases hadj.2 with h | h
  · rcases y with j | j
    · obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp h
      simp only [DihedralGroup.r_zpow] at hk; exact absurd hk (by simp)
    · rcases mem_zpowers_eq_one_or_self_of_orderOf_eq_two (DihedralGroup.orderOf_sr j) h with
          heq | heq
      · exact absurd heq (by simp [← DihedralGroup.r_zero])
      · exact (hadj.1 heq).elim
  · exact
      (mem_zpowers_eq_one_or_self_of_orderOf_eq_two (DihedralGroup.orderOf_sr i) h).resolve_right
        hadj.1.symm

/-- For `3 ≤ n`, `Monoid.maxOrder (DihedralGroup n) = n`. -/
theorem dihedral_maxOrder_eq {n : ℕ} [NeZero n] (hn : 3 ≤ n) :
    Monoid.maxOrder (DihedralGroup n) = n := by
  refine le_antisymm ?_ ?_
  · obtain ⟨x, hx⟩ := finite_exists_orderOf_eq_monoid_maxOrder (DihedralGroup n)
    rw [← hx, Nat.cast_le]
    rcases x with i | i
    · rw [DihedralGroup.orderOf_r]; exact Nat.div_le_self n _
    · rw [DihedralGroup.orderOf_sr]; omega
  · simpa only [DihedralGroup.orderOf_r_one] using
      finite_orderOf_le_monoid_maxOrder (DihedralGroup.r 1 : DihedralGroup n)

/-- **Chapter 6 Example (`D_n`)**: for `3 ≤ n`,
`maxCycleLength (Group.powerGraph (DihedralGroup n)) = n`. -/
theorem dihedral_maxCycleLength_eq {n : ℕ} [NeZero n] (hn : 3 ≤ n) :
    maxCycleLength (Group.powerGraph (DihedralGroup n)) = n := by
  obtain ⟨C₀, hC₀, hC₀_len⟩ := exists_isSimpleCycle_of_three_le_orderOf
    (x := (DihedralGroup.r 1 : DihedralGroup n)) (by simpa [DihedralGroup.orderOf_r_one] using hn)
  refine le_antisymm ?_ (by
    have hle := isSimpleCycle_length_le_maxCycleLength hC₀
    rwa [hC₀_len, DihedralGroup.orderOf_r_one] at hle)
  obtain ⟨C, hC, hlen⟩ := exists_isSimpleCycle_length_eq_maxCycleLength ⟨C₀, hC₀⟩
  classical
  have hsub : C.toFinset ⊆ Finset.univ.image (DihedralGroup.r : ZMod n → DihedralGroup n) := by
    intro v hv; rcases v with i | i
    · exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
    · obtain ⟨u, w, huw, hvu, hvw⟩ := hC.two_distinct_neighbors (List.mem_toFinset.mp hv)
      exact (huw ((dihedral_sr_powerGraph_adj_eq_one hvu).trans
        (dihedral_sr_powerGraph_adj_eq_one hvw).symm)).elim
  rw [← hlen, ← List.toFinset_card_of_nodup hC.2.1]
  exact (Finset.card_le_card hsub).trans ((Finset.card_image_le).trans (by simp [ZMod.card]))

/-- **Chapter 6 Example (`D_n`)**: for `3 ≤ n`, `maxPathWeight (DihedralGroup n) = n - 1`. -/
theorem dihedral_maxPathWeight_eq {n : ℕ} [NeZero n] (hn : 3 ≤ n) :
    maxPathWeight (DihedralGroup n) = n - 1 := by
  refine le_antisymm ?_ (by
    have := orderOf_le_maxPathWeight_add_one (DihedralGroup.r 1 : DihedralGroup n)
    rw [DihedralGroup.orderOf_r_one] at this; omega)
  obtain ⟨W, hW, hW_wt⟩ := exists_isSimplePath_weight_eq_maxPathWeight (DihedralGroup n)
  by_cases hsr : ∃ c ∈ W, ∃ (u : {g : DihedralGroup n // g ≠ 1}) (i : ZMod n),
      Quotient.mk (nSubSetoid (DihedralGroup n)) u = c ∧ u.1 = DihedralGroup.sr i
  · obtain ⟨c, hcW, u, i, rfl, hui⟩ := hsr
    have hno_adj : ∀ c', ¬ (properNQuotientGraph (DihedralGroup n)).Adj
        (Quotient.mk (nSubSetoid (DihedralGroup n)) u) c' := fun c' hadj ↦ by
      obtain ⟨v, rfl⟩ := Quotient.exists_rep c'
      exact v.2 (dihedral_sr_powerGraph_adj_eq_one
        (hui ▸ properPowerGraph_adj_of_quotient_adj hadj rfl rfl))
    have hW_sing : W = [Quotient.mk (nSubSetoid (DihedralGroup n)) u] := by
      obtain ⟨A, B, hW_eq⟩ := List.append_of_mem hcW
      rcases A with _ | ⟨a, t⟩
      · rcases B with _ | ⟨b, _⟩
        · simpa using hW_eq
        · exact (hno_adj b (by
            rw [hW_eq, List.nil_append] at hW; exact (List.isChain_cons_cons.mp hW.2.2).1)).elim
      · let d := (a :: t).getLast (List.cons_ne_nil a t)
        have hd : d ∈ (a :: t).getLast? := by simp [d, List.getLast?_eq_some_getLast]
        have hadj : (properNQuotientGraph (DihedralGroup n)).Adj d
            (Quotient.mk (nSubSetoid (DihedralGroup n)) u) := by
          rw [hW_eq] at hW; exact (List.isChain_append.mp hW.2.2).2.2 d hd _ rfl
        exact (hno_adj d hadj.symm).elim
    have hcard1 : weightFun (Setoid.comap Subtype.val (nSetoid (DihedralGroup n)))
        (Quotient.mk (nSubSetoid (DihedralGroup n)) u) ≤ 1 := by
      rw [weightFun]
      refine Finite.card_le_one_iff_subsingleton.mpr ⟨fun ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ ↦
        Subtype.ext (Subtype.ext ?_)⟩
      have hfix : ∀ v : {g : DihedralGroup n // g ≠ 1},
          Quotient.mk (nSubSetoid (DihedralGroup n)) v =
          Quotient.mk (nSubSetoid (DihedralGroup n)) u → v.1 = u.1 := fun v hv ↦ by_contra fun hne ↦
        v.2 (dihedral_sr_powerGraph_adj_eq_one (hui ▸ (adj_of_nRel (Quotient.exact hv) hne).symm))
      exact (hfix v₁ hv₁).trans (hfix v₂ hv₂).symm
    rw [← hW_wt, hW_sing, setWeight_eq_sum_map _ (List.nodup_singleton _), List.map_singleton,
      List.sum_singleton]; omega
  · push Not at hsr
    rw [← hW_wt, setWeight_eq_natCard_preimage]
    let rot : DihedralGroup n → ZMod n := fun | .r j => j | .sr _ => 0
    let f : Quotient.mk (nSubSetoid (DihedralGroup n)) ⁻¹' {c | c ∈ W} →
        {j : ZMod n // j ≠ 0} := fun ⟨v, hv⟩ ↦ ⟨rot v.1, fun h0 ↦ by
      rcases hveq : v.1 with j | i
      · exact v.2 (by rw [hveq, show j = 0 by simpa [rot, hveq] using h0, DihedralGroup.r_zero])
      · exact hsr (Quotient.mk _ v) hv v i rfl hveq⟩
    have hf_inj : Function.Injective f := fun ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ heq ↦ by
      rcases hv1eq : v₁.1 with j₁ | i₁
      · rcases hv2eq : v₂.1 with j₂ | i₂
        · have hj : j₁ = j₂ := by
            have := congrArg Subtype.val heq; simpa [f, rot, hv1eq, hv2eq] using this
          exact Subtype.ext (Subtype.ext (by rw [hv1eq, hv2eq, hj]))
        · exact (hsr (Quotient.mk _ v₂) hv₂ v₂ i₂ rfl hv2eq).elim
      · exact (hsr (Quotient.mk _ v₁) hv₁ v₁ i₁ rfl hv1eq).elim
    have hcard_target : Nat.card {j : ZMod n // j ≠ 0} = n - 1 := by
      rw [natCard_ne_eq_sub_one (0 : ZMod n), Nat.card_zmod]
    exact hcard_target ▸ Nat.card_le_card_of_injective f hf_inj

/-- **Counterexample witness for `\label{orderBound}` and `\label{Weigth-length}`**:
`DihedralGroup 2 ≅ C_2 × C_2` has order `4 ≥ 3`, exponent `2` (`Monoid.maxOrder = 2`),
acyclic power graph (`maxCycleLength = 0`), and `maxPathWeight = 1`. -/
theorem dihedralTwo_no_cycle :
    Nat.card (DihedralGroup 2) = 4 ∧ (∀ x : DihedralGroup 2, orderOf x ≤ 2) ∧
    (¬ ∃ C : List (DihedralGroup 2), IsSimpleCycle (Group.powerGraph (DihedralGroup 2)) C) ∧
    maxCycleLength (Group.powerGraph (DihedralGroup 2)) = 0 ∧
    maxPathWeight (DihedralGroup 2) = 1 := by
  have h2 : ∀ x : DihedralGroup 2, orderOf x ≤ 2 := fun x ↦
    Nat.le_of_dvd (by decide) (by simpa [DihedralGroup.exponent] using Monoid.order_dvd_exponent x)
  have hno := not_exists_isSimpleCycle_of_orderOf_le_two h2
  refine ⟨DihedralGroup.nat_card, h2, hno, ?_, maxPathWeight_eq_one_of_orderOf_le_two h2⟩
  refine sSup_empty_of_forall_notMem ?_
  rintro _ ⟨C, hC, _⟩; exact hno ⟨C, hC⟩

end ConcreteGroups

end Papers.arxiv_2208_13042
