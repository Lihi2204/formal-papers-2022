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

public import PaperLib.Combinatorics.Domination.Basic
public import Papers.arxiv_2208_13042.Basic

import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Three Equivalence Relations on Power Graphs

This module formalizes Chapter 2.2 of Pinzauti–Bubboloni,
*Power Graphs of Finite Groups* (`arXiv:2208.13042`, dated `2022-08-27`; version tag `vN`
unstated in staged `SOURCE_LICENSE.txt`):

1. **The `◇` relation**: `diamondRel` (`x = y` or bidirectional arcs in `directedPowerGraph G`),
   characterization `⟨x⟩ = ⟨y⟩` and cardinality `φ(o(x))`,
   singleton characterization, and the five-part structure lemma
   for arcs between `◇`-classes (`\label{lemmaClassiDiamond}` i–v).
2. **Closed neighborhoods and the `N` relation**: `SimpleGraph.closedNeighborSet` (from
   `PaperLib.Combinatorics.Domination.Basic`), `nRel`, preservation under
   graph isomorphisms (`\label{Niso}` i–iii), containment in centralizers, and refinement
   `\label{DiamondRefinementOfN}`.
3. **The same-order `∘` relation**: `sameOrderRel`, equivalence of adjacency/`◇`/`N` within a
   `∘`-class, coincidence of `∘`- and `◇`-partitions inside an
   `N`-class, and prime-power neighborhood containment.
-/

@[expose] public section

namespace Papers.arxiv_2208_13042

/-! ### 1. The `◇` Relation and Structure of `◇`-Classes -/

section DiamondRelation

variable {G : Type*} [Group G]

variable (G) in
/-- **Definition (Chapter 2.2)**: `diamondRel G x y` (`x ◇ y`) holds if `x = y` or `(x, y)` and
`(y, x)` are both arcs of `directedPowerGraph G`. -/
def diamondRel (x y : G) : Prop :=
  x = y ∨ ((directedPowerGraph G).Adj x y ∧ (directedPowerGraph G).Adj y x)

variable (G) in
/-- Definitional expansion of `diamondRel`. -/
lemma diamondRel_def (x y : G) :
    diamondRel G x y =
      (x = y ∨ ((directedPowerGraph G).Adj x y ∧ (directedPowerGraph G).Adj y x)) :=
  rfl

/-- **Lemma (`\label{OssDiamondRelation}`, characterization)**: `diamondRel G x y` holds if and
only if `Subgroup.zpowers x = Subgroup.zpowers y`. -/
theorem diamondRel_iff_zpowers_eq {x y : G} :
    diamondRel G x y ↔ Subgroup.zpowers x = Subgroup.zpowers y := by
  simp only [diamondRel, directedPowerGraph_adj]
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro (rfl | ⟨⟨_, hyx⟩, ⟨_, hxy⟩⟩)
    · rfl
    · exact le_antisymm (Subgroup.zpowers_le.mpr hxy) (Subgroup.zpowers_le.mpr hyx)
  · by_cases hxy : x = y
    · exact Or.inl hxy
    · right
      refine ⟨⟨hxy, h ▸ Subgroup.mem_zpowers y⟩,
        ⟨Ne.symm hxy, h.symm ▸ Subgroup.mem_zpowers x⟩⟩

/-- Reflexivity of `diamondRel`. -/
theorem diamondRel_refl (x : G) : diamondRel G x x := Or.inl rfl

/-- Symmetry of `diamondRel`. -/
theorem diamondRel_symm {x y : G} (h : diamondRel G x y) : diamondRel G y x := by
  rw [diamondRel_iff_zpowers_eq] at h ⊢; exact h.symm

/-- Transitivity of `diamondRel`. -/
theorem diamondRel_trans {x y z : G} (hxy : diamondRel G x y) (hyz : diamondRel G y z) :
    diamondRel G x z := by
  rw [diamondRel_iff_zpowers_eq] at hxy hyz ⊢; exact hxy.trans hyz

/-- Equivalence relation instance for `diamondRel`. -/
theorem diamondRel_equivalence : Equivalence (diamondRel G) :=
  ⟨diamondRel_refl, fun h ↦ diamondRel_symm h, fun h₁ h₂ ↦ diamondRel_trans h₁ h₂⟩

variable (G) in
/-- The `Setoid` on `G` induced by `diamondRel G`. -/
def diamondSetoid : Setoid G where
  r := diamondRel G
  iseqv := diamondRel_equivalence

/-- The `◇`-class `[x]_◇` as a subset of `G`. -/
def diamondClass (x : G) : Set G :=
  {y : G | diamondRel G x y}

/-- Definitional expansion of `diamondClass`. -/
lemma diamondClass_def (x : G) : diamondClass x = {y : G | diamondRel G x y} := rfl

/-- Membership characterization for `diamondClass`. -/
@[simp]
theorem mem_diamondClass_iff {x y : G} : y ∈ diamondClass x ↔ diamondRel G x y := Iff.rfl

/-- Equivalence-class equality in `Quotient (diamondSetoid G)` vs `diamondClass`. -/
theorem quotient_diamondSetoid_eq_iff {x y : G} :
    (⟦x⟧ : Quotient (diamondSetoid G)) = ⟦y⟧ ↔ diamondRel G x y :=
  Quotient.eq

/-- Every `◇`-class is contained in `Subgroup.zpowers y`. -/
theorem diamondClass_subset_zpowers {y : G} : diamondClass y ⊆ Subgroup.zpowers y := by
  intro x hx
  rw [mem_diamondClass_iff, diamondRel_iff_zpowers_eq] at hx
  exact hx ▸ Subgroup.mem_zpowers x

/-- **Chapter 2.2 Remark**: `[y]_◇ = ⟨y⟩` if and only if `y = 1`. -/
theorem diamondClass_eq_zpowers_iff {y : G} :
    diamondClass y = (Subgroup.zpowers y : Set G) ↔ y = 1 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have h1 : (1 : G) ∈ diamondClass y := h.symm ▸ one_mem (Subgroup.zpowers y)
    rw [mem_diamondClass_iff, diamondRel_iff_zpowers_eq, Subgroup.zpowers_one_eq_bot] at h1
    exact Subgroup.mem_bot.mp (h1 ▸ Subgroup.mem_zpowers y)
  · rintro rfl
    ext z
    simp only [mem_diamondClass_iff, diamondRel_iff_zpowers_eq, Subgroup.zpowers_one_eq_bot,
      SetLike.mem_coe, Subgroup.mem_bot]
    exact ⟨fun h ↦ Subgroup.mem_bot.mp (h ▸ Subgroup.mem_zpowers z),
      fun hz ↦ by rw [hz, Subgroup.zpowers_one_eq_bot]⟩

/-- **Lemma (`\label{OssDiamondRelation}`, cardinality)**: for any finite group `G` and `x : G`,
the cardinality of `[x]_◇` equals `Nat.totient (orderOf x)`. -/
theorem card_diamondClass_eq_totient [Finite G] (x : G) :
    Nat.card (diamondClass x) = Nat.totient (orderOf x) := by
  classical
  let H := Subgroup.zpowers x
  have hH_cyc : IsCyclic H := Subgroup.isCyclic_zpowers x
  let _ : Fintype H := Fintype.ofFinite H
  have hcardH : Fintype.card H = orderOf x := by
    rw [← Nat.card_eq_fintype_card, Nat.card_zpowers]
  let S : Set H := {u : H | orderOf u = Fintype.card H}
  have heq : Subtype.val '' S = diamondClass x := by
    ext y
    simp only [Set.mem_image, S, Set.mem_ofPred_eq, mem_diamondClass_iff,
      diamondRel_iff_zpowers_eq]
    refine ⟨?_, fun hy ↦ ?_⟩
    · rintro ⟨⟨w, hw⟩, hw_ord, rfl⟩
      have hw_top : Subgroup.zpowers (⟨w, hw⟩ : H) = ⊤ := by
        refine Subgroup.eq_top_of_card_eq _ ?_
        rw [Nat.card_zpowers, hw_ord, Nat.card_eq_fintype_card]
      ext z
      refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
      · have hz_in : (⟨z, hz⟩ : H) ∈ Subgroup.zpowers (⟨w, hw⟩ : H) :=
          hw_top ▸ Subgroup.mem_top _
        obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hz_in
        exact Subgroup.mem_zpowers_iff.mpr ⟨k, congrArg Subtype.val hk⟩
      · exact Subgroup.zpowers_le.mpr hw hz
    · have hyH : y ∈ H := by
        rw [show H = Subgroup.zpowers x from rfl, hy]
        exact Subgroup.mem_zpowers y
      refine ⟨⟨y, hyH⟩, ?_, rfl⟩
      rw [← Subgroup.orderOf_coe (⟨y, hyH⟩ : H), Subgroup.coe_mk, hcardH,
        ← Nat.card_zpowers x, hy, Nat.card_zpowers]
  have hcard_img : Nat.card (diamondClass x) = Nat.card S := by
    rw [← heq, Nat.card_image_of_injective Subtype.val_injective S]
  rw [hcard_img, Nat.card_eq_fintype_card, ← Set.toFinset_card]
  have hset : S.toFinset = Finset.univ.filter (fun u : H ↦ orderOf u = Fintype.card H) := by
    ext u; simp [S]
  rw [hset, IsCyclic.card_orderOf_eq_totient dvd_rfl, hcardH]

/-- **Corollary**: `Nat.card (diamondClass x) = 1` if and only if
`x = 1` or `x` is an involution (`orderOf x = 2`). -/
theorem card_diamondClass_eq_one_iff [Finite G] {x : G} :
    Nat.card (diamondClass x) = 1 ↔ x = 1 ∨ orderOf x = 2 := by
  rw [card_diamondClass_eq_totient, totient_eq_one_iff_one_or_two, orderOf_eq_one_iff]

/-- **Lemma (`\label{lemmaClassiDiamond}` i)**: the subdigraph of `directedPowerGraph G` induced by
a `◇`-class `[x]_◇` is a complete loopless digraph: any two distinct elements in `[x]_◇` dominate
each other. -/
theorem directedPowerGraph_diamondClass_complete {x y z : G}
    (hy : y ∈ diamondClass x) (hz : z ∈ diamondClass x) (hne : y ≠ z) :
    (directedPowerGraph G).Adj y z := by
  have hyz : diamondRel G y z := diamondRel_trans (diamondRel_symm hy) hz
  rw [diamondRel_iff_zpowers_eq] at hyz
  exact ⟨hne, hyz.symm ▸ Subgroup.mem_zpowers z⟩

/-- **Lemma (`\label{lemmaClassiDiamond}` ii)**: given two distinct `◇`-classes `X` and `Y`, if
there is at least one arc of `directedPowerGraph G` from `X` to `Y`, then every vertex of `X`
dominates every vertex of `Y` and no vertex of `Y` dominates any vertex of `X`. -/
theorem diamondClass_arcs_uniform {x₀ y₀ : G} (hneq : ¬ diamondRel G x₀ y₀)
    (harc : (directedPowerGraph G).Adj x₀ y₀) {x y : G}
    (hx : diamondRel G x₀ x) (hy : diamondRel G y₀ y) :
    (directedPowerGraph G).Adj x y ∧ ¬ (directedPowerGraph G).Adj y x := by
  have hxy_neq : x ≠ y := fun h ↦
    hneq (diamondRel_trans hx (diamondRel_trans (h ▸ diamondRel_refl y) (diamondRel_symm hy)))
  have hsub_x : Subgroup.zpowers x₀ = Subgroup.zpowers x := diamondRel_iff_zpowers_eq.mp hx
  have hsub_y : Subgroup.zpowers y₀ = Subgroup.zpowers y := diamondRel_iff_zpowers_eq.mp hy
  have hy_in_x : y ∈ Subgroup.zpowers x := by
    have h1 : y ∈ Subgroup.zpowers y₀ := hsub_y ▸ Subgroup.mem_zpowers y
    have h2 : Subgroup.zpowers y₀ ≤ Subgroup.zpowers x₀ := Subgroup.zpowers_le.mpr harc.2
    exact hsub_x ▸ h2 h1
  refine ⟨⟨hxy_neq, hy_in_x⟩, fun hyx ↦ hneq ?_⟩
  rw [diamondRel_iff_zpowers_eq]
  have hx0_in_y0 : x₀ ∈ Subgroup.zpowers y₀ := by
    have h1 : x₀ ∈ Subgroup.zpowers x := hsub_x.symm ▸ Subgroup.mem_zpowers x₀
    have h2 : Subgroup.zpowers x ≤ Subgroup.zpowers y := Subgroup.zpowers_le.mpr hyx.2
    exact hsub_y.symm ▸ h2 h1
  exact le_antisymm (Subgroup.zpowers_le.mpr hx0_in_y0) (Subgroup.zpowers_le.mpr harc.2)

/-- **Lemma (`\label{lemmaClassiDiamond}` iii)**: if `[x₀]_◇ ≠ [y₀]_◇` are joined in
`Group.powerGraph G` and `Nat.card (diamondClass y₀) < Nat.card (diamondClass x₀)`, then every
vertex of `[x₀]_◇` dominates every vertex of `[y₀]_◇`. -/
theorem diamondClass_arcs_of_card_gt [Finite G] {x₀ y₀ : G}
    (hneq : ¬ diamondRel G x₀ y₀) (hadj : (Group.powerGraph G).Adj x₀ y₀)
    (hcard : Nat.card (diamondClass y₀) < Nat.card (diamondClass x₀))
    {x y : G} (hx : diamondRel G x₀ x) (hy : diamondRel G y₀ y) :
    (directedPowerGraph G).Adj x y := by
  rcases powerGraph_adj_iff_directedPowerGraph_adj.mp hadj with harc | harc
  · exact (diamondClass_arcs_uniform hneq harc hx hy).1
  · exfalso
    have hdvd : orderOf x₀ ∣ orderOf y₀ := orderOf_dvd_of_mem_zpowers harc.2
    have hphi := (totient_dvd_and_eq_iff_of_dvd (orderOf_pos x₀) (orderOf_pos y₀) hdvd).1
    rw [← card_diamondClass_eq_totient x₀, ← card_diamondClass_eq_totient y₀] at hphi
    have hpos : 0 < Nat.card (diamondClass y₀) := by
      rw [card_diamondClass_eq_totient]; exact Nat.totient_pos.mpr (orderOf_pos y₀)
    have hle := Nat.le_of_dvd hpos hphi
    omega

/-- **Lemma (`\label{lemmaClassiDiamond}` iv)**: if `[x₀]_◇ ≠ [y₀]_◇` are joined in
`Group.powerGraph G` and `1 ≠ Nat.card (diamondClass x₀) = Nat.card (diamondClass y₀)`, then
there is a unique direction between the classes: either `(x, y)` is an arc for all `x ∈ [x₀]_◇`,
`y ∈ [y₀]_◇` and every element of `[x₀]_◇` dominates an involution (while no element of `[y₀]_◇`
is adjacent to any involution), or the symmetric alternative with `x₀` and `y₀` swapped holds. -/
theorem diamondClass_arcs_of_card_eq_gt_one [Finite G] {x₀ y₀ : G}
    (hneq : ¬ diamondRel G x₀ y₀) (hadj : (Group.powerGraph G).Adj x₀ y₀)
    (hne1 : Nat.card (diamondClass x₀) ≠ 1)
    (heq : Nat.card (diamondClass x₀) = Nat.card (diamondClass y₀)) :
    ((∀ x ∈ diamondClass x₀, ∀ y ∈ diamondClass y₀, (directedPowerGraph G).Adj x y) ∧
        (∀ x ∈ diamondClass x₀, ∃ z : G, orderOf z = 2 ∧ (directedPowerGraph G).Adj x z) ∧
        (∀ y ∈ diamondClass y₀, ∀ z : G, orderOf z = 2 → ¬ (Group.powerGraph G).Adj y z)) ∨
      ((∀ y ∈ diamondClass y₀, ∀ x ∈ diamondClass x₀, (directedPowerGraph G).Adj y x) ∧
        (∀ y ∈ diamondClass y₀, ∃ z : G, orderOf z = 2 ∧ (directedPowerGraph G).Adj y z) ∧
        (∀ x ∈ diamondClass x₀, ∀ z : G, orderOf z = 2 → ¬ (Group.powerGraph G).Adj x z)) := by
  have helper : ∀ {a b : G}, ¬ diamondRel G a b → (directedPowerGraph G).Adj a b →
      Nat.card (diamondClass a) ≠ 1 →
      Nat.card (diamondClass a) = Nat.card (diamondClass b) →
      (∀ u ∈ diamondClass a, ∀ v ∈ diamondClass b, (directedPowerGraph G).Adj u v) ∧
        (∀ u ∈ diamondClass a, ∃ z : G, orderOf z = 2 ∧ (directedPowerGraph G).Adj u z) ∧
        (∀ v ∈ diamondClass b, ∀ z : G, orderOf z = 2 → ¬ (Group.powerGraph G).Adj v z) := by
    intro a b hnab hab hna1 hcab
    have hphi_eq : Nat.totient (orderOf b) = Nat.totient (orderOf a) := by
      rw [← card_diamondClass_eq_totient b, ← card_diamondClass_eq_totient a, hcab]
    have hdvd : orderOf b ∣ orderOf a := orderOf_dvd_of_mem_zpowers hab.2
    have hcases := (totient_dvd_and_eq_iff_of_dvd (orderOf_pos b) (orderOf_pos a) hdvd).2.mp hphi_eq
    have hord_ne : orderOf b ≠ orderOf a := by
      intro hord
      apply hnab
      rw [diamondRel_iff_zpowers_eq]
      exact (Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hab.2)
        (by rw [Nat.card_zpowers, Nat.card_zpowers, hord])).symm
    rcases hcases with h | ⟨hodd, h2⟩
    · exact (hord_ne h).elim
    · have hb_ne1 : orderOf b ≠ 1 := by
        intro hb1
        apply hna1
        rw [hcab, card_diamondClass_eq_totient, hb1, Nat.totient_one]
      have hb_pos : 0 < orderOf b := orderOf_pos b
      refine ⟨fun u hu v hv ↦ (diamondClass_arcs_uniform hnab hab hu hv).1, fun u hu ↦ ?_,
        fun v hv z hz hadjz ↦ ?_⟩
      · have hord_u : orderOf u = 2 * orderOf b := by
          have hsub := diamondRel_iff_zpowers_eq.mp hu
          calc orderOf u = Nat.card (Subgroup.zpowers u) := (Nat.card_zpowers u).symm
            _ = Nat.card (Subgroup.zpowers a) := by rw [← hsub]
            _ = orderOf a := Nat.card_zpowers a
            _ = 2 * orderOf b := h2
        refine ⟨u ^ orderOf b, ?_, ?_, Subgroup.npow_mem_zpowers u _⟩
        · rw [orderOf_pow, hord_u, Nat.gcd_eq_right (dvd_mul_left _ _),
            Nat.mul_div_cancel _ hb_pos]
        · intro heq_u
          have hpow1 : u ^ (orderOf b - 1) = 1 := by
            have hmul : u ^ (orderOf b - 1) * u = 1 * u := by
              rw [← pow_succ, Nat.sub_add_cancel hb_pos, ← heq_u, one_mul]
            exact mul_right_cancel hmul
          have hlt1 : 1 < orderOf b := Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨hb_pos.ne', hb_ne1⟩
          have hle1 : orderOf u ≤ orderOf b - 1 :=
            Nat.le_of_dvd (Nat.sub_pos_of_lt hlt1) (orderOf_dvd_iff_pow_eq_one.mpr hpow1)
          omega
      · have hord_v : orderOf v = orderOf b := by
          have hsub := diamondRel_iff_zpowers_eq.mp hv
          calc orderOf v = Nat.card (Subgroup.zpowers v) := (Nat.card_zpowers v).symm
            _ = Nat.card (Subgroup.zpowers b) := by rw [← hsub]
            _ = orderOf b := Nat.card_zpowers b
        rcases hadjz.2 with hmem | hmem
        · have hv2 : orderOf v ∣ 2 := hz ▸ orderOf_dvd_of_mem_zpowers hmem
          have hle2 : orderOf b ≤ 2 := hord_v ▸ Nat.le_of_dvd (by decide) hv2
          rcases (by omega : orderOf b = 1 ∨ orderOf b = 2) with h1 | h2'
          · exact hb_ne1 h1
          · rw [h2'] at hodd; exact (Nat.not_odd_iff_even.mpr ⟨1, rfl⟩) hodd
        · have h2v : 2 ∣ orderOf b := hord_v ▸ hz ▸ orderOf_dvd_of_mem_zpowers hmem
          exact (Nat.not_odd_iff_even.mpr (even_iff_two_dvd.mpr h2v)) hodd
  rcases powerGraph_adj_iff_directedPowerGraph_adj.mp hadj with harc | harc
  · exact Or.inl (helper hneq harc hne1 heq)
  · exact Or.inr (helper (fun h ↦ hneq (diamondRel_symm h)) harc (heq ▸ hne1) heq.symm)

/-- **Lemma (`\label{lemmaClassiDiamond}` v)**: if two distinct joined `◇`-classes both have
cardinality `1`, then one is `{1}` and the other is `{z}` for an involution `z`, and the arc goes
from `z` to `1`. -/
theorem diamondClass_arcs_of_card_eq_one [Finite G] {x₀ y₀ : G}
    (hneq : ¬ diamondRel G x₀ y₀) (hadj : (Group.powerGraph G).Adj x₀ y₀)
    (hx1 : Nat.card (diamondClass x₀) = 1) (hy1 : Nat.card (diamondClass y₀) = 1) :
    (orderOf x₀ = 2 ∧ y₀ = 1 ∧ (directedPowerGraph G).Adj x₀ y₀) ∨
      (orderOf y₀ = 2 ∧ x₀ = 1 ∧ (directedPowerGraph G).Adj y₀ x₀) := by
  have hx_cases := card_diamondClass_eq_one_iff.mp hx1
  have hy_cases := card_diamondClass_eq_one_iff.mp hy1
  rcases hx_cases with rfl | hx_ord <;> rcases hy_cases with rfl | hy_ord
  · exact (hneq (diamondRel_refl 1)).elim
  · exact Or.inr ⟨hy_ord, rfl, directedPowerGraph_adj_one_right.mpr hadj.1.symm⟩
  · exact Or.inl ⟨hx_ord, rfl, directedPowerGraph_adj_one_right.mpr hadj.1⟩
  · exfalso
    rcases powerGraph_adj_iff_directedPowerGraph_adj.mp hadj with harc | harc
    · obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp harc.2
      rw [← zpow_mod_orderOf x₀ m, hx_ord, show ((2 : ℕ) : ℤ) = (2 : ℤ) by rfl] at hm
      have h0 : 0 ≤ m % (2 : ℤ) := Int.emod_nonneg m (by decide)
      have h2 : m % (2 : ℤ) < 2 := Int.emod_lt_of_pos m (by decide)
      have hm2 : m % (2 : ℤ) = 0 ∨ m % (2 : ℤ) = 1 := by omega
      rcases hm2 with h0' | h1'
      · rw [h0', zpow_zero] at hm
        rw [← hm, orderOf_one] at hy_ord
        omega
      · rw [h1', zpow_one] at hm
        exact harc.1 hm
    · obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp harc.2
      rw [← zpow_mod_orderOf y₀ m, hy_ord, show ((2 : ℕ) : ℤ) = (2 : ℤ) by rfl] at hm
      have h0 : 0 ≤ m % (2 : ℤ) := Int.emod_nonneg m (by decide)
      have h2 : m % (2 : ℤ) < 2 := Int.emod_lt_of_pos m (by decide)
      have hm2 : m % (2 : ℤ) = 0 ∨ m % (2 : ℤ) = 1 := by omega
      rcases hm2 with h0' | h1'
      · rw [h0', zpow_zero] at hm
        rw [← hm, orderOf_one] at hx_ord
        omega
      · rw [h1', zpow_one] at hm
        exact harc.1 hm

end DiamondRelation

/-! ### 2. Closed Neighborhoods and the `N` Relation -/

section NRelation

variable {V V₁ V₂ G G₁ G₂ : Type*}

/-- `x` is a universal (star) vertex of `Γ` if and only if `Γ.closedNeighborSet x = Set.univ`. -/
theorem mem_universalVerts_iff_closedNeighborSet_eq_univ {Γ : SimpleGraph V} {x : V} :
    x ∈ Γ.universalVerts ↔ Γ.closedNeighborSet x = Set.univ :=
  mem_universalVerts_iff_insert_neighborSet

section GroupN
variable [Group G] [Group G₁] [Group G₂]

variable (G) in
/-- **Definition**: `nRel G x y` (`x N y`) holds when `x` and `y` have the same
closed neighborhood in `Group.powerGraph G`. -/
def nRel (x y : G) : Prop :=
  (Group.powerGraph G).closedNeighborSet x = (Group.powerGraph G).closedNeighborSet y

variable (G) in
/-- Definitional expansion of `nRel`. -/
lemma nRel_def (x y : G) :
    nRel G x y =
      ((Group.powerGraph G).closedNeighborSet x = (Group.powerGraph G).closedNeighborSet y) :=
  rfl

/-- Reflexivity of `nRel`. -/
theorem nRel_refl (x : G) : nRel G x x := rfl

/-- Symmetry of `nRel`. -/
theorem nRel_symm {x y : G} (h : nRel G x y) : nRel G y x := h.symm

/-- Transitivity of `nRel`. -/
theorem nRel_trans {x y z : G} (hxy : nRel G x y) (hyz : nRel G y z) : nRel G x z :=
  hxy.trans hyz

/-- Equivalence relation instance for `nRel`. -/
theorem nRel_equivalence : Equivalence (nRel G) :=
  ⟨nRel_refl, fun h ↦ nRel_symm h, fun h₁ h₂ ↦ nRel_trans h₁ h₂⟩

variable (G) in
/-- The `Setoid` on `G` induced by `nRel G`. -/
def nSetoid : Setoid G where
  r := nRel G
  iseqv := nRel_equivalence

/-- The `N`-class `[x]_N` as a subset of `G`. -/
def nClass (x : G) : Set G :=
  {y : G | nRel G x y}

/-- Definitional expansion of `nClass`. -/
lemma nClass_def (x : G) : nClass x = {y : G | nRel G x y} := rfl

/-- Membership characterization for `nClass`. -/
@[simp]
theorem mem_nClass_iff {x y : G} : y ∈ nClass x ↔ nRel G x y := Iff.rfl

/-- Distinct `N`-equivalent vertices are adjacent in `Group.powerGraph G`. -/
theorem adj_of_nRel {x y : G} (h : nRel G x y) (hne : x ≠ y) :
    (Group.powerGraph G).Adj x y := by
  have hy : y ∈ (Group.powerGraph G).closedNeighborSet y :=
    SimpleGraph.self_mem_closedNeighborSet _ y
  rw [← h, SimpleGraph.mem_closedNeighborSet] at hy
  exact hy.resolve_left hne.symm

/-- Every `N`-class is contained in the closed neighborhood of its representative. -/
theorem nClass_subset_closedNeighborSet (y : G) :
    nClass y ⊆ (Group.powerGraph G).closedNeighborSet y := by
  intro x hx
  by_cases hxy : x = y
  · rw [hxy]; exact SimpleGraph.self_mem_closedNeighborSet _ y
  · exact Or.inr (adj_of_nRel hx (Ne.symm hxy))

/-- The subgraph of `Group.powerGraph G` induced by any `N`-class is a clique. -/
theorem isClique_powerGraph_nClass (y : G) : (Group.powerGraph G).IsClique (nClass y) :=
  fun _ ha _ hb hab ↦ adj_of_nRel (nRel_trans (nRel_symm ha) hb) hab

/-- **Chapter 2.2 Remark**: swapping two `N`-equivalent elements `x` and `y` is a graph
automorphism of `Group.powerGraph G`. -/
noncomputable def swap_nRel_powerGraphIso {x y : G} (h : nRel G x y) :
    Group.powerGraph G ≃g Group.powerGraph G := by
  classical
  refine
    { toEquiv := Equiv.swap x y
      map_rel_iff' := ?_ }
  have hperm : ∀ u v : G, (Group.powerGraph G).Adj u v →
      (Group.powerGraph G).Adj (Equiv.swap x y u) (Equiv.swap x y v) := by
    intro u v huv
    by_cases hu : u = x ∨ u = y <;> by_cases hv : v = x ∨ v = y
    · rcases hu with hux | huy <;> rcases hv with hvx | hvy
      · rw [hux, hvx] at huv; exact (huv.ne rfl).elim
      · rw [hux, hvy, Equiv.swap_apply_left, Equiv.swap_apply_right]
        exact hux ▸ hvy ▸ huv.symm
      · rw [huy, hvx, Equiv.swap_apply_right, Equiv.swap_apply_left]
        exact huy ▸ hvx ▸ huv.symm
      · rw [huy, hvy] at huv; exact (huv.ne rfl).elim
    · have hvnx : v ≠ x := fun h' ↦ hv (Or.inl h')
      have hvny : v ≠ y := fun h' ↦ hv (Or.inr h')
      rw [Equiv.swap_apply_of_ne_of_ne hvnx hvny]
      rcases hu with hux | huy
      · rw [hux, Equiv.swap_apply_left]
        have hv_mem : v ∈ (Group.powerGraph G).closedNeighborSet x := Or.inr (hux ▸ huv)
        rw [h, SimpleGraph.mem_closedNeighborSet] at hv_mem
        exact hv_mem.resolve_left hvny
      · rw [huy, Equiv.swap_apply_right]
        have hv_mem : v ∈ (Group.powerGraph G).closedNeighborSet y := Or.inr (huy ▸ huv)
        rw [← h, SimpleGraph.mem_closedNeighborSet] at hv_mem
        exact hv_mem.resolve_left hvnx
    · have hunx : u ≠ x := fun h' ↦ hu (Or.inl h')
      have huny : u ≠ y := fun h' ↦ hu (Or.inr h')
      rw [Equiv.swap_apply_of_ne_of_ne hunx huny]
      rcases hv with hvx | hvy
      · rw [hvx, Equiv.swap_apply_left]
        have hu_mem : u ∈ (Group.powerGraph G).closedNeighborSet x := Or.inr (hvx ▸ huv.symm)
        rw [h, SimpleGraph.mem_closedNeighborSet] at hu_mem
        exact (hu_mem.resolve_left huny).symm
      · rw [hvy, Equiv.swap_apply_right]
        have hu_mem : u ∈ (Group.powerGraph G).closedNeighborSet y := Or.inr (hvy ▸ huv.symm)
        rw [← h, SimpleGraph.mem_closedNeighborSet] at hu_mem
        exact (hu_mem.resolve_left hunx).symm
    · have hunx : u ≠ x := fun h' ↦ hu (Or.inl h')
      have huny : u ≠ y := fun h' ↦ hu (Or.inr h')
      have hvnx : v ≠ x := fun h' ↦ hv (Or.inl h')
      have hvny : v ≠ y := fun h' ↦ hv (Or.inr h')
      rwa [Equiv.swap_apply_of_ne_of_ne hunx huny, Equiv.swap_apply_of_ne_of_ne hvnx hvny]
  intro u v
  refine ⟨fun huv ↦ ?_, hperm u v⟩
  simpa [Equiv.swap_swap] using hperm (Equiv.swap x y u) (Equiv.swap x y v) huv

/-- **Chapter 2.2 Remark**: for `H ≤ G` and `h : H`, the closed neighborhood of `h` in
`Group.powerGraph H` embeds onto `(H : Set G) ∩ (Group.powerGraph G).closedNeighborSet h.1`. -/
theorem closedNeighborSet_powerGraph_subgroup (H : Subgroup G) (h : H) :
    Subtype.val '' (Group.powerGraph H).closedNeighborSet h =
      (H : Set G) ∩ (Group.powerGraph G).closedNeighborSet h.1 := by
  ext x
  simp only [Set.mem_image, SimpleGraph.mem_closedNeighborSet, Set.mem_inter_iff, SetLike.mem_coe]
  refine ⟨?_, fun ⟨hxH, hx⟩ ↦ ⟨⟨x, hxH⟩, ?_, rfl⟩⟩
  · rintro ⟨⟨y, hyH⟩, hy, rfl⟩
    refine ⟨hyH, ?_⟩
    rcases hy with hmk | hadj
    · left; exact congrArg Subtype.val hmk
    · right
      rw [← powerGraph_induce_subgroup G H, SimpleGraph.induce_adj] at hadj
      exact hadj
  · rcases hx with rfl | hadj
    · left; rfl
    · right
      rw [← powerGraph_induce_subgroup G H, SimpleGraph.induce_adj]
      exact hadj

/-- **Chapter 2.2 Remark**: the `N`-class `[1]_N` equals the set of universal (star) vertices
`(Group.powerGraph G).universalVerts`. -/
theorem nClass_one_eq_universalVerts :
    nClass (1 : G) = (Group.powerGraph G).universalVerts := by
  ext x
  rw [mem_nClass_iff, nRel, mem_universalVerts_iff_closedNeighborSet_eq_univ]
  have h1 : (Group.powerGraph G).closedNeighborSet (1 : G) = Set.univ :=
    mem_universalVerts_iff_closedNeighborSet_eq_univ.mp
      (fun _ hy ↦ Group.powerGraph_adj_one_left.mpr hy.symm)
  rw [h1, eq_comm]

/-- **Lemma (`\label{Niso}` i)**: a graph isomorphism
`ψ : Group.powerGraph G₁ ≃g Group.powerGraph G₂` maps closed neighborhoods onto closed
neighborhoods, preserving cardinality. -/
theorem iso_closedNeighborSet_image (ψ : Group.powerGraph G₁ ≃g Group.powerGraph G₂) (x : G₁) :
    (Group.powerGraph G₂).closedNeighborSet (ψ x) =
        ψ '' (Group.powerGraph G₁).closedNeighborSet x ∧
      Nat.card ((Group.powerGraph G₂).closedNeighborSet (ψ x)) =
        Nat.card ((Group.powerGraph G₁).closedNeighborSet x) := by
  have himg : (Group.powerGraph G₂).closedNeighborSet (ψ x) =
      ψ '' (Group.powerGraph G₁).closedNeighborSet x :=
    (ψ.image_closedNeighborSet x).symm
  refine ⟨himg, ?_⟩
  rw [himg, Nat.card_image_of_injective ψ.injective]

/-- **Lemma (`\label{Niso}` ii)**: a graph isomorphism
`ψ : Group.powerGraph G₁ ≃g Group.powerGraph G₂` maps `N`-classes to `N`-classes and induces graph
isomorphisms on the induced subgraphs. -/
theorem iso_nClass_image (ψ : Group.powerGraph G₁ ≃g Group.powerGraph G₂) (x : G₁) :
    nClass (ψ x) = ψ '' nClass x ∧
      Nonempty (((Group.powerGraph G₁).induce (nClass x)) ≃g
        ((Group.powerGraph G₂).induce (nClass (ψ x)))) := by
  have himg : nClass (ψ x) = ψ '' nClass x := by
    ext y'
    simp only [mem_nClass_iff, nRel, Set.mem_image]
    refine ⟨fun h ↦ ⟨ψ.symm y', ?_, ψ.apply_symm_apply y'⟩, ?_⟩
    · have h1 := (iso_closedNeighborSet_image ψ x).1
      have h2 := (iso_closedNeighborSet_image ψ (ψ.symm y')).1
      rw [ψ.apply_symm_apply] at h2
      have hinj : ψ '' (Group.powerGraph G₁).closedNeighborSet x =
          ψ '' (Group.powerGraph G₁).closedNeighborSet (ψ.symm y') := by
        rw [← h1, ← h2, h]
      exact Set.image_injective.mpr ψ.injective hinj
    · rintro ⟨y, hy, rfl⟩
      rw [(iso_closedNeighborSet_image ψ x).1, (iso_closedNeighborSet_image ψ y).1, hy]
  refine ⟨himg, ⟨?_⟩⟩
  refine
    { toFun := fun ⟨u, hu⟩ ↦ ⟨ψ u, himg ▸ ⟨u, hu, rfl⟩⟩
      invFun := fun ⟨v, hv⟩ ↦ ⟨ψ.symm v, by
        rw [himg] at hv
        obtain ⟨u, hu, rfl⟩ := hv
        simpa [ψ.symm_apply_apply] using hu⟩
      left_inv := fun ⟨u, _⟩ ↦ Subtype.ext (ψ.symm_apply_apply u)
      right_inv := fun ⟨v, _⟩ ↦ Subtype.ext (ψ.apply_symm_apply v)
      map_rel_iff' := fun {a b} ↦ ψ.map_adj_iff }

/-- **Lemma (`\label{Niso}` iii)**: if `Group.powerGraph G₁ ≃g Group.powerGraph G₂`, then `G₁` and
`G₂` have the same number of `N`-classes. -/
theorem iso_card_nQuotient (ψ : Group.powerGraph G₁ ≃g Group.powerGraph G₂) :
    Nat.card (Quotient (nSetoid G₁)) = Nat.card (Quotient (nSetoid G₂)) := by
  refine Nat.card_congr ?_
  refine Quotient.congr ψ.toEquiv fun x y ↦ ?_
  change nRel G₁ x y ↔ nRel G₂ (ψ x) (ψ y)
  simp only [nRel_def]
  rw [(iso_closedNeighborSet_image ψ x).1, (iso_closedNeighborSet_image ψ y).1]
  exact ⟨fun h ↦ congrArg (ψ '' ·) h, fun h ↦ Set.image_injective.mpr ψ.injective h⟩

/-- **Remark**: both `N[y]` and `[y]_N` are subsets of the
centralizer `Subgroup.centralizer {y}` (`C_G(y)`). -/
theorem closedNeighborSet_subset_centralizer (y : G) :
    (Group.powerGraph G).closedNeighborSet y ⊆ Subgroup.centralizer {y} := by
  intro x hx
  rw [SetLike.mem_coe, Subgroup.mem_centralizer_iff_commutator_eq_one]
  intro h hh
  rw [Set.mem_singleton_iff.mp hh]
  suffices Commute y x by exact this.commutator_eq
  rcases hx with rfl | hadj
  · exact Commute.refl _
  · rcases hadj.2 with hmem | hmem
    · obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hmem
      rw [← hk]
      exact Commute.zpow_left rfl k
    · obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hmem
      rw [← hk]
      exact Commute.zpow_right rfl k

/-- **Remark (`\label{Nclassi-centralizzante}`, `[y]_N` part)**: `[y]_N ⊆ C_G(y)`. -/
theorem nClass_subset_centralizer (y : G) : nClass y ⊆ Subgroup.centralizer {y} :=
  (nClass_subset_closedNeighborSet y).trans (closedNeighborSet_subset_centralizer y)

/-- **Remark**: `◇` refines `N`, so `x ◇ y → x N y` and every
`N`-class is a union of `◇`-classes. -/
theorem diamondRel_le_nRel {x y : G} (h : diamondRel G x y) : nRel G x y := by
  rw [diamondRel_iff_zpowers_eq] at h
  rw [nRel]
  have half : ∀ {a b : G}, Subgroup.zpowers a = Subgroup.zpowers b →
      (Group.powerGraph G).closedNeighborSet a ⊆
        (Group.powerGraph G).closedNeighborSet b := by
    intro a b hab z hz
    rcases hz with hza | hadj
    · rw [hza]
      by_cases hab_eq : a = b
      · rw [hab_eq]; exact SimpleGraph.self_mem_closedNeighborSet _ b
      · exact Or.inr ⟨Ne.symm hab_eq, Or.inr (hab ▸ Subgroup.mem_zpowers a)⟩
    · by_cases hzb : z = b
      · rw [hzb]; exact SimpleGraph.self_mem_closedNeighborSet _ b
      · refine Or.inr ⟨Ne.symm hzb, ?_⟩
        rcases hadj.2 with haz | hza
        · exact Or.inl ((Subgroup.zpowers_le.mpr haz) (hab ▸ Subgroup.mem_zpowers b))
        · exact Or.inr (hab ▸ hza)
  exact Set.Subset.antisymm (half h) (half h.symm)

end GroupN

end NRelation

/-! ### 3. The Same-Order Relation and Prime-Power Closed Neighborhoods -/

section SameOrderRelation

variable {G : Type*} [Group G]

variable (G) in
/-- **Definition (Chapter 2.2)**: `sameOrderRel G x y` (`x ∘ y`) holds when `orderOf x = orderOf y`.
-/
def sameOrderRel (x y : G) : Prop :=
  orderOf x = orderOf y

variable (G) in
/-- Definitional expansion of `sameOrderRel`. -/
lemma sameOrderRel_def (x y : G) : sameOrderRel G x y = (orderOf x = orderOf y) := rfl

/-- Equivalence relation instance for `sameOrderRel`. -/
theorem sameOrderRel_equivalence : Equivalence (sameOrderRel G) :=
  ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

variable (G) in
/-- The `Setoid` on `G` induced by `sameOrderRel G`. -/
def sameOrderSetoid : Setoid G where
  r := sameOrderRel G
  iseqv := sameOrderRel_equivalence

/-- The `∘`-class `[x]_∘` as a subset of `G`. -/
def sameOrderClass (x : G) : Set G :=
  {y : G | sameOrderRel G x y}

/-- Membership characterization for `sameOrderClass`. -/
@[simp]
theorem mem_sameOrderClass_iff {x y : G} : y ∈ sameOrderClass x ↔ orderOf x = orderOf y := Iff.rfl

/-- **Lemma**: for distinct elements `x ≠ y` in a finite group
`G` having the same order (`orderOf x = orderOf y`), adjacency in `Group.powerGraph G`, `x ◇ y`,
and `x N y` are equivalent. -/
theorem sameOrderRel_tfae [Finite G] {x y : G} (hne : x ≠ y) (ho : sameOrderRel G x y) :
    List.TFAE [(Group.powerGraph G).Adj x y, diamondRel G x y, nRel G x y] := by
  tfae_have 1 → 2 := fun hadj ↦ by
    rw [diamondRel_iff_zpowers_eq]
    rcases hadj.2 with hmem | hmem
    · exact Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hmem)
        (by rw [Nat.card_zpowers, Nat.card_zpowers, ho])
    · exact (Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hmem)
        (by rw [Nat.card_zpowers, Nat.card_zpowers, ho])).symm
  tfae_have 2 → 3 := fun h ↦ diamondRel_le_nRel h
  tfae_have 3 → 1 := fun h ↦ adj_of_nRel h hne
  tfae_finish

/-- **Corollary**: within any `N`-class `nClass x` of a finite group `G`,
intersecting `nClass x` with the `∘`-class of `y ∈ nClass x` yields the `◇`-class `diamondClass y`.
Thus the `∘`-partition of `nClass x` coincides with its `◇`-partition. -/
theorem nClass_inter_sameOrderClass_eq_diamondClass [Finite G] {x y : G} (hy : y ∈ nClass x) :
    nClass x ∩ sameOrderClass y = diamondClass y := by
  ext z
  simp only [Set.mem_inter_iff, mem_nClass_iff, mem_sameOrderClass_iff, mem_diamondClass_iff]
  refine ⟨fun ⟨hzx, hyz⟩ ↦ ?_, fun hyz ↦ ?_⟩
  · by_cases heq : y = z
    · exact heq ▸ diamondRel_refl y
    · exact ((sameOrderRel_tfae heq hyz).out 3 2 (by simp) (by simp)).mp
        (nRel_trans (nRel_symm hy) hzx)
  · refine ⟨nRel_trans hy (diamondRel_le_nRel hyz), ?_⟩
    rw [diamondRel_iff_zpowers_eq] at hyz
    rw [← Nat.card_zpowers y, ← Nat.card_zpowers z, hyz]

/-- **Lemma**: let `x` and `y` have orders `p ^ a` and `p ^ b` for a
prime `p` with `orderOf x ≤ orderOf y`; then `(Group.powerGraph G).closedNeighborSet y ⊆
(Group.powerGraph G).closedNeighborSet x` if and only if `x ∈ Subgroup.zpowers y`. -/
theorem closedNeighborSet_subset_iff_mem_zpowers_of_primePow {x y : G} {p a b : ℕ}
    (hp : p.Prime) (hx : orderOf x = p ^ a) (hy : orderOf y = p ^ b)
    (hle : orderOf x ≤ orderOf y) :
    (Group.powerGraph G).closedNeighborSet y ⊆ (Group.powerGraph G).closedNeighborSet x ↔
      x ∈ Subgroup.zpowers y := by
  refine ⟨fun hsub ↦ ?_, fun hxy z hz ↦ ?_⟩
  · have hy_mem : y ∈ (Group.powerGraph G).closedNeighborSet x :=
      hsub (SimpleGraph.self_mem_closedNeighborSet _ y)
    rcases hy_mem with hyx_eq | hadj
    · rw [hyx_eq]; exact Subgroup.mem_zpowers x
    · rcases hadj.2 with hxy | hyx
      · exact hxy
      · have : Finite (Subgroup.zpowers x) := Nat.finite_of_card_ne_zero
          (by rw [Nat.card_zpowers, hx]; exact pow_ne_zero a hp.ne_zero)
        have hle_ord : orderOf y ≤ orderOf x :=
          Nat.le_of_dvd (by rw [hx]; exact pow_pos hp.pos a) (orderOf_dvd_of_mem_zpowers hyx)
        have hord_eq : orderOf x = orderOf y := le_antisymm hle hle_ord
        have heq_sub : Subgroup.zpowers y = Subgroup.zpowers x :=
          Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hyx)
            (by rw [Nat.card_zpowers, Nat.card_zpowers, hord_eq])
        exact heq_sub ▸ Subgroup.mem_zpowers x
  · have hH_fin : Finite (Subgroup.zpowers y) := Nat.finite_of_card_ne_zero
      (by rw [Nat.card_zpowers, hy]; exact pow_ne_zero b hp.ne_zero)
    have hH_top : Group.powerGraph (Subgroup.zpowers y) = ⊤ := by
      rw [Group.powerGraph_eq_top_iff]
      refine ⟨Subgroup.isCyclic_zpowers y, ?_⟩
      by_cases hb0 : b = 0
      · left
        have hcard1 : Nat.card (Subgroup.zpowers y) = 1 := by
          rw [Nat.card_zpowers, hy, hb0, pow_zero]
        exact (Nat.card_eq_one_iff_unique.mp hcard1).1
      · right
        rw [Nat.card_zpowers, hy]
        exact hp.isPrimePow.pow hb0
    rw [SimpleGraph.mem_closedNeighborSet]
    rcases hz with hzy_eq | hadj
    · rw [hzy_eq]
      by_cases hyx : y = x
      · exact Or.inl hyx
      · right
        have htop_adj : (Group.powerGraph (Subgroup.zpowers y)).Adj
            ⟨x, hxy⟩ ⟨y, Subgroup.mem_zpowers y⟩ := by
          rw [hH_top]
          exact fun h ↦ hyx (congrArg Subtype.val h).symm
        rw [← powerGraph_induce_subgroup G (Subgroup.zpowers y), SimpleGraph.induce_adj] at htop_adj
        exact htop_adj
    · rcases hadj.2 with hy_z | hz_y
      · by_cases hzx : z = x
        · exact Or.inl hzx
        · right
          exact ⟨Ne.symm hzx, Or.inl ((Subgroup.zpowers_le.mpr hy_z) hxy)⟩
      · by_cases hzx : z = x
        · exact Or.inl hzx
        · right
          have htop_adj : (Group.powerGraph (Subgroup.zpowers y)).Adj ⟨x, hxy⟩ ⟨z, hz_y⟩ := by
            rw [hH_top]
            exact fun h ↦ hzx (congrArg Subtype.val h).symm
          rw [← powerGraph_induce_subgroup G (Subgroup.zpowers y),
            SimpleGraph.induce_adj] at htop_adj
          exact htop_adj

end SameOrderRelation

end Papers.arxiv_2208_13042
