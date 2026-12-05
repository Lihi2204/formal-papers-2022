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

public import Papers.arxiv_2208_13042.CriticalClasses

import Mathlib.Data.Nat.Totient
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.Ring

/-!
# Reconstruction of the Directed Power Graph and Worked Examples

This module formalizes Chapter 3.2 Part 2, Chapter 3.3, and summarizes the scope of Chapter 3.4
(`\label{latiNclassi}` through `\label{OpenProblems}`) of Pinzauti–Bubboloni, *Power Graphs of
Finite Groups* (`arXiv:2208.13042`, dated `2022-08-27`; version tag `vN` unstated in staged
`SOURCE_LICENSE.txt`):

1. **Adjacency and cardinality between `N`-classes**: `nClass_adj_uniform`
   and `card_nClass_le_of_zpowers_lt`.
2. **Critical class recognition**: `criticalClass_firstType_iff_exists_adj_outside`,
characterizing first-type critical classes when `S = {1}`.
3. **Cameron's reconstruction theorem**:
   `powerGraphIso_implies_directedPowerGraphIso`, showing that isomorphic finite power graphs yield
   isomorphic directed power graphs.
4. **Worked reconstruction examples (Chapter 3.3)**: `dihedralGroup_fifteen_reconstruction_example`
   (`D_{15}`) and `dihedralGroup_eight_reconstruction_example` (`D_8`). (In `D_{15}`, the closures
   of the order-5 and order-3 `N`-classes have cardinalities `13 = 4 + 8 + 1` and `11 = 2 + 8 + 1`
   respectively, including the identity `1`. Chapter 3.4 poses three open problems on the
   coexistence of critical classes and `s ≠ 0` second-type classes.)
-/

@[expose] public section

namespace Papers.arxiv_2208_13042

/-! ### 0. Shared Helpers -/

section Helpers

private lemma mem_zpowers_of_orderOf_dvd_of_mem_zpowers {G : Type*} [Group G] [Finite G]
    {g u v : G} (hu : u ∈ Subgroup.zpowers g) (hv : v ∈ Subgroup.zpowers g)
    (hdvd : orderOf u ∣ orderOf v) : u ∈ Subgroup.zpowers v := by
  classical
  let H := Subgroup.zpowers g
  have hH_cyc : IsCyclic H := Subgroup.isCyclic_zpowers g
  let _ : Fintype H := Fintype.ofFinite H
  let u' : H := ⟨u, hu⟩; let v' : H := ⟨v, hv⟩
  have hv'_ord : orderOf v' = orderOf v := by simp [v']
  have hsub : (Subgroup.zpowers v' : Set H).toFinset ⊆
      Finset.univ.filter (fun a : H ↦ a ^ orderOf v' = 1) := fun a ha ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ a,
      orderOf_dvd_iff_pow_eq_one.mp (orderOf_dvd_of_mem_zpowers (Set.mem_toFinset.mp ha))⟩
  have hcard : (Finset.univ.filter (fun a : H ↦ a ^ orderOf v' = 1)).card ≤
      (Subgroup.zpowers v' : Set H).toFinset.card := by
    calc _ ≤ orderOf v' := IsCyclic.card_pow_eq_one_le (orderOf_pos v')
      _ = Nat.card (Subgroup.zpowers v') := (Nat.card_zpowers v').symm
      _ = (Subgroup.zpowers v' : Set H).toFinset.card := by
        rw [Nat.card_eq_fintype_card, Set.toFinset_card]; exact Fintype.card_congr (Equiv.refl _)
  have heq := Finset.eq_of_subset_of_card_le hsub hcard
  have hu_mem : u' ∈ Finset.univ.filter (fun a : H ↦ a ^ orderOf v' = 1) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ u',
      orderOf_dvd_iff_pow_eq_one.mp (by simpa [u', hv'_ord] using hdvd)⟩
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (Set.mem_toFinset.mp (heq ▸ hu_mem))
  exact Subgroup.mem_zpowers_iff.mpr ⟨k, congrArg Subtype.val hk⟩

private lemma zpowers_eq_of_mem_zpowers_of_orderOf_eq {G : Type*} [Group G] [Finite G]
    {g u v : G} (hu : u ∈ Subgroup.zpowers g) (hv : v ∈ Subgroup.zpowers g)
    (heq : orderOf u = orderOf v) : Subgroup.zpowers u = Subgroup.zpowers v :=
  le_antisymm
    (Subgroup.zpowers_le.mpr (mem_zpowers_of_orderOf_dvd_of_mem_zpowers hu hv heq.dvd))
    (Subgroup.zpowers_le.mpr (mem_zpowers_of_orderOf_dvd_of_mem_zpowers hv hu heq.symm.dvd))

private lemma prime_pow_eq_prime_pow_iff {p q r t : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hr : 0 < r) : p ^ r = q ^ t ↔ p = q ∧ r = t := by
  refine ⟨fun h ↦ ?_, fun ⟨hpq, hrt⟩ ↦ by rw [hpq, hrt]⟩
  have hpq : p = q :=
    ((hq.dvd_iff_eq hp.ne_one).mp (hp.dvd_of_dvd_pow (h ▸ dvd_pow_self p hr.ne'))).symm
  subst hpq; exact ⟨rfl, Nat.pow_right_injective hp.two_le h⟩

/-- For any group `G`, `(Group.powerGraph G).universalVerts = {1}` if and only if
`Nat.card ((Group.powerGraph G).universalVerts) = 1`. -/
theorem universalVerts_eq_singleton_one_iff_card_eq_one {G : Type*} [Group G] :
    (Group.powerGraph G).universalVerts = {1} ↔
      Nat.card ((Group.powerGraph G).universalVerts) = 1 := by
  refine ⟨fun h ↦ by rw [h, Nat.card_coe_set_eq, Set.ncard_singleton], fun h ↦ ?_⟩
  have h1 : (1 : G) ∈ (Group.powerGraph G).universalVerts :=
    nClass_one_eq_universalVerts (G := G) ▸ nRel_refl (1 : G)
  have hsub : Subsingleton ((Group.powerGraph G).universalVerts) :=
    (Nat.card_eq_one_iff_unique.mp h).1
  ext x; simp only [Set.mem_singleton_iff]
  exact ⟨fun hx ↦ congrArg Subtype.val (hsub.elim ⟨x, hx⟩ ⟨1, h1⟩), fun hx ↦ hx ▸ h1⟩

end Helpers

/-! ### 1. Adjacency and Cardinality Between `N`-Classes -/

section NClassEdges

/-- **Lemma**: if `X` and `Y` are `N`-classes and `(x, y)` is an edge
of `Group.powerGraph G` with `x ∈ X` and `y ∈ Y`, then every pair of distinct elements `x' ∈ X`
and `y' ∈ Y` is adjacent in `Group.powerGraph G`. -/
theorem nClass_adj_uniform {G : Type*} [Group G] {X Y : Set G}
    (hX : IsNClass X) (hY : IsNClass Y) {x y x' y' : G}
    (hx : x ∈ X) (hy : y ∈ Y) (hadj : (Group.powerGraph G).Adj x y)
    (hx' : x' ∈ X) (hy' : y' ∈ Y) (hne : x' ≠ y') :
    (Group.powerGraph G).Adj x' y' := by
  have hnx : nRel G x x' := by rw [hX.nClass_eq hx] at hx'; exact hx'
  have hny : nRel G y y' := by rw [hY.nClass_eq hy] at hy'; exact hy'
  have hy_in_x' : y ∈ (Group.powerGraph G).closedNeighborSet x' := by
    rw [← (hnx : (Group.powerGraph G).closedNeighborSet x =
      (Group.powerGraph G).closedNeighborSet x')]
    exact (SimpleGraph.mem_closedNeighborSet _ _ _).mpr (Or.inr hadj)
  rcases (SimpleGraph.mem_closedNeighborSet _ _ _).mp hy_in_x' with hyx' | hadj'
  · exact adj_of_nRel (hyx' ▸ hny) hne
  · have hx'_in_y' : x' ∈ (Group.powerGraph G).closedNeighborSet y' := by
      rw [← (hny : (Group.powerGraph G).closedNeighborSet y =
        (Group.powerGraph G).closedNeighborSet y')]
      exact (SimpleGraph.mem_closedNeighborSet _ _ _).mpr (Or.inr hadj'.symm)
    exact (((SimpleGraph.mem_closedNeighborSet _ _ _).mp hx'_in_y').resolve_left hne).symm

/-- Corollary of `nClass_adj_uniform` when the two `N`-classes `X` and `Y` are distinct. -/
theorem nClass_adj_uniform_of_ne {G : Type*} [Group G] {X Y : Set G}
    (hX : IsNClass X) (hY : IsNClass Y) (hXY : X ≠ Y) {x y x' y' : G}
    (hx : x ∈ X) (hy : y ∈ Y) (hadj : (Group.powerGraph G).Adj x y)
    (hx' : x' ∈ X) (hy' : y' ∈ Y) :
    (Group.powerGraph G).Adj x' y' :=
  nClass_adj_uniform hX hY hx hy hadj hx' hy' fun h ↦
    hXY ((hX.nClass_eq hx').trans (h ▸ (hY.nClass_eq hy').symm))

/-- Pointwise `nRel` form of `nClass_adj_uniform`. -/
theorem nRel_adj_uniform {G : Type*} [Group G] {x y x' y' : G}
    (hx : nRel G x x') (hy : nRel G y y') (hadj : (Group.powerGraph G).Adj x y)
    (hne : x' ≠ y') : (Group.powerGraph G).Adj x' y' :=
  nClass_adj_uniform ⟨x, rfl⟩ ⟨y, rfl⟩ (nRel_refl x) (nRel_refl y) hadj hx hy hne

private lemma ne_one_of_first_or_second {G : Type*} [Group G] {x : G}
    (hx : IsFirstType (nClass x) ∨ IsSecondType (nClass x)) : x ≠ 1 := fun hx1 ↦ by
  have hstar : nClass x = (Group.powerGraph G).universalVerts := hx1 ▸ nClass_one_eq_universalVerts
  rcases hx with h1 | ⟨_, _, _, h2⟩
  · exact h1.2.1 hstar
  · exact h2.ne_universalVerts hstar

private lemma card_nClass_lt_of_secondType_left {G : Type*} [Group G] [Finite G] {x y : G}
    (hx2 : IsSecondType (nClass x)) (hne : nClass x ≠ nClass y)
    (hlt : Subgroup.zpowers x < Subgroup.zpowers y) :
    Nat.card (nClass x) < Nat.card (nClass y) := by
  obtain ⟨p, r, s, hN, hp, hr, hs, xr, hxrC, hxr_ord, hCeq⟩ := hx2
  have hx_ge : p ^ (s + 1) ≤ orderOf x := by
    have hx_mem : x ∈ nClass x := nRel_refl x
    rw [hCeq] at hx_mem
    exact hx_mem.2.1
  have hxy_mem : x ∈ Subgroup.zpowers y := hlt.le (Subgroup.mem_zpowers x)
  have hx_lt_y : orderOf x < orderOf y := by
    refine lt_of_le_of_ne (Nat.le_of_dvd (orderOf_pos y) (orderOf_dvd_of_mem_zpowers hxy_mem)) ?_
    intro heq
    exact hlt.ne (Subgroup.eq_of_le_of_card_ge hlt.le
      (by rw [Nat.card_zpowers, Nat.card_zpowers, heq]))
  have hxy_ne : x ≠ y := fun h ↦ by rw [h] at hx_lt_y; exact lt_irrefl _ hx_lt_y
  have hadj_xr_y : (Group.powerGraph G).Adj xr y :=
    nRel_adj_uniform (show nRel G x xr from hxrC) (nRel_refl y)
      ⟨hxy_ne, Or.inl hxy_mem⟩ (fun h ↦ hne (hN.nClass_eq (h ▸ hxrC)))
  have hxr_in_y : xr ∈ Subgroup.zpowers y := hadj_xr_y.2.resolve_right fun hmem ↦ by
    have hy_le : orderOf y ≤ p ^ r :=
      Nat.le_of_dvd (hxr_ord ▸ pow_pos hp.pos r) (hxr_ord ▸ orderOf_dvd_of_mem_zpowers hmem)
    exact hne (hN.nClass_eq (hCeq.symm ▸ ⟨hmem, le_trans hx_ge hx_lt_y.le, hy_le⟩))
  have hpr_dvd_y : p ^ r ∣ orderOf y := hxr_ord ▸ orderOf_dvd_of_mem_zpowers hxr_in_y
  have hpr_ne_y : p ^ r ≠ orderOf y := fun heq ↦ by
    have hzp := Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hxr_in_y)
      (by rw [Nat.card_zpowers, Nat.card_zpowers, hxr_ord, heq])
    exact hne (hN.nClass_eq (hCeq.symm ▸
      ⟨hzp ▸ Subgroup.mem_zpowers y, le_trans hx_ge hx_lt_y.le, le_of_eq heq.symm⟩))
  obtain ⟨m, hm_mul⟩ := hpr_dvd_y
  have hm_gt1 : 1 < m := by
    by_contra hm1
    rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl
    · rw [mul_zero] at hm_mul; exact (orderOf_pos y).ne' hm_mul
    · rw [mul_one] at hm_mul; exact hpr_ne_y hm_mul.symm
  obtain ⟨p', hp', hpm⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
  have hps1_dvd : p ^ (s + 1) * p' ∣ orderOf y :=
    hm_mul ▸ mul_dvd_mul (Nat.pow_dvd_pow p (by omega)) hpm
  obtain ⟨⟨x₁, hx₁_in⟩, hx₁_ord⟩ := exists_orderOf_eq_of_isCyclic (G := Subgroup.zpowers xr)
    (d := p ^ (s + 1)) ((Nat.card_zpowers xr).trans hxr_ord ▸ Nat.pow_dvd_pow p (by omega))
  have hx₁_ord' : orderOf x₁ = p ^ (s + 1) := by simpa using hx₁_ord
  have hx₁_mem : x₁ ∈ nClass x := hCeq.symm ▸ ⟨hx₁_in,
    hx₁_ord' ▸ le_rfl, hx₁_ord' ▸ Nat.pow_le_pow_right hp.pos (by omega)⟩
  obtain ⟨⟨z₀, hz₀_in⟩, hz₀_ord⟩ := exists_orderOf_eq_of_isCyclic (G := Subgroup.zpowers y)
    (d := p ^ (s + 1) * p') ((Nat.card_zpowers y).symm ▸ hps1_dvd)
  have hz₀_ord' : orderOf z₀ = p ^ (s + 1) * p' := by simpa using hz₀_ord
  have hx₁_in_z₀ : x₁ ∈ Subgroup.zpowers z₀ :=
    mem_zpowers_of_orderOf_dvd_of_mem_zpowers (Subgroup.zpowers_le.mpr hxr_in_y hx₁_in) hz₀_in
      (by rw [hx₁_ord', hz₀_ord']; exact dvd_mul_right _ _)
  have hx₁_ne_z₀ : x₁ ≠ z₀ := fun heq ↦ by
    have hord := congrArg orderOf heq; rw [hx₁_ord', hz₀_ord'] at hord
    have h2 : p ^ (s + 1) * 1 < p ^ (s + 1) * p' :=
      Nat.mul_lt_mul_of_pos_left hp'.one_lt (pow_pos hp.pos _)
    omega
  have hp'_eq : p' = p := by
    by_cases hz₀_xr : z₀ = xr
    · have hord := congrArg orderOf hz₀_xr; rw [hz₀_ord', hxr_ord] at hord
      exact ((hp.dvd_iff_eq hp'.ne_one).mp (hp'.dvd_of_dvd_pow (hord ▸ dvd_mul_left _ _))).symm
    · have hnx₁ : nRel G x₁ xr := nRel_trans (nRel_symm hx₁_mem) hxrC
      have hadj_z₀_xr := (nRel_adj_uniform hnx₁ (nRel_refl z₀)
        ⟨hx₁_ne_z₀, Or.inl hx₁_in_z₀⟩ (Ne.symm hz₀_xr)).symm
      have hdiv_or : p ^ (s + 1) * p' ∣ p ^ r ∨ p ^ r ∣ p ^ (s + 1) * p' := by
        rw [← hz₀_ord', ← hxr_ord]
        exact hadj_z₀_xr.2.elim (fun h ↦ Or.inl (orderOf_dvd_of_mem_zpowers h))
          (fun h ↦ Or.inr (orderOf_dvd_of_mem_zpowers h))
      rcases hdiv_or with h1 | h2
      · exact ((hp.dvd_iff_eq hp'.ne_one).mp
          (hp'.dvd_of_dvd_pow ((dvd_mul_left _ _).trans h1))).symm
      · have hpr_split : p ^ r = p ^ (s + 1) * p ^ (r - (s + 1)) := by
          rw [← pow_add, Nat.add_sub_of_le (by omega)]
        rw [hpr_split] at h2
        exact (hp'.dvd_iff_eq hp.ne_one).mp ((dvd_pow_self p (by omega : r - (s + 1) ≠ 0)).trans
          ((Nat.mul_dvd_mul_iff_left (pow_pos hp.pos _)).mp h2))
  have hpr1_dvd_y : p ^ (r + 1) ∣ orderOf y := by
    rw [pow_succ, hm_mul]; exact mul_dvd_mul_left (p ^ r) (hp'_eq ▸ hpm)
  have hphi_le : p ^ r ≤ Nat.card (diamondClass y) := by
    have hphi_dvd := (totient_dvd_and_eq_iff_of_dvd (pow_pos hp.pos _)
      (orderOf_pos y) hpr1_dvd_y).1
    have hphi_eq : Nat.totient (p ^ (r + 1)) = p ^ r * (p - 1) := by
      rw [Nat.totient_prime_pow hp (by omega), Nat.add_sub_cancel]
    have hle1 : p ^ r ≤ p ^ r * (p - 1) :=
      Nat.le_mul_of_pos_right _ (Nat.sub_pos_of_lt hp.one_lt)
    have hle2 : Nat.totient (p ^ (r + 1)) ≤ Nat.totient (orderOf y) :=
      Nat.le_of_dvd (Nat.totient_pos.mpr (orderOf_pos y)) hphi_dvd
    rw [card_diamondClass_eq_totient]; exact hle1.trans (hphi_eq ▸ hle2)
  have hdia_le_n : Nat.card (diamondClass y) ≤ Nat.card (nClass y) :=
    have hsub : diamondClass y ⊆ nClass y := fun _ hw ↦ diamondRel_le_nRel hw
    Nat.card_le_card_of_injective (Set.inclusion hsub) (Set.inclusion_injective hsub)
  have hcard_x := (secondType_card_and_closureN ⟨hN, hp, hr, hs, xr, hxrC, hxr_ord, hCeq⟩
    hxrC hxr_ord).1
  have hps_pos : 0 < p ^ s := pow_pos hp.pos s
  have hps_le : p ^ s ≤ p ^ r := Nat.pow_le_pow_right hp.pos (by omega)
  omega

private lemma card_nClass_lt_of_firstType_secondType {G : Type*} [Group G] [Finite G] {x y : G}
    (hx1 : IsFirstType (nClass x)) (hy2 : IsSecondType (nClass y))
    (hne : nClass x ≠ nClass y) (hlt : Subgroup.zpowers x < Subgroup.zpowers y) :
    Nat.card (nClass x) < Nat.card (nClass y) := by
  obtain ⟨q, t, j, hN, hq, ht, hj, yt, hytC, hyt_ord, hCeq⟩ := hy2
  have hx_in_yt : x ∈ Subgroup.zpowers yt := by
    have hy_mem : y ∈ nClass y := nRel_refl y
    rw [hCeq] at hy_mem
    exact Subgroup.zpowers_le.mpr hy_mem.1 (hlt.le (Subgroup.mem_zpowers x))
  obtain ⟨k, hk_le, hxk⟩ :=
    (Nat.dvd_prime_pow hq).mp (hyt_ord ▸ orderOf_dvd_of_mem_zpowers hx_in_yt)
  have hk_le_j : k ≤ j := by
    by_contra hk_gt
    exact hne (hN.nClass_eq (hCeq.symm ▸ ⟨hx_in_yt, hxk ▸ Nat.pow_le_pow_right hq.pos (by omega),
      hxk ▸ Nat.pow_le_pow_right hq.pos hk_le⟩)).symm
  obtain ⟨⟨y₀, hy₀_in⟩, hy₀_ord⟩ := exists_orderOf_eq_of_isCyclic (G := Subgroup.zpowers yt)
    (d := q ^ j) ((Nat.card_zpowers yt).trans hyt_ord ▸ Nat.pow_dvd_pow q (by omega))
  have hy₀_ord' : orderOf y₀ = q ^ j := by simpa using hy₀_ord
  have hx_in_y₀ : x ∈ Subgroup.zpowers y₀ :=
    mem_zpowers_of_orderOf_dvd_of_mem_zpowers hx_in_yt hy₀_in
      (by rw [hxk, hy₀_ord']; exact Nat.pow_dvd_pow q hk_le_j)
  have hsub_x : nClass x ⊆ (Subgroup.zpowers y₀ : Set G) \ {1} := fun z hz ↦ by
    have hdia := (isFirstType_eq_nClass_and_diamondClass hx1 (nRel_refl x)).2
    refine ⟨Subgroup.zpowers_le.mpr hx_in_y₀
      (diamondClass_subset_zpowers (hdia ▸ hz)), fun hz1 ↦ ?_⟩
    rw [Set.mem_singleton_iff] at hz1
    exact hx1.2.1 ((hx1.1.nClass_eq (hz1 ▸ hz)).trans nClass_one_eq_universalVerts)
  have hcard_x_le : Nat.card (nClass x) ≤ q ^ j - 1 := by
    have hle := Nat.card_le_card_of_injective
      (Set.inclusion hsub_x) (Set.inclusion_injective hsub_x)
    have hcard_diff : Nat.card ((Subgroup.zpowers y₀ : Set G) \ {1} : Set G) = q ^ j - 1 := by
      rw [Nat.card_coe_set_eq, Set.ncard_sdiff_singleton_of_mem (one_mem _), ← Nat.card_coe_set_eq,
        SetLike.coe_sort_coe, Nat.card_zpowers, hy₀_ord']
    omega
  have hcard_y := (secondType_card_and_closureN ⟨hN, hq, ht, hj, yt, hytC, hyt_ord, hCeq⟩
    hytC hyt_ord).1
  have h2qj : 2 * q ^ j < q ^ t := calc
    2 * q ^ j ≤ q * q ^ j := Nat.mul_le_mul_right _ hq.two_le
    _ = q ^ (j + 1) := (pow_succ' q j).symm
    _ < q ^ t := Nat.pow_lt_pow_right hq.one_lt (by omega)
  have hqj_pos : 1 ≤ q ^ j := Nat.one_le_pow j q hq.pos
  omega

/-- **Proposition (`\label{propLatiNclassi}`, Ma et al. Lemma 3.5)**: for finite `G`, let
`[x]_N` and `[y]_N` be distinct `N`-classes of the first or second type with `⟨x⟩ < ⟨y⟩`. Then
`Nat.card (nClass x) ≤ Nat.card (nClass y)`, with equality if and only if both `[x]_N` and
`[y]_N` are of the first type, `orderOf y = 2 * orderOf x`, `Odd (orderOf x)`, and
`3 ≤ orderOf x`. -/
theorem card_nClass_le_of_zpowers_lt {G : Type*} [Group G] [Finite G] {x y : G}
    (hx_type : IsFirstType (nClass x) ∨ IsSecondType (nClass x))
    (hy_type : IsFirstType (nClass y) ∨ IsSecondType (nClass y))
    (hne : nClass x ≠ nClass y)
    (hlt : Subgroup.zpowers x < Subgroup.zpowers y) :
    Nat.card (nClass x) ≤ Nat.card (nClass y) ∧
      (Nat.card (nClass x) = Nat.card (nClass y) ↔
        IsFirstType (nClass x) ∧ IsFirstType (nClass y) ∧
          orderOf y = 2 * orderOf x ∧ Odd (orderOf x) ∧ 3 ≤ orderOf x) := by
  rcases hx_type with hx1 | hx2
  · rcases hy_type with hy1 | hy2
    · have hcx : Nat.card (nClass x) = Nat.totient (orderOf x) := by
        rw [(isFirstType_eq_nClass_and_diamondClass hx1 (nRel_refl x)).2,
          card_diamondClass_eq_totient]
      have hcy : Nat.card (nClass y) = Nat.totient (orderOf y) := by
        rw [(isFirstType_eq_nClass_and_diamondClass hy1 (nRel_refl y)).2,
          card_diamondClass_eq_totient]
      have hdvd : orderOf x ∣ orderOf y :=
        orderOf_dvd_of_mem_zpowers (hlt.le (Subgroup.mem_zpowers x))
      have hord_ne : orderOf x ≠ orderOf y := fun heq ↦ hlt.ne
        (Subgroup.eq_of_le_of_card_ge hlt.le (by rw [Nat.card_zpowers, Nat.card_zpowers, heq]))
      have hphi := totient_dvd_and_eq_iff_of_dvd (orderOf_pos x) (orderOf_pos y) hdvd
      have hle : Nat.card (nClass x) ≤ Nat.card (nClass y) := by
        rw [hcx, hcy]; exact Nat.le_of_dvd (Nat.totient_pos.mpr (orderOf_pos y)) hphi.1
      have hord_ge2 : 2 ≤ orderOf x := by
        have := orderOf_pos x
        have h1 : orderOf x ≠ 1 := fun h ↦
          ne_one_of_first_or_second (Or.inl hx1) (orderOf_eq_one_iff.mp h)
        omega
      refine ⟨hle, ⟨fun heq ↦ ?_, fun ⟨_, _, h2, hodd, _⟩ ↦ ?_⟩⟩
      · rw [hcx, hcy, hphi.2] at heq
        rcases heq with heq' | ⟨hodd, h2⟩
        · exact (hord_ne heq').elim
        · have hne2 : orderOf x ≠ 2 := fun h ↦
            (Nat.not_odd_iff_even.mpr ⟨1, by omega⟩) (h ▸ hodd)
          exact ⟨hx1, hy1, h2, hodd, by omega⟩
      · rw [hcx, hcy, hphi.2]; exact Or.inr ⟨hodd, h2⟩
    · have hlt_card := card_nClass_lt_of_firstType_secondType hx1 hy2 hne hlt
      exact ⟨le_of_lt hlt_card, ⟨fun heq ↦ by omega,
        fun ⟨_, hy1, _⟩ ↦ (isFirstType_not_isSecondType hy1 hy2).elim⟩⟩
  · have hlt_card := card_nClass_lt_of_secondType_left hx2 hne hlt
    exact ⟨le_of_lt hlt_card, ⟨fun heq ↦ by omega,
      fun ⟨hx1, _⟩ ↦ (isFirstType_not_isSecondType hx1 hx2).elim⟩⟩

end NClassEdges

/-! ### 2. Critical Class Recognition -/

section CriticalRecognition

private lemma type_of_ne_star {G : Type*} [Group G] [Finite G] {x : G}
    (hne : nClass x ≠ (Group.powerGraph G).universalVerts) :
    IsFirstType (nClass x) ∨ IsSecondType (nClass x) := by
  rcases nClass_trichotomy ⟨x, rfl⟩ with h1 | h2 | hstar
  · exact Or.inl h1
  · exact Or.inr h2
  · exact (hne hstar).elim

/-- **Lemma**: in a finite group `G` with
`(Group.powerGraph G).universalVerts = {1}`, a critical class `C = nClass y` is of the first type
if and only if there exists `x ∉ closureN C` with `Nat.card (nClass x) ≤ Nat.card C` and
`(Group.powerGraph G).Adj x y`. -/
theorem criticalClass_firstType_iff_exists_adj_outside {G : Type*} [Group G] [Finite G]
    (hS : (Group.powerGraph G).universalVerts = {1}) {y : G}
    (hcrit : IsCriticalClass (nClass y)) :
    (∃ x ∈ (closureN (nClass y))ᶜ,
      Nat.card (nClass x) ≤ Nat.card (nClass y) ∧ (Group.powerGraph G).Adj x y) ↔
      IsFirstType (nClass y) := by
  obtain ⟨p, r, hC⟩ := hcrit
  have hN_y : IsNClass (nClass y) := hC.1
  have hy_type := type_of_ne_star hC.2.1
  refine ⟨fun ⟨x, hx_out, hcard_le, hadj⟩ ↦ ?_, fun hfirst ↦ ?_⟩
  · have hx1 : x ≠ 1 := fun h ↦ hx_out (h ▸ one_mem_closureN (nClass y))
    have hx_type := type_of_ne_star
      (nClass_ne_universalVerts_iff_not_mem.mpr (by rw [hS]; exact hx1))
    have hne_xy : nClass x ≠ nClass y := fun heq ↦
      hx_out (subset_closureN (nClass y) (heq ▸ nRel_refl x))
    have hzp_ne : Subgroup.zpowers x ≠ Subgroup.zpowers y := fun heq ↦
      hne_xy (hN_y.nClass_eq (diamondRel_le_nRel (diamondRel_iff_zpowers_eq.mpr heq.symm))).symm
    rcases hadj.2 with hmem | hmem
    · rcases hy_type with hfirst | ⟨q, t, j, h2'⟩
      · exact hfirst
      · exfalso
        have ⟨_, _, _, _, y₀, hy₀C, hy₀_ord, _⟩ := h2'
        have hclo := (secondType_card_and_closureN h2' hy₀C hy₀_ord).2.1
        have hy_in_y₀ : y ∈ Subgroup.zpowers y₀ := by
          have hy_mem : y ∈ nClass y := nRel_refl y
          rw [h2'.eq_setOf_of_orderOf_eq hy₀C hy₀_ord] at hy_mem
          exact hy_mem.1
        exact hx_out (hclo ▸ Subgroup.zpowers_le.mpr hy_in_y₀ hmem)
    · have hlt : Subgroup.zpowers y < Subgroup.zpowers x :=
        lt_of_le_of_ne (Subgroup.zpowers_le.mpr hmem) hzp_ne.symm
      have hprop := card_nClass_le_of_zpowers_lt hy_type hx_type hne_xy.symm hlt
      exact (hprop.2.mp (le_antisymm hprop.1 hcard_le)).1
  · have hres := firstType_of_primePow_closure hfirst hC.2.2.2.1 hC.2.2.2.2.1
      (by omega : 0 ≤ r - 2) hC.2.2.2.2.2 (by simpa using hC.card_eq)
    have hCy_dia : nClass y = diamondClass y := (hres.2.2 y (nRel_refl y)).1
    have hy_npp : ¬ IsPrimePow (orderOf y) := (hres.2.2 y (nRel_refl y)).2.1
    have hy1 : y ≠ 1 := ne_one_of_first_or_second (Or.inl hfirst)
    have hy_gt1 : 1 < orderOf y :=
      Nat.lt_of_le_of_ne (orderOf_pos y) fun h ↦ hy1 (orderOf_eq_one_iff.mp h.symm)
    obtain ⟨q, hq, hqdvd⟩ := Nat.exists_prime_and_dvd hy_gt1.ne'
    have hq_ne_y : q ≠ orderOf y := fun heq ↦ hy_npp (heq ▸ hq.isPrimePow)
    obtain ⟨⟨x, hx_in⟩, hx_ord⟩ := exists_orderOf_eq_of_isCyclic (G := Subgroup.zpowers y)
      (d := q) ((Nat.card_zpowers y).symm ▸ hqdvd)
    have hx_ord' : orderOf x = q := by simpa using hx_ord
    have hx1 : x ≠ 1 := fun h ↦ by rw [h, orderOf_one] at hx_ord'; have := hq.two_le; omega
    have hx_not_C : x ∉ nClass y := fun hxC ↦ by
      rw [hCy_dia, mem_diamondClass_iff, diamondRel_iff_zpowers_eq] at hxC
      have heq := congrArg (fun H : Subgroup G ↦ Nat.card H) hxC
      rw [Nat.card_zpowers, Nat.card_zpowers, hx_ord'] at heq
      exact hq_ne_y heq.symm
    have hx_out : x ∈ (closureN (nClass y))ᶜ := fun hmem ↦ by
      rw [hC.2.2.1, Set.mem_insert_iff] at hmem; exact hmem.elim hx1 hx_not_C
    have hlt_zp : Subgroup.zpowers x < Subgroup.zpowers y :=
      lt_of_le_of_ne (Subgroup.zpowers_le.mpr hx_in) fun heq ↦
        hx_not_C (hN_y.nClass_eq (diamondRel_le_nRel
          (diamondRel_iff_zpowers_eq.mpr heq.symm)) ▸ nRel_refl x)
    have hx_type := type_of_ne_star
      (nClass_ne_universalVerts_iff_not_mem.mpr (by rw [hS]; exact hx1))
    have hne_xy : nClass x ≠ nClass y := fun heq ↦ hx_not_C (heq ▸ nRel_refl x)
    exact ⟨x, hx_out, (card_nClass_le_of_zpowers_lt hx_type hy_type hne_xy hlt_zp).1,
      ⟨fun h ↦ hx_not_C (h ▸ nRel_refl y), Or.inl hx_in⟩⟩

end CriticalRecognition

/-! ### 3. Cameron's Reconstruction Theorem -/

section ReconstructionTheorem

private lemma iso_universalVerts_image {V₁ V₂ : Type*} {Γ₁ : SimpleGraph V₁} {Γ₂ : SimpleGraph V₂}
    (ψ : Γ₁ ≃g Γ₂) : ψ '' Γ₁.universalVerts = Γ₂.universalVerts := by
  ext y; simp only [Set.mem_image, mem_universalVerts_iff]
  refine ⟨?_, fun hy ↦ ⟨ψ.symm y, fun x hx ↦ ?_, ψ.apply_symm_apply y⟩⟩
  · rintro ⟨x, hx, rfl⟩ w hw
    rw [← ψ.apply_symm_apply w, ψ.map_adj_iff]
    exact hx (ψ.symm w) fun h ↦ hw (by rw [h, ψ.apply_symm_apply])
  · rw [← ψ.map_adj_iff, ψ.apply_symm_apply]
    exact hy (ψ x) fun h ↦ hx (ψ.injective (by rw [← h, ψ.apply_symm_apply])).symm

private lemma iso_apply_one_eq_one {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (ψ : Group.powerGraph G₁ ≃g Group.powerGraph G₂)
    (hS₂ : (Group.powerGraph G₂).universalVerts = {1}) : ψ 1 = 1 := by
  have h1 : (1 : G₁) ∈ (Group.powerGraph G₁).universalVerts :=
    nClass_one_eq_universalVerts (G := G₁) ▸ nRel_refl (1 : G₁)
  have h2 : ψ 1 ∈ (Group.powerGraph G₂).universalVerts := iso_universalVerts_image ψ ▸ ⟨1, h1, rfl⟩
  rwa [hS₂, Set.mem_singleton_iff] at h2

private lemma iso_commonClosedNeighborSet_image {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (ψ : Group.powerGraph G₁ ≃g Group.powerGraph G₂) (X : Set G₁) :
    ψ '' commonClosedNeighborSet (Group.powerGraph G₁) X =
      commonClosedNeighborSet (Group.powerGraph G₂) (ψ '' X) := by
  ext w; simp only [Set.mem_image, mem_commonClosedNeighborSet_iff]
  refine ⟨?_, fun h ↦ ⟨ψ.symm w, fun x hx ↦ ?_, ψ.apply_symm_apply w⟩⟩
  · rintro ⟨z, hz, rfl⟩ y ⟨x, hx, rfl⟩
    rw [(iso_closedNeighborSet_image ψ x).1]; exact ⟨z, hz x hx, rfl⟩
  · have hw := h (ψ x) ⟨x, hx, rfl⟩; rw [(iso_closedNeighborSet_image ψ x).1] at hw
    obtain ⟨z, hz, hzw⟩ := hw
    exact ψ.injective (hzw.trans (ψ.apply_symm_apply w).symm) ▸ hz

private lemma iso_closureN_image {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (ψ : Group.powerGraph G₁ ≃g Group.powerGraph G₂) (X : Set G₁) :
    ψ '' closureN X = closureN (ψ '' X) := by
  rw [closureN_def, closureN_def, iso_commonClosedNeighborSet_image,
    iso_commonClosedNeighborSet_image]

private lemma iso_symm_image {V₁ V₂ : Type*} {Γ₁ : SimpleGraph V₁} {Γ₂ : SimpleGraph V₂}
    (ψ : Γ₁ ≃g Γ₂) (C : Set V₁) : ψ.symm '' (ψ '' C) = C := by
  ext x; simp only [Set.mem_image]
  refine ⟨fun ⟨y, ⟨z, hz, hy⟩, hx⟩ ↦ ?_, fun hx ↦ ⟨ψ x, ⟨x, hx, rfl⟩, ψ.symm_apply_apply x⟩⟩
  have hzx : z = x := ψ.injective (by rw [hy, ← hx, ψ.apply_symm_apply])
  exact hzx ▸ hz

private lemma iso_isNClass {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (ψ : Group.powerGraph G₁ ≃g Group.powerGraph G₂) {C : Set G₁} (hC : IsNClass C) :
    IsNClass (ψ '' C) := by
  obtain ⟨x, rfl⟩ := hC; exact ⟨ψ x, (iso_nClass_image ψ x).1.symm⟩

private lemma iso_ne_universalVerts {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (ψ : Group.powerGraph G₁ ≃g Group.powerGraph G₂) {C : Set G₁}
    (hne : C ≠ (Group.powerGraph G₁).universalVerts) :
    ψ '' C ≠ (Group.powerGraph G₂).universalVerts := fun h ↦
  hne (Set.image_injective.mpr ψ.injective (h.trans (iso_universalVerts_image ψ).symm))

private lemma iso_isCriticalClassWith {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (ψ : Group.powerGraph G₁ ≃g Group.powerGraph G₂)
    (hS₂ : (Group.powerGraph G₂).universalVerts = {1}) {C : Set G₁} {p r : ℕ}
    (hcrit : IsCriticalClassWith C p r) : IsCriticalClassWith (ψ '' C) p r := by
  obtain ⟨hN, hne, hhat, hp, hr, hcard⟩ := hcrit
  refine ⟨iso_isNClass ψ hN, iso_ne_universalVerts ψ hne, ?_, hp, hr, ?_⟩
  · rw [← iso_closureN_image ψ C, hhat, Set.image_insert_eq, iso_apply_one_eq_one ψ hS₂]
  · rw [← iso_closureN_image ψ C, Nat.card_image_of_injective ψ.injective, hcard]

private lemma iso_isCriticalClass_iff {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (ψ : Group.powerGraph G₁ ≃g Group.powerGraph G₂)
    (hS₁ : (Group.powerGraph G₁).universalVerts = {1})
    (hS₂ : (Group.powerGraph G₂).universalVerts = {1}) {C : Set G₁} :
    IsCriticalClass (ψ '' C) ↔ IsCriticalClass C :=
  ⟨fun ⟨p, r, hcrit⟩ ↦ ⟨p, r, iso_symm_image ψ C ▸ iso_isCriticalClassWith ψ.symm hS₁ hcrit⟩,
    fun ⟨p, r, hcrit⟩ ↦ ⟨p, r, iso_isCriticalClassWith ψ hS₂ hcrit⟩⟩

private lemma iso_isFirstType_mp {G₁ G₂ : Type*} [Group G₁] [Group G₂] [Finite G₁] [Finite G₂]
    (ψ : Group.powerGraph G₁ ≃g Group.powerGraph G₂)
    (hS₁ : (Group.powerGraph G₁).universalVerts = {1})
    (hS₂ : (Group.powerGraph G₂).universalVerts = {1})
    {C : Set G₁} (h1 : IsFirstType C) : IsFirstType (ψ '' C) := by
  have hN := h1.1; have hne := h1.2.1
  have hN' := iso_isNClass ψ hN; have hne' := iso_ne_universalVerts ψ hne
  by_cases hcrit : IsCriticalClass C
  · obtain ⟨y, hy⟩ := hN.nonempty
    have hCy : C = nClass y := hN.nClass_eq hy
    have hC'y : ψ '' C = nClass (ψ y) := (iso_nClass_image ψ y).1 ▸ congrArg (ψ '' ·) hCy
    have hcrit' : IsCriticalClass (nClass (ψ y)) :=
      hC'y ▸ (iso_isCriticalClass_iff ψ hS₁ hS₂).mpr hcrit
    obtain ⟨x, hx_out, hcard_le, hadj⟩ :=
      (criticalClass_firstType_iff_exists_adj_outside hS₁ (hCy ▸ hcrit)).mpr (hCy ▸ h1)
    have hx_out' : ψ x ∈ (closureN (nClass (ψ y)))ᶜ := fun hmem ↦ by
      rw [← hC'y, ← iso_closureN_image ψ C] at hmem
      obtain ⟨z, hz, hzx⟩ := hmem; exact hx_out (hCy ▸ (ψ.injective hzx ▸ hz))
    have hcard_le' : Nat.card (nClass (ψ x)) ≤ Nat.card (nClass (ψ y)) := by
      rw [(iso_nClass_image ψ x).1, ← hC'y, hCy]
      rwa [Nat.card_image_of_injective ψ.injective, Nat.card_image_of_injective ψ.injective]
    exact hC'y ▸ (criticalClass_firstType_iff_exists_adj_outside hS₂ hcrit').mp
      ⟨ψ x, hx_out', hcard_le', ψ.map_adj_iff.mpr hadj⟩
  · rcases nClass_trichotomy hN' with h1' | ⟨p, r, s, h2'⟩ | hstar'
    · exact h1'
    · exfalso; have hcard' := h2'.card_eq
      have hhat : Nat.card (closureN C) = p ^ r := by
        rw [← Nat.card_image_of_injective ψ.injective (closureN C), iso_closureN_image]
        exact hcard'.2
      have hcard : Nat.card C = p ^ r - p ^ s := by
        rw [← Nat.card_image_of_injective ψ.injective C]; exact hcard'.1
      have hres := firstType_of_primePow_closure h1 h2'.2.1 h2'.2.2.1 h2'.2.2.2.1 hhat hcard
      exact hcrit ⟨p, r, hN, hne, hres.1, h2'.2.1, h2'.2.2.1, hhat⟩
    · exact (hne' hstar').elim

private lemma iso_isFirstType_iff {G₁ G₂ : Type*} [Group G₁] [Group G₂] [Finite G₁] [Finite G₂]
    (ψ : Group.powerGraph G₁ ≃g Group.powerGraph G₂)
    (hS₁ : (Group.powerGraph G₁).universalVerts = {1})
    (hS₂ : (Group.powerGraph G₂).universalVerts = {1}) {C : Set G₁} :
    IsFirstType (ψ '' C) ↔ IsFirstType C :=
  ⟨fun h1' ↦ iso_symm_image ψ C ▸ iso_isFirstType_mp ψ.symm hS₂ hS₁ h1',
    iso_isFirstType_mp ψ hS₁ hS₂⟩

private lemma iso_isSecondTypeWith_mp {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    [Finite G₁] [Finite G₂] (ψ : Group.powerGraph G₁ ≃g Group.powerGraph G₂)
    (hS₁ : (Group.powerGraph G₁).universalVerts = {1})
    (hS₂ : (Group.powerGraph G₂).universalVerts = {1})
    {C : Set G₁} {p r s : ℕ} (h2 : IsSecondTypeWith C p r s) :
    IsSecondTypeWith (ψ '' C) p r s := by
  have ⟨hN, hp, hr, hs, _⟩ := h2
  have hne := h2.ne_universalVerts
  have hn1' : ¬ IsFirstType (ψ '' C) :=
    (iso_isFirstType_iff ψ hS₁ hS₂).not.mpr fun h1 ↦ isFirstType_not_isSecondType h1 ⟨p, r, s, h2⟩
  rcases nClass_trichotomy (iso_isNClass ψ hN) with h1' | ⟨p', r', s', h2'⟩ | hstar'
  · exact (hn1' h1').elim
  · have ⟨_, hp', hr', hs', _⟩ := h2'
    have hcard := h2.card_eq; have hcard' := h2'.card_eq
    have heq_hat : p ^ r = p' ^ r' := by
      rw [← hcard.2, ← hcard'.2, ← iso_closureN_image ψ C,
        Nat.card_image_of_injective ψ.injective]
    have heq_c : p ^ r - p ^ s = p' ^ r' - p' ^ s' := by
      rw [← hcard.1, ← hcard'.1, Nat.card_image_of_injective ψ.injective]
    obtain ⟨hp_eq, hr_eq⟩ := (prime_pow_eq_prime_pow_iff hp hp' (by omega)).mp heq_hat
    subst hp_eq hr_eq
    have hps_le : p ^ s ≤ p ^ r := Nat.pow_le_pow_right hp.pos (by omega)
    have hps'_le : p ^ s' ≤ p ^ r := Nat.pow_le_pow_right hp.pos (by omega)
    have hpow_eq : p ^ s = p ^ s' := by omega
    exact (Nat.pow_right_injective hp.two_le hpow_eq) ▸ h2'
  · exact (iso_ne_universalVerts ψ hne hstar').elim

private lemma card_orderOf_layer_of_mem {G : Type*} [Group G] [Finite G]
    {A : Set G} {p r s i : ℕ} (hA : IsSecondTypeWith A p r s) (hi1 : s + 1 ≤ i) (hi2 : i ≤ r) :
    Nat.card {z : A // orderOf z.1 = p ^ i} = Nat.totient (p ^ i) := by
  have himg : p ^ i ∈ orderOf '' A := by
    rw [(propC_y_diamondClasses hA).2.2]
    exact ⟨i, Set.mem_Icc.mpr ⟨hi1, hi2⟩, rfl⟩
  obtain ⟨z₀, hz₀, hz₀_ord⟩ := himg
  have hdia_eq : {z : A // orderOf z.1 = p ^ i} ≃ diamondClass z₀ :=
    { toFun := fun ⟨⟨z, hzA⟩, hzk⟩ ↦ ⟨z, by
        rw [← nClass_inter_sameOrderClass_eq_diamondClass (nRel_refl z₀), ← hA.1.nClass_eq hz₀]
        exact ⟨hzA, hz₀_ord.trans hzk.symm⟩⟩
      invFun := fun ⟨w, hw⟩ ↦ ⟨⟨w, hA.1.nClass_eq hz₀ ▸ diamondRel_le_nRel hw⟩, by
        rw [mem_diamondClass_iff, diamondRel_iff_zpowers_eq] at hw
        rw [← Nat.card_zpowers w, ← hw, Nat.card_zpowers, hz₀_ord]⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [Nat.card_congr hdia_eq, card_diamondClass_eq_totient, hz₀_ord]

private lemma exists_orderOf_equiv_of_isSecondTypeWith {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    [Finite G₁] [Finite G₂] {C : Set G₁} {C' : Set G₂} {p r s : ℕ}
    (hC : IsSecondTypeWith C p r s) (hC' : IsSecondTypeWith C' p r s) :
    ∃ e : C ≃ C', ∀ z : C, orderOf (e z).1 = orderOf z.1 := by
  have heq_card : ∀ k : ℕ,
      Nat.card {z : C // orderOf z.1 = k} = Nat.card {w : C' // orderOf w.1 = k} := fun k ↦ by
    by_cases hk : ∃ i : ℕ, s + 1 ≤ i ∧ i ≤ r ∧ k = p ^ i
    · obtain ⟨i, hi1, hi2, rfl⟩ := hk
      rw [card_orderOf_layer_of_mem hC hi1 hi2, card_orderOf_layer_of_mem hC' hi1 hi2]
    · have : IsEmpty {z : C // orderOf z.1 = k} := ⟨fun ⟨⟨z, hz⟩, hzk⟩ ↦ by
        obtain ⟨i, hi1, hi2, hzi⟩ := hC.orderOf_eq_pow_of_mem hz; exact hk ⟨i, hi1, hi2, hzk ▸ hzi⟩⟩
      have : IsEmpty {w : C' // orderOf w.1 = k} := ⟨fun ⟨⟨w, hw⟩, hwk⟩ ↦ by
        obtain ⟨i, hi1, hi2, hwi⟩ := hC'.orderOf_eq_pow_of_mem hw
        exact hk ⟨i, hi1, hi2, hwk ▸ hwi⟩⟩
      simp
  let f : ∀ k : ℕ, {z : C // orderOf z.1 = k} ≃ {w : C' // orderOf w.1 = k} :=
    fun k ↦ Classical.choice (Finite.card_eq.mp (heq_card k))
  exact ⟨(Equiv.sigmaFiberEquiv (fun z : C ↦ orderOf z.1)).symm.trans
    ((Equiv.sigmaCongrRight f).trans (Equiv.sigmaFiberEquiv (fun w : C' ↦ orderOf w.1))),
    fun z ↦ (f (orderOf z.1) ⟨z, rfl⟩).2⟩

private noncomputable def chooseSecondTypeEquiv {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    [Finite G₁] [Finite G₂] (ψ : Group.powerGraph G₁ ≃g Group.powerGraph G₂)
    (hS₁ : (Group.powerGraph G₁).universalVerts = {1})
    (hS₂ : (Group.powerGraph G₂).universalVerts = {1})
    {C : Set G₁} (h2 : IsSecondType C) :
    {e : C ≃ (ψ '' C) // ∀ z : C, orderOf (e z).1 = orderOf z.1} := by
  classical
  let p := Classical.choose h2
  let r := Classical.choose (Classical.choose_spec h2)
  let s := Classical.choose (Classical.choose_spec (Classical.choose_spec h2))
  have hC : IsSecondTypeWith C p r s :=
    Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h2))
  let hex := exists_orderOf_equiv_of_isSecondTypeWith hC (iso_isSecondTypeWith_mp ψ hS₁ hS₂ hC)
  exact ⟨Classical.choose hex, Classical.choose_spec hex⟩

private lemma card_diamondClass_eq_of_diamond_equiv {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (Φ : G₁ ≃ G₂) (hΦ_dia : ∀ x y : G₁, diamondRel G₁ x y ↔ diamondRel G₂ (Φ x) (Φ y))
    (u : G₁) : Nat.card (diamondClass (Φ u)) = Nat.card (diamondClass u) :=
  (Nat.card_congr
    { toFun := fun ⟨v, hv⟩ ↦ ⟨Φ v, (hΦ_dia u v).mp hv⟩
      invFun := fun ⟨w, hw⟩ ↦ ⟨Φ.symm w, (hΦ_dia u (Φ.symm w)).mpr
        (by simpa [Φ.apply_symm_apply] using hw)⟩
      left_inv := fun ⟨v, _⟩ ↦ Subtype.ext (Φ.symm_apply_apply v)
      right_inv := fun ⟨w, _⟩ ↦ Subtype.ext (Φ.apply_symm_apply w) }).symm

private lemma diamondRel_iff_orderOf_eq_of_nRel {G : Type*} [Group G] [Finite G] {x y : G}
    (hxy : nRel G x y) : diamondRel G x y ↔ orderOf x = orderOf y := by
  have heq := nClass_inter_sameOrderClass_eq_diamondClass (nRel_refl x)
  have hm : y ∈ nClass x ∩ sameOrderClass x ↔ y ∈ diamondClass x := by rw [heq]
  simpa [mem_nClass_iff.mpr hxy, mem_sameOrderClass_iff, eq_comm] using hm.symm

private lemma orderOf_eq_two_iff_ne_one_and_card_diamond_eq_one {H : Type*} [Group H] [Finite H]
    (u : H) : orderOf u = 2 ↔ u ≠ 1 ∧ Nat.card (diamondClass u) = 1 := by
  rw [card_diamondClass_eq_one_iff]
  exact ⟨fun h ↦ ⟨fun h1 ↦ by rw [h1, orderOf_one] at h; omega, Or.inr h⟩,
    fun ⟨hne1, h⟩ ↦ h.resolve_left hne1⟩

private lemma directedPowerGraph_adj_of_powerGraphIso_diamond_inv
    {G₁ G₂ : Type*} [Group G₁] [Group G₂] [Finite G₁] [Finite G₂]
    (Φ : Group.powerGraph G₁ ≃g Group.powerGraph G₂) (hΦ1 : Φ 1 = 1)
    (hΦ_dia : ∀ x y : G₁, diamondRel G₁ x y ↔ diamondRel G₂ (Φ x) (Φ y))
    (hΦ_inv : ∀ z : G₁, orderOf (Φ z) = 2 ↔ orderOf z = 2)
    {x y : G₁} (hadj : (directedPowerGraph G₁).Adj x y) :
    (directedPowerGraph G₂).Adj (Φ x) (Φ y) := by
  have hne : Φ x ≠ Φ y := fun h ↦ hadj.1 (Φ.injective h)
  have hpg : (Group.powerGraph G₂).Adj (Φ x) (Φ y) :=
    Φ.map_adj_iff.mpr (powerGraph_adj_iff_directedPowerGraph_adj.mpr (Or.inl hadj))
  by_cases hdia : diamondRel G₁ x y
  · exact directedPowerGraph_diamondClass_complete (diamondRel_refl (Φ x))
      ((hΦ_dia x y).mp hdia) hne
  · have hndia2 : ¬ diamondRel G₂ (Φ x) (Φ y) := fun h ↦ hdia ((hΦ_dia x y).mpr h)
    have hcard_eq : ∀ u : G₁, Nat.card (diamondClass (Φ u)) = Nat.card (diamondClass u) :=
      fun u ↦ card_diamondClass_eq_of_diamond_equiv Φ.toEquiv hΦ_dia u
    have hphi_dvd : Nat.card (diamondClass y) ∣ Nat.card (diamondClass x) := by
      rw [card_diamondClass_eq_totient, card_diamondClass_eq_totient]
      exact (totient_dvd_and_eq_iff_of_dvd (orderOf_pos y) (orderOf_pos x)
        (orderOf_dvd_of_mem_zpowers hadj.2)).1
    have hpos_x : 0 < Nat.card (diamondClass x) := by
      rw [card_diamondClass_eq_totient]; exact Nat.totient_pos.mpr (orderOf_pos x)
    rcases lt_or_eq_of_le (Nat.le_of_dvd hpos_x hphi_dvd) with hlt | heq
    · exact diamondClass_arcs_of_card_gt hndia2 hpg
        (by rw [hcard_eq y, hcard_eq x]; exact hlt)
        (diamondRel_refl (Φ x)) (diamondRel_refl (Φ y))
    · by_cases h1 : Nat.card (diamondClass x) = 1
      · rcases diamondClass_arcs_of_card_eq_one hdia
            (powerGraph_adj_iff_directedPowerGraph_adj.mpr (Or.inl hadj)) h1 (heq ▸ h1) with
          ⟨hx2, rfl, _⟩ | ⟨_, rfl, _⟩
        · have hx2' : orderOf (Φ x) = 2 := (hΦ_inv x).mpr hx2
          rw [hΦ1]
          exact directedPowerGraph_adj_one_right.mpr
            fun h ↦ by rw [h, orderOf_one] at hx2'; omega
        · exact (hadj.1 (Subgroup.mem_bot.mp
            (Subgroup.zpowers_one_eq_bot (G := G₁) ▸ hadj.2)).symm).elim
      · have hpg1 := powerGraph_adj_iff_directedPowerGraph_adj.mpr (Or.inl hadj)
        obtain ⟨z, hz2, hxz⟩ : ∃ z : G₁, orderOf z = 2 ∧ (directedPowerGraph G₁).Adj x z := by
          rcases diamondClass_arcs_of_card_eq_gt_one hdia hpg1 h1 heq.symm with
            ⟨_, hex, _⟩ | ⟨harcs, _, _⟩
          · exact hex x (diamondRel_refl x)
          · exact ((diamondClass_arcs_uniform hdia hadj
              (diamondRel_refl x) (diamondRel_refl y)).2
              (harcs y (diamondRel_refl y) x (diamondRel_refl x))).elim
        rcases diamondClass_arcs_of_card_eq_gt_one hndia2 hpg
            (by rw [hcard_eq x]; exact h1) (by rw [hcard_eq x, hcard_eq y, heq]) with
          ⟨harcs, _, _⟩ | ⟨_, _, hno⟩
        · exact harcs (Φ x) (diamondRel_refl (Φ x)) (Φ y) (diamondRel_refl (Φ y))
        · exact (hno (Φ x) (diamondRel_refl (Φ x)) (Φ z) ((hΦ_inv z).mpr hz2)
            (Φ.map_adj_iff.mpr (powerGraph_adj_iff_directedPowerGraph_adj.mpr (Or.inl hxz)))).elim

private lemma quaternion_card_and_primePow {G : Type*} [Group G] {k : ℕ} (hk : 1 ≤ k)
    (e : G ≃* QuaternionGroup (2 ^ k)) :
    8 ≤ Nat.card G ∧ IsPrimePow (Nat.card G) := by
  have hc : Nat.card G = 4 * 2 ^ k :=
    (Nat.card_congr e.toEquiv).trans (QuaternionGroup.nat_card (2 ^ k))
  have h2k : 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) hk
  refine ⟨by omega, ?_⟩
  rw [hc, show (4 : ℕ) * 2 ^ k = 2 ^ (k + 2) by ring]
  exact Nat.prime_two.isPrimePow.pow (by omega)

/-- **Theorem (`\label{UPG-DPG}`, Cameron 2010 Theorem 2)**: if two finite groups `G₁` and `G₂`
have isomorphic undirected power graphs `Group.powerGraph G₁ ≃g Group.powerGraph G₂`, then they
have isomorphic directed power graphs `(directedPowerGraph G₁).Iso (directedPowerGraph G₂)`. -/
theorem powerGraphIso_implies_directedPowerGraphIso {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    [Finite G₁] [Finite G₂] (hiso : Nonempty (Group.powerGraph G₁ ≃g Group.powerGraph G₂)) :
    Nonempty ((directedPowerGraph G₁).Iso (directedPowerGraph G₂)) := by
  classical
  obtain ⟨ψ⟩ := hiso
  have hcardG : Nat.card G₁ = Nat.card G₂ := Nat.card_congr ψ.toEquiv
  have hcardS : Nat.card ((Group.powerGraph G₁).universalVerts) =
      Nat.card ((Group.powerGraph G₂).universalVerts) := card_universalVerts_eq_of_iso ψ
  by_cases hS_gt : 1 < Nat.card ((Group.powerGraph G₁).universalVerts)
  · have hS₂_gt : 1 < Nat.card ((Group.powerGraph G₂).universalVerts) := hcardS ▸ hS_gt
    rcases universalVerts_classify hS_gt with
      ⟨_, hpp₁, hS₁_eq⟩ | ⟨_, hnpp₁, _⟩ | ⟨_, ⟨k₁, hk₁, ⟨e₁⟩⟩, _, _⟩ <;>
    rcases universalVerts_classify hS₂_gt with
      ⟨_, hpp₂, hS₂_eq⟩ | ⟨_, hnpp₂, _⟩ | ⟨_, ⟨k₂, hk₂, ⟨e₂⟩⟩, _, _⟩
    · exact ⟨mulEquiv_directedPowerGraphIso (mulEquivOfCyclicCardEq hcardG)⟩
    · exact (hnpp₂ (hcardG ▸ hpp₁)).elim
    · have := (quaternion_card_and_primePow hk₂ e₂).1
      have : Nat.card ((Group.powerGraph G₁).universalVerts) = Nat.card G₁ := by
        rw [hS₁_eq]; exact Nat.card_congr (Equiv.Set.univ G₁)
      omega
    · exact (hnpp₁ (hcardG.symm ▸ hpp₂)).elim
    · exact ⟨mulEquiv_directedPowerGraphIso (mulEquivOfCyclicCardEq hcardG)⟩
    · exact (hnpp₁ (hcardG.symm ▸ (quaternion_card_and_primePow hk₂ e₂).2)).elim
    · have := (quaternion_card_and_primePow hk₁ e₁).1
      have : Nat.card ((Group.powerGraph G₂).universalVerts) = Nat.card G₂ := by
        rw [hS₂_eq]; exact Nat.card_congr (Equiv.Set.univ G₂)
      omega
    · exact (hnpp₂ (hcardG ▸ (quaternion_card_and_primePow hk₁ e₁).2)).elim
    · have hc₁ : Nat.card G₁ = 4 * 2 ^ k₁ :=
        (Nat.card_congr e₁.toEquiv).trans (QuaternionGroup.nat_card (2 ^ k₁))
      have hc₂ : Nat.card G₂ = 4 * 2 ^ k₂ :=
        (Nat.card_congr e₂.toEquiv).trans (QuaternionGroup.nat_card (2 ^ k₂))
      have hk_eq : k₁ = k₂ := Nat.pow_right_injective (by decide) (by omega : 2 ^ k₁ = 2 ^ k₂)
      subst hk_eq; exact ⟨mulEquiv_directedPowerGraphIso (e₁.trans e₂.symm)⟩
  · have hpos₁ : 0 < Nat.card ((Group.powerGraph G₁).universalVerts) :=
      Nat.card_pos_iff.mpr ⟨⟨⟨1, nClass_one_eq_universalVerts (G := G₁) ▸ nRel_refl (1 : G₁)⟩⟩,
        Subtype.finite⟩
    have hS₁ : (Group.powerGraph G₁).universalVerts = {1} :=
      universalVerts_eq_singleton_one_iff_card_eq_one.mpr (by omega)
    have hS₂ : (Group.powerGraph G₂).universalVerts = {1} :=
      universalVerts_eq_singleton_one_iff_card_eq_one.mpr (by omega)
    let qψ : Quotient (nSetoid G₁) ≃ Quotient (nSetoid G₂) :=
      Quotient.congr ψ.toEquiv fun x y ↦ by
        change nRel G₁ x y ↔ nRel G₂ (ψ x) (ψ y)
        simp only [nRel_def, (iso_closedNeighborSet_image ψ x).1,
          (iso_closedNeighborSet_image ψ y).1]
        exact ⟨fun h ↦ congrArg (ψ '' ·) h, fun h ↦ Set.image_injective.mpr ψ.injective h⟩
    let C₁ : Quotient (nSetoid G₁) → Set G₁ :=
      fun q ↦ {x : G₁ | (⟦x⟧ : Quotient (nSetoid G₁)) = q}
    let C₂ : Quotient (nSetoid G₁) → Set G₂ :=
      fun q ↦ {y : G₂ | (⟦y⟧ : Quotient (nSetoid G₂)) = qψ q}
    have hC₁_eq : ∀ x : G₁, C₁ ⟦x⟧ = nClass x := fun x ↦ by
      ext z; change (⟦z⟧ : Quotient (nSetoid G₁)) = ⟦x⟧ ↔ nRel G₁ x z
      rw [Quotient.eq]; exact ⟨fun h ↦ nRel_symm h, fun h ↦ nRel_symm h⟩
    have hC₂_eq : ∀ q : Quotient (nSetoid G₁), ψ '' C₁ q = C₂ q := fun q ↦ by
      ext w; simp only [Set.mem_image, C₁, C₂, Set.mem_ofPred_eq]
      refine ⟨?_, fun hw ↦ ⟨ψ.symm w, ?_, ψ.apply_symm_apply w⟩⟩
      · rintro ⟨x, hx, rfl⟩; change qψ ⟦x⟧ = qψ q; rw [hx]
      · apply qψ.injective
        change (⟦ψ (ψ.symm w)⟧ : Quotient (nSetoid G₂)) = qψ q
        simpa [ψ.apply_symm_apply] using hw
    let eClass : ∀ q : Quotient (nSetoid G₁), C₁ q ≃ C₂ q := fun q ↦
      if h2 : IsSecondType (C₁ q) then
        (chooseSecondTypeEquiv ψ hS₁ hS₂ h2).1.trans
          { toFun := fun ⟨y, hy⟩ ↦ ⟨y, hC₂_eq q ▸ hy⟩
            invFun := fun ⟨y, hy⟩ ↦ ⟨y, (hC₂_eq q).symm ▸ hy⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
      else
        { toFun := fun ⟨x, hx⟩ ↦ ⟨ψ x, hC₂_eq q ▸ ⟨x, hx, rfl⟩⟩
          invFun := fun ⟨y, hy⟩ ↦ ⟨ψ.symm y, by
            rw [← hC₂_eq q] at hy; obtain ⟨x, hx, hxy⟩ := hy
            exact ψ.injective (hxy.trans (ψ.apply_symm_apply y).symm) ▸ hx⟩
          left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (ψ.symm_apply_apply x)
          right_inv := fun ⟨y, _⟩ ↦ Subtype.ext (ψ.apply_symm_apply y) }
    let Φ_eq : G₁ ≃ G₂ :=
      (Equiv.sigmaFiberEquiv (fun x : G₁ ↦ (⟦x⟧ : Quotient (nSetoid G₁)))).symm.trans
        ((Equiv.sigmaCongr qψ eClass).trans
          (Equiv.sigmaFiberEquiv (fun y : G₂ ↦ (⟦y⟧ : Quotient (nSetoid G₂)))))
    have hΦ_nRel : ∀ x : G₁, nRel G₂ (ψ x) (Φ_eq x) := fun x ↦ by
      have hmem : Φ_eq x ∈ C₂ ⟦x⟧ := (eClass ⟦x⟧ ⟨x, rfl⟩).2
      change (⟦Φ_eq x⟧ : Quotient (nSetoid G₂)) = qψ ⟦x⟧ at hmem
      exact Quotient.exact hmem.symm
    have hΦ_not2 : ∀ x : G₁, ¬ IsSecondType (nClass x) → Φ_eq x = ψ x := fun x hn2 ↦ by
      have hn2' : ¬ IsSecondType (C₁ ⟦x⟧) := by rwa [hC₁_eq x]
      change (eClass ⟦x⟧ ⟨x, rfl⟩).1 = ψ x
      dsimp only [eClass]; split_ifs; rfl
    have hΦ_ord2 : ∀ x : G₁, IsSecondType (nClass x) → orderOf (Φ_eq x) = orderOf x :=
      fun x h2 ↦ by
        have h2' : IsSecondType (C₁ ⟦x⟧) := by rwa [hC₁_eq x]
        change orderOf (eClass ⟦x⟧ ⟨x, rfl⟩).1 = orderOf x
        dsimp only [eClass]; split_ifs
        exact (chooseSecondTypeEquiv ψ hS₁ hS₂ h2').2 ⟨x, rfl⟩
    let Φ : Group.powerGraph G₁ ≃g Group.powerGraph G₂ :=
      { toEquiv := Φ_eq
        map_rel_iff' := fun {x y} ↦ ⟨fun hadj ↦
          ψ.map_adj_iff.mp (nRel_adj_uniform (nRel_symm (hΦ_nRel x)) (nRel_symm (hΦ_nRel y))
            hadj (fun h ↦ hadj.ne (congrArg Φ_eq (ψ.injective h)))),
          fun hadj ↦ nRel_adj_uniform (hΦ_nRel x) (hΦ_nRel y)
            (ψ.map_adj_iff.mpr hadj) (fun h ↦ hadj.ne (Φ_eq.injective h))⟩ }
    have hΦ1 : Φ 1 = 1 := by
      have hn2 : ¬ IsSecondType (nClass (1 : G₁)) := fun ⟨_, _, _, h2⟩ ↦
        h2.ne_universalVerts nClass_one_eq_universalVerts
      change Φ_eq 1 = 1
      rw [hΦ_not2 1 hn2, iso_apply_one_eq_one ψ hS₂]
    have hΦ_dia : ∀ x y : G₁, diamondRel G₁ x y ↔ diamondRel G₂ (Φ x) (Φ y) := fun x y ↦ by
      have hnrel_iff : nRel G₁ x y ↔ nRel G₂ (Φ x) (Φ y) := by
        have h1 : nRel G₁ x y ↔ nRel G₂ (ψ x) (ψ y) := by
          change (nSetoid G₁).r x y ↔ (nSetoid G₂).r (ψ x) (ψ y)
          rw [← Quotient.eq, ← Quotient.eq]
          exact qψ.injective.eq_iff.symm
        exact h1.trans ⟨fun h ↦ nRel_trans (nRel_symm (hΦ_nRel x)) (nRel_trans h (hΦ_nRel y)),
          fun h ↦ nRel_trans (hΦ_nRel x) (nRel_trans h (nRel_symm (hΦ_nRel y)))⟩
      by_cases hxy : nRel G₁ x y
      · have hxy2 : nRel G₂ (Φ x) (Φ y) := hnrel_iff.mp hxy
        rcases nClass_trichotomy (⟨x, rfl⟩ : IsNClass (nClass x)) with h1 | h2 | hstar
        · have h1' : IsFirstType (nClass (Φ x)) := by
            have heq_img : nClass (Φ x) = ψ '' nClass x := by
              rw [← (iso_nClass_image ψ x).1]
              exact (IsNClass.nClass_eq (⟨ψ x, rfl⟩ : IsNClass _) (hΦ_nRel x)).symm
            rw [heq_img]; exact iso_isFirstType_mp ψ hS₁ hS₂ h1
          have hd1 : diamondRel G₁ x y := by
            rw [← mem_diamondClass_iff,
              ← (isFirstType_eq_nClass_and_diamondClass h1 (nRel_refl x)).2]
            exact hxy
          have hd2 : diamondRel G₂ (Φ x) (Φ y) := by
            rw [← mem_diamondClass_iff,
              ← (isFirstType_eq_nClass_and_diamondClass h1' (nRel_refl (Φ x))).2]
            exact hxy2
          exact ⟨fun _ ↦ hd2, fun _ ↦ hd1⟩
        · have hy2 : IsSecondType (nClass y) :=
            (IsNClass.nClass_eq (⟨x, rfl⟩ : IsNClass (nClass x)) hxy) ▸ h2
          have hord_x : orderOf (Φ x) = orderOf x := hΦ_ord2 x h2
          have hord_y : orderOf (Φ y) = orderOf y := hΦ_ord2 y hy2
          rw [diamondRel_iff_orderOf_eq_of_nRel hxy, diamondRel_iff_orderOf_eq_of_nRel hxy2,
            hord_x, hord_y]
        · have hx1 : x = 1 := by
            have hxm : x ∈ (Group.powerGraph G₁).universalVerts := hstar ▸ nRel_refl x
            rwa [hS₁, Set.mem_singleton_iff] at hxm
          have hy1 : y = 1 := by
            have hym : y ∈ (Group.powerGraph G₁).universalVerts := hstar ▸ hxy
            rwa [hS₁, Set.mem_singleton_iff] at hym
          subst hx1 hy1; simp [hΦ1, diamondRel_refl]
      · have hxy2 : ¬ nRel G₂ (Φ x) (Φ y) := fun h ↦ hxy (hnrel_iff.mpr h)
        exact ⟨fun h ↦ (hxy (diamondRel_le_nRel h)).elim,
          fun h ↦ (hxy2 (diamondRel_le_nRel h)).elim⟩
    have hΦ_inv : ∀ z : G₁, orderOf (Φ z) = 2 ↔ orderOf z = 2 := fun z ↦ by
      have hcard_z : Nat.card (diamondClass (Φ z)) = Nat.card (diamondClass z) :=
        card_diamondClass_eq_of_diamond_equiv Φ.toEquiv hΦ_dia z
      have h1_iff : Φ z = 1 ↔ z = 1 := ⟨fun h ↦ Φ.injective (h.trans hΦ1.symm), fun h ↦ h ▸ hΦ1⟩
      simp only [orderOf_eq_two_iff_ne_one_and_card_diamond_eq_one, hcard_z, ne_eq, h1_iff]
    refine ⟨⟨Φ.toEquiv, fun {x y} ↦ ⟨fun hadj ↦ ?_, fun hadj ↦ ?_⟩⟩⟩
    · have hΦ_symm1 : Φ.symm 1 = 1 := Φ.injective (by rw [Φ.apply_symm_apply, hΦ1])
      have hΦ_symm_dia : ∀ u v : G₂, diamondRel G₂ u v ↔ diamondRel G₁ (Φ.symm u) (Φ.symm v) :=
        fun u v ↦ by
          have h := (hΦ_dia (Φ.symm u) (Φ.symm v)).symm
          rwa [Φ.apply_symm_apply, Φ.apply_symm_apply] at h
      have hΦ_symm_inv : ∀ w : G₂, orderOf (Φ.symm w) = 2 ↔ orderOf w = 2 := fun w ↦ by
        have h := (hΦ_inv (Φ.symm w)).symm
        rwa [Φ.apply_symm_apply] at h
      simpa [Φ.symm_apply_apply] using directedPowerGraph_adj_of_powerGraphIso_diamond_inv
        Φ.symm hΦ_symm1 hΦ_symm_dia hΦ_symm_inv hadj
    · exact directedPowerGraph_adj_of_powerGraphIso_diamond_inv Φ hΦ1 hΦ_dia hΦ_inv hadj

end ReconstructionTheorem

/-! ### 4. Worked Reconstruction Examples (Chapter 3.3) -/

section WorkedExamples

private lemma mem_zpowers_sr_iff {n : ℕ} {j : ZMod n} {x : DihedralGroup n} :
    x ∈ Subgroup.zpowers (DihedralGroup.sr j) ↔ x = 1 ∨ x = DihedralGroup.sr j := by
  rw [Subgroup.mem_zpowers_iff]
  refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun h ↦ h.elim (fun h ↦ ⟨0, by simp [h]⟩) (fun h ↦ ⟨1, by simp [h]⟩)⟩
  rw [← zpow_mod_orderOf, DihedralGroup.orderOf_sr, show ((2 : ℕ) : ℤ) = 2 by rfl] at hk
  have h0 := Int.emod_nonneg k (by decide : (2 : ℤ) ≠ 0)
  have h2 := Int.emod_lt_of_pos k (by decide : (0 : ℤ) < 2)
  rcases (by omega : k % (2 : ℤ) = 0 ∨ k % (2 : ℤ) = 1) with h0' | h1'
  · rw [h0', zpow_zero] at hk; exact Or.inl hk.symm
  · rw [h1', zpow_one] at hk; exact Or.inr hk.symm

private lemma not_sr_mem_zpowers_r {n : ℕ} (i j : ZMod n) :
    DihedralGroup.sr j ∉ Subgroup.zpowers (DihedralGroup.r i) := fun hmem ↦ by
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hmem
  rw [DihedralGroup.r_zpow] at hk; cases hk

private lemma dihedral_not_adj_sr {n : ℕ} {i j : ZMod n} (hi : i ≠ 0) :
    ¬ (Group.powerGraph (DihedralGroup n)).Adj (DihedralGroup.r i) (DihedralGroup.sr j) := by
  rintro ⟨_, hmem | hmem⟩
  · rcases mem_zpowers_sr_iff.mp hmem with h1 | hsr
    · exact hi (DihedralGroup.r.inj (h1.trans DihedralGroup.r_zero.symm))
    · cases hsr
  · exact not_sr_mem_zpowers_r i j hmem

private lemma dihedral_closedNeighborSet_sr {n : ℕ} (j : ZMod n) :
    (Group.powerGraph (DihedralGroup n)).closedNeighborSet (DihedralGroup.sr j) =
      {1, DihedralGroup.sr j} := by
  ext x
  simp only [SimpleGraph.mem_closedNeighborSet, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · rcases hx with rfl | ⟨hne, hmem | hmem⟩
    · exact Or.inr rfl
    · cases x with
      | r i => exact (not_sr_mem_zpowers_r i j hmem).elim
      | sr k =>
        rcases mem_zpowers_sr_iff.mp hmem with h1 | hsr
        · cases h1
        · exact (hne hsr).elim
    · exact mem_zpowers_sr_iff.mp hmem
  · rcases hx with rfl | rfl
    · exact Or.inr (Group.powerGraph_adj_one_right.mpr (fun h ↦ by cases h))
    · exact Or.inl rfl

private lemma dihedral_universalVerts_eq_singleton_one {n : ℕ} (hn : 2 ≤ n) :
    (Group.powerGraph (DihedralGroup n)).universalVerts = {1} := by
  have : NeZero n := ⟨by omega⟩
  have h10 : (1 : ZMod n) ≠ 0 := fun h ↦ by
    have hv := congrArg ZMod.val h
    rw [ZMod.val_zero, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega)] at hv; omega
  ext x; simp only [mem_universalVerts_iff, Set.mem_singleton_iff]
  refine ⟨fun hx ↦ ?_, fun hx y hy ↦ by
    rw [hx] at hy ⊢; exact Group.powerGraph_adj_one_left.mpr hy.symm⟩
  cases x with
  | r i =>
    by_cases hi : i = 0
    · exact hi ▸ DihedralGroup.r_zero
    · exact (dihedral_not_adj_sr hi (hx (DihedralGroup.sr 0) fun h ↦ by cases h)).elim
  | sr j =>
    have hne : DihedralGroup.sr j ≠ DihedralGroup.sr (j + 1) := fun h ↦
      h10 (by have := DihedralGroup.sr.inj h; linear_combination -this)
    have hmem : DihedralGroup.sr (j + 1) ∈
        (Group.powerGraph (DihedralGroup n)).closedNeighborSet (DihedralGroup.sr j) :=
      Or.inr (hx (DihedralGroup.sr (j + 1)) hne)
    rw [dihedral_closedNeighborSet_sr, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with h1 | heq
    · cases h1
    · exact (hne heq.symm).elim

private lemma dihedral_sr_nClass {n : ℕ} (hn : 2 ≤ n) (j : ZMod n) :
    nClass (DihedralGroup.sr j) = {DihedralGroup.sr j} ∧
      diamondClass (DihedralGroup.sr j) = {DihedralGroup.sr j} ∧
      IsFirstType (nClass (DihedralGroup.sr j)) ∧
      (directedPowerGraph (DihedralGroup n)).Adj (DihedralGroup.sr j) 1 := by
  have hN : nClass (DihedralGroup.sr j) = {DihedralGroup.sr j} := by
    ext u; simp only [mem_nClass_iff, Set.mem_singleton_iff]
    refine ⟨fun hu ↦ ?_, fun hu ↦ hu ▸ nRel_refl _⟩
    have hmem :
        u ∈ (Group.powerGraph (DihedralGroup n)).closedNeighborSet (DihedralGroup.sr j) := by
      rw [hu]; exact SimpleGraph.self_mem_closedNeighborSet _ u
    rw [dihedral_closedNeighborSet_sr, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with rfl | rfl
    · exfalso
      have hsr : DihedralGroup.sr j ∈ (Group.powerGraph (DihedralGroup n)).universalVerts := by
        rw [← nClass_one_eq_universalVerts]; exact nRel_symm hu
      rw [dihedral_universalVerts_eq_singleton_one hn, Set.mem_singleton_iff] at hsr
      cases hsr
    · rfl
  have hD : diamondClass (DihedralGroup.sr j) = {DihedralGroup.sr j} := by
    ext u; simp only [Set.mem_singleton_iff]
    refine ⟨fun hu ↦ ?_, fun hu ↦ hu ▸ diamondRel_refl _⟩
    have huN : u ∈ nClass (DihedralGroup.sr j) := diamondRel_le_nRel hu
    rwa [hN, Set.mem_singleton_iff] at huN
  have hne_star :
      nClass (DihedralGroup.sr j) ≠ (Group.powerGraph (DihedralGroup n)).universalVerts :=
    fun h ↦ by
      have hmem : DihedralGroup.sr j ∈ (Group.powerGraph (DihedralGroup n)).universalVerts :=
        h ▸ nRel_refl _
      rw [dihedral_universalVerts_eq_singleton_one hn, Set.mem_singleton_iff] at hmem
      cases hmem
  exact ⟨hN, hD, ⟨⟨DihedralGroup.sr j, rfl⟩, hne_star, ⟨DihedralGroup.sr j, by rw [hN, hD]⟩⟩,
    directedPowerGraph_adj_one_right.mpr fun h ↦ by cases h⟩

private lemma dihedral_r_mem_zpowers_r_one {n : ℕ} [NeZero n] (k : ZMod n) :
    DihedralGroup.r k ∈ Subgroup.zpowers (DihedralGroup.r 1 : DihedralGroup n) :=
  ⟨(k.val : ℤ), by
    dsimp only; rw [DihedralGroup.r_one_zpow, Int.cast_natCast, ZMod.natCast_zmod_val]⟩

private lemma dihedral_r_mem_closedNeighborSet_r_iff {n : ℕ} (hn : 1 ≤ n) (i j : ZMod n) :
    DihedralGroup.r j ∈ (Group.powerGraph (DihedralGroup n)).closedNeighborSet (DihedralGroup.r i) ↔
      orderOf (DihedralGroup.r j) ∣ orderOf (DihedralGroup.r i) ∨
        orderOf (DihedralGroup.r i) ∣ orderOf (DihedralGroup.r j) := by
  have : NeZero n := ⟨by omega⟩
  rw [(SimpleGraph.mem_closedNeighborSet _ _ _)]
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · rcases hx with heq | hadj
    · rw [heq]; exact Or.inl dvd_rfl
    · exact hadj.2.elim (fun h ↦ Or.inr (orderOf_dvd_of_mem_zpowers h))
        (fun h ↦ Or.inl (orderOf_dvd_of_mem_zpowers h))
  · by_cases hij : j = i
    · exact Or.inl (hij ▸ rfl)
    · right; refine ⟨fun h ↦ hij (DihedralGroup.r.inj h).symm, ?_⟩
      rcases hx with hji | hij_dvd
      · exact Or.inr (mem_zpowers_of_orderOf_dvd_of_mem_zpowers
          (dihedral_r_mem_zpowers_r_one j) (dihedral_r_mem_zpowers_r_one i) hji)
      · exact Or.inl (mem_zpowers_of_orderOf_dvd_of_mem_zpowers
          (dihedral_r_mem_zpowers_r_one i) (dihedral_r_mem_zpowers_r_one j) hij_dvd)

private lemma zmod15_ord_eq_of_dvd_three_five :
    ∀ i j : ZMod 15, i ≠ 0 → j ≠ 0 →
      (15 / Nat.gcd 15 (5 : ZMod 15).val ∣ 15 / Nat.gcd 15 i.val ∨
          15 / Nat.gcd 15 i.val ∣ 15 / Nat.gcd 15 (5 : ZMod 15).val ↔
        15 / Nat.gcd 15 (5 : ZMod 15).val ∣ 15 / Nat.gcd 15 j.val ∨
          15 / Nat.gcd 15 j.val ∣ 15 / Nat.gcd 15 (5 : ZMod 15).val) →
      (15 / Nat.gcd 15 (3 : ZMod 15).val ∣ 15 / Nat.gcd 15 i.val ∨
          15 / Nat.gcd 15 i.val ∣ 15 / Nat.gcd 15 (3 : ZMod 15).val ↔
        15 / Nat.gcd 15 (3 : ZMod 15).val ∣ 15 / Nat.gcd 15 j.val ∨
          15 / Nat.gcd 15 j.val ∣ 15 / Nat.gcd 15 (3 : ZMod 15).val) →
      15 / Nat.gcd 15 j.val = 15 / Nat.gcd 15 i.val := by
  decide

private lemma zmod15_dvd_five_or_three :
    (∀ j : ZMod 15, (15 / Nat.gcd 15 j.val ∣ 5 ∨ 5 ∣ 15 / Nat.gcd 15 j.val) →
      15 / Nat.gcd 15 j.val = 1 ∨ 15 / Nat.gcd 15 j.val = 5 ∨ 15 / Nat.gcd 15 j.val = 15) ∧
    (∀ j : ZMod 15, (15 / Nat.gcd 15 j.val ∣ 3 ∨ 3 ∣ 15 / Nat.gcd 15 j.val) →
      15 / Nat.gcd 15 j.val = 1 ∨ 15 / Nat.gcd 15 j.val = 3 ∨ 15 / Nat.gcd 15 j.val = 15) := by
  decide

private lemma dihedral15_nClass_r_eq_diamondClass {i : ZMod 15} (hi : i ≠ 0) :
    nClass (DihedralGroup.r i : DihedralGroup 15) =
      diamondClass (DihedralGroup.r i : DihedralGroup 15) := by
  ext u; refine ⟨fun hu ↦ ?_, fun hu ↦ diamondRel_le_nRel hu⟩
  have hu_in : u ∈ (Group.powerGraph (DihedralGroup 15)).closedNeighborSet (DihedralGroup.r i) := by
    rw [hu]; exact SimpleGraph.self_mem_closedNeighborSet _ u
  cases u with
  | sr k =>
    rcases (SimpleGraph.mem_closedNeighborSet _ _ _).mp hu_in with h | hadj
    · cases h
    · exact (dihedral_not_adj_sr hi hadj).elim
  | r j =>
    have hj_ne0 : j ≠ 0 := fun hj0 ↦ by
      have hri : DihedralGroup.r i ∈ (Group.powerGraph (DihedralGroup 15)).universalVerts := by
        rw [← nClass_one_eq_universalVerts]
        change nRel (DihedralGroup 15) 1 (DihedralGroup.r i)
        rw [← DihedralGroup.r_zero, ← hj0]; exact nRel_symm hu
      rw [dihedral_universalVerts_eq_singleton_one (by decide), Set.mem_singleton_iff] at hri
      exact hi (DihedralGroup.r.inj hri)
    have hmem_5 : DihedralGroup.r 5 ∈ (Group.powerGraph (DihedralGroup 15)).closedNeighborSet
        (DihedralGroup.r i) ↔
        DihedralGroup.r 5 ∈ (Group.powerGraph (DihedralGroup 15)).closedNeighborSet
          (DihedralGroup.r j) := by rw [hu]
    have hmem_3 : DihedralGroup.r 3 ∈ (Group.powerGraph (DihedralGroup 15)).closedNeighborSet
        (DihedralGroup.r i) ↔
        DihedralGroup.r 3 ∈ (Group.powerGraph (DihedralGroup 15)).closedNeighborSet
          (DihedralGroup.r j) := by rw [hu]
    rw [dihedral_r_mem_closedNeighborSet_r_iff (by decide),
      dihedral_r_mem_closedNeighborSet_r_iff (by decide)] at hmem_5 hmem_3
    simp only [DihedralGroup.orderOf_r] at hmem_5 hmem_3
    have hord_eq := zmod15_ord_eq_of_dvd_three_five i j hi hj_ne0 hmem_5 hmem_3
    exact diamondRel_iff_zpowers_eq.mpr (zpowers_eq_of_mem_zpowers_of_orderOf_eq
      (dihedral_r_mem_zpowers_r_one i) (dihedral_r_mem_zpowers_r_one j)
      (by simp only [DihedralGroup.orderOf_r, hord_eq]))

private lemma dihedral15_closureN_div {i : ZMod 15} (hi : i ≠ 0) (d : ℕ)
    (hord : orderOf (DihedralGroup.r i : DihedralGroup 15) = d) (hd : d = 5 ∨ d = 3) :
    closureN (nClass (DihedralGroup.r i : DihedralGroup 15)) =
      insert 1 (nClass (DihedralGroup.r i : DihedralGroup 15) ∪
        nClass (DihedralGroup.r 1 : DihedralGroup 15)) := by
  let y : DihedralGroup 15 := DihedralGroup.r 1
  have hy_ord : orderOf y = 15 := DihedralGroup.orderOf_r_one
  have hy_dia := dihedral15_nClass_r_eq_diamondClass (by decide : (1 : ZMod 15) ≠ 0)
  refine Set.Subset.antisymm (fun u hu ↦ ?_) ?_
  · have huN := closureN_nClass_subset ⟨DihedralGroup.r i, rfl⟩ (nRel_refl _) hu
    cases u with
    | sr k =>
      rcases (SimpleGraph.mem_closedNeighborSet _ _ _).mp huN with h | hadj
      · cases h
      · exact (dihedral_not_adj_sr hi hadj).elim
    | r j =>
      rw [dihedral_r_mem_closedNeighborSet_r_iff (by decide), hord, DihedralGroup.orderOf_r] at huN
      have hcases : 15 / Nat.gcd 15 j.val = 1 ∨ 15 / Nat.gcd 15 j.val = d ∨
          15 / Nat.gcd 15 j.val = 15 := by
        rcases hd with rfl | rfl
        · exact zmod15_dvd_five_or_three.1 j huN
        · exact zmod15_dvd_five_or_three.2 j huN
      rcases hcases with h1 | hjd | hj15
      · left; rw [← orderOf_eq_one_iff, DihedralGroup.orderOf_r, h1]
      · right; left
        exact diamondRel_le_nRel (diamondRel_iff_zpowers_eq.mpr
          (zpowers_eq_of_mem_zpowers_of_orderOf_eq
            (dihedral_r_mem_zpowers_r_one i) (dihedral_r_mem_zpowers_r_one j)
            (by rw [hord, DihedralGroup.orderOf_r, hjd])))
      · right; right
        exact diamondRel_le_nRel (diamondRel_iff_zpowers_eq.mpr
          (zpowers_eq_of_mem_zpowers_of_orderOf_eq
            (dihedral_r_mem_zpowers_r_one 1) (dihedral_r_mem_zpowers_r_one j)
            (by rw [hy_ord, DihedralGroup.orderOf_r, hj15])))
  · refine Set.insert_subset_iff.mpr ⟨one_mem_closureN _,
      Set.union_subset (subset_closureN _) fun w hw ↦ ?_⟩
    rw [closureN_nClass_eq_iInter ⟨DihedralGroup.r i, rfl⟩ (nRel_refl _), Set.mem_iInter₂]
    intro u hu
    have hw_zpow : Subgroup.zpowers w = Subgroup.zpowers y := by
      have hwd : w ∈ diamondClass y := by rwa [← hy_dia]
      exact (diamondRel_iff_zpowers_eq.mp hwd).symm
    have hu_in_y : u ∈ Subgroup.zpowers y := by
      cases u with
      | sr k =>
        rcases (SimpleGraph.mem_closedNeighborSet _ _ _).mp hu with h | hadj
        · cases h
        · exact (dihedral_not_adj_sr hi hadj).elim
      | r j => exact dihedral_r_mem_zpowers_r_one j
    by_cases huw : u = w
    · rw [huw]; exact SimpleGraph.self_mem_closedNeighborSet _ w
    · exact (SimpleGraph.mem_closedNeighborSet _ _ _).mpr (Or.inr ⟨huw, Or.inl (hw_zpow ▸ hu_in_y)⟩)

private lemma dihedral15_noncrit_data {i : ZMod 15} (hi : i ≠ 0) {d : ℕ}
    (hord : orderOf (DihedralGroup.r i : DihedralGroup 15) = d) (hd : d = 5 ∨ d = 3) :
    let G := DihedralGroup 15
    let y : G := DihedralGroup.r 1
    let u : G := DihedralGroup.r i
    IsFirstType (nClass u) ∧ ¬ IsCriticalClass (nClass u) ∧
      Nat.card (nClass u) = Nat.totient d ∧
      closureN (nClass u) = insert 1 (nClass u ∪ nClass y) ∧
      Nat.card (closureN (nClass u)) = Nat.totient d + 9 ∧
      Disjoint (nClass u) (nClass y) := by
  intro G y u
  have hS := dihedral_universalVerts_eq_singleton_one (n := 15) (by decide)
  have hy_crit := dihedralGroup_fifteen_firstType_critical
  have hy_1st := hy_crit.1
  have hy_ord : orderOf y = 15 := DihedralGroup.orderOf_r_one
  have hy_card : Nat.card (nClass y) = 8 := by
    rw [(isFirstType_eq_nClass_and_diamondClass hy_1st (nRel_refl y)).2,
      card_diamondClass_eq_totient, hy_ord]; decide
  have hu_dia := dihedral15_nClass_r_eq_diamondClass hi
  have hu_ne : nClass u ≠ (Group.powerGraph G).universalVerts := by
    rw [nClass_ne_universalVerts_iff_not_mem, hS, Set.mem_singleton_iff, ← DihedralGroup.r_zero]
    exact fun h ↦ hi (DihedralGroup.r.inj h)
  have hu_1st : IsFirstType (nClass u) := ⟨⟨u, rfl⟩, hu_ne, ⟨u, hu_dia⟩⟩
  have hu_card : Nat.card (nClass u) = Nat.totient d := by
    rw [hu_dia, card_diamondClass_eq_totient, hord]
  have hu_hat := dihedral15_closureN_div hi d hord hd
  have hord_mem : ∀ {a : G} {m : ℕ}, IsFirstType (nClass a) → orderOf a = m →
      ∀ w ∈ nClass a, orderOf w = m := fun {a m} ha ham w hw ↦ by
    have hwd : w ∈ diamondClass a :=
      (isFirstType_eq_nClass_and_diamondClass ha (nRel_refl a)).2 ▸ hw
    rw [mem_diamondClass_iff, diamondRel_iff_zpowers_eq] at hwd
    rw [← Nat.card_zpowers w, ← hwd, Nat.card_zpowers, ham]
  have hu_ncrit : ¬ IsCriticalClass (nClass u) := fun ⟨_, _, hC⟩ ↦ by
    have hmem : y ∈ insert (1 : G) (nClass u) :=
      hC.2.2.1 ▸ hu_hat ▸ Set.mem_insert_of_mem 1 (Set.mem_union_right _ (nRel_refl y))
    rcases Set.mem_insert_iff.mp hmem with hy1 | hyu
    · have := congrArg orderOf hy1; rw [hy_ord, orderOf_one] at this; omega
    · have := hord_mem hu_1st hord y hyu; rw [hy_ord] at this; omega
  have hdisj : Disjoint (nClass u) (nClass y) := Set.disjoint_left.mpr fun w hwu hwy ↦ by
    have h1 := hord_mem hu_1st hord w hwu
    have h2 := hord_mem hy_1st hy_ord w hwy
    omega
  have h1_not : (1 : G) ∉ nClass u ∪ nClass y := by
    rintro (h1 | h1)
    · exact hu_1st.2.1 ((hu_1st.1.nClass_eq h1).trans nClass_one_eq_universalVerts)
    · exact hy_1st.2.1 ((hy_1st.1.nClass_eq h1).trans nClass_one_eq_universalVerts)
  have hu_hat_card : Nat.card (closureN (nClass u)) = Nat.totient d + 9 := by
    rw [hu_hat, Nat.card_coe_set_eq, Set.ncard_insert_of_notMem h1_not,
      Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
      ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, hu_card, hy_card]
  exact ⟨hu_1st, hu_ncrit, hu_card, hu_hat, hu_hat_card, hdisj⟩

/-- **Chapter 3.3 Worked Example (`D_{15}`)**: `DihedralGroup 15` has `universalVerts = {1}`, a
first-type critical class `nClass (r 1)` of size `8` (`orderOf (r 1) = 15`), non-critical
first-type classes `nClass (r 3)` of size `4` (`orderOf = 5`, closure size `13`) and
`nClass (r 5)` of size `2` (`orderOf = 3`, closure size `11`), and `15` singleton involution
classes `nClass (sr j)`. -/
theorem dihedralGroup_fifteen_reconstruction_example :
    let G := DihedralGroup 15
    let y : G := DihedralGroup.r 1
    let x : G := DihedralGroup.r 3
    let z : G := DihedralGroup.r 5
    (Group.powerGraph G).universalVerts = {1} ∧
      Nat.card ((Group.powerGraph G).universalVerts) = 1 ∧
      orderOf y = 15 ∧ IsFirstType (nClass y) ∧ IsCriticalClassWith (nClass y) 3 2 ∧
      Nat.card (nClass y) = 8 ∧ closureN (nClass y) = insert 1 (nClass y) ∧
      Nat.card (closureN (nClass y)) = 9 ∧
      orderOf x = 5 ∧ IsFirstType (nClass x) ∧ ¬ IsCriticalClass (nClass x) ∧
      Nat.card (nClass x) = 4 ∧ closureN (nClass x) = insert 1 (nClass x ∪ nClass y) ∧
      Nat.card (closureN (nClass x)) = 13 ∧
      orderOf z = 3 ∧ IsFirstType (nClass z) ∧ ¬ IsCriticalClass (nClass z) ∧
      Nat.card (nClass z) = 2 ∧ closureN (nClass z) = insert 1 (nClass z ∪ nClass y) ∧
      Nat.card (closureN (nClass z)) = 11 ∧
      (x ∈ (closureN (nClass y))ᶜ ∧ Nat.card (nClass x) ≤ Nat.card (nClass y) ∧
        (Group.powerGraph G).Adj x y) ∧
      (directedPowerGraph G).Adj y x ∧ (directedPowerGraph G).Adj y z ∧
      ¬ (Group.powerGraph G).Adj x z ∧
      (∀ j : ZMod 15, let w : G := DihedralGroup.sr j
        orderOf w = 2 ∧ nClass w = {w} ∧ diamondClass w = {w} ∧
          IsFirstType (nClass w) ∧ (directedPowerGraph G).Adj w 1) := by
  intro G y x z
  have hS := dihedral_universalVerts_eq_singleton_one (n := 15) (by decide)
  have hS_card := universalVerts_eq_singleton_one_iff_card_eq_one.mp hS
  have hy_ord : orderOf y = 15 := DihedralGroup.orderOf_r_one
  have hx_ord : orderOf x = 5 := by
    rw [show x = DihedralGroup.r 3 from rfl, DihedralGroup.orderOf_r]; decide
  have hz_ord : orderOf z = 3 := by
    rw [show z = DihedralGroup.r 5 from rfl, DihedralGroup.orderOf_r]; decide
  have hy_crit := dihedralGroup_fifteen_firstType_critical
  have hy_1st := hy_crit.1; have hy_critWith := hy_crit.2.1
  have hy_card : Nat.card (nClass y) = 8 := by
    rw [(isFirstType_eq_nClass_and_diamondClass hy_1st (nRel_refl y)).2,
      card_diamondClass_eq_totient, hy_ord]; decide
  obtain ⟨hx_1st, hx_ncrit, hx_card_phi, hx_hat, hx_hat_phi, hdisj_xy⟩ :=
    dihedral15_noncrit_data (by decide : (3 : ZMod 15) ≠ 0) hx_ord (Or.inl rfl)
  obtain ⟨hz_1st, hz_ncrit, hz_card_phi, hz_hat, hz_hat_phi, _⟩ :=
    dihedral15_noncrit_data (by decide : (5 : ZMod 15) ≠ 0) hz_ord (Or.inr rfl)
  have hx_card : Nat.card (nClass x) = 4 := by rw [hx_card_phi]; decide
  have hx_hat_card : Nat.card (closureN (nClass x)) = 13 := by rw [hx_hat_phi]; decide
  have hz_card : Nat.card (nClass z) = 2 := by rw [hz_card_phi]; decide
  have hz_hat_card : Nat.card (closureN (nClass z)) = 11 := by rw [hz_hat_phi]; decide
  have hx_not_hat_y : x ∈ (closureN (nClass y))ᶜ := fun hmem ↦ by
    rw [hy_critWith.2.2.1, Set.mem_insert_iff] at hmem
    rcases hmem with hx1 | hxy
    · exact hx_1st.2.1 ((hx_1st.1.nClass_eq (hx1 ▸ nRel_refl x)).trans nClass_one_eq_universalVerts)
    · exact (Set.disjoint_left.mp hdisj_xy) (nRel_refl x) hxy
  have hxy_dir : (directedPowerGraph G).Adj y x :=
    ⟨by decide, ⟨(3 : ℤ), by dsimp only [x, y]; rw [DihedralGroup.r_one_zpow]; rfl⟩⟩
  have hzy_dir : (directedPowerGraph G).Adj y z :=
    ⟨by decide, ⟨(5 : ℤ), by dsimp only [z, y]; rw [DihedralGroup.r_one_zpow]; rfl⟩⟩
  have hxz_nadj : ¬ (Group.powerGraph G).Adj x z := fun hadj ↦ by
    rcases hadj.2 with hmem | hmem
    · have hdvd := orderOf_dvd_of_mem_zpowers hmem; rw [hx_ord, hz_ord] at hdvd; revert hdvd; decide
    · have hdvd := orderOf_dvd_of_mem_zpowers hmem; rw [hz_ord, hx_ord] at hdvd; revert hdvd; decide
  refine ⟨hS, hS_card, hy_ord, hy_1st, hy_critWith, hy_card, hy_critWith.2.2.1,
    hy_critWith.2.2.2.2.2, hx_ord, hx_1st, hx_ncrit, hx_card, hx_hat, hx_hat_card,
    hz_ord, hz_1st, hz_ncrit, hz_card, hz_hat, hz_hat_card,
    ⟨hx_not_hat_y, by omega, powerGraph_adj_iff_directedPowerGraph_adj.mpr (Or.inr hxy_dir)⟩,
    hxy_dir, hzy_dir, hxz_nadj,
    fun j ↦ ⟨DihedralGroup.orderOf_sr j, dihedral_sr_nClass (by decide) j⟩⟩

/-- **Chapter 3.3 Worked Example (`D_8`)**: `DihedralGroup 8` has `universalVerts = {1}` and a
unique second-type critical `N`-class `C = nClass (r 1)` of parameters `(2, 3, 0)` and
cardinality `7`, with `closureN C = Subgroup.zpowers (r 1)` of size `8`, partitioned into three
`◇`-classes of orders `8, 4, 2` and sizes `4, 2, 1`, non-first-type both by
`criticalClass_firstType_iff_exists_adj_outside` and because `Nat.totient m ≠ 7` for all `m`. -/
theorem dihedralGroup_eight_reconstruction_example :
    let G := DihedralGroup 8
    let y : G := DihedralGroup.r 1
    let C := nClass y
    (Group.powerGraph G).universalVerts = {1} ∧
      Nat.card ((Group.powerGraph G).universalVerts) = 1 ∧
      IsSecondTypeWith C 2 3 0 ∧ IsCriticalClassWith C 2 3 ∧
      C = (Subgroup.zpowers y : Set G) \ {1} ∧
      closureN C = (Subgroup.zpowers y : Set G) ∧
      closureN C = insert 1 C ∧
      Nat.card C = 7 ∧ Nat.card (closureN C) = 8 ∧
      (closureN C)ᶜ = Set.range (DihedralGroup.sr : ZMod 8 → G) ∧
      ¬ (∃ x ∈ (closureN C)ᶜ, Nat.card (nClass x) ≤ Nat.card C ∧ (Group.powerGraph G).Adj x y) ∧
      (∀ m : ℕ, Nat.totient m ≠ 7) ∧ ¬ IsFirstType C ∧
      Nat.card {D : Set G | IsDiamondClass D ∧ D ⊆ C} = 3 ∧
      (diamondClass (DihedralGroup.r 1 : G) = {z ∈ C | orderOf z = 8} ∧
        Nat.card (diamondClass (DihedralGroup.r 1 : G)) = 4) ∧
      (diamondClass (DihedralGroup.r 2 : G) = {z ∈ C | orderOf z = 4} ∧
        Nat.card (diamondClass (DihedralGroup.r 2 : G)) = 2) ∧
      (diamondClass (DihedralGroup.r 4 : G) = {z ∈ C | orderOf z = 2} ∧
        Nat.card (diamondClass (DihedralGroup.r 4 : G)) = 1) ∧
      (∀ j : ZMod 8, let w : G := DihedralGroup.sr j
        orderOf w = 2 ∧ nClass w = {w} ∧ diamondClass w = {w} ∧
          IsFirstType (nClass w) ∧ (directedPowerGraph G).Adj w 1) := by
  intro G y C
  have hS := dihedral_universalVerts_eq_singleton_one (n := 8) (by decide)
  have hS_card := universalVerts_eq_singleton_one_iff_card_eq_one.mp hS
  have hcrit := dihedralGroup_primePow_secondType_critical (p := 2) (k := 3)
    (by decide : Nat.Prime 2) (by decide : 2 ≤ 3)
  have h2nd := hcrit.1; have hcritWith := hcrit.2
  have hy_ord : orderOf y = 8 := DihedralGroup.orderOf_r_one
  have hcc := secondType_card_and_closureN h2nd (nRel_refl y) hy_ord
  have hC_diff : C = (Subgroup.zpowers y : Set G) \ {1} := by
    ext z; simp only [Set.mem_sdiff, Set.mem_singleton_iff]
    refine ⟨fun hz ↦ ?_, fun ⟨hz_zp, hz1⟩ ↦ ?_⟩
    · change z ∈ nClass y at hz
      refine ⟨(h2nd.eq_setOf_of_orderOf_eq (nRel_refl y) hy_ord ▸ hz).1, fun h1 ↦ ?_⟩
      exact h2nd.ne_universalVerts ((h2nd.1.nClass_eq (h1 ▸ hz)).trans nClass_one_eq_universalVerts)
    · have hz_clo : z ∈ closureN C := hcc.2.1 ▸ hz_zp
      rw [hcritWith.2.2.1, Set.mem_insert_iff] at hz_clo; exact hz_clo.resolve_left hz1
  have hcomp : (closureN C)ᶜ = Set.range (DihedralGroup.sr : ZMod 8 → G) := by
    rw [hcc.2.1]; ext x
    simp only [Set.mem_compl_iff, SetLike.mem_coe, Set.mem_range]
    cases x with
    | r i => exact ⟨fun h ↦ (h (dihedral_r_mem_zpowers_r_one i)).elim, fun ⟨j, hj⟩ ↦ by cases hj⟩
    | sr j => exact ⟨fun _ ↦ ⟨j, rfl⟩, fun _ ↦ not_sr_mem_zpowers_r 1 j⟩
  have hno_out : ¬ ∃ x ∈ (closureN C)ᶜ,
      Nat.card (nClass x) ≤ Nat.card C ∧ (Group.powerGraph G).Adj x y := by
    rintro ⟨x, hx_out, _, hadj⟩
    rw [hcomp] at hx_out; obtain ⟨j, rfl⟩ := hx_out
    exact dihedral_not_adj_sr (by decide : (1 : ZMod 8) ≠ 0) hadj.symm
  have hno_phi7 : ∀ m : ℕ, Nat.totient m ≠ 7 := fun m hm ↦ by
    have h1 := odd_totient_iff_eq_one.mp (hm ▸ (by decide : Odd 7)); omega
  have hn1st : ¬ IsFirstType C := fun h1 ↦ isFirstType_not_isSecondType h1 ⟨2, 3, 0, h2nd⟩
  have hdia_card : Nat.card {D : Set G | IsDiamondClass D ∧ D ⊆ C} = 3 := by
    simpa using (propC_y_diamondClasses h2nd).2.1
  have hr2_ord : orderOf (DihedralGroup.r 2 : G) = 4 := by rw [DihedralGroup.orderOf_r]; decide
  have hr4_ord : orderOf (DihedralGroup.r 4 : G) = 2 := by rw [DihedralGroup.orderOf_r]; decide
  have hlayer : ∀ (m : ZMod 8) (d : ℕ), orderOf (DihedralGroup.r m : G) = d → 2 ≤ d →
      diamondClass (DihedralGroup.r m : G) = {z ∈ C | orderOf z = d} ∧
        Nat.card (diamondClass (DihedralGroup.r m : G)) = Nat.totient d := by
    intro m d hm_ord hd2
    have hm_ne1 : (DihedralGroup.r m : G) ≠ 1 := fun h1 ↦ by
      rw [h1, orderOf_one] at hm_ord; omega
    have hmC : DihedralGroup.r m ∈ C := hC_diff ▸ ⟨dihedral_r_mem_zpowers_r_one m, hm_ne1⟩
    have hdia_eq : diamondClass (DihedralGroup.r m : G) = {z ∈ C | orderOf z = d} := by
      rw [← nClass_inter_sameOrderClass_eq_diamondClass (nRel_refl _), ← h2nd.1.nClass_eq hmC]
      ext z
      change (z ∈ C ∧ z ∈ sameOrderClass (DihedralGroup.r m : G)) ↔ (z ∈ C ∧ orderOf z = d)
      simp [mem_sameOrderClass_iff, hm_ord, eq_comm]
    exact ⟨hdia_eq, by rw [card_diamondClass_eq_totient, hm_ord]⟩
  obtain ⟨h1_eq, h1_card⟩ := hlayer 1 8 hy_ord (by decide)
  obtain ⟨h2_eq, h2_card⟩ := hlayer 2 4 hr2_ord (by decide)
  obtain ⟨h4_eq, h4_card⟩ := hlayer 4 2 hr4_ord (by decide)
  refine ⟨hS, hS_card, h2nd, hcritWith, hC_diff, hcc.2.1, hcritWith.2.2.1,
    by simpa using hcc.1, by simpa using hcc.2.2, hcomp, hno_out, hno_phi7, hn1st, hdia_card,
    ⟨h1_eq, by rw [h1_card]; decide⟩, ⟨h2_eq, by rw [h2_card]; decide⟩,
    ⟨h4_eq, by rw [h4_card]; decide⟩,
    fun j ↦ ⟨DihedralGroup.orderOf_sr j, dihedral_sr_nClass (by decide) j⟩⟩

end WorkedExamples

end Papers.arxiv_2208_13042
