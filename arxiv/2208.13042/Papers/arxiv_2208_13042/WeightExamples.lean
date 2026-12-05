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

public import Papers.arxiv_2208_13042.CycleWeightBounds

import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.FinCases

/-!
# Chapter 6 `N`-Weight Formulas and Worked Examples (`C_2 × C_4` and `C_2 × C_{10}`)

This module formalizes the Chapter 6 weight formulas and worked examples from
Pinzauti–Bubboloni, *Power Graphs of Finite Groups* (`arXiv:2208.13042`, dated `2022-08-27`;
version tag `vN` unstated in staged `SOURCE_LICENSE.txt`, lines 4429–4697):

1. **Per-class `w_N` formulas (lines 4429–4454)**: exact `weightFun` formulas for generators of
   finite cyclic groups (`C_n`) and reflections/rotations in dihedral groups (`D_n`, `2 ≤ n`).
2. **Worked example `C_2 × C_4` (lines 4660–4697, Fig. `\label{C_2xC_4}`)**: `Monoid.maxOrder = 4`,
   `maxPathWeight = 5` (achieved by a unique unordered 2-edge path `[c₁, c_w, c₂]` in
   `P*(C_2 × C_4) / N`), `maxCycleLength = 6 = w_G + 1`, and strict improvement `4 < 6`.
3. **Worked example `C_2 × C_{10}` (lines 4520–4658, Fig. `\label{C_2xC_10}`)**: spider structure of
   `P*(C_2 × C_{10}) / N`, `Monoid.maxOrder = 10 < w_G + 1 = 15` (`maxPathWeight = 14`), failure of
   the equality obstruction at the hub class `⟦(0, 2)⟧`, and an explicit Hamiltonian `20`-cycle
   proving `maxCycleLength = 20` and `(Group.powerGraph _).IsHamiltonian`.
-/

@[expose] public section

namespace Papers.arxiv_2208_13042

private abbrev nSubSetoid (G : Type*) [Group G] :=
  Setoid.comap (Subtype.val : {g : G // g ≠ 1} → G) (nSetoid G)

private abbrev NQuot (G : Type*) [Group G] := Quotient (nSubSetoid G)

private lemma mem_zpowers_iff_exists_fin_pow {G : Type*} [Group G] {n : ℕ} (hn : 0 < n)
    (hpow : ∀ x : G, x ^ n = 1) (x y : G) :
    y ∈ Subgroup.zpowers x ↔ ∃ k : Fin n, x ^ k.1 = y := by
  refine ⟨fun ⟨m, hm⟩ ↦ ?_, fun ⟨k, hk⟩ ↦ ⟨(k.1 : ℤ), by simpa using hk⟩⟩
  have hm' : x ^ m = y := hm
  have hord_dvd : orderOf x ∣ n := orderOf_dvd_iff_pow_eq_one.mpr (hpow x)
  have hord_pos : 0 < orderOf x := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hord_dvd; omega
  have hord_le : orderOf x ≤ n := Nat.le_of_dvd hn hord_dvd
  have h0 : 0 ≤ m % (orderOf x : ℤ) := Int.emod_nonneg m (by omega)
  have hlt : m % (orderOf x : ℤ) < orderOf x := Int.emod_lt_of_pos m (by omega)
  refine ⟨⟨(m % (orderOf x : ℤ)).toNat, by omega⟩, ?_⟩
  rw [← zpow_natCast, Int.toNat_of_nonneg h0, zpow_mod_orderOf, hm']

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

private lemma quotient_nSetoid_eq_iff {G : Type*} [Group G] {x y : G} :
    Quotient.mk (nSetoid G) x = Quotient.mk (nSetoid G) y ↔ nRel G x y :=
  Quotient.eq

private lemma mem_closedNeighborSet_subgroup_iff {G : Type*} [Group G] {H : Subgroup G}
    {u z : H} :
    z ∈ (Group.powerGraph H).closedNeighborSet u ↔
      z.1 ∈ (Group.powerGraph G).closedNeighborSet u.1 := by
  rw [← Subtype.val_injective.mem_set_image, closedNeighborSet_powerGraph_subgroup,
    Set.mem_inter_iff, SetLike.mem_coe, and_iff_right z.2]

private lemma proper_adj_of_quot_adj {G : Type*} [Group G] {c₁ c₂ : NQuot G}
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

/-! ### 1. Chapter 6 Per-Class `w_N` Formulas (`C_n` and `D_n`, Lines 4429–4454) -/

section WeightFormulas

/-- **Chapter 6 `w_N` formula (`C_n`, lines 4429–4436)**: for a generator `g` of a nontrivial
finite cyclic group `G`, `w_N([g]_N) = |G|` if `o(g)` is a prime power and `φ(o(g)) + 1`
otherwise. -/
theorem cyclic_weightFun_generator {G : Type*} [Group G] [Finite G] [IsCyclic G] [Nontrivial G]
    {g : G} (hg : Subgroup.zpowers g = ⊤) :
    weightFun (nSetoid G) (Quotient.mk (nSetoid G) g) =
      if IsPrimePow (orderOf g) then Nat.card G else Nat.totient (orderOf g) + 1 := by
  have hbot_ne_top : (⊥ : Subgroup G) ≠ ⊤ := fun hbt ↦ by
    obtain ⟨x, hx⟩ := exists_ne (1 : G)
    exact hx (Subgroup.mem_bot.mp (hbt.symm ▸ Subgroup.mem_top x))
  have hg1 : g ≠ 1 := fun h ↦ hbot_ne_top (Subgroup.zpowers_one_eq_bot.symm.trans (h ▸ hg))
  have hord : orderOf g = Nat.card G := by
    rw [← Nat.card_zpowers, hg]
    exact Nat.card_congr ⟨fun x ↦ x.1, fun x ↦ ⟨x, trivial⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  by_cases hpp : IsPrimePow (orderOf g)
  · simp only [hpp, ↓reduceIte, weightFun_apply]
    have htop : Group.powerGraph G = ⊤ :=
      powerGraph_eq_top_iff_of_isCyclic.mpr (Or.inr (hord ▸ hpp))
    have huniv : (Quotient.mk (nSetoid G) ⁻¹' {Quotient.mk (nSetoid G) g}) = Set.univ := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_univ, iff_true]
      refine Quotient.sound ?_
      have hx_u : x ∈ (Group.powerGraph G).universalVerts :=
        (universalVerts_eq_univ_iff.mpr htop) ▸ Set.mem_univ x
      have hg_u : g ∈ (Group.powerGraph G).universalVerts :=
        (universalVerts_eq_univ_iff.mpr htop) ▸ Set.mem_univ g
      change nRel G x g
      rw [nRel_def, mem_universalVerts_iff_closedNeighborSet_eq_univ.mp hx_u,
        mem_universalVerts_iff_closedNeighborSet_eq_univ.mp hg_u]
    rw [huniv, Nat.card_coe_set_eq, Set.ncard_univ]
  · simp only [hpp, ↓reduceIte, weightFun_apply]
    have hg_u : g ∈ (Group.powerGraph G).universalVerts := fun {y} hy ↦
      ⟨hy, Or.inr (hg ▸ Subgroup.mem_top y)⟩
    have huniv_iff : ∀ x : G,
        x ∈ (Group.powerGraph G).universalVerts ↔ x = 1 ∨ Subgroup.zpowers x = ⊤ := by
      intro x
      refine ⟨fun hxu ↦ ?_, fun h ↦ ?_⟩
      · by_cases hx1 : x = 1
        · exact Or.inl hx1
        · right
          by_contra hnt
          obtain ⟨y, hxy, hy⟩ := exists_not_powerGraph_adj_of_isCyclic_of_not_isPrimePow
            (hord ▸ hpp) hx1 hnt
          exact hy (hxu hxy)
      · rcases h with rfl | htop
        · exact fun {y} hy ↦ Group.powerGraph_adj_one_left.mpr hy.symm
        · exact fun {y} hy ↦ ⟨hy, Or.inr (htop ▸ Subgroup.mem_top y)⟩
    have hpre : (Quotient.mk (nSetoid G) ⁻¹' {Quotient.mk (nSetoid G) g}) =
        insert 1 (diamondClass g) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_insert_iff,
        mem_diamondClass_iff]
      rw [quotient_nSetoid_eq_iff, nRel_def,
        mem_universalVerts_iff_closedNeighborSet_eq_univ.mp hg_u,
        ← mem_universalVerts_iff_closedNeighborSet_eq_univ, huniv_iff,
        diamondRel_iff_zpowers_eq, hg]
      exact or_congr_right eq_comm
    have h1_nmem : (1 : G) ∉ diamondClass g := fun h ↦ by
      rw [mem_diamondClass_iff, diamondRel_iff_zpowers_eq, Subgroup.zpowers_one_eq_bot, hg] at h
      exact hbot_ne_top h.symm
    rw [hpre, Nat.card_coe_set_eq, Set.ncard_insert_of_notMem h1_nmem, ← Nat.card_coe_set_eq,
      card_diamondClass_eq_totient]

/-- **Chapter 6 `w_N` formula (`P*(C_n) / N`, lines 4429–4436)**: for a generator `g` of a
nontrivial finite cyclic group `G`, the proper-power-graph weight is `|G| - 1` if `o(g)` is a
prime power and `φ(o(g))` otherwise. -/
theorem cyclic_proper_weightFun_generator {G : Type*} [Group G] [Finite G] [IsCyclic G]
    [Nontrivial G] {g : G} (hg : Subgroup.zpowers g = ⊤) (hg1 : g ≠ 1) :
    weightFun (Setoid.comap (Subtype.val : {x : G // x ≠ 1} → G) (nSetoid G))
        (Quotient.mk (Setoid.comap (Subtype.val : {x : G // x ≠ 1} → G) (nSetoid G)) ⟨g, hg1⟩) =
      if IsPrimePow (orderOf g) then Nat.card G - 1 else Nat.totient (orderOf g) := by
  have h1_mem : (1 : G) ∈ Quotient.mk (nSetoid G) ⁻¹' {Quotient.mk (nSetoid G) g} := by
    simp only [Set.mem_preimage, Set.mem_singleton_iff, quotient_nSetoid_eq_iff, nRel_def]
    have htop : (Group.powerGraph G).closedNeighborSet g = Set.univ :=
      mem_universalVerts_iff_closedNeighborSet_eq_univ.mp fun {y} hy ↦
        ⟨hy, Or.inr (hg ▸ Subgroup.mem_top y)⟩
    have h1u : (Group.powerGraph G).closedNeighborSet 1 = Set.univ :=
      mem_universalVerts_iff_closedNeighborSet_eq_univ.mp fun {y} hy ↦
        Group.powerGraph_adj_one_left.mpr hy.symm
    rw [htop, h1u]
  let e : (Quotient.mk (nSubSetoid G) ⁻¹' {Quotient.mk (nSubSetoid G) ⟨g, hg1⟩}) ≃
      ↥((Quotient.mk (nSetoid G) ⁻¹' {Quotient.mk (nSetoid G) g}) \ {1} : Set G) :=
    { toFun := fun ⟨u, hu⟩ ↦ ⟨u.1,
        ⟨Set.mem_singleton_iff.mpr (Quotient.sound
          (show nRel G u.1 g from Quotient.exact (Set.mem_singleton_iff.mp hu))), u.2⟩⟩
      invFun := fun ⟨x, ⟨hx, hx1⟩⟩ ↦ ⟨⟨x, hx1⟩,
        Set.mem_singleton_iff.mpr (Quotient.sound
          (show nRel G x g from Quotient.exact (Set.mem_singleton_iff.mp hx)))⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  rw [weightFun_apply, Nat.card_congr e, Nat.card_coe_set_eq,
    Set.ncard_sdiff_singleton_of_mem h1_mem, ← Nat.card_coe_set_eq, ← weightFun_apply,
    cyclic_weightFun_generator hg]
  by_cases hpp : IsPrimePow (orderOf g) <;> simp [hpp]

/-- Every reflection `DihedralGroup.sr i` in `DihedralGroup n` is distinct from `1`. -/
lemma dihedral_sr_ne_one {n : ℕ} (i : ZMod n) : (DihedralGroup.sr i : DihedralGroup n) ≠ 1 := by
  intro h
  rw [← DihedralGroup.r_zero] at h
  cases h

/-- For `2 ≤ n`, the rotation generator `DihedralGroup.r 1` in `DihedralGroup n` is not `1`. -/
lemma dihedral_r_one_ne_one {n : ℕ} (hn : 2 ≤ n) :
    (DihedralGroup.r 1 : DihedralGroup n) ≠ 1 := by
  have _ : Fact (1 < n) := ⟨by omega⟩
  intro h
  rw [← DihedralGroup.r_zero] at h
  have := congrArg ZMod.val (DihedralGroup.r.inj h)
  rw [ZMod.val_one, ZMod.val_zero] at this
  omega

private lemma dihedral_nRel_sr_iff {n : ℕ} (hn : 2 ≤ n) (i : ZMod n) {y : DihedralGroup n} :
    nRel (DihedralGroup n) (DihedralGroup.sr i) y ↔ y = DihedralGroup.sr i := by
  refine ⟨fun hN ↦ ?_, fun h ↦ h ▸ nRel_refl _⟩
  rw [nRel_def] at hN
  have hy_in : y ∈ (Group.powerGraph (DihedralGroup n)).closedNeighborSet (DihedralGroup.sr i) := by
    rw [hN]
    exact SimpleGraph.self_mem_closedNeighborSet _ y
  rcases (SimpleGraph.mem_closedNeighborSet _ _ _).mp hy_in with hy_sr | hadj
  · exact hy_sr
  · have hy1 : y = 1 := dihedral_sr_powerGraph_adj_eq_one hadj
    exfalso
    have hr1_ne1 : (DihedralGroup.r 1 : DihedralGroup n) ≠ 1 := dihedral_r_one_ne_one hn
    have hr1_in : (DihedralGroup.r 1 : DihedralGroup n) ∈
        (Group.powerGraph (DihedralGroup n)).closedNeighborSet (DihedralGroup.sr i) := by
      rw [hN, hy1]
      exact (SimpleGraph.mem_closedNeighborSet _ _ _).mpr
        (Or.inr (Group.powerGraph_adj_one_left.mpr hr1_ne1))
    rcases (SimpleGraph.mem_closedNeighborSet _ _ _).mp hr1_in with h1 | hadj'
    · cases h1
    · exact hr1_ne1 (dihedral_sr_powerGraph_adj_eq_one hadj')

/-- **Chapter 6 `w_N` formula (`D_n` reflection, line 4437)**: for `2 ≤ n` and any reflection
`b = DihedralGroup.sr i` in `DihedralGroup n`, both its `nSetoid` weight and its proper
`Setoid.comap (Subtype.val : {x : DihedralGroup n // x ≠ 1} → DihedralGroup n) (nSetoid _)` weight
equal `1`. -/
theorem dihedral_weightFun_sr {n : ℕ} (hn : 2 ≤ n) (i : ZMod n) :
    let b : DihedralGroup n := DihedralGroup.sr i
    let hb1 : b ≠ 1 := dihedral_sr_ne_one i
    weightFun (nSetoid (DihedralGroup n)) (Quotient.mk (nSetoid (DihedralGroup n)) b) = 1 ∧
      weightFun
        (Setoid.comap (Subtype.val : {x : DihedralGroup n // x ≠ 1} → DihedralGroup n)
          (nSetoid (DihedralGroup n)))
        (Quotient.mk
          (Setoid.comap (Subtype.val : {x : DihedralGroup n // x ≠ 1} → DihedralGroup n)
            (nSetoid (DihedralGroup n))) ⟨b, hb1⟩) = 1 := by
  intro b hb1
  have h1 : weightFun (nSetoid (DihedralGroup n)) (Quotient.mk (nSetoid _) b) = 1 := by
    rw [weightFun_apply]
    have hsub : Subsingleton (Quotient.mk (nSetoid (DihedralGroup n)) ⁻¹'
        {Quotient.mk (nSetoid _) b}) := ⟨fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ Subtype.ext (by
      have hu0 : nRel (DihedralGroup n) b u := nRel_symm (Quotient.exact (by simpa using hu))
      have hv0 : nRel (DihedralGroup n) b v := nRel_symm (Quotient.exact (by simpa using hv))
      have hu' := (dihedral_nRel_sr_iff hn i).mp hu0
      have hv' := (dihedral_nRel_sr_iff hn i).mp hv0
      exact hu'.trans hv'.symm)⟩
    have hne : Nonempty (Quotient.mk (nSetoid (DihedralGroup n)) ⁻¹'
        {Quotient.mk (nSetoid _) b}) := ⟨⟨b, rfl⟩⟩
    exact Nat.card_unique
  have h2 : weightFun (nSubSetoid (DihedralGroup n))
      (Quotient.mk (nSubSetoid (DihedralGroup n)) ⟨b, hb1⟩) = 1 := by
    rw [weightFun_apply]
    have hsub : Subsingleton (Quotient.mk (nSubSetoid (DihedralGroup n)) ⁻¹'
        {Quotient.mk (nSubSetoid (DihedralGroup n)) ⟨b, hb1⟩}) := ⟨fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ by
      have hu0 : nRel (DihedralGroup n) b u.1 := nRel_symm (Quotient.exact (by simpa using hu))
      have hv0 : nRel (DihedralGroup n) b v.1 := nRel_symm (Quotient.exact (by simpa using hv))
      have hu' := (dihedral_nRel_sr_iff hn i).mp hu0
      have hv' := (dihedral_nRel_sr_iff hn i).mp hv0
      exact Subtype.ext (Subtype.ext (hu'.trans hv'.symm))⟩
    have hne : Nonempty (Quotient.mk (nSubSetoid (DihedralGroup n)) ⁻¹'
        {Quotient.mk (nSubSetoid (DihedralGroup n)) ⟨b, hb1⟩}) := ⟨⟨⟨b, hb1⟩, rfl⟩⟩
    exact Nat.card_unique
  exact ⟨h1, h2⟩

private lemma dihedral_r_mem_zpowers {n : ℕ} [NeZero n] (k : ZMod n) :
    DihedralGroup.r k ∈ Subgroup.zpowers (DihedralGroup.r 1 : DihedralGroup n) :=
  Subgroup.mem_zpowers_iff.mpr
    ⟨(k.val : ℤ), by rw [DihedralGroup.r_one_zpow, Int.cast_natCast, ZMod.natCast_zmod_val]⟩

private lemma dihedral_nRel_r_one_iff {n : ℕ} [NeZero n] (hn : 2 ≤ n) (y : DihedralGroup n) :
    nRel (DihedralGroup n) (DihedralGroup.r 1) y ↔
      y ≠ 1 ∧ ∃ hy : y ∈ Subgroup.zpowers (DihedralGroup.r 1 : DihedralGroup n),
        nRel (Subgroup.zpowers (DihedralGroup.r 1 : DihedralGroup n))
          ⟨DihedralGroup.r 1, Subgroup.mem_zpowers _⟩ ⟨y, hy⟩ := by
  let H := Subgroup.zpowers (DihedralGroup.r 1 : DihedralGroup n)
  have hr1_ne1 : (DihedralGroup.r 1 : DihedralGroup n) ≠ 1 := dihedral_r_one_ne_one hn
  have hclosed_H : ∀ {u : DihedralGroup n} (hu : u ∈ H), u ≠ 1 →
      (Group.powerGraph (DihedralGroup n)).closedNeighborSet u ⊆ (H : Set (DihedralGroup n)) := by
    intro u hu hu1 z hz
    rcases (SimpleGraph.mem_closedNeighborSet _ _ _).mp hz with rfl | hadj
    · exact hu
    · rcases z with j | i
      · exact dihedral_r_mem_zpowers j
      · exact absurd (dihedral_sr_powerGraph_adj_eq_one hadj.symm) hu1
  refine ⟨fun hN ↦ ?_, fun ⟨hy1, hy, hNH⟩ ↦ ?_⟩
  · have hNeq := hN
    rw [nRel_def] at hNeq
    have hy1 : y ≠ 1 := fun h1 ↦ by
      have hsr_in : (DihedralGroup.sr 0 : DihedralGroup n) ∈
          (Group.powerGraph (DihedralGroup n)).closedNeighborSet (DihedralGroup.r 1) := by
        rw [hNeq, h1]
        exact (SimpleGraph.mem_closedNeighborSet _ _ _).mpr
          (Or.inr (Group.powerGraph_adj_one_left.mpr (dihedral_sr_ne_one 0)))
      have hsr_eq : (DihedralGroup.sr 0 : DihedralGroup n) = DihedralGroup.r 1 :=
        ((SimpleGraph.mem_closedNeighborSet _ _ _).mp hsr_in).resolve_right
          fun hadj ↦ hr1_ne1 (dihedral_sr_powerGraph_adj_eq_one hadj.symm)
      cases hsr_eq
    have hyH : y ∈ H := by
      rcases y with j | i
      · exact dihedral_r_mem_zpowers j
      · have hsr := (dihedral_nRel_sr_iff hn i).mp (nRel_symm hN)
        cases hsr
    refine ⟨hy1, hyH, ?_⟩
    rw [nRel_def]
    ext z
    rw [mem_closedNeighborSet_subgroup_iff, mem_closedNeighborSet_subgroup_iff, hNeq]
  · rw [nRel_def] at hNH ⊢
    ext z
    refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
    · have hzH : z ∈ H := hclosed_H (Subgroup.mem_zpowers _) hr1_ne1 hz
      have hz' : (⟨z, hzH⟩ : H) ∈
          (Group.powerGraph H).closedNeighborSet ⟨DihedralGroup.r 1, Subgroup.mem_zpowers _⟩ :=
        mem_closedNeighborSet_subgroup_iff.mpr hz
      rw [hNH, mem_closedNeighborSet_subgroup_iff] at hz'
      exact hz'
    · have hzH : z ∈ H := hclosed_H hy hy1 hz
      have hz' : (⟨z, hzH⟩ : H) ∈ (Group.powerGraph H).closedNeighborSet ⟨y, hy⟩ :=
        mem_closedNeighborSet_subgroup_iff.mpr hz
      rw [← hNH, mem_closedNeighborSet_subgroup_iff] at hz'
      exact hz'

/-- **Chapter 6 `w_N` formula (`D_n` rotation generator `a = DihedralGroup.r 1`, lines 4440–4445)**:
for `2 ≤ n` and `a = DihedralGroup.r 1 : DihedralGroup n`, both its `nSetoid` weight and its proper
`Setoid.comap (Subtype.val : {x : DihedralGroup n // x ≠ 1} → DihedralGroup n) (nSetoid _)` weight
equal `if IsPrimePow n then n - 1 else Nat.totient n`. -/
theorem dihedral_weightFun_r_one {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    let a : DihedralGroup n := DihedralGroup.r 1
    let ha1 : a ≠ 1 := dihedral_r_one_ne_one hn
    weightFun (nSetoid (DihedralGroup n)) (Quotient.mk (nSetoid (DihedralGroup n)) a) =
        (if IsPrimePow n then n - 1 else Nat.totient n) ∧
      weightFun
        (Setoid.comap (Subtype.val : {x : DihedralGroup n // x ≠ 1} → DihedralGroup n)
          (nSetoid (DihedralGroup n)))
        (Quotient.mk
          (Setoid.comap (Subtype.val : {x : DihedralGroup n // x ≠ 1} → DihedralGroup n)
            (nSetoid (DihedralGroup n))) ⟨a, ha1⟩) =
        (if IsPrimePow n then n - 1 else Nat.totient n) := by
  intro a ha1
  let H := Subgroup.zpowers a
  have hH_cyc : IsCyclic H := Subgroup.isCyclic_zpowers a
  have hH_card : Nat.card H = n := (Nat.card_zpowers a).trans DihedralGroup.orderOf_r_one
  have hH_nt : Nontrivial H := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  let aH : H := ⟨a, Subgroup.mem_zpowers a⟩
  have haH_ord : orderOf aH = n := by
    rw [← Subgroup.orderOf_coe aH, DihedralGroup.orderOf_r_one]
  have haH_gen : Subgroup.zpowers aH = ⊤ :=
    Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers, haH_ord, hH_card])
  have haH_ne1 : aH ≠ 1 := fun h ↦ ha1 (congrArg Subtype.val h)
  have hmem_of_nRel : ∀ {y : DihedralGroup n}, nRel (DihedralGroup n) a y →
      ∃ (hyH : y ∈ H) (hy1 : (⟨y, hyH⟩ : H) ≠ 1), nRel H aH ⟨y, hyH⟩ := by
    intro y hNy
    obtain ⟨hy1, hyH, hNH⟩ := (dihedral_nRel_r_one_iff hn y).mp hNy
    exact ⟨hyH, fun h1 ↦ hy1 (congrArg Subtype.val h1), hNH⟩
  let e1 : (Quotient.mk (nSetoid (DihedralGroup n)) ⁻¹' {Quotient.mk (nSetoid _) a}) ≃
      (Quotient.mk (nSubSetoid H) ⁻¹' {Quotient.mk (nSubSetoid H) ⟨aH, haH_ne1⟩}) :=
    { toFun := fun ⟨y, hy⟩ ↦ by
        have hNy : nRel (DihedralGroup n) a y := nRel_symm (Quotient.exact (by simpa using hy))
        have hyH : y ∈ H := by obtain ⟨hyH, _, _⟩ := hmem_of_nRel hNy; exact hyH
        have hy1 : (⟨y, hyH⟩ : H) ≠ 1 := by obtain ⟨_, hy1, _⟩ := hmem_of_nRel hNy; exact hy1
        have hNH : nRel H aH ⟨y, hyH⟩ := by obtain ⟨_, _, hNH⟩ := hmem_of_nRel hNy; exact hNH
        exact ⟨⟨⟨y, hyH⟩, hy1⟩, Set.mem_singleton_iff.mpr (Quotient.sound (nRel_symm hNH))⟩
      invFun := fun ⟨⟨⟨y, hyH⟩, hy1⟩, hNH⟩ ↦
        ⟨y, Set.mem_singleton_iff.mpr (Quotient.sound (nRel_symm
          ((dihedral_nRel_r_one_iff hn y).mpr
            ⟨fun h ↦ hy1 (Subtype.ext h), hyH,
              nRel_symm (Quotient.exact (Set.mem_singleton_iff.mp hNH))⟩)))⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨⟨⟨_, _⟩, _⟩, _⟩ ↦ rfl }
  let e2 : (Quotient.mk (nSubSetoid (DihedralGroup n)) ⁻¹'
        {Quotient.mk (nSubSetoid (DihedralGroup n)) ⟨a, ha1⟩}) ≃
      (Quotient.mk (nSubSetoid H) ⁻¹' {Quotient.mk (nSubSetoid H) ⟨aH, haH_ne1⟩}) :=
    { toFun := fun ⟨⟨y, _⟩, hy⟩ ↦ by
        have hNy : nRel (DihedralGroup n) a y :=
          nRel_symm (Quotient.exact (Set.mem_singleton_iff.mp hy))
        have hyH : y ∈ H := by obtain ⟨hyH, _, _⟩ := hmem_of_nRel hNy; exact hyH
        have hy1 : (⟨y, hyH⟩ : H) ≠ 1 := by obtain ⟨_, hy1, _⟩ := hmem_of_nRel hNy; exact hy1
        have hNH : nRel H aH ⟨y, hyH⟩ := by obtain ⟨_, _, hNH⟩ := hmem_of_nRel hNy; exact hNH
        exact ⟨⟨⟨y, hyH⟩, hy1⟩, Set.mem_singleton_iff.mpr (Quotient.sound (nRel_symm hNH))⟩
      invFun := fun ⟨⟨⟨y, hyH⟩, hy1⟩, hNH⟩ ↦
        ⟨⟨y, fun h ↦ hy1 (Subtype.ext h)⟩,
          Set.mem_singleton_iff.mpr (Quotient.sound (nRel_symm
            ((dihedral_nRel_r_one_iff hn y).mpr
              ⟨fun h ↦ hy1 (Subtype.ext h), hyH,
                nRel_symm (Quotient.exact (Set.mem_singleton_iff.mp hNH))⟩)))⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨⟨⟨_, _⟩, _⟩, _⟩ ↦ rfl }
  have hcyc := cyclic_proper_weightFun_generator haH_gen haH_ne1
  rw [haH_ord, hH_card] at hcyc
  refine ⟨?_, ?_⟩
  · rw [weightFun_apply, Nat.card_congr e1]
    exact hcyc
  · rw [weightFun_apply, Nat.card_congr e2]
    exact hcyc

/-- **Chapter 6 `w_N` formula (`D_n` pair `{[b]_N, [a]_N}`, lines 4449–4454)**: for `2 ≤ n`,
`b = DihedralGroup.sr i`, and `a = DihedralGroup.r 1`, the subset `{[b]_N, [a]_N}` in
`P*(D_n) / N` has `setWeight` equal to `if IsPrimePow n then n else Nat.totient n + 1`. -/
theorem dihedral_setWeight_sr_r_one {n : ℕ} [NeZero n] (hn : 2 ≤ n) (i : ZMod n) :
    let a : DihedralGroup n := DihedralGroup.r 1
    let b : DihedralGroup n := DihedralGroup.sr i
    let ha1 : a ≠ 1 := dihedral_r_one_ne_one hn
    let hb1 : b ≠ 1 := dihedral_sr_ne_one i
    let s := Setoid.comap (Subtype.val : {x : DihedralGroup n // x ≠ 1} → DihedralGroup n)
      (nSetoid (DihedralGroup n))
    let ca := Quotient.mk s ⟨a, ha1⟩
    let cb := Quotient.mk s ⟨b, hb1⟩
    setWeight s ({cb, ca} : Set _) =
      if IsPrimePow n then n else Nat.totient n + 1 := by
  intro a b ha1 hb1 s ca cb
  have hne : cb ≠ ca := fun h ↦ by
    have hN : nRel (DihedralGroup n) b a := Quotient.exact h
    have ha_eq := (dihedral_nRel_sr_iff hn i).mp hN
    dsimp only [a] at ha_eq
    cases ha_eq
  have hset : ({cb, ca} : Set _) = {c | c ∈ [cb, ca]} := by ext; simp
  rw [hset, setWeight_eq_sum_map _ (by simp [hne]), List.map_cons, List.map_singleton,
    List.sum_cons, List.sum_singleton, (dihedral_weightFun_sr hn i).2,
    (dihedral_weightFun_r_one hn).2]
  by_cases hpp : IsPrimePow n <;> simp [hpp] <;> omega

end WeightFormulas

/-! ### 2. Worked Example `C_2 × C_4` (Chapter 6, Lines 4660–4697, Fig. `\label{C_2xC_4}`) -/

section ExampleC2xC4

private abbrev C2C4 := Multiplicative (ZMod 2 × ZMod 4)

private def c2c4Elem (a : ZMod 2) (b : ZMod 4) : C2C4 := Multiplicative.ofAdd (a, b)

private lemma c2c4_pow_four (x : C2C4) : x ^ 4 = 1 := by
  obtain ⟨p, rfl⟩ : ∃ p : ZMod 2 × ZMod 4, Multiplicative.ofAdd p = x := ⟨x.toAdd, rfl⟩
  change Multiplicative.ofAdd ((4 : ℕ) • p) = Multiplicative.ofAdd (0, 0)
  congr 1
  revert p
  decide

private lemma c2c4_mem_zpowers_iff (x y : C2C4) :
    y ∈ Subgroup.zpowers x ↔ ∃ k : Fin 4, x ^ k.1 = y :=
  mem_zpowers_iff_exists_fin_pow (by decide) c2c4_pow_four x y

private def c2c4AdjB (x y : C2C4) : Bool :=
  decide (x ≠ y ∧ ((∃ k : Fin 4, x ^ k.1 = y) ∨ (∃ k : Fin 4, y ^ k.1 = x)))

private def c2c4ClosedB (x y : C2C4) : Bool :=
  decide (x = y) || c2c4AdjB x y

private def c2c4NRelB (x y : C2C4) : Bool :=
  decide (∀ z : C2C4, c2c4ClosedB x z = c2c4ClosedB y z)

private lemma c2c4_adj_iff_b (x y : C2C4) :
    (Group.powerGraph C2C4).Adj x y ↔ c2c4AdjB x y = true := by
  simp only [Group.powerGraph_adj, c2c4_mem_zpowers_iff, c2c4AdjB, decide_eq_true_eq]
  tauto

private lemma c2c4_closed_iff_b (x z : C2C4) :
    z ∈ (Group.powerGraph C2C4).closedNeighborSet x ↔ c2c4ClosedB x z = true := by
  rw [SimpleGraph.mem_closedNeighborSet, c2c4_adj_iff_b, c2c4ClosedB, Bool.or_eq_true,
    decide_eq_true_eq, eq_comm]

private lemma c2c4_nRel_iff_b (x y : C2C4) :
    nRel C2C4 x y ↔ c2c4NRelB x y = true := by
  rw [nRel_def, Set.ext_iff]
  simp only [c2c4_closed_iff_b, c2c4NRelB, decide_eq_true_eq]
  exact ⟨fun h z ↦ Bool.eq_iff_iff.mpr (h z), fun h z ↦ by rw [h z]⟩

private def c2c4Reps : List {g : C2C4 // g ≠ 1} :=
  [⟨c2c4Elem 0 1, by decide⟩,
   ⟨c2c4Elem 0 2, by decide⟩,
   ⟨c2c4Elem 1 1, by decide⟩,
   ⟨c2c4Elem 1 0, by decide⟩,
   ⟨c2c4Elem 1 2, by decide⟩]

private lemma c2c4_reps_cover :
    ∀ u : {g : C2C4 // g ≠ 1}, ∃ r ∈ c2c4Reps, c2c4NRelB u.1 r.1 = true := by
  decide

private lemma c2c4_reps_pair_ne :
    ∀ i j : Fin 5, i ≠ j →
      c2c4NRelB (c2c4Reps.get (i.cast (by decide))).1
        (c2c4Reps.get (j.cast (by decide))).1 = false := by
  decide

private lemma c2c4_reps_adj_iff :
    ∀ i j : Fin 5,
      c2c4AdjB (c2c4Reps.get (i.cast (by decide))).1
        (c2c4Reps.get (j.cast (by decide))).1 = true ↔
        (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 1) ∨ (i = 1 ∧ j = 2) := by
  decide

private lemma c2c4_orderOf_le_four : ∀ x : C2C4, orderOf x ≤ 4 := fun x ↦
  Nat.le_of_dvd (by decide) (orderOf_dvd_iff_pow_eq_one.mpr (c2c4_pow_four x))

private lemma c2c4_deg_le_one_not_mem_cycle {C : List C2C4}
    (hC : IsSimpleCycle (Group.powerGraph C2C4) C) {v : C2C4}
    (hdeg : ∀ u : C2C4, (Group.powerGraph C2C4).Adj v u → u = 1) : v ∉ C := by
  intro hv
  obtain ⟨u, w, huw, hvu, hvw⟩ := hC.two_distinct_neighbors hv
  exact huw ((hdeg u hvu).trans (hdeg w hvw).symm)

/-- **Chapter 6 Worked Example (`C_2 × C_4`, lines 4660–4697, Fig. `\label{C_2xC_4}`)**:
on `G = Multiplicative (ZMod 2 × ZMod 4)`:
1. `Monoid.maxOrder G = 4`;
2. `maxPathWeight G = 5`, attained uniquely (up to reversal) by the `2`-edge path
   `[c₁, c_w, c₂]` in `properNQuotientGraph G` joining `c₁ = ⟦(0, 1)⟧` (weight `2`),
   `c_w = ⟦(0, 2)⟧` (weight `1`), and `c₂ = ⟦(1, 1)⟧` (weight `2`);
3. `maxCycleLength (Group.powerGraph G) = 6 = maxPathWeight G + 1` (the two isolated involutions
   `(1, 0)` and `(1, 2)` have degree `1` in `P(G)` and cannot lie on any cycle);
4. `Monoid.maxOrder G < (maxPathWeight G + 1 : ℕ∞)` (`4 < 6`). -/
theorem c2ProdC4_example :
    let G := Multiplicative (ZMod 2 × ZMod 4)
    let c₁ := Quotient.mk (Setoid.comap Subtype.val (nSetoid G))
      ⟨Multiplicative.ofAdd (0, 1), by decide⟩
    let cw := Quotient.mk (Setoid.comap Subtype.val (nSetoid G))
      ⟨Multiplicative.ofAdd (0, 2), by decide⟩
    let c₂ := Quotient.mk (Setoid.comap Subtype.val (nSetoid G))
      ⟨Multiplicative.ofAdd (1, 1), by decide⟩
    Monoid.maxOrder G = 4 ∧
      maxPathWeight G = 5 ∧
      IsSimplePath (properNQuotientGraph G) [c₁, cw, c₂] ∧
      setWeight (Setoid.comap Subtype.val (nSetoid G)) {c | c ∈ [c₁, cw, c₂]} = 5 ∧
      (∀ W : List (Quotient (Setoid.comap Subtype.val (nSetoid G))),
        IsSimplePath (properNQuotientGraph G) W →
        setWeight (Setoid.comap Subtype.val (nSetoid G)) {c | c ∈ W} = 5 →
        W = [c₁, cw, c₂] ∨ W = [c₂, cw, c₁]) ∧
      maxCycleLength (Group.powerGraph G) = 6 ∧
      maxCycleLength (Group.powerGraph G) = maxPathWeight G + 1 ∧
      Monoid.maxOrder G < (maxPathWeight G + 1 : ℕ∞) := by
  intro G c₁ cw c₂
  let r0 := c2c4Reps.get (⟨0, by decide⟩ : Fin 5)
  let r1 := c2c4Reps.get (⟨1, by decide⟩ : Fin 5)
  let r2 := c2c4Reps.get (⟨2, by decide⟩ : Fin 5)
  let r3 := c2c4Reps.get (⟨3, by decide⟩ : Fin 5)
  let r4 := c2c4Reps.get (⟨4, by decide⟩ : Fin 5)
  let q0 : NQuot G := Quotient.mk (nSubSetoid G) r0
  let q1 : NQuot G := Quotient.mk (nSubSetoid G) r1
  let q2 : NQuot G := Quotient.mk (nSubSetoid G) r2
  let q3 : NQuot G := Quotient.mk (nSubSetoid G) r3
  let q4 : NQuot G := Quotient.mk (nSubSetoid G) r4
  have hq0_eq : q0 = c₁ := rfl
  have hq1_eq : q1 = cw := rfl
  have hq2_eq : q2 = c₂ := rfl
  have hrep_ne : ∀ i j : Fin 5, i ≠ j →
      Quotient.mk (nSubSetoid G) (c2c4Reps.get (i.cast (by decide))) ≠
        Quotient.mk (nSubSetoid G) (c2c4Reps.get (j.cast (by decide))) := by
    intro i j hij h
    have hf := (c2c4_nRel_iff_b _ _).mp (Quotient.exact h)
    rw [c2c4_reps_pair_ne i j hij] at hf
    cases hf
  have hq01 : q0 ≠ q1 := hrep_ne 0 1 (by decide)
  have hq02 : q0 ≠ q2 := hrep_ne 0 2 (by decide)
  have hq12 : q1 ≠ q2 := hrep_ne 1 2 (by decide)
  have hcov : ∀ q : NQuot G, q = q0 ∨ q = q1 ∨ q = q2 ∨ q = q3 ∨ q = q4 := by
    intro q
    obtain ⟨u, rfl⟩ := Quotient.exists_rep q
    obtain ⟨r, hr_mem, hr_b⟩ := c2c4_reps_cover u
    have hq_eq : Quotient.mk (nSubSetoid G) u = Quotient.mk (nSubSetoid G) r :=
      Quotient.sound ((c2c4_nRel_iff_b u.1 r.1).mpr hr_b)
    rw [hq_eq]
    simp only [c2c4Reps, List.mem_cons, List.not_mem_nil, or_false] at hr_mem
    rcases hr_mem with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  have hadj_q : ∀ i j : Fin 5,
      (properNQuotientGraph G).Adj
        (Quotient.mk (nSubSetoid G) (c2c4Reps.get (i.cast (by decide))))
        (Quotient.mk (nSubSetoid G) (c2c4Reps.get (j.cast (by decide)))) ↔
      (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 1) ∨ (i = 1 ∧ j = 2) := by
    intro i j
    refine ⟨fun hadj ↦ ?_, fun h ↦ ?_⟩
    · have hp := proper_adj_of_quot_adj hadj rfl rfl
      exact (c2c4_reps_adj_iff i j).mp ((c2c4_adj_iff_b _ _).mp hp)
    · have hij : i ≠ j := by rintro rfl; omega
      have hp : (Group.powerGraph G).Adj
          (c2c4Reps.get (i.cast (by decide))).1 (c2c4Reps.get (j.cast (by decide))).1 :=
        (c2c4_adj_iff_b _ _).mpr ((c2c4_reps_adj_iff i j).mpr h)
      exact SimpleGraph.quotientGraph_adj_iff.mpr
        ⟨hrep_ne i j hij, _, _, hp, rfl, rfl⟩
  have hwt_q0 : weightFun (nSubSetoid G) q0 = 2 := by
    have hpre : (Quotient.mk (nSubSetoid G) ⁻¹' {q0}) =
        {⟨c2c4Elem 0 1, by decide⟩, ⟨c2c4Elem 0 3, by decide⟩} := by
      ext u; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_insert_iff,
        Subtype.ext_iff]
      dsimp only [q0, r0]; rw [Quotient.eq]
      change nRel G u.1 (c2c4Elem 0 1) ↔ u.1 = c2c4Elem 0 1 ∨ u.1 = c2c4Elem 0 3
      rw [c2c4_nRel_iff_b]
      revert u; decide
    have hne : (⟨c2c4Elem 0 1, by decide⟩ : {g : C2C4 // g ≠ 1}) ≠ ⟨c2c4Elem 0 3, by decide⟩ := by
      decide
    rw [weightFun_apply, hpre, Nat.card_coe_set_eq, Set.ncard_pair hne]
  have hwt_q1 : weightFun (nSubSetoid G) q1 = 1 := by
    have hpre : (Quotient.mk (nSubSetoid G) ⁻¹' {q1}) = {⟨c2c4Elem 0 2, by decide⟩} := by
      ext u; simp only [Set.mem_preimage, Set.mem_singleton_iff, Subtype.ext_iff]
      dsimp only [q1, r1]; rw [Quotient.eq]
      change nRel G u.1 (c2c4Elem 0 2) ↔ u.1 = c2c4Elem 0 2
      rw [c2c4_nRel_iff_b]
      revert u; decide
    rw [weightFun_apply, hpre, Nat.card_coe_set_eq, Set.ncard_singleton]
  have hwt_q2 : weightFun (nSubSetoid G) q2 = 2 := by
    have hpre : (Quotient.mk (nSubSetoid G) ⁻¹' {q2}) =
        {⟨c2c4Elem 1 1, by decide⟩, ⟨c2c4Elem 1 3, by decide⟩} := by
      ext u; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_insert_iff,
        Subtype.ext_iff]
      dsimp only [q2, r2]; rw [Quotient.eq]
      change nRel G u.1 (c2c4Elem 1 1) ↔ u.1 = c2c4Elem 1 1 ∨ u.1 = c2c4Elem 1 3
      rw [c2c4_nRel_iff_b]
      revert u; decide
    have hne : (⟨c2c4Elem 1 1, by decide⟩ : {g : C2C4 // g ≠ 1}) ≠ ⟨c2c4Elem 1 3, by decide⟩ := by
      decide
    rw [weightFun_apply, hpre, Nat.card_coe_set_eq, Set.ncard_pair hne]
  have hwt_q3 : weightFun (nSubSetoid G) q3 = 1 := by
    have hpre : (Quotient.mk (nSubSetoid G) ⁻¹' {q3}) = {⟨c2c4Elem 1 0, by decide⟩} := by
      ext u; simp only [Set.mem_preimage, Set.mem_singleton_iff, Subtype.ext_iff]
      dsimp only [q3, r3]; rw [Quotient.eq]
      change nRel G u.1 (c2c4Elem 1 0) ↔ u.1 = c2c4Elem 1 0
      rw [c2c4_nRel_iff_b]
      revert u; decide
    rw [weightFun_apply, hpre, Nat.card_coe_set_eq, Set.ncard_singleton]
  have hwt_q4 : weightFun (nSubSetoid G) q4 = 1 := by
    have hpre : (Quotient.mk (nSubSetoid G) ⁻¹' {q4}) = {⟨c2c4Elem 1 2, by decide⟩} := by
      ext u; simp only [Set.mem_preimage, Set.mem_singleton_iff, Subtype.ext_iff]
      dsimp only [q4, r4]; rw [Quotient.eq]
      change nRel G u.1 (c2c4Elem 1 2) ↔ u.1 = c2c4Elem 1 2
      rw [c2c4_nRel_iff_b]
      revert u; decide
    rw [weightFun_apply, hpre, Nat.card_coe_set_eq, Set.ncard_singleton]
  have hpath012 : IsSimplePath (properNQuotientGraph G) [q0, q1, q2] := by
    refine ⟨List.cons_ne_nil _ _, ?_, ?_⟩
    · simp [List.nodup_cons, hq01, hq02, hq12]
    · rw [List.isChain_cons_cons, List.isChain_cons_cons]
      exact ⟨(hadj_q 0 1).mpr (Or.inl ⟨rfl, rfl⟩),
        (hadj_q 1 2).mpr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))), List.isChain_singleton _⟩
  have hwt012 : setWeight (nSubSetoid G) {c | c ∈ [q0, q1, q2]} = 5 := by
    rw [setWeight_eq_sum_map _ hpath012.2.1]
    simp [hwt_q0, hwt_q1, hwt_q2]
  have hno_adj3 : ∀ q : NQuot G, ¬ (properNQuotientGraph G).Adj q3 q := by
    intro q hadj
    rcases hcov q with rfl | rfl | rfl | rfl | rfl
    · have := (hadj_q 3 0).mp hadj; omega
    · have := (hadj_q 3 1).mp hadj; omega
    · have := (hadj_q 3 2).mp hadj; omega
    · have := (hadj_q 3 3).mp hadj; omega
    · have := (hadj_q 3 4).mp hadj; omega
  have hno_adj4 : ∀ q : NQuot G, ¬ (properNQuotientGraph G).Adj q4 q := by
    intro q hadj
    rcases hcov q with rfl | rfl | rfl | rfl | rfl
    · have := (hadj_q 4 0).mp hadj; omega
    · have := (hadj_q 4 1).mp hadj; omega
    · have := (hadj_q 4 2).mp hadj; omega
    · have := (hadj_q 4 3).mp hadj; omega
    · have := (hadj_q 4 4).mp hadj; omega
  have h_in_012 : ∀ {x y : NQuot G}, (properNQuotientGraph G).Adj x y →
      x = q0 ∨ x = q1 ∨ x = q2 := by
    intro x y hadj
    rcases hcov x with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
    · exact (hno_adj3 y hadj).elim
    · exact (hno_adj4 y hadj).elim
  have huniq : ∀ W : List (NQuot G), IsSimplePath (properNQuotientGraph G) W →
      5 ≤ setWeight (nSubSetoid G) {c | c ∈ W} →
      (W = [q0, q1, q2] ∨ W = [q2, q1, q0]) ∧
        setWeight (nSubSetoid G) {c | c ∈ W} = 5 := by
    intro W hW hge
    rcases W with _ | ⟨a, _ | ⟨b, _ | ⟨d, _ | ⟨e, t⟩⟩⟩⟩
    · exact (hW.1 rfl).elim
    · rw [setWeight_eq_sum_map _ hW.2.1, List.map_singleton, List.sum_singleton] at hge
      rcases hcov a with rfl | rfl | rfl | rfl | rfl <;> omega
    · rw [setWeight_eq_sum_map _ hW.2.1, List.map_cons, List.map_singleton,
        List.sum_cons, List.sum_singleton] at hge
      rcases hcov a with rfl | rfl | rfl | rfl | rfl <;>
        rcases hcov b with rfl | rfl | rfl | rfl | rfl <;> omega
    · have hab := (List.isChain_cons_cons.mp hW.2.2).1
      have hbd := (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hW.2.2).2).1
      have hnd3 : a ≠ b ∧ a ≠ d ∧ b ≠ d := by
        have := hW.2.1
        simp only [List.nodup_cons, List.mem_cons, not_or] at this
        exact ⟨this.1.1, this.1.2.1, this.2.1.1⟩
      rcases h_in_012 hab with rfl | rfl | rfl
      · rcases h_in_012 hab.symm with rfl | rfl | rfl
        · exact (hnd3.1 rfl).elim
        · rcases h_in_012 hbd.symm with rfl | rfl | rfl
          · exact (hnd3.2.1 rfl).elim
          · exact (hnd3.2.2 rfl).elim
          · exact ⟨Or.inl rfl, hwt012⟩
        · have := (hadj_q 0 2).mp hab; omega
      · rcases h_in_012 hab.symm with rfl | rfl | rfl
        · rcases h_in_012 hbd.symm with rfl | rfl | rfl
          · exact (hnd3.2.2 rfl).elim
          · exact (hnd3.2.1 rfl).elim
          · have := (hadj_q 0 2).mp hbd; omega
        · exact (hnd3.1 rfl).elim
        · rcases h_in_012 hbd.symm with rfl | rfl | rfl
          · have := (hadj_q 2 0).mp hbd; omega
          · exact (hnd3.2.1 rfl).elim
          · exact (hnd3.2.2 rfl).elim
      · rcases h_in_012 hab.symm with rfl | rfl | rfl
        · have := (hadj_q 2 0).mp hab; omega
        · rcases h_in_012 hbd.symm with rfl | rfl | rfl
          · exact ⟨Or.inr rfl, by
              rw [setWeight_eq_sum_map _ hW.2.1]; simp [hwt_q2, hwt_q1, hwt_q0]⟩
          · exact (hnd3.2.2 rfl).elim
          · exact (hnd3.2.1 rfl).elim
        · exact (hnd3.1 rfl).elim
    · exfalso
      have h1 := (List.isChain_cons_cons.mp hW.2.2).1
      have h2 := (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hW.2.2).2).1
      have h3 := (List.isChain_cons_cons.mp
        (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hW.2.2).2).2).1
      have hnd4 : a ≠ b ∧ a ≠ d ∧ a ≠ e ∧ b ≠ d ∧ b ≠ e ∧ d ≠ e := by
        have := hW.2.1
        simp only [List.nodup_cons, List.mem_cons, not_or] at this
        exact ⟨this.1.1, this.1.2.1, this.1.2.2.1,
          this.2.1.1, this.2.1.2.1, this.2.2.1.1⟩
      rcases h_in_012 h1 with rfl | rfl | rfl <;>
        rcases h_in_012 h1.symm with rfl | rfl | rfl <;>
        rcases h_in_012 h2.symm with rfl | rfl | rfl <;>
        rcases h_in_012 h3.symm with rfl | rfl | rfl <;>
        first
        | exact hnd4.1 rfl
        | exact hnd4.2.1 rfl
        | exact hnd4.2.2.1 rfl
        | exact hnd4.2.2.2.1 rfl
        | exact hnd4.2.2.2.2.1 rfl
        | exact hnd4.2.2.2.2.2 rfl
  have hmax_wt : maxPathWeight G = 5 := by
    refine le_antisymm ?_ (hwt012 ▸ setWeight_le_maxPathWeight hpath012)
    obtain ⟨W, hW, hW_wt⟩ := exists_isSimplePath_weight_eq_maxPathWeight G
    change setWeight (nSubSetoid G) {c : NQuot G | c ∈ W} = maxPathWeight G at hW_wt
    by_cases h5 : 5 ≤ setWeight (nSubSetoid G) {c : NQuot G | c ∈ W}
    · rw [← hW_wt]
      exact (huniq W hW h5).2.le
    · omega
  have hord01 : orderOf (c2c4Elem 0 1) = 4 := by
    rw [Nat.eq_iff_le_and_ge]
    refine ⟨c2c4_orderOf_le_four _, ?_⟩
    by_contra hlt
    have hpos := orderOf_pos (c2c4Elem 0 1)
    have hpow := pow_orderOf_eq_one (c2c4Elem 0 1)
    interval_cases orderOf (c2c4Elem 0 1) <;>
      (revert hpow; decide)
  have hmax_ord : Monoid.maxOrder G = 4 := by
    refine le_antisymm ?_ ?_
    · obtain ⟨x, hx⟩ := finite_exists_orderOf_eq_monoid_maxOrder G
      rw [← hx]
      exact Nat.cast_le.mpr (c2c4_orderOf_le_four x)
    · have hle4 := finite_orderOf_le_monoid_maxOrder (G := G) (c2c4Elem 0 1)
      rw [hord01] at hle4
      exact hle4
  have hdeg10 : ∀ u : G, (Group.powerGraph G).Adj (c2c4Elem 1 0) u → u = 1 := by
    intro u hu
    have hb := (c2c4_adj_iff_b (c2c4Elem 1 0) u).mp hu
    clear hu; revert u; decide
  have hdeg12 : ∀ u : G, (Group.powerGraph G).Adj (c2c4Elem 1 2) u → u = 1 := by
    intro u hu
    have hb := (c2c4_adj_iff_b (c2c4Elem 1 2) u).mp hu
    clear hu; revert u; decide
  have hmax_cyc : maxCycleLength (Group.powerGraph G) = 6 := by
    have hge : 6 ≤ maxCycleLength (Group.powerGraph G) := by
      have := maxCycleLength_ge_maxWeight_add_one_of_two_le (G := G) (by omega)
      omega
    refine le_antisymm ?_ hge
    obtain ⟨C, hC, hC_len⟩ := exists_isSimpleCycle_length_eq_maxCycleLength
      (by
        obtain ⟨C₀, hC₀, _⟩ := exists_isSimpleCycle_of_three_le_orderOf
          (G := G) (x := c2c4Elem 0 1) (by omega)
        exact ⟨C₀, hC₀⟩)
    classical
    let S : Finset G := Finset.univ \ {c2c4Elem 1 0, c2c4Elem 1 2}
    have hsub : C.toFinset ⊆ S := by
      intro x hx
      have hxC := List.mem_toFinset.mp hx
      simp only [S, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, not_or]
      exact ⟨fun h ↦ c2c4_deg_le_one_not_mem_cycle hC hdeg10 (h ▸ hxC),
        fun h ↦ c2c4_deg_le_one_not_mem_cycle hC hdeg12 (h ▸ hxC)⟩
    have hcardS : S.card = 6 := by decide
    rw [← hC_len, ← List.toFinset_card_of_nodup hC.2.1]
    exact (Finset.card_le_card hsub).trans hcardS.le
  refine ⟨hmax_ord, hmax_wt, hq0_eq ▸ hq1_eq ▸ hq2_eq ▸ hpath012,
    hq0_eq ▸ hq1_eq ▸ hq2_eq ▸ hwt012, ?_, hmax_cyc, by omega, ?_⟩
  · intro W hW hW_wt
    change setWeight (nSubSetoid G) {c : NQuot G | c ∈ W} = 5 at hW_wt
    have := (huniq W hW hW_wt.ge).1
    simpa only [hq0_eq, hq1_eq, hq2_eq] using this
  · rw [hmax_ord, hmax_wt]
    decide

end ExampleC2xC4

/-! ### 3. Worked Example `C_2 × C_{10}` (Chapter 6, Lines 4520–4658, Fig. `\label{C_2xC_10}`) -/

section ExampleC2xC10

private abbrev C2C10 := Multiplicative (ZMod 2 × ZMod 10)

private def c2c10Elem (a : ZMod 2) (b : ZMod 10) : C2C10 := Multiplicative.ofAdd (a, b)

private lemma c2c10_pow_ten (x : C2C10) : x ^ 10 = 1 := by
  obtain ⟨p, rfl⟩ : ∃ p : ZMod 2 × ZMod 10, Multiplicative.ofAdd p = x := ⟨x.toAdd, rfl⟩
  change Multiplicative.ofAdd ((10 : ℕ) • p) = Multiplicative.ofAdd (0, 0)
  congr 1
  revert p
  decide

private lemma c2c10_mem_zpowers_iff (x y : C2C10) :
    y ∈ Subgroup.zpowers x ↔ ∃ k : Fin 10, x ^ k.1 = y :=
  mem_zpowers_iff_exists_fin_pow (by decide) c2c10_pow_ten x y

private def c2c10AdjB (x y : C2C10) : Bool :=
  decide (x ≠ y ∧ ((∃ k : Fin 10, x ^ k.1 = y) ∨ (∃ k : Fin 10, y ^ k.1 = x)))

private def c2c10ClosedB (x y : C2C10) : Bool :=
  decide (x = y) || c2c10AdjB x y

private def c2c10NRelB (x y : C2C10) : Bool :=
  decide (∀ z : C2C10, c2c10ClosedB x z = c2c10ClosedB y z)

private lemma c2c10_adj_iff_b (x y : C2C10) :
    (Group.powerGraph C2C10).Adj x y ↔ c2c10AdjB x y = true := by
  simp only [Group.powerGraph_adj, c2c10_mem_zpowers_iff, c2c10AdjB, decide_eq_true_eq]
  tauto

private lemma c2c10_closed_iff_b (x z : C2C10) :
    z ∈ (Group.powerGraph C2C10).closedNeighborSet x ↔ c2c10ClosedB x z = true := by
  rw [SimpleGraph.mem_closedNeighborSet, c2c10_adj_iff_b, c2c10ClosedB, Bool.or_eq_true,
    decide_eq_true_eq, eq_comm]

private lemma c2c10_nRel_iff_b (x y : C2C10) :
    nRel C2C10 x y ↔ c2c10NRelB x y = true := by
  rw [nRel_def, Set.ext_iff]
  simp only [c2c10_closed_iff_b, c2c10NRelB, decide_eq_true_eq]
  exact ⟨fun h z ↦ Bool.eq_iff_iff.mpr (h z), fun h z ↦ by rw [h z]⟩

private def c2c10Reps : List {g : C2C10 // g ≠ 1} :=
  [⟨c2c10Elem 0 2, by decide⟩,
   ⟨c2c10Elem 0 1, by decide⟩,
   ⟨c2c10Elem 0 5, by decide⟩,
   ⟨c2c10Elem 1 1, by decide⟩,
   ⟨c2c10Elem 1 5, by decide⟩,
   ⟨c2c10Elem 1 2, by decide⟩,
   ⟨c2c10Elem 1 0, by decide⟩]

private def c2c10EdgeB (i j : Fin 7) : Bool :=
  decide ((i = 0 ∧ (j = 1 ∨ j = 3 ∨ j = 5)) ∨
    (j = 0 ∧ (i = 1 ∨ i = 3 ∨ i = 5)) ∨
    (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨
    (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 3) ∨
    (i = 5 ∧ j = 6) ∨ (i = 6 ∧ j = 5))

private def c2c10Arm : Fin 7 → Fin 3
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 1
  | 4 => 1
  | 5 => 2
  | 6 => 2

private lemma c2c10_reps_cover :
    ∀ u : {g : C2C10 // g ≠ 1}, ∃ i : Fin 7,
      c2c10NRelB u.1 (c2c10Reps.get (i.cast (by decide))).1 = true := by
  decide

private lemma c2c10_reps_pair_ne :
    ∀ i j : Fin 7, i ≠ j →
      c2c10NRelB (c2c10Reps.get (i.cast (by decide))).1
        (c2c10Reps.get (j.cast (by decide))).1 = false := by
  decide

private lemma c2c10_reps_adj_eq :
    ∀ i j : Fin 7,
      c2c10AdjB (c2c10Reps.get (i.cast (by decide))).1
        (c2c10Reps.get (j.cast (by decide))).1 = c2c10EdgeB i j := by
  decide

private lemma c2c10_edge_same_arm {i j : Fin 7} (hi : i ≠ 0) (hj : j ≠ 0)
    (he : c2c10EdgeB i j = true) : c2c10Arm i = c2c10Arm j := by
  revert i j
  decide

private lemma c2c10_chain_same_arm {f : NQuot C2C10 → Fin 7}
    (hadj_arm : ∀ {u v : NQuot C2C10},
      (properNQuotientGraph C2C10).Adj u v → f u ≠ 0 → f v ≠ 0 →
      c2c10Arm (f u) = c2c10Arm (f v)) :
    ∀ {L : List (NQuot C2C10)}, L.IsChain (properNQuotientGraph C2C10).Adj →
      (∀ u ∈ L, f u ≠ 0) →
      ∀ u ∈ L, ∀ v ∈ L, c2c10Arm (f u) = c2c10Arm (f v)
  | [], _, _, _, hu, _, _ => by cases hu
  | [_], _, _, u, hu, v, hv => by
    rw [List.mem_singleton.mp hu, List.mem_singleton.mp hv]
  | a :: b :: t, hch, hne0, u, hu, v, hv => by
    obtain ⟨hab, hbt⟩ := List.isChain_cons_cons.mp hch
    have hab_arm : c2c10Arm (f a) = c2c10Arm (f b) :=
      hadj_arm hab (hne0 a List.mem_cons_self)
        (hne0 b (List.mem_cons_of_mem a List.mem_cons_self))
    have ih := c2c10_chain_same_arm hadj_arm hbt (fun x hx ↦ hne0 x (List.mem_cons_of_mem a hx))
    rcases List.mem_cons.mp hu with rfl | hu' <;> rcases List.mem_cons.mp hv with rfl | hv'
    · rfl
    · exact hab_arm.trans (ih b List.mem_cons_self v hv')
    · exact (hab_arm.trans (ih b List.mem_cons_self u hu')).symm
    · exact ih u hu' v hv'

private lemma c2c10_orderOf_le_ten : ∀ x : C2C10, orderOf x ≤ 10 := fun x ↦
  Nat.le_of_dvd (by decide) (orderOf_dvd_iff_pow_eq_one.mpr (c2c10_pow_ten x))

private lemma c2c10_natCard_ne_sub_one {α : Type*} (a : α) :
    Nat.card {x : α // x ≠ a} = Nat.card α - 1 := by
  rw [Nat.card_congr (⟨fun x ↦ ⟨x.1, Set.mem_univ _, x.2⟩, fun x ↦ ⟨x.1, x.2.2⟩,
    fun _ ↦ rfl, fun _ ↦ rfl⟩ : {x : α // x ≠ a} ≃ ↥((Set.univ : Set α) \ {a})),
    Nat.card_coe_set_eq, Set.ncard_sdiff_singleton_of_mem (Set.mem_univ a), Set.ncard_univ]

private def c2c10Cycle : List C2C10 :=
  [c2c10Elem 0 0,
   c2c10Elem 0 5, c2c10Elem 0 1, c2c10Elem 0 3, c2c10Elem 0 7, c2c10Elem 0 9,
   c2c10Elem 0 2, c2c10Elem 0 4, c2c10Elem 0 6,
   c2c10Elem 1 2, c2c10Elem 1 4, c2c10Elem 1 0, c2c10Elem 1 6, c2c10Elem 1 8,
   c2c10Elem 0 8,
   c2c10Elem 1 1, c2c10Elem 1 3, c2c10Elem 1 7, c2c10Elem 1 9, c2c10Elem 1 5]

private lemma c2c10Cycle_nodup : c2c10Cycle.Nodup := by decide

private lemma c2c10Cycle_chain_b : (c2c10Cycle.IsChain (fun x y ↦ c2c10AdjB x y = true)) := by
  decide

private lemma c2c10Cycle_close_b :
    c2c10AdjB (c2c10Cycle.getLast (by decide)) (c2c10Cycle.head (by decide)) = true := by
  decide

private lemma c2c10Cycle_mem_all : ∀ x : C2C10, x ∈ c2c10Cycle := by
  intro x
  obtain ⟨p, rfl⟩ : ∃ p : ZMod 2 × ZMod 10, Multiplicative.ofAdd p = x := ⟨x.toAdd, rfl⟩
  revert p
  decide

/-- **Chapter 6 Worked Example (`C_2 × C_{10}`, lines 4520–4658, Fig. `\label{C_2xC_10}`)**:
on `G = Multiplicative (ZMod 2 × ZMod 10)`:
1. `Monoid.maxOrder G = 10`;
2. `maxPathWeight G = 14`, attained by the spider path `[c₀₅, c₀₁, c₀₂, c₁₁, c₁₅]` in
   `properNQuotientGraph G` of weights `1 + 4 + 4 + 4 + 1 = 14`;
3. `Monoid.maxOrder G < (maxPathWeight G + 1 : ℕ∞)` (`10 < 15`);
4. the equality condition of `\label{Weigth-length}` fails at the hub `c₀₂ = ⟦(0, 2)⟧`
   (weight `4 ≥ 2`) and the adjacent third-arm class `c₁₂ = ⟦(1, 2)⟧` (weight `4 ≥ 2`);
5. `maxCycleLength (Group.powerGraph G) = 20` and `Group.powerGraph G` is Hamiltonian. -/
theorem c2ProdC10_example :
    let G := Multiplicative (ZMod 2 × ZMod 10)
    let c₀₂ := Quotient.mk (Setoid.comap Subtype.val (nSetoid G))
      ⟨Multiplicative.ofAdd (0, 2), by decide⟩
    let c₁₂ := Quotient.mk (Setoid.comap Subtype.val (nSetoid G))
      ⟨Multiplicative.ofAdd (1, 2), by decide⟩
    let c₀₁ := Quotient.mk (Setoid.comap Subtype.val (nSetoid G))
      ⟨Multiplicative.ofAdd (0, 1), by decide⟩
    let c₀₅ := Quotient.mk (Setoid.comap Subtype.val (nSetoid G))
      ⟨Multiplicative.ofAdd (0, 5), by decide⟩
    let c₁₁ := Quotient.mk (Setoid.comap Subtype.val (nSetoid G))
      ⟨Multiplicative.ofAdd (1, 1), by decide⟩
    let c₁₅ := Quotient.mk (Setoid.comap Subtype.val (nSetoid G))
      ⟨Multiplicative.ofAdd (1, 5), by decide⟩
    let W := [c₀₅, c₀₁, c₀₂, c₁₁, c₁₅]
    Monoid.maxOrder G = 10 ∧
      maxPathWeight G = 14 ∧
      IsSimplePath (properNQuotientGraph G) W ∧
      setWeight (Setoid.comap Subtype.val (nSetoid G)) {c | c ∈ W} = 14 ∧
      Monoid.maxOrder G < (maxPathWeight G + 1 : ℕ∞) ∧
      c₀₂ ∈ W ∧ 2 ≤ weightFun (Setoid.comap Subtype.val (nSetoid G)) c₀₂ ∧
      c₁₂ ∉ W ∧ 2 ≤ weightFun (Setoid.comap Subtype.val (nSetoid G)) c₁₂ ∧
      (properNQuotientGraph G).Adj c₀₂ c₁₂ ∧
      maxCycleLength (Group.powerGraph G) = 20 ∧
      (∀ [Fintype G] [DecidableEq G], (Group.powerGraph G).IsHamiltonian) := by
  intro G c₀₂ c₁₂ c₀₁ c₀₅ c₁₁ c₁₅ W
  let q : Fin 7 → NQuot G := fun i ↦
    Quotient.mk (nSubSetoid G) (c2c10Reps.get (i.cast (by decide)))
  have hq0 : q 0 = c₀₂ := rfl
  have hq1 : q 1 = c₀₁ := rfl
  have hq2 : q 2 = c₀₅ := rfl
  have hq3 : q 3 = c₁₁ := rfl
  have hq4 : q 4 = c₁₅ := rfl
  have hq5 : q 5 = c₁₂ := rfl
  have hq_inj : Function.Injective q := by
    intro i j hij
    by_contra hne
    have hf := (c2c10_nRel_iff_b _ _).mp (Quotient.exact hij)
    rw [c2c10_reps_pair_ne i j hne] at hf
    cases hf
  have hq_surj : Function.Surjective q := by
    intro c
    obtain ⟨u, rfl⟩ := Quotient.exists_rep c
    obtain ⟨i, hi⟩ := c2c10_reps_cover u
    exact ⟨i, Quotient.sound ((c2c10_nRel_iff_b _ u.1).mpr
      (by
        have hsym : ∀ a b : C2C10, c2c10NRelB a b = c2c10NRelB b a := by decide
        rwa [hsym]))⟩
  let e : Fin 7 ≃ NQuot G := Equiv.ofBijective q ⟨hq_inj, hq_surj⟩
  have hadj_iff : ∀ i j : Fin 7,
      (properNQuotientGraph G).Adj (q i) (q j) ↔ c2c10EdgeB i j = true := by
    intro i j
    refine ⟨fun hadj ↦ ?_, fun he ↦ ?_⟩
    · have hp := proper_adj_of_quot_adj hadj rfl rfl
      rw [← c2c10_reps_adj_eq i j]
      exact (c2c10_adj_iff_b _ _).mp hp
    · have hij : i ≠ j := by
        rintro rfl
        revert i he; decide
      have hp : (Group.powerGraph G).Adj
          (c2c10Reps.get (i.cast (by decide))).1 (c2c10Reps.get (j.cast (by decide))).1 :=
        (c2c10_adj_iff_b _ _).mpr (by rw [c2c10_reps_adj_eq]; exact he)
      exact SimpleGraph.quotientGraph_adj_iff.mpr
        ⟨fun h ↦ hij (hq_inj h), _, _, hp, rfl, rfl⟩
  have hwt_0 : weightFun (nSubSetoid G) (q 0) = 4 := by
    have hpre : (Quotient.mk (nSubSetoid G) ⁻¹' {q 0}) =
        {⟨c2c10Elem 0 2, by decide⟩, ⟨c2c10Elem 0 4, by decide⟩,
         ⟨c2c10Elem 0 6, by decide⟩, ⟨c2c10Elem 0 8, by decide⟩} := by
      ext u; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_insert_iff,
        Subtype.ext_iff]
      dsimp only [q]; rw [Quotient.eq]
      change nRel G u.1 (c2c10Elem 0 2) ↔
        u.1 = c2c10Elem 0 2 ∨ u.1 = c2c10Elem 0 4 ∨ u.1 = c2c10Elem 0 6 ∨ u.1 = c2c10Elem 0 8
      rw [c2c10_nRel_iff_b]
      revert u; decide
    have h4 : (({⟨c2c10Elem 0 2, by decide⟩, ⟨c2c10Elem 0 4, by decide⟩,
         ⟨c2c10Elem 0 6, by decide⟩, ⟨c2c10Elem 0 8, by decide⟩} :
         Finset {g : C2C10 // g ≠ 1}) : Set {g : C2C10 // g ≠ 1}) =
        {⟨c2c10Elem 0 2, by decide⟩, ⟨c2c10Elem 0 4, by decide⟩,
         ⟨c2c10Elem 0 6, by decide⟩, ⟨c2c10Elem 0 8, by decide⟩} := by
      simp [Finset.coe_insert, Finset.coe_singleton]
    rw [weightFun_apply, hpre, ← h4, Nat.card_coe_set_eq, Set.ncard_coe_finset]
    decide
  have hwt_1 : weightFun (nSubSetoid G) (q 1) = 4 := by
    have hpre : (Quotient.mk (nSubSetoid G) ⁻¹' {q 1}) =
        {⟨c2c10Elem 0 1, by decide⟩, ⟨c2c10Elem 0 3, by decide⟩,
         ⟨c2c10Elem 0 7, by decide⟩, ⟨c2c10Elem 0 9, by decide⟩} := by
      ext u; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_insert_iff,
        Subtype.ext_iff]
      dsimp only [q]; rw [Quotient.eq]
      change nRel G u.1 (c2c10Elem 0 1) ↔
        u.1 = c2c10Elem 0 1 ∨ u.1 = c2c10Elem 0 3 ∨ u.1 = c2c10Elem 0 7 ∨ u.1 = c2c10Elem 0 9
      rw [c2c10_nRel_iff_b]
      revert u; decide
    have h4 : (({⟨c2c10Elem 0 1, by decide⟩, ⟨c2c10Elem 0 3, by decide⟩,
         ⟨c2c10Elem 0 7, by decide⟩, ⟨c2c10Elem 0 9, by decide⟩} :
         Finset {g : C2C10 // g ≠ 1}) : Set {g : C2C10 // g ≠ 1}) =
        {⟨c2c10Elem 0 1, by decide⟩, ⟨c2c10Elem 0 3, by decide⟩,
         ⟨c2c10Elem 0 7, by decide⟩, ⟨c2c10Elem 0 9, by decide⟩} := by
      simp [Finset.coe_insert, Finset.coe_singleton]
    rw [weightFun_apply, hpre, ← h4, Nat.card_coe_set_eq, Set.ncard_coe_finset]
    decide
  have hwt_2 : weightFun (nSubSetoid G) (q 2) = 1 := by
    have hpre : (Quotient.mk (nSubSetoid G) ⁻¹' {q 2}) = {⟨c2c10Elem 0 5, by decide⟩} := by
      ext u; simp only [Set.mem_preimage, Set.mem_singleton_iff, Subtype.ext_iff]
      dsimp only [q]; rw [Quotient.eq]
      change nRel G u.1 (c2c10Elem 0 5) ↔ u.1 = c2c10Elem 0 5
      rw [c2c10_nRel_iff_b]
      revert u; decide
    rw [weightFun_apply, hpre, Nat.card_coe_set_eq, Set.ncard_singleton]
  have hwt_3 : weightFun (nSubSetoid G) (q 3) = 4 := by
    have hpre : (Quotient.mk (nSubSetoid G) ⁻¹' {q 3}) =
        {⟨c2c10Elem 1 1, by decide⟩, ⟨c2c10Elem 1 3, by decide⟩,
         ⟨c2c10Elem 1 7, by decide⟩, ⟨c2c10Elem 1 9, by decide⟩} := by
      ext u; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_insert_iff,
        Subtype.ext_iff]
      dsimp only [q]; rw [Quotient.eq]
      change nRel G u.1 (c2c10Elem 1 1) ↔
        u.1 = c2c10Elem 1 1 ∨ u.1 = c2c10Elem 1 3 ∨ u.1 = c2c10Elem 1 7 ∨ u.1 = c2c10Elem 1 9
      rw [c2c10_nRel_iff_b]
      revert u; decide
    have h4 : (({⟨c2c10Elem 1 1, by decide⟩, ⟨c2c10Elem 1 3, by decide⟩,
         ⟨c2c10Elem 1 7, by decide⟩, ⟨c2c10Elem 1 9, by decide⟩} :
         Finset {g : C2C10 // g ≠ 1}) : Set {g : C2C10 // g ≠ 1}) =
        {⟨c2c10Elem 1 1, by decide⟩, ⟨c2c10Elem 1 3, by decide⟩,
         ⟨c2c10Elem 1 7, by decide⟩, ⟨c2c10Elem 1 9, by decide⟩} := by
      simp [Finset.coe_insert, Finset.coe_singleton]
    rw [weightFun_apply, hpre, ← h4, Nat.card_coe_set_eq, Set.ncard_coe_finset]
    decide
  have hwt_4 : weightFun (nSubSetoid G) (q 4) = 1 := by
    have hpre : (Quotient.mk (nSubSetoid G) ⁻¹' {q 4}) = {⟨c2c10Elem 1 5, by decide⟩} := by
      ext u; simp only [Set.mem_preimage, Set.mem_singleton_iff, Subtype.ext_iff]
      dsimp only [q]; rw [Quotient.eq]
      change nRel G u.1 (c2c10Elem 1 5) ↔ u.1 = c2c10Elem 1 5
      rw [c2c10_nRel_iff_b]
      revert u; decide
    rw [weightFun_apply, hpre, Nat.card_coe_set_eq, Set.ncard_singleton]
  have hwt_5 : weightFun (nSubSetoid G) (q 5) = 4 := by
    have hpre : (Quotient.mk (nSubSetoid G) ⁻¹' {q 5}) =
        {⟨c2c10Elem 1 2, by decide⟩, ⟨c2c10Elem 1 4, by decide⟩,
         ⟨c2c10Elem 1 6, by decide⟩, ⟨c2c10Elem 1 8, by decide⟩} := by
      ext u; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_insert_iff,
        Subtype.ext_iff]
      dsimp only [q]; rw [Quotient.eq]
      change nRel G u.1 (c2c10Elem 1 2) ↔
        u.1 = c2c10Elem 1 2 ∨ u.1 = c2c10Elem 1 4 ∨ u.1 = c2c10Elem 1 6 ∨ u.1 = c2c10Elem 1 8
      rw [c2c10_nRel_iff_b]
      revert u; decide
    have h4 : (({⟨c2c10Elem 1 2, by decide⟩, ⟨c2c10Elem 1 4, by decide⟩,
         ⟨c2c10Elem 1 6, by decide⟩, ⟨c2c10Elem 1 8, by decide⟩} :
         Finset {g : C2C10 // g ≠ 1}) : Set {g : C2C10 // g ≠ 1}) =
        {⟨c2c10Elem 1 2, by decide⟩, ⟨c2c10Elem 1 4, by decide⟩,
         ⟨c2c10Elem 1 6, by decide⟩, ⟨c2c10Elem 1 8, by decide⟩} := by
      simp [Finset.coe_insert, Finset.coe_singleton]
    rw [weightFun_apply, hpre, ← h4, Nat.card_coe_set_eq, Set.ncard_coe_finset]
    decide
  have hwt_6 : weightFun (nSubSetoid G) (q 6) = 1 := by
    have hpre : (Quotient.mk (nSubSetoid G) ⁻¹' {q 6}) = {⟨c2c10Elem 1 0, by decide⟩} := by
      ext u; simp only [Set.mem_preimage, Set.mem_singleton_iff, Subtype.ext_iff]
      dsimp only [q]; rw [Quotient.eq]
      change nRel G u.1 (c2c10Elem 1 0) ↔ u.1 = c2c10Elem 1 0
      rw [c2c10_nRel_iff_b]
      revert u; decide
    rw [weightFun_apply, hpre, Nat.card_coe_set_eq, Set.ncard_singleton]
  have hW_eq : W = [q 2, q 1, q 0, q 3, q 4] := rfl
  have hW_path : IsSimplePath (properNQuotientGraph G) W := by
    rw [hW_eq]
    refine ⟨List.cons_ne_nil _ _, ?_, ?_⟩
    · exact (List.nodup_map_iff hq_inj).mpr (by decide : ([2, 1, 0, 3, 4] : List (Fin 7)).Nodup)
    · rw [List.isChain_cons_cons, List.isChain_cons_cons, List.isChain_cons_cons,
        List.isChain_cons_cons]
      refine ⟨(hadj_iff 2 1).mpr (by decide), (hadj_iff 1 0).mpr (by decide),
        (hadj_iff 0 3).mpr (by decide), (hadj_iff 3 4).mpr (by decide),
        List.isChain_singleton _⟩
  have hW_wt : setWeight (nSubSetoid G) {c | c ∈ W} = 14 := by
    rw [setWeight_eq_sum_map _ hW_path.2.1, hW_eq]
    simp [hwt_2, hwt_1, hwt_0, hwt_3, hwt_4]
  have hadj_arm : ∀ {u v : NQuot G},
      (properNQuotientGraph G).Adj u v → e.symm u ≠ 0 → e.symm v ≠ 0 →
      c2c10Arm (e.symm u) = c2c10Arm (e.symm v) := by
    intro u v hadj hu0 hv0
    have hadj' : (properNQuotientGraph G).Adj (q (e.symm u)) (q (e.symm v)) := by
      have hu : q (e.symm u) = u := e.apply_symm_apply u
      have hv : q (e.symm v) = v := e.apply_symm_apply v
      rwa [hu, hv]
    exact c2c10_edge_same_arm hu0 hv0 ((hadj_iff _ _).mp hadj')
  have hmax_wt : maxPathWeight G = 14 := by
    refine le_antisymm ?_ (hW_wt ▸ setWeight_le_maxPathWeight hW_path)
    obtain ⟨P, hP, hP_wt⟩ := exists_isSimplePath_weight_eq_maxPathWeight G
    change setWeight (nSubSetoid G) {c : NQuot G | c ∈ P} = maxPathWeight G at hP_wt
    have hex_miss : ∃ a : Fin 3, ∀ u ∈ P, e.symm u ≠ 0 → c2c10Arm (e.symm u) ≠ a := by
      by_cases h0 : q 0 ∈ P
      · obtain ⟨A, B, hP_eq⟩ := List.append_of_mem h0
        have hP_split := List.isChain_append.mp (hP_eq ▸ hP.2.2)
        have hP_nd := List.nodup_append.mp (hP_eq ▸ hP.2.1)
        have hA_ne0 : ∀ u ∈ A, e.symm u ≠ 0 := fun u hu h ↦ by
          have hu0 : u = q 0 := (e.apply_symm_apply u).symm.trans (congrArg e h)
          exact hP_nd.2.2 u hu (q 0) List.mem_cons_self hu0
        have hB_ne0 : ∀ u ∈ B, e.symm u ≠ 0 := fun u hu h ↦ by
          have hu0 : u = q 0 := (e.apply_symm_apply u).symm.trans (congrArg e h)
          exact (List.nodup_cons.mp hP_nd.2.1).1 (hu0 ▸ hu)
        have hexA : ∃ aA : Fin 3, ∀ u ∈ A, c2c10Arm (e.symm u) = aA := by
          rcases A with _ | ⟨x, xs⟩
          · exact ⟨0, fun _ h ↦ by cases h⟩
          · exact ⟨c2c10Arm (e.symm x), fun u hu ↦
              c2c10_chain_same_arm hadj_arm hP_split.1 hA_ne0 u hu x List.mem_cons_self⟩
        have hexB : ∃ aB : Fin 3, ∀ u ∈ B, c2c10Arm (e.symm u) = aB := by
          rcases B with _ | ⟨y, ys⟩
          · exact ⟨0, fun _ h ↦ by cases h⟩
          · exact ⟨c2c10Arm (e.symm y), fun u hu ↦
              c2c10_chain_same_arm hadj_arm (List.isChain_cons.mp hP_split.2.1).2
                hB_ne0 u hu y List.mem_cons_self⟩
        obtain ⟨aA, haA⟩ := hexA
        obtain ⟨aB, haB⟩ := hexB
        have hex3 : ∃ a : Fin 3, a ≠ aA ∧ a ≠ aB := by
          fin_cases aA <;> fin_cases aB <;> decide
        obtain ⟨a, ha1, ha2⟩ := hex3
        refine ⟨a, fun u hu hu0 ↦ ?_⟩
        rw [hP_eq, List.mem_append, List.mem_cons] at hu
        rcases hu with huA | rfl | huB
        · rw [haA u huA]; exact ha1.symm
        · exact (hu0 (Equiv.symm_apply_apply e 0)).elim
        · rw [haB u huB]; exact ha2.symm
      · have hP_ne0 : ∀ u ∈ P, e.symm u ≠ 0 := fun u hu h ↦ by
          have hu0 : u = q 0 := (e.apply_symm_apply u).symm.trans (congrArg e h)
          exact h0 (hu0 ▸ hu)
        have hexP : ∃ aP : Fin 3, ∀ u ∈ P, c2c10Arm (e.symm u) = aP := by
          rcases P with _ | ⟨x, xs⟩
          · exact ⟨0, fun _ h ↦ by cases h⟩
          · exact ⟨c2c10Arm (e.symm x), fun u hu ↦
              c2c10_chain_same_arm hadj_arm hP.2.2 hP_ne0 u hu x List.mem_cons_self⟩
        obtain ⟨aP, haP⟩ := hexP
        have hex3 : ∃ a : Fin 3, a ≠ aP := by
          fin_cases aP <;> decide
        obtain ⟨a, ha1⟩ := hex3
        exact ⟨a, fun u hu _ ↦ by rw [haP u hu]; exact ha1.symm⟩
    obtain ⟨a, ha_miss⟩ := hex_miss
    have huniv_wt : setWeight (nSubSetoid G) Set.univ = 19 := by
      rw [setWeight_eq_natCard_preimage, Set.preimage_univ, Nat.card_coe_set_eq,
        Set.ncard_univ, c2c10_natCard_ne_sub_one (1 : G), Nat.card_congr Multiplicative.toAdd,
        Nat.card_prod, Nat.card_zmod, Nat.card_zmod]
    have hsymm_q : ∀ i : Fin 7, e.symm (q i) = i := fun i ↦ Equiv.symm_apply_apply e i
    have hmiss_pair : ∃ u v : NQuot G, u ≠ v ∧ u ∉ P ∧ v ∉ P ∧
        weightFun (nSubSetoid G) u + weightFun (nSubSetoid G) v = 5 := by
      fin_cases a
      · refine ⟨q 1, q 2, fun h ↦ by have := hq_inj h; omega, ?_, ?_, by omega⟩
        · intro h1; exact ha_miss (q 1) h1 (by simp [hsymm_q]) (by simp [hsymm_q, c2c10Arm])
        · intro h2; exact ha_miss (q 2) h2 (by simp [hsymm_q]) (by simp [hsymm_q, c2c10Arm])
      · refine ⟨q 3, q 4, fun h ↦ by have := hq_inj h; omega, ?_, ?_, by omega⟩
        · intro h3; exact ha_miss (q 3) h3 (by simp [hsymm_q]) (by simp [hsymm_q, c2c10Arm])
        · intro h4; exact ha_miss (q 4) h4 (by simp [hsymm_q]) (by simp [hsymm_q, c2c10Arm])
      · refine ⟨q 5, q 6, fun h ↦ by have := hq_inj h; omega, ?_, ?_, by omega⟩
        · intro h5; exact ha_miss (q 5) h5 (by simp [hsymm_q]) (by simp [hsymm_q, c2c10Arm])
        · intro h6; exact ha_miss (q 6) h6 (by simp [hsymm_q]) (by simp [hsymm_q, c2c10Arm])
    obtain ⟨u, v, huv, huP, hvP, hwt_uv⟩ := hmiss_pair
    have hsub_compl : {c : NQuot G | c ∈ P} ⊆ Set.univ \ {u, v} := by
      intro c hc
      simp only [Set.mem_sdiff, Set.mem_univ, true_and, Set.mem_insert_iff,
        Set.mem_singleton_iff, not_or]
      exact ⟨fun h ↦ huP (h ▸ hc), fun h ↦ hvP (h ▸ hc)⟩
    have hpair_wt : setWeight (nSubSetoid G) ({u, v} : Set (NQuot G)) = 5 := by
      have hset : ({u, v} : Set (NQuot G)) = {c : NQuot G | c ∈ [u, v]} := by ext; simp
      rw [hset, setWeight_eq_sum_map _ (by simp [huv]), List.map_cons, List.map_singleton,
        List.sum_cons, List.sum_singleton, hwt_uv]
    have hcompl_wt : setWeight (nSubSetoid G) (Set.univ \ {u, v}) +
        setWeight (nSubSetoid G) ({u, v} : Set (NQuot G)) =
        setWeight (nSubSetoid G) Set.univ :=
      setWeight_sdiff (nSubSetoid G) (Set.subset_univ _)
    rw [← hP_wt]
    have hle := setWeight_mono (nSubSetoid G) hsub_compl
    omega
  have hmax_ord : Monoid.maxOrder G = 10 := by
    refine le_antisymm ?_ ?_
    · obtain ⟨x, hx⟩ := finite_exists_orderOf_eq_monoid_maxOrder G
      rw [← hx]
      exact Nat.cast_le.mpr (c2c10_orderOf_le_ten x)
    · have hord01 : orderOf (c2c10Elem 0 1) = 10 := by
        rw [Nat.eq_iff_le_and_ge]
        refine ⟨c2c10_orderOf_le_ten _, ?_⟩
        by_contra hlt
        have hpos := orderOf_pos (c2c10Elem 0 1)
        have hpow := pow_orderOf_eq_one (c2c10Elem 0 1)
        interval_cases orderOf (c2c10Elem 0 1) <;>
          (revert hpow; decide)
      have hle10 := finite_orderOf_le_monoid_maxOrder (c2c10Elem 0 1)
      rw [hord01] at hle10
      exact hle10
  have hcyc_simple : IsSimpleCycle (Group.powerGraph G) c2c10Cycle :=
    ⟨by decide, c2c10Cycle_nodup, by decide,
      c2c10Cycle_chain_b.imp fun _ _ h ↦ (c2c10_adj_iff_b _ _).mpr h,
      (c2c10_adj_iff_b _ _).mpr c2c10Cycle_close_b⟩
  have hcyc_len : c2c10Cycle.length = 20 := by decide
  have hcardG : Nat.card G = 20 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_zmod, Nat.card_zmod]
  have hmax_cyc : maxCycleLength (Group.powerGraph G) = 20 := by
    refine le_antisymm ?_ (hcyc_len ▸ isSimpleCycle_length_le_maxCycleLength hcyc_simple)
    obtain ⟨C', hC', hC'_len⟩ :=
      exists_isSimpleCycle_length_eq_maxCycleLength ⟨c2c10Cycle, hcyc_simple⟩
    let _ : Fintype G := Fintype.ofFinite G
    rw [← hC'_len, ← hcardG, Nat.card_eq_fintype_card]
    exact hC'.2.1.length_le_card
  refine ⟨hmax_ord, hmax_wt, hW_path, hW_wt, ?_, ?_, ?_, ?_, ?_, ?_, hmax_cyc, ?_⟩
  · rw [hmax_ord, hmax_wt]; decide
  · simp [W]
  · rw [← hq0]; change 2 ≤ weightFun (nSubSetoid G) (q 0); omega
  · rw [hW_eq, ← hq5]; simp [hq_inj.eq_iff]
  · rw [← hq5]; change 2 ≤ weightFun (nSubSetoid G) (q 5); omega
  · rw [← hq0, ← hq5]; exact (hadj_iff 0 5).mpr (by decide)
  · intro _ _
    exact (isHamiltonian_iff_exists_isHamiltonianCycleList (by
      rw [← Nat.card_eq_fintype_card, hcardG]; decide)).mpr
      ⟨c2c10Cycle, hcyc_simple, c2c10Cycle_mem_all⟩

end ExampleC2xC10

end Papers.arxiv_2208_13042
