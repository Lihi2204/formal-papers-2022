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

public import Papers.arxiv_2208_13042.Equivalence

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.Sylow
import Papers.arxiv_2208_13042.AbelianStructure
import TauCeti.Data.Nat.Totient

/-!
# Reconstruction of Finite Abelian Groups from Their Power Graphs

This module formalizes Chapter 3.1 of Pinzauti–Bubboloni, *Power Graphs of
Finite Groups* (`arXiv:2208.13042`, dated `2022-08-27`; version tag `vN` unstated in staged
`SOURCE_LICENSE.txt`):

1. **The `N`-relation in finite abelian groups**: characterization of `nRel G x y` via
   `SimpleGraph.universalVerts` and `diamondRel`,
   `nRel G x y ↔ diamondRel G x y` off `universalVerts`, and
   `nRel G x y ↔ diamondRel G x y` in non-cyclic finite abelian groups.
2. **Prime-power order recognition**: characterization of elements of order `p ^ i` for the
   smallest odd prime divisor `p` of `|G|` and for `p = 2`,
   together with recognition of elements of order `3` when `p = 2`.
3. **Reconstruction theorem**: any graph isomorphism
   `Group.powerGraph G₁ ≃g Group.powerGraph G₂` between finite abelian groups implies `G₁ ≃* G₂`
   and `(directedPowerGraph G₁).Iso (directedPowerGraph G₂)`.
-/

@[expose] public section

namespace Papers.arxiv_2208_13042

/-! ### 1. Closed-Neighborhood Equivalence in Finite Abelian Groups -/

section AbelianNRelation

private lemma abelian_nRel_directed_aux {G : Type*} [CommGroup G] [Finite G] {x y : G}
    (hN : nRel G x y) (hdiam : ¬ diamondRel G x y)
    (hx_nstar : x ∉ (Group.powerGraph G).universalVerts)
    (hxy_mem : x ∈ Subgroup.zpowers y) : False := by
  have hdvd_xy : orderOf x ∣ orderOf y := orderOf_dvd_of_mem_zpowers hxy_mem
  have hord_ne : orderOf x ≠ orderOf y := fun hord ↦ hdiam (diamondRel_iff_zpowers_eq.mpr
    (Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hxy_mem)
      (by rw [Nat.card_zpowers, Nat.card_zpowers, hord])))
  let Y := Subgroup.zpowers y
  have hxY_star : (⟨x, hxy_mem⟩ : Y) ∈ (Group.powerGraph Y).universalVerts := by
    rw [mem_universalVerts_iff_closedNeighborSet_eq_univ]
    have hcn_eq : Subtype.val '' (Group.powerGraph Y).closedNeighborSet ⟨x, hxy_mem⟩ =
        Subtype.val '' (Group.powerGraph Y).closedNeighborSet ⟨y, Subgroup.mem_zpowers y⟩ := by
      rw [closedNeighborSet_powerGraph_subgroup, closedNeighborSet_powerGraph_subgroup, hN]
    refine (Set.image_injective.mpr Subtype.val_injective hcn_eq).trans
      (mem_universalVerts_iff_closedNeighborSet_eq_univ.mp fun ⟨z, hz⟩ hne_z ↦ ?_)
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hz
    exact ⟨hne_z, Or.inr (Subgroup.mem_zpowers_iff.mpr ⟨k, Subtype.ext hk⟩)⟩
  by_cases hpp : IsPrimePow (orderOf y)
  · obtain ⟨p, m, hp, _, hy_ord⟩ := (isPrimePow_nat_iff (orderOf y)).mp hpp
    obtain ⟨k, hkm, hx_ord⟩ := (Nat.dvd_prime_pow hp).mp (hy_ord ▸ hdvd_xy)
    have hkl : k < m := lt_of_le_of_ne hkm fun h ↦ hord_ne (by rw [hx_ord, ← hy_ord, h])
    have hk_pos : 0 < k := by
      by_contra hk0; rw [show k = 0 by omega, pow_zero] at hx_ord
      exact hx_nstar ((orderOf_eq_one_iff.mp hx_ord) ▸
        fun _ h ↦ Group.powerGraph_adj_one_left.mpr h.symm)
    let l := m - k
    have hl_pos : 0 < l := Nat.sub_pos_of_lt hkl
    have hy_ord' : orderOf y = p ^ (k + l) := by rw [← hy_ord, Nat.add_sub_cancel' hkm]
    have hnot_cyc_pp : ¬ (IsCyclic G ∧ IsPrimePow (Nat.card G)) := fun ⟨hcyc, hGpp⟩ ↦
      hx_nstar (universalVerts_eq_univ_iff.mpr
        (Group.powerGraph_eq_top_iff.mpr ⟨hcyc, Or.inr hGpp⟩) ▸ Set.mem_univ x)
    have : Fact p.Prime := ⟨hp⟩
    let P : Sylow p G := default
    by_cases hP_cyc : IsCyclic P
    · have hq_ex : ∃ q : ℕ, q.Prime ∧ q ≠ p ∧ q ∣ Nat.card G := by
        by_contra hnoq; push Not at hnoq; apply hnot_cyc_pp
        have hc0 : Nat.card G ≠ 0 := (Nat.card_pos (α := G)).ne'
        have hpdvd : p ∣ Nat.card G :=
          (dvd_pow_self p (by omega : k + l ≠ 0)).trans (hy_ord' ▸ orderOf_dvd_natCard y)
        have hpf : (Nat.card G).primeFactors = {p} := Finset.eq_singleton_iff_unique_mem.mpr
          ⟨Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hc0⟩, fun q hq ↦ by_contra fun hqp ↦
            hnoq q (Nat.prime_of_mem_primeFactors hq) hqp (Nat.dvd_of_mem_primeFactors hq)⟩
        have hc_eq : Nat.card G = Nat.card P := by
          rw [Sylow.card_eq_multiplicity P]
          have hprod := Nat.prod_factorization_pow_eq_self hc0
          rwa [Finsupp.prod, Nat.support_factorization, hpf, Finset.prod_singleton,
            eq_comm] at hprod
        have hP_top : (P : Subgroup G) = ⊤ := Subgroup.eq_top_of_card_eq _ hc_eq.symm
        obtain ⟨g, hg⟩ := isCyclic_iff_exists_zpowers_eq_top.mp hP_cyc
        have hG_cyc : IsCyclic G := isCyclic_iff_exists_zpowers_eq_top.mpr ⟨g.1,
          (Subgroup.eq_top_iff' _).mpr fun w ↦ by
            have hwP : w ∈ (P : Subgroup G) := by rw [hP_top]; trivial
            obtain ⟨t, ht⟩ := Subgroup.mem_zpowers_iff.mp (hg ▸ Subgroup.mem_top (⟨w, hwP⟩ : P))
            exact Subgroup.mem_zpowers_iff.mpr ⟨t, congrArg Subtype.val ht⟩⟩
        exact ⟨hG_cyc, hc_eq ▸ (Sylow.card_eq_multiplicity P).symm ▸
          hp.isPrimePow.pow (hp.factorization_pos_of_dvd hc0 hpdvd).ne'⟩
      obtain ⟨q, hq, hqp, hqdvd⟩ := hq_ex
      have : Fact q.Prime := ⟨hq⟩
      obtain ⟨z, hz_ord⟩ := exists_prime_orderOf_dvd_card' (G := G) q hqdvd
      have hcop_pq : Nat.Coprime (p ^ k) q :=
        (Nat.coprime_primes hp hq).mpr hqp.symm |>.pow_left k
      have hxz_ord : orderOf (x * z) = p ^ k * q := by
        rw [(Commute.all x z).orderOf_mul_eq_mul_orderOf_of_coprime
          (by rw [hx_ord, hz_ord]; exact hcop_pq), hx_ord, hz_ord]
      have hxz_nx : x * z ∈ (Group.powerGraph G).closedNeighborSet x := by
        rw [SimpleGraph.mem_closedNeighborSet]
        by_cases heq : x * z = x
        · exact Or.inl heq
        · refine Or.inr ⟨Ne.symm heq, Or.inl ?_⟩
          have hpow_xz : (x * z) ^ q = x ^ q := by
            rw [mul_pow, ← hz_ord, pow_orderOf_eq_one, mul_one]
          have hxp : x ∈ Subgroup.zpowers (x ^ (q : ℤ)) := by
            rw [← Subgroup.zpowers_le]
            conv_lhs => rw [← zpow_one x]
            rw [Subgroup.zpowers_le_zpowers_iff]
            have hgcd : ((q : ℤ).gcd (orderOf x) : ℕ) = 1 := by
              rw [Int.gcd_natCast_natCast, hx_ord]; exact hcop_pq.symm.gcd_eq_one
            simp [hgcd]
          exact Subgroup.zpowers_le.mpr
            (Subgroup.mem_zpowers_iff.mpr ⟨(q : ℤ), by simpa using hpow_xz⟩) hxp
      rcases (SimpleGraph.mem_closedNeighborSet _ _ _).mp (hN ▸ hxz_nx) with hxy_eq | hadj
      · have hqd : q ∣ p ^ (k + l) := by
          rw [← hy_ord', ← hxy_eq, hxz_ord]; exact dvd_mul_left q (p ^ k)
        exact hqp ((hp.dvd_iff_eq hq.ne_one).mp (hq.dvd_of_dvd_pow hqd)).symm
      · rcases hadj.2 with hmem | hmem
        · have hdvd : p ^ (k + l) ∣ p ^ k * q :=
            hxz_ord ▸ hy_ord' ▸ orderOf_dvd_of_mem_zpowers hmem
          have hpl : p ^ l ∣ q :=
            (Nat.mul_dvd_mul_iff_left (pow_pos hp.pos k)).mp (by rwa [pow_add] at hdvd)
          exact hqp ((hq.dvd_iff_eq hp.ne_one).mp ((dvd_pow_self p hl_pos.ne').trans hpl))
        · have hdvd : q ∣ p ^ (k + l) :=
            (dvd_mul_left q (p ^ k)).trans (hxz_ord ▸ hy_ord' ▸ orderOf_dvd_of_mem_zpowers hmem)
          exact hqp ((hp.dvd_iff_eq hq.ne_one).mp (hq.dvd_of_dvd_pow hdvd)).symm
    · obtain ⟨b, c, hb_ord, hc_ord, hbc_ne⟩ :=
        exists_two_orderOf_eq_prime_of_not_isCyclic hp P.isPGroup hP_cyc
      have hb1_ord : orderOf b.1 = p := by simpa [Subgroup.orderOf_coe] using hb_ord
      have hc1_ord : orderOf c.1 = p := by simpa [Subgroup.orderOf_coe] using hc_ord
      have hplt_y : p < orderOf y := by
        rw [hy_ord']
        calc p = p ^ 1 := (pow_one p).symm
          _ < p ^ (k + l) := Nat.pow_lt_pow_right hp.one_lt (by omega)
      have hmem_of_adj : ∀ {u : G}, orderOf u = p → (Group.powerGraph G).Adj y u →
          u ∈ Subgroup.zpowers y := fun hu ⟨_, h⟩ ↦ h.elim (fun hmem ↦ by
        have := Nat.le_of_dvd hp.pos (hu ▸ orderOf_dvd_of_mem_zpowers hmem); omega) id
      have hnot_both : ¬ ((Group.powerGraph G).Adj y b.1 ∧ (Group.powerGraph G).Adj y c.1) := by
        rintro ⟨hyb, hyc⟩
        have hbm := hmem_of_adj hb1_ord hyb; have hcm := hmem_of_adj hc1_ord hyc
        obtain ⟨r, hr⟩ := Subgroup.mem_zpowers_iff.mp (mem_zpowers_of_orderOf_dvd_of_isCyclic
          (u := (⟨b.1, hbm⟩ : Y)) (v := (⟨c.1, hcm⟩ : Y)) (by simp [hb1_ord, hc1_ord]))
        exact hbc_ne (Subgroup.eq_of_le_of_card_ge
          (Subgroup.zpowers_le.mpr ⟨r, Subtype.ext (by simpa using congrArg Subtype.val hr)⟩)
          (by rw [Nat.card_zpowers, Nat.card_zpowers, hb_ord, hc_ord]))
      have hex_z : ∃ z : G, orderOf z = p ∧ z ∉ Subgroup.zpowers y := by
        by_cases hyb : (Group.powerGraph G).Adj y b.1
        · have hyc : ¬ (Group.powerGraph G).Adj y c.1 := fun h ↦ hnot_both ⟨hyb, h⟩
          exact ⟨c.1, hc1_ord, fun h ↦ hyc ⟨fun heq ↦ by rw [← heq] at hc1_ord; omega, Or.inr h⟩⟩
        · exact ⟨b.1, hb1_ord, fun h ↦ hyb ⟨fun heq ↦ by rw [← heq] at hb1_ord; omega, Or.inr h⟩⟩
      obtain ⟨z, hz_ord, hz_nmem⟩ := hex_z
      have hyz_nmem_cn : y * z ∉ (Group.powerGraph G).closedNeighborSet y := by
        rw [SimpleGraph.mem_closedNeighborSet]
        rintro (heq | hadj)
        · have hz1 : z = 1 := by simpa using heq
          rw [hz1, orderOf_one] at hz_ord; exact hp.ne_one hz_ord.symm
        · rcases hadj.2 with hmem | hmem
          · obtain ⟨t, ht⟩ := Subgroup.mem_zpowers_iff.mp hmem
            have hcomm : (y * z) ^ t = y ^ t * z ^ t := mul_zpow y z t
            by_cases hzt1 : z ^ t = 1
            · have hyt : y ^ t = y := by simpa [hcomm, hzt1] using ht
              have hpt := Int.natCast_dvd.mp (hz_ord ▸ orderOf_dvd_iff_zpow_eq_one.mpr hzt1)
              have hlt : orderOf (y ^ t) < orderOf y := by
                rw [orderOf_zpow, Nat.gcd_comm]
                exact Nat.div_lt_self (orderOf_pos y) (hp.one_lt.trans_le (Nat.le_of_dvd
                  (Nat.gcd_pos_of_pos_right _ (orderOf_pos y))
                  (Nat.dvd_gcd hpt (hy_ord' ▸ dvd_pow_self p (by omega)))))
              rw [hyt] at hlt; exact lt_irrefl _ hlt
            · have hzt_eq : z ^ t = y * (y ^ t)⁻¹ :=
                eq_mul_inv_of_mul_eq (by rw [mul_comm, hcomm.symm.trans ht])
              have hzt_mem : z ^ t ∈ Subgroup.zpowers y := by
                rw [hzt_eq]
                exact Y.mul_mem (Subgroup.mem_zpowers y) (Y.inv_mem (Subgroup.zpow_mem_zpowers y t))
              have hz_sub : Subgroup.zpowers (z ^ t) = Subgroup.zpowers z :=
                Subgroup.eq_of_le_of_card_ge
                  (Subgroup.zpowers_le.mpr (Subgroup.zpow_mem_zpowers z t)) (by
                    rw [Nat.card_zpowers, Nat.card_zpowers, hz_ord]
                    rcases (Nat.dvd_prime hp).mp
                        (hz_ord ▸ orderOf_dvd_of_mem_zpowers (Subgroup.zpow_mem_zpowers z t)) with
                        h1 | hp'
                    · exact absurd (orderOf_eq_one_iff.mp h1) hzt1
                    · rw [hp'])
              exact hz_nmem (Subgroup.zpowers_le.mpr hzt_mem (hz_sub ▸ Subgroup.mem_zpowers z))
          · exact hz_nmem (by
              rw [show z = y⁻¹ * (y * z) by group]
              exact Y.mul_mem (Y.inv_mem (Subgroup.mem_zpowers y)) hmem)
      have hyz_mem_x : y * z ∈ (Group.powerGraph G).closedNeighborSet x := by
        have hyz_ne_x : x ≠ y * z := fun h ↦ hz_nmem (by
          rw [show z = y⁻¹ * x by rw [h]; group]
          exact Y.mul_mem (Y.inv_mem (Subgroup.mem_zpowers y)) hxy_mem)
        refine Or.inr ⟨hyz_ne_x, Or.inl ?_⟩
        have hpow_eq : (y * z) ^ (p ^ l) = y ^ (p ^ l) := by
          have hzpl : z ^ (p ^ l) = 1 :=
            orderOf_dvd_iff_pow_eq_one.mp (by rw [hz_ord]; exact dvd_pow_self p hl_pos.ne')
          rw [mul_pow, hzpl, mul_one]
        have hypl_ord : orderOf (y ^ (p ^ l)) = p ^ k := by
          rw [orderOf_pow, hy_ord', pow_add, mul_comm (p ^ k) (p ^ l),
            Nat.gcd_eq_right (dvd_mul_right _ _), Nat.mul_div_cancel_left _ (pow_pos hp.pos l)]
        obtain ⟨r, hr⟩ := Subgroup.mem_zpowers_iff.mp
          (mem_zpowers_of_orderOf_dvd_of_isCyclic (u := (⟨x, hxy_mem⟩ : Y))
            (v := (⟨y ^ (p ^ l), Y.pow_mem (Subgroup.mem_zpowers y) _⟩ : Y))
            (by simpa [Subgroup.orderOf_coe, hx_ord] using hypl_ord.symm ▸ dvd_rfl))
        refine Subgroup.mem_zpowers_iff.mpr ⟨(p ^ l : ℕ) * r, ?_⟩
        rw [zpow_mul, zpow_natCast, hpow_eq, show (y ^ (p ^ l)) ^ r = x by
          simpa using congrArg Subtype.val hr]
      exact hyz_nmem_cn (hN ▸ hyz_mem_x)
  · have hxY_ne1 : (⟨x, hxy_mem⟩ : Y) ≠ 1 := fun h ↦ hx_nstar (by
      rw [show x = 1 from congrArg Subtype.val h]
      exact fun _ hy' ↦ Group.powerGraph_adj_one_left.mpr hy'.symm)
    have hxY_ngen : Subgroup.zpowers (⟨x, hxy_mem⟩ : Y) ≠ ⊤ := fun htop ↦ by
      obtain ⟨t, ht⟩ := Subgroup.mem_zpowers_iff.mp (htop ▸ Subgroup.mem_top
        (⟨y, Subgroup.mem_zpowers y⟩ : Y))
      exact hdiam (diamondRel_iff_zpowers_eq.mpr (le_antisymm (Subgroup.zpowers_le.mpr hxy_mem)
        (Subgroup.zpowers_le.mpr (Subgroup.mem_zpowers_iff.mpr ⟨t, congrArg Subtype.val ht⟩))))
    have hY_npp : ¬ IsPrimePow (Nat.card Y) := by rwa [Nat.card_zpowers]
    obtain ⟨w, hw_ne, hw_nadj⟩ := exists_not_powerGraph_adj_of_isCyclic_of_not_isPrimePow
      hY_npp hxY_ne1 hxY_ngen
    exact hw_nadj (hxY_star hw_ne)

/-- **Proposition**: for distinct elements `x ≠ y` in a finite abelian
group `G`, `nRel G x y` holds if and only if either both `x` and `y` are universal (star) vertices
of `Group.powerGraph G` or `diamondRel G x y`. -/
theorem abelian_nRel_iff {G : Type*} [CommGroup G] [Finite G] {x y : G} (hne : x ≠ y) :
    nRel G x y ↔
      (x ∈ (Group.powerGraph G).universalVerts ∧ y ∈ (Group.powerGraph G).universalVerts) ∨
        diamondRel G x y := by
  refine ⟨fun hN ↦ ?_, ?_⟩
  · by_cases hdiam : diamondRel G x y
    · exact Or.inr hdiam
    · by_cases hstar : x ∈ (Group.powerGraph G).universalVerts ∧
          y ∈ (Group.powerGraph G).universalVerts
      · exact Or.inl hstar
      · exfalso
        have hx_nstar : x ∉ (Group.powerGraph G).universalVerts := fun hx ↦ hstar ⟨hx, by
          rwa [mem_universalVerts_iff_closedNeighborSet_eq_univ, ← hN,
            ← mem_universalVerts_iff_closedNeighborSet_eq_univ]⟩
        have hy_nstar : y ∉ (Group.powerGraph G).universalVerts := fun hy ↦ hstar ⟨by
          rwa [mem_universalVerts_iff_closedNeighborSet_eq_univ, hN,
            ← mem_universalVerts_iff_closedNeighborSet_eq_univ], hy⟩
        rcases (adj_of_nRel hN hne).2 with hxy | hyx
        · exact abelian_nRel_directed_aux hN hdiam hx_nstar hxy
        · exact abelian_nRel_directed_aux (nRel_symm hN)
            (fun h ↦ hdiam (diamondRel_symm h)) hy_nstar hyx
  · rintro (⟨hx, hy⟩ | hdiam)
    · rw [nRel_def, mem_universalVerts_iff_closedNeighborSet_eq_univ.mp hx,
        mem_universalVerts_iff_closedNeighborSet_eq_univ.mp hy]
    · exact diamondRel_le_nRel hdiam

/-- **Proposition (`\label{abelianxNy}`, explicit three-case form)**: for distinct elements
`x ≠ y` in a finite abelian group `G`, `nRel G x y` holds if and only if `diamondRel G x y`, or
`G` is cyclic and one of `x, y` is `1` and the other is a generator, or `G` is cyclic of
prime-power order. -/
theorem abelian_nRel_iff_cases {G : Type*} [CommGroup G] [Finite G] {x y : G} (hne : x ≠ y) :
    nRel G x y ↔ diamondRel G x y ∨
      (IsCyclic G ∧ ((x = 1 ∧ Subgroup.zpowers y = ⊤) ∨
        (y = 1 ∧ Subgroup.zpowers x = ⊤))) ∨
      (IsCyclic G ∧ IsPrimePow (Nat.card G)) := by
  rw [abelian_nRel_iff hne]
  refine ⟨?_, ?_⟩
  · rintro (⟨hx, hy⟩ | hdiam)
    · have hS : 1 < Nat.card (Group.powerGraph G).universalVerts := by
        have : Nontrivial (Group.powerGraph G).universalVerts :=
          ⟨⟨⟨x, hx⟩, ⟨y, hy⟩, fun h ↦ hne (congrArg Subtype.val h)⟩⟩
        exact Finite.one_lt_card
      have hcyc : IsCyclic G := (one_lt_card_universalVerts_iff_of_comm.mp hS).1
      rcases universalVerts_classify hS with
          ⟨_, hpp, _⟩ | ⟨_, _, hS_eq, _⟩ | ⟨_, ⟨k, hk1, hq⟩, _, _⟩
      · exact Or.inr (Or.inr ⟨hcyc, hpp⟩)
      · rw [hS_eq, Set.mem_insert_iff] at hx hy
        change x = 1 ∨ Subgroup.zpowers x = ⊤ at hx
        change y = 1 ∨ Subgroup.zpowers y = ⊤ at hy
        rcases hx with rfl | hxgen <;> rcases hy with rfl | hygen
        · exact (hne rfl).elim
        · exact Or.inr (Or.inl ⟨hcyc, Or.inl ⟨rfl, hygen⟩⟩)
        · exact Or.inr (Or.inl ⟨hcyc, Or.inr ⟨rfl, hxgen⟩⟩)
        · exact Or.inl (diamondRel_iff_zpowers_eq.mpr (hxgen.trans hygen.symm))
      · exact (not_nonempty_mulEquiv_quaternion_of_comm hk1 hq).elim
    · exact Or.inl hdiam
  · rintro (hdiam | ⟨_, (⟨rfl, hy⟩ | ⟨rfl, hx⟩)⟩ | ⟨hcyc, hpp⟩)
    · exact Or.inr hdiam
    · exact Or.inl ⟨fun _ h ↦ Group.powerGraph_adj_one_left.mpr h.symm,
        fun z hz ↦ ⟨hz, Or.inr (hy ▸ Subgroup.mem_top z)⟩⟩
    · exact Or.inl ⟨fun z hz ↦ ⟨hz, Or.inr (hx ▸ Subgroup.mem_top z)⟩,
        fun _ h ↦ Group.powerGraph_adj_one_left.mpr h.symm⟩
    · have htop :=
        universalVerts_eq_univ_iff.mpr (Group.powerGraph_eq_top_iff.mpr ⟨hcyc, Or.inr hpp⟩)
      exact Or.inl ⟨htop ▸ Set.mem_univ x, htop ▸ Set.mem_univ y⟩

/-- **Corollary**: in a finite abelian group `G`, if
`nClass x ≠ (Group.powerGraph G).universalVerts`, then `nRel G x y ↔ diamondRel G x y`. -/
theorem abelian_nRel_iff_diamondRel_of_ne_star {G : Type*} [CommGroup G] [Finite G] {x y : G}
    (hne : nClass x ≠ (Group.powerGraph G).universalVerts) :
    nRel G x y ↔ diamondRel G x y := by
  by_cases hxy : x = y
  · subst hxy; simp [nRel_refl, diamondRel_refl]
  · rw [abelian_nRel_iff hxy]
    refine ⟨?_, Or.inr⟩
    rintro (⟨hx, _⟩ | hdiam)
    · exfalso; apply hne
      rw [← nClass_one_eq_universalVerts]; ext z; simp only [mem_nClass_iff]
      have h1x : nRel G 1 x := by
        rw [nRel_def, mem_universalVerts_iff_closedNeighborSet_eq_univ.mp hx,
          mem_universalVerts_iff_closedNeighborSet_eq_univ.mp
            (fun _ h ↦ Group.powerGraph_adj_one_left.mpr h.symm)]
      exact ⟨fun h ↦ nRel_trans h1x h, fun h ↦ nRel_trans (nRel_symm h1x) h⟩
    · exact hdiam

/-- **Corollary**: in a non-cyclic finite abelian group `G`, the `N`
and `◇` relations coincide (`nRel G x y ↔ diamondRel G x y`). -/
theorem abelian_nRel_iff_diamondRel_of_not_isCyclic {G : Type*} [CommGroup G] [Finite G]
    (hnc : ¬ IsCyclic G) (x y : G) :
    nRel G x y ↔ diamondRel G x y := by
  by_cases hxy : x = y
  · subst hxy; simp [nRel_refl, diamondRel_refl]
  · rw [abelian_nRel_iff hxy]
    refine ⟨?_, Or.inr⟩
    rintro (⟨hx, hy⟩ | hdiam)
    · have : Nontrivial (Group.powerGraph G).universalVerts :=
        ⟨⟨⟨x, hx⟩, ⟨y, hy⟩, fun h ↦ hxy (congrArg Subtype.val h)⟩⟩
      exact (hnc (one_lt_card_universalVerts_iff_of_comm.mp Finite.one_lt_card).1).elim
    · exact hdiam

end AbelianNRelation

/-! ### 2. Recognizing Prime-Power and Order-3 Elements -/

section PrimePowerRecognition

private lemma card_neighbor_dvd_primePow_of_orderOf {G : Type*} [Group G] [Finite G]
    {x : G} {p i : ℕ} (hp : p.Prime) (hi : 1 ≤ i) (hx : orderOf x = p ^ i) :
    Nat.card {z : G | (Group.powerGraph G).Adj x z ∧ orderOf z ∣ p ^ (i - 1)} = p ^ (i - 1) := by
  have hxp_ord : orderOf (x ^ p) = p ^ (i - 1) := by
    rw [orderOf_pow, hx, Nat.gcd_eq_right (dvd_pow_self p (by omega))]
    cases i with
    | zero => omega
    | succ j => simp [pow_succ, Nat.mul_div_cancel _ hp.pos]
  have heq : {z : G | (Group.powerGraph G).Adj x z ∧ orderOf z ∣ p ^ (i - 1)} =
      (Subgroup.zpowers (x ^ p) : Set G) := by
    ext z
    change ((Group.powerGraph G).Adj x z ∧ orderOf z ∣ p ^ (i - 1)) ↔
      z ∈ Subgroup.zpowers (x ^ p)
    refine ⟨fun ⟨hadj, hdvd⟩ ↦ ?_, fun hz ↦ ?_⟩
    · have hz_in_x : z ∈ Subgroup.zpowers x := by
        rcases hadj.2 with hxz | hzx
        · have hpx : p ^ i ∣ p ^ (i - 1) := (hx ▸ orderOf_dvd_of_mem_zpowers hxz).trans hdvd
          have hlt := Nat.pow_lt_pow_right hp.one_lt (by omega : i - 1 < i)
          have hle := Nat.le_of_dvd (pow_pos hp.pos _) hpx; omega
        · exact hzx
      let H := Subgroup.zpowers x
      obtain ⟨t, ht⟩ := Subgroup.mem_zpowers_iff.mp (mem_zpowers_of_orderOf_dvd_of_isCyclic
        (u := (⟨z, hz_in_x⟩ : H)) (v := (⟨x ^ p, H.pow_mem (Subgroup.mem_zpowers x) p⟩ : H))
        (by simpa [Subgroup.orderOf_coe, hxp_ord] using hdvd))
      exact Subgroup.mem_zpowers_iff.mpr ⟨t, congrArg Subtype.val ht⟩
    · have hzdvd : orderOf z ∣ p ^ (i - 1) := hxp_ord ▸ orderOf_dvd_of_mem_zpowers hz
      have hne : x ≠ z := fun h ↦ by
        have hlt := Nat.pow_lt_pow_right hp.one_lt (by omega : i - 1 < i)
        have hle := Nat.le_of_dvd (pow_pos hp.pos _) (hx ▸ h ▸ hzdvd); omega
      exact ⟨⟨hne, Or.inr (Subgroup.zpowers_le.mpr (Subgroup.npow_mem_zpowers x p) hz)⟩, hzdvd⟩
  rw [heq, SetLike.coe_sort_coe, Nat.card_zpowers, hxp_ord]

private lemma proper_primePow_dvd_of_card_eq {G : Type*} [CommGroup G] [Finite G]
    {x : G} {p i : ℕ} (hp : p.Prime) (hi : 2 ≤ i)
    (hcard_d : Nat.card (diamondClass x) = p ^ (i - 1) * (p - 1))
    (hcard_n : Nat.card {z : G | (Group.powerGraph G).Adj x z ∧
      orderOf z ∣ p ^ (i - 1)} = p ^ (i - 1)) :
    p ^ (i - 1) ∣ orderOf x ∧ p ^ (i - 1) ≠ orderOf x := by
  let X : Set G := {z : G | (Group.powerGraph G).Adj x z ∧ orderOf z ∣ p ^ (i - 1)}
  have hnot_dvd : ¬ orderOf x ∣ p ^ (i - 1) := fun hdvd ↦ by
    obtain ⟨k, hki, hxk⟩ := (Nat.dvd_prime_pow hp).mp hdvd
    have hphi : Nat.totient (orderOf x) = p ^ (i - 1) * (p - 1) := by
      rw [← card_diamondClass_eq_totient, hcard_d]
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · rw [hxk, pow_zero, Nat.totient_one] at hphi
      have h2_le_p : 2 ≤ p ^ (i - 1) := hp.two_le.trans (le_self_pow₀ hp.pos (by omega))
      have hge2 : 2 ≤ p ^ (i - 1) * (p - 1) :=
        calc 2 = 2 * 1 := by norm_num
          _ ≤ p ^ (i - 1) * (p - 1) := Nat.mul_le_mul h2_le_p (Nat.sub_pos_of_lt hp.one_lt)
      omega
    · rw [hxk, Nat.totient_prime_pow hp hk_pos] at hphi
      have hlt : p ^ (k - 1) * (p - 1) < p ^ (i - 1) * (p - 1) :=
        Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right hp.one_lt (by omega))
          (Nat.sub_pos_of_lt hp.one_lt)
      omega
  have hX_sub : X ⊆ (Subgroup.zpowers x : Set G) := fun z ⟨hadj, hdvd⟩ ↦
    hadj.2.elim (fun hxz ↦ absurd ((orderOf_dvd_of_mem_zpowers hxz).trans hdvd) hnot_dvd) id
  let K : Subgroup G := Subgroup.closure X
  have hK_le_pow : K ≤ (powMonoidHom (p ^ (i - 1))).ker := by
    rw [Subgroup.closure_le]
    intro z ⟨_, hdvd⟩
    simpa [SetLike.mem_coe, MonoidHom.mem_ker, powMonoidHom_apply] using
      orderOf_dvd_iff_pow_eq_one.mp hdvd
  have hK_le_x : K ≤ Subgroup.zpowers x := by rw [Subgroup.closure_le]; exact hX_sub
  have hx_not_K : x ∉ K := fun hxK ↦ hnot_dvd (orderOf_dvd_of_pow_eq_one (by
    simpa [powMonoidHom_apply] using hK_le_pow hxK))
  have hK_eq_X : (K : Set G) = X := Set.Subset.antisymm (fun y hy ↦ ⟨fun h ↦ hx_not_K (h ▸ hy),
    Or.inr (hK_le_x hy)⟩ |> fun h ↦ ⟨h, orderOf_dvd_of_pow_eq_one (by
      simpa [powMonoidHom_apply] using hK_le_pow hy)⟩) Subgroup.subset_closure
  have hcard_K : Nat.card K = p ^ (i - 1) := by
    rw [show (K : Type _) = (K : Set G) from rfl, hK_eq_X, hcard_n]
  refine ⟨?_, fun heq ↦ hnot_dvd (heq ▸ dvd_rfl)⟩
  rw [← hcard_K, ← Nat.card_zpowers x]; exact Subgroup.card_dvd_of_le hK_le_x

private lemma prime_pow_eq_of_totient_eq_and_proper_dvd {p i n : ℕ} (hp : p.Prime) (hi : 2 ≤ i)
    (hn_pos : 0 < n) (hdvd_pred : p ^ (i - 1) ∣ n) (hne_pred : p ^ (i - 1) ≠ n)
    (hphi : Nat.totient n = p ^ (i - 1) * (p - 1))
    (hno2 : p ≠ 2 → ¬ 2 ∣ n) (hno3 : p = 2 → ¬ 3 ∣ n) : n = p ^ i := by
  have hpi_dvd : p ^ i ∣ n := by
    by_contra hndvd
    have ha_eq : n.factorization p = i - 1 := by
      have hge := (hp.pow_dvd_iff_le_factorization hn_pos.ne').mp hdvd_pred
      have hlt : n.factorization p < i := by_contra fun h ↦
        hndvd ((hp.pow_dvd_iff_le_factorization hn_pos.ne').mpr (by omega))
      omega
    let m := n / p ^ (i - 1)
    have hm_eq : n = p ^ (i - 1) * m := (Nat.mul_div_cancel' hdvd_pred).symm
    have hm_not_p : ¬ p ∣ m := by dsimp [m]; rw [← ha_eq]; exact Nat.not_dvd_ordCompl hp hn_pos.ne'
    have hcop := (hp.coprime_iff_not_dvd.mpr hm_not_p).pow_left (i - 1)
    have hphi_eq : p ^ (i - 2) * (p - 1) * Nat.totient m = p ^ (i - 2) * (p - 1) * p := by
      calc p ^ (i - 2) * (p - 1) * Nat.totient m
          = Nat.totient (p ^ (i - 1)) * Nat.totient m := by
              rw [Nat.totient_prime_pow hp (by omega), show i - 1 - 1 = i - 2 by omega]
        _ = Nat.totient n := by rw [← Nat.totient_mul hcop, ← hm_eq]
        _ = p ^ (i - 1) * (p - 1) := hphi
        _ = p ^ (i - 2) * (p - 1) * p := by
              rw [show i - 1 = i - 2 + 1 by omega, pow_succ]; ring
    have hphi_m : Nat.totient m = p := Nat.eq_of_mul_eq_mul_left
      (mul_pos (pow_pos hp.pos _) (Nat.sub_pos_of_lt hp.one_lt)) hphi_eq
    have hm1 : m ≠ 1 := fun h ↦ hne_pred (by rw [hm_eq, h, mul_one])
    have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h ↦ by
      rw [h, mul_zero] at hm_eq; exact hn_pos.ne' hm_eq
    by_cases hp2 : p = 2
    · subst hp2
      have hm3 : m = 3 := by
        rcases TauCeti.Nat.totient_le_two_iff.mp hphi_m.le with h | h | h | h | h | h
        · omega
        · exact absurd h hm1
        · exact absurd (Nat.dvd_of_mod_eq_zero (by omega)) hm_not_p
        · exact h
        · exact absurd (Nat.dvd_of_mod_eq_zero (by omega)) hm_not_p
        · exact absurd (Nat.dvd_of_mod_eq_zero (by omega)) hm_not_p
      exact hno3 rfl (by rw [hm_eq, hm3]; exact dvd_mul_left 3 _)
    · have hm2 : m ≠ 2 := fun h ↦ hno2 hp2 (by rw [hm_eq, h]; exact dvd_mul_left 2 _)
      have heven : Even (Nat.totient m) := Nat.totient_even (by omega)
      rw [hphi_m] at heven; exact hp2 ((Nat.Prime.even_iff hp).mp heven)
  rcases (totient_dvd_and_eq_iff_of_dvd (pow_pos hp.pos i) hn_pos hpi_dvd).2.mp
      (by rw [Nat.totient_prime_pow hp (by omega), hphi]) with heq | ⟨hodd, h2n⟩
  · exact heq.symm
  · by_cases hp2 : p = 2
    · subst hp2
      exact absurd hodd (Nat.not_odd_iff_even.mpr
        (even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega))))
    · exact absurd (h2n ▸ dvd_mul_right 2 (p ^ i)) (hno2 hp2)

/-- **Claim 1 of `\label{abelUPG}`**: when `p ≠ 2` is the smallest prime
divisor of `Nat.card G` for a finite abelian group `G`, an element `x : G` has order `p ^ i`
(`1 ≤ i`) if and only if `Nat.card (diamondClass x) = p ^ (i - 1) * (p - 1)` and `x` has
`p ^ (i - 1)` neighbors in `Group.powerGraph G` of order dividing `p ^ (i - 1)`. -/
theorem orderOf_eq_prime_pow_iff_of_odd_minPrime {G : Type*} [CommGroup G] [Finite G]
    {p : ℕ} (hp : p.Prime) (hp_odd : p ≠ 2)
    (hp_min : ∀ q : ℕ, q.Prime → q ∣ Nat.card G → p ≤ q)
    {x : G} {i : ℕ} (hi : 1 ≤ i) :
    orderOf x = p ^ i ↔
      Nat.card (diamondClass x) = p ^ (i - 1) * (p - 1) ∧
        Nat.card {z : G | (Group.powerGraph G).Adj x z ∧ orderOf z ∣ p ^ (i - 1)} =
          p ^ (i - 1) := by
  refine ⟨fun hx ↦ ⟨by rw [card_diamondClass_eq_totient, hx, Nat.totient_prime_pow hp hi],
      card_neighbor_dvd_primePow_of_orderOf hp hi hx⟩, fun ⟨hcard_d, hcard_n⟩ ↦ ?_⟩
  have hphi : Nat.totient (orderOf x) = p ^ (i - 1) * (p - 1) := by
    rw [← card_diamondClass_eq_totient, hcard_d]
  have h2_not_dvd : ¬ 2 ∣ Nat.card G := fun h2 ↦
    hp_odd (le_antisymm (hp_min 2 Nat.prime_two h2) hp.two_le)
  rcases eq_or_lt_of_le hi with rfl | hi2
  · simp only [Nat.sub_self, pow_zero, one_mul] at hphi
    have hord_pos := orderOf_pos x
    have hgt1 : 1 < orderOf x := by
      by_contra hle; rw [show orderOf x = 1 by omega, Nat.totient_one] at hphi
      have := hp.two_le; omega
    let q := (orderOf x).minFac
    have hq : q.Prime := Nat.minFac_prime hgt1.ne'
    have hqdvd := Nat.minFac_dvd (orderOf x)
    have hpq : p ≤ q := hp_min q hq (hqdvd.trans (orderOf_dvd_natCard x))
    let l := (orderOf x).factorization q
    have hl_pos : 0 < l := hq.factorization_pos_of_dvd hord_pos.ne' hqdvd
    let m := orderOf x / q ^ l
    have hcop := (Nat.coprime_ordCompl hq hord_pos.ne').pow_left l
    have hmul : q ^ l * m = orderOf x := Nat.mul_div_cancel' (Nat.ordProj_dvd _ q)
    have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h ↦ by
      rw [h, mul_zero] at hmul; exact hord_pos.ne' hmul.symm
    have hphi_mul : q ^ (l - 1) * (q - 1) * Nat.totient m = p - 1 := by
      rw [← Nat.totient_prime_pow hq hl_pos, ← Nat.totient_mul hcop, hmul, hphi]
    have hl1 : l = 1 := by
      by_contra hl_ne
      have hq3 : 3 ≤ q := by have := hp.two_le; omega
      have hle_pow : q ≤ q ^ (l - 1) := le_self_pow₀ hq.pos (by omega)
      have hle1 : q * 2 ≤ q ^ (l - 1) * (q - 1) := Nat.mul_le_mul hle_pow (by omega)
      have hle2 : q ^ (l - 1) * (q - 1) ≤ q ^ (l - 1) * (q - 1) * Nat.totient m :=
        Nat.le_mul_of_pos_right _ (Nat.totient_pos.mpr hm_pos)
      omega
    rw [hl1, Nat.sub_self, pow_zero, one_mul] at hphi_mul
    rcases eq_or_lt_of_le (by omega : 1 ≤ m) with hm1 | hm_gt1
    · rw [← hm1, Nat.totient_one, mul_one] at hphi_mul
      have hqp : q = p := by have := hp.two_le; omega
      rw [← hmul, hl1, pow_one, ← hm1, mul_one, hqp, pow_one]
    · have hm2 : m ≠ 2 := fun h ↦ h2_not_dvd
        ((by rw [← hmul, h]; exact dvd_mul_left 2 _ : 2 ∣ orderOf x).trans (orderOf_dvd_natCard x))
      have hphi_m : 1 < Nat.totient m := by
        by_contra hle
        have h1 : Nat.totient m = 1 := by have := Nat.totient_pos.mpr hm_pos; omega
        rcases Nat.totient_eq_one_iff.mp h1 with h | h <;> omega
      have hlt := lt_mul_of_one_lt_right (Nat.sub_pos_of_lt hq.one_lt) hphi_m
      omega
  · obtain ⟨hdvd_pred, hne_pred⟩ := proper_primePow_dvd_of_card_eq hp hi2 hcard_d hcard_n
    exact prime_pow_eq_of_totient_eq_and_proper_dvd hp hi2 (orderOf_pos x) hdvd_pred hne_pred
      hphi (fun _ h2 ↦ h2_not_dvd (h2.trans (orderOf_dvd_natCard x))) (fun h ↦ absurd h hp_odd)

/-- **Claim 2 of `\label{abelUPG}`**: in a finite abelian group `G`, an
element `x : G` has order `2 ^ i` (`1 ≤ i`) if and only if `diamondClass x ≠ diamondClass 1`,
`Nat.card (diamondClass x) = 2 ^ (i - 1)`, `x` has `2 ^ (i - 1)` neighbors of order dividing
`2 ^ (i - 1)`, and `x` has no neighbors of order `3`. -/
theorem orderOf_eq_two_pow_iff_of_even {G : Type*} [CommGroup G] [Finite G]
    {x : G} {i : ℕ} (hi : 1 ≤ i) :
    orderOf x = 2 ^ i ↔
      diamondClass x ≠ diamondClass 1 ∧
        Nat.card (diamondClass x) = 2 ^ (i - 1) ∧
        Nat.card {z : G | (Group.powerGraph G).Adj x z ∧ orderOf z ∣ 2 ^ (i - 1)} = 2 ^ (i - 1) ∧
        ∀ z : G, orderOf z = 3 → ¬ (Group.powerGraph G).Adj x z := by
  refine ⟨fun hx ↦ ⟨fun heq ↦ ?_, ?_,
      card_neighbor_dvd_primePow_of_orderOf Nat.prime_two hi hx, fun z hz hadj ↦ ?_⟩, ?_⟩
  · have h1 : (1 : G) ∈ diamondClass x := heq ▸ diamondRel_refl 1
    rw [mem_diamondClass_iff, diamondRel_iff_zpowers_eq, Subgroup.zpowers_one_eq_bot] at h1
    have hcard : orderOf x = 1 := by rw [← Nat.card_zpowers, h1, Subgroup.card_bot]
    have hge : 2 ≤ 2 ^ i := by simpa using Nat.pow_le_pow_right (by norm_num : 0 < 2) hi
    omega
  · rw [card_diamondClass_eq_totient, hx, Nat.totient_prime_pow Nat.prime_two hi]; simp
  · rcases hadj.2 with hmem | hmem
    · have : 2 ∣ 3 := (dvd_pow_self 2 (by omega)).trans (hz ▸ hx ▸ orderOf_dvd_of_mem_zpowers hmem)
      omega
    · have := Nat.prime_three.dvd_of_dvd_pow (hz ▸ hx ▸ orderOf_dvd_of_mem_zpowers hmem); omega
  · rintro ⟨hne1, hcard_d, hcard_n, hno3⟩
    have hphi : Nat.totient (orderOf x) = 2 ^ (i - 1) := by
      rw [← card_diamondClass_eq_totient, hcard_d]
    rcases eq_or_lt_of_le hi with rfl | hi2
    · simp only [Nat.sub_self, pow_zero] at hphi ⊢
      rcases Nat.totient_eq_one_iff.mp hphi with h1 | h2
      · exact absurd (by rw [orderOf_eq_one_iff.mp h1]) hne1
      · exact h2
    · have hcard_d' : Nat.card (diamondClass x) = 2 ^ (i - 1) * (2 - 1) := by simpa using hcard_d
      obtain ⟨hdvd_pred, hne_pred⟩ :=
        proper_primePow_dvd_of_card_eq Nat.prime_two hi2 hcard_d' hcard_n
      refine prime_pow_eq_of_totient_eq_and_proper_dvd Nat.prime_two hi2 (orderOf_pos x)
        hdvd_pred hne_pred (by simpa using hphi) (fun h ↦ absurd rfl h) fun _ h3 ↦ ?_
      let H := Subgroup.zpowers x
      have h3_H : 3 ∣ Nat.card H := by rwa [Nat.card_zpowers]
      obtain ⟨z, hz_ord⟩ := exists_orderOf_eq_of_isCyclic (G := H) (d := 3) h3_H
      have hz1_ord : orderOf z.1 = 3 := by simpa [Subgroup.orderOf_coe] using hz_ord
      have hne_xz : x ≠ z.1 := fun h ↦ by
        have : 2 ∣ 3 := (dvd_pow_self 2 (by omega)).trans (hz1_ord ▸ h ▸ hdvd_pred)
        omega
      exact hno3 z.1 hz1_ord ⟨hne_xz, Or.inr z.2⟩

/-- Recognition of elements of order `3` in any finite group via `diamondClass` cardinality
and non-adjacency to involutions (used in `\label{abelUPG}` for `p = 2`). -/
theorem orderOf_eq_three_iff_card_diamondClass {G : Type*} [Group G] [Finite G] {x : G} :
    orderOf x = 3 ↔
      Nat.card (diamondClass x) = 2 ∧
        ∀ z : G, orderOf z = 2 → ¬ (Group.powerGraph G).Adj x z := by
  refine ⟨fun hx ↦ ⟨by rw [card_diamondClass_eq_totient, hx]; decide, fun z hz hadj ↦ ?_⟩, ?_⟩
  · rcases hadj.2 with hmem | hmem
    · have : 3 ∣ 2 := hz ▸ hx ▸ orderOf_dvd_of_mem_zpowers hmem; omega
    · have : 2 ∣ 3 := hz ▸ hx ▸ orderOf_dvd_of_mem_zpowers hmem; omega
  · rintro ⟨hcard, hno2⟩
    rw [card_diamondClass_eq_totient] at hcard
    have hpos : 0 < orderOf x := orderOf_pos x
    rcases TauCeti.Nat.totient_le_two_iff.mp hcard.le with h | h | h | h | h | h
    · omega
    · rw [h, Nat.totient_one] at hcard; omega
    · rw [h, Nat.totient_two] at hcard; omega
    · exact h
    · have hord2 : orderOf (x ^ 2) = 2 := by rw [orderOf_pow, h]; decide
      exact absurd ⟨fun heq ↦ by have := congrArg orderOf heq; rw [h, hord2] at this; omega,
        Or.inr (Subgroup.npow_mem_zpowers x 2)⟩ (hno2 (x ^ 2) hord2)
    · have hord2 : orderOf (x ^ 3) = 2 := by rw [orderOf_pow, h]; decide
      exact absurd ⟨fun heq ↦ by have := congrArg orderOf heq; rw [h, hord2] at this; omega,
        Or.inr (Subgroup.npow_mem_zpowers x 3)⟩ (hno2 (x ^ 3) hord2)

end PrimePowerRecognition

/-! ### 3. Reconstruction of Finite Abelian Groups -/

section AbelianReconstruction

private lemma abelian_powerGraphIso_ind :
    ∀ n : ℕ, ∀ {G₁ G₂ : Type*} [CommGroup G₁] [CommGroup G₂] [Finite G₁] [Finite G₂],
      Nat.card G₁ = n → Nonempty (Group.powerGraph G₁ ≃g Group.powerGraph G₂) →
      Nonempty (G₁ ≃* G₂) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro G₁ G₂ _ _ _ _ hcn ⟨ψ⟩
    have hcard_eq : Nat.card G₁ = Nat.card G₂ := Nat.card_congr ψ.toEquiv
    by_cases hsub₁ : Subsingleton G₁
    · have hsub₂ : Subsingleton G₂ := (Nat.card_eq_one_iff_unique.mp
        (hcard_eq.symm.trans (Nat.card_eq_one_iff_unique.mpr ⟨hsub₁, ⟨1⟩⟩))).1
      exact ⟨{ toEquiv := ⟨fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ Subsingleton.elim _ _,
          fun _ ↦ Subsingleton.elim _ _⟩, map_mul' := fun _ _ ↦ Subsingleton.elim _ _ }⟩
    · have hnt₁ : Nontrivial G₁ := not_subsingleton_iff_nontrivial.mp hsub₁
      have hnt₂ : Nontrivial G₂ := Finite.one_lt_card_iff_nontrivial.mp
        (hcard_eq ▸ Finite.one_lt_card (α := G₁))
      by_cases hcyc₁ : IsCyclic G₁
      · have hS₂ : 1 < Nat.card (Group.powerGraph G₂).universalVerts :=
          card_universalVerts_eq_of_iso ψ ▸ one_lt_card_universalVerts_iff_of_comm.mpr ⟨hcyc₁, hnt₁⟩
        have hcyc₂ := (one_lt_card_universalVerts_iff_of_comm.mp hS₂).1
        exact ⟨mulEquivOfCyclicCardEq hcard_eq⟩
      · have hcyc₂ : ¬ IsCyclic G₂ := fun hcyc₂ ↦ by
          have hS₁ : 1 < Nat.card (Group.powerGraph G₁).universalVerts :=
            (card_universalVerts_eq_of_iso ψ).symm ▸
              one_lt_card_universalVerts_iff_of_comm.mpr ⟨hcyc₂, hnt₂⟩
          exact hcyc₁ (one_lt_card_universalVerts_iff_of_comm.mp hS₁).1
        have hgt1 : 1 < Nat.card G₁ := Finite.one_lt_card
        let p := (Nat.card G₁).minFac
        have hp : p.Prime := Nat.minFac_prime hgt1.ne'
        have : Fact p.Prime := ⟨hp⟩
        have hp_dvd₁ : p ∣ Nat.card G₁ := Nat.minFac_dvd _
        have hp_min₁ : ∀ q : ℕ, q.Prime → q ∣ Nat.card G₁ → p ≤ q :=
          fun q hq hqdvd ↦ Nat.minFac_le_of_dvd hq.two_le hqdvd
        have hp_min₂ : ∀ q : ℕ, q.Prime → q ∣ Nat.card G₂ → p ≤ q :=
          fun q hq hqdvd ↦ hp_min₁ q hq (hcard_eq ▸ hqdvd)
        have hψ1 : ψ 1 = 1 := by
          by_contra hne1
          have h1_star : (1 : G₂) ∈ (Group.powerGraph G₂).universalVerts :=
            fun _ h ↦ Group.powerGraph_adj_one_left.mpr h.symm
          have hψ1_star : ψ 1 ∈ (Group.powerGraph G₂).universalVerts := fun w hw ↦ by
            rw [← ψ.apply_symm_apply w, ψ.map_adj_iff]
            exact Group.powerGraph_adj_one_left.mpr (fun h ↦ hw (by rw [← h, ψ.apply_symm_apply]))
          have : Nontrivial (Group.powerGraph G₂).universalVerts :=
            ⟨⟨⟨ψ 1, hψ1_star⟩, ⟨1, h1_star⟩, fun h ↦ hne1 (congrArg Subtype.val h)⟩⟩
          exact hcyc₂ (one_lt_card_universalVerts_iff_of_comm.mp Finite.one_lt_card).1
        have hψ_one_iff : ∀ x : G₁, ψ x = 1 ↔ x = 1 :=
          fun x ↦ ⟨fun h ↦ ψ.injective (h.trans hψ1.symm), fun h ↦ h ▸ hψ1⟩
        have hdiam_eq : ∀ x : G₁, diamondClass (ψ x) = ψ '' diamondClass x := fun x ↦ by
          have heq₁ : diamondClass x = nClass x :=
            Set.ext fun z ↦ (abelian_nRel_iff_diamondRel_of_not_isCyclic hcyc₁ x z).symm
          have heq₂ : diamondClass (ψ x) = nClass (ψ x) :=
            Set.ext fun w ↦ (abelian_nRel_iff_diamondRel_of_not_isCyclic hcyc₂ (ψ x) w).symm
          rw [heq₂, (iso_nClass_image ψ x).1, heq₁]
        have hdiam_card : ∀ x : G₁, Nat.card (diamondClass (ψ x)) = Nat.card (diamondClass x) :=
          fun x ↦ by rw [hdiam_eq x, Nat.card_image_of_injective ψ.injective]
        have hdiam_ne1 : ∀ x : G₁,
            diamondClass (ψ x) ≠ diamondClass 1 ↔ diamondClass x ≠ diamondClass 1 := fun x ↦ by
          rw [← hψ1, hdiam_eq x, hdiam_eq 1]
          exact not_congr ⟨fun h ↦ Set.image_injective.mpr ψ.injective h, congrArg (ψ '' ·)⟩
        have hord2 : ∀ x : G₁, orderOf (ψ x) = 2 ↔ orderOf x = 2 := fun x ↦ by
          rw [orderOf_eq_two_iff_card_diamondClass, orderOf_eq_two_iff_card_diamondClass,
            hdiam_ne1 x, hdiam_card x]
        have hord3 : ∀ x : G₁, orderOf (ψ x) = 3 ↔ orderOf x = 3 := fun x ↦ by
          rw [orderOf_eq_three_iff_card_diamondClass, orderOf_eq_three_iff_card_diamondClass,
            hdiam_card x]
          refine and_congr_right fun _ ↦ ⟨fun h z hz hadj ↦
            h (ψ z) ((hord2 z).mpr hz) (ψ.map_adj_iff.mpr hadj), fun h w hw hadj ↦ ?_⟩
          rw [← ψ.apply_symm_apply w] at hw hadj
          exact h (ψ.symm w) ((hord2 _).mp hw) (ψ.map_adj_iff.mp hadj)
        have hord_pres : ∀ i : ℕ, 1 ≤ i →
            ∀ x : G₁, orderOf (ψ x) = p ^ i ↔ orderOf x = p ^ i := by
          intro i hi
          induction i using Nat.strong_induction_on with
          | ind i ih_i =>
            intro x
            have hdvd_pres : ∀ z : G₁, orderOf (ψ z) ∣ p ^ (i - 1) ↔ orderOf z ∣ p ^ (i - 1) :=
              fun z ↦ orderOf_dvd_primePow_iff_of_pres hp hψ_one_iff (fun j hj hji ↦ by
                rcases eq_or_lt_of_le hi with rfl | _
                · omega
                · exact ih_i j (by omega) hj) z
            have hcard_n_eq :
                Nat.card {w : G₂ | (Group.powerGraph G₂).Adj (ψ x) w ∧
                  orderOf w ∣ p ^ (i - 1)} =
                Nat.card {z : G₁ | (Group.powerGraph G₁).Adj x z ∧
                  orderOf z ∣ p ^ (i - 1)} := by
              have himg : {w : G₂ | (Group.powerGraph G₂).Adj (ψ x) w ∧
                  orderOf w ∣ p ^ (i - 1)} =
                  ψ '' {z : G₁ | (Group.powerGraph G₁).Adj x z ∧ orderOf z ∣ p ^ (i - 1)} := by
                ext w; simp only [Set.mem_image]
                refine ⟨fun ⟨hadj, hdvd⟩ ↦ ⟨ψ.symm w, ⟨?_, ?_⟩, ψ.apply_symm_apply w⟩, ?_⟩
                · rw [← ψ.map_adj_iff, ψ.apply_symm_apply]; exact hadj
                · rw [← hdvd_pres (ψ.symm w), ψ.apply_symm_apply]; exact hdvd
                · rintro ⟨z, ⟨hadj, hdvd⟩, rfl⟩
                  exact ⟨ψ.map_adj_iff.mpr hadj, (hdvd_pres z).mpr hdvd⟩
              rw [himg, Nat.card_image_of_injective ψ.injective]
            by_cases hp2 : p = 2
            · rw [hp2] at hcard_n_eq ⊢
              rw [orderOf_eq_two_pow_iff_of_even hi, orderOf_eq_two_pow_iff_of_even hi,
                hdiam_ne1 x, hdiam_card x, hcard_n_eq]
              refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
                and_congr_right fun _ ↦ ⟨fun h z hz hadj ↦
                  h (ψ z) ((hord3 z).mpr hz) (ψ.map_adj_iff.mpr hadj), fun h w hw hadj ↦ ?_⟩
              rw [← ψ.apply_symm_apply w] at hw hadj
              exact h (ψ.symm w) ((hord3 _).mp hw) (ψ.map_adj_iff.mp hadj)
            · rw [orderOf_eq_prime_pow_iff_of_odd_minPrime hp hp2 hp_min₂ hi,
                orderOf_eq_prime_pow_iff_of_odd_minPrime hp hp2 hp_min₁ hi,
                hdiam_card x, hcard_n_eq]
        let P₁ : Sylow p G₁ := default
        let P₂ : Sylow p G₂ := default
        have hP_pres : ∀ x : G₁, x ∈ (P₁ : Subgroup G₁) ↔ ψ x ∈ (P₂ : Subgroup G₂) := fun x ↦ by
          rw [sylow_mem_iff_exists_orderOf_eq_pow P₁ x,
            sylow_mem_iff_exists_orderOf_eq_pow P₂ (ψ x)]
          refine exists_congr fun k ↦ ?_
          rcases Nat.eq_zero_or_pos k with rfl | hk_pos
          · simp only [pow_zero, orderOf_eq_one_iff, hψ_one_iff]
          · exact (hord_pres k hk_pos x).symm
        have hP_pow_cnt : ∀ r : ℕ,
            Nat.card {x : P₁ | x ^ p ^ r = 1} = Nat.card {y : P₂ | y ^ p ^ r = 1} := fun r ↦ by
          have hpow_pres : ∀ x : G₁, (ψ x) ^ p ^ r = 1 ↔ x ^ p ^ r = 1 := fun x ↦ by
            simp only [← orderOf_dvd_iff_pow_eq_one]
            exact orderOf_dvd_primePow_iff_of_pres hp hψ_one_iff (fun j hj _ ↦ hord_pres j hj) x
          refine Nat.card_congr
            { toFun := fun ⟨x, hx⟩ ↦ ⟨⟨ψ x.1, (hP_pres x.1).mp x.2⟩,
                Subtype.ext (by simpa using (hpow_pres x.1).mpr (congrArg Subtype.val hx))⟩
              invFun := fun ⟨y, hy⟩ ↦ ⟨⟨ψ.symm y.1, (hP_pres (ψ.symm y.1)).mpr
                (by simp [ψ.apply_symm_apply])⟩,
                Subtype.ext (by simpa using (hpow_pres (ψ.symm y.1)).mp (by
                  simpa [ψ.apply_symm_apply] using congrArg Subtype.val hy))⟩
              left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (Subtype.ext (ψ.symm_apply_apply x.1))
              right_inv := fun ⟨y, _⟩ ↦ Subtype.ext (Subtype.ext (ψ.apply_symm_apply y.1)) }
        obtain ⟨eP⟩ := mulEquiv_of_isPGroup_of_card_pow_eq hp P₁.isPGroup P₂.isPGroup hP_pow_cnt
        obtain ⟨⟨eG₁⟩, hH₁_char⟩ := mulEquiv_sylow_prod_coprime P₁
        obtain ⟨⟨eG₂⟩, hH₂_char⟩ := mulEquiv_sylow_prod_coprime P₂
        let H₁ := coprimeSubgroup G₁ p
        let H₂ := coprimeSubgroup G₂ p
        have hH_pres : ∀ z : G₁, z ∈ H₁ ↔ ψ z ∈ H₂ := fun z ↦ by
          change z ∈ coprimeSubgroup G₁ p ↔ ψ z ∈ coprimeSubgroup G₂ p
          rw [hH₁_char z, hH₂_char (ψ z), hψ_one_iff z, not_congr (hP_pres z)]
          refine or_congr_right (and_congr_right fun _ ↦ ⟨fun h w hwP hw1 hadj ↦ ?_,
              fun h w hwP hw1 hadj ↦ ?_⟩)
          · rw [← ψ.apply_symm_apply w] at hwP hw1 hadj
            exact h (ψ.symm w) ((hP_pres _).mpr (by simpa [ψ.apply_symm_apply] using hwP))
              (fun h0 ↦ hw1 (by rw [h0, hψ1])) (ψ.map_adj_iff.mp hadj)
          · exact h (ψ w) ((hP_pres w).mp hwP) (fun h0 ↦ hw1 ((hψ_one_iff w).mp h0))
              (ψ.map_adj_iff.mpr hadj)
        let ψH : Group.powerGraph H₁ ≃g Group.powerGraph H₂ :=
          { toFun := fun ⟨z, hz⟩ ↦ ⟨ψ z, (hH_pres z).mp hz⟩
            invFun := fun ⟨w, hw⟩ ↦ ⟨ψ.symm w, (hH_pres (ψ.symm w)).mpr
              (by simpa [ψ.apply_symm_apply] using hw)⟩
            left_inv := fun ⟨z, _⟩ ↦ Subtype.ext (ψ.symm_apply_apply z)
            right_inv := fun ⟨w, _⟩ ↦ Subtype.ext (ψ.apply_symm_apply w)
            map_rel_iff' := fun {a b} ↦ by
              simp only [← powerGraph_induce_subgroup, SimpleGraph.induce_adj]
              exact ψ.map_adj_iff }
        have hcard_H_lt : Nat.card H₁ < n := by
          have hP_gt1 : 1 < Nat.card P₁ := by
            rw [Sylow.card_eq_multiplicity P₁]
            exact one_lt_pow₀ hp.one_lt (hp.factorization_pos_of_dvd Nat.card_pos.ne' hp_dvd₁).ne'
          have hmul : Nat.card G₁ = Nat.card P₁ * Nat.card H₁ := by
            rw [Nat.card_congr eG₁.toEquiv, Nat.card_prod]
          have hH_pos : 0 < Nat.card H₁ := Nat.card_pos
          nlinarith
        obtain ⟨eH⟩ := ih (Nat.card H₁) (hcn ▸ hcard_H_lt) rfl ⟨ψH⟩
        exact ⟨(eG₁.trans (eP.prodCongr eH)).trans eG₂.symm⟩

/-- **Theorem (`\label{abelUPG}`, Cameron–Giudici / Pinzauti Theorem 3.1)**: if `G₁` and `G₂` are
finite abelian groups with isomorphic power graphs `Group.powerGraph G₁ ≃g Group.powerGraph G₂`,
then `G₁` and `G₂` are isomorphic as groups (`G₁ ≃* G₂`) and consequently have isomorphic directed
power graphs (`(directedPowerGraph G₁).Iso (directedPowerGraph G₂)`). -/
theorem abelian_powerGraphIso_implies_mulEquiv_and_directedIso {G₁ G₂ : Type*}
    [CommGroup G₁] [CommGroup G₂] [Finite G₁] [Finite G₂]
    (hiso : Nonempty (Group.powerGraph G₁ ≃g Group.powerGraph G₂)) :
    Nonempty (G₁ ≃* G₂) ∧
      Nonempty ((directedPowerGraph G₁).Iso (directedPowerGraph G₂)) := by
  obtain ⟨e⟩ := abelian_powerGraphIso_ind (Nat.card G₁) rfl hiso
  exact ⟨⟨e⟩, ⟨mulEquiv_directedPowerGraphIso e⟩⟩

end AbelianReconstruction

end Papers.arxiv_2208_13042
