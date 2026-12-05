module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fatma Altunbulak Aksu, İpek Tuvay, "A
   characterization of abelian group codes in terms of their parameters", arXiv:2201.06366,
   https://arxiv.org/abs/2201.06366, DOI: https://doi.org/10.55730/1300-0098.3296. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Papers.arxiv_2201_06366.Defs

import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.GroupTheory.Perm.Cycle.Type


/-!
# Cyclic Subgroups and Unique Prime Covers of Cocyclic Subgroups

Foundational lemmas on subgroup uniqueness in finite cyclic groups, the prime-power cyclic
quotient characterization of cocyclic subgroups in finite abelian $p$-groups, and existence,
order, quotient isomorphism, and minimality (uniqueness) of the prime cover $H^*$
(`cocyclicCover G p H`).

## Main declarations

- `eq_of_card_eq_of_isCyclic`: two subgroups of a finite cyclic group with equal `Nat.card` are
  equal.
- `isCocyclic_iff_quotient_mulEquiv_zmod`: in a finite abelian $p$-group $G$, $H \le G$ is
  cocyclic iff $G / H \simeq^* \mathrm{Multiplicative}(\mathbb{Z}/p^r\mathbb{Z})$ for some
  $r \ge 1$.
- `lt_cocyclicCover_of_isCocyclic`, `card_quotient_cocyclicCover_eq`,
  `card_cocyclicCover_of_isCocyclic`, `quotient_cocyclicCover_mulEquiv_zmod`,
  `cocyclicCover_le_of_lt`, `eq_cocyclicCover_of_lt_of_card_eq`: existence, cardinality
  $p |H|$, quotient isomorphism $\mathrm{cocyclicCover}\;G\;p\;H / H \simeq^*
  \mathrm{Multiplicative}(\mathbb{Z}/p\mathbb{Z})$, and uniqueness of the minimal strict
  overgroup $H^*$ of a cocyclic subgroup $H$ in a finite abelian $p$-group.

## Source correspondence

- Formalizes the cyclic subgroup uniqueness and cocyclic cover properties stated in Section 2
  (`Sec:2`, lines 206–209) of `main.tex`.
-/

public section

namespace Papers.arxiv_2201_06366

section CyclicAndCocyclicCover

private noncomputable def mulEquivMultiplicativeZModOfIsCyclic {G : Type*} [Group G]
    [IsCyclic G] {n : ℕ} (hcard : Nat.card G = n) : G ≃* Multiplicative (ZMod n) :=
  (zmodCyclicMulEquiv ‹IsCyclic G›).symm.trans
    (ZMod.ringEquivCongr hcard).toAddEquiv.toMultiplicative

/-- Two subgroups of a finite cyclic group with the same cardinality are equal. -/
theorem eq_of_card_eq_of_isCyclic {G : Type*} [Group G] [IsCyclic G] [Finite G]
    {H₁ H₂ : Subgroup G} (hcard : Nat.card H₁ = Nat.card H₂) : H₁ = H₂ := by
  classical
  let _ := Fintype.ofFinite G
  set d := Nat.card H₁
  let S : Finset G := Finset.univ.filter (fun a : G ↦ a ^ d = 1)
  have hsub (H : Subgroup G) (hH : Nat.card H = d) : (H : Set G).toFinset = S := by
    refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_
    · rw [Set.mem_toFinset, SetLike.mem_coe] at hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ x,
        congrArg Subtype.val (hH ▸ (pow_card_eq_one' : (⟨x, hx⟩ : H) ^ _ = 1))⟩
    · rw [Set.toFinset_card, ← Nat.card_eq_fintype_card,
        show Nat.card (H : Set G) = d from hH]
      exact IsCyclic.card_pow_eq_one_le Nat.card_pos
  have hS : (H₁ : Set G).toFinset = (H₂ : Set G).toFinset :=
    (hsub H₁ rfl).trans (hsub H₂ hcard.symm).symm
  ext x
  rw [← SetLike.mem_coe, ← Set.mem_toFinset, hS, Set.mem_toFinset, SetLike.mem_coe]

/-- In a finite abelian $p$-group $G$ ($p$ prime), $H \le G$ is cocyclic iff
$G / H \simeq^* \mathrm{Multiplicative}(\mathbb{Z}/p^r\mathbb{Z})$ for some $r \ge 1$. -/
theorem isCocyclic_iff_quotient_mulEquiv_zmod {G : Type*} [CommGroup G] [Finite G]
    {p : ℕ} (hp : p.Prime) (hG : IsPGroup p G) (H : Subgroup G) :
    IsCocyclic H ↔ ∃ r ≥ 1, Nonempty ((G ⧸ H) ≃* Multiplicative (ZMod (p ^ r))) := by
  have : Fact p.Prime := ⟨hp⟩
  rw [isCocyclic_iff_of_comm]
  constructor
  · rintro ⟨hne, hcyc⟩
    obtain ⟨r, hr⟩ := (IsPGroup.iff_card (p := p) (G := G ⧸ H)).mp (hG.to_quotient H)
    have hr_pos : r ≥ 1 := by
      by_contra hr0
      have hr_eq : r = 0 := by omega
      rw [hr_eq, pow_zero] at hr
      exact hne
        ((QuotientGroup.subsingleton_iff (N := H)).mp (Nat.card_eq_one_iff_unique.mp hr).1)
    exact ⟨r, hr_pos, ⟨mulEquivMultiplicativeZModOfIsCyclic hr⟩⟩
  · rintro ⟨r, hr, ⟨e⟩⟩
    have hcard : Nat.card (G ⧸ H) = p ^ r := by
      rw [Nat.card_congr (e.toEquiv.trans Multiplicative.toAdd), Nat.card_zmod]
    refine ⟨fun htop ↦ ?_, isCyclic_of_surjective e.symm e.symm.surjective⟩
    have h1 : Nat.card (G ⧸ H) = 1 :=
      htop ▸ Nat.card_eq_one_iff_unique.mpr
        ⟨QuotientGroup.subsingleton_quotient_top, inferInstance⟩
    have hgt : 1 < p ^ r := one_lt_pow₀ hp.one_lt (by omega)
    omega

/-- Every cocyclic subgroup $H$ of a finite abelian $p$-group $G$ ($p$ prime) satisfies
$H < \mathrm{cocyclicCover}\;G\;p\;H$. -/
theorem lt_cocyclicCover_of_isCocyclic {G : Type*} [CommGroup G] [Finite G]
    {p : ℕ} (hp : p.Prime) (hG : IsPGroup p G) {H : Subgroup G} (hH : IsCocyclic H) :
    H < cocyclicCover G p H := by
  refine lt_of_le_of_ne (le_cocyclicCover G p H) fun heq ↦ ?_
  obtain ⟨r, hr, ⟨e⟩⟩ := (isCocyclic_iff_quotient_mulEquiv_zmod hp hG H).mp hH
  have : NeZero (p ^ r) := ⟨pow_ne_zero r hp.ne_zero⟩
  let q₀ : G ⧸ H := e.symm (Multiplicative.ofAdd ((p ^ (r - 1) : ℕ) : ZMod (p ^ r)))
  obtain ⟨x, hx⟩ := QuotientGroup.mk'_surjective H q₀
  have hlt : p ^ (r - 1) < p ^ r :=
    Nat.pow_lt_pow_right hp.one_lt (Nat.sub_lt hr Nat.zero_lt_one)
  have hne1 : q₀ ≠ 1 := fun h1 ↦ (Nat.not_dvd_of_pos_of_lt (pow_pos hp.pos _) hlt)
    ((ZMod.natCast_eq_zero_iff _ _).mp
      (by simpa [q₀] using congrArg (Multiplicative.toAdd ∘ e) h1))
  have hxH : x ∉ H := fun hx_mem ↦ hne1 (hx ▸ (QuotientGroup.eq_one_iff x).mpr hx_mem)
  have hxp : x ^ p ∈ H := by
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow]
    change (QuotientGroup.mk' H x) ^ p = 1
    rw [hx]
    have hp_eq : p ^ (r - 1) * p = p ^ r := by rw [← pow_succ, Nat.sub_add_cancel hr]
    apply e.injective
    rw [map_pow, map_one, MulEquiv.apply_symm_apply]
    apply Multiplicative.toAdd.injective
    simp only [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, ← Nat.cast_mul, mul_comm p, hp_eq,
      ZMod.natCast_self, toAdd_one]
  exact hxH (heq ▸ (mem_cocyclicCover_iff G p H x).mpr hxp)

private def cocyclicCoverQuotientHom (G : Type*) [CommGroup G] (p : ℕ) (H : Subgroup G) :
    cocyclicCover G p H →* G ⧸ H :=
  (QuotientGroup.mk' H).comp (cocyclicCover G p H).subtype

private lemma cocyclicCoverQuotientHom_ker (G : Type*) [CommGroup G] (p : ℕ) (H : Subgroup G) :
    (cocyclicCoverQuotientHom G p H).ker = H.subgroupOf (cocyclicCover G p H) := by
  ext y
  simp [cocyclicCoverQuotientHom, QuotientGroup.eq_one_iff]
  rfl

private lemma isCyclic_quotient_cocyclicCover {G : Type*} [CommGroup G]
    (p : ℕ) {H : Subgroup G} (hH : IsCocyclic H) :
    IsCyclic (cocyclicCover G p H ⧸ Subgroup.subgroupOf H (cocyclicCover G p H)) := by
  have hcycG : IsCyclic (G ⧸ H) := hH.isCyclic_quotient
  let f : (cocyclicCover G p H ⧸ Subgroup.subgroupOf H (cocyclicCover G p H)) →* G ⧸ H :=
    QuotientGroup.lift (Subgroup.subgroupOf H (cocyclicCover G p H))
      (cocyclicCoverQuotientHom G p H) fun y hy ↦
        MonoidHom.mem_ker.mp ((cocyclicCoverQuotientHom_ker G p H).symm ▸ hy)
  refine isCyclic_of_injective f ((injective_iff_map_eq_one f).mpr fun q hq ↦ ?_)
  obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective _ q
  rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
  exact (cocyclicCoverQuotientHom_ker G p H) ▸ (MonoidHom.mem_ker.mpr hq)

/-- For a cocyclic subgroup $H$ of a finite abelian $p$-group $G$ ($p$ prime), the quotient
$\mathrm{cocyclicCover}\;G\;p\;H / H$ has cardinality $p$. -/
theorem card_quotient_cocyclicCover_eq {G : Type*} [CommGroup G] [Finite G]
    {p : ℕ} (hp : p.Prime) (hG : IsPGroup p G) {H : Subgroup G} (hH : IsCocyclic H) :
    Nat.card (cocyclicCover G p H ⧸ Subgroup.subgroupOf H (cocyclicCover G p H)) = p := by
  let Q := cocyclicCover G p H ⧸ Subgroup.subgroupOf H (cocyclicCover G p H)
  have hcycQ : IsCyclic Q := isCyclic_quotient_cocyclicCover p hH
  have hdvd : Nat.card Q ∣ p := by
    rw [← IsCyclic.exponent_eq_card]
    refine Monoid.exponent_dvd_of_forall_pow_eq_one fun q ↦ ?_
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective _ q
    rw [← map_pow, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
    exact (mem_cocyclicCover_iff G p H y.1).mp y.2
  have hlt : H < cocyclicCover G p H := lt_cocyclicCover_of_isCocyclic hp hG hH
  have hne1 : Nat.card Q ≠ 1 := fun h1 ↦ by
    have : Subsingleton Q := (Nat.card_eq_one_iff_unique.mp h1).1
    have htop :=
      (QuotientGroup.subsingleton_iff (N := Subgroup.subgroupOf H (cocyclicCover G p H))).mp this
    exact hlt.not_ge fun x hx ↦
      show (⟨x, hx⟩ : cocyclicCover G p H) ∈ Subgroup.subgroupOf H (cocyclicCover G p H) from
        htop ▸ Subgroup.mem_top _
  exact (hp.eq_one_or_self_of_dvd _ hdvd).resolve_left hne1

/-- For a cocyclic subgroup $H$ of a finite abelian $p$-group $G$ ($p$ prime),
$|\mathrm{cocyclicCover}\;G\;p\;H| = p \cdot |H|$. -/
theorem card_cocyclicCover_of_isCocyclic {G : Type*} [CommGroup G] [Finite G]
    {p : ℕ} (hp : p.Prime) (hG : IsPGroup p G) {H : Subgroup G} (hH : IsCocyclic H) :
    Nat.card (cocyclicCover G p H) = p * Nat.card H := by
  have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup
    (Subgroup.subgroupOf H (cocyclicCover G p H))
  have hsub : Nat.card (Subgroup.subgroupOf H (cocyclicCover G p H)) = Nat.card H :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe (le_cocyclicCover G p H)).toEquiv
  rw [card_quotient_cocyclicCover_eq hp hG hH, hsub] at hmul
  exact hmul

/-- For a cocyclic subgroup $H$ of a finite abelian $p$-group $G$ ($p$ prime),
$\mathrm{cocyclicCover}\;G\;p\;H / H \simeq^* \mathrm{Multiplicative}(\mathbb{Z}/p\mathbb{Z})$. -/
theorem quotient_cocyclicCover_mulEquiv_zmod {G : Type*} [CommGroup G] [Finite G]
    {p : ℕ} (hp : p.Prime) (hG : IsPGroup p G) {H : Subgroup G} (hH : IsCocyclic H) :
    Nonempty ((cocyclicCover G p H ⧸ Subgroup.subgroupOf H (cocyclicCover G p H)) ≃*
      Multiplicative (ZMod p)) :=
  have := isCyclic_quotient_cocyclicCover p hH
  ⟨mulEquivMultiplicativeZModOfIsCyclic (card_quotient_cocyclicCover_eq hp hG hH)⟩

/-- Every subgroup $K \le G$ strictly containing a cocyclic subgroup $H$ of a finite abelian
$p$-group $G$ ($p$ prime) contains $\mathrm{cocyclicCover}\;G\;p\;H$. -/
theorem cocyclicCover_le_of_lt {G : Type*} [CommGroup G] [Finite G]
    {p : ℕ} (hp : p.Prime) (hG : IsPGroup p G) {H K : Subgroup G}
    (hH : IsCocyclic H) (hHK : H < K) :
    cocyclicCover G p H ≤ K := by
  have : Fact p.Prime := ⟨hp⟩
  have hcycG : IsCyclic (G ⧸ H) := hH.isCyclic_quotient
  let K' : Subgroup (G ⧸ H) := K.map (QuotientGroup.mk' H)
  have hK'_ne_bot : K' ≠ ⊥ := by
    obtain ⟨k, hkK, hkH⟩ := IsConcreteLE.exists_of_lt hHK
    rw [Subgroup.ne_bot_iff_exists_ne_one]
    exact ⟨⟨QuotientGroup.mk' H k, Subgroup.mem_map_of_mem _ hkK⟩,
      fun h1 ↦ hkH ((QuotientGroup.eq_one_iff k).mp (congrArg Subtype.val h1))⟩
  obtain ⟨m, hm⟩ :=
    (IsPGroup.iff_card (p := p) (G := K')).mp ((hG.to_quotient H).to_subgroup K')
  have hm_pos : 0 < m := by
    by_contra hm0
    have hm_eq : m = 0 := by omega
    rw [hm_eq, pow_zero] at hm
    have : Subsingleton K' := (Nat.card_eq_one_iff_unique.mp hm).1
    exact hK'_ne_bot (Subgroup.eq_bot_of_subsingleton K')
  let _ := Fintype.ofFinite K'
  have hp_dvd : p ∣ Fintype.card K' := by
    rw [← Nat.card_eq_fintype_card, hm]
    exact dvd_pow_self p hm_pos.ne'
  obtain ⟨x, hx_ord⟩ := exists_prime_orderOf_dvd_card p hp_dvd
  let C' : Subgroup (G ⧸ H) := (Subgroup.zpowers x).map K'.subtype
  have hcardC' : Nat.card C' = p := by
    rw [Subgroup.card_map_of_injective K'.subtype_injective, Nat.card_zpowers, hx_ord]
  let Hstar' : Subgroup (G ⧸ H) := (cocyclicCover G p H).map (QuotientGroup.mk' H)
  have hcardHstar' : Nat.card Hstar' = p := by
    let e := QuotientGroup.quotientKerEquivRange (cocyclicCoverQuotientHom G p H)
    have hrange : (cocyclicCoverQuotientHom G p H).range = Hstar' := by
      ext q
      simp [Hstar', cocyclicCoverQuotientHom, MonoidHom.mem_range, Subgroup.mem_map]
    rw [← Nat.card_congr ((QuotientGroup.quotientMulEquivOfEq
      (cocyclicCoverQuotientHom_ker G p H)).symm.trans
      (e.trans (MulEquiv.subgroupCongr hrange))).toEquiv]
    exact card_quotient_cocyclicCover_eq hp hG hH
  have hHstar'_eq : Hstar' = C' := eq_of_card_eq_of_isCyclic (hcardHstar'.trans hcardC'.symm)
  intro g hg
  have hgC' : QuotientGroup.mk' H g ∈ C' := hHstar'_eq ▸ Subgroup.mem_map_of_mem _ hg
  have hgK' : QuotientGroup.mk' H g ∈ K' := Subgroup.map_subtype_le (Subgroup.zpowers x) hgC'
  rcases Subgroup.mem_map.mp hgK' with ⟨k, hk, hkg⟩
  have hgk : g * k⁻¹ ∈ H := (QuotientGroup.eq_one_iff _).mp <| by
    rw [← QuotientGroup.mk'_apply, map_mul, map_inv, hkg, mul_inv_cancel]
  simpa only [inv_mul_cancel_right] using K.mul_mem (hHK.le hgk) hk

/-- If $H < K \le G$ in a finite abelian $p$-group ($p$ prime) with $H$ cocyclic and
$|K| = p \cdot |H|$, then $K = \mathrm{cocyclicCover}\;G\;p\;H$. -/
theorem eq_cocyclicCover_of_lt_of_card_eq {G : Type*} [CommGroup G] [Finite G]
    {p : ℕ} (hp : p.Prime) (hG : IsPGroup p G) {H K : Subgroup G}
    (hH : IsCocyclic H) (hHK : H < K) (hcard : Nat.card K = p * Nat.card H) :
    K = cocyclicCover G p H :=
  (Subgroup.eq_of_le_of_card_ge (cocyclicCover_le_of_lt hp hG hH hHK)
    (by rw [card_cocyclicCover_of_isCocyclic hp hG hH, hcard])).symm

end CyclicAndCocyclicCover

end Papers.arxiv_2201_06366
