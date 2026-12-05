module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefanos Aivazidis, Maria Loukaki, "The
   $\mathcal{X}$-series of a $p$-group and complements of abelian subgroups", arXiv:2212.02217,
   https://arxiv.org/abs/2212.02217, DOI: https://doi.org/10.1007/s00025-023-01927-1. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2212_02217.Defs
public import Papers.arxiv_2212_02217.FrattiniComplements

import Papers.arxiv_2212_02217.XSeriesProperties

/-!
# Complementation via $\mathcal{X}$-Series and Good Series

This module formalizes Corollary 3.3, structural properties of good series, Theorem 3.8 together
with its bounded-exponent sharpening, and the literal-good-series
counterexample separating `IsLiteralGoodBackingSeries` from `IsGoodBackingSeries` from Stefanos
Aivazidis and Maria Loukaki, *The $\mathcal{X}$-series of a $p$-group and complements of abelian
subgroups* (`arXiv:2212.02217v1`, *Results in Mathematics* 78, 161, 2023), in Lean with standard
axioms.

## Main declarations

- **Corollary 3.3 (abelian $\mathcal{X}$-series complementation)**:
  `isPGroup_exists_isComplement'_iff_forall_inf_top_xSeries_eq_of_isMulCommutative`.
- **Good-series structural API**:
  `IsGoodBackingSeries.map_goodSeries_of_injective`, `isPGroup_goodSeries_mono`,
  `isPGroup_goodSeries_le_top_goodSeries`, `IsGoodBackingSeries.map_subtype_top_goodSeries`,
  `IsGoodBackingSeries.inf_goodSeries_eq_of_isLocalComplement`.
- **Theorem 3.8 and bounded-exponent sharpening**:
  `isPGroup_exists_isComplement'_of_goodSeries_eq_le_exponent`,
  `isPGroup_exists_isComplement'_of_goodSeries_eq`.
- **Literal-good-series counterexample on `cutoffOneBackingSeries` and $C_8 \times C_2$**:
  `goodSeries_cutoffOneBackingSeries_one`, `goodSeries_cutoffOneBackingSeries_add_two`,
  `isPGroup_two_multiplicative_zmod_eight_prod_zmod_two`,
  `inf_top_goodSeries_cutoffOneBackingSeries_zpowers_two_one`,
  `not_exists_isComplement'_zpowers_two_one_zmod_eight_prod_zmod_two`,
  `exists_not_isComplement'_of_literalGoodBackingSeries_eq`.

## Source correspondence

Corresponds to `main.tex`:
- Section 3, Corollary 3.3 (lines 964–973):
  `isPGroup_exists_isComplement'_iff_forall_inf_top_xSeries_eq_of_isMulCommutative`.
- Section 3, Definition 3.7 and `\label{Thm:mainw}` (lines 1099–1135): structural good-series
  lemmas, `isPGroup_exists_isComplement'_of_goodSeries_eq_le_exponent`, and
  `isPGroup_exists_isComplement'_of_goodSeries_eq`.
- Section 3, Definition 3.7(iv) literal discrepancy witness (lines 1109–1131):
  `exists_not_isComplement'_of_literalGoodBackingSeries_eq` using `cutoffOneBackingSeries` and
  `A = \langle (2, 1) \rangle \le C_8 \times C_2$.

## Formalization Notes

- As documented in `Papers/arxiv_2212_02217/Defs.lean` and
  `Papers/arxiv_2212_02217/FrattiniComplements.lean`, Definition 3.7(iv) (`main.tex:1110`) literally
  writes $\Omega_1(C) \le \mathcal{B}_1(C)$ rather than the degree-indexed inclusion
  $\Omega_1(C) \le \mathcal{B}_n(C)$ for $|C| = p^n$ ($n \ge 1$). Theorem
  `exists_not_isComplement'_of_literalGoodBackingSeries_eq` proves that `Thm:mainw` fails under
  `IsLiteralGoodBackingSeries` (`cutoffOneBackingSeries` on `Multiplicative (ZMod 8 × ZMod 2)`).
-/

public section

namespace Papers.arxiv_2212_02217

open Subgroup
open scoped IsMulCommutative

/-! ### 1. Corollary 3.3: Abelian Complementation via $\mathcal{X}$-Series -/

section Corollary33

/-- A subgroup `A` of a finite commutative `p`-group `G` (`p` prime) admits a complement in `G`
if and only if `A ⊓ xSeries p i (⊤ : Subgroup G) = xSeries p i A` for all `i : ℕ`. -/
theorem isPGroup_exists_isComplement'_iff_forall_inf_top_xSeries_eq_of_isMulCommutative
    {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [IsMulCommutative G] [Finite G]
    (hG : IsPGroup p G) (A : Subgroup G) :
    (∃ K : Subgroup G, A.IsComplement' K) ↔
      ∀ i : ℕ, A ⊓ xSeries p i (⊤ : Subgroup G) = xSeries p i A := by
  refine (isPGroup_exists_isComplement'_iff_forall_agemo_eq hG).trans ?_
  refine forall_congr' fun i ↦ ?_
  rw [← isPGroup_xSeries_eq_agemo_of_isMulCommutative (hG.to_subgroup A) i,
    ← isPGroup_top_xSeries_eq_top_agemo_of_isMulCommutative hG i, eq_comm]

end Corollary33

/-! ### 2. Good-Series Structural Lemmas -/

section GoodSeriesProperties

private lemma IsGoodBackingSeries.map_backing_of_mulEquiv.{u} {p : ℕ}
    {B : ∀ (K : Type u) [Group K], ℕ → Subgroup K} (hB : IsGoodBackingSeries.{u} p B)
    {K₁ K₂ : Type u} [Group K₁] [Group K₂] [Finite K₁] [Finite K₂]
    (hK₁ : IsPGroup p K₁) (hK₂ : IsPGroup p K₂) (e : K₁ ≃* K₂) {i : ℕ} (hi : 1 ≤ i) :
    (B K₁ i).map e.toMonoidHom = B K₂ i := by
  refine le_antisymm
    (((isGoodBackingSeries_def p B).mp hB).2.1 hK₁ hK₂ e.toMonoidHom e.injective i hi) ?_
  have hback := map_mono (f := e.toMonoidHom)
    (((isGoodBackingSeries_def p B).mp hB).2.1 hK₂ hK₁ e.symm.toMonoidHom e.symm.injective i hi)
  have he : e.toMonoidHom.comp e.symm.toMonoidHom = MonoidHom.id K₂ := by ext x; simp
  rwa [map_map, he, map_id] at hback

/-- Injective group homomorphisms commute with `goodSeries` on finite `p`-subgroups at `1 ≤ i`. -/
theorem IsGoodBackingSeries.map_goodSeries_of_injective.{u} {p : ℕ}
    {B : ∀ (K : Type u) [Group K], ℕ → Subgroup K} (hB : IsGoodBackingSeries.{u} p B)
    {G₁ G₂ : Type u} [Group G₁] [Group G₂] {H : Subgroup G₁} [Finite H] (hH : IsPGroup p H)
    {f : G₁ →* G₂} (hf : Function.Injective f) {i : ℕ} (hi : 1 ≤ i) :
    (goodSeries p B i H).map f = goodSeries p B i (H.map f) := by
  have : Finite ↥(H.map f) := Finite.of_equiv ↥H (H.equivMapOfInjective f hf).toEquiv
  have hHf : IsPGroup p ↥(H.map f) := hH.map f
  let e : ↥H ≃* ↥(H.map f) := H.equivMapOfInjective f hf
  have hcomp : f.comp H.subtype = (H.map f).subtype.comp e.toMonoidHom := by ext; rfl
  rw [goodSeries_def, Subgroup.map_inf _ _ f hf, map_xSeries_of_injective H hf, map_map, hcomp,
    ← map_map, hB.map_backing_of_mulEquiv hH hHf e hi, ← goodSeries_def]

/-- **Subgroup monotonicity of good series**: if `M ≤ H` are subgroups of `G` and `H` is a finite
`p`-group (`p` prime), then `goodSeries p B i M ≤ goodSeries p B i H` for every `1 ≤ i`. -/
theorem isPGroup_goodSeries_mono.{u} {p : ℕ} [Fact p.Prime]
    {B : ∀ (K : Type u) [Group K], ℕ → Subgroup K} (hB : IsGoodBackingSeries.{u} p B)
    {G : Type u} [Group G] {M H : Subgroup G} [Finite H] (hH : IsPGroup p H) (hMH : M ≤ H)
    {i : ℕ} (hi : 1 ≤ i) :
    goodSeries p B i M ≤ goodSeries p B i H := by
  have : Finite M := Finite.Set.subset H hMH
  have hM : IsPGroup p M := hH.to_le hMH
  have hB_le : (B ↥M i).map M.subtype ≤ (B ↥H i).map H.subtype := by
    have hcomp : H.subtype.comp (Subgroup.inclusion hMH) = M.subtype := by ext; rfl
    rw [← hcomp, ← map_map]
    exact map_mono (((isGoodBackingSeries_def p B).mp hB).2.1 hM hH (Subgroup.inclusion hMH)
      (Subgroup.inclusion_injective hMH) i hi)
  rw [goodSeries_def, goodSeries_def]
  exact inf_le_inf (isPGroup_xSeries_mono hH hMH i) hB_le

/-- In a finite `p`-group `G` (`p` prime), `goodSeries p B i M ≤ goodSeries p B i (⊤ : Subgroup G)`
for all `M : Subgroup G` and `1 ≤ i`. -/
theorem isPGroup_goodSeries_le_top_goodSeries.{u} {p : ℕ} [Fact p.Prime]
    {B : ∀ (K : Type u) [Group K], ℕ → Subgroup K} (hB : IsGoodBackingSeries.{u} p B)
    {G : Type u} [Group G] [Finite G] (hG : IsPGroup p G) (M : Subgroup G) {i : ℕ}
    (hi : 1 ≤ i) :
    goodSeries p B i M ≤ goodSeries p B i (⊤ : Subgroup G) :=
  isPGroup_goodSeries_mono hB (hG.to_subgroup ⊤) le_top hi

/-- Mapping `(⊤ : Subgroup ↥H).goodSeries p B i` along `H.subtype` yields `H.goodSeries p B i`
for every finite `p`-subgroup `H` and `1 ≤ i`. -/
theorem IsGoodBackingSeries.map_subtype_top_goodSeries.{u} {p : ℕ}
    {B : ∀ (K : Type u) [Group K], ℕ → Subgroup K} (hB : IsGoodBackingSeries.{u} p B)
    {G : Type u} [Group G] {H : Subgroup G} [Finite H] (hH : IsPGroup p H) {i : ℕ}
    (hi : 1 ≤ i) :
    (goodSeries p B i (⊤ : Subgroup ↥H)).map H.subtype = goodSeries p B i H := by
  have htop : (⊤ : Subgroup ↥H).map H.subtype = H := by
    rw [← MonoidHom.range_eq_map, H.range_subtype]
  simpa only [htop] using
    hB.map_goodSeries_of_injective (hH.to_subgroup (⊤ : Subgroup ↥H)) H.subtype_injective hi

/-- **Complemented normal subgroup restriction for good series**: if `C` and `D` are normal local
complements in a finite `p`-subgroup `A ≤ G` (`p` prime), then `D ⊓ goodSeries p B i A =
goodSeries p B i D` for every `1 ≤ i`. -/
theorem IsGoodBackingSeries.inf_goodSeries_eq_of_isLocalComplement.{u} {p : ℕ} [Fact p.Prime]
    {B : ∀ (K : Type u) [Group K], ℕ → Subgroup K} (hB : IsGoodBackingSeries.{u} p B)
    {G : Type u} [Group G] {A : Subgroup G} [Finite A] (hA : IsPGroup p A)
    {C D : Subgroup G} [(C.subgroupOf A).Normal] [(D.subgroupOf A).Normal]
    (hCD : C.IsLocalComplement D A) {i : ℕ} (hi : 1 ≤ i) :
    D ⊓ goodSeries p B i A = goodSeries p B i D := by
  let C' : Subgroup ↥A := C.subgroupOf A
  let D' : Subgroup ↥A := D.subgroupOf A
  have hCD' : C'.IsComplement' D' := hCD.isComplement'_subgroupOf
  have : Finite ↥C' := Finite.Set.subset (⊤ : Subgroup ↥A) le_top
  have : Finite ↥D' := Finite.Set.subset (⊤ : Subgroup ↥A) le_top
  have hC' : IsPGroup p ↥C' := hA.to_subgroup C'
  have hD' : IsPGroup p ↥D' := hA.to_subgroup D'
  let e : ↥C' × ↥D' ≃* ↥A := isComplement'_prodMulEquiv hCD'
  have hprod : IsPGroup p (↥C' × ↥D') := by
    intro ⟨c, d⟩
    obtain ⟨a, ha⟩ := hC' c
    obtain ⟨b, hb⟩ := hD' d
    refine ⟨max a b, Prod.ext ?_ ?_⟩
    · change c ^ p ^ max a b = 1
      rw [← Nat.add_sub_of_le (le_max_left a b), pow_add, pow_mul, ha, one_pow]
    · change d ^ p ^ max a b = 1
      rw [← Nat.add_sub_of_le (le_max_right a b), pow_add, pow_mul, hb, one_pow]
  have hB_prod : B (↥C' × ↥D') i = (B ↥C' i).prod (B ↥D' i) :=
    ((isGoodBackingSeries_def p B).mp hB).2.2.1 ↥C' ↥D' hC' hD' i hi
  have hB_A : ((B ↥C' i).prod (B ↥D' i)).map e.toMonoidHom = B ↥A i := by
    rw [← hB_prod]; exact hB.map_backing_of_mulEquiv hprod hA e hi
  have hinf_B : D' ⊓ B ↥A i = (B ↥D' i).map D'.subtype := by
    rw [← hB_A]
    refine le_antisymm ?_ ?_
    · rintro x ⟨hxD, hxmap⟩
      obtain ⟨⟨c, d⟩, ⟨hc, hd⟩, hcd⟩ := mem_map.mp hxmap
      rw [MulEquiv.coe_toMonoidHom, isComplement'_prodMulEquiv_apply] at hcd
      have hcD : (c : ↥A) ∈ D' := by
        have hce : (c : ↥A) = x * (d : ↥A)⁻¹ := by rw [← hcd, mul_inv_cancel_right]
        exact hce ▸ D'.mul_mem hxD (D'.inv_mem d.2)
      have hc1 : c = 1 := Subtype.ext (mem_bot.mp ((disjoint_iff.mp hCD'.disjoint) ▸ ⟨c.2, hcD⟩))
      have hxd : x = d := by rw [← hcd, hc1, OneMemClass.coe_one, one_mul]
      exact hxd ▸ mem_map_of_mem D'.subtype hd
    · rintro x ⟨d, hd, rfl⟩
      refine ⟨d.2, ?_⟩
      exact ⟨(1, d), ⟨(B ↥C' i).one_mem, hd⟩, by
        rw [MulEquiv.coe_toMonoidHom, isComplement'_prodMulEquiv_apply, OneMemClass.coe_one,
          one_mul]; rfl⟩
  have htop_A : D' ⊓ goodSeries p B i (⊤ : Subgroup ↥A) = goodSeries p B i D' := by
    rw [hB.top_goodSeries_eq hA hi, goodSeries_def,
      show D' ⊓ (xSeries p i (⊤ : Subgroup ↥A) ⊓ B ↥A i) =
        (D' ⊓ xSeries p i (⊤ : Subgroup ↥A)) ⊓ (D' ⊓ B ↥A i) by ac_rfl,
      isPGroup_inf_top_xSeries_eq_of_isComplement' hA hCD' i, hinf_B]
  have hmap := congrArg (Subgroup.map A.subtype) htop_A
  rw [Subgroup.map_inf _ _ A.subtype A.subtype_injective, map_subgroupOf_eq_of_le hCD.right_le,
    hB.map_subtype_top_goodSeries hA hi,
    hB.map_goodSeries_of_injective hD' A.subtype_injective hi,
    map_subgroupOf_eq_of_le hCD.right_le] at hmap
  exact hmap

end GoodSeriesProperties

/-! ### 3. Theorem 3.8 and Bounded-Exponent Sharpening -/

section TheoremMainW

private lemma ohm_one_le_of_ne_bot_of_isCyclic {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    {C K : Subgroup G} [IsCyclic C] [Finite C] (hC : IsPGroup p C) (hKC : K ≤ C) (hK : K ≠ ⊥) :
    C.ohm p 1 ≤ K := by
  have hp : p.Prime := Fact.out
  have : Finite K := Finite.Set.subset C hKC
  have _ : CommGroup ↥C := IsCyclic.commGroup
  have hK_pos : 1 < Nat.card K := by
    by_contra! hle
    have : Subsingleton K := Finite.card_le_one_iff_subsingleton.mp hle
    exact hK (eq_bot_iff.mpr fun x hx ↦ mem_bot.mpr (congrArg Subtype.val
      (Subsingleton.elim (⟨x, hx⟩ : K) 1)))
  obtain ⟨r, hr⟩ := (hC.to_le hKC).exists_card_eq
  have hr_pos : 1 ≤ r := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, pow_zero] at hr; omega
  have hp_dvd : p ∣ Nat.card K := hr ▸ dvd_pow_self p (Nat.ne_of_gt hr_pos)
  obtain ⟨k, hk_ord⟩ := exists_prime_orderOf_dvd_card' (G := K) p hp_dvd
  have hk_mem : (k : G) ∈ K := k.2
  have hk_ordG : orderOf (k : G) = p := by rw [← hk_ord, Subgroup.orderOf_coe]
  have hsub_le : (⊤ : Subgroup ↥C).ohm p 1 ≤ K.subgroupOf C := by
    refine ohm_le_iff.mpr fun ⟨x, hxC⟩ _ hxpow ↦ ?_
    rw [pow_one] at hxpow
    rcases eq_or_ne x 1 with rfl | hx1
    · exact K.one_mem
    · have hx_ord : orderOf (⟨x, hxC⟩ : ↥C) = p :=
        orderOf_eq_prime hxpow (fun h1 ↦ hx1 (congrArg Subtype.val h1))
      have hsub : zpowers (⟨x, hxC⟩ : ↥C) = zpowers (⟨k.1, hKC hk_mem⟩ : ↥C) :=
        IsCyclic.subgroup_eq_iff_card_eq.mpr <| by
          rw [Nat.card_zpowers, Nat.card_zpowers, hx_ord,
            show orderOf (⟨k.1, hKC hk_mem⟩ : ↥C) = p by
              rw [← @Subgroup.orderOf_coe _ _ C ⟨k.1, hKC hk_mem⟩, hk_ordG]]
      have hmem : (⟨x, hxC⟩ : ↥C) ∈ zpowers (⟨k.1, hKC hk_mem⟩ : ↥C) := hsub ▸ mem_zpowers _
      obtain ⟨m, hm⟩ := mem_zpowers_iff.mp hmem
      have hm_val : (k : G) ^ m = x := by
        simpa using congrArg Subtype.val hm
      exact hm_val ▸ K.zpow_mem hk_mem m
  have hmap := map_mono (f := C.subtype) hsub_le
  rwa [map_ohm_of_injective C.subtype_injective, ← MonoidHom.range_eq_map, C.range_subtype,
    map_subgroupOf_eq_of_le hKC] at hmap

private lemma exists_isComplement'_of_isCyclic_inf_goodSeries_eq_bot.{u} {p : ℕ} [Fact p.Prime]
    {B : ∀ (K : Type u) [Group K], ℕ → Subgroup K} (hB : IsGoodBackingSeries.{u} p B)
    {G : Type u} [Group G] [Finite G] (hG : IsPGroup p G) {C : Subgroup G} [IsCyclic C]
    {r : ℕ} (hr : 1 ≤ r) (hC : Nat.card ↥C = p ^ r)
    (hinf : C ⊓ goodSeries p B r (⊤ : Subgroup G) = ⊥) :
    ∃ H : Subgroup G, C.IsComplement' H := by
  have hp : p.Prime := Fact.out
  have hCp : IsPGroup p ↥C := hG.to_subgroup C
  refine (isPGroup_exists_isComplement'_iff_inf_top_xSeries_eq_bot_of_isCyclic hG hC).mpr ?_
  by_contra hne
  have hohm_le_X : C.ohm p 1 ≤ xSeries p r (⊤ : Subgroup G) :=
    (ohm_one_le_of_ne_bot_of_isCyclic hCp inf_le_left hne).trans inf_le_right
  have hohm_le_B : C.ohm p 1 ≤ B G r := by
    have h4 := ((isGoodBackingSeries_def p B).mp hB).2.2.2 ↥C r hCp inferInstance hr hC
    have h2 := ((isGoodBackingSeries_def p B).mp hB).2.1 hCp hG C.subtype C.subtype_injective r hr
    have hmap_ohm : ((⊤ : Subgroup ↥C).ohm p 1).map C.subtype = C.ohm p 1 := by
      rw [map_ohm_of_injective C.subtype_injective, ← MonoidHom.range_eq_map, C.range_subtype]
    exact hmap_ohm ▸ (map_mono h4).trans h2
  have hohm_bot : C.ohm p 1 = ⊥ := by
    refine le_bot_iff.mp ?_
    rw [← hinf, hB.top_goodSeries_eq hG hr]
    exact le_inf ohm_le_self (le_inf hohm_le_X hohm_le_B)
  have hp_dvd : p ∣ Nat.card ↥C := hC ▸ dvd_pow_self p (Nat.ne_of_gt hr)
  obtain ⟨c, hc⟩ := exists_prime_orderOf_dvd_card' (G := C) p hp_dvd
  have hpow : (c : G) ^ (p ^ 1) = 1 := by
    rw [pow_one, ← SubmonoidClass.coe_pow, ← hc, pow_orderOf_eq_one, OneMemClass.coe_one]
  have hc1 : c = 1 := Subtype.ext (mem_bot.mp (hohm_bot ▸ mem_ohm_of_pow_eq_one c.2 hpow))
  rw [hc1, orderOf_one] at hc
  exact hp.ne_one hc.symm

private lemma isPGroup_exists_isComplement'_of_goodSeries_eq_le_exponent_aux.{u} {p : ℕ}
    [Fact p.Prime] {B : ∀ (K : Type u) [Group K], ℕ → Subgroup K}
    (hB : IsGoodBackingSeries.{u} p B) :
    ∀ (n : ℕ) (G : Type u) [Group G] [Finite G], IsPGroup p G →
      ∀ (A : Subgroup G) [IsMulCommutative ↥A], Nat.card ↥A = n →
      (∀ i : ℕ, 1 ≤ i → p ^ i ≤ Monoid.exponent ↥A →
        A ⊓ goodSeries p B i (⊤ : Subgroup G) = goodSeries p B i A) →
      ∃ H : Subgroup G, A.IsComplement' H := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro G _ _ hG A _ hn hA
    have hp : p.Prime := Fact.out
    rcases eq_or_ne A ⊥ with rfl | hAne
    · exact ⟨⊤, isComplement'_bot_top⟩
    · have hAp : IsPGroup p ↥A := hG.to_subgroup A
      obtain ⟨r, hr_exp⟩ := isPGroup_iff_exponent_eq_pow.mp hAp
      have hr_pos : 1 ≤ r := Nat.pos_of_ne_zero fun h0 ↦ by
        rw [h0, pow_zero] at hr_exp
        refine hAne (eq_bot_iff.mpr fun x hx ↦ mem_bot.mpr ?_)
        have h1 : (⟨x, hx⟩ : ↥A) ^ Monoid.exponent ↥A = 1 := Monoid.pow_exponent_eq_one _
        rw [hr_exp, pow_one] at h1
        exact congrArg Subtype.val h1
      have hexp_exists : Monoid.ExponentExists ↥A :=
        ⟨p ^ r, pow_pos hp.pos r, fun x ↦ by rw [← hr_exp]; exact Monoid.pow_exponent_eq_one x⟩
      obtain ⟨c, hc_ord⟩ := Monoid.exists_orderOf_eq_exponent hexp_exists
      let C : Subgroup G := zpowers (c : G)
      have hCA : C ≤ A := zpowers_le.mpr c.2
      have hC_card : Nat.card ↥C = p ^ r := by
        rw [Nat.card_zpowers, Subgroup.orderOf_coe, hc_ord, hr_exp]
      have hgood_bot : goodSeries p B r A = ⊥ := by
        refine le_bot_iff.mp ((goodSeries_le_xSeries A).trans ?_)
        rw [isPGroup_xSeries_eq_agemo_of_isMulCommutative hAp r]
        refine agemo_le_iff.mpr fun x hx ↦ mem_bot.mpr ?_
        have h1 : (⟨x, hx⟩ : ↥A) ^ Monoid.exponent ↥A = 1 := Monoid.pow_exponent_eq_one _
        rw [hr_exp] at h1
        exact congrArg Subtype.val h1
      have hC_inf : C ⊓ goodSeries p B r (⊤ : Subgroup G) = ⊥ := by
        refine le_bot_iff.mp ((inf_le_inf_right _ hCA).trans_eq ?_)
        rw [hA r hr_pos (hr_exp ▸ le_rfl), hgood_bot]
      obtain ⟨H, hCH⟩ :=
        exists_isComplement'_of_isCyclic_inf_goodSeries_eq_bot hB hG hr_pos hC_card hC_inf
      let D : Subgroup G := A ⊓ H
      have hCD : C.IsLocalComplement D A := by
        simpa only [D, inf_comm A H] using hCH.isLocalComplement_inf hCA
      have _ : (C.subgroupOf A).Normal := Subgroup.normal_of_isMulCommutative (C.subgroupOf A)
      have _ : (D.subgroupOf A).Normal := Subgroup.normal_of_isMulCommutative (D.subgroupOf A)
      let D' : Subgroup ↥H := D.subgroupOf H
      have hD_map : D'.map H.subtype = D := map_subgroupOf_eq_of_le inf_le_right
      have hD_card : Nat.card ↥D' = Nat.card ↥D := by
        rw [← hD_map, card_map_of_injective H.subtype_injective]
      have hCD_card : Nat.card ↥C * Nat.card ↥D = n := hn ▸ hCD.card_mul_card
      have hlt : Nat.card ↥D' < n := by
        have hC_gt : 1 < Nat.card ↥C := by
          rw [hC_card]; exact Nat.one_lt_pow (Nat.ne_of_gt hr_pos) hp.one_lt
        have hD_pos : 0 < Nat.card ↥D := Nat.card_pos
        nlinarith
      have hH : IsPGroup p ↥H := hG.to_subgroup H
      let f : ↥D' →* ↥A := (Subgroup.inclusion (inf_le_left : D ≤ A)).comp
        (D.subgroupOfEquivOfLe inf_le_right).toMonoidHom
      have hf_inj : Function.Injective f :=
        (Subgroup.inclusion_injective (inf_le_left : D ≤ A)).comp
          (D.subgroupOfEquivOfLe inf_le_right).injective
      have _ : IsMulCommutative ↥D' :=
        ⟨⟨fun x y ↦ hf_inj (by rw [map_mul, map_mul, mul_comm'])⟩⟩
      have hD'_eq : ∀ i : ℕ, 1 ≤ i → p ^ i ≤ Monoid.exponent ↥D' →
          D' ⊓ goodSeries p B i (⊤ : Subgroup ↥H) = goodSeries p B i D' := by
        intro i hi hpow
        have hdvd_D : Monoid.exponent ↥D' ∣ Monoid.exponent ↥A :=
          Monoid.exponent_dvd_of_monoidHom f hf_inj
        have hpow_A : p ^ i ≤ Monoid.exponent ↥A :=
          hpow.trans (Nat.le_of_dvd (hr_exp ▸ pow_pos hp.pos r) hdvd_D)
        have hD_inf_H : D ⊓ goodSeries p B i H = goodSeries p B i D := by
          refine le_antisymm ?_ (le_inf (goodSeries_le_self D)
            (isPGroup_goodSeries_mono hB hH inf_le_right hi))
          calc D ⊓ goodSeries p B i H
              ≤ D ⊓ goodSeries p B i (⊤ : Subgroup G) :=
                inf_le_inf_left D (isPGroup_goodSeries_le_top_goodSeries hB hG H hi)
            _ = D ⊓ (A ⊓ goodSeries p B i (⊤ : Subgroup G)) := by
                rw [← inf_assoc, inf_eq_left.mpr (inf_le_left : D ≤ A)]
            _ = D ⊓ goodSeries p B i A := by rw [hA i hi hpow_A]
            _ = goodSeries p B i D := hB.inf_goodSeries_eq_of_isLocalComplement hAp hCD hi
        have hmap_eq : (D' ⊓ goodSeries p B i (⊤ : Subgroup ↥H)).map H.subtype =
            (goodSeries p B i D').map H.subtype := by
          rw [Subgroup.map_inf _ _ H.subtype H.subtype_injective, hD_map,
            hB.map_subtype_top_goodSeries hH hi, hD_inf_H,
            hB.map_goodSeries_of_injective (hH.to_subgroup D') H.subtype_injective hi, hD_map]
        exact Subgroup.map_injective H.subtype_injective hmap_eq
      obtain ⟨K', hD'K'⟩ := ih (Nat.card ↥D') hlt ↥H hH D' rfl hD'_eq
      let K : Subgroup G := K'.map H.subtype
      have hKH : K ≤ H := map_subtype_le K'
      have hAK_inf : A ⊓ K = ⊥ := by
        have hDK : D ⊓ K = ⊥ := by
          rw [← hD_map, ← Subgroup.map_inf _ _ H.subtype H.subtype_injective,
            disjoint_iff.mp hD'K'.disjoint, Subgroup.map_bot]
        rw [← inf_eq_right.mpr hKH, ← inf_assoc, hDK]
      have hAK_card : Nat.card ↥A * Nat.card ↥K = Nat.card G := by
        have hK_card : Nat.card ↥K = Nat.card ↥K' := card_map_of_injective H.subtype_injective
        calc Nat.card ↥A * Nat.card ↥K
            = (Nat.card ↥C * Nat.card ↥D) * Nat.card ↥K' := by
              rw [hCD.card_mul_card, hK_card]
          _ = Nat.card ↥C * (Nat.card ↥D' * Nat.card ↥K') := by rw [hD_card, mul_assoc]
          _ = Nat.card ↥C * Nat.card ↥H := by rw [hD'K'.card_mul_card]
          _ = Nat.card G := hCH.card_mul_card
      exact ⟨K, isComplement'_iff_card_mul_and_disjoint.mpr ⟨hAK_card, disjoint_iff.mpr hAK_inf⟩⟩

/-- **Good-series abelian complementation theorem (bounded-exponent form)**: if `B` is an
`IsGoodBackingSeries` for prime `p` and `A` is an abelian subgroup of a finite `p`-group `G`
satisfying `A ⊓ goodSeries p B i (⊤ : Subgroup G) = goodSeries p B i A` for all `1 ≤ i` with
`p ^ i ≤ Monoid.exponent ↥A`, then `A` admits a complement in `G`. -/
theorem isPGroup_exists_isComplement'_of_goodSeries_eq_le_exponent.{u} {p : ℕ} [Fact p.Prime]
    {B : ∀ (K : Type u) [Group K], ℕ → Subgroup K} (hB : IsGoodBackingSeries.{u} p B)
    {G : Type u} [Group G] [Finite G] (hG : IsPGroup p G) {A : Subgroup G} [IsMulCommutative ↥A]
    (hA : ∀ i : ℕ, 1 ≤ i → p ^ i ≤ Monoid.exponent ↥A →
      A ⊓ goodSeries p B i (⊤ : Subgroup G) = goodSeries p B i A) :
    ∃ H : Subgroup G, A.IsComplement' H :=
  isPGroup_exists_isComplement'_of_goodSeries_eq_le_exponent_aux hB (Nat.card ↥A) G hG A rfl hA

/-- **Good-series abelian complementation theorem**: if `B` is an `IsGoodBackingSeries` for prime
`p` and `A` is an abelian subgroup of a finite `p`-group `G` satisfying
`A ⊓ goodSeries p B i (⊤ : Subgroup G) = goodSeries p B i A` for all `i ≥ 1`, then `A` admits a
complement in `G`. -/
theorem isPGroup_exists_isComplement'_of_goodSeries_eq.{u} {p : ℕ} [Fact p.Prime]
    {B : ∀ (K : Type u) [Group K], ℕ → Subgroup K} (hB : IsGoodBackingSeries.{u} p B)
    {G : Type u} [Group G] [Finite G] (hG : IsPGroup p G) {A : Subgroup G} [IsMulCommutative ↥A]
    (hA : ∀ i : ℕ, 1 ≤ i → A ⊓ goodSeries p B i (⊤ : Subgroup G) = goodSeries p B i A) :
    ∃ H : Subgroup G, A.IsComplement' H :=
  isPGroup_exists_isComplement'_of_goodSeries_eq_le_exponent hB hG fun i hi _ ↦ hA i hi

end TheoremMainW

/-! ### 4. Literal-Good-Series Counterexample -/

section LiteralCounterexample

/-- At `i = 1`, `goodSeries p cutoffOneBackingSeries 1 H = xSeries p 1 H`. -/
@[simp]
theorem goodSeries_cutoffOneBackingSeries_one.{u} {p : ℕ} {G : Type u} [Group G]
    (H : Subgroup G) :
    goodSeries p cutoffOneBackingSeries 1 H = xSeries p 1 H := by
  rw [goodSeries_def, cutoffOneBackingSeries_one, Subgroup.map_top, H.range_subtype,
    inf_eq_left.mpr (xSeries_le_self H)]

/-- For `i ≥ 2` (`k + 2`), `goodSeries p cutoffOneBackingSeries (k + 2) H = ⊥`. -/
@[simp]
theorem goodSeries_cutoffOneBackingSeries_add_two.{u} {p : ℕ} {G : Type u} [Group G]
    (H : Subgroup G) (k : ℕ) :
    goodSeries p cutoffOneBackingSeries (k + 2) H = ⊥ := by
  rw [goodSeries_def, cutoffOneBackingSeries_add_two, Subgroup.map_bot, inf_bot_eq]

/-- `Multiplicative (ZMod 8 × ZMod 2)` is a finite `2`-group of order `16`. -/
theorem isPGroup_two_multiplicative_zmod_eight_prod_zmod_two :
    IsPGroup 2 (Multiplicative (ZMod 8 × ZMod 2)) :=
  IsPGroup.of_card (n := 4)
    (by rw [Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_zmod, Nat.card_zmod]
        norm_num)

/-- In `G = Multiplicative (ZMod 8 × ZMod 2)`, `A = zpowers (ofAdd (2, 1))` satisfies
`A ⊓ goodSeries 2 cutoffOneBackingSeries i (⊤ : Subgroup G) =
goodSeries 2 cutoffOneBackingSeries i A` for every `i ≥ 1`. -/
theorem inf_top_goodSeries_cutoffOneBackingSeries_zpowers_two_one :
    let G := Multiplicative (ZMod 8 × ZMod 2)
    let A := zpowers (Multiplicative.ofAdd ((2 : ZMod 8), (1 : ZMod 2)))
    ∀ i : ℕ, 1 ≤ i →
      A ⊓ goodSeries 2 cutoffOneBackingSeries i (⊤ : Subgroup G) =
        goodSeries 2 cutoffOneBackingSeries i A := by
  intro G A i hi
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hG : IsPGroup 2 G := isPGroup_two_multiplicative_zmod_eight_prod_zmod_two
  rcases i with _ | _ | k
  · omega
  · rw [goodSeries_cutoffOneBackingSeries_one, goodSeries_cutoffOneBackingSeries_one,
      isPGroup_top_xSeries_eq_top_agemo_of_isMulCommutative hG 1,
      isPGroup_xSeries_eq_agemo_of_isMulCommutative (hG.to_subgroup A) 1]
    refine le_antisymm ?_ (le_inf agemo_le_self (agemo_mono le_top))
    rintro x ⟨hxA, hxG⟩
    obtain ⟨y, hy⟩ := mem_top_agemo_iff_exists_pow.mp hxG
    obtain ⟨m, rfl⟩ := mem_zpowers_iff.mp hxA
    rw [pow_one] at hy
    have hy_eq : (y ^ 2).toAdd = m • ((2 : ZMod 8), (1 : ZMod 2)) := by
      rw [hy, toAdd_zpow, toAdd_ofAdd]
    have hm_even : (m : ZMod 2) = 0 := by
      have hsnd := congrArg Prod.snd hy_eq
      rw [toAdd_pow, Prod.smul_snd, Prod.smul_snd, zsmul_one, nsmul_eq_mul,
        ZMod.natCast_self, zero_mul] at hsnd
      exact hsnd.symm
    obtain ⟨q, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd m 2).mp hm_even
    have ha_mem : Multiplicative.ofAdd ((2 : ZMod 8), (1 : ZMod 2)) ^ q ∈ A :=
      zpow_mem (mem_zpowers _) q
    refine mem_agemo_iff_exists_pow.mpr ⟨_, ha_mem, ?_⟩
    rw [pow_one, ← zpow_natCast, ← zpow_mul, mul_comm q _, Nat.cast_ofNat]
  · rw [goodSeries_cutoffOneBackingSeries_add_two, goodSeries_cutoffOneBackingSeries_add_two,
      inf_bot_eq]

/-- In `G = Multiplicative (ZMod 8 × ZMod 2)`, `A = zpowers (ofAdd (2, 1))` has no complement. -/
theorem not_exists_isComplement'_zpowers_two_one_zmod_eight_prod_zmod_two :
    ¬ ∃ H : Subgroup (Multiplicative (ZMod 8 × ZMod 2)),
      (zpowers (Multiplicative.ofAdd ((2 : ZMod 8), (1 : ZMod 2)))).IsComplement' H := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let G := Multiplicative (ZMod 8 × ZMod 2)
  let A : Subgroup G := zpowers (Multiplicative.ofAdd ((2 : ZMod 8), (1 : ZMod 2)))
  have hG : IsPGroup 2 G := isPGroup_two_multiplicative_zmod_eight_prod_zmod_two
  intro hex
  have h2 := (isPGroup_exists_isComplement'_iff_forall_agemo_eq hG).mp hex 2
  have h40_memA : Multiplicative.ofAdd ((4 : ZMod 8), (0 : ZMod 2)) ∈ A := by
    refine ⟨(2 : ℤ), Multiplicative.toAdd.injective ?_⟩
    rw [toAdd_zpow, toAdd_ofAdd, toAdd_ofAdd, Prod.ext_iff]
    simp only [zsmul_eq_mul, Int.cast_ofNat, Prod.fst_mul, Prod.snd_mul]
    exact ⟨rfl, rfl⟩
  have h40_memG : Multiplicative.ofAdd ((4 : ZMod 8), (0 : ZMod 2)) ∈
      (⊤ : Subgroup G).agemo 2 2 := by
    refine mem_top_agemo_iff_exists_pow.mpr
      ⟨Multiplicative.ofAdd ((1 : ZMod 8), (0 : ZMod 2)), Multiplicative.toAdd.injective ?_⟩
    rw [toAdd_pow, toAdd_ofAdd, toAdd_ofAdd, Prod.ext_iff]
    simp only [nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, Prod.fst_mul, Prod.snd_mul]
    exact ⟨rfl, rfl⟩
  have h40_agemo : Multiplicative.ofAdd ((4 : ZMod 8), (0 : ZMod 2)) ∈ A.agemo 2 2 :=
    h2 ▸ ⟨h40_memA, h40_memG⟩
  have hpow4 : Multiplicative.ofAdd ((2 : ZMod 8), (1 : ZMod 2)) ^ (2 ^ 2) = 1 :=
    Multiplicative.toAdd.injective <| by
      rw [toAdd_pow, toAdd_ofAdd, toAdd_one, show (2 ^ 2 : ℕ) = 4 from rfl, Prod.ext_iff]
      simp only [nsmul_eq_mul, Nat.cast_ofNat, Prod.fst_mul, Prod.snd_mul,
        Prod.fst_zero, Prod.snd_zero]
      exact ⟨rfl, rfl⟩
  have hbot : A.agemo 2 2 = ⊥ := le_bot_iff.mp <| agemo_le_iff.mpr fun a ha ↦ by
    obtain ⟨m, rfl⟩ := mem_zpowers_iff.mp ha
    rw [mem_bot, ← zpow_natCast, ← zpow_mul, mul_comm m _, zpow_mul, zpow_natCast, hpow4, one_zpow]
  rw [hbot, mem_bot] at h40_agemo
  have h40_ne : (4 : ZMod 8) ≠ 0 := by decide
  exact h40_ne (congrArg (fun g ↦ (Multiplicative.toAdd g).1) h40_agemo)

/-- **Counterexample to good-series complementation under `IsLiteralGoodBackingSeries`**:
`cutoffOneBackingSeries` satisfies `IsLiteralGoodBackingSeries.{0} 2 cutoffOneBackingSeries`,
`G = Multiplicative (ZMod 8 × ZMod 2)` is a finite `2`-group, `A = \langle (2, 1) \rangle` is
abelian and satisfies `A ⊓ goodSeries 2 cutoffOneBackingSeries i (⊤ : Subgroup G) =
goodSeries 2 cutoffOneBackingSeries i A` for all `i ≥ 1`, yet `A` admits no complement in `G`. -/
theorem exists_not_isComplement'_of_literalGoodBackingSeries_eq :
    let G := Multiplicative (ZMod 8 × ZMod 2)
    let A := zpowers (Multiplicative.ofAdd ((2 : ZMod 8), (1 : ZMod 2)))
    IsPGroup 2 G ∧ IsMulCommutative ↥A ∧
      IsLiteralGoodBackingSeries.{0} 2 cutoffOneBackingSeries ∧
      (∀ i : ℕ, 1 ≤ i →
        A ⊓ goodSeries 2 cutoffOneBackingSeries i (⊤ : Subgroup G) =
          goodSeries 2 cutoffOneBackingSeries i A) ∧
      ¬ ∃ H : Subgroup G, A.IsComplement' H :=
  ⟨isPGroup_two_multiplicative_zmod_eight_prod_zmod_two, inferInstance,
    isLiteralGoodBackingSeries_cutoffOneBackingSeries 2,
    inf_top_goodSeries_cutoffOneBackingSeries_zpowers_two_one,
    not_exists_isComplement'_zpowers_two_one_zmod_eight_prod_zmod_two⟩

end LiteralCounterexample

end Papers.arxiv_2212_02217

end
