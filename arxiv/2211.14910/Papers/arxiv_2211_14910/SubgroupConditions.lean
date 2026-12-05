module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Burrell, William Cocke, Ryan
   McCulloch, "On groups with few subgroups not in the Chermak-Delgado lattice",
   arXiv:2211.14910, https://arxiv.org/abs/2211.14910, DOI:
   https://doi.org/10.1007/s40598-023-00237-2. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_14910.NilpotentReduction

import PaperLib.GroupTheory.PGroup.NormalAbelian

/-!
# Quaternion Exclusion and Subgroup Conditions for $3 \le \delta_{\mathcal{CD}}(G) \le 4$

Formalization of the quaternion-exclusion lemma (`lem: no_quaternion`), the three subgroup
conditions (`lem: lt5_conds`), and the trivial-subgroup erratum witness from
Burrell–Cocke–McCulloch (`arXiv:2211.14910v1`):

1. **Quaternion exclusion (`lem: no_quaternion`)**: every finite nonabelian $p$-group $G$ with
   $3 \le \delta_{\mathcal{CD}}(G) \le 4$ has $p \in \{2, 3\}$, contains at least $p + 1$
   subgroups of order $p$, and admits $p$ subgroups of order $p$ together with $\bot$ outside
   $\mathcal{CD}(G)$.
2. **Subgroup conditions (`lem: lt5_conds`) and trivial-subgroup erratum witness**:
   conditions 1), 2) (repaired with $K \ne \bot$), and 3) on subgroups $K \le G$ of a finite
   nonabelian $p$-group with $3 \le \delta_{\mathcal{CD}}(G) \le 4$, together with the
   counterexample at $K = \bot$ in $\mathrm{Mod}_{3, 0}$.

## Main declarations

- `Papers.arxiv_2211_14910.no_quaternion_of_deltaCD_bounds`: quaternion exclusion and witness
  extraction for finite nonabelian $p$-groups with $3 \le \delta_{\mathcal{CD}}(G) \le 4$.
- `Papers.arxiv_2211_14910.lt5_conds_one`: every subgroup $K \le G$ has at most $4$ subgroups
  of order $p$.
- `Papers.arxiv_2211_14910.lt5_conds_two`: for every nontrivial subgroup $K \le G$, there is a
  central order-$p$ subgroup $Z \le Z(K)$ with at most $1$ (when $p = 2$) or $0$ (when $p > 2$)
  subgroups $H \le K$ of order $\ge p^2$ not strictly containing $Z$.
- `Papers.arxiv_2211_14910.lt5_conds_two_bot_counterexample`: counterexample at $K = \bot$ in
  `ModularMaximalCyclicGroup 3 0`.
- `Papers.arxiv_2211_14910.lt5_conds_three`: for every subgroup $K \le G$ of order $\ge p^3$,
  $\top \in \mathcal{CD}(K)$ and at most one subgroup $H \le K$ containing $Z(K)$ lies outside
  $\mathcal{CD}(K)$.

## Source correspondence

- `computation_conditions.tex` (lines 2–45, `arXiv:2211.14910v1`):
  - `lem: no_quaternion`: `no_quaternion_of_deltaCD_bounds`.
  - `lem: lt5_conds`: `lt5_conds_one`, `lt5_conds_two`, `lt5_conds_three`,
    `lt5_conds_two_bot_counterexample`.

## Formalization Notes

- `computation_conditions.tex` (line 17, `arXiv:2211.14910v1`):
  Condition 2) of `lem: lt5_conds` quantifies over "every $K \le G$" without excluding $K = \bot$,
  asserting the existence of $Z \le Z(K)$ with $\lvert Z \rvert = p$. When $K = \bot$,
  $\lvert Z(K) \rvert = 1$ admits no subgroup of prime order $p$
  (`lt5_conds_two_bot_counterexample` on `ModularMaximalCyclicGroup 3 0`). The repaired statement
  `lt5_conds_two` adds the standing hypothesis $K \ne \bot$.
-/

public section

namespace Papers.arxiv_2211_14910

open scoped Pointwise

/-! ### 1. Quaternion Exclusion and Order-$p$ Witnesses -/

section QuaternionExclusion

/-- If $G$ is a finite nonabelian $p$-group ($p$ prime) satisfying
$3 \le \delta_{\mathcal{CD}}(G) \le 4$, then $p = 2$ or $p = 3$, $G$ has at least $p + 1$
subgroups of order $p$, and there exists a finite set $W$ of subgroups of order $p$ of cardinality
$p$ such that $\bot \notin \mathcal{CD}(G)$ and every $H \in W$ satisfies
$H \notin \mathcal{CD}(G)$. -/
theorem no_quaternion_of_deltaCD_bounds {G : Type*} [Group G] [Finite G] {p : ℕ}
    (hp : p.Prime) (hP : IsPGroup p G) (hnc : ¬ IsMulCommutative G)
    (h3 : 3 ≤ deltaCD G) (h4 : deltaCD G ≤ 4) :
    (p = 2 ∨ p = 3) ∧
      p + 1 ≤ Nat.card {H : Subgroup G // Nat.card H = p} ∧
      ¬ (⊥ : Subgroup G).IsChermakDelgado ∧
      ∃ W : Finset (Subgroup G), W.card = p ∧
        (∀ H ∈ W, Nat.card H = p ∧ ¬ H.IsChermakDelgado) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have : Group.IsNilpotent G := hP.isNilpotent
  have hnt : Nontrivial G := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    exact hnc inferInstance
  have hp23 : p = 2 ∨ p = 3 := by
    rcases isPGroup_two_or_three_of_isNilpotent_deltaCD_lt_six hnc (by omega) with h2 | h3'
    · left
      by_contra hne
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      have hdisj : Disjoint (⊤ : Subgroup G) (⊤ : Subgroup G) :=
        IsPGroup.disjoint_of_ne p 2 hne ⊤ ⊤ (hP.to_subgroup ⊤) (h2.to_subgroup ⊤)
      exact top_ne_bot (inf_idem (⊤ : Subgroup G) ▸ hdisj.eq_bot)
    · right
      by_contra hne
      have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      have hdisj : Disjoint (⊤ : Subgroup G) (⊤ : Subgroup G) :=
        IsPGroup.disjoint_of_ne p 3 hne ⊤ ⊤ (hP.to_subgroup ⊤) (h3'.to_subgroup ⊤)
      exact top_ne_bot (inf_idem (⊤ : Subgroup G) ▸ hdisj.eq_bot)
  have hgt1 : 1 < Nat.card {H : Subgroup G // Nat.card H = p} := by
    by_contra hle1
    push Not at hle1
    rcases isCyclic_or_nonempty_mulEquiv_quaternion_of_natCard_order_prime_subgroups_le_one
        hp hP hle1 with hcyc | ⟨rfl, k, hk3, ⟨e⟩⟩
    · exact hnc IsCyclic.isMulCommutative
    · rcases eq_or_lt_of_le hk3 with rfl | hgt3
      · have hd := (deltaCD_congr e).trans deltaCD_quaternionGroup_two
        omega
      · have hd : 4 < deltaCD G := by
          rw [deltaCD_congr e]
          exact four_lt_deltaCD_quaternionGroup_two_pow hgt3
        omega
  have hp1 := add_one_le_natCard_order_prime_of_one_lt hp hP hgt1
  have hbot : ¬ (⊥ : Subgroup G).IsChermakDelgado :=
    not_isChermakDelgado_bot_of_isPGroup hp hP
  let instSub : Fintype (Subgroup G) := Fintype.ofFinite (Subgroup G)
  let AllP : Finset (Subgroup G) := Finset.univ.filter fun H : Subgroup G ↦ Nat.card H = p
  have hAllP_card : AllP.card = Nat.card {H : Subgroup G // Nat.card H = p} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  let OutP : Finset (Subgroup G) := AllP.filter fun H ↦ ¬ H.IsChermakDelgado
  have hInP_le_one : (AllP.filter Subgroup.IsChermakDelgado).card ≤ 1 := by
    rw [Finset.card_le_one_iff]
    intro H₁ H₂ h₁ h₂
    obtain ⟨h1A, h1CD⟩ := Finset.mem_filter.mp h₁
    obtain ⟨h2A, h2CD⟩ := Finset.mem_filter.mp h₂
    have hc1 : Nat.card H₁ = p := (Finset.mem_filter.mp h1A).2
    have hc2 : Nat.card H₂ = p := (Finset.mem_filter.mp h2A).2
    by_contra hne
    have hdvd : Nat.card ↥(H₁ ⊓ H₂) ∣ p := hc1 ▸ Subgroup.card_dvd_of_le inf_le_left
    rcases hp.eq_one_or_self_of_dvd _ hdvd with h1 | hp'
    · exact hbot (Subgroup.eq_bot_of_card_eq _ h1 ▸ h1CD.inf h2CD)
    · have hle : H₁ ≤ H₂ :=
        (Subgroup.eq_of_le_of_card_ge inf_le_left (by rw [hc1, hp'])) ▸ inf_le_right
      exact hne (Subgroup.eq_of_le_of_card_ge hle (by rw [hc2, hc1]))
  have hpart_P : (AllP.filter Subgroup.IsChermakDelgado).card + OutP.card = AllP.card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h hn ↦ hn h),
      Finset.filter_union_filter_not_eq]
  have hp_le_OutP : p ≤ OutP.card := by omega
  obtain ⟨W, hW_sub, hW_card⟩ := Finset.exists_subset_card_eq hp_le_OutP
  refine ⟨hp23, hp1, hbot, W, hW_card, fun H hHW ↦ ?_⟩
  have hOut := hW_sub hHW
  obtain ⟨hAll, hnotCD⟩ := Finset.mem_filter.mp hOut
  exact ⟨(Finset.mem_filter.mp hAll).2, hnotCD⟩

end QuaternionExclusion

/-! ### 2. Subgroup Conditions and Trivial-Subgroup Erratum Witness -/

section SubgroupConditions

/-- If $G$ is a finite group satisfying $\delta_{\mathcal{CD}}(G) \le 4$ and $p$ is a prime, then
every subgroup $K \le G$ contains at most $4$ subgroups of order $p$. -/
theorem lt5_conds_one {G : Type*} [Group G] [Finite G] {p : ℕ}
    (hp : p.Prime) (h4 : deltaCD G ≤ 4) (K : Subgroup G) :
    Nat.card {H : Subgroup K // Nat.card H = p} ≤ 4 := by
  have hleG := natCard_order_prime_subgroups_le_of_injective K.subtype K.subtype_injective p
  have hlePrime : Nat.card {H : Subgroup G // Nat.card H = p} ≤
      Nat.card {H : Subgroup G // (Nat.card H).Prime} := by
    have : Finite (Subgroup G) := Finite.of_injective (fun H : Subgroup G ↦ (H : Set G))
      SetLike.coe_injective
    exact Nat.card_le_card_of_injective
      (fun H : {H : Subgroup G // Nat.card H = p} ↦
        (⟨H.1, by rw [H.2]; exact hp⟩ : {H : Subgroup G // (Nat.card H).Prime}))
      (fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
  exact hleG.trans (hlePrime.trans ((natCard_prime_order_le_deltaCD G).trans h4))

private lemma unique_order_prime_le_of_ne_bot {K : Type*} [Group K] [Finite K] {p : ℕ}
    (hp : p.Prime) (hK_p : IsPGroup p K) {Z : Subgroup K} (hZ_card : Nat.card Z = p)
    (hle1 : Nat.card {H : Subgroup K // Nat.card H = p} ≤ 1)
    {H : Subgroup K} (hH_ne : H ≠ ⊥) : Z ≤ H := by
  have : Fact p.Prime := ⟨hp⟩
  have hfinSub : Finite (Subgroup K) := Finite.of_injective (fun L : Subgroup K ↦ (L : Set K))
    SetLike.coe_injective
  have : Finite {L : Subgroup K // Nat.card L = p} := Subtype.finite
  have hsub : Subsingleton {L : Subgroup K // Nat.card L = p} :=
    Finite.card_le_one_iff_subsingleton.mp hle1
  have hH_nt : Nontrivial H := (Subgroup.nontrivial_iff_ne_bot H).mpr hH_ne
  obtain ⟨h, hh_ord⟩ := exists_prime_orderOf_dvd_card' (G := H) p
    ((hK_p.to_subgroup H).card_eq_or_dvd.resolve_left (Finite.one_lt_card.ne'))
  let L : Subgroup K := (Subgroup.zpowers h).map H.subtype
  have hL_card : Nat.card L = p := by
    rw [Subgroup.card_subtype, Nat.card_zpowers, hh_ord]
  have hZL : Z = L := congrArg Subtype.val (hsub.elim ⟨Z, hZ_card⟩ ⟨L, hL_card⟩)
  rw [hZL]
  exact Subgroup.map_subtype_le _

/-- If $G$ is a finite nonabelian $p$-group ($p$ prime) satisfying
$3 \le \delta_{\mathcal{CD}}(G) \le 4$, then for every nontrivial subgroup $K \le G$
($K \ne \bot$), there exists a subgroup $Z \le Z(K)$ of order $p$ such that the number of subgroups
$H \le K$ satisfying $p^2 \le \lvert H \rvert$ and $\neg(Z < H)$ is $0$ when $p > 2$ and at most
$1$ when $p = 2$. -/
theorem lt5_conds_two {G : Type*} [Group G] [Finite G] {p : ℕ}
    (hp : p.Prime) (hP : IsPGroup p G) (hnc : ¬ IsMulCommutative G)
    (h3 : 3 ≤ deltaCD G) (h4 : deltaCD G ≤ 4)
    {K : Subgroup G} (hK_ne : K ≠ ⊥) :
    ∃ Z : Subgroup K, Z ≤ Subgroup.center K ∧ Nat.card Z = p ∧
      Nat.card {H : Subgroup K // p ^ 2 ≤ Nat.card H ∧ ¬ Z < H} ≤
        if p = 2 then 1 else 0 := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨_, _, hbotG, W, hW_card, hW⟩ :=
    no_quaternion_of_deltaCD_bounds hp hP hnc h3 h4
  have hfinSubK : Finite (Subgroup K) := Finite.of_injective (fun H : Subgroup K ↦ (H : Set K))
    SetLike.coe_injective
  have hK_nt : Nontrivial K := (Subgroup.nontrivial_iff_ne_bot K).mpr hK_ne
  have hG_nt : Nontrivial G := by
    obtain ⟨x, hx⟩ := exists_ne (1 : K)
    exact ⟨⟨x.1, 1, fun h ↦ hx (Subtype.ext h)⟩⟩
  have hZG_ge : p ≤ Nat.card ↥(Subgroup.center G) := by
    obtain ⟨m, hm_pos, hm⟩ :=
      (hP.to_subgroup (Subgroup.center G)).nontrivial_iff_card.mp hP.center_nontrivial
    calc p = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ m := Nat.pow_le_pow_right hp.pos hm_pos
      _ = Nat.card ↥(Subgroup.center G) := hm.symm
  have hK_p : IsPGroup p K := hP.to_subgroup K
  by_cases hle1 : Nat.card {H : Subgroup K // Nat.card H = p} ≤ 1
  · obtain ⟨Z, hZ_le_inf, _, hZ_card⟩ :=
      hK_p.exists_le_inf_center_card_eq_prime (N := ⊤) top_ne_bot
    refine ⟨Z, hZ_le_inf.trans inf_le_right, hZ_card, ?_⟩
    have h0 : Nat.card {H : Subgroup K // p ^ 2 ≤ Nat.card H ∧ ¬ Z < H} = 0 := by
      have : Finite {H : Subgroup K // p ^ 2 ≤ Nat.card H ∧ ¬ Z < H} := Subtype.finite
      rw [Finite.card_eq_zero_iff]
      refine ⟨fun ⟨H, hp2_le, hnot_lt⟩ ↦ hnot_lt ?_⟩
      have hp2_gt1 : 1 < p ^ 2 := one_lt_pow₀ hp.one_lt (by decide)
      have hH_ne : H ≠ ⊥ := fun hb ↦ by rw [hb, Subgroup.card_bot] at hp2_le; omega
      have hZ_le_H := unique_order_prime_le_of_ne_bot hp hK_p hZ_card hle1 hH_ne
      refine lt_of_le_of_ne hZ_le_H fun heq ↦ ?_
      rw [← heq, hZ_card] at hp2_le
      have := hp.two_le; nlinarith
    rw [h0]; exact Nat.zero_le _
  · push Not at hle1
    have hp1_K := add_one_le_natCard_order_prime_of_one_lt hp hK_p hle1
    have hnot_CD_gt_p : ∀ {H₁ H₂ : Subgroup K},
        p ^ 2 ≤ Nat.card H₁ → p ^ 2 ≤ Nat.card H₂ →
        ¬ (H₁.map K.subtype).IsChermakDelgado → ¬ (H₂.map K.subtype).IsChermakDelgado →
        (p = 2 ∧ H₁ = H₂) := by
      intro H₁ H₂ hc1 hc2 hn1 hn2
      have hH_lt : ∀ {L : Subgroup K}, p ^ 2 ≤ Nat.card L →
          L.map K.subtype ∉ W ∧ L.map K.subtype ≠ ⊥ := fun {L} hcL ↦ by
        have hm : p ^ 2 ≤ Nat.card ↥(L.map K.subtype) := by rwa [Subgroup.card_subtype]
        have hp_lt_p2 : p < p ^ 2 := by have := hp.two_le; nlinarith
        exact ⟨fun hw ↦ by have := (hW _ hw).1; omega,
          fun hb ↦ by rw [hb, Subgroup.card_bot] at hm; have := hp.two_le; nlinarith⟩
      obtain ⟨h1_not_W, h1_ne_bot⟩ := hH_lt hc1
      obtain ⟨h2_not_W, h2_ne_bot⟩ := hH_lt hc2
      have hbot_not_W : (⊥ : Subgroup G) ∉ W := fun hmem ↦
        hp.ne_one ((hW _ hmem).1.symm.trans Subgroup.card_bot)
      let S₁ : Finset (Subgroup G) := insert (H₁.map K.subtype) (insert ⊥ W)
      have hS₁_card : S₁.card = p + 2 := by
        rw [Finset.card_insert_of_notMem (by simp [h1_ne_bot, h1_not_W]),
          Finset.card_insert_of_notMem hbot_not_W, hW_card]
      have hS₁_notCD : ∀ M ∈ S₁, ¬ M.IsChermakDelgado := fun M hM ↦ by
        rcases Finset.mem_insert.mp hM with rfl | hM'
        · exact hn1
        · rcases Finset.mem_insert.mp hM' with rfl | hMW
          · exact hbotG
          · exact (hW M hMW).2
      have hS₁_le : S₁.card ≤ deltaCD G :=
        card_le_deltaCD_of_forall_not_isChermakDelgado S₁ hS₁_notCD
      refine ⟨by omega, ?_⟩
      by_contra hne12
      have hmap_ne : H₁.map K.subtype ≠ H₂.map K.subtype :=
        fun heq ↦ hne12 (Subgroup.map_injective K.subtype_injective heq)
      let S₂ : Finset (Subgroup G) := insert (H₂.map K.subtype) S₁
      have hS₂_card : S₂.card = p + 3 := by
        rw [Finset.card_insert_of_notMem (by simp [S₁, hmap_ne.symm, h2_ne_bot, h2_not_W]),
          hS₁_card]
      have hS₂_le : S₂.card ≤ deltaCD G :=
        card_le_deltaCD_of_forall_not_isChermakDelgado S₂ fun M hM ↦
          (Finset.mem_insert.mp hM).elim (fun h ↦ h ▸ hn2) (hS₁_notCD M)
      omega
    by_cases hex_CD : ∃ Z : Subgroup K, Nat.card Z = p ∧ (Z.map K.subtype).IsChermakDelgado
    · obtain ⟨Z, hZ_card, hZ_CD⟩ := hex_CD
      have hZmap_card : Nat.card ↥(Z.map K.subtype) = p := by rw [Subgroup.card_subtype, hZ_card]
      have hZG_eq : Subgroup.center G = Z.map K.subtype :=
        Subgroup.eq_of_le_of_card_ge (center_le_of_isChermakDelgado hZ_CD) (by omega)
      have hZ_le_centK : Z ≤ Subgroup.center K := fun z hz ↦ by
        have hz_in_ZG : (z : G) ∈ Subgroup.center G := hZG_eq ▸ ⟨z, hz, rfl⟩
        exact Subgroup.mem_center_iff.mpr fun y ↦
          Subtype.ext (Subgroup.mem_center_iff.mp hz_in_ZG y.1)
      refine ⟨Z, hZ_le_centK, hZ_card, ?_⟩
      have hnot_CD_of_bad : ∀ {H : Subgroup K}, p ^ 2 ≤ Nat.card H → ¬ Z < H →
          ¬ (H.map K.subtype).IsChermakDelgado := by
        intro H hp2_H hnot_lt hH_CD
        apply hnot_lt
        have hZ_le_H : Z ≤ H := by
          have hmap_le : Z.map K.subtype ≤ H.map K.subtype :=
            hZG_eq ▸ center_le_of_isChermakDelgado hH_CD
          intro z hz
          obtain ⟨y, hy, hyz⟩ := hmap_le ⟨z, hz, rfl⟩
          exact (K.subtype_injective hyz) ▸ hy
        refine lt_of_le_of_ne hZ_le_H fun heq ↦ ?_
        rw [← heq, hZ_card] at hp2_H
        have := hp.two_le; nlinarith
      have : Finite {H : Subgroup K // p ^ 2 ≤ Nat.card H ∧ ¬ Z < H} := Subtype.finite
      by_cases hp2 : p = 2
      · subst hp2
        rw [show (if (2 : ℕ) = 2 then 1 else 0) = 1 by decide,
          Finite.card_le_one_iff_subsingleton]
        exact ⟨fun ⟨H₁, hc1, hn1⟩ ⟨H₂, hc2, hn2⟩ ↦ Subtype.ext
          (hnot_CD_gt_p hc1 hc2 (hnot_CD_of_bad hc1 hn1) (hnot_CD_of_bad hc2 hn2)).2⟩
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hp2, Nat.le_zero, Finite.card_eq_zero_iff]
        exact ⟨fun ⟨H, hc, hn⟩ ↦ hp2
          (hnot_CD_gt_p hc hc (hnot_CD_of_bad hc hn) (hnot_CD_of_bad hc hn)).1⟩
    · push Not at hex_CD
      let instSubK : Fintype (Subgroup K) := Fintype.ofFinite (Subgroup K)
      let PK : Finset (Subgroup K) := Finset.univ.filter fun L : Subgroup K ↦ Nat.card L = p
      have hPK_card : PK.card = Nat.card {H : Subgroup K // Nat.card H = p} := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      let PG : Finset (Subgroup G) := PK.image fun L ↦ L.map K.subtype
      have hPG_card : PG.card = PK.card :=
        Finset.card_image_of_injective _ fun _ _ h ↦ Subgroup.map_injective K.subtype_injective h
      have hbot_not_PG : (⊥ : Subgroup G) ∉ PG := by
        rw [Finset.mem_image]
        rintro ⟨L, hL, hbotL⟩
        have hcL : Nat.card L = p := (Finset.mem_filter.mp hL).2
        have hc1 : Nat.card ↥(L.map K.subtype) = 1 := hbotL ▸ Subgroup.card_bot
        rw [Subgroup.card_subtype, hcL] at hc1
        exact hp.ne_one hc1
      let S₀ : Finset (Subgroup G) := insert ⊥ PG
      have hS₀_card : S₀.card = PK.card + 1 := by
        rw [Finset.card_insert_of_notMem hbot_not_PG, hPG_card]
      have hS₀_notCD : ∀ M ∈ S₀, ¬ M.IsChermakDelgado := by
        intro M hM
        rcases Finset.mem_insert.mp hM with rfl | hMPG
        · exact hbotG
        · obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp hMPG
          exact hex_CD L (Finset.mem_filter.mp hL).2
      have hS₀_le : S₀.card ≤ deltaCD G :=
        card_le_deltaCD_of_forall_not_isChermakDelgado S₀ hS₀_notCD
      have hp_eq_2 : p = 2 := by omega
      subst hp_eq_2
      have hall_ge4_CD : ∀ M : Subgroup G, 4 ≤ Nat.card M → M.IsChermakDelgado := by
        intro M hM4
        by_contra hM_not
        have hM_not_S₀ : M ∉ S₀ := by
          intro hMS₀
          rcases Finset.mem_insert.mp hMS₀ with rfl | hMPG
          · rw [Subgroup.card_bot] at hM4; omega
          · obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp hMPG
            have hcL : Nat.card L = 2 := (Finset.mem_filter.mp hL).2
            rw [Subgroup.card_subtype, hcL] at hM4; omega
        have hle5 := card_le_deltaCD_of_forall_not_isChermakDelgado (insert M S₀)
          fun X hX ↦ (Finset.mem_insert.mp hX).elim (fun h ↦ h ▸ hM_not) (hS₀_notCD X)
        rw [Finset.card_insert_of_notMem hM_not_S₀, hS₀_card] at hle5
        omega
      obtain ⟨Z₀, hZ₀_le_inf, _, hZ₀_card⟩ :=
        hK_p.exists_le_inf_center_card_eq_prime (N := ⊤) top_ne_bot
      have hZ₀_cent : Z₀ ≤ Subgroup.center K := hZ₀_le_inf.trans inf_le_right
      have hexX : ∃ X : Subgroup K, Nat.card X = 2 ∧ X ≠ Z₀ := by
        by_contra hall
        push Not at hall
        have hsub : Subsingleton {H : Subgroup K // Nat.card H = 2} :=
          ⟨fun ⟨H₁, h₁⟩ ⟨H₂, h₂⟩ ↦ Subtype.ext ((hall H₁ h₁).trans (hall H₂ h₂).symm)⟩
        have : Finite {H : Subgroup K // Nat.card H = 2} := Subtype.finite
        have hc1 : Nat.card {H : Subgroup K // Nat.card H = 2} ≤ 1 :=
          Finite.card_le_one_iff_subsingleton.mpr hsub
        omega
      obtain ⟨X, hX_card, hX_ne⟩ := hexX
      have hZX_disj : Z₀ ⊓ X = ⊥ := by
        have hdvd : Nat.card ↥(Z₀ ⊓ X) ∣ 2 := hZ₀_card ▸ Subgroup.card_dvd_of_le inf_le_left
        rcases Nat.prime_two.eq_one_or_self_of_dvd _ hdvd with h1 | h2
        · exact Subgroup.eq_bot_of_card_eq _ h1
        · exfalso
          have hle : Z₀ ≤ X :=
            (Subgroup.eq_of_le_of_card_ge inf_le_left (by rw [hZ₀_card, h2])) ▸ inf_le_right
          exact hX_ne (Subgroup.eq_of_le_of_card_ge hle (by rw [hX_card, hZ₀_card])).symm
      let E : Subgroup K := Z₀ ⊔ X
      have hE_card : Nat.card E = 4 := by
        have hperm : (Z₀ : Set K) * (X : Set K) = ((Z₀ ⊔ X : Subgroup K) : Set K) :=
          (Subgroup.coe_mul_of_left_le_normalizer_right Z₀ X
            (hZ₀_cent.trans (Subgroup.center_le_normalizer (X : Set K)))).symm
        have hmul := (Subgroup.card_mul_card_eq_card_sup_mul_card_inf_iff Z₀ X).mpr hperm
        rw [hZX_disj, Subgroup.card_bot, mul_one, hZ₀_card, hX_card] at hmul
        exact hmul.symm
      have hE_CD : (E.map K.subtype).IsChermakDelgado :=
        hall_ge4_CD _ (by rw [Subgroup.card_subtype, hE_card])
      refine ⟨Z₀, hZ₀_cent, hZ₀_card, ?_⟩
      have h0 : Nat.card {H : Subgroup K // 2 ^ 2 ≤ Nat.card H ∧ ¬ Z₀ < H} = 0 := by
        have : Finite {H : Subgroup K // 2 ^ 2 ≤ Nat.card H ∧ ¬ Z₀ < H} := Subtype.finite
        rw [Finite.card_eq_zero_iff]
        refine ⟨fun ⟨H, hH4, hnot_lt⟩ ↦ hnot_lt ?_⟩
        have hH_CD : (H.map K.subtype).IsChermakDelgado :=
          hall_ge4_CD _ (by rw [Subgroup.card_subtype]; exact hH4)
        have hinf_CD : ((E ⊓ H).map K.subtype).IsChermakDelgado := by
          have hmap_inf : (E ⊓ H).map K.subtype = E.map K.subtype ⊓ H.map K.subtype := by
            ext g
            refine ⟨fun ⟨x, ⟨hxE, hxH⟩, hxg⟩ ↦ ⟨⟨x, hxE, hxg⟩, ⟨x, hxH, hxg⟩⟩, ?_⟩
            rintro ⟨⟨x₁, hxE, rfl⟩, ⟨x₂, hxH, hx⟩⟩
            exact ⟨x₁, ⟨hxE, K.subtype_injective hx.symm ▸ hxH⟩, rfl⟩
          rw [hmap_inf]
          exact hE_CD.inf hH_CD
        have hdvd4 : Nat.card ↥(E ⊓ H) ∣ 2 ^ 2 := by
          change Nat.card ↥(E ⊓ H) ∣ 4
          rw [← hE_card]
          exact Subgroup.card_dvd_of_le inf_le_left
        obtain ⟨a, ha_le, ha⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd4
        interval_cases a
        · rw [pow_zero] at ha
          have hbot_EH : E ⊓ H = ⊥ := Subgroup.eq_bot_of_card_eq _ ha
          rw [hbot_EH, Subgroup.map_bot] at hinf_CD
          exact absurd hinf_CD hbotG
        · rw [pow_one] at ha
          exact absurd hinf_CD (hex_CD (E ⊓ H) ha)
        · have hEH_eq : E ⊓ H = E :=
            Subgroup.eq_of_le_of_card_ge inf_le_left (by rw [hE_card, ha]; decide)
          have hZ₀_le_H : Z₀ ≤ H := le_sup_left.trans (hEH_eq ▸ inf_le_right)
          refine lt_of_le_of_ne hZ₀_le_H fun heq ↦ ?_
          rw [← heq, hZ₀_card] at hH4; omega
      rw [h0]
      exact Nat.zero_le _

/-- In $G = \mathrm{ModularMaximalCyclicGroup}\; 3\; 0$ (a finite nonabelian $3$-group satisfying
$\delta_{\mathcal{CD}}(G) = 4$), the trivial subgroup $K = \bot \le G$ admits no subgroup
$Z \le Z(K)$ of order $3$, witnessing that the hypothesis $K \ne \bot$ in `lt5_conds_two` is
necessary. -/
theorem lt5_conds_two_bot_counterexample :
    let G := ModularMaximalCyclicGroup 3 0
    Nat.Prime 3 ∧ IsPGroup 3 G ∧ ¬ IsMulCommutative G ∧
      deltaCD G = 4 ∧
      ¬ ∃ Z : Subgroup (⊥ : Subgroup G),
          Z ≤ Subgroup.center (⊥ : Subgroup G) ∧ Nat.card Z = 3 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  refine ⟨Nat.prime_three,
    IsPGroup.of_card (ModularMaximalCyclicGroup.nat_card 3 0),
    ModularMaximalCyclicGroup.not_isMulCommutative Nat.prime_three 0,
    modular_deltaCD_zero (p := 3) (by decide), ?_⟩
  rintro ⟨Z, -, hZ3⟩
  have hdvd : Nat.card Z ∣ Nat.card ↥(⊥ : Subgroup (ModularMaximalCyclicGroup 3 0)) :=
    Z.card_subgroup_dvd_card
  rw [hZ3, Subgroup.card_bot] at hdvd
  omega

/-- If $G$ is a finite nonabelian $p$-group ($p$ prime) satisfying
$3 \le \delta_{\mathcal{CD}}(G) \le 4$ and $K \le G$ satisfies $p^3 \le \lvert K \rvert$, then
$\top \in \mathcal{CD}(K)$ and at most one subgroup $H \le K$ satisfies $Z(K) \le H$ and
$H \notin \mathcal{CD}(K)$. -/
theorem lt5_conds_three {G : Type*} [Group G] [Finite G] {p : ℕ}
    (hp : p.Prime) (hP : IsPGroup p G) (hnc : ¬ IsMulCommutative G)
    (h3 : 3 ≤ deltaCD G) (h4 : deltaCD G ≤ 4)
    {K : Subgroup G} (hK_card : p ^ 3 ≤ Nat.card K) :
    (⊤ : Subgroup K).IsChermakDelgado ∧
      Nat.card {H : Subgroup K // Subgroup.center K ≤ H ∧ ¬ H.IsChermakDelgado} ≤ 1 := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨_, _, hbotG, W, hW_card, hW⟩ :=
    no_quaternion_of_deltaCD_bounds hp hP hnc h3 h4
  have hK_p : IsPGroup p K := hP.to_subgroup K
  have hbot_not_W : (⊥ : Subgroup G) ∉ W := fun hmem ↦
    hp.ne_one ((hW _ hmem).1.symm.trans Subgroup.card_bot)
  have hbad_ge_p2_unique : ∀ {A B : Subgroup G},
      p ^ 2 ≤ Nat.card A → p ^ 2 ≤ Nat.card B →
      ¬ A.IsChermakDelgado → ¬ B.IsChermakDelgado → A = B := by
    intro A B hcA hcB hnA hnB
    by_contra hAB
    have hp_lt_p2 : p < p ^ 2 := by have := hp.two_le; nlinarith
    have hA_not_W : A ∉ W := fun hm ↦ by have hw := (hW A hm).1; omega
    have hB_not_W : B ∉ W := fun hm ↦ by have hw := (hW B hm).1; omega
    have hA_ne_bot : A ≠ ⊥ := fun hb ↦ by rw [hb, Subgroup.card_bot] at hcA; omega
    have hB_ne_bot : B ≠ ⊥ := fun hb ↦ by rw [hb, Subgroup.card_bot] at hcB; omega
    let S : Finset (Subgroup G) := insert A (insert B (insert ⊥ W))
    have hS_card : S.card = p + 3 := by
      have hn1 : B ∉ insert ⊥ W := by simp [hB_ne_bot, hB_not_W]
      have hn2 : A ∉ insert B (insert ⊥ W) := by simp [hAB, hA_ne_bot, hA_not_W]
      rw [Finset.card_insert_of_notMem hn2, Finset.card_insert_of_notMem hn1,
        Finset.card_insert_of_notMem hbot_not_W, hW_card]
    have hS_le : S.card ≤ deltaCD G :=
      card_le_deltaCD_of_forall_not_isChermakDelgado S fun M hM ↦ by
        rcases Finset.mem_insert.mp hM with rfl | hM1
        · exact hnA
        · rcases Finset.mem_insert.mp hM1 with rfl | hM2
          · exact hnB
          · rcases Finset.mem_insert.mp hM2 with rfl | hMW
            · exact hbotG
            · exact (hW M hMW).2
    have := hp.two_le
    omega
  have : Finite (Subgroup K) := Finite.of_injective (fun H : Subgroup K ↦ (H : Set K))
    SetLike.coe_injective
  have : Finite {H : Subgroup K // Subgroup.center K ≤ H ∧ ¬ H.IsChermakDelgado} := Subtype.finite
  have hK_CD_of_not_cyc : ¬ IsCyclic K → K.IsChermakDelgado := fun hcycK ↦ by
    by_contra hK_notCD
    have : Group.IsNilpotent K := hK_p.isNilpotent
    obtain ⟨M₁, M₂, hM_ne, hM₁_idx, hM₂_idx⟩ :=
      (hK_p.not_isCyclic_iff_exists_ne_index_eq_prime).mp hcycK
    have hK_p2 : p ^ 2 ≤ Nat.card K :=
      (Nat.pow_le_pow_right hp.pos (by decide : 2 ≤ 3)).trans hK_card
    have hM_card : ∀ {M : Subgroup K}, M.index = p →
        p ^ 2 ≤ Nat.card ↥(M.map K.subtype) ∧ M.map K.subtype ≠ K := by
      intro M hidx
      have hmul := M.card_mul_index
      rw [hidx] at hmul
      have hcM : p ^ 2 ≤ Nat.card M := by
        have h1 : p ^ 2 * p ≤ Nat.card M * p := by rw [hmul, ← pow_succ]; exact hK_card
        exact Nat.le_of_mul_le_mul_right h1 hp.pos
      refine ⟨by rwa [Subgroup.card_subtype], fun heq ↦ ?_⟩
      have hceq := congrArg (fun L : Subgroup G ↦ Nat.card L) heq
      rw [Subgroup.card_subtype] at hceq
      rw [hceq] at hmul
      have h1 : 1 < p := hp.one_lt
      have hposK : 0 < Nat.card K := Nat.card_pos
      nlinarith
    obtain ⟨hM₁_p2, hM₁_neK⟩ := hM_card hM₁_idx
    obtain ⟨hM₂_p2, hM₂_neK⟩ := hM_card hM₂_idx
    have hM₁_CD : (M₁.map K.subtype).IsChermakDelgado := by
      by_contra hn1; exact hM₁_neK (hbad_ge_p2_unique hM₁_p2 hK_p2 hn1 hK_notCD)
    have hM₂_CD : (M₂.map K.subtype).IsChermakDelgado := by
      by_contra hn2; exact hM₂_neK (hbad_ge_p2_unique hM₂_p2 hK_p2 hn2 hK_notCD)
    have hM₁_coatom : IsCoatom M₁ := Subgroup.isCoatom_of_index_prime (hM₁_idx ▸ hp)
    have hM₂_coatom : IsCoatom M₂ := Subgroup.isCoatom_of_index_prime (hM₂_idx ▸ hp)
    have hsup_top : M₁ ⊔ M₂ = ⊤ := by
      refine (hM₁_coatom.le_iff.mp le_sup_left).resolve_right fun hle ↦ hM_ne ?_
      exact ((hM₂_coatom.le_iff.mp (le_sup_right.trans_eq hle)).resolve_left hM₁_coatom.1)
    have hsup_map : (M₁.map K.subtype) ⊔ (M₂.map K.subtype) = K := by
      rw [← Subgroup.map_sup, hsup_top, ← MonoidHom.range_eq_map, Subgroup.range_subtype]
    exact hK_notCD (hsup_map ▸ hM₁_CD.sup hM₂_CD)
  have htopK_CD : (⊤ : Subgroup K).IsChermakDelgado := by
    by_cases hcycK : IsCyclic K
    · have : IsMulCommutative K := IsCyclic.isMulCommutative
      exact Subgroup.isChermakDelgado_iff_eq_top_of_isMulCommutative.mpr rfl
    · exact (hK_CD_of_not_cyc hcycK).top_subgroup
  refine ⟨htopK_CD, ?_⟩
  by_cases hcommK : IsMulCommutative K
  · have h0 : Nat.card {H : Subgroup K // Subgroup.center K ≤ H ∧ ¬ H.IsChermakDelgado} = 0 := by
      rw [Finite.card_eq_zero_iff]
      refine ⟨fun ⟨H, hZH, hnH⟩ ↦ hnH ?_⟩
      rw [Subgroup.center_eq_top, top_le_iff] at hZH
      exact hZH ▸ htopK_CD
    rw [h0]; exact Nat.zero_le _
  · have hK_CD : K.IsChermakDelgado :=
      hK_CD_of_not_cyc fun hc ↦ hcommK IsCyclic.isMulCommutative
    have hZK_CD : (Subgroup.center K).IsChermakDelgado := by
      have hc := htopK_CD.centralizer
      rwa [Subgroup.coe_top, Subgroup.centralizer_univ] at hc
    rw [Finite.card_le_one_iff_subsingleton]
    refine ⟨fun ⟨H₁, hZ₁, hn₁⟩ ⟨H₂, hZ₂, hn₂⟩ ↦ Subtype.ext ?_⟩
    have hK_nt : Nontrivial K := Finite.one_lt_card_iff_nontrivial.mp <| by
      have : 1 < p ^ 3 := one_lt_pow₀ hp.one_lt (by decide); omega
    have hZK_nt : Nontrivial ↥(Subgroup.center K) := hK_p.center_nontrivial
    have hcard_p2 : ∀ {H : Subgroup K}, Subgroup.center K ≤ H → ¬ H.IsChermakDelgado →
        p ^ 2 ≤ Nat.card ↥(H.map K.subtype) ∧ ¬ (H.map K.subtype).IsChermakDelgado := by
      intro H hZH hnH
      have hnot_map : ¬ (H.map K.subtype).IsChermakDelgado := fun hmap ↦
        hnH (hK_CD.isChermakDelgado_subgroup_iff.mpr ⟨hZH, hmap⟩)
      have hlt_ZH : Subgroup.center K < H := lt_of_le_of_ne hZH fun heq ↦ hnH (heq ▸ hZK_CD)
      have hlt_card : Nat.card ↥(Subgroup.center K) < Nat.card H := Subgroup.card_lt_of_lt hlt_ZH
      obtain ⟨a, ha⟩ := IsPGroup.iff_card.mp (hK_p.to_subgroup H)
      obtain ⟨b, hb_pos, hb⟩ :=
        (hK_p.to_subgroup (Subgroup.center K)).nontrivial_iff_card.mp hZK_nt
      have hab : b < a :=
        (Nat.pow_lt_pow_iff_right hp.one_lt).mp (by rw [← hb, ← ha]; exact hlt_card)
      have hp2_H : p ^ 2 ≤ Nat.card H := ha ▸ Nat.pow_le_pow_right hp.pos (by omega : 2 ≤ a)
      exact ⟨by rwa [Subgroup.card_subtype], hnot_map⟩
    obtain ⟨hc1, hn1_G⟩ := hcard_p2 hZ₁ hn₁
    obtain ⟨hc2, hn2_G⟩ := hcard_p2 hZ₂ hn₂
    exact Subgroup.map_injective K.subtype_injective (hbad_ge_p2_unique hc1 hc2 hn1_G hn2_G)

end SubgroupConditions

end Papers.arxiv_2211_14910
