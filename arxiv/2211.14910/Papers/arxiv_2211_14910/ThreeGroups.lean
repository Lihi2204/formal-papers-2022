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

public import Papers.arxiv_2211_14910.SubgroupConditions

import PaperLib.GroupTheory.FiniteAbelian.InvariantFactors
import PaperLib.GroupTheory.PGroup.NormalAbelian
import PaperLib.GroupTheory.SpecificGroups.PrimeCube
import Papers.arxiv_2211_14910.InductiveStep
import Papers.arxiv_2211_14910.Recognition
import TauCeti.GroupTheory.Commutator

/-!
# Classification of Nonabelian $3$-Groups with $\delta_{\mathcal{CD}}(G) = 4$

This module formalizes the $3$-group classification track of Burrell–Cocke–McCulloch
(`arXiv:2211.14910v1`), together with the general Chermak–Delgado complement lower bound on higher
modular maximal-cyclic $p$-groups:

1. **Higher modular maximal-cyclic witness bound**: for every prime $p$ and every positive
   parameter $m > 0$, $p + 3 \le \delta_{\mathcal{CD}}(\mathrm{Mod}_{p, m})$
   (`Papers.arxiv_2211_14910.modular_prime_add_three_le_deltaCD_of_pos`).
2. **Order-$27$ and order-$81$ subgroup classifications under the $\delta_{\mathcal{CD}} \le 4$
   conditions**:
   - every group of order $27$ with at most $4$ subgroups of order $3$ is isomorphic to
     $C_{27}$, $C_9 \times C_3$, or $\mathrm{Mod}_{3, 0}$
     (`Papers.arxiv_2211_14910.order_27_cond_classification`);
   - every finite group $K$ of order $81$ with at most $4$ subgroups of order $3$, a central
     order-$3$ subgroup $Z \le Z(K)$ contained strictly in every subgroup of order $\ge 9$, and
     $\top \in \mathcal{CD}(K)$ is isomorphic to $C_{81}$, $C_{27} \times C_3$, or
     $\mathrm{Mod}_{3, 1}$ (`Papers.arxiv_2211_14910.order_81_cond_classification`).
3. **Order-$243$ subgroup classification and nonabelian $3$-group classification**:
   - in a finite nonabelian $3$-group $G$ with $\delta_{\mathcal{CD}}(G) = 4$, every subgroup of
     order $243$ is isomorphic to $C_{243}$, $C_{81} \times C_3$, or $\mathrm{Mod}_{3, 2}$
     (`Papers.arxiv_2211_14910.subgroup_order_243_classification`);
   - every finite nonabelian $3$-group $G$ satisfies $4 \le \delta_{\mathcal{CD}}(G)$, with
     equality $\delta_{\mathcal{CD}}(G) = 4$ if and only if
     $G \simeq_* \mathrm{Mod}_{3, 0}$
     (`Papers.arxiv_2211_14910.four_le_deltaCD_of_isPGroup_three_not_isMulCommutative`,
     `Papers.arxiv_2211_14910.nonempty_mulEquiv_modular_three_zero_of_deltaCD_eq_four`,
     `Papers.arxiv_2211_14910.deltaCD_ge_four_and_eq_four_iff_of_isPGroup_three`).

## Main declarations

- `Papers.arxiv_2211_14910.modular_prime_add_three_le_deltaCD_of_pos`:
  $p + 3 \le \delta_{\mathcal{CD}}(\mathrm{Mod}_{p, m})$ for prime $p$ and $0 < m$.
- `Papers.arxiv_2211_14910.order_27_cond_classification`: classification of groups of order $27$
  with at most $4$ subgroups of order $3$.
- `Papers.arxiv_2211_14910.order_81_cond_classification`: classification of groups of order $81$
  satisfying the three subgroup conditions at $p = 3$.
- `Papers.arxiv_2211_14910.subgroup_order_243_classification`: classification of order-$243$
  subgroups of a finite nonabelian $3$-group with $\delta_{\mathcal{CD}}(G) = 4$.
- `Papers.arxiv_2211_14910.four_le_deltaCD_of_isPGroup_three_not_isMulCommutative`,
  `Papers.arxiv_2211_14910.nonempty_mulEquiv_modular_three_zero_of_deltaCD_eq_four`,
  `Papers.arxiv_2211_14910.deltaCD_ge_four_and_eq_four_iff_of_isPGroup_three`: lower bound
  $4 \le \delta_{\mathcal{CD}}(G)$ and equality characterization
  $\delta_{\mathcal{CD}}(G) = 4 \iff G \simeq_* \mathrm{Mod}_{3, 0}$ for finite nonabelian
  $3$-groups.

## Source correspondence

- `alternative_proofs.tex` (lines 65–93, `arXiv:2211.14910v1`):
  - Unnumbered order-$243$ lemma (lines 65–67): `subgroup_order_243_classification`
    (supported by `order_27_cond_classification` and `order_81_cond_classification`).
  - Elimination of higher modular $p$-groups (lines 78, 92):
    `modular_prime_add_three_le_deltaCD_of_pos`.
  -  (lines 87–93):
    `four_le_deltaCD_of_isPGroup_three_not_isMulCommutative`,
    `nonempty_mulEquiv_modular_three_zero_of_deltaCD_eq_four`,
    `deltaCD_ge_four_and_eq_four_iff_of_isPGroup_three`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2211_14910

open scoped Pointwise commutatorElement

/-! ### 1. Witness Lower Bound for Higher Modular Maximal-Cyclic $p$-Groups -/

section HigherModularBound

/-- For every prime $p$ and every $m > 0$, the modular maximal-cyclic group
`ModularMaximalCyclicGroup p m` of order $p^{m+3}$ satisfies
$p + 3 \le \delta_{\mathcal{CD}}(\mathrm{Mod}_{p, m})$: its center has order $p^{m+1} \ge p^2$, so
$\bot$, all $p + 1$ subgroups of order $p$, and the non-central subgroup
$[\mathrm{Mod}_{p, m}, \mathrm{Mod}_{p, m}] \sqcup \langle s \rangle$ of order $p^2$ all lie
outside $\mathcal{CD}(\mathrm{Mod}_{p, m})$. -/
theorem modular_prime_add_three_le_deltaCD_of_pos {p m : ℕ} [Fact p.Prime] (hm : 0 < m) :
    p + 3 ≤ deltaCD (ModularMaximalCyclicGroup p m) := by
  have hp : p.Prime := Fact.out
  let G := ModularMaximalCyclicGroup p m
  have : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp (by
    rw [ModularMaximalCyclicGroup.nat_card]; exact one_lt_pow₀ hp.one_lt (by omega))
  have hZ_card : Nat.card ↥(Subgroup.center G) = p ^ (m + 1) :=
    ModularMaximalCyclicGroup.natCard_center hp m
  have hp2_le_Z : p ^ 2 ≤ Nat.card ↥(Subgroup.center G) := by
    rw [hZ_card]; exact Nat.pow_le_pow_right hp.pos (by omega)
  let C : Subgroup G := commutator G
  let S : Subgroup G := (SemidirectProduct.inr : Multiplicative (ZMod p) →* G).range
  have hC_card : Nat.card C = p := ModularMaximalCyclicGroup.natCard_commutator hp m
  have hS_card : Nat.card S = p := by
    let eS : Multiplicative (ZMod p) ≃* S :=
      MulEquiv.ofBijective SemidirectProduct.inr.rangeRestrict
        ⟨fun x y h ↦ SemidirectProduct.inr_injective (congrArg Subtype.val h),
          SemidirectProduct.inr.rangeRestrict_surjective⟩
    rw [← Nat.card_congr eS.toEquiv, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hSC_disj : S ⊓ C = ⊥ := by
    rw [eq_bot_iff]
    rintro g ⟨⟨y, rfl⟩, hgC⟩
    have hgC' : (SemidirectProduct.inr y : ModularMaximalCyclicGroup p m) ∈
        commutator (ModularMaximalCyclicGroup p m) := hgC
    rw [ModularMaximalCyclicGroup.commutator_eq_zpowers,
      SplitMetacyclicGroup.mem_zpowers_inl_ofAdd_iff] at hgC'
    obtain ⟨i, hi⟩ := hgC'
    have hy : y = 1 := by
      have hr := congrArg SemidirectProduct.right hi
      simpa only [SemidirectProduct.right_inr, SemidirectProduct.right_inl] using hr
    rw [hy, map_one]
    exact Subgroup.one_mem ⊥
  let E : Subgroup G := S ⊔ C
  have hE_card : Nat.card E = p ^ 2 := by
    have hC_norm : C.Normal := inferInstance
    have hperm : (S : Set G) * (C : Set G) = ((S ⊔ C : Subgroup G) : Set G) :=
      (Subgroup.coe_mul_of_left_le_normalizer_right S C
        (le_top.trans_eq (Subgroup.normalizer_eq_top_iff.mpr hC_norm).symm)).symm
    have hmul := (Subgroup.card_mul_card_eq_card_sup_mul_card_inf_iff S C).mpr hperm
    rw [hSC_disj, Subgroup.card_bot, mul_one, hS_card, hC_card, ← sq] at hmul
    exact hmul.symm
  have hbot_notCD : ¬ (⊥ : Subgroup G).IsChermakDelgado :=
    not_isChermakDelgado_bot_of_isPGroup hp (ModularMaximalCyclicGroup.isPGroup p m)
  have hordp_notCD : ∀ H : Subgroup G, Nat.card H = p → ¬ H.IsChermakDelgado :=
    fun H hHp hCD ↦ by
      have hle := Subgroup.card_le_of_le (center_le_of_isChermakDelgado hCD)
      rw [hHp] at hle
      have := hp.two_le
      nlinarith
  have hE_notCD : ¬ E.IsChermakDelgado := fun hCD ↦ by
    have hZE_eq : Subgroup.center G = E :=
      Subgroup.eq_of_le_of_card_ge (center_le_of_isChermakDelgado hCD)
        (by rw [hE_card]; exact hp2_le_Z)
    have hs_mem : (SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod p)) : G) ∈
        Subgroup.center G := by
      rw [hZE_eq]
      exact Subgroup.mem_sup_left ⟨Multiplicative.ofAdd 1, rfl⟩
    have hs_mem' : (SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod p)) :
        ModularMaximalCyclicGroup p m) ∈ Subgroup.center (ModularMaximalCyclicGroup p m) := hs_mem
    rw [ModularMaximalCyclicGroup.center_eq_zpowers hp m,
      SplitMetacyclicGroup.mem_zpowers_inl_ofAdd_iff] at hs_mem'
    obtain ⟨i, hi⟩ := hs_mem'
    have hr := congrArg SemidirectProduct.right hi
    simp only [SemidirectProduct.right_inr, SemidirectProduct.right_inl] at hr
    exact one_ne_zero (Multiplicative.ofAdd.injective hr)
  have hfinSub : Finite (Subgroup G) :=
    Finite.of_injective (fun H : Subgroup G ↦ (H : Set G)) SetLike.coe_injective
  let gTwo : Fin 2 → {H : Subgroup G // ¬ H.IsChermakDelgado}
    | 0 => ⟨⊥, hbot_notCD⟩
    | 1 => ⟨E, hE_notCD⟩
  have hg0 : Nat.card (gTwo 0).1 = 1 := Subgroup.card_bot
  have hg1 : Nat.card (gTwo 1).1 = p ^ 2 := hE_card
  have hp_gt1 : 1 < p := hp.one_lt
  have hp_lt_p2 : p < p ^ 2 := by nlinarith
  have hgTwo_ne_p : ∀ i, Nat.card (gTwo i).1 ≠ p := fun i ↦ by
    fin_cases i
    · rw [hg0]; omega
    · rw [hg1]; omega
  have hgTwo_inj : Function.Injective gTwo := fun i₁ i₂ heq ↦ by
    have hc := congrArg (fun K : {H : Subgroup G // ¬ H.IsChermakDelgado} ↦ Nat.card K.1) heq
    fin_cases i₁ <;> fin_cases i₂ <;> try rfl
    all_goals simp only [Fin.zero_eta, Fin.mk_one, hg0, hg1] at hc; omega
  let f : {H : Subgroup G // Nat.card H = p} ⊕ Fin 2 →
      {H : Subgroup G // ¬ H.IsChermakDelgado} :=
    Sum.elim (fun H ↦ ⟨H.1, hordp_notCD H.1 H.2⟩) gTwo
  have hf_inj : Function.Injective f := by
    rintro (⟨H₁, h₁⟩ | i₁) (⟨H₂, h₂⟩ | i₂) heq
    · exact congrArg Sum.inl (Subtype.ext (Subtype.mk.inj heq))
    · exact absurd (congrArg (fun K : Subgroup G ↦ Nat.card K) (Subtype.mk.inj heq).symm |>.trans
        h₁) (hgTwo_ne_p i₂)
    · exact absurd (congrArg (fun K : Subgroup G ↦ Nat.card K) (Subtype.mk.inj heq) |>.trans h₂)
        (hgTwo_ne_p i₁)
    · exact congrArg Sum.inr (hgTwo_inj heq)
  have hle := Nat.card_le_card_of_injective f hf_inj
  rw [Nat.card_sum, modular_natCard_order_prime_subgroups hp (Or.inr hm), Nat.card_fin,
    ← deltaCD_def] at hle
  omega

end HigherModularBound

/-! ### 2. Classification of Groups of Orders $27$ and $81$ under the Subgroup Conditions -/

section SmallThreeGroups

private lemma isMulCommutative_congr_equiv {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    IsMulCommutative G ↔ IsMulCommutative H :=
  ⟨fun _ ↦ ⟨⟨fun a b ↦ e.symm.injective (by rw [map_mul, map_mul, mul_comm'])⟩⟩,
   fun _ ↦ ⟨⟨fun a b ↦ e.injective (by rw [map_mul, map_mul, mul_comm'])⟩⟩⟩

private lemma comm_rank_le_two_three_pow {K : Type*} [Group K] [IsMulCommutative K] {n : ℕ}
    (hn : 2 ≤ n) (hcard : Nat.card K = 3 ^ n)
    (hord3 : Nat.card {H : Subgroup K // Nat.card H = 3} ≤ 4) :
    Nonempty (K ≃* Multiplicative (ZMod (3 ^ n))) ∨
      ∃ b a : ℕ, 1 ≤ b ∧ b ≤ a ∧ b + a = n ∧
        Nonempty (K ≃* Multiplicative (ZMod (3 ^ a)) × Multiplicative (ZMod (3 ^ b))) := by
  let _ : CommGroup K := { mul_comm := mul_comm' }
  have : Finite K := Nat.finite_of_card_ne_zero (by rw [hcard]; positivity)
  have : Nontrivial K := Finite.one_lt_card_iff_nontrivial.mp (by
    rw [hcard]; exact one_lt_pow₀ (by decide : 1 < 3) (by omega))
  by_cases hcyc : IsCyclic K
  · left
    have hinvK : CommGroup.invariantFactors K = [3 ^ n] := by
      rw [CommGroup.invariantFactors_eq_singleton_card_of_isCyclic, hcard]
    have : NeZero (3 ^ n) := ⟨pow_ne_zero _ (by decide)⟩
    have : Nontrivial (Multiplicative (ZMod (3 ^ n))) :=
      Finite.one_lt_card_iff_nontrivial.mp (by
        rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
        exact one_lt_pow₀ (by decide : 1 < 3) (by omega))
    have hinvZ : CommGroup.invariantFactors (Multiplicative (ZMod (3 ^ n))) = [3 ^ n] := by
      rw [CommGroup.invariantFactors_eq_singleton_card_of_isCyclic,
        Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
    exact CommGroup.nonempty_mulEquiv_iff_invariantFactors_eq.mpr (hinvK.trans hinvZ.symm)
  · right
    set d := CommGroup.invariantFactors K
    have hd := CommGroup.isInvariantFactorChain_invariantFactors K
    have hlen2 : 2 ≤ d.length := by
      by_contra hlt; dsimp only [d] at hlt
      exact hcyc (CommGroup.isCyclic_iff_length_invariantFactors_le_one.mpr (by omega))
    have hd_prod : d.prod = 3 ^ n := (CommGroup.prod_invariantFactors K).trans hcard
    have he_ex : ∀ i : Fin d.length, ∃ e : ℕ, 1 ≤ e ∧ d[i] = 3 ^ e := fun i ↦ by
      obtain ⟨e, -, he⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp
        (hd_prod ▸ List.dvd_prod (List.getElem_mem i.2))
      have hgt1 := hd.one_lt (List.getElem_mem i.2)
      have he1 : 1 ≤ e := by
        by_contra he0
        have : e = 0 := by omega
        subst this; rw [pow_zero] at he; rw [he] at hgt1; omega
      exact ⟨e, he1, he⟩
    let e : Fin d.length → ℕ := fun i ↦ (he_ex i).choose
    have he_pos : ∀ i, 1 ≤ e i := fun i ↦ (he_ex i).choose_spec.1
    have he_eq : ∀ i, d[i] = 3 ^ e i := fun i ↦ (he_ex i).choose_spec.2
    obtain ⟨eInv⟩ := CommGroup.nonempty_mulEquiv_invariantFactors K
    let eK : K ≃* ∀ i : Fin d.length, Multiplicative (ZMod (3 ^ e i)) := eInv.trans
      { toFun := fun f i ↦ Multiplicative.ofAdd (ZMod.ringEquivCongr (he_eq i)
          (Multiplicative.toAdd (f i)))
        invFun := fun f i ↦ Multiplicative.ofAdd ((ZMod.ringEquivCongr (he_eq i)).symm
          (Multiplicative.toAdd (f i)))
        left_inv := fun f ↦ funext fun i ↦ Multiplicative.toAdd.injective (by simp)
        right_inv := fun f ↦ funext fun i ↦ Multiplicative.toAdd.injective (by simp)
        map_mul' := fun f g ↦ funext fun i ↦ Multiplicative.toAdd.injective (by simp) }
    have hlen_le : d.length ≤ 2 := by
      by_contra hgt
      have hlt := prime_add_one_lt_natCard_order_prime_subgroups_pi Nat.prime_three
        (by omega) e he_pos
      rw [← natCard_order_prime_subgroups_congr eK 3] at hlt
      omega
    have hlen_eq : (CommGroup.invariantFactors K).length = 2 := by
      dsimp only [d] at hlen2 hlen_le; omega
    rcases hd_list : CommGroup.invariantFactors K with _ | ⟨u, _ | ⟨v, _ | _⟩⟩
    · simp [hd_list] at hlen_eq
    · simp [hd_list] at hlen_eq
    · obtain ⟨hu1, huv, hv_chain⟩ := AddCommGroup.isInvariantFactorChain_cons_cons_iff.mp
        (hd_list ▸ CommGroup.isInvariantFactorChain_invariantFactors K)
      have hv1 : 1 < v := AddCommGroup.isInvariantFactorChain_singleton_iff.mp hv_chain
      have hprod_uv : u * v = 3 ^ n := by
        simpa [hd_list] using (CommGroup.prod_invariantFactors K).trans hcard
      obtain ⟨b, -, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp ⟨v, hprod_uv.symm⟩
      obtain ⟨a, -, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp
        ⟨3 ^ b, by rw [mul_comm]; exact hprod_uv.symm⟩
      have hb1 : 1 ≤ b := by
        by_contra hb0; have : b = 0 := by omega
        subst this; omega
      have ha1 : 1 ≤ a := by
        by_contra ha0; have : a = 0 := by omega
        subst this; omega
      have hba : b ≤ a := (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 3)).mp huv
      have hsum : b + a = n :=
        Nat.pow_right_injective (by decide : 2 ≤ 3)
          (show 3 ^ (b + a) = 3 ^ n by rw [pow_add]; exact hprod_uv)
      obtain ⟨eUV⟩ := (CommGroup.invariantFactors_eq_iff.mp hd_list).2
      let eProd : (∀ i : Fin [3 ^ b, 3 ^ a].length, Multiplicative (ZMod [3 ^ b, 3 ^ a][i])) ≃*
          Multiplicative (ZMod (3 ^ a)) × Multiplicative (ZMod (3 ^ b)) :=
        { toFun := fun f ↦ (f ⟨1, by simp⟩, f ⟨0, by simp⟩)
          invFun := fun p i ↦ match i with | ⟨0, _⟩ => p.2 | ⟨1, _⟩ => p.1
          left_inv := fun f ↦ funext fun ⟨i, hi⟩ ↦ by
            rcases i with _ | _ | i <;> [rfl; rfl; simp at hi]
          right_inv := fun ⟨_, _⟩ ↦ rfl
          map_mul' := fun _ _ ↦ rfl }
      exact ⟨b, a, hb1, hba, hsum, ⟨eUV.trans eProd⟩⟩
    · simp [hd_list] at hlen_eq

private lemma order_81_no_cyclic_maximal_absurd {K : Type*} [Group K] [Finite K]
    (hcard : Nat.card K = 81) (hnc : ¬ IsMulCommutative K)
    (hord3 : Nat.card {H : Subgroup K // Nat.card H = 3} ≤ 4)
    (hcond2 : ∃ Z : Subgroup K, Z ≤ Subgroup.center K ∧ Nat.card Z = 3 ∧
      Nat.card {H : Subgroup K // 9 ≤ Nat.card H ∧ ¬ Z < H} = 0)
    (htop : (⊤ : Subgroup K).IsChermakDelgado)
    (hno_cyc : ¬ ∃ M : Subgroup K, IsCyclic M ∧ M.index = 3) :
    False := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hK4 : Nat.card K = 3 ^ 4 := by omega
  obtain ⟨A, k, _, _, hAC, hAk, h2n⟩ :=
    IsPGroup.exists_normal_isMulCommutative_natCard_eq_pow_two_mul_le (p := 3) (n := 4) hK4
  have hk3 : 3 ≤ k := by
    by_contra hlt; interval_cases k <;> omega
  have hA27 : 27 ≤ Nat.card A := by
    rw [hAk]
    calc 27 = 3 ^ 3 := by decide
      _ ≤ 3 ^ k := Nat.pow_le_pow_right (by decide) hk3
  have htop_ge : A.chermakDelgadoMeasure ≤ (⊤ : Subgroup K).chermakDelgadoMeasure :=
    Subgroup.isChermakDelgado_iff_forall_le.mp htop A
  rw [Subgroup.chermakDelgadoMeasure_def, hAC, Subgroup.chermakDelgadoMeasure_top, hcard] at htop_ge
  have hZ_ge9 : 9 ≤ Nat.card ↥(Subgroup.center K) := by nlinarith
  obtain ⟨c, hc_le, hc_eq⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp
    (hK4 ▸ (Subgroup.center K).card_subgroup_dvd_card)
  have hc_ge2 : 2 ≤ c := by
    by_contra hlt; interval_cases c <;> omega
  have hq_mul := Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.center K)
  have hc_eq2 : c = 2 := by
    by_contra hc_ne
    have hc34 : c = 3 ∨ c = 4 := by omega
    rcases hc34 with rfl | rfl
    · have hq3 : Nat.card (K ⧸ Subgroup.center K) = 3 := by rw [hcard, hc_eq] at hq_mul; omega
      have : IsCyclic (K ⧸ Subgroup.center K) := isCyclic_of_prime_card hq3
      exact hnc
        ((QuotientGroup.mk' (Subgroup.center K)).isMulCommutative_of_isCyclic_of_ker_le_center
          (QuotientGroup.ker_mk' _).le)
    · have hZ_top : Subgroup.center K = ⊤ :=
        (Subgroup.center K).card_eq_iff_eq_top.mp (by rw [hc_eq, hcard]; decide)
      exact hnc ⟨⟨fun x y ↦ Subgroup.mem_center_iff.mp (hZ_top ▸ Subgroup.mem_top y) x⟩⟩
  have hZ_card : Nat.card ↥(Subgroup.center K) = 9 := by rw [hc_eq, hc_eq2]; decide
  have hQ_card : Nat.card (K ⧸ Subgroup.center K) = 3 ^ 2 := by
    rw [hcard, hZ_card] at hq_mul; omega
  have hQ_comm : IsMulCommutative (K ⧸ Subgroup.center K) :=
    IsPGroup.isMulCommutative_of_card_eq_prime_sq hQ_card
  have hcomm_le_Z : commutator K ≤ Subgroup.center K :=
    (Subgroup.Normal.quotient_commutative_iff_commutator_le).mp hQ_comm
  have hQ_ncyc : ¬ IsCyclic (K ⧸ Subgroup.center K) := fun hcycQ ↦
    hnc ((QuotientGroup.mk' (Subgroup.center K)).isMulCommutative_of_isCyclic_of_ker_le_center
      (QuotientGroup.ker_mk' _).le)
  have hcube_Z : ∀ g : K, g ^ 3 ∈ Subgroup.center K := fun g ↦ by
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow]
    set q : K ⧸ Subgroup.center K := QuotientGroup.mk g
    obtain ⟨r, hr_le, hr⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp
      (hQ_card ▸ orderOf_dvd_natCard q)
    have hr1 : r ≤ 1 := by
      by_contra hgt
      have hr2 : r = 2 := by omega
      exact hQ_ncyc (isCyclic_of_orderOf_eq_card q (by rw [hr, hr2, hQ_card]))
    exact orderOf_dvd_iff_pow_eq_one.mp (hr ▸ by simpa using Nat.pow_dvd_pow 3 hr1)
  have hpow9 : ∀ g : K, g ^ 9 = 1 := fun g ↦ by
    obtain ⟨r, hr_le, hr⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp
      (hK4 ▸ orderOf_dvd_natCard g)
    have hr2 : r ≤ 2 := by
      by_contra hgt
      rcases (show r = 3 ∨ r = 4 by omega) with rfl | rfl
      · let M : Subgroup K := Subgroup.zpowers g
        have hM_card : Nat.card M = 27 := by rw [Nat.card_zpowers, hr]; decide
        have hM_idx : M.index = 3 := by
          have hmul := M.card_mul_index
          rw [hM_card, hcard] at hmul; omega
        exact hno_cyc ⟨M, inferInstance, hM_idx⟩
      · have : IsCyclic K := isCyclic_of_orderOf_eq_card g (by rw [hr, hcard]; decide)
        exact hnc IsCyclic.isMulCommutative
    exact orderOf_dvd_iff_pow_eq_one.mp (hr ▸ Nat.pow_dvd_pow 3 hr2)
  have hmul_cube : ∀ a b : K, (a * b) ^ 3 = a ^ 3 * b ^ 3 := fun a b ↦ by
    have hba_Z : ⁅b, a⁆ ∈ Subgroup.center K :=
      hcomm_le_Z (_root_.commutator_def K ▸
        Subgroup.commutator_mem_commutator (Subgroup.mem_top b) (Subgroup.mem_top a))
    have ha_c : Commute a ⁅b, a⁆ := Subgroup.mem_center_iff.mp hba_Z a
    have hb_c : Commute b ⁅b, a⁆ := Subgroup.mem_center_iff.mp hba_Z b
    have hba_cube : ⁅b, a⁆ ^ 3 = 1 := by
      rw [hb_c.commutatorElement_pow_left 3]
      exact commutatorElement_eq_one_iff_mul_comm.mpr
        (Subgroup.mem_center_iff.mp (hcube_Z b) a).symm
    rw [ha_c.mul_pow_eq_pow_mul_pow_mul_commutatorElement_pow_choose_two hb_c 3,
      show (3 : ℕ).choose 2 = 3 by decide, hba_cube, mul_one]
  obtain ⟨Z, _, hZ3, hZ_cond⟩ := hcond2
  have hfinSubK : Finite (Subgroup K) :=
    Finite.of_injective (fun H : Subgroup K ↦ (H : Set K)) SetLike.coe_injective
  have : Finite {H : Subgroup K // 9 ≤ Nat.card H ∧ ¬ Z < H} := Subtype.finite
  have hZ_lt_all : ∀ H : Subgroup K, 9 ≤ Nat.card H → Z < H := fun H hH9 ↦ by
    by_contra hnot
    exact (Finite.card_eq_zero_iff.mp hZ_cond).false ⟨H, hH9, hnot⟩
  have hcube_mem_Z : ∀ g : K, g ^ 3 ∈ Z := fun g ↦ by
    by_cases hg3 : g ^ 3 = 1
    · exact hg3 ▸ Z.one_mem
    · obtain ⟨r, hr_le, hr⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp
        (orderOf_dvd_of_pow_eq_one (show g ^ (3 ^ 2) = 1 from hpow9 g))
      have hr2 : r = 2 := by
        by_contra hr_ne
        exact hg3 (orderOf_dvd_iff_pow_eq_one.mp
          (hr ▸ by simpa using Nat.pow_dvd_pow 3 (by omega : r ≤ 1)))
      have hord_g : orderOf g = 9 := by rw [hr, hr2]; decide
      have hZ_le_g : Z ≤ Subgroup.zpowers g :=
        (hZ_lt_all (Subgroup.zpowers g) (by rw [Nat.card_zpowers, hord_g])).le
      have hZ_le_g3 : Z ≤ Subgroup.zpowers (g ^ 3) := fun z hz ↦ by
        obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hZ_le_g hz)
        have hz_pow : (g ^ m) ^ 3 = 1 := by
          have hsub : (⟨g ^ m, hz⟩ : Z) ^ Nat.card Z = 1 := pow_card_eq_one'
          rw [hZ3] at hsub
          exact congrArg Subtype.val hsub
        rw [← zpow_natCast, ← zpow_mul] at hz_pow
        have hdvd9 : (9 : ℤ) ∣ m * 3 := by
          rw [← Nat.cast_ofNat, ← hord_g]
          exact orderOf_dvd_iff_zpow_eq_one.mpr hz_pow
        obtain ⟨q, hq⟩ := hdvd9
        have hm_eq : m = ((3 : ℕ) : ℤ) * q := by omega
        exact Subgroup.mem_zpowers_iff.mpr ⟨q, by rw [hm_eq, zpow_mul, zpow_natCast]⟩
      have hcard_g3 : Nat.card (Subgroup.zpowers (g ^ 3)) = 3 := by
        rw [Nat.card_zpowers]
        exact orderOf_eq_prime (by rw [← pow_mul]; exact hpow9 g) hg3
      have hZ_eq : Z = Subgroup.zpowers (g ^ 3) :=
        Subgroup.eq_of_le_of_card_ge hZ_le_g3 (by rw [hcard_g3, hZ3])
      exact hZ_eq ▸ Subgroup.mem_zpowers (g ^ 3)
  let φ : K →* Z :=
    { toFun := fun g ↦ ⟨g ^ 3, hcube_mem_Z g⟩
      map_one' := Subtype.ext (one_pow 3)
      map_mul' := fun a b ↦ Subtype.ext (hmul_cube a b) }
  have hrange_le : Nat.card φ.range ≤ 3 := by
    have hdvd := φ.range.card_subgroup_dvd_card
    rw [hZ3] at hdvd
    exact Nat.le_of_dvd (by decide) hdvd
  have hker_mul : Nat.card φ.ker * Nat.card φ.range = 81 := by
    rw [← Subgroup.index_ker, φ.ker.card_mul_index, hcard]
  have hker_ge27 : 27 ≤ Nat.card φ.ker := by nlinarith
  have hker_exp : ∀ x : φ.ker, x ^ 3 = 1 := fun x ↦ by
    have hx : φ x.1 = 1 := MonoidHom.mem_ker.mp x.2
    exact Subtype.ext (congrArg (Subtype.val : Z → K) hx)
  have hker_pow_card : Nat.card {x : φ.ker // x ^ 3 = 1} = Nat.card φ.ker :=
    Nat.card_congr (Equiv.subtypeUnivEquiv hker_exp)
  have hker_eq := natCard_pow_prime_eq_one_eq φ.ker Nat.prime_three
  rw [hker_pow_card] at hker_eq
  have hker_ord3 : 13 ≤ Nat.card {H : Subgroup φ.ker // Nat.card H = 3} := by omega
  have hle_K :=
    natCard_order_prime_subgroups_le_of_injective φ.ker.subtype φ.ker.subtype_injective 3
  omega

/-- Every group $K$ of cardinality $27$ possessing at most $4$ subgroups of cardinality $3$ is
isomorphic to $C_{27}$, $C_9 \times C_3$, or `ModularMaximalCyclicGroup 3 0`. -/
theorem order_27_cond_classification {K : Type*} [Group K] (hcard : Nat.card K = 27)
    (hord3 : Nat.card {H : Subgroup K // Nat.card H = 3} ≤ 4) :
    Nonempty (K ≃* Multiplicative (ZMod 27)) ∨
      Nonempty (K ≃* Multiplicative (ZMod 9) × Multiplicative (ZMod 3)) ∨
      Nonempty (K ≃* ModularMaximalCyclicGroup 3 0) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hcard_pow : Nat.card K = 3 ^ 3 := by omega
  by_cases hcomm : IsMulCommutative K
  · rcases comm_rank_le_two_three_pow (by decide : 2 ≤ 3) hcard_pow hord3 with
      hC | ⟨b, a, hb1, hba, hsum, ⟨e⟩⟩
    · exact Or.inl hC
    · obtain ⟨rfl, rfl⟩ : b = 1 ∧ a = 2 := by omega
      exact Or.inr (Or.inl ⟨e⟩)
  · rcases nonempty_mulEquiv_heisenberg_or_modular_of_card_eq_prime_cube (p := 3) (by decide)
        hcard_pow hcomm with hH | hMod
    · exfalso
      obtain ⟨eH⟩ := hH
      let H₃ := TauCeti.HeisenbergGroup (ZMod 3)
      have hpow_card : Nat.card {x : H₃ // x ^ 3 = 1} = 27 := by
        rw [Nat.card_congr
          (Equiv.subtypeUnivEquiv (TauCeti.HeisenbergGroup.pow_eq_one_of_odd (by decide))),
          natCard_heisenbergGroup_zmod_three_eq]
      have hH₃_eq := natCard_pow_prime_eq_one_eq H₃ Nat.prime_three
      rw [hpow_card, ← natCard_order_prime_subgroups_congr eH 3] at hH₃_eq
      omega
    · exact Or.inr (Or.inr hMod)

/-- Every finite group $K$ of cardinality $81$ possessing at most $4$ subgroups of cardinality $3$,
a central subgroup $Z \le Z(K)$ of cardinality $3$ strictly contained in every subgroup of
cardinality $\ge 9$, and $\top \in \mathcal{CD}(K)$ is isomorphic to $C_{81}$,
$C_{27} \times C_3$, or `ModularMaximalCyclicGroup 3 1`. -/
theorem order_81_cond_classification {K : Type*} [Group K] [Finite K] (hcard : Nat.card K = 81)
    (hord3 : Nat.card {H : Subgroup K // Nat.card H = 3} ≤ 4)
    (hcond2 : ∃ Z : Subgroup K, Z ≤ Subgroup.center K ∧ Nat.card Z = 3 ∧
      Nat.card {H : Subgroup K // 9 ≤ Nat.card H ∧ ¬ Z < H} = 0)
    (htop : (⊤ : Subgroup K).IsChermakDelgado) :
    Nonempty (K ≃* Multiplicative (ZMod 81)) ∨
      Nonempty (K ≃* Multiplicative (ZMod 27) × Multiplicative (ZMod 3)) ∨
      Nonempty (K ≃* ModularMaximalCyclicGroup 3 1) := by
  have hcard_pow : Nat.card K = 3 ^ 4 := by omega
  by_cases hcomm : IsMulCommutative K
  · rcases comm_rank_le_two_three_pow (by decide : 2 ≤ 4) hcard_pow hord3 with
      hC | ⟨b, a, hb1, hba, hsum, ⟨e⟩⟩
    · exact Or.inl hC
    · rcases (show (b = 1 ∧ a = 3) ∨ (b = 2 ∧ a = 2) by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨e⟩)
      · exfalso
        obtain ⟨Z, -, hZ3, hZ_cond⟩ := hcond2
        have : Finite (Subgroup K) :=
          Finite.of_injective (fun H : Subgroup K ↦ (H : Set K)) SetLike.coe_injective
        have : Finite {H : Subgroup K // 9 ≤ Nat.card H ∧ ¬ Z < H} := Subtype.finite
        let f₁ := e.symm.toMonoidHom.comp
          (MonoidHom.inl (Multiplicative (ZMod 9)) (Multiplicative (ZMod 9)))
        let f₂ := e.symm.toMonoidHom.comp
          (MonoidHom.inr (Multiplicative (ZMod 9)) (Multiplicative (ZMod 9)))
        have hf₁_inj : Function.Injective f₁ :=
          e.symm.injective.comp fun _ _ h ↦ (Prod.mk.inj h).1
        have hf₂_inj : Function.Injective f₂ :=
          e.symm.injective.comp fun _ _ h ↦ (Prod.mk.inj h).2
        have hcard1 : Nat.card f₁.range = 9 := by
          let e₁ := MulEquiv.ofBijective f₁.rangeRestrict
            ⟨fun x y h ↦ hf₁_inj (congrArg Subtype.val h), f₁.rangeRestrict_surjective⟩
          rw [← Nat.card_congr e₁.toEquiv, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
        have hcard2 : Nat.card f₂.range = 9 := by
          let e₂ := MulEquiv.ofBijective f₂.rangeRestrict
            ⟨fun x y h ↦ hf₂_inj (congrArg Subtype.val h), f₂.rangeRestrict_surjective⟩
          rw [← Nat.card_congr e₂.toEquiv, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
        have hZ1 : Z < f₁.range := by
          by_contra hnot
          exact (Finite.card_eq_zero_iff.mp hZ_cond).false ⟨f₁.range, hcard1.ge, hnot⟩
        have hZ2 : Z < f₂.range := by
          by_contra hnot
          exact (Finite.card_eq_zero_iff.mp hZ_cond).false ⟨f₂.range, hcard2.ge, hnot⟩
        have hdisj : f₁.range ⊓ f₂.range = ⊥ := by
          rw [eq_bot_iff]
          rintro k ⟨⟨x, rfl⟩, ⟨y, hk⟩⟩
          have hxy : (x, (1 : Multiplicative (ZMod 9))) = (1, y) := e.symm.injective hk.symm
          have hx1 : x = 1 := (Prod.mk.inj hxy).1
          rw [hx1, map_one]
          exact Subgroup.one_mem ⊥
        have hZ_le_bot : Z ≤ ⊥ := hdisj ▸ le_inf hZ1.le hZ2.le
        have hZ_le1 := Subgroup.card_le_of_le hZ_le_bot
        rw [Subgroup.card_bot] at hZ_le1
        omega
  · by_cases hcyc : ∃ M : Subgroup K, IsCyclic M ∧ M.index = 3
    · exact Or.inr (Or.inr (nonempty_mulEquiv_modular_of_isCoatom_isCyclic_odd Nat.prime_three
        (by decide) (by decide : 2 ≤ 3) hcard_pow hcomm hcyc))
    · exact False.elim (order_81_no_cyclic_maximal_absurd hcard hcomm hord3 hcond2 htop hcyc)

end SmallThreeGroups

/-! ### 3. Order-$243$ Subgroups and Main Nonabelian $3$-Group Classification (`thm: lt53`) -/

section ThreeGroupClassification

private lemma subgroup_three_pow_classification {G : Type*} [Group G] [Finite G]
    (h3G : IsPGroup 3 G) (hnc : ¬ IsMulCommutative G) (hdelta : deltaCD G = 4) :
    ∀ {k : ℕ}, 3 ≤ k → ∀ (K : Subgroup G), Nat.card K = 3 ^ k →
      Nonempty (K ≃* Multiplicative (ZMod (3 ^ k))) ∨
        Nonempty (K ≃* Multiplicative (ZMod (3 ^ (k - 1))) × Multiplicative (ZMod 3)) ∨
        Nonempty (K ≃* ModularMaximalCyclicGroup 3 (k - 3)) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  intro k hk
  induction k with
  | zero => omega
  | succ m ih =>
    intro K hK
    rcases (show m = 2 ∨ m = 3 ∨ 4 ≤ m by omega) with rfl | rfl | hm4
    · exact order_27_cond_classification hK
        (lt5_conds_one Nat.prime_three hdelta.le K)
    · have hK_ne : K ≠ ⊥ := fun hb ↦ by rw [hb, Subgroup.card_bot] at hK; omega
      obtain ⟨Z, hZc, hZ3, hZ0⟩ :=
        lt5_conds_two Nat.prime_three h3G hnc (by omega) hdelta.le hK_ne
      have hZ0' : Nat.card {H : Subgroup K // 9 ≤ Nat.card H ∧ ¬ Z < H} = 0 := by
        simpa only [Nat.reducePow, Nat.reduceEqDiff, ↓reduceIte, Nat.le_zero_eq] using hZ0
      have htopK : (⊤ : Subgroup K).IsChermakDelgado :=
        (lt5_conds_three Nat.prime_three h3G hnc (by omega) hdelta.le
          (by omega : 3 ^ 3 ≤ Nat.card K)).1
      exact order_81_cond_classification hK
        (lt5_conds_one Nat.prime_three hdelta.le K) ⟨Z, hZc, hZ3, hZ0'⟩ htopK
    · refine nonempty_mulEquiv_cyclic_or_prod_or_modular_of_coatom_of_odd
        Nat.prime_three (by decide) hm4 hK
        (lt5_conds_one Nat.prime_three hdelta.le K) fun M hM ↦ ?_
      have hK_p : IsPGroup 3 K := h3G.to_subgroup K
      have : Group.IsNilpotent K := hK_p.isNilpotent
      have hM_idx : M.index = 3 := hK_p.isCoatom_iff_index_eq_prime.mp hM
      have hM_card : Nat.card M = 3 ^ m := by
        have hmul := M.card_mul_index
        rw [hM_idx, hK, pow_succ] at hmul
        exact Nat.mul_right_cancel (by decide : 0 < 3) hmul
      let eM : M ≃* M.map K.subtype :=
        M.equivMapOfInjective K.subtype K.subtype_injective
      have hM'_card : Nat.card ↥(M.map K.subtype) = 3 ^ m :=
        (Nat.card_congr eM.symm.toEquiv).trans hM_card
      rcases ih (by omega) (M.map K.subtype) hM'_card with h₁ | h₂ | h₃
      · obtain ⟨e₁⟩ := h₁; exact Or.inl ⟨eM.trans e₁⟩
      · obtain ⟨e₂⟩ := h₂; exact Or.inr (Or.inl ⟨eM.trans e₂⟩)
      · obtain ⟨e₃⟩ := h₃; exact Or.inr (Or.inr ⟨eM.trans e₃⟩)

/-- In any finite nonabelian $3$-group $G$ satisfying $\delta_{\mathcal{CD}}(G) = 4$, every
subgroup $K \le G$ of cardinality $243$ is isomorphic to $C_{243}$, $C_{81} \times C_3$, or
`ModularMaximalCyclicGroup 3 2`. -/
theorem subgroup_order_243_classification {G : Type*} [Group G] [Finite G]
    (h3G : IsPGroup 3 G) (hnc : ¬ IsMulCommutative G) (hdelta : deltaCD G = 4)
    (K : Subgroup G) (hK : Nat.card K = 243) :
    Nonempty (K ≃* Multiplicative (ZMod 243)) ∨
      Nonempty (K ≃* Multiplicative (ZMod 81) × Multiplicative (ZMod 3)) ∨
      Nonempty (K ≃* ModularMaximalCyclicGroup 3 2) :=
  subgroup_three_pow_classification h3G hnc hdelta (k := 5) (by decide) K hK

/-- Every finite nonabelian $3$-group $G$ satisfies $4 \le \delta_{\mathcal{CD}}(G)$. -/
theorem four_le_deltaCD_of_isPGroup_three_not_isMulCommutative {G : Type*} [Group G] [Finite G]
    (h3G : IsPGroup 3 G) (hnc : ¬ IsMulCommutative G) :
    4 ≤ deltaCD G := by
  have hgt1 : 1 < Nat.card {H : Subgroup G // Nat.card H = 3} := by
    by_contra hle1
    push Not at hle1
    rcases isCyclic_or_nonempty_mulEquiv_quaternion_of_natCard_order_prime_subgroups_le_one
        Nat.prime_three h3G hle1 with hcyc | ⟨h32, -⟩
    · exact hnc IsCyclic.isMulCommutative
    · omega
  have h4 := add_one_le_natCard_order_prime_of_one_lt Nat.prime_three h3G hgt1
  have hle_prime : Nat.card {H : Subgroup G // Nat.card H = 3} ≤
      Nat.card {H : Subgroup G // (Nat.card H).Prime} := by
    have : Finite (Subgroup G) :=
      Finite.of_injective (fun H : Subgroup G ↦ (H : Set G)) SetLike.coe_injective
    exact Nat.card_le_card_of_injective
      (fun H : {H : Subgroup G // Nat.card H = 3} ↦
        ⟨H.1, by rw [H.2]; exact Nat.prime_three⟩)
      (fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
  exact h4.trans (hle_prime.trans (natCard_prime_order_le_deltaCD G))

/-- Every finite nonabelian $3$-group $G$ satisfying $\delta_{\mathcal{CD}}(G) = 4$ is isomorphic
to `ModularMaximalCyclicGroup 3 0` (the extraspecial group of order $27$ and exponent $9$). -/
theorem nonempty_mulEquiv_modular_three_zero_of_deltaCD_eq_four {G : Type*} [Group G] [Finite G]
    (h3G : IsPGroup 3 G) (hnc : ¬ IsMulCommutative G) (hdelta : deltaCD G = 4) :
    Nonempty (G ≃* ModularMaximalCyclicGroup 3 0) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨k, hk_card⟩ := IsPGroup.iff_card.mp h3G
  have hk3 : 3 ≤ k := by
    by_contra hlt
    interval_cases k
    · rw [pow_zero] at hk_card
      have : Subsingleton G := Finite.card_le_one_iff_subsingleton.mp hk_card.le
      exact hnc inferInstance
    · rw [pow_one] at hk_card
      have : IsCyclic G := isCyclic_of_prime_card hk_card
      exact hnc IsCyclic.isMulCommutative
    · exact hnc (IsPGroup.isMulCommutative_of_card_eq_prime_sq hk_card)
  have htop_card : Nat.card (⊤ : Subgroup G) = 3 ^ k := Subgroup.card_top.trans hk_card
  rcases subgroup_three_pow_classification h3G hnc hdelta hk3 (⊤ : Subgroup G) htop_card with
    h₁ | h₂ | h₃
  · obtain ⟨e₁⟩ := h₁
    exact absurd ((isMulCommutative_congr_equiv (Subgroup.topEquiv.symm.trans e₁)).mpr
      inferInstance) hnc
  · obtain ⟨e₂⟩ := h₂
    exact absurd ((isMulCommutative_congr_equiv (Subgroup.topEquiv.symm.trans e₂)).mpr
      inferInstance) hnc
  · obtain ⟨e₃⟩ := h₃
    let eG : G ≃* ModularMaximalCyclicGroup 3 (k - 3) := Subgroup.topEquiv.symm.trans e₃
    rcases eq_or_lt_of_le hk3 with rfl | hgt3
    · exact ⟨eG⟩
    · exfalso
      have hge := modular_prime_add_three_le_deltaCD_of_pos (p := 3)
        (by omega : 0 < k - 3)
      rw [← deltaCD_congr eG, hdelta] at hge
      omega

/-- For every finite nonabelian $3$-group $G$, $4 \le \delta_{\mathcal{CD}}(G)$, with equality
$\delta_{\mathcal{CD}}(G) = 4$ if and only if $G$ is isomorphic to
`ModularMaximalCyclicGroup 3 0` (the extraspecial group of order $27$ and exponent $9$). -/
theorem deltaCD_ge_four_and_eq_four_iff_of_isPGroup_three {G : Type*} [Group G] [Finite G]
    (h3G : IsPGroup 3 G) (hnc : ¬ IsMulCommutative G) :
    4 ≤ deltaCD G ∧
      (deltaCD G = 4 ↔ Nonempty (G ≃* ModularMaximalCyclicGroup 3 0)) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  refine ⟨four_le_deltaCD_of_isPGroup_three_not_isMulCommutative h3G hnc,
    ⟨nonempty_mulEquiv_modular_three_zero_of_deltaCD_eq_four h3G hnc, fun ⟨e⟩ ↦ ?_⟩⟩
  exact (deltaCD_congr e).trans (modular_deltaCD_zero (p := 3) (by decide))

end ThreeGroupClassification

end Papers.arxiv_2211_14910
