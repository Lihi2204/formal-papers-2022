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

public import PaperLib.GroupTheory.Finite.ChermakDelgado.Interval
public import Mathlib.GroupTheory.Nilpotent
public import Papers.arxiv_2211_14910.Defs
public import TauCeti.GroupTheory.SpecificGroups.Quaternion.Basic

import PaperLib.GroupTheory.Finite.ChermakDelgado.Extremal
import PaperLib.GroupTheory.PGroup.NormalAbelian
import PaperLib.GroupTheory.SpecificGroups.TwoGroupCommutativity

/-!
# Preliminary Results on $\mathcal{CD}(G)$ and $\delta_{\mathcal{CD}}(G)$

Formalization of the preliminary lemmas from Section 2 of Burrell–Cocke–McCulloch
(`arXiv:2211.14910v1`): containment of the center $Z(G)$ in every Chermak–Delgado subgroup,
$p$-group exclusion when $\bot \in \mathcal{CD}(G)$, prime-divisor divisibility for nilpotent
groups, the prime-order subgroup lower bound for $\delta_{\mathcal{CD}}(G)$, and the complete
determination of $\mathcal{CD}(Q_{2^k})$ and $\delta_{\mathcal{CD}}(Q_{2^k})$ for generalized
quaternion $2$-groups $Q_{2^k}$ ($k \ge 3$, represented as `QuaternionGroup (2 ^ (k - 2))`).

## Main declarations

- `Papers.arxiv_2211_14910.center_le_of_isChermakDelgado`: every $H \in \mathcal{CD}(G)$
  contains $Z(G)$.
- `Papers.arxiv_2211_14910.not_isChermakDelgado_bot_of_isPGroup`: in a nontrivial finite
  $p$-group, $\bot \notin \mathcal{CD}(G)$.
- `Papers.arxiv_2211_14910.eq_bot_of_isChermakDelgado_bot_of_isPGroup`,
  `Papers.arxiv_2211_14910.not_isChermakDelgado_bot_of_ne_bot_isPGroup`: McCulloch's $p$-group
  exclusion and its contrapositive.
- `Papers.arxiv_2211_14910.prime_dvd_natCard_of_isNilpotent_isChermakDelgado`: in a finite
  nilpotent group, every prime dividing $\lvert G \rvert$ divides $\lvert H \rvert$ for every
  $H \in \mathcal{CD}(G)$.
- `Papers.arxiv_2211_14910.le_deltaCD_of_card_prime_order`,
  `Papers.arxiv_2211_14910.natCard_prime_order_le_deltaCD`: if $G$ has $m$ subgroups of prime
  order, then $m \le \delta_{\mathcal{CD}}(G)$.
- `Papers.arxiv_2211_14910.natCard_quaternionGroup_two`,
  `Papers.arxiv_2211_14910.deltaCD_quaternionGroup_two`,
  `Papers.arxiv_2211_14910.maxChermakDelgadoMeasure_quaternionGroup_two_pow`,
  `Papers.arxiv_2211_14910.isChermakDelgado_quaternionGroup_two_pow_iff`,
  `Papers.arxiv_2211_14910.natCard_quaternionGroup_two_pow_of_gt`,
  `Papers.arxiv_2211_14910.deltaCD_quaternionGroup_two_pow_of_gt`,
  `Papers.arxiv_2211_14910.four_lt_deltaCD_quaternionGroup_two_pow`,
  `Papers.arxiv_2211_14910.natCard_quaternionGroup_two_pow`: evaluations of $\mathcal{CD}$ and
  $\delta_{\mathcal{CD}}$ on $Q_{2^k}$ ($k \ge 3$).

## Source correspondence

- `main.tex` (lines 72–146, `arXiv:2211.14910v1`):
  - `lem: contain_center` (lines 72–78): `center_le_of_isChermakDelgado`.
  - `cor: p_gp_1_not_in_p` (lines 80–85): `not_isChermakDelgado_bot_of_isPGroup`.
  - `lem: no_p_groups` (lines 89–91): `eq_bot_of_isChermakDelgado_bot_of_isPGroup` (via
    `Group.not_isChermakDelgado_of_isPGroup_of_bot`).
  - `cor: 1_not_in_p` (lines 95–96): `not_isChermakDelgado_bot_of_ne_bot_isPGroup`.
  - `lem:dir_prod` (lines 101–103): `ChermakDelgado.prodOrderIso` and
    `Subgroup.isChermakDelgado_prod_iff` in
    `PaperLib.GroupTheory.Finite.ChermakDelgado.ProductHeight`.
  - `cor: no_p_groups_nil` (lines 107–113): `prime_dvd_natCard_of_isNilpotent_isChermakDelgado`.
  - Subnormality of $\mathcal{CD}(G)$ (lines 115–116): `Subgroup.IsChermakDelgado.isSubnormal` in
    `PaperLib.GroupTheory.Finite.ChermakDelgado.Subnormality`.
  - `lem: order_p_witnesses` (lines 120–128): `le_deltaCD_of_card_prime_order`,
    `natCard_prime_order_le_deltaCD`.
  - `lem: quaternion` (lines 132–135): `natCard_quaternionGroup_two`, `deltaCD_quaternionGroup_two`,
    `maxChermakDelgadoMeasure_quaternionGroup_two_pow`,
    `isChermakDelgado_quaternionGroup_two_pow_iff`, `natCard_quaternionGroup_two_pow_of_gt`,
    `deltaCD_quaternionGroup_two_pow_of_gt`, `four_lt_deltaCD_quaternionGroup_two_pow`,
    `natCard_quaternionGroup_two_pow`.
  - `lem: interval` (lines 143–146): `Subgroup.IsChermakDelgado.isChermakDelgado_subgroup_iff` and
    `ChermakDelgado.intervalOrderIso` in
    `PaperLib.GroupTheory.Finite.ChermakDelgado.Interval`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2211_14910

/-! ### 1. Center Containment, $p$-Group Exclusion, and Nilpotent Divisibility -/

section CorePreliminaries

/-- Every Chermak–Delgado subgroup $H \in \mathcal{CD}(G)$ of a finite group $G$ contains the
center $Z(G)$. -/
theorem center_le_of_isChermakDelgado {G : Type*} [Group G] [Finite G] {H : Subgroup G}
    (hH : H.IsChermakDelgado) : Subgroup.center G ≤ H :=
  (Group.center_le_chermakDelgadoMin G).trans (Group.chermakDelgadoMin_le hH)

/-- In a nontrivial finite $p$-group $G$ ($p$ prime), the trivial subgroup $\bot$ does not belong
to $\mathcal{CD}(G)$. -/
theorem not_isChermakDelgado_bot_of_isPGroup {p : ℕ} {G : Type*} [Group G] [Finite G]
    [Nontrivial G] (hp : p.Prime) (hG : IsPGroup p G) :
    ¬ (⊥ : Subgroup G).IsChermakDelgado := by
  intro hbot
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨z, hz, hord⟩ := hG.exists_mem_inf_center_orderOf_eq_prime (N := ⊤) top_ne_bot
  have hz_bot : z ∈ (⊥ : Subgroup G) := center_le_of_isChermakDelgado hbot hz.2
  rw [Subgroup.mem_bot.mp hz_bot, orderOf_one] at hord
  exact hp.ne_one hord.symm

/-- McCulloch's $p$-group exclusion lemma: if $\bot \in \mathcal{CD}(G)$ in a finite group $G$,
then no nontrivial $p$-subgroup ($p$ prime) belongs to $\mathcal{CD}(G)$. -/
theorem eq_bot_of_isChermakDelgado_bot_of_isPGroup {p : ℕ} {G : Type*} [Group G] [Finite G]
    (hbot : (⊥ : Subgroup G).IsChermakDelgado) (hp : p.Prime) {H : Subgroup G}
    (hH : H.IsChermakDelgado) (hHp : IsPGroup p H) : H = ⊥ := by
  have : Fact p.Prime := ⟨hp⟩
  by_contra hne
  exact Group.not_isChermakDelgado_of_isPGroup_of_bot hbot hHp hne hH

/-- Contrapositive of McCulloch's lemma: if a nontrivial $p$-subgroup ($p$ prime) belongs to
$\mathcal{CD}(G)$, then $\bot \notin \mathcal{CD}(G)$. -/
theorem not_isChermakDelgado_bot_of_ne_bot_isPGroup {p : ℕ} {G : Type*} [Group G] [Finite G]
    (hp : p.Prime) {H : Subgroup G} (hH : H.IsChermakDelgado) (hH_ne : H ≠ ⊥)
    (hHp : IsPGroup p H) : ¬ (⊥ : Subgroup G).IsChermakDelgado :=
  fun hbot ↦ hH_ne (eq_bot_of_isChermakDelgado_bot_of_isPGroup hbot hp hH hHp)

/-- In a finite nilpotent group $G$, every prime $p$ dividing $\lvert G \rvert$ divides
$\lvert H \rvert$ for every Chermak–Delgado subgroup $H \in \mathcal{CD}(G)$. -/
theorem prime_dvd_natCard_of_isNilpotent_isChermakDelgado {G : Type*} [Group G] [Finite G]
    [Group.IsNilpotent G] {p : ℕ} (hp : p.Prime) (hdvd : p ∣ Nat.card G) {H : Subgroup G}
    (hH : H.IsChermakDelgado) : p ∣ Nat.card H :=
  (Group.IsNilpotent.prime_dvd_card_center (hp := ⟨hp⟩) hdvd).trans
    (Subgroup.card_dvd_of_le (center_le_of_isChermakDelgado hH))

end CorePreliminaries

/-! ### 2. Prime-Order Subgroup Witness Bound -/

section PrimeOrderWitnesses

private lemma inf_eq_bot_of_prime_card_ne {G : Type*} [Group G] [Finite G]
    {H₁ H₂ : Subgroup G} (h1 : (Nat.card H₁).Prime) (h2 : (Nat.card H₂).Prime)
    (hne : H₁ ≠ H₂) : H₁ ⊓ H₂ = ⊥ := by
  have hdvd1 : Nat.card ↥(H₁ ⊓ H₂) ∣ Nat.card H₁ := Subgroup.card_dvd_of_le inf_le_left
  rcases h1.eq_one_or_self_of_dvd _ hdvd1 with hc | hc
  · exact Subgroup.eq_bot_of_card_eq _ hc
  · exfalso
    have hle1 : H₁ ≤ H₂ :=
      (Subgroup.eq_of_le_of_card_ge inf_le_left hc.ge) ▸ inf_le_right
    have hdvd2 : Nat.card H₁ ∣ Nat.card H₂ := Subgroup.card_dvd_of_le hle1
    have hcard_eq : Nat.card H₁ = Nat.card H₂ := ((h2.dvd_iff_eq h1.ne_one).mp hdvd2).symm
    exact hne (Subgroup.eq_of_le_of_card_ge hle1 hcard_eq.ge)

/-- If $S$ is a finite set of subgroups of prime order in a finite group $G$, then
$\lvert S \rvert \le \delta_{\mathcal{CD}}(G)$. -/
theorem le_deltaCD_of_card_prime_order {G : Type*} [Group G] [Finite G]
    (S : Finset (Subgroup G)) (hS : ∀ H ∈ S, (Nat.card H).Prime) :
    S.card ≤ deltaCD G := by
  classical
  by_cases hbot : (⊥ : Subgroup G).IsChermakDelgado
  · refine card_le_deltaCD_of_forall_not_isChermakDelgado S fun H hHS hH ↦ ?_
    have hp : (Nat.card H).Prime := hS H hHS
    have hHp : IsPGroup (Nat.card H) H := IsPGroup.of_card (n := 1) (pow_one (Nat.card H)).symm
    have hHbot : H = ⊥ := eq_bot_of_isChermakDelgado_bot_of_isPGroup hbot hp hH hHp
    have hc : Nat.card H = 1 := hHbot ▸ Subgroup.card_bot
    exact hp.ne_one hc
  · by_cases hex : ∃ H₀ ∈ S, H₀.IsChermakDelgado
    · obtain ⟨H₀, hH₀S, hH₀⟩ := hex
      have hbot_not_mem : (⊥ : Subgroup G) ∉ S := fun hmem ↦ by
        have hp := hS ⊥ hmem
        rw [Subgroup.card_bot] at hp
        exact hp.ne_one rfl
      let T : Finset (Subgroup G) := insert ⊥ (S.erase H₀)
      have hT_card : T.card = S.card := by
        have hnot : (⊥ : Subgroup G) ∉ S.erase H₀ :=
          fun h ↦ hbot_not_mem (Finset.mem_of_mem_erase h)
        rw [Finset.card_insert_of_notMem hnot, Finset.card_erase_of_mem hH₀S]
        have hpos : 0 < S.card := Finset.card_pos.mpr ⟨H₀, hH₀S⟩
        omega
      rw [← hT_card]
      refine card_le_deltaCD_of_forall_not_isChermakDelgado T fun H hHT hH ↦ ?_
      rcases Finset.mem_insert.mp hHT with rfl | hHer
      · exact hbot hH
      · obtain ⟨hne, hHS⟩ := Finset.mem_erase.mp hHer
        have hinf_bot : H ⊓ H₀ = ⊥ := inf_eq_bot_of_prime_card_ne (hS H hHS) (hS H₀ hH₀S) hne
        exact hbot (hinf_bot ▸ hH.inf hH₀)
    · push Not at hex
      exact card_le_deltaCD_of_forall_not_isChermakDelgado S hex

/-- In a finite group $G$, the total number of subgroups of prime order is at most
$\delta_{\mathcal{CD}}(G)$. -/
theorem natCard_prime_order_le_deltaCD (G : Type*) [Group G] [Finite G] :
    Nat.card {H : Subgroup G // (Nat.card H).Prime} ≤ deltaCD G := by
  classical
  let instSub : Fintype (Subgroup G) := Fintype.ofFinite (Subgroup G)
  let S : Finset (Subgroup G) := Finset.univ.filter fun H : Subgroup G ↦ (Nat.card H).Prime
  have hcard : Nat.card {H : Subgroup G // (Nat.card H).Prime} = S.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hcard]
  exact le_deltaCD_of_card_prime_order S fun H hH ↦ (Finset.mem_filter.mp hH).2

end PrimeOrderWitnesses

/-! ### 3. Generalized Quaternion $2$-Groups: Common Helpers -/

section QuaternionHelpers

private lemma quaternion_sq_eq_one_mem_center {n : ℕ} (hn : 2 ≤ n) {y : QuaternionGroup n}
    (hy : y ^ 2 = 1) : y ∈ Subgroup.center (QuaternionGroup n) := by
  by_cases hy1 : y = 1
  · exact hy1 ▸ Subgroup.one_mem _
  · have hord : orderOf y = 2 := orderOf_eq_prime hy hy1
    have hya : y = QuaternionGroup.a n := (QuaternionGroup.orderOf_eq_two_iff (by omega)).mp hord
    rw [hya, QuaternionGroup.center_eq_zpowers_a hn]
    exact Subgroup.mem_zpowers _

private lemma quaternion_mem_center_of_notMem_rotations_comm {n : ℕ} (hn : 2 ≤ n)
    {s y : QuaternionGroup n} (hs : s ∉ TauCeti.quaternionRotations n)
    (hy : y ∈ TauCeti.quaternionRotations n) (hcomm : s * y = y * s) :
    y ∈ Subgroup.center (QuaternionGroup n) := by
  have hconj := TauCeti.conj_eq_inv_of_notMem_quaternionRotations hs hy
  have hsame : s * y * s⁻¹ = y := by rw [hcomm, mul_inv_cancel_right]
  have hyinv : y⁻¹ = y := hconj.symm.trans hsame
  have hsq : y ^ 2 = 1 := by
    rw [sq]
    nth_rw 2 [← hyinv]
    exact mul_inv_cancel y
  exact quaternion_sq_eq_one_mem_center hn hsq

private lemma quaternion_centralizer_rotations_eq {n : ℕ} (hn : 2 ≤ n) :
    Subgroup.centralizer (TauCeti.quaternionRotations n : Set (QuaternionGroup n)) =
      TauCeti.quaternionRotations n := by
  have hne0 : n ≠ 0 := by omega
  have : NeZero n := ⟨hne0⟩
  refine le_antisymm ?_ fun x hx ↦ Subgroup.mem_centralizer_iff.mpr fun y hy ↦ ?_
  · intro s hs
    by_contra hs_not
    have ha1 : (QuaternionGroup.a 1 : QuaternionGroup n) ∈ TauCeti.quaternionRotations n :=
      TauCeti.a_mem_quaternionRotations 1
    have hcomm : s * QuaternionGroup.a 1 = QuaternionGroup.a 1 * s :=
      (Subgroup.mem_centralizer_iff.mp hs (QuaternionGroup.a 1) ha1).symm
    have hc := quaternion_mem_center_of_notMem_rotations_comm hn hs_not ha1 hcomm
    have hord_dvd : orderOf (QuaternionGroup.a 1 : QuaternionGroup n) ∣
        Nat.card (Subgroup.center (QuaternionGroup n)) :=
      Subgroup.orderOf_dvd_natCard (Subgroup.center (QuaternionGroup n)) hc
    rw [QuaternionGroup.orderOf_a_one, QuaternionGroup.natCard_center hn] at hord_dvd
    have hle := Nat.le_of_dvd (by decide) hord_dvd
    omega
  · obtain ⟨i, rfl⟩ := TauCeti.mem_quaternionRotations_iff.mp hy
    obtain ⟨j, rfl⟩ := TauCeti.mem_quaternionRotations_iff.mp hx
    rw [QuaternionGroup.a_mul_a, QuaternionGroup.a_mul_a, add_comm]

private lemma quaternion_natCard_le_two_mul_inf_rotations {n : ℕ} (hn : n ≠ 0)
    (K : Subgroup (QuaternionGroup n)) :
    Nat.card K ≤ 2 * Nat.card ↥(K ⊓ TauCeti.quaternionRotations n) := by
  have : NeZero n := ⟨hn⟩
  have hmul := Subgroup.card_mul_card_le_card_sup_mul_card_inf K (TauCeti.quaternionRotations n)
  have hsup : Nat.card ↥(K ⊔ TauCeti.quaternionRotations n) ≤ 4 * n := by
    rw [← QuaternionGroup.nat_card n]
    exact Nat.card_le_card_of_injective _ Subtype.val_injective
  rw [QuaternionGroup.card_quaternionRotations] at hmul
  have hbound : Nat.card K * (2 * n) ≤
      (2 * Nat.card ↥(K ⊓ TauCeti.quaternionRotations n)) * (2 * n) := by
    calc Nat.card K * (2 * n)
        ≤ Nat.card ↥(K ⊔ TauCeti.quaternionRotations n) *
            Nat.card ↥(K ⊓ TauCeti.quaternionRotations n) := hmul
      _ ≤ (4 * n) * Nat.card ↥(K ⊓ TauCeti.quaternionRotations n) :=
          Nat.mul_le_mul_right _ hsup
      _ = (2 * Nat.card ↥(K ⊓ TauCeti.quaternionRotations n)) * (2 * n) := by ring
  exact Nat.le_of_mul_le_mul_right hbound (by omega)

private lemma quaternion_centralizer_le_rotations_of_not_inf_le_center {n : ℕ} (hn : 2 ≤ n)
    {K : Subgroup (QuaternionGroup n)}
    (hnot : ¬ K ⊓ TauCeti.quaternionRotations n ≤ Subgroup.center (QuaternionGroup n)) :
    Subgroup.centralizer (K : Set (QuaternionGroup n)) ≤ TauCeti.quaternionRotations n := by
  obtain ⟨y, ⟨hyK, hyA⟩, hyZ⟩ := IsConcreteLE.not_le_iff_exists.mp hnot
  intro s hs
  by_contra hs_not
  have hcomm : s * y = y * s := (Subgroup.mem_centralizer_iff.mp hs y hyK).symm
  exact hyZ (quaternion_mem_center_of_notMem_rotations_comm hn hs_not hyA hcomm)

private lemma quaternion_chermakDelgadoMeasure_rotations {n : ℕ} (hn : 2 ≤ n) :
    (TauCeti.quaternionRotations n).chermakDelgadoMeasure = (2 * n) ^ 2 := by
  rw [Subgroup.chermakDelgadoMeasure_def, quaternion_centralizer_rotations_eq hn,
    QuaternionGroup.card_quaternionRotations, sq]

private lemma quaternion_chermakDelgadoMeasure_lt_of_ne_rotations {n : ℕ} (hn : 4 ≤ n)
    {H : Subgroup (QuaternionGroup n)} (hne : H ≠ TauCeti.quaternionRotations n) :
    H.chermakDelgadoMeasure < (TauCeti.quaternionRotations n).chermakDelgadoMeasure := by
  have : NeZero n := ⟨by omega⟩
  rw [quaternion_chermakDelgadoMeasure_rotations (by omega), Subgroup.chermakDelgadoMeasure_def]
  let A := TauCeti.quaternionRotations n
  let C := Subgroup.centralizer (H : Set (QuaternionGroup n))
  have hZcard : Nat.card (Subgroup.center (QuaternionGroup n)) = 2 :=
    QuaternionGroup.natCard_center (by omega)
  have hGcard : Nat.card (QuaternionGroup n) = 4 * n := QuaternionGroup.nat_card n
  by_cases hHA : H ≤ A
  · have hlt : H < A := lt_of_le_of_ne hHA hne
    by_cases hHZ : H ≤ Subgroup.center (QuaternionGroup n)
    · have hHle : Nat.card H ≤ 2 := hZcard ▸ Subgroup.card_le_of_le hHZ
      have hCle : Nat.card C ≤ 4 * n := by
        rw [← hGcard]
        exact Nat.card_le_card_of_injective _ Subtype.val_injective
      nlinarith
    · have hnot : ¬ H ⊓ A ≤ Subgroup.center (QuaternionGroup n) := by
        rwa [inf_eq_left.mpr hHA]
      have hCA : C ≤ A := quaternion_centralizer_le_rotations_of_not_inf_le_center (by omega) hnot
      have hCle : Nat.card C ≤ 2 * n :=
        QuaternionGroup.card_quaternionRotations n ▸ Subgroup.card_le_of_le hCA
      have hHlt : Nat.card H < 2 * n :=
        QuaternionGroup.card_quaternionRotations n ▸ Subgroup.card_lt_of_lt hlt
      nlinarith
  · obtain ⟨x, hxH, hxA⟩ := IsConcreteLE.not_le_iff_exists.mp hHA
    have hCAZ : C ⊓ TauCeti.quaternionRotations n ≤ Subgroup.center (QuaternionGroup n) :=
        fun y ⟨hyC, hyA⟩ ↦ by
      have hcomm : x * y = y * x := Subgroup.mem_centralizer_iff.mp hyC x hxH
      exact quaternion_mem_center_of_notMem_rotations_comm (by omega) hxA hyA hcomm
    have hCAZ_le : Nat.card ↥(C ⊓ TauCeti.quaternionRotations n) ≤ 2 :=
      hZcard ▸ Subgroup.card_le_of_le hCAZ
    have hCle4 : Nat.card C ≤ 4 :=
      (quaternion_natCard_le_two_mul_inf_rotations (by omega) C).trans
        (Nat.mul_le_mul_left 2 hCAZ_le)
    by_cases hHAZ : H ⊓ TauCeti.quaternionRotations n ≤ Subgroup.center (QuaternionGroup n)
    · have hHAZ_le : Nat.card ↥(H ⊓ TauCeti.quaternionRotations n) ≤ 2 :=
        hZcard ▸ Subgroup.card_le_of_le hHAZ
      have hHle4 : Nat.card H ≤ 4 :=
        (quaternion_natCard_le_two_mul_inf_rotations (by omega) H).trans
          (Nat.mul_le_mul_left 2 hHAZ_le)
      nlinarith
    · have hCA : C ≤ A :=
        quaternion_centralizer_le_rotations_of_not_inf_le_center (by omega) hHAZ
      have hCZ : C ≤ Subgroup.center (QuaternionGroup n) :=
        (inf_eq_left.mpr hCA).symm.trans_le hCAZ
      have hCle2 : Nat.card C ≤ 2 := hZcard ▸ Subgroup.card_le_of_le hCZ
      have hHle : Nat.card H ≤ 4 * n := by
        rw [← hGcard]
        exact Nat.card_le_card_of_injective _ Subtype.val_injective
      nlinarith

end QuaternionHelpers

/-! ### 4. Chermak–Delgado Evaluation on $Q_8 = \mathrm{QuaternionGroup}\; 2$ -/

section QuaternionEight

/-- In $Q_8 = \mathrm{QuaternionGroup}\; 2$, a subgroup belongs to $\mathcal{CD}(Q_8)$ if and
only if it is nontrivial. -/
theorem isChermakDelgado_quaternionGroup_two_iff_ne_bot {H : Subgroup (QuaternionGroup 2)} :
    H.IsChermakDelgado ↔ H ≠ ⊥ := by
  rw [Subgroup.isChermakDelgado_quaternionGroup_two_iff]
  refine ⟨fun hZ hbot ↦ ?_, QuaternionGroup.center_le_of_ne_bot (k := 1) (by decide)⟩
  rw [hbot, le_bot_iff] at hZ
  have hZ2 : Nat.card (Subgroup.center (QuaternionGroup 2)) = 2 :=
    QuaternionGroup.natCard_center (by decide)
  rw [hZ, Subgroup.card_bot] at hZ2
  omega

/-- The Chermak–Delgado lattice of $Q_8 = \mathrm{QuaternionGroup}\; 2$ has cardinality $5$. -/
theorem natCard_quaternionGroup_two :
    Nat.card (ChermakDelgado (QuaternionGroup 2)) = 5 := by
  classical
  let e : Option (ChermakDelgado (QuaternionGroup 2)) ≃ Subgroup (QuaternionGroup 2) :=
    { toFun
        | none => ⊥
        | some H => H.toSubgroup
      invFun := fun H ↦
        if h : H = ⊥ then none
        else some ⟨H, isChermakDelgado_quaternionGroup_two_iff_ne_bot.mpr h⟩
      left_inv := by
        rintro (_ | H)
        · simp
        · have hne : H.toSubgroup ≠ ⊥ :=
            isChermakDelgado_quaternionGroup_two_iff_ne_bot.mp H.isChermakDelgado
          simp only [hne, ↓reduceDIte]
      right_inv := fun H ↦ by
        by_cases h : H = ⊥
        · simp [h]
        · simp [h] }
  have hsub : Nat.card (Subgroup (QuaternionGroup 2)) = 6 := by
    simpa using QuaternionGroup.card_subgroups_two_pow 1
  have hopt : Nat.card (Option (ChermakDelgado (QuaternionGroup 2))) =
      Nat.card (ChermakDelgado (QuaternionGroup 2)) + 1 := by
    rw [Nat.card_congr (Equiv.optionEquivSumPUnit.{0} _), Nat.card_sum,
      @Nat.card_unique PUnit.{1} _]
  rw [← Nat.card_congr e, hopt] at hsub
  omega

/-- The Chermak–Delgado complement count of $Q_8 = \mathrm{QuaternionGroup}\; 2$ is $1$. -/
theorem deltaCD_quaternionGroup_two : deltaCD (QuaternionGroup 2) = 1 := by
  have hadd := deltaCD_add_natCard_chermakDelgado (QuaternionGroup 2)
  have hsub : Nat.card (Subgroup (QuaternionGroup 2)) = 6 := by
    simpa using QuaternionGroup.card_subgroups_two_pow 1
  rw [natCard_quaternionGroup_two, hsub] at hadd
  omega

end QuaternionEight

/-! ### 5. Chermak–Delgado Evaluation on $Q_{2^k}$ for $k > 3$ and Unified $k \ge 3$ Formula -/

section QuaternionLarge

private lemma two_mul_two_pow_sub_two {k : ℕ} (hk : 3 < k) :
    2 * 2 ^ (k - 2) = 2 ^ (k - 1) := by
  have heq : k - 2 + 1 = k - 1 := by omega
  rw [← pow_succ', heq]

private lemma four_le_two_pow_sub_two {k : ℕ} (hk : 3 < k) : 4 ≤ 2 ^ (k - 2) := by
  have h2 : 2 ≤ k - 2 := by omega
  calc 4 = 2 ^ 2 := by decide
    _ ≤ 2 ^ (k - 2) := Nat.pow_le_pow_right (by decide) h2

/-- For $k > 3$, the maximum Chermak–Delgado measure of
$Q_{2^k} = \mathrm{QuaternionGroup}\; 2^{k-2}$ equals $(2^{k-1})^2$. -/
theorem maxChermakDelgadoMeasure_quaternionGroup_two_pow {k : ℕ} (hk : 3 < k) :
    Group.maxChermakDelgadoMeasure (QuaternionGroup (2 ^ (k - 2))) = (2 ^ (k - 1)) ^ 2 := by
  let n := 2 ^ (k - 2)
  have hn4 : 4 ≤ n := four_le_two_pow_sub_two hk
  have : NeZero n := ⟨by omega⟩
  have hA_meas : (TauCeti.quaternionRotations n).chermakDelgadoMeasure = (2 ^ (k - 1)) ^ 2 := by
    rw [quaternion_chermakDelgadoMeasure_rotations (by omega), two_mul_two_pow_sub_two hk]
  refine le_antisymm ?_ (hA_meas ▸ Group.chermakDelgadoMeasure_le_max _)
  obtain ⟨H, hH⟩ := Group.exists_chermakDelgadoMeasure_eq_max (QuaternionGroup n)
  rw [← hH]
  by_cases hHA : H = TauCeti.quaternionRotations n
  · rw [hHA, hA_meas]
  · exact ((quaternion_chermakDelgadoMeasure_lt_of_ne_rotations hn4 hHA).trans_eq hA_meas).le

/-- For $k > 3$, the unique Chermak–Delgado subgroup of
$Q_{2^k} = \mathrm{QuaternionGroup}\; 2^{k-2}$ is the cyclic index-$2$ rotation subgroup
`TauCeti.quaternionRotations (2 ^ (k - 2))`. -/
theorem isChermakDelgado_quaternionGroup_two_pow_iff {k : ℕ} (hk : 3 < k)
    {H : Subgroup (QuaternionGroup (2 ^ (k - 2)))} :
    H.IsChermakDelgado ↔ H = TauCeti.quaternionRotations (2 ^ (k - 2)) := by
  let n := 2 ^ (k - 2)
  have hn4 : 4 ≤ n := four_le_two_pow_sub_two hk
  have : NeZero n := ⟨by omega⟩
  rw [Subgroup.isChermakDelgado_iff, maxChermakDelgadoMeasure_quaternionGroup_two_pow hk,
    ← two_mul_two_pow_sub_two hk, ← quaternion_chermakDelgadoMeasure_rotations (by omega)]
  refine ⟨fun hH ↦ ?_, fun hH ↦ hH ▸ rfl⟩
  by_contra hne
  exact (quaternion_chermakDelgadoMeasure_lt_of_ne_rotations hn4 hne).ne hH

/-- For $k > 3$, the Chermak–Delgado lattice of $Q_{2^k} = \mathrm{QuaternionGroup}\; 2^{k-2}$ has
cardinality $1$. -/
theorem natCard_quaternionGroup_two_pow_of_gt {k : ℕ} (hk : 3 < k) :
    Nat.card (ChermakDelgado (QuaternionGroup (2 ^ (k - 2)))) = 1 := by
  have : NeZero (2 ^ (k - 2)) := ⟨pow_ne_zero _ (by decide)⟩
  have huniq : Unique (ChermakDelgado (QuaternionGroup (2 ^ (k - 2)))) :=
    { default := ⟨TauCeti.quaternionRotations (2 ^ (k - 2)),
        (isChermakDelgado_quaternionGroup_two_pow_iff hk).mpr rfl⟩
      uniq := fun H ↦ ChermakDelgado.ext
        ((isChermakDelgado_quaternionGroup_two_pow_iff hk).mp H.isChermakDelgado) }
  exact Nat.card_unique

/-- For $k > 3$, $\delta_{\mathcal{CD}}(Q_{2^k}) = 2^{k-1} + (k - 2)$. -/
theorem deltaCD_quaternionGroup_two_pow_of_gt {k : ℕ} (hk : 3 < k) :
    deltaCD (QuaternionGroup (2 ^ (k - 2))) = 2 ^ (k - 1) + (k - 2) := by
  have : NeZero (2 ^ (k - 2)) := ⟨pow_ne_zero _ (by decide)⟩
  have hadd := deltaCD_add_natCard_chermakDelgado (QuaternionGroup (2 ^ (k - 2)))
  have hsub : Nat.card (Subgroup (QuaternionGroup (2 ^ (k - 2)))) = 2 ^ (k - 1) + (k - 2) + 1 := by
    rw [QuaternionGroup.card_subgroups_two_pow (k - 2), show k - 2 + 1 = k - 1 by omega]
  rw [natCard_quaternionGroup_two_pow_of_gt hk, hsub] at hadd
  omega

/-- For $k > 3$, $4 < \delta_{\mathcal{CD}}(Q_{2^k})$. -/
theorem four_lt_deltaCD_quaternionGroup_two_pow {k : ℕ} (hk : 3 < k) :
    4 < deltaCD (QuaternionGroup (2 ^ (k - 2))) := by
  rw [deltaCD_quaternionGroup_two_pow_of_gt hk]
  have h8 : 8 ≤ 2 ^ (k - 1) := by
    calc 8 = 2 ^ 3 := by decide
      _ ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  omega

/-- For every $k \ge 3$, the Chermak–Delgado lattice of
$Q_{2^k} = \mathrm{QuaternionGroup}\; 2^{k-2}$ has cardinality $5$ when $k = 3$ and $1$ when
$k > 3$. -/
theorem natCard_quaternionGroup_two_pow {k : ℕ} (hk : 3 ≤ k) :
    Nat.card (ChermakDelgado (QuaternionGroup (2 ^ (k - 2)))) = if k = 3 then 5 else 1 := by
  rcases eq_or_lt_of_le hk with rfl | hgt
  · simpa using natCard_quaternionGroup_two
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hgt.ne']
    exact natCard_quaternionGroup_two_pow_of_gt hgt

end QuaternionLarge

end Papers.arxiv_2211_14910
