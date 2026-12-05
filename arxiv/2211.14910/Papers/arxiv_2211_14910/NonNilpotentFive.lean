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

public import Papers.arxiv_2211_14910.NonNilpotentFiveStructure

import TauCeti.GroupTheory.Perm.FinThree.Basic
import TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic
import TauCeti.GroupTheory.Sylow.Basic

/-!
# Non-Nilpotent Finite Groups with $\delta_{\mathcal{CD}}(G) = 5$

Exclusion of the trivial subgroup $\bot$ from $\mathcal{CD}(G)$ and membership of the normal Sylow
$3$-subgroup in $\mathcal{CD}(G)$ for finite $\{2, 3\}$-groups with $n_2(G) = 3$ and
$\delta_{\mathcal{CD}}(G) = 5$, together with the classification theorem that every finite
non-nilpotent group satisfying $\delta_{\mathcal{CD}}(G) = 5$ is isomorphic to $S_3$
(Burrell–Cocke–McCulloch, `arXiv:2211.14910v1`).

## Main declarations

- `Papers.arxiv_2211_14910.not_isChermakDelgado_bot_of_three_sylow_two_normal_sylow_three`:
  $\bot \notin \mathcal{CD}(G)$ for finite $\{2, 3\}$-groups with $n_2(G) = 3$, normal Sylow
  $3$-subgroup, and $\delta_{\mathcal{CD}}(G) = 5$.
- `Papers.arxiv_2211_14910.isChermakDelgado_sylow_three_of_three_sylow_two_deltaCD_eq_five`:
  $H_3 \in \mathcal{CD}(G)$ for finite $\{2, 3\}$-groups with $n_2(G) = 3$, normal Sylow
  $3$-subgroup, and $\delta_{\mathcal{CD}}(G) = 5$.
- `Papers.arxiv_2211_14910.nonempty_mulEquiv_perm_fin_three_of_not_isNilpotent_deltaCD_eq_five`:
  every finite non-nilpotent group $G$ with $\delta_{\mathcal{CD}}(G) = 5$ is isomorphic to
  $\mathrm{Sym}(\mathrm{Fin}\, 3)$.

## Source correspondence

- `main.tex` (lines 48–50) and
  `s3_alternative.tex` (lines 21–54, `arXiv:2211.14910v1`):
  - `lem:3_2_1_3` (`s3_alternative.tex` lines 21–26):
    `not_isChermakDelgado_bot_of_three_sylow_two_normal_sylow_three`.
  - `lem: H_3inCD` (`s3_alternative.tex` lines 28–37):
    `isChermakDelgado_sylow_three_of_three_sylow_two_deltaCD_eq_five`.
  - `thm: s3` (`main.tex` lines 48–50, proof `s3_alternative.tex` lines 41–53):
    `nonempty_mulEquiv_perm_fin_three_of_not_isNilpotent_deltaCD_eq_five`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2211_14910

/-! ### 1. Local Sylow Helpers -/

section LocalHelpers

private lemma finite_sylow (p : ℕ) (G : Type*) [Group G] [Finite G] : Finite (Sylow p G) :=
  have : Finite (Subgroup G) :=
    Finite.of_injective (fun H : Subgroup G ↦ (H : Set G)) SetLike.coe_injective
  Finite.of_injective (fun P : Sylow p G ↦ (P : Subgroup G)) (fun _ _ h ↦ Sylow.ext h)

private lemma ne_sylow_of_card_ne {G : Type*} [Group G] [Finite G] {p : ℕ} (hp : p.Prime)
    (P : Sylow p G) {K : Subgroup G} (hne : Nat.card K ≠ Nat.card P) (R : Sylow p G) :
    (R : Subgroup G) ≠ K := fun hR ↦ by
  have : Fact p.Prime := ⟨hp⟩
  have hRP : Nat.card R = Nat.card P := by rw [R.card_eq_multiplicity, P.card_eq_multiplicity]
  have hc := congrArg (fun H : Subgroup G ↦ Nat.card H) hR
  change Nat.card R = Nat.card K at hc
  exact hne (hc.symm.trans hRP)

private lemma prime_sq_le_card_of_ne_prime {G : Type*} [Group G] [Finite G] {p : ℕ}
    (hp : p.Prime) (hp_dvd : p ∣ Nat.card G) (P : Sylow p G) (hne : Nat.card P ≠ p) :
    p ^ 2 ≤ Nat.card P := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨a, ha⟩ := IsPGroup.iff_card.mp P.isPGroup
  have hpP := P.dvd_card_of_dvd_card hp_dvd
  have ha0 : a ≠ 0 := fun h ↦ by
    rw [h, pow_zero] at ha; rw [ha] at hpP; exact hp.ne_one (Nat.dvd_one.mp hpP)
  have ha1 : a ≠ 1 := fun h ↦ hne (by rw [ha, h, pow_one])
  exact ha ▸ Nat.pow_le_pow_right hp.pos (by omega)

private lemma exists_subgroup_le_sylow_card_pow {G : Type*} [Group G] {p n : ℕ}
    (hp : p.Prime) (P : Sylow p G) (hn : p ^ n ≤ Nat.card P) :
    ∃ K : Subgroup G, K ≤ (P : Subgroup G) ∧ Nat.card K = p ^ n := by
  obtain ⟨K₀, hK₀⟩ := Sylow.exists_subgroup_card_pow_prime_of_le_card hp P.isPGroup hn
  refine ⟨K₀.map (P : Subgroup G).subtype, Subgroup.map_subtype_le K₀, ?_⟩
  let e := (K₀.equivMapOfInjective (P : Subgroup G).subtype
    (P : Subgroup G).subtype_injective).toEquiv
  rw [← Nat.card_congr e, hK₀]

private lemma sylow_le_of_card_dvd_of_unique {G : Type*} [Group G] [Finite G] {p : ℕ}
    (hp : p.Prime) (S : Sylow p G) (huniq : Nat.card (Sylow p G) = 1) {C : Subgroup G}
    (hdvd : Nat.card S ∣ Nat.card C) : (S : Subgroup G) ≤ C := by
  have : Fact p.Prime := ⟨hp⟩
  have : Finite (Sylow p G) := finite_sylow p G
  have : Subsingleton (Sylow p G) := Finite.card_le_one_iff_subsingleton.mp huniq.le
  rw [S.card_eq_multiplicity] at hdvd
  obtain ⟨Q, hQ⟩ := exists_sylow_le_of_pow_dvd_card hp hdvd
  rwa [Subsingleton.elim S Q]

end LocalHelpers

/-! ### 2. Exclusion of $\bot$ and Membership of $H_3$ in $\mathcal{CD}(G)$ -/

section SylowThreeInCD

private lemma not_sylow_pow_three_le_of_bot_isChermakDelgado_five {G : Type*} [Group G] [Finite G]
    (hdelta : deltaCD G = 5) (hbot : (⊥ : Subgroup G).IsChermakDelgado)
    {S : Finset (Subgroup G)} (hS_card : S.card = 4)
    (hS_not_cd : ∀ H ∈ S, ¬ H.IsChermakDelgado)
    {p : ℕ} (hp : p.Prime) (P : Sylow p G) (hle3 : p ^ 3 ≤ Nat.card P)
    (hS_ne : ∀ H ∈ S, Nat.card H ≠ p ∧ Nat.card H ≠ p ^ 2) : False := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨K₁, _, hK₁_card⟩ := exists_subgroup_le_sylow_card_pow hp P
    ((Nat.pow_le_pow_right hp.pos (by decide : 1 ≤ 3)).trans hle3)
  obtain ⟨K₂, _, hK₂_card⟩ := exists_subgroup_le_sylow_card_pow hp P
    ((Nat.pow_le_pow_right hp.pos (by decide : 2 ≤ 3)).trans hle3)
  rw [pow_one] at hK₁_card
  have hK₁_not_cd : ¬ K₁.IsChermakDelgado := fun hcd ↦
    (K₁.one_lt_card_iff_ne_bot.mp (hK₁_card ▸ hp.one_lt))
      (eq_bot_of_isChermakDelgado_bot_of_isPGroup hbot hp hcd
        (IsPGroup.of_card (n := 1) (by rw [hK₁_card, pow_one])))
  have hK₂_not_cd : ¬ K₂.IsChermakDelgado := fun hcd ↦
    (K₂.one_lt_card_iff_ne_bot.mp (hK₂_card ▸ (by nlinarith [hp.two_le])))
      (eq_bot_of_isChermakDelgado_bot_of_isPGroup hbot hp hcd (IsPGroup.of_card hK₂_card))
  have hK₁_ne_K₂ : K₁ ≠ K₂ := fun heq ↦ by
    have hc := congrArg (fun H : Subgroup G ↦ Nat.card H) heq
    rw [hK₁_card, hK₂_card] at hc; nlinarith [hp.two_le]
  have hK₁_not : K₁ ∉ S := fun hm ↦ (hS_ne K₁ hm).1 hK₁_card
  have hK₂_not : K₂ ∉ S := fun hm ↦ (hS_ne K₂ hm).2 hK₂_card
  let big : Finset (Subgroup G) := insert K₁ (insert K₂ S)
  have hbig_not_cd : ∀ H ∈ big, ¬ H.IsChermakDelgado := fun H hH ↦ by
    rcases Finset.mem_insert.mp hH with rfl | h1
    · exact hK₁_not_cd
    · rcases Finset.mem_insert.mp h1 with rfl | h2'
      · exact hK₂_not_cd
      · exact hS_not_cd H h2'
  have hbig_card : big.card = 6 := by
    rw [Finset.card_insert_of_notMem (by simp [hK₁_ne_K₂, hK₁_not]),
      Finset.card_insert_of_notMem hK₂_not, hS_card]
  have hle := card_le_deltaCD_of_forall_not_isChermakDelgado big hbig_not_cd
  omega

private lemma sylow_sq_le_card_of_bot_isChermakDelgado {G : Type*} [Group G] [Finite G]
    (hbot : (⊥ : Subgroup G).IsChermakDelgado) {p : ℕ} (hp : p.Prime) (P : Sylow p G) {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k ≤ 2) (hcard : Nat.card P = p ^ k) :
    Nat.card P * Nat.card P ≤ Nat.card G := by
  have : Fact p.Prime := ⟨hp⟩
  have hcomm : IsMulCommutative P := by
    rcases (show k = 1 ∨ k = 2 by omega) with rfl | rfl
    · rw [pow_one] at hcard; have : IsCyclic P := isCyclic_of_prime_card hcard
      exact IsCyclic.isMulCommutative
    · exact IsPGroup.isMulCommutative_of_card_eq_prime_sq hcard
  have hm : (P : Subgroup G).chermakDelgadoMeasure ≤ Nat.card G := by
    have hmax : Group.maxChermakDelgadoMeasure G = Nat.card G := by
      rw [← Subgroup.isChermakDelgado_iff.mp hbot, Subgroup.chermakDelgadoMeasure_bot]
    exact hmax ▸ Group.chermakDelgadoMeasure_le_max (P : Subgroup G)
  rw [Subgroup.chermakDelgadoMeasure_def] at hm
  exact (Nat.mul_le_mul_left _ (Subgroup.card_le_of_le (Subgroup.le_centralizer _))).trans hm

/-- For a finite $\{2, 3\}$-group with $n_2(G) = 3$, normal Sylow $3$-subgroup, and
$\delta_{\mathcal{CD}}(G) = 5$, the trivial subgroup $\bot$ does not lie in $\mathcal{CD}(G)$. -/
theorem not_isChermakDelgado_bot_of_three_sylow_two_normal_sylow_three {G : Type*} [Group G]
    [Finite G] (hpf : (Nat.card G).primeFactors ⊆ {2, 3})
    (h2 : Nat.card (Sylow 2 G) = 3)
    (h3 : ∀ P : Sylow 3 G, (P : Subgroup G).Normal)
    (hdelta : deltaCD G = 5) :
    ¬ (⊥ : Subgroup G).IsChermakDelgado := by
  classical
  intro hbot
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨P₂⟩ : Nonempty (Sylow 2 G) := inferInstance
  obtain ⟨P₃⟩ : Nonempty (Sylow 3 G) := inferInstance
  have h2_dvd : 2 ∣ Nat.card G := dvd_card_of_one_lt_natCard_sylow Nat.prime_two (by omega)
  have h3_dvd : 3 ∣ Nat.card G :=
    (by rw [h2] : 3 ∣ Nat.card (Sylow 2 G)).trans
      (P₂.card_dvd_index.trans (P₂ : Subgroup G).index_dvd_card)
  have hpf_eq : (Nat.card G).primeFactors = {2, 3} :=
    primeFactors_eq_pair_of_subset_two_three hpf h2_dvd h3_dvd
  obtain ⟨S₂, hS₂_card, hS₂_mem⟩ := exists_sylow_finset 2 G
  have : Finite (Sylow 3 G) := finite_sylow 3 G
  have : Unique (Sylow 3 G) := Sylow.unique_of_normal P₃ (h3 P₃)
  obtain ⟨S₃, hS₃_card, hS₃_mem⟩ := exists_sylow_finset 3 G
  have hdisj : Disjoint S₂ S₃ := Finset.disjoint_left.mpr fun H h1 h2' ↦ by
    obtain ⟨Q₂, hQ₂⟩ := (hS₂_mem H).mp h1
    obtain ⟨Q₃, hQ₃⟩ := (hS₃_mem H).mp h2'
    exact sylow_ne_sylow_of_ne Nat.prime_two Nat.prime_three (by decide) h2_dvd Q₂ Q₃
      (hQ₂.trans hQ₃.symm)
  let S : Finset (Subgroup G) := S₂ ∪ S₃
  have hS_card : S.card = 4 := by
    rw [Finset.card_union_of_disjoint hdisj, hS₂_card, hS₃_card, h2, Nat.card_unique]
  have hS_not_cd : ∀ H ∈ S, ¬ H.IsChermakDelgado := fun H hH hcd ↦ by
    rcases Finset.mem_union.mp hH with hH₂ | hH₃
    · obtain ⟨Q, rfl⟩ := (hS₂_mem H).mp hH₂
      exact Q.ne_bot_of_dvd_card h2_dvd
        (eq_bot_of_isChermakDelgado_bot_of_isPGroup hbot Nat.prime_two hcd Q.isPGroup)
    · obtain ⟨Q, rfl⟩ := (hS₃_mem H).mp hH₃
      exact Q.ne_bot_of_dvd_card h3_dvd
        (eq_bot_of_isChermakDelgado_bot_of_isPGroup hbot Nat.prime_three hcd Q.isPGroup)
  let a := (Nat.card G).factorization 2
  let b := (Nat.card G).factorization 3
  have ha_ge1 : 1 ≤ a := (Nat.prime_two.dvd_iff_one_le_factorization Nat.card_pos.ne').mp h2_dvd
  have hb_ge1 : 1 ≤ b := (Nat.prime_three.dvd_iff_one_le_factorization Nat.card_pos.ne').mp h3_dvd
  have hP₂_card : Nat.card P₂ = 2 ^ a := P₂.card_eq_multiplicity
  have hP₃_card : Nat.card P₃ = 3 ^ b := P₃.card_eq_multiplicity
  have ha_le2 : a ≤ 2 := by
    by_contra ha3
    have h8 : 8 ≤ Nat.card P₂ := by
      rw [hP₂_card]
      exact (show 8 = 2 ^ 3 by decide) ▸ Nat.pow_le_pow_right (by decide) (by omega)
    refine not_sylow_pow_three_le_of_bot_isChermakDelgado_five hdelta hbot hS_card hS_not_cd
      Nat.prime_two P₂ h8 fun H hH ↦ ?_
    rcases Finset.mem_union.mp hH with hH₂ | hH₃
    · obtain ⟨Q, rfl⟩ := (hS₂_mem H).mp hH₂
      have hQ_card : Nat.card Q = Nat.card P₂ := by
        rw [Q.card_eq_multiplicity, P₂.card_eq_multiplicity]
      rw [hQ_card]; exact ⟨by omega, by omega⟩
    · obtain ⟨Q, rfl⟩ := (hS₃_mem H).mp hH₃
      have h3_dvd_Q : 3 ∣ Nat.card Q := Q.dvd_card_of_dvd_card h3_dvd
      constructor <;> intro heq <;> rw [heq] at h3_dvd_Q <;> exact absurd h3_dvd_Q (by decide)
  have hb_le2 : b ≤ 2 := by
    by_contra hb3
    have h27 : 27 ≤ Nat.card P₃ := by
      rw [hP₃_card]
      exact (show 27 = 3 ^ 3 by decide) ▸ Nat.pow_le_pow_right (by decide) (by omega)
    refine not_sylow_pow_three_le_of_bot_isChermakDelgado_five hdelta hbot hS_card hS_not_cd
      Nat.prime_three P₃ h27 fun H hH ↦ ?_
    rcases Finset.mem_union.mp hH with hH₂ | hH₃
    · obtain ⟨Q, rfl⟩ := (hS₂_mem H).mp hH₂
      rw [show Nat.card Q = 2 ^ a from Q.card_eq_multiplicity]
      rcases (show a = 1 ∨ a = 2 by omega) with ha1 | ha2 <;> [rw [ha1]; rw [ha2]] <;> decide
    · obtain ⟨Q, rfl⟩ := (hS₃_mem H).mp hH₃
      rw [Subsingleton.elim Q P₃]; exact ⟨by omega, by omega⟩
  have hP₂_sq :=
    sylow_sq_le_card_of_bot_isChermakDelgado hbot Nat.prime_two P₂ ha_ge1 ha_le2 hP₂_card
  have hP₃_sq :=
    sylow_sq_le_card_of_bot_isChermakDelgado hbot Nat.prime_three P₃ hb_ge1 hb_le2 hP₃_card
  rw [natCard_eq_mul_sylow_two_three hpf_eq P₂ P₃, hP₂_card, hP₃_card] at hP₂_sq hP₃_sq
  rcases (show a = 1 ∨ a = 2 by omega) with ha1 | ha2 <;>
  rcases (show b = 1 ∨ b = 2 by omega) with hb1 | hb2
  · rw [ha1, hb1] at hP₃_sq; omega
  · rw [ha1, hb2] at hP₃_sq; omega
  · rw [ha2, hb1] at hP₂_sq; omega
  · rw [ha2, hb2] at hP₃_sq; omega

private lemma exists_prime_order_sylow_of_not_cd_sylow_three {G : Type*} [Group G] [Finite G]
    (hpf_eq : (Nat.card G).primeFactors = {2, 3}) (h2 : Nat.card (Sylow 2 G) = 3)
    (hdelta : deltaCD G = 5) (hbot_not : ¬ (⊥ : Subgroup G).IsChermakDelgado)
    (S : Sylow 3 G) (hS_not_cd : ¬ (S : Subgroup G).IsChermakDelgado) (H₂ : Sylow 2 G) :
    ∃ p : ℕ, p.Prime ∧ (p = 2 ∨ p = 3) ∧ ∃ K : Sylow p G, Nat.card K = p := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h2_dvd : 2 ∣ Nat.card G := Nat.dvd_of_mem_primeFactors (hpf_eq ▸ by simp)
  have h3_dvd : 3 ∣ Nat.card G := Nat.dvd_of_mem_primeFactors (hpf_eq ▸ by simp)
  by_cases hS3 : Nat.card S = 3
  · exact ⟨3, Nat.prime_three, Or.inr rfl, S, hS3⟩
  · by_cases hH₂2 : Nat.card H₂ = 2
    · exact ⟨2, Nat.prime_two, Or.inl rfl, H₂, hH₂2⟩
    · exfalso
      have hexcl_cd : ∀ {K : Subgroup G},
          K ≠ ⊥ → K ≠ (S : Subgroup G) → (∀ P : Sylow 2 G, (P : Subgroup G) ≠ K) →
          K.IsChermakDelgado :=
        isChermakDelgado_of_ne_bot_ne_single_ne_sylow2 hbot_not h2 hdelta h2_dvd
          (S.ne_bot_of_dvd_card h3_dvd) hS_not_cd
          (sylow_ne_sylow_of_ne Nat.prime_two Nat.prime_three (by decide) h2_dvd · S)
      obtain ⟨P, _, hP_card⟩ := exists_subgroup_le_sylow_card_pow Nat.prime_three S
        ((by decide : 3 ^ 1 ≤ 3 ^ 2).trans
          (prime_sq_le_card_of_ne_prime Nat.prime_three h3_dvd S hS3))
      obtain ⟨Q, _, hQ_card⟩ := exists_subgroup_le_sylow_card_pow Nat.prime_two H₂
        ((by decide : 2 ^ 1 ≤ 2 ^ 2).trans
          (prime_sq_le_card_of_ne_prime Nat.prime_two h2_dvd H₂ hH₂2))
      rw [pow_one] at hP_card hQ_card
      have hP_cd : P.IsChermakDelgado := hexcl_cd (P.one_lt_card_iff_ne_bot.mp (by omega))
        (fun heq ↦ by
          have hc := congrArg (fun H : Subgroup G ↦ Nat.card H) heq
          change Nat.card P = Nat.card S at hc; omega)
        (fun R hR ↦ by
          have h2R : 2 ∣ Nat.card P := hR ▸ R.dvd_card_of_dvd_card h2_dvd
          rw [hP_card] at h2R; exact absurd h2R (by decide))
      have hQ_cd : Q.IsChermakDelgado := hexcl_cd (Q.one_lt_card_iff_ne_bot.mp (by omega))
        (fun heq ↦ by
          have h3S : 3 ∣ Nat.card Q := heq ▸ S.dvd_card_of_dvd_card h3_dvd
          rw [hQ_card] at h3S; exact absurd h3S (by decide))
        (ne_sylow_of_card_ne Nat.prime_two H₂ (by omega))
      have hPQ_disj : P ⊓ Q = ⊥ := Subgroup.eq_bot_of_card_eq _
        (Nat.eq_one_of_dvd_coprimes (by decide)
          (hP_card ▸ Subgroup.card_dvd_of_le inf_le_left)
          (hQ_card ▸ Subgroup.card_dvd_of_le inf_le_right))
      exact hbot_not (hPQ_disj ▸ hP_cd.inf hQ_cd)

/-- For a finite $\{2, 3\}$-group with $n_2(G) = 3$, normal Sylow $3$-subgroup, and
$\delta_{\mathcal{CD}}(G) = 5$, every Sylow $3$-subgroup belongs to $\mathcal{CD}(G)$. -/
theorem isChermakDelgado_sylow_three_of_three_sylow_two_deltaCD_eq_five {G : Type*} [Group G]
    [Finite G] (hpf : (Nat.card G).primeFactors ⊆ {2, 3})
    (h2 : Nat.card (Sylow 2 G) = 3)
    (h3 : ∀ P : Sylow 3 G, (P : Subgroup G).Normal)
    (hdelta : deltaCD G = 5) (S : Sylow 3 G) :
    (S : Subgroup G).IsChermakDelgado := by
  classical
  have hbot_not := not_isChermakDelgado_bot_of_three_sylow_two_normal_sylow_three hpf h2 h3 hdelta
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨H₂⟩ : Nonempty (Sylow 2 G) := inferInstance
  have h2_dvd : 2 ∣ Nat.card G := dvd_card_of_one_lt_natCard_sylow Nat.prime_two (by omega)
  have h3_dvd : 3 ∣ Nat.card G :=
    (by rw [h2] : 3 ∣ Nat.card (Sylow 2 G)).trans
      (H₂.card_dvd_index.trans (H₂ : Subgroup G).index_dvd_card)
  have hpf_eq : (Nat.card G).primeFactors = {2, 3} :=
    primeFactors_eq_pair_of_subset_two_three hpf h2_dvd h3_dvd
  by_contra hS_not_cd
  have hexcl_cd : ∀ {K : Subgroup G},
      K ≠ ⊥ → K ≠ (S : Subgroup G) → (∀ P : Sylow 2 G, (P : Subgroup G) ≠ K) →
      K.IsChermakDelgado :=
    isChermakDelgado_of_ne_bot_ne_single_ne_sylow2 hbot_not h2 hdelta h2_dvd
      (S.ne_bot_of_dvd_card h3_dvd) hS_not_cd
      (sylow_ne_sylow_of_ne Nat.prime_two Nat.prime_three (by decide) h2_dvd · S)
  have htop_cd : (⊤ : Subgroup G).IsChermakDelgado := hexcl_cd
    (top_ne_bot_of_dvd_card Nat.prime_two h2_dvd)
    (sylow_ne_top_of_dvd_card Nat.prime_three Nat.prime_two (by decide) h2_dvd S).symm
    (sylow_ne_top_of_dvd_card Nat.prime_two Nat.prime_three (by decide) h3_dvd)
  have hZ_ne : Subgroup.center G ≠ ⊥ := fun hZ_bot ↦ by
    have heq : (⊥ : Subgroup G).chermakDelgadoMeasure = (⊤ : Subgroup G).chermakDelgadoMeasure := by
      rw [Subgroup.chermakDelgadoMeasure_bot, Subgroup.chermakDelgadoMeasure_top, hZ_bot,
        Subgroup.card_bot, mul_one]
    exact hbot_not (Subgroup.isChermakDelgado_iff.mpr
      (heq.trans (Subgroup.isChermakDelgado_iff.mp htop_cd)))
  obtain ⟨p, hp, hp23, K, hK_card⟩ :=
    exists_prime_order_sylow_of_not_cd_sylow_three hpf_eq h2 hdelta hbot_not S hS_not_cd H₂
  have : Fact p.Prime := ⟨hp⟩
  have hK_not_le_Z : ¬ (K : Subgroup G) ≤ Subgroup.center G := fun hle ↦ by
    rcases hp23 with rfl | rfl
    · exact not_normal_of_one_lt_natCard_sylow Nat.prime_two (by omega) K
        (Subgroup.normal_of_le_center hle)
    · have hS_eq : (S : Subgroup G) = (K : Subgroup G) := by
        have : Finite (Sylow 3 G) := finite_sylow 3 G
        have : Unique (Sylow 3 G) := Sylow.unique_of_normal S (h3 S)
        rw [Subsingleton.elim S K]
      have hsup_top := sylow_sup_eq_top_of_card_mul (by decide) H₂ K Nat.prime_two Nat.prime_three
        (by rw [← hS_eq]; exact natCard_eq_mul_sylow_two_three hpf_eq H₂ S)
      exact not_normal_of_one_lt_natCard_sylow Nat.prime_two (by omega) H₂
        (Subgroup.normalizer_eq_top_iff.mp (top_unique (hsup_top ▸ sup_le Subgroup.le_normalizer
          (hle.trans (Subgroup.center_le_normalizer _)))))
  have hKZ_bot : (K : Subgroup G) ⊓ Subgroup.center G = ⊥ := by
    have hdvd : Nat.card ↥((K : Subgroup G) ⊓ Subgroup.center G) ∣ Nat.card K :=
      Subgroup.card_dvd_of_le inf_le_left
    rw [hK_card] at hdvd
    rcases hp.eq_one_or_self_of_dvd _ hdvd with h1 | hp'
    · exact Subgroup.eq_bot_of_card_eq _ h1
    · exfalso; exact hK_not_le_Z ((Subgroup.eq_of_le_of_card_ge
        (inf_le_left : (K : Subgroup G) ⊓ Subgroup.center G ≤ K) (by rw [hp', hK_card])) ▸
        inf_le_right)
  have hp_ndvd_Z : ¬ p ∣ Nat.card (Subgroup.center G) := fun hdvd ↦ by
    have : Finite (Sylow p G) := finite_sylow p G
    obtain ⟨z₀, hz₀_ord⟩ := exists_prime_orderOf_dvd_card' p hdvd
    have hz_ord : orderOf (z₀ : G) = p := by rw [Subgroup.orderOf_coe, hz₀_ord]
    obtain ⟨⟨x, hxK⟩, hx⟩ := K.exists_isConj_of_orderOf_dvd_pow (g := (z₀ : G)) (n := 1)
      (by rw [hz_ord, pow_one])
    obtain ⟨c, hc⟩ := isConj_iff.mp hx
    have hz_eq_x : (z₀ : G) = x := by
      have hcomm := Subgroup.mem_center_iff.mp z₀.2 c
      calc (z₀ : G) = c⁻¹ * (c * (z₀ : G)) := (inv_mul_cancel_left c (z₀ : G)).symm
        _ = c⁻¹ * ((z₀ : G) * c) := by rw [hcomm]
        _ = c⁻¹ * ((c * x * c⁻¹) * c) := by rw [hc]
        _ = x := by rw [inv_mul_cancel_right, inv_mul_cancel_left]
    have hz_in_bot : (z₀ : G) ∈ (⊥ : Subgroup G) := hKZ_bot ▸ ⟨hz_eq_x ▸ hxK, z₀.2⟩
    rw [Subgroup.mem_bot.mp hz_in_bot, orderOf_one] at hz_ord; exact hp.ne_one hz_ord.symm
  let KZ : Subgroup G := (K : Subgroup G) ⊔ Subgroup.center G
  have hKZ_cd : KZ.IsChermakDelgado := by
    refine hexcl_cd (fun heq ↦ hZ_ne (le_bot_iff.mp (le_sup_right.trans_eq heq))) ?_ ?_
    · rcases hp23 with rfl | rfl
      · intro heq
        have h2S : 2 ∣ Nat.card S := hK_card ▸ heq ▸ Subgroup.card_dvd_of_le le_sup_left
        obtain ⟨b, hb⟩ := IsPGroup.iff_card.mp S.isPGroup
        rw [hb] at h2S; exact absurd (Nat.prime_two.dvd_of_dvd_pow h2S) (by decide)
      · have hS_eq : (S : Subgroup G) = (K : Subgroup G) := by
          have : Finite (Sylow 3 G) := finite_sylow 3 G
          have : Unique (Sylow 3 G) := Sylow.unique_of_normal S (h3 S)
          rw [Subsingleton.elim S K]
        intro heq
        rw [inf_eq_right.mpr (le_sup_right.trans_eq (heq.trans hS_eq))] at hKZ_bot
        exact hZ_ne hKZ_bot
    · intro R hR
      have hZ_le_R : Subgroup.center G ≤ (R : Subgroup G) := le_sup_right.trans_eq hR.symm
      rcases hp23 with rfl | rfl
      · have h3_dvd_Z : 3 ∣ Nat.card (Subgroup.center G) := by
          have hZ_pf : (Nat.card (Subgroup.center G)).primeFactors ⊆ {2, 3} :=
            (Nat.primeFactors_mono (Subgroup.card_subgroup_dvd_card _) Nat.card_pos.ne').trans hpf
          obtain ⟨q, hq, hq_dvd⟩ :=
            Nat.exists_prime_and_dvd ((Subgroup.center G).one_lt_card_iff_ne_bot.mpr hZ_ne).ne'
          rcases Finset.mem_insert.mp (hZ_pf (Nat.mem_primeFactors.mpr
            ⟨hq, hq_dvd, Nat.card_pos.ne'⟩)) with rfl | hq3
          · exact absurd hq_dvd hp_ndvd_Z
          · exact (Finset.mem_singleton.mp hq3) ▸ hq_dvd
        have h3R := h3_dvd_Z.trans (Subgroup.card_dvd_of_le hZ_le_R)
        obtain ⟨a, ha⟩ := IsPGroup.iff_card.mp R.isPGroup
        rw [ha] at h3R; exact absurd (Nat.prime_three.dvd_of_dvd_pow h3R) (by decide)
      · have h3R : 3 ∣ Nat.card R := hK_card ▸ hR ▸ Subgroup.card_dvd_of_le le_sup_left
        obtain ⟨a, ha⟩ := IsPGroup.iff_card.mp R.isPGroup
        rw [ha] at h3R; exact absurd (Nat.prime_three.dvd_of_dvd_pow h3R) (by decide)
  have : IsCyclic (K : Subgroup G) := isCyclic_of_prime_card hK_card
  have hKZ_le_C : KZ ≤ Subgroup.centralizer (KZ : Set G) := by
    rw [Subgroup.centralizer_sup]
    refine sup_le (le_inf (Subgroup.le_centralizer _) fun x _ ↦
        Subgroup.mem_centralizer_iff.mpr fun z hz ↦ (Subgroup.mem_center_iff.mp hz x).symm)
      (le_inf (Subgroup.center_le_centralizer _) (Subgroup.center_le_centralizer _))
  have hp_dvd_KZ : p ∣ Nat.card KZ := hK_card ▸ Subgroup.card_dvd_of_le le_sup_left
  have hp2_dvd_meas : p ^ 2 ∣ Nat.card G * Nat.card (Subgroup.center G) := by
    rw [← Subgroup.chermakDelgadoMeasure_top, Subgroup.isChermakDelgado_iff.mp htop_cd,
      ← Subgroup.isChermakDelgado_iff.mp hKZ_cd, Subgroup.chermakDelgadoMeasure_def, sq]
    exact mul_dvd_mul hp_dvd_KZ (hp_dvd_KZ.trans (Subgroup.card_dvd_of_le hKZ_le_C))
  have hp2_dvd_G := ((hp.coprime_iff_not_dvd.mpr hp_ndvd_Z).pow_left 2).dvd_of_dvd_mul_right
    hp2_dvd_meas
  have hfac_p := factorization_eq_one_of_card_eq_prime hp K hK_card
  have h2_le_fac := (hp.pow_dvd_iff_le_factorization Nat.card_pos.ne').mp hp2_dvd_G
  omega

end SylowThreeInCD

/-! ### 3. Classification of Non-Nilpotent Groups with $\delta_{\mathcal{CD}}(G) = 5$ -/

section ClassificationFive

private noncomputable def dihedralThreeMulEquivPermFinThree :
    DihedralGroup 3 ≃* Equiv.Perm (Fin 3) :=
  TauCeti.dihedralGroupMulEquiv (s := Equiv.swap (0 : Fin 3) 1) (t := Equiv.swap 1 2)
    (by decide) (by decide) (by decide) (by decide) (orderOf_eq_prime (by decide) (by decide)) <|
    eq_top_iff.mpr fun σ _ ↦ by
      have hs : Equiv.swap (0 : Fin 3) 1 ∈
          Subgroup.closure ({Equiv.swap 0 1, Equiv.swap 1 2} : Set (Equiv.Perm (Fin 3))) :=
        Subgroup.subset_closure (by simp)
      have ht : Equiv.swap (1 : Fin 3) 2 ∈
          Subgroup.closure ({Equiv.swap 0 1, Equiv.swap 1 2} : Set (Equiv.Perm (Fin 3))) :=
        Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)
      have h02 : Equiv.swap (0 : Fin 3) 2 =
          Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 0 1 := by
        decide
      have hr3 : finRotate 3 = Equiv.swap 0 1 * Equiv.swap 1 2 := by decide
      have hr3' : (finRotate 3)⁻¹ = Equiv.swap 1 2 * Equiv.swap 0 1 := by decide
      rcases Equiv.Perm.fin_three_cases σ with rfl | rfl | rfl | rfl | rfl | rfl
      · exact one_mem _
      · exact hs
      · exact ht
      · rw [h02]; exact mul_mem (mul_mem hs ht) hs
      · rw [hr3]; exact mul_mem hs ht
      · rw [hr3']; exact mul_mem ht hs

private lemma sylow_two_card_eq_two_of_deltaCD_eq_five {G : Type*} [Group G] [Finite G]
    (hpf : (Nat.card G).primeFactors = {2, 3}) (h2 : Nat.card (Sylow 2 G) = 3)
    (h3 : Nat.card (Sylow 3 G) = 1) (hdelta : deltaCD G = 5)
    (hbot_not : ¬ (⊥ : Subgroup G).IsChermakDelgado)
    (htop_not : ¬ (⊤ : Subgroup G).IsChermakDelgado)
    (H₃ : Sylow 3 G) (hH₃_cd : (H₃ : Subgroup G).IsChermakDelgado) (H₂ : Sylow 2 G) :
    Nat.card H₂ = 2 := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h2_dvd : 2 ∣ Nat.card G := Nat.dvd_of_mem_primeFactors (hpf ▸ by simp)
  have h3_dvd : 3 ∣ Nat.card G := Nat.dvd_of_mem_primeFactors (hpf ▸ by simp)
  by_contra hne2
  have h4le := prime_sq_le_card_of_ne_prime Nat.prime_two h2_dvd H₂ hne2
  have hZ_ne : Subgroup.center H₂ ≠ ⊥ := by
    have : Nontrivial H₂ :=
      (H₂ : Subgroup G).nontrivial_iff_ne_bot.mpr (H₂.ne_bot_of_dvd_card h2_dvd)
    exact H₂.isPGroup.bot_lt_center.ne'
  have h2_dvd_Z : 2 ∣ Nat.card (Subgroup.center H₂) :=
    (H₂.isPGroup.to_subgroup (Subgroup.center H₂)).card_eq_or_dvd.resolve_left
      fun h1 ↦ hZ_ne (Subgroup.eq_bot_of_card_eq _ h1)
  obtain ⟨z, hz_ord⟩ := exists_prime_orderOf_dvd_card' 2 h2_dvd_Z
  let X : Subgroup G := Subgroup.zpowers ((z : H₂) : G)
  have hX_card : Nat.card X = 2 := by
    rw [Nat.card_zpowers, Subgroup.orderOf_coe, Subgroup.orderOf_coe, hz_ord]
  have hX_cd : X.IsChermakDelgado := isChermakDelgado_of_ne_bot_ne_single_ne_sylow2 hbot_not h2
    hdelta h2_dvd (top_ne_bot_of_dvd_card Nat.prime_two h2_dvd) htop_not
    (sylow_ne_top_of_dvd_card Nat.prime_two Nat.prime_three (by decide) h3_dvd)
    (X.one_lt_card_iff_ne_bot.mp (by omega)) (fun heq ↦ by
      have hc : Nat.card X = Nat.card G := by
        simpa only [Subgroup.card_top] using congrArg (fun H : Subgroup G ↦ Nat.card H) heq
      rw [hX_card] at hc; rw [← hc] at h3_dvd; exact absurd h3_dvd (by decide))
    (ne_sylow_of_card_ne Nat.prime_two H₂ (by omega))
  have hmeas_eq : X.chermakDelgadoMeasure = (H₃ : Subgroup G).chermakDelgadoMeasure :=
    (Subgroup.isChermakDelgado_iff.mp hX_cd).trans (Subgroup.isChermakDelgado_iff.mp hH₃_cd).symm
  rw [Subgroup.chermakDelgadoMeasure_def, Subgroup.chermakDelgadoMeasure_def, hX_card] at hmeas_eq
  have hH₃_dvd_CX : Nat.card H₃ ∣ Nat.card ↥(Subgroup.centralizer (X : Set G)) := by
    obtain ⟨b, hb⟩ := IsPGroup.iff_card.mp H₃.isPGroup
    have hcop : Nat.Coprime 2 (Nat.card H₃) := by
      rw [hb]; exact Nat.coprime_pow_primes 1 b Nat.prime_two Nat.prime_three (by decide)
    exact hcop.symm.dvd_of_dvd_mul_left
      ⟨Nat.card ↥(Subgroup.centralizer ((H₃ : Subgroup G) : Set G)), hmeas_eq⟩
  have hH₃_le_CX := sylow_le_of_card_dvd_of_unique Nat.prime_three H₃ h3 hH₃_dvd_CX
  have hH₂_le_CX : (H₂ : Subgroup G) ≤ Subgroup.centralizer (X : Set G) := fun g hg ↦
    Subgroup.mem_centralizer_iff.mpr fun y hy ↦ by
      obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
      have hcomm : Commute ((z : H₂) : G) g :=
        (congrArg Subtype.val (Subgroup.mem_center_iff.mp z.2 ⟨g, hg⟩)).symm
      exact (hcomm.zpow_left m).eq
  have hH₂H₃_top := sylow_sup_eq_top_of_card_mul (by decide) H₂ H₃ Nat.prime_two Nat.prime_three
    (natCard_eq_mul_sylow_two_three hpf H₂ H₃)
  have hX_le_H₃ : X ≤ (H₃ : Subgroup G) :=
    (Subgroup.centralizer_eq_top_iff_subset.mp
      (top_unique (hH₂H₃_top ▸ sup_le hH₂_le_CX hH₃_le_CX))).trans
      (center_le_of_isChermakDelgado hH₃_cd)
  have h2_dvd_H₃ : 2 ∣ Nat.card H₃ := hX_card ▸ Subgroup.card_dvd_of_le hX_le_H₃
  obtain ⟨b, hb⟩ := IsPGroup.iff_card.mp H₃.isPGroup
  rw [hb] at h2_dvd_H₃; exact absurd (Nat.prime_two.dvd_of_dvd_pow h2_dvd_H₃) (by decide)

private lemma sylow_three_card_eq_three_of_sylow_two_card_two {G : Type*} [Group G] [Finite G]
    (hpf : (Nat.card G).primeFactors = {2, 3}) (h2 : Nat.card (Sylow 2 G) = 3)
    (hdelta : deltaCD G = 5) (hbot_not : ¬ (⊥ : Subgroup G).IsChermakDelgado)
    (htop_not : ¬ (⊤ : Subgroup G).IsChermakDelgado) (H₃ : Sylow 3 G)
    (hH₃_cd : (H₃ : Subgroup G).IsChermakDelgado)
    (hsylow2_card : ∀ H₂ : Sylow 2 G, Nat.card H₂ = 2) : Nat.card H₃ = 3 := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h2_dvd : 2 ∣ Nat.card G := Nat.dvd_of_mem_primeFactors (hpf ▸ by simp)
  have h3_dvd : 3 ∣ Nat.card G := Nat.dvd_of_mem_primeFactors (hpf ▸ by simp)
  obtain ⟨H₂⟩ : Nonempty (Sylow 2 G) := inferInstance
  have hH₂_card : Nat.card H₂ = 2 := hsylow2_card H₂
  have hfac2 := factorization_eq_one_of_card_eq_prime Nat.prime_two H₂ hH₂_card
  have h2_ndvd_m : ¬ 2 ∣ Group.maxChermakDelgadoMeasure G := by
    rw [← Subgroup.isChermakDelgado_iff.mp hH₃_cd, Subgroup.chermakDelgadoMeasure_def]
    intro hdvd
    rcases Nat.prime_two.dvd_mul.mp hdvd with h2L | h2R
    · obtain ⟨b, hb⟩ := IsPGroup.iff_card.mp H₃.isPGroup
      rw [hb] at h2L; exact absurd (Nat.prime_two.dvd_of_dvd_pow h2L) (by decide)
    · rw [← pow_one 2, ← hfac2] at h2R
      obtain ⟨T, hT_le⟩ := exists_sylow_le_of_pow_dvd_card Nat.prime_two h2R
      have hH₃_le_NT : (H₃ : Subgroup G) ≤ Subgroup.normalizer ((T : Subgroup G) : Set G) :=
        le_trans (fun x hx ↦ Subgroup.mem_centralizer_iff.mpr fun t ht ↦
          (Subgroup.mem_centralizer_iff.mp (hT_le ht) x hx).symm)
          (Subgroup.centralizer_le_normalizer _)
      have hTH₃_top := sylow_sup_eq_top_of_card_mul (by decide) T H₃ Nat.prime_two Nat.prime_three
        (natCard_eq_mul_sylow_two_three hpf T H₃)
      exact not_normal_of_one_lt_natCard_sylow Nat.prime_two (by omega) T
        (Subgroup.normalizer_eq_top_iff.mp
          (top_unique (hTH₃_top ▸ sup_le Subgroup.le_normalizer hH₃_le_NT)))
  by_contra hne3
  obtain ⟨b, hb⟩ := IsPGroup.iff_card.mp H₃.isPGroup
  have h9le := prime_sq_le_card_of_ne_prime Nat.prime_three h3_dvd H₃ hne3
  have hG_card : Nat.card G = 2 * 3 ^ b := by
    rw [natCard_eq_mul_sylow_two_three hpf H₂ H₃, hH₂_card, hb]
  have hnorm_idx : (Subgroup.normalizer ((H₂ : Subgroup G) : Set G)).index = 3 := by
    have : Finite (Sylow 2 G) := finite_sylow 2 G
    exact H₂.card_eq_index_normalizer.symm.trans h2
  have h3_dvd_norm : 3 ∣ Nat.card (Subgroup.normalizer ((H₂ : Subgroup G) : Set G)) := by
    have hmul := (Subgroup.normalizer ((H₂ : Subgroup G) : Set G)).card_mul_index
    have h2le : 2 ≤ b := (Nat.pow_le_pow_iff_right (by decide : 1 < 3)).mp (by omega)
    rw [hnorm_idx, hG_card, show b = (b - 1) + 1 by omega, pow_succ] at hmul
    have hcard_eq : Nat.card (Subgroup.normalizer ((H₂ : Subgroup G) : Set G)) =
        2 * 3 ^ (b - 1) := by omega
    rw [hcard_eq]; exact dvd_mul_of_dvd_right (dvd_pow_self 3 (by omega)) 2
  obtain ⟨Y, hY_le_norm, hY_card⟩ :=
    exists_prime_order_subgroup_of_dvd_card Nat.prime_three h3_dvd_norm
  let M : Subgroup G := (H₂ : Subgroup G) ⊔ Y
  have hHY_disj : (H₂ : Subgroup G) ⊓ Y = ⊥ := Subgroup.eq_bot_of_card_eq _
    (Nat.eq_one_of_dvd_coprimes (by decide) (hH₂_card ▸ Subgroup.card_dvd_of_le inf_le_left)
      (hY_card ▸ Subgroup.card_dvd_of_le inf_le_right))
  have hM_card : Nat.card M = 6 := by
    have hmul := Subgroup.ncard_mul_mul_card_inf (H₂ : Subgroup G) Y
    rw [← Subgroup.coe_mul_of_right_le_normalizer_left (H₂ : Subgroup G) Y hY_le_norm,
      ← Nat.card_coe_set_eq, hHY_disj, Subgroup.card_bot, mul_one] at hmul
    have hmul' : Nat.card M = Nat.card H₂ * Nat.card Y := by simpa [M] using hmul
    rw [hmul', hH₂_card, hY_card]
  have hM_cd : M.IsChermakDelgado := isChermakDelgado_of_ne_bot_ne_single_ne_sylow2 hbot_not h2
    hdelta h2_dvd (top_ne_bot_of_dvd_card Nat.prime_two h2_dvd) htop_not
    (sylow_ne_top_of_dvd_card Nat.prime_two Nat.prime_three (by decide) h3_dvd)
    (M.one_lt_card_iff_ne_bot.mp (by omega)) (fun heq ↦ by
      have hc : Nat.card M = Nat.card G := by
        simpa only [Subgroup.card_top] using congrArg (fun H : Subgroup G ↦ Nat.card H) heq
      rw [hM_card, hG_card] at hc
      have : 3 ^ 2 ≤ 3 ^ b := by rw [← hb]; exact h9le
      omega)
    (fun R hR ↦ by
      have hR_card := hsylow2_card R
      have hc := congrArg (fun H : Subgroup G ↦ Nat.card H) hR
      change Nat.card R = Nat.card M at hc; omega)
  exact h2_ndvd_m (by
    rw [← Subgroup.isChermakDelgado_iff.mp hM_cd, Subgroup.chermakDelgadoMeasure_def]
    exact dvd_mul_of_dvd_left (hM_card ▸ (by decide : 2 ∣ 6)) _)

private lemma nonempty_dihedral_three_of_card_six_sylow_two_card_two {G : Type*} [Group G]
    [Finite G] (hG_card : Nat.card G = 6) (h2 : Nat.card (Sylow 2 G) = 3)
    (hsylow2_card : ∀ H₂ : Sylow 2 G, Nat.card H₂ = 2) :
    Nonempty (DihedralGroup 3 ≃* G) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Finite (Sylow 2 G) := finite_sylow 2 G
  have hnt : Nontrivial (Sylow 2 G) := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨P₁, P₂, hP₁₂⟩ := exists_pair_ne (Sylow 2 G)
  have hP₁_card : Nat.card P₁ = 2 := hsylow2_card P₁
  have hP₂_card : Nat.card P₂ = 2 := hsylow2_card P₂
  obtain ⟨s, hs_ord⟩ := exists_prime_orderOf_dvd_card' 2 (by rw [hP₁_card])
  obtain ⟨t, ht_ord⟩ := exists_prime_orderOf_dvd_card' 2 (by rw [hP₂_card])
  have hs_coe_ord : orderOf (s : G) = 2 := by rw [Subgroup.orderOf_coe, hs_ord]
  have ht_coe_ord : orderOf (t : G) = 2 := by rw [Subgroup.orderOf_coe, ht_ord]
  have hP₁_eq : (P₁ : Subgroup G) = Subgroup.zpowers (s : G) :=
    (Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr s.2) (by
      have hcard1 : Nat.card (P₁ : Subgroup G) = 2 := hP₁_card
      rw [Nat.card_zpowers, hs_coe_ord, hcard1])).symm
  have hP₂_eq : (P₂ : Subgroup G) = Subgroup.zpowers (t : G) :=
    (Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr t.2) (by
      have hcard2 : Nat.card (P₂ : Subgroup G) = 2 := hP₂_card
      rw [Nat.card_zpowers, ht_coe_ord, hcard2])).symm
  have hs_sq : (s : G) * (s : G) = 1 := by
    simpa only [sq, hs_coe_ord] using pow_orderOf_eq_one (s : G)
  have ht_sq : (t : G) * (t : G) = 1 := by
    simpa only [sq, ht_coe_ord] using pow_orderOf_eq_one (t : G)
  have hs_ne1 : (s : G) ≠ 1 := fun h1 ↦ by
    rw [h1, orderOf_one] at hs_coe_ord; exact absurd hs_coe_ord (by decide)
  have ht_ne1 : (t : G) ≠ 1 := fun h1 ↦ by
    rw [h1, orderOf_one] at ht_coe_ord; exact absurd ht_coe_ord (by decide)
  have hst_ne : (s : G) ≠ (t : G) := fun heq ↦
    hP₁₂ (Sylow.ext (hP₁_eq.trans ((congrArg Subgroup.zpowers heq).trans hP₂_eq.symm)))
  have hgen : Subgroup.closure ({(s : G), (t : G)} : Set G) = ⊤ := by
    let K := Subgroup.closure ({(s : G), (t : G)} : Set G)
    have hP₁_le : (P₁ : Subgroup G) ≤ K := by
      rw [hP₁_eq, Subgroup.zpowers_le]; exact Subgroup.subset_closure (by simp)
    have ht_not_mem : (t : G) ∉ (P₁ : Subgroup G) := fun hmem ↦ by
      have hcard1 : Nat.card (P₁ : Subgroup G) = 2 := hP₁_card
      have hcard2 : Nat.card (P₂ : Subgroup G) = 2 := hP₂_card
      exact hP₁₂ (Sylow.ext (Subgroup.eq_of_le_of_card_ge
        (by rw [hP₂_eq, Subgroup.zpowers_le]; exact hmem) (by omega))).symm
    have hP₁_lt : (P₁ : Subgroup G) < K := lt_of_le_of_ne hP₁_le fun heq ↦
      ht_not_mem (by rw [heq]; exact Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl))
    have h2_lt : 2 < Nat.card K := by
      have hlt := Subgroup.card_lt_of_lt hP₁_lt
      have hcard1 : Nat.card (P₁ : Subgroup G) = 2 := hP₁_card
      change Nat.card (P₁ : Subgroup G) < Nat.card K at hlt; omega
    have h2_dvd_K : 2 ∣ Nat.card K := by
      have hcard1 : Nat.card (P₁ : Subgroup G) = 2 := hP₁_card
      exact hcard1 ▸ Subgroup.card_dvd_of_le hP₁_le
    have hK_dvd6 : Nat.card K ∣ 6 := hG_card ▸ Subgroup.card_subgroup_dvd_card K
    have hK_le6 : Nat.card K ≤ 6 := Nat.le_of_dvd (by decide) hK_dvd6
    rcases h2_dvd_K with ⟨q, hq⟩
    have hK_eq6 : Nat.card K = 6 := (show Nat.card K = 4 ∨ Nat.card K = 6 by omega).resolve_left
      fun h4 ↦ by rw [h4] at hK_dvd6; exact absurd hK_dvd6 (by decide)
    exact Subgroup.eq_top_of_card_eq K (hK_eq6.trans hG_card.symm)
  have hst_ord : orderOf ((s : G) * (t : G)) = 3 := by
    have hpos : 0 < orderOf ((s : G) * (t : G)) := orderOf_pos _
    have hdvd6 : orderOf ((s : G) * (t : G)) ∣ 6 :=
      hG_card ▸ orderOf_dvd_natCard ((s : G) * (t : G))
    have hle6 : orderOf ((s : G) * (t : G)) ≤ 6 := Nat.le_of_dvd (by decide) hdvd6
    have hne1 : orderOf ((s : G) * (t : G)) ≠ 1 := fun h1 ↦
      hst_ne (mul_left_cancel (a := (s : G)) ((orderOf_eq_one_iff.mp h1).trans hs_sq.symm)).symm
    have hne2 : orderOf ((s : G) * (t : G)) ≠ 2 := fun h2' ↦ by
      have hsq : ((s : G) * (t : G)) * ((s : G) * (t : G)) = 1 := by
        simpa only [sq, h2'] using pow_orderOf_eq_one ((s : G) * (t : G))
      have hcomm : (s : G) * (t : G) = (t : G) * (s : G) := by
        calc (s : G) * (t : G) = ((s : G) * (t : G))⁻¹ := (inv_eq_of_mul_eq_one_right hsq).symm
          _ = (t : G)⁻¹ * (s : G)⁻¹ := mul_inv_rev _ _
          _ = (t : G) * (s : G) := by
              rw [inv_eq_of_mul_eq_one_right ht_sq, inv_eq_of_mul_eq_one_right hs_sq]
      have hcomm_closure : ∀ g ∈ Subgroup.closure ({(s : G), (t : G)} : Set G),
          g * (s : G) = (s : G) * g := fun g hg ↦ by
        induction hg using Subgroup.closure_induction with
        | mem x hx => rcases hx with rfl | rfl <;> [exact rfl; exact hcomm.symm]
        | one => rw [one_mul, mul_one]
        | mul _ _ _ _ hx hy => rw [mul_assoc, hy, ← mul_assoc, hx, mul_assoc]
        | inv x _ hx =>
          calc x⁻¹ * (s : G) = x⁻¹ * ((s : G) * x) * x⁻¹ := by rw [mul_assoc, mul_inv_cancel_right]
            _ = x⁻¹ * (x * (s : G)) * x⁻¹ := by rw [hx]
            _ = (s : G) * x⁻¹ := by rw [inv_mul_cancel_left]
      have hP₁_norm : (P₁ : Subgroup G).Normal := Subgroup.normal_of_le_center (by
        rw [hP₁_eq, Subgroup.zpowers_le]
        exact Subgroup.mem_center_iff.mpr fun g ↦ hcomm_closure g (hgen ▸ Subgroup.mem_top g))
      exact not_normal_of_one_lt_natCard_sylow Nat.prime_two (by omega) P₁ hP₁_norm
    have hne6 : orderOf ((s : G) * (t : G)) ≠ 6 := fun h6 ↦ by
      have hz_top : Subgroup.zpowers ((s : G) * (t : G)) = ⊤ :=
        Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers, h6, hG_card])
      have : IsCyclic G := ⟨⟨(s : G) * (t : G), fun g ↦
        Subgroup.mem_zpowers_iff.mp (hz_top ▸ Subgroup.mem_top g)⟩⟩
      have : IsMulCommutative G := IsCyclic.isMulCommutative
      exact not_normal_of_one_lt_natCard_sylow Nat.prime_two (by omega) P₁ inferInstance
    rcases (show orderOf ((s : G) * (t : G)) = 3 ∨ orderOf ((s : G) * (t : G)) = 4 ∨
        orderOf ((s : G) * (t : G)) = 5 by omega) with h3' | h4' | h5'
    · exact h3'
    · rw [h4'] at hdvd6; exact absurd hdvd6 (by decide)
    · rw [h5'] at hdvd6; exact absurd hdvd6 (by decide)
  exact ⟨TauCeti.dihedralGroupMulEquiv hs_sq ht_sq hs_ne1 ht_ne1 hst_ord hgen⟩

/-- Every finite non-nilpotent group $G$ satisfying $\delta_{\mathcal{CD}}(G) = 5$ is isomorphic to
the symmetric group $S_3$ (`Equiv.Perm (Fin 3)`). -/
theorem nonempty_mulEquiv_perm_fin_three_of_not_isNilpotent_deltaCD_eq_five {G : Type*} [Group G]
    [Finite G] (hnil : ¬ Group.IsNilpotent G) (hdelta : deltaCD G = 5) :
    Nonempty (G ≃* Equiv.Perm (Fin 3)) := by
  have hstruc : (Nat.card G).primeFactors = {2, 3} ∧ Nat.card (Sylow 2 G) = 3 ∧
      Nat.card (Sylow 3 G) = 1 := by
    rcases nonNilpotent_le_five_nontrivialSylow_structure hnil
      (hdelta ▸ natCard_nontrivialSylowSubgroups_le_deltaCD G) with
      h1 | ⟨hpf2, h2_1, h3_4⟩ | ⟨r, hr, h5r, hpf3, h2_3, h3_1, hr_1⟩
    · exact h1
    · exfalso
      have : Finite (Sylow 2 G) := finite_sylow 2 G
      have : Subsingleton (Sylow 2 G) := Finite.card_le_one_iff_subsingleton.mp h2_1.le
      have := five_lt_deltaCD_of_four_sylow_three_normal_sylow_two hpf2.subset h3_4
        fun P ↦ Sylow.normal_of_subsingleton P
      omega
    · exact False.elim (not_three_one_one_of_deltaCD_eq_five hdelta hr h5r hpf3 h2_3 h3_1 hr_1)
  obtain ⟨hpf, h2, h3⟩ := hstruc
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : Finite (Sylow 3 G) := finite_sylow 3 G
  have h3_norm : ∀ P : Sylow 3 G, (P : Subgroup G).Normal := fun P ↦ by
    have : Subsingleton (Sylow 3 G) := Finite.card_le_one_iff_subsingleton.mp h3.le
    exact Sylow.normal_of_subsingleton P
  have hbot_not := not_isChermakDelgado_bot_of_three_sylow_two_normal_sylow_three hpf.subset h2
    h3_norm hdelta
  obtain ⟨H₃⟩ : Nonempty (Sylow 3 G) := inferInstance
  have hH₃_cd := isChermakDelgado_sylow_three_of_three_sylow_two_deltaCD_eq_five hpf.subset h2
    h3_norm hdelta H₃
  have htop_not : ¬ (⊤ : Subgroup G).IsChermakDelgado := fun htop_cd ↦ by
    obtain ⟨Q, hQ_norm⟩ := normal_sylow_compl_of_isChermakDelgado_sylow_top Nat.prime_three
      Nat.prime_two (by decide) (fun P Q ↦ (natCard_eq_mul_sylow_two_three hpf Q P).trans
        (mul_comm _ _)) H₃ hH₃_cd htop_cd
    exact not_normal_of_one_lt_natCard_sylow Nat.prime_two (by omega) Q hQ_norm
  have hsylow2_card : ∀ H₂ : Sylow 2 G, Nat.card H₂ = 2 :=
    sylow_two_card_eq_two_of_deltaCD_eq_five hpf h2 h3 hdelta hbot_not htop_not H₃ hH₃_cd
  have hH₃_card3 : Nat.card H₃ = 3 :=
    sylow_three_card_eq_three_of_sylow_two_card_two hpf h2 hdelta hbot_not htop_not H₃ hH₃_cd
      hsylow2_card
  obtain ⟨H₂⟩ : Nonempty (Sylow 2 G) := inferInstance
  have hG_card : Nat.card G = 6 := by
    rw [natCard_eq_mul_sylow_two_three hpf H₂ H₃, hsylow2_card H₂, hH₃_card3]
  obtain ⟨e⟩ := nonempty_dihedral_three_of_card_six_sylow_two_card_two hG_card h2 hsylow2_card
  exact ⟨e.symm.trans dihedralThreeMulEquivPermFinThree⟩

end ClassificationFive

end Papers.arxiv_2211_14910
