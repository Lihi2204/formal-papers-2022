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

public import Papers.arxiv_2211_14910.Nilpotency

import TauCeti.GroupTheory.Perm.FinThree.Basic

/-!
# Sylow Structure for Non-Nilpotent Groups with $\delta_{\mathcal{CD}}(G) = 5$

Shared Sylow-counting and Chermak–Delgado exclusion helpers, the three-branch Sylow classification
of finite non-nilpotent groups with at most five nontrivial Sylow subgroups, elimination of the
three-prime $(3, 1, 1)$ configuration when $\delta_{\mathcal{CD}}(G) = 5$, the explicit witness
`Equiv.Perm (Fin 3) × Multiplicative (ZMod 5)` showing that five Sylow subgroups do not force a
$\{2, 3\}$-group, and the exclusion of the $(n_2, n_3) = (1, 4)$ configuration
(Burrell–Cocke–McCulloch, `arXiv:2211.14910v1`).

## Main declarations

- `Papers.arxiv_2211_14910.nonNilpotent_le_five_nontrivialSylow_structure`: three-branch Sylow
  classification of finite non-nilpotent groups having at most five nontrivial Sylow subgroups.
- `Papers.arxiv_2211_14910.not_three_one_one_of_deltaCD_eq_five`: elimination of the
  $\{2, 3, r\}$ branch with $(n_2, n_3, n_r) = (3, 1, 1)$ when $\delta_{\mathcal{CD}}(G) = 5$.
- `Papers.arxiv_2211_14910.perm_fin_three_prod_zmod_five_sylow_witness`: concrete witness
  $\mathrm{Sym}(\mathrm{Fin}\, 3) \times \mathrm{Multiplicative}(\mathbb{Z}/5\mathbb{Z})$ showing
  that a non-nilpotent group with five nontrivial Sylow subgroups need not be a $\{2, 3\}$-group.
- `Papers.arxiv_2211_14910.five_lt_deltaCD_of_four_sylow_three_normal_sylow_two`:
  $\delta_{\mathcal{CD}}(G) > 5$ for finite $\{2, 3\}$-groups with $n_3(G) = 4$ and normal Sylow
  $2$-subgroup.

## Source correspondence

- `s3_alternative.tex` (lines 1–19, `arXiv:2211.14910v1`):
  - Non-nilpotent groups with $\le 5$ Sylow subgroups (`s3_alternative.tex` line 4):
    `nonNilpotent_le_five_nontrivialSylow_structure`, `not_three_one_one_of_deltaCD_eq_five`,
    `perm_fin_three_prod_zmod_five_sylow_witness`.
  - `lem: 1_2_4_3` (`s3_alternative.tex` lines 6–19):
    `five_lt_deltaCD_of_four_sylow_three_normal_sylow_two`.

## Formalization Notes

- `s3_alternative.tex` (line 4, `arXiv:2211.14910v1`): the opening
  sentence claims that if a finite non-nilpotent group has either four or five Sylow subgroups,
  then it is a $\{2, 3\}$-group. While true for four Sylow subgroups, it fails for five:
  $\mathrm{Sym}(\mathrm{Fin}\, 3) \times \mathrm{Multiplicative}(\mathbb{Z}/5\mathbb{Z})$ is
  non-nilpotent of order $30 = 2 \cdot 3 \cdot 5$ with $n_2 = 3$, $n_3 = 1$, $n_5 = 1$, and $5$
  nontrivial Sylow subgroups (`perm_fin_three_prod_zmod_five_sylow_witness`).
  `nonNilpotent_le_five_nontrivialSylow_structure` records all three branches, and
  `not_three_one_one_of_deltaCD_eq_five` eliminates the $\{2, 3, r\}$ branch under
  $\delta_{\mathcal{CD}}(G) = 5$.
-/

public section

namespace Papers.arxiv_2211_14910

/-! ### 1. Shared Sylow, Subgroup-Counting, and Chermak–Delgado Helpers -/

section Helpers

private lemma finite_sylow (p : ℕ) (G : Type*) [Group G] [Finite G] : Finite (Sylow p G) :=
  have : Finite (Subgroup G) :=
    Finite.of_injective (fun H : Subgroup G ↦ (H : Set G)) SetLike.coe_injective
  Finite.of_injective (fun P : Sylow p G ↦ (P : Subgroup G)) (fun _ _ h ↦ Sylow.ext h)

private lemma one_le_natCard_sylow {G : Type*} [Group G] [Finite G] (p : ℕ) :
    1 ≤ Nat.card (Sylow p G) := by
  have : Finite (Sylow p G) := finite_sylow p G
  exact Nat.card_pos

private lemma add_one_le_natCard_sylow_of_one_lt {G : Type*} [Group G] [Finite G] {p : ℕ}
    (hp : p.Prime) (hlt : 1 < Nat.card (Sylow p G)) : p + 1 ≤ Nat.card (Sylow p G) := by
  have : Fact p.Prime := ⟨hp⟩
  have : Finite (Sylow p G) := finite_sylow p G
  obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' (one_le_natCard_sylow p)).mp
    (card_sylow_modEq_one p G).symm
  have hk_pos : 1 ≤ k := Nat.pos_of_ne_zero fun h ↦ by rw [h, mul_zero] at hk; omega
  have hle : p * 1 ≤ p * k := Nat.mul_le_mul_left p hk_pos
  omega

private lemma exists_prime_dvd_natCard_sylow {G : Type*} [Group G] [Finite G] {p : ℕ}
    (hp : p.Prime) (hlt : 1 < Nat.card (Sylow p G)) :
    ∃ q ∈ (Nat.card G).primeFactors, q ≠ p ∧ q ∣ Nat.card (Sylow p G) := by
  have : Fact p.Prime := ⟨hp⟩
  have : Finite (Sylow p G) := finite_sylow p G
  obtain ⟨q, hq, hqdvd⟩ := Nat.exists_prime_and_dvd hlt.ne'
  obtain ⟨P⟩ : Nonempty (Sylow p G) := inferInstance
  have hqG : q ∣ Nat.card G :=
    hqdvd.trans (P.card_dvd_index.trans (P : Subgroup G).index_dvd_card)
  exact ⟨q, Nat.mem_primeFactors.mpr ⟨hq, hqG, Nat.card_pos.ne'⟩,
    fun heq ↦ not_dvd_card_sylow (p := p) (G := G) (heq ▸ hqdvd), hqdvd⟩

private lemma exists_prime_one_lt_natCard_sylow_of_not_isNilpotent {G : Type*} [Group G]
    [Finite G] (hnil : ¬ Group.IsNilpotent G) :
    ∃ p ∈ (Nat.card G).primeFactors, 1 < Nat.card (Sylow p G) := by
  have hnot_all : ¬ ∀ (p : ℕ) (_ : Fact p.Prime) (P : Sylow p G), (P : Subgroup G).Normal :=
    fun hall ↦ hnil ((Group.isNilpotent_of_finite_tfae.out 1 4 rfl rfl).mpr hall)
  push Not at hnot_all
  obtain ⟨p, hp_fact, P, hP_not_norm⟩ := hnot_all
  have : Finite (Sylow p G) := finite_sylow p G
  have hP_ne : (P : Subgroup G) ≠ ⊥ := fun hbot ↦ hP_not_norm (hbot ▸ Subgroup.normal_bot)
  have hlt : 1 < Nat.card (Sylow p G) := by
    by_contra hle
    have : Subsingleton (Sylow p G) := Finite.card_le_one_iff_subsingleton.mp (by omega)
    exact hP_not_norm (Sylow.normal_of_subsingleton P)
  have : Fact p.Prime := hp_fact
  obtain ⟨a, ha⟩ := IsPGroup.iff_card.mp P.isPGroup
  have h1 : 1 < Nat.card P := (P : Subgroup G).one_lt_card_iff_ne_bot.mpr hP_ne
  have ha0 : a ≠ 0 := fun h ↦ by rw [h, pow_zero] at ha; exact h1.ne' ha
  exact ⟨p, Nat.mem_primeFactors.mpr ⟨hp_fact.out,
    (ha ▸ dvd_pow_self p ha0).trans (P : Subgroup G).card_subgroup_dvd_card,
    Nat.card_pos.ne'⟩, hlt⟩

/-- If a finite group $G$ has more than one Sylow $p$-subgroup ($p$ prime), then no Sylow
$p$-subgroup of $G$ is normal. -/
theorem not_normal_of_one_lt_natCard_sylow {G : Type*} [Group G] [Finite G] {p : ℕ}
    (hp : p.Prime) (hlt : 1 < Nat.card (Sylow p G)) (P : Sylow p G) :
    ¬ (P : Subgroup G).Normal := fun hnorm ↦ by
  have : Fact p.Prime := ⟨hp⟩
  have : Unique (Sylow p G) := Sylow.unique_of_normal P hnorm
  have h1 : Nat.card (Sylow p G) = 1 := Nat.card_unique
  omega

private lemma not_isChermakDelgado_of_one_lt_natCard_sylow {G : Type*} [Group G] [Finite G]
    {p : ℕ} (hp : p.Prime) (hlt : 1 < Nat.card (Sylow p G)) (P : Sylow p G) :
    ¬ (P : Subgroup G).IsChermakDelgado :=
  fun hcd ↦ not_normal_of_one_lt_natCard_sylow hp hlt P (normal_of_sylow_isChermakDelgado hcd hp)

/-- If a finite group $G$ has more than one Sylow $p$-subgroup ($p$ prime), then $p$ divides
$\lvert G \rvert$. -/
theorem dvd_card_of_one_lt_natCard_sylow {G : Type*} [Group G] [Finite G] {p : ℕ}
    (hp : p.Prime) (hlt : 1 < Nat.card (Sylow p G)) : p ∣ Nat.card G := by
  by_contra hndvd
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨P⟩ : Nonempty (Sylow p G) := inferInstance
  have hP1 : Nat.card P = 1 := by
    rw [P.card_eq_multiplicity, Nat.factorization_eq_zero_of_not_dvd hndvd, pow_zero]
  exact not_normal_of_one_lt_natCard_sylow hp hlt P
    (Subgroup.eq_bot_of_card_eq _ hP1 ▸ Subgroup.normal_bot)

/-- In a finite group $G$, the underlying subgroups of `Sylow p G` form a finite set of
cardinality $n_p(G)$. -/
theorem exists_sylow_finset (p : ℕ) (G : Type*) [Group G] [Finite G] :
    ∃ S : Finset (Subgroup G), S.card = Nat.card (Sylow p G) ∧
      ∀ H : Subgroup G, H ∈ S ↔ ∃ P : Sylow p G, (P : Subgroup G) = H := by
  classical
  have : Fintype (Sylow p G) := Fintype.ofFinite (Sylow p G)
  refine ⟨Finset.univ.image (fun P : Sylow p G ↦ (P : Subgroup G)), ?_, fun _ ↦ by simp⟩
  rw [Finset.card_image_of_injective _ (fun _ _ h ↦ Sylow.ext h), Finset.card_univ,
    Nat.card_eq_fintype_card]

private lemma isChermakDelgado_of_notMem_of_card_eq_deltaCD {G : Type*} [Group G] [Finite G]
    {S : Finset (Subgroup G)} (hS : ∀ H ∈ S, ¬ H.IsChermakDelgado)
    (hcard : S.card = deltaCD G) {K : Subgroup G} (hK : K ∉ S) : K.IsChermakDelgado := by
  classical
  by_contra hK_not
  have hle := card_le_deltaCD_of_forall_not_isChermakDelgado (insert K S) fun H hH ↦
    (Finset.mem_insert.mp hH).elim (fun h ↦ h ▸ hK_not) (hS H)
  rw [Finset.card_insert_of_notMem hK, hcard] at hle; omega

private lemma isChermakDelgado_of_excl_sylow {G : Type*} [Group G] [Finite G]
    (hbot : ¬ (⊥ : Subgroup G).IsChermakDelgado) {p : ℕ} (hp : p.Prime)
    (hp_dvd : p ∣ Nat.card G) (hp_lt : 1 < Nat.card (Sylow p G))
    (E : Finset (Subgroup G)) (hE_bot : (⊥ : Subgroup G) ∉ E)
    (hE_not_cd : ∀ H ∈ E, ¬ H.IsChermakDelgado)
    (hE_syl : ∀ H ∈ E, ∀ P : Sylow p G, (P : Subgroup G) ≠ H)
    (hdelta : Nat.card (Sylow p G) + 1 + E.card = deltaCD G) {K : Subgroup G}
    (hK_bot : K ≠ ⊥) (hK_E : K ∉ E) (hK_syl : ∀ P : Sylow p G, (P : Subgroup G) ≠ K) :
    K.IsChermakDelgado := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨S, hS_card, hS_mem⟩ := exists_sylow_finset p G
  have hbot_not : (⊥ : Subgroup G) ∉ S := fun hm ↦
    let ⟨P, hP⟩ := (hS_mem ⊥).mp hm; P.ne_bot_of_dvd_card hp_dvd hP
  have hdisj : Disjoint E S := Finset.disjoint_left.mpr fun H hHE hHS ↦
    let ⟨P, hP⟩ := (hS_mem H).mp hHS; hE_syl H hHE P hP
  refine isChermakDelgado_of_notMem_of_card_eq_deltaCD (S := insert ⊥ (E ∪ S)) (fun H hH ↦ ?_)
    (by rw [Finset.card_insert_of_notMem (by simp [hE_bot, hbot_not]),
      Finset.card_union_of_disjoint hdisj, hS_card]; omega) fun hm ↦ ?_
  · rcases Finset.mem_insert.mp hH with rfl | h1
    · exact hbot
    · rcases Finset.mem_union.mp h1 with hHE | hHS
      · exact hE_not_cd H hHE
      · obtain ⟨P, rfl⟩ := (hS_mem H).mp hHS
        exact not_isChermakDelgado_of_one_lt_natCard_sylow hp hp_lt P
  · rcases Finset.mem_insert.mp hm with rfl | h1
    · exact hK_bot rfl
    · rcases Finset.mem_union.mp h1 with hKE | hKS
      · exact hK_E hKE
      · obtain ⟨P, hP⟩ := (hS_mem K).mp hKS; exact hK_syl P hP

/-- When $\delta_{\mathcal{CD}}(G) = 5$, $n_2(G) = 3$, $\bot \notin \mathcal{CD}(G)$, and a
nontrivial non-Sylow-$2$ subgroup $A$ also lies outside $\mathcal{CD}(G)$, every subgroup $K$
distinct from $\bot$, $A$, and the Sylow $2$-subgroups belongs to $\mathcal{CD}(G)$. -/
theorem isChermakDelgado_of_ne_bot_ne_single_ne_sylow2 {G : Type*} [Group G] [Finite G]
    (hbot : ¬ (⊥ : Subgroup G).IsChermakDelgado) (h2 : Nat.card (Sylow 2 G) = 3)
    (hdelta : deltaCD G = 5) (h2_dvd : 2 ∣ Nat.card G) {A : Subgroup G} (hA_bot : A ≠ ⊥)
    (hA_not_cd : ¬ A.IsChermakDelgado) (hA_syl : ∀ P : Sylow 2 G, (P : Subgroup G) ≠ A)
    {K : Subgroup G} (hK_bot : K ≠ ⊥) (hK_A : K ≠ A)
    (hK_syl : ∀ P : Sylow 2 G, (P : Subgroup G) ≠ K) : K.IsChermakDelgado := by
  classical
  exact isChermakDelgado_of_excl_sylow hbot Nat.prime_two h2_dvd (by omega) {A}
    (by simp [hA_bot.symm]) (fun H hH ↦ (Finset.mem_singleton.mp hH).symm ▸ hA_not_cd)
    (fun H hH P hP ↦ hA_syl P (hP.trans (Finset.mem_singleton.mp hH)))
    (by simp [h2, hdelta]) hK_bot (by simp [hK_A]) hK_syl

/-- If a prime $p$ divides $\lvert G \rvert$, then $\top \ne \bot$ in $\mathrm{Sub}(G)$. -/
theorem top_ne_bot_of_dvd_card {G : Type*} [Group G] {p : ℕ} (hp : p.Prime)
    (hdvd : p ∣ Nat.card G) : (⊤ : Subgroup G) ≠ ⊥ := fun heq ↦ by
  have h1 : Nat.card G = 1 := by rw [← Subgroup.card_top, heq, Subgroup.card_bot]
  rw [h1] at hdvd; exact hp.not_dvd_one hdvd

/-- If distinct primes $p \ne q$ satisfy $q \mid \lvert G \rvert$, then no Sylow $p$-subgroup of
$G$ equals $\top$. -/
theorem sylow_ne_top_of_dvd_card {G : Type*} [Group G] [Finite G] {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hq_dvd : q ∣ Nat.card G) (P : Sylow p G) :
    (P : Subgroup G) ≠ ⊤ := fun hP ↦ by
  have : Fact p.Prime := ⟨hp⟩
  have hcard : Nat.card P = Nat.card G := by
    simpa only [Subgroup.card_top] using congrArg (fun H : Subgroup G ↦ Nat.card H) hP
  obtain ⟨a, ha⟩ := IsPGroup.iff_card.mp P.isPGroup
  rw [← hcard, ha] at hq_dvd
  exact hpq ((Nat.Prime.dvd_iff_eq hp hq.ne_one).mp (hq.dvd_of_dvd_pow hq_dvd))

/-- For distinct primes $p \ne q$ with $p \mid \lvert G \rvert$, a Sylow $p$-subgroup and a Sylow
$q$-subgroup have distinct underlying subgroups. -/
theorem sylow_ne_sylow_of_ne {G : Type*} [Group G] [Finite G] {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hp_dvd : p ∣ Nat.card G)
    (P : Sylow p G) (Q : Sylow q G) : (P : Subgroup G) ≠ (Q : Subgroup G) := fun heq ↦ by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  have hdisj : (P : Subgroup G) ⊓ (Q : Subgroup G) = ⊥ :=
    disjoint_iff.mp (IsPGroup.disjoint_of_ne p q hpq _ _ P.isPGroup Q.isPGroup)
  rw [heq, inf_idem] at hdisj
  exact P.ne_bot_of_dvd_card hp_dvd (heq.trans hdisj)

/-- If $P$ and $Q$ are Sylow subgroups for distinct primes $p \ne q$ with
$\lvert G \rvert = \lvert P \rvert \cdot \lvert Q \rvert$, then $P \sqcup Q = \top$. -/
theorem sylow_sup_eq_top_of_card_mul {G : Type*} [Group G] [Finite G] {p q : ℕ}
    (hpq : p ≠ q) (P : Sylow p G) (Q : Sylow q G) (hp : p.Prime) (hq : q.Prime)
    (hG : Nat.card G = Nat.card P * Nat.card Q) :
    (P : Subgroup G) ⊔ (Q : Subgroup G) = ⊤ := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  have hdisj : (P : Subgroup G) ⊓ (Q : Subgroup G) = ⊥ :=
    disjoint_iff.mp (IsPGroup.disjoint_of_ne p q hpq _ _ P.isPGroup Q.isPGroup)
  have hmul := Subgroup.card_mul_card_le_card_sup_mul_card_inf (P : Subgroup G) (Q : Subgroup G)
  rw [hdisj, Subgroup.card_bot, mul_one, ← hG] at hmul
  exact Subgroup.eq_top_of_card_eq _
    (le_antisymm (Nat.card_le_card_of_injective _ Subtype.val_injective) hmul)

/-- If a Sylow $p$-subgroup of a finite group $G$ has order $p$, then the $p$-adic valuation of
$\lvert G \rvert$ equals $1$. -/
theorem factorization_eq_one_of_card_eq_prime {G : Type*} [Group G] [Finite G] {p : ℕ}
    (hp : p.Prime) (P : Sylow p G) (hP : Nat.card P = p) : (Nat.card G).factorization p = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hc := P.card_eq_multiplicity; rw [hP] at hc
  exact Nat.pow_right_injective hp.one_lt (hc.symm.trans (pow_one p).symm)

/-- Cauchy's theorem in subgroup form: if a prime $p$ divides $\lvert H \rvert$, then $H$ contains
a subgroup of order $p$. -/
theorem exists_prime_order_subgroup_of_dvd_card {G : Type*} [Group G] [Finite G] {p : ℕ}
    (hp : p.Prime) {H : Subgroup G} (hdvd : p ∣ Nat.card H) :
    ∃ K : Subgroup G, K ≤ H ∧ Nat.card K = p := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' p hdvd
  exact ⟨Subgroup.zpowers (x : G), Subgroup.zpowers_le.mpr x.2,
    by rw [Nat.card_zpowers, Subgroup.orderOf_coe, hx]⟩

/-- If $p^{\nu_p(\lvert G \rvert)}$ divides $\lvert C \rvert$ for a subgroup $C \le G$, then $C$
contains a Sylow $p$-subgroup of $G$. -/
theorem exists_sylow_le_of_pow_dvd_card {G : Type*} [Group G] [Finite G] {p : ℕ}
    (hp : p.Prime) {C : Subgroup G}
    (hdvd : p ^ (Nat.card G).factorization p ∣ Nat.card C) :
    ∃ Q : Sylow p G, (Q : Subgroup G) ≤ C := by
  have : Fact p.Prime := ⟨hp⟩
  have hle : (Nat.card G).factorization p ≤ (Nat.card C).factorization p :=
    (hp.pow_dvd_iff_le_factorization Nat.card_pos.ne').mp hdvd
  have hge : (Nat.card C).factorization p ≤ (Nat.card G).factorization p :=
    (Nat.factorization_le_iff_dvd Nat.card_pos.ne' Nat.card_pos.ne').mpr
      C.card_subgroup_dvd_card p
  have hfac : (Nat.card C).factorization p = (Nat.card G).factorization p := by omega
  obtain ⟨Q₀⟩ : Nonempty (Sylow p C) := inferInstance
  let Q : Subgroup G := (Q₀ : Subgroup C).map C.subtype
  have hQ_card : Nat.card Q = p ^ (Nat.card G).factorization p := by
    let e := ((Q₀ : Subgroup C).equivMapOfInjective C.subtype C.subtype_injective).toEquiv
    rw [← Nat.card_congr e, Q₀.card_eq_multiplicity, hfac]
  exact ⟨Sylow.ofCard Q hQ_card, Subgroup.map_subtype_le (Q₀ : Subgroup C)⟩

/-- If $\mathrm{primeFactors}(\lvert G \rvert) \subseteq \{2, 3\}$ and both $2$ and $3$ divide
$\lvert G \rvert$, then $\mathrm{primeFactors}(\lvert G \rvert) = \{2, 3\}$. -/
theorem primeFactors_eq_pair_of_subset_two_three {G : Type*} [Group G] [Finite G]
    (hpf : (Nat.card G).primeFactors ⊆ {2, 3}) (h2 : 2 ∣ Nat.card G) (h3 : 3 ∣ Nat.card G) :
    (Nat.card G).primeFactors = {2, 3} := by
  refine Finset.Subset.antisymm hpf fun p hp ↦ ?_
  rcases Finset.mem_insert.mp hp with rfl | hp3
  · exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2, Nat.card_pos.ne'⟩
  · obtain rfl := Finset.mem_singleton.mp hp3
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3, Nat.card_pos.ne'⟩

/-- In a finite group with $\mathrm{primeFactors}(\lvert G \rvert) = \{2, 3\}$, the group order
factors as $\lvert G \rvert = \lvert P_2 \rvert \cdot \lvert P_3 \rvert$ for any Sylow
$2$-subgroup $P_2$ and Sylow $3$-subgroup $P_3$. -/
theorem natCard_eq_mul_sylow_two_three {G : Type*} [Group G] [Finite G]
    (hpf : (Nat.card G).primeFactors = {2, 3}) (P₂ : Sylow 2 G) (P₃ : Sylow 3 G) :
    Nat.card G = Nat.card P₂ * Nat.card P₃ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rw [Nat.prod_primeFactors_pow_factorization Nat.card_pos.ne', hpf,
    Finset.prod_pair (by decide), P₂.card_eq_multiplicity, P₃.card_eq_multiplicity]

/-- In a finite $\{p, q\}$-group ($p \ne q$ primes), if both a Sylow $p$-subgroup $P$ and $\top$
belong to $\mathcal{CD}(G)$, then $G$ has a normal Sylow $q$-subgroup. -/
theorem normal_sylow_compl_of_isChermakDelgado_sylow_top {G : Type*} [Group G] [Finite G]
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hG : ∀ (P : Sylow p G) (Q : Sylow q G), Nat.card G = Nat.card P * Nat.card Q)
    (P : Sylow p G) (hP_cd : (P : Subgroup G).IsChermakDelgado)
    (htop_cd : (⊤ : Subgroup G).IsChermakDelgado) :
    ∃ Q : Sylow q G, (Q : Subgroup G).Normal := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨Q₀⟩ : Nonempty (Sylow q G) := inferInstance
  let C : Subgroup G := Subgroup.centralizer ((P : Subgroup G) : Set G)
  have hmeas_eq : (P : Subgroup G).chermakDelgadoMeasure =
      (⊤ : Subgroup G).chermakDelgadoMeasure :=
    (Subgroup.isChermakDelgado_iff.mp hP_cd).trans (Subgroup.isChermakDelgado_iff.mp htop_cd).symm
  rw [Subgroup.chermakDelgadoMeasure_def, Subgroup.chermakDelgadoMeasure_top, P.coe_coe]
    at hmeas_eq
  have hQ₀_dvd : Nat.card Q₀ ∣ Nat.card C := by
    have hG_dvd : Nat.card G ∣ Nat.card P * Nat.card C :=
      ⟨Nat.card ↥(Subgroup.center G), hmeas_eq⟩
    rw [hG P Q₀] at hG_dvd
    exact Nat.dvd_of_mul_dvd_mul_left Nat.card_pos hG_dvd
  rw [Q₀.card_eq_multiplicity] at hQ₀_dvd
  obtain ⟨Q, hQ_le_C⟩ := exists_sylow_le_of_pow_dvd_card hq hQ₀_dvd
  have hP_le_cent_Q : (P : Subgroup G) ≤ Subgroup.centralizer ((Q : Subgroup G) : Set G) :=
    fun x hx ↦ Subgroup.mem_centralizer_iff.mpr fun y hy ↦
      (Subgroup.mem_centralizer_iff.mp (hQ_le_C hy) x hx).symm
  have hPQ_top := sylow_sup_eq_top_of_card_mul hpq P Q hp hq (hG P Q)
  have hle_norm : (P : Subgroup G) ⊔ (Q : Subgroup G) ≤
      Subgroup.normalizer ((Q : Subgroup G) : Set G) :=
    sup_le (hP_le_cent_Q.trans (Subgroup.centralizer_le_normalizer _)) Subgroup.le_normalizer
  exact ⟨Q, Subgroup.normalizer_eq_top_iff.mp (top_unique (hPQ_top ▸ hle_norm))⟩

end Helpers

/-! ### 2. Sharp Non-Nilpotent $\le 5$ Sylow Structure & Erratum Witness -/

section SylowFive

/-- Any finite non-nilpotent group with at most five nontrivial Sylow subgroups falls into one of
three configurations: $\{2, 3\}$-group with $(n_2, n_3) = (3, 1)$, $\{2, 3\}$-group with
$(n_2, n_3) = (1, 4)$, or $\{2, 3, r\}$-group ($r \ge 5$ prime) with $(n_2, n_3, n_r) = (3, 1, 1)$.
-/
theorem nonNilpotent_le_five_nontrivialSylow_structure {G : Type*} [Group G] [Finite G]
    (hnil : ¬ Group.IsNilpotent G) (h5 : Nat.card (nontrivialSylowSubgroups G) ≤ 5) :
    ((Nat.card G).primeFactors = {2, 3} ∧ Nat.card (Sylow 2 G) = 3 ∧
        Nat.card (Sylow 3 G) = 1) ∨
      ((Nat.card G).primeFactors = {2, 3} ∧ Nat.card (Sylow 2 G) = 1 ∧
        Nat.card (Sylow 3 G) = 4) ∨
      (∃ r : ℕ, r.Prime ∧ 5 ≤ r ∧ (Nat.card G).primeFactors = {2, 3, r} ∧
        Nat.card (Sylow 2 G) = 3 ∧ Nat.card (Sylow 3 G) = 1 ∧ Nat.card (Sylow r G) = 1) := by
  rw [natCard_nontrivialSylowSubgroups_eq_sum] at h5
  obtain ⟨p, hp_mem, hp_lt⟩ := exists_prime_one_lt_natCard_sylow_of_not_isNilpotent hnil
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  obtain ⟨q, hq_mem, hqp, hqdvd⟩ := exists_prime_dvd_natCard_sylow hp hp_lt
  have hpair_sub : ({p, q} : Finset ℕ) ⊆ (Nat.card G).primeFactors :=
    Finset.insert_subset hp_mem (Finset.singleton_subset_iff.mpr hq_mem)
  have hpair_le : Nat.card (Sylow p G) + Nat.card (Sylow q G) ≤ 5 := by
    have hs := (Finset.sum_le_sum_of_subset (f := fun s ↦ Nat.card (Sylow s G)) hpair_sub).trans h5
    rwa [Finset.sum_pair hqp.symm] at hs
  have hadd_le : p + 1 ≤ Nat.card (Sylow p G) := add_one_le_natCard_sylow_of_one_lt hp hp_lt
  have hq_ge1 : 1 ≤ Nat.card (Sylow q G) := one_le_natCard_sylow q
  rcases (show p = 2 ∨ p = 3 by have := hp.two_le; omega) with rfl | rfl
  · have h2_mod : Nat.card (Sylow 2 G) ≡ 1 [MOD 2] := by
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩; exact card_sylow_modEq_one 2 G
    have h2_eq : Nat.card (Sylow 2 G) = 3 := by have := congrArg (· % 2) h2_mod; omega
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
    have hq3 : q = 3 := ((Nat.prime_three.dvd_iff_eq hq_prime.ne_one).mp (h2_eq ▸ hqdvd)).symm
    subst hq3
    have h3_mod : Nat.card (Sylow 3 G) ≡ 1 [MOD 3] := by
      have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩; exact card_sylow_modEq_one 3 G
    have h3_eq : Nat.card (Sylow 3 G) = 1 := by have := congrArg (· % 3) h3_mod; omega
    by_cases hpf : (Nat.card G).primeFactors = {2, 3}
    · exact Or.inl ⟨hpf, h2_eq, h3_eq⟩
    · obtain ⟨r, hr_mem, hr_not⟩ :
          ∃ r ∈ (Nat.card G).primeFactors, r ∉ ({2, 3} : Finset ℕ) := by
        by_contra hnot; push Not at hnot; exact hpf (Finset.Subset.antisymm hnot hpair_sub)
      have hr : r.Prime := Nat.prime_of_mem_primeFactors hr_mem
      have hr2 : r ≠ 2 := fun h ↦ hr_not (by simp [h])
      have hr3 : r ≠ 3 := fun h ↦ hr_not (by simp [h])
      have hr5 : 5 ≤ r := by
        have := hr.two_le
        have hr4 : r ≠ 4 := fun h ↦ by rw [h] at hr; exact absurd hr (by decide)
        omega
      have htri_sub : ({2, 3, r} : Finset ℕ) ⊆ (Nat.card G).primeFactors :=
        Finset.insert_subset hp_mem (Finset.insert_subset hq_mem
          (Finset.singleton_subset_iff.mpr hr_mem))
      have htri_sum : ∑ s ∈ ({2, 3, r} : Finset ℕ), Nat.card (Sylow s G) =
          Nat.card (Sylow 2 G) + (Nat.card (Sylow 3 G) + Nat.card (Sylow r G)) := by
        rw [Finset.sum_insert (by simp [hr2.symm]), Finset.sum_insert (by simp [hr3.symm]),
          Finset.sum_singleton]
      have htri_le :=
        (Finset.sum_le_sum_of_subset (f := fun s ↦ Nat.card (Sylow s G)) htri_sub).trans h5
      rw [htri_sum] at htri_le
      have hr1 : Nat.card (Sylow r G) = 1 := by have := one_le_natCard_sylow (G := G) r; omega
      refine Or.inr (Or.inr ⟨r, hr, hr5, Finset.Subset.antisymm (fun s hs ↦ ?_) htri_sub,
        h2_eq, h3_eq, hr1⟩)
      by_contra hs_not
      have hquad := (Finset.sum_le_sum_of_subset (f := fun t ↦ Nat.card (Sylow t G))
        (Finset.insert_subset hs htri_sub)).trans h5
      rw [Finset.sum_insert hs_not, htri_sum, h2_eq, h3_eq, hr1] at hquad
      have := one_le_natCard_sylow (G := G) s; omega
  · have h3_eq : Nat.card (Sylow 3 G) = 4 := by omega
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
    have hd : q ∣ 2 ^ 2 := by
      rw [show 2 ^ 2 = Nat.card (Sylow 3 G) by rw [h3_eq]; norm_num]; exact hqdvd
    have hq2 : q = 2 :=
      ((Nat.prime_two.dvd_iff_eq hq_prime.ne_one).mp (hq_prime.dvd_of_dvd_pow hd)).symm
    subst hq2
    have h23_sub : ({2, 3} : Finset ℕ) ⊆ (Nat.card G).primeFactors :=
      Finset.insert_subset hq_mem (Finset.singleton_subset_iff.mpr hp_mem)
    have h2_eq : Nat.card (Sylow 2 G) = 1 := by
      have := one_le_natCard_sylow (G := G) 2; omega
    refine Or.inr (Or.inl ⟨Finset.Subset.antisymm (fun s hs ↦ ?_) h23_sub, h2_eq, h3_eq⟩)
    by_contra hs_not
    have htri := (Finset.sum_le_sum_of_subset (f := fun t ↦ Nat.card (Sylow t G))
      (Finset.insert_subset hs h23_sub)).trans h5
    rw [Finset.sum_insert hs_not, Finset.sum_pair (by decide), h2_eq, h3_eq] at htri
    have := one_le_natCard_sylow (G := G) s; omega

private lemma sylow_card_eq_prime_of_bot_isChermakDelgado_five {G : Type*} [Group G] [Finite G]
    (hdelta : deltaCD G = 5) (h5 : Nat.card (nontrivialSylowSubgroups G) = 5)
    (hbot : (⊥ : Subgroup G).IsChermakDelgado) {p : ℕ} (hp : p.Prime)
    (hdvd : p ∣ Nat.card G) (P : Sylow p G) : Nat.card P = p := by
  classical
  have : Finite (Subgroup G) :=
    Finite.of_injective (fun H : Subgroup G ↦ (H : Set G)) SetLike.coe_injective
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨K, _, hK_card⟩ :=
    exists_prime_order_subgroup_of_dvd_card hp (P.dvd_card_of_dvd_card hdvd)
  have hK_not_cd : ¬ K.IsChermakDelgado := fun hK_cd ↦
    (K.one_lt_card_iff_ne_bot.mp (hK_card ▸ hp.one_lt))
      (eq_bot_of_isChermakDelgado_bot_of_isPGroup hbot hp hK_cd
        (IsPGroup.of_card (n := 1) (by rw [hK_card, pow_one])))
  have hcd_ns : ∀ H ∈ nontrivialSylowSubgroups G, ¬ H.IsChermakDelgado := fun H hH hcd ↦ by
    obtain ⟨hH_ne, q, hq, Q, rfl⟩ := mem_nontrivialSylowSubgroups_iff.mp hH
    exact hH_ne (eq_bot_of_isChermakDelgado_bot_of_isPGroup hbot hq hcd Q.isPGroup)
  let ι : nontrivialSylowSubgroups G → {H : Subgroup G // ¬ H.IsChermakDelgado} :=
    fun H ↦ ⟨H.1, hcd_ns H.1 H.2⟩
  have hι_bij : Function.Bijective ι := (Nat.bijective_iff_injective_and_card ι).mpr
    ⟨fun _ _ h ↦ Subtype.ext (by simpa [ι] using congrArg Subtype.val h),
      by rw [← deltaCD_def, hdelta, h5]⟩
  obtain ⟨⟨K', hK'_mem⟩, hKK'⟩ := hι_bij.surjective ⟨K, hK_not_cd⟩
  have hK_eq : K' = K := congrArg Subtype.val hKK'
  obtain ⟨_, q, hq, Q, hQK⟩ := mem_nontrivialSylowSubgroups_iff.mp (hK_eq ▸ hK'_mem)
  have : Fact q.Prime := ⟨hq⟩
  have hQ_card : Nat.card Q = p := (congrArg (fun H : Subgroup G ↦ Nat.card H) hQK).trans hK_card
  obtain ⟨m, hm⟩ := IsPGroup.iff_card.mp Q.isPGroup
  have hm0 : m ≠ 0 := fun h ↦ by
    rw [h, pow_zero] at hm; rw [hm] at hQ_card; exact hp.ne_one hQ_card.symm
  have hqp : q = p :=
    ((Nat.Prime.dvd_iff_eq hp hq.ne_one).mp (hQ_card ▸ hm ▸ dvd_pow_self q hm0)).symm
  subst hqp; rw [P.card_eq_multiplicity, ← Q.card_eq_multiplicity, hQ_card]

private lemma not_three_one_one_of_not_bot {G : Type*} [Group G] [Finite G]
    (hdelta : deltaCD G = 5) (hbot : ¬ (⊥ : Subgroup G).IsChermakDelgado)
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hpq : p ≠ q)
    (hq_dvd : q ∣ Nat.card G) (h2 : Nat.card (Sylow 2 G) = 3)
    (S : Sylow p G) (hS_cd : (S : Subgroup G).IsChermakDelgado)
    (T : Sylow q G) (hT_not_cd : ¬ (T : Subgroup G).IsChermakDelgado)
    (hT_norm : (T : Subgroup G).Normal) : False := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  have h2_dvd : 2 ∣ Nat.card G := dvd_card_of_one_lt_natCard_sylow Nat.prime_two (by omega)
  have hT_ne_bot : (T : Subgroup G) ≠ ⊥ := T.ne_bot_of_dvd_card hq_dvd
  obtain ⟨P₂⟩ : Nonempty (Sylow 2 G) := inferInstance
  let K : Subgroup G := (P₂ : Subgroup G) ⊔ (T : Subgroup G)
  have hK_ne_T : K ≠ (T : Subgroup G) := fun heq ↦ by
    have hdisj : (P₂ : Subgroup G) ⊓ (T : Subgroup G) = ⊥ :=
      disjoint_iff.mp (IsPGroup.disjoint_of_ne 2 q hq2.symm _ _ P₂.isPGroup T.isPGroup)
    rw [inf_eq_left.mpr (le_sup_left.trans_eq heq)] at hdisj
    exact P₂.ne_bot_of_dvd_card h2_dvd hdisj
  have hK_not_syl2 : ∀ Q : Sylow 2 G, (Q : Subgroup G) ≠ K := fun Q hQ ↦ by
    have hdisj : (T : Subgroup G) ⊓ (Q : Subgroup G) = ⊥ :=
      disjoint_iff.mp (IsPGroup.disjoint_of_ne q 2 hq2 _ _ T.isPGroup Q.isPGroup)
    rw [inf_eq_left.mpr (le_sup_right.trans_eq hQ.symm)] at hdisj
    exact hT_ne_bot hdisj
  have hK_cd : K.IsChermakDelgado := isChermakDelgado_of_ne_bot_ne_single_ne_sylow2 hbot h2 hdelta
    h2_dvd hT_ne_bot hT_not_cd (sylow_ne_sylow_of_ne Nat.prime_two hq hq2.symm h2_dvd · T)
    (fun h ↦ hT_ne_bot (le_bot_iff.mp (le_sup_right.trans_eq h))) hK_ne_T hK_not_syl2
  have hK_mul : Nat.card K * Nat.card ↥((P₂ : Subgroup G) ⊓ (T : Subgroup G)) =
      Nat.card P₂ * Nat.card T := by
    have hmul := Subgroup.ncard_mul_mul_card_inf (P₂ : Subgroup G) (T : Subgroup G)
    rw [← Subgroup.mul_normal (P₂ : Subgroup G) (T : Subgroup G), ← Nat.card_coe_set_eq] at hmul
    simpa only [SetLike.coe_sort_coe] using hmul
  obtain ⟨a, ha⟩ := IsPGroup.iff_card.mp P₂.isPGroup
  obtain ⟨b, hb⟩ := IsPGroup.iff_card.mp T.isPGroup
  obtain ⟨c, hc⟩ := IsPGroup.iff_card.mp S.isPGroup
  have hcop : Nat.Coprime (Nat.card S) (Nat.card P₂ * Nat.card T) := by
    rw [hc, ha, hb]
    exact (Nat.coprime_pow_primes c a hp Nat.prime_two hp2).mul_right
      (Nat.coprime_pow_primes c b hp hq hpq)
  have hinf_eq1 : Nat.card ↥((S : Subgroup G) ⊓ K) = 1 :=
    Nat.eq_one_of_dvd_coprimes (hcop.coprime_dvd_right ⟨_, hK_mul.symm⟩)
      (Subgroup.card_dvd_of_le inf_le_left) (Subgroup.card_dvd_of_le inf_le_right)
  exact hbot ((Subgroup.eq_bot_of_card_eq _ hinf_eq1) ▸ hS_cd.inf hK_cd)

/-- Under $\delta_{\mathcal{CD}}(G) = 5$, the three-prime branch
$\mathrm{primeFactors}(\lvert G \rvert) = \{2, 3, r\}$ ($r \ge 5$ prime) with
$(n_2, n_3, n_r) = (3, 1, 1)$ cannot occur. -/
theorem not_three_one_one_of_deltaCD_eq_five {G : Type*} [Group G] [Finite G]
    (hdelta : deltaCD G = 5) {r : ℕ} (hr : r.Prime) (h5r : 5 ≤ r)
    (hpf : (Nat.card G).primeFactors = {2, 3, r})
    (h2 : Nat.card (Sylow 2 G) = 3) (h3 : Nat.card (Sylow 3 G) = 1)
    (hr1 : Nat.card (Sylow r G) = 1) : False := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : Fact r.Prime := ⟨hr⟩
  have hr2 : r ≠ 2 := by omega
  have hr3 : r ≠ 3 := by omega
  have h2_dvd : 2 ∣ Nat.card G := Nat.dvd_of_mem_primeFactors (hpf ▸ by simp)
  have h3_dvd : 3 ∣ Nat.card G := Nat.dvd_of_mem_primeFactors (hpf ▸ by simp)
  have hr_dvd : r ∣ Nat.card G := Nat.dvd_of_mem_primeFactors (hpf ▸ by simp)
  have h5_ns : Nat.card (nontrivialSylowSubgroups G) = 5 := by
    rw [natCard_nontrivialSylowSubgroups_eq_sum, hpf,
      Finset.sum_insert (by simp [hr2.symm]), Finset.sum_insert (by simp [hr3.symm]),
      Finset.sum_singleton, h2, h3, hr1]
    decide
  obtain ⟨H₂⟩ : Nonempty (Sylow 2 G) := inferInstance
  obtain ⟨H₃⟩ : Nonempty (Sylow 3 G) := inferInstance
  obtain ⟨Hᵣ⟩ : Nonempty (Sylow r G) := inferInstance
  have : Finite (Sylow 3 G) := finite_sylow 3 G
  have : Finite (Sylow r G) := finite_sylow r G
  have hH₃_norm : (H₃ : Subgroup G).Normal :=
    have : Subsingleton (Sylow 3 G) := Finite.card_le_one_iff_subsingleton.mp h3.le
    Sylow.normal_of_subsingleton H₃
  have hHᵣ_norm : (Hᵣ : Subgroup G).Normal :=
    have : Subsingleton (Sylow r G) := Finite.card_le_one_iff_subsingleton.mp hr1.le
    Sylow.normal_of_subsingleton Hᵣ
  by_cases hbot : (⊥ : Subgroup G).IsChermakDelgado
  · have hH₂_c := sylow_card_eq_prime_of_bot_isChermakDelgado_five hdelta h5_ns hbot
      Nat.prime_two h2_dvd H₂
    have hH₃_c := sylow_card_eq_prime_of_bot_isChermakDelgado_five hdelta h5_ns hbot
      Nat.prime_three h3_dvd H₃
    have hHᵣ_c := sylow_card_eq_prime_of_bot_isChermakDelgado_five hdelta h5_ns hbot hr hr_dvd Hᵣ
    have hG_card : Nat.card G = 6 * r := by
      rw [Nat.prod_primeFactors_pow_factorization Nat.card_pos.ne', hpf,
        Finset.prod_insert (by simp [hr2.symm]), Finset.prod_insert (by simp [hr3.symm]),
        Finset.prod_singleton, factorization_eq_one_of_card_eq_prime Nat.prime_two H₂ hH₂_c,
        factorization_eq_one_of_card_eq_prime Nat.prime_three H₃ hH₃_c,
        factorization_eq_one_of_card_eq_prime hr Hᵣ hHᵣ_c, pow_one, pow_one, pow_one]; ring
    have hmax_eq : Group.maxChermakDelgadoMeasure G = 6 * r := by
      rw [← Subgroup.isChermakDelgado_iff.mp hbot, Subgroup.chermakDelgadoMeasure_bot, hG_card]
    have hdisj : (H₃ : Subgroup G) ⊓ (Hᵣ : Subgroup G) = ⊥ :=
      disjoint_iff.mp (IsPGroup.disjoint_of_ne 3 r hr3.symm _ _ H₃.isPGroup Hᵣ.isPGroup)
    have hcomm_3r : ∀ x ∈ (H₃ : Subgroup G), ∀ y ∈ (Hᵣ : Subgroup G), x * y = y * x := by
      intro x hx y hy
      have hc1 : x * y * x⁻¹ * y⁻¹ ∈ (H₃ : Subgroup G) := by
        have hyx := hH₃_norm.conj_mem x⁻¹ ((H₃ : Subgroup G).inv_mem hx) y
        simpa [mul_assoc] using (H₃ : Subgroup G).mul_mem hx hyx
      have hc2 : x * y * x⁻¹ * y⁻¹ ∈ (Hᵣ : Subgroup G) :=
        (Hᵣ : Subgroup G).mul_mem (hHᵣ_norm.conj_mem y hy x) ((Hᵣ : Subgroup G).inv_mem hy)
      have h1 : x * y * x⁻¹ * y⁻¹ = 1 := Subgroup.mem_bot.mp (hdisj ▸ ⟨hc1, hc2⟩)
      calc x * y = (x * y * x⁻¹ * y⁻¹) * (y * x) := by group
        _ = y * x := by rw [h1, one_mul]
    let M : Subgroup G := (H₃ : Subgroup G) ⊔ (Hᵣ : Subgroup G)
    have : IsCyclic (H₃ : Subgroup G) := isCyclic_of_prime_card hH₃_c
    have : IsCyclic (Hᵣ : Subgroup G) := isCyclic_of_prime_card hHᵣ_c
    have hM_le_C : M ≤ Subgroup.centralizer (M : Set G) := by
      rw [Subgroup.centralizer_sup]
      refine sup_le (le_inf (Subgroup.le_centralizer _) fun x hx ↦
          Subgroup.mem_centralizer_iff.mpr fun y hy ↦ (hcomm_3r x hx y hy).symm)
        (le_inf (fun y hy ↦ Subgroup.mem_centralizer_iff.mpr fun x hx ↦ hcomm_3r x hx y hy)
          (Subgroup.le_centralizer _))
    have hM_card : 3 * r ≤ Nat.card M := by
      have hmul := Subgroup.card_mul_card_le_card_sup_mul_card_inf
        (H₃ : Subgroup G) (Hᵣ : Subgroup G)
      rwa [hdisj, Subgroup.card_bot, mul_one, hH₃_c, hHᵣ_c] at hmul
    have hM_meas := hmax_eq ▸ Group.chermakDelgadoMeasure_le_max M
    rw [Subgroup.chermakDelgadoMeasure_def] at hM_meas
    nlinarith [(Nat.mul_le_mul hM_card (hM_card.trans (Subgroup.card_le_of_le hM_le_C))).trans
      hM_meas]
  · by_cases hH₃_cd : (H₃ : Subgroup G).IsChermakDelgado
    · exact not_three_one_one_of_not_bot hdelta hbot Nat.prime_three hr (by decide) hr2 hr3.symm
        hr_dvd h2 H₃ hH₃_cd Hᵣ (fun hHᵣ_cd ↦ sylow_ne_sylow_of_ne Nat.prime_three hr hr3.symm h3_dvd
          H₃ Hᵣ (eq_of_sylow_isChermakDelgado hH₃_cd hHᵣ_cd Nat.prime_three hr)) hHᵣ_norm
    · by_cases hHᵣ_cd : (Hᵣ : Subgroup G).IsChermakDelgado
      · exact not_three_one_one_of_not_bot hdelta hbot hr Nat.prime_three hr2 (by decide) hr3
          h3_dvd h2 Hᵣ hHᵣ_cd H₃ hH₃_cd hH₃_norm
      · obtain ⟨S₂, hS₂_card, hS₂_mem⟩ := exists_sylow_finset 2 G
        have hbot_not : (⊥ : Subgroup G) ∉ S₂ := fun hm ↦
          let ⟨P, hP⟩ := (hS₂_mem ⊥).mp hm; P.ne_bot_of_dvd_card h2_dvd hP
        have hH₃_not : (H₃ : Subgroup G) ∉ S₂ := fun hm ↦
          let ⟨P, hP⟩ := (hS₂_mem _).mp hm
          sylow_ne_sylow_of_ne Nat.prime_two Nat.prime_three (by decide) h2_dvd P H₃ hP
        have hHᵣ_not : (Hᵣ : Subgroup G) ∉ S₂ := fun hm ↦
          let ⟨P, hP⟩ := (hS₂_mem _).mp hm
          sylow_ne_sylow_of_ne Nat.prime_two hr hr2.symm h2_dvd P Hᵣ hP
        let big : Finset (Subgroup G) :=
          insert ⊥ (insert (H₃ : Subgroup G) (insert (Hᵣ : Subgroup G) S₂))
        have hbig_not_cd : ∀ H ∈ big, ¬ H.IsChermakDelgado := fun H hH ↦ by
          rcases Finset.mem_insert.mp hH with rfl | h1
          · exact hbot
          · rcases Finset.mem_insert.mp h1 with rfl | h2'
            · exact hH₃_cd
            · rcases Finset.mem_insert.mp h2' with rfl | h3'
              · exact hHᵣ_cd
              · obtain ⟨P, rfl⟩ := (hS₂_mem H).mp h3'
                exact not_isChermakDelgado_of_one_lt_natCard_sylow Nat.prime_two (by omega) P
        have hbig_card : big.card = 6 := by
          rw [Finset.card_insert_of_notMem (by simp [(H₃.ne_bot_of_dvd_card h3_dvd).symm,
              (Hᵣ.ne_bot_of_dvd_card hr_dvd).symm, hbot_not]),
            Finset.card_insert_of_notMem (by simp [sylow_ne_sylow_of_ne Nat.prime_three hr hr3.symm
              h3_dvd H₃ Hᵣ, hH₃_not]),
            Finset.card_insert_of_notMem hHᵣ_not, hS₂_card, h2]
        have hle := card_le_deltaCD_of_forall_not_isChermakDelgado big hbig_not_cd
        omega

/-- Witness showing that a finite non-nilpotent group with five nontrivial Sylow subgroups need
not be a $\{2, 3\}$-group: $\mathrm{Sym}(\mathrm{Fin}\, 3) \times
\mathrm{Multiplicative}(\mathbb{Z}/5\mathbb{Z})$ is non-nilpotent of order $30$ with
$\mathrm{primeFactors} = \{2, 3, 5\}$ and five nontrivial Sylow subgroups ($n_2 = 3, n_3 = 1,
n_5 = 1$). -/
theorem perm_fin_three_prod_zmod_five_sylow_witness :
    ¬ Group.IsNilpotent (Equiv.Perm (Fin 3) × Multiplicative (ZMod 5)) ∧
      Nat.card (nontrivialSylowSubgroups (Equiv.Perm (Fin 3) × Multiplicative (ZMod 5))) = 5 ∧
      (Nat.card (Equiv.Perm (Fin 3) × Multiplicative (ZMod 5))).primeFactors = {2, 3, 5} := by
  let G := Equiv.Perm (Fin 3) × Multiplicative (ZMod 5)
  have hS₃_card : Nat.card (Equiv.Perm (Fin 3)) = 6 := by rw [Nat.card_perm, Nat.card_fin]; rfl
  have hC₅_card : Nat.card (Multiplicative (ZMod 5)) = 5 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card 5]
  have hG_card : Nat.card G = 30 := by rw [Nat.card_prod, hS₃_card, hC₅_card]
  have hpf : (Nat.card G).primeFactors = {2, 3, 5} := by
    have h30 : (30 : ℕ) = 2 * (3 * 5) := rfl
    rw [hG_card, h30, Nat.primeFactors_mul (by decide) (by decide),
      Nat.primeFactors_mul (by decide) (by decide), Nat.Prime.primeFactors Nat.prime_two,
      Nat.Prime.primeFactors Nat.prime_three, Nat.Prime.primeFactors (by decide : Nat.Prime 5)]
    ext x; simp; omega
  have hnot_nil : ¬ Group.IsNilpotent G := by
    intro hnil
    let x : G := (Equiv.swap (0 : Fin 3) 1, 1)
    let y : G := (finRotate 3, 1)
    have hx_ord : orderOf x = 2 :=
      orderOf_eq_prime (Prod.ext (by decide) (by decide)) fun h ↦ by
        have h1 := congrArg Prod.fst h; revert h1; decide
    have hy_ord : orderOf y = 3 :=
      orderOf_eq_prime (Prod.ext (by decide) (by decide)) fun h ↦ by
        have h1 := congrArg Prod.fst h; revert h1; decide
    have hcomm := Group.IsNilpotent.commute_of_orderOf_coprime (x := x) (y := y)
      (by rw [hx_ord, hy_ord]; decide)
    have hfst := congrArg Prod.fst hcomm.eq
    revert hfst; decide
  have hfac : ∀ {p : ℕ}, p.Prime → p ∣ 30 → ¬ p ^ 2 ∣ 30 → (Nat.card G).factorization p = 1 := by
    intro p hp hp1 hp2
    have ha := (hp.pow_dvd_iff_le_factorization (by decide : (30 : ℕ) ≠ 0)).mp
      (by rw [pow_one]; exact hp1)
    have hb := mt (hp.pow_dvd_iff_le_factorization (by decide : (30 : ℕ) ≠ 0)).mpr hp2
    rw [hG_card]; omega
  have hfac2 := hfac Nat.prime_two (by decide) (by decide)
  have hfac3 := hfac Nat.prime_three (by decide) (by decide)
  have hfac5 := hfac (by decide : Nat.Prime 5) (by decide) (by decide)
  have h3_card : Nat.card (Sylow 3 G) = 1 := by
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have : Finite (Sylow 3 G) := finite_sylow 3 G
    let N₃ : Subgroup G := (alternatingGroup (Fin 3)).prod ⊥
    have hN₃_card : Nat.card N₃ = 3 := by
      rw [Nat.card_congr (Subgroup.prodEquiv _ _).toEquiv, Nat.card_prod,
        TauCeti.card_alternatingGroup_fin_three, Subgroup.card_bot, mul_one]
    have : N₃.Normal := Subgroup.prod_normal (alternatingGroup (Fin 3)) ⊥
    have : Unique (Sylow 3 G) := Sylow.unique_of_normal
      (Sylow.ofCard N₃ (by rw [hN₃_card, hfac3, pow_one])) ‹_›
    exact Nat.card_unique
  have h5_card : Nat.card (Sylow 5 G) = 1 := by
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    have : Finite (Sylow 5 G) := finite_sylow 5 G
    let N₅ : Subgroup G := (⊥ : Subgroup (Equiv.Perm (Fin 3))).prod ⊤
    have hN₅_card : Nat.card N₅ = 5 := by
      rw [Nat.card_congr (Subgroup.prodEquiv _ _).toEquiv, Nat.card_prod, Subgroup.card_bot,
        Subgroup.card_top, hC₅_card, one_mul]
    have : N₅.Normal := Subgroup.prod_normal ⊥ ⊤
    have : Unique (Sylow 5 G) := Sylow.unique_of_normal
      (Sylow.ofCard N₅ (by rw [hN₅_card, hfac5, pow_one])) ‹_›
    exact Nat.card_unique
  have h2_card : Nat.card (Sylow 2 G) = 3 := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have : Finite (Sylow 2 G) := finite_sylow 2 G
    let Qfun : Fin 3 → Sylow 2 G := fun a ↦ Sylow.ofCard
      ((MulAction.stabilizer (Equiv.Perm (Fin 3)) a).prod ⊥) (by
        rw [Nat.card_congr (Subgroup.prodEquiv _ _).toEquiv, Nat.card_prod,
          TauCeti.card_stabilizer_perm_fin_three, Subgroup.card_bot, mul_one, hfac2, pow_one])
    have hdec1 : ∀ b : Fin 3, Equiv.swap (b + 1) (b + 2) ≠ (1 : Equiv.Perm (Fin 3)) := by decide
    have hdec2 : ∀ a b : Fin 3,
        Equiv.swap (b + 1) (b + 2) = Equiv.swap (a + 1) (a + 2) → a = b := by decide
    have hQ_inj : Function.Injective Qfun := fun a b heq ↦ by
      have hsub := congrArg (fun P : Sylow 2 G ↦ (P : Subgroup G)) heq
      change (MulAction.stabilizer (Equiv.Perm (Fin 3)) a).prod
          (⊥ : Subgroup (Multiplicative (ZMod 5))) =
          (MulAction.stabilizer (Equiv.Perm (Fin 3)) b).prod ⊥ at hsub
      have hmem : (Equiv.swap (b + 1) (b + 2), (1 : Multiplicative (ZMod 5))) ∈
          (MulAction.stabilizer (Equiv.Perm (Fin 3)) a).prod
            (⊥ : Subgroup (Multiplicative (ZMod 5))) := by
        rw [hsub]; exact ⟨(TauCeti.mem_stabilizer_perm_fin_three_iff b _).mpr (Or.inr rfl),
          Subgroup.one_mem _⟩
      rcases (TauCeti.mem_stabilizer_perm_fin_three_iff a _).mp hmem.1 with h1 | hsw
      · exact absurd h1 (hdec1 b)
      · exact hdec2 a b hsw
    have h2_ge : 3 ≤ Nat.card (Sylow 2 G) := by
      simpa only [Nat.card_fin] using Nat.card_le_card_of_injective Qfun hQ_inj
    have h2_le : Nat.card (Sylow 2 G) ≤ 3 := by
      obtain ⟨P₂⟩ : Nonempty (Sylow 2 G) := inferInstance
      let N₅ : Subgroup G := (⊥ : Subgroup (Equiv.Perm (Fin 3))).prod ⊤
      have hN₅_center : N₅ ≤ Subgroup.center G := by
        rintro ⟨a, b⟩ ⟨ha, _⟩; obtain rfl : a = 1 := ha
        refine Subgroup.mem_center_iff.mpr fun ⟨c, d⟩ ↦ Prod.ext ?_ (mul_comm d b)
        change c * 1 = 1 * c; rw [mul_one, one_mul]
      let Norm := Subgroup.normalizer ((P₂ : Subgroup G) : Set G)
      have hP₂_card : Nat.card P₂ = 2 := by rw [P₂.card_eq_multiplicity, hfac2, pow_one]
      have hN₅_card : Nat.card N₅ = 5 := by
        rw [Nat.card_congr (Subgroup.prodEquiv _ _).toEquiv, Nat.card_prod, Subgroup.card_bot,
          Subgroup.card_top, hC₅_card, one_mul]
      have h2_dvd_N : 2 ∣ Nat.card Norm := by
        have hd := Subgroup.card_dvd_of_le (Subgroup.le_normalizer : (P₂ : Subgroup G) ≤ Norm)
        rw [hP₂_card] at hd; exact hd
      have h5_dvd_N : 5 ∣ Nat.card Norm := by
        have hd := Subgroup.card_dvd_of_le
          (hN₅_center.trans (Subgroup.center_le_normalizer ((P₂ : Subgroup G) : Set G)))
        rw [hN₅_card] at hd; exact hd
      obtain ⟨k, hk⟩ := (by decide : Nat.Coprime 2 5).mul_dvd_of_dvd_of_dvd h2_dvd_N h5_dvd_N
      have hmul : Nat.card Norm * Nat.card (Sylow 2 G) = 30 := by
        have hci := (Subgroup.normalizer ((P₂ : Subgroup G) : Set G)).card_mul_index
        have hidx := P₂.card_eq_index_normalizer
        change Nat.card (Sylow 2 G) =
          (Subgroup.normalizer ((P₂ : Subgroup G) : Set G)).index at hidx
        rw [← hidx, hG_card] at hci; exact hci
      rw [hk, mul_assoc] at hmul
      have hmul3 : k * Nat.card (Sylow 2 G) = 3 := by omega
      have hk_pos : 1 ≤ k := Nat.pos_of_ne_zero fun h ↦ by rw [h, zero_mul] at hmul3; omega
      nlinarith
    exact le_antisymm h2_le h2_ge
  have hsum : Nat.card (nontrivialSylowSubgroups G) = 5 := by
    rw [natCard_nontrivialSylowSubgroups_eq_sum, hpf, Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton, h2_card, h3_card, h5_card]
    decide
  exact ⟨hnot_nil, hsum, hpf⟩

end SylowFive

/-! ### 3. Exclusion of the $(n_2, n_3) = (1, 4)$ Configuration -/

section FourSylowThree

/-- A finite $\{2, 3\}$-group with four Sylow $3$-subgroups and a normal Sylow $2$-subgroup
satisfies $5 < \delta_{\mathcal{CD}}(G)$. -/
theorem five_lt_deltaCD_of_four_sylow_three_normal_sylow_two {G : Type*} [Group G] [Finite G]
    (hpf : (Nat.card G).primeFactors ⊆ {2, 3})
    (h3 : Nat.card (Sylow 3 G) = 4)
    (h2 : ∀ P : Sylow 2 G, (P : Subgroup G).Normal) :
    5 < deltaCD G := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨P₂⟩ : Nonempty (Sylow 2 G) := inferInstance
  obtain ⟨P₃⟩ : Nonempty (Sylow 3 G) := inferInstance
  have hP₃_not_norm : ¬ (P₃ : Subgroup G).Normal :=
    not_normal_of_one_lt_natCard_sylow Nat.prime_three (by omega) P₃
  have hnil : ¬ Group.IsNilpotent G := fun hnil ↦
    hP₃_not_norm
      ((Group.isNilpotent_of_finite_tfae.out 1 4 rfl rfl).mp hnil 3 ⟨Nat.prime_three⟩ P₃)
  have h5_le : 5 ≤ deltaCD G := by
    by_contra hlt; exact hnil (isNilpotent_of_deltaCD_lt_five (by omega))
  by_contra hnot_gt
  have hdelta : deltaCD G = 5 := by omega
  have h3_dvd : 3 ∣ Nat.card G := dvd_card_of_one_lt_natCard_sylow Nat.prime_three (by omega)
  have h4_dvd_idx : 4 ∣ (P₃ : Subgroup G).index := h3 ▸ P₃.card_dvd_index
  have h2_dvd : 2 ∣ Nat.card G :=
    (by decide : 2 ∣ 4).trans (h4_dvd_idx.trans (P₃ : Subgroup G).index_dvd_card)
  have hpf_eq : (Nat.card G).primeFactors = {2, 3} :=
    primeFactors_eq_pair_of_subset_two_three hpf h2_dvd h3_dvd
  have hG_mul : Nat.card G = Nat.card P₂ * Nat.card P₃ :=
    natCard_eq_mul_sylow_two_three hpf_eq P₂ P₃
  have hP₃_idx : (P₃ : Subgroup G).index = Nat.card P₂ := by
    have hmul := (P₃ : Subgroup G).card_mul_index
    rw [hG_mul, mul_comm (Nat.card P₂)] at hmul
    exact Nat.mul_left_cancel Nat.card_pos hmul
  have h4_dvd_P₂ : 4 ∣ Nat.card P₂ := hP₃_idx ▸ h4_dvd_idx
  have hP₂_not_syl3 := fun Q ↦ (sylow_ne_sylow_of_ne Nat.prime_two Nat.prime_three (by decide)
    h2_dvd P₂ Q).symm
  by_cases hbot : (⊥ : Subgroup G).IsChermakDelgado
  · obtain ⟨S₃, hS₃_card, hS₃_mem⟩ := exists_sylow_finset 3 G
    obtain ⟨K, _, hK_card⟩ := exists_prime_order_subgroup_of_dvd_card Nat.prime_two
      ((by decide : 2 ∣ 4).trans h4_dvd_P₂)
    have hK_ne_P₂ : K ≠ (P₂ : Subgroup G) := fun heq ↦ by
      have hc := congrArg (fun H : Subgroup G ↦ Nat.card H) heq; rw [hK_card] at hc
      have h4le : 4 ≤ Nat.card P₂ := Nat.le_of_dvd Nat.card_pos h4_dvd_P₂
      change 2 = Nat.card P₂ at hc; omega
    have hK_not_S₃ : K ∉ S₃ := fun hm ↦ by
      obtain ⟨Q, hQ⟩ := (hS₃_mem K).mp hm
      have h3K : 3 ∣ Nat.card K := hQ ▸ Q.dvd_card_of_dvd_card h3_dvd
      rw [hK_card] at h3K; exact absurd h3K (by decide)
    have hP₂_not_S₃ : (P₂ : Subgroup G) ∉ S₃ := fun hm ↦
      let ⟨Q, hQ⟩ := (hS₃_mem _).mp hm; hP₂_not_syl3 Q hQ
    have hK_ne_bot : K ≠ ⊥ := K.one_lt_card_iff_ne_bot.mp (by omega)
    have hle := card_le_deltaCD_of_forall_not_isChermakDelgado
      (insert K (insert (P₂ : Subgroup G) S₃)) fun H hH hcd ↦ by
        rcases Finset.mem_insert.mp hH with rfl | h1
        · exact hK_ne_bot
            (eq_bot_of_isChermakDelgado_bot_of_isPGroup hbot Nat.prime_two hcd
              (IsPGroup.of_card (n := 1) (by rw [hK_card, pow_one])))
        · rcases Finset.mem_insert.mp h1 with rfl | h2'
          · exact P₂.ne_bot_of_dvd_card h2_dvd
              (eq_bot_of_isChermakDelgado_bot_of_isPGroup hbot Nat.prime_two hcd
                P₂.isPGroup)
          · obtain ⟨Q, rfl⟩ := (hS₃_mem H).mp h2'
            exact not_isChermakDelgado_of_one_lt_natCard_sylow Nat.prime_three (by omega) Q hcd
    rw [Finset.card_insert_of_notMem (by simp [hK_ne_P₂, hK_not_S₃]),
      Finset.card_insert_of_notMem hP₂_not_S₃, hS₃_card, h3] at hle
    omega
  · have hexcl_cd : ∀ {K : Subgroup G},
        K ≠ ⊥ → (∀ Q : Sylow 3 G, (Q : Subgroup G) ≠ K) → K.IsChermakDelgado :=
      fun hK_bot hK_syl ↦ isChermakDelgado_of_excl_sylow hbot Nat.prime_three h3_dvd (by omega)
        ∅ (by simp) (by simp) (by simp) (by simp [h3, hdelta]) hK_bot (by simp) hK_syl
    have htop_cd := hexcl_cd (top_ne_bot_of_dvd_card Nat.prime_two h2_dvd)
      (sylow_ne_top_of_dvd_card Nat.prime_three Nat.prime_two (by decide) h2_dvd)
    have hP₂_cd := hexcl_cd (P₂.ne_bot_of_dvd_card h2_dvd) hP₂_not_syl3
    obtain ⟨Q, hQ_norm⟩ := normal_sylow_compl_of_isChermakDelgado_sylow_top Nat.prime_two
      Nat.prime_three (by decide) (fun P Q ↦ natCard_eq_mul_sylow_two_three hpf_eq P Q)
      P₂ hP₂_cd htop_cd
    have hnil' : Group.IsNilpotent G :=
      (Group.isNilpotent_of_finite_tfae.out 1 4 rfl rfl).mpr fun p hp R ↦ by
        have : Finite (Sylow 3 G) := finite_sylow 3 G
        have : Unique (Sylow 3 G) := Sylow.unique_of_normal Q hQ_norm
        rcases eq_or_ne p 2 with rfl | hp2
        · exact h2 R
        · rcases eq_or_ne p 3 with rfl | hp3
          · rw [Subsingleton.elim R Q]; exact hQ_norm
          · have hndvd : ¬ p ∣ Nat.card G := fun hdvd ↦ by
              have hmem : p ∈ ({2, 3} : Finset ℕ) :=
                hpf_eq ▸ Nat.mem_primeFactors.mpr ⟨hp.out, hdvd, Nat.card_pos.ne'⟩
              simp [hp2, hp3] at hmem
            have hR1 : Nat.card R = 1 := by
              rw [R.card_eq_multiplicity, Nat.factorization_eq_zero_of_not_dvd hndvd, pow_zero]
            exact Subgroup.eq_bot_of_card_eq _ hR1 ▸ Subgroup.normal_bot
    exact hnil hnil'

end FourSylowThree

end Papers.arxiv_2211_14910
