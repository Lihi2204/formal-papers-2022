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

public import PaperLib.GroupTheory.Finite.ChermakDelgado.Subnormality
public import Mathlib.GroupTheory.Sylow
public import Papers.arxiv_2211_14910.Preliminaries

import PaperLib.GroupTheory.Finite.ChermakDelgado.MeasureImage
import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-!
# Nilpotency of Finite Groups with $\delta_{\mathcal{CD}}(G) < 5$

Sylow subnormality–normality equivalence, Sylow uniqueness in $\mathcal{CD}(G)$, nontrivial Sylow
subgroup counting, the Sylow lower bound $\delta_{\mathcal{CD}}(G) \ge n$ and non-nilpotent
threshold $n \ge 4$, the sharp $n = 4$ characterization, and the nilpotency theorem for finite
groups satisfying $\delta_{\mathcal{CD}}(G) < 5$ (Burrell–Cocke–McCulloch, `arXiv:2211.14910v1`).

## Main declarations

- `Papers.arxiv_2211_14910.sylow_isSubnormal_iff_normal`: a Sylow subgroup of a finite group is
  subnormal iff it is normal.
- `Papers.arxiv_2211_14910.normal_of_sylow_isChermakDelgado`,
  `Papers.arxiv_2211_14910.eq_of_sylow_isChermakDelgado`: every Sylow subgroup in
  $\mathcal{CD}(G)$ is normal, and at most one Sylow subgroup of $G$ lies in $\mathcal{CD}(G)$.
- `Papers.arxiv_2211_14910.nontrivialSylowSubgroups`,
  `Papers.arxiv_2211_14910.nontrivialSylowSubgroups_def`,
  `Papers.arxiv_2211_14910.mem_nontrivialSylowSubgroups_iff`: the set of nontrivial Sylow
  subgroups of $G$.
- `Papers.arxiv_2211_14910.natCard_nontrivialSylowSubgroups_eq_sum`:
  $\lvert \mathrm{NontrivialSyl}(G) \rvert = \sum_{p \mid \lvert G \rvert} n_p(G)$ for finite $G$.
- `Papers.arxiv_2211_14910.natCard_nontrivialSylowSubgroups_le_deltaCD`:
  $\lvert \mathrm{NontrivialSyl}(G) \rvert \le \delta_{\mathcal{CD}}(G)$.
- `Papers.arxiv_2211_14910.four_le_natCard_nontrivialSylowSubgroups_of_not_isNilpotent`: every
  finite non-nilpotent group has at least $4$ nontrivial Sylow subgroups.
- `Papers.arxiv_2211_14910.natCard_nontrivialSylowSubgroups_eq_four_iff`,
  `Papers.arxiv_2211_14910.normal_sylow_three_of_natCard_nontrivialSylowSubgroups_eq_four`: sharp
  characterization that a finite non-nilpotent group has exactly $4$ nontrivial Sylow subgroups
  iff $\lvert G \rvert$ has prime factors $\{2, 3\}$ with $n_2(G) = 3$ and $n_3(G) = 1$, forcing
  normality of the Sylow $3$-subgroup.
- `Papers.arxiv_2211_14910.isNilpotent_of_deltaCD_lt_five`: every finite group $G$ with
  $\delta_{\mathcal{CD}}(G) < 5$ is nilpotent.
- `Papers.arxiv_2211_14910.dihedralGroup_nine_sylow_witness`: concrete non-nilpotent
  $\{2, 3\}$-group witness `DihedralGroup 9` of order $18$ with a normal Sylow $3$-subgroup and
  $10$ nontrivial Sylow subgroups ($n_2 = 9$).

## Source correspondence

- `main.tex` (lines 42–44 and 151–204, `arXiv:2211.14910v1`):
  - `lem: subnormal-normal` (`main.tex` lines 153–160): `sylow_isSubnormal_iff_normal`.
  - `lem: at_most_1` (`main.tex` lines 162–174): `normal_of_sylow_isChermakDelgado`,
    `eq_of_sylow_isChermakDelgado`.
  - `cor: sylow_count` (`main.tex` lines 176–184): `nontrivialSylowSubgroups`,
    `natCard_nontrivialSylowSubgroups_eq_sum`, `natCard_nontrivialSylowSubgroups_le_deltaCD`.
  - Non-nilpotent Sylow lower bound and $n = 4$ characterization (`main.tex` line 188):
    `four_le_natCard_nontrivialSylowSubgroups_of_not_isNilpotent`,
    `natCard_nontrivialSylowSubgroups_eq_four_iff`,
    `normal_sylow_three_of_natCard_nontrivialSylowSubgroups_eq_four`,
    `dihedralGroup_nine_sylow_witness`.
  - `thm: nil` (`main.tex` lines 42–44, proof lines 196–204): `isNilpotent_of_deltaCD_lt_five`.

## Formalization Notes

- `main.tex` (line 188, `arXiv:2211.14910v1`): the characterization
  of finite non-nilpotent groups having exactly $4$ Sylow subgroups states "$G$ is a
  $\{2,3\}$-group and the Sylow $3$-subgroup is normal", omitting the condition $n_2(G) = 3$.
  For instance, `DihedralGroup 9` of order $18 = 2 \cdot 3^2$ is a non-nilpotent $\{2,3\}$-group
  whose Sylow $3$-subgroup is normal ($n_3 = 1$), yet it has $n_2 = 9$ Sylow $2$-subgroups and
  hence $10 \neq 4$ nontrivial Sylow subgroups (`dihedralGroup_nine_sylow_witness`).
  `natCard_nontrivialSylowSubgroups_eq_four_iff` includes the exact $n_2(G) = 3$ hypothesis.
-/

public section

namespace Papers.arxiv_2211_14910

/-! ### 1. Sylow Subnormality and Chermak–Delgado Sylow Uniqueness -/

section SylowUniqueness

/-- In a finite group, a Sylow $p$-subgroup ($p$ prime) is subnormal if and only if it is normal. -/
theorem sylow_isSubnormal_iff_normal {p : ℕ} {G : Type*} [Group G] [Finite G]
    (P : Sylow p G) (hp : p.Prime) :
    (P : Subgroup G).IsSubnormal ↔ (P : Subgroup G).Normal :=
  have : Fact p.Prime := ⟨hp⟩
  ⟨fun hsub ↦ Sylow.normal_of_isSubnormal hsub, fun hnorm ↦ hnorm.isSubnormal⟩

/-- Every Sylow $p$-subgroup ($p$ prime) belonging to $\mathcal{CD}(G)$ is normal in $G$. -/
theorem normal_of_sylow_isChermakDelgado {p : ℕ} {G : Type*} [Group G] [Finite G]
    {P : Sylow p G} (hP : (P : Subgroup G).IsChermakDelgado) (hp : p.Prime) :
    (P : Subgroup G).Normal :=
  (sylow_isSubnormal_iff_normal P hp).mp hP.isSubnormal

/-- At most one Sylow subgroup of a finite group $G$ belongs to $\mathcal{CD}(G)$: any two Sylow
subgroups in $\mathcal{CD}(G)$ have the same underlying subgroup of $G$. -/
theorem eq_of_sylow_isChermakDelgado {p q : ℕ} {G : Type*} [Group G] [Finite G]
    {P : Sylow p G} {Q : Sylow q G}
    (hP : (P : Subgroup G).IsChermakDelgado) (hQ : (Q : Subgroup G).IsChermakDelgado)
    (hp : p.Prime) (hq : q.Prime) : (P : Subgroup G) = (Q : Subgroup G) := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  by_cases hpq : p = q
  · subst hpq
    have : (P : Subgroup G).Normal := normal_of_sylow_isChermakDelgado hP hp
    have : Unique (Sylow p G) := Sylow.unique_of_normal P ‹_›
    rw [Subsingleton.elim P Q]
  · by_cases hP_bot : (P : Subgroup G) = ⊥
    · exact hP_bot.trans
        (eq_bot_of_isChermakDelgado_bot_of_isPGroup (hP_bot ▸ hP) hq hQ Q.isPGroup).symm
    · exfalso
      have : Nontrivial P := (Subgroup.nontrivial_iff_ne_bot _).mpr hP_bot
      have hp_dvd_Z : p ∣ Nat.card ↥(Subgroup.center P) := by
        rcases (P.isPGroup.to_subgroup (Subgroup.center P)).card_eq_or_dvd with h1 | hdvd
        · have hlt := (Subgroup.center P).one_lt_card_iff_ne_bot.mpr P.isPGroup.bot_lt_center.ne'
          omega
        · exact hdvd
      let ι : Subgroup.center P →* Subgroup.centralizer (P : Set G) :=
        { toFun := fun z ↦ ⟨(z : G), Subgroup.mem_centralizer_iff.mpr fun x hx ↦
            congrArg Subtype.val (Subgroup.mem_center_iff.mp z.2 ⟨x, hx⟩)⟩
          map_one' := rfl
          map_mul' := fun _ _ ↦ rfl }
      have hι_inj : Function.Injective ι := fun _ _ h ↦
        Subtype.ext (Subtype.ext
          (congrArg (fun u : Subgroup.centralizer (P : Set G) ↦ (u : G)) h))
      have hp_dvd_C : p ∣ Nat.card ↥(Subgroup.centralizer (P : Set G)) := hp_dvd_Z.trans (by
        rw [Nat.card_congr (MonoidHom.ofInjective hι_inj).toEquiv]
        exact ι.range.card_subgroup_dvd_card)
      let k := (Nat.card G).factorization p
      have hp_pow_dvd_m : p ^ (k + 1) ∣ Group.maxChermakDelgadoMeasure G := by
        rw [← Subgroup.isChermakDelgado_iff.mp hP, Subgroup.chermakDelgadoMeasure_def, P.coe_coe,
          P.card_eq_multiplicity, pow_succ]
        exact mul_dvd_mul_left (p ^ k) hp_dvd_C
      rw [← Subgroup.isChermakDelgado_iff.mp hQ, Subgroup.chermakDelgadoMeasure_def,
        Q.coe_coe] at hp_pow_dvd_m
      obtain ⟨m, hm⟩ := IsPGroup.iff_card.mp Q.isPGroup
      have hcop : Nat.Coprime (p ^ (k + 1)) (Nat.card Q) :=
        hm ▸ Nat.coprime_pow_primes (k + 1) m hp hq hpq
      exact Nat.pow_succ_factorization_not_dvd Nat.card_pos.ne' hp
        ((hcop.dvd_of_dvd_mul_left hp_pow_dvd_m).trans
          (Subgroup.centralizer (Q : Set G)).card_subgroup_dvd_card)

end SylowUniqueness

/-! ### 2. Nontrivial Sylow Subgroups and the $\delta_{\mathcal{CD}}(G) \ge n$ Bound -/

section NontrivialSylow

/-- The set of nontrivial Sylow subgroups of a group $G$: subgroups $H \ne \bot$ occurring as the
underlying subgroup of `Sylow p G` for some prime $p$. -/
def nontrivialSylowSubgroups (G : Type*) [Group G] : Set (Subgroup G) :=
  {H | H ≠ ⊥ ∧ ∃ p : ℕ, p.Prime ∧ ∃ P : Sylow p G, (P : Subgroup G) = H}

/-- Definitional expansion of `nontrivialSylowSubgroups`. -/
theorem nontrivialSylowSubgroups_def (G : Type*) [Group G] :
    nontrivialSylowSubgroups G =
      {H | H ≠ ⊥ ∧ ∃ p : ℕ, p.Prime ∧ ∃ P : Sylow p G, (P : Subgroup G) = H} := by
  rfl

/-- Membership characterization for `nontrivialSylowSubgroups`. -/
@[simp, grind =]
theorem mem_nontrivialSylowSubgroups_iff {G : Type*} [Group G] {H : Subgroup G} :
    H ∈ nontrivialSylowSubgroups G ↔
      H ≠ ⊥ ∧ ∃ p : ℕ, p.Prime ∧ ∃ P : Sylow p G, (P : Subgroup G) = H := by
  rfl

private lemma finite_subgroup (G : Type*) [Group G] [Finite G] : Finite (Subgroup G) :=
  Finite.of_injective (fun H : Subgroup G ↦ (H : Set G)) SetLike.coe_injective

private lemma finite_sylow (p : ℕ) (G : Type*) [Group G] [Finite G] : Finite (Sylow p G) :=
  have : Finite (Subgroup G) := finite_subgroup G
  Finite.of_injective (fun P : Sylow p G ↦ (P : Subgroup G)) (fun _ _ h ↦ Sylow.ext h)

private lemma prime_unique_of_sylow_coe_eq {G : Type*} [Group G] [Finite G] {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) {P : Sylow p G} {Q : Sylow q G}
    (hne : (P : Subgroup G) ≠ ⊥) (heq : (P : Subgroup G) = (Q : Subgroup G)) : p = q := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  have hcard_lt : 1 < Nat.card P := (P : Subgroup G).one_lt_card_iff_ne_bot.mpr hne
  obtain ⟨a, ha⟩ := IsPGroup.iff_card.mp P.isPGroup
  obtain ⟨b, hb⟩ := IsPGroup.iff_card.mp Q.isPGroup
  have hcard_eq : Nat.card P = Nat.card Q := congrArg (fun H : Subgroup G ↦ Nat.card H) heq
  have ha_ne : a ≠ 0 := fun h ↦ by rw [h, pow_zero] at ha; exact hcard_lt.ne' ha
  have hp_dvd : p ∣ q ^ b := by
    rw [← hb, ← hcard_eq, ha]
    exact dvd_pow_self p ha_ne
  exact ((Nat.Prime.dvd_iff_eq hq hp.ne_one).mp (hp.dvd_of_dvd_pow hp_dvd)).symm

private lemma prime_mem_primeFactors_of_sylow_ne_bot {G : Type*} [Group G] [Finite G] {p : ℕ}
    (hp : p.Prime) {P : Sylow p G} (hne : (P : Subgroup G) ≠ ⊥) :
    p ∈ (Nat.card G).primeFactors := by
  have : Fact p.Prime := ⟨hp⟩
  have hcard_lt : 1 < Nat.card P := (P : Subgroup G).one_lt_card_iff_ne_bot.mpr hne
  obtain ⟨a, ha⟩ := IsPGroup.iff_card.mp P.isPGroup
  have ha_ne : a ≠ 0 := fun h ↦ by rw [h, pow_zero] at ha; exact hcard_lt.ne' ha
  have hp_dvd : p ∣ Nat.card G :=
    (ha ▸ dvd_pow_self p ha_ne).trans (P : Subgroup G).card_subgroup_dvd_card
  exact Nat.mem_primeFactors.mpr ⟨hp, hp_dvd, Nat.card_pos.ne'⟩

/-- In a finite group $G$, the number of nontrivial Sylow subgroups equals the sum of the Sylow
counts $n_p(G)$ over all prime divisors $p$ of $\lvert G \rvert$. -/
theorem natCard_nontrivialSylowSubgroups_eq_sum (G : Type*) [Group G] [Finite G] :
    Nat.card (nontrivialSylowSubgroups G) =
      ∑ p ∈ (Nat.card G).primeFactors, Nat.card (Sylow p G) := by
  classical
  have hfin_syl : ∀ p : (Nat.card G).primeFactors, Finite (Sylow p.1 G) :=
    fun p ↦ finite_sylow p.1 G
  let φ : (Σ p : (Nat.card G).primeFactors, Sylow p.1 G) → nontrivialSylowSubgroups G :=
    fun ⟨p, P⟩ ↦ ⟨(P : Subgroup G), mem_nontrivialSylowSubgroups_iff.mpr
      ⟨(by
        have : Fact p.1.Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩
        exact P.ne_bot_of_dvd_card (Nat.dvd_of_mem_primeFactors p.2)),
       p.1, Nat.prime_of_mem_primeFactors p.2, P, rfl⟩⟩
  have hφ_inj : Function.Injective φ := by
    rintro ⟨⟨p₁, hp₁_mem⟩, P₁⟩ ⟨⟨p₂, hp₂_mem⟩, P₂⟩ heq
    have hsub : (P₁ : Subgroup G) = (P₂ : Subgroup G) := congrArg Subtype.val heq
    have hp₁ : p₁.Prime := Nat.prime_of_mem_primeFactors hp₁_mem
    have hp₂ : p₂.Prime := Nat.prime_of_mem_primeFactors hp₂_mem
    have hne₁ : (P₁ : Subgroup G) ≠ ⊥ := by
      have : Fact p₁.Prime := ⟨hp₁⟩
      exact P₁.ne_bot_of_dvd_card (Nat.dvd_of_mem_primeFactors hp₁_mem)
    obtain rfl : p₁ = p₂ := prime_unique_of_sylow_coe_eq hp₁ hp₂ hne₁ hsub
    exact Sigma.ext rfl (heq_of_eq (Sylow.ext hsub))
  have hφ_surj : Function.Surjective φ := by
    rintro ⟨H, hH_ne, p, hp, P, rfl⟩
    exact ⟨⟨⟨p, prime_mem_primeFactors_of_sylow_ne_bot hp hH_ne⟩, P⟩, rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩), Nat.card_sigma]
  exact Finset.sum_attach (Nat.card G).primeFactors (fun p ↦ Nat.card (Sylow p G))

/-- In any finite group $G$, the number of nontrivial Sylow subgroups is at most
$\delta_{\mathcal{CD}}(G)$. -/
theorem natCard_nontrivialSylowSubgroups_le_deltaCD (G : Type*) [Group G] [Finite G] :
    Nat.card (nontrivialSylowSubgroups G) ≤ deltaCD G := by
  classical
  by_cases hCD : ∃ S ∈ nontrivialSylowSubgroups G, S.IsChermakDelgado
  · obtain ⟨S, hS_mem, hS_cd⟩ := hCD
    obtain ⟨hS_ne, p, hp, P, hPS⟩ := mem_nontrivialSylowSubgroups_iff.mp hS_mem
    have hbot_not : ¬ (⊥ : Subgroup G).IsChermakDelgado :=
      not_isChermakDelgado_bot_of_ne_bot_isPGroup hp hS_cd hS_ne (hPS ▸ P.isPGroup)
    have hother_not : ∀ T ∈ nontrivialSylowSubgroups G, T ≠ S → ¬ T.IsChermakDelgado := by
      intro T hT_mem hT_ne hT_cd
      obtain ⟨_, q, hq, Q, hQT⟩ := mem_nontrivialSylowSubgroups_iff.mp hT_mem
      exact hT_ne (hQT.symm.trans ((eq_of_sylow_isChermakDelgado
        (hQT ▸ hT_cd) (hPS ▸ hS_cd) hq hp).trans hPS))
    have : Finite (Subgroup G) := finite_subgroup G
    let f : nontrivialSylowSubgroups G → {H : Subgroup G // ¬ H.IsChermakDelgado} :=
      fun H ↦ if h : H.1 = S then ⟨⊥, hbot_not⟩ else ⟨H.1, hother_not H.1 H.2 h⟩
    have hf_inj : Function.Injective f := by
      intro H₁ H₂ heq
      have heq_val : (f H₁).1 = (f H₂).1 := congrArg Subtype.val heq
      by_cases h₁ : H₁.1 = S <;> by_cases h₂ : H₂.1 = S
      · exact Subtype.ext (h₁.trans h₂.symm)
      · simp only [f, h₁, ↓reduceDIte, h₂] at heq_val
        exact False.elim (H₂.2.1 heq_val.symm)
      · simp only [f, h₁, ↓reduceDIte, h₂] at heq_val
        exact False.elim (H₁.2.1 heq_val)
      · simp only [f, h₁, ↓reduceDIte, h₂] at heq_val
        exact Subtype.ext heq_val
    rw [deltaCD_def]
    exact Nat.card_le_card_of_injective f hf_inj
  · push Not at hCD
    exact natCard_le_deltaCD_of_subset hCD

end NontrivialSylow

/-! ### 3. Non-Nilpotent Sylow Lower Bound and Sharp Equality Characterization -/

section NonNilpotentSylow

private lemma one_le_natCard_sylow {G : Type*} [Group G] [Finite G] (p : ℕ) :
    1 ≤ Nat.card (Sylow p G) := by
  have : Finite (Sylow p G) := finite_sylow p G
  exact Nat.card_pos

private lemma add_one_le_natCard_sylow_of_one_lt {G : Type*} [Group G] [Finite G] {p : ℕ}
    (hp : p.Prime) (hlt : 1 < Nat.card (Sylow p G)) : p + 1 ≤ Nat.card (Sylow p G) := by
  have : Fact p.Prime := ⟨hp⟩
  have : Finite (Sylow p G) := finite_sylow p G
  have hdvd : p ∣ Nat.card (Sylow p G) - 1 :=
    (Nat.modEq_iff_dvd' (one_le_natCard_sylow p)).mp (card_sylow_modEq_one p G).symm
  obtain ⟨k, hk⟩ := hdvd
  have hk_pos : 0 < k := by
    by_contra hk0
    have hk' : k = 0 := by omega
    rw [hk', mul_zero] at hk
    omega
  have hk1 : 1 ≤ k := hk_pos
  have hle : p * 1 ≤ p * k := Nat.mul_le_mul_left p hk1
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
  have hqp : q ≠ p := fun heq ↦ not_dvd_card_sylow (p := p) (G := G) (heq ▸ hqdvd)
  exact ⟨q, Nat.mem_primeFactors.mpr ⟨hq, hqG, Nat.card_pos.ne'⟩, hqp, hqdvd⟩

private lemma exists_prime_one_lt_natCard_sylow_of_not_isNilpotent {G : Type*} [Group G]
    [Finite G] (hnil : ¬ Group.IsNilpotent G) :
    ∃ p ∈ (Nat.card G).primeFactors, 1 < Nat.card (Sylow p G) := by
  have hnot_all : ¬ ∀ (p : ℕ) (_ : Fact p.Prime) (P : Sylow p G), (P : Subgroup G).Normal := by
    intro hall
    exact hnil ((Group.isNilpotent_of_finite_tfae.out 1 4 rfl rfl).mpr hall)
  push Not at hnot_all
  obtain ⟨p, hp_fact, P, hP_not_norm⟩ := hnot_all
  have : Finite (Sylow p G) := finite_sylow p G
  have hP_ne : (P : Subgroup G) ≠ ⊥ := fun hbot ↦
    hP_not_norm (hbot ▸ Subgroup.normal_bot)
  have hp_mem : p ∈ (Nat.card G).primeFactors :=
    prime_mem_primeFactors_of_sylow_ne_bot hp_fact.out hP_ne
  have hlt : 1 < Nat.card (Sylow p G) := by
    by_contra hle
    have : Subsingleton (Sylow p G) := Finite.card_le_one_iff_subsingleton.mp (by omega)
    exact hP_not_norm (Sylow.normal_of_subsingleton P)
  exact ⟨p, hp_mem, hlt⟩

/-- Every finite non-nilpotent group has at least four nontrivial Sylow subgroups. -/
theorem four_le_natCard_nontrivialSylowSubgroups_of_not_isNilpotent {G : Type*} [Group G]
    [Finite G] (hnil : ¬ Group.IsNilpotent G) : 4 ≤ Nat.card (nontrivialSylowSubgroups G) := by
  rw [natCard_nontrivialSylowSubgroups_eq_sum]
  obtain ⟨p, hp_mem, hp_lt⟩ := exists_prime_one_lt_natCard_sylow_of_not_isNilpotent hnil
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  obtain ⟨q, hq_mem, hqp, _⟩ := exists_prime_dvd_natCard_sylow hp hp_lt
  have hpair_sub : ({p, q} : Finset ℕ) ⊆ (Nat.card G).primeFactors := by
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hr'
    · exact hp_mem
    · rw [Finset.mem_singleton.mp hr']; exact hq_mem
  have hsum_le : Nat.card (Sylow p G) + Nat.card (Sylow q G) ≤
      ∑ r ∈ (Nat.card G).primeFactors, Nat.card (Sylow r G) := by
    calc Nat.card (Sylow p G) + Nat.card (Sylow q G)
        = ∑ r ∈ ({p, q} : Finset ℕ), Nat.card (Sylow r G) := by
          rw [Finset.sum_pair hqp.symm]
      _ ≤ ∑ r ∈ (Nat.card G).primeFactors, Nat.card (Sylow r G) :=
          Finset.sum_le_sum_of_subset hpair_sub
  have hp_ge3 : 3 ≤ Nat.card (Sylow p G) := by
    have := add_one_le_natCard_sylow_of_one_lt hp hp_lt
    have := hp.two_le
    omega
  have hq_ge1 : 1 ≤ Nat.card (Sylow q G) := one_le_natCard_sylow q
  omega

/-- Sharp characterization of finite non-nilpotent groups having exactly four nontrivial Sylow
subgroups: this holds if and only if $\lvert G \rvert$ has prime factors $\{2, 3\}$ with
$n_2(G) = 3$ and $n_3(G) = 1$. -/
theorem natCard_nontrivialSylowSubgroups_eq_four_iff {G : Type*} [Group G] [Finite G]
    (hnil : ¬ Group.IsNilpotent G) :
    Nat.card (nontrivialSylowSubgroups G) = 4 ↔
      (Nat.card G).primeFactors = {2, 3} ∧
        Nat.card (Sylow 2 G) = 3 ∧ Nat.card (Sylow 3 G) = 1 := by
  rw [natCard_nontrivialSylowSubgroups_eq_sum]
  refine ⟨fun hsum ↦ ?_, fun ⟨hpf, h2, h3⟩ ↦ ?_⟩
  · obtain ⟨p, hp_mem, hp_lt⟩ := exists_prime_one_lt_natCard_sylow_of_not_isNilpotent hnil
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    obtain ⟨q, hq_mem, hqp, _⟩ := exists_prime_dvd_natCard_sylow hp hp_lt
    have hpair_sub : ({p, q} : Finset ℕ) ⊆ (Nat.card G).primeFactors := by
      intro r hr
      rcases Finset.mem_insert.mp hr with rfl | hr'
      · exact hp_mem
      · rw [Finset.mem_singleton.mp hr']; exact hq_mem
    have hpair_le : Nat.card (Sylow p G) + Nat.card (Sylow q G) ≤ 4 := by
      calc Nat.card (Sylow p G) + Nat.card (Sylow q G)
          = ∑ r ∈ ({p, q} : Finset ℕ), Nat.card (Sylow r G) := by
            rw [Finset.sum_pair hqp.symm]
        _ ≤ ∑ r ∈ (Nat.card G).primeFactors, Nat.card (Sylow r G) :=
            Finset.sum_le_sum_of_subset hpair_sub
        _ = 4 := hsum
    have hadd_le : p + 1 ≤ Nat.card (Sylow p G) := add_one_le_natCard_sylow_of_one_lt hp hp_lt
    have hq_ge1 : 1 ≤ Nat.card (Sylow q G) := one_le_natCard_sylow q
    have hp2 : p = 2 := by
      have := hp.two_le
      omega
    subst hp2
    have h2_eq : Nat.card (Sylow 2 G) = 3 := by omega
    have h3_dvd : 3 ∣ Nat.card G := by
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      have : Finite (Sylow 2 G) := finite_sylow 2 G
      obtain ⟨P⟩ : Nonempty (Sylow 2 G) := inferInstance
      exact (h2_eq ▸ P.card_dvd_index).trans (P : Subgroup G).index_dvd_card
    have h3_mem : 3 ∈ (Nat.card G).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3_dvd, Nat.card_pos.ne'⟩
    have h23_sub : ({2, 3} : Finset ℕ) ⊆ (Nat.card G).primeFactors := by
      intro r hr
      rcases Finset.mem_insert.mp hr with rfl | hr'
      · exact hp_mem
      · rw [Finset.mem_singleton.mp hr']; exact h3_mem
    have h23_le : Nat.card (Sylow 2 G) + Nat.card (Sylow 3 G) ≤ 4 := by
      calc Nat.card (Sylow 2 G) + Nat.card (Sylow 3 G)
          = ∑ r ∈ ({2, 3} : Finset ℕ), Nat.card (Sylow r G) := by
            rw [Finset.sum_pair (by decide)]
        _ ≤ ∑ r ∈ (Nat.card G).primeFactors, Nat.card (Sylow r G) :=
            Finset.sum_le_sum_of_subset h23_sub
        _ = 4 := hsum
    have h3_ge1 : 1 ≤ Nat.card (Sylow 3 G) := one_le_natCard_sylow 3
    have h3_eq : Nat.card (Sylow 3 G) = 1 := by omega
    have hpf_eq : (Nat.card G).primeFactors = {2, 3} := by
      refine Finset.Subset.antisymm (fun r hr ↦ ?_) h23_sub
      by_contra hr23
      have htri_sub : insert r ({2, 3} : Finset ℕ) ⊆ (Nat.card G).primeFactors :=
        Finset.insert_subset hr h23_sub
      have htri_le := Finset.sum_le_sum_of_subset (f := fun s ↦ Nat.card (Sylow s G)) htri_sub
      rw [Finset.sum_insert hr23, Finset.sum_pair (by decide), h2_eq, h3_eq, hsum] at htri_le
      have hr_ge1 : 1 ≤ Nat.card (Sylow r G) := one_le_natCard_sylow r
      omega
    exact ⟨hpf_eq, h2_eq, h3_eq⟩
  · rw [hpf, Finset.sum_pair (by decide), h2, h3]

/-- In a finite non-nilpotent group having exactly four nontrivial Sylow subgroups, every Sylow
$3$-subgroup is normal. -/
theorem normal_sylow_three_of_natCard_nontrivialSylowSubgroups_eq_four {G : Type*} [Group G]
    [Finite G] (hnil : ¬ Group.IsNilpotent G) (h4 : Nat.card (nontrivialSylowSubgroups G) = 4)
    (P : Sylow 3 G) : (P : Subgroup G).Normal := by
  have h3 : Nat.card (Sylow 3 G) = 1 :=
    ((natCard_nontrivialSylowSubgroups_eq_four_iff hnil).mp h4).2.2
  have : Finite (Sylow 3 G) := finite_sylow 3 G
  have : Subsingleton (Sylow 3 G) := Finite.card_le_one_iff_subsingleton.mp h3.le
  exact Sylow.normal_of_subsingleton P

end NonNilpotentSylow

/-! ### 4. Nilpotency for Finite Groups with $\delta_{\mathcal{CD}}(G) < 5$ -/

section NilpotencyTheorem

private lemma card_sylow_eq_prime_of_deltaCD_four_not_cd {G : Type*} [Group G] [Finite G]
    (hdelta : deltaCD G = 4)
    (h4 : Nat.card (nontrivialSylowSubgroups G) = 4)
    (hcd_ns : ∀ H ∈ nontrivialSylowSubgroups G, ¬ H.IsChermakDelgado)
    (hbot : (⊥ : Subgroup G).IsChermakDelgado)
    {p : ℕ} (hp : p.Prime) (hdvd : p ∣ Nat.card G) (P : Sylow p G) :
    Nat.card P = p := by
  classical
  have : Finite (Subgroup G) := finite_subgroup G
  have : Fact p.Prime := ⟨hp⟩
  have hp_dvd_P : p ∣ Nat.card P := P.dvd_card_of_dvd_card hdvd
  obtain ⟨x, hx_ord⟩ := exists_prime_orderOf_dvd_card' p hp_dvd_P
  let K : Subgroup G := Subgroup.zpowers (x : G)
  have hK_card : Nat.card K = p := by
    rw [Nat.card_zpowers, Subgroup.orderOf_coe, hx_ord]
  have hK_ne : K ≠ ⊥ := K.one_lt_card_iff_ne_bot.mp (hK_card ▸ hp.one_lt)
  have hKp : IsPGroup p K := IsPGroup.of_card (n := 1) (by rw [hK_card, pow_one])
  have hK_not_cd : ¬ K.IsChermakDelgado :=
    fun hK_cd ↦ hK_ne (eq_bot_of_isChermakDelgado_bot_of_isPGroup hbot hp hK_cd hKp)
  let ι : nontrivialSylowSubgroups G → {H : Subgroup G // ¬ H.IsChermakDelgado} :=
    fun H ↦ ⟨H.1, hcd_ns H.1 H.2⟩
  have hι_inj : Function.Injective ι := fun x y h ↦ Subtype.ext (by
    simpa [ι] using congrArg Subtype.val h)
  have hι_bij : Function.Bijective ι :=
    (Nat.bijective_iff_injective_and_card ι).mpr ⟨hι_inj, by rw [← deltaCD_def, hdelta, h4]⟩
  obtain ⟨⟨K', hK'_mem⟩, hKK'⟩ := hι_bij.surjective ⟨K, hK_not_cd⟩
  have hK_eq : K' = K := congrArg Subtype.val hKK'
  have hK_mem : K ∈ nontrivialSylowSubgroups G := hK_eq ▸ hK'_mem
  obtain ⟨_, q, hq, Q, hQK⟩ := mem_nontrivialSylowSubgroups_iff.mp hK_mem
  have : Fact q.Prime := ⟨hq⟩
  have hQ_card : Nat.card Q = p := (congrArg (fun H : Subgroup G ↦ Nat.card H) hQK).trans hK_card
  obtain ⟨m, hm⟩ := IsPGroup.iff_card.mp Q.isPGroup
  have hm0 : m ≠ 0 := fun h ↦ by
    rw [h, pow_zero] at hm; rw [hm] at hQ_card; exact hp.ne_one hQ_card.symm
  have hqp : q = p :=
    ((Nat.Prime.dvd_iff_eq hp hq.ne_one).mp (hQ_card ▸ hm ▸ dvd_pow_self q hm0)).symm
  subst hqp
  rw [P.card_eq_multiplicity, ← Q.card_eq_multiplicity, hQ_card]

private lemma isChermakDelgado_sylow_three_of_deltaCD_eq_four {G : Type*} [Group G] [Finite G]
    (hdelta : deltaCD G = 4) (h4 : Nat.card (nontrivialSylowSubgroups G) = 4)
    (hpf : (Nat.card G).primeFactors = {2, 3})
    (h2_not_cd : ∀ P : Sylow 2 G, ¬ (P : Subgroup G).IsChermakDelgado)
    (S : Sylow 3 G) (hS_uniq : Unique (Sylow 3 G)) :
    (S : Subgroup G).IsChermakDelgado := by
  classical
  have : Finite (Subgroup G) := finite_subgroup G
  have : Finite (Sylow 3 G) := finite_sylow 3 G
  by_contra hS_not_cd
  have hcd_ns : ∀ H ∈ nontrivialSylowSubgroups G, ¬ H.IsChermakDelgado := by
    intro H hH_mem
    obtain ⟨hH_ne, p, hp, P, rfl⟩ := mem_nontrivialSylowSubgroups_iff.mp hH_mem
    have hp_mem : p ∈ ({2, 3} : Finset ℕ) :=
      hpf ▸ prime_mem_primeFactors_of_sylow_ne_bot hp hH_ne
    rcases Finset.mem_insert.mp hp_mem with rfl | hp3
    · exact h2_not_cd P
    · obtain rfl := Finset.mem_singleton.mp hp3
      rw [Subsingleton.elim P S]
      exact hS_not_cd
  let ι : nontrivialSylowSubgroups G → {H : Subgroup G // ¬ H.IsChermakDelgado} :=
    fun H ↦ ⟨H.1, hcd_ns H.1 H.2⟩
  have hι_bij : Function.Bijective ι :=
    (Nat.bijective_iff_injective_and_card ι).mpr
      ⟨fun x y heq ↦ Subtype.ext (by simpa [ι] using congrArg Subtype.val heq),
       by rw [← deltaCD_def, hdelta, h4]⟩
  have hbot : (⊥ : Subgroup G).IsChermakDelgado := by
    by_contra hbot_not
    obtain ⟨⟨H, hH_mem⟩, hH_bot⟩ := hι_bij.surjective ⟨⊥, hbot_not⟩
    exact hH_mem.1 (congrArg Subtype.val hH_bot)
  have h2_dvd : 2 ∣ Nat.card G := Nat.dvd_of_mem_primeFactors (hpf ▸ by simp)
  have h3_dvd : 3 ∣ Nat.card G := Nat.dvd_of_mem_primeFactors (hpf ▸ by simp)
  obtain ⟨P₂⟩ : Nonempty (Sylow 2 G) := inferInstance
  have hP₂_card : Nat.card P₂ = 2 :=
    card_sylow_eq_prime_of_deltaCD_four_not_cd hdelta h4 hcd_ns hbot Nat.prime_two h2_dvd P₂
  have hS_card : Nat.card S = 3 :=
    card_sylow_eq_prime_of_deltaCD_four_not_cd hdelta h4 hcd_ns hbot Nat.prime_three h3_dvd S
  have hfac2 : (Nat.card G).factorization 2 = 1 := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hcard := P₂.card_eq_multiplicity
    rw [hP₂_card] at hcard
    exact Nat.pow_right_injective (by decide : 1 < 2) (hcard.symm.trans (pow_one 2).symm)
  have hfac3 : (Nat.card G).factorization 3 = 1 := by
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have hcard := S.card_eq_multiplicity
    rw [hS_card] at hcard
    exact Nat.pow_right_injective (by decide : 1 < 3) (hcard.symm.trans (pow_one 3).symm)
  have hG_card : Nat.card G = 6 := by
    rw [Nat.prod_primeFactors_pow_factorization Nat.card_pos.ne', hpf,
      Finset.prod_pair (by decide), hfac2, hfac3]
    decide
  have hmax_eq : Group.maxChermakDelgadoMeasure G = 6 := by
    rw [← Subgroup.isChermakDelgado_iff.mp hbot, Subgroup.chermakDelgadoMeasure_bot, hG_card]
  have hS_cyc : IsCyclic (S : Subgroup G) := isCyclic_of_prime_card hS_card
  have hS_comm : IsMulCommutative ↥(S : Subgroup G) := IsCyclic.isMulCommutative
  have hS_le_C : (S : Subgroup G) ≤ Subgroup.centralizer ((S : Subgroup G) : Set G) :=
    Subgroup.le_centralizer (S : Subgroup G)
  have hC_ge3 : 3 ≤ Nat.card ↥(Subgroup.centralizer ((S : Subgroup G) : Set G)) :=
    hS_card.symm.trans_le (Subgroup.card_le_of_le hS_le_C)
  have hS_meas_le : (S : Subgroup G).chermakDelgadoMeasure ≤ 6 :=
    hmax_eq ▸ Group.chermakDelgadoMeasure_le_max (S : Subgroup G)
  rw [Subgroup.chermakDelgadoMeasure_def, hS_card] at hS_meas_le
  nlinarith

private lemma isChermakDelgado_top_of_deltaCD_eq_four_of_sylow_three {G : Type*} [Group G]
    [Finite G] (hdelta : deltaCD G = 4) (hpf : (Nat.card G).primeFactors = {2, 3})
    (h2 : Nat.card (Sylow 2 G) = 3)
    (h2_not_cd : ∀ P : Sylow 2 G, ¬ (P : Subgroup G).IsChermakDelgado)
    (S : Sylow 3 G) (hS_cd : (S : Subgroup G).IsChermakDelgado) :
    (⊤ : Subgroup G).IsChermakDelgado := by
  classical
  have : Finite (Subgroup G) := finite_subgroup G
  have : Finite (Sylow 2 G) := finite_sylow 2 G
  have h2_dvd : 2 ∣ Nat.card G := Nat.dvd_of_mem_primeFactors (hpf ▸ by simp)
  have h3_dvd : 3 ∣ Nat.card G := Nat.dvd_of_mem_primeFactors (hpf ▸ by simp)
  have hS_ne : (S : Subgroup G) ≠ ⊥ := by
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    exact S.ne_bot_of_dvd_card h3_dvd
  have hbot_not_cd : ¬ (⊥ : Subgroup G).IsChermakDelgado :=
    not_isChermakDelgado_bot_of_ne_bot_isPGroup Nat.prime_three hS_cd hS_ne S.isPGroup
  let ι : Option (Sylow 2 G) → {H : Subgroup G // ¬ H.IsChermakDelgado}
    | none => ⟨⊥, hbot_not_cd⟩
    | some P => ⟨(P : Subgroup G), h2_not_cd P⟩
  have hι_inj : Function.Injective ι := by
    rintro (_ | P₁) (_ | P₂) heq
    · rfl
    · exfalso
      have hbot_eq : (⊥ : Subgroup G) = (P₂ : Subgroup G) := congrArg Subtype.val heq
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      exact P₂.ne_bot_of_dvd_card h2_dvd hbot_eq.symm
    · exfalso
      have hbot_eq : (P₁ : Subgroup G) = ⊥ := congrArg Subtype.val heq
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      exact P₁.ne_bot_of_dvd_card h2_dvd hbot_eq
    · exact congrArg some (Sylow.ext (congrArg Subtype.val heq))
  have hι_bij : Function.Bijective ι :=
    (Nat.bijective_iff_injective_and_card ι).mpr
      ⟨hι_inj, by rw [Finite.card_option, h2, ← deltaCD_def, hdelta]⟩
  by_contra htop_not
  obtain ⟨x, hx⟩ := hι_bij.surjective ⟨⊤, htop_not⟩
  rcases x with _ | P
  · have : (⊥ : Subgroup G) = ⊤ := congrArg Subtype.val hx
    have h1 : Nat.card G = 1 := by
      rw [← Subgroup.card_top, ← this, Subgroup.card_bot]
    omega
  · have hP_top : (P : Subgroup G) = ⊤ := congrArg Subtype.val hx
    have hcard_eq : Nat.card P = Nat.card G := by
      simpa only [Subgroup.card_top] using congrArg (fun H : Subgroup G ↦ Nat.card H) hP_top
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp P.isPGroup
    rw [← hcard_eq, hk] at h3_dvd
    exact (Nat.prime_three.coprime_iff_not_dvd.mp
      ((Nat.prime_three.coprime_iff_not_dvd.mpr (by decide)).pow_right k)) h3_dvd

private lemma normal_sylow_two_of_isChermakDelgado_sylow_three_top {G : Type*} [Group G] [Finite G]
    (hpf : (Nat.card G).primeFactors = {2, 3}) (S : Sylow 3 G) (hS_norm : (S : Subgroup G).Normal)
    (hS_cd : (S : Subgroup G).IsChermakDelgado) (htop_cd : (⊤ : Subgroup G).IsChermakDelgado) :
    ∃ T : Sylow 2 G, (T : Subgroup G).Normal := by
  let C : Subgroup G := Subgroup.centralizer ((S : Subgroup G) : Set G)
  have hmeas_eq : (S : Subgroup G).chermakDelgadoMeasure = (⊤ : Subgroup G).chermakDelgadoMeasure :=
    (Subgroup.isChermakDelgado_iff.mp hS_cd).trans (Subgroup.isChermakDelgado_iff.mp htop_cd).symm
  rw [Subgroup.chermakDelgadoMeasure_def, Subgroup.chermakDelgadoMeasure_top, S.coe_coe] at hmeas_eq
  have hG_dvd_mul : Nat.card G ∣ Nat.card S * Nat.card C :=
    ⟨Nat.card ↥(Subgroup.center G), hmeas_eq⟩
  let a := (Nat.card G).factorization 2
  let b := (Nat.card G).factorization 3
  have hG_prod : Nat.card G = 2 ^ a * 3 ^ b := by
    rw [Nat.prod_primeFactors_pow_factorization Nat.card_pos.ne', hpf, Finset.prod_pair (by decide)]
  have hS_card : Nat.card S = 3 ^ b := by
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    exact S.card_eq_multiplicity
  have h2a_dvd_C : 2 ^ a ∣ Nat.card C := by
    rw [hG_prod, hS_card, mul_comm (2 ^ a) (3 ^ b)] at hG_dvd_mul
    exact Nat.dvd_of_mul_dvd_mul_left (pow_pos (by decide) b) hG_dvd_mul
  have hC_fac2 : (Nat.card C).factorization 2 = a := by
    have hle : a ≤ (Nat.card C).factorization 2 :=
      (Nat.prime_two.pow_dvd_iff_le_factorization Nat.card_pos.ne').mp h2a_dvd_C
    have hge : (Nat.card C).factorization 2 ≤ a :=
      Nat.factorization_le_iff_dvd Nat.card_pos.ne' Nat.card_pos.ne' |>.mpr
        C.card_subgroup_dvd_card 2
    omega
  obtain ⟨T₀⟩ : Nonempty (Sylow 2 C) := inferInstance
  have hT₀_card : Nat.card T₀ = 2 ^ a := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    rw [T₀.card_eq_multiplicity, hC_fac2]
  let T : Subgroup G := (T₀ : Subgroup C).map C.subtype
  have hT_card : Nat.card T = 2 ^ a := by
    let e := ((T₀ : Subgroup C).equivMapOfInjective C.subtype C.subtype_injective).toEquiv
    rw [← Nat.card_congr e, hT₀_card]
  have hT_syl_card : Nat.card T = 2 ^ (Nat.card G).factorization 2 := hT_card
  let T_syl : Sylow 2 G :=
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    Sylow.ofCard T hT_syl_card
  have hT_le_C : T ≤ C := Subgroup.map_subtype_le (T₀ : Subgroup C)
  have hS_le_cent_T : (S : Subgroup G) ≤ Subgroup.centralizer (T : Set G) := by
    intro s hs
    rw [Subgroup.mem_centralizer_iff]
    intro t ht
    exact (Subgroup.mem_centralizer_iff.mp (hT_le_C ht) s hs).symm
  have hST_le_norm : (S : Subgroup G) ⊔ T ≤ Subgroup.normalizer (T : Set G) :=
    sup_le (hS_le_cent_T.trans (Subgroup.centralizer_le_normalizer (T : Set G)))
      Subgroup.le_normalizer
  have hST_disj : (S : Subgroup G) ⊓ T = ⊥ := by
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact disjoint_iff.mp (IsPGroup.disjoint_of_ne 3 2 (by decide)
      (S : Subgroup G) T S.isPGroup (IsPGroup.of_card hT_card))
  have hST_mul_card : Nat.card ↥((S : Subgroup G) ⊔ T) = Nat.card G := by
    have hmul := Subgroup.ncard_mul_mul_card_inf (S : Subgroup G) T
    rw [← Subgroup.normal_mul (S : Subgroup G) T, ← Nat.card_coe_set_eq,
      hST_disj, Subgroup.card_bot, mul_one, hS_card, hT_card, mul_comm, ← hG_prod] at hmul
    simpa only [SetLike.coe_sort_coe] using hmul
  have hST_top : (S : Subgroup G) ⊔ T = ⊤ :=
    Subgroup.eq_top_of_card_eq _ hST_mul_card
  exact ⟨T_syl, Subgroup.normalizer_eq_top_iff.mp (top_unique (hST_top ▸ hST_le_norm))⟩

/-- **Main Nilpotency Theorem**: every finite group $G$ with $\delta_{\mathcal{CD}}(G) < 5$ is
nilpotent. -/
theorem isNilpotent_of_deltaCD_lt_five {G : Type*} [Group G] [Finite G]
    (h : deltaCD G < 5) : Group.IsNilpotent G := by
  by_contra hnil
  have h4_le : 4 ≤ Nat.card (nontrivialSylowSubgroups G) :=
    four_le_natCard_nontrivialSylowSubgroups_of_not_isNilpotent hnil
  have hle_delta : Nat.card (nontrivialSylowSubgroups G) ≤ deltaCD G :=
    natCard_nontrivialSylowSubgroups_le_deltaCD G
  have hdelta : deltaCD G = 4 := by omega
  have h4 : Nat.card (nontrivialSylowSubgroups G) = 4 := by omega
  obtain ⟨hpf, h2, _⟩ := (natCard_nontrivialSylowSubgroups_eq_four_iff hnil).mp h4
  have : Finite (Sylow 2 G) := finite_sylow 2 G
  have : Finite (Sylow 3 G) := finite_sylow 3 G
  have h2_not_norm : ∀ P : Sylow 2 G, ¬ (P : Subgroup G).Normal := by
    intro P hP_norm
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have : Unique (Sylow 2 G) := Sylow.unique_of_normal P hP_norm
    have hcard1 : Nat.card (Sylow 2 G) = 1 := Nat.card_unique
    omega
  have h2_not_cd : ∀ P : Sylow 2 G, ¬ (P : Subgroup G).IsChermakDelgado :=
    fun P hP_cd ↦ h2_not_norm P (normal_of_sylow_isChermakDelgado hP_cd Nat.prime_two)
  obtain ⟨S⟩ : Nonempty (Sylow 3 G) := inferInstance
  have hS_norm : (S : Subgroup G).Normal :=
    normal_sylow_three_of_natCard_nontrivialSylowSubgroups_eq_four hnil h4 S
  have hS_uniq : Unique (Sylow 3 G) :=
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    Sylow.unique_of_normal S hS_norm
  have hS_cd : (S : Subgroup G).IsChermakDelgado :=
    isChermakDelgado_sylow_three_of_deltaCD_eq_four hdelta h4 hpf h2_not_cd S hS_uniq
  have htop_cd : (⊤ : Subgroup G).IsChermakDelgado :=
    isChermakDelgado_top_of_deltaCD_eq_four_of_sylow_three hdelta hpf h2 h2_not_cd S hS_cd
  obtain ⟨T, hT_norm⟩ :=
    normal_sylow_two_of_isChermakDelgado_sylow_three_top hpf S hS_norm hS_cd htop_cd
  exact h2_not_norm T hT_norm

end NilpotencyTheorem

/-! ### 5. Dihedral Witness for the $n = 4$ Characterization -/

section ErratumWitness

/-- Concrete witness for the sharpness of `natCard_nontrivialSylowSubgroups_eq_four_iff`:
`DihedralGroup 9` of order $18 = 2 \cdot 3^2$ is a non-nilpotent $\{2, 3\}$-group with a normal
Sylow $3$-subgroup ($n_3 = 1$), yet it has $n_2 = 9 \ne 3$ Sylow $2$-subgroups and hence
$10 \ne 4$ nontrivial Sylow subgroups. -/
theorem dihedralGroup_nine_sylow_witness :
    ¬ Group.IsNilpotent (DihedralGroup 9) ∧
      (Nat.card (DihedralGroup 9)).primeFactors = {2, 3} ∧
      (∀ P : Sylow 3 (DihedralGroup 9), (P : Subgroup (DihedralGroup 9)).Normal) ∧
      Nat.card (nontrivialSylowSubgroups (DihedralGroup 9)) = 10 := by
  have hG18 : Nat.card (DihedralGroup 9) = 18 := DihedralGroup.nat_card
  have hnot_nil : ¬ Group.IsNilpotent (DihedralGroup 9) := by
    intro hnil
    have hne : Subgroup.center (DihedralGroup 9) ≠ ⊥ :=
      Group.IsNilpotent.center_ne_bot (DihedralGroup 9)
    exact hne (DihedralGroup.center_eq_bot_of_odd_ne_one (by decide) (by decide))
  have hpf : (Nat.card (DihedralGroup 9)).primeFactors = {2, 3} := by
    have h18 : (18 : ℕ) = 2 * (3 * 3) := rfl
    rw [hG18, h18, Nat.primeFactors_mul (by decide) (by decide),
      Nat.primeFactors_mul (by decide) (by decide),
      Nat.Prime.primeFactors Nat.prime_two, Nat.Prime.primeFactors Nat.prime_three]
    simp
  let R : Subgroup (DihedralGroup 9) := Subgroup.zpowers (DihedralGroup.r (1 : ZMod 9))
  have hR_card : Nat.card R = 9 := by
    rw [Nat.card_zpowers, DihedralGroup.orderOf_r_one]
  have hfac3 : (Nat.card (DihedralGroup 9)).factorization 3 = 2 := by
    have ha := (Nat.prime_three.pow_dvd_iff_le_factorization (by decide : (18 : ℕ) ≠ 0)).mp
      (by decide : 3 ^ 2 ∣ 18)
    have hb := mt (Nat.prime_three.pow_dvd_iff_le_factorization (by decide : (18 : ℕ) ≠ 0)).mpr
      (by decide : ¬ 3 ^ 3 ∣ 18)
    rw [hG18]; omega
  have hR_syl : Nat.card R = 3 ^ (Nat.card (DihedralGroup 9)).factorization 3 := by
    rw [hR_card, hfac3]; norm_num
  let P₀ : Sylow 3 (DihedralGroup 9) :=
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    Sylow.ofCard R hR_syl
  have hR_idx : R.index = 2 := by
    have hmul := R.card_mul_index
    rw [hR_card, hG18] at hmul
    omega
  have hR_norm : R.Normal := Subgroup.normal_of_index_eq_two hR_idx
  have hP₀_norm : (P₀ : Subgroup (DihedralGroup 9)).Normal := hR_norm
  have h3_uniq : Unique (Sylow 3 (DihedralGroup 9)) :=
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    Sylow.unique_of_normal P₀ hP₀_norm
  have h3_norm : ∀ P : Sylow 3 (DihedralGroup 9), (P : Subgroup (DihedralGroup 9)).Normal := by
    intro P
    rw [Subsingleton.elim P P₀]
    exact hP₀_norm
  have h3_card : Nat.card (Sylow 3 (DihedralGroup 9)) = 1 := Nat.card_unique
  have hfac2 : (Nat.card (DihedralGroup 9)).factorization 2 = 1 := by
    have ha := (Nat.prime_two.pow_dvd_iff_le_factorization (by decide : (18 : ℕ) ≠ 0)).mp
      (by decide : 2 ^ 1 ∣ 18)
    have hb := mt (Nat.prime_two.pow_dvd_iff_le_factorization (by decide : (18 : ℕ) ≠ 0)).mpr
      (by decide : ¬ 2 ^ 2 ∣ 18)
    rw [hG18]; omega
  let Qfun : ZMod 9 → Sylow 2 (DihedralGroup 9) := fun i ↦
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hord : orderOf (DihedralGroup.sr i) = 2 := by
      refine orderOf_eq_prime ?_ (fun h ↦ by cases h)
      rw [sq, DihedralGroup.sr_mul_sr, sub_self, DihedralGroup.r_zero]
    Sylow.ofCard (Subgroup.zpowers (DihedralGroup.sr i)) (by
      rw [Nat.card_zpowers, hord, hfac2, pow_one])
  have hQ_inj : Function.Injective Qfun := by
    intro i j heq
    have hsub : Subgroup.zpowers (DihedralGroup.sr i) = Subgroup.zpowers (DihedralGroup.sr j) :=
      congrArg (fun P : Sylow 2 (DihedralGroup 9) ↦ (P : Subgroup (DihedralGroup 9))) heq
    have hmem : DihedralGroup.sr i ∈ Subgroup.zpowers (DihedralGroup.sr j) :=
      hsub ▸ Subgroup.mem_zpowers (DihedralGroup.sr i)
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hmem
    have hord_j : orderOf (DihedralGroup.sr j) = 2 :=
      orderOf_eq_prime (by rw [sq, DihedralGroup.sr_mul_sr, sub_self, DihedralGroup.r_zero])
        (fun h ↦ by cases h)
    rw [← zpow_mod_orderOf, hord_j] at hk
    change DihedralGroup.sr j ^ (k % 2) = DihedralGroup.sr i at hk
    rcases Int.emod_two_eq_zero_or_one k with h0 | h1
    · rw [h0, zpow_zero] at hk
      exact False.elim (by cases hk)
    · rw [h1, zpow_one] at hk
      cases hk
      rfl
  have h2_ge : 9 ≤ Nat.card (Sylow 2 (DihedralGroup 9)) := by
    simpa only [Nat.card_zmod] using Nat.card_le_card_of_injective Qfun hQ_inj
  have h2_le : Nat.card (Sylow 2 (DihedralGroup 9)) ≤ 9 := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hdvd := (Qfun 0).card_dvd_index
    have hidx : (Qfun 0 : Subgroup (DihedralGroup 9)).index = 9 := by
      have hmul := (Qfun 0 : Subgroup (DihedralGroup 9)).card_mul_index
      have hqcard : Nat.card (Qfun 0) = 2 := by
        rw [(Qfun 0).card_eq_multiplicity, hfac2, pow_one]
      rw [hqcard, hG18] at hmul
      omega
    rw [hidx] at hdvd
    exact Nat.le_of_dvd (by decide) hdvd
  have h2_card : Nat.card (Sylow 2 (DihedralGroup 9)) = 9 := le_antisymm h2_le h2_ge
  have hsum : Nat.card (nontrivialSylowSubgroups (DihedralGroup 9)) = 10 := by
    rw [natCard_nontrivialSylowSubgroups_eq_sum, hpf, Finset.sum_pair (by decide), h2_card, h3_card]
  exact ⟨hnot_nil, hpf, h3_norm, hsum⟩

end ErratumWitness

end Papers.arxiv_2211_14910
