module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefanos Aivazidis, Maria Loukaki,
   "Subgroup congruences for groups of prime power order", arXiv:2201.07504,
   https://arxiv.org/abs/2201.07504, DOI: https://doi.org/10.1016/j.jalgebra.2022.08.002.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.GroupTheory.Exponent
public import Mathlib.GroupTheory.PGroup
public import Papers.arxiv_2201_07504.Defs
public import Papers.arxiv_2201_07504.MainTheorems
import PaperLib.GroupTheory.PGroup.NormalAbelian
import PaperLib.GroupTheory.PGroup.NormalAbelianExponent

/-!
# Abelian Subgroup Corollaries

This module applies the subgroup congruence equivalences of `MainTheorems` to the classes of finite
abelian groups and finite abelian groups of bounded prime-power exponent:

- `condA_abelianExpDvdClass`: Berkovich's theorem yields `CondA` for abelian subgroups of exponent
  dividing `p ^ k` whenever `2 < p ^ k`.
- `corollary_I_isaacs_yanovski`: Corollary I (recovering the theorem of Isaacs and Yanovski) — the
  number of maximal abelian subgroups of exponent dividing `e > 2` containing a given abelian
  subgroup `H` of exponent dividing `e` is congruent to `1` modulo `p`.
- `condA_abelianClass` and `yanovski_maximal_abelian_modEq_one`: every finite `p`-group satisfies
  `CondA` for `abelianClass`, and the number of maximal abelian subgroups containing a given
  abelian subgroup is congruent to `1` modulo `p`.
- `corollary_II_miller`: Corollary II (recovering Miller's theorem via Burnside's bound on maximal
  normal abelian subgroups) — if `|G| = p ^ n` and `k.choose 2 < n`, then the number of abelian
  subgroups of order `p ^ k` in `G` is congruent to `1` modulo `p`.

All proofs use standard Lean axioms only.
-/

public section

namespace Papers.arxiv_2201_07504

universe u

private lemma card_set_eq_of_iff {α : Type*} {P Q : α → Prop} (h : ∀ a, P a ↔ Q a) :
    Nat.card {a : α | P a} = Nat.card {a : α | Q a} :=
  congrArg (fun S : Set α ↦ Nat.card S) (Set.ext h)

private lemma le_of_choose_two_lt_of_two_mul_le {n k s : ℕ}
    (hkn : k.choose 2 < n) (hburn : 2 * n ≤ s * (s + 1)) : k ≤ s := by
  have htwo : 2 * k.choose 2 = k * (k - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' (Nat.even_mul_pred_self k).two_dvd
  by_contra hlt
  have hsk : s + 1 ≤ k := Nat.lt_of_not_ge hlt
  have hsk1 : s ≤ k - 1 := Nat.le_sub_one_of_lt (Nat.lt_of_not_ge hlt)
  have hmul : s * (s + 1) ≤ (k - 1) * k := Nat.mul_le_mul hsk1 hsk
  have hmul' : s * (s + 1) ≤ k * (k - 1) := by simpa [mul_comm] using hmul
  omega

/-- By Berkovich's theorem on abelian overgroups of index `p` and bounded exponent, every finite
`p`-group satisfies `CondA` for the class `abelianExpDvdClass (p ^ k)` whenever `2 < p ^ k`. -/
theorem condA_abelianExpDvdClass {p : ℕ} [Fact p.Prime] {G : Type u} [Group G] [Finite G]
    (hG : IsPGroup p G) {k : ℕ} (hk : 2 < p ^ k) :
    CondA (abelianExpDvdClass (p ^ k)) p G := by
  rw [condA_iff]
  intro H _ hne
  obtain ⟨B, hHB, hBX, _⟩ := (aCount_ne_zero_iff (abelianExpDvdClass (p ^ k)) p H).mp hne
  obtain ⟨hBcomm, hBexp⟩ := (isXSubgroup_abelianExpDvdClass_iff (p ^ k) B).mp hBX
  have hcard_eq : aCount (abelianExpDvdClass (p ^ k)) p H =
      Nat.card {T : Subgroup G | IsMulCommutative ↥T ∧ H < T ∧
        Nat.card ↥T = p * Nat.card ↥H ∧ Monoid.exponent ↥T ∣ p ^ k} := by
    rw [aCount_def]
    refine card_set_eq_of_iff fun T ↦ ?_
    rw [isXSubgroup_abelianExpDvdClass_iff]
    exact ⟨fun ⟨h1, ⟨h2, h3⟩, h4⟩ ↦ ⟨h2, h1, h4, h3⟩,
      fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h2, ⟨h1, h4⟩, h3⟩⟩
  rw [hcard_eq]
  exact hG.card_abelian_index_prime_exponent_dvd_modEq_one hk hHB hBexp

/-- **Corollary I** (Isaacs–Yanovski): in a finite `p`-group `P`, if `e > 2` is a power of `p`
and `H ≤ P` is an abelian subgroup whose exponent divides `e`, then the number of subgroups `A` of
`P` containing `H` that are maximal among abelian subgroups of exponent dividing `e` is congruent
to `1` modulo `p`. -/
theorem corollary_I_isaacs_yanovski {p : ℕ} [Fact p.Prime] {P : Type u} [Group P] [Finite P]
    (hP : IsPGroup p P) {e : ℕ} (he : ∃ k : ℕ, e = p ^ k) (he2 : 2 < e)
    {H : Subgroup P} [IsMulCommutative ↥H] (hHexp : Monoid.exponent ↥H ∣ e) :
    Nat.card {A : Subgroup P | H ≤ A ∧
      Maximal (fun K : Subgroup P ↦ IsMulCommutative ↥K ∧ Monoid.exponent ↥K ∣ e) A} ≡
        1 [MOD p] := by
  rcases he with ⟨k, rfl⟩
  have hB : CondB (abelianExpDvdClass (p ^ k)) p P :=
    condA_imp_condB hP (abelianExpDvdClass (p ^ k)) (condA_abelianExpDvdClass hP he2)
  have hHX : IsXSubgroup (abelianExpDvdClass (p ^ k)) H :=
    (isXSubgroup_abelianExpDvdClass_iff (p ^ k) H).mpr ⟨inferInstance, hHexp⟩
  have hpred : IsXSubgroup (abelianExpDvdClass (p ^ k)) =
      fun K : Subgroup P ↦ IsMulCommutative ↥K ∧ Monoid.exponent ↥K ∣ p ^ k := by
    funext K
    exact propext (isXSubgroup_abelianExpDvdClass_iff (p ^ k) K)
  have hcard_eq : bCount (abelianExpDvdClass (p ^ k)) H =
      Nat.card {A : Subgroup P | H ≤ A ∧
        Maximal (fun K : Subgroup P ↦
          IsMulCommutative ↥K ∧ Monoid.exponent ↥K ∣ p ^ k) A} := by
    rw [bCount_def]
    refine card_set_eq_of_iff fun A ↦ ?_
    rw [isMaximalXSubgroup_def, hpred]
  rw [← hcard_eq]
  exact (condB_iff (abelianExpDvdClass (p ^ k)) p P).mp hB H hHX

/-- Every finite `p`-group satisfies `CondA` for the class `abelianClass` of finite abelian
groups. -/
theorem condA_abelianClass {p : ℕ} [Fact p.Prime] {G : Type u} [Group G] [Finite G]
    (hG : IsPGroup p G) :
    CondA abelianClass p G := by
  have hp : p.Prime := Fact.out
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp hG
  have hk : 2 < p ^ (n + 2) := by
    have h4 : 2 ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left hp.two_le 2
    have hpow : p ^ 2 ≤ p ^ (n + 2) := Nat.pow_le_pow_right hp.pos (Nat.le_add_left 2 n)
    omega
  have hexp_all : ∀ K : Subgroup G, Monoid.exponent ↥K ∣ p ^ (n + 2) := by
    have : Fintype G := Fintype.ofFinite G
    intro K
    have h1 : Monoid.exponent ↥K ∣ Monoid.exponent G :=
      Monoid.exponent_dvd_of_monoidHom K.subtype K.subtype_injective
    have h2 : Monoid.exponent G ∣ Nat.card G := by
      rw [Monoid.exponent_dvd_iff_forall_pow_eq_one, Nat.card_eq_fintype_card]
      intro g
      exact pow_card_eq_one (x := g)
    have h3 : p ^ n ∣ p ^ (n + 2) := pow_dvd_pow p (Nat.le_add_right n 2)
    rw [hn] at h2
    exact h1.trans (h2.trans h3)
  have hX_iff : ∀ K : Subgroup G,
      IsXSubgroup abelianClass K ↔ IsXSubgroup (abelianExpDvdClass (p ^ (n + 2))) K := by
    intro K
    rw [isXSubgroup_abelianClass_iff, isXSubgroup_abelianExpDvdClass_iff]
    exact ⟨fun h ↦ ⟨h, hexp_all K⟩, fun h ↦ h.1⟩
  have ha_eq : ∀ H : Subgroup G,
      aCount abelianClass p H = aCount (abelianExpDvdClass (p ^ (n + 2))) p H := by
    intro H
    rw [aCount_def, aCount_def]
    refine card_set_eq_of_iff fun K ↦ ?_
    rw [hX_iff K]
  have hA := (condA_iff (abelianExpDvdClass (p ^ (n + 2))) p G).mp
    (condA_abelianExpDvdClass hG hk)
  rw [condA_iff]
  intro H hHX hne
  rw [ha_eq H] at hne ⊢
  exact hA H ((hX_iff H).mp hHX) hne

/-- Yanovski's theorem: in a finite `p`-group `G`, the number of maximal abelian subgroups
containing a given abelian subgroup `H` is congruent to `1` modulo `p`. -/
theorem yanovski_maximal_abelian_modEq_one {p : ℕ} [Fact p.Prime] {G : Type u} [Group G]
    [Finite G] (hG : IsPGroup p G) {H : Subgroup G} [IsMulCommutative ↥H] :
    Nat.card {A : Subgroup G | H ≤ A ∧
      Maximal (fun K : Subgroup G ↦ IsMulCommutative ↥K) A} ≡ 1 [MOD p] := by
  have hB : CondB abelianClass p G :=
    condA_imp_condB hG abelianClass (condA_abelianClass hG)
  have hHX : IsXSubgroup abelianClass H := (isXSubgroup_abelianClass_iff H).mpr inferInstance
  have hpred : IsXSubgroup abelianClass = fun K : Subgroup G ↦ IsMulCommutative ↥K := by
    funext K
    exact propext (isXSubgroup_abelianClass_iff K)
  have hcard_eq : bCount abelianClass H =
      Nat.card {A : Subgroup G | H ≤ A ∧
        Maximal (fun K : Subgroup G ↦ IsMulCommutative ↥K) A} := by
    rw [bCount_def]
    refine card_set_eq_of_iff fun A ↦ ?_
    rw [isMaximalXSubgroup_def, hpred]
  rw [← hcard_eq]
  exact (condB_iff abelianClass p G).mp hB H hHX

/-- **Corollary II** (Miller): if `G` is a finite group of order `p ^ n` with `p` prime and
`k.choose 2 < n`, then the number of abelian subgroups of `G` of order `p ^ k` is congruent to `1`
modulo `p`. -/
theorem corollary_II_miller {p : ℕ} [Fact p.Prime] {G : Type u} [Group G] [Finite G]
    {n k : ℕ} (hcard : Nat.card G = p ^ n) (hkn : k.choose 2 < n) :
    Nat.card {K : Subgroup G | IsMulCommutative ↥K ∧ Nat.card ↥K = p ^ k} ≡ 1 [MOD p] := by
  have hp : p.Prime := Fact.out
  have hG : IsPGroup p G := IsPGroup.of_card hcard
  have hB2 : CondB2 abelianClass p G :=
    (theorem_II_forward hG abelianClass (condA_abelianClass hG)).2
  have hbotX : IsXSubgroup abelianClass (⊥ : Subgroup G) :=
    (isXSubgroup_abelianClass_iff (⊥ : Subgroup G)).mpr inferInstance
  obtain ⟨A, _, hAmax, hAcard_eq⟩ :=
    exists_maximalNormal_card_eq_nsupX abelianClass inferInstance hbotX
  obtain ⟨s, hs⟩ := IsPGroup.iff_card.mp (hG.to_subgroup A)
  have hAmax' : Maximal (fun H : Subgroup G ↦ H.Normal ∧ IsMulCommutative ↥H) A := by
    have hpred : (fun K : Subgroup G ↦ K.Normal ∧ IsXSubgroup abelianClass K) =
        fun K : Subgroup G ↦ K.Normal ∧ IsMulCommutative ↥K := by
      funext K
      exact propext (and_congr_right fun _ ↦ isXSubgroup_abelianClass_iff K)
    rw [isMaximalNormalXSubgroup_def, hpred] at hAmax
    exact hAmax
  have hC : Subgroup.centralizer (A : Set G) = A :=
    hG.centralizer_eq_self_of_maximal_normal_abelian hAmax'
  have : A.Normal := hAmax.normal
  have hburn : 2 * n ≤ s * (s + 1) :=
    hG.two_mul_le_mul_succ_of_centralizer_eq_self hC hs hcard
  have hks : k ≤ s := le_of_choose_two_lt_of_two_mul_le hkn hburn
  have hbot_le : Nat.card (⊥ : Subgroup G) ≤ p ^ k := by
    rw [Nat.card_unique]
    exact Nat.one_le_pow k p hp.pos
  have hle_nsup : p ^ k ≤ nsupX abelianClass (⊥ : Subgroup G) := by
    rw [← hAcard_eq, hs]
    exact Nat.pow_le_pow_right hp.pos hks
  have hmod : cCount abelianClass p k (⊥ : Subgroup G) ≡ 1 [MOD p] :=
    (condB2_iff abelianClass p G).mp hB2 ⊥ inferInstance hbotX k hbot_le hle_nsup
  have hcard_eq : cCount abelianClass p k (⊥ : Subgroup G) =
      Nat.card {K : Subgroup G | IsMulCommutative ↥K ∧ Nat.card ↥K = p ^ k} := by
    rw [cCount_def]
    refine card_set_eq_of_iff fun K ↦ ?_
    rw [isXSubgroup_abelianClass_iff]
    exact ⟨fun ⟨_, h1, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨bot_le, h1, h2⟩⟩
  rwa [hcard_eq] at hmod

end Papers.arxiv_2201_07504
