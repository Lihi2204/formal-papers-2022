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

public import PaperLib.GroupTheory.PGroup.ElemAbelian
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.GroupTheory.Exponent
public import Mathlib.GroupTheory.PGroup
public import Mathlib.SetTheory.Cardinal.NatCard
public import Papers.arxiv_2201_07504.Defs
public import Papers.arxiv_2201_07504.MainTheorems
import PaperLib.GroupTheory.PGroup.CentralOmega
import PaperLib.GroupTheory.PGroup.NormalAbelian
import PaperLib.GroupTheory.PGroup.NormalAbelianExponent
import PaperLib.GroupTheory.PGroup.SubgroupCongruence
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Elementary Abelian Subgroup Corollaries

This module formalizes the applications of Theorem II and Laffey's bound to elementary abelian
subgroups of finite `p`-groups:

- The shift parameter `corIIIShift` and rank lower bound `corIIIBound` deduced from Laffey (1980),
  Theorem 1 (`laffey_elemAbelian_rank_lower_bound`, `laffey_nsupX_elemAbelian_ge`).
- Verification of `CondA` for `elemAbelianClass p` when `p > 2` via Berkovich's theorem
  (`condA_elemAbelianClass_of_two_lt`).
- **Corollary III** for all odd primes `p > 2` (`corollary_III_odd`), normal elementary abelian
  subgroup existence for all primes including `p = 2` (`corollary_III_exists_normal`), and the
  `p = 2, k = 1` subgroup count congruence (`corollary_III_two_k_one`).
- The unnumbered odd-prime corollary deriving normal elementary abelian subgroups of order `p ^ k`
  for all `k ≤ m` from the exponent bound `e ≤ n / m - (m - 1) / 2`
  (`odd_order_elemAbelian_normal_of_exponent_le`).

All proofs use standard Lean axioms only.
-/

public section

namespace Papers.arxiv_2201_07504

universe u

/-! ### Parameters for the Laffey Lower Bound -/

/-- The shift parameter `y` in Corollary III: `(2e - 1) / 6` for `p = 2` and `(2e - 1) / 2` for
`p > 2`. -/
noncomputable def corIIIShift (p e : ℕ) : ℝ :=
  if p = 2 then (2 * (e : ℝ) - 1) / 6 else (2 * (e : ℝ) - 1) / 2

theorem corIIIShift_def (p e : ℕ) :
    corIIIShift p e = if p = 2 then (2 * (e : ℝ) - 1) / 6 else (2 * (e : ℝ) - 1) / 2 := by
  rfl

@[simp]
theorem corIIIShift_two (e : ℕ) : corIIIShift 2 e = (2 * (e : ℝ) - 1) / 6 := by
  simp [corIIIShift]

@[simp]
theorem corIIIShift_of_ne_two {p : ℕ} (hp : p ≠ 2) (e : ℕ) :
    corIIIShift p e = (2 * (e : ℝ) - 1) / 2 := by
  simp [corIIIShift, hp]

/-- The lower bound on `log_p (nsup_G(1))` in Corollary III: `-y + √(y² + 2n/3)` for `p = 2` and
`-y + √(y² + 2n)` for `p > 2`. -/
noncomputable def corIIIBound (p n e : ℕ) : ℝ :=
  if p = 2 then
    -corIIIShift 2 e + Real.sqrt (corIIIShift 2 e ^ 2 + 2 * (n : ℝ) / 3)
  else
    -corIIIShift p e + Real.sqrt (corIIIShift p e ^ 2 + 2 * (n : ℝ))

theorem corIIIBound_def (p n e : ℕ) :
    corIIIBound p n e =
      if p = 2 then
        -corIIIShift 2 e + Real.sqrt (corIIIShift 2 e ^ 2 + 2 * (n : ℝ) / 3)
      else
        -corIIIShift p e + Real.sqrt (corIIIShift p e ^ 2 + 2 * (n : ℝ)) := by
  rfl

theorem corIIIBound_two (n e : ℕ) :
    corIIIBound 2 n e =
      -corIIIShift 2 e + Real.sqrt (corIIIShift 2 e ^ 2 + 2 * (n : ℝ) / 3) := by
  simp [corIIIBound]

theorem corIIIBound_of_ne_two {p : ℕ} (hp : p ≠ 2) (n e : ℕ) :
    corIIIBound p n e =
      -corIIIShift p e + Real.sqrt (corIIIShift p e ^ 2 + 2 * (n : ℝ)) := by
  simp [corIIIBound, hp]

/-! ### Private Arithmetic and Exponent Helpers -/

private lemma one_le_exponent_of_one_le_card {p : ℕ} [hp : Fact p.Prime] {G : Type u} [Group G]
    {n e : ℕ} (hn : 1 ≤ n) (hcard : Nat.card G = p ^ n) (hexp : Monoid.exponent G = p ^ e) :
    1 ≤ e := by
  by_contra he
  have he0 : e = 0 := by omega
  have hexp1 : Monoid.exponent G = 1 := by rw [hexp, he0, pow_zero]
  have hsub : Subsingleton G := by
    refine ⟨fun a b ↦ ?_⟩
    have h1 : ∀ g : G, g = 1 := fun g ↦ by
      simpa [hexp1] using Monoid.pow_exponent_eq_one g
    rw [h1 a, h1 b]
  have hcard1 : Nat.card G = 1 := Nat.card_unique
  have hge2 : 2 ≤ p ^ n := by
    calc 2 ≤ p := hp.out.two_le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ n := Nat.pow_le_pow_right hp.out.pos hn
  omega

private lemma cast_mul_three_sub_one (r : ℕ) :
    ((r * (3 * r - 1) : ℕ) : ℝ) = (r : ℝ) * (3 * (r : ℝ) - 1) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp
  · rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_mul]
    norm_num

private lemma cast_mul_sub_one (r : ℕ) :
    ((r * (r - 1) : ℕ) : ℝ) = (r : ℝ) * ((r : ℝ) - 1) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp
  · rw [Nat.cast_mul, Nat.cast_sub hr]
    norm_num

private lemma isMaximalNormalXSubgroup_elemAbelian_iff {p : ℕ} {G : Type u} [Group G] [Finite G]
    {A : Subgroup G} :
    IsMaximalNormalXSubgroup (elemAbelianClass p) A ↔
      Maximal (fun H : Subgroup G ↦ H.Normal ∧ H.IsElemAbelian p) A := by
  rw [isMaximalNormalXSubgroup_def]
  have hpred : (fun H : Subgroup G ↦ H.Normal ∧ IsXSubgroup (elemAbelianClass p) H) =
      (fun H : Subgroup G ↦ H.Normal ∧ H.IsElemAbelian p) := by
    funext H
    exact propext (and_congr_right fun _ ↦ isXSubgroup_elemAbelianClass_iff p H)
  rw [hpred]

/-! ### Laffey's Bound on Maximal Normal Elementary Abelian Subgroups -/

/-- Quadratic lower bound on the rank `r` of any maximal normal elementary abelian subgroup of a
nontrivial finite `p`-group `G` of order `p ^ n` and exponent `p ^ e`, deduced from Laffey (1980),
Theorem 1. -/
theorem laffey_elemAbelian_rank_lower_bound {p : ℕ} [hp : Fact p.Prime] {G : Type u} [Group G]
    [Finite G] {n e r : ℕ} (hn : 1 ≤ n) (hcard : Nat.card G = p ^ n)
    (hexp : Monoid.exponent G = p ^ e) {A : Subgroup G}
    (hmax : Maximal (fun H : Subgroup G ↦ H.Normal ∧ H.IsElemAbelian p) A)
    (hAcard : Nat.card ↥A = p ^ r) :
    corIIIBound p n e ≤ r := by
  have hG : IsPGroup p G := IsPGroup.of_card hcard
  have he : 1 ≤ e := one_le_exponent_of_one_le_card hn hcard hexp
  have heR : (1 : ℝ) ≤ (e : ℝ) := by exact_mod_cast he
  rcases eq_or_lt_of_le hp.out.two_le with rfl | hp2
  · have hlaffey : 2 * n ≤ r * (3 * r - 1) + 2 * e * r :=
      IsPGroup.two_mul_le_of_maximal_normal_elemAbelian_two hG hcard hexp hmax hAcard
    have hlaffeyR : (2 * (n : ℝ)) ≤ (r : ℝ) * (3 * (r : ℝ) - 1) + 2 * (e : ℝ) * (r : ℝ) := by
      have hcast : ((2 * n : ℕ) : ℝ) ≤ ((r * (3 * r - 1) + 2 * e * r : ℕ) : ℝ) := by
        exact_mod_cast hlaffey
      rw [Nat.cast_mul, Nat.cast_add, cast_mul_three_sub_one, Nat.cast_mul, Nat.cast_mul] at hcast
      simpa using hcast
    rw [corIIIBound_two]
    set y : ℝ := corIIIShift 2 e
    have hy : y = (2 * (e : ℝ) - 1) / 6 := corIIIShift_two e
    have hsq : y ^ 2 + 2 * (n : ℝ) / 3 ≤ ((r : ℝ) + y) ^ 2 := by
      rw [hy]
      nlinarith
    have hnonneg : 0 ≤ (r : ℝ) + y := by
      have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
      linarith
    have hsqrt : Real.sqrt (y ^ 2 + 2 * (n : ℝ) / 3) ≤ (r : ℝ) + y :=
      (Real.sqrt_le_iff).mpr ⟨hnonneg, hsq⟩
    linarith
  · have hne2 : p ≠ 2 := by omega
    have hlaffey : 2 * n ≤ r * (r - 1) + 2 * e * r :=
      IsPGroup.two_mul_le_of_maximal_normal_elemAbelian_odd hp2 hG hcard hexp hmax hAcard
    have hlaffeyR : (2 * (n : ℝ)) ≤ (r : ℝ) * ((r : ℝ) - 1) + 2 * (e : ℝ) * (r : ℝ) := by
      have hcast : ((2 * n : ℕ) : ℝ) ≤ ((r * (r - 1) + 2 * e * r : ℕ) : ℝ) := by
        exact_mod_cast hlaffey
      rw [Nat.cast_mul, Nat.cast_add, cast_mul_sub_one, Nat.cast_mul, Nat.cast_mul] at hcast
      simpa using hcast
    rw [corIIIBound_of_ne_two hne2]
    set y : ℝ := corIIIShift p e
    have hy : y = (2 * (e : ℝ) - 1) / 2 := corIIIShift_of_ne_two hne2 e
    have hsq : y ^ 2 + 2 * (n : ℝ) ≤ ((r : ℝ) + y) ^ 2 := by
      rw [hy]
      nlinarith
    have hnonneg : 0 ≤ (r : ℝ) + y := by
      have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
      linarith
    have hsqrt : Real.sqrt (y ^ 2 + 2 * (n : ℝ)) ≤ (r : ℝ) + y :=
      (Real.sqrt_le_iff).mpr ⟨hnonneg, hsq⟩
    linarith

/-- Lower bound on `nsupX (elemAbelianClass p) ⊥` deduced from Laffey's theorem: every `k` with
`k ≤ corIIIBound p n e` satisfies `p ^ k ≤ nsupX (elemAbelianClass p) ⊥`. -/
theorem laffey_nsupX_elemAbelian_ge {p : ℕ} [hp : Fact p.Prime] {G : Type u} [Group G] [Finite G]
    {n e k : ℕ} (hn : 1 ≤ n) (hcard : Nat.card G = p ^ n) (hexp : Monoid.exponent G = p ^ e)
    (hk : (k : ℝ) ≤ corIIIBound p n e) :
    p ^ k ≤ nsupX (elemAbelianClass p) (⊥ : Subgroup G) := by
  have hG : IsPGroup p G := IsPGroup.of_card hcard
  have hbotX : IsXSubgroup (elemAbelianClass p) (⊥ : Subgroup G) :=
    (isXSubgroup_elemAbelianClass_iff p ⊥).mpr (Subgroup.isElemAbelian_bot p G)
  have hbotN : (⊥ : Subgroup G).Normal := inferInstance
  obtain ⟨A, -, hAmax, hAcard_nsup⟩ :=
    exists_maximalNormal_card_eq_nsupX (elemAbelianClass p) hbotN hbotX
  obtain ⟨r, hr⟩ := IsPGroup.iff_card.mp (hG.to_subgroup A)
  have hmax : Maximal (fun H : Subgroup G ↦ H.Normal ∧ H.IsElemAbelian p) A :=
    isMaximalNormalXSubgroup_elemAbelian_iff.mp hAmax
  have hr_bound : corIIIBound p n e ≤ r :=
    laffey_elemAbelian_rank_lower_bound hn hcard hexp hmax hr
  have hkr : k ≤ r := by
    exact_mod_cast hk.trans hr_bound
  rw [← hAcard_nsup, hr]
  exact Nat.pow_le_pow_right hp.out.pos hkr

/-! ### Condition (A) for Elementary Abelian Subgroups at Odd Primes -/

/-- For every odd prime `p > 2`, every finite `p`-group satisfies `CondA` for the class of
elementary abelian `p`-subgroups, by Berkovich's theorem. -/
theorem condA_elemAbelianClass_of_two_lt {p : ℕ} [Fact p.Prime] (hp : 2 < p)
    {G : Type u} [Group G] [Finite G] (hG : IsPGroup p G) :
    CondA (elemAbelianClass p) p G := by
  rw [condA_iff]
  intro H _ ha0
  obtain ⟨B, hHB, hBX, _⟩ := (aCount_ne_zero_iff (elemAbelianClass p) p H).mp ha0
  rw [elemAbelianClass_eq_abelianExpDvdClass, isXSubgroup_abelianExpDvdClass_iff] at hBX
  have : IsMulCommutative ↥B := hBX.1
  have hBexp : Monoid.exponent ↥B ∣ p ^ 1 := by simpa [pow_one] using hBX.2
  have hmod := IsPGroup.card_abelian_index_prime_exponent_dvd_modEq_one hG (k := 1)
    (by simpa [pow_one] using hp) hHB hBexp
  have hset :
      {K : Subgroup G | H < K ∧ IsXSubgroup (elemAbelianClass p) K ∧
        Nat.card ↥K = p * Nat.card ↥H} =
      {T : Subgroup G | IsMulCommutative ↥T ∧ H < T ∧
        Nat.card ↥T = p * Nat.card ↥H ∧ Monoid.exponent ↥T ∣ p ^ 1} := by
    ext T
    simp only [Set.mem_ofPred_eq, elemAbelianClass_eq_abelianExpDvdClass,
      isXSubgroup_abelianExpDvdClass_iff, pow_one]
    tauto
  rw [aCount_def, hset]
  exact hmod

/-! ### Corollary III and Its Unnumbered Odd-Prime Consequence -/

/-- For every prime `p` (including `p = 2`), a nontrivial finite `p`-group `G` of order `p ^ n` and
exponent `p ^ e` contains a normal elementary abelian subgroup of order `p ^ k` for every `k`
satisfying `k ≤ corIIIBound p n e`. -/
theorem corollary_III_exists_normal {p : ℕ} [hp : Fact p.Prime] {G : Type u} [Group G] [Finite G]
    {n e k : ℕ} (hn : 1 ≤ n) (hcard : Nat.card G = p ^ n) (hexp : Monoid.exponent G = p ^ e)
    (hk : (k : ℝ) ≤ corIIIBound p n e) :
    ∃ N : Subgroup G, N.Normal ∧ N.IsElemAbelian p ∧ Nat.card ↥N = p ^ k := by
  have hG : IsPGroup p G := IsPGroup.of_card hcard
  have hbotX : IsXSubgroup (elemAbelianClass p) (⊥ : Subgroup G) :=
    (isXSubgroup_elemAbelianClass_iff p ⊥).mpr (Subgroup.isElemAbelian_bot p G)
  have hbotN : (⊥ : Subgroup G).Normal := inferInstance
  obtain ⟨A, -, hAmax, _⟩ :=
    exists_maximalNormal_card_eq_nsupX (elemAbelianClass p) hbotN hbotX
  obtain ⟨r, hr⟩ := IsPGroup.iff_card.mp (hG.to_subgroup A)
  have hmax : Maximal (fun H : Subgroup G ↦ H.Normal ∧ H.IsElemAbelian p) A :=
    isMaximalNormalXSubgroup_elemAbelian_iff.mp hAmax
  have hr_bound : corIIIBound p n e ≤ r :=
    laffey_elemAbelian_rank_lower_bound hn hcard hexp hmax hr
  have hkr : k ≤ r := by
    exact_mod_cast hk.trans hr_bound
  have : A.Normal := hmax.prop.1
  have hbotCard : Nat.card (⊥ : Subgroup G) = p ^ 0 := by
    rw [Subgroup.card_bot, pow_zero]
  obtain ⟨N, hNnorm, -, hNA, hNcard⟩ :=
    IsPGroup.exists_normal_between_card_eq_pow hG (bot_le (a := A)) hbotCard hr (Nat.zero_le k) hkr
  exact ⟨N, hNnorm, hmax.prop.2.mono hNA, hNcard⟩

/-- **Corollary III** (odd prime case): for an odd prime `p > 2` and a nontrivial finite `p`-group
`G` of order `p ^ n` and exponent `p ^ e`, for every `1 ≤ k ≤ corIIIBound p n e`, the number of
elementary abelian subgroups of `G` of order `p ^ k` is congruent to `1` modulo `p`, and in
particular `G` possesses a normal elementary abelian subgroup of order `p ^ k`. -/
theorem corollary_III_odd {p : ℕ} [Fact p.Prime] (hp : 2 < p) {G : Type u} [Group G]
    [Finite G] {n e k : ℕ} (hn : 1 ≤ n) (hcard : Nat.card G = p ^ n)
    (hexp : Monoid.exponent G = p ^ e) (hk1 : 1 ≤ k) (hk : (k : ℝ) ≤ corIIIBound p n e) :
    Nat.card {K : Subgroup G | K.IsElemAbelian p ∧ Nat.card ↥K = p ^ k} ≡ 1 [MOD p] ∧
      ∃ N : Subgroup G, N.Normal ∧ N.IsElemAbelian p ∧ Nat.card ↥N = p ^ k := by
  have hG : IsPGroup p G := IsPGroup.of_card hcard
  have hB2 : CondB2 (elemAbelianClass p) p G :=
    (theorem_II_forward hG (elemAbelianClass p) (condA_elemAbelianClass_of_two_lt hp hG)).2
  have hbotX : IsXSubgroup (elemAbelianClass p) (⊥ : Subgroup G) :=
    (isXSubgroup_elemAbelianClass_iff p ⊥).mpr (Subgroup.isElemAbelian_bot p G)
  have hbot_le : Nat.card (⊥ : Subgroup G) ≤ p ^ k := by
    rw [Subgroup.card_bot]
    exact le_trans (by omega : 1 ≤ p)
      (by simpa [pow_one] using Nat.pow_le_pow_right (by omega) hk1)
  have hle_nsup : p ^ k ≤ nsupX (elemAbelianClass p) (⊥ : Subgroup G) :=
    laffey_nsupX_elemAbelian_ge hn hcard hexp hk
  have hc : cCount (elemAbelianClass p) p k (⊥ : Subgroup G) ≡ 1 [MOD p] :=
    (condB2_iff (elemAbelianClass p) p G).mp hB2 ⊥ inferInstance hbotX k hbot_le hle_nsup
  have hset :
      {K : Subgroup G | (⊥ : Subgroup G) ≤ K ∧ IsXSubgroup (elemAbelianClass p) K ∧
        Nat.card ↥K = p ^ k} =
      {K : Subgroup G | K.IsElemAbelian p ∧ Nat.card ↥K = p ^ k} := by
    ext K
    simp only [Set.mem_ofPred_eq, bot_le, true_and, isXSubgroup_elemAbelianClass_iff]
  rw [cCount_def, hset] at hc
  exact ⟨hc, corollary_III_exists_normal hn hcard hexp hk⟩

/-- The `p = 2, k = 1` subgroup congruence in Corollary III: in any nontrivial finite `2`-group,
the number of elementary abelian subgroups of order `2` is odd. -/
theorem corollary_III_two_k_one {G : Type u} [Group G] [Finite G]
    {n : ℕ} (hn : 1 ≤ n) (hcard : Nat.card G = 2 ^ n) :
    Nat.card {K : Subgroup G | K.IsElemAbelian 2 ∧ Nat.card ↥K = 2 ^ 1} ≡ 1 [MOD 2] := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hG : IsPGroup 2 G := IsPGroup.of_card hcard
  have h2le : 2 ^ 1 ≤ Nat.card G := by
    rw [hcard]
    exact Nat.pow_le_pow_right (by omega) hn
  have hmod := IsPGroup.card_subgroups_card_eq_pow_modEq_one hG h2le
  have hset :
      {K : Subgroup G | K.IsElemAbelian 2 ∧ Nat.card ↥K = 2 ^ 1} =
      {K : Subgroup G | Nat.card ↥K = 2 ^ 1} := by
    ext K
    simp only [Set.mem_ofPred_eq, and_iff_right_iff_imp]
    intro hKcard
    have hKcard2 : Nat.card ↥K = 2 := by simpa using hKcard
    have hcyc : IsCyclic ↥K := isCyclic_of_prime_card hKcard2
    have hcomm : IsMulCommutative ↥K := ⟨⟨fun a b ↦ by
      obtain ⟨g, hg⟩ := hcyc
      obtain ⟨i, rfl⟩ := hg a
      obtain ⟨j, rfl⟩ := hg b
      rw [← zpow_add, add_comm, zpow_add]⟩⟩
    refine ⟨hcomm, fun x hx ↦ ?_⟩
    have : Fintype ↥K := Fintype.ofFinite ↥K
    have hpow : (⟨x, hx⟩ : ↥K) ^ Fintype.card ↥K = 1 := pow_card_eq_one
    rw [← Nat.card_eq_fintype_card, hKcard2] at hpow
    simpa using congrArg Subtype.val hpow
  rwa [hset]

/-- Unnumbered odd-prime corollary following Corollary III: a finite `p`-group of odd order `p ^ n`
and exponent `p ^ e` with `e ≤ n / m - (m - 1) / 2` possesses a normal elementary abelian subgroup
of order `p ^ k` for every `k ≤ m`. -/
theorem odd_order_elemAbelian_normal_of_exponent_le {p : ℕ} [Fact p.Prime] (hp : 2 < p)
    {G : Type u} [Group G] [Finite G] {n e m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hcard : Nat.card G = p ^ n) (hexp : Monoid.exponent G = p ^ e)
    (he : (e : ℝ) ≤ (n : ℝ) / m - ((m : ℝ) - 1) / 2) :
    ∀ k ≤ m, ∃ N : Subgroup G, N.Normal ∧ N.IsElemAbelian p ∧ Nat.card ↥N = p ^ k := by
  have hne2 : p ≠ 2 := by omega
  have he1 : 1 ≤ e := one_le_exponent_of_one_le_card hn hcard hexp
  have heR : (1 : ℝ) ≤ (e : ℝ) := by exact_mod_cast he1
  have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hmul : (e : ℝ) * (m : ℝ) ≤ (n : ℝ) - ((m : ℝ) - 1) / 2 * (m : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_right he hm_pos.le
    have hdiv : ((n : ℝ) / (m : ℝ) - ((m : ℝ) - 1) / 2) * (m : ℝ) =
        (n : ℝ) - ((m : ℝ) - 1) / 2 * (m : ℝ) := by
      rw [sub_mul, div_mul_cancel₀ _ hm_pos.ne']
    linarith
  have hm_bound : (m : ℝ) ≤ corIIIBound p n e := by
    rw [corIIIBound_of_ne_two hne2]
    set y : ℝ := corIIIShift p e
    have hy : y = (2 * (e : ℝ) - 1) / 2 := corIIIShift_of_ne_two hne2 e
    have hsq : ((m : ℝ) + y) ^ 2 ≤ y ^ 2 + 2 * (n : ℝ) := by
      rw [hy]
      nlinarith
    have hsqrt : (m : ℝ) + y ≤ Real.sqrt (y ^ 2 + 2 * (n : ℝ)) :=
      Real.le_sqrt_of_sq_le hsq
    linarith
  intro k hkm
  have hk_le : (k : ℝ) ≤ corIIIBound p n e :=
    (Nat.cast_le.mpr hkm).trans hm_bound
  exact corollary_III_exists_normal hn hcard hexp hk_le

end Papers.arxiv_2201_07504
