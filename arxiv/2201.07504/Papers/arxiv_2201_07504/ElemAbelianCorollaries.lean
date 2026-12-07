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

public import PaperLib.GroupTheory.PGroup.AgemoOhm
public import PaperLib.GroupTheory.PGroup.ElemAbelian
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.GroupTheory.Exponent
public import Mathlib.GroupTheory.PGroup
public import Mathlib.SetTheory.Cardinal.NatCard
public import Papers.arxiv_2201_07504.Defs
import PaperLib.GroupTheory.Order.CyclicSubgroups
import PaperLib.GroupTheory.PGroup.CentralOmega
import PaperLib.GroupTheory.PGroup.CyclicCongruenceTwo
import PaperLib.GroupTheory.PGroup.MaximalClassTwo
import PaperLib.GroupTheory.PGroup.NormalAbelian
import PaperLib.GroupTheory.PGroup.NormalAbelianExponent
import PaperLib.GroupTheory.PGroup.SubgroupCongruence
import Papers.arxiv_2201_07504.MainTheorems
import Papers.arxiv_2201_07504.ElemAbelianTwoParity
import Papers.arxiv_2201_07504.ElemAbelianTwoEquality
import Papers.arxiv_2201_07504.ElemAbelianTwoOrderEight
import Papers.arxiv_2201_07504.ElemAbelianTwoOrderSixteen
import Papers.arxiv_2201_07504.ElemAbelianTwoGeneral
import Mathlib.Data.Nat.Totient
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Elementary Abelian Subgroup Corollaries

This module formalizes the applications of Theorem II and Laffey's bound to elementary abelian
subgroups of finite `p`-groups:

- The shift parameter `corIIIShift` and rank lower bound `corIIIBound` deduced from Laffey (1980),
  Theorem 1 (`laffey_elemAbelian_rank_lower_bound`, `laffey_nsupX_elemAbelian_ge`), with the
  necessary nontriviality guard `1 ≤ n` (at `n = 0, e = 0`, `y < 0` yields `corIIIBound p 0 0 > 0`).
- Verification of `CondA` for `elemAbelianClass p` when `p > 2` via Berkovich's theorem
  (`condA_elemAbelianClass_of_two_lt`).
- **Corollary III** for all primes `p` (`corollary_III`), combining the odd-prime case `p > 2`
  (`corollary_III_odd`) and the complete general `p = 2` case for all `k ≥ 1` and `e ≥ 0`
  (`corollary_III_two`), plus normal elementary abelian subgroup existence for all primes
  (`corollary_III_exists_normal`) and the preserved `p = 2` regime/special-case theorems
  (`corollary_III_two_k_one`, `corollary_III_two_k_two`, `corollary_III_two_k_three`,
  `corollary_III_two_k_four`, `corollary_III_two_of_exponent_le_one`,
  `corollary_III_two_of_central_ohm_one_le`, `corollary_III_two_of_high_bound`,
  `corollary_III_two_of_high_bound_eight`, and `corollary_III_two_of_nsup_eq`).
- The unnumbered odd-prime corollary deriving normal elementary abelian subgroups of order `p ^ k`
  for all `k ≤ m` from the exponent bound `e ≤ n / m - (m - 1) / 2`
  (`odd_order_elemAbelian_normal_of_exponent_le`, with guards `1 ≤ n` and `1 ≤ m`).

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

private lemma one_le_of_one_le_corIIIBound_two {n e : ℕ} (h : (1 : ℝ) ≤ corIIIBound 2 n e) :
    1 ≤ n := by
  by_contra hn0
  have hnr : n = 0 := by omega
  rw [hnr, corIIIBound_two, corIIIShift_two] at h
  rcases Nat.eq_zero_or_pos e with rfl | he0
  · have harg :
        ((2 * ((0 : ℕ) : ℝ) - 1) / 6) ^ 2 + 2 * ((0 : ℕ) : ℝ) / 3 = (1 / 6 : ℝ) ^ 2 := by
      norm_num
    rw [harg, Real.sqrt_sq (by norm_num)] at h
    norm_num at h
  · have he1 : (1 : ℝ) ≤ (e : ℝ) := by exact_mod_cast he0
    have hy0 : 0 ≤ (2 * (e : ℝ) - 1) / 6 := by linarith
    have harg :
        ((2 * (e : ℝ) - 1) / 6) ^ 2 + 2 * ((0 : ℕ) : ℝ) / 3 =
          ((2 * (e : ℝ) - 1) / 6) ^ 2 := by
      ring
    rw [harg, Real.sqrt_sq hy0] at h
    linarith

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
Theorem 1. Guarded by `hn : 1 ≤ n` (at `n = 0, e = 0`, `corIIIBound p 0 0 > 0 = r`). -/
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
`k ≤ corIIIBound p n e` satisfies `p ^ k ≤ nsupX (elemAbelianClass p) ⊥`. Guarded by
`hn : 1 ≤ n` (at `n = 0, e = 0`, `corIIIBound p 0 0 > 0` while `nsupX ... ⊥ = 1`). -/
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
satisfying `k ≤ corIIIBound p n e`. Guarded by `hn : 1 ≤ n` (excluding `|G| = 1`, where
`corIIIBound p 0 0 > 0` allows `k = 1`). -/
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
particular `G` possesses a normal elementary abelian subgroup of order `p ^ k`. Guarded by
`hn : 1 ≤ n` (excluding `|G| = 1`, where `corIIIBound p 0 0 = 1` admits `k = 1` while `|G| = 1` has
no subgroup of order `p`). -/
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

private lemma nat_bound_of_le_corIIIBound_two {n e k : ℕ} (hk1 : 1 ≤ k)
    (hk : (k : ℝ) ≤ corIIIBound 2 n e) :
    k * (3 * k - 1) + 2 * e * k ≤ 2 * n ∧ 1 ≤ n := by
  have hn1 : 1 ≤ n :=
    one_le_of_one_le_corIIIBound_two ((by exact_mod_cast hk1 : (1 : ℝ) ≤ (k : ℝ)).trans hk)
  rw [corIIIBound_two] at hk
  set y : ℝ := corIIIShift 2 e
  have hy : y = (2 * (e : ℝ) - 1) / 6 := corIIIShift_two e
  have hky : 0 ≤ (k : ℝ) + y := by
    have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    have heR : (0 : ℝ) ≤ (e : ℝ) := Nat.cast_nonneg e
    rw [hy]
    linarith
  have hle_sqrt : (k : ℝ) + y ≤ Real.sqrt (y ^ 2 + 2 * (n : ℝ) / 3) := by linarith
  have h1 := pow_le_pow_left₀ hky hle_sqrt 2
  have harg : 0 ≤ y ^ 2 + 2 * (n : ℝ) / 3 := by positivity
  rw [Real.sq_sqrt harg] at h1
  have hR : (k : ℝ) * (3 * (k : ℝ) - 1) + 2 * (e : ℝ) * (k : ℝ) ≤ 2 * (n : ℝ) := by
    rw [hy] at h1
    linarith
  have hcast : ((k * (3 * k - 1) + 2 * e * k : ℕ) : ℝ) ≤ ((2 * n : ℕ) : ℝ) := by
    rw [Nat.cast_add, cast_mul_three_sub_one]
    simp only [Nat.cast_mul, Nat.cast_ofNat]
    exact hR
  exact ⟨by exact_mod_cast hcast, hn1⟩

/-- **Corollary III** (`p = 2` case): for every finite `2`-group `G` of order `2 ^ n` and exponent
`2 ^ e`, for every `1 ≤ k ≤ corIIIBound 2 n e`, the number of elementary abelian subgroups of `G`
of order `2 ^ k` is odd (`≡ 1 [MOD 2]`), and in particular `G` possesses a normal elementary abelian
subgroup of order `2 ^ k`. -/
theorem corollary_III_two {G : Type u} [Group G] [Finite G]
    {n e k : ℕ} (hcard : Nat.card G = 2 ^ n) (hexp : Monoid.exponent G = 2 ^ e)
    (hk1 : 1 ≤ k) (hk : (k : ℝ) ≤ corIIIBound 2 n e) :
    Nat.card {K : Subgroup G | K.IsElemAbelian 2 ∧ Nat.card ↥K = 2 ^ k} ≡ 1 [MOD 2] ∧
      ∃ N : Subgroup G, N.Normal ∧ N.IsElemAbelian 2 ∧ Nat.card ↥N = 2 ^ k := by
  have ⟨hle, hn1⟩ := nat_bound_of_le_corIIIBound_two hk1 hk
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hG : IsPGroup 2 G := IsPGroup.of_card hcard
  exact ⟨elemAbelian_two_card_modEq_one_of_bound hG hcard hexp hk1 hle,
    corollary_III_exists_normal hn1 hcard hexp hk⟩

/-- **Corollary III** (all primes `p`, including `p = 2`): for every prime `p` and nontrivial
finite `p`-group `G` of order `p ^ n` and exponent `p ^ e`, for every `1 ≤ k ≤ corIIIBound p n e`,
the number of elementary abelian subgroups of `G` of order `p ^ k` is congruent to `1` modulo
`p`, and in particular `G` possesses a normal elementary abelian subgroup of order `p ^ k`.
Guarded by `hn : 1 ≤ n` (excluding `|G| = 1`, where `corIIIBound p 0 0 = 1` for `p > 2` admits
`k = 1` while `|G| = 1` has no subgroup of order `p`). -/
theorem corollary_III {p : ℕ} [hp : Fact p.Prime] {G : Type u} [Group G] [Finite G]
    {n e k : ℕ} (hn : 1 ≤ n) (hcard : Nat.card G = p ^ n) (hexp : Monoid.exponent G = p ^ e)
    (hk1 : 1 ≤ k) (hk : (k : ℝ) ≤ corIIIBound p n e) :
    Nat.card {K : Subgroup G | K.IsElemAbelian p ∧ Nat.card ↥K = p ^ k} ≡ 1 [MOD p] ∧
      ∃ N : Subgroup G, N.Normal ∧ N.IsElemAbelian p ∧ Nat.card ↥N = p ^ k := by
  rcases hp.out.two_le.eq_or_lt with rfl | hp2
  · exact corollary_III_two hcard hexp hk1 hk
  · exact corollary_III_odd hp2 hn hcard hexp hk1 hk

/-- The `p = 2, k = 1` subgroup congruence in Corollary III: in any nontrivial finite `2`-group,
the number of elementary abelian subgroups of order `2` is odd. Guarded by `hn : 1 ≤ n` (excluding
the trivial group `|G| = 1`, which has `0` subgroups of order `2`). -/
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

private lemma one_le_card_exp_of_two_le_corIIIBound_two {n e : ℕ}
    (hk : (2 : ℝ) ≤ corIIIBound 2 n e) : 2 * e + 5 ≤ n ∧ 1 ≤ n := by
  have hn1 : 1 ≤ n := by
    by_contra hn0
    have hnr : n = 0 := by omega
    rw [hnr, corIIIBound_two, corIIIShift_two] at hk
    rcases Nat.eq_zero_or_pos e with rfl | he
    · have harg :
          ((2 * ((0 : ℕ) : ℝ) - 1) / 6) ^ 2 + 2 * ((0 : ℕ) : ℝ) / 3 = (1 / 6 : ℝ) ^ 2 := by
        norm_num
      rw [harg, Real.sqrt_sq (by norm_num)] at hk
      norm_num at hk
    · have he1 : (1 : ℝ) ≤ (e : ℝ) := by exact_mod_cast he
      have hy0 : 0 ≤ (2 * (e : ℝ) - 1) / 6 := by linarith
      have harg :
          ((2 * (e : ℝ) - 1) / 6) ^ 2 + 2 * ((0 : ℕ) : ℝ) / 3 =
            ((2 * (e : ℝ) - 1) / 6) ^ 2 := by
        ring
      rw [harg, Real.sqrt_sq hy0] at hk
      linarith
  have hle : 2 * e + 5 ≤ n := by
    rw [corIIIBound_two] at hk
    set y : ℝ := corIIIShift 2 e
    have hy : y = (2 * (e : ℝ) - 1) / 6 := corIIIShift_two e
    have h2y : 0 ≤ (2 : ℝ) + y := by
      rw [hy]
      linarith [Nat.cast_nonneg (α := ℝ) e]
    have hle_sqrt : (2 : ℝ) + y ≤ Real.sqrt (y ^ 2 + 2 * (n : ℝ) / 3) := by linarith
    have h1 := pow_le_pow_left₀ h2y hle_sqrt 2
    have harg : 0 ≤ y ^ 2 + 2 * (n : ℝ) / 3 := by positivity
    rw [Real.sq_sqrt harg] at h1
    have hR : 2 * (e : ℝ) + 5 ≤ (n : ℝ) := by
      rw [hy] at h1
      linarith
    exact_mod_cast hR
  exact ⟨hle, hn1⟩

private lemma not_isCyclic_and_not_isMaximalClass_of_two_mul_add_five_le
    {G : Type u} [Group G] {n e : ℕ}
    (hcard : Nat.card G = 2 ^ n) (hexp : Monoid.exponent G = 2 ^ e) (hle : 2 * e + 5 ≤ n) :
    ¬ IsCyclic G ∧ ¬ IsMaximalClassPGroup 2 G := by
  refine ⟨fun hcyc ↦ ?_, fun hmc ↦ ?_⟩
  · obtain ⟨g, hg⟩ := hcyc.exists_generator
    have hord : orderOf g = Nat.card G := orderOf_eq_card_of_forall_mem_zpowers hg
    have hdvd : orderOf g ∣ Monoid.exponent G :=
      orderOf_dvd_of_pow_eq_one (Monoid.pow_exponent_eq_one g)
    rw [hord, hcard, hexp, Nat.pow_dvd_pow_iff_le_right (by omega)] at hdvd
    omega
  · obtain ⟨A, hAcyc, hAidx⟩ := IsMaximalClassPGroup.exists_isCyclic_index_eq_two hmc
    have hmul : A.index * Nat.card ↥A = Nat.card G := Subgroup.index_mul_card A
    rw [hAidx, hcard] at hmul
    have hAcard : Nat.card ↥A = 2 ^ (n - 1) := by
      have hn1 : 1 ≤ n := by omega
      have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hn1, pow_succ']
      omega
    obtain ⟨a, ha⟩ := hAcyc.exists_generator
    have hordA : orderOf a = Nat.card ↥A := orderOf_eq_card_of_forall_mem_zpowers ha
    have hordG : orderOf (a : G) = 2 ^ (n - 1) := by
      rw [Subgroup.orderOf_coe, hordA, hAcard]
    have hdvd : orderOf (a : G) ∣ Monoid.exponent G :=
      orderOf_dvd_of_pow_eq_one (Monoid.pow_exponent_eq_one (a : G))
    rw [hordG, hexp, Nat.pow_dvd_pow_iff_le_right (by omega)] at hdvd
    omega

private lemma natCard_cyclicSubgroupsOfOrder_two_mod_four {G : Type u} [Group G] [Finite G]
    {n : ℕ} (hn2 : 2 ≤ n) (hcard : Nat.card G = 2 ^ n)
    (hnc : ¬ IsCyclic G) (hnmc : ¬ IsMaximalClassPGroup 2 G) :
    Nat.card (Group.cyclicSubgroupsOfOrder 2 G) % 4 = 3 := by
  have hG : IsPGroup 2 G := IsPGroup.of_card hcard
  have heven4 : 2 ∣ Nat.card (Group.cyclicSubgroupsOfOrder (2 ^ 2) G) :=
    IsPGroup.even_natCard_cyclicSubgroupsOfOrder_two_pow hG hnc hnmc (k := 2) le_rfl
  have hsum := Group.natCard_eq_sum_divisors_totient_mul_cyclicSubgroupsOfOrder (G := G)
  rw [hcard, Nat.divisors_prime_pow Nat.prime_two, Finset.sum_map] at hsum
  dsimp only [Function.Embedding.coeFn_mk] at hsum
  have hrange : Finset.range (n + 1) =
      insert 0 (insert 1 (insert 2 ((Finset.range (n + 1)).filter (fun i ↦ 3 ≤ i)))) := by
    ext i
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_filter]
    omega
  rw [hrange] at hsum
  have h0_not :
      (0 : ℕ) ∉ insert 1 (insert 2 ((Finset.range (n + 1)).filter (fun i ↦ 3 ≤ i))) := by simp
  have h1_not : (1 : ℕ) ∉ insert 2 ((Finset.range (n + 1)).filter (fun i ↦ 3 ≤ i)) := by simp
  have h2_not : (2 : ℕ) ∉ (Finset.range (n + 1)).filter (fun i ↦ 3 ≤ i) := by simp
  rw [Finset.sum_insert h0_not, Finset.sum_insert h1_not, Finset.sum_insert h2_not] at hsum
  have h0term : (2 ^ 0).totient * Nat.card (Group.cyclicSubgroupsOfOrder (2 ^ 0) G) = 1 := by
    simp
  have h1term : (2 ^ 1).totient * Nat.card (Group.cyclicSubgroupsOfOrder (2 ^ 1) G) =
      Nat.card (Group.cyclicSubgroupsOfOrder 2 G) := by
    simp
  have h2term : 4 ∣ (2 ^ 2).totient * Nat.card (Group.cyclicSubgroupsOfOrder (2 ^ 2) G) := by
    have htot : (2 ^ 2).totient = 2 := by decide
    rw [htot]
    obtain ⟨m, hm⟩ := heven4
    exact ⟨m, by omega⟩
  have htail : 4 ∣ ∑ i ∈ (Finset.range (n + 1)).filter (fun i ↦ 3 ≤ i),
      (2 ^ i).totient * Nat.card (Group.cyclicSubgroupsOfOrder (2 ^ i) G) := by
    refine Finset.dvd_sum fun i hi ↦ ?_
    have hi3 : 3 ≤ i := (Finset.mem_filter.mp hi).2
    have htot : (2 ^ i).totient = 2 ^ (i - 1) := by
      rw [Nat.totient_prime_pow Nat.prime_two (by omega)]
      simp
    have h4tot : 4 ∣ (2 ^ i).totient := by
      rw [htot]
      have hpow : 2 ^ 2 ∣ 2 ^ (i - 1) := Nat.pow_dvd_pow 2 (by omega)
      simpa using hpow
    exact dvd_mul_of_dvd_left h4tot _
  have h4lhs : 4 ∣ 2 ^ n := by
    have hpow : 2 ^ 2 ∣ 2 ^ n := Nat.pow_dvd_pow 2 hn2
    simpa using hpow
  rw [h0term, h1term] at hsum
  obtain ⟨a, ha⟩ := h4lhs
  obtain ⟨b, hb⟩ := h2term
  obtain ⟨c, hc⟩ := htail
  omega

private lemma orderOf_eq_two_of_sq_eq_one {G : Type u} [Group G] {x : G}
    (hx1 : x ≠ 1) (hxsq : x ^ 2 = 1) : orderOf x = 2 := by
  have hdvd : orderOf x ∣ 2 := orderOf_dvd_of_pow_eq_one hxsq
  have hne1 : orderOf x ≠ 1 := mt orderOf_eq_one_iff.mp hx1
  have hle2 : orderOf x ≤ 2 := Nat.le_of_dvd (by omega) hdvd
  have hpos : 0 < orderOf x := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hdvd
  omega

private lemma exists_mem_ne_one_of_one_lt_card {G : Type u} [Group G]
    (H : Subgroup G) (hH : 1 < Nat.card ↥H) : ∃ x ∈ H, x ≠ (1 : G) := by
  by_contra h
  push Not at h
  have hbot : H = ⊥ := eq_bot_iff.mpr fun x hx ↦ Subgroup.mem_bot.mpr (h x hx)
  rw [hbot, Subgroup.card_bot] at hH
  omega

private lemma zpow_eq_one_or_self_of_sq_eq_one {G : Type u} [Group G] {z : G}
    (hzsq : z ^ 2 = 1) (k : ℤ) : z ^ k = 1 ∨ z ^ k = z := by
  have h2 : z ^ (2 : ℤ) = 1 := by simpa using hzsq
  have hdiv : 2 * (k / 2) + k % 2 = k := by omega
  have hzpow : z ^ k = z ^ (k % 2) := by
    conv_lhs => rw [← hdiv]
    rw [zpow_add, zpow_mul, h2, one_zpow, one_mul]
  rw [hzpow]
  rcases Int.emod_two_eq_zero_or_one k with h0 | h1
  · left; rw [h0, zpow_zero]
  · right; rw [h1, zpow_one]

private lemma mem_zpowers_iff_eq_one_or_self {G : Type u} [Group G] {z x : G}
    (hzsq : z ^ 2 = 1) : x ∈ Subgroup.zpowers z ↔ x = 1 ∨ x = z := by
  constructor
  · intro hx
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
    exact zpow_eq_one_or_self_of_sq_eq_one hzsq k
  · rintro (hx | hx) <;> rw [hx]
    · exact Subgroup.one_mem _
    · exact Subgroup.mem_zpowers z

private lemma inf_zpowers_eq_bot_of_not_mem {G : Type u} [Group G] {z : G} (hzsq : z ^ 2 = 1)
    {K : Subgroup G} (hzK : z ∉ K) : K ⊓ Subgroup.zpowers z = ⊥ := by
  rw [eq_bot_iff]
  intro x ⟨hxK, hxZ⟩
  rcases (mem_zpowers_iff_eq_one_or_self hzsq).mp hxZ with rfl | rfl
  · exact Subgroup.mem_bot.mpr rfl
  · exact absurd hxK hzK

private lemma mem_center_of_mem_zpowers {G : Type u} [Group G] {z x : G}
    (hzZ : z ∈ Subgroup.center G) (hx : x ∈ Subgroup.zpowers z) : x ∈ Subgroup.center G := by
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
  exact Subgroup.zpow_mem (Subgroup.center G) hzZ k

private lemma mem_sup_zpowers_iff {G : Type u} [Group G] {z : G}
    (hzZ : z ∈ Subgroup.center G) (hzsq : z ^ 2 = 1) (K : Subgroup G) (x : G) :
    x ∈ K ⊔ Subgroup.zpowers z ↔ ∃ k ∈ K, x = k ∨ x = k * z := by
  let S : Subgroup G :=
    { carrier := {x | ∃ k ∈ K, x = k ∨ x = k * z}
      one_mem' := ⟨1, K.one_mem, Or.inl rfl⟩
      mul_mem' := by
        rintro a b ⟨k1, hk1, ha1 | ha1⟩ ⟨k2, hk2, hb1 | hb1⟩ <;> rw [ha1, hb1]
        · exact ⟨k1 * k2, K.mul_mem hk1 hk2, Or.inl rfl⟩
        · exact ⟨k1 * k2, K.mul_mem hk1 hk2, Or.inr (by group)⟩
        · refine ⟨k1 * k2, K.mul_mem hk1 hk2, Or.inr ?_⟩
          rw [mul_assoc, hzZ.comm k2, ← mul_assoc]
        · refine ⟨k1 * k2, K.mul_mem hk1 hk2, Or.inl ?_⟩
          calc (k1 * z) * (k2 * z) = k1 * (z * k2) * z := by group
            _ = k1 * (k2 * z) * z := by rw [hzZ.comm]
            _ = k1 * k2 * (z ^ 2) := by rw [sq]; group
            _ = k1 * k2 := by rw [hzsq, mul_one]
      inv_mem' := by
        rintro a ⟨k, hk, ha | ha⟩ <;> rw [ha]
        · exact ⟨k⁻¹, K.inv_mem hk, Or.inl rfl⟩
        · refine ⟨k⁻¹, K.inv_mem hk, Or.inr ?_⟩
          have hzinv : z⁻¹ = z := inv_eq_of_mul_eq_one_right (by simpa [sq] using hzsq)
          rw [mul_inv_rev, hzinv, hzZ.comm] }
  have hle1 : K ⊔ Subgroup.zpowers z ≤ S :=
    sup_le (fun k hk ↦ ⟨k, hk, Or.inl rfl⟩)
      (Subgroup.zpowers_le.mpr ⟨1, K.one_mem, Or.inr (one_mul z).symm⟩)
  have hle2 : S ≤ K ⊔ Subgroup.zpowers z := by
    rintro y ⟨k, hk, hy | hy⟩ <;> rw [hy]
    · exact (le_sup_left : K ≤ K ⊔ Subgroup.zpowers z) hk
    · exact Subgroup.mul_mem _ ((le_sup_left : K ≤ K ⊔ Subgroup.zpowers z) hk)
        ((le_sup_right : Subgroup.zpowers z ≤ K ⊔ Subgroup.zpowers z) (Subgroup.mem_zpowers z))
  exact ⟨fun hx ↦ hle1 hx, fun hx ↦ hle2 hx⟩

private lemma sup_zpowers_prop {G : Type u} [Group G] {z : G}
    (hzZ : z ∈ Subgroup.center G) (hzsq : z ^ 2 = 1) {K : Subgroup G}
    (hK : K.IsElemAbelian 2) (hzK : z ∉ K) :
    (K ⊔ Subgroup.zpowers z).IsElemAbelian 2 ∧
      Nat.card ↥(K ⊔ Subgroup.zpowers z) = 2 * Nat.card ↥K := by
  have hcomm : IsMulCommutative ↥(K ⊔ Subgroup.zpowers z) := by
    refine ⟨⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ Subtype.ext ?_⟩⟩
    simp only [Subgroup.coe_mul]
    obtain ⟨k1, hk1, h1⟩ := (mem_sup_zpowers_iff hzZ hzsq K x).mp hx
    obtain ⟨k2, hk2, h2⟩ := (mem_sup_zpowers_iff hzZ hzsq K y).mp hy
    have hk : k1 * k2 = k2 * k1 :=
      congrArg Subtype.val (hK.1.is_comm.comm ⟨k1, hk1⟩ ⟨k2, hk2⟩)
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1, h2]
    · exact hk
    · calc k1 * (k2 * z) = (k1 * k2) * z := by group
        _ = (k2 * k1) * z := by rw [hk]
        _ = k2 * (k1 * z) := by group
        _ = k2 * (z * k1) := by rw [hzZ.comm]
        _ = (k2 * z) * k1 := by group
    · calc (k1 * z) * k2 = k1 * (z * k2) := by group
        _ = k1 * (k2 * z) := by rw [hzZ.comm]
        _ = (k1 * k2) * z := by group
        _ = (k2 * k1) * z := by rw [hk]
        _ = k2 * (k1 * z) := by group
    · calc (k1 * z) * (k2 * z) = k1 * (z * k2) * z := by group
        _ = k1 * (k2 * z) * z := by rw [hzZ.comm]
        _ = (k1 * k2) * (z * z) := by group
        _ = (k2 * k1) * (z * z) := by rw [hk]
        _ = k2 * (k1 * z) * z := by group
        _ = k2 * (z * k1) * z := by rw [hzZ.comm]
        _ = (k2 * z) * (k1 * z) := by group
  have hsq : ∀ x ∈ K ⊔ Subgroup.zpowers z, x ^ 2 = 1 := by
    intro x hx
    obtain ⟨k, hk, hx1 | hx1⟩ := (mem_sup_zpowers_iff hzZ hzsq K x).mp hx <;> rw [hx1]
    · exact hK.2 k hk
    · calc (k * z) ^ 2 = k * z * (k * z) := sq _
        _ = k * (z * k) * z := by group
        _ = k * (k * z) * z := by rw [hzZ.comm]
        _ = k ^ 2 * z ^ 2 := by rw [sq k, sq z]; group
        _ = 1 := by rw [hK.2 k hk, hzsq, mul_one]
  let f : ↥K × Bool → ↥(K ⊔ Subgroup.zpowers z) := fun ⟨k, b⟩ ↦
    if b then ⟨k.1 * z, Subgroup.mul_mem _ ((le_sup_left : K ≤ _) k.2)
      ((le_sup_right : Subgroup.zpowers z ≤ _) (Subgroup.mem_zpowers z))⟩
    else ⟨k.1, (le_sup_left : K ≤ _) k.2⟩
  have hinj : Function.Injective f := by
    rintro ⟨k1, b1⟩ ⟨k2, b2⟩ hab
    have hval := congrArg Subtype.val hab
    cases b1 <;> cases b2 <;> dsimp [f] at hval
    · simp [Subtype.ext hval]
    · have hzmem : z ∈ K := by
        have : z = k2.1⁻¹ * k1.1 := by
          calc z = k2.1⁻¹ * (k2.1 * z) := by group
            _ = k2.1⁻¹ * k1.1 := by rw [← hval]
        rw [this]
        exact K.mul_mem (K.inv_mem k2.2) k1.2
      exact absurd hzmem hzK
    · have hzmem : z ∈ K := by
        have : z = k1.1⁻¹ * k2.1 := by
          calc z = k1.1⁻¹ * (k1.1 * z) := by group
            _ = k1.1⁻¹ * k2.1 := by rw [hval]
        rw [this]
        exact K.mul_mem (K.inv_mem k1.2) k2.2
      exact absurd hzmem hzK
    · have hkq : k1 = k2 := Subtype.ext (mul_right_cancel hval)
      simp [hkq]
  have hsurj : Function.Surjective f := by
    rintro ⟨x, hx⟩
    obtain ⟨k, hk, hx1 | hx1⟩ := (mem_sup_zpowers_iff hzZ hzsq K x).mp hx
    · exact ⟨(⟨k, hk⟩, false), Subtype.ext hx1.symm⟩
    · exact ⟨(⟨k, hk⟩, true), Subtype.ext hx1.symm⟩
  have hcard_eq : Nat.card ↥(K ⊔ Subgroup.zpowers z) = 2 * Nat.card ↥K := by
    rw [← Nat.card_congr (Equiv.ofBijective f ⟨hinj, hsurj⟩), Nat.card_prod]
    have hbool : Nat.card Bool = 2 := by rw [Nat.card_eq_fintype_card, Fintype.card_bool]
    rw [hbool, mul_comm]
  exact ⟨⟨hcomm, hsq⟩, hcard_eq⟩

private lemma natCard_elemAbelian_two_card_four_mem_center_mod_two
    {G : Type u} [Group G] [Finite G] {z : G}
    (hzZ : z ∈ Subgroup.center G) (hzord : orderOf z = 2)
    (hc1 : Nat.card (Group.cyclicSubgroupsOfOrder 2 G) % 4 = 3) :
    Nat.card {K : Subgroup G | K.IsElemAbelian 2 ∧ Nat.card ↥K = 4 ∧ z ∈ K} % 2 = 1 := by
  classical
  have hz1 : z ≠ 1 := fun h ↦ by rw [h, orderOf_one] at hzord; omega
  have hzsq : z ^ 2 = 1 := by rw [← hzord, pow_orderOf_eq_one]
  let Z0 : Subgroup G := Subgroup.zpowers z
  have hZ0_card : Nat.card ↥Z0 = 2 := by rw [Nat.card_zpowers, hzord]
  have hZ0_mem : Z0 ∈ Group.cyclicSubgroupsOfOrder 2 G := ⟨inferInstance, hZ0_card⟩
  let C2' := {H : Subgroup G | H ∈ Group.cyclicSubgroupsOfOrder 2 G ∧ H ≠ Z0}
  let E_in := {K : Subgroup G | K.IsElemAbelian 2 ∧ Nat.card ↥K = 4 ∧ z ∈ K}
  have hC2'_card : Nat.card C2' + 1 = Nat.card (Group.cyclicSubgroupsOfOrder 2 G) := by
    let toC : C2' ⊕ Unit → Group.cyclicSubgroupsOfOrder 2 G :=
      Sum.elim (fun H ↦ ⟨H.1, H.2.1⟩) (fun _ ↦ ⟨Z0, hZ0_mem⟩)
    have hinjC : Function.Injective toC := by
      rintro (⟨H1, h1⟩ | ⟨⟩) (⟨H2, h2⟩ | ⟨⟩) hab
      · exact congrArg Sum.inl (Subtype.ext
          (congrArg (fun x : Group.cyclicSubgroupsOfOrder 2 G ↦ x.1) hab))
      · exact absurd (congrArg (fun x : Group.cyclicSubgroupsOfOrder 2 G ↦ x.1) hab) h1.2
      · exact absurd (congrArg (fun x : Group.cyclicSubgroupsOfOrder 2 G ↦ x.1) hab).symm h2.2
      · rfl
    have hsurjC : Function.Surjective toC := by
      intro H
      by_cases h : H.1 = Z0
      · exact ⟨Sum.inr (), Subtype.ext h.symm⟩
      · exact ⟨Sum.inl ⟨H.1, H.2, h⟩, rfl⟩
    rw [← Nat.card_congr (Equiv.ofBijective toC ⟨hinjC, hsurjC⟩), Nat.card_sum]
    simp
  have hC2'_mod : Nat.card C2' % 4 = 2 := by omega
  have hsup_mem : ∀ H : C2', (H.1 ⊔ Z0) ∈ E_in := by
    intro ⟨H, ⟨hHcyc, hHcard⟩, hHne⟩
    have hzH : z ∉ H := fun hzmem ↦ by
      have hle : Z0 ≤ H := Subgroup.zpowers_le.mpr hzmem
      exact hHne (Subgroup.eq_of_le_of_card_ge hle (by rw [hHcard, hZ0_card])).symm
    have hHea : H.IsElemAbelian 2 := by
      have hHcomm : IsMulCommutative ↥H := ⟨⟨fun a b ↦ by
        obtain ⟨g, hg⟩ := hHcyc.exists_generator
        obtain ⟨i, rfl⟩ := hg a
        obtain ⟨j, rfl⟩ := hg b
        rw [← zpow_add, add_comm, zpow_add]⟩⟩
      refine ⟨hHcomm, fun x hx ↦ ?_⟩
      have : Fintype ↥H := Fintype.ofFinite ↥H
      have hp : (⟨x, hx⟩ : ↥H) ^ Fintype.card ↥H = 1 := pow_card_eq_one
      rw [← Nat.card_eq_fintype_card, hHcard] at hp
      simpa using congrArg Subtype.val hp
    have hprop := sup_zpowers_prop hzZ hzsq hHea hzH
    refine ⟨hprop.1, ?_, (le_sup_right : Z0 ≤ H ⊔ Z0) (Subgroup.mem_zpowers z)⟩
    rw [hprop.2, hHcard]
  let f : C2' → E_in := fun H ↦ ⟨H.1 ⊔ Z0, hsup_mem H⟩
  have hfiber : ∀ K : E_in, Nat.card {H : C2' // f H = K} = 2 := by
    intro ⟨K, ⟨hKcomm, hKsq⟩, hKcard, hzK⟩
    let S := {x : ↥K | x.1 ≠ 1 ∧ x.1 ≠ z}
    have hS_card : Nat.card S = 2 := by
      let toK : S ⊕ Bool → ↥K :=
        Sum.elim Subtype.val (fun b ↦ if b then 1 else ⟨z, hzK⟩)
      have hinjK : Function.Injective toK := by
        rintro (⟨x, hx⟩ | b1) (⟨y, hy⟩ | b2) hab
        · exact congrArg Sum.inl (Subtype.ext (Subtype.ext (congrArg Subtype.val hab)))
        · cases b2
          · exact absurd (congrArg Subtype.val hab) hx.2
          · exact absurd (congrArg Subtype.val hab) hx.1
        · cases b1
          · exact absurd (congrArg Subtype.val hab).symm hy.2
          · exact absurd (congrArg Subtype.val hab).symm hy.1
        · cases b1 <;> cases b2
          · rfl
          · exact absurd (congrArg Subtype.val hab) hz1
          · exact absurd (congrArg Subtype.val hab).symm hz1
          · rfl
      have hsurjK : Function.Surjective toK := by
        intro x
        by_cases h1 : x.1 = 1
        · exact ⟨Sum.inr true, Subtype.ext h1.symm⟩
        · by_cases h2 : x.1 = z
          · exact ⟨Sum.inr false, Subtype.ext h2.symm⟩
          · exact ⟨Sum.inl ⟨x, h1, h2⟩, rfl⟩
      have hsum := Nat.card_congr (Equiv.ofBijective toK ⟨hinjK, hsurjK⟩)
      have hbool : Nat.card Bool = 2 := by rw [Nat.card_eq_fintype_card, Fintype.card_bool]
      rw [Nat.card_sum, hbool, hKcard] at hsum
      omega
    let gS : S → {H : C2' // f H = ⟨K, ⟨hKcomm, hKsq⟩, hKcard, hzK⟩} := fun ⟨x, hx1, hxz⟩ ↦
      let H : Subgroup G := Subgroup.zpowers x.1
      have hxsq : x.1 ^ 2 = 1 := hKsq x.1 x.2
      have hordx : orderOf x.1 = 2 := orderOf_eq_two_of_sq_eq_one hx1 hxsq
      have hHcard : Nat.card ↥H = 2 := by rw [Nat.card_zpowers, hordx]
      have hHne : H ≠ Z0 := fun heq ↦ by
        have hmem : x.1 ∈ Z0 := by rw [← heq]; exact Subgroup.mem_zpowers x.1
        rcases (mem_zpowers_iff_eq_one_or_self hzsq).mp hmem with h0 | h1
        · exact hx1 h0
        · exact hxz h1
      have hsup : H ⊔ Z0 = K := by
        have hle : H ⊔ Z0 ≤ K := sup_le (Subgroup.zpowers_le.mpr x.2) (Subgroup.zpowers_le.mpr hzK)
        have hmem_in := hsup_mem ⟨H, ⟨inferInstance, hHcard⟩, hHne⟩
        exact Subgroup.eq_of_le_of_card_ge hle (by rw [hKcard, hmem_in.2.1])
      ⟨⟨H, ⟨inferInstance, hHcard⟩, hHne⟩, Subtype.ext hsup⟩
    have hinj : Function.Injective gS := by
      rintro ⟨x, hx1, hxz⟩ ⟨y, hy1, hyz⟩ hxy
      have hsub : Subgroup.zpowers x.1 = Subgroup.zpowers y.1 :=
        congrArg (fun t ↦ t.1.1) hxy
      have hxmem : x.1 ∈ Subgroup.zpowers y.1 := by
        rw [← hsub]
        exact Subgroup.mem_zpowers x.1
      rcases (mem_zpowers_iff_eq_one_or_self (hKsq y.1 y.2)).mp hxmem with h0 | h1
      · exact absurd h0 hx1
      · exact Subtype.ext (Subtype.ext h1)
    have hsurj : Function.Surjective gS := by
      rintro ⟨⟨H, ⟨_, hHcard⟩, hHne⟩, hf⟩
      obtain ⟨y, hyH, hy1⟩ := exists_mem_ne_one_of_one_lt_card H (by omega)
      have hHK : H ≤ K := by
        have hEq : H ⊔ Z0 = K := congrArg Subtype.val hf
        rw [← hEq]
        exact le_sup_left
      have hyz : y ≠ z := fun heq ↦ by
        have hle : Z0 ≤ H := Subgroup.zpowers_le.mpr (heq ▸ hyH)
        exact hHne (Subgroup.eq_of_le_of_card_ge hle (by rw [hHcard, hZ0_card])).symm
      have hordy : orderOf y = 2 := orderOf_eq_two_of_sq_eq_one hy1 (hKsq y (hHK hyH))
      have hEq : Subgroup.zpowers y = H :=
        Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hyH)
          (by rw [hHcard, Nat.card_zpowers, hordy])
      refine ⟨⟨⟨y, hHK hyH⟩, hy1, hyz⟩, ?_⟩
      exact Subtype.ext (Subtype.ext hEq)
    rw [← Nat.card_congr (Equiv.ofBijective gS ⟨hinj, hsurj⟩), hS_card]
  have hprod : Nat.card C2' = 2 * Nat.card E_in := by
    let : Fintype E_in := Fintype.ofFinite E_in
    let eSum : C2' ≃ Σ K : E_in, {H : C2' // f H = K} :=
      { toFun := fun H ↦ ⟨f H, H, rfl⟩
        invFun := fun ⟨_, H, _⟩ ↦ H
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨_, _, h⟩ ↦ by subst h; rfl }
    rw [Nat.card_congr eSum, Nat.card_sigma]
    simp_rw [hfiber]
    simp [mul_comm]
  change Nat.card E_in % 2 = 1
  omega

private lemma even_natCard_elemAbelian_two_card_four_not_mem_center
    {G : Type u} [Group G] [Finite G] {z : G}
    (hzZ : z ∈ Subgroup.center G) (hzord : orderOf z = 2) :
    2 ∣ Nat.card {K : Subgroup G | K.IsElemAbelian 2 ∧ Nat.card ↥K = 4 ∧ z ∉ K} := by
  classical
  have hz1 : z ≠ 1 := fun h ↦ by rw [h, orderOf_one] at hzord; omega
  have hzsq : z ^ 2 = 1 := by rw [← hzord, pow_orderOf_eq_one]
  let Z0 : Subgroup G := Subgroup.zpowers z
  let E_out := {K : Subgroup G | K.IsElemAbelian 2 ∧ Nat.card ↥K = 4 ∧ z ∉ K}
  let A_set := {A : Subgroup G | A.IsElemAbelian 2 ∧ Nat.card ↥A = 8 ∧ z ∈ A}
  have hsup_mem : ∀ K : E_out, (K.1 ⊔ Z0) ∈ A_set := by
    intro ⟨K, hKea, hKcard, hzK⟩
    have hprop := sup_zpowers_prop hzZ hzsq hKea hzK
    refine ⟨hprop.1, ?_, (le_sup_right : Z0 ≤ K ⊔ Z0) (Subgroup.mem_zpowers z)⟩
    rw [hprop.2, hKcard]
  let g : E_out → A_set := fun K ↦ ⟨K.1 ⊔ Z0, hsup_mem K⟩
  have hfiber_even : ∀ A : A_set, 2 ∣ Nat.card {K : E_out // g K = A} := by
    intro A
    by_cases hne : Nonempty {K : E_out // g K = A}
    · obtain ⟨⟨K0, hK0eq⟩⟩ := hne
      have hK0leA : K0.1 ≤ A.1 := by
        have hEq : K0.1 ⊔ Z0 = A.1 := congrArg Subtype.val hK0eq
        rw [← hEq]
        exact le_sup_left
      have hK0Z0 : K0.1 ⊓ Z0 = ⊥ := inf_zpowers_eq_bot_of_not_mem hzsq K0.2.2.2
      let Hhom := (↥K0.1 →* ↥Z0)
      let mapHom : Hhom → {K : E_out // g K = A} := fun φ ↦
        let ψ : ↥K0.1 →* G :=
          { toFun := fun x ↦ x.1 * (φ x).1
            map_one' := by simp
            map_mul' := fun x y ↦ by
              have hφxZ := mem_center_of_mem_zpowers hzZ (φ x).2
              rw [map_mul, Subgroup.coe_mul]
              calc (x.1 * y.1) * ((φ x).1 * (φ y).1)
                  = x.1 * (y.1 * (φ x).1) * (φ y).1 := by group
                _ = x.1 * ((φ x).1 * y.1) * (φ y).1 := by rw [hφxZ.comm]
                _ = (x.1 * (φ x).1) * (y.1 * (φ y).1) := by group }
        have hψinj : Function.Injective ψ := fun x y hxy ↦ by
          have hφxZ := mem_center_of_mem_zpowers hzZ (φ x).2
          have hφyZ := mem_center_of_mem_zpowers hzZ (φ y).2
          have hxy' : x.1 * (φ x).1 = y.1 * (φ y).1 := hxy
          have hx0 : x.1 * y.1⁻¹ = (φ y).1 * (φ x).1⁻¹ := by
            calc x.1 * y.1⁻¹
                = x.1 * (y.1⁻¹ * ((φ x).1 * (φ x).1⁻¹)) := by rw [mul_inv_cancel, mul_one]
              _ = (x.1 * (φ x).1) * (y.1⁻¹ * (φ x).1⁻¹) := by
                  calc x.1 * (y.1⁻¹ * ((φ x).1 * (φ x).1⁻¹))
                      = x.1 * (y.1⁻¹ * (φ x).1) * (φ x).1⁻¹ := by group
                    _ = x.1 * ((φ x).1 * y.1⁻¹) * (φ x).1⁻¹ := by rw [hφxZ.comm]
                    _ = (x.1 * (φ x).1) * (y.1⁻¹ * (φ x).1⁻¹) := by group
              _ = (y.1 * (φ y).1) * (y.1⁻¹ * (φ x).1⁻¹) := by rw [hxy']
              _ = (y.1 * y.1⁻¹) * ((φ y).1 * (φ x).1⁻¹) := by
                  calc (y.1 * (φ y).1) * (y.1⁻¹ * (φ x).1⁻¹)
                      = y.1 * ((φ y).1 * y.1⁻¹) * (φ x).1⁻¹ := by group
                    _ = y.1 * (y.1⁻¹ * (φ y).1) * (φ x).1⁻¹ := by rw [hφyZ.comm]
                    _ = (y.1 * y.1⁻¹) * ((φ y).1 * (φ x).1⁻¹) := by group
              _ = (φ y).1 * (φ x).1⁻¹ := by rw [mul_inv_cancel, one_mul]
          have hmem : x.1 * y.1⁻¹ ∈ K0.1 ⊓ Z0 :=
            ⟨K0.1.mul_mem x.2 (K0.1.inv_mem y.2),
              hx0 ▸ Z0.mul_mem (φ y).2 (Z0.inv_mem (φ x).2)⟩
          rw [hK0Z0, Subgroup.mem_bot] at hmem
          exact Subtype.ext (eq_of_mul_inv_eq_one hmem)
        have hKcard : Nat.card ↥ψ.range = 4 := by
          rw [← Nat.card_congr (Equiv.ofBijective ψ.rangeRestrict
            ⟨fun _ _ h ↦ hψinj (congrArg Subtype.val h), fun ⟨_, x, rfl⟩ ↦ ⟨x, rfl⟩⟩)]
          exact K0.2.2.1
        have hKleA : ψ.range ≤ A.1 := by
          rintro _ ⟨x, rfl⟩
          exact A.1.mul_mem (hK0leA x.2) (Subgroup.zpowers_le.mpr A.2.2.2 (φ x).2)
        have hKz : z ∉ ψ.range := by
          rintro ⟨x, hx⟩
          have hxK0 : x.1 = z * (φ x).1⁻¹ := eq_mul_inv_of_mul_eq hx
          have hxZ0 : x.1 ∈ Z0 :=
            hxK0 ▸ Z0.mul_mem (Subgroup.mem_zpowers z) (Z0.inv_mem (φ x).2)
          have hbot : x.1 ∈ K0.1 ⊓ Z0 := ⟨x.2, hxZ0⟩
          rw [hK0Z0, Subgroup.mem_bot] at hbot
          have hx1 : x = 1 := Subtype.ext hbot
          rw [hx1, map_one] at hx
          exact hz1 (by simpa using hx.symm)
        have hK_ea : ψ.range.IsElemAbelian 2 := A.2.1.mono hKleA
        have hsupA : ψ.range ⊔ Z0 = A.1 := by
          have hle : ψ.range ⊔ Z0 ≤ A.1 := sup_le hKleA (Subgroup.zpowers_le.mpr A.2.2.2)
          have hprop := sup_zpowers_prop hzZ hzsq hK_ea hKz
          exact Subgroup.eq_of_le_of_card_ge hle (by rw [A.2.2.1, hprop.2, hKcard])
        ⟨⟨ψ.range, hK_ea, hKcard, hKz⟩, Subtype.ext hsupA⟩
      have hinj : Function.Injective mapHom := by
        intro φ₁ φ₂ h12
        ext x
        have hrange : (mapHom φ₁).1.1 = (mapHom φ₂).1.1 := congrArg (fun t ↦ t.1.1) h12
        have hxmem : x.1 * (φ₁ x).1 ∈ (mapHom φ₂).1.1 := by
          rw [← hrange]
          exact ⟨x, rfl⟩
        rcases hxmem with ⟨y, hy⟩
        have hφ₁Z := mem_center_of_mem_zpowers hzZ (φ₁ x).2
        have hφ₂Z := mem_center_of_mem_zpowers hzZ (φ₂ y).2
        have hxy : x.1 * y.1⁻¹ = (φ₂ y).1 * (φ₁ x).1⁻¹ := by
          calc x.1 * y.1⁻¹
              = x.1 * (y.1⁻¹ * ((φ₁ x).1 * (φ₁ x).1⁻¹)) := by rw [mul_inv_cancel, mul_one]
            _ = (x.1 * (φ₁ x).1) * (y.1⁻¹ * (φ₁ x).1⁻¹) := by
                calc x.1 * (y.1⁻¹ * ((φ₁ x).1 * (φ₁ x).1⁻¹))
                    = x.1 * (y.1⁻¹ * (φ₁ x).1) * (φ₁ x).1⁻¹ := by group
                  _ = x.1 * ((φ₁ x).1 * y.1⁻¹) * (φ₁ x).1⁻¹ := by rw [hφ₁Z.comm]
                  _ = (x.1 * (φ₁ x).1) * (y.1⁻¹ * (φ₁ x).1⁻¹) := by group
            _ = (y.1 * (φ₂ y).1) * (y.1⁻¹ * (φ₁ x).1⁻¹) := hy ▸ rfl
            _ = (y.1 * y.1⁻¹) * ((φ₂ y).1 * (φ₁ x).1⁻¹) := by
                calc (y.1 * (φ₂ y).1) * (y.1⁻¹ * (φ₁ x).1⁻¹)
                    = y.1 * ((φ₂ y).1 * y.1⁻¹) * (φ₁ x).1⁻¹ := by group
                  _ = y.1 * (y.1⁻¹ * (φ₂ y).1) * (φ₁ x).1⁻¹ := by rw [hφ₂Z.comm]
                  _ = (y.1 * y.1⁻¹) * ((φ₂ y).1 * (φ₁ x).1⁻¹) := by group
            _ = (φ₂ y).1 * (φ₁ x).1⁻¹ := by rw [mul_inv_cancel, one_mul]
        have hbot : x.1 * y.1⁻¹ ∈ K0.1 ⊓ Z0 :=
          ⟨K0.1.mul_mem x.2 (K0.1.inv_mem y.2),
            hxy ▸ Z0.mul_mem (φ₂ y).2 (Z0.inv_mem (φ₁ x).2)⟩
        rw [hK0Z0, Subgroup.mem_bot] at hbot
        have hyx : y = x := (Subtype.ext (eq_of_mul_inv_eq_one hbot)).symm
        rw [hyx] at hy
        exact mul_left_cancel hy.symm
      have hsurj : Function.Surjective mapHom := by
        intro ⟨K, hKA⟩
        have hKZ0 : K.1 ⊓ Z0 = ⊥ := inf_zpowers_eq_bot_of_not_mem hzsq K.2.2.2
        have hAeq : K.1 ⊔ Z0 = A.1 := congrArg Subtype.val hKA
        have hex : ∀ x : ↥K0.1, ∃ w : ↥Z0, x.1 * w.1 ∈ K.1 := fun x ↦ by
          have hxA : x.1 ∈ K.1 ⊔ Z0 := hAeq.symm ▸ hK0leA x.2
          rcases (mem_sup_zpowers_iff hzZ hzsq K.1 x.1).mp hxA with ⟨k, hk, hxk | hxk⟩
          · exact ⟨1, by simpa [hxk] using hk⟩
          · refine ⟨⟨z, Subgroup.mem_zpowers z⟩, ?_⟩
            rw [hxk, mul_assoc, ← sq, hzsq, mul_one]
            exact hk
        have huniq : ∀ {x : G} {w₁ w₂ : ↥Z0},
            x * w₁.1 ∈ K.1 → x * w₂.1 ∈ K.1 → w₁ = w₂ := fun {x w₁ w₂} h1 h2 ↦ by
          have hmem : w₁.1⁻¹ * w₂.1 ∈ K.1 ⊓ Z0 := by
            refine ⟨?_, Z0.mul_mem (Z0.inv_mem w₁.2) w₂.2⟩
            have heq : w₁.1⁻¹ * w₂.1 = (x * w₁.1)⁻¹ * (x * w₂.1) := by group
            rw [heq]
            exact K.1.mul_mem (K.1.inv_mem h1) h2
          rw [hKZ0, Subgroup.mem_bot] at hmem
          exact Subtype.ext (eq_of_inv_mul_eq_one hmem)
        let φ : Hhom :=
          { toFun := fun x ↦ Classical.choose (hex x)
            map_one' := by
              apply huniq (Classical.choose_spec (hex 1))
              simp [K.1.one_mem]
            map_mul' := fun x y ↦ by
              apply huniq (Classical.choose_spec (hex (x * y)))
              set wx := Classical.choose (hex x)
              set wy := Classical.choose (hex y)
              have hwxZ := mem_center_of_mem_zpowers hzZ wx.2
              have heq : (x * y).1 * (wx * wy).1 = (x.1 * wx.1) * (y.1 * wy.1) := by
                calc (x.1 * y.1) * (wx.1 * wy.1)
                    = x.1 * (y.1 * wx.1) * wy.1 := by group
                  _ = x.1 * (wx.1 * y.1) * wy.1 := by rw [hwxZ.comm]
                  _ = (x.1 * wx.1) * (y.1 * wy.1) := by group
              rw [heq]
              exact K.1.mul_mem (Classical.choose_spec (hex x)) (Classical.choose_spec (hex y)) }
        refine ⟨φ, Subtype.ext (Subtype.ext ?_)⟩
        have hle : (mapHom φ).1.1 ≤ K.1 := by
          rintro _ ⟨x, rfl⟩
          exact Classical.choose_spec (hex x)
        exact Subgroup.eq_of_le_of_card_ge hle (by rw [K.2.2.1, (mapHom φ).1.2.2.1])
      rw [← Nat.card_congr (Equiv.ofBijective mapHom ⟨hinj, hsurj⟩)]
      have hZ0comm : IsMulCommutative ↥Z0 := ⟨⟨fun a b ↦ Subtype.ext (by
        obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.mp a.2
        obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp b.2
        rw [Subgroup.coe_mul, Subgroup.coe_mul, ← hi, ← hj, ← zpow_add, add_comm, zpow_add])⟩⟩
      let mulH : Hhom → Hhom → Hhom := fun φ₁ φ₂ ↦
        { toFun := fun x ↦ φ₁ x * φ₂ x
          map_one' := by simp
          map_mul' := fun x y ↦ by
            rw [map_mul, map_mul]
            have hcomm := fun u v : ↥Z0 ↦ hZ0comm.is_comm.comm u v
            calc (φ₁ x * φ₁ y) * (φ₂ x * φ₂ y)
                = φ₁ x * (φ₁ y * φ₂ x) * φ₂ y := by group
              _ = φ₁ x * (φ₂ x * φ₁ y) * φ₂ y := by rw [hcomm (φ₁ y) (φ₂ x)]
              _ = (φ₁ x * φ₂ x) * (φ₁ y * φ₂ y) := by group }
      let : Group Hhom :=
        { mul := mulH
          one := 1
          inv := fun φ ↦ φ
          mul_assoc := fun a b c ↦ by
            ext x
            change (mulH (mulH a b) c x).1 = (mulH a (mulH b c) x).1
            exact congrArg Subtype.val (mul_assoc (a x) (b x) (c x))
          one_mul := fun a ↦ by
            ext x
            change (mulH 1 a x).1 = (a x).1
            exact congrArg Subtype.val (one_mul (a x))
          mul_one := fun a ↦ by
            ext x
            change (mulH a 1 x).1 = (a x).1
            exact congrArg Subtype.val (mul_one (a x))
          inv_mul_cancel := fun a ↦ by
            ext x
            change (mulH a a x).1 = 1
            change (a x).1 * (a x).1 = 1
            rcases (mem_zpowers_iff_eq_one_or_self hzsq).mp (a x).2 with h0 | h1
            · rw [h0, mul_one]
            · rw [h1, ← sq, hzsq] }
      obtain ⟨a, ha1⟩ := exists_mem_ne_one_of_one_lt_card K0.1 (by rw [K0.2.2.1]; omega)
      have hasq : (⟨a, ha1.1⟩ : ↥K0.1) ^ 2 = 1 := Subtype.ext (K0.2.1.2 a ha1.1)
      have haord : orderOf (⟨a, ha1.1⟩ : ↥K0.1) = 2 :=
        orderOf_eq_two_of_sq_eq_one (fun h ↦ ha1.2 (congrArg Subtype.val h)) hasq
      let L : Subgroup ↥K0.1 := Subgroup.zpowers ⟨a, ha1.1⟩
      have hK0comm : IsMulCommutative ↥K0.1 := K0.2.1.1
      have hLnorm : L.Normal := ⟨fun n hn g ↦ by
        have := hK0comm.is_comm.comm g n
        simpa [mul_assoc, this]⟩
      have hLcard : Nat.card ↥L = 2 := by rw [Nat.card_zpowers, haord]
      have hQcard : Nat.card (↥K0.1 ⧸ L) = 2 := by
        have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup L
        rw [K0.2.2.1, hLcard] at hmul
        omega
      let Q := ↥K0.1 ⧸ L
      have hQsq : ∀ q : Q, q ^ 2 = 1 := fun q ↦ by
        have : Fintype Q := Fintype.ofFinite Q
        have hpow : q ^ Fintype.card Q = 1 := pow_card_eq_one
        rwa [← Nat.card_eq_fintype_card, hQcard] at hpow
      have hQuniq : ∀ q₁ q₂ : Q, q₁ ≠ 1 → q₂ ≠ 1 → q₁ = q₂ := fun q₁ q₂ h1 h2 ↦ by
        by_contra hne12
        have hfin : Fintype Q := Fintype.ofFinite Q
        have hcard3 : 3 ≤ Fintype.card Q := by
          have hs : ({1, q₁, q₂} : Finset Q).card = 3 := by
            rw [Finset.card_insert_of_notMem, Finset.card_pair hne12]
            simp [h1.symm, h2.symm]
          exact hs ▸ Finset.card_le_univ _
        rw [← Nat.card_eq_fintype_card, hQcard] at hcard3
        omega
      let z_sub : ↥Z0 := ⟨z, Subgroup.mem_zpowers z⟩
      have hzsub_ne : z_sub ≠ 1 := fun h ↦ hz1 (congrArg Subtype.val h)
      have hzsub_sq : z_sub * z_sub = 1 := Subtype.ext (by simpa [sq] using hzsq)
      let gQ : Q →* ↥Z0 :=
        { toFun := fun q ↦ if q = 1 then 1 else z_sub
          map_one' := by simp
          map_mul' := fun q₁ q₂ ↦ by
            by_cases h1 : q₁ = 1 <;> by_cases h2 : q₂ = 1
            · simp [h1, h2]
            · simp [h1, h2]
            · simp [h1, h2]
            · have heq : q₁ = q₂ := hQuniq q₁ q₂ h1 h2
              have hmul1 : q₁ * q₂ = 1 := by rw [← heq, ← sq, hQsq q₁]
              simp [h1, h2, hmul1, hzsub_sq] }
      let φ₀ : Hhom := gQ.comp (QuotientGroup.mk' L)
      have hQnontriv : ∃ q : Q, q ≠ 1 := by
        by_contra h
        push Not at h
        have hsub : Subsingleton Q := ⟨fun x y ↦ by rw [h x, h y]⟩
        have hcard1 : Nat.card Q = 1 := Nat.card_unique
        rw [hQcard] at hcard1
        omega
      obtain ⟨q₀, hq₀⟩ := hQnontriv
      obtain ⟨x₀, hx₀⟩ := QuotientGroup.mk_surjective q₀
      have hφ₀ne : φ₀ ≠ 1 := fun h ↦ by
        have hx1 : φ₀ x₀ = 1 := congrArg (fun (f : Hhom) ↦ f x₀) h
        have hx2 : φ₀ x₀ = z_sub := by
          change gQ (QuotientGroup.mk x₀) = z_sub
          rw [hx₀]
          simp [gQ, hq₀]
        exact hzsub_ne (hx2.symm.trans hx1)
      have hφ₀sq : φ₀ ^ 2 = 1 := by
        rw [sq]
        ext x
        change (mulH φ₀ φ₀ x).1 = 1
        change (φ₀ x).1 * (φ₀ x).1 = 1
        rcases (mem_zpowers_iff_eq_one_or_self hzsq).mp (φ₀ x).2 with h0 | h1
        · rw [h0, mul_one]
        · rw [h1, ← sq, hzsq]
      have hordφ₀ : orderOf φ₀ = 2 := orderOf_eq_two_of_sq_eq_one hφ₀ne hφ₀sq
      let : Finite Hhom :=
        Finite.of_injective (fun φ : Hhom ↦ (φ : ↥K0.1 → ↥Z0)) DFunLike.coe_injective
      rw [← hordφ₀]
      exact orderOf_dvd_natCard φ₀
    · have : IsEmpty {K : E_out // g K = A} := not_nonempty_iff.mp hne
      have : Fintype {K : E_out // g K = A} := Fintype.ofFinite _
      rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero]
      exact dvd_zero 2
  let : Fintype A_set := Fintype.ofFinite A_set
  let eSum : E_out ≃ Σ A : A_set, {K : E_out // g K = A} :=
    { toFun := fun K ↦ ⟨g K, K, rfl⟩
      invFun := fun ⟨_, K, _⟩ ↦ K
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨_, _, h⟩ ↦ by subst h; rfl }
  rw [Nat.card_congr eSum, Nat.card_sigma]
  exact Finset.dvd_sum fun A _ ↦ hfiber_even A

/-- **Corollary III (`p = 2, k = 2` case)**: for every finite `2`-group `G` of order `2 ^ n` and
exponent `2 ^ e` satisfying `(2 : ℝ) ≤ corIIIBound 2 n e` (equivalently `2 * e + 5 ≤ n`), the
number of elementary abelian subgroups of `G` of order `2 ^ 2 = 4` is odd (`≡ 1 [MOD 2]`). -/
theorem corollary_III_two_k_two {G : Type u} [Group G] [Finite G]
    {n e : ℕ} (hcard : Nat.card G = 2 ^ n) (hexp : Monoid.exponent G = 2 ^ e)
    (hk : (2 : ℝ) ≤ corIIIBound 2 n e) :
    Nat.card {K : Subgroup G | K.IsElemAbelian 2 ∧ Nat.card ↥K = 2 ^ 2} ≡ 1 [MOD 2] := by
  classical
  have ⟨hle, hn1⟩ := one_le_card_exp_of_two_le_corIIIBound_two hk
  have ⟨hnc, hnmc⟩ := not_isCyclic_and_not_isMaximalClass_of_two_mul_add_five_le hcard hexp hle
  have hn2 : 2 ≤ n := by omega
  have hc1 := natCard_cyclicSubgroupsOfOrder_two_mod_four hn2 hcard hnc hnmc
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hG : IsPGroup 2 G := IsPGroup.of_card hcard
  have hNontriv : (⊤ : Subgroup G) ≠ ⊥ := by
    intro h
    have h1 : Nat.card G = 1 := by
      rw [← Subgroup.card_top, h, Subgroup.card_bot]
    have h2 : 2 ≤ 2 ^ n := by
      calc 2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hn1
    omega
  obtain ⟨z, hz, hzord⟩ := IsPGroup.exists_mem_inf_center_orderOf_eq_prime hG hNontriv
  have hzZ : z ∈ Subgroup.center G := hz.2
  let E2 := {K : Subgroup G | K.IsElemAbelian 2 ∧ Nat.card ↥K = 2 ^ 2}
  let E_in := {K : Subgroup G | K.IsElemAbelian 2 ∧ Nat.card ↥K = 4 ∧ z ∈ K}
  let E_out := {K : Subgroup G | K.IsElemAbelian 2 ∧ Nat.card ↥K = 4 ∧ z ∉ K}
  have hin : Nat.card E_in % 2 = 1 :=
    natCard_elemAbelian_two_card_four_mem_center_mod_two hzZ hzord hc1
  have hout : 2 ∣ Nat.card E_out :=
    even_natCard_elemAbelian_two_card_four_not_mem_center hzZ hzord
  let ePart : E2 ≃ E_in ⊕ E_out :=
    { toFun := fun ⟨K, hKea, hKcard⟩ ↦
        have hK4 : Nat.card ↥K = 4 := by simpa using hKcard
        if hzK : z ∈ K then Sum.inl ⟨K, hKea, hK4, hzK⟩
        else Sum.inr ⟨K, hKea, hK4, hzK⟩
      invFun := Sum.elim
        (fun ⟨K, hKea, hK4, _⟩ ↦ ⟨K, hKea, by simpa using hK4⟩)
        (fun ⟨K, hKea, hK4, _⟩ ↦ ⟨K, hKea, by simpa using hK4⟩)
      left_inv := fun ⟨K, hKea, hKcard⟩ ↦ by
        by_cases hzK : z ∈ K <;> simp [hzK]
      right_inv := fun x ↦ by
        rcases x with ⟨K, hKea, hK4, hzK⟩ | ⟨K, hKea, hK4, hzK⟩ <;> simp [hzK] }
  have hsum : Nat.card E2 = Nat.card E_in + Nat.card E_out := by
    rw [Nat.card_congr ePart, Nat.card_sum]
  obtain ⟨m, hm⟩ := hout
  have hmod : Nat.card E2 % 2 = 1 := by
    rw [hsum, hm]
    omega
  exact hmod

/-- **Corollary III (`p = 2, e ≤ 1` case)**: for every finite `2`-group `G` of order `2 ^ n` and
exponent `2 ^ e` with `e ≤ 1` (i.e. `G` elementary abelian), and every `1 ≤ k ≤ corIIIBound 2 n e`,
the number of elementary abelian subgroups of `G` of order `2 ^ k` is odd (`≡ 1 [MOD 2]`). -/
theorem corollary_III_two_of_exponent_le_one {G : Type u} [Group G] [Finite G]
    {n e k : ℕ} (he : e ≤ 1) (hcard : Nat.card G = 2 ^ n) (hexp : Monoid.exponent G = 2 ^ e)
    (hk1 : 1 ≤ k) (hk : (k : ℝ) ≤ corIIIBound 2 n e) :
    Nat.card {K : Subgroup G | K.IsElemAbelian 2 ∧ Nat.card ↥K = 2 ^ k} ≡ 1 [MOD 2] := by
  have hn1 : 1 ≤ n := one_le_of_one_le_corIIIBound_two
    ((by exact_mod_cast hk1 : (1 : ℝ) ≤ (k : ℝ)).trans hk)
  have hexp_dvd : Monoid.exponent G ∣ 2 := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp he with rfl | rfl <;> simp [hexp]
  have hsq : ∀ x : G, x ^ 2 = 1 :=
    Monoid.exponent_dvd_iff_forall_pow_eq_one.mp hexp_dvd
  have hinv : ∀ x : G, x⁻¹ = x := fun x ↦ by
    have hxx : x * x = 1 := by simpa [sq] using hsq x
    exact inv_eq_of_mul_eq_one_left hxx
  have hcomm : ∀ x y : G, x * y = y * x := fun x y ↦ by
    calc x * y = (x * y)⁻¹ := (hinv (x * y)).symm
      _ = y⁻¹ * x⁻¹ := mul_inv_rev x y
      _ = y * x := by rw [hinv y, hinv x]
  have htopEA : (⊤ : Subgroup G).IsElemAbelian 2 :=
    ⟨{ is_comm := ⟨fun a b ↦ Subtype.ext (hcomm a.1 b.1)⟩ }, fun x _ ↦ hsq x⟩
  have hset :
      {K : Subgroup G | K.IsElemAbelian 2 ∧ Nat.card ↥K = 2 ^ k} =
      {K : Subgroup G | Nat.card ↥K = 2 ^ k} := by
    ext K
    simp only [Set.mem_ofPred_eq, and_iff_right_iff_imp]
    intro _
    exact htopEA.mono le_top
  obtain ⟨N, -, -, hNcard⟩ := corollary_III_exists_normal hn1 hcard hexp hk
  have hle : 2 ^ k ≤ Nat.card G := by
    rw [← hNcard]
    exact Subgroup.card_le_card_group N
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hG : IsPGroup 2 G := IsPGroup.of_card hcard
  rw [hset]
  exact IsPGroup.card_subgroups_card_eq_pow_modEq_one hG hle

/-- **Corollary III (`p = 2, k = 3` case)**: for every finite `2`-group `G` of order `2 ^ n` and
exponent `2 ^ e` satisfying `(3 : ℝ) ≤ corIIIBound 2 n e` (equivalently `12 + 3 * e ≤ n`), the
number of elementary abelian subgroups of `G` of order `2 ^ 3 = 8` is odd (`≡ 1 [MOD 2]`). -/
theorem corollary_III_two_k_three {G : Type u} [Group G] [Finite G]
    {n e : ℕ} (hcard : Nat.card G = 2 ^ n) (hexp : Monoid.exponent G = 2 ^ e)
    (hk : (3 : ℝ) ≤ corIIIBound 2 n e) :
    Nat.card {K : Subgroup G | K.IsElemAbelian 2 ∧ Nat.card ↥K = 2 ^ 3} ≡ 1 [MOD 2] := by
  have hn : 12 + 3 * e ≤ n := by
    rw [corIIIBound_two] at hk
    set y : ℝ := corIIIShift 2 e
    have hy : y = (2 * (e : ℝ) - 1) / 6 := corIIIShift_two e
    have h3y : 0 ≤ (3 : ℝ) + y := by
      rw [hy]
      linarith [Nat.cast_nonneg (α := ℝ) e]
    have hle_sqrt : (3 : ℝ) + y ≤ Real.sqrt (y ^ 2 + 2 * (n : ℝ) / 3) := by linarith
    have h1 := pow_le_pow_left₀ h3y hle_sqrt 2
    have harg : 0 ≤ y ^ 2 + 2 * (n : ℝ) / 3 := by positivity
    rw [Real.sq_sqrt harg] at h1
    have hR : 12 + 3 * (e : ℝ) ≤ (n : ℝ) := by
      rw [hy] at h1
      linarith
    exact_mod_cast hR
  have hG : IsPGroup 2 G := IsPGroup.of_card hcard
  simpa using elemAbelian_two_card_eight_modEq_one_of_bound hG hcard hexp hn

/-- **Corollary III (`p = 2, k = 4` case)**: for every finite `2`-group `G` of order `2 ^ n` and
exponent `2 ^ e` satisfying `(4 : ℝ) ≤ corIIIBound 2 n e` (equivalently `22 + 4 * e ≤ n`), the
number of elementary abelian subgroups of `G` of order `2 ^ 4 = 16` is odd (`≡ 1 [MOD 2]`). -/
theorem corollary_III_two_k_four {G : Type u} [Group G] [Finite G]
    {n e : ℕ} (hcard : Nat.card G = 2 ^ n) (hexp : Monoid.exponent G = 2 ^ e)
    (hk : (4 : ℝ) ≤ corIIIBound 2 n e) :
    Nat.card {K : Subgroup G | K.IsElemAbelian 2 ∧ Nat.card ↥K = 2 ^ 4} ≡ 1 [MOD 2] := by
  have hn : 22 + 4 * e ≤ n := by
    rw [corIIIBound_two] at hk
    set y : ℝ := corIIIShift 2 e
    have hy : y = (2 * (e : ℝ) - 1) / 6 := corIIIShift_two e
    have h4y : 0 ≤ (4 : ℝ) + y := by
      rw [hy]
      linarith [Nat.cast_nonneg (α := ℝ) e]
    have hle_sqrt : (4 : ℝ) + y ≤ Real.sqrt (y ^ 2 + 2 * (n : ℝ) / 3) := by linarith
    have h1 := pow_le_pow_left₀ h4y hle_sqrt 2
    have harg : 0 ≤ y ^ 2 + 2 * (n : ℝ) / 3 := by positivity
    rw [Real.sq_sqrt harg] at h1
    have hR : 22 + 4 * (e : ℝ) ≤ (n : ℝ) := by
      rw [hy] at h1
      linarith
    exact_mod_cast hR
  have hG : IsPGroup 2 G := IsPGroup.of_card hcard
  exact elemAbelian_two_card_sixteen_modEq_one_of_bound hG hcard hexp hn

/-- **Corollary III (`p = 2`, central `Ω₁(Z(G))` case)**: for every finite `2`-group `G` of order
`2 ^ n` with `2 ^ k ≤ |Ω₁(Z(G))|`, the number of elementary abelian subgroups of `G` of order
`2 ^ k` is odd (`≡ 1 [MOD 2]`). -/
theorem corollary_III_two_of_central_ohm_one_le {G : Type u} [Group G] [Finite G]
    {n k : ℕ} (hcard : Nat.card G = 2 ^ n)
    (hZcard : 2 ^ k ≤ Nat.card ↥((Subgroup.center G).ohm 2 1)) :
    Nat.card {K : Subgroup G | K.IsElemAbelian 2 ∧ Nat.card ↥K = 2 ^ k} ≡ 1 [MOD 2] := by
  have hG : IsPGroup 2 G := IsPGroup.of_card hcard
  let Z₁ : Subgroup G := (Subgroup.center G).ohm 2 1
  have hZ₁_cent : Z₁ ≤ Subgroup.center G := Subgroup.ohm_le_self
  have hZ₁_ea : Z₁.IsElemAbelian 2 := by
    refine ⟨⟨⟨fun a b ↦ Subtype.ext ((hZ₁_cent a.2).comm b.1)⟩⟩, fun x hx ↦ ?_⟩
    dsimp only [Z₁] at hx
    rw [Subgroup.ohm_def] at hx
    refine Subgroup.closure_induction (p := fun y _ ↦ y ^ 2 = 1)
      (fun y hy ↦ by simpa using hy.2) (one_pow 2)
      (fun a b ha hb ha2 hb2 ↦ ?_)
      (fun a _ ha2 ↦ by rw [inv_pow, ha2, inv_one]) hx
    have haC : a ∈ Subgroup.center G := Subgroup.ohm_le_self (by rw [Subgroup.ohm_def]; exact ha)
    rw [(haC.comm b).mul_pow, ha2, hb2, one_mul]
  exact elemAbelian_two_card_modEq_one_of_central_le hG hZ₁_cent hZ₁_ea hZcard

/-- **Corollary III (`p = 2`, high Laffey rank case)**: for every finite `2`-group `G` of order
`2 ^ n` and exponent `2 ^ e` and every `1 ≤ k` with `(k + 1) ^ 2 < 4 * corIIIBound 2 n e`, the
number of elementary abelian subgroups of `G` of order `2 ^ k` is odd (`≡ 1 [MOD 2]`). -/
theorem corollary_III_two_of_high_bound {G : Type u} [Group G] [Finite G]
    {n e k : ℕ} (hcard : Nat.card G = 2 ^ n) (hexp : Monoid.exponent G = 2 ^ e)
    (hk1 : 1 ≤ k) (hbound : ((k + 1 : ℕ) : ℝ) ^ 2 < 4 * corIIIBound 2 n e) :
    Nat.card {K : Subgroup G | K.IsElemAbelian 2 ∧ Nat.card ↥K = 2 ^ k} ≡ 1 [MOD 2] := by
  have hn1 : 1 ≤ n := one_le_of_one_le_corIIIBound_two (by
    have hk2 : (4 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ 2 := by
      have : (2 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ k + 1)
      nlinarith
    linarith)
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hG : IsPGroup 2 G := IsPGroup.of_card hcard
  have hbotX : IsXSubgroup (elemAbelianClass 2) (⊥ : Subgroup G) :=
    (isXSubgroup_elemAbelianClass_iff 2 ⊥).mpr (Subgroup.isElemAbelian_bot 2 G)
  have hbotN : (⊥ : Subgroup G).Normal := inferInstance
  obtain ⟨A, -, hAmax, _⟩ :=
    exists_maximalNormal_card_eq_nsupX (elemAbelianClass 2) hbotN hbotX
  obtain ⟨r, hr⟩ := IsPGroup.iff_card.mp (hG.to_subgroup A)
  have hmax : Maximal (fun H : Subgroup G ↦ H.Normal ∧ H.IsElemAbelian 2) A :=
    isMaximalNormalXSubgroup_elemAbelian_iff.mp hAmax
  have hr_bound : corIIIBound 2 n e ≤ r :=
    laffey_elemAbelian_rank_lower_bound hn1 hcard hexp hmax hr
  have hboundR : (((k + 1) ^ 2 : ℕ) : ℝ) < ((4 * r : ℕ) : ℝ) := by
    push_cast at hbound ⊢
    linarith
  have hboundN : (k + 1) ^ 2 < 4 * r := by exact_mod_cast hboundR
  exact elemAbelian_two_card_modEq_one_of_normal_rank_gt hG hmax.prop.1 hmax.prop.2 hr hboundN

/-- **Corollary III (`p = 2`, sharpened high Laffey rank case)**: for every finite `2`-group `G` of
order `2 ^ n` and exponent `2 ^ e` and every `1 ≤ k` with `(k + 3) ^ 2 < 8 * corIIIBound 2 n e`,
the number of elementary abelian subgroups of `G` of order `2 ^ k` is odd (`≡ 1 [MOD 2]`). -/
theorem corollary_III_two_of_high_bound_eight {G : Type u} [Group G] [Finite G]
    {n e k : ℕ} (hcard : Nat.card G = 2 ^ n) (hexp : Monoid.exponent G = 2 ^ e)
    (hk1 : 1 ≤ k) (hbound : ((k + 3 : ℕ) : ℝ) ^ 2 < 8 * corIIIBound 2 n e) :
    Nat.card {K : Subgroup G | K.IsElemAbelian 2 ∧ Nat.card ↥K = 2 ^ k} ≡ 1 [MOD 2] := by
  have hn1 : 1 ≤ n := one_le_of_one_le_corIIIBound_two (by
    have hk2 : (16 : ℝ) ≤ ((k + 3 : ℕ) : ℝ) ^ 2 := by
      have : (4 : ℝ) ≤ ((k + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 4 ≤ k + 3)
      nlinarith
    linarith)
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hG : IsPGroup 2 G := IsPGroup.of_card hcard
  have hbotX : IsXSubgroup (elemAbelianClass 2) (⊥ : Subgroup G) :=
    (isXSubgroup_elemAbelianClass_iff 2 ⊥).mpr (Subgroup.isElemAbelian_bot 2 G)
  have hbotN : (⊥ : Subgroup G).Normal := inferInstance
  obtain ⟨A, -, hAmax, _⟩ :=
    exists_maximalNormal_card_eq_nsupX (elemAbelianClass 2) hbotN hbotX
  obtain ⟨r, hr⟩ := IsPGroup.iff_card.mp (hG.to_subgroup A)
  have hmax : Maximal (fun H : Subgroup G ↦ H.Normal ∧ H.IsElemAbelian 2) A :=
    isMaximalNormalXSubgroup_elemAbelian_iff.mp hAmax
  have hr_bound : corIIIBound 2 n e ≤ r :=
    laffey_elemAbelian_rank_lower_bound hn1 hcard hexp hmax hr
  have hboundR : (((k + 3) ^ 2 : ℕ) : ℝ) < ((8 * r : ℕ) : ℝ) := by
    push_cast at hbound ⊢
    linarith
  have hboundN : (k + 3) ^ 2 < 8 * r := by exact_mod_cast hboundR
  exact elemAbelian_two_card_modEq_one_of_normal_rank_gt_eight
    hG hmax.prop.1 hmax.prop.2 hr hboundN

/-- **Corollary III (`p = 2`, sharp Laffey equality case)**: for every finite `2`-group `G` of
order `2 ^ n` and exponent `2 ^ e` (`2 ≤ e`) with `nsupX (elemAbelianClass 2) ⊥ = 2 ^ r`
attaining Laffey's equality `2 * n = r * (3 * r - 1) + 2 * e * r`, the number of elementary
abelian subgroups of `G` of order `2 ^ r` is odd (`≡ 1 [MOD 2]`). -/
theorem corollary_III_two_of_nsup_eq {G : Type u} [Group G] [Finite G]
    {n e r : ℕ} (hcard : Nat.card G = 2 ^ n) (hexp : Monoid.exponent G = 2 ^ e)
    (he2 : 2 ≤ e) (hnsup : nsupX (elemAbelianClass 2) (⊥ : Subgroup G) = 2 ^ r)
    (heq : 2 * n = r * (3 * r - 1) + 2 * e * r) :
    Nat.card {K : Subgroup G | K.IsElemAbelian 2 ∧ Nat.card ↥K = 2 ^ r} ≡ 1 [MOD 2] := by
  have hG : IsPGroup 2 G := IsPGroup.of_card hcard
  have hbotX : IsXSubgroup (elemAbelianClass 2) (⊥ : Subgroup G) :=
    (isXSubgroup_elemAbelianClass_iff 2 ⊥).mpr (Subgroup.isElemAbelian_bot 2 G)
  have hbotN : (⊥ : Subgroup G).Normal := inferInstance
  obtain ⟨A, -, hAmax, hAcard_nsup⟩ :=
    exists_maximalNormal_card_eq_nsupX (elemAbelianClass 2) hbotN hbotX
  have hmax : Maximal (fun H : Subgroup G ↦ H.Normal ∧ H.IsElemAbelian 2) A :=
    isMaximalNormalXSubgroup_elemAbelian_iff.mp hAmax
  have hAcard : Nat.card ↥A = 2 ^ r := hAcard_nsup.trans hnsup
  exact elemAbelian_two_card_modEq_one_of_equality_bound hG hcard hexp he2 hmax hAcard heq

/-- Unnumbered odd-prime corollary following Corollary III: a finite `p`-group of odd order `p ^ n`
and exponent `p ^ e` with `e ≤ n / m - (m - 1) / 2` possesses a normal elementary abelian subgroup
of order `p ^ k` for every `k ≤ m`. Guarded by `hn : 1 ≤ n` (excluding the trivial group `|G| = 1`,
where `e = 0` and `0 ≤ 0 / 1 - 0`) and `hm : 1 ≤ m` (guarding division by `m`). -/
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

/-- Trivial-group boundary witness (`n = 0`, `|G| = 1`): without `hn : 1 ≤ n`,
`corIIIBound 3 0 0 = 1` admits `k = 1`, and `0 ≤ 0 / 1 - (1 - 1) / 2` holds for `m = 1`, yet
`|G| = 1` violates the rank lower bound, the `p = 3` and `p = 2` subgroup congruences, and normal
subgroup existence at order `p ^ 1`. -/
theorem corollary_III_trivial_group_counterexample :
    ∃ (G : Type) (_ : Group G) (_ : Finite G),
      Nat.card G = 3 ^ 0 ∧ Monoid.exponent G = 3 ^ 0 ∧
        (1 : ℝ) ≤ corIIIBound 3 0 0 ∧
        (0 : ℝ) ≤ ((0 : ℕ) : ℝ) / (1 : ℕ) - (((1 : ℕ) : ℝ) - 1) / 2 ∧
        ¬ (corIIIBound 3 0 0 ≤ (0 : ℕ)) ∧
        ¬ (Nat.card {K : Subgroup G | K.IsElemAbelian 3 ∧ Nat.card ↥K = 3 ^ 1} ≡ 1 [MOD 3]) ∧
        ¬ (∃ N : Subgroup G, N.Normal ∧ N.IsElemAbelian 3 ∧ Nat.card ↥N = 3 ^ 1) ∧
        ¬ (Nat.card {K : Subgroup G | K.IsElemAbelian 2 ∧ Nat.card ↥K = 2 ^ 1} ≡ 1 [MOD 2]) := by
  have hbound : corIIIBound 3 0 0 = 1 := by
    rw [corIIIBound_of_ne_two (by decide : (3 : ℕ) ≠ 2),
      corIIIShift_of_ne_two (by decide : (3 : ℕ) ≠ 2)]
    have harg : ((2 * ((0 : ℕ) : ℝ) - 1) / 2) ^ 2 + 2 * ((0 : ℕ) : ℝ) = (1 / 2 : ℝ) ^ 2 := by
      norm_num
    rw [harg, Real.sqrt_sq (by norm_num)]
    norm_num
  refine ⟨Multiplicative (ZMod 1), inferInstance, inferInstance, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Nat.card_eq_fintype_card]
  · rw [pow_zero]
    exact Nat.dvd_one.mp (Monoid.exponent_dvd_iff_forall_pow_eq_one.mpr fun g ↦ by
      simp [Subsingleton.elim g 1])
  · rw [hbound]
  · norm_num
  · rw [hbound]
    norm_num
  · have hEmpty : IsEmpty {K : Subgroup (Multiplicative (ZMod 1)) |
        K.IsElemAbelian 3 ∧ Nat.card ↥K = 3 ^ 1} := ⟨fun ⟨K, _, hK⟩ ↦ by
      have hle := Subgroup.card_le_card_group K
      have h1 : Nat.card (Multiplicative (ZMod 1)) = 1 := by simp [Nat.card_eq_fintype_card]
      omega⟩
    rw [Nat.card_eq_zero.mpr (Or.inl hEmpty)]
    decide
  · rintro ⟨N, -, -, hN⟩
    have hle := Subgroup.card_le_card_group N
    have h1 : Nat.card (Multiplicative (ZMod 1)) = 1 := by simp [Nat.card_eq_fintype_card]
    omega
  · have hEmpty : IsEmpty {K : Subgroup (Multiplicative (ZMod 1)) |
        K.IsElemAbelian 2 ∧ Nat.card ↥K = 2 ^ 1} := ⟨fun ⟨K, _, hK⟩ ↦ by
      have hle := Subgroup.card_le_card_group K
      have h1 : Nat.card (Multiplicative (ZMod 1)) = 1 := by simp [Nat.card_eq_fintype_card]
      omega⟩
    rw [Nat.card_eq_zero.mpr (Or.inl hEmpty)]
    decide

end Papers.arxiv_2201_07504
