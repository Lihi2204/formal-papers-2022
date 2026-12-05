module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wanchai Tapanyo, Tanyaton Tongpikul,
   Suphansa Kaewpradit, "gcd-Pairs in $\mathbb{Z}_{n}$ and their graph representations",
   arXiv:2206.01847, https://arxiv.org/abs/2206.01847. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Rat.Floor
public import Papers.arxiv_2206_01847.Basic
public import Papers.arxiv_2206_01847.PrimePowerEnumeration
public import Papers.arxiv_2206_01847.ZeroDivisorPartition

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Exact Zero-Divisor gcd-Pair Counts for $2p$, $3p$, and $p^k$ (Section 3, Part 3)

Formalizes Corollaries 3.8 and 3.10 and Examples 3.9 and 3.11 of Tapanyo, Tongpikul, and
Kaewpradit (`arXiv:2206.01847`):

* `card_gcdPairSubSet_zeroDivisor_two_mul_prime`, `card_gcdPairSubSet_zeroDivisor_three_mul_prime`:
  exact counts for $|\nu_{2p, Z(\mathbb{Z}_{2p})}|$ and $|\nu_{3p, Z(\mathbb{Z}_{3p})}|$
  (Corollary 3.8).
* `card_gcdPairSubSet_zeroDivisor_six`: verification for $n = 6$ (Example 3.9).
* `k_le_card_gcdPairSet_prime_pow`, `card_gcdPairSubSet_zeroDivisor_prime_pow`,
  `card_gcdPairSubSet_zeroDivisor_prime_pow_int`, `card_gcdPairSubSet_zeroDivisor_prime`: exact
  counts for $|\nu_{p^k, Z(\mathbb{Z}_{p^k})}|$ and $|\nu_{p, Z(\mathbb{Z}_p)}|$ (Corollary 3.10).
* `card_gcdPairSubSet_zeroDivisor_eight_and_four`: verification for $n = 8$ and $n = 4$
  (Example 3.11).
-/

public section

namespace Papers.arxiv_2206_01847

private lemma ceil_half_eq_one : ⌈((2 : ℚ) - 1) / 2⌉₊ = 1 :=
  le_antisymm
    (Nat.ceil_le.mpr (by push_cast; linarith))
    (Nat.one_le_ceil_iff.mpr (by linarith))

private lemma ceil_sub_one_div_two_eq {p : ℕ} (hp : p.Prime) :
    ⌈((p : ℚ) - 1) / 2⌉₊ = p / 2 := by
  rcases hp.eq_two_or_odd with rfl | hodd
  · simpa using ceil_half_eq_one
  · obtain ⟨k, rfl⟩ : ∃ k, p = 2 * k + 1 := ⟨p / 2, by omega⟩
    have hq : (((2 * k + 1 : ℕ) : ℚ) - 1) / 2 = (k : ℚ) := by
      push_cast
      ring
    rw [hq, Nat.ceil_natCast]
    omega

/-- Exact count for $|\nu_{2p, Z(\mathbb{Z}_{2p})}|$ when $p \neq 2$ is prime (Corollary 3.8(1)). -/
theorem card_gcdPairSubSet_zeroDivisor_two_mul_prime (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    have : NeZero (2 * p) := ⟨Nat.mul_ne_zero (by decide) hp.ne_zero⟩
    have : NeZero p := ⟨hp.ne_zero⟩
    (gcdPairSubSet (2 * p) (zmodZeroDivisorFinset (2 * p))).card = (gcdPairSet p).card + p - 1 := by
  dsimp only
  have : NeZero (2 * p) := ⟨Nat.mul_ne_zero (by decide) hp.ne_zero⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  let n := 2 * p
  have hp2' := hp.two_le
  have hd2 : 2 ∈ nontrivialDivisors n :=
    mem_nontrivialDivisors_iff.mpr
      ⟨dvd_mul_right 2 p, NeZero.ne n, by decide, fun h ↦ by have : 2 * p = 2 := h.symm; omega⟩
  have hdp : p ∈ nontrivialDivisors n :=
    mem_nontrivialDivisors_iff.mpr
      ⟨dvd_mul_left p 2, NeZero.ne n, hp.ne_one, fun h ↦ by have : 2 * p = p := h.symm; omega⟩
  have hdiv_2 : n / 2 = p := Nat.mul_div_cancel_left p (by decide)
  have hdiv_p : n / p = 2 := Nat.mul_div_cancel 2 hp.pos
  have hcell_p : zeroDivisorCell n p = {(p : ZMod n)} := by
    ext x
    rw [mem_zeroDivisorCell_iff_exists_mul hdp, Finset.mem_singleton, hdiv_p]
    constructor
    · rintro ⟨r, hr1, hr2, rfl, _⟩
      have hr_eq : r = 1 := by omega
      simp [hr_eq]
    · rintro rfl
      refine ⟨1, le_rfl, by decide, by simp, ?_⟩
      simp [n]
  have hp_cell : (p : ZMod n) ∈ zeroDivisorCell n p := by rw [hcell_p]; simp
  have hp_lt : p < n := by dsimp [n]; omega
  have hcell_2_card : (zeroDivisorCell n 2).card = p - 1 :=
    card_zeroDivisorCell_of_prime hd2 hdiv_2 hp
  have hsplit :=
    (Finset.card_filter_add_card_filter_not
      (s := gcdPairSubSet n (zmodZeroDivisorFinset n))
      (p := fun q ↦ (p : ZMod n) ∈ q)).symm
  rw [hsplit, Nat.add_comm]
  have hzd_eq : zmodZeroDivisorFinset n = zeroDivisorCell n 2 ∪ {(p : ZMod n)} := by
    rw [← biUnion_zeroDivisorCell_eq_zmodZeroDivisorFinset, ← hcell_p]
    ext x
    simp only [Finset.mem_biUnion, mem_nontrivialDivisors_iff, Finset.mem_union]
    constructor
    · rintro ⟨d, ⟨hdvd, _, hd1, _⟩, hx⟩
      have hd_or : d = 2 ∨ d = p := by
        rcases Nat.dvd_mul.mp hdvd with ⟨a, b, ha, hb, rfl⟩
        rcases Nat.prime_two.eq_one_or_self_of_dvd a ha with rfl | rfl
        · rcases hp.eq_one_or_self_of_dvd b hb with rfl | hbp
          · exact absurd rfl hd1
          · exact Or.inr (by rw [one_mul, hbp])
        · rcases hp.eq_one_or_self_of_dvd b hb with rfl | hbp
          · exact Or.inl (mul_one 2)
          · exfalso
            have := Nat.le_of_dvd (NeZero.pos n) hdvd
            dsimp [n] at this
            omega
      rcases hd_or with rfl | rfl
      · exact Or.inl hx
      · exact Or.inr hx
    · rintro (hx | hx)
      · exact ⟨2, mem_nontrivialDivisors_iff.mp hd2, hx⟩
      · exact ⟨p, mem_nontrivialDivisors_iff.mp hdp, hx⟩
  have hnotp :
      (gcdPairSubSet n (zmodZeroDivisorFinset n)).filter (fun q ↦ ¬ (p : ZMod n) ∈ q) =
        gcdPairSubSet n (zeroDivisorCell n 2) := by
    ext q
    induction q using Sym2.ind with
    | _ a b =>
      simp only [Finset.mem_filter, mk_mem_gcdPairSubSet_iff, Sym2.mem_iff, not_or, hzd_eq,
        Finset.mem_union, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hdvd, ha | rfl, hb | rfl⟩, hne_a, hne_b⟩
        · exact ⟨hdvd, ha, hb⟩
        · exact absurd rfl hne_b
        · exact absurd rfl hne_a
        · exact absurd rfl hne_a
      · rintro ⟨hdvd, ha, hb⟩
        have hdisj2p := Finset.disjoint_left.mp (pairwiseDisjoint_zeroDivisorCell n hdp hd2 hp2)
        refine ⟨⟨hdvd, Or.inl ha, Or.inl hb⟩, fun h ↦ ?_, fun h ↦ ?_⟩
        · exact hdisj2p hp_cell (h.symm ▸ ha)
        · exact hdisj2p hp_cell (h.symm ▸ hb)
  have hwithp :
      ((gcdPairSubSet n (zmodZeroDivisorFinset n)).filter (fun q ↦ (p : ZMod n) ∈ q)).card = p := by
    have heq :
        (gcdPairSubSet n (zmodZeroDivisorFinset n)).filter (fun q ↦ (p : ZMod n) ∈ q) =
          (zmodZeroDivisorFinset n).image (fun x ↦ s((p : ZMod n), x)) := by
      ext q
      induction q using Sym2.ind with
      | _ a b =>
        simp only [Finset.mem_filter, mk_mem_gcdPairSubSet_iff, Sym2.mem_iff, Finset.mem_image,
          Sym2.eq_iff]
        constructor
        · rintro ⟨⟨_, ha, hb⟩, rfl | rfl⟩
          · exact ⟨b, hb, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨a, ha, Or.inr ⟨rfl, rfl⟩⟩
        · rintro ⟨x, hx, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
          · refine ⟨⟨?_, ?_, hx⟩, Or.inl rfl⟩
            · exact Nat.dvd_trans (Nat.gcd_dvd_left _ _)
                (by rw [ZMod.val_natCast_of_lt hp_lt]; exact dvd_mul_left p 2)
            · rw [hzd_eq]; simp
          · refine ⟨⟨?_, hx, ?_⟩, Or.inr rfl⟩
            · exact Nat.dvd_trans (Nat.gcd_dvd_right _ _)
                (by rw [ZMod.val_natCast_of_lt hp_lt]; exact dvd_mul_left p 2)
            · rw [hzd_eq]; simp
    have hinj : Set.InjOn (fun x : ZMod n ↦ s((p : ZMod n), x)) (zmodZeroDivisorFinset n) := by
      intro x₁ _ x₂ _ heq'
      rcases Sym2.eq_iff.mp heq' with ⟨_, h⟩ | ⟨h1, h2⟩
      · exact h
      · exact h2.trans h1
    rw [heq, Finset.card_image_of_injOn hinj, hzd_eq, Finset.card_union_of_disjoint,
      hcell_2_card, Finset.card_singleton]
    · omega
    · rw [← hcell_p]
      exact pairwiseDisjoint_zeroDivisorCell n hd2 hdp hp2.symm
  have hgroup1 : (gcdPairSubSet n (zeroDivisorCell n 2)).card = (gcdPairSet p).card - 1 := by
    have h1 := card_gcdPairSubSet_zeroDivisorCell n hd2
    have : NeZero (n / 2) := neZero_div_of_mem_nontrivialDivisors hd2
    rw [h1, card_gcdPairSubSet_zmodUnitFinset_congr hdiv_2, card_gcdPairSubSet_prime_units hp]
  rw [hnotp, hgroup1, hwithp]
  have hnu_p_pos : 1 ≤ (gcdPairSet p).card := by
    rw [card_gcdPairSet_prime p hp]; omega
  omega

private lemma gcd_two_mul_prime_three_mul {p r : ℕ} (hp : p.Prime) (hp3 : p ≠ 3)
    (hr1 : 1 ≤ r) (hrp : r < p) :
    Nat.gcd (2 * p) (r * 3) = Nat.gcd 2 r := by
  have hc1 : Nat.Coprime (2 * p) 3 :=
    Nat.Coprime.mul_left (by decide)
      (hp.coprime_iff_not_dvd.mpr fun h3p ↦
        hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h3p))
  have hc2 : Nat.Coprime p r :=
    hp.coprime_iff_not_dvd.mpr fun hpr ↦ Nat.not_dvd_of_pos_of_lt (by omega) hrp hpr
  calc
    Nat.gcd (2 * p) (r * 3) = Nat.gcd (3 * r) (2 * p) := by
      rw [Nat.gcd_comm, Nat.mul_comm r 3]
    _ = Nat.gcd r (2 * p) := hc1.symm.gcd_mul_left_cancel r
    _ = Nat.gcd (p * 2) r := by rw [Nat.gcd_comm, Nat.mul_comm 2 p]
    _ = Nat.gcd 2 r := hc2.gcd_mul_left_cancel 2

private lemma card_gcdPairSubSet_zeroDivisor_six_formula :
    (gcdPairSubSet (3 * 2) (zmodZeroDivisorFinset (3 * 2))).card =
      (gcdPairSet 2).card + 2 + 2 / 2 := by
  decide

/-- Exact count for $|\nu_{3p, Z(\mathbb{Z}_{3p})}|$ when $p \neq 3$ is prime (Corollary 3.8(2)):
$$|\nu_{3p, Z(\mathbb{Z}_{3p})}| = |\nu_p| + p + \left\lceil\frac{p-1}{2}\right\rceil.$$ -/
theorem card_gcdPairSubSet_zeroDivisor_three_mul_prime (p : ℕ) (hp : p.Prime) (hp3 : p ≠ 3) :
    have : NeZero (3 * p) := ⟨Nat.mul_ne_zero (by decide) hp.ne_zero⟩
    have : NeZero p := ⟨hp.ne_zero⟩
    (gcdPairSubSet (3 * p) (zmodZeroDivisorFinset (3 * p))).card =
      (gcdPairSet p).card + p + ⌈((p : ℚ) - 1) / 2⌉₊ := by
  dsimp only
  have : NeZero (3 * p) := ⟨Nat.mul_ne_zero (by decide) hp.ne_zero⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [ceil_sub_one_div_two_eq hp]
  rcases hp.eq_two_or_odd with rfl | hodd
  · exact card_gcdPairSubSet_zeroDivisor_six_formula
  · let n := 3 * p
    have hp2 : 2 ≤ p := hp.two_le
    have hd3 : 3 ∈ nontrivialDivisors n :=
      mem_nontrivialDivisors_iff.mpr
        ⟨dvd_mul_right 3 p, NeZero.ne n, by decide, fun h ↦ by have : 3 * p = 3 := h.symm; omega⟩
    have hdp : p ∈ nontrivialDivisors n :=
      mem_nontrivialDivisors_iff.mpr
        ⟨dvd_mul_left p 3, NeZero.ne n, hp.ne_one, fun h ↦ by have : 3 * p = p := h.symm; omega⟩
    have hdiv_3 : n / 3 = p := Nat.mul_div_cancel_left p (by decide)
    have hdiv_p : n / p = 3 := Nat.mul_div_cancel 3 hp.pos
    have hcell_p : zeroDivisorCell n p = {(p : ZMod n), ((2 * p : ℕ) : ZMod n)} := by
      ext x
      rw [mem_zeroDivisorCell_iff_exists_mul hdp, Finset.mem_insert, Finset.mem_singleton, hdiv_p]
      constructor
      · rintro ⟨r, hr1, hr3, rfl, _⟩
        have hr_or : r = 1 ∨ r = 2 := by omega
        rcases hr_or with rfl | rfl
        · left; simp
        · right; rfl
      · rintro (rfl | rfl)
        · refine ⟨1, le_rfl, by decide, by simp, ?_⟩
          simp [n]
        · refine ⟨2, by decide, by decide, rfl, ?_⟩
          dsimp [n]
          rw [Nat.mul_comm 2 p, Nat.mul_comm 3 p, Nat.gcd_mul_left,
            (by decide : Nat.gcd 2 3 = 1), Nat.mul_one]
    have hp_lt : p < n := by dsimp [n]; omega
    have h2p_lt : 2 * p < n := by dsimp [n]; omega
    have hzd_eq :
        zmodZeroDivisorFinset n =
          zeroDivisorCell n 3 ∪ {(p : ZMod n), ((2 * p : ℕ) : ZMod n)} := by
      rw [← biUnion_zeroDivisorCell_eq_zmodZeroDivisorFinset, ← hcell_p]
      ext x
      simp only [Finset.mem_biUnion, mem_nontrivialDivisors_iff, Finset.mem_union]
      constructor
      · rintro ⟨d, ⟨hdvd, _, hd1, _⟩, hx⟩
        have hd_or : d = 3 ∨ d = p := by
          rcases Nat.dvd_mul.mp hdvd with ⟨a, b, ha, hb, rfl⟩
          rcases Nat.prime_three.eq_one_or_self_of_dvd a ha with rfl | rfl
          · rcases hp.eq_one_or_self_of_dvd b hb with rfl | hbp
            · exact absurd rfl hd1
            · exact Or.inr (by rw [one_mul, hbp])
          · rcases hp.eq_one_or_self_of_dvd b hb with rfl | hbp
            · exact Or.inl (mul_one 3)
            · exfalso
              have := Nat.le_of_dvd (NeZero.pos n) hdvd
              dsimp [n] at this
              omega
        rcases hd_or with rfl | rfl
        · exact Or.inl hx
        · exact Or.inr hx
      · rintro (hx | hx)
        · exact ⟨3, mem_nontrivialDivisors_iff.mp hd3, hx⟩
        · exact ⟨p, mem_nontrivialDivisors_iff.mp hdp, hx⟩
    have hmem3 : ∀ r, 1 ≤ r → r < p → ((3 * r : ℕ) : ZMod n) ∈ zeroDivisorCell n 3 := by
      intro r hr1 hrp
      rw [mem_zeroDivisorCell_iff_exists_mul hd3]
      refine ⟨r, hr1, by rwa [hdiv_3], by rw [Nat.mul_comm 3 r], ?_⟩
      have hcop : Nat.Coprime r p := (hp.coprime_iff_not_dvd.mpr fun hpr ↦
        Nat.not_dvd_of_pos_of_lt (by omega) hrp hpr).symm
      calc
        Nat.gcd (r * 3) (3 * p) = Nat.gcd (r * 3) (p * 3) := by rw [Nat.mul_comm 3 p]
        _ = Nat.gcd r p * 3 := Nat.gcd_mul_right r 3 p
        _ = 3 := by rw [hcop.gcd_eq_one, one_mul]
    have hsplit :=
      (Finset.card_filter_add_card_filter_not
        (s := gcdPairSubSet n (zmodZeroDivisorFinset n))
        (p := fun q ↦ (p : ZMod n) ∈ q ∨ ((2 * p : ℕ) : ZMod n) ∈ q)).symm
    rw [hsplit, Nat.add_comm]
    have hgroup1 :
        (gcdPairSubSet n (zmodZeroDivisorFinset n)).filter
          (fun q ↦ ¬ ((p : ZMod n) ∈ q ∨ ((2 * p : ℕ) : ZMod n) ∈ q)) =
        gcdPairSubSet n (zeroDivisorCell n 3) := by
      ext q
      induction q using Sym2.ind with
      | _ a b =>
        simp only [Finset.mem_filter, mk_mem_gcdPairSubSet_iff, Sym2.mem_iff, not_or, hzd_eq,
          Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨hdvd, ha, hb⟩, ⟨ha1, hb1⟩, ⟨ha2, hb2⟩⟩
          exact ⟨hdvd,
            ha.resolve_right (by simp only [Ne.symm ha1, Ne.symm ha2, or_self, not_false_eq_true]),
            hb.resolve_right (by simp only [Ne.symm hb1, Ne.symm hb2, or_self, not_false_eq_true])⟩
        · rintro ⟨hdvd, ha, hb⟩
          have hdisj3p :=
            Finset.disjoint_left.mp (pairwiseDisjoint_zeroDivisorCell n hd3 hdp hp3.symm)
          refine ⟨⟨hdvd, Or.inl ha, Or.inl hb⟩, ⟨fun h ↦ ?_, fun h ↦ ?_⟩, ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩
          · exact hdisj3p (h ▸ ha) (by rw [hcell_p]; simp)
          · exact hdisj3p (h ▸ hb) (by rw [hcell_p]; simp)
          · exact hdisj3p (h ▸ ha) (by rw [hcell_p]; simp)
          · exact hdisj3p (h ▸ hb) (by rw [hcell_p]; simp)
    have hgroup1_card : (gcdPairSubSet n (zeroDivisorCell n 3)).card = (gcdPairSet p).card - 1 := by
      have h1 := card_gcdPairSubSet_zeroDivisorCell n hd3
      have : NeZero (n / 3) := neZero_div_of_mem_nontrivialDivisors hd3
      rw [h1, card_gcdPairSubSet_zmodUnitFinset_congr hdiv_3, card_gcdPairSubSet_prime_units hp]
    let G_p := (zeroDivisorCell n 3).image (fun x ↦ s((p : ZMod n), x))
    let G_2p := ((Finset.Ico 1 p).filter Odd).image
      (fun r ↦ s(((2 * p : ℕ) : ZMod n), ((3 * r : ℕ) : ZMod n)))
    let G_self : Finset (Sym2 (ZMod n)) :=
      {s((p : ZMod n), (p : ZMod n)), s((p : ZMod n), ((2 * p : ℕ) : ZMod n))}
    have hgroup2_eq :
        (gcdPairSubSet n (zmodZeroDivisorFinset n)).filter
          (fun q ↦ (p : ZMod n) ∈ q ∨ ((2 * p : ℕ) : ZMod n) ∈ q) =
        G_p ∪ G_2p ∪ G_self := by
      have hfwd : ∀ a b : ZMod n,
          Nat.gcd a.val b.val ∣ n → a ∈ zmodZeroDivisorFinset n → b ∈ zmodZeroDivisorFinset n →
          (a = (p : ZMod n) ∨ a = ((2 * p : ℕ) : ZMod n)) → s(a, b) ∈ G_p ∪ G_2p ∪ G_self := by
        intro a b hdvd _ hb hor
        simp only [Finset.mem_union, G_p, G_2p, G_self, Finset.mem_image, Finset.mem_insert,
          Finset.mem_singleton, Sym2.eq_iff, Finset.mem_filter, Finset.mem_Ico]
        rcases hor with rfl | rfl
        · rw [hzd_eq, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hb
          rcases hb with hb3 | rfl | rfl
          · exact Or.inl (Or.inl ⟨b, hb3, Or.inl ⟨rfl, rfl⟩⟩)
          · exact Or.inr (Or.inl (Or.inl ⟨rfl, rfl⟩))
          · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
        · rw [hzd_eq, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hb
          rcases hb with hb3 | rfl | rfl
          · obtain ⟨r, hr1, hrp, rfl, _⟩ := (mem_zeroDivisorCell_iff_exists_mul hd3).mp hb3
            rw [hdiv_3] at hrp
            have hr3_lt : r * 3 < n := by dsimp [n]; nlinarith
            rw [ZMod.val_natCast_of_lt h2p_lt, ZMod.val_natCast_of_lt hr3_lt,
              gcd_two_mul_prime_three_mul hp hp3 hr1 hrp] at hdvd
            have hrodd : Odd r := by
              rw [Nat.odd_iff]; by_contra hev
              have hr2 : 2 ∣ r := by omega
              rw [Nat.gcd_eq_left hr2] at hdvd; dsimp [n] at hdvd; omega
            exact Or.inl
              (Or.inr ⟨r, ⟨⟨hr1, hrp⟩, hrodd⟩, Or.inl ⟨rfl, by rw [Nat.mul_comm 3 r]⟩⟩)
          · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
          · exfalso
            rw [ZMod.val_natCast_of_lt h2p_lt, Nat.gcd_self] at hdvd
            obtain ⟨k, hk⟩ := hdvd
            have : 3 = 2 * k :=
              Nat.eq_of_mul_eq_mul_right hp.pos (by dsimp [n] at hk; linarith)
            omega
      ext q
      induction q using Sym2.ind with
      | _ a b =>
        simp only [Finset.mem_filter, mk_mem_gcdPairSubSet_iff, Sym2.mem_iff]
        constructor
        · rintro ⟨⟨hdvd, ha, hb⟩, (rfl | rfl) | (rfl | rfl)⟩
          · exact hfwd _ b hdvd ha hb (Or.inl rfl)
          · rw [Sym2.eq_swap]; exact hfwd _ a (Nat.gcd_comm _ _ ▸ hdvd) hb ha (Or.inl rfl)
          · exact hfwd _ b hdvd ha hb (Or.inr rfl)
          · rw [Sym2.eq_swap]; exact hfwd _ a (Nat.gcd_comm _ _ ▸ hdvd) hb ha (Or.inr rfl)
        · simp only [Finset.mem_union, G_p, G_2p, G_self, Finset.mem_image, Finset.mem_insert,
            Finset.mem_singleton, Finset.mem_filter, Finset.mem_Ico]
          have hmem_pair : ∀ {x y : ZMod n}, Nat.gcd x.val y.val ∣ n →
              x ∈ zmodZeroDivisorFinset n → y ∈ zmodZeroDivisorFinset n →
              ((p : ZMod n) = x ∨ (p : ZMod n) = y) ∨
                (((2 * p : ℕ) : ZMod n) = x ∨ ((2 * p : ℕ) : ZMod n) = y) →
              s(x, y) = s(a, b) →
              (Nat.gcd a.val b.val ∣ n ∧ a ∈ zmodZeroDivisorFinset n ∧
                b ∈ zmodZeroDivisorFinset n) ∧
              (((p : ZMod n) = a ∨ (p : ZMod n) = b) ∨
                (((2 * p : ℕ) : ZMod n) = a ∨ ((2 * p : ℕ) : ZMod n) = b)) := by
            intro x y hdvd hx hy hor heq
            rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨⟨hdvd, hx, hy⟩, hor⟩
            · exact ⟨⟨Nat.gcd_comm _ _ ▸ hdvd, hy, hx⟩,
                hor.imp Or.symm Or.symm⟩
          rintro ((⟨x, hx, heq⟩ | ⟨r, ⟨⟨hr1, hrp⟩, hrodd⟩, heq⟩) | (heq | heq))
          · refine hmem_pair ?_ (by rw [hzd_eq]; simp)
              (by rw [hzd_eq]; exact Finset.mem_union_left _ hx) (Or.inl (Or.inl rfl)) heq
            exact Nat.dvd_trans (Nat.gcd_dvd_left _ _)
              (by rw [ZMod.val_natCast_of_lt hp_lt]; exact dvd_mul_left p 3)
          · refine hmem_pair ?_ (by rw [hzd_eq]; simp)
              (by rw [hzd_eq]; exact Finset.mem_union_left _ (hmem3 r hr1 hrp))
              (Or.inr (Or.inl rfl)) heq
            have h3r_lt : 3 * r < n := by dsimp [n]; nlinarith
            have hcop2r : Nat.Coprime 2 r :=
              Nat.prime_two.coprime_iff_not_dvd.mpr (by rw [Nat.odd_iff] at hrodd; omega)
            rw [ZMod.val_natCast_of_lt h2p_lt, ZMod.val_natCast_of_lt h3r_lt, Nat.mul_comm 3 r,
              gcd_two_mul_prime_three_mul hp hp3 hr1 hrp, hcop2r.gcd_eq_one]
            exact one_dvd n
          · refine hmem_pair ?_ (by rw [hzd_eq]; simp) (by rw [hzd_eq]; simp)
              (Or.inl (Or.inl rfl)) heq.symm
            rw [ZMod.val_natCast_of_lt hp_lt, Nat.gcd_self]; exact dvd_mul_left p 3
          · refine hmem_pair ?_ (by rw [hzd_eq]; simp) (by rw [hzd_eq]; simp)
              (Or.inl (Or.inl rfl)) heq.symm
            rw [ZMod.val_natCast_of_lt hp_lt, ZMod.val_natCast_of_lt h2p_lt,
              Nat.gcd_eq_left (dvd_mul_left p 2)]; exact dvd_mul_left p 3
    have hGp_card : G_p.card = p - 1 := by
      have hinj : Set.InjOn (fun x : ZMod n ↦ s((p : ZMod n), x)) (zeroDivisorCell n 3) := by
        intro x₁ _ x₂ _ heq'
        rcases Sym2.eq_iff.mp heq' with ⟨_, h⟩ | ⟨h1, h2⟩
        · exact h
        · exact h2.trans h1
      rw [Finset.card_image_of_injOn hinj]
      exact card_zeroDivisorCell_of_prime hd3 hdiv_3 hp
    have hG2p_card : G_2p.card = p / 2 := by
      have hinj :
          Set.InjOn (fun r : ℕ ↦ s(((2 * p : ℕ) : ZMod n), ((3 * r : ℕ) : ZMod n)))
            ((Finset.Ico 1 p).filter Odd) := by
        intro r₁ hr₁ r₂ hr₂ heq'
        obtain ⟨_, hr1p⟩ := Finset.mem_Ico.mp (Finset.mem_filter.mp hr₁).1
        obtain ⟨_, hr2p⟩ := Finset.mem_Ico.mp (Finset.mem_filter.mp hr₂).1
        have h3r1 : 3 * r₁ < n := by dsimp [n]; nlinarith
        have h3r2 : 3 * r₂ < n := by dsimp [n]; nlinarith
        rcases Sym2.eq_iff.mp heq' with ⟨_, h2⟩ | ⟨h1, _⟩
        · have hv := congrArg ZMod.val h2
          rw [ZMod.val_natCast_of_lt h3r1, ZMod.val_natCast_of_lt h3r2] at hv; omega
        · exfalso
          have hv := congrArg ZMod.val h1
          rw [ZMod.val_natCast_of_lt h2p_lt, ZMod.val_natCast_of_lt h3r2] at hv
          have hrodd2 := Nat.odd_iff.mp (Finset.mem_filter.mp hr₂).2
          omega
      rw [Finset.card_image_of_injOn hinj]
      have hcard_bij : ((Finset.Ico 1 p).filter Odd).card = (Finset.range (p / 2)).card := by
        refine Finset.card_bij (s := (Finset.Ico 1 p).filter Odd) (t := Finset.range (p / 2))
          (fun r _ ↦ r / 2) ?_ ?_ ?_
        · intro r hr
          obtain ⟨_, hrp⟩ := Finset.mem_Ico.mp (Finset.mem_filter.mp hr).1
          have hrodd := Nat.odd_iff.mp (Finset.mem_filter.mp hr).2
          exact Finset.mem_range.mpr (by omega)
        · intro r₁ hr₁ r₂ hr₂ heq'
          have hrodd1 := Nat.odd_iff.mp (Finset.mem_filter.mp hr₁).2
          have hrodd2 := Nat.odd_iff.mp (Finset.mem_filter.mp hr₂).2
          omega
        · intro m hm
          have hmp : m < p / 2 := Finset.mem_range.mp hm
          refine ⟨2 * m + 1, ?_, by omega⟩
          simp only [Finset.mem_filter, Finset.mem_Ico, Nat.odd_iff]
          omega
      rw [hcard_bij, Finset.card_range]
    have hGself_card : G_self.card = 2 := by
      rw [Finset.card_pair]
      intro heq'
      rcases Sym2.eq_iff.mp heq' with ⟨_, h⟩ | ⟨h, _⟩ <;>
        (have hv := congrArg ZMod.val h;
         rw [ZMod.val_natCast_of_lt hp_lt, ZMod.val_natCast_of_lt h2p_lt] at hv; omega)
    have hdisj_Gp_G2p : Disjoint G_p G_2p := by
      refine Finset.disjoint_left.mpr fun s hs1 hs2 ↦ ?_
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hs1
      obtain ⟨r, hr, heq'⟩ := Finset.mem_image.mp hs2
      obtain ⟨hr1, hrp⟩ := Finset.mem_Ico.mp (Finset.mem_filter.mp hr).1
      rcases Sym2.eq_iff.mp heq' with ⟨h1, _⟩ | ⟨_, h2⟩
      · have hv := congrArg ZMod.val h1
        rw [ZMod.val_natCast_of_lt hp_lt, ZMod.val_natCast_of_lt h2p_lt] at hv; omega
      · exact Finset.disjoint_left.mp (pairwiseDisjoint_zeroDivisorCell n hd3 hdp hp3.symm)
          (hmem3 r hr1 hrp) (by rw [hcell_p]; simp [h2])
    have hdisj_12_self : Disjoint (G_p ∪ G_2p) G_self := by
      refine Finset.disjoint_left.mpr fun s hs1 hs2 ↦ ?_
      have hhas3 : ∃ z ∈ s, z ∈ zeroDivisorCell n 3 := by
        rcases Finset.mem_union.mp hs1 with h1 | h2
        · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h1
          exact ⟨x, Sym2.mem_mk_right _ _, hx⟩
        · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp h2
          obtain ⟨hr1, hrp⟩ := Finset.mem_Ico.mp (Finset.mem_filter.mp hr).1
          exact ⟨((3 * r : ℕ) : ZMod n), Sym2.mem_mk_right _ _, hmem3 r hr1 hrp⟩
      obtain ⟨z, hzs, hz3⟩ := hhas3
      have hzp : z ∈ zeroDivisorCell n p := by
        rw [hcell_p]
        simp only [G_self, Finset.mem_insert, Finset.mem_singleton] at hs2
        rcases hs2 with rfl | rfl <;> rcases Sym2.mem_iff.mp hzs with rfl | rfl <;> simp
      exact Finset.disjoint_left.mp (pairwiseDisjoint_zeroDivisorCell n hd3 hdp hp3.symm) hz3 hzp
    rw [hgroup1, hgroup1_card, hgroup2_eq, Finset.card_union_of_disjoint hdisj_12_self,
      Finset.card_union_of_disjoint hdisj_Gp_G2p, hGp_card, hG2p_card, hGself_card]
    have hnu_p_pos : 1 ≤ (gcdPairSet p).card := by
      rw [card_gcdPairSet_prime p hp]; omega
    omega

/-- Example 3.9: $|\nu_{6, Z(\mathbb{Z}_6)}| = 5$. -/
theorem card_gcdPairSubSet_zeroDivisor_six :
    (gcdPairSubSet 6 (zmodZeroDivisorFinset 6)).card = 5 := by decide

/-- Explicit $Z(\mathbb{Z}_6) = \{2, 3, 4\}$ and numerical checks from Example 3.9. -/
theorem zmodZeroDivisorFinset_six_example :
    zmodZeroDivisorFinset 6 = ({2, 3, 4} : Finset (ZMod 6)) ∧
      (gcdPairSubSet 6 (zmodZeroDivisorFinset 6)).card = (gcdPairSet 3).card + 3 - 1 ∧
      (gcdPairSubSet 6 (zmodZeroDivisorFinset 6)).card =
        (gcdPairSet 2).card + 2 + ⌈((2 : ℚ) - 1) / 2⌉₊ := by
  refine ⟨by decide, by decide, ?_⟩
  rw [ceil_half_eq_one]
  decide

private lemma card_gcdPairSet_filter_zero_mem {p k : ℕ} (hp : p.Prime) :
    have : NeZero (p ^ (k - 1)) := ⟨pow_ne_zero (k - 1) hp.ne_zero⟩
    ((gcdPairSet (p ^ (k - 1))).filter (fun q ↦ (0 : ZMod (p ^ (k - 1))) ∈ q)).card = k - 1 := by
  dsimp only
  have : NeZero (p ^ (k - 1)) := ⟨pow_ne_zero (k - 1) hp.ne_zero⟩
  let m := p ^ (k - 1)
  suffices h :
      ((gcdPairSet m).filter (fun q ↦ (0 : ZMod m) ∈ q)).card = (Finset.range (k - 1)).card by
    simpa [m] using h
  refine Finset.card_bij
    (s := (gcdPairSet m).filter (fun q ↦ (0 : ZMod m) ∈ q)) (t := Finset.range (k - 1))
    (fun q _ ↦ Sym2.lift ⟨fun (a b : ZMod m) ↦ a.val + b.val,
      fun a b ↦ Nat.add_comm a.val b.val⟩ q |>.factorization p) ?_ ?_ ?_
  · intro q hq; induction q using Sym2.ind with
    | _ r s =>
      simp only [Finset.mem_filter, mk_mem_gcdPairSet_iff, Sym2.mem_iff, Sym2.lift_mk] at hq ⊢
      have hfac_lt : ∀ {a b : ZMod m}, Nat.gcd a.val b.val ∣ m → a = 0 →
          (a.val + b.val).factorization p < k - 1 := by
        rintro a b hdvd rfl
        simp only [ZMod.val_zero, zero_add, Nat.gcd_zero_left] at hdvd ⊢
        obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow hp).mp hdvd
        have hjlt : j < k - 1 := (Nat.pow_lt_pow_iff_right hp.one_lt).mp (hj ▸ ZMod.val_lt b)
        rw [hj, Nat.Prime.factorization_pow hp]; simp [hjlt]
      rcases hq.2 with rfl | rfl
      · exact Finset.mem_range.mpr (hfac_lt hq.1 rfl)
      · rw [Nat.add_comm]
        exact Finset.mem_range.mpr (hfac_lt (Nat.gcd_comm _ _ ▸ hq.1) rfl)
  · intro q₁ hq₁ q₂ hq₂ heq; induction q₁ using Sym2.ind with
    | _ r₁ s₁ => induction q₂ using Sym2.ind with
      | _ r₂ s₂ =>
        simp only [Finset.mem_filter, mk_mem_gcdPairSet_iff, Sym2.mem_iff] at hq₁ hq₂
        have get_pow_left : ∀ {a b : ZMod m}, Nat.gcd a.val b.val ∣ m → a = 0 →
            ∃ j < k - 1, s(a, b) = s(0, ((p ^ j : ℕ) : ZMod m)) := by
          rintro a b hdvd rfl
          simp only [ZMod.val_zero, Nat.gcd_zero_left] at hdvd
          obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow hp).mp hdvd
          have hjlt : j < k - 1 := (Nat.pow_lt_pow_iff_right hp.one_lt).mp (hj ▸ ZMod.val_lt b)
          refine ⟨j, hjlt, ?_⟩; congr 1
          exact ZMod.val_injective m (by rw [hj, ZMod.val_natCast_of_lt (hj ▸ ZMod.val_lt b)])
        have get_pow : ∀ {a b : ZMod m}, Nat.gcd a.val b.val ∣ m → a = 0 ∨ b = 0 →
            ∃ j < k - 1, s(a, b) = s(0, ((p ^ j : ℕ) : ZMod m)) := by
          intro a b hdvd hor; rcases hor with rfl | rfl
          · exact get_pow_left hdvd rfl
          · obtain ⟨j, hj, hseq⟩ := get_pow_left (Nat.gcd_comm _ _ ▸ hdvd) rfl
            exact ⟨j, hj, Sym2.eq_swap.trans hseq⟩
        obtain ⟨j₁, hj₁, hq₁_eq⟩ := get_pow hq₁.1 (hq₁.2.imp Eq.symm Eq.symm)
        obtain ⟨j₂, hj₂, hq₂_eq⟩ := get_pow hq₂.1 (hq₂.2.imp Eq.symm Eq.symm)
        rw [hq₁_eq, hq₂_eq] at heq ⊢
        have hj1_lt : p ^ j₁ < m := Nat.pow_lt_pow_right hp.one_lt hj₁
        have hj2_lt : p ^ j₂ < m := Nat.pow_lt_pow_right hp.one_lt hj₂
        simp only [Sym2.lift_mk, ZMod.val_zero, zero_add, ZMod.val_natCast_of_lt hj1_lt,
          ZMod.val_natCast_of_lt hj2_lt, Nat.Prime.factorization_pow hp,
          Finsupp.single_eq_same] at heq
        rw [heq]
  · intro j hj
    have hjlt : j < k - 1 := Finset.mem_range.mp hj
    have hpj_lt : p ^ j < m := Nat.pow_lt_pow_right hp.one_lt hjlt
    refine ⟨s(0, ((p ^ j : ℕ) : ZMod m)), ?_, ?_⟩
    · rw [Finset.mem_filter, mk_mem_gcdPairSet_iff, Sym2.mem_iff]
      simp only [ZMod.val_zero, Nat.gcd_zero_left, ZMod.val_natCast_of_lt hpj_lt]
      exact ⟨pow_dvd_pow p (by omega), Or.inl trivial⟩
    · simp only [Sym2.lift_mk, ZMod.val_zero, zero_add, ZMod.val_natCast_of_lt hpj_lt,
        Nat.Prime.factorization_pow hp, Finsupp.single_eq_same]

/-- For any prime $p$ and integer $k \ge 2$, $|\nu_{p^{k-1}}| \ge k$, ensuring that
$|\nu_{p^{k-1}}| - k + 1$ in Corollary 3.10 involves no natural-number subtraction truncation. -/
lemma k_le_card_gcdPairSet_prime_pow (p k : ℕ) (hp : p.Prime) (hk : 2 ≤ k) :
    have : NeZero (p ^ (k - 1)) := ⟨pow_ne_zero (k - 1) hp.ne_zero⟩
    k ≤ (gcdPairSet (p ^ (k - 1))).card := by
  dsimp only
  have : NeZero (p ^ (k - 1)) := ⟨pow_ne_zero (k - 1) hp.ne_zero⟩
  let m := p ^ (k - 1)
  have hm2 : 2 ≤ m := by
    calc
      2 ≤ p ^ 1 := by simpa using hp.two_le
      _ ≤ p ^ (k - 1) := Nat.pow_le_pow_right hp.pos (by omega)
  have h1val : ((1 : ZMod m)).val = 1 := by
    simpa using ZMod.val_natCast_of_lt (n := m) (a := 1) (by omega)
  have h10 : (1 : ZMod m) ≠ 0 := by
    intro h0
    have hv := congrArg ZMod.val h0
    rw [h1val, ZMod.val_zero] at hv
    omega
  have hsub : insert s((1 : ZMod m), 1)
      ((gcdPairSet m).filter (fun q ↦ (0 : ZMod m) ∈ q)) ⊆ gcdPairSet m := by
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hq'
    · rw [mk_mem_gcdPairSet_iff]
      simp [h1val]
    · exact (Finset.mem_filter.mp hq').1
  have hnotmem : s((1 : ZMod m), 1) ∉
      (gcdPairSet m).filter (fun q ↦ (0 : ZMod m) ∈ q) := by
    simp [h10.symm]
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hnotmem, card_gcdPairSet_filter_zero_mem hp] at hcard
  dsimp only [m] at hcard
  omega

/-- Exact count for $|\nu_{p^k, Z(\mathbb{Z}_{p^k})}|$ when $p$ is prime and $k \ge 2$
(Corollary 3.10):
$$|\nu_{p^k, Z(\mathbb{Z}_{p^k})}| = |\nu_{p^{k-1}}| - k + 1.$$ -/
theorem card_gcdPairSubSet_zeroDivisor_prime_pow (p k : ℕ) (hp : p.Prime) (hk : 2 ≤ k) :
    have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
    have : NeZero (p ^ (k - 1)) := ⟨pow_ne_zero (k - 1) hp.ne_zero⟩
    (gcdPairSubSet (p ^ k) (zmodZeroDivisorFinset (p ^ k))).card =
      (gcdPairSet (p ^ (k - 1))).card + 1 - k := by
  dsimp only; have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  have : NeZero (p ^ (k - 1)) := ⟨pow_ne_zero (k - 1) hp.ne_zero⟩
  let m := p ^ (k - 1)
  have hpk : p ^ k = m * p := by
    have hk_eq : k = (k - 1) + 1 := by omega
    conv_lhs => rw [hk_eq, pow_succ]
  let φ : ZMod m → ZMod (p ^ k) := fun r ↦ ((r.val * p : ℕ) : ZMod (p ^ k))
  have hφ_val : ∀ r : ZMod m, (φ r).val = r.val * p := by
    intro r; apply ZMod.val_natCast_of_lt
    have hr : r.val < m := ZMod.val_lt r; rw [hpk]; exact Nat.mul_lt_mul_of_pos_right hr hp.pos
  have hφ_inj : Function.Injective φ := by
    intro r₁ r₂ heq; have := congrArg ZMod.val heq; rw [hφ_val, hφ_val] at this
    exact ZMod.val_injective m (Nat.eq_of_mul_eq_mul_right hp.pos this)
  have hφ_mem : ∀ r : ZMod m, φ r ∈ zmodZeroDivisorFinset (p ^ k) ↔ r ≠ 0 := by
    intro r; rw [mem_zmodZeroDivisorFinset_iff_not_coprime, hφ_val, Nat.Coprime]
    constructor
    · rintro ⟨h0, _⟩ hr0; apply h0; apply ZMod.val_injective (p ^ k)
      rw [hφ_val, hr0, ZMod.val_zero, zero_mul, ZMod.val_zero]
    · intro hr0; refine ⟨?_, ?_⟩
      · intro h0; have := congrArg ZMod.val h0; rw [hφ_val, ZMod.val_zero] at this
        have hrval0 : r.val = 0 := (mul_eq_zero.mp this).resolve_right hp.ne_zero
        exact hr0 (ZMod.val_injective m (hrval0.trans ZMod.val_zero.symm))
      · have hpdvd : p ∣ Nat.gcd (r.val * p) (p ^ k) :=
          Nat.dvd_gcd (dvd_mul_left p r.val) (dvd_pow_self p (by omega))
        intro h1; rw [h1] at hpdvd; exact hp.not_dvd_one hpdvd
  let nonZeroPairs := gcdPairSubSet m (Finset.univ.erase 0)
  have hbij : (gcdPairSubSet (p ^ k) (zmodZeroDivisorFinset (p ^ k))).card = nonZeroPairs.card := by
    refine Eq.symm (Finset.card_bij (s := nonZeroPairs) (fun q _ ↦ Sym2.map φ q) ?_ ?_ ?_)
    · intro q hq; induction q using Sym2.ind with
      | _ r s =>
        rw [mk_mem_gcdPairSubSet_iff] at hq; rw [Sym2.map_mk, mk_mem_gcdPairSubSet_iff]
        obtain ⟨hdvd, hr, hs⟩ := hq; rw [Finset.mem_erase] at hr hs
        refine ⟨?_, (hφ_mem r).mpr hr.1, (hφ_mem s).mpr hs.1⟩
        rw [hφ_val, hφ_val, hpk, Nat.mul_comm r.val p, Nat.mul_comm s.val p, Nat.mul_comm m p,
          Nat.gcd_mul_left]; exact Nat.mul_dvd_mul_left p hdvd
    · intro q₁ _ q₂ _ heq; exact Sym2.map.injective hφ_inj heq
    · intro q hq; induction q using Sym2.ind with
      | _ a b =>
        rw [mk_mem_gcdPairSubSet_iff] at hq; obtain ⟨hdvd, ha, hb⟩ := hq
        have hp_of_zd : ∀ x ∈ zmodZeroDivisorFinset (p ^ k), p ∣ x.val := by
          intro x hx
          have hx' := mem_zmodZeroDivisorFinset_iff_not_coprime.mp hx; rw [Nat.Coprime] at hx'
          obtain ⟨j, _, hgcd⟩ := (Nat.dvd_prime_pow hp).mp (Nat.gcd_dvd_right x.val (p ^ k))
          rcases Nat.eq_zero_or_pos j with rfl | hj
          · simp [hgcd] at hx'
          · exact dvd_trans (by rw [hgcd]; exact dvd_pow_self p (by omega))
              (Nat.gcd_dvd_left x.val (p ^ k))
        obtain ⟨ra, hra⟩ := hp_of_zd a ha; obtain ⟨rb, hrb⟩ := hp_of_zd b hb
        have hralt : ra < m := by have := ZMod.val_lt a; rw [hra, hpk] at this; nlinarith [hp.pos]
        have hrblt : rb < m := by have := ZMod.val_lt b; rw [hrb, hpk] at this; nlinarith [hp.pos]
        let r : ZMod m := (ra : ZMod m); let s : ZMod m := (rb : ZMod m)
        have hφr : φ r = a := by
          apply ZMod.val_injective (p ^ k)
          rw [hφ_val, ZMod.val_natCast_of_lt hralt, hra, Nat.mul_comm]
        have hφs : φ s = b := by
          apply ZMod.val_injective (p ^ k)
          rw [hφ_val, ZMod.val_natCast_of_lt hrblt, hrb, Nat.mul_comm]
        refine ⟨s(r, s), ?_, by simp [Sym2.map_mk, hφr, hφs]⟩
        rw [mk_mem_gcdPairSubSet_iff]
        refine ⟨?_, Finset.mem_erase.mpr ⟨(hφ_mem r).mp (hφr ▸ ha), Finset.mem_univ _⟩,
          Finset.mem_erase.mpr ⟨(hφ_mem s).mp (hφs ▸ hb), Finset.mem_univ _⟩⟩
        rw [hra, hrb, hpk, Nat.mul_comm m p, Nat.gcd_mul_left] at hdvd
        have hdvd_m := (Nat.mul_dvd_mul_iff_left hp.pos).mp hdvd
        simpa [r, s, ZMod.val_natCast_of_lt hralt, ZMod.val_natCast_of_lt hrblt] using hdvd_m
  rw [hbij]
  have hsplit :=
    (Finset.card_filter_add_card_filter_not
      (s := gcdPairSet m) (p := fun q ↦ (0 : ZMod m) ∈ q)).symm
  have hnon0 : (gcdPairSet m).filter (fun q ↦ ¬ (0 : ZMod m) ∈ q) = nonZeroPairs := by
    ext q; induction q using Sym2.ind with
    | _ r s =>
      simp only [nonZeroPairs, Finset.mem_filter, mk_mem_gcdPairSet_iff, mk_mem_gcdPairSubSet_iff,
        Sym2.mem_iff, not_or, Finset.mem_erase, Finset.mem_univ, and_true]; tauto
  rw [hnon0, card_gcdPairSet_filter_zero_mem hp] at hsplit
  have hnu_m := k_le_card_gcdPairSet_prime_pow p k hp hk
  dsimp only [m] at hsplit hnu_m ⊢
  omega

/-- Specialization of Corollary 3.10 to $k = 1$: $|\nu_{p, Z(\mathbb{Z}_p)}| = 0$ for prime $p$. -/
theorem card_gcdPairSubSet_zeroDivisor_prime (p : ℕ) (hp : p.Prime) :
    have : NeZero p := ⟨hp.ne_zero⟩
    (gcdPairSubSet p (zmodZeroDivisorFinset p)).card = 0 := by
  dsimp only; have : NeZero p := ⟨hp.ne_zero⟩; have : Fact p.Prime := ⟨hp⟩
  rw [zmodZeroDivisorFinset_prime, gcdPairSubSet_empty, Finset.card_empty]

/-- Example 3.11: $|\nu_{8, Z(\mathbb{Z}_8)}| = 5$ and $|\nu_4| = 7$. -/
theorem card_gcdPairSubSet_zeroDivisor_eight_and_four :
    (gcdPairSubSet 8 (zmodZeroDivisorFinset 8)).card = 5 ∧ (gcdPairSet 4).card = 7 := by decide

/-- Integer subtraction form of the prime-power zero-divisor count (free of `ℕ`-truncation). -/
theorem card_gcdPairSubSet_zeroDivisor_prime_pow_int (p k : ℕ) (hp : p.Prime) (hk : 2 ≤ k) :
    have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
    have : NeZero (p ^ (k - 1)) := ⟨pow_ne_zero (k - 1) hp.ne_zero⟩
    ((gcdPairSubSet (p ^ k) (zmodZeroDivisorFinset (p ^ k))).card : ℤ) =
      ((gcdPairSet (p ^ (k - 1))).card : ℤ) - k + 1 := by
  dsimp only; have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  have : NeZero (p ^ (k - 1)) := ⟨pow_ne_zero (k - 1) hp.ne_zero⟩
  have := card_gcdPairSubSet_zeroDivisor_prime_pow p k hp hk
  have := k_le_card_gcdPairSet_prime_pow p k hp hk
  omega

end Papers.arxiv_2206_01847
