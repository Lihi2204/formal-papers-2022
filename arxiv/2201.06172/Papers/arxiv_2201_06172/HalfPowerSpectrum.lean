module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Zhang, H. D. Yan, "On the c-differential
   spectrum of power functions over finite fields", arXiv:2201.06172 (v1),
   https://arxiv.org/abs/2201.06172. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Data.Multiset.Defs
public import Papers.arxiv_2201_06172.Defs
public import Papers.arxiv_2201_06172.HalfPowerImage

import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Data.Fintype.BigOperators
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify
import Papers.arxiv_2201_06172.Lemmas

/-!
# The $(-1)$-Differential Spectrum of $x^{(p^k + 1)/2}$ over Finite Fields

This module formalizes Subsection 4.2 (`Theorem 6` / `poddp+1/2-1` and `Theorem 7` / `poddp+1/2-3`)
of Zhang–Yan (`arXiv:2201.06172v1`) under standard Lean axioms, determining the $(-1)$-differential
uniformity and $(-1)$-differential spectrum of the power function $F(x) = x^{(p^k + 1)/2}$ over
$\mathbb{F}_{p^n}$ for odd primes $p$ when $\gcd(n, k) = 1$ and $2n / \gcd(2n, k)$ is even.

## Main declarations

* `Papers.arxiv_2201_06172.cDiffUniformity_halfPow_neg_one_mod_four_eq_one`,
  `Papers.arxiv_2201_06172.cDiffUniformity_halfPow_neg_one_mod_four_eq_one_of_two_le`,
  `Papers.arxiv_2201_06172.cDiffSpectrumCount_halfPow_neg_one_mod_four_eq_one_of_odd`,
  `Papers.arxiv_2201_06172.cDiffSpectrumCount_halfPow_neg_one_mod_four_eq_one_of_even`,
  `Papers.arxiv_2201_06172.cDiffSpectrum_halfPow_neg_one_mod_four_eq_one_of_odd`,
  `Papers.arxiv_2201_06172.cDiffSpectrum_halfPow_neg_one_mod_four_eq_one_of_even`:
  `Theorem 6` (`poddp+1/2-1`), covering $p \equiv 1 \pmod 4$.
* `Papers.arxiv_2201_06172.cDiffUniformity_halfPow_neg_one_mod_four_eq_three`,
  `Papers.arxiv_2201_06172.cDiffUniformity_halfPow_neg_one_mod_four_eq_three_of_two_le`,
  `Papers.arxiv_2201_06172.cDiffSpectrumCount_halfPow_neg_one_mod_four_eq_three_of_odd`,
  `Papers.arxiv_2201_06172.cDiffSpectrumCount_halfPow_neg_one_mod_four_eq_three_of_even`,
  `Papers.arxiv_2201_06172.cDiffSpectrum_halfPow_neg_one_mod_four_eq_three_of_odd`,
  `Papers.arxiv_2201_06172.cDiffSpectrum_halfPow_neg_one_mod_four_eq_three_of_even`:
  `Theorem 7` (`poddp+1/2-3`), covering $p > 7$ and $p \equiv 3 \pmod 4$.

## Source correspondence

* `arXiv:2201.06172v1`:
  * Section 4.2, Theorem 6 (`poddp+1/2-1`, lines 583–665):
    `cDiffSpectrumCount_halfPow_neg_one_mod_four_eq_one_of_odd`,
    `cDiffSpectrumCount_halfPow_neg_one_mod_four_eq_one_of_even`,
    `cDiffSpectrum_halfPow_neg_one_mod_four_eq_one_of_odd`,
    `cDiffSpectrum_halfPow_neg_one_mod_four_eq_one_of_even`.
  * Section 4.2, Theorem 7 (`poddp+1/2-3`, lines 667–680):
    `cDiffSpectrumCount_halfPow_neg_one_mod_four_eq_three_of_odd`,
    `cDiffSpectrumCount_halfPow_neg_one_mod_four_eq_three_of_even`,
    `cDiffSpectrum_halfPow_neg_one_mod_four_eq_three_of_odd`,
    `cDiffSpectrum_halfPow_neg_one_mod_four_eq_three_of_even`.

## Formalization Notes

None in this module (the $n = 1$ boundary where ${}_{-1}\omega_{(p+1)/2} = 0$ is handled
explicitly alongside $n \ge 2$).
-/

public section

namespace Papers.arxiv_2201_06172

section SpectrumDistribution

private structure HalfPowParams (p n : ℕ) where
  k1 : ℕ
  k2 : ℕ
  c1 : ℕ
  c2 : ℕ
  neg1Mem1 : Bool
  neg1Mem2 : Bool
  hk1_mul : c1 * k1 = 2 * (p ^ n + 1)
  hk2_mul : c2 * k2 = 2 * (p ^ n - 1)
  hnot_four : ¬ (4 ∣ Nat.gcd c1 c2)
  hneg1_1 : neg1Mem1 = true ↔ Even c1
  hneg1_2 : neg1Mem2 = true ↔ Even c2

private lemma cDiffEntry_halfPow_distribution {F : Type*} [Field F] [Finite F] {p n k : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hn : 1 ≤ n) (hq : Nat.card F = p ^ n)
    (P : HalfPowParams p n)
    (hk1 : P.k1 = Nat.gcd (p ^ k + 1) (2 * (p ^ n + 1)))
    (hk2 : P.k2 = Nat.gcd (p ^ k + 1) (2 * (p ^ n - 1))) :
    ∃ (B1 B2 : Finset F),
      (1 : F) ∉ B1 ∧ (-1 : F) ∉ B1 ∧ (1 : F) ∉ B2 ∧ (-1 : F) ∉ B2 ∧ Disjoint B1 B2 ∧
      B1.card = (P.c1 - (if P.neg1Mem1 then 2 else 1)) / 2 ∧
      B2.card = (P.c2 - (if P.neg1Mem2 then 2 else 1)) / 2 ∧
      cDiffEntry (halfPow p k : F → F) (-1) 1 1 = (P.k1 + P.k2) / 4 ∧
      cDiffEntry (halfPow p k : F → F) (-1) 1 (-1) =
        (P.k1 * (if P.neg1Mem1 then 1 else 0) + P.k2 * (if P.neg1Mem2 then 1 else 0)) / 4 ∧
      (∀ b ∈ B1, cDiffEntry (halfPow p k : F → F) (-1) 1 b = P.k1 / 2) ∧
      (∀ b ∈ B2, cDiffEntry (halfPow p k : F → F) (-1) 1 b = P.k2 / 2) ∧
      (∀ b : F, b ≠ 1 → b ≠ -1 → b ∉ B1 → b ∉ B2 →
        cDiffEntry (halfPow p k : F → F) (-1) 1 b = 0) := by
  classical
  let _ := Fintype.ofFinite F
  have hp_odd : Odd p := hp.odd_of_ne_two hp2
  obtain ⟨E, _, _, _, hqE, hsq⟩ := exists_quadratic_extension F hp hp2 hn hq
  let _ := Fintype.ofFinite E
  let _ := Fintype.ofFinite Eˣ
  have hcharF : CharP F p := charP_of_natCard_prime_pow F hp hn hq
  have hcharE : CharP E p := (RingHom.charP_iff_charP (algebraMap F E) p).mp hcharF
  have h2E : (2 : E) ≠ 0 := Ring.two_ne_zero (by rw [ringChar.eq_iff.mpr hcharE]; exact hp2)
  have h1E_ne_neg1 : (1 : Eˣ) ≠ -1 := fun h1 ↦ h2E (by
    have hv : (1 : E) = -1 := congrArg Units.val h1
    have h2' : (2 : E) = 1 - (-1) := by ring
    rw [h2', sub_eq_zero]; exact hv)
  have hinj : Function.Injective (algebraMap F E) := RingHom.injective _
  set S1 : Subgroup Eˣ := unitPowKer Eˣ (2 * (p ^ n + 1))
  set S2 : Subgroup Eˣ := unitPowKer Eˣ (2 * (p ^ n - 1))
  have hS1_card : Nat.card S1 = 2 * (p ^ n + 1) := by
    rw [card_unitPowKer, Nat.card_units, hqE]
    rcases (show Even (p ^ n - 1) from by
      rcases (hp_odd.pow (n := n)) with ⟨r, hr⟩; exact ⟨r, by rw [hr]; omega⟩) with ⟨r, hr⟩
    refine Nat.gcd_eq_left ⟨r, ?_⟩
    rw [← mul_sub_add_eq_pow_two_mul_sub_one hp_odd, hr]; ring
  have hS2_card : Nat.card S2 = 2 * (p ^ n - 1) := by
    rw [card_unitPowKer, Nat.card_units, hqE]
    rcases (hp_odd.pow (n := n)).add_odd odd_one with ⟨r, hr⟩
    refine Nat.gcd_eq_left ⟨r, ?_⟩
    rw [← mul_sub_add_eq_pow_two_mul_sub_one hp_odd, hr]; ring
  set C1 : Subgroup Eˣ := S1.map (powMonoidHom (p ^ k + 1))
  set C2 : Subgroup Eˣ := S2.map (powMonoidHom (p ^ k + 1))
  have hC1_card : Nat.card C1 = P.c1 := by
    have hmul := card_subgroup_map_pow_mul S1 (p ^ k + 1)
    rw [hS1_card, ← hk1, ← P.hk1_mul] at hmul
    exact Nat.eq_of_mul_eq_mul_right
      (hk1 ▸ Nat.gcd_pos_of_pos_left _ (by have := hp.pos; positivity)) hmul
  have hC2_card : Nat.card C2 = P.c2 := by
    have hmul := card_subgroup_map_pow_mul S2 (p ^ k + 1)
    rw [hS2_card, ← hk2, ← P.hk2_mul] at hmul
    exact Nat.eq_of_mul_eq_mul_right
      (hk2 ▸ Nat.gcd_pos_of_pos_left _ (by have := hp.pos; positivity)) hmul
  have hC1_eq : C1 = unitPowKer Eˣ P.c1 := by rw [← hC1_card]; exact subgroup_eq_unitPowKer_card C1
  have hC2_eq : C2 = unitPowKer Eˣ P.c2 := by rw [← hC2_card]; exact subgroup_eq_unitPowKer_card C2
  have hneg1_ker : ∀ (c : ℕ), (-1 : Eˣ) ∈ unitPowKer Eˣ c ↔ Even c := by
    intro c; rw [mem_unitPowKer]
    rcases Nat.even_or_odd c with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · simp [← two_mul, pow_mul, one_pow]
    · simp [pow_add, pow_mul, one_pow, h1E_ne_neg1.symm]
  have hneg1_C1 : (-1 : Eˣ) ∈ C1 ↔ P.neg1Mem1 = true := by rw [hC1_eq, hneg1_ker, P.hneg1_1]
  have hneg1_C2 : (-1 : Eˣ) ∈ C2 ↔ P.neg1Mem2 = true := by rw [hC2_eq, hneg1_ker, P.hneg1_2]
  have hinter_C : ∀ u : Eˣ, u ∈ C1 → u ∈ C2 → u = 1 ∨ u = -1 := by
    intro u hu1 hu2
    rw [hC1_eq, mem_unitPowKer] at hu1
    rw [hC2_eq, mem_unitPowKer] at hu2
    have hgcd_dvd4 : Nat.gcd P.c1 P.c2 ∣ 4 := by
      have h2 : Nat.gcd (p ^ n + 1) (p ^ n - 1) = 2 := by
        refine Nat.dvd_antisymm ?_
          (Nat.dvd_gcd (even_iff_two_dvd.mp ((hp_odd.pow (n := n)).add_odd odd_one))
            (even_iff_two_dvd.mp (by
              rcases (hp_odd.pow (n := n)) with ⟨r, hr⟩; exact ⟨r, by rw [hr]; omega⟩)))
        have hsub : (p ^ n - 1) + 2 = p ^ n + 1 := by
          have : 1 ≤ p ^ n := Nat.one_le_pow n p hp.pos; omega
        exact (Nat.dvd_add_right (Nat.gcd_dvd_right _ _)).mp (hsub.symm ▸ Nat.gcd_dvd_left _ _)
      have hgcd_S : Nat.gcd (2 * (p ^ n + 1)) (2 * (p ^ n - 1)) = 4 := by
        rw [Nat.gcd_mul_left, h2]
      exact hgcd_S ▸ Nat.dvd_gcd
        (dvd_trans (Nat.gcd_dvd_left _ _) ⟨P.k1, P.hk1_mul.symm⟩)
        (dvd_trans (Nat.gcd_dvd_right _ _) ⟨P.k2, P.hk2_mul.symm⟩)
    have hgcd_dvd2 : Nat.gcd P.c1 P.c2 ∣ 2 := by
      rcases hgcd_dvd4 with ⟨r, hr⟩
      rcases eq_or_ne r 0 with rfl | hr0
      · rw [mul_zero] at hr; omega
      · rcases eq_or_ne r 1 with rfl | hr1
        · rw [mul_one] at hr; exact absurd ⟨1, by omega⟩ P.hnot_four
        · have hg_le : Nat.gcd P.c1 P.c2 * 2 ≤ Nat.gcd P.c1 P.c2 * r :=
            Nat.mul_le_mul_left _ (by omega)
          have hg_pos : 0 < Nat.gcd P.c1 P.c2 := by
            rcases eq_or_ne (Nat.gcd P.c1 P.c2) 0 with hg0 | _
            · rw [hg0, zero_mul] at hr; omega
            · omega
          have hg_le2 : Nat.gcd P.c1 P.c2 ≤ 2 := by omega
          interval_cases h_g : Nat.gcd P.c1 P.c2
          · exact ⟨2, by omega⟩
          · exact ⟨1, by omega⟩
    have hgcd_one : u ^ Nat.gcd P.c1 P.c2 = 1 := pow_gcd_eq_one.mpr ⟨hu1, hu2⟩
    have hu2' : u ^ 2 = 1 := by
      rcases hgcd_dvd2 with ⟨m, hm⟩
      rw [hm, pow_mul, hgcd_one, one_pow]
    exact (units_sq_eq_one_iff u).mp hu2'
  have hphi_range : ∀ u : Eˣ, u ∈ C1 ∨ u ∈ C2 → phiUnit u ∈ Set.range (algebraMap F E) := by
    intro u hu
    have hu_S : ∃ θ : Eˣ, (θ ∈ S1 ∨ θ ∈ S2) ∧ θ ^ (p ^ k + 1) = u := by
      rcases hu with hu1 | hu2
      · obtain ⟨θ, hθ, hEq⟩ := Subgroup.mem_map.mp hu1; exact ⟨θ, Or.inl hθ, hEq⟩
      · obtain ⟨θ, hθ, hEq⟩ := Subgroup.mem_map.mp hu2; exact ⟨θ, Or.inr hθ, hEq⟩
    obtain ⟨θ, hθ_mem, rfl⟩ := hu_S
    obtain ⟨x, hx⟩ := (psiUnit_mem_range_iff hp hp2 hn hq θ).mpr hθ_mem
    exact ⟨halfPow p k (x + 1) - (-1) * halfPow p k x,
      algebraMap_halfPow_diff_eq_phi hp hp2 hn hq x θ hx.symm⟩
  let phiF : Eˣ → F := fun u ↦ Function.invFun (algebraMap F E) (phiUnit u)
  have hphiF_spec : ∀ u : Eˣ, u ∈ C1 ∨ u ∈ C2 → algebraMap F E (phiF u) = phiUnit u := fun u hu ↦
    Function.invFun_eq (hphi_range u hu)
  have hbranch : ∀ (C : Subgroup Eˣ) (c : ℕ) (neg1Mem : Bool),
      Nat.card C = c → ((-1 : Eˣ) ∈ C ↔ neg1Mem = true) →
      (∀ u ∈ C, phiUnit u ∈ Set.range (algebraMap F E)) →
      ∃ B : Finset F,
        (1 : F) ∉ B ∧ (-1 : F) ∉ B ∧ B.card = (c - (if neg1Mem then 2 else 1)) / 2 ∧
        (∀ b ∈ B, Nat.card {u : C // phiUnit (u : Eˣ) = algebraMap F E b} = 2) ∧
        (∀ b : F, b ≠ 1 → b ≠ -1 → b ∉ B →
          Nat.card {u : C // phiUnit (u : Eˣ) = algebraMap F E b} = 0) := by
    intro C c neg1Mem hC_c hneg1_iff hC_range
    let U : Finset Eˣ := Finset.univ.filter fun u : Eˣ ↦ u ∈ C ∧ u ≠ 1 ∧ u ≠ -1
    let B : Finset F := U.image phiF
    have hphiF_C : ∀ u ∈ C, algebraMap F E (phiF u) = phiUnit u := fun u hu ↦
      Function.invFun_eq (hC_range u hu)
    have hB_not1 : (1 : F) ∉ B := by
      rw [Finset.mem_image]; rintro ⟨u, hu, hEq⟩
      rcases Finset.mem_filter.mp hu with ⟨_, huC, hu1, _⟩
      exact hu1 ((phiUnit_eq_one_iff h2E u).mp (by rw [← hphiF_C u huC, hEq, map_one]))
    have hB_not_neg1 : (-1 : F) ∉ B := by
      rw [Finset.mem_image]; rintro ⟨u, hu, hEq⟩
      rcases Finset.mem_filter.mp hu with ⟨_, huC, _, hu_neg1⟩
      exact hu_neg1 ((phiUnit_eq_neg_one_iff h2E u).mp
        (by rw [← hphiF_C u huC, hEq, map_neg, map_one]))
    have hU_card : U.card = c - (if neg1Mem then 2 else 1) := by
      have hC_fin : (Finset.univ.filter (· ∈ C)).card = c := by
        rw [← hC_c, Nat.card_eq_fintype_card, Fintype.card_subtype]
      by_cases hn' : neg1Mem = true
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hn' h)]
        have heq : (Finset.univ.filter (· ∈ C)) = insert 1 (insert (-1) U) := by
          ext u; simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          refine ⟨fun hu ↦ ?_, ?_⟩
          · by_cases h1 : u = 1
            · exact Or.inl h1
            · by_cases h2' : u = -1
              · exact Or.inr (Or.inl h2')
              · exact Or.inr (Or.inr ⟨hu, h1, h2'⟩)
          · rintro (rfl | rfl | ⟨hu, _, _⟩)
            · exact C.one_mem
            · exact hneg1_iff.mpr hn'
            · exact hu
        rw [heq, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem] at hC_fin
        · omega
        · simp [U]
        · simp [U, h1E_ne_neg1]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hn')]
        have hneg1_not : (-1 : Eˣ) ∉ C := fun h ↦ hn' (hneg1_iff.mp h)
        have heq : (Finset.univ.filter (· ∈ C)) = insert 1 U := by
          ext u; simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          refine ⟨fun hu ↦ ?_, ?_⟩
          · by_cases h1 : u = 1
            · exact Or.inl h1
            · exact Or.inr ⟨hu, h1, fun h2' ↦ hneg1_not (h2' ▸ hu)⟩
          · rintro (rfl | ⟨hu, _, _⟩)
            · exact C.one_mem
            · exact hu
        rw [heq, Finset.card_insert_of_notMem] at hC_fin
        · omega
        · simp [U]
    have hB_card : B.card = (c - (if neg1Mem then 2 else 1)) / 2 := by
      have hfib : ∀ b ∈ B, (U.filter fun u ↦ phiF u = b).card = 2 := by
        intro b hb
        rcases Finset.mem_image.mp hb with ⟨u₀, hu₀, rfl⟩
        rcases Finset.mem_filter.mp hu₀ with ⟨_, hu₀C, hu₀1, hu₀_neg1⟩
        have hset : (U.filter fun u ↦ phiF u = phiF u₀) = ({u₀, u₀⁻¹} : Finset Eˣ) := by
          ext u; simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton]
          refine ⟨fun ⟨⟨huC, _, _⟩, hEq⟩ ↦
              (phiUnit_eq_iff h2E u u₀).mp (by rw [← hphiF_C u huC, ← hphiF_C u₀ hu₀C, hEq]), ?_⟩
          rintro (rfl | rfl)
          · exact ⟨⟨hu₀C, hu₀1, hu₀_neg1⟩, rfl⟩
          · refine ⟨⟨C.inv_mem hu₀C, fun h ↦ hu₀1 (inv_eq_one.mp h),
              fun h ↦ hu₀_neg1 (by rw [← inv_inv u₀, h, inv_neg, inv_one])⟩,
              hinj ((hphiF_C u₀⁻¹ (C.inv_mem hu₀C)).trans
                (((phiUnit_eq_iff h2E u₀⁻¹ u₀).mpr (Or.inr rfl)).trans
                  (hphiF_C u₀ hu₀C).symm))⟩
        rw [hset, Finset.card_pair]
        intro hinv
        have hsq1 : u₀ ^ 2 = 1 := by
          conv_lhs => rw [sq]; rhs; rw [hinv]
          rw [mul_inv_cancel]
        rcases (units_sq_eq_one_iff u₀).mp hsq1 with h1 | h2'
        · exact hu₀1 h1
        · exact hu₀_neg1 h2'
      have hsum := Finset.card_eq_sum_card_fiberwise (f := phiF) (s := U) (t := B)
        (fun u hu ↦ Finset.mem_image_of_mem phiF hu)
      rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, hU_card] at hsum
      omega
    refine ⟨B, hB_not1, hB_not_neg1, hB_card, ?_, ?_⟩
    · intro b hb
      rcases Finset.mem_image.mp hb with ⟨u₀, hu₀, rfl⟩
      rcases Finset.mem_filter.mp hu₀ with ⟨_, hu₀C, hu₀1, hu₀_neg1⟩
      let _ : Fintype C := Subtype.fintype _
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      have hset : (Finset.univ.filter fun u : C ↦ phiUnit (u : Eˣ) = algebraMap F E (phiF u₀)) =
          ({⟨u₀, hu₀C⟩, ⟨u₀⁻¹, C.inv_mem hu₀C⟩} : Finset C) := by
        ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Subtype.ext_iff]
        rw [hphiF_C u₀ hu₀C, phiUnit_eq_iff h2E]
      rw [hset, Finset.card_pair]
      intro hinv
      have hsq1 : u₀ ^ 2 = 1 := by
        have hval : u₀ = u₀⁻¹ := congrArg Subtype.val hinv
        conv_lhs => rw [sq]; rhs; rw [hval]
        rw [mul_inv_cancel]
      rcases (units_sq_eq_one_iff u₀).mp hsq1 with h1 | h2'
      · exact hu₀1 h1
      · exact hu₀_neg1 h2'
    · intro b hb1 hb_neg1 hbB
      rw [Nat.card_eq_zero]
      refine Or.inl ⟨fun ⟨u, hu⟩ ↦ ?_⟩
      have hu1 : (u : Eˣ) ≠ 1 := fun h ↦ hb1 (hinj (by
        rw [map_one, ← hu, h]; exact (phiUnit_eq_one_iff h2E 1).mpr rfl))
      have hu_neg1 : (u : Eˣ) ≠ -1 := fun h ↦ hb_neg1 (hinj (by
        rw [map_neg, map_one, ← hu, h]; exact (phiUnit_eq_neg_one_iff h2E (-1)).mpr rfl))
      exact hbB (Finset.mem_image.mpr ⟨(u : Eˣ),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2, hu1, hu_neg1⟩,
        hinj ((hphiF_C (u : Eˣ) u.2).trans hu)⟩)
  obtain ⟨B1, hB1_not1, hB1_not_neg1, hB1_card, hB1_in, hB1_out⟩ :=
    hbranch C1 P.c1 P.neg1Mem1 hC1_card hneg1_C1 (fun u hu ↦ hphi_range u (Or.inl hu))
  obtain ⟨B2, hB2_not1, hB2_not_neg1, hB2_card, hB2_in, hB2_out⟩ :=
    hbranch C2 P.c2 P.neg1Mem2 hC2_card hneg1_C2 (fun u hu ↦ hphi_range u (Or.inr hu))
  have hB_disj : Disjoint B1 B2 := by
    rw [Finset.disjoint_left]; intro b hb1 hb2
    have hne1 : Nonempty {u : C1 // phiUnit (u : Eˣ) = algebraMap F E b} :=
      Nat.card_pos_iff.mp (by rw [hB1_in b hb1]; decide) |>.1
    have hne2 : Nonempty {u : C2 // phiUnit (u : Eˣ) = algebraMap F E b} :=
      Nat.card_pos_iff.mp (by rw [hB2_in b hb2]; decide) |>.1
    rcases hne1 with ⟨u, hu⟩
    rcases hne2 with ⟨v, hv⟩
    have hvC1 : (v : Eˣ) ∈ C1 := by
      rcases (phiUnit_eq_iff h2E (v : Eˣ) (u : Eˣ)).mp (hv.trans hu.symm) with hEq | hEq
      · exact hEq ▸ u.2
      · exact hEq ▸ C1.inv_mem u.2
    rcases hinter_C (v : Eˣ) hvC1 v.2 with h1 | h2'
    · have hb1' : b = 1 := hinj (by
        rw [hv.symm, h1, map_one]; exact (phiUnit_eq_one_iff h2E 1).mpr rfl)
      exact hB2_not1 (hb1' ▸ hb2)
    · have hbn1' : b = -1 := hinj (by
        rw [hv.symm, h2', map_neg, map_one]; exact (phiUnit_eq_neg_one_iff h2E (-1)).mpr rfl)
      exact hB2_not_neg1 (hbn1' ▸ hb2)
  have hmain_b : ∀ b : F,
      4 * cDiffEntry (halfPow p k : F → F) (-1) 1 b =
        P.k1 * Nat.card {u : C1 // phiUnit (u : Eˣ) = algebraMap F E b} +
        P.k2 * Nat.card {u : C2 // phiUnit (u : Eˣ) = algebraMap F E b} := by
    intro b
    rw [four_mul_cDiffEntry_eq hp hp2 hn hq hqE hsq b,
      card_subgroup_pred_pow S1 (p ^ k + 1) (fun u ↦ phiUnit u = algebraMap F E b),
      card_subgroup_pred_pow S2 (p ^ k + 1) (fun u ↦ phiUnit u = algebraMap F E b),
      hS1_card, hS2_card, ← hk1, ← hk2]
  have hone_card : ∀ (C : Subgroup Eˣ),
      Nat.card {u : C // phiUnit (u : Eˣ) = algebraMap F E 1} = 1 := by
    intro C
    have e : {u : C // phiUnit (u : Eˣ) = algebraMap F E 1} ≃ Unit :=
      { toFun := fun _ ↦ ()
        invFun := fun _ ↦ ⟨1, by rw [map_one]; exact (phiUnit_eq_one_iff h2E 1).mpr rfl⟩
        left_inv := fun ⟨u, hu⟩ ↦ Subtype.ext (Subtype.ext
          ((phiUnit_eq_one_iff h2E (u : Eˣ)).mp (map_one (algebraMap F E) ▸ hu)).symm)
        right_inv := fun () ↦ rfl }
    rw [Nat.card_congr e, Nat.card_unique]
  have hneg_one_card : ∀ (C : Subgroup Eˣ) (b : Bool),
      ((-1 : Eˣ) ∈ C ↔ b = true) →
      Nat.card {u : C // phiUnit (u : Eˣ) = algebraMap F E (-1)} = if b then 1 else 0 := by
    intro C b hiff
    by_cases hb : b = true
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hb h)]
      have e : {u : C // phiUnit (u : Eˣ) = algebraMap F E (-1)} ≃ Unit :=
        { toFun := fun _ ↦ ()
          invFun := fun _ ↦ ⟨⟨-1, hiff.mpr hb⟩, by
            rw [map_neg, map_one]; exact (phiUnit_eq_neg_one_iff h2E (-1)).mpr rfl⟩
          left_inv := fun ⟨u, hu⟩ ↦ Subtype.ext (Subtype.ext
            ((phiUnit_eq_neg_one_iff h2E (u : Eˣ)).mp
              (by rw [map_neg, map_one] at hu; exact hu)).symm)
          right_inv := fun () ↦ rfl }
      rw [Nat.card_congr e, Nat.card_unique]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hb), Nat.card_eq_zero]
      refine Or.inl ⟨fun ⟨u, hu⟩ ↦ hb (hiff.mp ?_)⟩
      have hu' : (u : Eˣ) = -1 :=
        (phiUnit_eq_neg_one_iff h2E (u : Eˣ)).mp (by rw [map_neg, map_one] at hu; exact hu)
      exact hu' ▸ u.2
  refine ⟨B1, B2, hB1_not1, hB1_not_neg1, hB2_not1, hB2_not_neg1, hB_disj,
    hB1_card, hB2_card, ?_, ?_, ?_, ?_, ?_⟩
  · have hm := hmain_b 1
    rw [hone_card C1, hone_card C2, mul_one, mul_one] at hm; omega
  · have hm := hmain_b (-1)
    rw [hneg_one_card C1 P.neg1Mem1 hneg1_C1, hneg_one_card C2 P.neg1Mem2 hneg1_C2] at hm; omega
  · intro b hb
    have hm := hmain_b b
    rw [hB1_in b hb, hB2_out b (fun h ↦ hB1_not1 (h ▸ hb)) (fun h ↦ hB1_not_neg1 (h ▸ hb))
      (Finset.disjoint_left.mp hB_disj hb), mul_zero, add_zero] at hm; omega
  · intro b hb
    have hm := hmain_b b
    rw [hB1_out b (fun h ↦ hB2_not1 (h ▸ hb)) (fun h ↦ hB2_not_neg1 (h ▸ hb))
      (Finset.disjoint_right.mp hB_disj hb), hB2_in b hb, mul_zero, zero_add] at hm; omega
  · intro b hb1 hb_neg1 hbB1 hbB2
    have hm := hmain_b b
    rw [hB1_out b hb1 hb_neg1 hbB1, hB2_out b hb1 hb_neg1 hbB2, mul_zero, mul_zero, add_zero] at hm
    omega

private lemma cDiffSpectrumCount_of_partition {F : Type*} [Field F] [Finite F] {q : ℕ}
    (f : F → ℕ) (hq : Nat.card F = q)
    (B1 B2 : Finset F) (h1B1 : (1 : F) ∉ B1) (hn1B1 : (-1 : F) ∉ B1)
    (h1B2 : (1 : F) ∉ B2) (hn1B2 : (-1 : F) ∉ B2) (hdisj : Disjoint B1 B2)
    (h1_ne : (1 : F) ≠ -1)
    (v1 vn1 vb1 vb2 : ℕ)
    (hv1 : f 1 = v1) (hvn1 : f (-1) = vn1)
    (hvb1 : ∀ b ∈ B1, f b = vb1) (hvb2 : ∀ b ∈ B2, f b = vb2)
    (hv0 : ∀ b : F, b ≠ 1 → b ≠ -1 → b ∉ B1 → b ∉ B2 → f b = 0) (i : ℕ) :
    let _ := Fintype.ofFinite F
    (Finset.univ.filter fun b : F ↦ f b = i).card =
      (if v1 = i then 1 else 0) + (if vn1 = i then 1 else 0) +
        (if vb1 = i then B1.card else 0) + (if vb2 = i then B2.card else 0) +
        (if 0 = i then q - (2 + B1.card + B2.card) else 0) := by
  classical
  let _ := Fintype.ofFinite F
  let S : Finset F := insert 1 (insert (-1) (B1 ∪ B2))
  have hS_card : S.card = 2 + B1.card + B2.card := by
    dsimp only [S]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_union_of_disjoint hdisj]
    · omega
    · simp [hn1B1, hn1B2]
    · simp [h1_ne, h1B1, h1B2]
  let B0 : Finset F := Finset.univ \ S
  have hB0_card : B0.card = q - (2 + B1.card + B2.card) := by
    dsimp only [B0]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ,
      ← Nat.card_eq_fintype_card, hq, hS_card]
  have huniv : (Finset.univ : Finset F) =
      ({1} : Finset F) ∪ ({-1} : Finset F) ∪ B1 ∪ B2 ∪ B0 := by
    ext b
    simp only [B0, S, Finset.mem_univ, Finset.mem_union, Finset.mem_singleton, Finset.mem_sdiff,
      Finset.mem_insert, true_iff]
    tauto
  have hd12 : Disjoint ({1} : Finset F) ({-1} : Finset F) := by simp [h1_ne]
  have hd12_B1 : Disjoint (({1} : Finset F) ∪ {-1}) B1 := by simp [h1B1, hn1B1]
  have hd12B1_B2 : Disjoint (({1} : Finset F) ∪ {-1} ∪ B1) B2 := by
    simp [h1B2, hn1B2, hdisj]
  have hd12B1B2_B0 : Disjoint (({1} : Finset F) ∪ {-1} ∪ B1 ∪ B2) B0 := by
    rw [Finset.disjoint_left]; intro b hb hb0
    simp only [B0, S, Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton] at hb hb0
    tauto
  have hfilter_const : ∀ (T : Finset F) (v : ℕ), (∀ b ∈ T, f b = v) →
      (T.filter fun b ↦ f b = i).card = if v = i then T.card else 0 := by
    intro T v hconst
    by_cases hvi : v = i
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hvi h)]
      have heq : (T.filter fun b ↦ f b = i) = T := by
        ext b; simp only [Finset.mem_filter, and_iff_left_iff_imp]; intro hb; rw [hconst b hb, hvi]
      rw [heq]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hvi), Finset.card_eq_zero,
        Finset.filter_eq_empty_iff]
      intro b hb hfb; exact hvi ((hconst b hb).symm.trans hfb)
  dsimp only
  rw [huniv,
    Finset.filter_union,
    Finset.card_union_of_disjoint (hd12B1B2_B0.mono (Finset.filter_subset _ _)
      (Finset.filter_subset _ _)),
    Finset.filter_union,
    Finset.card_union_of_disjoint (hd12B1_B2.mono (Finset.filter_subset _ _)
      (Finset.filter_subset _ _)),
    Finset.filter_union,
    Finset.card_union_of_disjoint (hd12_B1.mono (Finset.filter_subset _ _)
      (Finset.filter_subset _ _)),
    Finset.filter_union,
    Finset.card_union_of_disjoint (hd12.mono (Finset.filter_subset _ _)
      (Finset.filter_subset _ _)),
    hfilter_const {1} v1 (by simp [hv1]),
    hfilter_const {-1} vn1 (by simp [hvn1]),
    hfilter_const B1 vb1 hvb1,
    hfilter_const B2 vb2 hvb2,
    hfilter_const B0 0 (fun b hb ↦ by
      simp only [B0, S, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_union] at hb
      push Not at hb
      exact hv0 b hb.1 hb.2.1 hb.2.2.1 hb.2.2.2),
    Finset.card_singleton, Finset.card_singleton, hB0_card]

private lemma cDiffUniformity_halfPow_of_counts {F : Type*} [Field F] [Finite F]
    {p n k u : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hn : 1 ≤ n) (hk : 1 ≤ k)
    (hq : Nat.card F = p ^ n) (hcop : Nat.Coprime n k)
    (hu2 : 2 ≤ u) (hu_half : 2 ≤ n → (p + 1) / 2 ≤ u)
    (hzero : ∀ i : ℕ, u < i → cDiffSpectrumCount (halfPow p k : F → F) (-1) i = 0)
    (hex : 0 < cDiffSpectrumCount (halfPow p k : F → F) (-1) u) :
    cDiffUniformity (halfPow p k : F → F) (-1) = u := by
  classical
  let _ := Fintype.ofFinite F
  have hp_odd : Odd p := hp.odd_of_ne_two hp2
  have hcharF : CharP F p := charP_of_natCard_prime_pow F hp hn hq
  have h2F : (2 : F) ≠ 0 := Ring.two_ne_zero (by rw [ringChar.eq_iff.mpr hcharF]; exact hp2)
  have hneg1_ne1 : (-1 : F) ≠ 1 := fun h ↦ h2F (by linear_combination -h)
  have hd_pos : 0 < (p ^ k + 1) / 2 := by
    have : 3 ≤ p ^ k := le_trans (by have := hp.two_le; omega) (Nat.le_self_pow (by omega) p)
    omega
  have hfun : (halfPow p k : F → F) = fun x ↦ x ^ ((p ^ k + 1) / 2) := funext (halfPow_def p k)
  rw [hfun] at hex hzero ⊢
  refine cDiffUniformity_pow_eq_of_zero_le ((p ^ k + 1) / 2) (-1 : F) u ?_ ?_ ?_
  · intro b
    rcases eq_or_ne b 0 with rfl | hb0
    · rw [cDiffEntry_pow_zero_zero hd_pos hneg1_ne1]; omega
    · rw [cDiffEntry_pow_zero_eq_card]
      have h1c : (1 : F) - (-1) = 2 := by ring
      rw [h1c]
      let g : Fˣ := Units.mk0 (b / 2) (div_ne_zero hb0 h2F)
      have e : {x : F // 2 * x ^ ((p ^ k + 1) / 2) = b} ≃
          {v : Fˣ // v ^ ((p ^ k + 1) / 2) = g} :=
        { toFun := fun ⟨x, hx⟩ ↦
            have hx0 : x ≠ 0 := by
              rintro rfl; rw [zero_pow hd_pos.ne', mul_zero] at hx; exact hb0 hx.symm
            ⟨Units.mk0 x hx0, Units.ext (by
              rw [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_mk0, eq_div_iff h2F]
              linear_combination hx)⟩
          invFun := fun ⟨v, hv⟩ ↦ ⟨(v : F), by
            have hv' : (v : F) ^ ((p ^ k + 1) / 2) = b / 2 := congrArg Units.val hv
            rw [eq_div_iff h2F] at hv'; linear_combination hv'⟩
          left_inv := fun ⟨_, _⟩ ↦ Subtype.ext rfl
          right_inv := fun ⟨_, _⟩ ↦ Subtype.ext (Units.ext rfl) }
      rw [Nat.card_congr e]
      let f : Fˣ →* Fˣ := powMonoidHom ((p ^ k + 1) / 2)
      by_cases hg : g ∈ f.range
      · obtain ⟨v₀, hv₀⟩ := hg
        have ef : {v : Fˣ // v ^ ((p ^ k + 1) / 2) = g} ≃ f.ker :=
          { toFun := fun ⟨v, hv⟩ ↦ ⟨v * v₀⁻¹, by
              rw [MonoidHom.mem_ker, map_mul, map_inv]
              change f v * (f v₀)⁻¹ = 1; rw [show f v = g from hv, hv₀, mul_inv_cancel]⟩
            invFun := fun ⟨z, hz⟩ ↦ ⟨z * v₀, by
              have hz1 : f z = 1 := MonoidHom.mem_ker.mp hz
              change f (z * v₀) = g; rw [map_mul, hz1, one_mul, hv₀]⟩
            left_inv := fun ⟨v, _⟩ ↦ Subtype.ext (inv_mul_cancel_right v v₀)
            right_inv := fun ⟨z, _⟩ ↦ Subtype.ext (mul_inv_cancel_right z v₀) }
        rw [Nat.card_congr ef, IsCyclic.card_powMonoidHom_ker, Nat.card_units, hq, Nat.gcd_comm]
        by_cases hn1 : n = 1
        · set g' := Nat.gcd ((p ^ k + 1) / 2) (p ^ n - 1)
          have heven_pk : Even (p ^ k + 1) := (hp_odd.pow (n := k)).add_odd odd_one
          have hg1 : g' ∣ p ^ k + 1 :=
            dvd_trans (Nat.gcd_dvd_left _ _) ⟨2, (Nat.div_mul_cancel heven_pk.two_dvd).symm⟩
          have hp_sub : p ^ n - 1 ∣ p ^ k - 1 := by
            rw [hn1, pow_one]
            clear hk hcop hzero hex hfun hv₀ ef e f g' heven_pk hg1 hd_pos
            induction k with
            | zero => simp
            | succ m ih =>
              rcases ih with ⟨t, ht⟩
              refine ⟨p * t + 1, ?_⟩
              have h1 : 1 ≤ p := hp.pos
              have h2 : 1 ≤ p ^ m := Nat.one_le_pow m p h1
              have h3 : 1 ≤ p ^ (m + 1) := Nat.one_le_pow (m + 1) p h1
              zify [h1, h2, h3] at ht ⊢
              calc
                (p : ℤ) ^ (m + 1) - 1 = (p : ℤ) * ((p : ℤ) ^ m - 1) + (p - 1) := by
                  rw [pow_succ']; ring
                _ = (p : ℤ) * ((p - 1) * t) + (p - 1) := by rw [ht]
                _ = (p - 1) * ((p : ℤ) * t + 1) := by ring
          have hsum : (p ^ k - 1) + 2 = p ^ k + 1 := by
            have : 1 ≤ p ^ k := Nat.one_le_pow k p hp.pos; omega
          have hg_dvd2 : g' ∣ 2 :=
            (Nat.dvd_add_right (dvd_trans (Nat.gcd_dvd_right _ _) hp_sub)).mp (hsum.symm ▸ hg1)
          have := Nat.le_of_dvd (by decide) hg_dvd2
          omega
        · exact gcd_halfPow_sub_one_le hp_odd hk hn hcop hu2 (hu_half (by omega))
      · rw [Nat.card_eq_zero.mpr (Or.inl ⟨fun ⟨v, hv⟩ ↦ hg ⟨v, hv⟩⟩)]
        exact Nat.zero_le u
  · intro b
    by_contra hgt; push Not at hgt
    have hpos : 0 < cDiffSpectrumCount (fun x : F ↦ x ^ ((p ^ k + 1) / 2)) (-1)
        (cDiffEntry (fun x : F ↦ x ^ ((p ^ k + 1) / 2)) (-1) 1 b) := by
      rw [cDiffSpectrumCount_def, Nat.card_pos_iff]
      exact ⟨⟨⟨b, rfl⟩⟩, Finite.of_fintype _⟩
    have := hzero _ hgt
    omega
  · rw [cDiffSpectrumCount_def, Nat.card_pos_iff] at hex
    rcases hex with ⟨⟨b, hb⟩, _⟩
    exact ⟨b, hb⟩

private lemma cDiffSpectrum_of_four_counts {F : Type*} [Field F] [Finite F]
    (f : F → F) (c : F) (i0 i1 i2 i3 m0 m1 m2 m3 : ℕ)
    (h01 : i0 < i1) (h12 : i1 < i2) (h23 : i2 < i3)
    (hm0 : 0 < m0) (hm1 : 0 < m1) (hm2 : 0 < m2) (hm3 : 0 < m3)
    (huni : cDiffUniformity f c = i3)
    (hcount : ∀ i : ℕ, cDiffSpectrumCount f c i =
      if i = i0 then m0 else if i = i1 then m1
      else if i = i2 then m2 else if i = i3 then m3 else 0) :
    cDiffSpectrum f c = {m0, m1, m2, m3} := by
  let s : Finset ℕ := {i0, i1, i2, i3}
  have hspec := cDiffSpectrum_eq_of_counts f c s
    (fun i hi ↦ by
      simp only [s, Finset.mem_insert, Finset.mem_singleton] at hi
      rw [huni]; rcases hi with rfl | rfl | rfl | rfl <;> omega)
    (fun i hi ↦ by
      rw [hcount]
      simp only [s, Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl | rfl
      · simp [hm0]
      · simp [show i ≠ i0 by omega, hm1]
      · simp [show i ≠ i0 by omega, show i ≠ i1 by omega, hm2]
      · simp [show i ≠ i0 by omega, show i ≠ i1 by omega, show i ≠ i2 by omega, hm3])
    (fun i hi ↦ by
      rw [hcount]
      simp only [s, Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      rcases hi with ⟨h0, h1, h2, h3⟩; simp [h0, h1, h2, h3])
  rw [hspec]
  have hd0 : i0 ∉ ({i1, i2, i3} : Finset ℕ) := by simp; omega
  have hd1 : i1 ∉ ({i2, i3} : Finset ℕ) := by simp; omega
  have hd2 : i2 ∉ ({i3} : Finset ℕ) := by simp; omega
  simp only [s, Finset.insert_val_of_notMem hd0, Finset.insert_val_of_notMem hd1,
    Finset.insert_val_of_notMem hd2, Finset.singleton_val, Multiset.map_cons,
    Multiset.map_singleton, hcount]
  simp [show i1 ≠ i0 by omega, show i2 ≠ i0 by omega, show i2 ≠ i1 by omega,
    show i3 ≠ i0 by omega, show i3 ≠ i1 by omega, show i3 ≠ i2 by omega]

private lemma cDiffSpectrum_of_five_counts {F : Type*} [Field F] [Finite F]
    (f : F → F) (c : F) (i0 i1 i2 i3 i4 m0 m1 m2 m3 m4 : ℕ)
    (h01 : i0 < i1) (h12 : i1 < i2) (h23 : i2 < i3) (h34 : i3 < i4)
    (hm0 : 0 < m0) (hm1 : 0 < m1) (hm2 : 0 < m2) (hm3 : 0 < m3) (hm4 : 0 < m4)
    (huni : cDiffUniformity f c = i4)
    (hcount : ∀ i : ℕ, cDiffSpectrumCount f c i =
      if i = i0 then m0 else if i = i1 then m1 else if i = i2 then m2
      else if i = i3 then m3 else if i = i4 then m4 else 0) :
    cDiffSpectrum f c = {m0, m1, m2, m3, m4} := by
  let s : Finset ℕ := {i0, i1, i2, i3, i4}
  have hspec := cDiffSpectrum_eq_of_counts f c s
    (fun i hi ↦ by
      simp only [s, Finset.mem_insert, Finset.mem_singleton] at hi
      rw [huni]; rcases hi with rfl | rfl | rfl | rfl | rfl <;> omega)
    (fun i hi ↦ by
      rw [hcount]
      simp only [s, Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl
      · simp [hm0]
      · simp [show i ≠ i0 by omega, hm1]
      · simp [show i ≠ i0 by omega, show i ≠ i1 by omega, hm2]
      · simp [show i ≠ i0 by omega, show i ≠ i1 by omega, show i ≠ i2 by omega, hm3]
      · simp [show i ≠ i0 by omega, show i ≠ i1 by omega, show i ≠ i2 by omega,
          show i ≠ i3 by omega, hm4])
    (fun i hi ↦ by
      rw [hcount]
      simp only [s, Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      rcases hi with ⟨h0, h1, h2, h3, h4⟩; simp [h0, h1, h2, h3, h4])
  rw [hspec]
  have hd0 : i0 ∉ ({i1, i2, i3, i4} : Finset ℕ) := by simp; omega
  have hd1 : i1 ∉ ({i2, i3, i4} : Finset ℕ) := by simp; omega
  have hd2 : i2 ∉ ({i3, i4} : Finset ℕ) := by simp; omega
  have hd3 : i3 ∉ ({i4} : Finset ℕ) := by simp; omega
  simp only [s, Finset.insert_val_of_notMem hd0, Finset.insert_val_of_notMem hd1,
    Finset.insert_val_of_notMem hd2, Finset.insert_val_of_notMem hd3, Finset.singleton_val,
    Multiset.map_cons, Multiset.map_singleton, hcount]
  simp [show i1 ≠ i0 by omega, show i2 ≠ i0 by omega, show i2 ≠ i1 by omega,
    show i3 ≠ i0 by omega, show i3 ≠ i1 by omega, show i3 ≠ i2 by omega,
    show i4 ≠ i0 by omega, show i4 ≠ i1 by omega, show i4 ≠ i2 by omega, show i4 ≠ i3 by omega]

end SpectrumDistribution

section MainTheorems

/-! ### Theorem 6 (`poddp+1/2-1`): Case $p \equiv 1 \pmod 4$ -/

private lemma halfPow_mod_four_eq_one_counts {F : Type*} [Field F] [Finite F] {p n k : ℕ}
    (hp : p.Prime) (hp4 : p % 4 = 1) (hn : 1 ≤ n) (hk : 1 ≤ k) (hq : Nat.card F = p ^ n)
    (hcop : Nat.Coprime n k) (heven_div : Even (2 * n / Nat.gcd (2 * n) k)) (i : ℕ) :
    cDiffSpectrumCount (halfPow p k : F → F) (-1) i =
      if Odd n then
        (if 0 = i then ((p ^ n + 1) * (p - 1)) / (2 * (p + 1)) else 0) +
        (if 1 = i then (p ^ n - 3) / 2 else 0) +
        (if (p + 3) / 4 = i then 2 else 0) +
        (if (p + 1) / 2 = i then (p ^ n - p) / (p + 1) else 0)
      else
        (if 0 = i then ((p ^ n - 1) * (p - 1)) / (2 * (p + 1)) else 0) +
        (if 1 = i then (p ^ n - 1) / 2 else 0) +
        (if (p + 3) / 4 = i then 2 else 0) +
        (if (p + 1) / 2 = i then (p ^ n - p - 2) / (p + 1) else 0) := by
  classical
  let _ := Fintype.ofFinite F
  have hp2 : p ≠ 2 := by omega
  have hp_odd : Odd p := hp.odd_of_ne_two hp2
  have hk_odd : Odd k := odd_k_of_coprime_even_div hcop heven_div
  have hcharF : CharP F p := charP_of_natCard_prime_pow F hp hn hq
  have h2F : (2 : F) ≠ 0 := Ring.two_ne_zero (by rw [ringChar.eq_iff.mpr hcharF]; exact hp2)
  have h1_ne_neg1 : (1 : F) ≠ -1 := fun h ↦ h2F (by linear_combination h)
  have hgcd_both := gcd_s1_s2_counts hp_odd hk hn hcop hk_odd
  rw [cDiffSpectrumCount_eq_card_filter]
  by_cases hn_odd : Odd n
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hn_odd h)]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hn_odd h),
      ite_eq_left_iff.mpr (fun h ↦ absurd hp4 h)] at hgcd_both
    obtain ⟨B, hB, hBodd⟩ := odd_pow_add_one_div_add_one hp_odd hn_odd
    have hp_pow4 : p ^ n % 4 = 1 := by
      rcases hn_odd with ⟨m, rfl⟩
      have hp2_mod : p ^ 2 % 4 = 1 := by
        have hp_eq : p = 4 * (p / 4) + 1 := by omega
        have h4 : p ^ 2 = 4 * ((p / 4) * (4 * (p / 4) + 2)) + 1 := by
          conv_lhs => rw [hp_eq]
          ring
        omega
      rw [pow_add, pow_one, pow_mul, Nat.mul_mod, Nat.pow_mod, hp2_mod, one_pow, Nat.one_mod]
      omega
    let P : HalfPowParams p n :=
      { k1 := p + 1, k2 := 2, c1 := 2 * B, c2 := p ^ n - 1,
        neg1Mem1 := true, neg1Mem2 := true,
        hk1_mul := by rw [hB]; ring, hk2_mul := by ring,
        hnot_four := fun h4 ↦ by
          have : 4 ∣ 2 * B := dvd_trans h4 (Nat.gcd_dvd_left _ _)
          rcases hBodd with ⟨r, rfl⟩; omega,
        hneg1_1 := by simp,
        hneg1_2 := by
          simp only [true_iff]
          rcases (hp_odd.pow (n := n)) with ⟨r, hr⟩; exact ⟨r, by rw [hr]; omega⟩ }
    obtain ⟨B1, B2, h1B1, hn1B1, h1B2, hn1B2, hdisj, hB1c, hB2c, hv1, hvn1, hvb1, hvb2, hv0⟩ :=
      cDiffEntry_halfPow_distribution (k := k) hp hp2 hn hq P hgcd_both.1.symm hgcd_both.2.symm
    have hB1 : 1 ≤ B := by rcases hBodd with ⟨r, rfl⟩; omega
    have hB1_div : B1.card = B - 1 := by
      have hsub1 : P.c1 - (if P.neg1Mem1 then 2 else 1) = 2 * (B - 1) := by
        dsimp only [P]; simp; omega
      rw [hB1c, hsub1, Nat.mul_div_right _ (by decide)]
    have hB1_eq : B1.card = (p ^ n - p) / (p + 1) := by
      have hpn_ge : p ≤ p ^ n := Nat.le_self_pow (by omega) p
      have hmul : p ^ n - p = (p + 1) * (B - 1) := by zify [hpn_ge, hB1] at hB ⊢; linarith
      rw [hB1_div, hmul, Nat.mul_div_right _ (by omega)]
    have hB2_eq : B2.card = (p ^ n - 3) / 2 := by
      dsimp only [P] at hB2c; simp only [↓reduceIte] at hB2c; rw [hB2c, Nat.sub_sub]
    have hB0_eq : p ^ n - (2 + B1.card + B2.card) = ((p ^ n + 1) * (p - 1)) / (2 * (p + 1)) := by
      rw [hB1_div, hB2_eq]
      set q2 := (p ^ n - 3) / 2
      have h2_div : 2 * q2 = p ^ n - 3 := by omega
      have h6B : 6 * B ≤ (p + 1) * B := Nat.mul_le_mul_right B (by have := hp.two_le; omega)
      have hmul_id : (p ^ n + 1) * (p - 1) =
          2 * (p + 1) * (p ^ n - (2 + (B - 1) + q2)) := by
        have hpn3 : 3 ≤ p ^ n := by
          have hp3 : 3 ≤ p := by have := hp.two_le; omega
          exact le_trans hp3 (Nat.le_self_pow (by omega) p)
        zify [hp.pos, hpn3, hB1, show 2 + (B - 1) + q2 ≤ p ^ n from by omega] at hB h2_div ⊢
        linear_combination -2 * hB + (↑p + 1) * h2_div
      rw [hmul_id, Nat.mul_div_right _ (by omega)]
    have hpart := cDiffSpectrumCount_of_partition
      (fun x : F ↦ cDiffEntry (halfPow p k : F → F) (-1) 1 x) hq
      B1 B2 h1B1 hn1B1 h1B2 hn1B2 hdisj h1_ne_neg1
      ((p + 3) / 4) ((p + 3) / 4) ((p + 1) / 2) 1
      (by rw [hv1]; dsimp only [P])
      (by rw [hvn1]; dsimp only [P]; simp only [ite_true, mul_one])
      (fun b hb ↦ by rw [hvb1 b hb])
      (fun b hb ↦ by rw [hvb2 b hb]; dsimp only [P])
      hv0 i
    rw [hB0_eq, hB1_eq, hB2_eq] at hpart
    have hite : ∀ (a v : ℕ), (if a = i then v else 0) = if i = a then v else 0 := by
      intro a v; by_cases h : i = a <;> simp [h, eq_comm]
    simp only [hite] at hpart ⊢
    convert hpart using 1
    · congr 2
    · by_cases h34 : i = (p + 3) / 4 <;>
        simp only [h34, ↓reduceIte, add_zero, zero_add] <;> omega
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hn_odd)]
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hn_odd),
      ite_eq_left_iff.mpr (fun h ↦ absurd hp4 h)] at hgcd_both
    have hn_even : Even n := Nat.not_odd_iff_even.mp hn_odd
    obtain ⟨C, hC⟩ := two_mul_add_one_dvd_pow_even_sub_one hp_odd hn_even
    have hp_pow4 : p ^ n % 4 = 1 := by
      rcases hn_even with ⟨m, rfl⟩
      have hp2_mod : p ^ 2 % 4 = 1 := by
        have hp_eq : p = 4 * (p / 4) + 1 := by omega
        have h4 : p ^ 2 = 4 * ((p / 4) * (4 * (p / 4) + 2)) + 1 := by
          conv_lhs => rw [hp_eq]
          ring
        omega
      rw [← two_mul, pow_mul, Nat.pow_mod, hp2_mod, one_pow, Nat.one_mod]
    let P : HalfPowParams p n :=
      { k1 := 2, k2 := p + 1, c1 := p ^ n + 1, c2 := 4 * C,
        neg1Mem1 := true, neg1Mem2 := true,
        hk1_mul := by ring, hk2_mul := by rw [hC]; ring,
        hnot_four := fun h4 ↦ by
          have : 4 ∣ p ^ n + 1 := dvd_trans h4 (Nat.gcd_dvd_left _ _); omega,
        hneg1_1 := by simp only [true_iff]; exact (hp_odd.pow (n := n)).add_odd odd_one,
        hneg1_2 := by simp [show 4 * C = 2 * (2 * C) by ring] }
    obtain ⟨B1, B2, h1B1, hn1B1, h1B2, hn1B2, hdisj, hB1c, hB2c, hv1, hvn1, hvb1, hvb2, hv0⟩ :=
      cDiffEntry_halfPow_distribution (k := k) hp hp2 hn hq P hgcd_both.1.symm hgcd_both.2.symm
    have hC1 : 1 ≤ C := by
      rcases eq_or_ne C 0 with rfl | _
      · simp at hC; have : 1 < p ^ n := Nat.one_lt_pow (by omega) hp.one_lt; omega
      · omega
    have hB1_eq : B1.card = (p ^ n - 1) / 2 := by
      dsimp only [P] at hB1c; simp only [↓reduceIte] at hB1c; rw [hB1c]; congr 1
    have hB2_div : B2.card = 2 * C - 1 := by
      have hsub2 : P.c2 - (if P.neg1Mem2 then 2 else 1) = 2 * (2 * C - 1) := by
        dsimp only [P]; simp; omega
      rw [hB2c, hsub2, Nat.mul_div_right _ (by decide)]
    have hB2_eq : B2.card = (p ^ n - p - 2) / (p + 1) := by
      have h1 : 1 ≤ p ^ n := Nat.one_le_pow n p hp.pos
      have hpn_ge : p + 2 ≤ p ^ n := by zify [h1] at hC; nlinarith
      have hmul : p ^ n - p - 2 = (p + 1) * (2 * C - 1) := by
        zify [h1, show p ≤ p ^ n from by omega, show 2 ≤ p ^ n - p from by omega,
          show 1 ≤ 2 * C from by omega] at hC ⊢
        linarith
      rw [hB2_div, hmul, Nat.mul_div_right _ (by omega)]
    have hB0_eq : p ^ n - (2 + B1.card + B2.card) = ((p ^ n - 1) * (p - 1)) / (2 * (p + 1)) := by
      rw [hB1_eq, hB2_div]
      set q2 := (p ^ n - 1) / 2
      have h2_div : 2 * q2 = p ^ n - 1 := by omega
      have h4C_le : 4 * C ≤ p ^ n - 1 := by
        have : 4 * C ≤ 2 * (p + 1) * C := Nat.mul_le_mul_right C (by omega); omega
      have hle : 2 + q2 + (2 * C - 1) ≤ p ^ n := by omega
      have hmul_id : (p ^ n - 1) * (p - 1) =
          2 * (p + 1) * (p ^ n - (2 + q2 + (2 * C - 1))) := by
        zify [hp.pos, show 1 ≤ p ^ n from Nat.one_le_pow n p hp.pos, show 1 ≤ 2 * C from by omega,
          hle] at hC h2_div ⊢
        linear_combination (↑p + 1) * h2_div - 2 * hC
      rw [hmul_id, Nat.mul_div_right _ (by omega)]
    have hpart := cDiffSpectrumCount_of_partition
      (fun x : F ↦ cDiffEntry (halfPow p k : F → F) (-1) 1 x) hq
      B1 B2 h1B1 hn1B1 h1B2 hn1B2 hdisj h1_ne_neg1
      ((p + 3) / 4) ((p + 3) / 4) 1 ((p + 1) / 2)
      (by rw [hv1]; dsimp only [P]; congr 1; omega)
      (by rw [hvn1]; dsimp only [P]; simp only [ite_true, mul_one]; congr 1; omega)
      (fun b hb ↦ by rw [hvb1 b hb]; dsimp only [P])
      (fun b hb ↦ by rw [hvb2 b hb])
      hv0 i
    rw [hB0_eq, hB1_eq, hB2_eq] at hpart
    have hite : ∀ (a v : ℕ), (if a = i then v else 0) = if i = a then v else 0 := by
      intro a v; by_cases h : i = a <;> simp [h, eq_comm]
    simp only [hite] at hpart ⊢
    convert hpart using 1
    · congr 2
    · by_cases h34 : i = (p + 3) / 4 <;>
        simp only [h34, ↓reduceIte, add_zero, zero_add] <;> omega

/-- **Theorem 6** (`poddp+1/2-1`, odd $n$): for $p \equiv 1 \pmod 4$, $\gcd(n, k) = 1$,
$2n / \gcd(2n, k)$ even, and odd $n \ge 1$, the $(-1)$-differential spectrum multiplicities of
$F(x) = x^{(p^k + 1)/2}$ over $\mathbb{F}_{p^n}$ are
${}_{-1}\omega_0 = \frac{(p^n + 1)(p - 1)}{2(p + 1)}$,
${}_{-1}\omega_1 = \frac{p^n - 3}{2}$,
${}_{-1}\omega_{(p+3)/4} = 2$,
${}_{-1}\omega_{(p+1)/2} = \frac{p^n - p}{p + 1}$, and ${}_{-1}\omega_i = 0$ otherwise. -/
theorem cDiffSpectrumCount_halfPow_neg_one_mod_four_eq_one_of_odd {F : Type*} [Field F] [Finite F]
    {p n k : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) (hn : 1 ≤ n) (hk : 1 ≤ k)
    (hq : Nat.card F = p ^ n) (hcop : Nat.Coprime n k)
    (heven_div : Even (2 * n / Nat.gcd (2 * n) k)) (hn_odd : Odd n) (i : ℕ) :
    cDiffSpectrumCount (halfPow p k : F → F) (-1) i =
      if i = 0 then ((p ^ n + 1) * (p - 1)) / (2 * (p + 1))
      else if i = 1 then (p ^ n - 3) / 2
      else if i = (p + 3) / 4 then 2
      else if i = (p + 1) / 2 then (p ^ n - p) / (p + 1)
      else 0 := by
  have hp5 : 5 ≤ p := by have := hp.two_le; omega
  have h := halfPow_mod_four_eq_one_counts (F := F) hp hp4 hn hk hq hcop heven_div i
  rw [ite_eq_left_iff.mpr (fun h' ↦ absurd hn_odd h')] at h
  rw [h]
  by_cases hi0 : i = 0
  · simp only [hi0, show (1 : ℕ) ≠ 0 by omega, show (p + 3) / 4 ≠ 0 by omega,
      show (p + 1) / 2 ≠ 0 by omega, ↓reduceIte, add_zero]
  by_cases hi1 : i = 1
  · simp only [hi1, show (1 : ℕ) ≠ 0 by omega, show (0 : ℕ) ≠ 1 by omega,
      show (p + 3) / 4 ≠ 1 by omega, show (p + 1) / 2 ≠ 1 by omega, ↓reduceIte, zero_add, add_zero]
  by_cases hi2 : i = (p + 3) / 4
  · simp only [hi2, show (0 : ℕ) ≠ (p + 3) / 4 by omega, show (1 : ℕ) ≠ (p + 3) / 4 by omega,
      show (p + 3) / 4 ≠ 0 by omega, show (p + 3) / 4 ≠ 1 by omega,
      show (p + 1) / 2 ≠ (p + 3) / 4 by omega, ↓reduceIte, zero_add, add_zero]
  by_cases hi3 : i = (p + 1) / 2
  · simp only [hi3, show (0 : ℕ) ≠ (p + 1) / 2 by omega, show (1 : ℕ) ≠ (p + 1) / 2 by omega,
      show (p + 3) / 4 ≠ (p + 1) / 2 by omega, show (p + 1) / 2 ≠ 0 by omega,
      show (p + 1) / 2 ≠ 1 by omega, show (p + 1) / 2 ≠ (p + 3) / 4 by omega,
      ↓reduceIte, zero_add]
  simp only [hi0, hi1, hi2, hi3, Ne.symm hi0, Ne.symm hi1, Ne.symm hi2, Ne.symm hi3,
    ↓reduceIte, add_zero]

/-- **Theorem 6** (`poddp+1/2-1`, even $n$): for $p \equiv 1 \pmod 4$, $\gcd(n, k) = 1$,
$2n / \gcd(2n, k)$ even, and even $n \ge 1$, the $(-1)$-differential spectrum multiplicities of
$F(x) = x^{(p^k + 1)/2}$ over $\mathbb{F}_{p^n}$ are
${}_{-1}\omega_0 = \frac{(p^n - 1)(p - 1)}{2(p + 1)}$,
${}_{-1}\omega_1 = \frac{p^n - 1}{2}$,
${}_{-1}\omega_{(p+3)/4} = 2$,
${}_{-1}\omega_{(p+1)/2} = \frac{p^n - p - 2}{p + 1}$, and ${}_{-1}\omega_i = 0$ otherwise. -/
theorem cDiffSpectrumCount_halfPow_neg_one_mod_four_eq_one_of_even {F : Type*} [Field F] [Finite F]
    {p n k : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) (hn : 1 ≤ n) (hk : 1 ≤ k)
    (hq : Nat.card F = p ^ n) (hcop : Nat.Coprime n k)
    (heven_div : Even (2 * n / Nat.gcd (2 * n) k)) (hn_even : Even n) (i : ℕ) :
    cDiffSpectrumCount (halfPow p k : F → F) (-1) i =
      if i = 0 then ((p ^ n - 1) * (p - 1)) / (2 * (p + 1))
      else if i = 1 then (p ^ n - 1) / 2
      else if i = (p + 3) / 4 then 2
      else if i = (p + 1) / 2 then (p ^ n - p - 2) / (p + 1)
      else 0 := by
  have hp5 : 5 ≤ p := by have := hp.two_le; omega
  have h := halfPow_mod_four_eq_one_counts (F := F) hp hp4 hn hk hq hcop heven_div i
  rw [ite_eq_right_iff.mpr (fun h' ↦ absurd h' (Nat.not_odd_iff_even.mpr hn_even))] at h
  rw [h]
  by_cases hi0 : i = 0
  · simp only [hi0, show (1 : ℕ) ≠ 0 by omega, show (p + 3) / 4 ≠ 0 by omega,
      show (p + 1) / 2 ≠ 0 by omega, ↓reduceIte, add_zero]
  by_cases hi1 : i = 1
  · simp only [hi1, show (1 : ℕ) ≠ 0 by omega, show (0 : ℕ) ≠ 1 by omega,
      show (p + 3) / 4 ≠ 1 by omega, show (p + 1) / 2 ≠ 1 by omega, ↓reduceIte, zero_add, add_zero]
  by_cases hi2 : i = (p + 3) / 4
  · simp only [hi2, show (0 : ℕ) ≠ (p + 3) / 4 by omega, show (1 : ℕ) ≠ (p + 3) / 4 by omega,
      show (p + 3) / 4 ≠ 0 by omega, show (p + 3) / 4 ≠ 1 by omega,
      show (p + 1) / 2 ≠ (p + 3) / 4 by omega, ↓reduceIte, zero_add, add_zero]
  by_cases hi3 : i = (p + 1) / 2
  · simp only [hi3, show (0 : ℕ) ≠ (p + 1) / 2 by omega, show (1 : ℕ) ≠ (p + 1) / 2 by omega,
      show (p + 3) / 4 ≠ (p + 1) / 2 by omega, show (p + 1) / 2 ≠ 0 by omega,
      show (p + 1) / 2 ≠ 1 by omega, show (p + 1) / 2 ≠ (p + 3) / 4 by omega,
      ↓reduceIte, zero_add]
  simp only [hi0, hi1, hi2, hi3, Ne.symm hi0, Ne.symm hi1, Ne.symm hi2, Ne.symm hi3,
    ↓reduceIte, add_zero]

/-- The $(-1)$-differential uniformity of $F(x) = x^{(p^k + 1)/2}$ over $\mathbb{F}_{p^n}$ for
$p \equiv 1 \pmod 4$ is $(p + 3) / 4$ when $n = 1$ and $(p + 1) / 2$ when $n \ge 2$. -/
theorem cDiffUniformity_halfPow_neg_one_mod_four_eq_one {F : Type*} [Field F] [Finite F]
    {p n k : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) (hn : 1 ≤ n) (hk : 1 ≤ k)
    (hq : Nat.card F = p ^ n) (hcop : Nat.Coprime n k)
    (heven_div : Even (2 * n / Nat.gcd (2 * n) k)) :
    cDiffUniformity (halfPow p k : F → F) (-1) =
      if n = 1 then (p + 3) / 4 else (p + 1) / 2 := by
  have hp5 : 5 ≤ p := by have := hp.two_le; omega
  by_cases hn1 : n = 1
  · have hq1 : Nat.card F = p ^ 1 := hn1 ▸ hq
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hn1 h)]
    refine cDiffUniformity_halfPow_of_counts hp (by omega) le_rfl hk hq1 (hn1 ▸ hcop)
      (by omega) (fun h ↦ by omega) (fun i hi ↦ ?_) ?_
    · rw [cDiffSpectrumCount_halfPow_neg_one_mod_four_eq_one_of_odd hp hp4 le_rfl hk hq1
        (hn1 ▸ hcop) (hn1 ▸ heven_div) odd_one]
      simp only [pow_one, Nat.sub_self, Nat.zero_div]
      split_ifs <;> omega
    · rw [cDiffSpectrumCount_halfPow_neg_one_mod_four_eq_one_of_odd hp hp4 le_rfl hk hq1
        (hn1 ▸ hcop) (hn1 ▸ heven_div) odd_one]
      simp only [show (p + 3) / 4 ≠ 0 by omega, show (p + 3) / 4 ≠ 1 by omega, ↓reduceIte]
      omega
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hn1)]
    have hn2 : 2 ≤ n := by omega
    have hpn : p ^ 2 ≤ p ^ n := Nat.pow_le_pow_right hp.pos hn2
    have hp2_ge : 2 * p + 3 ≤ p ^ 2 := by nlinarith
    refine cDiffUniformity_halfPow_of_counts hp (by omega) hn hk hq hcop
      (by omega) (fun _ ↦ le_rfl) (fun i hi ↦ ?_) ?_
    · by_cases hn_odd : Odd n
      · rw [cDiffSpectrumCount_halfPow_neg_one_mod_four_eq_one_of_odd hp hp4 hn hk hq hcop
          heven_div hn_odd]; split_ifs <;> omega
      · rw [cDiffSpectrumCount_halfPow_neg_one_mod_four_eq_one_of_even hp hp4 hn hk hq hcop
          heven_div (Nat.not_odd_iff_even.mp hn_odd)]; split_ifs <;> omega
    · by_cases hn_odd : Odd n
      · rw [cDiffSpectrumCount_halfPow_neg_one_mod_four_eq_one_of_odd hp hp4 hn hk hq hcop
          heven_div hn_odd]
        simp only [show (p + 1) / 2 ≠ 0 by omega, show (p + 1) / 2 ≠ 1 by omega,
          show (p + 1) / 2 ≠ (p + 3) / 4 by omega, ↓reduceIte]
        exact Nat.div_pos (Nat.le_sub_of_add_le (by omega)) (by omega)
      · rw [cDiffSpectrumCount_halfPow_neg_one_mod_four_eq_one_of_even hp hp4 hn hk hq hcop
          heven_div (Nat.not_odd_iff_even.mp hn_odd)]
        simp only [show (p + 1) / 2 ≠ 0 by omega, show (p + 1) / 2 ≠ 1 by omega,
          show (p + 1) / 2 ≠ (p + 3) / 4 by omega, ↓reduceIte]
        exact Nat.div_pos (by rw [Nat.sub_sub]; exact Nat.le_sub_of_add_le (by omega)) (by omega)

/-- For $n \ge 2$ and $p \equiv 1 \pmod 4$, the $(-1)$-differential uniformity of
$F(x) = x^{(p^k + 1)/2}$ over $\mathbb{F}_{p^n}$ is $(p + 1) / 2$. -/
theorem cDiffUniformity_halfPow_neg_one_mod_four_eq_one_of_two_le {F : Type*} [Field F] [Finite F]
    {p n k : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) (hn : 2 ≤ n) (hk : 1 ≤ k)
    (hq : Nat.card F = p ^ n) (hcop : Nat.Coprime n k)
    (heven_div : Even (2 * n / Nat.gcd (2 * n) k)) :
    cDiffUniformity (halfPow p k : F → F) (-1) = (p + 1) / 2 := by
  rw [cDiffUniformity_halfPow_neg_one_mod_four_eq_one hp hp4 (by omega) hk hq hcop heven_div,
    ite_eq_right_iff.mpr (by omega)]

/-- **Theorem 6** (`poddp+1/2-1`, multiset form for odd $n \ge 2$): for $p \equiv 1 \pmod 4$,
$\gcd(n, k) = 1$, $2n / \gcd(2n, k)$ even, and odd $n \ge 2$, the $(-1)$-differential spectrum of
$F(x) = x^{(p^k + 1)/2}$ over $\mathbb{F}_{p^n}$ is
$\left\{ \frac{(p^n + 1)(p - 1)}{2(p + 1)}, \frac{p^n - 3}{2}, 2,
  \frac{p^n - p}{p + 1} \right\}$. -/
theorem cDiffSpectrum_halfPow_neg_one_mod_four_eq_one_of_odd {F : Type*} [Field F] [Finite F]
    {p n k : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) (hn : 2 ≤ n) (hk : 1 ≤ k)
    (hq : Nat.card F = p ^ n) (hcop : Nat.Coprime n k)
    (heven_div : Even (2 * n / Nat.gcd (2 * n) k)) (hn_odd : Odd n) :
    cDiffSpectrum (halfPow p k : F → F) (-1) =
      {((p ^ n + 1) * (p - 1)) / (2 * (p + 1)), (p ^ n - 3) / 2, 2, (p ^ n - p) / (p + 1)} := by
  have hp5 : 5 ≤ p := by have := hp.two_le; omega
  have hpn : p ^ 2 ≤ p ^ n := Nat.pow_le_pow_right hp.pos hn
  have hp2_ge : 2 * p + 3 ≤ p ^ 2 := by nlinarith
  have hm0 : 2 * (p + 1) ≤ (p ^ n + 1) * (p - 1) := by
    zify [show 1 ≤ p from by omega]; nlinarith
  exact cDiffSpectrum_of_four_counts (halfPow p k : F → F) (-1)
    0 1 ((p + 3) / 4) ((p + 1) / 2)
    (((p ^ n + 1) * (p - 1)) / (2 * (p + 1))) ((p ^ n - 3) / 2) 2 ((p ^ n - p) / (p + 1))
    (by decide) (by omega) (by omega)
    (Nat.div_pos hm0 (by omega)) (by omega) (by decide)
    (Nat.div_pos (Nat.le_sub_of_add_le (by omega)) (by omega))
    (cDiffUniformity_halfPow_neg_one_mod_four_eq_one_of_two_le hp hp4 hn hk hq hcop heven_div)
    (cDiffSpectrumCount_halfPow_neg_one_mod_four_eq_one_of_odd hp hp4 (by omega) hk hq hcop
      heven_div hn_odd)

/-- **Theorem 6** (`poddp+1/2-1`, multiset form for even $n \ge 1$): for $p \equiv 1 \pmod 4$,
$\gcd(n, k) = 1$, $2n / \gcd(2n, k)$ even, and even $n \ge 1$, the $(-1)$-differential spectrum of
$F(x) = x^{(p^k + 1)/2}$ over $\mathbb{F}_{p^n}$ is
$\left\{ \frac{(p^n - 1)(p - 1)}{2(p + 1)}, \frac{p^n - 1}{2}, 2,
  \frac{p^n - p - 2}{p + 1} \right\}$. -/
theorem cDiffSpectrum_halfPow_neg_one_mod_four_eq_one_of_even {F : Type*} [Field F] [Finite F]
    {p n k : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) (hn : 1 ≤ n) (hk : 1 ≤ k)
    (hq : Nat.card F = p ^ n) (hcop : Nat.Coprime n k)
    (heven_div : Even (2 * n / Nat.gcd (2 * n) k)) (hn_even : Even n) :
    cDiffSpectrum (halfPow p k : F → F) (-1) =
      {((p ^ n - 1) * (p - 1)) / (2 * (p + 1)), (p ^ n - 1) / 2, 2, (p ^ n - p - 2) / (p + 1)} := by
  have hp5 : 5 ≤ p := by have := hp.two_le; omega
  have hn2 : 2 ≤ n := by rcases hn_even with ⟨r, rfl⟩; omega
  have hpn : p ^ 2 ≤ p ^ n := Nat.pow_le_pow_right hp.pos hn2
  have hp2_ge : 2 * p + 3 ≤ p ^ 2 := by nlinarith
  have hm0 : 2 * (p + 1) ≤ (p ^ n - 1) * (p - 1) := by
    zify [show 1 ≤ p from by omega, show 1 ≤ p ^ n from by omega]; nlinarith
  exact cDiffSpectrum_of_four_counts (halfPow p k : F → F) (-1)
    0 1 ((p + 3) / 4) ((p + 1) / 2)
    (((p ^ n - 1) * (p - 1)) / (2 * (p + 1))) ((p ^ n - 1) / 2) 2 ((p ^ n - p - 2) / (p + 1))
    (by decide) (by omega) (by omega)
    (Nat.div_pos hm0 (by omega)) (by omega) (by decide)
    (Nat.div_pos (by rw [Nat.sub_sub]; exact Nat.le_sub_of_add_le (by omega)) (by omega))
    (cDiffUniformity_halfPow_neg_one_mod_four_eq_one_of_two_le hp hp4 hn2 hk hq hcop heven_div)
    (cDiffSpectrumCount_halfPow_neg_one_mod_four_eq_one_of_even hp hp4 hn hk hq hcop
      heven_div hn_even)

/-! ### Theorem 7 (`poddp+1/2-3`): Case $p > 7$ and $p \equiv 3 \pmod 4$ -/

private lemma halfPow_mod_four_eq_three_counts {F : Type*} [Field F] [Finite F] {p n k : ℕ}
    (hp : p.Prime) (hp7 : 7 < p) (hp4 : p % 4 = 3) (hn : 1 ≤ n) (hk : 1 ≤ k)
    (hq : Nat.card F = p ^ n) (hcop : Nat.Coprime n k)
    (heven_div : Even (2 * n / Nat.gcd (2 * n) k)) (i : ℕ) :
    cDiffSpectrumCount (halfPow p k : F → F) (-1) i =
      if Odd n then
        (if 0 = i then (p ^ n * (3 * p - 1) - (p + 5)) / (4 * (p + 1)) else 0) +
        (if 2 = i then (p ^ n - 3) / 4 else 0) +
        (if (p + 1) / 4 = i then 1 else 0) +
        (if (p + 5) / 4 = i then 1 else 0) +
        (if (p + 1) / 2 = i then (p ^ n - p) / (p + 1) else 0)
      else
        (if 0 = i then ((p ^ n - 1) * (3 * p - 1)) / (4 * (p + 1)) else 0) +
        (if 2 = i then (p ^ n - 1) / 4 else 0) +
        (if (p + 1) / 4 = i then 1 else 0) +
        (if (p + 5) / 4 = i then 1 else 0) +
        (if (p + 1) / 2 = i then (p ^ n - p - 2) / (p + 1) else 0) := by
  classical
  let _ := Fintype.ofFinite F
  have hp2 : p ≠ 2 := by omega
  have hp_odd : Odd p := hp.odd_of_ne_two hp2
  have hk_odd : Odd k := odd_k_of_coprime_even_div hcop heven_div
  have hcharF : CharP F p := charP_of_natCard_prime_pow F hp hn hq
  have h2F : (2 : F) ≠ 0 := Ring.two_ne_zero (by rw [ringChar.eq_iff.mpr hcharF]; exact hp2)
  have h1_ne_neg1 : (1 : F) ≠ -1 := fun h ↦ h2F (by linear_combination h)
  have hgcd_both := gcd_s1_s2_counts hp_odd hk hn hcop hk_odd
  rw [cDiffSpectrumCount_eq_card_filter]
  by_cases hn_odd : Odd n
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hn_odd h)]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hn_odd h),
      ite_eq_right_iff.mpr (fun h ↦ by omega)] at hgcd_both
    obtain ⟨B, hB, hBodd⟩ := odd_pow_add_one_div_add_one hp_odd hn_odd
    have hp_pow4 : p ^ n % 4 = 3 := by
      rcases hn_odd with ⟨m, rfl⟩
      have hp2_mod : p ^ 2 % 4 = 1 := by
        have hp_eq : p = 4 * (p / 4) + 3 := by omega
        have h4 : p ^ 2 = 4 * ((p / 4) * (4 * (p / 4) + 6) + 2) + 1 := by
          conv_lhs => rw [hp_eq]
          ring
        omega
      rw [pow_add, pow_one, pow_mul, Nat.mul_mod, Nat.pow_mod, hp2_mod, one_pow, Nat.one_mod]
      omega
    let P : HalfPowParams p n :=
      { k1 := p + 1, k2 := 4, c1 := 2 * B, c2 := (p ^ n - 1) / 2,
        neg1Mem1 := true, neg1Mem2 := false,
        hk1_mul := by rw [hB]; ring, hk2_mul := by omega,
        hnot_four := fun h4 ↦ by
          have : 4 ∣ (p ^ n - 1) / 2 := dvd_trans h4 (Nat.gcd_dvd_right _ _); omega,
        hneg1_1 := by simp,
        hneg1_2 := by
          simp only [Bool.false_eq_true, false_iff, Nat.not_even_iff_odd]
          exact ⟨(p ^ n - 1) / 4, by omega⟩ }
    obtain ⟨B1, B2, h1B1, hn1B1, h1B2, hn1B2, hdisj, hB1c, hB2c, hv1, hvn1, hvb1, hvb2, hv0⟩ :=
      cDiffEntry_halfPow_distribution (k := k) hp hp2 hn hq P hgcd_both.1.symm hgcd_both.2.symm
    have hB1 : 1 ≤ B := by rcases hBodd with ⟨r, rfl⟩; omega
    have hB1_div : B1.card = B - 1 := by
      have hsub1 : P.c1 - (if P.neg1Mem1 then 2 else 1) = 2 * (B - 1) := by
        dsimp only [P]; simp; omega
      rw [hB1c, hsub1, Nat.mul_div_right _ (by decide)]
    have hB1_eq : B1.card = (p ^ n - p) / (p + 1) := by
      have hpn_ge : p ≤ p ^ n := Nat.le_self_pow (by omega) p
      have hmul : p ^ n - p = (p + 1) * (B - 1) := by zify [hpn_ge, hB1] at hB ⊢; linarith
      rw [hB1_div, hmul, Nat.mul_div_right _ (by omega)]
    have hB2_eq : B2.card = (p ^ n - 3) / 4 := by
      dsimp only [P] at hB2c; simp only [Bool.false_eq_true, ↓reduceIte] at hB2c; rw [hB2c]; omega
    have hB0_eq : p ^ n - (2 + B1.card + B2.card) =
        (p ^ n * (3 * p - 1) - (p + 5)) / (4 * (p + 1)) := by
      rw [hB1_div, hB2_eq]
      set q4 := (p ^ n - 3) / 4
      have h4_div : 4 * q4 = p ^ n - 3 := by omega
      have hpn_ge : p ≤ p ^ n := Nat.le_self_pow (by omega) p
      have h12B : 12 * B ≤ (p + 1) * B := Nat.mul_le_mul_right B (by omega)
      have hprod_ge : p + 5 ≤ p ^ n * (3 * p - 1) := by
        have : 8 ≤ p ^ n := le_trans (by omega : 8 ≤ p) (Nat.le_self_pow (by omega) p)
        have : 23 ≤ 3 * p - 1 := by omega
        nlinarith
      have hmul_id : p ^ n * (3 * p - 1) - (p + 5) =
          4 * (p + 1) * (p ^ n - (2 + (B - 1) + q4)) := by
        have hpn3 : 3 ≤ p ^ n := le_trans (by omega : 3 ≤ p) (Nat.le_self_pow (by omega) p)
        zify [hp.pos, hpn3, show 1 ≤ 3 * p from by omega, hB1, hprod_ge,
          show 2 + (B - 1) + q4 ≤ p ^ n from by omega] at hB h4_div ⊢
        linear_combination -4 * hB + (↑p + 1) * h4_div
      rw [hmul_id, Nat.mul_div_right _ (by omega)]
    have hpart := cDiffSpectrumCount_of_partition
      (fun x : F ↦ cDiffEntry (halfPow p k : F → F) (-1) 1 x) hq
      B1 B2 h1B1 hn1B1 h1B2 hn1B2 hdisj h1_ne_neg1
      ((p + 5) / 4) ((p + 1) / 4) ((p + 1) / 2) 2
      (by rw [hv1]; dsimp only [P])
      (by rw [hvn1]; dsimp only [P]; simp only [Bool.false_eq_true, ↓reduceIte, mul_one, mul_zero,
          add_zero])
      (fun b hb ↦ by rw [hvb1 b hb])
      (fun b hb ↦ by rw [hvb2 b hb]; dsimp only [P])
      hv0 i
    rw [hB0_eq, hB1_eq, hB2_eq] at hpart
    have hite : ∀ (a v : ℕ), (if a = i then v else 0) = if i = a then v else 0 := by
      intro a v; by_cases h : i = a <;> simp [h, eq_comm]
    simp only [hite] at hpart ⊢
    convert hpart using 1
    · congr 2
    · ac_rfl
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hn_odd)]
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hn_odd),
      ite_eq_right_iff.mpr (fun h ↦ by omega)] at hgcd_both
    have hn_even : Even n := Nat.not_odd_iff_even.mp hn_odd
    obtain ⟨C, hC⟩ := two_mul_add_one_dvd_pow_even_sub_one hp_odd hn_even
    have hp_pow4 : p ^ n % 4 = 1 := by
      rcases hn_even with ⟨m, rfl⟩
      have hp2_mod : p ^ 2 % 4 = 1 := by
        have hp_eq : p = 4 * (p / 4) + 3 := by omega
        have h4 : p ^ 2 = 4 * ((p / 4) * (4 * (p / 4) + 6) + 2) + 1 := by
          conv_lhs => rw [hp_eq]
          ring
        omega
      rw [← two_mul, pow_mul, Nat.pow_mod, hp2_mod, one_pow, Nat.one_mod]
    let P : HalfPowParams p n :=
      { k1 := 4, k2 := p + 1, c1 := (p ^ n + 1) / 2, c2 := 4 * C,
        neg1Mem1 := false, neg1Mem2 := true,
        hk1_mul := by omega, hk2_mul := by rw [hC]; ring,
        hnot_four := fun h4 ↦ by
          have : 4 ∣ (p ^ n + 1) / 2 := dvd_trans h4 (Nat.gcd_dvd_left _ _); omega,
        hneg1_1 := by
          simp only [Bool.false_eq_true, false_iff, Nat.not_even_iff_odd]
          exact ⟨(p ^ n + 1) / 4, by omega⟩,
        hneg1_2 := by simp [show 4 * C = 2 * (2 * C) by ring] }
    obtain ⟨B1, B2, h1B1, hn1B1, h1B2, hn1B2, hdisj, hB1c, hB2c, hv1, hvn1, hvb1, hvb2, hv0⟩ :=
      cDiffEntry_halfPow_distribution (k := k) hp hp2 hn hq P hgcd_both.1.symm hgcd_both.2.symm
    have hC1 : 1 ≤ C := by
      rcases eq_or_ne C 0 with rfl | _
      · simp at hC; have : 1 < p ^ n := Nat.one_lt_pow (by omega) hp.one_lt; omega
      · omega
    have hB1_eq : B1.card = (p ^ n - 1) / 4 := by
      dsimp only [P] at hB1c; simp only [Bool.false_eq_true, ↓reduceIte] at hB1c; rw [hB1c]; omega
    have hB2_div : B2.card = 2 * C - 1 := by
      have hsub2 : P.c2 - (if P.neg1Mem2 then 2 else 1) = 2 * (2 * C - 1) := by
        dsimp only [P]; simp; omega
      rw [hB2c, hsub2, Nat.mul_div_right _ (by decide)]
    have hB2_eq : B2.card = (p ^ n - p - 2) / (p + 1) := by
      have h1 : 1 ≤ p ^ n := Nat.one_le_pow n p hp.pos
      have hpn_ge : p + 2 ≤ p ^ n := by zify [h1] at hC; nlinarith
      have hmul : p ^ n - p - 2 = (p + 1) * (2 * C - 1) := by
        zify [h1, show p ≤ p ^ n from by omega, show 2 ≤ p ^ n - p from by omega,
          show 1 ≤ 2 * C from by omega] at hC ⊢
        linarith
      rw [hB2_div, hmul, Nat.mul_div_right _ (by omega)]
    have hB0_eq : p ^ n - (2 + B1.card + B2.card) =
        ((p ^ n - 1) * (3 * p - 1)) / (4 * (p + 1)) := by
      rw [hB1_eq, hB2_div]
      set q4 := (p ^ n - 1) / 4
      have h4_div : 4 * q4 = p ^ n - 1 := by omega
      have h4C_le : 4 * C ≤ p ^ n - 1 := by
        have : 4 * C ≤ 2 * (p + 1) * C := Nat.mul_le_mul_right C (by omega); omega
      have hle : 2 + q4 + (2 * C - 1) ≤ p ^ n := by omega
      have hmul_id : (p ^ n - 1) * (3 * p - 1) =
          4 * (p + 1) * (p ^ n - (2 + q4 + (2 * C - 1))) := by
        zify [hp.pos, show 1 ≤ p ^ n from Nat.one_le_pow n p hp.pos, show 1 ≤ 2 * C from by omega,
          show 1 ≤ 3 * p from by omega, hle] at hC h4_div ⊢
        linear_combination (↑p + 1) * h4_div - 4 * hC
      rw [hmul_id, Nat.mul_div_right _ (by omega)]
    have hpart := cDiffSpectrumCount_of_partition
      (fun x : F ↦ cDiffEntry (halfPow p k : F → F) (-1) 1 x) hq
      B1 B2 h1B1 hn1B1 h1B2 hn1B2 hdisj h1_ne_neg1
      ((p + 5) / 4) ((p + 1) / 4) 2 ((p + 1) / 2)
      (by rw [hv1]; dsimp only [P]; congr 1; omega)
      (by rw [hvn1]; dsimp only [P]; simp only [Bool.false_eq_true, ↓reduceIte, mul_one, mul_zero,
          zero_add])
      (fun b hb ↦ by rw [hvb1 b hb]; dsimp only [P])
      (fun b hb ↦ by rw [hvb2 b hb])
      hv0 i
    rw [hB0_eq, hB1_eq, hB2_eq] at hpart
    have hite : ∀ (a v : ℕ), (if a = i then v else 0) = if i = a then v else 0 := by
      intro a v; by_cases h : i = a <;> simp [h, eq_comm]
    simp only [hite] at hpart ⊢
    convert hpart using 1
    · congr 2
    · ac_rfl

private lemma eval_five_counts {k0 k1 k2 k3 k4 v0 v1 v2 v3 v4 : ℕ}
    (h01 : k0 ≠ k1) (h02 : k0 ≠ k2) (h03 : k0 ≠ k3) (h04 : k0 ≠ k4)
    (h12 : k1 ≠ k2) (h13 : k1 ≠ k3) (h14 : k1 ≠ k4)
    (h23 : k2 ≠ k3) (h24 : k2 ≠ k4) (h34 : k3 ≠ k4) (i : ℕ) :
    (if k0 = i then v0 else 0) + (if k1 = i then v1 else 0) + (if k2 = i then v2 else 0) +
      (if k3 = i then v3 else 0) + (if k4 = i then v4 else 0) =
      if i = k0 then v0 else if i = k1 then v1 else if i = k2 then v2
      else if i = k3 then v3 else if i = k4 then v4 else 0 := by
  by_cases hi0 : i = k0
  · simp only [hi0, h01.symm, h02.symm, h03.symm, h04.symm, ↓reduceIte, add_zero]
  by_cases hi1 : i = k1
  · simp only [hi1, h01, h01.symm, h12.symm, h13.symm, h14.symm, ↓reduceIte, zero_add, add_zero]
  by_cases hi2 : i = k2
  · simp only [hi2, h02, h12, h02.symm, h12.symm, h23.symm, h24.symm, ↓reduceIte, zero_add,
      add_zero]
  by_cases hi3 : i = k3
  · simp only [hi3, h03, h13, h23, h03.symm, h13.symm, h23.symm, h34.symm, ↓reduceIte, zero_add,
      add_zero]
  by_cases hi4 : i = k4
  · simp only [hi4, h04, h14, h24, h34, h04.symm, h14.symm, h24.symm, h34.symm, ↓reduceIte,
      zero_add]
  simp only [hi0, hi1, hi2, hi3, hi4, Ne.symm hi0, Ne.symm hi1, Ne.symm hi2, Ne.symm hi3,
    Ne.symm hi4, ↓reduceIte, add_zero]

/-- **Theorem 7** (`poddp+1/2-3`, odd $n$): for $p > 7$ with $p \equiv 3 \pmod 4$, $\gcd(n, k) = 1$,
$2n / \gcd(2n, k)$ even, and odd $n \ge 1$, the $(-1)$-differential spectrum multiplicities of
$F(x) = x^{(p^k + 1)/2}$ over $\mathbb{F}_{p^n}$ are
${}_{-1}\omega_0 = \frac{p^n(3p - 1) - (p + 5)}{4(p + 1)}$,
${}_{-1}\omega_2 = \frac{p^n - 3}{4}$,
${}_{-1}\omega_{(p+1)/4} = 1$,
${}_{-1}\omega_{(p+5)/4} = 1$,
${}_{-1}\omega_{(p+1)/2} = \frac{p^n - p}{p + 1}$, and ${}_{-1}\omega_i = 0$ otherwise. -/
theorem cDiffSpectrumCount_halfPow_neg_one_mod_four_eq_three_of_odd {F : Type*} [Field F] [Finite F]
    {p n k : ℕ} (hp : p.Prime) (hp7 : 7 < p) (hp4 : p % 4 = 3) (hn : 1 ≤ n) (hk : 1 ≤ k)
    (hq : Nat.card F = p ^ n) (hcop : Nat.Coprime n k)
    (heven_div : Even (2 * n / Nat.gcd (2 * n) k)) (hn_odd : Odd n) (i : ℕ) :
    cDiffSpectrumCount (halfPow p k : F → F) (-1) i =
      if i = 0 then (p ^ n * (3 * p - 1) - (p + 5)) / (4 * (p + 1))
      else if i = 2 then (p ^ n - 3) / 4
      else if i = (p + 1) / 4 then 1
      else if i = (p + 5) / 4 then 1
      else if i = (p + 1) / 2 then (p ^ n - p) / (p + 1)
      else 0 := by
  have h := halfPow_mod_four_eq_three_counts (F := F) hp hp7 hp4 hn hk hq hcop heven_div i
  rw [ite_eq_left_iff.mpr (fun h' ↦ absurd hn_odd h')] at h
  exact h.trans (eval_five_counts (by decide) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) i)

/-- **Theorem 7** (`poddp+1/2-3`, even $n$): for $p > 7$ with $p \equiv 3 \pmod 4$,
$\gcd(n, k) = 1$, $2n / \gcd(2n, k)$ even, and even $n \ge 1$, the $(-1)$-differential spectrum
multiplicities of $F(x) = x^{(p^k + 1)/2}$ over $\mathbb{F}_{p^n}$ are
${}_{-1}\omega_0 = \frac{(p^n - 1)(3p - 1)}{4(p + 1)}$,
${}_{-1}\omega_2 = \frac{p^n - 1}{4}$,
${}_{-1}\omega_{(p+1)/4} = 1$,
${}_{-1}\omega_{(p+5)/4} = 1$,
${}_{-1}\omega_{(p+1)/2} = \frac{p^n - p - 2}{p + 1}$, and ${}_{-1}\omega_i = 0$ otherwise. -/
theorem cDiffSpectrumCount_halfPow_neg_one_mod_four_eq_three_of_even
    {F : Type*} [Field F] [Finite F]
    {p n k : ℕ} (hp : p.Prime) (hp7 : 7 < p) (hp4 : p % 4 = 3) (hn : 1 ≤ n) (hk : 1 ≤ k)
    (hq : Nat.card F = p ^ n) (hcop : Nat.Coprime n k)
    (heven_div : Even (2 * n / Nat.gcd (2 * n) k)) (hn_even : Even n) (i : ℕ) :
    cDiffSpectrumCount (halfPow p k : F → F) (-1) i =
      if i = 0 then ((p ^ n - 1) * (3 * p - 1)) / (4 * (p + 1))
      else if i = 2 then (p ^ n - 1) / 4
      else if i = (p + 1) / 4 then 1
      else if i = (p + 5) / 4 then 1
      else if i = (p + 1) / 2 then (p ^ n - p - 2) / (p + 1)
      else 0 := by
  have h := halfPow_mod_four_eq_three_counts (F := F) hp hp7 hp4 hn hk hq hcop heven_div i
  rw [ite_eq_right_iff.mpr (fun h' ↦ absurd h' (Nat.not_odd_iff_even.mpr hn_even))] at h
  exact h.trans (eval_five_counts (by decide) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) i)

/-- The $(-1)$-differential uniformity of $F(x) = x^{(p^k + 1)/2}$ over $\mathbb{F}_{p^n}$ for
$p > 7$ with $p \equiv 3 \pmod 4$ is $(p + 5) / 4$ when $n = 1$ and $(p + 1) / 2$ when $n \ge 2$. -/
theorem cDiffUniformity_halfPow_neg_one_mod_four_eq_three {F : Type*} [Field F] [Finite F]
    {p n k : ℕ} (hp : p.Prime) (hp7 : 7 < p) (hp4 : p % 4 = 3) (hn : 1 ≤ n) (hk : 1 ≤ k)
    (hq : Nat.card F = p ^ n) (hcop : Nat.Coprime n k)
    (heven_div : Even (2 * n / Nat.gcd (2 * n) k)) :
    cDiffUniformity (halfPow p k : F → F) (-1) =
      if n = 1 then (p + 5) / 4 else (p + 1) / 2 := by
  by_cases hn1 : n = 1
  · have hq1 : Nat.card F = p ^ 1 := hn1 ▸ hq
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hn1 h)]
    refine cDiffUniformity_halfPow_of_counts hp (by omega) le_rfl hk hq1 (hn1 ▸ hcop)
      (by omega) (fun h ↦ by omega) (fun i hi ↦ ?_) ?_
    · rw [cDiffSpectrumCount_halfPow_neg_one_mod_four_eq_three_of_odd hp hp7 hp4 le_rfl hk hq1
        (hn1 ▸ hcop) (hn1 ▸ heven_div) odd_one]
      simp only [pow_one, Nat.sub_self, Nat.zero_div]
      split_ifs <;> omega
    · rw [cDiffSpectrumCount_halfPow_neg_one_mod_four_eq_three_of_odd hp hp7 hp4 le_rfl hk hq1
        (hn1 ▸ hcop) (hn1 ▸ heven_div) odd_one]
      simp only [show (p + 5) / 4 ≠ 0 by omega, show (p + 5) / 4 ≠ 2 by omega,
        show (p + 5) / 4 ≠ (p + 1) / 4 by omega, ↓reduceIte]
      omega
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hn1)]
    have hn2 : 2 ≤ n := by omega
    have hpn : p ^ 2 ≤ p ^ n := Nat.pow_le_pow_right hp.pos hn2
    have hp2_ge : 2 * p + 3 ≤ p ^ 2 := by nlinarith
    refine cDiffUniformity_halfPow_of_counts hp (by omega) hn hk hq hcop
      (by omega) (fun _ ↦ le_rfl) (fun i hi ↦ ?_) ?_
    · by_cases hn_odd : Odd n
      · rw [cDiffSpectrumCount_halfPow_neg_one_mod_four_eq_three_of_odd hp hp7 hp4 hn hk hq hcop
          heven_div hn_odd]; split_ifs <;> omega
      · rw [cDiffSpectrumCount_halfPow_neg_one_mod_four_eq_three_of_even hp hp7 hp4 hn hk hq hcop
          heven_div (Nat.not_odd_iff_even.mp hn_odd)]; split_ifs <;> omega
    · by_cases hn_odd : Odd n
      · rw [cDiffSpectrumCount_halfPow_neg_one_mod_four_eq_three_of_odd hp hp7 hp4 hn hk hq hcop
          heven_div hn_odd]
        simp only [show (p + 1) / 2 ≠ 0 by omega, show (p + 1) / 2 ≠ 2 by omega,
          show (p + 1) / 2 ≠ (p + 1) / 4 by omega, show (p + 1) / 2 ≠ (p + 5) / 4 by omega,
          ↓reduceIte]
        exact Nat.div_pos (Nat.le_sub_of_add_le (by omega)) (by omega)
      · rw [cDiffSpectrumCount_halfPow_neg_one_mod_four_eq_three_of_even hp hp7 hp4 hn hk hq hcop
          heven_div (Nat.not_odd_iff_even.mp hn_odd)]
        simp only [show (p + 1) / 2 ≠ 0 by omega, show (p + 1) / 2 ≠ 2 by omega,
          show (p + 1) / 2 ≠ (p + 1) / 4 by omega, show (p + 1) / 2 ≠ (p + 5) / 4 by omega,
          ↓reduceIte]
        exact Nat.div_pos (by rw [Nat.sub_sub]; exact Nat.le_sub_of_add_le (by omega)) (by omega)

/-- For $n \ge 2$ and $p > 7$ with $p \equiv 3 \pmod 4$, the $(-1)$-differential uniformity of
$F(x) = x^{(p^k + 1)/2}$ over $\mathbb{F}_{p^n}$ is $(p + 1) / 2$. -/
theorem cDiffUniformity_halfPow_neg_one_mod_four_eq_three_of_two_le {F : Type*} [Field F] [Finite F]
    {p n k : ℕ} (hp : p.Prime) (hp7 : 7 < p) (hp4 : p % 4 = 3) (hn : 2 ≤ n) (hk : 1 ≤ k)
    (hq : Nat.card F = p ^ n) (hcop : Nat.Coprime n k)
    (heven_div : Even (2 * n / Nat.gcd (2 * n) k)) :
    cDiffUniformity (halfPow p k : F → F) (-1) = (p + 1) / 2 := by
  rw [cDiffUniformity_halfPow_neg_one_mod_four_eq_three hp hp7 hp4 (by omega) hk hq hcop heven_div,
    ite_eq_right_iff.mpr (by omega)]

/-- **Theorem 7** (`poddp+1/2-3`, multiset form for odd $n \ge 2$): for $p > 7$ with
$p \equiv 3 \pmod 4$, $\gcd(n, k) = 1$, $2n / \gcd(2n, k)$ even, and odd $n \ge 2$, the
$(-1)$-differential spectrum of $F(x) = x^{(p^k + 1)/2}$ over $\mathbb{F}_{p^n}$ is
$\left\{ \frac{p^n(3p - 1) - (p + 5)}{4(p + 1)}, \frac{p^n - 3}{4}, 1, 1,
  \frac{p^n - p}{p + 1} \right\}$. -/
theorem cDiffSpectrum_halfPow_neg_one_mod_four_eq_three_of_odd {F : Type*} [Field F] [Finite F]
    {p n k : ℕ} (hp : p.Prime) (hp7 : 7 < p) (hp4 : p % 4 = 3) (hn : 2 ≤ n) (hk : 1 ≤ k)
    (hq : Nat.card F = p ^ n) (hcop : Nat.Coprime n k)
    (heven_div : Even (2 * n / Nat.gcd (2 * n) k)) (hn_odd : Odd n) :
    cDiffSpectrum (halfPow p k : F → F) (-1) =
      {(p ^ n * (3 * p - 1) - (p + 5)) / (4 * (p + 1)), (p ^ n - 3) / 4, 1, 1,
        (p ^ n - p) / (p + 1)} := by
  have hpn : p ^ 2 ≤ p ^ n := Nat.pow_le_pow_right hp.pos hn
  have hp2_ge : 2 * p + 3 ≤ p ^ 2 := by nlinarith
  have hm0 : 4 * (p + 1) ≤ p ^ n * (3 * p - 1) - (p + 5) := by
    have hp5 : p + 5 ≤ p ^ n * (3 * p - 1) := by
      have : 11 ≤ p ^ n := le_trans (by omega : 11 ≤ p) (Nat.le_self_pow (by omega) p)
      nlinarith [show 23 ≤ 3 * p - 1 by omega]
    zify [show 1 ≤ 3 * p from by omega, hp5]; nlinarith
  exact cDiffSpectrum_of_five_counts (halfPow p k : F → F) (-1)
    0 2 ((p + 1) / 4) ((p + 5) / 4) ((p + 1) / 2)
    ((p ^ n * (3 * p - 1) - (p + 5)) / (4 * (p + 1))) ((p ^ n - 3) / 4) 1 1 ((p ^ n - p) / (p + 1))
    (by decide) (by omega) (by omega) (by omega)
    (Nat.div_pos hm0 (by omega)) (by omega) (by decide) (by decide)
    (Nat.div_pos (Nat.le_sub_of_add_le (by omega)) (by omega))
    (cDiffUniformity_halfPow_neg_one_mod_four_eq_three_of_two_le hp hp7 hp4 hn hk hq hcop heven_div)
    (cDiffSpectrumCount_halfPow_neg_one_mod_four_eq_three_of_odd hp hp7 hp4 (by omega) hk hq hcop
      heven_div hn_odd)

/-- **Theorem 7** (`poddp+1/2-3`, multiset form for even $n \ge 1$): for $p > 7$ with
$p \equiv 3 \pmod 4$, $\gcd(n, k) = 1$, $2n / \gcd(2n, k)$ even, and even $n \ge 1$, the
$(-1)$-differential spectrum of $F(x) = x^{(p^k + 1)/2}$ over $\mathbb{F}_{p^n}$ is
$\left\{ \frac{(p^n - 1)(3p - 1)}{4(p + 1)}, \frac{p^n - 1}{4}, 1, 1,
  \frac{p^n - p - 2}{p + 1} \right\}$. -/
theorem cDiffSpectrum_halfPow_neg_one_mod_four_eq_three_of_even {F : Type*} [Field F] [Finite F]
    {p n k : ℕ} (hp : p.Prime) (hp7 : 7 < p) (hp4 : p % 4 = 3) (hn : 1 ≤ n) (hk : 1 ≤ k)
    (hq : Nat.card F = p ^ n) (hcop : Nat.Coprime n k)
    (heven_div : Even (2 * n / Nat.gcd (2 * n) k)) (hn_even : Even n) :
    cDiffSpectrum (halfPow p k : F → F) (-1) =
      {((p ^ n - 1) * (3 * p - 1)) / (4 * (p + 1)), (p ^ n - 1) / 4, 1, 1,
        (p ^ n - p - 2) / (p + 1)} := by
  have hn2 : 2 ≤ n := by rcases hn_even with ⟨r, rfl⟩; omega
  have hpn : p ^ 2 ≤ p ^ n := Nat.pow_le_pow_right hp.pos hn2
  have hp2_ge : 2 * p + 3 ≤ p ^ 2 := by nlinarith
  have hm0 : 4 * (p + 1) ≤ (p ^ n - 1) * (3 * p - 1) := by
    zify [show 1 ≤ p ^ n from by omega, show 1 ≤ 3 * p from by omega]; nlinarith
  exact cDiffSpectrum_of_five_counts (halfPow p k : F → F) (-1)
    0 2 ((p + 1) / 4) ((p + 5) / 4) ((p + 1) / 2)
    (((p ^ n - 1) * (3 * p - 1)) / (4 * (p + 1))) ((p ^ n - 1) / 4) 1 1 ((p ^ n - p - 2) / (p + 1))
    (by decide) (by omega) (by omega) (by omega)
    (Nat.div_pos hm0 (by omega)) (by omega) (by decide) (by decide)
    (Nat.div_pos (by rw [Nat.sub_sub]; exact Nat.le_sub_of_add_le (by omega)) (by omega))
    (cDiffUniformity_halfPow_neg_one_mod_four_eq_three_of_two_le
      hp hp7 hp4 hn2 hk hq hcop heven_div)
    (cDiffSpectrumCount_halfPow_neg_one_mod_four_eq_three_of_even hp hp7 hp4 hn hk hq hcop
      heven_div hn_even)

end MainTheorems

end Papers.arxiv_2201_06172

end
