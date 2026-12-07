module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valentina Grazian, Carmine Monetta,
   Marialaura Noce, "On the structure of finite groups determined by the arithmetic and
   geometric means of element orders", arXiv:2212.13770v2, https://arxiv.org/abs/2212.13770v2,
   published in Comm. Algebra 52 (2024), no. 7, 2715-2723, DOI:
   https://doi.org/10.1080/00927872.2024.2305283. Original paper copyright (c) 2022-2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.OrderOfElement.ElementOrderMean.Basic
public import PaperLib.GroupTheory.Finite.UpperPSeries
public import PaperLib.GroupTheory.Nilpotent.Supersolvable

import PaperLib.GroupTheory.OrderOfElement.ElementOrderMean.SemidirectProd
import PaperLib.GroupTheory.OrderOfElement.ElementOrderMean.SumDihedralCriteria
import PaperLib.GroupTheory.Finite.PCriterion
import PaperLib.GroupTheory.Nilpotent.FiniteSupersolvable
import Mathlib.Tactic.Positivity
import Papers.arxiv_2212_13770.PNilpotency
import Papers.arxiv_2212_13770.Properties

/-!
# Theorem C, Structural Corollaries, and Joint Non-Vacuity Witnesses

Formalization under standard Lean axioms of the Baniasad Azad–Khosravi structure theorem for
$\psi''(G) > \psi''(D_{2 p})$, Theorem C (cyclicity for $p = 3$, nilpotency for $p \le 5$,
supersolvability for $p \le 13$), Corollary 1.2, Corollary 1.3, and
joint non-vacuity witnesses on nontrivial finite groups from Valentina Grazian, Carmine Monetta,
and Marialaura Noce, *On the structure of finite groups determined by the arithmetic and geometric
means of element orders*, *Comm. Algebra* **52** (2024), no. 7, 2715–2723 (`arXiv:2212.13770v2`).

## Main declarations & source correspondence (`main.tex`)

* Cited Baniasad Azad–Khosravi structure theorem (Baniasad Azad–Khosravi 2020, Main Theorem):
  `akpnil_sumRatio_gt_dihedral`.
* Main Theorem C (parts (1)–(3)) and Corollaries 1.2–1.3:
  `theoremC_{cyclicity,nilpotency,supersolvability}_{sum,prod}`,
  `corollary_1_2_two_primes_nilpotent`, `corollary_1_3_odd_order_cyclic`,
  `corollary_1_3_odd_order_cyclic_iff`.
* Joint non-vacuity witness: `nonvacuity_main_results`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2212_13770

public section

open PaperLib.GroupTheory.OrderOfElement

universe u

open scoped Pointwise IsMulCommutative commutatorElement

/-! ### Theorem C and Corollaries 1.2–1.3 -/

section MainTheorems

private lemma rpow_pow_inv_of_eq {a b : ℝ} (ha : 0 ≤ a) (k m : ℕ)
    (hb : b * (k : ℝ) = -(m : ℝ)) : (a ^ b) ^ k = (a ^ m)⁻¹ := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul ha, hb, Real.rpow_neg ha, Real.rpow_natCast]

/-- Baniasad Azad–Khosravi structure theorem for $\psi''$: if $p > 2$ is an odd prime and
$\psi''(D_{2 p}) < \psi''(G)$, then $G$ is $p$-nilpotent, supersolvable with abelian derived
subgroup and $[G', G'] \le Z(G)$, and decomposes as $G \simeq^* O_p(G) \times O_{p'}(G)$ with
$O_p(G)$ cyclic. -/
theorem akpnil_sumRatio_gt_dihedral {G : Type u} [Group G] [Finite G] {p : ℕ}
    (hp : p.Prime) (hp2 : 2 < p)
    (hgt : elementOrderSumRatio (DihedralGroup p) < elementOrderSumRatio G) :
    elementOrderSumRatio (DihedralGroup p) =
        ((p : ℚ) ^ 2 + (p : ℚ) + 1) / (4 * (p : ℚ) ^ 2) ∧
      Group.IsPNilpotent p G ∧
      (Subgroup.pCore p G).IsComplement' (Subgroup.piCore ({p}ᶜ : Set ℕ) G) ∧
      Set.univ = (Subgroup.pCore p G : Set G) * (Subgroup.piCore ({p}ᶜ : Set ℕ) G : Set G) ∧
      Nonempty (G ≃* ↥(Subgroup.pCore p G) × ↥(Subgroup.piCore ({p}ᶜ : Set ℕ) G)) ∧
      IsCyclic (Subgroup.pCore p G) ∧
      Group.IsSupersolvable G ∧
      IsMulCommutative ↥(_root_.commutator G) ∧
      ⁅_root_.commutator G, _root_.commutator G⁆ ≤ Subgroup.center G :=
  ⟨elementOrderSumRatio_dihedral hp,
    isPNilpotent_of_elementOrderSumRatio_gt_dihedral hp hp2 hgt,
    isComplement'_pCore_piCore_of_elementOrderSumRatio_gt_dihedral hp hp2 hgt,
    eq_pCore_mul_piCore_of_elementOrderSumRatio_gt_dihedral hp hp2 hgt,
    mulEquiv_pCore_prod_piCore_of_elementOrderSumRatio_gt_dihedral hp hp2 hgt,
    isCyclic_pCore_of_elementOrderSumRatio_gt_dihedral hp hp2 hgt,
    isSupersolvable_of_elementOrderSumRatio_gt_dihedral hp hp2 hgt,
    isMulCommutative_commutator_of_elementOrderSumRatio_gt_dihedral hp hp2 hgt,
    commutator_commutator_le_center_of_elementOrderSumRatio_gt_dihedral hp hp2 hgt⟩

private lemma pCore_compl_coprime_and_pow_of_decomp {G : Type*} [Group G] [Finite G] {p : ℕ}
    (hp : p.Prime) (hdvd : p ∣ Nat.card G)
    (hcompl : (Subgroup.pCore p G).IsComplement' (Subgroup.piCore ({p}ᶜ : Set ℕ) G)) :
    ∃ n : ℕ, 1 ≤ n ∧ Nat.card (Subgroup.pCore p G) = p ^ n ∧
      (Nat.card (Subgroup.pCore p G)).Coprime (Nat.card (Subgroup.piCore ({p}ᶜ : Set ℕ) G)) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨n, hn_card⟩ := IsPGroup.iff_card.mp (Subgroup.isPGroup_pCore p G)
  have hpi_not : ¬ p ∣ Nat.card (Subgroup.piCore ({p}ᶜ : Set ℕ) G) := fun h ↦
    (isPiGroup_iff_prime_dvd_card.mp (Subgroup.isPiGroup_piCore ({p}ᶜ : Set ℕ) G)) p hp h rfl
  have hn_pos : 1 ≤ n := by
    by_contra hn0; have hn_eq : n = 0 := by omega
    have hmul := hcompl.card_mul_card; rw [hn_card, hn_eq, pow_zero, one_mul] at hmul
    exact hpi_not (hmul ▸ hdvd)
  exact ⟨n, hn_pos, hn_card,
    by rw [hn_card]; exact (hp.coprime_iff_not_dvd.mpr hpi_not).pow_left n⟩

private lemma piCore_sumRatio_gt_of_gt_dihedral {G : Type u} [Group G] [Finite G] {p : ℕ}
    (hp : p.Prime) (hp2 : 2 < p) (hdvd : p ∣ Nat.card G)
    (hgt : elementOrderSumRatio (DihedralGroup p) < elementOrderSumRatio G) :
    ((p : ℚ) ^ 2 + (p : ℚ) + 1) / (4 * ((p : ℚ) ^ 2 - (p : ℚ) + 1)) <
      elementOrderSumRatio (Subgroup.piCore ({p}ᶜ : Set ℕ) G) := by
  obtain ⟨hD_eq, -, hcompl, -, ⟨e⟩, hcyc, -, -, -⟩ := akpnil_sumRatio_gt_dihedral hp hp2 hgt
  obtain ⟨n, hn_pos, hn_card, hcop⟩ := pCore_compl_coprime_and_pow_of_decomp hp hdvd hcompl
  rw [elementOrderSumRatio_congr e, lemma_2_3_part2_sum hcop] at hgt
  let _ := hcyc
  obtain ⟨hsum_core, -, -, -⟩ := lemma_2_4_cyclic_prime_pow hp hn_pos hn_card
  have hp_posQ : (0 : ℚ) < p := Nat.cast_pos.mpr hp.pos
  have hquad_pos : (0 : ℚ) < (p : ℚ) ^ 2 - (p : ℚ) + 1 := by
    have : (3 : ℚ) ≤ p := by exact_mod_cast hp2
    nlinarith
  have hcore_le : elementOrderSumRatio (Subgroup.pCore p G) ≤
      ((p : ℚ) ^ 2 - (p : ℚ) + 1) / (p : ℚ) ^ 2 := by
    rw [hsum_core]
    have hpow2 : (p : ℚ) ^ 2 ≤ (p : ℚ) ^ (2 * n) := by
      exact_mod_cast Nat.pow_le_pow_right hp.pos (by omega : 2 ≤ 2 * n)
    rw [div_le_div_iff₀ (by positivity : 0 < (p : ℚ) ^ (2 * n + 1) + (p : ℚ) ^ (2 * n))
        (pow_pos hp_posQ 2),
      show (p : ℚ) ^ (2 * n + 1) = (p : ℚ) * (p : ℚ) ^ (2 * n) by rw [pow_succ']]
    nlinarith
  have hpi_pos := elementOrderSumRatio_pos (Subgroup.piCore ({p}ᶜ : Set ℕ) G)
  have hmul_lt : ((p : ℚ) ^ 2 + (p : ℚ) + 1) / (4 * (p : ℚ) ^ 2) <
      (((p : ℚ) ^ 2 - (p : ℚ) + 1) / (p : ℚ) ^ 2) *
        elementOrderSumRatio (Subgroup.piCore ({p}ᶜ : Set ℕ) G) := by
    rw [← hD_eq]; exact hgt.trans_le (mul_le_mul_of_nonneg_right hcore_le hpi_pos.le)
  have h1 : (((p : ℚ) ^ 2 - (p : ℚ) + 1) / (p : ℚ) ^ 2) *
      (((p : ℚ) ^ 2 + (p : ℚ) + 1) / (4 * ((p : ℚ) ^ 2 - (p : ℚ) + 1))) =
      ((p : ℚ) ^ 2 + (p : ℚ) + 1) / (4 * (p : ℚ) ^ 2) := by
    rw [div_mul_div_comm, mul_comm ((p : ℚ) ^ 2), mul_assoc 4, mul_left_comm 4,
      mul_div_mul_left _ _ hquad_pos.ne']
  rw [← h1] at hmul_lt
  exact lt_of_mul_lt_mul_left hmul_lt (by positivity)

private lemma piCore_prodRatio_gt_of_gt_dihedral {G : Type u} [Group G] [Finite G] {p : ℕ}
    (hp : p.Prime) (hp2 : 2 < p) (hdvd : p ∣ Nat.card G)
    (hgt : elementOrderProdRatio (DihedralGroup p) < elementOrderProdRatio G) :
    (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (p : ℝ) ^ ((1 - (p : ℝ)) / (2 * (p : ℝ))) <
      elementOrderProdRatio (Subgroup.piCore ({p}ᶜ : Set ℕ) G) := by
  rcases theoremB_main hp hp2 hdvd hgt.le with ⟨⟨e⟩⟩ | ⟨-, hcompl, -, ⟨e⟩, hcyc⟩
  · exact absurd (elementOrderProdRatio_congr e) hgt.ne'
  · obtain ⟨n, hn_pos, hn_card, hcop⟩ := pCore_compl_coprime_and_pow_of_decomp hp hdvd hcompl
    rw [elementOrderProdRatio_congr e, lemma_2_3_part2_prod hcop] at hgt
    let _ := hcyc
    obtain ⟨-, -, -, hcore_le⟩ := lemma_2_4_cyclic_prime_pow hp hn_pos hn_card
    have hpi_pos := elementOrderProdRatio_pos (Subgroup.piCore ({p}ᶜ : Set ℕ) G)
    have hp_posR : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
    have hmul_lt : (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (p : ℝ) ^ (-(((p : ℝ) + 1) / (2 * (p : ℝ)))) <
        (p : ℝ) ^ (-(1 : ℝ) / (p : ℝ)) *
          elementOrderProdRatio (Subgroup.piCore ({p}ᶜ : Set ℕ) G) := by
      rw [← elementOrderProdRatio_dihedral hp]
      exact hgt.trans_le (mul_le_mul_of_nonneg_right hcore_le hpi_pos.le)
    have hfac : (p : ℝ) ^ (-(1 : ℝ) / (p : ℝ)) *
        ((2 : ℝ) ^ (-(1 / 2 : ℝ)) * (p : ℝ) ^ ((1 - (p : ℝ)) / (2 * (p : ℝ)))) =
        (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (p : ℝ) ^ (-(((p : ℝ) + 1) / (2 * (p : ℝ)))) := by
      rw [mul_left_comm, ← Real.rpow_add hp_posR]; congr 2; field_simp [hp_posR.ne']; ring
    rw [← hfac] at hmul_lt
    exact lt_of_mul_lt_mul_left hmul_lt (by positivity)

/-- At $p = 3$ with $3 \mid |G|$, $\psi''(G) > \psi''(D_6)$ forces $G$ to be cyclic. -/
theorem theoremC_cyclicity_sum {G : Type u} [Group G] [Finite G]
    (hdvd : 3 ∣ Nat.card G)
    (hgt : elementOrderSumRatio (DihedralGroup 3) < elementOrderSumRatio G) :
    IsCyclic G := by
  obtain ⟨-, -, hcompl, -, ⟨e⟩, hcyc_core, -, -, -⟩ :=
    akpnil_sumRatio_gt_dihedral Nat.prime_three (by decide) hgt
  obtain ⟨-, -, -, hcop⟩ := pCore_compl_coprime_and_pow_of_decomp Nat.prime_three hdvd hcompl
  have hpi_gt := piCore_sumRatio_gt_of_gt_dihedral Nat.prime_three (by decide) hdvd hgt
  have hcyc_pi : IsCyclic (Subgroup.piCore ({3}ᶜ : Set ℕ) G) := theorem_1_1_a_sum (by
    rw [elementOrderSumRatio_zmod_two_prod]; exact lt_trans (by norm_num) hpi_gt)
  have : IsCyclic (↥(Subgroup.pCore 3 G) × ↥(Subgroup.piCore ({3}ᶜ : Set ℕ) G)) :=
    Group.isCyclic_prod_iff.mpr ⟨hcyc_core, hcyc_pi, hcop⟩
  exact isCyclic_of_surjective e.symm.toMonoidHom e.symm.surjective

/-- At $p = 3$ with $3 \mid |G|$, $l(G) > l(D_6)$ forces $G$ to be cyclic. -/
theorem theoremC_cyclicity_prod {G : Type u} [Group G] [Finite G]
    (hdvd : 3 ∣ Nat.card G)
    (hgt : elementOrderProdRatio (DihedralGroup 3) < elementOrderProdRatio G) :
    IsCyclic G := by
  rcases theoremB_main Nat.prime_three (by decide) hdvd hgt.le with
    ⟨⟨e⟩⟩ | ⟨-, hcompl, -, ⟨e⟩, hcyc_core⟩
  · exact absurd (elementOrderProdRatio_congr e) hgt.ne'
  · obtain ⟨-, -, -, hcop⟩ := pCore_compl_coprime_and_pow_of_decomp Nat.prime_three hdvd hcompl
    have hpi_gt := piCore_prodRatio_gt_of_gt_dihedral Nat.prime_three (by decide) hdvd hgt
    have hcmp : elementOrderProdRatio (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) <
        (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (3 : ℝ) ^ ((1 - (3 : ℝ)) / (2 * (3 : ℝ))) := by
      rw [elementOrderProdRatio_zmod_two_prod]
      refine lt_of_pow_lt_pow_left₀ 12 (by positivity) ?_
      rw [mul_pow, rpow_pow_inv_of_eq (by positivity) 12 15 (by norm_num),
        rpow_pow_inv_of_eq (by positivity) 12 6 (by norm_num),
        rpow_pow_inv_of_eq (by positivity) 12 4 (by norm_num)]
      norm_num
    have hcyc_pi : IsCyclic (Subgroup.piCore ({3}ᶜ : Set ℕ) G) :=
      theorem_1_1_a_prod (hcmp.trans hpi_gt)
    have : IsCyclic (↥(Subgroup.pCore 3 G) × ↥(Subgroup.piCore ({3}ᶜ : Set ℕ) G)) :=
      Group.isCyclic_prod_iff.mpr ⟨hcyc_core, hcyc_pi, hcop⟩
    exact isCyclic_of_surjective e.symm.toMonoidHom e.symm.surjective

/-- For an odd prime $2 < p \le 5$ dividing $|G|$, $\psi''(G) > \psi''(D_{2 p})$ forces $G$ to be
nilpotent. -/
theorem theoremC_nilpotency_sum {G : Type u} [Group G] [Finite G] {p : ℕ}
    (hp : p.Prime) (hp2 : 2 < p) (hp5 : p ≤ 5) (hdvd : p ∣ Nat.card G)
    (hgt : elementOrderSumRatio (DihedralGroup p) < elementOrderSumRatio G) :
    Group.IsNilpotent G := by
  obtain ⟨-, -, -, -, ⟨e⟩, hcyc_core, -, -, -⟩ := akpnil_sumRatio_gt_dihedral hp hp2 hgt
  have hpi_gt := piCore_sumRatio_gt_of_gt_dihedral hp hp2 hdvd hgt
  have hanti : (31 / 84 : ℝ) ≤
      (((p : ℝ) ^ 2 + (p : ℝ) + 1) / (4 * ((p : ℝ) ^ 2 - (p : ℝ) + 1))) := by
    have hle := strictAntiOn_dihedralOverPrimeSumRatio.antitoneOn
      (Set.mem_Ici.mpr (show (3 : ℝ) ≤ (p : ℝ) from by exact_mod_cast (by omega : 3 ≤ p)))
      (Set.mem_Ici.mpr (show (3 : ℝ) ≤ 5 by norm_num)) (show (p : ℝ) ≤ 5 from by exact_mod_cast hp5)
    simpa only [show ((5 : ℝ) ^ 2 + 5 + 1) / (4 * ((5 : ℝ) ^ 2 - 5 + 1)) = 31 / 84 by norm_num]
      using hle
  have hpi_s3 : elementOrderSumRatio (Equiv.Perm (Fin 3)) <
      elementOrderSumRatio (Subgroup.piCore ({p}ᶜ : Set ℕ) G) := by
    rw [elementOrderSumRatio_perm_fin_three]
    have hltR : ((13 / 36 : ℚ) : ℝ) <
        (elementOrderSumRatio (Subgroup.piCore ({p}ᶜ : Set ℕ) G) : ℝ) :=
      lt_of_lt_of_le (by norm_num) hanti |>.trans (by exact_mod_cast hpi_gt)
    exact_mod_cast hltR
  have : Group.IsNilpotent (Subgroup.piCore ({p}ᶜ : Set ℕ) G) := theorem_1_1_c_sum hpi_s3
  have : Group.IsNilpotent (Subgroup.pCore p G) := let _ := hcyc_core; CommGroup.isNilpotent
  exact (Group.isNilpotent_congr e).mpr inferInstance

/-- For an odd prime $2 < p \le 5$ dividing $|G|$, $l(G) > l(D_{2 p})$ forces $G$ to be
nilpotent. -/
theorem theoremC_nilpotency_prod {G : Type u} [Group G] [Finite G] {p : ℕ}
    (hp : p.Prime) (hp2 : 2 < p) (hp5 : p ≤ 5) (hdvd : p ∣ Nat.card G)
    (hgt : elementOrderProdRatio (DihedralGroup p) < elementOrderProdRatio G) :
    Group.IsNilpotent G := by
  rcases theoremB_main hp hp2 hdvd hgt.le with ⟨⟨e⟩⟩ | ⟨-, -, -, ⟨e⟩, hcyc_core⟩
  · exact absurd (elementOrderProdRatio_congr e) hgt.ne'
  · have hpi_gt := piCore_prodRatio_gt_of_gt_dihedral hp hp2 hdvd hgt
    have hanti := strictAntiOn_dihedralOverPrimeProdRatio.antitoneOn
      (Set.mem_Ici.mpr (show (3 : ℝ) ≤ (p : ℝ) from by exact_mod_cast (by omega : 3 ≤ p)))
      (Set.mem_Ici.mpr (show (3 : ℝ) ≤ 5 by norm_num)) (show (p : ℝ) ≤ 5 from by exact_mod_cast hp5)
    have hcmp : elementOrderProdRatio (Equiv.Perm (Fin 3)) <
        (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (5 : ℝ) ^ ((1 - (5 : ℝ)) / (2 * (5 : ℝ))) := by
      rw [elementOrderProdRatio_perm_fin_three]
      refine mul_lt_mul_of_pos_left ?_ (Real.rpow_pos_of_pos two_pos _)
      refine lt_of_pow_lt_pow_left₀ 15 (by positivity) ?_
      rw [rpow_pow_inv_of_eq (by positivity) 15 10 (by norm_num),
        rpow_pow_inv_of_eq (by positivity) 15 6 (by norm_num)]
      norm_num
    have : Group.IsNilpotent (Subgroup.piCore ({p}ᶜ : Set ℕ) G) :=
      theorem_1_1_c_prod ((hcmp.trans_le hanti).trans hpi_gt)
    have : Group.IsNilpotent (Subgroup.pCore p G) := let _ := hcyc_core; CommGroup.isNilpotent
    exact (Group.isNilpotent_congr e).mpr inferInstance

/-- For an odd prime $2 < p \le 13$ dividing $|G|$, $\psi''(G) > \psi''(D_{2 p})$ forces $G$ to be
supersolvable. -/
theorem theoremC_supersolvability_sum {G : Type u} [Group G] [Finite G] {p : ℕ}
    (hp : p.Prime) (hp2 : 2 < p) (hp13 : p ≤ 13) (hdvd : p ∣ Nat.card G)
    (hgt : elementOrderSumRatio (DihedralGroup p) < elementOrderSumRatio G) :
    Group.IsSupersolvable G := by
  obtain ⟨-, -, -, -, ⟨e⟩, hcyc_core, -, -, -⟩ := akpnil_sumRatio_gt_dihedral hp hp2 hgt
  have hpi_gt := piCore_sumRatio_gt_of_gt_dihedral hp hp2 hdvd hgt
  have hanti : (183 / 628 : ℝ) ≤
      (((p : ℝ) ^ 2 + (p : ℝ) + 1) / (4 * ((p : ℝ) ^ 2 - (p : ℝ) + 1))) := by
    have hle := strictAntiOn_dihedralOverPrimeSumRatio.antitoneOn
      (Set.mem_Ici.mpr (show (3 : ℝ) ≤ (p : ℝ) from by exact_mod_cast (by omega : 3 ≤ p)))
      (Set.mem_Ici.mpr (show (3 : ℝ) ≤ 13 by norm_num))
      (show (p : ℝ) ≤ 13 from by exact_mod_cast hp13)
    simpa only [show ((13 : ℝ) ^ 2 + 13 + 1) / (4 * ((13 : ℝ) ^ 2 - 13 + 1)) = 183 / 628 by
      norm_num] using hle
  have hpi_a4 : elementOrderSumRatio (alternatingGroup (Fin 4)) <
      elementOrderSumRatio (Subgroup.piCore ({p}ᶜ : Set ℕ) G) := by
    rw [elementOrderSumRatio_alternatingGroup_fin_four]
    have hltR : ((31 / 144 : ℚ) : ℝ) <
        (elementOrderSumRatio (Subgroup.piCore ({p}ᶜ : Set ℕ) G) : ℝ) :=
      lt_of_lt_of_le (by norm_num) hanti |>.trans (by exact_mod_cast hpi_gt)
    exact_mod_cast hltR
  have : Group.IsSupersolvable (Subgroup.piCore ({p}ᶜ : Set ℕ) G) := theorem_1_1_d_sum hpi_a4
  have : Group.IsSupersolvable (Subgroup.pCore p G) := let _ := hcyc_core; inferInstance
  exact e.isSupersolvable_iff.mpr inferInstance

/-- For an odd prime $2 < p \le 13$ dividing $|G|$, $l(G) > l(D_{2 p})$ forces $G$ to be
supersolvable. -/
theorem theoremC_supersolvability_prod {G : Type u} [Group G] [Finite G] {p : ℕ}
    (hp : p.Prime) (hp2 : 2 < p) (hp13 : p ≤ 13) (hdvd : p ∣ Nat.card G)
    (hgt : elementOrderProdRatio (DihedralGroup p) < elementOrderProdRatio G) :
    Group.IsSupersolvable G := by
  rcases theoremB_main hp hp2 hdvd hgt.le with ⟨⟨e⟩⟩ | ⟨-, -, -, ⟨e⟩, hcyc_core⟩
  · exact absurd (elementOrderProdRatio_congr e) hgt.ne'
  · have hpi_gt := piCore_prodRatio_gt_of_gt_dihedral hp hp2 hdvd hgt
    have hanti := strictAntiOn_dihedralOverPrimeProdRatio.antitoneOn
      (Set.mem_Ici.mpr (show (3 : ℝ) ≤ (p : ℝ) from by exact_mod_cast (by omega : 3 ≤ p)))
      (Set.mem_Ici.mpr (show (3 : ℝ) ≤ 13 by norm_num))
      (show (p : ℝ) ≤ 13 from by exact_mod_cast hp13)
    have hcmp : elementOrderProdRatio (alternatingGroup (Fin 4)) <
        (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (13 : ℝ) ^ ((1 - (13 : ℝ)) / (2 * (13 : ℝ))) := by
      rw [elementOrderProdRatio_alternatingGroup_fin_four,
        show (2 : ℝ) ^ (-(7 / 4 : ℝ)) * (3 : ℝ) ^ (-(1 / 3 : ℝ)) =
          (2 : ℝ) ^ (-(1 / 2 : ℝ)) * ((2 : ℝ) ^ (-(5 / 4 : ℝ)) * (3 : ℝ) ^ (-(1 / 3 : ℝ))) by
          rw [← mul_assoc, ← Real.rpow_add two_pos]; norm_num]
      refine mul_lt_mul_of_pos_left (lt_of_pow_lt_pow_left₀ 156 (by positivity) ?_)
        (Real.rpow_pos_of_pos two_pos _)
      rw [mul_pow,
        rpow_pow_inv_of_eq (by positivity) 156 195 (by norm_num),
        rpow_pow_inv_of_eq (by positivity) 156 52 (by norm_num),
        rpow_pow_inv_of_eq (by positivity) 156 72 (by norm_num)]
      have h13_23 : 13 ^ 9 < 2 ^ 24 * 3 ^ 6 := by norm_num
      have hpow : 13 ^ 72 < 2 ^ 192 * 3 ^ 48 := by
        rw [show (72 : ℕ) = 9 * 8 from rfl, pow_mul, show (192 : ℕ) = 24 * 8 from rfl, pow_mul,
          show (48 : ℕ) = 6 * 8 from rfl, pow_mul, ← mul_pow]
        exact Nat.pow_lt_pow_left h13_23 (by decide)
      have hnat : 13 ^ 72 < 2 ^ 195 * 3 ^ 52 :=
        hpow.trans_le (Nat.mul_le_mul (Nat.pow_le_pow_right two_pos (by omega))
          (Nat.pow_le_pow_right (by decide) (by omega)))
      have hR : ((13 : ℝ) ^ 72) < ((2 : ℝ) ^ 195 * (3 : ℝ) ^ 52) := by exact_mod_cast hnat
      rw [← mul_inv]
      exact inv_strictAnti₀ (by positivity) hR
    have : Group.IsSupersolvable (Subgroup.piCore ({p}ᶜ : Set ℕ) G) :=
      theorem_1_1_d_prod ((hcmp.trans_le hanti).trans hpi_gt)
    have : Group.IsSupersolvable (Subgroup.pCore p G) := let _ := hcyc_core; inferInstance
    exact e.isSupersolvable_iff.mpr inferInstance

/-- If $G$ is a finite group of order $p^a q^b$ for distinct primes $p \ne q$ with $p \ne 2$,
and $l(G) > l(D_{2 p})$, then $G$ is nilpotent. -/
theorem corollary_1_2_two_primes_nilpotent {G : Type u} [Group G] [Finite G]
    {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hp2 : p ≠ 2)
    (hcard : Nat.card G = p ^ a * q ^ b)
    (hgt : elementOrderProdRatio (DihedralGroup p) < elementOrderProdRatio G) :
    Group.IsNilpotent G := by
  have : Fact q.Prime := ⟨hq⟩
  have hp_gt2 : 2 < p := lt_of_le_of_ne hp.two_le hp2.symm
  have hcop_pq : p.Coprime q := (Nat.coprime_primes hp hq).mpr hpq
  rcases Nat.eq_zero_or_pos a with rfl | ha_pos
  · rw [pow_zero, one_mul] at hcard; exact (IsPGroup.of_card hcard).isNilpotent
  · have hp_dvd : p ∣ Nat.card G := by
      rw [hcard]; exact dvd_mul_of_dvd_left (dvd_pow_self p ha_pos.ne') (q ^ b)
    rcases theoremB_main hp hp_gt2 hp_dvd hgt.le with ⟨⟨e⟩⟩ | ⟨-, hcompl, -, ⟨e⟩, hcyc_core⟩
    · exact absurd (elementOrderProdRatio_congr e) hgt.ne'
    · obtain ⟨a', -, ha'_card, _⟩ := pCore_compl_coprime_and_pow_of_decomp hp hp_dvd hcompl
      have hmul : p ^ a' * Nat.card (Subgroup.piCore ({p}ᶜ : Set ℕ) G) = p ^ a * q ^ b := by
        rw [← ha'_card, hcompl.card_mul_card, hcard]
      have hpi_dvd : Nat.card (Subgroup.piCore ({p}ᶜ : Set ℕ) G) ∣ q ^ b := by
        have hnot_p : ¬ p ∣ Nat.card (Subgroup.piCore ({p}ᶜ : Set ℕ) G) := fun h ↦
          (isPiGroup_iff_prime_dvd_card.mp (Subgroup.isPiGroup_piCore ({p}ᶜ : Set ℕ) G)) p hp h rfl
        exact ((hp.coprime_iff_not_dvd.mpr hnot_p).pow_left a).symm.dvd_of_dvd_mul_left
          ⟨p ^ a', by rw [← hmul, mul_comm]⟩
      have hqb_dvd : q ^ b ∣ Nat.card (Subgroup.piCore ({p}ᶜ : Set ℕ) G) :=
        ((hcop_pq.symm.pow_right a').pow_left b).dvd_of_dvd_mul_left
          ⟨p ^ a, by rw [mul_comm (q ^ b), ← hmul]⟩
      have hpi_card : Nat.card (Subgroup.piCore ({p}ᶜ : Set ℕ) G) = q ^ b :=
        Nat.dvd_antisymm hpi_dvd hqb_dvd
      have : Group.IsNilpotent (Subgroup.piCore ({p}ᶜ : Set ℕ) G) :=
        (IsPGroup.of_card hpi_card).isNilpotent
      have : Group.IsNilpotent (Subgroup.pCore p G) := let _ := hcyc_core; CommGroup.isNilpotent
      exact (Group.isNilpotent_congr e).mpr inferInstance

private lemma isCyclic_of_isNilpotent_of_forall_isCyclic_pCore {K : Type*} [Group K] [Finite K]
    [Group.IsNilpotent K] (hcyc : ∀ q : ℕ, q.Prime → IsCyclic (Subgroup.pCore q K)) :
    IsCyclic K := by
  suffices hs : ∀ (n : ℕ) (M : Type _) [Group M] [Finite M] [Group.IsNilpotent M],
      Nat.card M = n → (∀ q : ℕ, q.Prime → IsCyclic (Subgroup.pCore q M)) → IsCyclic M from
    hs (Nat.card K) K rfl hcyc
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro M _ _ _ hn hcycM
    by_cases hsub : Subsingleton M
    · exact isCyclic_of_subsingleton
    · have : Nontrivial M := not_subsingleton_iff_nontrivial.mp hsub
      have hM_gt1 : 1 < Nat.card M := Finite.one_lt_card
      set q : ℕ := (Nat.card M).minFac
      have hq : q.Prime := Nat.minFac_prime hM_gt1.ne'
      have : Fact q.Prime := ⟨hq⟩
      let e := Subgroup.piCoreProdComplMulEquiv ({q} : Set ℕ) M
      have hhall_q := Subgroup.isHallPiSubgroup_piCore_of_isNilpotent ({q} : Set ℕ) M
      have hhall_qc := Subgroup.isHallPiSubgroup_piCore_of_isNilpotent ({q} : Set ℕ)ᶜ M
      have : IsCyclic (Subgroup.pCore q M) := hcycM q hq
      have hcyc_q : IsCyclic (Subgroup.piCore ({q} : Set ℕ) M) := isCyclic_of_injective
        (Subgroup.inclusion (Subgroup.le_pCore_of_normal_of_isPGroup
          (isPiGroup_singleton_iff_isPGroup.mp (Subgroup.isPiGroup_piCore {q} M))))
        (Subgroup.inclusion_injective _)
      have hq_ne_top : 1 < Nat.card (Subgroup.piCore ({q} : Set ℕ) M) := by
        by_contra hle1
        have hc1 : Nat.card (Subgroup.piCore ({q} : Set ℕ) M) = 1 :=
          le_antisymm (not_lt.mp hle1) Nat.card_pos
        have hidx : (Subgroup.piCore ({q} : Set ℕ) M).index = Nat.card M := by
          have hm := (Subgroup.piCore ({q} : Set ℕ) M).card_mul_index; rwa [hc1, one_mul] at hm
        exact hhall_q.not_dvd_index hq (by simp) (hidx ▸ Nat.minFac_dvd (Nat.card M))
      have hcard_lt : Nat.card (Subgroup.piCore ({q} : Set ℕ)ᶜ M) < n := by
        have hmul : Nat.card (Subgroup.piCore ({q} : Set ℕ) M) *
            Nat.card (Subgroup.piCore ({q} : Set ℕ)ᶜ M) = n := by
          rw [← hn, ← Nat.card_prod]; exact Nat.card_congr e.toEquiv
        nlinarith [Nat.card_pos (α := Subgroup.piCore ({q} : Set ℕ)ᶜ M)]
      have hcyc_qc : IsCyclic (Subgroup.piCore ({q} : Set ℕ)ᶜ M) :=
        ih _ hcard_lt _ rfl fun r hr ↦ by
          let N := Subgroup.piCore ({q} : Set ℕ)ᶜ M
          let K_r := (Subgroup.pCore r N).map N.subtype
          have : K_r.Normal := ConjAct.normal_of_characteristic_of_normal
          have : IsCyclic (Subgroup.pCore r M) := hcycM r hr
          have hcyc_Kr : IsCyclic K_r := isCyclic_of_injective (Subgroup.inclusion
            (Subgroup.le_pCore_of_normal_of_isPGroup ((Subgroup.isPGroup_pCore r N).map N.subtype)))
            (Subgroup.inclusion_injective _)
          exact isCyclic_of_surjective
            ((Subgroup.pCore r N).equivMapOfInjective N.subtype N.subtype_injective).symm
            ((Subgroup.pCore r N).equivMapOfInjective N.subtype N.subtype_injective).symm.surjective
      have hcop : (Nat.card (Subgroup.piCore ({q} : Set ℕ) M)).Coprime
          (Nat.card (Subgroup.piCore ({q} : Set ℕ)ᶜ M)) := Nat.coprime_of_dvd fun r hr hr1 hr2 ↦
        (isPiGroup_iff_prime_dvd_card.mp hhall_qc.isPiGroup) r hr hr2
          ((isPiGroup_iff_prime_dvd_card.mp hhall_q.isPiGroup) r hr hr1)
      have : IsCyclic (↥(Subgroup.piCore ({q} : Set ℕ) M) ×
          ↥(Subgroup.piCore ({q} : Set ℕ)ᶜ M)) :=
        Group.isCyclic_prod_iff.mpr ⟨hcyc_q, hcyc_qc, hcop⟩
      exact isCyclic_of_surjective e e.surjective

/-- If $G$ is a finite group of odd order with smallest prime divisor $p$ and $l(G) > l(D_{2 p})$,
then $G$ is cyclic. -/
theorem corollary_1_3_odd_order_cyclic {G : Type u} [Group G] [Finite G]
    (hodd : Odd (Nat.card G)) {p : ℕ} (hp : p.Prime) (hp_dvd : p ∣ Nat.card G)
    (hp_min : ∀ q : ℕ, q.Prime → q ∣ Nat.card G → p ≤ q)
    (hgt : elementOrderProdRatio (DihedralGroup p) < elementOrderProdRatio G) :
    IsCyclic G := by
  have hp2 : 2 < p := lt_of_le_of_ne hp.two_le (fun h2 ↦ hodd.not_two_dvd_nat (h2 ▸ hp_dvd))
  have hq_pnil_cyc : ∀ q : ℕ, q.Prime →
      Group.IsPNilpotent q G ∧ IsCyclic (Subgroup.pCore q G) := fun q hq ↦ by
    by_cases hqdvd : q ∣ Nat.card G
    · have hq2 : 2 < q := lt_of_lt_of_le hp2 (hp_min q hq hqdvd)
      have hq_D :
          elementOrderProdRatio (DihedralGroup q) < elementOrderProdRatio G := by
        rcases eq_or_lt_of_le (hp_min q hq hqdvd) with rfl | hpq
        · exact hgt
        · exact (dihedral_prodRatio_strictAnti hp hq hpq).trans hgt
      rcases theoremB_main hq hq2 hqdvd hq_D.le with ⟨⟨e⟩⟩ | ⟨-, -, -, -, hcyc_core⟩
      · exact absurd (elementOrderProdRatio_congr e) hq_D.ne'
      · exact ⟨theoremB_pNilpotent hq hq2 hqdvd hq_D, hcyc_core⟩
    · have hpiG : IsPiGroup ({q}ᶜ : Set ℕ) G := isPiGroup_iff_prime_dvd_card.mpr
        fun r _ hdvd hrq ↦ hqdvd (Set.mem_singleton_iff.mp hrq ▸ hdvd)
      have hpCore_bot : Subgroup.pCore q G = ⊥ := eq_bot_iff.mpr fun x hx ↦ by
        obtain ⟨k, hk⟩ := (Subgroup.isPGroup_pCore q G) ⟨x, hx⟩
        have hord_dvd : orderOf x ∣ q ^ k := orderOf_dvd_of_pow_eq_one (congrArg Subtype.val hk)
        rcases eq_or_ne k 0 with rfl | _
        · simpa using hord_dvd
        · have hcop : (orderOf x).Coprime (q ^ k) := (hq.coprime_iff_not_dvd.mpr
            fun hdvd ↦ hqdvd (hdvd.trans (orderOf_dvd_natCard x))).symm.pow_right k
          exact Subgroup.mem_bot.mpr (orderOf_eq_one_iff.mp
            (Nat.eq_one_of_dvd_coprimes hcop dvd_rfl hord_dvd))
      have : Subsingleton (Subgroup.pCore q G) := by rw [hpCore_bot]; infer_instance
      exact ⟨hpiG.isPNilpotent, isCyclic_of_subsingleton⟩
  have : Group.IsNilpotent G :=
    Group.isNilpotent_iff_forall_isPNilpotent.mpr fun q hq ↦ (hq_pnil_cyc q hq).1
  exact isCyclic_of_isNilpotent_of_forall_isCyclic_pCore fun q hq ↦ (hq_pnil_cyc q hq).2

/-- Characterization of odd-order cyclic groups with at most $(p + 1) / 2$ distinct prime
divisors, where $p$ is the smallest prime dividing $|G|$:
$G$ is cyclic if and only if $l(G) > l(D_{2 p})$. -/
theorem corollary_1_3_odd_order_cyclic_iff {G : Type u} [Group G] [Finite G]
    (hodd : Odd (Nat.card G)) {p : ℕ} (hp : p.Prime) (hp_dvd : p ∣ Nat.card G)
    (hp_min : ∀ q : ℕ, q.Prime → q ∣ Nat.card G → p ≤ q)
    (hcard_pf : (Nat.card G).primeFactors.card ≤ (p + 1) / 2) :
    IsCyclic G ↔
      elementOrderProdRatio (DihedralGroup p) < elementOrderProdRatio G := by
  have hp2 : 2 < p := lt_of_le_of_ne hp.two_le (fun h2 ↦ hodd.not_two_dvd_nat (h2 ▸ hp_dvd))
  exact ⟨fun _ ↦ lemma_2_5_cyclic_few_divisors hodd hp hp2 hp_dvd hp_min hcard_pf,
    fun hgt ↦ corollary_1_3_odd_order_cyclic hodd hp hp_dvd hp_min hgt⟩

end MainTheorems

/-! ### Joint Non-Vacuity Witness Across Main Theorems -/

section NonVacuity

private lemma natCard_zmod_eq (n : ℕ) [NeZero n] : Nat.card (Multiplicative (ZMod n)) = n := by
  rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]

private def zmod_mulEquiv_prod {a b : ℕ} (hcop : a.Coprime b) :
    Multiplicative (ZMod (a * b)) ≃* Multiplicative (ZMod a) × Multiplicative (ZMod b) :=
  (ZMod.chineseRemainder hcop).toAddEquiv.toMultiplicative.trans
    ⟨⟨fun x ↦ (.ofAdd x.toAdd.1, .ofAdd x.toAdd.2),
      fun y ↦ .ofAdd (y.1.toAdd, y.2.toAdd), fun _ ↦ rfl, fun _ ↦ rfl⟩, fun _ _ ↦ rfl⟩

private lemma prodRatio_zmod_prime_pow {p k n : ℕ} (hp : p.Prime) (hk : k = p ^ n) :
    elementOrderProdRatio (Multiplicative (ZMod k)) =
      (p : ℝ) ^ (-(((p ^ n - 1 : ℕ) : ℝ) / ((p : ℝ) ^ n * ((p : ℝ) - 1)))) := by
  subst hk; exact elementOrderProdRatio_zmod_pow hp n

private lemma sumRatio_zmod_prime_pow {p k n : ℕ} (hp : p.Prime) (hk : k = p ^ n) :
    elementOrderSumRatio (Multiplicative (ZMod k)) =
      ((p : ℚ) ^ (2 * n + 1) + 1) / ((p : ℚ) ^ (2 * n + 1) + (p : ℚ) ^ (2 * n)) := by
  subst hk; exact elementOrderSumRatio_zmod_pow hp n

private lemma prodRatio_zmod12_gt_dihedral_three :
    elementOrderProdRatio (DihedralGroup 3) <
      elementOrderProdRatio (Multiplicative (ZMod 12)) := by
  have h12 : elementOrderProdRatio (Multiplicative (ZMod 12)) =
      (2 : ℝ) ^ (-(3 / 4 : ℝ)) * (3 : ℝ) ^ (-(1 / 3 : ℝ)) := by
    rw [elementOrderProdRatio_congr (zmod_mulEquiv_prod (by decide : Nat.Coprime 4 3)),
      elementOrderProdRatio_prod_of_coprime
        (by rw [natCard_zmod_eq 4, natCard_zmod_eq 3]; decide),
      prodRatio_zmod_prime_pow Nat.prime_two (show (4 : ℕ) = 2 ^ 2 from rfl),
      prodRatio_zmod_prime_pow Nat.prime_three (show (3 : ℕ) = 3 ^ 1 from rfl)]
    congr 1 <;> congr 1 <;> norm_num
  rw [h12, elementOrderProdRatio_dihedral Nat.prime_three]
  refine lt_of_pow_lt_pow_left₀ 12 (by positivity) ?_
  rw [mul_pow, mul_pow,
    rpow_pow_inv_of_eq (by positivity) 12 6 (by norm_num),
    rpow_pow_inv_of_eq (by positivity) 12 8 (by norm_num),
    rpow_pow_inv_of_eq (by positivity) 12 9 (by norm_num),
    rpow_pow_inv_of_eq (by positivity) 12 4 (by norm_num)]
  norm_num

private lemma prodRatio_a4_lt_s3 :
    elementOrderProdRatio (alternatingGroup (Fin 4)) <
      elementOrderProdRatio (Equiv.Perm (Fin 3)) := by
  rw [elementOrderProdRatio_alternatingGroup_fin_four,
    elementOrderProdRatio_perm_fin_three]
  refine lt_of_pow_lt_pow_left₀ 12 (by positivity) ?_
  rw [mul_pow, mul_pow,
    rpow_pow_inv_of_eq (by positivity) 12 21 (by norm_num),
    rpow_pow_inv_of_eq (by positivity) 12 4 (by norm_num),
    rpow_pow_inv_of_eq (by positivity) 12 6 (by norm_num),
    rpow_pow_inv_of_eq (by positivity) 12 8 (by norm_num)]
  norm_num

private lemma sumRatio_c5_q8_gt_d10 :
    elementOrderSumRatio (DihedralGroup 5) <
      elementOrderSumRatio (Multiplicative (ZMod 5) × QuaternionGroup 2) := by
  have hcop : (Nat.card (Multiplicative (ZMod 5))).Coprime (Nat.card (QuaternionGroup 2)) := by
    rw [natCard_zmod_eq 5, Nat.card_eq_fintype_card, QuaternionGroup.card]; decide
  rw [elementOrderSumRatio_prod_of_coprime hcop,
    sumRatio_zmod_prime_pow Nat.prime_five (show (5 : ℕ) = 5 ^ 1 from rfl),
    elementOrderSumRatio_quaternionGroup_two, elementOrderSumRatio_dihedral Nat.prime_five]
  norm_num

private lemma prodRatio_c15_gt_d6 :
    elementOrderProdRatio (DihedralGroup 3) <
      elementOrderProdRatio (Multiplicative (ZMod 15)) := by
  have h15 : elementOrderProdRatio (Multiplicative (ZMod 15)) =
      (3 : ℝ) ^ (-(1 / (3 : ℝ))) * (5 : ℝ) ^ (-(1 / (5 : ℝ))) := by
    rw [elementOrderProdRatio_congr (zmod_mulEquiv_prod (by decide : Nat.Coprime 3 5)),
      elementOrderProdRatio_prod_of_coprime
        (by rw [natCard_zmod_eq 3, natCard_zmod_eq 5]; decide),
      prodRatio_zmod_prime_pow Nat.prime_three (show (3 : ℕ) = 3 ^ 1 from rfl),
      prodRatio_zmod_prime_pow Nat.prime_five (show (5 : ℕ) = 5 ^ 1 from rfl)]
    congr 1 <;> congr 1 <;> norm_num
  rw [h15, elementOrderProdRatio_dihedral Nat.prime_three]
  refine lt_of_pow_lt_pow_left₀ 30 (by positivity) ?_
  rw [mul_pow, mul_pow,
    rpow_pow_inv_of_eq (by positivity) 30 15 (by norm_num),
    rpow_pow_inv_of_eq (by positivity) 30 20 (by norm_num),
    rpow_pow_inv_of_eq (by positivity) 30 10 (by norm_num),
    rpow_pow_inv_of_eq (by positivity) 30 6 (by norm_num)]
  norm_num

/-- Joint non-vacuity witness instantiating the main theorems and corollaries on nontrivial
finite groups:
`Equiv.Perm (Fin 3)` (non-nilpotent $2$-nilpotent witness), `Multiplicative (ZMod 12)` and
`DihedralGroup 5` (dichotomy and $3$-nilpotency / two-prime nilpotency witnesses),
`Multiplicative (ZMod 5) × QuaternionGroup 2` (non-abelian nilpotent witness above $D_{10}$), and
`Multiplicative (ZMod 15)` (odd-order cyclic witness). -/
theorem nonvacuity_main_results :
    (Nontrivial (Equiv.Perm (Fin 3)) ∧ ¬ Group.IsNilpotent (Equiv.Perm (Fin 3)) ∧
        Group.IsPNilpotent 2 (Equiv.Perm (Fin 3))) ∧
      (Group.IsPNilpotent 3 (Multiplicative (ZMod 12)) ∧
        Nonempty (DihedralGroup 5 ≃* DihedralGroup 5) ∧
        ¬ Group.IsPNilpotent 5 (DihedralGroup 5)) ∧
      (Nontrivial (Multiplicative (ZMod 5) × QuaternionGroup 2) ∧
        ¬ IsMulCommutative (Multiplicative (ZMod 5) × QuaternionGroup 2) ∧
        Group.IsNilpotent (Multiplicative (ZMod 5) × QuaternionGroup 2)) ∧
      (Group.IsNilpotent (Multiplicative (ZMod 12)) ∧
        IsCyclic (Multiplicative (ZMod 15))) := by
  have hS3_nt : Nontrivial (Equiv.Perm (Fin 3)) := ⟨⟨1, Equiv.swap 0 1, by decide⟩⟩
  have hS3_not_nil : ¬ Group.IsNilpotent (Equiv.Perm (Fin 3)) := fun h ↦
    Group.not_isPNilpotent_three_perm_fin_three
      ((Group.isNilpotent_iff_forall_isPNilpotent.mp h) 3 Nat.prime_three)
  have hS3_pnil : Group.IsPNilpotent 2 (Equiv.Perm (Fin 3)) :=
    theoremA_two_nilpotent prodRatio_a4_lt_s3
  have hC12_pnil : Group.IsPNilpotent 3 (Multiplicative (ZMod 12)) :=
    theoremB_pNilpotent Nat.prime_three (by decide)
      (by rw [natCard_zmod_eq 12]; decide) prodRatio_zmod12_gt_dihedral_three
  have hD10_main := theoremB_main (G := DihedralGroup 5) Nat.prime_five (by decide)
    (by rw [DihedralGroup.nat_card]; decide) le_rfl
  have hD10_not_pnil : ¬ Group.IsPNilpotent 5 (DihedralGroup 5) :=
    not_isPNilpotent_dihedral Nat.prime_five (by decide)
  have hD10_iso : Nonempty (DihedralGroup 5 ≃* DihedralGroup 5) :=
    hD10_main.resolve_right fun ⟨hlt, _⟩ ↦ lt_irrefl _ hlt
  have hC5Q8_nt : Nontrivial (Multiplicative (ZMod 5) × QuaternionGroup 2) := inferInstance
  have hC5Q8_nonab : ¬ IsMulCommutative (Multiplicative (ZMod 5) × QuaternionGroup 2) :=
    fun h ↦ by
      let _ := h
      let g₁ : Multiplicative (ZMod 5) × QuaternionGroup 2 := (1, QuaternionGroup.a 1)
      let g₂ : Multiplicative (ZMod 5) × QuaternionGroup 2 := (1, QuaternionGroup.xa 0)
      have hq : (QuaternionGroup.a 1 : QuaternionGroup 2) * QuaternionGroup.xa 0 =
          (QuaternionGroup.xa 0 : QuaternionGroup 2) * QuaternionGroup.a 1 :=
        congrArg Prod.snd (mul_comm' g₁ g₂)
      exact absurd hq (by decide)
  have hC5Q8_nil : Group.IsNilpotent (Multiplicative (ZMod 5) × QuaternionGroup 2) :=
    theoremC_nilpotency_sum Nat.prime_five (by decide) le_rfl
      (by rw [Nat.card_prod, natCard_zmod_eq 5, Nat.card_eq_fintype_card,
        QuaternionGroup.card]; decide) sumRatio_c5_q8_gt_d10
  have hC12_nil : Group.IsNilpotent (Multiplicative (ZMod 12)) :=
    corollary_1_2_two_primes_nilpotent (p := 3) (q := 2) (a := 1) (b := 2)
      Nat.prime_three Nat.prime_two (by decide) (by decide)
      (by rw [natCard_zmod_eq 12]; decide) prodRatio_zmod12_gt_dihedral_three
  have hpf15 : (15 : ℕ).primeFactors = {3, 5} := by
    rw [show (15 : ℕ) = 3 * 5 from rfl,
      Nat.primeFactors_mul Nat.prime_three.ne_zero Nat.prime_five.ne_zero,
      Nat.prime_three.primeFactors, Nat.prime_five.primeFactors]
    rfl
  have hC15_cyc : IsCyclic (Multiplicative (ZMod 15)) :=
    (corollary_1_3_odd_order_cyclic_iff (G := Multiplicative (ZMod 15))
      (by rw [natCard_zmod_eq 15]; decide) Nat.prime_three
      (by rw [natCard_zmod_eq 15]; decide)
      (fun q hq hdvd ↦ by
        rw [natCard_zmod_eq 15] at hdvd
        have hle : q ≤ 15 := Nat.le_of_dvd (by decide) hdvd
        revert hq hdvd; interval_cases q <;> decide)
      (by rw [natCard_zmod_eq 15, hpf15]; decide)).mpr prodRatio_c15_gt_d6
  exact ⟨⟨hS3_nt, hS3_not_nil, hS3_pnil⟩, ⟨hC12_pnil, hD10_iso, hD10_not_pnil⟩,
    ⟨hC5Q8_nt, hC5Q8_nonab, hC5Q8_nil⟩, ⟨hC12_nil, hC15_cyc⟩⟩

end NonVacuity

end

end Papers.arxiv_2212_13770
