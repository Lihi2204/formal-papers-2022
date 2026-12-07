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

import PaperLib.GroupTheory.QuotientGroup.CentralQuotient
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.Tactic.Positivity

/-!
# Sharpness Examples and Non-Isomorphism Witnesses for Element-Order Means

Formalization under standard Lean axioms of all sharpness examples, remarks, non-isomorphism
witnesses, and counterexamples in Section 1 of Valentina Grazian, Carmine Monetta, and Marialaura
Noce, *On the structure of finite groups determined by the arithmetic and geometric means of
element orders*, *Comm. Algebra* **52** (2024), no. 7, 2715–2723 (`arXiv:2212.13770v2`).

## Main declarations

* `Papers.arxiv_2212_13770.not_isPNilpotent_two_alternatingGroup_fin_four`: $A_4$ is not
  $2$-nilpotent, establishing sharpness of the lower bound $l(G) > l(A_4)$ for $2$-nilpotency.
* `Papers.arxiv_2212_13770.not_isPNilpotent_dihedral_prime`: for every odd prime $p > 2$,
  $D_{2 p}$ is not $p$-nilpotent, establishing sharpness of $l(G) > l(D_{2 p})$ for
  $p$-nilpotency.
* `Papers.arxiv_2212_13770.elementOrderProdRatio_eq_and_isEmpty_mulEquiv_s3_c3_d18`:
  $l(S_3 \times C_3) = l(D_{18})$ with $S_3 \times C_3 \not\simeq^* D_{18}$, showing that equality
  $l(G) = l(D_{2 n})$ does not force $G \simeq^* D_{2 n}$ for composite odd $n$.
* `Papers.arxiv_2212_13770.elementOrderProdRatio_zmod_prod_alternatingGroup_fin_four_gt_dihedral`
  and
  `Papers.arxiv_2212_13770.elementOrderProdRatio_zmod_prod_alternatingGroup_fin_five_gt_dihedral`:
  infinite families $C_p \times A_4$ ($p > 13$) and $C_p \times A_5$ ($p > 173$) separating $l$
  from $\psi''$ above $D_{2 p}$ via failure of supersolvability and solvability.
* `Papers.arxiv_2212_13770.elementOrderSumRatio_zmod_prod_quaternionGroup_two_gt_dihedral`,
  `Papers.arxiv_2212_13770.elementOrderProdRatio_zmod_prod_quaternionGroup_two_gt_dihedral`,
  `Papers.arxiv_2212_13770.elementOrderSumRatio_zmod_prod_perm_fin_three_gt_dihedral`, and
  `Papers.arxiv_2212_13770.elementOrderProdRatio_zmod_prod_perm_fin_three_gt_dihedral`:
  infinite families $C_p \times Q_8$ ($p > 3$) and $C_p \times S_3$ ($p > 5$) showing sharpness of
  the prime bounds $p = 3$ (cyclicity) and $p \le 5$ (nilpotency) above $f(D_{2 p})$ for
  $f \in \{\psi'', l\}$.
* `Papers.arxiv_2212_13770.elementOrderProdRatio_dihedral_three_lt_zmod_twelve_lt_zmod_two_prod`,
  `Papers.arxiv_2212_13770.elementOrderSumRatio_dihedral_three_lt_zmod_180_lt_zmod_two_prod`,
  `Papers.arxiv_2212_13770.elementOrderSumRatio_dihedral_five_lt_c5_q8_lt_s3`, and
  `Papers.arxiv_2212_13770.elementOrderProdRatio_dihedral_five_lt_c5_q8_lt_s3`:
  $l(D_6) < l(C_{12}) < l(C_2 \times C_2)$,
  $\psi''(D_6) < \psi''(C_{180}) < \psi''(C_2 \times C_2)$, and
  $f(D_{10}) < f(C_5 \times Q_8) < f(S_3)$ for $f \in \{\psi'', l\}$.
* `Papers.arxiv_2212_13770.elementOrderProdRatio_zmod_315_lt_dihedral_three`:
  $l(C_{315}) < l(D_6)$ at $315 = 3^2 \cdot 5 \cdot 7$, showing that at most $(p + 1) / 2$ distinct
  prime divisors cannot be omitted in the odd-order cyclicity characterization.

## Source correspondence

Citing `main.tex` (`arXiv:2212.13770v2`):

* Sharpness remark following Theorem A (Section 1, line 245):
  `Papers.arxiv_2212_13770.not_isPNilpotent_two_alternatingGroup_fin_four`.
* Non-isomorphism and sharpness remarks following Theorem B (Section 1, lines 273–274):
  `Papers.arxiv_2212_13770.not_isPNilpotent_dihedral_prime` and
  `Papers.arxiv_2212_13770.elementOrderProdRatio_eq_and_isEmpty_mulEquiv_s3_c3_d18`.
* Separation of $\psi''$ and $l$ above $D_{2 p}$ (Section 1, lines 278–284):
  `Papers.arxiv_2212_13770.elementOrderProdRatio_zmod_prod_alternatingGroup_fin_four_gt_dihedral`,
  `Papers.arxiv_2212_13770.elementOrderProdRatio_zmod_prod_alternatingGroup_fin_five_gt_dihedral`.
* Prime-threshold sharpness and strict benchmark separations following Theorem C
  (Section 1, lines 297–303):
  `Papers.arxiv_2212_13770.elementOrderSumRatio_zmod_prod_quaternionGroup_two_gt_dihedral`,
  `Papers.arxiv_2212_13770.elementOrderProdRatio_zmod_prod_quaternionGroup_two_gt_dihedral`,
  `Papers.arxiv_2212_13770.elementOrderSumRatio_zmod_prod_perm_fin_three_gt_dihedral`,
  `Papers.arxiv_2212_13770.elementOrderProdRatio_zmod_prod_perm_fin_three_gt_dihedral`,
  `Papers.arxiv_2212_13770.elementOrderProdRatio_dihedral_three_lt_zmod_twelve_lt_zmod_two_prod`,
  `Papers.arxiv_2212_13770.elementOrderSumRatio_dihedral_three_lt_zmod_180_lt_zmod_two_prod`,
  `Papers.arxiv_2212_13770.elementOrderSumRatio_dihedral_five_lt_c5_q8_lt_s3`, and
  `Papers.arxiv_2212_13770.elementOrderProdRatio_dihedral_five_lt_c5_q8_lt_s3`.
* Sharpness counterexample following Corollary 1.3 (Section 1, line 324):
  `Papers.arxiv_2212_13770.elementOrderProdRatio_zmod_315_lt_dihedral_three`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2212_13770

public section

open PaperLib.GroupTheory.OrderOfElement

/-! ### Private Arithmetic and Coprime Direct-Product Helpers -/

section PrivateHelpers

private def zmodMulEquivProd {m n : ℕ} (hcop : m.Coprime n) :
    Multiplicative (ZMod (m * n)) ≃* Multiplicative (ZMod m) × Multiplicative (ZMod n) :=
  (ZMod.chineseRemainder hcop).toAddEquiv.toMultiplicative.trans
    ⟨⟨fun x ↦ (.ofAdd x.toAdd.1, .ofAdd x.toAdd.2),
      fun y ↦ .ofAdd (y.1.toAdd, y.2.toAdd),
      fun _ ↦ rfl, fun _ ↦ rfl⟩, fun _ _ ↦ rfl⟩

private lemma natCard_zmod (n : ℕ) [NeZero n] : Nat.card (Multiplicative (ZMod n)) = n := by
  rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]

private lemma natCard_quaternionGroup_two : Nat.card (QuaternionGroup 2) = 8 := by
  rw [Nat.card_eq_fintype_card, QuaternionGroup.card]

private lemma elementOrderSumRatio_zmod_mul_of_coprime {m n : ℕ} [NeZero m] [NeZero n]
    (hcop : m.Coprime n) :
    elementOrderSumRatio (Multiplicative (ZMod (m * n))) =
      elementOrderSumRatio (Multiplicative (ZMod m)) *
        elementOrderSumRatio (Multiplicative (ZMod n)) := by
  have : NeZero (m * n) := ⟨mul_ne_zero (NeZero.ne m) (NeZero.ne n)⟩
  rw [elementOrderSumRatio_congr (zmodMulEquivProd hcop),
    elementOrderSumRatio_prod_of_coprime (by rwa [natCard_zmod m, natCard_zmod n])]

private lemma elementOrderProdRatio_zmod_mul_of_coprime {m n : ℕ} [NeZero m] [NeZero n]
    (hcop : m.Coprime n) :
    elementOrderProdRatio (Multiplicative (ZMod (m * n))) =
      elementOrderProdRatio (Multiplicative (ZMod m)) *
        elementOrderProdRatio (Multiplicative (ZMod n)) := by
  have : NeZero (m * n) := ⟨mul_ne_zero (NeZero.ne m) (NeZero.ne n)⟩
  rw [elementOrderProdRatio_congr (zmodMulEquivProd hcop),
    elementOrderProdRatio_prod_of_coprime (by rwa [natCard_zmod m, natCard_zmod n])]

private lemma elementOrderSumRatio_zmod_prime {p : ℕ} (hp : p.Prime) :
    elementOrderSumRatio (Multiplicative (ZMod p)) =
      ((p : ℚ) ^ 2 - (p : ℚ) + 1) / (p : ℚ) ^ 2 := by
  have h1 := elementOrderSumRatio_zmod_pow hp 1
  rw [pow_one, mul_one] at h1
  rw [h1]
  have hp_pos : (0 : ℚ) < p := Nat.cast_pos.mpr hp.pos
  rw [div_eq_div_iff (by positivity) (by positivity)]
  ring

private lemma elementOrderProdRatio_zmod_prime {p : ℕ} (hp : p.Prime) :
    elementOrderProdRatio (Multiplicative (ZMod p)) = (p : ℝ) ^ (-(1 / (p : ℝ))) := by
  have h1 := elementOrderProdRatio_zmod_pow hp 1
  rw [pow_one, pow_one] at h1
  rw [h1]
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hp1_ne : (p : ℝ) - 1 ≠ 0 := by
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    linarith
  congr 1
  rw [Nat.cast_sub hp.one_le, Nat.cast_one]
  field_simp

private lemma prime_coprime_of_gt {p k : ℕ} (hp : p.Prime) (hk : 0 < k) (hlt : k < p) :
    p.Coprime k :=
  hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hk hlt)

private lemma elementOrderSumRatio_dihedral_lt_zmod_prod_of_lt {H : Type*} [Group H] [Finite H]
    {p : ℕ} (hp : p.Prime) (hcop : p.Coprime (Nat.card H))
    (hbound : (p : ℚ) ^ 2 + (p : ℚ) + 1 <
      4 * ((p : ℚ) ^ 2 - (p : ℚ) + 1) * elementOrderSumRatio H) :
    elementOrderSumRatio (DihedralGroup p) <
      elementOrderSumRatio (Multiplicative (ZMod p) × H) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hp_pos : (0 : ℚ) < p := Nat.cast_pos.mpr hp.pos
  rw [elementOrderSumRatio_dihedral hp,
    elementOrderSumRatio_prod_of_coprime (by rwa [natCard_zmod p]),
    elementOrderSumRatio_zmod_prime hp]
  calc ((p : ℚ) ^ 2 + (p : ℚ) + 1) / (4 * (p : ℚ) ^ 2)
      < (4 * ((p : ℚ) ^ 2 - (p : ℚ) + 1) * elementOrderSumRatio H) / (4 * (p : ℚ) ^ 2) :=
        div_lt_div_of_pos_right hbound (by positivity)
    _ = ((p : ℚ) ^ 2 - (p : ℚ) + 1) / (p : ℚ) ^ 2 * elementOrderSumRatio H := by
        field_simp

private lemma rpow_sub_one_div_two_mono {q p : ℝ} (hq : 1 < q) (hqp : q ≤ p) :
    q ^ ((q - 1) / (2 * q)) ≤ p ^ ((p - 1) / (2 * p)) := by
  have hq_pos : 0 < q := by linarith
  have hp_pos : 0 < p := by linarith
  have hexp_nonneg : 0 ≤ (q - 1) / (2 * q) := div_nonneg (by linarith) (by positivity)
  have hexp_le : (q - 1) / (2 * q) ≤ (p - 1) / (2 * p) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  exact (Real.rpow_le_rpow hq_pos.le hqp hexp_nonneg).trans
    (Real.rpow_le_rpow_of_exponent_le (by linarith) hexp_le)

private lemma elementOrderProdRatio_dihedral_lt_zmod_prod_of_lt {H : Type*} [Group H] [Finite H]
    {p : ℕ} (hp : p.Prime) (hcop : p.Coprime (Nat.card H))
    (hbound : (2 : ℝ) ^ (-(1 / 2 : ℝ)) <
      (p : ℝ) ^ (((p : ℝ) - 1) / (2 * (p : ℝ))) * elementOrderProdRatio H) :
    elementOrderProdRatio (DihedralGroup p) <
      elementOrderProdRatio (Multiplicative (ZMod p) × H) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hfactor : (p : ℝ) ^ (-(1 / (p : ℝ))) =
      (p : ℝ) ^ (-(((p : ℝ) + 1) / (2 * (p : ℝ)))) *
        (p : ℝ) ^ (((p : ℝ) - 1) / (2 * (p : ℝ))) := by
    rw [← Real.rpow_add hp_pos]
    congr 1
    field_simp
    ring
  rw [elementOrderProdRatio_dihedral hp,
    elementOrderProdRatio_prod_of_coprime (by rwa [natCard_zmod p]),
    elementOrderProdRatio_zmod_prime hp, hfactor, mul_assoc]
  have hp_rpow_pos : 0 < (p : ℝ) ^ (-(((p : ℝ) + 1) / (2 * (p : ℝ)))) :=
    Real.rpow_pos_of_pos hp_pos _
  calc (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (p : ℝ) ^ (-(((p : ℝ) + 1) / (2 * (p : ℝ))))
      < ((p : ℝ) ^ (((p : ℝ) - 1) / (2 * (p : ℝ))) * elementOrderProdRatio H) *
          (p : ℝ) ^ (-(((p : ℝ) + 1) / (2 * (p : ℝ)))) :=
        mul_lt_mul_of_pos_right hbound hp_rpow_pos
    _ = (p : ℝ) ^ (-(((p : ℝ) + 1) / (2 * (p : ℝ)))) *
          ((p : ℝ) ^ (((p : ℝ) - 1) / (2 * (p : ℝ))) * elementOrderProdRatio H) :=
        mul_comm _ _

private lemma rpow_pow_inv_of_eq {a b : ℝ} (ha : 0 ≤ a) (k m : ℕ)
    (hb : b * (k : ℝ) = -(m : ℝ)) :
    (a ^ b) ^ k = (a ^ m)⁻¹ := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul ha, hb, Real.rpow_neg ha, Real.rpow_natCast]

private lemma rpow_pow_of_eq {a b : ℝ} (ha : 0 ≤ a) (k m : ℕ)
    (hb : b * (k : ℝ) = (m : ℝ)) :
    (a ^ b) ^ k = a ^ m := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul ha, hb, Real.rpow_natCast]

end PrivateHelpers

/-! ### 1. Sharpness of $p$-Nilpotency Thresholds and Order-$18$ Non-Isomorphism -/

/-- The alternating group $A_4$ (`alternatingGroup (Fin 4)`) is not $2$-nilpotent. -/
theorem not_isPNilpotent_two_alternatingGroup_fin_four :
    ¬ Group.IsPNilpotent 2 (alternatingGroup (Fin 4)) := by
  intro hpnil
  let O := Subgroup.piCore ({2}ᶜ : Set ℕ) (alternatingGroup (Fin 4))
  have hQ : IsPGroup 2 (alternatingGroup (Fin 4) ⧸ O) :=
    Group.isPNilpotent_iff_isPGroup_quotient_piCore.mp hpnil
  have hcardA4 : Nat.card (alternatingGroup (Fin 4)) = 12 := by
    have h2 := two_mul_nat_card_alternatingGroup (α := Fin 4)
    rw [Nat.card_perm, Nat.card_fin] at h2
    change 2 * Nat.card (alternatingGroup (Fin 4)) = 24 at h2
    omega
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hQ
  have hmul : Nat.card O * 2 ^ k = 12 := by
    rw [← hk, ← Subgroup.index_eq_card, Subgroup.card_mul_index, hcardA4]
  have hnot2 : ¬ 2 ∣ Nat.card O := fun hdvd ↦
    (isPiGroup_iff_prime_dvd_card.mp
      (Subgroup.isPiGroup_piCore ({2}ᶜ : Set ℕ) _) 2 Nat.prime_two hdvd) rfl
  have hcardO : Nat.card O = 3 := by
    rcases k with _ | _ | _ | k
    · omega
    · omega
    · omega
    · have hdvd8 : 8 ∣ 12 := ⟨Nat.card O * 2 ^ k, by
        rw [pow_succ, pow_succ, pow_succ] at hmul; linarith⟩
      omega
  have hne : O ≠ ⊥ := fun hbot ↦ by
    rw [hbot, Subgroup.card_bot] at hcardO
    omega
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact alternatingGroup.not_exists_normal_nontrivial_isCyclic_fin_four
    ⟨O, inferInstance, hne, isCyclic_of_prime_card hcardO⟩

/-- For every odd prime $p > 2$, the dihedral group $D_{2 p}$ (`DihedralGroup p`) is not
$p$-nilpotent. -/
theorem not_isPNilpotent_dihedral_prime {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) :
    ¬ Group.IsPNilpotent p (DihedralGroup p) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : Fact p.Prime := ⟨hp⟩
  intro hpnil
  let N := Subgroup.piCore ({p}ᶜ : Set ℕ) (DihedralGroup p)
  have hQ : IsPGroup p (DihedralGroup p ⧸ N) :=
    Group.isPNilpotent_iff_isPGroup_quotient_piCore.mp hpnil
  have hsr_mem : ∀ i : ZMod p, DihedralGroup.sr i ∈ N := fun i ↦ by
    let q : DihedralGroup p ⧸ N := QuotientGroup.mk' N (DihedralGroup.sr i)
    have hq_sq : q ^ 2 = 1 := by
      change QuotientGroup.mk' N ((DihedralGroup.sr i) ^ 2) = 1
      rw [sq, DihedralGroup.sr_mul_sr, sub_self, DihedralGroup.r_zero, map_one]
    have hdvd2 : orderOf q ∣ 2 := orderOf_dvd_of_pow_eq_one hq_sq
    obtain ⟨k, hk⟩ := IsPGroup.iff_orderOf.mp hQ q
    have hk0 : k = 0 := by
      rcases k with _ | k
      · rfl
      · have hp_le : p ≤ p ^ (k + 1) := Nat.le_self_pow (Nat.succ_ne_zero k) p
        have hle2 : p ^ (k + 1) ≤ 2 := Nat.le_of_dvd two_pos (hk ▸ hdvd2)
        omega
    rw [hk0, pow_zero, orderOf_eq_one_iff] at hk
    exact (QuotientGroup.eq_one_iff _).mp hk
  have hr1_mem : DihedralGroup.r (1 : ZMod p) ∈ N := by
    have hmul := N.mul_mem (hsr_mem 0) (hsr_mem 1)
    rwa [DihedralGroup.sr_mul_sr, sub_zero] at hmul
  have hord : orderOf (⟨DihedralGroup.r 1, hr1_mem⟩ : N) = p := by
    rw [Subgroup.orderOf_mk, DihedralGroup.orderOf_r_one]
  have hdvd_card : p ∣ Nat.card N := by
    have hdvd0 := orderOf_dvd_natCard (⟨DihedralGroup.r 1, hr1_mem⟩ : N)
    rwa [hord] at hdvd0
  exact (isPiGroup_iff_prime_dvd_card.mp
    (Subgroup.isPiGroup_piCore ({p}ᶜ : Set ℕ) (DihedralGroup p)) p hp hdvd_card) rfl

/-- For composite odd $n = 9$, $S_3 \times C_3$ and $D_{18}$ have the same geometric element-order
mean ratio $l(S_3 \times C_3) = l(D_{18})$ yet are not isomorphic. -/
theorem elementOrderProdRatio_eq_and_isEmpty_mulEquiv_s3_c3_d18 :
    elementOrderProdRatio (Equiv.Perm (Fin 3) × Multiplicative (ZMod 3)) =
      elementOrderProdRatio (DihedralGroup 9) ∧
    IsEmpty ((Equiv.Perm (Fin 3) × Multiplicative (ZMod 3)) ≃* DihedralGroup 9) := by
  refine ⟨elementOrderProdRatio_perm_fin_three_prod_zmod_three_eq_dihedral_nine, ⟨fun e ↦ ?_⟩⟩
  let x := e.symm (DihedralGroup.r (1 : ZMod 9))
  have hx_ord : orderOf x = 9 :=
    (e.symm.orderOf_eq (DihedralGroup.r (1 : ZMod 9))).trans DihedralGroup.orderOf_r_one
  have hx1_pow : x.1 ^ 6 = 1 := by
    have hcard : Fintype.card (Equiv.Perm (Fin 3)) = 6 := by decide
    rw [← hcard, pow_card_eq_one]
  have hx2_pow : x.2 ^ 6 = 1 := by
    have h3 : x.2 ^ 3 = 1 := by
      simpa [Fintype.card_multiplicative, ZMod.card] using pow_card_eq_one (x := x.2)
    rw [show (6 : ℕ) = 3 * 2 from rfl, pow_mul, h3, one_pow]
  have hx_pow : x ^ 6 = 1 := Prod.ext hx1_pow hx2_pow
  have hdvd : 9 ∣ 6 := hx_ord ▸ orderOf_dvd_of_pow_eq_one hx_pow
  omega

/-! ### 2. Separation of $\psi''$ and $l$ Above $D_{2 p}$ -/

/-- For every prime $p > 13$, $l(D_{2 p}) < l(C_p \times A_4)$ while $C_p \times A_4$ is not
supersolvable. -/
theorem elementOrderProdRatio_zmod_prod_alternatingGroup_fin_four_gt_dihedral {p : ℕ}
    (hp : p.Prime) (hp13 : 13 < p) :
    elementOrderProdRatio (DihedralGroup p) <
      elementOrderProdRatio (Multiplicative (ZMod p) × alternatingGroup (Fin 4)) ∧
    ¬ Group.IsSupersolvable (Multiplicative (ZMod p) × alternatingGroup (Fin 4)) := by
  have hp17 : 17 ≤ p := by
    by_contra hlt
    have hcases : p = 14 ∨ p = 15 ∨ p = 16 := by omega
    rcases hcases with rfl | rfl | rfl <;> exact absurd hp (by decide)
  have hcardA4 : Nat.card (alternatingGroup (Fin 4)) = 12 := by
    have h2 := two_mul_nat_card_alternatingGroup (α := Fin 4)
    rw [Nat.card_perm, Nat.card_fin] at h2
    change 2 * Nat.card (alternatingGroup (Fin 4)) = 24 at h2
    omega
  have hcop : p.Coprime (Nat.card (alternatingGroup (Fin 4))) := by
    rw [hcardA4]
    exact prime_coprime_of_gt hp (by omega) (by omega)
  refine ⟨elementOrderProdRatio_dihedral_lt_zmod_prod_of_lt hp hcop ?_, fun hsup ↦
    alternatingGroup.not_isSupersolvable_fin_four (Group.isSupersolvable_prod_iff.mp hsup).2⟩
  rw [elementOrderProdRatio_alternatingGroup_fin_four]
  have h17_exp : (17 : ℝ) ^ ((4 : ℝ) / 9) ≤ (17 : ℝ) ^ (((17 : ℝ) - 1) / (2 * (17 : ℝ))) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have hmono : (17 : ℝ) ^ ((4 : ℝ) / 9) ≤ (p : ℝ) ^ (((p : ℝ) - 1) / (2 * (p : ℝ))) :=
    h17_exp.trans (rpow_sub_one_div_two_mono (by norm_num) (by exact_mod_cast hp17))
  have hbase : (2 : ℝ) ^ (-(1 / 2 : ℝ)) <
      (17 : ℝ) ^ ((4 : ℝ) / 9) * ((2 : ℝ) ^ (-(7 / 4 : ℝ)) * (3 : ℝ) ^ (-(1 / 3 : ℝ))) := by
    refine lt_of_pow_lt_pow_left₀ 36 (by positivity) ?_
    rw [mul_pow, mul_pow,
      rpow_pow_inv_of_eq (by positivity) 36 18 (by norm_num),
      rpow_pow_of_eq (by positivity) 36 16 (by norm_num),
      rpow_pow_inv_of_eq (by positivity) 36 63 (by norm_num),
      rpow_pow_inv_of_eq (by positivity) 36 12 (by norm_num)]
    norm_num
  exact hbase.trans_le (mul_le_mul_of_nonneg_right hmono (by positivity))

private lemma not_isSolvable_alternatingGroup_fin_five :
    ¬ Group.IsSolvable (alternatingGroup (Fin 5)) := by
  have : IsSimpleGroup (alternatingGroup (Fin 5)) := alternatingGroup.isSimpleGroup (by simp)
  intro hsolv
  have hcomm := IsSimpleGroup.comm_iff_isSolvable.mpr hsolv
  let g₁ : alternatingGroup (Fin 5) :=
    ⟨Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
  let g₂ : alternatingGroup (Fin 5) :=
    ⟨Equiv.swap 1 2 * Equiv.swap 2 3, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
  have heval : ((g₁ * g₂ : alternatingGroup (Fin 5)) : Equiv.Perm (Fin 5)) 1 =
      ((g₂ * g₁ : alternatingGroup (Fin 5)) : Equiv.Perm (Fin 5)) 1 :=
    congrArg (fun g : alternatingGroup (Fin 5) ↦ (g : Equiv.Perm (Fin 5)) 1) (hcomm g₁ g₂)
  exact absurd heval (by decide)

/-- For every prime $p > 173$, $l(D_{2 p}) < l(C_p \times A_5)$ while $C_p \times A_5$ is not
solvable. -/
theorem elementOrderProdRatio_zmod_prod_alternatingGroup_fin_five_gt_dihedral {p : ℕ}
    (hp : p.Prime) (hp173 : 173 < p) :
    elementOrderProdRatio (DihedralGroup p) <
      elementOrderProdRatio (Multiplicative (ZMod p) × alternatingGroup (Fin 5)) ∧
    ¬ Group.IsSolvable (Multiplicative (ZMod p) × alternatingGroup (Fin 5)) := by
  have hp179 : 179 ≤ p := by
    by_contra hlt
    rcases (by omega : p = 174 ∨ p = 175 ∨ p = 176 ∨ p = 177 ∨ p = 178) with
      rfl | rfl | rfl | rfl | rfl
    · have := hp.eq_one_or_self_of_dvd 2 ⟨87, rfl⟩; omega
    · have := hp.eq_one_or_self_of_dvd 5 ⟨35, rfl⟩; omega
    · have := hp.eq_one_or_self_of_dvd 2 ⟨88, rfl⟩; omega
    · have := hp.eq_one_or_self_of_dvd 3 ⟨59, rfl⟩; omega
    · have := hp.eq_one_or_self_of_dvd 2 ⟨89, rfl⟩; omega
  have hcardA5 : Nat.card (alternatingGroup (Fin 5)) = 60 := by
    have h2 := two_mul_nat_card_alternatingGroup (α := Fin 5)
    rw [Nat.card_perm, Nat.card_fin] at h2
    change 2 * Nat.card (alternatingGroup (Fin 5)) = 120 at h2
    omega
  have hcop : p.Coprime (Nat.card (alternatingGroup (Fin 5))) := by
    rw [hcardA5]
    exact prime_coprime_of_gt hp (by omega) (by omega)
  refine ⟨elementOrderProdRatio_dihedral_lt_zmod_prod_of_lt hp hcop ?_, fun hsolv ↦ ?_⟩
  · rw [elementOrderProdRatio_alternatingGroup_fin_five]
    have h13_lt : (13 : ℝ) < (p : ℝ) ^ (((p : ℝ) - 1) / (2 * (p : ℝ))) := by
      have h13_179 : (13 : ℝ) < (179 : ℝ) ^ ((45 : ℝ) / 91) := by
        refine lt_of_pow_lt_pow_left₀ 91 (by positivity) ?_
        rw [rpow_pow_of_eq (by positivity) 91 45 (by norm_num)]
        norm_num
      have h179_exp : (179 : ℝ) ^ ((45 : ℝ) / 91) ≤
          (179 : ℝ) ^ (((179 : ℝ) - 1) / (2 * (179 : ℝ))) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      exact h13_179.trans_le
        (h179_exp.trans (rpow_sub_one_div_two_mono (by norm_num) (by exact_mod_cast hp179)))
    have hA5_bound : (2 : ℝ) ^ (-(1 / 2 : ℝ)) <
        (13 : ℝ) *
          ((2 : ℝ) ^ (-(7 / 4 : ℝ)) * (3 : ℝ) ^ (-(2 / 3 : ℝ)) * (5 : ℝ) ^ (-(3 / 5 : ℝ))) := by
      refine lt_of_pow_lt_pow_left₀ 60 (by positivity) ?_
      rw [mul_pow, mul_pow, mul_pow,
        rpow_pow_inv_of_eq (by positivity) 60 30 (by norm_num),
        rpow_pow_inv_of_eq (by positivity) 60 105 (by norm_num),
        rpow_pow_inv_of_eq (by positivity) 60 40 (by norm_num),
        rpow_pow_inv_of_eq (by positivity) 60 36 (by norm_num)]
      norm_num
    exact hA5_bound.trans (mul_lt_mul_of_pos_right h13_lt (by positivity))
  · let π₂ : Multiplicative (ZMod p) × alternatingGroup (Fin 5) →* alternatingGroup (Fin 5) :=
      MonoidHom.snd _ _
    have hsurj : Function.Surjective π₂ := Prod.snd_surjective
    exact not_isSolvable_alternatingGroup_fin_five (Group.isSolvable_of_surjective hsurj)

/-! ### 3. Sharpness of Small-Prime Structure Theorems and Benchmark Separations -/

private lemma not_isCyclic_zmod_prod_quaternionGroup_two (n : ℕ) :
    ¬ IsCyclic (Multiplicative (ZMod n) × QuaternionGroup 2) := by
  intro hcyc
  let π₂ : Multiplicative (ZMod n) × QuaternionGroup 2 →* QuaternionGroup 2 := MonoidHom.snd _ _
  have hQ8_cyc : IsCyclic (QuaternionGroup 2) :=
    isCyclic_of_surjective π₂ Prod.snd_surjective
  obtain ⟨g, hg⟩ := hQ8_cyc.exists_generator
  obtain ⟨m, hm⟩ := hg (QuaternionGroup.xa 0 : QuaternionGroup 2)
  obtain ⟨k, hk⟩ := hg (QuaternionGroup.a 1 : QuaternionGroup 2)
  have hcomm :
      (QuaternionGroup.xa 0 : QuaternionGroup 2) * QuaternionGroup.a 1 =
        (QuaternionGroup.a 1 : QuaternionGroup 2) * QuaternionGroup.xa 0 := by
    rw [← hm, ← hk, ← zpow_add, ← zpow_add, add_comm]
  exact absurd hcomm (by decide)

private lemma not_isNilpotent_zmod_prod_perm_fin_three (n : ℕ) :
    ¬ Group.IsNilpotent (Multiplicative (ZMod n) × Equiv.Perm (Fin 3)) := fun _ ↦ by
  let π₂ : Multiplicative (ZMod n) × Equiv.Perm (Fin 3) →* Equiv.Perm (Fin 3) :=
    MonoidHom.snd _ _
  exact Equiv.Perm.not_isNilpotent_fin_three
    (Group.nilpotent_of_surjective π₂ Prod.snd_surjective)

/-- For every prime $p > 3$, $\psi''(D_{2 p}) < \psi''(C_p \times Q_8)$ while $C_p \times Q_8$ is
not cyclic. -/
theorem elementOrderSumRatio_zmod_prod_quaternionGroup_two_gt_dihedral {p : ℕ}
    (hp : p.Prime) (hp3 : 3 < p) :
    elementOrderSumRatio (DihedralGroup p) <
      elementOrderSumRatio (Multiplicative (ZMod p) × QuaternionGroup 2) ∧
    ¬ IsCyclic (Multiplicative (ZMod p) × QuaternionGroup 2) := by
  have hcop : p.Coprime (Nat.card (QuaternionGroup 2)) := by
    rw [natCard_quaternionGroup_two, show (8 : ℕ) = 2 ^ 3 from rfl]
    exact (prime_coprime_of_gt hp (by omega) (by omega)).pow_right 3
  refine ⟨elementOrderSumRatio_dihedral_lt_zmod_prod_of_lt hp hcop ?_,
    not_isCyclic_zmod_prod_quaternionGroup_two p⟩
  rw [elementOrderSumRatio_quaternionGroup_two]
  have hp4 : (4 : ℚ) ≤ p := by exact_mod_cast hp3
  nlinarith

/-- For every prime $p > 3$, $l(D_{2 p}) < l(C_p \times Q_8)$ while $C_p \times Q_8$ is not
cyclic. -/
theorem elementOrderProdRatio_zmod_prod_quaternionGroup_two_gt_dihedral {p : ℕ}
    (hp : p.Prime) (hp3 : 3 < p) :
    elementOrderProdRatio (DihedralGroup p) <
      elementOrderProdRatio (Multiplicative (ZMod p) × QuaternionGroup 2) ∧
    ¬ IsCyclic (Multiplicative (ZMod p) × QuaternionGroup 2) := by
  have hp5 : 5 ≤ p := by
    by_contra hlt
    have hp_eq : p = 4 := by omega
    subst hp_eq
    exact absurd hp (by decide)
  have hcop : p.Coprime (Nat.card (QuaternionGroup 2)) := by
    rw [natCard_quaternionGroup_two, show (8 : ℕ) = 2 ^ 3 from rfl]
    exact (prime_coprime_of_gt hp (by omega) (by omega)).pow_right 3
  refine ⟨elementOrderProdRatio_dihedral_lt_zmod_prod_of_lt hp hcop ?_,
    not_isCyclic_zmod_prod_quaternionGroup_two p⟩
  rw [elementOrderProdRatio_quaternionGroup_two]
  have hmono : (5 : ℝ) ^ ((2 : ℝ) / 5) ≤ (p : ℝ) ^ (((p : ℝ) - 1) / (2 * (p : ℝ))) := by
    rw [show ((2 : ℝ) / 5) = ((5 : ℝ) - 1) / (2 * (5 : ℝ)) by norm_num]
    exact rpow_sub_one_div_two_mono (by norm_num) (by exact_mod_cast hp5)
  have hbase : (2 : ℝ) ^ (-(1 / 2 : ℝ)) <
      (5 : ℝ) ^ ((2 : ℝ) / 5) * (2 : ℝ) ^ (-(11 / 8 : ℝ)) := by
    refine lt_of_pow_lt_pow_left₀ 40 (by positivity) ?_
    rw [mul_pow,
      rpow_pow_inv_of_eq (by positivity) 40 20 (by norm_num),
      rpow_pow_of_eq (by positivity) 40 16 (by norm_num),
      rpow_pow_inv_of_eq (by positivity) 40 55 (by norm_num)]
    norm_num
  exact hbase.trans_le (mul_le_mul_of_nonneg_right hmono (by positivity))

/-- For every prime $p > 5$, $\psi''(D_{2 p}) < \psi''(C_p \times S_3)$ while $C_p \times S_3$ is
not nilpotent. -/
theorem elementOrderSumRatio_zmod_prod_perm_fin_three_gt_dihedral {p : ℕ}
    (hp : p.Prime) (hp5 : 5 < p) :
    elementOrderSumRatio (DihedralGroup p) <
      elementOrderSumRatio (Multiplicative (ZMod p) × Equiv.Perm (Fin 3)) ∧
    ¬ Group.IsNilpotent (Multiplicative (ZMod p) × Equiv.Perm (Fin 3)) := by
  have hcardS3 : Nat.card (Equiv.Perm (Fin 3)) = 2 * 3 := by
    rw [Nat.card_perm, Nat.card_fin]; decide
  have hcop : p.Coprime (Nat.card (Equiv.Perm (Fin 3))) := by
    rw [hcardS3]
    exact (prime_coprime_of_gt hp (by omega) (by omega)).mul_right
      (prime_coprime_of_gt hp (by omega) (by omega))
  refine ⟨elementOrderSumRatio_dihedral_lt_zmod_prod_of_lt hp hcop ?_,
    not_isNilpotent_zmod_prod_perm_fin_three p⟩
  rw [elementOrderSumRatio_perm_fin_three]
  have hp6 : (6 : ℚ) ≤ p := by exact_mod_cast hp5
  nlinarith

/-- For every prime $p > 5$, $l(D_{2 p}) < l(C_p \times S_3)$ while $C_p \times S_3$ is not
nilpotent. -/
theorem elementOrderProdRatio_zmod_prod_perm_fin_three_gt_dihedral {p : ℕ}
    (hp : p.Prime) (hp5 : 5 < p) :
    elementOrderProdRatio (DihedralGroup p) <
      elementOrderProdRatio (Multiplicative (ZMod p) × Equiv.Perm (Fin 3)) ∧
    ¬ Group.IsNilpotent (Multiplicative (ZMod p) × Equiv.Perm (Fin 3)) := by
  have hp7 : 7 ≤ p := by
    by_contra hlt
    have hp_eq : p = 6 := by omega
    subst hp_eq
    exact absurd hp (by decide)
  have hcardS3 : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
    rw [Nat.card_perm, Nat.card_fin]; decide
  have hcop : p.Coprime (Nat.card (Equiv.Perm (Fin 3))) := by
    rw [hcardS3]
    exact prime_coprime_of_gt hp (by omega) (by omega)
  refine ⟨elementOrderProdRatio_dihedral_lt_zmod_prod_of_lt hp hcop ?_,
    not_isNilpotent_zmod_prod_perm_fin_three p⟩
  rw [elementOrderProdRatio_perm_fin_three]
  have hmono : (7 : ℝ) ^ ((3 : ℝ) / 7) ≤ (p : ℝ) ^ (((p : ℝ) - 1) / (2 * (p : ℝ))) := by
    rw [show ((3 : ℝ) / 7) = ((7 : ℝ) - 1) / (2 * (7 : ℝ)) by norm_num]
    exact rpow_sub_one_div_two_mono (by norm_num) (by exact_mod_cast hp7)
  have hbase : (2 : ℝ) ^ (-(1 / 2 : ℝ)) <
      (7 : ℝ) ^ ((3 : ℝ) / 7) * ((2 : ℝ) ^ (-(1 / 2 : ℝ)) * (3 : ℝ) ^ (-(2 / 3 : ℝ))) := by
    refine lt_of_pow_lt_pow_left₀ 42 (by positivity) ?_
    rw [mul_pow, mul_pow,
      rpow_pow_inv_of_eq (by positivity) 42 21 (by norm_num),
      rpow_pow_of_eq (by positivity) 42 18 (by norm_num),
      rpow_pow_inv_of_eq (by positivity) 42 28 (by norm_num)]
    norm_num
  exact hbase.trans_le (mul_le_mul_of_nonneg_right hmono (by positivity))

/-- Strict double separation $l(D_6) < l(C_{12}) < l(C_2 \times C_2)$, exhibiting a finite cyclic
group $C_{12}$ captured by the $3$-divisible bound $l(G) > l(D_6)$ strictly below the unconditional
cyclicity threshold $l(C_2 \times C_2)$. -/
theorem elementOrderProdRatio_dihedral_three_lt_zmod_twelve_lt_zmod_two_prod :
    elementOrderProdRatio (DihedralGroup 3) <
      elementOrderProdRatio (Multiplicative (ZMod 12)) ∧
    elementOrderProdRatio (Multiplicative (ZMod 12)) <
      elementOrderProdRatio (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) := by
  have h12 : elementOrderProdRatio (Multiplicative (ZMod 12)) =
      (2 : ℝ) ^ (-(3 / 4 : ℝ)) * (3 : ℝ) ^ (-(1 / 3 : ℝ)) := by
    rw [show (12 : ℕ) = 2 ^ 2 * 3 from rfl,
      elementOrderProdRatio_zmod_mul_of_coprime (by decide),
      elementOrderProdRatio_zmod_pow Nat.prime_two 2,
      elementOrderProdRatio_zmod_prime Nat.prime_three]
    congr 1; congr 1; norm_num
  rw [elementOrderProdRatio_dihedral Nat.prime_three, h12,
    elementOrderProdRatio_zmod_two_prod]
  refine ⟨lt_of_pow_lt_pow_left₀ 12 (by positivity) ?_,
    lt_of_pow_lt_pow_left₀ 12 (by positivity) ?_⟩
  · rw [mul_pow, mul_pow,
      rpow_pow_inv_of_eq (by positivity) 12 6 (by norm_num),
      rpow_pow_inv_of_eq (by positivity) 12 8 (by norm_num),
      rpow_pow_inv_of_eq (by positivity) 12 9 (by norm_num),
      rpow_pow_inv_of_eq (by positivity) 12 4 (by norm_num)]
    norm_num
  · rw [mul_pow,
      rpow_pow_inv_of_eq (by positivity) 12 9 (by norm_num),
      rpow_pow_inv_of_eq (by positivity) 12 4 (by norm_num),
      rpow_pow_inv_of_eq (by positivity) 12 15 (by norm_num)]
    norm_num

/-- Strict double separation $\psi''(D_6) < \psi''(C_{180}) < \psi''(C_2 \times C_2)$, exhibiting a
finite cyclic group $C_{180}$ captured by the $3$-divisible bound $\psi''(G) > \psi''(D_6)$
strictly below $\psi''(C_2 \times C_2)$. -/
theorem elementOrderSumRatio_dihedral_three_lt_zmod_180_lt_zmod_two_prod :
    elementOrderSumRatio (DihedralGroup 3) <
      elementOrderSumRatio (Multiplicative (ZMod 180)) ∧
    elementOrderSumRatio (Multiplicative (ZMod 180)) <
      elementOrderSumRatio (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) := by
  have h180 : elementOrderSumRatio (Multiplicative (ZMod 180)) =
      (11 / 16 : ℚ) * (61 / 81) * (21 / 25) := by
    rw [show (180 : ℕ) = (2 ^ 2 * 3 ^ 2) * 5 from rfl,
      elementOrderSumRatio_zmod_mul_of_coprime (by decide),
      elementOrderSumRatio_zmod_mul_of_coprime (by decide),
      elementOrderSumRatio_zmod_pow Nat.prime_two 2,
      elementOrderSumRatio_zmod_pow Nat.prime_three 2,
      elementOrderSumRatio_zmod_prime Nat.prime_five]
    norm_num
  rw [elementOrderSumRatio_dihedral Nat.prime_three, h180,
    elementOrderSumRatio_zmod_two_prod]
  norm_num

/-- Strict double separation $\psi''(D_{10}) < \psi''(C_5 \times Q_8) < \psi''(S_3)$, exhibiting a
finite nilpotent group $C_5 \times Q_8$ captured by $\psi''(G) > \psi''(D_{10})$ strictly below the
unconditional nilpotency threshold $\psi''(S_3)$. -/
theorem elementOrderSumRatio_dihedral_five_lt_c5_q8_lt_s3 :
    elementOrderSumRatio (DihedralGroup 5) <
      elementOrderSumRatio (Multiplicative (ZMod 5) × QuaternionGroup 2) ∧
    elementOrderSumRatio (Multiplicative (ZMod 5) × QuaternionGroup 2) <
      elementOrderSumRatio (Equiv.Perm (Fin 3)) := by
  have hcop : (Nat.card (Multiplicative (ZMod 5))).Coprime (Nat.card (QuaternionGroup 2)) := by
    rw [natCard_zmod 5, natCard_quaternionGroup_two]; decide
  rw [elementOrderSumRatio_dihedral Nat.prime_five,
    elementOrderSumRatio_prod_of_coprime hcop,
    elementOrderSumRatio_zmod_prime Nat.prime_five,
    elementOrderSumRatio_quaternionGroup_two,
    elementOrderSumRatio_perm_fin_three]
  norm_num

/-- Strict double separation $l(D_{10}) < l(C_5 \times Q_8) < l(S_3)$, exhibiting a finite
nilpotent group $C_5 \times Q_8$ captured by $l(G) > l(D_{10})$ strictly below the unconditional
nilpotency threshold $l(S_3)$. -/
theorem elementOrderProdRatio_dihedral_five_lt_c5_q8_lt_s3 :
    elementOrderProdRatio (DihedralGroup 5) <
      elementOrderProdRatio (Multiplicative (ZMod 5) × QuaternionGroup 2) ∧
    elementOrderProdRatio (Multiplicative (ZMod 5) × QuaternionGroup 2) <
      elementOrderProdRatio (Equiv.Perm (Fin 3)) := by
  have hleft : elementOrderProdRatio (DihedralGroup 5) <
      elementOrderProdRatio (Multiplicative (ZMod 5) × QuaternionGroup 2) :=
    (elementOrderProdRatio_zmod_prod_quaternionGroup_two_gt_dihedral Nat.prime_five (by omega)).1
  refine ⟨hleft, ?_⟩
  have hcop : (Nat.card (Multiplicative (ZMod 5))).Coprime (Nat.card (QuaternionGroup 2)) := by
    rw [natCard_zmod 5, natCard_quaternionGroup_two]; decide
  rw [elementOrderProdRatio_prod_of_coprime hcop,
    elementOrderProdRatio_zmod_prime Nat.prime_five,
    elementOrderProdRatio_quaternionGroup_two,
    elementOrderProdRatio_perm_fin_three]
  have hlt_third : (5 : ℝ) ^ (-(1 / (5 : ℝ))) * (2 : ℝ) ^ (-(11 / 8 : ℝ)) < (1 / 3 : ℝ) := by
    refine lt_of_pow_lt_pow_left₀ 40 (by positivity) ?_
    rw [mul_pow,
      rpow_pow_inv_of_eq (by positivity) 40 8 (by norm_num),
      rpow_pow_inv_of_eq (by positivity) 40 55 (by norm_num)]
    norm_num
  have hthird_lt : (1 / 3 : ℝ) < (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (3 : ℝ) ^ (-(2 / 3 : ℝ)) := by
    refine lt_of_pow_lt_pow_left₀ 6 (by positivity) ?_
    rw [mul_pow,
      rpow_pow_inv_of_eq (by positivity) 6 3 (by norm_num),
      rpow_pow_inv_of_eq (by positivity) 6 4 (by norm_num)]
    norm_num
  exact hlt_third.trans hthird_lt

/-! ### 4. Sharpness of the Prime-Divisor Count Bound for Odd-Order Cyclic Groups -/

/-- The odd-order cyclic group $C_{315}$ ($315 = 3^2 \cdot 5 \cdot 7$, with three distinct prime
divisors exceeding $(3 + 1) / 2 = 2$ at least prime divisor $p = 3$) satisfies
$l(C_{315}) < l(D_6)$. -/
theorem elementOrderProdRatio_zmod_315_lt_dihedral_three :
    elementOrderProdRatio (Multiplicative (ZMod 315)) <
      elementOrderProdRatio (DihedralGroup 3) := by
  have h315 : elementOrderProdRatio (Multiplicative (ZMod 315)) =
      (3 : ℝ) ^ (-(4 / 9 : ℝ)) * ((5 : ℝ) ^ (-(1 / 5 : ℝ)) * (7 : ℝ) ^ (-(1 / 7 : ℝ))) := by
    rw [show (315 : ℕ) = 3 ^ 2 * (5 * 7) from rfl,
      elementOrderProdRatio_zmod_mul_of_coprime (by decide),
      elementOrderProdRatio_zmod_mul_of_coprime (by decide),
      elementOrderProdRatio_zmod_pow Nat.prime_three 2,
      elementOrderProdRatio_zmod_prime Nat.prime_five,
      elementOrderProdRatio_zmod_prime Nat.prime_seven]
    congr 1; congr 1; norm_num
  have hD6 : elementOrderProdRatio (DihedralGroup 3) =
      (3 : ℝ) ^ (-(4 / 9 : ℝ)) * ((2 : ℝ) ^ (-(1 / 2 : ℝ)) * (3 : ℝ) ^ (-(2 / 9 : ℝ))) := by
    rw [elementOrderProdRatio_dihedral Nat.prime_three,
      show (3 : ℝ) ^ (-(4 / 9 : ℝ)) * ((2 : ℝ) ^ (-(1 / 2 : ℝ)) * (3 : ℝ) ^ (-(2 / 9 : ℝ))) =
        (2 : ℝ) ^ (-(1 / 2 : ℝ)) * ((3 : ℝ) ^ (-(4 / 9 : ℝ)) * (3 : ℝ) ^ (-(2 / 9 : ℝ))) by ring,
      ← Real.rpow_add (by positivity : (0 : ℝ) < 3)]
    congr 2; norm_num
  rw [h315, hD6]
  refine mul_lt_mul_of_pos_left ?_ (by positivity)
  have hlo : (5 : ℝ) ^ (-(1 / 5 : ℝ)) * (7 : ℝ) ^ (-(1 / 7 : ℝ)) < (11 / 20 : ℝ) := by
    refine lt_of_pow_lt_pow_left₀ 35 (by positivity) ?_
    rw [mul_pow,
      rpow_pow_inv_of_eq (by positivity) 35 7 (by norm_num),
      rpow_pow_inv_of_eq (by positivity) 35 5 (by norm_num)]
    norm_num
  have hhi : (11 / 20 : ℝ) < (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (3 : ℝ) ^ (-(2 / 9 : ℝ)) := by
    refine lt_of_pow_lt_pow_left₀ 18 (by positivity) ?_
    rw [mul_pow,
      rpow_pow_inv_of_eq (by positivity) 18 9 (by norm_num),
      rpow_pow_inv_of_eq (by positivity) 18 4 (by norm_num)]
    norm_num
  exact hlo.trans hhi

end

end Papers.arxiv_2212_13770
