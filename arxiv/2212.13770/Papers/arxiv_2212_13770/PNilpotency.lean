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

import PaperLib.GroupTheory.OrderOfElement.ElementOrderMean.IndexCriteria
import PaperLib.GroupTheory.OrderOfElement.ElementOrderMean.SemidirectProd
import PaperLib.GroupTheory.Finite.PCriterion
import PaperLib.GroupTheory.PGroup.Frattini
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.Frattini
import Mathlib.GroupTheory.SchurZassenhaus
import Mathlib.Tactic.Positivity
import Papers.arxiv_2212_13770.Properties

/-!
# Cited Index Criteria, Theorem A ($p = 2$), and Theorem B ($p$-Nilpotency Above $D_{2 p}$)

Formalization under standard Lean axioms of the cited structural index criteria
(`theorem_1_1_{a,b,c,d}_{sum,prod}`), Theorem A ($p = 2$, $2$-nilpotency above $l(A_4)$),
strict antitonicity of $l(D_{2 p})$, and Theorem B (minimal counterexample proof of $p$-nilpotency
and $G = O_p(G) \times O_{p'}(G)$ above $l(D_{2 p})$) from Valentina Grazian, Carmine Monetta, and
Marialaura Noce, *On the structure of finite groups determined by the arithmetic and geometric means
of element orders*, *Comm. Algebra* **52** (2024), no. 7, 2715–2723 (`arXiv:2212.13770v2`).

## Main declarations & source correspondence (`main.tex`)

* Cited index criteria (Theorem 1.1 (a)–(d)): `theorem_1_1_{a,b,c,d}_{sum,prod}`.
* Theorem A ($p = 2$) and Table 2 monotonicity: `theoremA_two_nilpotent`,
  `dihedral_prodRatio_strictAnti`.
* Theorem B: `theoremB_main`, `theoremB_pNilpotent`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2212_13770

public section

open PaperLib.GroupTheory.OrderOfElement

universe u

open scoped Pointwise

/-! ### Cited Index Criteria (`Thm1.1` (a)–(d)) -/

section CitedIndexCriteria

/-- Cyclicity criterion for $\psi''$: if $\psi''(C_2 \times C_2) < \psi''(G)$, then $G$ is
cyclic. -/
theorem theorem_1_1_a_sum {G : Type u} [Group G] [Finite G]
    (h : elementOrderSumRatio (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) <
      elementOrderSumRatio G) : IsCyclic G :=
  isCyclic_of_elementOrderSumRatio_gt_zmod_two_prod h

/-- Cyclicity criterion for $l$: if $l(C_2 \times C_2) < l(G)$, then $G$ is cyclic. -/
theorem theorem_1_1_a_prod {G : Type u} [Group G] [Finite G]
    (h : elementOrderProdRatio (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) <
      elementOrderProdRatio G) : IsCyclic G :=
  isCyclic_of_elementOrderProdRatio_gt_zmod_two_prod h

/-- Commutativity criterion for $\psi''$: if $\psi''(Q_8) < \psi''(G)$, then $G$ is abelian. -/
theorem theorem_1_1_b_sum {G : Type u} [Group G] [Finite G]
    (h : elementOrderSumRatio (QuaternionGroup 2) < elementOrderSumRatio G) :
    IsMulCommutative G :=
  isMulCommutative_of_elementOrderSumRatio_gt_quaternionGroup_two h

/-- Commutativity criterion for $l$: if $l(Q_8) < l(G)$, then $G$ is abelian. -/
theorem theorem_1_1_b_prod {G : Type u} [Group G] [Finite G]
    (h : elementOrderProdRatio (QuaternionGroup 2) < elementOrderProdRatio G) :
    IsMulCommutative G :=
  isMulCommutative_of_elementOrderProdRatio_gt_quaternionGroup_two h

/-- Nilpotency criterion for $\psi''$: if $\psi''(S_3) < \psi''(G)$, then $G$ is nilpotent. -/
theorem theorem_1_1_c_sum {G : Type u} [Group G] [Finite G]
    (h : elementOrderSumRatio (Equiv.Perm (Fin 3)) < elementOrderSumRatio G) :
    Group.IsNilpotent G :=
  isNilpotent_of_elementOrderSumRatio_gt_perm_fin_three h

/-- Nilpotency criterion for $l$: if $l(S_3) < l(G)$, then $G$ is nilpotent. -/
theorem theorem_1_1_c_prod {G : Type u} [Group G] [Finite G]
    (h : elementOrderProdRatio (Equiv.Perm (Fin 3)) < elementOrderProdRatio G) :
    Group.IsNilpotent G :=
  isNilpotent_of_elementOrderProdRatio_gt_perm_fin_three h

/-- Supersolvability criterion for $\psi''$: if $\psi''(A_4) < \psi''(G)$, then $G$ is
supersolvable. -/
theorem theorem_1_1_d_sum {G : Type u} [Group G] [Finite G]
    (h : elementOrderSumRatio (alternatingGroup (Fin 4)) < elementOrderSumRatio G) :
    Group.IsSupersolvable G :=
  isSupersolvable_of_elementOrderSumRatio_gt_alternatingGroup_fin_four h

/-- Supersolvability criterion for $l$: if $l(A_4) < l(G)$, then $G$ is supersolvable. -/
theorem theorem_1_1_d_prod {G : Type u} [Group G] [Finite G]
    (h : elementOrderProdRatio (alternatingGroup (Fin 4)) < elementOrderProdRatio G) :
    Group.IsSupersolvable G :=
  isSupersolvable_of_elementOrderProdRatio_gt_alternatingGroup_fin_four h

end CitedIndexCriteria

/-! ### Theorem A ($p = 2$) and Theorem B ($p > 2$) -/

section TheoremAB

private lemma rpow_pow_inv_of_eq {a b : ℝ} (ha : 0 ≤ a) (k m : ℕ)
    (hb : b * (k : ℝ) = -(m : ℝ)) : (a ^ b) ^ k = (a ^ m)⁻¹ := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul ha, hb, Real.rpow_neg ha, Real.rpow_natCast]

private lemma rpow_pow_of_eq {a b : ℝ} (ha : 0 ≤ a) (k m : ℕ)
    (hb : b * (k : ℝ) = (m : ℝ)) : (a ^ b) ^ k = a ^ m := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul ha, hb, Real.rpow_natCast]

/-- Every finite group $G$ satisfying $l(A_4) < l(G)$ is $2$-nilpotent. -/
theorem theoremA_two_nilpotent {G : Type u} [Group G] [Finite G]
    (h : elementOrderProdRatio (alternatingGroup (Fin 4)) < elementOrderProdRatio G) :
    Group.IsPNilpotent 2 G := by
  have : Group.IsSupersolvable G := theorem_1_1_d_prod h
  exact isPNilpotent_two_of_isSupersolvable

/-- The dihedral ratio $l(D_{2 p})$ is strictly decreasing in primes $p$. -/
theorem dihedral_prodRatio_strictAnti {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) :
    elementOrderProdRatio (DihedralGroup q) <
      elementOrderProdRatio (DihedralGroup p) :=
  elementOrderProdRatio_dihedral_strictAnti hp hq hpq

private lemma ne_prodRatio_dihedral_of_isPNilpotent {K : Type*} [Group K] [Finite K] {p : ℕ}
    (hp : p.Prime) (hp2 : 2 < p) (hp_dvd : p ∣ Nat.card K) (hpnil : Group.IsPNilpotent p K) :
    elementOrderProdRatio K ≠ elementOrderProdRatio (DihedralGroup p) := by
  intro heq
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨P, hP_norm, hP_cyc, _⟩ := lemma_2_6_cyclic_sylow_prod hp
    (heq ▸ lemma_3_3_inv_lt_dihedral_prod hp (by omega))
  let N : Subgroup K := Subgroup.piCore ({p}ᶜ : Set ℕ) K
  obtain ⟨N₀, _, hN₀_pi, hN₀_compl⟩ :=
    (Group.isPNilpotent_iff_exists_normal_isComplement'_sylow hp).mp hpnil
  have hN_eq : N₀ = N := (Group.eq_piCore_of_normal_of_isComplement'_sylow hp hN₀_pi
    (hN₀_compl P)).1
  have hcompl : (P : Subgroup K).IsComplement' N := (hN_eq ▸ hN₀_compl P).symm
  obtain ⟨a, ha_card⟩ := IsPGroup.iff_card.mp P.isPGroup
  have hN_not_dvd : ¬ p ∣ Nat.card N := fun hdvd ↦
    (isPiGroup_iff_prime_dvd_card.mp (Subgroup.isPiGroup_piCore ({p}ᶜ : Set ℕ) K)) p hp hdvd rfl
  have hcop_pm : p.Coprime (Nat.card N) := hp.coprime_iff_not_dvd.mpr hN_not_dvd
  have hcop_PN : (Nat.card (P : Subgroup K)).Coprime (Nat.card N) := by
    rw [ha_card]; exact hcop_pm.pow_left a
  have ha_pos : 1 ≤ a := by
    by_contra ha0; have ha_eq : a = 0 := by omega
    have hmul := hcompl.card_mul_card; rw [ha_card, ha_eq, pow_zero, one_mul] at hmul
    exact hN_not_dvd (hmul ▸ hp_dvd)
  have hK_eq := elementOrderProdRatio_eq_mul_of_normal_isComplement hcompl hcop_PN
  obtain ⟨-, hP_ratio, -, -⟩ := lemma_2_4_cyclic_prime_pow hp ha_pos ha_card
  set m : ℕ := Nat.card N
  have hm_pos : 1 ≤ m := Nat.card_pos
  have hp_posR : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hm_posR : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
  have hp1_posR : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (3 : ℝ) ≤ p := by exact_mod_cast hp2
    linarith
  have hρN_pos : 0 < elementOrderProd N := elementOrderProd_pos N
  set E : ℕ := 2 * (p - 1) * p ^ a * m
  have hp1 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by rw [Nat.cast_sub hp.one_le, Nat.cast_one]
  have hpa1 : ((p ^ a - 1 : ℕ) : ℝ) = (p : ℝ) ^ a - 1 := by
    rw [Nat.cast_sub (Nat.one_le_pow a p hp.pos)]; push_cast; rfl
  have hE : (E : ℝ) = 2 * ((p : ℝ) - 1) * (p : ℝ) ^ a * (m : ℝ) := by
    dsimp [E]; push_cast [hp1]; ring
  have hpowE : (elementOrderProdRatio K) ^ E =
      (elementOrderProdRatio (DihedralGroup p)) ^ E := congrArg (· ^ E) heq
  have hlhsE : (elementOrderProdRatio K) ^ E =
      ((p : ℝ) ^ (2 * m * (p ^ a - 1)))⁻¹ *
        ((elementOrderProd N : ℝ) ^ (2 * (p - 1) * p ^ a) / (m : ℝ) ^ E) := by
    rw [hK_eq, mul_pow, hP_ratio, elementOrderProdRatio_def N]
    congr 1
    · refine rpow_pow_inv_of_eq hp_posR.le E (2 * m * (p ^ a - 1)) ?_
      rw [hE]; push_cast; rw [hpa1]; field_simp [hp_posR.ne', hp1_posR.ne']
    · rw [div_pow]; congr 1
      refine rpow_pow_of_eq (Nat.cast_nonneg _) E (2 * (p - 1) * p ^ a) ?_
      rw [show (Nat.card N : ℝ) = m from rfl, hE]; push_cast; rw [hp1]
      field_simp [hm_posR.ne']
  have hrhsE : (elementOrderProdRatio (DihedralGroup p)) ^ E =
      ((2 : ℝ) ^ ((p - 1) * p ^ a * m) *
        (p : ℝ) ^ ((p - 1) * m * p ^ (a - 1) * (p + 1)))⁻¹ := by
    rw [elementOrderProdRatio_dihedral hp, mul_pow, mul_inv]
    congr 1
    · refine rpow_pow_inv_of_eq (by positivity) E ((p - 1) * p ^ a * m) ?_
      rw [hE]; push_cast; rw [hp1]; ring
    · refine rpow_pow_inv_of_eq hp_posR.le E ((p - 1) * m * p ^ (a - 1) * (p + 1)) ?_
      have hpa : (p : ℝ) ^ a = (p : ℝ) * (p : ℝ) ^ (a - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel ha_pos]
      rw [hE]; push_cast; rw [hpa, hp1]; field_simp [hp_posR.ne']
  rw [hlhsE, hrhsE] at hpowE
  have hclearR : (2 : ℝ) ^ ((p - 1) * p ^ a * m) *
      (p : ℝ) ^ ((p - 1) * m * p ^ (a - 1) * (p + 1)) *
      (elementOrderProd N : ℝ) ^ (2 * (p - 1) * p ^ a) =
      (p : ℝ) ^ (2 * m * (p ^ a - 1)) * (m : ℝ) ^ E := by
    have hmul := congrArg (· * ((p : ℝ) ^ (2 * m * (p ^ a - 1)) * (m : ℝ) ^ E *
      ((2 : ℝ) ^ ((p - 1) * p ^ a * m) *
        (p : ℝ) ^ ((p - 1) * m * p ^ (a - 1) * (p + 1))))) hpowE
    field_simp [(by positivity : (0 : ℝ) < (p : ℝ) ^ (2 * m * (p ^ a - 1))),
      (by positivity : (0 : ℝ) < (m : ℝ) ^ E),
      (by positivity : (0 : ℝ) < (2 : ℝ) ^ ((p - 1) * p ^ a * m) *
        (p : ℝ) ^ ((p - 1) * m * p ^ (a - 1) * (p + 1)))] at hmul
    linarith
  have hclear : 2 ^ ((p - 1) * p ^ a * m) * p ^ ((p - 1) * m * p ^ (a - 1) * (p + 1)) *
      (elementOrderProd N) ^ (2 * (p - 1) * p ^ a) =
      p ^ (2 * m * (p ^ a - 1)) * m ^ E := by exact_mod_cast hclearR
  have hcop_2 : p.Coprime (2 ^ ((p - 1) * p ^ a * m)) :=
    (hp.coprime_iff_not_dvd.mpr fun hdvd ↦ by
      have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hdvd; omega).pow_right _
  have hcop_ρN : p.Coprime ((elementOrderProd N) ^ (2 * (p - 1) * p ^ a)) := by
    let _ := Fintype.ofFinite N
    refine Nat.Coprime.pow_right _ ?_
    rw [elementOrderProd_eq_prod]
    exact Nat.Coprime.prod_right fun x _ ↦ hcop_pm.coprime_dvd_right (orderOf_dvd_natCard x)
  have hfact := congrArg (fun k : ℕ ↦ k.factorization p) hclear
  rw [Nat.factorization_mul (mul_ne_zero (by positivity) (pow_pos hp.pos _).ne')
      (pow_pos hρN_pos _).ne', Nat.factorization_mul (by positivity) (pow_pos hp.pos _).ne',
    Nat.factorization_mul (pow_pos hp.pos _).ne' (pow_pos hm_pos _).ne',
    Finsupp.add_apply, Finsupp.add_apply, Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (hp.coprime_iff_not_dvd.mp hcop_2),
    Nat.factorization_eq_zero_of_not_dvd (hp.coprime_iff_not_dvd.mp hcop_ρN),
    Nat.factorization_eq_zero_of_not_dvd (hp.coprime_iff_not_dvd.mp (hcop_pm.pow_right E)),
    zero_add, add_zero, add_zero, hp.factorization_pow, hp.factorization_pow,
    Finsupp.single_eq_same, Finsupp.single_eq_same] at hfact
  rcases eq_or_lt_of_le ha_pos with rfl | ha2
  · rw [pow_one, pow_zero, mul_one] at hfact
    have hcancel : (p - 1) * m * (p + 1) = (p - 1) * m * 2 := by rw [hfact]; ring
    have := Nat.eq_of_mul_eq_mul_left (mul_pos (by omega) hm_pos) hcancel; omega
  · have hp_dvd_rhs : p ∣ 2 * m * (p ^ a - 1) := hfact ▸
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) _) _
    have hp_dvd_sub : p ∣ p ^ a - 1 := ((hp.coprime_iff_not_dvd.mpr fun hdvd ↦ by
        have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hdvd; omega).mul_right
        hcop_pm).dvd_of_dvd_mul_left hp_dvd_rhs
    have h1_eq : 1 = p ^ a - (p ^ a - 1) := by have := Nat.one_le_pow a p hp.pos; omega
    exact hp.not_dvd_one (h1_eq ▸ Nat.dvd_sub (dvd_pow_self p (by omega)) hp_dvd_sub)

private lemma isCyclic_mulAut_of_prime_card {P : Type*} [Group P] {p : ℕ}
    (hp : p.Prime) (hcardP : Nat.card P = p) : IsCyclic (MulAut P) := by
  have : Fact p.Prime := ⟨hp⟩
  have : IsCyclic P := isCyclic_of_prime_card hcardP
  let e : MulAut P ≃* (ZMod p)ˣ := hcardP ▸ IsCyclic.mulAutMulEquiv (G := P)
  exact isCyclic_of_surjective e.symm e.symm.surjective

private lemma not_isPNilpotent_of_normal_selfCentralizing_prime_complement {G : Type*} [Group G]
    [Finite G] {p q : ℕ} (hp : p.Prime) (hq : q.Prime) {P Q : Subgroup G} [P.Normal]
    (hcardP : Nat.card P = p) (hcardQ : Nat.card Q = q)
    (hcent : Subgroup.centralizer (P : Set G) = P) (hcompl : P.IsComplement' Q) :
    ¬ Group.IsPNilpotent p G := by
  intro hpnil
  have : Fact p.Prime := ⟨hp⟩
  have hcardG : Nat.card G = p * q := by rw [← hcompl.card_mul_card, hcardP, hcardQ]
  have hqp : q ≠ p := by
    intro rfl
    have : IsCyclic P := isCyclic_of_prime_card hcardP
    let e : MulAut P ≃* (ZMod q)ˣ := hcardP ▸ IsCyclic.mulAutMulEquiv (G := P)
    have hcard_aut : Nat.card (MulAut P) = q - 1 := by
      rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
        Nat.totient_prime hq]
    let φ : Q →* MulAut P :=
      P.normalizerMonoidHom.comp (Subgroup.inclusion Subgroup.le_normalizer_of_normal)
    have hQ_sub_P : Q ≤ P := fun x hx ↦ by
      have hord1 : orderOf (φ ⟨x, hx⟩) ∣ q :=
        (orderOf_map_dvd φ ⟨x, hx⟩).trans (hcardQ ▸ orderOf_dvd_natCard (⟨x, hx⟩ : Q))
      have hord2 : orderOf (φ ⟨x, hx⟩) ∣ q - 1 := hcard_aut ▸ orderOf_dvd_natCard _
      have hord_dvd1 : orderOf (φ ⟨x, hx⟩) ∣ 1 := by
        have hsub := Nat.dvd_sub hord1 hord2
        rwa [Nat.sub_sub_self hq.one_le] at hsub
      have hφ1 : φ ⟨x, hx⟩ = 1 := orderOf_eq_one_iff.mp (Nat.dvd_one.mp hord_dvd1)
      have hker : (⟨x, Subgroup.le_normalizer_of_normal hx⟩ : Subgroup.normalizer P) ∈
          P.normalizerMonoidHom.ker := hφ1
      rw [P.normalizerMonoidHom_ker, Subgroup.mem_subgroupOf, hcent] at hker; exact hker
    have hQ1 : Nat.card Q = 1 :=
      (Subgroup.eq_bot_iff_card Q).mp (eq_bot_iff.mpr fun x hx ↦
        Subgroup.mem_bot.mpr (Subgroup.disjoint_def.mp hcompl.disjoint (hQ_sub_P hx) hx))
    exact hq.ne_one (hcardQ.symm.trans hQ1)
  have hfactG : (Nat.card G).factorization p = 1 := by
    rw [hcardG, Nat.factorization_mul hp.ne_zero hq.ne_zero, Finsupp.add_apply,
      hp.factorization_self, Nat.factorization_eq_zero_of_not_dvd
        (fun hdvd ↦ hqp ((Nat.prime_dvd_prime_iff_eq hp hq).mp hdvd).symm), add_zero]
  let P_syl : Sylow p G := Sylow.ofCard P (by rw [hcardP, hfactG, pow_one])
  obtain ⟨N, _, hN_pi, hN_compl⟩ :=
    (Group.isPNilpotent_iff_exists_normal_isComplement'_sylow hp).mp hpnil
  have hdisj_NP : Disjoint N P := IsPiGroup.disjoint_of_disjoint disjoint_compl_left hN_pi
    (isPiGroup_singleton_iff_isPGroup.mpr (IsPGroup.of_card (n := 1) (by simpa using hcardP)))
  have hN_le_P : N ≤ P := by
    rw [← hcent]; intro x hx a ha
    exact (Subgroup.commute_of_normal_of_disjoint N P inferInstance inferInstance
      hdisj_NP x a hx ha).symm.eq
  have hN_bot : N = ⊥ := eq_bot_iff.mpr fun x hx ↦
    Subgroup.mem_bot.mpr (Subgroup.disjoint_def.mp hdisj_NP hx (hN_le_P hx))
  have hmul := (hN_compl P_syl).card_mul_card
  rw [hN_bot, Subgroup.card_bot, one_mul, Sylow.coe_ofCard, hcardP, hcardG, ← mul_one p] at hmul
  exact hq.ne_one (Nat.eq_of_mul_eq_mul_left hp.pos (by simpa using hmul.symm))

private lemma exists_subgroup_prime_card_of_isCyclic {H : Type u} [Group H] [Finite H]
    [IsCyclic H] {q : ℕ} (hq_dvd : q ∣ Nat.card H) : ∃ Q : Subgroup H, Nat.card Q = q := by
  obtain ⟨h, hh⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp ‹IsCyclic H›
  obtain ⟨k, hk⟩ := hq_dvd
  have hH_pos : 0 < Nat.card H := Nat.card_pos
  have hk_pos : 0 < k := Nat.pos_of_ne_zero fun hk0 ↦ by rw [hk0, mul_zero] at hk; omega
  refine ⟨Subgroup.zpowers (h ^ k), ?_⟩
  rw [Nat.card_zpowers, orderOf_pow, hh, hk, Nat.gcd_eq_right (dvd_mul_left k q),
    Nat.mul_div_cancel _ hk_pos]

/-- **Main $p$-nilpotency theorem for $l$**: if $p > 2$ is an odd prime dividing $|G|$ and
$l(G) \ge l(D_{2 p})$, then either $G \cong D_{2 p}$, or $l(G) > l(D_{2 p})$ and
$G = O_p(G) \times O_{p'}(G)$ with $O_p(G)$ cyclic. -/
theorem theoremB_main {G : Type u} [Group G] [Finite G] {p : ℕ}
    (hp : p.Prime) (hp2 : 2 < p) (hp_dvd : p ∣ Nat.card G)
    (hle : elementOrderProdRatio (DihedralGroup p) ≤ elementOrderProdRatio G) :
    Nonempty (G ≃* DihedralGroup p) ∨
      (elementOrderProdRatio (DihedralGroup p) < elementOrderProdRatio G ∧
        (Subgroup.pCore p G).IsComplement' (Subgroup.piCore ({p}ᶜ : Set ℕ) G) ∧
        Set.univ = (Subgroup.pCore p G : Set G) * (Subgroup.piCore ({p}ᶜ : Set ℕ) G : Set G) ∧
        Nonempty (G ≃* ↥(Subgroup.pCore p G) × ↥(Subgroup.piCore ({p}ᶜ : Set ℕ) G)) ∧
        IsCyclic (Subgroup.pCore p G)) := by
  have : Fact p.Prime := ⟨hp⟩
  have hcore : Nonempty (G ≃* DihedralGroup p) ∨
      (elementOrderProdRatio (DihedralGroup p) < elementOrderProdRatio G ∧
        Group.IsPNilpotent p G) := by
    suffices hs : ∀ (n : ℕ) (K : Type u) [Group K] [Finite K], Nat.card K = n →
        p ∣ Nat.card K →
        elementOrderProdRatio (DihedralGroup p) ≤ elementOrderProdRatio K →
        Nonempty (K ≃* DihedralGroup p) ∨
          (elementOrderProdRatio (DihedralGroup p) < elementOrderProdRatio K ∧
            Group.IsPNilpotent p K) from hs (Nat.card G) G rfl hp_dvd hle
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro K _ _ hn hpdvd hleK
      by_contra hnot
      have hnot_iso : ¬ Nonempty (K ≃* DihedralGroup p) := fun h ↦ hnot (Or.inl h)
      have hnot_pnil : ¬ Group.IsPNilpotent p K := fun hpnil ↦ hnot (Or.inr
        ⟨lt_of_le_of_ne hleK (ne_prodRatio_dihedral_of_isPNilpotent hp hp2 hpdvd hpnil).symm,
          hpnil⟩)
      have : Nontrivial K := Finite.one_lt_card_iff_nontrivial.mp
        (lt_of_lt_of_le hp.one_lt (Nat.le_of_dvd Nat.card_pos hpdvd))
      obtain ⟨P, hP_norm, hP_cyc, _⟩ := lemma_2_6_cyclic_sylow_prod hp
        ((lemma_3_3_inv_lt_dihedral_prod hp (by omega)).trans_le hleK)
      have hquot_pnil : ∀ (N : Subgroup K) [N.Normal], N ≠ ⊥ → N < ⊤ →
          Group.IsPNilpotent p (K ⧸ N) := fun N _ hne hlt_top ↦ by
        by_cases hpdvdQ : p ∣ Nat.card (K ⧸ N)
        · have hcard_lt : Nat.card (K ⧸ N) < n := by
            rw [← hn, Subgroup.card_eq_card_quotient_mul_card_subgroup N]
            exact lt_mul_of_one_lt_right Nat.card_pos ((Subgroup.one_lt_card_iff_ne_bot N).mpr hne)
          have hQ_gt : elementOrderProdRatio (DihedralGroup p) <
              elementOrderProdRatio (K ⧸ N) :=
            hleK.trans_lt (lemma_2_2_strict_quotient_prod hne hlt_top)
          rcases ih (Nat.card (K ⧸ N)) hcard_lt (K ⧸ N) rfl hpdvdQ hQ_gt.le with
            ⟨⟨e⟩⟩ | ⟨-, hQ_pnil⟩
          · exact absurd (elementOrderProdRatio_congr e) hQ_gt.ne'
          · exact hQ_pnil
        · exact (isPiGroup_iff_prime_dvd_card.mpr fun q _ hdvd hqp ↦
            hpdvdQ (by rwa [← Set.mem_singleton_iff.mp hqp])).isPNilpotent
      have hpi_bot : Subgroup.piCore ({p}ᶜ : Set ℕ) K = ⊥ := by
        by_contra hne
        have hlt_top : Subgroup.piCore ({p}ᶜ : Set ℕ) K < ⊤ := lt_top_iff_ne_top.mpr fun htop ↦
          (isPiGroup_iff_prime_dvd_card.mp ((Subgroup.isPiGroup_piCore ({p}ᶜ : Set ℕ) K).of_equiv
            ((MulEquiv.subgroupCongr htop).trans Subgroup.topEquiv))) p hp hpdvd rfl
        exact hnot_pnil (lemma_3_1_pNilpotent_of_quotient_piCore (hquot_pnil _ hne hlt_top))
      have hΦ_bot : frattini K = ⊥ := by
        by_contra hne
        obtain ⟨M, hM, _⟩ :=
          (IsCoatomic.eq_top_or_exists_le_coatom (⊥ : Subgroup K)).resolve_left bot_ne_top
        exact hnot_pnil (lemma_3_1_pNilpotent_of_quotient_frattini hp
          (hquot_pnil _ hne ((frattini_le_coatom hM).trans_lt hM.lt_top)))
      have : Nontrivial P := Finite.one_lt_card_iff_nontrivial.mp (by
        rw [P.card_eq_multiplicity]
        have := hp.factorization_pos_of_dvd Nat.card_pos.ne' hpdvd
        exact lt_of_lt_of_le hp.one_lt (Nat.le_self_pow (by omega) p))
      have hΦP_bot : frattini (P : Subgroup K) = ⊥ := by
        have hleΦ := lemma_3_2_frattini_normal_le (P : Subgroup K); rw [hΦ_bot] at hleΦ
        exact eq_bot_iff.mpr fun x hx ↦ Subgroup.mem_bot.mpr (Subtype.ext
          (Subgroup.mem_bot.mp (hleΦ (Subgroup.mem_map_of_mem (P : Subgroup K).subtype hx))))
      have hcardP : Nat.card P = p := by
        have heq := P.isPGroup.isCyclic_iff_natCard_quotient_frattini_eq_prime.mp hP_cyc
        rw [hΦP_bot] at heq; rwa [Nat.card_congr QuotientGroup.quotientBot.toEquiv] at heq
      have hcent : Subgroup.centralizer ((P : Subgroup K) : Set K) = P := by
        let C : Subgroup K := Subgroup.centralizer ((P : Subgroup K) : Set K)
        have hPC : (P : Subgroup K) ≤ C := fun a ha b hb ↦ by
          let _ : CommGroup P := hP_cyc.commGroup
          exact congrArg Subtype.val (mul_comm (⟨b, hb⟩ : P) ⟨a, ha⟩)
        let P_C : Subgroup C := (P : Subgroup K).subgroupOf C
        have : P_C.Normal := Subgroup.normal_subgroupOf
        have hcard_PC : Nat.card P_C = p := by
          rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hPC).toEquiv, hcardP]
        obtain ⟨H_C, hcompl_C⟩ := Subgroup.exists_right_complement'_of_coprime (by
          rw [hcard_PC]; exact hp.coprime_iff_not_dvd.mpr fun hdvd ↦
            P.not_dvd_index (hdvd.trans (Subgroup.relIndex_dvd_index_of_le hPC)))
        have hHC_norm : H_C.Normal := by
          rw [← Subgroup.normalizer_eq_top_iff, eq_top_iff, ← hcompl_C.sup_eq_top]
          refine sup_le (fun a ha ↦ Subgroup.mem_normalizer_iff.mpr fun y ↦ ?_)
            Subgroup.le_normalizer
          have hcomm : a * y = y * a := Subtype.ext (y.2 (a : K) ha)
          simp [hcomm]
        have hHC_pi : IsPiGroup ({p}ᶜ : Set ℕ) H_C :=
          isPiGroup_iff_prime_dvd_card.mpr fun q _ hd hqp ↦ by
            have hidx : Nat.card H_C = P_C.index := Nat.eq_of_mul_eq_mul_left Nat.card_pos
              (hcompl_C.card_mul_card.trans P_C.card_mul_index.symm)
            rw [hidx, Set.mem_singleton_iff.mp hqp] at hd
            exact P.not_dvd_index (hd.trans (Subgroup.relIndex_dvd_index_of_le hPC))
        have hC_norm : C.Normal := ⟨fun c hc g a ha ↦ by
          have hconj := hc (g⁻¹ * a * g) (hP_norm.conj_mem' a ha g)
          calc a * (g * c * g⁻¹) = g * ((g⁻¹ * a * g) * c) * g⁻¹ := by group
            _ = g * (c * (g⁻¹ * a * g)) * g⁻¹ := by rw [hconj]
            _ = (g * c * g⁻¹) * a := by group⟩
        have hHC_map := (Subgroup.map_mono (Subgroup.le_piCore_of_isPiGroup hHC_pi)).trans
          (lemma_3_2_piCore_normal_le C (p := p))
        rw [hpi_bot] at hHC_map
        have hHC_bot : H_C = ⊥ := eq_bot_iff.mpr fun x hx ↦ Subgroup.mem_bot.mpr
          (Subtype.ext (Subgroup.mem_bot.mp (hHC_map (Subgroup.mem_map_of_mem C.subtype hx))))
        have hcard_eq : Nat.card C = Nat.card P := by
          have h1 := hcompl_C.card_mul_card
          rw [hHC_bot, Subgroup.card_bot, mul_one,
            Nat.card_congr (Subgroup.subgroupOfEquivOfLe hPC).toEquiv] at h1
          exact h1.symm
        exact (Subgroup.eq_of_le_of_card_ge hPC hcard_eq.le).symm
      obtain ⟨H, hcompl⟩ := Subgroup.exists_right_complement'_of_coprime (by
        rw [hcardP]; exact hp.coprime_iff_not_dvd.mpr P.not_dvd_index)
      have hcop_H : p.Coprime (Nat.card H) := by
        have hidx : Nat.card H = (P : Subgroup K).index := Nat.eq_of_mul_eq_mul_left Nat.card_pos
          (hcompl.card_mul_card.trans (P : Subgroup K).card_mul_index.symm)
        rw [hidx]; exact hp.coprime_iff_not_dvd.mpr P.not_dvd_index
      let φ : H →* MulAut P := (P : Subgroup K).normalizerMonoidHom.comp
        (Subgroup.inclusion Subgroup.le_normalizer_of_normal)
      have hφ_inj : Function.Injective φ := by
        rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]; intro y hy
        have hker : (⟨y.1, Subgroup.le_normalizer_of_normal y.2⟩ :
            Subgroup.normalizer (P : Subgroup K)) ∈
            (P : Subgroup K).normalizerMonoidHom.ker := hy
        rw [(P : Subgroup K).normalizerMonoidHom_ker, Subgroup.mem_subgroupOf, hcent] at hker
        exact Subgroup.mem_bot.mpr (Subtype.ext (Subgroup.disjoint_def.mp hcompl.disjoint hker y.2))
      have : IsCyclic (MulAut P) := isCyclic_mulAut_of_prime_card hp hcardP
      have hH_cyc : IsCyclic H := isCyclic_of_injective φ hφ_inj
      have hH_ne_bot : H ≠ ⊥ := fun hbot ↦ hnot_pnil (P.isPGroup.of_equiv ((MulEquiv.subgroupCongr
        (show (P : Subgroup K) = ⊤ by rw [← hcompl.sup_eq_top, hbot, sup_bot_eq])).trans
        Subgroup.topEquiv)).isPNilpotent
      have hH_gt1 : 1 < Nat.card H := (Subgroup.one_lt_card_iff_ne_bot H).mpr hH_ne_bot
      set q : ℕ := (Nat.card H).minFac
      have hq : q.Prime := Nat.minFac_prime hH_gt1.ne'
      have hq_dvd_H : q ∣ Nat.card H := Nat.minFac_dvd (Nat.card H)
      obtain ⟨Q₀, hQ₀_card⟩ := exists_subgroup_prime_card_of_isCyclic hq_dvd_H
      let Q : Subgroup K := Q₀.map H.subtype
      have hQH : Q ≤ H := Subgroup.map_subtype_le Q₀
      have hQ_card : Nat.card Q = q :=
        (Nat.card_congr (Q₀.equivMapOfInjective H.subtype H.subtype_injective).symm.toEquiv).trans
          hQ₀_card
      let G₁ : Subgroup K := (P : Subgroup K) ⊔ Q
      let P₁ : Subgroup G₁ := (P : Subgroup K).subgroupOf G₁
      let Q₁ : Subgroup G₁ := Q.subgroupOf G₁
      have hP₁_norm : P₁.Normal := Subgroup.normal_subgroupOf
      have heP₁ : P₁ ≃* P := Subgroup.subgroupOfEquivOfLe le_sup_left
      have heQ₁ : Q₁ ≃* Q := Subgroup.subgroupOfEquivOfLe le_sup_right
      have hP₁_card : Nat.card P₁ = p := (Nat.card_congr heP₁.toEquiv).trans hcardP
      have hQ₁_card : Nat.card Q₁ = q := (Nat.card_congr heQ₁.toEquiv).trans hQ_card
      have hdisj₁ : Disjoint P₁ Q₁ := Subgroup.disjoint_def.mpr fun {x} hxP hxQ ↦
        Subtype.ext (Subgroup.disjoint_def.mp (hcompl.disjoint.mono_right hQH) hxP hxQ)
      have hsup₁ : P₁ ⊔ Q₁ = ⊤ := eq_top_iff.mpr fun ⟨_, hx⟩ _ ↦ by
        rwa [← Subgroup.subgroupOf_sup (le_sup_left : (P : Subgroup K) ≤ G₁)
          (le_sup_right : Q ≤ G₁)]
      have hcompl₁ : P₁.IsComplement' Q₁ :=
        Subgroup.isComplement'_of_disjoint_and_mul_eq_univ hdisj₁
          (by rw [← Subgroup.normal_mul, hsup₁, Subgroup.coe_top])
      have hG₁_card : Nat.card G₁ = p * q := by rw [← hcompl₁.card_mul_card, hP₁_card, hQ₁_card]
      have hqp : q ≠ p := fun heq ↦ (hp.coprime_iff_not_dvd.mp hcop_H) (heq ▸ hq_dvd_H)
      have hfactG₁ : (Nat.card G₁).factorization p = 1 := by
        rw [hG₁_card, Nat.factorization_mul hp.ne_zero hq.ne_zero, Finsupp.add_apply,
          hp.factorization_self, Nat.factorization_eq_zero_of_not_dvd
            (fun hdvd ↦ hqp ((Nat.prime_dvd_prime_iff_eq hp hq).mp hdvd).symm), add_zero]
      let P₁_syl : Sylow p G₁ := Sylow.ofCard P₁ (by rw [hP₁_card, hfactG₁, pow_one])
      have : (P₁_syl : Subgroup G₁).Normal := by rw [Sylow.coe_ofCard]; exact hP₁_norm
      have hcent₁ : Subgroup.centralizer ((P₁_syl : Subgroup G₁) : Set G₁) = P₁_syl := by
        rw [Sylow.coe_ofCard]
        refine le_antisymm (fun x hx ↦ ?_) (fun x hx y hy ↦ ?_)
        · have hxK : (x : K) ∈ Subgroup.centralizer ((P : Subgroup K) : Set K) := fun a ha ↦
            congrArg Subtype.val (hx ⟨a, Subgroup.mem_sup_left ha⟩ ha)
          rwa [hcent] at hxK
        · let _ : CommGroup P₁ := (isCyclic_of_prime_card hP₁_card).commGroup
          exact congrArg Subtype.val (mul_comm (⟨y, hy⟩ : P₁) ⟨x, hx⟩)
      have hnot_pnil₁ : ¬ Group.IsPNilpotent p G₁ :=
        not_isPNilpotent_of_normal_selfCentralizing_prime_complement hp hq
          hP₁_card hQ₁_card hcent₁ hcompl₁
      have hlK := lemma_2_8_semidirect_formula hp P hcardP hcent hcompl
      have hlG₁ := lemma_2_8_semidirect_formula hp P₁_syl hP₁_card hcent₁
        (by rw [Sylow.coe_ofCard]; exact hcompl₁)
      have hQH_eq : Q = H := by
        by_contra hne_QH
        let Q_H : Subgroup H := Q.subgroupOf H
        have heQH : Q_H ≃* Q := Subgroup.subgroupOfEquivOfLe hQH
        have hQH_lt_top : Q_H < ⊤ := lt_top_iff_ne_top.mpr fun htop ↦ hne_QH <|
          Subgroup.eq_of_le_of_card_ge hQH
            (by rw [← Nat.card_congr heQH.toEquiv, htop, Subgroup.card_top])
        have hcardQ_lt : Nat.card Q < Nat.card H := by
          rw [← Nat.card_congr heQH.toEquiv, ← Subgroup.card_top (G := H)]
          exact Subgroup.card_lt_of_lt hQH_lt_top
        have hcardG₁_lt : Nat.card G₁ < n := by
          rw [hG₁_card, ← hQ_card, ← hn, ← hcompl.card_mul_card, hcardP]
          exact Nat.mul_lt_mul_of_pos_left hcardQ_lt hp.pos
        have hlQ_gt : elementOrderProdRatio H < elementOrderProdRatio Q₁ := by
          rw [elementOrderProdRatio_congr heQ₁, ← elementOrderProdRatio_congr heQH]
          exact lemma_2_3_part1_prod hQH_lt_top
        have hθ_lt : elementOrderTheta p (Nat.card H) <
            elementOrderTheta p (Nat.card Q₁) :=
          theta_strictAnti hp (Set.mem_Ioi.mpr (by exact_mod_cast Nat.card_pos (α := Q₁)))
            (Set.mem_Ioi.mpr (by exact_mod_cast Nat.card_pos (α := H)))
            (by exact_mod_cast hQ₁_card.symm ▸ hQ_card ▸ hcardQ_lt)
        have hG₁_gt_D : elementOrderProdRatio (DihedralGroup p) <
            elementOrderProdRatio G₁ := by
          refine hleK.trans_lt ?_
          rw [hlK, hlG₁]
          exact mul_lt_mul'' hθ_lt hlQ_gt (elementOrderTheta_pos hp.pos _).le
            (elementOrderProdRatio_pos H).le
        rcases ih (Nat.card G₁) hcardG₁_lt G₁ rfl (by rw [hG₁_card]; exact dvd_mul_right p q)
          hG₁_gt_D.le with ⟨⟨e⟩⟩ | ⟨-, hG₁_pnil⟩
        · exact absurd (elementOrderProdRatio_congr e) hG₁_gt_D.ne'
        · exact hnot_pnil₁ hG₁_pnil
      rcases lemma_2_8_semidirect_prime_complement hp hp2 P hcardP hcent hcompl hq
        (hQH_eq ▸ hQ_card) with ⟨-, hK_iso⟩ | ⟨-, -, hK_lt⟩
      · exact hnot_iso hK_iso
      · exact hK_lt.not_ge hleK
  rcases hcore with h_iso | ⟨hgt, hpnil⟩
  · exact Or.inl h_iso
  · refine Or.inr ⟨hgt, ?_⟩
    obtain ⟨P, hP_norm, hP_cyc, _⟩ := lemma_2_6_cyclic_sylow_prod hp
      ((lemma_3_3_inv_lt_dihedral_prod hp (by omega)).trans hgt)
    have : (P : Subgroup G).Normal := hP_norm
    have hpCore_eq : Subgroup.pCore p G = (P : Subgroup G) := by
      rw [Subgroup.pCore_eq_normalCore_sylow P]
      exact le_antisymm (P : Subgroup G).normalCore_le
        ((Subgroup.normal_le_normalCore (H := (P : Subgroup G))).mpr le_rfl)
    obtain ⟨N, _, hN_pi, hN_compl⟩ :=
      (Group.isPNilpotent_iff_exists_normal_isComplement'_sylow hp).mp hpnil
    have hN_eq : N = Subgroup.piCore ({p}ᶜ : Set ℕ) G :=
      (Group.eq_piCore_of_normal_of_isComplement'_sylow hp hN_pi (hN_compl P)).1
    have hcompl : (Subgroup.pCore p G).IsComplement' (Subgroup.piCore ({p}ᶜ : Set ℕ) G) := by
      rw [hpCore_eq, ← hN_eq]; exact (hN_compl P).symm
    have huniv : Set.univ =
        (Subgroup.pCore p G : Set G) * (Subgroup.piCore ({p}ᶜ : Set ℕ) G : Set G) := by
      refine (Set.eq_univ_iff_forall.mpr fun g ↦ ?_).symm
      obtain ⟨⟨a, b⟩, hab⟩ := hcompl.2 g; exact ⟨(a : G), a.2, (b : G), b.2, hab⟩
    exact ⟨hcompl, huniv, ⟨(Subgroup.mulEquivProdOfNormalIsComplement hcompl).symm⟩,
      by rwa [hpCore_eq]⟩

/-- Direct $p$-nilpotency consequence: if $p > 2$ is an odd prime dividing $|G|$ and
$l(D_{2 p}) < l(G)$, then $G$ is $p$-nilpotent. -/
theorem theoremB_pNilpotent {G : Type u} [Group G] [Finite G] {p : ℕ}
    (hp : p.Prime) (hp2 : 2 < p) (hp_dvd : p ∣ Nat.card G)
    (hgt : elementOrderProdRatio (DihedralGroup p) < elementOrderProdRatio G) :
    Group.IsPNilpotent p G := by
  have : Fact p.Prime := ⟨hp⟩
  rcases theoremB_main hp hp2 hp_dvd hgt.le with ⟨⟨e⟩⟩ | ⟨-, hcompl, -, -, -⟩
  · exact absurd (elementOrderProdRatio_congr e) hgt.ne'
  · rw [Group.isPNilpotent_iff_isPGroup_quotient_piCore]
    exact (Subgroup.isPGroup_pCore p G).of_equiv hcompl.QuotientMulEquiv.symm

end TheoremAB

end

end Papers.arxiv_2212_13770
