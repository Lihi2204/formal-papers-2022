module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valentina Grazian, Carmine Monetta,
   Marialaura Noce, "On the structure of finite groups determined by the arithmetic and
   geometric means of element orders", arXiv:2212.13770, https://arxiv.org/abs/2212.13770, DOI:
   https://doi.org/10.1080/00927872.2024.2305283. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.OrderOfElement.ElementOrderMean.Basic
public import PaperLib.GroupTheory.OrderOfElement.ElementOrderMean.SemidirectProd
public import PaperLib.GroupTheory.Finite.UpperPSeries
public import Mathlib.GroupTheory.Frattini

import PaperLib.GroupTheory.Finite.Gaschutz.FrattiniSplitting
import Mathlib.Tactic.Positivity

/-!
# Preliminary Properties and Auxiliary $p$-Nilpotency Lemmas

Formalization under standard Lean axioms of the preliminary properties of $\psi''(G)$ and $l(G)$
in Section 2 and the auxiliary $p$-nilpotency, core-containment, and dihedral lower-bound lemmas in
Section 3 of Valentina Grazian, Carmine Monetta, and Marialaura Noce, *On the structure of finite
groups determined by the arithmetic and geometric means of element orders*, *Comm. Algebra* **52**
(2024), 2461–2468 (`arXiv:2212.13770`).

## Main declarations & source correspondence (`main.tex`)

* Section 2 (`lem:limit`, `lem:strict.quotient`, `prop`, `cyclic.group`, `cyclic.few.divisors`,
  `cyclic.sylow`, Notation, `lem:semidirect`): `lemma_2_1_bounds`,
  `lemma_2_2_strict_quotient_{sum,prod}`, `lemma_2_3_part{1,2,3}_{sum,prod}`,
  `lemma_2_4_cyclic_prime_pow`, `lemma_2_4_cyclic_prime_pow_odd_dihedral`,
  `lemma_2_5_cyclic_few_divisors`, `lemma_2_6_cyclic_sylow_{sum,prod}`, `theta_eq`,
  `theta_strictAnti`, `lemma_2_7_semidirect_formula`, `lemma_2_7_semidirect_prime_complement`.
* Section 3 lemmas (`quotients`, `lem:Op-Frat`, `p.smaller`):
  `lemma_3_1_pNilpotent_of_quotient_{frattini,piCore}`,
  `lemma_3_2_{piCore,frattini}_normal_le`, `lemma_3_3_inv_lt_dihedral_{prod,sum}`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2212_13770

public section

open PaperLib.GroupTheory.OrderOfElement

/-! ### Section 2: General Properties of $\psi''(G)$ and $l(G)$ -/

section Section2

/-- For every nontrivial finite group $G$, $0 < l(G) \le \psi''(G) < 1$. -/
theorem lemma_2_1_bounds {G : Type*} [Group G] [Finite G] [Nontrivial G] :
    0 < elementOrderProdRatio G ∧
      elementOrderProdRatio G ≤ (elementOrderSumRatio G : ℝ) ∧
      elementOrderSumRatio G < 1 :=
  ⟨elementOrderProdRatio_pos G, elementOrderProdRatio_le_elementOrderSumRatio G,
    elementOrderSumRatio_lt_one G⟩

private lemma orderOf_le_card_mul_orderOf_quotient {G : Type*} [Group G] [Finite G]
    {N : Subgroup G} [N.Normal] (x : G) :
    orderOf x ≤ Nat.card N * orderOf (QuotientGroup.mk' N x) := by
  have hmem : x ^ orderOf (QuotientGroup.mk' N x) ∈ N := by
    rw [← QuotientGroup.eq_one_iff]
    change QuotientGroup.mk' N (x ^ orderOf (QuotientGroup.mk' N x)) = 1
    rw [map_pow, pow_orderOf_eq_one]
  have hpow : x ^ (Nat.card N * orderOf (QuotientGroup.mk' N x)) = 1 := by
    rw [mul_comm, pow_mul]
    have hv := congrArg Subtype.val
      (pow_card_eq_one' : (⟨x ^ orderOf (QuotientGroup.mk' N x), hmem⟩ : N) ^ Nat.card N = 1)
    rwa [Subgroup.coe_pow, Subgroup.coe_one] at hv
  exact Nat.le_of_dvd (mul_pos Nat.card_pos (orderOf_pos _)) (orderOf_dvd_of_pow_eq_one hpow)

private lemma card_fiber_quotientMk' {G : Type*} [Group G] [Fintype G]
    (N : Subgroup G) [N.Normal] [DecidableEq (G ⧸ N)] (q : G ⧸ N) :
    (Finset.univ.filter (fun x : G ↦ QuotientGroup.mk' N x = q)).card = Nat.card N := by
  classical
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N q
  let _ := Fintype.ofFinite N
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
  refine Finset.card_bij (fun x hx ↦ ⟨g⁻¹ * x, ?_⟩) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ mul_left_cancel (congrArg Subtype.val h)) fun a _ ↦ ?_
  · have hq : QuotientGroup.mk' N x = QuotientGroup.mk' N g := (Finset.mem_filter.mp hx).2
    rw [← QuotientGroup.eq_one_iff]; change QuotientGroup.mk' N (g⁻¹ * x) = 1
    rw [map_mul, map_inv, hq, inv_mul_cancel]
  · refine ⟨g * (a : G), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Subtype.ext (by group)⟩
    have ha1 : QuotientGroup.mk' N (a : G) = 1 := (QuotientGroup.eq_one_iff (a : G)).mpr a.2
    rw [map_mul, ha1, mul_one]

/-- Strict quotient monotonicity for $\psi''$: if $N \trianglelefteq G$ is a nontrivial proper
normal subgroup of a finite group $G$, then $\psi''(G) < \psi''(G / N)$. -/
theorem lemma_2_2_strict_quotient_sum {G : Type*} [Group G] [Finite G]
    {N : Subgroup G} [N.Normal] (hne_bot : N ≠ ⊥) (hlt_top : N < ⊤) :
    elementOrderSumRatio G < elementOrderSumRatio (G ⧸ N) := by
  classical
  let _ := Fintype.ofFinite G; let _ := Fintype.ofFinite (G ⧸ N)
  have hQ_nt : Nontrivial (G ⧸ N) := QuotientGroup.nontrivial_iff.mpr hlt_top.ne
  have hN_gt1 : 1 < Nat.card N := (Subgroup.one_lt_card_iff_ne_bot N).mpr hne_bot
  have h1_lt : orderOf (1 : G) < Nat.card N * orderOf (QuotientGroup.mk' N (1 : G)) := by
    simpa [orderOf_one] using hN_gt1
  have hsum_lt : Monoid.elementOrderSum G <
      (Nat.card N) ^ 2 * Monoid.elementOrderSum (G ⧸ N) := by
    rw [Monoid.elementOrderSum_eq_sum, Monoid.elementOrderSum_eq_sum]
    calc ∑ x : G, orderOf x
        < ∑ x : G, Nat.card N * orderOf (QuotientGroup.mk' N x) :=
          Finset.sum_lt_sum (fun x _ ↦ orderOf_le_card_mul_orderOf_quotient x)
            ⟨1, Finset.mem_univ 1, h1_lt⟩
      _ = ∑ q : G ⧸ N, ∑ x ∈ Finset.univ.filter (fun x : G ↦ QuotientGroup.mk' N x = q),
            Nat.card N * orderOf (QuotientGroup.mk' N x) :=
          (Finset.sum_fiberwise_of_maps_to (g := QuotientGroup.mk' N)
            (fun _ _ ↦ Finset.mem_univ _) _).symm
      _ = ∑ q : G ⧸ N, Nat.card N * (Nat.card N * orderOf q) := Finset.sum_congr rfl fun q _ ↦ by
          rw [Finset.sum_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2],
            Finset.sum_const, card_fiber_quotientMk' N q, smul_eq_mul]
      _ = (Nat.card N) ^ 2 * ∑ q : G ⧸ N, orderOf q := by
          simp_rw [← mul_assoc, ← sq]; rw [Finset.mul_sum]
  have hcard : Nat.card G = Nat.card N * Nat.card (G ⧸ N) := by
    rw [← Subgroup.index_eq_card, Subgroup.card_mul_index]
  have hN_pos : (0 : ℚ) < Nat.card N := Nat.cast_pos.mpr (lt_trans Nat.zero_lt_one hN_gt1)
  have hQ_pos : (0 : ℚ) < Nat.card (G ⧸ N) :=
    Nat.cast_pos.mpr (lt_trans Nat.zero_lt_one Finite.one_lt_card)
  rw [elementOrderSumRatio_def, elementOrderSumRatio_def, hcard]; push_cast
  rw [mul_pow, div_lt_div_iff₀ (mul_pos (pow_pos hN_pos 2) (pow_pos hQ_pos 2)) (pow_pos hQ_pos 2)]
  have hsumQ : (Monoid.elementOrderSum G : ℚ) <
      (Nat.card N : ℚ) ^ 2 * (Monoid.elementOrderSum (G ⧸ N) : ℚ) := by exact_mod_cast hsum_lt
  nlinarith [pow_pos hQ_pos 2]

/-- Strict quotient monotonicity for $l$: if $N \trianglelefteq G$ is a nontrivial proper
normal subgroup of a finite group $G$, then $l(G) < l(G / N)$. -/
theorem lemma_2_2_strict_quotient_prod {G : Type*} [Group G] [Finite G]
    {N : Subgroup G} [N.Normal] (hne_bot : N ≠ ⊥) (hlt_top : N < ⊤) :
    elementOrderProdRatio G < elementOrderProdRatio (G ⧸ N) := by
  classical
  let _ := Fintype.ofFinite G; let _ := Fintype.ofFinite (G ⧸ N)
  have hQ_nt : Nontrivial (G ⧸ N) := QuotientGroup.nontrivial_iff.mpr hlt_top.ne
  have hN_gt1 : 1 < Nat.card N := (Subgroup.one_lt_card_iff_ne_bot N).mpr hne_bot
  have h1_lt : orderOf (1 : G) < Nat.card N * orderOf (QuotientGroup.mk' N (1 : G)) := by
    simpa [orderOf_one] using hN_gt1
  have hprod_lt : elementOrderProd G <
      (Nat.card N) ^ Nat.card G * (elementOrderProd (G ⧸ N)) ^ Nat.card N := by
    rw [elementOrderProd_eq_prod, elementOrderProd_eq_prod]
    calc ∏ x : G, orderOf x
        < ∏ x : G, (Nat.card N * orderOf (QuotientGroup.mk' N x)) := by
          rw [← Finset.mul_prod_erase Finset.univ (fun x : G ↦ orderOf x) (Finset.mem_univ (1 : G)),
            ← Finset.mul_prod_erase Finset.univ
              (fun x : G ↦ Nat.card N * orderOf (QuotientGroup.mk' N x))
              (Finset.mem_univ (1 : G))]
          exact lt_of_lt_of_le
            (Nat.mul_lt_mul_of_pos_right h1_lt (Finset.prod_pos fun x _ ↦ orderOf_pos x))
            (Nat.mul_le_mul_left _ (Finset.prod_le_prod fun x _ ↦
              orderOf_le_card_mul_orderOf_quotient x))
      _ = (Nat.card N) ^ Nat.card G * ∏ x : G, orderOf (QuotientGroup.mk' N x) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
            ← Nat.card_eq_fintype_card]
      _ = (Nat.card N) ^ Nat.card G *
            ∏ q : G ⧸ N, ∏ x ∈ Finset.univ.filter (fun x : G ↦ QuotientGroup.mk' N x = q),
              orderOf (QuotientGroup.mk' N x) := by
          congr 1; exact (Finset.prod_fiberwise_of_maps_to (g := QuotientGroup.mk' N)
            (fun _ _ ↦ Finset.mem_univ _) _).symm
      _ = (Nat.card N) ^ Nat.card G * (∏ q : G ⧸ N, orderOf q) ^ Nat.card N := by
          congr 1; rw [Finset.prod_congr rfl fun q _ ↦ by
            rw [Finset.prod_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2],
              Finset.prod_const, card_fiber_quotientMk' N q], Finset.prod_pow]
  have hcard : Nat.card G = Nat.card N * Nat.card (G ⧸ N) := by
    rw [← Subgroup.index_eq_card, Subgroup.card_mul_index]
  have hG_pos : (0 : ℝ) < Nat.card G := Nat.cast_pos.mpr Nat.card_pos
  have hN_pos : (0 : ℝ) < Nat.card N := Nat.cast_pos.mpr (lt_trans Nat.zero_lt_one hN_gt1)
  have hQ_pos : (0 : ℝ) < Nat.card (G ⧸ N) :=
    Nat.cast_pos.mpr (lt_trans Nat.zero_lt_one Finite.one_lt_card)
  have hρQ_nn : (0 : ℝ) ≤ elementOrderProd (G ⧸ N) := Nat.cast_nonneg _
  have hltR : (elementOrderProd G : ℝ) <
      (Nat.card N : ℝ) ^ Nat.card G * (elementOrderProd (G ⧸ N) : ℝ) ^ Nat.card N := by
    exact_mod_cast hprod_lt
  have hrpow : (elementOrderProd G : ℝ) ^ (Nat.card G : ℝ)⁻¹ <
      (Nat.card N : ℝ) * (elementOrderProd (G ⧸ N) : ℝ) ^ (Nat.card (G ⧸ N) : ℝ)⁻¹ := by
    refine (Real.rpow_lt_rpow (Nat.cast_nonneg _) hltR (inv_pos.mpr hG_pos)).trans_eq ?_
    rw [Real.mul_rpow (pow_nonneg hN_pos.le _) (pow_nonneg hρQ_nn _),
      ← Real.rpow_natCast (Nat.card N : ℝ), ← Real.rpow_natCast (elementOrderProd _ : ℝ),
      ← Real.rpow_mul hN_pos.le, ← Real.rpow_mul hρQ_nn, mul_inv_cancel₀ hG_pos.ne',
      Real.rpow_one, show (Nat.card N : ℝ) * (Nat.card G : ℝ)⁻¹ = (Nat.card (G ⧸ N) : ℝ)⁻¹ by
        rw [hcard]; push_cast; field_simp]
  rw [elementOrderProdRatio_def, elementOrderProdRatio_def]
  exact (div_lt_div_of_pos_right hrpow hG_pos).trans_eq (by rw [hcard]; push_cast; field_simp)

/-- Strict proper-subgroup monotonicity for $\psi''$ on finite cyclic groups:
if $G$ is finite cyclic and $K < \top$, then $\psi''(G) < \psi''(K)$. -/
theorem lemma_2_3_part1_sum {G : Type*} [Group G] [Finite G] [IsCyclic G]
    {K : Subgroup G} (hK : K < ⊤) :
    elementOrderSumRatio G < elementOrderSumRatio K :=
  elementOrderSumRatio_lt_subgroup_of_isCyclic hK

/-- Strict proper-subgroup monotonicity for $l$ on finite cyclic groups:
if $G$ is finite cyclic and $K < \top$, then $l(G) < l(K)$. -/
theorem lemma_2_3_part1_prod {G : Type*} [Group G] [Finite G] [IsCyclic G]
    {K : Subgroup G} (hK : K < ⊤) :
    elementOrderProdRatio G < elementOrderProdRatio K :=
  elementOrderProdRatio_lt_subgroup_of_isCyclic hK

/-- Coprime direct-product multiplicativity for $\psi''$: if $\gcd(|G|, |H|) = 1$, then
$\psi''(G \times H) = \psi''(G) \cdot \psi''(H)$. -/
theorem lemma_2_3_part2_sum {G H : Type*} [Group G] [Group H] [Finite G] [Finite H]
    (hcop : (Nat.card G).Coprime (Nat.card H)) :
    elementOrderSumRatio (G × H) =
      elementOrderSumRatio G * elementOrderSumRatio H :=
  elementOrderSumRatio_prod_of_coprime hcop

/-- Coprime direct-product multiplicativity for $l$: if $\gcd(|G|, |H|) = 1$, then
$l(G \times H) = l(G) \cdot l(H)$. -/
theorem lemma_2_3_part2_prod {G H : Type*} [Group G] [Group H] [Finite G] [Finite H]
    (hcop : (Nat.card G).Coprime (Nat.card H)) :
    elementOrderProdRatio (G × H) =
      elementOrderProdRatio G * elementOrderProdRatio H :=
  elementOrderProdRatio_prod_of_coprime hcop

/-- Averaging principle for $\psi''$: if $0 < \alpha < \psi''(G)$ for a finite group $G$,
then there exists $x \in G$ with $[G : \langle x \rangle] < \alpha^{-1}$. -/
theorem lemma_2_3_part3_sum {G : Type*} [Group G] [Finite G] {α : ℝ}
    (hα : 0 < α) (h : α < (elementOrderSumRatio G : ℝ)) :
    ∃ x : G, ((Subgroup.zpowers x).index : ℝ) < α⁻¹ :=
  exists_index_zpowers_lt_inv_of_elementOrderSumRatio_gt hα h

/-- Averaging principle for $l$: if $0 < \alpha < l(G)$ for a finite group $G$,
then there exists $x \in G$ with $[G : \langle x \rangle] < \alpha^{-1}$. -/
theorem lemma_2_3_part3_prod {G : Type*} [Group G] [Finite G] {α : ℝ}
    (hα : 0 < α) (h : α < elementOrderProdRatio G) :
    ∃ x : G, ((Subgroup.zpowers x).index : ℝ) < α⁻¹ :=
  exists_index_zpowers_lt_inv_of_elementOrderProdRatio_gt hα h

/-- Exact formulas and universal prime-power bounds for $\psi''(P)$ and $l(P)$ when $P$ is a
nontrivial finite cyclic $p$-group of order $p^n$ ($n \ge 1$). -/
theorem lemma_2_4_cyclic_prime_pow {P : Type*} [Group P] {p n : ℕ} (hp : p.Prime)
    [IsCyclic P] (hn : 1 ≤ n) (hcard : Nat.card P = p ^ n) :
    elementOrderSumRatio P =
        ((p : ℚ) ^ (2 * n + 1) + 1) / ((p : ℚ) ^ (2 * n + 1) + (p : ℚ) ^ (2 * n)) ∧
      elementOrderProdRatio P =
        (p : ℝ) ^ (-(((p ^ n - 1 : ℕ) : ℝ) / ((p : ℝ) ^ n * ((p : ℝ) - 1)))) ∧
      (p : ℝ) ^ (-(1 : ℝ) / ((p : ℝ) - 1)) ≤ elementOrderProdRatio P ∧
      elementOrderProdRatio P ≤ (p : ℝ) ^ (-(1 : ℝ) / (p : ℝ)) := by
  have hb := elementOrderProdRatio_prime_pow_bounds hp hcard hn
  exact ⟨elementOrderSumRatio_of_card_prime_pow hp hcard,
    elementOrderProdRatio_of_card_prime_pow hp hcard, hb.1.1.le, hb.1.2⟩

/-- For an odd prime $p > 2$ and a nontrivial finite cyclic $p$-group $P$ of order $p^n$
($n \ge 1$), $l(D_{2 p}) < p^{-(p + 1) / (2 p)} < l(P)$. -/
theorem lemma_2_4_cyclic_prime_pow_odd_dihedral {P : Type*} [Group P] {p n : ℕ}
    (hp : p.Prime) (hp2 : 2 < p) [IsCyclic P] (hn : 1 ≤ n) (hcard : Nat.card P = p ^ n) :
    (p : ℝ) ^ (-(((p : ℝ) + 1) / (2 * (p : ℝ)))) < elementOrderProdRatio P ∧
      elementOrderProdRatio (DihedralGroup p) <
        (p : ℝ) ^ (-(((p : ℝ) + 1) / (2 * (p : ℝ)))) :=
  (elementOrderProdRatio_prime_pow_bounds hp hcard hn).2 hp2

private lemma rpow_pow_inv_of_eq {a b : ℝ} (ha : 0 ≤ a) (k m : ℕ)
    (hb : b * (k : ℝ) = -(m : ℝ)) : (a ^ b) ^ k = (a ^ m)⁻¹ := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul ha, hb, Real.rpow_neg ha, Real.rpow_natCast]

private lemma nat_lt_two_pow_sub_two : ∀ {n : ℕ}, 5 ≤ n → n < 2 ^ (n - 2)
  | 5, _ => by decide
  | k + 6, _ => by
    have ih := nat_lt_two_pow_sub_two (n := k + 5) (by omega)
    have hpow : 2 ^ (k + 4) = 2 * 2 ^ (k + 3) := by rw [pow_succ']
    change k + 6 < 2 ^ (k + 4); change k + 5 < 2 ^ (k + 3) at ih; omega

private lemma prime_pow_add_one_lt_two_pow_mul_pred {p : ℕ} (hp5 : 5 ≤ p) :
    p ^ (p + 1) < 2 ^ (p * (p - 1)) := by
  have h1 : p ^ (p + 1) < (2 ^ (p - 2)) ^ (p + 1) :=
    Nat.pow_lt_pow_left (nat_lt_two_pow_sub_two hp5) (by omega)
  rw [← pow_mul] at h1
  refine h1.trans_le (Nat.pow_le_pow_right (by decide) ?_)
  zify [(by omega : 1 ≤ p), (by omega : 2 ≤ p)]; nlinarith

/-- If $G$ is a finite cyclic group of odd order with smallest prime divisor $p > 2$ and at most
$(p + 1) / 2$ distinct prime factors dividing $|G|$, then $l(D_{2 p}) < l(G)$. -/
theorem lemma_2_5_cyclic_few_divisors {G : Type*} [Group G] [Finite G] [IsCyclic G]
    {p : ℕ} (hodd : Odd (Nat.card G)) (hp : p.Prime) (hp2 : 2 < p)
    (hp_dvd : p ∣ Nat.card G) (hp_min : ∀ q : ℕ, q.Prime → q ∣ Nat.card G → p ≤ q)
    (hcard_pf : (Nat.card G).primeFactors.card ≤ (p + 1) / 2) :
    elementOrderProdRatio (DihedralGroup p) < elementOrderProdRatio G := by
  classical
  let _ : CommGroup G := ‹IsCyclic G›.commGroup
  have : Group.IsNilpotent G := CommGroup.isNilpotent
  let P : (q : (Nat.card G).primeFactors) → Sylow q.1 G := fun q ↦ by
    have : Fact q.1.Prime := ⟨Nat.prime_of_mem_primeFactors q.2⟩; exact default
  have hp_mem : p ∈ (Nat.card G).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp, hp_dvd, Nat.card_pos.ne'⟩
  have hsylow_ge : ∀ q : (Nat.card G).primeFactors,
      (q.1 : ℝ) ^ (-1 / ((q.1 : ℝ) - 1)) ≤
        elementOrderProdRatio (P q : Subgroup G) := fun q ↦ by
    have hq : q.1.Prime := Nat.prime_of_mem_primeFactors q.2
    have : Fact q.1.Prime := ⟨hq⟩
    have ha : 1 ≤ (Nat.card G).factorization q.1 :=
      hq.factorization_pos_of_dvd Nat.card_pos.ne' (Nat.dvd_of_mem_primeFactors q.2)
    have : IsCyclic (P q : Subgroup G) :=
      isCyclic_of_injective (P q : Subgroup G).subtype (P q : Subgroup G).subtype_injective
    have hlo := (lemma_2_4_cyclic_prime_pow hq ha (P q).card_eq_multiplicity).2.2.1
    simpa [neg_div] using hlo
  have hfactor_ge : ∀ q : (Nat.card G).primeFactors,
      (p : ℝ) ^ (-1 / ((p : ℝ) - 1)) ≤ elementOrderProdRatio (P q : Subgroup G) := fun q ↦ by
    have hq : q.1.Prime := Nat.prime_of_mem_primeFactors q.2
    exact (strictMonoOn_rpow_neg_inv_sub_one.monotoneOn
      (Set.mem_Ioi.mpr (by exact_mod_cast hp.one_lt))
      (Set.mem_Ioi.mpr (by exact_mod_cast hq.one_lt))
      (Nat.cast_le.mpr (hp_min q.1 hq (Nat.dvd_of_mem_primeFactors q.2)))).trans (hsylow_ge q)
  rw [elementOrderProdRatio_eq_prod_sylow_of_isNilpotent P]
  rcases eq_or_lt_of_le (show 3 ≤ p from hp2) with rfl | hp4
  · have hcard_le2 : (Nat.card G).primeFactors.card ≤ 2 := by simpa using hcard_pf
    have hp0 : (⟨3, hp_mem⟩ : (Nat.card G).primeFactors) ∈ Finset.univ := Finset.mem_univ _
    have hr_pos : 1 ≤ (Nat.card G).primeFactors.card := Finset.one_le_card.mpr ⟨3, hp_mem⟩
    rcases (by omega : (Nat.card G).primeFactors.card = 1 ∨
        (Nat.card G).primeFactors.card = 2) with hr1 | hr2
    · have huniv : (Finset.univ : Finset (Nat.card G).primeFactors) = {⟨3, hp_mem⟩} :=
        Finset.eq_singleton_iff_unique_mem.mpr ⟨hp0, fun q _ ↦
          Finset.card_le_one.mp (by simp [hr1]) q (Finset.mem_univ _) ⟨3, hp_mem⟩ hp0⟩
      rw [huniv, Finset.prod_singleton]
      have : IsCyclic (P ⟨3, hp_mem⟩ : Subgroup G) :=
        isCyclic_of_injective _ (P ⟨3, hp_mem⟩).toSubgroup.subtype_injective
      have ha : 1 ≤ (Nat.card G).factorization 3 :=
        Nat.prime_three.factorization_pos_of_dvd Nat.card_pos.ne' hp_dvd
      have h24 := lemma_2_4_cyclic_prime_pow_odd_dihedral Nat.prime_three hp2 ha
        (P ⟨3, hp_mem⟩).card_eq_multiplicity
      exact h24.2.trans h24.1
    · have herase : ((Finset.univ : Finset (Nat.card G).primeFactors).erase
          ⟨3, hp_mem⟩).card = 1 := by
        rw [Finset.card_erase_of_mem hp0, Finset.card_univ, Fintype.card_coe, hr2]
      obtain ⟨q₀, hq₀_eq⟩ := Finset.card_eq_one.mp herase
      have hq₀_ne : q₀ ≠ ⟨3, hp_mem⟩ :=
        (Finset.mem_erase.mp (hq₀_eq ▸ Finset.mem_singleton_self q₀)).1
      have hq₀_p : q₀.1.Prime := Nat.prime_of_mem_primeFactors q₀.2
      have hq₀_ge5 : 5 ≤ q₀.1 := by
        by_contra hlt; have := hq₀_p.two_le
        interval_cases hqv : q₀.1
        · exact hodd.not_two_dvd_nat (hqv ▸ Nat.dvd_of_mem_primeFactors q₀.2)
        · exact hq₀_ne (Subtype.ext hqv)
        · exact absurd hq₀_p (by decide)
      have hq₀_lo : (5 : ℝ) ^ (-1 / ((5 : ℝ) - 1)) ≤
          elementOrderProdRatio (P q₀ : Subgroup G) :=
        (strictMonoOn_rpow_neg_inv_sub_one.monotoneOn
          (Set.mem_Ioi.mpr (by norm_num))
          (Set.mem_Ioi.mpr (show (1 : ℝ) < (q₀.1 : ℝ) from by exact_mod_cast hq₀_p.one_lt))
          (show (5 : ℝ) ≤ (q₀.1 : ℝ) from by exact_mod_cast hq₀_ge5)).trans (hsylow_ge q₀)
      rw [← Finset.mul_prod_erase Finset.univ _ hp0, hq₀_eq, Finset.prod_singleton]
      have h3_lo : (3 : ℝ) ^ (-(1 / 2 : ℝ)) ≤
          elementOrderProdRatio (P ⟨3, hp_mem⟩ : Subgroup G) := by
        have h := hfactor_ge ⟨3, hp_mem⟩; norm_num at h; exact h
      have h5_lo : (5 : ℝ) ^ (-(1 / 4 : ℝ)) ≤
          elementOrderProdRatio (P q₀ : Subgroup G) := by
        norm_num at hq₀_lo; exact hq₀_lo
      refine lt_of_lt_of_le ?_ (mul_le_mul h3_lo h5_lo (by positivity)
        (elementOrderProdRatio_pos _).le)
      rw [elementOrderProdRatio_dihedral Nat.prime_three]
      refine lt_of_pow_lt_pow_left₀ 12 (by positivity) ?_
      rw [mul_pow, mul_pow, rpow_pow_inv_of_eq (by positivity) 12 6 (by norm_num),
        rpow_pow_inv_of_eq (by positivity) 12 8 (by norm_num),
        rpow_pow_inv_of_eq (by positivity) 12 6 (by norm_num),
        rpow_pow_inv_of_eq (by positivity) 12 3 (by norm_num)]
      norm_num
  · have hp5 : 5 ≤ p :=
      (eq_or_lt_of_le (show 4 ≤ p from hp4)).resolve_left fun h4 ↦ absurd (h4 ▸ hp) (by decide)
    set r := (Nat.card G).primeFactors.card
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
    have hp_gt1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    have hprod_ge : ((p : ℝ) ^ (-1 / ((p : ℝ) - 1))) ^ r ≤
        ∏ q : (Nat.card G).primeFactors, elementOrderProdRatio (P q : Subgroup G) := by
      rw [← show (Finset.univ : Finset (Nat.card G).primeFactors).card = r by simp [r],
        ← Finset.prod_const]
      suffices h : ∀ s : Finset (Nat.card G).primeFactors,
          ∏ _x ∈ s, ((p : ℝ) ^ (-1 / ((p : ℝ) - 1))) ≤
            ∏ q ∈ s, elementOrderProdRatio (P q : Subgroup G) from h Finset.univ
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert q t hqt ihs =>
        rw [Finset.prod_insert hqt, Finset.prod_insert hqt]
        exact mul_le_mul (hfactor_ge q) ihs (Finset.prod_nonneg fun _ _ ↦ by positivity)
          (elementOrderProdRatio_pos _).le
    have hmid_le : (p : ℝ) ^ (-(((p : ℝ) + 1) / (2 * ((p : ℝ) - 1)))) ≤
        ((p : ℝ) ^ (-1 / ((p : ℝ) - 1))) ^ r := by
      rw [← Real.rpow_natCast ((p : ℝ) ^ _), ← Real.rpow_mul hp_pos.le]
      refine Real.rpow_le_rpow_of_exponent_le hp_gt1.le ?_
      have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      have h2rR : (2 : ℝ) * (r : ℝ) ≤ (p : ℝ) + 1 := by exact_mod_cast (show 2 * r ≤ p + 1 by omega)
      rw [show (-1 / ((p : ℝ) - 1)) * (r : ℝ) = -((r : ℝ) / ((p : ℝ) - 1)) by ring,
        neg_le_neg_iff, div_le_div_iff₀ hp1_pos (mul_pos two_pos hp1_pos)]; nlinarith
    have hd_lt : elementOrderProdRatio (DihedralGroup p) <
        (p : ℝ) ^ (-(((p : ℝ) + 1) / (2 * ((p : ℝ) - 1)))) := by
      rw [elementOrderProdRatio_dihedral hp]
      have hnat_pow : ((p : ℝ) ^ (p + 1)) < (2 : ℝ) ^ (p * (p - 1)) := by
        exact_mod_cast prime_pow_add_one_lt_two_pow_mul_pred hp5
      have hrpow_lt := Real.rpow_lt_rpow (by positivity) hnat_pow
        (inv_pos.mpr (by positivity : (0 : ℝ) < 2 * (p : ℝ) * ((p : ℝ) - 1)))
      rw [← Real.rpow_natCast (p : ℝ), ← Real.rpow_natCast (2 : ℝ), ← Real.rpow_mul hp_pos.le,
        ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2), Nat.cast_add, Nat.cast_one, Nat.cast_mul,
        Nat.cast_sub hp.one_le, Nat.cast_one,
        show ((p : ℝ) * ((p : ℝ) - 1)) * (2 * (p : ℝ) * ((p : ℝ) - 1))⁻¹ = (1 / 2 : ℝ) by
          field_simp] at hrpow_lt
      have hinv_lt := inv_strictAnti₀ (Real.rpow_pos_of_pos hp_pos _) hrpow_lt
      rw [← Real.rpow_neg (by positivity : (0 : ℝ) ≤ 2), ← Real.rpow_neg hp_pos.le] at hinv_lt
      refine (mul_lt_mul_of_pos_right hinv_lt
        (Real.rpow_pos_of_pos hp_pos (-(((p : ℝ) + 1) / (2 * (p : ℝ)))))).trans_eq ?_
      rw [← Real.rpow_add hp_pos]; congr 1
      have hp1_ne : (p : ℝ) - 1 ≠ 0 := by linarith
      field_simp [hp_pos.ne', hp1_ne]; ring
    exact (hd_lt.trans_le hmid_le).trans_le hprod_ge

private lemma unique_sylow_of_normal {G : Type*} [Group G] [Finite G] {p : ℕ}
    (hp : p.Prime) (P : Sylow p G) (hP_norm : (P : Subgroup G).Normal) :
    ∀ Q : Sylow p G, Q = P := by
  have : Fact p.Prime := ⟨hp⟩
  intro Q
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G P Q
  exact Sylow.smul_eq_iff_mem_normalizer.mpr <| by
    change g ∈ Subgroup.normalizer ((P : Subgroup G) : Set G)
    rw [Subgroup.normalizer_eq_top_iff.mpr hP_norm]; trivial

/-- If $p$ is prime and $\psi''(G) > p^{-1}$ for a finite group $G$, then $G$ has a unique
(normal) Sylow $p$-subgroup $P$, and $P$ is cyclic. -/
theorem lemma_2_6_cyclic_sylow_sum {G : Type*} [Group G] [Finite G] {p : ℕ}
    (hp : p.Prime) (h : (p : ℝ)⁻¹ < (elementOrderSumRatio G : ℝ)) :
    ∃ P : Sylow p G, (P : Subgroup G).Normal ∧ IsCyclic P ∧ ∀ Q : Sylow p G, Q = P := by
  obtain ⟨P, hP_norm, hP_cyc⟩ :=
    exists_normal_isCyclic_sylow_of_elementOrderSumRatio_gt_inv hp h
  exact ⟨P, hP_norm, hP_cyc, unique_sylow_of_normal hp P hP_norm⟩

/-- If $p$ is prime and $l(G) > p^{-1}$ for a finite group $G$, then $G$ has a unique (normal)
Sylow $p$-subgroup $P$, and $P$ is cyclic. -/
theorem lemma_2_6_cyclic_sylow_prod {G : Type*} [Group G] [Finite G] {p : ℕ}
    (hp : p.Prime) (h : (p : ℝ)⁻¹ < elementOrderProdRatio G) :
    ∃ P : Sylow p G, (P : Subgroup G).Normal ∧ IsCyclic P ∧ ∀ Q : Sylow p G, Q = P := by
  obtain ⟨P, hP_norm, hP_cyc⟩ :=
    exists_normal_isCyclic_sylow_of_elementOrderProdRatio_gt_inv hp h
  exact ⟨P, hP_norm, hP_cyc, unique_sylow_of_normal hp P hP_norm⟩

/-- Definitional formula $\theta_p(x) = p^{(-1 + p - p x) / (p x)}$. -/
theorem theta_eq (p : ℕ) (x : ℝ) :
    elementOrderTheta p x =
      (p : ℝ) ^ ((-1 + (p : ℝ) - (p : ℝ) * x) / ((p : ℝ) * x)) :=
  elementOrderTheta_def p x

/-- For every prime $p$, $x \mapsto \theta_p(x)$ is strictly decreasing on $(0, \infty)$. -/
theorem theta_strictAnti {p : ℕ} (hp : p.Prime) :
    StrictAntiOn (elementOrderTheta p) (Set.Ioi (0 : ℝ)) :=
  strictAntiOn_elementOrderTheta hp.two_le

/-- Exact semidirect-product evaluation $l(G) = \theta_p(|H|) \cdot l(H)$ when
$P \in \mathrm{Syl}_p(G)$ is normal of prime order $p$ with $C_G(P) = P$ and complement $H$. -/
theorem lemma_2_7_semidirect_formula {G : Type*} [Group G] [Finite G] {p : ℕ}
    (hp : p.Prime) (P : Sylow p G) [(P : Subgroup G).Normal]
    {H : Subgroup G} (hcardP : Nat.card P = p)
    (hcent : Subgroup.centralizer ((P : Subgroup G) : Set G) = P)
    (hcompl : (P : Subgroup G).IsComplement' H) :
    elementOrderProdRatio G =
      elementOrderTheta p (Nat.card H) * elementOrderProdRatio H :=
  elementOrderProdRatio_eq_theta_mul_of_prime_selfCentralizing P hp hcardP hcent hcompl

/-- Dichotomy for $G = P H$ with normal self-centralizing Sylow $p$-subgroup $P \cong C_p$ ($p > 2$)
and prime-order complement $H$ ($|H| = q$): either $q = 2$ and $G \cong D_{2 p}$, or $q \ge 3$ and
$p^{-1} < l(G) < l(D_{2 p})$. -/
theorem lemma_2_7_semidirect_prime_complement {G : Type*} [Group G] [Finite G]
    {p q : ℕ} (hp : p.Prime) (hp2 : 2 < p) (P : Sylow p G) [(P : Subgroup G).Normal]
    {H : Subgroup G} (hcardP : Nat.card P = p)
    (hcent : Subgroup.centralizer ((P : Subgroup G) : Set G) = P)
    (hcompl : (P : Subgroup G).IsComplement' H) (hq : q.Prime) (hcardH : Nat.card H = q) :
    (q = 2 ∧ Nonempty (G ≃* DihedralGroup p)) ∨
      (3 ≤ q ∧ (p : ℝ)⁻¹ < elementOrderProdRatio G ∧
        elementOrderProdRatio G < elementOrderProdRatio (DihedralGroup p)) :=
  dihedral_or_bounds_of_prime_selfCentralizing_prime_complement P hp hp2 hcardP
    hcent hcompl hq hcardH

end Section2

/-! ### Section 3: Auxiliary $p$-Nilpotency and Dihedral Lower-Bound Lemmas -/

section Section3Lemmas

/-- If $p$ is prime and $G / \Phi(G)$ is $p$-nilpotent for a finite group $G$, then $G$ is
$p$-nilpotent. -/
theorem lemma_3_1_pNilpotent_of_quotient_frattini {p : ℕ} {G : Type*} [Group G] [Finite G]
    (hp : p.Prime) (h : Group.IsPNilpotent p (G ⧸ frattini G)) : Group.IsPNilpotent p G :=
  isPNilpotent_of_quotient_frattini hp h

/-- If $G / O_{p'}(G)$ is $p$-nilpotent for a finite group $G$, then $G$ is $p$-nilpotent. -/
theorem lemma_3_1_pNilpotent_of_quotient_piCore {p : ℕ} {G : Type*} [Group G] [Finite G]
    (h : Group.IsPNilpotent p (G ⧸ Subgroup.piCore ({p}ᶜ : Set ℕ) G)) :
    Group.IsPNilpotent p G :=
  isPNilpotent_of_quotient_piCore h

/-- For every normal subgroup $N \trianglelefteq G$ of a group $G$,
$O_{p'}(N) \le O_{p'}(G)$. -/
theorem lemma_3_2_piCore_normal_le {p : ℕ} {G : Type*} [Group G]
    (N : Subgroup G) [N.Normal] :
    (Subgroup.piCore ({p}ᶜ : Set ℕ) N).map N.subtype ≤ Subgroup.piCore ({p}ᶜ : Set ℕ) G :=
  piCore_map_subtype_le_of_normal

/-- For every normal subgroup $N \trianglelefteq G$ of a finite group $G$,
$\Phi(N) \le \Phi(G)$. -/
theorem lemma_3_2_frattini_normal_le {G : Type*} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] : (frattini N).map N.subtype ≤ frattini G :=
  PaperLib.Subgroup.map_frattini_le_frattini_of_normal N

/-- For every odd prime $p \ge 3$, $p^{-1} < l(D_{2 p})$. -/
theorem lemma_3_3_inv_lt_dihedral_prod {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    (p : ℝ)⁻¹ < elementOrderProdRatio (DihedralGroup p) :=
  inv_lt_elementOrderProdRatio_dihedral hp hp3

/-- For every odd prime $p \ge 3$, $p^{-1} < \psi''(D_{2 p})$. -/
theorem lemma_3_3_inv_lt_dihedral_sum {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    (p : ℚ)⁻¹ < elementOrderSumRatio (DihedralGroup p) :=
  inv_lt_elementOrderSumRatio_dihedral hp hp3

end Section3Lemmas

end

end Papers.arxiv_2212_13770
