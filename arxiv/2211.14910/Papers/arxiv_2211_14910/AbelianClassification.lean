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

public import Mathlib.Data.ZMod.Defs
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.GroupTheory.SpecificGroups.Quaternion
public import Mathlib.NumberTheory.Divisors
public import Papers.arxiv_2211_14910.Defs

import PaperLib.GroupTheory.Finite.ChermakDelgado.Interval
import PaperLib.GroupTheory.FiniteAbelian.InvariantFactors
import PaperLib.GroupTheory.SpecificGroups.DihedralSubgroup
import PaperLib.GroupTheory.SpecificGroups.TwoGroupCommutativity
import Mathlib.GroupTheory.PGroup
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Papers.arxiv_2211_14910.Recognition
import TauCeti.GroupTheory.SpecificGroups.Cyclic.Subgroups

/-!
# Abelian Classification for $\delta_{\mathcal{CD}}(G) \in \{3, 4\}$ and Small-Group Evaluations

Classification of finite abelian groups with $\delta_{\mathcal{CD}}(G) \in \{3, 4\}$, together
with the exact evaluation $\delta_{\mathcal{CD}}(D_8) = 5$ and the lower bound
$4 < \delta_{\mathcal{CD}}(Q_8 \times C_2)$ used in the classification of finite groups with
$\delta_{\mathcal{CD}}(G) < 5$ (Burrell–Cocke–McCulloch, `arXiv:2211.14910v1`).

All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2211_14910.card_divisors_eq_four_iff`,
  `Papers.arxiv_2211_14910.card_divisors_eq_five_iff`: characterizations of positive integers
  with exactly $4$ or $5$ positive divisors.
- `Papers.arxiv_2211_14910.abelian_deltaCD_eq_three_classification`,
  `Papers.arxiv_2211_14910.abelian_deltaCD_eq_four_classification`: complete classification of
  finite abelian groups satisfying $\delta_{\mathcal{CD}}(G) = 3$ or $\delta_{\mathcal{CD}}(G) = 4$.
- `Papers.arxiv_2211_14910.deltaCD_dihedralGroup_four`: exact evaluation
  $\delta_{\mathcal{CD}}(\mathrm{DihedralGroup}\; 4) = 5$.
- `Papers.arxiv_2211_14910.four_lt_deltaCD_quaternionGroup_two_prod_zmod_two`: strict lower
  bound $4 < \delta_{\mathcal{CD}}(Q_8 \times C_2)$.

## Source correspondence

- `main.tex` (, lines 54–62,
  `arXiv:2211.14910v1`): abelian cases of Theorem C (`card_divisors_eq_four_iff`,
  `card_divisors_eq_five_iff`, `abelian_deltaCD_eq_three_classification`,
  `abelian_deltaCD_eq_four_classification`).
- `alternative_proofs.tex` (remark on $D_8$, line 83;
  Theorem , lines 71–81, `arXiv:2211.14910v1`):
  `deltaCD_dihedralGroup_four` and `four_lt_deltaCD_quaternionGroup_two_prod_zmod_two`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2211_14910

private lemma finite_subgroup (G : Type*) [Group G] [Finite G] : Finite (Subgroup G) :=
  Finite.of_injective (fun L : Subgroup G ↦ (L : Set G)) SetLike.coe_injective

/-! ### 1. Divisor-Count Characterizations for $d(n) \in \{4, 5\}$ -/

section Divisors

private lemma two_pow_card_primeFactors_le_card_divisors {n : ℕ} (hn : n ≠ 0) :
    2 ^ n.primeFactors.card ≤ n.divisors.card := by
  rw [Nat.card_divisors hn]
  calc
    2 ^ n.primeFactors.card = ∏ _p ∈ n.primeFactors, 2 := by simp
    _ ≤ ∏ p ∈ n.primeFactors, (n.factorization p + 1) := by
      refine Finset.prod_le_prod fun p hp ↦ ?_
      have hpos : 0 < n.factorization p :=
        Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hp) hn
          (Nat.dvd_of_mem_primeFactors hp)
      omega

private lemma prod_primeFactors_pow_factorization {n : ℕ} (hn : n ≠ 0) :
    ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
  rw [← Nat.support_factorization]
  exact Nat.prod_factorization_pow_eq_self hn

private lemma card_primeFactors_le_two_of_card_divisors_le_five {n : ℕ} (hn : n ≠ 0)
    (h5 : n.divisors.card ≤ 5) : n.primeFactors.card ≤ 2 := by
  by_contra hgt
  have h8 : 8 ≤ 2 ^ n.primeFactors.card :=
    calc 8 = 2 ^ 3 := by norm_num
    _ ≤ 2 ^ n.primeFactors.card := Nat.pow_le_pow_right (by decide) (by omega)
  have h2pow := two_pow_card_primeFactors_le_card_divisors hn
  omega

/-- A positive natural number $n$ has exactly $4$ divisors if and only if $n = p q$ for distinct
primes $p \neq q$ or $n = p^3$ for a prime $p$. -/
theorem card_divisors_eq_four_iff {n : ℕ} (hn : 0 < n) :
    n.divisors.card = 4 ↔
      (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ n = p * q) ∨
        (∃ p : ℕ, p.Prime ∧ n = p ^ 3) := by
  constructor
  · intro h4
    have hne : n ≠ 0 := hn.ne'
    have hcard_le := card_primeFactors_le_two_of_card_divisors_le_five hne (by omega)
    have hdiv := h4 ▸ Nat.card_divisors hne
    have hprod := prod_primeFactors_pow_factorization hne
    interval_cases hc : n.primeFactors.card
    · rw [Finset.card_eq_zero.mp hc, Finset.prod_empty] at hdiv; omega
    · obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp hc
      have hp : p.Prime := Nat.prime_of_mem_primeFactors (by rw [hp_eq]; simp)
      rw [hp_eq, Finset.prod_singleton] at hdiv hprod
      rw [show n.factorization p = 3 by omega] at hprod
      exact Or.inr ⟨p, hp, hprod.symm⟩
    · obtain ⟨p, q, hpq, hpq_eq⟩ := Finset.card_eq_two.mp hc
      have hp_mem : p ∈ n.primeFactors := by rw [hpq_eq]; simp
      have hq_mem : q ∈ n.primeFactors := by rw [hpq_eq]; simp
      have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
      have hq : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
      have hpa := hp.factorization_pos_of_dvd hne (Nat.dvd_of_mem_primeFactors hp_mem)
      have hqb := hq.factorization_pos_of_dvd hne (Nat.dvd_of_mem_primeFactors hq_mem)
      rw [hpq_eq, Finset.prod_pair hpq] at hdiv hprod
      rw [show n.factorization p = 1 by nlinarith, show n.factorization q = 1 by nlinarith,
        pow_one, pow_one] at hprod
      exact Or.inl ⟨p, q, hp, hq, hpq, hprod.symm⟩
  · rintro (⟨p, q, hp, hq, hpq, rfl⟩ | ⟨p, hp, rfl⟩)
    · have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq
      rw [hcop.card_divisors_mul, hp.divisors, hq.divisors,
        Finset.card_pair hp.ne_one.symm, Finset.card_pair hq.ne_one.symm]
    · rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]

/-- A positive natural number $n$ has exactly $5$ divisors if and only if $n = p^4$ for a prime
$p$. -/
theorem card_divisors_eq_five_iff {n : ℕ} (hn : 0 < n) :
    n.divisors.card = 5 ↔ ∃ p : ℕ, p.Prime ∧ n = p ^ 4 := by
  constructor
  · intro h5
    have hne : n ≠ 0 := hn.ne'
    have hcard_le := card_primeFactors_le_two_of_card_divisors_le_five hne (by omega)
    have hdiv := h5 ▸ Nat.card_divisors hne
    have hprod := prod_primeFactors_pow_factorization hne
    interval_cases hc : n.primeFactors.card
    · rw [Finset.card_eq_zero.mp hc, Finset.prod_empty] at hdiv; omega
    · obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp hc
      have hp : p.Prime := Nat.prime_of_mem_primeFactors (by rw [hp_eq]; simp)
      rw [hp_eq, Finset.prod_singleton] at hdiv hprod
      rw [show n.factorization p = 4 by omega] at hprod
      exact ⟨p, hp, hprod.symm⟩
    · obtain ⟨p, q, hpq, hpq_eq⟩ := Finset.card_eq_two.mp hc
      have hp_mem : p ∈ n.primeFactors := by rw [hpq_eq]; simp
      have hq_mem : q ∈ n.primeFactors := by rw [hpq_eq]; simp
      have hpa := (Nat.prime_of_mem_primeFactors hp_mem).factorization_pos_of_dvd hne
        (Nat.dvd_of_mem_primeFactors hp_mem)
      have hqb := (Nat.prime_of_mem_primeFactors hq_mem).factorization_pos_of_dvd hne
        (Nat.dvd_of_mem_primeFactors hq_mem)
      rw [hpq_eq, Finset.prod_pair hpq] at hdiv
      by_cases ha : n.factorization p = 1
      · rw [ha] at hdiv; omega
      · have ha2 : 2 ≤ n.factorization p := by omega
        nlinarith
  · rintro ⟨p, hp, rfl⟩
    rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]

end Divisors

/-! ### 2. Abelian Groups with $\delta_{\mathcal{CD}}(G) \in \{3, 4\}$ -/

section Abelian

private def zmodEmbedAddHom {p m : ℕ} (hpm : p ∣ m) : ZMod p →+ ZMod m :=
  ZMod.lift p ⟨zmultiplesHom (ZMod m) ((m / p : ℕ) : ZMod m), by
    rw [zmultiplesHom_apply, natCast_zsmul, nsmul_eq_mul, ← Nat.cast_mul,
      Nat.mul_div_cancel' hpm, ZMod.natCast_self]⟩

private lemma zmodEmbedAddHom_injective {p m : ℕ} (hp : p.Prime) (hm : 0 < m) (hpm : p ∣ m) :
    Function.Injective (zmodEmbedAddHom hpm) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  set k := m / p
  have hk_pos : 0 < k := Nat.div_pos (Nat.le_of_dvd hm hpm) hp.pos
  have hmk : k * p = m := by rw [mul_comm]; exact Nat.mul_div_cancel' hpm
  rw [injective_iff_map_eq_zero]
  intro x hx
  have hcast : zmodEmbedAddHom hpm x = ((x.val * k : ℕ) : ZMod m) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val x]
    rw [zmodEmbedAddHom, ← Int.cast_natCast x.val, ZMod.lift_coe, zmultiplesHom_apply,
      natCast_zsmul, nsmul_eq_mul, Nat.cast_mul]
  rw [hcast, ZMod.natCast_eq_zero_iff, ← hmk, mul_comm x.val k] at hx
  have hdvd : p ∣ x.val := Nat.dvd_of_mul_dvd_mul_left hk_pos hx
  have hval : x.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (ZMod.val_lt x)
  rw [← ZMod.natCast_zmod_val x, hval, Nat.cast_zero]

private lemma prime_add_three_le_card_subgroups_prod_zmod {p : ℕ} (hp : p.Prime) :
    p + 3 ≤ Nat.card (Subgroup (Multiplicative (ZMod p) × Multiplicative (ZMod p))) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hfinSub := finite_subgroup (Multiplicative (ZMod p) × Multiplicative (ZMod p))
  have htop_card :
      Nat.card ↥(⊤ : Subgroup (Multiplicative (ZMod p) × Multiplicative (ZMod p))) = p * p := by
    rw [Subgroup.card_top, Nat.card_prod, Nat.card_eq_fintype_card,
      Fintype.card_multiplicative, ZMod.card]
  have hp_gt1 : 1 < p := hp.one_lt
  have hp_lt_sq : p < p * p := by nlinarith
  let f : Unit ⊕ (Unit ⊕
      {L : Subgroup (Multiplicative (ZMod p) × Multiplicative (ZMod p)) // Nat.card L = p}) →
      Subgroup (Multiplicative (ZMod p) × Multiplicative (ZMod p))
    | Sum.inl () => ⊥
    | Sum.inr (Sum.inl ()) => ⊤
    | Sum.inr (Sum.inr L) => L.1
  have hf : Function.Injective f := by
    intro a b heq
    have hc := congrArg (fun M : Subgroup _ ↦ Nat.card M) heq
    rcases a with ⟨⟩ | ⟨⟩ | ⟨L₁, hL₁⟩ <;> rcases b with ⟨⟩ | ⟨⟩ | ⟨L₂, hL₂⟩
    · rfl
    · simp only [f, Subgroup.card_bot, htop_card] at hc; nlinarith
    · simp only [f, Subgroup.card_bot, hL₂] at hc; omega
    · simp only [f, Subgroup.card_bot, htop_card] at hc; nlinarith
    · rfl
    · simp only [f, htop_card, hL₂] at hc; omega
    · simp only [f, Subgroup.card_bot, hL₁] at hc; omega
    · simp only [f, htop_card, hL₁] at hc; omega
    · exact congrArg (Sum.inr ∘ Sum.inr) (Subtype.ext heq)
  have hprime_sub :
      Nat.card {L : Subgroup (Multiplicative (ZMod p) × Multiplicative (ZMod p)) //
        Nat.card L = p} = p + 1 := by
    have h1 := natCard_order_prime_subgroups_prod_zmod hp (a := 1) (b := 1) le_rfl le_rfl
    generalize hq : p ^ 1 = q at h1
    rw [pow_one] at hq
    subst hq
    exact h1
  have hle := Nat.card_le_card_of_injective f hf
  rw [Nat.card_sum, Nat.card_sum, Nat.card_unique, hprime_sub] at hle
  omega

private lemma abelian_not_isCyclic_card_subgroups_le_five {G : Type*} [CommGroup G] [Finite G]
    (hnc : ¬ IsCyclic G) (hcard : Nat.card (Subgroup G) ≤ 5) :
    Nat.card (Subgroup G) = 5 ∧
      Nonempty (G ≃* Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) := by
  classical
  have hfinSub := finite_subgroup G
  set d := CommGroup.invariantFactors G
  have hd := CommGroup.isInvariantFactorChain_invariantFactors G
  have hlen : 2 ≤ d.length := by
    have : ¬ d.length ≤ 1 := fun hle ↦
      hnc (CommGroup.isCyclic_iff_length_invariantFactors_le_one.mpr hle)
    omega
  have h0 : 0 < d.length := by omega
  have h1 : 1 < d.length := by omega
  have hd0_gt : 1 < d[0] := hd.one_lt (List.getElem_mem h0)
  have hd0_pos : 0 < d[0] := by omega
  have hd1_pos : 0 < d[1] := hd.pos (List.getElem_mem h1)
  have hd01 : d[0] ∣ d[1] :=
    hd.dvd_of_le (i := ⟨0, h0⟩) (j := ⟨1, h1⟩) (Fin.mk_le_mk.mpr (by decide))
  obtain ⟨p, hp, hpd0⟩ := Nat.exists_prime_and_dvd (by omega : d[0] ≠ 1)
  have hpd1 : p ∣ d[1] := dvd_trans hpd0 hd01
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨eInv⟩ := CommGroup.nonempty_mulEquiv_invariantFactors G
  let emb : Multiplicative (ZMod p) × Multiplicative (ZMod p) →*
      ∀ i : Fin d.length, Multiplicative (ZMod d[i]) :=
    { toFun := fun xy i ↦ match i with
        | ⟨0, _⟩ => Multiplicative.ofAdd (zmodEmbedAddHom hpd0 xy.1.toAdd)
        | ⟨1, _⟩ => Multiplicative.ofAdd (zmodEmbedAddHom hpd1 xy.2.toAdd)
        | ⟨_ + 2, _⟩ => 1
      map_one' := by ext ⟨i, hi⟩; rcases i with _ | _ | i <;> simp
      map_mul' := fun xy₁ xy₂ ↦ by ext ⟨i, hi⟩; rcases i with _ | _ | i <;> simp [map_add] }
  have hemb_inj : Function.Injective emb := by
    intro xy₁ xy₂ heq
    have h0eq := congrFun heq ⟨0, h0⟩
    have h1eq := congrFun heq ⟨1, h1⟩
    dsimp only [emb, MonoidHom.coe_mk, OneHom.coe_mk] at h0eq h1eq
    have hx := zmodEmbedAddHom_injective hp hd0_pos hpd0 (Multiplicative.ofAdd.injective h0eq)
    have hy := zmodEmbedAddHom_injective hp hd1_pos hpd1 (Multiplicative.ofAdd.injective h1eq)
    exact Prod.ext (Multiplicative.toAdd.injective hx) (Multiplicative.toAdd.injective hy)
  let ι : Multiplicative (ZMod p) × Multiplicative (ZMod p) →* G := eInv.symm.toMonoidHom.comp emb
  have hι_inj : Function.Injective ι := eInv.symm.injective.comp hemb_inj
  have hmap_inj : Function.Injective (Subgroup.map ι) := Subgroup.map_injective hι_inj
  have hsub_le := Nat.card_le_card_of_injective (Subgroup.map ι) hmap_inj
  have hp3_le := prime_add_three_le_card_subgroups_prod_zmod hp
  have hp_ge2 : 2 ≤ p := hp.two_le
  have hp2 : p = 2 := by omega
  have hcard_eq : Nat.card (Subgroup G) = 5 := by omega
  have hsub_eq : Nat.card (Subgroup (Multiplicative (ZMod p) × Multiplicative (ZMod p))) = 5 := by
    omega
  have hfinSubP := finite_subgroup (Multiplicative (ZMod p) × Multiplicative (ZMod p))
  have hrange_top : ι.range = ⊤ := by
    by_contra hne
    let g : Option (Subgroup (Multiplicative (ZMod p) × Multiplicative (ZMod p))) → Subgroup G
      | none => ⊤
      | some L => L.map ι
    have hg_inj : Function.Injective g := by
      rintro (_ | L₁) (_ | L₂) h
      · rfl
      · exfalso
        have hle : L₂.map ι ≤ ι.range := by
          rw [MonoidHom.range_eq_map]; exact Subgroup.map_mono le_top
        exact hne (top_unique ((show ⊤ = L₂.map ι from h).le.trans hle))
      · exfalso
        have hle : L₁.map ι ≤ ι.range := by
          rw [MonoidHom.range_eq_map]; exact Subgroup.map_mono le_top
        exact hne (top_unique ((show ⊤ = L₁.map ι from h.symm).le.trans hle))
      · exact congrArg some (hmap_inj h)
    have hopt_le := Nat.card_le_card_of_injective g hg_inj
    have hopt_eq :
        Nat.card (Option (Subgroup (Multiplicative (ZMod p) × Multiplicative (ZMod p)))) =
          Nat.card (Subgroup (Multiplicative (ZMod p) × Multiplicative (ZMod p))) + 1 := by
      rw [Nat.card_congr (Equiv.optionEquivSumPUnit.{0} _), Nat.card_sum,
        @Nat.card_unique PUnit.{1} _]
    rw [hopt_eq, hsub_eq, hcard_eq] at hopt_le
    omega
  refine ⟨hcard_eq, ?_⟩
  subst hp2
  exact ⟨(MulEquiv.ofBijective ι ⟨hι_inj, MonoidHom.range_eq_top.mp hrange_top⟩).symm⟩

/-- Every finite abelian group $G$ with $\delta_{\mathcal{CD}}(G) = 3$ is cyclic of order $p q$
for distinct primes $p \neq q$ or of order $p^3$ for a prime $p$. -/
theorem abelian_deltaCD_eq_three_classification {G : Type*} [Group G] [Finite G]
    [IsMulCommutative G] (h3 : deltaCD G = 3) :
    IsCyclic G ∧
      ((∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ Nat.card G = p * q) ∨
        (∃ p : ℕ, p.Prime ∧ Nat.card G = p ^ 3)) := by
  have hsub : Nat.card (Subgroup G) = 4 := by
    have := deltaCD_add_one_of_isMulCommutative G; omega
  let _ : CommGroup G := { mul_comm := mul_comm' }
  by_cases hcyc : IsCyclic G
  · refine ⟨hcyc, (card_divisors_eq_four_iff Nat.card_pos).mp ?_⟩
    rw [← TauCeti.card_subgroups_eq_card_divisors, hsub]
  · have ⟨h5, _⟩ := abelian_not_isCyclic_card_subgroups_le_five hcyc (by omega)
    omega

/-- Every finite abelian group $G$ with $\delta_{\mathcal{CD}}(G) = 4$ is either cyclic of order
$p^4$ for a prime $p$ or isomorphic to $C_2 \times C_2$. -/
theorem abelian_deltaCD_eq_four_classification {G : Type*} [Group G] [Finite G]
    [IsMulCommutative G] (h4 : deltaCD G = 4) :
    (IsCyclic G ∧ ∃ p : ℕ, p.Prime ∧ Nat.card G = p ^ 4) ∨
      Nonempty (G ≃* Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) := by
  have hsub : Nat.card (Subgroup G) = 5 := by
    have := deltaCD_add_one_of_isMulCommutative G; omega
  let _ : CommGroup G := { mul_comm := mul_comm' }
  by_cases hcyc : IsCyclic G
  · left
    refine ⟨hcyc, (card_divisors_eq_five_iff Nat.card_pos).mp ?_⟩
    rw [← TauCeti.card_subgroups_eq_card_divisors, hsub]
  · exact Or.inr (abelian_not_isCyclic_card_subgroups_le_five hcyc (by omega)).2

end Abelian

/-! ### 3. Evaluation on $D_8 = \mathrm{DihedralGroup}\; 4$ -/

section DihedralEight

private lemma natCard_center_dihedralGroup_four :
    Nat.card ↥(Subgroup.center (DihedralGroup 4)) = 2 := by
  rw [DihedralGroup.center_eq_closure_of_even_ne_two (by decide) (by decide), Nat.card_zpowers,
    DihedralGroup.orderOf_r]
  decide

private lemma isChermakDelgado_dihedralGroup_four_iff {H : Subgroup (DihedralGroup 4)} :
    H.IsChermakDelgado ↔ Subgroup.center (DihedralGroup 4) ≤ H := by
  constructor
  · intro hH
    rw [← Group.chermakDelgadoMin_eq_center_of_top Subgroup.isChermakDelgado_top_dihedralGroup_four]
    exact Group.chermakDelgadoMin_le hH
  · intro hZ
    have h8 : Nat.card (DihedralGroup 4) = 8 := DihedralGroup.nat_card
    have hdvd : Nat.card H ∣ 8 := h8 ▸ Subgroup.card_subgroup_dvd_card H
    have hge2 : 2 ≤ Nat.card H :=
      natCard_center_dihedralGroup_four ▸ Subgroup.card_le_of_le hZ
    have hle8 : Nat.card H ≤ 8 := Nat.le_of_dvd (by decide) hdvd
    rw [Subgroup.isChermakDelgado_iff]
    refine le_antisymm (Group.chermakDelgadoMeasure_le_max H) ?_
    rw [Group.maxChermakDelgadoMeasure_dihedralGroup_four]
    interval_cases hHcard : Nat.card H
    · have hEqZ : H = Subgroup.center (DihedralGroup 4) :=
        (Subgroup.eq_of_le_of_card_ge hZ (by rw [natCard_center_dihedralGroup_four, hHcard])).symm
      subst hEqZ
      have hCtop : Subgroup.centralizer
          ((Subgroup.center (DihedralGroup 4) : Subgroup (DihedralGroup 4)) :
            Set (DihedralGroup 4)) = ⊤ := by
        rw [eq_top_iff]
        intro g _
        rw [Subgroup.mem_centralizer_iff]
        exact fun z hz ↦ (Subgroup.mem_center_iff.mp hz g).symm
      rw [Subgroup.chermakDelgadoMeasure_def, hCtop, Subgroup.card_top, h8,
        natCard_center_dihedralGroup_four]
    · omega
    · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      have : IsMulCommutative H :=
        IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 2) (by simpa using hHcard)
      have hH_le_C : H ≤ Subgroup.centralizer (H : Set (DihedralGroup 4)) := fun x hx ↦
        Subgroup.mem_centralizer_iff.mpr fun y hy ↦
          congrArg Subtype.val (mul_comm' (⟨y, hy⟩ : H) ⟨x, hx⟩)
      rw [Subgroup.chermakDelgadoMeasure_def, hHcard]
      exact Nat.mul_le_mul_left 4 (hHcard.symm.le.trans (Subgroup.card_le_of_le hH_le_C))
    · omega
    · omega
    · omega
    · have hEqTop : H = ⊤ := Subgroup.eq_top_of_le_card H (by rw [h8, hHcard])
      subst hEqTop
      rw [Subgroup.chermakDelgadoMeasure_top, h8, natCard_center_dihedralGroup_four]

private lemma isKleinFour_dihedralGroup_four_quotient_center :
    IsKleinFour (DihedralGroup 4 ⧸ Subgroup.center (DihedralGroup 4)) := by
  let Z := Subgroup.center (DihedralGroup 4)
  have hcard : Nat.card (DihedralGroup 4 ⧸ Z) = 4 := by
    have hmul := Subgroup.card_mul_index Z
    rw [natCard_center_dihedralGroup_four, DihedralGroup.nat_card, Subgroup.index_eq_card] at hmul
    omega
  have hsq : ∀ x : DihedralGroup 4 ⧸ Z, x ^ 2 = 1 := by
    intro x
    refine QuotientGroup.induction_on x fun g ↦ ?_
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    change g ^ 2 ∈ Subgroup.center (DihedralGroup 4)
    rw [DihedralGroup.center_eq_closure_of_even_ne_two (by decide) (by decide)]
    cases g with
    | r i =>
      rw [pow_two, DihedralGroup.r_mul_r]
      fin_cases i
      · exact Subgroup.one_mem _
      · exact Subgroup.mem_zpowers (DihedralGroup.r (2 : ZMod 4))
      · exact Subgroup.one_mem _
      · exact Subgroup.mem_zpowers (DihedralGroup.r (2 : ZMod 4))
    | sr i =>
      rw [pow_two, DihedralGroup.sr_mul_sr, sub_self]
      exact Subgroup.one_mem _
  have hdvd := Monoid.exponent_dvd_of_forall_pow_eq_one hsq
  have hne0 : Monoid.exponent (DihedralGroup 4 ⧸ Z) ≠ 0 := Monoid.exponent_ne_zero_of_finite
  have hne1 : Monoid.exponent (DihedralGroup 4 ⧸ Z) ≠ 1 := by
    intro h1
    have htriv : ∀ x : DihedralGroup 4 ⧸ Z, x = 1 := fun x ↦ by
      simpa [h1] using Monoid.pow_exponent_eq_one x
    have : Subsingleton (DihedralGroup 4 ⧸ Z) := ⟨fun a b ↦ (htriv a).trans (htriv b).symm⟩
    have hc1 : Nat.card (DihedralGroup 4 ⧸ Z) = 1 := Nat.card_unique
    omega
  have hle : Monoid.exponent (DihedralGroup 4 ⧸ Z) ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  exact ⟨hcard, by
    have : Monoid.exponent (DihedralGroup 4 ⧸ Z) = 2 := by omega
    rw [this]⟩

/-- The dihedral group $D_8 = \mathrm{DihedralGroup}\; 4$ of order $8$ satisfies
$\delta_{\mathcal{CD}}(D_8) = 5$. -/
theorem deltaCD_dihedralGroup_four : deltaCD (DihedralGroup 4) = 5 := by
  let Z := Subgroup.center (DihedralGroup 4)
  have hkf : IsKleinFour (DihedralGroup 4 ⧸ Z) := isKleinFour_dihedralGroup_four_quotient_center
  have hQsub : Nat.card (Subgroup (DihedralGroup 4 ⧸ Z)) = 5 := by
    obtain ⟨e⟩ := IsKleinFour.nonempty_mulEquiv
      (G₁ := DihedralGroup 4 ⧸ Z) (G₂ := DihedralGroup 2)
    rw [Nat.card_congr e.mapSubgroup.toEquiv, DihedralGroup.card_subgroups_two]
  have hCD : Nat.card (ChermakDelgado (DihedralGroup 4)) = 5 := by
    let e : ChermakDelgado (DihedralGroup 4) ≃ Set.Ici Z :=
      { toFun := fun H ↦
          ⟨H.toSubgroup, isChermakDelgado_dihedralGroup_four_iff.mp H.isChermakDelgado⟩
        invFun := fun H ↦ ⟨H.1, isChermakDelgado_dihedralGroup_four_iff.mpr H.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr e, ← Nat.card_congr (QuotientGroup.comapMk'OrderIso Z).toEquiv, hQsub]
  have hadd := deltaCD_add_natCard_chermakDelgado (DihedralGroup 4)
  rw [hCD, DihedralGroup.card_subgroups_four] at hadd
  omega

end DihedralEight

/-! ### 4. Lower Bound on $Q_8 \times C_2$ -/

section QuaternionProd

/-- The direct product $Q_8 \times C_2$ satisfies $4 < \delta_{\mathcal{CD}}(Q_8 \times C_2)$. -/
theorem four_lt_deltaCD_quaternionGroup_two_prod_zmod_two :
    4 < deltaCD (QuaternionGroup 2 × Multiplicative (ZMod 2)) := by
  have hfinSub := finite_subgroup (QuaternionGroup 2 × Multiplicative (ZMod 2))
  have hbot_not : ¬ (⊥ : Subgroup (Multiplicative (ZMod 2))).IsChermakDelgado := by
    intro h
    have htop : (⊥ : Subgroup (Multiplicative (ZMod 2))) = ⊤ :=
      Subgroup.isChermakDelgado_iff_eq_top_of_isMulCommutative.mp h
    have hmem : Multiplicative.ofAdd (1 : ZMod 2) ∈ (⊥ : Subgroup (Multiplicative (ZMod 2))) :=
      htop ▸ trivial
    exact absurd (congrArg Multiplicative.toAdd (Subgroup.mem_bot.mp hmem)) (by decide)
  let f : Subgroup (QuaternionGroup 2) →
      {H : Subgroup (QuaternionGroup 2 × Multiplicative (ZMod 2)) // ¬ H.IsChermakDelgado} :=
    fun K ↦ ⟨K.prod (⊥ : Subgroup (Multiplicative (ZMod 2))),
      fun h ↦ hbot_not (Subgroup.isChermakDelgado_prod_mk_iff.mp h).2⟩
  have hf : Function.Injective f := by
    intro K₁ K₂ heq
    have hprod : K₁.prod (⊥ : Subgroup (Multiplicative (ZMod 2))) =
        K₂.prod (⊥ : Subgroup (Multiplicative (ZMod 2))) := Subtype.mk.inj heq
    ext x
    simpa [Subgroup.mem_prod] using SetLike.ext_iff.mp hprod (x, (1 : Multiplicative (ZMod 2)))
  have hle : Nat.card (Subgroup (QuaternionGroup 2)) ≤
      deltaCD (QuaternionGroup 2 × Multiplicative (ZMod 2)) := by
    rw [deltaCD_def]
    exact Nat.card_le_card_of_injective f hf
  have hQ6 : Nat.card (Subgroup (QuaternionGroup 2)) = 6 := by
    simpa only [pow_one, Nat.reduceAdd, Nat.reducePow] using
      QuaternionGroup.card_subgroups_two_pow 1
  omega

end QuaternionProd

end Papers.arxiv_2211_14910
