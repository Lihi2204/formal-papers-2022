module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elchin Hasanalizade, "On a conjecture of
   Deaconescu", arXiv:2206.10355, https://arxiv.org/abs/2206.10355. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ArithmeticFunction.UnitShiftTotient
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Totient
public import Papers.arxiv_2206_10355.Defs

import PaperLib.NumberTheory.ArithmeticFunction.NormalOrder
import PaperLib.NumberTheory.Cyclotomic.Evaluation
import PaperLib.NumberTheory.SmoothNumbers.DivisorTotient
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2206_10355.NielsenLemma

/-!
# Main Theorems on Deaconescu's Conjecture

This module formalizes Theorems 1.1, 1.2, and 1.3 (together with Yip's lower bound for
Schemmel's totient $S_2(n)$ on odd integers) from Elchin Hasanalizade, *On a conjecture of
Deaconescu* (`arXiv:2206.10355`).

## Main declarations

- `theorem_1_1`: every Deaconescu number is odd, squarefree, and has at least $7$ distinct prime
  factors.
- `theorem_1_2`: doubly exponential upper bounds $n < 2^{2^K + K} - 2^{2^{K-1} + K}$ and
  $n < 2^{2^{K+1}}$ for any Deaconescu number $n$ with $K = \omega(n)$ distinct prime factors.
- `yip_unitShiftTotient_lower_bound`: Yip's lower bound
  $S_2(n) \ge c n / (\log \log (3 n))^2$ for all odd $n \in \mathbb{N}$.
- `theorem_1_3`: finiteness of Deaconescu numbers $n$ satisfying $\phi(n) \mid P(S_2(n))$ for any
  monic polynomial $P \in \mathbb{Z}[X]$ with $\deg P \ge 1$.
- `theorem_1_3_monic_witness`: non-vacuity check verifying all hypotheses of `theorem_1_3` and
  the divisibility condition on a prime witness.

## Source correspondence

- `main.tex` (`arXiv:2206.10355`, Sections 1 and 3):
  - Theorem 1.1: `theorem_1_1`.
  - Theorem 1.2: `theorem_1_2`.
  - Section 3 lower bound on $S_2(n)$: `yip_unitShiftTotient_lower_bound`.
  - Theorem 1.3: `theorem_1_3`.

## Formalization Notes

None for the results in this module. See `README.md#formalization-notes` for Section 2 notes.
-/

public section

namespace Papers.arxiv_2206_10355

open scoped Polynomial

section SquarefreeHelpers

private lemma prod_le_prod_nonneg {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a t))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      (le_trans (hf a (Finset.mem_insert_self a t)) (hfg a (Finset.mem_insert_self a t)))

private lemma prod_le_prod_nat {ι : Type*} (s : Finset ι) {f g : ι → ℕ}
    (hle : ∀ i ∈ s, f i ≤ g i) : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact Nat.mul_le_mul (hle a (Finset.mem_insert_self a t))
      (ih fun i hi ↦ hle i (Finset.mem_insert_of_mem hi))

private lemma prod_lt_prod_nat {ι : Type*} (s : Finset ι) {f g : ι → ℕ}
    (hf : ∀ i ∈ s, 0 < f i) (hle : ∀ i ∈ s, f i ≤ g i) (hlt : ∃ i ∈ s, f i < g i) :
    ∏ i ∈ s, f i < ∏ i ∈ s, g i := by
  classical
  rcases hlt with ⟨i₀, hi₀, hlt₀⟩
  rw [← Finset.mul_prod_erase s f hi₀, ← Finset.mul_prod_erase s g hi₀]
  have hpos_g : 0 < ∏ j ∈ s.erase i₀, g j :=
    Finset.prod_pos fun j hj ↦
      lt_of_lt_of_le (hf j (Finset.mem_of_mem_erase hj)) (hle j (Finset.mem_of_mem_erase hj))
  have hle_e : ∏ j ∈ s.erase i₀, f j ≤ ∏ j ∈ s.erase i₀, g j :=
    prod_le_prod_nat _ fun j hj ↦ hle j (Finset.mem_of_mem_erase hj)
  calc f i₀ * ∏ j ∈ s.erase i₀, f j
      ≤ f i₀ * ∏ j ∈ s.erase i₀, g j := Nat.mul_le_mul_left _ hle_e
    _ < g i₀ * ∏ j ∈ s.erase i₀, g j := Nat.mul_lt_mul_of_pos_right hlt₀ hpos_g

private lemma prod_fin_eq_head_mul {α : Type*} [CommMonoid α] {K m : ℕ} (h : K = m + 1)
    (f : Fin K → α) :
    (∏ j : Fin K, f j) = f ⟨0, by omega⟩ * ∏ j : Fin m, f ⟨j.1 + 1, by omega⟩ := by
  subst h
  rw [Fin.prod_univ_succ]
  rfl

private lemma prod_fin_eq_init_mul_last {α : Type*} [CommMonoid α] {K k : ℕ} (h : K = k + 1)
    (f : Fin K → α) :
    (∏ j : Fin K, f j) = (∏ j : Fin k, f ⟨j.1, by omega⟩) * f ⟨k, by omega⟩ := by
  subst h
  rw [Fin.prod_univ_castSucc]
  rfl

private lemma int_modeq_sum {ι : Type*} (s : Finset ι) {f g : ι → ℤ} {m : ℤ}
    (h : ∀ i ∈ s, f i ≡ g i [ZMOD m]) :
    (∑ i ∈ s, f i) ≡ (∑ i ∈ s, g i) [ZMOD m] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- For nonzero squarefree `n`, every prime factor has exponent `1` in `n.factorization`. -/
private lemma factorization_eq_one_of_squarefree {n p : ℕ} (hn : n ≠ 0) (hsf : Squarefree n)
    (hp : p ∈ n.primeFactors) : n.factorization p = 1 := by
  have hle : n.factorization p ≤ 1 := (Nat.squarefree_iff_factorization_le_one hn).mp hsf p
  have hpos : 0 < n.factorization p :=
    Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hp) hn
      (Nat.dvd_of_mem_primeFactors hp)
  omega

/-- Product of prime factors equals `n` for nonzero squarefree `n`. -/
private lemma prod_primeFactors_eq_self_of_squarefree {n : ℕ} (hn : n ≠ 0) (hsf : Squarefree n) :
    ∏ p ∈ n.primeFactors, p = n := by
  conv_rhs => rw [Nat.prod_primeFactors_pow_factorization hn]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  rw [factorization_eq_one_of_squarefree hn hsf hp, pow_one]

/-- For nonzero squarefree `n`, `n.totient = ∏ p ∈ n.primeFactors, (p - 1)`. -/
private lemma totient_eq_prod_sub_one_of_squarefree {n : ℕ} (hn : n ≠ 0) (hsf : Squarefree n) :
    n.totient = ∏ p ∈ n.primeFactors, (p - 1) := by
  rw [Nat.totient_eq_prod_factorization hn, Finsupp.prod, Nat.support_factorization]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  rw [factorization_eq_one_of_squarefree hn hsf hp, Nat.sub_self, pow_zero, one_mul]

/-- For nonzero squarefree `n`, `n.unitShiftTotient = ∏ p ∈ n.primeFactors, (p - 2)`. -/
private lemma unitShiftTotient_eq_prod_sub_two_of_squarefree {n : ℕ} (hn : n ≠ 0)
    (hsf : Squarefree n) : n.unitShiftTotient = ∏ p ∈ n.primeFactors, (p - 2) := by
  rw [Nat.unitShiftTotient_eq_prod_factorization hn, Finsupp.prod, Nat.support_factorization]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  rw [factorization_eq_one_of_squarefree hn hsf hp, Nat.sub_self, pow_zero, one_mul]

end SquarefreeHelpers

section Theorem1_1

private lemma one_le_prime_ratio {a : ℕ} (ha : 3 ≤ a) :
    1 ≤ ((a : ℝ) - 1) / ((a : ℝ) - 2) := by
  have ha2 : (0 : ℝ) < (a : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
    linarith
  rw [one_le_div ha2]
  linarith

private lemma prime_ratio_anti {a b : ℕ} (ha : 3 ≤ a) (hab : a ≤ b) :
    ((b : ℝ) - 1) / ((b : ℝ) - 2) ≤ ((a : ℝ) - 1) / ((a : ℝ) - 2) := by
  have ha3 : (3 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have hab_r : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
  have ha2 : (0 : ℝ) < (a : ℝ) - 2 := by linarith
  have hb2 : (0 : ℝ) < (b : ℝ) - 2 := by linarith
  rw [div_le_div_iff₀ hb2 ha2]
  nlinarith

private lemma prod_fin_le_of_le {k m : ℕ} (hkm : k ≤ m) {f : ℕ → ℝ}
    (hf : ∀ i < m, 1 ≤ f i) : ∏ j : Fin k, f j.1 ≤ ∏ j : Fin m, f j.1 := by
  induction m, hkm using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    rw [Fin.prod_univ_castSucc]
    have ih' := ih (fun i hi ↦ hf i (lt_trans hi (Nat.lt_succ_self m)))
    have hnn : 0 ≤ ∏ j : Fin m, f j.1 :=
      Finset.prod_nonneg fun j _ ↦ le_trans zero_le_one (hf j.1 (lt_trans j.2 (Nat.lt_succ_self m)))
    calc ∏ j : Fin k, f j.1
        ≤ ∏ j : Fin m, f j.1 := ih'
      _ = (∏ j : Fin m, f j.1) * 1 := (mul_one _).symm
      _ ≤ (∏ j : Fin m, f j.1) * f m := mul_le_mul_of_nonneg_left (hf m (Nat.lt_succ_self m)) hnn

private lemma mod_three_prod_eq_one {s : Finset ℕ} (f : ℕ → ℕ) (hs : ∀ r ∈ s, f r % 3 = 1) :
    (∏ r ∈ s, f r) % 3 = 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Nat.mul_mod, hs a (Finset.mem_insert_self a t),
      ih (fun r hr ↦ hs r (Finset.mem_insert_of_mem hr))]

/-- Theorem 1.1: Every Deaconescu number $n$ is odd, squarefree, and has at least $7$ distinct
prime factors. -/
theorem theorem_1_1 {n : ℕ} (hn : IsDeaconescuNumber n) :
    Odd n ∧ Squarefree n ∧ 7 ≤ n.primeFactors.card := by
  obtain ⟨M, hM3, hoddM, hmem⟩ := exists_three_le_mem_deaconescuSet_of_isDeaconescuNumber hn
  obtain ⟨hn2, hnp, _⟩ := isDeaconescuNumber_iff.mp hn
  obtain ⟨_, hMeq⟩ := mem_deaconescuSet.mp hmem
  have hn_gt2 : 2 < n := lt_of_le_of_ne hn2 fun h ↦ hnp (h ▸ Nat.prime_two)
  obtain ⟨_, hoddψ⟩ := odd_of_mem_deaconescuSet hn_gt2 hmem
  have hodd : Odd n := Nat.unitShiftTotient_pos_iff.mp hoddψ.pos
  have hsf : Squarefree n := by
    rw [Nat.squarefree_iff_factorization_le_one (by omega : n ≠ 0)]
    intro p
    by_contra hp_gt1
    have hp_ge2 : 2 ≤ n.factorization p := by omega
    have hp_mem : p ∈ n.primeFactors :=
      Nat.support_factorization n ▸ Finsupp.mem_support_iff.mpr (by omega)
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    set k := n.factorization p
    set m := n / p ^ k
    have hn_eq : p ^ k * m = n := Nat.ordProj_mul_ordCompl_eq_self n p
    have hcop_m : (p ^ k).Coprime m :=
      Nat.Coprime.pow_left k (Nat.coprime_ordCompl hpp (by omega))
    have hp_dvd_pow : p ∣ p ^ (k - 1) := dvd_pow_self p (by omega)
    have h_dvd_tot : p ∣ n.totient := by
      rw [← hn_eq, Nat.totient_mul hcop_m, Nat.totient_prime_pow hpp (by omega : 0 < k)]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hp_dvd_pow (p - 1)) m.totient
    have h_dvd_shift : p ∣ n.unitShiftTotient := by
      rw [← hn_eq, Nat.unitShiftTotient_mul hcop_m,
        Nat.unitShiftTotient_prime_pow hpp (by omega : 0 < k)]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hp_dvd_pow (p - 2)) m.unitShiftTotient
    have h_dvd_sub : p ∣ n.totient - 1 := by
      rw [← hMeq]
      exact dvd_mul_of_dvd_right h_dvd_shift M
    have h_tot_pos : 1 ≤ n.totient := Nat.totient_pos.mpr (by omega)
    have h_dvd_one : p ∣ n.totient - (n.totient - 1) := Nat.dvd_sub h_dvd_tot h_dvd_sub
    rw [show n.totient - (n.totient - 1) = 1 by omega] at h_dvd_one
    exact hpp.not_dvd_one h_dvd_one
  refine ⟨hodd, hsf, ?_⟩
  have hodd_pf : ∀ q ∈ n.primeFactors, 3 ≤ q ∧ Odd q := by
    intro q hq
    have hqp := Nat.prime_of_mem_primeFactors hq
    have hq_dvd := Nat.dvd_of_mem_primeFactors hq
    have hq_odd : Odd q := hodd.of_dvd_nat hq_dvd
    have hq2 := hqp.two_le
    have hq_ne2 : q ≠ 2 := fun h2 ↦
      (Nat.not_even_iff_odd.mpr hq_odd) (h2 ▸ even_iff_two_dvd.mpr dvd_rfl)
    obtain ⟨t, ht⟩ := hq_odd
    exact ⟨by omega, ⟨t, ht⟩⟩
  have h_tot_ratio :=
    (three_le_and_lt_totient_div_unitShiftTotient hn_gt2 (by omega : 1 < M) hmem).2
  set K := n.primeFactors.card
  let p : Fin K → ℕ := fun j ↦ n.primeFactors.orderEmbOfFin rfl j
  have hp_mem : ∀ j : Fin K, p j ∈ n.primeFactors := fun j ↦
    n.primeFactors.orderEmbOfFin_mem rfl j
  have hp_mono : StrictMono p := (n.primeFactors.orderEmbOfFin rfl).strictMono
  have h_ratio_prod :
      (n.totient : ℝ) / (n.unitShiftTotient : ℝ) =
        ∏ j : Fin K, ((p j : ℝ) - 1) / ((p j : ℝ) - 2) := by
    have hdiv := Nat.cast_unitShiftTotient_div_totient (R := ℝ) (by omega : n ≠ 0)
    have hinv : (n.totient : ℝ) / (n.unitShiftTotient : ℝ) =
        ∏ q ∈ n.primeFactors, ((q : ℝ) - 1) / ((q : ℝ) - 2) := by
      calc (n.totient : ℝ) / (n.unitShiftTotient : ℝ)
          = ((n.unitShiftTotient : ℝ) / (n.totient : ℝ))⁻¹ := (inv_div _ _).symm
        _ = (∏ q ∈ n.primeFactors, ((q : ℝ) - 2) / ((q : ℝ) - 1))⁻¹ := by rw [hdiv]
        _ = ∏ q ∈ n.primeFactors, (((q : ℝ) - 2) / ((q : ℝ) - 1))⁻¹ := by
            rw [← Finset.prod_inv_distrib]
        _ = ∏ q ∈ n.primeFactors, ((q : ℝ) - 1) / ((q : ℝ) - 2) := by
          refine Finset.prod_congr rfl fun q _ ↦ ?_
          rw [inv_div]
    rw [hinv]
    have hmap : Finset.map (n.primeFactors.orderEmbOfFin rfl).toEmbedding Finset.univ =
        n.primeFactors := n.primeFactors.map_orderEmbOfFin_univ rfl
    conv_lhs => rw [← hmap]
    rw [Finset.prod_map]
    rfl
  by_contra hK_lt7
  have hK_le6 : K ≤ 6 := by omega
  by_cases h3 : 3 ∈ n.primeFactors
  · have h_mod1 : ∀ q ∈ n.primeFactors, q ≠ 3 → q % 3 = 1 := by
      intro q hq hq3
      have hqp := Nat.prime_of_mem_primeFactors hq
      have hndvd : ¬ 3 ∣ q := fun hdvd ↦
        hq3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hqp).mp hdvd).symm
      have h12 : q % 3 = 1 ∨ q % 3 = 2 := by omega
      rcases h12 with hq1 | hq2
      · exact hq1
      · exfalso
        have hq5 : 5 ≤ q := by
          have := hodd_pf q hq
          omega
        have h3_dvd_sub : 3 ∣ q - 2 := by omega
        have h_sub_dvd_ψ : q - 2 ∣ n.unitShiftTotient := by
          rw [unitShiftTotient_eq_prod_sub_two_of_squarefree (by omega) hsf]
          exact Finset.dvd_prod_of_mem _ hq
        have h3_dvd_ψ : 3 ∣ n.unitShiftTotient := h3_dvd_sub.trans h_sub_dvd_ψ
        have h3_dvd_sub1 : 3 ∣ n.totient - 1 := by
          rw [← hMeq]
          exact dvd_mul_of_dvd_right h3_dvd_ψ M
        have h_tot_pos : 1 ≤ n.totient := Nat.totient_pos.mpr (by omega)
        have h_tot_mod : n.totient % 3 = 1 := by omega
        have h_no_mod1 : ∀ r ∈ n.primeFactors, r % 3 ≠ 1 := by
          intro r hr hr1
          have hr_ge3 : 3 ≤ r := (hodd_pf r hr).1
          have h3_dvd_r1 : 3 ∣ r - 1 := by omega
          have h_r1_dvd_tot : r - 1 ∣ n.totient := by
            rw [totient_eq_prod_sub_one_of_squarefree (by omega) hsf]
            exact Finset.dvd_prod_of_mem _ hr
          have h3_dvd_tot : 3 ∣ n.totient := h3_dvd_r1.trans h_r1_dvd_tot
          omega
        have h_erase_mod1 : ∀ r ∈ n.primeFactors.erase 3, (r - 1) % 3 = 1 := by
          intro r hr
          have hr_mem : r ∈ n.primeFactors := Finset.mem_of_mem_erase hr
          have hr_ne3 : r ≠ 3 := Finset.ne_of_mem_erase hr
          have hrp := Nat.prime_of_mem_primeFactors hr_mem
          have hr_ge3 : 3 ≤ r := (hodd_pf r hr_mem).1
          have hnd : ¬ 3 ∣ r := fun hd ↦
            hr_ne3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hrp).mp hd).symm
          have hnm1 := h_no_mod1 r hr_mem
          omega
        have h_tot_eq : n.totient = 2 * ∏ r ∈ n.primeFactors.erase 3, (r - 1) := by
          rw [totient_eq_prod_sub_one_of_squarefree (by omega) hsf,
            ← Finset.mul_prod_erase n.primeFactors (fun r ↦ r - 1) h3]
        have h_prod_m := mod_three_prod_eq_one (fun r ↦ r - 1) h_erase_mod1
        rw [h_tot_eq, Nat.mul_mod, h_prod_m] at h_tot_mod
        omega
    have hK_ge2 : 2 ≤ K := by
      by_contra hK_lt2
      have hK_le1 : K ≤ 1 := by omega
      have hK_pos : 0 < K := Finset.card_pos.mpr ⟨3, h3⟩
      have hK1 : n.primeFactors.card = 1 := by omega
      obtain ⟨q, hq⟩ := Finset.card_eq_one.mp hK1
      have hq3 : q = 3 := by
        have : 3 ∈ ({q} : Finset ℕ) := hq ▸ h3
        exact (Finset.mem_singleton.mp this).symm
      have hn3 : n = 3 := by
        rw [← prod_primeFactors_eq_self_of_squarefree (by omega) hsf, hq, hq3,
          Finset.prod_singleton]
      exact hnp (hn3 ▸ Nat.prime_three)
    have hp0_eq : p ⟨0, by omega⟩ = 3 := by
      dsimp [p]
      rw [Finset.orderEmbOfFin_zero]
      exact le_antisymm (Finset.min'_le n.primeFactors 3 h3)
        (hodd_pf _ (Finset.min'_mem n.primeFactors ⟨3, h3⟩)).1
    have hp1_ne3 : p ⟨1, by omega⟩ ≠ 3 := by
      have := hp_mono (Fin.mk_lt_mk.mpr (by omega : 0 < 1) :
        (⟨0, by omega⟩ : Fin K) < ⟨1, by omega⟩)
      omega
    have h3_dvd_tot : 3 ∣ n.totient := by
      have h1 := h_mod1 (p ⟨1, by omega⟩) (hp_mem ⟨1, by omega⟩) hp1_ne3
      have hge := (hodd_pf (p ⟨1, by omega⟩) (hp_mem ⟨1, by omega⟩)).1
      have h3_dvd_p1 : 3 ∣ p ⟨1, by omega⟩ - 1 := by omega
      rw [totient_eq_prod_sub_one_of_squarefree (by omega) hsf]
      exact h3_dvd_p1.trans (Finset.dvd_prod_of_mem _ (hp_mem ⟨1, by omega⟩))
    have hM5 : 5 ≤ M := by
      have h_tot_pos : 1 ≤ n.totient := Nat.totient_pos.mpr (by omega)
      have h3_ndvd_sub : ¬ 3 ∣ n.totient - 1 := by omega
      have h3_ndvd_M : ¬ 3 ∣ M := fun hd ↦ h3_ndvd_sub (hMeq ▸ dvd_mul_of_dvd_left hd _)
      obtain ⟨t, ht⟩ := hoddM
      omega
    have hp_lb : ∀ (j : ℕ) (hj : j + 1 < K), 7 + 6 * j ≤ p ⟨j + 1, hj⟩ := by
      intro j
      induction j with
      | zero =>
        intro hj
        change 7 ≤ p ⟨1, hj⟩
        have hmem1 := hp_mem ⟨1, hj⟩
        have hge3 := (hodd_pf _ hmem1).1
        have hodd1 := (hodd_pf _ hmem1).2
        have hm3 := h_mod1 _ hmem1 (by have := hp_mono (Fin.mk_lt_mk.mpr (by omega : 0 < 1) :
          (⟨0, by omega⟩ : Fin K) < ⟨1, hj⟩); omega)
        obtain ⟨t, ht⟩ := hodd1
        omega
      | succ j ih =>
        intro hj
        change 7 + 6 * (j + 1) ≤ p ⟨j + 2, hj⟩
        have hj' : j + 1 < K := by omega
        have h_prev := ih hj'
        have hmem_s := hp_mem ⟨j + 2, hj⟩
        have hodd_s := (hodd_pf _ hmem_s).2
        have hlt := hp_mono (Fin.mk_lt_mk.mpr (by omega : j + 1 < j + 2) :
          (⟨j + 1, hj'⟩ : Fin K) < ⟨j + 2, hj⟩)
        have hm3 := h_mod1 _ hmem_s (by omega)
        obtain ⟨t, ht⟩ := hodd_s
        have hm6 : p ⟨j + 2, hj⟩ % 6 = 1 := by omega
        have hdiv6 : p ⟨j + 2, hj⟩ = 6 * (p ⟨j + 2, hj⟩ / 6) + 1 := by omega
        omega
    obtain ⟨m, hm_eq⟩ : ∃ m, K = m + 1 := ⟨K - 1, by omega⟩
    have hm_le5 : m ≤ 5 := by omega
    have h_ub : ∏ j : Fin K, ((p j : ℝ) - 1) / ((p j : ℝ) - 2) ≤
        2 * ∏ j : Fin 5, ((7 + 6 * (j.1 : ℝ)) - 1) / ((7 + 6 * (j.1 : ℝ)) - 2) := by
      have h_split :
          (∏ j : Fin K, ((p j : ℝ) - 1) / ((p j : ℝ) - 2)) =
            2 * ∏ j : Fin m, ((p ⟨j.1 + 1, by omega⟩ : ℝ) - 1) /
              ((p ⟨j.1 + 1, by omega⟩ : ℝ) - 2) := by
        rw [prod_fin_eq_head_mul hm_eq]
        have h0 : p ⟨0, by omega⟩ = 3 := hp0_eq
        rw [h0]
        norm_num
      rw [h_split]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      have h_term : ∀ j : Fin m,
          ((p ⟨j.1 + 1, by omega⟩ : ℝ) - 1) / ((p ⟨j.1 + 1, by omega⟩ : ℝ) - 2) ≤
            ((7 + 6 * (j.1 : ℕ) : ℝ) - 1) / ((7 + 6 * (j.1 : ℕ) : ℝ) - 2) := by
        intro j
        have h1 : 3 ≤ 7 + 6 * j.1 := by omega
        have h2 : 7 + 6 * j.1 ≤ p ⟨j.1 + 1, by omega⟩ := hp_lb j.1 (by omega)
        exact_mod_cast prime_ratio_anti h1 h2
      have h_le_m :
          ∏ j : Fin m, ((p ⟨j.1 + 1, by omega⟩ : ℝ) - 1) /
              ((p ⟨j.1 + 1, by omega⟩ : ℝ) - 2) ≤
            ∏ j : Fin m, ((7 + 6 * (j.1 : ℕ) : ℝ) - 1) /
              ((7 + 6 * (j.1 : ℕ) : ℝ) - 2) :=
        prod_le_prod_nonneg Finset.univ
          (fun j _ ↦ by linarith [one_le_prime_ratio (hodd_pf _ (hp_mem ⟨j.1 + 1, by omega⟩)).1])
          (fun j _ ↦ h_term j)
      have h_le_5 :
          ∏ j : Fin m, ((7 + 6 * (j.1 : ℕ) : ℝ) - 1) /
              ((7 + 6 * (j.1 : ℕ) : ℝ) - 2) ≤
            ∏ j : Fin 5, ((7 + 6 * (j.1 : ℕ) : ℝ) - 1) /
              ((7 + 6 * (j.1 : ℕ) : ℝ) - 2) := by
        simpa using prod_fin_le_of_le hm_le5 (f := fun i : ℕ ↦
          ((7 + 6 * (i : ℝ)) - 1) / ((7 + 6 * (i : ℝ)) - 2))
          fun i _ ↦ by
            have := one_le_prime_ratio (a := 7 + 6 * i) (by omega)
            push_cast at this
            exact this
      calc ∏ j : Fin m, ((p ⟨j.1 + 1, by omega⟩ : ℝ) - 1) /
              ((p ⟨j.1 + 1, by omega⟩ : ℝ) - 2)
          ≤ ∏ j : Fin m, ((7 + 6 * (j.1 : ℕ) : ℝ) - 1) /
              ((7 + 6 * (j.1 : ℕ) : ℝ) - 2) := h_le_m
        _ ≤ ∏ j : Fin 5, ((7 + 6 * (j.1 : ℕ) : ℝ) - 1) /
              ((7 + 6 * (j.1 : ℕ) : ℝ) - 2) := h_le_5
        _ = ∏ j : Fin 5, ((7 + 6 * (j.1 : ℝ)) - 1) / ((7 + 6 * (j.1 : ℝ)) - 2) := by
            refine Finset.prod_congr rfl fun j _ ↦ ?_
            rfl
    have h_num : 2 * ∏ j : Fin 5, ((7 + 6 * (j.1 : ℝ)) - 1) / ((7 + 6 * (j.1 : ℝ)) - 2) < 5 := by
      rw [Fin.prod_univ_five]
      norm_num
    have hM_r : (5 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM5
    linarith [h_tot_ratio, h_ratio_prod, h_ub, h_num, hM_r]
  · have hp_ge5 : ∀ j : Fin K, 5 ≤ p j ∧ Odd (p j) := by
      intro j
      have hmem_j := hp_mem j
      have hjp := Nat.prime_of_mem_primeFactors hmem_j
      have hodd_j := (hodd_pf (p j) hmem_j).2
      have hj_ge3 := (hodd_pf (p j) hmem_j).1
      have hj_ne3 : p j ≠ 3 := fun h ↦ h3 (h ▸ hmem_j)
      obtain ⟨t, ht⟩ := hodd_j
      exact ⟨by omega, ⟨t, ht⟩⟩
    have hp_lb : ∀ (j : ℕ) (hj : j < K), 5 + 2 * j ≤ p ⟨j, hj⟩ := by
      intro j
      induction j with
      | zero => intro hj; exact (hp_ge5 ⟨0, hj⟩).1
      | succ j ih =>
        intro hj
        have hprev := ih (by omega)
        have hlt := hp_mono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self j) :
          (⟨j, by omega⟩ : Fin K) < ⟨j + 1, hj⟩)
        obtain ⟨t1, ht1⟩ := (hp_ge5 ⟨j, by omega⟩).2
        obtain ⟨t2, ht2⟩ := (hp_ge5 ⟨j + 1, hj⟩).2
        omega
    have h_ub : ∏ j : Fin K, ((p j : ℝ) - 1) / ((p j : ℝ) - 2) ≤
        ∏ j : Fin 6, ((5 + 2 * (j.1 : ℝ)) - 1) / ((5 + 2 * (j.1 : ℝ)) - 2) := by
      have h_term : ∀ j : Fin K,
          ((p j : ℝ) - 1) / ((p j : ℝ) - 2) ≤
            ((5 + 2 * (j.1 : ℕ) : ℝ) - 1) / ((5 + 2 * (j.1 : ℕ) : ℝ) - 2) := by
        intro j
        exact_mod_cast prime_ratio_anti (by omega : 3 ≤ 5 + 2 * j.1) (hp_lb j.1 j.2)
      have h_le_K :
          ∏ j : Fin K, ((p j : ℝ) - 1) / ((p j : ℝ) - 2) ≤
            ∏ j : Fin K, ((5 + 2 * (j.1 : ℕ) : ℝ) - 1) / ((5 + 2 * (j.1 : ℕ) : ℝ) - 2) :=
        prod_le_prod_nonneg Finset.univ
          (fun j _ ↦ by linarith [one_le_prime_ratio (hodd_pf _ (hp_mem j)).1])
          (fun j _ ↦ h_term j)
      have h_le_6 :
          ∏ j : Fin K, ((5 + 2 * (j.1 : ℕ) : ℝ) - 1) / ((5 + 2 * (j.1 : ℕ) : ℝ) - 2) ≤
            ∏ j : Fin 6, ((5 + 2 * (j.1 : ℕ) : ℝ) - 1) / ((5 + 2 * (j.1 : ℕ) : ℝ) - 2) := by
        simpa using prod_fin_le_of_le hK_le6 (f := fun i : ℕ ↦
          ((5 + 2 * (i : ℝ)) - 1) / ((5 + 2 * (i : ℝ)) - 2))
          fun i _ ↦ by
            have := one_le_prime_ratio (a := 5 + 2 * i) (by omega)
            push_cast at this
            exact this
      calc ∏ j : Fin K, ((p j : ℝ) - 1) / ((p j : ℝ) - 2)
          ≤ ∏ j : Fin K, ((5 + 2 * (j.1 : ℕ) : ℝ) - 1) /
              ((5 + 2 * (j.1 : ℕ) : ℝ) - 2) := h_le_K
        _ ≤ ∏ j : Fin 6, ((5 + 2 * (j.1 : ℕ) : ℝ) - 1) /
              ((5 + 2 * (j.1 : ℕ) : ℝ) - 2) := h_le_6
        _ = ∏ j : Fin 6, ((5 + 2 * (j.1 : ℝ)) - 1) / ((5 + 2 * (j.1 : ℝ)) - 2) := by
            refine Finset.prod_congr rfl fun j _ ↦ ?_
            rfl
    have h_num : ∏ j : Fin 6, ((5 + 2 * (j.1 : ℝ)) - 1) / ((5 + 2 * (j.1 : ℝ)) - 2) < 3 := by
      rw [Fin.prod_univ_six]
      norm_num
    have hM_r : (3 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM3
    linarith [h_tot_ratio, h_ratio_prod, h_ub, h_num, hM_r]

end Theorem1_1

section Theorem1_2

private lemma nat_lt_two_pow (k : ℕ) : k < 2 ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    rw [pow_succ, mul_two]
    omega

/-- Theorem 1.2: Every Deaconescu number $n$ with $K = \omega(n)$ distinct prime factors
satisfies $n < 2^{2^K + K} - 2^{2^{K-1} + K}$ and $n < 2^{2^{K+1}}$. -/
theorem theorem_1_2 {n : ℕ} (hn : IsDeaconescuNumber n) :
    let K := n.primeFactors.card
    n < 2 ^ (2 ^ K + K) - 2 ^ (2 ^ (K - 1) + K) ∧ n < 2 ^ (2 ^ (K + 1)) := by
  intro K
  obtain ⟨hodd, hsf, hK7⟩ := theorem_1_1 hn
  obtain ⟨M, hM3, _, hmem⟩ := exists_three_le_mem_deaconescuSet_of_isDeaconescuNumber hn
  obtain ⟨hn2, hnp, _⟩ := isDeaconescuNumber_iff.mp hn
  obtain ⟨_, hMeq⟩ := mem_deaconescuSet.mp hmem
  have hn_gt2 : 2 < n := lt_of_le_of_ne hn2 fun h ↦ hnp (h ▸ Nat.prime_two)
  have hoddψ := (odd_of_mem_deaconescuSet hn_gt2 hmem).2
  let p : Fin K → ℕ := fun j ↦ n.primeFactors.orderEmbOfFin rfl j
  let x : Fin K → ℕ := fun j ↦ p j - 1
  have hp_mem : ∀ j : Fin K, p j ∈ n.primeFactors := fun j ↦
    n.primeFactors.orderEmbOfFin_mem rfl j
  have hp_ge3 : ∀ j : Fin K, 3 ≤ p j := fun j ↦ by
    have hqp := Nat.prime_of_mem_primeFactors (hp_mem j)
    have hq_odd := hodd.of_dvd_nat (Nat.dvd_of_mem_primeFactors (hp_mem j))
    have hq2 := hqp.two_le
    obtain ⟨t, ht⟩ := hq_odd
    omega
  have hx_ge2 : ∀ j : Fin K, 2 ≤ x j := fun j ↦ by have := hp_ge3 j; dsimp [x]; omega
  have hx_gt1 : ∀ j : Fin K, 1 < x j := fun j ↦ by have := hx_ge2 j; omega
  have hmono : StrictMono x := fun i j hij ↦ by
    have hlt : p i < p j := (n.primeFactors.orderEmbOfFin rfl).strictMono hij
    have hi3 := hp_ge3 i
    have hj3 := hp_ge3 j
    dsimp [x]
    omega
  have hmap : Finset.map (n.primeFactors.orderEmbOfFin rfl).toEmbedding Finset.univ =
      n.primeFactors := n.primeFactors.map_orderEmbOfFin_univ rfl
  have hn_prod : n = ∏ j : Fin K, p j := by
    rw [← prod_primeFactors_eq_self_of_squarefree (by omega : n ≠ 0) hsf, ← hmap, Finset.prod_map]
    rfl
  have hφ_prod : n.totient = ∏ j : Fin K, x j := by
    rw [totient_eq_prod_sub_one_of_squarefree (by omega : n ≠ 0) hsf, ← hmap, Finset.prod_map]
    rfl
  have h_prod_real :
      (∏ j : Fin K, (1 - 1 / (x j : ℝ))) = (n.unitShiftTotient : ℝ) / (n.totient : ℝ) := by
    rw [Nat.cast_unitShiftTotient_div_totient (by omega : n ≠ 0), ← hmap, Finset.prod_map]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    change 1 - 1 / (x j : ℝ) = ((p j : ℝ) - 2) / ((p j : ℝ) - 1)
    have hj3 := hp_ge3 j
    have hx_r : (x j : ℝ) = (p j : ℝ) - 1 := by
      dsimp [x]; rw [Nat.cast_sub (by omega : 1 ≤ p j), Nat.cast_one]
    have hp1_ne : (p j : ℝ) - 1 ≠ 0 := by
      have : (3 : ℝ) ≤ (p j : ℝ) := by exact_mod_cast hj3
      linarith
    rw [hx_r]
    field_simp
    ring
  have hφ_pos : 0 < n.totient := Nat.totient_pos.mpr (by omega)
  have hlo : (∏ j : Fin K, (1 - 1 / (x j : ℝ))) ≤ (1 : ℝ) / (M : ℝ) := by
    rw [h_prod_real, div_le_div_iff₀ (Nat.cast_pos.mpr hφ_pos) (Nat.cast_pos.mpr (by omega))]
    have h_nat : n.unitShiftTotient * M ≤ 1 * n.totient := by
      rw [one_mul, mul_comm, hMeq]
      exact Nat.sub_le n.totient 1
    exact_mod_cast h_nat
  have hhi : (1 : ℝ) / (M : ℝ) <
      ∏ j : Fin (K - 1), (1 - 1 / (x ⟨j.1, by omega⟩ : ℝ)) := by
    have hK1 : K = (K - 1) + 1 := by omega
    have h_split :
        (∏ j : Fin K, (1 - 1 / (x j : ℝ))) =
          (∏ j : Fin (K - 1), (1 - 1 / (x ⟨j.1, by omega⟩ : ℝ))) *
            (1 - 1 / (x ⟨K - 1, by omega⟩ : ℝ)) :=
      prod_fin_eq_init_mul_last hK1 _
    have h_split_φ : n.totient =
        (∏ j : Fin (K - 1), x ⟨j.1, by omega⟩) * x ⟨K - 1, by omega⟩ := by
      rw [hφ_prod]
      exact prod_fin_eq_init_mul_last hK1 x
    have h_pref_ge2 : 2 ≤ ∏ j : Fin (K - 1), x ⟨j.1, by omega⟩ := by
      have h1 : 1 ≤ K - 1 := by omega
      have h2 : ∏ _j : Fin (K - 1), 2 ≤ ∏ j : Fin (K - 1), x ⟨j.1, by omega⟩ :=
        prod_le_prod_nat Finset.univ fun j _ ↦ hx_ge2 _
      have h3 : 2 ≤ ∏ _j : Fin (K - 1), 2 := by
        rw [Finset.prod_const, Finset.card_fin]
        calc 2 = 2 ^ 1 := (pow_one 2).symm
          _ ≤ 2 ^ (K - 1) := Nat.pow_le_pow_right (by omega) h1
      exact h3.trans h2
    set x_last := x ⟨K - 1, by omega⟩
    have hx_last_ge2 : 2 ≤ x_last := hx_ge2 ⟨K - 1, by omega⟩
    have h_x_lt_φ : x_last < n.totient := by
      rw [h_split_φ]
      nlinarith
    have h_mul_gt : n.totient * (x_last - 1) < (n.totient - 1) * x_last := by
      zify [hφ_pos, show 1 ≤ x_last by omega]
      linarith [show (x_last : ℤ) < (n.totient : ℤ) from by exact_mod_cast h_x_lt_φ]
    have h_nat_gt : n.totient * (x_last - 1) < M * n.unitShiftTotient * x_last := by
      simpa [hMeq] using h_mul_gt
    have hx_last_r_pos : (0 : ℝ) < (x_last : ℝ) := by exact_mod_cast (by omega : 0 < x_last)
    have h_fac_pos : 0 < 1 - 1 / (x_last : ℝ) := by
      rw [sub_pos, div_lt_one hx_last_r_pos]
      exact_mod_cast hx_gt1 ⟨K - 1, by omega⟩
    have h_cross_r :
        (1 : ℝ) * (1 - 1 / (x_last : ℝ)) <
          (M : ℝ) * ((n.unitShiftTotient : ℝ) / (n.totient : ℝ)) := by
      have h1 : (1 - 1 / (x_last : ℝ)) = ((x_last : ℝ) - 1) / (x_last : ℝ) := by
        field_simp
      rw [one_mul, h1, div_lt_iff₀ hx_last_r_pos]
      have h2 : ((x_last : ℝ) - 1) * (n.totient : ℝ) <
          (M : ℝ) * (n.unitShiftTotient : ℝ) * (x_last : ℝ) := by
        have h_cast : (((n.totient * (x_last - 1) : ℕ) : ℝ)) <
            (((M * n.unitShiftTotient * x_last : ℕ) : ℝ)) := Nat.cast_lt.mpr h_nat_gt
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ x_last),
          Nat.cast_one] at h_cast
        linarith
      have hM_eq : (M : ℝ) * ((n.unitShiftTotient : ℝ) / (n.totient : ℝ)) * (x_last : ℝ) =
          ((M : ℝ) * (n.unitShiftTotient : ℝ) * (x_last : ℝ)) / (n.totient : ℝ) := by ring
      rw [hM_eq, lt_div_iff₀ (Nat.cast_pos.mpr hφ_pos)]
      exact h2
    have h_prod_eq : (n.unitShiftTotient : ℝ) / (n.totient : ℝ) =
        (∏ j : Fin (K - 1), (1 - 1 / (x ⟨j.1, by omega⟩ : ℝ))) *
          (1 - 1 / (x_last : ℝ)) := by
      rw [← h_prod_real, h_split]
    rw [h_prod_eq] at h_cross_r
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [div_lt_iff₀ hM_pos, mul_comm _ (M : ℝ)]
    have h_ineq : 1 * (1 - 1 / (x_last : ℝ)) <
        ((M : ℝ) * ∏ j : Fin (K - 1), (1 - 1 / (x ⟨j.1, by omega⟩ : ℝ))) *
          (1 - 1 / (x_last : ℝ)) := by
      linarith
    exact lt_of_mul_lt_mul_right h_ineq h_fac_pos.le
  have h_nielsen := nielsen_product_bound (a := 1) hmono hx_gt1 (by omega : 1 ≤ M)
    (by simpa using hlo) (by simpa using hhi)
  rw [one_mul, ← hφ_prod] at h_nielsen
  have h_n_lt : n < 2 ^ K * n.totient := by
    conv_lhs => rw [hn_prod]
    conv_rhs => rw [hφ_prod]
    have h_2prod : 2 ^ K * ∏ j : Fin K, x j = ∏ j : Fin K, (2 * x j) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
    rw [h_2prod]
    refine prod_lt_prod_nat Finset.univ (fun j _ ↦ by have := hp_ge3 j; omega)
      (fun j _ ↦ by have := hx_ge2 j; dsimp [x]; have := hp_ge3 j; omega)
      ⟨⟨0, by omega⟩, Finset.mem_univ _, by
        have := hx_ge2 ⟨0, by omega⟩; dsimp [x]; have := hp_ge3 ⟨0, by omega⟩; omega⟩
  have h_pow_id : 2 ^ K * (2 ^ (2 ^ K) - 2 ^ (2 ^ (K - 1))) =
      2 ^ (2 ^ K + K) - 2 ^ (2 ^ (K - 1) + K) := by
    rw [Nat.mul_sub_left_distrib, ← pow_add, ← pow_add, add_comm K, add_comm K]
  have h_first : n < 2 ^ (2 ^ K + K) - 2 ^ (2 ^ (K - 1) + K) := by
    calc n < 2 ^ K * n.totient := h_n_lt
      _ ≤ 2 ^ K * (2 ^ (2 ^ K) - 2 ^ (2 ^ (K - 1))) := Nat.mul_le_mul_left (2 ^ K) h_nielsen
      _ = 2 ^ (2 ^ K + K) - 2 ^ (2 ^ (K - 1) + K) := h_pow_id
  have h_second : n < 2 ^ (2 ^ (K + 1)) := by
    have hK_lt : K < 2 ^ K := nat_lt_two_pow K
    have h_exp : 2 ^ K + K ≤ 2 ^ (K + 1) := by rw [pow_succ, mul_two]; omega
    calc n < 2 ^ (2 ^ K + K) - 2 ^ (2 ^ (K - 1) + K) := h_first
      _ ≤ 2 ^ (2 ^ K + K) := Nat.sub_le _ _
      _ ≤ 2 ^ (2 ^ (K + 1)) := Nat.pow_le_pow_right (by omega) h_exp
  exact ⟨h_first, h_second⟩

end Theorem1_2

section YipAndTheorem1_3

/-- Telescoping bound $\sum_{k=3}^N \frac{1}{k (k - 2)} \le \frac{3}{4}$. -/
private lemma sum_Icc_inv_mul_sub_two_le (N : ℕ) :
    ∑ k ∈ Finset.Icc 3 N, (1 : ℝ) / ((k : ℝ) * ((k : ℝ) - 2)) ≤ 3 / 4 := by
  rcases lt_or_ge N 2 with hN | hN2
  · have hemp : Finset.Icc 3 N = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty]
    norm_num
  · have h_eq : ∀ m : ℕ, 2 ≤ m →
        ∑ k ∈ Finset.Icc 3 m, (1 : ℝ) / ((k : ℝ) * ((k : ℝ) - 2)) =
          3 / 4 - 1 / (2 * ((m : ℝ) - 1)) - 1 / (2 * (m : ℝ)) := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base =>
        rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
        norm_num
      | succ m hm ih =>
        have hIcc : Finset.Icc 3 (m + 1) = insert (m + 1) (Finset.Icc 3 m) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot : m + 1 ∉ Finset.Icc 3 m := by simp [Finset.mem_Icc]
        rw [hIcc, Finset.sum_insert hnot, ih]
        have hm_r : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        have hm1_ne : (m : ℝ) - 1 ≠ 0 := by linarith
        have hm_succ_ne : (m : ℝ) + 1 ≠ 0 := by linarith
        push_cast
        have hid : (1 : ℝ) / (((m : ℝ) + 1) * (((m : ℝ) + 1) - 2)) =
            1 / (2 * ((m : ℝ) - 1)) - 1 / (2 * ((m : ℝ) + 1)) := by
          have hsub : ((m : ℝ) + 1) - 2 = (m : ℝ) - 1 := by ring
          rw [hsub]
          field_simp
          ring
        rw [hid]
        ring
    rw [h_eq N hN2]
    have hN_r : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
    have h1 : 0 ≤ 1 / (2 * ((N : ℝ) - 1)) := div_nonneg (by norm_num) (by linarith)
    have h2 : 0 ≤ 1 / (2 * (N : ℝ)) := div_nonneg (by norm_num) (by linarith)
    linarith

/-- Yip's lower bound on Schemmel's totient $S_2(n)$ for all odd $n \in \mathbb{N}$:
there exists an absolute constant $c > 0$ such that
$$S_2(n) \ge \frac{c \, n}{(\log \log (3 n))^2}$$
for every odd natural number $n$. -/
theorem yip_unitShiftTotient_lower_bound :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, Odd n →
      c * (n : ℝ) / (Real.log (Real.log (3 * (n : ℝ)))) ^ 2 ≤ (n.unitShiftTotient : ℝ) := by
  have hexp1_lt3 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
  have hlog3_gt1 : 1 < Real.log 3 := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) hexp1_lt3
  have hloglog3_pos : 0 < Real.log (Real.log 3) := Real.log_pos hlog3_gt1
  refine ⟨min (Real.exp (-23)) ((Real.log (Real.log 3)) ^ 2 / 7), ?_, ?_⟩
  · exact lt_min (Real.exp_pos (-23)) (by positivity)
  · intro n hodd
    have hn1 : 1 ≤ n := by rcases hodd with ⟨k, hk⟩; omega
    have hψ_pos : 0 < n.unitShiftTotient := Nat.unitShiftTotient_pos_iff.mpr hodd
    have hn_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have h3_le : (3 : ℝ) ≤ 3 * (n : ℝ) := by linarith
    have hlog_ge : Real.log 3 ≤ Real.log (3 * (n : ℝ)) := Real.log_le_log (by norm_num) h3_le
    have hloglog_ge : Real.log (Real.log 3) ≤ Real.log (Real.log (3 * (n : ℝ))) :=
      Real.log_le_log (by linarith) hlog_ge
    have hL_pos : 0 < Real.log (Real.log (3 * (n : ℝ))) := lt_of_lt_of_le hloglog3_pos hloglog_ge
    set L := Real.log (Real.log (3 * (n : ℝ)))
    rcases lt_or_ge n 8 with hn8 | hn8
    · have hψ1 : (1 : ℝ) ≤ (n.unitShiftTotient : ℝ) := by exact_mod_cast hψ_pos
      have hn7 : (n : ℝ) ≤ 7 := by exact_mod_cast (by omega : n ≤ 7)
      have hc_le : min (Real.exp (-23)) ((Real.log (Real.log 3)) ^ 2 / 7) ≤
          (Real.log (Real.log 3)) ^ 2 / 7 := min_le_right _ _
      have hL_sq : (Real.log (Real.log 3)) ^ 2 ≤ L ^ 2 :=
        pow_le_pow_left₀ hloglog3_pos.le hloglog_ge 2
      calc min (Real.exp (-23)) ((Real.log (Real.log 3)) ^ 2 / 7) * (n : ℝ) / L ^ 2
          ≤ ((Real.log (Real.log 3)) ^ 2 / 7) * 7 / L ^ 2 := by
            gcongr
        _ = (Real.log (Real.log 3)) ^ 2 / L ^ 2 := by ring
        _ ≤ L ^ 2 / L ^ 2 := by gcongr
        _ = 1 := div_self (sq_pos_of_pos hL_pos).ne'
        _ ≤ (n.unitShiftTotient : ℝ) := hψ1
    · have h_tot_landau : (n : ℝ) / (n.totient : ℝ) ≤ Real.exp 11 * Real.log (Real.log (n : ℝ)) :=
        Nat.div_totient_le_const_mul_log_log hn8
      have hn8_r : (8 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn8
      have hlog_n_gt1 : 1 < Real.log (n : ℝ) := by
        rw [← Real.log_exp 1]
        exact Real.log_lt_log (Real.exp_pos 1) (hexp1_lt3.trans_le (by linarith))
      have hloglog_n_le : Real.log (Real.log (n : ℝ)) ≤ L := by
        refine Real.log_le_log (Real.log_pos (by linarith)) ?_
        exact Real.log_le_log (by linarith) (by linarith)
      have h_landau_L : (n : ℝ) / (n.totient : ℝ) ≤ Real.exp 11 * L :=
        h_tot_landau.trans (mul_le_mul_of_nonneg_left hloglog_n_le (Real.exp_pos 11).le)
      have h_prod_rel :
          (n.totient : ℝ) / (n.unitShiftTotient : ℝ) =
            ((n : ℝ) / (n.totient : ℝ)) *
              ∏ p ∈ n.primeFactors, ((p : ℝ) - 1) ^ 2 / ((p : ℝ) * ((p : ℝ) - 2)) := by
        have h1 := Nat.cast_unitShiftTotient_div_totient (R := ℝ) (by omega : n ≠ 0)
        have h2 := Nat.div_totient_eq_prod_primeFactors (by omega : n ≠ 0)
        have hinv : (n.totient : ℝ) / (n.unitShiftTotient : ℝ) =
            ∏ p ∈ n.primeFactors, ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
          calc (n.totient : ℝ) / (n.unitShiftTotient : ℝ)
              = ((n.unitShiftTotient : ℝ) / (n.totient : ℝ))⁻¹ := (inv_div _ _).symm
            _ = (∏ p ∈ n.primeFactors, ((p : ℝ) - 2) / ((p : ℝ) - 1))⁻¹ := by rw [h1]
            _ = ∏ p ∈ n.primeFactors, (((p : ℝ) - 2) / ((p : ℝ) - 1))⁻¹ := by
                rw [← Finset.prod_inv_distrib]
            _ = ∏ p ∈ n.primeFactors, ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
              refine Finset.prod_congr rfl fun p _ ↦ ?_; rw [inv_div]
        rw [hinv, h2, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun p hp ↦ ?_
        have hpp := Nat.prime_of_mem_primeFactors hp
        have hp_odd := hodd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
        have hp2 := hpp.two_le
        obtain ⟨t, ht⟩ := hp_odd
        have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 3 ≤ p)
        field_simp [show (p : ℝ) ≠ 0 by linarith, show (p : ℝ) - 1 ≠ 0 by linarith,
          show (p : ℝ) - 2 ≠ 0 by linarith]
      have h_corr_nn : 0 ≤
          ∏ p ∈ n.primeFactors, ((p : ℝ) - 1) ^ 2 / ((p : ℝ) * ((p : ℝ) - 2)) := by
        refine Finset.prod_nonneg fun p hp ↦ ?_
        have hpp := Nat.prime_of_mem_primeFactors hp
        have hp_odd := hodd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
        have hp2 := hpp.two_le
        obtain ⟨t, ht⟩ := hp_odd
        have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 3 ≤ p)
        have hsub : 0 ≤ (p : ℝ) - 2 := by linarith
        positivity
      have h_corr_le :
          (∏ p ∈ n.primeFactors, ((p : ℝ) - 1) ^ 2 / ((p : ℝ) * ((p : ℝ) - 2))) ≤ Real.exp 1 := by
        have h_term : ∀ p ∈ n.primeFactors,
            ((p : ℝ) - 1) ^ 2 / ((p : ℝ) * ((p : ℝ) - 2)) ≤
              Real.exp (1 / ((p : ℝ) * ((p : ℝ) - 2))) := by
          intro p hp
          have hpp := Nat.prime_of_mem_primeFactors hp
          have hp_odd := hodd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
          have hp2 := hpp.two_le
          obtain ⟨t, ht⟩ := hp_odd
          have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 3 ≤ p)
          have hid : ((p : ℝ) - 1) ^ 2 / ((p : ℝ) * ((p : ℝ) - 2)) =
              1 / ((p : ℝ) * ((p : ℝ) - 2)) + 1 := by
            field_simp [show (p : ℝ) ≠ 0 by linarith, show (p : ℝ) - 2 ≠ 0 by linarith]
            ring
          rw [hid]
          exact Real.add_one_le_exp _
        have h_prod_exp :
            (∏ p ∈ n.primeFactors, ((p : ℝ) - 1) ^ 2 / ((p : ℝ) * ((p : ℝ) - 2))) ≤
              Real.exp (∑ p ∈ n.primeFactors, 1 / ((p : ℝ) * ((p : ℝ) - 2))) := by
          rw [Real.exp_sum]
          refine prod_le_prod_nonneg n.primeFactors (fun p hp ↦ ?_) h_term
          have hpp := Nat.prime_of_mem_primeFactors hp
          have hp_odd := hodd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
          have hp2 := hpp.two_le
          obtain ⟨t, ht⟩ := hp_odd
          have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 3 ≤ p)
          have hsub : 0 ≤ (p : ℝ) - 2 := by linarith
          positivity
        have h_sub : n.primeFactors ⊆ Finset.Icc 3 n := by
          intro p hp
          rw [Finset.mem_Icc]
          have hpp := Nat.prime_of_mem_primeFactors hp
          have hp_odd := hodd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
          have hp2 := hpp.two_le
          obtain ⟨t, ht⟩ := hp_odd
          exact ⟨by omega, Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)⟩
        have h_sum_le :
            (∑ p ∈ n.primeFactors, 1 / ((p : ℝ) * ((p : ℝ) - 2))) ≤ 3 / 4 := by
          have h1 : (∑ p ∈ n.primeFactors, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 2))) ≤
              ∑ k ∈ Finset.Icc 3 n, (1 : ℝ) / ((k : ℝ) * ((k : ℝ) - 2)) :=
            Finset.sum_le_sum_of_subset_of_nonneg h_sub fun k hk _ ↦ by
              have hk3 : (3 : ℝ) ≤ (k : ℝ) := by
                exact_mod_cast (Finset.mem_Icc.mp hk).1
              have hk0 : (0 : ℝ) ≤ (k : ℝ) := by linarith
              have hk2 : (0 : ℝ) ≤ (k : ℝ) - 2 := by linarith
              positivity
          exact h1.trans (sum_Icc_inv_mul_sub_two_le n)
        exact h_prod_exp.trans (Real.exp_le_exp.mpr (h_sum_le.trans (by norm_num)))
      have h_ratio_full :
          (n : ℝ) / (n.unitShiftTotient : ℝ) ≤ Real.exp 23 * L ^ 2 := by
        have h_eq : (n : ℝ) / (n.unitShiftTotient : ℝ) =
            ((n : ℝ) / (n.totient : ℝ)) * ((n.totient : ℝ) / (n.unitShiftTotient : ℝ)) := by
          have hφ_pos : (n.totient : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (by omega)).ne'
          field_simp
        have h_prod_nn : 0 ≤ (n : ℝ) / (n.totient : ℝ) := by positivity
        have h_tot_shift_le :
            (n.totient : ℝ) / (n.unitShiftTotient : ℝ) ≤ Real.exp 11 * L * Real.exp 1 := by
          rw [h_prod_rel]
          exact mul_le_mul h_landau_L h_corr_le h_corr_nn (by positivity)
        have h_exp23 : Real.exp 11 * (Real.exp 11 * Real.exp 1) = Real.exp 23 := by
          rw [← Real.exp_add, ← Real.exp_add]
          norm_num
        rw [h_eq]
        calc ((n : ℝ) / (n.totient : ℝ)) * ((n.totient : ℝ) / (n.unitShiftTotient : ℝ))
            ≤ (Real.exp 11 * L) * (Real.exp 11 * L * Real.exp 1) :=
              mul_le_mul h_landau_L h_tot_shift_le (div_nonneg (Nat.cast_nonneg _)
                (Nat.cast_nonneg _)) (by positivity)
          _ = (Real.exp 11 * (Real.exp 11 * Real.exp 1)) * L ^ 2 := by ring
          _ = Real.exp 23 * L ^ 2 := by rw [h_exp23]
      have hc_le : min (Real.exp (-23)) ((Real.log (Real.log 3)) ^ 2 / 7) ≤ Real.exp (-23) :=
        min_le_left _ _
      have h_inv_le : Real.exp (-23) * ((n : ℝ) / (n.unitShiftTotient : ℝ)) ≤ L ^ 2 := by
        calc Real.exp (-23) * ((n : ℝ) / (n.unitShiftTotient : ℝ))
            ≤ Real.exp (-23) * (Real.exp 23 * L ^ 2) :=
              mul_le_mul_of_nonneg_left h_ratio_full (Real.exp_pos (-23)).le
          _ = (Real.exp (-23) * Real.exp 23) * L ^ 2 := by ring
          _ = L ^ 2 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
      have h_min_le : min (Real.exp (-23)) ((Real.log (Real.log 3)) ^ 2 / 7) * (n : ℝ) ≤
          (n.unitShiftTotient : ℝ) * L ^ 2 := by
        have h1 : Real.exp (-23) * (n : ℝ) ≤ (n.unitShiftTotient : ℝ) * L ^ 2 := by
          have hψ_r : (0 : ℝ) < (n.unitShiftTotient : ℝ) := Nat.cast_pos.mpr hψ_pos
          calc Real.exp (-23) * (n : ℝ)
              = (Real.exp (-23) * ((n : ℝ) / (n.unitShiftTotient : ℝ))) *
                  (n.unitShiftTotient : ℝ) := by field_simp
            _ ≤ L ^ 2 * (n.unitShiftTotient : ℝ) :=
                mul_le_mul_of_nonneg_right h_inv_le hψ_r.le
            _ = (n.unitShiftTotient : ℝ) * L ^ 2 := mul_comm _ _
        exact (mul_le_mul_of_nonneg_right hc_le (Nat.cast_nonneg n)).trans h1
      rw [div_le_iff₀ (sq_pos_of_pos hL_pos)]
      exact h_min_le

private lemma natAbs_sum_le_sum_natAbs {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    (∑ i ∈ s, f i).natAbs ≤ ∑ i ∈ s, (f i).natAbs := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ih _)

/-- Theorem 1.3: For every monic polynomial $P \in \mathbb{Z}[X]$ of degree $\ge 1$, there are
only finitely many Deaconescu numbers $n$ such that $\phi(n) \mid P(S_2(n))$. -/
theorem theorem_1_3 {P : ℤ[X]} (hmonic : P.Monic) (hdeg : 1 ≤ P.natDegree) :
    {n : ℕ | IsDeaconescuNumber n ∧ (n.totient : ℤ) ∣ P.eval (n.unitShiftTotient : ℤ)}.Finite := by
  obtain ⟨c, hc_pos, hyip⟩ := yip_unitShiftTotient_lower_bound
  let d : ℕ := P.natDegree
  let C_P : ℕ := ∑ i ∈ Finset.range (d + 1), (P.coeff i).natAbs
  have hCP_pos : 0 < C_P := by
    have h_mem : d ∈ Finset.range (d + 1) := Finset.mem_range.mpr (Nat.lt_succ_self d)
    have h_coeff : (P.coeff d).natAbs = 1 := by
      have : P.coeff d = 1 := hmonic.coeff_natDegree
      rw [this]
      simp
    have h_le : (P.coeff d).natAbs ≤ C_P := by
      dsimp only [C_P]
      exact Finset.single_le_sum (f := fun i ↦ (P.coeff i).natAbs)
        (fun _ _ ↦ Nat.zero_le _) h_mem
    omega
  let K_P : ℝ := (C_P : ℝ) / c ^ d
  have hKP_pos : 0 < K_P := div_pos (Nat.cast_pos.mpr hCP_pos) (pow_pos hc_pos d)
  have h_littleO : (fun x : ℝ ↦ Real.log x ^ ((2 * d : ℕ) : ℝ)) =o[Filter.atTop]
      fun x : ℝ ↦ x ^ (1 / 2 : ℝ) :=
    isLittleO_log_rpow_rpow_atTop ((2 * d : ℕ) : ℝ) (by norm_num)
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp
    (h_littleO.bound (show 0 < 1 / (4 * K_P) by positivity))
  have hexp1_lt3 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
  obtain ⟨N, hN⟩ := exists_nat_gt (max X₀ 3)
  refine Set.Finite.subset (Finset.range N).finite_toSet ?_
  intro n ⟨hn, hdvd⟩
  rw [Finset.mem_coe, Finset.mem_range]
  by_contra hn_geN
  have hnN : N ≤ n := by omega
  have h3_lt_N : (3 : ℝ) < (N : ℝ) := lt_of_le_of_lt (le_max_right _ _) hN
  have hn3 : 3 ≤ n := by
    have : (3 : ℝ) < (n : ℝ) := h3_lt_N.trans_le (Nat.cast_le.mpr hnN)
    have : 3 < n := by exact_mod_cast this
    omega
  obtain ⟨hodd, _, _⟩ := theorem_1_1 hn
  obtain ⟨M, hM3, _, hmem⟩ := exists_three_le_mem_deaconescuSet_of_isDeaconescuNumber hn
  obtain ⟨_, hMeq⟩ := mem_deaconescuSet.mp hmem
  let R_val : ℤ := ∑ i ∈ Finset.range (d + 1), (-1 : ℤ) ^ i * P.coeff i * (M : ℤ) ^ (d - i)
  have hR_mod : R_val ≡ (-1 : ℤ) ^ d [ZMOD (M : ℤ)] := by
    have hsplit : Finset.range (d + 1) = insert d (Finset.range d) := by
      rw [Finset.range_add_one]
    have hnot : d ∉ Finset.range d := Finset.notMem_range_self
    dsimp [R_val]
    rw [hsplit, Finset.sum_insert hnot]
    have h_last : (-1 : ℤ) ^ d * P.coeff d * (M : ℤ) ^ (d - d) = (-1 : ℤ) ^ d := by
      rw [hmonic.coeff_natDegree, Nat.sub_self, pow_zero, mul_one, mul_one]
    rw [h_last]
    have h_div : (M : ℤ) ∣ ∑ i ∈ Finset.range d, (-1 : ℤ) ^ i * P.coeff i * (M : ℤ) ^ (d - i) := by
      refine Finset.dvd_sum fun i hi ↦ ?_
      have hid : i < d := Finset.mem_range.mp hi
      have h1 : (M : ℤ) ∣ (M : ℤ) ^ (d - i) := dvd_pow_self _ (by omega)
      exact dvd_mul_of_dvd_right h1 _
    rcases h_div with ⟨k, hk⟩
    rw [hk, Int.ModEq, Int.add_mul_emod_self_left]
  have hR_nz : R_val ≠ 0 := by
    intro hR0
    rw [hR0] at hR_mod
    have hdvd1 : (M : ℤ) ∣ (-1 : ℤ) ^ d := Int.dvd_neg.mp (by simpa using hR_mod.symm.dvd)
    have habs : (M : ℕ) ∣ ((-1 : ℤ) ^ d).natAbs := by
      have := Int.natAbs_dvd_natAbs.mpr hdvd1
      simpa using this
    rw [Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_one, one_pow] at habs
    have hM1 := Nat.le_of_dvd Nat.zero_lt_one habs
    omega
  have h_cong_φ : (M : ℤ) ^ d * P.eval (n.unitShiftTotient : ℤ) ≡ R_val [ZMOD (n.totient : ℤ)] := by
    rw [Polynomial.eval_eq_sum_range, Finset.mul_sum]
    dsimp [R_val]
    change ∑ i ∈ Finset.range (d + 1), (M : ℤ) ^ d * (P.coeff i * (n.unitShiftTotient : ℤ) ^ i) ≡
        ∑ i ∈ Finset.range (d + 1), (-1 : ℤ) ^ i * P.coeff i * (M : ℤ) ^ (d - i)
        [ZMOD (n.totient : ℤ)]
    refine int_modeq_sum (Finset.range (d + 1)) fun i hi ↦ ?_
    have hid : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hMS : (M : ℤ) * (n.unitShiftTotient : ℤ) ≡ (-1 : ℤ) [ZMOD (n.totient : ℤ)] := by
      have hφ_pos : 1 ≤ n.totient := Nat.totient_pos.mpr (by omega)
      have h_eq : (M : ℤ) * (n.unitShiftTotient : ℤ) = (n.totient : ℤ) - 1 := by
        have : M * n.unitShiftTotient = n.totient - 1 := hMeq
        zify [hφ_pos] at this
        exact this
      rw [h_eq, Int.ModEq, show (n.totient : ℤ) - 1 = -1 + (n.totient : ℤ) * 1 by ring,
        Int.add_mul_emod_self_left]
    have h_pow := hMS.pow i
    have h_mul := h_pow.mul_left (P.coeff i * (M : ℤ) ^ (d - i))
    have h_lhs : P.coeff i * (M : ℤ) ^ (d - i) * ((M : ℤ) * (n.unitShiftTotient : ℤ)) ^ i =
        (M : ℤ) ^ d * (P.coeff i * (n.unitShiftTotient : ℤ) ^ i) := by
      rw [mul_pow]
      have h_pow_id : (M : ℤ) ^ (d - i) * (M : ℤ) ^ i = (M : ℤ) ^ d := by
        rw [← pow_add, Nat.sub_add_cancel hid]
      calc P.coeff i * (M : ℤ) ^ (d - i) * ((M : ℤ) ^ i * (n.unitShiftTotient : ℤ) ^ i)
          = ((M : ℤ) ^ (d - i) * (M : ℤ) ^ i) *
              (P.coeff i * (n.unitShiftTotient : ℤ) ^ i) := by ring
        _ = (M : ℤ) ^ d * (P.coeff i * (n.unitShiftTotient : ℤ) ^ i) := by rw [h_pow_id]
    have h_rhs : P.coeff i * (M : ℤ) ^ (d - i) * (-1 : ℤ) ^ i =
        (-1 : ℤ) ^ i * P.coeff i * (M : ℤ) ^ (d - i) := by ring
    rw [h_lhs, h_rhs] at h_mul
    exact h_mul
  have hφ_dvd_R : (n.totient : ℤ) ∣ R_val := by
    have h1 : (n.totient : ℤ) ∣ (M : ℤ) ^ d * P.eval (n.unitShiftTotient : ℤ) :=
      dvd_mul_of_dvd_right hdvd _
    simpa using Int.dvd_add h_cong_φ.dvd h1
  have hφ_le_R : n.totient ≤ R_val.natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr hR_nz) (by
      have := Int.natAbs_dvd_natAbs.mpr hφ_dvd_R
      simpa using this)
  have hR_ub : R_val.natAbs ≤ C_P * M ^ d := by
    have h1 : R_val.natAbs ≤
        ∑ i ∈ Finset.range (d + 1), ((-1 : ℤ) ^ i * P.coeff i * (M : ℤ) ^ (d - i)).natAbs :=
      natAbs_sum_le_sum_natAbs (Finset.range (d + 1)) _
    have h2 : R_val.natAbs ≤ ∑ i ∈ Finset.range (d + 1), (P.coeff i).natAbs * M ^ (d - i) := by
      refine h1.trans_eq ?_
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [Int.natAbs_mul, Int.natAbs_pow]
    have h3 : ∑ i ∈ Finset.range (d + 1), (P.coeff i).natAbs * M ^ (d - i) ≤
        ∑ i ∈ Finset.range (d + 1), (P.coeff i).natAbs * M ^ d := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (Nat.sub_le d i))
    rw [← Finset.sum_mul] at h3
    exact h2.trans h3
  have hM_lt_ratio : (M : ℝ) < (n.totient : ℝ) / (n.unitShiftTotient : ℝ) :=
    (three_le_and_lt_totient_div_unitShiftTotient (by omega : 2 < n) (by omega : 1 < M) hmem).2
  have h_ratio_le_L : (n.totient : ℝ) / (n.unitShiftTotient : ℝ) ≤
      (Real.log (Real.log (3 * (n : ℝ)))) ^ 2 / c := by
    have hψ_pos : 0 < n.unitShiftTotient := Nat.unitShiftTotient_pos_iff.mpr hodd
    have hyip_n := hyip n hodd
    have hφ_le_n : (n.totient : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.totient_le n
    have hL_pos : 0 < Real.log (Real.log (3 * (n : ℝ))) := by
      have hn_r : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
      have hlog9 : 1 < Real.log (3 * (n : ℝ)) := by
        rw [← Real.log_exp 1]
        exact Real.log_lt_log (Real.exp_pos 1) (hexp1_lt3.trans (by linarith))
      exact Real.log_pos hlog9
    calc (n.totient : ℝ) / (n.unitShiftTotient : ℝ)
        ≤ (n : ℝ) / (n.unitShiftTotient : ℝ) :=
          div_le_div_of_nonneg_right hφ_le_n (Nat.cast_nonneg _)
      _ ≤ (Real.log (Real.log (3 * (n : ℝ)))) ^ 2 / c := by
          rw [div_le_div_iff₀ (Nat.cast_pos.mpr hψ_pos) hc_pos]
          rw [div_le_iff₀ (sq_pos_of_pos hL_pos)] at hyip_n
          linarith
  have h_φ_ub : (n.totient : ℝ) ≤ K_P * (Real.log (Real.log (3 * (n : ℝ)))) ^ (2 * d) := by
    have hM_nn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
    have hM_pow : (M : ℝ) ^ d ≤ ((Real.log (Real.log (3 * (n : ℝ)))) ^ 2 / c) ^ d :=
      pow_le_pow_left₀ hM_nn (hM_lt_ratio.le.trans h_ratio_le_L) d
    have h_nat_r : (n.totient : ℝ) ≤ (C_P : ℝ) * (M : ℝ) ^ d := by
      exact_mod_cast hφ_le_R.trans hR_ub
    calc (n.totient : ℝ) ≤ (C_P : ℝ) * (M : ℝ) ^ d := h_nat_r
      _ ≤ (C_P : ℝ) * ((Real.log (Real.log (3 * (n : ℝ)))) ^ 2 / c) ^ d :=
          mul_le_mul_of_nonneg_left hM_pow (Nat.cast_nonneg _)
      _ = K_P * (Real.log (Real.log (3 * (n : ℝ)))) ^ (2 * d) := by
          dsimp [K_P]
          rw [div_pow, ← pow_mul, mul_comm 2 d]
          ring
  have h_loglog_lt_log : Real.log (Real.log (3 * (n : ℝ))) < Real.log (3 * (n : ℝ)) := by
    have hn_r : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
    have h_log_pos : 0 < Real.log (3 * (n : ℝ)) :=
      Real.log_pos (by linarith)
    linarith [Real.log_le_sub_one_of_pos h_log_pos]
  have h_sqrt_le_φ : (n : ℝ) ^ (1 / 2 : ℝ) ≤ (n.totient : ℝ) := by
    have hsq := Nat.le_totient_sq_of_odd hodd
    have hsq_r : (n : ℝ) ≤ (n.totient : ℝ) ^ 2 := by exact_mod_cast hsq
    calc (n : ℝ) ^ (1 / 2 : ℝ) ≤ ((n.totient : ℝ) ^ 2) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (Nat.cast_nonneg n) hsq_r (by norm_num)
      _ = (n.totient : ℝ) := by
          rw [← Real.rpow_natCast (n.totient : ℝ) 2, ← Real.rpow_mul (Nat.cast_nonneg _)]
          norm_num
  have h3n_ge_X₀ : X₀ ≤ 3 * (n : ℝ) := by
    have h1 : X₀ ≤ (N : ℝ) := (le_max_left X₀ 3).trans hN.le
    have h2 : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hnN
    linarith
  have h_bound := hX₀ (3 * (n : ℝ)) h3n_ge_X₀
  have hn_r : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
  have hlog3n_nn : 0 ≤ Real.log (3 * (n : ℝ)) := Real.log_nonneg (by linarith)
  have h_norm_l : ‖Real.log (3 * (n : ℝ)) ^ ((2 * d : ℕ) : ℝ)‖ =
      Real.log (3 * (n : ℝ)) ^ (2 * d) := by
    rw [Real.rpow_natCast, Real.norm_of_nonneg (pow_nonneg hlog3n_nn _)]
  have h_norm_r : ‖(3 * (n : ℝ)) ^ (1 / 2 : ℝ)‖ = (3 * (n : ℝ)) ^ (1 / 2 : ℝ) :=
    Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)
  rw [h_norm_l, h_norm_r] at h_bound
  have h3_sqrt : (3 * (n : ℝ)) ^ (1 / 2 : ℝ) ≤ 2 * (n : ℝ) ^ (1 / 2 : ℝ) := by
    rw [Real.mul_rpow (by norm_num) (Nat.cast_nonneg n)]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    rw [← Real.sqrt_eq_rpow]
    exact (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 2)).mpr (by norm_num) |>.le
  have h_final_lt :
      K_P * (Real.log (Real.log (3 * (n : ℝ)))) ^ (2 * d) < (n : ℝ) ^ (1 / 2 : ℝ) := by
    have h_loglog_nn : 0 ≤ Real.log (Real.log (3 * (n : ℝ))) := by
      have hlog9 : 1 < Real.log (3 * (n : ℝ)) := by
        rw [← Real.log_exp 1]
        exact Real.log_lt_log (Real.exp_pos 1) (hexp1_lt3.trans (by linarith))
      exact (Real.log_pos hlog9).le
    have h_2d_ne : 2 * d ≠ 0 := Nat.mul_ne_zero (by norm_num) (Nat.pos_iff_ne_zero.mp hdeg)
    have h_pow_lt : (Real.log (Real.log (3 * (n : ℝ)))) ^ (2 * d) <
        Real.log (3 * (n : ℝ)) ^ (2 * d) :=
      pow_lt_pow_left₀ h_loglog_lt_log h_loglog_nn h_2d_ne
    have h_mul : K_P * (Real.log (Real.log (3 * (n : ℝ)))) ^ (2 * d) ≤
        (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) := by
      calc K_P * (Real.log (Real.log (3 * (n : ℝ)))) ^ (2 * d)
          ≤ K_P * Real.log (3 * (n : ℝ)) ^ (2 * d) :=
            mul_le_mul_of_nonneg_left h_pow_lt.le hKP_pos.le
        _ ≤ K_P * ((1 / (4 * K_P)) * (3 * (n : ℝ)) ^ (1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left h_bound hKP_pos.le
        _ = (1 / 4 : ℝ) * (3 * (n : ℝ)) ^ (1 / 2 : ℝ) := by
            field_simp [hKP_pos.ne']
        _ ≤ (1 / 4 : ℝ) * (2 * (n : ℝ) ^ (1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left h3_sqrt (by norm_num)
        _ = (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) := by ring
    have hn_half_pos : 0 < (n : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
    linarith
  linarith [h_sqrt_le_φ, h_φ_ub, h_final_lt]

/-- Joint non-vacuity check for `theorem_1_3`: $P = X + 1 \in \mathbb{Z}[X]$ is monic of degree
$1 \ge 1$ and satisfies the divisibility hypothesis $\phi(n) \mid P(S_2(n))$ at $n = 5$
($5 \in D_1$). -/
theorem theorem_1_3_monic_witness :
    let P : ℤ[X] := Polynomial.X + 1
    P.Monic ∧ 1 ≤ P.natDegree ∧
      ((5 : ℕ).totient : ℤ) ∣ P.eval ((5 : ℕ).unitShiftTotient : ℤ) := by
  intro P
  refine ⟨Polynomial.monic_X_add_C 1, ?_, ?_⟩
  · change 1 ≤ (Polynomial.X + Polynomial.C (1 : ℤ)).natDegree
    rw [Polynomial.natDegree_X_add_C]
  · simp only [P, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
    rw [Nat.totient_prime Nat.prime_five, Nat.unitShiftTotient_five]
    norm_num

end YipAndTheorem1_3

end Papers.arxiv_2206_10355

end
