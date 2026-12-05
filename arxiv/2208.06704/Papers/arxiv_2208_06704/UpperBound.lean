module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuchen Ding, "On a conjecture of R. M.
   Murty and V. K. Murty", arXiv:2208.06704 (v1), https://arxiv.org/abs/2208.06704. Original
   paper copyright (c) 2022 Yuchen Ding, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import PaperLib.NumberTheory.ArithmeticFunction.ReciprocalDivisorMoment
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.PrimeCounting

import PaperLib.NumberTheory.ArithmeticFunction.ReciprocalTotient
import PaperLib.NumberTheory.Sieve.BrunTitchmarsh
import PaperLib.NumberTheory.Sieve.TwoStepPrime
import PaperLib.NumberTheory.SmoothNumbers.DivisorTotient
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Murty–Murty Prime-Pair LCM Bound and Shifted-Prime Reciprocal LCM Sum

This module formalizes R. M. Murty and V. K. Murty's linear upper bound $O(y)$ on ordered pairs of
primes $(p, q)$ satisfying $\mathrm{lcm}(p - 1, q - 1) \le y$, together with its $O(\log x)$
consequence for $\sum_{p, q \le x} 1 / \mathrm{lcm}(p - 1, q - 1)$ used for the upper bound in
`arXiv:2208.06704v1`:

1. **Simultaneous two-linear-form Selberg sieve**: an explicit upper bound on integers
   $1 \le d \le \lfloor Y \rfloor_+$ for which $a d + 1$ and $b d + 1$ ($1 \le a < b$, $Y \ge 3$)
   are simultaneously prime.
2. **Higher totient-ratio moments and shifted-prime divisor-totient sum**: the pointwise bound
   $n / \varphi(n) \le \sigma_{-1}(n)^2$ ($n \ge 1$), linear cumulative moment bounds for
   $(n / \varphi(n))^m$, and the $O(t)$ bound on
   $\sum_{p \le t} \sum_{d \mid p - 1} d / \varphi(d)$ via the Brun–Titchmarsh inequality,
   Landau's reciprocal-totient bound, and a dyadic tail estimate.
3. **Prime-pair LCM count and reciprocal LCM sum**: decomposing off-diagonal prime pairs into
   $b \le d$ and $d < b$ where $d = \gcd(p - 1, q - 1)$, $p - 1 = d a$, $q - 1 = d b$, followed
   by dyadic summation over $\mathrm{lcm}(p - 1, q - 1)$.

## Main declarations

- `Papers.arxiv_2208_06704.card_Icc_prime_pair_add_one_le`: Selberg $g = 2$ upper bound for
  simultaneous primality of $a d + 1$ and $b d + 1$ on $[1, \lfloor Y \rfloor_+]$.
- `Papers.arxiv_2208_06704.div_totient_le_reciprocalDivisorSum_sq`,
  `Papers.arxiv_2208_06704.exists_const_sum_div_totient_pow_le_nat`: $\sigma_{-1}(n)^2$ majorant
  for $n / \varphi(n)$ and linear cumulative moment bounds.
- `Papers.arxiv_2208_06704.exists_sum_primesLE_sum_divisors_div_totient_le`: $O(t)$ upper bound
  on $\sum_{p \le \lfloor t \rfloor_+} \sum_{d \mid p - 1} d / \varphi(d)$ for $t \ge 2$.
- `Papers.arxiv_2208_06704.exists_card_prime_pairs_lcm_sub_one_le`: Murty–Murty $O(y)$ upper
  bound on prime pairs $(p, q)$ with $\mathrm{lcm}(p - 1, q - 1) \le \lfloor y \rfloor_+$.
- `Papers.arxiv_2208_06704.exists_sum_primesLE_inv_lcm_sub_one_le`: $O(\log x)$ upper bound on
  $\sum_{p, q \le \lfloor x \rfloor_+} 1 / \mathrm{lcm}(p - 1, q - 1)$ for $x \ge 2$.

## Source correspondence

`main.tex` (`arXiv:2208.06704v1`):
- Introductory prime-pair LCM bound (`main.tex` line 106, citing R. M. Murty and V. K. Murty):
  `card_Icc_prime_pair_add_one_le`, `div_totient_le_reciprocalDivisorSum_sq`,
  `exists_const_sum_div_totient_pow_le_nat`, `exists_sum_primesLE_sum_divisors_div_totient_le`,
  `exists_card_prime_pairs_lcm_sub_one_le`.
- Reciprocal prime-pair LCM corollary (`main.tex` lines 112, 115, 154):
  `exists_sum_primesLE_inv_lcm_sub_one_le`.

## Formalization Notes

None.
-/

public section

open Finset Nat

namespace Papers.arxiv_2208_06704

/-! ### Simultaneous Two-Linear-Form Selberg Sieve for $a d + 1$ and $b d + 1$ -/

section PairLinearFormSieve

private def pairSiftingProd (a b z : ℕ) : ℕ :=
  ∏ p ∈ (Icc 1 z).filter (fun p : ℕ ↦ p.Prime ∧ ¬ p ∣ 2 * a * b * (b - a)), p

private lemma squarefree_pairSiftingProd (a b z : ℕ) : Squarefree (pairSiftingProd a b z) :=
  Finset.squarefree_prod_of_pairwise_isCoprime
    (fun _ hp _ hq hne ↦ Nat.coprime_iff_isRelPrime.mp
      ((Nat.coprime_primes (mem_filter.mp hp).2.1 (mem_filter.mp hq).2.1).mpr hne))
    (fun _ hp ↦ (mem_filter.mp hp).2.1.squarefree)

private lemma prime_dvd_pairSiftingProd_props {a b z p : ℕ} (hp : p.Prime)
    (hpP : p ∣ pairSiftingProd a b z) :
    p ≤ z ∧ 3 ≤ p ∧ ¬ p ∣ a ∧ ¬ p ∣ b ∧ ¬ p ∣ b - a := by
  rcases (hp.prime.dvd_finsetProd_iff id).mp hpP with ⟨q, hqS, hpq⟩
  obtain rfl : q = p := ((mem_filter.mp hqS).2.1.dvd_iff_eq hp.ne_one).mp hpq
  rcases mem_filter.mp hqS with ⟨hqI, _, hnot⟩
  have hp_ne2 : q ≠ 2 := fun h2 ↦ hnot ⟨a * b * (b - a), by rw [h2]; ring⟩
  have hq2 := hp.two_le
  exact ⟨(mem_Icc.mp hqI).2, by omega,
    fun ⟨c, hc⟩ ↦ hnot ⟨2 * c * b * (b - a), by rw [hc]; ring⟩,
    fun ⟨c, hc⟩ ↦ hnot ⟨2 * a * c * (b - a), by rw [hc]; ring⟩,
    fun ⟨c, hc⟩ ↦ hnot ⟨2 * a * b * c, by rw [hc]; ring⟩⟩

private lemma linearFormSolutionCount_pair_eq_two_of_prime {a b p : ℕ} (hab : a ≤ b)
    (hp : p.Prime) (hpa : ¬ p ∣ a) (hpb : ¬ p ∣ b) (hpba : ¬ p ∣ b - a) :
    Int.linearFormSolutionCount 2 (Fin.cons (a : ℤ) (fun _ ↦ (b : ℤ))) (fun _ ↦ 1) p = 2 := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [Int.linearFormSolutionCount_eq_card_zmod]
  have ha0 : (a : ZMod p) ≠ 0 := fun h0 ↦ hpa ((ZMod.natCast_eq_zero_iff a p).mp h0)
  have hb0 : (b : ZMod p) ≠ 0 := fun h0 ↦ hpb ((ZMod.natCast_eq_zero_iff b p).mp h0)
  let a₂ : Fin 2 → ℤ := Fin.cons (a : ℤ) (fun _ ↦ (b : ℤ))
  let x₁ : ZMod p := -(a : ZMod p)⁻¹
  let x₂ : ZMod p := -(b : ZMod p)⁻¹
  have hx_ne : x₁ ≠ x₂ := fun heq ↦ by
    have hab_eq : (a : ZMod p) = (b : ZMod p) := inv_inj.mp (neg_inj.mp heq)
    have hsub : ((b - a : ℕ) : ZMod p) = 0 := by
      have h1 : ((a + (b - a) : ℕ) : ZMod p) - (a : ZMod p) = ((b - a : ℕ) : ZMod p) := by
        push_cast; ring
      rw [← h1, Nat.add_sub_of_le hab, hab_eq, sub_self]
    exact hpba ((ZMod.natCast_eq_zero_iff (b - a) p).mp hsub)
  have hroot : ∀ {c : ZMod p}, c ≠ 0 → ∀ x : ZMod p, c * x + 1 = 0 ↔ x = -c⁻¹ :=
    fun {c} hc x ↦ ⟨fun h ↦ by
      rw [← inv_mul_cancel_left₀ hc x, eq_neg_of_add_eq_zero_left h]; ring,
    fun hx ↦ by rw [hx, mul_neg, mul_inv_cancel₀ hc, neg_add_cancel]⟩
  have hset : (Finset.univ : Finset (ZMod p)).filter (fun x : ZMod p ↦
      ∏ i : Fin 2, ((a₂ i : ZMod p) * x + ((1 : ℤ) : ZMod p)) = 0) = {x₁, x₂} := by
    ext x; dsimp only [a₂]
    simp only [mem_filter, mem_univ, true_and, Fin.prod_univ_two, Fin.cons_zero, Fin.cons_one]
    simp only [Int.cast_natCast, Int.cast_one, _root_.mul_eq_zero, hroot ha0 x, hroot hb0 x,
      mem_insert, mem_singleton, x₁, x₂]
  rw [hset, Finset.card_pair hx_ne]

private lemma linearFormSolutionCount_pair_eq_card_divisors {a b z d : ℕ} (hab : a ≤ b)
    (hdP : d ∣ pairSiftingProd a b z) :
    Int.linearFormSolutionCount 2 (Fin.cons (a : ℤ) (fun _ ↦ (b : ℤ))) (fun _ ↦ 1) d =
      d.divisors.card := by
  have hd_sq : Squarefree d := (squarefree_pairSiftingProd a b z).squarefree_of_dvd hdP
  have hpf : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ p ∣ pairSiftingProd a b z) →
      Int.linearFormSolutionCount 2 (Fin.cons (a : ℤ) (fun _ ↦ (b : ℤ))) (fun _ ↦ 1)
        (∏ p ∈ S, p) = (∏ p ∈ S, p).divisors.card := fun S ↦ by
    induction S using Finset.cons_induction with
    | empty => intro _; simp
    | cons p T hpT ih =>
      intro hST
      have hp_i := hST p (mem_cons_self p T)
      have hT_i : ∀ q ∈ T, q.Prime ∧ q ∣ pairSiftingProd a b z :=
        fun q hq ↦ hST q (mem_cons_of_mem hq)
      have hcop : p.Coprime (∏ q ∈ T, q) := Nat.Coprime.prod_right fun q hq ↦
        (Nat.coprime_primes hp_i.1 (hT_i q hq).1).mpr fun heq ↦ hpT (heq ▸ hq)
      have hpr := prime_dvd_pairSiftingProd_props hp_i.1 hp_i.2
      rw [prod_cons, Int.linearFormSolutionCount_mul_of_coprime _ _ _ hcop,
        linearFormSolutionCount_pair_eq_two_of_prime hab hp_i.1 hpr.2.2.1 hpr.2.2.2.1 hpr.2.2.2.2,
        ih hT_i, hcop.card_divisors_mul, hp_i.1.divisors, Finset.card_pair hp_i.1.ne_one.symm]
  have key := hpf d.primeFactors fun p hp ↦
    ⟨Nat.prime_of_mem_primeFactors hp, (Nat.dvd_of_mem_primeFactors hp).trans hdP⟩
  rwa [Nat.prod_primeFactors_of_squarefree hd_sq] at key

private lemma pairSolutionCount_pos {a b z p : ℕ} (hab : a ≤ b) (hp : p.Prime)
    (hpP : p ∣ pairSiftingProd a b z) :
    0 < Int.linearFormSolutionCount 2 (Fin.cons (a : ℤ) (fun _ ↦ (b : ℤ))) (fun _ ↦ 1) p := by
  rw [linearFormSolutionCount_pair_eq_card_divisors hab hpP, hp.divisors,
    Finset.card_pair hp.ne_one.symm]; decide

private lemma pairSolutionCount_lt {a b z p : ℕ} (hab : a ≤ b) (hp : p.Prime)
    (hpP : p ∣ pairSiftingProd a b z) :
    Int.linearFormSolutionCount 2 (Fin.cons (a : ℤ) (fun _ ↦ (b : ℤ))) (fun _ ↦ 1) p < p := by
  have hp3 := (prime_dvd_pairSiftingProd_props hp hpP).2.1
  rw [linearFormSolutionCount_pair_eq_card_divisors hab hpP, hp.divisors,
    Finset.card_pair hp.ne_one.symm]; omega

private lemma sum_Icc_card_divisors_le_mul_one_add_log (M : ℕ) {t : ℝ} (hMt : (M : ℝ) ≤ t) :
    (∑ m ∈ Icc 1 M, (m.divisors.card : ℝ)) ≤ (M : ℝ) * (1 + Real.log t) := by
  rcases eq_or_ne M 0 with rfl | hM0; · simp
  have hM1 : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr hM0
  have h1 : (∑ m ∈ Icc 1 M, (m.divisors.card : ℝ)) = ∑ d ∈ Icc 1 M, ((M / d : ℕ) : ℝ) := by
    simpa using Nat.sum_Icc_sum_divisors M (fun _ _ ↦ (1 : ℝ))
  have hlog : Real.log (M : ℝ) ≤ Real.log t := Real.log_le_log (by exact_mod_cast hM1) hMt
  rw [h1]
  refine (Finset.sum_le_sum (g := fun d : ℕ ↦ (M : ℝ) * (d : ℝ)⁻¹) fun d _ ↦ by
    rw [← div_eq_mul_inv]; exact Nat.cast_div_le).trans ?_
  rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (Nat.sum_Icc_inv_le_log_add_one hM1)
    (Nat.cast_nonneg M)).trans (by nlinarith [Nat.cast_nonneg (α := ℝ) M])

private lemma prime_mem_of_dvd_prod_pow {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime) (f : ℕ → ℕ)
    {p : ℕ} (hp : p.Prime) (hdvd : p ∣ ∏ q ∈ S, q ^ f q) : p ∈ S := by
  rcases (hp.prime.dvd_finsetProd_iff (fun q ↦ q ^ f q)).mp hdvd with ⟨q, hqS, hpq⟩
  exact (((hS q hqS).dvd_iff_eq hp.ne_one).mp (hp.dvd_of_dvd_pow hpq)).symm ▸ hqS

private lemma log_sqrt_add_one_sq_le_selbergSum_pair {a b : ℕ} (ha : 1 ≤ a) (hab : a < b)
    (Y : ℝ) (z : ℕ) :
    (Real.log ((⌊Real.sqrt z⌋₊ : ℝ) + 1)) ^ 2 ≤
      (((2 * a * b * (b - a) : ℕ) : ℝ) / (2 * a * b * (b - a)).totient) ^ 2 *
        (Int.linearFormsBoundingSieve 2 (Fin.cons (a : ℤ) (fun _ ↦ (b : ℤ))) (fun _ ↦ 1) Y
          (pairSiftingProd a b z) (squarefree_pairSiftingProd a b z)
          (fun _ hp hpP ↦ pairSolutionCount_pos hab.le hp hpP)
          (fun _ hp hpP ↦ pairSolutionCount_lt hab.le hp hpP)).selbergSum z := by
  let E₀ : ℕ := 2 * a * b * (b - a)
  let P : ℕ := pairSiftingProd a b z
  have hP : Squarefree P := squarefree_pairSiftingProd a b z
  have hE₀_pos : 1 ≤ E₀ :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) ha) (by omega)) (by omega)
  let s := Int.linearFormsBoundingSieve 2 (Fin.cons (a : ℤ) (fun _ ↦ (b : ℤ))) (fun _ ↦ 1) Y P hP
    (fun _ hp hpP ↦ pairSolutionCount_pos hab.le hp hpP)
    (fun _ hp hpP ↦ pairSolutionCount_lt hab.le hp hpP)
  have hsel_terms : ∀ {l : ℕ}, l ∣ P →
      s.selbergTerms l = ∏ p ∈ l.primeFactors, ((2 / (p : ℝ)) * (1 - 2 / (p : ℝ))⁻¹) :=
    fun {l} hl ↦ by
      have hl_sq : Squarefree l := hP.squarefree_of_dvd hl
      rw [BoundingSieve.selbergTerms_apply, Finset.prod_mul_distrib]
      have hnu_l : s.nu l = ∏ p ∈ l.primeFactors, (2 / (p : ℝ)) := by
        rw [Int.linearFormsBoundingSieve_nu, Int.linearFormNu_apply,
          ite_eq_right_iff.mpr (hl_sq.ne_zero · |>.elim),
          linearFormSolutionCount_pair_eq_card_divisors hab.le hl,
          show (l.divisors.card : ℝ) = ∏ _p ∈ l.primeFactors, (2 : ℝ) by
            rw [Nat.card_divisors hl_sq.ne_zero, Nat.cast_prod]
            refine Finset.prod_congr rfl fun p hp ↦ ?_
            rw [le_antisymm (hl_sq.natFactorization_le_one p) (Nat.Prime.factorization_pos_of_dvd
              (Nat.prime_of_mem_primeFactors hp) hl_sq.ne_zero (Nat.dvd_of_mem_primeFactors hp))]
            norm_num,
          show (l : ℝ) = ∏ p ∈ l.primeFactors, (p : ℝ) by
            simpa only [Nat.cast_prod] using
              (congrArg (Nat.cast : ℕ → ℝ) (Nat.prod_primeFactors_of_squarefree hl_sq)).symm,
          ← Finset.prod_div_distrib]
      have hnu_p : (∏ p ∈ l.primeFactors, (1 - s.nu p)⁻¹) =
          ∏ p ∈ l.primeFactors, (1 - 2 / (p : ℝ))⁻¹ := Finset.prod_congr rfl fun p hp ↦ by
        have hp_pr := Nat.prime_of_mem_primeFactors hp
        rw [Int.linearFormsBoundingSieve_nu, Int.linearFormNu_apply,
          ite_eq_right_iff.mpr (hp_pr.ne_zero · |>.elim),
          linearFormSolutionCount_pair_eq_card_divisors hab.le
            ((Nat.dvd_of_mem_primeFactors hp).trans hl),
          hp_pr.divisors, Finset.card_pair hp_pr.ne_one.symm, Nat.cast_ofNat]
      rw [hnu_l, hnu_p]
  refine (Nat.log_sqrt_add_one_sq_le_sum_Icc_card_divisors_div z).trans ?_
  let L : ℕ → ℕ := fun m ↦ ∏ p ∈ m.primeFactors \ E₀.primeFactors, p
  have hL_info : ∀ m ∈ Icc 1 z, L m ∈ P.divisors.filter (· ≤ z) ∧
      ∃ u ∈ (Icc 1 z).filter (fun u : ℕ ↦ u.primeFactors ⊆ E₀.primeFactors),
      ∃ w ∈ (Icc 1 z).filter (fun w : ℕ ↦ w.primeFactors ⊆ (L m).primeFactors),
        m = u * (L m * w) := fun m hm ↦ by
    rcases mem_Icc.mp hm with ⟨hm1, hmz⟩
    have hm_ne0 : m ≠ 0 := by omega
    have hsubP : m.primeFactors \ E₀.primeFactors ⊆ P.primeFactors := fun p hp ↦ by
      rcases mem_sdiff.mp hp with ⟨hpm, hpE⟩
      have hp' := Nat.prime_of_mem_primeFactors hpm
      exact Nat.mem_primeFactors.mpr ⟨hp', Finset.dvd_prod_of_mem id (mem_filter.mpr
        ⟨mem_Icc.mpr ⟨hp'.one_le, (Nat.le_of_dvd hm1 (Nat.dvd_of_mem_primeFactors hpm)).trans hmz⟩,
          hp', fun hd ↦ hpE (Nat.mem_primeFactors.mpr ⟨hp', hd, by omega⟩)⟩), hP.ne_zero⟩
    have hLm_dvd_m : L m ∣ m := (Finset.prod_dvd_prod_of_subset _ _ id Finset.sdiff_subset).trans
      (Nat.prod_primeFactors_dvd m)
    let u : ℕ := ∏ p ∈ m.primeFactors ∩ E₀.primeFactors, p ^ m.factorization p
    let v : ℕ := ∏ p ∈ m.primeFactors \ E₀.primeFactors, p ^ m.factorization p
    have huv : u * v = m := by
      dsimp only [u, v]; rw [mul_comm, ← Finset.prod_union (Finset.disjoint_sdiff_inter _ _),
        Finset.sdiff_union_inter, ← Nat.prod_primeFactors_pow_factorization hm_ne0]
    have hu_pos : 1 ≤ u := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, zero_mul] at huv; omega
    have hv_pos : 1 ≤ v := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at huv; omega
    have hLm_dvd_v : L m ∣ v := Finset.prod_dvd_prod_of_dvd id (fun p ↦ p ^ m.factorization p)
      fun p hp ↦ dvd_pow_self p (Nat.Prime.factorization_pos_of_dvd
        (Nat.prime_of_mem_primeFactors (mem_sdiff.mp hp).1) hm_ne0
        (Nat.dvd_of_mem_primeFactors (mem_sdiff.mp hp).1)).ne'
    let w : ℕ := v / L m
    have hvw : L m * w = v := Nat.mul_div_cancel' hLm_dvd_v
    have hw_pos : 1 ≤ w := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hvw; omega
    have hLm_pos : 1 ≤ L m := Nat.pos_of_dvd_of_pos hLm_dvd_v hv_pos
    have hu_pf : u.primeFactors ⊆ E₀.primeFactors := fun p hp ↦ (mem_inter.mp
      (prime_mem_of_dvd_prod_pow (fun _ hq ↦ Nat.prime_of_mem_primeFactors (mem_inter.mp hq).1)
        m.factorization (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp))).2
    have hw_pf : w.primeFactors ⊆ (L m).primeFactors := fun p hp ↦
      Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, Finset.dvd_prod_of_mem id
        (prime_mem_of_dvd_prod_pow (fun _ hq ↦ Nat.prime_of_mem_primeFactors (mem_sdiff.mp hq).1)
          m.factorization (Nat.prime_of_mem_primeFactors hp)
          ((Nat.dvd_of_mem_primeFactors hp).trans (Nat.div_dvd_of_dvd hLm_dvd_v))), by omega⟩
    exact ⟨mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨(Finset.prod_dvd_prod_of_subset _ _ id
        hsubP).trans (Nat.prod_primeFactors_dvd P), hP.ne_zero⟩,
        (Nat.le_of_dvd hm1 hLm_dvd_m).trans hmz⟩,
      u, mem_filter.mpr ⟨mem_Icc.mpr ⟨hu_pos, (Nat.le_mul_of_pos_right u hv_pos).trans
        (huv ▸ hmz)⟩, hu_pf⟩,
      w, mem_filter.mpr ⟨mem_Icc.mpr ⟨hw_pos, (Nat.le_mul_of_pos_left w hLm_pos).trans
        (hvw ▸ (Nat.le_mul_of_pos_left v hu_pos).trans (huv ▸ hmz))⟩, hw_pf⟩,
      by rw [hvw, huv]⟩
  rw [← Finset.sum_fiberwise_of_maps_to (fun m hm ↦ (hL_info m hm).1),
    BoundingSieve.selbergSum_def, Int.linearFormsBoundingSieve_prodPrimes, Finset.mul_sum]
  refine Finset.sum_le_sum fun l hl ↦ ?_
  have hl_dvd_P : l ∣ P := Nat.dvd_of_mem_divisors (mem_filter.mp hl).1
  let U_E := (Icc 1 z).filter (fun u : ℕ ↦ u.primeFactors ⊆ E₀.primeFactors)
  let W_l := (Icc 1 z).filter (fun w : ℕ ↦ w.primeFactors ⊆ l.primeFactors)
  have hsub_img : (Icc 1 z).filter (fun m ↦ L m = l) ⊆
      (U_E ×ˢ W_l).image (fun uw : ℕ × ℕ ↦ uw.1 * (l * uw.2)) := fun m hm ↦ by
    rcases mem_filter.mp hm with ⟨hmI, rfl⟩
    rcases (hL_info m hmI).2 with ⟨u, hu, w, hw, hm_eq⟩
    exact mem_image.mpr ⟨(u, w), mem_product.mpr ⟨hu, hw⟩, hm_eq.symm⟩
  have h1 : (∑ u ∈ U_E, (u.divisors.card : ℝ) / (u : ℝ)) ≤ ((E₀ : ℝ) / E₀.totient) ^ 2 :=
    (Nat.sum_divisors_card_div_primeFactors_subset_le
      (fun p hp ↦ Nat.prime_of_mem_primeFactors hp) z).trans_eq
      (Nat.prod_primeFactors_inv_one_sub_inv_sq_eq_div_totient_sq hE₀_pos)
  have h2 : (∑ w ∈ W_l, ((l * w).divisors.card : ℝ) / ((l * w : ℕ) : ℝ)) ≤ s.selbergTerms l := by
    rw [hsel_terms hl_dvd_P]
    have hsub := Nat.sum_divisors_card_div_mul_primeFactors_subset_le (T := l.primeFactors)
      (fun p hp ↦ ⟨Nat.prime_of_mem_primeFactors hp,
        (prime_dvd_pairSiftingProd_props (Nat.prime_of_mem_primeFactors hp)
          ((Nat.dvd_of_mem_primeFactors hp).trans hl_dvd_P)).2.1⟩) z
    rwa [Nat.prod_primeFactors_of_squarefree (hP.squarefree_of_dvd hl_dvd_P)] at hsub
  calc (∑ m ∈ (Icc 1 z).filter (fun m ↦ L m = l), (m.divisors.card : ℝ) / (m : ℝ))
      ≤ ∑ uw ∈ U_E ×ˢ W_l,
          (((uw.1 * (l * uw.2)).divisors.card : ℝ) / ((uw.1 * (l * uw.2) : ℕ) : ℝ)) :=
        (Finset.sum_le_sum_of_subset_of_nonneg hsub_img fun _ _ _ ↦ by positivity).trans
          (Finset.sum_image_le_of_nonneg fun _ _ ↦ by positivity)
    _ ≤ ∑ uw ∈ U_E ×ˢ W_l, (((uw.1.divisors.card : ℝ) / uw.1) *
          (((l * uw.2).divisors.card : ℝ) / ((l * uw.2 : ℕ) : ℝ))) :=
        Finset.sum_le_sum fun ⟨u, w⟩ _ ↦ by
          dsimp only; rw [Nat.cast_mul, ← mul_div_mul_comm]
          exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.card_divisors_mul_le u (l * w))
            (by positivity)
    _ ≤ ((E₀ : ℝ) / E₀.totient) ^ 2 * s.selbergTerms l := by
        rw [Finset.sum_product]; simp only [← Finset.mul_sum, ← Finset.sum_mul]
        exact mul_le_mul h1 h2 (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)

/-- Explicit Selberg $g = 2$ upper bound for simultaneous primality of $a d + 1$ and $b d + 1$:
for integers $1 \le a < b$ and real $Y \ge 3$, the number of $d \in [1, \lfloor Y \rfloor_+]$
such that $a d + 1$ and $b d + 1$ are both prime is at most
$2^{16} \bigl(\frac{2 a b (b - a)}{\varphi(2 a b (b - a))}\bigr)^2 \frac{Y}{(\log Y)^2}$. -/
theorem card_Icc_prime_pair_add_one_le {a b : ℕ} (ha : 1 ≤ a) (hab : a < b) {Y : ℝ} (hY : 3 ≤ Y) :
    (((Finset.Icc 1 ⌊Y⌋₊).filter (fun d : ℕ ↦ (a * d + 1).Prime ∧ (b * d + 1).Prime)).card : ℝ) ≤
      (2 : ℝ) ^ 16 *
        (((2 * a * b * (b - a) : ℕ) : ℝ) / (2 * a * b * (b - a)).totient) ^ 2 *
        (Y / (Real.log Y) ^ 2) := by
  have hY_pos : 0 < Y := by linarith
  have hlog1 : 1 ≤ Real.log Y :=
    (Real.le_log_iff_exp_le hY_pos).mpr (Real.exp_one_lt_three.le.trans hY)
  have hlog_pos : 0 < Real.log Y := by linarith
  let E₀ : ℕ := 2 * a * b * (b - a)
  have hE₀_pos : 1 ≤ E₀ :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) ha) (by omega)) (by omega)
  have hphi_ge1 : 1 ≤ ((E₀ : ℝ) / E₀.totient) ^ 2 :=
    one_le_pow₀ ((one_le_div (by exact_mod_cast Nat.totient_pos.mpr hE₀_pos)).mpr
      (by exact_mod_cast Nat.totient_le E₀))
  let R : ℝ := Y ^ (1 / 4 : ℝ)
  have hR1 : 1 < R := Real.one_lt_rpow (by linarith) (by norm_num)
  let z : ℕ := ⌊R⌋₊
  have hz1 : 1 ≤ z := Nat.le_floor (by exact_mod_cast hR1.le)
  have hz_le_R : (z : ℝ) ≤ R := Nat.floor_le (by positivity)
  let z₀ : ℕ := ⌊Real.sqrt z⌋₊
  have hlog_z₀ : Real.log Y / 8 ≤ Real.log ((z₀ : ℝ) + 1) := by
    have hm := _root_.mul_self_lt_mul_self (Real.sqrt_nonneg z) (Nat.lt_floor_add_one (Real.sqrt z))
    rw [Real.mul_self_sqrt (Nat.cast_nonneg z), ← sq] at hm
    have hz1_le : (z : ℝ) + 1 ≤ ((z₀ : ℝ) + 1) ^ 2 :=
      by exact_mod_cast (by exact_mod_cast hm : z < (z₀ + 1) ^ 2)
    have hlog_R := Real.log_lt_log (by positivity) ((Nat.lt_floor_add_one R).trans_le hz1_le)
    dsimp only [R] at hlog_R; rw [Real.log_rpow hY_pos, Real.log_pow, Nat.cast_ofNat] at hlog_R
    linarith only [hlog_R]
  let P : ℕ := pairSiftingProd a b z
  let a₂ : Fin 2 → ℤ := Fin.cons (a : ℤ) (fun _ ↦ (b : ℤ))
  let s := Int.linearFormsBoundingSieve 2 a₂ (fun _ ↦ 1) Y P (squarefree_pairSiftingProd a b z)
    (fun _ hp hpP ↦ pairSolutionCount_pos hab.le hp hpP)
    (fun _ hp hpP ↦ pairSolutionCount_lt hab.le hp hpP)
  have hS_pos : 0 < s.selbergSum z := lt_of_lt_of_le zero_lt_one (s.one_le_selbergSum hz1)
  have hmain : Y / s.selbergSum z ≤ 64 * ((E₀ : ℝ) / E₀.totient) ^ 2 * (Y / (Real.log Y) ^ 2) := by
    have h1 : (Real.log Y) ^ 2 / 64 ≤ ((E₀ : ℝ) / E₀.totient) ^ 2 * s.selbergSum z :=
      ((show (Real.log Y) ^ 2 / 64 = (Real.log Y / 8) ^ 2 by ring).trans_le
        (pow_le_pow_left₀ (by positivity) hlog_z₀ 2)).trans
        (log_sqrt_add_one_sq_le_selbergSum_pair ha hab Y z)
    rw [div_le_iff₀ hS_pos]
    calc Y = (64 * Y / (Real.log Y) ^ 2) * ((Real.log Y) ^ 2 / 64) := by field_simp
      _ ≤ (64 * Y / (Real.log Y) ^ 2) * (((E₀ : ℝ) / E₀.totient) ^ 2 * s.selbergSum z) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 64 * ((E₀ : ℝ) / E₀.totient) ^ 2 * (Y / (Real.log Y) ^ 2) * s.selbergSum z := by ring
  have hrem_sum : (∑ d₁ ∈ P.divisors.filter (· ≤ z), ∑ d₂ ∈ P.divisors.filter (· ≤ z),
        (Int.linearFormSolutionCount 2 a₂ (fun _ ↦ 1) (d₁.lcm d₂) : ℝ)) ≤
      (z : ℝ) ^ 2 * (1 + Real.log (z : ℝ)) ^ 2 := by
    have hpt : ∀ d₁ ∈ P.divisors.filter (· ≤ z), ∀ d₂ ∈ P.divisors.filter (· ≤ z),
        (Int.linearFormSolutionCount 2 a₂ (fun _ ↦ 1) (d₁.lcm d₂) : ℝ) ≤
          (d₁.divisors.card : ℝ) * d₂.divisors.card := fun d₁ hd₁ d₂ hd₂ ↦ by
      rw [linearFormSolutionCount_pair_eq_card_divisors hab.le
        (Nat.lcm_dvd (Nat.dvd_of_mem_divisors (mem_filter.mp hd₁).1)
          (Nat.dvd_of_mem_divisors (mem_filter.mp hd₂).1))]
      exact_mod_cast (Finset.card_le_card (Nat.divisors_subset_of_dvd
        (mul_ne_zero (Nat.pos_of_mem_divisors (mem_filter.mp hd₁).1).ne'
          (Nat.pos_of_mem_divisors (mem_filter.mp hd₂).1).ne')
        (Nat.lcm_dvd_mul d₁ d₂))).trans (Nat.card_divisors_mul_le d₁ d₂)
    have hsum_d : (∑ d ∈ P.divisors.filter (· ≤ z), (d.divisors.card : ℝ)) ≤
        (z : ℝ) * (1 + Real.log (z : ℝ)) :=
      (Finset.sum_le_sum_of_subset_of_nonneg (fun d hd ↦ mem_Icc.mpr
        ⟨Nat.pos_of_mem_divisors (mem_filter.mp hd).1, (mem_filter.mp hd).2⟩)
        fun _ _ _ ↦ by positivity).trans (sum_Icc_card_divisors_le_mul_one_add_log z le_rfl)
    refine ((Finset.sum_le_sum fun d₁ hd₁ ↦ Finset.sum_le_sum (hpt d₁ hd₁)).trans_eq ?_).trans
      ((pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ by positivity) hsum_d 2).trans_eq (by ring))
    rw [sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
  have herr : 2 * (z : ℝ) + (z : ℝ) ^ 2 * (1 + Real.log (z : ℝ)) ^ 2 ≤
      38400 * ((E₀ : ℝ) / E₀.totient) ^ 2 * (Y / (Real.log Y) ^ 2) := by
    have hz_sq_sqrt : (z : ℝ) ^ 2 ≤ Real.sqrt Y :=
      (pow_le_pow_left₀ (Nat.cast_nonneg z) hz_le_R 2).trans_eq <| by
        dsimp only [R]; rw [← Real.rpow_natCast, ← Real.rpow_mul hY_pos.le, Real.sqrt_eq_rpow]
        norm_num
    have hz_sqrt : (z : ℝ) ≤ Real.sqrt Y :=
      (le_self_pow₀ (by exact_mod_cast hz1 : (1 : ℝ) ≤ z) (by decide)).trans hz_sq_sqrt
    have hlog_z : 1 + Real.log (z : ℝ) ≤ 2 * Real.log Y := by
      have h1 : Real.log (z : ℝ) ≤ Real.log Y / 4 :=
        (Real.log_le_log (by exact_mod_cast hz1) hz_le_R).trans_eq <| by
          dsimp only [R]; rw [Real.log_rpow hY_pos]; ring
      linarith
    have h1log_nn : 0 ≤ 1 + Real.log (z : ℝ) := by
      linarith [Real.log_nonneg (by exact_mod_cast hz1 : (1 : ℝ) ≤ z)]
    have hpoly : 2 * (z : ℝ) + (z : ℝ) ^ 2 * (1 + Real.log (z : ℝ)) ^ 2 ≤
        10 * Real.sqrt Y * (Real.log Y) ^ 3 := by
      have ht2 : (z : ℝ) ^ 2 * (1 + Real.log (z : ℝ)) ^ 2 ≤
          Real.sqrt Y * (4 * (Real.log Y) ^ 2) :=
        mul_le_mul hz_sq_sqrt ((pow_le_pow_left₀ h1log_nn hlog_z 2).trans_eq (by ring))
          (pow_nonneg h1log_nn 2) (Real.sqrt_nonneg Y)
      have ht2' : 0 ≤ 4 * (Real.sqrt Y * (Real.log Y) ^ 2) * (Real.log Y - 1) :=
        mul_nonneg (by positivity) (by linarith)
      have ht1 : 2 * (z : ℝ) ≤ 2 * Real.sqrt Y * (Real.log Y) ^ 3 :=
        (by linarith only [hz_sqrt] : 2 * (z : ℝ) ≤ 2 * Real.sqrt Y * 1).trans
          (mul_le_mul_of_nonneg_left (one_le_pow₀ hlog1) (by positivity))
      linarith
    have hexp5 : (Real.log Y) ^ 5 ≤ 3840 * Real.sqrt Y := by
      have h1 := Real.pow_div_factorial_le_exp (Real.log Y / 2) (by positivity) 5
      rw [show Real.exp (Real.log Y / 2) = Real.sqrt Y by
          rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hY_pos]; congr 1; ring,
        div_pow, show (5 : ℕ).factorial = 120 by decide, Nat.cast_ofNat] at h1
      linarith [(div_le_iff₀ (by norm_num)).mp ((div_le_iff₀ (by norm_num)).mp h1)]
    have hY_bound : 10 * Real.sqrt Y * (Real.log Y) ^ 3 ≤ 38400 * (Y / (Real.log Y) ^ 2) := by
      rw [mul_div_assoc', le_div_iff₀ (pow_pos hlog_pos 2)]
      calc 10 * Real.sqrt Y * (Real.log Y) ^ 3 * (Real.log Y) ^ 2
          ≤ 10 * Real.sqrt Y * (3840 * Real.sqrt Y) := by
            rw [show 10 * Real.sqrt Y * (Real.log Y) ^ 3 * (Real.log Y) ^ 2 =
              10 * Real.sqrt Y * (Real.log Y) ^ 5 by ring]
            exact mul_le_mul_of_nonneg_left hexp5 (by positivity)
        _ = 38400 * Y := by
            rw [show 10 * Real.sqrt Y * (3840 * Real.sqrt Y) =
              38400 * (Real.sqrt Y * Real.sqrt Y) by ring, Real.mul_self_sqrt hY_pos.le]
    exact (hpoly.trans hY_bound).trans (by
      simpa only [mul_one] using mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hphi_ge1 (by norm_num : (0 : ℝ) ≤ 38400)) (by positivity))
  have hsift := Int.linearFormsSiftedCount_le_div_selbergSum_add 2 a₂ (fun _ ↦ 1) Y P
    (squarefree_pairSiftingProd a b z)
    (fun _ hp hpP ↦ pairSolutionCount_pos hab.le hp hpP)
    (fun _ hp hpP ↦ pairSolutionCount_lt hab.le hp hpP) hz1
  rw [max_eq_left hY_pos.le] at hsift
  have hcard_le : ((Finset.Icc 1 ⌊Y⌋₊).filter
      (fun d : ℕ ↦ (a * d + 1).Prime ∧ (b * d + 1).Prime)).card ≤
      Int.linearFormsPrimeCount 2 a₂ (fun _ ↦ 1) Y := by
    rw [Int.linearFormsPrimeCount_def]
    refine Finset.card_le_card fun d hd ↦ ?_
    rcases mem_filter.mp hd with ⟨hdI, hpa_pr, hpb_pr⟩
    rw [Int.mem_linearFormsPrimeFinset_iff, Fin.forall_fin_two]
    exact ⟨mem_Icc.mp hdI, ⟨a * d + 1, hpa_pr, by simp [a₂]⟩, ⟨b * d + 1, hpb_pr, by simp [a₂]⟩⟩
  have hred : (((Finset.Icc 1 ⌊Y⌋₊).filter
      (fun d : ℕ ↦ (a * d + 1).Prime ∧ (b * d + 1).Prime)).card : ℝ) ≤
      2 * (z : ℝ) + (Int.linearFormsSiftedCount 2 a₂ (fun _ ↦ 1) Y P : ℝ) := by
    have ha_ne : ∀ i : Fin 2, a₂ i ≠ 0 := Fin.forall_fin_two.mpr
      ⟨Int.ofNat_ne_zero.mpr (by omega), Int.ofNat_ne_zero.mpr (by omega)⟩
    exact_mod_cast hcard_le.trans (Int.linearFormsPrimeCount_le_mul_add_siftedCount_of_dvd_le 2
      ha_ne Y fun _ hp hpP ↦ (prime_dvd_pairSiftingProd_props hp hpP).1)
  have hcomb : (((Finset.Icc 1 ⌊Y⌋₊).filter
      (fun d : ℕ ↦ (a * d + 1).Prime ∧ (b * d + 1).Prime)).card : ℝ) ≤
      (64 + 38400) * ((E₀ : ℝ) / E₀.totient) ^ 2 * (Y / (Real.log Y) ^ 2) := by
    dsimp only [s] at hmain; linarith only [hred, hsift, hmain, hrem_sum, herr]
  exact hcomb.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by norm_num : (64 + 38400 : ℝ) ≤ 2 ^ 16) (by positivity))
    (by positivity))

end PairLinearFormSieve

/-! ### Higher Totient-Ratio Moments and Shifted-Prime Divisor-Totient Sum -/

section TotientMomentsAndShiftedPrimes

private lemma sum_biUnion_le_of_nonneg {ι α : Type*} [DecidableEq α] {s : Finset ι}
    {t : ι → Finset α} {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have h := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
    linarith [Finset.sum_nonneg fun x (_ : x ∈ t a ∩ s.biUnion t) ↦ hf x]

private lemma div_totient_mul_le {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (((m * n : ℕ) : ℝ) / (m * n).totient) ≤
      ((m : ℝ) / m.totient) * ((n : ℝ) / n.totient) := by
  have hmt : (0 : ℝ) < m.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hm)
  have hnt : (0 : ℝ) < n.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hn)
  rw [Nat.cast_mul, ← mul_div_mul_comm]
  exact div_le_div_of_nonneg_left (by positivity) (mul_pos hmt hnt)
    (by exact_mod_cast Nat.totient_mul_le m n)

/-- For every integer $n \ge 1$, the totient ratio $n / \varphi(n)$ is bounded above by the square
of the reciprocal divisor sum $\sigma_{-1}(n)^2$. -/
theorem div_totient_le_reciprocalDivisorSum_sq {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) / n.totient ≤ (Nat.reciprocalDivisorSum n) ^ 2 := by
  have hpf : ∀ (T : Finset ℕ) (f : ℕ → ℕ), (∀ p ∈ T, p.Prime ∧ 1 ≤ f p) →
      (((∏ p ∈ T, p ^ f p : ℕ) : ℝ) / (∏ p ∈ T, p ^ f p).totient) ≤
        (Nat.reciprocalDivisorSum (∏ p ∈ T, p ^ f p)) ^ 2 := fun T f ↦ by
    induction T using Finset.cons_induction with
    | empty => intro _; simp
    | cons p R hpR ih =>
      intro hTR
      rcases hTR p (mem_cons_self p R) with ⟨hp, hfp⟩
      have hR : ∀ q ∈ R, q.Prime ∧ 1 ≤ f q := fun q hq ↦ hTR q (mem_cons_of_mem hq)
      have hcop : (p ^ f p).Coprime (∏ q ∈ R, q ^ f q) := Nat.Coprime.prod_right fun q hq ↦
        ((Nat.coprime_primes hp (hR q hq).1).mpr fun heq ↦ hpR (heq ▸ hq)).pow _ _
      rw [prod_cons, Nat.totient_mul hcop, Nat.reciprocalDivisorSum_mul_of_coprime hcop, mul_pow,
        Nat.cast_mul, Nat.cast_mul, mul_div_mul_comm]
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
      have hp_pos : (0 : ℝ) < p := by linarith
      have htot_eq : (((p ^ f p : ℕ) : ℝ) / (p ^ f p).totient) = (p : ℝ) / ((p : ℝ) - 1) := by
        rw [Nat.totient_prime_pow hp hfp,
          show p ^ f p = p ^ (f p - 1) * p by rw [← pow_succ, Nat.sub_add_cancel hfp],
          Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hp.one_le, Nat.cast_one,
          mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr (pow_ne_zero _ hp.ne_zero))]
      have hrec_ge : 1 + (p : ℝ)⁻¹ ≤ Nat.reciprocalDivisorSum (p ^ f p) := by
        rw [Nat.reciprocalDivisorSum_def]
        have hsub : ({1, p} : Finset ℕ) ⊆ (p ^ f p).divisors := fun d hd ↦ by
          rcases mem_insert.mp hd with rfl | hdp
          · exact Nat.one_mem_divisors.mpr (pow_ne_zero _ hp.ne_zero)
          · rw [mem_singleton.mp hdp]
            exact Nat.mem_divisors.mpr ⟨dvd_pow_self p (by omega), pow_ne_zero _ hp.ne_zero⟩
        exact (by rw [Finset.sum_pair hp.ne_one.symm]; simp :
          1 + (p : ℝ)⁻¹ = ∑ d ∈ ({1, p} : Finset ℕ), (d : ℝ)⁻¹).trans_le
          (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity)
      have hrat : (p : ℝ) / ((p : ℝ) - 1) ≤ (1 + (p : ℝ)⁻¹) ^ 2 := by
        rw [show (1 + (p : ℝ)⁻¹) ^ 2 = ((p : ℝ) + 1) ^ 2 / (p : ℝ) ^ 2 by field_simp [hp_pos.ne'],
          div_le_div_iff₀ (by linarith) (pow_pos hp_pos 2)]
        nlinarith
      exact mul_le_mul ((htot_eq.trans_le hrat).trans (pow_le_pow_left₀ (by positivity) hrec_ge 2))
        (ih hR) (by positivity) (sq_nonneg _)
  have key := hpf n.primeFactors n.factorization fun p hp ↦
    ⟨Nat.prime_of_mem_primeFactors hp, Nat.Prime.factorization_pos_of_dvd
      (Nat.prime_of_mem_primeFactors hp) (by omega) (Nat.dvd_of_mem_primeFactors hp)⟩
  rwa [← Nat.prod_primeFactors_pow_factorization (Nat.pos_iff_ne_zero.mp hn)] at key

/-- For every exponent $m \in \mathbb{N}$, there exists $C > 0$ such that
$\sum_{n=1}^N (n / \varphi(n))^m \le C N$ for all $N \in \mathbb{N}$. -/
theorem exists_const_sum_div_totient_pow_le_nat (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ,
      (∑ n ∈ Finset.Icc 1 N, ((n : ℝ) / n.totient) ^ m) ≤ C * (N : ℝ) := by
  obtain ⟨C, hC_pos, hC⟩ := Nat.exists_const_sum_reciprocalDivisorSum_pow_le_nat (2 * m)
  refine ⟨C, hC_pos, fun N ↦ (Finset.sum_le_sum fun n hn ↦ ?_).trans (hC N)⟩
  simpa only [← pow_mul] using
    pow_le_pow_left₀ (by positivity) (div_totient_le_reciprocalDivisorSum_sq (mem_Icc.mp hn).1) m

private lemma exists_const_sum_div_totient_pow_div_le (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ}, 1 ≤ N →
      (∑ n ∈ Icc 1 N, ((n : ℝ) / n.totient) ^ m / (n : ℝ)) ≤ C * (1 + Real.log (N : ℝ)) := by
  obtain ⟨Cm, hCm_pos, hCm⟩ := exists_const_sum_div_totient_pow_le_nat m
  refine ⟨4 * Cm, by positivity, fun {N} hN ↦ ?_⟩
  let K : ℕ := Nat.log 2 N
  let B : ℕ → Finset ℕ := fun k ↦ Ico (2 ^ k) (2 ^ (k + 1))
  have hcov : Icc 1 N ⊆ (range (K + 1)).biUnion B := fun n hn ↦ by
    rcases mem_Icc.mp hn with ⟨hn1, hnN⟩
    exact mem_biUnion.mpr ⟨Nat.log 2 n, mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right hnN)),
      mem_Ico.mpr ⟨Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self one_lt_two n⟩⟩
  have hblock : ∀ k : ℕ, (∑ n ∈ B k, ((n : ℝ) / n.totient) ^ m / (n : ℝ)) ≤ 2 * Cm := fun k ↦ by
    have hsub : B k ⊆ Icc 1 (2 ^ (k + 1)) := fun n hn ↦
      mem_Icc.mpr ⟨Nat.one_le_two_pow.trans (mem_Ico.mp hn).1, (mem_Ico.mp hn).2.le⟩
    calc (∑ n ∈ B k, ((n : ℝ) / n.totient) ^ m / (n : ℝ))
        ≤ (∑ n ∈ B k, ((n : ℝ) / n.totient) ^ m) / ((2 ^ k : ℕ) : ℝ) := by
          rw [Finset.sum_div]
          exact Finset.sum_le_sum fun n hn ↦ div_le_div_of_nonneg_left (by positivity)
            (by positivity) (by exact_mod_cast (mem_Ico.mp hn).1)
      _ ≤ (Cm * ((2 ^ (k + 1) : ℕ) : ℝ)) / ((2 ^ k : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right ((Finset.sum_le_sum_of_subset_of_nonneg hsub
            fun _ _ _ ↦ by positivity).trans (hCm (2 ^ (k + 1)))) (by positivity)
      _ = 2 * Cm := by push_cast; rw [pow_succ]; field_simp
  have hK_le : ((K + 1 : ℕ) : ℝ) ≤ 2 * (1 + Real.log (N : ℝ)) := by
    have hlogK := Real.log_le_log (by positivity)
      (by exact_mod_cast Nat.pow_log_le_self 2 (by omega) : (2 : ℝ) ^ K ≤ N)
    rw [Real.log_pow] at hlogK
    push_cast
    nlinarith [Real.half_le_log_two, Real.log_nonneg (by exact_mod_cast hN : (1 : ℝ) ≤ N),
      Nat.cast_nonneg (α := ℝ) K]
  calc (∑ n ∈ Icc 1 N, ((n : ℝ) / n.totient) ^ m / (n : ℝ))
      ≤ ∑ k ∈ range (K + 1), ∑ n ∈ B k, ((n : ℝ) / n.totient) ^ m / (n : ℝ) :=
        (Finset.sum_le_sum_of_subset_of_nonneg hcov fun _ _ _ ↦ by positivity).trans
          (sum_biUnion_le_of_nonneg fun _ ↦ by positivity)
    _ ≤ ((K + 1 : ℕ) : ℝ) * (2 * Cm) :=
        (Finset.sum_le_sum fun k _ ↦ hblock k).trans_eq
          (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
    _ ≤ 4 * Cm * (1 + Real.log (N : ℝ)) :=
        (mul_le_mul_of_nonneg_right hK_le (by positivity)).trans_eq (by ring)

private lemma exists_const_sum_Icc_div_totient_pow_div_sq_le (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {R : ℕ}, 1 ≤ R → ∀ N : ℕ,
      (∑ r ∈ Icc R N, ((r : ℝ) / r.totient) ^ m / (r : ℝ) ^ 2) ≤ C / (R : ℝ) := by
  obtain ⟨Cm, hCm_pos, hCm⟩ := exists_const_sum_div_totient_pow_le_nat m
  refine ⟨4 * Cm, by positivity, fun {R} hR N ↦ ?_⟩
  have hR_pos : (0 : ℝ) < R := by exact_mod_cast hR
  let B : ℕ → Finset ℕ := fun k ↦ Ico (2 ^ k * R) (2 ^ (k + 1) * R)
  have hcov : Icc R N ⊆ (range (N + 1)).biUnion B := fun r hr ↦ by
    rcases mem_Icc.mp hr with ⟨hrR, hrN⟩
    set q : ℕ := r / R
    have hq1 : 1 ≤ q := (Nat.le_div_iff_mul_le hR).mpr (by omega)
    set k : ℕ := Nat.log 2 q
    have hk_lt : k < N + 1 :=
      Nat.lt_succ_of_le ((Nat.lt_pow_self one_lt_two).le.trans
        ((Nat.pow_log_le_self 2 (by omega : q ≠ 0)).trans ((Nat.div_le_self r R).trans hrN)))
    have hlo : 2 ^ k * R ≤ r :=
      (Nat.mul_le_mul_right R (Nat.pow_log_le_self 2 (by omega))).trans (Nat.div_mul_le_self r R)
    have hdiv : R * q + r % R = r := Nat.div_add_mod r R
    have hhi : r < 2 ^ (k + 1) * R := lt_of_lt_of_le (by nlinarith [Nat.mod_lt r hR])
      (Nat.mul_le_mul_right R (Nat.lt_pow_succ_log_self one_lt_two q))
    exact mem_biUnion.mpr ⟨k, mem_range.mpr hk_lt, mem_Ico.mpr ⟨hlo, hhi⟩⟩
  have hblock : ∀ k : ℕ, (∑ r ∈ B k, ((r : ℝ) / r.totient) ^ m / (r : ℝ) ^ 2) ≤
      (2 * Cm / (R : ℝ)) * (1 / 2 : ℝ) ^ k := fun k ↦ by
    have hsub : B k ⊆ Icc 1 (2 ^ (k + 1) * R) := fun r hr ↦
      mem_Icc.mpr ⟨(Nat.mul_pos (pow_pos Nat.two_pos k) hR).trans_le (mem_Ico.mp hr).1,
        (mem_Ico.mp hr).2.le⟩
    calc (∑ r ∈ B k, ((r : ℝ) / r.totient) ^ m / (r : ℝ) ^ 2)
        ≤ (∑ r ∈ B k, ((r : ℝ) / r.totient) ^ m) / ((2 ^ k * R : ℕ) : ℝ) ^ 2 := by
          rw [Finset.sum_div]
          exact Finset.sum_le_sum fun r hr ↦ div_le_div_of_nonneg_left (by positivity)
            (by positivity) (pow_le_pow_left₀ (by positivity)
              (by exact_mod_cast (mem_Ico.mp hr).1) 2)
      _ ≤ (Cm * ((2 ^ (k + 1) * R : ℕ) : ℝ)) / ((2 ^ k * R : ℕ) : ℝ) ^ 2 :=
          div_le_div_of_nonneg_right ((Finset.sum_le_sum_of_subset_of_nonneg hsub
            fun _ _ _ ↦ by positivity).trans (hCm (2 ^ (k + 1) * R))) (by positivity)
      _ = (2 * Cm / (R : ℝ)) * (1 / 2 : ℝ) ^ k := by
          push_cast; rw [pow_succ, one_div_pow]; field_simp [hR_pos.ne']
  have hgeom : (∑ k ∈ range (N + 1), (1 / 2 : ℝ) ^ k) ≤ 2 := by
    rw [geom_sum_eq (by norm_num),
      show ((1 / 2 : ℝ) ^ (N + 1) - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ (N + 1) by ring]
    linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (N + 1)]
  calc (∑ r ∈ Icc R N, ((r : ℝ) / r.totient) ^ m / (r : ℝ) ^ 2)
      ≤ ∑ k ∈ range (N + 1), ∑ r ∈ B k, ((r : ℝ) / r.totient) ^ m / (r : ℝ) ^ 2 :=
        (Finset.sum_le_sum_of_subset_of_nonneg hcov fun _ _ _ ↦ by positivity).trans
          (sum_biUnion_le_of_nonneg fun _ ↦ by positivity)
    _ ≤ (2 * Cm / (R : ℝ)) * ∑ k ∈ range (N + 1), (1 / 2 : ℝ) ^ k :=
        (Finset.sum_le_sum fun k _ ↦ hblock k).trans_eq (Finset.mul_sum _ _ _).symm
    _ ≤ 4 * Cm / (R : ℝ) :=
        (mul_le_mul_of_nonneg_left hgeom (by positivity)).trans_eq (by ring)

private lemma div_totient_eq_sum_divisors_squarefree_inv_totient {d : ℕ} (hd : 1 ≤ d) :
    (d : ℝ) / d.totient =
      ∑ r ∈ d.divisors, if Squarefree r then (r.totient : ℝ)⁻¹ else 0 := by
  have hd0 : d ≠ 0 := by omega
  have htot_prod : ∀ {S : Finset ℕ}, (∀ p ∈ S, p.Prime) →
      (∏ p ∈ S, p).totient = ∏ p ∈ S, p.totient := fun {S} ↦ by
    induction S using Finset.cons_induction with
    | empty => intro _; simp
    | cons p T hpT ih =>
      intro hST
      have hp := hST p (mem_cons_self p T)
      have hcop : p.Coprime (∏ q ∈ T, q) := Nat.Coprime.prod_right fun q hq ↦
        (Nat.coprime_primes hp (hST q (mem_cons_of_mem hq))).mpr fun heq ↦ hpT (heq ▸ hq)
      rw [prod_cons, prod_cons, Nat.totient_mul hcop, ih fun q hq ↦ hST q (mem_cons_of_mem hq)]
  rw [Nat.div_totient_eq_prod_primeFactors hd0, ← Finset.sum_filter,
    show (∏ p ∈ d.primeFactors, (p : ℝ) / ((p : ℝ) - 1)) =
        ∏ p ∈ d.primeFactors, (1 + (p.totient : ℝ)⁻¹) by
      refine Finset.prod_congr rfl fun p hp ↦ ?_
      have hpr := Nat.prime_of_mem_primeFactors hp
      have hp1 : (p : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hpr.ne_one)
      rw [Nat.totient_prime hpr, Nat.cast_sub hpr.one_le, Nat.cast_one]
      field_simp [hp1]; ring,
    Finset.prod_one_add]
  refine Finset.sum_bij (fun (s : Finset ℕ) _ ↦ ∏ p ∈ s, p) (fun s hs ↦ ?_)
    (fun s₁ hs₁ s₂ hs₂ heq ↦ ?_) (fun r hr ↦ ?_) (fun s hs ↦ ?_)
  · have hs' := mem_powerset.mp hs
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨(Finset.prod_dvd_prod_of_subset _ _ id hs').trans
      (Nat.prod_primeFactors_dvd d), hd0⟩, Finset.squarefree_prod_of_pairwise_isCoprime
      (fun _ hp _ hq hne ↦ Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes
        (Nat.prime_of_mem_primeFactors (hs' hp)) (Nat.prime_of_mem_primeFactors (hs' hq))).mpr hne))
      (fun _ hp ↦ (Nat.prime_of_mem_primeFactors (hs' hp)).squarefree)⟩
  · rw [← Nat.primeFactors_prod fun _ hp ↦ Nat.prime_of_mem_primeFactors (mem_powerset.mp hs₁ hp),
      ← Nat.primeFactors_prod fun _ hp ↦ Nat.prime_of_mem_primeFactors (mem_powerset.mp hs₂ hp),
      heq]
  · rcases mem_filter.mp hr with ⟨hrd, hrsq⟩
    exact ⟨r.primeFactors, mem_powerset.mpr fun p hp ↦ Nat.mem_primeFactors.mpr
      ⟨Nat.prime_of_mem_primeFactors hp,
        (Nat.dvd_of_mem_primeFactors hp).trans (Nat.dvd_of_mem_divisors hrd), hd0⟩,
      Nat.prod_primeFactors_of_squarefree hrsq⟩
  · rw [htot_prod fun _ hp ↦ Nat.prime_of_mem_primeFactors (mem_powerset.mp hs hp),
      Nat.cast_prod, Finset.prod_inv_distrib]

private lemma card_divisors_le_two_mul_card_filter_sq_le {n : ℕ} (hn : 1 ≤ n) :
    n.divisors.card ≤ 2 * (n.divisors.filter (fun u ↦ u * u ≤ n)).card := by
  let A := n.divisors.filter (fun u ↦ u * u ≤ n)
  have hsub : n.divisors ⊆ A ∪ A.image (fun u ↦ n / u) := fun d hd ↦ by
    by_cases hdd : d * d ≤ n
    · exact mem_union_left _ (mem_filter.mpr ⟨hd, hdd⟩)
    · have hd_dvd := Nat.dvd_of_mem_divisors hd
      have hmul : d * (n / d) = n := Nat.mul_div_cancel' hd_dvd
      have hlt : n / d < d := by by_contra! hge; nlinarith [Nat.mul_le_mul_left d hge]
      exact mem_union_right _ (mem_image.mpr ⟨n / d, mem_filter.mpr
        ⟨Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hd_dvd, by omega⟩,
          by nlinarith [Nat.mul_le_mul_right (n / d) hlt.le]⟩,
        Nat.div_div_self hd_dvd (by omega)⟩)
  calc n.divisors.card ≤ (A ∪ A.image (fun u ↦ n / u)).card := Finset.card_le_card hsub
    _ ≤ A.card + (A.image (fun u ↦ n / u)).card := Finset.card_union_le _ _
    _ ≤ A.card + A.card := Nat.add_le_add_left Finset.card_image_le _
    _ = 2 * A.card := (two_mul _).symm

private lemma sum_divisors_div_totient_le_sum_Icc {m M : ℕ} (hm1 : 1 ≤ m) (hmM : m ≤ M) :
    (∑ d ∈ m.divisors, (d : ℝ) / d.totient) ≤
      ∑ r ∈ Icc 1 M, if r ∣ m then (r.totient : ℝ)⁻¹ * ((m / r).divisors.card : ℝ) else 0 := by
  have h1 : (∑ d ∈ m.divisors, (d : ℝ) / d.totient) ≤
      ∑ d ∈ m.divisors, ∑ r ∈ m.divisors, if r ∣ d then (r.totient : ℝ)⁻¹ else 0 :=
    Finset.sum_le_sum fun d hd ↦ by
      rw [div_totient_eq_sum_divisors_squarefree_inv_totient (Nat.pos_of_mem_divisors hd),
        ← Finset.sum_filter, ← Finset.sum_filter]
      exact Finset.sum_le_sum_of_subset_of_nonneg (fun r hr ↦ mem_filter.mpr
        ⟨Nat.mem_divisors.mpr ⟨(Nat.dvd_of_mem_divisors (mem_filter.mp hr).1).trans
          (Nat.dvd_of_mem_divisors hd), by omega⟩, Nat.dvd_of_mem_divisors (mem_filter.mp hr).1⟩)
        fun _ _ _ ↦ by positivity
  refine h1.trans_eq ?_
  rw [Finset.sum_comm, ← Finset.sum_filter (s := Icc 1 M)]
  refine (Finset.sum_congr ?_ fun _ _ ↦ rfl).trans (Finset.sum_congr rfl fun r hr ↦ ?_)
  · ext r; simp only [Nat.mem_divisors, mem_filter, mem_Icc]
    exact ⟨fun ⟨hrd, _⟩ ↦ ⟨⟨Nat.pos_of_dvd_of_pos hrd hm1, (Nat.le_of_dvd hm1 hrd).trans hmM⟩,
      hrd⟩, fun ⟨_, hrd⟩ ↦ ⟨hrd, by omega⟩⟩
  · have hr_dvd := (mem_filter.mp hr).2
    have hr_pos : 0 < r := (mem_Icc.mp (mem_filter.mp hr).1).1
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    congr 2
    have himg : m.divisors.filter (r ∣ ·) = (m / r).divisors.image (r * ·) := by
      ext d; simp only [mem_filter, Nat.mem_divisors, mem_image]
      exact ⟨fun ⟨⟨hdm, _⟩, k, hdk⟩ ↦ ⟨k, ⟨(mul_dvd_mul_iff_left hr_pos.ne').mp
        (by rwa [← hdk, Nat.mul_div_cancel' hr_dvd]),
        fun hq0 ↦ by have := Nat.mul_div_cancel' hr_dvd; rw [hq0, mul_zero] at this; omega⟩,
        hdk.symm⟩, fun ⟨k, ⟨hk, _⟩, hdk⟩ ↦ hdk ▸
          ⟨⟨(Nat.mul_div_cancel' hr_dvd) ▸ mul_dvd_mul_left r hk, by omega⟩, dvd_mul_right r k⟩⟩
    rw [himg, Finset.card_image_of_injective _ (mul_right_injective₀ hr_pos.ne')]

private lemma prime_divisor_sum_small_r_le {t : ℝ} (ht : 2 ≤ t) {r : ℕ}
    (hr : r ∈ (Icc 1 ⌊t⌋₊).filter (fun r : ℕ ↦ r ^ 4 ≤ ⌊t⌋₊)) :
    (r.totient : ℝ)⁻¹ * (∑ p ∈ (Nat.primesLE ⌊t⌋₊).filter (fun p ↦ r ∣ p - 1),
      (((p - 1) / r).divisors.card : ℝ)) ≤
      576 * t * (((r : ℝ) / r.totient) ^ 2 / (r : ℝ) ^ 2) := by
  have ht_pos : 0 < t := by linarith
  have ht1 : 1 < t := by linarith
  have hlogt_pos : 0 < Real.log t := Real.log_pos ht1
  rcases mem_filter.mp hr with ⟨hrI, hr4⟩
  have hr1 : 1 ≤ r := (mem_Icc.mp hrI).1
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast hr1
  have hrtot_pos : (0 : ℝ) < r.totient := by exact_mod_cast Nat.totient_pos.mpr hr1
  have hr4_t : (r : ℝ) ^ 4 ≤ t :=
    (by exact_mod_cast hr4 : (r : ℝ) ^ 4 ≤ (⌊t⌋₊ : ℝ)).trans (Nat.floor_le ht_pos.le)
  let U : ℕ := ⌊Real.sqrt (t / (r : ℝ))⌋₊
  have hU_le : U ≤ ⌊t⌋₊ := Nat.floor_mono <|
    (Real.sqrt_le_sqrt (_root_.div_le_self ht_pos.le (by exact_mod_cast hr1))).trans <| by
      simpa only [Real.sqrt_sq ht_pos.le] using
        Real.sqrt_le_sqrt (le_self_pow₀ ht1.le (by decide : (2 : ℕ) ≠ 0))
  have hp_div : ∀ p ∈ (Nat.primesLE ⌊t⌋₊).filter (fun p ↦ r ∣ p - 1),
      (((p - 1) / r).divisors.card : ℝ) ≤
        2 * ∑ u ∈ Icc 1 U, if r * u ∣ p - 1 then (1 : ℝ) else 0 := fun p hp ↦ by
    rcases mem_filter.mp hp with ⟨hpL, hrp⟩
    rcases Nat.mem_primesLE.mp hpL with ⟨hpt, hpr⟩
    have hn1 : 1 ≤ (p - 1) / r := Nat.div_pos (Nat.le_of_dvd (by have := hpr.two_le; omega) hrp) hr1
    refine (by exact_mod_cast card_divisors_le_two_mul_card_filter_sq_le hn1 :
      (((p - 1) / r).divisors.card : ℝ) ≤
        2 * ((((p - 1) / r).divisors.filter (fun u ↦ u * u ≤ (p - 1) / r)).card : ℝ)).trans
      (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast Finset.card_le_card fun u hu ↦ by
      rcases mem_filter.mp hu with ⟨hud, hu_sq⟩
      have hu_le_U : u ≤ U := (Nat.le_floor_iff (Real.sqrt_nonneg _)).mpr <|
        Real.le_sqrt_of_sq_le <| by
          rw [sq, le_div_iff₀ hr_pos]
          have h1 : u * u * r ≤ p - 1 :=
            (Nat.mul_le_mul_right r hu_sq).trans_eq (Nat.div_mul_cancel hrp)
          exact (by exact_mod_cast h1.trans (by omega : p - 1 ≤ ⌊t⌋₊) :
            (u : ℝ) * (u : ℝ) * (r : ℝ) ≤ (⌊t⌋₊ : ℝ)).trans (Nat.floor_le ht_pos.le)
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hud, hu_le_U⟩,
        (Nat.mul_div_cancel' hrp) ▸ mul_dvd_mul_left r (Nat.dvd_of_mem_divisors hud)⟩
  have hu_bt : ∀ u ∈ Icc 1 U,
      (∑ p ∈ (Nat.primesLE ⌊t⌋₊).filter (fun p ↦ r ∣ p - 1),
        if r * u ∣ p - 1 then (1 : ℝ) else 0) ≤
        24 * (t / Real.log t) * (r.totient : ℝ)⁻¹ * (u.totient : ℝ)⁻¹ := fun u hu ↦ by
    have hu1 : 1 ≤ u := (mem_Icc.mp hu).1
    have hu_le : (u : ℝ) ≤ Real.sqrt (t / (r : ℝ)) :=
      (Nat.le_floor_iff (Real.sqrt_nonneg _)).mp (mem_Icc.mp hu).2
    have hru_sq : (r : ℝ) * (u : ℝ) ^ 2 ≤ t :=
      (mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (Nat.cast_nonneg u) hu_le 2).trans_eq
        (Real.sq_sqrt (by positivity))) hr_pos.le).trans_eq (mul_div_cancel₀ t hr_pos.ne')
    have hru8 : ((r * u : ℕ) : ℝ) ^ 8 ≤ t ^ 5 := calc
      ((r * u : ℕ) : ℝ) ^ 8 = (r : ℝ) ^ 4 * ((r : ℝ) * (u : ℝ) ^ 2) ^ 4 := by push_cast; ring
      _ ≤ t * t ^ 4 := mul_le_mul hr4_t (pow_le_pow_left₀ (by positivity) hru_sq 4)
          (by positivity) ht_pos.le
      _ = t ^ 5 := by ring
    have hru_lt_t : ((r * u : ℕ) : ℝ) < t := by
      by_contra! hge
      linarith [pow_le_pow_left₀ ht_pos.le hge 8, pow_lt_pow_right₀ ht1 (by decide : 5 < 8)]
    have hlog_div : 3 * Real.log t ≤ 8 * Real.log (t / ((r * u : ℕ) : ℝ)) := by
      have hru_pos : (0 : ℝ) < ((r * u : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hr1 hu1
      have hpow_le : t ^ 3 ≤ (t / ((r * u : ℕ) : ℝ)) ^ 8 := by
        rw [div_pow, le_div_iff₀ (pow_pos hru_pos 8)]
        exact (mul_le_mul_of_nonneg_left hru8 (by positivity)).trans_eq (by ring)
      have hlog_p := Real.log_le_log (by positivity) hpow_le
      rw [Real.log_pow, Real.log_pow, Nat.cast_ofNat, Nat.cast_ofNat] at hlog_p; linarith
    have hcard_le : (∑ p ∈ (Nat.primesLE ⌊t⌋₊).filter (fun p ↦ r ∣ p - 1),
        if r * u ∣ p - 1 then (1 : ℝ) else 0) ≤ (Nat.primeCountingMod t (r * u) 1 : ℝ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
        Nat.primeCountingMod_one_right]
      exact_mod_cast Finset.card_le_card fun p hp ↦ by
        rcases mem_filter.mp hp with ⟨hp1, hrup⟩
        rcases Nat.mem_primesLE.mp (mem_filter.mp hp1).1 with ⟨hpt, hpr⟩
        exact Nat.mem_primesCongrOne_iff_le_floor.mpr
          ⟨hpr, hpt, (Nat.isPrimeCongrOne_iff_prime_and_dvd_sub_one.mpr ⟨hpr, hrup⟩).modEq⟩
    have hutot_pos : (0 : ℝ) < u.totient := by exact_mod_cast Nat.totient_pos.mpr hu1
    have hden : (r.totient : ℝ) * u.totient * (3 / 8 * Real.log t) ≤
        ((r * u).totient : ℝ) * Real.log (t / ((r * u : ℕ) : ℝ)) :=
      mul_le_mul (by exact_mod_cast Nat.totient_mul_le r u) (by linarith) (by positivity)
        (by positivity)
    refine (hcard_le.trans (Nat.primeCountingMod_le_nine_mul_div (Nat.mul_pos hr1 hu1) 1
      hru_lt_t)).trans ((mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left ht_pos.le (by positivity) hden) (by norm_num)).trans_eq ?_)
    field_simp [hrtot_pos.ne', hutot_pos.ne', hlogt_pos.ne']; ring
  have hsum_u : (∑ u ∈ Icc 1 U, (u.totient : ℝ)⁻¹) ≤ 12 * Real.log t := by
    have h1 : (∑ u ∈ Icc 1 U, (u.totient : ℝ)⁻¹) ≤ ∑ u ∈ Icc 1 ⌊t⌋₊, 1 / (u.totient : ℝ) := by
      simpa only [one_div] using Finset.sum_le_sum_of_subset_of_nonneg
        (Icc_subset_Icc_right hU_le) fun _ _ _ ↦ by positivity
    have h2 := Nat.sum_Icc_inv_totient_floor_le ht1.le
    rw [Real.log_mul (Real.exp_ne_zero 1) ht_pos.ne', Real.log_exp] at h2
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log t :=
      Real.half_le_log_two.trans (Real.log_le_log (by norm_num) ht)
    linarith
  calc (r.totient : ℝ)⁻¹ * (∑ p ∈ (Nat.primesLE ⌊t⌋₊).filter (fun p ↦ r ∣ p - 1),
          (((p - 1) / r).divisors.card : ℝ))
      ≤ (r.totient : ℝ)⁻¹ * (2 * ∑ u ∈ Icc 1 U,
          24 * (t / Real.log t) * (r.totient : ℝ)⁻¹ * (u.totient : ℝ)⁻¹) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine ((Finset.sum_le_sum hp_div).trans_eq ?_).trans
          (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hu_bt) (by norm_num))
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ = 48 * (t / Real.log t) * ((r.totient : ℝ)⁻¹) ^ 2 * ∑ u ∈ Icc 1 U, (u.totient : ℝ)⁻¹ := by
        rw [← Finset.mul_sum]; ring
    _ ≤ 48 * (t / Real.log t) * ((r.totient : ℝ)⁻¹) ^ 2 * (12 * Real.log t) :=
        mul_le_mul_of_nonneg_left hsum_u (by positivity)
    _ = 576 * t * (((r : ℝ) / r.totient) ^ 2 / (r : ℝ) ^ 2) := by
        field_simp [hlogt_pos.ne', hr_pos.ne', hrtot_pos.ne']; ring

/-- There exists an absolute constant $C > 0$ such that for every real $t \ge 2$,
$\sum_{p \le \lfloor t \rfloor_+} \sum_{d \mid p - 1} \frac{d}{\varphi(d)} \le C t$. -/
theorem exists_sum_primesLE_sum_divisors_div_totient_le :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 2 ≤ t →
      (∑ p ∈ Nat.primesLE ⌊t⌋₊, ∑ d ∈ (p - 1).divisors, (d : ℝ) / d.totient) ≤ C * t := by
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := exists_const_sum_Icc_div_totient_pow_div_sq_le 2
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := exists_const_sum_Icc_div_totient_pow_div_sq_le 1
  refine ⟨576 * C₂ + 4 * C₁, by positivity, fun t ht ↦ ?_⟩
  have ht_pos : 0 < t := by linarith
  have hswap : (∑ p ∈ Nat.primesLE ⌊t⌋₊, ∑ d ∈ (p - 1).divisors, (d : ℝ) / d.totient) ≤
      ∑ r ∈ Icc 1 ⌊t⌋₊, (r.totient : ℝ)⁻¹ *
        ∑ p ∈ (Nat.primesLE ⌊t⌋₊).filter (fun p ↦ r ∣ p - 1),
          (((p - 1) / r).divisors.card : ℝ) := by
    refine (Finset.sum_le_sum (g := fun p : ℕ ↦ ∑ r ∈ Icc 1 ⌊t⌋₊,
      if r ∣ p - 1 then (r.totient : ℝ)⁻¹ * (((p - 1) / r).divisors.card : ℝ) else 0)
      fun p hp ↦ ?_).trans_eq ?_
    · rcases Nat.mem_primesLE.mp hp with ⟨hpt, hpr⟩
      exact sum_divisors_div_totient_le_sum_Icc (by have := hpr.two_le; omega) (by omega)
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun r _ ↦ by rw [← Finset.sum_filter, Finset.mul_sum]
  refine hswap.trans ?_
  rw [← Finset.sum_filter_add_sum_filter_not (Icc 1 ⌊t⌋₊) (fun r : ℕ ↦ r ^ 4 ≤ ⌊t⌋₊)]
  have hsmall : (∑ r ∈ (Icc 1 ⌊t⌋₊).filter (fun r : ℕ ↦ r ^ 4 ≤ ⌊t⌋₊), (r.totient : ℝ)⁻¹ *
      ∑ p ∈ (Nat.primesLE ⌊t⌋₊).filter (fun p ↦ r ∣ p - 1),
        (((p - 1) / r).divisors.card : ℝ)) ≤ 576 * C₂ * t := by
    have h1 : (∑ r ∈ (Icc 1 ⌊t⌋₊).filter (fun r : ℕ ↦ r ^ 4 ≤ ⌊t⌋₊), (r.totient : ℝ)⁻¹ *
        ∑ p ∈ (Nat.primesLE ⌊t⌋₊).filter (fun p ↦ r ∣ p - 1),
          (((p - 1) / r).divisors.card : ℝ)) ≤
        576 * t * ∑ r ∈ Icc 1 ⌊t⌋₊, ((r : ℝ) / r.totient) ^ 2 / (r : ℝ) ^ 2 := by
      refine (Finset.sum_le_sum fun r hr ↦ prime_divisor_sum_small_r_le ht hr).trans ?_
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset _ _) fun _ _ _ ↦ by positivity) (by positivity)
    exact h1.trans ((mul_le_mul_of_nonneg_left (hC₂ le_rfl ⌊t⌋₊) (by positivity)).trans_eq
      (by push_cast; ring))
  let T_hi := (Icc 1 ⌊t⌋₊).filter (fun r : ℕ ↦ ¬ r ^ 4 ≤ ⌊t⌋₊)
  suffices hlarge : (∑ r ∈ T_hi, (r.totient : ℝ)⁻¹ *
      ∑ p ∈ (Nat.primesLE ⌊t⌋₊).filter (fun p ↦ r ∣ p - 1),
        (((p - 1) / r).divisors.card : ℝ)) ≤ 4 * C₁ * t by linarith
  rcases T_hi.eq_empty_or_nonempty with hemp | hne
  · rw [hemp, Finset.sum_empty]; positivity
  let R₁ : ℕ := T_hi.min' hne
  have hR₁_mem : R₁ ∈ T_hi := Finset.min'_mem T_hi hne
  have hR₁_pos : 1 ≤ R₁ := (mem_Icc.mp (mem_filter.mp hR₁_mem).1).1
  have hlog_R₁ : 1 + Real.log t ≤ 4 * (R₁ : ℝ) := by
    have hR₁_gt : t < (R₁ : ℝ) ^ 4 := (Nat.lt_floor_add_one t).trans_le
      (by exact_mod_cast (Nat.lt_of_not_le (mem_filter.mp hR₁_mem).2 : ⌊t⌋₊ + 1 ≤ R₁ ^ 4))
    have h1 : Real.log t ≤ 4 * Real.log (R₁ : ℝ) := by
      simpa [Real.log_pow] using Real.log_le_log ht_pos hR₁_gt.le
    linarith [Real.log_le_sub_one_of_pos (by exact_mod_cast hR₁_pos : (0 : ℝ) < R₁)]
  have hr_triv : ∀ r ∈ T_hi,
      (r.totient : ℝ)⁻¹ * (∑ p ∈ (Nat.primesLE ⌊t⌋₊).filter (fun p ↦ r ∣ p - 1),
        (((p - 1) / r).divisors.card : ℝ)) ≤
        t * (1 + Real.log t) * (((r : ℝ) / r.totient) ^ 1 / (r : ℝ) ^ 2) := fun r hr ↦ by
    have hr1 : 1 ≤ r := (mem_Icc.mp (mem_filter.mp hr).1).1
    have hr_pos : (0 : ℝ) < r := by exact_mod_cast hr1
    have hinj : Set.InjOn (fun p : ℕ ↦ (p - 1) / r)
        ↑((Nat.primesLE ⌊t⌋₊).filter (fun p ↦ r ∣ p - 1)) := fun p₁ hp₁ p₂ hp₂ heq ↦ by
      rcases mem_filter.mp (mem_coe.mp hp₁) with ⟨hp₁L, hrp₁⟩
      rcases mem_filter.mp (mem_coe.mp hp₂) with ⟨hp₂L, hrp₂⟩
      have := (Nat.prime_of_mem_primesLE hp₁L).two_le
      have := (Nat.prime_of_mem_primesLE hp₂L).two_le
      have hsub_eq : p₁ - 1 = p₂ - 1 := by
        dsimp only at heq; rw [← Nat.mul_div_cancel' hrp₁, heq, Nat.mul_div_cancel' hrp₂]
      omega
    have hinj_sum : (∑ p ∈ (Nat.primesLE ⌊t⌋₊).filter (fun p ↦ r ∣ p - 1),
        (((p - 1) / r).divisors.card : ℝ)) ≤ ∑ m ∈ Icc 1 (⌊t⌋₊ / r), (m.divisors.card : ℝ) := by
      rw [← Finset.sum_image (f := fun m : ℕ ↦ (m.divisors.card : ℝ)) hinj]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun m hm ↦ ?_) fun _ _ _ ↦ by positivity
      rcases mem_image.mp hm with ⟨p, hp, rfl⟩
      rcases mem_filter.mp hp with ⟨hpL, hrp⟩
      rcases Nat.mem_primesLE.mp hpL with ⟨hpt, hpr⟩
      exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (by have := hpr.two_le; omega) hrp) hr1,
        Nat.div_le_div_right (by omega)⟩
    have hdiv_le : ((⌊t⌋₊ / r : ℕ) : ℝ) ≤ t / (r : ℝ) := (le_div_iff₀ hr_pos).mpr <|
      (by exact_mod_cast Nat.div_mul_le_self ⌊t⌋₊ r : ((⌊t⌋₊ / r : ℕ) : ℝ) * r ≤ ⌊t⌋₊).trans
        (Nat.floor_le ht_pos.le)
    refine (mul_le_mul_of_nonneg_left (hinj_sum.trans
      ((sum_Icc_card_divisors_le_mul_one_add_log (⌊t⌋₊ / r)
        (hdiv_le.trans (_root_.div_le_self ht_pos.le (by exact_mod_cast hr1)))).trans
        (mul_le_mul_of_nonneg_right hdiv_le (by linarith [Real.log_pos (by linarith : 1 < t)]))))
      (by positivity)).trans_eq ?_
    field_simp [hr_pos.ne']
  have hsub_R₁ : T_hi ⊆ Icc R₁ ⌊t⌋₊ := fun r hr ↦
    mem_Icc.mpr ⟨Finset.min'_le T_hi r hr, (mem_Icc.mp (mem_filter.mp hr).1).2⟩
  have hlarge1 : (∑ r ∈ T_hi, (r.totient : ℝ)⁻¹ *
      ∑ p ∈ (Nat.primesLE ⌊t⌋₊).filter (fun p ↦ r ∣ p - 1),
        (((p - 1) / r).divisors.card : ℝ)) ≤
      t * (1 + Real.log t) * ∑ r ∈ Icc R₁ ⌊t⌋₊, ((r : ℝ) / r.totient) ^ 1 / (r : ℝ) ^ 2 := by
    refine (Finset.sum_le_sum hr_triv).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg hsub_R₁ fun _ _ _ ↦ by positivity)
      (mul_nonneg ht_pos.le (by linarith [Real.log_pos (by linarith : 1 < t)]))
  refine hlarge1.trans ((mul_le_mul (mul_le_mul_of_nonneg_left hlog_R₁ ht_pos.le)
    (hC₁ hR₁_pos ⌊t⌋₊) (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)).trans_eq ?_)
  have hR₁_ne : (R₁ : ℝ) ≠ 0 := by exact_mod_cast (by omega : R₁ ≠ 0)
  field_simp [hR₁_ne]

end TotientMomentsAndShiftedPrimes

/-! ### Murty–Murty's Prime-Pair LCM Theorem and Reciprocal LCM Corollary -/

section PrimePairLcmBounds

private lemma card_eq_sum_filter_fiber {α β : Type*} [DecidableEq β] {s : Finset α} {t : Finset β}
    (f : α → β) (hf : ∀ x ∈ s, f x ∈ t) :
    (s.card : ℝ) = ∑ y ∈ t, ((s.filter (fun x ↦ f x = y)).card : ℝ) := by
  simpa using (Finset.sum_fiberwise_of_maps_to hf (fun _ ↦ (1 : ℝ))).symm

private lemma mul_three_sq_le_sum_pow_six (u v w : ℝ) :
    (u * v * w) ^ 2 ≤ (u ^ 6 + v ^ 6 + w ^ 6) / 3 := by
  have hid : u ^ 6 + v ^ 6 + w ^ 6 - 3 * (u * v * w) ^ 2 =
      (1 / 2 : ℝ) * (u ^ 2 + v ^ 2 + w ^ 2) *
        ((u ^ 2 - v ^ 2) ^ 2 + (v ^ 2 - w ^ 2) ^ 2 + (w ^ 2 - u ^ 2) ^ 2) := by ring
  have hnn : 0 ≤ (1 / 2 : ℝ) * (u ^ 2 + v ^ 2 + w ^ 2) *
      ((u ^ 2 - v ^ 2) ^ 2 + (v ^ 2 - w ^ 2) ^ 2 + (w ^ 2 - u ^ 2) ^ 2) := by positivity
  linarith

private noncomputable def primePairsLt (y : ℝ) : Finset (ℕ × ℕ) :=
  ((Nat.primesLE (⌊y⌋₊ + 1) ×ˢ Nat.primesLE (⌊y⌋₊ + 1)).filter
    (fun pq : ℕ × ℕ ↦ (pq.1 - 1).lcm (pq.2 - 1) ≤ ⌊y⌋₊)).filter (fun pq ↦ pq.1 < pq.2)

private lemma prime_pair_lcm_fact {y : ℝ} {p q : ℕ} (hpq : (p, q) ∈ primePairsLt y) :
    let d := (p - 1).gcd (q - 1)
    p ∈ Nat.primesLE (⌊y⌋₊ + 1) ∧ p.Prime ∧ q.Prime ∧ 1 ≤ d ∧ 1 ≤ (p - 1) / d ∧
      (p - 1) / d < (q - 1) / d ∧ (p - 1) / d * d = p - 1 ∧ (q - 1) / d * d = q - 1 ∧
      d * ((p - 1) / d) * ((q - 1) / d) ≤ ⌊y⌋₊ := by
  rcases mem_filter.mp hpq with ⟨hpqS, hp_lt_q⟩
  rcases mem_filter.mp hpqS with ⟨hpqP, hlcm⟩
  rcases mem_product.mp hpqP with ⟨hpP, hqP⟩
  have hp_pr := Nat.prime_of_mem_primesLE hpP
  have hq_pr := Nat.prime_of_mem_primesLE hqP
  have hp2 := hp_pr.two_le; have hq2 := hq_pr.two_le
  set d := (p - 1).gcd (q - 1)
  have hd1 : 1 ≤ d := Nat.gcd_pos_of_pos_left _ (by omega)
  have had : (p - 1) / d * d = p - 1 := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hbd : (q - 1) / d * d = q - 1 := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have ha1 : 1 ≤ (p - 1) / d := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, zero_mul] at had; omega
  have hab : (p - 1) / d < (q - 1) / d := by
    by_contra! hge; have := Nat.mul_le_mul_right d hge; omega
  have hlcm_eq : d * ((p - 1).lcm (q - 1)) = d * (d * ((p - 1) / d) * ((q - 1) / d)) := by
    rw [Nat.gcd_mul_lcm]
    calc (p - 1) * (q - 1) = ((p - 1) / d * d) * ((q - 1) / d * d) := by rw [had, hbd]
      _ = d * (d * ((p - 1) / d) * ((q - 1) / d)) := by ring
  exact ⟨hpP, hp_pr, hq_pr, hd1, ha1, hab, had, hbd, (Nat.eq_of_mul_eq_mul_left hd1 hlcm_eq) ▸ hlcm⟩

private lemma sum_ab_totient_pow_six_le (N : ℕ) :
    (∑ ab ∈ (Icc 1 N ×ˢ Icc 1 N).filter (fun ab : ℕ × ℕ ↦ ab.1 < ab.2),
      (((ab.1 : ℝ) / ab.1.totient) ^ 6 + ((ab.2 : ℝ) / ab.2.totient) ^ 6 +
        (((ab.2 - ab.1 : ℕ) : ℝ) / (ab.2 - ab.1).totient) ^ 6) / ((ab.1 * ab.2 : ℕ) : ℝ)) ≤
      3 * (∑ n ∈ Icc 1 N, (n : ℝ)⁻¹) * (∑ n ∈ Icc 1 N, ((n : ℝ) / n.totient) ^ 6 / (n : ℝ)) := by
  let u : ℕ → ℝ := fun n ↦ (n : ℝ) / n.totient
  let H : ℝ := ∑ n ∈ Icc 1 N, (n : ℝ)⁻¹
  let M₆ : ℝ := ∑ n ∈ Icc 1 N, u n ^ 6 / (n : ℝ)
  let T_lt := (Icc 1 N ×ˢ Icc 1 N).filter (fun ab : ℕ × ℕ ↦ ab.1 < ab.2)
  have hpt : ∀ ab ∈ T_lt,
      (u ab.1 ^ 6 + u ab.2 ^ 6 + u (ab.2 - ab.1) ^ 6) / ((ab.1 * ab.2 : ℕ) : ℝ) ≤
        (u ab.1 ^ 6 / (ab.1 : ℝ)) * (ab.2 : ℝ)⁻¹ + (ab.1 : ℝ)⁻¹ * (u ab.2 ^ 6 / (ab.2 : ℝ)) +
          (ab.1 : ℝ)⁻¹ * (u (ab.2 - ab.1) ^ 6 / ((ab.2 - ab.1 : ℕ) : ℝ)) := fun ⟨a, b⟩ hab ↦ by
    rcases mem_filter.mp hab with ⟨habI, hab_lt⟩; dsimp only at hab_lt ⊢
    have ha1 : 1 ≤ a := (mem_Icc.mp (mem_product.mp habI).1).1
    have h12 : (u a ^ 6 + u b ^ 6) / ((a * b : ℕ) : ℝ) =
        (u a ^ 6 / (a : ℝ)) * (b : ℝ)⁻¹ + (a : ℝ)⁻¹ * (u b ^ 6 / (b : ℝ)) := by push_cast; ring
    have h3a : u (b - a) ^ 6 / ((a * b : ℕ) : ℝ) ≤
        u (b - a) ^ 6 / ((a * (b - a) : ℕ) : ℝ) :=
      div_le_div_of_nonneg_left (by positivity)
        (by exact_mod_cast Nat.mul_pos ha1 (by omega : 0 < b - a))
        (by exact_mod_cast Nat.mul_le_mul_left a (Nat.sub_le b a))
    have h3 := h3a.trans_eq (show u (b - a) ^ 6 / ((a * (b - a) : ℕ) : ℝ) =
      (a : ℝ)⁻¹ * (u (b - a) ^ 6 / ((b - a : ℕ) : ℝ)) by push_cast; ring)
    linarith [add_div (u a ^ 6 + u b ^ 6) (u (b - a) ^ 6) ((a * b : ℕ) : ℝ), h12, h3]
  refine (Finset.sum_le_sum hpt).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have ht1 : (∑ ab ∈ T_lt, (u ab.1 ^ 6 / (ab.1 : ℝ)) * (ab.2 : ℝ)⁻¹) ≤ M₆ * H :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun _ _ _ ↦ by dsimp [u]; positivity).trans_eq
      (by rw [Finset.sum_product]; dsimp only; rw [← Finset.sum_mul_sum])
  have ht2 : (∑ ab ∈ T_lt, (ab.1 : ℝ)⁻¹ * (u ab.2 ^ 6 / (ab.2 : ℝ))) ≤ H * M₆ :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun _ _ _ ↦ by dsimp [u]; positivity).trans_eq
      (by rw [Finset.sum_product]; dsimp only; rw [← Finset.sum_mul_sum])
  have ht3 : (∑ ab ∈ T_lt,
      (ab.1 : ℝ)⁻¹ * (u (ab.2 - ab.1) ^ 6 / ((ab.2 - ab.1 : ℕ) : ℝ))) ≤ H * M₆ := by
    have hinj : Set.InjOn (fun ab : ℕ × ℕ ↦ (ab.1, ab.2 - ab.1)) ↑T_lt :=
      fun ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq ↦ by
        have hlt₁ : a₁ < b₁ := (mem_filter.mp (mem_coe.mp h₁)).2
        have hlt₂ : a₂ < b₂ := (mem_filter.mp (mem_coe.mp h₂)).2
        rw [Prod.mk.injEq] at heq; dsimp only at heq; exact Prod.ext heq.1 (by omega)
    rw [← Finset.sum_image (f := fun ac : ℕ × ℕ ↦ (ac.1 : ℝ)⁻¹ * (u ac.2 ^ 6 / (ac.2 : ℝ))) hinj]
    refine (Finset.sum_le_sum_of_subset_of_nonneg (t := Icc 1 N ×ˢ Icc 1 N)
      (fun ac hac ↦ ?_) fun _ _ _ ↦ by dsimp [u]; positivity).trans_eq
      (by rw [Finset.sum_product]; dsimp only; rw [← Finset.sum_mul_sum])
    rcases mem_image.mp hac with ⟨⟨a, b⟩, hab, rfl⟩
    rcases mem_filter.mp hab with ⟨habI, hab_lt⟩; dsimp only at hab_lt
    exact mem_product.mpr ⟨(mem_product.mp habI).1,
      mem_Icc.mpr ⟨by omega, (Nat.sub_le b a).trans (mem_Icc.mp (mem_product.mp habI).2).2⟩⟩
  linarith

private lemma card_prime_pairs_case_le {y C₆ : ℝ} (hy27 : 27 ≤ y) (hC₆_pos : 0 < C₆)
    (hC₆ : ∀ {N : ℕ}, 1 ≤ N →
      (∑ n ∈ Icc 1 N, ((n : ℝ) / n.totient) ^ 6 / (n : ℝ)) ≤ C₆ * (1 + Real.log (N : ℝ))) :
    (((primePairsLt y).filter (fun pq ↦
      (pq.2 - 1) / ((pq.1 - 1).gcd (pq.2 - 1)) ≤ (pq.1 - 1).gcd (pq.2 - 1))).card : ℝ) ≤
      144 * (2 : ℝ) ^ 16 * C₆ * y := by
  have hy_pos : 0 < y := by linarith
  have hlog_y_ge1 : 1 ≤ Real.log y :=
    (Real.le_log_iff_exp_le hy_pos).mpr (Real.exp_one_lt_three.le.trans (by linarith))
  have hlog_y_pos : 0 < Real.log y := by linarith
  have hfy1 : 1 ≤ ⌊y⌋₊ := Nat.floor_pos.mpr (by linarith)
  let S₁ := (primePairsLt y).filter
    (fun pq ↦ (pq.2 - 1) / ((pq.1 - 1).gcd (pq.2 - 1)) ≤ (pq.1 - 1).gcd (pq.2 - 1))
  let AB := (Icc 1 ⌊y⌋₊ ×ˢ Icc 1 ⌊y⌋₊).filter
    (fun ab : ℕ × ℕ ↦ ab.1 < ab.2 ∧ (ab.1 * ab.2) ^ 3 ≤ ⌊y⌋₊ ^ 2)
  let f_ab : ℕ × ℕ → ℕ × ℕ := fun pq ↦
    ((pq.1 - 1) / (pq.1 - 1).gcd (pq.2 - 1), (pq.2 - 1) / (pq.1 - 1).gcd (pq.2 - 1))
  have hmaps : ∀ pq ∈ S₁, f_ab pq ∈ AB := fun ⟨p, q⟩ hpq ↦ by
    rcases mem_filter.mp hpq with ⟨hpq_lt, hbd_le⟩; dsimp only at hbd_le
    rcases prime_pair_lcm_fact hpq_lt with ⟨_, _, _, hd1, ha1, hab, _, _, hdab⟩
    set d := (p - 1).gcd (q - 1); set a := (p - 1) / d; set b := (q - 1) / d
    have hb_le_y : b ≤ ⌊y⌋₊ := (Nat.le_mul_of_pos_left b (Nat.mul_pos hd1 ha1)).trans hdab
    have hab_cube : (a * b) ^ 3 ≤ ⌊y⌋₊ ^ 2 := calc
      (a * b) ^ 3 ≤ (d * d) * (a * b) ^ 2 := by
        rw [show (a * b) ^ 3 = (a * b) * (a * b) ^ 2 by ring]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (hab.le.trans hbd_le) hbd_le)
      _ ≤ ⌊y⌋₊ ^ 2 := by
        rw [show (d * d) * (a * b) ^ 2 = (d * a * b) ^ 2 by ring]; exact Nat.pow_le_pow_left hdab 2
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨ha1, hab.le.trans hb_le_y⟩,
      mem_Icc.mpr ⟨(ha1.trans_lt hab).le, hb_le_y⟩⟩, hab, hab_cube⟩
  let u : ℕ → ℝ := fun n ↦ (n : ℝ) / n.totient
  have hfib : ∀ ab ∈ AB, ((S₁.filter (fun pq ↦ f_ab pq = ab)).card : ℝ) ≤
      12 * (2 : ℝ) ^ 16 * (y / (Real.log y) ^ 2) *
        ((u ab.1 ^ 6 + u ab.2 ^ 6 + u (ab.2 - ab.1) ^ 6) / ((ab.1 * ab.2 : ℕ) : ℝ)) :=
    fun ⟨a, b⟩ hab_mem ↦ by
      rcases mem_filter.mp hab_mem with ⟨habI, hab_lt, hab_cube⟩; dsimp only at hab_lt hab_cube
      have ha1 : 1 ≤ a := (mem_Icc.mp (mem_product.mp habI).1).1
      have hb1 : 1 ≤ b := by omega
      have hab_pos : (0 : ℝ) < ((a * b : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos ha1 hb1
      let Y : ℝ := y / ((a * b : ℕ) : ℝ)
      have hcard_d : (S₁.filter (fun pq ↦ f_ab pq = (a, b))).card ≤
          ((Icc 1 ⌊Y⌋₊).filter (fun d : ℕ ↦ (a * d + 1).Prime ∧ (b * d + 1).Prime)).card :=
        Finset.card_le_card_of_injOn (fun pq : ℕ × ℕ ↦ (pq.1 - 1).gcd (pq.2 - 1))
          (fun ⟨p, q⟩ hpq ↦ by
            rcases mem_filter.mp hpq with ⟨hpq1, heq⟩
            rcases Prod.mk.injEq _ _ _ _ |>.mp heq with ⟨rfl, rfl⟩
            rcases prime_pair_lcm_fact (mem_filter.mp hpq1).1 with
              ⟨_, hp_pr, hq_pr, hd1, _, _, had, hbd, hdab⟩
            have hd_le : (p - 1).gcd (q - 1) ≤ ⌊Y⌋₊ :=
              (Nat.le_floor_iff (by positivity)).mpr <| (le_div_iff₀ hab_pos).mpr <|
                (by exact_mod_cast (by simpa only [mul_assoc] using hdab) :
                  ((p - 1).gcd (q - 1) : ℝ) * (((p - 1) / (p - 1).gcd (q - 1) *
                    ((q - 1) / (p - 1).gcd (q - 1)) : ℕ) : ℝ) ≤ ⌊y⌋₊).trans (Nat.floor_le hy_pos.le)
            refine mem_coe.mpr (mem_filter.mpr ⟨mem_Icc.mpr ⟨hd1, hd_le⟩, ?_, ?_⟩)
            · rw [had, Nat.sub_add_cancel hp_pr.one_le]; exact hp_pr
            · rw [hbd, Nat.sub_add_cancel hq_pr.one_le]; exact hq_pr)
          fun ⟨p₁, q₁⟩ h₁ ⟨p₂, q₂⟩ h₂ hd_eq ↦ by
            rcases mem_filter.mp (mem_coe.mp h₁) with ⟨hpq₁, heq₁⟩
            rcases mem_filter.mp (mem_coe.mp h₂) with ⟨hpq₂, heq₂⟩
            rcases prime_pair_lcm_fact (mem_filter.mp hpq₁).1 with
              ⟨_, hp₁_pr, hq₁_pr, _, _, _, had₁, hbd₁, _⟩
            rcases prime_pair_lcm_fact (mem_filter.mp hpq₂).1 with
              ⟨_, hp₂_pr, hq₂_pr, _, _, _, had₂, hbd₂, _⟩
            have := hp₁_pr.two_le; have := hq₁_pr.two_le
            have := hp₂_pr.two_le; have := hq₂_pr.two_le
            dsimp only [f_ab] at heq₁ heq₂ hd_eq
            rcases Prod.mk.injEq _ _ _ _ |>.mp heq₁ with ⟨ha₁', hb₁'⟩
            rcases Prod.mk.injEq _ _ _ _ |>.mp heq₂ with ⟨ha₂', hb₂'⟩
            have : p₁ - 1 = p₂ - 1 := by rw [← had₁, ha₁', ← ha₂', hd_eq, had₂]
            have : q₁ - 1 = q₂ - 1 := by rw [← hbd₁, hb₁', ← hb₂', hd_eq, hbd₂]
            exact Prod.ext (by omega) (by omega)
      have hY_cube : y ≤ Y ^ 3 := by
        have hc : ((a * b : ℕ) : ℝ) ^ 3 ≤ y ^ 2 :=
          (by exact_mod_cast hab_cube : ((a * b : ℕ) : ℝ) ^ 3 ≤ (⌊y⌋₊ : ℝ) ^ 2).trans
            (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le hy_pos.le) 2)
        rw [div_pow, le_div_iff₀ (pow_pos hab_pos 3)]
        exact (mul_le_mul_of_nonneg_left hc hy_pos.le).trans_eq (by ring)
      have hY3 : 3 ≤ Y := by
        by_contra! hlt3
        linarith [(pow_lt_pow_left₀ hlt3 (by positivity) (by decide : 3 ≠ 0)).trans_eq
          (by norm_num : (3 : ℝ) ^ 3 = 27)]
      have hlogY : Real.log y ≤ 3 * Real.log Y := by
        simpa [Real.log_pow] using Real.log_le_log hy_pos hY_cube
      have htot_fac : (((2 * a * b * (b - a) : ℕ) : ℝ) / (2 * a * b * (b - a)).totient) ≤
          2 * (u a * u b * u (b - a)) := by
        have h1 := div_totient_mul_le (Nat.mul_pos (Nat.mul_pos (by decide : 0 < 2) ha1) hb1)
          (by omega : 1 ≤ b - a)
        have h2 := div_totient_mul_le (Nat.mul_pos (by decide : 0 < 2) ha1) hb1
        have h3 := div_totient_mul_le (by decide : 1 ≤ 2) ha1
        rw [show ((2 : ℕ) : ℝ) / (2 : ℕ).totient = 2 by
          rw [show (2 : ℕ).totient = 1 by decide]; norm_num] at h3
        exact h1.trans ((mul_le_mul_of_nonneg_right (h2.trans
          (mul_le_mul_of_nonneg_right h3 (by positivity))) (by positivity)).trans_eq (by ring))
      have htot_sq : (((2 * a * b * (b - a) : ℕ) : ℝ) / (2 * a * b * (b - a)).totient) ^ 2 ≤
          (4 / 3 : ℝ) * (u a ^ 6 + u b ^ 6 + u (b - a) ^ 6) := by
        linarith [pow_le_pow_left₀ (by positivity) htot_fac 2,
          mul_three_sq_le_sum_pow_six (u a) (u b) (u (b - a))]
      have hY_div : Y / (Real.log Y) ^ 2 ≤ 9 * (y / (Real.log y) ^ 2) / ((a * b : ℕ) : ℝ) :=
        (div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_left₀ (by positivity) (by linarith : Real.log y / 3 ≤ Real.log Y) 2)).trans_eq
          (by dsimp [Y]; field_simp [hab_pos.ne', hlog_y_pos.ne']; ring)
      exact ((Nat.cast_le.mpr hcard_d).trans
        (card_Icc_prime_pair_add_one_le ha1 hab_lt hY3)).trans
        ((mul_le_mul (mul_le_mul_of_nonneg_left htot_sq (by positivity)) hY_div
          (by positivity) (by positivity)).trans_eq (by ring))
  let H : ℝ := ∑ n ∈ Icc 1 ⌊y⌋₊, (n : ℝ)⁻¹
  let M₆ : ℝ := ∑ n ∈ Icc 1 ⌊y⌋₊, u n ^ 6 / (n : ℝ)
  have hH_le : H ≤ 2 * Real.log y := by
    linarith [Nat.sum_Icc_inv_le_log_add_one hfy1,
      Real.log_le_log (by exact_mod_cast hfy1) (Nat.floor_le hy_pos.le)]
  have hM₆_le : M₆ ≤ 2 * C₆ * Real.log y := by
    have h2 : 1 + Real.log (⌊y⌋₊ : ℝ) ≤ 2 * Real.log y := by
      linarith [Real.log_le_log (by exact_mod_cast hfy1) (Nat.floor_le hy_pos.le)]
    exact (hC₆ hfy1).trans ((mul_le_mul_of_nonneg_left h2 hC₆_pos.le).trans_eq (by ring))
  have hsum_ab : (∑ ab ∈ AB,
      (u ab.1 ^ 6 + u ab.2 ^ 6 + u (ab.2 - ab.1) ^ 6) / ((ab.1 * ab.2 : ℕ) : ℝ)) ≤ 3 * H * M₆ :=
    (Finset.sum_le_sum_of_subset_of_nonneg
      (fun ab hab ↦ mem_filter.mpr ⟨(mem_filter.mp hab).1, (mem_filter.mp hab).2.1⟩)
      fun _ _ _ ↦ by dsimp [u]; positivity).trans (sum_ab_totient_pow_six_le ⌊y⌋₊)
  change (S₁.card : ℝ) ≤ _
  rw [card_eq_sum_filter_fiber f_ab hmaps]
  refine ((Finset.sum_le_sum hfib).trans_eq (Finset.mul_sum _ _ _).symm).trans ?_
  have hHM : 3 * H * M₆ ≤ 3 * (2 * Real.log y) * (2 * C₆ * Real.log y) := by
    have : 0 ≤ H := Finset.sum_nonneg fun _ _ ↦ by positivity
    have : 0 ≤ M₆ := Finset.sum_nonneg fun _ _ ↦ by dsimp [u]; positivity
    nlinarith
  refine (mul_le_mul_of_nonneg_left (hsum_ab.trans hHM) (by positivity)).trans_eq ?_
  field_simp [hlog_y_pos.ne']; ring

private lemma sum_primesLE_sub_one_inv_mul_divisors_le {y C_div : ℝ} (hy27 : 27 ≤ y)
    (hC_div_pos : 0 < C_div) (hC_div : ∀ t : ℝ, 2 ≤ t →
      (∑ p ∈ Nat.primesLE ⌊t⌋₊, ∑ d ∈ (p - 1).divisors, (d : ℝ) / d.totient) ≤ C_div * t) :
    (∑ p ∈ Nat.primesLE (⌊y⌋₊ + 1),
      ((p - 1 : ℕ) : ℝ)⁻¹ * (∑ d ∈ (p - 1).divisors, (d : ℝ) / d.totient)) ≤
      16 * C_div * Real.log y := by
  have hy_pos : 0 < y := by linarith
  have hfy1 : 1 ≤ ⌊y⌋₊ := Nat.floor_pos.mpr (by linarith)
  let w : ℕ → ℝ := fun p ↦ ∑ d ∈ (p - 1).divisors, (d : ℝ) / d.totient
  have hw_nn : ∀ p, 0 ≤ w p := fun _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
  let K : ℕ := Nat.log 2 (⌊y⌋₊ + 1)
  let B_p : ℕ → Finset ℕ := fun k ↦ (Nat.primesLE (2 ^ (k + 1))).filter (fun p ↦ 2 ^ k ≤ p)
  have hcov : Nat.primesLE (⌊y⌋₊ + 1) ⊆ (Icc 1 K).biUnion B_p := fun p hp ↦ by
    rcases Nat.mem_primesLE.mp hp with ⟨hpy, hpr⟩
    exact mem_biUnion.mpr ⟨Nat.log 2 p,
      mem_Icc.mpr ⟨(by decide : 1 = Nat.log 2 2).trans_le (Nat.log_mono_right hpr.two_le),
        Nat.log_mono_right hpy⟩,
      mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨(Nat.lt_pow_succ_log_self one_lt_two p).le, hpr⟩,
        Nat.pow_log_le_self 2 (by have := hpr.two_le; omega)⟩⟩
  have hblock : ∀ k ∈ Icc 1 K, (∑ p ∈ B_p k, ((p - 1 : ℕ) : ℝ)⁻¹ * w p) ≤ 4 * C_div :=
    fun k hk ↦ by
      have hk1 : 1 ≤ k := (mem_Icc.mp hk).1
      have h2k_ge2 : (2 : ℝ) ≤ ((2 ^ (k + 1) : ℕ) : ℝ) := by
        exact_mod_cast (pow_one 2).symm.trans_le (Nat.pow_le_pow_right Nat.two_pos (by omega))
      have hsum_w : (∑ p ∈ Nat.primesLE (2 ^ (k + 1)), w p) ≤ C_div * ((2 ^ (k + 1) : ℕ) : ℝ) := by
        simpa only [Nat.floor_natCast] using hC_div ((2 ^ (k + 1) : ℕ) : ℝ) h2k_ge2
      calc (∑ p ∈ B_p k, ((p - 1 : ℕ) : ℝ)⁻¹ * w p)
          ≤ (2 / ((2 ^ k : ℕ) : ℝ)) * ∑ p ∈ B_p k, w p := by
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun p hp ↦ ?_
            rcases mem_filter.mp hp with ⟨hpL, hp_lo⟩
            have hp2 := (Nat.prime_of_mem_primesLE hpL).two_le
            have hinv : ((p - 1 : ℕ) : ℝ)⁻¹ ≤ 2 / ((2 ^ k : ℕ) : ℝ) := by
              rw [inv_eq_one_div, div_le_div_iff₀
                (by exact_mod_cast (by omega : 0 < p - 1)) (by positivity)]
              simpa using (Nat.cast_le (α := ℝ).mpr (by omega : 2 ^ k ≤ 2 * (p - 1)))
            exact mul_le_mul_of_nonneg_right hinv (hw_nn p)
        _ ≤ (2 / ((2 ^ k : ℕ) : ℝ)) * (C_div * ((2 ^ (k + 1) : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left
              ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                fun p _ _ ↦ hw_nn p).trans hsum_w) (by positivity)
        _ = 4 * C_div := by push_cast; rw [pow_succ]; field_simp; norm_num
  have hK_le : (K : ℝ) ≤ 4 * Real.log y := by
    have hpow : (2 : ℝ) ^ K ≤ 2 * y := by
      have h1 : (2 : ℝ) ^ K ≤ ((⌊y⌋₊ + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 (by omega)
      push_cast at h1; linarith [Nat.floor_le hy_pos.le]
    have hlogK := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow, Real.log_mul (by norm_num) hy_pos.ne'] at hlogK
    have hlog_y_ge1 : 1 ≤ Real.log y :=
      (Real.le_log_iff_exp_le hy_pos).mpr (Real.exp_one_lt_three.le.trans (by linarith))
    nlinarith [Real.half_le_log_two, Real.log_two_le_one]
  calc (∑ p ∈ Nat.primesLE (⌊y⌋₊ + 1), ((p - 1 : ℕ) : ℝ)⁻¹ * w p)
      ≤ ∑ k ∈ Icc 1 K, ∑ p ∈ B_p k, ((p - 1 : ℕ) : ℝ)⁻¹ * w p :=
        (Finset.sum_le_sum_of_subset_of_nonneg hcov fun p _ _ ↦
          mul_nonneg (by positivity) (hw_nn p)).trans
          (sum_biUnion_le_of_nonneg fun p ↦ mul_nonneg (by positivity) (hw_nn p))
    _ ≤ (K : ℝ) * (4 * C_div) :=
        (Finset.sum_le_sum hblock).trans (by
          rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right
            (by exact_mod_cast (by omega : K + 1 - 1 ≤ K)) (by positivity))
    _ ≤ 16 * C_div * Real.log y :=
        (mul_le_mul_of_nonneg_right hK_le (by positivity)).trans_eq (by ring)

private lemma card_prime_pairs_case_gt {y C_div : ℝ} (hy27 : 27 ≤ y) (hC_div_pos : 0 < C_div)
    (hC_div : ∀ t : ℝ, 2 ≤ t →
      (∑ p ∈ Nat.primesLE ⌊t⌋₊, ∑ d ∈ (p - 1).divisors, (d : ℝ) / d.totient) ≤ C_div * t) :
    (((primePairsLt y).filter (fun pq ↦
      ¬ ((pq.2 - 1) / ((pq.1 - 1).gcd (pq.2 - 1)) ≤ (pq.1 - 1).gcd (pq.2 - 1)))).card : ℝ) ≤
      384 * C_div * y := by
  have hy_pos : 0 < y := by linarith
  have hlog_y_pos : 0 < Real.log y := Real.log_pos (by linarith : 1 < y)
  let P_set := Nat.primesLE (⌊y⌋₊ + 1)
  let S₂ := (primePairsLt y).filter
    (fun pq ↦ ¬ ((pq.2 - 1) / ((pq.1 - 1).gcd (pq.2 - 1)) ≤ (pq.1 - 1).gcd (pq.2 - 1)))
  let P_cub := P_set.filter (fun p : ℕ ↦ (p - 1) ^ 3 ≤ ⌊y⌋₊ ^ 2)
  have hmaps_p : ∀ pq ∈ S₂, pq.1 ∈ P_cub := fun ⟨p, q⟩ hpq ↦ by
    rcases mem_filter.mp hpq with ⟨hpq_lt, hnot_le⟩; dsimp only at hnot_le
    have hd_lt_b := not_le.mp hnot_le
    rcases prime_pair_lcm_fact hpq_lt with ⟨hpP, _, _, _, _, hab, had, _, hdab⟩
    set d := (p - 1).gcd (q - 1); set a := (p - 1) / d; set b := (q - 1) / d
    have hda : d * a = p - 1 := by rw [mul_comm, had]
    have hp_cube : (p - 1) ^ 3 ≤ ⌊y⌋₊ ^ 2 := calc
      (p - 1) ^ 3 ≤ (b * b) * (d * a) ^ 2 := by
        rw [← hda, show (d * a) ^ 3 = (d * a) * (d * a) ^ 2 by ring]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul hd_lt_b.le hab.le)
      _ ≤ ⌊y⌋₊ ^ 2 := by
        rw [show (b * b) * (d * a) ^ 2 = (d * a * b) ^ 2 by ring]; exact Nat.pow_le_pow_left hdab 2
    exact mem_filter.mpr ⟨hpP, hp_cube⟩
  let w : ℕ → ℝ := fun p ↦ ∑ d ∈ (p - 1).divisors, (d : ℝ) / d.totient
  have hp_fib : ∀ p ∈ P_cub, ((S₂.filter (fun pq ↦ pq.1 = p)).card : ℝ) ≤
      24 * (y / Real.log y) * (((p - 1 : ℕ) : ℝ)⁻¹ * w p) := fun p hp_cub ↦ by
    rcases mem_filter.mp hp_cub with ⟨hpP, hp_cube⟩
    have hp2 := (Nat.prime_of_mem_primesLE hpP).two_le
    have hp1_pos : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < p - 1)
    let B : ℝ := y / ((p - 1 : ℕ) : ℝ)
    have hB_cube : y ≤ B ^ 3 := by
      have hc : ((p - 1 : ℕ) : ℝ) ^ 3 ≤ y ^ 2 :=
        (by exact_mod_cast hp_cube : ((p - 1 : ℕ) : ℝ) ^ 3 ≤ (⌊y⌋₊ : ℝ) ^ 2).trans
          (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le hy_pos.le) 2)
      rw [div_pow, le_div_iff₀ (pow_pos hp1_pos 3)]
      exact (mul_le_mul_of_nonneg_left hc hy_pos.le).trans_eq (by ring)
    have hB1 : 1 < B := by
      by_contra! hle1
      linarith [(pow_le_pow_left₀ (by positivity) hle1 3).trans_eq (by norm_num : (1 : ℝ) ^ 3 = 1)]
    have hlogB : Real.log y ≤ 3 * Real.log B := by
      simpa [Real.log_pow] using Real.log_le_log hy_pos hB_cube
    have hmaps_d : ∀ pq ∈ S₂.filter (fun pq ↦ pq.1 = p),
        (p - 1).gcd (pq.2 - 1) ∈ (p - 1).divisors := fun _ _ ↦
      Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _, by omega⟩
    rw [card_eq_sum_filter_fiber (fun pq ↦ (p - 1).gcd (pq.2 - 1)) hmaps_d]
    have hd_fib : ∀ d ∈ (p - 1).divisors,
        (((S₂.filter (fun pq ↦ pq.1 = p)).filter
          (fun pq ↦ (p - 1).gcd (pq.2 - 1) = d)).card : ℝ) ≤
          24 * (y / Real.log y) * (((p - 1 : ℕ) : ℝ)⁻¹ * ((d : ℝ) / d.totient)) := fun d hd_div ↦ by
      have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd_div
      have hcard_b : ((S₂.filter (fun pq ↦ pq.1 = p)).filter
          (fun pq ↦ (p - 1).gcd (pq.2 - 1) = d)).card ≤
          Int.linearFormsPrimeCount 1 (fun _ ↦ (d : ℤ)) (fun _ ↦ 1) B := by
        rw [Int.linearFormsPrimeCount_def]
        refine Finset.card_le_card_of_injOn (fun pq : ℕ × ℕ ↦ (pq.2 - 1) / d)
          (fun ⟨p', q⟩ hpq ↦ ?_) fun ⟨p₁, q₁⟩ h₁ ⟨p₂, q₂⟩ h₂ heq ↦ ?_
        · rcases mem_filter.mp hpq with ⟨hpq_p, hd_eq⟩
          rcases mem_filter.mp hpq_p with ⟨hpq₂, hp'_eq⟩; dsimp only at hp'_eq hd_eq
          subst hp'_eq hd_eq
          rcases mem_filter.mp hpq₂ with ⟨hpq_lt, hnot_le⟩; dsimp only at hnot_le
          rcases prime_pair_lcm_fact hpq_lt with ⟨_, _, hq_pr, _, _, _, had, hbd, hdab⟩
          have hb_nat : ((q - 1) / (p' - 1).gcd (q - 1)) * (p' - 1) ≤ ⌊y⌋₊ := by
            have hda' : p' - 1 = (p' - 1).gcd (q - 1) * ((p' - 1) / (p' - 1).gcd (q - 1)) := by
              rw [mul_comm, had]
            calc ((q - 1) / (p' - 1).gcd (q - 1)) * (p' - 1)
                = (p' - 1).gcd (q - 1) * ((p' - 1) / (p' - 1).gcd (q - 1)) *
                    ((q - 1) / (p' - 1).gcd (q - 1)) := by
                  rw [congrArg (((q - 1) / (p' - 1).gcd (q - 1)) * ·) hda']; ring
              _ ≤ ⌊y⌋₊ := hdab
          have hb_le : (q - 1) / (p' - 1).gcd (q - 1) ≤ ⌊B⌋₊ :=
            (Nat.le_floor_iff (by positivity)).mpr <| (le_div_iff₀ hp1_pos).mpr <|
              (by exact_mod_cast hb_nat :
                (((q - 1) / (p' - 1).gcd (q - 1) : ℕ) : ℝ) * ((p' - 1 : ℕ) : ℝ) ≤ ⌊y⌋₊).trans
                (Nat.floor_le hy_pos.le)
          rw [mem_coe, Int.mem_linearFormsPrimeFinset_iff]
          exact ⟨⟨(Nat.zero_le _).trans_lt (not_le.mp hnot_le), hb_le⟩, fun _ ↦ ⟨q, hq_pr, by
            have hdb : (p' - 1).gcd (q - 1) * ((q - 1) / (p' - 1).gcd (q - 1)) + 1 = q := by
              rw [mul_comm, hbd, Nat.sub_add_cancel hq_pr.one_le]
            exact_mod_cast hdb⟩⟩
        · rcases mem_filter.mp (mem_coe.mp h₁) with ⟨hp₁, hd₁⟩
          rcases mem_filter.mp (mem_coe.mp h₂) with ⟨hp₂, hd₂⟩
          rcases mem_filter.mp hp₁ with ⟨hpq₁, hp₁_eq⟩
          rcases mem_filter.mp hp₂ with ⟨hpq₂, hp₂_eq⟩
          have hq₁2 := (prime_pair_lcm_fact (mem_filter.mp hpq₁).1).2.2.1.two_le
          have hq₂2 := (prime_pair_lcm_fact (mem_filter.mp hpq₂).1).2.2.1.two_le
          dsimp only at hd₁ hd₂ hp₁_eq hp₂_eq heq
          have h1' := Nat.div_mul_cancel (Nat.gcd_dvd_right (p₁ - 1) (q₁ - 1))
          have h2' := Nat.div_mul_cancel (Nat.gcd_dvd_right (p₂ - 1) (q₂ - 1))
          rw [hp₁_eq, hd₁] at h1'; rw [hp₂_eq, hd₂] at h2'
          have : q₁ - 1 = q₂ - 1 := by rw [← h1', heq, h2']
          exact Prod.ext (hp₁_eq.trans hp₂_eq.symm) (by omega)
      have hdiv_log : B / Real.log B ≤ 3 * (y / Real.log y) * ((p - 1 : ℕ) : ℝ)⁻¹ :=
        (div_le_div_of_nonneg_left (by positivity) (by positivity)
          (by linarith : Real.log y / 3 ≤ Real.log B)).trans_eq
          (by dsimp [B]; field_simp [hp1_pos.ne', hlog_y_pos.ne'])
      exact ((Nat.cast_le.mpr hcard_b).trans
        (Int.linearFormsPrimeCount_one_le_mul_div_totient_mul_div_log hd1 1 hB1)).trans
        ((mul_le_mul_of_nonneg_left hdiv_log (by positivity)).trans_eq (by ring))
    exact (Finset.sum_le_sum hd_fib).trans_eq (by rw [← Finset.mul_sum, ← Finset.mul_sum])
  change (S₂.card : ℝ) ≤ _
  rw [card_eq_sum_filter_fiber Prod.fst hmaps_p]
  refine ((Finset.sum_le_sum hp_fib).trans_eq (Finset.mul_sum _ _ _).symm).trans ?_
  refine ((mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.filter_subset _ _) fun _ _ _ ↦ mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ ↦ by positivity)) (by positivity)).trans
    (mul_le_mul_of_nonneg_left
      (sum_primesLE_sub_one_inv_mul_divisors_le hy27 hC_div_pos hC_div) (by positivity))).trans_eq
    (by field_simp [hlog_y_pos.ne']; ring)

/-- Murty–Murty prime-pair LCM upper bound: there exists an absolute constant $C > 0$ such that
for every real $y \ge 1$, the number of ordered pairs of primes $(p, q)$ up to
$\lfloor y \rfloor_+ + 1$ satisfying $\mathrm{lcm}(p - 1, q - 1) \le \lfloor y \rfloor_+$ is at
most $C y$. -/
theorem exists_card_prime_pairs_lcm_sub_one_le :
    ∃ C : ℝ, 0 < C ∧ ∀ y : ℝ, 1 ≤ y →
      (((Nat.primesLE (⌊y⌋₊ + 1) ×ˢ Nat.primesLE (⌊y⌋₊ + 1)).filter
        (fun pq : ℕ × ℕ ↦ (pq.1 - 1).lcm (pq.2 - 1) ≤ ⌊y⌋₊)).card : ℝ) ≤ C * y := by
  obtain ⟨C₆, hC₆_pos, hC₆⟩ := exists_const_sum_div_totient_pow_div_le 6
  obtain ⟨C_div, hC_div_pos, hC_div⟩ := exists_sum_primesLE_sum_divisors_div_totient_le
  let C_big : ℝ := 1 + 2 * (144 * (2 : ℝ) ^ 16 * C₆ + 384 * C_div)
  refine ⟨max 784 C_big, by positivity, fun y hy ↦ ?_⟩
  let P_set := Nat.primesLE (⌊y⌋₊ + 1)
  let S := (P_set ×ˢ P_set).filter (fun pq : ℕ × ℕ ↦ (pq.1 - 1).lcm (pq.2 - 1) ≤ ⌊y⌋₊)
  by_cases hy27 : y < 27
  · have hfy : ⌊y⌋₊ + 1 ≤ 27 := by
      have : ⌊y⌋₊ < 27 := (Nat.floor_lt (by linarith)).mpr (by exact_mod_cast hy27); omega
    have hP_sub : P_set ⊆ range 28 := fun p hp ↦
      mem_range.mpr (Nat.lt_succ_of_le ((Nat.mem_primesLE.mp hp).1.trans hfy))
    have hcard : S.card ≤ 784 :=
      ((Finset.card_filter_le _ _).trans (Finset.card_le_card (Finset.product_subset_product
        hP_sub hP_sub))).trans (by simp)
    exact ((by exact_mod_cast hcard : (S.card : ℝ) ≤ 784).trans
      (le_mul_of_one_le_right (by norm_num) hy)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith))
  have hy27' : 27 ≤ y := not_lt.mp hy27
  let S_eq := S.filter (fun pq ↦ pq.1 = pq.2)
  let S_lt := primePairsLt y
  have hsplit : S.card ≤ S_eq.card + 2 * S_lt.card := by
    have hcov : S ⊆ S_eq ∪ (S_lt ∪ S_lt.image Prod.swap) := fun ⟨p, q⟩ hpq ↦ by
      rcases lt_trichotomy p q with hlt | rfl | hgt
      · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hpq, hlt⟩))
      · exact mem_union_left _ (mem_filter.mpr ⟨hpq, rfl⟩)
      · refine mem_union_right _ (mem_union_right _ (mem_image.mpr ⟨(q, p),
          mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨(mem_product.mp (mem_filter.mp hpq).1).2,
            (mem_product.mp (mem_filter.mp hpq).1).1⟩, ?_⟩, hgt⟩, rfl⟩))
        rw [Nat.lcm_comm]; exact (mem_filter.mp hpq).2
    calc S.card ≤ (S_eq ∪ (S_lt ∪ S_lt.image Prod.swap)).card := Finset.card_le_card hcov
      _ ≤ S_eq.card + (S_lt.card + S_lt.card) := (Finset.card_union_le _ _).trans
          (Nat.add_le_add_left ((Finset.card_union_le _ _).trans
            (Nat.add_le_add_left Finset.card_image_le _)) _)
      _ = S_eq.card + 2 * S_lt.card := by omega
  have hdiag : (S_eq.card : ℝ) ≤ y := by
    have hcard : S_eq.card ≤ (Icc 2 (⌊y⌋₊ + 1)).card :=
      Finset.card_le_card_of_injOn Prod.fst (fun ⟨p, _⟩ hpq ↦ by
        have hpP := (mem_product.mp (mem_filter.mp (mem_filter.mp hpq).1).1).1
        exact mem_Icc.mpr ⟨(Nat.prime_of_mem_primesLE hpP).two_le, (Nat.mem_primesLE.mp hpP).1⟩)
        fun ⟨p₁, q₁⟩ h₁ ⟨p₂, q₂⟩ h₂ heq ↦ Prod.ext heq
          ((mem_filter.mp h₁).2.symm.trans (heq.trans (mem_filter.mp h₂).2))
    rw [Nat.card_Icc, show ⌊y⌋₊ + 1 + 1 - 2 = ⌊y⌋₊ by omega] at hcard
    exact (by exact_mod_cast hcard : (S_eq.card : ℝ) ≤ ⌊y⌋₊).trans (Nat.floor_le (by linarith))
  have hS_lt_split : (S_lt.card : ℝ) =
      ((S_lt.filter (fun pq ↦
        (pq.2 - 1) / ((pq.1 - 1).gcd (pq.2 - 1)) ≤ (pq.1 - 1).gcd (pq.2 - 1))).card : ℝ) +
      ((S_lt.filter (fun pq ↦
        ¬ ((pq.2 - 1) / ((pq.1 - 1).gcd (pq.2 - 1)) ≤ (pq.1 - 1).gcd (pq.2 - 1)))).card : ℝ) := by
    exact_mod_cast (Finset.card_filter_add_card_filter_not _).symm
  have hS_total : (S.card : ℝ) ≤ C_big * y := by
    have h1 : (S.card : ℝ) ≤ (S_eq.card : ℝ) + 2 * (S_lt.card : ℝ) := by exact_mod_cast hsplit
    have hcase1 := card_prime_pairs_case_le hy27' hC₆_pos hC₆
    have hcase2 := card_prime_pairs_case_gt hy27' hC_div_pos hC_div
    dsimp [C_big, S_lt] at hS_lt_split h1 ⊢
    linarith
  exact hS_total.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith))

/-- Reciprocal prime-pair LCM upper bound: there exists an absolute constant $C > 0$ such that
for every real $x \ge 2$,
$\sum_{p, q \le \lfloor x \rfloor_+} \frac{1}{\mathrm{lcm}(p - 1, q - 1)} \le C \log x$. -/
theorem exists_sum_primesLE_inv_lcm_sub_one_le :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
      (∑ p ∈ Nat.primesLE ⌊x⌋₊, ∑ q ∈ Nat.primesLE ⌊x⌋₊,
        (((p - 1).lcm (q - 1) : ℕ) : ℝ)⁻¹) ≤ C * Real.log x := by
  obtain ⟨Cp, hCp_pos, hCp⟩ := exists_card_prime_pairs_lcm_sub_one_le
  refine ⟨12 * Cp, by positivity, fun x hx ↦ ?_⟩
  have hx_pos : 0 < x := by linarith
  have hfx2 : 2 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
  let K : ℕ := Nat.log 2 (⌊x⌋₊ ^ 2)
  let D : ℕ → Finset (ℕ × ℕ) := fun k ↦
    (Nat.primesLE ⌊x⌋₊ ×ˢ Nat.primesLE ⌊x⌋₊).filter
      (fun pq ↦ 2 ^ k ≤ (pq.1 - 1).lcm (pq.2 - 1) ∧ (pq.1 - 1).lcm (pq.2 - 1) < 2 ^ (k + 1))
  have hcov : Nat.primesLE ⌊x⌋₊ ×ˢ Nat.primesLE ⌊x⌋₊ ⊆ (range (K + 1)).biUnion D :=
    fun ⟨p, q⟩ hpq ↦ by
      rcases mem_product.mp hpq with ⟨hp, hq⟩
      rcases Nat.mem_primesLE.mp hp with ⟨hpx, hpr⟩
      rcases Nat.mem_primesLE.mp hq with ⟨hqx, hqr⟩
      let L : ℕ := (p - 1).lcm (q - 1)
      have hL1 : 1 ≤ L := Nat.pos_of_ne_zero (Nat.lcm_ne_zero
        (by have := hpr.two_le; omega) (by have := hqr.two_le; omega))
      have hL_le : L ≤ ⌊x⌋₊ ^ 2 := calc
        L ≤ (p - 1).gcd (q - 1) * L :=
          Nat.le_mul_of_pos_left L (Nat.gcd_pos_of_pos_left _ (by have := hpr.two_le; omega))
        _ = (p - 1) * (q - 1) := Nat.gcd_mul_lcm _ _
        _ ≤ ⌊x⌋₊ ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
      exact mem_biUnion.mpr ⟨Nat.log 2 L,
        mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right hL_le)),
        mem_filter.mpr ⟨hpq, Nat.pow_log_le_self 2 (by omega),
          Nat.lt_pow_succ_log_self one_lt_two L⟩⟩
  have hblock : ∀ k : ℕ,
      (∑ pq ∈ D k, (((pq.1 - 1).lcm (pq.2 - 1) : ℕ) : ℝ)⁻¹) ≤ 2 * Cp := fun k ↦ by
    let yk : ℝ := ((2 ^ (k + 1) - 1 : ℕ) : ℝ)
    have h2k1 : 2 ≤ 2 ^ (k + 1) :=
      (pow_one 2).symm.trans_le (Nat.pow_le_pow_right Nat.two_pos (by omega))
    have hyk1 : 1 ≤ yk := by dsimp [yk]; exact_mod_cast (by omega : 1 ≤ 2 ^ (k + 1) - 1)
    have hsub_yk : D k ⊆ (Nat.primesLE (⌊yk⌋₊ + 1) ×ˢ Nat.primesLE (⌊yk⌋₊ + 1)).filter
        (fun pq : ℕ × ℕ ↦ (pq.1 - 1).lcm (pq.2 - 1) ≤ ⌊yk⌋₊) := fun ⟨p, q⟩ hpq ↦ by
      rcases mem_filter.mp hpq with ⟨hpqP, hlo, hhi⟩; dsimp only at hlo hhi
      rcases mem_product.mp hpqP with ⟨hp, hq⟩
      have hpr := Nat.prime_of_mem_primesLE hp; have hqr := Nat.prime_of_mem_primesLE hq
      have hL_pos : 0 < (p - 1).lcm (q - 1) := lt_of_lt_of_le (pow_pos Nat.two_pos k) hlo
      have hp_dvd := Nat.le_of_dvd hL_pos (Nat.dvd_lcm_left _ _)
      have hq_dvd := Nat.le_of_dvd hL_pos (Nat.dvd_lcm_right _ _)
      rw [show ⌊yk⌋₊ = 2 ^ (k + 1) - 1 from Nat.floor_natCast _,
        show 2 ^ (k + 1) - 1 + 1 = 2 ^ (k + 1) by omega]
      refine mem_filter.mpr ⟨mem_product.mpr ⟨Nat.mem_primesLE.mpr ⟨by omega, hpr⟩,
        Nat.mem_primesLE.mpr ⟨by omega, hqr⟩⟩, ?_⟩
      dsimp only; omega
    have hcard_yk : ((D k).card : ℝ) ≤ Cp * ((2 ^ (k + 1) : ℕ) : ℝ) :=
      ((Nat.cast_le (α := ℝ).mpr (Finset.card_le_card hsub_yk)).trans (hCp yk hyk1)).trans
        (mul_le_mul_of_nonneg_left (by dsimp [yk]; exact_mod_cast Nat.sub_le _ 1) hCp_pos.le)
    calc (∑ pq ∈ D k, (((pq.1 - 1).lcm (pq.2 - 1) : ℕ) : ℝ)⁻¹)
        ≤ ((D k).card : ℝ) * ((2 ^ k : ℕ) : ℝ)⁻¹ :=
          (Finset.sum_le_sum (g := fun _ : ℕ × ℕ ↦ ((2 ^ k : ℕ) : ℝ)⁻¹)
            fun pq hpq ↦ inv_anti₀ (by positivity)
              (by exact_mod_cast (mem_filter.mp hpq).2.1)).trans_eq
            (by rw [Finset.sum_const, nsmul_eq_mul])
      _ ≤ (Cp * ((2 ^ (k + 1) : ℕ) : ℝ)) * ((2 ^ k : ℕ) : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_right hcard_yk (by positivity)
      _ = 2 * Cp := by push_cast; rw [pow_succ]; field_simp
  have hK_le : ((K + 1 : ℕ) : ℝ) ≤ 6 * Real.log x := by
    have hpow : (2 : ℝ) ^ K ≤ x ^ 2 :=
      (by exact_mod_cast Nat.pow_log_le_self 2 (by positivity) :
        (2 : ℝ) ^ K ≤ ((⌊x⌋₊ ^ 2 : ℕ) : ℝ)).trans
        (by push_cast; exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le hx_pos.le) 2)
    have hlogK := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hlogK
    have hlog2_x : (1 / 2 : ℝ) ≤ Real.log x :=
      Real.half_le_log_two.trans (Real.log_le_log (by norm_num) hx)
    push_cast at hlogK ⊢; nlinarith [Real.half_le_log_two]
  rw [← Finset.sum_product']
  calc (∑ pq ∈ Nat.primesLE ⌊x⌋₊ ×ˢ Nat.primesLE ⌊x⌋₊,
          (((pq.1 - 1).lcm (pq.2 - 1) : ℕ) : ℝ)⁻¹)
      ≤ ∑ k ∈ range (K + 1), ∑ pq ∈ D k, (((pq.1 - 1).lcm (pq.2 - 1) : ℕ) : ℝ)⁻¹ :=
        (Finset.sum_le_sum_of_subset_of_nonneg hcov fun _ _ _ ↦ by positivity).trans
          (sum_biUnion_le_of_nonneg fun _ ↦ by positivity)
    _ ≤ ((K + 1 : ℕ) : ℝ) * (2 * Cp) :=
        (Finset.sum_le_sum fun k _ ↦ hblock k).trans_eq
          (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
    _ ≤ 12 * Cp * Real.log x :=
        (mul_le_mul_of_nonneg_right hK_le (by positivity)).trans_eq (by ring)

end PrimePairLcmBounds

end Papers.arxiv_2208_06704
