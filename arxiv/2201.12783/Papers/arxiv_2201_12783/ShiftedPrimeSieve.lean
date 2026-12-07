module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuchen Ding, "On a problem of Romanoff
   type", arXiv:2201.12783, https://arxiv.org/abs/2201.12783, DOI:
   https://doi.org/10.4064/aa220207-14-6. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Sieve.LinearFormSieve

import PaperLib.NumberTheory.SmoothNumbers.DivisorTotient
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Shifted-Prime Pair Sieve Upper Bound with Linear Singular Product

Unconditional Selberg $\Lambda^2$-sieve upper bounds under standard Lean axioms for the shifted
prime-pair count
$\pi_2(x, h) = \#\{(p, q) \in [1, \lfloor x \rfloor_+]^2 : p, q \text{ prime},\; q - p = h\}$ with
linear singular factor $\prod_{p \mid |h|} (1 + p^{-1})$ and odd-prime variant
$\prod_{p \mid |h|,\, p > 2} (1 + p^{-1})$ for nonzero $h \in \mathbb{Z}$ and $x \ge 3$, sifting
over odd primes $3 \le p \le z$ and separating $(2|h|)$-smooth and dyadic factors.

## Main declarations

- `shiftedPrimePairCount`, `shiftedPrimePairCount_of_lt_one`,
  `shiftedPrimePairCount_neg`, `shiftedPrimePairCount_natAbs`,
  `shiftedPrimePairCount_le_linearFormsPrimeCount`: count $\pi_2(x, h)$ and symmetries
- `prod_primeFactors_one_add_inv_le_mul_filter_two_lt`: prime-$2$ Euler-factor bound
- `shiftedPrimePairCount_le_odd`, `shiftedPrimePairCount_le`,
  `exists_shiftedPrimePairCount_le_odd`, `exists_shiftedPrimePairCount_le`:
  explicit and existential $O\bigl(\frac{x}{\log^2 x} \prod_{p \mid |h|} (1 + p^{-1})\bigr)$ bounds

## Source correspondence

Yuchen Ding, *On a problem of Romanoff type* (`arXiv:2201.12783v3`,
`main.tex`, Section 3):
- Count $\pi_2(x, h)$ (line 221): `shiftedPrimePairCount`,
  `shiftedPrimePairCount_def`, `shiftedPrimePairCount_of_lt_one`,
  `shiftedPrimePairCount_neg`, `shiftedPrimePairCount_natAbs`,
  `shiftedPrimePairCount_le_linearFormsPrimeCount`
- Equation  (Nathanson Theorem 7.3, lines 222–224) and odd-prime reduction (line 237):
  `prod_primeFactors_one_add_inv_le_mul_filter_two_lt`,
  `shiftedPrimePairCount_le_odd`, `shiftedPrimePairCount_le`,
  `exists_shiftedPrimePairCount_le_odd`, `exists_shiftedPrimePairCount_le`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2201_12783

open Finset

/-- Count $\pi_2(x, h)$ of prime pairs $(p, q) \in [1, \lfloor x \rfloor_+]^2$ with $q - p = h$. -/
noncomputable def shiftedPrimePairCount (x : ℝ) (h : ℤ) : ℕ :=
  (((Finset.Icc 1 ⌊x⌋₊) ×ˢ (Finset.Icc 1 ⌊x⌋₊)).filter
    fun pq : ℕ × ℕ ↦ pq.1.Prime ∧ pq.2.Prime ∧ (pq.2 : ℤ) - pq.1 = h).card

/-- Definitional unfolding of `shiftedPrimePairCount`. -/
lemma shiftedPrimePairCount_def (x : ℝ) (h : ℤ) :
    shiftedPrimePairCount x h = (((Finset.Icc 1 ⌊x⌋₊) ×ˢ (Finset.Icc 1 ⌊x⌋₊)).filter
      fun pq : ℕ × ℕ ↦ pq.1.Prime ∧ pq.2.Prime ∧ (pq.2 : ℤ) - pq.1 = h).card := by rfl

/-- For every real cutoff $x < 1$ and shift $h \in \mathbb{Z}$, $\pi_2(x, h) = 0$. -/
theorem shiftedPrimePairCount_of_lt_one {x : ℝ} (hx : x < 1) (h : ℤ) :
    shiftedPrimePairCount x h = 0 := by
  rw [shiftedPrimePairCount_def, card_eq_zero, filter_eq_empty_iff]
  intro pq hpq; have h1 := mem_Icc.mp (mem_product.mp hpq).1
  by_cases hx0 : 0 ≤ x
  · have hlt : ⌊x⌋₊ < 1 := (Nat.floor_lt hx0).mpr (by exact_mod_cast hx); omega
  · have hfl : ⌊x⌋₊ = 0 := Nat.floor_of_nonpos (not_le.mp hx0).le; omega

/-- Sign symmetry $\pi_2(x, -h) = \pi_2(x, h)$ obtained by swapping $(p, q) \mapsto (q, p)$. -/
@[simp] theorem shiftedPrimePairCount_neg (x : ℝ) (h : ℤ) :
    shiftedPrimePairCount x (-h) = shiftedPrimePairCount x h := by
  rw [shiftedPrimePairCount_def, shiftedPrimePairCount_def]
  refine card_bij (fun pq _ ↦ pq.swap) (fun ⟨p, q⟩ hpq ↦ ?_)
    (fun _ _ _ _ heq ↦ Prod.swap_inj.mp heq) fun ⟨p, q⟩ hpq ↦ ⟨(q, p), ?_, rfl⟩
  all_goals simp only [mem_filter, mem_product, Prod.swap] at hpq ⊢
  all_goals exact ⟨⟨hpq.1.2, hpq.1.1⟩, hpq.2.2.1, hpq.2.1, by omega⟩

/-- Normalization $\pi_2(x, |h|) = \pi_2(x, h)$ to the nonnegative shift $|h|$. -/
theorem shiftedPrimePairCount_natAbs (x : ℝ) (h : ℤ) :
    shiftedPrimePairCount x (h.natAbs : ℤ) = shiftedPrimePairCount x h := by
  rcases Int.natAbs_eq h with hh | hh
  · rw [← hh]
  · rw [show (h.natAbs : ℤ) = -h by omega, shiftedPrimePairCount_neg]

/-- Projection $(p, q) \mapsto p$ after sign normalization embeds `shiftedPrimePairCount`
into `Int.linearFormsPrimeCount` for $n$ and $n + |h|$. -/
theorem shiftedPrimePairCount_le_linearFormsPrimeCount (x : ℝ) (h : ℤ) :
    shiftedPrimePairCount x h ≤ Int.linearFormsPrimeCount 2 (Fin.cons 1 (fun _ ↦ 1))
      (Fin.cons 0 (fun _ ↦ (h.natAbs : ℤ))) x := by
  rw [← shiftedPrimePairCount_natAbs x h, shiftedPrimePairCount_def, Int.linearFormsPrimeCount_def]
  refine card_le_card_of_injOn Prod.fst (fun ⟨p, q⟩ hpq ↦ ?_) fun ⟨_, _⟩ h₁ ⟨_, _⟩ h₂ hp ↦ ?_
  · simp only [mem_coe, mem_filter, mem_product, mem_Icc] at hpq
    rw [mem_coe, Int.mem_linearFormsPrimeFinset_iff, Fin.forall_fin_two]
    simp only [Fin.cons_zero, Fin.cons_one, one_mul, add_zero]
    exact ⟨hpq.1.1, ⟨p, hpq.2.1, rfl⟩, ⟨q, hpq.2.2.1, by omega⟩⟩
  · simp only [mem_coe, mem_filter] at h₁ h₂; dsimp only [Prod.fst] at hp
    exact Prod.ext hp (by omega)

/-- Isolating $p = 2$ bounds $\prod_{p \mid n} (1 + p^{-1})$ by
$\frac{3}{2} \prod_{p \mid n,\, p > 2} (1 + p^{-1})$. -/
theorem prod_primeFactors_one_add_inv_le_mul_filter_two_lt (n : ℕ) :
    ∏ p ∈ n.primeFactors, (1 + (p : ℝ)⁻¹) ≤
      (3 / 2 : ℝ) * ∏ p ∈ n.primeFactors with 2 < p, (1 + (p : ℝ)⁻¹) := by
  by_cases h2 : 2 ∈ n.primeFactors
  · have hsplit : n.primeFactors = insert 2 (n.primeFactors.filter (fun p ↦ 2 < p)) := by
      ext p; simp only [mem_insert, mem_filter]
      exact ⟨fun hp ↦ eq_or_lt_of_le (Nat.prime_of_mem_primeFactors hp).two_le
        |>.imp_left Eq.symm |>.imp_right (⟨hp, ·⟩), fun hp ↦ hp.elim (· ▸ h2) And.left⟩
    rw [show ∏ p ∈ n.primeFactors, (1 + (p : ℝ)⁻¹) =
        (1 + (2 : ℝ)⁻¹) * ∏ p ∈ n.primeFactors with 2 < p, (1 + (p : ℝ)⁻¹) by
      conv_lhs => rw [hsplit]
      exact prod_insert (by simp)]; norm_num
  · rw [filter_true_of_mem fun p hp ↦ lt_of_le_of_ne
      (Nat.prime_of_mem_primeFactors hp).two_le fun he ↦ h2 (he ▸ hp)]
    linarith [prod_nonneg (s := n.primeFactors) fun p _ ↦ (by positivity : (0 : ℝ) ≤ 1 + (p : ℝ)⁻¹)]

/-! ### Odd-Prime Sifting Product and Local Solution Counts -/

private abbrev shiftA : Fin 2 → ℤ := Fin.cons 1 (fun _ ↦ 1)
private abbrev shiftB (H : ℕ) : Fin 2 → ℤ := Fin.cons 0 (fun _ ↦ (H : ℤ))
private def oddSiftingProd (z : ℕ) : ℕ := ∏ p ∈ (Icc 3 z).filter Nat.Prime, p
private lemma map_prod_primes {M : Type*} [CommMonoid M] (f : ℕ → M) (hf1 : f 1 = 1)
    (hfm : ∀ {a b : ℕ}, a.Coprime b → f (a * b) = f a * f b) {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime) : f (∏ p ∈ S, p) = ∏ p ∈ S, f p := by
  induction S using Finset.cons_induction with
  | empty => exact hf1
  | cons p T hpT ih =>
    have hp := hS p (mem_cons_self p T); have hT := fun q hq ↦ hS q (mem_cons_of_mem hq)
    have hcop := Nat.Coprime.prod_right fun q hq ↦
      (Nat.coprime_primes hp (hT q hq)).mpr fun heq ↦ hpT (heq ▸ hq)
    rw [prod_cons, prod_cons, hfm hcop, ih hT]
private lemma sum_Icc_card_divisors_le {z : ℕ} (hz : 1 ≤ z) :
    ∑ d ∈ Icc 1 z, (d.divisors.card : ℝ) ≤ (z : ℝ) * (Real.log (z : ℝ) + 1) := by
  rw [show ∑ d ∈ Icc 1 z, (d.divisors.card : ℝ) = ∑ a ∈ Icc 1 z, ((z / a : ℕ) : ℝ) by
    simpa only [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one] using
      Nat.sum_Icc_sum_divisors z (fun _ _ ↦ (1 : ℝ))]
  refine (sum_le_sum (g := fun a : ℕ ↦ (z : ℝ) * (a : ℝ)⁻¹) fun a ha ↦ ?_).trans
    ((mul_sum _ _ _).symm.trans_le
      (mul_le_mul_of_nonneg_left (Nat.sum_Icc_inv_le_log_add_one hz) (Nat.cast_nonneg z)))
  rw [← div_eq_mul_inv, le_div_iff₀ (Nat.cast_pos.mpr (mem_Icc.mp ha).1)]
  exact_mod_cast Nat.div_mul_le_self z a
private lemma squarefree_oddSiftingProd (z : ℕ) : Squarefree (oddSiftingProd z) :=
  squarefree_prod_of_pairwise_isCoprime
    (fun _ hp _ hq hne ↦ Nat.coprime_iff_isRelPrime.mp
      ((Nat.coprime_primes (mem_filter.mp hp).2 (mem_filter.mp hq).2).mpr hne))
    fun _ hp ↦ (mem_filter.mp hp).2.squarefree
private lemma mem_Icc_of_prime_dvd_oddSiftingProd {z p : ℕ} (hp : p.Prime)
    (hpP : p ∣ oddSiftingProd z) : 3 ≤ p ∧ p ≤ z := by
  rcases (hp.prime.dvd_finsetProd_iff id).mp hpP with ⟨q, hqS, hpq⟩
  have hpq' := (((mem_filter.mp hqS).2.dvd_iff_eq hp.ne_one).mp hpq).symm
  exact mem_Icc.mp (mem_filter.mp (hpq' ▸ hqS)).1
private lemma linearFormSolutionCount_two_prime (H : ℕ) {p : ℕ} (hp : p.Prime) :
    Int.linearFormSolutionCount 2 shiftA (shiftB H) p = if p ∣ H then 1 else 2 := by
  have : Fact p.Prime := ⟨hp⟩; have : NeZero p := ⟨hp.ne_zero⟩
  rw [Int.linearFormSolutionCount_eq_card_zmod]
  let a₂ : Fin 2 → ℤ := shiftA; let b₂ : Fin 2 → ℤ := shiftB H
  split_ifs with hdvd
  · have hH0 : (H : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff H p).mpr hdvd
    rw [show (univ : Finset (ZMod p)).filter (fun t ↦ ∏ i, ((a₂ i : ZMod p) * t + b₂ i) = 0) =
      {0} by ext t; simp [a₂, b₂, Fin.prod_univ_two, hH0], card_singleton]
  · have hH0 : (H : ZMod p) ≠ 0 := fun h0 ↦ hdvd ((ZMod.natCast_eq_zero_iff H p).mp h0)
    rw [show (univ : Finset (ZMod p)).filter (fun t ↦ ∏ i, ((a₂ i : ZMod p) * t + b₂ i) = 0) =
      {0, -(H : ZMod p)} by ext t; simp [a₂, b₂, Fin.prod_univ_two, add_eq_zero_iff_eq_neg],
      card_pair (neg_ne_zero.mpr hH0).symm]
private lemma linearFormSolutionCount_two_le_card_divisors (H : ℕ) {d : ℕ} (hd : Squarefree d) :
    Int.linearFormSolutionCount 2 shiftA (shiftB H) d ≤ d.divisors.card := by
  rw [← Nat.prod_primeFactors_of_squarefree hd,
    map_prod_primes _ (Int.linearFormSolutionCount_one _ _ _)
      (Int.linearFormSolutionCount_mul_of_coprime _ _ _) (fun _ ↦ Nat.prime_of_mem_primeFactors),
    map_prod_primes (fun n ↦ n.divisors.card) (by simp) (fun h ↦ h.card_divisors_mul)
      (fun _ ↦ Nat.prime_of_mem_primeFactors)]
  exact_mod_cast prod_le_prod₀ (fun _ _ ↦ by positivity) fun p hp ↦ by
    have hpr := Nat.prime_of_mem_primeFactors hp
    rw [linearFormSolutionCount_two_prime H hpr, hpr.divisors, card_pair hpr.ne_one.symm]
    split_ifs <;> norm_num
private lemma sum_divisors_oddSiftingProd_lcm_le (H : ℕ) {z : ℕ} (hz : 1 ≤ z) :
    (∑ d₁ ∈ (oddSiftingProd z).divisors.filter (· ≤ z),
      ∑ d₂ ∈ (oddSiftingProd z).divisors.filter (· ≤ z),
        (Int.linearFormSolutionCount 2 shiftA (shiftB H) (d₁.lcm d₂) : ℝ)) ≤
      (z : ℝ) ^ 2 * (Real.log (z : ℝ) + 1) ^ 2 := by
  let D := (oddSiftingProd z).divisors.filter (· ≤ z); have hP_sq := squarefree_oddSiftingProd z
  have hpt : ∀ d₁ ∈ D, ∀ d₂ ∈ D, (Int.linearFormSolutionCount 2 shiftA (shiftB H) (d₁.lcm d₂) : ℝ) ≤
      (d₁.divisors.card : ℝ) * d₂.divisors.card := fun d₁ hd₁ d₂ hd₂ ↦ by
    have hdvd := Nat.lcm_dvd (Nat.dvd_of_mem_divisors (mem_filter.mp hd₁).1)
      (Nat.dvd_of_mem_divisors (mem_filter.mp hd₂).1)
    have h12 := mul_ne_zero (Nat.pos_of_mem_divisors (mem_filter.mp hd₁).1).ne'
      (Nat.pos_of_mem_divisors (mem_filter.mp hd₂).1).ne'
    exact_mod_cast (linearFormSolutionCount_two_le_card_divisors H
      (hP_sq.squarefree_of_dvd hdvd)).trans ((card_le_card
        (Nat.divisors_subset_of_dvd h12 (Nat.lcm_dvd_mul d₁ d₂))).trans
        (Nat.card_divisors_mul_le d₁ d₂))
  have hsum_d : (∑ d ∈ D, (d.divisors.card : ℝ)) ≤ (z : ℝ) * (Real.log (z : ℝ) + 1) :=
    (sum_le_sum_of_subset_of_nonneg (fun d hd ↦ mem_Icc.mpr
      ⟨Nat.pos_of_mem_divisors (mem_filter.mp hd).1, (mem_filter.mp hd).2⟩)
      fun _ _ _ ↦ by positivity).trans (sum_Icc_card_divisors_le hz)
  refine ((sum_le_sum fun d₁ hd₁ ↦ sum_le_sum (hpt d₁ hd₁)).trans_eq ?_).trans
    ((pow_le_pow_left₀ (sum_nonneg fun _ _ ↦ by positivity) hsum_d 2).trans_eq (by ring))
  rw [sq, sum_mul]; exact sum_congr rfl fun _ _ ↦ (mul_sum _ _ _).symm

/-! ### Prime-Power Splitting and Linear-Exponent Selberg Sum Lower Bound -/

private lemma sol_pos_odd (H z : ℕ) : ∀ p : ℕ, p.Prime → p ∣ oddSiftingProd z →
    0 < Int.linearFormSolutionCount 2 shiftA (shiftB H) p :=
  fun _ hp _ ↦ by rw [linearFormSolutionCount_two_prime H hp]; split_ifs <;> decide
private lemma sol_lt_odd (H z : ℕ) : ∀ p : ℕ, p.Prime → p ∣ oddSiftingProd z →
    Int.linearFormSolutionCount 2 shiftA (shiftB H) p < p := fun _ hp hpP ↦ by
  have := (mem_Icc_of_prime_dvd_oddSiftingProd hp hpP).1
  rw [linearFormSolutionCount_two_prime H hp]; split_ifs <;> omega
private noncomputable def shiftedPrimeBoundingSieve (H : ℕ) (x : ℝ) (z : ℕ) : BoundingSieve :=
  Int.linearFormsBoundingSieve 2 shiftA (shiftB H) x (oddSiftingProd z)
    (squarefree_oddSiftingProd z) (sol_pos_odd H z) (sol_lt_odd H z)
private lemma shiftedPrimeBoundingSieve_selbergTerms_eq {H : ℕ} (hH : 1 ≤ H) (x : ℝ) (z : ℕ)
    {l : ℕ} (hl : l ∣ oddSiftingProd z) :
    (shiftedPrimeBoundingSieve H x z).selbergTerms l =
      (∏ p ∈ l.primeFactors ∩ H.primeFactors, ((p : ℝ)⁻¹ * (1 - (p : ℝ)⁻¹)⁻¹)) *
        (∏ p ∈ l.primeFactors \ H.primeFactors, ((2 / (p : ℝ)) * (1 - 2 / (p : ℝ))⁻¹)) := by
  let s := shiftedPrimeBoundingSieve H x z
  have hl_sq : Squarefree l := (squarefree_oddSiftingProd z).squarefree_of_dvd hl
  have hterms : s.selbergTerms l =
      (∏ p ∈ l.primeFactors ∩ H.primeFactors, (s.nu p * (1 - s.nu p)⁻¹)) *
        (∏ p ∈ l.primeFactors \ H.primeFactors, (s.nu p * (1 - s.nu p)⁻¹)) := by
    rw [BoundingSieve.selbergTerms_apply, show s.nu l = ∏ p ∈ l.primeFactors, s.nu p by
      conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hl_sq]
      exact map_prod_primes s.nu s.nu_mult.1 s.nu_mult.2 fun _ ↦ Nat.prime_of_mem_primeFactors,
      ← prod_mul_distrib]
    conv_lhs => rw [← sdiff_union_inter l.primeFactors H.primeFactors]
    rw [prod_union (disjoint_sdiff_inter _ _), mul_comm]
  have hnu_p : ∀ p : ℕ, p.Prime → s.nu p = if p ∣ H then (p : ℝ)⁻¹ else 2 / (p : ℝ) := fun p hp ↦ by
    dsimp only [s, shiftedPrimeBoundingSieve]
    rw [Int.linearFormsBoundingSieve_nu, Int.linearFormNu_apply,
      ite_eq_right_iff.mpr (hp.ne_zero · |>.elim), linearFormSolutionCount_two_prime H hp]
    split_ifs <;> simp [one_div]
  rw [hterms]; congr 1
  · refine prod_congr rfl fun p hp ↦ ?_
    rw [hnu_p p (Nat.prime_of_mem_primeFactors (mem_inter.mp hp).1)]
    simp [Nat.dvd_of_mem_primeFactors (mem_inter.mp hp).2]
  · refine prod_congr rfl fun p hp ↦ ?_
    have hp_pr := Nat.prime_of_mem_primeFactors (mem_sdiff.mp hp).1
    have hnd : ¬ p ∣ H := fun hd ↦
      (mem_sdiff.mp hp).2 (Nat.mem_primeFactors.mpr ⟨hp_pr, hd, by omega⟩)
    rw [hnu_p p hp_pr]; simp [hnd]
private def partIn (S : Finset ℕ) (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors ∩ S, p ^ n.factorization p
private def partOut (S : Finset ℕ) (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors \ S, p ^ n.factorization p
private lemma primeFactors_prod_factorization {n : ℕ} (hn : n ≠ 0) {A : Finset ℕ}
    (hA : A ⊆ n.primeFactors) : (∏ q ∈ A, q ^ n.factorization q).primeFactors = A := by
  have hne : (∏ q ∈ A, q ^ n.factorization q) ≠ 0 := prod_ne_zero_iff.mpr fun q hq ↦
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hA hq)).ne_zero
  ext p; rw [Nat.mem_primeFactors_of_ne_zero hne]
  refine ⟨fun ⟨hp, hdvd⟩ ↦ ?_, fun hpA ↦ ?_⟩
  · rcases (hp.prime.dvd_finsetProd_iff (fun q ↦ q ^ n.factorization q)).mp hdvd with ⟨q, hqA, h⟩
    exact (((Nat.prime_of_mem_primeFactors (hA hqA)).dvd_iff_eq hp.ne_one).mp
      (hp.dvd_of_dvd_pow h)).symm ▸ hqA
  · have hp := Nat.prime_of_mem_primeFactors (hA hpA)
    exact ⟨hp, (dvd_pow_self p (Nat.Prime.factorization_pos_of_dvd hp hn
      (Nat.dvd_of_mem_primeFactors (hA hpA))).ne').trans
        (dvd_prod_of_mem (fun q ↦ q ^ n.factorization q) hpA)⟩
private lemma partIn_partOut_spec (S : Finset ℕ) {n z : ℕ} (hn1 : 1 ≤ n) (hnz : n ≤ z) :
    partIn S n * partOut S n = n ∧ (1 ≤ partIn S n ∧ partIn S n ≤ z) ∧
      (1 ≤ partOut S n ∧ partOut S n ≤ z) ∧ (partIn S n).primeFactors = n.primeFactors ∩ S ∧
      (partOut S n).primeFactors = n.primeFactors \ S := by
  have hn0 : n ≠ 0 := by omega
  have hmul : partIn S n * partOut S n = n := by
    dsimp only [partIn, partOut]
    rw [mul_comm, ← prod_union (disjoint_sdiff_inter _ _), sdiff_union_inter]
    exact Nat.prod_factorization_pow_eq_self hn0
  have h1 : 1 ≤ partIn S n := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, zero_mul] at hmul; omega
  have h2 : 1 ≤ partOut S n := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hmul; omega
  exact ⟨hmul, ⟨h1, by nlinarith⟩, ⟨h2, by nlinarith⟩,
    primeFactors_prod_factorization hn0 inter_subset_left,
    primeFactors_prod_factorization hn0 sdiff_subset⟩
private lemma sum_pair_inv_primeFactors_mul_eq_le {T : Finset ℕ}
    (hT : ∀ p ∈ T, p.Prime ∧ 3 ≤ p) (z : ℕ) :
    (∑ xy ∈ (Icc 1 z ×ˢ Icc 1 z).filter (fun xy : ℕ × ℕ ↦ (xy.1 * xy.2).primeFactors = T),
      ((xy.1 : ℝ) * xy.2)⁻¹) ≤ ∏ p ∈ T, ((2 / (p : ℝ)) * (1 - 2 / (p : ℝ))⁻¹) := by
  classical
  let E := (range (z + 1) ×ˢ range (z + 1)).erase (0, 0)
  let F : (∀ p ∈ T, ℕ × ℕ) → ℕ × ℕ := fun f ↦
    (∏ p ∈ T.attach, p.1 ^ (f p.1 p.2).1, ∏ p ∈ T.attach, p.1 ^ (f p.1 p.2).2)
  have hcoord : ∀ {n : ℕ}, 1 ≤ n → n ≤ z → n.primeFactors ⊆ T →
      (∀ p ∈ T, n.factorization p < z + 1) ∧ ∏ p ∈ T, p ^ n.factorization p = n :=
    fun {n} hn1 hnz hnT ↦ ⟨fun p hp ↦ Nat.lt_succ_of_le
      (((Nat.lt_pow_self (hT p hp).1.one_lt).le.trans
        (Nat.le_of_dvd hn1 (Nat.ordProj_dvd n p))).trans hnz), by
      rw [← prod_subset hnT fun p _ hnot ↦ by rw [Finsupp.notMem_support_iff.mp hnot, pow_zero]]
      exact Nat.prod_factorization_pow_eq_self (by omega)⟩
  have hsub : (Icc 1 z ×ˢ Icc 1 z).filter (fun xy : ℕ × ℕ ↦ (xy.1 * xy.2).primeFactors = T) ⊆
      (T.pi fun _ ↦ E).image F := by
    rintro ⟨a, b⟩ hab; simp only [mem_filter, mem_product, mem_Icc] at hab
    rcases hab with ⟨⟨⟨ha1, haz⟩, ⟨hb1, hbz⟩⟩, hpf_eq⟩
    have ha0 : a ≠ 0 := by omega
    have hb0 : b ≠ 0 := by omega
    have hunion : a.primeFactors ∪ b.primeFactors = T := Nat.primeFactors_mul ha0 hb0 ▸ hpf_eq
    rcases hcoord ha1 haz (hunion ▸ subset_union_left) with ⟨ha_lt, ha_prod⟩
    rcases hcoord hb1 hbz (hunion ▸ subset_union_right) with ⟨hb_lt, hb_prod⟩
    refine mem_image.mpr ⟨fun p _ ↦ (a.factorization p, b.factorization p),
      mem_pi.mpr fun p hp ↦ mem_erase.mpr ⟨fun h00 ↦ ?_, mem_product.mpr
        ⟨mem_range.mpr (ha_lt p hp), mem_range.mpr (hb_lt p hp)⟩⟩, ?_⟩
    · have hpos := Nat.Prime.factorization_pos_of_dvd (hT p hp).1 (mul_ne_zero ha0 hb0)
        (Nat.dvd_of_mem_primeFactors (hpf_eq ▸ hp))
      rw [Nat.factorization_mul ha0 hb0, Finsupp.add_apply,
        (Prod.mk.inj h00).1, (Prod.mk.inj h00).2] at hpos; omega
    · dsimp only [F]; rw [prod_attach T (fun p ↦ p ^ a.factorization p),
        prod_attach T (fun p ↦ p ^ b.factorization p), ha_prod, hb_prod]
  refine ((sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans
    (sum_image_le_of_nonneg fun _ _ ↦ by positivity)).trans ?_
  rw [show (∑ f ∈ T.pi fun _ ↦ E, (((F f).1 : ℝ) * (F f).2)⁻¹) =
      ∏ p ∈ T, ∑ e ∈ E, ((p : ℝ)⁻¹) ^ e.1 * ((p : ℝ)⁻¹) ^ e.2 by
    rw [prod_sum]; refine sum_congr rfl fun f _ ↦ ?_
    dsimp only [F]; rw [Nat.cast_prod, Nat.cast_prod, ← prod_mul_distrib, ← prod_inv_distrib]
    exact prod_congr rfl fun _ _ ↦ by rw [mul_inv, Nat.cast_pow, Nat.cast_pow, inv_pow, inv_pow]]
  refine prod_le_prod₀ (fun _ _ ↦ sum_nonneg fun _ _ ↦ by positivity) fun p hp ↦ ?_
  have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast (hT p hp).2
  have hp_pos : (0 : ℝ) < p := by linarith
  have hlt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hgeom : ∑ k ∈ range (z + 1), ((p : ℝ)⁻¹) ^ k ≤ (1 - (p : ℝ)⁻¹)⁻¹ := by
    rw [geom_sum_eq hlt.ne, show (((p : ℝ)⁻¹) ^ (z + 1) - 1) / ((p : ℝ)⁻¹ - 1) =
      (1 - ((p : ℝ)⁻¹) ^ (z + 1)) / (1 - (p : ℝ)⁻¹) by
        rw [div_eq_div_iff (sub_ne_zero.mpr hlt.ne) (sub_ne_zero.mpr hlt.ne')]; ring,
      inv_eq_one_div (1 - (p : ℝ)⁻¹)]
    exact div_le_div_of_nonneg_right (sub_le_self 1 (by positivity)) (sub_nonneg.mpr hlt.le)
  rw [show ∑ e ∈ E, ((p : ℝ)⁻¹) ^ e.1 * ((p : ℝ)⁻¹) ^ e.2 =
      (∑ k ∈ range (z + 1), ((p : ℝ)⁻¹) ^ k) ^ 2 - 1 by
    dsimp only [E]; rw [sum_erase_eq_sub (mem_product.mpr ⟨mem_range.mpr (Nat.zero_lt_succ z),
      mem_range.mpr (Nat.zero_lt_succ z)⟩), pow_zero, mul_one, sum_product, ← sum_mul_sum, ← sq]]
  refine (sub_le_sub_right
    (pow_le_pow_left₀ (sum_nonneg fun _ _ ↦ by positivity) hgeom 2) 1).trans ?_
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hp2_pos : (0 : ℝ) < (p : ℝ) - 2 := by linarith
  rw [show (1 - (p : ℝ)⁻¹)⁻¹ ^ 2 - 1 = (2 * (p : ℝ) - 1) / ((p : ℝ) - 1) ^ 2 by
      have := hp_pos.ne'; have := hp1_pos.ne'; field_simp; ring,
    show (2 / (p : ℝ)) * (1 - 2 / (p : ℝ))⁻¹ = 2 / ((p : ℝ) - 2) by
      have := hp_pos.ne'; have := hp2_pos.ne'; field_simp,
    div_le_div_iff₀ (pow_pos hp1_pos 2) hp2_pos]
  nlinarith only [hp3]
private def oddCoreRad (H : ℕ) (ab : ℕ × ℕ) : ℕ :=
  ∏ p ∈ (partOut (2 * H).primeFactors ab.1 * partOut {2} ab.2).primeFactors, p
private lemma decomp_pair_oddSiftingProd {H z : ℕ} (hH : 1 ≤ H) {ab : ℕ × ℕ}
    (hab : ab ∈ Icc 1 ⌊Real.sqrt z⌋₊ ×ˢ Icc 1 ⌊Real.sqrt z⌋₊) :
    let l := oddCoreRad H ab
    l ∈ (oddSiftingProd z).divisors.filter (· ≤ z) ∧
      ∃ u ∈ (Icc 1 z).filter (fun u : ℕ ↦ u.primeFactors ⊆ (2 * H).primeFactors),
      ∃ v ∈ (Icc 1 z).filter (fun v : ℕ ↦ v.primeFactors ⊆ {2}),
      ∃ w₁ ∈ (Icc 1 z).filter (fun w : ℕ ↦ w.primeFactors ⊆ l.primeFactors ∩ H.primeFactors),
      ∃ xy ∈ (Icc 1 z ×ˢ Icc 1 z).filter
        (fun xy : ℕ × ℕ ↦ (xy.1 * xy.2).primeFactors = l.primeFactors \ H.primeFactors),
        ab = (u * xy.1, v * (((∏ p ∈ l.primeFactors ∩ H.primeFactors, p) * w₁) * xy.2)) := by
  rcases ab with ⟨a, b⟩; simp only [mem_product, mem_Icc] at hab
  rcases hab with ⟨⟨ha1, haz₀⟩, ⟨hb1, hbz₀⟩⟩
  have hz₀_sq : ⌊Real.sqrt z⌋₊ * ⌊Real.sqrt z⌋₊ ≤ z := by
    have hm := _root_.mul_self_le_mul_self (Nat.cast_nonneg _) (Nat.floor_le (Real.sqrt_nonneg z))
    rw [Real.mul_self_sqrt (Nat.cast_nonneg z)] at hm; exact_mod_cast hm
  have hz₀_le : ⌊Real.sqrt z⌋₊ ≤ z := (Nat.le_mul_self _).trans hz₀_sq
  let u := partIn (2 * H).primeFactors a; let a' := partOut (2 * H).primeFactors a
  rcases partIn_partOut_spec (2 * H).primeFactors ha1 (haz₀.trans hz₀_le) with
    ⟨hua, ⟨hu1, huz⟩, ⟨ha'1, ha'z⟩, hu_pf, ha'_pf⟩
  let v := partIn {2} b; let b' := partOut {2} b
  rcases partIn_partOut_spec {2} hb1 (hbz₀.trans hz₀_le) with
    ⟨hvb, ⟨hv1, hvz⟩, ⟨hb'1, hb'z⟩, hv_pf, hb'_pf⟩
  let b₁ := partIn H.primeFactors b'; let b₂ := partOut H.primeFactors b'
  rcases partIn_partOut_spec H.primeFactors hb'1 hb'z with
    ⟨hb12, ⟨hb₁1, hb₁z⟩, ⟨hb₂1, hb₂z⟩, hb₁_pf, hb₂_pf⟩
  have ha'0 := Nat.one_le_iff_ne_zero.mp ha'1; have hb'0 := Nat.one_le_iff_ne_zero.mp hb'1
  have hb₁0 := Nat.one_le_iff_ne_zero.mp hb₁1; have hb₂0 := Nat.one_le_iff_ne_zero.mp hb₂1
  let m := a' * b'; have hm1 : 1 ≤ m := Nat.mul_pos ha'1 hb'1
  have hmz : m ≤ z := (Nat.mul_le_mul (by nlinarith : a' ≤ ⌊Real.sqrt z⌋₊)
    (by nlinarith : b' ≤ ⌊Real.sqrt z⌋₊)).trans hz₀_sq
  have hl_pf : (oddCoreRad H (a, b)).primeFactors = a'.primeFactors ∪ b'.primeFactors :=
    (Nat.primeFactors_prod fun _ ↦ Nat.prime_of_mem_primeFactors).trans
      (Nat.primeFactors_mul ha'0 hb'0)
  have h2_2H : 2 ∈ (2 * H).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, dvd_mul_right 2 H, by omega⟩
  have hsub_H : H.primeFactors ⊆ (2 * H).primeFactors := fun p hp ↦ Nat.mem_primeFactors.mpr
    ⟨Nat.prime_of_mem_primeFactors hp, (Nat.dvd_of_mem_primeFactors hp).trans (dvd_mul_left H 2),
      by omega⟩
  have hl_mem : oddCoreRad H (a, b) ∈ (oddSiftingProd z).divisors.filter (· ≤ z) := by
    refine mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨prod_dvd_prod_of_subset m.primeFactors _ id
      fun p hp ↦ ?_, (squarefree_oddSiftingProd z).ne_zero⟩,
      (Nat.le_of_dvd hm1 (Nat.prod_primeFactors_dvd m)).trans hmz⟩
    have hp_pr := Nat.prime_of_mem_primeFactors hp; have := hp_pr.two_le
    have hp_ne2 : p ≠ 2 := fun h2 ↦ by
      rcases mem_union.mp ((Nat.primeFactors_mul ha'0 hb'0) ▸ h2 ▸ hp) with h | h
      · exact (mem_sdiff.mp (ha'_pf ▸ h)).2 h2_2H
      · exact (mem_sdiff.mp (hb'_pf ▸ h)).2 (mem_singleton_self 2)
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,
      (Nat.le_of_dvd hm1 (Nat.dvd_of_mem_primeFactors hp)).trans hmz⟩, hp_pr⟩
  have hT₁_eq : (oddCoreRad H (a, b)).primeFactors ∩ H.primeFactors = b₁.primeFactors := by
    rw [hl_pf, hb₁_pf, ha'_pf]; ext p; simp only [mem_inter, mem_union, mem_sdiff]
    exact ⟨fun ⟨h, hpH⟩ ↦ ⟨h.resolve_left fun ha ↦ ha.2 (hsub_H hpH), hpH⟩,
      fun ⟨hb, hpH⟩ ↦ ⟨Or.inr hb, hpH⟩⟩
  have hT₂_eq : (a' * b₂).primeFactors = (oddCoreRad H (a, b)).primeFactors \ H.primeFactors := by
    rw [Nat.primeFactors_mul ha'0 hb₂0, hl_pf, ha'_pf, hb₂_pf]; ext p
    simp only [mem_union, mem_sdiff]
    exact ⟨fun h ↦ h.elim (fun ha ↦ ⟨Or.inl ha, fun hpH ↦ ha.2 (hsub_H hpH)⟩)
      fun hb ↦ ⟨Or.inr hb.1, hb.2⟩, fun ⟨h, hpH⟩ ↦ h.imp_right (⟨·, hpH⟩)⟩
  let l₁ := ∏ p ∈ (oddCoreRad H (a, b)).primeFactors ∩ H.primeFactors, p
  have hl₁_dvd : l₁ ∣ b₁ := by dsimp only [l₁]; rw [hT₁_eq]; exact Nat.prod_primeFactors_dvd b₁
  let w₁ := b₁ / l₁; have hw₁_eq : l₁ * w₁ = b₁ := Nat.mul_div_cancel' hl₁_dvd
  have hw₁1 : 1 ≤ w₁ := Nat.pos_of_ne_zero fun h0 ↦
    hb₁0 (by calc b₁ = l₁ * w₁ := hw₁_eq.symm
      _ = 0 := by rw [h0, mul_zero])
  have hl₁1 : 1 ≤ l₁ := Nat.pos_of_dvd_of_pos hl₁_dvd hb₁1
  refine ⟨hl_mem, u, mem_filter.mpr ⟨mem_Icc.mpr ⟨hu1, huz⟩, hu_pf ▸ inter_subset_right⟩,
    v, mem_filter.mpr ⟨mem_Icc.mpr ⟨hv1, hvz⟩, hv_pf ▸ inter_subset_right⟩,
    w₁, mem_filter.mpr ⟨mem_Icc.mpr ⟨hw₁1, by nlinarith⟩, fun p hp ↦ hT₁_eq.symm ▸
      Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
        (Nat.dvd_of_mem_primeFactors hp).trans (Nat.div_dvd_of_dvd hl₁_dvd), hb₁0⟩⟩,
    (a', b₂), mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨ha'1, ha'z⟩,
      mem_Icc.mpr ⟨hb₂1, hb₂z⟩⟩, hT₂_eq⟩, by dsimp only; rw [hw₁_eq, hb12, hua, hvb]⟩
private lemma prod_primeFactors_inv_one_sub_inv_eq_div_totient {q : ℕ} (hq : 1 ≤ q) :
    (∏ p ∈ q.primeFactors, (1 - (p : ℝ)⁻¹)⁻¹) = (q : ℝ) / q.totient := by
  rw [Nat.div_totient_eq_prod_primeFactors (by omega)]
  refine prod_congr rfl fun p hp ↦ ?_
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero
  have hp1 : (p : ℝ) - 1 ≠ 0 :=
    sub_ne_zero.mpr (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_one)
  field_simp
private lemma sum_product_mul {α β : Type*} (A : Finset α) (B : Finset β) (f : α → ℝ) (g : β → ℝ) :
    (∑ p ∈ A ×ˢ B, f p.1 * g p.2) = (∑ a ∈ A, f a) * (∑ b ∈ B, g b) := by
  rw [sum_product, ← sum_mul_sum]
private lemma log_sqrt_add_one_sq_le_totient_mul_selbergSum {H : ℕ} (hH : 1 ≤ H) (x : ℝ) (z : ℕ) :
    (Real.log ((⌊Real.sqrt z⌋₊ : ℝ) + 1)) ^ 2 ≤
      2 * (((2 * H : ℕ) : ℝ) / (2 * H).totient) *
        (shiftedPrimeBoundingSieve H x z).selbergSum z := by
  let z₀ := ⌊Real.sqrt z⌋₊; let s := shiftedPrimeBoundingSieve H x z
  have hsq : (Real.log ((z₀ : ℝ) + 1)) ^ 2 ≤
      ∑ ab ∈ Icc 1 z₀ ×ˢ Icc 1 z₀, ((ab.1 : ℝ) * ab.2)⁻¹ := by
    refine (pow_le_pow_left₀ (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) z₀]))
      (Nat.log_one_add_le_sum_Icc_inv z₀) 2).trans_eq ?_
    rw [sq, sum_mul_sum, ← sum_product']; exact sum_congr rfl fun _ _ ↦ (mul_inv _ _).symm
  refine hsq.trans ?_
  rw [← sum_fiberwise_of_maps_to (fun ab hab ↦ (decomp_pair_oddSiftingProd hH hab).1),
    s.selbergSum_def, show s.prodPrimes = oddSiftingProd z from
      Int.linearFormsBoundingSieve_prodPrimes _ _ _ _ _ _ _ _, mul_sum]
  refine sum_le_sum fun l hl ↦ ?_
  have hl_dvd : l ∣ oddSiftingProd z := Nat.dvd_of_mem_divisors (mem_filter.mp hl).1
  let T₁ := l.primeFactors ∩ H.primeFactors; let T₂ := l.primeFactors \ H.primeFactors
  let l₁ := ∏ p ∈ T₁, p
  let U := (Icc 1 z).filter (fun u : ℕ ↦ u.primeFactors ⊆ (2 * H).primeFactors)
  let V := (Icc 1 z).filter (fun v : ℕ ↦ v.primeFactors ⊆ {2})
  let W₁ := (Icc 1 z).filter (fun w : ℕ ↦ w.primeFactors ⊆ T₁)
  let P₂ := (Icc 1 z ×ˢ Icc 1 z).filter (fun xy : ℕ × ℕ ↦ (xy.1 * xy.2).primeFactors = T₂)
  let Φ : (ℕ × ℕ) × (ℕ × ℕ × ℕ) → ℕ × ℕ :=
    fun t ↦ (t.1.1 * t.2.2.1, t.1.2 * ((l₁ * t.2.1) * t.2.2.2))
  have hsub : (Icc 1 z₀ ×ˢ Icc 1 z₀).filter (fun ab ↦ oddCoreRad H ab = l) ⊆
      ((U ×ˢ V) ×ˢ (W₁ ×ˢ P₂)).image Φ := fun ab hab ↦ by
    rcases mem_filter.mp hab with ⟨habI, hl_eq⟩
    have hd := (decomp_pair_oddSiftingProd hH habI).2; rw [hl_eq] at hd
    rcases hd with ⟨u, hu, v, hv, w₁, hw₁, xy, hxy, hab_eq⟩
    exact mem_image.mpr ⟨((u, v), (w₁, xy)), mem_product.mpr ⟨mem_product.mpr ⟨hu, hv⟩,
      mem_product.mpr ⟨hw₁, hxy⟩⟩, hab_eq.symm⟩
  have hfib : ∑ ab ∈ (Icc 1 z₀ ×ˢ Icc 1 z₀).filter (fun ab ↦ oddCoreRad H ab = l),
      ((ab.1 : ℝ) * ab.2)⁻¹ ≤ ((∑ u ∈ U, (u : ℝ)⁻¹) * (∑ v ∈ V, (v : ℝ)⁻¹)) *
        ((∑ w₁ ∈ W₁, ((l₁ : ℝ)⁻¹ * (w₁ : ℝ)⁻¹)) * (∑ xy ∈ P₂, ((xy.1 : ℝ) * xy.2)⁻¹)) := by
    refine ((sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans
      (sum_image_le_of_nonneg fun _ _ ↦ by positivity)).trans_eq ?_
    have hpt : ∀ t ∈ (U ×ˢ V) ×ˢ (W₁ ×ˢ P₂), (((Φ t).1 : ℝ) * (Φ t).2)⁻¹ =
        ((t.1.1 : ℝ)⁻¹ * (t.1.2 : ℝ)⁻¹) *
          (((l₁ : ℝ)⁻¹ * (t.2.1 : ℝ)⁻¹) * ((t.2.2.1 : ℝ) * t.2.2.2)⁻¹) := fun _ _ ↦ by
      dsimp only [Φ]; push_cast [l₁]; simp only [mul_inv]; ring
    rw [sum_congr rfl hpt,
      sum_product_mul (U ×ˢ V) (W₁ ×ˢ P₂) (fun uv ↦ (uv.1 : ℝ)⁻¹ * (uv.2 : ℝ)⁻¹)
        (fun wp ↦ ((l₁ : ℝ)⁻¹ * (wp.1 : ℝ)⁻¹) * ((wp.2.1 : ℝ) * wp.2.2)⁻¹),
      sum_product_mul U V (fun u ↦ (u : ℝ)⁻¹) (fun v ↦ (v : ℝ)⁻¹),
      sum_product_mul W₁ P₂ (fun w ↦ (l₁ : ℝ)⁻¹ * (w : ℝ)⁻¹) (fun xy ↦ ((xy.1 : ℝ) * xy.2)⁻¹)]
  have hU : (∑ u ∈ U, (u : ℝ)⁻¹) ≤ ((2 * H : ℕ) : ℝ) / (2 * H).totient :=
    (sum_inv_primeFactors_subset_le (fun _ ↦ Nat.prime_of_mem_primeFactors) z).trans_eq
      (prod_primeFactors_inv_one_sub_inv_eq_div_totient (by omega))
  have hV : (∑ v ∈ V, (v : ℝ)⁻¹) ≤ 2 :=
    (sum_inv_primeFactors_subset_le (fun _ hp ↦ mem_singleton.mp hp ▸ Nat.prime_two) z).trans_eq
      (by norm_num)
  have hW₁ : (∑ w₁ ∈ W₁, ((l₁ : ℝ)⁻¹ * (w₁ : ℝ)⁻¹)) ≤
      ∏ p ∈ T₁, ((p : ℝ)⁻¹ * (1 - (p : ℝ)⁻¹)⁻¹) := by
    rw [← mul_sum, show (l₁ : ℝ)⁻¹ = ∏ p ∈ T₁, (p : ℝ)⁻¹ by
      dsimp only [l₁]; rw [Nat.cast_prod, prod_inv_distrib], prod_mul_distrib]
    exact mul_le_mul_of_nonneg_left (sum_inv_primeFactors_subset_le
      (fun _ hp ↦ Nat.prime_of_mem_primeFactors (mem_inter.mp hp).1) z) (by positivity)
  have hP₂ : (∑ xy ∈ P₂, ((xy.1 : ℝ) * xy.2)⁻¹) ≤
      ∏ p ∈ T₂, ((2 / (p : ℝ)) * (1 - 2 / (p : ℝ))⁻¹) :=
    sum_pair_inv_primeFactors_mul_eq_le (fun p hp ↦ by
      have hp_pr := Nat.prime_of_mem_primeFactors (mem_sdiff.mp hp).1
      exact ⟨hp_pr, (mem_Icc_of_prime_dvd_oddSiftingProd hp_pr
        ((Nat.dvd_of_mem_primeFactors (mem_sdiff.mp hp).1).trans hl_dvd)).1⟩) z
  have hUV : (∑ u ∈ U, (u : ℝ)⁻¹) * (∑ v ∈ V, (v : ℝ)⁻¹) ≤
      2 * (((2 * H : ℕ) : ℝ) / (2 * H).totient) := by
    linarith [mul_le_mul hU hV (sum_nonneg fun _ _ ↦ by positivity) (by positivity)]
  have hWP : (∑ w₁ ∈ W₁, ((l₁ : ℝ)⁻¹ * (w₁ : ℝ)⁻¹)) * (∑ xy ∈ P₂, ((xy.1 : ℝ) * xy.2)⁻¹) ≤
      s.selbergTerms l := by
    dsimp only [s]; rw [shiftedPrimeBoundingSieve_selbergTerms_eq hH x z hl_dvd]
    exact mul_le_mul hW₁ hP₂ (sum_nonneg fun _ _ ↦ by positivity)
      (prod_nonneg fun p hp ↦ mul_nonneg (by positivity) (inv_nonneg.mpr <| sub_nonneg.mpr
        (inv_le_one_of_one_le₀ (by exact_mod_cast
          (Nat.prime_of_mem_primeFactors (mem_inter.mp hp).1).one_le))))
  exact hfib.trans (mul_le_mul hUV hWP (mul_nonneg (sum_nonneg fun _ _ ↦ by positivity)
    (sum_nonneg fun _ _ ↦ by positivity)) (by positivity))
private lemma div_totient_two_mul_le_prod_odd_primeFactors {H : ℕ} (hH : 1 ≤ H) :
    ((2 * H : ℕ) : ℝ) / (2 * H).totient ≤
      4 * ∏ p ∈ H.primeFactors with 2 < p, (1 + (p : ℝ)⁻¹) := by
  have hpf : (2 * H).primeFactors = insert 2 (H.primeFactors.filter (fun p ↦ 2 < p)) := by
    ext p; rw [mem_insert, mem_filter, Nat.mem_primeFactors, Nat.mem_primeFactors]
    refine ⟨fun ⟨hp, hdvd, _⟩ ↦ ?_, fun h ↦ ?_⟩
    · rcases (hp.dvd_mul).mp hdvd with hp2 | hpH
      · exact Or.inl ((Nat.prime_two.dvd_iff_eq hp.ne_one).mp hp2).symm
      · exact eq_or_lt_of_le hp.two_le |>.imp_left Eq.symm |>.imp_right (⟨⟨hp, hpH, by omega⟩, ·⟩)
    · rcases h with rfl | ⟨⟨hp, hpH, _⟩, _⟩
      · exact ⟨Nat.prime_two, dvd_mul_right 2 H, by omega⟩
      · exact ⟨hp, hpH.trans (dvd_mul_left H 2), by omega⟩
  rw [← prod_primeFactors_inv_one_sub_inv_eq_div_totient (by omega : 1 ≤ 2 * H), hpf,
    prod_insert (by simp)]
  have hle := prod_one_sub_inv_zpow_neg_le (S := H.primeFactors.filter (fun p ↦ 2 < p))
    (fun _ hp ↦ (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).two_le) 1
  simp only [zpow_neg_one, Nat.cast_one, pow_one, one_div] at hle; norm_num at hle ⊢; linarith
private lemma one_le_prod_one_add_inv (S : Finset ℕ) : 1 ≤ ∏ p ∈ S, (1 + (p : ℝ)⁻¹) :=
  prod_induction _ (1 ≤ ·) (fun _ _ ↦ one_le_mul_of_one_le_of_one_le) le_rfl
    fun _ _ ↦ le_add_of_nonneg_right (by positivity)

/-! ### Unconditional Shifted-Prime Upper Bounds with Exponent $1$ -/

/-- Explicit shifted-prime upper bound over odd prime divisors: for nonzero $h \in \mathbb{Z}$ and
$x \ge 3$, $\pi_2(x, h) \le 2^{12} \frac{x}{\log^2 x} \prod_{p \mid |h|,\, p > 2} (1 + p^{-1})$. -/
theorem shiftedPrimePairCount_le_odd {h : ℤ} (hh : h ≠ 0) {x : ℝ} (hx : 3 ≤ x) :
    (shiftedPrimePairCount x h : ℝ) ≤ (2 : ℝ) ^ 12 * (x / (Real.log x) ^ 2) *
      ∏ p ∈ h.natAbs.primeFactors with 2 < p, (1 + (p : ℝ)⁻¹) := by
  let H := h.natAbs; have hH : 1 ≤ H := Int.natAbs_pos.mpr hh; have hx_pos : 0 < x := by linarith
  have hlog1 : 1 ≤ Real.log x := (Real.le_log_iff_exp_le hx_pos).mpr
    (Real.exp_one_lt_d9.le.trans (by linarith))
  have hlog_pos : 0 < Real.log x := by linarith
  let P_odd : ℝ := ∏ p ∈ H.primeFactors with 2 < p, (1 + (p : ℝ)⁻¹)
  have hP1 : 1 ≤ P_odd := one_le_prod_one_add_inv _
  let R : ℝ := x ^ (1 / 4 : ℝ); have hR1 : 1 < R := Real.one_lt_rpow (by linarith) (by norm_num)
  let z : ℕ := ⌊R⌋₊; have hz1 : 1 ≤ z := Nat.le_floor (by exact_mod_cast hR1.le)
  have hz_le_R : (z : ℝ) ≤ R := Nat.floor_le (by positivity)
  have hlog_z₀ : Real.log x / 8 ≤ Real.log ((⌊Real.sqrt z⌋₊ : ℝ) + 1) := by
    have hm := _root_.mul_self_lt_mul_self (Real.sqrt_nonneg z) (Nat.lt_floor_add_one (Real.sqrt z))
    rw [Real.mul_self_sqrt (Nat.cast_nonneg z), ← sq] at hm
    have hz_lt : z < (⌊Real.sqrt z⌋₊ + 1) ^ 2 := by exact_mod_cast hm
    have hz1_le : (z : ℝ) + 1 ≤ ((⌊Real.sqrt z⌋₊ : ℝ) + 1) ^ 2 := by exact_mod_cast hz_lt
    have hlog_R := Real.log_lt_log (by positivity) ((Nat.lt_floor_add_one R).trans_le hz1_le)
    dsimp only [R] at hlog_R; rw [Real.log_rpow hx_pos, Real.log_pow, Nat.cast_ofNat] at hlog_R
    linarith only [hlog_R]
  let s := shiftedPrimeBoundingSieve H x z
  have hS_pos : 0 < s.selbergSum z := lt_of_lt_of_le zero_lt_one (s.one_le_selbergSum hz1)
  have hmain : x / s.selbergSum z ≤ 512 * (x / (Real.log x) ^ 2) * P_odd := by
    have h1 : (Real.log x) ^ 2 / 64 ≤ 8 * P_odd * s.selbergSum z := calc
      (Real.log x) ^ 2 / 64 = (Real.log x / 8) ^ 2 := by ring
      _ ≤ (Real.log ((⌊Real.sqrt z⌋₊ : ℝ) + 1)) ^ 2 := pow_le_pow_left₀ (by positivity) hlog_z₀ 2
      _ ≤ 2 * (((2 * H : ℕ) : ℝ) / (2 * H).totient) * s.selbergSum z :=
          log_sqrt_add_one_sq_le_totient_mul_selbergSum hH x z
      _ ≤ 2 * (4 * P_odd) * s.selbergSum z := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (div_totient_two_mul_le_prod_odd_primeFactors hH) (by norm_num)) hS_pos.le
      _ = 8 * P_odd * s.selbergSum z := by ring
    rw [div_le_iff₀ hS_pos]
    calc x = (64 * x / (Real.log x) ^ 2) * ((Real.log x) ^ 2 / 64) := by field_simp
      _ ≤ (64 * x / (Real.log x) ^ 2) * (8 * P_odd * s.selbergSum z) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 512 * (x / (Real.log x) ^ 2) * P_odd * s.selbergSum z := by ring
  have herr : 2 * (z : ℝ) + (z : ℝ) ^ 2 * (Real.log (z : ℝ) + 1) ^ 2 ≤
      2304 * (x / (Real.log x) ^ 2) * P_odd := by
    have hz_sq : (z : ℝ) ^ 2 ≤ Real.sqrt x := (pow_le_pow_left₀ (Nat.cast_nonneg z)
      hz_le_R 2).trans_eq <| by
        dsimp only [R]; rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le, Real.sqrt_eq_rpow]
        norm_num
    have hz_sqrt : (z : ℝ) ≤ Real.sqrt x :=
      (le_self_pow₀ (by exact_mod_cast hz1 : (1 : ℝ) ≤ z) (by decide)).trans hz_sq
    have hlogz : Real.log (z : ℝ) + 1 ≤ 2 * Real.log x := by
      have h1 : Real.log (z : ℝ) ≤ Real.log x / 4 := (Real.log_le_log (by exact_mod_cast hz1)
        hz_le_R).trans_eq <| by dsimp only [R]; rw [Real.log_rpow hx_pos]; ring
      linarith
    have hpoly : 2 * (z : ℝ) + (z : ℝ) ^ 2 * (Real.log (z : ℝ) + 1) ^ 2 ≤
        6 * Real.sqrt x * (Real.log x) ^ 2 := by
      have ht2 : (z : ℝ) ^ 2 * (Real.log (z : ℝ) + 1) ^ 2 ≤ Real.sqrt x * (4 * (Real.log x) ^ 2) :=
        mul_le_mul hz_sq ((pow_le_pow_left₀ (add_nonneg (Real.log_natCast_nonneg z) zero_le_one)
          hlogz 2).trans_eq (by ring)) (sq_nonneg _) (Real.sqrt_nonneg x)
      have ht1 : 2 * (z : ℝ) ≤ 2 * Real.sqrt x * (Real.log x) ^ 2 :=
        (by linarith only [hz_sqrt] : 2 * (z : ℝ) ≤ 2 * Real.sqrt x * 1).trans
          (mul_le_mul_of_nonneg_left (one_le_pow₀ hlog1) (by positivity))
      linarith only [ht1, ht2]
    have hexp4 : (Real.log x) ^ 4 ≤ 384 * Real.sqrt x := by
      have h1 := Real.pow_div_factorial_le_exp (Real.log x / 2) (by positivity) 4
      rw [show Real.exp (Real.log x / 2) = Real.sqrt x by
          rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx_pos]; congr 1; ring,
        div_pow, show (4 : ℕ).factorial = 24 by decide, Nat.cast_ofNat] at h1
      linarith [(div_le_iff₀ (by norm_num)).mp ((div_le_iff₀ (by norm_num)).mp h1)]
    have hx_bd : 6 * Real.sqrt x * (Real.log x) ^ 2 ≤ 2304 * (x / (Real.log x) ^ 2) := by
      rw [mul_div_assoc', le_div_iff₀ (pow_pos hlog_pos 2)]
      calc 6 * Real.sqrt x * (Real.log x) ^ 2 * (Real.log x) ^ 2
          = 6 * Real.sqrt x * (Real.log x) ^ 4 := by ring
        _ ≤ 6 * Real.sqrt x * (384 * Real.sqrt x) := mul_le_mul_of_nonneg_left hexp4 (by positivity)
        _ = 2304 * (Real.sqrt x * Real.sqrt x) := by ring
        _ = 2304 * x := by rw [Real.mul_self_sqrt hx_pos.le]
    exact (hpoly.trans hx_bd).trans
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hP1 (by positivity))
  have hsift := Int.linearFormsSiftedCount_le_div_selbergSum_add 2 shiftA (shiftB H) x
    (oddSiftingProd z) (squarefree_oddSiftingProd z) (sol_pos_odd H z) (sol_lt_odd H z) hz1
  rw [max_eq_left hx_pos.le] at hsift
  have hred : (shiftedPrimePairCount x h : ℝ) ≤
      2 * (z : ℝ) + (Int.linearFormsSiftedCount 2 shiftA (shiftB H) x (oddSiftingProd z) : ℝ) := by
    have ha_ne : ∀ i : Fin 2, shiftA i ≠ 0 := Fin.forall_fin_two.mpr ⟨one_ne_zero, one_ne_zero⟩
    have hn : shiftedPrimePairCount x h ≤
        2 * z + Int.linearFormsSiftedCount 2 shiftA (shiftB H) x (oddSiftingProd z) :=
      (shiftedPrimePairCount_le_linearFormsPrimeCount x h).trans
        (Int.linearFormsPrimeCount_le_mul_add_siftedCount_of_dvd_le 2 ha_ne x
          (P := oddSiftingProd z) fun _ hp hpP ↦ (mem_Icc_of_prime_dvd_oddSiftingProd hp hpP).2)
    exact (Nat.cast_le.mpr hn).trans_eq (by push_cast; rfl)
  have hrem := sum_divisors_oddSiftingProd_lcm_le H hz1
  have hcomb : (shiftedPrimePairCount x h : ℝ) ≤ (512 + 2304) * (x / (Real.log x) ^ 2) * P_odd := by
    dsimp only [s, shiftedPrimeBoundingSieve] at hmain
    linarith only [hred, hsift, hmain, hrem, herr]
  exact hcomb.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by norm_num : (512 + 2304 : ℝ) ≤ 2 ^ 12) (by positivity))
    (by positivity))

/-- Explicit shifted-prime upper bound with linear singular product: for nonzero $h \in \mathbb{Z}$
and $x \ge 3$, $\pi_2(x, h) \le 2^{12} \frac{x}{\log^2 x} \prod_{p \mid |h|} (1 + p^{-1})$. -/
theorem shiftedPrimePairCount_le {h : ℤ} (hh : h ≠ 0) {x : ℝ} (hx : 3 ≤ x) :
    (shiftedPrimePairCount x h : ℝ) ≤
      (2 : ℝ) ^ 12 * (x / (Real.log x) ^ 2) * ∏ p ∈ h.natAbs.primeFactors, (1 + (p : ℝ)⁻¹) := by
  have hprod_le : (∏ p ∈ h.natAbs.primeFactors with 2 < p, (1 + (p : ℝ)⁻¹)) ≤
      ∏ p ∈ h.natAbs.primeFactors, (1 + (p : ℝ)⁻¹) := by
    rw [← prod_filter_mul_prod_filter_not h.natAbs.primeFactors (fun p ↦ 2 < p)]
    exact le_mul_of_one_le_right (prod_nonneg fun _ _ ↦ by positivity) (one_le_prod_one_add_inv _)
  exact (shiftedPrimePairCount_le_odd hh hx).trans
    (mul_le_mul_of_nonneg_left hprod_le (by positivity))

/-- Existential odd-prime shifted-prime upper bound with linear singular product for $x \ge 3$. -/
theorem exists_shiftedPrimePairCount_le_odd :
    ∃ C > 0, ∀ (h : ℤ), h ≠ 0 → ∀ (x : ℝ), 3 ≤ x →
      (shiftedPrimePairCount x h : ℝ) ≤ C * (x / (Real.log x) ^ 2) *
        ∏ p ∈ h.natAbs.primeFactors with 2 < p, (1 + (p : ℝ)⁻¹) :=
  ⟨(2 : ℝ) ^ 12, by positivity, fun _ hh _ hx ↦ shiftedPrimePairCount_le_odd hh hx⟩

/-- Existential shifted-prime upper bound with linear singular product for $x \ge 3$. -/
theorem exists_shiftedPrimePairCount_le :
    ∃ C > 0, ∀ (h : ℤ), h ≠ 0 → ∀ (x : ℝ), 3 ≤ x →
      (shiftedPrimePairCount x h : ℝ) ≤
        C * (x / (Real.log x) ^ 2) * ∏ p ∈ h.natAbs.primeFactors, (1 + (p : ℝ)⁻¹) :=
  ⟨(2 : ℝ) ^ 12, by positivity, fun _ hh _ hx ↦ shiftedPrimePairCount_le hh hx⟩

end Papers.arxiv_2201_12783
