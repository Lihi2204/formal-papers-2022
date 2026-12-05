module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zikang Dong, Bin Wei, "A note on the large
   values of $|\zeta^{(\ell)}(1+{\rm i}t)|$", arXiv:2203.16086,
   https://arxiv.org/abs/2203.16086. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.NatDivisors
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni

import PaperLib.NumberTheory.EulerProduct.HarmonicInterval
import PaperLib.NumberTheory.EulerProduct.MertensProduct
import PaperLib.NumberTheory.EulerProduct.PrimeSupport

/-!
# Resonator Divisor Sets, Coprime Factorizations, and Weighted Euler Products

This module defines the resonator primes $p \le x$, the resonator modulus $\mathcal{P}(x, b)$,
the divisor set $\mathcal{M}(x, b)$, the prime-cutoff hierarchy $\mathcal{M}_j(x, b, J)$, and the
weighted reciprocal sum $\mathcal{S}(x; b, \ell)$, proves the exact coprime factorization of
divisor-multiplicity sums, and establishes the uniform weighted Euler-product asymptotic formula
(`\ref{lm523}`).

## Main declarations

- `Papers.arxiv_2203_16086.resonatorPrimes`, `Papers.arxiv_2203_16086.resonatorModulus`,
  `Papers.arxiv_2203_16086.resonatorSet`, `Papers.arxiv_2203_16086.resonatorBucket`,
  `Papers.arxiv_2203_16086.resonatorWeightedSum`: core resonator sets and weighted sums.
- `Papers.arxiv_2203_16086.resonatorSet_card`: exact cardinality formula
  $|\mathcal{M}| = b^{\pi(x)}$.
- `Papers.arxiv_2203_16086.card_divisors_filter_mul_dvd`,
  `Papers.arxiv_2203_16086.sum_divisors_mul_card_eq_card_mul_prod`: coprime divisor-filter
  splitting and exact Euler-product factorization over subsets
  $A \subseteq \mathrm{resonatorPrimes}(x)$.
- `Papers.arxiv_2203_16086.prod_prime_weighted_recip_asymp`: uniform asymptotic estimate for
  $\prod_{p \le x} \sum_{\nu=0}^{b-1} (1 - \nu/b) p^{-\nu}$ (`\ref{lm523}`).

## Source correspondence

- `main.tex`:
  - Equations `\eqref{PM}`, `\eqref{Mj}` and weighted sum $\mathcal{S}(x; \ell)$ (lines 224–244).
  - Lemma `\ref{lm523}` (lines 266–296):
    `Papers.arxiv_2203_16086.prod_prime_weighted_recip_asymp`.
  - Coprime divisor factorization (lines 313–334):
    `Papers.arxiv_2203_16086.sum_divisors_mul_card_eq_card_mul_prod`.

## Formalization Notes

- `main.tex` (lines 313–328): writes
  $m_2 \in \mathcal{M} \setminus \mathcal{M}_i$ and asserts
  $\sum_{m_2 \in \mathcal{M} \setminus \mathcal{M}_i} 1 = \prod_{x^{i/J} < p \le x} b$, whereas
  $|\mathcal{M} \setminus \mathcal{M}_i| = b^{\pi(x)} - b^{\pi(x^{i/J})}$. Repaired in
  `sum_divisors_mul_card_eq_card_mul_prod` using divisors of
  $\prod_{p \in \mathcal{P}(x) \setminus A} p^{b-1}$ (see `README.md#formalization-notes`).
-/

@[expose] public section

open Filter Finset
open scoped BigOperators Topology

namespace Papers.arxiv_2203_16086

/-! ### Resonator Primes, Modulus, Divisor Hierarchy, and Weighted Reciprocal Sums -/

section Definitions

/-- The finite set of primes $p \le x$ (i.e. primes in `[1, ⌊x⌋₊]`). -/
noncomputable def resonatorPrimes (x : ℝ) : Finset ℕ :=
  (Icc 1 ⌊x⌋₊).filter Nat.Prime

/-- Definitional equation for `resonatorPrimes`. -/
lemma resonatorPrimes_def (x : ℝ) :
    resonatorPrimes x = (Icc 1 ⌊x⌋₊).filter Nat.Prime := rfl

/-- Membership characterization for `resonatorPrimes`. -/
@[simp, grind =]
lemma mem_resonatorPrimes {x : ℝ} {p : ℕ} :
    p ∈ resonatorPrimes x ↔ 1 ≤ p ∧ p ≤ ⌊x⌋₊ ∧ p.Prime := by
  simp [resonatorPrimes_def, mem_filter, mem_Icc, and_assoc]

/-- Monotonicity of `resonatorPrimes` in the cutoff `x`. -/
theorem resonatorPrimes_mono {x y : ℝ} (hxy : x ≤ y) :
    resonatorPrimes x ⊆ resonatorPrimes y := by
  intro p hp
  rw [mem_resonatorPrimes] at hp ⊢
  exact ⟨hp.1, hp.2.1.trans (Nat.floor_mono hxy), hp.2.2⟩

/-- The resonator modulus $\mathcal{P}(x, b) = \prod_{p \le x} p^{b - 1}$. -/
noncomputable def resonatorModulus (x : ℝ) (b : ℕ) : ℕ :=
  ∏ p ∈ resonatorPrimes x, p ^ (b - 1)

/-- Definitional equation for `resonatorModulus`. -/
lemma resonatorModulus_def (x : ℝ) (b : ℕ) :
    resonatorModulus x b = ∏ p ∈ resonatorPrimes x, p ^ (b - 1) := rfl

/-- The resonator modulus $\mathcal{P}(x, b)$ is strictly positive. -/
theorem resonatorModulus_pos (x : ℝ) (b : ℕ) : 0 < resonatorModulus x b := by
  rw [resonatorModulus_def]
  exact prod_pos fun p hp ↦ pow_pos (mem_resonatorPrimes.mp hp).2.2.pos _

/-- The resonator modulus $\mathcal{P}(x, b)$ is nonzero. -/
theorem resonatorModulus_ne_zero (x : ℝ) (b : ℕ) : resonatorModulus x b ≠ 0 :=
  (resonatorModulus_pos x b).ne'

/-- The resonator divisor set $\mathcal{M}(x, b) = \{n \in \mathbb{N} : n \mid \mathcal{P}(x, b)\}$.
-/
noncomputable def resonatorSet (x : ℝ) (b : ℕ) : Finset ℕ :=
  (resonatorModulus x b).divisors

/-- Definitional equation for `resonatorSet`. -/
lemma resonatorSet_def (x : ℝ) (b : ℕ) :
    resonatorSet x b = (resonatorModulus x b).divisors := rfl

/-- Membership characterization for `resonatorSet`. -/
@[simp, grind =]
lemma mem_resonatorSet_iff {x : ℝ} {b n : ℕ} :
    n ∈ resonatorSet x b ↔ n ∣ resonatorModulus x b := by
  rw [resonatorSet_def, Nat.mem_divisors]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, resonatorModulus_ne_zero x b⟩⟩

/-- Every element of `resonatorSet x b` is positive. -/
theorem pos_of_mem_resonatorSet {x : ℝ} {b n : ℕ} (hn : n ∈ resonatorSet x b) : 0 < n :=
  Nat.pos_of_ne_zero fun h0 ↦
    resonatorModulus_ne_zero x b (zero_dvd_iff.mp (h0 ▸ mem_resonatorSet_iff.mp hn))

/-- Every element of `resonatorSet x b` is at most $\mathcal{P}(x, b)$. -/
theorem le_resonatorModulus_of_mem_resonatorSet {x : ℝ} {b n : ℕ}
    (hn : n ∈ resonatorSet x b) : n ≤ resonatorModulus x b :=
  Nat.le_of_dvd (resonatorModulus_pos x b) (mem_resonatorSet_iff.mp hn)

/-- `1` always belongs to `resonatorSet x b`. -/
theorem one_mem_resonatorSet (x : ℝ) (b : ℕ) : 1 ∈ resonatorSet x b :=
  mem_resonatorSet_iff.mpr (one_dvd _)

/-- `resonatorSet` is divisor-closed. -/
theorem mem_resonatorSet_of_dvd {x : ℝ} {b k m : ℕ}
    (hm : m ∈ resonatorSet x b) (hkm : k ∣ m) : k ∈ resonatorSet x b :=
  mem_resonatorSet_iff.mpr (hkm.trans (mem_resonatorSet_iff.mp hm))

/-- Exact cardinality $|\mathcal{M}(x, b)| = b^{\pi(x)}$ for $b \ge 1$. -/
theorem resonatorSet_card {x : ℝ} {b : ℕ} (hb : 1 ≤ b) :
    (resonatorSet x b).card = b ^ (resonatorPrimes x).card := by
  rw [resonatorSet_def, resonatorModulus_def]
  have hsum := EulerProduct.sum_divisors_prod_pow_eq_prod_Iic
    (f := fun _ : ℕ ↦ (1 : ℕ)) rfl (fun _ ↦ (mul_one 1).symm)
    (F := resonatorPrimes x) (fun _ hp ↦ (mem_resonatorPrimes.mp hp).2.2) (fun _ ↦ b - 1)
  simp only [sum_const, smul_eq_mul, mul_one, Nat.card_Iic, prod_const] at hsum
  rwa [show b - 1 + 1 = b by omega] at hsum

/-- The $j$-th resonator bucket $\mathcal{M}_j(x, b, J) = \mathcal{M}(x^{j/J}, b)$. -/
noncomputable def resonatorBucket (x : ℝ) (b J j : ℕ) : Finset ℕ :=
  resonatorSet (x ^ ((j : ℝ) / (J : ℝ))) b

/-- Definitional equation for `resonatorBucket`. -/
lemma resonatorBucket_def (x : ℝ) (b J j : ℕ) :
    resonatorBucket x b J j = resonatorSet (x ^ ((j : ℝ) / (J : ℝ))) b := rfl

/-- The zeroth resonator bucket $\mathcal{M}_0$ equals $\{1\}$. -/
@[simp, grind =]
theorem resonatorBucket_zero (x : ℝ) (b J : ℕ) :
    resonatorBucket x b J 0 = {1} := by
  have hprimes : resonatorPrimes (x ^ (((0 : ℕ) : ℝ) / (J : ℝ))) = ∅ := by
    ext p
    have hexp : x ^ (((0 : ℕ) : ℝ) / (J : ℝ)) = 1 := by simp
    rw [hexp]
    simp only [mem_resonatorPrimes, Nat.floor_one, notMem_empty, iff_false, not_and]
    intro h1 hp_le hp
    have := hp.two_le
    omega
  rw [resonatorBucket_def, resonatorSet_def, resonatorModulus_def, hprimes, prod_empty,
    Nat.divisors_one]

/-- For $J \ge 1$, the top resonator bucket $\mathcal{M}_J$ equals `resonatorSet x b`. -/
@[simp, grind =]
theorem resonatorBucket_self (x : ℝ) (b : ℕ) {J : ℕ} (hJ : 1 ≤ J) :
    resonatorBucket x b J J = resonatorSet x b := by
  have hJne : (J : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [resonatorBucket_def, div_self hJne, Real.rpow_one]

/-- Monotonicity of `resonatorBucket` in `j` for `x ≥ 1`. -/
theorem resonatorBucket_subset_of_le {x : ℝ} (hx : 1 ≤ x) (b J : ℕ) {i j : ℕ} (hij : i ≤ j) :
    resonatorBucket x b J i ⊆ resonatorBucket x b J j := by
  intro m hm
  rw [resonatorBucket_def, mem_resonatorSet_iff, resonatorModulus_def] at hm ⊢
  have hexp : (i : ℝ) / (J : ℝ) ≤ (j : ℝ) / (J : ℝ) :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr hij) (Nat.cast_nonneg J)
  have hsub : resonatorPrimes (x ^ ((i : ℝ) / (J : ℝ))) ⊆
      resonatorPrimes (x ^ ((j : ℝ) / (J : ℝ))) :=
    resonatorPrimes_mono (Real.rpow_le_rpow_of_exponent_le hx hexp)
  exact hm.trans (prod_dvd_prod_of_subset _ _ _ hsub)

/-- Every element $k \in \mathcal{M}_j \setminus \mathcal{M}_{j-1}$ satisfies $k > x^{(j-1)/J}$. -/
theorem rpow_lt_of_mem_resonatorBucket_sdiff {x : ℝ} (hx : 1 ≤ x) {b J j k : ℕ}
    (hj : 1 ≤ j) (hk : k ∈ resonatorBucket x b J j \ resonatorBucket x b J (j - 1)) :
    x ^ (((j : ℝ) - 1) / (J : ℝ)) < (k : ℝ) := by
  rw [Finset.mem_sdiff] at hk
  rcases hk with ⟨hkj, hknot⟩
  have hkpos : 0 < k := pos_of_mem_resonatorSet hkj
  by_contra! hle
  apply hknot
  rw [resonatorBucket_def, mem_resonatorSet_iff, resonatorModulus_def] at hkj ⊢
  rw [show ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 by simp [hj]]
  set y : ℝ := x ^ (((j : ℝ) - 1) / (J : ℝ))
  have hk_dvd := hkj
  have hprimes_le : ∀ p ∈ k.primeFactors, p ∈ resonatorPrimes y := by
    intro p hp
    rw [Nat.mem_primeFactors] at hp
    have hpk : (p : ℝ) ≤ (k : ℝ) :=
      Nat.cast_le.mpr (Nat.le_of_dvd hkpos hp.2.1)
    have hpy : (p : ℝ) ≤ y := hpk.trans hle
    exact mem_resonatorPrimes.mpr ⟨hp.1.one_lt.le, Nat.le_floor hpy, hp.1⟩
  have hfac_le : ∀ p ∈ k.primeFactors,
      k.factorization p ≤ (∏ q ∈ resonatorPrimes y, q ^ (b - 1)).factorization p := by
    intro p hp
    have hpy := hprimes_le p hp
    have hpj : p ∈ resonatorPrimes (x ^ ((j : ℝ) / (J : ℝ))) := by
      have hexp : ((j : ℝ) - 1) / (J : ℝ) ≤ (j : ℝ) / (J : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg J)
      exact resonatorPrimes_mono (Real.rpow_le_rpow_of_exponent_le hx hexp) hpy
    have h1 := (Nat.factorization_le_iff_dvd hkpos.ne'
      (resonatorModulus_ne_zero _ b)).mpr hk_dvd p
    have hfact_prod : ∀ F : Finset ℕ, (∀ q ∈ F, q.Prime) → p ∈ F →
        (∏ q ∈ F, q ^ (b - 1)).factorization p = b - 1 := by
      intro F hF hpF
      rw [Nat.factorization_prod (fun q hq ↦ pow_ne_zero _ (hF q hq).ne_zero),
        Finset.sum_apply']
      rw [Finset.sum_eq_single p]
      · simp [(hF p hpF).factorization_pow]
      · intro q hq hqp
        simp [(hF q hq).factorization_pow, hqp]
      · intro hnot; exact absurd hpF hnot
    have heq_y := hfact_prod (resonatorPrimes y)
      (fun q hq ↦ (mem_resonatorPrimes.mp hq).2.2) hpy
    have heq_j := hfact_prod (resonatorPrimes (x ^ ((j : ℝ) / (J : ℝ))))
      (fun q hq ↦ (mem_resonatorPrimes.mp hq).2.2) hpj
    rw [heq_y]
    rw [resonatorModulus_def, heq_j] at h1
    exact h1
  refine (Nat.factorization_le_iff_dvd hkpos.ne'
    (prod_ne_zero_iff.mpr fun q hq ↦ pow_ne_zero _ (mem_resonatorPrimes.mp hq).2.2.ne_zero)).mp
    fun p ↦ ?_
  by_cases hp : p ∈ k.primeFactors
  · exact hfac_le p hp
  · rw [Finsupp.notMem_support_iff.mp (by simpa [Nat.support_factorization] using hp)]
    exact Nat.zero_le _

/-- The weighted divisor reciprocal sum
$\mathcal{S}(x; b, \ell) = \sum_{m \in \mathcal{M}(x, b)} \sum_{k \mid m} \frac{(\log k)^\ell}{k}$.
-/
noncomputable def resonatorWeightedSum (x : ℝ) (b ℓ : ℕ) : ℝ :=
  ∑ m ∈ resonatorSet x b, ∑ k ∈ m.divisors, (Real.log (k : ℝ)) ^ ℓ / (k : ℝ)

/-- Definitional equation for `resonatorWeightedSum`. -/
lemma resonatorWeightedSum_def (x : ℝ) (b ℓ : ℕ) :
    resonatorWeightedSum x b ℓ =
      ∑ m ∈ resonatorSet x b, ∑ k ∈ m.divisors, (Real.log (k : ℝ)) ^ ℓ / (k : ℝ) := rfl

/-- Nonnegativity of `resonatorWeightedSum`. -/
theorem resonatorWeightedSum_nonneg (x : ℝ) (b ℓ : ℕ) :
    0 ≤ resonatorWeightedSum x b ℓ := by
  rw [resonatorWeightedSum_def]
  refine sum_nonneg fun _ _ ↦ sum_nonneg fun k _ ↦ ?_
  exact div_nonneg (pow_nonneg (Real.log_natCast_nonneg k) ℓ) (Nat.cast_nonneg k)

end Definitions

/-! ### Exact Coprime Factorization of Divisor-Multiplicity Sums -/

section Factorization

/-- Coprime splitting of the number of divisors of `U * V` divisible by `k₁ * k₂`. -/
theorem card_divisors_filter_mul_dvd {U V k₁ k₂ : ℕ} (hcop : U.Coprime V)
    (hU : U ≠ 0) (hV : V ≠ 0) (hk₁ : k₁ ∣ U) (hk₂ : k₂ ∣ V) :
    ((U * V).divisors.filter (fun m ↦ k₁ * k₂ ∣ m)).card =
      (U.divisors.filter (fun m₁ ↦ k₁ ∣ m₁)).card *
        (V.divisors.filter (fun m₂ ↦ k₂ ∣ m₂)).card := by
  classical
  rw [← card_product]
  refine card_nbij' (fun m ↦ (Nat.gcd m U, Nat.gcd m V)) (fun p ↦ p.1 * p.2) ?_ ?_ ?_ ?_
  · intro m hm
    rw [mem_coe, mem_filter, Nat.mem_divisors] at hm
    have hm1 : Nat.gcd m U ∣ U := Nat.gcd_dvd_right m U
    have hm2 : Nat.gcd m V ∣ V := Nat.gcd_dvd_right m V
    have hm_eq : Nat.gcd m U * Nat.gcd m V = m :=
      (Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime hcop).mpr hm.1.1
    have hk₁_dvd : k₁ ∣ Nat.gcd m U := by
      have hkm : k₁ ∣ Nat.gcd m U * Nat.gcd m V :=
        (dvd_mul_right k₁ k₂).trans (hm.2.trans hm_eq.symm.dvd)
      exact ((hcop.coprime_dvd_left hk₁).coprime_dvd_right hm2).dvd_of_dvd_mul_right hkm
    have hk₂_dvd : k₂ ∣ Nat.gcd m V := by
      have hkm : k₂ ∣ Nat.gcd m U * Nat.gcd m V :=
        (dvd_mul_left k₂ k₁).trans (hm.2.trans hm_eq.symm.dvd)
      exact ((hcop.symm.coprime_dvd_left hk₂).coprime_dvd_right hm1).dvd_of_dvd_mul_left hkm
    exact mem_coe.mpr (mem_product.mpr ⟨mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hm1, hU⟩, hk₁_dvd⟩,
      mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hm2, hV⟩, hk₂_dvd⟩⟩)
  · intro p hp
    rw [mem_coe, mem_product, mem_filter, mem_filter, Nat.mem_divisors, Nat.mem_divisors] at hp
    exact mem_coe.mpr (mem_filter.mpr ⟨Nat.mem_divisors.mpr
      ⟨Nat.mul_dvd_mul hp.1.1.1 hp.2.1.1, mul_ne_zero hU hV⟩,
      Nat.mul_dvd_mul hp.1.2 hp.2.2⟩)
  · intro m hm
    rw [mem_coe, mem_filter, Nat.mem_divisors] at hm
    dsimp only
    exact (Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime hcop).mpr hm.1.1
  · intro p hp
    rw [mem_coe, mem_product, mem_filter, mem_filter, Nat.mem_divisors, Nat.mem_divisors] at hp
    ext
    · dsimp only
      rw [mul_comm p.1 p.2]
      exact Nat.gcd_mul_of_coprime_of_dvd (hcop.symm.coprime_dvd_left hp.2.1.1) hp.1.1.1
    · dsimp only
      exact Nat.gcd_mul_of_coprime_of_dvd (hcop.coprime_dvd_left hp.1.1.1) hp.2.1.1

/-- Exact identity for
$\sum_{k \in \mathcal{M}_A} \frac{1}{k} \sum_{m \in \mathcal{M},\, k \mid m} 1$
as $|\mathcal{M}| \prod_{p \in A} \sum_{\nu=0}^{b-1} (1 - \nu/b) p^{-\nu}$ for any subset
$A \subseteq \mathrm{resonatorPrimes}(x)$ and $b \ge 1$. -/
theorem sum_divisors_mul_card_eq_card_mul_prod {x : ℝ} {b : ℕ} (hb : 1 ≤ b)
    {A : Finset ℕ} (hA : A ⊆ resonatorPrimes x) :
    ∑ k ∈ (∏ p ∈ A, p ^ (b - 1)).divisors,
        (1 / (k : ℝ)) * (((resonatorSet x b).filter (fun m ↦ k ∣ m)).card : ℝ) =
      ((resonatorSet x b).card : ℝ) *
        ∏ p ∈ A, ∑ ν ∈ range b, (1 - (ν : ℝ) / (b : ℝ)) / (p : ℝ) ^ ν := by
  classical
  set P_A := ∏ p ∈ A, p ^ (b - 1)
  set B := resonatorPrimes x \ A
  set P_B := ∏ p ∈ B, p ^ (b - 1)
  have hPA_ne : P_A ≠ 0 :=
    prod_ne_zero_iff.mpr fun p hp ↦ pow_ne_zero _ (mem_resonatorPrimes.mp (hA hp)).2.2.ne_zero
  have hPB_ne : P_B ≠ 0 :=
    prod_ne_zero_iff.mpr fun p hp ↦
      pow_ne_zero _ (mem_resonatorPrimes.mp (sdiff_subset hp)).2.2.ne_zero
  have hcop_AB : P_A.Coprime P_B := by
    refine Nat.Coprime.prod_left fun p hp ↦ Nat.Coprime.prod_right fun q hq ↦ ?_
    refine Nat.Coprime.pow (b - 1) (b - 1) ?_
    exact ((mem_resonatorPrimes.mp (hA hp)).2.2.coprime_iff_not_dvd).mpr fun h ↦ by
      have hpq : p = q :=
        (Nat.prime_dvd_prime_iff_eq (mem_resonatorPrimes.mp (hA hp)).2.2
          (mem_resonatorPrimes.mp (sdiff_subset hq)).2.2).mp h
      exact (Finset.mem_sdiff.mp hq).2 (hpq ▸ hp)
  have hP_eq : resonatorModulus x b = P_A * P_B := by
    rw [resonatorModulus_def, ← prod_sdiff hA, mul_comm]
  have hcard_B : P_B.divisors.card = b ^ B.card := by
    have hsum := EulerProduct.sum_divisors_prod_pow_eq_prod_Iic
      (f := fun _ : ℕ ↦ (1 : ℕ)) rfl (fun _ ↦ (mul_one 1).symm)
      (F := B) (fun p hp ↦ (mem_resonatorPrimes.mp (sdiff_subset hp)).2.2) (fun _ ↦ b - 1)
    simp only [sum_const, smul_eq_mul, mul_one, Nat.card_Iic, prod_const] at hsum
    rwa [show b - 1 + 1 = b by omega] at hsum
  have hcard_A : b ^ A.card * P_B.divisors.card = (resonatorSet x b).card := by
    rw [hcard_B, resonatorSet_card hb, ← pow_add]
    congr 1
    have hcard_union : B.card + A.card = (resonatorPrimes x).card := card_sdiff_add_card_eq_card hA
    omega
  have hdiv_split : ∀ k ∈ P_A.divisors,
      ((resonatorSet x b).filter (fun m ↦ k ∣ m)).card =
        (P_A.divisors.filter (fun m₁ ↦ k ∣ m₁)).card * P_B.divisors.card := by
    intro k hk
    have hsplit := card_divisors_filter_mul_dvd hcop_AB hPA_ne hPB_ne
      (Nat.dvd_of_mem_divisors hk) (one_dvd P_B)
    rw [← hP_eq, ← resonatorSet_def, mul_one] at hsplit
    simpa [one_dvd] using hsplit
  have hswap : ∑ k ∈ P_A.divisors, (1 / (k : ℝ)) *
        ((P_A.divisors.filter (fun m₁ ↦ k ∣ m₁)).card : ℝ) =
      ∑ m₁ ∈ P_A.divisors, ∑ k ∈ m₁.divisors, (1 / (k : ℝ)) := by
    have hstep1 : ∑ k ∈ P_A.divisors, (1 / (k : ℝ)) *
          ((P_A.divisors.filter (fun m₁ ↦ k ∣ m₁)).card : ℝ) =
        ∑ k ∈ P_A.divisors, ∑ m₁ ∈ P_A.divisors, if k ∣ m₁ then (1 / (k : ℝ)) else 0 := by
      refine sum_congr rfl fun k _ ↦ ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    rw [hstep1, sum_comm]
    refine sum_congr rfl fun m₁ hm₁ ↦ ?_
    have hm₁_ne : m₁ ≠ 0 := (Nat.pos_of_mem_divisors hm₁).ne'
    rw [← sum_filter]
    refine sum_congr (by
      ext k
      simp only [mem_filter, Nat.mem_divisors]
      exact ⟨fun ⟨_, hk⟩ ↦ ⟨hk, hm₁_ne⟩, fun ⟨hk, _⟩ ↦
        ⟨⟨hk.trans (Nat.dvd_of_mem_divisors hm₁), hPA_ne⟩, hk⟩⟩) fun _ _ ↦ rfl
  let h : ℕ → ℝ := fun m₁ ↦ ∑ k ∈ m₁.divisors, (1 / (k : ℝ))
  have hh1 : h 1 = 1 := by simp [h]
  have hhmul : ∀ {m n : ℕ}, Nat.Coprime m n → h (m * n) = h m * h n := by
    intro m n hcop
    dsimp only [h]
    rw [Nat.divisors_mul, Finset.mul_def, Finset.sum_image
      (fun a ha b hb hab ↦ hcop.mul_injOn_divisors ha hb hab), sum_product]
    have hfactor : ∀ a ∈ m.divisors, ∀ b ∈ n.divisors,
        (1 / ((a * b : ℕ) : ℝ)) = (1 / (a : ℝ)) * (1 / (b : ℝ)) := by
      intro a _ b _
      push_cast
      ring
    rw [sum_congr rfl fun a ha ↦ sum_congr rfl fun b hb ↦ hfactor a ha b hb, ← sum_mul_sum]
  have heuler := EulerProduct.sum_divisors_prod_pow_eq_prod_Iic hh1 hhmul
    (fun p hp ↦ (mem_resonatorPrimes.mp (hA hp)).2.2) (fun _ ↦ b - 1)
  have hprime_sum : ∀ p ∈ A, (∑ j ∈ Iic (b - 1), h (p ^ j)) =
      (b : ℝ) * ∑ ν ∈ range b, (1 - (ν : ℝ) / (b : ℝ)) / (p : ℝ) ^ ν := by
    intro p hp
    have hp_prime := (mem_resonatorPrimes.mp (hA hp)).2.2
    have hIic : Iic (b - 1) = range b := by
      ext j
      simp only [mem_Iic, mem_range]
      omega
    have hpow : ∀ j : ℕ, h (p ^ j) = ∑ ν ∈ range (j + 1), (1 / (p : ℝ) ^ ν) := by
      intro j
      dsimp only [h]
      rw [Nat.sum_divisors_prime_pow hp_prime]
      refine sum_congr rfl fun ν _ ↦ by push_cast; ring
    rw [hIic]
    simp_rw [hpow]
    have hswap_jν :
        (∑ j ∈ range b, ∑ ν ∈ range (j + 1), (1 / (p : ℝ) ^ ν)) =
          ∑ ν ∈ range b, ∑ j ∈ Ico ν b, (1 / (p : ℝ) ^ ν) := by
      have h1 : (∑ j ∈ range b, ∑ ν ∈ range (j + 1), (1 / (p : ℝ) ^ ν)) =
          ∑ j ∈ range b, ∑ ν ∈ range b, if ν ≤ j then (1 / (p : ℝ) ^ ν) else 0 := by
        refine sum_congr rfl fun j hj ↦ ?_
        rw [mem_range] at hj
        rw [← sum_filter]
        refine sum_congr (by ext ν; simp only [mem_filter, mem_range]; omega) fun _ _ ↦ rfl
      rw [h1, sum_comm]
      refine sum_congr rfl fun ν hν ↦ ?_
      rw [mem_range] at hν
      rw [← sum_filter]
      refine sum_congr (by ext j; simp only [mem_filter, mem_range, mem_Ico]; omega)
        fun _ _ ↦ rfl
    rw [hswap_jν, mul_sum]
    refine sum_congr rfl fun ν hν ↦ ?_
    rw [mem_range] at hν
    rw [sum_const, Nat.card_Ico, nsmul_eq_mul]
    have hb_ne : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Nat.cast_sub hν.le]
    field_simp [hb_ne]
  calc ∑ k ∈ P_A.divisors, (1 / (k : ℝ)) * (((resonatorSet x b).filter (fun m ↦ k ∣ m)).card : ℝ)
      = ∑ k ∈ P_A.divisors, (1 / (k : ℝ)) *
          (((P_A.divisors.filter (fun m₁ ↦ k ∣ m₁)).card : ℝ) * (P_B.divisors.card : ℝ)) := by
          refine sum_congr rfl fun k hk ↦ ?_
          rw [hdiv_split k hk, Nat.cast_mul]
    _ = (P_B.divisors.card : ℝ) *
          ∑ k ∈ P_A.divisors, (1 / (k : ℝ)) *
            ((P_A.divisors.filter (fun m₁ ↦ k ∣ m₁)).card : ℝ) := by
          rw [mul_sum]
          refine sum_congr rfl fun k _ ↦ by ring
    _ = (P_B.divisors.card : ℝ) * ∑ m₁ ∈ P_A.divisors, h m₁ := by rw [hswap]
    _ = (P_B.divisors.card : ℝ) * ∏ p ∈ A, ∑ j ∈ Iic (b - 1), h (p ^ j) := by
          rw [heuler]
    _ = (P_B.divisors.card : ℝ) *
          ∏ p ∈ A, (b : ℝ) * ∑ ν ∈ range b, (1 - (ν : ℝ) / (b : ℝ)) / (p : ℝ) ^ ν := by
          rw [prod_congr rfl hprime_sum]
    _ = ((b ^ A.card * P_B.divisors.card : ℕ) : ℝ) *
          ∏ p ∈ A, ∑ ν ∈ range b, (1 - (ν : ℝ) / (b : ℝ)) / (p : ℝ) ^ ν := by
          rw [prod_mul_distrib, prod_const]
          push_cast
          ring
    _ = ((resonatorSet x b).card : ℝ) *
          ∏ p ∈ A, ∑ ν ∈ range b, (1 - (ν : ℝ) / (b : ℝ)) / (p : ℝ) ^ ν := by
          rw [hcard_A]

end Factorization

/-! ### Proof of Lemma `\ref{lm523}` -/

section Lemma21

private lemma sum_weighted_geom_eq {p : ℕ} (hp : p.Prime) {b : ℕ} (hb : 1 ≤ b) :
    ∑ ν ∈ range b, (1 - (ν : ℝ) / (b : ℝ)) / (p : ℝ) ^ ν =
      ((p : ℝ) / ((p : ℝ) - 1)) *
        (1 - (1 - (p : ℝ) ^ (-(b : ℤ))) / ((b : ℝ) * ((p : ℝ) - 1))) := by
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hp1_ne : (p : ℝ) - 1 ≠ 0 := by linarith
  have hb_ne : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hS : (1 - 1 / (p : ℝ)) *
      (∑ ν ∈ range b, ((b : ℝ) - (ν : ℝ)) / (p : ℝ) ^ ν) =
      (b : ℝ) - ∑ ν ∈ range b, (1 / (p : ℝ) ^ (ν + 1)) := by
    have hrec : ∀ n : ℕ, (1 - 1 / (p : ℝ)) *
        (∑ ν ∈ range n, ((n : ℝ) - (ν : ℝ)) / (p : ℝ) ^ ν) =
        (n : ℝ) - ∑ ν ∈ range n, (1 / (p : ℝ) ^ (ν + 1)) := by
      intro n
      induction n with
      | zero => simp
      | succ k ih =>
        rw [sum_range_succ, sum_range_succ]
        have hstep : ∑ ν ∈ range k, (((k + 1 : ℕ) : ℝ) - (ν : ℝ)) / (p : ℝ) ^ ν =
            (∑ ν ∈ range k, ((k : ℝ) - (ν : ℝ)) / (p : ℝ) ^ ν) +
              ∑ ν ∈ range k, (1 / (p : ℝ) ^ ν) := by
          rw [← sum_add_distrib]
          refine sum_congr rfl fun ν _ ↦ ?_
          push_cast
          ring
        have hgeom : (1 - 1 / (p : ℝ)) * ∑ ν ∈ range k, (1 / (p : ℝ) ^ ν) =
            1 - 1 / (p : ℝ) ^ k := by
          clear ih hstep
          induction k with
          | zero => simp
          | succ m ihm =>
            rw [sum_range_succ, mul_add, ihm]
            have hp_ne : (p : ℝ) ≠ 0 := hp_pos.ne'
            field_simp [hp_ne]
            ring
        rw [hstep]
        push_cast
        rw [mul_add, mul_add, ih, hgeom]
        have hp_ne : (p : ℝ) ≠ 0 := hp_pos.ne'
        field_simp [hp_ne]
        ring
    exact hrec b
  have hgeom2 : ∑ ν ∈ range b, (1 / (p : ℝ) ^ (ν + 1)) =
      (1 - (p : ℝ) ^ (-(b : ℤ))) / ((p : ℝ) - 1) := by
    have hinv : ∑ ν ∈ range b, (1 / (p : ℝ)) ^ ν =
        ((1 / (p : ℝ)) ^ b - 1) / (1 / (p : ℝ) - 1) :=
      geom_sum_eq (x := 1 / (p : ℝ))
        (by rw [one_div]; exact (inv_lt_one_of_one_lt₀ hp_gt1).ne) b
    have hmul : ∑ ν ∈ range b, (1 / (p : ℝ) ^ (ν + 1)) =
        (1 / (p : ℝ)) * ∑ ν ∈ range b, (1 / (p : ℝ)) ^ ν := by
      rw [mul_sum]
      refine sum_congr rfl fun ν _ ↦ by rw [pow_succ', one_div, one_div, mul_inv, inv_pow]
    rw [hmul, hinv, zpow_neg, zpow_natCast, one_div_pow]
    have hp_ne : (p : ℝ) ≠ 0 := hp_pos.ne'
    have h1p_ne : (1 : ℝ) - (p : ℝ) ≠ 0 := by linarith
    field_simp [hp_ne, hp1_ne, h1p_ne]
    ring
  have hLHS : ∑ ν ∈ range b, (1 - (ν : ℝ) / (b : ℝ)) / (p : ℝ) ^ ν =
      (∑ ν ∈ range b, ((b : ℝ) - (ν : ℝ)) / (p : ℝ) ^ ν) / (b : ℝ) := by
    rw [sum_div]
    refine sum_congr rfl fun ν _ ↦ ?_
    field_simp [hb_ne]
  rw [hLHS]
  have hp_ne : (p : ℝ) ≠ 0 := hp_pos.ne'
  have hsol := congrArg (· / ((b : ℝ) * (1 - 1 / (p : ℝ)))) hS
  have hLHS_eq : ((1 - 1 / (p : ℝ)) * ∑ ν ∈ range b, ((b : ℝ) - (ν : ℝ)) / (p : ℝ) ^ ν) /
      ((b : ℝ) * (1 - 1 / (p : ℝ))) =
      (∑ ν ∈ range b, ((b : ℝ) - (ν : ℝ)) / (p : ℝ) ^ ν) / (b : ℝ) := by
    field_simp [hb_ne, hp1_ne, hp_ne]
  rw [hLHS_eq, hgeom2] at hsol
  rw [hsol]
  field_simp [hp_ne, hp1_ne, hb_ne]

private lemma prod_one_sub_bounds {ι : Type*} (s : Finset ι) (u : ι → ℝ)
    (hu : ∀ i ∈ s, 0 ≤ u i ∧ u i ≤ 1) :
    1 - ∑ i ∈ s, u i ≤ ∏ i ∈ s, (1 - u i) ∧ ∏ i ∈ s, (1 - u i) ≤ 1 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have ha0 := (hu a (mem_insert_self a s)).1
    have ihs := ih fun i hi ↦ hu i (mem_insert_of_mem hi)
    have hprod_nn : 0 ≤ ∏ i ∈ s, (1 - u i) :=
      prod_nonneg fun i hi ↦ sub_nonneg.mpr (hu i (mem_insert_of_mem hi)).2
    rw [prod_insert ha, sum_insert ha]
    constructor
    · nlinarith [mul_nonneg ha0 (sub_nonneg.mpr ihs.2)]
    · calc (1 - u a) * ∏ i ∈ s, (1 - u i) ≤ 1 * 1 :=
            mul_le_mul (by linarith) ihs.2 hprod_nn zero_le_one
        _ = 1 := one_mul 1

private lemma sum_prime_one_div_sub_one_le {x : ℝ} (hx : 3 ≤ x) :
    ∑ p ∈ resonatorPrimes x, 1 / ((p : ℝ) - 1) ≤
      Real.log (Real.log x) + EulerProduct.meisselMertensConstant + 16 := by
  have hx2 : 2 ≤ x := by linarith
  have hlogx_gt1 : 1 < Real.log x := by
    have he : Real.exp 1 < x := Real.exp_one_lt_d9.trans_le (by linarith)
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) he
  have hm := EulerProduct.abs_sum_prime_one_div_sub_log_log_sub_meisselMertens_le hx2
  have h1 : ∑ p ∈ resonatorPrimes x, 1 / (p : ℝ) ≤
      Real.log (Real.log x) + EulerProduct.meisselMertensConstant + 15 := by
    have habs := (abs_le.mp hm).2
    have h15 : 15 / Real.log x ≤ 15 := div_le_self (by norm_num) hlogx_gt1.le
    rw [resonatorPrimes_def]
    linarith
  have h2 : ∑ p ∈ resonatorPrimes x, 1 / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 1 := by
    have hsub : resonatorPrimes x ⊆ Icc 2 (max 2 ⌊x⌋₊) := fun p hp ↦ by
      rw [mem_resonatorPrimes] at hp
      exact mem_Icc.mpr ⟨hp.2.2.two_le, hp.2.1.trans (le_max_right 2 _)⟩
    have hcongr : ∑ p ∈ resonatorPrimes x, 1 / ((p : ℝ) * ((p : ℝ) - 1)) =
        ∑ p ∈ resonatorPrimes x, (1 / ((p : ℝ) - 1) - 1 / (p : ℝ)) := by
      refine sum_congr rfl fun p hp ↦ ?_
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (mem_resonatorPrimes.mp hp).2.2.two_le
      field_simp [show (p : ℝ) ≠ 0 by linarith, show (p : ℝ) - 1 ≠ 0 by linarith]
      ring
    have hle1 : ∑ p ∈ resonatorPrimes x, (1 / ((p : ℝ) - 1) - 1 / (p : ℝ)) ≤
        ∑ n ∈ Icc 2 (max 2 ⌊x⌋₊), (1 / ((n : ℝ) - 1) - 1 / (n : ℝ)) := by
      refine sum_le_sum_of_subset_of_nonneg hsub ?_
      intro n hn _
      rw [mem_Icc] at hn
      have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn.1
      have hn_pos : (0 : ℝ) < n := by linarith
      have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
      have heq : 1 / ((n : ℝ) - 1) - 1 / (n : ℝ) = 1 / ((n : ℝ) * ((n : ℝ) - 1)) := by
        field_simp [hn_pos.ne', hn1_pos.ne']
        ring
      rw [heq]
      positivity
    have htele : ∀ N : ℕ, 2 ≤ N →
        ∑ n ∈ Icc 2 N, (1 / ((n : ℝ) - 1) - 1 / (n : ℝ)) = 1 - 1 / (N : ℝ) := by
      intro N hN
      induction N, hN using Nat.le_induction with
      | base => simp [Icc_self]; norm_num
      | succ m hm ih =>
        rw [sum_Icc_succ_top (by omega), ih]
        push_cast
        ring
    have hmax : ∑ n ∈ Icc 2 (max 2 ⌊x⌋₊), (1 / ((n : ℝ) - 1) - 1 / (n : ℝ)) ≤ 1 := by
      rw [htele _ (le_max_left 2 _)]
      have hnn : 0 ≤ 1 / ((max 2 ⌊x⌋₊ : ℕ) : ℝ) := by positivity
      linarith
    exact hcongr ▸ hle1.trans hmax
  have hsplit : ∑ p ∈ resonatorPrimes x, 1 / ((p : ℝ) - 1) =
      (∑ p ∈ resonatorPrimes x, 1 / (p : ℝ)) +
        ∑ p ∈ resonatorPrimes x, 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun p hp ↦ ?_
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (mem_resonatorPrimes.mp hp).2.2.two_le
    field_simp [show (p : ℝ) ≠ 0 by linarith, show (p : ℝ) - 1 ≠ 0 by linarith]
    ring
  rw [hsplit]
  linarith

/-- Uniformly for $x \ge 3$ and $b \ge 1$, there exists an absolute constant $C > 0$ such that
$|\prod_{p \le x} \sum_{\nu=0}^{b-1} (1 - \nu/b) p^{-\nu} - e^\gamma \log x| \le
C (\frac{\log_2 x}{b} + \frac{1}{\log x}) e^\gamma \log x$. -/
theorem prod_prime_weighted_recip_asymp :
    ∃ C > 0, ∀ (x : ℝ) (b : ℕ), 3 ≤ x → 1 ≤ b →
      |(∏ p ∈ resonatorPrimes x,
            ∑ ν ∈ range b, (1 - (ν : ℝ) / (b : ℝ)) / (p : ℝ) ^ ν) -
          Real.exp Real.eulerMascheroniConstant * Real.log x| ≤
        C * (Real.log (Real.log x) / (b : ℝ) + 1 / Real.log x) *
          (Real.exp Real.eulerMascheroniConstant * Real.log x) := by
  obtain ⟨C₁, hC₁_pos, hMertens⟩ := EulerProduct.exists_abs_prod_prime_div_sub_one_div_log_sub_le
  have hlog3_gt1 : 1 < Real.log 3 := by
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1)
      (Real.exp_one_lt_d9.trans (by norm_num : (2.7182818286 : ℝ) < 3))
  have hloglog3_pos : 0 < Real.log (Real.log 3) := Real.log_pos hlog3_gt1
  set K₀ : ℝ := 1 + (max 0 EulerProduct.meisselMertensConstant + 16) / Real.log (Real.log 3)
  have hK₀_pos : 0 < K₀ := by positivity
  set C : ℝ := max K₀ C₁
  refine ⟨C, by positivity, fun x b hx hb ↦ ?_⟩
  have hx2 : 2 ≤ x := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hexp_pos : 0 < Real.exp Real.eulerMascheroniConstant := Real.exp_pos _
  set L : ℝ := Real.exp Real.eulerMascheroniConstant * Real.log x
  have hL_pos : 0 < L := mul_pos hexp_pos hlogx_pos
  set P₀ : ℝ := ∏ p ∈ resonatorPrimes x, ((p : ℝ) / ((p : ℝ) - 1))
  let u : ℕ → ℝ := fun p ↦ (1 - (p : ℝ) ^ (-(b : ℤ))) / ((b : ℝ) * ((p : ℝ) - 1))
  set Q : ℝ := ∏ p ∈ resonatorPrimes x, (1 - u p)
  have hP_eq : ∏ p ∈ resonatorPrimes x,
        ∑ ν ∈ range b, (1 - (ν : ℝ) / (b : ℝ)) / (p : ℝ) ^ ν =
      P₀ * Q := by
    rw [← prod_mul_distrib]
    exact prod_congr rfl fun p hp ↦
      sum_weighted_geom_eq (mem_resonatorPrimes.mp hp).2.2 hb
  have hu_bounds : ∀ p ∈ resonatorPrimes x, 0 ≤ u p ∧ u p ≤ 1 := by
    intro p hp
    have hp_prime := (mem_resonatorPrimes.mp hp).2.2
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
    have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by linarith
    have hp_inv_le : (p : ℝ) ^ (-(b : ℤ)) ≤ 1 := by
      rw [zpow_neg, zpow_natCast]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ hp_ge1)
    have hden_ge1 : 1 ≤ (b : ℝ) * ((p : ℝ) - 1) := by
      have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
      nlinarith
    refine ⟨div_nonneg (sub_nonneg.mpr hp_inv_le) (by linarith), ?_⟩
    have hnum_le : 1 - (p : ℝ) ^ (-(b : ℤ)) ≤ 1 := by
      have hp_inv_nn : 0 ≤ (p : ℝ) ^ (-(b : ℤ)) := by positivity
      linarith
    rw [div_le_one (by linarith)]
    linarith
  obtain ⟨hQ_lo, hQ_hi⟩ := prod_one_sub_bounds (resonatorPrimes x) u hu_bounds
  have hu_sum : ∑ p ∈ resonatorPrimes x, u p ≤ K₀ * (Real.log (Real.log x) / (b : ℝ)) := by
    have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
    have hterm : ∀ p ∈ resonatorPrimes x, u p ≤ (1 / (b : ℝ)) * (1 / ((p : ℝ) - 1)) := by
      intro p hp
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (mem_resonatorPrimes.mp hp).2.2.two_le
      have hnum : 1 - (p : ℝ) ^ (-(b : ℤ)) ≤ 1 := by
        have hnn : 0 ≤ (p : ℝ) ^ (-(b : ℤ)) := by positivity
        linarith
      calc u p = (1 - (p : ℝ) ^ (-(b : ℤ))) / ((b : ℝ) * ((p : ℝ) - 1)) := rfl
        _ ≤ 1 / ((b : ℝ) * ((p : ℝ) - 1)) :=
            div_le_div_of_nonneg_right hnum
              (by linarith [mul_pos hb_pos (by linarith : 0 < (p : ℝ) - 1)])
        _ = (1 / (b : ℝ)) * (1 / ((p : ℝ) - 1)) := by
            field_simp [hb_pos.ne', (by linarith : (p : ℝ) - 1 ≠ 0)]
    calc ∑ p ∈ resonatorPrimes x, u p
        ≤ ∑ p ∈ resonatorPrimes x, (1 / (b : ℝ)) * (1 / ((p : ℝ) - 1)) := sum_le_sum hterm
      _ = (1 / (b : ℝ)) * ∑ p ∈ resonatorPrimes x, (1 / ((p : ℝ) - 1)) := (mul_sum _ _ _).symm
      _ ≤ (1 / (b : ℝ)) *
            (Real.log (Real.log x) + max 0 EulerProduct.meisselMertensConstant + 16) := by
          gcongr
          linarith [sum_prime_one_div_sub_one_le hx,
            le_max_right 0 EulerProduct.meisselMertensConstant]
      _ ≤ (1 / (b : ℝ)) * (K₀ * Real.log (Real.log x)) := by
          gcongr
          have hloglog_le : Real.log (Real.log 3) ≤ Real.log (Real.log x) :=
            Real.log_le_log (Real.log_pos (by linarith [hlog3_gt1]))
              (Real.log_le_log (by norm_num) hx)
          have hfrac : max 0 EulerProduct.meisselMertensConstant + 16 ≤
              ((max 0 EulerProduct.meisselMertensConstant + 16) / Real.log (Real.log 3)) *
                Real.log (Real.log x) := by
            rw [div_mul_eq_mul_div, le_div_iff₀ hloglog3_pos]
            exact mul_le_mul_of_nonneg_left hloglog_le (by positivity)
          dsimp only [K₀]
          linarith
      _ = K₀ * (Real.log (Real.log x) / (b : ℝ)) := by ring
  have hQ_abs : |Q - 1| ≤ K₀ * (Real.log (Real.log x) / (b : ℝ)) := by
    rw [abs_le]
    constructor <;> linarith
  have hP₀_abs : |P₀ / L - 1| ≤ C₁ / Real.log x := by
    have hM := hMertens x hx2
    rw [← resonatorPrimes_def] at hM
    have h_eq : P₀ / L - 1 = (P₀ / Real.log x - Real.exp Real.eulerMascheroniConstant) /
        Real.exp Real.eulerMascheroniConstant := by
      dsimp only [L]
      field_simp [hexp_pos.ne', hlogx_pos.ne']
    rw [h_eq, abs_div, abs_of_pos hexp_pos]
    have hexp_ge1 : 1 ≤ Real.exp Real.eulerMascheroniConstant :=
      Real.one_le_exp (by linarith [Real.one_half_lt_eulerMascheroniConstant])
    calc |P₀ / Real.log x - Real.exp Real.eulerMascheroniConstant| /
            Real.exp Real.eulerMascheroniConstant
        ≤ (C₁ / Real.log x) / 1 := div_le_div₀ (by positivity) hM zero_lt_one hexp_ge1
      _ = C₁ / Real.log x := div_one _
  have hQ_nonneg : 0 ≤ Q := prod_nonneg fun p hp ↦ sub_nonneg.mpr (hu_bounds p hp).2
  have hP₀_Q : |P₀ * Q / L - 1| ≤
      K₀ * (Real.log (Real.log x) / (b : ℝ)) + C₁ / Real.log x := by
    have hsplit : P₀ * Q / L - 1 = (P₀ / L - 1) * Q + (Q - 1) := by ring
    rw [hsplit]
    calc |(P₀ / L - 1) * Q + (Q - 1)|
        ≤ |(P₀ / L - 1) * Q| + |Q - 1| := abs_add_le _ _
      _ = |P₀ / L - 1| * |Q| + |Q - 1| := by rw [abs_mul]
      _ ≤ (C₁ / Real.log x) * 1 + K₀ * (Real.log (Real.log x) / (b : ℝ)) := by
          gcongr
          rw [abs_of_nonneg hQ_nonneg]
          exact hQ_hi
      _ = K₀ * (Real.log (Real.log x) / (b : ℝ)) + C₁ / Real.log x := by ring
  rw [hP_eq]
  calc |P₀ * Q - L| = |(P₀ * Q / L - 1) * L| := by
        congr 1
        field_simp [hL_pos.ne']
    _ = |P₀ * Q / L - 1| * L := by rw [abs_mul, abs_of_pos hL_pos]
    _ ≤ (K₀ * (Real.log (Real.log x) / (b : ℝ)) + C₁ / Real.log x) * L :=
        mul_le_mul_of_nonneg_right hP₀_Q hL_pos.le
    _ ≤ C * (Real.log (Real.log x) / (b : ℝ) + 1 / Real.log x) * L := by
        have h1 : K₀ ≤ C := le_max_left _ _
        have h2 : C₁ ≤ C := le_max_right _ _
        have hnn1 : 0 ≤ Real.log (Real.log x) / (b : ℝ) := by
          have hloglogx_pos : 0 < Real.log (Real.log x) :=
            hloglog3_pos.trans_le (Real.log_le_log (by linarith) (Real.log_le_log (by norm_num) hx))
          positivity
        have hnn2 : 0 ≤ 1 / Real.log x := by positivity
        rw [mul_add C _, ← mul_one_div C₁ (Real.log x)]
        gcongr

end Lemma21

end Papers.arxiv_2203_16086
