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

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement

import PaperLib.NumberTheory.SmoothNumbers.DivisorTotient
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Finset.NatDivisors
import Mathlib.Data.Nat.Log
import Mathlib.FieldTheory.Finite.Basic

/-!
# Multiplicative Order Modulo $d$ and the Erdős–Turán Reciprocal Series

Develops the elementary theory of the multiplicative order $\mathrm{ord}_d(a)$ of an integer $a$
modulo $d \ge 1$ (for $\gcd(a, d) = 1$) on the canonical residue ring `ZMod d`, and proves the
Erdős–Turán (1935) theorem under standard Lean axioms that for every integer base $g \ge 2$ and
every real exponent $\alpha > 0$, the reciprocal series
$$\sum_{\substack{d \ge 1 \\ \gcd(d, g) = 1}} \frac{1}{d \, \mathrm{ord}_d(g)^\alpha}$$
converges, together with its specializations to $\alpha = 1/2$ (`Real.sqrt`) and to $g = 2$ over
odd moduli $d$, as well as uniform finite-sum bounds over arbitrary finite sets of moduli coprime
to $g$.

## Main declarations

* Multiplicative order modulo $d$: `mulOrderMod`, `mulOrderMod_def`,
  `mulOrderMod_one_left`, `mulOrderMod_one_right`, `mulOrderMod_pos`,
  `mulOrderMod_natCast_pos`, `isLeast_mulOrderMod`,
  `pow_mulOrderMod_modEq_one`, `modEq_one_iff_mulOrderMod_dvd`,
  `pow_modEq_pow_iff_modEq_mulOrderMod`.
* Erdős–Turán multiplicative-order reciprocal series: `sum_inv_le_of_mulOrderMod_le`,
  `summable_inv_mul_mulOrderMod_rpow`, `summable_inv_mul_sqrt_mulOrderMod`,
  `summable_odd_inv_mul_sqrt_mulOrderMod_two`,
  `exists_sum_inv_mul_sqrt_mulOrderMod_le`.

## Source correspondence

Supports `main.tex` (`arXiv:2201.12783v1`):
* Section 2 (lines 127–128, order of $a$ modulo $d$) and Section 3:
  `mulOrderMod`, `mulOrderMod_def`, `mulOrderMod_one_left`, `mulOrderMod_one_right`,
  `mulOrderMod_pos`, `mulOrderMod_natCast_pos`, `isLeast_mulOrderMod`,
  `pow_mulOrderMod_modEq_one`, `modEq_one_iff_mulOrderMod_dvd`,
  `pow_modEq_pow_iff_modEq_mulOrderMod`.
* Section 3 (, , lines 283–290):
  `sum_inv_le_of_mulOrderMod_le`, `summable_inv_mul_mulOrderMod_rpow`,
  `summable_inv_mul_sqrt_mulOrderMod`, `summable_odd_inv_mul_sqrt_mulOrderMod_two`,
  `exists_sum_inv_mul_sqrt_mulOrderMod_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2201_12783

open scoped Pointwise

/-! ### Multiplicative Order Modulo $d$ -/

/-- Multiplicative order of an integer $a$ modulo $d$, defined as `orderOf (a : ZMod d)`. -/
noncomputable def mulOrderMod (a : ℤ) (d : ℕ) : ℕ :=
  orderOf (a : ZMod d)

/-- Unfolding identity for `mulOrderMod`. -/
lemma mulOrderMod_def (a : ℤ) (d : ℕ) : mulOrderMod a d = orderOf (a : ZMod d) := by
  rfl

/-- The multiplicative order of $1$ modulo any $d \in \mathbb{N}$ is $1$. -/
@[simp]
lemma mulOrderMod_one_left (d : ℕ) : mulOrderMod 1 d = 1 := by
  simp [mulOrderMod]

/-- The multiplicative order of any integer $a$ modulo $1$ is $1$. -/
@[simp]
lemma mulOrderMod_one_right (a : ℤ) : mulOrderMod a 1 = 1 := by
  rw [mulOrderMod_def, Subsingleton.elim (a : ZMod 1) 1, orderOf_one]

/-- Bridge between integer modular congruence $a^k \equiv 1 \pmod d$ and equality in `ZMod d`. -/
private lemma pow_modEq_one_iff_zmod_pow_eq_one (a : ℤ) (d k : ℕ) :
    a ^ k ≡ 1 [ZMOD d] ↔ (a : ZMod d) ^ k = 1 := by
  rw [← ZMod.intCast_eq_intCast_iff, Int.cast_pow, Int.cast_one]

/-- Construct the unit in `(ZMod d)ˣ` lifting an integer $a$ coprime to $d$. -/
private noncomputable def unitOfCoprimeInt {a : ℤ} {d : ℕ}
    (hcop : IsCoprime a (d : ℤ)) : (ZMod d)ˣ :=
  let u : ZMod d := hcop.choose
  have hmul : u * (a : ZMod d) = 1 := by
    have hcast := congr_arg (Int.cast : ℤ → ZMod d) hcop.choose_spec.choose_spec
    simpa [u] using hcast
  ⟨(a : ZMod d), u, mul_comm u (a : ZMod d) ▸ hmul, hmul⟩

/-- For $d \ge 1$ and $\gcd(a, d) = 1$, the multiplicative order of $a$ modulo $d$ is strictly
positive. -/
lemma mulOrderMod_pos {a : ℤ} {d : ℕ} (hd : 1 ≤ d) (hcop : IsCoprime a (d : ℤ)) :
    0 < mulOrderMod a d := by
  let u := unitOfCoprimeInt hcop
  have hpow : (a : ZMod d) ^ d.totient = 1 := by
    have hval := congr_arg (Units.val : (ZMod d)ˣ → ZMod d) (ZMod.pow_totient u)
    rwa [Units.val_pow_eq_pow_val, Units.val_one] at hval
  rw [mulOrderMod_def, orderOf_pos_iff, isOfFinOrder_iff_pow_eq_one]
  exact ⟨d.totient, Nat.totient_pos.mpr hd, hpow⟩

/-- Natural-number specialization of `mulOrderMod_pos`: for $d \ge 1$ coprime to $g \in \mathbb{N}$,
the multiplicative order of $g$ modulo $d$ is strictly positive. -/
lemma mulOrderMod_natCast_pos {g d : ℕ} (hd : 1 ≤ d) (hcop : Nat.Coprime d g) :
    0 < mulOrderMod g d :=
  mulOrderMod_pos hd (Nat.isCoprime_iff_coprime.mpr hcop.symm)

/-- For $d \ge 1$ and $\gcd(a, d) = 1$, `mulOrderMod a d` is the least positive integer $\ell$
satisfying $a^\ell \equiv 1 \pmod d$. -/
lemma isLeast_mulOrderMod {a : ℤ} {d : ℕ} (hd : 1 ≤ d) (hcop : IsCoprime a (d : ℤ)) :
    IsLeast {ℓ : ℕ | 1 ≤ ℓ ∧ a ^ ℓ ≡ 1 [ZMOD d]} (mulOrderMod a d) := by
  refine ⟨⟨mulOrderMod_pos hd hcop, ?_⟩, ?_⟩
  · rw [pow_modEq_one_iff_zmod_pow_eq_one, mulOrderMod_def]
    exact pow_orderOf_eq_one (a : ZMod d)
  · rintro ℓ ⟨hℓ1, hℓ_mod⟩
    rw [pow_modEq_one_iff_zmod_pow_eq_one] at hℓ_mod
    exact Nat.le_of_dvd hℓ1 (mulOrderMod_def a d ▸ orderOf_dvd_of_pow_eq_one hℓ_mod)

/-- Raising an integer $a$ coprime to $d \ge 1$ to its multiplicative order modulo $d$ yields $1$
modulo $d$. -/
lemma pow_mulOrderMod_modEq_one {a : ℤ} {d : ℕ} (hd : 1 ≤ d) (hcop : IsCoprime a (d : ℤ)) :
    a ^ mulOrderMod a d ≡ 1 [ZMOD d] :=
  (isLeast_mulOrderMod hd hcop).1.2

/-- For $d \ge 1$ and $\gcd(a, d) = 1$, $a^k \equiv 1 \pmod d$ holds if and only if
`mulOrderMod a d` divides $k$. -/
lemma modEq_one_iff_mulOrderMod_dvd {a : ℤ} {d : ℕ} (hd : 1 ≤ d) (hcop : IsCoprime a (d : ℤ))
    (k : ℕ) :
    a ^ k ≡ 1 [ZMOD d] ↔ mulOrderMod a d ∣ k := by
  set ℓ := mulOrderMod a d
  constructor
  · intro hk
    have hdiv : a ^ (ℓ * (k / ℓ)) ≡ 1 [ZMOD d] := by
      rw [pow_mul]
      simpa using (pow_mulOrderMod_modEq_one hd hcop).pow (k / ℓ)
    have hprod : a ^ (ℓ * (k / ℓ)) * a ^ (k % ℓ) ≡ 1 * a ^ (k % ℓ) [ZMOD d] :=
      hdiv.mul_right (a ^ (k % ℓ))
    rw [← pow_add, Nat.div_add_mod, one_mul] at hprod
    have hrem : a ^ (k % ℓ) ≡ 1 [ZMOD d] := hprod.symm.trans hk
    rcases eq_or_ne (k % ℓ) 0 with hmod | hmod
    · exact Nat.dvd_of_mod_eq_zero hmod
    · have hle := (isLeast_mulOrderMod hd hcop).2 ⟨Nat.pos_of_ne_zero hmod, hrem⟩
      exact absurd hle (not_le_of_gt (Nat.mod_lt k (mulOrderMod_pos hd hcop)))
  · rintro ⟨q, rfl⟩
    rw [pow_mul]
    simpa using (pow_mulOrderMod_modEq_one hd hcop).pow q

/-- For $d \ge 1$ and $\gcd(a, d) = 1$, two powers $a^m$ and $a^n$ are congruent modulo $d$ if and
only if their exponents $m$ and $n$ are congruent modulo `mulOrderMod a d`. -/
lemma pow_modEq_pow_iff_modEq_mulOrderMod {a : ℤ} {d : ℕ} (hd : 1 ≤ d)
    (hcop : IsCoprime a (d : ℤ)) {m n : ℕ} :
    a ^ m ≡ a ^ n [ZMOD d] ↔ m ≡ n [MOD mulOrderMod a d] := by
  let u := unitOfCoprimeInt hcop
  have aux : ∀ {k l : ℕ}, k ≤ l → (a ^ k ≡ a ^ l [ZMOD d] ↔ k ≡ l [MOD mulOrderMod a d]) := by
    intro k l hkl
    rw [Nat.modEq_iff_dvd' hkl, ← modEq_one_iff_mulOrderMod_dvd hd hcop (l - k),
      pow_modEq_one_iff_zmod_pow_eq_one, ← ZMod.intCast_eq_intCast_iff, Int.cast_pow, Int.cast_pow]
    have h1 : ((a : ZMod d) ^ k = (a : ZMod d) ^ l) ↔ u ^ k = u ^ k * u ^ (l - k) := by
      rw [← pow_add, Nat.add_sub_of_le hkl, Units.ext_iff, Units.val_pow_eq_pow_val,
        Units.val_pow_eq_pow_val]
      rfl
    have h2 : ((a : ZMod d) ^ (l - k) = 1) ↔ u ^ (l - k) = 1 := by
      rw [Units.ext_iff, Units.val_pow_eq_pow_val, Units.val_one]
      rfl
    rw [h1, h2]
    exact ⟨fun h ↦ mul_left_cancel (by rw [mul_one]; exact h.symm), fun h ↦ by rw [h, mul_one]⟩
  rcases le_total m n with hmn | hnm
  · exact aux hmn
  · exact ⟨fun h ↦ ((aux hnm).mp h.symm).symm, fun h ↦ ((aux hnm).mpr h.symm).symm⟩

/-! ### Erdős–Turán Multiplicative-Order Reciprocal Series -/

/-- Auxiliary product $M(g, K) := \prod_{k=1}^K (g^k - 1)$ capturing all moduli of multiplicative
order at most $K$ in base $g$. -/
private def lowOrderProd (g K : ℕ) : ℕ :=
  ∏ k ∈ Finset.Icc 1 K, (g ^ k - 1)

private lemma lowOrderProd_pos {g : ℕ} (hg : 2 ≤ g) (K : ℕ) :
    1 ≤ lowOrderProd g K := by
  rw [lowOrderProd]
  refine Finset.one_le_prod fun k hk ↦ ?_
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  have hgk : 2 ≤ g ^ k := le_trans hg (Nat.le_self_pow (by omega) g)
  omega

private lemma lowOrderProd_le {g : ℕ} (hg : 2 ≤ g) (K : ℕ) :
    lowOrderProd g K ≤ g ^ (K ^ 2) := by
  rw [lowOrderProd]
  calc
    ∏ k ∈ Finset.Icc 1 K, (g ^ k - 1)
      ≤ ∏ k ∈ Finset.Icc 1 K, g ^ k := Finset.prod_le_prod fun k _ ↦ Nat.sub_le (g ^ k) 1
    _ = g ^ (∑ k ∈ Finset.Icc 1 K, k) := Finset.prod_pow_eq_pow_sum (Finset.Icc 1 K) (fun k ↦ k) g
    _ ≤ g ^ (K ^ 2) := by
        refine Nat.pow_le_pow_right (by omega) ?_
        calc
          ∑ k ∈ Finset.Icc 1 K, k
            ≤ ∑ _k ∈ Finset.Icc 1 K, K := Finset.sum_le_sum fun k hk ↦ (Finset.mem_Icc.mp hk).2
          _ = K ^ 2 := by rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, smul_eq_mul, sq]

private lemma mem_divisors_lowOrderProd {g K d : ℕ} (hg : 2 ≤ g) (hd : 1 ≤ d)
    (hcop : Nat.Coprime d g) (hord : mulOrderMod g d ≤ K) :
    d ∈ (lowOrderProd g K).divisors := by
  set ℓ := mulOrderMod g d
  have hℓ_pos : 1 ≤ ℓ := mulOrderMod_natCast_pos hd hcop
  have hℓ_mem : ℓ ∈ Finset.Icc 1 K := Finset.mem_Icc.mpr ⟨hℓ_pos, hord⟩
  have hmod : (g : ℤ) ^ ℓ ≡ 1 [ZMOD d] :=
    pow_mulOrderMod_modEq_one hd (Nat.isCoprime_iff_coprime.mpr hcop.symm)
  have hgℓ : 1 ≤ g ^ ℓ := Nat.one_le_pow ℓ g (by omega)
  have hdvd_sub : d ∣ g ^ ℓ - 1 := by
    rw [← Int.ofNat_dvd, Int.ofNat_sub hgℓ, Nat.cast_pow, Nat.cast_one]
    exact hmod.symm.dvd
  exact Nat.mem_divisors.mpr
    ⟨hdvd_sub.trans (Finset.dvd_prod_of_mem _ hℓ_mem), by have := lowOrderProd_pos hg K; omega⟩

/-- Submultiplicativity of divisor-set reciprocal sums under pointwise multiplication of `Finset ℕ`
sets. -/
private lemma sum_mul_finset_inv_le (A B : Finset ℕ) :
    (∑ d ∈ A * B, (d : ℝ)⁻¹) ≤ (∑ a ∈ A, (a : ℝ)⁻¹) * (∑ b ∈ B, (b : ℝ)⁻¹) := by
  rw [Finset.mul_def]
  refine (Finset.sum_image_le_of_nonneg fun _ _ ↦ by positivity).trans_eq ?_
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  push_cast
  rw [mul_inv]

/-- For every integer $M \ge 1$, the sum of reciprocals of positive divisors of $M$ is bounded by
the Euler product $\prod_{p \mid M} (1 - p^{-1})^{-1}$. -/
private lemma sum_divisors_inv_le_prod_primeFactors {M : ℕ} (hM : 1 ≤ M) :
    (∑ d ∈ M.divisors, (d : ℝ)⁻¹) ≤ ∏ p ∈ M.primeFactors, (1 - (p : ℝ)⁻¹)⁻¹ := by
  have hM0 : M ≠ 0 := by omega
  have hdiv_eq : M.divisors = ∏ p ∈ M.primeFactors, (p ^ M.factorization p).divisors :=
    (congr_arg Nat.divisors (Nat.prod_primeFactors_pow_factorization hM0)).trans
      (Finset.nat_divisors_prod M.primeFactors (fun p ↦ p ^ M.factorization p))
  have hprod_le : ∀ (s : Finset ℕ),
      (∑ d ∈ ∏ p ∈ s, (p ^ M.factorization p).divisors, (d : ℝ)⁻¹) ≤
        ∏ p ∈ s, ∑ d ∈ (p ^ M.factorization p).divisors, (d : ℝ)⁻¹ := by
    intro s
    induction s using Finset.cons_induction with
    | empty => rw [Finset.prod_empty, Finset.prod_empty, ← Nat.divisorsHom.map_one]; simp
    | cons p s hp ih =>
      rw [Finset.prod_cons, Finset.prod_cons]
      exact (sum_mul_finset_inv_le _ _).trans
        (mul_le_mul_of_nonneg_left ih (Finset.sum_nonneg fun _ _ ↦ by positivity))
  rw [hdiv_eq]
  refine (hprod_le M.primeFactors).trans (Finset.prod_le_prod₀
    (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) fun p hp ↦ ?_)
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  rw [Nat.sum_divisors_prime_pow hp_prime]
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp_prime.two_le
  have hsub_pos : 0 < 1 - (p : ℝ)⁻¹ := by
    have : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    linarith
  have hcast : (∑ j ∈ Finset.range (M.factorization p + 1), ((p ^ j : ℕ) : ℝ)⁻¹) =
      ∑ j ∈ Finset.range (M.factorization p + 1), ((p : ℝ)⁻¹) ^ j := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Nat.cast_pow, inv_pow]
  rw [hcast]
  have hgeom := geom_sum_mul_neg ((p : ℝ)⁻¹) (M.factorization p + 1)
  have hpow_nn : 0 ≤ ((p : ℝ)⁻¹) ^ (M.factorization p + 1) := by positivity
  have hmul_le : (∑ j ∈ Finset.range (M.factorization p + 1), ((p : ℝ)⁻¹) ^ j) *
      (1 - (p : ℝ)⁻¹) ≤ 1 := by linarith
  calc
    ∑ j ∈ Finset.range (M.factorization p + 1), ((p : ℝ)⁻¹) ^ j
      = ((∑ j ∈ Finset.range (M.factorization p + 1), ((p : ℝ)⁻¹) ^ j) *
          (1 - (p : ℝ)⁻¹)) * (1 - (p : ℝ)⁻¹)⁻¹ := by
        rw [mul_assoc, mul_inv_cancel₀ hsub_pos.ne', mul_one]
    _ ≤ 1 * (1 - (p : ℝ)⁻¹)⁻¹ :=
        mul_le_mul_of_nonneg_right hmul_le (inv_nonneg.mpr hsub_pos.le)
    _ = (1 - (p : ℝ)⁻¹)⁻¹ := one_mul _

private lemma inv_one_sub_inv_nonneg {p : ℕ} (hp : 2 ≤ p) :
    0 ≤ (1 - (p : ℝ)⁻¹)⁻¹ := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  exact inv_nonneg.mpr (by linarith)

/-- Elementary exponential upper bound $(1 - p^{-1})^{-1} \le \exp(2 p^{-1})$ for all $p \ge 2$. -/
private lemma inv_one_sub_inv_le_exp {p : ℕ} (hp : 2 ≤ p) :
    (1 - (p : ℝ)⁻¹)⁻¹ ≤ Real.exp (2 * (p : ℝ)⁻¹) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hp_pos : (0 : ℝ) < p := by linarith
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have heq : (1 - (p : ℝ)⁻¹)⁻¹ = (p : ℝ) / ((p : ℝ) - 1) := by
    field_simp [hp_pos.ne', hp1_pos.ne']
  have hlin : (p : ℝ) / ((p : ℝ) - 1) ≤ 2 * (p : ℝ)⁻¹ + 1 := by
    rw [div_le_iff₀ hp1_pos]
    field_simp [hp_pos.ne']
    nlinarith
  exact (heq ▸ hlin).trans (Real.add_one_le_exp (2 * (p : ℝ)⁻¹))

/-- Small-prime Euler product bound up to $K^2$ for $K \ge 2$. -/
private lemma prod_primeFactors_small_le {M K : ℕ} (hK : 2 ≤ K) :
    (∏ p ∈ M.primeFactors.filter (· ≤ K ^ 2), (1 - (p : ℝ)⁻¹)⁻¹) ≤
      4 * Real.exp 12 * Real.log (K : ℝ) ^ 2 := by
  have hK2 : 4 ≤ K ^ 2 := by nlinarith
  have hsub : M.primeFactors.filter (· ≤ K ^ 2) ⊆ Nat.primesLE (K ^ 2) := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpf, hle⟩
    exact Nat.mem_primesLE.mpr ⟨hle, Nat.prime_of_mem_primeFactors hpf⟩
  have hprod_exp : (∏ p ∈ M.primeFactors.filter (· ≤ K ^ 2), (1 - (p : ℝ)⁻¹)⁻¹) ≤
      Real.exp (2 * ∑ p ∈ Nat.primesLE (K ^ 2), (p : ℝ)⁻¹) := by
    calc
      (∏ p ∈ M.primeFactors.filter (· ≤ K ^ 2), (1 - (p : ℝ)⁻¹)⁻¹)
        ≤ ∏ p ∈ M.primeFactors.filter (· ≤ K ^ 2), Real.exp (2 * (p : ℝ)⁻¹) :=
          Finset.prod_le_prod₀
            (fun _ hp ↦ inv_one_sub_inv_nonneg
              (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).two_le)
            (fun _ hp ↦ inv_one_sub_inv_le_exp
              (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).two_le)
      _ = Real.exp (2 * ∑ p ∈ M.primeFactors.filter (· ≤ K ^ 2), (p : ℝ)⁻¹) := by
          rw [← Real.exp_sum, Finset.mul_sum]
      _ ≤ Real.exp (2 * ∑ p ∈ Nat.primesLE (K ^ 2), (p : ℝ)⁻¹) := by gcongr
  have hmertens := Nat.sum_primesLE_inv_le (by omega : 2 ≤ K ^ 2)
  have hlogK2_pos : 0 < Real.log ((K ^ 2 : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < K ^ 2))
  calc
    (∏ p ∈ M.primeFactors.filter (· ≤ K ^ 2), (1 - (p : ℝ)⁻¹)⁻¹)
      ≤ Real.exp (2 * (Real.log (Real.log ((K ^ 2 : ℕ) : ℝ)) + 6)) :=
        hprod_exp.trans (Real.exp_le_exp.mpr (by linarith))
    _ = Real.exp 12 * Real.log ((K ^ 2 : ℕ) : ℝ) ^ 2 := by
        have hexp : 2 * (Real.log (Real.log ((K ^ 2 : ℕ) : ℝ)) + 6) =
            12 + Real.log (Real.log ((K ^ 2 : ℕ) : ℝ) ^ 2) := by
          rw [Real.log_pow]
          norm_num
          ring
        rw [hexp, Real.exp_add, Real.exp_log (sq_pos_of_pos hlogK2_pos)]
    _ = 4 * Real.exp 12 * Real.log (K : ℝ) ^ 2 := by
        rw [Nat.cast_pow, Real.log_pow]
        norm_num
        ring

/-- Large-prime Euler product bound above $K^2$ for $1 \le M \le g^{K^2}$ with $g, K \ge 2$. -/
private lemma prod_primeFactors_large_le {g K M : ℕ} (hg : 2 ≤ g) (hK : 2 ≤ K) (hM1 : 1 ≤ M)
    (hMg : M ≤ g ^ (K ^ 2)) :
    (∏ p ∈ M.primeFactors.filter (¬ · ≤ K ^ 2), (1 - (p : ℝ)⁻¹)⁻¹) ≤ (g : ℝ) ^ 2 := by
  set L := M.primeFactors.filter (¬ · ≤ K ^ 2)
  have hK2 : 4 ≤ K ^ 2 := by nlinarith
  have hK2_pos : (0 : ℝ) < ((K ^ 2 : ℕ) : ℝ) := by positivity
  have hg_pos : (0 : ℝ) < g := by positivity
  have hdvd : (∏ p ∈ L, p) ∣ M :=
    (Finset.prod_dvd_prod_of_subset L M.primeFactors id (Finset.filter_subset _ _)).trans
      (Nat.prod_primeFactors_dvd M)
  have hpow_le : (K ^ 2) ^ L.card ≤ g ^ (K ^ 2) := by
    calc
      (K ^ 2) ^ L.card = ∏ _p ∈ L, K ^ 2 := (Finset.prod_const (K ^ 2)).symm
      _ ≤ ∏ p ∈ L, p := Finset.prod_le_prod fun p hp ↦ by
          have := (Finset.mem_filter.mp hp).2; omega
      _ ≤ M := Nat.le_of_dvd hM1 hdvd
      _ ≤ g ^ (K ^ 2) := hMg
  have hlogK2_ge_one : 1 ≤ Real.log ((K ^ 2 : ℕ) : ℝ) := by
    have hlog2 : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have h4 : (4 : ℝ) ≤ ((K ^ 2 : ℕ) : ℝ) := by exact_mod_cast hK2
    have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      have : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
      rw [this, Real.log_pow]; norm_num
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 4) h4
    linarith
  have hcard_le : (L.card : ℝ) ≤ ((K ^ 2 : ℕ) : ℝ) * Real.log (g : ℝ) := by
    have hpow_real : (((K ^ 2 : ℕ) : ℝ) ^ L.card) ≤ (g : ℝ) ^ (K ^ 2) := by
      exact_mod_cast hpow_le
    have hlog := Real.log_le_log (pow_pos hK2_pos L.card) hpow_real
    rw [Real.log_pow, Real.log_pow] at hlog
    nlinarith [(Nat.cast_nonneg L.card : (0 : ℝ) ≤ L.card)]
  calc
    (∏ p ∈ L, (1 - (p : ℝ)⁻¹)⁻¹)
      ≤ ∏ _p ∈ L, Real.exp (2 * ((K ^ 2 : ℕ) : ℝ)⁻¹) := by
        refine Finset.prod_le_prod₀
          (fun _ hp ↦ inv_one_sub_inv_nonneg
            (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).two_le) fun p hp ↦ ?_
        have hp_gt : K ^ 2 < p := not_le.mp (Finset.mem_filter.mp hp).2
        refine (inv_one_sub_inv_le_exp (by omega)).trans (Real.exp_le_exp.mpr ?_)
        gcongr
    _ = Real.exp ((L.card : ℝ) * (2 * ((K ^ 2 : ℕ) : ℝ)⁻¹)) := by
        rw [← Real.exp_sum, Finset.sum_const, nsmul_eq_mul]
    _ ≤ Real.exp ((((K ^ 2 : ℕ) : ℝ) * Real.log (g : ℝ)) * (2 * ((K ^ 2 : ℕ) : ℝ)⁻¹)) := by
        gcongr
    _ = (g : ℝ) ^ 2 := by
        have hcancel : (((K ^ 2 : ℕ) : ℝ) * Real.log (g : ℝ)) * (2 * ((K ^ 2 : ℕ) : ℝ)⁻¹) =
            Real.log ((g : ℝ) ^ 2) := by
          rw [Real.log_pow]
          norm_num
          field_simp [hK2_pos.ne']
        rw [hcancel, Real.exp_log (sq_pos_of_pos hg_pos)]

/-- Quantitative Erdős–Turán upper bound on the reciprocal sum over any finite set of positive
moduli coprime to $g \ge 2$ whose multiplicative order modulo $d$ is at most $K \ge 2$. -/
theorem sum_inv_le_of_mulOrderMod_le {g K : ℕ} (hg : 2 ≤ g) (hK : 2 ≤ K) (S : Finset ℕ)
    (hS : ∀ d ∈ S, 1 ≤ d ∧ Nat.Coprime d g ∧ mulOrderMod g d ≤ K) :
    (∑ d ∈ S, (d : ℝ)⁻¹) ≤ 4 * Real.exp 12 * (g : ℝ) ^ 2 * Real.log (K : ℝ) ^ 2 := by
  have hsub : S ⊆ (lowOrderProd g K).divisors := fun d hd ↦
    let ⟨hd1, hcop, hord⟩ := hS d hd
    mem_divisors_lowOrderProd hg hd1 hcop hord
  have hM1 : 1 ≤ lowOrderProd g K := lowOrderProd_pos hg K
  have hMg : lowOrderProd g K ≤ g ^ (K ^ 2) := lowOrderProd_le hg K
  have hsplit := Finset.prod_filter_mul_prod_filter_not (lowOrderProd g K).primeFactors
    (· ≤ K ^ 2) (fun p ↦ (1 - (p : ℝ)⁻¹)⁻¹)
  calc
    (∑ d ∈ S, (d : ℝ)⁻¹)
      ≤ ∑ d ∈ (lowOrderProd g K).divisors, (d : ℝ)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
    _ ≤ ∏ p ∈ (lowOrderProd g K).primeFactors, (1 - (p : ℝ)⁻¹)⁻¹ :=
        sum_divisors_inv_le_prod_primeFactors hM1
    _ = (∏ p ∈ (lowOrderProd g K).primeFactors.filter (· ≤ K ^ 2), (1 - (p : ℝ)⁻¹)⁻¹) *
          (∏ p ∈ (lowOrderProd g K).primeFactors.filter (¬ · ≤ K ^ 2), (1 - (p : ℝ)⁻¹)⁻¹) :=
        hsplit.symm
    _ ≤ (4 * Real.exp 12 * Real.log (K : ℝ) ^ 2) * (g : ℝ) ^ 2 :=
        mul_le_mul (prod_primeFactors_small_le hK)
          (prod_primeFactors_large_le hg hK hM1 hMg)
          (Finset.prod_nonneg fun _ hp ↦ inv_one_sub_inv_nonneg
            (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).two_le)
          (by positivity)
    _ = 4 * Real.exp 12 * (g : ℝ) ^ 2 * Real.log (K : ℝ) ^ 2 := by ring

/-- Erdős–Turán convergence theorem for multiplicative orders: for every integer base $g \ge 2$ and
every real exponent $\alpha > 0$, the series
$\sum_{\gcd(d, g) = 1} (d \, \mathrm{ord}_d(g)^\alpha)^{-1}$ is summable. -/
theorem summable_inv_mul_mulOrderMod_rpow {g : ℕ} (hg : 2 ≤ g) {α : ℝ} (hα : 0 < α) :
    Summable (fun d : ℕ ↦
      if 1 ≤ d ∧ Nat.Coprime d g then ((d : ℝ) * (mulOrderMod g d : ℝ) ^ α)⁻¹ else 0) := by
  set r : ℝ := ((2 : ℝ) ^ α)⁻¹
  have hr_pos : 0 < r := by positivity
  have hr_lt : r < 1 := inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) hα)
  have hr_norm : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg hr_pos.le]
  set C : ℝ := 4 * Real.exp 12 * (g : ℝ) ^ 2
  have hC_nn : 0 ≤ C := by positivity
  set B : ℕ → ℝ := fun j ↦ C * ((2 * (j : ℝ) ^ 2 + 2) * r ^ j)
  have hB_nn : ∀ j : ℕ, 0 ≤ B j := fun j ↦ by dsimp [B]; positivity
  have hB_sum : Summable B := by
    have h1 : Summable (fun j : ℕ ↦ 2 * ((j : ℝ) ^ 2 * r ^ j) + 2 * r ^ j) :=
      ((summable_pow_mul_geometric_of_norm_lt_one 2 hr_norm).mul_left 2).add
        ((summable_geometric_of_lt_one hr_pos.le hr_lt).mul_left 2)
    refine (h1.mul_left C).congr fun j ↦ ?_
    dsimp [B]; ring
  refine summable_of_sum_le (c := ∑' j : ℕ, B j) (fun d ↦ by split_ifs <;> positivity) fun u ↦ ?_
  set P : ℕ → Prop := fun d ↦ 1 ≤ d ∧ Nat.Coprime d g
  set u' := u.filter P
  have hfilter : (∑ d ∈ u,
      if 1 ≤ d ∧ Nat.Coprime d g then ((d : ℝ) * (mulOrderMod g d : ℝ) ^ α)⁻¹ else 0) =
      ∑ d ∈ u', ((d : ℝ) * (mulOrderMod g d : ℝ) ^ α)⁻¹ := by
    rw [← Finset.sum_filter]
  rw [hfilter]
  set sh : ℕ → ℕ := fun d ↦ Nat.log 2 (mulOrderMod g d)
  rw [← Finset.sum_fiberwise_of_maps_to (g := sh) (t := u'.image sh)
    (fun d hd ↦ Finset.mem_image_of_mem sh hd)]
  refine (Finset.sum_le_sum fun j _ ↦ ?_).trans (hB_sum.sum_le_tsum (u'.image sh) fun j _ ↦ hB_nn j)
  set uj := u'.filter (fun d ↦ sh d = j)
  have huj_spec : ∀ d ∈ uj, 1 ≤ d ∧ Nat.Coprime d g ∧ mulOrderMod g d ≤ 2 ^ (j + 1) := by
    intro d hd
    rcases Finset.mem_filter.mp hd with ⟨hdu', hlog⟩
    rcases (Finset.mem_filter.mp hdu').2 with ⟨hd1, hcop⟩
    refine ⟨hd1, hcop, ?_⟩
    have hlt := Nat.lt_pow_succ_log_self Nat.one_lt_two (mulOrderMod g d)
    rw [show Nat.log 2 (mulOrderMod g d) = j from hlog] at hlt
    exact hlt.le
  have hterm : ∀ d ∈ uj, ((d : ℝ) * (mulOrderMod g d : ℝ) ^ α)⁻¹ ≤ r ^ j * (d : ℝ)⁻¹ := by
    intro d hd
    rcases Finset.mem_filter.mp hd with ⟨hdu', hlog⟩
    rcases (Finset.mem_filter.mp hdu').2 with ⟨hd1, hcop⟩
    have hpos : 0 < mulOrderMod g d := mulOrderMod_natCast_pos hd1 hcop
    have hge : 2 ^ j ≤ mulOrderMod g d := by
      rw [← hlog]
      exact Nat.pow_log_le_self 2 hpos.ne'
    have hrpow : ((2 : ℝ) ^ α) ^ j ≤ (mulOrderMod g d : ℝ) ^ α := by
      have hpow_eq : ((2 : ℝ) ^ α) ^ j = (((2 ^ j : ℕ) : ℝ)) ^ α := by
        rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le,
          mul_comm, Real.rpow_mul two_pos.le, Real.rpow_natCast]
      rw [hpow_eq]
      exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hge) hα.le
    rw [mul_inv, mul_comm (r ^ j)]
    gcongr
    dsimp only [r]
    rw [inv_pow]
    exact inv_anti₀ (by positivity) hrpow
  have hK2 : 2 ≤ 2 ^ (j + 1) := by
    simpa using Nat.pow_le_pow_right two_pos (Nat.succ_pos j)
  have hlog_sq : Real.log ((2 ^ (j + 1) : ℕ) : ℝ) ^ 2 ≤ 2 * (j : ℝ) ^ 2 + 2 := by
    have hlog2_le : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos two_pos]
    have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hlog_le : Real.log ((2 ^ (j + 1) : ℕ) : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
      nlinarith [(Nat.cast_nonneg (j + 1) : (0 : ℝ) ≤ ((j + 1 : ℕ) : ℝ))]
    have hlog_nn : 0 ≤ Real.log ((2 ^ (j + 1) : ℕ) : ℝ) :=
      Real.log_natCast_nonneg (2 ^ (j + 1))
    have hsq1 : Real.log ((2 ^ (j + 1) : ℕ) : ℝ) ^ 2 ≤ ((j + 1 : ℕ) : ℝ) ^ 2 :=
      pow_le_pow_left₀ hlog_nn hlog_le 2
    have hsq2 : ((j + 1 : ℕ) : ℝ) ^ 2 ≤ 2 * (j : ℝ) ^ 2 + 2 := by
      push_cast
      nlinarith [sq_nonneg ((j : ℝ) - 1)]
    exact hsq1.trans hsq2
  calc
    ∑ d ∈ uj, ((d : ℝ) * (mulOrderMod g d : ℝ) ^ α)⁻¹
      ≤ ∑ d ∈ uj, r ^ j * (d : ℝ)⁻¹ := Finset.sum_le_sum hterm
    _ = r ^ j * ∑ d ∈ uj, (d : ℝ)⁻¹ := (Finset.mul_sum uj (fun d ↦ (d : ℝ)⁻¹) (r ^ j)).symm
    _ ≤ r ^ j * (C * Real.log ((2 ^ (j + 1) : ℕ) : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left (sum_inv_le_of_mulOrderMod_le hg hK2 uj huj_spec) (by positivity)
    _ ≤ r ^ j * (C * (2 * (j : ℝ) ^ 2 + 2)) := by gcongr
    _ = B j := by dsimp [B]; ring

/-- Specialization of `summable_inv_mul_mulOrderMod_rpow` to $\alpha = 1/2$: for every integer base
$g \ge 2$, $\sum_{\gcd(d, g) = 1} (d \sqrt{\mathrm{ord}_d(g)})^{-1}$ is summable. -/
theorem summable_inv_mul_sqrt_mulOrderMod {g : ℕ} (hg : 2 ≤ g) :
    Summable (fun d : ℕ ↦
      if 1 ≤ d ∧ Nat.Coprime d g then ((d : ℝ) * Real.sqrt (mulOrderMod g d))⁻¹ else 0) := by
  refine (summable_inv_mul_mulOrderMod_rpow hg (α := 1 / 2) (by norm_num)).congr fun d ↦ ?_
  rw [Real.sqrt_eq_rpow]

/-- Convergence of the odd-modulus multiplicative-order reciprocal series in base $2$:
$\sum_{2 \nmid d} (d \sqrt{\mathrm{ord}_d(2)})^{-1} < \infty$. -/
theorem summable_odd_inv_mul_sqrt_mulOrderMod_two :
    Summable (fun d : ℕ ↦
      if ¬ 2 ∣ d then ((d : ℝ) * Real.sqrt (mulOrderMod 2 d))⁻¹ else 0) := by
  refine (summable_inv_mul_sqrt_mulOrderMod (le_refl 2)).congr fun d ↦ ?_
  have hiff : (1 ≤ d ∧ Nat.Coprime d 2) ↔ ¬ 2 ∣ d := by
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨Nat.pos_of_ne_zero fun hd0 ↦ h (hd0 ▸ dvd_zero 2), h⟩⟩
  simp only [hiff, Nat.cast_ofNat]

/-- Uniform upper bound on finite partial sums of $(d \sqrt{\mathrm{ord}_d(g)})^{-1}$ over arbitrary
finite sets of positive integers coprime to $g \ge 2$. -/
theorem exists_sum_inv_mul_sqrt_mulOrderMod_le {g : ℕ} (hg : 2 ≤ g) :
    ∃ C > 0, ∀ (S : Finset ℕ), (∀ d ∈ S, 1 ≤ d ∧ Nat.Coprime d g) →
      (∑ d ∈ S, ((d : ℝ) * Real.sqrt (mulOrderMod g d))⁻¹) ≤ C := by
  set f : ℕ → ℝ := fun d ↦
    if 1 ≤ d ∧ Nat.Coprime d g then ((d : ℝ) * Real.sqrt (mulOrderMod g d))⁻¹ else 0
  have hf : Summable f := summable_inv_mul_sqrt_mulOrderMod hg
  have hf_nn : ∀ d : ℕ, 0 ≤ f d := fun d ↦ by dsimp [f]; split_ifs <;> positivity
  have hf1 : f 1 = 1 := by simp [f]
  have hC_pos : 0 < ∑' d : ℕ, f d := by
    have hle := hf.le_tsum 1 fun d _ ↦ hf_nn d
    linarith
  refine ⟨∑' d : ℕ, f d, hC_pos, fun S hS ↦ ?_⟩
  have hsum_eq : (∑ d ∈ S, ((d : ℝ) * Real.sqrt (mulOrderMod g d))⁻¹) = ∑ d ∈ S, f d :=
    Finset.sum_congr rfl fun d hd ↦ by simp [f, hS d hd]
  rw [hsum_eq]
  exact hf.sum_le_tsum S fun d _ ↦ hf_nn d

end Papers.arxiv_2201_12783
