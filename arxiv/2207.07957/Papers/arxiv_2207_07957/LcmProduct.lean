module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Abdelmalek Bedhouche and Bakir Farhi,
"On some products taken over the prime numbers", arXiv:2207.07957 (v1),
https://arxiv.org/abs/2207.07957v1. Original paper copyright (c) 2022 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.NumberTheory.Chebyshev
public import Papers.arxiv_2207_07957.Defs

import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Least Common Multiple Representations of Prime-Floor Products

This file establishes the least common multiple representations of prime-floor products
$\pi_f(x) = \prod_{p\text{ prime}} p^{\lfloor x / f(p) \rfloor}$ and develops their arithmetic
specializations, including the arithmetic triangle $q_{n, k}$, its eventually constant diagonals
$d_{n, k} = q_{n + k, k}$, and the finite-tuple representation of $\sigma_n$.

## Main declarations

* `Papers.arxiv_2207_07957.multiplicity_le_div_of_dvd_mono`: prime-valuation upper bound
  $\vartheta_p(a) \le f(a) / f(p)$ when $n \mapsto f(n) / \log n$ is nondecreasing with respect to
  divisibility on $\{n \in \mathbb{N} : n \ge 2\}$.
* `Papers.arxiv_2207_07957.isGreatest_multiplicity_boundedFactorProducts`,
  `Papers.arxiv_2207_07957.supernaturalPiProd_eq_iSup_ofNat`: unconditional attainment of the
  maximum $p$-adic valuation $\lfloor x / f(p) \rfloor$ on `boundedFactorProducts f x` and
  unconditional supernatural least common multiple identity for `supernaturalPiProd f x`.
* `Papers.arxiv_2207_07957.finite_boundedFactorProducts_iff`,
  `Papers.arxiv_2207_07957.isNatural_supernaturalPiProd_iff`,
  `Papers.arxiv_2207_07957.piProd_eq_sLcm`: sharp characterization of finiteness of
  `boundedFactorProducts f x` and naturality of `supernaturalPiProd f x` via
  `{p : ℕ | p.Prime ∧ f p ≤ x}.Finite`, together with the resulting natural-number identity
  $\pi_f(x) = \mathrm{sLcm}(\mathrm{boundedFactorProducts}\,f\,x)$.
* `Papers.arxiv_2207_07957.boundedPrimeCounterexample`,
  `Papers.arxiv_2207_07957.not_isNatural_supernaturalPiProd_boundedPrimeCounterexample`,
  `Papers.arxiv_2207_07957.infinite_boundedFactorProducts_boundedPrimeCounterexample`,
  `Papers.arxiv_2207_07957.not_exists_pos_common_multiple_boundedPrimeCounterexample`: explicit
  function satisfying all positivity and divisibility-monotonicity assumptions yet admitting
  infinitely many contributing primes at $x = 1$.
* `Papers.arxiv_2207_07957.piProd_eq_sLcm_of_div_log_mono`,
  `Papers.arxiv_2207_07957.piProd_eq_sLcm_of_div_log_mono_three`,
  `Papers.arxiv_2207_07957.piProd_eq_sLcm_of_div_self_mono`: unconditional natural-number least
  common multiple identities when $f(n) / \log n$ (on $n \ge 2$, or on $n \ge 3$ with
  $f(2)/\log 2 \le f(4)/\log 4$) or $f(n) / n$ is nondecreasing in the usual order.
* `Papers.arxiv_2207_07957.piProd_log_eq_lcmUpto_exp`,
  `Papers.arxiv_2207_07957.lcmUpto_eq_piProd_log`,
  `Papers.arxiv_2207_07957.piProd_log_natCast_eq_prod_primesLE`,
  `Papers.arxiv_2207_07957.rho_eq_sLcm_boundedFactorProducts`,
  `Papers.arxiv_2207_07957.piProd_rpow_eq_sLcm`,
  `Papers.arxiv_2207_07957.sigma_eq_sLcm_boundedFactorProducts`,
  `Papers.arxiv_2207_07957.sigma_eq_sLcm_range_qLcm`: specializations to $f(m) = \log m$,
  $f(m) = m$, $f(m) = m^\alpha$ ($\alpha \ge 1$), and $f(m) = m - 1$.
* `Papers.arxiv_2207_07957.dLcm_dvd_succ`, `Papers.arxiv_2207_07957.dLcm_eq_self_of_le`,
  `Papers.arxiv_2207_07957.sigma_eq_dLcm_self`,
  `Papers.arxiv_2207_07957.sigma_eq_finset_lcm_two_mul`: divisibility monotonicity and
  stabilization of $d_{n, k}$ at $k = n$, yielding
  $\sigma_n = d_{n, n} = \mathrm{lcm}\{u_1 \cdots u_n : u_r \ge 1,\; \sum_r u_r \le 2n\}$.

## Source correspondence

* `arXiv:2207.07957v1`, Section 1 (`\eqref{eq26}`, `\eqref{eq27}`, p. 2): prime-product formulas for
  $\mathrm{lcm}(1, \dots, n)$ and $\rho_n$.
* `arXiv:2207.07957v1`, Section 2 (`\label{t1}`,
  pp. 3–5): valuation bound, least common multiple expression for $\pi_f(x)$, and monotonicity
  criteria.
* `arXiv:2207.07957v1`, Section 2, Applications 1–4 (`\eqref{eq3}`, `\eqref{eq4}`, `\eqref{eq5}`,
  `\eqref{eq6}`, pp. 5–7): specializations and stabilization of the
  diagonal sequence $d_{n, k} = q_{n + k, k}$.

## Formalization Notes

* Statement note on `arXiv:2207.07957v1`, Section 2 (`\label{t1}`, pp. 3–5): under divisibility
  monotonicity of $n \mapsto f(n) / \log n$ on $\mathbb{N}^* \setminus \{1\}$ alone, $f$ can stay
  bounded on all prime numbers while growing on composite numbers. This is witnessed by
  `Papers.arxiv_2207_07957.boundedPrimeCounterexample` ($f(1) = 0$, $f(p) = 1/2$ for $p$ prime,
  and $f(n) = \log n$ for composite $n \ge 4$), which satisfies every hypothesis of `\label{t1}`,
  yet at $x = 1$ every prime contributes exponent $\lfloor 1 / (1/2) \rfloor = 2$, the set
  `boundedFactorProducts f 1` is infinite, and no positive common multiple exists in $\mathbb{N}$.
  The prime-valuation maximum
  (`Papers.arxiv_2207_07957.isGreatest_multiplicity_boundedFactorProducts`) and supernatural
  least common multiple identity (`Papers.arxiv_2207_07957.supernaturalPiProd_eq_iSup_ofNat`)
  hold unconditionally as proved in `\label{t1}`; in $\mathbb{N}$,
  `Papers.arxiv_2207_07957.piProd_eq_sLcm` holds under the sharp necessary and sufficient
  finiteness condition `{p : ℕ | p.Prime ∧ f p ≤ x}.Finite`
  (`Papers.arxiv_2207_07957.finite_boundedFactorProducts_iff`,
  `Papers.arxiv_2207_07957.isNatural_supernaturalPiProd_iff`), which holds automatically under
  the usual monotonicity hypotheses of `\label{rmks1}` and `\label{coll1}`.
-/

public section

namespace Papers.arxiv_2207_07957

/-! ### Valuation Upper Bound and Unconditional Supernatural LCM Representation -/

/-- If $f : \mathbb{N} \to \mathbb{R}$ is nonnegative on positive integers, strictly positive on
integers at least $2$, and $n \mapsto f(n) / \log n$ is nondecreasing with respect to divisibility
on integers at least $2$, then $\vartheta_p(a) \le f(a) / f(p)$ for every prime $p$ and every
$a \ge 1$. -/
theorem multiplicity_le_div_of_dvd_mono {f : ℕ → ℝ}
    (hf_nonneg : ∀ n : ℕ, 1 ≤ n → 0 ≤ f n)
    (hf_pos : ∀ n : ℕ, 2 ≤ n → 0 < f n)
    (hf_mono : ∀ ⦃a b : ℕ⦄, 2 ≤ a → 2 ≤ b → a ∣ b → f a / Real.log a ≤ f b / Real.log b)
    {p a : ℕ} (hp : p.Prime) (ha : 1 ≤ a) :
    (multiplicity p a : ℝ) ≤ f a / f p := by
  have hfp : 0 < f p := hf_pos p hp.two_le
  rcases eq_or_ne (multiplicity p a) 0 with h0 | hne
  · rw [h0, Nat.cast_zero]
    exact div_nonneg (hf_nonneg a ha) hfp.le
  · set α := multiplicity p a
    have hα_pos : 1 ≤ α := Nat.one_le_iff_ne_zero.mpr hne
    have hpow_dvd : p ^ α ∣ a := pow_multiplicity_dvd p a
    have hp_dvd_pow : p ∣ p ^ α := dvd_pow_self p hne
    have hpa : p ∣ a := hp_dvd_pow.trans hpow_dvd
    have ha2 : 2 ≤ a := hp.two_le.trans (Nat.le_of_dvd ha hpa)
    have hpow_le : ((p : ℝ) ^ α) ≤ (a : ℝ) := by
      exact_mod_cast Nat.le_of_dvd ha hpow_dvd
    have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.pos
    have hlog_p : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp.one_lt)
    have hlog_a : 0 < Real.log a := Real.log_pos (by exact_mod_cast (lt_of_lt_of_le one_lt_two ha2))
    have hlog_pow : (α : ℝ) * Real.log p ≤ Real.log a := by
      rw [← Real.log_pow]
      exact Real.log_le_log (pow_pos hp_pos α) hpow_le
    have h1 : (α : ℝ) ≤ Real.log a / Real.log p := (le_div_iff₀ hlog_p).mpr hlog_pow
    have hmono : f p / Real.log p ≤ f a / Real.log a := hf_mono hp.two_le ha2 hpa
    have h2 : Real.log a / Real.log p ≤ f a / f p := by
      rw [div_le_div_iff₀ hlog_p hfp]
      have hcross := (div_le_div_iff₀ hlog_p hlog_a).mp hmono
      linarith
    exact h1.trans h2

private lemma multiplicity_finset_prod_pos {ι : Type*} (s : Finset ι) {u : ι → ℕ} {p : ℕ}
    (hp : p.Prime) (hpos : ∀ r ∈ s, 0 < u r) :
    multiplicity p (∏ r ∈ s, u r) = ∑ r ∈ s, multiplicity p (u r) := by
  rw [← Nat.factorization_def _ hp,
    Nat.factorization_prod_apply fun r hr ↦ (hpos r hr).ne']
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  exact Nat.factorization_def (u r) hp

/-- For every prime $p$ and every $x \ge 0$, if $f$ is nonnegative on positive integers, strictly
positive on integers at least $2$, and $n \mapsto f(n) / \log n$ is nondecreasing under divisibility
on integers at least $2$, then $\lfloor x / f(p) \rfloor$ is the greatest value of `multiplicity p`
on `boundedFactorProducts f x`. -/
theorem isGreatest_multiplicity_boundedFactorProducts {f : ℕ → ℝ}
    (hf_nonneg : ∀ n : ℕ, 1 ≤ n → 0 ≤ f n)
    (hf_pos : ∀ n : ℕ, 2 ≤ n → 0 < f n)
    (hf_mono : ∀ ⦃a b : ℕ⦄, 2 ≤ a → 2 ≤ b → a ∣ b → f a / Real.log a ≤ f b / Real.log b)
    {x : ℝ} (hx : 0 ≤ x) {p : ℕ} (hp : p.Prime) :
    IsGreatest ((multiplicity p) '' boundedFactorProducts f x) ⌊x / f p⌋₊ := by
  have hfp : 0 < f p := hf_pos p hp.two_le
  refine ⟨?_, ?_⟩
  · let k := ⌊x / f p⌋₊
    refine ⟨p ^ k, ?_, ?_⟩
    · rw [mem_boundedFactorProducts]
      refine ⟨k, fun _ ↦ p, fun _ ↦ hp.pos, ?_, by simp⟩
      simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      have hfloor : (k : ℝ) ≤ x / f p := Nat.floor_le (div_nonneg hx hfp.le)
      exact (mul_le_mul_of_nonneg_right hfloor hfp.le).trans_eq (div_mul_cancel₀ x hfp.ne')
    · rw [← Nat.factorization_def _ hp, hp.factorization_pow, Finsupp.single_eq_same]
  · rintro _ ⟨m, hm, rfl⟩
    rw [mem_boundedFactorProducts] at hm
    obtain ⟨k, u, hpos, hsum, rfl⟩ := hm
    rw [multiplicity_finset_prod_pos Finset.univ hp fun r _ ↦ hpos r]
    refine Nat.le_floor ?_
    rw [Nat.cast_sum]
    calc
      (∑ r : Fin k, (multiplicity p (u r) : ℝ))
        ≤ ∑ r : Fin k, f (u r) / f p :=
          Finset.sum_le_sum fun r _ ↦
            multiplicity_le_div_of_dvd_mono hf_nonneg hf_pos hf_mono hp (hpos r)
      _ = (∑ r : Fin k, f (u r)) / f p := (Finset.sum_div _ _ _).symm
      _ ≤ x / f p := div_le_div_of_nonneg_right hsum hfp.le

/-- Under nonnegativity of $f$ on positive integers, positivity on integers at least $2$, and
divisibility monotonicity of $n \mapsto f(n) / \log n$ on integers at least $2$, the supernatural
prime-floor product `supernaturalPiProd f x` equals the supremum (supernatural least common
multiple) of `TauCeti.Supernatural.ofNat m` over $m \in \mathrm{boundedFactorProductsPNat}\,f\,x$
for every $x \ge 0$. -/
theorem supernaturalPiProd_eq_iSup_ofNat {f : ℕ → ℝ}
    (hf_nonneg : ∀ n : ℕ, 1 ≤ n → 0 ≤ f n)
    (hf_pos : ∀ n : ℕ, 2 ≤ n → 0 < f n)
    (hf_mono : ∀ ⦃a b : ℕ⦄, 2 ≤ a → 2 ≤ b → a ∣ b → f a / Real.log a ≤ f b / Real.log b)
    {x : ℝ} (hx : 0 ≤ x) :
    supernaturalPiProd f x =
      ⨆ m ∈ boundedFactorProductsPNat f x, TauCeti.Supernatural.ofNat m := by
  refine le_antisymm (TauCeti.Supernatural.le_iff.mpr fun p ↦ ?_)
    (iSup₂_le fun m hm ↦ TauCeti.Supernatural.le_iff.mpr fun p ↦ ?_)
  · rw [supernaturalPiProd_apply]
    obtain ⟨a, ha, hval⟩ :=
      (isGreatest_multiplicity_boundedFactorProducts hf_nonneg hf_pos hf_mono hx p.prop).1
    let m : ℕ+ := ⟨a, pos_of_mem_boundedFactorProducts ha⟩
    have hm : m ∈ boundedFactorProductsPNat f x := by
      rw [mem_boundedFactorProductsPNat]
      exact ha
    have hle : TauCeti.Supernatural.ofNat m ≤
        ⨆ n ∈ boundedFactorProductsPNat f x, TauCeti.Supernatural.ofNat n :=
      le_iSup₂ (f := fun n _ ↦ TauCeti.Supernatural.ofNat n) m hm
    refine le_trans ?_ (TauCeti.Supernatural.le_iff.mp hle p)
    rw [TauCeti.Supernatural.ofNat_apply_eq_factorization, Nat.factorization_def _ p.prop]
    exact le_of_eq (congrArg Nat.cast hval.symm)
  · rw [mem_boundedFactorProductsPNat] at hm
    rw [supernaturalPiProd_apply, TauCeti.Supernatural.ofNat_apply_eq_factorization,
      Nat.factorization_def _ p.prop, Nat.cast_le]
    exact (isGreatest_multiplicity_boundedFactorProducts hf_nonneg hf_pos hf_mono hx p.prop).2
      ⟨(m : ℕ), hm, rfl⟩

/-! ### Sharp Finiteness Equivalences and Repaired Natural-Number Identity -/

/-- Under the positivity and divisibility-monotonicity assumptions on $f$, the set
`boundedFactorProducts f x` is finite if and only if `{p : ℕ | p.Prime ∧ f p ≤ x}` is finite. -/
theorem finite_boundedFactorProducts_iff {f : ℕ → ℝ}
    (hf_nonneg : ∀ n : ℕ, 1 ≤ n → 0 ≤ f n)
    (hf_pos : ∀ n : ℕ, 2 ≤ n → 0 < f n)
    (hf_mono : ∀ ⦃a b : ℕ⦄, 2 ≤ a → 2 ≤ b → a ∣ b → f a / Real.log a ≤ f b / Real.log b)
    {x : ℝ} (hx : 0 ≤ x) :
    (boundedFactorProducts f x).Finite ↔ {p : ℕ | p.Prime ∧ f p ≤ x}.Finite := by
  refine ⟨fun hB ↦ hB.subset fun p hp ↦ ?_, fun hP ↦ ?_⟩
  · rw [mem_boundedFactorProducts]
    exact ⟨1, fun _ ↦ p, fun _ ↦ hp.1.pos, by simpa using hp.2, by simp⟩
  · have hf_prime : ∀ q : ℕ, q.Prime → 0 < f q := fun q hq ↦ hf_pos q hq.two_le
    have hN_pos : 0 < piProd f x := piProd_pos hf_prime hx hP
    refine (Set.finite_Iic (piProd f x)).subset fun m hm ↦ ?_
    have hm_pos : 0 < m := pos_of_mem_boundedFactorProducts hm
    refine Nat.le_of_dvd hN_pos ?_
    rw [← Nat.factorization_prime_le_iff_dvd hm_pos.ne' hN_pos.ne']
    intro p hp
    rw [Nat.factorization_def m hp, Nat.factorization_def (piProd f x) hp,
      multiplicity_piProd hf_prime hx hP hp]
    exact (isGreatest_multiplicity_boundedFactorProducts hf_nonneg hf_pos hf_mono hx hp).2
      ⟨m, hm, rfl⟩

private lemma natCast_floor_div_ne_zero_iff {y c : ℝ} (hy : 0 ≤ y) (hc : 0 < c) :
    (⌊y / c⌋₊ : ℕ∞) ≠ 0 ↔ c ≤ y := by
  rw [Nat.cast_ne_zero, ← Nat.one_le_iff_ne_zero,
    Nat.le_floor_iff (div_nonneg hy hc.le), Nat.cast_one, one_le_div hc]

/-- When $f$ is strictly positive on integers at least $2$ and $x \ge 0$, the supernatural product
`supernaturalPiProd f x` is a natural number (`TauCeti.Supernatural.IsNatural`) if and only if
`{p : ℕ | p.Prime ∧ f p ≤ x}` is finite. -/
theorem isNatural_supernaturalPiProd_iff {f : ℕ → ℝ}
    (hf_pos : ∀ n : ℕ, 2 ≤ n → 0 < f n) {x : ℝ} (hx : 0 ≤ x) :
    (supernaturalPiProd f x).IsNatural ↔ {p : ℕ | p.Prime ∧ f p ≤ x}.Finite := by
  rw [TauCeti.Supernatural.isNatural_iff]
  have htop : ∀ p : Nat.Primes, supernaturalPiProd f x p ≠ ⊤ := fun p ↦ by
    rw [supernaturalPiProd_apply]
    exact ENat.natCast_ne_top _
  have hmem : ∀ p : Nat.Primes,
      p ∈ (supernaturalPiProd f x).support ↔ f p ≤ x := fun p ↦ by
    rw [TauCeti.Supernatural.mem_support, supernaturalPiProd_apply]
    exact natCast_floor_div_ne_zero_iff hx (hf_pos p p.prop.two_le)
  refine ⟨fun ⟨hsup, _⟩ ↦ ?_, fun hfin ↦ ⟨?_, htop⟩⟩
  · refine (hsup.image (fun p : Nat.Primes ↦ (p : ℕ))).subset fun p hp ↦ ?_
    exact ⟨⟨p, hp.1⟩, (hmem ⟨p, hp.1⟩).mpr hp.2, rfl⟩
  · refine (hfin.preimage Nat.Primes.coe_nat_injective.injOn).subset fun p hp ↦ ?_
    exact ⟨p.prop, (hmem p).mp hp⟩

/-- Under the positivity and divisibility-monotonicity assumptions on $f$, naturality of
`supernaturalPiProd f x` is equivalent to finiteness of `boundedFactorProducts f x`. -/
theorem isNatural_supernaturalPiProd_iff_finite {f : ℕ → ℝ}
    (hf_nonneg : ∀ n : ℕ, 1 ≤ n → 0 ≤ f n)
    (hf_pos : ∀ n : ℕ, 2 ≤ n → 0 < f n)
    (hf_mono : ∀ ⦃a b : ℕ⦄, 2 ≤ a → 2 ≤ b → a ∣ b → f a / Real.log a ≤ f b / Real.log b)
    {x : ℝ} (hx : 0 ≤ x) :
    (supernaturalPiProd f x).IsNatural ↔ (boundedFactorProducts f x).Finite :=
  (isNatural_supernaturalPiProd_iff hf_pos hx).trans
    (finite_boundedFactorProducts_iff hf_nonneg hf_pos hf_mono hx).symm

/-- Natural-number least common multiple identity for $\pi_f(x)$: if $f$ is nonnegative on positive
integers, strictly positive on integers at least $2$, $n \mapsto f(n) / \log n$ is nondecreasing
with respect to divisibility on integers at least $2$, $x \ge 0$, and
`{p : ℕ | p.Prime ∧ f p ≤ x}` is finite, then `piProd f x = sLcm (boundedFactorProducts f x)`. -/
theorem piProd_eq_sLcm {f : ℕ → ℝ}
    (hf_nonneg : ∀ n : ℕ, 1 ≤ n → 0 ≤ f n)
    (hf_pos : ∀ n : ℕ, 2 ≤ n → 0 < f n)
    (hf_mono : ∀ ⦃a b : ℕ⦄, 2 ≤ a → 2 ≤ b → a ∣ b → f a / Real.log a ≤ f b / Real.log b)
    {x : ℝ} (hx : 0 ≤ x)
    (hfin : {p : ℕ | p.Prime ∧ f p ≤ x}.Finite) :
    piProd f x = sLcm (boundedFactorProducts f x) := by
  have hf_prime : ∀ q : ℕ, q.Prime → 0 < f q := fun q hq ↦ hf_pos q hq.two_le
  have hBfin : (boundedFactorProducts f x).Finite :=
    (finite_boundedFactorProducts_iff hf_nonneg hf_pos hf_mono hx).mpr hfin
  have hBpos : ∀ b ∈ boundedFactorProducts f x, 0 < b :=
    fun _ hb ↦ pos_of_mem_boundedFactorProducts hb
  rw [Nat.eq_iff_prime_multiplicity_eq _ _ (piProd_ne_zero hf_prime hx hfin)
    (sLcm_ne_zero hBfin hBpos)]
  intro p hp
  rw [multiplicity_piProd hf_prime hx hfin hp, multiplicity_sLcm hp hBfin hBpos]
  have hgreat := isGreatest_multiplicity_boundedFactorProducts hf_nonneg hf_pos hf_mono hx hp
  refine le_antisymm ?_ ?_
  · obtain ⟨a, ha, hval⟩ := hgreat.1
    rw [← hval]
    exact Finset.le_sup (f := fun b ↦ multiplicity p b) (hBfin.mem_toFinset.mpr ha)
  · refine Finset.sup_le fun a ha ↦ ?_
    exact hgreat.2 ⟨a, hBfin.mem_toFinset.mp ha, rfl⟩

/-! ### Counterexample Without Prime-Sublevel Finiteness -/

/-- Arithmetic function equal to $0$ on $\{0, 1\}$, $1/2$ on all primes, and $\log n$ on composite
integers $n \ge 4$. It satisfies nonnegativity, strict positivity on $n \ge 2$, and divisibility
monotonicity of $n \mapsto f(n) / \log n$, while staying bounded on all prime numbers. -/
noncomputable def boundedPrimeCounterexample (n : ℕ) : ℝ :=
  if n ≤ 1 then 0 else if n.Prime then (1 / 2 : ℝ) else Real.log n

/-- Explicit piecewise formula for `boundedPrimeCounterexample`. -/
theorem boundedPrimeCounterexample_def (n : ℕ) :
    boundedPrimeCounterexample n =
      if n ≤ 1 then 0 else if n.Prime then (1 / 2 : ℝ) else Real.log n := by
  rfl

@[simp, grind =]
theorem boundedPrimeCounterexample_zero : boundedPrimeCounterexample 0 = 0 := by
  simp [boundedPrimeCounterexample_def]

@[simp, grind =]
theorem boundedPrimeCounterexample_one : boundedPrimeCounterexample 1 = 0 := by
  simp [boundedPrimeCounterexample_def]

@[simp, grind =]
theorem boundedPrimeCounterexample_of_prime {p : ℕ} (hp : p.Prime) :
    boundedPrimeCounterexample p = 1 / 2 := by
  have hp1 : ¬p ≤ 1 := not_le.mpr hp.one_lt
  simp [boundedPrimeCounterexample_def, hp1, hp]

/-- Evaluation of `boundedPrimeCounterexample` on a composite integer $n \ge 2$. -/
theorem boundedPrimeCounterexample_of_not_prime {n : ℕ} (hn : 2 ≤ n) (hnp : ¬n.Prime) :
    boundedPrimeCounterexample n = Real.log n := by
  have hn1 : ¬n ≤ 1 := by omega
  simp [boundedPrimeCounterexample_def, hn1, hnp]

/-- `boundedPrimeCounterexample` is nonnegative on all positive integers. -/
theorem boundedPrimeCounterexample_nonneg (n : ℕ) (hn : 1 ≤ n) :
    0 ≤ boundedPrimeCounterexample n := by
  rw [boundedPrimeCounterexample_def]
  split_ifs
  · exact le_rfl
  · norm_num
  · exact Real.log_nonneg (Nat.one_le_cast.mpr hn)

/-- `boundedPrimeCounterexample` is strictly positive on all integers $n \ge 2$. -/
theorem boundedPrimeCounterexample_pos_of_two_le (n : ℕ) (hn : 2 ≤ n) :
    0 < boundedPrimeCounterexample n := by
  have hn1 : ¬n ≤ 1 := by omega
  simp only [boundedPrimeCounterexample_def, hn1, ↓reduceIte]
  split_ifs
  · norm_num
  · exact Real.log_pos (by exact_mod_cast (lt_of_lt_of_le one_lt_two hn))

/-- The quotient $n \mapsto \mathrm{boundedPrimeCounterexample}(n) / \log n$ is nondecreasing with
respect to divisibility on $\{n \in \mathbb{N} : n \ge 2\}$. -/
theorem boundedPrimeCounterexample_div_log_dvd_mono ⦃a b : ℕ⦄
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hab : a ∣ b) :
    boundedPrimeCounterexample a / Real.log a ≤
      boundedPrimeCounterexample b / Real.log b := by
  have hlog_a : 0 < Real.log a := Real.log_pos (by exact_mod_cast (lt_of_lt_of_le one_lt_two ha))
  have hlog_b : 0 < Real.log b := Real.log_pos (by exact_mod_cast (lt_of_lt_of_le one_lt_two hb))
  by_cases hap : a.Prime
  · by_cases hbp : b.Prime
    · have hab_eq : a = b := ((hbp.dvd_iff_eq hap.ne_one).mp hab).symm
      subst hab_eq
      exact le_rfl
    · rw [boundedPrimeCounterexample_of_prime hap, boundedPrimeCounterexample_of_not_prime hb hbp,
        div_self hlog_b.ne']
      have hlog2_le : Real.log 2 ≤ Real.log a :=
        Real.log_le_log zero_lt_two (by exact_mod_cast ha)
      have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by
        linarith [Real.log_two_gt_d9]
      exact (div_le_one hlog_a).mpr (hlog2_gt.le.trans hlog2_le)
  · by_cases hbp : b.Prime
    · exfalso
      have ha1 : a ≠ 1 := by omega
      exact hap (((hbp.dvd_iff_eq ha1).mp hab).symm ▸ hbp)
    · rw [boundedPrimeCounterexample_of_not_prime ha hap,
        boundedPrimeCounterexample_of_not_prime hb hbp, div_self hlog_a.ne', div_self hlog_b.ne']

private lemma infinite_primes_le_one_boundedPrimeCounterexample :
    {p : ℕ | p.Prime ∧ boundedPrimeCounterexample p ≤ 1}.Infinite := by
  refine Nat.infinite_setOfPred_prime.mono fun p hp ↦ ⟨hp, ?_⟩
  rw [boundedPrimeCounterexample_of_prime hp]
  norm_num

/-- At $x = 1$, the supernatural prime-floor product of `boundedPrimeCounterexample` has infinite
prime support and is therefore not a natural number. -/
theorem not_isNatural_supernaturalPiProd_boundedPrimeCounterexample :
    ¬(supernaturalPiProd boundedPrimeCounterexample 1).IsNatural := by
  rw [isNatural_supernaturalPiProd_iff boundedPrimeCounterexample_pos_of_two_le zero_le_one]
  exact infinite_primes_le_one_boundedPrimeCounterexample

/-- At $x = 1$, the set of bounded-sum factor products of `boundedPrimeCounterexample` is
infinite. -/
theorem infinite_boundedFactorProducts_boundedPrimeCounterexample :
    (boundedFactorProducts boundedPrimeCounterexample 1).Infinite := by
  rw [Set.Infinite,
    finite_boundedFactorProducts_iff boundedPrimeCounterexample_nonneg
      boundedPrimeCounterexample_pos_of_two_le boundedPrimeCounterexample_div_log_dvd_mono
      zero_le_one]
  exact infinite_primes_le_one_boundedPrimeCounterexample

/-- At $x = 1$, no positive integer is divisible by every element of
`boundedFactorProducts boundedPrimeCounterexample 1`. -/
theorem not_exists_pos_common_multiple_boundedPrimeCounterexample :
    ¬∃ m : ℕ, 0 < m ∧ ∀ a ∈ boundedFactorProducts boundedPrimeCounterexample 1, a ∣ m := by
  rintro ⟨m, hm_pos, hm_dvd⟩
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (m + 1)
  have hp_mem : p ∈ boundedFactorProducts boundedPrimeCounterexample 1 := by
    rw [mem_boundedFactorProducts]
    refine ⟨1, fun _ ↦ p, fun _ ↦ hp_prime.pos, ?_, by simp⟩
    simp only [Finset.sum_const, Finset.card_fin, one_smul,
      boundedPrimeCounterexample_of_prime hp_prime]
    norm_num
  have hp_le : p ≤ m := Nat.le_of_dvd hm_pos (hm_dvd p hp_mem)
  omega

/-! ### Usual-Order Monotonicity Criteria -/

private lemma div_log_dvd_mono_of_mono_three {f : ℕ → ℝ}
    (hf_mono : ∀ ⦃a b : ℕ⦄, 3 ≤ a → a ≤ b → f a / Real.log a ≤ f b / Real.log b)
    (hf24 : f 2 / Real.log 2 ≤ f 4 / Real.log 4) :
    ∀ ⦃a b : ℕ⦄, 2 ≤ a → 2 ≤ b → a ∣ b → f a / Real.log a ≤ f b / Real.log b := by
  intro a b ha hb hab
  have hab_le : a ≤ b := Nat.le_of_dvd (by omega) hab
  by_cases ha3 : 3 ≤ a
  · exact hf_mono ha3 hab_le
  · have ha2 : a = 2 := by omega
    subst ha2
    by_cases hb2 : b = 2
    · subst hb2
      exact le_rfl
    · obtain ⟨k, rfl⟩ := hab
      have hb4 : 4 ≤ 2 * k := by omega
      exact hf24.trans (hf_mono (by omega) hb4)

private lemma finite_primes_le_of_div_log_mono_three {f : ℕ → ℝ}
    (hf_pos : ∀ n : ℕ, 2 ≤ n → 0 < f n)
    (hf_mono : ∀ ⦃a b : ℕ⦄, 3 ≤ a → a ≤ b → f a / Real.log a ≤ f b / Real.log b)
    (x : ℝ) :
    {p : ℕ | p.Prime ∧ f p ≤ x}.Finite := by
  set c := f 3 / Real.log 3
  have hf3 : 0 < f 3 := hf_pos 3 (by omega)
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hc : 0 < c := div_pos hf3 hlog3
  refine (Set.finite_Iic (max 2 ⌊Real.exp (x / c)⌋₊)).subset fun p ⟨hp, hfp⟩ ↦ ?_
  by_cases hp3 : 3 ≤ p
  · refine le_trans ?_ (le_max_right 2 _)
    have hlog_p : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp.one_lt)
    have hcm : c ≤ f p / Real.log p := hf_mono (by omega) hp3
    have hmul : c * Real.log p ≤ x := ((le_div_iff₀ hlog_p).mp hcm).trans hfp
    have hlog_le : Real.log p ≤ x / c := (le_div_iff₀' hc).mpr hmul
    have hp_exp : (p : ℝ) ≤ Real.exp (x / c) :=
      (Real.log_le_iff_le_exp (by exact_mod_cast hp.pos)).mp hlog_le
    exact Nat.le_floor hp_exp
  · exact le_trans (by omega : p ≤ 2) (le_max_left 2 _)

/-- If $f$ is nonnegative on positive integers, strictly positive on integers at least $2$,
$n \mapsto f(n) / \log n$ is nondecreasing in the usual order on $\{n \in \mathbb{N} : n \ge 3\}$,
and $f(2) / \log 2 \le f(4) / \log 4$, then `piProd f x = sLcm (boundedFactorProducts f x)` for all
$x \ge 0$ (without any auxiliary finiteness assumption). -/
theorem piProd_eq_sLcm_of_div_log_mono_three {f : ℕ → ℝ}
    (hf_nonneg : ∀ n : ℕ, 1 ≤ n → 0 ≤ f n)
    (hf_pos : ∀ n : ℕ, 2 ≤ n → 0 < f n)
    (hf_mono : ∀ ⦃a b : ℕ⦄, 3 ≤ a → a ≤ b → f a / Real.log a ≤ f b / Real.log b)
    (hf24 : f 2 / Real.log 2 ≤ f 4 / Real.log 4)
    {x : ℝ} (hx : 0 ≤ x) :
    piProd f x = sLcm (boundedFactorProducts f x) :=
  piProd_eq_sLcm hf_nonneg hf_pos (div_log_dvd_mono_of_mono_three hf_mono hf24) hx
    (finite_primes_le_of_div_log_mono_three hf_pos hf_mono x)

/-- If $f$ is nonnegative on positive integers, strictly positive on integers at least $2$, and
$n \mapsto f(n) / \log n$ is nondecreasing in the usual order on $\{n \in \mathbb{N} : n \ge 2\}$,
then `piProd f x = sLcm (boundedFactorProducts f x)` for all $x \ge 0$. -/
theorem piProd_eq_sLcm_of_div_log_mono {f : ℕ → ℝ}
    (hf_nonneg : ∀ n : ℕ, 1 ≤ n → 0 ≤ f n)
    (hf_pos : ∀ n : ℕ, 2 ≤ n → 0 < f n)
    (hf_mono : ∀ ⦃a b : ℕ⦄, 2 ≤ a → a ≤ b → f a / Real.log a ≤ f b / Real.log b)
    {x : ℝ} (hx : 0 ≤ x) :
    piProd f x = sLcm (boundedFactorProducts f x) :=
  piProd_eq_sLcm_of_div_log_mono_three hf_nonneg hf_pos
    (fun _ _ ha hab ↦ hf_mono (by omega) hab) (hf_mono (by omega) (by omega)) hx

private lemma natCast_div_log_mono_three ⦃a b : ℕ⦄ (ha : 3 ≤ a) (hab : a ≤ b) :
    (a : ℝ) / Real.log a ≤ (b : ℝ) / Real.log b := by
  have ha_pos : (0 : ℝ) < a := by exact_mod_cast (by omega : 0 < a)
  have hb_pos : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hab_real : (a : ℝ) ≤ b := by exact_mod_cast hab
  have hlog3 : 1 < Real.log 3 := lt_trans (by norm_num) Real.log_three_gt_d9
  have hlog_a_gt_one : 1 < Real.log a :=
    hlog3.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast ha))
  have hlog_a : 0 < Real.log a := zero_lt_one.trans hlog_a_gt_one
  have hlog_b : 0 < Real.log b := hlog_a.trans_le (Real.log_le_log ha_pos hab_real)
  rw [div_le_div_iff₀ hlog_a hlog_b]
  have hdiv_log : Real.log ((b : ℝ) / a) ≤ (b : ℝ) / a - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hb_pos ha_pos)
  rw [Real.log_div hb_pos.ne' ha_pos.ne'] at hdiv_log
  have hmul : (a : ℝ) * (Real.log b - Real.log a) ≤ (b : ℝ) - a := by
    have h := mul_le_mul_of_nonneg_left hdiv_log ha_pos.le
    have hsimp : (a : ℝ) * ((b : ℝ) / a - 1) = (b : ℝ) - a := by
      field_simp [ha_pos.ne']
    linarith
  have hsub_nonneg : 0 ≤ (b : ℝ) - a := sub_nonneg.mpr hab_real
  nlinarith

/-- If $f$ is nonnegative on positive integers, strictly positive on integers at least $2$, and
$n \mapsto f(n) / n$ is nondecreasing in the usual order on $\{n \in \mathbb{N} : n \ge 2\}$, then
`piProd f x = sLcm (boundedFactorProducts f x)` for all $x \ge 0$. -/
theorem piProd_eq_sLcm_of_div_self_mono {f : ℕ → ℝ}
    (hf_nonneg : ∀ n : ℕ, 1 ≤ n → 0 ≤ f n)
    (hf_pos : ∀ n : ℕ, 2 ≤ n → 0 < f n)
    (hf_mono : ∀ ⦃a b : ℕ⦄, 2 ≤ a → a ≤ b → f a / (a : ℝ) ≤ f b / (b : ℝ))
    {x : ℝ} (hx : 0 ≤ x) :
    piProd f x = sLcm (boundedFactorProducts f x) := by
  refine piProd_eq_sLcm_of_div_log_mono_three hf_nonneg hf_pos ?_ ?_ hx
  · intro a b ha hab
    have ha_pos : (0 : ℝ) < a := by exact_mod_cast (by omega : 0 < a)
    have hb_pos : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
    have hlog_a : 0 < Real.log a := Real.log_pos (by exact_mod_cast (by omega : 1 < a))
    have hfa : 0 ≤ f a / (a : ℝ) := div_nonneg (hf_pos a (by omega)).le ha_pos.le
    have hsplit_a : f a / Real.log a = (f a / (a : ℝ)) * ((a : ℝ) / Real.log a) := by
      field_simp [ha_pos.ne', hlog_a.ne']
    have hlog_b : 0 < Real.log b := Real.log_pos (by exact_mod_cast (by omega : 1 < b))
    have hsplit_b : f b / Real.log b = (f b / (b : ℝ)) * ((b : ℝ) / Real.log b) := by
      field_simp [hb_pos.ne', hlog_b.ne']
    rw [hsplit_a, hsplit_b]
    exact mul_le_mul (hf_mono (by omega) hab) (natCast_div_log_mono_three ha hab)
      (div_nonneg ha_pos.le hlog_a.le) (hfa.trans (hf_mono (by omega) hab))
  · have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have h24 : f 2 / 2 ≤ f 4 / 4 := by
      simpa using hf_mono (a := 2) (b := 4) (by omega) (by omega)
    rw [Real.log_four_eq]
    have h4_eq : f 4 / (2 * Real.log 2) = (f 4 / 4) * (2 / Real.log 2) := by
      field_simp [hlog2.ne']
      ring
    have h2_eq : f 2 / Real.log 2 = (f 2 / 2) * (2 / Real.log 2) := by
      field_simp [hlog2.ne']
    rw [h2_eq, h4_eq]
    exact mul_le_mul_of_nonneg_right h24 (div_nonneg zero_le_two hlog2.le)

/-! ### Applications to Special Arithmetic Functions -/

/-- For $f(m) = \log m$ and any $x \in \mathbb{R}$, the set of bounded-sum factor products equals
the integer interval $\{1, \dots, \lfloor e^x \rfloor\}$. -/
theorem boundedFactorProducts_log_eq_Icc (x : ℝ) :
    boundedFactorProducts (fun m : ℕ ↦ Real.log m) x = Set.Icc 1 ⌊Real.exp x⌋₊ := by
  ext m
  rw [mem_boundedFactorProducts, Set.mem_Icc]
  refine ⟨?_, ?_⟩
  · rintro ⟨k, u, hpos, hsum, rfl⟩
    have hm_pos : 1 ≤ ∏ r : Fin k, u r := Finset.prod_pos fun r _ ↦ hpos r
    refine ⟨hm_pos, ?_⟩
    have hlog_prod : Real.log ((∏ r : Fin k, u r : ℕ) : ℝ) = ∑ r : Fin k, Real.log (u r) := by
      rw [Nat.cast_prod, Real.log_prod fun r _ ↦ Nat.cast_ne_zero.mpr (hpos r).ne']
    have hexp : ((∏ r : Fin k, u r : ℕ) : ℝ) ≤ Real.exp x :=
      (Real.log_le_iff_le_exp (by exact_mod_cast hm_pos)).mp (hlog_prod.trans_le hsum)
    exact Nat.le_floor hexp
  · rintro ⟨hm1, hm_le⟩
    refine ⟨1, fun _ ↦ m, fun _ ↦ hm1, ?_, by simp⟩
    simp only [Finset.sum_const, Finset.card_fin, one_smul]
    have hm_exp : (m : ℝ) ≤ Real.exp x :=
      (Nat.le_floor_iff (Real.exp_pos x).le).mp hm_le
    exact (Real.log_le_iff_le_exp (by exact_mod_cast hm1)).mpr hm_exp

/-- The setwise least common multiple of $\{1, \dots, n\}$ agrees with `Nat.lcmUpto n`. -/
@[simp]
theorem sLcm_Icc_one (n : ℕ) : sLcm (Set.Icc 1 n) = Nat.lcmUpto n := by
  rw [← Finset.coe_Icc,
    sLcm_coe_finset fun a ha ↦ (Finset.mem_Icc.mp ha).1]
  rfl

/-- Specialization of $\pi_f(x)$ to $f(m) = \log m$: for every $x \ge 0$,
$\prod_{p\text{ prime}} p^{\lfloor x / \log p \rfloor} =
\mathrm{lcm}\{1, \dots, \lfloor e^x \rfloor\}$. -/
theorem piProd_log_eq_lcmUpto_exp {x : ℝ} (hx : 0 ≤ x) :
    piProd (fun m : ℕ ↦ Real.log m) x = Nat.lcmUpto ⌊Real.exp x⌋₊ := by
  have h := piProd_eq_sLcm_of_div_log_mono
    (f := fun m : ℕ ↦ Real.log m)
    (fun m hm ↦ Real.log_nonneg (Nat.one_le_cast.mpr hm))
    (fun m hm ↦ Real.log_pos (by exact_mod_cast (lt_of_lt_of_le one_lt_two hm)))
    (fun a b ha hb ↦ by
      have ha_log : Real.log (a : ℝ) ≠ 0 :=
        (Real.log_pos (by exact_mod_cast (lt_of_lt_of_le one_lt_two ha))).ne'
      have hb_log : Real.log (b : ℝ) ≠ 0 :=
        (Real.log_pos (by exact_mod_cast (lt_of_lt_of_le one_lt_two (ha.trans hb)))).ne'
      rw [div_self ha_log, div_self hb_log])
    hx
  rw [h, boundedFactorProducts_log_eq_Icc, sLcm_Icc_one]

/-- For every integer $n \ge 1$, `Nat.lcmUpto n` equals the prime-floor product
$\pi_{m \mapsto \log m}(\log n)$. -/
theorem lcmUpto_eq_piProd_log (n : ℕ) (hn : 1 ≤ n) :
    Nat.lcmUpto n = piProd (fun m : ℕ ↦ Real.log m) (Real.log n) := by
  have hlog_nonneg : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hn)
  rw [piProd_log_eq_lcmUpto_exp hlog_nonneg, Real.exp_log (Nat.cast_pos.mpr hn), Nat.floor_natCast]

/-- For every natural number $n$, the prime-floor product $\pi_{m \mapsto \log m}(\log n)$ reduces
to the finite prime-power product $\prod_{p \le n} p^{\lfloor \log n / \log p \rfloor}$ and equals
`Nat.lcmUpto n`. -/
theorem piProd_log_natCast_eq_prod_primesLE (n : ℕ) :
    piProd (fun m : ℕ ↦ Real.log m) (Real.log n) =
      ∏ p ∈ Nat.primesLE n, p ^ ⌊Real.log n / Real.log p⌋₊ := by
  rcases eq_or_ne n 0 with rfl | hn0
  · have h0 : Nat.primesLE 0 = ∅ := rfl
    rw [Nat.cast_zero, Real.log_zero, piProd_log_eq_lcmUpto_exp le_rfl, Real.exp_zero,
      Nat.floor_one, h0, Finset.prod_empty]
    decide
  · rw [← lcmUpto_eq_piProd_log n (Nat.one_le_iff_ne_zero.mpr hn0), Nat.lcmUpto_eq_prod_pow_floor]

/-- For the identity function $f(m) = m$ and a natural bound $n$, real-sum bounded factor products
coincide with natural-sum bounded factor products. -/
theorem boundedFactorProducts_natCast_eq (n : ℕ) :
    boundedFactorProducts (fun m : ℕ ↦ (m : ℝ)) n =
      {m : ℕ | ∃ (k : ℕ) (u : Fin k → ℕ), (∀ r, 0 < u r) ∧ (∑ r, u r) ≤ n ∧ (∏ r, u r) = m} := by
  ext m
  rw [mem_boundedFactorProducts, Set.mem_ofPred]
  refine exists_congr fun k ↦ exists_congr fun u ↦ and_congr_right fun _ ↦ ?_
  rw [← Nat.cast_sum, Nat.cast_le]

/-- Specialization to $f(m) = m$: for every $n \in \mathbb{N}$,
$\rho_n = \mathrm{lcm}\{u_1 \cdots u_k : k \in \mathbb{N},\; u_r \ge 1,\; \sum_r u_r \le n\}$. -/
theorem rho_eq_sLcm_boundedFactorProducts (n : ℕ) :
    rho n = sLcm (boundedFactorProducts (fun m : ℕ ↦ (m : ℝ)) n) := by
  rw [rho_eq_piProd]
  exact piProd_eq_sLcm_of_div_self_mono
    (fun m _ ↦ Nat.cast_nonneg m)
    (fun m hm ↦ by exact_mod_cast (by omega : 0 < m))
    (fun a b ha hb ↦ by
      have ha0 : (a : ℝ) ≠ 0 := by exact_mod_cast (by omega : a ≠ 0)
      have hb0 : (b : ℝ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
      rw [div_self ha0, div_self hb0])
    (Nat.cast_nonneg n)

/-- Specialization to $f(m) = m^\alpha$ with $\alpha \ge 1$: for every $x \ge 0$,
$\pi_{m \mapsto m^\alpha}(x)$ equals the setwise least common multiple of
`boundedFactorProducts (fun m ↦ (m : ℝ) ^ α) x`. -/
theorem piProd_rpow_eq_sLcm_of_nonneg {α x : ℝ} (hα : 1 ≤ α) (hx : 0 ≤ x) :
    piProd (fun m : ℕ ↦ (m : ℝ) ^ α) x =
      sLcm (boundedFactorProducts (fun m : ℕ ↦ (m : ℝ) ^ α) x) := by
  refine piProd_eq_sLcm_of_div_self_mono
    (fun m _ ↦ Real.rpow_nonneg (Nat.cast_nonneg m) α)
    (fun m hm ↦ Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < m)) α)
    (fun a b ha hab ↦ ?_) hx
  have ha_pos : (0 : ℝ) < a := by exact_mod_cast (by omega : 0 < a)
  have hb_pos : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  rw [← Real.rpow_sub_one ha_pos.ne' α, ← Real.rpow_sub_one hb_pos.ne' α]
  exact Real.rpow_le_rpow ha_pos.le (by exact_mod_cast hab) (sub_nonneg.mpr hα)

/-- Specialization to $f(m) = m^\alpha$ with $\alpha \ge 1$ at natural arguments $n \in \mathbb{N}$:
$\prod_{p\text{ prime}} p^{\lfloor n / p^\alpha \rfloor} =
\mathrm{lcm}\{u_1 \cdots u_k : k \in \mathbb{N},\; u_r \ge 1,\; \sum_r u_r^\alpha \le n\}$. -/
theorem piProd_rpow_eq_sLcm {α : ℝ} (hα : 1 ≤ α) (n : ℕ) :
    piProd (fun m : ℕ ↦ (m : ℝ) ^ α) n =
      sLcm (boundedFactorProducts (fun m : ℕ ↦ (m : ℝ) ^ α) n) :=
  piProd_rpow_eq_sLcm_of_nonneg hα (Nat.cast_nonneg n)

/-- Specialization to $f(m) = m - 1$: for every $n \in \mathbb{N}$,
$\sigma_n =
\mathrm{lcm}\{u_1 \cdots u_k : k \in \mathbb{N},\; u_r \ge 1,\; \sum_r (u_r - 1) \le n\}$. -/
theorem sigma_eq_sLcm_boundedFactorProducts (n : ℕ) :
    sigma n = sLcm (boundedFactorProducts (fun m : ℕ ↦ (m : ℝ) - 1) n) := by
  rw [sigma_eq_piProd]
  refine piProd_eq_sLcm_of_div_self_mono
    (fun m hm ↦ sub_nonneg.mpr (Nat.one_le_cast.mpr hm))
    (fun m hm ↦ sub_pos.mpr (by exact_mod_cast (lt_of_lt_of_le one_lt_two hm)))
    (fun a b ha hab ↦ ?_) (Nat.cast_nonneg n)
  have ha_pos : (0 : ℝ) < a := by exact_mod_cast (by omega : 0 < a)
  have hb_pos : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hab_real : (a : ℝ) ≤ b := by exact_mod_cast hab
  rw [div_le_div_iff₀ ha_pos hb_pos]
  linarith

/-- Representation of $\sigma_n$ as the least common multiple of the $n$-th diagonal
$\{q_{n + k, k} : k \in \mathbb{N}\}$ of the arithmetic triangle. -/
theorem sigma_eq_sLcm_range_qLcm (n : ℕ) :
    sigma n = sLcm (Set.range fun k : ℕ ↦ qLcm (n + k) k) := by
  rw [sigma_eq_sLcm_boundedFactorProducts, sLcm_def, sLcm_def]
  congr 1
  ext m
  refine and_congr_right fun _ ↦ ?_
  simp only [mem_boundedFactorProducts, Set.forall_mem_range, qLcm_dvd_iff]
  refine ⟨fun h k u hpos hsum ↦ h (∏ r, u r) ⟨k, u, hpos, ?_, rfl⟩, ?_⟩
  · rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one,
      sub_le_iff_le_add]
    exact_mod_cast hsum
  · rintro h a ⟨k, u, hpos, hsum, rfl⟩
    refine h k u hpos ?_
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one,
      sub_le_iff_le_add, ← Nat.cast_sum, ← Nat.cast_add, Nat.cast_le] at hsum
    exact hsum

/-! ### Divisibility Monotonicity and Stabilization of the Diagonal Sequence $d_{n, k}$ -/

/-- Each diagonal sequence $k \mapsto d_{n, k} = q_{n + k, k}$ is nondecreasing with respect to
divisibility: $d_{n, k} \mid d_{n, k + 1}$ for all $n, k \in \mathbb{N}$. -/
theorem dLcm_dvd_succ (n k : ℕ) : dLcm n k ∣ dLcm n (k + 1) := by
  rw [dLcm_dvd_iff]
  intro u hpos hsum
  let u' : Fin (k + 1) → ℕ := Fin.cons 1 u
  have hpos' : ∀ r, 0 < u' r := Fin.forall_fin_succ.mpr ⟨zero_lt_one, hpos⟩
  have hsum' : ∑ r, u' r ≤ n + (k + 1) := by
    rw [Fin.sum_univ_succ]
    change 1 + ∑ r, u r ≤ n + (k + 1)
    omega
  have hprod' : ∏ r, u' r = ∏ r, u r := by
    rw [Fin.prod_univ_succ]
    exact one_mul _
  rw [← hprod']
  exact dvd_dLcm hpos' hsum'

/-- Divisibility monotonicity of $k \mapsto d_{n, k}$: if $k_1 \le k_2$, then
$d_{n, k_1} \mid d_{n, k_2}$. -/
theorem dLcm_dvd_of_le {n k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) : dLcm n k₁ ∣ dLcm n k₂ := by
  induction hk with
  | refl => exact dvd_rfl
  | @step m _ ih => exact ih.trans (dLcm_dvd_succ n m)

private lemma dLcm_succ_dvd_of_le {n m : ℕ} (hnm : n ≤ m) :
    dLcm n (m + 1) ∣ dLcm n m := by
  rw [dLcm_dvd_iff]
  intro u hpos hsum
  have hex : ∃ i : Fin (m + 1), u i = 1 := by
    by_contra! hne
    have hge2 : ∀ r : Fin (m + 1), 2 ≤ u r := fun r ↦ by
      have h1 := hpos r
      have h2 := hne r
      omega
    have hsum_ge : 2 * (m + 1) ≤ ∑ r : Fin (m + 1), u r := by
      simpa [mul_comm] using (Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) ↦ hge2 r)
    omega
  obtain ⟨i, hi⟩ := hex
  let u' : Fin m → ℕ := fun r ↦ u (i.succAbove r)
  have hpos' : ∀ r, 0 < u' r := fun r ↦ hpos (i.succAbove r)
  have hsum_eq : ∑ r : Fin (m + 1), u r = 1 + ∑ r : Fin m, u' r := by
    rw [Fin.sum_univ_succAbove u i, hi]
  have hsum' : ∑ r : Fin m, u' r ≤ n + m := by omega
  have hprod_eq : ∏ r : Fin (m + 1), u r = ∏ r : Fin m, u' r := by
    rw [Fin.prod_univ_succAbove u i, hi, one_mul]
  rw [hprod_eq]
  exact dvd_dLcm hpos' hsum'

/-- Stabilization of the $n$-th diagonal: for all $k \ge n$, $d_{n, k} = d_{n, n}$. -/
theorem dLcm_eq_self_of_le {n k : ℕ} (hkn : n ≤ k) : dLcm n k = dLcm n n := by
  induction hkn with
  | refl => rfl
  | @step m hnm ih =>
    exact (Nat.dvd_antisymm (dLcm_succ_dvd_of_le hnm) (dLcm_dvd_succ n m)).trans ih

/-- On the main diagonal $k = n$ of the arithmetic triangle, $q_{n, n} = 1$ for every
$n \in \mathbb{N}$. -/
@[simp]
theorem qLcm_self (n : ℕ) : qLcm n n = 1 := by
  have h : dLcm 0 n = dLcm 0 0 := dLcm_eq_self_of_le (Nat.zero_le n)
  simpa [dLcm_def] using h

/-- For every natural number $n$, $\sigma_n$ equals the diagonal entry $d_{n, n}$. -/
theorem sigma_eq_dLcm_self (n : ℕ) : sigma n = dLcm n n := by
  rw [sigma_eq_sLcm_range_qLcm, sLcm_def]
  refine IsLeast.csInf_eq ⟨⟨dLcm_pos n n, ?_⟩, ?_⟩
  · rintro _ ⟨k, rfl⟩
    dsimp only
    rw [← dLcm_def]
    rcases le_total k n with hkn | hnk
    · exact dLcm_dvd_of_le hkn
    · rw [dLcm_eq_self_of_le hnk]
  · rintro m ⟨hm_pos, hm_dvd⟩
    rw [dLcm_def]
    exact Nat.le_of_dvd hm_pos (hm_dvd _ ⟨n, rfl⟩)

/-- Finite-tuple least common multiple formula for $\sigma_n$: for every $n \in \mathbb{N}$,
$\sigma_n = \mathrm{lcm}\{u_1 \cdots u_n : u_r \in \mathbb{N}^*,\; u_1 + \dots + u_n \le 2n\}$. -/
theorem sigma_eq_finset_lcm_two_mul (n : ℕ) :
    sigma n = (boundedSumTuples (2 * n) n).lcm fun u ↦ ∏ r, u r := by
  rw [sigma_eq_dLcm_self, dLcm_def, ← two_mul, qLcm_def]

end Papers.arxiv_2207_07957

end
