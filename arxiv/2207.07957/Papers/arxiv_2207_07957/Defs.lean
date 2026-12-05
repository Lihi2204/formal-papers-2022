module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Abdelmalek Bedhouche and Bakir Farhi,
"On some products taken over the prime numbers", arXiv:2207.07957 (v1),
https://arxiv.org/abs/2207.07957v1. Original paper copyright (c) 2022 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.PrimeCounting
public import TauCeti.NumberTheory.Supernatural

import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.PSeries

/-!
# Prime-Floor Products, Arithmetic LCM Triangles, and Prime-Floor Sums

This file develops the core definitions and foundational algebraic, valuation-theoretic, and
summability API for products over prime numbers of the form
$\pi_f(x) = \prod_{p\text{ prime}} p^{\lfloor x / f(p) \rfloor}$, their representations via least
common multiples of bounded-sum factor products, the arithmetic triangle $q_{n, k}$ and its
diagonals $d_{n, k} = q_{n + k, k}$, the special integer sequences
$\rho_n = \prod_{p \le n} p^{\lfloor n / p \rfloor}$ and
$\sigma_n = \prod_{p \le n + 1} p^{\lfloor n / (p - 1) \rfloor}$, and the analytic series,
logarithmic prime-floor sums $\mathcal{S}(n) = \mathcal{S}_1(n) + \mathcal{S}_2(n)$, prime-floor
sets $\mathscr{A}_n$ and $\mathscr{A}'_n$, and asymptotic conjectures associated with $\sigma_n$.

## Main declarations

* `Papers.arxiv_2207_07957.supernaturalPiProd`, `Papers.arxiv_2207_07957.piProd`: formal
  supernatural and natural prime-floor products
  $\pi_f(x) = \prod_p p^{\lfloor x / f(p) \rfloor}$, together with finite-product reduction
  `Papers.arxiv_2207_07957.piProd_eq_prod_toFinset`, positivity
  `Papers.arxiv_2207_07957.piProd_pos`, and prime valuation
  `Papers.arxiv_2207_07957.multiplicity_piProd`.
* `Papers.arxiv_2207_07957.boundedFactorProducts`,
  `Papers.arxiv_2207_07957.boundedFactorProductsPNat`, `Papers.arxiv_2207_07957.sLcm`:
  the set of products $u_1 \cdots u_k$ of positive integers with $\sum_r f(u_r) \le x$, and the
  setwise least common multiple on `Set ℕ` with its `Finset.lcm` characterization, divisibility
  universal property, and prime valuation formula `Papers.arxiv_2207_07957.multiplicity_sLcm`.
* `Papers.arxiv_2207_07957.boundedSumTuples`, `Papers.arxiv_2207_07957.qLcm`,
  `Papers.arxiv_2207_07957.dLcm`: the arithmetic triangle $q_{n, k}$ of least common multiples of
  bounded-sum $k$-tuples and its $n$-th diagonal $d_{n, k} = q_{n + k, k}$, with divisibility
  characterizations and small values.
* `Papers.arxiv_2207_07957.rho`, `Papers.arxiv_2207_07957.sigma`: the special prime-floor
  products $\rho_n$ and $\sigma_n$, their prime multiplicities, specializations from
  `Papers.arxiv_2207_07957.piProd`, logarithmic expansions, and initial values for
  $0 \le n \le 4$.
* `Papers.arxiv_2207_07957.primeSeriesTerm`, `Papers.arxiv_2207_07957.primeSeriesConst`,
  `Papers.arxiv_2207_07957.primeHigherPowSum`: the convergent prime series
  $\mathrm{c} = \sum_p \frac{\log p}{p(p - 1)} > 0$ and the higher prime-power sum
  $\sum_p \sum_{j \ge 2} \lfloor n / p^j \rfloor \log p$ with summability and finite-sum reduction
  `Papers.arxiv_2207_07957.primeHigherPowSum_eq_sum`.
* `Papers.arxiv_2207_07957.natFloor_div_add_one`, `Papers.arxiv_2207_07957.primeFloorSum`,
  `Papers.arxiv_2207_07957.primeFloorLowerSum`, `Papers.arxiv_2207_07957.primeFloorUpperSum`,
  `Papers.arxiv_2207_07957.primeFloorSet`, `Papers.arxiv_2207_07957.primeFloorNearSet`: the
  prime-floor sums $\mathcal{S}(n), \mathcal{S}_1(n), \mathcal{S}_2(n)$ and prime-floor sets
  $\mathscr{A}_n$ and $\mathscr{A}'_n$.
* `Papers.arxiv_2207_07957.SigmaSqrtErrorConjecture`,
  `Papers.arxiv_2207_07957.PrimeFloorCountConjecture`: the $O(\sqrt{n})$ error conjecture for
  $\log \sigma_n$ and the prime-counting conjecture for $\mathrm{Card}\,\mathscr{A}_n$.

## Source correspondence

* `arXiv:2207.07957v1`, Section 1 (pp. 2–3): definitions of $\pi_f(x)$, $\rho_n$, and $\sigma_n$.
* `arXiv:2207.07957v1`, Section 2 (pp. 3–7, `\eqref{eq5}`, `\eqref{eq6}`, Table 1):
  bounded-sum factor products, setwise $\mathrm{lcm}$, $q_{n, k}$, and $d_{n, k}$.
* `arXiv:2207.07957v1`, Section 4 (pp. 10–16, `\eqref{eq16}`): constant $\mathrm{c}$, higher
  prime-power sum,
  sums $\mathcal{S}(n), \mathcal{S}_1(n), \mathcal{S}_2(n)$, set $\mathscr{A}_n$, and open
  conjectures.
* `arXiv:2207.07957v1`, Section 5 (p. 17): set $\mathscr{A}'_n$ of primes dividing $\sigma_n / n!$
  above $\sqrt{n + 1}$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2207_07957

/-! ### General Prime-Floor Product $\pi_f(x)$ -/

/-- The formal prime-floor product $\prod_p p^{\lfloor x / f(p) \rfloor}$ viewed as a supernatural
number assigning exponent $\lfloor x / f(p) \rfloor \in \mathbb{N}_\infty$ to each rational prime
$p$. -/
noncomputable def supernaturalPiProd (f : ℕ → ℝ) (x : ℝ) : TauCeti.Supernatural :=
  TauCeti.Supernatural.ofFun fun p ↦ (⌊x / f p⌋₊ : ℕ∞)

/-- Explicit constructor formula for `supernaturalPiProd`. -/
theorem supernaturalPiProd_def (f : ℕ → ℝ) (x : ℝ) :
    supernaturalPiProd f x = TauCeti.Supernatural.ofFun fun p ↦ (⌊x / f p⌋₊ : ℕ∞) := by
  rfl

/-- Evaluation of `supernaturalPiProd f x` at a prime $p$ yields $\lfloor x / f(p) \rfloor$. -/
@[simp, grind =]
theorem supernaturalPiProd_apply (f : ℕ → ℝ) (x : ℝ) (p : Nat.Primes) :
    supernaturalPiProd f x p = (⌊x / f p⌋₊ : ℕ∞) := by
  rw [supernaturalPiProd_def, TauCeti.Supernatural.ofFun_apply]

/-- The natural prime-floor product $\pi_f(x) = \prod_{p\text{ prime}} p^{\lfloor x / f(p) \rfloor}$
defined as a `finprod` over all $p \in \mathbb{N}$. -/
noncomputable def piProd (f : ℕ → ℝ) (x : ℝ) : ℕ :=
  ∏ᶠ p : ℕ, if p.Prime then p ^ ⌊x / f p⌋₊ else 1

/-- Explicit `finprod` formula for `piProd`. -/
theorem piProd_def (f : ℕ → ℝ) (x : ℝ) :
    piProd f x = ∏ᶠ p : ℕ, if p.Prime then p ^ ⌊x / f p⌋₊ else 1 := by
  rfl

/-- When $f$ is positive on primes, $x \ge 0$, and $\{p\text{ prime} : f(p) \le x\}$ is finite,
`piProd f x` reduces to the finite product over `{p : ℕ | p.Prime ∧ f p ≤ x}`. -/
theorem piProd_eq_prod_toFinset {f : ℕ → ℝ} {x : ℝ} (hf : ∀ p : ℕ, p.Prime → 0 < f p)
    (hx : 0 ≤ x) (hfin : {p : ℕ | p.Prime ∧ f p ≤ x}.Finite) :
    piProd f x = ∏ p ∈ hfin.toFinset, p ^ ⌊x / f p⌋₊ := by
  have hsub : Function.mulSupport (fun p : ℕ ↦ if p.Prime then p ^ ⌊x / f p⌋₊ else 1) ⊆
      {p : ℕ | p.Prime ∧ f p ≤ x} := by
    intro p hp
    rw [Function.mem_mulSupport] at hp
    by_cases hpp : p.Prime
    · refine ⟨hpp, ?_⟩
      simp only [hpp, ↓reduceIte, ne_eq] at hp
      have hk0 : ⌊x / f p⌋₊ ≠ 0 := fun h0 ↦ hp (by simp [h0])
      have hfloor : 1 ≤ ⌊x / f p⌋₊ := Nat.one_le_iff_ne_zero.mpr hk0
      have hdiv : (1 : ℝ) ≤ x / f p := by
        simpa using (Nat.le_floor_iff (div_nonneg hx (hf p hpp).le)).mp hfloor
      exact (one_le_div (hf p hpp)).mp hdiv
    · simp [hpp] at hp
  rw [piProd_def, finprod_eq_prod_of_mulSupport_subset_of_finite _ hsub hfin]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  have hp_prime : p.Prime := (hfin.mem_toFinset.mp hp).1
  simp [hp_prime]

/-- Under positivity of $f$ on primes and finiteness of $\{p\text{ prime} : f(p) \le x\}$ for
$x \ge 0$, the prime-floor product `piProd f x` is strictly positive. -/
theorem piProd_pos {f : ℕ → ℝ} {x : ℝ} (hf : ∀ p : ℕ, p.Prime → 0 < f p) (hx : 0 ≤ x)
    (hfin : {p : ℕ | p.Prime ∧ f p ≤ x}.Finite) :
    0 < piProd f x := by
  rw [piProd_eq_prod_toFinset hf hx hfin]
  exact Finset.prod_pos fun p hp ↦ pow_pos (hfin.mem_toFinset.mp hp).1.pos _

/-- Under positivity of $f$ on primes and finiteness of $\{p\text{ prime} : f(p) \le x\}$ for
$x \ge 0$, the prime-floor product `piProd f x` is nonzero. -/
theorem piProd_ne_zero {f : ℕ → ℝ} {x : ℝ} (hf : ∀ p : ℕ, p.Prime → 0 < f p) (hx : 0 ≤ x)
    (hfin : {p : ℕ | p.Prime ∧ f p ≤ x}.Finite) :
    piProd f x ≠ 0 :=
  (piProd_pos hf hx hfin).ne'

private lemma factorization_prod_prime_pow {S : Finset ℕ} {e : ℕ → ℕ} {p : ℕ}
    (hS : ∀ q ∈ S, q.Prime) :
    (∏ q ∈ S, q ^ e q).factorization p = if p ∈ S then e p else 0 := by
  rw [Nat.factorization_prod_apply fun q hq ↦ pow_ne_zero _ (hS q hq).ne_zero]
  have hterm : ∀ q ∈ S, (q ^ e q).factorization p = if q = p then e p else 0 := by
    intro q hq
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, (hS q hq).factorization,
      Finsupp.single_apply]
    split_ifs with hqp
    · subst hqp; simp
    · simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']

/-- For every prime $p$, the $p$-adic valuation of `piProd f x` is $\lfloor x / f(p) \rfloor$
whenever $f > 0$ on primes, $x \ge 0$, and $\{q\text{ prime} : f(q) \le x\}$ is finite. -/
theorem multiplicity_piProd {f : ℕ → ℝ} {x : ℝ} {p : ℕ} (hf : ∀ q : ℕ, q.Prime → 0 < f q)
    (hx : 0 ≤ x) (hfin : {q : ℕ | q.Prime ∧ f q ≤ x}.Finite) (hp : p.Prime) :
    multiplicity p (piProd f x) = ⌊x / f p⌋₊ := by
  rw [← Nat.factorization_def _ hp, piProd_eq_prod_toFinset hf hx hfin,
    factorization_prod_prime_pow (e := fun q ↦ ⌊x / f q⌋₊) fun q hq ↦ (hfin.mem_toFinset.mp hq).1]
  split_ifs with hmem
  · rfl
  · rw [hfin.mem_toFinset] at hmem
    have hlt : x < f p := lt_of_not_ge fun hle ↦ hmem ⟨hp, hle⟩
    symm
    exact Nat.floor_eq_zero.mpr ((div_lt_one (hf p hp)).mpr hlt)

/-! ### Bounded-Sum Factor Products and Setwise LCM -/

/-- The set of natural numbers expressible as a finite product $\prod_{r=1}^k u_r$ of positive
integers satisfying $\sum_{r=1}^k f(u_r) \le x$. -/
def boundedFactorProducts (f : ℕ → ℝ) (x : ℝ) : Set ℕ :=
  {m : ℕ | ∃ (k : ℕ) (u : Fin k → ℕ), (∀ r, 0 < u r) ∧ (∑ r, f (u r)) ≤ x ∧ (∏ r, u r) = m}

/-- Explicit set comprehension for `boundedFactorProducts`. -/
theorem boundedFactorProducts_def (f : ℕ → ℝ) (x : ℝ) :
    boundedFactorProducts f x =
      {m : ℕ | ∃ (k : ℕ) (u : Fin k → ℕ),
        (∀ r, 0 < u r) ∧ (∑ r, f (u r)) ≤ x ∧ (∏ r, u r) = m} := by
  rfl

/-- Membership characterization for `boundedFactorProducts`. -/
@[simp, grind =]
theorem mem_boundedFactorProducts {f : ℕ → ℝ} {x : ℝ} {m : ℕ} :
    m ∈ boundedFactorProducts f x ↔
      ∃ (k : ℕ) (u : Fin k → ℕ), (∀ r, 0 < u r) ∧ (∑ r, f (u r)) ≤ x ∧ (∏ r, u r) = m := by
  rfl

/-- Every element of `boundedFactorProducts f x` is strictly positive. -/
theorem pos_of_mem_boundedFactorProducts {f : ℕ → ℝ} {x : ℝ} {m : ℕ}
    (hm : m ∈ boundedFactorProducts f x) :
    0 < m := by
  rw [mem_boundedFactorProducts] at hm
  obtain ⟨k, u, hpos, -, rfl⟩ := hm
  exact Finset.prod_pos fun r _ ↦ hpos r

/-- For $x \ge 0$, the empty product $1$ belongs to `boundedFactorProducts f x`. -/
theorem one_mem_boundedFactorProducts {f : ℕ → ℝ} {x : ℝ} (hx : 0 ≤ x) :
    1 ∈ boundedFactorProducts f x := by
  rw [mem_boundedFactorProducts]
  exact ⟨0, Fin.elim0, fun r ↦ r.elim0, by simpa using hx, by simp⟩

/-- The set of positive integers (`ℕ+`) whose underlying natural number lies in
`boundedFactorProducts f x`. -/
def boundedFactorProductsPNat (f : ℕ → ℝ) (x : ℝ) : Set ℕ+ :=
  {m : ℕ+ | (m : ℕ) ∈ boundedFactorProducts f x}

/-- Explicit set comprehension for `boundedFactorProductsPNat`. -/
theorem boundedFactorProductsPNat_def (f : ℕ → ℝ) (x : ℝ) :
    boundedFactorProductsPNat f x = {m : ℕ+ | (m : ℕ) ∈ boundedFactorProducts f x} := by
  rfl

/-- Membership characterization for `boundedFactorProductsPNat`. -/
@[simp, grind =]
theorem mem_boundedFactorProductsPNat {f : ℕ → ℝ} {x : ℝ} {m : ℕ+} :
    m ∈ boundedFactorProductsPNat f x ↔ (m : ℕ) ∈ boundedFactorProducts f x := by
  rfl

/-- The least common multiple of a set $S \subseteq \mathbb{N}$, defined as the infimum of all
positive common multiples of $S$. -/
noncomputable def sLcm (S : Set ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ ∀ a ∈ S, a ∣ m}

/-- Explicit `sInf` formula for `sLcm`. -/
theorem sLcm_def (S : Set ℕ) :
    sLcm S = sInf {m : ℕ | 0 < m ∧ ∀ a ∈ S, a ∣ m} := by
  rfl

private lemma finset_lcm_pos {α : Type*} {T : Finset α} {g : α → ℕ} (hpos : ∀ a ∈ T, 0 < g a) :
    0 < T.lcm g := by
  refine Nat.pos_of_ne_zero ?_
  rw [ne_eq, Finset.lcm_eq_zero_iff]
  rintro ⟨a, ha, h0⟩
  exact (hpos a ha).ne' h0

private lemma factorization_finset_lcm {α : Type*} {T : Finset α} {g : α → ℕ} {p : ℕ}
    (hpos : ∀ a ∈ T, 0 < g a) :
    (T.lcm g).factorization p = T.sup fun a ↦ (g a).factorization p := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert a T ha ih =>
    have ha_pos : 0 < g a := hpos a (Finset.mem_insert_self a T)
    have hT_pos : ∀ b ∈ T, 0 < g b := fun b hb ↦ hpos b (Finset.mem_insert_of_mem hb)
    have hTlcm_pos : 0 < T.lcm g := finset_lcm_pos hT_pos
    rw [Finset.lcm_insert, Finset.sup_insert, ← ih hT_pos]
    change (Nat.lcm (g a) (T.lcm g)).factorization p =
      (g a).factorization p ⊔ (T.lcm g).factorization p
    rw [Nat.factorization_lcm ha_pos.ne' hTlcm_pos.ne', Finsupp.sup_apply]

/-- For a finite set $S$ of positive integers, `sLcm S` agrees with `Finset.lcm` on
`hfin.toFinset`. -/
theorem sLcm_eq_finset_lcm {S : Set ℕ} (hfin : S.Finite) (hpos : ∀ a ∈ S, 0 < a) :
    sLcm S = hfin.toFinset.lcm id := by
  rw [sLcm_def]
  refine IsLeast.csInf_eq ⟨⟨?_, ?_⟩, ?_⟩
  · exact finset_lcm_pos fun a ha ↦ hpos a (hfin.mem_toFinset.mp ha)
  · exact fun a ha ↦ Finset.dvd_lcm (hfin.mem_toFinset.mpr ha)
  · rintro m ⟨hm_pos, hm_dvd⟩
    exact Nat.le_of_dvd hm_pos
      (Finset.lcm_dvd fun a ha ↦ hm_dvd a (hfin.mem_toFinset.mp ha))

/-- For a finite set $T$ of positive integers viewed as a `Set ℕ`, `sLcm ↑T` equals `T.lcm id`. -/
theorem sLcm_coe_finset {T : Finset ℕ} (hpos : ∀ a ∈ T, 0 < a) :
    sLcm (↑T : Set ℕ) = T.lcm id := by
  rw [sLcm_eq_finset_lcm T.finite_toSet (fun a ha ↦ hpos a (Finset.mem_coe.mp ha)),
    Finset.finite_toSet_toFinset]

/-- The least common multiple of a finite set of positive integers is strictly positive. -/
theorem sLcm_pos {S : Set ℕ} (hfin : S.Finite) (hpos : ∀ a ∈ S, 0 < a) :
    0 < sLcm S := by
  rw [sLcm_eq_finset_lcm hfin hpos]
  exact finset_lcm_pos fun a ha ↦ hpos a (hfin.mem_toFinset.mp ha)

/-- The least common multiple of a finite set of positive integers is nonzero. -/
theorem sLcm_ne_zero {S : Set ℕ} (hfin : S.Finite) (hpos : ∀ a ∈ S, 0 < a) :
    sLcm S ≠ 0 :=
  (sLcm_pos hfin hpos).ne'

/-- Every element of a finite set of positive integers divides its `sLcm`. -/
theorem dvd_sLcm {S : Set ℕ} {a : ℕ} (hfin : S.Finite) (hpos : ∀ b ∈ S, 0 < b) (ha : a ∈ S) :
    a ∣ sLcm S := by
  rw [sLcm_eq_finset_lcm hfin hpos]
  exact Finset.dvd_lcm (hfin.mem_toFinset.mpr ha)

/-- Universal property of `sLcm` on a finite set of positive integers: `sLcm S` divides $m$ if and
only if every element of $S$ divides $m$. -/
theorem sLcm_dvd_iff {S : Set ℕ} {m : ℕ} (hfin : S.Finite) (hpos : ∀ b ∈ S, 0 < b) :
    sLcm S ∣ m ↔ ∀ a ∈ S, a ∣ m := by
  rw [sLcm_eq_finset_lcm hfin hpos, Finset.lcm_dvd_iff]
  exact ⟨fun h a ha ↦ h a (hfin.mem_toFinset.mpr ha),
    fun h a ha ↦ h a (hfin.mem_toFinset.mp ha)⟩

/-- For a prime $p$ and a finite set $S$ of positive integers, the $p$-adic valuation of `sLcm S`
is the supremum of `multiplicity p a` over $a \in S$. -/
theorem multiplicity_sLcm {S : Set ℕ} {p : ℕ} (hp : p.Prime) (hfin : S.Finite)
    (hpos : ∀ b ∈ S, 0 < b) :
    multiplicity p (sLcm S) = hfin.toFinset.sup fun a ↦ multiplicity p a := by
  rw [← Nat.factorization_def _ hp, sLcm_eq_finset_lcm hfin hpos,
    factorization_finset_lcm (g := id) (fun a ha ↦ hpos a (hfin.mem_toFinset.mp ha))]
  refine Finset.sup_congr rfl fun a _ ↦ ?_
  exact Nat.factorization_def a hp

/-! ### Arithmetic Triangle $q_{n, k}$ and Diagonal $d_{n, k}$ -/

/-- The finite set of $k$-tuples $u : \mathrm{Fin}\,k \to \mathbb{N}$ of positive integers whose
entries sum to at most $n$. -/
def boundedSumTuples (n k : ℕ) : Finset (Fin k → ℕ) :=
  (Fintype.piFinset fun _ : Fin k ↦ Finset.Icc 1 n).filter fun u ↦ ∑ r, u r ≤ n

/-- Explicit `Finset` definition of `boundedSumTuples`. -/
theorem boundedSumTuples_def (n k : ℕ) :
    boundedSumTuples n k =
      (Fintype.piFinset fun _ : Fin k ↦ Finset.Icc 1 n).filter fun u ↦ ∑ r, u r ≤ n := by
  rfl

/-- A tuple $u : \mathrm{Fin}\,k \to \mathbb{N}$ belongs to `boundedSumTuples n k` if and only if
all its coordinates are positive and their sum is at most $n$. -/
@[simp, grind =]
theorem mem_boundedSumTuples {n k : ℕ} {u : Fin k → ℕ} :
    u ∈ boundedSumTuples n k ↔ (∀ r, 0 < u r) ∧ ∑ r, u r ≤ n := by
  rw [boundedSumTuples_def, Finset.mem_filter, Fintype.mem_piFinset]
  refine ⟨fun ⟨hmem, hsum⟩ ↦ ⟨fun r ↦ (Finset.mem_Icc.mp (hmem r)).1, hsum⟩,
    fun ⟨hpos, hsum⟩ ↦ ⟨fun r ↦ Finset.mem_Icc.mpr ⟨hpos r, ?_⟩, hsum⟩⟩
  exact (Finset.single_le_sum (fun s _ ↦ Nat.zero_le (u s)) (Finset.mem_univ r)).trans hsum

/-- Entry $q_{n, k}$ of the arithmetic triangle: the least common multiple of all products
$\prod_{r=1}^k u_r$ over $k$-tuples of positive integers with $\sum_{r=1}^k u_r \le n$. -/
def qLcm (n k : ℕ) : ℕ :=
  (boundedSumTuples n k).lcm fun u ↦ ∏ r, u r

/-- Explicit `Finset.lcm` formula for `qLcm`. -/
theorem qLcm_def (n k : ℕ) :
    qLcm n k = (boundedSumTuples n k).lcm fun u ↦ ∏ r, u r := by
  rfl

/-- Every entry `qLcm n k` of the arithmetic triangle is strictly positive. -/
theorem qLcm_pos (n k : ℕ) : 0 < qLcm n k := by
  rw [qLcm_def]
  exact finset_lcm_pos fun u hu ↦ Finset.prod_pos fun r _ ↦ (mem_boundedSumTuples.mp hu).1 r

/-- Every entry `qLcm n k` of the arithmetic triangle is nonzero. -/
theorem qLcm_ne_zero (n k : ℕ) : qLcm n k ≠ 0 :=
  (qLcm_pos n k).ne'

/-- Any product $\prod_r u_r$ of positive integers with $\sum_r u_r \le n$ divides `qLcm n k`. -/
theorem dvd_qLcm {n k : ℕ} {u : Fin k → ℕ} (hpos : ∀ r, 0 < u r) (hsum : ∑ r, u r ≤ n) :
    (∏ r, u r) ∣ qLcm n k := by
  rw [qLcm_def]
  exact Finset.dvd_lcm (mem_boundedSumTuples.mpr ⟨hpos, hsum⟩)

/-- Universal divisibility property of `qLcm n k`: `qLcm n k` divides $m$ if and only if every
bounded-sum positive $k$-tuple product divides $m$. -/
theorem qLcm_dvd_iff {n k m : ℕ} :
    qLcm n k ∣ m ↔ ∀ u : Fin k → ℕ, (∀ r, 0 < u r) → ∑ r, u r ≤ n → (∏ r, u r) ∣ m := by
  rw [qLcm_def, Finset.lcm_dvd_iff]
  simp only [mem_boundedSumTuples, and_imp]

/-- Representation of `qLcm n k` via the setwise least common multiple `sLcm`. -/
theorem qLcm_eq_sLcm (n k : ℕ) :
    qLcm n k =
      sLcm {m : ℕ | ∃ u : Fin k → ℕ, (∀ r, 0 < u r) ∧ (∑ r, u r) ≤ n ∧ (∏ r, u r) = m} := by
  classical
  let T : Finset ℕ := (boundedSumTuples n k).image fun u ↦ ∏ r, u r
  have hT_set : (↑T : Set ℕ) =
      {m : ℕ | ∃ u : Fin k → ℕ, (∀ r, 0 < u r) ∧ (∑ r, u r) ≤ n ∧ (∏ r, u r) = m} := by
    ext m
    simp [T, and_assoc]
  have hT_pos : ∀ m ∈ T, 0 < m := by
    intro m hm
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hm
    exact Finset.prod_pos fun r _ ↦ (mem_boundedSumTuples.mp hu).1 r
  rw [← hT_set, sLcm_coe_finset hT_pos, Finset.lcm_image, qLcm_def]
  rfl

/-- Diagonal entry $d_{n, k} = q_{n + k, k}$ of the arithmetic triangle. -/
def dLcm (n k : ℕ) : ℕ :=
  qLcm (n + k) k

/-- Explicit definition of `dLcm` in terms of `qLcm`. -/
theorem dLcm_def (n k : ℕ) : dLcm n k = qLcm (n + k) k := by
  rfl

/-- Every diagonal entry `dLcm n k` is strictly positive. -/
theorem dLcm_pos (n k : ℕ) : 0 < dLcm n k :=
  qLcm_pos (n + k) k

/-- Every diagonal entry `dLcm n k` is nonzero. -/
theorem dLcm_ne_zero (n k : ℕ) : dLcm n k ≠ 0 :=
  qLcm_ne_zero (n + k) k

/-- Any product $\prod_r u_r$ of positive integers with $\sum_r u_r \le n + k$ divides
`dLcm n k`. -/
theorem dvd_dLcm {n k : ℕ} {u : Fin k → ℕ} (hpos : ∀ r, 0 < u r) (hsum : ∑ r, u r ≤ n + k) :
    (∏ r, u r) ∣ dLcm n k := by
  rw [dLcm_def]
  exact dvd_qLcm hpos hsum

/-- Universal divisibility property of `dLcm n k`. -/
theorem dLcm_dvd_iff {n k m : ℕ} :
    dLcm n k ∣ m ↔ ∀ u : Fin k → ℕ, (∀ r, 0 < u r) → ∑ r, u r ≤ n + k → (∏ r, u r) ∣ m := by
  rw [dLcm_def, qLcm_dvd_iff]

/-- Representation of `dLcm n k` via the setwise least common multiple `sLcm`. -/
theorem dLcm_eq_sLcm (n k : ℕ) :
    dLcm n k =
      sLcm {m : ℕ | ∃ u : Fin k → ℕ, (∀ r, 0 < u r) ∧ (∑ r, u r) ≤ n + k ∧ (∏ r, u r) = m} := by
  rw [dLcm_def, qLcm_eq_sLcm]

/-- For $k = 0$, the empty-tuple least common multiple `qLcm n 0` equals $1$. -/
@[simp]
theorem qLcm_zero_right (n : ℕ) : qLcm n 0 = 1 := by
  refine Nat.dvd_one.mp ?_
  rw [qLcm_dvd_iff]
  intro u _ _
  simp

/-- For $k = 0$, the initial diagonal entry `dLcm n 0` equals $1$. -/
@[simp]
theorem dLcm_zero_right (n : ℕ) : dLcm n 0 = 1 := by
  simp [dLcm_def]

/-- Benchmark value $q_{4, 2} = 12$ in the arithmetic triangle. -/
theorem qLcm_four_two : qLcm 4 2 = 12 := by
  decide

/-- Benchmark diagonal value $d_{2, 2} = q_{4, 2} = 12$. -/
theorem dLcm_two_two : dLcm 2 2 = 12 := by
  decide

/-! ### Special Prime-Floor Products $\rho_n$ and $\sigma_n$ -/

/-- The special prime-floor product $\rho_n = \prod_{p \le n} p^{\lfloor n / p \rfloor}$. -/
def rho (n : ℕ) : ℕ :=
  ∏ p ∈ Nat.primesLE n, p ^ (n / p)

/-- The special prime-floor product
$\sigma_n = \prod_{p \le n + 1} p^{\lfloor n / (p - 1) \rfloor}$. -/
def sigma (n : ℕ) : ℕ :=
  ∏ p ∈ Nat.primesLE (n + 1), p ^ (n / (p - 1))

/-- Explicit finite-product formula for `rho`. -/
theorem rho_def (n : ℕ) : rho n = ∏ p ∈ Nat.primesLE n, p ^ (n / p) := by
  rfl

/-- Explicit finite-product formula for `sigma`. -/
theorem sigma_def (n : ℕ) : sigma n = ∏ p ∈ Nat.primesLE (n + 1), p ^ (n / (p - 1)) := by
  rfl

/-- For every natural number $n$, $\rho_n > 0$. -/
theorem rho_pos (n : ℕ) : 0 < rho n := by
  rw [rho_def]
  exact Finset.prod_pos fun p hp ↦ pow_pos (Nat.prime_of_mem_primesLE hp).pos _

/-- For every natural number $n$, $\sigma_n > 0$. -/
theorem sigma_pos (n : ℕ) : 0 < sigma n := by
  rw [sigma_def]
  exact Finset.prod_pos fun p hp ↦ pow_pos (Nat.prime_of_mem_primesLE hp).pos _

/-- For every natural number $n$, $\rho_n \ne 0$. -/
theorem rho_ne_zero (n : ℕ) : rho n ≠ 0 :=
  (rho_pos n).ne'

/-- For every natural number $n$, $\sigma_n \ne 0$. -/
theorem sigma_ne_zero (n : ℕ) : sigma n ≠ 0 :=
  (sigma_pos n).ne'

/-- For every prime $p$, the $p$-adic valuation of $\rho_n$ is $\lfloor n / p \rfloor$. -/
@[simp]
theorem multiplicity_rho {n p : ℕ} (hp : p.Prime) :
    multiplicity p (rho n) = n / p := by
  rw [← Nat.factorization_def _ hp, rho_def,
    factorization_prod_prime_pow (e := fun q ↦ n / q) fun _ ↦ Nat.prime_of_mem_primesLE]
  split_ifs with hmem
  · rfl
  · rw [Nat.mem_primesLE] at hmem
    have hlt : n < p := lt_of_not_ge fun hle ↦ hmem ⟨hle, hp⟩
    symm
    exact Nat.div_eq_zero_iff.mpr (Or.inr hlt)

/-- For every prime $p$, the $p$-adic valuation of $\sigma_n$ is $\lfloor n / (p - 1) \rfloor$. -/
@[simp]
theorem multiplicity_sigma {n p : ℕ} (hp : p.Prime) :
    multiplicity p (sigma n) = n / (p - 1) := by
  rw [← Nat.factorization_def _ hp, sigma_def,
    factorization_prod_prime_pow (e := fun q ↦ n / (q - 1)) fun _ ↦ Nat.prime_of_mem_primesLE]
  split_ifs with hmem
  · rfl
  · rw [Nat.mem_primesLE] at hmem
    have hlt : n + 1 < p := lt_of_not_ge fun hle ↦ hmem ⟨hle, hp⟩
    symm
    exact Nat.div_eq_zero_iff.mpr (Or.inr (by omega))

/-- Specialization identity $\rho_n = \pi_{\mathrm{id}}(n)$. -/
theorem rho_eq_piProd (n : ℕ) :
    rho n = piProd (fun m : ℕ ↦ (m : ℝ)) n := by
  have hf : ∀ q : ℕ, q.Prime → 0 < (q : ℝ) := fun q hq ↦ Nat.cast_pos.mpr hq.pos
  have hx : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hfin : {q : ℕ | q.Prime ∧ (q : ℝ) ≤ n}.Finite :=
    (Set.finite_Iic n).subset fun q hq ↦ Nat.cast_le.mp hq.2
  rw [Nat.eq_iff_prime_multiplicity_eq _ _ (rho_ne_zero n) (piProd_ne_zero hf hx hfin)]
  intro p hp
  rw [multiplicity_rho hp, multiplicity_piProd hf hx hfin hp, Nat.floor_div_eq_div]

/-- Specialization identity $\sigma_n = \pi_{m \mapsto m - 1}(n)$. -/
theorem sigma_eq_piProd (n : ℕ) :
    sigma n = piProd (fun m : ℕ ↦ (m : ℝ) - 1) n := by
  have hf : ∀ q : ℕ, q.Prime → 0 < (q : ℝ) - 1 := by
    intro q hq
    have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq.two_le
    linarith
  have hx : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hfin : {q : ℕ | q.Prime ∧ (q : ℝ) - 1 ≤ n}.Finite := by
    refine (Set.finite_Iic (n + 1)).subset fun q hq ↦ ?_
    have hle : (q : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by push_cast; linarith [hq.2]
    exact Nat.cast_le.mp hle
  rw [Nat.eq_iff_prime_multiplicity_eq _ _ (sigma_ne_zero n) (piProd_ne_zero hf hx hfin)]
  intro p hp
  rw [multiplicity_sigma hp, multiplicity_piProd hf hx hfin hp]
  have hp1 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
    rw [Nat.cast_sub hp.one_lt.le, Nat.cast_one]
  rw [← hp1, Nat.floor_div_eq_div]

/-- Logarithmic expansion $\log \rho_n = \sum_{p \le n} \lfloor n / p \rfloor \log p$. -/
theorem log_rho (n : ℕ) :
    Real.log (rho n) = ∑ p ∈ Nat.primesLE n, ((n / p : ℕ) : ℝ) * Real.log p := by
  rw [rho_def, Nat.cast_prod, Real.log_prod]
  · refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Nat.cast_pow, Real.log_pow]
  · intro p hp
    exact Nat.cast_ne_zero.mpr (pow_ne_zero _ (Nat.prime_of_mem_primesLE hp).ne_zero)

/-- Logarithmic expansion
$\log \sigma_n = \sum_{p \le n + 1} \lfloor n / (p - 1) \rfloor \log p$. -/
theorem log_sigma (n : ℕ) :
    Real.log (sigma n) = ∑ p ∈ Nat.primesLE (n + 1), ((n / (p - 1) : ℕ) : ℝ) * Real.log p := by
  rw [sigma_def, Nat.cast_prod, Real.log_prod]
  · refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Nat.cast_pow, Real.log_pow]
  · intro p hp
    exact Nat.cast_ne_zero.mpr (pow_ne_zero _ (Nat.prime_of_mem_primesLE hp).ne_zero)

/-- Initial value $\rho_0 = 1$. -/
@[simp]
theorem rho_zero : rho 0 = 1 := by
  simp [rho_def]

/-- Initial value $\rho_1 = 1$. -/
@[simp]
theorem rho_one : rho 1 = 1 := by
  simp [rho_def]

/-- Value $\rho_2 = 2$. -/
theorem rho_two : rho 2 = 2 := by
  decide

/-- Value $\rho_3 = 6$. -/
theorem rho_three : rho 3 = 6 := by
  decide

/-- Value $\rho_4 = 12$. -/
theorem rho_four : rho 4 = 12 := by
  decide

/-- Initial value $\sigma_0 = 1$. -/
@[simp]
theorem sigma_zero : sigma 0 = 1 := by
  simp [sigma_def]

/-- Initial value $\sigma_1 = 2$. -/
@[simp]
theorem sigma_one : sigma 1 = 2 := by
  decide

/-- Value $\sigma_2 = 12$. -/
theorem sigma_two : sigma 2 = 12 := by
  decide

/-- Value $\sigma_3 = 24$. -/
theorem sigma_three : sigma 3 = 24 := by
  decide

/-- Value $\sigma_4 = 720$. -/
theorem sigma_four : sigma 4 = 720 := by
  decide

/-! ### Analytic Constants, Sums, Prime-Floor Sets, and Conjectures -/

/-- General term of the prime series $\sum_{p\text{ prime}} \frac{\log p}{p(p - 1)}$, equal to $0$
on composite indices. -/
noncomputable def primeSeriesTerm (p : ℕ) : ℝ :=
  if p.Prime then Real.log p / ((p : ℝ) * ((p : ℝ) - 1)) else 0

/-- Explicit definition of `primeSeriesTerm`. -/
theorem primeSeriesTerm_def (p : ℕ) :
    primeSeriesTerm p = if p.Prime then Real.log p / ((p : ℝ) * ((p : ℝ) - 1)) else 0 := by
  rfl

/-- Evaluation of `primeSeriesTerm` at a prime number $p$. -/
@[simp]
theorem primeSeriesTerm_of_prime {p : ℕ} (hp : p.Prime) :
    primeSeriesTerm p = Real.log p / ((p : ℝ) * ((p : ℝ) - 1)) := by
  simp [primeSeriesTerm_def, hp]

/-- Evaluation of `primeSeriesTerm` at a non-prime natural number $p$. -/
@[simp]
theorem primeSeriesTerm_of_not_prime {p : ℕ} (hp : ¬p.Prime) :
    primeSeriesTerm p = 0 := by
  simp [primeSeriesTerm_def, hp]

/-- The absolute prime-series constant
$\mathrm{c} = \sum_{p\text{ prime}} \frac{\log p}{p(p - 1)}$. -/
noncomputable def primeSeriesConst : ℝ :=
  ∑' p : ℕ, primeSeriesTerm p

/-- Explicit `tsum` formula for `primeSeriesConst`. -/
theorem primeSeriesConst_def : primeSeriesConst = ∑' p : ℕ, primeSeriesTerm p := by
  rfl

/-- Every term `primeSeriesTerm p` is nonnegative. -/
theorem primeSeriesTerm_nonneg (p : ℕ) : 0 ≤ primeSeriesTerm p := by
  rw [primeSeriesTerm_def]
  split_ifs with hp
  · have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    exact div_nonneg (Real.log_nonneg (by linarith)) (by nlinarith)
  · exact le_rfl

/-- The prime series $\sum_p \frac{\log p}{p(p - 1)}$ is summable. -/
theorem summable_primeSeriesTerm : Summable primeSeriesTerm := by
  have hdom : Summable fun p : ℕ ↦ 4 * ((p : ℝ) ^ (3 / 2 : ℝ))⁻¹ :=
    (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 3 / 2)).mul_left 4
  refine Summable.of_nonneg_of_le primeSeriesTerm_nonneg (fun p ↦ ?_) hdom
  rw [primeSeriesTerm_def]
  split_ifs with hp
  · have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    have hp_pos : (0 : ℝ) < p := by linarith
    have hsqrt_pos : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp_pos
    have hlog : Real.log p ≤ 2 * Real.sqrt p := by
      have hsq : Real.sqrt p ^ 2 = (p : ℝ) := Real.sq_sqrt hp_pos.le
      have h1 : Real.log (Real.sqrt p) ≤ Real.sqrt p :=
        (Real.log_le_sub_one_of_pos hsqrt_pos).trans (by linarith)
      calc
        Real.log p = Real.log (Real.sqrt p ^ 2) := by rw [hsq]
        _ = 2 * Real.log (Real.sqrt p) := by rw [Real.log_pow]; norm_num
        _ ≤ 2 * Real.sqrt p := by linarith
    have hden : (p : ℝ) ^ 2 / 2 ≤ (p : ℝ) * ((p : ℝ) - 1) := by nlinarith
    have hrpow : (p : ℝ) ^ (3 / 2 : ℝ) = (p : ℝ) * Real.sqrt p := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hp_pos, Real.rpow_one,
        Real.sqrt_eq_rpow]
    calc
      Real.log p / ((p : ℝ) * ((p : ℝ) - 1))
        ≤ (2 * Real.sqrt p) / ((p : ℝ) ^ 2 / 2) := by
          exact div_le_div₀ (by positivity) hlog (by positivity) hden
      _ = 4 * ((p : ℝ) * Real.sqrt p)⁻¹ := by
          have hsq : Real.sqrt p * Real.sqrt p = p := Real.mul_self_sqrt hp_pos.le
          field_simp [hp_pos.ne', hsqrt_pos.ne']
          nlinarith
      _ = 4 * ((p : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by rw [hrpow]
  · positivity

/-- The prime-series constant `primeSeriesConst` is strictly positive. -/
theorem primeSeriesConst_pos : 0 < primeSeriesConst := by
  rw [primeSeriesConst_def]
  refine summable_primeSeriesTerm.tsum_pos primeSeriesTerm_nonneg 2 ?_
  rw [primeSeriesTerm_of_prime Nat.prime_two]
  have hlog2 : 0 < Real.log (2 : ℕ) := Real.log_pos (by norm_num)
  positivity

/-- The higher prime-power logarithmic sum
$\sum_{p\text{ prime}} \left(\sum_{j=0}^\infty \lfloor n / p^{j + 2} \rfloor\right) \log p$. -/
noncomputable def primeHigherPowSum (n : ℕ) : ℝ :=
  ∑' p : ℕ, if p.Prime then (∑' j : ℕ, ((n / p ^ (j + 2) : ℕ) : ℝ)) * Real.log p else 0

/-- Explicit `tsum` formula for `primeHigherPowSum`. -/
theorem primeHigherPowSum_def (n : ℕ) :
    primeHigherPowSum n =
      ∑' p : ℕ, if p.Prime then (∑' j : ℕ, ((n / p ^ (j + 2) : ℕ) : ℝ)) * Real.log p else 0 := by
  rfl

private lemma div_pow_add_two_eq_zero_of_not_mem {n p j : ℕ} (hp : 1 < p)
    (hj : j ∉ Finset.range (Nat.log p n + 1 - 2)) :
    ((n / p ^ (j + 2) : ℕ) : ℝ) = 0 := by
  rw [Finset.mem_range, not_lt] at hj
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hlt : Nat.log p n < j + 2 := by omega
    have hpow : n < p ^ (j + 2) := Nat.lt_pow_of_log_lt hp hlt
    simp [Nat.div_eq_zero_iff.mpr (Or.inr hpow)]

/-- For $p > 1$, the inner series $\sum_{j=0}^\infty \lfloor n / p^{j + 2} \rfloor$ has finite
support and is therefore summable. -/
theorem summable_div_pow_add_two {n p : ℕ} (hp : 1 < p) :
    Summable (fun j : ℕ ↦ ((n / p ^ (j + 2) : ℕ) : ℝ)) :=
  summable_of_ne_finset_zero (s := Finset.range (Nat.log p n + 1 - 2)) fun _ hj ↦
    div_pow_add_two_eq_zero_of_not_mem hp hj

/-- For $p > 1$, the inner series $\sum_{j=0}^\infty \lfloor n / p^{j + 2} \rfloor$ reduces to the
finite sum $\sum_{i=2}^{\lfloor \log_p n \rfloor} \lfloor n / p^i \rfloor$. -/
theorem tsum_div_pow_add_two {n p : ℕ} (hp : 1 < p) :
    (∑' j : ℕ, ((n / p ^ (j + 2) : ℕ) : ℝ)) =
      ∑ i ∈ Finset.Ico 2 (Nat.log p n + 1), ((n / p ^ i : ℕ) : ℝ) := by
  rw [tsum_eq_sum (s := Finset.range (Nat.log p n + 1 - 2))
    (fun _ hj ↦ div_pow_add_two_eq_zero_of_not_mem hp hj), Finset.sum_Ico_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [add_comm 2 j]

private lemma primeHigherPowTerm_eq_zero_of_not_mem {n p : ℕ}
    (hp : p ∉ Nat.primesLE (Nat.sqrt n)) :
    (if p.Prime then (∑' j : ℕ, ((n / p ^ (j + 2) : ℕ) : ℝ)) * Real.log p else 0) = 0 := by
  split_ifs with hpp
  · rw [Nat.mem_primesLE] at hp
    have hgt : Nat.sqrt n < p := lt_of_not_ge fun hle ↦ hp ⟨hle, hpp⟩
    have hn_lt_sq : n < p ^ 2 := Nat.sqrt_lt'.mp hgt
    have hzero : ∀ j : ℕ, ((n / p ^ (j + 2) : ℕ) : ℝ) = 0 := by
      intro j
      have hpow : p ^ 2 ≤ p ^ (j + 2) := Nat.pow_le_pow_right hpp.pos (by omega)
      simp [Nat.div_eq_zero_iff.mpr (Or.inr (hn_lt_sq.trans_le hpow))]
    simp [hzero]
  · rfl

/-- The outer prime series defining `primeHigherPowSum n` has finite support and is summable. -/
theorem summable_primeHigherPowTerm (n : ℕ) :
    Summable (fun p : ℕ ↦
      if p.Prime then (∑' j : ℕ, ((n / p ^ (j + 2) : ℕ) : ℝ)) * Real.log p else 0) :=
  summable_of_ne_finset_zero (s := Nat.primesLE (Nat.sqrt n)) fun _ hp ↦
    primeHigherPowTerm_eq_zero_of_not_mem hp

/-- Finite-sum evaluation of `primeHigherPowSum n` over primes $p \le \lfloor \sqrt{n} \rfloor$ and
exponents $2 \le i \le \lfloor \log_p n \rfloor$. -/
theorem primeHigherPowSum_eq_sum (n : ℕ) :
    primeHigherPowSum n =
      ∑ p ∈ Nat.primesLE (Nat.sqrt n),
        (∑ i ∈ Finset.Ico 2 (Nat.log p n + 1), ((n / p ^ i : ℕ) : ℝ)) * Real.log p := by
  rw [primeHigherPowSum_def, tsum_eq_sum (s := Nat.primesLE (Nat.sqrt n))
    (fun _ hp ↦ primeHigherPowTerm_eq_zero_of_not_mem hp)]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hpp : p.Prime := Nat.prime_of_mem_primesLE hp
  simp only [hpp, ↓reduceIte, tsum_div_pow_add_two hpp.one_lt]

/-- For natural numbers $n$ and $k$, the floor $\lfloor n / k + 1 \rfloor$ in $\mathbb{R}$ agrees
with integer quotient $n / k + 1$ in $\mathbb{N}$. -/
@[simp]
theorem natFloor_div_add_one (n k : ℕ) : ⌊(n : ℝ) / k + 1⌋₊ = n / k + 1 := by
  rw [Nat.floor_add_one (by positivity), Nat.floor_div_eq_div]

/-- The logarithmic prime-floor sum
$\mathcal{S}(n) = \sum_{\substack{1 \le k \le n \\ \lfloor n/k + 1 \rfloor\text{ prime}}}
\log \lfloor n/k + 1 \rfloor$. -/
noncomputable def primeFloorSum (n : ℕ) : ℝ :=
  ∑ k ∈ (Finset.Icc 1 n).filter (fun k : ℕ ↦ (⌊(n : ℝ) / k + 1⌋₊).Prime),
    Real.log (⌊(n : ℝ) / k + 1⌋₊ : ℝ)

/-- Explicit finite-sum formula for `primeFloorSum`. -/
theorem primeFloorSum_def (n : ℕ) :
    primeFloorSum n =
      ∑ k ∈ (Finset.Icc 1 n).filter (fun k : ℕ ↦ (⌊(n : ℝ) / k + 1⌋₊).Prime),
        Real.log (⌊(n : ℝ) / k + 1⌋₊ : ℝ) := by
  rfl

/-- Lower part $\mathcal{S}_1(n)$ of $\mathcal{S}(n)$, restricted to $1 \le k \le \sqrt{n}$. -/
noncomputable def primeFloorLowerSum (n : ℕ) : ℝ :=
  ∑ k ∈ (Finset.Icc 1 n).filter (fun k : ℕ ↦ (k : ℝ) ≤ Real.sqrt n ∧ (⌊(n : ℝ) / k + 1⌋₊).Prime),
    Real.log (⌊(n : ℝ) / k + 1⌋₊ : ℝ)

/-- Explicit finite-sum formula for `primeFloorLowerSum`. -/
theorem primeFloorLowerSum_def (n : ℕ) :
    primeFloorLowerSum n =
      ∑ k ∈ (Finset.Icc 1 n).filter
          (fun k : ℕ ↦ (k : ℝ) ≤ Real.sqrt n ∧ (⌊(n : ℝ) / k + 1⌋₊).Prime),
        Real.log (⌊(n : ℝ) / k + 1⌋₊ : ℝ) := by
  rfl

/-- Upper part $\mathcal{S}_2(n)$ of $\mathcal{S}(n)$, restricted to $\sqrt{n} < k \le n$. -/
noncomputable def primeFloorUpperSum (n : ℕ) : ℝ :=
  ∑ k ∈ (Finset.Icc 1 n).filter (fun k : ℕ ↦ Real.sqrt n < (k : ℝ) ∧ (⌊(n : ℝ) / k + 1⌋₊).Prime),
    Real.log (⌊(n : ℝ) / k + 1⌋₊ : ℝ)

/-- Explicit finite-sum formula for `primeFloorUpperSum`. -/
theorem primeFloorUpperSum_def (n : ℕ) :
    primeFloorUpperSum n =
      ∑ k ∈ (Finset.Icc 1 n).filter
          (fun k : ℕ ↦ Real.sqrt n < (k : ℝ) ∧ (⌊(n : ℝ) / k + 1⌋₊).Prime),
        Real.log (⌊(n : ℝ) / k + 1⌋₊ : ℝ) := by
  rfl

/-- Decomposition $\mathcal{S}(n) = \mathcal{S}_1(n) + \mathcal{S}_2(n)$ splitting $k$ at
$\sqrt{n}$. -/
theorem primeFloorSum_eq_add (n : ℕ) :
    primeFloorSum n = primeFloorLowerSum n + primeFloorUpperSum n := by
  classical
  rw [primeFloorSum_def, primeFloorLowerSum_def, primeFloorUpperSum_def]
  let S : Finset ℕ := (Finset.Icc 1 n).filter fun k : ℕ ↦ (⌊(n : ℝ) / k + 1⌋₊).Prime
  have hlow : (Finset.Icc 1 n).filter
        (fun k : ℕ ↦ (k : ℝ) ≤ Real.sqrt n ∧ (⌊(n : ℝ) / k + 1⌋₊).Prime) =
      S.filter (fun k : ℕ ↦ (k : ℝ) ≤ Real.sqrt n) := by
    ext k
    simp only [S, Finset.mem_filter]
    tauto
  have hupp : (Finset.Icc 1 n).filter
        (fun k : ℕ ↦ Real.sqrt n < (k : ℝ) ∧ (⌊(n : ℝ) / k + 1⌋₊).Prime) =
      S.filter (fun k : ℕ ↦ ¬(k : ℝ) ≤ Real.sqrt n) := by
    ext k
    simp only [S, Finset.mem_filter, not_le]
    tauto
  rw [hlow, hupp, Finset.sum_filter_add_sum_filter_not]

/-- The finite set $\mathscr{A}_n$ of prime numbers of the form $\lfloor n / k + 1 \rfloor$ with
$1 \le k \le \sqrt{n}$. -/
noncomputable def primeFloorSet (n : ℕ) : Finset ℕ :=
  ((Finset.Icc 1 ⌊Real.sqrt n⌋₊).image fun k : ℕ ↦ ⌊(n : ℝ) / k + 1⌋₊).filter Nat.Prime

/-- Explicit `Finset` definition of `primeFloorSet`. -/
theorem primeFloorSet_def (n : ℕ) :
    primeFloorSet n =
      ((Finset.Icc 1 ⌊Real.sqrt n⌋₊).image fun k : ℕ ↦ ⌊(n : ℝ) / k + 1⌋₊).filter Nat.Prime := by
  rfl

/-- Membership characterization for $\mathscr{A}_n$: $p \in \mathscr{A}_n$ if and only if $p$ is a
prime of the form $\lfloor n / k + 1 \rfloor$ for some integer $1 \le k \le \sqrt{n}$. -/
@[simp]
theorem mem_primeFloorSet {n p : ℕ} :
    p ∈ primeFloorSet n ↔
      (∃ k : ℕ, 1 ≤ k ∧ (k : ℝ) ≤ Real.sqrt n ∧ ⌊(n : ℝ) / k + 1⌋₊ = p) ∧ p.Prime := by
  rw [primeFloorSet_def, Finset.mem_filter, Finset.mem_image]
  refine and_congr_left' ⟨?_, ?_⟩
  · rintro ⟨k, hk, rfl⟩
    rw [Finset.mem_Icc, Nat.le_floor_iff (Real.sqrt_nonneg n)] at hk
    exact ⟨k, hk.1, hk.2, rfl⟩
  · rintro ⟨k, hk1, hksqrt, rfl⟩
    exact ⟨k, Finset.mem_Icc.mpr ⟨hk1, (Nat.le_floor_iff (Real.sqrt_nonneg n)).mpr hksqrt⟩, rfl⟩

/-- The finite set $\mathscr{A}'_n$ of prime numbers of the form $\lfloor n / k + 1 \rfloor$ with
$1 \le k < \sqrt{n + 1} + 1$. -/
noncomputable def primeFloorNearSet (n : ℕ) : Finset ℕ :=
  (((Finset.Icc 1 (n + 2)).filter fun k : ℕ ↦ (k : ℝ) < Real.sqrt (n + 1) + 1).image
    fun k : ℕ ↦ ⌊(n : ℝ) / k + 1⌋₊).filter Nat.Prime

/-- Explicit `Finset` definition of `primeFloorNearSet`. -/
theorem primeFloorNearSet_def (n : ℕ) :
    primeFloorNearSet n =
      (((Finset.Icc 1 (n + 2)).filter fun k : ℕ ↦ (k : ℝ) < Real.sqrt (n + 1) + 1).image
        fun k : ℕ ↦ ⌊(n : ℝ) / k + 1⌋₊).filter Nat.Prime := by
  rfl

/-- Membership characterization for $\mathscr{A}'_n$: $p \in \mathscr{A}'_n$ if and only if $p$ is a
prime of the form $\lfloor n / k + 1 \rfloor$ for some integer $1 \le k < \sqrt{n + 1} + 1$. -/
@[simp]
theorem mem_primeFloorNearSet {n p : ℕ} :
    p ∈ primeFloorNearSet n ↔
      (∃ k : ℕ, 1 ≤ k ∧ (k : ℝ) < Real.sqrt (n + 1) + 1 ∧ ⌊(n : ℝ) / k + 1⌋₊ = p) ∧ p.Prime := by
  rw [primeFloorNearSet_def, Finset.mem_filter, Finset.mem_image]
  refine and_congr_left' ⟨?_, ?_⟩
  · rintro ⟨k, hk, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_Icc] at hk
    exact ⟨k, hk.1.1, hk.2, rfl⟩
  · rintro ⟨k, hk1, hklt, rfl⟩
    refine ⟨k, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨hk1, ?_⟩, hklt⟩
    have hsqrt_le : Real.sqrt ((n : ℝ) + 1) ≤ (n : ℝ) + 1 :=
      Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [Nat.cast_nonneg (α := ℝ) n]⟩
    have hk_le : (k : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by
      push_cast
      linarith
    exact Nat.cast_le.mp hk_le

/-- Open conjecture (Bedhouche–Farhi, `arXiv:2207.07957v1`) asserting the asymptotic expansion
$\log \sigma_n = n \log n - n + O(\sqrt{n})$ as $n \to \infty$. -/
def SigmaSqrtErrorConjecture : Prop :=
  (fun n : ℕ ↦ Real.log (sigma n) - ((n : ℝ) * Real.log n - n)) =O[Filter.atTop]
    (fun n : ℕ ↦ Real.sqrt n)

/-- Unfolded statement of `SigmaSqrtErrorConjecture`. -/
theorem sigmaSqrtErrorConjecture_def :
    SigmaSqrtErrorConjecture ↔
      (fun n : ℕ ↦ Real.log (sigma n) - ((n : ℝ) * Real.log n - n)) =O[Filter.atTop]
        (fun n : ℕ ↦ Real.sqrt n) := by
  rfl

/-- Equivalence form of `SigmaSqrtErrorConjecture`. -/
@[simp]
theorem sigmaSqrtErrorConjecture_iff :
    SigmaSqrtErrorConjecture ↔
      (fun n : ℕ ↦ Real.log (sigma n) - ((n : ℝ) * Real.log n - n)) =O[Filter.atTop]
        (fun n : ℕ ↦ Real.sqrt n) := by
  rfl

/-- Open conjecture (Bedhouche–Farhi, `arXiv:2207.07957v1`) asserting the existence of constants
$0 < \alpha < \beta$ such that
$\alpha \frac{\sqrt{n}}{\log n} \le \mathrm{Card}\,\mathscr{A}_n \le \beta \frac{\sqrt{n}}{\log n}$
for all sufficiently large $n$. -/
def PrimeFloorCountConjecture : Prop :=
  ∃ α β : ℝ, 0 < α ∧ 0 < β ∧ α < β ∧
    ∀ᶠ n : ℕ in Filter.atTop,
      α * (Real.sqrt n / Real.log n) ≤ (primeFloorSet n).card ∧
        ((primeFloorSet n).card : ℝ) ≤ β * (Real.sqrt n / Real.log n)

/-- Unfolded statement of `PrimeFloorCountConjecture`. -/
theorem primeFloorCountConjecture_def :
    PrimeFloorCountConjecture ↔
      ∃ α β : ℝ, 0 < α ∧ 0 < β ∧ α < β ∧
        ∀ᶠ n : ℕ in Filter.atTop,
          α * (Real.sqrt n / Real.log n) ≤ (primeFloorSet n).card ∧
            ((primeFloorSet n).card : ℝ) ≤ β * (Real.sqrt n / Real.log n) := by
  rfl

/-- Equivalence form of `PrimeFloorCountConjecture`. -/
@[simp]
theorem primeFloorCountConjecture_iff :
    PrimeFloorCountConjecture ↔
      ∃ α β : ℝ, 0 < α ∧ 0 < β ∧ α < β ∧
        ∀ᶠ n : ℕ in Filter.atTop,
          α * (Real.sqrt n / Real.log n) ≤ (primeFloorSet n).card ∧
            ((primeFloorSet n).card : ℝ) ≤ β * (Real.sqrt n / Real.log n) := by
  rfl

end Papers.arxiv_2207_07957

end
