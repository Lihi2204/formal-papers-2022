module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon R. Blackburn, Jessica Claridge, "The
   Capacity of a Finite Field Matrix Channel", arXiv:2210.14100,
   https://arxiv.org/abs/2210.14100, DOI: https://doi.org/10.1109/tit.2025.3536077. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomialBounds
public import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card

/-!
# Gaussian Binomial Bounds, Uniform Vector Spans, and Subspace Intersection Counts

This module formalizes the prime-power filter infrastructure on `{q : ℕ // IsPrimePow q}`,
canonical finite fields `PrimePowField q`, two-sided Gaussian $q$-binomial bounds (together with
boundary counterexamples and sharp interior repairs), uniform vector span-dimension probabilities,
and subspace intersection count asymptotics from Simon R. Blackburn and Jessica Claridge, *The
Capacity of a Finite Field Matrix Channel* (`arXiv:2210.14100`).

## Main declarations

- `instInhabitedPrimePow`, `instNoMaxOrderPrimePow`, `instInfinitePrimePow`,
  `instNeBotAtTopPrimePow`, `tendsto_primePow_atTop`: prime-power subtype order/filter instances
  and divergence to $+\infty$.
- `PrimePowField`, `instFieldPrimePowField`, `instFintypePrimePowField`,
  `instDecidableEqPrimePowField`, `natCard_primePowField`, `card_primePowField`: canonical finite
  field of cardinality $q$ for every prime power $q$.
- `qBinomRatio`, `qBinomRatio_def`, `eulerQProd`, `eulerQProd_def`, `eulerQProd_succ`,
  `eulerQProd_eq_prod_sub`, `eulerQProd_pos`, `eulerQProd_le_one`,
  `qBinom_eq_qBinomRatio_mul_pow`, `qBinomRatio_eq_prod_div_eulerQProd`, `qBinomRatio_eq_prod`,
  `one_fourth_lt_eulerQProd`, `inv_eulerQProd_lt_four`: normalized Gaussian $q$-binomial ratio
  $f(q)$, finite Euler product $\prod_{j=1}^b (1 - q^{-j})$, and universal $1/4$ and $4$ bounds.
- `pow_le_qBinom`, `one_le_qBinomRatio`, `qBinomRatio_le_inv_eulerQProd`, `qBinomRatio_lt_four`,
  `qBinom_lt_four_mul_pow`, `qBinom_lt_pow_add_logb_four`, `qBinom_le_pow_add_logb_four`,
  `le_logb_qBinom`, `logb_qBinom_lt_add_logb_four`, `logb_qBinom_le_add_logb_four`: valid
  non-strict and upper strict Gaussian binomial inequalities across all $0 \le b \le a$.
- `qBinomRatio_lt_inv_eulerQProd`, `one_lt_qBinomRatio`, `pow_lt_qBinom`, `lt_logb_qBinom`,
  `lem_qbinom_repaired_real`, `lem_qbinom_repaired`, `eqn_general_qbinomial_repaired`,
  `eqn_general_qbinomial_le`, `not_lem_qbinom_strict_at_zero`, `not_lem_qbinom_strict_at_self`:
  sharp repaired strict inequalities on $0 < b < a$ and compiling boundary counterexamples at
  $b = 0$ and $b = a$.
- `tendsto_qBinomRatio_atTop`, `tendsto_qBinom_div_pow_atTop`, `tendsto_logb_qBinom_atTop`,
  `tendsto_qBinom_div_pow_primePow`, `tendsto_logb_qBinom_primePow`, `tendsto_eulerQProd_atTop`:
  large-$q$ asymptotics of Gaussian binomial coefficients and their base-$q$ logarithms.
- `probSpanDimEqMin`, `probSpanDimEqMin_def`, `probSpanDimEqMin_eq_card_div`,
  `probSpanDimEqMin_le_one`, `probSpanDimEqMin_eq_prod_of_le`, `probSpanDimEqMin_self_le`,
  `prod_le_probSpanDimEqMin`, `probSpanDimEqMin_self`, `one_fourth_lt_probSpanDimEqMin_self`,
  `one_fourth_lt_probSpanDimEqMin_of_le`, `tendsto_probSpanDimEqMin_primePow`: uniform random
  vector span-dimension probability, exact product formula, universal lower bound, and
  $q \to \infty$ limit.
- `qBinom_sub_mul_pow_div_qBinom`, `qBinom_add_sub_mul_pow_div_qBinom`,
  `tendsto_subspace_count_of_add_le`, `tendsto_subspace_count_of_le_add`, `cor_subspace_count`:
  exact ratio identities and large-$q$ asymptotics for subspace intersection counts.

## Source correspondence

- `main.tex`:
  - : `PrimePowField`, `tendsto_primePow_atTop`.
  - , , ,
    : `qBinomRatio`, `eulerQProd`, `qBinom_eq_qBinomRatio_mul_pow`,
    `qBinomRatio_eq_prod`, `one_fourth_lt_eulerQProd`, `inv_eulerQProd_lt_four`,
    `pow_le_qBinom`, `qBinom_le_pow_add_logb_four`, `lem_qbinom_repaired`,
    `eqn_general_qbinomial_repaired`, `eqn_general_qbinomial_le`,
    `not_lem_qbinom_strict_at_zero`, `not_lem_qbinom_strict_at_self`,
    `tendsto_qBinom_div_pow_primePow`, `tendsto_logb_qBinom_primePow`.
  - : `probSpanDimEqMin`, `probSpanDimEqMin_eq_prod_of_le`,
    `prod_le_probSpanDimEqMin`, `probSpanDimEqMin_self`, `one_fourth_lt_probSpanDimEqMin_self`,
    `tendsto_probSpanDimEqMin_primePow`.
  - : `qBinom_sub_mul_pow_div_qBinom`,
    `qBinom_add_sub_mul_pow_div_qBinom`, `tendsto_subspace_count_of_add_le`,
    `tendsto_subspace_count_of_le_add`, `cor_subspace_count`.

## Formalization Notes

- **Boundary strictness in  (`main.tex`,
  lines 244--260)**:
   states for all non-negative integers $a, b$ with $b \le a$ and any
  non-trivial prime power $q$ that
  $1 < f(q) < \bigl(\prod_{j=1}^b (1 - q^{-j})\bigr)^{-1} < 4$ and
  $q^{(a-b)b} < \binom{a}{b}_q \le q^{(a-b)b + \log_q 4}$. At
  $b = 0$, $\binom{a}{0}_q = 1 = q^{(a-0)\cdot 0}$, $f(q) = 1$, and
  $\prod_{j=1}^0 (1 - q^{-j}) = 1$, so $1 < f(q)$,
  $f(q) < \bigl(\prod_{j=1}^b (1 - q^{-j})\bigr)^{-1}$, and $q^{(a-b)b} < \binom{a}{b}_q$ all
  evaluate to $1 < 1$ (`not_lem_qbinom_strict_at_zero`). At $b = a \ge 1$,
  $\binom{a}{a}_q = 1 = q^{(a-a)a}$ and $f(q) = 1$, so $1 < f(q)$ and
  $q^{(a-a)a} < \binom{a}{a}_q$ fail while $f(q) < \bigl(\prod_{j=1}^a (1 - q^{-j})\bigr)^{-1}$
  holds (`not_lem_qbinom_strict_at_self`). All non-strict bounds hold across $0 \le b \le a$
  (`eqn_general_qbinomial_le`), the upper product strictness holds for $0 < b \le a$
  (`qBinomRatio_lt_inv_eulerQProd`), and the full strict chain holds on $0 < b < a$
  (`lem_qbinom_repaired`, `eqn_general_qbinomial_repaired`).
-/

public section

namespace Papers.arxiv_2210_14100

open Filter Topology
open scoped BigOperators ENNReal

/-! ### 1. Prime-Power Filter and Canonical Finite Field -/

section PrimePowField

private lemma one_lt_val (q : {q : ℕ // IsPrimePow q}) : (1 : ℝ) < (q.1 : ℝ) := by
  exact_mod_cast q.2.one_lt

/-- The subtype of natural-number prime powers is inhabited, witnessed by $2$. -/
scoped instance instInhabitedPrimePow : Inhabited {q : ℕ // IsPrimePow q} :=
  ⟨⟨2, Nat.prime_two.isPrimePow⟩⟩

/-- There is no largest prime power in $\mathbb{N}$. -/
scoped instance instNoMaxOrderPrimePow : NoMaxOrder {q : ℕ // IsPrimePow q} :=
  ⟨fun q ↦ let ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (q.1 + 1)
    ⟨⟨p, hp_prime.isPrimePow⟩, hp_ge⟩⟩

/-- The subtype `{q : ℕ // IsPrimePow q}` of prime powers is infinite. -/
scoped instance instInfinitePrimePow : Infinite {q : ℕ // IsPrimePow q} := NoMaxOrder.infinite

/-- The `Filter.atTop` filter on `{q : ℕ // IsPrimePow q}` is nontrivial. -/
scoped instance instNeBotAtTopPrimePow :
    Filter.NeBot (Filter.atTop : Filter {q : ℕ // IsPrimePow q}) :=
  Filter.atTop_neBot

/-- Along the directed filter of prime powers $q \to \infty$, $(q : \mathbb{R}) \to +\infty$. -/
theorem tendsto_primePow_atTop :
    Filter.Tendsto (fun q : {q : ℕ // IsPrimePow q} ↦ (q.1 : ℝ)) Filter.atTop Filter.atTop := by
  refine tendsto_natCast_atTop_atTop.comp (Filter.tendsto_atTop_atTop.mpr fun b ↦ ?_)
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes b
  exact ⟨⟨p, hp_prime.isPrimePow⟩, fun q hq ↦ hp_ge.trans hq⟩

/-- Canonical finite field $\mathbb{F}_q$ of cardinality $q$ associated to a prime power
$q = p^k \in \mathbb{N}$, realized as `GaloisField p k` for $p = \mathrm{minFac}(q)$ and
$k = \lfloor \log_p q \rfloor$. -/
@[expose] def PrimePowField (q : {q : ℕ // IsPrimePow q}) : Type :=
  @GaloisField q.1.minFac ⟨Nat.minFac_prime q.2.ne_one⟩ (Nat.log q.1.minFac q.1)

/-- Canonical field structure on `PrimePowField q`. -/
noncomputable instance instFieldPrimePowField (q : {q : ℕ // IsPrimePow q}) :
    Field (PrimePowField q) := by
  have hF : Fact q.1.minFac.Prime := ⟨Nat.minFac_prime q.2.ne_one⟩
  exact inferInstanceAs (Field (GaloisField q.1.minFac (Nat.log q.1.minFac q.1)))

/-- Canonical `Fintype` structure on `PrimePowField q`. -/
noncomputable instance instFintypePrimePowField (q : {q : ℕ // IsPrimePow q}) :
    Fintype (PrimePowField q) := by
  have hF : Fact q.1.minFac.Prime := ⟨Nat.minFac_prime q.2.ne_one⟩
  exact Fintype.ofFinite (GaloisField q.1.minFac (Nat.log q.1.minFac q.1))

/-- Classical `DecidableEq` structure on `PrimePowField q`. -/
noncomputable instance instDecidableEqPrimePowField (q : {q : ℕ // IsPrimePow q}) :
    DecidableEq (PrimePowField q) :=
  Classical.decEq _

/-- The `Nat.card` of `PrimePowField q` is $q$. -/
theorem natCard_primePowField (q : {q : ℕ // IsPrimePow q}) :
    Nat.card (PrimePowField q) = q.1 := by
  obtain ⟨p, k, hp, hk, hpk⟩ := (isPrimePow_nat_iff q.1).mp q.2
  have hp_eq : q.1.minFac = p := by rw [← hpk, hp.pow_minFac hk.ne']
  have hk_eq : Nat.log q.1.minFac q.1 = k := by rw [hp_eq, ← hpk, Nat.log_pow hp.one_lt]
  have hcard := @GaloisField.card q.1.minFac ⟨Nat.minFac_prime q.2.ne_one⟩
    (Nat.log q.1.minFac q.1) (by omega)
  change Nat.card (@GaloisField q.1.minFac ⟨Nat.minFac_prime q.2.ne_one⟩
    (Nat.log q.1.minFac q.1)) = q.1
  rw [hcard, hk_eq, hp_eq, hpk]

/-- The `Fintype.card` of `PrimePowField q` is $q$. -/
@[simp]
theorem card_primePowField (q : {q : ℕ // IsPrimePow q}) :
    Fintype.card (PrimePowField q) = q.1 := by
  rw [← Nat.card_eq_fintype_card, natCard_primePowField]

end PrimePowField

/-! ### 2. Gaussian Binomial Ratio, Finite Euler Product, Bounds, and Errata -/

section GaussianBinomialPreliminaries

/-- Normalized Gaussian $q$-binomial ratio $f(q) = \binom{a}{b}_q / q^{(a-b)b}$ over
$\mathbb{R}$. -/
noncomputable def qBinomRatio (a b : ℕ) (q : ℝ) : ℝ := qBinom q a b / q ^ ((a - b) * b)

/-- Definitional unfolding of `qBinomRatio`. -/
theorem qBinomRatio_def (a b : ℕ) (q : ℝ) :
    qBinomRatio a b q = qBinom q a b / q ^ ((a - b) * b) := by rfl

/-- At $b = 0$, the normalized Gaussian $q$-binomial ratio equals $1$. -/
@[simp, grind =]
theorem qBinomRatio_zero_right (a : ℕ) (q : ℝ) : qBinomRatio a 0 q = 1 := by simp [qBinomRatio_def]

/-- At $b = a$, the normalized Gaussian $q$-binomial ratio equals $1$. -/
@[simp, grind =]
theorem qBinomRatio_self (a : ℕ) (q : ℝ) : qBinomRatio a a q = 1 := by simp [qBinomRatio_def]

/-- Finite Euler $q$-product $\prod_{j=1}^b (1 - q^{-j}) = \prod_{j=0}^{b-1} (1 - q^{-(j+1)})$. -/
noncomputable def eulerQProd (b : ℕ) (q : ℝ) : ℝ := ∏ j ∈ Finset.range b, (1 - q⁻¹ ^ (j + 1))

/-- Definitional unfolding of `eulerQProd`. -/
theorem eulerQProd_def (b : ℕ) (q : ℝ) :
    eulerQProd b q = ∏ j ∈ Finset.range b, (1 - q⁻¹ ^ (j + 1)) := by rfl

/-- At $b = 0$, the empty Euler $q$-product equals $1$. -/
@[simp, grind =]
theorem eulerQProd_zero (q : ℝ) : eulerQProd 0 q = 1 := by simp [eulerQProd_def]

/-- Step recurrence $\mathrm{eulerQProd}(b + 1, q) = \mathrm{eulerQProd}(b, q) (1 - q^{-(b+1)})$. -/
theorem eulerQProd_succ (b : ℕ) (q : ℝ) :
    eulerQProd (b + 1) q = eulerQProd b q * (1 - q⁻¹ ^ (b + 1)) := by
  rw [eulerQProd_def, Finset.prod_range_succ, ← eulerQProd_def]

/-- Index-reversed form of the finite Euler product:
$\prod_{j=1}^b (1 - q^{-j}) = \prod_{i=0}^{b-1} (1 - q^{-(b-i)})$. -/
theorem eulerQProd_eq_prod_sub (b : ℕ) (q : ℝ) :
    eulerQProd b q = ∏ i ∈ Finset.range b, (1 - q⁻¹ ^ (b - i)) := by
  rw [eulerQProd_def, ← Finset.prod_range_reflect (fun i ↦ 1 - q⁻¹ ^ (b - i)) b]
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  have hj' : j < b := Finset.mem_range.mp hj
  congr 2; omega

private lemma one_sub_inv_pow_pos_of_pos {q : ℝ} (hq : 1 < q) {m : ℕ} (hm : 0 < m) :
    0 < 1 - q⁻¹ ^ m :=
  sub_pos.mpr (pow_lt_one₀ (inv_pos.mpr (zero_lt_one.trans hq)).le
    (inv_lt_one_of_one_lt₀ hq) hm.ne')

/-- For every real $q > 1$ and $b \in \mathbb{N}$, `eulerQProd b q` is strictly positive. -/
theorem eulerQProd_pos (b : ℕ) {q : ℝ} (hq : 1 < q) : 0 < eulerQProd b q := by
  rw [eulerQProd_def]
  exact Finset.prod_pos fun j _ ↦ one_sub_inv_pow_pos_of_pos hq (Nat.succ_pos j)

/-- For every real $q > 1$ and $b \in \mathbb{N}$, `eulerQProd b q ≤ 1`. -/
theorem eulerQProd_le_one (b : ℕ) {q : ℝ} (hq : 1 < q) : eulerQProd b q ≤ 1 := by
  have hinv : 0 ≤ q⁻¹ := (inv_pos.mpr (zero_lt_one.trans hq)).le
  rw [eulerQProd_def]
  exact Finset.prod_le_one₀ (fun j _ ↦ (one_sub_inv_pow_pos_of_pos hq (Nat.succ_pos j)).le)
    fun j _ ↦ by linarith [pow_nonneg hinv (j + 1)]

/-- Multiplicative factorization $\binom{a}{b}_q = f(q) \, q^{(a-b)b}$ for $q > 1$. -/
theorem qBinom_eq_qBinomRatio_mul_pow {a b : ℕ} {q : ℝ} (hq : 1 < q) :
    qBinom q a b = qBinomRatio a b q * q ^ ((a - b) * b) := by
  rw [qBinomRatio_def, div_mul_cancel₀ _ (pow_pos (zero_lt_one.trans hq) _).ne']

/-- Quotient representation of `qBinomRatio`:
$f(q) = \bigl(\prod_{i=0}^{b-1} (1 - q^{-(a-i)})\bigr) / \mathrm{eulerQProd}(b, q)$. -/
theorem qBinomRatio_eq_prod_div_eulerQProd {a b : ℕ} {q : ℝ} (hb : b ≤ a) (hq : 1 < q) :
    qBinomRatio a b q = (∏ i ∈ Finset.range b, (1 - q⁻¹ ^ (a - i))) / eulerQProd b q := by
  have hpow_ne : q ^ ((a - b) * b) ≠ 0 := (pow_pos (zero_lt_one.trans hq) _).ne'
  rw [qBinomRatio_def, qBinom_eq_pow_mul_prod_div_prod hq hb, mul_comm b (a - b), ← eulerQProd_def]
  field_simp [hpow_ne, (eulerQProd_pos b hq).ne']

/-- Product formula for the normalized Gaussian $q$-binomial ratio for $b \le a$ and $q > 1$:
$f(q) = \prod_{i=0}^{b-1} \frac{1 - q^{-(a-i)}}{1 - q^{-(b-i)}}$. -/
theorem qBinomRatio_eq_prod {a b : ℕ} {q : ℝ} (hb : b ≤ a) (hq : 1 < q) :
    qBinomRatio a b q = ∏ i ∈ Finset.range b, ((1 - q⁻¹ ^ (a - i)) / (1 - q⁻¹ ^ (b - i))) := by
  rw [qBinomRatio_eq_prod_div_eulerQProd hb hq, eulerQProd_eq_prod_sub, Finset.prod_div_distrib]

private lemma eulerQProd_two_ge : ∀ b : ℕ, (1 / 4 : ℝ) + (1 / 2 : ℝ) ^ (b + 1) ≤ eulerQProd b 2
  | 0 => by rw [eulerQProd_zero]; norm_num
  | 1 => by rw [eulerQProd_succ, eulerQProd_zero]; norm_num
  | n + 2 => by
    have ih := eulerQProd_two_ge (n + 1)
    rw [eulerQProd_succ]
    set x : ℝ := (1 / 2 : ℝ) ^ (n + 2)
    have hx_pos : 0 < x := by positivity
    have hx_le : x ≤ 1 / 4 := by
      have h1 : (1 / 2 : ℝ) ^ (n + 2) ≤ (1 / 2 : ℝ) ^ 2 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      linarith [show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num]
    have hfac : 1 - (2 : ℝ)⁻¹ ^ (n + 2) = 1 - x := by simp [x, one_div]
    have hnext : (1 / 2 : ℝ) ^ (n + 3) = x / 2 := by simp [x, pow_succ]; ring
    rw [hfac, hnext]
    nlinarith [mul_le_mul_of_nonneg_right ih (by linarith : 0 ≤ 1 - x)]

private lemma eulerQProd_mono_right (b : ℕ) {q₁ q₂ : ℝ} (hq₁ : 1 ≤ q₁) (hle : q₁ ≤ q₂) :
    eulerQProd b q₁ ≤ eulerQProd b q₂ := by
  have hq₁_pos : 0 < q₁ := zero_lt_one.trans_le hq₁
  have hq₂_pos : 0 < q₂ := hq₁_pos.trans_le hle
  rw [eulerQProd_def, eulerQProd_def]
  refine Finset.prod_le_prod₀ (fun j _ ↦ ?_) fun j _ ↦ ?_
  · linarith [pow_le_one₀ (inv_pos.mpr hq₁_pos).le (inv_le_one_of_one_le₀ hq₁) (n := j + 1)]
  · linarith [pow_le_pow_left₀ (inv_pos.mpr hq₂_pos).le (inv_anti₀ hq₁_pos hle) (j + 1)]

/-- Universal lower bound on the finite Euler $q$-product: for every $b \in \mathbb{N}$ and every
real $q \ge 2$, $1/4 < \prod_{j=1}^b (1 - q^{-j})$. -/
theorem one_fourth_lt_eulerQProd {b : ℕ} {q : ℝ} (hq : 2 ≤ q) : (1 / 4 : ℝ) < eulerQProd b q := by
  have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ (b + 1) := by positivity
  exact (lt_add_of_pos_right _ hpos).trans_le
    ((eulerQProd_two_ge b).trans (eulerQProd_mono_right b (by norm_num) hq))

/-- Universal upper bound on the reciprocal finite Euler $q$-product: for every $b \in \mathbb{N}$
and every real $q \ge 2$, $\bigl(\prod_{j=1}^b (1 - q^{-j})\bigr)^{-1} < 4$. -/
theorem inv_eulerQProd_lt_four {b : ℕ} {q : ℝ} (hq : 2 ≤ q) : (eulerQProd b q)⁻¹ < 4 := by
  have hinv := inv_strictAnti₀ (by norm_num : (0 : ℝ) < 1 / 4)
    (one_fourth_lt_eulerQProd (b := b) hq)
  norm_num at hinv; exact hinv

/-- For $b \le a$ and real $q > 1$, $q^{(a-b)b} \le \binom{a}{b}_q$. -/
theorem pow_le_qBinom {a b : ℕ} {q : ℝ} (hb : b ≤ a) (hq : 1 < q) :
    q ^ ((a - b) * b) ≤ qBinom q a b := by
  rw [mul_comm]; exact pow_mul_sub_le_qBinom hq hb

/-- Non-strict lower bound $1 \le f(q)$ for all $b \le a$ and real $q > 1$. -/
theorem one_le_qBinomRatio {a b : ℕ} {q : ℝ} (hb : b ≤ a) (hq : 1 < q) :
    1 ≤ qBinomRatio a b q := by
  rw [qBinomRatio_def, one_le_div (pow_pos (zero_lt_one.trans hq) _)]; exact pow_le_qBinom hb hq

/-- Non-strict upper bound $f(q) \le \bigl(\prod_{j=1}^b (1 - q^{-j})\bigr)^{-1}$ for all $b \le a$
and real $q > 1$. -/
theorem qBinomRatio_le_inv_eulerQProd {a b : ℕ} {q : ℝ} (hb : b ≤ a) (hq : 1 < q) :
    qBinomRatio a b q ≤ (eulerQProd b q)⁻¹ := by
  have hinv : 0 ≤ q⁻¹ := (inv_pos.mpr (zero_lt_one.trans hq)).le
  rw [qBinomRatio_eq_prod_div_eulerQProd hb hq, div_eq_mul_inv]
  have hprod : ∏ i ∈ Finset.range b, (1 - q⁻¹ ^ (a - i)) ≤ 1 :=
    Finset.prod_le_one₀ (fun i hi ↦ (one_sub_inv_pow_pos_of_pos hq
      (by have := Finset.mem_range.mp hi; omega)).le)
      fun i _ ↦ by linarith [pow_nonneg hinv (a - i)]
  simpa using mul_le_mul_of_nonneg_right hprod (inv_pos.mpr (eulerQProd_pos b hq)).le

/-- Strict upper bound $f(q) < \bigl(\prod_{j=1}^b (1 - q^{-j})\bigr)^{-1}$ whenever $0 < b \le a$
and $q > 1$. -/
theorem qBinomRatio_lt_inv_eulerQProd {a b : ℕ} {q : ℝ}
    (hb0 : 0 < b) (hb : b ≤ a) (hq : 1 < q) :
    qBinomRatio a b q < (eulerQProd b q)⁻¹ := by
  have hinv_pos : 0 < q⁻¹ := inv_pos.mpr (zero_lt_one.trans hq)
  rw [qBinomRatio_eq_prod_div_eulerQProd hb hq, div_lt_iff₀ (eulerQProd_pos b hq),
    inv_mul_cancel₀ (eulerQProd_pos b hq).ne']
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb0.ne'
  rw [Finset.prod_range_succ']
  have htail : ∏ i ∈ Finset.range k, (1 - q⁻¹ ^ (a - (i + 1))) ≤ 1 :=
    Finset.prod_le_one₀ (fun i hi ↦ (one_sub_inv_pow_pos_of_pos hq
      (by have := Finset.mem_range.mp hi; omega)).le)
      fun i _ ↦ by linarith [pow_nonneg hinv_pos.le (a - (i + 1))]
  have hhead_pos : 0 < 1 - q⁻¹ ^ (a - 0) := one_sub_inv_pow_pos_of_pos hq (by omega)
  have hhead_lt : 1 - q⁻¹ ^ (a - 0) < 1 := by simpa using pow_pos hinv_pos a
  exact (mul_le_mul_of_nonneg_right htail hhead_pos.le).trans_lt (by linarith)

/-- Strict lower bound $1 < f(q)$ on the interior domain $0 < b < a$ for real $q > 1$. -/
theorem one_lt_qBinomRatio {a b : ℕ} {q : ℝ} (hb0 : 0 < b) (hba : b < a) (hq : 1 < q) :
    1 < qBinomRatio a b q := by
  have hinv_pos : 0 < q⁻¹ := inv_pos.mpr (zero_lt_one.trans hq)
  have hinv_lt : q⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq
  rw [qBinomRatio_eq_prod hba.le hq]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb0.ne'
  rw [Finset.prod_range_succ']
  have htail : 1 ≤ ∏ i ∈ Finset.range k,
      ((1 - q⁻¹ ^ (a - (i + 1))) / (1 - q⁻¹ ^ (k + 1 - (i + 1)))) := by
    conv_lhs => rw [← Finset.prod_const_one (s := Finset.range k)]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ zero_le_one) fun i hi ↦ ?_
    have hik : i < k := Finset.mem_range.mp hi
    rw [one_le_div (one_sub_inv_pow_pos_of_pos hq (by omega))]
    linarith [pow_le_pow_of_le_one hinv_pos.le hinv_lt.le
      (by omega : k + 1 - (i + 1) ≤ a - (i + 1))]
  refine one_lt_mul_of_le_of_lt htail ?_
  simp only [Nat.sub_zero]
  rw [one_lt_div (one_sub_inv_pow_pos_of_pos hq (Nat.succ_pos k))]
  linarith [pow_lt_pow_right_of_lt_one₀ hinv_pos hinv_lt hba]

/-- Strict lower bound $q^{(a-b)b} < \binom{a}{b}_q$ on the interior domain $0 < b < a$ for
$q > 1$. -/
theorem pow_lt_qBinom {a b : ℕ} {q : ℝ} (hb0 : 0 < b) (hba : b < a) (hq : 1 < q) :
    q ^ ((a - b) * b) < qBinom q a b := by
  rw [qBinom_eq_qBinomRatio_mul_pow hq]
  exact lt_mul_of_one_lt_left (pow_pos (zero_lt_one.trans hq) _) (one_lt_qBinomRatio hb0 hba hq)

/-- Strict upper bound $f(q) < 4$ for all $b \le a$ and real $q \ge 2$. -/
theorem qBinomRatio_lt_four {a b : ℕ} {q : ℝ} (hb : b ≤ a) (hq : 2 ≤ q) : qBinomRatio a b q < 4 :=
  (qBinomRatio_le_inv_eulerQProd hb (by linarith)).trans_lt (inv_eulerQProd_lt_four hq)

/-- Strict upper bound $\binom{a}{b}_q < 4 \, q^{(a-b)b}$ for all $b \le a$ and real $q \ge 2$. -/
theorem qBinom_lt_four_mul_pow {a b : ℕ} {q : ℝ} (hb : b ≤ a) (hq : 2 ≤ q) :
    qBinom q a b < 4 * q ^ ((a - b) * b) := by
  rw [qBinom_eq_qBinomRatio_mul_pow (by linarith : 1 < q)]
  exact mul_lt_mul_of_pos_right (qBinomRatio_lt_four hb hq) (pow_pos (by linarith) _)

/-- Strict upper bound $\binom{a}{b}_q < q^{(a-b)b + \log_q 4}$ for all $b \le a$ and real
$q \ge 2$. -/
theorem qBinom_lt_pow_add_logb_four {a b : ℕ} {q : ℝ} (hb : b ≤ a) (hq : 2 ≤ q) :
    qBinom q a b < q ^ (((a - b) * b : ℝ) + Real.logb q 4) := by
  have hcast : (((a - b) * b : ℕ) : ℝ) = ((a - b) * b : ℝ) := by rw [Nat.cast_mul, Nat.cast_sub hb]
  rw [← hcast, Real.rpow_add (by linarith), Real.rpow_natCast,
    Real.rpow_logb (by linarith) (by linarith) (by norm_num : (0 : ℝ) < 4), mul_comm]
  exact qBinom_lt_four_mul_pow hb hq

/-- Non-strict upper bound $\binom{a}{b}_q \le q^{(a-b)b + \log_q 4}$ for all $b \le a$ and real
$q \ge 2$. -/
theorem qBinom_le_pow_add_logb_four {a b : ℕ} {q : ℝ} (hb : b ≤ a) (hq : 2 ≤ q) :
    qBinom q a b ≤ q ^ (((a - b) * b : ℝ) + Real.logb q 4) :=
  (qBinom_lt_pow_add_logb_four hb hq).le

/-- Non-strict logarithmic lower bound $(a - b)b \le \log_q \binom{a}{b}_q$ for $b \le a$ and
$q > 1$. -/
theorem le_logb_qBinom {a b : ℕ} {q : ℝ} (hb : b ≤ a) (hq : 1 < q) :
    ((a - b) * b : ℝ) ≤ Real.logb q (qBinom q a b) := by
  have hcast : ((a - b) * b : ℝ) = (((a - b) * b : ℕ) : ℝ) := by rw [Nat.cast_mul, Nat.cast_sub hb]
  have hlog : ((a - b) * b : ℝ) = Real.logb q (q ^ ((a - b) * b)) := by
    rw [hcast, Real.logb_pow, Real.logb_self_eq_one hq, mul_one]
  rw [hlog]
  exact Real.logb_le_logb_of_le hq (pow_pos (zero_lt_one.trans hq) _) (pow_le_qBinom hb hq)

/-- Strict logarithmic lower bound $(a - b)b < \log_q \binom{a}{b}_q$ on the interior domain
$0 < b < a$ for $q > 1$. -/
theorem lt_logb_qBinom {a b : ℕ} {q : ℝ} (hb0 : 0 < b) (hba : b < a) (hq : 1 < q) :
    ((a - b) * b : ℝ) < Real.logb q (qBinom q a b) := by
  have hqpos : 0 < q := zero_lt_one.trans hq
  have hcast : ((a - b) * b : ℝ) = (((a - b) * b : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_sub hba.le]
  have hlog : ((a - b) * b : ℝ) = Real.logb q (q ^ ((a - b) * b)) := by
    rw [hcast, Real.logb_pow, Real.logb_self_eq_one hq, mul_one]
  rw [hlog]
  exact (Real.strictMonoOn_logb hq) (pow_pos hqpos _) (qBinom_pos hqpos.le hba.le)
    (pow_lt_qBinom hb0 hba hq)

/-- Strict logarithmic upper bound $\log_q \binom{a}{b}_q < (a - b)b + \log_q 4$ for all $b \le a$
and real $q \ge 2$. -/
theorem logb_qBinom_lt_add_logb_four {a b : ℕ} {q : ℝ} (hb : b ≤ a) (hq : 2 ≤ q) :
    Real.logb q (qBinom q a b) < ((a - b) * b : ℝ) + Real.logb q 4 := by
  have hq1 : 1 < q := by linarith
  have hqpos : 0 < q := by linarith
  have hpow_pos : 0 < q ^ ((a - b) * b) := pow_pos hqpos _
  have hcast : (((a - b) * b : ℕ) : ℝ) = ((a - b) * b : ℝ) := by rw [Nat.cast_mul, Nat.cast_sub hb]
  calc Real.logb q (qBinom q a b)
      < Real.logb q (4 * q ^ ((a - b) * b)) :=
        (Real.strictMonoOn_logb hq1) (qBinom_pos hqpos.le hb) (Set.mem_Ioi.mpr (by positivity))
          (qBinom_lt_four_mul_pow hb hq)
    _ = ((a - b) * b : ℝ) + Real.logb q 4 := by
        rw [Real.logb_mul (by norm_num) hpow_pos.ne', Real.logb_pow, Real.logb_self_eq_one hq1,
          mul_one, hcast, add_comm]

/-- Non-strict logarithmic upper bound $\log_q \binom{a}{b}_q \le (a - b)b + \log_q 4$ for all
$b \le a$ and real $q \ge 2$. -/
theorem logb_qBinom_le_add_logb_four {a b : ℕ} {q : ℝ} (hb : b ≤ a) (hq : 2 ≤ q) :
    Real.logb q (qBinom q a b) ≤ ((a - b) * b : ℝ) + Real.logb q 4 :=
  (logb_qBinom_lt_add_logb_four hb hq).le

/-- Sharp repaired strict chain $1 < f(q) < \bigl(\prod_{j=1}^b (1 - q^{-j})\bigr)^{-1} < 4$ for
real $q \ge 2$ on the interior domain $0 < b < a$. -/
theorem lem_qbinom_repaired_real {a b : ℕ} {q : ℝ} (hq : 2 ≤ q) (hb0 : 0 < b) (hba : b < a) :
    1 < qBinomRatio a b q ∧ qBinomRatio a b q < (eulerQProd b q)⁻¹ ∧ (eulerQProd b q)⁻¹ < 4 :=
  ⟨one_lt_qBinomRatio hb0 hba (by linarith),
    qBinomRatio_lt_inv_eulerQProd hb0 hba.le (by linarith), inv_eulerQProd_lt_four hq⟩

/-- Sharp repaired strict chain $1 < f(q) < \bigl(\prod_{j=1}^b (1 - q^{-j})\bigr)^{-1} < 4$ for
any prime power $q$ and integers $a, b$ satisfying $0 < b < a$. -/
theorem lem_qbinom_repaired (a b q : ℕ) (hq : IsPrimePow q) (hb0 : 0 < b) (hba : b < a) :
    1 < qBinomRatio a b q ∧ qBinomRatio a b q < (eulerQProd b q)⁻¹ ∧ (eulerQProd b q)⁻¹ < 4 :=
  lem_qbinom_repaired_real (by exact_mod_cast hq.two_le) hb0 hba

/-- Sharp repaired two-sided Gaussian binomial inequality
$q^{(a-b)b} < \binom{a}{b}_q \le q^{(a-b)b + \log_q 4}$ for any prime power $q$ and $0 < b < a$. -/
theorem eqn_general_qbinomial_repaired (a b q : ℕ) (hq : IsPrimePow q) (hb0 : 0 < b) (hba : b < a) :
    (q : ℝ) ^ ((a - b) * b) < qBinom (q : ℝ) a b ∧
      qBinom (q : ℝ) a b ≤ (q : ℝ) ^ (((a - b) * b : ℝ) + Real.logb q 4) := by
  have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq.two_le
  exact ⟨pow_lt_qBinom hb0 hba (by linarith), qBinom_le_pow_add_logb_four hba.le hq2⟩

/-- Non-strict two-sided Gaussian binomial inequality
$q^{(a-b)b} \le \binom{a}{b}_q \le q^{(a-b)b + \log_q 4}$ valid for every prime power $q$ and all
$0 \le b \le a$. -/
theorem eqn_general_qbinomial_le (a b q : ℕ) (hq : IsPrimePow q) (hb : b ≤ a) :
    (q : ℝ) ^ ((a - b) * b) ≤ qBinom (q : ℝ) a b ∧
      qBinom (q : ℝ) a b ≤ (q : ℝ) ^ (((a - b) * b : ℝ) + Real.logb q 4) := by
  have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq.two_le
  exact ⟨pow_le_qBinom hb (by linarith), qBinom_le_pow_add_logb_four hb hq2⟩

/-- Boundary counterexample at $b = 0$: for every $a \in \mathbb{N}$ and prime power $q$,
$0 \le 0 \le a$ holds (and the upper bound $\binom{a}{0}_q < q^{(a-0)\cdot 0 + \log_q 4}$ remains
strict), whereas $1 < f(q)$, $f(q) < \bigl(\prod_{j=1}^0 (1 - q^{-j})\bigr)^{-1}$, and
$q^{(a-0)\cdot 0} < \binom{a}{0}_q$ all fail. -/
theorem not_lem_qbinom_strict_at_zero (a q : ℕ) (hq : IsPrimePow q) :
    (0 ≤ 0 ∧ 0 ≤ a) ∧
      ¬ (1 < qBinomRatio a 0 q) ∧
      ¬ (qBinomRatio a 0 q < (eulerQProd 0 q)⁻¹) ∧
      ¬ ((q : ℝ) ^ ((a - 0) * 0) < (qBinom q a 0 : ℕ)) ∧
      ((qBinom q a 0 : ℕ) : ℝ) < (q : ℝ) ^ (((a - 0) * 0 : ℝ) + Real.logb q 4) := by
  have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq.two_le
  refine ⟨⟨le_rfl, Nat.zero_le a⟩, by simp, by simp, by simp, ?_⟩
  rw [qBinom_natCast]; simpa using qBinom_lt_pow_add_logb_four (b := 0) (Nat.zero_le a) hq2

/-- Diagonal counterexample at $b = a \ge 1$: for every $a \ge 1$ and prime power $q$,
$0 < a \le a$ and $f(q) < \bigl(\prod_{j=1}^a (1 - q^{-j})\bigr)^{-1}$ hold, whereas the strict
lower bounds $1 < f(q)$ and $q^{(a-a)a} < \binom{a}{a}_q$ fail. -/
theorem not_lem_qbinom_strict_at_self {a : ℕ} (ha : 1 ≤ a) (q : ℕ) (hq : IsPrimePow q) :
    (0 < a ∧ a ≤ a) ∧
      ¬ (1 < qBinomRatio a a q) ∧
      qBinomRatio a a q < (eulerQProd a q)⁻¹ ∧
      ¬ ((q : ℝ) ^ ((a - a) * a) < (qBinom q a a : ℕ)) :=
  ⟨⟨ha, le_rfl⟩, by simp,
    qBinomRatio_lt_inv_eulerQProd ha le_rfl (by exact_mod_cast hq.one_lt), by simp⟩

/-- As $q \to \infty$ in $\mathbb{R}$, the normalized Gaussian $q$-binomial ratio $f(q)$ tends to
$1$ for any fixed $b \le a$. -/
theorem tendsto_qBinomRatio_atTop {a b : ℕ} (hb : b ≤ a) :
    Filter.Tendsto (fun q : ℝ ↦ qBinomRatio a b q) Filter.atTop (nhds 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds tendsto_qBinomConst_atTop
    ?_ ?_
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with q hq using one_le_qBinomRatio hb hq
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with q hq
    rw [qBinomRatio_def, div_le_iff₀ (pow_pos (zero_lt_one.trans hq) _), mul_comm (a - b) b]
    exact qBinom_le_qBinomConst_mul_pow hq hb

/-- Real limit $\binom{a}{b}_q / q^{(a-b)b} \to 1$ as $q \to \infty$ for fixed $b \le a$. -/
theorem tendsto_qBinom_div_pow_atTop {a b : ℕ} (hb : b ≤ a) :
    Filter.Tendsto (fun q : ℝ ↦ qBinom q a b / q ^ ((a - b) * b)) Filter.atTop (nhds 1) :=
  tendsto_qBinomRatio_atTop hb

private lemma tendsto_logb_const_atTop (c : ℝ) :
    Filter.Tendsto (fun q : ℝ ↦ Real.logb q c) Filter.atTop (nhds 0) := by
  have hmul : Filter.Tendsto (fun q : ℝ ↦ Real.log c * (Real.log q)⁻¹) Filter.atTop (nhds 0) := by
    simpa using (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop).const_mul (Real.log c)
  exact hmul.congr fun q ↦ by rw [Real.logb, div_eq_mul_inv]

/-- Real limit $\log_q \binom{a}{b}_q \to (a - b)b$ as $q \to \infty$ for fixed $b \le a$. -/
theorem tendsto_logb_qBinom_atTop {a b : ℕ} (hb : b ≤ a) :
    Filter.Tendsto (fun q : ℝ ↦ Real.logb q (qBinom q a b))
      Filter.atTop (nhds (((a - b) * b : ℝ))) := by
  have hup : Filter.Tendsto (fun q : ℝ ↦ ((a - b) * b : ℝ) + Real.logb q 4)
      Filter.atTop (nhds (((a - b) * b : ℝ))) := by
    simpa using tendsto_const_nhds.add (tendsto_logb_const_atTop 4)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with q hq using le_logb_qBinom hb hq
  · filter_upwards [eventually_ge_atTop (2 : ℝ)] with q hq using logb_qBinom_le_add_logb_four hb hq

/-- Prime-power limit $\binom{a}{b}_q / q^{(a-b)b} \to 1$ as $q \to \infty$ along prime powers for
fixed $b \le a$. -/
theorem tendsto_qBinom_div_pow_primePow {a b : ℕ} (hb : b ≤ a) :
    Filter.Tendsto
      (fun q : {q : ℕ // IsPrimePow q} ↦ ((qBinom q.1 a b : ℕ) : ℝ) / (q.1 : ℝ) ^ ((a - b) * b))
      Filter.atTop (nhds 1) :=
  ((tendsto_qBinom_div_pow_atTop hb).comp tendsto_primePow_atTop).congr fun _ ↦ by
    simp only [Function.comp_apply, qBinom_natCast]

/-- Prime-power limit $\log_q \binom{a}{b}_q \to (a - b)b$ as $q \to \infty$ along prime powers for
fixed $b \le a$. -/
theorem tendsto_logb_qBinom_primePow {a b : ℕ} (hb : b ≤ a) :
    Filter.Tendsto (fun q : {q : ℕ // IsPrimePow q} ↦ Real.logb q.1 ((qBinom q.1 a b : ℕ) : ℝ))
      Filter.atTop (nhds (((a - b) * b : ℝ))) :=
  ((tendsto_logb_qBinom_atTop hb).comp tendsto_primePow_atTop).congr fun _ ↦ by
    simp only [Function.comp_apply, qBinom_natCast]

/-- As $q \to \infty$ in $\mathbb{R}$, the finite Euler product $\prod_{j=1}^b (1 - q^{-j})$ tends
to $1$ for every fixed $b \in \mathbb{N}$. -/
theorem tendsto_eulerQProd_atTop (b : ℕ) :
    Filter.Tendsto (fun q : ℝ ↦ eulerQProd b q) Filter.atTop (nhds 1) := by
  have hlow : Filter.Tendsto (fun q : ℝ ↦ (qBinomConst q)⁻¹) Filter.atTop (nhds 1) := by
    simpa using tendsto_qBinomConst_atTop.inv₀ one_ne_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with q hq
    refine (inv_le_comm₀ (eulerQProd_pos b hq) (qBinomConst_pos hq)).mp ?_
    rw [eulerQProd_def, ← Finset.prod_inv_distrib]; exact prod_range_le_qBinomConst hq b
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with q hq using eulerQProd_le_one b hq

end GaussianBinomialPreliminaries

/-! ### 3. Span Dimension of Uniformly Sampled Vectors -/

section UniformSpanProbability

private lemma toReal_toOuterMeasure_uniformFintype {α : Type*} [Fintype α] [Nonempty α]
    (s : Set α) [DecidablePred (· ∈ s)] :
    ((PMF.uniformFintype α).toOuterMeasure s).toReal =
      ((Finset.univ.filter (· ∈ s)).card : ℝ) / (Fintype.card α : ℝ) := by
  have hsum : (PMF.uniformFintype α).toOuterMeasure s =
      ((Finset.univ.filter (· ∈ s)).card : ℝ≥0∞) * (Fintype.card α : ℝ≥0∞)⁻¹ := by
    rw [PMF.toOuterMeasure_apply, tsum_fintype]
    have hind : (∑ x : α, s.indicator (PMF.uniformFintype α) x) =
        ∑ x ∈ Finset.univ.filter (· ∈ s), (Fintype.card α : ℝ≥0∞)⁻¹ := by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun x _ ↦ by by_cases hxs : x ∈ s <;> simp [hxs]
    rw [hind, Finset.sum_const, nsmul_eq_mul]
  rw [hsum, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, div_eq_mul_inv]

/-- Probability under the uniform distribution `PMF.uniformFintype (Fin b → U)` on $b$-tuples of
vectors in a finite $F$-vector space $U$ that $\dim_F \langle x_1, \dots, x_b \rangle =
\min\{\dim_F U, b\}$. -/
noncomputable def probSpanDimEqMin (F : Type*) [Field F]
    (U : Type*) [AddCommGroup U] [Module F U] [Fintype U] (b : ℕ) : ℝ :=
  ((PMF.uniformFintype (Fin b → U)).toOuterMeasure
    {x : Fin b → U |
      Module.finrank F (Submodule.span F (Set.range x)) = min (Module.finrank F U) b}).toReal

/-- Definitional unfolding of `probSpanDimEqMin` in terms of `PMF.uniformFintype`. -/
theorem probSpanDimEqMin_def (F : Type*) [Field F]
    (U : Type*) [AddCommGroup U] [Module F U] [Fintype U] (b : ℕ) :
    probSpanDimEqMin F U b =
      ((PMF.uniformFintype (Fin b → U)).toOuterMeasure
        {x : Fin b → U |
          Module.finrank F (Submodule.span F (Set.range x)) =
            min (Module.finrank F U) b}).toReal := by rfl

/-- Finite-cardinality ratio representation of `probSpanDimEqMin`. -/
theorem probSpanDimEqMin_eq_card_div (F : Type*) [Field F]
    (U : Type*) [AddCommGroup U] [Module F U] [Fintype U] (b : ℕ)
    [DecidablePred fun x : Fin b → U ↦
      Module.finrank F (Submodule.span F (Set.range x)) = min (Module.finrank F U) b] :
    probSpanDimEqMin F U b =
      ((Finset.univ.filter fun x : Fin b → U ↦
        Module.finrank F (Submodule.span F (Set.range x)) = min (Module.finrank F U) b).card : ℝ) /
        (Fintype.card (Fin b → U) : ℝ) := by
  rw [probSpanDimEqMin_def]; exact toReal_toOuterMeasure_uniformFintype _

/-- For any field $F$, finite $F$-vector space $U$, and $b \in \mathbb{N}$,
`probSpanDimEqMin F U b ≤ 1`. -/
theorem probSpanDimEqMin_le_one (F : Type*) [Field F]
    (U : Type*) [AddCommGroup U] [Module F U] [Fintype U] (b : ℕ) :
    probSpanDimEqMin F U b ≤ 1 := by
  classical
  rw [probSpanDimEqMin_eq_card_div, div_le_one (by positivity)]
  exact_mod_cast Finset.card_filter_le Finset.univ _

private lemma cast_prod_pow_sub_pow_eq {q a b : ℕ} (hq1 : 1 < q) (hb : b ≤ a) :
    ∏ i ∈ Finset.range b, ((q ^ a - q ^ i : ℕ) : ℝ) =
      ((q : ℝ) ^ a) ^ b * ∏ i ∈ Finset.range b, (1 - (q : ℝ)⁻¹ ^ (a - i)) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (zero_lt_one.trans hq1)
  have hfac : ∀ i ∈ Finset.range b,
      ((q ^ a - q ^ i : ℕ) : ℝ) = (q : ℝ) ^ a * (1 - (q : ℝ)⁻¹ ^ (a - i)) := fun i hi ↦ by
    have hib : i < b := Finset.mem_range.mp hi
    have hpow_a : (q : ℝ) ^ a = (q : ℝ) ^ i * (q : ℝ) ^ (a - i) := by
      rw [← pow_add, Nat.add_sub_of_le (by omega)]
    rw [Nat.cast_sub (Nat.pow_le_pow_right hq1.le (by omega)), Nat.cast_pow, Nat.cast_pow,
      mul_sub, mul_one]
    congr 1
    rw [hpow_a, mul_assoc, ← mul_pow, mul_inv_cancel₀ hq_pos.ne', one_pow, mul_one]
  rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]

/-- Exact product formula for `probSpanDimEqMin` when $b \le \dim_F U$:
$\mathbb{P}(\dim_F \langle x_1, \dots, x_b \rangle = b) =
\prod_{i=0}^{b-1} (1 - |F|^{-(\dim_F U - i)})$. -/
theorem probSpanDimEqMin_eq_prod_of_le {F : Type*} [Field F] [Fintype F]
    {U : Type*} [AddCommGroup U] [Module F U] [Fintype U] {b : ℕ}
    (hb : b ≤ Module.finrank F U) :
    probSpanDimEqMin F U b =
      ∏ i ∈ Finset.range b, (1 - (Fintype.card F : ℝ)⁻¹ ^ (Module.finrank F U - i)) := by
  classical
  set q : ℕ := Fintype.card F
  set a : ℕ := Module.finrank F U
  have hq1 : 1 < q := Fintype.one_lt_card
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (zero_lt_one.trans hq1)
  rw [probSpanDimEqMin_eq_card_div]
  have hfilt : (Finset.univ.filter fun x : Fin b → U ↦
      Module.finrank F (Submodule.span F (Set.range x)) = min a b) =
      Finset.univ.filter (fun x : Fin b → U ↦ LinearIndependent F x) := by
    ext x
    simp [Nat.min_eq_right hb, linearIndependent_iff_card_eq_finrank_span, Set.finrank, eq_comm]
  have hnum : (Finset.univ.filter fun x : Fin b → U ↦
      Module.finrank F (Submodule.span F (Set.range x)) = min a b).card =
      ∏ i ∈ Finset.range b, (q ^ a - q ^ i) := by
    rw [hfilt, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card, card_linearIndependent hb]
    exact Fin.prod_univ_eq_prod_range (fun i ↦ q ^ a - q ^ i) b
  have hden : Fintype.card (Fin b → U) = (q ^ a) ^ b := by
    rw [Fintype.card_fun, Fintype.card_fin, Module.card_eq_pow_finrank (K := F) (V := U)]
  rw [hnum, hden, Nat.cast_prod, Nat.cast_pow, Nat.cast_pow, cast_prod_pow_sub_pow_eq hq1 hb,
    mul_div_cancel_left₀ _ (pow_pos (pow_pos hq_pos a) b).ne']

/-- Monotonicity at the dimension threshold: when $\dim_F U \le b$, sampling $b$ uniform vectors is
at least as likely to span $U$ as sampling $\dim_F U$ uniform vectors. -/
theorem probSpanDimEqMin_self_le {F : Type*} [Field F]
    {U : Type*} [AddCommGroup U] [Module F U] [Fintype U] {b : ℕ}
    (hab : Module.finrank F U ≤ b) :
    probSpanDimEqMin F U (Module.finrank F U) ≤ probSpanDimEqMin F U b := by
  classical
  set a : ℕ := Module.finrank F U
  rw [probSpanDimEqMin_eq_card_div, probSpanDimEqMin_eq_card_div]
  let eIdx : Fin a ⊕ Fin (b - a) ≃ Fin b := finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hab))
  let e : (Fin a → U) × (Fin (b - a) → U) ≃ (Fin b → U) :=
    (Equiv.sumArrowEquivProdArrow (Fin a) (Fin (b - a)) U).symm.trans
      (Equiv.arrowCongr eIdx (Equiv.refl U))
  set Sa : Finset (Fin a → U) :=
    Finset.univ.filter fun y ↦ Module.finrank F (Submodule.span F (Set.range y)) = min a a
  set Sb : Finset (Fin b → U) :=
    Finset.univ.filter fun x ↦ Module.finrank F (Submodule.span F (Set.range x)) = min a b
  have hsub : (Sa ×ˢ (Finset.univ : Finset (Fin (b - a) → U))).map e.toEmbedding ⊆ Sb := by
    intro x hx
    obtain ⟨⟨y, z⟩, hyz, rfl⟩ := Finset.mem_map.mp hx
    have hy : Module.finrank F (Submodule.span F (Set.range y)) = a := by
      simpa [Sa] using (Finset.mem_product.mp hyz).1
    have hrange : Set.range y ⊆ Set.range (e (y, z)) := by
      rintro u ⟨i, rfl⟩; exact ⟨eIdx (Sum.inl i), by simp [e]⟩
    have hmono := Submodule.finrank_mono (R := F) (Submodule.span_mono hrange)
    have hle2 : Module.finrank F (Submodule.span F (Set.range (e (y, z)))) ≤ a :=
      Submodule.finrank_le (Submodule.span F (Set.range (e (y, z))))
    simp only [Sb, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.coe_toEmbedding,
      Nat.min_eq_left hab]; omega
  have hcard_le : Sa.card * Fintype.card (Fin (b - a) → U) ≤ Sb.card := by
    simpa [Finset.card_map, Finset.card_product] using Finset.card_le_card hsub
  have hden :
      Fintype.card (Fin b → U) = Fintype.card (Fin a → U) * Fintype.card (Fin (b - a) → U) := by
    rw [← Fintype.card_prod, Fintype.card_congr e]
  have hc_pos : (0 : ℝ) < (Fintype.card (Fin (b - a) → U) : ℝ) := by positivity
  have ha_pos : (0 : ℝ) < (Fintype.card (Fin a → U) : ℝ) := by positivity
  rw [hden, Nat.cast_mul, ← mul_div_mul_right (Sa.card : ℝ) _ hc_pos.ne']
  exact div_le_div_of_nonneg_right (by exact_mod_cast hcard_le) (mul_pos ha_pos hc_pos).le

/-- Universal lower bound on the probability that $b$ uniformly chosen vectors in $U$ achieve span
dimension $\min\{\dim_F U, b\}$:
$\prod_{i=0}^{\dim_F U - 1} (1 - |F|^{-(\dim_F U - i)}) \le \mathrm{probSpanDimEqMin}(F, U, b)$. -/
theorem prod_le_probSpanDimEqMin (F : Type*) [Field F] [Fintype F]
    (U : Type*) [AddCommGroup U] [Module F U] [Fintype U] (b : ℕ) :
    (∏ i ∈ Finset.range (Module.finrank F U),
      (1 - (Fintype.card F : ℝ)⁻¹ ^ (Module.finrank F U - i))) ≤ probSpanDimEqMin F U b := by
  set a : ℕ := Module.finrank F U
  have hq1 : (1 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.one_lt_card
  rcases le_or_gt b a with hba | hab
  · rw [probSpanDimEqMin_eq_prod_of_le hba]
    have hstep : ∀ d : ℕ, b + d ≤ a →
        (∏ i ∈ Finset.range (b + d), (1 - (Fintype.card F : ℝ)⁻¹ ^ (a - i))) ≤
          ∏ i ∈ Finset.range b, (1 - (Fintype.card F : ℝ)⁻¹ ^ (a - i)) := by
      intro d hd
      induction d with
      | zero => simp
      | succ d ih =>
        rw [← add_assoc, Finset.prod_range_succ]
        have hnonneg : 0 ≤ ∏ i ∈ Finset.range (b + d),
            (1 - (Fintype.card F : ℝ)⁻¹ ^ (a - i)) :=
          Finset.prod_nonneg fun i hi ↦ (one_sub_inv_pow_pos_of_pos hq1
            (by have := Finset.mem_range.mp hi; omega)).le
        have hle1 : 1 - (Fintype.card F : ℝ)⁻¹ ^ (a - (b + d)) ≤ 1 := by
          have hinv : (0 : ℝ) ≤ (Fintype.card F : ℝ)⁻¹ := by positivity
          linarith [pow_nonneg hinv (a - (b + d))]
        exact (mul_le_of_le_one_right hnonneg hle1).trans (ih (by omega))
    simpa [Nat.add_sub_of_le hba] using hstep (a - b) (by omega)
  · exact (probSpanDimEqMin_eq_prod_of_le le_rfl).symm.trans_le (probSpanDimEqMin_self_le hab.le)

/-- When $b = \dim_F U$, `probSpanDimEqMin F U (Module.finrank F U)` equals the finite Euler
product $\prod_{j=1}^{\dim_F U} (1 - |F|^{-j})$. -/
theorem probSpanDimEqMin_self (F : Type*) [Field F] [Fintype F]
    (U : Type*) [AddCommGroup U] [Module F U] [Fintype U] :
    probSpanDimEqMin F U (Module.finrank F U) =
      eulerQProd (Module.finrank F U) (Fintype.card F) := by
  rw [probSpanDimEqMin_eq_prod_of_le le_rfl, ← eulerQProd_eq_prod_sub]

/-- When $b = \dim_F U$, the probability that $\dim_F U$ uniformly chosen vectors span $U$ is
strictly greater than $1/4$. -/
theorem one_fourth_lt_probSpanDimEqMin_self (F : Type*) [Field F] [Finite F]
    (U : Type*) [AddCommGroup U] [Module F U] [Fintype U] :
    (1 / 4 : ℝ) < probSpanDimEqMin F U (Module.finrank F U) := by
  let _ : Fintype F := Fintype.ofFinite F
  rw [probSpanDimEqMin_self]
  exact one_fourth_lt_eulerQProd (by exact_mod_cast (Nat.succ_le_of_lt Fintype.one_lt_card))

/-- Whenever $\dim_F U \le b$, the probability that $b$ uniformly chosen vectors in $U$ span $U$ is
strictly greater than $1/4$. -/
theorem one_fourth_lt_probSpanDimEqMin_of_le {F : Type*} [Field F] [Finite F]
    {U : Type*} [AddCommGroup U] [Module F U] [Fintype U] {b : ℕ}
    (hab : Module.finrank F U ≤ b) :
    (1 / 4 : ℝ) < probSpanDimEqMin F U b :=
  (one_fourth_lt_probSpanDimEqMin_self F U).trans_le (probSpanDimEqMin_self_le hab)

/-- As $q \to \infty$ along prime powers for fixed $a, b \in \mathbb{N}$, the probability that $b$
uniformly chosen vectors in $\mathbb{F}_q^a$ achieve span dimension $\min\{a, b\}$ tends to $1$. -/
theorem tendsto_probSpanDimEqMin_primePow (a b : ℕ) :
    Filter.Tendsto
      (fun q : {q : ℕ // IsPrimePow q} ↦
        probSpanDimEqMin (PrimePowField q) (Fin a → PrimePowField q) b)
      Filter.atTop (nhds 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    ((tendsto_eulerQProd_atTop a).comp tendsto_primePow_atTop) tendsto_const_nhds ?_ ?_
  · filter_upwards with q
    have h := prod_le_probSpanDimEqMin (PrimePowField q) (Fin a → PrimePowField q) b
    rwa [Module.finrank_fin_fun, card_primePowField, ← eulerQProd_eq_prod_sub] at h
  · filter_upwards with q using probSpanDimEqMin_le_one _ _ b

end UniformSpanProbability

/-! ### 4. Subspace Intersection Count Asymptotics -/

section SubspaceCountAsymptotics

/-- Exact ratio identity when $k + t \le m$ and $q > 1$:
$\binom{m - k}{t}_q q^{tk} / \binom{m}{t}_q = f_{m-k, t}(q) / f_{m, t}(q)$. -/
theorem qBinom_sub_mul_pow_div_qBinom {m k t : ℕ} {q : ℝ} (hkt : k + t ≤ m) (hq : 1 < q) :
    qBinom q (m - k) t * q ^ (t * k) / qBinom q m t =
      qBinomRatio (m - k) t q / qBinomRatio m t q := by
  have hexp : (m - k - t) * t + t * k = (m - t) * t := by
    have h1 : m - k - t + k = m - t := by omega
    calc (m - k - t) * t + t * k = (m - k - t + k) * t := by ring
      _ = (m - t) * t := by rw [h1]
  rw [qBinom_eq_qBinomRatio_mul_pow hq, qBinom_eq_qBinomRatio_mul_pow hq, mul_assoc, ← pow_add,
    hexp, mul_div_mul_right _ _ (pow_pos (zero_lt_one.trans hq) _).ne']

/-- Exact ratio identity when $t \le m$, $k \le m$, $m \le k + t$, and $q > 1$:
$\binom{k}{k + t - m}_q q^{(m - k)(m - t)} / \binom{m}{t}_q = f_{k, k+t-m}(q) / f_{m, t}(q)$. -/
theorem qBinom_add_sub_mul_pow_div_qBinom {m k t : ℕ} {q : ℝ}
    (ht : t ≤ m) (hk : k ≤ m) (hkt : m ≤ k + t) (hq : 1 < q) :
    qBinom q k (k + t - m) * q ^ ((m - k) * (m - t)) / qBinom q m t =
      qBinomRatio k (k + t - m) q / qBinomRatio m t q := by
  have hexp : (k - (k + t - m)) * (k + t - m) + (m - k) * (m - t) = (m - t) * t := by
    have h1 : k - (k + t - m) = m - t := by omega
    have h2 : (k + t - m) + (m - k) = t := by omega
    calc (k - (k + t - m)) * (k + t - m) + (m - k) * (m - t)
        = (m - t) * ((k + t - m) + (m - k)) := by rw [h1]; ring
      _ = (m - t) * t := by rw [h2]
  rw [qBinom_eq_qBinomRatio_mul_pow hq, qBinom_eq_qBinomRatio_mul_pow hq, mul_assoc, ← pow_add,
    hexp, mul_div_mul_right _ _ (pow_pos (zero_lt_one.trans hq) _).ne']

/-- When $k + t \le m$, $\binom{m-k}{t}_q q^{tk} / \binom{m}{t}_q \to 1$ as $q \to \infty$ along
prime powers. -/
theorem tendsto_subspace_count_of_add_le {m k t : ℕ} (hkt : k + t ≤ m) :
    Filter.Tendsto
      (fun q : {q : ℕ // IsPrimePow q} ↦
        ((qBinom q.1 (m - k) t : ℕ) : ℝ) * (q.1 : ℝ) ^ (t * k) / ((qBinom q.1 m t : ℕ) : ℝ))
      Filter.atTop (nhds 1) := by
  have hreal : Filter.Tendsto
      ((fun q : ℝ ↦ qBinomRatio (m - k) t q) / (fun q : ℝ ↦ qBinomRatio m t q))
      Filter.atTop (nhds 1) := by
    simpa using (tendsto_qBinomRatio_atTop (by omega)).div
      (tendsto_qBinomRatio_atTop (by omega)) one_ne_zero
  refine (hreal.comp tendsto_primePow_atTop).congr fun q ↦ ?_
  simp only [Function.comp_apply, Pi.div_apply, qBinom_natCast]
  exact (qBinom_sub_mul_pow_div_qBinom hkt (one_lt_val q)).symm

/-- When $t \le m$, $k \le m$, and $m \le k + t$,
$\binom{k}{k+t-m}_q q^{(m-k)(m-t)} / \binom{m}{t}_q \to 1$ as $q \to \infty$ along prime powers. -/
theorem tendsto_subspace_count_of_le_add {m k t : ℕ}
    (ht : t ≤ m) (hk : k ≤ m) (hkt : m ≤ k + t) :
    Filter.Tendsto
      (fun q : {q : ℕ // IsPrimePow q} ↦
        ((qBinom q.1 k (k + t - m) : ℕ) : ℝ) * (q.1 : ℝ) ^ ((m - k) * (m - t)) /
          ((qBinom q.1 m t : ℕ) : ℝ))
      Filter.atTop (nhds 1) := by
  have hreal : Filter.Tendsto
      ((fun q : ℝ ↦ qBinomRatio k (k + t - m) q) / (fun q : ℝ ↦ qBinomRatio m t q))
      Filter.atTop (nhds 1) := by
    simpa using (tendsto_qBinomRatio_atTop (by omega)).div (tendsto_qBinomRatio_atTop ht)
      one_ne_zero
  refine (hreal.comp tendsto_primePow_atTop).congr fun q ↦ ?_
  simp only [Function.comp_apply, Pi.div_apply, qBinom_natCast]
  exact (qBinom_add_sub_mul_pow_div_qBinom ht hk hkt (one_lt_val q)).symm

/-- Combined subspace-intersection proportion limits for fixed $n, m, k, t \in \mathbb{N}$ with
$t \le \min\{n, m\}$ and $k \le \min\{n, m\}$ in both regimes $k + t \le m$ and $m \le k + t$. -/
theorem cor_subspace_count {n m k t : ℕ} (ht : t ≤ min n m) (hk : k ≤ min n m) :
    (k + t ≤ m →
      Filter.Tendsto
        (fun q : {q : ℕ // IsPrimePow q} ↦
          ((qBinom q.1 (m - k) t : ℕ) : ℝ) * (q.1 : ℝ) ^ (t * k) / ((qBinom q.1 m t : ℕ) : ℝ))
        Filter.atTop (nhds 1)) ∧
    (m ≤ k + t →
      Filter.Tendsto
        (fun q : {q : ℕ // IsPrimePow q} ↦
          ((qBinom q.1 k (k + t - m) : ℕ) : ℝ) * (q.1 : ℝ) ^ ((m - k) * (m - t)) /
            ((qBinom q.1 m t : ℕ) : ℝ))
        Filter.atTop (nhds 1)) :=
  ⟨fun hkt ↦ tendsto_subspace_count_of_add_le hkt,
    fun hkt ↦ tendsto_subspace_count_of_le_add
      (ht.trans (Nat.min_le_right n m)) (hk.trans (Nat.min_le_right n m)) hkt⟩

end SubspaceCountAsymptotics

end Papers.arxiv_2210_14100

end
