module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marilena Jianu, Leonard Daus, Vlad-Florin
   Dragoi, Valeriu Beiu, "Consecutive k-out-of-n:F Systems Have Unbounded Roots",
   arXiv:2208.14173 (v1), https://arxiv.org/abs/2208.14173. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Polynomial.RecurrenceZeroLimits
public import Papers.arxiv_2208_14173.SystemModel

import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Beraha--Kahane--Weiss Root-Limit Analysis and Unboundedness of Reliability Roots

This module formalizes the second half of Section 2 of Marilena Jianu, Leonard Dăuș, Vlad-Florin
Drăgoi, and Valeriu Beiu, *Consecutive $k$-out-of-$n$:$F$ Systems Have Unbounded Roots*
(`arXiv:2208.14173v1`): general order-$k$ polynomial recurrences and their Binet expansion (reused
from `PaperLib.Analysis.Polynomial.RecurrenceBinet`), the global Beraha--Kahane--Weiss theorem
for polynomial recurrences (`Polynomial.beraha_kahane_weiss_recurrence` in
`PaperLib.Analysis.Polynomial.RecurrenceZeroLimits`), algebraic verification of all global
Beraha--Kahane--Weiss hypotheses for the auxiliary polynomials $P_n(z)$ (minimality,
separability at $z = -1$, and global non-proportionality), and the main theorem that for every
fixed $k \ge 2$ the set of complex roots of $\mathrm{Rel}(k, n; p)$ ($n \ge k$) is unbounded.

## Main declarations

* `Papers.«arxiv-2208.14173».polyRecurrence`, `recurrenceCharPoly`,
  `polyRecurrence_eval_eq_sum_of_isRoot`, `existsUnique_binetCoeff_polyRecurrence`: paper aliases
  and recalls of `Polynomial.linearRecurrenceSeq` and `Polynomial.linearRecurrenceCharPoly` from
  `PaperLib.Analysis.Polynomial.RecurrenceBinet`.
* `Papers.«arxiv-2208.14173».beraha_kahane_weiss_polyRecurrence`: Theorem 1 (Beraha--Kahane--Weiss)
  for `polyRecurrence` via `Polynomial.beraha_kahane_weiss_recurrence`.
* `Papers.«arxiv-2208.14173».auxBinetCoeff`, `auxPoly_eval_eq_sum_auxBinetCoeff`,
  `auxPoly_minimal`, `separable_charPolyAux_neg_one`, `nondeg_charPolyAux`: explicit Lagrange
  Binet formula $\alpha_j = \lambda_j^k / \prod_{i \ne j} (\lambda_j - \lambda_i)$ for $P_n(z)$
  and verification of the three global Beraha--Kahane--Weiss hypotheses for `auxPoly ℂ k`.
* `Papers.«arxiv-2208.14173».isLimitOfZeros_auxPoly_neg_one`,
  `exists_isRoot_auxPoly_tendsto_neg_one`, `exists_isRoot_relPoly_mul_add_one_tendsto_norm_atTop`,
  `relPolyRootUnion`, `forall_exists_ge_isRoot_relPoly_lt_norm`,
  `not_isBounded_relPolyRootUnion`: convergence of roots of $P_n(z)$ to $z = -1$ and unboundedness
  of the complex roots of $\mathrm{Rel}(k, n; p)$ for $n \ge k$ when $k \ge 2$.

## Source correspondence

* Section 2, equations `(6)`--`(8)` (`\label{eq6}`, `\label{eq7}`, `\label{eq8}`):
  `polyRecurrence`, `polyRecurrence_of_lt`, `polyRecurrence_of_le`, `auxPoly_eq_polyRecurrence`,
  `recurrenceCharPoly`, `recurrenceCharPoly_X_pow`, `polyRecurrence_eval_eq_sum_of_isRoot`,
  `existsUnique_binetCoeff_polyRecurrence`.
* Section 2, limit of zeros and Theorem 1 (`\label{T1}`): `Polynomial.IsLimitOfZeros`,
  `Polynomial.beraha_kahane_weiss_recurrence`, `beraha_kahane_weiss_polyRecurrence`.
* Section 2, application to $P_n(z)$ at $z = -1$ and Theorem 2 (`\label{T2}`): `auxBinetCoeff`,
  `auxPoly_eval_eq_sum_auxBinetCoeff_of_isRoot`, `auxPoly_eval_eq_sum_auxBinetCoeff`,
  `auxPoly_minimal`, `separable_charPolyAux_neg_one`, `nondeg_charPolyAux`,
  `isLimitOfZeros_auxPoly_neg_one`, `neg_one_mem_rootLimitSet_auxPoly`,
  `exists_isRoot_auxPoly_tendsto_neg_one`, `exists_isRoot_relPoly_mul_add_one_tendsto_norm_atTop`,
  `relPolyRootUnion`, `forall_exists_ge_isRoot_relPoly_lt_norm`,
  `not_isBounded_relPolyRootUnion`.
-/

public section

namespace Papers.arxiv_2208_14173

open Filter Metric Polynomial Set
open scoped Polynomial Topology

/-! ## 1. General Order-$k$ Polynomial Recurrences and Binet Expansion -/

/-- General order-$k$ linear polynomial recurrence $\{P_n\}_{n \ge 0}$ in $\mathbb{C}[X]$ with
coefficient polynomials $f_0, \dots, f_{k-1} \in \mathbb{C}[X]$ and initial polynomials
$P_0, \dots, P_{k-1} \in \mathbb{C}[X]$, defined by $P_n = \mathrm{init}(n)$ for $n < k$ and
$P_n = \sum_{j=0}^{k-1} f_j P_{n - 1 - j}$ for $n \ge k$
(`Polynomial.linearRecurrenceSeq`). -/
noncomputable abbrev polyRecurrence {k : ℕ} (f init : Fin k → ℂ[X]) (n : ℕ) : ℂ[X] :=
  Polynomial.linearRecurrenceSeq f init n

/-- For $n < k$, `polyRecurrence f init n` coincides with the initial polynomial `init ⟨n, hn⟩`. -/
theorem polyRecurrence_of_lt {k n : ℕ} (f init : Fin k → ℂ[X]) (hn : n < k) :
    polyRecurrence f init n = init ⟨n, hn⟩ :=
  Polynomial.linearRecurrenceSeq_of_lt f init hn

/-- Order-$k$ recurrence relation for `polyRecurrence`: for $n \ge k$,
$P_n(z) = \sum_{j=0}^{k-1} f_j(z) P_{n - 1 - j}(z)$. -/
theorem polyRecurrence_of_le {k n : ℕ} (f init : Fin k → ℂ[X]) (hn : k ≤ n) :
    polyRecurrence f init n =
      ∑ j : Fin k, f j * polyRecurrence f init (n - 1 - (j : ℕ)) :=
  Polynomial.linearRecurrenceSeq_of_le f init hn

/-- The transformed reliability polynomial `auxPoly ℂ k` is an instance of `polyRecurrence` with
coefficient polynomials $f_j(z) = z^j$ and initial polynomials $P_j(z) = (1 + z)^j$. -/
theorem auxPoly_eq_polyRecurrence {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    auxPoly ℂ k n =
      polyRecurrence (fun j : Fin k ↦ Polynomial.X ^ (j : ℕ))
        (fun j : Fin k ↦ (1 + Polynomial.X) ^ (j : ℕ)) n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hnk : n < k
    · rw [auxPoly_of_lt ℂ hnk, polyRecurrence_of_lt _ _ hnk]
    · have hle : k ≤ n := le_of_not_gt hnk
      rw [auxPoly_of_le ℂ hk hle, polyRecurrence_of_le _ _ hle, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj : (j : ℕ) < k := j.2
      rw [ih (n - 1 - (j : ℕ)) (by omega)]

/-- The characteristic polynomial $\lambda^k - \sum_{j=0}^{k-1} f_j(z) \lambda^{k-1-j} \in
\mathbb{C}[X]$ of the order-$k$ polynomial recurrence `polyRecurrence f init` evaluated at
$z \in \mathbb{C}$ (`Polynomial.linearRecurrenceCharPoly`). -/
noncomputable abbrev recurrenceCharPoly {k : ℕ} (f : Fin k → ℂ[X]) (z : ℂ) : ℂ[X] :=
  Polynomial.linearRecurrenceCharPoly f z

/-- For $f_j(z) = z^j$, `recurrenceCharPoly` coincides with `charPolyAux k z`. -/
@[simp] theorem recurrenceCharPoly_X_pow (k : ℕ) (z : ℂ) :
    recurrenceCharPoly (fun j : Fin k ↦ Polynomial.X ^ (j : ℕ)) z = charPolyAux k z := by
  rw [recurrenceCharPoly, Polynomial.linearRecurrenceCharPoly_def, charPolyAux_def,
    ← Fin.sum_univ_eq_sum_range]
  simp

/-- Binet expansion for a general order-$k$ polynomial recurrence: if $\lambda_0, \dots,
\lambda_{k-1} \in \mathbb{C}$ are roots of `recurrenceCharPoly f z` and $\alpha_0, \dots,
\alpha_{k-1} \in \mathbb{C}$ satisfy the initial-condition linear system
$\sum_{j=0}^{k-1} \alpha_j \lambda_j^i = P_i(z)$ for $0 \le i < k$, then
$P_n(z) = \sum_{j=0}^{k-1} \alpha_j \lambda_j^n$ for all $n \ge 0$. -/
theorem polyRecurrence_eval_eq_sum_of_isRoot {k : ℕ} (f init : Fin k → ℂ[X]) (z : ℂ)
    (α lam : Fin k → ℂ)
    (hroot : ∀ j : Fin k, (recurrenceCharPoly f z).IsRoot (lam j))
    (hinit : ∀ i : Fin k, ∑ j : Fin k, α j * (lam j) ^ (i : ℕ) = (init i).eval z) (n : ℕ) :
    (polyRecurrence f init n).eval z = ∑ j : Fin k, α j * (lam j) ^ n :=
  Polynomial.linearRecurrenceSeq_eval_eq_sum_of_isRoot f init z α lam hroot hinit n

/-- When the characteristic roots $\lambda_0, \dots, \lambda_{k-1} \in \mathbb{C}$ are pairwise
distinct, there exists a unique coefficient vector $\alpha : \mathrm{Fin}\,k \to \mathbb{C}$
solving the initial-condition linear system
$\sum_{j=0}^{k-1} \alpha_j \lambda_j^i = P_i(z)$ for all $0 \le i < k$. -/
theorem existsUnique_binetCoeff_polyRecurrence {k : ℕ} (init : Fin k → ℂ[X]) (z : ℂ)
    (lam : Fin k → ℂ) (hlam : Function.Injective lam) :
    ∃! α : Fin k → ℂ,
      ∀ i : Fin k, ∑ j : Fin k, α j * (lam j) ^ (i : ℕ) = (init i).eval z :=
  Polynomial.existsUnique_binetCoeff_linearRecurrenceSeq init z lam hlam

/-! ## 2. Global Beraha--Kahane--Weiss Theorem for Polynomial Recurrences -/

/-- **Theorem 1 (Beraha--Kahane--Weiss theorem for polynomial recurrences).** Let $k \ge 2$ and
let $\{P_n\}$ be an order-$k$ polynomial recurrence `polyRecurrence f init` satisfying no eventual
polynomial recursion of order $< k$, whose characteristic polynomial `recurrenceCharPoly f z` is
separable at some $z \in \mathbb{C}$, and such that for every unimodular constant $\omega \ne 1$,
cofinitely many $z \in \mathbb{C}$ have `recurrenceCharPoly f z` separable with no pair of
nonzero roots $\mu$ and $\omega \mu$. Then $x \in \mathbb{C}$ is a limit of zeros of $\{P_n\}$
if and only if for some ordering $\lambda_0, \dots, \lambda_{k-1}$ of the roots of
`recurrenceCharPoly f x`, either:
1. a unique strictly dominant root $|\lambda_j| > |\lambda_i|$ ($i \ne j$) has vanishing dominant
   Binet coefficient `Polynomial.linearRecurrenceDominantCoeff f init x (lam j) = 0`, or
2. at least two distinct roots tie for the maximum modulus
   $|\lambda_i| = |\lambda_j| = \max_l |\lambda_l|$. -/
theorem beraha_kahane_weiss_polyRecurrence {k : ℕ} (hk : 2 ≤ k) (f init : Fin k → ℂ[X])
    (hmin : ∀ m < k, ∀ q : Fin (m + 1) → ℂ[X], (∃ j, q j ≠ 0) → ∀ N : ℕ, ∃ n ≥ N,
      ∑ j : Fin (m + 1), q j * polyRecurrence f init (n + m - (j : ℕ)) ≠ 0)
    (hsep : ∃ z : ℂ, (recurrenceCharPoly f z).Separable)
    (hnondeg : ∀ ω : ℂ, ‖ω‖ = 1 → ω ≠ 1 → ∃ᶠ z in Filter.cofinite,
      (recurrenceCharPoly f z).Separable ∧
        ∀ μ : ℂ, μ ≠ 0 → (recurrenceCharPoly f z).IsRoot μ →
          ¬ (recurrenceCharPoly f z).IsRoot (ω * μ))
    (x : ℂ) :
    Polynomial.IsLimitOfZeros (polyRecurrence f init) x ↔
      ∃ lam : Fin k → ℂ,
        recurrenceCharPoly f x = ∏ j : Fin k, (Polynomial.X - Polynomial.C (lam j)) ∧
          ((∃ j : Fin k, (∀ i : Fin k, i ≠ j → ‖lam i‖ < ‖lam j‖) ∧
              Polynomial.linearRecurrenceDominantCoeff f init x (lam j) = 0) ∨
            (∃ i j : Fin k, i ≠ j ∧ ‖lam i‖ = ‖lam j‖ ∧
              ∀ l : Fin k, ‖lam l‖ ≤ ‖lam i‖)) :=
  Polynomial.beraha_kahane_weiss_recurrence hk f init hmin hsep hnondeg x

/-! ## 3. Lagrange Binet Formula and Verification of Global BKW Hypotheses for `auxPoly ℂ k` -/

/-- The explicit Binet coefficient
$\alpha_j = \lambda_j^k / \prod_{i \ne j} (\lambda_j - \lambda_i)$ in the Binet representation
$P_n(w) = \sum_{j=0}^{k-1} \alpha_j \lambda_j^n$ of `auxPoly ℂ k n` when the $k$ characteristic
roots $\lambda_0, \dots, \lambda_{k-1}$ of `charPolyAux k w` are distinct. -/
noncomputable def auxBinetCoeff {k : ℕ} (lam : Fin k → ℂ) (j : Fin k) : ℂ :=
  (lam j) ^ k / ∏ i ∈ Finset.univ.erase j, (lam j - lam i)

private lemma sum_pow_div_prod_sub_erase {k : ℕ} {lam : Fin k → ℂ} (hinj : Function.Injective lam)
    {m : ℕ} (hm : m < k) :
    (∑ j : Fin k, (lam j) ^ m / ∏ i ∈ Finset.univ.erase j, (lam j - lam i)) =
      if m = k - 1 then 1 else 0 := by
  have hvs : Set.InjOn lam (Finset.univ : Finset (Fin k)) := hinj.injOn
  have hdeg :
      (Polynomial.X ^ m : ℂ[X]).degree < ((Finset.univ : Finset (Fin k)).card : WithBot ℕ) := by
    rw [Polynomial.degree_X_pow, Finset.card_univ, Fintype.card_fin]
    exact_mod_cast hm
  have hlag := (Lagrange.coeff_eq_sum hvs hdeg).symm
  simp only [Polynomial.eval_pow, Polynomial.eval_X, Finset.card_univ, Fintype.card_fin,
    Polynomial.coeff_X_pow] at hlag
  rw [hlag]; split_ifs with h1 h2 h2
  · rfl
  · exact False.elim (h2 h1.symm)
  · exact False.elim (h1 h2.symm)
  · rfl

/-- For distinct roots $\lambda_0, \dots, \lambda_{k-1}$ of `charPolyAux k w`, the Lagrange Binet
coefficients `auxBinetCoeff lam` satisfy the initial conditions
$\sum_{j=0}^{k-1} \alpha_j \lambda_j^n = (1 + w)^n$ for all $0 \le n < k$. -/
theorem sum_auxBinetCoeff_mul_pow_of_lt {k : ℕ} (hk : 1 ≤ k) (w : ℂ) (lam : Fin k → ℂ)
    (hroot : ∀ j : Fin k, (charPolyAux k w).IsRoot (lam j)) (hinj : Function.Injective lam)
    {n : ℕ} (hn : n < k) :
    ∑ j : Fin k, auxBinetCoeff lam j * (lam j) ^ n = (1 + w) ^ n := by
  induction n with
  | zero =>
    simp only [pow_zero, mul_one]
    have hstep :
        (∑ j : Fin k, auxBinetCoeff lam j) =
          ∑ j : Fin k, ∑ r ∈ Finset.range k,
            w ^ r * ((lam j) ^ (k - 1 - r) / ∏ i ∈ Finset.univ.erase j, (lam j - lam i)) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      unfold auxBinetCoeff; have hr := hroot j
      rw [Polynomial.IsRoot.def, charPolyAux_def, Polynomial.eval_sub, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_finsetSum, sub_eq_zero] at hr
      rw [hr, Finset.sum_div]
      exact Finset.sum_congr rfl fun r _ ↦ by simp [mul_div_assoc]
    rw [hstep, Finset.sum_comm]
    have hinner :
        (∑ r ∈ Finset.range k,
          ∑ j : Fin k, w ^ r *
            ((lam j) ^ (k - 1 - r) / ∏ i ∈ Finset.univ.erase j, (lam j - lam i))) =
          ∑ r ∈ Finset.range k, w ^ r * (if k - 1 - r = k - 1 then 1 else 0) := by
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [Finset.mem_range] at hr
      rw [← Finset.mul_sum, sum_pow_div_prod_sub_erase hinj (by omega)]
    rw [hinner, Finset.sum_eq_single 0]
    · simp
    · intro r hr hr0; rw [Finset.mem_range] at hr
      have hne : k - 1 - r ≠ k - 1 := by omega
      simp [hne]
    · intro h0; exact False.elim (h0 (Finset.mem_range.mpr hk))
  | succ n ih =>
    have hpow_step : ∀ j : Fin k, (lam j) ^ (k + 1) = (1 + w) * (lam j) ^ k - w ^ k := fun j ↦ by
      have hmul := congrArg (Polynomial.eval (lam j)) (X_sub_C_mul_charPolyAux hk w)
      have hr : (charPolyAux k w).eval (lam j) = 0 := hroot j
      simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_C, Polynomial.eval_pow, hr, mul_zero] at hmul
      linear_combination -hmul
    have hterm : ∀ j : Fin k,
        auxBinetCoeff lam j * (lam j) ^ (n + 1) =
          (1 + w) * (auxBinetCoeff lam j * (lam j) ^ n) -
            w ^ k * ((lam j) ^ n / ∏ i ∈ Finset.univ.erase j, (lam j - lam i)) := fun j ↦ by
      unfold auxBinetCoeff
      have h1 : (lam j) ^ k * (lam j) ^ (n + 1) = (lam j) ^ (k + 1) * (lam j) ^ n := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      rw [div_mul_eq_mul_div, h1, hpow_step j]; ring
    simp only [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [ih (by omega), sum_pow_div_prod_sub_erase hinj (by omega)]
    have hne : n ≠ k - 1 := by omega
    simp [hne, pow_succ']

/-- Explicit Lagrange Binet formula for `auxPoly ℂ k n`: whenever $\lambda_0, \dots,
\lambda_{k-1} \in \mathbb{C}$ are distinct roots of `charPolyAux k w` ($k \ge 1$),
$P_n(w) = \sum_{j=0}^{k-1} \alpha_j \lambda_j^n$ for all $n \ge 0$, where
$\alpha_j = \lambda_j^k / \prod_{i \ne j} (\lambda_j - \lambda_i)$. -/
theorem auxPoly_eval_eq_sum_auxBinetCoeff_of_isRoot {k : ℕ} (hk : 1 ≤ k) (w : ℂ)
    (lam : Fin k → ℂ) (hroot : ∀ j : Fin k, (charPolyAux k w).IsRoot (lam j))
    (hinj : Function.Injective lam) (n : ℕ) :
    (auxPoly ℂ k n).eval w = ∑ j : Fin k, auxBinetCoeff lam j * (lam j) ^ n := by
  rw [auxPoly_eq_polyRecurrence hk n]
  refine polyRecurrence_eval_eq_sum_of_isRoot _ _ w (auxBinetCoeff lam) lam
    (fun j ↦ by simpa [recurrenceCharPoly_X_pow] using hroot j) (fun i ↦ ?_) n
  rw [sum_auxBinetCoeff_mul_pow_of_lt hk w lam hroot hinj i.2]; simp

/-- Explicit Lagrange Binet formula for `auxPoly ℂ k n` from the linear factorization
$\chi_k(w; \lambda) = \prod_{j=0}^{k-1} (\lambda - \lambda_j)$. -/
theorem auxPoly_eval_eq_sum_auxBinetCoeff {k : ℕ} (hk : 1 ≤ k) (w : ℂ) (lam : Fin k → ℂ)
    (hprod : charPolyAux k w = ∏ j : Fin k, (Polynomial.X - Polynomial.C (lam j)))
    (hinj : Function.Injective lam) (n : ℕ) :
    (auxPoly ℂ k n).eval w = ∑ j : Fin k, auxBinetCoeff lam j * (lam j) ^ n := by
  refine auxPoly_eval_eq_sum_auxBinetCoeff_of_isRoot hk w lam (fun j ↦ ?_) hinj n
  rw [Polynomial.IsRoot.def, hprod, Polynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)

private lemma auxPoly_minimal_aux {k : ℕ} (hk : 2 ≤ k) {m : ℕ} (hm : m < k) :
    ∀ D : ℕ, ∀ q : Fin (m + 1) → ℂ[X],
      (∑ j : Fin (m + 1), (q j).natDegree) ≤ D →
      (∃ j, q j ≠ 0) →
      ∀ N : ℕ, ∃ n ≥ N,
        ∑ j : Fin (m + 1), q j * auxPoly ℂ k (n + m - (j : ℕ)) ≠ 0 := by
  intro D
  induction D using Nat.strong_induction_on with
  | ind D ih =>
    intro q hD ⟨j₀, hj₀⟩ N
    by_contra hzero
    push Not at hzero
    by_cases hneg1 : ∀ j : Fin (m + 1), (q j).eval (-1) = 0
    · have hdvd : ∀ j : Fin (m + 1), (Polynomial.X + 1 : ℂ[X]) ∣ q j := fun j ↦ by
        have hr : (q j).IsRoot (-1) := hneg1 j
        simpa [sub_neg_eq_add] using Polynomial.dvd_iff_isRoot.mpr hr
      choose q' hq' using hdvd
      have hX1_ne : (Polynomial.X + 1 : ℂ[X]) ≠ 0 := by
        simpa [sub_neg_eq_add] using Polynomial.X_sub_C_ne_zero (-1 : ℂ)
      have hX1_deg : (Polynomial.X + 1 : ℂ[X]).natDegree = 1 := by
        simp
      have hq'j₀ : q' j₀ ≠ 0 := fun h0 ↦ hj₀ (by rw [hq' j₀, h0, mul_zero])
      have hdeg_le : ∀ j : Fin (m + 1), (q' j).natDegree ≤ (q j).natDegree := fun j ↦ by
        by_cases hj : q' j = 0
        · rw [hj, Polynomial.natDegree_zero]; exact Nat.zero_le _
        · rw [hq' j, Polynomial.natDegree_mul hX1_ne hj, hX1_deg]; omega
      have hdeg_lt : (q' j₀).natDegree < (q j₀).natDegree := by
        rw [hq' j₀, Polynomial.natDegree_mul hX1_ne hq'j₀, hX1_deg]; omega
      have hsum_lt : (∑ j : Fin (m + 1), (q' j).natDegree) <
          ∑ j : Fin (m + 1), (q j).natDegree :=
        Finset.sum_lt_sum (fun j _ ↦ hdeg_le j) ⟨j₀, Finset.mem_univ j₀, hdeg_lt⟩
      have hq'0 : ∀ n ≥ N, ∑ j : Fin (m + 1), q' j * auxPoly ℂ k (n + m - (j : ℕ)) = 0 :=
        fun n hn ↦ (mul_eq_zero.mp <| by
          calc (Polynomial.X + 1) * ∑ j : Fin (m + 1), q' j * auxPoly ℂ k (n + m - (j : ℕ))
              = ∑ j : Fin (m + 1), q j * auxPoly ℂ k (n + m - (j : ℕ)) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                rw [hq' j, mul_assoc]
            _ = 0 := hzero n hn).resolve_left hX1_ne
      obtain ⟨n, hn, hne⟩ := ih (∑ j, (q' j).natDegree) (lt_of_lt_of_le hsum_lt hD)
        q' le_rfl ⟨j₀, hq'j₀⟩ N
      exact hne (hq'0 n hn)
    · push Not at hneg1
      obtain ⟨j₁, hj₁⟩ := hneg1
      let lam : Fin k → ℂ := charRootNegOne k
      let α : Fin k → ℂ := auxBinetCoeff lam
      have hsplit : charPolyAux k (-1) =
          ∏ j : Fin k, (Polynomial.X - Polynomial.C (lam j)) :=
        charPolyAux_neg_one_eq_prod (by omega : 1 ≤ k)
      have hinj : Function.Injective lam := charRootNegOne_injective k
      have hα_ne : ∀ l : Fin k, α l ≠ 0 := fun l ↦
        div_ne_zero (pow_ne_zero k (charRootNegOne_ne_zero k l))
          (Finset.prod_ne_zero_iff.mpr fun i hi ↦
            sub_ne_zero.mpr (hinj.ne (Finset.ne_of_mem_erase hi).symm))
      have hvand : ∀ i : Fin k,
          ∑ l : Fin k,
            (α l * (lam l) ^ N *
              ∑ j : Fin (m + 1), (q j).eval (-1) * (lam l) ^ (m - (j : ℕ))) *
                (lam l) ^ (i : ℕ) = 0 := by
        intro i
        have hev := congrArg (Polynomial.eval (-1 : ℂ)) (hzero (N + (i : ℕ)) (by omega))
        rw [Polynomial.eval_zero, Polynomial.eval_finsetSum] at hev
        have hev' :
            (∑ j : Fin (m + 1),
              (q j).eval (-1) * (auxPoly ℂ k (N + (i : ℕ) + m - (j : ℕ))).eval (-1)) = 0 := by
          simpa only [Polynomial.eval_mul] using hev
        have hexp : ∀ l : Fin k, ∀ j : Fin (m + 1),
            (lam l) ^ (N + (i : ℕ) + m - (j : ℕ)) =
              (lam l) ^ N * (lam l) ^ (m - (j : ℕ)) * (lam l) ^ (i : ℕ) := by
          intro l j
          have hj : (j : ℕ) ≤ m := by omega
          have hpow : N + (i : ℕ) + m - (j : ℕ) = N + (m - (j : ℕ)) + (i : ℕ) := by omega
          rw [hpow, pow_add, pow_add]
        calc (∑ l : Fin k,
              (α l * (lam l) ^ N *
                ∑ j : Fin (m + 1), (q j).eval (-1) * (lam l) ^ (m - (j : ℕ))) *
                  (lam l) ^ (i : ℕ))
            = ∑ l : Fin k, ∑ j : Fin (m + 1),
                (q j).eval (-1) * (α l * (lam l) ^ (N + (i : ℕ) + m - (j : ℕ))) := by
              refine Finset.sum_congr rfl fun l _ ↦ ?_
              rw [Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [hexp l j]; ring
          _ = ∑ j : Fin (m + 1), (q j).eval (-1) *
                ∑ l : Fin k, α l * (lam l) ^ (N + (i : ℕ) + m - (j : ℕ)) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [← Finset.mul_sum]
          _ = ∑ j : Fin (m + 1),
                (q j).eval (-1) * (auxPoly ℂ k (N + (i : ℕ) + m - (j : ℕ))).eval (-1) := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [auxPoly_eval_eq_sum_auxBinetCoeff (by omega : 1 ≤ k) (-1) lam hsplit hinj]
          _ = 0 := hev'
      have hcoeff0 : ∀ l : Fin k,
          α l * (lam l) ^ N *
            ∑ j : Fin (m + 1), (q j).eval (-1) * (lam l) ^ (m - (j : ℕ)) = 0 :=
        congrFun (Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hinj hvand)
      let Q : ℂ[X] :=
        ∑ j : Fin (m + 1), Polynomial.C ((q j).eval (-1)) * Polynomial.X ^ (m - (j : ℕ))
      have hQ_root : ∀ l : Fin k, Q.IsRoot (lam l) := fun l ↦ by
        rw [Polynomial.IsRoot.def]
        dsimp [Q]
        simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X]
        exact (mul_eq_zero.mp (hcoeff0 l)).resolve_left
          (mul_ne_zero (hα_ne l) (pow_ne_zero N (charRootNegOne_ne_zero k l)))
      have hQ_coeff : Q.coeff (m - (j₁ : ℕ)) = (q j₁).eval (-1) := by
        dsimp [Q]
        rw [Polynomial.finsetSum_coeff]
        simp only [Polynomial.coeff_C_mul_X_pow]
        rw [Finset.sum_eq_single j₁]
        · simp
        · intro j _ hij
          have hj_le : (j : ℕ) ≤ m := by omega
          have hj₁_le : (j₁ : ℕ) ≤ m := by omega
          split_ifs with heq
          · exact False.elim (hij (Fin.ext (by omega)))
          · rfl
        · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
      have hQ_ne : Q ≠ 0 := fun h0 ↦ hj₁ (by rw [← hQ_coeff, h0, Polynomial.coeff_zero])
      have hQ_deg : Q.natDegree ≤ m := by
        refine (Polynomial.natDegree_sum_le _ _).trans ?_
        rw [Finset.fold_max_le]
        exact ⟨Nat.zero_le m, fun j _ ↦
          (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.sub_le _ _)⟩
      have hsub : (Finset.univ.image lam) ⊆ Q.roots.toFinset := by
        intro w hw
        obtain ⟨l, -, rfl⟩ := Finset.mem_image.mp hw
        exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hQ_ne).mpr (hQ_root l))
      have hcard_k : (Finset.univ.image lam).card = k := by
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
      have hcard_le : k ≤ m := by
        calc k = (Finset.univ.image lam).card := hcard_k.symm
          _ ≤ Q.roots.toFinset.card := Finset.card_le_card hsub
          _ ≤ Q.roots.card := Multiset.toFinset_card_le _
          _ ≤ Q.natDegree := Polynomial.card_roots' _
          _ ≤ m := hQ_deg
      omega

/-- Global minimality for `auxPoly ℂ k` ($k \ge 2$): $\{P_n\}$ satisfies no eventual polynomial
recurrence of order strictly less than $k$. -/
theorem auxPoly_minimal {k : ℕ} (hk : 2 ≤ k) :
    ∀ m < k, ∀ q : Fin (m + 1) → ℂ[X], (∃ j, q j ≠ 0) → ∀ N : ℕ, ∃ n ≥ N,
      ∑ j : Fin (m + 1), q j * auxPoly ℂ k (n + m - (j : ℕ)) ≠ 0 :=
  fun _ hm q hq N ↦ auxPoly_minimal_aux hk hm _ q le_rfl hq N

/-- For $k \ge 1$, the characteristic polynomial `charPolyAux k (-1)` at $z = -1$ is separable. -/
theorem separable_charPolyAux_neg_one {k : ℕ} (hk : 1 ≤ k) :
    (charPolyAux k (-1)).Separable := by
  rw [charPolyAux_neg_one_eq_prod hk]
  exact Polynomial.separable_prod
    (fun _ _ hij ↦ Polynomial.pairwise_coprime_X_sub_C (charRootNegOne_injective k) hij)
    (fun _ ↦ Polynomial.separable_X_sub_C)

/-- Global non-proportionality for `charPolyAux k` ($k \ge 2$): for every unimodular constant
$\omega \ne 1$, cofinitely many $z \in \mathbb{C}$ have `charPolyAux k z` separable with no pair
of nonzero characteristic roots $\mu$ and $\omega \mu$. -/
theorem nondeg_charPolyAux {k : ℕ} (hk : 2 ≤ k) :
    ∀ ω : ℂ, ‖ω‖ = 1 → ω ≠ 1 → ∃ᶠ z in Filter.cofinite,
      (charPolyAux k z).Separable ∧
        ∀ μ : ℂ, μ ≠ 0 → (charPolyAux k z).IsRoot μ →
          ¬ (charPolyAux k z).IsRoot (ω * μ) := by
  intro ω hω hω1
  have hω0 : ω ≠ 0 := norm_ne_zero_iff.mp (by rw [hω]; exact one_ne_zero)
  have hsep_ev : ∀ᶠ z in Filter.cofinite, (charPolyAux k z).Separable := by
    have hsep_rec := Polynomial.cofinite_separable_linearRecurrenceCharPoly (by omega : 1 ≤ k)
      (fun j : Fin k ↦ Polynomial.X ^ (j : ℕ))
      ⟨(-1 : ℂ), by
        change (recurrenceCharPoly (fun j : Fin k ↦ Polynomial.X ^ (j : ℕ)) (-1)).Separable
        rw [recurrenceCharPoly_X_pow]
        exact separable_charPolyAux_neg_one (by omega : 1 ≤ k)⟩
    refine hsep_rec.mono fun z hz ↦ ?_
    change (recurrenceCharPoly (fun j : Fin k ↦ Polynomial.X ^ (j : ℕ)) z).Separable at hz
    rwa [recurrenceCharPoly_X_pow] at hz
  let bad : Set ℂ :=
    {z : ℂ | ∃ μ : ℂ, μ ≠ 0 ∧ (charPolyAux k z).IsRoot μ ∧ (charPolyAux k z).IsRoot (ω * μ)}
  have hbad_fin : bad.Finite := by
    have hrel_of_mem : ∀ z ∈ bad, ∃ μ : ℂ, μ ≠ 0 ∧
        μ ^ (k + 1) - (1 + z) * μ ^ k + z ^ k = 0 ∧
        (ω ^ (k + 1) - 1) * μ = (1 + z) * (ω ^ k - 1) := by
      rintro z ⟨μ, hμ0, hμ_root, hωμ_root⟩
      have heval : ∀ mu : ℂ, (charPolyAux k z).IsRoot mu →
          mu ^ (k + 1) - (1 + z) * mu ^ k + z ^ k = 0 := fun mu hroot ↦ by
        have hmul := congrArg (Polynomial.eval mu) (X_sub_C_mul_charPolyAux (by omega : 1 ≤ k) z)
        have hr : (charPolyAux k z).eval mu = 0 := hroot
        simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_add,
          Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_pow, hr, mul_zero] at hmul
        exact hmul.symm
      have h1 := heval μ hμ_root
      have h2 := heval (ω * μ) hωμ_root
      rw [mul_pow, mul_pow] at h2
      have hdiff : ((ω ^ (k + 1) - 1) * μ - (1 + z) * (ω ^ k - 1)) * μ ^ k = 0 := by
        calc ((ω ^ (k + 1) - 1) * μ - (1 + z) * (ω ^ k - 1)) * μ ^ k
            = (ω ^ (k + 1) * μ ^ (k + 1) - (1 + z) * (ω ^ k * μ ^ k) + z ^ k) -
                (μ ^ (k + 1) - (1 + z) * μ ^ k + z ^ k) := by
              rw [pow_succ μ k]; ring
          _ = 0 := by rw [h2, h1, sub_self]
      have hlin : (ω ^ (k + 1) - 1) * μ = (1 + z) * (ω ^ k - 1) :=
        sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right (pow_ne_zero k hμ0))
      exact ⟨μ, hμ0, h1, hlin⟩
    by_cases hωk1 : ω ^ (k + 1) = 1
    · have hωk_ne : ω ^ k ≠ 1 := fun h1 ↦ hω1 <| by
        calc ω = ω ^ k * ω := by rw [h1, one_mul]
          _ = ω ^ (k + 1) := by rw [← pow_succ]
          _ = 1 := hωk1
      have hsub : bad ⊆ {(-1 : ℂ)} := by
        intro z hz
        obtain ⟨μ, -, -, hlin⟩ := hrel_of_mem z hz
        rw [hωk1, sub_self, zero_mul] at hlin
        have h1z : 1 + z = 0 := (mul_eq_zero.mp hlin.symm).resolve_right (sub_ne_zero.mpr hωk_ne)
        exact Set.mem_singleton_iff.mpr (eq_neg_of_add_eq_zero_right h1z)
      exact (Set.finite_singleton (-1 : ℂ)).subset hsub
    · by_cases hωk : ω ^ k = 1
      · have hempty : bad = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun z hz ↦ by
          obtain ⟨μ, hμ0, -, hlin⟩ := hrel_of_mem z hz
          rw [hωk, sub_self, mul_zero] at hlin
          exact hμ0 ((mul_eq_zero.mp hlin).resolve_left (sub_ne_zero.mpr hωk1))
        rw [hempty]
        exact Set.finite_empty
      · let c : ℂ := (ω ^ k - 1) / (ω ^ (k + 1) - 1)
        have hc0 : c ≠ 0 := div_ne_zero (sub_ne_zero.mpr hωk) (sub_ne_zero.mpr hωk1)
        have hc1 : c ≠ 1 := fun h1 ↦ by
          have heq : ω ^ k - 1 = ω ^ (k + 1) - 1 := (div_eq_one_iff_eq (sub_ne_zero.mpr hωk1)).mp h1
          have hmul0 : ω ^ k * (ω - 1) = 0 := by
            calc ω ^ k * (ω - 1) = (ω ^ (k + 1) - 1) - (ω ^ k - 1) := by
                  rw [pow_succ]; ring
              _ = 0 := by rw [heq, sub_self]
          exact hω1 (sub_eq_zero.mp ((mul_eq_zero.mp hmul0).resolve_left (pow_ne_zero k hω0)))
        let P : ℂ[X] :=
          Polynomial.C (c ^ (k + 1) - c ^ k) * (1 + Polynomial.X) ^ (k + 1) + Polynomial.X ^ k
        have hP_coeff : P.coeff (k + 1) = c ^ (k + 1) - c ^ k := by
          have h1X_eq : (1 + Polynomial.X : ℂ[X]) = Polynomial.X + Polynomial.C 1 := by
            rw [Polynomial.C_1, add_comm]
          have hmon : ((1 + Polynomial.X : ℂ[X]) ^ (k + 1)).Monic := by
            rw [h1X_eq]; exact (Polynomial.monic_X_add_C (1 : ℂ)).pow (k + 1)
          have hdeg : ((1 + Polynomial.X : ℂ[X]) ^ (k + 1)).natDegree = k + 1 := by
            rw [h1X_eq, Polynomial.Monic.natDegree_pow (Polynomial.monic_X_add_C (1 : ℂ)),
              Polynomial.natDegree_X_add_C, mul_one]
          have hcoeff1 : ((1 + Polynomial.X : ℂ[X]) ^ (k + 1)).coeff (k + 1) = 1 := by
            simpa [Polynomial.leadingCoeff, hdeg] using hmon.leadingCoeff
          dsimp [P]
          rw [Polynomial.coeff_C_mul, hcoeff1, mul_one, Polynomial.coeff_X_pow]
          split_ifs with h
          · omega
          · exact add_zero _
        have hP_ne : P ≠ 0 := fun h0 ↦ by
          have hc_ne : c ^ (k + 1) - c ^ k ≠ 0 := by
            rw [pow_succ', show c * c ^ k - c ^ k = c ^ k * (c - 1) by ring]
            exact mul_ne_zero (pow_ne_zero k hc0) (sub_ne_zero.mpr hc1)
          exact hc_ne (by rw [← hP_coeff, h0, Polynomial.coeff_zero])
        have hsub : bad ⊆ (P.roots.toFinset : Set ℂ) := by
          intro z hz
          obtain ⟨μ, -, h1, hlin⟩ := hrel_of_mem z hz
          have hμ_eq : μ = c * (1 + z) := by
            dsimp [c]
            have hne : ω ^ (k + 1) - 1 ≠ 0 := sub_ne_zero.mpr hωk1
            rw [div_mul_eq_mul_div, eq_div_iff hne, mul_comm μ, hlin, mul_comm]
          have hPz : P.eval z = 0 := by
            rw [hμ_eq, mul_pow, mul_pow, pow_succ (1 + z) k] at h1
            dsimp [P]
            simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
              Polynomial.eval_pow, Polynomial.eval_one, Polynomial.eval_X]
            rw [pow_succ (1 + z) k]
            linear_combination h1
          exact Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr
            ((Polynomial.mem_roots hP_ne).mpr hPz))
        exact P.roots.toFinset.finite_toSet.subset hsub
  have hbad_ev : ∀ᶠ z in Filter.cofinite, z ∉ bad :=
    Filter.eventually_cofinite.mpr (hbad_fin.subset fun _ hz ↦ not_not.mp hz)
  refine ((hsep_ev.and hbad_ev).mono fun z ⟨hsep, hnot⟩ ↦ ?_).frequently
  refine ⟨hsep, fun μ hμ0 hμ_root hωμ_root ↦ hnot ⟨μ, hμ0, hμ_root, hωμ_root⟩⟩

/-! ## 4. Proof that $z = -1$ is a Limit of Zeros of $P_n$ and Unboundedness of Roots of $R_n(p)$ -/

/-- For any fixed $k \ge 2$, $z = -1$ is a limit of zeros of the transformed polynomial sequence
`auxPoly ℂ k`. -/
theorem isLimitOfZeros_auxPoly_neg_one {k : ℕ} (hk : 2 ≤ k) :
    Polynomial.IsLimitOfZeros (auxPoly ℂ k) (-1) := by
  let f : Fin k → ℂ[X] := fun j ↦ Polynomial.X ^ (j : ℕ)
  let init : Fin k → ℂ[X] := fun j ↦ (1 + Polynomial.X) ^ (j : ℕ)
  have hseq : auxPoly ℂ k = polyRecurrence f init :=
    funext (auxPoly_eq_polyRecurrence (by omega : 1 ≤ k))
  have hmin : ∀ m < k, ∀ q : Fin (m + 1) → ℂ[X], (∃ j, q j ≠ 0) → ∀ N : ℕ, ∃ n ≥ N,
      ∑ j : Fin (m + 1), q j * polyRecurrence f init (n + m - (j : ℕ)) ≠ 0 := by
    intro m hm q hq N
    dsimp only [f, init]
    simpa only [← auxPoly_eq_polyRecurrence (by omega : 1 ≤ k)] using
      auxPoly_minimal hk m hm q hq N
  have hsep : ∃ z : ℂ, (recurrenceCharPoly f z).Separable := by
    refine ⟨(-1 : ℂ), ?_⟩
    dsimp only [f]
    rw [recurrenceCharPoly_X_pow]
    exact separable_charPolyAux_neg_one (by omega : 1 ≤ k)
  have hnondeg : ∀ ω : ℂ, ‖ω‖ = 1 → ω ≠ 1 → ∃ᶠ z in Filter.cofinite,
      (recurrenceCharPoly f z).Separable ∧
        ∀ μ : ℂ, μ ≠ 0 → (recurrenceCharPoly f z).IsRoot μ →
          ¬ (recurrenceCharPoly f z).IsRoot (ω * μ) := by
    dsimp only [f]
    simpa only [recurrenceCharPoly_X_pow] using nondeg_charPolyAux hk
  rw [hseq, beraha_kahane_weiss_polyRecurrence hk f init hmin hsep hnondeg (-1)]
  have hsplit : recurrenceCharPoly f (-1) =
      ∏ j : Fin k, (Polynomial.X - Polynomial.C (charRootNegOne k j)) := by
    dsimp only [f]
    rw [recurrenceCharPoly_X_pow]
    exact charPolyAux_neg_one_eq_prod (by omega : 1 ≤ k)
  have h01 : (⟨0, by omega⟩ : Fin k) ≠ ⟨1, by omega⟩ := by
    intro h; have := congrArg Fin.val h; simp at this
  refine ⟨charRootNegOne k, hsplit, Or.inr ⟨⟨0, by omega⟩, ⟨1, by omega⟩, h01, ?_, fun l ↦ ?_⟩⟩
  · simp
  · simp

/-- For any fixed $k \ge 2$, $z = -1$ belongs to the root limit set
`{x : ℂ | Polynomial.IsLimitOfZeros (auxPoly ℂ k) x}`. -/
theorem neg_one_mem_rootLimitSet_auxPoly {k : ℕ} (hk : 2 ≤ k) :
    (-1 : ℂ) ∈ {x : ℂ | Polynomial.IsLimitOfZeros (auxPoly ℂ k) x} :=
  isLimitOfZeros_auxPoly_neg_one hk

/-- For any fixed $k \ge 2$, there exists a sequence of complex numbers $\{z_n\}_{n \ge 0}$
converging to $-1$ such that $P_n(z_n) = 0$ for every $n \ge 1$. -/
theorem exists_isRoot_auxPoly_tendsto_neg_one {k : ℕ} (hk : 2 ≤ k) :
    ∃ z : ℕ → ℂ, Filter.Tendsto z Filter.atTop (𝓝 (-1 : ℂ)) ∧
      ∀ n ≥ 1, (auxPoly ℂ k n).IsRoot (z n) :=
  (Polynomial.isLimitOfZeros_iff_forall_ge_one (fun _ hn ↦ one_le_natDegree_auxPoly ℂ hk hn)).mp
    (isLimitOfZeros_auxPoly_neg_one hk)

/-- Along the subsequence $n = m(k + 1)$ ($m \ge 1$), there exists a sequence of complex roots
$p_m$ of the reliability polynomials $\mathrm{Rel}(k, m(k + 1); p)$ such that
$\lim_{m \to \infty} |p_m| = \infty$. -/
theorem exists_isRoot_relPoly_mul_add_one_tendsto_norm_atTop {k : ℕ} (hk : 2 ≤ k) :
    ∃ p : ℕ → ℂ, (∀ m ≥ 1, (relPoly ℂ k (m * (k + 1))).IsRoot (p m)) ∧
      Filter.Tendsto (fun m ↦ ‖p m‖) Filter.atTop Filter.atTop := by
  obtain ⟨z, hz_lim, hz_root⟩ := exists_isRoot_auxPoly_tendsto_neg_one hk
  let sub : ℕ → ℕ := fun m ↦ m * (k + 1)
  have hsub_mono : StrictMono sub := fun a b hab ↦ Nat.mul_lt_mul_of_pos_right hab (by omega)
  let p : ℕ → ℂ := fun m ↦ 1 / (z (sub m) + 1)
  have hz_sub_root : ∀ m ≥ 1, (auxPoly ℂ k (sub m)).IsRoot (z (sub m)) := fun m hm ↦
    hz_root (sub m) (by dsimp [sub]; nlinarith)
  have hz_sub_ne : ∀ m ≥ 1, z (sub m) ≠ -1 := fun m hm hEq ↦
    not_isRoot_neg_one_auxPoly_mul_add_one ℂ hk m (hEq ▸ hz_sub_root m hm)
  refine ⟨p, fun m hm ↦
    (isRoot_relPoly_of_isRoot_auxPoly (by omega) (hz_sub_ne m hm) (hz_sub_root m hm)).2, ?_⟩
  rw [Filter.tendsto_atTop_atTop]; intro M
  let ε : ℝ := 1 / (max M 1 + 1)
  have hMax_pos : 0 < max M 1 + 1 := by
    have : (1 : ℝ) ≤ max M 1 := le_max_right M 1; linarith
  have hε_pos : 0 < ε := one_div_pos.mpr hMax_pos
  have hz_sub_lim : Filter.Tendsto (fun m ↦ z (sub m)) Filter.atTop (𝓝 (-1 : ℂ)) :=
    hz_lim.comp hsub_mono.tendsto_atTop
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hz_sub_lim ε hε_pos
  refine ⟨max N 1, fun m hm ↦ ?_⟩
  have hmN : N ≤ m := (le_max_left N 1).trans hm
  have hm1 : 1 ≤ m := (le_max_right N 1).trans hm
  have hdist : ‖z (sub m) + 1‖ < ε := by simpa [dist_eq_norm, sub_neg_eq_add] using hN m hmN
  have hpos_denom : 0 < ‖z (sub m) + 1‖ :=
    norm_pos_iff.mpr fun h0 ↦ hz_sub_ne m hm1 (by linear_combination h0)
  have hnorm_p : ‖p m‖ = 1 / ‖z (sub m) + 1‖ := by dsimp [p]; rw [norm_div, norm_one]
  rw [hnorm_p]
  have hlt : max M 1 + 1 < 1 / ‖z (sub m) + 1‖ := by
    simpa [ε, one_div_one_div] using one_div_lt_one_div_of_lt hpos_denom hdist
  have hM_le : M ≤ max M 1 := le_max_left M 1
  linarith

/-- The set $\bigcup_{n \ge k} \{p \in \mathbb{C} \mid \mathrm{Rel}(k, n; p) = 0\}$ of all complex
roots of the reliability polynomials of linear consecutive-$k$-out-of-$n$:$F$ systems for
$n \ge k$. -/
def relPolyRootUnion (k : ℕ) : Set ℂ := {p : ℂ | ∃ n ≥ k, (relPoly ℂ k n).IsRoot p}

/-- Membership characterization for `relPolyRootUnion k`. -/
@[simp, grind =]
theorem mem_relPolyRootUnion_iff {k : ℕ} {p : ℂ} :
    p ∈ relPolyRootUnion k ↔ ∃ n ≥ k, (relPoly ℂ k n).IsRoot p := Iff.rfl

/-- For any fixed $k \ge 2$ and any real bound $M$, there exist $n \ge k$ and a complex root $p$
of $\mathrm{Rel}(k, n; p)$ with $|p| > M$. -/
theorem forall_exists_ge_isRoot_relPoly_lt_norm {k : ℕ} (hk : 2 ≤ k) (M : ℝ) :
    ∃ n ≥ k, ∃ p : ℂ, (relPoly ℂ k n).IsRoot p ∧ M < ‖p‖ := by
  obtain ⟨p, hp_root, hp_lim⟩ := exists_isRoot_relPoly_mul_add_one_tendsto_norm_atTop hk
  obtain ⟨N, hN⟩ := Filter.tendsto_atTop_atTop.mp hp_lim (M + 1)
  have hm1 : 1 ≤ max N 1 := le_max_right N 1
  refine ⟨max N 1 * (k + 1), by nlinarith, p (max N 1), hp_root (max N 1) hm1, ?_⟩
  have hge := hN (max N 1) (le_max_left N 1); linarith

/-- **Theorem 2.** For any fixed $k \ge 2$, the set of complex roots of all the reliability
polynomials $\mathrm{Rel}(k, n; p)$ ($n \ge k$) is unbounded in $\mathbb{C}$. -/
theorem not_isBounded_relPolyRootUnion {k : ℕ} (hk : 2 ≤ k) :
    ¬ Bornology.IsBounded (relPolyRootUnion k) := by
  rw [Metric.isBounded_iff_subset_closedBall (0 : ℂ)]
  rintro ⟨M, hM⟩
  obtain ⟨n, hn, p, hroot, hgt⟩ := forall_exists_ge_isRoot_relPoly_lt_norm hk M
  have hmem : p ∈ Metric.closedBall (0 : ℂ) M := hM ⟨n, hn, hroot⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hmem; linarith

end Papers.arxiv_2208_14173
