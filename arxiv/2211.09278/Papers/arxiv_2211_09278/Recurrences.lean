module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claudio Pita-Ruiz, "On bi-variate
   poly-Bernoulli polynomials", arXiv:2211.09278, https://arxiv.org/abs/2211.09278, DOI:
   https://doi.org/10.46298/cm.10327. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2211_09278.PolyBernoulliBivar

/-!
# First Generalized Recurrence and Carlitz Identity for Bi-Variate Poly-Bernoulli Polynomials

This module formalizes the first part of Section 4 of Claudio Pita-Ruiz,
*On bi-variate poly-Bernoulli polynomials* (`arXiv:2211.09278v2`), over arbitrary commutative
$\mathbb{Q}$-algebras $R$: the recursive rational coefficients $\mathcal{R}_{\mu, k}(y)$, the
first generalized recurrence for bi-variate poly-Bernoulli polynomials, its shifted univariate
and Bernoulli-number specializations, Carlitz's identity, and closed evaluations at orders
$k = 0$ and $k = -1$.

## Main declarations

- `Papers.arxiv_2211_09278.recurrenceRAux`, `Papers.arxiv_2211_09278.recurrenceR`,
  `Papers.arxiv_2211_09278.recurrenceR_zero`, `Papers.arxiv_2211_09278.recurrenceR_one`,
  `Papers.arxiv_2211_09278.recurrenceR_zero_order`,
  `Papers.arxiv_2211_09278.recurrenceR_neg_one_order`: the recursive coefficients
  $\mathcal{R}_{\mu, k}(y)$ and their closed evaluations at $\mu = 0, 1$ and $k = 0, -1$.
- `Papers.arxiv_2211_09278.prop4_2`, `Papers.arxiv_2211_09278.prop4_2_q_one`,
  `Papers.arxiv_2211_09278.erratum_eq_4_51_counterexample`,
  `Papers.arxiv_2211_09278.prop4_2_q_two`: the first generalized recurrence for
  $B_{p_1, p_2}^{(k)}(x_1, x_2)$, its $q = 1$ and $q = 2$ specializations, and explicit
  counterexamples to the literally printed `\eqref{4.51}`.
- `Papers.arxiv_2211_09278.prop4_2_eq_sum_uni`,
  `Papers.arxiv_2211_09278.prop4_2_eq_sum_uni_self`,
  `Papers.arxiv_2211_09278.prop4_2_eq_sum_uni_zero`,
  `Papers.arxiv_2211_09278.carlitz_identity`,
  `Papers.arxiv_2211_09278.polyBernoulliBivar_one_zero_eq`,
  `Papers.arxiv_2211_09278.prop4_2_one_zero_one`,
  `Papers.arxiv_2211_09278.prop4_2_one_zero_one_explicit`: univariate-shifted forms,
  Carlitz's classical identity and its bi-variate polynomial formulation, and order-$1$
  specializations at $(1, 0)$ and $(0, 1)$.
- `Papers.arxiv_2211_09278.prop4_2_zero_order`,
  `Papers.arxiv_2211_09278.prop4_2_neg_one_order`: closed evaluations of the first generalized
  recurrence at orders $k = 0$ and $k = -1$ via standard Lean axioms.

## Source correspondence

Source file: `CiM_760_Pita_Ruiz.tex` (`arXiv:2211.09278v2`):

- Section 4, L628–631, L680–685 (`\eqref{4.5}`), L757–762: `recurrenceRAux`, `recurrenceR`,
  `recurrenceR_neg_one`, `recurrenceR_natCast_succ`, `recurrenceR_zero`, `recurrenceR_one`,
  `recurrenceR_zero_order`, `recurrenceR_neg_one_order`.
- Section 4, `Proposition \ref{Prop4.2}` (`\eqref{4.3}`–`\eqref{4.65}` and L744–762):
  `prop4_2_fst`, `prop4_2_snd`, `prop4_2`, `prop4_2_q_one` (repaired `\eqref{4.51}`),
  `erratum_eq_4_51_counterexample`, `prop4_2_q_two`, `prop4_2_eq_sum_uni`,
  `prop4_2_eq_sum_uni_self`, `prop4_2_eq_sum_uni_zero`, `carlitz_identity`,
  `polyBernoulliBivar_one_zero_eq`, `prop4_2_one_zero_one`, `prop4_2_one_zero_one_explicit`,
  `prop4_2_zero_order`, `prop4_2_neg_one_order`.

## Formalization Notes

- Section 4, `\eqref{4.51}` (L691): the printed right-hand side writes
  `S_{1, x_1}^{1, x_2, p_2}(p_1, k)` in place of `S_{1, x_1}^{1, x_2, p_2}(p_1, l)`. The
  literally printed identity fails, e.g., at the non-degenerate positive parameters
  `(p₁, p₂, k, x₁, x₂) = (1, 1, 1, 1, 2)` (`-1/2 ≠ -2`), as well as `(1, 0, 1, 0, 0)`
  (`1/6 ≠ -1/3`) and `(1, 1, 0, 0, 0)` (`-1 ≠ 0`), proved in `erratum_eq_4_51_counterexample`;
  the repaired formula with `l` is proved in `prop4_2_q_one`.
-/

public section

open Finset Polynomial

namespace Papers.arxiv_2211_09278

/-! ### Recursive Coefficients -/

section RecurrenceCoefficients

/-- Auxiliary natural-number-indexed sequence computing $\mathcal{R}_{n - 1, k}(y) \in \mathbb{Q}$
with base value $\mathcal{R}_{-1, k}(y) = -1$ at $n = 0$. -/
def recurrenceRAux (k : ℤ) : ℕ → ℕ → ℚ
  | 0, _ => -1
  | n + 1, y =>
    (y : ℚ) * ((y + n + 2 : ℕ) : ℚ) ^ k * recurrenceRAux k n y -
      ((y + 1 : ℕ) : ℚ) ^ (k + 1) * recurrenceRAux k n (y + 1)

/-- Base value of `recurrenceRAux` at index `0`. -/
@[simp, grind =]
theorem recurrenceRAux_zero (k : ℤ) (y : ℕ) : recurrenceRAux k 0 y = -1 := by
  rfl

/-- Successor recurrence of `recurrenceRAux`. -/
theorem recurrenceRAux_succ (k : ℤ) (n y : ℕ) :
    recurrenceRAux k (n + 1) y =
      (y : ℚ) * ((y + n + 2 : ℕ) : ℚ) ^ k * recurrenceRAux k n y -
        ((y + 1 : ℕ) : ℚ) ^ (k + 1) * recurrenceRAux k n (y + 1) := by
  rfl

/-- The recursive coefficient $\mathcal{R}_{\mu, k}(y) \in \mathbb{Q}$ defined for
$\mu \ge -1$ by $\mathcal{R}_{-1, k}(y) = -1$ and
$\mathcal{R}_{\mu, k}(y) = y (y + \mu + 2)^k \mathcal{R}_{\mu - 1, k}(y) -
(y + 1)^{k + 1} \mathcal{R}_{\mu - 1, k}(y + 1)$ for $\mu \ge 0$ (returning `0` for
$\mu < -1$). -/
def recurrenceR (μ k : ℤ) (y : ℕ) : ℚ :=
  if -1 ≤ μ then recurrenceRAux k (μ + 1).toNat y else 0

/-- Definitional unfolding of `recurrenceR`. -/
theorem recurrenceR_def (μ k : ℤ) (y : ℕ) :
    recurrenceR μ k y = if -1 ≤ μ then recurrenceRAux k (μ + 1).toNat y else 0 := by
  rfl

/-- Base evaluation $\mathcal{R}_{-1, k}(y) = -1$. -/
@[simp, grind =]
theorem recurrenceR_neg_one (k : ℤ) (y : ℕ) : recurrenceR (-1) k y = -1 := by
  simp [recurrenceR_def]

/-- Vanishing of `recurrenceR` for $\mu < -1$. -/
theorem recurrenceR_of_lt_neg_one {μ : ℤ} (hμ : μ < -1) (k : ℤ) (y : ℕ) :
    recurrenceR μ k y = 0 := by
  rw [recurrenceR_def, ite_eq_right (fun h ↦ absurd h (not_le.mpr hμ))]

/-- Evaluation of `recurrenceR` at a natural number index $\mu = n$. -/
theorem recurrenceR_natCast_eq_aux (n : ℕ) (k : ℤ) (y : ℕ) :
    recurrenceR (n : ℤ) k y = recurrenceRAux k (n + 1) y := by
  have hle : (-1 : ℤ) ≤ (n : ℤ) := by omega
  have hto : ((n : ℤ) + 1).toNat = n + 1 := by omega
  simp [recurrenceR_def, hle, hto]

/-- Recursive relation for `recurrenceR` at nonnegative integer indices $\mu = n \in \mathbb{N}$. -/
theorem recurrenceR_natCast_succ (n : ℕ) (k : ℤ) (y : ℕ) :
    recurrenceR (n : ℤ) k y =
      (y : ℚ) * ((y + n + 2 : ℕ) : ℚ) ^ k * recurrenceR ((n : ℤ) - 1) k y -
        ((y + 1 : ℕ) : ℚ) ^ (k + 1) * recurrenceR ((n : ℤ) - 1) k (y + 1) := by
  rw [recurrenceR_natCast_eq_aux, recurrenceRAux_succ]
  have hle : (-1 : ℤ) ≤ (n : ℤ) - 1 := by omega
  have hto : ((n : ℤ) - 1 + 1).toNat = n := by omega
  simp only [recurrenceR_def, hle, ↓reduceIte, hto]

/-- Explicit formula at $\mu = 0$: $\mathcal{R}_{0, k}(y) = (y + 1)^{k + 1} - y (y + 2)^k$. -/
theorem recurrenceR_zero (k : ℤ) (y : ℕ) :
    recurrenceR 0 k y = ((y + 1 : ℕ) : ℚ) ^ (k + 1) - (y : ℚ) * ((y + 2 : ℕ) : ℚ) ^ k := by
  have h := recurrenceR_natCast_succ 0 k y
  simp only [Nat.cast_zero, add_zero, zero_sub, recurrenceR_neg_one] at h
  rw [h]
  ring

/-- Explicit formula at $\mu = 1$:
$\mathcal{R}_{1, k}(y) = (2 y + 1)(y + 1)^{k + 1}(y + 3)^k - y^2 (y + 2)^k (y + 3)^k -
(y + 1)^{k + 1}(y + 2)^{k + 1}$. -/
theorem recurrenceR_one (k : ℤ) (y : ℕ) :
    recurrenceR 1 k y =
      (2 * (y : ℚ) + 1) * ((y + 1 : ℕ) : ℚ) ^ (k + 1) * ((y + 3 : ℕ) : ℚ) ^ k -
        (y : ℚ) ^ 2 * ((y + 2 : ℕ) : ℚ) ^ k * ((y + 3 : ℕ) : ℚ) ^ k -
        ((y + 1 : ℕ) : ℚ) ^ (k + 1) * ((y + 2 : ℕ) : ℚ) ^ (k + 1) := by
  have h := recurrenceR_natCast_succ 1 k y
  have hsub : (1 : ℤ) - 1 = 0 := rfl
  rw [Nat.cast_one, hsub, recurrenceR_zero, recurrenceR_zero] at h
  rw [h]
  have h2 : y + 1 + 1 = y + 2 := by omega
  have h3 : y + 1 + 2 = y + 3 := by omega
  rw [h2, h3]
  push_cast
  ring

/-- Closed evaluation at order $k = 0$: $\mathcal{R}_{\mu, 0}(y) = (-1)^\mu$ for
$\mu \in \mathbb{N}$. -/
theorem recurrenceR_zero_order (μ y : ℕ) : recurrenceR (μ : ℤ) 0 y = (-1 : ℚ) ^ μ := by
  induction μ generalizing y with
  | zero =>
    rw [Nat.cast_zero, recurrenceR_zero]
    norm_num
  | succ μ ih =>
    rw [recurrenceR_natCast_succ]
    have hsub : ((μ + 1 : ℕ) : ℤ) - 1 = (μ : ℤ) := by omega
    rw [hsub, ih y, ih (y + 1)]
    norm_num
    rw [pow_succ']
    ring

/-- Closed evaluation at order $k = -1$:
$\mathcal{R}_{\mu, -1}(y) = (-1)^\mu 2^{\mu + 1} / \prod_{i = 2}^{\mu + 2} (y + i)$ for
$\mu \in \mathbb{N}$. -/
theorem recurrenceR_neg_one_order (μ y : ℕ) :
    recurrenceR (μ : ℤ) (-1) y =
      (-1 : ℚ) ^ μ * 2 ^ (μ + 1) / ∏ i ∈ Finset.Icc 2 (μ + 2), ((y + i : ℕ) : ℚ) := by
  induction μ generalizing y with
  | zero =>
    rw [Nat.cast_zero, recurrenceR_zero]
    have hprod : ∏ i ∈ Finset.Icc 2 2, ((y + i : ℕ) : ℚ) = ((y + 2 : ℕ) : ℚ) := by simp
    have hne : ((y + 2 : ℕ) : ℚ) ≠ 0 := by positivity
    simp only [zero_add, neg_add_cancel, zpow_zero, zpow_neg_one, pow_zero, pow_one, one_mul,
      hprod]
    field_simp [hne]
    push_cast
    ring
  | succ μ ih =>
    rw [recurrenceR_natCast_succ]
    have hsub : ((μ + 1 : ℕ) : ℤ) - 1 = (μ : ℤ) := by omega
    rw [hsub, ih y, ih (y + 1)]
    have hne_top : ((y + (μ + 1) + 2 : ℕ) : ℚ) ≠ 0 := by positivity
    have hIcc_top :
        ∏ i ∈ Finset.Icc 2 (μ + 1 + 2), ((y + i : ℕ) : ℚ) =
          (∏ i ∈ Finset.Icc 2 (μ + 2), ((y + i : ℕ) : ℚ)) * ((y + (μ + 1) + 2 : ℕ) : ℚ) := by
      rw [show μ + 1 + 2 = (μ + 2) + 1 by omega, Finset.prod_Icc_succ_top (by omega)]
      simp [add_assoc]
    have hIcc_bot :
        ∏ i ∈ Finset.Icc 2 (μ + 1 + 2), ((y + i : ℕ) : ℚ) =
          ((y + 2 : ℕ) : ℚ) * ∏ i ∈ Finset.Icc 2 (μ + 2), ((y + 1 + i : ℕ) : ℚ) := by
      have hsplit : Finset.Icc 2 (μ + 1 + 2) = insert 2 (Finset.Icc 3 (μ + 1 + 2)) := by
        ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.prod_insert (by simp)]
      congr 1
      refine Finset.prod_nbij (· - 1) (fun i hi ↦ ?_) (fun a ha b hb hab ↦ ?_)
        (fun j hj ↦ ?_) (fun i hi ↦ ?_)
      · simp only [Finset.mem_Icc] at hi ⊢; omega
      · simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb; dsimp at hab; omega
      · simp only [Finset.mem_coe, Finset.mem_Icc] at hj
        exact ⟨j + 1, by simp only [Finset.mem_coe, Finset.mem_Icc]; omega, rfl⟩
      · simp only [Finset.mem_Icc] at hi; congr 1; omega
    have hp1 : ∏ i ∈ Finset.Icc 2 (μ + 2), ((y + i : ℕ) : ℚ) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i hi ↦ by
        have hi2 : 2 ≤ i := (Finset.mem_Icc.mp hi).1; positivity
    have hp2 : ∏ i ∈ Finset.Icc 2 (μ + 2), ((y + 1 + i : ℕ) : ℚ) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i hi ↦ by
        have hi2 : 2 ≤ i := (Finset.mem_Icc.mp hi).1; positivity
    simp only [neg_add_cancel, zpow_zero, zpow_neg_one, one_mul]
    rw [hIcc_top]
    have hrel :
        ((y + 2 : ℕ) : ℚ) * ∏ i ∈ Finset.Icc 2 (μ + 2), ((y + 1 + i : ℕ) : ℚ) =
          (∏ i ∈ Finset.Icc 2 (μ + 2), ((y + i : ℕ) : ℚ)) * ((y + (μ + 1) + 2 : ℕ) : ℚ) := by
      rw [← hIcc_bot, hIcc_top]
    field_simp [hne_top, hp1, hp2]
    have h1 :
        (y : ℚ) * ∏ i ∈ Finset.Icc 2 (μ + 2), ((y + 1 + i : ℕ) : ℚ) -
          (∏ i ∈ Finset.Icc 2 (μ + 2), ((y + i : ℕ) : ℚ)) * ((y + (μ + 1) + 2 : ℕ) : ℚ) =
        (-2 : ℚ) * ∏ i ∈ Finset.Icc 2 (μ + 2), ((y + 1 + i : ℕ) : ℚ) := by
      rw [← hrel]; push_cast; ring
    calc
      (-1 : ℚ) ^ μ * 2 ^ (μ + 1) *
          ((y : ℚ) * ∏ i ∈ Finset.Icc 2 (μ + 2), ((y + 1 + i : ℕ) : ℚ) -
            ((y + (μ + 1) + 2 : ℕ) : ℚ) * ∏ i ∈ Finset.Icc 2 (μ + 2), ((y + i : ℕ) : ℚ))
          = (-1 : ℚ) ^ μ * 2 ^ (μ + 1) *
              ((y : ℚ) * ∏ i ∈ Finset.Icc 2 (μ + 2), ((y + 1 + i : ℕ) : ℚ) -
                (∏ i ∈ Finset.Icc 2 (μ + 2), ((y + i : ℕ) : ℚ)) *
                  ((y + (μ + 1) + 2 : ℕ) : ℚ)) := by ring
      _ = (-1 : ℚ) ^ μ * 2 ^ (μ + 1) *
            ((-2 : ℚ) * ∏ i ∈ Finset.Icc 2 (μ + 2), ((y + 1 + i : ℕ) : ℚ)) := by rw [h1]
      _ = (∏ i ∈ Finset.Icc 2 (μ + 2), ((y + 1 + i : ℕ) : ℚ)) *
            (-1 : ℚ) ^ (μ + 1) * 2 ^ (μ + 1 + 1) := by rw [pow_succ, pow_succ]; ring

end RecurrenceCoefficients

/-! ### First Generalized Recurrence and Carlitz Identity -/

section FirstGeneralizedRecurrence

section Helpers

private lemma sum_choose_succ_mul_pow_sub {R : Type*} [CommRing R]
    (q : ℕ) (a : R) (f : ℕ → R) :
    ∑ l ∈ Finset.range (q + 2), ((q + 1).choose l : R) * a ^ (q + 1 - l) * f l =
      a * (∑ l ∈ Finset.range (q + 1), (q.choose l : R) * a ^ (q - l) * f l) +
        ∑ l ∈ Finset.range (q + 1), (q.choose l : R) * a ^ (q - l) * f (l + 1) := by
  rw [Finset.sum_range_succ' _ (q + 1)]
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero]
  have hsplit :
      ∑ l ∈ Finset.range (q + 1),
          ((q + 1).choose (l + 1) : R) * a ^ (q + 1 - (l + 1)) * f (l + 1) =
        (∑ l ∈ Finset.range (q + 1), (q.choose (l + 1) : R) * a ^ (q - l) * f (l + 1)) +
          ∑ l ∈ Finset.range (q + 1), (q.choose l : R) * a ^ (q - l) * f (l + 1) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Nat.choose_succ_succ, Nat.add_sub_add_right, Nat.cast_add]; ring
  have hleft :
      a ^ (q + 1) * f 0 +
          ∑ l ∈ Finset.range (q + 1), (q.choose (l + 1) : R) * a ^ (q - l) * f (l + 1) =
        a * ∑ l ∈ Finset.range (q + 1), (q.choose l : R) * a ^ (q - l) * f l := by
    symm
    rw [Finset.mul_sum, Finset.sum_range_succ' _ q]
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero]
    rw [← mul_assoc, ← pow_succ', add_comm _ (a ^ (q + 1) * f 0)]
    congr 1
    rw [Finset.sum_range_succ, Nat.choose_succ_self, Nat.cast_zero, zero_mul, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hlq : l < q := Finset.mem_range.mp hl
    have hpow : a * a ^ (q - (l + 1)) = a ^ (q - l) := by
      rw [← pow_succ', (by omega : q - (l + 1) + 1 = q - l)]
    rw [← hpow]; ring
  rw [hsplit, add_comm _ (a ^ (q + 1) * f 0), ← add_assoc, hleft]

private lemma sum_choose_zero_pow {R : Type*} [CommRing R] (n : ℕ) (f : ℕ → R) :
    ∑ l ∈ Finset.range (n + 1), (n.choose l : R) * (0 : R) ^ (n - l) * f l = f n := by
  rw [Finset.sum_range_succ]
  have hz : ∑ l ∈ Finset.range n, (n.choose l : R) * (0 : R) ^ (n - l) * f l = 0 :=
    Finset.sum_eq_zero fun l hl ↦ by
      rw [zero_pow (by have := Finset.mem_range.mp hl; omega)]; ring
  rw [hz, zero_add]; simp

private lemma prod_Icc_one_succ_top (q l : ℕ) :
    ∏ i ∈ Finset.Icc 1 (q + 2), ((l + i : ℕ) : ℚ) =
      (∏ i ∈ Finset.Icc 1 (q + 1), ((l + i : ℕ) : ℚ)) * ((l + q + 2 : ℕ) : ℚ) := by
  rw [show q + 2 = (q + 1) + 1 by omega, Finset.prod_Icc_succ_top (by omega)]; simp [add_assoc]

private lemma prod_Icc_one_succ_bot (q l : ℕ) :
    ∏ i ∈ Finset.Icc 1 (q + 2), ((l + i : ℕ) : ℚ) =
      ((l + 1 : ℕ) : ℚ) * ∏ i ∈ Finset.Icc 1 (q + 1), ((l + 1 + i : ℕ) : ℚ) := by
  have hsplit : Finset.Icc 1 (q + 2) = insert 1 (Finset.Icc 2 (q + 2)) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit, Finset.prod_insert (by simp)]
  congr 1
  refine Finset.prod_nbij (· - 1) (fun i hi ↦ ?_) (fun a ha b hb hab ↦ ?_)
    (fun j hj ↦ ?_) (fun i hi ↦ ?_)
  · simp only [Finset.mem_Icc] at hi ⊢; omega
  · simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb; dsimp at hab; omega
  · simp only [Finset.mem_coe, Finset.mem_Icc] at hj
    exact ⟨j + 1, by simp only [Finset.mem_coe, Finset.mem_Icc]; omega, rfl⟩
  · simp only [Finset.mem_Icc] at hi; congr 1; omega

private lemma prod_Icc_one_ne_zero (a b l : ℕ) (ha : 1 ≤ a) :
    ∏ i ∈ Finset.Icc a b, ((l + i : ℕ) : ℚ) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i hi ↦ by
    have hi1 : 1 ≤ i := ha.trans (Finset.mem_Icc.mp hi).1; positivity

private lemma recurrenceR_div_step (q l : ℕ) (k : ℤ) :
    (l : ℚ) * recurrenceR ((q : ℤ) - 1) k l /
          (∏ i ∈ Finset.Icc 1 (q + 1), ((l + i : ℕ) : ℚ)) ^ k -
        ((l + 1 : ℕ) : ℚ) * recurrenceR ((q : ℤ) - 1) k (l + 1) /
          (∏ i ∈ Finset.Icc 1 (q + 1), ((l + 1 + i : ℕ) : ℚ)) ^ k =
      recurrenceR (q : ℤ) k l /
        (∏ i ∈ Finset.Icc 1 (q + 2), ((l + i : ℕ) : ℚ)) ^ k := by
  rw [recurrenceR_natCast_succ]
  have hz1 : (∏ i ∈ Finset.Icc 1 (q + 1), ((l + i : ℕ) : ℚ)) ^ k ≠ 0 :=
    zpow_ne_zero k (prod_Icc_one_ne_zero 1 (q + 1) l le_rfl)
  have hz2 : (∏ i ∈ Finset.Icc 1 (q + 1), ((l + 1 + i : ℕ) : ℚ)) ^ k ≠ 0 :=
    zpow_ne_zero k (prod_Icc_one_ne_zero 1 (q + 1) (l + 1) le_rfl)
  have hlt : ((l + q + 2 : ℕ) : ℚ) ^ k ≠ 0 := zpow_ne_zero k (by positivity)
  have hl1 : ((l + 1 : ℕ) : ℚ) ^ k ≠ 0 := zpow_ne_zero k (by positivity)
  have htop : (∏ i ∈ Finset.Icc 1 (q + 2), ((l + i : ℕ) : ℚ)) ^ k =
      (∏ i ∈ Finset.Icc 1 (q + 1), ((l + i : ℕ) : ℚ)) ^ k * ((l + q + 2 : ℕ) : ℚ) ^ k := by
    rw [prod_Icc_one_succ_top, mul_zpow]
  have hbot : (∏ i ∈ Finset.Icc 1 (q + 2), ((l + i : ℕ) : ℚ)) ^ k =
      ((l + 1 : ℕ) : ℚ) ^ k * (∏ i ∈ Finset.Icc 1 (q + 1), ((l + 1 + i : ℕ) : ℚ)) ^ k := by
    rw [prod_Icc_one_succ_bot, mul_zpow]
  have h1 :
      (l : ℚ) * recurrenceR ((q : ℤ) - 1) k l /
          (∏ i ∈ Finset.Icc 1 (q + 1), ((l + i : ℕ) : ℚ)) ^ k =
        (l : ℚ) * ((l + q + 2 : ℕ) : ℚ) ^ k * recurrenceR ((q : ℤ) - 1) k l /
          (∏ i ∈ Finset.Icc 1 (q + 2), ((l + i : ℕ) : ℚ)) ^ k := by
    rw [htop]; field_simp [hz1, hlt]
  have h2 :
      ((l + 1 : ℕ) : ℚ) * recurrenceR ((q : ℤ) - 1) k (l + 1) /
          (∏ i ∈ Finset.Icc 1 (q + 1), ((l + 1 + i : ℕ) : ℚ)) ^ k =
        ((l + 1 : ℕ) : ℚ) ^ (k + 1) * recurrenceR ((q : ℤ) - 1) k (l + 1) /
          (∏ i ∈ Finset.Icc 1 (q + 2), ((l + i : ℕ) : ℚ)) ^ k := by
    rw [hbot, zpow_add₀ (by positivity : ((l + 1 : ℕ) : ℚ) ≠ 0), zpow_one]; field_simp [hz2, hl1]
  rw [h1, h2, sub_div]

private lemma bivar_eq_sum_uni_fst {R : Type*} [CommRing R] [Algebra ℚ R]
    (k : ℤ) (a b : ℕ) (y₁ y₂ : R) :
    polyBernoulliBivar k a b y₁ y₂ =
      ∑ j₂ ∈ Finset.range (b + 1),
        (b.choose j₂ : R) * (y₂ - y₁) ^ (b - j₂) * polyBernoulliUni k (a + j₂) y₁ := by
  rw [polyBernoulliBivar_eq_sum_uni k a b y₁ y₂ y₁, Finset.sum_range_succ]
  have hz : ∑ j₁ ∈ Finset.range a, ∑ j₂ ∈ Finset.range (b + 1),
      (a.choose j₁ : R) * (b.choose j₂ : R) * (y₁ - y₁) ^ (a - j₁) *
        (y₂ - y₁) ^ (b - j₂) * polyBernoulliUni k (j₁ + j₂) y₁ = 0 :=
    Finset.sum_eq_zero fun j₁ hj₁ ↦ Finset.sum_eq_zero fun _ _ ↦ by
      rw [sub_self, zero_pow (by have := Finset.mem_range.mp hj₁; omega)]; ring
  rw [hz, zero_add]
  refine Finset.sum_congr rfl fun j₂ _ ↦ by simp [mul_assoc]

private lemma bivar_eq_sum_uni_snd {R : Type*} [CommRing R] [Algebra ℚ R]
    (k : ℤ) (a b : ℕ) (y₁ y₂ : R) :
    polyBernoulliBivar k a b y₁ y₂ =
      ∑ j₁ ∈ Finset.range (a + 1),
        (a.choose j₁ : R) * (y₁ - y₂) ^ (a - j₁) * polyBernoulliUni k (j₁ + b) y₂ := by
  rw [polyBernoulliBivar_swap, bivar_eq_sum_uni_fst]
  exact Finset.sum_congr rfl fun j₁ _ ↦ by rw [Nat.add_comm]

private lemma sum_genStirlingSecond_mul_eq {R : Type*} [CommRing R] [Algebra ℚ R]
    (x₁ x₂ : R) (p₁ p₂ : ℕ) (c : ℕ → R) :
    ∑ l ∈ Finset.range (p₁ + p₂ + 1), genStirlingSecond (1 : R) x₁ 1 x₂ p₂ p₁ l * c l =
      ∑ j₁ ∈ Finset.range (p₁ + 1), ∑ j₂ ∈ Finset.range (p₂ + 1),
        ∑ l ∈ Finset.range (j₁ + j₂ + 1),
          (p₁.choose j₁ : R) * (p₂.choose j₂ : R) * x₁ ^ (p₁ - j₁) * x₂ ^ (p₂ - j₂) *
            (Nat.stirlingSecond (j₁ + j₂) l : R) * c l := by
  have hexp : ∀ l ∈ Finset.range (p₁ + p₂ + 1),
      genStirlingSecond (1 : R) x₁ 1 x₂ p₂ p₁ l * c l =
        ∑ j₁ ∈ Finset.range (p₁ + 1), ∑ j₂ ∈ Finset.range (p₂ + 1),
          (p₁.choose j₁ : R) * (p₂.choose j₂ : R) * x₁ ^ (p₁ - j₁) * x₂ ^ (p₂ - j₂) *
            (Nat.stirlingSecond (j₁ + j₂) l : R) * c l := fun l _ ↦ by
    rw [genStirlingSecond_eq_sum_stirlingSecond]
    simp_rw [Finset.sum_mul]
  rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j₁ hj₁ ↦ ?_
  have hj₁p : j₁ ≤ p₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj₁)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j₂ hj₂ ↦ ?_
  have hj₂p : j₂ ≤ p₂ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj₂)
  refine (Finset.sum_subset (Finset.range_mono (by omega : j₁ + j₂ + 1 ≤ p₁ + p₂ + 1))
    fun l _ hlj ↦ ?_).symm
  rw [Nat.stirlingSecond_eq_zero_of_lt (by simp only [Finset.mem_range, not_lt] at hlj; omega)]
  simp

end Helpers

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- First-variable form of the first generalized recurrence for bi-variate poly-Bernoulli
polynomials. -/
theorem prop4_2_fst (k : ℤ) (p₁ p₂ q : ℕ) (x₁ x₂ : R) :
    ∑ l ∈ Finset.range (q + 1),
        (q.choose l : R) * (-x₁) ^ (q - l) * polyBernoulliBivar k (p₁ + l) p₂ x₁ x₂ =
      -∑ l ∈ Finset.range (p₁ + p₂ + 1),
        genStirlingSecond (1 : R) x₁ 1 x₂ p₂ p₁ l * (-1 : R) ^ l * (l.factorial : R) *
          algebraMap ℚ R
            (recurrenceR ((q : ℤ) - 1) k l /
              (∏ i ∈ Finset.Icc 1 (q + 1), ((l + i : ℕ) : ℚ)) ^ k) := by
  induction q generalizing p₁ with
  | zero =>
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, Nat.choose_zero_right,
      Nat.cast_one, one_mul, Nat.sub_zero, pow_zero, add_zero, Nat.cast_zero, zero_sub,
      recurrenceR_neg_one, Finset.Icc_self, Finset.prod_singleton, Nat.cast_add,
      polyBernoulliBivar_def, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [neg_div, map_neg]; ring
  | succ q ih =>
    rw [sum_choose_succ_mul_pow_sub q (-x₁) (fun l ↦ polyBernoulliBivar k (p₁ + l) p₂ x₁ x₂)]
    have hshift :
        ∑ l ∈ Finset.range (q + 1),
            (q.choose l : R) * (-x₁) ^ (q - l) * polyBernoulliBivar k (p₁ + (l + 1)) p₂ x₁ x₂ =
          ∑ l ∈ Finset.range (q + 1),
            (q.choose l : R) * (-x₁) ^ (q - l) * polyBernoulliBivar k ((p₁ + 1) + l) p₂ x₁ x₂ :=
      Finset.sum_congr rfl fun l _ ↦ by rw [(by omega : p₁ + (l + 1) = p₁ + 1 + l)]
    rw [hshift, ih p₁, ih (p₁ + 1)]
    let c : ℕ → R := fun l ↦ (-1 : R) ^ l * (l.factorial : R) * algebraMap ℚ R
      (recurrenceR ((q : ℤ) - 1) k l / (∏ i ∈ Finset.Icc 1 (q + 1), ((l + i : ℕ) : ℚ)) ^ k)
    have hce : ∀ p l : ℕ,
        genStirlingSecond (1 : R) x₁ 1 x₂ p₂ p l * (-1 : R) ^ l * (l.factorial : R) *
            algebraMap ℚ R (recurrenceR ((q : ℤ) - 1) k l /
              (∏ i ∈ Finset.Icc 1 (q + 1), ((l + i : ℕ) : ℚ)) ^ k) =
          genStirlingSecond (1 : R) x₁ 1 x₂ p₂ p l * c l := fun _ _ ↦ by simp only [c, mul_assoc]
    simp_rw [hce]
    have hx_comb :
        (∑ l ∈ Finset.range (p₁ + p₂ + 1),
            x₁ * genStirlingSecond (1 : R) x₁ 1 x₂ p₂ p₁ (l + 1) * c (l + 1)) +
          x₁ * genStirlingSecond (1 : R) x₁ 1 x₂ p₂ p₁ 0 * c 0 =
        x₁ * ∑ l ∈ Finset.range (p₁ + p₂ + 1),
          genStirlingSecond (1 : R) x₁ 1 x₂ p₂ p₁ l * c l := by
      have htop : x₁ * genStirlingSecond (1 : R) x₁ 1 x₂ p₂ p₁ (p₁ + p₂ + 1) *
          c (p₁ + p₂ + 1) = 0 := by
        rw [genStirlingSecond_eq_zero_of_lt (Nat.lt_succ_self _)]; ring
      have hsucc := Finset.sum_range_succ
        (fun l ↦ x₁ * genStirlingSecond (1 : R) x₁ 1 x₂ p₂ p₁ l * c l) (p₁ + p₂ + 1)
      rw [htop, add_zero] at hsucc
      rw [Finset.mul_sum]
      have hmul : ∑ l ∈ Finset.range (p₁ + p₂ + 1),
          x₁ * (genStirlingSecond (1 : R) x₁ 1 x₂ p₂ p₁ l * c l) =
          ∑ l ∈ Finset.range (p₁ + p₂ + 1),
            x₁ * genStirlingSecond (1 : R) x₁ 1 x₂ p₂ p₁ l * c l :=
        Finset.sum_congr rfl fun l _ ↦ by ring
      rw [hmul, ← hsucc, Finset.sum_range_succ' _ (p₁ + p₂ + 1)]
    have hl_comb :
        ∑ l ∈ Finset.range (p₁ + p₂ + 1),
            ((l + 1 : ℕ) : R) * genStirlingSecond (1 : R) x₁ 1 x₂ p₂ p₁ (l + 1) * c (l + 1) =
          ∑ l ∈ Finset.range (p₁ + p₂ + 1),
            (l : R) * genStirlingSecond (1 : R) x₁ 1 x₂ p₂ p₁ l * c l := by
      have htop : ((p₁ + p₂ + 1 : ℕ) : R) *
          genStirlingSecond (1 : R) x₁ 1 x₂ p₂ p₁ (p₁ + p₂ + 1) * c (p₁ + p₂ + 1) = 0 := by
        rw [genStirlingSecond_eq_zero_of_lt (Nat.lt_succ_self _)]; ring
      have hsucc := Finset.sum_range_succ
        (fun l ↦ (l : R) * genStirlingSecond (1 : R) x₁ 1 x₂ p₂ p₁ l * c l) (p₁ + p₂ + 1)
      rw [htop, add_zero] at hsucc
      rw [← hsucc, Finset.sum_range_succ' _ (p₁ + p₂ + 1)]; simp
    have hsplit_snd :
        ∑ l ∈ Finset.range (p₁ + 1 + p₂ + 1),
            genStirlingSecond (1 : R) x₁ 1 x₂ p₂ (p₁ + 1) l * c l =
          x₁ * (∑ l ∈ Finset.range (p₁ + p₂ + 1),
              genStirlingSecond (1 : R) x₁ 1 x₂ p₂ p₁ l * c l) +
            (∑ l ∈ Finset.range (p₁ + p₂ + 1),
              genStirlingSecond (1 : R) x₁ 1 x₂ p₂ p₁ l * c (l + 1)) +
            ∑ l ∈ Finset.range (p₁ + p₂ + 1),
              (l : R) * genStirlingSecond (1 : R) x₁ 1 x₂ p₂ p₁ l * c l := by
      rw [show p₁ + 1 + p₂ + 1 = p₁ + p₂ + 1 + 1 by omega, Finset.sum_range_succ' _ (p₁ + p₂ + 1),
        genStirlingSecond_succ_right_zero]
      have hrec : ∑ l ∈ Finset.range (p₁ + p₂ + 1),
            genStirlingSecond (1 : R) x₁ 1 x₂ p₂ (p₁ + 1) (l + 1) * c (l + 1) =
          (∑ l ∈ Finset.range (p₁ + p₂ + 1),
              genStirlingSecond (1 : R) x₁ 1 x₂ p₂ p₁ l * c (l + 1)) +
            (∑ l ∈ Finset.range (p₁ + p₂ + 1),
              ((l + 1 : ℕ) : R) * genStirlingSecond (1 : R) x₁ 1 x₂ p₂ p₁ (l + 1) * c (l + 1)) +
            ∑ l ∈ Finset.range (p₁ + p₂ + 1),
              x₁ * genStirlingSecond (1 : R) x₁ 1 x₂ p₂ p₁ (l + 1) * c (l + 1) := by
        simp_rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [genStirlingSecond_succ_right]; ring
      rw [hrec, hl_comb]
      calc
        _ = ((∑ l ∈ Finset.range (p₁ + p₂ + 1),
                x₁ * genStirlingSecond (1 : R) x₁ 1 x₂ p₂ p₁ (l + 1) * c (l + 1)) +
                x₁ * genStirlingSecond (1 : R) x₁ 1 x₂ p₂ p₁ 0 * c 0) +
              (∑ l ∈ Finset.range (p₁ + p₂ + 1),
                genStirlingSecond (1 : R) x₁ 1 x₂ p₂ p₁ l * c (l + 1)) +
              (∑ l ∈ Finset.range (p₁ + p₂ + 1),
                (l : R) * genStirlingSecond (1 : R) x₁ 1 x₂ p₂ p₁ l * c l) := by ring
        _ = _ := by rw [hx_comb]
    rw [hsplit_snd]
    have hcancel :
        -x₁ * (-∑ l ∈ Finset.range (p₁ + p₂ + 1),
            genStirlingSecond (1 : R) x₁ 1 x₂ p₂ p₁ l * c l) +
          -(x₁ * (∑ l ∈ Finset.range (p₁ + p₂ + 1),
              genStirlingSecond (1 : R) x₁ 1 x₂ p₂ p₁ l * c l) +
            (∑ l ∈ Finset.range (p₁ + p₂ + 1),
              genStirlingSecond (1 : R) x₁ 1 x₂ p₂ p₁ l * c (l + 1)) +
            ∑ l ∈ Finset.range (p₁ + p₂ + 1),
              (l : R) * genStirlingSecond (1 : R) x₁ 1 x₂ p₂ p₁ l * c l) =
          -∑ l ∈ Finset.range (p₁ + p₂ + 1),
            genStirlingSecond (1 : R) x₁ 1 x₂ p₂ p₁ l * (c (l + 1) + (l : R) * c l) := by
      simp_rw [mul_add, Finset.sum_add_distrib]
      have hterm : ∑ l ∈ Finset.range (p₁ + p₂ + 1),
            genStirlingSecond (1 : R) x₁ 1 x₂ p₂ p₁ l * ((l : R) * c l) =
          ∑ l ∈ Finset.range (p₁ + p₂ + 1),
            (l : R) * genStirlingSecond (1 : R) x₁ 1 x₂ p₂ p₁ l * c l :=
        Finset.sum_congr rfl fun l _ ↦ by ring
      rw [hterm]; ring
    rw [hcancel]
    congr 1
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hc_comb : c (l + 1) + (l : R) * c l =
        (-1 : R) ^ l * (l.factorial : R) * algebraMap ℚ R
          (recurrenceR ((q + 1 : ℕ) - 1 : ℤ) k l /
            (∏ i ∈ Finset.Icc 1 (q + 1 + 1), ((l + i : ℕ) : ℚ)) ^ k) := by
      have hsub : ((q + 1 : ℕ) : ℤ) - 1 = (q : ℤ) := by omega
      have hdiv1 : (l : ℚ) * recurrenceR ((q : ℤ) - 1) k l /
            (∏ i ∈ Finset.Icc 1 (q + 1), ((l + i : ℕ) : ℚ)) ^ k =
          (l : ℚ) * (recurrenceR ((q : ℤ) - 1) k l /
            (∏ i ∈ Finset.Icc 1 (q + 1), ((l + i : ℕ) : ℚ)) ^ k) := mul_div_assoc _ _ _
      have hdiv2 : ((l + 1 : ℕ) : ℚ) * recurrenceR ((q : ℤ) - 1) k (l + 1) /
            (∏ i ∈ Finset.Icc 1 (q + 1), ((l + 1 + i : ℕ) : ℚ)) ^ k =
          ((l + 1 : ℕ) : ℚ) * (recurrenceR ((q : ℤ) - 1) k (l + 1) /
            (∏ i ∈ Finset.Icc 1 (q + 1), ((l + 1 + i : ℕ) : ℚ)) ^ k) := mul_div_assoc _ _ _
      rw [hsub, show q + 1 + 1 = q + 2 from rfl, ← recurrenceR_div_step q l k, hdiv1, hdiv2,
        map_sub, map_mul, map_mul, map_natCast, map_natCast]
      simp only [c, pow_succ', Nat.factorial_succ, Nat.cast_mul]; ring
    rw [hc_comb]; ring

/-- Second-variable form of the first generalized recurrence for bi-variate poly-Bernoulli
polynomials. -/
theorem prop4_2_snd (k : ℤ) (p₁ p₂ q : ℕ) (x₁ x₂ : R) :
    ∑ l ∈ Finset.range (q + 1),
        (q.choose l : R) * (-x₂) ^ (q - l) * polyBernoulliBivar k p₁ (p₂ + l) x₁ x₂ =
      -∑ l ∈ Finset.range (p₁ + p₂ + 1),
        genStirlingSecond (1 : R) x₁ 1 x₂ p₂ p₁ l * (-1 : R) ^ l * (l.factorial : R) *
          algebraMap ℚ R
            (recurrenceR ((q : ℤ) - 1) k l /
              (∏ i ∈ Finset.Icc 1 (q + 1), ((l + i : ℕ) : ℚ)) ^ k) := by
  have h := prop4_2_fst k p₂ p₁ q x₂ x₁
  have hswap : ∑ l ∈ Finset.range (q + 1),
        (q.choose l : R) * (-x₂) ^ (q - l) * polyBernoulliBivar k p₁ (p₂ + l) x₁ x₂ =
      ∑ l ∈ Finset.range (q + 1),
        (q.choose l : R) * (-x₂) ^ (q - l) * polyBernoulliBivar k (p₂ + l) p₁ x₂ x₁ :=
    Finset.sum_congr rfl fun l _ ↦ by rw [polyBernoulliBivar_swap]
  rw [hswap, h, Nat.add_comm p₂ p₁]
  congr 1
  exact Finset.sum_congr rfl fun l _ ↦ by rw [genStirlingSecond_swap]

/-- First generalized recurrence for bi-variate poly-Bernoulli polynomials. -/
theorem prop4_2 (k : ℤ) (p₁ p₂ q : ℕ) (x₁ x₂ : R) :
    (∑ l ∈ Finset.range (q + 1),
        (q.choose l : R) * (-x₁) ^ (q - l) * polyBernoulliBivar k (p₁ + l) p₂ x₁ x₂ =
      ∑ l ∈ Finset.range (q + 1),
        (q.choose l : R) * (-x₂) ^ (q - l) * polyBernoulliBivar k p₁ (p₂ + l) x₁ x₂) ∧
    (∑ l ∈ Finset.range (q + 1),
        (q.choose l : R) * (-x₂) ^ (q - l) * polyBernoulliBivar k p₁ (p₂ + l) x₁ x₂ =
      -∑ l ∈ Finset.range (p₁ + p₂ + 1),
        genStirlingSecond (1 : R) x₁ 1 x₂ p₂ p₁ l * (-1 : R) ^ l * (l.factorial : R) *
          algebraMap ℚ R
            (recurrenceR ((q : ℤ) - 1) k l /
              (∏ i ∈ Finset.Icc 1 (q + 1), ((l + i : ℕ) : ℚ)) ^ k)) :=
  ⟨(prop4_2_fst k p₁ p₂ q x₁ x₂).trans (prop4_2_snd k p₁ p₂ q x₁ x₂).symm,
    prop4_2_snd k p₁ p₂ q x₁ x₂⟩

/-- Repaired specialization $q = 1$ of the first generalized recurrence (replacing the printed
index $k$ in the generalized Stirling factor by the summation index $l$). -/
theorem prop4_2_q_one (k : ℤ) (p₁ p₂ : ℕ) (x₁ x₂ : R) :
    (-x₁ * polyBernoulliBivar k p₁ p₂ x₁ x₂ + polyBernoulliBivar k (p₁ + 1) p₂ x₁ x₂ =
      -x₂ * polyBernoulliBivar k p₁ p₂ x₁ x₂ + polyBernoulliBivar k p₁ (p₂ + 1) x₁ x₂) ∧
    (-x₂ * polyBernoulliBivar k p₁ p₂ x₁ x₂ + polyBernoulliBivar k p₁ (p₂ + 1) x₁ x₂ =
      -∑ l ∈ Finset.range (p₁ + p₂ + 1),
        genStirlingSecond (1 : R) x₁ 1 x₂ p₂ p₁ l * (-1 : R) ^ l * (l.factorial : R) *
          algebraMap ℚ R
            (((l + 1 : ℚ) / ((l + 2 : ℚ) ^ k)) - ((l : ℚ) / ((l + 1 : ℚ) ^ k)))) := by
  have h := prop4_2 k p₁ p₂ 1 x₁ x₂
  have hl1 : ∀ l : ℕ,
      recurrenceR ((1 : ℤ) - 1) k l /
          (∏ i ∈ Finset.Icc 1 (1 + 1), ((l + i : ℕ) : ℚ)) ^ k =
        ((l + 1 : ℚ) / ((l + 2 : ℚ) ^ k)) - ((l : ℚ) / ((l + 1 : ℚ) ^ k)) := fun l ↦ by
    have hprod : ∏ i ∈ Finset.Icc 1 2, ((l + i : ℕ) : ℚ) = ((l + 1 : ℚ) * (l + 2 : ℚ)) := by
      have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
      rw [hIcc, Finset.prod_pair (by decide)]; push_cast; ring
    rw [show (1 : ℤ) - 1 = 0 from rfl, recurrenceR_zero, show (1 + 1 : ℕ) = 2 from rfl,
      hprod, mul_zpow]
    push_cast
    have h1 : (l : ℚ) + 1 ≠ 0 := by positivity
    have h2 : (l : ℚ) + 2 ≠ 0 := by positivity
    rw [zpow_add₀ h1, zpow_one]
    field_simp [zpow_ne_zero k h1, zpow_ne_zero k h2]
  have hs1 : ∑ l ∈ Finset.range (1 + 1),
        ((1 : ℕ).choose l : R) * (-x₁) ^ (1 - l) * polyBernoulliBivar k (p₁ + l) p₂ x₁ x₂ =
      -x₁ * polyBernoulliBivar k p₁ p₂ x₁ x₂ + polyBernoulliBivar k (p₁ + 1) p₂ x₁ x₂ := by
    simp [Finset.sum_range_succ]
  have hs2 : ∑ l ∈ Finset.range (1 + 1),
        ((1 : ℕ).choose l : R) * (-x₂) ^ (1 - l) * polyBernoulliBivar k p₁ (p₂ + l) x₁ x₂ =
      -x₂ * polyBernoulliBivar k p₁ p₂ x₁ x₂ + polyBernoulliBivar k p₁ (p₂ + 1) x₁ x₂ := by
    simp [Finset.sum_range_succ]
  rw [hs1, hs2] at h; simp only [Nat.cast_one] at h; simp_rw [hl1] at h; exact h

/-- Explicit counterexamples demonstrating that the literally printed formula with
`genStirlingSecond 1 x₁ 1 x₂ p₂ p₁ k.toNat` in place of `genStirlingSecond 1 x₁ 1 x₂ p₂ p₁ l`
fails at the completely non-degenerate positive parameters `(p₁, p₂, k, x₁, x₂) = (1, 1, 1, 1, 2)`
(`-1 / 2 ≠ -2`), as well as at `(1, 0, 1, 0, 0)` and `(1, 1, 0, 0, 0)`. -/
theorem erratum_eq_4_51_counterexample :
    (-(1 : ℚ) * polyBernoulliBivar 1 1 1 1 2 + polyBernoulliBivar 1 2 1 1 2 = -1 / 2 ∧
      -∑ l ∈ Finset.range (1 + 1 + 1),
          genStirlingSecond (1 : ℚ) 1 1 2 1 1 1 * (-1 : ℚ) ^ l * (l.factorial : ℚ) *
            (((l + 1 : ℚ) / ((l + 2 : ℚ) ^ (1 : ℤ))) -
              ((l : ℚ) / ((l + 1 : ℚ) ^ (1 : ℤ)))) = -2 ∧
      -(1 : ℚ) * polyBernoulliBivar 1 1 1 1 2 + polyBernoulliBivar 1 2 1 1 2 ≠
        -∑ l ∈ Finset.range (1 + 1 + 1),
          genStirlingSecond (1 : ℚ) 1 1 2 1 1 1 * (-1 : ℚ) ^ l * (l.factorial : ℚ) *
            (((l + 1 : ℚ) / ((l + 2 : ℚ) ^ (1 : ℤ))) -
              ((l : ℚ) / ((l + 1 : ℚ) ^ (1 : ℤ))))) ∧
    (-(0 : ℚ) * polyBernoulliBivar 1 1 0 0 0 + polyBernoulliBivar 1 2 0 0 0 = 1 / 6 ∧
      -∑ l ∈ Finset.range (1 + 0 + 1),
          genStirlingSecond (1 : ℚ) 0 1 0 0 1 1 * (-1 : ℚ) ^ l * (l.factorial : ℚ) *
            (((l + 1 : ℚ) / ((l + 2 : ℚ) ^ (1 : ℤ))) -
              ((l : ℚ) / ((l + 1 : ℚ) ^ (1 : ℤ)))) = -1 / 3 ∧
      -(0 : ℚ) * polyBernoulliBivar 1 1 0 0 0 + polyBernoulliBivar 1 2 0 0 0 ≠
        -∑ l ∈ Finset.range (1 + 0 + 1),
          genStirlingSecond (1 : ℚ) 0 1 0 0 1 1 * (-1 : ℚ) ^ l * (l.factorial : ℚ) *
            (((l + 1 : ℚ) / ((l + 2 : ℚ) ^ (1 : ℤ))) -
              ((l : ℚ) / ((l + 1 : ℚ) ^ (1 : ℤ))))) ∧
    (-(0 : ℚ) * polyBernoulliBivar 0 1 1 0 0 + polyBernoulliBivar 0 2 1 0 0 = -1 ∧
      -∑ l ∈ Finset.range (1 + 1 + 1),
          genStirlingSecond (1 : ℚ) 0 1 0 1 1 0 * (-1 : ℚ) ^ l * (l.factorial : ℚ) *
            (((l + 1 : ℚ) / ((l + 2 : ℚ) ^ (0 : ℤ))) -
              ((l : ℚ) / ((l + 1 : ℚ) ^ (0 : ℤ)))) = 0 ∧
      -(0 : ℚ) * polyBernoulliBivar 0 1 1 0 0 + polyBernoulliBivar 0 2 1 0 0 ≠
        -∑ l ∈ Finset.range (1 + 1 + 1),
          genStirlingSecond (1 : ℚ) 0 1 0 1 1 0 * (-1 : ℚ) ^ l * (l.factorial : ℚ) *
            (((l + 1 : ℚ) / ((l + 2 : ℚ) ^ (0 : ℤ))) -
              ((l : ℚ) / ((l + 1 : ℚ) ^ (0 : ℤ))))) := by
  have hlhs112 :
      -(1 : ℚ) * polyBernoulliBivar 1 1 1 1 2 + polyBernoulliBivar 1 2 1 1 2 = -1 / 2 := by
    rw [polyBernoulliBivar_one_one, polyBernoulliBivar_swap 1 2 1, polyBernoulliBivar_one_two]
    norm_num
  have hrhs112 :
      -∑ l ∈ Finset.range (1 + 1 + 1),
          genStirlingSecond (1 : ℚ) 1 1 2 1 1 1 * (-1 : ℚ) ^ l * (l.factorial : ℚ) *
            (((l + 1 : ℚ) / ((l + 2 : ℚ) ^ (1 : ℤ))) -
              ((l : ℚ) / ((l + 1 : ℚ) ^ (1 : ℤ)))) = -2 := by
    simp only [genStirlingSecond_one_one_right, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  refine ⟨⟨hlhs112, hrhs112, by rw [hlhs112, hrhs112]; norm_num⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · simp [polyBernoulliNum_one_left]
  · simp [genStirlingSecond_one, Finset.sum_range_succ]; norm_num
  · simp [polyBernoulliNum_one_left, genStirlingSecond_one, Finset.sum_range_succ]; norm_num
  · simp; norm_num
  · simp
  · simp

/-- Specialization $q = 2$ of the first generalized recurrence. -/
theorem prop4_2_q_two (k : ℤ) (p₁ p₂ : ℕ) (x₁ x₂ : R) :
    (x₁ ^ 2 * polyBernoulliBivar k p₁ p₂ x₁ x₂ -
        2 * x₁ * polyBernoulliBivar k (p₁ + 1) p₂ x₁ x₂ +
        polyBernoulliBivar k (p₁ + 2) p₂ x₁ x₂ =
      x₂ ^ 2 * polyBernoulliBivar k p₁ p₂ x₁ x₂ -
        2 * x₂ * polyBernoulliBivar k p₁ (p₂ + 1) x₁ x₂ +
        polyBernoulliBivar k p₁ (p₂ + 2) x₁ x₂) ∧
    (x₂ ^ 2 * polyBernoulliBivar k p₁ p₂ x₁ x₂ -
        2 * x₂ * polyBernoulliBivar k p₁ (p₂ + 1) x₁ x₂ +
        polyBernoulliBivar k p₁ (p₂ + 2) x₁ x₂ =
      -∑ l ∈ Finset.range (p₁ + p₂ + 1),
        genStirlingSecond (1 : R) x₁ 1 x₂ p₂ p₁ l * (-1 : R) ^ l * (l.factorial : R) *
          algebraMap ℚ R
            (((2 * (l : ℚ) + 1) * (l + 1 : ℚ) / ((l + 2 : ℚ) ^ k)) -
              ((l : ℚ) ^ 2 / ((l + 1 : ℚ) ^ k)) -
              (((l + 1 : ℚ) * (l + 2 : ℚ)) / ((l + 3 : ℚ) ^ k)))) := by
  have h := prop4_2 k p₁ p₂ 2 x₁ x₂
  have hl2 : ∀ l : ℕ,
      recurrenceR ((2 : ℤ) - 1) k l /
          (∏ i ∈ Finset.Icc 1 (2 + 1), ((l + i : ℕ) : ℚ)) ^ k =
        ((2 * (l : ℚ) + 1) * (l + 1 : ℚ) / ((l + 2 : ℚ) ^ k)) -
          ((l : ℚ) ^ 2 / ((l + 1 : ℚ) ^ k)) -
          (((l + 1 : ℚ) * (l + 2 : ℚ)) / ((l + 3 : ℚ) ^ k)) := fun l ↦ by
    have hprod : ∏ i ∈ Finset.Icc 1 3, ((l + i : ℕ) : ℚ) =
        ((l + 1 : ℚ) * ((l + 2 : ℚ) * (l + 3 : ℚ))) := by
      have hIcc : Finset.Icc 1 3 = insert 1 {2, 3} := by decide
      rw [hIcc, Finset.prod_insert (by decide), Finset.prod_pair (by decide)]; push_cast; ring
    rw [show (2 : ℤ) - 1 = 1 from rfl, recurrenceR_one, show (2 + 1 : ℕ) = 3 from rfl,
      hprod, mul_zpow, mul_zpow]
    push_cast
    have h1 : (l : ℚ) + 1 ≠ 0 := by positivity
    have h2 : (l : ℚ) + 2 ≠ 0 := by positivity
    have h3 : (l : ℚ) + 3 ≠ 0 := by positivity
    rw [zpow_add₀ h1, zpow_one, zpow_add₀ h2, zpow_one]
    field_simp [zpow_ne_zero k h1, zpow_ne_zero k h2, zpow_ne_zero k h3]
  have hs1 : ∑ l ∈ Finset.range (2 + 1),
        ((2 : ℕ).choose l : R) * (-x₁) ^ (2 - l) * polyBernoulliBivar k (p₁ + l) p₂ x₁ x₂ =
      x₁ ^ 2 * polyBernoulliBivar k p₁ p₂ x₁ x₂ -
        2 * x₁ * polyBernoulliBivar k (p₁ + 1) p₂ x₁ x₂ +
        polyBernoulliBivar k (p₁ + 2) p₂ x₁ x₂ := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]; norm_num; ring
  have hs2 : ∑ l ∈ Finset.range (2 + 1),
        ((2 : ℕ).choose l : R) * (-x₂) ^ (2 - l) * polyBernoulliBivar k p₁ (p₂ + l) x₁ x₂ =
      x₂ ^ 2 * polyBernoulliBivar k p₁ p₂ x₁ x₂ -
        2 * x₂ * polyBernoulliBivar k p₁ (p₂ + 1) x₁ x₂ +
        polyBernoulliBivar k p₁ (p₂ + 2) x₁ x₂ := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]; norm_num; ring
  rw [hs1, hs2] at h; simp only [Nat.cast_ofNat] at h; simp_rw [hl2] at h; exact h

/-- Univariate-shifted form of the first generalized recurrence with arbitrary shift parameters
`y` and `z`. -/
theorem prop4_2_eq_sum_uni (k : ℤ) (p₁ p₂ q : ℕ) (x₁ x₂ y z : R) :
    (∑ l ∈ Finset.range (q + 1),
        (q.choose l : R) * (-x₁) ^ (q - l) *
          ∑ j₁ ∈ Finset.range (p₁ + l + 1), ∑ j₂ ∈ Finset.range (p₂ + 1),
            ((p₁ + l).choose j₁ : R) * (p₂.choose j₂ : R) *
              (x₁ - y) ^ (p₁ + l - j₁) * (x₂ - y) ^ (p₂ - j₂) *
              polyBernoulliUni k (j₁ + j₂) y =
      ∑ l ∈ Finset.range (q + 1),
        (q.choose l : R) * (-x₂) ^ (q - l) *
          ∑ j₁ ∈ Finset.range (p₁ + 1), ∑ j₂ ∈ Finset.range (p₂ + l + 1),
            (p₁.choose j₁ : R) * ((p₂ + l).choose j₂ : R) *
              (x₁ - z) ^ (p₁ - j₁) * (x₂ - z) ^ (p₂ + l - j₂) *
              polyBernoulliUni k (j₁ + j₂) z) ∧
    (∑ l ∈ Finset.range (q + 1),
        (q.choose l : R) * (-x₂) ^ (q - l) *
          ∑ j₁ ∈ Finset.range (p₁ + 1), ∑ j₂ ∈ Finset.range (p₂ + l + 1),
            (p₁.choose j₁ : R) * ((p₂ + l).choose j₂ : R) *
              (x₁ - z) ^ (p₁ - j₁) * (x₂ - z) ^ (p₂ + l - j₂) *
              polyBernoulliUni k (j₁ + j₂) z =
      -∑ l ∈ Finset.range (p₁ + p₂ + 1),
        genStirlingSecond (1 : R) x₁ 1 x₂ p₂ p₁ l * (-1 : R) ^ l * (l.factorial : R) *
          algebraMap ℚ R
            (recurrenceR ((q : ℤ) - 1) k l /
              (∏ i ∈ Finset.Icc 1 (q + 1), ((l + i : ℕ) : ℚ)) ^ k)) := by
  have h := prop4_2 k p₁ p₂ q x₁ x₂
  simp_rw [← polyBernoulliBivar_eq_sum_uni]
  exact h

/-- Specialization of the univariate-shifted first generalized recurrence to `y, z ∈ {x₁, x₂}`. -/
theorem prop4_2_eq_sum_uni_self (k : ℤ) (p₁ p₂ q : ℕ) (x₁ x₂ : R) :
    (∑ l ∈ Finset.range (q + 1),
        (q.choose l : R) * (-x₁) ^ (q - l) *
          ∑ j₂ ∈ Finset.range (p₂ + 1),
            (p₂.choose j₂ : R) * (x₂ - x₁) ^ (p₂ - j₂) *
              polyBernoulliUni k (p₁ + l + j₂) x₁ =
      ∑ l ∈ Finset.range (q + 1),
        (q.choose l : R) * (-x₁) ^ (q - l) *
          ∑ j₁ ∈ Finset.range (p₁ + l + 1),
            ((p₁ + l).choose j₁ : R) * (x₁ - x₂) ^ (p₁ + l - j₁) *
              polyBernoulliUni k (j₁ + p₂) x₂) ∧
    (∑ l ∈ Finset.range (q + 1),
        (q.choose l : R) * (-x₁) ^ (q - l) *
          ∑ j₁ ∈ Finset.range (p₁ + l + 1),
            ((p₁ + l).choose j₁ : R) * (x₁ - x₂) ^ (p₁ + l - j₁) *
              polyBernoulliUni k (j₁ + p₂) x₂ =
      ∑ l ∈ Finset.range (q + 1),
        (q.choose l : R) * (-x₂) ^ (q - l) *
          ∑ j₂ ∈ Finset.range (p₂ + l + 1),
            ((p₂ + l).choose j₂ : R) * (x₂ - x₁) ^ (p₂ + l - j₂) *
              polyBernoulliUni k (p₁ + j₂) x₁) ∧
    (∑ l ∈ Finset.range (q + 1),
        (q.choose l : R) * (-x₂) ^ (q - l) *
          ∑ j₂ ∈ Finset.range (p₂ + l + 1),
            ((p₂ + l).choose j₂ : R) * (x₂ - x₁) ^ (p₂ + l - j₂) *
              polyBernoulliUni k (p₁ + j₂) x₁ =
      ∑ l ∈ Finset.range (q + 1),
        (q.choose l : R) * (-x₂) ^ (q - l) *
          ∑ j₁ ∈ Finset.range (p₁ + 1),
            (p₁.choose j₁ : R) * (x₁ - x₂) ^ (p₁ - j₁) *
              polyBernoulliUni k (j₁ + p₂ + l) x₂) ∧
    (∑ l ∈ Finset.range (q + 1),
        (q.choose l : R) * (-x₂) ^ (q - l) *
          ∑ j₁ ∈ Finset.range (p₁ + 1),
            (p₁.choose j₁ : R) * (x₁ - x₂) ^ (p₁ - j₁) *
              polyBernoulliUni k (j₁ + p₂ + l) x₂ =
      -∑ j₁ ∈ Finset.range (p₁ + 1), ∑ j₂ ∈ Finset.range (p₂ + 1),
        ∑ l ∈ Finset.range (j₁ + j₂ + 1),
          (p₁.choose j₁ : R) * (p₂.choose j₂ : R) * x₁ ^ (p₁ - j₁) * x₂ ^ (p₂ - j₂) *
            (Nat.stirlingSecond (j₁ + j₂) l : R) * (-1 : R) ^ l * (l.factorial : R) *
            algebraMap ℚ R
              (recurrenceR ((q : ℤ) - 1) k l /
                (∏ i ∈ Finset.Icc 1 (q + 1), ((l + i : ℕ) : ℚ)) ^ k)) := by
  have hmain := prop4_2 k p₁ p₂ q x₁ x₂
  simp_rw [← bivar_eq_sum_uni_fst, ← bivar_eq_sum_uni_snd]
  have hadd : ∀ l j₁ : ℕ, j₁ + (p₂ + l) = j₁ + p₂ + l := fun _ _ ↦ by omega
  refine ⟨trivial, hmain.1, by simp_rw [← hadd, ← bivar_eq_sum_uni_snd], ?_⟩
  simp_rw [← hadd, ← bivar_eq_sum_uni_snd]
  rw [hmain.2]
  congr 1
  simpa only [mul_assoc] using sum_genStirlingSecond_mul_eq x₁ x₂ p₁ p₂ fun l ↦
    (-1 : R) ^ l * (l.factorial : R) * algebraMap ℚ R
      (recurrenceR ((q : ℤ) - 1) k l / (∏ i ∈ Finset.Icc 1 (q + 1), ((l + i : ℕ) : ℚ)) ^ k)

/-- Specialization of the first generalized recurrence at `x₂ = 0`. -/
theorem prop4_2_eq_sum_uni_zero (k : ℤ) (p₁ p₂ q : ℕ) (x₁ : R) :
    (∑ l ∈ Finset.range (q + 1),
        (q.choose l : R) * (-x₁) ^ (q - l) *
          ∑ j₂ ∈ Finset.range (p₂ + 1),
            (p₂.choose j₂ : R) * (-x₁) ^ (p₂ - j₂) *
              polyBernoulliUni k (p₁ + l + j₂) x₁ =
      ∑ l ∈ Finset.range (q + 1),
        (q.choose l : R) * (-x₁) ^ (q - l) *
          ∑ j₁ ∈ Finset.range (p₁ + l + 1),
            ((p₁ + l).choose j₁ : R) * x₁ ^ (p₁ + l - j₁) *
              algebraMap ℚ R (polyBernoulliNum k (j₁ + p₂))) ∧
    (∑ l ∈ Finset.range (q + 1),
        (q.choose l : R) * (-x₁) ^ (q - l) *
          ∑ j₁ ∈ Finset.range (p₁ + l + 1),
            ((p₁ + l).choose j₁ : R) * x₁ ^ (p₁ + l - j₁) *
              algebraMap ℚ R (polyBernoulliNum k (j₁ + p₂)) =
      ∑ j₂ ∈ Finset.range (p₂ + q + 1),
        ((p₂ + q).choose j₂ : R) * (-x₁) ^ (p₂ + q - j₂) *
          polyBernoulliUni k (p₁ + j₂) x₁) ∧
    (∑ j₂ ∈ Finset.range (p₂ + q + 1),
        ((p₂ + q).choose j₂ : R) * (-x₁) ^ (p₂ + q - j₂) *
          polyBernoulliUni k (p₁ + j₂) x₁ =
      ∑ j₁ ∈ Finset.range (p₁ + 1),
        (p₁.choose j₁ : R) * x₁ ^ (p₁ - j₁) *
          algebraMap ℚ R (polyBernoulliNum k (j₁ + p₂ + q))) ∧
    (∑ j₁ ∈ Finset.range (p₁ + 1),
        (p₁.choose j₁ : R) * x₁ ^ (p₁ - j₁) *
          algebraMap ℚ R (polyBernoulliNum k (j₁ + p₂ + q)) =
      -∑ l ∈ Finset.range (p₁ + p₂ + 1),
        genStirlingSecond (1 : R) x₁ 1 0 p₂ p₁ l * (-1 : R) ^ l * (l.factorial : R) *
          algebraMap ℚ R
            (recurrenceR ((q : ℤ) - 1) k l /
              (∏ i ∈ Finset.Icc 1 (q + 1), ((l + i : ℕ) : ℚ)) ^ k)) := by
  have h := prop4_2_eq_sum_uni_self k p₁ p₂ q x₁ 0
  simp only [zero_sub, sub_zero, neg_zero, polyBernoulliUni_zero, sum_choose_zero_pow] at h
  have hmain := (prop4_2 k p₁ p₂ q x₁ 0).2
  have hbiv0 : ∀ l : ℕ, polyBernoulliBivar k p₁ (p₂ + l) x₁ 0 =
      ∑ j₁ ∈ Finset.range (p₁ + 1), (p₁.choose j₁ : R) * x₁ ^ (p₁ - j₁) *
        algebraMap ℚ R (polyBernoulliNum k (j₁ + p₂ + l)) := fun l ↦ by
    rw [polyBernoulliBivar_zero_snd]
    exact Finset.sum_congr rfl fun j₁ _ ↦ by rw [Nat.add_assoc]
  simp_rw [neg_zero, hbiv0, sum_choose_zero_pow] at hmain
  exact ⟨h.1, h.2.1, h.2.2.1, hmain⟩

private lemma polyBernoulliUni_one_one (m : ℕ) :
    polyBernoulliUni (1 : ℤ) m (1 : R) = (-1 : R) ^ m * algebraMap ℚ R (_root_.bernoulli m) := by
  have hsub : (Polynomial.bernoulli m).eval (1 : ℚ) = (-1 : ℚ) ^ m * _root_.bernoulli m := by
    simpa [Polynomial.bernoulli_eval_zero] using Polynomial.bernoulli_eval_one_sub m 0
  rw [polyBernoulliUni_one_left, ← map_one (algebraMap ℚ R), Polynomial.aeval_algebraMap_apply,
    Polynomial.coe_aeval_eq_eval, hsub, map_mul, map_pow, map_neg, map_one]

/-- Carlitz's binomial identity for classical Bernoulli numbers. -/
theorem carlitz_identity (p₁ p₂ : ℕ) :
    ((-1 : R) ^ (p₁ + p₂) *
        ∑ j₂ ∈ Finset.range (p₂ + 1),
          (p₂.choose j₂ : R) * algebraMap ℚ R (_root_.bernoulli (p₁ + j₂)) =
      ∑ j₁ ∈ Finset.range (p₁ + 1),
        (p₁.choose j₁ : R) * algebraMap ℚ R (_root_.bernoulli (j₁ + p₂))) ∧
    (∑ j₁ ∈ Finset.range (p₁ + 1),
        (p₁.choose j₁ : R) * algebraMap ℚ R (_root_.bernoulli (j₁ + p₂)) =
      ∑ j₁ ∈ Finset.range (p₁ + 1), ∑ l ∈ Finset.range (j₁ + p₂ + 1),
        (p₁.choose j₁ : R) * (Nat.stirlingSecond (j₁ + p₂) l : R) *
          (-1 : R) ^ l * (l.factorial : R) * algebraMap ℚ R (1 / (l + 1 : ℚ))) := by
  have h := prop4_2_eq_sum_uni_zero (R := R) 1 p₁ p₂ 0 1
  simp only [zero_add, Finset.range_one, Finset.sum_singleton, Nat.choose_zero_right,
    Nat.cast_one, one_mul, tsub_zero, pow_zero, add_zero, one_pow, mul_one,
    polyBernoulliNum_one_left, polyBernoulliUni_one_one] at h
  have hneg :
      (∑ j₂ ∈ Finset.range (p₂ + 1),
          (p₂.choose j₂ : R) * (-1 : R) ^ (p₂ - j₂) *
            ((-1 : R) ^ (p₁ + j₂) * algebraMap ℚ R (_root_.bernoulli (p₁ + j₂)))) =
        (-1 : R) ^ (p₁ + p₂) *
          ∑ j₂ ∈ Finset.range (p₂ + 1),
            (p₂.choose j₂ : R) * algebraMap ℚ R (_root_.bernoulli (p₁ + j₂)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j₂ hj₂ ↦ ?_
    have hj₂p : j₂ ≤ p₂ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj₂)
    have hpow : (-1 : R) ^ (p₂ - j₂) * (-1 : R) ^ (p₁ + j₂) = (-1 : R) ^ (p₁ + p₂) := by
      rw [← pow_add, (by omega : p₂ - j₂ + (p₁ + j₂) = p₁ + p₂)]
    calc
      _ = (p₂.choose j₂ : R) * ((-1 : R) ^ (p₂ - j₂) * (-1 : R) ^ (p₁ + j₂)) *
            algebraMap ℚ R (_root_.bernoulli (p₁ + j₂)) := by ring
      _ = _ := by rw [hpow]; ring
  rw [hneg] at h
  refine ⟨h.1, Finset.sum_congr rfl fun j₁ _ ↦ ?_⟩
  rw [bernoulli_eq_sum_stirlingSecond, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp only [div_eq_mul_inv, map_mul, map_natCast, map_pow, map_neg, map_one, one_mul]; ring

/-- Bi-variate poly-Bernoulli polynomial form of Carlitz's identity:
$B_{p_1, p_2}^{(1)}(1, 0) = (-1)^{p_1 + p_2} B_{p_1, p_2}^{(1)}(0, 1)$. -/
theorem polyBernoulliBivar_one_zero_eq (p₁ p₂ : ℕ) :
    polyBernoulliBivar 1 p₁ p₂ (1 : R) 0 =
      (-1 : R) ^ (p₁ + p₂) * polyBernoulliBivar 1 p₁ p₂ 0 1 := by
  rw [polyBernoulliBivar_zero_snd, polyBernoulliBivar_zero_fst]
  simp only [one_pow, mul_one, polyBernoulliNum_one_left]
  exact (carlitz_identity (R := R) p₁ p₂).1.symm

/-- Order-$1$ specialization of the first generalized recurrence at $(x_1, x_2) = (1, 0)$ and
$(0, 1)$. -/
theorem prop4_2_one_zero_one (p₁ p₂ q : ℕ) :
    (∑ l ∈ Finset.range (q + 1),
        (q.choose l : R) * (-1 : R) ^ (q - l) * polyBernoulliBivar 1 (p₁ + l) p₂ 1 0 =
      (-1 : R) ^ (p₁ + p₂ + q) *
        ∑ l ∈ Finset.range (q + 1), (q.choose l : R) * polyBernoulliBivar 1 (p₁ + l) p₂ 0 1) ∧
    ((-1 : R) ^ (p₁ + p₂ + q) *
        ∑ l ∈ Finset.range (q + 1), (q.choose l : R) * polyBernoulliBivar 1 (p₁ + l) p₂ 0 1 =
      polyBernoulliBivar 1 p₁ (p₂ + q) 1 0) ∧
    (polyBernoulliBivar 1 p₁ (p₂ + q) 1 0 =
      (-1 : R) ^ (p₁ + p₂ + q) * polyBernoulliBivar 1 p₁ (p₂ + q) 0 1) ∧
    ((-1 : R) ^ (p₁ + p₂ + q) * polyBernoulliBivar 1 p₁ (p₂ + q) 0 1 =
      -∑ l ∈ Finset.range (p₁ + p₂ + 1),
        genStirlingSecond (1 : R) 1 1 0 p₂ p₁ l * (-1 : R) ^ l * (l.factorial : R) *
          algebraMap ℚ R
            (recurrenceR ((q : ℤ) - 1) 1 l /
              ∏ i ∈ Finset.Icc 1 (q + 1), ((l + i : ℕ) : ℚ))) := by
  have h := prop4_2 (R := R) 1 p₁ p₂ q 1 0
  simp only [zpow_one, neg_zero, sum_choose_zero_pow] at h
  have h12 : (∑ l ∈ Finset.range (q + 1),
        (q.choose l : R) * (-1 : R) ^ (q - l) * polyBernoulliBivar 1 (p₁ + l) p₂ 1 0) =
      (-1 : R) ^ (p₁ + p₂ + q) *
        ∑ l ∈ Finset.range (q + 1), (q.choose l : R) * polyBernoulliBivar 1 (p₁ + l) p₂ 0 1 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hlq : l ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    rw [polyBernoulliBivar_one_zero_eq]
    have hpow : (-1 : R) ^ (q - l) * (-1 : R) ^ (p₁ + l + p₂) = (-1 : R) ^ (p₁ + p₂ + q) := by
      rw [← pow_add, (by omega : q - l + (p₁ + l + p₂) = p₁ + p₂ + q)]
    calc
      _ = (q.choose l : R) * ((-1 : R) ^ (q - l) * (-1 : R) ^ (p₁ + l + p₂)) *
            polyBernoulliBivar 1 (p₁ + l) p₂ 0 1 := by ring
      _ = _ := by rw [hpow]; ring
  have h34 : polyBernoulliBivar 1 p₁ (p₂ + q) (1 : R) 0 =
      (-1 : R) ^ (p₁ + p₂ + q) * polyBernoulliBivar 1 p₁ (p₂ + q) 0 1 := by
    rw [polyBernoulliBivar_one_zero_eq, (by omega : p₁ + (p₂ + q) = p₁ + p₂ + q)]
  exact ⟨h12, h12.symm.trans h.1, h34, h34.symm.trans h.2⟩

/-- Explicit Bernoulli-number expansion of the order-$1$ specialization of the first generalized
recurrence. -/
theorem prop4_2_one_zero_one_explicit (p₁ p₂ q : ℕ) :
    (∑ l ∈ Finset.range (q + 1),
        (q.choose l : R) * (-1 : R) ^ (q - l) *
          ∑ j₁ ∈ Finset.range (p₁ + l + 1),
            ((p₁ + l).choose j₁ : R) * algebraMap ℚ R (_root_.bernoulli (j₁ + p₂)) =
      (-1 : R) ^ (p₁ + p₂ + q) *
        ∑ l ∈ Finset.range (q + 1), (q.choose l : R) *
          ∑ j₂ ∈ Finset.range (p₂ + 1),
            (p₂.choose j₂ : R) * algebraMap ℚ R (_root_.bernoulli (p₁ + l + j₂))) ∧
    ((-1 : R) ^ (p₁ + p₂ + q) *
        ∑ l ∈ Finset.range (q + 1), (q.choose l : R) *
          ∑ j₂ ∈ Finset.range (p₂ + 1),
            (p₂.choose j₂ : R) * algebraMap ℚ R (_root_.bernoulli (p₁ + l + j₂)) =
      ∑ j₁ ∈ Finset.range (p₁ + 1),
        (p₁.choose j₁ : R) * algebraMap ℚ R (_root_.bernoulli (j₁ + p₂ + q))) ∧
    (∑ j₁ ∈ Finset.range (p₁ + 1),
        (p₁.choose j₁ : R) * algebraMap ℚ R (_root_.bernoulli (j₁ + p₂ + q)) =
      (-1 : R) ^ (p₁ + p₂ + q) *
        ∑ j₂ ∈ Finset.range (p₂ + q + 1),
          ((p₂ + q).choose j₂ : R) * algebraMap ℚ R (_root_.bernoulli (p₁ + j₂))) ∧
    ((-1 : R) ^ (p₁ + p₂ + q) *
        ∑ j₂ ∈ Finset.range (p₂ + q + 1),
          ((p₂ + q).choose j₂ : R) * algebraMap ℚ R (_root_.bernoulli (p₁ + j₂)) =
      -∑ l ∈ Finset.range (p₁ + p₂ + 1), ∑ j₁ ∈ Finset.range (p₁ + 1),
        (p₁.choose j₁ : R) * (Nat.stirlingSecond (j₁ + p₂) l : R) *
          (-1 : R) ^ l * (l.factorial : R) *
          algebraMap ℚ R
            (recurrenceR ((q : ℤ) - 1) 1 l /
              ∏ i ∈ Finset.Icc 1 (q + 1), ((l + i : ℕ) : ℚ))) := by
  have h := prop4_2_one_zero_one (R := R) p₁ p₂ q
  simp only [polyBernoulliBivar_zero_snd, polyBernoulliBivar_zero_fst, one_pow, mul_one,
    polyBernoulliNum_one_left] at h
  have hadd : ∀ j₁ : ℕ, j₁ + (p₂ + q) = j₁ + p₂ + q := fun _ ↦ by omega
  simp_rw [hadd] at h
  have hrhs :
      (-∑ l ∈ Finset.range (p₁ + p₂ + 1),
          genStirlingSecond (1 : R) 1 1 0 p₂ p₁ l * (-1 : R) ^ l * (l.factorial : R) *
            algebraMap ℚ R
              (recurrenceR ((q : ℤ) - 1) 1 l /
                ∏ i ∈ Finset.Icc 1 (q + 1), ((l + i : ℕ) : ℚ))) =
        -∑ l ∈ Finset.range (p₁ + p₂ + 1), ∑ j₁ ∈ Finset.range (p₁ + 1),
          (p₁.choose j₁ : R) * (Nat.stirlingSecond (j₁ + p₂) l : R) *
            (-1 : R) ^ l * (l.factorial : R) *
            algebraMap ℚ R
              (recurrenceR ((q : ℤ) - 1) 1 l /
                 ∏ i ∈ Finset.Icc 1 (q + 1), ((l + i : ℕ) : ℚ)) := by
    congr 1
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hgsn :
        genStirlingSecond (1 : R) 1 1 0 p₂ p₁ l =
          ∑ j₁ ∈ Finset.range (p₁ + 1),
            (p₁.choose j₁ : R) * (Nat.stirlingSecond (j₁ + p₂) l : R) := by
      rw [genStirlingSecond_eq_sum_stirlingSecond]
      refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
      have h0 :
          ∑ j₂ ∈ Finset.range (p₂ + 1),
              (p₁.choose j₁ : R) * (p₂.choose j₂ : R) * (1 : R) ^ (p₁ - j₁) *
                (0 : R) ^ (p₂ - j₂) * (Nat.stirlingSecond (j₁ + j₂) l : R) =
            ∑ j₂ ∈ Finset.range (p₂ + 1),
              (p₂.choose j₂ : R) * (0 : R) ^ (p₂ - j₂) *
                ((p₁.choose j₁ : R) * (Nat.stirlingSecond (j₁ + j₂) l : R)) :=
        Finset.sum_congr rfl fun j₂ _ ↦ by simp; ring
      rw [h0, sum_choose_zero_pow p₂]
    rw [hgsn]
    simp_rw [Finset.sum_mul]
  rw [hrhs] at h; exact h

/-- Closed evaluation of the first generalized recurrence at order $k = 0$, recovering the
$r = 0$ shifted factorial--Stirling identity. -/
theorem prop4_2_zero_order (p₁ p₂ q : ℕ) (x₁ x₂ : R) :
    (∑ l ∈ Finset.range (q + 1),
        (q.choose l : R) * (-x₁) ^ (q - l) * polyBernoulliBivar 0 (p₁ + l) p₂ x₁ x₂ =
      (-1 : R) ^ q * (x₁ - 1) ^ p₁ * (x₂ - 1) ^ p₂) ∧
    (∑ l ∈ Finset.range (q + 1),
        (q.choose l : R) * (-x₂) ^ (q - l) * polyBernoulliBivar 0 p₁ (p₂ + l) x₁ x₂ =
      (-1 : R) ^ q * (x₁ - 1) ^ p₁ * (x₂ - 1) ^ p₂) ∧
    (-∑ l ∈ Finset.range (p₁ + p₂ + 1),
        genStirlingSecond (1 : R) x₁ 1 x₂ p₂ p₁ l * (-1 : R) ^ l * (l.factorial : R) *
          algebraMap ℚ R
            (recurrenceR ((q : ℤ) - 1) 0 l /
              (∏ i ∈ Finset.Icc 1 (q + 1), ((l + i : ℕ) : ℚ)) ^ (0 : ℤ)) =
      (-1 : R) ^ q * (x₁ - 1) ^ p₁ * (x₂ - 1) ^ p₂) := by
  have hmain := prop4_2 0 p₁ p₂ q x₁ x₂
  have hcoeff : ∀ l : ℕ,
      algebraMap ℚ R
          (recurrenceR ((q : ℤ) - 1) 0 l /
            (∏ i ∈ Finset.Icc 1 (q + 1), ((l + i : ℕ) : ℚ)) ^ (0 : ℤ)) =
        -((-1 : R) ^ q) := fun l ↦ by
    rw [zpow_zero, div_one]
    cases q with
    | zero => simp
    | succ μ =>
      have hsub : ((μ + 1 : ℕ) : ℤ) - 1 = (μ : ℤ) := by omega
      rw [hsub, recurrenceR_zero_order, map_pow, map_neg, map_one, pow_succ]
      ring
  have hrhs :
      (-∑ l ∈ Finset.range (p₁ + p₂ + 1),
          genStirlingSecond (1 : R) x₁ 1 x₂ p₂ p₁ l * (-1 : R) ^ l * (l.factorial : R) *
            algebraMap ℚ R
              (recurrenceR ((q : ℤ) - 1) 0 l /
                (∏ i ∈ Finset.Icc 1 (q + 1), ((l + i : ℕ) : ℚ)) ^ (0 : ℤ))) =
        (-1 : R) ^ q * (x₁ - 1) ^ p₁ * (x₂ - 1) ^ p₂ := by
    simp_rw [hcoeff]
    have hpull :
        (-∑ l ∈ Finset.range (p₁ + p₂ + 1),
            genStirlingSecond (1 : R) x₁ 1 x₂ p₂ p₁ l * (-1 : R) ^ l * (l.factorial : R) *
              -((-1 : R) ^ q)) =
          (-1 : R) ^ q * ∑ l ∈ Finset.range (p₁ + p₂ + 1),
            genStirlingSecond (1 : R) x₁ 1 x₂ p₂ p₁ l * (-1 : R) ^ l *
              ((l + 0).factorial : R) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun l _ ↦ by simp only [add_zero]; ring
    rw [hpull, sum_genStirlingSecond_mul_factorial_add p₁ p₂ 0 x₁ x₂]
    simp only [Nat.factorial_zero, Nat.cast_one, one_mul, Nat.cast_zero, sub_zero]
    ring
  exact ⟨hmain.1.trans (hmain.2.trans hrhs), hmain.2.trans hrhs, hrhs⟩

/-- Closed evaluation of the first generalized recurrence at order $k = -1$, recovering the
$r = 1$ shifted factorial--Stirling identity. -/
theorem prop4_2_neg_one_order (p₁ p₂ q : ℕ) (x₁ x₂ : R) :
    (∑ l ∈ Finset.range (q + 1),
        (q.choose l : R) * (-x₁) ^ (q - l) * polyBernoulliBivar (-1) (p₁ + l) p₂ x₁ x₂ =
      (-2 : R) ^ q * (x₁ - 2) ^ p₁ * (x₂ - 2) ^ p₂) ∧
    (∑ l ∈ Finset.range (q + 1),
        (q.choose l : R) * (-x₂) ^ (q - l) * polyBernoulliBivar (-1) p₁ (p₂ + l) x₁ x₂ =
      (-2 : R) ^ q * (x₁ - 2) ^ p₁ * (x₂ - 2) ^ p₂) ∧
    (-∑ l ∈ Finset.range (p₁ + p₂ + 1),
        genStirlingSecond (1 : R) x₁ 1 x₂ p₂ p₁ l * (-1 : R) ^ l * (l.factorial : R) *
          algebraMap ℚ R
            (recurrenceR ((q : ℤ) - 1) (-1) l /
              (∏ i ∈ Finset.Icc 1 (q + 1), ((l + i : ℕ) : ℚ)) ^ (-1 : ℤ)) =
      (-2 : R) ^ q * (x₁ - 2) ^ p₁ * (x₂ - 2) ^ p₂) := by
  have hmain := prop4_2 (-1) p₁ p₂ q x₁ x₂
  have hcoeff : ∀ l : ℕ,
      (l.factorial : R) * algebraMap ℚ R
          (recurrenceR ((q : ℤ) - 1) (-1) l /
            (∏ i ∈ Finset.Icc 1 (q + 1), ((l + i : ℕ) : ℚ)) ^ (-1 : ℤ)) =
        -((-2 : R) ^ q * ((l + 1).factorial : R)) := fun l ↦ by
    have hqrat :
        recurrenceR ((q : ℤ) - 1) (-1) l /
            (∏ i ∈ Finset.Icc 1 (q + 1), ((l + i : ℕ) : ℚ)) ^ (-1 : ℤ) =
          -((-2 : ℚ) ^ q * ((l + 1 : ℕ) : ℚ)) := by
      rw [zpow_neg_one, div_inv_eq_mul]
      cases q with
      | zero => simp
      | succ μ =>
        have hsub : ((μ + 1 : ℕ) : ℤ) - 1 = (μ : ℤ) := by omega
        have hsplit : Finset.Icc 1 (μ + 2) = insert 1 (Finset.Icc 2 (μ + 2)) := by
          ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hne : ∏ i ∈ Finset.Icc 2 (μ + 2), ((l + i : ℕ) : ℚ) ≠ 0 :=
          prod_Icc_one_ne_zero 2 (μ + 2) l (by omega)
        rw [hsub, recurrenceR_neg_one_order, show μ + 1 + 1 = μ + 2 by omega, hsplit,
          Finset.prod_insert (by simp)]
        field_simp [hne]
        have hpow : (-2 : ℚ) ^ (μ + 1) = (-1 : ℚ) ^ (μ + 1) * 2 ^ (μ + 1) := by
          rw [← mul_pow]; norm_num
        rw [hpow, pow_succ (-1 : ℚ) μ]
        ring
    rw [hqrat, map_neg, map_mul, map_pow, map_neg, map_ofNat, map_natCast,
      Nat.factorial_succ l, Nat.cast_mul]
    ring
  have hrhs :
      (-∑ l ∈ Finset.range (p₁ + p₂ + 1),
          genStirlingSecond (1 : R) x₁ 1 x₂ p₂ p₁ l * (-1 : R) ^ l * (l.factorial : R) *
            algebraMap ℚ R
              (recurrenceR ((q : ℤ) - 1) (-1) l /
                (∏ i ∈ Finset.Icc 1 (q + 1), ((l + i : ℕ) : ℚ)) ^ (-1 : ℤ))) =
        (-2 : R) ^ q * (x₁ - 2) ^ p₁ * (x₂ - 2) ^ p₂ := by
    have hpull :
        (-∑ l ∈ Finset.range (p₁ + p₂ + 1),
            genStirlingSecond (1 : R) x₁ 1 x₂ p₂ p₁ l * (-1 : R) ^ l * (l.factorial : R) *
              algebraMap ℚ R
                (recurrenceR ((q : ℤ) - 1) (-1) l /
                  (∏ i ∈ Finset.Icc 1 (q + 1), ((l + i : ℕ) : ℚ)) ^ (-1 : ℤ))) =
          (-2 : R) ^ q * ∑ l ∈ Finset.range (p₁ + p₂ + 1),
            genStirlingSecond (1 : R) x₁ 1 x₂ p₂ p₁ l * (-1 : R) ^ l *
              ((l + 1).factorial : R) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [mul_assoc (genStirlingSecond (1 : R) x₁ 1 x₂ p₂ p₁ l * (-1 : R) ^ l), hcoeff l]
      ring
    rw [hpull, sum_genStirlingSecond_mul_factorial_add p₁ p₂ 1 x₁ x₂]
    simp only [Nat.factorial_one, Nat.cast_one, one_mul]
    have h1 : x₁ - 1 - 1 = x₁ - 2 := by ring
    have h2 : x₂ - 1 - 1 = x₂ - 2 := by ring
    rw [h1, h2]
    ring
  exact ⟨hmain.1.trans (hmain.2.trans hrhs), hmain.2.trans hrhs, hrhs⟩

end FirstGeneralizedRecurrence

/-! ### Non-Vacuity Witnesses -/

section Witnesses

/-- Concrete rational evaluations confirming `prop4_2`, `prop4_2_q_one`, `carlitz_identity`,
`polyBernoulliBivar_one_zero_eq`, and `prop4_2_neg_one_order` on non-degenerate parameters. -/
theorem exists_recurrences_nonvacuous_witness :
    (∑ l ∈ Finset.range 2,
        ((1 : ℕ).choose l : ℚ) * (-1 : ℚ) ^ (1 - l) * polyBernoulliBivar 1 (1 + l) 1 1 2 =
      -1 / 2) ∧
    (∑ l ∈ Finset.range 2,
        ((1 : ℕ).choose l : ℚ) * (-2 : ℚ) ^ (1 - l) * polyBernoulliBivar 1 1 (1 + l) 1 2 =
      -1 / 2) ∧
    (-∑ l ∈ Finset.range 3,
        genStirlingSecond (1 : ℚ) 1 1 2 1 1 l * (-1 : ℚ) ^ l * (l.factorial : ℚ) *
          (((l + 1 : ℚ) / ((l + 2 : ℚ) ^ (1 : ℤ))) -
            ((l : ℚ) / ((l + 1 : ℚ) ^ (1 : ℤ)))) = -1 / 2) ∧
    ((-1 : ℚ) ^ (1 + 2) *
        ∑ j₂ ∈ Finset.range 3, ((2 : ℕ).choose j₂ : ℚ) * _root_.bernoulli (1 + j₂) = 1 / 6) ∧
    (∑ j₁ ∈ Finset.range 2, ((1 : ℕ).choose j₁ : ℚ) * _root_.bernoulli (j₁ + 2) = 1 / 6) ∧
    polyBernoulliBivar 1 1 2 (1 : ℚ) 0 = 1 / 6 ∧
    (-1 : ℚ) ^ (1 + 2) * polyBernoulliBivar 1 1 2 (0 : ℚ) 1 = 1 / 6 ∧
    (∑ l ∈ Finset.range 3,
        ((2 : ℕ).choose l : ℚ) * (-3 : ℚ) ^ (2 - l) * polyBernoulliBivar (-1) (1 + l) 1 3 5 =
      12) := by
  have hlhs :
      -(1 : ℚ) * polyBernoulliBivar 1 1 1 1 2 + polyBernoulliBivar 1 2 1 1 2 = -1 / 2 := by
    rw [polyBernoulliBivar_one_one, polyBernoulliBivar_swap 1 2 1, polyBernoulliBivar_one_two]
    norm_num
  have hq1 := prop4_2_q_one (R := ℚ) 1 1 1 1 2
  have hc := carlitz_identity (R := ℚ) 1 2
  have hneg1 := (prop4_2_neg_one_order (R := ℚ) 1 1 2 3 5).1
  have hb3 : _root_.bernoulli 3 = 0 :=
    _root_.bernoulli_eq_zero_of_odd (by decide : Odd 3) (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [Finset.sum_range_succ] using hlhs
  · simpa [Finset.sum_range_succ] using hq1.1.symm.trans hlhs
  · simpa [Algebra.algebraMap_self] using hq1.2.symm.trans (hq1.1.symm.trans hlhs)
  · simpa [Algebra.algebraMap_self] using hc.1.trans (by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero]
      norm_num [_root_.bernoulli_two, hb3])
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [_root_.bernoulli_two, hb3]
  · rw [polyBernoulliBivar_zero_snd]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, polyBernoulliNum_one_left,
      Algebra.algebraMap_self, RingHom.id_apply]
    norm_num [_root_.bernoulli_two, hb3]
  · rw [← polyBernoulliBivar_one_zero_eq, polyBernoulliBivar_zero_snd]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, polyBernoulliNum_one_left,
      Algebra.algebraMap_self, RingHom.id_apply]
    norm_num [_root_.bernoulli_two, hb3]
  · rw [hneg1]
    norm_num

end Witnesses

end Papers.arxiv_2211_09278

