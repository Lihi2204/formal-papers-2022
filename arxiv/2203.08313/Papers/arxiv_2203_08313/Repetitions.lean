module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasiliki Bitsouni, Nikolaos Gialelis, "A
   note on the multivariate generalization of a basic simple inequality", arXiv:2203.08313v2,
   https://arxiv.org/abs/2203.08313. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2203_08313.Straightforward

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Multivariate Exponential Inequality with Repeated Entries

This module formalizes the repeated-entry generalizations of the multivariate exponential
inequality from Vasiliki Bitsouni and Nikolaos Gialelis, *A note on the multivariate
generalization of a basic simple inequality* (`arXiv:2203.08313v2`), under standard Lean axioms.

Given block multiplicities $r_1, \dots, r_n \ge 1$ with total count $m = \sum_{i = 1}^n r_i$, real
entries $x_1, \dots, x_n$, and scaling weights $\tau_{ij}$ ($1 \le i \le n$, $1 \le j \le r_i$)
such that the $m$ scaled values $\tau_{ij} x_i$ are pairwise distinct and nonnegative, applying the
distinct-entry multivariate inequality to the flattened tuple $(\tau_{ij} x_i)_{i, j}$ and
cancelling $x_i^{r_i - 1}$ between the within-block numerator and denominator factors yields
$$ \prod_{i = 1}^n \prod_{j = 1}^{r_i} (1 + \tau_{ij} x_i)^{a_{ij}}
  \le \exp\!\left(\frac{1}{m} \prod_{i = 1}^n x_i^{r_i} \prod_{j = 1}^{r_i} \tau_{ij}\right), $$
where
$$ a_{ij} = \frac{\left(\prod_{k \ne i} x_k^{r_k} \prod_{\ell = 1}^{r_k} \tau_{k\ell}\right)
    \left(\prod_{\ell \ne j} \tau_{i\ell}\right)}
  {\left(\prod_{k \ne i} \prod_{\ell = 1}^{r_k} (\tau_{k\ell} x_k - \tau_{ij} x_i)\right)
    \left(\prod_{\ell \ne j} (\tau_{i\ell} - \tau_{ij})\right)}, $$
with equality if and only if $\tau_{ij} x_i = 0$ for some pair $(i, j)$. Specializing to linear
multiplicity weights $\tau_{ij} = j$ ($1 \le j \le r_i$, on `Fin (r i)` via `(j : ℕ) + 1`)
replaces $\prod_{\ell = 1}^{r_k} \tau_{k\ell}$ by $r_k!$ and yields
$$ \prod_{i = 1}^n \prod_{j = 1}^{r_i} (1 + j x_i)^{a_{ij}}
  \le \exp\!\left(\frac{1}{m} \prod_{i = 1}^n r_i! x_i^{r_i}\right), $$
under cross-block non-collision $\ell x_k \ne j x_i$ ($i \ne k$, $1 \le j \le r_i$,
$1 \le \ell \le r_k$), with equality if and only if $x_i = 0$ for some $i$ (including $r_i \ge 2$).

## Main declarations

* `Papers.arxiv_2203_08313.scaledMultivariateExp`, `scaledMultivariateExp_def`,
  `scaledMultivariateExp_apply`, `scaledMultivariateExp_denom_ne_zero`,
  `scaledMultivariateExp_eq_multivariateExp`, `scaledMultivariateExp_const_one`: the
  $\tau_{ij}$-scaled exponent $a_{ij}$, denominator nonvanishing, flattening bridge to
  `multivariateExp`, and unit-multiplicity specialization.
* `Papers.arxiv_2203_08313.prod_one_add_scaled_rpow_lt_exp`,
  `prod_one_add_scaled_rpow_eq_exp_of_eq_zero`, `prod_one_add_scaled_rpow_le_exp`,
  `prod_one_add_scaled_rpow_eq_exp_iff`, `prod_one_add_scaled_rpow_lt_exp_benchmark`: strict and
  non-strict $\tau_{ij}$-scaled multivariate inequalities, equality characterization, and a
  two-block non-unit-weight benchmark.
* `Papers.arxiv_2203_08313.repeatedMultivariateExp`, `repeatedMultivariateExp_def`,
  `repeatedMultivariateExp_apply`, `repeatedMultivariateExp_eq_scaledMultivariateExp`,
  `repeatedMultivariateExp_const_one`: the linear-multiplicity exponent for $\tau_{ij} = j$ and its
  algebraic equivalence with `scaledMultivariateExp`.
* `Papers.arxiv_2203_08313.repeated_collision_num_eq_two`, `repeated_collision_denom_eq_zero`,
  `repeated_collision_exp_lt_prod`, `counterexample_repeated_collision`: collision witness on
  $n = 2$, $r = (2, 1)$, $x = (1, 2)$ where $1 \cdot x_2 = 2 \cdot x_1 = 2$ causes denominator
  vanishing with nonzero numerator and reverses the inequality under totalized division.
* `Papers.arxiv_2203_08313.repeatedMultivariateExp_denom_ne_zero`,
  `forall_repeatedMultivariateExp_denom_ne_zero_iff`, `injective_of_repeated_distinct`,
  `repeated_distinct_const_one_iff_injective`, `repeated_distinct_iff_injective_and_cross`:
  characterization of denominator nonvanishing by cross-block non-collision $\ell x_k \ne j x_i$
  and its relation to `Function.Injective x`.
* `Papers.arxiv_2203_08313.repeatedMultivariateExp_of_eq_zero_ne`,
  `repeatedMultivariateExp_of_eq_zero_self`, `prod_one_add_repeated_rpow_lt_exp`,
  `prod_one_add_repeated_rpow_eq_exp_of_eq_zero`, `prod_one_add_repeated_rpow_le_exp`,
  `prod_one_add_repeated_rpow_eq_exp_iff`, `prod_one_add_repeated_rpow_lt_exp_one_three_seven`,
  `prod_one_add_repeated_rpow_eq_exp_zero_three_seven`, `repeated_benchmark_one_three_seven`,
  `repeated_benchmark_zero_three_seven`: the sharp repaired linear-multiplicity inequality,
  equality characterization (including $r_{i_0} \ge 2$ when $x_{i_0} = 0$), and three-block
  non-vacuity benchmarks.

## Source correspondence

* `BG2022_arXiv_v2.tex` (`arXiv:2203.08313v2`):
  -  (Section 4, line 414, general $\tau_{ij}$-scaled inequality and equality case):
    `scaledMultivariateExp`, `scaledMultivariateExp_def`, `scaledMultivariateExp_apply`,
    `scaledMultivariateExp_denom_ne_zero`, `scaledMultivariateExp_eq_multivariateExp`,
    `scaledMultivariateExp_const_one`, `prod_one_add_scaled_rpow_lt_exp`,
    `prod_one_add_scaled_rpow_eq_exp_of_eq_zero`, `prod_one_add_scaled_rpow_le_exp`,
    `prod_one_add_scaled_rpow_eq_exp_iff`, `prod_one_add_scaled_rpow_lt_exp_benchmark`.
  -  (Section 4, lines 415--420, $\tau_{ij} = j$ specialization and equality
    characterization): `repeatedMultivariateExp`, `repeatedMultivariateExp_def`,
    `repeatedMultivariateExp_apply`, `repeatedMultivariateExp_eq_scaledMultivariateExp`,
    `repeatedMultivariateExp_const_one`, `repeated_collision_num_eq_two`,
    `repeated_collision_denom_eq_zero`, `repeated_collision_exp_lt_prod`,
    `counterexample_repeated_collision`, `repeatedMultivariateExp_denom_ne_zero`,
    `forall_repeatedMultivariateExp_denom_ne_zero_iff`, `injective_of_repeated_distinct`,
    `repeated_distinct_const_one_iff_injective`, `repeated_distinct_iff_injective_and_cross`,
    `repeatedMultivariateExp_of_eq_zero_ne`, `repeatedMultivariateExp_of_eq_zero_self`,
    `prod_one_add_repeated_rpow_lt_exp`, `prod_one_add_repeated_rpow_eq_exp_of_eq_zero`,
    `prod_one_add_repeated_rpow_le_exp`, `prod_one_add_repeated_rpow_eq_exp_iff`,
    `prod_one_add_repeated_rpow_lt_exp_one_three_seven`,
    `prod_one_add_repeated_rpow_eq_exp_zero_three_seven`, `repeated_benchmark_one_three_seven`,
    `repeated_benchmark_zero_three_seven`.

## Formalization Notes

* In `BG2022_arXiv_v2.tex` (`arXiv:2203.08313v2`), Section 4, line 414, the unnumbered display
  for $a_{ij}$ writes
  $\prod_{k \ne i} {\tau_k}^{r_k} \prod_{\ell = 1}^{r_k} \tau_{k\ell}$ in the numerator. Because
  $\tau$ is doubly indexed as $\tau_{k\ell}$, ${\tau_k}^{r_k}$ is a typographical slip for
  ${x_k}^{r_k}$, as confirmed immediately on line 419 where setting $\tau_{k\ell} = \ell$ yields
  $\prod_{k \ne i} r_k! {x_k}^{r_k}$. `scaledMultivariateExp` uses the intended factor
  `x k ^ r k`.
* In Section 4, `\eqref{gennn}` (lines 415--420), specializing to $\tau_{ij} = j$ for pairwise
  distinct nonnegative real numbers $x_1, \dots, x_n$ additionally requires cross-block
  distinctness $\ell x_k \ne j x_i$ for all $i \ne k$, $1 \le j \le r_i$, and $1 \le \ell \le r_k$
  so that the cross-block denominator factor $\prod_{k \ne i} \prod_{\ell = 1}^{r_k} (\ell x_k -
  j x_i)$ of $a_{ij}$ does not vanish. For $n = 2$, $r = (2, 1)$, and $x = (1, 2)$, the entries of
  $x$ are pairwise distinct and positive, yet $1 \cdot x_2 = 2 \cdot x_1 = 2$ makes the denominator
  of $a_{12}$ vanish while its numerator equals $2$, and under Lean's totalized division $2 / 0 = 0$
  the inequality reverses strictly ($\exp(4 / 3) < 16$, `counterexample_repeated_collision`).
  Adding cross-block non-collision characterizes nonvanishing denominators
  (`forall_repeatedMultivariateExp_denom_ne_zero_iff`) and yields the sharp inequality and equality
  criterion (`prod_one_add_repeated_rpow_le_exp`, `prod_one_add_repeated_rpow_eq_exp_iff`),
  remaining valid even when a zero entry $x_{i_0} = 0$ has multiplicity $r_{i_0} \ge 2$.
-/

@[expose] public section

namespace Papers.arxiv_2203_08313

open Finset

/-! ### Part 1: General $\tau_{ij}$-Scaled Multivariate Inequality -/

/-- General $\tau_{ij}$-scaled multivariate exponent associated to block sizes `r : Fin n → ℕ`,
base entries `x : Fin n → ℝ`, and scaling weights `τ : (i : Fin n) → Fin (r i) → ℝ` at block `i`
and within-block index `j`, after cancelling `x i ^ (r i - 1)` between the within-block numerator
and denominator products. -/
noncomputable def scaledMultivariateExp {n : ℕ} (r : Fin n → ℕ) (x : Fin n → ℝ)
    (τ : (i : Fin n) → Fin (r i) → ℝ) (i : Fin n) (j : Fin (r i)) : ℝ :=
  ((∏ k ∈ Finset.univ.erase i, x k ^ r k * ∏ ℓ : Fin (r k), τ k ℓ) *
      ∏ ℓ ∈ Finset.univ.erase j, τ i ℓ) /
    ((∏ k ∈ Finset.univ.erase i, ∏ ℓ : Fin (r k), (τ k ℓ * x k - τ i j * x i)) *
      ∏ ℓ ∈ Finset.univ.erase j, (τ i ℓ - τ i j))

/-- Unapplied definitional unfolding for `scaledMultivariateExp`. -/
theorem scaledMultivariateExp_def {n : ℕ} :
    scaledMultivariateExp (n := n) = fun r x τ i j ↦
      ((∏ k ∈ Finset.univ.erase i, x k ^ r k * ∏ ℓ : Fin (r k), τ k ℓ) *
          ∏ ℓ ∈ Finset.univ.erase j, τ i ℓ) /
        ((∏ k ∈ Finset.univ.erase i, ∏ ℓ : Fin (r k), (τ k ℓ * x k - τ i j * x i)) *
          ∏ ℓ ∈ Finset.univ.erase j, (τ i ℓ - τ i j)) := rfl

/-- Pointwise evaluation formula for `scaledMultivariateExp`. -/
@[simp, grind =] theorem scaledMultivariateExp_apply {n : ℕ} (r : Fin n → ℕ) (x : Fin n → ℝ)
    (τ : (i : Fin n) → Fin (r i) → ℝ) (i : Fin n) (j : Fin (r i)) :
    scaledMultivariateExp r x τ i j =
      ((∏ k ∈ Finset.univ.erase i, x k ^ r k * ∏ ℓ : Fin (r k), τ k ℓ) *
          ∏ ℓ ∈ Finset.univ.erase j, τ i ℓ) /
        ((∏ k ∈ Finset.univ.erase i, ∏ ℓ : Fin (r k), (τ k ℓ * x k - τ i j * x i)) *
          ∏ ℓ ∈ Finset.univ.erase j, (τ i ℓ - τ i j)) := rfl

/-- Decomposes a product over `(Finset.univ : Finset (Sigma (fun k ↦ Fin (r k)))).erase ⟨i, j⟩`
into the product over blocks `k ≠ i` times the within-block product over `ℓ ≠ j`. -/
private theorem prod_univ_erase_sigma_mk {n : ℕ} {r : Fin n → ℕ} (i : Fin n) (j : Fin (r i))
    (g : Sigma (fun k : Fin n ↦ Fin (r k)) → ℝ) :
    (∏ p ∈ (Finset.univ : Finset (Sigma (fun k : Fin n ↦ Fin (r k)))).erase ⟨i, j⟩, g p) =
      (∏ k ∈ Finset.univ.erase i, ∏ ℓ : Fin (r k), g ⟨k, ℓ⟩) *
        ∏ ℓ ∈ Finset.univ.erase j, g ⟨i, ℓ⟩ := by
  let S₁ : Finset (Sigma (fun k : Fin n ↦ Fin (r k))) :=
    (Finset.univ.erase i).sigma fun _ ↦ Finset.univ
  let emb : Fin (r i) ↪ Sigma (fun k : Fin n ↦ Fin (r k)) :=
    ⟨fun ℓ ↦ ⟨i, ℓ⟩, fun _ _ h ↦ eq_of_heq (Sigma.mk.inj_iff.mp h).2⟩
  let S₂ : Finset (Sigma (fun k : Fin n ↦ Fin (r k))) := (Finset.univ.erase j).map emb
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    rw [Finset.mem_sigma] at hp₁
    rw [Finset.mem_map] at hp₂
    obtain ⟨ℓ, _, rfl⟩ := hp₂
    exact (Finset.mem_erase.mp hp₁.1).1 rfl
  have hunion :
      (Finset.univ : Finset (Sigma (fun k : Fin n ↦ Fin (r k)))).erase ⟨i, j⟩ = S₁ ∪ S₂ := by
    ext ⟨k, ℓ⟩
    by_cases hki : k = i
    · subst hki
      simp only [S₁, S₂, Finset.mem_union, Finset.mem_erase, Finset.mem_univ, and_true,
        Finset.mem_sigma, Finset.mem_map]
      exact ⟨fun hne ↦ Or.inr ⟨ℓ, fun h ↦ hne (h ▸ rfl), rfl⟩,
        fun h ↦ h.elim (fun hk ↦ absurd rfl hk) fun ⟨a, ha, ha_eq⟩ heq ↦
          ha (emb.injective (ha_eq.trans heq))⟩
    · have hne : (⟨k, ℓ⟩ : Sigma (fun k : Fin n ↦ Fin (r k))) ≠ ⟨i, j⟩ :=
        fun h ↦ hki (congrArg Sigma.fst h)
      simp [S₁, S₂, emb, hki, hne]
  rw [hunion, Finset.prod_union hdisj, Finset.prod_sigma, Finset.prod_map]
  rfl

/-- Distinctness of two sigma pairs in the same block `i` from `ℓ ≠ j`. -/
private theorem sigma_mk_same_ne {n : ℕ} {r : Fin n → ℕ} {i : Fin n} {ℓ j : Fin (r i)}
    (h : ℓ ≠ j) :
    (⟨i, ℓ⟩ : Sigma (fun k : Fin n ↦ Fin (r k))) ≠ ⟨i, j⟩ :=
  fun heq ↦ h (eq_of_heq (Sigma.mk.inj_iff.mp heq).2)

/-- Whenever `p ↦ τ p.1 p.2 * x p.1` is injective on `Sigma (fun i : Fin n ↦ Fin (r i))`, the
denominator of `scaledMultivariateExp r x τ i j` is nonzero at every `(i, j)`. -/
theorem scaledMultivariateExp_denom_ne_zero {n : ℕ} {r : Fin n → ℕ} {x : Fin n → ℝ}
    {τ : (i : Fin n) → Fin (r i) → ℝ}
    (h_inj : Function.Injective (fun p : Sigma (fun i : Fin n ↦ Fin (r i)) ↦ τ p.1 p.2 * x p.1))
    (i : Fin n) (j : Fin (r i)) :
    (∏ k ∈ Finset.univ.erase i, ∏ ℓ : Fin (r k), (τ k ℓ * x k - τ i j * x i)) *
        (∏ ℓ ∈ Finset.univ.erase j, (τ i ℓ - τ i j)) ≠ 0 := by
  refine mul_ne_zero ?_ ?_
  · refine Finset.prod_ne_zero_iff.mpr fun k hk ↦ Finset.prod_ne_zero_iff.mpr fun ℓ _ ↦ ?_
    have hp_ne : (⟨k, ℓ⟩ : Sigma (fun m : Fin n ↦ Fin (r m))) ≠ ⟨i, j⟩ :=
      fun heq ↦ (Finset.mem_erase.mp hk).1 (congrArg Sigma.fst heq)
    exact sub_ne_zero.mpr (h_inj.ne hp_ne)
  · refine Finset.prod_ne_zero_iff.mpr fun ℓ hℓ ↦ sub_ne_zero.mpr fun hτ_eq ↦ ?_
    exact h_inj.ne (sigma_mk_same_ne (r := r) (Finset.mem_erase.mp hℓ).1) (by rw [hτ_eq])

/-- Flattening bridge for `scaledMultivariateExp`: along any equivalence
`e : Sigma (fun i : Fin n ↦ Fin (r i)) ≃ Fin (∑ i : Fin n, r i)`, if `p ↦ τ p.1 p.2 * x p.1` is
injective, then `scaledMultivariateExp r x τ i j` coincides with `multivariateExp` evaluated on the
flattened tuple `q ↦ τ (e.symm q).1 (e.symm q).2 * x (e.symm q).1` at `e ⟨i, j⟩`. This holds both
when `r i = 1` (even if `x i = 0`, where the within-block products are empty) and when `2 ≤ r i`
(where injectivity forces `x i ≠ 0` so `x i ^ (r i - 1)` cancels). -/
theorem scaledMultivariateExp_eq_multivariateExp {n : ℕ} {r : Fin n → ℕ} {x : Fin n → ℝ}
    {τ : (i : Fin n) → Fin (r i) → ℝ}
    (h_inj : Function.Injective (fun p : Sigma (fun i : Fin n ↦ Fin (r i)) ↦ τ p.1 p.2 * x p.1))
    (e : Sigma (fun i : Fin n ↦ Fin (r i)) ≃ Fin (∑ i : Fin n, r i))
    (i : Fin n) (j : Fin (r i)) :
    scaledMultivariateExp r x τ i j =
      multivariateExp (fun q ↦ τ (e.symm q).1 (e.symm q).2 * x (e.symm q).1) (e ⟨i, j⟩) := by
  let y : Fin (∑ i : Fin n, r i) → ℝ := fun q ↦ τ (e.symm q).1 (e.symm q).2 * x (e.symm q).1
  change scaledMultivariateExp r x τ i j = multivariateExp y (e ⟨i, j⟩)
  rw [multivariateExp_apply, scaledMultivariateExp_apply]
  have hnum_equiv :
      (∏ q ∈ Finset.univ.erase (e ⟨i, j⟩), y q) =
        ∏ p ∈ (Finset.univ : Finset (Sigma (fun k : Fin n ↦ Fin (r k)))).erase ⟨i, j⟩,
          (τ p.1 p.2 * x p.1) := by
    refine (Finset.prod_equiv e (fun p ↦ by simp [e.injective.eq_iff]) fun p _ ↦ ?_).symm
    dsimp only [y]; rw [e.symm_apply_apply]
  have hden_equiv :
      (∏ q ∈ Finset.univ.erase (e ⟨i, j⟩), (y q - y (e ⟨i, j⟩))) =
        ∏ p ∈ (Finset.univ : Finset (Sigma (fun k : Fin n ↦ Fin (r k)))).erase ⟨i, j⟩,
          (τ p.1 p.2 * x p.1 - τ i j * x i) := by
    refine (Finset.prod_equiv e (fun p ↦ by simp [e.injective.eq_iff]) fun p _ ↦ ?_).symm
    dsimp only [y]; rw [e.symm_apply_apply, e.symm_apply_apply]
  rw [hnum_equiv, hden_equiv, prod_univ_erase_sigma_mk i j, prod_univ_erase_sigma_mk i j]
  have hnum_cross :
      (∏ k ∈ Finset.univ.erase i, ∏ ℓ : Fin (r k), (τ k ℓ * x k)) =
        ∏ k ∈ Finset.univ.erase i, x k ^ r k * ∏ ℓ : Fin (r k), τ k ℓ :=
    Finset.prod_congr rfl fun k _ ↦ by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_comm]
  have hnum_within :
      (∏ ℓ ∈ Finset.univ.erase j, (τ i ℓ * x i)) =
        x i ^ #(Finset.univ.erase j) * ∏ ℓ ∈ Finset.univ.erase j, τ i ℓ := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, mul_comm]
  have hden_within :
      (∏ ℓ ∈ Finset.univ.erase j, (τ i ℓ * x i - τ i j * x i)) =
        x i ^ #(Finset.univ.erase j) * ∏ ℓ ∈ Finset.univ.erase j, (τ i ℓ - τ i j) := by
    simp_rw [show ∀ ℓ : Fin (r i), τ i ℓ * x i - τ i j * x i = x i * (τ i ℓ - τ i j) from
      fun _ ↦ by ring]
    rw [Finset.prod_mul_distrib, Finset.prod_const]
  have hpow_ne : x i ^ #((Finset.univ : Finset (Fin (r i))).erase j) ≠ 0 := by
    rcases Finset.eq_empty_or_nonempty ((Finset.univ : Finset (Fin (r i))).erase j) with
      hemp | ⟨ℓ, hℓ⟩
    · rw [hemp, Finset.card_empty, pow_zero]; exact one_ne_zero
    · refine pow_ne_zero _ fun hxi ↦ ?_
      exact h_inj.ne (sigma_mk_same_ne (r := r) (Finset.mem_erase.mp hℓ).1) (by simp [hxi])
  rw [hnum_cross, hnum_within, hden_within]
  set A := ∏ k ∈ Finset.univ.erase i, x k ^ r k * ∏ ℓ : Fin (r k), τ k ℓ
  set B := ∏ ℓ ∈ Finset.univ.erase j, τ i ℓ
  set C := ∏ k ∈ Finset.univ.erase i, ∏ ℓ : Fin (r k), (τ k ℓ * x k - τ i j * x i)
  set D := ∏ ℓ ∈ Finset.univ.erase j, (τ i ℓ - τ i j)
  set P := x i ^ #((Finset.univ : Finset (Fin (r i))).erase j)
  rw [show A * (P * B) = P * (A * B) by ring, show C * (P * D) = P * (C * D) by ring,
    mul_div_mul_left _ _ hpow_ne]

/-- For unit multiplicities `r = fun _ ↦ 1` and unit weights `τ = fun _ _ ↦ 1`,
`scaledMultivariateExp` reduces identically to `multivariateExp`. -/
theorem scaledMultivariateExp_const_one {n : ℕ} (x : Fin n → ℝ) (i : Fin n) (j : Fin 1) :
    scaledMultivariateExp (fun _ ↦ 1) x (fun _ _ ↦ 1) i j = multivariateExp x i := by
  have hempty : (Finset.univ : Finset (Fin 1)).erase j = ∅ := by
    ext ℓ; simp [Fin.eq_zero ℓ, Fin.eq_zero j]
  rw [scaledMultivariateExp_apply, multivariateExp_apply, hempty]; simp

/-- Canonical cardinality equivalence flattening `Sigma (fun i : Fin n ↦ Fin (r i))` onto
`Fin (∑ i : Fin n, r i)`. -/
private noncomputable def sigmaFinEquiv {n : ℕ} (r : Fin n → ℕ) :
    Sigma (fun i : Fin n ↦ Fin (r i)) ≃ Fin (∑ i : Fin n, r i) :=
  Fintype.equivFinOfCardEq (by simp)

/-- Reindexes a nested block product `∏ i : Fin n, ∏ j : Fin (r i), f i j` along an equivalence
`e : Sigma (fun i : Fin n ↦ Fin (r i)) ≃ Fin m`. -/
private theorem prod_sigma_equiv {n m : ℕ} {r : Fin n → ℕ}
    (e : Sigma (fun i : Fin n ↦ Fin (r i)) ≃ Fin m)
    (f : (i : Fin n) → Fin (r i) → ℝ) :
    (∏ i : Fin n, ∏ j : Fin (r i), f i j) =
      ∏ q : Fin m, f (e.symm q).1 (e.symm q).2 := by
  have hsigma : (∏ i : Fin n, ∏ j : Fin (r i), f i j) =
      ∏ p : Sigma (fun i : Fin n ↦ Fin (r i)), f p.1 p.2 := by
    rw [← Finset.univ_sigma_univ, Finset.prod_sigma]
  rw [hsigma]
  exact Fintype.prod_equiv e (fun p ↦ f p.1 p.2) (fun q ↦ f (e.symm q).1 (e.symm q).2)
    fun p ↦ by rw [e.symm_apply_apply]

/-- Identifies the flattened product of `τ_{ij} x_i` with `∏ i, x_i ^ r_i * ∏ j, τ_{ij}`. -/
private theorem prod_flattened_scaled_eq {n m : ℕ} {r : Fin n → ℕ} (x : Fin n → ℝ)
    (τ : (i : Fin n) → Fin (r i) → ℝ)
    (e : Sigma (fun i : Fin n ↦ Fin (r i)) ≃ Fin m) :
    (∏ q : Fin m, τ (e.symm q).1 (e.symm q).2 * x (e.symm q).1) =
      ∏ i : Fin n, x i ^ r i * ∏ j : Fin (r i), τ i j := by
  rw [← prod_sigma_equiv e (fun i j ↦ τ i j * x i)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_comm]

/-- Identifies the nested left-hand product of the $\tau_{ij}$-scaled inequality with the
corresponding flattened `multivariateExp` product. -/
private theorem prod_one_add_scaled_rpow_eq_flattened {n : ℕ} {r : Fin n → ℕ} {x : Fin n → ℝ}
    {τ : (i : Fin n) → Fin (r i) → ℝ}
    (h_inj : Function.Injective (fun p : Sigma (fun i : Fin n ↦ Fin (r i)) ↦ τ p.1 p.2 * x p.1))
    (e : Sigma (fun i : Fin n ↦ Fin (r i)) ≃ Fin (∑ i : Fin n, r i)) :
    (∏ i : Fin n, ∏ j : Fin (r i),
        (1 + τ i j * x i) ^ scaledMultivariateExp r x τ i j) =
      ∏ q : Fin (∑ i : Fin n, r i),
        (1 + τ (e.symm q).1 (e.symm q).2 * x (e.symm q).1) ^
          multivariateExp (fun q' ↦ τ (e.symm q').1 (e.symm q').2 * x (e.symm q').1) q := by
  rw [prod_sigma_equiv e (fun i j ↦ (1 + τ i j * x i) ^ scaledMultivariateExp r x τ i j)]
  refine Finset.prod_congr rfl fun q _ ↦ ?_
  rw [scaledMultivariateExp_eq_multivariateExp h_inj e (e.symm q).1 (e.symm q).2,
    Sigma.eta, Equiv.apply_symm_apply]

/-- Strict $\tau_{ij}$-scaled multivariate exponential inequality: if `0 < n`, `0 < r i` for every
`i`, the scaled values `τ i j * x i` are pairwise distinct across `Sigma (fun i ↦ Fin (r i))`, and
`0 < τ i j * x i` for all `i, j`, then the strict inequality holds. -/
theorem prod_one_add_scaled_rpow_lt_exp {n : ℕ} (hn : 0 < n) {r : Fin n → ℕ}
    (hr : ∀ i, 0 < r i) {x : Fin n → ℝ} {τ : (i : Fin n) → Fin (r i) → ℝ}
    (h_inj : Function.Injective (fun p : Sigma (fun i : Fin n ↦ Fin (r i)) ↦ τ p.1 p.2 * x p.1))
    (h_pos : ∀ i j, 0 < τ i j * x i) :
    (∏ i : Fin n, ∏ j : Fin (r i),
        (1 + τ i j * x i) ^ scaledMultivariateExp r x τ i j) <
      Real.exp ((1 / ((∑ i : Fin n, r i : ℕ) : ℝ)) *
        ∏ i : Fin n, x i ^ r i * ∏ j : Fin (r i), τ i j) := by
  let e := sigmaFinEquiv r
  rw [prod_one_add_scaled_rpow_eq_flattened h_inj e, ← prod_flattened_scaled_eq x τ e]
  exact prod_one_add_rpow_multivariateExp_lt_exp
    (Finset.sum_pos (fun i _ ↦ hr i) ⟨⟨0, hn⟩, Finset.mem_univ _⟩)
    (h_inj.comp e.symm.injective) fun q ↦ h_pos (e.symm q).1 (e.symm q).2

/-- If the scaled values `τ i j * x i` are pairwise distinct across `Sigma (fun i ↦ Fin (r i))` and
`τ i₀ j₀ * x i₀ = 0` for some `(i₀, j₀)`, then equality holds in the $\tau_{ij}$-scaled
multivariate exponential inequality. -/
theorem prod_one_add_scaled_rpow_eq_exp_of_eq_zero {n : ℕ} {r : Fin n → ℕ} {x : Fin n → ℝ}
    {τ : (i : Fin n) → Fin (r i) → ℝ}
    (h_inj : Function.Injective (fun p : Sigma (fun i : Fin n ↦ Fin (r i)) ↦ τ p.1 p.2 * x p.1))
    {i₀ : Fin n} {j₀ : Fin (r i₀)} (hz : τ i₀ j₀ * x i₀ = 0) :
    (∏ i : Fin n, ∏ j : Fin (r i),
        (1 + τ i j * x i) ^ scaledMultivariateExp r x τ i j) =
      Real.exp ((1 / ((∑ i : Fin n, r i : ℕ) : ℝ)) *
        ∏ i : Fin n, x i ^ r i * ∏ j : Fin (r i), τ i j) := by
  let e := sigmaFinEquiv r
  have hq₀ : τ (e.symm (e ⟨i₀, j₀⟩)).1 (e.symm (e ⟨i₀, j₀⟩)).2 *
      x (e.symm (e ⟨i₀, j₀⟩)).1 = 0 := by rw [e.symm_apply_apply]; exact hz
  rw [prod_one_add_scaled_rpow_eq_flattened h_inj e, ← prod_flattened_scaled_eq x τ e]
  exact prod_one_add_rpow_multivariateExp_eq_exp_of_eq_zero (h_inj.comp e.symm.injective) hq₀

/-- General $\tau_{ij}$-scaled multivariate exponential inequality: if `0 < n`, `0 < r i` for every
`i`, the scaled values `τ i j * x i` are pairwise distinct across `Sigma (fun i ↦ Fin (r i))`, and
`0 ≤ τ i j * x i` for all `i, j`, then
`∏ i, ∏ j, (1 + τ i j * x i) ^ a_{ij} ≤ exp ((1 / ∑ i, r i) * ∏ i, x i ^ r i * ∏ j, τ i j)`. -/
theorem prod_one_add_scaled_rpow_le_exp {n : ℕ} (hn : 0 < n) {r : Fin n → ℕ}
    (hr : ∀ i, 0 < r i) {x : Fin n → ℝ} {τ : (i : Fin n) → Fin (r i) → ℝ}
    (h_inj : Function.Injective (fun p : Sigma (fun i : Fin n ↦ Fin (r i)) ↦ τ p.1 p.2 * x p.1))
    (h_nonneg : ∀ i j, 0 ≤ τ i j * x i) :
    (∏ i : Fin n, ∏ j : Fin (r i),
        (1 + τ i j * x i) ^ scaledMultivariateExp r x τ i j) ≤
      Real.exp ((1 / ((∑ i : Fin n, r i : ℕ) : ℝ)) *
        ∏ i : Fin n, x i ^ r i * ∏ j : Fin (r i), τ i j) := by
  let e := sigmaFinEquiv r
  rw [prod_one_add_scaled_rpow_eq_flattened h_inj e, ← prod_flattened_scaled_eq x τ e]
  exact prod_one_add_rpow_multivariateExp_le_exp
    (Finset.sum_pos (fun i _ ↦ hr i) ⟨⟨0, hn⟩, Finset.mem_univ _⟩)
    (h_inj.comp e.symm.injective) fun q ↦ h_nonneg (e.symm q).1 (e.symm q).2

/-- Equality characterization for the $\tau_{ij}$-scaled multivariate exponential inequality: under
`0 < n`, `0 < r i` for all `i`, pairwise distinctness of `τ i j * x i`, and `0 ≤ τ i j * x i` for
all `i, j`, equality holds if and only if `τ i j * x i = 0` for some `i` and `j`. -/
theorem prod_one_add_scaled_rpow_eq_exp_iff {n : ℕ} (hn : 0 < n) {r : Fin n → ℕ}
    (hr : ∀ i, 0 < r i) {x : Fin n → ℝ} {τ : (i : Fin n) → Fin (r i) → ℝ}
    (h_inj : Function.Injective (fun p : Sigma (fun i : Fin n ↦ Fin (r i)) ↦ τ p.1 p.2 * x p.1))
    (h_nonneg : ∀ i j, 0 ≤ τ i j * x i) :
    (∏ i : Fin n, ∏ j : Fin (r i),
        (1 + τ i j * x i) ^ scaledMultivariateExp r x τ i j) =
      Real.exp ((1 / ((∑ i : Fin n, r i : ℕ) : ℝ)) *
        ∏ i : Fin n, x i ^ r i * ∏ j : Fin (r i), τ i j) ↔
      ∃ (i : Fin n) (j : Fin (r i)), τ i j * x i = 0 := by
  let e := sigmaFinEquiv r
  have hy_inj : Function.Injective
      (fun q : Fin (∑ i : Fin n, r i) ↦ τ (e.symm q).1 (e.symm q).2 * x (e.symm q).1) :=
    h_inj.comp e.symm.injective
  rw [prod_one_add_scaled_rpow_eq_flattened h_inj e, ← prod_flattened_scaled_eq x τ e,
    prod_one_add_rpow_multivariateExp_eq_exp_iff
      (Finset.sum_pos (fun i _ ↦ hr i) ⟨⟨0, hn⟩, Finset.mem_univ _⟩)
      hy_inj fun q ↦ h_nonneg (e.symm q).1 (e.symm q).2]
  exact ⟨fun ⟨q, hq⟩ ↦ ⟨(e.symm q).1, (e.symm q).2, hq⟩,
    fun ⟨i, j, hij⟩ ↦ ⟨e ⟨i, j⟩, by rw [e.symm_apply_apply]; exact hij⟩⟩

/-- Concrete two-block benchmark for `prod_one_add_scaled_rpow_lt_exp` with `r = ![2, 2]`,
`x = ![2, 3]`, and non-consecutive scaling weights `(1, 3)` and `(1, 5)` producing the distinct
positive values `2, 6, 3, 15`. -/
theorem prod_one_add_scaled_rpow_lt_exp_benchmark :
    let r : Fin 2 → ℕ := ![2, 2]
    let x : Fin 2 → ℝ := ![2, 3]
    let τ : (i : Fin 2) → Fin (r i) → ℝ :=
      fun i j ↦ if (i : ℕ) = 0 then (if (j : ℕ) = 0 then 1 else 3)
        else (if (j : ℕ) = 0 then 1 else 5)
    (∏ i : Fin 2, ∏ j : Fin (r i),
        (1 + τ i j * x i) ^ scaledMultivariateExp r x τ i j) <
      Real.exp ((1 / ((∑ i : Fin 2, r i : ℕ) : ℝ)) *
        ∏ i : Fin 2, x i ^ r i * ∏ j : Fin (r i), τ i j) := by
  intro r x τ
  refine prod_one_add_scaled_rpow_lt_exp (by decide) (fun i ↦ by fin_cases i <;> decide) ?_ ?_
  · rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
    fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
      simp [r, x, τ] at h ⊢ <;> norm_num at h
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [r, x, τ]

/-! ### Part 2: Linear Multiplicity Specialization $\tau_{ij} = j + 1$ -/

/-- The product of `((ℓ : ℕ) + 1 : ℝ)` over `ℓ : Fin m` equals `(m.factorial : ℝ)`. -/
private theorem prod_fin_val_add_one_eq_factorial (m : ℕ) :
    (∏ ℓ : Fin m, ((ℓ : ℕ) + 1 : ℝ)) = (m.factorial : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.prod_univ_castSucc, Nat.factorial_succ]
    simp only [Fin.val_castSucc, Fin.val_last, ih]
    push_cast
    ring

/-- Linear-multiplicity exponent `a_{ij}` corresponding to the specialization `τ_{ij} = j` in
1-based indexing (`((j : ℕ) + 1 : ℝ)` for `j : Fin (r i)`):
`((∏_{ℓ ≠ j} (ℓ + 1)) * ∏_{k ≠ i} r_k! x_k^{r_k}) / ((∏_{ℓ ≠ j} ((ℓ + 1) - (j + 1))) *
∏_{k ≠ i} ∏_ℓ ((ℓ + 1) x_k - (j + 1) x_i))`. -/
noncomputable def repeatedMultivariateExp {n : ℕ} (r : Fin n → ℕ) (x : Fin n → ℝ)
    (i : Fin n) (j : Fin (r i)) : ℝ :=
  ((∏ ℓ ∈ Finset.univ.erase j, ((ℓ : ℕ) + 1 : ℝ)) *
      ∏ k ∈ Finset.univ.erase i, ((r k).factorial : ℝ) * x k ^ r k) /
    ((∏ ℓ ∈ Finset.univ.erase j, (((ℓ : ℕ) + 1 : ℝ) - ((j : ℕ) + 1 : ℝ))) *
      ∏ k ∈ Finset.univ.erase i,
        ∏ ℓ : Fin (r k), (((ℓ : ℕ) + 1 : ℝ) * x k - ((j : ℕ) + 1 : ℝ) * x i))

/-- Unapplied definitional unfolding for `repeatedMultivariateExp`. -/
theorem repeatedMultivariateExp_def {n : ℕ} :
    repeatedMultivariateExp (n := n) =
      fun (r : Fin n → ℕ) (x : Fin n → ℝ) (i : Fin n) (j : Fin (r i)) ↦
        ((∏ ℓ ∈ Finset.univ.erase j, ((ℓ : ℕ) + 1 : ℝ)) *
            ∏ k ∈ Finset.univ.erase i, ((r k).factorial : ℝ) * x k ^ r k) /
          ((∏ ℓ ∈ Finset.univ.erase j, (((ℓ : ℕ) + 1 : ℝ) - ((j : ℕ) + 1 : ℝ))) *
            ∏ k ∈ Finset.univ.erase i,
              ∏ ℓ : Fin (r k), (((ℓ : ℕ) + 1 : ℝ) * x k - ((j : ℕ) + 1 : ℝ) * x i)) := rfl

/-- Pointwise evaluation formula for `repeatedMultivariateExp`. -/
@[simp, grind =] theorem repeatedMultivariateExp_apply {n : ℕ} (r : Fin n → ℕ) (x : Fin n → ℝ)
    (i : Fin n) (j : Fin (r i)) :
    repeatedMultivariateExp r x i j =
      ((∏ ℓ ∈ Finset.univ.erase j, ((ℓ : ℕ) + 1 : ℝ)) *
          ∏ k ∈ Finset.univ.erase i, ((r k).factorial : ℝ) * x k ^ r k) /
        ((∏ ℓ ∈ Finset.univ.erase j, (((ℓ : ℕ) + 1 : ℝ) - ((j : ℕ) + 1 : ℝ))) *
          ∏ k ∈ Finset.univ.erase i,
            ∏ ℓ : Fin (r k), (((ℓ : ℕ) + 1 : ℝ) * x k - ((j : ℕ) + 1 : ℝ) * x i)) := rfl

/-- Exact algebraic identification between `repeatedMultivariateExp` and `scaledMultivariateExp`
at the linear multiplicity weights `fun _ ℓ ↦ ((ℓ : ℕ) + 1 : ℝ)`. -/
theorem repeatedMultivariateExp_eq_scaledMultivariateExp {n : ℕ} (r : Fin n → ℕ) (x : Fin n → ℝ)
    (i : Fin n) (j : Fin (r i)) :
    repeatedMultivariateExp r x i j =
      scaledMultivariateExp r x (fun _ ℓ ↦ ((ℓ : ℕ) + 1 : ℝ)) i j := by
  rw [repeatedMultivariateExp_apply, scaledMultivariateExp_apply]
  have hcross :
      (∏ k ∈ Finset.univ.erase i, ((r k).factorial : ℝ) * x k ^ r k) =
        ∏ k ∈ Finset.univ.erase i, x k ^ r k * ∏ ℓ : Fin (r k), ((ℓ : ℕ) + 1 : ℝ) :=
    Finset.prod_congr rfl fun k _ ↦ by rw [prod_fin_val_add_one_eq_factorial, mul_comm]
  rw [hcross]
  congr 1 <;> exact mul_comm _ _

/-- For unit multiplicities `r = fun _ ↦ 1`, `repeatedMultivariateExp` reduces to
`multivariateExp`. -/
theorem repeatedMultivariateExp_const_one {n : ℕ} (x : Fin n → ℝ) (i : Fin n) (j : Fin 1) :
    repeatedMultivariateExp (fun _ ↦ 1) x i j = multivariateExp x i := by
  rw [repeatedMultivariateExp_eq_scaledMultivariateExp]
  have hτ : (fun (_ : Fin n) (ℓ : Fin 1) ↦ ((ℓ : ℕ) + 1 : ℝ)) = fun _ _ ↦ 1 := by
    ext _ ℓ; simp [Fin.eq_zero ℓ]
  rw [hτ, scaledMultivariateExp_const_one]

/-! ### Collision Counterexample on $n = 2$, $r = (2, 1)$, $x = (1, 2)$ -/

private theorem erase_fin_two_zero : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
private theorem erase_fin_two_one : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
private theorem erase_fin_one_zero : (Finset.univ : Finset (Fin 1)).erase 0 = ∅ := by decide

/-- On `n = 2`, `r = ![2, 1]`, `x = ![1, 2]`, the numerator of
`repeatedMultivariateExp ![2, 1] ![1, 2] 0 ⟨1, by decide⟩` equals `2`. -/
theorem repeated_collision_num_eq_two :
    let r : Fin 2 → ℕ := ![2, 1]; let x : Fin 2 → ℝ := ![1, 2]
    let j₁ : Fin (r 0) := ⟨1, by decide⟩
    (∏ ℓ ∈ Finset.univ.erase j₁, ((ℓ : ℕ) + 1 : ℝ)) *
        (∏ k ∈ Finset.univ.erase (0 : Fin 2), ((r k).factorial : ℝ) * x k ^ r k) = 2 := by
  change (∏ ℓ ∈ (Finset.univ : Finset (Fin 2)).erase 1, ((ℓ : ℕ) + 1 : ℝ)) *
      (∏ k ∈ (Finset.univ : Finset (Fin 2)).erase 0, (((![2, 1] : Fin 2 → ℕ) k).factorial : ℝ) *
        (![1, 2] : Fin 2 → ℝ) k ^ (![2, 1] : Fin 2 → ℕ) k) = 2
  rw [erase_fin_two_one, erase_fin_two_zero]; norm_num [Nat.factorial]

/-- On `n = 2`, `r = ![2, 1]`, `x = ![1, 2]`, the denominator of
`repeatedMultivariateExp ![2, 1] ![1, 2] 0 ⟨1, by decide⟩` vanishes because `1 * x 1 = 2 * x 0`. -/
theorem repeated_collision_denom_eq_zero :
    let r : Fin 2 → ℕ := ![2, 1]; let x : Fin 2 → ℝ := ![1, 2]
    let j₁ : Fin (r 0) := ⟨1, by decide⟩
    (∏ ℓ ∈ Finset.univ.erase j₁, (((ℓ : ℕ) + 1 : ℝ) - ((j₁ : ℕ) + 1 : ℝ))) *
        (∏ k ∈ Finset.univ.erase (0 : Fin 2),
          ∏ ℓ : Fin (r k), (((ℓ : ℕ) + 1 : ℝ) * x k - ((j₁ : ℕ) + 1 : ℝ) * x 0)) = 0 := by
  change (∏ ℓ ∈ (Finset.univ : Finset (Fin 2)).erase 1,
        (((ℓ : ℕ) + 1 : ℝ) - (((1 : Fin 2) : ℕ) + 1 : ℝ))) *
      (∏ k ∈ (Finset.univ : Finset (Fin 2)).erase 0, ∏ ℓ : Fin ((![2, 1] : Fin 2 → ℕ) k),
        (((ℓ : ℕ) + 1 : ℝ) * (![1, 2] : Fin 2 → ℝ) k -
          (((1 : Fin 2) : ℕ) + 1 : ℝ) * (![1, 2] : Fin 2 → ℝ) 0)) = 0
  rw [erase_fin_two_one, erase_fin_two_zero, Finset.prod_singleton, Finset.prod_singleton]
  change ((((0 : Fin 2) : ℕ) + 1 : ℝ) - (((1 : Fin 2) : ℕ) + 1 : ℝ)) *
      (∏ ℓ : Fin 1, (((ℓ : ℕ) + 1 : ℝ) * (![1, 2] : Fin 2 → ℝ) 1 -
        (((1 : Fin 2) : ℕ) + 1 : ℝ) * (![1, 2] : Fin 2 → ℝ) 0)) = 0
  rw [Fin.prod_univ_one]; norm_num

/-- On `n = 2`, `r = ![2, 1]`, `x = ![1, 2]`, under totalized division `/ 0 = 0`, the linear
multiplicity inequality reverses strictly: `exp (4 / 3) < 16`. -/
theorem repeated_collision_exp_lt_prod :
    Real.exp ((1 / ((∑ i : Fin 2, (![2, 1] : Fin 2 → ℕ) i : ℕ) : ℝ)) *
        ∏ i : Fin 2, (((![2, 1] : Fin 2 → ℕ) i).factorial : ℝ) *
          (![1, 2] : Fin 2 → ℝ) i ^ (![2, 1] : Fin 2 → ℕ) i) <
      ∏ i : Fin 2, ∏ j : Fin ((![2, 1] : Fin 2 → ℕ) i),
        (1 + ((j : ℕ) + 1 : ℝ) * (![1, 2] : Fin 2 → ℝ) i) ^
          repeatedMultivariateExp ![2, 1] ![1, 2] i j := by
  have hexp_arg : (1 / ((∑ i : Fin 2, (![2, 1] : Fin 2 → ℕ) i : ℕ) : ℝ)) *
      (∏ i : Fin 2, (((![2, 1] : Fin 2 → ℕ) i).factorial : ℝ) *
        (![1, 2] : Fin 2 → ℝ) i ^ (![2, 1] : Fin 2 → ℕ) i) = 4 / 3 := by
    rw [Fin.sum_univ_two, Fin.prod_univ_two]; norm_num [Nat.factorial]
  have ha00 : repeatedMultivariateExp ![2, 1] ![1, 2] 0 ⟨0, by decide⟩ = 4 := by
    rw [repeatedMultivariateExp_apply]
    change ((∏ ℓ ∈ (Finset.univ : Finset (Fin 2)).erase 0, ((ℓ : ℕ) + 1 : ℝ)) *
        ∏ k ∈ (Finset.univ : Finset (Fin 2)).erase 0, (((![2, 1] : Fin 2 → ℕ) k).factorial : ℝ) *
          (![1, 2] : Fin 2 → ℝ) k ^ (![2, 1] : Fin 2 → ℕ) k) /
      ((∏ ℓ ∈ (Finset.univ : Finset (Fin 2)).erase 0,
          (((ℓ : ℕ) + 1 : ℝ) - (((0 : Fin 2) : ℕ) + 1 : ℝ))) *
        ∏ k ∈ (Finset.univ : Finset (Fin 2)).erase 0, ∏ ℓ : Fin ((![2, 1] : Fin 2 → ℕ) k),
          (((ℓ : ℕ) + 1 : ℝ) * (![1, 2] : Fin 2 → ℝ) k -
            (((0 : Fin 2) : ℕ) + 1 : ℝ) * (![1, 2] : Fin 2 → ℝ) 0)) = 4
    simp only [erase_fin_two_zero, Finset.prod_singleton]
    change ((((1 : Fin 2) : ℕ) + 1 : ℝ) * ((((![2, 1] : Fin 2 → ℕ) 1).factorial : ℝ) *
          (![1, 2] : Fin 2 → ℝ) 1 ^ (![2, 1] : Fin 2 → ℕ) 1)) /
      (((((1 : Fin 2) : ℕ) + 1 : ℝ) - (((0 : Fin 2) : ℕ) + 1 : ℝ)) *
        ∏ ℓ : Fin 1, (((ℓ : ℕ) + 1 : ℝ) * 2 - (((0 : Fin 2) : ℕ) + 1 : ℝ) * 1)) = 4
    rw [Fin.prod_univ_one]; norm_num [Nat.factorial]
  have ha01 : repeatedMultivariateExp ![2, 1] ![1, 2] 0 ⟨1, by decide⟩ = 0 := by
    rw [repeatedMultivariateExp_apply]
    change ((∏ ℓ ∈ (Finset.univ : Finset (Fin 2)).erase 1, ((ℓ : ℕ) + 1 : ℝ)) *
        ∏ k ∈ (Finset.univ : Finset (Fin 2)).erase 0, (((![2, 1] : Fin 2 → ℕ) k).factorial : ℝ) *
          (![1, 2] : Fin 2 → ℝ) k ^ (![2, 1] : Fin 2 → ℕ) k) /
      ((∏ ℓ ∈ (Finset.univ : Finset (Fin 2)).erase 1,
          (((ℓ : ℕ) + 1 : ℝ) - (((1 : Fin 2) : ℕ) + 1 : ℝ))) *
        ∏ k ∈ (Finset.univ : Finset (Fin 2)).erase 0, ∏ ℓ : Fin ((![2, 1] : Fin 2 → ℕ) k),
          (((ℓ : ℕ) + 1 : ℝ) * (![1, 2] : Fin 2 → ℝ) k -
            (((1 : Fin 2) : ℕ) + 1 : ℝ) * (![1, 2] : Fin 2 → ℝ) 0)) = 0
    simp only [erase_fin_two_one, erase_fin_two_zero, Finset.prod_singleton]
    change _ / (_ * ∏ ℓ : Fin 1, (((ℓ : ℕ) + 1 : ℝ) * 2 - (((1 : Fin 2) : ℕ) + 1 : ℝ) * 1)) = 0
    rw [Fin.prod_univ_one]; norm_num
  have ha10 : repeatedMultivariateExp ![2, 1] ![1, 2] 1 ⟨0, by decide⟩ = 0 := by
    rw [repeatedMultivariateExp_apply]
    change ((∏ ℓ ∈ (Finset.univ : Finset (Fin 1)).erase 0, ((ℓ : ℕ) + 1 : ℝ)) *
        ∏ k ∈ (Finset.univ : Finset (Fin 2)).erase 1, (((![2, 1] : Fin 2 → ℕ) k).factorial : ℝ) *
          (![1, 2] : Fin 2 → ℝ) k ^ (![2, 1] : Fin 2 → ℕ) k) /
      ((∏ ℓ ∈ (Finset.univ : Finset (Fin 1)).erase 0,
          (((ℓ : ℕ) + 1 : ℝ) - (((0 : Fin 1) : ℕ) + 1 : ℝ))) *
        ∏ k ∈ (Finset.univ : Finset (Fin 2)).erase 1, ∏ ℓ : Fin ((![2, 1] : Fin 2 → ℕ) k),
          (((ℓ : ℕ) + 1 : ℝ) * (![1, 2] : Fin 2 → ℝ) k -
            (((0 : Fin 1) : ℕ) + 1 : ℝ) * (![1, 2] : Fin 2 → ℝ) 1)) = 0
    simp only [erase_fin_one_zero, erase_fin_two_one, Finset.prod_empty, Finset.prod_singleton,
      one_mul]
    change ((((![2, 1] : Fin 2 → ℕ) 0).factorial : ℝ) *
        (![1, 2] : Fin 2 → ℝ) 0 ^ (![2, 1] : Fin 2 → ℕ) 0) /
      ∏ ℓ : Fin 2, (((ℓ : ℕ) + 1 : ℝ) * 1 - (((0 : Fin 1) : ℕ) + 1 : ℝ) * 2) = 0
    rw [Fin.prod_univ_two]; norm_num [Nat.factorial]
  have hrhs : (∏ i : Fin 2, ∏ j : Fin ((![2, 1] : Fin 2 → ℕ) i),
      (1 + ((j : ℕ) + 1 : ℝ) * (![1, 2] : Fin 2 → ℝ) i) ^
        repeatedMultivariateExp ![2, 1] ![1, 2] i j) = 16 := by
    rw [Fin.prod_univ_two]
    change (∏ j : Fin 2,
          (1 + ((j : ℕ) + 1 : ℝ) * 1) ^ repeatedMultivariateExp ![2, 1] ![1, 2] 0 j) *
        (∏ j : Fin 1,
          (1 + ((j : ℕ) + 1 : ℝ) * 2) ^ repeatedMultivariateExp ![2, 1] ![1, 2] 1 j) = 16
    rw [Fin.prod_univ_two, Fin.prod_univ_one]
    change ((1 + (((0 : Fin 2) : ℕ) + 1 : ℝ) * 1) ^
          repeatedMultivariateExp ![2, 1] ![1, 2] 0 ⟨0, by decide⟩ *
        (1 + (((1 : Fin 2) : ℕ) + 1 : ℝ) * 1) ^
          repeatedMultivariateExp ![2, 1] ![1, 2] 0 ⟨1, by decide⟩) *
      (1 + (((0 : Fin 1) : ℕ) + 1 : ℝ) * 2) ^
        repeatedMultivariateExp ![2, 1] ![1, 2] 1 ⟨0, by decide⟩ = 16
    rw [ha00, ha01, ha10]; norm_num
  rw [hexp_arg, hrhs]
  have hexp1 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
  have hexp4 : Real.exp 4 < 81 := by
    rw [show (4 : ℝ) = (4 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
    exact (pow_lt_pow_left₀ hexp1 (Real.exp_pos 1).le (by decide)).trans_eq (by norm_num)
  have hpow3 : (Real.exp (4 / 3 : ℝ)) ^ 3 < (16 : ℝ) ^ 3 := by
    rw [← Real.exp_nat_mul, show (3 : ℕ) * (4 / 3 : ℝ) = 4 by norm_num]
    exact hexp4.trans (by norm_num)
  by_contra hle; push Not at hle
  linarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 16) hle 3]

/-- Complete collision counterexample for the unguarded linear multiplicity specialization on
`n = 2`, `r = ![2, 1]`, `x = ![1, 2]`: all stated positivity and pairwise-distinctness assumptions
on `n`, `r`, and `x` hold, yet at `i = 0`, `j = ⟨1, by decide⟩` the numerator of
`repeatedMultivariateExp` equals `2 ≠ 0` while its denominator vanishes due to `1 * x 1 = 2 * x 0`,
and under totalized division the target inequality reverses strictly (`exp (4 / 3) < 16`). -/
theorem counterexample_repeated_collision :
    0 < (2 : ℕ) ∧ (∀ i : Fin 2, 0 < (![2, 1] : Fin 2 → ℕ) i) ∧
      Function.Injective (![1, 2] : Fin 2 → ℝ) ∧ (∀ i : Fin 2, 0 < (![1, 2] : Fin 2 → ℝ) i) ∧
      ((∏ ℓ ∈ Finset.univ.erase (⟨1, by decide⟩ : Fin ((![2, 1] : Fin 2 → ℕ) 0)),
          ((ℓ : ℕ) + 1 : ℝ)) *
        ∏ k ∈ Finset.univ.erase (0 : Fin 2), (((![2, 1] : Fin 2 → ℕ) k).factorial : ℝ) *
          (![1, 2] : Fin 2 → ℝ) k ^ (![2, 1] : Fin 2 → ℕ) k = 2) ∧
      ((∏ ℓ ∈ Finset.univ.erase (⟨1, by decide⟩ : Fin ((![2, 1] : Fin 2 → ℕ) 0)),
          (((ℓ : ℕ) + 1 : ℝ) -
            ((((⟨1, by decide⟩ : Fin ((![2, 1] : Fin 2 → ℕ) 0)) : ℕ) + 1 : ℝ)))) *
        ∏ k ∈ Finset.univ.erase (0 : Fin 2), ∏ ℓ : Fin ((![2, 1] : Fin 2 → ℕ) k),
          (((ℓ : ℕ) + 1 : ℝ) * (![1, 2] : Fin 2 → ℝ) k -
            ((((⟨1, by decide⟩ : Fin ((![2, 1] : Fin 2 → ℕ) 0)) : ℕ) + 1 : ℝ)) *
              (![1, 2] : Fin 2 → ℝ) 0) = 0) ∧
      Real.exp ((1 / ((∑ i : Fin 2, (![2, 1] : Fin 2 → ℕ) i : ℕ) : ℝ)) *
          ∏ i : Fin 2, (((![2, 1] : Fin 2 → ℕ) i).factorial : ℝ) *
            (![1, 2] : Fin 2 → ℝ) i ^ (![2, 1] : Fin 2 → ℕ) i) <
        ∏ i : Fin 2, ∏ j : Fin ((![2, 1] : Fin 2 → ℕ) i),
          (1 + ((j : ℕ) + 1 : ℝ) * (![1, 2] : Fin 2 → ℝ) i) ^
            repeatedMultivariateExp ![2, 1] ![1, 2] i j := by
  refine ⟨by decide, fun i ↦ by fin_cases i <;> decide, ?_, fun i ↦ by fin_cases i <;> norm_num,
    repeated_collision_num_eq_two, repeated_collision_denom_eq_zero, repeated_collision_exp_lt_prod⟩
  intro i k hik; fin_cases i <;> fin_cases k <;> simp at hik ⊢

/-! ### Sharp Repaired Linear Multiplicity Inequality and Equality Characterization -/

/-- Under cross-block non-collision `((ℓ : ℕ) + 1 : ℝ) * x k ≠ ((j : ℕ) + 1 : ℝ) * x i` (`i ≠ k`),
the denominator of `repeatedMultivariateExp r x i j` is nonzero at every `(i, j)` (including when
some `x i₀ = 0` has multiplicity `2 ≤ r i₀`). -/
theorem repeatedMultivariateExp_denom_ne_zero {n : ℕ} {r : Fin n → ℕ} {x : Fin n → ℝ}
    (h_distinct : ∀ {i k : Fin n}, i ≠ k → ∀ (j : Fin (r i)) (ℓ : Fin (r k)),
      ((ℓ : ℕ) + 1 : ℝ) * x k ≠ ((j : ℕ) + 1 : ℝ) * x i)
    (i : Fin n) (j : Fin (r i)) :
    (∏ ℓ ∈ Finset.univ.erase j, (((ℓ : ℕ) + 1 : ℝ) - ((j : ℕ) + 1 : ℝ))) *
        (∏ k ∈ Finset.univ.erase i,
          ∏ ℓ : Fin (r k), (((ℓ : ℕ) + 1 : ℝ) * x k - ((j : ℕ) + 1 : ℝ) * x i)) ≠ 0 := by
  refine mul_ne_zero ?_ ?_
  · refine Finset.prod_ne_zero_iff.mpr fun ℓ hℓ ↦ sub_ne_zero.mpr fun heq ↦ ?_
    exact (Finset.mem_erase.mp hℓ).1 (Fin.ext (Nat.cast_inj.mp (add_right_cancel heq)))
  · refine Finset.prod_ne_zero_iff.mpr fun k hk ↦ Finset.prod_ne_zero_iff.mpr fun ℓ _ ↦ ?_
    exact sub_ne_zero.mpr (h_distinct (Finset.mem_erase.mp hk).1.symm j ℓ)

/-- Cross-block non-collision is necessary and sufficient for every denominator of
`repeatedMultivariateExp r x i j` to be nonzero. -/
theorem forall_repeatedMultivariateExp_denom_ne_zero_iff {n : ℕ} {r : Fin n → ℕ} {x : Fin n → ℝ} :
    (∀ (i : Fin n) (j : Fin (r i)),
        (∏ ℓ ∈ Finset.univ.erase j, (((ℓ : ℕ) + 1 : ℝ) - ((j : ℕ) + 1 : ℝ))) *
          (∏ k ∈ Finset.univ.erase i,
            ∏ ℓ : Fin (r k), (((ℓ : ℕ) + 1 : ℝ) * x k - ((j : ℕ) + 1 : ℝ) * x i)) ≠ 0) ↔
      ∀ {i k : Fin n}, i ≠ k → ∀ (j : Fin (r i)) (ℓ : Fin (r k)),
        ((ℓ : ℕ) + 1 : ℝ) * x k ≠ ((j : ℕ) + 1 : ℝ) * x i := by
  refine ⟨fun hden i k hik j ℓ hcol ↦ ?_, fun h_distinct i j ↦
    repeatedMultivariateExp_denom_ne_zero h_distinct i j⟩
  have hblock_ne := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul (hden i j)) k
    (Finset.mem_erase.mpr ⟨hik.symm, Finset.mem_univ k⟩)
  exact Finset.prod_ne_zero_iff.mp hblock_ne ℓ (Finset.mem_univ ℓ) (sub_eq_zero.mpr hcol)

/-- When `0 < r i` for all `i`, cross-block non-collision entails `Function.Injective x`. -/
theorem injective_of_repeated_distinct {n : ℕ} {r : Fin n → ℕ} (hr : ∀ i, 0 < r i) {x : Fin n → ℝ}
    (h_distinct : ∀ {i k : Fin n}, i ≠ k → ∀ (j : Fin (r i)) (ℓ : Fin (r k)),
      ((ℓ : ℕ) + 1 : ℝ) * x k ≠ ((j : ℕ) + 1 : ℝ) * x i) : Function.Injective x := by
  intro i k hx_eq; by_contra hne
  exact h_distinct hne ⟨0, hr i⟩ ⟨0, hr k⟩ (by simp [hx_eq])

/-- For `r = fun _ ↦ 1`, cross-block non-collision is equivalent to `Function.Injective x`. -/
theorem repeated_distinct_const_one_iff_injective {n : ℕ} {x : Fin n → ℝ} :
    (∀ {i k : Fin n}, i ≠ k → ∀ (j : Fin 1) (ℓ : Fin 1),
        ((ℓ : ℕ) + 1 : ℝ) * x k ≠ ((j : ℕ) + 1 : ℝ) * x i) ↔ Function.Injective x := by
  refine ⟨injective_of_repeated_distinct (fun _ ↦ Nat.zero_lt_one), fun hx i k hik j ℓ ↦ ?_⟩
  simp [Fin.eq_zero j, Fin.eq_zero ℓ, hx.ne hik.symm]

/-- When `0 < r i` for all `i`, cross-block non-collision is equivalent to `Function.Injective x`
together with cross-block non-collision at pairs where `(j : ℕ) ≠ 0` or `(ℓ : ℕ) ≠ 0`. -/
theorem repeated_distinct_iff_injective_and_cross {n : ℕ} {r : Fin n → ℕ} (hr : ∀ i, 0 < r i)
    {x : Fin n → ℝ} :
    (∀ {i k : Fin n}, i ≠ k → ∀ (j : Fin (r i)) (ℓ : Fin (r k)),
        ((ℓ : ℕ) + 1 : ℝ) * x k ≠ ((j : ℕ) + 1 : ℝ) * x i) ↔
      Function.Injective x ∧ ∀ {i k : Fin n}, i ≠ k → ∀ (j : Fin (r i)) (ℓ : Fin (r k)),
        ((j : ℕ) ≠ 0 ∨ (ℓ : ℕ) ≠ 0) → ((ℓ : ℕ) + 1 : ℝ) * x k ≠ ((j : ℕ) + 1 : ℝ) * x i := by
  refine ⟨fun h ↦ ⟨injective_of_repeated_distinct hr h, fun hik j ℓ _ ↦ h hik j ℓ⟩, ?_⟩
  rintro ⟨hx_inj, h_cross⟩ i k hik j ℓ
  by_cases hjℓ : (j : ℕ) = 0 ∧ (ℓ : ℕ) = 0
  · obtain ⟨hj, hℓ⟩ := hjℓ; simp [hj, hℓ, hx_inj.ne hik.symm]
  · rw [not_and_or] at hjℓ; exact h_cross hik j ℓ hjℓ

/-- If `0 < r i₀` and `x i₀ = 0`, then `repeatedMultivariateExp r x i j = 0` for `i ≠ i₀`. -/
theorem repeatedMultivariateExp_of_eq_zero_ne {n : ℕ} {r : Fin n → ℕ} {x : Fin n → ℝ}
    {i₀ i : Fin n} (hr₀ : 0 < r i₀) (hi₀ : x i₀ = 0) (hne : i ≠ i₀) (j : Fin (r i)) :
    repeatedMultivariateExp r x i j = 0 := by
  rw [repeatedMultivariateExp_apply]
  have hprod_zero : (∏ k ∈ Finset.univ.erase i, ((r k).factorial : ℝ) * x k ^ r k) = 0 :=
    Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i₀⟩)
      (by rw [hi₀, zero_pow hr₀.ne', mul_zero])
  rw [hprod_zero, mul_zero, zero_div]

/-- If `x : Fin n → ℝ` is injective and `x i₀ = 0`, then at `i₀` all cross-block factors
`((r k).factorial : ℝ) * x k ^ r k` cancel, leaving the within-block Lagrange weight. -/
theorem repeatedMultivariateExp_of_eq_zero_self {n : ℕ} {r : Fin n → ℕ} {x : Fin n → ℝ}
    (hx_inj : Function.Injective x) {i₀ : Fin n} (hi₀ : x i₀ = 0) (j : Fin (r i₀)) :
    repeatedMultivariateExp r x i₀ j =
      (∏ ℓ ∈ Finset.univ.erase j, ((ℓ : ℕ) + 1 : ℝ)) /
        ∏ ℓ ∈ Finset.univ.erase j, (((ℓ : ℕ) + 1 : ℝ) - ((j : ℕ) + 1 : ℝ)) := by
  rw [repeatedMultivariateExp_apply, hi₀]
  have hcross_eq : (∏ k ∈ Finset.univ.erase i₀,
        ∏ ℓ : Fin (r k), (((ℓ : ℕ) + 1 : ℝ) * x k - ((j : ℕ) + 1 : ℝ) * 0)) =
      ∏ k ∈ Finset.univ.erase i₀, ((r k).factorial : ℝ) * x k ^ r k :=
    Finset.prod_congr rfl fun k _ ↦ by
      simp only [mul_zero, sub_zero]
      rw [Finset.prod_mul_distrib, prod_fin_val_add_one_eq_factorial, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin]
  have hcross_ne : (∏ k ∈ Finset.univ.erase i₀, ((r k).factorial : ℝ) * x k ^ r k) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k hk ↦ mul_ne_zero
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (r k)))
      (pow_ne_zero (r k) fun hxk ↦ (Finset.mem_erase.mp hk).1 (hx_inj (hxk.trans hi₀.symm)))
  rw [hcross_eq, mul_div_mul_right _ _ hcross_ne]

/-- Strict linear-multiplicity multivariate exponential inequality: for `0 < n`, `0 < r i`,
`0 < x i`, and cross-block non-collision `((ℓ : ℕ) + 1 : ℝ) * x k ≠ ((j : ℕ) + 1 : ℝ) * x i`
(`i ≠ k`), `∏ i, ∏ j, (1 + (j + 1) * x i) ^ a_{ij} < exp ((1 / ∑ i, r i) * ∏ i, r_i! * x_i ^ r_i)`.
-/
theorem prod_one_add_repeated_rpow_lt_exp {n : ℕ} (hn : 0 < n) {r : Fin n → ℕ}
    (hr : ∀ i, 0 < r i) {x : Fin n → ℝ} (hx_pos : ∀ i, 0 < x i)
    (h_distinct : ∀ {i k : Fin n}, i ≠ k → ∀ (j : Fin (r i)) (ℓ : Fin (r k)),
      ((ℓ : ℕ) + 1 : ℝ) * x k ≠ ((j : ℕ) + 1 : ℝ) * x i) :
    (∏ i : Fin n, ∏ j : Fin (r i),
        (1 + ((j : ℕ) + 1 : ℝ) * x i) ^ repeatedMultivariateExp r x i j) <
      Real.exp ((1 / ((∑ i : Fin n, r i : ℕ) : ℝ)) *
        ∏ i : Fin n, ((r i).factorial : ℝ) * x i ^ r i) := by
  have h_sigma_inj : Function.Injective
      (fun p : Sigma (fun i : Fin n ↦ Fin (r i)) ↦ ((p.2 : ℕ) + 1 : ℝ) * x p.1) := by
    rintro ⟨i, j⟩ ⟨k, ℓ⟩ hmul
    by_cases hik : i = k
    · subst hik
      have h_eq : ((j : ℕ) + 1 : ℝ) = ((ℓ : ℕ) + 1 : ℝ) := mul_right_cancel₀ (hx_pos i).ne' hmul
      exact Sigma.mk.inj_iff.mpr
        ⟨rfl, heq_of_eq (Fin.ext (Nat.cast_inj.mp (add_right_cancel h_eq)))⟩
    · exact absurd hmul.symm (h_distinct hik j ℓ)
  have hlt := prod_one_add_scaled_rpow_lt_exp (τ := fun _ ℓ ↦ ((ℓ : ℕ) + 1 : ℝ)) hn hr
    h_sigma_inj (fun i j ↦ mul_pos (by positivity) (hx_pos i))
  simp_rw [← repeatedMultivariateExp_eq_scaledMultivariateExp] at hlt
  have hrhs : (∏ i : Fin n, x i ^ r i * ∏ j : Fin (r i), ((j : ℕ) + 1 : ℝ)) =
      ∏ i : Fin n, ((r i).factorial : ℝ) * x i ^ r i :=
    Finset.prod_congr rfl fun i _ ↦ by rw [prod_fin_val_add_one_eq_factorial, mul_comm]
  rwa [hrhs] at hlt

/-- If `0 < r i` for all `i` and `x i₀ = 0` for some `i₀`, then both sides of the linear
multiplicity inequality equal `1`, so equality holds even when `2 ≤ r i₀`. -/
theorem prod_one_add_repeated_rpow_eq_exp_of_eq_zero {n : ℕ} {r : Fin n → ℕ}
    (hr : ∀ i, 0 < r i) {x : Fin n → ℝ} {i₀ : Fin n} (hi₀ : x i₀ = 0) :
    (∏ i : Fin n, ∏ j : Fin (r i),
        (1 + ((j : ℕ) + 1 : ℝ) * x i) ^ repeatedMultivariateExp r x i j) =
      Real.exp ((1 / ((∑ i : Fin n, r i : ℕ) : ℝ)) *
        ∏ i : Fin n, ((r i).factorial : ℝ) * x i ^ r i) := by
  have hrhs : Real.exp ((1 / ((∑ i : Fin n, r i : ℕ) : ℝ)) *
      ∏ i : Fin n, ((r i).factorial : ℝ) * x i ^ r i) = 1 := by
    rw [Finset.prod_eq_zero (Finset.mem_univ i₀)
      (by rw [hi₀, zero_pow (hr i₀).ne', mul_zero]), mul_zero, Real.exp_zero]
  have hlhs : (∏ i : Fin n, ∏ j : Fin (r i),
      (1 + ((j : ℕ) + 1 : ℝ) * x i) ^ repeatedMultivariateExp r x i j) = 1 := by
    refine Finset.prod_eq_one fun i _ ↦ Finset.prod_eq_one fun j _ ↦ ?_
    by_cases h : i = i₀
    · subst h; rw [hi₀, mul_zero, add_zero, Real.one_rpow]
    · rw [repeatedMultivariateExp_of_eq_zero_ne (hr i₀) hi₀ h j, Real.rpow_zero]
  rw [hlhs, hrhs]

/-- Sharp repaired linear-multiplicity multivariate exponential inequality: for `0 < n`, `0 < r i`,
`0 ≤ x i`, and cross-block non-collision `((ℓ : ℕ) + 1 : ℝ) * x k ≠ ((j : ℕ) + 1 : ℝ) * x i`
(`i ≠ k`), `∏ i, ∏ j, (1 + (j + 1) * x i) ^ a_{ij} ≤ exp ((1 / ∑ i, r i) * ∏ i, r_i! * x_i ^ r_i)`.
-/
theorem prod_one_add_repeated_rpow_le_exp {n : ℕ} (hn : 0 < n) {r : Fin n → ℕ}
    (hr : ∀ i, 0 < r i) {x : Fin n → ℝ} (hx_nonneg : ∀ i, 0 ≤ x i)
    (h_distinct : ∀ {i k : Fin n}, i ≠ k → ∀ (j : Fin (r i)) (ℓ : Fin (r k)),
      ((ℓ : ℕ) + 1 : ℝ) * x k ≠ ((j : ℕ) + 1 : ℝ) * x i) :
    (∏ i : Fin n, ∏ j : Fin (r i),
        (1 + ((j : ℕ) + 1 : ℝ) * x i) ^ repeatedMultivariateExp r x i j) ≤
      Real.exp ((1 / ((∑ i : Fin n, r i : ℕ) : ℝ)) *
        ∏ i : Fin n, ((r i).factorial : ℝ) * x i ^ r i) := by
  by_cases hzero : ∃ i : Fin n, x i = 0
  · obtain ⟨i₀, hi₀⟩ := hzero; exact (prod_one_add_repeated_rpow_eq_exp_of_eq_zero hr hi₀).le
  · push Not at hzero
    exact (prod_one_add_repeated_rpow_lt_exp hn hr
      (fun i ↦ lt_of_le_of_ne (hx_nonneg i) (hzero i).symm) h_distinct).le

/-- Equality characterization for the linear-multiplicity multivariate exponential inequality:
under `0 < n`, `0 < r i`, `0 ≤ x i`, and cross-block non-collision, equality holds if and only if
`x i = 0` for some `i`. -/
theorem prod_one_add_repeated_rpow_eq_exp_iff {n : ℕ} (hn : 0 < n) {r : Fin n → ℕ}
    (hr : ∀ i, 0 < r i) {x : Fin n → ℝ} (hx_nonneg : ∀ i, 0 ≤ x i)
    (h_distinct : ∀ {i k : Fin n}, i ≠ k → ∀ (j : Fin (r i)) (ℓ : Fin (r k)),
      ((ℓ : ℕ) + 1 : ℝ) * x k ≠ ((j : ℕ) + 1 : ℝ) * x i) :
    (∏ i : Fin n, ∏ j : Fin (r i),
        (1 + ((j : ℕ) + 1 : ℝ) * x i) ^ repeatedMultivariateExp r x i j) =
      Real.exp ((1 / ((∑ i : Fin n, r i : ℕ) : ℝ)) *
        ∏ i : Fin n, ((r i).factorial : ℝ) * x i ^ r i) ↔ ∃ i : Fin n, x i = 0 := by
  refine ⟨fun heq ↦ ?_, fun ⟨i₀, hi₀⟩ ↦ prod_one_add_repeated_rpow_eq_exp_of_eq_zero hr hi₀⟩
  by_contra hno; push Not at hno
  exact absurd heq (prod_one_add_repeated_rpow_lt_exp hn hr
    (fun i ↦ lt_of_le_of_ne (hx_nonneg i) (hno i).symm) h_distinct).ne

/-! ### Concrete Intended-Domain Non-Vacuity Benchmarks (`Fin 3`) -/

private theorem distinct_one_three_seven :
    ∀ {i k : Fin 3}, i ≠ k →
      ∀ (j : Fin ((![2, 1, 2] : Fin 3 → ℕ) i)) (ℓ : Fin ((![2, 1, 2] : Fin 3 → ℕ) k)),
        ((ℓ : ℕ) + 1 : ℝ) * (![1, 3, 7] : Fin 3 → ℝ) k ≠
          ((j : ℕ) + 1 : ℝ) * (![1, 3, 7] : Fin 3 → ℝ) i := by
  intro i k hik j ℓ; fin_cases i <;> fin_cases k <;> try exact absurd rfl hik
  all_goals fin_cases j <;> fin_cases ℓ <;> norm_num

private theorem distinct_zero_three_seven :
    ∀ {i k : Fin 3}, i ≠ k →
      ∀ (j : Fin ((![2, 1, 2] : Fin 3 → ℕ) i)) (ℓ : Fin ((![2, 1, 2] : Fin 3 → ℕ) k)),
        ((ℓ : ℕ) + 1 : ℝ) * (![0, 3, 7] : Fin 3 → ℝ) k ≠
          ((j : ℕ) + 1 : ℝ) * (![0, 3, 7] : Fin 3 → ℝ) i := by
  intro i k hik j ℓ; fin_cases i <;> fin_cases k <;> try exact absurd rfl hik
  all_goals fin_cases j <;> fin_cases ℓ <;> norm_num

/-- Concrete three-block strict benchmark on `r = ![2, 1, 2]` and `x = ![1, 3, 7]` (`2 ≤ r 0`,
`2 ≤ r 2`). -/
theorem prod_one_add_repeated_rpow_lt_exp_one_three_seven :
    (∏ i : Fin 3, ∏ j : Fin ((![2, 1, 2] : Fin 3 → ℕ) i),
        (1 + ((j : ℕ) + 1 : ℝ) * (![1, 3, 7] : Fin 3 → ℝ) i) ^
          repeatedMultivariateExp ![2, 1, 2] (![1, 3, 7] : Fin 3 → ℝ) i j) <
      Real.exp ((1 / ((∑ i : Fin 3, (![2, 1, 2] : Fin 3 → ℕ) i : ℕ) : ℝ)) *
        ∏ i : Fin 3, (((![2, 1, 2] : Fin 3 → ℕ) i).factorial : ℝ) *
          (![1, 3, 7] : Fin 3 → ℝ) i ^ (![2, 1, 2] : Fin 3 → ℕ) i) :=
  prod_one_add_repeated_rpow_lt_exp (by decide) (fun i ↦ by fin_cases i <;> decide)
    (fun i ↦ by fin_cases i <;> norm_num) distinct_one_three_seven

/-- Concrete three-block equality benchmark on `r = ![2, 1, 2]` and `x = ![0, 3, 7]` (`x 0 = 0`
with multiplicity `r 0 = 2 ≥ 2` and nonvanishing denominators). -/
theorem prod_one_add_repeated_rpow_eq_exp_zero_three_seven :
    (∏ i : Fin 3, ∏ j : Fin ((![2, 1, 2] : Fin 3 → ℕ) i),
        (1 + ((j : ℕ) + 1 : ℝ) * (![0, 3, 7] : Fin 3 → ℝ) i) ^
          repeatedMultivariateExp ![2, 1, 2] (![0, 3, 7] : Fin 3 → ℝ) i j) =
      Real.exp ((1 / ((∑ i : Fin 3, (![2, 1, 2] : Fin 3 → ℕ) i : ℕ) : ℝ)) *
        ∏ i : Fin 3, (((![2, 1, 2] : Fin 3 → ℕ) i).factorial : ℝ) *
          (![0, 3, 7] : Fin 3 → ℝ) i ^ (![2, 1, 2] : Fin 3 → ℕ) i) :=
  (prod_one_add_repeated_rpow_eq_exp_iff (by decide) (fun i ↦ by fin_cases i <;> decide)
    (fun i ↦ by fin_cases i <;> norm_num) distinct_zero_three_seven).mpr ⟨0, rfl⟩

/-- Joint intended-domain non-vacuity certificate on `Fin 3` with `r = ![2, 1, 2]` and
`x = ![1, 3, 7]`. -/
theorem repeated_benchmark_one_three_seven :
    let r : Fin 3 → ℕ := ![2, 1, 2]; let x : Fin 3 → ℝ := ![1, 3, 7]
    0 < (3 : ℕ) ∧ (∀ i, 0 < r i) ∧ 2 ≤ r 0 ∧ 2 ≤ r 2 ∧ Function.Injective x ∧ (∀ i, 0 < x i) ∧
      (∀ {i k : Fin 3}, i ≠ k → ∀ (j : Fin (r i)) (ℓ : Fin (r k)),
        ((ℓ : ℕ) + 1 : ℝ) * x k ≠ ((j : ℕ) + 1 : ℝ) * x i) ∧
      (∀ (i : Fin 3) (j : Fin (r i)),
        (∏ ℓ ∈ Finset.univ.erase j, (((ℓ : ℕ) + 1 : ℝ) - ((j : ℕ) + 1 : ℝ))) *
          (∏ k ∈ Finset.univ.erase i, ∏ ℓ : Fin (r k),
            (((ℓ : ℕ) + 1 : ℝ) * x k - ((j : ℕ) + 1 : ℝ) * x i)) ≠ 0) := by
  have hr : ∀ i : Fin 3, 0 < (![2, 1, 2] : Fin 3 → ℕ) i := fun i ↦ by fin_cases i <;> decide
  exact ⟨by decide, hr, by decide, by decide,
    injective_of_repeated_distinct hr distinct_one_three_seven,
    fun i ↦ by fin_cases i <;> norm_num, distinct_one_three_seven,
    fun i j ↦ repeatedMultivariateExp_denom_ne_zero distinct_one_three_seven i j⟩

/-- Joint intended-domain non-vacuity certificate on `Fin 3` with `r = ![2, 1, 2]` and
`x = ![0, 3, 7]`. -/
theorem repeated_benchmark_zero_three_seven :
    let r : Fin 3 → ℕ := ![2, 1, 2]; let x : Fin 3 → ℝ := ![0, 3, 7]
    0 < (3 : ℕ) ∧ (∀ i, 0 < r i) ∧ x 0 = 0 ∧ 2 ≤ r 0 ∧ 2 ≤ r 2 ∧ Function.Injective x ∧
      (∀ i, 0 ≤ x i) ∧ (∀ {i k : Fin 3}, i ≠ k → ∀ (j : Fin (r i)) (ℓ : Fin (r k)),
        ((ℓ : ℕ) + 1 : ℝ) * x k ≠ ((j : ℕ) + 1 : ℝ) * x i) ∧
      (∀ (i : Fin 3) (j : Fin (r i)),
        (∏ ℓ ∈ Finset.univ.erase j, (((ℓ : ℕ) + 1 : ℝ) - ((j : ℕ) + 1 : ℝ))) *
          (∏ k ∈ Finset.univ.erase i, ∏ ℓ : Fin (r k),
            (((ℓ : ℕ) + 1 : ℝ) * x k - ((j : ℕ) + 1 : ℝ) * x i)) ≠ 0) := by
  have hr : ∀ i : Fin 3, 0 < (![2, 1, 2] : Fin 3 → ℕ) i := fun i ↦ by fin_cases i <;> decide
  exact ⟨by decide, hr, rfl, by decide, by decide,
    injective_of_repeated_distinct hr distinct_zero_three_seven,
    fun i ↦ by fin_cases i <;> norm_num, distinct_zero_three_seven,
    fun i j ↦ repeatedMultivariateExp_denom_ne_zero distinct_zero_three_seven i j⟩

end Papers.arxiv_2203_08313
