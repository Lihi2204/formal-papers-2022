

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiroshi Nozaki, "Bounds for sets with few
   distances distinct modulo a prime ideal", arXiv:2203.04492v3, https://arxiv.org/abs/2203.04492.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.DistanceSet.Basic
public import PaperLib.Geometry.Euclidean.DistanceSet.LRS
public import PaperLib.Geometry.Euclidean.DistanceSet.PolynomialSpace
public import Mathlib.NumberTheory.NumberField.Basic

import Mathlib.Algebra.Polynomial.SpecificDegree
import TauCeti.NumberTheory.Multiquadratic.Three.Basic
import TauCeti.NumberTheory.NumberField.Quadratic.EmbeddingBound
import TauCeti.NumberTheory.NumberField.Quadratic.PrimeDecomposition

/-!
# Generalized Larman–Rogers–Seidel Theorem and Modular Non-Integrality Obstructions

Formalizes Section 4 of Nozaki's *Bounds for sets with few distances distinct modulo a prime ideal*
under standard Lean axioms on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers:

1. **LRS ratios and maximal degree** (`EuclideanGeometry` namespace): `EuclideanGeometry.lrsRatio`
   for $K_j = \prod_{i \neq j} \frac{\alpha_i}{\alpha_i - \alpha_j}$,
   `EuclideanGeometry.maxLrsDegree` for the maximal rational degree among
   $\{K_j\}_{j \in \mathrm{Fin}\,s}$, and `EuclideanGeometry.maxIntLrsDegree` for the maximal
   integral degree when each $K_j$ is an algebraic integer.
2. **Generalized LRS theorem** (`Set` namespace): If an $s$-distance set $X$ ($s \ge 2$) in a
   $d$-dimensional real inner product space satisfies $|X| \ge N + (N + 1) / t$ for
   $N = \binom{d + s - 1}{s - 1} + \binom{d + s - 2}{s - 2}$ and $t > 0$, then every LRS ratio
   $K_j$ is an algebraic integer of rational degree at most $t$. Also includes the $t = 0$ boundary
   check on $\{0, 1, 2\} \subseteq \mathbb{R}$ under Lean's totalized division `a / 0 = 0`,
   motivating the explicit `0 < t` hypothesis.
3. **Cardinality corollaries** (`Set` namespace): Non-integrality of any $K_j$ forces $|X| \le N$,
   and integrality of all $K_j$ with maximal degree $t > 1$ refines the bound to
   $|X| < N + (N + 1) / (t - 1)$.
4. **Modular non-integrality obstruction** (`EuclideanGeometry` / `Set` namespaces): If squared
   distances lie in $\mathcal{O}_K$ outside a prime ideal $\mathfrak{p}$ and two distinct values
   agree modulo $\mathfrak{p}$, then the corresponding LRS ratio is not an algebraic integer and
   $|X| \le N$.
5. **Intended-domain joint witnesses** (`EuclideanSpace` namespace): Regular octahedron in
   $\mathbb{R}^3$, golden-ratio isosceles triangle in $\mathbb{R}^2$, and Nozaki's Example 3.3
   $4$-point configuration over $\mathbb{Q}(\sqrt{3})$.

## Main declarations

* `EuclideanGeometry.lrsRatio`, `EuclideanGeometry.lrsRatio_def`,
  `EuclideanGeometry.lrsRatio_eq_div_prod`, `EuclideanGeometry.lrsRatio_mul_prod_sub`,
  `EuclideanGeometry.lrsRatio_two_zero`, `EuclideanGeometry.lrsRatio_two_one`.
* `EuclideanGeometry.maxLrsDegree`, `EuclideanGeometry.maxLrsDegree_def`,
  `EuclideanGeometry.natDegree_minpoly_lrsRatio_le`,
  `EuclideanGeometry.exists_natDegree_minpoly_lrsRatio_eq`,
  `EuclideanGeometry.maxIntLrsDegree`, `EuclideanGeometry.maxIntLrsDegree_def`,
  `EuclideanGeometry.natDegree_minpoly_int_lrsRatio_le`,
  `EuclideanGeometry.maxIntLrsDegree_eq_maxLrsDegree`.
* `Set.isIntegral_and_natDegree_minpoly_lrsRatio`,
  `Set.isIntegral_and_natDegree_minpoly_lrsRatio_inner`,
  `Set.not_isIntegral_and_natDegree_le_zero_of_three_points`.
* `Set.ncard_le_of_exists_not_isIntegral_lrsRatio`,
  `Set.ncard_le_of_exists_not_isIntegral_lrsRatio_inner`.
* `Set.ncard_lt_of_one_lt_maxLrsDegree`, `Set.ncard_lt_of_one_lt_maxLrsDegree_inner`,
  `Set.ncard_lt_of_isIntegral_lrsRatio`, `Set.ncard_lt_of_isIntegral_lrsRatio_inner`.
* `EuclideanGeometry.not_isIntegral_lrsRatio_of_mod_prime`,
  `Set.ncard_le_of_sqDistances_congr_prime`.
* `EuclideanSpace.exists_octahedron_lrs_witness`,
  `EuclideanSpace.exists_isosceles_coro_imp_witness`,
  `EuclideanSpace.exists_example_eq_no_witness`.

## Source correspondence

* `main.tex` (`arXiv:2203.04492v3`), Section 4:
  - LRS ratios $K_j$: `EuclideanGeometry.lrsRatio`.
  - Theorem 4.1: `Set.isIntegral_and_natDegree_minpoly_lrsRatio`,
    `Set.isIntegral_and_natDegree_minpoly_lrsRatio_inner`.
  - Corollary 4.2: `Set.ncard_le_of_exists_not_isIntegral_lrsRatio`,
    `Set.ncard_le_of_exists_not_isIntegral_lrsRatio_inner`.
  - Corollary 4.3: `Set.ncard_lt_of_isIntegral_lrsRatio`,
    `Set.ncard_lt_of_isIntegral_lrsRatio_inner` (and rational-degree strengthening
    `Set.ncard_lt_of_one_lt_maxLrsDegree`, `Set.ncard_lt_of_one_lt_maxLrsDegree_inner`).
  - Equation (4.1) and modular non-integrality bound:
    `EuclideanGeometry.not_isIntegral_lrsRatio_of_mod_prime`,
    `Set.ncard_le_of_sqDistances_congr_prime`.

## Formalization notes

* All declarations live inside `namespace Papers.arxiv_2203_04492`.
* In Theorem 4.1, `(ht : 0 < t)` makes explicit the standard convention `ℕ = {1, 2, ...}` for the
  denominator in `N + (N + 1) / t` (since Lean's `ℕ` includes `0` with totalized real division
  `a / 0 = 0`).
-/

@[expose] public section

open scoped NumberField

namespace Papers.arxiv_2203_04492

/-! ## Section 1: LRS Ratios and Maximal Degree -/

namespace EuclideanGeometry

/-- The Larman–Rogers–Seidel (LRS) ratio `∏ i ∈ Finset.univ.erase j, α i / (α i - α j)`
associated with index `j : Fin s` of a squared-distance enumeration `α : Fin s → ℝ`. -/
noncomputable def lrsRatio {s : ℕ} (α : Fin s → ℝ) (j : Fin s) : ℝ :=
  ∏ i ∈ Finset.univ.erase j, α i / (α i - α j)

theorem lrsRatio_def {s : ℕ} (α : Fin s → ℝ) (j : Fin s) :
    lrsRatio α j = ∏ i ∈ Finset.univ.erase j, α i / (α i - α j) := rfl

/-- Ratio-of-products form of `lrsRatio α j`. -/
theorem lrsRatio_eq_div_prod {s : ℕ} (α : Fin s → ℝ) (j : Fin s) :
    lrsRatio α j =
      (∏ i ∈ Finset.univ.erase j, α i) / ∏ i ∈ Finset.univ.erase j, (α i - α j) := by
  rw [lrsRatio_def, Finset.prod_div_distrib]

/-- Clearing denominators in `lrsRatio α j` when `α i ≠ α j` for all `i ≠ j`. -/
theorem lrsRatio_mul_prod_sub {s : ℕ} {α : Fin s → ℝ} {j : Fin s}
    (hα : ∀ i, i ≠ j → α i ≠ α j) :
    lrsRatio α j * ∏ i ∈ Finset.univ.erase j, (α i - α j) =
      ∏ i ∈ Finset.univ.erase j, α i := by
  rw [lrsRatio_eq_div_prod, div_mul_cancel₀]
  exact Finset.prod_ne_zero_iff.mpr fun i hi ↦
    sub_ne_zero.mpr (hα i (Finset.ne_of_mem_erase hi))

@[simp, grind =]
theorem lrsRatio_two_zero (α : Fin 2 → ℝ) :
    lrsRatio α 0 = α 1 / (α 1 - α 0) := by
  rw [lrsRatio_def]
  have he : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  rw [he, Finset.prod_singleton]

@[simp, grind =]
theorem lrsRatio_two_one (α : Fin 2 → ℝ) :
    lrsRatio α 1 = α 0 / (α 0 - α 1) := by
  rw [lrsRatio_def]
  have he : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
  rw [he, Finset.prod_singleton]

/-- Maximum rational minimal-polynomial degree among the LRS ratios `lrsRatio α j` for
`j : Fin s`. -/
noncomputable def maxLrsDegree {s : ℕ} (α : Fin s → ℝ) : ℕ :=
  Finset.univ.sup fun j : Fin s ↦ (minpoly ℚ (lrsRatio α j)).natDegree

theorem maxLrsDegree_def {s : ℕ} (α : Fin s → ℝ) :
    maxLrsDegree α =
      Finset.univ.sup fun j : Fin s ↦ (minpoly ℚ (lrsRatio α j)).natDegree := rfl

/-- Each LRS ratio has rational minimal-polynomial degree at most `maxLrsDegree α`. -/
theorem natDegree_minpoly_lrsRatio_le {s : ℕ} (α : Fin s → ℝ) (j : Fin s) :
    (minpoly ℚ (lrsRatio α j)).natDegree ≤ maxLrsDegree α :=
  Finset.le_sup (f := fun k : Fin s ↦ (minpoly ℚ (lrsRatio α k)).natDegree) (Finset.mem_univ j)

/-- When `0 < s`, some index `j : Fin s` attains `maxLrsDegree α`. -/
theorem exists_natDegree_minpoly_lrsRatio_eq {s : ℕ} (hs : 0 < s) (α : Fin s → ℝ) :
    ∃ j : Fin s, (minpoly ℚ (lrsRatio α j)).natDegree = maxLrsDegree α := by
  have : Nonempty (Fin s) := ⟨⟨0, hs⟩⟩
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin s)) Finset.univ_nonempty
    (fun k : Fin s ↦ (minpoly ℚ (lrsRatio α k)).natDegree)
  exact ⟨j, hj.symm⟩

/-- Maximum integral minimal-polynomial degree `minpoly ℤ (lrsRatio α j)` among `j : Fin s`. -/
noncomputable def maxIntLrsDegree {s : ℕ} (α : Fin s → ℝ) : ℕ :=
  Finset.univ.sup fun j : Fin s ↦ (minpoly ℤ (lrsRatio α j)).natDegree

theorem maxIntLrsDegree_def {s : ℕ} (α : Fin s → ℝ) :
    maxIntLrsDegree α =
      Finset.univ.sup fun j : Fin s ↦ (minpoly ℤ (lrsRatio α j)).natDegree := rfl

/-- Each LRS ratio has integral minimal-polynomial degree at most `maxIntLrsDegree α`. -/
theorem natDegree_minpoly_int_lrsRatio_le {s : ℕ} (α : Fin s → ℝ) (j : Fin s) :
    (minpoly ℤ (lrsRatio α j)).natDegree ≤ maxIntLrsDegree α :=
  Finset.le_sup (f := fun k : Fin s ↦ (minpoly ℤ (lrsRatio α k)).natDegree) (Finset.mem_univ j)

/-- When every LRS ratio is an algebraic integer, its integral minimal polynomial maps to its
rational minimal polynomial, so `maxIntLrsDegree α = maxLrsDegree α`. -/
theorem maxIntLrsDegree_eq_maxLrsDegree {s : ℕ} {α : Fin s → ℝ}
    (h_int : ∀ j : Fin s, IsIntegral ℤ (lrsRatio α j)) :
    maxIntLrsDegree α = maxLrsDegree α := by
  rw [maxIntLrsDegree_def, maxLrsDegree_def]
  refine Finset.sup_congr rfl fun j _ ↦ ?_
  rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ (h_int j),
    (minpoly.monic (h_int j)).natDegree_map (algebraMap ℤ ℚ)]

end EuclideanGeometry

/-! ## Section 2: Generalized Larman–Rogers–Seidel Theorem and Corollaries -/

namespace Set

open _root_.EuclideanGeometry EuclideanGeometry MvPolynomial Module

private lemma pos_dim_of_isDistanceSet_two_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {s : ℕ} {X : Set E}
    (hs : 2 ≤ s) (hX : X.IsDistanceSet s) :
    0 < Module.finrank ℝ E := by
  by_contra h0
  push Not at h0
  have hd0 : Module.finrank ℝ E = 0 := Nat.le_zero.mp h0
  have hsubE : Subsingleton E := Module.finrank_zero_iff.mp hd0
  have hsubX : X.Subsingleton := fun x _ y _ ↦ Subsingleton.elim x y
  have hsq : X.sqDistances = ∅ := Set.sqDistances_eq_empty_of_subsingleton hsubX
  have hs0 : s = 0 := by
    rw [← hX.ncard_sqDistances, hsq, Set.ncard_empty]
  omega

/-- **Generalized Larman–Rogers–Seidel theorem** in `EuclideanSpace ℝ (Fin d)`: if a finite
$s$-distance set `X` ($s \ge 2$) with injective squared-distance enumeration `α` satisfies
`|X| ≥ N + (N + 1) / t` for $N = \binom{d + s - 1}{s - 1} + \binom{d + s - 2}{s - 2}$ and
`0 < t`, then every LRS ratio `lrsRatio α j` is an algebraic integer of rational degree at most
`t`. -/
theorem isIntegral_and_natDegree_minpoly_lrsRatio
    {d s : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))} (hs : 2 ≤ s) (hX : X.IsDistanceSet s)
    {α : Fin s → ℝ} (hα_inj : Function.Injective α) (hα_range : Set.range α = X.sqDistances)
    {t : ℕ} (ht : 0 < t)
    (hcard : ((d + s - 1).choose (s - 1) + (d + s - 2).choose (s - 2) : ℝ) +
      (((d + s - 1).choose (s - 1) + (d + s - 2).choose (s - 2) : ℝ) + 1) / (t : ℝ) ≤
        (X.ncard : ℝ)) :
    ∀ j : Fin s, IsIntegral ℤ (lrsRatio α j) ∧ (minpoly ℚ (lrsRatio α j)).natDegree ≤ t := by
  classical
  have hdim_pos : 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) :=
    pos_dim_of_isDistanceSet_two_le hs hX
  rw [finrank_euclideanSpace_fin] at hdim_pos
  intro j
  let F : Finset (EuclideanSpace ℝ (Fin d)) := hX.finite.toFinset
  have hF_coe : (F : Set (EuclideanSpace ℝ (Fin d))) = X := hX.finite.coe_toFinset
  have hF_card : Fintype.card ↥F = X.ncard := by
    rw [Fintype.card_coe, Set.ncard_eq_toFinset_card X hX.finite]
  let S : Finset (Fin s) := Finset.univ.erase j
  have hS_card : S.card = s - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
  have hdenom_ne : (∏ i ∈ S, (α i - α j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i hi ↦
      sub_ne_zero.mpr (hα_inj.ne (Finset.ne_of_mem_erase hi))
  let c : ℝ := (∏ i ∈ S, (α i - α j))⁻¹
  let g : ↥F → MvPolynomial (Fin d) ℝ := fun x ↦
    C c * (C ((-1 : ℝ) ^ (s - 1)) *
      ∏ i ∈ S, (∑ k : Fin d, (MvPolynomial.X k - C (x.1 k)) ^ 2 - C (α i)))
  have hg_mem : ∀ x : ↥F, g x ∈ distancePolySpace ℝ d (s - 1) := by
    intro x
    have hp : ∏ i ∈ S, (∑ k : Fin d, (MvPolynomial.X k - C (x.1 k)) ^ 2 - C (α i)) ∈
        distancePolySpace ℝ d (s - 1) := by
      simpa [hS_card] using
        prod_sqDiff_sub_C_mem_distancePolySpace d (fun k ↦ x.1 k) α S
    exact C_mul_mem_distancePolySpace c (C_mul_mem_distancePolySpace _ hp)
  let A : Matrix ↥F ↥F ℤ :=
    Matrix.of fun y x ↦ if y = x then 0 else if ‖y.1 - x.1‖ ^ 2 = α j then 1 else 0
  let M : Matrix ↥F ↥F ℝ := evalMatrix ℝ (fun x k ↦ x.1 k) g
  have hM_eq : M = A.map (Int.castRingHom ℝ) + lrsRatio α j • (1 : Matrix ↥F ↥F ℝ) := by
    ext y x
    have heval : eval (fun k ↦ y.1 k) (g x) =
        c * ∏ i ∈ S, (α i - ‖y.1 - x.1‖ ^ 2) := by
      simp only [g, map_mul, map_prod, map_sub, eval_C]
      have hsub : ∀ i ∈ S,
          eval (fun k ↦ y.1 k) (∑ k : Fin d, (MvPolynomial.X k - C (x.1 k)) ^ 2) - α i =
            -(α i - ‖y.1 - x.1‖ ^ 2) := fun i _ ↦ by
        have hsq := eval_sqDiff_of_euclideanSpace ℝ (RingHom.id ℝ) x.1 y.1
        simp only [RingHom.id_apply] at hsq
        rw [hsq]
        ring
      rw [Finset.prod_congr rfl hsub, Finset.prod_neg, hS_card]
      congr 1
      rw [← mul_assoc, ← mul_pow, show (-1 : ℝ) * -1 = 1 by norm_num, one_pow, one_mul]
    change eval (fun k ↦ y.1 k) (g x) =
      (A y x : ℝ) + lrsRatio α j * (1 : Matrix ↥F ↥F ℝ) y x
    rw [heval]
    by_cases hyx : y = x
    · subst hyx
      simp only [A, Matrix.of_apply, ↓reduceIte, Int.cast_zero, Matrix.one_apply_eq, mul_one,
        zero_add, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        sub_zero]
      rw [lrsRatio_eq_div_prod, div_eq_inv_mul]
    · simp only [A, Matrix.of_apply, hyx, ↓reduceIte, Matrix.one_apply_ne hyx, mul_zero, add_zero]
      by_cases hdist : ‖y.1 - x.1‖ ^ 2 = α j
      · simp only [hdist, ↓reduceIte, Int.cast_one, c]
        exact inv_mul_cancel₀ hdenom_ne
      · simp only [hdist, ↓reduceIte, Int.cast_zero]
        have hmem_sq : ‖y.1 - x.1‖ ^ 2 ∈ X.sqDistances := by
          refine Set.mem_sqDistances_iff_norm_sq.mpr ⟨y.1, ?_, x.1, ?_, ?_, rfl⟩
          · exact hF_coe ▸ y.2
          · exact hF_coe ▸ x.2
          · exact fun h ↦ hyx (Subtype.ext h)
        rw [← hα_range, Set.mem_range] at hmem_sq
        obtain ⟨i₀, hi₀⟩ := hmem_sq
        have hi₀_ne : i₀ ≠ j := fun h ↦ hdist (by rw [← hi₀, h])
        have hi₀_mem : i₀ ∈ S := Finset.mem_erase.mpr ⟨hi₀_ne, Finset.mem_univ i₀⟩
        have hprod0 : ∏ i ∈ S, (α i - ‖y.1 - x.1‖ ^ 2) = 0 :=
          Finset.prod_eq_zero hi₀_mem (by rw [hi₀, sub_self])
        rw [hprod0, mul_zero]
  let N : ℕ := (d + s - 1).choose (s - 1) + (d + s - 2).choose (s - 2)
  have hW_fin : Module.finrank ℝ (distancePolySpace ℝ d (s - 1)) = N := by
    rw [finrank_distancePolySpace_of_pos ℝ hdim_pos (by omega : 0 < s - 1)]
    have h1 : d + (s - 1) = d + s - 1 := by omega
    rw [h1]
    have h2 : d + s - 1 - 1 = d + s - 2 := by omega
    have h3 : s - 1 - 1 = s - 2 := by omega
    rw [h2, h3]
  have hcard_le : Fintype.card ↥F ≤
      N + Module.finrank ℝ (LinearMap.ker M.mulVecLin) := by
    simpa [M, hW_fin] using
      evalMatrix_card_le_finrank_ker_add_finrank (fun x k ↦ x.1 k) g
        (distancePolySpace ℝ d (s - 1)) hg_mem
  have hker_dvd : (Polynomial.X - Polynomial.C (-lrsRatio α j)) ^
      Module.finrank ℝ (LinearMap.ker M.mulVecLin) ∣
        (A.map (Int.castRingHom ℝ)).charpoly := by
    refine Matrix.pow_X_sub_C_neg_finrank_ker_dvd_charpoly (lrsRatio α j) ?_
    rw [← hM_eq]
  have hdvd : (Polynomial.X - Polynomial.C (-lrsRatio α j)) ^ (Fintype.card ↥F - N) ∣
      (A.map (Int.castRingHom ℝ)).charpoly :=
    dvd_trans (pow_dvd_pow _ (by omega)) hker_dvd
  have hcard' : (N : ℝ) + ((N : ℝ) + 1) / (t : ℝ) ≤ (Fintype.card ↥F : ℝ) := by
    have hN_cast : (N : ℝ) =
        ((d + s - 1).choose (s - 1) : ℝ) + ((d + s - 2).choose (s - 2) : ℝ) :=
      Nat.cast_add _ _
    rw [hF_card, hN_cast]
    exact hcard
  exact Matrix.isIntegral_and_natDegree_minpoly_le_of_pow_dvd_charpoly_real A ht hcard' hdvd

/-- **Generalized Larman–Rogers–Seidel theorem** in any finite-dimensional real inner product
space `E`. -/
theorem isIntegral_and_natDegree_minpoly_lrsRatio_inner
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {s : ℕ} {X : Set E} (hs : 2 ≤ s) (hX : X.IsDistanceSet s)
    {α : Fin s → ℝ} (hα_inj : Function.Injective α) (hα_range : Set.range α = X.sqDistances)
    {t : ℕ} (ht : 0 < t)
    (hcard : ((Module.finrank ℝ E + s - 1).choose (s - 1) +
        (Module.finrank ℝ E + s - 2).choose (s - 2) : ℝ) +
      (((Module.finrank ℝ E + s - 1).choose (s - 1) +
        (Module.finrank ℝ E + s - 2).choose (s - 2) : ℝ) + 1) / (t : ℝ) ≤
        (X.ncard : ℝ)) :
    ∀ j : Fin s, IsIntegral ℤ (lrsRatio α j) ∧ (minpoly ℚ (lrsRatio α j)).natDegree ≤ t := by
  let e : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) := (stdOrthonormalBasis ℝ E).repr
  have hY : (e '' X).IsDistanceSet s := hX.image_isometry e.isometry
  have hY_sq : (e '' X).sqDistances = X.sqDistances := Set.sqDistances_image_isometry e.isometry
  have hY_ncard : (e '' X).ncard = X.ncard := Set.ncard_image_of_injective X e.injective
  refine isIntegral_and_natDegree_minpoly_lrsRatio hs hY hα_inj (hα_range.trans hY_sq.symm) ht ?_
  simpa [hY_ncard] using hcard

private lemma isDistanceSet_two_of_range {ι E : Type*} [Fintype ι] [MetricSpace E]
    (pt : ι → E) (hinj : Function.Injective pt) {a b : ℝ} (hab : a ≠ b)
    (hmem : ∀ x y : ι, x ≠ y → dist (pt x) (pt y) ^ 2 = a ∨ dist (pt x) (pt y) ^ 2 = b)
    (ha : ∃ x y : ι, x ≠ y ∧ dist (pt x) (pt y) ^ 2 = a)
    (hb : ∃ x y : ι, x ≠ y ∧ dist (pt x) (pt y) ^ 2 = b) :
    (Set.range pt).IsDistanceSet 2 ∧ (Set.range pt).sqDistances = {a, b} ∧
      (Set.range pt).ncard = Fintype.card ι := by
  have hsq : (Set.range pt).sqDistances = {a, b} := by
    ext r
    simp only [Set.mem_sqDistances_iff, Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, _, ⟨y, rfl⟩, hxy, rfl⟩
      exact hmem x y (fun h ↦ hxy (congrArg pt h))
    · rintro (rfl | rfl)
      · obtain ⟨x, y, hxy, hd⟩ := ha
        exact ⟨pt x, ⟨x, rfl⟩, pt y, ⟨y, rfl⟩, hinj.ne hxy, hd⟩
      · obtain ⟨x, y, hxy, hd⟩ := hb
        exact ⟨pt x, ⟨x, rfl⟩, pt y, ⟨y, rfl⟩, hinj.ne hxy, hd⟩
  have hfin : (Set.range pt).Finite := Set.finite_range pt
  have hcard_sq : (Set.range pt).sqDistances.ncard = 2 := by
    rw [hsq, Set.ncard_pair hab]
  have hncard : (Set.range pt).ncard = Fintype.card ι := by
    rw [Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card]
  exact ⟨⟨hfin, hcard_sq⟩, hsq, hncard⟩

private lemma not_isIntegral_int_ratCast {q : ℚ} (hq : ∀ z : ℤ, (z : ℚ) ≠ q) :
    ¬ IsIntegral ℤ (q : ℝ) := by
  rintro ⟨p, hp_monic, hp_eval⟩
  have hq_int : IsIntegral ℤ q := by
    refine ⟨p, hp_monic, Rat.cast_injective (α := ℝ) ?_⟩
    have hring : (algebraMap ℚ ℝ).comp (algebraMap ℤ ℚ) = algebraMap ℤ ℝ :=
      RingHom.ext_int _ _
    have h := Polynomial.hom_eval₂ p (algebraMap ℤ ℚ) (algebraMap ℚ ℝ) q
    rw [hring] at h
    have h' : ((Polynomial.eval₂ (algebraMap ℤ ℚ) q p : ℚ) : ℝ) =
        Polynomial.eval₂ (algebraMap ℤ ℝ) (q : ℝ) p := h
    rw [h', hp_eval, Rat.cast_zero]
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hq_int
  exact hq z hz

private noncomputable def threePointFin (k : Fin 3) : EuclideanSpace ℝ (Fin 1) :=
  match k with
  | 0 => !₂[0]
  | 1 => !₂[1]
  | 2 => !₂[2]

/-- Boundary check at `t = 0` under Lean's totalized real division `a / 0 = 0`: on the `3`-point
progression `{!₂[0], !₂[1], !₂[2]}` in `EuclideanSpace ℝ (Fin 1)` (`d = 1`, `s = 2`, `N = 3`),
`D(X) = {1, 4}` and `3 + (3 + 1) / 0 ≤ X.ncard` holds vacuously, while for every injective
enumeration `α` of `D(X)` some LRS ratio fails integrality over `ℤ` and `natDegree ≤ 0`. This
motivates including `(ht : 0 < t)` explicitly in `isIntegral_and_natDegree_minpoly_lrsRatio` to
reflect the paper's convention `t ∈ ℕ = ℤ_{>0}`. -/
theorem not_isIntegral_and_natDegree_le_zero_of_three_points :
    let X : Set (EuclideanSpace ℝ (Fin 1)) := {!₂[0], !₂[1], !₂[2]}
    X.IsDistanceSet 2 ∧ X.sqDistances = {1, 4} ∧ X.ncard = 3 ∧
      ((1 + 2 - 1).choose (2 - 1) + (1 + 2 - 2).choose (2 - 2) : ℝ) +
        (((1 + 2 - 1).choose (2 - 1) + (1 + 2 - 2).choose (2 - 2) : ℝ) + 1) / (0 : ℝ) ≤
          (X.ncard : ℝ) ∧
      (∃ α : Fin 2 → ℝ, Function.Injective α ∧ Set.range α = X.sqDistances) ∧
      ∀ α : Fin 2 → ℝ, Function.Injective α → Set.range α = X.sqDistances →
        ∃ j : Fin 2, ¬ (IsIntegral ℤ (lrsRatio α j) ∧
          (minpoly ℚ (lrsRatio α j)).natDegree ≤ 0) := by
  dsimp only
  have hinj : Function.Injective threePointFin := by
    intro a b hab
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hab
    fin_cases a <;> fin_cases b <;> simp [threePointFin] at h0 ⊢
  have hdist : ∀ a b : Fin 3, a ≠ b →
      dist (threePointFin a) (threePointFin b) ^ 2 = 1 ∨
        dist (threePointFin a) (threePointFin b) ^ 2 = 4 := by
    intro a b hab
    rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
    fin_cases a <;> fin_cases b <;>
      solve
      | exact absurd rfl hab
      | (left; simp only [threePointFin, PiLp.sub_apply, Matrix.cons_val_zero]; norm_num)
      | (right; simp only [threePointFin, PiLp.sub_apply, Matrix.cons_val_zero]; norm_num)
  have h1 : ∃ a b : Fin 3, a ≠ b ∧ dist (threePointFin a) (threePointFin b) ^ 2 = 1 :=
    ⟨0, 1, by decide, by
      rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
      simp [threePointFin]⟩
  have h4 : ∃ a b : Fin 3, a ≠ b ∧ dist (threePointFin a) (threePointFin b) ^ 2 = 4 :=
    ⟨0, 2, by decide, by
      rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
      simp [threePointFin]; norm_num⟩
  have hrange : Set.range threePointFin =
      ({!₂[0], !₂[1], !₂[2]} : Set (EuclideanSpace ℝ (Fin 1))) := by
    ext x
    simp only [Set.mem_range, Fin.exists_fin_succ, Fin.isValue, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two, IsEmpty.exists_iff, or_false, Set.mem_insert_iff,
      Set.mem_singleton_iff, threePointFin]
    tauto
  obtain ⟨hds, hsq, hnc⟩ := isDistanceSet_two_of_range threePointFin hinj (by norm_num) hdist h1 h4
  rw [hrange] at hds hsq hnc
  refine ⟨hds, hsq, hnc, ?_, hds.exists_inj_sqDistances, fun α hα_inj hα_range ↦ ?_⟩
  · rw [hnc]
    norm_num
  · have h0_mem : α 0 ∈ ({1, 4} : Set ℝ) := by
      rw [← hsq, ← hα_range]
      exact Set.mem_range_self 0
    have h1_mem : α 1 ∈ ({1, 4} : Set ℝ) := by
      rw [← hsq, ← hα_range]
      exact Set.mem_range_self 1
    have h01_ne : α 0 ≠ α 1 := hα_inj.ne (by decide)
    rcases Set.mem_insert_iff.mp h0_mem with h0 | h0 <;>
      rcases Set.mem_insert_iff.mp h1_mem with h1' | h1'
    · exact absurd (h0.trans h1'.symm) h01_ne
    · rw [Set.mem_singleton_iff] at h1'
      refine ⟨0, fun h ↦ not_isIntegral_int_ratCast (q := (4 / 3 : ℚ)) (fun z hz ↦ ?_) ?_⟩
      · have h3 : (3 * z : ℚ) = 4 := by linarith
        have h3z : (3 * z : ℤ) = 4 := by exact_mod_cast h3
        omega
      · have hk0 : lrsRatio α 0 = ((4 / 3 : ℚ) : ℝ) := by
          rw [EuclideanGeometry.lrsRatio_two_zero, h0, h1']
          norm_num
        rw [← hk0]
        exact h.1
    · rw [Set.mem_singleton_iff] at h0
      refine ⟨0, fun h ↦ not_isIntegral_int_ratCast (q := (-1 / 3 : ℚ)) (fun z hz ↦ ?_) ?_⟩
      · have h3 : (3 * z : ℚ) = -1 := by linarith
        have h3z : (3 * z : ℤ) = -1 := by exact_mod_cast h3
        omega
      · have hk0 : lrsRatio α 0 = ((-1 / 3 : ℚ) : ℝ) := by
          rw [EuclideanGeometry.lrsRatio_two_zero, h0, h1']
          norm_num
        rw [← hk0]
        exact h.1
    · rw [Set.mem_singleton_iff] at h0 h1'
      exact absurd (h0.trans h1'.symm) h01_ne

/-- If some LRS ratio of an $s$-distance set `X` ($s \ge 2$) in a finite-dimensional real inner
product space `E` is not an algebraic integer, then `X.ncard ≤ (d + s - 1 choose s - 1) +
(d + s - 2 choose s - 2)`. -/
theorem ncard_le_of_exists_not_isIntegral_lrsRatio_inner
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {s : ℕ} {X : Set E} (hs : 2 ≤ s) (hX : X.IsDistanceSet s)
    {α : Fin s → ℝ} (hα_inj : Function.Injective α) (hα_range : Set.range α = X.sqDistances)
    (hj : ∃ j : Fin s, ¬ IsIntegral ℤ (lrsRatio α j)) :
    X.ncard ≤ (Module.finrank ℝ E + s - 1).choose (s - 1) +
      (Module.finrank ℝ E + s - 2).choose (s - 2) := by
  by_contra hgt
  push Not at hgt
  let N : ℕ := (Module.finrank ℝ E + s - 1).choose (s - 1) +
    (Module.finrank ℝ E + s - 2).choose (s - 2)
  have ht_pos : 0 < N + 1 := Nat.succ_pos N
  have hcard : (N : ℝ) + ((N : ℝ) + 1) / ((N + 1 : ℕ) : ℝ) ≤ (X.ncard : ℝ) := by
    have hpos : (N : ℝ) + 1 ≠ 0 := by positivity
    have hdiv : ((N : ℝ) + 1) / ((N + 1 : ℕ) : ℝ) = 1 := by
      push_cast
      exact div_self hpos
    rw [hdiv]
    exact_mod_cast (show N + 1 ≤ X.ncard by omega)
  obtain ⟨j, hj_not⟩ := hj
  have hN_cast : (N : ℝ) =
      ((Module.finrank ℝ E + s - 1).choose (s - 1) : ℝ) +
        ((Module.finrank ℝ E + s - 2).choose (s - 2) : ℝ) :=
    Nat.cast_add _ _
  rw [hN_cast] at hcard
  exact hj_not
    (isIntegral_and_natDegree_minpoly_lrsRatio_inner hs hX hα_inj hα_range ht_pos hcard j).1

/-- If some LRS ratio of an $s$-distance set `X ⊆ EuclideanSpace ℝ (Fin d)` ($s \ge 2$) is not an
algebraic integer, then `X.ncard ≤ (d + s - 1 choose s - 1) + (d + s - 2 choose s - 2)`. -/
theorem ncard_le_of_exists_not_isIntegral_lrsRatio
    {d s : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))} (hs : 2 ≤ s) (hX : X.IsDistanceSet s)
    {α : Fin s → ℝ} (hα_inj : Function.Injective α) (hα_range : Set.range α = X.sqDistances)
    (hj : ∃ j : Fin s, ¬ IsIntegral ℤ (lrsRatio α j)) :
    X.ncard ≤ (d + s - 1).choose (s - 1) + (d + s - 2).choose (s - 2) := by
  simpa [finrank_euclideanSpace_fin] using
    ncard_le_of_exists_not_isIntegral_lrsRatio_inner hs hX hα_inj hα_range hj

/-- Refined upper bound in any finite-dimensional real inner product space `E` when the maximum
rational minimal-polynomial degree `maxLrsDegree α` exceeds `1`:
`(X.ncard : ℝ) < N + (N + 1) / (maxLrsDegree α - 1)`. -/
theorem ncard_lt_of_one_lt_maxLrsDegree_inner
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {s : ℕ} {X : Set E} (hs : 2 ≤ s) (hX : X.IsDistanceSet s)
    {α : Fin s → ℝ} (hα_inj : Function.Injective α) (hα_range : Set.range α = X.sqDistances)
    (ht : 1 < maxLrsDegree α) :
    (X.ncard : ℝ) <
      ((Module.finrank ℝ E + s - 1).choose (s - 1) +
        (Module.finrank ℝ E + s - 2).choose (s - 2) : ℝ) +
      (((Module.finrank ℝ E + s - 1).choose (s - 1) +
        (Module.finrank ℝ E + s - 2).choose (s - 2) : ℝ) + 1) /
          ((maxLrsDegree α : ℝ) - 1) := by
  by_contra hle
  push Not at hle
  have ht_pos : 0 < maxLrsDegree α - 1 := Nat.sub_pos_of_lt ht
  have ht_cast : ((maxLrsDegree α - 1 : ℕ) : ℝ) = (maxLrsDegree α : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [← ht_cast] at hle
  have hdeg_le := isIntegral_and_natDegree_minpoly_lrsRatio_inner hs hX hα_inj hα_range ht_pos hle
  obtain ⟨j, hj⟩ := exists_natDegree_minpoly_lrsRatio_eq (by omega : 0 < s) α
  have hcon := (hdeg_le j).2
  rw [hj] at hcon
  omega

/-- Refined upper bound in `EuclideanSpace ℝ (Fin d)` when `1 < maxLrsDegree α`. -/
theorem ncard_lt_of_one_lt_maxLrsDegree
    {d s : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))} (hs : 2 ≤ s) (hX : X.IsDistanceSet s)
    {α : Fin s → ℝ} (hα_inj : Function.Injective α) (hα_range : Set.range α = X.sqDistances)
    (ht : 1 < maxLrsDegree α) :
    (X.ncard : ℝ) <
      ((d + s - 1).choose (s - 1) + (d + s - 2).choose (s - 2) : ℝ) +
      (((d + s - 1).choose (s - 1) + (d + s - 2).choose (s - 2) : ℝ) + 1) /
        ((maxLrsDegree α : ℝ) - 1) := by
  simpa [finrank_euclideanSpace_fin] using
    ncard_lt_of_one_lt_maxLrsDegree_inner hs hX hα_inj hα_range ht

/-- Refined upper bound when every LRS ratio is an algebraic integer and the maximum integral
minimal-polynomial degree `maxIntLrsDegree α` exceeds `1`:
`(X.ncard : ℝ) < N + (N + 1) / (maxIntLrsDegree α - 1)` in any finite-dimensional real inner
product space `E`. -/
theorem ncard_lt_of_isIntegral_lrsRatio_inner
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {s : ℕ} {X : Set E} (hs : 2 ≤ s) (hX : X.IsDistanceSet s)
    {α : Fin s → ℝ} (hα_inj : Function.Injective α) (hα_range : Set.range α = X.sqDistances)
    (h_int : ∀ j : Fin s, IsIntegral ℤ (lrsRatio α j)) (ht : 1 < maxIntLrsDegree α) :
    (X.ncard : ℝ) <
      ((Module.finrank ℝ E + s - 1).choose (s - 1) +
        (Module.finrank ℝ E + s - 2).choose (s - 2) : ℝ) +
      (((Module.finrank ℝ E + s - 1).choose (s - 1) +
        (Module.finrank ℝ E + s - 2).choose (s - 2) : ℝ) + 1) /
          ((maxIntLrsDegree α : ℝ) - 1) := by
  rw [maxIntLrsDegree_eq_maxLrsDegree h_int] at ht ⊢
  exact ncard_lt_of_one_lt_maxLrsDegree_inner hs hX hα_inj hα_range ht

/-- Refined upper bound in `EuclideanSpace ℝ (Fin d)` when every LRS ratio is an algebraic integer
and `1 < maxIntLrsDegree α`. -/
theorem ncard_lt_of_isIntegral_lrsRatio
    {d s : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))} (hs : 2 ≤ s) (hX : X.IsDistanceSet s)
    {α : Fin s → ℝ} (hα_inj : Function.Injective α) (hα_range : Set.range α = X.sqDistances)
    (h_int : ∀ j : Fin s, IsIntegral ℤ (lrsRatio α j)) (ht : 1 < maxIntLrsDegree α) :
    (X.ncard : ℝ) <
      ((d + s - 1).choose (s - 1) + (d + s - 2).choose (s - 2) : ℝ) +
      (((d + s - 1).choose (s - 1) + (d + s - 2).choose (s - 2) : ℝ) + 1) /
        ((maxIntLrsDegree α : ℝ) - 1) := by
  simpa [finrank_euclideanSpace_fin] using
    ncard_lt_of_isIntegral_lrsRatio_inner hs hX hα_inj hα_range h_int ht

end Set

/-! ## Section 3: Modular Non-Integrality Obstruction -/

namespace EuclideanGeometry

/-- If squared distances `α k` lift to algebraic integers `a k : 𝓞 K` outside a prime ideal `p`,
and two distinct indices `i ≠ j` satisfy `a i ≡ a j (mod p)`, then neither `lrsRatio α j` nor its
lift in `K` is an algebraic integer. -/
theorem not_isIntegral_lrsRatio_of_mod_prime
    {K : Type*} [Field K] [NumberField K] (ι : K →+* ℂ) (p : Ideal (𝓞 K)) [p.IsPrime]
    {s : ℕ} {α : Fin s → ℝ} (hα_inj : Function.Injective α)
    (a : Fin s → 𝓞 K) (ha : ∀ k, ι (algebraMap (𝓞 K) K (a k)) = (α k : ℂ))
    (ha_ne : ∀ k, a k ∉ p) {i j : Fin s} (hij : i ≠ j)
    (hcongr : Ideal.Quotient.mk p (a i) = Ideal.Quotient.mk p (a j)) :
    ¬ IsIntegral ℤ (lrsRatio α j) ∧
      ¬ IsIntegral ℤ (∏ k ∈ Finset.univ.erase j,
        algebraMap (𝓞 K) K (a k) / algebraMap (𝓞 K) K (a k - a j)) := by
  let S : Finset (Fin s) := Finset.univ.erase j
  let kAlg : K :=
    ∏ k ∈ S, algebraMap (𝓞 K) K (a k) / algebraMap (𝓞 K) K (a k - a j)
  have hnot_int_K : ¬ IsIntegral ℤ kAlg := by
    intro hk_int
    let kInt : 𝓞 K := ⟨kAlg, hk_int⟩
    have hden_ne : ∀ k ∈ S, algebraMap (𝓞 K) K (a k - a j) ≠ 0 := by
      intro k hk hzero
      have hk_ne : k ≠ j := Finset.ne_of_mem_erase hk
      have him := congrArg ι hzero
      rw [map_zero, map_sub, map_sub, ha k, ha j] at him
      have hsub0 : α k - α j = 0 := Complex.ofReal_injective (by simpa using him)
      exact hα_inj.ne hk_ne (sub_eq_zero.mp hsub0)
    have hmul_K : algebraMap (𝓞 K) K kInt * ∏ k ∈ S, algebraMap (𝓞 K) K (a k - a j) =
        ∏ k ∈ S, algebraMap (𝓞 K) K (a k) := by
      have hk_coe : algebraMap (𝓞 K) K kInt = kAlg := rfl
      rw [hk_coe]
      dsimp only [kAlg]
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k hk ↦ ?_
      exact div_mul_cancel₀ _ (hden_ne k hk)
    have hmul_O : kInt * ∏ k ∈ S, (a k - a j) = ∏ k ∈ S, a k := by
      apply FaithfulSMul.algebraMap_injective (𝓞 K) K
      simpa only [map_mul, map_prod] using hmul_K
    have hq := congrArg (Ideal.Quotient.mk p) hmul_O
    have hi_mem : i ∈ S := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩
    have hlhs : Ideal.Quotient.mk p (kInt * ∏ k ∈ S, (a k - a j)) = 0 := by
      rw [map_mul, map_prod,
        Finset.prod_eq_zero hi_mem (by rw [map_sub, hcongr, sub_self]), mul_zero]
    rw [hlhs, map_prod] at hq
    have : IsDomain (𝓞 K ⧸ p) := Ideal.Quotient.isDomain p
    have hrhs : (∏ k ∈ S, Ideal.Quotient.mk p (a k)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun k _ ↦
        Ideal.Quotient.eq_zero_iff_mem.not.mpr (ha_ne k)
    exact hrhs hq.symm
  refine ⟨fun hreal ↦ hnot_int_K ?_, hnot_int_K⟩
  have hcomp : ι kAlg = (lrsRatio α j : ℂ) := by
    dsimp only [kAlg]
    rw [lrsRatio_def, Complex.ofReal_prod, map_prod]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [map_div₀, map_sub, map_sub, ha k, ha j]
    simp
  have hc_int : IsIntegral ℤ (ι kAlg) := by
    rw [hcomp]
    obtain ⟨P, hP_monic, hP_eval⟩ := hreal
    refine ⟨P, hP_monic, ?_⟩
    have h := congrArg Complex.ofReal hP_eval
    have hhom := Polynomial.hom_eval₂ P (algebraMap ℤ ℝ) Complex.ofRealHom (lrsRatio α j)
    have hring : Complex.ofRealHom.comp (algebraMap ℤ ℝ) = algebraMap ℤ ℂ :=
      RingHom.ext_int _ _
    rw [hring] at hhom
    change Complex.ofReal (Polynomial.eval₂ (algebraMap ℤ ℝ) (lrsRatio α j) P) =
      Polynomial.eval₂ (algebraMap ℤ ℂ) (lrsRatio α j : ℂ) P at hhom
    rw [← hhom]
    simpa using h
  obtain ⟨P, hP_monic, hP_eval⟩ := hc_int
  refine ⟨P, hP_monic, ι.injective ?_⟩
  have hhom := Polynomial.hom_eval₂ P (algebraMap ℤ K) ι kAlg
  have hring : ι.comp (algebraMap ℤ K) = algebraMap ℤ ℂ := RingHom.ext_int _ _
  rw [hring] at hhom
  rw [map_zero, ← hP_eval, ← hhom]

end EuclideanGeometry

namespace Set

/-- Modular non-integrality bound: if squared distances of an $s$-distance set `X` ($s \ge 2$)
lift to algebraic integers in `𝓞 K \ p` with two distinct values congruent modulo a prime ideal
`p`, then `X.ncard ≤ (d + s - 1 choose s - 1) + (d + s - 2 choose s - 2)`. -/
theorem ncard_le_of_sqDistances_congr_prime
    {d s : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))} (hs : 2 ≤ s) (hX : X.IsDistanceSet s)
    {α : Fin s → ℝ} (hα_inj : Function.Injective α) (hα_range : Set.range α = X.sqDistances)
    {K : Type*} [Field K] [NumberField K] (ι : K →+* ℂ) (p : Ideal (𝓞 K)) [p.IsPrime]
    (a : Fin s → 𝓞 K) (ha : ∀ k, ι (algebraMap (𝓞 K) K (a k)) = (α k : ℂ))
    (ha_ne : ∀ k, a k ∉ p) {i j : Fin s} (hij : i ≠ j)
    (hcongr : Ideal.Quotient.mk p (a i) = Ideal.Quotient.mk p (a j)) :
    X.ncard ≤ (d + s - 1).choose (s - 1) + (d + s - 2).choose (s - 2) :=
  ncard_le_of_exists_not_isIntegral_lrsRatio hs hX hα_inj hα_range
    ⟨j, (EuclideanGeometry.not_isIntegral_lrsRatio_of_mod_prime ι p hα_inj a ha ha_ne hij hcongr).1⟩

end Set

/-! ## Section 4: Intended-Domain Joint Witnesses -/

namespace EuclideanSpace

open _root_.Papers.arxiv_2203_04492.EuclideanGeometry

private noncomputable def octahedronPt (p : Fin 3 × Bool) : EuclideanSpace ℝ (Fin 3) :=
  (if p.2 then (1 : ℝ) else -1) • EuclideanSpace.single p.1 (1 : ℝ)

private lemma octahedronPt_apply (p : Fin 3 × Bool) (k : Fin 3) :
    octahedronPt p k = if k = p.1 then (if p.2 then 1 else -1) else 0 := by
  cases hb : p.2 <;> simp [octahedronPt, hb]; split_ifs <;> simp

/-- Regular octahedron witness in `EuclideanSpace ℝ (Fin 3)`: `6` points, `d = 3`, `s = 2`,
`N = 5`, `t = 6`, `D(X) = {2, 4}`, `K_0 = -1`, `K_1 = 2`, jointly satisfying all hypotheses of
the generalized LRS theorem. -/
theorem exists_octahedron_lrs_witness :
    ∃ (X : Set (EuclideanSpace ℝ (Fin 3))) (α : Fin 2 → ℝ),
      X = {x : EuclideanSpace ℝ (Fin 3) |
        ∃ i : Fin 3, x = EuclideanSpace.single i 1 ∨ x = -EuclideanSpace.single i 1} ∧
      X.IsDistanceSet 2 ∧ X.ncard = 6 ∧ X.sqDistances = {2, 4} ∧
      Function.Injective α ∧ Set.range α = X.sqDistances ∧
      ((3 + 2 - 1).choose (2 - 1) + (3 + 2 - 2).choose (2 - 2) : ℝ) +
        (((3 + 2 - 1).choose (2 - 1) + (3 + 2 - 2).choose (2 - 2) : ℝ) + 1) / (6 : ℝ) ≤
          (X.ncard : ℝ) ∧
      lrsRatio α 0 = -1 ∧ lrsRatio α 1 = 2 ∧
      (∀ j : Fin 2, IsIntegral ℤ (lrsRatio α j) ∧ (minpoly ℚ (lrsRatio α j)).natDegree ≤ 6) := by
  have hinj : Function.Injective octahedronPt := by
    rintro ⟨i₁, b₁⟩ ⟨i₂, b₂⟩ h
    have hi := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v i₁) h
    simp only [octahedronPt_apply, ↓reduceIte] at hi
    by_cases hij : i₁ = i₂
    · subst hij
      simp only [↓reduceIte] at hi
      cases b₁ <;> cases b₂ <;> first | rfl | norm_num at hi
    · simp only [hij, ↓reduceIte] at hi
      cases b₁ <;> norm_num at hi
  have hdist : ∀ p q : Fin 3 × Bool, p ≠ q →
      dist (octahedronPt p) (octahedronPt q) ^ 2 = 2 ∨
        dist (octahedronPt p) (octahedronPt q) ^ 2 = 4 := by
    rintro ⟨i₁, b₁⟩ ⟨i₂, b₂⟩ hpq
    rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    fin_cases i₁ <;> fin_cases i₂ <;> cases b₁ <;> cases b₂ <;>
      solve
      | exact absurd rfl hpq
      | (left; simp [octahedronPt_apply]; norm_num)
      | (right; simp [octahedronPt_apply]; norm_num)
  have h2 : ∃ p q : Fin 3 × Bool, p ≠ q ∧ dist (octahedronPt p) (octahedronPt q) ^ 2 = 2 :=
    ⟨(0, true), (1, true), by decide, by
      rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      simp [octahedronPt_apply]; norm_num⟩
  have h4 : ∃ p q : Fin 3 × Bool, p ≠ q ∧ dist (octahedronPt p) (octahedronPt q) ^ 2 = 4 :=
    ⟨(0, true), (0, false), by decide, by
      rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      simp [octahedronPt_apply]; norm_num⟩
  have hrange : Set.range octahedronPt =
      {x : EuclideanSpace ℝ (Fin 3) |
        ∃ i : Fin 3, x = EuclideanSpace.single i 1 ∨ x = -EuclideanSpace.single i 1} := by
    ext x
    simp only [Set.mem_range, Prod.exists, Bool.exists_bool, octahedronPt, Bool.false_eq_true,
      ↓reduceIte, neg_smul, one_smul, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨i, rfl | rfl⟩
      · exact ⟨i, Or.inr rfl⟩
      · exact ⟨i, Or.inl rfl⟩
    · rintro ⟨i, rfl | rfl⟩
      · exact ⟨i, Or.inr rfl⟩
      · exact ⟨i, Or.inl rfl⟩
  obtain ⟨hds, hsq, hnc⟩ :=
    Set.isDistanceSet_two_of_range octahedronPt hinj (by norm_num) hdist h2 h4
  have hnc6 : (Set.range octahedronPt).ncard = 6 := by simpa using hnc
  let α : Fin 2 → ℝ := ![4, 2]
  have hα_inj : Function.Injective α := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [α] at hij ⊢
  have hα_range : Set.range α = (Set.range octahedronPt).sqDistances := by
    rw [hsq]
    ext r
    simp only [Set.mem_range, Fin.exists_fin_two, α, Matrix.cons_val_zero, Matrix.cons_val_one,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  have hcard : ((3 + 2 - 1).choose (2 - 1) + (3 + 2 - 2).choose (2 - 2) : ℝ) +
      (((3 + 2 - 1).choose (2 - 1) + (3 + 2 - 2).choose (2 - 2) : ℝ) + 1) / (6 : ℝ) ≤
        ((Set.range octahedronPt).ncard : ℝ) := by
    rw [hnc6]
    norm_num
  have hK0 : lrsRatio α 0 = -1 := by
    rw [lrsRatio_two_zero]
    simp [α]
    norm_num
  have hK1 : lrsRatio α 1 = 2 := by
    rw [lrsRatio_two_one]
    simp [α]
    norm_num
  exact ⟨Set.range octahedronPt, α, hrange, hds, hnc6, hsq, hα_inj, hα_range, hcard, hK0, hK1,
    Set.isIntegral_and_natDegree_minpoly_lrsRatio (by decide) hds hα_inj hα_range (by decide) hcard⟩

private noncomputable def isoscelesPt (k : Fin 3) : EuclideanSpace ℝ (Fin 2) :=
  match k with
  | 0 => !₂[0, 0]
  | 1 => !₂[Real.sqrt 2, 0]
  | 2 => !₂[Real.sqrt 2 / 2, Real.sqrt (5 / 2 + Real.sqrt 5)]

private lemma minpoly_rat_of_sq_sub_sub {r : ℝ} (hr : r ^ 2 - r - 1 = 0) :
    IsIntegral ℤ r ∧ minpoly ℚ r = Polynomial.X ^ 2 - Polynomial.X - 1 ∧
      (minpoly ℚ r).natDegree = 2 := by
  have hint : IsIntegral ℤ r := by
    refine ⟨Polynomial.X ^ 2 - Polynomial.X - 1, ?_, ?_⟩
    · have hdeg : (Polynomial.X + 1 : Polynomial ℤ).degree <
          (Polynomial.X ^ 2 : Polynomial ℤ).degree := by
        compute_degree!
      simpa [sub_sub] using (Polynomial.monic_X_pow 2 (R := ℤ)).sub_of_left hdeg
    · simp only [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X,
        Polynomial.eval₂_one]
      exact hr
  let Q : Polynomial ℚ := Polynomial.X ^ 2 - Polynomial.X - 1
  have hQ_monic : Q.Monic := by
    have hdeg : (Polynomial.X + 1 : Polynomial ℚ).degree <
        (Polynomial.X ^ 2 : Polynomial ℚ).degree := by
      compute_degree!
    simpa [Q, sub_sub] using (Polynomial.monic_X_pow 2 (R := ℚ)).sub_of_left hdeg
  have hQ_deg : Q.natDegree = 2 := by
    dsimp only [Q]
    compute_degree!
  have hQ_irred : Irreducible Q := by
    refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot (by rw [hQ_deg]; simp) ?_
    intro q hq
    simp only [Q, Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_one] at hq
    have hsq : IsSquare ((5 : ℕ) : ℚ) := ⟨2 * q - 1, by push_cast; linarith⟩
    rw [Rat.isSquare_natCast_iff] at hsq
    obtain ⟨n, hn⟩ := hsq
    have hn' : n * n = 5 := hn.symm
    rcases lt_or_ge n 3 with hn3 | hn3
    · interval_cases n <;> simp_all
    · nlinarith
  have haev : Polynomial.aeval r Q = 0 := by
    simp only [Q, map_sub, map_pow, Polynomial.aeval_X, map_one]
    exact hr
  have hmin : minpoly ℚ r = Q :=
    (minpoly.eq_of_irreducible_of_monic hQ_irred haev hQ_monic).symm
  exact ⟨hint, hmin, by rw [hmin, hQ_deg]⟩

/-- Golden-ratio isosceles triangle witness in `EuclideanSpace ℝ (Fin 2)`: `3` points with
`D(X) = {2, 3 + √5}`, LRS ratios `(1 ± √5) / 2` both integral with minimal polynomial
`X² - X - 1` of degree `2`, `maxIntLrsDegree α = maxLrsDegree α = 2 > 1`, and
`3 < 4 + 5 / (2 - 1)`, jointly verifying all hypotheses of the improved degree bound. -/
theorem exists_isosceles_coro_imp_witness :
    ∃ (X : Set (EuclideanSpace ℝ (Fin 2))) (α : Fin 2 → ℝ),
      X = {!₂[0, 0], !₂[Real.sqrt 2, 0],
        !₂[Real.sqrt 2 / 2, Real.sqrt (5 / 2 + Real.sqrt 5)]} ∧
      X.IsDistanceSet 2 ∧ X.ncard = 3 ∧ X.sqDistances = {2, 3 + Real.sqrt 5} ∧
      Function.Injective α ∧ Set.range α = X.sqDistances ∧
      lrsRatio α 0 = (1 + Real.sqrt 5) / 2 ∧
      lrsRatio α 1 = (1 - Real.sqrt 5) / 2 ∧
      (∀ j : Fin 2, IsIntegral ℤ (lrsRatio α j) ∧
        minpoly ℚ (lrsRatio α j) = Polynomial.X ^ 2 - Polynomial.X - 1 ∧
        (minpoly ℚ (lrsRatio α j)).natDegree = 2) ∧
      1 < maxIntLrsDegree α ∧ maxIntLrsDegree α = 2 ∧ maxLrsDegree α = 2 ∧
      (X.ncard : ℝ) <
        ((2 + 2 - 1).choose (2 - 1) + (2 + 2 - 2).choose (2 - 2) : ℝ) +
          (((2 + 2 - 1).choose (2 - 1) + (2 + 2 - 2).choose (2 - 2) : ℝ) + 1) /
            ((maxIntLrsDegree α : ℝ) - 1) := by
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hsq_rad : Real.sqrt (5 / 2 + Real.sqrt 5) ^ 2 = 5 / 2 + Real.sqrt 5 :=
    Real.sq_sqrt (by linarith)
  have h01_d : dist (isoscelesPt 0) (isoscelesPt 1) ^ 2 = 2 := by
    rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp [isoscelesPt, hsq2]
  have h02_d : dist (isoscelesPt 0) (isoscelesPt 2) ^ 2 = 3 + Real.sqrt 5 := by
    rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp only [isoscelesPt, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, zero_sub,
      neg_sq]
    rw [div_pow, hsq2, hsq_rad]
    ring
  have h12_d : dist (isoscelesPt 1) (isoscelesPt 2) ^ 2 = 3 + Real.sqrt 5 := by
    rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp only [isoscelesPt, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show Real.sqrt 2 - Real.sqrt 2 / 2 = Real.sqrt 2 / 2 by ring, div_pow, hsq2, zero_sub,
      neg_sq, hsq_rad]
    ring
  have hinj : Function.Injective isoscelesPt := by
    intro a b hab
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hab
    fin_cases a <;> fin_cases b <;> simp [isoscelesPt] at h0 ⊢ <;> linarith
  have hdist : ∀ a b : Fin 3, a ≠ b →
      dist (isoscelesPt a) (isoscelesPt b) ^ 2 = 2 ∨
        dist (isoscelesPt a) (isoscelesPt b) ^ 2 = 3 + Real.sqrt 5 := by
    intro a b hab
    fin_cases a <;> fin_cases b
    · exact absurd rfl hab
    · exact Or.inl h01_d
    · exact Or.inr h02_d
    · left; rw [dist_comm]; exact h01_d
    · exact absurd rfl hab
    · exact Or.inr h12_d
    · right; rw [dist_comm]; exact h02_d
    · right; rw [dist_comm]; exact h12_d
    · exact absurd rfl hab
  have hab_ne : (2 : ℝ) ≠ 3 + Real.sqrt 5 := by linarith
  obtain ⟨hds, hsq, hnc⟩ := Set.isDistanceSet_two_of_range isoscelesPt hinj hab_ne hdist
    ⟨0, 1, by decide, h01_d⟩ ⟨0, 2, by decide, h02_d⟩
  have hrange : Set.range isoscelesPt =
      ({!₂[0, 0], !₂[Real.sqrt 2, 0],
        !₂[Real.sqrt 2 / 2, Real.sqrt (5 / 2 + Real.sqrt 5)]} :
        Set (EuclideanSpace ℝ (Fin 2))) := by
    ext x
    simp only [Set.mem_range, Fin.exists_fin_succ, Fin.isValue, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two, IsEmpty.exists_iff, or_false, Set.mem_insert_iff,
      Set.mem_singleton_iff, isoscelesPt]
    tauto
  let α : Fin 2 → ℝ := ![2, 3 + Real.sqrt 5]
  have hα_inj : Function.Injective α := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd hij hab_ne
    · exact absurd hij.symm hab_ne
    · rfl
  have hα_range : Set.range α = (Set.range isoscelesPt).sqDistances := by
    rw [hsq]
    ext r
    simp only [Set.mem_range, Fin.exists_fin_two, α, Matrix.cons_val_zero, Matrix.cons_val_one,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  have hK0 : lrsRatio α 0 = (1 + Real.sqrt 5) / 2 := by
    rw [lrsRatio_two_zero]
    simp only [α, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hd : 3 + Real.sqrt 5 - 2 ≠ 0 := by linarith
    rw [div_eq_div_iff hd (by norm_num)]
    nlinarith [hsq5]
  have hK1 : lrsRatio α 1 = (1 - Real.sqrt 5) / 2 := by
    rw [lrsRatio_two_one]
    simp only [α, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hd : 2 - (3 + Real.sqrt 5) ≠ 0 := by linarith
    rw [div_eq_div_iff hd (by norm_num)]
    nlinarith [hsq5]
  have hroot0 : lrsRatio α 0 ^ 2 - lrsRatio α 0 - 1 = 0 := by
    rw [hK0]
    nlinarith [hsq5]
  have hroot1 : lrsRatio α 1 ^ 2 - lrsRatio α 1 - 1 = 0 := by
    rw [hK1]
    nlinarith [hsq5]
  have hp0 := minpoly_rat_of_sq_sub_sub hroot0
  have hp1 := minpoly_rat_of_sq_sub_sub hroot1
  have hmin_all : ∀ j : Fin 2, IsIntegral ℤ (lrsRatio α j) ∧
      minpoly ℚ (lrsRatio α j) = Polynomial.X ^ 2 - Polynomial.X - 1 ∧
      (minpoly ℚ (lrsRatio α j)).natDegree = 2 := fun j ↦ by
    fin_cases j
    · exact hp0
    · exact hp1
  have hmax : maxLrsDegree α = 2 := by
    have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
    rw [maxLrsDegree_def, huniv, Finset.sup_insert, Finset.sup_singleton, hp0.2.2, hp1.2.2]
    rfl
  have hmax_int : maxIntLrsDegree α = 2 := by
    rw [maxIntLrsDegree_eq_maxLrsDegree (fun j ↦ (hmin_all j).1), hmax]
  have hlt : ((Set.range isoscelesPt).ncard : ℝ) <
      ((2 + 2 - 1).choose (2 - 1) + (2 + 2 - 2).choose (2 - 2) : ℝ) +
        (((2 + 2 - 1).choose (2 - 1) + (2 + 2 - 2).choose (2 - 2) : ℝ) + 1) /
          ((maxIntLrsDegree α : ℝ) - 1) :=
    Set.ncard_lt_of_isIntegral_lrsRatio (by decide) hds hα_inj hα_range
      (fun j ↦ (hmin_all j).1) (by omega)
  exact ⟨Set.range isoscelesPt, α, hrange, hds, by simpa using hnc, hsq, hα_inj, hα_range,
    hK0, hK1, hmin_all, by omega, hmax_int, hmax, hlt⟩

private noncomputable def exampleEqNoPt (k : Fin 4) : EuclideanSpace ℝ (Fin 2) :=
  match k with
  | 0 => !₂[0, 0]
  | 1 => !₂[1, 0]
  | 2 => !₂[-Real.sqrt 3 / 2, 1 / 2]
  | 3 => !₂[-Real.sqrt 3 / 2, -1 / 2]

/-- Modular non-integrality witness in `EuclideanSpace ℝ (Fin 2)`: the `4`-point configuration
with squared distances `{1, 2 + √3}` in `ℚ(√3)` where `1 ≡ 2 + √3 (mod (2, √3 - 1))`, jointly
verifying all hypotheses of the modular non-integrality theorem and deriving
`¬ IsIntegral ℤ (lrsRatio α j)` for both `j : Fin 2`. -/
theorem exists_example_eq_no_witness :
    ∃ (X : Set (EuclideanSpace ℝ (Fin 2))) (α : Fin 2 → ℝ)
      (K : Type) (_ : Field K) (_ : NumberField K) (ι : K →+* ℂ)
      (p : Ideal (𝓞 K)) (_ : p.IsPrime) (a : Fin 2 → 𝓞 K),
      X = {!₂[0, 0], !₂[1, 0], !₂[-Real.sqrt 3 / 2, 1 / 2],
        !₂[-Real.sqrt 3 / 2, -1 / 2]} ∧
      X.IsDistanceSet 2 ∧ X.ncard = 4 ∧ X.sqDistances = {1, 2 + Real.sqrt 3} ∧
      Function.Injective α ∧ Set.range α = X.sqDistances ∧
      (∀ k : Fin 2, ι (algebraMap (𝓞 K) K (a k)) = (α k : ℂ)) ∧
      (∀ k : Fin 2, a k ∉ p) ∧
      Ideal.Quotient.mk p (a 0) = Ideal.Quotient.mk p (a 1) ∧
      (∀ j : Fin 2, ¬ IsIntegral ℤ (lrsRatio α j)) := by
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hinj : Function.Injective exampleEqNoPt := by
    intro a b hab
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hab
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hab
    fin_cases a <;> fin_cases b <;> simp [exampleEqNoPt] at h0 h1 ⊢ <;> linarith
  have hdist : ∀ a b : Fin 4, a ≠ b →
      dist (exampleEqNoPt a) (exampleEqNoPt b) ^ 2 = 1 ∨
        dist (exampleEqNoPt a) (exampleEqNoPt b) ^ 2 = 2 + Real.sqrt 3 := by
    intro a b hab
    rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    fin_cases a <;> fin_cases b <;>
      solve
      | exact absurd rfl hab
      | (left; simp only [exampleEqNoPt, PiLp.sub_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one]; nlinarith [hsq3])
      | (right; simp only [exampleEqNoPt, PiLp.sub_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one]; nlinarith [hsq3])
  have h1 : ∃ a b : Fin 4, a ≠ b ∧ dist (exampleEqNoPt a) (exampleEqNoPt b) ^ 2 = 1 :=
    ⟨0, 1, by decide, by
      rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp [exampleEqNoPt]⟩
  have h2 : ∃ a b : Fin 4, a ≠ b ∧
      dist (exampleEqNoPt a) (exampleEqNoPt b) ^ 2 = 2 + Real.sqrt 3 :=
    ⟨1, 2, by decide, by
      rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp [exampleEqNoPt]
      nlinarith [hsq3]⟩
  have hab_ne : (1 : ℝ) ≠ 2 + Real.sqrt 3 := by linarith
  obtain ⟨hds, hsq, hnc⟩ :=
    Set.isDistanceSet_two_of_range exampleEqNoPt hinj hab_ne hdist h1 h2
  have hrange : Set.range exampleEqNoPt =
      ({!₂[0, 0], !₂[1, 0], !₂[-Real.sqrt 3 / 2, 1 / 2],
        !₂[-Real.sqrt 3 / 2, -1 / 2]} : Set (EuclideanSpace ℝ (Fin 2))) := by
    ext x
    simp only [Set.mem_range, Fin.exists_fin_succ, Fin.isValue, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two, Fin.reduceSucc, IsEmpty.exists_iff, or_false, Set.mem_insert_iff,
      Set.mem_singleton_iff, exampleEqNoPt]
    tauto
  let α : Fin 2 → ℝ := ![1, 2 + Real.sqrt 3]
  have hα_inj : Function.Injective α := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd hij hab_ne
    · exact absurd hij.symm hab_ne
    · rfl
  have hα_range : Set.range α = (Set.range exampleEqNoPt).sqDistances := by
    rw [hsq]
    ext r
    simp only [Set.mem_range, Fin.exists_fin_two, α, Matrix.cons_val_zero, Matrix.cons_val_one,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  let K := QuadraticAlgebra ℚ ((3 : ℤ) : ℚ) 0
  have : Fact (∀ r : ℚ, r ^ 2 ≠ ((3 : ℤ) : ℚ) + 0 * r) := ⟨fun r hr ↦
    TauCeti.NumberField.not_isSquare_three_rat
      ⟨r, by simp only [zero_mul, add_zero] at hr; rw [← hr, sq]⟩⟩
  have hnsq_int : Fact (¬ IsSquare (3 : ℤ)) :=
    ⟨fun h ↦ TauCeti.NumberField.not_isSquare_three_rat (by exact_mod_cast h)⟩
  let θ : 𝓞 K :=
    NumberField.integralSqrt (QuadraticAlgebra.omega_sq_eq_algebraMap_int (d := 3))
  let p : Ideal (𝓞 K) := Ideal.span {2, θ - 1}
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hp_max : p.IsMaximal :=
    QuadraticAlgebra.isMaximal_span_natCast_integralSqrt_sub (d := 3) (p := 2) (r := 1)
      Int.prime_three.squarefree (by decide) (by norm_num)
  have hp_prime : p.IsPrime := hp_max.isPrime
  let ι : K →+* ℂ := (QuadraticAlgebra.sqrtEmbedding (3 : ℚ)).toRingHom
  let a : Fin 2 → 𝓞 K := ![1, 2 + θ]
  have ha : ∀ k : Fin 2, ι (algebraMap (𝓞 K) K (a k)) = (α k : ℂ) := fun k ↦ by
    fin_cases k
    · simp [a, α, ι]
    · simp only [Fin.mk_one, a, α, Matrix.cons_val_one, Matrix.cons_val_zero, map_add, map_ofNat]
      have hθ : ι (algebraMap (𝓞 K) K θ) = (Real.sqrt 3 : ℂ) := by
        simp only [θ, NumberField.algebraMap_integralSqrt]
        change QuadraticAlgebra.sqrtEmbedding (3 : ℚ) QuadraticAlgebra.omega = (Real.sqrt 3 : ℂ)
        rw [QuadraticAlgebra.sqrtEmbedding_omega,
          QuadraticAlgebra.sqrtRadicand_of_nonneg (by norm_num)]
        simp
      rw [hθ]
      push_cast
      ring
  have hcongr : Ideal.Quotient.mk p (a 0) = Ideal.Quotient.mk p (a 1) := by
    rw [Ideal.Quotient.eq]
    simp only [a, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hmem : (1 : 𝓞 K) - (2 + θ) = -(2 : 𝓞 K) + -(θ - 1) := by ring
    rw [hmem]
    exact add_mem (neg_mem (Ideal.subset_span (by simp))) (neg_mem (Ideal.subset_span (by simp)))
  have ha_ne : ∀ k : Fin 2, a k ∉ p := fun k ↦ by
    fin_cases k
    · simpa [a] using hp_prime.one_notMem
    · intro hmem
      have h0_mem : a 0 ∈ p := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, hcongr, Ideal.Quotient.eq_zero_iff_mem]
        exact hmem
      exact hp_prime.one_notMem (by simpa [a] using h0_mem)
  have hnot_int : ∀ j : Fin 2, ¬ IsIntegral ℤ (lrsRatio α j) := fun j ↦ by
    fin_cases j
    · exact (not_isIntegral_lrsRatio_of_mod_prime ι p hα_inj a ha ha_ne
        (by decide : (1 : Fin 2) ≠ 0) hcongr.symm).1
    · exact (not_isIntegral_lrsRatio_of_mod_prime ι p hα_inj a ha ha_ne
        (by decide : (0 : Fin 2) ≠ 1) hcongr).1
  exact ⟨Set.range exampleEqNoPt, α, K, inferInstance, inferInstance, ι, p, hp_prime, a,
    hrange, hds, by simpa using hnc, hsq, hα_inj, hα_range, ha, ha_ne, hcongr, hnot_int⟩

end EuclideanSpace

end Papers.arxiv_2203_04492

