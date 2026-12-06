module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melvyn B. Nathanson, "The Muirhead-Rado
   inequality, 2: Symmetric means and inequalities", arXiv:2201.01270,
   https://arxiv.org/abs/2201.01270. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Papers.arxiv_2201_01270.SymmetricMean

import Mathlib.Analysis.MeanInequalities
import Papers.arxiv_2201_01270.Muirhead
import Papers.arxiv_2201_01270.SimpleInequality

/-!
# Worked Symmetric Mean Examples and Muirhead Exercises

This module formalizes the concrete subgroup symmetric mean examples from Section 2 and the
exercises at the end of Section 3 of Melvyn B. Nathanson, *The Muirhead-Rado inequality, 2:
Symmetric means and inequalities* (`arXiv:2201.01270`), under standard Lean axioms. We establish
closed-form expansions and strict inequalities for symmetric monomial means over $S_2$, $S_3$, the
alternating cyclic subgroup $A_3 = \langle (1, 2, 3) \rangle \le S_3$, and the two-element
transposition subgroup $\{e, (1, 2)\} \le S_4$; coordinate and two-factor monomial symmetrizations
in both normalized mean and unnormalized permutation-sum form; two- and three-variable Muirhead and
weighted arithmetic-geometric mean inequalities; non-comparability of homogeneous multivariate
polynomials of distinct degrees on the nonnegative octant; the direct two-variable
additive-multiplicative majorization inequality; and Schur's inequality.

## Main declarations

* `Papers.arxiv_2201_01270.symMeanMonomial_fin2_seven_three_gt_six_four`,
  `Papers.arxiv_2201_01270.symMeanMonomial_fin3_six_five_four`,
  `Papers.arxiv_2201_01270.symMeanMonomial_fin3_cyclic_six_five_four`,
  `Papers.arxiv_2201_01270.symMeanMonomial_fin4_swap_seven_three_two_one`,
  `Papers.arxiv_2201_01270.symMeanMonomial_fin4_swap_six_four_two_one`,
  `Papers.arxiv_2201_01270.symMeanMonomial_fin4_swap_diff_pos`: worked monomial $G$-symmetric
  means and strict differences on $S_2$, $S_3$, $\langle (1, 2, 3) \rangle \le S_3$, and
  $\langle (1, 2) \rangle \le S_4$.
* `Papers.arxiv_2201_01270.symMean_top_coord`,
  `Papers.arxiv_2201_01270.sum_perm_coord`,
  `Papers.arxiv_2201_01270.symMean_fin2_coord_zero`,
  `Papers.arxiv_2201_01270.sum_perm_fin2_coord_zero`,
  `Papers.arxiv_2201_01270.symMean_fin2_coord_zero_not_sum_counterexample`,
  `Papers.arxiv_2201_01270.symMean_fin3_coord_zero`,
  `Papers.arxiv_2201_01270.sum_perm_fin3_coord_zero`,
  `Papers.arxiv_2201_01270.symMean_fin3_coord_zero_not_two_sum_counterexample`,
  `Papers.arxiv_2201_01270.symMean_fin5_coord_three`,
  `Papers.arxiv_2201_01270.sum_perm_fin5_coord_three`,
  `Papers.arxiv_2201_01270.sum_perm_fin2_pow_five_seven`,
  `Papers.arxiv_2201_01270.symMean_fin2_pow_five_seven`,
  `Papers.arxiv_2201_01270.sum_perm_fin3_pow_five_seven`,
  `Papers.arxiv_2201_01270.symMean_fin3_pow_five_seven`,
  `Papers.arxiv_2201_01270.sum_perm_fin4_pow_five_seven`,
  `Papers.arxiv_2201_01270.symMean_fin4_pow_five_seven`: normalized $S_n$-symmetric means,
  unnormalized $S_n$-sums, and normalization counterexamples for single-coordinate functions and
  $x_1^5 x_2^7$ on two to five variables.
* `Papers.arxiv_2201_01270.pow_three_two_lt_pow_five`,
  `Papers.arxiv_2201_01270.pow_three_two_le_weighted_pow_five`,
  `Papers.arxiv_2201_01270.pow_three_two_lt_pow_four_one_zero_counterexample`,
  `Papers.arxiv_2201_01270.pow_three_two_lt_pow_four_one`,
  `Papers.arxiv_2201_01270.pow_three_two_le_pow_four_one`,
  `Papers.arxiv_2201_01270.rpow_two_thirds_sym_lt_add`,
  `Papers.arxiv_2201_01270.pow_two_one_lt_pow_three`,
  `Papers.arxiv_2201_01270.exer6_literal_counterexample`,
  `Papers.arxiv_2201_01270.rpow_three_var_muirhead_le`: low-degree two- and three-variable
  Muirhead and arithmetic-geometric mean inequalities together with boundary/homogeneity
  counterexamples.
* `Papers.arxiv_2201_01270.ComparableOnNonneg`,
  `Papers.arxiv_2201_01270.MutuallyComparableOnNonneg`,
  `Papers.arxiv_2201_01270.mvPolynomial_eval_one_eq_sum_coeff`,
  `Papers.arxiv_2201_01270.mvPolynomial_eval_const_of_isHomogeneous`,
  `Papers.arxiv_2201_01270.homogeneous_comparable_opposite_sign_counterexample`,
  `Papers.arxiv_2201_01270.not_comparableOnNonneg_of_isHomogeneous_same_sign`,
  `Papers.arxiv_2201_01270.not_comparableOnNonneg_of_isHomogeneous_nonneg_coeff`: pointwise
  comparability on $\mathbb{R}^n_{\ge 0}$ and non-comparability of homogeneous polynomials of
  distinct degrees whose coefficient sums have the same nonzero sign.
* `Papers.arxiv_2201_01270.exer9_unrestricted_counterexample`,
  `Papers.arxiv_2201_01270.add_le_add_of_le_of_mul_le`,
  `Papers.arxiv_2201_01270.schur_hint_parts`,
  `Papers.arxiv_2201_01270.schur_inequality`,
  `Papers.arxiv_2201_01270.schur_inequality_of_nonneg`: direct two-variable
  additive-multiplicative majorization inequality (with counterexample without $\beta_2 \le
  \beta_1$) and Schur's inequality.

## Source correspondence

Read against Melvyn B. Nathanson, *The Muirhead-Rado inequality, 2: Symmetric means and
inequalities*, `arXiv:2201.01270` (`main.tex`):

* Section 2, worked concrete examples (`main.tex:494–560`):
  `symMeanMonomial_fin2_seven_three_gt_six_four` (`main.tex:494–511`),
  `symMeanMonomial_fin3_six_five_four` and `symMeanMonomial_fin3_cyclic_six_five_four`
  (`main.tex:516–533`), `symMeanMonomial_fin4_swap_seven_three_two_one`,
  `symMeanMonomial_fin4_swap_six_four_two_one`, and `symMeanMonomial_fin4_swap_diff_pos`
  (`main.tex:537–559`).
* Section 3, Exercise 1 (`main.tex:1114–1134`): `symMean_top_coord`, `sum_perm_coord`,
  `symMean_fin2_coord_zero`, `sum_perm_fin2_coord_zero`,
  `symMean_fin2_coord_zero_not_sum_counterexample`, `symMean_fin3_coord_zero`,
  `sum_perm_fin3_coord_zero`, `symMean_fin3_coord_zero_not_two_sum_counterexample`.
* Section 3, Exercise 2 (`main.tex:1136–1163`): `symMean_fin5_coord_three`,
  `sum_perm_fin5_coord_three`, `sum_perm_fin2_pow_five_seven`, `symMean_fin2_pow_five_seven`,
  `sum_perm_fin3_pow_five_seven`, `symMean_fin3_pow_five_seven`, `sum_perm_fin4_pow_five_seven`,
  `symMean_fin4_pow_five_seven`.
* Section 3, Exercise 3 (, `main.tex:1167–1188`):
  `pow_three_two_lt_pow_five`, `pow_three_two_le_weighted_pow_five`.
* Section 3, Exercise 4 (, `main.tex:1191–1195`):
  `pow_three_two_lt_pow_four_one_zero_counterexample`, `pow_three_two_lt_pow_four_one`,
  `pow_three_two_le_pow_four_one`.
* Section 3, Exercise 5 (`main.tex:1197–1211`): `rpow_two_thirds_sym_lt_add`,
  `pow_two_one_lt_pow_three`.
* Section 3, Exercise 6 (`main.tex:1214–1218`): `exer6_literal_counterexample`,
  `rpow_three_var_muirhead_le`.
* Section 3, Exercise 7 (`main.tex:1221–1226`): formalized as
  `Papers.arxiv_2201_01270.symMeanMonomial_const` in `Papers/arxiv_2201_01270/SymmetricMean.lean`.
* Section 3, Exercise 8 (`main.tex:1229–1238`): `ComparableOnNonneg`, `MutuallyComparableOnNonneg`,
  `mvPolynomial_eval_one_eq_sum_coeff`, `mvPolynomial_eval_const_of_isHomogeneous`,
  `homogeneous_comparable_opposite_sign_counterexample`,
  `not_comparableOnNonneg_of_isHomogeneous_same_sign`,
  `not_comparableOnNonneg_of_isHomogeneous_nonneg_coeff`.
* Section 3, Exercise 9 (`main.tex:1242–1250`): `exer9_unrestricted_counterexample`,
  `add_le_add_of_le_of_mul_le`.
* Section 3, Exercise 10 (`main.tex:1253–1264`): `schur_hint_parts`, `schur_inequality`,
  `schur_inequality_of_nonneg` (generalized from $r > 0$ to $r \ge 0$).

## Formalization Notes

* In Section 2 (`main.tex:500–501`), the second exponent vector is printed as
  $\mathbf{b} = \binom{6}{3}$ immediately before $\mathbf{x}^{\mathbf{b}} = x_1^6 x_2^4$ and
  $[\mathbf{x}^{\mathbf{b}}]_{S_2} = \frac{1}{2}(x_1^6 x_2^4 + x_1^4 x_2^6)$;
  `symMeanMonomial_fin2_seven_three_gt_six_four` uses the intended vector $(6, 4)$.
* In Section 3, Exercises 1–2 (`main.tex:1117–1162`), $[f]$ denotes the unnormalized permutation
  sum $\sum_{\sigma \in S_n} \sigma f$ rather than the normalized $S_n$-symmetric mean
  $\frac{1}{n!} \sum_{\sigma \in S_n} \sigma f$ defined in Section 2 (`main.tex:403, 416`); under
  the normalized definition, $[f](1, 1) = 1 \neq 2$ for $f(x_1, x_2) = x_1$
  (`symMean_fin2_coord_zero_not_sum_counterexample`) and $[f](1, 1, 1) = 1 \neq 6$ for
  $f(x_1, x_2, x_3) = x_1$ (`symMean_fin3_coord_zero_not_two_sum_counterexample`). Both the
  normalized `symMean ⊤` formulas and the unnormalized `Equiv.Perm (Fin n)` sum identities are
  provided here.
* In Section 3, Exercise 4 (`main.tex:1192–1195`), the strict inequality
  $x^3 y^2 + x^2 y^3 < x^4 y + x y^4$ is stated under $0 \le x < y$; at $x = 0, y = 1$, both sides
  vanish (`pow_three_two_lt_pow_four_one_zero_counterexample`). The strict inequality holds for
  $0 < x < y$ (`pow_three_two_lt_pow_four_one`), and the non-strict inequality holds for all
  $x, y \ge 0$ (`pow_three_two_le_pow_four_one`).
* In Section 3, Exercise 6 (`main.tex:1215–1218`), the inequality
  $x^{r+s}(y^s + z^s) + y^{r+s}(x^s + z^s) + z^{r+s}(x^s + y^s) \le x^{2r+s} + y^{2r+s} + z^{2r+s}$
  is stated for $r, s \ge 0$ and $x, y, z > 0$; at $r = 1, s = 1, x = 1, y = 2, z = 3$ (and at
  $x = y = z = 1$ for every $r, s \ge 0$), the left-hand side exceeds the right-hand side because
  the left-hand side sums six monomials of total degree $r + 2s$ whereas the right-hand side sums
  three powers of degree $2r + s$ without the factor of $2$ (`exer6_literal_counterexample`). The
  repaired homogeneous inequality with exponent $r + 2s$ and factor $2$ follows from Muirhead's
  inequality applied to $(r + s, s, 0) \preceq (r + 2s, 0, 0)$ (`rpow_three_var_muirhead_le`).
* In Section 3, Exercise 8 (`main.tex:1230–1238`), non-comparability on $\mathbb{R}^n_{\ge 0}$ is
  stated for arbitrary homogeneous polynomials $f, g$ of distinct degrees $k \neq \ell$ with
  unequal coefficient sums $\sum_I r_I \neq \sum_J s_J$. Without requiring those coefficient sums to
  have the same nonzero sign, nonzero homogeneous polynomials such as $f(x_1, x_2) = -x_1 - x_2$
  and $g(x_1, x_2) = x_1^2 + x_2^2$ satisfy $f(a) \le 0 \le g(a)$ for all $a \in \mathbb{R}^2_{\ge
  0}$ (`homogeneous_comparable_opposite_sign_counterexample`). Whenever the coefficient sums at
  $(1, \ldots, 1)$ have the same nonzero sign ($f(1, \ldots, 1) \cdot g(1, \ldots, 1) > 0$, in
  particular for nonzero homogeneous polynomials with nonnegative coefficients), neither $f \le g$
  nor $g \le f$ holds on $\mathbb{R}^n_{\ge 0}$, even when the coefficient sums coincide
  (`not_comparableOnNonneg_of_isHomogeneous_same_sign`,
  `not_comparableOnNonneg_of_isHomogeneous_nonneg_coeff`).
* In Section 3, Exercise 9 (`main.tex:1243–1250`), $\beta_1 + \beta_2 \le \alpha_1 + \alpha_2$ is
  stated under $0 < \beta_1 \le \alpha_1$ and $0 < \beta_1 \beta_2 \le \alpha_1 \alpha_2$ without
  assuming $\beta_2 \le \beta_1$; at $(\alpha_1, \alpha_2) = (4, 3)$ and
  $(\beta_1, \beta_2) = (1, 11)$, all stated hypotheses hold while
  $\beta_1 + \beta_2 = 12 > 7 = \alpha_1 + \alpha_2$ (`exer9_unrestricted_counterexample`). With
  $\beta_2 \le \beta_1$, the inequality holds (`add_le_add_of_le_of_mul_le`).
-/

public section

open Finset Function

namespace Papers.arxiv_2201_01270

/-! ### 1. Worked subgroup symmetric monomial means -/

private lemma symMeanMonomial_of_carrier_eq_finset {n : ℕ}
    {G : Subgroup (Equiv.Perm (Fin n))} {S : Finset (Equiv.Perm (Fin n))}
    (hGS : ∀ σ : Equiv.Perm (Fin n), σ ∈ G ↔ σ ∈ S) (a x : Fin n → ℝ) :
    symMeanMonomial G a x =
      (S.card : ℝ)⁻¹ * ∑ σ ∈ S, ∏ i, x (σ i) ^ a i := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  rw [symMeanMonomial_eq_sum_fintype]
  let e : G ≃ {σ // σ ∈ S} :=
    { toFun := fun σ ↦ ⟨σ.1, (hGS σ.1).mp σ.2⟩
      invFun := fun σ ↦ ⟨σ.1, (hGS σ.1).mpr σ.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hcard : Fintype.card G = S.card :=
    (Fintype.card_congr e).trans (Fintype.card_coe S)
  have hsum : (∑ σ : G, ∏ i, x ((σ : Equiv.Perm (Fin n)) i) ^ a i) =
      ∑ σ ∈ S, ∏ i, x (σ i) ^ a i :=
    (Equiv.sum_comp e (fun τ : {σ // σ ∈ S} ↦ ∏ i, x (τ.1 i) ^ a i)).trans
      (Finset.sum_coe_sort S (fun σ ↦ ∏ i, x (σ i) ^ a i))
  rw [hcard, hsum]

private lemma sum_perm_fin3_eq (F : Equiv.Perm (Fin 3) → ℝ) :
    ∑ σ : Equiv.Perm (Fin 3), F σ =
      F 1 + F (Equiv.swap 1 2) + F (Equiv.swap 0 1) + F (Equiv.swap 0 2) +
        F (finRotate 3) + F ((finRotate 3) ^ 2) := by
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 3))) =
      {1, Equiv.swap 1 2, Equiv.swap 0 1, Equiv.swap 0 2,
        finRotate 3, (finRotate 3) ^ 2} := by
    decide
  rw [huniv]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  ring

private lemma symMeanMonomial_fin3_top_apply (a₀ a₁ a₂ : ℝ) (x : Fin 3 → ℝ) :
    symMeanMonomial ⊤ ![a₀, a₁, a₂] x =
      (x 0 ^ a₀ * x 1 ^ a₁ * x 2 ^ a₂ + x 0 ^ a₀ * x 2 ^ a₁ * x 1 ^ a₂ +
        x 1 ^ a₀ * x 0 ^ a₁ * x 2 ^ a₂ + x 2 ^ a₀ * x 1 ^ a₁ * x 0 ^ a₂ +
        x 1 ^ a₀ * x 2 ^ a₁ * x 0 ^ a₂ + x 2 ^ a₀ * x 0 ^ a₁ * x 1 ^ a₂) / 6 := by
  rw [symMeanMonomial_top_apply, sum_perm_fin3_eq]
  have hfac : ((3 : ℕ).factorial : ℝ) = 6 := by norm_num
  have ha2 : ![a₀, a₁, a₂] 2 = a₂ := rfl
  have hr0 : finRotate 3 0 = 1 := by decide
  have hr1 : finRotate 3 1 = 2 := by decide
  have hr2 : finRotate 3 2 = 0 := by decide
  have hs0 : ((finRotate 3) ^ 2) 0 = 2 := by decide
  have hs1 : ((finRotate 3) ^ 2) 1 = 0 := by decide
  have hs2 : ((finRotate 3) ^ 2) 2 = 1 := by decide
  have hsw12_0 : Equiv.swap (1 : Fin 3) 2 0 = 0 := by decide
  have hsw01_2 : Equiv.swap (0 : Fin 3) 1 2 = 2 := by decide
  have hsw02_1 : Equiv.swap (0 : Fin 3) 2 1 = 1 := by decide
  rw [hfac]
  simp only [Fin.prod_univ_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, ha2,
    Equiv.Perm.coe_one, id_eq, Equiv.swap_apply_left, Equiv.swap_apply_right,
    hsw12_0, hsw01_2, hsw02_1, hr0, hr1, hr2, hs0, hs1, hs2]
  ring

private lemma mem_closure_finRotate3_iff (σ : Equiv.Perm (Fin 3)) :
    σ ∈ Subgroup.closure ({finRotate 3} : Set (Equiv.Perm (Fin 3))) ↔
      σ ∈ ({1, finRotate 3, (finRotate 3) ^ 2} : Finset (Equiv.Perm (Fin 3))) := by
  let H : Subgroup (Equiv.Perm (Fin 3)) :=
    { carrier := {τ | τ = 1 ∨ τ = finRotate 3 ∨ τ = (finRotate 3) ^ 2}
      mul_mem' := by rintro a b (rfl | rfl | rfl) (rfl | rfl | rfl) <;> decide
      one_mem' := Or.inl rfl
      inv_mem' := by rintro a (rfl | rfl | rfl) <;> decide }
  have hGH : Subgroup.closure ({finRotate 3} : Set (Equiv.Perm (Fin 3))) = H := by
    refine le_antisymm ?_ ?_
    · rw [Subgroup.closure_le, Set.singleton_subset_iff]
      exact Or.inr (Or.inl rfl)
    · rintro τ (rfl | rfl | rfl)
      · exact Subgroup.one_mem _
      · exact Subgroup.subset_closure (Set.mem_singleton _)
      · exact pow_mem (Subgroup.subset_closure (Set.mem_singleton _)) 2
  rw [hGH]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rfl

private lemma mem_closure_swap01_fin4_iff (σ : Equiv.Perm (Fin 4)) :
    σ ∈ Subgroup.closure ({Equiv.swap (0 : Fin 4) 1} : Set (Equiv.Perm (Fin 4))) ↔
      σ ∈ ({1, Equiv.swap (0 : Fin 4) 1} : Finset (Equiv.Perm (Fin 4))) := by
  let s : Equiv.Perm (Fin 4) := Equiv.swap 0 1
  let H : Subgroup (Equiv.Perm (Fin 4)) :=
    { carrier := {τ | τ = 1 ∨ τ = s}
      mul_mem' := by
        rintro a b (rfl | rfl) (rfl | rfl)
        · exact Or.inl (mul_one 1)
        · exact Or.inr (one_mul s)
        · exact Or.inr (mul_one s)
        · exact Or.inl (Equiv.swap_mul_self 0 1)
      one_mem' := Or.inl rfl
      inv_mem' := by
        rintro a (rfl | rfl)
        · exact Or.inl inv_one
        · exact Or.inr (Equiv.swap_inv 0 1) }
  have hGH : Subgroup.closure ({s} : Set (Equiv.Perm (Fin 4))) = H := by
    refine le_antisymm ?_ ?_
    · rw [Subgroup.closure_le, Set.singleton_subset_iff]
      exact Or.inr rfl
    · rintro τ (rfl | rfl)
      · exact Subgroup.one_mem _
      · exact Subgroup.subset_closure (Set.mem_singleton _)
  change σ ∈ Subgroup.closure ({s} : Set (Equiv.Perm (Fin 4))) ↔ σ ∈ ({1, s} : Finset _)
  rw [hGH]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rfl

private lemma symMeanMonomial_fin4_swap_apply (a₀ a₁ a₂ a₃ : ℝ) (x : Fin 4 → ℝ) :
    symMeanMonomial (Subgroup.closure {Equiv.swap (0 : Fin 4) 1}) ![a₀, a₁, a₂, a₃] x =
      ((x 0 ^ a₀ * x 1 ^ a₁ + x 1 ^ a₀ * x 0 ^ a₁) * x 2 ^ a₂ * x 3 ^ a₃) / 2 := by
  rw [symMeanMonomial_of_carrier_eq_finset mem_closure_swap01_fin4_iff]
  have hne : (1 : Equiv.Perm (Fin 4)) ≠ Equiv.swap 0 1 := by decide
  rw [Finset.card_pair hne, Finset.sum_pair hne]
  have ha2 : ![a₀, a₁, a₂, a₃] 2 = a₂ := rfl
  have ha3 : ![a₀, a₁, a₂, a₃] 3 = a₃ := rfl
  have hs2 : Equiv.swap (0 : Fin 4) 1 2 = 2 := by decide
  have hs3 : Equiv.swap (0 : Fin 4) 1 3 = 3 := by decide
  simp only [Fin.prod_univ_four, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, ha2, ha3,
    Equiv.Perm.coe_one, id_eq, Equiv.swap_apply_left, Equiv.swap_apply_right, hs2, hs3,
    Nat.cast_ofNat]
  ring

/-- Explicit formulas and strict comparison for the `S_2`-symmetric monomial means at exponents
`![7, 3]` and `![6, 4]` on distinct positive coordinates `x ∈ posOctant 2` (`x 0 ≠ x 1`). -/
theorem symMeanMonomial_fin2_seven_three_gt_six_four {x : Fin 2 → ℝ}
    (hx : x ∈ posOctant 2) (hne : x 0 ≠ x 1) :
    symMeanMonomial ⊤ ![(7 : ℝ), 3] x = (x 0 ^ 7 * x 1 ^ 3 + x 0 ^ 3 * x 1 ^ 7) / 2 ∧
    symMeanMonomial ⊤ ![(6 : ℝ), 4] x = (x 0 ^ 6 * x 1 ^ 4 + x 0 ^ 4 * x 1 ^ 6) / 2 ∧
    symMeanMonomial ⊤ ![(6 : ℝ), 4] x < symMeanMonomial ⊤ ![(7 : ℝ), 3] x := by
  have h73 : symMeanMonomial ⊤ ![(7 : ℝ), 3] x =
      (x 0 ^ 7 * x 1 ^ 3 + x 0 ^ 3 * x 1 ^ 7) / 2 := by
    rw [symMeanMonomial_fin2_top_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_cast
  have h64 : symMeanMonomial ⊤ ![(6 : ℝ), 4] x =
      (x 0 ^ 6 * x 1 ^ 4 + x 0 ^ 4 * x 1 ^ 6) / 2 := by
    rw [symMeanMonomial_fin2_top_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_cast
  refine ⟨h73, h64, ?_⟩
  rw [h64, h73]
  have hprod : 0 < x 0 * x 1 :=
    mul_pos (mem_posOctant_iff.mp hx 0) (mem_posOctant_iff.mp hx 1)
  linarith [pow_six_four_lt_pow_seven_three hprod hne]

/-- Explicit six-term expansion of the `S_3`-symmetric monomial mean at exponent vector
`![6, 5, 4]`. -/
theorem symMeanMonomial_fin3_six_five_four (x : Fin 3 → ℝ) :
    symMeanMonomial ⊤ ![(6 : ℝ), 5, 4] x =
      (x 0 ^ 4 * x 1 ^ 5 * x 2 ^ 6 + x 0 ^ 4 * x 1 ^ 6 * x 2 ^ 5 +
        x 0 ^ 5 * x 1 ^ 6 * x 2 ^ 4 + x 0 ^ 5 * x 1 ^ 4 * x 2 ^ 6 +
        x 0 ^ 6 * x 1 ^ 4 * x 2 ^ 5 + x 0 ^ 6 * x 1 ^ 5 * x 2 ^ 4) / 6 := by
  rw [symMeanMonomial_fin3_top_apply]
  norm_cast
  ring

/-- Explicit three-term expansion of the cyclic `A_3`-symmetric monomial mean (`G = Subgroup.closure
{finRotate 3}`) at exponent vector `![6, 5, 4]`. -/
theorem symMeanMonomial_fin3_cyclic_six_five_four (x : Fin 3 → ℝ) :
    symMeanMonomial (Subgroup.closure {finRotate 3}) ![(6 : ℝ), 5, 4] x =
      (x 0 ^ 6 * x 1 ^ 5 * x 2 ^ 4 + x 0 ^ 5 * x 1 ^ 4 * x 2 ^ 6 +
        x 0 ^ 4 * x 1 ^ 6 * x 2 ^ 5) / 3 := by
  rw [symMeanMonomial_of_carrier_eq_finset mem_closure_finRotate3_iff]
  have hcard : ({1, finRotate 3, (finRotate 3) ^ 2} : Finset (Equiv.Perm (Fin 3))).card = 3 := by
    decide
  rw [hcard]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  have ha2 : ![(6 : ℝ), 5, 4] 2 = 4 := rfl
  have hr0 : finRotate 3 0 = 1 := by decide
  have hr1 : finRotate 3 1 = 2 := by decide
  have hr2 : finRotate 3 2 = 0 := by decide
  have hs0 : ((finRotate 3) ^ 2) 0 = 2 := by decide
  have hs1 : ((finRotate 3) ^ 2) 1 = 0 := by decide
  have hs2 : ((finRotate 3) ^ 2) 2 = 1 := by decide
  simp only [Fin.prod_univ_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, ha2,
    Equiv.Perm.coe_one, id_eq, hr0, hr1, hr2, hs0, hs1, hs2, Nat.cast_ofNat]
  norm_cast
  ring

/-- Explicit expansion of the `{1, swap 0 1}`-symmetric monomial mean on `Fin 4` at exponent vector
`![7, 3, 2, 1]`. -/
theorem symMeanMonomial_fin4_swap_seven_three_two_one (x : Fin 4 → ℝ) :
    symMeanMonomial (Subgroup.closure {Equiv.swap (0 : Fin 4) 1}) ![(7 : ℝ), 3, 2, 1] x =
      ((x 0 ^ 7 * x 1 ^ 3 + x 0 ^ 3 * x 1 ^ 7) * x 2 ^ 2 * x 3) / 2 := by
  rw [symMeanMonomial_fin4_swap_apply, Real.rpow_one]
  norm_cast
  ring

/-- Explicit expansion of the `{1, swap 0 1}`-symmetric monomial mean on `Fin 4` at exponent vector
`![6, 4, 2, 1]`. -/
theorem symMeanMonomial_fin4_swap_six_four_two_one (x : Fin 4 → ℝ) :
    symMeanMonomial (Subgroup.closure {Equiv.swap (0 : Fin 4) 1}) ![(6 : ℝ), 4, 2, 1] x =
      ((x 0 ^ 6 * x 1 ^ 4 + x 0 ^ 4 * x 1 ^ 6) * x 2 ^ 2 * x 3) / 2 := by
  rw [symMeanMonomial_fin4_swap_apply, Real.rpow_one]
  norm_cast
  ring

/-- Factored difference and strict positivity of `[x^{![7, 3, 2, 1]}]_G - [x^{![6, 4, 2, 1]}]_G`
for `G = Subgroup.closure {Equiv.swap (0 : Fin 4) 1}` on `x ∈ posOctant 4` with `x 0 ≠ x 1`. -/
theorem symMeanMonomial_fin4_swap_diff_pos {x : Fin 4 → ℝ}
    (hx : x ∈ posOctant 4) (hne : x 0 ≠ x 1) :
    symMeanMonomial (Subgroup.closure {Equiv.swap (0 : Fin 4) 1}) ![(7 : ℝ), 3, 2, 1] x -
      symMeanMonomial (Subgroup.closure {Equiv.swap (0 : Fin 4) 1}) ![(6 : ℝ), 4, 2, 1] x =
      ((x 0 ^ 7 * x 1 ^ 3 + x 0 ^ 3 * x 1 ^ 7 - x 0 ^ 6 * x 1 ^ 4 - x 0 ^ 4 * x 1 ^ 6) *
        x 2 ^ 2 * x 3) / 2 ∧
    0 <
      symMeanMonomial (Subgroup.closure {Equiv.swap (0 : Fin 4) 1}) ![(7 : ℝ), 3, 2, 1] x -
        symMeanMonomial (Subgroup.closure {Equiv.swap (0 : Fin 4) 1}) ![(6 : ℝ), 4, 2, 1] x := by
  have hdiff :
      symMeanMonomial (Subgroup.closure {Equiv.swap (0 : Fin 4) 1}) ![(7 : ℝ), 3, 2, 1] x -
        symMeanMonomial (Subgroup.closure {Equiv.swap (0 : Fin 4) 1}) ![(6 : ℝ), 4, 2, 1] x =
      ((x 0 ^ 7 * x 1 ^ 3 + x 0 ^ 3 * x 1 ^ 7 - x 0 ^ 6 * x 1 ^ 4 - x 0 ^ 4 * x 1 ^ 6) *
        x 2 ^ 2 * x 3) / 2 := by
    rw [symMeanMonomial_fin4_swap_seven_three_two_one,
      symMeanMonomial_fin4_swap_six_four_two_one]
    ring
  refine ⟨hdiff, ?_⟩
  rw [hdiff]
  have hx0 : 0 < x 0 := mem_posOctant_iff.mp hx 0
  have hx1 : 0 < x 1 := mem_posOctant_iff.mp hx 1
  have hx2 : 0 < x 2 := mem_posOctant_iff.mp hx 2
  have hx3 : 0 < x 3 := mem_posOctant_iff.mp hx 3
  have hpair : 0 <
      x 0 ^ 7 * x 1 ^ 3 + x 0 ^ 3 * x 1 ^ 7 - x 0 ^ 6 * x 1 ^ 4 - x 0 ^ 4 * x 1 ^ 6 := by
    have hlt := pow_six_four_lt_pow_seven_three (mul_pos hx0 hx1) hne
    linarith
  exact div_pos (mul_pos (mul_pos hpair (sq_pos_of_pos hx2)) hx3) zero_lt_two

/-! ### 2. Coordinate and two-factor monomial symmetrizations -/

/-- The full `S_n`-symmetric mean of the `i`-th coordinate projection `y ↦ y i` (with `n ≠ 0`) is
the arithmetic mean `(∑ j, x j) / n`. -/
theorem symMean_top_coord {n : ℕ} [NeZero n] (i : Fin n) (x : Fin n → ℝ) :
    symMean ⊤ (fun y : Fin n → ℝ ↦ y i) x = (∑ j, x j) / (n : ℝ) := by
  have hfun : (fun y : Fin n → ℝ ↦ y i) = monomialFun (Pi.single i 1) :=
    funext fun y ↦ (monomialFun_single i y).symm
  rw [hfun, ← symMeanMonomial_def, symMeanMonomial_top_single]

/-- Summing `(x ∘ σ) i` over all permutations `σ : Equiv.Perm (Fin n)` (with `n ≠ 0`) yields
`(n - 1)! * ∑ j, x j`. -/
theorem sum_perm_coord {n : ℕ} [NeZero n] (i : Fin n) (x : Fin n → ℝ) :
    ∑ σ : Equiv.Perm (Fin n), (x ∘ σ) i = ((n - 1).factorial : ℝ) * ∑ j, x j := by
  have hm := symMean_top_coord i x
  rw [symMean_top_apply] at hm
  have hfac : (n.factorial : ℝ) = (n : ℝ) * ((n - 1).factorial : ℝ) := by
    exact_mod_cast (Nat.mul_factorial_pred (NeZero.ne n)).symm
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hfac_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  calc
    ∑ σ : Equiv.Perm (Fin n), (x ∘ σ) i
        = (n.factorial : ℝ) * ((n.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin n), (x ∘ σ) i) := by
      rw [← mul_assoc, mul_inv_cancel₀ hfac_ne, one_mul]
    _ = (n.factorial : ℝ) * ((∑ j, x j) / (n : ℝ)) := by rw [hm]
    _ = ((n - 1).factorial : ℝ) * ∑ j, x j := by
      rw [hfac]
      field_simp [hn_ne]

/-- Normalized `S_2`-symmetric mean of the first coordinate `y ↦ y 0`. -/
theorem symMean_fin2_coord_zero (x : Fin 2 → ℝ) :
    symMean ⊤ (fun y : Fin 2 → ℝ ↦ y 0) x = (x 0 + x 1) / 2 := by
  rw [symMean_top_coord, Fin.sum_univ_two]
  norm_num

/-- Unnormalized `S_2`-sum of the first coordinate `y ↦ y 0`. -/
theorem sum_perm_fin2_coord_zero (x : Fin 2 → ℝ) :
    ∑ σ : Equiv.Perm (Fin 2), (x ∘ σ) 0 = x 0 + x 1 := by
  rw [sum_perm_coord, Fin.sum_univ_two]
  norm_num

/-- Counterexample on `posOctant 2` showing that the normalized `S_2`-symmetric mean of `y ↦ y 0`
does not equal the unnormalized sum `x 0 + x 1` (witnessed at `(1, 1)`, where the mean is `1` and
the sum is `2`). -/
theorem symMean_fin2_coord_zero_not_sum_counterexample :
    ∃ x ∈ posOctant 2, symMean ⊤ (fun y : Fin 2 → ℝ ↦ y 0) x ≠ x 0 + x 1 := by
  refine ⟨fun _ ↦ (1 : ℝ), mem_posOctant_iff.mpr fun _ ↦ zero_lt_one, ?_⟩
  rw [symMean_fin2_coord_zero]
  norm_num

/-- Normalized `S_3`-symmetric mean of the first coordinate `y ↦ y 0`. -/
theorem symMean_fin3_coord_zero (x : Fin 3 → ℝ) :
    symMean ⊤ (fun y : Fin 3 → ℝ ↦ y 0) x = (x 0 + x 1 + x 2) / 3 := by
  rw [symMean_top_coord, Fin.sum_univ_three]
  norm_num

/-- Unnormalized `S_3`-sum of the first coordinate `y ↦ y 0`. -/
theorem sum_perm_fin3_coord_zero (x : Fin 3 → ℝ) :
    ∑ σ : Equiv.Perm (Fin 3), (x ∘ σ) 0 = 2 * x 0 + 2 * x 1 + 2 * x 2 := by
  rw [sum_perm_coord, Fin.sum_univ_three]
  norm_num
  ring

/-- Counterexample on `posOctant 3` showing that the normalized `S_3`-symmetric mean of `y ↦ y 0`
does not equal the unnormalized permutation sum `2 * x 0 + 2 * x 1 + 2 * x 2` (witnessed at
`(1, 1, 1)`, where the mean is `1` and the unnormalized sum is `6`). -/
theorem symMean_fin3_coord_zero_not_two_sum_counterexample :
    ∃ x ∈ posOctant 3,
      symMean ⊤ (fun y : Fin 3 → ℝ ↦ y 0) x ≠ 2 * x 0 + 2 * x 1 + 2 * x 2 := by
  refine ⟨fun _ ↦ (1 : ℝ), mem_posOctant_iff.mpr fun _ ↦ zero_lt_one, ?_⟩
  rw [symMean_fin3_coord_zero]
  norm_num

/-- Normalized `S_5`-symmetric mean of the fourth coordinate `y ↦ y 3`. -/
theorem symMean_fin5_coord_three (x : Fin 5 → ℝ) :
    symMean ⊤ (fun y : Fin 5 → ℝ ↦ y 3) x = (x 0 + x 1 + x 2 + x 3 + x 4) / 5 := by
  rw [symMean_top_coord, Fin.sum_univ_five]
  norm_num

/-- Unnormalized `S_5`-sum of the fourth coordinate `y ↦ y 3`. -/
theorem sum_perm_fin5_coord_three (x : Fin 5 → ℝ) :
    ∑ σ : Equiv.Perm (Fin 5), (x ∘ σ) 3 = 24 * (x 0 + x 1 + x 2 + x 3 + x 4) := by
  rw [sum_perm_coord, Fin.sum_univ_five]
  norm_num

private lemma sum_perm_first_two {n : ℕ} (g : Fin (n + 2) → Fin (n + 2) → ℝ) :
    ∑ σ : Equiv.Perm (Fin (n + 2)), g (σ 0) (σ 1) =
      (n.factorial : ℝ) *
        ∑ p : Fin (n + 2), ∑ q : Fin (n + 1), g p (Equiv.swap 0 p q.succ) := by
  rw [← Equiv.sum_comp Equiv.Perm.decomposeFin.symm (fun σ ↦ g (σ 0) (σ 1)),
    Fintype.sum_prod_type]
  simp only [Equiv.Perm.decomposeFin_symm_apply_zero, Equiv.Perm.decomposeFin_symm_apply_one]
  have hinner : ∀ p : Fin (n + 2),
      ∑ e : Equiv.Perm (Fin (n + 1)), g p (Equiv.swap 0 p (e 0).succ) =
        (n.factorial : ℝ) * ∑ q : Fin (n + 1), g p (Equiv.swap 0 p q.succ) := by
    intro p
    simpa using sum_perm_coord (0 : Fin (n + 1)) (fun q : Fin (n + 1) ↦ g p (Equiv.swap 0 p q.succ))
  simp_rw [hinner, ← Finset.mul_sum]

/-- Unnormalized `S_2`-sum of `x (σ 0) ^ 5 * x (σ 1) ^ 7`. -/
theorem sum_perm_fin2_pow_five_seven (x : Fin 2 → ℝ) :
    ∑ σ : Equiv.Perm (Fin 2), x (σ 0) ^ 5 * x (σ 1) ^ 7 =
      x 0 ^ 5 * x 1 ^ 7 + x 1 ^ 5 * x 0 ^ 7 := by
  rw [sum_perm_first_two (n := 0) (fun i j ↦ x i ^ 5 * x j ^ 7)]
  dsimp only [Nat.reduceAdd]
  rw [Fin.sum_univ_two, Fin.sum_univ_one, Fin.sum_univ_one]
  have hs00 : Equiv.swap (0 : Fin 2) 0 1 = 1 := rfl
  have hs01 : Equiv.swap (0 : Fin 2) 1 1 = 0 := by decide
  simp only [Nat.factorial_zero, Nat.cast_one, one_mul, Fin.isValue, Fin.succ_zero_eq_one, hs00,
    hs01]

/-- Normalized `S_2`-symmetric mean of `y ↦ y 0 ^ 5 * y 1 ^ 7`. -/
theorem symMean_fin2_pow_five_seven (x : Fin 2 → ℝ) :
    symMean ⊤ (fun y : Fin 2 → ℝ ↦ y 0 ^ 5 * y 1 ^ 7) x =
      (x 0 ^ 5 * x 1 ^ 7 + x 1 ^ 5 * x 0 ^ 7) / 2 := by
  rw [symMean_top_apply]
  simp only [Function.comp_apply, sum_perm_fin2_pow_five_seven, Nat.factorial_two, Nat.cast_ofNat]
  ring

/-- Unnormalized `S_3`-sum of `x (σ 0) ^ 5 * x (σ 1) ^ 7`. -/
theorem sum_perm_fin3_pow_five_seven (x : Fin 3 → ℝ) :
    ∑ σ : Equiv.Perm (Fin 3), x (σ 0) ^ 5 * x (σ 1) ^ 7 =
      x 0 ^ 5 * x 1 ^ 7 + x 0 ^ 5 * x 2 ^ 7 +
      x 1 ^ 5 * x 0 ^ 7 + x 1 ^ 5 * x 2 ^ 7 +
      x 2 ^ 5 * x 0 ^ 7 + x 2 ^ 5 * x 1 ^ 7 := by
  rw [sum_perm_first_two (n := 1) (fun i j ↦ x i ^ 5 * x j ^ 7)]
  dsimp only [Nat.reduceAdd]
  rw [Fin.sum_univ_three, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  have hs01_2 : Equiv.swap (0 : Fin 3) 1 2 = 2 := by decide
  have hs02_1 : Equiv.swap (0 : Fin 3) 2 1 = 1 := by decide
  simp only [Nat.factorial_one, Nat.cast_one, one_mul, Fin.isValue, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, Equiv.swap_self, Equiv.refl_apply, Equiv.swap_apply_right, hs01_2, hs02_1]
  ring

/-- Normalized `S_3`-symmetric mean of `y ↦ y 0 ^ 5 * y 1 ^ 7`. -/
theorem symMean_fin3_pow_five_seven (x : Fin 3 → ℝ) :
    symMean ⊤ (fun y : Fin 3 → ℝ ↦ y 0 ^ 5 * y 1 ^ 7) x =
      (x 0 ^ 5 * x 1 ^ 7 + x 0 ^ 5 * x 2 ^ 7 +
        x 1 ^ 5 * x 0 ^ 7 + x 1 ^ 5 * x 2 ^ 7 +
        x 2 ^ 5 * x 0 ^ 7 + x 2 ^ 5 * x 1 ^ 7) / 6 := by
  rw [symMean_top_apply]
  have hfac : ((3 : ℕ).factorial : ℝ) = 6 := by norm_num
  simp only [Function.comp_apply, sum_perm_fin3_pow_five_seven, hfac]; ring

/-- Unnormalized `S_4`-sum of `x (σ 0) ^ 5 * x (σ 1) ^ 7`. -/
theorem sum_perm_fin4_pow_five_seven (x : Fin 4 → ℝ) :
    ∑ σ : Equiv.Perm (Fin 4), x (σ 0) ^ 5 * x (σ 1) ^ 7 =
      2 * (x 0 ^ 5 * x 1 ^ 7 + x 0 ^ 5 * x 2 ^ 7 + x 0 ^ 5 * x 3 ^ 7 +
        x 1 ^ 5 * x 0 ^ 7 + x 1 ^ 5 * x 2 ^ 7 + x 1 ^ 5 * x 3 ^ 7 +
        x 2 ^ 5 * x 0 ^ 7 + x 2 ^ 5 * x 1 ^ 7 + x 2 ^ 5 * x 3 ^ 7 +
        x 3 ^ 5 * x 0 ^ 7 + x 3 ^ 5 * x 1 ^ 7 + x 3 ^ 5 * x 2 ^ 7) := by
  rw [sum_perm_first_two (n := 2) (fun i j ↦ x i ^ 5 * x j ^ 7)]
  dsimp only [Nat.reduceAdd]
  rw [Fin.sum_univ_four, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three,
    Fin.sum_univ_three]
  have hs01_2 : Equiv.swap (0 : Fin 4) 1 2 = 2 := by decide
  have hs01_3 : Equiv.swap (0 : Fin 4) 1 3 = 3 := by decide
  have hs02_1 : Equiv.swap (0 : Fin 4) 2 1 = 1 := by decide
  have hs02_3 : Equiv.swap (0 : Fin 4) 2 3 = 3 := by decide
  have hs03_1 : Equiv.swap (0 : Fin 4) 3 1 = 1 := by decide
  have hs03_2 : Equiv.swap (0 : Fin 4) 3 2 = 2 := by decide
  have hsucc2 : (2 : Fin 3).succ = (3 : Fin 4) := rfl
  simp only [Nat.factorial_two, Nat.cast_ofNat, Fin.isValue, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, hsucc2, Equiv.swap_self, Equiv.refl_apply, Equiv.swap_apply_right,
    hs01_2, hs01_3, hs02_1, hs02_3, hs03_1, hs03_2]
  ring

/-- Normalized `S_4`-symmetric mean of `y ↦ y 0 ^ 5 * y 1 ^ 7`. -/
theorem symMean_fin4_pow_five_seven (x : Fin 4 → ℝ) :
    symMean ⊤ (fun y : Fin 4 → ℝ ↦ y 0 ^ 5 * y 1 ^ 7) x =
      (x 0 ^ 5 * x 1 ^ 7 + x 0 ^ 5 * x 2 ^ 7 + x 0 ^ 5 * x 3 ^ 7 +
        x 1 ^ 5 * x 0 ^ 7 + x 1 ^ 5 * x 2 ^ 7 + x 1 ^ 5 * x 3 ^ 7 +
        x 2 ^ 5 * x 0 ^ 7 + x 2 ^ 5 * x 1 ^ 7 + x 2 ^ 5 * x 3 ^ 7 +
        x 3 ^ 5 * x 0 ^ 7 + x 3 ^ 5 * x 1 ^ 7 + x 3 ^ 5 * x 2 ^ 7) / 12 := by
  rw [symMean_top_apply]
  have hfac : ((4 : ℕ).factorial : ℝ) = 24 := by norm_num
  simp only [Function.comp_apply, sum_perm_fin4_pow_five_seven, hfac]; ring

/-! ### 3. Low-degree two- and three-variable Muirhead and AM-GM inequalities -/

private lemma antitone_fin2_of_ge {u v : ℝ} (h : v ≤ u) : Antitone ![u, v] := by
  intro i j hij; fin_cases i <;> fin_cases j <;> simp_all

/-- For real numbers `0 ≤ x < y`, the degree-five mixed sum `x ^ 3 * y ^ 2 + x ^ 2 * y ^ 3` is
strictly less than `x ^ 5 + y ^ 5`. -/
theorem pow_three_two_lt_pow_five {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) :
    x ^ 3 * y ^ 2 + x ^ 2 * y ^ 3 < x ^ 5 + y ^ 5 := by
  rcases hx.eq_or_lt with rfl | hx_pos
  · linarith [pow_pos hxy 5]
  · let a : Fin 2 → ℝ := ![5, 0]
    let b : Fin 2 → ℝ := ![3, 2]
    let v : Fin 2 → ℝ := ![x, y]
    have hab : StrictlyMajorizedBy b a := by
      rw [strictlyMajorizedBy_of_antitone (antitone_fin2_of_ge (by norm_num))
        (antitone_fin2_of_ge (by norm_num)), TauCeti.majorizedBy_fin2_iff]
      refine ⟨by norm_num, fun h ↦ ?_⟩
      have h0 := congr_fun h 0; norm_num [a, b] at h0
    have hv : v ∈ posOctant 2 := by
      rw [mem_posOctant_iff]; intro i; fin_cases i
      · exact hx_pos
      · exact hx_pos.trans hxy
    have hm := muirhead_lt hab hv (isNonconstantVec_iff.mpr ⟨0, 1, hxy.ne⟩)
    rw [symMeanMonomial_fin2_top_apply, symMeanMonomial_fin2_top_apply] at hm
    simp only [a, b, v, Matrix.cons_val_zero, Matrix.cons_val_one, Real.rpow_zero, mul_one,
      one_mul] at hm
    norm_cast at hm; linarith

/-- Weighted arithmetic-geometric mean bound `x ^ 3 * y ^ 2 ≤ (3 * x ^ 5 + 2 * y ^ 5) / 5` for all
nonnegative real numbers `x, y ≥ 0`. -/
theorem pow_three_two_le_weighted_pow_five {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x ^ 3 * y ^ 2 ≤ (3 * x ^ 5 + 2 * y ^ 5) / 5 := by
  have ham := Real.geom_mean_le_arith_mean2_weighted
    (w₁ := (3 : ℝ) / 5) (w₂ := (2 : ℝ) / 5) (p₁ := x ^ 5) (p₂ := y ^ 5)
    (by norm_num) (by norm_num) (pow_nonneg hx 5) (pow_nonneg hy 5) (by norm_num)
  have hx3 : (x ^ 5) ^ ((3 : ℝ) / 5) = x ^ 3 := by
    rw [← Real.rpow_natCast x 5, ← Real.rpow_mul hx]; norm_num
  have hy2 : (y ^ 5) ^ ((2 : ℝ) / 5) = y ^ 2 := by
    rw [← Real.rpow_natCast y 5, ← Real.rpow_mul hy]; norm_num
  rw [hx3, hy2] at ham; linarith

/-- Counterexample showing that `x ^ 3 * y ^ 2 + x ^ 2 * y ^ 3 < x ^ 4 * y + x * y ^ 4` fails at
`x = 0, y = 1`, where `0 ≤ x < y` holds and both sides equal `0`. -/
theorem pow_three_two_lt_pow_four_one_zero_counterexample :
    ∃ x y : ℝ, 0 ≤ x ∧ x < y ∧
      ¬ (x ^ 3 * y ^ 2 + x ^ 2 * y ^ 3 < x ^ 4 * y + x * y ^ 4) :=
  ⟨0, 1, by norm_num, by norm_num, by norm_num⟩

/-- Strict Muirhead inequality `x ^ 3 * y ^ 2 + x ^ 2 * y ^ 3 < x ^ 4 * y + x * y ^ 4` for
strictly positive `x > 0` with `x < y`. -/
theorem pow_three_two_lt_pow_four_one {x y : ℝ} (hx : 0 < x) (hxy : x < y) :
    x ^ 3 * y ^ 2 + x ^ 2 * y ^ 3 < x ^ 4 * y + x * y ^ 4 := by
  let a : Fin 2 → ℝ := ![4, 1]
  let b : Fin 2 → ℝ := ![3, 2]
  let v : Fin 2 → ℝ := ![x, y]
  have hab : StrictlyMajorizedBy b a := by
    rw [strictlyMajorizedBy_of_antitone (antitone_fin2_of_ge (by norm_num))
      (antitone_fin2_of_ge (by norm_num)), TauCeti.majorizedBy_fin2_iff]
    refine ⟨by norm_num, fun h ↦ ?_⟩
    have h0 := congr_fun h 0; norm_num [a, b] at h0
  have hv : v ∈ posOctant 2 := by
    rw [mem_posOctant_iff]; intro i; fin_cases i
    · exact hx
    · exact hx.trans hxy
  have hm := muirhead_lt hab hv (isNonconstantVec_iff.mpr ⟨0, 1, hxy.ne⟩)
  rw [symMeanMonomial_fin2_top_apply, symMeanMonomial_fin2_top_apply] at hm
  simp only [a, b, v, Matrix.cons_val_zero, Matrix.cons_val_one, Real.rpow_one] at hm
  norm_cast at hm; linarith

/-- Non-strict Muirhead inequality `x ^ 3 * y ^ 2 + x ^ 2 * y ^ 3 ≤ x ^ 4 * y + x * y ^ 4` for all
nonnegative real numbers `x, y ≥ 0`. -/
theorem pow_three_two_le_pow_four_one {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x ^ 3 * y ^ 2 + x ^ 2 * y ^ 3 ≤ x ^ 4 * y + x * y ^ 4 := by
  rcases hx.eq_or_lt with rfl | hx_pos
  · simp
  · rcases hy.eq_or_lt with rfl | hy_pos
    · simp
    · let a : Fin 2 → ℝ := ![4, 1]
      let b : Fin 2 → ℝ := ![3, 2]
      let v : Fin 2 → ℝ := ![x, y]
      have hab : TauCeti.MajorizedBy b a := by rw [TauCeti.majorizedBy_fin2_iff]; norm_num [a, b]
      have hv : v ∈ posOctant 2 := by
        rw [mem_posOctant_iff]; intro i; fin_cases i
        · exact hx_pos
        · exact hy_pos
      have hm := muirhead_le hab hv
      rw [symMeanMonomial_fin2_top_apply, symMeanMonomial_fin2_top_apply] at hm
      simp only [a, b, v, Matrix.cons_val_zero, Matrix.cons_val_one, Real.rpow_one] at hm
      norm_cast at hm; linarith

/-- Strict cubic inequality `x ^ 2 * y + x * y ^ 2 < x ^ 3 + y ^ 3` for real numbers `0 ≤ x < y`. -/
theorem pow_two_one_lt_pow_three {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) :
    x ^ 2 * y + x * y ^ 2 < x ^ 3 + y ^ 3 := by
  have hsum_pos : 0 < x + y := add_pos_of_nonneg_of_pos hx (lt_of_le_of_lt hx hxy)
  have hdiff_pos : 0 < (y - x) ^ 2 * (x + y) :=
    mul_pos (sq_pos_of_pos (sub_pos.mpr hxy)) hsum_pos
  have hid : (x ^ 3 + y ^ 3) - (x ^ 2 * y + x * y ^ 2) = (y - x) ^ 2 * (x + y) := by ring
  linarith

/-- Strict cube-root arithmetic-geometric mean inequality
`(x ^ 2 * y) ^ (1 / 3) + (x * y ^ 2) ^ (1 / 3) < x + y` for real numbers `0 ≤ x < y`. -/
theorem rpow_two_thirds_sym_lt_add {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) :
    (x ^ 2 * y) ^ ((1 : ℝ) / 3) + (x * y ^ 2) ^ ((1 : ℝ) / 3) < x + y := by
  have hy : 0 ≤ y := le_trans hx hxy.le
  let u : ℝ := x ^ ((1 : ℝ) / 3)
  let v : ℝ := y ^ ((1 : ℝ) / 3)
  have hu : 0 ≤ u := Real.rpow_nonneg hx _
  have huv : u < v := Real.rpow_lt_rpow hx hxy (by norm_num)
  have hu3 : u ^ 3 = x := by
    change (x ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) = x
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num
  have hv3 : v ^ 3 = y := by
    change (y ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) = y
    rw [← Real.rpow_natCast, ← Real.rpow_mul hy]; norm_num
  have hterm1 : (x ^ 2 * y) ^ ((1 : ℝ) / 3) = u ^ 2 * v := by
    rw [Real.mul_rpow (sq_nonneg x) hy]; congr 1
    rw [← Real.rpow_natCast x 2, ← Real.rpow_mul hx, ← Real.rpow_natCast u 2,
      ← Real.rpow_mul hx]; norm_num
  have hterm2 : (x * y ^ 2) ^ ((1 : ℝ) / 3) = u * v ^ 2 := by
    rw [Real.mul_rpow hx (sq_nonneg y)]; congr 1
    rw [← Real.rpow_natCast y 2, ← Real.rpow_mul hy, ← Real.rpow_natCast v 2,
      ← Real.rpow_mul hy]; norm_num
  rw [hterm1, hterm2, ← hu3, ← hv3]
  exact pow_two_one_lt_pow_three hu huv

/-- Counterexample showing that for nonnegative `r, s ≥ 0` and pairwise distinct positive reals
`x, y, z > 0`, the unnormalized inhomogeneous inequality
`x ^ (r + s) * (y ^ s + z ^ s) + y ^ (r + s) * (x ^ s + z ^ s) + z ^ (r + s) * (x ^ s + y ^ s) ≤
x ^ (2 * r + s) + y ^ (2 * r + s) + z ^ (2 * r + s)` does not hold. -/
theorem exer6_literal_counterexample :
    ∃ r s x y z : ℝ, 0 ≤ r ∧ 0 ≤ s ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧
      x ≠ y ∧ y ≠ z ∧ x ≠ z ∧
      ¬ (x ^ (r + s) * (y ^ s + z ^ s) + y ^ (r + s) * (x ^ s + z ^ s) +
          z ^ (r + s) * (x ^ s + y ^ s) ≤
          x ^ (2 * r + s) + y ^ (2 * r + s) + z ^ (2 * r + s)) :=
  ⟨1, 1, 1, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Three-variable real-exponent Muirhead inequality corresponding to
`![r + s, s, 0] ≼ ![r + 2 * s, 0, 0]`: for `r ≥ 0`, `s ≥ 0`, and `x, y, z > 0`,
`x ^ (r + s) * (y ^ s + z ^ s) + y ^ (r + s) * (x ^ s + z ^ s) + z ^ (r + s) * (x ^ s + y ^ s) ≤
2 * (x ^ (r + 2 * s) + y ^ (r + 2 * s) + z ^ (r + 2 * s))`. -/
theorem rpow_three_var_muirhead_le {r s x y z : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    x ^ (r + s) * (y ^ s + z ^ s) + y ^ (r + s) * (x ^ s + z ^ s) +
      z ^ (r + s) * (x ^ s + y ^ s) ≤
      2 * (x ^ (r + 2 * s) + y ^ (r + 2 * s) + z ^ (r + 2 * s)) := by
  let a : Fin 3 → ℝ := ![r + 2 * s, 0, 0]
  let b : Fin 3 → ℝ := ![r + s, s, 0]
  let v : Fin 3 → ℝ := ![x, y, z]
  have ha_anti : Antitone a := by
    intro i j hij
    have hrs : 0 ≤ r + 2 * s := add_nonneg hr (mul_nonneg zero_le_two hs)
    fin_cases i <;> fin_cases j <;> simp_all [a]
  have hb_anti : Antitone b := by
    intro i j hij
    have hrs : s ≤ r + s := le_add_of_nonneg_left hr
    have hrs0 : 0 ≤ r + s := add_nonneg hr hs
    fin_cases i <;> fin_cases j <;> simp_all [b]
  have hab : TauCeti.MajorizedBy b a := by
    rw [majorizedBy_iff_prefixSum_decSort, TauCeti.decSort_eq_self_of_antitone hb_anti,
      TauCeti.decSort_eq_self_of_antitone ha_anti]
    refine ⟨fun k hk ↦ ?_, by simp [Fin.sum_univ_three, a, b]; ring⟩
    interval_cases k
    · simp
    · have h0 : (Finset.univ.filter fun i : Fin 3 ↦ i.val < 1) = {0} := by decide
      rw [h0, Finset.sum_singleton, Finset.sum_singleton]
      simp only [a, b, Matrix.cons_val_zero]; linarith
    · have h1 : (Finset.univ.filter fun i : Fin 3 ↦ i.val < 2) = {0, 1} := by decide
      rw [h1, Finset.sum_pair (by decide), Finset.sum_pair (by decide)]
      simp only [a, b, Matrix.cons_val_zero, Matrix.cons_val_one]; linarith
  have hv : v ∈ posOctant 3 := by
    rw [mem_posOctant_iff]; intro i; fin_cases i
    · exact hx
    · exact hy
    · exact hz
  have hm := muirhead_le hab hv
  change symMeanMonomial ⊤ ![r + s, s, 0] v ≤ symMeanMonomial ⊤ ![r + 2 * s, 0, 0] v at hm
  rw [symMeanMonomial_fin3_top_apply, symMeanMonomial_fin3_top_apply] at hm
  have hv2 : ![x, y, z] 2 = z := rfl
  simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, hv2, Real.rpow_zero, mul_one] at hm
  linarith

/-! ### 4. Comparable functions and homogeneous multivariate polynomials -/

/-- Pointwise comparability on the nonnegative octant: `ComparableOnNonneg f g` holds when
`f a ≤ g a` for every `a ∈ nonnegOctant n`. -/
def ComparableOnNonneg {n : ℕ} (f g : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ a ∈ nonnegOctant n, f a ≤ g a

/-- Unfolding equation for `ComparableOnNonneg`. -/
theorem comparableOnNonneg_def {n : ℕ} (f g : (Fin n → ℝ) → ℝ) :
    ComparableOnNonneg f g = ∀ a ∈ nonnegOctant n, f a ≤ g a := by rfl

/-- Logical characterization of `ComparableOnNonneg`. -/
@[simp, grind =]
theorem comparableOnNonneg_iff {n : ℕ} {f g : (Fin n → ℝ) → ℝ} :
    ComparableOnNonneg f g ↔ ∀ a ∈ nonnegOctant n, f a ≤ g a := by rfl

/-- Symmetric comparability on the nonnegative octant: either `f ≤ g` everywhere on
`nonnegOctant n` or `g ≤ f` everywhere on `nonnegOctant n`. -/
def MutuallyComparableOnNonneg {n : ℕ} (f g : (Fin n → ℝ) → ℝ) : Prop :=
  ComparableOnNonneg f g ∨ ComparableOnNonneg g f

/-- Unfolding equation for `MutuallyComparableOnNonneg`. -/
theorem mutuallyComparableOnNonneg_def {n : ℕ} (f g : (Fin n → ℝ) → ℝ) :
    MutuallyComparableOnNonneg f g = (ComparableOnNonneg f g ∨ ComparableOnNonneg g f) := by rfl

/-- Logical characterization of `MutuallyComparableOnNonneg`. -/
@[simp, grind =]
theorem mutuallyComparableOnNonneg_iff {n : ℕ} {f g : (Fin n → ℝ) → ℝ} :
    MutuallyComparableOnNonneg f g ↔ ComparableOnNonneg f g ∨ ComparableOnNonneg g f := by rfl

/-- Evaluating a multivariate polynomial `f : MvPolynomial (Fin n) ℝ` at the all-ones vector `1`
equals the sum of its coefficients `∑ d ∈ f.support, f.coeff d`. -/
theorem mvPolynomial_eval_one_eq_sum_coeff {n : ℕ} (f : MvPolynomial (Fin n) ℝ) :
    MvPolynomial.eval 1 f = ∑ d ∈ f.support, f.coeff d := by
  rw [MvPolynomial.eval_eq]
  exact Finset.sum_congr rfl fun d _ ↦ by simp

/-- Homogeneity scaling along the diagonal: if `f : MvPolynomial (Fin n) ℝ` is homogeneous of
degree `k`, then `MvPolynomial.eval (fun _ ↦ t) f = MvPolynomial.eval 1 f * t ^ k` for every
`t : ℝ`. -/
theorem mvPolynomial_eval_const_of_isHomogeneous {n k : ℕ} {f : MvPolynomial (Fin n) ℝ}
    (hf : f.IsHomogeneous k) (t : ℝ) :
    MvPolynomial.eval (fun _ ↦ t) f = MvPolynomial.eval 1 f * t ^ k := by
  rw [MvPolynomial.eval_eq, mvPolynomial_eval_one_eq_sum_coeff, Finset.sum_mul]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [Finset.prod_pow_eq_pow_sum, ← hf.degree_eq_sum_deg_support hd]

/-- Counterexample showing that nonzero homogeneous polynomials `f, g : MvPolynomial (Fin 2) ℝ` of
distinct degrees `1 ≠ 2` with unequal coefficient sums (`MvPolynomial.eval 1 f ≠
MvPolynomial.eval 1 g`) can be comparable on `nonnegOctant 2` when their coefficient sums have
opposite signs (`f = -(X 0 + X 1)` and `g = X 0 ^ 2 + X 1 ^ 2`). -/
theorem homogeneous_comparable_opposite_sign_counterexample :
    ∃ (f g : MvPolynomial (Fin 2) ℝ) (k ℓ : ℕ),
      f ≠ 0 ∧ g ≠ 0 ∧ f.IsHomogeneous k ∧ g.IsHomogeneous ℓ ∧ k ≠ ℓ ∧
      MvPolynomial.eval 1 f ≠ MvPolynomial.eval 1 g ∧
      ComparableOnNonneg (fun a ↦ MvPolynomial.eval a f) (fun a ↦ MvPolynomial.eval a g) ∧
      MutuallyComparableOnNonneg (fun a ↦ MvPolynomial.eval a f)
        (fun a ↦ MvPolynomial.eval a g) := by
  let f : MvPolynomial (Fin 2) ℝ := -(MvPolynomial.X 0 + MvPolynomial.X 1)
  let g : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2
  have hf_hom : f.IsHomogeneous 1 :=
    ((MvPolynomial.isHomogeneous_X ℝ (0 : Fin 2)).add (MvPolynomial.isHomogeneous_X ℝ 1)).neg
  have hg_hom : g.IsHomogeneous 2 :=
    (MvPolynomial.isHomogeneous_X_pow (0 : Fin 2) 2).add
      (MvPolynomial.isHomogeneous_X_pow (1 : Fin 2) 2)
  have hf_eval1 : MvPolynomial.eval 1 f = -2 := by simp [f]; norm_num
  have hg_eval1 : MvPolynomial.eval 1 g = 2 := by simp [g]; norm_num
  have hf_ne : f ≠ 0 := fun h0 ↦ by rw [h0, map_zero] at hf_eval1; norm_num at hf_eval1
  have hg_ne : g ≠ 0 := fun h0 ↦ by rw [h0, map_zero] at hg_eval1; norm_num at hg_eval1
  have hcomp : ComparableOnNonneg (fun a ↦ MvPolynomial.eval a f)
      (fun a ↦ MvPolynomial.eval a g) := by
    rw [comparableOnNonneg_iff]; intro a ha
    have ha0 : 0 ≤ a 0 := mem_nonnegOctant_iff.mp ha 0
    have ha1 : 0 ≤ a 1 := mem_nonnegOctant_iff.mp ha 1
    simp only [f, g, map_neg, map_add, map_pow, MvPolynomial.eval_X]
    nlinarith [sq_nonneg (a 0), sq_nonneg (a 1)]
  refine ⟨f, g, 1, 2, hf_ne, hg_ne, hf_hom, hg_hom, by decide, ?_, hcomp,
    mutuallyComparableOnNonneg_iff.mpr (Or.inl hcomp)⟩
  rw [hf_eval1, hg_eval1]; norm_num

private lemma not_comparable_pos_lt_deg {n k ℓ : ℕ} {f g : MvPolynomial (Fin n) ℝ}
    (hf : f.IsHomogeneous k) (hg : g.IsHomogeneous ℓ) (hkℓ : k < ℓ)
    (hr : 0 < MvPolynomial.eval 1 f) (hs : 0 < MvPolynomial.eval 1 g) :
    ¬ ComparableOnNonneg (fun a ↦ MvPolynomial.eval a f) (fun a ↦ MvPolynomial.eval a g) ∧
    ¬ ComparableOnNonneg (fun a ↦ MvPolynomial.eval a g) (fun a ↦ MvPolynomial.eval a f) := by
  let r := MvPolynomial.eval 1 f
  let s := MvPolynomial.eval 1 g
  let d := ℓ - k
  have hd_pos : 1 ≤ d := Nat.sub_pos_of_lt hkℓ
  have hℓ_eq : ℓ = k + d := (Nat.add_sub_of_le hkℓ.le).symm
  refine ⟨fun hfg ↦ ?_, fun hgf ↦ ?_⟩
  · let t : ℝ := min (1 / 2) (r / (2 * s))
    have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hr (mul_pos zero_lt_two hs))
    have ht_le_one : t ≤ 1 := (min_le_left _ _).trans (by norm_num)
    have ht_le_ratio : t ≤ r / (2 * s) := min_le_right _ _
    have hle := comparableOnNonneg_iff.mp hfg (fun _ ↦ t)
      (mem_nonnegOctant_iff.mpr fun _ ↦ ht_pos.le)
    rw [mvPolynomial_eval_const_of_isHomogeneous hf t,
      mvPolynomial_eval_const_of_isHomogeneous hg t, hℓ_eq, pow_add] at hle
    have htd_le : t ^ d ≤ t := by
      simpa only [pow_one] using pow_le_pow_of_le_one ht_pos.le ht_le_one hd_pos
    have hstd : s * t ^ d < r := by
      have h1 : s * t ^ d ≤ s * t := mul_le_mul_of_nonneg_left htd_le hs.le
      have h2 : s * t ≤ s * (r / (2 * s)) := mul_le_mul_of_nonneg_left ht_le_ratio hs.le
      have h3 : 2 * s * (r / (2 * s)) = r :=
        mul_div_cancel₀ r (mul_ne_zero two_ne_zero hs.ne')
      linarith
    have hstrict := mul_lt_mul_of_pos_right hstd (pow_pos ht_pos k)
    change r * t ^ k ≤ s * (t ^ k * t ^ d) at hle
    linarith
  · let t : ℝ := r / s + 1
    have hdiv_pos : 0 < r / s := div_pos hr hs
    have ht_gt_one : 1 < t := by change 1 < r / s + 1; linarith
    have ht_pos : 0 < t := zero_lt_one.trans ht_gt_one
    have hle := comparableOnNonneg_iff.mp hgf (fun _ ↦ t)
      (mem_nonnegOctant_iff.mpr fun _ ↦ ht_pos.le)
    rw [mvPolynomial_eval_const_of_isHomogeneous hf t,
      mvPolynomial_eval_const_of_isHomogeneous hg t, hℓ_eq, pow_add] at hle
    have htd_ge : t ≤ t ^ d := by
      simpa only [pow_one] using pow_le_pow_right₀ ht_gt_one.le hd_pos
    have hr_lt_std : r < s * t ^ d := by
      have h1 : r / s < t := by change r / s < r / s + 1; linarith
      have h3 := mul_lt_mul_of_pos_left (lt_of_lt_of_le h1 htd_ge) hs
      have h4 : s * (r / s) = r := mul_div_cancel₀ r hs.ne'
      linarith
    have hstrict := mul_lt_mul_of_pos_right hr_lt_std (pow_pos ht_pos k)
    change s * (t ^ k * t ^ d) ≤ r * t ^ k at hle
    linarith

/-- Non-comparability of homogeneous multivariate polynomials of distinct degrees: if `f` and `g`
are homogeneous of degrees `k ≠ ℓ` and their coefficient sums `MvPolynomial.eval 1 f` and
`MvPolynomial.eval 1 g` have the same nonzero sign (`0 < eval 1 f * eval 1 g`), then neither
`f ≤ g` nor `g ≤ f` holds on `nonnegOctant n`. -/
theorem not_comparableOnNonneg_of_isHomogeneous_same_sign {n k ℓ : ℕ}
    {f g : MvPolynomial (Fin n) ℝ} (hf : f.IsHomogeneous k) (hg : g.IsHomogeneous ℓ)
    (hkℓ : k ≠ ℓ) (hsign : 0 < MvPolynomial.eval 1 f * MvPolynomial.eval 1 g) :
    ¬ MutuallyComparableOnNonneg (fun a ↦ MvPolynomial.eval a f)
      (fun a ↦ MvPolynomial.eval a g) := by
  rw [mutuallyComparableOnNonneg_iff]
  rcases mul_pos_iff_both_pos_or_both_neg.mp hsign with ⟨hr, hs⟩ | ⟨hr, hs⟩
  · rcases hkℓ.lt_or_gt with hlt | hgt
    · obtain ⟨h1, h2⟩ := not_comparable_pos_lt_deg hf hg hlt hr hs
      exact not_or_intro h1 h2
    · obtain ⟨h1, h2⟩ := not_comparable_pos_lt_deg hg hf hgt hs hr
      exact not_or_intro h2 h1
  · have hswap : ∀ {p q : MvPolynomial (Fin n) ℝ},
        ComparableOnNonneg (fun a ↦ MvPolynomial.eval a p) (fun a ↦ MvPolynomial.eval a q) →
          ComparableOnNonneg (fun a ↦ MvPolynomial.eval a (-q))
            (fun a ↦ MvPolynomial.eval a (-p)) :=
      fun h ↦ comparableOnNonneg_iff.mpr fun a ha ↦ by
        simpa only [map_neg, neg_le_neg_iff] using comparableOnNonneg_iff.mp h a ha
    have hnr : 0 < MvPolynomial.eval 1 (-f) := by simp [neg_pos.mpr hr]
    have hns : 0 < MvPolynomial.eval 1 (-g) := by simp [neg_pos.mpr hs]
    rcases hkℓ.lt_or_gt with hlt | hgt
    · obtain ⟨h1, h2⟩ := not_comparable_pos_lt_deg hf.neg hg.neg hlt hnr hns
      exact not_or_intro (fun h ↦ h2 (hswap h)) (fun h ↦ h1 (hswap h))
    · obtain ⟨h1, h2⟩ := not_comparable_pos_lt_deg hg.neg hf.neg hgt hns hnr
      exact not_or_intro (fun h ↦ h1 (hswap h)) (fun h ↦ h2 (hswap h))

/-- Specialization to nonzero homogeneous polynomials with nonnegative coefficients: if `f ≠ 0` and
`g ≠ 0` are homogeneous of distinct degrees `k ≠ ℓ` and have nonnegative coefficients, then `f` and
`g` are not mutually comparable on `nonnegOctant n`. -/
theorem not_comparableOnNonneg_of_isHomogeneous_nonneg_coeff {n k ℓ : ℕ}
    {f g : MvPolynomial (Fin n) ℝ} (hf : f.IsHomogeneous k) (hg : g.IsHomogeneous ℓ)
    (hkℓ : k ≠ ℓ) (hf0 : f ≠ 0) (hg0 : g ≠ 0)
    (hf_nonneg : ∀ d, 0 ≤ f.coeff d) (hg_nonneg : ∀ d, 0 ≤ g.coeff d) :
    ¬ MutuallyComparableOnNonneg (fun a ↦ MvPolynomial.eval a f)
      (fun a ↦ MvPolynomial.eval a g) := by
  have heval_pos : ∀ (p : MvPolynomial (Fin n) ℝ), p ≠ 0 → (∀ d, 0 ≤ p.coeff d) →
      0 < MvPolynomial.eval 1 p := by
    intro p hp0 hp_nonneg
    rw [mvPolynomial_eval_one_eq_sum_coeff]
    obtain ⟨d₀, hd₀⟩ := MvPolynomial.exists_coeff_ne_zero hp0
    have hd₀_mem : d₀ ∈ p.support := MvPolynomial.mem_support_iff.mpr hd₀
    have hd₀_pos : 0 < p.coeff d₀ := lt_of_le_of_ne (hp_nonneg d₀) hd₀.symm
    exact Finset.sum_pos' (fun d _ ↦ hp_nonneg d) ⟨d₀, hd₀_mem, hd₀_pos⟩
  exact not_comparableOnNonneg_of_isHomogeneous_same_sign hf hg hkℓ
    (mul_pos (heval_pos f hf0 hf_nonneg) (heval_pos g hg0 hg_nonneg))

/-! ### 5. Two-variable additive-multiplicative majorization and Schur's inequality -/

/-- Counterexample showing that `0 < β₁ ≤ α₁` and `0 < β₁ * β₂ ≤ α₁ * α₂` (even with `0 < α₂ ≤ α₁`)
do not imply `β₁ + β₂ ≤ α₁ + α₂` without the decreasing-order condition `β₂ ≤ β₁`. -/
theorem exer9_unrestricted_counterexample :
    ∃ α₁ α₂ β₁ β₂ : ℝ,
      0 < α₂ ∧ α₂ ≤ α₁ ∧ 0 < β₁ ∧ β₁ ≤ α₁ ∧ 0 < β₁ * β₂ ∧ β₁ * β₂ ≤ α₁ * α₂ ∧
        ¬ (β₁ + β₂ ≤ α₁ + α₂) :=
  ⟨4, 3, 1, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num⟩

/-- Direct two-variable additive-multiplicative majorization inequality: if `0 < β₁`, `β₂ ≤ β₁`,
`β₁ ≤ α₁`, and `β₁ * β₂ ≤ α₁ * α₂`, then `β₁ + β₂ ≤ α₁ + α₂`. -/
theorem add_le_add_of_le_of_mul_le {α₁ α₂ β₁ β₂ : ℝ}
    (hβ₁ : 0 < β₁) (hβ₂₁ : β₂ ≤ β₁) (h₁ : β₁ ≤ α₁) (hmul : β₁ * β₂ ≤ α₁ * α₂) :
    β₁ + β₂ ≤ α₁ + α₂ := by
  have hα₁ : 0 < α₁ := lt_of_lt_of_le hβ₁ h₁
  have hprod_nonneg : 0 ≤ (α₁ - β₁) * (α₁ - β₂) :=
    mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr (le_trans hβ₂₁ h₁))
  have hmul_diff : 0 ≤ α₁ * ((α₁ + α₂) - (β₁ + β₂)) := by
    have hid : α₁ * ((α₁ + α₂) - (β₁ + β₂)) =
        (α₁ - β₁) * (α₁ - β₂) + (α₁ * α₂ - β₁ * β₂) := by ring
    rw [hid]
    exact add_nonneg hprod_nonneg (sub_nonneg.mpr hmul)
  have hdiff : 0 ≤ (α₁ + α₂) - (β₁ + β₂) :=
    (mul_nonneg_iff_of_pos_left hα₁).mp hmul_diff
  exact sub_nonneg.mp hdiff

/-- Monotonicity and sign bounds underlying Schur's inequality: for `0 ≤ z ≤ y ≤ x` and `0 ≤ r`,
`y ^ r * (y - z) ≤ x ^ r * (x - z)` and `0 ≤ z ^ r * (z - x) * (z - y)`. -/
theorem schur_hint_parts {x y z r : ℝ} (hz : 0 ≤ z) (hyz : z ≤ y) (hxy : y ≤ x) (hr : 0 ≤ r) :
    y ^ r * (y - z) ≤ x ^ r * (x - z) ∧ 0 ≤ z ^ r * (z - x) * (z - y) := by
  have hy : 0 ≤ y := le_trans hz hyz
  have hx : 0 ≤ x := le_trans hy hxy
  refine ⟨?_, ?_⟩
  · exact mul_le_mul (Real.rpow_le_rpow hy hxy hr) (sub_le_sub_right hxy z)
      (sub_nonneg.mpr hyz) (Real.rpow_nonneg hx r)
  · rw [mul_assoc]
    exact mul_nonneg (Real.rpow_nonneg hz r)
      (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (le_trans hyz hxy)) (sub_nonpos.mpr hyz))

/-- Schur's inequality on ordered nonnegative triples: for `0 ≤ z ≤ y ≤ x` and `0 ≤ r`,
`0 ≤ x ^ r * (x - y) * (x - z) + y ^ r * (y - x) * (y - z) + z ^ r * (z - x) * (z - y)`. -/
theorem schur_inequality {x y z r : ℝ} (hz : 0 ≤ z) (hyz : z ≤ y) (hxy : y ≤ x) (hr : 0 ≤ r) :
    0 ≤ x ^ r * (x - y) * (x - z) + y ^ r * (y - x) * (y - z) + z ^ r * (z - x) * (z - y) := by
  obtain ⟨h1, h2⟩ := schur_hint_parts hz hyz hxy hr
  have hid :
      x ^ r * (x - y) * (x - z) + y ^ r * (y - x) * (y - z) + z ^ r * (z - x) * (z - y) =
        (x - y) * (x ^ r * (x - z) - y ^ r * (y - z)) + z ^ r * (z - x) * (z - y) := by ring
  rw [hid]
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr h1)) h2

/-- Symmetric form of Schur's inequality for arbitrary nonnegative real numbers `x, y, z ≥ 0` and
exponent `r ≥ 0`. -/
theorem schur_inequality_of_nonneg {x y z r : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hr : 0 ≤ r) :
    0 ≤ x ^ r * (x - y) * (x - z) + y ^ r * (y - x) * (y - z) + z ^ r * (z - x) * (z - y) := by
  rcases le_total x y with hxy | hyx
  · rcases le_total y z with hyz | hzy
    · linarith [schur_inequality hx hxy hyz hr]
    · rcases le_total x z with hxz | hzx
      · linarith [schur_inequality hx hxz hzy hr]
      · linarith [schur_inequality hz hzx hxy hr]
  · rcases le_total x z with hxz | hzx
    · linarith [schur_inequality hy hyx hxz hr]
    · rcases le_total y z with hyz | hzy
      · linarith [schur_inequality hy hyz hzx hr]
      · exact schur_inequality hz hzy hyx hr

end Papers.arxiv_2201_01270
