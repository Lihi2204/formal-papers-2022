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

public import Papers.arxiv_2203_08313.ODEBlowup
public import Papers.arxiv_2203_08313.Straightforward

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Data.Fin.Tuple.Sort

/-!
# Partial-Fraction Evaluation of ODE Blow-Up Times and Derivation of the Main Inequality

This module formalizes Section 2.2 of Vasiliki Bitsouni and Nikolaos Gialelis,
*A note on the multivariate generalization of a basic simple inequality* (`arXiv:2203.08313v2`),
under standard Lean axioms.

Starting from the separated reciprocal integrands and blow-up time formulas of
`Papers.arxiv-2203.08313.ODEBlowup`, we establish:
1. The polynomial partial-fraction identities (`\eqref{pfm1}`, `\eqref{cnsq1}`, `\eqref{pfm2}`)
   with coefficients $A = 1$, $A_i = -a_i(k)$, $\sum_{i=1}^n A_i = -1$, $B = (-1)^n$,
   $B_i = (-1)^n A_i = (-1)^{n+1} a_i(k)$, and $\sum_{i=1}^n B_i = (-1)^{n+1}$.
2. Exact logarithmic evaluations (`\eqref{vare1}`, `\eqref{vare2}`) of the improper blow-up
   integrals for $y_0 < 0$ and $y_0 > k_{n-1}$.
3. The independent ODE-based derivation of the multivariate inequality (`\eqref{gen}`) and its
   equality characterization from the $y_0 < 0$ escape regimes, together with the exact algebraic
   transformation and companion inequality produced by the $y_0 > k_{n-1}$ escape regime.

## Main declarations

* `Papers.arxiv_2203_08313.partialFraction_poly_neg`,
  `Papers.arxiv_2203_08313.sum_multivariateExp_eq_one`,
  `Papers.arxiv_2203_08313.negBlowupIntegrand_eq_partialFraction`: the polynomial identity
  `\eqref{cnsq1}`, unit-sum identity $\sum_i a_i(k) = 1$, and partial fraction decomposition
  `\eqref{pfm1}`.
* `Papers.arxiv_2203_08313.partialFraction_poly_pos`,
  `Papers.arxiv_2203_08313.posBlowupIntegrand_eq_partialFraction`: the polynomial identity and
  partial fraction decomposition `\eqref{pfm2}`.
* `Papers.arxiv_2203_08313.integral_negBlowupIntegrand_eq_log`,
  `Papers.arxiv_2203_08313.toReal_posMaxTime_eq_log_of_neg_odd`,
  `Papers.arxiv_2203_08313.toReal_negMaxTime_eq_log_of_neg_even`,
  `Papers.arxiv_2203_08313.integral_posBlowupIntegrand_eq_log`,
  `Papers.arxiv_2203_08313.toReal_negMaxTime_eq_log_of_gt_last`: exact logarithmic blow-up time
  formulas `\eqref{vare1}` and `\eqref{vare2}`.
* `Papers.arxiv_2203_08313.ode_prod_one_add_rpow_multivariateExp_lt_exp`,
  `Papers.arxiv_2203_08313.ode_prod_one_add_rpow_multivariateExp_le_exp`,
  `Papers.arxiv_2203_08313.ode_prod_one_add_rpow_multivariateExp_eq_exp_iff`: independent ODE
  derivation of the main multivariate inequality `\eqref{gen}` and its equality criterion.
* `Papers.arxiv_2203_08313.upperEscape_multivariateExp_relation`,
  `Papers.arxiv_2203_08313.upperEscape_companion_ineq`,
  `Papers.arxiv_2203_08313.upperEscape_exponent_mismatch_fin_two`: exact exponent transformation
  for $x_i = (k_i / y_0) / (1 - k_i / y_0)$ ($y_0 > k_{n-1}$), the resulting companion inequality
  with exponents $B_i = (-1)^{n-1}(1 + x_i)^{n-1} a_i(x)$, and an explicit $n = 2$ demonstration
  that $B_i \ne a_i(x)$ for $n \ge 2$.

## Source correspondence

* Source file: `BG2022_arXiv_v2.tex` (`arXiv:2203.08313v2`),
  Subsection 2.2.
* Partial fractions `\eqref{pfm1}`, `\eqref{cnsq1}`, `\eqref{pfm2}`:
  `partialFraction_poly_neg`, `sum_multivariateExp_eq_one`, `negBlowupIntegrand_eq_partialFraction`,
  `partialFraction_poly_pos`, `posBlowupIntegrand_eq_partialFraction`.
* Exact logarithmic blow-up times `\eqref{vare1}`, `\eqref{vare2}`:
  `toReal_posMaxTime_eq_log_of_neg_odd`, `toReal_negMaxTime_eq_log_of_neg_even`,
  `toReal_negMaxTime_eq_log_of_gt_last`.
* Derivation of `\eqref{gen}` and equality case:
  `ode_prod_one_add_rpow_multivariateExp_lt_exp`, `ode_prod_one_add_rpow_multivariateExp_le_exp`,
  `ode_prod_one_add_rpow_multivariateExp_eq_exp_iff`, `upperEscape_multivariateExp_relation`,
  `upperEscape_companion_ineq`, `upperEscape_exponent_mismatch_fin_two`.

## Formalization Notes

* In `BG2022_arXiv_v2.tex` (`arXiv:2203.08313v2`), Subsection 2.2,
  item 2 on line 364, combining `\eqref{0e2ineq}` with `\eqref{vare2}` for $y_0 > k_n$ and setting
  $x_i := (k_i / y_0) / (1 - k_i / y_0)$ yields
  $\prod_{i=1}^n (1 + x_i)^{B_i} < \exp(\frac{1}{n} \prod_{i=1}^n x_i)$ with
  $B_i = (-1)^{n+1} a_i(k) = (-1)^{n-1}(1 + x_i)^{n-1} a_i(x)$
  (`upperEscape_multivariateExp_relation`, `upperEscape_companion_ineq`). For $n = 1$,
  $B_1 = a_1(x)$, recovering $1 + x_1 < \mathrm{e}^{x_1}$, whereas for $n \ge 2$ the exponents $B_i$
  differ from $a_i(x)$ (for $n = 2$, $k = (1, 2)$, $y_0 = 3$, giving $x = (1/2, 2)$, one has
  $B = (-2, 1) \ne (4/3, -1/3) = a(x)$ and $(27/16)^{1/3} < 4/3 < \exp(1/2)$,
  `upperEscape_exponent_mismatch_fin_two`).
-/

public section

open Filter Finset MeasureTheory Polynomial Set
open scoped Topology

namespace Papers.arxiv_2203_08313

/-! ### 1. Partial Fraction Decompositions (`\eqref{pfm1}`, `\eqref{cnsq1}`, `\eqref{pfm2}`) -/

/-- **Polynomial partial-fraction identity (`\eqref{cnsq1}`)**: for pairwise distinct nonzero real
numbers `k : Fin n → ℝ`, with `A = 1` and `A_i = -multivariateExp k i`,
`∏ i, k i = ∏ i, (k i - x) - x * ∑ i, (-multivariateExp k i) * ∏ j ≠ i, (k j - x)` for all `x`. -/
theorem partialFraction_poly_neg {n : ℕ} {k : Fin n → ℝ} (hk_inj : Function.Injective k)
    (hk_ne : ∀ i, k i ≠ 0) (x : ℝ) :
    (∏ i : Fin n, k i) =
      (∏ i : Fin n, (k i - x)) -
        x * ∑ i : Fin n, (-multivariateExp k i) * ∏ j ∈ Finset.univ.erase i, (k j - x) := by
  classical
  have heval_prod : ∀ (s : Finset (Fin n)) (g : Fin n → ℝ[X]) (t : ℝ),
      Polynomial.eval t (∏ i ∈ s, g i) = ∏ i ∈ s, Polynomial.eval t (g i) := by
    intro s g t
    induction s using Finset.induction with
    | empty => simp
    | @insert a s ha ih => simp [Finset.prod_insert ha, ih]
  have heval_sum : ∀ (s : Finset (Fin n)) (g : Fin n → ℝ[X]) (t : ℝ),
      Polynomial.eval t (∑ i ∈ s, g i) = ∑ i ∈ s, Polynomial.eval t (g i) := by
    intro s g t
    induction s using Finset.induction with
    | empty => simp
    | @insert a s ha ih => simp [Finset.sum_insert ha, ih]
  have hdeg_lin : ∀ a : ℝ, (Polynomial.C a - Polynomial.X).natDegree ≤ 1 := fun a ↦
    (Polynomial.natDegree_sub_le _ _).trans (by simp)
  have hdeg_prod_lin : ∀ s : Finset (Fin n),
      (∏ i ∈ s, (Polynomial.C (k i) - Polynomial.X)).natDegree ≤ s.card := fun s ↦
    (Polynomial.natDegree_prod_le s _).trans
      ((Finset.sum_le_sum fun i _ ↦ hdeg_lin (k i)).trans (by simp))
  let P : ℝ[X] :=
    Polynomial.C (∏ i : Fin n, k i) -
      ((∏ i : Fin n, (Polynomial.C (k i) - Polynomial.X)) -
        Polynomial.X *
          ∑ i : Fin n,
            Polynomial.C (-multivariateExp k i) *
              ∏ j ∈ Finset.univ.erase i, (Polynomial.C (k j) - Polynomial.X))
  have hP_eval : ∀ t : ℝ, P.eval t =
      (∏ i : Fin n, k i) -
        ((∏ i : Fin n, (k i - t)) -
          t * ∑ i : Fin n, (-multivariateExp k i) * ∏ j ∈ Finset.univ.erase i, (k j - t)) := by
    intro t
    dsimp only [P]
    rw [Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_sub, heval_prod,
      Polynomial.eval_mul, Polynomial.eval_X, heval_sum]
    simp [heval_prod]
  have hdeg_prod : (∏ i : Fin n, (Polynomial.C (k i) - Polynomial.X)).natDegree ≤ n := by
    simpa using hdeg_prod_lin Finset.univ
  have hdeg_sum :
      (Polynomial.X *
        ∑ i : Fin n,
          Polynomial.C (-multivariateExp k i) *
            ∏ j ∈ Finset.univ.erase i, (Polynomial.C (k j) - Polynomial.X)).natDegree ≤ n := by
    rcases n with _ | m
    · simp
    · refine (Polynomial.natDegree_mul_le).trans ?_
      rw [Polynomial.natDegree_X]
      have hsum_le :
          (∑ i : Fin m.succ,
            Polynomial.C (-multivariateExp k i) *
              ∏ j ∈ Finset.univ.erase i, (Polynomial.C (k j) - Polynomial.X)).natDegree ≤ m := by
        refine (Polynomial.natDegree_sum_le Finset.univ _).trans ?_
        rw [Finset.fold_max_le]
        refine ⟨Nat.zero_le _, fun i _ ↦ (Polynomial.natDegree_C_mul_le _ _).trans ?_⟩
        have hcard : #((Finset.univ : Finset (Fin m.succ)).erase i) = m := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
            Nat.succ_sub_one]
        simpa [hcard] using hdeg_prod_lin ((Finset.univ : Finset (Fin m.succ)).erase i)
      linarith
  have hP_deg : P.natDegree ≤ n := by
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · rw [Polynomial.natDegree_C]; exact Nat.zero_le _
    · exact (Polynomial.natDegree_sub_le _ _).trans (max_le hdeg_prod hdeg_sum)
  let S : Finset ℝ := insert 0 (Finset.univ.image k)
  have hS_card : S.card = n + 1 := by
    have h0_not_mem : (0 : ℝ) ∉ Finset.univ.image k := by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      exact fun i hi ↦ hk_ne i hi
    rw [Finset.card_insert_of_notMem h0_not_mem, Finset.card_image_of_injective _ hk_inj,
      Finset.card_univ, Fintype.card_fin, Nat.add_comm]
  have hP_roots : ∀ r ∈ S, P.eval r = 0 := by
    intro r hr
    rw [hP_eval]
    rcases Finset.mem_insert.mp hr with rfl | hr_img
    · simp
    · obtain ⟨i₀, _, rfl⟩ := Finset.mem_image.mp hr_img
      have hprod0 : (∏ i : Fin n, (k i - k i₀)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i₀) (sub_self _)
      have hsum_single :
          (∑ i : Fin n, (-multivariateExp k i) * ∏ j ∈ Finset.univ.erase i, (k j - k i₀)) =
            (-multivariateExp k i₀) * ∏ j ∈ Finset.univ.erase i₀, (k j - k i₀) := by
        refine Finset.sum_eq_single i₀ (fun i _ hne ↦ ?_) (fun h ↦ absurd (Finset.mem_univ i₀) h)
        have hzero : (∏ j ∈ Finset.univ.erase i, (k j - k i₀)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i₀⟩) (sub_self _)
        rw [hzero, mul_zero]
      rw [hprod0, zero_sub, hsum_single, multivariateExp_apply]
      have hden_ne : (∏ j ∈ Finset.univ.erase i₀, (k j - k i₀)) ≠ 0 :=
        prod_sub_erase_ne_zero hk_inj i₀
      have hsplit : (∏ i : Fin n, k i) = k i₀ * ∏ j ∈ Finset.univ.erase i₀, k j :=
        (Finset.mul_prod_erase Finset.univ k (Finset.mem_univ i₀)).symm
      rw [hsplit]
      field_simp [hden_ne]
      ring
  have hP_zero : P = 0 :=
    Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' P S hP_roots
      (by omega)
  have hx := congrArg (fun q : ℝ[X] ↦ q.eval x) hP_zero
  rw [hP_eval, Polynomial.eval_zero, sub_eq_zero] at hx
  exact hx

/-- **Unit-sum identity (`\sum_{i=1}^n A_i = -1`, equivalently `\sum_{i=1}^n a_i(k) = 1`)**: for
pairwise distinct nonzero real numbers `k : Fin n → ℝ` with `0 < n`, the multivariate exponents
sum to `1`. -/
theorem sum_multivariateExp_eq_one {n : ℕ} (hn : 0 < n) {k : Fin n → ℝ}
    (hk_inj : Function.Injective k) (hk_ne : ∀ i, k i ≠ 0) :
    (∑ i : Fin n, multivariateExp k i) = 1 := by
  classical
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have heval_prod : ∀ (s : Finset (Fin m.succ)) (g : Fin m.succ → ℝ[X]) (t : ℝ),
      Polynomial.eval t (∏ i ∈ s, g i) = ∏ i ∈ s, Polynomial.eval t (g i) := by
    intro s g t
    induction s using Finset.induction with
    | empty => simp
    | @insert a s ha ih => simp [Finset.prod_insert ha, ih]
  have heval_sum : ∀ (s : Finset (Fin m.succ)) (g : Fin m.succ → ℝ[X]) (t : ℝ),
      Polynomial.eval t (∑ i ∈ s, g i) = ∑ i ∈ s, Polynomial.eval t (g i) := by
    intro s g t
    induction s using Finset.induction with
    | empty => simp
    | @insert a s ha ih => simp [Finset.sum_insert ha, ih]
  have hdeg_lin : ∀ a : ℝ, (Polynomial.C a - Polynomial.X).natDegree ≤ 1 := fun a ↦
    (Polynomial.natDegree_sub_le _ _).trans (by simp)
  have hdeg_prod_lin : ∀ s : Finset (Fin m.succ),
      (∏ i ∈ s, (Polynomial.C (k i) - Polynomial.X)).natDegree ≤ s.card := fun s ↦
    (Polynomial.natDegree_prod_le s _).trans
      ((Finset.sum_le_sum fun i _ ↦ hdeg_lin (k i)).trans (by simp))
  let Q : ℝ[X] :=
    (∏ i : Fin m.succ, (Polynomial.C (k i) - Polynomial.X)) -
      Polynomial.X *
        ∑ i : Fin m.succ,
          Polynomial.C (-multivariateExp k i) *
            ∏ j ∈ Finset.univ.erase i, (Polynomial.C (k j) - Polynomial.X)
  have hQ_eq : Q = Polynomial.C (∏ i : Fin m.succ, k i) := by
    let P : ℝ[X] := Polynomial.C (∏ i : Fin m.succ, k i) - Q
    have hP_roots : ∀ r ∈ insert (0 : ℝ) (Finset.univ.image k), P.eval r = 0 := by
      intro r hr
      dsimp only [P, Q]
      rw [Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_sub, heval_prod,
        Polynomial.eval_mul, Polynomial.eval_X, heval_sum, sub_eq_zero]
      simpa [heval_prod] using partialFraction_poly_neg hk_inj hk_ne r
    have hdeg_prod :
        (∏ i : Fin m.succ, (Polynomial.C (k i) - Polynomial.X)).natDegree ≤ m.succ := by
      simpa using hdeg_prod_lin Finset.univ
    have hdeg_sum :
        (Polynomial.X *
          ∑ i : Fin m.succ,
            Polynomial.C (-multivariateExp k i) *
              ∏ j ∈ Finset.univ.erase i, (Polynomial.C (k j) - Polynomial.X)).natDegree ≤
          m.succ := by
      refine (Polynomial.natDegree_mul_le).trans ?_
      rw [Polynomial.natDegree_X]
      have hsum_le :
          (∑ i : Fin m.succ,
            Polynomial.C (-multivariateExp k i) *
              ∏ j ∈ Finset.univ.erase i, (Polynomial.C (k j) - Polynomial.X)).natDegree ≤ m := by
        refine (Polynomial.natDegree_sum_le Finset.univ _).trans ?_
        rw [Finset.fold_max_le]
        refine ⟨Nat.zero_le _, fun i _ ↦ (Polynomial.natDegree_C_mul_le _ _).trans ?_⟩
        have hcard : #((Finset.univ : Finset (Fin m.succ)).erase i) = m := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
            Nat.succ_sub_one]
        simpa [hcard] using hdeg_prod_lin ((Finset.univ : Finset (Fin m.succ)).erase i)
      linarith
    have hP_deg : P.natDegree ≤ m.succ := by
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · rw [Polynomial.natDegree_C]; exact Nat.zero_le _
      · exact (Polynomial.natDegree_sub_le _ _).trans (max_le hdeg_prod hdeg_sum)
    have hS_card : (insert (0 : ℝ) (Finset.univ.image k)).card = m.succ + 1 := by
      have h0_not_mem : (0 : ℝ) ∉ Finset.univ.image k := by
        simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
        exact fun i hi ↦ hk_ne i hi
      rw [Finset.card_insert_of_notMem h0_not_mem, Finset.card_image_of_injective _ hk_inj,
        Finset.card_univ, Fintype.card_fin, Nat.add_comm]
    have hP_zero : P = 0 :=
      Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' P _ hP_roots (by omega)
    exact (sub_eq_zero.mp hP_zero).symm
  have hcoeff := congrArg (fun p : ℝ[X] ↦ p.coeff m.succ) hQ_eq
  have hC_coeff : (Polynomial.C (∏ i : Fin m.succ, k i)).coeff m.succ = 0 :=
    Polynomial.coeff_C_of_ne_zero (Nat.succ_ne_zero m)
  have hprod_coeff : ∀ (s : Finset (Fin m.succ)),
      (∏ i ∈ s, (Polynomial.C (k i) - Polynomial.X)).coeff s.card = (-1 : ℝ) ^ s.card := by
    intro s
    induction s using Finset.induction with
    | empty => simp
    | @insert a s ha ih =>
      set R : ℝ[X] := ∏ i ∈ s, (Polynomial.C (k i) - Polynomial.X)
      have hR_deg : R.natDegree ≤ s.card := hdeg_prod_lin s
      have hR_hi : R.coeff (s.card + 1) = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le hR_deg)
      rw [Finset.card_insert_of_notMem ha, Finset.prod_insert ha, sub_mul,
        Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul, hR_hi, ih,
        pow_succ']
      ring
  have hsum_coeff : ∀ (s : Finset (Fin m.succ)) (f : Fin m.succ → ℝ[X]),
      (∑ i ∈ s, f i).coeff m = ∑ i ∈ s, (f i).coeff m := by
    intro s f
    induction s using Finset.induction with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]
  have hQ_coeff :
      Q.coeff m.succ = (-1 : ℝ) ^ m.succ * (1 + ∑ i : Fin m.succ, (-multivariateExp k i)) := by
    simp only [Q, Polynomial.coeff_sub, Polynomial.coeff_X_mul]
    rw [hsum_coeff]
    have h1_term : (∏ i : Fin m.succ, (Polynomial.C (k i) - Polynomial.X)).coeff m.succ =
        (-1 : ℝ) ^ m.succ := by
      simpa using hprod_coeff Finset.univ
    rw [h1_term]
    have hsum_terms :
        (∑ i : Fin m.succ,
          (Polynomial.C (-multivariateExp k i) *
            ∏ j ∈ Finset.univ.erase i, (Polynomial.C (k j) - Polynomial.X)).coeff m) =
          (-1 : ℝ) ^ m * ∑ i : Fin m.succ, (-multivariateExp k i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Polynomial.coeff_C_mul]
      have hcard : #((Finset.univ : Finset (Fin m.succ)).erase i) = m := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
          Nat.succ_sub_one]
      have hci : (∏ j ∈ Finset.univ.erase i, (Polynomial.C (k j) - Polynomial.X)).coeff m =
          (-1 : ℝ) ^ m := by
        simpa [hcard] using hprod_coeff ((Finset.univ : Finset (Fin m.succ)).erase i)
      rw [hci]; ring
    rw [hsum_terms, pow_succ']
    ring
  rw [hQ_coeff, hC_coeff, mul_eq_zero] at hcoeff
  rcases hcoeff with hsign | hsum0
  · exact absurd hsign (pow_ne_zero _ (by norm_num))
  · simp only [Finset.sum_neg_distrib] at hsum0
    linarith

/-- **Partial fraction decomposition 1 (`\eqref{pfm1}`)**: for pairwise distinct nonzero `k`,
`negBlowupIntegrand k x = 1 / (-x) + ∑ i, (-multivariateExp k i) / (k i - x)` whenever `x ≠ 0`
and `x ≠ k i` for all `i`. -/
theorem negBlowupIntegrand_eq_partialFraction {n : ℕ} {k : Fin n → ℝ}
    (hk_inj : Function.Injective k) (hk_ne : ∀ i, k i ≠ 0) {x : ℝ} (hx0 : x ≠ 0)
    (hxk : ∀ i, x ≠ k i) :
    negBlowupIntegrand k x =
      1 / (-x) + ∑ i : Fin n, (-multivariateExp k i) / (k i - x) := by
  have hprod_k : (∏ i : Fin n, k i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ hk_ne i
  have hprod_sub : (∏ i : Fin n, (k i - x)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ sub_ne_zero.mpr (hxk i).symm
  have hneg_x : -x ≠ 0 := neg_ne_zero.mpr hx0
  have h_lhs :
      negBlowupIntegrand k x = (∏ i : Fin n, k i) / (-x * ∏ i : Fin n, (k i - x)) := by
    rw [negBlowupIntegrand_apply]
    have hfac : ∀ i : Fin n, 1 - x / k i = (k i - x) / k i := fun i ↦ by
      rw [sub_div, div_self (hk_ne i)]
    have hprod_eq : ∏ i : Fin n, (1 - x / k i) =
        (∏ i : Fin n, (k i - x)) / ∏ i : Fin n, k i := by
      simp_rw [hfac, Finset.prod_div_distrib]
    rw [hprod_eq]
    field_simp [hprod_k, hprod_sub, hneg_x]
  rw [h_lhs, partialFraction_poly_neg hk_inj hk_ne x, sub_div, sub_eq_add_neg]
  congr 1
  · field_simp [hneg_x, hprod_sub]
  · rw [← neg_div, Finset.mul_sum, ← Finset.sum_neg_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsplit : (∏ j : Fin n, (k j - x)) =
        (k i - x) * ∏ j ∈ Finset.univ.erase i, (k j - x) :=
      (Finset.mul_prod_erase Finset.univ (fun j ↦ k j - x) (Finset.mem_univ i)).symm
    have hki_x : k i - x ≠ 0 := sub_ne_zero.mpr (hxk i).symm
    have herase_ne : (∏ j ∈ Finset.univ.erase i, (k j - x)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ ↦ sub_ne_zero.mpr (hxk j).symm
    rw [hsplit]
    field_simp [hx0, hneg_x, hki_x, herase_ne]

/-- **Polynomial partial-fraction identity 2**: multiplying `\eqref{cnsq1}` by `(-1)^n` gives
`∏ i, k i = (-1)^n * ∏ i, (x - k i) + x * ∑ i, ((-1)^(n + 1) * a_i) * ∏ j ≠ i, (x - k j)`. -/
theorem partialFraction_poly_pos {n : ℕ} {k : Fin n → ℝ} (hk_inj : Function.Injective k)
    (hk_ne : ∀ i, k i ≠ 0) (x : ℝ) :
    (∏ i : Fin n, k i) =
      (-1 : ℝ) ^ n * (∏ i : Fin n, (x - k i)) +
        x * ∑ i : Fin n,
          ((-1 : ℝ) ^ (n + 1) * multivariateExp k i) *
            ∏ j ∈ Finset.univ.erase i, (x - k j) := by
  have h1 := partialFraction_poly_neg hk_inj hk_ne x
  have hprod_rev : (∏ i : Fin n, (k i - x)) = (-1 : ℝ) ^ n * ∏ i : Fin n, (x - k i) := by
    have hfac : ∀ i : Fin n, k i - x = (-1 : ℝ) * (x - k i) := fun _ ↦ by ring
    simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hsum_rev :
      (∑ i : Fin n, (-multivariateExp k i) * ∏ j ∈ Finset.univ.erase i, (k j - x)) =
        -(∑ i : Fin n,
          ((-1 : ℝ) ^ (n + 1) * multivariateExp k i) *
            ∏ j ∈ Finset.univ.erase i, (x - k j)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases n with _ | m
    · exact absurd i.2 (Nat.not_lt_zero _)
    · have hcard : #((Finset.univ : Finset (Fin m.succ)).erase i) = m := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
          Nat.succ_sub_one]
      have hfac : ∀ j : Fin m.succ, k j - x = (-1 : ℝ) * (x - k j) := fun _ ↦ by ring
      have hsub_prod :
          (∏ j ∈ Finset.univ.erase i, (k j - x)) =
            (-1 : ℝ) ^ m * ∏ j ∈ Finset.univ.erase i, (x - k j) := by
        simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, hcard]
      rw [hsub_prod, pow_succ']
      ring
  rw [h1, hprod_rev, hsum_rev]
  ring

/-- **Partial fraction decomposition 2 (`\eqref{pfm2}`)**: for pairwise distinct nonzero `k`,
`posBlowupIntegrand k x = (-1)^n / x + ∑ i, ((-1)^(n + 1) * multivariateExp k i) / (x - k i)`
whenever `x ≠ 0` and `x ≠ k i` for all `i`. -/
theorem posBlowupIntegrand_eq_partialFraction {n : ℕ} {k : Fin n → ℝ}
    (hk_inj : Function.Injective k) (hk_ne : ∀ i, k i ≠ 0) {x : ℝ} (hx0 : x ≠ 0)
    (hxk : ∀ i, x ≠ k i) :
    posBlowupIntegrand k x =
      (-1 : ℝ) ^ n / x +
        ∑ i : Fin n, ((-1 : ℝ) ^ (n + 1) * multivariateExp k i) / (x - k i) := by
  have hprod_k : (∏ i : Fin n, k i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ hk_ne i
  have hprod_sub : (∏ i : Fin n, (x - k i)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ sub_ne_zero.mpr (hxk i)
  have h_lhs :
      posBlowupIntegrand k x = (∏ i : Fin n, k i) / (x * ∏ i : Fin n, (x - k i)) := by
    rw [posBlowupIntegrand_apply]
    have hfac : ∀ i : Fin n, x / k i - 1 = (x - k i) / k i := fun i ↦ by
      rw [sub_div, div_self (hk_ne i)]
    have hprod_eq : ∏ i : Fin n, (x / k i - 1) =
        (∏ i : Fin n, (x - k i)) / ∏ i : Fin n, k i := by
      simp_rw [hfac, Finset.prod_div_distrib]
    rw [hprod_eq]
    field_simp [hprod_k, hprod_sub, hx0]
  rw [h_lhs, partialFraction_poly_pos hk_inj hk_ne x, add_div]
  congr 1
  · field_simp [hx0, hprod_sub]
  · rw [mul_div_mul_left _ _ hx0, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsplit : (∏ j : Fin n, (x - k j)) =
        (x - k i) * ∏ j ∈ Finset.univ.erase i, (x - k j) :=
      (Finset.mul_prod_erase Finset.univ (fun j ↦ x - k j) (Finset.mem_univ i)).symm
    have hx_ki : x - k i ≠ 0 := sub_ne_zero.mpr (hxk i)
    have herase_ne : (∏ j ∈ Finset.univ.erase i, (x - k j)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ ↦ sub_ne_zero.mpr (hxk j)
    rw [hsplit]
    field_simp [hx_ki, herase_ne]

/-! ### 2. Exact Logarithmic Blow-Up Time Evaluations (`\eqref{vare1}`, `\eqref{vare2}`) -/

private lemma tendsto_sum_atTop_zero {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → ℝ) (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) :
    Tendsto (fun x : ℝ ↦ ∑ i ∈ s, f i x) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    have h0 : (0 : ℝ) = 0 + 0 := by norm_num
    have hsum : (fun x : ℝ ↦ ∑ i ∈ insert a s, f i x) =
        fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hsum, h0]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_comp_neg_Iic_here (y₀ : ℝ) (g : ℝ → ℝ) :
    (∫ y in Iic y₀, g y) = ∫ x in Ioi (-y₀), g (-x) := by
  rw [← setIntegral_congr_set Iio_ae_eq_Iic]
  have hmp := (Measure.measurePreserving_neg volume).setIntegral_preimage_emb
    (Homeomorph.neg ℝ).measurableEmbedding g (Iio y₀)
  have hpre : Neg.neg ⁻¹' Iio y₀ = Ioi (-y₀) := by ext x; simp
  rw [hpre] at hmp
  exact hmp.symm

private lemma integrableOn_const_mul_inv_pow_Ioi {n : ℕ} (hn : 0 < n) (c a : ℝ) (ha : 0 < a) :
    IntegrableOn (fun x : ℝ ↦ c * (x ^ (n + 1))⁻¹) (Ioi a) := by
  have hlt : (-(n + 1 : ℝ)) < -1 := by
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hrpow : IntegrableOn (fun x : ℝ ↦ c * x ^ (-(n + 1 : ℝ))) (Ioi a) :=
    (integrableOn_Ioi_rpow_of_lt hlt ha).const_mul c
  refine hrpow.congr_fun (fun x hx ↦ ?_) measurableSet_Ioi
  have hx_pos : 0 < x := ha.trans (Set.mem_Ioi.mp hx)
  dsimp only
  rw [← Real.rpow_natCast x (n + 1), ← Real.rpow_neg hx_pos.le, Nat.cast_add, Nat.cast_one]

private lemma integral_const_mul_inv_pow_Ioi {n : ℕ} (hn : 0 < n) (c a : ℝ) (ha : 0 < a) :
    (∫ x in Ioi a, c * (x ^ (n + 1))⁻¹) = c / ((n : ℝ) * a ^ n) := by
  let F : ℝ → ℝ := fun x ↦ -c / ((n : ℝ) * x ^ n)
  have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  have hd : ∀ x ∈ Ici a, HasDerivAt F (c * (x ^ (n + 1))⁻¹) x := by
    intro x hx
    have hx_pos : 0 < x := ha.trans_le (mem_Ici.mp hx)
    have hpow : HasDerivAt (fun t : ℝ ↦ t ^ n) ((n : ℝ) * x ^ (n - 1)) x := by
      simpa using (hasDerivAt_pow n x)
    have hinv :
        HasDerivAt (fun t : ℝ ↦ (t ^ n)⁻¹) (-((n : ℝ) * x ^ (n - 1)) / (x ^ n) ^ 2) x :=
      hpow.inv (pow_ne_zero _ hx_pos.ne')
    have hmul :
        HasDerivAt F ((-c / (n : ℝ)) * (-((n : ℝ) * x ^ (n - 1)) / (x ^ n) ^ 2)) x := by
      have hF_eq : F = fun t : ℝ ↦ (-c / (n : ℝ)) * (t ^ n)⁻¹ := by
        ext t; dsimp only [F]; ring
      rw [hF_eq]
      exact hinv.const_mul (-c / (n : ℝ))
    refine hmul.congr_deriv ?_
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    have hx_ne : x ≠ 0 := hx_pos.ne'
    rw [Nat.succ_sub_one, ← pow_mul]
    field_simp [hn_ne, hx_ne]
    calc c * x ^ m * x ^ (m.succ + 1)
        = c * (x ^ (m + 1) * x ^ m.succ) := by rw [pow_succ, pow_succ']; ring
      _ = c * x ^ (m.succ * 2) := by
          rw [← pow_add, show m + 1 + m.succ = m.succ * 2 by omega]
  have hint := integrableOn_const_mul_inv_pow_Ioi hn c a ha
  have htend : Tendsto F atTop (𝓝 0) := by
    have hpow_top : Tendsto (fun x : ℝ ↦ (n : ℝ) * x ^ n) atTop atTop :=
      Tendsto.const_mul_atTop (Nat.cast_pos.mpr hn) (tendsto_pow_atTop hn.ne')
    exact tendsto_const_nhds.div_atTop hpow_top
  have hI := integral_Ioi_of_hasDerivAt_of_tendsto' hd hint htend
  rw [hI, zero_sub]
  dsimp only [F]
  ring

private lemma negBlowupIntegrand_neg_bounds {n : ℕ} (hn : 0 < n) {k : Fin n → ℝ}
    (hk_pos : ∀ i, 0 < k i) {x : ℝ} (hx_pos : 0 < x) :
    0 < negBlowupIntegrand k (-x) ∧
      negBlowupIntegrand k (-x) < (∏ i : Fin n, k i) * (x ^ (n + 1))⁻¹ := by
  have hprod_k : 0 < ∏ i : Fin n, k i := Finset.prod_pos fun i _ ↦ hk_pos i
  have hfac_eq : ∀ i : Fin n, 1 - (-x) / k i = 1 + x / k i := fun i ↦ by ring
  have hfac_lt : ∀ i : Fin n, x / k i < 1 - (-x) / k i := fun i ↦ by
    rw [hfac_eq]
    linarith
  have hfac_pos : ∀ i : Fin n, 0 < x / k i := fun i ↦ div_pos hx_pos (hk_pos i)
  have hprod_pos : 0 < ∏ i : Fin n, (1 - (-x) / k i) :=
    Finset.prod_pos fun i _ ↦ (hfac_pos i).trans (hfac_lt i)
  have hprod_gt : (∏ i : Fin n, (x / k i)) < ∏ i : Fin n, (1 - (-x) / k i) := by
    let h0 : Fin n := ⟨0, hn⟩
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ h0),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ h0)]
    have hrest_pos : 0 < ∏ i ∈ Finset.univ.erase h0, (x / k i) :=
      Finset.prod_pos fun i _ ↦ hfac_pos i
    have hrest_le :
        (∏ i ∈ Finset.univ.erase h0, (x / k i)) ≤
          ∏ i ∈ Finset.univ.erase h0, (1 - (-x) / k i) := by
      induction (Finset.univ.erase h0) using Finset.induction with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        exact mul_le_mul (hfac_lt a).le ih
          (Finset.prod_nonneg fun i _ ↦ (hfac_pos i).le)
          ((hfac_pos a).trans (hfac_lt a)).le
    nlinarith [hfac_pos h0, hfac_lt h0]
  have hprod_xk : (∏ i : Fin n, (x / k i)) = x ^ n / ∏ i : Fin n, k i := by
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hval : negBlowupIntegrand k (-x) = (x * ∏ i : Fin n, (1 - (-x) / k i))⁻¹ := by
    rw [negBlowupIntegrand_apply]
    congr 1
    ring
  rw [hval]
  refine ⟨inv_pos.mpr (mul_pos hx_pos hprod_pos), ?_⟩
  have hrhs_eq :
      (∏ i : Fin n, k i) * (x ^ (n + 1))⁻¹ = (x ^ (n + 1) / ∏ i : Fin n, k i)⁻¹ := by
    rw [inv_div, div_eq_mul_inv, mul_comm]
  rw [hrhs_eq]
  refine inv_strictAnti₀ (div_pos (pow_pos hx_pos _) hprod_k) ?_
  calc x ^ (n + 1) / ∏ i : Fin n, k i
      = x * (x ^ n / ∏ i : Fin n, k i) := by rw [pow_succ']; ring
    _ = x * ∏ i : Fin n, (x / k i) := by rw [hprod_xk]
    _ < x * ∏ i : Fin n, (1 - (-x) / k i) := mul_lt_mul_of_pos_left hprod_gt hx_pos

private lemma posBlowupIntegrand_bounds {n : ℕ} (hn : 0 < n) {k : Fin n → ℝ}
    (hk_pos : ∀ i, 0 < k i) (hk_mono : StrictMono k) {y₀ y : ℝ}
    (hy₀ : k ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ < y₀) (hy : y₀ < y) :
    0 < posBlowupIntegrand k y ∧
      posBlowupIntegrand k y <
        ((∏ i : Fin n, k i) / ∏ i : Fin n, (1 - k i / y₀)) * (y ^ (n + 1))⁻¹ := by
  let ilast : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
  have hy₀_pos : 0 < y₀ := (hk_pos ilast).trans hy₀
  have hy_pos : 0 < y := hy₀_pos.trans hy
  have hprod_k : 0 < ∏ i : Fin n, k i := Finset.prod_pos fun i _ ↦ hk_pos i
  have hfac0_pos : ∀ i : Fin n, 0 < 1 - k i / y₀ := fun i ↦ by
    have hki : k i < y₀ := (hk_mono.monotone (Nat.le_sub_one_of_lt i.2)).trans_lt hy₀
    exact sub_pos.mpr ((div_lt_one hy₀_pos).mpr hki)
  have hfac_lt : ∀ i : Fin n, 1 - k i / y₀ < 1 - k i / y := fun i ↦ by
    have hdiv : k i / y < k i / y₀ := div_lt_div_of_pos_left (hk_pos i) hy₀_pos hy
    linarith
  have hprod0_pos : 0 < ∏ i : Fin n, (1 - k i / y₀) := Finset.prod_pos fun i _ ↦ hfac0_pos i
  have hprod_lt : (∏ i : Fin n, (1 - k i / y₀)) < ∏ i : Fin n, (1 - k i / y) := by
    let h0 : Fin n := ⟨0, hn⟩
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ h0),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ h0)]
    have hrest_pos : 0 < ∏ i ∈ Finset.univ.erase h0, (1 - k i / y₀) :=
      Finset.prod_pos fun i _ ↦ hfac0_pos i
    have hrest_le :
        (∏ i ∈ Finset.univ.erase h0, (1 - k i / y₀)) ≤
          ∏ i ∈ Finset.univ.erase h0, (1 - k i / y) := by
      induction (Finset.univ.erase h0) using Finset.induction with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        exact mul_le_mul (hfac_lt a).le ih
          (Finset.prod_nonneg fun i _ ↦ (hfac0_pos i).le)
          ((hfac0_pos a).trans (hfac_lt a)).le
    nlinarith [hfac0_pos h0, hfac_lt h0]
  have hprod_pos : 0 < ∏ i : Fin n, (1 - k i / y) := hprod0_pos.trans hprod_lt
  have hval :
      posBlowupIntegrand k y =
        (∏ i : Fin n, k i) * (y ^ (n + 1) * ∏ i : Fin n, (1 - k i / y))⁻¹ := by
    rw [posBlowupIntegrand_apply]
    have hfac1 : ∀ i : Fin n, y / k i - 1 = (y - k i) / k i := fun i ↦ by
      rw [sub_div, div_self (hk_pos i).ne']
    have hfac2 : ∀ i : Fin n, 1 - k i / y = (y - k i) / y := fun i ↦ by
      rw [sub_div, div_self hy_pos.ne']
    have hprod1 : ∏ i : Fin n, (y / k i - 1) =
        (∏ i : Fin n, (y - k i)) / ∏ i : Fin n, k i := by
      simp_rw [hfac1, Finset.prod_div_distrib]
    have hprod2 : ∏ i : Fin n, (1 - k i / y) = (∏ i : Fin n, (y - k i)) / y ^ n := by
      simp_rw [hfac2, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
    have hprod_yk_ne : (∏ i : Fin n, (y - k i)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦
        (sub_pos.mpr (((hk_mono.monotone (Nat.le_sub_one_of_lt i.2)).trans_lt hy₀).trans hy)).ne'
    rw [hprod1, hprod2, pow_succ']
    field_simp [hprod_k.ne', hprod_yk_ne, hy_pos.ne']
  rw [hval]
  refine ⟨mul_pos hprod_k (inv_pos.mpr (mul_pos (pow_pos hy_pos _) hprod_pos)), ?_⟩
  have hrhs_eq :
      ((∏ i : Fin n, k i) / ∏ i : Fin n, (1 - k i / y₀)) * (y ^ (n + 1))⁻¹ =
        (∏ i : Fin n, k i) * (y ^ (n + 1) * ∏ i : Fin n, (1 - k i / y₀))⁻¹ := by
    rw [mul_inv, div_eq_mul_inv]
    ring
  rw [hrhs_eq]
  refine mul_lt_mul_of_pos_left (inv_strictAnti₀ (mul_pos (pow_pos hy_pos _) hprod0_pos) ?_)
    hprod_k
  exact mul_lt_mul_of_pos_left hprod_lt (pow_pos hy_pos (n + 1))

private lemma integrableOn_negBlowupIntegrand_neg_Ioi {n : ℕ} (hn : 0 < n) {k : Fin n → ℝ}
    (hk_pos : ∀ i, 0 < k i) {y₀ : ℝ} (hy₀ : y₀ < 0) :
    IntegrableOn (fun x : ℝ ↦ negBlowupIntegrand k (-x)) (Ioi (-y₀)) := by
  have hint_dom := integrableOn_const_mul_inv_pow_Ioi hn (∏ i : Fin n, k i) (-y₀) (neg_pos.mpr hy₀)
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ negBlowupIntegrand k (-x))
      (volume.restrict (Ioi (-y₀))) := by
    have hc_prod :
        ContinuousOn (fun x : ℝ ↦ ∏ i : Fin n, (1 - (-x) / k i)) (Ioi (-y₀)) :=
      continuousOn_finsetProd _ fun i _ ↦
        (continuous_const.sub (continuous_neg.div_const (k i))).continuousOn
    have hc : ContinuousOn (fun x : ℝ ↦ negBlowupIntegrand k (-x)) (Ioi (-y₀)) := by
      simp_rw [negBlowupIntegrand_apply]
      have hx_neg : ContinuousOn (fun x : ℝ ↦ (-1 : ℝ) * (-x)) (Ioi (-y₀)) :=
        (continuous_const.mul continuous_neg).continuousOn
      have hden :
          ContinuousOn (fun x : ℝ ↦ (-1 : ℝ) * (-x) * ∏ i : Fin n, (1 - (-x) / k i))
            (Ioi (-y₀)) :=
        hx_neg.mul hc_prod
      refine hden.inv₀ fun x hx ↦ ?_
      have hx_pos : 0 < x := (neg_pos.mpr hy₀).trans (Set.mem_Ioi.mp hx)
      have hprod : 0 < ∏ i : Fin n, (1 - (-x) / k i) := Finset.prod_pos fun i _ ↦ by
        have hdiv : 0 < x / k i := div_pos hx_pos (hk_pos i)
        have hrew : 1 - (-x) / k i = 1 + x / k i := by ring
        linarith
      exact mul_ne_zero (mul_ne_zero (by norm_num) (neg_ne_zero.mpr hx_pos.ne')) hprod.ne'
    exact hc.aestronglyMeasurable measurableSet_Ioi
  refine hint_dom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx_pos : 0 < x := (neg_pos.mpr hy₀).trans (Set.mem_Ioi.mp hx)
  obtain ⟨hpos, hlt⟩ := negBlowupIntegrand_neg_bounds hn hk_pos hx_pos
  rw [Real.norm_of_nonneg hpos.le]
  exact hlt.le

private lemma integrableOn_posBlowupIntegrand_Ioi_here {n : ℕ} (hn : 0 < n) {k : Fin n → ℝ}
    (hk_pos : ∀ i, 0 < k i) (hk_mono : StrictMono k) {y₀ : ℝ}
    (hy₀ : k ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ < y₀) :
    IntegrableOn (posBlowupIntegrand k) (Ioi y₀) := by
  let ilast : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
  have hy₀_pos : 0 < y₀ := (hk_pos ilast).trans hy₀
  have hint_dom := integrableOn_const_mul_inv_pow_Ioi hn
    ((∏ i : Fin n, k i) / ∏ i : Fin n, (1 - k i / y₀)) y₀ hy₀_pos
  have hmeas : AEStronglyMeasurable (posBlowupIntegrand k) (volume.restrict (Ioi y₀)) := by
    have hc : ContinuousOn (posBlowupIntegrand k) (Ioi y₀) := by
      refine ContinuousOn.inv₀ ?_ ?_
      · refine (continuousOn_id (s := Ioi y₀)).mul ?_
        exact continuousOn_finsetProd _ fun i _ ↦
          ((continuousOn_id (s := Ioi y₀)).div_const (k i)).sub continuousOn_const
      · intro y hy
        have hy_gt : k ilast < y := hy₀.trans (Set.mem_Ioi.mp hy)
        have hy_pos : 0 < y := (hk_pos ilast).trans hy_gt
        have hprod : 0 < ∏ i : Fin n, (y / k i - 1) := Finset.prod_pos fun i _ ↦ by
          have hki : k i ≤ k ilast := hk_mono.monotone (Nat.le_sub_one_of_lt i.2)
          exact sub_pos.mpr ((one_lt_div (hk_pos i)).mpr (hki.trans_lt hy_gt))
        exact (mul_pos hy_pos hprod).ne'
    exact hc.aestronglyMeasurable measurableSet_Ioi
  refine hint_dom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  obtain ⟨hpos, hlt⟩ := posBlowupIntegrand_bounds hn hk_pos hk_mono hy₀ (Set.mem_Ioi.mp hy)
  rw [Real.norm_of_nonneg hpos.le]
  exact hlt.le

/-- **Strict integral upper bound 1 (`\eqref{0e1aineq}`, `\eqref{0e1bineq}`)**: for `0 < n`,
positive `k`, and `y₀ < 0`,
`∫ y in Iic y₀, negBlowupIntegrand k y < (∏ i, k i) / (n * (-y₀) ^ n)`. -/
theorem integral_negBlowupIntegrand_lt_bound {n : ℕ} (hn : 0 < n) {k : Fin n → ℝ}
    (hk_pos : ∀ i, 0 < k i) {y₀ : ℝ} (hy₀ : y₀ < 0) :
    (∫ y in Iic y₀, negBlowupIntegrand k y) <
      (∏ i : Fin n, k i) / ((n : ℝ) * (-y₀) ^ n) := by
  have hy₀_pos : 0 < -y₀ := neg_pos.mpr hy₀
  rw [integral_comp_neg_Iic_here y₀ (negBlowupIntegrand k),
    ← integral_const_mul_inv_pow_Ioi hn (∏ i : Fin n, k i) (-y₀) hy₀_pos]
  have hf_int := integrableOn_negBlowupIntegrand_neg_Ioi hn hk_pos hy₀
  have hg_int := integrableOn_const_mul_inv_pow_Ioi hn (∏ i : Fin n, k i) (-y₀) hy₀_pos
  have hdiff_int := hg_int.sub hf_int
  have hdiff_pos :
      0 < ∫ x in Ioi (-y₀), (∏ i : Fin n, k i) * (x ^ (n + 1))⁻¹ - negBlowupIntegrand k (-x) := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦
        sub_nonneg.mpr (negBlowupIntegrand_neg_bounds hn hk_pos
          (hy₀_pos.trans (Set.mem_Ioi.mp hx))).2.le) hdiff_int]
    have hsupp :
        Function.support
            (fun x : ℝ ↦ (∏ i : Fin n, k i) * (x ^ (n + 1))⁻¹ - negBlowupIntegrand k (-x)) ∩
          Ioi (-y₀) = Ioi (-y₀) := by
      ext x; simp only [mem_inter_iff, Function.mem_support, and_iff_right_iff_imp]
      intro hx
      exact (sub_pos.mpr (negBlowupIntegrand_neg_bounds hn hk_pos
        (hy₀_pos.trans (Set.mem_Ioi.mp hx))).2).ne'
    rw [hsupp, Real.volume_Ioi]
    exact pos_iff_ne_zero.mpr (by simp)
  rw [integral_sub hg_int hf_int] at hdiff_pos
  linarith

/-- **Strict integral upper bound 2 (`\eqref{0e2ineq}`)**: for `0 < n`, strictly increasing
positive `k`, and `y₀ > k ⟨n - 1, _⟩`,
`∫ y in Ioi y₀, posBlowupIntegrand k y < (∏ i, k i) / (n * y₀ ^ n * ∏ i, (1 - k i / y₀))`. -/
theorem integral_posBlowupIntegrand_lt_bound {n : ℕ} (hn : 0 < n) {k : Fin n → ℝ}
    (hk_pos : ∀ i, 0 < k i) (hk_mono : StrictMono k) {y₀ : ℝ}
    (hy₀ : k ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ < y₀) :
    (∫ y in Ioi y₀, posBlowupIntegrand k y) <
      (∏ i : Fin n, k i) / ((n : ℝ) * y₀ ^ n * ∏ i : Fin n, (1 - k i / y₀)) := by
  let ilast : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
  have hy₀_pos : 0 < y₀ := (hk_pos ilast).trans hy₀
  have heq_div :
      ((∏ i : Fin n, k i) / ∏ i : Fin n, (1 - k i / y₀)) / ((n : ℝ) * y₀ ^ n) =
        (∏ i : Fin n, k i) / ((n : ℝ) * y₀ ^ n * ∏ i : Fin n, (1 - k i / y₀)) := by
    rw [div_div, mul_comm (∏ i : Fin n, (1 - k i / y₀))]
  rw [← heq_div, ← integral_const_mul_inv_pow_Ioi hn
    ((∏ i : Fin n, k i) / ∏ i : Fin n, (1 - k i / y₀)) y₀ hy₀_pos]
  have hf_int := integrableOn_posBlowupIntegrand_Ioi_here hn hk_pos hk_mono hy₀
  have hg_int := integrableOn_const_mul_inv_pow_Ioi hn
    ((∏ i : Fin n, k i) / ∏ i : Fin n, (1 - k i / y₀)) y₀ hy₀_pos
  have hdiff_int := hg_int.sub hf_int
  have hdiff_pos :
      0 < ∫ y in Ioi y₀,
        ((∏ i : Fin n, k i) / ∏ i : Fin n, (1 - k i / y₀)) * (y ^ (n + 1))⁻¹ -
          posBlowupIntegrand k y := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_Ioi fun y hy ↦
        sub_nonneg.mpr (posBlowupIntegrand_bounds hn hk_pos hk_mono hy₀
          (Set.mem_Ioi.mp hy)).2.le) hdiff_int]
    have hsupp :
        Function.support
            (fun y : ℝ ↦
              ((∏ i : Fin n, k i) / ∏ i : Fin n, (1 - k i / y₀)) * (y ^ (n + 1))⁻¹ -
                posBlowupIntegrand k y) ∩ Ioi y₀ = Ioi y₀ := by
      ext y; simp only [mem_inter_iff, Function.mem_support, and_iff_right_iff_imp]
      intro hy
      exact (sub_pos.mpr (posBlowupIntegrand_bounds hn hk_pos hk_mono hy₀
        (Set.mem_Ioi.mp hy)).2).ne'
    rw [hsupp, Real.volume_Ioi]
    exact pos_iff_ne_zero.mpr (by simp)
  rw [integral_sub hg_int hf_int] at hdiff_pos
  linarith

/-- **Improper integral evaluation 1**: for `0 < n`, pairwise distinct positive `k`, and `y₀ < 0`,
`∫ y in Iic y₀, negBlowupIntegrand k y = Real.log (∏ i, (1 + k i / (-y₀)) ^ a_i)`. -/
theorem integral_negBlowupIntegrand_eq_log {n : ℕ} (hn : 0 < n) {k : Fin n → ℝ}
    (hk_pos : ∀ i, 0 < k i) (hk_inj : Function.Injective k) {y₀ : ℝ} (hy₀ : y₀ < 0) :
    (∫ y in Iic y₀, negBlowupIntegrand k y) =
      Real.log (∏ i : Fin n, (1 + k i / (-y₀)) ^ multivariateExp k i) := by
  have hk_ne : ∀ i, k i ≠ 0 := fun i ↦ (hk_pos i).ne'
  let F : ℝ → ℝ := fun x ↦ -∑ i : Fin n, multivariateExp k i * Real.log (1 + k i / x)
  have hd : ∀ x ∈ Ici (-y₀), HasDerivAt F (negBlowupIntegrand k (-x)) x := by
    intro x hx
    have hx_pos : 0 < x := (neg_pos.mpr hy₀).trans_le (mem_Ici.mp hx)
    have hterm : ∀ i : Fin n,
        HasDerivAt (fun t : ℝ ↦ multivariateExp k i * Real.log (1 + k i / t))
          (multivariateExp k i * ((1 / (k i + x)) - 1 / x)) x := by
      intro i
      have hdiv : HasDerivAt (fun t : ℝ ↦ 1 + k i / t) (-k i / x ^ 2) x := by
        simpa [div_eq_mul_inv] using
          ((hasDerivAt_inv hx_pos.ne').const_mul (k i)).const_add (1 : ℝ)
      have hkx_div : 0 < k i / x := div_pos (hk_pos i) hx_pos
      have h1_pos : 0 < 1 + k i / x := by linarith
      have hlog := hdiv.log h1_pos.ne'
      have hval : (-k i / x ^ 2) / (1 + k i / x) = 1 / (k i + x) - 1 / x := by
        have hkx_ne : k i + x ≠ 0 := (add_pos (hk_pos i) hx_pos).ne'
        have h1 : 1 + k i / x = (k i + x) / x := by
          rw [add_comm, add_div, div_self hx_pos.ne', add_comm]
        rw [h1]
        field_simp [hx_pos.ne', hkx_ne]
        ring
      rw [hval] at hlog
      exact hlog.const_mul (multivariateExp k i)
    have hsum := (HasDerivAt.sum (u := Finset.univ) fun i _ ↦ hterm i).neg
    have hF_pi :
        F = -∑ i : Fin n, fun t : ℝ ↦ multivariateExp k i * Real.log (1 + k i / t) := by
      ext t; simp [F]
    rw [hF_pi]
    refine hsum.congr_deriv ?_
    have hneg_x_ne : -x ≠ 0 := neg_ne_zero.mpr hx_pos.ne'
    have hneg_x_ki : ∀ i : Fin n, -x ≠ k i := fun i ↦ ((neg_lt_zero.mpr hx_pos).trans (hk_pos i)).ne
    rw [negBlowupIntegrand_eq_partialFraction hk_inj hk_ne hneg_x_ne hneg_x_ki]
    have hsum_one := sum_multivariateExp_eq_one hn hk_inj hk_ne
    have hexp :
        -(∑ i : Fin n, multivariateExp k i * (1 / (k i + x) - 1 / x)) =
          1 / -(-x) + ∑ i : Fin n, (-multivariateExp k i) / (k i - -x) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_one, one_mul, neg_neg,
        sub_neg_eq_add]
      rw [neg_sub, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    exact hexp
  have hint := integrableOn_negBlowupIntegrand_neg_Ioi hn hk_pos hy₀
  have htend : Tendsto F atTop (𝓝 0) := by
    have hzero : (0 : ℝ) = -0 := by norm_num
    rw [hzero]
    refine Tendsto.neg (tendsto_sum_atTop_zero Finset.univ _ fun i _ ↦ ?_)
    have hlog_tend : Tendsto (fun x : ℝ ↦ Real.log (1 + k i / x)) atTop (𝓝 0) := by
      have harg : Tendsto (fun x : ℝ ↦ 1 + k i / x) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
      rw [add_zero] at harg
      rw [← Real.log_one]
      exact (Real.continuousAt_log one_ne_zero).tendsto.comp harg
    simpa using tendsto_const_nhds.mul hlog_tend
  have hI := integral_Ioi_of_hasDerivAt_of_tendsto' hd hint htend
  rw [integral_comp_neg_Iic_here y₀ (negBlowupIntegrand k), hI, zero_sub]
  dsimp only [F]
  have hbase_pos : ∀ i : Fin n, 0 < 1 + k i / (-y₀) := fun i ↦ by
    have hdiv : 0 < k i / (-y₀) := div_pos (hk_pos i) (neg_pos.mpr hy₀)
    linarith
  rw [neg_neg, Real.log_prod fun i _ ↦
    (Real.rpow_pos_of_pos (hbase_pos i) _).ne']
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.log_rpow (hbase_pos i), mul_comm]

/-- **Exact blow-up time formula (`\eqref{vare1}`, odd `n`)**: for `0 < n`, `Odd n`, strictly
increasing positive `k`, and `y₀ < 0`,
`(posMaxTime k y₀).toReal = Real.log (∏ i, (1 + k i / (-y₀)) ^ (-(-multivariateExp k i)))`. -/
theorem toReal_posMaxTime_eq_log_of_neg_odd {n : ℕ} (hn : 0 < n) {k : Fin n → ℝ}
    (hk_pos : ∀ i, 0 < k i) (hk_mono : StrictMono k) (hn_odd : Odd n) {y₀ : ℝ} (hy₀ : y₀ < 0) :
    (posMaxTime k y₀).toReal =
      Real.log (∏ i : Fin n, (1 + k i / (-y₀)) ^ (-(-multivariateExp k i))) := by
  simp_rw [neg_neg]
  rw [toReal_posMaxTime_eq_integral_of_neg_odd hn hk_pos hk_mono hn_odd hy₀,
    integral_negBlowupIntegrand_eq_log hn hk_pos hk_mono.injective hy₀]

/-- **Exact blow-up time formula (`\eqref{vare1}`, even `n`)**: for `0 < n`, `Even n`, strictly
increasing positive `k`, and `y₀ < 0`,
`(negMaxTime k y₀).toReal = Real.log (∏ i, (1 + k i / (-y₀)) ^ (-(-multivariateExp k i)))`. -/
theorem toReal_negMaxTime_eq_log_of_neg_even {n : ℕ} (hn : 0 < n) {k : Fin n → ℝ}
    (hk_pos : ∀ i, 0 < k i) (hk_mono : StrictMono k) (hn_even : Even n) {y₀ : ℝ} (hy₀ : y₀ < 0) :
    (negMaxTime k y₀).toReal =
      Real.log (∏ i : Fin n, (1 + k i / (-y₀)) ^ (-(-multivariateExp k i))) := by
  simp_rw [neg_neg]
  rw [toReal_negMaxTime_eq_integral_of_neg_even hn hk_pos hk_mono hn_even hy₀,
    integral_negBlowupIntegrand_eq_log hn hk_pos hk_mono.injective hy₀]

/-- **Improper integral evaluation 2**: for `0 < n`, strictly increasing positive `k`, and
`y₀ > k ⟨n - 1, _⟩`,
`∫ x in Ioi y₀, posBlowupIntegrand k x = Real.log (∏ i, (1 - k i / y₀) ^ (-((-1)^(n+1) * a_i)))`. -/
theorem integral_posBlowupIntegrand_eq_log {n : ℕ} (hn : 0 < n) {k : Fin n → ℝ}
    (hk_pos : ∀ i, 0 < k i) (hk_mono : StrictMono k) {y₀ : ℝ}
    (hy₀ : k ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ < y₀) :
    (∫ x in Ioi y₀, posBlowupIntegrand k x) =
      Real.log
        (∏ i : Fin n, (1 - k i / y₀) ^ (-((-1 : ℝ) ^ (n + 1) * multivariateExp k i))) := by
  let ilast : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
  have hk_ne : ∀ i, k i ≠ 0 := fun i ↦ (hk_pos i).ne'
  have hy₀_pos : 0 < y₀ := (hk_pos ilast).trans hy₀
  let G : ℝ → ℝ := fun x ↦
    ∑ i : Fin n, ((-1 : ℝ) ^ (n + 1) * multivariateExp k i) * Real.log (1 - k i / x)
  have hd : ∀ x ∈ Ici y₀, HasDerivAt G (posBlowupIntegrand k x) x := by
    intro x hx
    have hx_gt : k ilast < x := hy₀.trans_le (mem_Ici.mp hx)
    have hx_pos : 0 < x := (hk_pos ilast).trans hx_gt
    have hki_lt : ∀ i : Fin n, k i < x := fun i ↦
      (hk_mono.monotone (Nat.le_sub_one_of_lt i.2)).trans_lt hx_gt
    have hterm : ∀ i : Fin n,
        HasDerivAt (fun t : ℝ ↦
            ((-1 : ℝ) ^ (n + 1) * multivariateExp k i) * Real.log (1 - k i / t))
          (((-1 : ℝ) ^ (n + 1) * multivariateExp k i) * (1 / (x - k i) - 1 / x)) x := by
      intro i
      have hdiv : HasDerivAt (fun t : ℝ ↦ 1 - k i / t) (k i / x ^ 2) x := by
        have h1 : HasDerivAt (fun t : ℝ ↦ k i / t) (-k i / x ^ 2) x := by
          simpa [div_eq_mul_inv] using (hasDerivAt_inv hx_pos.ne').const_mul (k i)
        simpa [sub_eq_add_neg, neg_div] using h1.neg.const_add (1 : ℝ)
      have h1_pos : 0 < 1 - k i / x := sub_pos.mpr ((div_lt_one hx_pos).mpr (hki_lt i))
      have hlog := hdiv.log h1_pos.ne'
      have hval : (k i / x ^ 2) / (1 - k i / x) = 1 / (x - k i) - 1 / x := by
        have hxki_ne : x - k i ≠ 0 := (sub_pos.mpr (hki_lt i)).ne'
        have h1 : 1 - k i / x = (x - k i) / x := by rw [sub_div, div_self hx_pos.ne']
        rw [h1]
        field_simp [hx_pos.ne', hxki_ne]
        ring
      rw [hval] at hlog
      exact hlog.const_mul ((-1 : ℝ) ^ (n + 1) * multivariateExp k i)
    have hsum := HasDerivAt.sum (u := Finset.univ) fun i _ ↦ hterm i
    have hG_pi :
        G = ∑ i : Fin n,
          fun t : ℝ ↦ ((-1 : ℝ) ^ (n + 1) * multivariateExp k i) * Real.log (1 - k i / t) := by
      ext t; simp [G]
    rw [hG_pi]
    refine hsum.congr_deriv ?_
    have hxk_ne : ∀ i : Fin n, x ≠ k i := fun i ↦ (hki_lt i).ne'
    rw [posBlowupIntegrand_eq_partialFraction hk_mono.injective hk_ne hx_pos.ne' hxk_ne]
    have hsum_one := sum_multivariateExp_eq_one hn hk_mono.injective hk_ne
    have hsum1 :
        (∑ i : Fin n, ((-1 : ℝ) ^ (n + 1) * multivariateExp k i) * (1 / (x - k i))) =
          ∑ i : Fin n, ((-1 : ℝ) ^ (n + 1) * multivariateExp k i) / (x - k i) :=
      Finset.sum_congr rfl fun i _ ↦ mul_one_div _ _
    have hsum2 :
        (∑ i : Fin n, (-1 : ℝ) ^ (n + 1) * multivariateExp k i) * (1 / x) =
          -((-1 : ℝ) ^ n / x) := by
      rw [← Finset.mul_sum, hsum_one, mul_one, pow_succ']
      ring
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    rw [hsum1, hsum2]
    ring
  have hint := integrableOn_posBlowupIntegrand_Ioi_here hn hk_pos hk_mono hy₀
  have htend : Tendsto G atTop (𝓝 0) := by
    refine tendsto_sum_atTop_zero Finset.univ _ fun i _ ↦ ?_
    have hlog_tend : Tendsto (fun x : ℝ ↦ Real.log (1 - k i / x)) atTop (𝓝 0) := by
      have harg : Tendsto (fun x : ℝ ↦ 1 - k i / x) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_id)
      rw [sub_zero] at harg
      rw [← Real.log_one]
      exact (Real.continuousAt_log one_ne_zero).tendsto.comp harg
    simpa using tendsto_const_nhds.mul hlog_tend
  have hI := integral_Ioi_of_hasDerivAt_of_tendsto' hd hint htend
  rw [hI, zero_sub]
  dsimp only [G]
  have hbase_pos : ∀ i : Fin n, 0 < 1 - k i / y₀ := fun i ↦ by
    have hki_lt : k i < y₀ := (hk_mono.monotone (Nat.le_sub_one_of_lt i.2)).trans_lt hy₀
    exact sub_pos.mpr ((div_lt_one hy₀_pos).mpr hki_lt)
  rw [Real.log_prod fun i _ ↦ (Real.rpow_pos_of_pos (hbase_pos i) _).ne',
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.log_rpow (hbase_pos i)]
  ring

/-- **Exact blow-up time formula (`\eqref{vare2}`)**: for `0 < n`, strictly increasing positive `k`,
and `y₀ > k ⟨n - 1, _⟩`,
`(negMaxTime k y₀).toReal = Real.log (∏ i, (1 - k i / y₀) ^ (-((-1)^(n + 1) * a_i)))`. -/
theorem toReal_negMaxTime_eq_log_of_gt_last {n : ℕ} (hn : 0 < n) {k : Fin n → ℝ}
    (hk_pos : ∀ i, 0 < k i) (hk_mono : StrictMono k) {y₀ : ℝ}
    (hy₀ : k ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ < y₀) :
    (negMaxTime k y₀).toReal =
      Real.log
        (∏ i : Fin n, (1 - k i / y₀) ^ (-((-1 : ℝ) ^ (n + 1) * multivariateExp k i))) := by
  rw [toReal_negMaxTime_eq_integral_of_gt_last hn hk_pos hk_mono hy₀,
    integral_posBlowupIntegrand_eq_log hn hk_pos hk_mono hy₀]

/-! ### 3. Independent ODE Derivation of the Main Inequality (`\eqref{gen}`) -/

/-- **ODE-based strict multivariate inequality (strictly increasing `x`)**: specializing the
`y₀ < 0` blow-up time bounds (`\eqref{0e1aineq}`, `\eqref{0e1bineq}`, `\eqref{vare1}`) to
`y₀ = -1` and `k = x` yields `∏ i, (1 + x i) ^ a_i < exp ((1 / n) * ∏ i, x i)` for strictly
increasing positive `x`. -/
private theorem ode_prod_one_add_rpow_multivariateExp_lt_exp_of_strictMono {n : ℕ} (hn : 0 < n)
    {x : Fin n → ℝ} (hx_mono : StrictMono x) (hx_pos : ∀ i, 0 < x i) :
    (∏ i : Fin n, (1 + x i) ^ multivariateExp x i) <
      Real.exp ((1 / (n : ℝ)) * ∏ i : Fin n, x i) := by
  have hy₀ : (-1 : ℝ) < 0 := by norm_num
  have h_bound := integral_negBlowupIntegrand_lt_bound hn hx_pos hy₀
  rw [integral_negBlowupIntegrand_eq_log hn hx_pos hx_mono.injective hy₀] at h_bound
  have h_log_lt :
      Real.log (∏ i : Fin n, (1 + x i) ^ multivariateExp x i) <
        (1 / (n : ℝ)) * ∏ i : Fin n, x i := by
    have h_eq :
        Real.log (∏ i : Fin n, (1 + x i / (-(-1 : ℝ))) ^ multivariateExp x i) =
          Real.log (∏ i : Fin n, (1 + x i) ^ multivariateExp x i) := by
      congr 1
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [neg_neg, div_one]
    have h_rhs :
        (∏ i : Fin n, x i) / ((n : ℝ) * (-(-1 : ℝ)) ^ n) = (1 / (n : ℝ)) * ∏ i : Fin n, x i := by
      rw [neg_neg, one_pow, mul_one, one_div_mul_eq_div]
    rwa [h_eq, h_rhs] at h_bound
  have hprod_pos : 0 < ∏ i : Fin n, (1 + x i) ^ multivariateExp x i :=
    Finset.prod_pos fun i _ ↦ Real.rpow_pos_of_pos (by linarith [hx_pos i]) _
  exact (Real.log_lt_iff_lt_exp hprod_pos).mp h_log_lt

/-- **ODE-based strict multivariate inequality (`\eqref{gen}`, Section 2.2)**: sorting `x` via
`Tuple.sort` and invoking `ode_prod_one_add_rpow_multivariateExp_lt_exp_of_strictMono` yields an
independent ODE proof of `∏ i, (1 + x i) ^ a_i < exp ((1 / n) * ∏ i, x i)` for all pairwise
distinct positive real numbers `x₁, ..., xₙ` (`n > 0`). -/
theorem ode_prod_one_add_rpow_multivariateExp_lt_exp {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ}
    (hx_inj : Function.Injective x) (hx_pos : ∀ i, 0 < x i) :
    (∏ i : Fin n, (1 + x i) ^ multivariateExp x i) <
      Real.exp ((1 / (n : ℝ)) * ∏ i : Fin n, x i) := by
  let σ : Fin n ≃ Fin n := Tuple.sort x
  have hy_mono : StrictMono (x ∘ σ) := Tuple.strictMono_comp_sort hx_inj
  have h_sorted := ode_prod_one_add_rpow_multivariateExp_lt_exp_of_strictMono hn hy_mono
    fun i ↦ hx_pos (σ i)
  have hlhs : (∏ i : Fin n, (1 + (x ∘ σ) i) ^ multivariateExp (x ∘ σ) i) =
      ∏ i : Fin n, (1 + x i) ^ multivariateExp x i := by
    simp_rw [Function.comp_apply, multivariateExp_comp_equiv]
    exact Finset.prod_equiv σ (by simp) (fun _ _ ↦ rfl)
  have hrhs : (∏ i : Fin n, (x ∘ σ) i) = ∏ i : Fin n, x i :=
    Finset.prod_equiv σ (by simp) (fun _ _ ↦ rfl)
  rwa [hlhs, hrhs] at h_sorted

/-- **ODE-based multivariate inequality (`\eqref{gen}`, Section 2.2)**: combining
`ode_prod_one_add_rpow_multivariateExp_lt_exp` with the zero-entry identity gives
`∏ i, (1 + x i) ^ a_i ≤ exp ((1 / n) * ∏ i, x i)` for all pairwise distinct nonnegative reals. -/
theorem ode_prod_one_add_rpow_multivariateExp_le_exp {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ}
    (hx_inj : Function.Injective x) (hx_nonneg : ∀ i, 0 ≤ x i) :
    (∏ i : Fin n, (1 + x i) ^ multivariateExp x i) ≤
      Real.exp ((1 / (n : ℝ)) * ∏ i : Fin n, x i) := by
  by_cases hzero : ∃ i : Fin n, x i = 0
  · obtain ⟨i₀, hi₀⟩ := hzero
    exact (prod_one_add_rpow_multivariateExp_eq_exp_of_eq_zero hx_inj hi₀).le
  · push Not at hzero
    exact (ode_prod_one_add_rpow_multivariateExp_lt_exp hn hx_inj
      (fun i ↦ lt_of_le_of_ne (hx_nonneg i) (hzero i).symm)).le

/-- **ODE-based equality characterization (`\eqref{gen}`, Section 2.2, item 3)**: for pairwise
distinct nonnegative reals `x₁, ..., xₙ` (`n > 0`), equality in `\eqref{gen}` holds if and only
if `x i = 0` for some `i`. -/
theorem ode_prod_one_add_rpow_multivariateExp_eq_exp_iff {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ}
    (hx_inj : Function.Injective x) (hx_nonneg : ∀ i, 0 ≤ x i) :
    (∏ i : Fin n, (1 + x i) ^ multivariateExp x i) =
        Real.exp ((1 / (n : ℝ)) * ∏ i : Fin n, x i) ↔
      ∃ i : Fin n, x i = 0 := by
  refine ⟨fun heq ↦ ?_, fun ⟨i₀, hi₀⟩ ↦
    prod_one_add_rpow_multivariateExp_eq_exp_of_eq_zero hx_inj hi₀⟩
  by_contra hno
  push Not at hno
  exact absurd heq (ode_prod_one_add_rpow_multivariateExp_lt_exp hn hx_inj
    (fun i ↦ lt_of_le_of_ne (hx_nonneg i) (hno i).symm)).ne

/-! ### 4. Upper Escape Regime (`y₀ > k_{n-1}`) Transformation and Companion Inequality -/

/-- **Exact algebraic relation for `x_i = (k_i / y₀) / (1 - k_i / y₀)` (`y₀ > k_{n-1}`)**:
under `0 < n`, `0 < k i`, `StrictMono k`, and `k ⟨n - 1, _⟩ < y₀`, the transformed variables
`x i = (k i / y₀) / (1 - k i / y₀)` are strictly positive and strictly increasing, satisfy
`1 + x i = (1 - k i / y₀)⁻¹`, and relate the partial-fraction exponents `B_i = (-1)^{n+1} a_i(k)`
to `a_i(x)` by `a_i(x) = (-1)^{n-1} (1 - k_i / y₀)^{n-1} B_i` (equivalently
`B_i = (-1)^{n-1} (1 + x_i)^{n-1} a_i(x)`). -/
theorem upperEscape_multivariateExp_relation {n : ℕ} (hn : 0 < n) {k : Fin n → ℝ}
    (hk_pos : ∀ i, 0 < k i) (hk_mono : StrictMono k) {y₀ : ℝ}
    (hy₀ : k ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ < y₀) :
    let x : Fin n → ℝ := fun i ↦ (k i / y₀) / (1 - k i / y₀)
    (∀ i, 0 < x i) ∧ StrictMono x ∧
      (∀ i, 1 + x i = (1 - k i / y₀)⁻¹) ∧
      (∀ i, multivariateExp x i =
        (-1 : ℝ) ^ (n - 1) * (1 - k i / y₀) ^ (n - 1) *
          ((-1 : ℝ) ^ (n + 1) * multivariateExp k i)) ∧
      (∀ i, (-1 : ℝ) ^ (n + 1) * multivariateExp k i =
        (-1 : ℝ) ^ (n - 1) * (1 + x i) ^ (n - 1) * multivariateExp x i) := by
  intro x
  let ilast : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
  have hy₀_pos : 0 < y₀ := (hk_pos ilast).trans hy₀
  have hki_lt : ∀ i : Fin n, k i < y₀ := fun i ↦
    (hk_mono.monotone (Nat.le_sub_one_of_lt i.2)).trans_lt hy₀
  have hden_pos : ∀ i : Fin n, 0 < 1 - k i / y₀ := fun i ↦
    sub_pos.mpr ((div_lt_one hy₀_pos).mpr (hki_lt i))
  have hx_eq_div : ∀ i : Fin n, x i = k i / (y₀ - k i) := fun i ↦ by
    dsimp only [x]
    have h1 : 1 - k i / y₀ = (y₀ - k i) / y₀ := by rw [sub_div, div_self hy₀_pos.ne']
    rw [h1, div_div_div_cancel_right₀ hy₀_pos.ne']
  have hx_pos : ∀ i : Fin n, 0 < x i := fun i ↦ by
    rw [hx_eq_div]
    exact div_pos (hk_pos i) (sub_pos.mpr (hki_lt i))
  have hx_mono : StrictMono x := by
    intro i j hij
    rw [hx_eq_div i, hx_eq_div j, div_lt_div_iff₀ (sub_pos.mpr (hki_lt i)) (sub_pos.mpr (hki_lt j))]
    have hlt := hk_mono hij
    nlinarith [hy₀_pos]
  have hone_add : ∀ i : Fin n, 1 + x i = (1 - k i / y₀)⁻¹ := fun i ↦ by
    dsimp only [x]
    have hne : 1 - k i / y₀ ≠ 0 := (hden_pos i).ne'
    calc 1 + (k i / y₀) / (1 - k i / y₀)
        = ((1 - k i / y₀) + k i / y₀) / (1 - k i / y₀) := by rw [one_add_div hne]
      _ = (1 - k i / y₀)⁻¹ := by ring_nf
  have hrel1 : ∀ i : Fin n, multivariateExp x i =
      (-1 : ℝ) ^ (n - 1) * (1 - k i / y₀) ^ (n - 1) *
        ((-1 : ℝ) ^ (n + 1) * multivariateExp k i) := by
    intro i
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [Nat.succ_sub_one, multivariateExp_apply, multivariateExp_apply]
    have hnum_eq :
        (∏ j ∈ Finset.univ.erase i, x j) =
          (∏ j ∈ Finset.univ.erase i, k j) / ∏ j ∈ Finset.univ.erase i, (y₀ - k j) := by
      simp_rw [hx_eq_div, Finset.prod_div_distrib]
    have hsub_fac : ∀ j : Fin m.succ,
        x j - x i = (y₀ * (k j - k i)) / ((y₀ - k j) * (y₀ - k i)) := fun j ↦ by
      rw [hx_eq_div j, hx_eq_div i]
      have h1 : y₀ - k j ≠ 0 := (sub_pos.mpr (hki_lt j)).ne'
      have h2 : y₀ - k i ≠ 0 := (sub_pos.mpr (hki_lt i)).ne'
      field_simp [h1, h2]
      ring
    have hcard : #((Finset.univ : Finset (Fin m.succ)).erase i) = m := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
        Nat.succ_sub_one]
    have hden_eq :
        (∏ j ∈ Finset.univ.erase i, (x j - x i)) =
          (y₀ ^ m * ∏ j ∈ Finset.univ.erase i, (k j - k i)) /
            ((∏ j ∈ Finset.univ.erase i, (y₀ - k j)) * (y₀ - k i) ^ m) := by
      simp_rw [hsub_fac, Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const, hcard]
    have h1_sub : 1 - k i / y₀ = (y₀ - k i) / y₀ := by rw [sub_div, div_self hy₀_pos.ne']
    have hsign_eq : (-1 : ℝ) ^ m * (-1 : ℝ) ^ (m + 1 + 1) = 1 := by
      rw [← pow_add, show m + (m + 1 + 1) = 2 * (m + 1) by omega, pow_mul]
      norm_num
    have hden_k_ne : (∏ j ∈ Finset.univ.erase i, (k j - k i)) ≠ 0 :=
      prod_sub_erase_ne_zero hk_mono.injective i
    have hprod_yk_ne : (∏ j ∈ Finset.univ.erase i, (y₀ - k j)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ ↦ (sub_pos.mpr (hki_lt j)).ne'
    have hyk_i_ne : y₀ - k i ≠ 0 := (sub_pos.mpr (hki_lt i)).ne'
    rw [hnum_eq, hden_eq, h1_sub, div_pow]
    calc ((∏ j ∈ Finset.univ.erase i, k j) / ∏ j ∈ Finset.univ.erase i, (y₀ - k j)) /
            ((y₀ ^ m * ∏ j ∈ Finset.univ.erase i, (k j - k i)) /
              ((∏ j ∈ Finset.univ.erase i, (y₀ - k j)) * (y₀ - k i) ^ m))
        = ((y₀ - k i) ^ m / y₀ ^ m) *
            ((∏ j ∈ Finset.univ.erase i, k j) / ∏ j ∈ Finset.univ.erase i, (k j - k i)) := by
          field_simp [hden_k_ne, hprod_yk_ne, hyk_i_ne, hy₀_pos.ne']
      _ = ((-1 : ℝ) ^ m * (-1 : ℝ) ^ (m + 1 + 1)) * ((y₀ - k i) ^ m / y₀ ^ m) *
            ((∏ j ∈ Finset.univ.erase i, k j) / ∏ j ∈ Finset.univ.erase i, (k j - k i)) := by
          rw [hsign_eq, one_mul]
      _ = (-1 : ℝ) ^ m * ((y₀ - k i) ^ m / y₀ ^ m) *
            ((-1 : ℝ) ^ (m + 1 + 1) *
              ((∏ j ∈ Finset.univ.erase i, k j) / ∏ j ∈ Finset.univ.erase i, (k j - k i))) := by
          ring
  refine ⟨hx_pos, hx_mono, hone_add, hrel1, fun i ↦ ?_⟩
  rw [hrel1 i, hone_add i, inv_pow]
  have h1_ne : 1 - k i / y₀ ≠ 0 := (hden_pos i).ne'
  have hsign_sq : (-1 : ℝ) ^ (n - 1) * (-1 : ℝ) ^ (n - 1) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  calc (-1 : ℝ) ^ (n + 1) * multivariateExp k i
      = ((-1 : ℝ) ^ (n - 1) * (-1 : ℝ) ^ (n - 1)) *
          (((1 - k i / y₀) ^ (n - 1))⁻¹ * (1 - k i / y₀) ^ (n - 1)) *
          ((-1 : ℝ) ^ (n + 1) * multivariateExp k i) := by
        rw [hsign_sq, inv_mul_cancel₀ (pow_ne_zero _ h1_ne), mul_one, one_mul]
    _ = (-1 : ℝ) ^ (n - 1) * ((1 - k i / y₀) ^ (n - 1))⁻¹ *
          ((-1 : ℝ) ^ (n - 1) * (1 - k i / y₀) ^ (n - 1) *
            ((-1 : ℝ) ^ (n + 1) * multivariateExp k i)) := by
        ring

/-- **Companion inequality from the `y₀ > k_{n-1}` blow-up bound (`\eqref{0e2ineq}` +
`\eqref{vare2}`)**: combining `\eqref{0e2ineq}` with `\eqref{vare2}` under the substitution
`x_i = (k_i / y₀) / (1 - k_i / y₀)` yields
`∏ i, (1 + x i) ^ ((-1)^(n - 1) * (1 + x i)^(n - 1) * multivariateExp x i) < exp ((1/n) * ∏ i, x i)`
for all pairwise distinct positive real numbers `x₁, ..., xₙ` (`n > 0`). -/
theorem upperEscape_companion_ineq {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ}
    (hx_inj : Function.Injective x) (hx_pos : ∀ i, 0 < x i) :
    (∏ i : Fin n,
        (1 + x i) ^ ((-1 : ℝ) ^ (n - 1) * (1 + x i) ^ (n - 1) * multivariateExp x i)) <
      Real.exp ((1 / (n : ℝ)) * ∏ i : Fin n, x i) := by
  let σ : Fin n ≃ Fin n := Tuple.sort x
  have hy_mono : StrictMono (x ∘ σ) := Tuple.strictMono_comp_sort hx_inj
  suffices h_sorted : ∀ {z : Fin n → ℝ}, StrictMono z → (∀ i, 0 < z i) →
      (∏ i : Fin n,
          (1 + z i) ^ ((-1 : ℝ) ^ (n - 1) * (1 + z i) ^ (n - 1) * multivariateExp z i)) <
        Real.exp ((1 / (n : ℝ)) * ∏ i : Fin n, z i) by
    have hs := h_sorted hy_mono (fun i ↦ hx_pos (σ i))
    have hlhs :
        (∏ i : Fin n,
            (1 + (x ∘ σ) i) ^
              ((-1 : ℝ) ^ (n - 1) * (1 + (x ∘ σ) i) ^ (n - 1) * multivariateExp (x ∘ σ) i)) =
          ∏ i : Fin n,
            (1 + x i) ^ ((-1 : ℝ) ^ (n - 1) * (1 + x i) ^ (n - 1) * multivariateExp x i) := by
      simp_rw [Function.comp_apply, multivariateExp_comp_equiv]
      exact Finset.prod_equiv σ (by simp) (fun _ _ ↦ rfl)
    have hrhs : (∏ i : Fin n, (x ∘ σ) i) = ∏ i : Fin n, x i :=
      Finset.prod_equiv σ (by simp) (fun _ _ ↦ rfl)
    rwa [hlhs, hrhs] at hs
  intro z hz_mono hz_pos
  let k : Fin n → ℝ := fun i ↦ z i / (1 + z i)
  have hk_pos : ∀ i : Fin n, 0 < k i := fun i ↦ div_pos (hz_pos i) (by linarith [hz_pos i])
  have hk_lt_one : ∀ i : Fin n, k i < 1 := fun i ↦
    (div_lt_one (by linarith [hz_pos i])).mpr (by linarith)
  have hk_mono : StrictMono k := by
    intro i j hij
    dsimp only [k]
    rw [div_lt_div_iff₀ (by linarith [hz_pos i]) (by linarith [hz_pos j])]
    have hlt := hz_mono hij
    nlinarith
  have hy₀ : k ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ < (1 : ℝ) := hk_lt_one _
  have hbound := integral_posBlowupIntegrand_lt_bound hn hk_pos hk_mono hy₀
  rw [integral_posBlowupIntegrand_eq_log hn hk_pos hk_mono hy₀] at hbound
  obtain ⟨_, _, hone_add, _, hrel2⟩ := upperEscape_multivariateExp_relation hn hk_pos hk_mono hy₀
  have hx_eq_z : (fun i : Fin n ↦ (k i / 1) / (1 - k i / 1)) = z := by
    ext i
    dsimp only [k]
    have h1 : 1 + z i ≠ 0 := (by linarith [hz_pos i] : 0 < 1 + z i).ne'
    field_simp [h1]
    ring
  have h1_sub : ∀ i : Fin n, 1 - k i / 1 = (1 + z i)⁻¹ := fun i ↦ by
    have h := hone_add i
    dsimp only at h
    rw [congrFun hx_eq_z i] at h
    exact inv_eq_iff_eq_inv.mp h.symm
  have hlhs_prod :
      (∏ i : Fin n, (1 - k i / 1) ^ (-((-1 : ℝ) ^ (n + 1) * multivariateExp k i))) =
        ∏ i : Fin n,
          (1 + z i) ^ ((-1 : ℝ) ^ (n - 1) * (1 + z i) ^ (n - 1) * multivariateExp z i) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hB := hrel2 i
    dsimp only at hB
    rw [hx_eq_z, congrFun hx_eq_z i] at hB
    rw [h1_sub i, hB, Real.inv_rpow (by linarith [hz_pos i]),
      ← Real.rpow_neg (by linarith [hz_pos i]), neg_neg]
  have hrhs_eq :
      (∏ i : Fin n, k i) / ((n : ℝ) * (1 : ℝ) ^ n * ∏ i : Fin n, (1 - k i / 1)) =
        (1 / (n : ℝ)) * ∏ i : Fin n, z i := by
    have hprod_z : (∏ i : Fin n, z i) =
        (∏ i : Fin n, k i) / ∏ i : Fin n, (1 - k i / 1) := by
      have hfac : ∀ i : Fin n, z i = k i / (1 - k i / 1) := fun i ↦ by
        have := congrFun hx_eq_z i
        simpa using this.symm
      simp_rw [hfac, Finset.prod_div_distrib]
    have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
    have hden_ne : (∏ i : Fin n, (1 - k i / 1)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ by
        rw [h1_sub i]
        exact inv_ne_zero (by linarith [hz_pos i])
    rw [hprod_z, one_pow]
    field_simp [hn_ne, hden_ne]
  rw [hlhs_prod, hrhs_eq] at hbound
  have hprod_pos : 0 < ∏ i : Fin n,
      (1 + z i) ^ ((-1 : ℝ) ^ (n - 1) * (1 + z i) ^ (n - 1) * multivariateExp z i) :=
    Finset.prod_pos fun i _ ↦ Real.rpow_pos_of_pos (by linarith [hz_pos i]) _
  exact (Real.log_lt_iff_lt_exp hprod_pos).mp hbound

/-- **Explicit `n = 2` demonstration of the `y₀ > k_n` exponent discrepancy**: for `k = ![1, 2]`
and `y₀ = 3` (`x = ![1/2, 2]`), the partial-fraction exponents `B = ![-2, 1]` differ from
`multivariateExp x = ![4/3, -1/3]`, and the companion product `4/3` lies strictly between the
`\eqref{gen}` product `(27/16)^(1/3)` and `exp(1/2)`. -/
theorem upperEscape_exponent_mismatch_fin_two :
    let k : Fin 2 → ℝ := ![1, 2]
    let y₀ : ℝ := 3
    let x : Fin 2 → ℝ := fun i ↦ (k i / y₀) / (1 - k i / y₀)
    x = ![1 / 2, 2] ∧
      (fun i : Fin 2 ↦ (-1 : ℝ) ^ (2 + 1) * multivariateExp k i) = ![-2, 1] ∧
      multivariateExp x = ![4 / 3, -(1 / 3)] ∧
      (∏ i : Fin 2, (1 + x i) ^ multivariateExp x i) <
        (∏ i : Fin 2, (1 - k i / y₀) ^ (-((-1 : ℝ) ^ (2 + 1) * multivariateExp k i))) ∧
      (∏ i : Fin 2, (1 - k i / y₀) ^ (-((-1 : ℝ) ^ (2 + 1) * multivariateExp k i))) <
        Real.exp ((1 / (2 : ℝ)) * ∏ i : Fin 2, x i) := by
  intro k y₀ x
  have hx_val : x = ![1 / 2, 2] := by
    ext i; fin_cases i <;> norm_num [x, k, y₀]
  have hB_val : (fun i : Fin 2 ↦ (-1 : ℝ) ^ (2 + 1) * multivariateExp k i) = ![-2, 1] := by
    ext i; fin_cases i
    · have herase : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
      simp [multivariateExp_apply, herase, k]; norm_num
    · have herase : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
      simp [multivariateExp_apply, herase, k]; norm_num
  have ha_val : multivariateExp x = ![4 / 3, -(1 / 3)] := by
    rw [hx_val]
    ext i; fin_cases i
    · have herase : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
      simp [multivariateExp_apply, herase]; norm_num
    · have herase : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
      simp [multivariateExp_apply, herase]; norm_num
  have hcomp_val :
      (∏ i : Fin 2, (1 - k i / y₀) ^ (-((-1 : ℝ) ^ (2 + 1) * multivariateExp k i))) = 4 / 3 := by
    have hB0 : (-1 : ℝ) ^ (2 + 1) * multivariateExp k 0 = -2 := by
      simpa using congrFun hB_val 0
    have hB1 : (-1 : ℝ) ^ (2 + 1) * multivariateExp k 1 = 1 := by
      simpa using congrFun hB_val 1
    rw [Fin.prod_univ_two, hB0, hB1]
    norm_num [k, y₀]
  have hlhs_cube :
      (∏ i : Fin 2, (1 + x i) ^ multivariateExp x i) ^ (3 : ℕ) = 27 / 16 := by
    have ha0 : multivariateExp x 0 = 4 / 3 := by simpa using congrFun ha_val 0
    have ha1 : multivariateExp x 1 = -(1 / 3) := by simpa using congrFun ha_val 1
    rw [Fin.prod_univ_two, ha0, ha1, hx_val]
    have hb0 : (1 : ℝ) + (![1 / 2, 2] : Fin 2 → ℝ) 0 = 3 / 2 := by norm_num
    have hb1 : (1 : ℝ) + (![1 / 2, 2] : Fin 2 → ℝ) 1 = 3 := by norm_num
    rw [hb0, hb1, mul_pow, ← Real.rpow_natCast ((3 / 2 : ℝ) ^ (4 / 3 : ℝ)) 3,
      ← Real.rpow_natCast ((3 : ℝ) ^ (-(1 / 3 : ℝ))) 3,
      ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)]
    norm_num
  have h_first_lt :
      (∏ i : Fin 2, (1 + x i) ^ multivariateExp x i) <
        ∏ i : Fin 2, (1 - k i / y₀) ^ (-((-1 : ℝ) ^ (2 + 1) * multivariateExp k i)) := by
    rw [hcomp_val]
    have hpow :
        (∏ i : Fin 2, (1 + x i) ^ multivariateExp x i) ^ (3 : ℕ) < (4 / 3 : ℝ) ^ (3 : ℕ) := by
      rw [hlhs_cube]; norm_num
    by_contra hge
    have hle : (4 / 3 : ℝ) ≤ ∏ i : Fin 2, (1 + x i) ^ multivariateExp x i := not_lt.mp hge
    linarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4 / 3) hle 3]
  have h_second_lt :
      (∏ i : Fin 2, (1 - k i / y₀) ^ (-((-1 : ℝ) ^ (2 + 1) * multivariateExp k i))) <
        Real.exp ((1 / (2 : ℝ)) * ∏ i : Fin 2, x i) := by
    rw [hcomp_val, hx_val, Fin.prod_univ_two]
    have hexp_arg : (1 / (2 : ℝ)) * ((![1 / 2, 2] : Fin 2 → ℝ) 0 * (![1 / 2, 2] : Fin 2 → ℝ) 1) =
        1 / 2 := by norm_num
    rw [hexp_arg]
    have hsq : (4 / 3 : ℝ) ^ (2 : ℕ) < (Real.exp (1 / 2 : ℝ)) ^ (2 : ℕ) := by
      rw [← Real.exp_nat_mul]
      have he1 : (2 : ℕ) * (1 / 2 : ℝ) = 1 := by norm_num
      have h16_9 : (4 / 3 : ℝ) ^ (2 : ℕ) = 16 / 9 := by norm_num
      rw [he1, h16_9]
      exact (by norm_num : (16 / 9 : ℝ) < 2.7182818283).trans Real.exp_one_gt_d9
    by_contra hge
    have hle : Real.exp (1 / 2 : ℝ) ≤ 4 / 3 := not_lt.mp hge
    linarith [pow_le_pow_left₀ (Real.exp_pos _).le hle 2]
  exact ⟨hx_val, hB_val, ha_val, h_first_lt, h_second_lt⟩

end Papers.arxiv_2203_08313
