module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jens Walter Fischer,
   "Transcendental solution to linear coefficient non-homogeneous second order recurrence
   relation with constant non-homogenity", arXiv:2204.12136v3 (submitted 2022-04-26, updated
   2022-08-17), https://arxiv.org/abs/2204.12136v3.
   Original paper copyright (c) 2022 Jens Walter Fischer, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.RingTheory.Algebraic.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Real

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.RingTheory.Algebraic.Integral

/-!
# Linear-Coefficient Second-Order Recurrences and Qualitative Asymptotics

Recurrence predicates, affine coefficient rates, constructive sequence evaluations, characteristic
quadratic roots, homogeneous (`\xi = 0`) growth and ratio convergence, uniqueness of bounded
solutions, and sign-based escape criteria for Jens Walter Fischer, *Transcendental solution to
linear coefficient non-homogeneous second order recurrence relation with constant non-homogenity*
(`arXiv:2204.12136v3`).

## Main declarations

* `Papers.arxiv_2204_12136.IsGeneralRecurrenceSol`,
  `Papers.arxiv_2204_12136.IsMinimalPositiveGeneralSol`,
  `Papers.arxiv_2204_12136.IsMainRecurrenceSol`,
  `Papers.arxiv_2204_12136.IsMinimalPositiveMainSol`,
  `Papers.arxiv_2204_12136.isMainRecurrenceSol_iff_general`,
  `Papers.arxiv_2204_12136.isMinimalPositiveMainSol_iff_general`:
  general and main (`a₀ = 0`) recurrences and minimal positive solution predicates.
* `Papers.arxiv_2204_12136.affineRate`, `Papers.arxiv_2204_12136.IsVarNonhomRecurrenceSol`,
  `Papers.arxiv_2204_12136.varNonhomRecSeq`, `Papers.arxiv_2204_12136.mainRecSeq`,
  `Papers.arxiv_2204_12136.mainRecSeq_sub_eq_hom`,
  `Papers.arxiv_2204_12136.mainRecSeq_affine_decomp`,
  `Papers.arxiv_2204_12136.mainRecSeq_ratCast`: affine rates, constructive solutions, affine
  decomposition, and rationality preservation.
* `Papers.arxiv_2204_12136.charPoly`, `Papers.arxiv_2204_12136.charDiscriminant`,
  `Papers.arxiv_2204_12136.lowerCharRoot`, `Papers.arxiv_2204_12136.upperCharRoot`,
  `Papers.arxiv_2204_12136.charConst` and their positivity, ordering, root, reciprocal, and
  `ℚ`-algebraicity theorems (`charDiscriminant_pos`, `lowerCharRoot_pos`, `lowerCharRoot_lt_one`,
  `one_lt_upperCharRoot`, `lowerCharRoot_lt_upperCharRoot`, `eval_charPoly_lowerCharRoot`,
  `eval_charPoly_upperCharRoot`, `charPoly_eval_pos_of_lt_lowerCharRoot`,
  `inv_lowerCharRoot_sub_inv_upperCharRoot`, `lam_mul_inv_sq_lowerCharRoot`,
  `lam_mul_inv_sq_upperCharRoot`, `isAlgebraic_lowerCharRoot`).
* `Papers.arxiv_2204_12136.monotone_and_tendsto_atTop_of_inf_ratio_pos`,
  `Papers.arxiv_2204_12136.monotone_and_tendsto_atTop_of_xi_zero`,
  `Papers.arxiv_2204_12136.geom_lower_bound_of_xi_zero`,
  `Papers.arxiv_2204_12136.initial_le_of_xi_zero`,
  `Papers.arxiv_2204_12136.tendsto_ratio_lowerCharRoot_of_xi_zero`:
  monotonicity, geometric divergence to `∞`, and ratio convergence for `\xi = 0`.
* `Papers.arxiv_2204_12136.eq_of_isBounded_solutions`,
  `Papers.arxiv_2204_12136.eq_of_abs_le_solutions`,
  `Papers.arxiv_2204_12136.mainRecSeq_strictMono_of_pos`,
  `Papers.arxiv_2204_12136.tendsto_atBot_of_exists_neg`,
  `Papers.arxiv_2204_12136.tendsto_atTop_of_pos_unbounded`: uniqueness of bounded solutions,
  initial-value monotonicity, and escape to `-∞` or `+∞`.

## Source correspondence

Corresponds to `Publication_transcendental_positive_sol_Recurrence_order_2.tex`
(`148–295`, `474–480`):
- Eq. (1.1) (`148–153`), Eq. (1.2) (`159–164`), Assumption 1.2 (`166–172`): predicates and
  `affineRate`.
- Proposition 3.1 (`208–217`, proof `226–240`, remark `241`):
  `monotone_and_tendsto_atTop_of_xi_zero`, `geom_lower_bound_of_xi_zero`, `initial_le_of_xi_zero`,
  `monotone_and_tendsto_atTop_of_inf_ratio_pos`.
- Proposition 3.2 (`219–224`, proof `243–258`): `tendsto_ratio_lowerCharRoot_of_xi_zero`.
- Theorem 2.2 (`185–195`): `charPoly`, `charDiscriminant`, `lowerCharRoot`, `upperCharRoot`,
  `charConst`.
- Proposition 3.3 (`260–265`): `eq_of_isBounded_solutions`, `eq_of_abs_le_solutions`.
- Lemma 3.4 (`267–295`): `mainRecSeq_strictMono_of_pos`, `tendsto_atBot_of_exists_neg`,
  `tendsto_atTop_of_pos_unbounded`.
- Section 5 Outlook (`474–480`): `IsVarNonhomRecurrenceSol`, `varNonhomRecSeq`.

## Formalization Notes

- Theorem 2.2 (`186`) states `\underline{a}, \overline{a} ∈ (0, 1)`, whereas
  `\underline{a} ∈ (0, 1)` and `\overline{a} > 1` (`lowerCharRoot_lt_one`,
  `one_lt_upperCharRoot`), since at `1` the quadratic equals `-γ < 0` with `\mu > 0` (`413` uses
  `\overline{a} > 1`).
-/

public section

namespace Papers.arxiv_2204_12136

open Filter
open scoped Topology

/-! ### General and main recurrence predicates -/

section Predicates

private lemma forall_ge_one_iff (P : ℕ → ℕ → Prop) :
    (∀ i ≥ 1, P i (i - 1)) ↔ ∀ i : ℕ, P (i + 1) i := by
  refine ⟨fun h i ↦ h (i + 1) (Nat.succ_pos i), fun h i hi ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi
  simpa [Nat.add_comm] using h k

/-- Solution predicate for the general second-order recurrence with initial values `(q, a)`,
non-homogeneity `alpha`, and coefficient sequences `lamSeq`, `muSeq`, `omegaSeq`. -/
@[expose, nolint defsWithUnderscore]
def IsGeneralRecurrenceSol (lamSeq muSeq omegaSeq : ℕ → ℝ) (q a alpha : ℝ)
    (seq : ℕ → ℝ) : Prop :=
  seq 0 = q ∧ seq 1 = a ∧
    ∀ i ≥ 1, lamSeq i * seq (i + 1) = alpha + omegaSeq i * seq i - muSeq i * seq (i - 1)

/-- Definitional characterization of `Papers.arxiv_2204_12136.IsGeneralRecurrenceSol`. -/
theorem isGeneralRecurrenceSol_def (lamSeq muSeq omegaSeq : ℕ → ℝ) (q a alpha : ℝ) (seq : ℕ → ℝ) :
    IsGeneralRecurrenceSol lamSeq muSeq omegaSeq q a alpha seq ↔ seq 0 = q ∧ seq 1 = a ∧ ∀ i ≥ 1,
      lamSeq i * seq (i + 1) = alpha + omegaSeq i * seq i - muSeq i * seq (i - 1) := Iff.rfl

/-- Shifted-index characterization of `Papers.arxiv_2204_12136.IsGeneralRecurrenceSol`. -/
theorem isGeneralRecurrenceSol_iff (lamSeq muSeq omegaSeq : ℕ → ℝ) (q a alpha : ℝ) (seq : ℕ → ℝ) :
    IsGeneralRecurrenceSol lamSeq muSeq omegaSeq q a alpha seq ↔ seq 0 = q ∧ seq 1 = a ∧ ∀ i : ℕ,
      lamSeq (i + 1) * seq (i + 2) =
        alpha + omegaSeq (i + 1) * seq (i + 1) - muSeq (i + 1) * seq i := by
  rw [isGeneralRecurrenceSol_def, forall_ge_one_iff (fun i j ↦
    lamSeq i * seq (i + 1) = alpha + omegaSeq i * seq i - muSeq i * seq j)]

/-- Minimal positive solution predicate for the general recurrence with `seq 0 = q`. -/
@[expose, nolint defsWithUnderscore]
def IsMinimalPositiveGeneralSol (lamSeq muSeq omegaSeq : ℕ → ℝ) (q alpha : ℝ)
    (seq : ℕ → ℝ) : Prop :=
  IsGeneralRecurrenceSol lamSeq muSeq omegaSeq q (seq 1) alpha seq ∧ (∀ i ≥ 1, 0 < seq i) ∧
    ∀ a : ℝ, ∀ alt : ℕ → ℝ, 0 < a → IsGeneralRecurrenceSol lamSeq muSeq omegaSeq q a alpha alt →
      (∀ i ≥ 1, 0 < alt i) → ∀ i ≥ 1, seq i ≤ alt i

/-- Definitional characterization of `Papers.arxiv_2204_12136.IsMinimalPositiveGeneralSol`. -/
theorem isMinimalPositiveGeneralSol_def (lamSeq muSeq omegaSeq : ℕ → ℝ) (q alpha : ℝ)
    (seq : ℕ → ℝ) : IsMinimalPositiveGeneralSol lamSeq muSeq omegaSeq q alpha seq ↔
      IsGeneralRecurrenceSol lamSeq muSeq omegaSeq q (seq 1) alpha seq ∧ (∀ i ≥ 1, 0 < seq i) ∧
        ∀ a : ℝ, ∀ alt : ℕ → ℝ, 0 < a → IsGeneralRecurrenceSol lamSeq muSeq omegaSeq q a alpha alt →
          (∀ i ≥ 1, 0 < alt i) → ∀ i ≥ 1, seq i ≤ alt i := Iff.rfl

/-- Simplified characterization of `Papers.arxiv_2204_12136.IsMinimalPositiveGeneralSol`. -/
theorem isMinimalPositiveGeneralSol_iff (lamSeq muSeq omegaSeq : ℕ → ℝ) (q alpha : ℝ)
    (seq : ℕ → ℝ) : IsMinimalPositiveGeneralSol lamSeq muSeq omegaSeq q alpha seq ↔
      IsGeneralRecurrenceSol lamSeq muSeq omegaSeq q (seq 1) alpha seq ∧ (∀ i ≥ 1, 0 < seq i) ∧
        ∀ alt : ℕ → ℝ, IsGeneralRecurrenceSol lamSeq muSeq omegaSeq q (alt 1) alpha alt →
          (∀ i ≥ 1, 0 < alt i) → ∀ i ≥ 1, seq i ≤ alt i :=
  ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, fun alt ha hp ↦ h3 (alt 1) alt (hp 1 le_rfl) ha hp⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, fun _ alt _ ha hp ↦ h3 alt (ha.2.1 ▸ ha) hp⟩⟩

/-- Solution predicate for the main recurrence with initial values `(0, a)` and `-xi`. -/
@[expose, nolint defsWithUnderscore]
def IsMainRecurrenceSol (lamSeq muSeq gammaSeq : ℕ → ℝ) (xi a : ℝ) (seq : ℕ → ℝ) :
    Prop :=
  seq 0 = 0 ∧ seq 1 = a ∧ ∀ i ≥ 1, lamSeq i * seq (i + 1) =
    -xi + (lamSeq i + muSeq i + gammaSeq i) * seq i - muSeq i * seq (i - 1)

/-- Definitional characterization of `Papers.arxiv_2204_12136.IsMainRecurrenceSol`. -/
theorem isMainRecurrenceSol_def (lamSeq muSeq gammaSeq : ℕ → ℝ) (xi a : ℝ) (seq : ℕ → ℝ) :
    IsMainRecurrenceSol lamSeq muSeq gammaSeq xi a seq ↔ seq 0 = 0 ∧ seq 1 = a ∧ ∀ i ≥ 1,
      lamSeq i * seq (i + 1) =
        -xi + (lamSeq i + muSeq i + gammaSeq i) * seq i - muSeq i * seq (i - 1) := Iff.rfl

/-- Shifted-index characterization of `Papers.arxiv_2204_12136.IsMainRecurrenceSol`. -/
theorem isMainRecurrenceSol_iff (lamSeq muSeq gammaSeq : ℕ → ℝ) (xi a : ℝ) (seq : ℕ → ℝ) :
    IsMainRecurrenceSol lamSeq muSeq gammaSeq xi a seq ↔ seq 0 = 0 ∧ seq 1 = a ∧ ∀ i : ℕ,
      lamSeq (i + 1) * seq (i + 2) = -xi +
        (lamSeq (i + 1) + muSeq (i + 1) + gammaSeq (i + 1)) * seq (i + 1) -
        muSeq (i + 1) * seq i := by
  rw [isMainRecurrenceSol_def, forall_ge_one_iff (fun i j ↦
    lamSeq i * seq (i + 1) = -xi + (lamSeq i + muSeq i + gammaSeq i) * seq i - muSeq i * seq j)]

/-- Minimal positive solution predicate for the main recurrence. -/
@[expose, nolint defsWithUnderscore]
def IsMinimalPositiveMainSol (lamSeq muSeq gammaSeq : ℕ → ℝ) (xi : ℝ) (seq : ℕ → ℝ) :
    Prop :=
  IsMainRecurrenceSol lamSeq muSeq gammaSeq xi (seq 1) seq ∧ (∀ i ≥ 1, 0 < seq i) ∧
    ∀ a : ℝ, ∀ alt : ℕ → ℝ, 0 < a → IsMainRecurrenceSol lamSeq muSeq gammaSeq xi a alt →
      (∀ i ≥ 1, 0 < alt i) → ∀ i ≥ 1, seq i ≤ alt i

/-- Definitional characterization of `Papers.arxiv_2204_12136.IsMinimalPositiveMainSol`. -/
theorem isMinimalPositiveMainSol_def (lamSeq muSeq gammaSeq : ℕ → ℝ) (xi : ℝ) (seq : ℕ → ℝ) :
    IsMinimalPositiveMainSol lamSeq muSeq gammaSeq xi seq ↔
      IsMainRecurrenceSol lamSeq muSeq gammaSeq xi (seq 1) seq ∧ (∀ i ≥ 1, 0 < seq i) ∧
        ∀ a : ℝ, ∀ alt : ℕ → ℝ, 0 < a → IsMainRecurrenceSol lamSeq muSeq gammaSeq xi a alt →
          (∀ i ≥ 1, 0 < alt i) → ∀ i ≥ 1, seq i ≤ alt i := Iff.rfl

/-- Simplified characterization of `Papers.arxiv_2204_12136.IsMinimalPositiveMainSol`. -/
theorem isMinimalPositiveMainSol_iff (lamSeq muSeq gammaSeq : ℕ → ℝ) (xi : ℝ) (seq : ℕ → ℝ) :
    IsMinimalPositiveMainSol lamSeq muSeq gammaSeq xi seq ↔
      IsMainRecurrenceSol lamSeq muSeq gammaSeq xi (seq 1) seq ∧ (∀ i ≥ 1, 0 < seq i) ∧
        ∀ alt : ℕ → ℝ, IsMainRecurrenceSol lamSeq muSeq gammaSeq xi (alt 1) alt →
          (∀ i ≥ 1, 0 < alt i) → ∀ i ≥ 1, seq i ≤ alt i :=
  ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, fun alt ha hp ↦ h3 (alt 1) alt (hp 1 le_rfl) ha hp⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, fun _ alt _ ha hp ↦ h3 alt (ha.2.1 ▸ ha) hp⟩⟩

/-- Equivalence between `Papers.arxiv_2204_12136.IsMainRecurrenceSol` and
`Papers.arxiv_2204_12136.IsGeneralRecurrenceSol`. -/
theorem isMainRecurrenceSol_iff_general (lamSeq muSeq gammaSeq : ℕ → ℝ) (xi a : ℝ) (seq : ℕ → ℝ) :
    IsMainRecurrenceSol lamSeq muSeq gammaSeq xi a seq ↔ IsGeneralRecurrenceSol lamSeq muSeq
      (fun i ↦ lamSeq i + muSeq i + gammaSeq i) 0 a (-xi) seq := Iff.rfl

/-- Equivalence between `Papers.arxiv_2204_12136.IsMinimalPositiveMainSol` and
`Papers.arxiv_2204_12136.IsMinimalPositiveGeneralSol`. -/
theorem isMinimalPositiveMainSol_iff_general (lamSeq muSeq gammaSeq : ℕ → ℝ) (xi : ℝ)
    (seq : ℕ → ℝ) : IsMinimalPositiveMainSol lamSeq muSeq gammaSeq xi seq ↔
      IsMinimalPositiveGeneralSol lamSeq muSeq (fun i ↦ lamSeq i + muSeq i + gammaSeq i) 0 (-xi)
        seq := Iff.rfl

end Predicates

/-! ### Affine coefficient rates and constructive sequences -/

section Sequences

/-- Affine coefficient rate `i ↦ c * (i + n)` for a base rate `c : ℝ` and shift `n : ℕ`. -/
@[expose, nolint defsWithUnderscore]
def affineRate (c : ℝ) (n i : ℕ) : ℝ := c * ((i + n : ℕ) : ℝ)

/-- Definitional formula for `Papers.arxiv_2204_12136.affineRate`. -/
theorem affineRate_def (c : ℝ) (n i : ℕ) : affineRate c n i = c * ((i + n : ℕ) : ℝ) := rfl

/-- Evaluation of `Papers.arxiv_2204_12136.affineRate` at index `i`. -/
@[simp, grind =] theorem affineRate_apply (c : ℝ) (n i : ℕ) :
    affineRate c n i = c * ((i + n : ℕ) : ℝ) := rfl

private lemma affineRate_pos {c : ℝ} {n i : ℕ} (hc : 0 < c) (hn : 0 < n) :
    0 < affineRate c n i := by rw [affineRate_apply]; exact mul_pos hc (by positivity)

private lemma affineRate_succ_ne_zero {c : ℝ} {n i : ℕ} (hc : c ≠ 0) :
    affineRate c n (i + 1) ≠ 0 := by
  rw [affineRate_apply]; exact mul_ne_zero hc (by norm_cast; omega)

/-- Solution predicate for the affine-rate recurrence with sequence non-homogeneity `xiSeq`. -/
@[expose, nolint defsWithUnderscore]
def IsVarNonhomRecurrenceSol (n : ℕ) (γ lam μ : ℝ) (xiSeq : ℕ → ℝ) (a : ℝ)
    (seq : ℕ → ℝ) : Prop :=
  seq 0 = 0 ∧ seq 1 = a ∧ ∀ i ≥ 1, affineRate lam n i * seq (i + 1) = -xiSeq i +
    (affineRate lam n i + affineRate μ n i + affineRate γ n i) * seq i -
      affineRate μ n i * seq (i - 1)

/-- Definitional characterization of `Papers.arxiv_2204_12136.IsVarNonhomRecurrenceSol`. -/
theorem isVarNonhomRecurrenceSol_def (n : ℕ) (γ lam μ : ℝ) (xiSeq : ℕ → ℝ) (a : ℝ) (seq : ℕ → ℝ) :
    IsVarNonhomRecurrenceSol n γ lam μ xiSeq a seq ↔ seq 0 = 0 ∧ seq 1 = a ∧ ∀ i ≥ 1,
      affineRate lam n i * seq (i + 1) = -xiSeq i +
        (affineRate lam n i + affineRate μ n i + affineRate γ n i) * seq i -
        affineRate μ n i * seq (i - 1) := Iff.rfl

/-- Shifted-index characterization of `Papers.arxiv_2204_12136.IsVarNonhomRecurrenceSol`. -/
theorem isVarNonhomRecurrenceSol_iff (n : ℕ) (γ lam μ : ℝ) (xiSeq : ℕ → ℝ) (a : ℝ) (seq : ℕ → ℝ) :
    IsVarNonhomRecurrenceSol n γ lam μ xiSeq a seq ↔ seq 0 = 0 ∧ seq 1 = a ∧
      ∀ i : ℕ, affineRate lam n (i + 1) * seq (i + 2) = -xiSeq (i + 1) +
        (affineRate lam n (i + 1) + affineRate μ n (i + 1) + affineRate γ n (i + 1)) *
          seq (i + 1) - affineRate μ n (i + 1) * seq i := by
  rw [isVarNonhomRecurrenceSol_def, forall_ge_one_iff (fun i j ↦
    affineRate lam n i * seq (i + 1) = -xiSeq i +
      (affineRate lam n i + affineRate μ n i + affineRate γ n i) * seq i -
      affineRate μ n i * seq j)]

/-- Constant-non-homogeneity specialization of `Papers.arxiv_2204_12136.IsVarNonhomRecurrenceSol`.
-/
theorem isVarNonhomRecurrenceSol_const_iff (n : ℕ) (γ lam μ xi a : ℝ) (seq : ℕ → ℝ) :
    IsVarNonhomRecurrenceSol n γ lam μ (fun _ ↦ xi) a seq ↔
      IsMainRecurrenceSol (affineRate lam n) (affineRate μ n) (affineRate γ n) xi a seq := Iff.rfl

/-- Constructive solution to the affine-rate recurrence with variable non-homogeneity `xiSeq`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def varNonhomRecSeq (n : ℕ) (γ lam μ : ℝ) (xiSeq : ℕ → ℝ) (a : ℝ) :
    ℕ → ℝ
  | 0 => 0
  | 1 => a
  | i + 2 => (-xiSeq (i + 1) + (affineRate lam n (i + 1) + affineRate μ n (i + 1) +
      affineRate γ n (i + 1)) * varNonhomRecSeq n γ lam μ xiSeq a (i + 1) -
      affineRate μ n (i + 1) * varNonhomRecSeq n γ lam μ xiSeq a i) / affineRate lam n (i + 1)

/-- Evaluation of `Papers.arxiv_2204_12136.varNonhomRecSeq` at index `0`. -/
@[simp, grind =] theorem varNonhomRecSeq_zero (n : ℕ) (γ lam μ : ℝ) (xiSeq : ℕ → ℝ) (a : ℝ) :
    varNonhomRecSeq n γ lam μ xiSeq a 0 = 0 := rfl

/-- Evaluation of `Papers.arxiv_2204_12136.varNonhomRecSeq` at index `1`. -/
@[simp, grind =] theorem varNonhomRecSeq_one (n : ℕ) (γ lam μ : ℝ) (xiSeq : ℕ → ℝ) (a : ℝ) :
    varNonhomRecSeq n γ lam μ xiSeq a 1 = a := rfl

/-- Evaluation of `Papers.arxiv_2204_12136.varNonhomRecSeq` at index `i + 2`. -/
@[simp, grind =] theorem varNonhomRecSeq_add_two (n : ℕ) (γ lam μ : ℝ) (xiSeq : ℕ → ℝ) (a : ℝ)
    (i : ℕ) : varNonhomRecSeq n γ lam μ xiSeq a (i + 2) =
      (-xiSeq (i + 1) + (affineRate lam n (i + 1) + affineRate μ n (i + 1) +
        affineRate γ n (i + 1)) * varNonhomRecSeq n γ lam μ xiSeq a (i + 1) -
        affineRate μ n (i + 1) * varNonhomRecSeq n γ lam μ xiSeq a i) /
        affineRate lam n (i + 1) := rfl

/-- Whenever `lam ≠ 0`, `Papers.arxiv_2204_12136.varNonhomRecSeq` solves
`IsVarNonhomRecurrenceSol`. -/
theorem varNonhomRecSeq_isVarNonhomRecurrenceSol {n : ℕ} {γ lam μ : ℝ} {xiSeq : ℕ → ℝ} {a : ℝ}
    (hlam : lam ≠ 0) :
    IsVarNonhomRecurrenceSol n γ lam μ xiSeq a (varNonhomRecSeq n γ lam μ xiSeq a) := by
  rw [isVarNonhomRecurrenceSol_iff]
  exact ⟨rfl, rfl, fun i ↦ by
    rw [varNonhomRecSeq_add_two, mul_div_cancel₀ _ (affineRate_succ_ne_zero hlam)]⟩

/-- Uniqueness of solutions to `Papers.arxiv_2204_12136.IsVarNonhomRecurrenceSol` when `lam ≠ 0`.
-/
theorem eq_varNonhomRecSeq_of_isVarNonhomRecurrenceSol {n : ℕ} {γ lam μ : ℝ} {xiSeq : ℕ → ℝ}
    {a : ℝ} {seq : ℕ → ℝ} (hlam : lam ≠ 0)
    (hsol : IsVarNonhomRecurrenceSol n γ lam μ xiSeq a seq) :
    seq = varNonhomRecSeq n γ lam μ xiSeq a := by
  rw [isVarNonhomRecurrenceSol_iff] at hsol; rcases hsol with ⟨h0, h1, hrec⟩; funext i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    match i with
    | 0 => exact h0
    | 1 => exact h1
    | k + 2 =>
      rw [varNonhomRecSeq_add_two, eq_div_iff (affineRate_succ_ne_zero hlam), mul_comm,
        ← ih (k + 1) (by omega), ← ih k (by omega)]
      exact hrec k

/-- Constructive solution to the affine-rate recurrence with constant non-homogeneity `-xi`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def mainRecSeq (n : ℕ) (γ lam μ xi a : ℝ) : ℕ → ℝ :=
  varNonhomRecSeq n γ lam μ (fun _ ↦ xi) a

/-- Definitional formula for `Papers.arxiv_2204_12136.mainRecSeq`. -/
theorem mainRecSeq_def (n : ℕ) (γ lam μ xi a : ℝ) :
    mainRecSeq n γ lam μ xi a = varNonhomRecSeq n γ lam μ (fun _ ↦ xi) a := rfl

/-- Evaluation of `Papers.arxiv_2204_12136.mainRecSeq` at index `0`. -/
@[simp, grind =] theorem mainRecSeq_zero (n : ℕ) (γ lam μ xi a : ℝ) :
    mainRecSeq n γ lam μ xi a 0 = 0 := rfl

/-- Evaluation of `Papers.arxiv_2204_12136.mainRecSeq` at index `1`. -/
@[simp, grind =] theorem mainRecSeq_one (n : ℕ) (γ lam μ xi a : ℝ) :
    mainRecSeq n γ lam μ xi a 1 = a := rfl

/-- Evaluation of `Papers.arxiv_2204_12136.mainRecSeq` at index `i + 2`. -/
@[simp, grind =] theorem mainRecSeq_add_two (n : ℕ) (γ lam μ xi a : ℝ) (i : ℕ) :
    mainRecSeq n γ lam μ xi a (i + 2) =
      (-xi + (affineRate lam n (i + 1) + affineRate μ n (i + 1) + affineRate γ n (i + 1)) *
        mainRecSeq n γ lam μ xi a (i + 1) -
        affineRate μ n (i + 1) * mainRecSeq n γ lam μ xi a i) / affineRate lam n (i + 1) := rfl

/-- Whenever `lam ≠ 0`, `Papers.arxiv_2204_12136.mainRecSeq` satisfies
`Papers.arxiv_2204_12136.IsMainRecurrenceSol`. -/
theorem mainRecSeq_isMainRecurrenceSol {n : ℕ} {γ lam μ xi a : ℝ} (hlam : lam ≠ 0) :
    IsMainRecurrenceSol (affineRate lam n) (affineRate μ n) (affineRate γ n) xi a
      (mainRecSeq n γ lam μ xi a) := varNonhomRecSeq_isVarNonhomRecurrenceSol hlam

/-- Uniqueness of solutions to `Papers.arxiv_2204_12136.IsMainRecurrenceSol` with affine rates
(`lam ≠ 0`). -/
theorem eq_mainRecSeq_of_isMainRecurrenceSol {n : ℕ} {γ lam μ xi a : ℝ} {seq : ℕ → ℝ}
    (hlam : lam ≠ 0)
    (hsol : IsMainRecurrenceSol (affineRate lam n) (affineRate μ n) (affineRate γ n) xi a seq) :
    seq = mainRecSeq n γ lam μ xi a := eq_varNonhomRecSeq_of_isVarNonhomRecurrenceSol hlam hsol

/-- Difference of two `mainRecSeq` trajectories equals the homogeneous trajectory at `a - a'`. -/
theorem mainRecSeq_sub_eq_hom (n : ℕ) (γ lam μ xi a a' : ℝ) (i : ℕ) :
    mainRecSeq n γ lam μ xi a i - mainRecSeq n γ lam μ xi a' i =
      mainRecSeq n γ lam μ 0 (a - a') i := by
  induction i using Nat.strong_induction_on with
  | ind i ih => match i with
    | 0 => simp | 1 => simp
    | k + 2 => simp only [mainRecSeq_add_two]; rw [← ih (k + 1) (by omega), ← ih k (by omega)]; ring

/-- Affine decomposition of `Papers.arxiv_2204_12136.mainRecSeq` in its second initial value `a`.
-/
theorem mainRecSeq_affine_decomp (n : ℕ) (γ lam μ xi a : ℝ) (i : ℕ) :
    mainRecSeq n γ lam μ xi a i =
      mainRecSeq n γ lam μ 0 1 i * a + mainRecSeq n γ lam μ xi 0 i := by
  induction i using Nat.strong_induction_on with
  | ind i ih => match i with
    | 0 => simp | 1 => simp
    | k + 2 => simp only [mainRecSeq_add_two]; rw [ih (k + 1) (by omega), ih k (by omega)]; ring

/-- If `0 < n`, `0 < lam`, and `γ, lam, μ, xi, a` are rational, then every term of
`Papers.arxiv_2204_12136.mainRecSeq` is rational. -/
theorem mainRecSeq_ratCast {n : ℕ} {γ lam μ xi a : ℝ} (hn : 0 < n) (hlam : 0 < lam)
    (hγ : γ ∈ Set.range ((↑) : ℚ → ℝ)) (hlamq : lam ∈ Set.range ((↑) : ℚ → ℝ))
    (hμ : μ ∈ Set.range ((↑) : ℚ → ℝ)) (hxi : xi ∈ Set.range ((↑) : ℚ → ℝ))
    (ha : a ∈ Set.range ((↑) : ℚ → ℝ)) (i : ℕ) :
    mainRecSeq n γ lam μ xi a i ∈ Set.range ((↑) : ℚ → ℝ) := by
  obtain ⟨qγ, rfl⟩ := hγ; obtain ⟨qlam, rfl⟩ := hlamq; obtain ⟨qμ, rfl⟩ := hμ
  obtain ⟨qxi, rfl⟩ := hxi; obtain ⟨qa, rfl⟩ := ha
  have hqlam : (0 : ℚ) < qlam := by exact_mod_cast hlam
  induction i using Nat.strong_induction_on with
  | ind i ih => match i with
    | 0 => exact ⟨0, by simp⟩ | 1 => exact ⟨qa, by simp⟩
    | k + 2 =>
      obtain ⟨s₁, hs₁⟩ := ih (k + 1) (by omega); obtain ⟨s₀, hs₀⟩ := ih k (by omega)
      have hne_q : qlam * ((k + 1 + n : ℕ) : ℚ) ≠ 0 :=
        (mul_pos hqlam (by positivity : (0 : ℚ) < ((k + 1 + n : ℕ) : ℚ))).ne'
      refine ⟨(-qxi + (qlam * ((k + 1 + n : ℕ) : ℚ) + qμ * ((k + 1 + n : ℕ) : ℚ) +
        qγ * ((k + 1 + n : ℕ) : ℚ)) * s₁ - qμ * ((k + 1 + n : ℕ) : ℚ) * s₀) /
          (qlam * ((k + 1 + n : ℕ) : ℚ)), ?_⟩
      rw [Rat.cast_div]; push_cast; rw [hs₁, hs₀, mainRecSeq_add_two]
      simp only [affineRate_apply]; push_cast
      have hne_r : (qlam : ℝ) * ((k : ℝ) + 1 + (n : ℝ)) ≠ 0 := by
        simpa [Nat.cast_add, Nat.cast_one] using (by exact_mod_cast hne_q :
          ((qlam * ((k + 1 + n : ℕ) : ℚ) : ℚ) : ℝ) ≠ 0)
      field_simp [hne_r]

end Sequences

/-! ### Characteristic quadratic and roots -/

section Characteristic

/-- Characteristic quadratic polynomial `X ↦ μ X² - (lam + μ + γ) X + lam`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def charPoly (γ lam μ : ℝ) : Polynomial ℝ :=
  Polynomial.C μ * Polynomial.X ^ 2 - Polynomial.C (lam + μ + γ) * Polynomial.X + Polynomial.C lam

/-- Definitional formula for `Papers.arxiv_2204_12136.charPoly`. -/
theorem charPoly_def (γ lam μ : ℝ) : charPoly γ lam μ =
    Polynomial.C μ * Polynomial.X ^ 2 - Polynomial.C (lam + μ + γ) * Polynomial.X +
      Polynomial.C lam := rfl

/-- Pointwise evaluation of `Papers.arxiv_2204_12136.charPoly`. -/
@[simp, grind =] theorem eval_charPoly (γ lam μ z : ℝ) :
    (charPoly γ lam μ).eval z = μ * z ^ 2 - (lam + μ + γ) * z + lam := by simp [charPoly]

/-- Discriminant `(lam + μ + γ)² - 4 * lam * μ` of the characteristic quadratic. -/
@[expose, nolint defsWithUnderscore]
def charDiscriminant (γ lam μ : ℝ) : ℝ := (lam + μ + γ) ^ 2 - 4 * lam * μ

/-- Definitional formula for `Papers.arxiv_2204_12136.charDiscriminant`. -/
theorem charDiscriminant_def (γ lam μ : ℝ) :
    charDiscriminant γ lam μ = (lam + μ + γ) ^ 2 - 4 * lam * μ := rfl

/-- Smaller real root `(lam + μ + γ - √Δ) / (2 * μ)` of the characteristic quadratic. -/
@[expose, nolint defsWithUnderscore]
noncomputable def lowerCharRoot (γ lam μ : ℝ) : ℝ :=
  (lam + μ + γ - Real.sqrt (charDiscriminant γ lam μ)) / (2 * μ)

/-- Definitional formula for `Papers.arxiv_2204_12136.lowerCharRoot`. -/
theorem lowerCharRoot_def (γ lam μ : ℝ) : lowerCharRoot γ lam μ =
    (lam + μ + γ - Real.sqrt (charDiscriminant γ lam μ)) / (2 * μ) := rfl

/-- Larger real root `(lam + μ + γ + √Δ) / (2 * μ)` of the characteristic quadratic. -/
@[expose, nolint defsWithUnderscore]
noncomputable def upperCharRoot (γ lam μ : ℝ) : ℝ :=
  (lam + μ + γ + Real.sqrt (charDiscriminant γ lam μ)) / (2 * μ)

/-- Definitional formula for `Papers.arxiv_2204_12136.upperCharRoot`. -/
theorem upperCharRoot_def (γ lam μ : ℝ) : upperCharRoot γ lam μ =
    (lam + μ + γ + Real.sqrt (charDiscriminant γ lam μ)) / (2 * μ) := rfl

/-- Reciprocal square-root discriminant constant `(√Δ)⁻¹`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def charConst (γ lam μ : ℝ) : ℝ :=
  (Real.sqrt (charDiscriminant γ lam μ))⁻¹

/-- Definitional formula for `Papers.arxiv_2204_12136.charConst`. -/
theorem charConst_def (γ lam μ : ℝ) :
    charConst γ lam μ = (Real.sqrt (charDiscriminant γ lam μ))⁻¹ := rfl

private lemma charDiscriminant_nonneg {γ lam μ : ℝ} (hγ : 0 ≤ γ) (hlam : 0 ≤ lam) (hμ : 0 ≤ μ) :
    0 ≤ charDiscriminant γ lam μ := by rw [charDiscriminant_def]; nlinarith [sq_nonneg (lam - μ)]

private lemma lt_sqrt_of_sq_lt {x y : ℝ} (hy : 0 < y) (h : x ^ 2 < y) : x < Real.sqrt y := by
  by_cases hx : x ≤ 0
  · exact lt_of_le_of_lt hx (Real.sqrt_pos.mpr hy)
  · rw [← Real.sqrt_sq (le_of_not_ge hx)]; exact Real.sqrt_lt_sqrt (sq_nonneg _) h

private lemma eval_charPoly_pm {γ lam μ s : ℝ} (hμ : 0 < μ)
    (hsq : s ^ 2 = charDiscriminant γ lam μ) :
    μ * ((lam + μ + γ + s) / (2 * μ)) ^ 2 - (lam + μ + γ) * ((lam + μ + γ + s) / (2 * μ)) + lam =
      0 := by
  rw [charDiscriminant_def] at hsq; field_simp [hμ.ne']; ring_nf; rw [hsq]; ring

/-- The characteristic discriminant is strictly positive whenever `γ > 0` and `lam, μ ≥ 0`. -/
theorem charDiscriminant_pos {γ lam μ : ℝ} (hγ : 0 < γ) (hlam : 0 ≤ lam) (hμ : 0 ≤ μ) :
    0 < charDiscriminant γ lam μ := by
  rw [charDiscriminant_def]
  rw [show (lam + μ + γ) ^ 2 - 4 * lam * μ = (lam - μ) ^ 2 + 2 * γ * (lam + μ) + γ ^ 2 by ring]
  positivity

/-- The smaller characteristic root is strictly positive when `γ ≥ 0`, `lam > 0`, and `μ > 0`. -/
theorem lowerCharRoot_pos {γ lam μ : ℝ} (hγ : 0 ≤ γ) (hlam : 0 < lam) (hμ : 0 < μ) :
    0 < lowerCharRoot γ lam μ := by
  rw [lowerCharRoot_def]
  have hsqrt : Real.sqrt (charDiscriminant γ lam μ) < lam + μ + γ := by
    rw [Real.sqrt_lt' (by linarith), charDiscriminant_def]; nlinarith
  exact div_pos (sub_pos.mpr hsqrt) (by positivity)

/-- The smaller characteristic root lies strictly below `1` when `γ > 0`, `lam ≥ 0`, `μ > 0`. -/
theorem lowerCharRoot_lt_one {γ lam μ : ℝ} (hγ : 0 < γ) (hlam : 0 ≤ lam) (hμ : 0 < μ) :
    lowerCharRoot γ lam μ < 1 := by
  rw [lowerCharRoot_def, div_lt_one (by positivity)]
  linarith [lt_sqrt_of_sq_lt (charDiscriminant_pos hγ hlam hμ.le)
    (by rw [charDiscriminant_def]; nlinarith : (lam + μ + γ - 2 * μ) ^ 2 <
      charDiscriminant γ lam μ)]

/-- The larger characteristic root lies strictly above `1` when `γ > 0`, `lam ≥ 0`, `μ > 0`. -/
theorem one_lt_upperCharRoot {γ lam μ : ℝ} (hγ : 0 < γ) (hlam : 0 ≤ lam) (hμ : 0 < μ) :
    1 < upperCharRoot γ lam μ := by
  rw [upperCharRoot_def, one_lt_div (by positivity)]
  linarith [lt_sqrt_of_sq_lt (charDiscriminant_pos hγ hlam hμ.le)
    (by rw [charDiscriminant_def]; nlinarith : (2 * μ - (lam + μ + γ)) ^ 2 <
      charDiscriminant γ lam μ)]

/-- The smaller characteristic root is strictly less than the larger root when `γ > 0`,
`lam ≥ 0`, and `μ > 0`. -/
theorem lowerCharRoot_lt_upperCharRoot {γ lam μ : ℝ} (hγ : 0 < γ) (hlam : 0 ≤ lam) (hμ : 0 < μ) :
    lowerCharRoot γ lam μ < upperCharRoot γ lam μ := by
  rw [lowerCharRoot_def, upperCharRoot_def]
  exact div_lt_div_of_pos_right (by
    linarith [Real.sqrt_pos.mpr (charDiscriminant_pos hγ hlam hμ.le)]) (by positivity)

/-- `Papers.arxiv_2204_12136.lowerCharRoot` is a root of `Papers.arxiv_2204_12136.charPoly`. -/
theorem eval_charPoly_lowerCharRoot {γ lam μ : ℝ} (hγ : 0 ≤ γ) (hlam : 0 ≤ lam) (hμ : 0 < μ) :
    (charPoly γ lam μ).eval (lowerCharRoot γ lam μ) = 0 := by
  have hsq : (-Real.sqrt (charDiscriminant γ lam μ)) ^ 2 = charDiscriminant γ lam μ := by
    simpa [neg_sq] using Real.sq_sqrt (charDiscriminant_nonneg hγ hlam hμ.le)
  simpa only [eval_charPoly, lowerCharRoot_def, sub_eq_add_neg] using eval_charPoly_pm hμ hsq

/-- `Papers.arxiv_2204_12136.upperCharRoot` is a root of `Papers.arxiv_2204_12136.charPoly`. -/
theorem eval_charPoly_upperCharRoot {γ lam μ : ℝ} (hγ : 0 ≤ γ) (hlam : 0 ≤ lam) (hμ : 0 < μ) :
    (charPoly γ lam μ).eval (upperCharRoot γ lam μ) = 0 := by
  have hsq := Real.sq_sqrt (charDiscriminant_nonneg hγ hlam hμ.le)
  simpa only [eval_charPoly, upperCharRoot_def] using eval_charPoly_pm hμ hsq

/-- For every `z < lowerCharRoot γ lam μ`, the characteristic quadratic evaluates strictly
positively. -/
theorem charPoly_eval_pos_of_lt_lowerCharRoot {γ lam μ z : ℝ} (hγ : 0 ≤ γ) (hlam : 0 ≤ lam)
    (hμ : 0 < μ) (hz : z < lowerCharRoot γ lam μ) :
    0 < μ * z ^ 2 - (lam + μ + γ) * z + lam := by
  have hsq := Real.sq_sqrt (charDiscriminant_nonneg hγ hlam hμ.le)
  have hle : lowerCharRoot γ lam μ ≤ upperCharRoot γ lam μ := by
    rw [lowerCharRoot_def, upperCharRoot_def]
    exact div_le_div_of_nonneg_right (by linarith [Real.sqrt_nonneg (charDiscriminant γ lam μ)])
      (by positivity)
  have hfac : μ * z ^ 2 - (lam + μ + γ) * z + lam =
      μ * (z - lowerCharRoot γ lam μ) * (z - upperCharRoot γ lam μ) := by
    rw [lowerCharRoot_def, upperCharRoot_def]
    generalize hs : Real.sqrt (charDiscriminant γ lam μ) = s at hsq ⊢
    rw [charDiscriminant_def] at hsq; field_simp [hμ.ne']; ring_nf; rw [hsq]; ring
  rw [hfac]
  exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hμ (sub_neg.mpr hz))
    (sub_neg.mpr (lt_of_lt_of_le hz hle))

/-- Difference of the reciprocals of the characteristic roots in terms of
`Papers.arxiv_2204_12136.charConst` and `lam`. -/
theorem inv_lowerCharRoot_sub_inv_upperCharRoot {γ lam μ : ℝ}
    (hγ : 0 < γ) (hlam : 0 < lam) (hμ : 0 < μ) :
    (lowerCharRoot γ lam μ)⁻¹ - (upperCharRoot γ lam μ)⁻¹ = (charConst γ lam μ * lam)⁻¹ := by
  have hr₁ : lowerCharRoot γ lam μ ≠ 0 := (lowerCharRoot_pos hγ.le hlam hμ).ne'
  have hr₂ : upperCharRoot γ lam μ ≠ 0 :=
    (lt_trans (lowerCharRoot_pos hγ.le hlam hμ) (lowerCharRoot_lt_upperCharRoot hγ hlam.le hμ)).ne'
  have hΔ := charDiscriminant_pos hγ hlam.le hμ.le
  have hs : Real.sqrt (charDiscriminant γ lam μ) ≠ 0 := (Real.sqrt_pos.mpr hΔ).ne'
  have hsq := Real.sq_sqrt hΔ.le
  rw [lowerCharRoot_def] at hr₁; rw [upperCharRoot_def] at hr₂
  have hm₁ : lam + μ + γ - Real.sqrt (charDiscriminant γ lam μ) ≠ 0 :=
    fun h ↦ hr₁ (by rw [h, zero_div])
  have hm₂ : lam + μ + γ + Real.sqrt (charDiscriminant γ lam μ) ≠ 0 :=
    fun h ↦ hr₂ (by rw [h, zero_div])
  rw [lowerCharRoot_def, upperCharRoot_def, charConst_def]
  generalize Real.sqrt (charDiscriminant γ lam μ) = s at hm₁ hm₂ hs hsq ⊢
  field_simp [hm₁, hm₂, hs, hlam.ne', hμ.ne']; rw [charDiscriminant_def] at hsq
  have hcube : s ^ 3 = s * ((lam + μ + γ) ^ 2 - 4 * lam * μ) := by rw [pow_succ, hsq]; ring
  linear_combination hcube

/-- Reversed quadratic equation satisfied by `(lowerCharRoot γ lam μ)⁻¹`. -/
theorem lam_mul_inv_sq_lowerCharRoot {γ lam μ : ℝ} (hγ : 0 ≤ γ) (hlam : 0 < lam) (hμ : 0 < μ) :
    lam * (lowerCharRoot γ lam μ)⁻¹ ^ 2 - (lam + μ + γ) * (lowerCharRoot γ lam μ)⁻¹ + μ = 0 := by
  have heval := eval_charPoly_lowerCharRoot hγ hlam.le hμ; rw [eval_charPoly] at heval
  field_simp [(lowerCharRoot_pos hγ hlam hμ).ne']; linarith [heval]

/-- Reversed quadratic equation satisfied by `(upperCharRoot γ lam μ)⁻¹`. -/
theorem lam_mul_inv_sq_upperCharRoot {γ lam μ : ℝ} (hγ : 0 ≤ γ) (hlam : 0 < lam) (hμ : 0 < μ) :
    lam * (upperCharRoot γ lam μ)⁻¹ ^ 2 - (lam + μ + γ) * (upperCharRoot γ lam μ)⁻¹ + μ = 0 := by
  have hrpos : 0 < upperCharRoot γ lam μ := by
    rw [upperCharRoot_def]
    exact div_pos (by linarith [Real.sqrt_nonneg (charDiscriminant γ lam μ)]) (by positivity)
  have heval := eval_charPoly_upperCharRoot hγ hlam.le hμ; rw [eval_charPoly] at heval
  field_simp [hrpos.ne']; linarith [heval]

private lemma isAlgebraic_sqrt {x : ℝ} (hx : IsAlgebraic ℚ x) : IsAlgebraic ℚ (Real.sqrt x) := by
  by_cases hx0 : 0 ≤ x
  · exact IsAlgebraic.of_pow (n := 2) Nat.two_pos (by simpa [Real.sq_sqrt hx0] using hx)
  · rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge hx0)]; exact isAlgebraic_zero

/-- If `γ`, `lam`, `μ` are algebraic over `ℚ` and `μ ≠ 0`, then
`Papers.arxiv_2204_12136.lowerCharRoot γ lam μ` is algebraic over `ℚ`. -/
theorem isAlgebraic_lowerCharRoot {γ lam μ : ℝ}
    (hγ : IsAlgebraic ℚ γ) (hlam : IsAlgebraic ℚ lam) (hμ : IsAlgebraic ℚ μ) (hμ0 : μ ≠ 0) :
    IsAlgebraic ℚ (lowerCharRoot γ lam μ) := by
  let A := Subalgebra.algebraicClosure ℚ ℝ
  have hΔ : charDiscriminant γ lam μ ∈ A := by
    rw [charDiscriminant_def]; exact A.sub_mem (A.pow_mem (A.add_mem (A.add_mem hlam hμ) hγ) 2)
      (A.mul_mem (A.mul_mem (isAlgebraic_natCast 4) hlam) hμ)
  have hnum : lam + μ + γ - Real.sqrt (charDiscriminant γ lam μ) ∈ A :=
    A.sub_mem (A.add_mem (A.add_mem hlam hμ) hγ) (isAlgebraic_sqrt hΔ)
  have hinv : (2 * μ)⁻¹ ∈ A := by
    have hinvOf := @IsAlgebraic.invOf ℚ ℝ _ _ _ (2 * μ)
      (invertibleOfNonzero (mul_ne_zero two_ne_zero hμ0)) (A.mul_mem (isAlgebraic_natCast 2) hμ)
    rwa [invOf_eq_inv] at hinvOf
  rw [lowerCharRoot_def, div_eq_mul_inv]; exact A.mul_mem hnum hinv

end Characteristic

/-! ### Homogeneous regime (`\xi = 0`) -/

section XiZero

private lemma tendsto_atTop_of_geom_shift {f : ℕ → ℝ} {r a : ℝ} {i₀ : ℕ}
    (hr : 1 < r) (ha : 0 < a) (hgeom : ∀ k : ℕ, r ^ k * a ≤ f (i₀ + k)) :
    Tendsto f atTop atTop := by
  have htend : Tendsto (fun k : ℕ ↦ r ^ k * a) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt hr).atTop_mul_const ha
  have hshift : Tendsto (fun k : ℕ ↦ f (k + i₀)) atTop atTop := by
    simpa [Nat.add_comm] using tendsto_atTop_mono hgeom htend
  exact (tendsto_add_atTop_iff_nat i₀).mp hshift

private lemma monotone_and_geom_of_inf_ratio_pos
    {lamSeq muSeq gammaSeq : ℕ → ℝ} {C a : ℝ} {seq : ℕ → ℝ}
    (hlam : ∀ i ≥ 1, 0 < lamSeq i) (hmu : ∀ i ≥ 1, 0 ≤ muSeq i)
    (hC : 0 < C) (hratio : ∀ i ≥ 1, C ≤ gammaSeq i / lamSeq i) (ha : 0 < a)
    (hsol : IsMainRecurrenceSol lamSeq muSeq gammaSeq 0 a seq) :
    Monotone seq ∧ ∀ i : ℕ, (1 + C) ^ i * a ≤ seq (i + 1) := by
  rw [isMainRecurrenceSol_iff] at hsol; rcases hsol with ⟨h0, h1, hrec⟩
  have hstep : ∀ i : ℕ, seq i ≤ seq (i + 1) ∧ 0 ≤ seq i := by
    intro i; induction i with
    | zero => rw [h0, h1]; exact ⟨ha.le, le_rfl⟩
    | succ k ih =>
      have hk1 : 1 ≤ k + 1 := Nat.succ_pos k; have hlam_k := hlam (k + 1) hk1
      have hgam_k := (le_div_iff₀ hlam_k).mp (hratio (k + 1) hk1); have hseq_k := le_trans ih.2 ih.1
      have hrhs := add_nonneg (mul_nonneg (hmu (k + 1) hk1) (sub_nonneg.mpr ih.1))
        (mul_nonneg (le_trans (mul_pos hC hlam_k).le hgam_k) hseq_k)
      have hdiff : lamSeq (k + 1) * (seq (k + 2) - seq (k + 1)) =
          muSeq (k + 1) * (seq (k + 1) - seq k) + gammaSeq (k + 1) * seq (k + 1) := by
        have hk := hrec k; linarith
      exact ⟨sub_nonneg.mp (nonneg_of_mul_nonneg_right (hdiff ▸ hrhs) hlam_k), hseq_k⟩
  refine ⟨monotone_nat_of_le_succ fun i ↦ (hstep i).1, fun i ↦ ?_⟩
  induction i with
  | zero => simp [h1]
  | succ k ih =>
    have hk1 : 1 ≤ k + 1 := Nat.succ_pos k; have hlam_k := hlam (k + 1) hk1
    have hgam_k := (le_div_iff₀ hlam_k).mp (hratio (k + 1) hk1)
    have hseq_k := le_trans (hstep k).2 (hstep k).1
    have hmul_le : lamSeq (k + 1) * ((1 + C) * seq (k + 1)) ≤ lamSeq (k + 1) * seq (k + 2) := by
      have hk := hrec k; have hmu_term := mul_nonneg (hmu (k + 1) hk1) (sub_nonneg.mpr (hstep k).1)
      have hgam_term := mul_le_mul_of_nonneg_right hgam_k hseq_k; linarith
    exact le_trans (le_of_eq (by ring)) ((mul_le_mul_of_nonneg_left ih (by linarith)).trans
      (le_of_mul_le_mul_left hmul_le hlam_k))

/-- Generalized monotony and divergence theorem for the homogeneous (`xi = 0`) recurrence when
`gammaSeq i / lamSeq i` is bounded below by a positive constant `C > 0`. -/
theorem monotone_and_tendsto_atTop_of_inf_ratio_pos
    {lamSeq muSeq gammaSeq : ℕ → ℝ} {C a : ℝ} {seq : ℕ → ℝ}
    (hlam : ∀ i ≥ 1, 0 < lamSeq i) (hmu : ∀ i ≥ 1, 0 ≤ muSeq i)
    (hC : 0 < C) (hratio : ∀ i ≥ 1, C ≤ gammaSeq i / lamSeq i) (ha : 0 < a)
    (hsol : IsMainRecurrenceSol lamSeq muSeq gammaSeq 0 a seq) :
    Monotone seq ∧ Tendsto seq atTop atTop := by
  obtain ⟨hmono, hgeom⟩ := monotone_and_geom_of_inf_ratio_pos hlam hmu hC hratio ha hsol
  exact ⟨hmono, tendsto_atTop_of_geom_shift (r := 1 + C) (by linarith) ha (fun k ↦ by
    simpa [Nat.add_comm] using hgeom k)⟩

private lemma affineRate_ratio_le {n : ℕ} {γ lam : ℝ} (hn : 0 < n) (hlam : 0 < lam) :
    ∀ j ≥ 1, γ / lam ≤ affineRate γ n j / affineRate lam n j := by
  intro j _; rw [affineRate_apply, affineRate_apply]
  have hcast : ((j + n : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [hcast, hlam.ne']; exact le_rfl

/-- Geometric lower bound `(1 + γ / lam) ^ i * a ≤ seq (i + 1)` for solutions of the homogeneous
(`xi = 0`) affine-rate recurrence with `a > 0`. -/
theorem geom_lower_bound_of_xi_zero {n : ℕ} {γ lam μ a : ℝ} {seq : ℕ → ℝ}
    (hn : 0 < n) (hγ : 0 < γ) (hlam : 0 < lam) (hμ : 0 < μ) (ha : 0 < a)
    (hsol : IsMainRecurrenceSol (affineRate lam n) (affineRate μ n) (affineRate γ n) 0 a seq)
    (i : ℕ) : (1 + γ / lam) ^ i * a ≤ seq (i + 1) :=
  (monotone_and_geom_of_inf_ratio_pos (fun _ _ ↦ affineRate_pos hlam hn)
    (fun _ _ ↦ (affineRate_pos hμ hn).le) (div_pos hγ hlam)
    (affineRate_ratio_le hn hlam) ha hsol).2 i

/-- Monotonicity and divergence to `∞` of any solution to the homogeneous (`xi = 0`) affine-rate
recurrence with `a > 0`. -/
theorem monotone_and_tendsto_atTop_of_xi_zero {n : ℕ} {γ lam μ a : ℝ} {seq : ℕ → ℝ}
    (hn : 0 < n) (hγ : 0 < γ) (hlam : 0 < lam) (hμ : 0 < μ) (ha : 0 < a)
    (hsol : IsMainRecurrenceSol (affineRate lam n) (affineRate μ n) (affineRate γ n) 0 a seq) :
    Monotone seq ∧ Tendsto seq atTop atTop :=
  monotone_and_tendsto_atTop_of_inf_ratio_pos (fun _ _ ↦ affineRate_pos hlam hn)
    (fun _ _ ↦ (affineRate_pos hμ hn).le) (div_pos hγ hlam)
    (affineRate_ratio_le hn hlam) ha hsol

/-- Every solution of the homogeneous (`xi = 0`) affine-rate recurrence with `a > 0` satisfies
`a ≤ seq i` for all `i ≥ 1`. -/
theorem initial_le_of_xi_zero {n : ℕ} {γ lam μ a : ℝ} {seq : ℕ → ℝ}
    (hn : 0 < n) (hγ : 0 < γ) (hlam : 0 < lam) (hμ : 0 < μ) (ha : 0 < a)
    (hsol : IsMainRecurrenceSol (affineRate lam n) (affineRate μ n) (affineRate γ n) 0 a seq)
    {i : ℕ} (hi : 1 ≤ i) : a ≤ seq i := by
  simpa [hsol.2.1] using (monotone_and_tendsto_atTop_of_xi_zero hn hγ hlam hμ ha hsol).1 hi

/-- Convergence of `seq i / seq (i + 1)` to `Papers.arxiv_2204_12136.lowerCharRoot` for solutions
of the homogeneous (`xi = 0`) affine-rate recurrence with `a > 0`. -/
theorem tendsto_ratio_lowerCharRoot_of_xi_zero {n : ℕ} {γ lam μ a : ℝ} {seq : ℕ → ℝ}
    (hn : 0 < n) (hγ : 0 < γ) (hlam : 0 < lam) (hμ : 0 < μ) (ha : 0 < a)
    (hsol : IsMainRecurrenceSol (affineRate lam n) (affineRate μ n) (affineRate γ n) 0 a seq) :
    Tendsto (fun i ↦ seq i / seq (i + 1)) atTop (𝓝 (lowerCharRoot γ lam μ)) := by
  let r₁ := lowerCharRoot γ lam μ
  have hr₁_pos := lowerCharRoot_pos hγ.le hlam hμ; have hr₁_lt := lowerCharRoot_lt_one hγ hlam.le hμ
  have hpos : ∀ i ≥ 1, 0 < seq i := fun i hi ↦
    lt_of_lt_of_le ha (initial_le_of_xi_zero hn hγ hlam hμ ha hsol hi)
  let phi : ℝ → ℝ := fun x ↦ lam / (lam + γ + μ - μ * x)
  have hphi_den : ∀ {x : ℝ}, x < 1 → 0 < lam + γ + μ - μ * x :=
    fun hx ↦ by linarith [mul_lt_of_lt_one_right hμ hx]
  have hphi_r₁ : phi r₁ = r₁ := by
    have hev := eval_charPoly_lowerCharRoot hγ.le hlam.le hμ
    rw [eval_charPoly] at hev; dsimp [phi]; rw [div_eq_iff (hphi_den hr₁_lt).ne']; linarith
  have hphi_mono : ∀ {x y : ℝ}, x < y → y < 1 → phi x < phi y := fun hxy hy ↦
    div_lt_div_of_pos_left hlam (hphi_den hy) (by linarith [mul_lt_mul_of_pos_left hxy hμ])
  let z : ℕ → ℝ := fun i ↦ seq i / seq (i + 1)
  have hz0 : z 0 = 0 := by simp [z, hsol.1]
  have hrec_shift := (isMainRecurrenceSol_iff (affineRate lam n) (affineRate μ n)
    (affineRate γ n) 0 a seq).mp hsol
  have hz_step : ∀ i : ℕ, z (i + 1) = phi (z i) := by
    intro i; have h1 := hpos (i + 1) (Nat.succ_pos i); have h2 := hpos (i + 2) (by omega)
    have hrate : (0 : ℝ) < ((i + 1 + n : ℕ) : ℝ) := by positivity
    have hlin : lam * seq (i + 2) = (lam + μ + γ) * seq (i + 1) - μ * seq i := by
      have hi_rec := hrec_shift.2.2 i; simp only [affineRate_apply, neg_zero, zero_add] at hi_rec
      exact mul_left_cancel₀ hrate.ne' (by linarith)
    have hden_ne : lam + γ + μ - μ * z i ≠ 0 := fun hzero ↦ by
      have hz_eq : (lam + γ + μ) * seq (i + 1) - μ * seq i =
          (lam + γ + μ - μ * z i) * seq (i + 1) := by dsimp [z]; field_simp [h1.ne']
      rw [hzero, zero_mul] at hz_eq; linarith [mul_pos hlam h2]
    change seq (i + 1) / seq (i + 2) = lam / (lam + γ + μ - μ * z i)
    rw [eq_div_iff hden_ne]; dsimp [z]; field_simp [h1.ne', h2.ne']; linarith
  have hz_bounds : ∀ i : ℕ, z i < r₁ ∧ z i < z (i + 1) := by
    intro i; induction i with
    | zero =>
      have hz1_pos : 0 < z 1 := by rw [hz_step 0, hz0]; exact div_pos hlam (by linarith)
      rw [hz0]; exact ⟨hr₁_pos, hz1_pos⟩
    | succ k ih =>
      have hk1_lt : z (k + 1) < r₁ := by rw [hz_step k, ← hphi_r₁]; exact hphi_mono ih.1 hr₁_lt
      exact ⟨hk1_lt, by
        rw [hz_step k, hz_step (k + 1)]; exact hphi_mono ih.2 (lt_trans hk1_lt hr₁_lt)⟩
  let L : ℝ := ⨆ i, z i
  have htend_L : Tendsto z atTop (𝓝 L) := tendsto_atTop_ciSup
    (strictMono_nat_of_lt_succ fun i ↦ (hz_bounds i).2).monotone
    ⟨r₁, by rintro _ ⟨i, rfl⟩; exact (hz_bounds i).1.le⟩
  have hL_le : L ≤ r₁ := ciSup_le fun i ↦ (hz_bounds i).1.le
  have hden_L : lam + γ + μ - μ * L ≠ 0 := (hphi_den (lt_of_le_of_lt hL_le hr₁_lt)).ne'
  have hL_eq : L = phi L := by
    refine tendsto_nhds_unique ((tendsto_add_atTop_iff_nat 1).mpr htend_L) ?_
    simp_rw [hz_step]
    exact tendsto_const_nhds.div (tendsto_const_nhds.sub (tendsto_const_nhds.mul htend_L)) hden_L
  have hL_quad : μ * L ^ 2 - (lam + μ + γ) * L + lam = 0 := by
    have hmul := ((div_eq_iff hden_L).mp hL_eq.symm).symm; linarith
  have hnot_lt : ¬ L < r₁ := fun hlt ↦ by
    linarith [charPoly_eval_pos_of_lt_lowerCharRoot hγ.le hlam.le hμ hlt]
  simpa [z, le_antisymm hL_le (le_of_not_gt hnot_lt)] using htend_L

end XiZero

/-! ### Uniqueness of bounded solutions, monotonicity in `a`, and escape lemmas -/

section StabilityAndEscape

/-- At most one initial value `a` yields a solution satisfying a uniform bound `∀ i, |seq i| ≤ M`
for the affine-rate recurrence. -/
theorem eq_of_abs_le_solutions {n : ℕ} {γ lam μ xi a a' : ℝ} {seq seq' : ℕ → ℝ}
    (hn : 0 < n) (hγ : 0 < γ) (hlam : 0 < lam) (hμ : 0 < μ)
    (hseq : IsMainRecurrenceSol (affineRate lam n) (affineRate μ n) (affineRate γ n) xi a seq)
    (hseq' : IsMainRecurrenceSol (affineRate lam n) (affineRate μ n) (affineRate γ n) xi a' seq')
    (hb : ∃ M, ∀ i, |seq i| ≤ M) (hb' : ∃ M', ∀ i, |seq' i| ≤ M') : a = a' := by
  obtain ⟨M, hM⟩ := hb; obtain ⟨M', hM'⟩ := hb'
  have hcontra : ∀ {b b' : ℝ} {s s' : ℕ → ℝ} {Mb Mb' : ℝ},
      IsMainRecurrenceSol (affineRate lam n) (affineRate μ n) (affineRate γ n) xi b s →
      IsMainRecurrenceSol (affineRate lam n) (affineRate μ n) (affineRate γ n) xi b' s' →
      (∀ i, |s i| ≤ Mb) → (∀ i, |s' i| ≤ Mb') → b' < b → False := by
    intro b b' s s' Mb Mb' hs hs' hMs hMs' hlt
    have hs_eq := eq_mainRecSeq_of_isMainRecurrenceSol hlam.ne' hs
    have hs'_eq := eq_mainRecSeq_of_isMainRecurrenceSol hlam.ne' hs'
    have hsub : ∀ i, s i - s' i = mainRecSeq n γ lam μ 0 (b - b') i :=
      fun i ↦ by rw [hs_eq, hs'_eq, mainRecSeq_sub_eq_hom]
    have htend : Tendsto (fun i ↦ s i - s' i) atTop atTop := by
      simp_rw [hsub]; exact (monotone_and_tendsto_atTop_of_xi_zero hn hγ hlam hμ (sub_pos.mpr hlt)
        (mainRecSeq_isMainRecurrenceSol hlam.ne')).2
    obtain ⟨K, hK⟩ := (tendsto_atTop.mp htend (Mb + Mb' + 1)).exists
    linarith [(le_abs_self (s K - s' K)).trans ((abs_sub _ _).trans (add_le_add (hMs K) (hMs' K)))]
  rcases lt_trichotomy a a' with hlt | heq | hgt
  · exact False.elim (hcontra hseq' hseq hM' hM hlt)
  · exact heq
  · exact False.elim (hcontra hseq hseq' hM hM' hgt)

/-- At most one initial value `a` yields a bounded solution (`Bornology.IsBounded`) for the
affine-rate recurrence. -/
theorem eq_of_isBounded_solutions {n : ℕ} {γ lam μ xi a a' : ℝ} {seq seq' : ℕ → ℝ}
    (hn : 0 < n) (hγ : 0 < γ) (hlam : 0 < lam) (hμ : 0 < μ)
    (hseq : IsMainRecurrenceSol (affineRate lam n) (affineRate μ n) (affineRate γ n) xi a seq)
    (hseq' : IsMainRecurrenceSol (affineRate lam n) (affineRate μ n) (affineRate γ n) xi a' seq')
    (hb : Bornology.IsBounded (Set.range seq)) (hb' : Bornology.IsBounded (Set.range seq')) :
    a = a' := by
  obtain ⟨M, hM⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mp hb
  obtain ⟨M', hM'⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mp hb'
  exact eq_of_abs_le_solutions hn hγ hlam hμ hseq hseq'
    ⟨M, fun i ↦ by simpa [Metric.mem_closedBall, Real.dist_eq] using hM ⟨i, rfl⟩⟩
    ⟨M', fun i ↦ by simpa [Metric.mem_closedBall, Real.dist_eq] using hM' ⟨i, rfl⟩⟩

/-- Strict monotonicity of `Papers.arxiv_2204_12136.mainRecSeq` in its second initial value `a`
for `i ≥ 1`. -/
theorem mainRecSeq_strictMono_of_pos {n : ℕ} {γ lam μ xi a a' : ℝ} {i : ℕ}
    (hn : 0 < n) (hγ : 0 < γ) (hlam : 0 < lam) (hμ : 0 < μ) (ha : a' < a) (hi : 1 ≤ i) :
    mainRecSeq n γ lam μ xi a' i < mainRecSeq n γ lam μ xi a i := by
  have hdiff := mainRecSeq_sub_eq_hom n γ lam μ xi a a' i
  have hle := initial_le_of_xi_zero hn hγ hlam hμ (sub_pos.mpr ha)
    (mainRecSeq_isMainRecurrenceSol hlam.ne') hi
  linarith

private lemma step_neg_of_prev {n : ℕ} {γ lam μ xi a : ℝ} {seq : ℕ → ℝ}
    (hn : 0 < n) (hγ : 0 < γ) (hlam : 0 < lam) (hμ : 0 < μ) (hξ : 0 ≤ xi)
    (hsol : IsMainRecurrenceSol (affineRate lam n) (affineRate μ n) (affineRate γ n) xi a seq)
    {i : ℕ} (hi : 1 ≤ i) (hneg : seq i < 0) (hprev : seq i ≤ seq (i - 1)) :
    seq (i + 1) < seq i ∧ (1 + γ / lam) * (-seq i) ≤ -seq (i + 1) := by
  have hlam_i := affineRate_pos hlam hn (i := i); have hmu_i := affineRate_pos hμ hn (i := i)
  have hgam_i := affineRate_pos hγ hn (i := i); have hri := hsol.2.2 i hi
  have h1 := mul_neg_of_pos_of_neg hgam_i hneg
  have h2 := mul_nonpos_of_nonneg_of_nonpos hmu_i.le (sub_nonpos.mpr hprev)
  have hlt : seq (i + 1) < seq i := by
    by_contra hle; push Not at hle; have hnn := mul_nonneg hlam_i.le (sub_nonneg.mpr hle); linarith
  have hrate_eq : affineRate lam n i * (1 + γ / lam) = affineRate lam n i + affineRate γ n i := by
    simp only [affineRate_apply]; field_simp [hlam.ne']
  have hmu_term := mul_nonneg hmu_i.le (sub_nonneg.mpr hprev)
  have hmul_le : affineRate lam n i * ((1 + γ / lam) * (-seq i)) ≤
      affineRate lam n i * (-seq (i + 1)) := by
    calc affineRate lam n i * ((1 + γ / lam) * (-seq i))
        = (affineRate lam n i + affineRate γ n i) * (-seq i) := by rw [← hrate_eq]; ring
      _ ≤ (affineRate lam n i + affineRate γ n i) * (-seq i) +
          affineRate μ n i * (seq (i - 1) - seq i) + xi := by linarith
      _ = affineRate lam n i * (-seq (i + 1)) := by linarith
  exact ⟨hlt, le_of_mul_le_mul_left hmul_le hlam_i⟩

/-- Any solution of the affine-rate recurrence under `n > 0`, `γ, lam, μ > 0`, `xi ≥ 0` that
takes at least one negative value diverges to `-∞`. -/
theorem tendsto_atBot_of_exists_neg {n : ℕ} {γ lam μ xi a : ℝ} {seq : ℕ → ℝ}
    (hn : 0 < n) (hγ : 0 < γ) (hlam : 0 < lam) (hμ : 0 < μ) (hξ : 0 ≤ xi)
    (hsol : IsMainRecurrenceSol (affineRate lam n) (affineRate μ n) (affineRate γ n) xi a seq)
    (hneg : ∃ i₀, seq i₀ < 0) : Tendsto seq atTop atBot := by
  classical
  let i₀ := Nat.find hneg; have hi₀_neg : seq i₀ < 0 := Nat.find_spec hneg
  have hi₀_min : ∀ j < i₀, 0 ≤ seq j := fun j hj ↦ not_lt.mp (Nat.find_min hneg hj)
  have hi₀_pos : 1 ≤ i₀ := by
    by_contra h0; have hs0 : seq i₀ = 0 := (by omega : i₀ = 0) ▸ hsol.1; linarith
  have hprev₀ : seq i₀ ≤ seq (i₀ - 1) := le_trans hi₀_neg.le (hi₀_min (i₀ - 1) (by omega))
  have hchain : ∀ k : ℕ, seq (i₀ + k + 1) < seq (i₀ + k) ∧ seq (i₀ + k) < 0 ∧
      (1 + γ / lam) * (-seq (i₀ + k)) ≤ -seq (i₀ + k + 1) := by
    intro k; induction k with
    | zero =>
      have hs := step_neg_of_prev hn hγ hlam hμ hξ hsol hi₀_pos hi₀_neg hprev₀
      exact ⟨hs.1, hi₀_neg, hs.2⟩
    | succ m ih =>
      have hm1 : 1 ≤ i₀ + m + 1 := by omega
      have hs := step_neg_of_prev hn hγ hlam hμ hξ hsol hm1 (lt_trans ih.1 ih.2.1)
        (by simpa [Nat.add_sub_cancel] using ih.1.le)
      exact ⟨hs.1, lt_trans ih.1 ih.2.1, hs.2⟩
  have hgeom : ∀ k : ℕ, (1 + γ / lam) ^ k * (-seq i₀) ≤ -seq (i₀ + k) := by
    intro k; induction k with | zero => simp | succ m ih =>
      exact le_trans (le_of_eq (by ring))
        ((mul_le_mul_of_nonneg_left ih (by positivity : 0 ≤ 1 + γ / lam)).trans
          (by simpa [Nat.add_assoc] using (hchain m).2.2))
  have htend_neg := tendsto_atTop_of_geom_shift (f := fun k ↦ -seq k) (r := 1 + γ / lam)
    (i₀ := i₀) (by linarith [div_pos hγ hlam]) (neg_pos.mpr hi₀_neg) hgeom
  simpa [Function.comp_def] using tendsto_neg_atTop_atBot.comp htend_neg

private lemma step_pos_of_prev {n : ℕ} {γ lam μ xi a : ℝ} {seq : ℕ → ℝ}
    (hn : 0 < n) (hγ : 0 < γ) (hlam : 0 < lam) (hμ : 0 < μ)
    (hsol : IsMainRecurrenceSol (affineRate lam n) (affineRate μ n) (affineRate γ n) xi a seq)
    {i : ℕ} (hi : 1 ≤ i) (hpos_i : 0 < seq i) (hprev : seq (i - 1) < seq i)
    (hxi : xi < affineRate γ n i * seq i) :
    seq i < seq (i + 1) ∧ xi < affineRate γ n (i + 1) * seq (i + 1) := by
  have hlam_i := affineRate_pos hlam hn (i := i); have hmu_i := affineRate_pos hμ hn (i := i)
  have hri := hsol.2.2 i hi
  have hpos_m := mul_pos hmu_i (sub_pos.mpr hprev); have hpos_x := sub_pos.mpr hxi
  have hlt : seq i < seq (i + 1) := by
    by_contra hle
    have hnp := mul_nonpos_of_nonneg_of_nonpos hlam_i.le (sub_nonpos.mpr (not_lt.mp hle)); linarith
  have hgam_le : affineRate γ n i ≤ affineRate γ n (i + 1) := by
    simp only [affineRate_apply]; gcongr; omega
  exact ⟨hlt, lt_of_lt_of_le hxi ((mul_le_mul_of_nonneg_right hgam_le hpos_i.le).trans
    (mul_le_mul_of_nonneg_left hlt.le (affineRate_pos hγ hn).le))⟩

/-- Any solution of the affine-rate recurrence under `n > 0`, `γ, lam, μ > 0`, `xi ≥ 0` that is
strictly positive on `i ≥ 1` and unbounded above diverges to `+∞`. -/
theorem tendsto_atTop_of_pos_unbounded {n : ℕ} {γ lam μ xi a : ℝ} {seq : ℕ → ℝ}
    (hn : 0 < n) (hγ : 0 < γ) (hlam : 0 < lam) (hμ : 0 < μ) (hξ : 0 ≤ xi)
    (hsol : IsMainRecurrenceSol (affineRate lam n) (affineRate μ n) (affineRate γ n) xi a seq)
    (hpos : ∀ i ≥ 1, 0 < seq i) (hunb : ¬ BddAbove (Set.range seq)) : Tendsto seq atTop atTop := by
  classical
  let C : ℝ := xi / (γ * (n : ℝ)) + 1; have hγn : 0 < γ * (n : ℝ) := mul_pos hγ (by positivity)
  have hC1 : 1 ≤ C := by dsimp [C]; linarith [div_nonneg hξ hγn.le]
  have hex : ∃ i : ℕ, C ≤ seq i := by
    by_contra hnone; push Not at hnone; exact hunb ⟨C, by rintro _ ⟨i, rfl⟩; exact (hnone i).le⟩
  let I := Nat.find hex; have hCI : C ≤ seq I := Nat.find_spec hex
  have hmin : ∀ j < I, seq j < C := fun j hj ↦ not_le.mp (Nat.find_min hex hj)
  have hI_pos : 1 ≤ I := by
    by_contra h0; have hs0 : seq I = 0 := (by omega : I = 0) ▸ hsol.1; linarith
  have hxi_I : xi < affineRate γ n I * seq I := by
    have hmul : C * (γ * (n : ℝ)) = xi + γ * (n : ℝ) := by dsimp [C]; field_simp [hγn.ne']
    have hle_n : (n : ℝ) ≤ ((I + n : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left n I
    have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one hC1
    have hguard : xi < affineRate γ n I * C := by
      rw [affineRate_apply]
      exact lt_of_lt_of_le (by linarith) ((by gcongr : C * (γ * (n : ℝ)) ≤
        C * (γ * ((I + n : ℕ) : ℝ))).trans_eq (by ring))
    exact lt_of_lt_of_le hguard (mul_le_mul_of_nonneg_left hCI (affineRate_pos hγ hn).le)
  have hinc : ∀ k : ℕ,
      seq (I + k) < seq (I + k + 1) ∧ xi < affineRate γ n (I + k + 1) * seq (I + k + 1) := by
    intro k; induction k with
    | zero =>
      exact step_pos_of_prev hn hγ hlam hμ hsol hI_pos (hpos I hI_pos)
        (lt_of_lt_of_le (hmin (I - 1) (by omega)) hCI) hxi_I
    | succ m ih =>
      have hm1 : 1 ≤ I + m + 1 := by omega
      exact step_pos_of_prev hn hγ hlam hμ hsol hm1 (hpos (I + m + 1) hm1)
        (by simpa [Nat.add_sub_cancel, Nat.add_assoc] using ih.1) ih.2
  have hmono_tail := (strictMono_nat_of_lt_succ fun k ↦ (hinc k).1).monotone
  refine (tendsto_add_atTop_iff_nat I).mp (tendsto_atTop_atTop.mpr fun M ↦ ?_)
  have hex_M : ∃ k : ℕ, M ≤ seq (I + k) := by
    by_contra hnone; push Not at hnone; refine hunb ⟨max C M, ?_⟩
    rintro _ ⟨j, rfl⟩; by_cases hj : j < I
    · exact le_trans (hmin j hj).le (le_max_left _ _)
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp hj)
      exact le_trans (hnone k).le (le_max_right _ _)
  obtain ⟨K, hK⟩ := hex_M
  exact ⟨K, fun k hk ↦ by simpa [Nat.add_comm] using le_trans hK (hmono_tail hk)⟩

end StabilityAndEscape
end Papers.arxiv_2204_12136
