module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergiy Borodachov, "Absolute Minima of
   Potentials of Certain Regular Spherical Configurations", arXiv:2210.04295,
   https://arxiv.org/abs/2210.04295, DOI: https://doi.org/10.1016/j.jat.2023.105930. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Data.EReal.Basic

import PaperLib.NumericalAnalysis.Approximation.Hermite
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import TauCeti.Analysis.Calculus.Deriv.Polynomial

/-!
# Newton-Form Hermite Interpolation and Iterated Rolle Remainder

Borodachov Lemma 4.3 (`interp`, `main.tex:398-446`), `EReal`
extension on `[-1, 1]`, and counterexample for unordered `(iii)` (`(t_1, t_i)` and
`(\min(t_1, t_i), \max(t_1, t_i))` fail; `(\min_{j\le i} t_j, \max_{j\le i} t_j)` holds).
-/

public section
noncomputable section
open Finset Polynomial
open scoped Topology
namespace Papers.arxiv_2210_04295

/-! ### 1. Newton Nodal Products and Hermite Polynomials -/

/-- Squared nodal product $\Pi_i(t) = \prod_{j < i} (X - t_j)^2$. -/
def newtonProd {m : ℕ} (t : Fin m → ℝ) (i : ℕ) : ℝ[X] :=
  ∏ j ∈ Finset.univ.filter (fun j : Fin m ↦ (j : ℕ) < i), (X - C (t j)) ^ 2

theorem newtonProd_def {m : ℕ} (t : Fin m → ℝ) (i : ℕ) : newtonProd t i =
    ∏ j ∈ Finset.univ.filter (fun j : Fin m ↦ (j : ℕ) < i), (X - C (t j)) ^ 2 := by rfl

@[simp] theorem newtonProd_zero {m : ℕ} (t : Fin m → ℝ) : newtonProd t 0 = 1 := by
  simp [newtonProd_def]

private lemma filter_lt_succ {m k : ℕ} (hk : k < m) :
    Finset.univ.filter (fun i : Fin m ↦ (i : ℕ) < k + 1) =
      insert ⟨k, hk⟩ (Finset.univ.filter (fun i : Fin m ↦ (i : ℕ) < k)) := by
  ext i; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]; omega

/-- Inductive step for `newtonProd` when `i < m`. -/
theorem newtonProd_succ {m : ℕ} (t : Fin m → ℝ) {i : ℕ} (hi : i < m) :
    newtonProd t (i + 1) = newtonProd t i * (X - C (t ⟨i, hi⟩)) ^ 2 := by
  classical
  rw [newtonProd_def, filter_lt_succ hi, prod_insert (by simp), mul_comm, newtonProd_def]

theorem newtonProd_eq_prod_univ {m : ℕ} (t : Fin m → ℝ) {i : ℕ} (hi : m ≤ i) :
    newtonProd t i = ∏ j : Fin m, (X - C (t j)) ^ 2 :=
  (newtonProd_def t i).trans <| prod_congr (by ext j; simp [j.isLt.trans_le hi]) fun _ _ ↦ rfl

theorem newtonProd_eval {m : ℕ} (t : Fin m → ℝ) (i : ℕ) (x : ℝ) : (newtonProd t i).eval x =
    ∏ j ∈ Finset.univ.filter (fun j : Fin m ↦ (j : ℕ) < i), (x - t j) ^ 2 := by
  rw [newtonProd_def, eval_prod]; exact prod_congr rfl fun j _ ↦ by simp

theorem newtonProd_eval_nonneg {m : ℕ} (t : Fin m → ℝ) (i : ℕ) (x : ℝ) :
    0 ≤ (newtonProd t i).eval x := by rw [newtonProd_eval]; exact prod_nonneg fun _ _ ↦ sq_nonneg _

theorem newtonProd_eval_pos {m : ℕ} {t : Fin m → ℝ} {i : ℕ} {x : ℝ}
    (hx : ∀ j : Fin m, (j : ℕ) < i → x ≠ t j) : 0 < (newtonProd t i).eval x :=
  (newtonProd_eval t i x) ▸ prod_pos fun j hj ↦
    sq_pos_of_ne_zero (sub_ne_zero.mpr (hx j (mem_filter.mp hj).2))

theorem newtonProd_monic {m : ℕ} (t : Fin m → ℝ) (i : ℕ) : (newtonProd t i).Monic :=
  (newtonProd_def t i) ▸ monic_prod_of_monic _ _ fun j _ ↦ (monic_X_sub_C (t j)).pow 2

private lemma card_filter_lt_eq {m i : ℕ} (hi : i ≤ m) :
    (Finset.univ.filter (fun j : Fin m ↦ (j : ℕ) < i)).card = i := by
  induction i with
  | zero => simp
  | succ k ih => rw [filter_lt_succ (by omega), card_insert_of_notMem (by simp), ih (by omega)]

private lemma card_filter_le_eq {m : ℕ} (i : Fin m) :
    (Finset.univ.filter (fun j : Fin m ↦ j ≤ i)).card = (i : ℕ) + 1 := by
  simpa only [Fin.le_def, Nat.lt_succ_iff] using card_filter_lt_eq i.isLt

/-- Exact degree of `newtonProd t i` when `i ≤ m`: `2 * i`. -/
theorem newtonProd_natDegree {m : ℕ} (t : Fin m → ℝ) {i : ℕ} (hi : i ≤ m) :
    (newtonProd t i).natDegree = 2 * i := by
  rw [newtonProd_def, natDegree_prod_of_monic _ _ fun j _ ↦ (monic_X_sub_C (t j)).pow 2]
  have hd : ∀ j : Fin m, ((X - C (t j)) ^ 2).natDegree = 2 := fun j ↦ by
    rw [natDegree_pow' (by simp [(monic_X_sub_C (t j)).leadingCoeff]), natDegree_X_sub_C, mul_one]
  simp_rw [hd, sum_const, smul_eq_mul, card_filter_lt_eq hi, mul_comm]

/-- Degree upper bound `(newtonProd t i).natDegree ≤ 2 * i`. -/
theorem newtonProd_natDegree_le {m : ℕ} (t : Fin m → ℝ) (i : ℕ) :
    (newtonProd t i).natDegree ≤ 2 * i := by
  by_cases hi : i ≤ m; · exact (newtonProd_natDegree t hi).le
  rw [newtonProd_eq_prod_univ t (by omega), ← newtonProd_eq_prod_univ t le_rfl,
    newtonProd_natDegree t le_rfl]; omega

theorem newtonProd_dvd_of_lt {m : ℕ} (t : Fin m → ℝ) {i : ℕ} {j : Fin m} (hj : (j : ℕ) < i) :
    (X - C (t j)) ^ 2 ∣ newtonProd t i := dvd_prod_of_mem _ (mem_filter.mpr ⟨mem_univ j, hj⟩)

theorem newtonProd_eval_at_lt {m : ℕ} (t : Fin m → ℝ) {i : ℕ} {j : Fin m} (hj : (j : ℕ) < i) :
    (newtonProd t i).eval (t j) = 0 := by obtain ⟨_, hr⟩ := newtonProd_dvd_of_lt t hj; rw [hr]; simp

theorem newtonProd_derivative_eval_at_lt {m : ℕ} (t : Fin m → ℝ) {i : ℕ} {j : Fin m}
    (hj : (j : ℕ) < i) : (newtonProd t i).derivative.eval (t j) = 0 := by
  obtain ⟨_, hr⟩ := newtonProd_dvd_of_lt t hj; rw [hr, derivative_mul, derivative_pow]; simp

/-- Partial Newton-form Hermite polynomial $q_k$ using the first `k` nodes (`i < k`). -/
def partialNewtonHermitePoly {m : ℕ} (t a b : Fin m → ℝ) (k : ℕ) : ℝ[X] :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ (i : ℕ) < k),
    (C (a i) + C (b i) * (X - C (t i))) * newtonProd t i.1

theorem partialNewtonHermitePoly_def {m : ℕ} (t a b : Fin m → ℝ) (k : ℕ) :
    partialNewtonHermitePoly t a b k = ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ (i : ℕ) < k),
      (C (a i) + C (b i) * (X - C (t i))) * newtonProd t i.1 := by rfl

@[simp] theorem partialNewtonHermitePoly_zero {m : ℕ} (t a b : Fin m → ℝ) :
    partialNewtonHermitePoly t a b 0 = 0 := by simp [partialNewtonHermitePoly_def]

/-- Inductive step for `partialNewtonHermitePoly` when `k < m`. -/
theorem partialNewtonHermitePoly_succ {m : ℕ} (t a b : Fin m → ℝ) {k : ℕ} (hk : k < m) :
    partialNewtonHermitePoly t a b (k + 1) = partialNewtonHermitePoly t a b k +
      (C (a ⟨k, hk⟩) + C (b ⟨k, hk⟩) * (X - C (t ⟨k, hk⟩))) * newtonProd t k := by
  classical
  rw [partialNewtonHermitePoly_def, filter_lt_succ hk, sum_insert (by simp), add_comm,
    partialNewtonHermitePoly_def]

/-- Degree upper bound `(partialNewtonHermitePoly t a b k).natDegree ≤ 2 * k - 1`. -/
theorem partialNewtonHermitePoly_natDegree_le {m : ℕ} (t a b : Fin m → ℝ) (k : ℕ) :
    (partialNewtonHermitePoly t a b k).natDegree ≤ 2 * k - 1 := by
  rw [partialNewtonHermitePoly_def]; refine natDegree_sum_le_of_forall_le _ _ fun i hi ↦ ?_
  have hl : (C (a i) + C (b i) * (X - C (t i))).natDegree ≤ 1 :=
    (natDegree_add_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp)))
  exact natDegree_mul_le.trans ((Nat.add_le_add hl (newtonProd_natDegree_le t i.1)).trans
    (by have := (mem_filter.mp hi).2; omega))

/-- Full Newton-form Hermite polynomial $p(t; \mathbf{a})$. -/
def newtonHermitePoly {m : ℕ} (t a b : Fin m → ℝ) : ℝ[X] :=
  ∑ i : Fin m, (C (a i) + C (b i) * (X - C (t i))) * newtonProd t i.1

theorem newtonHermitePoly_def {m : ℕ} (t a b : Fin m → ℝ) : newtonHermitePoly t a b =
    ∑ i : Fin m, (C (a i) + C (b i) * (X - C (t i))) * newtonProd t i.1 := by rfl

theorem partialNewtonHermitePoly_self {m : ℕ} (t a b : Fin m → ℝ) :
    partialNewtonHermitePoly t a b m = newtonHermitePoly t a b := by
  simp [partialNewtonHermitePoly_def, newtonHermitePoly_def]

theorem newtonHermitePoly_eval {m : ℕ} (t a b : Fin m → ℝ) (x : ℝ) : (newtonHermitePoly t a b).eval
    x = ∑ i : Fin m, (a i + b i * (x - t i)) * (newtonProd t i.1).eval x := by
  rw [newtonHermitePoly_def, eval_finsetSum]; simp

theorem newtonHermitePoly_natDegree_le {m : ℕ} (t a b : Fin m → ℝ) :
    (newtonHermitePoly t a b).natDegree ≤ 2 * m - 1 :=
  (partialNewtonHermitePoly_self t a b) ▸ partialNewtonHermitePoly_natDegree_le t a b m

/-- Splitting off the last term (`m - 1`) of `newtonHermitePoly t a b` for `1 ≤ m`. -/
theorem newtonHermitePoly_split_last {m : ℕ} (hm : 1 ≤ m) (t a b : Fin m → ℝ) :
    newtonHermitePoly t a b = partialNewtonHermitePoly t a b (m - 1) +
      C (a ⟨m - 1, by omega⟩) * newtonProd t (m - 1) +
      C (b ⟨m - 1, by omega⟩) * ((X - C (t ⟨m - 1, by omega⟩)) * newtonProd t (m - 1)) := by
  rw [← partialNewtonHermitePoly_self, show partialNewtonHermitePoly t a b m =
    partialNewtonHermitePoly t a b ((m - 1) + 1) by congr 1; omega,
    partialNewtonHermitePoly_succ t a b (by omega)]; ring

private lemma newtonHermitePoly_eq_partial_add_tail {m : ℕ} (t a b : Fin m → ℝ) (k : ℕ) :
    newtonHermitePoly t a b = partialNewtonHermitePoly t a b k +
      ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ k ≤ (i : ℕ)),
        (C (a i) + C (b i) * (X - C (t i))) * newtonProd t i.1 := by
  classical
  simpa only [newtonHermitePoly_def, partialNewtonHermitePoly_def, not_lt] using
    (sum_filter_add_sum_filter_not Finset.univ (fun i : Fin m ↦ (i : ℕ) < k) _).symm

private lemma newtonHermitePoly_sub {m : ℕ} (t a₁ b₁ a₂ b₂ : Fin m → ℝ) :
    newtonHermitePoly t a₁ b₁ - newtonHermitePoly t a₂ b₂ =
      newtonHermitePoly t (a₁ - a₂) (b₁ - b₂) := by
  simp only [newtonHermitePoly_def, ← sum_sub_distrib, Pi.sub_apply, map_sub]
  exact sum_congr rfl fun _ _ ↦ by ring

/-- Truncating `newtonHermitePoly` preserves values at `t j` with `j < k`. -/
theorem partialNewtonHermitePoly_eval_of_lt {m : ℕ} (t a b : Fin m → ℝ) {k : ℕ} {j : Fin m}
    (hj : (j : ℕ) < k) :
    (partialNewtonHermitePoly t a b k).eval (t j) = (newtonHermitePoly t a b).eval (t j) := by
  rw [newtonHermitePoly_eq_partial_add_tail t a b k, eval_add, eval_finsetSum, sum_eq_zero fun i hi
    ↦ by simp [newtonProd_eval_at_lt t (hj.trans_le (mem_filter.mp hi).2)], add_zero]

/-- Truncating `newtonHermitePoly` preserves first derivatives at `t j` with `j < k`. -/
theorem partialNewtonHermitePoly_derivative_eval_of_lt {m : ℕ} (t a b : Fin m → ℝ) {k : ℕ}
    {j : Fin m} (hj : (j : ℕ) < k) : (partialNewtonHermitePoly t a b k).derivative.eval (t j) =
      (newtonHermitePoly t a b).derivative.eval (t j) := by
  rw [newtonHermitePoly_eq_partial_add_tail t a b k, derivative_add, eval_add, derivative_sum,
    eval_finsetSum, sum_eq_zero fun i hi ↦ by
      have h := hj.trans_le (mem_filter.mp hi).2
      simp [newtonProd_eval_at_lt t h, newtonProd_derivative_eval_at_lt t h], add_zero]

@[simp] theorem newtonHermitePoly_eval_zero {m : ℕ} (hm : 1 ≤ m) (t a b : Fin m → ℝ) :
    (newtonHermitePoly t a b).eval (t ⟨0, hm⟩) = a ⟨0, hm⟩ := by
  rw [← partialNewtonHermitePoly_eval_of_lt t a b (k := 1) (j := ⟨0, hm⟩) (by simp),
    partialNewtonHermitePoly_succ t a b hm, partialNewtonHermitePoly_zero]; simp

@[simp] theorem newtonHermitePoly_derivative_eval_zero {m : ℕ} (hm : 1 ≤ m) (t a b : Fin m → ℝ) :
    (newtonHermitePoly t a b).derivative.eval (t ⟨0, hm⟩) = b ⟨0, hm⟩ := by
  rw [← partialNewtonHermitePoly_derivative_eval_of_lt t a b (k := 1) (j := ⟨0, hm⟩) (by simp),
    partialNewtonHermitePoly_succ t a b hm, partialNewtonHermitePoly_zero]; simp

/-! ### 2. Coefficient Extraction and Existence-Uniqueness (Lemma 4.3(i)-(ii)) -/

private lemma natDegree_X_sub_mul_newtonProd {m : ℕ} (t : Fin m → ℝ) (r : ℝ) {i : ℕ}
    (hi : i ≤ m) : ((X - C r) * newtonProd t i).natDegree = 2 * i + 1 := by
  rw [(monic_X_sub_C r).natDegree_mul' (newtonProd_monic t i).ne_zero, natDegree_X_sub_C,
    newtonProd_natDegree t hi, add_comm]

private lemma coeff_partial_add_a {m : ℕ} (t a b : Fin m → ℝ) (k : Fin m) :
    (partialNewtonHermitePoly t a b k.1 + C (a k) * newtonProd t k.1).coeff (2 * k.1) = a k := by
  have h1 : (partialNewtonHermitePoly t a b k.1).coeff (2 * k.1) = 0 := if hk : k.1 = 0 then by
    simp [hk] else coeff_eq_zero_of_natDegree_lt
    ((partialNewtonHermitePoly_natDegree_le t a b k.1).trans_lt (by omega))
  rw [coeff_add, h1, zero_add, coeff_C_mul, ← newtonProd_natDegree t k.isLt.le, coeff_natDegree,
    (newtonProd_monic t k.1).leadingCoeff, mul_one]

private lemma coeff_partial_succ {m : ℕ} (t a b : Fin m → ℝ) (k : Fin m) :
    (partialNewtonHermitePoly t a b (k.1 + 1)).coeff (2 * k.1 + 1) = b k := by
  have h1 : (partialNewtonHermitePoly t a b k.1).coeff (2 * k.1 + 1) = 0 :=
    coeff_eq_zero_of_natDegree_lt
      ((partialNewtonHermitePoly_natDegree_le t a b k.1).trans_lt (by omega))
  have h2 : (C (a k) * newtonProd t k.1).coeff (2 * k.1 + 1) = 0 :=
    coeff_eq_zero_of_natDegree_lt (((natDegree_C_mul_le (a k) (newtonProd t k.1)).trans
      (newtonProd_natDegree_le t k.1)).trans_lt (by omega))
  rw [partialNewtonHermitePoly_succ t a b k.isLt, show (C (a k) + C (b k) * (X - C (t k))) *
    newtonProd t k.1 = C (a k) * newtonProd t k.1 + C (b k) * ((X - C (t k)) * newtonProd t k.1)
    by ring, coeff_add, coeff_add, h1, h2, zero_add, zero_add, coeff_C_mul,
    ← natDegree_X_sub_mul_newtonProd t (t k) k.isLt.le, coeff_natDegree,
    ((monic_X_sub_C (t k)).mul (newtonProd_monic t k.1)).leadingCoeff, mul_one]

private lemma coeff_add_newtonProd_m {m : ℕ} (hm : 1 ≤ m) (t a b : Fin m → ℝ) (c : ℝ) :
    (newtonHermitePoly t a b + C c * newtonProd t m).coeff (2 * m) = c := by
  have h1 : (newtonHermitePoly t a b).coeff (2 * m) = 0 :=
    coeff_eq_zero_of_natDegree_lt ((newtonHermitePoly_natDegree_le t a b).trans_lt (by omega))
  rw [coeff_add, h1, zero_add, coeff_C_mul, ← newtonProd_natDegree t le_rfl, coeff_natDegree,
    (newtonProd_monic t m).leadingCoeff, mul_one]

private lemma natDegree_sub_coeff_mul_monic {p q : ℝ[X]} {d : ℕ} (hqm : q.Monic)
    (hqd : q.natDegree = d) (hp : p.natDegree ≤ d) :
    (p - C (p.coeff d) * q).natDegree ≤ d - 1 ∧ (d = 0 → p - C (p.coeff d) * q = 0) := by
  set r := p - C (p.coeff d) * q
  have hdeg : r.natDegree ≤ d :=
    (natDegree_sub_le _ _).trans (max_le hp ((natDegree_C_mul_le _ _).trans hqd.le))
  have hcr : r.coeff d = 0 := by
    simp [r, show q.coeff d = 1 by rw [← hqd, coeff_natDegree, hqm.leadingCoeff]]
  have hz : d = 0 → r = 0 := fun hd0 ↦ by
    subst hd0; rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hdeg), hcr, map_zero]
  refine ⟨?_, hz⟩; by_cases hd0 : d = 0; · rw [hz hd0, natDegree_zero]; omega
  exact Nat.le_sub_one_of_lt (lt_of_le_of_ne hdeg fun heq ↦ leadingCoeff_ne_zero.mpr
    (show r ≠ 0 from fun h0 ↦ by rw [h0, natDegree_zero] at heq; exact hd0 heq.symm)
    (by rw [leadingCoeff, heq, hcr]))

private lemma exists_partialNewtonHermitePoly_of_natDegree_le {m : ℕ} (t : Fin m → ℝ) :
    ∀ k ≤ m, ∀ p : ℝ[X], (k = 0 → p = 0) → p.natDegree ≤ 2 * k - 1 →
      ∃ a b : Fin m → ℝ, p = partialNewtonHermitePoly t a b k
  | 0, _, p, hp0, _ => ⟨0, 0, by simp [hp0 rfl]⟩
  | k + 1, hkm, p, _, hpdeg => by
      let k' : Fin m := ⟨k, by omega⟩; let qb := (X - C (t k')) * newtonProd t k
      let p₁ := p - C (p.coeff (2 * k + 1)) * qb
      let p₂ := p₁ - C (p₁.coeff (2 * k)) * newtonProd t k
      have hp₁d : p₁.natDegree ≤ 2 * k := (natDegree_sub_coeff_mul_monic
        ((monic_X_sub_C (t k')).mul (newtonProd_monic t k))
        (natDegree_X_sub_mul_newtonProd t (t k') (by omega)) (by omega)).1
      obtain ⟨hp₂d, hp₂z⟩ := natDegree_sub_coeff_mul_monic
        (newtonProd_monic t k) (newtonProd_natDegree t (by omega)) hp₁d
      obtain ⟨a, b, hp₂e⟩ := exists_partialNewtonHermitePoly_of_natDegree_le t k (by omega) p₂
        (fun _ ↦ hp₂z (by omega)) (by simpa using hp₂d)
      refine ⟨Function.update a k' (p₁.coeff (2 * k)),
        Function.update b k' (p.coeff (2 * k + 1)), ?_⟩
      rw [partialNewtonHermitePoly_succ t _ _ k'.isLt, show partialNewtonHermitePoly t
          (Function.update a k' (p₁.coeff (2 * k))) (Function.update b k' (p.coeff (2 * k + 1))) k
          = partialNewtonHermitePoly t a b k from sum_congr rfl fun i hi ↦ by
        simp [show i ≠ k' from fun h ↦ by simp [k', h] at hi], ← hp₂e]
      simp only [k', Function.update_self]; dsimp only [p₂, p₁, qb]; ring

private lemma newtonHermitePoly_eq_zero_iff {m : ℕ} (t a b : Fin m → ℝ) :
    newtonHermitePoly t a b = 0 ↔ a = 0 ∧ b = 0 := by
  classical
  refine ⟨fun h0 ↦ ?_, fun ⟨ha, hb⟩ ↦ by subst ha hb; simp [newtonHermitePoly_def]⟩
  by_contra hne
  obtain ⟨j, hj⟩ : ∃ k : Fin m, a k ≠ 0 ∨ b k ≠ 0 := by
    by_contra! h; exact hne ⟨funext fun j ↦ (h j).1, funext fun j ↦ (h j).2⟩
  let S := Finset.univ.filter (fun k : Fin m ↦ a k ≠ 0 ∨ b k ≠ 0)
  let k := S.max' ⟨j, mem_filter.mpr ⟨mem_univ j, hj⟩⟩
  have hp0 : partialNewtonHermitePoly t a b (k.1 + 1) = 0 := by
    have heq := (newtonHermitePoly_eq_partial_add_tail t a b (k.1 + 1)).symm
    rwa [h0, sum_eq_zero fun i hi ↦ by
      have hni : i ∉ S := fun hm ↦ by
        have := Fin.le_def.mp (le_max' S i hm); have := (mem_filter.mp hi).2; omega
      simp [show a i = 0 ∧ b i = 0 by simpa [S] using hni], add_zero] at heq
  have hbk : b k = 0 := by
    simpa [coeff_partial_succ] using congrArg (fun p : ℝ[X] ↦ p.coeff (2 * k.1 + 1)) hp0
  have hak : a k = 0 := by
    have := congrArg (fun p : ℝ[X] ↦ p.coeff (2 * k.1)) hp0
    rwa [partialNewtonHermitePoly_succ t a b k.isLt, hbk, map_zero, zero_mul, add_zero,
      coeff_partial_add_a, coeff_zero] at this
  exact (mem_filter.mp (max'_mem S _)).2.elim (fun h ↦ h hak) (fun h ↦ h hbk)

/-- **Lemma 4.3(i)-(ii) (general target values)**: for `1 ≤ m` and distinct `t : Fin m → ℝ`,
there exists a unique `(a, b)` matching `y` and `dy` at all `t i`. -/
theorem existsUnique_newtonHermite_coeffs_values {m : ℕ} (hm : 1 ≤ m) {t : Fin m → ℝ}
    (ht : Function.Injective t) (y dy : Fin m → ℝ) : ∃! ab : (Fin m → ℝ) × (Fin m → ℝ),
      (∀ i : Fin m, (newtonHermitePoly t ab.1 ab.2).eval (t i) = y i) ∧
      (∀ i : Fin m, (newtonHermitePoly t ab.1 ab.2).derivative.eval (t i) = dy i) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  let H : ℝ[X] := Lagrange.hermiteInterpolant t y dy
  obtain ⟨a, b, hHe⟩ := exists_partialNewtonHermitePoly_of_natDegree_le t (n + 1) le_rfl H
    (fun h ↦ by simp at h) ((Lagrange.natDegree_hermiteInterpolant_le t y dy).trans (by omega))
  rw [partialNewtonHermitePoly_self] at hHe
  refine ⟨(a, b), ⟨fun i ↦ hHe ▸ Lagrange.eval_hermiteInterpolant_at_node ht y dy i,
      fun i ↦ hHe ▸ Lagrange.eval_derivative_hermiteInterpolant_at_node ht y dy i⟩,
    fun ⟨a', b'⟩ ⟨h0', h1'⟩ ↦ ?_⟩
  have hp : newtonHermitePoly t a' b' = H := Lagrange.eq_hermiteInterpolant_of_natDegree_le ht
    ((newtonHermitePoly_natDegree_le t a' b').trans (by omega)) h0' h1'
  obtain ⟨ha, hb⟩ := (newtonHermitePoly_eq_zero_iff t (a' - a) (b' - b)).mp
    (by rw [← newtonHermitePoly_sub, hp, hHe, sub_self])
  exact Prod.ext (sub_eq_zero.mp ha) (sub_eq_zero.mp hb)

/-- **Lemma 4.3(i)-(ii)**: for `1 ≤ m`, distinct `t : Fin m → ℝ`, and `f : ℝ → ℝ`, there exists
a unique `(a, b)` such that `newtonHermitePoly t a b` interpolates `f` and `deriv f` at `t i`. -/
theorem existsUnique_newtonHermite_coeffs {m : ℕ} (hm : 1 ≤ m) {t : Fin m → ℝ}
    (ht : Function.Injective t) (f : ℝ → ℝ) : ∃! ab : (Fin m → ℝ) × (Fin m → ℝ),
      (∀ i : Fin m, (newtonHermitePoly t ab.1 ab.2).eval (t i) = f (t i)) ∧
      (∀ i : Fin m, (newtonHermitePoly t ab.1 ab.2).derivative.eval (t i) = deriv f (t i)) :=
  existsUnique_newtonHermite_coeffs_values hm ht (fun i ↦ f (t i)) (fun i ↦ deriv f (t i))

/-- Identification `a 0 = f (t 0)` and `b 0 = deriv f (t 0)`. -/
theorem newtonHermite_coeffs_zero {m : ℕ} (hm : 1 ≤ m) {t a b : Fin m → ℝ} {f : ℝ → ℝ}
    (h0 : (newtonHermitePoly t a b).eval (t ⟨0, hm⟩) = f (t ⟨0, hm⟩))
    (h1 : (newtonHermitePoly t a b).derivative.eval (t ⟨0, hm⟩) = deriv f (t ⟨0, hm⟩)) :
    a ⟨0, hm⟩ = f (t ⟨0, hm⟩) ∧ b ⟨0, hm⟩ = deriv f (t ⟨0, hm⟩) :=
  ⟨(newtonHermitePoly_eval_zero hm t a b).symm.trans h0,
    (newtonHermitePoly_derivative_eval_zero hm t a b).symm.trans h1⟩

/-! ### 3. Iterated Rolle without `ContDiffOn` and Lemma 4.3(iii)-(iv) -/

private lemma deriv_sub_poly_eq {f : ℝ → ℝ} {x : ℝ} (hf : DifferentiableAt ℝ f x) (p : ℝ[X]) :
    deriv (fun s ↦ f s - p.eval s) x = deriv f x - p.derivative.eval x :=
  (hf.hasDerivAt.fun_sub (p.hasDerivAt x)).deriv

private lemma iteratedDeriv_poly_eq_factorial_mul_coeff (p : ℝ[X]) {d : ℕ}
    (hd : p.natDegree ≤ d) (x : ℝ) :
    iteratedDeriv d (fun s ↦ p.eval s) x = (d.factorial : ℝ) * p.coeff d := by
  rw [Polynomial.iteratedDeriv]; dsimp only
  rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero ((natDegree_iterate_derivative p d).trans
    (by omega))), eval_C, coeff_iterate_derivative, zero_add, Nat.descFactorial_self, nsmul_eq_mul]

private lemma differentiableOn_iteratedDeriv_poly (p : ℝ[X]) (U : Set ℝ) (j : ℕ) :
    DifferentiableOn ℝ (iteratedDeriv j (fun s ↦ p.eval s)) U := by
  rw [Polynomial.iteratedDeriv]
  exact fun _ _ ↦ (Polynomial.differentiableAt _).differentiableWithinAt

private lemma iteratedDeriv_sub_of_differentiableOn {U : Set ℝ} (hU : IsOpen U) {f g : ℝ → ℝ}
    {k : ℕ} (hf : ∀ j < k, DifferentiableOn ℝ (iteratedDeriv j f) U)
    (hg : ∀ j < k, DifferentiableOn ℝ (iteratedDeriv j g) U) : ∀ j ≤ k,
      (∀ x ∈ U, iteratedDeriv j (fun s ↦ f s - g s) x = iteratedDeriv j f x - iteratedDeriv j g x)
      ∧ (j < k → DifferentiableOn ℝ (iteratedDeriv j (fun s ↦ f s - g s)) U)
  | 0, _ => ⟨fun _ _ ↦ by simp, fun hj ↦ (hf 0 hj).fun_sub (hg 0 hj)⟩
  | j + 1, hj => by
      obtain ⟨hEq_j, _⟩ := iteratedDeriv_sub_of_differentiableOn hU hf hg j (by omega)
      have hEq_s : ∀ x ∈ U, iteratedDeriv (j + 1) (fun s ↦ f s - g s) x =
          iteratedDeriv (j + 1) f x - iteratedDeriv (j + 1) g x := fun x hx ↦ by
        rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ,
          Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (hU.mem_nhds hx) hEq_j),
          deriv_fun_sub ((hf j (by omega)).differentiableAt (hU.mem_nhds hx))
            ((hg j (by omega)).differentiableAt (hU.mem_nhds hx))]
      exact ⟨hEq_s, fun hjk ↦ ((hf (j + 1) hjk).fun_sub (hg (j + 1) hjk)).congr hEq_s⟩

/-- **Iterated Rolle's theorem without `ContDiffOn`**: `g` vanishing at `u 0 < ... < u (k+1)`
with `k+1`-fold `DifferentiableOn` on `Ioo` yields `iteratedDeriv (k+1) g ξ = 0` in `Ioo`. -/
theorem exists_iteratedDeriv_eq_zero_Icc :
    ∀ {k : ℕ} {g : ℝ → ℝ} {u : Fin (k + 2) → ℝ}, StrictMono u →
      ContinuousOn g (Set.Icc (u 0) (u (Fin.last (k + 1)))) →
      (∀ j < k + 1, DifferentiableOn ℝ (iteratedDeriv j g) (Set.Ioo (u 0) (u (Fin.last (k + 1)))))
      → (∀ i, g (u i) = 0) →
      ∃ ξ ∈ Set.Ioo (u 0) (u (Fin.last (k + 1))), iteratedDeriv (k + 1) g ξ = 0
  | 0, _, u, hu_mono, hg_cont, _, hu_zero => by
      obtain ⟨ξ, hξ, hd⟩ := exists_deriv_eq_zero
        (hu_mono (by decide : (0 : Fin 2) < 1)) hg_cont ((hu_zero 0).trans (hu_zero 1).symm)
      exact ⟨ξ, hξ, by simpa [iteratedDeriv_one] using hd⟩
  | k + 1, g, u, hu_mono, hg_cont, hg_diff, hu_zero => by
      have hr : ∀ i : Fin (k + 2), ∃ z ∈ Set.Ioo (u i.castSucc) (u i.succ), deriv g z = 0 :=
        fun i ↦ exists_deriv_eq_zero (hu_mono Fin.castSucc_lt_succ)
          (hg_cont.mono (Set.Icc_subset_Icc (hu_mono.monotone (Fin.zero_le _))
            (hu_mono.monotone (Fin.le_last _)))) ((hu_zero i.castSucc).trans (hu_zero i.succ).symm)
      choose z hzm hzd using hr
      have hzm_m : StrictMono z := fun i j hij ↦ (hzm i).2.trans
        ((hu_mono.monotone (Fin.succ_le_castSucc_iff.mpr hij)).trans_lt (hzm j).1)
      have hIcc : Set.Icc (z 0) (z (Fin.last (k + 1))) ⊆ Set.Ioo (u 0) (u (Fin.last (k + 2))) :=
        fun _ hx ↦ ⟨(hu_mono.monotone (Fin.zero_le _)).trans_lt ((hzm 0).1.trans_le hx.1),
          (hx.2.trans_lt (hzm _).2).trans_le (hu_mono.monotone (Fin.le_last _))⟩
      have hIoo := Set.Ioo_subset_Icc_self.trans hIcc
      obtain ⟨ξ, hξm, hξz⟩ := exists_iteratedDeriv_eq_zero_Icc hzm_m
        ((by simpa [iteratedDeriv_one] using hg_diff 1 (by omega) :
          DifferentiableOn ℝ (deriv g) _).continuousOn.mono hIcc)
        (fun j hj ↦ by rw [← iteratedDeriv_succ']; exact (hg_diff (j + 1) (by omega)).mono hIoo) hzd
      exact ⟨ξ, hIoo hξm, by rwa [iteratedDeriv_succ']⟩

private lemma exists_iteratedDeriv_coeff_of_mixed {m : ℕ} {I : Set ℝ} (hI_conv : Convex ℝ I)
    {f : ℝ → ℝ} (hf_cont : ContinuousOn f I)
    (hf_diff : ∀ j < 2 * m, DifferentiableOn ℝ (iteratedDeriv j f) (interior I))
    {S₀ T_d : Finset ℝ} {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hpq : p + q ≤ 2 * m)
    (hS₀c : S₀.card = p + 1) (hTc : T_d.card = q) (hTS : T_d ⊆ S₀) (hS₀I : ∀ x ∈ S₀, x ∈ I)
    (hTi : ∀ x ∈ T_d, x ∈ interior I) (hIoo : ∀ a ∈ S₀, ∀ b ∈ S₀, a < b → Set.Ioo a b ⊆ interior I)
    {r : ℝ[X]} (hrd : r.natDegree ≤ p + q) (hr0 : ∀ x ∈ S₀, f x - r.eval x = 0)
    (hdr0 : ∀ x ∈ T_d, deriv (fun s ↦ f s - r.eval s) x = 0) :
    ∃ ξ ∈ Set.Ioo (S₀.min' (card_pos.mp (by omega))) (S₀.max' (card_pos.mp (by omega))),
      ξ ∈ interior I ∧ iteratedDeriv (p + q) f ξ = ((p + q).factorial : ℝ) * r.coeff (p + q) := by
  have hS₀_ne : S₀.Nonempty := card_pos.mp (by omega)
  let Φ : ℝ → ℝ := fun s ↦ f s - r.eval s; let u := S₀.orderEmbOfFin hS₀c
  have hu_m := (S₀.orderEmbOfFin hS₀c).strictMono; have hu_mem := S₀.orderEmbOfFin_mem hS₀c
  have hu_rng : ∀ {x : ℝ}, x ∈ S₀ → ∃ j, u j = x :=
    fun hx ↦ by rw [← Set.mem_range, range_orderEmbOfFin]; exact mem_coe.mpr hx
  have hu0 : u 0 = S₀.min' hS₀_ne := let ⟨j, hj⟩ := hu_rng (min'_mem S₀ hS₀_ne)
    le_antisymm (hj ▸ hu_m.monotone (Fin.zero_le j)) (min'_le _ _ (hu_mem 0))
  have huL : u (Fin.last p) = S₀.max' hS₀_ne := let ⟨j, hj⟩ := hu_rng (max'_mem S₀ hS₀_ne)
    le_antisymm (le_max' _ _ (hu_mem (Fin.last p))) (hj ▸ hu_m.monotone (Fin.le_last j))
  have hΦ_c : ContinuousOn Φ (Set.Icc (u 0) (u (Fin.last p))) := by
    rw [hu0, huL]; exact (hf_cont.mono (hI_conv.ordConnected.out (hS₀I _ (min'_mem S₀ hS₀_ne))
      (hS₀I _ (max'_mem S₀ hS₀_ne)))).sub fun x _ ↦ (r.hasDerivAt x).continuousAt.continuousWithinAt
  have hr : ∀ i : Fin p, ∃ y ∈ Set.Ioo (u i.castSucc) (u i.succ), deriv Φ y = 0 := fun i ↦
    exists_deriv_eq_zero (hu_m Fin.castSucc_lt_succ) (hΦ_c.mono (Set.Icc_subset_Icc
      (hu_m.monotone (Fin.zero_le _)) (hu_m.monotone (Fin.le_last _))))
      ((hr0 _ (hu_mem i.castSucc)).trans (hr0 _ (hu_mem i.succ)).symm)
  choose y hym hyd using hr
  have hy_inj : Function.Injective y := (show StrictMono y from fun i j hij ↦ (hym i).2.trans
    ((hu_m.monotone (Fin.succ_le_castSucc_iff.mpr hij)).trans_lt (hym j).1)).injective
  have hdisj : Disjoint T_d (Finset.univ.image y) := disjoint_left.mpr fun s hsT hsY ↦ by
    obtain ⟨i, -, rfl⟩ := mem_image.mp hsY; obtain ⟨j, hj⟩ := hu_rng (hTS hsT)
    have h1 := hu_m.lt_iff_lt.mp (hj ▸ (hym i).1); have h2 := hu_m.lt_iff_lt.mp (hj ▸ (hym i).2)
    simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at h1 h2; omega
  let S₁ : Finset ℝ := T_d ∪ Finset.univ.image y; let n : ℕ := p + q - 2
  have hS₁c : S₁.card = n + 2 := by
    rw [card_union_of_disjoint hdisj, hTc, card_image_of_injective Finset.univ hy_inj, card_univ,
      Fintype.card_fin]; omega
  let z := S₁.orderEmbOfFin hS₁c; have hzm : ∀ j, z j ∈ S₁ := fun j ↦ S₁.orderEmbOfFin_mem hS₁c j
  have hyP : ∀ x ∈ Finset.univ.image y, x ∈ interior I ∧
      x ∈ Set.Icc (S₀.min' hS₀_ne) (S₀.max' hS₀_ne) ∧ deriv Φ x = 0 := fun x hx ↦ by
    obtain ⟨i, -, rfl⟩ := mem_image.mp hx
    exact ⟨hIoo _ (hu_mem i.castSucc) _ (hu_mem i.succ) (hu_m Fin.castSucc_lt_succ) (hym i),
      ⟨(hu0 ▸ hu_m.monotone (Fin.zero_le i.castSucc)).trans (hym i).1.le,
       (hym i).2.le.trans (huL ▸ hu_m.monotone (Fin.le_last i.succ))⟩, hyd i⟩
  have hzb : ∀ j, z j ∈ Set.Icc (S₀.min' hS₀_ne) (S₀.max' hS₀_ne) := fun j ↦
    (mem_union.mp (hzm j)).elim (fun h ↦ ⟨min'_le _ _ (hTS h), le_max' _ _ (hTS h)⟩)
      fun h ↦ (hyP _ h).2.1
  have hIcc : Set.Icc (z 0) (z (Fin.last (n + 1))) ⊆ interior I :=
    hI_conv.interior.ordConnected.out ((mem_union.mp (hzm 0)).elim (hTi _) fun h ↦ (hyP _ h).1)
      ((mem_union.mp (hzm _)).elim (hTi _) fun h ↦ (hyP _ h).1)
  have hΦs := iteratedDeriv_sub_of_differentiableOn isOpen_interior (k := 2 * m) hf_diff
    (fun k _ ↦ differentiableOn_iteratedDeriv_poly r (interior I) k)
  obtain ⟨ξ, hξz, hξd⟩ := exists_iteratedDeriv_eq_zero_Icc (S₁.orderEmbOfFin hS₁c).strictMono
    (by have hd1 := (hΦs 1 (by omega)).2 (by omega); rw [iteratedDeriv_one] at hd1
        exact hd1.continuousOn.mono hIcc)
    (fun j hj ↦ by
      rw [← iteratedDeriv_succ']
      exact ((hΦs (j + 1) (by omega)).2 (by omega)).mono (Set.Ioo_subset_Icc_self.trans hIcc))
    (fun j ↦ (mem_union.mp (hzm j)).elim (hdr0 _) fun h ↦ (hyP _ h).2.2)
  have hξi : ξ ∈ interior I := hIcc (Set.Ioo_subset_Icc_self hξz)
  rw [← iteratedDeriv_succ', show n + 2 = p + q by omega, (hΦs (p + q) hpq).1 ξ hξi,
    iteratedDeriv_poly_eq_factorial_mul_coeff r hrd ξ, sub_eq_zero] at hξd
  exact ⟨ξ, ⟨(hzb 0).1.trans_lt hξz.1, hξz.2.trans_le (hzb _).2⟩, hξi, hξd⟩

/-- **Lemma 4.3(iii) (unordered sharp domain)**: for distinct `t` in open convex `U` and `i ≥ 1`,
`a i, b i` match `f^(2i)/(2i)!` and `f^(2i+1)/(2i+1)!` in `Ioo (min_{j≤i} t_j) (max_{j≤i} t_j)`. -/
theorem newtonHermite_coeffs_deriv_unordered {m : ℕ} {t a b : Fin m → ℝ}
    (ht : Function.Injective t) {U : Set ℝ} (hU_open : IsOpen U) (hU_conv : Convex ℝ U)
    (htU : ∀ j, t j ∈ U) {f : ℝ → ℝ}
    (hf_diff : ∀ j < 2 * m, DifferentiableOn ℝ (iteratedDeriv j f) U)
    (h0 : ∀ j, (newtonHermitePoly t a b).eval (t j) = f (t j))
    (h1 : ∀ j, (newtonHermitePoly t a b).derivative.eval (t j) = deriv f (t j))
    (i : Fin m) (hi : 1 ≤ (i : ℕ)) :
    let s := (Finset.univ.filter (fun j : Fin m ↦ j ≤ i)).image t
    have hs : s.Nonempty := ⟨t i, mem_image_of_mem t (by simp)⟩
    (∃ c ∈ Set.Ioo (s.min' hs) (s.max' hs),
      a i = iteratedDeriv (2 * (i : ℕ)) f c / (((2 * (i : ℕ)).factorial : ℝ))) ∧
    (∃ d ∈ Set.Ioo (s.min' hs) (s.max' hs),
      b i = iteratedDeriv (2 * (i : ℕ) + 1) f d / (((2 * (i : ℕ) + 1).factorial : ℝ))) := by
  classical
  dsimp only
  let S₀ := (Finset.univ.filter (fun j : Fin m ↦ j ≤ i)).image t
  let T_lt := (Finset.univ.filter (fun j : Fin m ↦ (j : ℕ) < i.1)).image t
  have hS₀c : S₀.card = i.1 + 1 := by rw [card_image_of_injective _ ht, card_filter_le_eq i]
  have hTc : T_lt.card = i.1 := by rw [card_image_of_injective _ ht, card_filter_lt_eq i.isLt.le]
  have hS₀U : ∀ x ∈ S₀, x ∈ U := fun x hx ↦ by obtain ⟨j, -, rfl⟩ := mem_image.mp hx; exact htU j
  have hTS : T_lt ⊆ S₀ := fun x hx ↦ by
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
    exact mem_image_of_mem t (mem_filter.mpr ⟨mem_univ j, Fin.le_def.mpr (mem_filter.mp hj).2.le⟩)
  have hIooU : ∀ x ∈ S₀, ∀ y ∈ S₀, x < y → Set.Ioo x y ⊆ interior U := fun x hx y hy _ ↦
    hU_open.interior_eq.symm ▸ Set.Ioo_subset_Icc_self.trans
      (hU_conv.ordConnected.out (hS₀U x hx) (hS₀U y hy))
  have hf_int := hU_open.interior_eq.symm ▸ hf_diff
  have hf_0 : DifferentiableOn ℝ f U := by simpa [iteratedDeriv_zero] using hf_diff 0 (by omega)
  have hf_at := fun j ↦ hf_0.differentiableAt (hU_open.mem_nhds (htU j))
  let w : ℝ[X] := partialNewtonHermitePoly t a b i.1 + C (a i) * newtonProd t i.1
  have hwd : w.natDegree ≤ i.1 + i.1 := (natDegree_add_le _ _).trans (max_le
    ((partialNewtonHermitePoly_natDegree_le t a b i.1).trans (by omega))
    ((natDegree_C_mul_le _ _).trans ((newtonProd_natDegree t i.isLt.le).le.trans (by omega))))
  have hw0 : ∀ x ∈ S₀, f x - w.eval x = 0 := fun x hx ↦ by
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hx; have hle := Fin.le_def.mp (mem_filter.mp hj).2
    rw [← h0 j, ← partialNewtonHermitePoly_eval_of_lt t a b (Nat.lt_succ_of_le hle),
      partialNewtonHermitePoly_succ t a b i.isLt]
    rcases lt_or_eq_of_le hle with hlt | hje
    · simp [w, newtonProd_eval_at_lt t hlt]
    · simp [w, Fin.ext hje]
  obtain ⟨c, hcm, _, hce⟩ := exists_iteratedDeriv_coeff_of_mixed (f := f) hU_conv hf_0.continuousOn
    hf_int hi hi (by omega) hS₀c hTc hTS hS₀U
    (fun x hx ↦ hU_open.interior_eq.symm ▸ hS₀U x (hTS hx)) hIooU hwd hw0 fun x hx ↦ by
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hx; have hjl : (j : ℕ) < i.1 := (mem_filter.mp hj).2
      rw [deriv_sub_poly_eq (hf_at j) w, show w.derivative.eval (t j) =
        (partialNewtonHermitePoly t a b i.1).derivative.eval (t j) by
        simp [w, derivative_add, newtonProd_derivative_eval_at_lt t hjl],
        partialNewtonHermitePoly_derivative_eval_of_lt t a b hjl, h1 j, sub_self]
  rw [show i.1 + i.1 = 2 * i.1 by omega, coeff_partial_add_a] at hce
  obtain ⟨d, hdm, _, hde⟩ := exists_iteratedDeriv_coeff_of_mixed (f := f) hU_conv hf_0.continuousOn
    hf_int hi (by omega : 1 ≤ i.1 + 1) (by omega) hS₀c hS₀c Subset.rfl hS₀U
    (fun x hx ↦ hU_open.interior_eq.symm ▸ hS₀U x hx) hIooU
    ((partialNewtonHermitePoly_natDegree_le t a b (i.1 + 1)).trans (by omega))
    (fun x hx ↦ by
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
      rw [partialNewtonHermitePoly_eval_of_lt t a b
        (Nat.lt_succ_of_le (Fin.le_def.mp (mem_filter.mp hj).2)), h0 j, sub_self])
    (fun x hx ↦ by
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
      rw [deriv_sub_poly_eq (hf_at j) _, partialNewtonHermitePoly_derivative_eval_of_lt t a b
        (Nat.lt_succ_of_le (Fin.le_def.mp (mem_filter.mp hj).2)), h1 j, sub_self])
  rw [show i.1 + (i.1 + 1) = 2 * i.1 + 1 by omega, coeff_partial_succ] at hde
  exact ⟨⟨c, hcm, by rw [eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)),
    mul_comm, hce]⟩, ⟨d, hdm, by rw [eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)),
    mul_comm, hde]⟩⟩

/-- **Lemma 4.3(iii) (ordered nodes)**: when `StrictMono t`, `c_i, d_i ∈ Ioo (t 0) (t i)`. -/
theorem newtonHermite_coeffs_deriv_strictMono {m : ℕ} {t a b : Fin m → ℝ}
    (ht : StrictMono t) {U : Set ℝ} (hU_open : IsOpen U) (hU_conv : Convex ℝ U)
    (htU : ∀ j, t j ∈ U) {f : ℝ → ℝ}
    (hf_diff : ∀ j < 2 * m, DifferentiableOn ℝ (iteratedDeriv j f) U)
    (h0 : ∀ j, (newtonHermitePoly t a b).eval (t j) = f (t j))
    (h1 : ∀ j, (newtonHermitePoly t a b).derivative.eval (t j) = deriv f (t j))
    (i : Fin m) (hi : 1 ≤ (i : ℕ)) :
    (∃ c ∈ Set.Ioo (t ⟨0, by omega⟩) (t i),
      a i = iteratedDeriv (2 * (i : ℕ)) f c / (((2 * (i : ℕ)).factorial : ℝ))) ∧
    (∃ d ∈ Set.Ioo (t ⟨0, by omega⟩) (t i),
      b i = iteratedDeriv (2 * (i : ℕ) + 1) f d / (((2 * (i : ℕ) + 1).factorial : ℝ))) := by
  obtain ⟨⟨c, hc, hca⟩, ⟨d, hd, hdb⟩⟩ :=
    newtonHermite_coeffs_deriv_unordered ht.injective hU_open hU_conv htU hf_diff h0 h1 i hi
  let s := (Finset.univ.filter (fun j : Fin m ↦ j ≤ i)).image t
  have hs : s.Nonempty := ⟨t i, mem_image_of_mem t (by simp)⟩
  have hmin : t ⟨0, by omega⟩ ≤ s.min' hs := le_min' s hs _ fun x hx ↦ by
    obtain ⟨j, _, rfl⟩ := mem_image.mp hx; exact ht.monotone (Fin.le_def.mpr (Nat.zero_le _))
  have hmax : s.max' hs ≤ t i := max'_le s hs _ fun x hx ↦ by
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hx; exact ht.monotone (mem_filter.mp hj).2
  exact ⟨⟨c, ⟨hmin.trans_lt hc.1, hc.2.trans_le hmax⟩, hca⟩,
    ⟨d, ⟨hmin.trans_lt hd.1, hd.2.trans_le hmax⟩, hdb⟩⟩

/-- **Cauchy-Rolle pointwise error identity (Lemma 4.3(iv))**:
`f τ - p(τ) = f^(2m)(z) / (2m)! * Π_m(τ)`. -/
theorem exists_newtonHermite_error_eq {m : ℕ} (hm : 1 ≤ m) {t a b : Fin m → ℝ}
    (ht : Function.Injective t) {I : Set ℝ} (hI_conv : Convex ℝ I) (htI : ∀ j, t j ∈ interior I)
    {f : ℝ → ℝ} (hf_cont : ContinuousOn f I)
    (hf_diff : ∀ j < 2 * m, DifferentiableOn ℝ (iteratedDeriv j f) (interior I))
    (h0 : ∀ j, (newtonHermitePoly t a b).eval (t j) = f (t j))
    (h1 : ∀ j, (newtonHermitePoly t a b).derivative.eval (t j) = deriv f (t j))
    {τ : ℝ} (hτ : τ ∈ I) (hτ_not : τ ∉ Set.range t) : ∃ z ∈ interior I,
      f τ - (newtonHermitePoly t a b).eval τ =
        (iteratedDeriv (2 * m) f z / ((2 * m).factorial : ℝ)) * (newtonProd t m).eval τ := by
  classical
  have hpp : 0 < (newtonProd t m).eval τ := newtonProd_eval_pos fun j _ heq ↦ hτ_not ⟨j, heq.symm⟩
  let K : ℝ := (f τ - (newtonHermitePoly t a b).eval τ) / (newtonProd t m).eval τ
  let q : ℝ[X] := newtonHermitePoly t a b + C K * newtonProd t m
  let T_d : Finset ℝ := Finset.univ.image t; let S₀ : Finset ℝ := insert τ T_d
  have hTc : T_d.card = m := by rw [card_image_of_injective _ ht, card_univ, Fintype.card_fin]
  have hTi : ∀ x ∈ T_d, x ∈ interior I := fun x hx ↦ by
    obtain ⟨j, -, rfl⟩ := mem_image.mp hx; exact htI j
  have hS₀I : ∀ x ∈ S₀, x ∈ I := fun x hx ↦
    (mem_insert.mp hx).elim (fun h ↦ h ▸ hτ) (fun h ↦ interior_subset (hTi x h))
  have hf_0 : DifferentiableOn ℝ f (interior I) := by
    simpa [iteratedDeriv_zero] using hf_diff 0 (by omega)
  obtain ⟨z, _, hzi, hze⟩ := exists_iteratedDeriv_coeff_of_mixed (f := f) (r := q) hI_conv hf_cont
    hf_diff hm hm (by omega) (by
      rw [card_insert_of_notMem (fun h ↦ let ⟨j, _, hj⟩ := mem_image.mp h; hτ_not ⟨j, hj⟩), hTc])
    hTc (subset_insert τ T_d) hS₀I hTi
    (fun x hx y hy hxy ↦ by
      rw [← openSegment_eq_Ioo hxy]
      rcases mem_insert.mp hx with rfl | hxT
      · exact hI_conv.openSegment_self_interior_subset_interior hτ
          (hTi y ((mem_insert.mp hy).resolve_left hxy.ne'))
      · exact hI_conv.openSegment_interior_self_subset_interior (hTi x hxT) (hS₀I y hy))
    ((natDegree_add_le _ _).trans (max_le ((newtonHermitePoly_natDegree_le t a b).trans (by omega))
      ((natDegree_C_mul_le _ _).trans ((newtonProd_natDegree t le_rfl).le.trans (by omega)))))
    (fun x hx ↦ by
      rcases mem_insert.mp hx with rfl | hxT
      · dsimp only [q, K]; rw [eval_add, eval_mul, eval_C, div_mul_cancel₀ _ hpp.ne']; ring
      · obtain ⟨j, -, rfl⟩ := mem_image.mp hxT; simp [q, newtonProd_eval_at_lt t j.isLt, h0 j])
    (fun x hx ↦ by
      obtain ⟨j, -, rfl⟩ := mem_image.mp hx
      rw [deriv_sub_poly_eq (hf_0.differentiableAt (isOpen_interior.mem_nhds (htI j))) q]
      simp [q, derivative_add, newtonProd_derivative_eval_at_lt t j.isLt, h1 j])
  rw [show m + m = 2 * m by omega, coeff_add_newtonProd_m hm] at hze
  exact ⟨z, hzi, by rw [← show K = iteratedDeriv (2 * m) f z / ((2 * m).factorial : ℝ) from by
    rw [hze, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))],
    div_mul_cancel₀ _ hpp.ne']⟩

/-- **Lemma 4.3(iv) (inequality)**: `f^(2m) ≥ 0` on `interior I` implies `p ≤ f` on `I`. -/
theorem newtonHermite_le {m : ℕ} (hm : 1 ≤ m) {t a b : Fin m → ℝ} (ht : Function.Injective t)
    {I : Set ℝ} (hI_conv : Convex ℝ I) (htI : ∀ j, t j ∈ interior I) {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f I) (hf_d : ∀ j < 2 * m, DifferentiableOn ℝ (iteratedDeriv j f)
      (interior I)) (h0 : ∀ j, (newtonHermitePoly t a b).eval (t j) = f (t j))
    (h1 : ∀ j, (newtonHermitePoly t a b).derivative.eval (t j) = deriv f (t j))
    (hpos : ∀ u ∈ interior I, 0 ≤ iteratedDeriv (2 * m) f u) :
    ∀ τ ∈ I, (newtonHermitePoly t a b).eval τ ≤ f τ := fun τ hτ ↦ by
  by_cases hmem : τ ∈ Set.range t; · obtain ⟨j, rfl⟩ := hmem; exact (h0 j).le
  obtain ⟨z, hz, herr⟩ := exists_newtonHermite_error_eq hm ht hI_conv htI hf_cont hf_d h0 h1 hτ hmem
  linarith [herr ▸ mul_nonneg (div_nonneg (hpos z hz) (Nat.cast_nonneg _))
    (newtonProd_eval_nonneg t m τ)]

/-- **Lemma 4.3(iv) (strict inequality)**: `f^(2m) > 0` implies `p < f` off `Set.range t`. -/
theorem newtonHermite_lt {m : ℕ} (hm : 1 ≤ m) {t a b : Fin m → ℝ} (ht : Function.Injective t)
    {I : Set ℝ} (hI_conv : Convex ℝ I) (htI : ∀ j, t j ∈ interior I) {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f I) (hf_d : ∀ j < 2 * m, DifferentiableOn ℝ (iteratedDeriv j f)
      (interior I)) (h0 : ∀ j, (newtonHermitePoly t a b).eval (t j) = f (t j))
    (h1 : ∀ j, (newtonHermitePoly t a b).derivative.eval (t j) = deriv f (t j))
    (hpos : ∀ u ∈ interior I, 0 < iteratedDeriv (2 * m) f u) :
    ∀ τ ∈ I, τ ∉ Set.range t → (newtonHermitePoly t a b).eval τ < f τ := fun τ hτ hmem ↦ by
  obtain ⟨z, hz, herr⟩ := exists_newtonHermite_error_eq hm ht hI_conv htI hf_cont hf_d h0 h1 hτ hmem
  linarith [herr ▸ mul_pos (div_pos (hpos z hz) (Nat.cast_pos.mpr (Nat.factorial_pos _)))
    (newtonProd_eval_pos fun j _ heq ↦ hmem ⟨j, heq.symm⟩)]

private lemma exists_conv_interval_toReal {f : ℝ → EReal}
    (hf_bot : ∀ u ∈ Set.Icc (-1 : ℝ) 1, f u ≠ ⊥) (hf_top : ∀ u ∈ Set.Ioo (-1 : ℝ) 1, f u ≠ ⊤)
    (hf_cont : ContinuousOn f (Set.Ico (-1 : ℝ) 1))
    (hf_tend : Filter.Tendsto f (𝓝[<] (1 : ℝ)) (𝓝 (f 1))) {u : ℝ}
    (hu : u ∈ Set.Icc (-1 : ℝ) 1) (hutop : f u ≠ ⊤) : ∃ I : Set ℝ, Convex ℝ I ∧
      interior I = Set.Ioo (-1 : ℝ) 1 ∧ u ∈ I ∧ ContinuousOn (fun x ↦ (f x).toReal) I := by
  have hc_Ioo : ContinuousOn (fun x ↦ (f x).toReal) (Set.Ioo (-1 : ℝ) 1) :=
    EReal.continuousOn_toReal.comp (hf_cont.mono Set.Ioo_subset_Ico_self) fun x hx ↦ by
      simp [hf_bot x (Set.Ioo_subset_Icc_self hx), hf_top x hx]
  rcases eq_or_lt_of_le hu.1 with rfl | hgt
  · refine ⟨Set.Ico (-1) 1, convex_Ico _ _, interior_Ico, ⟨le_rfl, by norm_num⟩,
      EReal.continuousOn_toReal.comp hf_cont fun x hx ↦ ?_⟩
    simp [hf_bot x ⟨hx.1, hx.2.le⟩,
      (eq_or_lt_of_le hx.1).elim (fun h ↦ h ▸ hutop) fun h ↦ hf_top x ⟨h, hx.2⟩]
  · rcases eq_or_lt_of_le hu.2 with rfl | hlt
    · refine ⟨Set.Ioc (-1) 1, convex_Ioc _ _, interior_Ioc, ⟨by norm_num, le_rfl⟩, fun x hx ↦ ?_⟩
      have ht := (EReal.continuousOn_toReal.continuousAt ((IsClosed.union isClosed_singleton
        isClosed_singleton).isOpen_compl.mem_nhds
        (by simp [hf_bot 1 ⟨by norm_num, le_rfl⟩, hutop]))).tendsto.comp hf_tend
      rcases eq_or_lt_of_le hx.2 with rfl | hxlt
      · rw [← Set.Ioo_union_right (by norm_num : (-1 : ℝ) < 1)]
        exact ContinuousWithinAt.union
          (ht.mono_left (nhdsWithin_mono 1 Set.Ioo_subset_Iio_self)) continuousWithinAt_singleton
      · exact (hc_Ioo.continuousAt (isOpen_Ioo.mem_nhds ⟨hx.1, hxlt⟩)).continuousWithinAt
    · exact ⟨Set.Ioo (-1) 1, convex_Ioo _ _, interior_Ioo, ⟨hgt, hlt⟩, hc_Ioo⟩

/-- **`EReal` extension of Lemma 4.3(iv) on `[-1, 1]`**: `p(u) ≤ f(u)`. -/
theorem newtonHermite_ereal_le {m : ℕ} (hm : 1 ≤ m) {t a b : Fin m → ℝ}
    (ht : Function.Injective t) (ht_mem : ∀ j, t j ∈ Set.Ioo (-1 : ℝ) 1) {f : ℝ → EReal}
    (hf_bot : ∀ u ∈ Set.Icc (-1 : ℝ) 1, f u ≠ ⊥) (hf_top : ∀ u ∈ Set.Ioo (-1 : ℝ) 1, f u ≠ ⊤)
    (hf_cont : ContinuousOn f (Set.Ico (-1 : ℝ) 1))
    (hf_tend : Filter.Tendsto f (𝓝[<] (1 : ℝ)) (𝓝 (f 1))) (hf_d : ∀ j < 2 * m,
      DifferentiableOn ℝ (iteratedDeriv j (fun u ↦ (f u).toReal)) (Set.Ioo (-1 : ℝ) 1))
    (h0 : ∀ j, (newtonHermitePoly t a b).eval (t j) = (f (t j)).toReal)
    (h1 : ∀ j, (newtonHermitePoly t a b).derivative.eval (t j) = deriv (fun u ↦ (f u).toReal)
      (t j)) (hpos : ∀ u ∈ Set.Ioo (-1 : ℝ) 1, 0 ≤ iteratedDeriv (2 * m) (fun v ↦ (f v).toReal)
      u) : ∀ u ∈ Set.Icc (-1 : ℝ) 1, (((newtonHermitePoly t a b).eval u : ℝ) : EReal) ≤ f u := by
  intro u hu; by_cases htop : f u = ⊤; · simp [htop]
  obtain ⟨I, hc, hi, huI, hfI⟩ := exists_conv_interval_toReal hf_bot hf_top hf_cont hf_tend hu htop
  rw [← EReal.coe_toReal htop (hf_bot u hu), EReal.coe_le_coe_iff]
  exact newtonHermite_le hm ht hc (fun j ↦ hi ▸ ht_mem j) hfI (fun j hj ↦ hi ▸ hf_d j hj)
    h0 h1 (fun x hx ↦ hpos x (hi ▸ hx)) u huI

/-- **Strict `EReal` extension of Lemma 4.3(iv) on `[-1, 1] \ Set.range t`**: `p(u) < f(u)`. -/
theorem newtonHermite_ereal_lt {m : ℕ} (hm : 1 ≤ m) {t a b : Fin m → ℝ}
    (ht : Function.Injective t) (ht_mem : ∀ j, t j ∈ Set.Ioo (-1 : ℝ) 1) {f : ℝ → EReal}
    (hf_bot : ∀ u ∈ Set.Icc (-1 : ℝ) 1, f u ≠ ⊥) (hf_top : ∀ u ∈ Set.Ioo (-1 : ℝ) 1, f u ≠ ⊤)
    (hf_cont : ContinuousOn f (Set.Ico (-1 : ℝ) 1))
    (hf_tend : Filter.Tendsto f (𝓝[<] (1 : ℝ)) (𝓝 (f 1))) (hf_d : ∀ j < 2 * m,
      DifferentiableOn ℝ (iteratedDeriv j (fun u ↦ (f u).toReal)) (Set.Ioo (-1 : ℝ) 1))
    (h0 : ∀ j, (newtonHermitePoly t a b).eval (t j) = (f (t j)).toReal)
    (h1 : ∀ j, (newtonHermitePoly t a b).derivative.eval (t j) = deriv (fun u ↦ (f u).toReal)
      (t j)) (hpos : ∀ u ∈ Set.Ioo (-1 : ℝ) 1, 0 < iteratedDeriv (2 * m) (fun v ↦ (f v).toReal)
      u) : ∀ u ∈ Set.Icc (-1 : ℝ) 1, u ∉ Set.range t →
      (((newtonHermitePoly t a b).eval u : ℝ) : EReal) < f u := by
  intro u hu hn; by_cases htop : f u = ⊤; · simp [htop]
  obtain ⟨I, hc, hi, huI, hfI⟩ := exists_conv_interval_toReal hf_bot hf_top hf_cont hf_tend hu htop
  rw [← EReal.coe_toReal htop (hf_bot u hu), EReal.coe_lt_coe_iff]
  exact newtonHermite_lt hm ht hc (fun j ↦ hi ▸ ht_mem j) hfI (fun j hj ↦ hi ▸ hf_d j hj)
    h0 h1 (fun x hx ↦ hpos x (hi ▸ hx)) u huI hn

/-! ### 4. Counterexample for Unordered Nodes -/

private def pow7Deriv (k : ℕ) (u : ℝ) : ℝ :=
  if 0 ≤ u then ((Nat.descFactorial 7 k : ℕ) : ℝ) * u ^ (7 - k) else 0

private lemma hasDerivAt_pow7Deriv {k : ℕ} (hk : k ≤ 5) (u : ℝ) :
    HasDerivAt (pow7Deriv k) (pow7Deriv (k + 1) u) u := by
  rcases lt_trichotomy u 0 with hn | rfl | hp
  · rw [show pow7Deriv (k + 1) u = 0 by simp [pow7Deriv, hn.not_ge]]
    exact (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq (Filter.eventually_of_mem
      (isOpen_Iio.mem_nhds hn) fun x hx ↦ by simp [pow7Deriv, hx.not_ge])
  · have hp1 := ((hasDerivAt_pow (7 - k) (0 : ℝ)).const_mul
      ((Nat.descFactorial 7 k : ℕ) : ℝ)).hasDerivWithinAt (s := Set.Ici 0)
    rw [zero_pow (by omega), mul_zero, mul_zero] at hp1
    have hIci : HasDerivWithinAt (pow7Deriv k) 0 (Set.Ici 0) 0 :=
      hp1.congr (fun x hx ↦ by simp [pow7Deriv, Set.mem_Ici.mp hx]) (by simp [pow7Deriv])
    have hIic : HasDerivWithinAt (pow7Deriv k) 0 (Set.Iic 0) 0 :=
      (hasDerivWithinAt_const 0 (Set.Iic 0) (0 : ℝ)).congr (fun x hx ↦ by
        rcases eq_or_lt_of_le (Set.mem_Iic.mp hx) with rfl | hlt
        · simp [pow7Deriv, zero_pow (by omega : 7 - k ≠ 0)]
        · simp [pow7Deriv, hlt.not_ge]) (by simp [pow7Deriv, zero_pow (by omega : 7 - k ≠ 0)])
    have hu := hIic.union hIci; rw [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hu
    rwa [show pow7Deriv (k + 1) 0 = 0 by simp [pow7Deriv]; omega]
  · have hp0 : HasDerivAt (pow7Deriv k)
        (((Nat.descFactorial 7 k : ℕ) : ℝ) * (((7 - k : ℕ) : ℝ) * u ^ (7 - k - 1))) u :=
      ((hasDerivAt_pow (7 - k) u).const_mul _).congr_of_eventuallyEq (Filter.eventually_of_mem
        (isOpen_Ioi.mem_nhds hp) fun x hx ↦ by simp [pow7Deriv, hx.le])
    rwa [show ((Nat.descFactorial 7 k : ℕ) : ℝ) * (((7 - k : ℕ) : ℝ) * u ^ (7 - k - 1)) =
        pow7Deriv (k + 1) u by
      simp only [pow7Deriv, hp.le, ↓reduceIte, show 7 - (k + 1) = 7 - k - 1 by omega,
        Nat.descFactorial_succ, Nat.cast_mul]; ring] at hp0

private lemma iteratedDeriv_pow7Deriv {k : ℕ} (hk : k ≤ 6) :
    iteratedDeriv k (pow7Deriv 0) = pow7Deriv k := by
  induction k with | zero => rfl | succ k ih =>
    ext u; rw [iteratedDeriv_succ, ih (by omega), (hasDerivAt_pow7Deriv (by omega) u).deriv]

/-- **Counterexample to literal unordered Lemma 4.3(iii)**: `t = ![0, 2, -1]`, `f(u) = max(u, 0)^7`
fails both `(t 0, t 2)` and `(min (t 0) (t 2), max (t 0) (t 2))` for `a 2, b 2`. -/
theorem newtonHermite_literal_unordered_counterexample :
    let t : Fin 3 → ℝ := ![0, 2, -1]; let I : Set ℝ := Set.Icc (-3 : ℝ) 3
    let f : ℝ → ℝ := fun u ↦ if 0 ≤ u then u ^ 7 else 0
    Function.Injective t ∧ (∀ j, t j ∈ interior I) ∧ ContinuousOn f I ∧
      (∀ j < 2 * 3, DifferentiableOn ℝ (iteratedDeriv j f) (interior I)) ∧
      (∃ a b : Fin 3 → ℝ, (∀ j, (newtonHermitePoly t a b).eval (t j) = f (t j)) ∧
        (∀ j, (newtonHermitePoly t a b).derivative.eval (t j) = deriv f (t j))) ∧
      (∀ a b : Fin 3 → ℝ, (∀ j, (newtonHermitePoly t a b).eval (t j) = f (t j)) →
        (∀ j, (newtonHermitePoly t a b).derivative.eval (t j) = deriv f (t j)) →
        (¬ ∃ c ∈ Set.Ioo (t 0) (t 2), a 2 = iteratedDeriv 4 f c / ((4 : ℕ).factorial : ℝ)) ∧
        (¬ ∃ d ∈ Set.Ioo (t 0) (t 2), b 2 = iteratedDeriv 5 f d / ((5 : ℕ).factorial : ℝ)) ∧
        (¬ ∃ c ∈ Set.Ioo (min (t 0) (t 2)) (max (t 0) (t 2)),
          a 2 = iteratedDeriv 4 f c / ((4 : ℕ).factorial : ℝ)) ∧
        (¬ ∃ d ∈ Set.Ioo (min (t 0) (t 2)) (max (t 0) (t 2)),
          b 2 = iteratedDeriv 5 f d / ((5 : ℕ).factorial : ℝ))) := by
  let t : Fin 3 → ℝ := ![0, 2, -1]; let I : Set ℝ := Set.Icc (-3 : ℝ) 3
  let f : ℝ → ℝ := fun u ↦ if 0 ≤ u then u ^ 7 else 0
  have hfe : f = pow7Deriv 0 := by ext u; simp [f, pow7Deriv]
  have ht_inj : Function.Injective t := fun i j h ↦ by
    fin_cases i <;> fin_cases j <;> simp [t] at h ⊢ <;> norm_num at h
  have ht_int : ∀ j, t j ∈ interior I := fun j ↦ by
    rw [interior_Icc]; fin_cases j <;> simp [t] <;> norm_num
  have hf_diff : ∀ j < 2 * 3, DifferentiableOn ℝ (iteratedDeriv j f) (interior I) := fun j hj ↦ by
    rw [hfe, iteratedDeriv_pow7Deriv (by omega)]
    exact fun u _ ↦ (hasDerivAt_pow7Deriv (by omega) u).differentiableAt.differentiableWithinAt
  have hf_cont : ContinuousOn f I := (show Differentiable ℝ f by rw [hfe]; exact fun u ↦
    (hasDerivAt_pow7Deriv (k := 0) (by omega) u).differentiableAt).continuous.continuousOn
  let a₀ : Fin 3 → ℝ := ![0, 32, 208 / 9]; let b₀ : Fin 3 → ℝ := ![0, 80, 176 / 27]
  have hp_exp : newtonHermitePoly t a₀ b₀ = C (a₀ 0) + C (b₀ 0) * (X - C (t 0)) +
      (C (a₀ 1) + C (b₀ 1) * (X - C (t 1))) * (X - C (t 0)) ^ 2 +
      (C (a₀ 2) + C (b₀ 2) * (X - C (t 2))) * ((X - C (t 0)) ^ 2 * (X - C (t 1)) ^ 2) := by
    have h1 : newtonProd t 1 = (X - C (t 0)) ^ 2 := by
      rw [newtonProd_succ t (by omega), newtonProd_zero, one_mul]; rfl
    have h2 : newtonProd t 2 = (X - C (t 0)) ^ 2 * (X - C (t 1)) ^ 2 := by
      rw [newtonProd_succ t (by omega), h1]; rfl
    rw [newtonHermitePoly_def, Fin.sum_univ_three]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, newtonProd_zero, h1, h2]; ring
  have h0_ex : ∀ j, (newtonHermitePoly t a₀ b₀).eval (t j) = f (t j) := fun j ↦ by
    rw [hp_exp]; fin_cases j <;> simp [t, a₀, b₀, f] <;> norm_num
  have h1_ex : ∀ j, (newtonHermitePoly t a₀ b₀).derivative.eval (t j) = deriv f (t j) := fun j ↦ by
    rw [hp_exp, (iteratedDeriv_one (f := f)).symm.trans
      (hfe ▸ iteratedDeriv_pow7Deriv (k := 1) (by omega))]
    fin_cases j <;> simp [t, a₀, b₀, pow7Deriv, derivative_add, derivative_pow] <;> norm_num
  refine ⟨ht_inj, ht_int, hf_cont, hf_diff, ⟨a₀, b₀, h0_ex, h1_ex⟩, fun a b h0 h1 ↦ ?_⟩
  obtain ⟨_, _, huniq⟩ := existsUnique_newtonHermite_coeffs (by omega : 1 ≤ 3) ht_inj f
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp
    ((huniq (a, b) ⟨h0, h1⟩).trans (huniq (a₀, b₀) ⟨h0_ex, h1_ex⟩).symm)
  have hk0 : ∀ k ≤ 6, ∀ c < (0 : ℝ), iteratedDeriv k f c = 0 := fun k hk c hc ↦ by
    rw [hfe, iteratedDeriv_pow7Deriv hk]; simp [pow7Deriv, hc.not_ge]
  have hm0 : min (t 0) (t 2) = -1 ∧ max (t 0) (t 2) = 0 := by simp [t]
  refine ⟨fun ⟨_, hc, _⟩ ↦ by dsimp [t] at hc; linarith [hc.1, hc.2],
    fun ⟨_, hd, _⟩ ↦ by dsimp [t] at hd; linarith [hd.1, hd.2], fun ⟨c, hc, hca⟩ ↦ by
      rw [hm0.1, hm0.2] at hc; rw [hk0 4 (by omega) c hc.2, zero_div] at hca; simp [a₀] at hca,
    fun ⟨d, hd, hdb⟩ ↦ by
      rw [hm0.1, hm0.2] at hd; rw [hk0 5 (by omega) d hd.2, zero_div] at hdb; simp [b₀] at hdb⟩

end Papers.arxiv_2210_04295
