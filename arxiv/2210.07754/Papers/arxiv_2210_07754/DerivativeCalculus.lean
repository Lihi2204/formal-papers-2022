module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Resch, Chen Yuan, Yihan Zhang,
   "Zero-Rate Thresholds and New Capacity Bounds for List-Decoding and List-Recovery",
   arXiv:2210.07754, https://arxiv.org/abs/2210.07754, DOI:
   https://doi.org/10.1109/tit.2024.3430842. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Data.Fin.MonomialCalculus
public import Papers.arxiv_2210_07754.PluralityCalculus

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Derivative Calculus for $f_{q,L,\ell}$ and $g_{q,L,\ell}$

Formalizes Lemma 2, the first and second partial derivatives of
$f_{q,L,\ell}$, the second derivative formula `\label{eq:exp-gqL''}` for $g_{q,L,\ell}$, and
Remark `\label{rk:binary-easy}` (closed-form binary list-decoding threshold $p_*(2,L,w)$ and its
second derivative) under standard Lean axioms for `arXiv:2210.07754`.

## Main declarations

* **Partial derivatives of $f_{q,L,\ell}$**: `coordDeriv_fPoly`,
  `differentiable_coordDeriv_fPoly`, `coordDeriv_fPoly_literal_counterexample`,
  `coordDeriv_coordDeriv_fPoly`.
* **Second derivative of $g_{q,L,\ell}$**: `gEllCoeff`, `deriv_gPoly_eq`,
  `deriv_deriv_gPoly_eq`, `deriv_deriv_gPoly_eq_ratio`.
* **Binary case (`q = 2, ℓ = 1`)**: `binaryThresholdSum`, `deriv_deriv_thresholdFun_bin2`,
  `thresholdFun_bin2_formula`, `gPoly_bin2_formula`, `concaveOn_thresholdFun_bin2`,
  `strictMonoOn_thresholdFun_bin2`.

## Source correspondence

* `list-dec-qary-and-list-rec.tex`:
  * `\label{lemma:derivs}`,
    proof `\label{subsec:deriv-expressions}`: `coordDeriv_fPoly`,
    `coordDeriv_coordDeriv_fPoly`, `gEllCoeff`, `deriv_deriv_gPoly_eq`,
    `deriv_deriv_gPoly_eq_ratio`.
  * `\label{rk:binary-easy}`: `binaryThresholdSum`, `deriv_deriv_thresholdFun_bin2`,
    `thresholdFun_bin2_formula`, `gPoly_bin2_formula`, `concaveOn_thresholdFun_bin2`,
    `strictMonoOn_thresholdFun_bin2`.

## Formalization Notes

* `\label{eq:fqL'-exp}` (`list-dec-qary-and-list-rec.tex:803`, repeated at L862): states
  $\frac{\partial}{\partial p_j} f_{q,L,\ell}(P)$ as a sum over $\mathcal{A}_{q,L}$ with
  $\binom{L}{\mathbf{a}}$ (or $\binom{L-1}{\mathbf{a}}$ over $\mathcal{A}_{q,L}$), whereas the
  proof (`subsec:deriv-expressions`, L1506) correctly obtains $\mathcal{A}_{q,L-1}$ and
  $\binom{L-1}{\mathbf{a}}$. Recorded in `coordDeriv_fPoly` (repaired) and
  `coordDeriv_fPoly_literal_counterexample`.
-/

public section

namespace Papers.arxiv_2210_07754

open Finset Function Real Set
open scoped ContDiff

/-! ### 1. Partial Derivatives of $f_{q, L, \ell}$ -/

section PartialDerivs

private lemma coordDeriv_prod_pow {q : ℕ} (j : Fin q) (a : Fin q → ℕ) (P : Fin q → ℝ) :
    MultiIndex.coordDeriv ℝ j (fun Q : Fin q → ℝ ↦ ∏ i : Fin q, Q i ^ a i) P =
      if a j = 0 then 0
      else (a j : ℝ) * ∏ i : Fin q, P i ^ Function.update a j (a j - 1) i := by
  have hprod := MultiIndex.coordDeriv_prod (𝕜 := ℝ) (g := fun i (t : ℝ) ↦ t ^ a i)
    (fun i ↦ differentiable_id.pow (a i)) j
  rw [congrFun hprod P]
  split_ifs with haj
  · refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    simp [haj]
  · rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    have hj_deriv : deriv (fun t : ℝ ↦ t ^ a j) (P j) = (a j : ℝ) * P j ^ (a j - 1) := by
      have hd : HasDerivAt (fun t : ℝ ↦ t ^ a j) ((a j : ℝ) * P j ^ (a j - 1)) (P j) := by
        simpa using (hasDerivAt_id' (P j)).fun_pow (a j)
      exact hd.deriv
    have hupdate : Function.update (fun i (t : ℝ) ↦ t ^ a i) j
        (deriv (fun t : ℝ ↦ t ^ a j)) j (P j) = (a j : ℝ) * P j ^ (a j - 1) := by
      simp [hj_deriv]
    have herase : ∏ i ∈ Finset.univ.erase j,
          Function.update (fun i (t : ℝ) ↦ t ^ a i) j
            (deriv (fun t : ℝ ↦ t ^ a j)) i (P i) =
        ∏ i ∈ Finset.univ.erase j, P i ^ Function.update a j (a j - 1) i := by
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hij : i ≠ j := Finset.ne_of_mem_erase hi
      simp [Function.update_of_ne hij]
    rw [hupdate, herase, ← Finset.mul_prod_erase Finset.univ
      (fun i ↦ P i ^ Function.update a j (a j - 1) i) (Finset.mem_univ j), Function.update_self]
    ring

private lemma multinomCoeff_succ_mul {q m : ℕ} {b : Fin q → ℕ} (hb : b ∈ countTupleSet q m)
    (j : Fin q) :
    multinomCoeff (m + 1) (b + (Pi.single j 1 : Fin q → ℕ)) * (b j + 1) =
      (m + 1) * multinomCoeff m b := by
  let ej : Fin q → ℕ := Pi.single j 1
  have hmem : b + ej ∈ countTupleSet q (m + 1) := by
    rw [mem_countTupleSet]
    simp only [Pi.add_apply]
    rw [Finset.sum_add_distrib, mem_countTupleSet.mp hb, Finset.sum_pi_single']
    simp
  have hprod_pos : 0 < ∏ i : Fin q, (b i).factorial :=
    Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _
  have hprod_eq : ∏ i : Fin q, ((b + ej) i).factorial =
      (b j + 1) * ∏ i : Fin q, (b i).factorial := by
    rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ ((b + ej) i).factorial) (Finset.mem_univ j),
      ← Finset.mul_prod_erase Finset.univ (fun i ↦ (b i).factorial) (Finset.mem_univ j)]
    have hj : (b + ej) j = b j + 1 := by simp [ej]
    have herase : ∏ i ∈ Finset.univ.erase j, ((b + ej) i).factorial =
        ∏ i ∈ Finset.univ.erase j, (b i).factorial := by
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hij : i ≠ j := Finset.ne_of_mem_erase hi
      simp [ej, hij]
    rw [hj, herase, Nat.factorial_succ, mul_assoc]
  have hmul : (multinomCoeff (m + 1) (b + ej) * (b j + 1)) * ∏ i : Fin q, (b i).factorial =
      ((m + 1) * multinomCoeff m b) * ∏ i : Fin q, (b i).factorial := by
    calc (multinomCoeff (m + 1) (b + ej) * (b j + 1)) * ∏ i : Fin q, (b i).factorial
        = multinomCoeff (m + 1) (b + ej) * ((b j + 1) * ∏ i : Fin q, (b i).factorial) := by ring
      _ = (∏ i : Fin q, ((b + ej) i).factorial) * multinomCoeff (m + 1) (b + ej) := by
            rw [← hprod_eq, mul_comm]
      _ = (m + 1).factorial := multinomCoeff_mul_prod_factorial hmem
      _ = (m + 1) * m.factorial := Nat.factorial_succ m
      _ = (m + 1) * ((∏ i : Fin q, (b i).factorial) * multinomCoeff m b) := by
            rw [multinomCoeff_mul_prod_factorial hb]
      _ = ((m + 1) * multinomCoeff m b) * ∏ i : Fin q, (b i).factorial := by ring
  exact Nat.eq_of_mul_eq_mul_right hprod_pos hmul

private lemma coordDeriv_multinomialSum {q m : ℕ} (c : (Fin q → ℕ) → ℝ) (j : Fin q)
    (P : Fin q → ℝ) :
    MultiIndex.coordDeriv ℝ j
      (fun Q : Fin q → ℝ ↦ ∑ a ∈ countTupleSet q (m + 1),
        (multinomCoeff (m + 1) a : ℝ) * c a * ∏ i : Fin q, Q i ^ a i) P =
      ((m + 1 : ℕ) : ℝ) * ∑ b ∈ countTupleSet q m,
        (multinomCoeff m b : ℝ) * c (b + (Pi.single j 1 : Fin q → ℕ)) *
          ∏ i : Fin q, P i ^ b i := by
  let F : (Fin q → ℕ) → (Fin q → ℝ) → ℝ := fun a Q ↦
    (multinomCoeff (m + 1) a : ℝ) * c a * ∏ i : Fin q, Q i ^ a i
  have hterm_diff : ∀ a ∈ countTupleSet q (m + 1), Differentiable ℝ (F a) := fun a _ ↦ by
    have hc : ContDiff ℝ ∞ (F a) := ContDiff.mul contDiff_const
      (contDiff_prod fun i _ ↦ (contDiff_apply ℝ (fun _ : Fin q ↦ ℝ) i).pow (a i))
    exact hc.differentiable (by simp)
  have hsum := MultiIndex.coordDeriv_sum (𝕜 := ℝ) (countTupleSet q (m + 1)) (F := F) j hterm_diff
  change MultiIndex.coordDeriv ℝ j (fun Q ↦ ∑ a ∈ countTupleSet q (m + 1), F a Q) P = _
  rw [congrFun hsum P]
  have hterm : ∀ a : Fin q → ℕ, MultiIndex.coordDeriv ℝ j (F a) P =
      if a j = 0 then 0
      else (multinomCoeff (m + 1) a : ℝ) * (a j : ℝ) * c a *
        ∏ i : Fin q, P i ^ Function.update a j (a j - 1) i := fun a ↦ by
    have hcm := MultiIndex.coordDeriv_const_mul (𝕜 := ℝ)
      ((multinomCoeff (m + 1) a : ℝ) * c a) j (fun Q : Fin q → ℝ ↦ ∏ i : Fin q, Q i ^ a i)
    change MultiIndex.coordDeriv ℝ j
      (fun Q ↦ ((multinomCoeff (m + 1) a : ℝ) * c a) * ∏ i : Fin q, Q i ^ a i) P = _
    rw [congrFun hcm P, coordDeriv_prod_pow]
    split_ifs <;> ring
  simp_rw [hterm]
  rw [← Finset.sum_filter_add_sum_filter_not (countTupleSet q (m + 1)) (fun a ↦ a j ≠ 0)]
  have hzero : ∑ a ∈ (countTupleSet q (m + 1)).filter (fun a ↦ ¬ a j ≠ 0),
      (if a j = 0 then (0 : ℝ)
       else (multinomCoeff (m + 1) a : ℝ) * (a j : ℝ) * c a *
         ∏ i : Fin q, P i ^ Function.update a j (a j - 1) i) = 0 :=
    Finset.sum_eq_zero fun a ha ↦ by
      have h0 : a j = 0 := not_not.mp (Finset.mem_filter.mp ha).2
      simp [h0]
  rw [hzero, add_zero, Finset.mul_sum]
  refine Finset.sum_bij'
    (fun a _ ↦ Function.update a j (a j - 1))
    (fun b _ ↦ b + (Pi.single j 1 : Fin q → ℕ))
    (fun a ha ↦ ?_) (fun b hb ↦ ?_) (fun a ha ↦ ?_) (fun b _ ↦ ?_) (fun a ha ↦ ?_)
  · obtain ⟨ha_mem, haj⟩ := Finset.mem_filter.mp ha
    rw [mem_countTupleSet] at ha_mem ⊢
    have hsu := Finset.add_sum_erase (Finset.univ : Finset (Fin q))
      (Function.update a j (a j - 1)) (Finset.mem_univ j)
    have hsu2 := Finset.add_sum_erase (Finset.univ : Finset (Fin q)) a (Finset.mem_univ j)
    have hcong : ∑ i ∈ Finset.univ.erase j, Function.update a j (a j - 1) i =
        ∑ i ∈ Finset.univ.erase j, a i :=
      Finset.sum_congr rfl fun i hi ↦ Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _
    rw [Function.update_self, hcong] at hsu
    omega
  · simp only [Finset.mem_filter, mem_countTupleSet, Pi.add_apply, Pi.single_eq_same] at hb ⊢
    refine ⟨?_, by omega⟩
    rw [Finset.sum_add_distrib, hb, Finset.sum_pi_single']
    simp
  · have haj : a j ≠ 0 := (Finset.mem_filter.mp ha).2
    ext i
    by_cases hij : i = j
    · subst hij; simp; omega
    · simp [hij]
  · ext i
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  · obtain ⟨ha_mem, haj⟩ := Finset.mem_filter.mp ha
    let ej : Fin q → ℕ := Pi.single j 1
    let b : Fin q → ℕ := Function.update a j (a j - 1)
    have hb : b ∈ countTupleSet q m := by
      rw [mem_countTupleSet] at ha_mem ⊢
      have hsu := Finset.add_sum_erase (Finset.univ : Finset (Fin q)) b (Finset.mem_univ j)
      have hsu2 := Finset.add_sum_erase (Finset.univ : Finset (Fin q)) a (Finset.mem_univ j)
      have hcong : ∑ i ∈ Finset.univ.erase j, b i = ∑ i ∈ Finset.univ.erase j, a i :=
        Finset.sum_congr rfl fun i hi ↦ Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _
      have hbj : b j = a j - 1 := Function.update_self j (a j - 1) a
      omega
    have hba : b + ej = a := by
      ext i
      by_cases hij : i = j
      · subst hij; simp [b, ej]; omega
      · simp [b, ej, hij]
    have hmul : (multinomCoeff (m + 1) a : ℝ) * (a j : ℝ) =
        ((m + 1 : ℕ) : ℝ) * (multinomCoeff m b : ℝ) := by
      have hba' : b + (Pi.single j 1 : Fin q → ℕ) = a := hba
      rw [← hba']
      simp only [Pi.add_apply, Pi.single_eq_same]
      exact_mod_cast multinomCoeff_succ_mul hb j
    change (if a j = 0 then (0 : ℝ)
      else (multinomCoeff (m + 1) a : ℝ) * (a j : ℝ) * c a * ∏ i : Fin q, P i ^ b i) =
      ((m + 1 : ℕ) : ℝ) * ((multinomCoeff m b : ℝ) * c (b + ej) * ∏ i : Fin q, P i ^ b i)
    simp only [haj, ↓reduceIte]
    rw [hba, show (multinomCoeff (m + 1) a : ℝ) * (a j : ℝ) * c a * ∏ i : Fin q, P i ^ b i =
        ((multinomCoeff (m + 1) a : ℝ) * (a j : ℝ)) * c a * ∏ i : Fin q, P i ^ b i by ring,
      hmul]
    ring

/-- **First partial derivative of $f_{q, L, \ell}$** (`\label{eq:fqL'-exp}`, repaired from
$\mathcal{A}_{q,L}$ to $\mathcal{A}_{q,L-1}$ per Eq. (1506)): for `1 ≤ L`,
$\frac{\partial}{\partial p_j} f_{q,L,\ell}(P) = L \sum_{\mathbf{a} \in \mathcal{A}_{q,L-1}}
\binom{L-1}{\mathbf{a}} \max_\ell\{\mathbf{a} + \mathbf{e}_j\} \prod_{i=1}^q P_i^{a_i}$. -/
theorem coordDeriv_fPoly {q L ℓ : ℕ} (hL : 1 ≤ L) (j : Fin q) (P : Fin q → ℝ) :
    MultiIndex.coordDeriv ℝ j (fPoly q L ℓ) P =
      (L : ℝ) * ∑ a ∈ countTupleSet q (L - 1),
        (multinomCoeff (L - 1) a : ℝ) * (topSum ℓ (a + (Pi.single j 1 : Fin q → ℕ)) : ℝ) *
          ∏ i : Fin q, P i ^ a i := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : L ≠ 0)
  have hfun : fPoly q (m + 1) ℓ = fun Q : Fin q → ℝ ↦
      ∑ a ∈ countTupleSet q (m + 1),
        (multinomCoeff (m + 1) a : ℝ) * (topSum ℓ a : ℝ) * ∏ i : Fin q, Q i ^ a i :=
    funext (fPoly_eq_multinomial q (m + 1) ℓ)
  rw [hfun]
  simpa using coordDeriv_multinomialSum (q := q) (m := m) (fun a ↦ (topSum ℓ a : ℝ)) j P

/-- Smoothness (`ContDiff ℝ ∞`) of `MultiIndex.coordDeriv ℝ j (fPoly q L ℓ)` when `1 ≤ L`. -/
theorem contDiff_coordDeriv_fPoly {q L ℓ : ℕ} (hL : 1 ≤ L) (j : Fin q) :
    ContDiff ℝ ∞ (MultiIndex.coordDeriv ℝ j (fPoly q L ℓ)) := by
  have hfun : MultiIndex.coordDeriv ℝ j (fPoly q L ℓ) = fun P : Fin q → ℝ ↦
      (L : ℝ) * ∑ a ∈ countTupleSet q (L - 1),
        (multinomCoeff (L - 1) a : ℝ) * (topSum ℓ (a + (Pi.single j 1 : Fin q → ℕ)) : ℝ) *
          ∏ i : Fin q, P i ^ a i :=
    funext (coordDeriv_fPoly hL j)
  rw [hfun]
  refine ContDiff.mul contDiff_const (ContDiff.sum fun a _ ↦ ContDiff.mul contDiff_const ?_)
  exact contDiff_prod fun i _ ↦ (contDiff_apply ℝ (fun _ : Fin q ↦ ℝ) i).pow (a i)

/-- Global differentiability of `MultiIndex.coordDeriv ℝ j (fPoly q L ℓ)` when `1 ≤ L`. -/
theorem differentiable_coordDeriv_fPoly {q L ℓ : ℕ} (hL : 1 ≤ L) (j : Fin q) :
    Differentiable ℝ (MultiIndex.coordDeriv ℝ j (fPoly q L ℓ)) :=
  (contDiff_coordDeriv_fPoly hL j).differentiable (by simp)

private lemma topSum_one_fin2 (b : Fin 2 → ℕ) : topSum 1 b = max (b 0) (b 1) := by
  rw [topSum_one_eq_sup]
  apply le_antisymm
  · exact Finset.sup_le fun i _ ↦ by fin_cases i <;> simp
  · exact max_le (Finset.le_sup (f := b) (Finset.mem_univ (0 : Fin 2)))
      (Finset.le_sup (f := b) (Finset.mem_univ (1 : Fin 2)))

/-- **Counterexample to the literal `\label{eq:fqL'-exp}` misprint**
(`list-dec-qary-and-list-rec.tex:803`): at `q = 2, L = 2, ℓ = 1`, `j = 0`, `P = ![1, 0]`, the
true derivative equals `4`, whereas summing over `countTupleSet 2 2` with `multinomCoeff 2 a`
gives `6`. -/
theorem coordDeriv_fPoly_literal_counterexample :
    MultiIndex.coordDeriv ℝ 0 (fPoly 2 2 1) ![1, 0] = 4 ∧
      (2 : ℝ) * ∑ a ∈ countTupleSet 2 2,
        (multinomCoeff 2 a : ℝ) * (topSum 1 (a + (Pi.single 0 1 : Fin 2 → ℕ)) : ℝ) *
          ∏ i : Fin 2, (![1, 0] : Fin 2 → ℝ) i ^ a i = 6 := by
  constructor
  · rw [coordDeriv_fPoly (by omega)]
    have hset : countTupleSet 2 1 = {![1, 0], ![0, 1]} := by
      ext a; rw [mem_countTupleSet, Fin.sum_univ_two]
      simp only [Finset.mem_insert, Finset.mem_singleton, funext_iff, Fin.forall_fin_two,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      omega
    rw [hset, Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [topSum_one_fin2, Pi.add_apply, Pi.single_apply, Fin.isValue,
      multinomCoeff_def, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  · have hset : countTupleSet 2 2 = {![2, 0], ![1, 1], ![0, 2]} := by
      ext a; rw [mem_countTupleSet, Fin.sum_univ_two]
      simp only [Finset.mem_insert, Finset.mem_singleton, funext_iff, Fin.forall_fin_two,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      omega
    rw [hset, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [topSum_one_fin2, Pi.add_apply, Pi.single_apply, Fin.isValue,
      multinomCoeff_def, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num

/-- **Second partial derivative of $f_{q, L, \ell}$**: for `2 ≤ L`,
$\frac{\partial^2}{\partial p_k \partial p_j} f_{q,L,\ell}(P) = L(L-1)
\sum_{\mathbf{a} \in \mathcal{A}_{q,L-2}} \binom{L-2}{\mathbf{a}}
\max_\ell\{\mathbf{a} + \mathbf{e}_j + \mathbf{e}_k\} \prod_{i=1}^q P_i^{a_i}$. -/
theorem coordDeriv_coordDeriv_fPoly {q L ℓ : ℕ} (hL : 2 ≤ L) (j k : Fin q) (P : Fin q → ℝ) :
    MultiIndex.coordDeriv ℝ k (MultiIndex.coordDeriv ℝ j (fPoly q L ℓ)) P =
      (L : ℝ) * ((L : ℝ) - 1) * ∑ a ∈ countTupleSet q (L - 2),
        (multinomCoeff (L - 2) a : ℝ) *
          (topSum ℓ (a + (Pi.single j 1 : Fin q → ℕ) + (Pi.single k 1 : Fin q → ℕ)) : ℝ) *
          ∏ i : Fin q, P i ^ a i := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hL
  have h1 : 1 ≤ m + 2 := by omega
  have hfun : MultiIndex.coordDeriv ℝ j (fPoly q (m + 2) ℓ) = fun Q : Fin q → ℝ ↦
      ((m + 2 : ℕ) : ℝ) * ∑ a ∈ countTupleSet q (m + 1),
        (multinomCoeff (m + 1) a : ℝ) * (topSum ℓ (a + (Pi.single j 1 : Fin q → ℕ)) : ℝ) *
          ∏ i : Fin q, Q i ^ a i := by
    ext Q; exact coordDeriv_fPoly h1 j Q
  rw [hfun]
  let G : (Fin q → ℝ) → ℝ := fun Q ↦ ∑ a ∈ countTupleSet q (m + 1),
    (multinomCoeff (m + 1) a : ℝ) * (topSum ℓ (a + (Pi.single j 1 : Fin q → ℕ)) : ℝ) *
      ∏ i : Fin q, Q i ^ a i
  have hcm := MultiIndex.coordDeriv_const_mul (𝕜 := ℝ) ((m + 2 : ℕ) : ℝ) k G
  change MultiIndex.coordDeriv ℝ k (fun Q ↦ ((m + 2 : ℕ) : ℝ) * G Q) P = _
  rw [congrFun hcm P]
  have hcm2 : MultiIndex.coordDeriv ℝ k G P =
      ((m + 1 : ℕ) : ℝ) * ∑ b ∈ countTupleSet q m,
        (multinomCoeff m b : ℝ) *
          (topSum ℓ (b + (Pi.single k 1 : Fin q → ℕ) + (Pi.single j 1 : Fin q → ℕ)) : ℝ) *
          ∏ i : Fin q, P i ^ b i :=
    coordDeriv_multinomialSum (q := q) (m := m)
      (fun a ↦ (topSum ℓ (a + (Pi.single j 1 : Fin q → ℕ)) : ℝ)) k P
  rw [hcm2]
  have hadd : ∀ b : Fin q → ℕ,
      b + (Pi.single k 1 : Fin q → ℕ) + (Pi.single j 1 : Fin q → ℕ) =
        b + (Pi.single j 1 : Fin q → ℕ) + (Pi.single k 1 : Fin q → ℕ) :=
    fun b ↦ add_right_comm b _ _
  simp_rw [hadd]
  have hcast : ((m + 2 : ℕ) : ℝ) - 1 = ((m + 1 : ℕ) : ℝ) := by push_cast; ring
  have hsub : m + 2 - 2 = m := by omega
  rw [hsub, hcast]
  ring

end PartialDerivs

/-! ### 2. Second Derivative of $g_{q, L, \ell}$ -/

section GPolyDeriv

/-- Coefficient $G_\ell(\mathbf{a})$ appearing in the second derivative of $g_{q, L, \ell}$. -/
noncomputable def gEllCoeff (q ℓ : ℕ) (a : Fin q → ℕ) : ℝ :=
  (1 / ((q - ℓ : ℕ) : ℝ) ^ 2) *
      ∑ i ∈ Finset.univ.filter (fun i : Fin q ↦ (i : ℕ) < q - ℓ),
        ∑ j ∈ Finset.univ.filter (fun j : Fin q ↦ (j : ℕ) < q - ℓ),
          (topSum ℓ (a + (Pi.single i 1 : Fin q → ℕ) + (Pi.single j 1 : Fin q → ℕ)) : ℝ)
    - (2 / (((q - ℓ : ℕ) : ℝ) * ℓ)) *
        ∑ i ∈ Finset.univ.filter (fun i : Fin q ↦ (i : ℕ) < q - ℓ),
          ∑ j ∈ Finset.univ.filter (fun j : Fin q ↦ q - ℓ ≤ (j : ℕ)),
            (topSum ℓ (a + (Pi.single i 1 : Fin q → ℕ) + (Pi.single j 1 : Fin q → ℕ)) : ℝ)
    + (1 / (ℓ : ℝ) ^ 2) *
        ∑ i ∈ Finset.univ.filter (fun i : Fin q ↦ q - ℓ ≤ (i : ℕ)),
          ∑ j ∈ Finset.univ.filter (fun j : Fin q ↦ q - ℓ ≤ (j : ℕ)),
            (topSum ℓ (a + (Pi.single i 1 : Fin q → ℕ) + (Pi.single j 1 : Fin q → ℕ)) : ℝ)

/-- Definitional expansion of `gEllCoeff`. -/
theorem gEllCoeff_def (q ℓ : ℕ) (a : Fin q → ℕ) :
    gEllCoeff q ℓ a =
      (1 / ((q - ℓ : ℕ) : ℝ) ^ 2) *
          ∑ i ∈ Finset.univ.filter (fun i : Fin q ↦ (i : ℕ) < q - ℓ),
            ∑ j ∈ Finset.univ.filter (fun j : Fin q ↦ (j : ℕ) < q - ℓ),
              (topSum ℓ (a + (Pi.single i 1 : Fin q → ℕ) + (Pi.single j 1 : Fin q → ℕ)) : ℝ)
        - (2 / (((q - ℓ : ℕ) : ℝ) * ℓ)) *
            ∑ i ∈ Finset.univ.filter (fun i : Fin q ↦ (i : ℕ) < q - ℓ),
              ∑ j ∈ Finset.univ.filter (fun j : Fin q ↦ q - ℓ ≤ (j : ℕ)),
                (topSum ℓ (a + (Pi.single i 1 : Fin q → ℕ) + (Pi.single j 1 : Fin q → ℕ)) : ℝ)
        + (1 / (ℓ : ℝ) ^ 2) *
            ∑ i ∈ Finset.univ.filter (fun i : Fin q ↦ q - ℓ ≤ (i : ℕ)),
              ∑ j ∈ Finset.univ.filter (fun j : Fin q ↦ q - ℓ ≤ (j : ℕ)),
                (topSum ℓ (a + (Pi.single i 1 : Fin q → ℕ) +
                  (Pi.single j 1 : Fin q → ℕ)) : ℝ) := by rfl

private noncomputable def twoBlockDir (q ℓ : ℕ) : Fin q → ℝ :=
  fun i ↦ if (i : ℕ) < q - ℓ then 1 / ((q - ℓ : ℕ) : ℝ) else -(1 / (ℓ : ℝ))

private lemma hasDerivAt_twoBlockDist (q ℓ : ℕ) (w : ℝ) :
    HasDerivAt (twoBlockDist q ℓ) (twoBlockDir q ℓ) w := by
  have hpi : HasFDerivAt (twoBlockDist q ℓ)
      (ContinuousLinearMap.pi fun i : Fin q ↦
        ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (twoBlockDir q ℓ i)) w := by
    refine hasFDerivAt_pi.mpr fun i ↦ ?_
    have hcomp : HasDerivAt (fun t ↦ twoBlockDist q ℓ t i) (twoBlockDir q ℓ i) w := by
      rw [funext fun t ↦ twoBlockDist_apply q ℓ t i]
      dsimp only [twoBlockDir]
      split_ifs
      · exact ((hasDerivAt_id' w).div_const _).congr_deriv (by ring)
      · exact (((hasDerivAt_const w (1 : ℝ)).fun_sub (hasDerivAt_id' w)).div_const _).congr_deriv
          (by ring)
    exact hcomp.hasFDerivAt
  refine hpi.hasDerivAt.congr_deriv ?_
  ext i
  simp

private lemma deriv_comp_twoBlockDist {q ℓ : ℕ} {F : (Fin q → ℝ) → ℝ}
    (hF : Differentiable ℝ F) (w : ℝ) :
    deriv (fun t ↦ F (twoBlockDist q ℓ t)) w =
      ∑ i : Fin q, twoBlockDir q ℓ i * MultiIndex.coordDeriv ℝ i F (twoBlockDist q ℓ w) := by
  have hcomp : HasDerivAt (fun t ↦ F (twoBlockDist q ℓ t))
      (fderiv ℝ F (twoBlockDist q ℓ w) (twoBlockDir q ℓ)) w :=
    (hF (twoBlockDist q ℓ w)).hasFDerivAt.comp_hasDerivAt w (hasDerivAt_twoBlockDist q ℓ w)
  rw [hcomp.deriv]
  have hvec : twoBlockDir q ℓ = ∑ i : Fin q, twoBlockDir q ℓ i • Pi.single i (1 : ℝ) := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  nth_rw 1 [hvec]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, smul_eq_mul, MultiIndex.coordDeriv_apply]

/-- First derivative of `gPoly q L ℓ` in terms of coordinate partial derivatives of `fPoly q L ℓ`.
-/
theorem deriv_gPoly_eq (q L ℓ : ℕ) (w : ℝ) :
    deriv (gPoly q L ℓ) w =
      ∑ i : Fin q,
        (if (i : ℕ) < q - ℓ then 1 / ((q - ℓ : ℕ) : ℝ) else -(1 / (ℓ : ℝ))) *
          MultiIndex.coordDeriv ℝ i (fPoly q L ℓ) (twoBlockDist q ℓ w) := by
  have hfun : gPoly q L ℓ = fun t ↦ fPoly q L ℓ (twoBlockDist q ℓ t) :=
    funext (gPoly_def q L ℓ)
  rw [hfun, deriv_comp_twoBlockDist (differentiable_fPoly q L ℓ) w]
  rfl

/-- **Second derivative of $g_{q, L, \ell}$ (everywhere-valid polynomial form)**: for `2 ≤ L`
and all `w : ℝ`,
$g_{q,L,\ell}''(w) = L(L-1) \sum_{\mathbf{a} \in \mathcal{A}_{q,L-2}} \binom{L-2}{\mathbf{a}}
(\prod_i P_{q,\ell,w}(i)^{a_i}) G_\ell(\mathbf{a})$. -/
theorem deriv_deriv_gPoly_eq {q L ℓ : ℕ} (hL : 2 ≤ L) (w : ℝ) :
    deriv (deriv (gPoly q L ℓ)) w =
      (L : ℝ) * ((L : ℝ) - 1) * ∑ a ∈ countTupleSet q (L - 2),
        (multinomCoeff (L - 2) a : ℝ) *
          (∏ i : Fin q, twoBlockDist q ℓ w i ^ a i) * gEllCoeff q ℓ a := by
  have h1 : 1 ≤ L := by omega
  have hg' : deriv (gPoly q L ℓ) = fun t ↦
      ∑ i : Fin q, twoBlockDir q ℓ i *
        MultiIndex.coordDeriv ℝ i (fPoly q L ℓ) (twoBlockDist q ℓ t) := by
    ext t
    have hfun : gPoly q L ℓ = fun s ↦ fPoly q L ℓ (twoBlockDist q ℓ s) :=
      funext (gPoly_def q L ℓ)
    rw [hfun, deriv_comp_twoBlockDist (differentiable_fPoly q L ℓ) t]
  rw [hg']
  have hdiff_term : ∀ i ∈ (Finset.univ : Finset (Fin q)), DifferentiableAt ℝ
      (fun t ↦ twoBlockDir q ℓ i * MultiIndex.coordDeriv ℝ i (fPoly q L ℓ) (twoBlockDist q ℓ t))
      w := fun i _ ↦
    (((differentiable_coordDeriv_fPoly h1 i (twoBlockDist q ℓ w)).hasFDerivAt.comp_hasDerivAt
      w (hasDerivAt_twoBlockDist q ℓ w)).differentiableAt).const_mul _
  have hsum_eq : (fun t ↦ ∑ i : Fin q, twoBlockDir q ℓ i *
        MultiIndex.coordDeriv ℝ i (fPoly q L ℓ) (twoBlockDist q ℓ t)) =
      ∑ i : Fin q, (fun t ↦ twoBlockDir q ℓ i *
        MultiIndex.coordDeriv ℝ i (fPoly q L ℓ) (twoBlockDist q ℓ t)) := by
    ext t; simp [Finset.sum_apply]
  rw [hsum_eq, deriv_sum hdiff_term]
  have hterm : ∀ i : Fin q,
      deriv (fun t ↦ twoBlockDir q ℓ i *
        MultiIndex.coordDeriv ℝ i (fPoly q L ℓ) (twoBlockDist q ℓ t)) w =
      twoBlockDir q ℓ i * ∑ j : Fin q, twoBlockDir q ℓ j *
        MultiIndex.coordDeriv ℝ j (MultiIndex.coordDeriv ℝ i (fPoly q L ℓ))
          (twoBlockDist q ℓ w) := fun i ↦ by
    have hd : DifferentiableAt ℝ
        (fun t ↦ MultiIndex.coordDeriv ℝ i (fPoly q L ℓ) (twoBlockDist q ℓ t)) w :=
      ((differentiable_coordDeriv_fPoly h1 i (twoBlockDist q ℓ w)).hasFDerivAt.comp_hasDerivAt
        w (hasDerivAt_twoBlockDist q ℓ w)).differentiableAt
    rw [deriv_const_mul _ hd, deriv_comp_twoBlockDist (differentiable_coordDeriv_fPoly h1 i) w]
  simp_rw [hterm, coordDeriv_coordDeriv_fPoly hL]
  have hsplit_g : ∀ a : Fin q → ℕ,
      (∑ i : Fin q, ∑ j : Fin q, twoBlockDir q ℓ i * twoBlockDir q ℓ j *
        (topSum ℓ (a + (Pi.single i 1 : Fin q → ℕ) + (Pi.single j 1 : Fin q → ℕ)) : ℝ)) =
      gEllCoeff q ℓ a := fun a ↦ by
    have hnot : (Finset.univ.filter fun i : Fin q ↦ ¬ (i : ℕ) < q - ℓ) =
        Finset.univ.filter fun i : Fin q ↦ q - ℓ ≤ (i : ℕ) := by ext i; simp [not_lt]
    let S₁ : Finset (Fin q) := Finset.univ.filter fun i : Fin q ↦ (i : ℕ) < q - ℓ
    let S₂ : Finset (Fin q) := Finset.univ.filter fun i : Fin q ↦ q - ℓ ≤ (i : ℕ)
    have hsplit : ∀ f : Fin q → ℝ,
        ∑ i : Fin q, f i = (∑ i ∈ S₁, f i) + (∑ i ∈ S₂, f i) := fun f ↦ by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin q))
        (fun i : Fin q ↦ (i : ℕ) < q - ℓ), hnot]
    rw [hsplit]
    simp_rw [hsplit]
    have h11 : ∑ i ∈ S₁, ∑ j ∈ S₁, twoBlockDir q ℓ i * twoBlockDir q ℓ j *
          (topSum ℓ (a + (Pi.single i 1 : Fin q → ℕ) + (Pi.single j 1 : Fin q → ℕ)) : ℝ) =
        (1 / ((q - ℓ : ℕ) : ℝ) ^ 2) * ∑ i ∈ S₁, ∑ j ∈ S₁,
          (topSum ℓ (a + (Pi.single i 1 : Fin q → ℕ) + (Pi.single j 1 : Fin q → ℕ)) : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hi' : (i : ℕ) < q - ℓ := (Finset.mem_filter.mp hi).2
      have hj' : (j : ℕ) < q - ℓ := (Finset.mem_filter.mp hj).2
      simp only [twoBlockDir, hi', hj', ↓reduceIte]
      ring
    have h12 : ∑ i ∈ S₁, ∑ j ∈ S₂, twoBlockDir q ℓ i * twoBlockDir q ℓ j *
          (topSum ℓ (a + (Pi.single i 1 : Fin q → ℕ) + (Pi.single j 1 : Fin q → ℕ)) : ℝ) =
        -(1 / (((q - ℓ : ℕ) : ℝ) * ℓ)) * ∑ i ∈ S₁, ∑ j ∈ S₂,
          (topSum ℓ (a + (Pi.single i 1 : Fin q → ℕ) + (Pi.single j 1 : Fin q → ℕ)) : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hi' : (i : ℕ) < q - ℓ := (Finset.mem_filter.mp hi).2
      have hj' : ¬ (j : ℕ) < q - ℓ := not_lt.mpr (Finset.mem_filter.mp hj).2
      simp only [twoBlockDir, hi', hj', ↓reduceIte]
      ring
    have h21 : ∑ i ∈ S₂, ∑ j ∈ S₁, twoBlockDir q ℓ i * twoBlockDir q ℓ j *
          (topSum ℓ (a + (Pi.single i 1 : Fin q → ℕ) + (Pi.single j 1 : Fin q → ℕ)) : ℝ) =
        -(1 / (((q - ℓ : ℕ) : ℝ) * ℓ)) * ∑ i ∈ S₁, ∑ j ∈ S₂,
          (topSum ℓ (a + (Pi.single i 1 : Fin q → ℕ) + (Pi.single j 1 : Fin q → ℕ)) : ℝ) := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi' : ¬ (i : ℕ) < q - ℓ := not_lt.mpr (Finset.mem_filter.mp hi).2
      have hj' : (j : ℕ) < q - ℓ := (Finset.mem_filter.mp hj).2
      simp only [twoBlockDir, hi', hj', ↓reduceIte]
      rw [add_right_comm a (Pi.single i 1 : Fin q → ℕ) (Pi.single j 1 : Fin q → ℕ)]
      ring
    have h22 : ∑ i ∈ S₂, ∑ j ∈ S₂, twoBlockDir q ℓ i * twoBlockDir q ℓ j *
          (topSum ℓ (a + (Pi.single i 1 : Fin q → ℕ) + (Pi.single j 1 : Fin q → ℕ)) : ℝ) =
        (1 / (ℓ : ℝ) ^ 2) * ∑ i ∈ S₂, ∑ j ∈ S₂,
          (topSum ℓ (a + (Pi.single i 1 : Fin q → ℕ) + (Pi.single j 1 : Fin q → ℕ)) : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hi' : ¬ (i : ℕ) < q - ℓ := not_lt.mpr (Finset.mem_filter.mp hi).2
      have hj' : ¬ (j : ℕ) < q - ℓ := not_lt.mpr (Finset.mem_filter.mp hj).2
      simp only [twoBlockDir, hi', hj', ↓reduceIte]
      ring
    simp_rw [Finset.sum_add_distrib]
    rw [h11, h12, h21, h22, gEllCoeff_def]
    ring
  calc ∑ i : Fin q, twoBlockDir q ℓ i * ∑ j : Fin q, twoBlockDir q ℓ j *
          ((L : ℝ) * ((L : ℝ) - 1) * ∑ a ∈ countTupleSet q (L - 2),
            (multinomCoeff (L - 2) a : ℝ) *
              (topSum ℓ (a + (Pi.single i 1 : Fin q → ℕ) + (Pi.single j 1 : Fin q → ℕ)) : ℝ) *
              ∏ r : Fin q, twoBlockDist q ℓ w r ^ a r)
      = ∑ i : Fin q, ∑ j : Fin q, ∑ a ∈ countTupleSet q (L - 2),
          (L : ℝ) * ((L : ℝ) - 1) *
            ((multinomCoeff (L - 2) a : ℝ) * (∏ r : Fin q, twoBlockDist q ℓ w r ^ a r) *
              (twoBlockDir q ℓ i * twoBlockDir q ℓ j *
                (topSum ℓ (a + (Pi.single i 1 : Fin q → ℕ) +
                  (Pi.single j 1 : Fin q → ℕ)) : ℝ))) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring
    _ = ∑ a ∈ countTupleSet q (L - 2), ∑ i : Fin q, ∑ j : Fin q,
          (L : ℝ) * ((L : ℝ) - 1) *
            ((multinomCoeff (L - 2) a : ℝ) * (∏ r : Fin q, twoBlockDist q ℓ w r ^ a r) *
              (twoBlockDir q ℓ i * twoBlockDir q ℓ j *
                (topSum ℓ (a + (Pi.single i 1 : Fin q → ℕ) +
                  (Pi.single j 1 : Fin q → ℕ)) : ℝ))) := by
        have hstep1 : ∀ i : Fin q, ∑ j : Fin q, ∑ a ∈ countTupleSet q (L - 2),
            (L : ℝ) * ((L : ℝ) - 1) *
              ((multinomCoeff (L - 2) a : ℝ) * (∏ r : Fin q, twoBlockDist q ℓ w r ^ a r) *
                (twoBlockDir q ℓ i * twoBlockDir q ℓ j *
                  (topSum ℓ (a + (Pi.single i 1 : Fin q → ℕ) +
                    (Pi.single j 1 : Fin q → ℕ)) : ℝ))) =
            ∑ a ∈ countTupleSet q (L - 2), ∑ j : Fin q,
              (L : ℝ) * ((L : ℝ) - 1) *
                ((multinomCoeff (L - 2) a : ℝ) * (∏ r : Fin q, twoBlockDist q ℓ w r ^ a r) *
                  (twoBlockDir q ℓ i * twoBlockDir q ℓ j *
                    (topSum ℓ (a + (Pi.single i 1 : Fin q → ℕ) +
                      (Pi.single j 1 : Fin q → ℕ)) : ℝ))) :=
          fun _ ↦ Finset.sum_comm
        simp_rw [hstep1]
        exact Finset.sum_comm
    _ = (L : ℝ) * ((L : ℝ) - 1) * ∑ a ∈ countTupleSet q (L - 2),
          (multinomCoeff (L - 2) a : ℝ) * (∏ r : Fin q, twoBlockDist q ℓ w r ^ a r) *
            gEllCoeff q ℓ a := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [← hsplit_g a]
        conv_rhs => rw [← mul_assoc, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- **Ratio form of $g_{q, L, \ell}''(w)$**: for `2 ≤ L`, `1 ≤ ℓ < q`,
and `w ≠ 0`,
$g_{q,L,\ell}''(w) = L(L-1) \left(\frac{w}{q-\ell}\right)^{L-2}
\sum_{\mathbf{a} \in \mathcal{A}_{q,L-2}} \binom{L-2}{\mathbf{a}}
\left(\frac{(q-\ell)(1-w)}{\ell w}\right)^{a_{q-\ell+1} + \cdots + a_q} G_\ell(\mathbf{a})$. -/
theorem deriv_deriv_gPoly_eq_ratio {q L ℓ : ℕ} (hL : 2 ≤ L) (hℓ1 : 1 ≤ ℓ) (hℓq : ℓ < q)
    {w : ℝ} (hw : w ≠ 0) :
    deriv (deriv (gPoly q L ℓ)) w =
      (L : ℝ) * ((L : ℝ) - 1) * (w / ((q - ℓ : ℕ) : ℝ)) ^ (L - 2) *
        ∑ a ∈ countTupleSet q (L - 2),
          (multinomCoeff (L - 2) a : ℝ) *
            ((((q - ℓ : ℕ) : ℝ) * (1 - w) / ((ℓ : ℝ) * w)) ^
              ∑ i ∈ Finset.univ.filter (fun i : Fin q ↦ q - ℓ ≤ (i : ℕ)), a i) *
            gEllCoeff q ℓ a := by
  rw [deriv_deriv_gPoly_eq hL w, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have ha_sum := mem_countTupleSet.mp ha
  let S₁ : Finset (Fin q) := Finset.univ.filter fun i : Fin q ↦ (i : ℕ) < q - ℓ
  let S₂ : Finset (Fin q) := Finset.univ.filter fun i : Fin q ↦ q - ℓ ≤ (i : ℕ)
  have hnot : (Finset.univ.filter fun i : Fin q ↦ ¬ (i : ℕ) < q - ℓ) = S₂ := by
    ext i; simp [S₂, not_lt]
  have hsum_split : (∑ i ∈ S₁, a i) + (∑ i ∈ S₂, a i) = L - 2 := by
    rw [← ha_sum]
    have hs := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin q))
      (fun i : Fin q ↦ (i : ℕ) < q - ℓ) a
    rwa [hnot] at hs
  have hprod_split : ∏ i : Fin q, twoBlockDist q ℓ w i ^ a i =
      (w / ((q - ℓ : ℕ) : ℝ)) ^ (∑ i ∈ S₁, a i) *
        ((1 - w) / (ℓ : ℝ)) ^ (∑ i ∈ S₂, a i) := by
    rw [← Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset (Fin q))
      (fun i : Fin q ↦ (i : ℕ) < q - ℓ), hnot]
    have h1 : ∏ i ∈ S₁, twoBlockDist q ℓ w i ^ a i =
        ∏ i ∈ S₁, (w / ((q - ℓ : ℕ) : ℝ)) ^ a i :=
      Finset.prod_congr rfl fun i hi ↦ by simp [twoBlockDist_apply, (Finset.mem_filter.mp hi).2]
    have h2 : ∏ i ∈ S₂, twoBlockDist q ℓ w i ^ a i =
        ∏ i ∈ S₂, ((1 - w) / (ℓ : ℝ)) ^ a i :=
      Finset.prod_congr rfl fun i hi ↦ by
        simp [twoBlockDist_apply, not_lt.mpr (Finset.mem_filter.mp hi).2]
    rw [h1, h2, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum]
  have hqℓ : ((q - ℓ : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : q - ℓ ≠ 0)
  have hℓ0 : (ℓ : ℝ) ≠ 0 := by exact_mod_cast (by omega : ℓ ≠ 0)
  have hw_factor : (w / ((q - ℓ : ℕ) : ℝ)) ^ (L - 2) *
        ((((q - ℓ : ℕ) : ℝ) * (1 - w) / ((ℓ : ℝ) * w)) ^ (∑ i ∈ S₂, a i)) =
      (w / ((q - ℓ : ℕ) : ℝ)) ^ (∑ i ∈ S₁, a i) *
        ((1 - w) / (ℓ : ℝ)) ^ (∑ i ∈ S₂, a i) := by
    rw [← hsum_split, pow_add]
    have hdiv : ((q - ℓ : ℕ) : ℝ) * (1 - w) / ((ℓ : ℝ) * w) =
        ((1 - w) / (ℓ : ℝ)) / (w / ((q - ℓ : ℕ) : ℝ)) := by field_simp [hqℓ, hℓ0, hw]
    rw [hdiv, mul_assoc, ← mul_pow, mul_div_cancel₀ _ (div_ne_zero hw hqℓ)]
  rw [hprod_split, ← hw_factor]
  ring

end GPolyDeriv

/-! ### 3. Explicit Binary Case (`q = 2`, `ℓ = 1`) -/

section BinaryCase

/-- Explicit polynomial sum in Remark `\label{rk:binary-easy}`:
$\sum_{i=1}^k \frac{\binom{2i-2}{i-1}}{i} (w(1-w))^i$. -/
noncomputable def binaryThresholdSum (k : ℕ) (w : ℝ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 k, (Nat.choose (2 * i - 2) (i - 1) : ℝ) / (i : ℝ) * (w * (1 - w)) ^ i

/-- Definitional expansion of `binaryThresholdSum`. -/
theorem binaryThresholdSum_def (k : ℕ) (w : ℝ) :
    binaryThresholdSum k w =
      ∑ i ∈ Finset.Icc 1 k,
        (Nat.choose (2 * i - 2) (i - 1) : ℝ) / (i : ℝ) * (w * (1 - w)) ^ i := by rfl

private lemma choose_two_mul_succ_mul (m : ℕ) :
    (m + 1) * Nat.choose (2 * (m + 1)) (m + 1) = (4 * m + 2) * Nat.choose (2 * m) m := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (show m + 1 ≤ 2 * (m + 1) by omega)
  have h2 := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m by omega)
  have hsub1 : 2 * (m + 1) - (m + 1) = m + 1 := by omega
  have hsub2 : 2 * m - m = m := by omega
  rw [hsub1] at h1
  rw [hsub2] at h2
  have hpos : 0 < (m + 1).factorial * m.factorial :=
    mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  have hmul : ((m + 1) * Nat.choose (2 * (m + 1)) (m + 1)) * ((m + 1).factorial * m.factorial) =
      ((4 * m + 2) * Nat.choose (2 * m) m) * ((m + 1).factorial * m.factorial) := by
    calc ((m + 1) * Nat.choose (2 * (m + 1)) (m + 1)) * ((m + 1).factorial * m.factorial)
        = Nat.choose (2 * (m + 1)) (m + 1) * (m + 1).factorial * (m + 1).factorial := by
          rw [Nat.factorial_succ m]; ring
      _ = (2 * m + 2).factorial := h1
      _ = (2 * m + 2) * (2 * m + 1) * (2 * m).factorial := by
          rw [Nat.factorial_succ, Nat.factorial_succ]; ring
      _ = (2 * m + 2) * (2 * m + 1) * (Nat.choose (2 * m) m * m.factorial * m.factorial) := by
          rw [h2]
      _ = ((4 * m + 2) * Nat.choose (2 * m) m) * ((m + 1).factorial * m.factorial) := by
          rw [Nat.factorial_succ m]; ring
  exact Nat.eq_of_mul_eq_mul_right hpos hmul

private lemma choose_two_mul_eq_two_mul (m : ℕ) :
    Nat.choose (2 * m + 2) (m + 1) = 2 * Nat.choose (2 * m + 1) m := by
  have hfac := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m + 1 by omega)
  have hsub1 : 2 * m + 1 - m = m + 1 := by omega
  rw [hsub1] at hfac
  have h1 := Nat.choose_mul_factorial_mul_factorial (show m + 1 ≤ 2 * m + 2 by omega)
  have hsub2 : 2 * m + 2 - (m + 1) = m + 1 := by omega
  rw [hsub2] at h1
  have hpos : 0 < (m + 1).factorial * (m + 1).factorial :=
    mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  have heq : Nat.choose (2 * m + 2) (m + 1) * ((m + 1).factorial * (m + 1).factorial) =
      (2 * Nat.choose (2 * m + 1) m) * ((m + 1).factorial * (m + 1).factorial) := by
    calc Nat.choose (2 * m + 2) (m + 1) * ((m + 1).factorial * (m + 1).factorial)
        = (2 * m + 2).factorial := by rw [← h1, mul_assoc]
      _ = 2 * ((m + 1) * (2 * m + 1).factorial) := by rw [Nat.factorial_succ]; ring
      _ = 2 * ((m + 1) * (Nat.choose (2 * m + 1) m * m.factorial * (m + 1).factorial)) := by
          rw [hfac]
      _ = (2 * Nat.choose (2 * m + 1) m) * ((m + 1).factorial * (m + 1).factorial) := by
          rw [Nat.factorial_succ m]; ring
  exact Nat.eq_of_mul_eq_mul_right hpos heq

private lemma gEllCoeff_bin2 (a : Fin 2 → ℕ) :
    gEllCoeff 2 1 a =
      if a 0 = a 1 then 2
      else if a 0 = a 1 + 1 ∨ a 1 = a 0 + 1 then 1
      else 0 := by
  have hS1 : (Finset.univ.filter fun i : Fin 2 ↦ (i : ℕ) < 2 - 1) = {0} := by
    ext i; fin_cases i <;> decide
  have hS2 : (Finset.univ.filter fun i : Fin 2 ↦ 2 - 1 ≤ (i : ℕ)) = {1} := by
    ext i; fin_cases i <;> decide
  rw [gEllCoeff_def, hS1, hS2]
  simp only [Finset.sum_singleton, Nat.cast_one, Nat.reduceSub, mul_one, div_one, one_pow]
  simp_rw [topSum_one_fin2]
  have h00 : max ((a + (Pi.single 0 1 : Fin 2 → ℕ) + (Pi.single 0 1 : Fin 2 → ℕ)) 0)
      ((a + (Pi.single 0 1 : Fin 2 → ℕ) + (Pi.single 0 1 : Fin 2 → ℕ)) 1) =
      max (a 0 + 2) (a 1) := by simp
  have h01 : max ((a + (Pi.single 0 1 : Fin 2 → ℕ) + (Pi.single 1 1 : Fin 2 → ℕ)) 0)
      ((a + (Pi.single 0 1 : Fin 2 → ℕ) + (Pi.single 1 1 : Fin 2 → ℕ)) 1) =
      max (a 0 + 1) (a 1 + 1) := by simp
  have h11 : max ((a + (Pi.single 1 1 : Fin 2 → ℕ) + (Pi.single 1 1 : Fin 2 → ℕ)) 0)
      ((a + (Pi.single 1 1 : Fin 2 → ℕ) + (Pi.single 1 1 : Fin 2 → ℕ)) 1) =
      max (a 0) (a 1 + 2) := by simp
  rw [h00, h01, h11]
  clear h00 h01 h11
  split_ifs with h1 h2
  · have hn : max (a 0 + 2) (a 1) + max (a 0) (a 1 + 2) = 2 * max (a 0 + 1) (a 1 + 1) + 2 := by
      omega
    have hr : ((max (a 0 + 2) (a 1) : ℕ) : ℝ) + ((max (a 0) (a 1 + 2) : ℕ) : ℝ) =
        2 * ((max (a 0 + 1) (a 1 + 1) : ℕ) : ℝ) + 2 := by exact_mod_cast hn
    linarith
  · have hn : max (a 0 + 2) (a 1) + max (a 0) (a 1 + 2) = 2 * max (a 0 + 1) (a 1 + 1) + 1 := by
      omega
    have hr : ((max (a 0 + 2) (a 1) : ℕ) : ℝ) + ((max (a 0) (a 1 + 2) : ℕ) : ℝ) =
        2 * ((max (a 0 + 1) (a 1 + 1) : ℕ) : ℝ) + 1 := by exact_mod_cast hn
    linarith
  · have hn : max (a 0 + 2) (a 1) + max (a 0) (a 1 + 2) = 2 * max (a 0 + 1) (a 1 + 1) := by
      omega
    have hr : ((max (a 0 + 2) (a 1) : ℕ) : ℝ) + ((max (a 0) (a 1 + 2) : ℕ) : ℝ) =
        2 * ((max (a 0 + 1) (a 1 + 1) : ℕ) : ℝ) := by exact_mod_cast hn
    linarith

private lemma multinomCoeff_fin2 {m x y : ℕ} (hxy : x + y = m) :
    multinomCoeff m ![x, y] = Nat.choose m x := by
  have hmem : (![x, y] : Fin 2 → ℕ) ∈ countTupleSet 2 m := by
    rw [mem_countTupleSet, Fin.sum_univ_two]; exact hxy
  have h1 := multinomCoeff_mul_prod_factorial hmem
  have h2 := Nat.choose_mul_factorial_mul_factorial (show x ≤ m by omega)
  have hsub : m - x = y := by omega
  have hprod : ∏ i : Fin 2, (![x, y] i).factorial = x.factorial * y.factorial := by
    rw [Fin.prod_univ_two]; rfl
  rw [hprod] at h1
  rw [hsub] at h2
  have hpos : 0 < x.factorial * y.factorial := mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  have heq : multinomCoeff m ![x, y] * (x.factorial * y.factorial) =
      Nat.choose m x * (x.factorial * y.factorial) := by linarith [h1, h2]
  exact Nat.eq_of_mul_eq_mul_right hpos heq

/-- **Second derivative of $p_*(2, L, w)$**: for `k ≥ 1` and
`L = 2 * k` or `L = 2 * k + 1`, $\frac{\partial^2}{\partial w^2} p_*(2, L, w) =
-k \binom{2k}{k} (w(1-w))^{k-1}$. -/
theorem deriv_deriv_thresholdFun_bin2 {k L : ℕ} (hk : 1 ≤ k) (hL : L = 2 * k ∨ L = 2 * k + 1)
    (w : ℝ) :
    deriv (deriv (thresholdFun 2 1 L)) w =
      -((k : ℝ) * (Nat.choose (2 * k) k : ℝ) * (w * (1 - w)) ^ (k - 1)) := by
  have hL2 : 2 ≤ L := by omega
  have hL0 : (L : ℝ) ≠ 0 := by exact_mod_cast (by omega : L ≠ 0)
  have htf : thresholdFun 2 1 L = fun t ↦ 1 - gPoly 2 L 1 t / (L : ℝ) :=
    funext (thresholdFun_def 2 1 L)
  have hd1 : deriv (thresholdFun 2 1 L) = fun t ↦ -(deriv (gPoly 2 L 1) t / (L : ℝ)) := by
    ext t; rw [htf]
    have hdg : HasDerivAt (gPoly 2 L 1) (deriv (gPoly 2 L 1) t) t :=
      (differentiable_gPoly 2 L 1 t).hasDerivAt
    exact (((hasDerivAt_const t (1 : ℝ)).fun_sub (hdg.div_const (L : ℝ))).congr_deriv
      (by ring)).deriv
  have hd2 : deriv (deriv (thresholdFun 2 1 L)) w =
      -(deriv (deriv (gPoly 2 L 1)) w / (L : ℝ)) := by
    rw [hd1]
    have hd_g : DifferentiableAt ℝ (deriv (gPoly 2 L 1)) w := by
      simpa using ((contDiff_gPoly 2 L 1).iterate_deriv 1).differentiable (by simp) w
    have hdiv : HasDerivAt (fun t ↦ deriv (gPoly 2 L 1) t / (L : ℝ))
        (deriv (deriv (gPoly 2 L 1)) w / (L : ℝ)) w := hd_g.hasDerivAt.div_const (L : ℝ)
    exact hdiv.neg.deriv
  rw [hd2, deriv_deriv_gPoly_eq hL2 w]
  rcases hL with rfl | rfl
  · have hsum : ∑ a ∈ countTupleSet 2 (2 * k - 2),
        (multinomCoeff (2 * k - 2) a : ℝ) * (∏ i : Fin 2, twoBlockDist 2 1 w i ^ a i) *
          gEllCoeff 2 1 a =
        (Nat.choose (2 * k - 2) (k - 1) : ℝ) * (w * (1 - w)) ^ (k - 1) * 2 := by
      have hne0 : ∀ a ∈ countTupleSet 2 (2 * k - 2), a ≠ ![k - 1, k - 1] →
          (multinomCoeff (2 * k - 2) a : ℝ) * (∏ i : Fin 2, twoBlockDist 2 1 w i ^ a i) *
            gEllCoeff 2 1 a = 0 := fun a ha hne ↦ by
        have hasum := mem_countTupleSet.mp ha
        rw [Fin.sum_univ_two] at hasum
        have hdiff : a 0 ≠ a 1 := fun heq ↦ hne (by ext i; fin_cases i <;> simp <;> omega)
        have hdiff1 : ¬ (a 0 = a 1 + 1 ∨ a 1 = a 0 + 1) := by omega
        simp [gEllCoeff_bin2, hdiff, hdiff1]
      have hmem : (![k - 1, k - 1] : Fin 2 → ℕ) ∈ countTupleSet 2 (2 * k - 2) := by
        rw [mem_countTupleSet, Fin.sum_univ_two]; simp; omega
      rw [Finset.sum_eq_single ![k - 1, k - 1] (fun a ha hne ↦ hne0 a ha hne)
        (fun h ↦ False.elim (h hmem))]
      have hm := multinomCoeff_fin2 (m := 2 * k - 2) (x := k - 1) (y := k - 1) (by omega)
      have hprod : ∏ i : Fin 2, twoBlockDist 2 1 w i ^ (![k - 1, k - 1] : Fin 2 → ℕ) i =
          (w * (1 - w)) ^ (k - 1) := by
        rw [Fin.prod_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, twoBlockDist_apply]
        norm_num; rw [← mul_pow]
      have hg : gEllCoeff 2 1 ![k - 1, k - 1] = 2 := by simp [gEllCoeff_bin2]
      rw [hm, hprod, hg]
    rw [hsum]
    have hch : ((2 * k : ℝ) - 1) * (Nat.choose (2 * k - 2) (k - 1) : ℝ) * 2 =
        (k : ℝ) * (Nat.choose (2 * k) k : ℝ) := by
      have hnat := choose_two_mul_succ_mul (k - 1)
      have h1 : k - 1 + 1 = k := by omega
      have h2 : 2 * (k - 1) = 2 * k - 2 := by omega
      have h3 : 4 * (k - 1) + 2 = 2 * (2 * k - 1) := by omega
      rw [h1, h2, h3] at hnat
      have hnatR : ((k : ℝ) * (Nat.choose (2 * k) k : ℝ)) =
          ((2 * (2 * k - 1) : ℕ) : ℝ) * (Nat.choose (2 * k - 2) (k - 1) : ℝ) := by
        exact_mod_cast hnat
      have hcsub : ((2 * k - 1 : ℕ) : ℝ) = (2 * (k : ℝ) - 1) := by
        rw [Nat.cast_sub (by omega : 1 ≤ 2 * k), Nat.cast_one]; push_cast; ring
      rw [hnatR]; push_cast; rw [hcsub]; ring
    calc -(((2 * k : ℕ) : ℝ) * (((2 * k : ℕ) : ℝ) - 1) *
            ((Nat.choose (2 * k - 2) (k - 1) : ℝ) * (w * (1 - w)) ^ (k - 1) * 2) /
          ((2 * k : ℕ) : ℝ))
        = -((((2 * k : ℕ) : ℝ) - 1) * (Nat.choose (2 * k - 2) (k - 1) : ℝ) * 2 *
            (w * (1 - w)) ^ (k - 1)) := by field_simp [hL0]
      _ = -((k : ℝ) * (Nat.choose (2 * k) k : ℝ) * (w * (1 - w)) ^ (k - 1)) := by
          push_cast; rw [hch]
  · have hmem1 : (![k, k - 1] : Fin 2 → ℕ) ∈ countTupleSet 2 (2 * k + 1 - 2) := by
      rw [mem_countTupleSet, Fin.sum_univ_two]; simp; omega
    have hmem2 : (![k - 1, k] : Fin 2 → ℕ) ∈ countTupleSet 2 (2 * k + 1 - 2) := by
      rw [mem_countTupleSet, Fin.sum_univ_two]; simp; omega
    have hne : (![k, k - 1] : Fin 2 → ℕ) ≠ ![k - 1, k] := fun heq ↦ by
      have := congrFun heq 0; simp at this; omega
    have hsum_zero : ∑ a ∈ (countTupleSet 2 (2 * k + 1 - 2)).filter
          (fun a ↦ a ≠ ![k, k - 1] ∧ a ≠ ![k - 1, k]),
        (multinomCoeff (2 * k + 1 - 2) a : ℝ) *
          (∏ i : Fin 2, twoBlockDist 2 1 w i ^ a i) * gEllCoeff 2 1 a = 0 := by
      refine Finset.sum_eq_zero fun a ha ↦ ?_
      obtain ⟨ha_mem, hne1, hne2⟩ := Finset.mem_filter.mp ha
      have hasum := mem_countTupleSet.mp ha_mem
      rw [Fin.sum_univ_two] at hasum
      have hdiff : a 0 ≠ a 1 := by omega
      have hdiff1 : ¬ (a 0 = a 1 + 1 ∨ a 1 = a 0 + 1) := fun hor ↦ by
        rcases hor with h | h
        · exact hne1 (by ext i; fin_cases i <;> simp <;> omega)
        · exact hne2 (by ext i; fin_cases i <;> simp <;> omega)
      simp [gEllCoeff_bin2, hdiff, hdiff1]
    have hsplit : ∑ a ∈ countTupleSet 2 (2 * k + 1 - 2),
          (multinomCoeff (2 * k + 1 - 2) a : ℝ) *
            (∏ i : Fin 2, twoBlockDist 2 1 w i ^ a i) * gEllCoeff 2 1 a =
        (multinomCoeff (2 * k + 1 - 2) ![k, k - 1] : ℝ) *
            (∏ i : Fin 2, twoBlockDist 2 1 w i ^ (![k, k - 1] : Fin 2 → ℕ) i) *
            gEllCoeff 2 1 ![k, k - 1] +
          (multinomCoeff (2 * k + 1 - 2) ![k - 1, k] : ℝ) *
            (∏ i : Fin 2, twoBlockDist 2 1 w i ^ (![k - 1, k] : Fin 2 → ℕ) i) *
            gEllCoeff 2 1 ![k - 1, k] := by
      rw [← Finset.sum_filter_add_sum_filter_not (countTupleSet 2 (2 * k + 1 - 2))
        (fun a ↦ a = ![k, k - 1] ∨ a = ![k - 1, k])]
      have hfilt : (countTupleSet 2 (2 * k + 1 - 2)).filter
            (fun a ↦ a = ![k, k - 1] ∨ a = ![k - 1, k]) = {![k, k - 1], ![k - 1, k]} := by
        ext a; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro ⟨_, h⟩; exact h
        · intro h
          rcases h with rfl | rfl <;> [exact ⟨hmem1, Or.inl rfl⟩; exact ⟨hmem2, Or.inr rfl⟩]
      have hnot : (countTupleSet 2 (2 * k + 1 - 2)).filter
            (fun a ↦ ¬ (a = ![k, k - 1] ∨ a = ![k - 1, k])) =
          (countTupleSet 2 (2 * k + 1 - 2)).filter
            (fun a ↦ a ≠ ![k, k - 1] ∧ a ≠ ![k - 1, k]) := by ext a; simp [not_or]
      rw [hnot, hsum_zero, add_zero, hfilt, Finset.sum_pair hne]
    have hm1 := multinomCoeff_fin2 (m := 2 * k + 1 - 2) (x := k) (y := k - 1) (by omega)
    have hm2 := multinomCoeff_fin2 (m := 2 * k + 1 - 2) (x := k - 1) (y := k) (by omega)
    have hch_eq : Nat.choose (2 * k + 1 - 2) k = Nat.choose (2 * k + 1 - 2) (k - 1) := by
      rw [← Nat.choose_symm (by omega : k ≤ 2 * k + 1 - 2)]
      congr 1; omega
    have hg1 : gEllCoeff 2 1 ![k, k - 1] = 1 := by
      rw [gEllCoeff_bin2]
      split_ifs with h1 h2
      · exfalso; simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h1; omega
      · rfl
      · exfalso; simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h2; omega
    have hg2 : gEllCoeff 2 1 ![k - 1, k] = 1 := by
      rw [gEllCoeff_bin2]
      split_ifs with h1 h2
      · exfalso; simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h1; omega
      · rfl
      · exfalso; simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h2; omega
    have hp1 : ∏ i : Fin 2, twoBlockDist 2 1 w i ^ (![k, k - 1] : Fin 2 → ℕ) i =
        w * (w * (1 - w)) ^ (k - 1) := by
      rw [Fin.prod_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, twoBlockDist_apply]
      norm_num
      conv_lhs => lhs; rw [show k = (k - 1) + 1 by omega, pow_succ']
      rw [mul_assoc, ← mul_pow, mul_comm w _]
    have hp2 : ∏ i : Fin 2, twoBlockDist 2 1 w i ^ (![k - 1, k] : Fin 2 → ℕ) i =
        (1 - w) * (w * (1 - w)) ^ (k - 1) := by
      rw [Fin.prod_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, twoBlockDist_apply]
      norm_num
      conv_lhs => rhs; rw [show k = (k - 1) + 1 by omega, pow_succ]
      calc w ^ (k - 1) * ((1 - w) ^ (k - 1) * (1 - w))
          = (1 - w) * (w ^ (k - 1) * (1 - w) ^ (k - 1)) := by ring
        _ = (1 - w) * (w * (1 - w)) ^ (k - 1) := by rw [← mul_pow]
    rw [hsplit, hm1, hm2, hch_eq, hg1, hg2, hp1, hp2]
    have hch2 : (2 * k : ℝ) * (Nat.choose (2 * k + 1 - 2) (k - 1) : ℝ) =
        (k : ℝ) * (Nat.choose (2 * k) k : ℝ) := by
      have hnat := choose_two_mul_eq_two_mul (k - 1)
      have h1 : 2 * (k - 1) + 2 = 2 * k := by omega
      have h2 : k - 1 + 1 = k := by omega
      have h3 : 2 * (k - 1) + 1 = 2 * k + 1 - 2 := by omega
      rw [h1, h2, h3] at hnat
      have hnatR : (Nat.choose (2 * k) k : ℝ) =
          2 * (Nat.choose (2 * k + 1 - 2) (k - 1) : ℝ) := by exact_mod_cast hnat
      rw [hnatR]; ring
    calc -(((2 * k + 1 : ℕ) : ℝ) * (((2 * k + 1 : ℕ) : ℝ) - 1) *
            ((Nat.choose (2 * k + 1 - 2) (k - 1) : ℝ) * (w * (w * (1 - w)) ^ (k - 1)) * 1 +
              (Nat.choose (2 * k + 1 - 2) (k - 1) : ℝ) *
                ((1 - w) * (w * (1 - w)) ^ (k - 1)) * 1) /
          ((2 * k + 1 : ℕ) : ℝ))
        = -((2 * k : ℝ) * (Nat.choose (2 * k + 1 - 2) (k - 1) : ℝ) *
            (w * (1 - w)) ^ (k - 1)) := by
          have hc1 : ((2 * k + 1 : ℕ) : ℝ) - 1 = 2 * (k : ℝ) := by push_cast; ring
          rw [hc1]
          field_simp [hL0]; ring
      _ = -((k : ℝ) * (Nat.choose (2 * k) k : ℝ) * (w * (1 - w)) ^ (k - 1)) := by rw [hch2]

private lemma contDiff_binaryThresholdSum (k : ℕ) :
    ContDiff ℝ ∞ (binaryThresholdSum k) := by
  rw [funext (binaryThresholdSum_def k)]
  refine ContDiff.sum fun i _ ↦ ContDiff.mul contDiff_const ?_
  exact (contDiff_id.mul (contDiff_const.sub contDiff_id)).pow i

private lemma deriv_deriv_binaryThresholdSum {k : ℕ} (hk : 1 ≤ k) (w : ℝ) :
    deriv (deriv (binaryThresholdSum k)) w =
      -((k : ℝ) * (Nat.choose (2 * k) k : ℝ) * (w * (1 - w)) ^ (k - 1)) := by
  induction k, hk using Nat.le_induction with
  | base =>
    have hfun : binaryThresholdSum 1 = fun t ↦ t * (1 - t) := by
      ext t; simp [binaryThresholdSum_def]
    rw [hfun]
    have hd1 : deriv (fun t : ℝ ↦ t * (1 - t)) = fun t ↦ 1 - 2 * t := by
      ext t
      exact (((hasDerivAt_id' t).fun_mul ((hasDerivAt_const t (1 : ℝ)).fun_sub
        (hasDerivAt_id' t))).congr_deriv (by ring)).deriv
    rw [hd1]
    have hd2 : deriv (fun t : ℝ ↦ 1 - 2 * t) w = -2 := by
      exact (((hasDerivAt_const w (1 : ℝ)).fun_sub
        ((hasDerivAt_const w (2 : ℝ)).fun_mul (hasDerivAt_id' w))).congr_deriv (by ring)).deriv
    rw [hd2]; norm_num
  | succ k hk ih =>
    have hsucc : binaryThresholdSum (k + 1) = fun t ↦
        binaryThresholdSum k t +
          (Nat.choose (2 * k) k : ℝ) / ((k + 1 : ℕ) : ℝ) * (t * (1 - t)) ^ (k + 1) := by
      ext t
      rw [binaryThresholdSum_def, binaryThresholdSum_def,
        show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by
          ext i; simp [Finset.mem_Icc]; omega,
        Finset.sum_insert (by simp [Finset.mem_Icc])]
      have hmul2 : 2 * (k + 1) - 2 = 2 * k := by omega
      have hsub1 : k + 1 - 1 = k := by omega
      rw [hmul2, hsub1]; ring
    let f_term : ℝ → ℝ := fun t ↦
      (Nat.choose (2 * k) k : ℝ) / ((k + 1 : ℕ) : ℝ) * (t * (1 - t)) ^ (k + 1)
    have hf1 : deriv f_term = fun t ↦
        (Nat.choose (2 * k) k : ℝ) * (1 - 2 * t) * (t * (1 - t)) ^ k := by
      ext t
      have hbase : HasDerivAt (fun s : ℝ ↦ s * (1 - s)) (1 - 2 * t) t := by
        exact ((hasDerivAt_id' t).fun_mul ((hasDerivAt_const t (1 : ℝ)).fun_sub
          (hasDerivAt_id' t))).congr_deriv (by ring)
      have hpow := hbase.fun_pow (k + 1)
      have hcm := hpow.const_mul ((Nat.choose (2 * k) k : ℝ) / ((k + 1 : ℕ) : ℝ))
      have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hc : (Nat.choose (2 * k) k : ℝ) / ((k + 1 : ℕ) : ℝ) *
            (((k + 1 : ℕ) : ℝ) * (t * (1 - t)) ^ k * (1 - 2 * t)) =
          (Nat.choose (2 * k) k : ℝ) * (1 - 2 * t) * (t * (1 - t)) ^ k := by
        field_simp [hk1]
      exact (hcm.congr_deriv (by simpa [Nat.cast_succ] using hc)).deriv
    have hf2 : deriv (deriv f_term) w =
        (Nat.choose (2 * k) k : ℝ) * ((k : ℝ) * (w * (1 - w)) ^ (k - 1) -
          (4 * (k : ℝ) + 2) * (w * (1 - w)) ^ k) := by
      rw [hf1]
      have hbase : HasDerivAt (fun s : ℝ ↦ s * (1 - s)) (1 - 2 * w) w :=
        ((hasDerivAt_id' w).fun_mul ((hasDerivAt_const w (1 : ℝ)).fun_sub
          (hasDerivAt_id' w))).congr_deriv (by ring)
      have hlin : HasDerivAt (fun s : ℝ ↦ 1 - 2 * s) (-2) w :=
        ((hasDerivAt_const w (1 : ℝ)).fun_sub
          ((hasDerivAt_const w (2 : ℝ)).fun_mul (hasDerivAt_id' w))).congr_deriv (by ring)
      have hp := ((hasDerivAt_const w (Nat.choose (2 * k) k : ℝ)).fun_mul hlin).fun_mul
        (hbase.fun_pow k)
      have hpowk : (w * (1 - w)) ^ k = w * (1 - w) * (w * (1 - w)) ^ (k - 1) := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
      refine (hp.congr_deriv ?_).deriv
      change (0 * (1 - 2 * w) + (Nat.choose (2 * k) k : ℝ) * (-2)) * (w * (1 - w)) ^ k +
          (Nat.choose (2 * k) k : ℝ) * (1 - 2 * w) *
            ((k : ℝ) * (w * (1 - w)) ^ (k - 1) * (1 - 2 * w)) =
        (Nat.choose (2 * k) k : ℝ) * ((k : ℝ) * (w * (1 - w)) ^ (k - 1) -
          (4 * (k : ℝ) + 2) * (w * (1 - w)) ^ k)
      rw [hpowk]; ring
    have hd_sum : deriv (binaryThresholdSum (k + 1)) = fun t ↦
        deriv (binaryThresholdSum k) t + deriv f_term t := by
      ext t
      rw [hsucc]
      have hdA := ((contDiff_binaryThresholdSum k).differentiable (by simp) t).hasDerivAt
      have hdB : HasDerivAt f_term (deriv f_term t) t := by
        refine (((hasDerivAt_id' t).fun_mul ((hasDerivAt_const t (1 : ℝ)).fun_sub
          (hasDerivAt_id' t))).fun_pow (k + 1)).const_mul _ |>.differentiableAt.hasDerivAt
      exact (hdA.fun_add hdB).deriv
    rw [hd_sum]
    have hdiffA : DifferentiableAt ℝ (deriv (binaryThresholdSum k)) w := by
      simpa using ((contDiff_binaryThresholdSum k).iterate_deriv 1).differentiable (by simp) w
    have hdiffB : DifferentiableAt ℝ (deriv f_term) w := by
      rw [hf1]
      exact (((differentiableAt_const _).fun_mul (differentiableAt_const _ |>.fun_sub
        ((differentiableAt_const _).fun_mul (differentiableAt_id)))).fun_mul
        (((differentiableAt_id).fun_mul ((differentiableAt_const _).fun_sub
          (differentiableAt_id))).fun_pow k))
    rw [deriv_fun_add hdiffA hdiffB, ih, hf2]
    have hch : ((k : ℝ) + 1) * (Nat.choose (2 * (k + 1)) (k + 1) : ℝ) =
        (4 * (k : ℝ) + 2) * (Nat.choose (2 * k) k : ℝ) := by
      exact_mod_cast choose_two_mul_succ_mul k
    rw [show k + 1 - 1 = k by omega]
    push_cast
    calc -((k : ℝ) * (Nat.choose (2 * k) k : ℝ) * (w * (1 - w)) ^ (k - 1)) +
          (Nat.choose (2 * k) k : ℝ) * ((k : ℝ) * (w * (1 - w)) ^ (k - 1) -
            (4 * (k : ℝ) + 2) * (w * (1 - w)) ^ k)
        = -(((4 * (k : ℝ) + 2) * (Nat.choose (2 * k) k : ℝ)) * (w * (1 - w)) ^ k) := by ring
      _ = -((((k : ℝ) + 1) * (Nat.choose (2 * (k + 1)) (k + 1) : ℝ)) * (w * (1 - w)) ^ k) := by
          rw [← hch]
      _ = -(((k : ℝ) + 1) * (Nat.choose (2 * (k + 1)) (k + 1) : ℝ) * (w * (1 - w)) ^ k) := by ring

/-- **Closed-form binary threshold polynomial**: for `k ≥ 1` and
`L = 2 * k` or `L = 2 * k + 1`,
$p_*(2, L, w) = \sum_{i=1}^k \frac{\binom{2i-2}{i-1}}{i} (w(1-w))^i$ for all `w : ℝ`. -/
theorem thresholdFun_bin2_formula {k L : ℕ} (hk : 1 ≤ k) (hL : L = 2 * k ∨ L = 2 * k + 1)
    (w : ℝ) :
    thresholdFun 2 1 L w = binaryThresholdSum k w := by
  let d : ℝ → ℝ := fun t ↦ thresholdFun 2 1 L t - binaryThresholdSum k t
  have hcont_t : ContDiff ℝ ∞ (thresholdFun 2 1 L) := by
    rw [funext (thresholdFun_def 2 1 L)]
    exact contDiff_const.sub ((contDiff_gPoly 2 L 1).div_const _)
  have hcont_d : ContDiff ℝ ∞ d := hcont_t.sub (contDiff_binaryThresholdSum k)
  have hdiff_d : Differentiable ℝ d := hcont_d.differentiable (by simp)
  have hdiff_d' : Differentiable ℝ (deriv d) := by
    simpa using (hcont_d.iterate_deriv 1).differentiable (by simp)
  have hd_eq : ∀ t : ℝ, deriv d t = deriv (thresholdFun 2 1 L) t - deriv (binaryThresholdSum k) t :=
    fun t ↦ deriv_fun_sub (hcont_t.differentiable (by simp) t)
      ((contDiff_binaryThresholdSum k).differentiable (by simp) t)
  have hdiff_t' : Differentiable ℝ (deriv (thresholdFun 2 1 L)) := by
    simpa using (hcont_t.iterate_deriv 1).differentiable (by simp)
  have hdiff_b' : Differentiable ℝ (deriv (binaryThresholdSum k)) := by
    simpa using ((contDiff_binaryThresholdSum k).iterate_deriv 1).differentiable (by simp)
  have hd2_zero : ∀ t : ℝ, deriv (deriv d) t = 0 := fun t ↦ by
    rw [funext hd_eq, deriv_fun_sub (hdiff_t' t) (hdiff_b' t),
      deriv_deriv_thresholdFun_bin2 hk hL t, deriv_deriv_binaryThresholdSum hk t, sub_self]
  let c : ℝ := deriv d 0
  have hd'_const : ∀ t : ℝ, deriv d t = c := fun t ↦ is_const_of_deriv_eq_zero hdiff_d' hd2_zero t 0
  have hd_lin : ∀ t : ℝ, deriv (fun s ↦ d s - c * s) t = 0 := fun t ↦ by
    have h1 := (hdiff_d t).hasDerivAt
    have h2 := (hasDerivAt_const t c).fun_mul (hasDerivAt_id' t)
    exact ((h1.fun_sub h2).congr_deriv (by rw [hd'_const t]; ring)).deriv
  have hd_eq_mul : ∀ t : ℝ, d t = c * t + d 0 := fun t ↦ by
    have hconst := is_const_of_deriv_eq_zero
      (hdiff_d.sub ((differentiable_const c).mul differentiable_id)) hd_lin t 0
    change d t - c * t = d 0 - c * 0 at hconst
    linarith
  have hg1 : gPoly 2 L 1 1 = L := by
    have hswap : twoBlockDist 2 1 1 = twoBlockDist 2 1 0 ∘ Equiv.swap 0 1 := by
      ext i; fin_cases i <;> simp [twoBlockDist_apply]
    rw [gPoly_def, hswap, fPoly_comp_perm, ← gPoly_def, gPoly_zero (by omega) (by omega)]
  have hL0 : (L : ℝ) ≠ 0 := by exact_mod_cast (by omega : L ≠ 0)
  have hb0 : binaryThresholdSum k 0 = 0 := by
    rw [binaryThresholdSum_def]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    simp [zero_pow (by omega : i ≠ 0)]
  have hb1 : binaryThresholdSum k 1 = 0 := by
    rw [binaryThresholdSum_def]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    simp [zero_pow (by omega : i ≠ 0)]
  have hd0 : d 0 = 0 := by
    simp [d, thresholdFun_def, gPoly_zero (by omega : 1 ≤ 1) (by omega : 1 ≤ 2), div_self hL0,
      hb0]
  have hd1 : d 1 = 0 := by
    simp [d, thresholdFun_def, hg1, div_self hL0, hb1]
  have hc0 : c = 0 := by linarith [hd_eq_mul 1, hd0, hd1]
  have hdw : d w = 0 := by rw [hd_eq_mul w, hc0, hd0]; ring
  exact sub_eq_zero.mp hdw

/-- **Closed-form binary `gPoly 2 L 1`**: for `k ≥ 1` and
`L = 2 * k` or `L = 2 * k + 1`, `gPoly 2 L 1 w = L * (1 - binaryThresholdSum k w)`. -/
theorem gPoly_bin2_formula {k L : ℕ} (hk : 1 ≤ k) (hL : L = 2 * k ∨ L = 2 * k + 1) (w : ℝ) :
    gPoly 2 L 1 w = (L : ℝ) * (1 - binaryThresholdSum k w) := by
  have h := thresholdFun_bin2_formula hk hL w
  have hL0 : (L : ℝ) ≠ 0 := by exact_mod_cast (by omega : L ≠ 0)
  rw [thresholdFun_def] at h
  field_simp [hL0] at h ⊢
  linarith

/-- **Concavity of $p_*(2, L, w)$ on $[0, 1]$**: for `2 ≤ L`,
`ConcaveOn ℝ (Set.Icc 0 1) (thresholdFun 2 1 L)`. -/
theorem concaveOn_thresholdFun_bin2 {L : ℕ} (hL : 2 ≤ L) :
    ConcaveOn ℝ (Set.Icc 0 1) (thresholdFun 2 1 L) := by
  have hcont : ContDiff ℝ ∞ (thresholdFun 2 1 L) := by
    rw [funext (thresholdFun_def 2 1 L)]
    exact contDiff_const.sub ((contDiff_gPoly 2 L 1).div_const _)
  have hdiff' : Differentiable ℝ (deriv (thresholdFun 2 1 L)) := by
    simpa using (hcont.iterate_deriv 1).differentiable (by simp)
  refine concaveOn_of_deriv2_nonpos (convex_Icc (0 : ℝ) 1)
    hcont.continuous.continuousOn
    ((hcont.differentiable (by simp)).differentiableOn)
    hdiff'.differentiableOn ?_
  intro w hw
  rw [interior_Icc] at hw
  have hk : 1 ≤ L / 2 := by omega
  have hpar : L = 2 * (L / 2) ∨ L = 2 * (L / 2) + 1 := by omega
  change deriv (deriv (thresholdFun 2 1 L)) w ≤ 0
  rw [deriv_deriv_thresholdFun_bin2 hk hpar w]
  have hprod : 0 ≤ w * (1 - w) := mul_nonneg hw.1.le (sub_nonneg.mpr hw.2.le)
  have hpow : 0 ≤ (w * (1 - w)) ^ (L / 2 - 1) := pow_nonneg hprod _
  exact neg_nonpos.mpr (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hpow)

/-- **Strict monotonicity of $p_*(2, L, w)$ on $[0, 1/2]$**: for `2 ≤ L`,
`StrictMonoOn (thresholdFun 2 1 L) (Set.Icc 0 (1 / 2))`. -/
theorem strictMonoOn_thresholdFun_bin2 {L : ℕ} (hL : 2 ≤ L) :
    StrictMonoOn (thresholdFun 2 1 L) (Set.Icc 0 (1 / 2)) := by
  have hk : 1 ≤ L / 2 := by omega
  have hpar : L = 2 * (L / 2) ∨ L = 2 * (L / 2) + 1 := by omega
  have hfun : thresholdFun 2 1 L = binaryThresholdSum (L / 2) :=
    funext (thresholdFun_bin2_formula hk hpar)
  rw [hfun]
  intro u hu v hv huv
  have hp_lt : u * (1 - u) < v * (1 - v) := by
    have : v * (1 - v) - u * (1 - u) = (v - u) * (1 - (u + v)) := by ring
    nlinarith [hu.1, hu.2, hv.1, hv.2, huv]
  have hu_nn : 0 ≤ u * (1 - u) := mul_nonneg hu.1 (by linarith [hu.2])
  rw [binaryThresholdSum_def, binaryThresholdSum_def]
  refine Finset.sum_lt_sum ?_ ?_
  · intro i _
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu_nn hp_lt.le i) ?_
    positivity
  · refine ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hk⟩, ?_⟩
    simp only [Nat.reduceMul, Nat.reduceSub, Nat.choose_self, Nat.cast_one, div_one, one_mul,
      pow_one]
    exact hp_lt

end BinaryCase

end Papers.arxiv_2210_07754
