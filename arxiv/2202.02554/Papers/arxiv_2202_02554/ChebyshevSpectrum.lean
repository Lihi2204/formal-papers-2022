module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miloslav Znojil, "Confluences of
   exceptional points and a systematic classification of quantum catastrophes", arXiv:2202.02554
   (v1), https://arxiv.org/abs/2202.02554, DOI: https://doi.org/10.1038/s41598-022-07345-7.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.JordanNormalForm.Decomposition
public import Papers.arxiv_2202_02554.TwoParamConfluence

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Exact Chebyshev Characteristic Polynomial and Jordan Confluence for $H^{(2K)}(\varrho, w)$

Formalization of the exact spectral determinants, Jordan normal form at the confluence boundaries,
and real-vs-complex spectral dichotomies of `centralToyHam J w` and `twoParamHam K ρ w` from
Sections 4.1, 4.2, 5.1, and 5.2 of Miloslav Znojil, *Confluences of exceptional points and a
systematic classification of quantum catastrophes* (`arXiv:2202.02554v1`):

1. **Exact characteristic polynomials (`Sections 4.2, 5.1`)**:
   $\chi_{H^{(2J+2)}(w)}(F) = U_{J+1}(F/2)^2 + (w^2 - 1) U_J(F/2)^2$ for all $J \in \mathbb{N}$
   (`centralToyHam_charpoly_eval`), and the full two-parameter identity
   $\chi_{H^{(2K)}(\varrho, w)}(F) = U_K(F/2)^2 + (w^2 - 1 + \varrho^2) U_{K-1}(F/2)^2 +
   \varrho^2 (w^2 - 1) U_{K-2}(F/2)^2 + 2\varrho w$ for $K \ge 1$ (`twoParamHam_charpoly_eval`),
   specializing along $w = 1$ to
   $\chi_{H^{(2K)}(\varrho, 1)}(F) = U_K(F/2)^2 + \varrho^2 U_{K-1}(F/2)^2 + 2\varrho$
   (`twoParamHam_one_charpoly_eval`).
2. **Proofs of `Proposition 1` (, `Eq. \ref{mafo}`) and `Proposition 2`**: at $(\varrho, w) =
(0, \pm 1)$, $H^{(2K)}(0, \pm 1)$ is similar to the
   direct sum of $K$ two-dimensional upper Jordan blocks $\bigoplus_{j=1}^K J^{(2)}(\eta_j)$ with
   confluent eigenvalues $\eta_j = -2\cos\bigl(\frac{j\pi}{K+1}\bigr)$; moreover, along the
   $w = 1$ slice (`Proposition 2`), $H^{(2K)}(\varrho, 1)$ has $2K$ strictly increasing real
   eigenvalues for $\varrho \in (-1/2, 0)$ (`twoParamHam_one_distinct_real_roots_of_mem_Ioo`) and
   no real eigenvalues for $\varrho > 0$ (`twoParamHam_one_no_real_root_of_pos`), establishing the
   instantaneous $\mathrm{EP2}$ confluence $\varrho^{(EP2)}_j(1) = 0$.
3. **Unitary real-spectrum regime vs. symmetry-broken regime at $\varrho = 0$ (`Section 5.2`)**:
   for every $w \in (-1, 1)$, $H^{(2J+2)}(w)$ has $2J + 2$ pairwise distinct real eigenvalues
   (`centralToyHam_distinct_real_roots_of_abs_lt_one`), whereas for $|w| > 1$ it has no real
   eigenvalues (`centralToyHam_no_real_root_of_one_lt_abs`).

## Main declarations

* `centralToyHam_charpoly_eval`, `twoParamHam_charpoly_eval`, `twoParamHam_one_charpoly_eval`:
  exact Chebyshev characteristic polynomials of $H^{(2J+2)}(w)$, $H^{(2K)}(\varrho, w)$, and
  $H^{(2K)}(\varrho, 1)$.
* `epConfluenceEnergy`, `epConfluenceEnergy_strictMono`, `chebyshevU_eval_cos_root`.
* `isSimilar_twoParamHam_zero_one_jordan`, `isSimilar_twoParamHam_zero_neg_one_jordan`:
  Jordan normal form $\bigoplus_{j=1}^K J^{(2)}(\eta_j)$ at $w = \pm 1$ (`Propositions 1` and `2`).
* `twoParamHam_one_distinct_real_roots_of_mem_Ioo`, `twoParamHam_one_no_real_root_of_pos`:
  real-vs-complex spectral transition across $\varrho^{(EP2)}_j(1) = 0$ along $w = 1$
  (`Proposition 2`).
* `centralToyHam_distinct_real_roots_of_abs_lt_one`, `centralToyHam_no_real_root_of_one_lt_abs`.

## Source correspondence

* `parlme.tex` (`arXiv:2202.02554v1`):
  * Proposition  & Eq.  (Sections 4.1, 5.1): `epConfluenceEnergy`,
    `epConfluenceEnergy_strictMono`, `isSimilar_twoParamHam_zero_one_jordan`,
    `isSimilar_twoParamHam_zero_neg_one_jordan`.
  * Proposition  (Section 4.2, $w = 1$ slice and $\varrho \to 0$ limit):
    `twoParamHam_charpoly_eval`, `twoParamHam_one_charpoly_eval`,
    `twoParamHam_one_distinct_real_roots_of_mem_Ioo`, `twoParamHam_one_no_real_root_of_pos`,
    `isSimilar_twoParamHam_zero_one_jordan`.
  * Eqs. ,  and Section 5.2: `chebyshevU_eval_cos_root`,
    `centralToyHam_charpoly_eval`, `centralToyHam_distinct_real_roots_of_abs_lt_one`,
    `centralToyHam_no_real_root_of_one_lt_abs`.

## Formalization Notes

None.
-/

@[expose] public section

open Polynomial
open scoped Matrix

namespace Papers.arxiv_2202_02554

private lemma chebyshevU_nat_rec' (k : ℕ) (x : ℂ) :
    (Polynomial.Chebyshev.U ℂ (k + 2)).eval x =
      2 * x * (Polynomial.Chebyshev.U ℂ (k + 1)).eval x -
        (Polynomial.Chebyshev.U ℂ k).eval x := by
  have h := congrArg (fun p : ℂ[X] ↦ p.eval x) (Polynomial.Chebyshev.U_add_two ℂ k)
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat,
    Polynomial.eval_X] at h
  exact h

private def tridiagUnitOff' {N : ℕ} (d : Fin N → ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j ↦
    if i = j then d i
    else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then 1
    else 0

private lemma scalar_sub_tridiagHam' {N : ℕ} (F : ℂ) (v : Fin N → ℂ) :
    Matrix.scalar (Fin N) F - tridiagHam v = tridiagUnitOff' fun i ↦ F - v i := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp [Matrix.scalar_apply, tridiagUnitOff']
  · simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply_ne _ hij, zero_sub,
      tridiagHam_apply, hij, ↓reduceIte, tridiagUnitOff', Matrix.of_apply]
    split_ifs <;> simp

private lemma det_tridiagUnitOff'_succ_succ {n : ℕ} (d : Fin (n + 2) → ℂ) :
    (tridiagUnitOff' d).det =
      d 0 * (tridiagUnitOff' (d ∘ Fin.succ)).det -
        (tridiagUnitOff' (d ∘ Fin.succ ∘ Fin.succ)).det := by
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ, Fin.sum_univ_succ]
  have htail :
      (∑ i : Fin n,
        (-1 : ℂ) ^ (i.succ.succ : ℕ) * tridiagUnitOff' d i.succ.succ 0 *
          ((tridiagUnitOff' d).submatrix i.succ.succ.succAbove Fin.succ).det) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have h0 : tridiagUnitOff' d i.succ.succ 0 = 0 := by
      simp [tridiagUnitOff', Fin.ext_iff]
    rw [h0, mul_zero, zero_mul]
  have hsub0 :
      (tridiagUnitOff' d).submatrix (Fin.succAbove 0) Fin.succ =
        tridiagUnitOff' (d ∘ Fin.succ) := by
    ext a b
    rw [Matrix.submatrix_apply, Fin.succAbove_zero]
    by_cases hab : a = b
    · subst hab; simp [tridiagUnitOff']
    · have hab' : Fin.succ a ≠ Fin.succ b := (Fin.succ_injective _).ne hab
      simp [tridiagUnitOff', hab, hab']
  have hd0 : tridiagUnitOff' d 0 0 = d 0 := by simp [tridiagUnitOff']
  have hd10 : tridiagUnitOff' d (Fin.succ 0) 0 = 1 := by simp [tridiagUnitOff', Fin.ext_iff]
  have hminor1 :
      ((tridiagUnitOff' d).submatrix (Fin.succ 0).succAbove Fin.succ).det =
        (tridiagUnitOff' (d ∘ Fin.succ ∘ Fin.succ)).det := by
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
    have hrowtail :
        (∑ j : Fin n,
          (-1 : ℂ) ^ (j.succ : ℕ) *
            ((tridiagUnitOff' d).submatrix (Fin.succ 0).succAbove Fin.succ) 0 j.succ *
            (((tridiagUnitOff' d).submatrix (Fin.succ 0).succAbove Fin.succ).submatrix
              Fin.succ j.succ.succAbove).det) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have h0 : ((tridiagUnitOff' d).submatrix (Fin.succ 0).succAbove Fin.succ) 0 j.succ = 0 := by
        simp [tridiagUnitOff', Fin.succAbove, Fin.ext_iff]
      rw [h0, mul_zero, zero_mul]
    have h00 : ((tridiagUnitOff' d).submatrix (Fin.succ 0).succAbove Fin.succ) 0 0 = 1 := by
      simp [tridiagUnitOff', Fin.succAbove, Fin.ext_iff]
    have hsub1 :
        (((tridiagUnitOff' d).submatrix (Fin.succ 0).succAbove Fin.succ).submatrix
          Fin.succ (Fin.succAbove 0)) = tridiagUnitOff' (d ∘ Fin.succ ∘ Fin.succ) := by
      ext a b
      rw [Matrix.submatrix_apply, Matrix.submatrix_apply, Fin.succAbove_zero]
      by_cases hab : a = b
      · subst hab; simp [tridiagUnitOff']
      · have hab' : a.succ.succ ≠ b.succ.succ := by simp [Fin.ext_iff, Fin.ext_iff.ne.mp hab]
        simp [tridiagUnitOff', hab, hab']
    rw [hrowtail, add_zero, h00, hsub1]
    simp
  rw [htail, add_zero, hd0, hd10, hsub0, hminor1]
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ]
  ring

private lemma det_tridiagUnitOff'_const (n : ℕ) (F : ℂ) :
    (tridiagUnitOff' (fun _ : Fin n ↦ F)).det = (Polynomial.Chebyshev.U ℂ n).eval (F / 2) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [Matrix.det_fin_zero]
  | one =>
    rw [Matrix.det_fin_one]
    simp [tridiagUnitOff']
    ring
  | more n ih0 ih1 =>
    rw [det_tridiagUnitOff'_succ_succ]
    change F * (tridiagUnitOff' (fun _ : Fin (n + 1) ↦ F)).det -
      (tridiagUnitOff' (fun _ : Fin n ↦ F)).det = _
    rw [ih1, ih0]
    have hrec := chebyshevU_nat_rec' n (F / 2)
    push_cast at hrec ⊢
    linear_combination -hrec

private lemma succAbove_val_lt {m : ℕ} (k : Fin (m + 1)) (x : Fin m) (hx : x.1 < k.1) :
    (k.succAbove x).1 = x.1 := by
  have hx' : x.castSucc < k := hx
  rw [Fin.succAbove_of_castSucc_lt _ _ hx']
  rfl

private lemma succAbove_val_ge {m : ℕ} (k : Fin (m + 1)) (x : Fin m) (hx : k.1 ≤ x.1) :
    (k.succAbove x).1 = x.1 + 1 := by
  have hx' : k ≤ x.castSucc := hx
  rw [Fin.succAbove_of_le_castSucc _ _ hx']
  rfl

private lemma det_tridiagUnitOff'_update {n : ℕ} (d : Fin n → ℂ) (k : Fin n) (δ : ℂ) :
    (tridiagUnitOff' (Function.update d k (d k + δ))).det =
      (tridiagUnitOff' d).det +
        δ * (tridiagUnitOff' (fun i : Fin k.1 ↦ d ⟨i.1, by omega⟩)).det *
          (tridiagUnitOff' (fun j : Fin (n - 1 - k.1) ↦ d ⟨k.1 + 1 + j.1, by omega⟩)).det := by
  cases n with
  | zero => exact Fin.elim0 k
  | succ m =>
    rw [Matrix.det_succ_column (tridiagUnitOff' (Function.update d k (d k + δ))) k,
      Matrix.det_succ_column (tridiagUnitOff' d) k]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
    have hrest :
        (∑ i ∈ Finset.univ.erase k,
          (-1 : ℂ) ^ (i.1 + k.1) * tridiagUnitOff' (Function.update d k (d k + δ)) i k *
            ((tridiagUnitOff' (Function.update d k (d k + δ))).submatrix
              i.succAbove k.succAbove).det) =
        (∑ i ∈ Finset.univ.erase k,
          (-1 : ℂ) ^ (i.1 + k.1) * tridiagUnitOff' d i k *
            ((tridiagUnitOff' d).submatrix i.succAbove k.succAbove).det) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hik : i ≠ k := (Finset.mem_erase.mp hi).1
      have hent : tridiagUnitOff' (Function.update d k (d k + δ)) i k = tridiagUnitOff' d i k := by
        simp [tridiagUnitOff', hik]
      have hsub :
          (tridiagUnitOff' (Function.update d k (d k + δ))).submatrix i.succAbove k.succAbove =
            (tridiagUnitOff' d).submatrix i.succAbove k.succAbove := by
        ext a b
        simp only [Matrix.submatrix_apply, tridiagUnitOff', Matrix.of_apply]
        by_cases heq : i.succAbove a = k.succAbove b
        · simp [heq, Fin.succAbove_ne k b]
        · simp [heq]
      rw [hent, hsub]
    have hdiag :
        (-1 : ℂ) ^ (k.1 + k.1) * tridiagUnitOff' (Function.update d k (d k + δ)) k k *
          ((tridiagUnitOff' (Function.update d k (d k + δ))).submatrix
            k.succAbove k.succAbove).det =
        (-1 : ℂ) ^ (k.1 + k.1) * tridiagUnitOff' d k k *
          ((tridiagUnitOff' d).submatrix k.succAbove k.succAbove).det +
          δ * ((tridiagUnitOff' d).submatrix k.succAbove k.succAbove).det := by
      have hpow : (-1 : ℂ) ^ (k.1 + k.1) = 1 := by
        rw [← two_mul, pow_mul]; norm_num
      have hsub :
          (tridiagUnitOff' (Function.update d k (d k + δ))).submatrix k.succAbove k.succAbove =
            (tridiagUnitOff' d).submatrix k.succAbove k.succAbove := by
        ext a b
        simp only [Matrix.submatrix_apply, tridiagUnitOff', Matrix.of_apply]
        by_cases heq : k.succAbove a = k.succAbove b
        · simp [heq, Fin.succAbove_ne k b]
        · simp [heq]
      rw [hsub]
      simp only [tridiagUnitOff', Matrix.of_apply, ↓reduceIte, Function.update_self, hpow,
        one_mul]
      ring
    have hminor :
        ((tridiagUnitOff' d).submatrix k.succAbove k.succAbove).det =
          (tridiagUnitOff' (fun i : Fin k.1 ↦ d ⟨i.1, by omega⟩)).det *
            (tridiagUnitOff'
              (fun j : Fin (m + 1 - 1 - k.1) ↦ d ⟨k.1 + 1 + j.1, by omega⟩)).det := by
      have hklt := k.isLt
      have hlen : k.1 + (m + 1 - 1 - k.1) = m := by omega
      let g : Fin k.1 ⊕ Fin (m + 1 - 1 - k.1) ≃ Fin m :=
        finSumFinEquiv.trans (finCongr hlen)
      have hginl (i : Fin k.1) :
          k.succAbove (g (Sum.inl i)) = ⟨i.1, by omega⟩ := by
        apply Fin.ext
        have hgi : (g (Sum.inl i)).1 = i.1 := rfl
        rw [succAbove_val_lt k (g (Sum.inl i)) (by omega), hgi]
      have hginr (j : Fin (m + 1 - 1 - k.1)) :
          k.succAbove (g (Sum.inr j)) = ⟨k.1 + 1 + j.1, by omega⟩ := by
        apply Fin.ext
        have hgj : (g (Sum.inr j)).1 = k.1 + j.1 := rfl
        rw [succAbove_val_ge k (g (Sum.inr j)) (by omega), hgj]
        dsimp only
        omega
      change Matrix.det ((tridiagUnitOff' d).submatrix k.succAbove k.succAbove) = _
      rw [← Matrix.det_reindex_self g.symm ((tridiagUnitOff' d).submatrix k.succAbove k.succAbove)]
      have hblk :
          Matrix.reindex g.symm g.symm ((tridiagUnitOff' d).submatrix k.succAbove k.succAbove) =
            Matrix.fromBlocks
              (tridiagUnitOff' (fun i : Fin k.1 ↦ d ⟨i.1, by omega⟩)) 0
              (Matrix.of fun (j : Fin (m + 1 - 1 - k.1)) (i : Fin k.1) ↦
                tridiagUnitOff' d (k.succAbove (g (Sum.inr j))) (k.succAbove (g (Sum.inl i))))
              (tridiagUnitOff'
                (fun j : Fin (m + 1 - 1 - k.1) ↦ d ⟨k.1 + 1 + j.1, by omega⟩)) := by
        ext a b
        rcases a with i | j <;> rcases b with i' | j'
        · simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply,
            Matrix.fromBlocks_apply₁₁, hginl, tridiagUnitOff', Matrix.of_apply, Fin.ext_iff]
        · simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply,
            Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, hginl, hginr, tridiagUnitOff',
            Matrix.of_apply, Fin.mk.injEq]
          have hne : ¬ (i.1 = k.1 + 1 + j'.1) := by omega
          have hadj : ¬ (i.1 + 1 = k.1 + 1 + j'.1 ∨ k.1 + 1 + j'.1 + 1 = i.1) := by omega
          rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hne h)),
            ite_eq_right_iff.mpr (fun h ↦ False.elim (hadj h))]
        · simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply,
            Matrix.fromBlocks_apply₂₁, Matrix.of_apply]
        · simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply,
            Matrix.fromBlocks_apply₂₂, hginr, tridiagUnitOff', Matrix.of_apply, Fin.ext_iff]
          have hadj : (k.1 + 1 + j.1 + 1 = k.1 + 1 + j'.1 ∨
              k.1 + 1 + j'.1 + 1 = k.1 + 1 + j.1) ↔
              (j.1 + 1 = j'.1 ∨ j'.1 + 1 = j.1) := by omega
          simp only [add_left_cancel_iff, hadj]
      rw [hblk, Matrix.det_fromBlocks_zero₁₂]
    rw [hrest, hdiag, hminor]
    ring

private lemma chebyshevU_double_pair (n : ℕ) (x : ℂ) :
    (Polynomial.Chebyshev.U ℂ (2 * n)).eval x =
      (Polynomial.Chebyshev.U ℂ n).eval x ^ 2 -
        (Polynomial.Chebyshev.U ℂ ((n : ℤ) - 1)).eval x ^ 2 ∧
    (Polynomial.Chebyshev.U ℂ (2 * n + 1)).eval x =
      (Polynomial.Chebyshev.U ℂ n).eval x *
        ((Polynomial.Chebyshev.U ℂ (n + 1)).eval x -
          (Polynomial.Chebyshev.U ℂ ((n : ℤ) - 1)).eval x) := by
  induction n with
  | zero =>
    simp [Polynomial.Chebyshev.U_one]
  | succ n ih =>
    rcases ih with ⟨ih0, ih1⟩
    have hrn : (Polynomial.Chebyshev.U ℂ (n + 1)).eval x +
        (Polynomial.Chebyshev.U ℂ ((n : ℤ) - 1)).eval x =
        2 * x * (Polynomial.Chebyshev.U ℂ n).eval x := by
      have h := congrArg (fun p : ℂ[X] ↦ p.eval x) (Polynomial.Chebyshev.U_add_one ℂ n)
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat,
        Polynomial.eval_X] at h
      linear_combination h
    have hrn1 : (Polynomial.Chebyshev.U ℂ (n + 2)).eval x +
        (Polynomial.Chebyshev.U ℂ n).eval x =
        2 * x * (Polynomial.Chebyshev.U ℂ (n + 1)).eval x := by
      have h := congrArg (fun p : ℂ[X] ↦ p.eval x) (Polynomial.Chebyshev.U_add_two ℂ n)
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat,
        Polynomial.eval_X] at h
      linear_combination h
    have h2n2 : (Polynomial.Chebyshev.U ℂ (2 * (n + 1))).eval x =
        (Polynomial.Chebyshev.U ℂ (n + 1)).eval x ^ 2 -
          (Polynomial.Chebyshev.U ℂ n).eval x ^ 2 := by
      have hrec := chebyshevU_nat_rec' (2 * n) x
      rw [show (↑(2 * n) + 2 : ℤ) = 2 * (↑n + 1) by omega,
        show (↑(2 * n) + 1 : ℤ) = 2 * ↑n + 1 by omega,
        show (↑(2 * n) : ℤ) = 2 * ↑n by omega] at hrec
      rw [hrec, ih1, ih0]
      linear_combination ((Polynomial.Chebyshev.U ℂ ((n : ℤ) - 1)).eval x -
        (Polynomial.Chebyshev.U ℂ (n + 1)).eval x) * hrn
    have h2n3 : (Polynomial.Chebyshev.U ℂ (2 * (n + 1) + 1)).eval x =
        (Polynomial.Chebyshev.U ℂ (n + 1)).eval x *
          ((Polynomial.Chebyshev.U ℂ (n + 2)).eval x -
            (Polynomial.Chebyshev.U ℂ n).eval x) := by
      have hrec := chebyshevU_nat_rec' (2 * n + 1) x
      rw [show (↑(2 * n + 1) + 2 : ℤ) = 2 * (↑n + 1) + 1 by omega,
        show (↑(2 * n + 1) + 1 : ℤ) = 2 * (↑n + 1) by omega,
        show (↑(2 * n + 1) : ℤ) = 2 * ↑n + 1 by omega] at hrec
      rw [hrec, h2n2, ih1]
      linear_combination (Polynomial.Chebyshev.U ℂ n).eval x * hrn -
        (Polynomial.Chebyshev.U ℂ (n + 1)).eval x * hrn1
    refine ⟨?_, ?_⟩
    · rw [show (↑(n + 1) : ℤ) = ↑n + 1 by omega, show (↑n + 1 - 1 : ℤ) = ↑n by omega]
      exact h2n2
    · rw [show (↑(n + 1) : ℤ) = ↑n + 1 by omega, show (↑n + 1 + 1 : ℤ) = ↑n + 2 by omega,
        show (↑n + 1 - 1 : ℤ) = ↑n by omega]
      exact h2n3

private lemma chebyshevU_double_sub_one (J : ℕ) (x : ℂ) :
    (Polynomial.Chebyshev.U ℂ (2 * J + 2)).eval x =
      (Polynomial.Chebyshev.U ℂ (J + 1)).eval x ^ 2 -
        (Polynomial.Chebyshev.U ℂ J).eval x ^ 2 := by
  have h := (chebyshevU_double_pair (J + 1) x).1
  rw [show (↑(J + 1) : ℤ) = ↑J + 1 by omega] at h
  rw [show (2 * (↑J + 1) : ℤ) = 2 * ↑J + 2 by omega,
    show (↑J + 1 - 1 : ℤ) = ↑J by omega] at h
  exact h

private lemma det_tridiagUnitOff'_two_adj {n : ℕ} (a b : ℕ) (hn : n = a + b + 2)
    (d : Fin n → ℂ) (F δ₁ δ₂ : ℂ)
    (hd : ∀ i : Fin n, d i = if i.1 = a then F + δ₁ else if i.1 = a + 1 then F + δ₂ else F) :
    (tridiagUnitOff' d).det =
      (Polynomial.Chebyshev.U ℂ ((a : ℤ) + (b : ℤ) + 2)).eval (F / 2) +
        δ₁ * (Polynomial.Chebyshev.U ℂ a).eval (F / 2) *
          (Polynomial.Chebyshev.U ℂ ((b : ℤ) + 1)).eval (F / 2) +
        δ₂ * ((Polynomial.Chebyshev.U ℂ ((a : ℤ) + 1)).eval (F / 2) +
          δ₁ * (Polynomial.Chebyshev.U ℂ a).eval (F / 2)) *
          (Polynomial.Chebyshev.U ℂ b).eval (F / 2) := by
  subst hn
  let c0 : Fin (a + b + 2) → ℂ := fun _ ↦ F
  let c1 : Fin (a + b + 2) → ℂ := Function.update c0 ⟨a, by omega⟩ (F + δ₁)
  let c2 : Fin (a + b + 2) → ℂ := Function.update c1 ⟨a + 1, by omega⟩ (F + δ₂)
  have hdc : d = c2 := by
    ext i; rw [hd i]
    simp only [c2, c1, c0, Function.update_apply, Fin.ext_iff]
    split_ifs <;> first | omega | rfl
  rw [hdc]
  have hstep1 : (tridiagUnitOff' c1).det =
      (Polynomial.Chebyshev.U ℂ ((a : ℤ) + (b : ℤ) + 2)).eval (F / 2) +
        δ₁ * (Polynomial.Chebyshev.U ℂ a).eval (F / 2) *
          (Polynomial.Chebyshev.U ℂ ((b : ℤ) + 1)).eval (F / 2) := by
    have hu := det_tridiagUnitOff'_update c0 ⟨a, by omega⟩ δ₁
    have hlen : a + b + 2 - 1 - a = b + 1 := by omega
    have hc1_eq : Function.update c0 ⟨a, by omega⟩ (c0 ⟨a, by omega⟩ + δ₁) = c1 := rfl
    rw [hc1_eq, det_tridiagUnitOff'_const, det_tridiagUnitOff'_const,
      show (fun j : Fin (a + b + 2 - 1 - a) ↦ c0 ⟨a + 1 + j.1, by omega⟩) =
        fun _ : Fin (a + b + 2 - 1 - a) ↦ F from rfl,
      det_tridiagUnitOff'_const, hlen,
      show ((a + b + 2 : ℕ) : ℤ) = (a : ℤ) + (b : ℤ) + 2 by omega,
      show ((b + 1 : ℕ) : ℤ) = (b : ℤ) + 1 by omega] at hu
    exact hu
  have hstep2 : (tridiagUnitOff' c2).det =
      (tridiagUnitOff' c1).det +
        δ₂ * ((Polynomial.Chebyshev.U ℂ ((a : ℤ) + 1)).eval (F / 2) +
          δ₁ * (Polynomial.Chebyshev.U ℂ a).eval (F / 2)) *
          (Polynomial.Chebyshev.U ℂ b).eval (F / 2) := by
    have hu := det_tridiagUnitOff'_update c1 ⟨a + 1, by omega⟩ δ₂
    have hlen : a + b + 2 - 1 - (a + 1) = b := by omega
    have hright :
        (tridiagUnitOff' (fun j : Fin (a + b + 2 - 1 - (a + 1)) ↦
          c1 ⟨a + 1 + 1 + j.1, by omega⟩)).det =
        (Polynomial.Chebyshev.U ℂ b).eval (F / 2) := by
      have hfun : (fun j : Fin (a + b + 2 - 1 - (a + 1)) ↦
          c1 ⟨a + 1 + 1 + j.1, by omega⟩) = fun _ ↦ F := by
        ext j; simp [c1, c0, Function.update_apply, Fin.ext_iff]; omega
      rw [hfun, det_tridiagUnitOff'_const, hlen]
    have hleft :
        (tridiagUnitOff' (fun i : Fin (a + 1) ↦ c1 ⟨i.1, by omega⟩)).det =
          (Polynomial.Chebyshev.U ℂ ((a : ℤ) + 1)).eval (F / 2) +
            δ₁ * (Polynomial.Chebyshev.U ℂ a).eval (F / 2) := by
      have hfun : (fun i : Fin (a + 1) ↦ c1 ⟨i.1, by omega⟩) =
          Function.update (fun _ : Fin (a + 1) ↦ F) ⟨a, by omega⟩ (F + δ₁) := by
        ext i; simp [c1, c0, Function.update_apply, Fin.ext_iff]
      rw [hfun, det_tridiagUnitOff'_update]
      have hlen0 : a + 1 - 1 - a = 0 := by omega
      rw [det_tridiagUnitOff'_const, det_tridiagUnitOff'_const, det_tridiagUnitOff'_const, hlen0,
        show ((a + 1 : ℕ) : ℤ) = (a : ℤ) + 1 by omega]
      simp
    have hc2_eq : Function.update c1 ⟨a + 1, by omega⟩ (c1 ⟨a + 1, by omega⟩ + δ₂) = c2 := by
      ext i
      simp only [c2, c1, c0, Function.update_apply, Fin.ext_iff]
      split_ifs <;> first | omega | ring
    rw [hc2_eq, hleft, hright] at hu
    exact hu
  rw [hstep2, hstep1]

/-- **Exact characteristic polynomial of `centralToyHam J w` for all $J \in \mathbb{N}$ and
$w \in \mathbb{C}$**:
$\chi_{H^{(2J+2)}(w)}(F) = U_{J+1}(F/2)^2 + (w^2 - 1) U_J(F/2)^2$. -/
theorem centralToyHam_charpoly_eval (J : ℕ) (w F : ℂ) :
    (centralToyHam J w).charpoly.eval F =
      (Polynomial.Chebyshev.U ℂ (J + 1)).eval (F / 2) ^ 2 +
        (w ^ 2 - 1) * (Polynomial.Chebyshev.U ℂ J).eval (F / 2) ^ 2 := by
  rw [Matrix.eval_charpoly, centralToyHam_def, twoParamHam_def, scalar_sub_tridiagHam']
  have hdet := det_tridiagUnitOff'_two_adj J J (by omega)
    (fun i : Fin (2 * (J + 1)) ↦ F - twoParamDiag (J + 1) 0 w i)
    F (Complex.I * w) (-Complex.I * w) (fun i ↦ by
      simp only [twoParamDiag_zero_left]
      split_ifs <;> ring)
  change (tridiagUnitOff' (fun i : Fin (2 * (J + 1)) ↦ F - twoParamDiag (J + 1) 0 w i)).det = _
  rw [hdet, show (J : ℤ) + (J : ℤ) + 2 = 2 * (J : ℤ) + 2 by omega,
    chebyshevU_double_sub_one J (F / 2)]
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  linear_combination -(w * (Polynomial.Chebyshev.U ℂ J).eval (F / 2)) ^ 2 * hI2

/-- Exact confluent $\mathrm{EP}(2K)$ eigenvalues $\eta_j = -2\cos\bigl(\frac{(j+1)\pi}{K+1}\bigr)$
($j \in \mathrm{Fin}\,K$) of $H^{(2K)}(0, \pm 1)$ (`Propositions 1` and `2`, `Eq. \ref{mafo}`). -/
noncomputable def epConfluenceEnergy (K : ℕ) (j : Fin K) : ℝ :=
  -2 * Real.cos (((j.1 : ℝ) + 1) * Real.pi / ((K : ℝ) + 1))

/-- Definitional expansion of `epConfluenceEnergy`. -/
theorem epConfluenceEnergy_def (K : ℕ) (j : Fin K) :
    epConfluenceEnergy K j = -2 * Real.cos (((j.1 : ℝ) + 1) * Real.pi / ((K : ℝ) + 1)) :=
  rfl

/-- The confluent $\mathrm{EP}(2K)$ eigenvalues $\eta_0 < \eta_1 < \dots < \eta_{K-1}$ are strictly
increasing. -/
theorem epConfluenceEnergy_strictMono (K : ℕ) : StrictMono (epConfluenceEnergy K) := by
  intro i j hij
  dsimp only [epConfluenceEnergy]
  have hK : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  have hi0 : 0 ≤ ((i.1 : ℝ) + 1) * Real.pi / ((K : ℝ) + 1) := by positivity
  have hjpi : ((j.1 : ℝ) + 1) * Real.pi / ((K : ℝ) + 1) ≤ Real.pi := by
    rw [div_le_iff₀ hK]
    have hj : (j.1 : ℝ) + 1 ≤ (K : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ j.isLt.le
    nlinarith [Real.pi_pos]
  have hlt : ((i.1 : ℝ) + 1) * Real.pi / ((K : ℝ) + 1) <
      ((j.1 : ℝ) + 1) * Real.pi / ((K : ℝ) + 1) := by
    apply div_lt_div_of_pos_right _ hK
    have hij' : (i.1 : ℝ) < (j.1 : ℝ) := Nat.cast_lt.mpr hij
    nlinarith [Real.pi_pos]
  have hcos := Real.cos_lt_cos_of_nonneg_of_le_pi hi0 hjpi hlt
  linarith

/-- Root formula for the Chebyshev polynomial $U_K$ at $\cos\bigl(\frac{(j+1)\pi}{K+1}\bigr)$
(`Eq. \ref{forka}`). -/
theorem chebyshevU_eval_cos_root (K : ℕ) (j : Fin K) :
    (Polynomial.Chebyshev.U ℝ K).eval
      (Real.cos (((j.1 : ℝ) + 1) * Real.pi / ((K : ℝ) + 1))) = 0 := by
  have hK : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  set θ : ℝ := ((j.1 : ℝ) + 1) * Real.pi / ((K : ℝ) + 1)
  have hθ_pos : 0 < θ := by dsimp [θ]; positivity
  have hθ_lt : θ < Real.pi := by
    dsimp [θ]
    rw [div_lt_iff₀ hK]
    have hj : (j.1 : ℝ) + 1 < (K : ℝ) + 1 := by exact_mod_cast Nat.succ_lt_succ j.isLt
    nlinarith [Real.pi_pos]
  have hsin_ne : Real.sin θ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt).ne'
  have hmul := Polynomial.Chebyshev.U_real_cos θ K
  have harg : ((K : ℤ) + 1 : ℝ) * θ = ((j.1 + 1 : ℕ) : ℝ) * Real.pi := by
    dsimp [θ]
    push_cast
    field_simp [hK.ne']
  rw [harg, Real.sin_nat_mul_pi] at hmul
  exact (mul_eq_zero.mp hmul).resolve_right hsin_ne

private lemma chebyshevU_complex_eq_prod (K : ℕ) :
    Polynomial.Chebyshev.U ℂ K =
      Polynomial.C ((2 : ℂ) ^ K) *
        ∏ j : Fin K, (Polynomial.X -
          Polynomial.C (Real.cos (((j.1 : ℝ) + 1) * Real.pi / ((K : ℝ) + 1)) : ℂ)) := by
  let r : Fin K → ℂ := fun j ↦ (Real.cos (((j.1 : ℝ) + 1) * Real.pi / ((K : ℝ) + 1)) : ℂ)
  have hr_inj : Function.Injective r := by
    intro i j hij
    have hcos : Real.cos (((i.1 : ℝ) + 1) * Real.pi / ((K : ℝ) + 1)) =
        Real.cos (((j.1 : ℝ) + 1) * Real.pi / ((K : ℝ) + 1)) := Complex.ofReal_injective hij
    have heq : epConfluenceEnergy K i = epConfluenceEnergy K j := by
      simp [epConfluenceEnergy, hcos]
    exact (epConfluenceEnergy_strictMono K).injective heq
  have hdvd : (∏ j : Fin K, (Polynomial.X - Polynomial.C (r j))) ∣ Polynomial.Chebyshev.U ℂ K := by
    refine Finset.prod_dvd_of_coprime (fun i _ j _ hij ↦ ?_) (fun j _ ↦ ?_)
    · exact isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr (fun h ↦ hij (hr_inj h))).isUnit
    · rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
      have hre := chebyshevU_eval_cos_root K j
      have hc := congrArg (fun x : ℝ ↦ (x : ℂ)) hre
      simpa [r] using hc
  obtain ⟨Q, hQ⟩ := hdvd
  have hU_ne : Polynomial.Chebyshev.U ℂ K ≠ 0 := by
    rw [← Polynomial.degree_ne_bot, Polynomial.Chebyshev.degree_U_natCast]
    exact WithBot.natCast_ne_bot K
  have hQ_ne : Q ≠ 0 := fun h0 ↦ hU_ne (by simp [hQ, h0])
  have hP_monic : (∏ j : Fin K, (Polynomial.X - Polynomial.C (r j))).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun j _ ↦ Polynomial.monic_X_sub_C _
  have hdeg : (Polynomial.Chebyshev.U ℂ K).natDegree =
      (∏ j : Fin K, (Polynomial.X - Polynomial.C (r j))).natDegree + Q.natDegree := by
    rw [hQ, Polynomial.natDegree_mul hP_monic.ne_zero hQ_ne]
  rw [Polynomial.Chebyshev.natDegree_U_natCast,
    Polynomial.natDegree_prod_of_monic _ _ (fun j _ ↦ Polynomial.monic_X_sub_C _)] at hdeg
  simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one] at hdeg
  have hQ_deg0 : Q.natDegree = 0 := by omega
  rw [Polynomial.eq_C_of_natDegree_eq_zero hQ_deg0] at hQ
  have hlc := congrArg Polynomial.leadingCoeff hQ
  rw [Polynomial.Chebyshev.leadingCoeff_U_natCast, Polynomial.leadingCoeff_mul,
    hP_monic.leadingCoeff, one_mul, Polynomial.leadingCoeff_C] at hlc
  rw [hQ, ← hlc, mul_comm]

private lemma rootMultiplicity_finset_prod {ι : Type*} (s : Finset ι)
    (f : ι → ℂ[X]) (hf : ∀ i ∈ s, f i ≠ 0) (a : ℂ) :
    Polynomial.rootMultiplicity a (∏ i ∈ s, f i) =
      ∑ i ∈ s, Polynomial.rootMultiplicity a (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert b s hb ih =>
    have hb0 : f b ≠ 0 := hf b (Finset.mem_insert_self b s)
    have hs0 : ∀ i ∈ s, f i ≠ 0 := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hprod0 : (∏ i ∈ s, f i) ≠ 0 := Finset.prod_ne_zero_iff.mpr hs0
    rw [Finset.prod_insert hb, Finset.sum_insert hb,
      Polynomial.rootMultiplicity_mul (mul_ne_zero hb0 hprod0), ih hs0]

private lemma rootMultiplicity_X_sub_C_pow' (a b : ℂ) (n : ℕ) :
    Polynomial.rootMultiplicity a ((Polynomial.X - Polynomial.C b) ^ n) =
      if a = b then n else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Polynomial.rootMultiplicity_mul (mul_ne_zero
      (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero b)) (Polynomial.X_sub_C_ne_zero b)),
      ih, Polynomial.rootMultiplicity_X_sub_C]
    split_ifs <;> omega

private lemma tridiagHam_finrank_ker_sub_le_one {N : ℕ} (v : Fin N → ℂ) (μ : ℂ) :
    Module.finrank ℂ (LinearMap.ker
      ((tridiagHam v - algebraMap ℂ (Matrix (Fin N) (Fin N) ℂ) μ).mulVecLin)) ≤ 1 := by
  cases N with
  | zero =>
    have hbot : LinearMap.ker
        ((tridiagHam v - algebraMap ℂ (Matrix (Fin 0) (Fin 0) ℂ) μ).mulVecLin) = ⊥ := by
      ext x
      simp only [map_sub, LinearMap.mem_ker, LinearMap.sub_apply, Matrix.mulVecBilin_apply,
        Matrix.mulVec_empty, Matrix.zero_empty, sub_self, Submodule.mem_bot, true_iff]
      exact Subsingleton.elim x ![]
    rw [hbot, finrank_bot]; norm_num
  | succ N =>
    let d : Fin (N + 1) → ℂ := fun i ↦ v i - μ
    let pairSeq : ℕ → ℂ × ℂ :=
      Nat.rec (1, d 0) fun k p ↦
        (p.2, if hk : k + 1 < N + 1 then d ⟨k + 1, hk⟩ * p.2 - p.1 else 0)
    let basisVec : Fin (N + 1) → ℂ := fun i ↦ (pairSeq i.1).1
    have hbasis0 : basisVec 0 = 1 := rfl
    have hbasis1 (hN : 0 < N) : basisVec ⟨1, by omega⟩ = d 0 := rfl
    have hbasis_rec (k : ℕ) (hk : k + 2 ≤ N) :
        basisVec ⟨k + 2, by omega⟩ =
          d ⟨k + 1, by omega⟩ * basisVec ⟨k + 1, by omega⟩ - basisVec ⟨k, by omega⟩ := by
      dsimp [basisVec, pairSeq]
      split_ifs with h
      · rfl
      · exfalso; exact h (by omega)
    have hker_le : LinearMap.ker
        ((tridiagHam v - algebraMap ℂ (Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) μ).mulVecLin) ≤
        ℂ ∙ basisVec := by
      intro x hx
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec, sub_eq_zero] at hx
      have hcoord : ∀ (m : ℕ) (hm : m ≤ N), x ⟨m, by omega⟩ = x 0 * basisVec ⟨m, by omega⟩ := by
        intro m
        induction m using Nat.twoStepInduction with
        | zero => intro _; simp [hbasis0]
        | one =>
          intro hm
          have hrow := congrFun hx 0
          rw [Matrix.mulVec, dotProduct] at hrow
          have hsum :
              (∑ j : Fin (N + 1), tridiagHam v 0 j * x j) =
                v 0 * x 0 - x ⟨1, by omega⟩ := by
            let S : Finset (Fin (N + 1)) := {0, ⟨1, by omega⟩}
            rw [← Finset.sum_subset (s₁ := S) (s₂ := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
            · have hne : (0 : Fin (N + 1)) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
              simp only [S, Finset.sum_pair hne, tridiagHam_apply_diag]
              rw [tridiagHam_apply_superdiag v (by dsimp)]
              ring
            · intro j _ hjS
              simp only [S, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff,
                Fin.val_zero] at hjS
              push Not at hjS
              have hjlt := j.isLt
              rw [tridiagHam_apply_of_two_le_dist v (by dsimp; omega), zero_mul]
          rw [hsum] at hrow
          have hrhs :
              ((algebraMap ℂ (Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) μ) *ᵥ x) 0 = μ * x 0 := by
            simp [Matrix.mulVec, dotProduct, Matrix.algebraMap_eq_diagonal, Matrix.diagonal_apply]
          rw [hrhs] at hrow
          rw [hbasis1 (by omega)]
          dsimp [d]
          linear_combination -hrow
        | more k ih0 ih1 =>
          intro hm
          have hrow := congrFun hx ⟨k + 1, by omega⟩
          rw [Matrix.mulVec, dotProduct] at hrow
          have hsum :
              (∑ j : Fin (N + 1), tridiagHam v ⟨k + 1, by omega⟩ j * x j) =
                v ⟨k + 1, by omega⟩ * x ⟨k + 1, by omega⟩ -
                  x ⟨k, by omega⟩ - x ⟨k + 2, by omega⟩ := by
            let S : Finset (Fin (N + 1)) :=
              {⟨k + 1, by omega⟩, ⟨k, by omega⟩, ⟨k + 2, by omega⟩}
            rw [← Finset.sum_subset (s₁ := S) (s₂ := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
            · have hne1 : (⟨k + 1, by omega⟩ : Fin (N + 1)) ∉
                  ({⟨k, by omega⟩, ⟨k + 2, by omega⟩} : Finset (Fin (N + 1))) := by
                simp [Fin.ext_iff]
              have hne2 : (⟨k, by omega⟩ : Fin (N + 1)) ≠ ⟨k + 2, by omega⟩ := by
                simp [Fin.ext_iff]
              simp only [S, Finset.sum_insert hne1, Finset.sum_pair hne2, tridiagHam_apply_diag,
                tridiagHam_apply_subdiag, tridiagHam_apply_superdiag]
              ring
            · intro j _ hjS
              simp only [S, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hjS
              push Not at hjS
              have hjlt := j.isLt
              rw [tridiagHam_apply_of_two_le_dist v (by dsimp; omega), zero_mul]
          rw [hsum] at hrow
          have hrhs : ((algebraMap ℂ (Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) μ) *ᵥ x)
              ⟨k + 1, by omega⟩ = μ * x ⟨k + 1, by omega⟩ := by
            simp [Matrix.mulVec, dotProduct, Matrix.algebraMap_eq_diagonal, Matrix.diagonal_apply]
          rw [hrhs, ih1 (by omega), ih0 (by omega)] at hrow
          rw [hbasis_rec k hm]
          dsimp [d]
          linear_combination -hrow
      have hxeq : x = x 0 • basisVec := by
        ext i
        simpa [Pi.smul_apply, smul_eq_mul] using hcoord i.1 (Nat.lt_succ_iff.mp i.isLt)
      rw [hxeq]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self basisVec)
    have hb_ne : basisVec ≠ 0 := fun h0 ↦ by have h := congrFun h0 0; simp [hbasis0] at h
    exact (Submodule.finrank_mono hker_le).trans_eq (finrank_span_singleton hb_ne)

private theorem isSimilar_twoParamHam_zero_unit_jordan (K : ℕ) {w : ℂ} (hw : w ^ 2 = 1) :
    Matrix.IsSimilar (twoParamHam K 0 w)
      (Matrix.jordanNormalMatrix (fun _ : Fin K ↦ 2)
        (fun j ↦ (epConfluenceEnergy K j : ℂ)) (by simp [mul_comm])) := by
  cases K with
  | zero =>
    refine ⟨1, ?_⟩
    ext i; exact Fin.elim0 i
  | succ J =>
    set K := J + 1
    set H : Matrix (Fin (2 * K)) (Fin (2 * K)) ℂ := twoParamHam K 0 w
    set η : Fin K → ℂ := fun j ↦ (epConfluenceEnergy K j : ℂ)
    have hη_inj : Function.Injective η := fun i j hij ↦
      (epConfluenceEnergy_strictMono K).injective (Complex.ofReal_injective hij)
    have hcp : H.charpoly = ∏ j : Fin K, (Polynomial.X - Polynomial.C (η j)) ^ 2 := by
      apply Polynomial.funext; intro F
      have hev := centralToyHam_charpoly_eval J w F
      rw [centralToyHam_def, hw, sub_self, zero_mul, add_zero] at hev
      rw [hev, show (↑J + 1 : ℤ) = ↑K by omega, chebyshevU_complex_eq_prod K]
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_pow]
      have h2K : ((2 : ℂ) ^ K) ^ 2 = ∏ _j : Fin K, (2 : ℂ) ^ 2 := by
        simp [← pow_mul, mul_comm]
      rw [mul_pow, ← Finset.prod_pow, h2K, ← Finset.prod_mul_distrib]
      let rev : Fin K ≃ Fin K :=
        { toFun := fun j ↦ ⟨K - 1 - j.1, by omega⟩
          invFun := fun j ↦ ⟨K - 1 - j.1, by omega⟩
          left_inv := fun j ↦ Fin.ext (by dsimp; omega)
          right_inv := fun j ↦ Fin.ext (by dsimp; omega) }
      rw [← Equiv.prod_comp rev (fun j : Fin K ↦ (F - η j) ^ 2)]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hK_ne : ((K : ℝ) + 1) ≠ 0 := by positivity
      have harg : (((rev j).1 : ℝ) + 1) * Real.pi / ((K : ℝ) + 1) =
          Real.pi - (((j.1 : ℝ) + 1) * Real.pi / ((K : ℝ) + 1)) := by
        have hjlt : j.1 ≤ K - 1 := by omega
        have hsub : ((K - 1 - j.1 : ℕ) : ℝ) = (K : ℝ) - 1 - (j.1 : ℝ) := by
          rw [Nat.cast_sub hjlt, Nat.cast_sub (by omega : 1 ≤ K), Nat.cast_one]
        dsimp [rev]
        rw [hsub]
        field_simp [hK_ne]
        ring
      have hcos : Real.cos ((((rev j).1 : ℝ) + 1) * Real.pi / ((K : ℝ) + 1)) =
          -Real.cos (((j.1 : ℝ) + 1) * Real.pi / ((K : ℝ) + 1)) := by
        rw [harg, Real.cos_pi_sub]
      have hη_rev : η (rev j) =
          2 * (Real.cos (((j.1 : ℝ) + 1) * Real.pi / ((K : ℝ) + 1)) : ℂ) := by
        dsimp [η, epConfluenceEnergy]
        rw [hcos]
        push_cast
        ring
      rw [hη_rev]
      ring
    obtain ⟨p, r, μ, hsum, hr_pos, hsim⟩ := Matrix.exists_isSimilar_jordanNormalMatrix H
    set Jmat := Matrix.jordanNormalMatrix r μ hsum
    have hμ_inj : Function.Injective μ := by
      intro i j hij
      have hcard : Finset.card (Finset.univ.filter (fun k : Fin p ↦ μ k = μ j)) ≤ 1 := by
        rw [← Matrix.finrank_ker_jordanNormalMatrix_sub r μ hsum hr_pos (μ j),
          ← pow_one (Jmat - algebraMap ℂ _ (μ j)),
          ← hsim.finrank_ker_sub_pow_eq (μ j) 1, pow_one]
        exact tridiagHam_finrank_ker_sub_le_one _ (μ j)
      have hle := Finset.card_le_card (s := {i, j})
        (t := Finset.univ.filter (fun k ↦ μ k = μ j))
        (fun k hk ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hk
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rcases hk with rfl | rfl <;> simp [hij])
      by_contra hne; rw [Finset.card_pair hne] at hle; omega
    have hJ_cp : Jmat.charpoly = ∏ i : Fin p, (Polynomial.X - Polynomial.C (μ i)) ^ (r i) := by
      rw [Matrix.charpoly_of_isUpperTriangular Jmat
        (Matrix.isUpperTriangular_jordanNormalMatrix r μ hsum)]
      have hprod : (∏ a : Fin (2 * K), (Polynomial.X - Polynomial.C (Jmat a a))) =
          ∏ x : Σ i : Fin p, Fin (r i),
            (Polynomial.X - Polynomial.C (Jmat (Fin.cast hsum (finSigmaFinEquiv x))
              (Fin.cast hsum (finSigmaFinEquiv x)))) :=
        (Fintype.prod_equiv (finSigmaFinEquiv.trans (finCongr hsum)) _ _ (fun _ ↦ rfl)).symm
      rw [hprod, Fintype.prod_sigma]
      exact Finset.prod_congr rfl fun i _ ↦ by simp [Jmat, Matrix.jordanNormalMatrix_apply_same]
    have hcp_eq : ∏ i : Fin p, (Polynomial.X - Polynomial.C (μ i)) ^ (r i) =
        ∏ j : Fin K, (Polynomial.X - Polynomial.C (η j)) ^ 2 := by
      rw [← hJ_cp, ← hsim.charpoly_eq, hcp]
    have hmem_μ (j : Fin K) : ∃ i : Fin p, μ i = η j := by
      have hev := congrArg (fun q : ℂ[X] ↦ q.eval (η j)) hcp_eq
      rw [Polynomial.eval_prod, Polynomial.eval_prod,
        Finset.prod_eq_zero (Finset.mem_univ j) (by simp)] at hev
      rw [Finset.prod_eq_zero_iff] at hev
      obtain ⟨i, _, hi⟩ := hev
      simp only [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C] at hi
      by_contra hne; push Not at hne
      exact pow_ne_zero _ (sub_ne_zero.mpr (Ne.symm (hne i))) hi
    have hmem_η (i : Fin p) : ∃ j : Fin K, η j = μ i := by
      have hev := (congrArg (fun q : ℂ[X] ↦ q.eval (μ i)) hcp_eq).symm
      rw [Polynomial.eval_prod, Polynomial.eval_prod,
        Finset.prod_eq_zero (Finset.mem_univ i) (by simp [(hr_pos i).ne'])] at hev
      rw [Finset.prod_eq_zero_iff] at hev
      obtain ⟨j, _, hj⟩ := hev
      simp only [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C] at hj
      by_contra hne; push Not at hne
      exact pow_ne_zero _ (sub_ne_zero.mpr (Ne.symm (hne j))) hj
    choose φ hφ using hmem_μ
    choose ψ hψ using hmem_η
    let e : Fin K ≃ Fin p := ⟨φ, ψ,
      fun j ↦ hη_inj ((hψ (φ j)).trans (hφ j)),
      fun i ↦ hμ_inj ((hφ (ψ i)).trans (hψ i))⟩
    have hr_eq : ∀ i : Fin p, r i = 2 := by
      intro i
      have hroot_order := congrArg (fun q : ℂ[X] ↦ Polynomial.rootMultiplicity (μ i) q) hcp_eq
      rw [rootMultiplicity_finset_prod Finset.univ _ (fun a _ ↦
            pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _)),
          rootMultiplicity_finset_prod Finset.univ _ (fun a _ ↦
            pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _))]
        at hroot_order
      simp only [rootMultiplicity_X_sub_C_pow'] at hroot_order
      rw [Finset.sum_eq_single i
            (fun a _ ha ↦
              ite_eq_right_iff.mpr (fun (h : μ i = μ a) ↦ False.elim (ha (hμ_inj h.symm))))
            (fun h ↦ False.elim (h (Finset.mem_univ i))),
          Finset.sum_eq_single (ψ i)
            (fun b _ hb ↦ ite_eq_right_iff.mpr
              (fun (h : μ i = η b) ↦ False.elim (hb (hη_inj (h.symm.trans (hψ i).symm)))))
            (fun h ↦ False.elim (h (Finset.mem_univ _)))] at hroot_order
      simpa [hψ i] using hroot_order
    refine hsim.trans (Matrix.isSimilar_jordanNormalMatrix_equiv hsum (by simp [mul_comm]) e.symm
      (fun i ↦ ?_) (fun i ↦ ?_))
    · simpa using (hr_eq i).symm
    · exact hψ i

/-- **Proposition 1 (, `Eq. \ref{mafo}`) and Proposition 2**:
at $\varrho = 0$ and $w = 1$, for every $K \ge 1$, the $2K \times 2K$ Hamiltonian $H^{(2K)}(0, 1)$
is similar to the direct sum of $K$ two-dimensional upper Jordan blocks
$\bigoplus_{j=1}^K J^{(2)}(\eta_j)$ with $\eta_j = -2\cos\bigl(\frac{j\pi}{K+1}\bigr)$. -/
theorem isSimilar_twoParamHam_zero_one_jordan (K : ℕ) :
    Matrix.IsSimilar (twoParamHam K 0 1)
      (Matrix.jordanNormalMatrix (fun _ : Fin K ↦ 2)
        (fun j ↦ (epConfluenceEnergy K j : ℂ)) (by simp [mul_comm])) :=
  isSimilar_twoParamHam_zero_unit_jordan K (by norm_num)

/-- **Companion $\mathrm{EP}(2K)$ confluence at $w = -1$ (`Section 5.1`)**: at $\varrho = 0$ and
$w = -1$, $H^{(2K)}(0, -1)$ has the same Jordan normal form $\bigoplus_{j=1}^K J^{(2)}(\eta_j)$.
-/
theorem isSimilar_twoParamHam_zero_neg_one_jordan (K : ℕ) :
    Matrix.IsSimilar (twoParamHam K 0 (-1))
      (Matrix.jordanNormalMatrix (fun _ : Fin K ↦ 2)
        (fun j ↦ (epConfluenceEnergy K j : ℂ)) (by simp [mul_comm])) :=
  isSimilar_twoParamHam_zero_unit_jordan K (by norm_num)

private lemma chebyshevU_turan {R : Type*} [CommRing R] (n : ℕ) :
    Polynomial.Chebyshev.U R n ^ 2 -
      Polynomial.Chebyshev.U R ((n : ℤ) + 1) * Polynomial.Chebyshev.U R ((n : ℤ) - 1) = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hrec1 := Polynomial.Chebyshev.U_add_two R n
    have hrec0 := Polynomial.Chebyshev.U_add_one R n
    rw [show ((n + 1 : ℕ) : ℤ) + 1 = (n : ℤ) + 2 by omega,
      show ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) by omega,
      show ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 by omega]
    linear_combination ih - Polynomial.Chebyshev.U R n * hrec1 +
      Polynomial.Chebyshev.U R ((n : ℤ) + 1) * hrec0

private lemma chebyshevU_turan_eval {R : Type*} [CommRing R] (n : ℕ) (x : R) :
    (Polynomial.Chebyshev.U R n).eval x ^ 2 -
      (Polynomial.Chebyshev.U R ((n : ℤ) + 1)).eval x *
        (Polynomial.Chebyshev.U R ((n : ℤ) - 1)).eval x = 1 := by
  simpa using congrArg (fun p : R[X] ↦ p.eval x) (chebyshevU_turan (R := R) n)

private lemma chebyshevU_real_eval_neg (n : ℕ) (x : ℝ) :
    (Polynomial.Chebyshev.U ℝ n).eval (-x) =
      (-1 : ℝ) ^ n * (Polynomial.Chebyshev.U ℝ n).eval x := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more k ih0 ih1 =>
    have h1 := congrArg (fun p : ℝ[X] ↦ p.eval (-x)) (Polynomial.Chebyshev.U_add_two ℝ k)
    have h2 := congrArg (fun p : ℝ[X] ↦ p.eval x) (Polynomial.Chebyshev.U_add_two ℝ k)
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat,
      Polynomial.eval_X] at h1 h2
    rw [show (↑k + 2 : ℤ) = ↑(k + 2) by omega, show (↑k + 1 : ℤ) = ↑(k + 1) by omega] at h1 h2
    rw [h1, h2, ih0, ih1, pow_succ, pow_succ]; ring

/-- **Symmetry-broken spectral regime (`Section 5.2`)**: for every $J \in \mathbb{N}$ and every
real coupling $w$ with $|w| > 1$, $H^{(2J+2)}(w)$ has no real eigenvalues. -/
theorem centralToyHam_no_real_root_of_one_lt_abs (J : ℕ) {w : ℝ} (hw : 1 < |w|) (F : ℝ) :
    (centralToyHam J (w : ℂ)).charpoly.eval (F : ℂ) ≠ 0 := by
  rw [centralToyHam_charpoly_eval]
  have hw2 : 0 < w ^ 2 - 1 := by
    have : 1 < |w| ^ 2 := by nlinarith [abs_nonneg w]
    rw [sq_abs] at this
    linarith
  have hre :
      ((Polynomial.Chebyshev.U ℂ (J + 1)).eval ((F : ℂ) / 2) ^ 2 +
        ((w : ℂ) ^ 2 - 1) * (Polynomial.Chebyshev.U ℂ J).eval ((F : ℂ) / 2) ^ 2) =
      (((Polynomial.Chebyshev.U ℝ (J + 1)).eval (F / 2) ^ 2 +
        (w ^ 2 - 1) * (Polynomial.Chebyshev.U ℝ J).eval (F / 2) ^ 2 : ℝ) : ℂ) := by
    have h1 : (Polynomial.Chebyshev.U ℂ (J + 1)).eval ((F : ℂ) / 2) =
        (((Polynomial.Chebyshev.U ℝ (J + 1)).eval (F / 2) : ℝ) : ℂ) := by
      simp
    have h0 : (Polynomial.Chebyshev.U ℂ J).eval ((F : ℂ) / 2) =
        (((Polynomial.Chebyshev.U ℝ J).eval (F / 2) : ℝ) : ℂ) := by
      simp
    rw [h1, h0]
    push_cast
    ring
  rw [hre, ne_eq, Complex.ofReal_eq_zero]
  intro hzero
  have hu1 : (Polynomial.Chebyshev.U ℝ (J + 1)).eval (F / 2) = 0 := by
    nlinarith [sq_nonneg ((Polynomial.Chebyshev.U ℝ (J + 1)).eval (F / 2)),
      sq_nonneg ((Polynomial.Chebyshev.U ℝ J).eval (F / 2))]
  have hu0 : (Polynomial.Chebyshev.U ℝ J).eval (F / 2) = 0 := by
    by_contra hu0
    have hpos : 0 < (w ^ 2 - 1) * (Polynomial.Chebyshev.U ℝ J).eval (F / 2) ^ 2 :=
      mul_pos hw2 (sq_pos_of_ne_zero hu0)
    nlinarith [sq_nonneg ((Polynomial.Chebyshev.U ℝ (J + 1)).eval (F / 2))]
  have ht := chebyshevU_turan_eval (R := ℝ) J (F / 2)
  rw [hu1, hu0] at ht
  norm_num at ht

/-- **Unitary real-spectrum regime (`Section 5.2`)**: for every $J \in \mathbb{N}$ and every
$w \in (-1, 1)$, $H^{(2J+2)}(w)$ possesses $2J + 2$ pairwise distinct real eigenvalues. -/
theorem centralToyHam_distinct_real_roots_of_abs_lt_one (J : ℕ) {w : ℝ} (hw : |w| < 1) :
    ∃ (r : Fin (2 * J + 2) → ℝ), Function.Injective r ∧
      ∀ k : Fin (2 * J + 2),
        Polynomial.IsRoot (centralToyHam J (w : ℂ)).charpoly (r k : ℂ) := by
  have hw_sq : w ^ 2 < 1 := by
    have : |w| ^ 2 < 1 ^ 2 := by nlinarith [abs_nonneg w]
    rwa [sq_abs, one_pow] at this
  set s : ℝ := Real.sqrt (1 - w ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hs_sq : s ^ 2 = 1 - w ^ 2 := Real.sq_sqrt (by linarith)
  let fm : ℝ → ℝ := fun x ↦
    (Polynomial.Chebyshev.U ℝ (J + 1)).eval x - s * (Polynomial.Chebyshev.U ℝ J).eval x
  let fp : ℝ → ℝ := fun x ↦
    (Polynomial.Chebyshev.U ℝ (J + 1)).eval x + s * (Polynomial.Chebyshev.U ℝ J).eval x
  let xNode : Fin (J + 2) → ℝ := fun m ↦
    Real.cos ((m.1 : ℝ) * Real.pi / ((J : ℝ) + 2))
  have hxNode_anti : StrictAnti xNode := by
    intro a b hab
    dsimp [xNode]
    have hJ : (0 : ℝ) < (J : ℝ) + 2 := by positivity
    have ha0 : 0 ≤ (a.1 : ℝ) * Real.pi / ((J : ℝ) + 2) := by positivity
    have hbpi : (b.1 : ℝ) * Real.pi / ((J : ℝ) + 2) ≤ Real.pi := by
      rw [div_le_iff₀ hJ]
      have hb : (b.1 : ℝ) ≤ (J : ℝ) + 2 := by
        exact_mod_cast Nat.le_succ_of_le (Nat.lt_succ_iff.mp b.isLt)
      nlinarith [Real.pi_pos]
    have hlt : (a.1 : ℝ) * Real.pi / ((J : ℝ) + 2) < (b.1 : ℝ) * Real.pi / ((J : ℝ) + 2) := by
      apply div_lt_div_of_pos_right _ hJ
      have hab' : (a.1 : ℝ) < (b.1 : ℝ) := Nat.cast_lt.mpr hab
      nlinarith [Real.pi_pos]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi ha0 hbpi hlt
  have hfm_sign (m : Fin (J + 2)) : 0 < (-1 : ℝ) ^ m.1 * fm (xNode m) := by
    have hJ : (0 : ℝ) < (J : ℝ) + 2 := by positivity
    by_cases hm0 : m.1 = 0
    · simp only [xNode, fm, hm0, Nat.cast_zero, zero_mul, zero_div, Real.cos_zero,
        Polynomial.Chebyshev.U_eval_one, Int.cast_add, Int.cast_natCast, Int.cast_one, pow_zero,
        one_mul]
      nlinarith
    · by_cases hmLast : m.1 = J + 1
      · have harg : (m.1 : ℝ) * Real.pi / ((J : ℝ) + 2) =
            Real.pi - Real.pi / ((J : ℝ) + 2) := by
          rw [hmLast]; push_cast; field_simp [hJ.ne']; ring
        have hθ_pos : 0 < Real.pi / ((J : ℝ) + 2) := div_pos Real.pi_pos hJ
        have hθ_lt : Real.pi / ((J : ℝ) + 2) < Real.pi := by
          rw [div_lt_iff₀ hJ]; nlinarith [Real.pi_pos]
        have hsin_pos : 0 < Real.sin (Real.pi / ((J : ℝ) + 2)) :=
          Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt
        set θ : ℝ := (m.1 : ℝ) * Real.pi / ((J : ℝ) + 2)
        have hsin_eq : Real.sin θ = Real.sin (Real.pi / ((J : ℝ) + 2)) := by
          dsimp [θ] at harg ⊢; rw [harg, Real.sin_pi_sub]
        have hU1 := Polynomial.Chebyshev.U_real_cos θ (J + 1)
        have hU0 := Polynomial.Chebyshev.U_real_cos θ J
        simp only [Int.cast_add, Int.cast_natCast, Int.cast_one] at hU1 hU0
        have ha1 : ((J : ℝ) + 1 + 1) * θ = ((J + 1 : ℕ) : ℝ) * Real.pi := by
          dsimp [θ]; rw [hmLast]; push_cast; field_simp [hJ.ne']; ring
        have ha0 : ((J : ℝ) + 1) * θ = ((J + 1 : ℕ) : ℝ) * Real.pi - θ := by
          dsimp [θ]; rw [hmLast]; push_cast; field_simp [hJ.ne']; ring
        rw [ha1, Real.sin_nat_mul_pi] at hU1
        rw [ha0, Real.sin_nat_mul_pi_sub] at hU0
        have hu1_val : (Polynomial.Chebyshev.U ℝ (J + 1)).eval (xNode m) = 0 :=
          (mul_eq_zero.mp hU1).resolve_right (by rw [hsin_eq]; exact hsin_pos.ne')
        have hu0_val : (Polynomial.Chebyshev.U ℝ J).eval (xNode m) = -((-1 : ℝ) ^ (J + 1)) := by
          apply mul_right_cancel₀ (by rw [hsin_eq]; exact hsin_pos.ne' : Real.sin θ ≠ 0)
          rw [hU0]; ring
        dsimp [fm]
        rw [hu1_val, hu0_val, hmLast]
        have hpow : (-1 : ℝ) ^ (J + 1) * (0 - s * -(-1 : ℝ) ^ (J + 1)) = s := by
          calc (-1 : ℝ) ^ (J + 1) * (0 - s * -(-1 : ℝ) ^ (J + 1))
              = s * (((-1 : ℝ) * (-1 : ℝ)) ^ (J + 1)) := by rw [mul_pow]; ring
            _ = s := by norm_num
        rw [hpow]
        exact hs_pos
      · have hθ_pos : 0 < (m.1 : ℝ) * Real.pi / ((J : ℝ) + 2) := by
          have : (0 : ℝ) < (m.1 : ℝ) := Nat.cast_pos.mpr (by omega)
          positivity
        have hθ_lt : (m.1 : ℝ) * Real.pi / ((J : ℝ) + 2) < Real.pi := by
          rw [div_lt_iff₀ hJ]
          have hm : (m.1 : ℝ) < (J : ℝ) + 2 := by exact_mod_cast m.isLt
          nlinarith [Real.pi_pos]
        set θ : ℝ := (m.1 : ℝ) * Real.pi / ((J : ℝ) + 2)
        have hsin_ne : Real.sin θ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt).ne'
        have hU1 := Polynomial.Chebyshev.U_real_cos θ (J + 1)
        have hU0 := Polynomial.Chebyshev.U_real_cos θ J
        simp only [Int.cast_add, Int.cast_natCast, Int.cast_one] at hU1 hU0
        have ha1 : ((J : ℝ) + 1 + 1) * θ = (m.1 : ℝ) * Real.pi := by
          dsimp [θ]; field_simp [hJ.ne']; ring
        have ha0 : ((J : ℝ) + 1) * θ = (m.1 : ℝ) * Real.pi - θ := by
          dsimp [θ]; field_simp [hJ.ne']; ring
        rw [ha1, Real.sin_nat_mul_pi] at hU1
        rw [ha0, Real.sin_nat_mul_pi_sub] at hU0
        have hu1_val : (Polynomial.Chebyshev.U ℝ (J + 1)).eval (xNode m) = 0 :=
          (mul_eq_zero.mp hU1).resolve_right hsin_ne
        have hu0_val : (Polynomial.Chebyshev.U ℝ J).eval (xNode m) = -((-1 : ℝ) ^ m.1) := by
          apply mul_right_cancel₀ hsin_ne
          rw [hU0]; ring
        dsimp [fm]
        rw [hu1_val, hu0_val]
        have hpow : (-1 : ℝ) ^ m.1 * (0 - s * -(-1 : ℝ) ^ m.1) = s := by
          calc (-1 : ℝ) ^ m.1 * (0 - s * -(-1 : ℝ) ^ m.1)
              = s * (((-1 : ℝ) * (-1 : ℝ)) ^ m.1) := by rw [mul_pow]; ring
            _ = s := by norm_num
        rw [hpow]
        exact hs_pos
  have hfm_cont : Continuous fm := by
    unfold fm
    exact (Polynomial.Chebyshev.U ℝ (J + 1)).continuous.sub
      (continuous_const.mul (Polynomial.Chebyshev.U ℝ J).continuous)
  have hex_m (k : Fin (J + 1)) :
      ∃ x ∈ Set.Ioo (xNode k.succ) (xNode k.castSucc), fm x = 0 := by
    have hlt : xNode k.succ < xNode k.castSucc := hxNode_anti (Nat.lt_succ_self k.1)
    have hs1 := hfm_sign k.castSucc
    have hs2 := hfm_sign k.succ
    simp only [Fin.val_castSucc, Fin.val_succ, pow_succ] at hs1 hs2
    by_cases hev : Even k.1
    · have hp : (-1 : ℝ) ^ k.1 = 1 := hev.neg_one_pow
      rw [hp, one_mul] at hs1 hs2
      have hmem0 : (0 : ℝ) ∈ Set.Icc (fm (xNode k.succ)) (fm (xNode k.castSucc)) :=
        ⟨by linarith, by linarith⟩
      obtain ⟨x, hxIcc, hfx⟩ := intermediate_value_Icc hlt.le hfm_cont.continuousOn hmem0
      refine ⟨x, ⟨lt_of_le_of_ne hxIcc.1 (by rintro rfl; linarith),
        lt_of_le_of_ne hxIcc.2 (by rintro rfl; linarith)⟩, hfx⟩
    · have hp : (-1 : ℝ) ^ k.1 = -1 := (Nat.not_even_iff_odd.mp hev).neg_one_pow
      rw [hp] at hs1 hs2
      have hmem0 : (0 : ℝ) ∈ Set.Icc (fm (xNode k.castSucc)) (fm (xNode k.succ)) :=
        ⟨by linarith, by linarith⟩
      obtain ⟨x, hxIcc, hfx⟩ := intermediate_value_Icc' hlt.le hfm_cont.continuousOn hmem0
      refine ⟨x, ⟨lt_of_le_of_ne hxIcc.1 (by rintro rfl; linarith),
        lt_of_le_of_ne hxIcc.2 (by rintro rfl; linarith)⟩, hfx⟩
  choose xm hxm_mem hxm_zero using hex_m
  have hfp_neg (x : ℝ) : fp (-x) = (-1 : ℝ) ^ (J + 1) * fm x := by
    dsimp [fp, fm]
    rw [show (↑J + 1 : ℤ) = ↑(J + 1) by omega, chebyshevU_real_eval_neg (J + 1) x,
      chebyshevU_real_eval_neg J x, pow_succ]
    ring
  let r : Fin (2 * J + 2) → ℝ := fun idx ↦
    if h : idx.1 < J + 1 then 2 * xm ⟨idx.1, h⟩
    else -2 * xm ⟨idx.1 - (J + 1), by have := idx.isLt; omega⟩
  have hroot_fm (x : ℝ) (hx : fm x = 0) :
      Polynomial.IsRoot (centralToyHam J (w : ℂ)).charpoly ((2 * x : ℝ) : ℂ) := by
    rw [Polynomial.IsRoot.def, centralToyHam_charpoly_eval]
    have hdiv : ((2 * x : ℝ) : ℂ) / 2 = (x : ℂ) := by push_cast; ring
    rw [hdiv]
    have hre :
        ((Polynomial.Chebyshev.U ℂ (J + 1)).eval (x : ℂ) ^ 2 +
          ((w : ℂ) ^ 2 - 1) * (Polynomial.Chebyshev.U ℂ J).eval (x : ℂ) ^ 2) =
        (((Polynomial.Chebyshev.U ℝ (J + 1)).eval x ^ 2 +
          (w ^ 2 - 1) * (Polynomial.Chebyshev.U ℝ J).eval x ^ 2 : ℝ) : ℂ) := by
      have h1 : (Polynomial.Chebyshev.U ℂ (J + 1)).eval (x : ℂ) =
          (((Polynomial.Chebyshev.U ℝ (J + 1)).eval x : ℝ) : ℂ) := by
        simp
      have h0 : (Polynomial.Chebyshev.U ℂ J).eval (x : ℂ) =
          (((Polynomial.Chebyshev.U ℝ J).eval x : ℝ) : ℂ) := by
        simp
      rw [h1, h0]; push_cast; ring
    rw [hre, Complex.ofReal_eq_zero]
    have hfac : (Polynomial.Chebyshev.U ℝ (J + 1)).eval x ^ 2 +
        (w ^ 2 - 1) * (Polynomial.Chebyshev.U ℝ J).eval x ^ 2 =
        fm x * fp x := by
      dsimp [fm, fp]
      linear_combination ((Polynomial.Chebyshev.U ℝ J).eval x ^ 2) * hs_sq
    rw [hfac, hx, zero_mul]
  have hroot_fp (x : ℝ) (hx : fm x = 0) :
      Polynomial.IsRoot (centralToyHam J (w : ℂ)).charpoly ((-2 * x : ℝ) : ℂ) := by
    rw [Polynomial.IsRoot.def, centralToyHam_charpoly_eval]
    have hdiv : ((-2 * x : ℝ) : ℂ) / 2 = ((-x : ℝ) : ℂ) := by push_cast; ring
    rw [hdiv]
    have hre :
        ((Polynomial.Chebyshev.U ℂ (J + 1)).eval ((-x : ℝ) : ℂ) ^ 2 +
          ((w : ℂ) ^ 2 - 1) * (Polynomial.Chebyshev.U ℂ J).eval ((-x : ℝ) : ℂ) ^ 2) =
        (((Polynomial.Chebyshev.U ℝ (J + 1)).eval (-x) ^ 2 +
          (w ^ 2 - 1) * (Polynomial.Chebyshev.U ℝ J).eval (-x) ^ 2 : ℝ) : ℂ) := by
      have h1 : (Polynomial.Chebyshev.U ℂ (J + 1)).eval ((-x : ℝ) : ℂ) =
          (((Polynomial.Chebyshev.U ℝ (J + 1)).eval (-x) : ℝ) : ℂ) := by
        simp
      have h0 : (Polynomial.Chebyshev.U ℂ J).eval ((-x : ℝ) : ℂ) =
          (((Polynomial.Chebyshev.U ℝ J).eval (-x) : ℝ) : ℂ) := by
        simp
      rw [h1, h0]; push_cast; ring
    rw [hre, Complex.ofReal_eq_zero]
    have hfac : (Polynomial.Chebyshev.U ℝ (J + 1)).eval (-x) ^ 2 +
        (w ^ 2 - 1) * (Polynomial.Chebyshev.U ℝ J).eval (-x) ^ 2 =
        fm (-x) * fp (-x) := by
      dsimp [fm, fp]
      linear_combination ((Polynomial.Chebyshev.U ℝ J).eval (-x) ^ 2) * hs_sq
    rw [hfac, hfp_neg x, hx, mul_zero, mul_zero]
  have hxm_inj : Function.Injective xm := by
    intro a b hab
    by_contra hne
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have h1 := (hxm_mem a).1
      have h2 := (hxm_mem b).2
      have hle : a.succ ≤ b.castSucc := Fin.le_iff_val_le_val.mpr (by dsimp; omega)
      have hxle : xNode b.castSucc ≤ xNode a.succ := hxNode_anti.antitone hle
      linarith
    · have h1 := (hxm_mem b).1
      have h2 := (hxm_mem a).2
      have hle : b.succ ≤ a.castSucc := Fin.le_iff_val_le_val.mpr (by dsimp; omega)
      have hxle : xNode a.castSucc ≤ xNode b.succ := hxNode_anti.antitone hle
      linarith
  have hxm_ne_neg (a b : Fin (J + 1)) : xm a ≠ -xm b := by
    intro heq
    have hfm0 : fm (xm a) = 0 := hxm_zero a
    have hfp0 : fp (xm a) = 0 := by
      have h1 := hfp_neg (xm b)
      rw [← heq, hxm_zero b, mul_zero] at h1
      exact h1
    have hu1 : (Polynomial.Chebyshev.U ℝ (J + 1)).eval (xm a) = 0 := by
      dsimp [fm, fp] at hfm0 hfp0; linarith
    have hu0 : (Polynomial.Chebyshev.U ℝ J).eval (xm a) = 0 := by
      dsimp [fm, fp] at hfm0 hfp0
      have hsu : s * (Polynomial.Chebyshev.U ℝ J).eval (xm a) = 0 := by linarith
      exact (mul_eq_zero.mp hsu).resolve_left hs_pos.ne'
    have ht := chebyshevU_turan_eval (R := ℝ) J (xm a)
    rw [hu1, hu0] at ht
    norm_num at ht
  refine ⟨r, ?_, ?_⟩
  · intro i j hij
    have hi := i.isLt
    have hj := j.isLt
    dsimp [r] at hij
    split_ifs at hij with hi1 hj1 hj2
    · have hxm_eq : xm ⟨i.1, hi1⟩ = xm ⟨j.1, hj1⟩ := by linarith
      have heq : (⟨i.1, hi1⟩ : Fin (J + 1)) = ⟨j.1, hj1⟩ := hxm_inj hxm_eq
      exact Fin.ext (congrArg (fun z : Fin (J + 1) ↦ z.1) heq)
    · exfalso; exact hxm_ne_neg ⟨i.1, hi1⟩ ⟨j.1 - (J + 1), by omega⟩ (by linarith)
    · exfalso; exact hxm_ne_neg ⟨j.1, hj2⟩ ⟨i.1 - (J + 1), by omega⟩ (by linarith)
    · have hxm_eq : xm ⟨i.1 - (J + 1), by omega⟩ = xm ⟨j.1 - (J + 1), by omega⟩ := by linarith
      have heq : (⟨i.1 - (J + 1), by omega⟩ : Fin (J + 1)) = ⟨j.1 - (J + 1), by omega⟩ :=
        hxm_inj hxm_eq
      have hval : i.1 - (J + 1) = j.1 - (J + 1) :=
        congrArg (fun z : Fin (J + 1) ↦ z.1) heq
      exact Fin.ext (by omega)
  · intro k
    dsimp [r]
    split_ifs with hk
    · exact hroot_fm _ (hxm_zero ⟨k.1, hk⟩)
    · exact hroot_fp _ (hxm_zero ⟨k.1 - (J + 1), by have := k.isLt; omega⟩)

/-! ### Two-Parameter Characteristic Polynomial and Proposition 2 Along $w = 1$ -/

private lemma det_tridiagUnitOff'_eq_one_of_zero {n : ℕ} (hn : n = 0) (d : Fin n → ℂ) :
    (tridiagUnitOff' d).det = 1 := by
  subst hn; simp [Matrix.det_fin_zero]

/-- **Exact two-parameter characteristic polynomial of `twoParamHam K ρ w` for all $K \ge 1$ and
$\varrho, w \in \mathbb{C}$**:
$\chi_{H^{(2K)}(\varrho, w)}(F) = U_K(F/2)^2 + (w^2 - 1 + \varrho^2) U_{K-1}(F/2)^2 +
\varrho^2 (w^2 - 1) U_{K-2}(F/2)^2 + 2\varrho w$. -/
theorem twoParamHam_charpoly_eval {K : ℕ} (hK : 1 ≤ K) (ρ w F : ℂ) :
    (twoParamHam K ρ w).charpoly.eval F =
      (Polynomial.Chebyshev.U ℂ K).eval (F / 2) ^ 2 +
        (w ^ 2 - 1 + ρ ^ 2) * (Polynomial.Chebyshev.U ℂ ((K : ℤ) - 1)).eval (F / 2) ^ 2 +
        ρ ^ 2 * (w ^ 2 - 1) * (Polynomial.Chebyshev.U ℂ ((K : ℤ) - 2)).eval (F / 2) ^ 2 +
        2 * ρ * w := by
  obtain ⟨J, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : K ≠ 0)
  rw [Matrix.eval_charpoly, twoParamHam_def, scalar_sub_tridiagHam']
  let d0 : Fin (2 * (J + 1)) → ℂ := fun i ↦ F - twoParamDiag (J + 1) 0 w i
  let d1 : Fin (2 * (J + 1)) → ℂ :=
    Function.update d0 ⟨0, by omega⟩ (d0 ⟨0, by omega⟩ + Complex.I * ρ)
  let d2 : Fin (2 * (J + 1)) → ℂ :=
    Function.update d1 ⟨2 * J + 1, by omega⟩ (d1 ⟨2 * J + 1, by omega⟩ + (-Complex.I * ρ))
  have hd_eq : (fun i : Fin (2 * (J + 1)) ↦ F - twoParamDiag (J + 1) ρ w i) = d2 := by
    ext i
    have hdiff : F - twoParamDiag (J + 1) ρ w i = d0 i + (if i.1 = 0 then Complex.I * ρ else 0) +
        (if i.1 + 1 = 2 * (J + 1) then -Complex.I * ρ else 0) := by
      dsimp only [d0]
      rw [twoParamDiag_def, twoParamDiag_def]
      split_ifs <;> ring
    rw [hdiff]
    have hne : (⟨0, by omega⟩ : Fin (2 * (J + 1))) ≠ ⟨2 * J + 1, by omega⟩ := by simp [Fin.ext_iff]
    by_cases hi0 : i = ⟨0, by omega⟩
    · subst hi0; have hnotL : ¬ (0 + 1 = 2 * (J + 1)) := by omega
      simp only [d2, d1, Function.update_of_ne hne, Function.update_self, ↓reduceIte, hnotL,
        add_zero]
    · by_cases hiL : i = ⟨2 * J + 1, by omega⟩
      · subst hiL; have hnot0 : ¬ (2 * J + 1 = 0) := by omega
        have hisL : (2 * J + 1) + 1 = 2 * (J + 1) := by omega
        simp only [d2, d1, Function.update_self, Function.update_of_ne hne.symm, hnot0, hisL,
          ↓reduceIte, add_zero]
      · have h0 : i.1 ≠ 0 := fun h ↦ hi0 (Fin.ext h)
        have hL2 : i.1 + 1 ≠ 2 * (J + 1) := fun h ↦ hiL (Fin.ext (by dsimp; omega))
        simp only [d2, d1, Function.update_of_ne hiL, Function.update_of_ne hi0, h0, hL2,
          ↓reduceIte, add_zero]
  change (tridiagUnitOff' (fun i : Fin (2 * (J + 1)) ↦ F - twoParamDiag (J + 1) ρ w i)).det = _
  rw [show tridiagUnitOff' (fun i : Fin (2 * (J + 1)) ↦ F - twoParamDiag (J + 1) ρ w i) =
    tridiagUnitOff' d2 by congr 1]
  have hd0_det : (tridiagUnitOff' d0).det =
      (Polynomial.Chebyshev.U ℂ (J + 1)).eval (F / 2) ^ 2 +
        (w ^ 2 - 1) * (Polynomial.Chebyshev.U ℂ J).eval (F / 2) ^ 2 := by
    have h := centralToyHam_charpoly_eval J w F
    rwa [Matrix.eval_charpoly, centralToyHam_def, twoParamHam_def, scalar_sub_tridiagHam'] at h
  let fR : Fin (2 * J + 1) → ℂ := fun j ↦ d0 ⟨1 + j.1, by omega⟩
  let fM : Fin (2 * J) → ℂ := fun j ↦ d0 ⟨1 + j.1, by omega⟩
  have hd1_det : (tridiagUnitOff' d1).det =
      (tridiagUnitOff' d0).det + Complex.I * ρ * (tridiagUnitOff' fR).det := by
    have hu := det_tridiagUnitOff'_update d0 ⟨0, by omega⟩ (Complex.I * ρ)
    rw [det_tridiagUnitOff'_eq_one_of_zero (n := 0) rfl] at hu
    have hfR : (fun j : Fin (2 * (J + 1) - 1 - (⟨0, by omega⟩ : Fin (2 * (J + 1))).1) ↦
        d0 ⟨(⟨0, by omega⟩ : Fin (2 * (J + 1))).1 + 1 + j.1, by omega⟩) = fR := by
      ext j; simp [fR]
    have hd1_def : Function.update d0 ⟨0, by omega⟩ (d0 ⟨0, by omega⟩ + Complex.I * ρ) = d1 := rfl
    rw [hfR, hd1_def] at hu
    linear_combination hu
  have hd2_det : (tridiagUnitOff' d2).det =
      (tridiagUnitOff' d0).det +
        Complex.I * ρ *
          ((tridiagUnitOff' fR).det -
            (tridiagUnitOff' (fun i : Fin (2 * J + 1) ↦ d0 ⟨i.1, by omega⟩)).det) +
        ρ ^ 2 * (tridiagUnitOff' fM).det := by
    have hu := det_tridiagUnitOff'_update d1 ⟨2 * J + 1, by omega⟩ (-Complex.I * ρ)
    rw [det_tridiagUnitOff'_eq_one_of_zero (n := 2 * (J + 1) - 1 - (2 * J + 1)) (by omega)] at hu
    have hleft_upd : (fun i : Fin (2 * J + 1) ↦ d1 ⟨i.1, by omega⟩) =
        Function.update (fun i : Fin (2 * J + 1) ↦ d0 ⟨i.1, by omega⟩) ⟨0, by omega⟩
          ((fun i : Fin (2 * J + 1) ↦ d0 ⟨i.1, by omega⟩) ⟨0, by omega⟩ + Complex.I * ρ) := by
      ext i; simp only [d1, Function.update_apply, Fin.ext_iff]
    have hu_left := det_tridiagUnitOff'_update
      (fun i : Fin (2 * J + 1) ↦ d0 ⟨i.1, by omega⟩) ⟨0, by omega⟩ (Complex.I * ρ)
    rw [det_tridiagUnitOff'_eq_one_of_zero (n := 0) rfl] at hu_left
    have hfM : (fun j : Fin (2 * J + 1 - 1 - (⟨0, by omega⟩ : Fin (2 * J + 1)).1) ↦
        (fun i : Fin (2 * J + 1) ↦ d0 ⟨i.1, by omega⟩)
          ⟨(⟨0, by omega⟩ : Fin (2 * J + 1)).1 + 1 + j.1, by omega⟩) = fM := by
      ext j; simp [fM]
    have hd2_def : Function.update d1 ⟨2 * J + 1, by omega⟩
        (d1 ⟨2 * J + 1, by omega⟩ + -Complex.I * ρ) = d2 := rfl
    rw [hfM] at hu_left
    rw [hd2_def, hleft_upd, hu_left, hd1_det] at hu
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination hu - ρ ^ 2 * (tridiagUnitOff' fM).det * hI2
  dsimp only [fR, fM] at hd2_det
  rw [hd2_det, hd0_det]
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  cases J with
  | zero =>
    have hR0 : (tridiagUnitOff' (fun j : Fin 1 ↦ d0 ⟨1 + j.1, by omega⟩)).det =
        F - Complex.I * w := by
      rw [Matrix.det_fin_one]; simp [tridiagUnitOff', d0, twoParamDiag_zero_left]
    have hL0 : (tridiagUnitOff' (fun i : Fin 1 ↦ d0 ⟨i.1, by omega⟩)).det =
        F + Complex.I * w := by
      rw [Matrix.det_fin_one]; simp [tridiagUnitOff', d0, twoParamDiag_zero_left]
    have hM0 : (tridiagUnitOff' (fun j : Fin 0 ↦ d0 ⟨1 + j.1, by omega⟩)).det = 1 :=
      det_tridiagUnitOff'_eq_one_of_zero rfl _
    rw [hR0, hL0, hM0, show ((0 + 1 : ℕ) : ℤ) - 1 = 0 from rfl,
      show ((0 + 1 : ℕ) : ℤ) - 2 = -1 from rfl, show ((0 + 1 : ℕ) : ℤ) = 1 from rfl]
    simp only [Nat.cast_zero, zero_add, Polynomial.Chebyshev.U_zero,
      Polynomial.Chebyshev.U_neg_one, Polynomial.eval_one, Polynomial.eval_zero]
    linear_combination -2 * ρ * w * hI2
  | succ m =>
    have hmid : (tridiagUnitOff' (fun j : Fin (2 * (m + 1)) ↦ d0 ⟨1 + j.1, by omega⟩)).det =
        (Polynomial.Chebyshev.U ℂ (m + 1)).eval (F / 2) ^ 2 +
          (w ^ 2 - 1) * (Polynomial.Chebyshev.U ℂ m).eval (F / 2) ^ 2 := by
      have hfun : (fun j : Fin (2 * (m + 1)) ↦ d0 ⟨1 + j.1, by omega⟩) =
          fun j : Fin (2 * (m + 1)) ↦ F - twoParamDiag (m + 1) 0 w j := by
        ext j; simp only [d0, twoParamDiag_zero_left]; split_ifs <;> first | omega | ring
      rw [hfun]
      have h := centralToyHam_charpoly_eval m w F
      rwa [Matrix.eval_charpoly, centralToyHam_def, twoParamHam_def, scalar_sub_tridiagHam'] at h
    have hR := det_tridiagUnitOff'_two_adj m (m + 1) (by omega)
      (fun j : Fin (2 * (m + 1) + 1) ↦ d0 ⟨1 + j.1, by omega⟩)
      F (Complex.I * w) (-Complex.I * w) (fun j ↦ by
        simp only [d0, twoParamDiag_zero_left]; split_ifs <;> first | omega | ring)
    have hL := det_tridiagUnitOff'_two_adj (m + 1) m (by omega)
      (fun i : Fin (2 * (m + 1) + 1) ↦ d0 ⟨i.1, by omega⟩)
      F (Complex.I * w) (-Complex.I * w) (fun i ↦ by
        simp only [d0, twoParamDiag_zero_left]; split_ifs <;> first | omega | ring)
    rw [show (m : ℤ) + ((m + 1 : ℕ) : ℤ) + 2 = 2 * (m : ℤ) + 3 by omega,
      show ((m + 1 : ℕ) : ℤ) + 1 = (m : ℤ) + 2 by omega,
      show ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 by omega] at hR
    rw [show ((m + 1 : ℕ) : ℤ) + (m : ℤ) + 2 = 2 * (m : ℤ) + 3 by omega,
      show ((m + 1 : ℕ) : ℤ) + 1 = (m : ℤ) + 2 by omega,
      show ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 by omega] at hL
    have hturan := chebyshevU_turan_eval (R := ℂ) (m + 1) (F / 2)
    rw [show ((m + 1 : ℕ) : ℤ) + 1 = (m : ℤ) + 2 by omega,
      show ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) by omega,
      show ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 by omega] at hturan
    rw [hmid, hR, hL,
      show ((m + 1 + 1 : ℕ) : ℤ) - 1 = (m : ℤ) + 1 by omega,
      show ((m + 1 + 1 : ℕ) : ℤ) - 2 = (m : ℤ) by omega,
      show ((m + 1 + 1 : ℕ) : ℤ) = (m : ℤ) + 2 by omega,
      show ((m + 1 : ℕ) : ℤ) + 1 = (m : ℤ) + 2 by omega,
      show ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 by omega]
    linear_combination -2 * Complex.I ^ 2 * ρ * w * hturan - 2 * ρ * w * hI2

/-- **Proposition 2 secular polynomial along $w = 1$ (, `Section 4.2`)**:
for every $K \ge 1$ and $\varrho, F \in \mathbb{C}$,
$\chi_{H^{(2K)}(\varrho, 1)}(F) = U_K(F/2)^2 + \varrho^2 U_{K-1}(F/2)^2 + 2\varrho$. -/
theorem twoParamHam_one_charpoly_eval {K : ℕ} (hK : 1 ≤ K) (ρ F : ℂ) :
    (twoParamHam K ρ 1).charpoly.eval F =
      (Polynomial.Chebyshev.U ℂ K).eval (F / 2) ^ 2 +
        ρ ^ 2 * (Polynomial.Chebyshev.U ℂ ((K : ℤ) - 1)).eval (F / 2) ^ 2 +
        2 * ρ := by
  rw [twoParamHam_charpoly_eval hK ρ 1 F]; ring

/-- **Proposition 2 symmetry-broken regime along $w = 1$ (, `Section 4.2`)**:
for every $K \in \mathbb{N}$ and every real coupling $\varrho > 0$, $H^{(2K)}(\varrho, 1)$ has
no real eigenvalues. -/
theorem twoParamHam_one_no_real_root_of_pos (K : ℕ) {ρ : ℝ} (hρ : 0 < ρ) (F : ℝ) :
    (twoParamHam K (ρ : ℂ) 1).charpoly.eval (F : ℂ) ≠ 0 := by
  cases K with
  | zero => rw [Matrix.eval_charpoly]; simp [Matrix.det_fin_zero]
  | succ J =>
    rw [twoParamHam_one_charpoly_eval (Nat.succ_le_succ (Nat.zero_le J))]
    set u1 : ℝ := (Polynomial.Chebyshev.U ℝ (J + 1 : ℕ)).eval (F / 2)
    set u0 : ℝ := (Polynomial.Chebyshev.U ℝ J).eval (F / 2)
    have h1 : (Polynomial.Chebyshev.U ℂ (J + 1 : ℕ)).eval ((F : ℂ) / 2) = (u1 : ℂ) := by
      simp [u1]
    have h0 : (Polynomial.Chebyshev.U ℂ (((J + 1 : ℕ) : ℤ) - 1)).eval ((F : ℂ) / 2) =
        (u0 : ℂ) := by
      rw [show ((J + 1 : ℕ) : ℤ) - 1 = (J : ℤ) by omega]; simp [u0]
    have hre : (u1 : ℂ) ^ 2 + (ρ : ℂ) ^ 2 * (u0 : ℂ) ^ 2 + 2 * (ρ : ℂ) =
        ((u1 ^ 2 + ρ ^ 2 * u0 ^ 2 + 2 * ρ : ℝ) : ℂ) := by push_cast; ring
    rw [h1, h0, hre, ne_eq, Complex.ofReal_eq_zero]
    exact (by nlinarith [sq_nonneg u1, sq_nonneg u0, sq_nonneg ρ] :
      0 < u1 ^ 2 + ρ ^ 2 * u0 ^ 2 + 2 * ρ).ne'

/-- **Proposition 2 real-spectrum regime below $\varrho^{(EP2)}_j(1) = 0$ along $w = 1$
(, `Section 4.2`)**: for every $K \in \mathbb{N}$ and every
$\varrho \in (-1/2, 0)$, $H^{(2K)}(\varrho, 1)$ possesses $2K$ strictly increasing (hence
pairwise distinct) real eigenvalues. Together with `isSimilar_twoParamHam_zero_one_jordan` at
$\varrho = 0$ and `twoParamHam_one_no_real_root_of_pos` for $\varrho > 0$, this establishes the
instantaneous $\mathrm{EP2}$ confluence $\varrho^{(EP2)}_j(1) = 0$ for all $j$. -/
theorem twoParamHam_one_distinct_real_roots_of_mem_Ioo (K : ℕ) {ρ : ℝ}
    (hρ : ρ ∈ Set.Ioo (-1 / 2 : ℝ) 0) :
    ∃ r : Fin (2 * K) → ℝ, StrictMono r ∧
      ∀ k : Fin (2 * K),
        Polynomial.IsRoot (twoParamHam K (ρ : ℂ) 1).charpoly (r k : ℂ) := by
  cases K with
  | zero => exact ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun k ↦ Fin.elim0 k⟩
  | succ J =>
    set K' := J + 1
    have hK' : 1 ≤ K' := Nat.succ_le_succ (Nat.zero_le J)
    have hK'_pos : (0 : ℝ) < (K' : ℝ) := by positivity
    let P : ℝ → ℝ := fun F ↦
      (Polynomial.Chebyshev.U ℝ K').eval (F / 2) ^ 2 +
        ρ ^ 2 * (Polynomial.Chebyshev.U ℝ J).eval (F / 2) ^ 2 + 2 * ρ
    have hP_cont : Continuous P := by
      refine Continuous.add (Continuous.add ?_ (Continuous.mul continuous_const ?_))
        continuous_const
      · exact (continuous_pow 2).comp
          ((Polynomial.Chebyshev.U ℝ K').continuous.comp (continuous_id.div_const 2))
      · exact (continuous_pow 2).comp
          ((Polynomial.Chebyshev.U ℝ J).continuous.comp (continuous_id.div_const 2))
    have hP_root (F : ℝ) (hPF : P F = 0) :
        Polynomial.IsRoot (twoParamHam K' (ρ : ℂ) 1).charpoly (F : ℂ) := by
      rw [Polynomial.IsRoot.def, twoParamHam_one_charpoly_eval hK']
      set u1 : ℝ := (Polynomial.Chebyshev.U ℝ K').eval (F / 2)
      set u0 : ℝ := (Polynomial.Chebyshev.U ℝ J).eval (F / 2)
      have h1 : (Polynomial.Chebyshev.U ℂ K').eval ((F : ℂ) / 2) = (u1 : ℂ) := by simp [u1]
      have h0 : (Polynomial.Chebyshev.U ℂ ((K' : ℤ) - 1)).eval ((F : ℂ) / 2) = (u0 : ℂ) := by
        rw [show (K' : ℤ) - 1 = (J : ℤ) by omega]; simp [u0]
      have hre : (u1 : ℂ) ^ 2 + (ρ : ℂ) ^ 2 * (u0 : ℂ) ^ 2 + 2 * (ρ : ℂ) = ((P F : ℝ) : ℂ) := by
        dsimp [P, u1, u0]; push_cast; ring
      rw [h1, h0, hre, hPF, Complex.ofReal_zero]
    let a : Fin (K' + 1) → ℝ := fun m ↦ -2 * Real.cos ((m.1 : ℝ) * Real.pi / (K' : ℝ))
    have ha_mono : StrictMono a := by
      intro m₁ m₂ hm
      dsimp [a]
      have hm1_0 : 0 ≤ (m₁.1 : ℝ) * Real.pi / (K' : ℝ) := by positivity
      have hm2_pi : (m₂.1 : ℝ) * Real.pi / (K' : ℝ) ≤ Real.pi := by
        rw [div_le_iff₀ hK'_pos]
        have hm2_le : (m₂.1 : ℝ) ≤ (K' : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp m₂.isLt
        nlinarith [Real.pi_pos]
      have hlt : (m₁.1 : ℝ) * Real.pi / (K' : ℝ) < (m₂.1 : ℝ) * Real.pi / (K' : ℝ) := by
        apply div_lt_div_of_pos_right _ hK'_pos
        have hm' : (m₁.1 : ℝ) < (m₂.1 : ℝ) := Nat.cast_lt.mpr hm
        nlinarith [Real.pi_pos]
      linarith [Real.cos_lt_cos_of_nonneg_of_le_pi hm1_0 hm2_pi hlt]
    have ha_pos (m : Fin (K' + 1)) : 0 < P (a m) := by
      have hm_le : m.1 ≤ K' := Nat.lt_succ_iff.mp m.isLt
      set q : ℕ := K' - m.1
      have hhalf : a m / 2 = Real.cos ((q : ℝ) * Real.pi / (K' : ℝ)) := by
        have harg : (q : ℝ) * Real.pi / (K' : ℝ) =
            Real.pi - (m.1 : ℝ) * Real.pi / (K' : ℝ) := by
          dsimp [q]; rw [Nat.cast_sub hm_le]; field_simp [hK'_pos.ne']
        rw [harg, Real.cos_pi_sub]; dsimp [a]; ring
      have hU_sq : 1 ≤ (Polynomial.Chebyshev.U ℝ K').eval (a m / 2) ^ 2 := by
        rw [hhalf]
        by_cases hq0 : q = 0
        · rw [hq0]
          simp only [Nat.cast_zero, zero_mul, zero_div, Real.cos_zero,
            Polynomial.Chebyshev.U_eval_one, Int.cast_natCast]
          have hK1 : (1 : ℝ) ≤ (K' : ℝ) := by exact_mod_cast hK'
          nlinarith
        · by_cases hqK : q = K'
          · rw [hqK, mul_div_cancel_left₀ _ hK'_pos.ne', Real.cos_pi]
            have hneg1 : (-1 : ℝ) = -(1 : ℝ) := rfl
            rw [hneg1, chebyshevU_real_eval_neg K' 1, Polynomial.Chebyshev.U_eval_one,
              Int.cast_natCast, mul_pow]
            have hpow1 : ((-1 : ℝ) ^ K') ^ 2 = 1 := by
              rw [← pow_mul, mul_comm, pow_mul]; norm_num
            rw [hpow1, one_mul]
            have hK1 : (1 : ℝ) ≤ (K' : ℝ) := by exact_mod_cast hK'
            nlinarith
          · have hq_pos : 0 < q := by omega
            have hq_lt : q < K' := by dsimp [q] at hqK ⊢; omega
            set φ : ℝ := (q : ℝ) * Real.pi / (K' : ℝ)
            have hφ_pos : 0 < φ := by dsimp [φ]; positivity
            have hφ_lt : φ < Real.pi := by
              dsimp [φ]; rw [div_lt_iff₀ hK'_pos]
              have hq' : (q : ℝ) < (K' : ℝ) := Nat.cast_lt.mpr hq_lt
              nlinarith [Real.pi_pos]
            have hsin_ne : Real.sin φ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hφ_pos hφ_lt).ne'
            have hmul := Polynomial.Chebyshev.U_real_cos φ K'
            have harg : ((K' : ℤ) + 1 : ℝ) * φ = (q : ℝ) * Real.pi + φ := by
              dsimp [φ]; push_cast; field_simp [hK'_pos.ne']
            rw [harg, Real.sin_add, Real.sin_nat_mul_pi, zero_mul, zero_add] at hmul
            have hu_eq : (Polynomial.Chebyshev.U ℝ K').eval (Real.cos φ) =
                Real.cos ((q : ℝ) * Real.pi) := mul_right_cancel₀ hsin_ne hmul
            have hcs := Real.sin_sq_add_cos_sq ((q : ℝ) * Real.pi)
            rw [Real.sin_nat_mul_pi] at hcs
            rw [hu_eq]; nlinarith
      dsimp [P]
      nlinarith [hρ.1, sq_nonneg ((Polynomial.Chebyshev.U ℝ J).eval (a m / 2)), sq_nonneg ρ]
    have hη_neg (j : Fin K') : P (epConfluenceEnergy K' j) < 0 := by
      set y : ℝ := epConfluenceEnergy K' j / 2
      have hy : y = -Real.cos (((j.1 : ℝ) + 1) * Real.pi / ((K' : ℝ) + 1)) := by
        dsimp [y, epConfluenceEnergy]; ring
      have hUK : (Polynomial.Chebyshev.U ℝ K').eval y = 0 := by
        rw [hy, chebyshevU_real_eval_neg, chebyshevU_eval_cos_root K' j, mul_zero]
      have hturan := chebyshevU_turan_eval (R := ℝ) J y
      rw [show ((J : ℤ) + 1) = (K' : ℤ) by omega, hUK, zero_mul, sub_zero] at hturan
      dsimp [P]
      change (Polynomial.Chebyshev.U ℝ K').eval y ^ 2 +
        ρ ^ 2 * (Polynomial.Chebyshev.U ℝ J).eval y ^ 2 + 2 * ρ < 0
      rw [hUK, hturan]; nlinarith [hρ.1, hρ.2]
    have ha_lt_η (j : Fin K') : a j.castSucc < epConfluenceEnergy K' j := by
      dsimp [a, epConfluenceEnergy]
      have hK1_pos : (0 : ℝ) < (K' : ℝ) + 1 := by positivity
      have h0 : 0 ≤ (j.1 : ℝ) * Real.pi / (K' : ℝ) := by positivity
      have hpi : ((j.1 : ℝ) + 1) * Real.pi / ((K' : ℝ) + 1) ≤ Real.pi := by
        rw [div_le_iff₀ hK1_pos]
        have hj : (j.1 : ℝ) + 1 ≤ (K' : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ j.isLt.le
        nlinarith [Real.pi_pos]
      have hlt : (j.1 : ℝ) * Real.pi / (K' : ℝ) <
          ((j.1 : ℝ) + 1) * Real.pi / ((K' : ℝ) + 1) := by
        rw [div_lt_div_iff₀ hK'_pos hK1_pos]
        have hj : (j.1 : ℝ) < (K' : ℝ) := Nat.cast_lt.mpr j.isLt
        nlinarith [Real.pi_pos]
      linarith [Real.cos_lt_cos_of_nonneg_of_le_pi h0 hpi hlt]
    have hη_lt_a (j : Fin K') : epConfluenceEnergy K' j < a j.succ := by
      dsimp [a, epConfluenceEnergy]
      simp only [Nat.cast_add, Nat.cast_one]
      have hK1_pos : (0 : ℝ) < (K' : ℝ) + 1 := by positivity
      have h0 : 0 ≤ ((j.1 : ℝ) + 1) * Real.pi / ((K' : ℝ) + 1) := by positivity
      have hpi : ((j.1 : ℝ) + 1) * Real.pi / (K' : ℝ) ≤ Real.pi := by
        rw [div_le_iff₀ hK'_pos]
        have hj : (j.1 : ℝ) + 1 ≤ (K' : ℝ) := by exact_mod_cast Nat.succ_le_of_lt j.isLt
        nlinarith [Real.pi_pos]
      have hlt : ((j.1 : ℝ) + 1) * Real.pi / ((K' : ℝ) + 1) <
          ((j.1 : ℝ) + 1) * Real.pi / (K' : ℝ) := by
        rw [div_lt_div_iff₀ hK1_pos hK'_pos]
        have hjpos : (0 : ℝ) < (j.1 : ℝ) + 1 := by positivity
        nlinarith [Real.pi_pos]
      linarith [Real.cos_lt_cos_of_nonneg_of_le_pi h0 hpi hlt]
    have hexL (j : Fin K') :
        ∃ x ∈ Set.Ioo (a j.castSucc) (epConfluenceEnergy K' j), P x = 0 := by
      obtain ⟨x, hxIcc, hPx⟩ := intermediate_value_Icc' (ha_lt_η j).le hP_cont.continuousOn
        ⟨(hη_neg j).le, (ha_pos j.castSucc).le⟩
      exact ⟨x, ⟨lt_of_le_of_ne hxIcc.1 (by rintro rfl; linarith [ha_pos j.castSucc]),
        lt_of_le_of_ne hxIcc.2 (by rintro rfl; linarith [hη_neg j])⟩, hPx⟩
    have hexR (j : Fin K') :
        ∃ x ∈ Set.Ioo (epConfluenceEnergy K' j) (a j.succ), P x = 0 := by
      obtain ⟨x, hxIcc, hPx⟩ := intermediate_value_Icc (hη_lt_a j).le hP_cont.continuousOn
        ⟨(hη_neg j).le, (ha_pos j.succ).le⟩
      exact ⟨x, ⟨lt_of_le_of_ne hxIcc.1 (by rintro rfl; linarith [hη_neg j]),
        lt_of_le_of_ne hxIcc.2 (by rintro rfl; linarith [ha_pos j.succ])⟩, hPx⟩
    choose rL hrL_mem hrL_zero using hexL
    choose rR hrR_mem hrR_zero using hexR
    let jk : Fin (2 * K') → Fin K' := fun k ↦ ⟨k.1 / 2, by have := k.isLt; omega⟩
    let r : Fin (2 * K') → ℝ := fun k ↦
      if k.1 % 2 = 0 then rL (jk k) else rR (jk k)
    have hr_gt (k : Fin (2 * K')) : a (jk k).castSucc < r k := by
      dsimp [r]; split_ifs
      · exact (hrL_mem (jk k)).1
      · exact (ha_lt_η (jk k)).trans (hrR_mem (jk k)).1
    have hr_lt (k : Fin (2 * K')) : r k < a (jk k).succ := by
      dsimp [r]; split_ifs
      · exact (hrL_mem (jk k)).2.trans (hη_lt_a (jk k))
      · exact (hrR_mem (jk k)).2
    refine ⟨r, ?_, ?_⟩
    · intro k₁ k₂ hk
      have hk_val : k₁.1 < k₂.1 := hk
      by_cases hj : jk k₁ = jk k₂
      · have hdiv : k₁.1 / 2 = k₂.1 / 2 := congrArg Fin.val hj
        have hm1 : k₁.1 % 2 = 0 := by omega
        have hm2 : ¬ (k₂.1 % 2 = 0) := by omega
        simp only [r, hm1, hm2, ↓reduceIte, ← hj]
        exact (hrL_mem (jk k₁)).2.trans (hrR_mem (jk k₁)).1
      · have hj_lt : (jk k₁).1 < (jk k₂).1 := by
          have hj_ne : k₁.1 / 2 ≠ k₂.1 / 2 := fun h ↦ hj (Fin.ext h)
          dsimp [jk]; omega
        have hle : (jk k₁).succ ≤ (jk k₂).castSucc :=
          Fin.le_iff_val_le_val.mpr (Nat.succ_le_of_lt hj_lt)
        calc r k₁ < a (jk k₁).succ := hr_lt k₁
          _ ≤ a (jk k₂).castSucc := ha_mono.monotone hle
          _ < r k₂ := hr_gt k₂
    · intro k
      dsimp [r]; split_ifs
      · exact hP_root _ (hrL_zero (jk k))
      · exact hP_root _ (hrR_zero (jk k))

end Papers.arxiv_2202_02554
