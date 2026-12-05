module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melvyn B. Nathanson, "Gauss's proof of
   Descartes's rule of signs", arXiv:2205.04249 (v1), https://arxiv.org/abs/2205.04249. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Polynomial.BudanFourier
public import Mathlib.Basic.Complex.Basic
public import Papers.arxiv_2205_04249.GaussLemmas
public import Papers.arxiv_2205_04249.SignVariation
public import Papers.arxiv_2205_04249.ZeroCounting

import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Complex Factorization and Gauss's Proof of Descartes's Rule of Signs (Theorem 1)

This module completes Section 3 (*Gauss's proof of Descartes's theorem*) and Theorem 1
(*Descartes's rule of signs*) of Melvyn B. Nathanson, *Gauss's proof of Descartes's rule of signs*
(`arXiv:2205.04249v1`, `main.tex`, lines 456–462 and 679–762).

Following Gauss's and Nathanson's proof faithfully:
1. Factoring a monic real polynomial with `f(0) ≠ 0` over `ℂ` into positive real linear factors,
   negative real linear factors, and conjugate-pair quadratic factors
   `X^2 - 2 Re(z_r) X + |z_r|^2` (`monic_real_complex_factorization`).
2. Observing that the non-positive factor `h` has `h(0) > 0` and leading coefficient `1 > 0`,
   hence even sign variations by Lemma 2(i), and applying Lemma 4 (`lemma_descartes_iterated`) to
   conclude Theorem 1 (`theorem_descartes`, `theorem_descartes_nat`,
   ).
3. Removing the `f(0) ≠ 0` assumption via the Section 2 factorization `f(x) = x^μ ℓ(x)`
   (`theorem_descartes_all`).

## Main declarations

* `Papers.arxiv_2205_04249.monic_real_complex_factorization`: factorization of a monic real
  polynomial with `f(0) ≠ 0` into positive real, negative real, and quadratic conjugate-pair
  factors.
* `Papers.arxiv_2205_04249.theorem_descartes`,
  `Papers.arxiv_2205_04249.theorem_descartes_nat`,
  `theorem_descartes_all`: Descartes's rule of signs proved via Gauss's argument, together with
  its extension
  dropping `f(0) ≠ 0`.

## Source correspondence

* `main.tex` (`arXiv:2205.04249v1`):
  - Theorem 1 (, statement lines 456–462, proof lines
    679–762): `monic_real_complex_factorization`, `theorem_descartes`, `theorem_descartes_nat`,
    `theorem_descartes_all`.

## Formalization Notes

None in this module (see `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2205_04249

open Polynomial

private lemma monic_quadratic (a b : ℝ) : (X ^ 2 - C a * X + C b : ℝ[X]).Monic := by
  have hdeg1 : (C a * X - C b : ℝ[X]).degree < (X ^ 2 : ℝ[X]).degree := by
    calc (C a * X - C b : ℝ[X]).degree
        ≤ max (C a * X).degree (C b).degree := degree_sub_le _ _
      _ < (X ^ 2 : ℝ[X]).degree := by
        rw [degree_X_pow]
        refine max_lt ?_ (lt_of_le_of_lt degree_C_le (by decide))
        calc (C a * X).degree
            ≤ (C a).degree + X.degree := degree_mul_le _ _
          _ ≤ 0 + 1 := add_le_add degree_C_le (by rw [degree_X])
          _ < 2 := by decide
  have hq_eq : (X ^ 2 - C a * X + C b : ℝ[X]) = X ^ 2 - (C a * X - C b) := by ring
  rw [hq_eq]
  exact (monic_X_pow 2).sub_of_left hdeg1

private lemma monic_of_mul_left {p q : ℝ[X]} (hpq : (p * q).Monic) (hp : p.Monic) : q.Monic := by
  have h := hpq.leadingCoeff
  rw [leadingCoeff_mul, hp.leadingCoeff, one_mul] at h
  exact h

private lemma monic_quadratic_factor_of_nonreal_root {f : ℝ[X]} {z : ℂ}
    (hz_root : (f.map (algebraMap ℝ ℂ)).IsRoot z) (hz_im : z.im ≠ 0) :
    (X ^ 2 - C (2 * z.re) * X + C (Complex.normSq z) : ℝ[X]) ∣ f := by
  let q : ℝ[X] := X ^ 2 - C (2 * z.re) * X + C (Complex.normSq z)
  have hq_monic : q.Monic := monic_quadratic (2 * z.re) (Complex.normSq z)
  have hq_map :
      q.map (algebraMap ℝ ℂ) = (X - C z) * (X - C (starRingEnd ℂ z)) := by
    have hsum : (algebraMap ℝ ℂ) (2 * z.re) = z + starRingEnd ℂ z := by
      simp [Complex.add_conj]
    have hprod : (algebraMap ℝ ℂ) (Complex.normSq z) = z * starRingEnd ℂ z := by
      simp [Complex.mul_conj]
    simp only [q, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_C]
    rw [hsum, hprod, map_add, map_mul]
    ring
  have hconj_root : (f.map (algebraMap ℝ ℂ)).IsRoot (starRingEnd ℂ z) := by
    rw [IsRoot, eval_map] at hz_root ⊢
    have hcomp : (starRingEnd ℂ).comp (algebraMap ℝ ℂ) = algebraMap ℝ ℂ := by
      ext x
      simp
    have hev := Polynomial.hom_eval₂ f (algebraMap ℝ ℂ) (starRingEnd ℂ) z
    rw [hcomp, hz_root, map_zero] at hev
    exact hev.symm
  have hne : z ≠ starRingEnd ℂ z := by
    intro heq
    have him := congrArg Complex.im heq
    simp only [Complex.conj_im] at him
    exact hz_im (by linarith)
  have hdvd1 : X - C z ∣ f.map (algebraMap ℝ ℂ) := dvd_iff_isRoot.mpr hz_root
  have hdvd2 : X - C (starRingEnd ℂ z) ∣ f.map (algebraMap ℝ ℂ) := dvd_iff_isRoot.mpr hconj_root
  have hcop : IsCoprime (X - C z) (X - C (starRingEnd ℂ z)) :=
    isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hne))
  have hdvdC : q.map (algebraMap ℝ ℂ) ∣ f.map (algebraMap ℝ ℂ) := by
    rw [hq_map]
    exact hcop.mul_dvd hdvd1 hdvd2
  have hmodC : (f %ₘ q).map (algebraMap ℝ ℂ) = 0 := by
    rw [Polynomial.map_modByMonic (algebraMap ℝ ℂ) hq_monic]
    exact (modByMonic_eq_zero_iff_dvd (hq_monic.map (algebraMap ℝ ℂ))).mpr hdvdC
  have hmod : f %ₘ q = 0 :=
    Polynomial.map_injective (algebraMap ℝ ℂ) Complex.ofReal_injective (by simpa using hmodC)
  exact (modByMonic_eq_zero_iff_dvd hq_monic).mp hmod

private lemma quadratic_no_real_roots {z : ℂ} (hz_im : z.im ≠ 0) :
    (X ^ 2 - C (2 * z.re) * X + C (Complex.normSq z) : ℝ[X]).roots = 0 := by
  rw [Multiset.eq_zero_iff_forall_notMem]
  intro r hr
  have h0 := isRoot_of_mem_roots hr
  simp only [IsRoot, eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C,
    Complex.normSq_apply] at h0
  have hsq : 0 < (r - z.re) ^ 2 + z.im * z.im := by
    have h1 : 0 ≤ (r - z.re) ^ 2 := sq_nonneg _
    have h2 : 0 < z.im * z.im := mul_self_pos.mpr hz_im
    linarith
  nlinarith

/-- **Real-and-conjugate-pair factorization**: every monic real polynomial `f` with `f(0) ≠ 0`
factors as the product of `k` positive real linear factors, `ℓ` negative real linear factors, and
`m` real irreducible quadratic factors `X^2 - 2 Re(z_r) X + |z_r|^2` arising from conjugate pairs
of nonreal complex roots, with `k + ℓ + 2m = deg(f)` and `Z_f(0, ∞) = k`. -/
theorem monic_real_complex_factorization {f : ℝ[X]} (hmon : f.Monic) (h0 : f.eval 0 ≠ 0) :
    ∃ (k ℓ m : ℕ) (posRoots : Fin k → ℝ) (negRoots : Fin ℓ → ℝ) (nonrealRoots : Fin m → ℂ),
      k + ℓ + 2 * m = f.natDegree ∧
      (∀ i, 0 < posRoots i) ∧
      (∀ j, negRoots j < 0) ∧
      (∀ r, (nonrealRoots r).im ≠ 0) ∧
      f = (∏ i : Fin k, (X - C (posRoots i))) *
          (∏ j : Fin ℓ, (X - C (negRoots j))) *
          (∏ r : Fin m, (X ^ 2 - C (2 * (nonrealRoots r).re) * X +
            C (Complex.normSq (nonrealRoots r)))) ∧
      zeroCountPos f = k := by
  generalize hd : f.natDegree = d
  induction d using Nat.strong_induction_on generalizing f with
  | _ d ih =>
    rcases Nat.eq_zero_or_pos d with rfl | hd_pos
    · have hf1 : f = 1 := eq_one_of_monic_natDegree_zero hmon hd
      refine ⟨0, 0, 0, Fin.elim0, Fin.elim0, Fin.elim0, by simp,
        fun i ↦ Fin.elim0 i, fun j ↦ Fin.elim0 j, fun r ↦ Fin.elim0 r, by simp [hf1], ?_⟩
      simp [hf1, zeroCountPos_def]
    · have hdegC : (f.map (algebraMap ℝ ℂ)).degree ≠ 0 := by
        rw [degree_map_eq_of_injective Complex.ofReal_injective, degree_eq_natDegree hmon.ne_zero,
          hd]
        exact Nat.cast_ne_zero.mpr hd_pos.ne'
      obtain ⟨z, hz_root⟩ := IsAlgClosed.exists_root (f.map (algebraMap ℝ ℂ)) hdegC
      by_cases hzim : z.im = 0
      · have hz_real : z = algebraMap ℝ ℂ z.re := Complex.ext rfl (by simp [hzim])
        have hr_root : f.IsRoot z.re := by
          rw [IsRoot, eval_map, hz_real] at hz_root
          have hev := Polynomial.hom_eval₂ f (RingHom.id ℝ) (algebraMap ℝ ℂ) z.re
          simp only [RingHom.comp_id, eval₂_id] at hev
          have hzero : algebraMap ℝ ℂ (f.eval z.re) = 0 := hev.trans hz_root
          exact Complex.ofReal_eq_zero.mp hzero
        obtain ⟨g, hfg⟩ := dvd_iff_isRoot.mpr hr_root
        have hg_monic : g.Monic := monic_of_mul_left (hfg ▸ hmon) (monic_X_sub_C z.re)
        have hdeg_g : g.natDegree = d - 1 := by
          have := congrArg natDegree hfg
          rw [natDegree_mul (X_sub_C_ne_zero z.re) hg_monic.ne_zero, natDegree_X_sub_C, hd] at this
          omega
        have hg0 : g.eval 0 ≠ 0 := by
          intro h0g
          exact h0 (by simp [hfg, h0g])
        have hr_ne : z.re ≠ 0 := by
          intro hr0
          rw [IsRoot, hr0] at hr_root
          exact h0 hr_root
        obtain ⟨k, ℓ, m, posR, negR, nrR, hsum, hpos, hneg, hnr, hg_fac, hzk⟩ :=
          ih (d - 1) (by omega) hg_monic hg0 hdeg_g
        rcases hr_ne.lt_or_gt with hr_neg | hr_pos
        · refine ⟨k, ℓ + 1, m, posR, Fin.cons z.re negR, nrR, by omega, hpos, ?_, hnr, ?_, ?_⟩
          · intro j
            exact Fin.cases hr_neg hneg j
          · rw [hfg, hg_fac, Fin.prod_univ_succ]
            simp only [Fin.cons_zero, Fin.cons_succ]
            ring
          · rw [hfg, zeroCountPos_def,
              roots_mul (mul_ne_zero (X_sub_C_ne_zero z.re) hg_monic.ne_zero), roots_X_sub_C,
              Multiset.countP_add, ← zeroCountPos_def, hzk]
            have hcnt : Multiset.countP (0 < ·) ({z.re} : Multiset ℝ) = 0 := by
              change Multiset.countP (0 < ·) (z.re ::ₘ 0) = 0
              rw [Multiset.countP_cons_of_neg _ (not_lt_of_gt hr_neg), Multiset.countP_zero]
            rw [hcnt, zero_add]
        · refine ⟨k + 1, ℓ, m, Fin.cons z.re posR, negR, nrR, by omega, ?_, hneg, hnr, ?_, ?_⟩
          · intro i
            exact Fin.cases hr_pos hpos i
          · rw [hfg, hg_fac, Fin.prod_univ_succ]
            simp only [Fin.cons_zero, Fin.cons_succ]
            ring
          · rw [hfg, zeroCountPos_def,
              roots_mul (mul_ne_zero (X_sub_C_ne_zero z.re) hg_monic.ne_zero), roots_X_sub_C,
              Multiset.countP_add, ← zeroCountPos_def, hzk]
            have hcnt : Multiset.countP (0 < ·) ({z.re} : Multiset ℝ) = 1 := by
              change Multiset.countP (0 < ·) (z.re ::ₘ 0) = 1
              rw [Multiset.countP_cons_of_pos _ hr_pos, Multiset.countP_zero]
            rw [hcnt, add_comm]
      · let q : ℝ[X] := X ^ 2 - C (2 * z.re) * X + C (Complex.normSq z)
        have hq_dvd : q ∣ f := monic_quadratic_factor_of_nonreal_root hz_root hzim
        obtain ⟨g, hfg⟩ := hq_dvd
        have hq_monic : q.Monic := monic_quadratic (2 * z.re) (Complex.normSq z)
        have hq_deg : q.natDegree = 2 := by
          simp only [q]
          compute_degree!
        have hg_monic : g.Monic := monic_of_mul_left (hfg ▸ hmon) hq_monic
        have hdeg_g : g.natDegree = d - 2 := by
          have := congrArg natDegree hfg
          rw [natDegree_mul hq_monic.ne_zero hg_monic.ne_zero, hq_deg, hd] at this
          omega
        have hd_ge2 : 2 ≤ d := by
          have := congrArg natDegree hfg
          rw [natDegree_mul hq_monic.ne_zero hg_monic.ne_zero, hq_deg, hd] at this
          omega
        have hg0 : g.eval 0 ≠ 0 := by
          intro h0g
          exact h0 (by simp [hfg, h0g])
        obtain ⟨k, ℓ, m, posR, negR, nrR, hsum, hpos, hneg, hnr, hg_fac, hzk⟩ :=
          ih (d - 2) (by omega) hg_monic hg0 hdeg_g
        refine ⟨k, ℓ, m + 1, posR, negR, Fin.cons z nrR, by omega, hpos, hneg, ?_, ?_, ?_⟩
        · intro r
          exact Fin.cases hzim hnr r
        · rw [hfg, hg_fac, Fin.prod_univ_succ]
          simp only [Fin.cons_zero, Fin.cons_succ, q]
          ring
        · rw [hfg, zeroCountPos_def,
            roots_mul (mul_ne_zero hq_monic.ne_zero hg_monic.ne_zero),
            quadratic_no_real_roots hzim, zero_add, ← zeroCountPos_def, hzk]

private lemma theorem_descartes_monic {f : ℝ[X]} (hmon : f.Monic) (h0 : f.eval 0 ≠ 0)
    {n : ℕ} (hn : f.natDegree ≤ n) :
    ∃ ν : ℕ, Even ν ∧ zeroCountPos f + ν = f.derivSignVariations n 0 := by
  obtain ⟨k, ℓ, m, posR, negR, nrR, hsum, hpos, hneg, hnr, hfac, hzk⟩ :=
    monic_real_complex_factorization hmon h0
  let h : ℝ[X] :=
    (∏ j : Fin ℓ, (X - C (negR j))) *
      (∏ r : Fin m, (X ^ 2 - C (2 * (nrR r).re) * X + C (Complex.normSq (nrR r))))
  have hq_monic : ∀ r : Fin m,
      (X ^ 2 - C (2 * (nrR r).re) * X + C (Complex.normSq (nrR r)) : ℝ[X]).Monic :=
    fun r ↦ monic_quadratic (2 * (nrR r).re) (Complex.normSq (nrR r))
  have hh_monic : h.Monic :=
    (monic_prod_of_monic _ _ fun j _ ↦ monic_X_sub_C (negR j)).mul
      (monic_prod_of_monic _ _ fun r _ ↦ hq_monic r)
  have hh_deg : h.natDegree = ℓ + 2 * m := by
    have h1 : (∏ j : Fin ℓ, (X - C (negR j))).natDegree = ℓ := by
      rw [natDegree_prod_of_monic _ _ fun j _ ↦ monic_X_sub_C (negR j)]
      simp
    have h2 :
        (∏ r : Fin m, (X ^ 2 - C (2 * (nrR r).re) * X + C (Complex.normSq (nrR r)))).natDegree =
          2 * m := by
      rw [natDegree_prod_of_monic _ _ fun r _ ↦ hq_monic r]
      have hterm : ∀ r : Fin m,
          (X ^ 2 - C (2 * (nrR r).re) * X + C (Complex.normSq (nrR r)) : ℝ[X]).natDegree = 2 := by
        intro r
        compute_degree!
      rw [Finset.sum_congr rfl fun r _ ↦ hterm r]
      simp [mul_comm]
    rw [natDegree_mul (monic_prod_of_monic _ _ fun j _ ↦ monic_X_sub_C (negR j)).ne_zero
      (monic_prod_of_monic _ _ fun r _ ↦ hq_monic r).ne_zero, h1, h2]
  have hh0_pos : 0 < h.eval 0 := by
    simp only [h, eval_mul, eval_prod, eval_sub, eval_add, eval_pow, eval_X, eval_C]
    refine mul_pos (Finset.prod_pos fun j _ ↦ ?_) (Finset.prod_pos fun r _ ↦ ?_)
    · linarith [hneg j]
    · simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero, zero_add]
      exact Complex.normSq_pos.mpr fun hz0 ↦ hnr r (by rw [hz0]; rfl)
  have hVh_even : Even (h.derivSignVariations n 0) := by
    rw [Polynomial.derivSignVariations_eq_of_natDegree_le le_rfl (by omega) 0,
      derivSignVariations_eq_taylor_coeff_list, Polynomial.taylor_zero]
    have hlist :
        (List.range (h.natDegree + 1)).map h.coeff =
          List.ofFn fun i : Fin (h.natDegree + 1) ↦ h.coeff i.val := by
      refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
      simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    have hlead : h.coeff h.natDegree = 1 := by
      rw [coeff_natDegree, hh_monic.leadingCoeff]
    rw [hlist]
    refine signVariations_even_of_same_endpoint_sign _ ?_ ?_ ?_
    · simpa [coeff_zero_eq_eval_zero] using hh0_pos.ne'
    · simp [Fin.val_last, hlead]
    · simp only [Fin.val_zero, coeff_zero_eq_eval_zero, Fin.val_last, hlead,
        sign_pos hh0_pos, sign_pos zero_lt_one]
  have hf_eq : f = h * ∏ i : Fin k, (X - C (posR i)) := by
    rw [hfac]
    simp only [h]
    ring
  obtain ⟨νf, hνf, hstep⟩ := lemma_descartes_iterated hh0_pos.ne' posR hpos (n := n) (by omega)
  refine ⟨h.derivSignVariations n 0 + νf, hVh_even.add hνf, ?_⟩
  rw [hzk, hf_eq, hstep]
  omega

/-- **Descartes's rule of signs (`ℕ` additive form)**: for every real polynomial `f` with
`f(0) ≠ 0` and `n ≥ f.natDegree`, there exists a nonnegative even integer `ν` such that
`Z_f(0, ∞) + ν = V_f^{(n)}(0)`. -/
theorem theorem_descartes_nat {f : ℝ[X]} (h0 : f.eval 0 ≠ 0) {n : ℕ} (hn : f.natDegree ≤ n) :
    ∃ ν : ℕ, Even ν ∧ zeroCountPos f + ν = f.derivSignVariations n 0 := by
  have hf_ne : f ≠ 0 := fun hzero ↦ h0 (by simp [hzero])
  have hlc : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hf_ne
  let f₁ : ℝ[X] := C f.leadingCoeff⁻¹ * f
  have hf₁_monic : f₁.Monic := by
    rw [Monic, leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ hlc]
  have hf₁_0 : f₁.eval 0 ≠ 0 := by
    simp only [f₁, eval_mul, eval_C]
    exact mul_ne_zero (inv_ne_zero hlc) h0
  have hf₁_deg : f₁.natDegree = f.natDegree := natDegree_C_mul (inv_ne_zero hlc)
  obtain ⟨ν, hν, hEq⟩ := theorem_descartes_monic hf₁_monic hf₁_0 (hf₁_deg.le.trans hn)
  rw [zeroCountPos_C_mul f (inv_ne_zero hlc),
    Polynomial.derivSignVariations_C_mul f (inv_ne_zero hlc)] at hEq
  exact ⟨ν, hν, hEq⟩

/-- **Descartes's rule of signs (`ℤ` subtraction form)**: for every real polynomial `f` with
`f(0) ≠ 0` and `n ≥ f.natDegree`, there exists a nonnegative even integer `ν` such that
`Z_f(0, ∞) = V_f^{(n)}(0) - ν`. -/
theorem theorem_descartes {f : ℝ[X]} (h0 : f.eval 0 ≠ 0) {n : ℕ} (hn : f.natDegree ≤ n) :
    ∃ ν : ℕ, Even ν ∧ (zeroCountPos f : ℤ) = (f.derivSignVariations n 0 : ℤ) - (ν : ℤ) := by
  obtain ⟨ν, hν, hEq⟩ := theorem_descartes_nat h0 hn
  exact ⟨ν, hν, by omega⟩

/-- **Descartes's rule of signs for arbitrary real polynomials** (dropping `f(0) ≠ 0` via the
factorization `f(x) = x^μ ℓ(x)`): for every `f : ℝ[X]` and `n ≥ f.natDegree`, there exists a
nonnegative even integer `ν` such that `Z_f(0, ∞) + ν = V_f^{(n)}(0)`. -/
theorem theorem_descartes_all (f : ℝ[X]) {n : ℕ} (hn : f.natDegree ≤ n) :
    ∃ ν : ℕ, Even ν ∧ zeroCountPos f + ν = f.derivSignVariations n 0 := by
  by_cases hf : f = 0
  · subst hf
    exact ⟨0, Even.zero, by simp⟩
  obtain ⟨ℓ, _, hdeg, hℓ0, _, hpos, _, hvar⟩ := exists_X_pow_mul_eval_zero_ne_zero hf
  obtain ⟨ν, hν, hEq⟩ := theorem_descartes_nat hℓ0 (by omega : ℓ.natDegree ≤ n)
  rw [Polynomial.derivSignVariations_zero_eq_signVariations (by omega : ℓ.natDegree ≤ n)] at hEq
  rw [Polynomial.derivSignVariations_zero_eq_signVariations hn, hpos, hvar]
  exact ⟨ν, hν, hEq⟩

end Papers.arxiv_2205_04249
