module
/- Source paper attribution (adapted work):
   Adapted from: Xavier Buff and Sarah Koch, "Totally real points in the Mandelbrot set",
   arXiv:2211.15725 (v1), https://arxiv.org/abs/2211.15725v1.
   Copyright (c) 2022 Xavier Buff, Sarah Koch, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (CC BY 4.0
   Section 5). Modifications: AI-generated Lean 4 formalization adapted from the source preprint;
   no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2211_15725.TotallyReal

import PaperLib.NumberTheory.Polynomial.KroneckerPolynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# Kronecker--Joukowski Unit-Circle Trace Classification

This module establishes the Kronecker--Joukowski unit-circle trace classification on `[-2, 1)` and
`[-2, 0]` used in Xavier Buff and Sarah Koch, *"Totally real points in the Mandelbrot set"*
(`arXiv:2211.15725v1`), building on `Papers.arxiv_2211_15725.TotallyReal` and
`PaperLib.NumberTheory.KroneckerPolynomial.Basic` under standard Lean axioms:

- **Cosine trace identities**: `two_mul_cos_two_pi_div_five` and `two_mul_cos_four_pi_div_five`.
- **Classification on `[-2, 1)` (`totallyreal.tex:254-264`)**:
  `eq_of_isTotallyRealElem_and_isIntegral_and_rootSet_mem_Ico_neg_two_one` and
  `eq_cos_of_isTotallyRealElem_and_rootSet_mem_Ico`.
- **Classification on `[-2, 0]` (`totallyreal.tex:220-228`)**:
  `eq_of_isTotallyRealElem_and_isIntegral_and_rootSet_mem_Icc_neg_two_zero`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2211_15725

open Polynomial

/-! ### Trigonometric Trace Identities at Multiples of $2\pi / 5$ -/

section CosineTraces

/-- Explicit radical evaluation $2 \cos(2\pi / 5) = (\sqrt{5} - 1) / 2$. -/
theorem two_mul_cos_two_pi_div_five :
    2 * Real.cos (2 * Real.pi / 5) = (Real.sqrt 5 - 1) / 2 := by
  have hangle : 2 * Real.pi / 5 = 2 * (Real.pi / 5) := by ring
  rw [hangle, Real.cos_two_mul, Real.cos_pi_div_five]
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  linear_combination h5 / 4

/-- Explicit radical evaluation $2 \cos(4\pi / 5) = (-\sqrt{5} - 1) / 2$. -/
theorem two_mul_cos_four_pi_div_five :
    2 * Real.cos (4 * Real.pi / 5) = (-Real.sqrt 5 - 1) / 2 := by
  have hangle : 4 * Real.pi / 5 = Real.pi - Real.pi / 5 := by ring
  rw [hangle, Real.cos_pi_sub, Real.cos_pi_div_five]
  ring

end CosineTraces

/-! ### Kronecker--Joukowski Unit-Circle Trace Classification -/

section KroneckerJoukowski

private lemma ringHom_aeval_rat_eq {F R S : Type*} [Ring R] [Ring S] [Algebra ℚ R] [Algebra ℚ S]
    [FunLike F R S] [RingHomClass F R S] (φ : F) (p : ℚ[X]) (x : R) :
    p.aeval (φ x) = φ (p.aeval x) := by
  let ψ : R →+* S := RingHomClass.toRingHom φ
  have hcomp : ψ.comp (algebraMap ℚ R) = algebraMap ℚ S := Subsingleton.elim _ _
  change p.aeval (ψ x) = ψ (p.aeval x)
  rw [aeval_def, aeval_def, ← hcomp, ← hom_eval₂]

private lemma monic_X_sq_add_C_mul_X_add_C {F : Type*} [CommRing F] (a b : F) :
    (X ^ 2 + C a * X + C b : F[X]).Monic := by
  rw [add_assoc]
  exact monic_X_pow_add (by compute_degree!)

private lemma irreducible_quadratic_rat_of_forall_eval_ne_zero {a b : ℚ}
    (hnoroot : ∀ q : ℚ, q ^ 2 + a * q + b ≠ 0) :
    Irreducible (X ^ 2 + C a * X + C b : ℚ[X]) := by
  set P : ℚ[X] := X ^ 2 + C a * X + C b
  have hmon : P.Monic := monic_X_sq_add_C_mul_X_add_C a b
  have hdeg : P.natDegree = 2 := by dsimp [P]; compute_degree!
  refine Irreducible.mk (fun hu ↦ by have := natDegree_eq_zero_of_isUnit hu; omega)
    fun f g hfg ↦ ?_
  by_contra! hnot
  obtain ⟨hfu, hgu⟩ := hnot
  have hf0 : f ≠ 0 := left_ne_zero_of_mul (hfg ▸ hmon.ne_zero)
  have hg0 : g ≠ 0 := right_ne_zero_of_mul (hfg ▸ hmon.ne_zero)
  have hsum : f.natDegree + g.natDegree = 2 := by rw [← natDegree_mul hf0 hg0, ← hfg, hdeg]
  have hf_pos : 0 < f.natDegree := Nat.pos_of_ne_zero fun h0 ↦
    hfu (isUnit_iff_degree_eq_zero.mpr (degree_eq_iff_natDegree_eq hf0 |>.mpr h0))
  have hg_pos : 0 < g.natDegree := Nat.pos_of_ne_zero fun h0 ↦
    hgu (isUnit_iff_degree_eq_zero.mpr (degree_eq_iff_natDegree_eq hg0 |>.mpr h0))
  have hf1 : f.natDegree = 1 := by omega
  have hc1 : f.coeff 1 ≠ 0 := by rw [← hf1]; exact leadingCoeff_ne_zero.mpr hf0
  let q : ℚ := -f.coeff 0 / f.coeff 1
  have hfeval : f.eval q = 0 := by
    rw [eq_X_add_C_of_natDegree_le_one hf1.le]
    simp [q]
    field_simp [hc1]
    ring
  have hPeval : P.eval q = 0 := by rw [hfg, eval_mul, hfeval, zero_mul]
  exact hnoroot q (by simpa [P] using hPeval)

private lemma norm_eq_one_and_two_mul_re_eq_of_joukowski {z : ℂ} {r : ℝ}
    (hr : r ∈ Set.Icc (-2 : ℝ) 2) (hz : z ^ 2 - (r : ℂ) * z + 1 = 0) :
    ‖z‖ = 1 ∧ 2 * z.re = r := by
  rcases hr with ⟨hr_lo, hr_hi⟩
  have him : z.im * (2 * z.re - r) = 0 := by
    have h := congrArg Complex.im hz
    simp only [sq, Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.one_im, Complex.zero_im] at h
    linarith
  have hre : z.re ^ 2 - z.im ^ 2 - r * z.re + 1 = 0 := by
    have h := congrArg Complex.re hz
    simp only [sq, Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.one_re, Complex.zero_re] at h
    linarith
  have hboth : z.re ^ 2 + z.im ^ 2 = 1 ∧ 2 * z.re = r := by
    rcases mul_eq_zero.mp him with hz_im | h2re
    · rw [hz_im] at hre ⊢
      rcases le_or_gt 0 z.re with hnonneg | hneg
      · have hsq : 0 ≤ (z.re - 1) ^ 2 := sq_nonneg _
        have hmul : 0 ≤ (2 - r) * z.re := mul_nonneg (by linarith) hnonneg
        have hz1 : z.re = 1 := by nlinarith
        rw [hz1] at hre ⊢
        exact ⟨by norm_num, by linarith⟩
      · have hsq : 0 ≤ (z.re + 1) ^ 2 := sq_nonneg _
        have hmul : (r + 2) * z.re ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hneg.le
        have hz1 : z.re = -1 := by nlinarith
        rw [hz1] at hre ⊢
        exact ⟨by norm_num, by linarith⟩
    · have hr_eq : r = 2 * z.re := by linarith
      rw [hr_eq] at hre
      exact ⟨by linarith, hr_eq.symm⟩
  refine ⟨?_, hboth.2⟩
  have hnsq : Complex.normSq z = 1 := by
    rw [Complex.normSq_apply]
    linarith [hboth.1]
  rw [Complex.norm_def, hnsq, Real.sqrt_one]

private lemma eq_of_isTotallyRealElem_and_isIntegral_and_re_mem_Ico
    {b : algebraicClosure ℚ ℂ} (hb_real : IsTotallyRealElem b) (hb_int : IsIntegral ℤ (b : ℂ))
    (hb_re : ∀ z ∈ (minpoly ℚ b).rootSet ℂ, z.re ∈ Set.Ico (-2 : ℝ) 1) :
    (b : ℂ) = -2 ∨ (b : ℂ) = -1 ∨ (b : ℂ) = 0 ∨
      (b : ℂ) = (((Real.sqrt 5 - 1) / 2 : ℝ) : ℂ) ∨
      (b : ℂ) = (((-Real.sqrt 5 - 1) / 2 : ℝ) : ℂ) := by
  let Q : ℂ[X] := X ^ 2 - C (b : ℂ) * X + 1
  have hQ_deg : Q.degree ≠ 0 := by
    have hnd : Q.natDegree = 2 := by
      dsimp [Q]
      compute_degree!
    rw [degree_eq_natDegree (by intro h0; rw [h0, natDegree_zero] at hnd; omega), hnd]
    decide
  obtain ⟨a, ha_root⟩ := IsAlgClosed.exists_root Q hQ_deg
  have ha_quad : a ^ 2 - (b : ℂ) * a + 1 = 0 := by
    simpa [Q, IsRoot.def] using ha_root
  have ha_ne : a ≠ 0 := by
    intro h0
    rw [h0] at ha_quad
    norm_num at ha_quad
  have ha_int : IsIntegral ℤ a := by
    let b_int : integralClosure ℤ ℂ := ⟨(b : ℂ), hb_int⟩
    let P_a : (integralClosure ℤ ℂ)[X] := X ^ 2 - C b_int * X + 1
    have hP_mon : P_a.Monic := by
      dsimp [P_a]
      rw [sub_eq_add_neg, add_assoc]
      refine monic_X_pow_add ?_
      compute_degree!
    have hP_aeval : P_a.aeval a = 0 := by
      simpa [P_a, b_int] using ha_quad
    exact isIntegral_trans (R := ℤ) (A := integralClosure ℤ ℂ) a ⟨P_a, hP_mon, hP_aeval⟩
  let a_alg : algebraicClosure ℚ ℂ := ⟨a, mem_algebraicClosure_iff'.mpr ha_int.tower_top⟩
  have hmin_a_eq : minpoly ℚ a = (minpoly ℤ a).map (algebraMap ℤ ℚ) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' ℚ ha_int
  have ha_conj : ∀ a' : ℂ, a' ∈ (minpoly ℚ a_alg).rootSet ℂ → ‖a'‖ = 1 ∧ a'.re < 1 / 2 := by
    intro a' ha'
    obtain ⟨σ, hσ⟩ := exists_ringEquiv_complex_of_mem_rootSet a_alg ha'
    have hσa : σ a = a' := hσ
    let b' : ℂ := σ (b : ℂ)
    have hb'_mem : b' ∈ (minpoly ℚ b).rootSet ℂ := by
      rw [mem_rootSet]
      refine ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral b), ?_⟩
      dsimp [b']
      rw [ringHom_aeval_rat_eq σ (minpoly ℚ b) (b : ℂ),
        ← minpoly_rat_coe_algebraicClosure b, minpoly.aeval ℚ (b : ℂ), map_zero]
    have hb'_im : b'.im = 0 := by
      rw [← minpoly_rat_coe_algebraicClosure b] at hb'_mem
      exact (isTotallyRealElem_iff_forall_mem_rootSet_im_eq_zero b).mp hb_real b' hb'_mem
    have hb'_coe : (b'.re : ℂ) = b' := Complex.ext rfl hb'_im.symm
    have hb'_ico : b'.re ∈ Set.Ico (-2 : ℝ) 1 := hb_re b' hb'_mem
    have hb'_icc : b'.re ∈ Set.Icc (-2 : ℝ) 2 := ⟨hb'_ico.1, by linarith [hb'_ico.2]⟩
    have ha'_quad : a' ^ 2 - (b'.re : ℂ) * a' + 1 = 0 := by
      rw [hb'_coe]
      have hmap := congrArg σ ha_quad
      rw [map_add, map_sub, map_pow, map_mul, map_one, map_zero, hσa] at hmap
      exact hmap
    obtain ⟨hnorm, h2re⟩ := norm_eq_one_and_two_mul_re_eq_of_joukowski hb'_icc ha'_quad
    exact ⟨hnorm, by linarith [hb'_ico.2]⟩
  have hKron : PaperLib.Polynomial.IsKronecker (minpoly ℤ a) := by
    rw [PaperLib.Polynomial.isKronecker_def]
    refine ⟨minpoly.monic ha_int, fun a' ha' ↦ ?_⟩
    have ha'_mem : a' ∈ (minpoly ℚ a_alg).rootSet ℂ := by
      rw [mem_rootSet, ← minpoly_rat_coe_algebraicClosure a_alg]
      refine ⟨minpoly.ne_zero ha_int.tower_top, ?_⟩
      change (minpoly ℚ a).aeval a' = 0
      rw [hmin_a_eq, aeval_def, eval₂_map, ← IsScalarTower.algebraMap_eq ℤ ℚ ℂ, ← aeval_def]
      exact ha'
    exact (ha_conj a' ha'_mem).1.le
  obtain ⟨n, hn, hprim⟩ := hKron.isPrimitiveRoot_of_aeval_eq_zero (minpoly.aeval ℤ a) ha_ne
  have hmin_cyc : minpoly ℚ a_alg = cyclotomic n ℚ := by
    have : NeZero (n : ℚ) := ⟨Nat.cast_ne_zero.mpr hn.ne'⟩
    rw [← minpoly_rat_coe_algebraicClosure]
    exact (hprim.minpoly_eq_cyclotomic_of_irreducible (cyclotomic.irreducible_rat hn)).symm
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / n)
  have hζ_prim : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n hn.ne'
  have hζ_mem : ζ ∈ (minpoly ℚ a_alg).rootSet ℂ := by
    rw [hmin_cyc, mem_rootSet]
    refine ⟨(cyclotomic.monic n ℚ).ne_zero, ?_⟩
    rw [aeval_def, eval₂_eq_eval_map, map_cyclotomic]
    exact hζ_prim.isRoot_cyclotomic hn
  have hcos_lt : Real.cos (2 * Real.pi / n) < 1 / 2 := by
    have hlt := (ha_conj ζ hζ_mem).2
    have hζ_re : ζ.re = Real.cos (2 * Real.pi / n) := by
      dsimp [ζ]
      rw [show (2 * Real.pi * Complex.I / n : ℂ) = ((2 * Real.pi / n : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.exp_ofReal_mul_I_re]
    rwa [hζ_re] at hlt
  have hn_ne_one : n ≠ 1 := by
    rintro rfl
    simp [Real.cos_two_pi] at hcos_lt
    linarith
  have hn_lt_six : n < 6 := by
    by_contra! hge
    have hn_real : (6 : ℝ) ≤ n := by exact_mod_cast hge
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have hangle_le : 2 * Real.pi / n ≤ Real.pi / 3 := by
      calc 2 * Real.pi / n ≤ 2 * Real.pi / 6 :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hn_real
        _ = Real.pi / 3 := by ring
    have hcos_ge : 1 / 2 ≤ Real.cos (2 * Real.pi / n) := by
      rw [← Real.cos_pi_div_three]
      exact Real.strictAntiOn_cos.antitoneOn
        ⟨by positivity, by linarith⟩ ⟨by positivity, by linarith⟩ hangle_le
    linarith
  have hn_cases : n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
  rcases hn_cases with rfl | rfl | rfl | rfl
  · left
    have ha_sq : a ^ 2 = 1 := hprim.pow_eq_one
    have ha_ne1 : a ≠ 1 := hprim.ne_one (by decide)
    have ha_eq : a = -1 := by
      have hfac : (a - 1) * (a + 1) = 0 := by linear_combination ha_sq
      rcases mul_eq_zero.mp hfac with h1 | h2
      · exact False.elim (ha_ne1 (sub_eq_zero.mp h1))
      · linear_combination h2
    rw [ha_eq] at ha_quad
    linear_combination ha_quad
  · right; left
    have hsum := hprim.geom_sum_eq_zero (by decide)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one] at hsum
    have hbmul : ((b : ℂ) + 1) * a = 0 := by linear_combination hsum - ha_quad
    rcases mul_eq_zero.mp hbmul with hb1 | ha0
    · linear_combination hb1
    · exact False.elim (ha_ne ha0)
  · right; right; left
    have ha4 : a ^ 4 = 1 := hprim.pow_eq_one
    have ha2_ne : a ^ 2 ≠ 1 := hprim.pow_ne_one_of_pos_of_lt (by decide) (by decide)
    have ha2 : a ^ 2 + 1 = 0 := by
      have hfac : (a ^ 2 - 1) * (a ^ 2 + 1) = 0 := by linear_combination ha4
      rcases mul_eq_zero.mp hfac with h1 | h2
      · exact False.elim (ha2_ne (sub_eq_zero.mp h1))
      · exact h2
    have hbmul : (b : ℂ) * a = 0 := by linear_combination ha2 - ha_quad
    exact (mul_eq_zero.mp hbmul).resolve_right ha_ne
  · right; right; right
    have hsum := hprim.geom_sum_eq_zero (by decide)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one] at hsum
    have hb_quad_mul : ((b : ℂ) ^ 2 + (b : ℂ) - 1) * a ^ 2 = 0 := by
      linear_combination hsum - (a ^ 2 + a + 1 + (b : ℂ) * a) * ha_quad
    have hb_quad : (b : ℂ) ^ 2 + (b : ℂ) - 1 = 0 :=
      (mul_eq_zero.mp hb_quad_mul).resolve_right (pow_ne_zero 2 ha_ne)
    have h5 : ((Real.sqrt 5 : ℝ) : ℂ) ^ 2 = 5 := by
      norm_cast
      exact Real.sq_sqrt (by norm_num)
    have hfac :
        ((b : ℂ) - (((Real.sqrt 5 - 1) / 2 : ℝ) : ℂ)) *
          ((b : ℂ) - (((-Real.sqrt 5 - 1) / 2 : ℝ) : ℂ)) = 0 := by
      push_cast
      linear_combination hb_quad - h5 / 4
    rcases mul_eq_zero.mp hfac with hpos | hneg
    · left; exact sub_eq_zero.mp hpos
    · right; exact sub_eq_zero.mp hneg

/-- **Kronecker--Joukowski trace classification on $[-2, 1)$**: if $b \in \overline{\mathbb{Q}}$
is totally real, $(b : \mathbb{C})$ is an algebraic integer, and all complex roots of
$\mathrm{minpoly}_{\mathbb{Q}}(b)$ lie in $[-2, 1)$, then
$(b : \mathbb{C}) \in \{-2, -1, 0, (\sqrt{5} - 1) / 2, (-\sqrt{5} - 1) / 2\}$. -/
theorem eq_of_isTotallyRealElem_and_isIntegral_and_rootSet_mem_Ico_neg_two_one
    {b : algebraicClosure ℚ ℂ} (hb_real : IsTotallyRealElem b) (hb_int : IsIntegral ℤ (b : ℂ))
    (hb_roots : ∀ z ∈ (minpoly ℚ b).rootSet ℂ, ∃ r ∈ Set.Ico (-2 : ℝ) 1, (r : ℂ) = z) :
    (b : ℂ) = -2 ∨ (b : ℂ) = -1 ∨ (b : ℂ) = 0 ∨
      (b : ℂ) = (((Real.sqrt 5 - 1) / 2 : ℝ) : ℂ) ∨
      (b : ℂ) = (((-Real.sqrt 5 - 1) / 2 : ℝ) : ℂ) := by
  refine eq_of_isTotallyRealElem_and_isIntegral_and_re_mem_Ico hb_real hb_int fun z hz ↦ ?_
  obtain ⟨r, hr, hrz⟩ := hb_roots z hz
  simpa [← hrz] using hr

/-- Cosine-trace formulation of the $[-2, 1)$ Kronecker--Joukowski classification:
$(b : \mathbb{C}) \in \{-2, -1, 0, 2 \cos(2\pi / 5), 2 \cos(4\pi / 5)\}$. -/
theorem eq_cos_of_isTotallyRealElem_and_rootSet_mem_Ico
    {b : algebraicClosure ℚ ℂ} (hb_real : IsTotallyRealElem b) (hb_int : IsIntegral ℤ (b : ℂ))
    (hb_roots : ∀ z ∈ (minpoly ℚ b).rootSet ℂ, ∃ r ∈ Set.Ico (-2 : ℝ) 1, (r : ℂ) = z) :
    (b : ℂ) = -2 ∨ (b : ℂ) = -1 ∨ (b : ℂ) = 0 ∨
      (b : ℂ) = ((2 * Real.cos (2 * Real.pi / 5) : ℝ) : ℂ) ∨
      (b : ℂ) = ((2 * Real.cos (4 * Real.pi / 5) : ℝ) : ℂ) := by
  rw [two_mul_cos_two_pi_div_five, two_mul_cos_four_pi_div_five]
  exact eq_of_isTotallyRealElem_and_isIntegral_and_rootSet_mem_Ico_neg_two_one
    hb_real hb_int hb_roots

private lemma sqrt_five_gt_two : (2 : ℝ) < Real.sqrt 5 := by
  rw [Real.lt_sqrt (by norm_num)]
  norm_num

private lemma irreducible_golden_poly : Irreducible (X ^ 2 + C 1 * X + C (-1 : ℚ) : ℚ[X]) := by
  have hirr : Irrational (Real.sqrt 5) := Nat.Prime.irrational_sqrt (by decide : Nat.Prime 5)
  refine irreducible_quadratic_rat_of_forall_eval_ne_zero fun q hq ↦ ?_
  have hqr : (q : ℝ) ^ 2 + 1 * (q : ℝ) + (-1 : ℝ) = 0 := by
    have hc := congrArg (Rat.cast (K := ℝ)) hq
    push_cast at hc
    exact hc
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hfac : ((q : ℝ) - (Real.sqrt 5 - 1) / 2) * ((q : ℝ) - (-Real.sqrt 5 - 1) / 2) = 0 := by
    linear_combination hqr - h5 / 4
  rcases mul_eq_zero.mp hfac with hpos | hneg
  · exact hirr.ne_rat (2 * q + 1) (by push_cast; linarith)
  · exact hirr.ne_rat (-2 * q - 1) (by push_cast; linarith)

/-- **Kronecker--Joukowski trace classification on $[-2, 0]$**: if $b \in \overline{\mathbb{Q}}$
is totally real, $(b : \mathbb{C})$ is an algebraic integer, and all complex roots of
$\mathrm{minpoly}_{\mathbb{Q}}(b)$ lie in $[-2, 0]$, then $b \in \{-2, -1, 0\}$. -/
theorem eq_of_isTotallyRealElem_and_isIntegral_and_rootSet_mem_Icc_neg_two_zero
    {b : algebraicClosure ℚ ℂ} (hb_real : IsTotallyRealElem b) (hb_int : IsIntegral ℤ (b : ℂ))
    (hb_roots : ∀ z ∈ (minpoly ℚ b).rootSet ℂ, ∃ r ∈ Set.Icc (-2 : ℝ) 0, (r : ℂ) = z) :
    b = -2 ∨ b = -1 ∨ b = 0 := by
  have hb_ico : ∀ z ∈ (minpoly ℚ b).rootSet ℂ, ∃ r ∈ Set.Ico (-2 : ℝ) 1, (r : ℂ) = z := by
    intro z hz
    obtain ⟨r, hr, hrz⟩ := hb_roots z hz
    exact ⟨r, ⟨hr.1, by linarith [hr.2]⟩, hrz⟩
  rcases eq_of_isTotallyRealElem_and_isIntegral_and_rootSet_mem_Ico_neg_two_one
      hb_real hb_int hb_ico with h2 | h1 | h0 | hpos5 | hneg5
  · left; exact Subtype.ext (by rw [h2]; push_cast; rfl)
  · right; left; exact Subtype.ext (by simp [h1])
  · right; right; exact Subtype.ext (by simp [h0])
  · exfalso
    obtain ⟨r, hr, hrb⟩ := hb_roots (b : ℂ) (self_mem_rootSet_minpoly_complex b)
    have hre : r = (Real.sqrt 5 - 1) / 2 := by
      have h := congrArg Complex.re (hrb.trans hpos5)
      simpa using h
    linarith [hr.2, sqrt_five_gt_two]
  · exfalso
    let P : ℚ[X] := X ^ 2 + C 1 * X + C (-1 : ℚ)
    have h5 : ((Real.sqrt 5 : ℝ) : ℂ) ^ 2 = 5 := by
      norm_cast
      exact Real.sq_sqrt (by norm_num)
    have hb_aeval : P.aeval (b : ℂ) = 0 := by
      rw [hneg5]
      simp only [P, map_add, map_mul, map_pow, aeval_X, aeval_C, eq_ratCast]
      push_cast
      linear_combination h5 / 4
    have hmin_b : minpoly ℚ b = P := by
      rw [← minpoly_rat_coe_algebraicClosure]
      exact (minpoly.eq_of_irreducible_of_monic irreducible_golden_poly hb_aeval
        (monic_X_sq_add_C_mul_X_add_C _ _)).symm
    let w : ℂ := (((Real.sqrt 5 - 1) / 2 : ℝ) : ℂ)
    have hw_mem : w ∈ (minpoly ℚ b).rootSet ℂ := by
      rw [hmin_b, mem_rootSet]
      refine ⟨(monic_X_sq_add_C_mul_X_add_C _ _).ne_zero, ?_⟩
      simp only [P, w, map_add, map_mul, map_pow, aeval_X, aeval_C, eq_ratCast]
      push_cast
      linear_combination h5 / 4
    obtain ⟨r, hr, hrw⟩ := hb_roots w hw_mem
    have hre : r = (Real.sqrt 5 - 1) / 2 := by
      have h := congrArg Complex.re hrw
      simpa [w] using h
    linarith [hr.2, sqrt_five_gt_two]

end KroneckerJoukowski

end Papers.arxiv_2211_15725
