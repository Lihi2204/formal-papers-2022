module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dragan Stankov, "The number of
   nonunimodular roots of a reciprocal polynomial", arXiv:2203.07710,
   https://arxiv.org/abs/2203.07710. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.AlgebraicIntegers.PisotSalem
public import Papers.arxiv_2203_07710.Defs

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic
import Papers.arxiv_2203_07710.LimitTheorem

/-!
# Example 2 and Theorem 2.3: Salem Polynomial Family with Limit Ratio Approaching Zero

This module formalizes Example 2 (`ExmLimit0`) and Theorem 2.3 (`ThmLimit0`) of Stankov
(`arXiv:2203.07710`, `LimitRatio.tex:359-393`). Starting from the quartic Salem polynomial
$S_1(x) = x^4 - x^3 - x^2 - x + 1$ with Salem root $\gamma > 1$ and unimodular root $\theta$,
we construct the integer coefficients $b_{j,m}$ of the power-root polynomials $S_m(x)$
satisfying eqs. (9)--(10), establish the envelope factorization and discriminant divergence
$b_{1,m}^2 - 4 b_{2,m} \to +\infty$, and prove that the limit ratio $LC(T_{2n+8, m})$ of the
family $T_{2n+8, m}(x)$ is strictly positive for all $m$ and converges to $0$ as $m \to \infty$
(`thm_limit_zero`).
-/

public section

namespace Papers.arxiv_2203_07710

open Polynomial Complex Real Finset Filter MeasureTheory
open scoped Topology BigOperators

/-! ### The Quartic Salem Polynomial $S_1(x) = x^4 - x^3 - x^2 - x + 1$ -/

/-- The quartic Salem polynomial $S_1(x) = x^4 - x^3 - x^2 - x + 1$ (`LimitRatio.tex:359`). -/
noncomputable def salemPoly1 : ℤ[X] :=
  X ^ 4 - X ^ 3 - X ^ 2 - X + 1

/-- Unfolding lemma for `salemPoly1`. -/
theorem salemPoly1_eq : salemPoly1 = X ^ 4 - X ^ 3 - X ^ 2 - X + 1 := by
  unfold salemPoly1; rfl

/-- The positive reciprocal trace $y_1 = (1 + \sqrt{13})/2 = \gamma + \gamma^{-1} > 2$. -/
noncomputable def salemTracePos : ℝ :=
  (1 + Real.sqrt 13) / 2

/-- The negative reciprocal trace $y_2 = (1 - \sqrt{13})/2 = \theta + \bar{\theta} \in (-2, 2)$. -/
noncomputable def salemTraceNeg : ℝ :=
  (1 - Real.sqrt 13) / 2

/-- The Salem root $\gamma > 1$ of $S_1(x) = x^4 - x^3 - x^2 - x + 1$. -/
noncomputable def salemGamma : ℝ :=
  (salemTracePos + Real.sqrt (salemTracePos ^ 2 - 4)) / 2

/-- The upper unimodular complex root $\theta$ of $S_1(x) = x^4 - x^3 - x^2 - x + 1$. -/
noncomputable def salemTheta : ℂ :=
  ⟨salemTraceNeg / 2, Real.sqrt (1 - (salemTraceNeg / 2) ^ 2)⟩

/-- Unfolding lemma for `salemTracePos`. -/
theorem salemTracePos_eq : salemTracePos = (1 + Real.sqrt 13) / 2 := by
  unfold salemTracePos; rfl

/-- Unfolding lemma for `salemTraceNeg`. -/
theorem salemTraceNeg_eq : salemTraceNeg = (1 - Real.sqrt 13) / 2 := by
  unfold salemTraceNeg; rfl

/-- Unfolding lemma for `salemGamma`. -/
theorem salemGamma_eq :
    salemGamma = (salemTracePos + Real.sqrt (salemTracePos ^ 2 - 4)) / 2 := by
  unfold salemGamma; rfl

/-- Unfolding lemma for `salemTheta`. -/
theorem salemTheta_eq :
    salemTheta = ⟨salemTraceNeg / 2, Real.sqrt (1 - (salemTraceNeg / 2) ^ 2)⟩ := by
  unfold salemTheta; rfl

private lemma three_lt_sqrt_13 : (3 : ℝ) < Real.sqrt 13 := by
  have h : Real.sqrt (3 ^ 2) < Real.sqrt 13 :=
    Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)] using h

private lemma sqrt_13_lt_four : Real.sqrt 13 < (4 : ℝ) := by
  have h : Real.sqrt 13 < Real.sqrt (4 ^ 2) :=
    Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)] using h

private lemma salemTracePos_gt_two : 2 < salemTracePos := by
  rw [salemTracePos_eq]; linarith [three_lt_sqrt_13]

private lemma salemTracePos_sq : salemTracePos ^ 2 = salemTracePos + 3 := by
  rw [salemTracePos_eq]
  have hsq : Real.sqrt 13 ^ 2 = 13 := Real.sq_sqrt (by norm_num)
  nlinarith

private lemma salemTraceNeg_sq : salemTraceNeg ^ 2 = salemTraceNeg + 3 := by
  rw [salemTraceNeg_eq]
  have hsq : Real.sqrt 13 ^ 2 = 13 := Real.sq_sqrt (by norm_num)
  nlinarith

private lemma salemTracePos_add_neg : salemTracePos + salemTraceNeg = 1 := by
  rw [salemTracePos_eq, salemTraceNeg_eq]; ring

private lemma salemTracePos_mul_neg : salemTracePos * salemTraceNeg = -3 := by
  rw [salemTracePos_eq, salemTraceNeg_eq]
  have hsq : Real.sqrt 13 ^ 2 = 13 := Real.sq_sqrt (by norm_num)
  nlinarith

private lemma one_sub_half_traceNeg_sq_pos : 0 < 1 - (salemTraceNeg / 2) ^ 2 := by
  rw [salemTraceNeg_eq]; nlinarith [three_lt_sqrt_13, sqrt_13_lt_four]

/-- The Salem root satisfies $\gamma > 1$. -/
theorem salemGamma_gt_one : 1 < salemGamma := by
  rw [salemGamma_eq]
  have hdisc : 0 < salemTracePos ^ 2 - 4 := by nlinarith [salemTracePos_gt_two]
  linarith [salemTracePos_gt_two, Real.sqrt_pos.mpr hdisc]

private lemma salemGamma_pos : 0 < salemGamma :=
  zero_lt_one.trans salemGamma_gt_one

private lemma salemGamma_inv_eq :
    salemGamma⁻¹ = (salemTracePos - Real.sqrt (salemTracePos ^ 2 - 4)) / 2 := by
  have hdisc : 0 ≤ salemTracePos ^ 2 - 4 := by nlinarith [salemTracePos_gt_two]
  have hmul : salemGamma * ((salemTracePos - Real.sqrt (salemTracePos ^ 2 - 4)) / 2) = 1 := by
    rw [salemGamma_eq]
    have h1 : (salemTracePos + Real.sqrt (salemTracePos ^ 2 - 4)) / 2 *
        ((salemTracePos - Real.sqrt (salemTracePos ^ 2 - 4)) / 2) =
        (salemTracePos ^ 2 - Real.sqrt (salemTracePos ^ 2 - 4) ^ 2) / 4 := by ring
    rw [h1, Real.sq_sqrt hdisc]; ring
  exact (eq_inv_of_mul_eq_one_right hmul).symm

/-- The Salem root and its reciprocal satisfy $\gamma + \gamma^{-1} = y_1$. -/
theorem salemGamma_add_inv : salemGamma + salemGamma⁻¹ = salemTracePos := by
  rw [salemGamma_inv_eq, salemGamma_eq]; ring

/-- The unimodular root satisfies $\|\theta\| = 1$. -/
theorem norm_salemTheta : ‖salemTheta‖ = 1 := by
  have hsq : ‖salemTheta‖ ^ 2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, salemTheta_eq]
    change salemTraceNeg / 2 * (salemTraceNeg / 2) +
      Real.sqrt (1 - (salemTraceNeg / 2) ^ 2) * Real.sqrt (1 - (salemTraceNeg / 2) ^ 2) = 1
    rw [← sq, ← sq, Real.sq_sqrt one_sub_half_traceNeg_sq_pos.le]; ring
  nlinarith [norm_nonneg salemTheta]

private lemma salemTheta_mul_conj : salemTheta * starRingEnd ℂ salemTheta = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_salemTheta]; norm_num

private lemma salemTheta_add_conj :
    salemTheta + starRingEnd ℂ salemTheta = (salemTraceNeg : ℂ) := by
  apply Complex.ext <;> simp [salemTheta_eq]

private lemma salemPoly1_monic : salemPoly1.Monic := by
  rw [salemPoly1_eq]; monicity!

private lemma salemPoly1_map_complex_eq_prod :
    salemPoly1.map (algebraMap ℤ ℂ) =
      (X - C (salemGamma : ℂ)) * (X - C (salemGamma⁻¹ : ℂ)) *
        (X - C salemTheta) * (X - C (starRingEnd ℂ salemTheta)) := by
  have hγ_mul : (salemGamma : ℂ) * (salemGamma⁻¹ : ℂ) = 1 := by
    norm_cast; exact mul_inv_cancel₀ salemGamma_pos.ne'
  have hγ_sum : (salemGamma : ℂ) + (salemGamma⁻¹ : ℂ) = (salemTracePos : ℂ) := by
    exact_mod_cast salemGamma_add_inv
  have hq1 : (X - C (salemGamma : ℂ)) * (X - C (salemGamma⁻¹ : ℂ)) =
      X ^ 2 - C (salemTracePos : ℂ) * X + 1 := by
    have h1 : (1 : ℂ[X]) = C ((salemGamma : ℂ) * (salemGamma⁻¹ : ℂ)) := by rw [hγ_mul, map_one]
    rw [← hγ_sum, h1]; simp only [map_add, map_mul]; ring
  have hq2 : (X - C salemTheta) * (X - C (starRingEnd ℂ salemTheta)) =
      X ^ 2 - C (salemTraceNeg : ℂ) * X + 1 := by
    have h1 : (1 : ℂ[X]) = C (salemTheta * starRingEnd ℂ salemTheta) := by
      rw [salemTheta_mul_conj, map_one]
    rw [← salemTheta_add_conj, h1]; simp only [map_add, map_mul]; ring
  have hmap : salemPoly1.map (algebraMap ℤ ℂ) = X ^ 4 - X ^ 3 - X ^ 2 - X + 1 := by
    rw [salemPoly1_eq]; simp
  rw [hmap, mul_assoc ((X - C (salemGamma : ℂ)) * (X - C (salemGamma⁻¹ : ℂ))), hq1, hq2]
  have hsum : (salemTracePos : ℂ) + (salemTraceNeg : ℂ) = 1 := by
    exact_mod_cast salemTracePos_add_neg
  have hprod : (salemTracePos : ℂ) * (salemTraceNeg : ℂ) = -3 := by
    exact_mod_cast salemTracePos_mul_neg
  calc (X ^ 4 - X ^ 3 - X ^ 2 - X + 1 : ℂ[X])
      = X ^ 4 - C ((salemTracePos : ℂ) + (salemTraceNeg : ℂ)) * X ^ 3 +
          (C ((salemTracePos : ℂ) * (salemTraceNeg : ℂ)) + 2) * X ^ 2 -
          C ((salemTracePos : ℂ) + (salemTraceNeg : ℂ)) * X + 1 := by
        rw [hsum, hprod]; simp only [map_one, map_neg, map_ofNat]; ring
    _ = (X ^ 2 - C (salemTracePos : ℂ) * X + 1) *
          (X ^ 2 - C (salemTraceNeg : ℂ) * X + 1) := by
        simp only [map_add, map_mul]; ring

/-- The Salem root $\gamma$ is a root of $S_1(x)$. -/
theorem aeval_salemGamma_salemPoly1 : Polynomial.aeval salemGamma salemPoly1 = 0 := by
  refine (algebraMap ℝ ℂ).injective ?_
  rw [← aeval_algebraMap_apply ℂ salemGamma salemPoly1, ← eval_map_algebraMap,
    salemPoly1_map_complex_eq_prod, map_zero]
  simp

/-- The unimodular root $\theta$ is a root of $S_1(x)$. -/
theorem aeval_salemTheta_salemPoly1 : Polynomial.aeval salemTheta salemPoly1 = 0 := by
  rw [← eval_map_algebraMap, salemPoly1_map_complex_eq_prod]
  simp

private lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma zmod2_quad_eq {u : (ZMod 2)[X]} (hud : u.natDegree = 2) :
    u = X ^ 2 + C (u.coeff 1) * X + C (u.coeff 0) := by
  have hne0 : u.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (fun h0 ↦ by simp [h0] at hud)
  have hlc : u.leadingCoeff = 1 := (zmod2_eq_zero_or_one _).resolve_left hne0
  ext n
  rcases n with _ | _ | _ | n
  · simp
  · simp
  · simp only [coeff_add, coeff_X_pow, ↓reduceIte, coeff_C_mul, coeff_X, add_zero, coeff_C_succ]
    simpa [Polynomial.leadingCoeff, hud] using hlc
  · simp only [coeff_add, coeff_X_pow, show n + 3 ≠ 2 by omega, ↓reduceIte, coeff_C_mul,
      coeff_X, add_zero, coeff_C_succ]
    exact coeff_eq_zero_of_natDegree_lt (by omega)

private lemma irreducible_salemPoly1_mod2 :
    Irreducible (salemPoly1.map (Int.castRingHom (ZMod 2))) := by
  set p : (ZMod 2)[X] := salemPoly1.map (Int.castRingHom (ZMod 2))
  have hp_eq : p = X ^ 4 + X ^ 3 + X ^ 2 + X + 1 := by
    have hneg : ∀ q : (ZMod 2)[X], -q = q := fun q ↦ by ext n; simp
    change salemPoly1.map (Int.castRingHom (ZMod 2)) = _
    rw [salemPoly1_eq]
    simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_one]
    simp only [sub_eq_add_neg, hneg]
  have hp_deg : p.natDegree = 4 := by rw [hp_eq]; compute_degree!
  have hp_ne : p ≠ 0 := (by rw [hp_eq]; monicity! : p.Monic).ne_zero
  have hp_eval : ∀ c : ZMod 2, p.eval c ≠ 0 := fun c ↦ by
    rw [hp_eq]
    simp only [eval_add, eval_pow, eval_X, eval_one]
    fin_cases c <;> decide
  have hno_lin : ∀ q : (ZMod 2)[X], q.natDegree = 1 → ¬ q ∣ p := by
    intro q hqd ⟨r, hr⟩
    have hlc : q.leadingCoeff = 1 :=
      (zmod2_eq_zero_or_one _).resolve_left
        (leadingCoeff_ne_zero.mpr (fun h0 ↦ by simp [h0] at hqd))
    have hq_eq : q = X + C (q.coeff 0) := by
      ext n
      rcases n with _ | _ | n
      · simp
      · simp only [coeff_add, coeff_X, ↓reduceIte, coeff_C_succ, add_zero]
        simpa [Polynomial.leadingCoeff, hqd] using hlc
      · simp only [coeff_add, coeff_X, coeff_C_succ, add_zero]
        exact coeff_eq_zero_of_natDegree_lt (by omega)
    set c0 := q.coeff 0
    have hroot : q.eval c0 = 0 := by
      rw [hq_eq, eval_add, eval_X, eval_C]
      exact CharTwo.add_self_eq_zero (R := ZMod 2) c0
    exact hp_eval c0 (by rw [hr, eval_mul, hroot, zero_mul])
  have hno_quad : ∀ u v : (ZMod 2)[X], u.natDegree = 2 → v.natDegree = 2 → p ≠ u * v := by
    intro u v hud hvd hpuv
    set u0 := u.coeff 0; set u1 := u.coeff 1; set v0 := v.coeff 0; set v1 := v.coeff 1
    have hprod : (X ^ 2 + C u1 * X + C u0) * (X ^ 2 + C v1 * X + C v0) =
        X ^ 4 + C (u1 + v1) * X ^ 3 + C (u0 + u1 * v1 + v0) * X ^ 2 +
          C (u0 * v1 + u1 * v0) * X + C (u0 * v0) := by
      simp only [map_add, map_mul]; ring
    rw [hp_eq, zmod2_quad_eq hud, zmod2_quad_eq hvd, hprod] at hpuv
    have hc0 : (1 : ZMod 2) = u0 * v0 := by
      have h := congr_arg (fun q ↦ q.coeff 0) hpuv
      simpa only [coeff_add, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul, coeff_X, coeff_C,
        coeff_one, OfNat.zero_ne_ofNat, Nat.one_ne_zero, ↓reduceIte, mul_zero, zero_add,
        add_zero] using h
    have hc2 : (1 : ZMod 2) = u0 + u1 * v1 + v0 := by
      have h := congr_arg (fun q ↦ q.coeff 2) hpuv
      simpa only [coeff_add, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul, coeff_X, coeff_C,
        coeff_one, OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ↓reduceIte, mul_zero, mul_one,
        zero_add, add_zero] using h
    have hc3 : (1 : ZMod 2) = u1 + v1 := by
      have h := congr_arg (fun q ↦ q.coeff 3) hpuv
      simpa only [coeff_add, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul, coeff_X, coeff_C,
        coeff_one, OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ↓reduceIte, mul_zero, mul_one,
        zero_add, add_zero] using h
    have hu0 : u0 = 1 :=
      (zmod2_eq_zero_or_one u0).resolve_left fun h ↦ by simp [h] at hc0
    have hv0 : v0 = 1 :=
      (zmod2_eq_zero_or_one v0).resolve_left fun h ↦ by simp [h] at hc0
    rw [hu0, hv0] at hc2
    have h12 : (1 : ZMod 2) = u1 * v1 := by
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      calc (1 : ZMod 2) = 1 + u1 * v1 + 1 := hc2
        _ = (1 + 1) + u1 * v1 := by ring
        _ = u1 * v1 := by rw [h11, zero_add]
    have hu1 : u1 = 1 :=
      (zmod2_eq_zero_or_one u1).resolve_left fun h ↦ by simp [h] at h12
    have hv1 : v1 = 1 :=
      (zmod2_eq_zero_or_one v1).resolve_left fun h ↦ by simp [h] at h12
    rw [hu1, hv1] at hc3
    exact absurd hc3 (by decide)
  refine ⟨fun hu ↦ by have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega, ?_⟩
  intro u v hpuv
  have hu0 : u ≠ 0 := fun h0 ↦ hp_ne (by simp [hpuv, h0])
  have hv0 : v ≠ 0 := fun h0 ↦ hp_ne (by simp [hpuv, h0])
  have hsum : u.natDegree + v.natDegree = 4 := by
    rw [← Polynomial.natDegree_mul hu0 hv0, ← hpuv, hp_deg]
  by_cases hud : u.natDegree = 0
  · exact Or.inl (Polynomial.isUnit_iff_degree_eq_zero.mpr
      (by rw [Polynomial.degree_eq_natDegree hu0, hud]; rfl))
  · by_cases hvd : v.natDegree = 0
    · exact Or.inr (Polynomial.isUnit_iff_degree_eq_zero.mpr
        (by rw [Polynomial.degree_eq_natDegree hv0, hvd]; rfl))
    · have hcases : u.natDegree = 1 ∨ v.natDegree = 1 ∨
          (u.natDegree = 2 ∧ v.natDegree = 2) := by omega
      rcases hcases with h1 | h1 | ⟨h2u, h2v⟩
      · exact absurd ⟨v, hpuv⟩ (hno_lin u h1)
      · exact absurd ⟨u, by rw [hpuv, mul_comm]⟩ (hno_lin v h1)
      · exact absurd hpuv (hno_quad u v h2u h2v)

private lemma irreducible_salemPoly1_rat : Irreducible (salemPoly1.map (algebraMap ℤ ℚ)) := by
  have hirr_int : Irreducible salemPoly1 := by
    refine ⟨fun hu ↦ ?_, fun a b hab ↦ ?_⟩
    · have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
      have h4 : salemPoly1.natDegree = 4 := by rw [salemPoly1_eq]; compute_degree!
      omega
    · have hlc : a.leadingCoeff * b.leadingCoeff = 1 := by
        rw [← Polynomial.leadingCoeff_mul, ← hab, salemPoly1_monic.leadingCoeff]
      have ha_unit : IsUnit a.leadingCoeff := isUnit_iff_exists_inv.mpr ⟨b.leadingCoeff, hlc⟩
      have hb_unit : IsUnit b.leadingCoeff :=
        isUnit_iff_exists_inv.mpr ⟨a.leadingCoeff, mul_comm a.leadingCoeff b.leadingCoeff ▸ hlc⟩
      have ha_map_lc : Int.castRingHom (ZMod 2) a.leadingCoeff ≠ 0 := by
        rcases Int.isUnit_iff.mp ha_unit with h1 | h1 <;> rw [h1] <;> decide
      have hb_map_lc : Int.castRingHom (ZMod 2) b.leadingCoeff ≠ 0 := by
        rcases Int.isUnit_iff.mp hb_unit with h1 | h1 <;> rw [h1] <;> decide
      have ha_deg : (a.map (Int.castRingHom (ZMod 2))).natDegree = a.natDegree :=
        le_antisymm Polynomial.natDegree_map_le
          (Polynomial.le_natDegree_of_ne_zero (by rw [Polynomial.coeff_map]; exact ha_map_lc))
      have hb_deg : (b.map (Int.castRingHom (ZMod 2))).natDegree = b.natDegree :=
        le_antisymm Polynomial.natDegree_map_le
          (Polynomial.le_natDegree_of_ne_zero (by rw [Polynomial.coeff_map]; exact hb_map_lc))
      have hmap : salemPoly1.map (Int.castRingHom (ZMod 2)) =
          a.map (Int.castRingHom (ZMod 2)) * b.map (Int.castRingHom (ZMod 2)) := by
        rw [hab, Polynomial.map_mul]
      rcases irreducible_salemPoly1_mod2.isUnit_or_isUnit hmap with hua | hub
      · left
        have hda : a.natDegree = 0 := by
          rw [← ha_deg]; exact Polynomial.natDegree_eq_zero_of_isUnit hua
        rw [Polynomial.eq_C_of_natDegree_eq_zero hda, show a.coeff 0 = a.leadingCoeff by
          rw [Polynomial.leadingCoeff, hda]]
        exact ha_unit.map Polynomial.C
      · right
        have hdb : b.natDegree = 0 := by
          rw [← hb_deg]; exact Polynomial.natDegree_eq_zero_of_isUnit hub
        rw [Polynomial.eq_C_of_natDegree_eq_zero hdb, show b.coeff 0 = b.leadingCoeff by
          rw [Polynomial.leadingCoeff, hdb]]
        exact hb_unit.map Polynomial.C
  exact salemPoly1_monic.irreducible_iff_irreducible_map_fraction_map.mp hirr_int

private lemma isIntegral_salemGamma : IsIntegral ℤ salemGamma :=
  ⟨salemPoly1, salemPoly1_monic, aeval_salemGamma_salemPoly1⟩

private lemma minpoly_int_salemGamma : minpoly ℤ salemGamma = salemPoly1 :=
  minpoly_int_eq_of_irreducible_rat salemPoly1_monic irreducible_salemPoly1_rat
    aeval_salemGamma_salemPoly1

private lemma rootSet_minpoly_salemGamma :
    (minpoly ℚ salemGamma).rootSet ℂ =
      {(salemGamma : ℂ), (salemGamma⁻¹ : ℂ), salemTheta, starRingEnd ℂ salemTheta} := by
  ext z
  rw [isIntegral_salemGamma.rootSet_minpoly_rat_eq, minpoly_int_salemGamma,
    Monic.mem_rootSet salemPoly1_monic, ← eval_map_algebraMap, salemPoly1_map_complex_eq_prod]
  simp only [eval_mul, eval_sub, eval_X, eval_C, mul_eq_zero, sub_eq_zero, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  tauto

/-- The dominant real root $\gamma$ of $S_1(x) = x^4 - x^3 - x^2 - x + 1$ is a Salem number. -/
theorem isSalem_salemGamma : Real.IsSalem salemGamma := by
  refine ⟨salemGamma_gt_one, ⟨isIntegral_salemGamma, fun z hz hne ↦ ?_⟩, salemTheta, ?_,
    norm_salemTheta⟩
  · rw [rootSet_minpoly_salemGamma, Set.mem_insert_iff, Set.mem_insert_iff, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact (hne rfl).elim
    · rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos salemGamma_pos]
      exact (inv_lt_one_of_one_lt₀ salemGamma_gt_one).le
    · exact norm_salemTheta.le
    · rw [Complex.norm_conj]; exact norm_salemTheta.le
  · rw [rootSet_minpoly_salemGamma]; simp

/-! ### Power-Root Coefficients $b_{j,m}$ and Polynomials $S_m(x)$ -/

/-- Chebyshev-type trace polynomials $T_m(y) \in \mathbb{Z}[X]$ satisfying
$T_m(u + u^{-1}) = u^m + u^{-m}$. -/
noncomputable def tracePoly : ℕ → ℤ[X]
  | 0 => 2
  | 1 => X
  | m + 2 => X * tracePoly (m + 1) - tracePoly m

/-- Base case `tracePoly 0 = 2`. -/
theorem tracePoly_zero : tracePoly 0 = 2 := by
  unfold tracePoly; rfl

/-- Base case `tracePoly 1 = X`. -/
theorem tracePoly_one : tracePoly 1 = X := by
  unfold tracePoly; rfl

/-- Recurrence `tracePoly (m + 2) = X * tracePoly (m + 1) - tracePoly m`. -/
theorem tracePoly_add_two (m : ℕ) :
    tracePoly (m + 2) = X * tracePoly (m + 1) - tracePoly m := by
  conv_lhs => unfold tracePoly

private lemma aeval_tracePoly_add_inv {R : Type*} [CommRing R] {u v : R} (huv : u * v = 1) :
    ∀ m : ℕ, Polynomial.aeval (u + v) (tracePoly m) = u ^ m + v ^ m
  | 0 => by rw [tracePoly_zero, map_ofNat]; simp; ring
  | 1 => by rw [tracePoly_one]; simp
  | m + 2 => by
      rw [tracePoly_add_two, map_sub, map_mul, aeval_X,
        aeval_tracePoly_add_inv huv (m + 1), aeval_tracePoly_add_inv huv m]
      calc (u + v) * (u ^ (m + 1) + v ^ (m + 1)) - (u ^ m + v ^ m)
          = u ^ (m + 2) + v ^ (m + 2) + (u * v - 1) * (u ^ m + v ^ m) := by ring
        _ = u ^ (m + 2) + v ^ (m + 2) := by rw [huv]; ring

/-- Trace evaluation identity for $\gamma$: $T_m(\gamma + \gamma^{-1}) = \gamma^m + \gamma^{-m}$. -/
theorem eval_tracePoly_salemGamma (m : ℕ) :
    Polynomial.aeval (salemGamma + salemGamma⁻¹) (tracePoly m) =
      salemGamma ^ m + salemGamma⁻¹ ^ m :=
  aeval_tracePoly_add_inv (mul_inv_cancel₀ salemGamma_pos.ne') m

/-- Trace evaluation identity for $\theta$:
$T_m(\theta + \bar{\theta}) = \theta^m + \bar{\theta}^m$. -/
theorem eval_tracePoly_salemTheta (m : ℕ) :
    Polynomial.aeval (salemTheta + starRingEnd ℂ salemTheta) (tracePoly m) =
      salemTheta ^ m + (starRingEnd ℂ salemTheta) ^ m :=
  aeval_tracePoly_add_inv salemTheta_mul_conj m

/-- Integer pair $(c_0(m), c_1(m))$ representing
$T_m(y) \bmod (y^2 - y - 3) = c_0(m) + c_1(m) y$. -/
private def traceModPair : ℕ → ℤ × ℤ
  | 0 => (2, 0)
  | 1 => (0, 1)
  | m + 2 =>
      let p1 := traceModPair (m + 1)
      let p0 := traceModPair m
      (3 * p1.2 - p0.1, p1.1 + p1.2 - p0.2)

private lemma aeval_tracePoly_eq_modPair {R : Type*} [CommRing R] {y : R} (hy : y ^ 2 = y + 3) :
    ∀ m : ℕ, Polynomial.aeval y (tracePoly m) =
      ((traceModPair m).1 : R) + ((traceModPair m).2 : R) * y
  | 0 => by rw [tracePoly_zero, traceModPair, map_ofNat]; simp
  | 1 => by rw [tracePoly_one, traceModPair]; simp
  | m + 2 => by
      rw [tracePoly_add_two, map_sub, map_mul, aeval_X,
        aeval_tracePoly_eq_modPair hy (m + 1), aeval_tracePoly_eq_modPair hy m]
      simp only [traceModPair, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
      linear_combination ((traceModPair (m + 1)).2 : R) * hy

/-- The integer coefficient $b_{1,m} = b_{3,m} = -(\gamma^m + \gamma^{-m} + \theta^m +
\bar{\theta}^m)$ from eq. (9) (`LimitRatio.tex:361`). -/
def salemCoeffB1 (m : ℕ) : ℤ :=
  -(2 * (traceModPair m).1 + (traceModPair m).2)

/-- The integer coefficient
$b_{2,m} = 2 + (\gamma^m + \gamma^{-m})(\theta^m + \bar{\theta}^m)$ from eq. (10)
(`LimitRatio.tex:364`). -/
def salemCoeffB2 (m : ℕ) : ℤ :=
  2 + (traceModPair m).1 ^ 2 + (traceModPair m).1 * (traceModPair m).2 -
    3 * (traceModPair m).2 ^ 2

/-- Coefficient sequence $j \mapsto b_{j,m}$ of the quartic polynomial $S_m(x)$
for $0 \le j \le 4$. -/
def salemB (m : ℕ) : ℕ → ℤ
  | 0 => 1
  | 1 => salemCoeffB1 m
  | 2 => salemCoeffB2 m
  | 3 => salemCoeffB1 m
  | 4 => 1
  | _ => 0

/-- The power-root quartic polynomial
$S_m(x) = x^4 + b_{1,m} x^3 + b_{2,m} x^2 + b_{1,m} x + 1 \in \mathbb{Z}[X]$
(`LimitRatio.tex:359`). -/
noncomputable def salemPolyM (m : ℕ) : ℤ[X] :=
  X ^ 4 + C (salemCoeffB1 m) * X ^ 3 + C (salemCoeffB2 m) * X ^ 2 + C (salemCoeffB1 m) * X + 1

/-- Unfolding lemma for `salemPolyM`. -/
theorem salemPolyM_eq (m : ℕ) :
    salemPolyM m =
      X ^ 4 + C (salemCoeffB1 m) * X ^ 3 + C (salemCoeffB2 m) * X ^ 2 +
        C (salemCoeffB1 m) * X + 1 := by
  unfold salemPolyM; rfl

/-- Evaluation of `salemB` at `0`. -/
theorem salemB_zero (m : ℕ) : salemB m 0 = 1 := by unfold salemB; rfl

/-- Evaluation of `salemB` at `1`. -/
theorem salemB_one (m : ℕ) : salemB m 1 = salemCoeffB1 m := by unfold salemB; rfl

/-- Evaluation of `salemB` at `2`. -/
theorem salemB_two (m : ℕ) : salemB m 2 = salemCoeffB2 m := by unfold salemB; rfl

/-- Evaluation of `salemB` at `3`. -/
theorem salemB_three (m : ℕ) : salemB m 3 = salemCoeffB1 m := by unfold salemB; rfl

/-- Leading coefficient `salemB m 4 = 1`. -/
theorem salemB_four (m : ℕ) : salemB m 4 = 1 := by unfold salemB; rfl

/-- Reciprocal symmetry of the coefficients $b_{j,m} = b_{4-j,m}$ for $j \le 4$. -/
theorem salemB_symm (m j : ℕ) (hj : j ≤ 4) : salemB m j = salemB m (4 - j) := by
  interval_cases j <;> simp [salemB_zero, salemB_one, salemB_two, salemB_three, salemB_four]

private lemma salemGamma_pow_trace_eq_modPair (m : ℕ) :
    salemGamma ^ m + salemGamma⁻¹ ^ m =
      ((traceModPair m).1 : ℝ) + ((traceModPair m).2 : ℝ) * salemTracePos := by
  rw [← eval_tracePoly_salemGamma m, salemGamma_add_inv]
  exact aeval_tracePoly_eq_modPair salemTracePos_sq m

private lemma salemTheta_pow_trace_eq_modPair (m : ℕ) :
    salemTheta ^ m + (starRingEnd ℂ salemTheta) ^ m =
      ((traceModPair m).1 : ℂ) + ((traceModPair m).2 : ℂ) * (salemTraceNeg : ℂ) := by
  rw [← eval_tracePoly_salemTheta m, salemTheta_add_conj]
  have hy : (salemTraceNeg : ℂ) ^ 2 = (salemTraceNeg : ℂ) + 3 := by
    exact_mod_cast salemTraceNeg_sq
  exact aeval_tracePoly_eq_modPair hy m

private lemma salemTheta_pow_trace_eq_two_re (m : ℕ) :
    salemTheta ^ m + (starRingEnd ℂ salemTheta) ^ m = ((2 * (salemTheta ^ m).re : ℝ) : ℂ) := by
  rw [← map_pow, Complex.add_conj, Complex.ofReal_mul, Complex.ofReal_ofNat]

private lemma salemCoeffB1_real_eq (m : ℕ) :
    (salemCoeffB1 m : ℝ) =
      -((salemGamma ^ m + salemGamma⁻¹ ^ m) + 2 * (salemTheta ^ m).re) := by
  have hθc := salemTheta_pow_trace_eq_modPair m
  rw [salemTheta_pow_trace_eq_two_re] at hθc
  have hθ : 2 * (salemTheta ^ m).re =
      ((traceModPair m).1 : ℝ) + ((traceModPair m).2 : ℝ) * salemTraceNeg := by
    exact_mod_cast hθc
  rw [salemGamma_pow_trace_eq_modPair m, hθ]
  unfold salemCoeffB1
  push_cast
  linear_combination ((traceModPair m).2 : ℝ) * salemTracePos_add_neg

private lemma salemCoeffB2_real_eq (m : ℕ) :
    (salemCoeffB2 m : ℝ) =
      2 + (salemGamma ^ m + salemGamma⁻¹ ^ m) * (2 * (salemTheta ^ m).re) := by
  have hθc := salemTheta_pow_trace_eq_modPair m
  rw [salemTheta_pow_trace_eq_two_re] at hθc
  have hθ : 2 * (salemTheta ^ m).re =
      ((traceModPair m).1 : ℝ) + ((traceModPair m).2 : ℝ) * salemTraceNeg := by
    exact_mod_cast hθc
  rw [salemGamma_pow_trace_eq_modPair m, hθ]
  unfold salemCoeffB2
  push_cast
  linear_combination -((traceModPair m).1 : ℝ) * ((traceModPair m).2 : ℝ) * salemTracePos_add_neg -
    ((traceModPair m).2 : ℝ) ^ 2 * salemTracePos_mul_neg

/-- Eq. (9) (`LimitRatio.tex:361`):
$b_{1,m} = -(\gamma^m + \gamma^{-m} + \theta^m + \bar{\theta}^m)$. -/
theorem salemCoeffB1_eq (m : ℕ) :
    ((salemCoeffB1 m : ℤ) : ℂ) =
      -((salemGamma : ℂ) ^ m + ((salemGamma : ℂ) ^ m)⁻¹ +
        salemTheta ^ m + (starRingEnd ℂ salemTheta) ^ m) := by
  have h1 : ((salemCoeffB1 m : ℝ) : ℂ) =
      -((((salemGamma ^ m + salemGamma⁻¹ ^ m : ℝ) : ℂ)) +
        ((2 * (salemTheta ^ m).re : ℝ) : ℂ)) := by
    exact_mod_cast salemCoeffB1_real_eq m
  rw [← salemTheta_pow_trace_eq_two_re] at h1
  push_cast at h1 ⊢
  rw [inv_pow] at h1
  linear_combination h1

/-- Eq. (10) (`LimitRatio.tex:364`):
$b_{2,m} = 2 + \theta^m \gamma^m + \theta^m / \gamma^m + \bar{\theta}^m \gamma^m +
\bar{\theta}^m / \gamma^m$. -/
theorem salemCoeffB2_eq (m : ℕ) :
    ((salemCoeffB2 m : ℤ) : ℂ) =
      2 + salemTheta ^ m * (salemGamma : ℂ) ^ m + salemTheta ^ m / (salemGamma : ℂ) ^ m +
        (starRingEnd ℂ salemTheta) ^ m * (salemGamma : ℂ) ^ m +
        (starRingEnd ℂ salemTheta) ^ m / (salemGamma : ℂ) ^ m := by
  have h2 : ((salemCoeffB2 m : ℝ) : ℂ) =
      2 + ((salemGamma ^ m + salemGamma⁻¹ ^ m : ℝ) : ℂ) *
        ((2 * (salemTheta ^ m).re : ℝ) : ℂ) := by
    exact_mod_cast salemCoeffB2_real_eq m
  rw [← salemTheta_pow_trace_eq_two_re] at h2
  push_cast at h2 ⊢
  rw [inv_pow] at h2
  simp only [div_eq_mul_inv]
  linear_combination h2

/-- Factorization of $S_m(x)$ over $\mathbb{C}$ into its four power roots
$\gamma^m, \gamma^{-m}, \theta^m, \bar{\theta}^m$. -/
theorem salemPolyM_eq_prod (m : ℕ) :
    (salemPolyM m).map (algebraMap ℤ ℂ) =
      (X - C ((salemGamma : ℂ) ^ m)) * (X - C (((salemGamma : ℂ) ^ m)⁻¹)) *
        (X - C (salemTheta ^ m)) * (X - C ((starRingEnd ℂ salemTheta) ^ m)) := by
  have hγ_mul : (salemGamma : ℂ) ^ m * ((salemGamma : ℂ) ^ m)⁻¹ = 1 :=
    mul_inv_cancel₀ (pow_ne_zero m (Complex.ofReal_ne_zero.mpr salemGamma_pos.ne'))
  have hθ_mul : salemTheta ^ m * (starRingEnd ℂ salemTheta) ^ m = 1 := by
    rw [← mul_pow, salemTheta_mul_conj, one_pow]
  have hq1 : (X - C ((salemGamma : ℂ) ^ m)) * (X - C (((salemGamma : ℂ) ^ m)⁻¹)) =
      X ^ 2 - C ((salemGamma : ℂ) ^ m + ((salemGamma : ℂ) ^ m)⁻¹) * X + 1 := by
    have h1 : (1 : ℂ[X]) = C ((salemGamma : ℂ) ^ m * ((salemGamma : ℂ) ^ m)⁻¹) := by
      rw [hγ_mul, map_one]
    rw [h1]; simp only [map_add, map_mul]; ring
  have hq2 : (X - C (salemTheta ^ m)) * (X - C ((starRingEnd ℂ salemTheta) ^ m)) =
      X ^ 2 - C (salemTheta ^ m + (starRingEnd ℂ salemTheta) ^ m) * X + 1 := by
    have h1 : (1 : ℂ[X]) = C (salemTheta ^ m * (starRingEnd ℂ salemTheta) ^ m) := by
      rw [hθ_mul, map_one]
    rw [h1]; simp only [map_add, map_mul]; ring
  rw [salemPolyM_eq]
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_C, Polynomial.map_one]
  simp only [eq_intCast]
  rw [mul_assoc ((X - C ((salemGamma : ℂ) ^ m)) * (X - C (((salemGamma : ℂ) ^ m)⁻¹))),
    hq1, hq2, salemCoeffB1_eq m, salemCoeffB2_eq m]
  simp only [div_eq_mul_inv, map_neg, map_add, map_mul, map_ofNat]
  ring

/-! ### Example 2 Family, Envelope Factorization, and Discriminant Divergence -/

/-- The Example 2 reciprocal polynomial family $T_{2n+8, m}(x)$ (`LimitRatio.tex:368-372`). -/
noncomputable def salemSeqPoly (m n : ℕ) : ℤ[X] :=
  seqPoly 0 4 (fun _ ↦ 2) (salemB m) n

/-- Unfolding lemma for `salemSeqPoly`. -/
theorem salemSeqPoly_eq (m n : ℕ) :
    salemSeqPoly m n = seqPoly 0 4 (fun _ ↦ 2) (salemB m) n := by
  unfold salemSeqPoly; rfl

/-- Exact factored form of the envelope $E_m(t)$ of $T_{2n+8, m}(x)$:
$E_m(t) = (2\cos t - (\gamma^m + \gamma^{-m}))(2\cos t - 2\mathrm{Re}(\theta^m))$. -/
theorem envelope_salemB_eq (m : ℕ) (t : ℝ) :
    envelope 4 (salemB m) t =
      (2 * Real.cos t - (salemGamma ^ m + salemGamma⁻¹ ^ m)) *
        (2 * Real.cos t - 2 * (salemTheta ^ m).re) := by
  have hev : Even (4 : ℕ) := ⟨2, rfl⟩
  rw [envelope_eq, ite_eq_left_iff.mpr (fun h ↦ absurd hev h)]
  rw [show (4 : ℕ) / 2 = 2 by rfl, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, salemB_zero, salemB_one, salemB_two,
    Int.cast_one]
  have h2t : ((4 : ℝ) / 2 - 0) * t = 2 * t := by ring
  have h1t : ((4 : ℝ) / 2 - 1) * t = t := by ring
  rw [h2t, h1t, Real.cos_two_mul, salemCoeffB1_real_eq m, salemCoeffB2_real_eq m]
  ring

private lemma abs_two_re_salemTheta_pow_le (m : ℕ) :
    |2 * (salemTheta ^ m).re| ≤ 2 := by
  have hnorm : ‖salemTheta ^ m‖ = 1 := by rw [norm_pow, norm_salemTheta, one_pow]
  have hre : |(salemTheta ^ m).re| ≤ 1 := by
    simpa [hnorm] using Complex.abs_re_le_norm (salemTheta ^ m)
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith

/-- Divergence of the envelope quadratic discriminant $b_{1,m}^2 - 4 b_{2,m} \to +\infty$
(`LimitRatio.tex:383-390`). -/
theorem tendsto_salem_discriminant :
    Filter.Tendsto (fun m ↦ (salemCoeffB1 m : ℝ) ^ 2 - 4 * (salemCoeffB2 m : ℝ))
      Filter.atTop Filter.atTop := by
  have hident : ∀ m : ℕ,
      (salemCoeffB1 m : ℝ) ^ 2 - 4 * (salemCoeffB2 m : ℝ) =
        ((salemGamma ^ m + salemGamma⁻¹ ^ m) - 2 * (salemTheta ^ m).re) ^ 2 - 8 := fun m ↦ by
    rw [salemCoeffB1_real_eq m, salemCoeffB2_real_eq m]; ring
  simp_rw [hident]
  have hpow : Filter.Tendsto (fun m : ℕ ↦ salemGamma ^ m) Filter.atTop Filter.atTop :=
    tendsto_pow_atTop_atTop_of_one_lt salemGamma_gt_one
  have hlb : Filter.Tendsto (fun m : ℕ ↦ (salemGamma ^ m - 2) ^ 2 - 8)
      Filter.atTop Filter.atTop := by
    have h1 : Filter.Tendsto (fun m : ℕ ↦ salemGamma ^ m - 2) Filter.atTop Filter.atTop :=
      (hpow.atTop_add (tendsto_const_nhds (x := (-2 : ℝ)))).congr fun m ↦ (sub_eq_add_neg _ _).symm
    have h2 : Filter.Tendsto (fun m : ℕ ↦ (salemGamma ^ m - 2) ^ 2) Filter.atTop Filter.atTop :=
      (h1.atTop_mul_atTop₀ h1).congr fun m ↦ (sq _).symm
    exact (h2.atTop_add (tendsto_const_nhds (x := (-8 : ℝ)))).congr fun m ↦
      (sub_eq_add_neg _ _).symm
  refine Filter.tendsto_atTop_mono' Filter.atTop ?_ hlb
  filter_upwards [hpow.eventually (Filter.eventually_ge_atTop (2 : ℝ))] with m hm
  have hre : 2 * (salemTheta ^ m).re ≤ 2 := (le_abs_self _).trans (abs_two_re_salemTheta_pow_le m)
  have hinv_nn : 0 ≤ salemGamma⁻¹ ^ m := pow_nonneg (inv_nonneg.mpr salemGamma_pos.le) m
  have hdiff : salemGamma ^ m - 2 ≤ (salemGamma ^ m + salemGamma⁻¹ ^ m) - 2 * (salemTheta ^ m).re :=
    by linarith
  have hnn : 0 ≤ salemGamma ^ m - 2 := by linarith
  nlinarith

/-! ### Theorem 2.3 (`ThmLimit0`): Limit Ratio Integral Approaches Zero -/

/-- Elementary cosine-interval measure lower bound: for $0 \le a \le b \le \pi$,
$$\cos a - \cos b \ge \frac{2}{\pi^2} (b - a)^2.$$ -/
theorem two_div_pi_sq_mul_sq_le_cos_sub_cos {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ Real.pi) :
    2 / Real.pi ^ 2 * (b - a) ^ 2 ≤ Real.cos a - Real.cos b := by
  have hdiff : Real.cos a - Real.cos b =
      2 * Real.sin ((b - a) / 2) * Real.sin ((a + b) / 2) := by
    rw [Real.cos_sub_cos, show (a - b) / 2 = -((b - a) / 2) by ring, Real.sin_neg]; ring
  rw [hdiff]
  set u := (b - a) / 2
  set v := (a + b) / 2
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hupi : u ≤ Real.pi / 2 := by dsimp [u]; linarith
  have hsin_u_le_v : Real.sin u ≤ Real.sin v := by
    by_cases hv : v ≤ Real.pi / 2
    · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hv (by dsimp [u, v]; linarith)
    · push Not at hv
      rw [← Real.sin_pi_sub v]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith)
        (by dsimp [u, v]; linarith)
  have hmul_le : 2 / Real.pi * u ≤ Real.sin u := Real.mul_le_sin hu0 hupi
  have hlin_nn : 0 ≤ 2 / Real.pi * u := mul_nonneg (by positivity) hu0
  have hsin_nn : 0 ≤ Real.sin u := hlin_nn.trans hmul_le
  have hsq : (2 / Real.pi * u) ^ 2 ≤ Real.sin u * Real.sin v := by
    calc (2 / Real.pi * u) ^ 2 = (2 / Real.pi * u) * (2 / Real.pi * u) := sq _
      _ ≤ Real.sin u * Real.sin u := mul_le_mul hmul_le hmul_le hlin_nn hsin_nn
      _ ≤ Real.sin u * Real.sin v := mul_le_mul_of_nonneg_left hsin_u_le_v hsin_nn
  have halg : 2 / Real.pi ^ 2 * (b - a) ^ 2 = 2 * (2 / Real.pi * u) ^ 2 := by dsimp [u]; ring
  rw [halg]; linarith

private lemma centralCos_salem (t : ℝ) : centralCos 0 (fun _ ↦ 2) t = -1 := by
  rw [centralCos_eq, Finset.Icc_eq_empty (by omega : ¬ 1 ≤ 0), Finset.sum_empty]; norm_num

private lemma limitIndicatorStrict_salem_eq (m : ℕ) (t : ℝ) :
    limitIndicatorStrict 0 4 (fun _ ↦ 2) (salemB m) t =
      if |envelope 4 (salemB m) t| < 1 then 1 else 0 := by
  rw [limitIndicatorStrict_eq, centralCos_salem]; norm_num

private lemma intervalIntegrable_indicator_one {s : Set ℝ} (hs : MeasurableSet s) (x y : ℝ) :
    IntervalIntegrable (s.indicator (fun _ ↦ (1 : ℝ))) volume x y := by
  classical
  refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun'
    (measurable_const.indicator hs).aestronglyMeasurable ?_
  filter_upwards with t
  rw [Set.indicator_apply, Real.norm_eq_abs]
  split_ifs <;> norm_num

private lemma intervalIntegrable_limitIndicatorStrict_salem (m : ℕ) (x y : ℝ) :
    IntervalIntegrable (limitIndicatorStrict 0 4 (fun _ ↦ 2) (salemB m)) volume x y := by
  have hfun : limitIndicatorStrict 0 4 (fun _ ↦ 2) (salemB m) =
      Set.indicator {t : ℝ | |envelope 4 (salemB m) t| < 1} (fun _ ↦ (1 : ℝ)) := by
    funext t; rw [limitIndicatorStrict_salem_eq, Set.indicator_apply]; rfl
  rw [hfun]
  exact intervalIntegrable_indicator_one
    (isOpen_lt (continuous_envelope 4 (salemB m)).abs continuous_const).measurableSet x y

private lemma salemGamma_pow_add_inv_gt_two {m : ℕ} (hm : 1 ≤ m) :
    2 < salemGamma ^ m + salemGamma⁻¹ ^ m := by
  have hgt : 1 < salemGamma ^ m := one_lt_pow₀ salemGamma_gt_one (by omega)
  have hpos : 0 < salemGamma ^ m := zero_lt_one.trans hgt
  rw [inv_pow]
  have hsq : 0 < (salemGamma ^ m - 1) ^ 2 := sq_pos_of_pos (by linarith)
  have hident : salemGamma ^ m + (salemGamma ^ m)⁻¹ - 2 =
      (salemGamma ^ m - 1) ^ 2 / salemGamma ^ m := by
    field_simp [hpos.ne']; ring
  linarith [div_pos hsq hpos]

/-- Strict positivity of the limit ratio integral for every $m \in \mathbb{N}$ in Example 2. -/
theorem limitRatioIntegral_salem_pos (m : ℕ) :
    0 < limitRatioIntegral 0 4 (fun _ ↦ 2) (salemB m) := by
  rw [limitRatioIntegral_eq]
  refine mul_pos (inv_pos.mpr (by positivity)) ?_
  set q := (salemTheta ^ m).re
  have hq_mem : q ∈ Set.Icc (-1 : ℝ) 1 := by
    have h := abs_two_re_salemTheta_pow_le m
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h
    exact abs_le.mp (by linarith)
  set t₀ := Real.arccos q
  have ht0_nn : 0 ≤ t₀ := Real.arccos_nonneg q
  have ht0_le_pi : t₀ ≤ Real.pi := Real.arccos_le_pi q
  have hE0 : envelope 4 (salemB m) t₀ = 0 := by
    rw [envelope_salemB_eq, Real.cos_arccos hq_mem.1 hq_mem.2]; ring
  have hev : ∀ᶠ t in 𝓝 t₀, |envelope 4 (salemB m) t| < 1 :=
    (continuous_envelope 4 (salemB m)).abs.continuousAt.eventually
      (gt_mem_nhds (show |envelope 4 (salemB m) t₀| < 1 by rw [hE0]; norm_num))
  rcases Metric.eventually_nhds_iff.mp hev with ⟨δ, hδ_pos, hδ⟩
  set d := min (2 * Real.pi) (t₀ + δ / 2)
  have ht0_lt_d : t₀ < d := lt_min (by linarith [Real.pi_pos]) (by linarith)
  have hd_le : d ≤ 2 * Real.pi := min_le_left _ _
  have hint_sub : ∀ t ∈ Set.Ioc t₀ d, limitIndicatorStrict 0 4 (fun _ ↦ 2) (salemB m) t = 1 := by
    intro t ht
    rw [limitIndicatorStrict_salem_eq]
    have hdist : dist t t₀ < δ := by
      rw [Real.dist_eq, abs_of_nonneg (by linarith [ht.1])]
      have : d ≤ t₀ + δ / 2 := min_le_right _ _
      linarith [ht.2]
    exact ite_eq_left_iff.mpr fun h ↦ absurd (hδ hdist) h
  have hle : ∫ t in (0 : ℝ)..(2 * Real.pi),
        Set.indicator (Set.Ioc t₀ d) (fun _ ↦ (1 : ℝ)) t ≤
      ∫ t in (0 : ℝ)..(2 * Real.pi), limitIndicatorStrict 0 4 (fun _ ↦ 2) (salemB m) t := by
    refine intervalIntegral.integral_mono_on (by positivity)
      (intervalIntegrable_indicator_one measurableSet_Ioc 0 (2 * Real.pi))
      (intervalIntegrable_limitIndicatorStrict_salem m 0 (2 * Real.pi)) fun t _ ↦ ?_
    by_cases ht : t ∈ Set.Ioc t₀ d
    · rw [Set.indicator_of_mem ht, hint_sub t ht]
    · rw [Set.indicator_of_notMem ht, limitIndicatorStrict_salem_eq]
      split_ifs <;> norm_num
  have hind : ∫ t in (0 : ℝ)..(2 * Real.pi),
        Set.indicator (Set.Ioc t₀ d) (fun _ ↦ (1 : ℝ)) t = d - t₀ := by
    rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
      MeasureTheory.setIntegral_indicator measurableSet_Ioc,
      MeasureTheory.setIntegral_const, smul_eq_mul, mul_one]
    have hsub : Set.Ioc (0 : ℝ) (2 * Real.pi) ∩ Set.Ioc t₀ d = Set.Ioc t₀ d :=
      Set.inter_eq_right.mpr (Set.Ioc_subset_Ioc ht0_nn hd_le)
    rw [hsub, Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith)]
  linarith

/-- Quantitative upper bound on the limit ratio integral for Example 2: for every $m \ge 1$,
$$\frac{1}{2\pi} \int_0^{2\pi} \mathbf{1}_{\{|E_m(t)| < 1\}} \, dt
  \le \frac{1}{\sqrt{2(\gamma^m + \gamma^{-m} - 2)}}.$$ -/
theorem limitRatioIntegral_salem_le {m : ℕ} (hm : 1 ≤ m) :
    limitRatioIntegral 0 4 (fun _ ↦ 2) (salemB m) ≤
      1 / Real.sqrt (2 * (salemGamma ^ m + salemGamma⁻¹ ^ m - 2)) := by
  set p := salemGamma ^ m + salemGamma⁻¹ ^ m
  set q := (salemTheta ^ m).re
  have hp_gt : 2 < p := salemGamma_pow_add_inv_gt_two hm
  have hp_pos : 0 < p - 2 := by linarith
  have hq_mem : q ∈ Set.Icc (-1 : ℝ) 1 := by
    have h := abs_two_re_salemTheta_pow_le m
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h
    exact abs_le.mp (by linarith)
  have hhalf : limitRatioIntegral 0 4 (fun _ ↦ 2) (salemB m) =
      Real.pi⁻¹ * ∫ t in (0 : ℝ)..Real.pi,
        limitIndicatorStrict 0 4 (fun _ ↦ 2) (salemB m) t := by
    rw [limitRatioIntegral_eq]
    have hsplit : ∫ t in (0 : ℝ)..(2 * Real.pi),
          limitIndicatorStrict 0 4 (fun _ ↦ 2) (salemB m) t =
        (∫ t in (0 : ℝ)..Real.pi, limitIndicatorStrict 0 4 (fun _ ↦ 2) (salemB m) t) +
        (∫ t in Real.pi..(2 * Real.pi), limitIndicatorStrict 0 4 (fun _ ↦ 2) (salemB m) t) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_limitIndicatorStrict_salem m 0 Real.pi)
        (intervalIntegrable_limitIndicatorStrict_salem m Real.pi (2 * Real.pi))).symm
    have hsec : ∫ t in Real.pi..(2 * Real.pi),
          limitIndicatorStrict 0 4 (fun _ ↦ 2) (salemB m) t =
        ∫ t in (0 : ℝ)..Real.pi, limitIndicatorStrict 0 4 (fun _ ↦ 2) (salemB m) t := by
      have hcomp := intervalIntegral.integral_comp_sub_left
        (fun t ↦ limitIndicatorStrict 0 4 (fun _ ↦ 2) (salemB m) t) (2 * Real.pi)
        (a := (0 : ℝ)) (b := Real.pi)
      rw [show 2 * Real.pi - Real.pi = Real.pi by ring,
        show 2 * Real.pi - 0 = 2 * Real.pi by ring] at hcomp
      rw [← hcomp]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      simp only [limitIndicatorStrict_salem_eq, envelope_salemB_eq, Real.cos_two_pi_sub]
    rw [hsplit, hsec]
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    field_simp [hpi]; ring
  set δ := (2 * (p - 2))⁻¹
  have hδ_pos : 0 < δ := inv_pos.mpr (by linarith)
  set uLo := max (-1 : ℝ) (q - δ)
  set uHi := min (1 : ℝ) (q + δ)
  have huLo_ge : -1 ≤ uLo := le_max_left _ _
  have huLo_le_uHi : uLo ≤ uHi :=
    (max_le hq_mem.1 (by linarith)).trans (le_min hq_mem.2 (by linarith))
  have huHi_le : uHi ≤ 1 := min_le_left _ _
  have hu_diff : uHi - uLo ≤ (p - 2)⁻¹ := by
    have h1 : uHi ≤ q + δ := min_le_right _ _
    have h2 : q - δ ≤ uLo := le_max_right _ _
    have h2δ : 2 * δ = (p - 2)⁻¹ := by dsimp [δ]; field_simp [hp_pos.ne']
    linarith
  set a := Real.arccos uHi
  set b := Real.arccos uLo
  have ha_nn : 0 ≤ a := Real.arccos_nonneg uHi
  have hb_le : b ≤ Real.pi := Real.arccos_le_pi uLo
  have hab : a ≤ b := Real.arccos_le_arccos huLo_le_uHi
  have hcos_a : Real.cos a = uHi := Real.cos_arccos (huLo_ge.trans huLo_le_uHi) huHi_le
  have hcos_b : Real.cos b = uLo := Real.cos_arccos huLo_ge (huLo_le_uHi.trans huHi_le)
  have hint_le : ∫ t in (0 : ℝ)..Real.pi,
        limitIndicatorStrict 0 4 (fun _ ↦ 2) (salemB m) t ≤ b - a := by
    have hmono : ∫ t in (0 : ℝ)..Real.pi,
          limitIndicatorStrict 0 4 (fun _ ↦ 2) (salemB m) t ≤
        ∫ t in (0 : ℝ)..Real.pi, Set.indicator (Set.Icc a b) (fun _ ↦ (1 : ℝ)) t := by
      refine intervalIntegral.integral_mono_on Real.pi_pos.le
        (intervalIntegrable_limitIndicatorStrict_salem m 0 Real.pi)
        (intervalIntegrable_indicator_one measurableSet_Icc 0 Real.pi) fun t ht ↦ ?_
      rw [limitIndicatorStrict_salem_eq]
      split_ifs with hlt
      · have hmem : t ∈ Set.Icc a b := by
          rw [envelope_salemB_eq, abs_mul] at hlt
          have hfac1 : p - 2 ≤ |2 * Real.cos t - p| := by
            have hcos_le : Real.cos t ≤ 1 := Real.cos_le_one t
            rw [abs_of_neg (by linarith)]; linarith
          have hfac2 : (p - 2) * |2 * Real.cos t - 2 * q| < 1 :=
            (mul_le_mul_of_nonneg_right hfac1 (abs_nonneg _)).trans_lt hlt
          have hcos_close : |Real.cos t - q| < δ := by
            have heq : |2 * Real.cos t - 2 * q| = 2 * |Real.cos t - q| := by
              rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            rw [heq] at hfac2
            have h2 : 2 * (p - 2) * |Real.cos t - q| < 1 := by linarith
            dsimp [δ]
            rw [← one_div]
            exact (lt_div_iff₀' (by linarith : (0 : ℝ) < 2 * (p - 2))).mpr h2
          have hcos_bounds := abs_lt.mp hcos_close
          have hlo : Real.cos b ≤ Real.cos t := by
            rw [hcos_b]; exact max_le (Real.neg_one_le_cos t) (by linarith)
          have hhi : Real.cos t ≤ Real.cos a := by
            rw [hcos_a]; exact le_min (Real.cos_le_one t) (by linarith)
          have hat : a ≤ t := by
            by_contra hlt'
            push Not at hlt'
            exact not_lt_of_ge hhi
              (Real.strictAntiOn_cos ⟨ht.1, ht.2⟩ ⟨ha_nn, hab.trans hb_le⟩ hlt')
          have htb : t ≤ b := by
            by_contra hlt'
            push Not at hlt'
            exact not_lt_of_ge hlo
              (Real.strictAntiOn_cos ⟨ha_nn.trans hab, hb_le⟩ ⟨ht.1, ht.2⟩ hlt')
          exact ⟨hat, htb⟩
        rw [Set.indicator_of_mem hmem]
      · exact Set.indicator_nonneg (fun _ _ ↦ by norm_num) t
    have hind_le : ∫ t in (0 : ℝ)..Real.pi,
          Set.indicator (Set.Icc a b) (fun _ ↦ (1 : ℝ)) t ≤ b - a := by
      rw [intervalIntegral.integral_of_le Real.pi_pos.le,
        MeasureTheory.setIntegral_indicator measurableSet_Icc,
        MeasureTheory.setIntegral_const, smul_eq_mul, mul_one, Measure.real]
      have hmeas : (volume (Set.Ioc (0 : ℝ) Real.pi ∩ Set.Icc a b)).toReal ≤
          (volume (Set.Icc a b)).toReal :=
        ENNReal.toReal_mono (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
          (measure_mono Set.inter_subset_right)
      rwa [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)] at hmeas
    exact hmono.trans hind_le
  have hcos_lb : 2 / Real.pi ^ 2 * (b - a) ^ 2 ≤ (p - 2)⁻¹ :=
    (two_div_pi_sq_mul_sq_le_cos_sub_cos ha_nn hab hb_le).trans
      (by rw [hcos_a, hcos_b]; exact hu_diff)
  have hsq_bound : ((b - a) / Real.pi) ^ 2 ≤ 1 / (2 * (p - 2)) := by
    have h1 : 2 * ((b - a) / Real.pi) ^ 2 = 2 / Real.pi ^ 2 * (b - a) ^ 2 := by ring
    have h2 : 2 * ((b - a) / Real.pi) ^ 2 ≤ (p - 2)⁻¹ := h1.symm ▸ hcos_lb
    have h3 : (p - 2)⁻¹ / 2 = 1 / (2 * (p - 2)) := by field_simp [hp_pos.ne']
    linarith
  have hba_div : (b - a) / Real.pi ≤ 1 / Real.sqrt (2 * (p - 2)) := by
    have hnn : 0 ≤ (b - a) / Real.pi := div_nonneg (by linarith) Real.pi_pos.le
    calc (b - a) / Real.pi = Real.sqrt (((b - a) / Real.pi) ^ 2) := (Real.sqrt_sq hnn).symm
      _ ≤ Real.sqrt (1 / (2 * (p - 2))) := Real.sqrt_le_sqrt hsq_bound
      _ = 1 / Real.sqrt (2 * (p - 2)) := by rw [Real.sqrt_div (by norm_num), Real.sqrt_one]
  rw [hhalf]
  have hstep : Real.pi⁻¹ * ∫ t in (0 : ℝ)..Real.pi,
        limitIndicatorStrict 0 4 (fun _ ↦ 2) (salemB m) t ≤ (b - a) / Real.pi := by
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr Real.pi_pos.le)
  exact hstep.trans hba_div

/-- Theorem 2.3 (`ThmLimit0`, `LimitRatio.tex:374-393`) at the limit-ratio integral level:
$$\lim_{m \to \infty} \frac{1}{2\pi} \int_0^{2\pi} \mathbf{1}_{\{|E_m(t)| < 1\}} \, dt = 0.$$ -/
theorem tendsto_limitRatioIntegral_salem :
    Filter.Tendsto (fun m ↦ limitRatioIntegral 0 4 (fun _ ↦ 2) (salemB m))
      Filter.atTop (𝓝 0) := by
  have hupper : Filter.Tendsto
      (fun m : ℕ ↦ 1 / Real.sqrt (2 * (salemGamma ^ m + salemGamma⁻¹ ^ m - 2)))
      Filter.atTop (𝓝 0) := by
    have hpow : Filter.Tendsto (fun m : ℕ ↦ salemGamma ^ m) Filter.atTop Filter.atTop :=
      tendsto_pow_atTop_atTop_of_one_lt salemGamma_gt_one
    have harg : Filter.Tendsto (fun m : ℕ ↦ 2 * (salemGamma ^ m + salemGamma⁻¹ ^ m - 2))
        Filter.atTop Filter.atTop := by
      refine Filter.tendsto_atTop_mono (fun m ↦ ?_)
        (((hpow.atTop_add (tendsto_const_nhds (x := (-2 : ℝ)))).congr
          fun m ↦ (sub_eq_add_neg _ _).symm).const_mul_atTop (by norm_num : (0 : ℝ) < 2))
      have hinv : 0 ≤ salemGamma⁻¹ ^ m := pow_nonneg (inv_nonneg.mpr salemGamma_pos.le) m
      linarith
    have hsqrt : Filter.Tendsto
        (fun m : ℕ ↦ Real.sqrt (2 * (salemGamma ^ m + salemGamma⁻¹ ^ m - 2)))
        Filter.atTop Filter.atTop :=
      Real.tendsto_sqrt_atTop.comp harg
    exact (tendsto_inv_atTop_zero.comp hsqrt).congr fun m ↦ (one_div _).symm
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with m _
    exact (limitRatioIntegral_salem_pos m).le
  · filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    exact limitRatioIntegral_salem_le hm

/-- Equality between `limitRatio` and `limitRatioIntegral` for the Salem family $T_{2n+8, m}$. -/
theorem limitRatio_salem_eq (m : ℕ) :
    limitRatio 0 4 (fun _ ↦ 2) (salemB m) = limitRatioIntegral 0 4 (fun _ ↦ 2) (salemB m) :=
  limitRatio_eq_limitRatioIntegral (by rw [salemB_four]; decide) (salemB_symm m)

/-- Strict positivity $LC(T_{2n+8, m}) > 0$ for every $m \in \mathbb{N}$
(`LimitRatio.tex:374-393`). -/
theorem limitRatio_salem_pos (m : ℕ) :
    0 < limitRatio 0 4 (fun _ ↦ 2) (salemB m) := by
  rw [limitRatio_salem_eq]
  exact limitRatioIntegral_salem_pos m

/-- Theorem 2.3 (`ThmLimit0`, `LimitRatio.tex:374-376`): the limit ratio of the Salem polynomial
family $T_{2n+8, m}(x)$ converges to $0$ as $m \to \infty$:
$$\lim_{m \to \infty} LC(T_{2n+8, m}) = 0.$$ -/
theorem thm_limit_zero :
    Filter.Tendsto (fun m ↦ limitRatio 0 4 (fun _ ↦ 2) (salemB m))
      Filter.atTop (𝓝 0) :=
  tendsto_limitRatioIntegral_salem.congr fun m ↦ (limitRatio_salem_eq m).symm

/-- Theorem 2.3 (`ThmLimit0`, `LimitRatio.tex:374-376`) stated explicitly in terms of
`salemSeqPoly`: $\lim_{m \to \infty} \lim_{n \to \infty} C(T_{2n+8, m}) = 0$. -/
theorem thm_limit_zero_salemSeqPoly :
    Filter.Tendsto
      (fun m ↦ Filter.limUnder Filter.atTop
        (fun n ↦ nonunimodularRatio ((salemSeqPoly m n).map (Int.castRingHom ℂ))))
      Filter.atTop (𝓝 0) := by
  refine thm_limit_zero.congr fun m ↦ ?_
  rw [limitRatio_eq]; rfl

end Papers.arxiv_2203_07710

end
