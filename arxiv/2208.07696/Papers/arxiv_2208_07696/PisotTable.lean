/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Kristensen, Oskar Mathiasen,
   "BBP-type formulas -- an elementary approach", arXiv:2208.07696,
   https://arxiv.org/abs/2208.07696. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.AlgebraicIntegers.PisotSalem

import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.Data.ZMod.Basic

/-!
# Table 2 Pisot Bases (`arXiv:2208.07696v1`, Section 4)

Formalizes the eight algebraic-integer bases, minimal polynomials over `ℤ`, decimal bounds,
irreducibility over `ℚ`, and `TauCeti.IsPisot` proofs from Table 2 of S. Kristensen and
O. Mathiasen, *"BBP-type formulas --- an elementary approach"* (`arXiv:2208.07696v1`,
`main.tex`, lines 379–396).

## Main declarations

* **Table 2 polynomials and dominant real roots**:
  `Papers.arxiv_2208_07696.table2Poly1` .. `Papers.arxiv_2208_07696.table2Poly8`,
  `Papers.arxiv_2208_07696.table2Root1` .. `Papers.arxiv_2208_07696.table2Root8` (with `_def`,
  `exists_table2Root7`, `exists_table2Root8`, `_spec`, `_eq_of_one_le`, and
  `table2Root4_eq_goldenRatio_add_one`).
* **Rational irreducibility, minimal polynomials, bounds, and Pisotness**:
  `Papers.arxiv_2208_07696.irreducible_table2Poly1_rat` ..
  `Papers.arxiv_2208_07696.irreducible_table2Poly8_rat`,
  `Papers.arxiv_2208_07696.minpoly_int_table2Root1` ..
  `Papers.arxiv_2208_07696.minpoly_int_table2Root8`,
  `Papers.arxiv_2208_07696.table2Root1_bounds` ..
  `Papers.arxiv_2208_07696.table2Root8_bounds`,
  `Papers.arxiv_2208_07696.isPisot_table2Root1` ..
  `Papers.arxiv_2208_07696.isPisot_table2Root8`.
-/

public section

namespace Papers.arxiv_2208_07696

open Polynomial

/-! ### Algebraic Integer Polynomials, Roots, Decimal Bounds, and Pisot Proofs -/

section PisotTable

/-- Integer polynomial `X ^ 2 - X - 1`. -/
noncomputable def table2Poly1 : ℤ[X] := X ^ 2 - X - 1

/-- Definitional expansion of `table2Poly1`. -/
theorem table2Poly1_def : table2Poly1 = X ^ 2 - X - 1 := by rfl

/-- Integer polynomial `X ^ 2 - 2 * X - 2`. -/
noncomputable def table2Poly2 : ℤ[X] := X ^ 2 - 2 * X - 2

/-- Definitional expansion of `table2Poly2`. -/
theorem table2Poly2_def : table2Poly2 = X ^ 2 - 2 * X - 2 := by rfl

/-- Integer polynomial `X ^ 2 - 2 * X - 1`. -/
noncomputable def table2Poly3 : ℤ[X] := X ^ 2 - 2 * X - 1

/-- Definitional expansion of `table2Poly3`. -/
theorem table2Poly3_def : table2Poly3 = X ^ 2 - 2 * X - 1 := by rfl

/-- Integer polynomial `X ^ 2 - 3 * X + 1`. -/
noncomputable def table2Poly4 : ℤ[X] := X ^ 2 - 3 * X + 1

/-- Definitional expansion of `table2Poly4`. -/
theorem table2Poly4_def : table2Poly4 = X ^ 2 - 3 * X + 1 := by rfl

/-- Integer polynomial `X ^ 2 - 3 * X - 1`. -/
noncomputable def table2Poly5 : ℤ[X] := X ^ 2 - 3 * X - 1

/-- Definitional expansion of `table2Poly5`. -/
theorem table2Poly5_def : table2Poly5 = X ^ 2 - 3 * X - 1 := by rfl

/-- Integer polynomial `X ^ 2 - 4 * X + 2`. -/
noncomputable def table2Poly6 : ℤ[X] := X ^ 2 - 4 * X + 2

/-- Definitional expansion of `table2Poly6`. -/
theorem table2Poly6_def : table2Poly6 = X ^ 2 - 4 * X + 2 := by rfl

/-- Integer polynomial `X ^ 3 - X - 1`. -/
noncomputable def table2Poly7 : ℤ[X] := X ^ 3 - X - 1

/-- Definitional expansion of `table2Poly7`. -/
theorem table2Poly7_def : table2Poly7 = X ^ 3 - X - 1 := by rfl

/-- Integer polynomial `X ^ 4 - X ^ 3 - 1`. -/
noncomputable def table2Poly8 : ℤ[X] := X ^ 4 - X ^ 3 - 1

/-- Definitional expansion of `table2Poly8`. -/
theorem table2Poly8_def : table2Poly8 = X ^ 4 - X ^ 3 - 1 := by rfl

/-- Dominant real root `Real.goldenRatio = (1 + √5) / 2` of `X ^ 2 - X - 1`. -/
noncomputable def table2Root1 : ℝ := Real.goldenRatio

/-- Definitional expansion of `table2Root1`. -/
theorem table2Root1_def : table2Root1 = Real.goldenRatio := by rfl

/-- Dominant real root `1 + √3` of `X ^ 2 - 2 * X - 2`. -/
noncomputable def table2Root2 : ℝ := 1 + √3

/-- Definitional expansion of `table2Root2`. -/
theorem table2Root2_def : table2Root2 = 1 + √3 := by rfl

/-- Dominant real root `1 + √2` of `X ^ 2 - 2 * X - 1`. -/
noncomputable def table2Root3 : ℝ := 1 + √2

/-- Definitional expansion of `table2Root3`. -/
theorem table2Root3_def : table2Root3 = 1 + √2 := by rfl

/-- Dominant real root `(3 + √5) / 2` of `X ^ 2 - 3 * X + 1`. -/
noncomputable def table2Root4 : ℝ := (3 + √5) / 2

/-- Definitional expansion of `table2Root4`. -/
theorem table2Root4_def : table2Root4 = (3 + √5) / 2 := by rfl

/-- Equality `(3 + √5) / 2 = Real.goldenRatio + 1`. -/
theorem table2Root4_eq_goldenRatio_add_one : table2Root4 = Real.goldenRatio + 1 := by
  rw [table2Root4_def, Real.goldenRatio]
  ring

/-- Dominant real root `(3 + √13) / 2` of `X ^ 2 - 3 * X - 1`. -/
noncomputable def table2Root5 : ℝ := (3 + √13) / 2

/-- Definitional expansion of `table2Root5`. -/
theorem table2Root5_def : table2Root5 = (3 + √13) / 2 := by rfl

/-- Dominant real root `2 + √2` of `X ^ 2 - 4 * X + 2`. -/
noncomputable def table2Root6 : ℝ := 2 + √2

/-- Definitional expansion of `table2Root6`. -/
theorem table2Root6_def : table2Root6 = 2 + √2 := by rfl

private lemma poly7_strictMonoOn :
    StrictMonoOn (fun x : ℝ ↦ x ^ 3 - x - 1) (Set.Ici 1) := by
  intro x hx y _ hxy
  dsimp only
  have hdiff : y ^ 3 - y - 1 - (x ^ 3 - x - 1) = (y - x) * (y ^ 2 + x * y + x ^ 2 - 1) := by ring
  have hx1 : (1 : ℝ) ≤ x := hx
  have hy1 : (1 : ℝ) < y := lt_of_le_of_lt hx1 hxy
  have hpos : 0 < (y - x) * (y ^ 2 + x * y + x ^ 2 - 1) :=
    mul_pos (sub_pos.mpr hxy) (by nlinarith)
  linarith

/-- Existence of a real root of `X ^ 3 - X - 1` in `(1.3247179, 1.3247180)`. -/
theorem exists_table2Root7 :
    ∃ x : ℝ, 1.3247179 < x ∧ x < 1.3247180 ∧ aeval x table2Poly7 = 0 := by
  let f : ℝ → ℝ := fun x ↦ x ^ 3 - x - 1
  have hcont : ContinuousOn f (Set.Icc 1.3247179 1.3247180) := by fun_prop
  have ha : f 1.3247179 < 0 := by dsimp [f]; norm_num
  have hb : 0 < f 1.3247180 := by dsimp [f]; norm_num
  obtain ⟨x, hxIcc, hfx⟩ := intermediate_value_Icc
    (by norm_num : (1.3247179 : ℝ) ≤ 1.3247180) hcont ⟨ha.le, hb.le⟩
  have hxa : x ≠ 1.3247179 := fun h ↦ by rw [h] at hfx; linarith
  have hxb : x ≠ 1.3247180 := fun h ↦ by rw [h] at hfx; linarith
  refine ⟨x, lt_of_le_of_ne hxIcc.1 hxa.symm, lt_of_le_of_ne hxIcc.2 hxb, ?_⟩
  rw [table2Poly7_def]
  simpa [f] using hfx

/-- Dominant real root of `X ^ 3 - X - 1` in `(1.3247179, 1.3247180)`. -/
noncomputable def table2Root7 : ℝ := Classical.choose exists_table2Root7

/-- Definitional expansion of `table2Root7`. -/
theorem table2Root7_def : table2Root7 = Classical.choose exists_table2Root7 := by rfl

/-- Specification of `table2Root7`: `1.3247179 < table2Root7 < 1.3247180` and
`aeval table2Root7 table2Poly7 = 0`. -/
theorem table2Root7_spec :
    1.3247179 < table2Root7 ∧ table2Root7 < 1.3247180 ∧ aeval table2Root7 table2Poly7 = 0 :=
  Classical.choose_spec exists_table2Root7

/-- Uniqueness of `table2Root7` on `[1, ∞)`: any `x ≥ 1` annihilated by `table2Poly7` equals
`table2Root7`. -/
theorem table2Root7_eq_of_one_le {x : ℝ} (hx : 1 ≤ x) (hroot : aeval x table2Poly7 = 0) :
    x = table2Root7 := by
  have hx7 : 1 ≤ table2Root7 := by linarith [table2Root7_spec.1]
  have hfx : x ^ 3 - x - 1 = 0 := by rw [table2Poly7_def] at hroot; simpa using hroot
  have hf7 : table2Root7 ^ 3 - table2Root7 - 1 = 0 := by
    have hr := table2Root7_spec.2.2; rw [table2Poly7_def] at hr; simpa using hr
  exact poly7_strictMonoOn.injOn hx hx7 (hfx.trans hf7.symm)

private lemma poly8_strictMonoOn :
    StrictMonoOn (fun x : ℝ ↦ x ^ 4 - x ^ 3 - 1) (Set.Ici 1) := by
  intro x hx y _ hxy
  dsimp only
  have hdiff : y ^ 4 - y ^ 3 - 1 - (x ^ 4 - x ^ 3 - 1) =
      (y - x) * (y ^ 3 + x * y ^ 2 + x ^ 2 * y + x ^ 3 - y ^ 2 - x * y - x ^ 2) := by ring
  have hpos : 0 < y ^ 3 + x * y ^ 2 + x ^ 2 * y + x ^ 3 - y ^ 2 - x * y - x ^ 2 := by
    have hx1 : (1 : ℝ) ≤ x := hx
    have hy1 : (1 : ℝ) < y := lt_of_le_of_lt hx1 hxy
    have hx0 : (0 : ℝ) < x := by linarith
    have hy0 : (0 : ℝ) < y := by linarith
    have hfac : y ^ 3 + x * y ^ 2 + x ^ 2 * y + x ^ 3 - y ^ 2 - x * y - x ^ 2 =
        y ^ 2 * (y - 1) + x * y * (y - 1) + x ^ 2 * (y - 1) + x ^ 3 := by ring
    have h1 : 0 < y ^ 2 * (y - 1) := mul_pos (sq_pos_of_pos hy0) (sub_pos.mpr hy1)
    have h2 : 0 ≤ x * y * (y - 1) := mul_nonneg (mul_nonneg hx0.le hy0.le) (sub_pos.mpr hy1).le
    have h3 : 0 ≤ x ^ 2 * (y - 1) := mul_nonneg (sq_pos_of_pos hx0).le (sub_pos.mpr hy1).le
    have h4 : 0 < x ^ 3 := pow_pos hx0 3
    linarith
  have hmul : 0 < (y - x) * (y ^ 3 + x * y ^ 2 + x ^ 2 * y + x ^ 3 - y ^ 2 - x * y - x ^ 2) :=
    mul_pos (sub_pos.mpr hxy) hpos
  linarith

/-- Existence of a real root of `X ^ 4 - X ^ 3 - 1` in `(1.380277569, 1.380277570)`. -/
theorem exists_table2Root8 :
    ∃ x : ℝ, 1.380277569 < x ∧ x < 1.380277570 ∧ aeval x table2Poly8 = 0 := by
  let f : ℝ → ℝ := fun x ↦ x ^ 4 - x ^ 3 - 1
  have hcont : ContinuousOn f (Set.Icc 1.380277569 1.380277570) := by fun_prop
  have ha : f 1.380277569 < 0 := by dsimp [f]; norm_num
  have hb : 0 < f 1.380277570 := by dsimp [f]; norm_num
  obtain ⟨x, hxIcc, hfx⟩ := intermediate_value_Icc
    (by norm_num : (1.380277569 : ℝ) ≤ 1.380277570) hcont ⟨ha.le, hb.le⟩
  have hxa : x ≠ 1.380277569 := fun h ↦ by rw [h] at hfx; linarith
  have hxb : x ≠ 1.380277570 := fun h ↦ by rw [h] at hfx; linarith
  refine ⟨x, lt_of_le_of_ne hxIcc.1 hxa.symm, lt_of_le_of_ne hxIcc.2 hxb, ?_⟩
  rw [table2Poly8_def]
  simpa [f] using hfx

/-- Dominant real root of `X ^ 4 - X ^ 3 - 1` in `(1.380277569, 1.380277570)`. -/
noncomputable def table2Root8 : ℝ := Classical.choose exists_table2Root8

/-- Definitional expansion of `table2Root8`. -/
theorem table2Root8_def : table2Root8 = Classical.choose exists_table2Root8 := by rfl

/-- Specification of `table2Root8`: `1.380277569 < table2Root8 < 1.380277570` and
`aeval table2Root8 table2Poly8 = 0`. -/
theorem table2Root8_spec :
    1.380277569 < table2Root8 ∧ table2Root8 < 1.380277570 ∧ aeval table2Root8 table2Poly8 = 0 :=
  Classical.choose_spec exists_table2Root8

/-- Uniqueness of `table2Root8` on `[1, ∞)`: any `x ≥ 1` annihilated by `table2Poly8` equals
`table2Root8`. -/
theorem table2Root8_eq_of_one_le {x : ℝ} (hx : 1 ≤ x) (hroot : aeval x table2Poly8 = 0) :
    x = table2Root8 := by
  have hx8 : 1 ≤ table2Root8 := by linarith [table2Root8_spec.1]
  have hfx : x ^ 4 - x ^ 3 - 1 = 0 := by rw [table2Poly8_def] at hroot; simpa using hroot
  have hf8 : table2Root8 ^ 4 - table2Root8 ^ 3 - 1 = 0 := by
    have hr := table2Root8_spec.2.2; rw [table2Poly8_def] at hr; simpa using hr
  exact poly8_strictMonoOn.injOn hx hx8 (hfx.trans hf8.symm)

private lemma monic_irreducible_of_zmod2 {p : ℤ[X]} (hp : p.Monic) (hdeg : 0 < p.natDegree)
    (hmod : ∀ q r : (ZMod 2)[X],
      p.map (Int.castRingHom (ZMod 2)) = q * r → q.natDegree = 0 ∨ r.natDegree = 0) :
    Irreducible (p.map (algebraMap ℤ ℚ)) := by
  have hirr2 : Irreducible (p.map (Int.castRingHom (ZMod 2))) := by
    have hmon2 : (p.map (Int.castRingHom (ZMod 2))).Monic := hp.map _
    have hdeg2 : (p.map (Int.castRingHom (ZMod 2))).natDegree = p.natDegree := hp.natDegree_map _
    have hnu : ¬ IsUnit (p.map (Int.castRingHom (ZMod 2))) := by
      intro hu
      have := Polynomial.natDegree_eq_zero_of_isUnit hu
      omega
    refine ⟨hnu, fun q r hqr ↦ ?_⟩
    have hne : p.map (Int.castRingHom (ZMod 2)) ≠ 0 := hmon2.ne_zero
    have hq0 : q ≠ 0 := fun hq ↦ hne (by rw [hqr, hq, zero_mul])
    have hr0 : r ≠ 0 := fun hr ↦ hne (by rw [hqr, hr, mul_zero])
    rcases hmod q r hqr with hq | hr
    · have hql : q.coeff 0 ≠ 0 := by
        have hlc := leadingCoeff_ne_zero.mpr hq0
        rwa [leadingCoeff, hq] at hlc
      exact Or.inl (Polynomial.isUnit_iff.mpr ⟨q.coeff 0, isUnit_iff_ne_zero.mpr hql,
        (Polynomial.eq_C_of_natDegree_eq_zero hq).symm⟩)
    · have hrl : r.coeff 0 ≠ 0 := by
        have hlc := leadingCoeff_ne_zero.mpr hr0
        rwa [leadingCoeff, hr] at hlc
      exact Or.inr (Polynomial.isUnit_iff.mpr ⟨r.coeff 0, isUnit_iff_ne_zero.mpr hrl,
        (Polynomial.eq_C_of_natDegree_eq_zero hr).symm⟩)
  exact hp.irreducible_iff_irreducible_map_fraction_map.mp
    (hp.irreducible_of_irreducible_map (Int.castRingHom (ZMod 2)) p hirr2)

private lemma zmod2_eq_one_of_ne_zero : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide

private lemma zmod2_eq_zero_or_one : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide

private lemma zmod2_poly_deg1_root {f : (ZMod 2)[X]} (hf : f.natDegree = 1) :
    ∃ x : ZMod 2, f.IsRoot x := by
  have hlc : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr fun h0 ↦ by simp [h0] at hf
  rw [leadingCoeff, hf] at hlc
  have hlead : f.coeff 1 = 1 := zmod2_eq_one_of_ne_zero (f.coeff 1) hlc
  have hsum := f.as_sum_range_C_mul_X_pow
  rw [hf, Finset.sum_range_succ, Finset.sum_range_one, hlead] at hsum
  have hroot : (C (f.coeff 0) * X ^ 0 + C 1 * X ^ 1).eval (f.coeff 0) = 0 := by
    simp only [eval_add, eval_mul, eval_C, eval_X, pow_zero, mul_one, pow_one, one_mul]
    rcases zmod2_eq_zero_or_one (f.coeff 0) with h0 | h0 <;> (rw [h0]; decide)
  refine ⟨f.coeff 0, ?_⟩
  rw [Polynomial.IsRoot]
  conv_lhs => arg 2; rw [hsum]
  exact hroot

private lemma zmod2_irreducible_of_deg_le_three {p : ℤ[X]} (hp : p.Monic)
    (hdeg1 : 1 ≤ p.natDegree) (hdeg3 : p.natDegree ≤ 3)
    (h0 : (p.map (Int.castRingHom (ZMod 2))).eval 0 ≠ 0)
    (h1 : (p.map (Int.castRingHom (ZMod 2))).eval 1 ≠ 0) :
    Irreducible (p.map (algebraMap ℤ ℚ)) := by
  refine monic_irreducible_of_zmod2 hp hdeg1 fun q r hqr ↦ ?_
  have hmon2 : (p.map (Int.castRingHom (ZMod 2))).Monic := hp.map _
  have hdeg2 : (p.map (Int.castRingHom (ZMod 2))).natDegree = p.natDegree := hp.natDegree_map _
  have hne : p.map (Int.castRingHom (ZMod 2)) ≠ 0 := hmon2.ne_zero
  have hq0 : q ≠ 0 := fun hq ↦ hne (by rw [hqr, hq, zero_mul])
  have hr0 : r ≠ 0 := fun hr ↦ hne (by rw [hqr, hr, mul_zero])
  have hsum_deg : q.natDegree + r.natDegree = p.natDegree := by
    rw [← hdeg2, hqr, Polynomial.natDegree_mul hq0 hr0]
  by_contra! hpos
  have hdeg_one : q.natDegree = 1 ∨ r.natDegree = 1 := by omega
  have hroot_mem : ∀ f : (ZMod 2)[X], f ∣ p.map (Int.castRingHom (ZMod 2)) →
      f.natDegree = 1 → False := by
    intro f hfd hf1
    obtain ⟨x, hx⟩ := zmod2_poly_deg1_root hf1
    have hpx := eval_eq_zero_of_dvd_of_eval_eq_zero hfd hx
    rcases zmod2_eq_zero_or_one x with rfl | rfl
    · exact h0 hpx
    · exact h1 hpx
  rcases hdeg_one with hq1 | hr1
  · exact hroot_mem q ⟨r, hqr⟩ hq1
  · exact hroot_mem r ⟨q, by rw [hqr, mul_comm]⟩ hr1

private lemma irreducible_eisenstein_two {p : ℤ[X]} (hp : p.Monic) (hdeg : 1 ≤ p.natDegree)
    (hcoeff : ∀ n < p.natDegree, (2 : ℤ) ∣ p.coeff n) (hconst : ¬ (4 : ℤ) ∣ p.coeff 0) :
    Irreducible (p.map (algebraMap ℤ ℚ)) := by
  have heis : p.IsEisensteinAt (Ideal.span {(2 : ℤ)}) := by
    refine ⟨by rw [hp.leadingCoeff, Ideal.mem_span_singleton]; norm_num, ?_, ?_⟩
    · intro n hn
      rw [Ideal.mem_span_singleton]
      exact hcoeff n hn
    · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      simpa using hconst
  have hirr := heis.irreducible
    (by rw [Ideal.span_singleton_prime (by norm_num)]; exact Int.prime_two) hp.isPrimitive
    (by omega)
  exact hp.irreducible_iff_irreducible_map_fraction_map.mp hirr

/-- `table2Poly1` (`X ^ 2 - X - 1`) is irreducible over `ℚ`. -/
theorem irreducible_table2Poly1_rat :
    Irreducible (table2Poly1.map (algebraMap ℤ ℚ)) := by
  rw [table2Poly1_def]
  have hm : (X ^ 2 - X - 1 : ℤ[X]).Monic := by monicity!
  have hd : (X ^ 2 - X - 1 : ℤ[X]).natDegree = 2 := by compute_degree!
  refine zmod2_irreducible_of_deg_le_three hm (by omega) (by omega) ?_ ?_ <;>
    simp [eval_sub, eval_pow, eval_X]

/-- `table2Poly2` (`X ^ 2 - 2 * X - 2`) is irreducible over `ℚ`. -/
theorem irreducible_table2Poly2_rat :
    Irreducible (table2Poly2.map (algebraMap ℤ ℚ)) := by
  rw [table2Poly2_def]
  have hm : (X ^ 2 - 2 * X - 2 : ℤ[X]).Monic := by monicity!
  have hd : (X ^ 2 - 2 * X - 2 : ℤ[X]).natDegree = 2 := by compute_degree!
  refine irreducible_eisenstein_two hm (by omega) (fun n hn ↦ ?_) ?_
  · rw [hd] at hn
    interval_cases n <;> simp [coeff_X_pow, coeff_X, coeff_ofNat_mul]
  · simp [coeff_X_pow, coeff_X]

/-- `table2Poly3` (`X ^ 2 - 2 * X - 1`) is irreducible over `ℚ`. -/
theorem irreducible_table2Poly3_rat :
    Irreducible (table2Poly3.map (algebraMap ℤ ℚ)) := by
  have hint : IsIntegral ℤ (1 + √2) := TauCeti.isPisot_one_add_sqrt_two.isIntegral
  have hmin : minpoly ℚ (1 + √2) = table2Poly3.map (algebraMap ℤ ℚ) := by
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hint, minpoly_int_one_add_sqrt_two,
      table2Poly3_def]
  rw [← hmin]
  exact minpoly.irreducible hint.tower_top

/-- `table2Poly4` (`X ^ 2 - 3 * X + 1`) is irreducible over `ℚ`. -/
theorem irreducible_table2Poly4_rat :
    Irreducible (table2Poly4.map (algebraMap ℤ ℚ)) := by
  rw [table2Poly4_def]
  have hm : (X ^ 2 - 3 * X + 1 : ℤ[X]).Monic := by monicity!
  have hd : (X ^ 2 - 3 * X + 1 : ℤ[X]).natDegree = 2 := by compute_degree!
  refine zmod2_irreducible_of_deg_le_three hm (by omega) (by omega) ?_ ?_
  · simp [eval_add, eval_sub, eval_mul, eval_pow, eval_X]
  · simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow, map_X,
      Polynomial.map_mul, Polynomial.map_ofNat, Polynomial.map_one, eval_add, eval_sub, eval_pow,
      eval_X, one_pow, eval_mul, eval_ofNat, mul_one, eval_one, ne_eq]
    decide

/-- `table2Poly5` (`X ^ 2 - 3 * X - 1`) is irreducible over `ℚ`. -/
theorem irreducible_table2Poly5_rat :
    Irreducible (table2Poly5.map (algebraMap ℤ ℚ)) := by
  rw [table2Poly5_def]
  have hm : (X ^ 2 - 3 * X - 1 : ℤ[X]).Monic := by monicity!
  have hd : (X ^ 2 - 3 * X - 1 : ℤ[X]).natDegree = 2 := by compute_degree!
  refine zmod2_irreducible_of_deg_le_three hm (by omega) (by omega) ?_ ?_
  · simp [eval_sub, eval_mul, eval_pow, eval_X]
  · simp only [Polynomial.map_sub, Polynomial.map_pow, map_X, Polynomial.map_mul,
      Polynomial.map_ofNat, Polynomial.map_one, eval_sub, eval_pow, eval_X, one_pow, eval_mul,
      eval_ofNat, mul_one, eval_one, ne_eq]
    decide

/-- `table2Poly6` (`X ^ 2 - 4 * X + 2`) is irreducible over `ℚ`. -/
theorem irreducible_table2Poly6_rat :
    Irreducible (table2Poly6.map (algebraMap ℤ ℚ)) := by
  rw [table2Poly6_def]
  have hm : (X ^ 2 - 4 * X + 2 : ℤ[X]).Monic := by monicity!
  have hd : (X ^ 2 - 4 * X + 2 : ℤ[X]).natDegree = 2 := by compute_degree!
  refine irreducible_eisenstein_two hm (by omega) (fun n hn ↦ ?_) ?_
  · rw [hd] at hn
    interval_cases n <;> simp [coeff_X_pow, coeff_X, coeff_ofNat_mul]
  · simp [coeff_X_pow, coeff_X]

/-- `table2Poly7` (`X ^ 3 - X - 1`) is irreducible over `ℚ`. -/
theorem irreducible_table2Poly7_rat :
    Irreducible (table2Poly7.map (algebraMap ℤ ℚ)) := by
  rw [table2Poly7_def]
  have hm : (X ^ 3 - X - 1 : ℤ[X]).Monic := by monicity!
  have hd : (X ^ 3 - X - 1 : ℤ[X]).natDegree = 3 := by compute_degree!
  refine zmod2_irreducible_of_deg_le_three hm (by omega) (by omega) ?_ ?_ <;>
    simp [eval_sub, eval_pow, eval_X]

/-- `table2Poly8` (`X ^ 4 - X ^ 3 - 1`) is irreducible over `ℚ`. -/
theorem irreducible_table2Poly8_rat :
    Irreducible (table2Poly8.map (algebraMap ℤ ℚ)) := by
  rw [table2Poly8_def]
  have hm : (X ^ 4 - X ^ 3 - 1 : ℤ[X]).Monic := by monicity!
  have hd : (X ^ 4 - X ^ 3 - 1 : ℤ[X]).natDegree = 4 := by compute_degree!
  refine monic_irreducible_of_zmod2 hm (by omega) fun q r hqr ↦ ?_
  have hmon2 : ((X ^ 4 - X ^ 3 - 1 : ℤ[X]).map (Int.castRingHom (ZMod 2))).Monic := hm.map _
  have hdeg2 : ((X ^ 4 - X ^ 3 - 1 : ℤ[X]).map (Int.castRingHom (ZMod 2))).natDegree = 4 := by
    rw [hm.natDegree_map, hd]
  have hne : ((X ^ 4 - X ^ 3 - 1 : ℤ[X]).map (Int.castRingHom (ZMod 2))) ≠ 0 := hmon2.ne_zero
  have hq0 : q ≠ 0 := fun hq ↦ hne (by rw [hqr, hq, zero_mul])
  have hr0 : r ≠ 0 := fun hr ↦ hne (by rw [hqr, hr, mul_zero])
  have hsum_deg : q.natDegree + r.natDegree = 4 := by
    rw [← hdeg2, hqr, Polynomial.natDegree_mul hq0 hr0]
  by_contra! hpos
  have hroot_mem : ∀ f : (ZMod 2)[X],
      f ∣ ((X ^ 4 - X ^ 3 - 1 : ℤ[X]).map (Int.castRingHom (ZMod 2))) →
      f.natDegree = 1 → False := by
    intro f hfd hf1
    obtain ⟨x, hx⟩ := zmod2_poly_deg1_root hf1
    have hpx := eval_eq_zero_of_dvd_of_eval_eq_zero hfd hx
    rcases zmod2_eq_zero_or_one x with rfl | rfl <;> simp at hpx
  by_cases hq1 : q.natDegree = 1
  · exact hroot_mem q ⟨r, hqr⟩ hq1
  by_cases hr1 : r.natDegree = 1
  · exact hroot_mem r ⟨q, by rw [hqr, mul_comm]⟩ hr1
  have hq2 : q.natDegree = 2 := by omega
  have hr2 : r.natDegree = 2 := by omega
  have hqlc : q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hq0
  have hrlc : r.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hr0
  rw [leadingCoeff, hq2] at hqlc
  rw [leadingCoeff, hr2] at hrlc
  have hql : q.coeff 2 = 1 := zmod2_eq_one_of_ne_zero (q.coeff 2) hqlc
  have hrl : r.coeff 2 = 1 := zmod2_eq_one_of_ne_zero (r.coeff 2) hrlc
  have hq_eq : q = C (q.coeff 0) + C (q.coeff 1) * X + X ^ 2 := by
    have h := q.as_sum_range_C_mul_X_pow
    rw [hq2, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, hql] at h
    simpa [← add_assoc] using h
  have hr_eq : r = C (r.coeff 0) + C (r.coeff 1) * X + X ^ 2 := by
    have h := r.as_sum_range_C_mul_X_pow
    rw [hr2, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, hrl] at h
    simpa [← add_assoc] using h
  have hev0 := congrArg (fun f : (ZMod 2)[X] ↦ f.eval 0) hqr
  have hev1 := congrArg (fun f : (ZMod 2)[X] ↦ f.eval 1) hqr
  simp only [eval_mul, eval_map] at hev0 hev1
  simp only [eval₂_sub, eval₂_pow, eval₂_X, eval₂_one] at hev0 hev1
  have hq0_ne : q.eval 0 ≠ 0 := fun h ↦ by
    rw [h, zero_mul] at hev0
    exact absurd hev0 (by decide)
  have hr0_ne : r.eval 0 ≠ 0 := fun h ↦ by
    rw [h, mul_zero] at hev0
    exact absurd hev0 (by decide)
  have hq1_ne : q.eval 1 ≠ 0 := fun h ↦ by
    rw [h, zero_mul] at hev1
    exact absurd hev1 (by decide)
  have hr1_ne : r.eval 1 ≠ 0 := fun h ↦ by
    rw [h, mul_zero] at hev1
    exact absurd hev1 (by decide)
  have hq0_eq : q.eval 0 = q.coeff 0 := by conv_lhs => rw [hq_eq]; simp
  have hr0_eq : r.eval 0 = r.coeff 0 := by conv_lhs => rw [hr_eq]; simp
  have hb1 : q.coeff 0 = 1 := zmod2_eq_one_of_ne_zero _ (hq0_eq ▸ hq0_ne)
  have hd1 : r.coeff 0 = 1 := zmod2_eq_one_of_ne_zero _ (hr0_eq ▸ hr0_ne)
  have hq1_eq : q.eval 1 = q.coeff 1 := by
    conv_lhs => rw [hq_eq]
    rw [eval_add, eval_add, eval_C, eval_mul, eval_C, eval_X, eval_pow, eval_X,
      hb1, mul_one, one_pow, add_comm 1 (q.coeff 1), add_assoc]
    have h2 : (1 + 1 : ZMod 2) = 0 := by decide
    rw [h2, add_zero]
  have hr1_eq : r.eval 1 = r.coeff 1 := by
    conv_lhs => rw [hr_eq]
    rw [eval_add, eval_add, eval_C, eval_mul, eval_C, eval_X, eval_pow, eval_X,
      hd1, mul_one, one_pow, add_comm 1 (r.coeff 1), add_assoc]
    have h2 : (1 + 1 : ZMod 2) = 0 := by decide
    rw [h2, add_zero]
  have ha1 : q.coeff 1 = 1 := zmod2_eq_one_of_ne_zero _ (hq1_eq ▸ hq1_ne)
  have hc1 : r.coeff 1 = 1 := zmod2_eq_one_of_ne_zero _ (hr1_eq ▸ hr1_ne)
  rw [hq_eq, hb1, ha1, hr_eq, hd1, hc1, map_one, one_mul] at hqr
  have hprod : (1 + X + X ^ 2 : (ZMod 2)[X]) * (1 + X + X ^ 2) = 1 + X ^ 2 + X ^ 4 := by
    have h2 : (2 : (ZMod 2)[X]) = 0 := by
      rw [← Polynomial.C_ofNat, show (2 : ZMod 2) = 0 by decide, map_zero]
    have h3 : (3 : (ZMod 2)[X]) = 1 := by
      rw [← Polynomial.C_ofNat, show (3 : ZMod 2) = 1 by decide, map_one]
    calc (1 + X + X ^ 2 : (ZMod 2)[X]) * (1 + X + X ^ 2)
        = 1 + 2 * X + 3 * X ^ 2 + 2 * X ^ 3 + X ^ 4 := by ring
      _ = 1 + X ^ 2 + X ^ 4 := by rw [h2, h3]; ring
  rw [hprod] at hqr
  have hc3 := congrArg (fun f : (ZMod 2)[X] ↦ f.coeff 3) hqr
  simp only [Polynomial.map_sub, Polynomial.map_pow, map_X, Polynomial.map_one, coeff_sub,
    coeff_add, coeff_X_pow, coeff_one] at hc3
  exact absurd hc3 (by decide)

private lemma sqrt_bounds_of_sq {n a b : ℝ} (hb0 : 0 < b) (ha : a ^ 2 < n) (hb : n < b ^ 2) :
    a < √n ∧ √n < b :=
  ⟨Real.lt_sqrt_of_sq_lt ha, Real.sqrt_lt' hb0 |>.mpr hb⟩

/-- Decimal bounds `1.618033 < table2Root1 < 1.618034`. -/
theorem table2Root1_bounds : 1.618033 < table2Root1 ∧ table2Root1 < 1.618034 := by
  have hs := sqrt_bounds_of_sq (n := 5) (a := 2.236066) (b := 2.236068)
    (by norm_num) (by norm_num) (by norm_num)
  rw [table2Root1_def, Real.goldenRatio]
  constructor <;> linarith

/-- Decimal bounds `2.732050 < table2Root2 < 2.732051`. -/
theorem table2Root2_bounds : 2.732050 < table2Root2 ∧ table2Root2 < 2.732051 := by
  have hs := sqrt_bounds_of_sq (n := 3) (a := 1.732050) (b := 1.732051)
    (by norm_num) (by norm_num) (by norm_num)
  rw [table2Root2_def]
  constructor <;> linarith

/-- Decimal bounds `2.414213 < table2Root3 < 2.414214`. -/
theorem table2Root3_bounds : 2.414213 < table2Root3 ∧ table2Root3 < 2.414214 := by
  have hs := sqrt_bounds_of_sq (n := 2) (a := 1.414213) (b := 1.414214)
    (by norm_num) (by norm_num) (by norm_num)
  rw [table2Root3_def]
  constructor <;> linarith

/-- Decimal bounds `2.618033 < table2Root4 < 2.618034`. -/
theorem table2Root4_bounds : 2.618033 < table2Root4 ∧ table2Root4 < 2.618034 := by
  rw [table2Root4_eq_goldenRatio_add_one]
  obtain ⟨h1, h2⟩ := table2Root1_bounds
  rw [table2Root1_def] at h1 h2
  constructor <;> linarith

/-- Decimal bounds `3.302775 < table2Root5 < 3.302776`. -/
theorem table2Root5_bounds : 3.302775 < table2Root5 ∧ table2Root5 < 3.302776 := by
  have hs := sqrt_bounds_of_sq (n := 13) (a := 3.605550) (b := 3.605552)
    (by norm_num) (by norm_num) (by norm_num)
  rw [table2Root5_def]
  constructor <;> linarith

/-- Decimal bounds `3.414213 < table2Root6 < 3.414214`. -/
theorem table2Root6_bounds : 3.414213 < table2Root6 ∧ table2Root6 < 3.414214 := by
  obtain ⟨h1, h2⟩ := table2Root3_bounds
  rw [table2Root3_def] at h1 h2
  rw [table2Root6_def]
  constructor <;> linarith

/-- Decimal bounds `1.3247179 < table2Root7 < 1.3247180`. -/
theorem table2Root7_bounds : 1.3247179 < table2Root7 ∧ table2Root7 < 1.3247180 :=
  ⟨table2Root7_spec.1, table2Root7_spec.2.1⟩

/-- Decimal bounds `1.380277569 < table2Root8 < 1.380277570`. -/
theorem table2Root8_bounds : 1.380277569 < table2Root8 ∧ table2Root8 < 1.380277570 :=
  ⟨table2Root8_spec.1, table2Root8_spec.2.1⟩

private lemma isPisot_of_sum_prod {p : ℤ[X]} (b c : ℤ)
    (hp : p = X ^ 2 + (b : ℤ[X]) * X + (c : ℤ[X])) (hpm : p.Monic) (β β' : ℝ)
    (hsum : β + β' = -(b : ℝ)) (hprod : β * β' = (c : ℝ)) (hβ : 1 < β) (hβ' : |β'| < 1) :
    TauCeti.IsPisot β := by
  have haeval : aeval β p = 0 := by
    rw [hp]
    simp only [map_add, map_mul, map_pow, aeval_X, map_intCast]
    have hsum' : (b : ℝ) = -(β + β') := by linarith
    have hprod' : (c : ℝ) = β * β' := hprod.symm
    rw [hsum', hprod']
    ring
  have hfacR : p.map (algebraMap ℤ ℝ) = (X - C β) * (X - C β') := by
    rw [hp]
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, map_X,
      Polynomial.map_intCast]
    rw [← C_eq_intCast b, ← C_eq_intCast c]
    have hsum' : (b : ℝ) = -(β + β') := by linarith
    have hprod' : (c : ℝ) = β * β' := hprod.symm
    rw [hsum', hprod']
    simp only [map_neg, map_add, map_mul]
    ring
  have hfac : p.map (algebraMap ℤ ℂ) = (X - C (β : ℂ)) * (X - C (β' : ℂ)) := by
    have hcomp : algebraMap ℤ ℂ = (algebraMap ℝ ℂ).comp (algebraMap ℤ ℝ) := Subsingleton.elim _ _
    rw [hcomp, ← Polynomial.map_map, hfacR, Polynomial.map_mul, Polynomial.map_sub,
      Polynomial.map_sub, map_X, map_C, map_C]
    rfl
  refine TauCeti.IsPisot.of_monic hpm haeval hβ fun z hz hne ↦ ?_
  rw [mem_aroots, ← eval_map_algebraMap, hfac] at hz
  simp only [eval_mul, eval_sub, eval_X, eval_C, mul_eq_zero, sub_eq_zero] at hz
  rcases hz.2 with rfl | rfl
  · exact absurd rfl hne
  · rwa [Complex.norm_real, Real.norm_eq_abs]

/-- Minimal polynomial of `table2Root1` (`Real.goldenRatio`) over `ℤ` is `X ^ 2 - X - 1`. -/
theorem minpoly_int_table2Root1 : minpoly ℤ table2Root1 = table2Poly1 := by
  rw [table2Root1_def, table2Poly1_def]
  refine minpoly_int_eq_of_irreducible_rat (by monicity!)
    (table2Poly1_def ▸ irreducible_table2Poly1_rat) ?_
  simp [Real.goldenRatio_sq]

/-- `table2Root1` (`Real.goldenRatio`) is a Pisot number. -/
theorem isPisot_table2Root1 : TauCeti.IsPisot table2Root1 :=
  table2Root1_def ▸ TauCeti.isPisot_goldenRatio

/-- Minimal polynomial of `table2Root2` (`1 + √3`) over `ℤ` is `X ^ 2 - 2 * X - 2`. -/
theorem minpoly_int_table2Root2 : minpoly ℤ table2Root2 = table2Poly2 := by
  rw [table2Root2_def, table2Poly2_def]
  refine minpoly_int_eq_of_irreducible_rat (by monicity!)
    (table2Poly2_def ▸ irreducible_table2Poly2_rat) ?_
  have hsq : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  simp only [map_sub, map_mul, map_pow, aeval_X, map_ofNat]
  linear_combination hsq

/-- `table2Root2` (`1 + √3`) is a Pisot number. -/
theorem isPisot_table2Root2 : TauCeti.IsPisot table2Root2 := by
  have hm : table2Poly2.Monic := by rw [table2Poly2_def]; monicity!
  have hp : table2Poly2 = X ^ 2 + ((-2 : ℤ) : ℤ[X]) * X + ((-2 : ℤ) : ℤ[X]) := by
    rw [table2Poly2_def]; push_cast; ring
  have hs := sqrt_bounds_of_sq (n := 3) (a := 1) (b := 2) (by norm_num) (by norm_num) (by norm_num)
  have hsq : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [table2Root2_def]
  exact isPisot_of_sum_prod (-2) (-2) hp hm (1 + √3) (1 - √3) (by push_cast; ring)
    (by push_cast; linear_combination -hsq) (by linarith [hs.1])
    (abs_lt.mpr ⟨by linarith [hs.2], by linarith [hs.1]⟩)

/-- Minimal polynomial of `table2Root3` (`1 + √2`) over `ℤ` is `X ^ 2 - 2 * X - 1`. -/
theorem minpoly_int_table2Root3 : minpoly ℤ table2Root3 = table2Poly3 := by
  rw [table2Root3_def, table2Poly3_def, minpoly_int_one_add_sqrt_two]

/-- `table2Root3` (`1 + √2`) is a Pisot number. -/
theorem isPisot_table2Root3 : TauCeti.IsPisot table2Root3 :=
  table2Root3_def ▸ TauCeti.isPisot_one_add_sqrt_two

/-- Minimal polynomial of `table2Root4` (`(3 + √5) / 2`) over `ℤ` is `X ^ 2 - 3 * X + 1`. -/
theorem minpoly_int_table2Root4 : minpoly ℤ table2Root4 = table2Poly4 := by
  rw [table2Root4_def, table2Poly4_def]
  refine minpoly_int_eq_of_irreducible_rat (by monicity!)
    (table2Poly4_def ▸ irreducible_table2Poly4_rat) ?_
  have hsq : √5 ^ 2 = (5 : ℝ) := Real.sq_sqrt (by norm_num)
  simp only [map_add, map_sub, map_mul, map_pow, aeval_X, map_ofNat, map_one]
  linear_combination (1 / 4 : ℝ) * hsq

/-- `table2Root4` (`(3 + √5) / 2`) is a Pisot number. -/
theorem isPisot_table2Root4 : TauCeti.IsPisot table2Root4 := by
  have hm : table2Poly4.Monic := by rw [table2Poly4_def]; monicity!
  have hp : table2Poly4 = X ^ 2 + ((-3 : ℤ) : ℤ[X]) * X + ((1 : ℤ) : ℤ[X]) := by
    rw [table2Poly4_def]; push_cast; ring
  have hs := sqrt_bounds_of_sq (n := 5) (a := 2) (b := 3) (by norm_num) (by norm_num) (by norm_num)
  have hsq : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  rw [table2Root4_def]
  exact isPisot_of_sum_prod (-3) 1 hp hm ((3 + √5) / 2) ((3 - √5) / 2) (by push_cast; ring)
    (by push_cast; linear_combination -(1 / 4 : ℝ) * hsq) (by linarith [hs.1])
    (abs_lt.mpr ⟨by linarith [hs.2], by linarith [hs.1]⟩)

/-- Minimal polynomial of `table2Root5` (`(3 + √13) / 2`) over `ℤ` is `X ^ 2 - 3 * X - 1`. -/
theorem minpoly_int_table2Root5 : minpoly ℤ table2Root5 = table2Poly5 := by
  rw [table2Root5_def, table2Poly5_def]
  refine minpoly_int_eq_of_irreducible_rat (by monicity!)
    (table2Poly5_def ▸ irreducible_table2Poly5_rat) ?_
  have hsq : √13 ^ 2 = (13 : ℝ) := Real.sq_sqrt (by norm_num)
  simp only [map_sub, map_mul, map_pow, aeval_X, map_ofNat, map_one]
  linear_combination (1 / 4 : ℝ) * hsq

/-- `table2Root5` (`(3 + √13) / 2`) is a Pisot number. -/
theorem isPisot_table2Root5 : TauCeti.IsPisot table2Root5 := by
  have hm : table2Poly5.Monic := by rw [table2Poly5_def]; monicity!
  have hp : table2Poly5 = X ^ 2 + ((-3 : ℤ) : ℤ[X]) * X + ((-1 : ℤ) : ℤ[X]) := by
    rw [table2Poly5_def]; push_cast; ring
  have hs := sqrt_bounds_of_sq (n := 13) (a := 3) (b := 4)
    (by norm_num) (by norm_num) (by norm_num)
  have hsq : √13 ^ 2 = 13 := Real.sq_sqrt (by norm_num)
  rw [table2Root5_def]
  exact isPisot_of_sum_prod (-3) (-1) hp hm ((3 + √13) / 2) ((3 - √13) / 2)
    (by push_cast; ring) (by push_cast; linear_combination -(1 / 4 : ℝ) * hsq)
    (by linarith [hs.1]) (abs_lt.mpr ⟨by linarith [hs.2], by linarith [hs.1]⟩)

/-- Minimal polynomial of `table2Root6` (`2 + √2`) over `ℤ` is `X ^ 2 - 4 * X + 2`. -/
theorem minpoly_int_table2Root6 : minpoly ℤ table2Root6 = table2Poly6 := by
  rw [table2Root6_def, table2Poly6_def]
  refine minpoly_int_eq_of_irreducible_rat (by monicity!)
    (table2Poly6_def ▸ irreducible_table2Poly6_rat) ?_
  have hsq : √2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  simp only [map_add, map_sub, map_mul, map_pow, aeval_X, map_ofNat]
  linear_combination hsq

/-- `table2Root6` (`2 + √2`) is a Pisot number. -/
theorem isPisot_table2Root6 : TauCeti.IsPisot table2Root6 := by
  have hm : table2Poly6.Monic := by rw [table2Poly6_def]; monicity!
  have hp : table2Poly6 = X ^ 2 + ((-4 : ℤ) : ℤ[X]) * X + ((2 : ℤ) : ℤ[X]) := by
    rw [table2Poly6_def]; push_cast; ring
  have hs := sqrt_bounds_of_sq (n := 2) (a := 1) (b := 2) (by norm_num) (by norm_num) (by norm_num)
  have hsq : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [table2Root6_def]
  exact isPisot_of_sum_prod (-4) 2 hp hm (2 + √2) (2 - √2) (by push_cast; ring)
    (by push_cast; linear_combination -hsq) (by linarith [hs.1])
    (abs_lt.mpr ⟨by linarith [hs.2], by linarith [hs.1]⟩)

/-- Minimal polynomial of `table2Root7` over `ℤ` is `X ^ 3 - X - 1`. -/
theorem minpoly_int_table2Root7 : minpoly ℤ table2Root7 = table2Poly7 := by
  have hm : table2Poly7.Monic := by rw [table2Poly7_def]; monicity!
  exact minpoly_int_eq_of_irreducible_rat hm irreducible_table2Poly7_rat table2Root7_spec.2.2

/-- `table2Root7` (the dominant root of `X ^ 3 - X - 1`) is a Pisot number. -/
theorem isPisot_table2Root7 : TauCeti.IsPisot table2Root7 := by
  have hm : table2Poly7.Monic := by rw [table2Poly7_def]; monicity!
  have hroot7 : table2Root7 ^ 3 - table2Root7 - 1 = 0 := by
    have hr := table2Root7_spec.2.2
    rw [table2Poly7_def] at hr
    simpa using hr
  have hβ1 : 1 < table2Root7 := by linarith [table2Root7_spec.1]
  have hfacR : table2Poly7.map (algebraMap ℤ ℝ) =
      (X - C table2Root7) * (X ^ 2 + C table2Root7 * X + C (table2Root7 ^ 2 - 1)) := by
    rw [table2Poly7_def]
    have hC : C (table2Root7 ^ 3 - table2Root7 - 1) = 0 := by rw [hroot7, map_zero]
    simp only [Polynomial.map_sub, Polynomial.map_pow, map_X, Polynomial.map_one]
    simp only [map_sub, map_pow, map_one] at hC ⊢
    linear_combination hC
  have hfac : table2Poly7.map (algebraMap ℤ ℂ) =
      (X - C (table2Root7 : ℂ)) *
        (X ^ 2 + C (table2Root7 : ℂ) * X + C ((table2Root7 ^ 2 - 1 : ℝ) : ℂ)) := by
    have hcomp : algebraMap ℤ ℂ = (algebraMap ℝ ℂ).comp (algebraMap ℤ ℝ) := Subsingleton.elim _ _
    rw [hcomp, ← Polynomial.map_map, hfacR]
    simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_pow,
      map_X, map_C]
    rfl
  refine TauCeti.IsPisot.of_monic hm table2Root7_spec.2.2 hβ1 fun z hz hne ↦ ?_
  rw [mem_aroots, ← eval_map_algebraMap, hfac] at hz
  simp only [eval_mul, eval_sub, eval_add, eval_pow, eval_X, eval_C, mul_eq_zero,
    sub_eq_zero] at hz
  rcases hz.2 with rfl | hz2
  · exact absurd rfl hne
  have hre : z.re ^ 2 - z.im ^ 2 + table2Root7 * z.re + (table2Root7 ^ 2 - 1) = 0 := by
    have := congrArg Complex.re hz2
    simpa [sq] using this
  have him : z.im * (2 * z.re + table2Root7) = 0 := by
    have him0 := congrArg Complex.im hz2
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.zero_im, zero_mul, add_zero, sq] at him0
    linarith
  have hdisc : 4 < 3 * table2Root7 ^ 2 := by nlinarith only [table2Root7_spec.1]
  have him0 : z.im ≠ 0 := by
    intro h0
    rw [h0] at hre
    have hsq : 0 ≤ (z.re + table2Root7 / 2) ^ 2 := sq_nonneg _
    have hquad : (z.re + table2Root7 / 2) ^ 2 + (3 * table2Root7 ^ 2 - 4) / 4 = 0 := by
      linarith only [hre]
    linarith only [hsq, hdisc, hquad]
  have h2re : 2 * z.re + table2Root7 = 0 := (mul_eq_zero.mp him).resolve_left him0
  have hnormSq : Complex.normSq z = table2Root7 ^ 2 - 1 := by
    rw [Complex.normSq_apply]
    linear_combination -hre + z.re * h2re
  have hlt1 : table2Root7 ^ 2 - 1 < 1 := by
    nlinarith only [table2Root7_spec.1, table2Root7_spec.2.1]
  have hnorm_sq : ‖z‖ ^ 2 < 1 := by rwa [← Complex.normSq_eq_norm_sq, hnormSq]
  nlinarith only [hnorm_sq, norm_nonneg z]

/-- Minimal polynomial of `table2Root8` over `ℤ` is `X ^ 4 - X ^ 3 - 1`. -/
theorem minpoly_int_table2Root8 : minpoly ℤ table2Root8 = table2Poly8 := by
  have hm : table2Poly8.Monic := by rw [table2Poly8_def]; monicity!
  exact minpoly_int_eq_of_irreducible_rat hm irreducible_table2Poly8_rat table2Root8_spec.2.2

/-- `table2Root8` (the dominant root of `X ^ 4 - X ^ 3 - 1`) is a Pisot number. -/
theorem isPisot_table2Root8 : TauCeti.IsPisot table2Root8 := by
  have hm : table2Poly8.Monic := by rw [table2Poly8_def]; monicity!
  have hroot8 : table2Root8 ^ 4 - table2Root8 ^ 3 - 1 = 0 := by
    have hr := table2Root8_spec.2.2
    rw [table2Poly8_def] at hr
    simpa using hr
  have hβ1 : 1 < table2Root8 := by linarith [table2Root8_spec.1]
  let f : ℝ → ℝ := fun x ↦ x ^ 4 - x ^ 3 - 1
  have hcont : ContinuousOn f (Set.Icc (-1) (-4 / 5)) := by fun_prop
  have ha : 0 < f (-1) := by dsimp [f]; norm_num
  have hb : f (-4 / 5) < 0 := by dsimp [f]; norm_num
  obtain ⟨r₂, hr₂Icc, hr₂eq⟩ := intermediate_value_Icc'
    (by norm_num : (-1 : ℝ) ≤ -4 / 5) hcont ⟨hb.le, ha.le⟩
  have hr₂_neg1 : r₂ ≠ -1 := fun h ↦ by rw [h] at hr₂eq; linarith
  have hr₂_lt : -1 < r₂ := lt_of_le_of_ne hr₂Icc.1 hr₂_neg1.symm
  have hr₂_upper : r₂ ≤ -4 / 5 := hr₂Icc.2
  have hroot_r₂ : r₂ ^ 4 - r₂ ^ 3 - 1 = 0 := hr₂eq
  have hdiff_fac : table2Root8 ^ 3 + table2Root8 ^ 2 * r₂ + table2Root8 * r₂ ^ 2 + r₂ ^ 3 -
      table2Root8 ^ 2 - table2Root8 * r₂ - r₂ ^ 2 = 0 := by
    have hmul : (table2Root8 - r₂) * (table2Root8 ^ 3 + table2Root8 ^ 2 * r₂ +
        table2Root8 * r₂ ^ 2 + r₂ ^ 3 - table2Root8 ^ 2 - table2Root8 * r₂ - r₂ ^ 2) = 0 := by
      linear_combination hroot8 - hroot_r₂
    exact (mul_eq_zero.mp hmul).resolve_left (by linarith only [hβ1, hr₂_upper])
  let a : ℝ := table2Root8 + r₂ - 1
  let b : ℝ := table2Root8 ^ 2 + table2Root8 * r₂ + r₂ ^ 2 - table2Root8 - r₂
  have hfacR : table2Poly8.map (algebraMap ℤ ℝ) =
      (X - C table2Root8) * (X - C r₂) * (X ^ 2 + C a * X + C b) := by
    rw [table2Poly8_def]
    have hC1 : C (table2Root8 ^ 4 - table2Root8 ^ 3 - 1) = 0 := by rw [hroot8, map_zero]
    have hC2 : C (table2Root8 ^ 3 + table2Root8 ^ 2 * r₂ + table2Root8 * r₂ ^ 2 + r₂ ^ 3 -
        table2Root8 ^ 2 - table2Root8 * r₂ - r₂ ^ 2) = 0 := by
      rw [hdiff_fac, map_zero]
    simp only [Polynomial.map_sub, Polynomial.map_pow, map_X, Polynomial.map_one]
    simp only [a, b, map_sub, map_add, map_mul, map_pow, map_one] at hC1 hC2 ⊢
    linear_combination hC1 + (X - C table2Root8) * hC2
  have hfac : table2Poly8.map (algebraMap ℤ ℂ) =
      (X - C (table2Root8 : ℂ)) * (X - C (r₂ : ℂ)) * (X ^ 2 + C (a : ℂ) * X + C (b : ℂ)) := by
    have hcomp : algebraMap ℤ ℂ = (algebraMap ℝ ℂ).comp (algebraMap ℤ ℝ) := Subsingleton.elim _ _
    rw [hcomp, ← Polynomial.map_map, hfacR]
    simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_pow,
      map_X, map_C]
    rfl
  have hconst : table2Root8 * (-r₂) * b = 1 := by
    dsimp [b]
    linear_combination -table2Root8 * hdiff_fac + hroot8
  have hprod_lo : 1.1 < table2Root8 * (-r₂) := by nlinarith only [table2Root8_spec.1, hr₂_upper]
  have hprod_hi : table2Root8 * (-r₂) < 1.4 := by
    nlinarith only [hβ1, table2Root8_spec.2.1, hr₂_lt, hr₂_upper]
  have hb_lt : b < 1 := by nlinarith only [hconst, hprod_lo]
  have hb_gt : 0.7 < b := by nlinarith only [hconst, hprod_lo, hprod_hi]
  have ha_lo : -0.62 < a := by dsimp [a]; linarith only [table2Root8_spec.1, hr₂_lt]
  have ha_hi : a < -0.41 := by dsimp [a]; linarith only [table2Root8_spec.2.1, hr₂_upper]
  have ha_sq : a ^ 2 < 0.4 := by nlinarith only [ha_lo, ha_hi]
  have hdisc : a ^ 2 < 4 * b := by linarith only [ha_sq, hb_gt]
  refine TauCeti.IsPisot.of_monic hm table2Root8_spec.2.2 hβ1 fun z hz hne ↦ ?_
  rw [mem_aroots, ← eval_map_algebraMap, hfac] at hz
  simp only [eval_mul, eval_sub, eval_add, eval_pow, eval_X, eval_C, mul_eq_zero,
    sub_eq_zero] at hz
  rcases hz.2 with (rfl | rfl) | hz2
  · exact absurd rfl hne
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]
    exact ⟨hr₂_lt, by linarith only [hr₂_upper]⟩
  have hre : z.re ^ 2 - z.im ^ 2 + a * z.re + b = 0 := by
    have := congrArg Complex.re hz2
    simpa [sq] using this
  have him : z.im * (2 * z.re + a) = 0 := by
    have him0 := congrArg Complex.im hz2
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.zero_im, zero_mul, add_zero, sq] at him0
    linarith only [him0]
  have him0 : z.im ≠ 0 := by
    intro h0
    rw [h0] at hre
    have hsq : 0 ≤ (z.re + a / 2) ^ 2 := sq_nonneg _
    have hquad : (z.re + a / 2) ^ 2 + (4 * b - a ^ 2) / 4 = 0 := by linarith only [hre]
    linarith only [hsq, hdisc, hquad]
  have h2re : 2 * z.re + a = 0 := (mul_eq_zero.mp him).resolve_left him0
  have hnormSq : Complex.normSq z = b := by
    rw [Complex.normSq_apply]
    linear_combination -hre + z.re * h2re
  have hnorm_sq : ‖z‖ ^ 2 < 1 := by
    rw [← Complex.normSq_eq_norm_sq, hnormSq]
    exact hb_lt
  nlinarith only [hnorm_sq, norm_nonneg z]

end PisotTable

end Papers.arxiv_2208_07696
