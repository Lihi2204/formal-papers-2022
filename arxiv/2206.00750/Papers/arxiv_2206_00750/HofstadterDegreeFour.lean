module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rodrigo Angelo, "A hidden signal in
   Hofstadter's $H$ sequence", arXiv:2206.00750 (v1), https://arxiv.org/abs/2206.00750. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.NumberTheory.Real.Irrational
public import Papers.arxiv_2206_00750.Defs
public import Papers.arxiv_2206_00750.HofstadterNarayana
public import TauCeti.NumberTheory.Pisot.Basic

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.Topology.Order.IntermediateValue
import Papers.arxiv_2206_00750.AbsoluteContinuity
import Papers.arxiv_2206_00750.LowDegreeHofstadter
import Papers.arxiv_2206_00750.ReplacementWeyl

/-!
# Degree-Four Generalized Hofstadter Sequence ($d = 4$)

This module formalizes the quartic case $d = 4$ of Section 8 (`\label{htype}`, lines 960–971) and
Theorem 1.2 (lines 256–262) of Rodrigo Angelo's *"A hidden signal in Hofstadter's $H$ sequence"*
(`arXiv:2206.00750v1`), including the quantitative exponential-sum certification of non-uniformity:

- `Papers.arxiv_2206_00750.genNarayanaRoot_four_bounds`:
  decimal enclosure $0.7244 < \alpha_4 < 0.7245$.
- `Papers.arxiv_2206_00750.irrational_genNarayanaRoot_four`: irrationality of $\alpha_4$.
- `Papers.arxiv_2206_00750.isPisot_genNarayanaRoot_four_inv`: Pisot property of $\alpha_4^{-1}$.
- `Papers.arxiv_2206_00750.tendsto_distToInt_genNarayana_four_iff`: characterization
  $\|\beta\,\mathrm{genNarayana}\,4\,k\| \to 0 \iff \beta \in \mathbb{Z}[\alpha_4]$.
- `Papers.arxiv_2206_00750.tendsto_empiricalCircleMeasure_hofstadterSeq_four` and
  `Papers.arxiv_2206_00750.tendsto_empiricalCircleMeasure_hofstadterSeq_four_haar_of_notMem`.
- `Papers.arxiv_2206_00750.absolutelyContinuous_limitMeasure_hofstadterSeq_four_of_irrational`:
  absolute continuity with bounded Radon--Nikodym derivative for every irrational $\beta$.
- `Papers.arxiv_2206_00750.tendsto_empiricalCircleMeasure_hofstadterSeq_four_nonuniform`:
  non-uniformity of the limit measure of $\alpha_4 H_4(n) \bmod 1$.

## Formalization Notes

None in this module.
-/

@[expose] public section

open scoped ENNReal Real
open Filter MeasureTheory Polynomial Set Topology

namespace Papers.arxiv_2206_00750

private lemma norm_add4_le (a b c d : ℂ) : ‖a + b + c + d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ :=
  (norm_add_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)

private lemma abs_add4_le (a b c d : ℝ) : |a + b + c + d| ≤ |a| + |b| + |c| + |d| :=
  (abs_add_le _ _).trans
    (add_le_add ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)

private lemma int_eq_zero_of_abs_lt_half'' {z : ℤ} (hz : |(z : ℝ)| < 1 / 2) : z = 0 := by
  rw [abs_lt] at hz
  have : (-1 : ℤ) < z := by exact_mod_cast (by linarith : (-1 : ℝ) < z)
  have : z < 1 := by exact_mod_cast (by linarith : (z : ℝ) < 1)
  omega

private lemma norm_sq_eq_of_quad_neg_disc {b c : ℝ} (hc : b ^ 2 < 4 * c) {z : ℂ}
    (hz : z ^ 2 + (b : ℂ) * z + (c : ℂ) = 0) : ‖z‖ ^ 2 = c := by
  have him := congrArg Complex.im hz; have hre := congrArg Complex.re hz
  simp only [sq, Complex.add_im, Complex.mul_im, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, add_zero, sub_zero, Complex.zero_im, Complex.zero_re] at him hre
  have hy : z.im ≠ 0 := fun hy0 ↦ by rw [hy0] at hre; nlinarith [sq_nonneg (2 * z.re + b)]
  have h2x : 2 * z.re + b = 0 := mul_right_cancel₀ hy (by linear_combination him)
  rw [Complex.sq_norm, Complex.normSq_apply]; linear_combination z.re * h2x - hre

private lemma tendsto_genNarayana_cast_atTop {d : ℕ} (hd : 1 ≤ d) :
    Tendsto (fun k : ℕ ↦ (genNarayana d k : ℝ)) atTop atTop :=
  tendsto_atTop_atTop.mpr fun B ↦ let ⟨K, hK⟩ := exists_nat_ge B
    ⟨K, fun k hk ↦ hK.trans (Nat.cast_le.mpr (hk.trans ((strictMono_genNarayana hd).id_le k)))⟩

/-! ### Case $d = 4$: Quartic Root, Pisot Property, Signals, and Non-Uniformity -/

private def Q4 : ℕ := 10 ^ 28
private def P4 : ℕ := 7244919590005156115883722821

private lemma genNarayanaRoot_four_bracket :
    (P4 : ℝ) / (Q4 : ℝ) < genNarayanaRoot 4 ∧
      genNarayanaRoot 4 < ((P4 + 1 : ℕ) : ℝ) / (Q4 : ℝ) := by
  have hQ : (0 : ℝ) < (Q4 : ℝ) := by norm_num [Q4]
  have hlo : ((P4 : ℝ) / (Q4 : ℝ)) ^ 4 + (P4 : ℝ) / (Q4 : ℝ) < 1 := by
    rw [show ((P4 : ℝ) / (Q4 : ℝ)) ^ 4 + (P4 : ℝ) / (Q4 : ℝ) =
      ((P4 : ℝ) ^ 4 + (P4 : ℝ) * (Q4 : ℝ) ^ 3) / (Q4 : ℝ) ^ 4 by field_simp [hQ.ne']]
    exact (div_lt_one (pow_pos hQ 4)).mpr
      (by exact_mod_cast (by decide : P4 ^ 4 + P4 * Q4 ^ 3 < Q4 ^ 4))
  have hhi : 1 < (((P4 + 1 : ℕ) : ℝ) / (Q4 : ℝ)) ^ 4 + ((P4 + 1 : ℕ) : ℝ) / (Q4 : ℝ) := by
    rw [show (((P4 + 1 : ℕ) : ℝ) / (Q4 : ℝ)) ^ 4 + ((P4 + 1 : ℕ) : ℝ) / (Q4 : ℝ) =
      (((P4 + 1 : ℕ) : ℝ) ^ 4 + ((P4 + 1 : ℕ) : ℝ) * (Q4 : ℝ) ^ 3) / (Q4 : ℝ) ^ 4 by
      field_simp [hQ.ne']]
    exact (one_lt_div (pow_pos hQ 4)).mpr
      (by exact_mod_cast (by decide : Q4 ^ 4 < (P4 + 1) ^ 4 + (P4 + 1) * Q4 ^ 3))
  have hspec := genNarayanaRoot_spec (d := 4) (by omega)
  refine ⟨by_contra fun h ↦ ?_, by_contra fun h ↦ ?_⟩
  · have := pow_le_pow_left₀ (genNarayanaRoot_pos (d := 4) (by omega)).le (not_lt.mp h) 4; linarith
  · have := pow_le_pow_left₀ (by positivity) (not_lt.mp h) 4; linarith

/-- Sharp decimal enclosure $0.7244 < \alpha_4 < 0.7245$ for the $d = 4$ root `genNarayanaRoot 4`
of $x^4 + x = 1$. -/
theorem genNarayanaRoot_four_bounds :
    (7244 : ℝ) / 10000 < genNarayanaRoot 4 ∧ genNarayanaRoot 4 < (7245 : ℝ) / 10000 := by
  have ⟨hlo, hhi⟩ := genNarayanaRoot_four_bracket
  norm_num [P4, Q4] at hlo hhi; exact ⟨by linarith, by linarith⟩

/-- The $d = 4$ root `genNarayanaRoot 4` of $x^4 + x = 1$ is irrational. -/
theorem irrational_genNarayanaRoot_four : Irrational (genNarayanaRoot 4) := by
  rintro ⟨q, hq⟩
  have hq_eq : q ^ 4 + q = 1 := Rat.cast_injective (α := ℝ)
    (by push_cast; rw [hq]; exact genNarayanaRoot_spec (d := 4) (by omega))
  have hnum_eq : q.num ^ 4 + q.num * (q.den : ℤ) ^ 3 = (q.den : ℤ) ^ 4 := by
    have h1 := congrArg (fun r : ℚ ↦ r * (q.den : ℚ) ^ 4) hq_eq
    rw [show (q ^ 4 + q) * (q.den : ℚ) ^ 4 = (q * (q.den : ℚ)) ^ 4 + (q * (q.den : ℚ)) *
      (q.den : ℚ) ^ 3 by ring, Rat.mul_den_eq_num, one_mul] at h1; exact_mod_cast h1
  have hdvd : (q.den : ℤ) ∣ q.num ^ 4 :=
    ⟨(q.den : ℤ) ^ 3 - q.num * (q.den : ℤ) ^ 2, by linear_combination hnum_eq⟩
  have hden : q.den = 1 := Nat.eq_one_of_dvd_one ((q.reduced.symm.pow_right 4).dvd_of_dvd_mul_right
    (by simpa [← Int.natAbs_pow] using Int.natCast_dvd.mp hdvd))
  have hz : q.num ^ 4 + q.num = 1 := by simpa [hden] using hnum_eq
  rcases (by omega : q.num = -1 ∨ q.num = 0 ∨ q.num ≤ -2 ∨ 1 ≤ q.num) with h | h | h | h
  · rw [h] at hz; norm_num at hz
  · rw [h] at hz; norm_num at hz
  · have : 1 ≤ q.num ^ 2 := by nlinarith
    nlinarith [show q.num ^ 2 ≤ q.num ^ 4 by nlinarith]
  · nlinarith [show 1 ≤ q.num ^ 2 by nlinarith]

/-- The reciprocal root `(genNarayanaRoot 4)⁻¹` of $x^4 - x^3 - 1$ is a Pisot number. -/
theorem isPisot_genNarayanaRoot_four_inv : TauCeti.IsPisot (genNarayanaRoot 4)⁻¹ := by
  set α := genNarayanaRoot 4; set ψ := α⁻¹
  have hα0 := genNarayanaRoot_pos (d := 4) (by omega)
  have hψ1 : 1 < ψ := one_lt_inv₀ hα0 |>.mpr (genNarayanaRoot_lt_one (d := 4) (by omega))
  have hψα : ψ * α = 1 := inv_mul_cancel₀ hα0.ne'
  have hψ_eq : ψ ^ 4 - ψ ^ 3 - 1 = 0 := by
    calc ψ ^ 4 - ψ ^ 3 - 1 = ψ ^ 4 - ψ ^ 3 * (ψ * α) - (ψ * α) ^ 4 := by rw [hψα]; ring
      _ = -ψ ^ 4 * (α ^ 4 + α - 1) := by ring
      _ = 0 := by rw [genNarayanaRoot_spec (d := 4) (by omega), sub_self, mul_zero]
  have hψ_lo : (138 : ℝ) / 100 < ψ := by nlinarith [genNarayanaRoot_four_bounds.2]
  have hψ_hi : ψ < (139 : ℝ) / 100 := by nlinarith [genNarayanaRoot_four_bounds.1]
  obtain ⟨r, hr, hr_eq⟩ : ∃ r ∈ Set.Ioo (-1 : ℝ) (-4 / 5), r ^ 4 - r ^ 3 - 1 = 0 := by
    obtain ⟨r, hr, hreq⟩ := intermediate_value_Ioo (by norm_num : (-1 : ℝ) ≤ -4 / 5)
      (by fun_prop : Continuous fun x : ℝ ↦ -(x ^ 4 - x ^ 3 - 1)).continuousOn
      (show (0 : ℝ) ∈ Set.Ioo (-((-1 : ℝ) ^ 4 - (-1 : ℝ) ^ 3 - 1))
        (-((-4 / 5 : ℝ) ^ 4 - (-4 / 5 : ℝ) ^ 3 - 1)) by constructor <;> norm_num)
    exact ⟨r, hr, by linarith⟩
  set b := ψ + r - 1; set c := ψ ^ 2 + ψ * r + r ^ 2 - ψ - r
  have hψr : 0 < ψ - r := by linarith [hr.2]
  have hprod : ψ * r * c = -1 := by
    have h0 : (ψ - r) * (ψ * r * c + 1) = r * (ψ ^ 4 - ψ ^ 3 - 1) - ψ * (r ^ 4 - r ^ 3 - 1) := by
      dsimp [c]; ring
    rw [hψ_eq, hr_eq, mul_zero, mul_zero, sub_self, mul_eq_zero] at h0
    linarith [h0.resolve_left hψr.ne']
  have hz1 : (ψ + r - 1) * ψ * r - (ψ + r) * c = 0 := by
    have h0 : (ψ - r) * ((ψ + r - 1) * ψ * r - (ψ + r) * c) =
        -(ψ ^ 4 - ψ ^ 3 - 1) + (r ^ 4 - r ^ 3 - 1) := by dsimp [c]; ring
    rw [hψ_eq, hr_eq, neg_zero, add_zero, mul_eq_zero] at h0; exact h0.resolve_left hψr.ne'
  have hc_lt1 : c < 1 := by
    have : 1104 / 1000 < ψ * (-r) := by nlinarith [hr.2]
    nlinarith [show ψ * (-r) * c = 1 by linarith]
  have hdisc : b ^ 2 < 4 * c := by
    have : (100 : ℝ) / 139 < c := by
      nlinarith [show ψ * (-r) < 139 / 100 by nlinarith [hr.1], show ψ * (-r) * c = 1 by linarith]
    have : -62 / 100 < b := by dsimp [b]; linarith [hr.1]
    have : b < -41 / 100 := by dsimp [b]; linarith [hr.2]
    nlinarith
  refine TauCeti.IsPisot.of_monic (by monicity! : (X ^ 4 - X ^ 3 - 1 : ℤ[X]).Monic)
    (by simp [hψ_eq]) hψ1 fun z hz hneψ ↦ ?_
  have hz4 : z ^ 4 - z ^ 3 - 1 = 0 := by
    simpa [mem_aroots, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_one] using
      (mem_aroots.mp hz).2
  have hfac : (z - (ψ : ℂ)) * (z - (r : ℂ)) * (z ^ 2 + (b : ℂ) * z + (c : ℂ)) =
      z ^ 4 - z ^ 3 - 1 := by
    have hbC : (b : ℂ) = (ψ : ℂ) + (r : ℂ) - 1 := by dsimp [b]; push_cast; ring
    have hcC : (c : ℂ) - ((ψ : ℂ) ^ 2 + (ψ : ℂ) * (r : ℂ) + (r : ℂ) ^ 2 - (ψ : ℂ) - (r : ℂ)) =
        0 := by dsimp [c]; push_cast; ring
    rw [hbC]; linear_combination z ^ 2 * hcC + z * (by exact_mod_cast hz1 :
      ((ψ : ℂ) + (r : ℂ) - 1) * (ψ : ℂ) * (r : ℂ) - ((ψ : ℂ) + (r : ℂ)) * (c : ℂ) = 0) +
      (by exact_mod_cast (by linarith : ψ * r * c + 1 = 0) : (ψ : ℂ) * (r : ℂ) * (c : ℂ) + 1 = 0)
  rcases mul_eq_zero.mp (hfac.trans hz4) with h1 | hq
  · rcases mul_eq_zero.mp h1 with hψz | hrz
    · exact absurd (sub_eq_zero.mp hψz) hneψ
    · rw [sub_eq_zero.mp hrz, Complex.norm_real, Real.norm_eq_abs, abs_lt]
      exact ⟨hr.1, hr.2.trans (by norm_num)⟩
  · have := norm_sq_eq_of_quad_neg_disc hdisc hq
    nlinarith [norm_nonneg z, show ‖z‖ ^ 2 < 1 ^ 2 by linarith]

private lemma genNarayana_four_rec (k : ℕ) :
    genNarayana 4 (k + 4) = genNarayana 4 (k + 3) + genNarayana 4 k := by
  simpa [Nat.add_comm 4 k] using genNarayana_add_self (d := 4) (by omega) k

private noncomputable def err4 (m : ℕ) : ℝ :=
  genNarayanaRoot 4 * (genNarayana 4 (m + 1) : ℝ) - (genNarayana 4 m : ℝ)

private lemma err4_rec (m : ℕ) : err4 (m + 3) = -(genNarayanaRoot 4) ^ 3 * err4 (m + 2) -
    (genNarayanaRoot 4) ^ 2 * err4 (m + 1) - genNarayanaRoot 4 * err4 m := by
  have hrec : (genNarayana 4 (m + 4) : ℝ) = (genNarayana 4 (m + 3) : ℝ) +
      (genNarayana 4 m : ℝ) := by exact_mod_cast genNarayana_four_rec m
  dsimp [err4]; rw [show m + 3 + 1 = m + 4 by omega, hrec]
  linear_combination (genNarayana 4 (m + 3) : ℝ) * genNarayanaRoot_spec (d := 4) (by omega)

private structure Q4Poly where (c0 c1 c2 c3 : ℤ) deriving DecidableEq
private structure Vec3 where (v0 v1 v2 : Q4Poly) deriving DecidableEq
private structure Mat3 where (r0 r1 r2 : Vec3) deriving DecidableEq

private def q4Add (a b : Q4Poly) : Q4Poly := ⟨a.c0 + b.c0, a.c1 + b.c1, a.c2 + b.c2, a.c3 + b.c3⟩
private def q4Mul (a b : Q4Poly) : Q4Poly :=
  let c4 := a.c1 * b.c3 + a.c2 * b.c2 + a.c3 * b.c1
  let c5 := a.c2 * b.c3 + a.c3 * b.c2; let c6 := a.c3 * b.c3
  ⟨a.c0 * b.c0 + c4, a.c0 * b.c1 + a.c1 * b.c0 - c4 + c5,
   a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0 - c5 + c6,
   a.c0 * b.c3 + a.c1 * b.c2 + a.c2 * b.c1 + a.c3 * b.c0 - c6⟩
private noncomputable def q4Eval (p : Q4Poly) : ℝ :=
  (p.c0 : ℝ) + (p.c1 : ℝ) * genNarayanaRoot 4 +
    (p.c2 : ℝ) * (genNarayanaRoot 4) ^ 2 + (p.c3 : ℝ) * (genNarayanaRoot 4) ^ 3

private lemma q4Eval_add (a b : Q4Poly) : q4Eval (q4Add a b) = q4Eval a + q4Eval b := by
  dsimp [q4Eval, q4Add]; push_cast; ring

private lemma q4Eval_mul (a b : Q4Poly) : q4Eval (q4Mul a b) = q4Eval a * q4Eval b := by
  dsimp [q4Eval, q4Mul]; push_cast
  linear_combination -((a.c3 : ℝ) * (b.c3 : ℝ) * (genNarayanaRoot 4) ^ 2 +
    ((a.c2 : ℝ) * (b.c3 : ℝ) + (a.c3 : ℝ) * (b.c2 : ℝ)) * genNarayanaRoot 4 +
    ((a.c1 : ℝ) * (b.c3 : ℝ) + (a.c2 : ℝ) * (b.c2 : ℝ) + (a.c3 : ℝ) * (b.c1 : ℝ))) *
      genNarayanaRoot_spec (d := 4) (by omega)

private def vecDot (r s : Vec3) : Q4Poly :=
  q4Add (q4Mul r.v0 s.v0) (q4Add (q4Mul r.v1 s.v1) (q4Mul r.v2 s.v2))
private def matMul3 (A C : Mat3) : Mat3 :=
  let c0 : Vec3 := ⟨C.r0.v0, C.r1.v0, C.r2.v0⟩; let c1 : Vec3 := ⟨C.r0.v1, C.r1.v1, C.r2.v1⟩
  let c2 : Vec3 := ⟨C.r0.v2, C.r1.v2, C.r2.v2⟩
  ⟨⟨vecDot A.r0 c0, vecDot A.r0 c1, vecDot A.r0 c2⟩,
   ⟨vecDot A.r1 c0, vecDot A.r1 c1, vecDot A.r1 c2⟩,
   ⟨vecDot A.r2 c0, vecDot A.r2 c1, vecDot A.r2 c2⟩⟩
private noncomputable def vecApply (r : Vec3) (v : ℝ × ℝ × ℝ) : ℝ :=
  q4Eval r.v0 * v.1 + q4Eval r.v1 * v.2.1 + q4Eval r.v2 * v.2.2
private noncomputable def matApply3 (A : Mat3) (v : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (vecApply A.r0 v, vecApply A.r1 v, vecApply A.r2 v)

private lemma matApply3_mul (A C : Mat3) (v : ℝ × ℝ × ℝ) :
    matApply3 (matMul3 A C) v = matApply3 A (matApply3 C v) := by
  have hrow (r : Vec3) : vecApply ⟨vecDot r ⟨C.r0.v0, C.r1.v0, C.r2.v0⟩,
      vecDot r ⟨C.r0.v1, C.r1.v1, C.r2.v1⟩, vecDot r ⟨C.r0.v2, C.r1.v2, C.r2.v2⟩⟩ v =
      vecApply r (matApply3 C v) := by
    dsimp [vecApply, matApply3, vecDot]; simp only [q4Eval_add, q4Eval_mul]; ring
  ext <;> simp only [matApply3, matMul3, hrow]

private def Bmat4 : Mat3 :=
  ⟨⟨⟨0, 0, 0, -1⟩, ⟨0, 0, -1, 0⟩, ⟨0, -1, 0, 0⟩⟩,
   ⟨⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩, ⟨⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩⟩
private def matPow2 : ℕ → Mat3 → Mat3
  | 0, M => M
  | n + 1, M => matMul3 (matPow2 n M) (matPow2 n M)

private lemma err4_stepPow (n : ℕ) : ∀ m : ℕ,
    (err4 (m + 2 ^ n + 2), err4 (m + 2 ^ n + 1), err4 (m + 2 ^ n)) =
      matApply3 (matPow2 n Bmat4) (err4 (m + 2), err4 (m + 1), err4 m) := by
  induction n with
  | zero => intro m; dsimp [matPow2, matApply3, vecApply, Bmat4, q4Eval]; push_cast
            rw [err4_rec]; ext <;> ring
  | succ n ih => intro m; dsimp [matPow2]; rw [matApply3_mul, ← ih m]
                 simpa [pow_succ, mul_two, add_assoc] using ih (m + 2 ^ n)

private lemma Bmat4_16_eq : matPow2 4 Bmat4 =
    ⟨⟨⟨26, 0, 0, -69⟩, ⟨36, 0, -69, 0⟩, ⟨50, -69, 0, 0⟩⟩,
     ⟨⟨19, 0, 0, -50⟩, ⟨26, 0, -50, 0⟩, ⟨36, -50, 0, 0⟩⟩,
     ⟨⟨14, 0, 0, -36⟩, ⟨19, 0, -36, 0⟩, ⟨26, -36, 0, 0⟩⟩⟩ := by decide

private noncomputable def V4 (m : ℕ) : ℝ := max |err4 (m + 2)| (max |err4 (m + 1)| |err4 m|)
private lemma V4_nonneg (m : ℕ) : 0 ≤ V4 m :=
  le_trans (abs_nonneg _) (le_trans (le_max_right _ _) (le_max_right _ _))

private lemma norm_err4_step16 (m : ℕ) : V4 (m + 16) ≤ (55 / 100 : ℝ) * V4 m := by
  set α := genNarayanaRoot 4; have ⟨h1_lo, h1_hi⟩ := genNarayanaRoot_four_bounds
  have h2_lo : (5247 : ℝ) / 10000 < α ^ 2 := by nlinarith
  have h2_hi : α ^ 2 < 5250 / 10000 := by nlinarith
  have h3_lo : (3801 : ℝ) / 10000 < α ^ 3 := by nlinarith
  have h3_hi : α ^ 3 < 3803 / 10000 := by nlinarith
  have hbd (a b c : ℝ) (habc : |a| + |b| + |c| ≤ 55 / 100) :
      |a * err4 (m + 2) + b * err4 (m + 1) + c * err4 m| ≤ (55 / 100 : ℝ) * V4 m := by
    have h1 := (abs_add_le (a * err4 (m + 2) + b * err4 (m + 1)) (c * err4 m)).trans
      (add_le_add (abs_add_le _ _) le_rfl); simp only [abs_mul] at h1
    have m2 : |a| * |err4 (m + 2)| ≤ |a| * V4 m :=
      mul_le_mul_of_nonneg_left (le_max_left _ _) (abs_nonneg a)
    have m1 : |b| * |err4 (m + 1)| ≤ |b| * V4 m := mul_le_mul_of_nonneg_left
      (le_trans (le_max_left _ _) (le_max_right _ _)) (abs_nonneg b)
    have m0 : |c| * |err4 m| ≤ |c| * V4 m := mul_le_mul_of_nonneg_left
      (le_trans (le_max_right _ _) (le_max_right _ _)) (abs_nonneg c)
    have h2 : (|a| + |b| + |c|) * V4 m ≤ (55 / 100 : ℝ) * V4 m :=
      mul_le_mul_of_nonneg_right habc (V4_nonneg m)
    linarith [show (|a| + |b| + |c|) * V4 m = |a| * V4 m + |b| * V4 m + |c| * V4 m by ring]
  have heq := err4_stepPow 4 m; rw [Bmat4_16_eq] at heq
  have hr0 := congrArg Prod.fst heq
  have hr1 := congrArg (fun p : ℝ × ℝ × ℝ ↦ p.2.1) heq
  have hr2 := congrArg (fun p : ℝ × ℝ × ℝ ↦ p.2.2) heq
  dsimp [matApply3, vecApply, q4Eval, α] at hr0 hr1 hr2
  simp only [Int.cast_zero, Int.cast_ofNat, Int.cast_neg, zero_mul, add_zero, neg_mul,
    ← sub_eq_add_neg] at hr0 hr1 hr2
  refine max_le (hr0 ▸ hbd _ _ _ ?_) (max_le (hr1 ▸ hbd _ _ _ ?_) (hr2 ▸ hbd _ _ _ ?_))
  · rw [abs_of_neg (by linarith), abs_of_neg (by linarith), abs_of_pos (by linarith)]; linarith
  · rw [abs_of_neg (by linarith), abs_of_neg (by linarith), abs_of_neg (by linarith)]; linarith
  · rw [abs_of_pos (by linarith), abs_of_pos (by linarith), abs_of_neg (by linarith)]; linarith

private lemma V4_block_bound (k q : ℕ) : V4 (k + 16 * q) ≤ (55 / 100 : ℝ) ^ q * V4 k := by
  induction q with | zero => simp | succ q ih =>
    rw [show k + 16 * (q + 1) = k + 16 * q + 16 by omega, pow_succ', mul_assoc]
    exact (norm_err4_step16 _).trans (mul_le_mul_of_nonneg_left ih (by norm_num))

private lemma V4_tail_sum_le (k₀ N : ℕ) :
    ∑ m ∈ Finset.range N, V4 (k₀ + m) ≤ (20 / 9 : ℝ) * ∑ r ∈ Finset.range 16, V4 (k₀ + r) := by
  have hsub := Finset.sum_le_sum_of_subset_of_nonneg
    (f := fun m ↦ V4 (k₀ + m)) (Finset.range_mono (by omega : N ≤ 16 * (N / 16 + 1)))
    fun _ _ _ ↦ V4_nonneg _
  have hQ (Q : ℕ) : ∑ m ∈ Finset.range (16 * Q), V4 (k₀ + m) ≤
      (∑ q ∈ Finset.range Q, (55 / 100 : ℝ) ^ q) * ∑ r ∈ Finset.range 16, V4 (k₀ + r) := by
    induction Q with | zero => simp | succ Q ih =>
      rw [mul_add, mul_one, Finset.sum_range_add,
        Finset.sum_range_succ (fun q ↦ (55 / 100 : ℝ) ^ q) Q, add_mul]
      refine add_le_add ih ?_; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun r _ ↦ ?_
      simpa [add_assoc, add_comm, add_left_comm] using V4_block_bound (k₀ + r) Q
  have hgeom (Q : ℕ) : ∑ q ∈ Finset.range Q, (55 / 100 : ℝ) ^ q ≤
      (20 / 9 : ℝ) * (1 - (55 / 100 : ℝ) ^ Q) := by
    induction Q with | zero => simp | succ Q ih => rw [Finset.sum_range_succ, pow_succ']; linarith
  have hgeom' : ∑ q ∈ Finset.range (N / 16 + 1), (55 / 100 : ℝ) ^ q ≤ 20 / 9 := by
    linarith [hgeom (N / 16 + 1), (by positivity : (0 : ℝ) ≤ (55 / 100 : ℝ) ^ (N / 16 + 1))]
  exact hsub.trans ((hQ (N / 16 + 1)).trans
    (mul_le_mul_of_nonneg_right hgeom' (Finset.sum_nonneg fun _ _ ↦ V4_nonneg _)))

private lemma summable_abs_err4 : Summable (fun m ↦ |err4 m|) :=
  Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _)
    (fun m ↦ le_trans (le_max_right _ _) (le_max_right _ _))
    (summable_of_sum_range_le (f := V4) V4_nonneg fun N ↦ by
      simpa only [zero_add] using V4_tail_sum_le 0 N)

private noncomputable def zh4 (k : ℕ) : ℝ :=
  (genNarayana 4 (k + 3) : ℝ) + (genNarayanaRoot 4) ^ 3 * (genNarayana 4 (k + 2) : ℝ) +
    (genNarayanaRoot 4) ^ 2 * (genNarayana 4 (k + 1) : ℝ) +
    genNarayanaRoot 4 * (genNarayana 4 k : ℝ)

private lemma zh4_pos (k : ℕ) : 0 < zh4 k := by
  have := genNarayanaRoot_pos (d := 4) (by omega)
  have : (0 : ℝ) < (genNarayana 4 (k + 3) : ℝ) := Nat.cast_pos.mpr (genNarayana_pos 4 (k + 3))
  dsimp [zh4]; positivity

private lemma zh4_step (k : ℕ) : genNarayanaRoot 4 * zh4 (k + 1) = zh4 k := by
  have hrec : (genNarayana 4 (k + 4) : ℝ) =
      (genNarayana 4 (k + 3) : ℝ) + (genNarayana 4 k : ℝ) := by
    exact_mod_cast genNarayana_four_rec k
  dsimp [zh4]; rw [hrec]
  linear_combination (genNarayana 4 (k + 3) : ℝ) * genNarayanaRoot_spec (d := 4) (by omega)

private lemma mem_adjoin_four_rat_iff (β : ℝ) :
    β ∈ Algebra.adjoin ℚ ({genNarayanaRoot 4} : Set ℝ) ↔
      ∃ c0 c1 c2 c3 : ℚ, β = (c0 : ℝ) + (c1 : ℝ) * genNarayanaRoot 4 +
        (c2 : ℝ) * (genNarayanaRoot 4) ^ 2 + (c3 : ℝ) * (genNarayanaRoot 4) ^ 3 := by
  set α := genNarayanaRoot 4; constructor
  · intro hβ; rw [Algebra.adjoin_singleton_eq_range_aeval] at hβ; obtain ⟨p, rfl⟩ := hβ
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      obtain ⟨a0, a1, a2, a3, hp⟩ := hp; obtain ⟨b0, b1, b2, b3, hq⟩ := hq
      exact ⟨a0 + b0, a1 + b1, a2 + b2, a3 + b3, by rw [map_add, hp, hq]; push_cast; ring⟩
    | monomial m c =>
      have hpow (n : ℕ) : ∃ u0 u1 u2 u3 : ℚ, α ^ n = (u0 : ℝ) + (u1 : ℝ) * α +
          (u2 : ℝ) * α ^ 2 + (u3 : ℝ) * α ^ 3 := by
        induction n with | zero => exact ⟨1, 0, 0, 0, by simp⟩ | succ n ih =>
          obtain ⟨u0, u1, u2, u3, hu⟩ := ih; refine ⟨u3, u0 - u3, u1, u2, ?_⟩
          rw [pow_succ, hu]; push_cast
          linear_combination (u3 : ℝ) * genNarayanaRoot_spec (d := 4) (by omega)
      obtain ⟨u0, u1, u2, u3, hu⟩ := hpow m
      exact ⟨c * u0, c * u1, c * u2, c * u3, by
        change aeval α (monomial m c) = _; simp only [aeval_monomial, eq_ratCast, hu]
        push_cast; ring⟩
  · rintro ⟨c0, c1, c2, c3, rfl⟩
    have hα : α ∈ Algebra.adjoin ℚ ({α} : Set ℝ) := Algebra.subset_adjoin (Set.mem_singleton _)
    exact add_mem (add_mem (add_mem (algebraMap_mem _ c0) (mul_mem (algebraMap_mem _ c1) hα))
      (mul_mem (algebraMap_mem _ c2) (pow_mem hα 2)))
      (mul_mem (algebraMap_mem _ c3) (pow_mem hα 3))

private lemma summable_distToInt_genNarayana_four_of_mem {β : ℝ}
    (hβ : β ∈ Algebra.adjoin ℤ ({genNarayanaRoot 4} : Set ℝ)) :
    Summable (fun k ↦ Real.distInt (β * (genNarayana 4 k : ℝ))) := by
  set α := genNarayanaRoot 4
  refine summable_distToInt_of_adjoin_int (fun m ↦ ?_) hβ
  induction m with | zero => simp [Real.distInt_natCast] | succ m ih =>
    rw [← summable_nat_add_iff 1]
    refine Summable.of_nonneg_of_le (fun _ ↦ Real.distInt_nonneg _) (fun k ↦ ?_)
      (ih.add (summable_abs_err4.mul_left (α ^ m)))
    rw [show α ^ (m + 1) * (genNarayana 4 (k + 1) : ℝ) =
        α ^ m * (genNarayana 4 k : ℝ) + α ^ m * err4 k by dsimp [err4]; ring]
    refine (Real.distInt_add_le _ _).trans (add_le_add_right ?_ _)
    exact (Real.distInt_le_abs_sub_int _ 0).trans_eq (by
      rw [Int.cast_zero, sub_zero, abs_mul,
        abs_of_nonneg (pow_nonneg (genNarayanaRoot_pos (d := 4) (by omega)).le m)])

/-- **Characterization of Narayana-$4$ signal parameters (Section 8, lines 970–971)**:
$\|\beta\,\mathrm{genNarayana}\,4\,k\| \to 0$ if and only if $\beta \in \mathbb{Z}[\alpha_4]$. -/
theorem tendsto_distToInt_genNarayana_four_iff (β : ℝ) :
    Tendsto (fun k ↦ Real.distInt (β * (genNarayana 4 k : ℝ))) atTop (𝓝 0) ↔
      β ∈ Algebra.adjoin ℤ ({genNarayanaRoot 4} : Set ℝ) := by
  set α := genNarayanaRoot 4; have hα0 : 0 < α := genNarayanaRoot_pos (d := 4) (by omega)
  have hα1 := genNarayanaRoot_lt_one (d := 4) (by omega)
  refine ⟨fun hβ ↦ ?_, fun hβ ↦ (summable_distToInt_genNarayana_four_of_mem hβ).tendsto_atTop_zero⟩
  set b : ℕ → ℤ := fun k ↦ round (β * (genNarayana 4 k : ℝ))
  set ε : ℕ → ℝ := fun k ↦ β * (genNarayana 4 k : ℝ) - (b k : ℝ)
  obtain ⟨N₀, hε, hb_rec⟩ := round_rec_of_tendsto_distToInt (d := 4) (by omega) hβ
  let z : ℕ → ℝ := fun k ↦ (b (k + 3) : ℝ) + α ^ 3 * (b (k + 2) : ℝ) +
    α ^ 2 * (b (k + 1) : ℝ) + α * (b k : ℝ)
  have hratio (m : ℕ) : z (N₀ + m) / zh4 (N₀ + m) = z N₀ / zh4 N₀ := by
    induction m with | zero => simp | succ m ih =>
      have hb4 : (b (N₀ + m + 4) : ℝ) = (b (N₀ + m + 3) : ℝ) + (b (N₀ + m) : ℝ) := by
        exact_mod_cast hb_rec (N₀ + m) (by omega)
      have hz_step : α * z (N₀ + m + 1) = z (N₀ + m) := by
        dsimp [z]; rw [hb4]
        linear_combination (b (N₀ + m + 3) : ℝ) * genNarayanaRoot_spec (d := 4) (by omega)
      rw [show N₀ + (m + 1) = N₀ + m + 1 by omega, ← mul_div_mul_left _ _ hα0.ne',
        hz_step, zh4_step, ih]
  have hz_lim : Tendsto (fun m ↦ z (N₀ + m) / zh4 (N₀ + m)) atTop (𝓝 β) := by
    have hzh_le (m : ℕ) : (genNarayana 4 (N₀ + m + 3) : ℝ) ≤ zh4 (N₀ + m) := by
      have := hα0.le; dsimp [zh4, α]; linarith [show 0 ≤ α ^ 3 * (genNarayana 4 (N₀ + m + 2) : ℝ) +
        α ^ 2 * (genNarayana 4 (N₀ + m + 1) : ℝ) + α * (genNarayana 4 (N₀ + m) : ℝ) by positivity]
    have hzh_top : Tendsto (fun m ↦ zh4 (N₀ + m)) atTop atTop :=
      tendsto_atTop_mono hzh_le (((tendsto_add_atTop_iff_nat (N₀ + 3)).mpr
        (tendsto_genNarayana_cast_atTop (d := 4) (by omega))).congr
        fun m ↦ by rw [show N₀ + m + 3 = m + (N₀ + 3) by omega])
    have hdiff : Tendsto (fun m ↦ z (N₀ + m) / zh4 (N₀ + m) - β) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun m ↦ ?_)
        ((tendsto_const_nhds (x := (1 / 2 : ℝ))).div_atTop hzh_top)
      have hzhp := zh4_pos (N₀ + m)
      rw [Real.norm_eq_abs, show z (N₀ + m) / zh4 (N₀ + m) - β =
          (z (N₀ + m) - β * zh4 (N₀ + m)) / zh4 (N₀ + m) by field_simp [hzhp.ne'],
        abs_div, abs_of_pos hzhp]
      refine div_le_div_of_nonneg_right ?_ hzhp.le
      rw [show z (N₀ + m) - β * zh4 (N₀ + m) = -(ε (N₀ + m + 3) + α ^ 3 * ε (N₀ + m + 2) +
          α ^ 2 * ε (N₀ + m + 1) + α * ε (N₀ + m)) by dsimp [z, zh4, ε]; ring, abs_neg]
      have htri := abs_add4_le (ε (N₀ + m + 3)) (α ^ 3 * ε (N₀ + m + 2))
        (α ^ 2 * ε (N₀ + m + 1)) (α * ε (N₀ + m))
      simp only [abs_mul, abs_pow, abs_of_pos hα0] at htri
      have := mul_le_mul_of_nonneg_right hα1.le (abs_nonneg (ε (N₀ + m)))
      have := mul_le_mul_of_nonneg_right (pow_le_one₀ hα0.le hα1.le : α ^ 2 ≤ 1)
        (abs_nonneg (ε (N₀ + m + 1)))
      have := mul_le_mul_of_nonneg_right (pow_le_one₀ hα0.le hα1.le : α ^ 3 ≤ 1)
        (abs_nonneg (ε (N₀ + m + 2)))
      linarith [hε (N₀ + m) (by omega), hε (N₀ + m + 1) (by omega),
        hε (N₀ + m + 2) (by omega), hε (N₀ + m + 3) (by omega)]
    simpa using hdiff.add (tendsto_const_nhds (x := β))
  have hβ_eq : β = z N₀ / zh4 N₀ :=
    (tendsto_nhds_unique tendsto_const_nhds (hz_lim.congr fun m ↦ hratio m)).symm
  have hα_int : IsIntegral ℚ α :=
    ⟨X ^ 4 + X - 1, by monicity!, by simp [α, genNarayanaRoot_spec (d := 4) (by omega)]⟩
  have hKQ := IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hα_int.isAlgebraic
  have hαQ : α ∈ Algebra.adjoin ℚ ({α} : Set ℝ) := Algebra.subset_adjoin (Set.mem_singleton _)
  have hmemQ (x₀ x₁ x₂ x₃ : ℚ) : (x₃ : ℝ) + α ^ 3 * (x₂ : ℝ) + α ^ 2 * (x₁ : ℝ) +
      α * (x₀ : ℝ) ∈ IntermediateField.adjoin ℚ ({α} : Set ℝ) := by
    rw [← IntermediateField.mem_toSubalgebra, hKQ]
    exact add_mem (add_mem (add_mem (algebraMap_mem _ x₃)
      (mul_mem (pow_mem hαQ 3) (algebraMap_mem _ x₂)))
      (mul_mem (pow_mem hαQ 2) (algebraMap_mem _ x₁))) (mul_mem hαQ (algebraMap_mem _ x₀))
  have hβQ : β ∈ Algebra.adjoin ℚ ({α} : Set ℝ) := by
    rw [← hKQ, IntermediateField.mem_toSubalgebra, hβ_eq]
    exact div_mem (hmemQ (b N₀) (b (N₀ + 1)) (b (N₀ + 2)) (b (N₀ + 3)))
      (hmemQ (genNarayana 4 N₀) (genNarayana 4 (N₀ + 1))
        (genNarayana 4 (N₀ + 2)) (genNarayana 4 (N₀ + 3)))
  obtain ⟨c0, c1, c2, c3, hc_eq⟩ := (mem_adjoin_four_rat_iff β).mp hβQ
  let D := c0.den * c1.den * c2.den * c3.den; have hD_pos : 0 < D := by positivity
  let n0 : ℤ := c0.num * (c1.den * c2.den * c3.den : ℕ)
  let n1 : ℤ := c1.num * (c0.den * c2.den * c3.den : ℕ)
  let n2 : ℤ := c2.num * (c0.den * c1.den * c3.den : ℕ)
  let n3 : ℤ := c3.num * (c0.den * c1.den * c2.den : ℕ)
  have hDβ : (D : ℝ) * β = (n0 : ℝ) + (n1 : ℝ) * α + (n2 : ℝ) * α ^ 2 + (n3 : ℝ) * α ^ 3 := by
    have hq (r : ℚ) : ((r.den : ℕ) : ℝ) * (r : ℝ) = (r.num : ℝ) := by
      have h1 := congrArg (Rat.cast : ℚ → ℝ) (Rat.mul_den_eq_num r); push_cast at h1; linarith
    rw [hc_eq]; dsimp [D, n0, n1, n2, n3]; push_cast
    linear_combination ((c1.den : ℝ) * (c2.den : ℝ) * (c3.den : ℝ)) * hq c0 +
      ((c0.den : ℝ) * (c2.den : ℝ) * (c3.den : ℝ)) * α * hq c1 +
      ((c0.den : ℝ) * (c1.den : ℝ) * (c3.den : ℝ)) * α ^ 2 * hq c2 +
      ((c0.den : ℝ) * (c1.den : ℝ) * (c2.den : ℝ)) * α ^ 3 * hq c3
  let y : ℕ → ℤ := fun k ↦ n0 * (genNarayana 4 (k + 3) : ℤ) +
    n1 * (genNarayana 4 (k + 2) : ℤ) + n2 * (genNarayana 4 (k + 1) : ℤ) + n3 * (genNarayana 4 k : ℤ)
  have herr0 : Tendsto err4 atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa using summable_abs_err4.tendsto_atTop_zero)
  have hy_diff : Tendsto (fun k ↦ (D : ℝ) * β * (genNarayana 4 (k + 3) : ℝ) - (y k : ℝ))
      atTop (𝓝 0) := by
    have he1 := (tendsto_add_atTop_iff_nat 1).mpr herr0
    have he2 := (tendsto_add_atTop_iff_nat 2).mpr herr0
    simpa using (((he2.const_mul (n1 : ℝ)).add (((he2.const_mul α).add he1).const_mul (n2 : ℝ))).add
      ((((he2.const_mul (α ^ 2)).add (he1.const_mul α)).add herr0).const_mul
        (n3 : ℝ))).congr fun k ↦ by rw [hDβ]; dsimp [y, err4]; push_cast; ring
  have hDε : Tendsto (fun k ↦ (D : ℝ) * β * (genNarayana 4 (k + 3) : ℝ) -
      ((D : ℤ) * b (k + 3) : ℝ)) atTop (𝓝 0) := by
    have h1 := ((tendsto_add_atTop_iff_nat 3).mpr (tendsto_zero_iff_norm_tendsto_zero.mpr
      (by simpa [ε, Real.distInt_def, Real.norm_eq_abs] using hβ))).const_mul (D : ℝ)
    rw [mul_zero] at h1; exact h1.congr fun k ↦ by dsimp [b]; push_cast; ring
  obtain ⟨K₀, hK₀⟩ := (Metric.tendsto_atTop.mp (hy_diff.sub hDε)) (1 / 4) (by norm_num)
  have hD_ev (k : ℕ) (hk : K₀ ≤ k) : (D : ℤ) ∣ y k := by
    have hsmall : |(((D : ℤ) * b (k + 3) - y k : ℤ) : ℝ)| < 1 / 2 := by
      have h1 := hK₀ k hk; rw [Real.dist_eq, sub_zero] at h1; simp only [sub_zero] at h1
      rw [show (((D : ℤ) * b (k + 3) - y k : ℤ) : ℝ) =
          ((D : ℝ) * β * (genNarayana 4 (k + 3) : ℝ) - (y k : ℝ)) -
          ((D : ℝ) * β * (genNarayana 4 (k + 3) : ℝ) - ((D : ℤ) * b (k + 3) : ℝ)) by
        push_cast; ring]; linarith
    rw [← sub_eq_zero.mp (int_eq_zero_of_abs_lt_half'' hsmall)]; exact dvd_mul_right _ _
  have hy_rec (k : ℕ) : y (k + 4) = y (k + 3) + y k := by
    have hZ (j : ℕ) : (genNarayana 4 (j + 4) : ℤ) =
        (genNarayana 4 (j + 3) : ℤ) + (genNarayana 4 j : ℤ) := by
      exact_mod_cast genNarayana_four_rec j
    dsimp [y]; linear_combination n0 * hZ (k + 3) + n1 * hZ (k + 2) + n2 * hZ (k + 1) + n3 * hZ k
  have hD_all (k : ℕ) : (D : ℤ) ∣ y k := by
    have hdown (m : ℕ) : ∀ j, K₀ ≤ j + m → (D : ℤ) ∣ y j := by
      induction m with | zero => intro j hj; exact hD_ev j (by omega) | succ m ih =>
        intro j hj; rcases le_or_gt K₀ j with hge | _
        · exact hD_ev j hge
        · rw [show y j = y (j + 4) - y (j + 3) by linarith [hy_rec j]]
          exact dvd_sub (ih (j + 4) (by omega)) (ih (j + 3) (by omega))
    exact hdown (K₀ - k) k (by omega)
  have ha0 : genNarayana 4 0 = 1 := genNarayana_zero 4
  have ha1 : genNarayana 4 1 = 2 := genNarayana_of_lt (by omega)
  have ha2 : genNarayana 4 2 = 3 := genNarayana_of_lt (by omega)
  have ha3 : genNarayana 4 3 = 4 := genNarayana_of_lt (by omega)
  have ha4 : genNarayana 4 4 = 5 := by rw [genNarayana_four_rec 0]; simp [ha3, ha0]
  have ha5 : genNarayana 4 5 = 7 := by rw [genNarayana_four_rec 1]; simp [ha4, ha1]
  have ha6 : genNarayana 4 6 = 10 := by rw [genNarayana_four_rec 2]; simp [ha5, ha2]
  have hd0 : (D : ℤ) ∣ n0 :=
    (by dsimp [y]; simp only [ha0, ha1, ha2, ha3, ha4, ha5]; ring : n0 = y 2 - 2 * y 1 + y 0) ▸
      dvd_add (dvd_sub (hD_all 2) (dvd_mul_of_dvd_right (hD_all 1) 2)) (hD_all 0)
  have hd1 : (D : ℤ) ∣ n1 :=
    (by dsimp [y]; simp only [ha1, ha2, ha3, ha4, ha5, ha6]; ring : n1 = y 3 - 2 * y 2 + y 1 - n0) ▸
      dvd_sub (dvd_add (dvd_sub (hD_all 3) (dvd_mul_of_dvd_right (hD_all 2) 2)) (hD_all 1)) hd0
  have hd2 : (D : ℤ) ∣ n2 :=
    (by dsimp [y]; simp only [ha0, ha1, ha2, ha3, ha4]; ring :
        n2 = 2 * y 0 - y 1 - 3 * n0 - 2 * n1) ▸
      dvd_sub (dvd_sub (dvd_sub (dvd_mul_of_dvd_right (hD_all 0) 2) (hD_all 1))
        (dvd_mul_of_dvd_right hd0 3)) (dvd_mul_of_dvd_right hd1 2)
  have hd3 : (D : ℤ) ∣ n3 :=
    (by dsimp [y]; simp only [ha0, ha1, ha2, ha3]; ring : n3 = y 0 - 4 * n0 - 3 * n1 - 2 * n2) ▸
      dvd_sub (dvd_sub (dvd_sub (hD_all 0) (dvd_mul_of_dvd_right hd0 4))
        (dvd_mul_of_dvd_right hd1 3)) (dvd_mul_of_dvd_right hd2 2)
  obtain ⟨q0, hq0⟩ := hd0; obtain ⟨q1, hq1⟩ := hd1; obtain ⟨q2, hq2⟩ := hd2; obtain ⟨q3, hq3⟩ := hd3
  have hβ_int : β = (q0 : ℝ) + (q1 : ℝ) * α + (q2 : ℝ) * α ^ 2 + (q3 : ℝ) * α ^ 3 := by
    apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr hD_pos.ne')
    rw [hDβ, hq0, hq1, hq2, hq3]; push_cast; ring
  have hαZ : α ∈ Algebra.adjoin ℤ ({α} : Set ℝ) := Algebra.subset_adjoin (Set.mem_singleton _)
  rw [hβ_int]; exact add_mem (add_mem (add_mem (algebraMap_mem _ q0)
    (mul_mem (algebraMap_mem _ q1) hαZ)) (mul_mem (algebraMap_mem _ q2) (pow_mem hαZ 2)))
    (mul_mem (algebraMap_mem _ q3) (pow_mem hαZ 3))

/-- For every $\beta \in \mathbb{R}$, the empirical circle measures of $\beta H_4(n) \bmod 1$
converge weakly on `UnitAddCircle`. -/
theorem tendsto_empiricalCircleMeasure_hofstadterSeq_four (β : ℝ) :
    ∃ μ : ProbabilityMeasure UnitAddCircle,
      Tendsto (empiricalCircleMeasure (fun n ↦ β * (hofstadterSeq 4 n : ℝ))) atTop (𝓝 μ) := by
  classical
  refine tendsto_empiricalCircleMeasure_hofstadterSeq_of_cases (by omega) β fun γ ↦ ?_
  by_cases hγ : γ ∈ Algebra.adjoin ℤ ({genNarayanaRoot 4} : Set ℝ)
  · exact Or.inl (summable_distToInt_genNarayana_four_of_mem hγ)
  · exact Or.inr fun hlim ↦ hγ ((tendsto_distToInt_genNarayana_four_iff γ).mp hlim)

/-- If $\beta \notin \mathbb{Q}[\alpha_4]$, then $\beta H_4(n) \bmod 1$ is equidistributed on
`UnitAddCircle`. -/
theorem tendsto_empiricalCircleMeasure_hofstadterSeq_four_haar_of_notMem {β : ℝ}
    (hβ : β ∉ Algebra.adjoin ℚ ({genNarayanaRoot 4} : Set ℝ)) :
    Tendsto (empiricalCircleMeasure (fun n ↦ β * (hofstadterSeq 4 n : ℝ))) atTop
      (𝓝 AddCircle.haarAddCircle.toProbabilityMeasure) :=
  tendsto_empiricalCircleMeasure_hofstadterSeq_haar_of_notMem_adjoin (by omega)
    (fun γ ↦ (tendsto_distToInt_genNarayana_four_iff γ).mp) hβ

private lemma hofstadterSeq_four_sub_root_mul_bounded :
    ∃ C : ℝ, ∀ n : ℕ, |(hofstadterSeq 4 n : ℝ) - genNarayanaRoot 4 * (n : ℝ)| ≤ C := by
  set α := genNarayanaRoot 4; refine ⟨|1 - α| + ∑' k : ℕ, |err4 k|, fun n ↦ ?_⟩
  set L := greedyBase (genNarayana 4) n
  have hHn : (hofstadterSeq 4 n : ℝ) = (L.map (fun i ↦ (genNarayanaShift 4 i : ℝ))).sum := by
    have h1 := congrArg (Nat.cast : ℕ → ℝ) (hofstadterSeq_eq_replacementSeq (d := 4) (by omega) n)
    rw [replacementSeqNat_def] at h1; simpa [L, Function.comp_def] using h1
  have hn_eq : (n : ℝ) = (L.map (fun i ↦ (genNarayana 4 i : ℝ))).sum := by
    have h1 := congrArg (Nat.cast : ℕ → ℝ)
      (sum_map_greedyBase (strictMono_genNarayana (d := 4) (by omega)) (genNarayana_zero 4) n)
    push_cast at h1; simpa [L, Function.comp_def] using h1.symm
  let term : ℕ → ℝ := fun i ↦ (genNarayanaShift 4 i : ℝ) - α * (genNarayana 4 i : ℝ)
  have hdiff (M : List ℕ) : (M.map (fun i ↦ (genNarayanaShift 4 i : ℝ))).sum -
      α * (M.map (fun i ↦ (genNarayana 4 i : ℝ))).sum = (M.map term).sum := by
    induction M with | nil => simp | cons _ _ ih =>
      simp only [List.map_cons, List.sum_cons, term]; linarith
  have hfin : |(L.map term).sum| ≤ ∑ i ∈ L.toFinset, |term i| := by
    rw [← List.sum_toFinset _
      ((narayanaSpaced_greedyBase_genNarayana (d := 4) (by omega) n).imp fun h ↦ by omega)]
    exact Finset.abs_sum_le_sum_abs _ _
  have hterm (i : ℕ) : |term i| ≤
      (if i = 0 then |1 - α| else 0) + (if 1 ≤ i then |err4 (i - 1)| else 0) := by
    cases i with | zero => simp [term] | succ k =>
      simp [show term (k + 1) = -err4 k by dsimp [term, err4]; ring]
  rw [hHn, hn_eq, hdiff L]; refine hfin.trans ((Finset.sum_le_sum fun i _ ↦ hterm i).trans ?_)
  rw [Finset.sum_add_distrib]; refine add_le_add ?_ ?_
  · by_cases h0 : 0 ∈ L.toFinset
    · rw [← Finset.add_sum_erase _ _ h0]; simp
    · rw [Finset.sum_eq_zero]; · exact abs_nonneg _
      · intro i hi; simp [show i ≠ 0 from fun h ↦ h0 (h ▸ hi)]
  · set S := (L.toFinset.filter (fun i ↦ 1 ≤ i)).image (fun i ↦ i - 1)
    have hle_S : (∑ i ∈ L.toFinset, if 1 ≤ i then |err4 (i - 1)| else 0) ≤ ∑ k ∈ S, |err4 k| := by
      rw [← Finset.sum_filter, Finset.sum_image]
      intro a ha b hb hab
      rw [Finset.mem_coe, Finset.mem_filter] at ha hb; dsimp only at hab; omega
    exact hle_S.trans (summable_abs_err4.sum_le_tsum S fun _ _ ↦ abs_nonneg _)

/-- **Absolute continuity for $d = 4$ (Section 8, lines 970–971)**: for every irrational
$\beta \in \mathbb{R}$, every weak limit measure $\mu$ of $\beta H_4(n) \bmod 1$ is absolutely
continuous with respect to Haar measure on `UnitAddCircle` with bounded Radon--Nikodym
derivative. -/
theorem absolutelyContinuous_limitMeasure_hofstadterSeq_four_of_irrational
    {β : ℝ} (hβ : Irrational β) {μ : ProbabilityMeasure UnitAddCircle}
    (hμ : Tendsto (empiricalCircleMeasure (fun n ↦ β * (hofstadterSeq 4 n : ℝ))) atTop (𝓝 μ)) :
    (μ : Measure UnitAddCircle) ≪ AddCircle.haarAddCircle ∧
      ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ∀ᵐ x ∂AddCircle.haarAddCircle,
        (μ : Measure UnitAddCircle).rnDeriv AddCircle.haarAddCircle x ≤ M :=
  have ⟨_, hC⟩ := hofstadterSeq_four_sub_root_mul_bounded
  absolutelyContinuous_of_sub_mul_bounded (genNarayanaRoot_pos (d := 4) (by omega)) hC hβ hμ

private def D4 : ℤ := 10 ^ 10
private def piNum : ℤ := 3141592654
private def piDen : ℤ := 10 ^ 9

private def cstep (p : ℤ × ℤ) : ℤ × ℤ :=
  ((p.1 * p.1 - p.2 * p.2).ediv D4, (2 * p.1 * p.2).ediv D4)

private def cpowSq : ℕ → ℤ × ℤ → ℤ × ℤ
  | 0, p => p
  | k + 1, p => cstep (cpowSq k p)

private def approxExp4 (ak : ℕ) : ℤ × ℤ :=
  let r0 := (P4 * ak) % Q4
  let r : ℤ := if 2 * r0 > Q4 then (r0 : ℤ) - (Q4 : ℤ) else (r0 : ℤ)
  let t := (2 * piNum * r * D4).ediv (256 * piDen * (Q4 : ℤ))
  let t2 := (t * t).ediv D4; let t3 := (t2 * t).ediv D4
  cpowSq 8 (D4 - t2.ediv 2, t - t3.ediv 6)

private structure AState4 where
  (a3 a2 a1 a0 : ℕ) (s3re s2re s1re s0re s3im s2im s1im s0im : ℤ) deriving DecidableEq

private def stateStep (st : AState4) : AState4 :=
  let u := approxExp4 st.a2
  ⟨st.a3 + st.a0, st.a3, st.a2, st.a1,
   st.s3re + (u.1 * st.s0re - u.2 * st.s0im).ediv D4, st.s3re, st.s2re, st.s1re,
   st.s3im + (u.1 * st.s0im + u.2 * st.s0re).ediv D4, st.s3im, st.s2im, st.s1im⟩

private def stateRun : ℕ → AState4 → AState4
  | 0, st => st
  | k + 1, st => stateRun k (stateStep st)

private lemma stateRun_add (a b : ℕ) (st : AState4) :
    stateRun (a + b) st = stateRun b (stateRun a st) := by
  induction a generalizing st with
  | zero => simp [stateRun]
  | succ a ih => rw [Nat.succ_add]; exact ih (stateStep st)

private def state0 : AState4 :=
  let e1 := approxExp4 1; let e2 := approxExp4 2
  ⟨4, 3, 2, 1, D4 + 2 * e1.1 + e2.1, D4 + 2 * e1.1, D4 + e1.1, D4,
    2 * e1.2 + e2.2, 2 * e1.2, e1.2, 0⟩

private def st36 : AState4 :=
  ⟨413966, 299915, 217286, 157422, -11456490275600, -3767723338346, 832255217825,
    -897387582105, -62393712321767, -46004901214438, -33859561989601, -24368819152032⟩

private def st72 : AState4 :=
  ⟨45264335853, 32793647355, 23758733815, 17213011605, -518802979608941134,
    -372460893000103271, -318738793732206609, -250484167361562364, -6665074676260219658,
    -4828731709823362817, -3494857771832229629, -2530222899272406228⟩

private def st108 : AState4 :=
  ⟨4949344043795952, 3585759962057263, 2597854259416481, 1882124521602480,
    -62716785609593927472230, -46102754601039386346134, -33198895004633388523768,
    -23585104595879931123558, -727909377770234533565437, -527307722842874213586931,
    -382047481858581793015715, -276831370360514444263192⟩

private def st144 : AState4 :=
  ⟨541176756539840288785, 392078208511093989376, 284057509365615117664, 205797381429101807180,
    -6871416935272930637133253587, -4969449522989953450012198752, -3596149673521178841368361070,
    -2609123103464823750434389715, -79590284610270532613599316856,
    -57663284753274259139247551921, -41776946365403553631528608888,
    -30266739551663487050013452819⟩

private lemma st36_eq : stateRun 36 state0 = st36 := by decide
private lemma st72_eq : stateRun 36 st36 = st72 := by decide
private lemma st108_eq : stateRun 36 st72 = st108 := by decide
private lemma st144_eq : stateRun 36 st108 = st144 := by decide

private lemma stateRun_144_eq : stateRun 144 state0 = st144 := by
  rw [show (144 : ℕ) = 36 + (36 + (36 + 36)) by omega, stateRun_add, st36_eq,
    stateRun_add, st72_eq, stateRun_add, st108_eq, st144_eq]

private def errBound4 (aNext aCur : ℕ) : ℕ :=
  Int.natAbs ((P4 : ℤ) * (aNext : ℤ) - (Q4 : ℤ) * (aCur : ℤ)) + aNext

private def tailBlock16 (x3 x2 x1 x0 : ℕ) : ℕ → ℕ
  | 0 => 0
  | r + 1 =>
    let x4 := x3 + x0
    max (errBound4 x2 x1) (max (errBound4 x3 x2) (errBound4 x4 x3)) + tailBlock16 x4 x3 x2 x1 r

private lemma tailBlock16_le :
    tailBlock16 st144.a3 st144.a2 st144.a1 st144.a0 16 ≤ 6 * 10 ^ 24 := by decide

private lemma st144_lower :
    196 * ((10000 * (st144.a3 : ℤ) + 3802 * (st144.a2 : ℤ) + 5248 * (st144.a1 : ℤ) +
        7245 * (st144.a0 : ℤ)) * D4) ^ 2 ≤
      1000000 * ((10000 * st144.s3re + 3802 * st144.s2re + 5248 * st144.s1re +
          7245 * st144.s0re) ^ 2 +
        (10000 * st144.s3im + 3802 * st144.s2im + 5248 * st144.s1im +
          7245 * st144.s0im) ^ 2) := by decide

private noncomputable def toC4 (re im : ℤ) : ℂ :=
  (((re : ℝ) / (D4 : ℝ) : ℝ) : ℂ) + (((im : ℝ) / (D4 : ℝ) : ℝ) : ℂ) * Complex.I

private lemma abs_ediv_D4_sub_le {x b : ℤ} (hb : 0 < b) :
    |((x.ediv b : ℤ) : ℝ) / (D4 : ℝ) - (x : ℝ) / ((b : ℝ) * (D4 : ℝ))| ≤ 1 / (D4 : ℝ) := by
  have hDR : (0 : ℝ) < (D4 : ℝ) := by norm_num [D4]
  have hbR : (0 : ℝ) < (b : ℝ) := Int.cast_pos.mpr hb
  have h1 : (b : ℝ) * (x.ediv b : ℝ) + (x.emod b : ℝ) = (x : ℝ) := by
    exact_mod_cast Int.mul_ediv_add_emod x b
  have hsub : |((x.ediv b : ℤ) : ℝ) - (x : ℝ) / (b : ℝ)| ≤ 1 := by
    rw [show ((x.ediv b : ℤ) : ℝ) - (x : ℝ) / (b : ℝ) = -((x.emod b : ℝ) / (b : ℝ)) by
        field_simp [hbR.ne']; linarith, abs_neg, abs_div,
      abs_of_nonneg (by exact_mod_cast Int.emod_nonneg x hb.ne'), abs_of_pos hbR, div_le_one hbR]
    exact_mod_cast (Int.emod_lt_of_pos x hb).le
  rw [show ((x.ediv b : ℤ) : ℝ) / (D4 : ℝ) - (x : ℝ) / ((b : ℝ) * (D4 : ℝ)) =
      (((x.ediv b : ℤ) : ℝ) - (x : ℝ) / (b : ℝ)) / (D4 : ℝ) by ring, abs_div, abs_of_pos hDR]
  exact div_le_div_of_nonneg_right hsub hDR.le

private lemma norm_toC4_sub_le (re im : ℤ) (z : ℂ) {ε₁ ε₂ : ℝ}
    (hre : |(re : ℝ) / (D4 : ℝ) - z.re| ≤ ε₁) (him : |(im : ℝ) / (D4 : ℝ) - z.im| ≤ ε₂) :
    ‖toC4 re im - z‖ ≤ ε₁ + ε₂ := by
  have h := Complex.norm_le_abs_re_add_abs_im (toC4 re im - z)
  have h1 : (toC4 re im - z).re = (re : ℝ) / (D4 : ℝ) - z.re := by simp [toC4]
  have h2 : (toC4 re im - z).im = (im : ℝ) / (D4 : ℝ) - z.im := by simp [toC4]
  rw [h1, h2] at h; linarith

private lemma norm_toC4_mul_ediv_sub (a b c d : ℤ) :
    ‖toC4 ((a * c - b * d).ediv D4) ((a * d + b * c).ediv D4) - toC4 a b * toC4 c d‖ ≤
      2 / (D4 : ℝ) := by
  have hD0 : (0 : ℤ) < D4 := by norm_num [D4]
  refine (norm_toC4_sub_le _ _ _ (ε₁ := 1 / (D4 : ℝ)) (ε₂ := 1 / (D4 : ℝ)) ?_ ?_).trans_eq
    (by ring)
  · rw [show (toC4 a b * toC4 c d).re = ((a * c - b * d : ℤ) : ℝ) / ((D4 : ℝ) * (D4 : ℝ)) by
      dsimp [toC4]; simp [Complex.mul_re]; ring]; exact abs_ediv_D4_sub_le hD0
  · rw [show (toC4 a b * toC4 c d).im = ((a * d + b * c : ℤ) : ℝ) / ((D4 : ℝ) * (D4 : ℝ)) by
      dsimp [toC4]; simp [Complex.mul_im]; ring]; exact abs_ediv_D4_sub_le hD0

private lemma norm_exp_ofReal_mul_I_sub_le (θ₁ θ₂ : ℝ) :
    ‖Complex.exp ((θ₁ : ℂ) * Complex.I) - Complex.exp ((θ₂ : ℂ) * Complex.I)‖ ≤ |θ₁ - θ₂| := by
  rw [show Complex.exp ((θ₁ : ℂ) * Complex.I) - Complex.exp ((θ₂ : ℂ) * Complex.I) =
      Complex.exp ((θ₂ : ℂ) * Complex.I) * (Complex.exp (((θ₁ - θ₂ : ℝ) : ℂ) * Complex.I) - 1) by
    rw [mul_sub, mul_one, ← Complex.exp_add]; push_cast; ring_nf, norm_mul,
    Complex.norm_exp_ofReal_mul_I, one_mul]
  refine (sq_le_sq₀ (norm_nonneg _) (abs_nonneg _)).mp ?_
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.exp_ofReal_mul_I_re, Complex.one_re, Complex.sub_im,
    Complex.exp_ofReal_mul_I_im, Complex.one_im, sub_zero]
  have hcos := Real.cos_two_mul ((θ₁ - θ₂) / 2); have hcs := Real.cos_sq_add_sin_sq ((θ₁ - θ₂) / 2)
  have hcs1 := Real.cos_sq_add_sin_sq (θ₁ - θ₂); have hsin := Real.sin_sq_le_sq (x := (θ₁ - θ₂) / 2)
  rw [show 2 * ((θ₁ - θ₂) / 2) = θ₁ - θ₂ by ring] at hcos; rw [sq_abs]; nlinarith

private lemma norm_toC4_approxExp4_sub {ak : ℕ} (hak : ak ≤ 10 ^ 21) :
    ‖toC4 (approxExp4 ak).1 (approxExp4 ak).2 -
      fourier 1 ((genNarayanaRoot 4 * (ak : ℝ) : ℝ) : UnitAddCircle)‖ ≤ 4 / (10 ^ 6 : ℝ) := by
  set r0 := (P4 * ak) % Q4
  set r : ℤ := if 2 * r0 > Q4 then (r0 : ℤ) - (Q4 : ℤ) else (r0 : ℤ)
  set t_int : ℤ := (2 * piNum * r * D4).ediv (256 * piDen * (Q4 : ℤ))
  set t : ℝ := (t_int : ℝ) / (D4 : ℝ); set t2 : ℤ := (t_int * t_int).ediv D4
  set t3 : ℤ := (t2 * t_int).ediv D4
  have hD0 : (0 : ℤ) < D4 := by norm_num [D4]
  have hD_val : (D4 : ℝ) = 10 ^ 10 := by norm_num [D4]
  have hQ_val : (Q4 : ℝ) = 10 ^ 28 := by norm_num [Q4]
  have hQR : (0 : ℝ) < (Q4 : ℝ) := by rw [hQ_val]; norm_num
  have hDR : (0 : ℝ) < (D4 : ℝ) := by rw [hD_val]; norm_num
  have hr_cast : (r : ℝ) = if 2 * r0 > Q4 then (r0 : ℝ) - (Q4 : ℝ) else (r0 : ℝ) := by
    dsimp [r]; split_ifs <;> push_cast <;> rfl
  have hr_abs : |(r : ℝ)| ≤ (Q4 : ℝ) / 2 := by
    have hr0_lt : (r0 : ℝ) < (Q4 : ℝ) := by exact_mod_cast Nat.mod_lt (P4 * ak) (by norm_num [Q4])
    rw [hr_cast]; split_ifs with h
    · have : (Q4 : ℝ) < 2 * (r0 : ℝ) := by exact_mod_cast h
      rw [abs_le]; constructor <;> linarith
    · have : 2 * (r0 : ℝ) ≤ (Q4 : ℝ) := by exact_mod_cast (not_lt.mp h)
      rw [abs_of_nonneg (Nat.cast_nonneg _)]; linarith
  have hdiv_r : (P4 : ℝ) * (ak : ℝ) / (Q4 : ℝ) - (r : ℝ) / (Q4 : ℝ) =
      ((((P4 * ak / Q4 : ℕ) : ℤ) + if 2 * r0 > Q4 then (1 : ℤ) else 0 : ℤ) : ℝ) := by
    have hmR : (Q4 : ℝ) * ((P4 * ak / Q4 : ℕ) : ℝ) + (r0 : ℝ) = (P4 : ℝ) * (ak : ℝ) := by
      exact_mod_cast Nat.div_add_mod (P4 * ak) Q4
    rw [hr_cast]; split_ifs <;> simp only [Int.cast_add, Int.cast_natCast, Int.cast_one,
      Int.cast_zero] <;> field_simp [hQR.ne'] <;> linarith
  set t_pi : ℝ := 2 * (piNum : ℝ) * (r : ℝ) / (256 * (piDen : ℝ) * (Q4 : ℝ))
  have ht_pi : |t - t_pi| ≤ 1 / (10 ^ 10 : ℝ) := by
    have h := abs_ediv_D4_sub_le (x := 2 * piNum * r * D4) (b := 256 * piDen * (Q4 : ℤ))
      (by norm_num [piDen, Q4])
    rw [show ((2 * piNum * r * D4 : ℤ) : ℝ) / (((256 * piDen * (Q4 : ℤ) : ℤ) : ℝ) * (D4 : ℝ)) =
      t_pi by dsimp [t_pi]; push_cast; field_simp [hDR.ne', hQR.ne',
        (by norm_num [piDen] : (piDen : ℝ) ≠ 0)]] at h
    simpa [t, t_int, hD_val] using h
  have hr2 : |2 * (r : ℝ) / (256 * (Q4 : ℝ))| ≤ 1 / 256 := by
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos (by positivity : (0 : ℝ) < 256 * (Q4 : ℝ)), div_le_div_iff₀ (by positivity)
      (by norm_num)]; linarith
  have ht_abs : |t| ≤ 13 / 1000 := by
    have ht_pi_bd : |t_pi| ≤ 3141592654 / (256 * 10 ^ 9 : ℝ) := by
      rw [show t_pi = ((piNum : ℝ) / (piDen : ℝ)) * (2 * (r : ℝ) / (256 * (Q4 : ℝ))) by
        dsimp [t_pi]; ring, abs_mul,
        show |(piNum : ℝ) / (piDen : ℝ)| = 3141592654 / 10 ^ 9 by norm_num [piNum, piDen]]
      exact (mul_le_mul_of_nonneg_left hr2 (by positivity)).trans_eq (by ring)
    linarith [abs_sub_abs_le_abs_sub t t_pi]
  have ht_le1 : |t| ≤ 1 := ht_abs.trans (by norm_num)
  have ht_exact : |t - 2 * Real.pi * (r : ℝ) / (256 * (Q4 : ℝ))| ≤ 2 / (10 ^ 10 : ℝ) := by
    have hpi : |(piNum : ℝ) / (piDen : ℝ) - Real.pi| ≤ 1 / 10 ^ 9 := by
      rw [show (piNum : ℝ) / (piDen : ℝ) = 3.141592654 by norm_num [piNum, piDen], abs_le]
      exact ⟨by linarith [Real.pi_lt_d20], by linarith [Real.pi_gt_d20]⟩
    have h2 : |t_pi - 2 * Real.pi * (r : ℝ) / (256 * (Q4 : ℝ))| ≤ 1 / (256 * 10 ^ 9 : ℝ) := by
      rw [show t_pi - 2 * Real.pi * (r : ℝ) / (256 * (Q4 : ℝ)) = ((piNum : ℝ) / (piDen : ℝ) -
          Real.pi) * (2 * (r : ℝ) / (256 * (Q4 : ℝ))) by
        dsimp [t_pi]; field_simp [hQR.ne', (by norm_num [piDen] : (piDen : ℝ) ≠ 0)], abs_mul]
      exact (mul_le_mul hpi hr2 (by positivity) (by positivity)).trans_eq (by ring)
    have htr := abs_add_le (t - t_pi) (t_pi - 2 * Real.pi * (r : ℝ) / (256 * (Q4 : ℝ)))
    rw [sub_add_sub_cancel] at htr; linarith
  have hz0 : ‖toC4 (D4 - t2.ediv 2) (t_int - t3.ediv 6) - Complex.exp ((t : ℂ) * Complex.I)‖ ≤
      1 / (10 ^ 8 : ℝ) := by
    have ht2_err : |(t2 : ℝ) / (D4 : ℝ) - t ^ 2| ≤ 1 / (10 ^ 10 : ℝ) := by
      simpa [t, t2, hD_val, sq, mul_div_mul_comm] using abs_ediv_D4_sub_le (x := t_int * t_int) hD0
    have ht3_err : |(t3 : ℝ) / (D4 : ℝ) - t ^ 3| ≤ 2 / (10 ^ 10 : ℝ) := by
      have h1 : |(t3 : ℝ) / (D4 : ℝ) - ((t2 : ℝ) / (D4 : ℝ)) * t| ≤ 1 / (10 ^ 10 : ℝ) := by
        simpa [t, t3, hD_val, mul_div_mul_comm] using abs_ediv_D4_sub_le (x := t2 * t_int) hD0
      have h2 : |((t2 : ℝ) / (D4 : ℝ)) * t - t ^ 3| ≤ 1 / (10 ^ 10 : ℝ) := by
        rw [show ((t2 : ℝ) / (D4 : ℝ)) * t - t ^ 3 = ((t2 : ℝ) / (D4 : ℝ) - t ^ 2) * t by ring,
          abs_mul]
        exact (mul_le_mul ht2_err ht_le1 (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
      have htr := abs_add_le ((t3 : ℝ) / (D4 : ℝ) - ((t2 : ℝ) / (D4 : ℝ)) * t)
        (((t2 : ℝ) / (D4 : ℝ)) * t - t ^ 3)
      rw [sub_add_sub_cancel] at htr; linarith
    refine (norm_toC4_sub_le _ _ _ (ε₁ := 3 / (10 ^ 9 : ℝ)) (ε₂ := 3 / (10 ^ 9 : ℝ)) ?_ ?_).trans
      (by norm_num)
    · have h1 := abs_ediv_D4_sub_le (x := t2) (b := 2) (by norm_num)
      simp only [Int.cast_ofNat] at h1; rw [hD_val] at h1 ht2_err
      have hpow4 : |t| ^ 4 * (5 / 96) ≤ 2 / (10 ^ 9 : ℝ) := by
        have := pow_le_pow_left₀ (abs_nonneg t) ht_abs 4; norm_num at this ⊢; linarith
      rw [show ((D4 - t2.ediv 2 : ℤ) : ℝ) / (D4 : ℝ) - (Complex.exp ((t : ℂ) * Complex.I)).re =
          -(((t2.ediv 2 : ℤ) : ℝ) / (10 ^ 10 : ℝ) - (t2 : ℝ) / (2 * 10 ^ 10)) -
          ((t2 : ℝ) / (10 ^ 10 : ℝ) - t ^ 2) / 2 - (Real.cos t - (1 - t ^ 2 / 2)) by
        simp only [Complex.exp_ofReal_mul_I_re]; push_cast; rw [hD_val]; ring]
      have := abs_le.mp h1; have := abs_le.mp ht2_err
      have := abs_le.mp ((Real.cos_bound ht_le1).trans hpow4); rw [abs_le]
      exact ⟨by linarith, by linarith⟩
    · have h1 := abs_ediv_D4_sub_le (x := t3) (b := 6) (by norm_num)
      simp only [Int.cast_ofNat] at h1; rw [hD_val] at h1 ht3_err
      have hpow5 : |t| ^ 5 / 100 ≤ 1 / (10 ^ 10 : ℝ) := by
        have := pow_le_pow_left₀ (abs_nonneg t) ht_abs 5; norm_num at this ⊢; linarith
      rw [show ((t_int - t3.ediv 6 : ℤ) : ℝ) / (D4 : ℝ) - (Complex.exp ((t : ℂ) * Complex.I)).im =
          -(((t3.ediv 6 : ℤ) : ℝ) / (10 ^ 10 : ℝ) - (t3 : ℝ) / (6 * 10 ^ 10)) -
          ((t3 : ℝ) / (10 ^ 10 : ℝ) - t ^ 3) / 6 - (Real.sin t - (t - t ^ 3 / 6)) by
        simp only [Complex.exp_ofReal_mul_I_im]; dsimp [t]; push_cast; rw [hD_val]; ring]
      have := abs_le.mp h1; have := abs_le.mp ht3_err
      have := abs_le.mp ((Real.sin_bound ht_le1).trans hpow5); rw [abs_le]
      exact ⟨by linarith, by linarith⟩
  have hpow8 : ∀ k ≤ 8, ‖toC4 (cpowSq k (D4 - t2.ediv 2, t_int - t3.ediv 6)).1
      (cpowSq k (D4 - t2.ediv 2, t_int - t3.ediv 6)).2 -
      (Complex.exp ((t : ℂ) * Complex.I)) ^ (2 ^ k)‖ ≤
      (203 / 100 : ℝ) ^ k * (1 / (10 ^ 8 : ℝ)) := by
    intro k hk; induction k with | zero => simpa [cpowSq] using hz0 | succ k ih =>
      have hih := ih (by omega); set pk := cpowSq k (D4 - t2.ediv 2, t_int - t3.ediv 6)
      set wk := (Complex.exp ((t : ℂ) * Complex.I)) ^ (2 ^ k)
      have hwk : ‖wk‖ = 1 := by dsimp [wk]; rw [norm_pow, Complex.norm_exp_ofReal_mul_I, one_pow]
      have hih_le : ‖toC4 pk.1 pk.2 - wk‖ ≤ 1 / 1000 := by
        have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 203 / 100) (by omega : k ≤ 7)
        norm_num at this; linarith
      have hsq_sum : ‖toC4 pk.1 pk.2 + wk‖ ≤ 2001 / 1000 := by
        have h1 := norm_add_le (toC4 pk.1 pk.2 - wk) (2 * wk)
        rw [show toC4 pk.1 pk.2 - wk + 2 * wk = toC4 pk.1 pk.2 + wk by ring,
          norm_mul, Complex.norm_ofNat, hwk] at h1; linarith
      have hdiff_sq : ‖(toC4 pk.1 pk.2) ^ 2 - wk ^ 2‖ ≤
          (2001 / 1000 : ℝ) * ((203 / 100 : ℝ) ^ k * (1 / (10 ^ 8 : ℝ))) := by
        rw [show (toC4 pk.1 pk.2) ^ 2 - wk ^ 2 = (toC4 pk.1 pk.2 - wk) * (toC4 pk.1 pk.2 + wk)
          by ring, norm_mul]
        exact (mul_le_mul hih hsq_sum (norm_nonneg _) (by positivity)).trans_eq (mul_comm _ _)
      have hD_step : 2 / (10 ^ 10 : ℝ) ≤ (2 / 100 : ℝ) *
          ((203 / 100 : ℝ) ^ k * (1 / (10 ^ 8 : ℝ))) := by
        nlinarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 203 / 100) (n := k)]
      have hc : ‖toC4 (cstep pk).1 (cstep pk).2 - (toC4 pk.1 pk.2) ^ 2‖ ≤ 2 / (10 ^ 10 : ℝ) := by
        have h' := norm_toC4_mul_ediv_sub pk.1 pk.2 pk.1 pk.2
        rw [show pk.1 * pk.2 + pk.2 * pk.1 = 2 * pk.1 * pk.2 by ring] at h'
        simpa [cstep, sq, hD_val] using h'
      have htri := (norm_add_le (toC4 (cstep pk).1 (cstep pk).2 - (toC4 pk.1 pk.2) ^ 2)
        ((toC4 pk.1 pk.2) ^ 2 - wk ^ 2)).trans (add_le_add hc hdiff_sq)
      rw [sub_add_sub_cancel] at htri
      rw [show (Complex.exp ((t : ℂ) * Complex.I)) ^ (2 ^ (k + 1)) = wk ^ 2 by
        dsimp [wk]; rw [← pow_mul, pow_succ], pow_succ' (203 / 100 : ℝ) k]
      change ‖toC4 (cstep pk).1 (cstep pk).2 - wk ^ 2‖ ≤ _; linarith
  have h8' : ‖toC4 (approxExp4 ak).1 (approxExp4 ak).2 -
      Complex.exp (((256 * t : ℝ) : ℂ) * Complex.I)‖ ≤ 3 / (10 ^ 6 : ℝ) := by
    rw [show Complex.exp (((256 * t : ℝ) : ℂ) * Complex.I) =
        (Complex.exp ((t : ℂ) * Complex.I)) ^ (2 ^ 8) by
      rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring]
    exact (hpow8 8 le_rfl).trans (by norm_num)
  have hfour_eq : fourier 1 ((genNarayanaRoot 4 * (ak : ℝ) : ℝ) : UnitAddCircle) =
      Complex.exp (((2 * Real.pi * ((r : ℝ) / (Q4 : ℝ) +
        (genNarayanaRoot 4 - (P4 : ℝ) / (Q4 : ℝ)) * (ak : ℝ)) : ℝ) : ℂ) * Complex.I) := by
    have hcirc : ((genNarayanaRoot 4 * (ak : ℝ) : ℝ) : UnitAddCircle) = (((r : ℝ) / (Q4 : ℝ) +
        (genNarayanaRoot 4 - (P4 : ℝ) / (Q4 : ℝ)) * (ak : ℝ) : ℝ) : UnitAddCircle) := by
      rw [QuotientAddGroup.eq_iff_sub_mem]
      refine ⟨((P4 * ak / Q4 : ℕ) : ℤ) + if 2 * r0 > Q4 then (1 : ℤ) else 0, ?_⟩
      simp only [zsmul_eq_mul, mul_one]; rw [← hdiv_r]; ring
    rw [hcirc, fourier_coe_apply]; congr 1; push_cast; ring
  have hphase : ‖Complex.exp (((256 * t : ℝ) : ℂ) * Complex.I) -
      fourier 1 ((genNarayanaRoot 4 * (ak : ℝ) : ℝ) : UnitAddCircle)‖ ≤ 1 / (10 ^ 6 : ℝ) := by
    rw [hfour_eq]; refine (norm_exp_ofReal_mul_I_sub_le _ _).trans ?_
    have hbr := genNarayanaRoot_four_bracket; rw [hQ_val] at hbr
    have hδ : |genNarayanaRoot 4 - (P4 : ℝ) / (10 ^ 28 : ℝ)| ≤ 1 / (10 ^ 28 : ℝ) := by
      rw [show ((P4 + 1 : ℕ) : ℝ) / (10 ^ 28 : ℝ) = (P4 : ℝ) / (10 ^ 28 : ℝ) + 1 / (10 ^ 28 : ℝ)
        by push_cast; ring] at hbr; rw [abs_le]; exact ⟨by linarith [hbr.1], by linarith [hbr.2]⟩
    have h256 : |256 * t - 2 * Real.pi * (r : ℝ) / (Q4 : ℝ)| ≤ 512 / (10 ^ 10 : ℝ) := by
      rw [show 256 * t - 2 * Real.pi * (r : ℝ) / (Q4 : ℝ) =
          256 * (t - 2 * Real.pi * (r : ℝ) / (256 * (Q4 : ℝ))) by ring,
        abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 256)]; linarith
    have hα_term : |2 * Real.pi * ((genNarayanaRoot 4 - (P4 : ℝ) / (Q4 : ℝ)) * (ak : ℝ))| ≤
        63 / (10 ^ 8 : ℝ) := by
      rw [hQ_val, abs_mul, abs_of_pos Real.two_pi_pos, abs_mul,
        abs_of_nonneg (a := (ak : ℝ)) (Nat.cast_nonneg ak)]
      exact (mul_le_mul (by linarith [Real.pi_lt_d2] : 2 * Real.pi ≤ 63 / 10)
        (mul_le_mul hδ (by exact_mod_cast hak : (ak : ℝ) ≤ 10 ^ 21) (Nat.cast_nonneg _)
          (by positivity)) (by positivity) (by positivity)).trans (by norm_num)
    have htr := abs_sub (256 * t - 2 * Real.pi * (r : ℝ) / (Q4 : ℝ))
      (2 * Real.pi * ((genNarayanaRoot 4 - (P4 : ℝ) / (Q4 : ℝ)) * (ak : ℝ)))
    rw [show 256 * t - 2 * Real.pi * (r : ℝ) / (Q4 : ℝ) -
        2 * Real.pi * ((genNarayanaRoot 4 - (P4 : ℝ) / (Q4 : ℝ)) * (ak : ℝ)) =
      256 * t - 2 * Real.pi * ((r : ℝ) / (Q4 : ℝ) +
        (genNarayanaRoot 4 - (P4 : ℝ) / (Q4 : ℝ)) * (ak : ℝ)) by ring] at htr
    linarith
  have htri := norm_add_le (toC4 (approxExp4 ak).1 (approxExp4 ak).2 -
      Complex.exp (((256 * t : ℝ) : ℂ) * Complex.I))
    (Complex.exp (((256 * t : ℝ) : ℂ) * Complex.I) -
      fourier 1 ((genNarayanaRoot 4 * (ak : ℝ) : ℝ) : UnitAddCircle))
  rw [sub_add_sub_cancel] at htri; linarith

private noncomputable def weylNum4 (k : ℕ) : ℂ :=
  ∑ j ∈ Finset.range (genNarayana 4 k),
    fourier 1 ((genNarayanaRoot 4 * (hofstadterSeq 4 j : ℝ) : ℝ) : UnitAddCircle)

private lemma norm_weylNum4_le (k : ℕ) : ‖weylNum4 k‖ ≤ (genNarayana 4 k : ℝ) :=
  (norm_sum_le _ _).trans (by simp [fourier_apply])

private lemma weylNum4_rec (k : ℕ) :
    weylNum4 (k + 4) = weylNum4 (k + 3) +
      fourier 1 ((genNarayanaRoot 4 * (genNarayana 4 (k + 2) : ℝ) : ℝ) : UnitAddCircle) *
        weylNum4 k := by
  have ha0 := genNarayana_zero 4; have hmono := strictMono_genNarayana (d := 4) (by omega)
  have h4 : genNarayana 4 (k + 4) = genNarayana 4 (k + 3) + genNarayana 4 k := by
    simpa [Nat.add_comm 4 k] using genNarayana_add_self (d := 4) (by omega) k
  have h2 : 2 ≤ genNarayana 4 (k + 4) := by
    have := hmono.monotone (by omega : 1 ≤ k + 4)
    have : genNarayana 4 1 = 2 := genNarayana_of_lt (by omega); omega
  have hrec := weylSum_replacementSeq_recurrence hmono ha0 (fun k ↦ (genNarayanaShift 4 k : ℤ))
    (genNarayanaRoot 4) h2
  rw [strictBaseIdx_apply_succ hmono ha0 (k + 3),
    show genNarayana 4 (k + 4) - genNarayana 4 (k + 3) = genNarayana 4 k by omega,
    genNarayanaShift_succ, Int.cast_natCast] at hrec
  have hW (m : ℕ) : (genNarayana 4 m : ℂ) * weylSum (fun j ↦ genNarayanaRoot 4 *
      (replacementSeq (genNarayana 4) (fun k ↦ (genNarayanaShift 4 k : ℤ)) j : ℝ))
      (genNarayana 4 m) = weylNum4 m := by
    have hm0 := (genNarayana_pos 4 m).ne'
    rw [weylSum_of_ne_zero _ hm0, one_div, ← mul_assoc,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hm0), one_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [← realCast_replacementSeqNat, hofstadterSeq_eq_replacementSeq (d := 4) (by omega)]
  have hmul := congrArg (fun z : ℂ ↦ (genNarayana 4 (k + 4) : ℂ) * z) hrec
  have hne4 : (genNarayana 4 (k + 4) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (genNarayana_pos 4 _).ne'
  rw [mul_add] at hmul; simp only [← mul_assoc, mul_div_cancel₀ _ hne4] at hmul
  rw [mul_assoc, mul_left_comm (genNarayana 4 k : ℂ), hW (k + 4), hW (k + 3), hW k] at hmul
  simpa [Nat.add_comm 4 k, add_comm] using hmul

private lemma stateRun_a_eq (k : ℕ) :
    (stateRun k state0).a0 = genNarayana 4 k ∧ (stateRun k state0).a1 = genNarayana 4 (k + 1) ∧
      (stateRun k state0).a2 = genNarayana 4 (k + 2) ∧
      (stateRun k state0).a3 = genNarayana 4 (k + 3) := by
  induction k with
  | zero => exact ⟨(genNarayana_zero 4).symm, (genNarayana_of_lt (by omega)).symm,
      (genNarayana_of_lt (by omega)).symm, (genNarayana_of_lt (by omega)).symm⟩
  | succ k ih =>
    rw [stateRun_add k 1 state0]
    have h4 : genNarayana 4 (k + 4) = genNarayana 4 (k + 3) + genNarayana 4 k := by
      simpa [Nat.add_comm 4 k] using genNarayana_add_self (d := 4) (by omega) k
    exact ⟨ih.2.1, ih.2.2.1, ih.2.2.2, by dsimp [stateRun, stateStep]; rw [ih.2.2.2, ih.1, ← h4]⟩

private lemma toC4_add (a₁ b₁ a₂ b₂ : ℤ) : toC4 (a₁ + a₂) (b₁ + b₂) = toC4 a₁ b₁ + toC4 a₂ b₂ := by
  dsimp [toC4]; push_cast; ring

private lemma stateRun_approx {k : ℕ} (hk : k ≤ 144) :
    let st := stateRun k state0
    ‖weylNum4 k - toC4 st.s0re st.s0im‖ ≤
        ((k + 1 : ℕ) : ℝ) * (5 / 10 ^ 6 : ℝ) * (genNarayana 4 k : ℝ) ∧
      ‖weylNum4 (k + 1) - toC4 st.s1re st.s1im‖ ≤
        ((k + 2 : ℕ) : ℝ) * (5 / 10 ^ 6 : ℝ) * (genNarayana 4 (k + 1) : ℝ) ∧
      ‖weylNum4 (k + 2) - toC4 st.s2re st.s2im‖ ≤
        ((k + 3 : ℕ) : ℝ) * (5 / 10 ^ 6 : ℝ) * (genNarayana 4 (k + 2) : ℝ) ∧
      ‖weylNum4 (k + 3) - toC4 st.s3re st.s3im‖ ≤
        ((k + 4 : ℕ) : ℝ) * (5 / 10 ^ 6 : ℝ) * (genNarayana 4 (k + 3) : ℝ) := by
  have ha0 : genNarayana 4 0 = 1 := genNarayana_zero 4
  have ha1 : genNarayana 4 1 = 2 := genNarayana_of_lt (by omega)
  have ha2 : genNarayana 4 2 = 3 := genNarayana_of_lt (by omega)
  have ha3 : genNarayana 4 3 = 4 := genNarayana_of_lt (by omega)
  induction k with
  | zero =>
    have hH0 := hofstadterSeq_zero 4; have hH1 := hofstadterSeq_one 4
    have hH2 : hofstadterSeq 4 2 = 1 := by rw [hofstadterSeq_succ_succ 4 0]; simp [hH1]
    have hH3 : hofstadterSeq 4 3 = 2 := by rw [hofstadterSeq_succ_succ 4 1]; simp [hH2, hH1]
    have he1 := norm_toC4_approxExp4_sub (ak := 1) (by norm_num)
    have he2 := norm_toC4_approxExp4_sub (ak := 2) (by norm_num)
    set u1 := fourier 1 ((genNarayanaRoot 4 * ((1 : ℕ) : ℝ) : ℝ) : UnitAddCircle)
    set u2 := fourier 1 ((genNarayanaRoot 4 * ((2 : ℕ) : ℝ) : ℝ) : UnitAddCircle)
    set c1 := toC4 (approxExp4 1).1 (approxExp4 1).2
    set c2 := toC4 (approxExp4 2).1 (approxExp4 2).2
    have hD1 : toC4 D4 0 = 1 := by dsimp [toC4, D4]; norm_num
    have h2m (r i : ℤ) : toC4 (2 * r) (2 * i) = 2 * toC4 r i := by dsimp [toC4]; push_cast; ring
    have hf0 : fourier 1 ((genNarayanaRoot 4 * (0 : ℝ) : ℝ) : UnitAddCircle) = 1 := by simp
    have hw0 : weylNum4 0 = 1 := by
      simp only [weylNum4, ha0, Finset.range_one, Finset.sum_singleton, hH0, Nat.cast_zero, hf0]
    have hw1 : weylNum4 1 = 1 + u1 := by
      simp only [weylNum4, ha1, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton,
        hH0, hH1, Nat.cast_zero, hf0]; rfl
    have hw2 : weylNum4 2 = 1 + 2 * u1 := by
      simp only [weylNum4, ha2, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton,
        hH0, hH1, hH2, Nat.cast_zero, hf0]; change (1 + u1) + u1 = 1 + 2 * u1; ring
    have hw3 : weylNum4 3 = 1 + 2 * u1 + u2 := by
      simp only [weylNum4, ha3, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton,
        hH0, hH1, hH2, hH3, Nat.cast_zero, hf0]; change ((1 + u1) + u1) + u2 = 1 + 2 * u1 + u2; ring
    dsimp [stateRun, state0]; refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hw0, hD1, sub_self, norm_zero]; positivity
    · rw [hw1, ← zero_add (approxExp4 1).2, toC4_add, hD1,
        show (1 + u1) - (1 + c1) = u1 - c1 by ring, norm_sub_rev, ha1]; push_cast; linarith
    · rw [hw2, ← zero_add (2 * (approxExp4 1).2), toC4_add, hD1, h2m,
        show (1 + 2 * u1) - (1 + 2 * c1) = 2 * (u1 - c1) by ring, norm_mul, Complex.norm_ofNat,
        norm_sub_rev, ha2]; push_cast; linarith
    · rw [hw3, toC4_add, ← zero_add (2 * (approxExp4 1).2), toC4_add, hD1, h2m,
        show (1 + 2 * u1 + u2) - (1 + 2 * c1 + c2) = 2 * (u1 - c1) + (u2 - c2) by ring, ha3]
      have htri : ‖2 * (u1 - c1) + (u2 - c2)‖ ≤ 2 * ‖c1 - u1‖ + ‖c2 - u2‖ :=
        (norm_add_le _ _).trans (by rw [norm_mul, Complex.norm_ofNat, norm_sub_rev u1 c1,
          norm_sub_rev u2 c2])
      push_cast; linarith
  | succ k ih =>
    have ⟨hs0, hs1, hs2, hs3⟩ := ih (by omega)
    rw [show stateRun (k + 1) state0 = stateStep (stateRun k state0) by
      rw [stateRun_add k 1 state0]; rfl]
    dsimp [stateStep]; refine ⟨hs1, hs2, hs3, ?_⟩
    set st := stateRun k state0; set u := approxExp4 st.a2; set uC := toC4 u.1 u.2
    set s0C := toC4 st.s0re st.s0im
    set rC := toC4 ((u.1 * st.s0re - u.2 * st.s0im).ediv D4)
      ((u.1 * st.s0im + u.2 * st.s0re).ediv D4)
    set uEx := fourier 1 ((genNarayanaRoot 4 * (genNarayana 4 (k + 2) : ℝ) : ℝ) : UnitAddCircle)
    have hD_val : (D4 : ℝ) = 10 ^ 10 := by norm_num [D4]
    have ha_eq := stateRun_a_eq k
    have h145 : genNarayana 4 145 ≤ 10 ^ 21 := by
      rw [← (stateRun_a_eq 144).2.1, stateRun_144_eq]; decide
    have hak2 : st.a2 ≤ 10 ^ 21 := (ha_eq.2.2.1 ▸ ((strictMono_genNarayana (d := 4)
      (by omega)).monotone (by omega)).trans h145)
    have hu_err : ‖uC - uEx‖ ≤ 4 / (10 ^ 6 : ℝ) := by
      change ‖toC4 (approxExp4 st.a2).1 (approxExp4 st.a2).2 -
        fourier 1 ((genNarayanaRoot 4 * (genNarayana 4 (k + 2) : ℝ) : ℝ) : UnitAddCircle)‖ ≤ _
      rw [ha_eq.2.2.1]; exact norm_toC4_approxExp4_sub (ha_eq.2.2.1 ▸ hak2)
    have huEx_norm : ‖uEx‖ = 1 := by
      rw [show uEx = fourier 1 ((genNarayanaRoot 4 * (genNarayana 4 (k + 2) : ℝ) : ℝ) :
        UnitAddCircle) from rfl, fourier_apply]; exact Circle.norm_coe _
    have huC_norm : ‖uC‖ ≤ 1 + 4 / (10 ^ 6 : ℝ) := by
      have := norm_add_le (uC - uEx) uEx; rw [sub_add_cancel, huEx_norm] at this; linarith
    have hr_err : ‖rC - uC * s0C‖ ≤ 2 / (D4 : ℝ) := norm_toC4_mul_ediv_sub u.1 u.2 st.s0re st.s0im
    have hsplit : weylNum4 (k + 4) - toC4 (st.s3re + (u.1 * st.s0re - u.2 * st.s0im).ediv D4)
          (st.s3im + (u.1 * st.s0im + u.2 * st.s0re).ediv D4) =
        (weylNum4 (k + 3) - toC4 st.s3re st.s3im) + (uEx - uC) * weylNum4 k +
          uC * (weylNum4 k - s0C) + (uC * s0C - rC) := by rw [toC4_add, weylNum4_rec k]; ring
    have htri := norm_add4_le (weylNum4 (k + 3) - toC4 st.s3re st.s3im)
      ((uEx - uC) * weylNum4 k) (uC * (weylNum4 k - s0C)) (uC * s0C - rC)
    have h1 : ‖(uEx - uC) * weylNum4 k‖ ≤ (4 / 10 ^ 6 : ℝ) * (genNarayana 4 k : ℝ) := by
      rw [norm_mul, norm_sub_rev uEx uC]
      exact mul_le_mul hu_err (norm_weylNum4_le k) (norm_nonneg _) (by positivity)
    have h2 : ‖uC * (weylNum4 k - s0C)‖ ≤ (1 + 4 / (10 ^ 6 : ℝ)) *
        (((k + 1 : ℕ) : ℝ) * (5 / 10 ^ 6 : ℝ) * (genNarayana 4 k : ℝ)) := by
      rw [norm_mul]; exact mul_le_mul huC_norm hs0 (norm_nonneg _) (by positivity)
    have h3 : ‖uC * s0C - rC‖ ≤ (2 / 10 ^ 10 : ℝ) * (genNarayana 4 k : ℝ) := by
      rw [norm_sub_rev, hD_val] at hr_err
      exact hr_err.trans (le_mul_of_one_le_right (by positivity)
        (by exact_mod_cast genNarayana_pos 4 k))
    have hk_le : ((k + 1 : ℕ) : ℝ) ≤ 144 := by exact_mod_cast (by omega : k + 1 ≤ 144)
    have hak_nn : (0 : ℝ) ≤ (genNarayana 4 k : ℝ) := Nat.cast_nonneg _
    have hsmall : (4 / 10 ^ 6 : ℝ) + (4 / 10 ^ 6 : ℝ) * (((k + 1 : ℕ) : ℝ) * (5 / 10 ^ 6 : ℝ)) +
        (2 / 10 ^ 10 : ℝ) ≤ 4 * (5 / 10 ^ 6 : ℝ) := by nlinarith
    have hcoeff : (4 / 10 ^ 6 : ℝ) * (genNarayana 4 k : ℝ) + (1 + 4 / (10 ^ 6 : ℝ)) *
        (((k + 1 : ℕ) : ℝ) * (5 / 10 ^ 6 : ℝ) * (genNarayana 4 k : ℝ)) + (2 / 10 ^ 10 : ℝ) *
        (genNarayana 4 k : ℝ) ≤ ((k + 5 : ℕ) : ℝ) * (5 / 10 ^ 6 : ℝ) * (genNarayana 4 k : ℝ) := by
      rw [show ((k + 5 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) + 4 by push_cast; ring]
      nlinarith [mul_le_mul_of_nonneg_right hsmall hak_nn]
    have hs3' := hs3.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (by omega : k + 4 ≤ k + 5)) (by positivity)) (Nat.cast_nonneg _))
    have ha4 : (genNarayana 4 (k + 4) : ℝ) =
        (genNarayana 4 (k + 3) : ℝ) + (genNarayana 4 k : ℝ) := by
      exact_mod_cast (by
        simpa [Nat.add_comm 4 k] using genNarayana_add_self (d := 4) (by omega) k)
    change ‖weylNum4 (k + 4) - _‖ ≤
      ((k + 5 : ℕ) : ℝ) * (5 / 10 ^ 6 : ℝ) * (genNarayana 4 (k + 4) : ℝ)
    rw [hsplit, ha4]; linarith

private lemma zh4_ge (k : ℕ) : (5 / 2 : ℝ) * (genNarayana 4 k : ℝ) ≤ zh4 k := by
  have ⟨h1, _⟩ := genNarayanaRoot_four_bounds
  have hle (j : ℕ) (hj : k ≤ j) : (genNarayana 4 k : ℝ) ≤ (genNarayana 4 j : ℝ) :=
    Nat.cast_le.mpr ((strictMono_genNarayana (d := 4) (by omega)).monotone hj)
  have hm1 := hle (k + 1) (by omega); have hm2 := hle (k + 2) (by omega)
  have hm3 := hle (k + 3) (by omega)
  have : (5 / 10 : ℝ) < (genNarayanaRoot 4) ^ 2 := by nlinarith
  have : (38 / 100 : ℝ) < (genNarayanaRoot 4) ^ 3 := by nlinarith
  have : (0 : ℝ) ≤ (genNarayana 4 k : ℝ) := Nat.cast_nonneg _
  dsimp [zh4]; nlinarith

private lemma tailBlock16_q4_bound (k r : ℕ) :
    (Q4 : ℝ) * ∑ j ∈ Finset.range r, V4 (k + 1 + j) ≤
      (tailBlock16 (genNarayana 4 (k + 3)) (genNarayana 4 (k + 2))
        (genNarayana 4 (k + 1)) (genNarayana 4 k) r : ℝ) := by
  have hQ4 (m : ℕ) :
      (Q4 : ℝ) * |err4 m| ≤ (errBound4 (genNarayana 4 (m + 1)) (genNarayana 4 m) : ℝ) := by
    have hQ : (Q4 : ℝ) = 10 ^ 28 := by norm_num [Q4]
    have hQR : (0 : ℝ) < (Q4 : ℝ) := by rw [hQ]; norm_num
    have hbr := genNarayanaRoot_four_bracket; rw [hQ] at hbr
    have hQP : |(Q4 : ℝ) * genNarayanaRoot 4 - (P4 : ℝ)| ≤ 1 := by
      rw [show ((P4 + 1 : ℕ) : ℝ) / (10 ^ 28 : ℝ) =
          (P4 : ℝ) / (10 ^ 28 : ℝ) + 1 / (10 ^ 28 : ℝ) by push_cast; ring] at hbr
      rw [hQ, abs_le]; exact ⟨by linarith [hbr.1], by linarith [hbr.2]⟩
    have hsplit : (Q4 : ℝ) * err4 m = (((P4 : ℤ) * (genNarayana 4 (m + 1) : ℤ) -
        (Q4 : ℤ) * (genNarayana 4 m : ℤ) : ℤ) : ℝ) +
        ((Q4 : ℝ) * genNarayanaRoot 4 - (P4 : ℝ)) * (genNarayana 4 (m + 1) : ℝ) := by
      dsimp [err4]; push_cast; ring
    have h2 : |((Q4 : ℝ) * genNarayanaRoot 4 - (P4 : ℝ)) * (genNarayana 4 (m + 1) : ℝ)| ≤
        (genNarayana 4 (m + 1) : ℝ) := by
      rw [abs_mul, abs_of_nonneg (a := (genNarayana 4 (m + 1) : ℝ)) (Nat.cast_nonneg _)]
      exact mul_le_of_le_one_left (Nat.cast_nonneg _) hQP
    have h3 : (errBound4 (genNarayana 4 (m + 1)) (genNarayana 4 m) : ℝ) =
        |(((P4 : ℤ) * (genNarayana 4 (m + 1) : ℤ) - (Q4 : ℤ) * (genNarayana 4 m : ℤ) : ℤ) : ℝ)| +
          (genNarayana 4 (m + 1) : ℝ) := by
      dsimp [errBound4]; rw [Nat.cast_add, Nat.cast_natAbs, Int.cast_abs]
    rw [← abs_of_pos hQR, ← abs_mul, hsplit]
    linarith [abs_add_le (((P4 : ℤ) * (genNarayana 4 (m + 1) : ℤ) -
      (Q4 : ℤ) * (genNarayana 4 m : ℤ) : ℤ) : ℝ)
      (((Q4 : ℝ) * genNarayanaRoot 4 - (P4 : ℝ)) * (genNarayana 4 (m + 1) : ℝ))]
  induction r generalizing k with | zero => simp [tailBlock16] | succ r ih =>
    rw [Finset.sum_range_succ', mul_add]
    have h4 : genNarayana 4 (k + 4) = genNarayana 4 (k + 3) + genNarayana 4 k := by
      simpa [Nat.add_comm 4 k] using genNarayana_add_self (d := 4) (by omega) k
    have hih := (by simpa [add_assoc, add_comm, add_left_comm] using ih (k + 1) :
      (Q4 : ℝ) * ∑ j ∈ Finset.range r, V4 (k + 1 + (j + 1)) ≤ _)
    have hQR : (0 : ℝ) < (Q4 : ℝ) := by norm_num [Q4]
    have h0 : (Q4 : ℝ) * V4 (k + 1) ≤
        max (errBound4 (genNarayana 4 (k + 2)) (genNarayana 4 (k + 1)) : ℝ)
          (max (errBound4 (genNarayana 4 (k + 3)) (genNarayana 4 (k + 2)) : ℝ)
            (errBound4 (genNarayana 4 (k + 4)) (genNarayana 4 (k + 3)) : ℝ)) := by
      dsimp [V4]; rw [mul_max_of_nonneg _ _ hQR.le, mul_max_of_nonneg _ _ hQR.le]
      exact max_le (le_max_of_le_right (le_max_of_le_right (hQ4 (k + 3))))
        (max_le (le_max_of_le_right (le_max_of_le_left (hQ4 (k + 2))))
          ((hQ4 (k + 1)).trans (le_max_left _ _)))
    dsimp [tailBlock16]; rw [← h4]; push_cast at h0 ⊢; linarith

private lemma Z144_lower_bound :
    (11 / 1000 : ℝ) * zh4 144 ≤
      ‖weylNum4 147 + (genNarayanaRoot 4 : ℂ) ^ 3 * weylNum4 146 +
        (genNarayanaRoot 4 : ℂ) ^ 2 * weylNum4 145 + (genNarayanaRoot 4 : ℂ) * weylNum4 144‖ := by
  set α := genNarayanaRoot 4; have hα0 : 0 < α := genNarayanaRoot_pos (d := 4) (by omega)
  have ⟨h1_lo, h1_hi⟩ := genNarayanaRoot_four_bounds
  have hst := stateRun_a_eq 144; have happ := stateRun_approx (k := 144) le_rfl
  rw [stateRun_144_eq] at hst happ
  have ha' : (st144.a0 : ℝ) = (genNarayana 4 144 : ℝ) ∧ (st144.a1 : ℝ) = (genNarayana 4 145 : ℝ) ∧
      (st144.a2 : ℝ) = (genNarayana 4 146 : ℝ) ∧ (st144.a3 : ℝ) = (genNarayana 4 147 : ℝ) :=
    ⟨by exact_mod_cast hst.1, by exact_mod_cast hst.2.1,
     by exact_mod_cast hst.2.2.1, by exact_mod_cast hst.2.2.2⟩
  let s0 := toC4 st144.s0re st144.s0im; let s1 := toC4 st144.s1re st144.s1im
  let s2 := toC4 st144.s2re st144.s2im; let s3 := toC4 st144.s3re st144.s3im
  let zApp : ℂ := s3 + (α : ℂ) ^ 3 * s2 + (α : ℂ) ^ 2 * s1 + (α : ℂ) * s0
  have hz_app : ‖(weylNum4 147 + (α : ℂ) ^ 3 * weylNum4 146 + (α : ℂ) ^ 2 * weylNum4 145 +
      (α : ℂ) * weylNum4 144) - zApp‖ ≤ (1 / 1000 : ℝ) * zh4 144 := by
    rw [show (weylNum4 147 + (α : ℂ) ^ 3 * weylNum4 146 + (α : ℂ) ^ 2 * weylNum4 145 +
        (α : ℂ) * weylNum4 144) - zApp = (weylNum4 147 - s3) + (α : ℂ) ^ 3 * (weylNum4 146 - s2) +
        (α : ℂ) ^ 2 * (weylNum4 145 - s1) + (α : ℂ) * (weylNum4 144 - s0) by dsimp [zApp]; ring]
    have htri := norm_add4_le (weylNum4 147 - s3) ((α : ℂ) ^ 3 * (weylNum4 146 - s2))
      ((α : ℂ) ^ 2 * (weylNum4 145 - s1)) ((α : ℂ) * (weylNum4 144 - s0))
    simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hα0] at htri
    have hb {m : ℕ} {s : ℂ} (h : ‖weylNum4 m - s‖ ≤ ((m + 1 : ℕ) : ℝ) * (5 / 10 ^ 6 : ℝ) *
        (genNarayana 4 m : ℝ)) (hm : ((m + 1 : ℕ) : ℝ) * (5 / 10 ^ 6 : ℝ) ≤ 1 / 1000) :
        ‖weylNum4 m - s‖ ≤ (1 / 1000 : ℝ) * (genNarayana 4 m : ℝ) :=
      h.trans (mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg _))
    have := mul_le_mul_of_nonneg_left (hb happ.1 (by norm_num)) hα0.le
    have := mul_le_mul_of_nonneg_left (hb happ.2.1 (by norm_num)) (pow_nonneg hα0.le 2)
    have := mul_le_mul_of_nonneg_left (hb happ.2.2.1 (by norm_num)) (pow_nonneg hα0.le 3)
    have := hb happ.2.2.2 (by norm_num); dsimp [zh4, α, s0, s1, s2, s3]; linarith
  have hs_bd {k} {s : ℂ} {a : ℕ} (ha : a = genNarayana 4 k)
      (hs : ‖weylNum4 k - s‖ ≤ ((k + 1 : ℕ) : ℝ) * (5 / 10 ^ 6 : ℝ) * (genNarayana 4 k : ℝ))
      (hk : ((k + 1 : ℕ) : ℝ) * (5 / 10 ^ 6 : ℝ) ≤ 1 / 1000) :
      ‖s‖ ≤ (1001 / 1000 : ℝ) * (a : ℝ) := by
    have := norm_sub_le (weylNum4 k) (weylNum4 k - s); rw [sub_sub_cancel] at this; subst ha
    have := mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg (α := ℝ) (genNarayana 4 k))
    linarith [norm_weylNum4_le k]
  let reZ : ℤ := 10000 * st144.s3re + 3802 * st144.s2re + 5248 * st144.s1re + 7245 * st144.s0re
  let imZ : ℤ := 10000 * st144.s3im + 3802 * st144.s2im + 5248 * st144.s1im + 7245 * st144.s0im
  let zhZ : ℤ := 10000 * (st144.a3 : ℤ) + 3802 * (st144.a2 : ℤ) +
    5248 * (st144.a1 : ℤ) + 7245 * (st144.a0 : ℤ)
  let zRat : ℂ := 10000 * s3 + 3802 * s2 + 5248 * s1 + 7245 * s0
  let zhRat : ℝ := 10000 * (st144.a3 : ℝ) + 3802 * (st144.a2 : ℝ) +
    5248 * (st144.a1 : ℝ) + 7245 * (st144.a0 : ℝ)
  have hRat_ge : (14 / 1000 : ℝ) * zhRat ≤ ‖zRat‖ := by
    have hD4_ne : (D4 : ℝ) ≠ 0 := by norm_num [D4]
    have hzRat_sq : (D4 : ℝ) ^ 2 * ‖zRat‖ ^ 2 = (reZ : ℝ) ^ 2 + (imZ : ℝ) ^ 2 := by
      rw [show zRat = toC4 reZ imZ by dsimp [zRat, s0, s1, s2, s3, reZ, imZ, toC4]; push_cast; ring,
        Complex.sq_norm, Complex.normSq_apply]; simp [toC4]; field_simp [hD4_ne]
    have hlowR : (196 : ℝ) * ((zhZ : ℝ) * (D4 : ℝ)) ^ 2 ≤
        1000000 * ((reZ : ℝ) ^ 2 + (imZ : ℝ) ^ 2) := by exact_mod_cast st144_lower
    have hlowR' : (D4 : ℝ) ^ 2 * ((14 / 1000 : ℝ) * zhRat) ^ 2 ≤ (D4 : ℝ) ^ 2 * ‖zRat‖ ^ 2 := by
      rw [hzRat_sq, show zhRat = (zhZ : ℝ) by dsimp [zhRat, zhZ]; push_cast; rfl]
      linarith [show (D4 : ℝ) ^ 2 * ((14 / 1000 : ℝ) * (zhZ : ℝ)) ^ 2 =
        (196 * ((zhZ : ℝ) * (D4 : ℝ)) ^ 2) / 1000000 by ring]
    exact (sq_le_sq₀ (by positivity : 0 ≤ (14 / 1000 : ℝ) * zhRat) (norm_nonneg _)).mp
      (le_of_mul_le_mul_left hlowR' (by norm_num [D4]))
  have h2_lo : (5247 : ℝ) / 10000 < α ^ 2 := by nlinarith
  have h2_hi : α ^ 2 < 5250 / 10000 := by nlinarith
  have h3_lo : (3801 : ℝ) / 10000 < α ^ 3 := by nlinarith
  have h3_hi : α ^ 3 < 3803 / 10000 := by nlinarith
  have hd1 : |10000 * α - 7245| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hd2 : |10000 * α ^ 2 - 5248| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hd3 : |10000 * α ^ 3 - 3802| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hsum_a : (st144.a2 : ℝ) + (st144.a1 : ℝ) + (st144.a0 : ℝ) ≤ 4 * zh4 144 := by
    have ha2_nn : (0 : ℝ) ≤ (st144.a2 : ℝ) := Nat.cast_nonneg _
    have ha1_nn : (0 : ℝ) ≤ (st144.a1 : ℝ) := Nat.cast_nonneg _
    have ha0_nn : (0 : ℝ) ≤ (st144.a0 : ℝ) := Nat.cast_nonneg _
    have := mul_le_mul_of_nonneg_right (by linarith : (1 / 4 : ℝ) ≤ α ^ 3) ha2_nn
    have := mul_le_mul_of_nonneg_right (by linarith : (1 / 4 : ℝ) ≤ α ^ 2) ha1_nn
    have := mul_le_mul_of_nonneg_right (by linarith : (1 / 4 : ℝ) ≤ α) ha0_nn
    have : (0 : ℝ) ≤ (genNarayana 4 147 : ℝ) := Nat.cast_nonneg _
    dsimp [zh4]; rw [← ha'.1, ← ha'.2.1, ← ha'.2.2.1]; linarith
  have hzRat_diff : ‖zRat - 10000 * zApp‖ ≤ 10 * zh4 144 := by
    rw [show zRat - 10000 * zApp = (((3802 - 10000 * α ^ 3 : ℝ) : ℂ) * s2) +
        (((5248 - 10000 * α ^ 2 : ℝ) : ℂ) * s1) + (((7245 - 10000 * α : ℝ) : ℂ) * s0) by
      dsimp [zRat, zApp]; push_cast; ring]
    have htri := (norm_add_le ((((3802 - 10000 * α ^ 3 : ℝ) : ℂ) * s2) +
        (((5248 - 10000 * α ^ 2 : ℝ) : ℂ) * s1)) (((7245 - 10000 * α : ℝ) : ℂ) * s0)).trans
      (add_le_add (norm_add_le _ _) le_rfl)
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs] at htri
    rw [abs_sub_comm 3802, abs_sub_comm 5248, abs_sub_comm 7245] at htri
    have := mul_le_mul hd3 (hs_bd hst.2.2.1 happ.2.2.1 (by norm_num)) (norm_nonneg _) (by norm_num)
    have := mul_le_mul hd2 (hs_bd hst.2.1 happ.2.1 (by norm_num)) (norm_nonneg _) (by norm_num)
    have := mul_le_mul hd1 (hs_bd hst.1 happ.1 (by norm_num)) (norm_nonneg _) (by norm_num)
    linarith
  have hzhRat_ge : 9990 * zh4 144 ≤ zhRat := by
    have := mul_le_mul_of_nonneg_right (by linarith : -1 ≤ 3802 - 10000 * α ^ 3)
      (Nat.cast_nonneg (α := ℝ) st144.a2)
    have := mul_le_mul_of_nonneg_right (by linarith : -2 ≤ 5248 - 10000 * α ^ 2)
      (Nat.cast_nonneg (α := ℝ) st144.a1)
    have := mul_le_mul_of_nonneg_right (by linarith : 0 ≤ 7245 - 10000 * α)
      (Nat.cast_nonneg (α := ℝ) st144.a0)
    have : zhRat - 10000 * zh4 144 = (3802 - 10000 * α ^ 3) * (st144.a2 : ℝ) +
        (5248 - 10000 * α ^ 2) * (st144.a1 : ℝ) + (7245 - 10000 * α) * (st144.a0 : ℝ) := by
      dsimp [zhRat, zh4]; rw [ha'.1, ha'.2.1, ha'.2.2.1, ha'.2.2.2]; ring
    linarith
  have hzApp_ge : (12 / 1000 : ℝ) * zh4 144 ≤ ‖zApp‖ := by
    have htri := norm_sub_le (10000 * zApp) (10000 * zApp - zRat)
    rw [sub_sub_cancel, norm_sub_rev, norm_mul, Complex.norm_ofNat] at htri; linarith
  have htri := norm_add_le (zApp - (weylNum4 147 + (α : ℂ) ^ 3 * weylNum4 146 +
      (α : ℂ) ^ 2 * weylNum4 145 + (α : ℂ) * weylNum4 144)) (weylNum4 147 +
      (α : ℂ) ^ 3 * weylNum4 146 + (α : ℂ) ^ 2 * weylNum4 145 + (α : ℂ) * weylNum4 144)
  rw [sub_add_cancel, norm_sub_rev] at htri; linarith

/-- **Non-uniformity for $d = 4$ (Section 8, lines 960–971 & Theorem 1.2)**:
the empirical distributions of $\alpha_4 H_4(n) \bmod 1$ converge weakly to a limit measure
$\mu \ne \mathrm{haarAddCircle}$ on `UnitAddCircle`. -/
theorem tendsto_empiricalCircleMeasure_hofstadterSeq_four_nonuniform :
    ∃ μ : ProbabilityMeasure UnitAddCircle,
      Tendsto (empiricalCircleMeasure (fun n ↦ genNarayanaRoot 4 * (hofstadterSeq 4 n : ℝ)))
        atTop (𝓝 μ) ∧
      μ ≠ AddCircle.haarAddCircle.toProbabilityMeasure := by
  obtain ⟨μ, hμ⟩ := tendsto_empiricalCircleMeasure_hofstadterSeq_four (genNarayanaRoot 4)
  refine ⟨μ, hμ, ?_⟩; set α := genNarayanaRoot 4
  have hα0 : 0 < α := genNarayanaRoot_pos (d := 4) (by omega)
  let L : ℂ := ∫ x, fourier 1 x ∂(μ : Measure UnitAddCircle)
  have hL_lim : Tendsto (fun m ↦ weylNum4 m / (genNarayana 4 m : ℂ)) atTop (𝓝 L) := by
    refine (((MeasureTheory.ProbabilityMeasure.tendsto_iff_forall_integral_fourier_tendsto.1
      hμ) 1).comp (strictMono_genNarayana (d := 4) (by omega)).tendsto_atTop).congr fun m ↦ ?_
    have hm0 := (genNarayana_pos 4 m).ne'
    rw [Function.comp_apply, integral_fourier_empiricalCircleMeasure _ 1 hm0,
      weylSum_of_ne_zero _ hm0, one_div, mul_comm (genNarayana 4 m : ℂ)⁻¹, ← div_eq_mul_inv]
    congr 1; simp only [weylNum4, Int.cast_one, one_mul, α]
  let Z : ℕ → ℂ := fun k ↦ weylNum4 (k + 3) + (α : ℂ) ^ 3 * weylNum4 (k + 2) +
    (α : ℂ) ^ 2 * weylNum4 (k + 1) + (α : ℂ) * weylNum4 k
  have hZ_lim : Tendsto (fun k ↦ Z k / (zh4 k : ℂ)) atTop (𝓝 L) := by
    let δ : ℕ → ℂ := fun m ↦ weylNum4 m / (genNarayana 4 m : ℂ) - L
    have hδ0 : Tendsto (fun m ↦ ‖δ m‖) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mp (sub_self L ▸ hL_lim.sub_const L)
    have h0 : Tendsto (fun k ↦ ‖δ (k + 3)‖ + ‖δ (k + 2)‖ + ‖δ (k + 1)‖ + ‖δ k‖) atTop (𝓝 0) := by
      simpa using (((((tendsto_add_atTop_iff_nat 3).mpr hδ0).add ((tendsto_add_atTop_iff_nat 2).mpr
        hδ0)).add ((tendsto_add_atTop_iff_nat 1).mpr hδ0)).add hδ0)
    have hsub : Tendsto (fun k ↦ Z k / (zh4 k : ℂ) - L) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun k ↦ ?_) h0
      have hzh0 := zh4_pos k; have hzhC : (zh4 k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hzh0.ne'
      have hm (m : ℕ) : weylNum4 m - (genNarayana 4 m : ℂ) * L = (genNarayana 4 m : ℂ) * δ m := by
        dsimp [δ]; field_simp [Nat.cast_ne_zero.mpr (genNarayana_pos 4 m).ne']
      have hsplit : Z k / (zh4 k : ℂ) - L = ((genNarayana 4 (k + 3) : ℂ) * δ (k + 3) +
          (α : ℂ) ^ 3 * (genNarayana 4 (k + 2) : ℂ) * δ (k + 2) + (α : ℂ) ^ 2 *
          (genNarayana 4 (k + 1) : ℂ) * δ (k + 1) + (α : ℂ) * (genNarayana 4 k : ℂ) * δ k) /
          (zh4 k : ℂ) := by
        have hzh_cast : (zh4 k : ℂ) = (genNarayana 4 (k + 3) : ℂ) + (α : ℂ) ^ 3 *
            (genNarayana 4 (k + 2) : ℂ) + (α : ℂ) ^ 2 * (genNarayana 4 (k + 1) : ℂ) +
            (α : ℂ) * (genNarayana 4 k : ℂ) := by dsimp [zh4, α]; push_cast; rfl
        rw [div_sub' hzhC]; congr 1; dsimp [Z]
        linear_combination hm (k + 3) + (α : ℂ) ^ 3 * hm (k + 2) +
          (α : ℂ) ^ 2 * hm (k + 1) + (α : ℂ) * hm k - L * hzh_cast
      rw [hsplit, norm_div, Complex.norm_real, Real.norm_of_nonneg hzh0.le, div_le_iff₀ hzh0]
      have htri := norm_add4_le ((genNarayana 4 (k + 3) : ℂ) * δ (k + 3))
        ((α : ℂ) ^ 3 * (genNarayana 4 (k + 2) : ℂ) * δ (k + 2))
        ((α : ℂ) ^ 2 * (genNarayana 4 (k + 1) : ℂ) * δ (k + 1))
        ((α : ℂ) * (genNarayana 4 k : ℂ) * δ k)
      simp only [norm_mul, norm_pow, Complex.norm_real, Complex.norm_natCast,
        Real.norm_of_nonneg hα0.le] at htri
      have c0 : 0 ≤ α * (genNarayana 4 k : ℝ) := mul_nonneg hα0.le (Nat.cast_nonneg _)
      have c1 : 0 ≤ α ^ 2 * (genNarayana 4 (k + 1) : ℝ) :=
        mul_nonneg (pow_nonneg hα0.le 2) (Nat.cast_nonneg _)
      have c2 : 0 ≤ α ^ 3 * (genNarayana 4 (k + 2) : ℝ) :=
        mul_nonneg (pow_nonneg hα0.le 3) (Nat.cast_nonneg _)
      have c3 : 0 ≤ (genNarayana 4 (k + 3) : ℝ) := Nat.cast_nonneg _
      have hzh : zh4 k = (genNarayana 4 (k + 3) : ℝ) + α ^ 3 * (genNarayana 4 (k + 2) : ℝ) +
          α ^ 2 * (genNarayana 4 (k + 1) : ℝ) + α * (genNarayana 4 k : ℝ) := rfl
      nlinarith [norm_nonneg (δ (k + 3)), norm_nonneg (δ (k + 2)),
        norm_nonneg (δ (k + 1)), norm_nonneg (δ k)]
    simpa using hsub.add (tendsto_const_nhds (x := L))
  have hZ_step (k : ℕ) : ‖Z (k + 1) / (zh4 (k + 1) : ℂ) - Z k / (zh4 k : ℂ)‖ ≤
      2 * |err4 (k + 1)| := by
    set u := fourier 1 ((α * (genNarayana 4 (k + 2) : ℝ) : ℝ) : UnitAddCircle)
    have hspecC : (α : ℂ) ^ 4 + (α : ℂ) = 1 := by
      exact_mod_cast genNarayanaRoot_spec (d := 4) (by omega)
    have hnum : (α : ℂ) * Z (k + 1) - Z k = (α : ℂ) * (u - 1) * weylNum4 k := by
      dsimp [Z]; rw [weylNum4_rec k]; linear_combination weylNum4 (k + 3) * hspecC
    have hdiff_eq : Z (k + 1) / (zh4 (k + 1) : ℂ) - Z k / (zh4 k : ℂ) =
        ((α : ℂ) * (u - 1) * weylNum4 k) / (zh4 k : ℂ) := by
      have h1 : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα0.ne'
      have h2 : (zh4 (k + 1) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (zh4_pos (k + 1)).ne'
      have hzh_eq : (zh4 k : ℂ) = (α : ℂ) * (zh4 (k + 1) : ℂ) := by exact_mod_cast (zh4_step k).symm
      rw [← hnum, hzh_eq]; field_simp [h1, h2]
    have hu_err : ‖u - 1‖ ≤ 2 * Real.pi * |err4 (k + 1)| := by
      have hu_eq : u = CircleMethod.stdExp (α * (genNarayana 4 (k + 2) : ℝ)) := by
        change fourier 1 ((α * (genNarayana 4 (k + 2) : ℝ) : ℝ) : UnitAddCircle) = _
        rw [CircleMethod.stdExp_def, fourier_coe_apply]; simp
      rw [hu_eq]
      refine (CircleMethod.norm_stdExp_sub_one_le_two_pi_mul_distInt _).trans
        (mul_le_mul_of_nonneg_left ?_ (by positivity))
      simpa [err4, α] using Real.distInt_le_abs_sub_int (α * (genNarayana 4 (k + 2) : ℝ))
        (genNarayana 4 (k + 1))
    rw [hdiff_eq, norm_div, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hα0.le, Real.norm_of_nonneg (zh4_pos k).le]
    have hnum_le := mul_le_mul (mul_le_mul_of_nonneg_left hu_err hα0.le) (norm_weylNum4_le k)
      (norm_nonneg _) (by positivity)
    have hdiv_le : α * (2 * Real.pi * |err4 (k + 1)|) * (genNarayana 4 k : ℝ) / zh4 k ≤
        (α * (2 * Real.pi) / (5 / 2 : ℝ)) * |err4 (k + 1)| := by
      rw [div_le_iff₀ (zh4_pos k)]
      exact (show α * (2 * Real.pi * |err4 (k + 1)|) * (genNarayana 4 k : ℝ) =
        (α * (2 * Real.pi) / (5 / 2 : ℝ)) * |err4 (k + 1)| * ((5 / 2 : ℝ) * (genNarayana 4 k : ℝ))
        by ring).symm ▸ mul_le_mul_of_nonneg_left (zh4_ge k) (by positivity)
    have h3 : α * (2 * Real.pi) ≤ (7245 / 10000 : ℝ) * (2 * 3.15) :=
      mul_le_mul genNarayanaRoot_four_bounds.2.le (by linarith [Real.pi_lt_d2])
        (by positivity) (by norm_num)
    exact ((div_le_div_of_nonneg_right hnum_le (zh4_pos k).le).trans hdiv_le).trans
      (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))
  have htail : ‖L - Z 144 / (zh4 144 : ℂ)‖ ≤ 3 / (1000 : ℝ) := by
    refine le_of_tendsto ((continuous_norm.tendsto _).comp (((tendsto_add_atTop_iff_nat 144).mpr
      hZ_lim).sub_const (Z 144 / (zh4 144 : ℂ)))) (Eventually.of_forall fun N ↦ ?_)
    dsimp only [Function.comp_apply]
    have htele (N : ℕ) : ‖Z (144 + N) / (zh4 (144 + N) : ℂ) - Z 144 / (zh4 144 : ℂ)‖ ≤
        ∑ m ∈ Finset.range N, 2 * |err4 (144 + m + 1)| := by
      induction N with | zero => simp | succ N ih =>
        have htri := norm_add_le (Z (144 + (N + 1)) / (zh4 (144 + (N + 1)) : ℂ) -
            Z (144 + N) / (zh4 (144 + N) : ℂ))
          (Z (144 + N) / (zh4 (144 + N) : ℂ) - Z 144 / (zh4 144 : ℂ))
        rw [sub_add_sub_cancel] at htri
        rw [Finset.sum_range_succ, add_comm (∑ m ∈ Finset.range N, _)]
        exact htri.trans (add_le_add (by simpa [add_assoc] using hZ_step (144 + N)) ih)
    have herr_le : ∑ m ∈ Finset.range N, 2 * |err4 (144 + m + 1)| ≤
        2 * ∑ m ∈ Finset.range N, V4 (145 + m) := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun m _ ↦ ?_
      rw [show 144 + m + 1 = 145 + m by omega]
      exact mul_le_mul_of_nonneg_left (le_trans (le_max_right _ _) (le_max_right _ _)) (by norm_num)
    have hQ4_bd : ∑ r ∈ Finset.range 16, V4 (145 + r) ≤ 6 * (10 ^ 24 : ℝ) / (10 ^ 28 : ℝ) := by
      have hst := stateRun_a_eq 144; rw [stateRun_144_eq] at hst
      have hle : (tailBlock16 (genNarayana 4 147) (genNarayana 4 146) (genNarayana 4 145)
          (genNarayana 4 144) 16 : ℝ) ≤ 6 * (10 ^ 24 : ℝ) := by
        rw [← hst.1, ← hst.2.1, ← hst.2.2.1, ← hst.2.2.2]; exact_mod_cast tailBlock16_le
      rw [le_div_iff₀ (by norm_num), mul_comm, ← show (Q4 : ℝ) = 10 ^ 28 by norm_num [Q4]]
      have htb := tailBlock16_q4_bound 144 16
      rw [show (144 + 1 : ℕ) = 145 by rfl] at htb; exact htb.trans hle
    have hteleN := htele N; rw [add_comm 144 N] at hteleN
    linarith [hteleN, herr_le, V4_tail_sum_le 145 N, hQ4_bd]
  have hL_ge : 8 / (1000 : ℝ) ≤ ‖L‖ := by
    have hdiv_ge : (11 / 1000 : ℝ) ≤ ‖Z 144 / (zh4 144 : ℂ)‖ := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (zh4_pos 144).le,
        le_div_iff₀ (zh4_pos 144)]; exact Z144_lower_bound
    have htri := norm_add_le (Z 144 / (zh4 144 : ℂ) - L) L
    rw [sub_add_cancel, norm_sub_rev] at htri; linarith
  intro hhaar; have hL0 : L = 0 := by
    dsimp [L]; rw [hhaar, Measure.coe_toProbabilityMeasure]
    simpa [fourierCoeff, fourier_zero, Pi.single_apply] using
      congrFun (fourierCoeff_fourier (T := (1 : ℝ)) 1) 0
  rw [hL0, norm_zero] at hL_ge; norm_num at hL_ge


end Papers.arxiv_2206_00750
