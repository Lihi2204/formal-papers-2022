module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Polona Durcik and Mario Stipčić,
   "Quantitative bounds for products of simplices in subsets of the unit cube",
   arXiv:2206.10004 (2022-06-20), https://arxiv.org/abs/2206.10004. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_10004.CountingForms
public import Papers.arxiv_2206_10004.Defs
public import Papers.arxiv_2206_10004.SimplexMeasure

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Heat-Equation Telescoping for Smoothed Counting Forms

This module establishes uniform Gaussian domination bounds on compact scale intervals and proves the
heat-equation fundamental theorem of calculus identity
(`countingFormSmooth_sub_eq_sum_errorIntegralForm`) expressing
`countingFormSmooth V b lam A - countingFormSmooth V a lam A` as
`(2 * π)⁻¹ * ∑ v, errorIntegralForm V v lam a b A`.

## Main declarations

- `rescaledKernel_unitGaussian_le_of_Icc`: uniform Gaussian domination across `[s_lo, s_hi]`.
- `abs_unitGaussianLaplacian_le_rescaled`: pointwise bound on `|unitGaussianLaplacian d z|` by
  `unitGaussian d ((√2)⁻¹ • z)`.
- `abs_rescaledKernel_unitGaussianLaplacian_le_of_Icc`: uniform domination of
  `|rescaledKernel d s (unitGaussianLaplacian d) z|` on `[s_lo, s_hi]`.
- `errorIntegralForm_eq_prod_integral`: Fubini product-measure form of `errorIntegralForm`.
- `countingFormSmooth_sub_eq_sum_errorIntegralForm`: heat-equation telescoping identity.

## Source correspondence

Formalizes `\label{heateqn}` (`main.tex:327-333`) and `\label{diffexpr}` (`main.tex:555-559`) of
`main.tex` (Polona Durcik and Mario Stipčić,
*Quantitative bounds for products of simplices in subsets of the unit cube*, arXiv:2206.10004).

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2206_10004

open MeasureTheory Real Set
open scoped BigOperators ENNReal

/-! ### Uniform Interval Domination for Rescaled Gaussians and Laplacians -/

section KernelBounds

/-- Uniform domination of `rescaledKernel d s (unitGaussian d)` across `s ∈ [s_lo, s_hi]` by a
constant multiple of `rescaledKernel d s_hi (unitGaussian d)`. -/
theorem rescaledKernel_unitGaussian_le_of_Icc {d : ℕ} {s_lo s s_hi : ℝ}
    (hs_lo : 0 < s_lo) (h1 : s_lo ≤ s) (h2 : s ≤ s_hi) (x : EuclideanSpace ℝ (Fin d)) :
    rescaledKernel d s (unitGaussian d) x ≤
      (s_hi / s_lo) ^ (d : ℝ) * rescaledKernel d s_hi (unitGaussian d) x := by
  have hs : 0 < s := hs_lo.trans_le h1
  have hs_hi : 0 < s_hi := hs.trans_le h2
  rw [rescaledKernel_apply, rescaledKernel_apply]
  have hpow : s ^ (-(d : ℝ)) ≤ (s_hi / s_lo) ^ (d : ℝ) * s_hi ^ (-(d : ℝ)) := by
    have heq : (s_hi / s_lo) ^ (d : ℝ) * s_hi ^ (-(d : ℝ)) = s_lo ^ (-(d : ℝ)) := by
      rw [Real.div_rpow hs_hi.le hs_lo.le, Real.rpow_neg hs_hi.le,
        Real.rpow_neg hs_lo.le, div_eq_mul_inv]
      ring_nf
      rw [mul_right_comm, mul_inv_cancel₀ (Real.rpow_pos_of_pos hs_hi _).ne', one_mul]
    rw [heq]
    exact Real.rpow_le_rpow_of_nonpos hs_lo h1 (by simp)
  have hexp : unitGaussian d (s⁻¹ • x) ≤ unitGaussian d (s_hi⁻¹ • x) := by
    rw [unitGaussian_apply, unitGaussian_apply, Real.exp_le_exp]
    have hnorm : ‖s_hi⁻¹ • x‖ ^ 2 ≤ ‖s⁻¹ • x‖ ^ 2 := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (inv_pos.2 hs_hi), abs_of_pos (inv_pos.2 hs), mul_pow, mul_pow]
      have hinv : s_hi⁻¹ ≤ s⁻¹ := inv_anti₀ hs h2
      have hsq : (s_hi⁻¹) ^ 2 ≤ (s⁻¹) ^ 2 := by nlinarith [inv_pos.2 hs_hi]
      exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
    nlinarith [Real.pi_pos]
  calc s ^ (-(d : ℝ)) * unitGaussian d (s⁻¹ • x)
      ≤ ((s_hi / s_lo) ^ (d : ℝ) * s_hi ^ (-(d : ℝ))) * unitGaussian d (s⁻¹ • x) :=
        mul_le_mul_of_nonneg_right hpow (unitGaussian_nonneg _)
    _ ≤ ((s_hi / s_lo) ^ (d : ℝ) * s_hi ^ (-(d : ℝ))) * unitGaussian d (s_hi⁻¹ • x) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = (s_hi / s_lo) ^ (d : ℝ) * (s_hi ^ (-(d : ℝ)) * unitGaussian d (s_hi⁻¹ • x)) := by ring

/-- Pointwise domination of `|unitGaussianLaplacian d z|` by a multiple of the dilated Gaussian
`unitGaussian d ((√2)⁻¹ • z)`. -/
theorem abs_unitGaussianLaplacian_le_rescaled (d : ℕ) (z : EuclideanSpace ℝ (Fin d)) :
    |unitGaussianLaplacian d z| ≤
      (2 * Real.pi * (d : ℝ) + 8 * Real.pi) * unitGaussian d ((Real.sqrt 2)⁻¹ • z) := by
  rw [unitGaussianLaplacian_apply, abs_mul, abs_of_pos (unitGaussian_pos z)]
  set u : ℝ := (Real.pi / 2) * ‖z‖ ^ 2
  have hu : 0 ≤ u := by positivity
  have hexp_u : 1 + u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
  have hu_le : u ≤ Real.exp u := by linarith
  have hz_eq : unitGaussian d z = Real.exp (-2 * u) := by
    rw [unitGaussian_apply]; congr 1; simp only [u]; ring
  have hres_eq : unitGaussian d ((Real.sqrt 2)⁻¹ • z) = Real.exp (-u) := by
    rw [unitGaussian_apply, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.2 (Real.sqrt_pos.2 zero_lt_two)), mul_pow, inv_pow,
      Real.sq_sqrt zero_le_two]
    congr 1; simp only [u]; ring
  have hexp_split : Real.exp (-2 * u) = Real.exp (-u) / Real.exp u := by
    rw [div_eq_mul_inv, ← Real.exp_neg, ← Real.exp_add]; congr 1; ring
  have h1 : unitGaussian d z ≤ unitGaussian d ((Real.sqrt 2)⁻¹ • z) := by
    rw [hz_eq, hres_eq, Real.exp_le_exp]; linarith
  have h2 : ‖z‖ ^ 2 * unitGaussian d z ≤
      (2 / Real.pi) * unitGaussian d ((Real.sqrt 2)⁻¹ • z) := by
    rw [hz_eq, hres_eq, hexp_split]
    have hzu : ‖z‖ ^ 2 = (2 / Real.pi) * u := by
      simp only [u]; field_simp [Real.pi_ne_zero]
    rw [hzu]
    calc (2 / Real.pi) * u * (Real.exp (-u) / Real.exp u)
        = (2 / Real.pi) * Real.exp (-u) * (u / Real.exp u) := by ring
      _ ≤ (2 / Real.pi) * Real.exp (-u) * 1 := by
          refine mul_le_mul_of_nonneg_left ((div_le_one (Real.exp_pos u)).2 hu_le) (by positivity)
      _ = (2 / Real.pi) * Real.exp (-u) := by ring
  have hneg_nonpos : -2 * Real.pi * (d : ℝ) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith [Real.pi_pos]) (Nat.cast_nonneg d)
  calc |-2 * Real.pi * (d : ℝ) + 4 * Real.pi ^ 2 * ‖z‖ ^ 2| * unitGaussian d z
      ≤ (|-2 * Real.pi * (d : ℝ)| + |4 * Real.pi ^ 2 * ‖z‖ ^ 2|) * unitGaussian d z :=
        mul_le_mul_of_nonneg_right (abs_add_le _ _) (unitGaussian_nonneg z)
    _ = (2 * Real.pi * (d : ℝ) + 4 * Real.pi ^ 2 * ‖z‖ ^ 2) * unitGaussian d z := by
        rw [abs_of_nonpos hneg_nonpos, abs_of_nonneg (by positivity)]; ring_nf
    _ = 2 * Real.pi * (d : ℝ) * unitGaussian d z +
          4 * Real.pi ^ 2 * (‖z‖ ^ 2 * unitGaussian d z) := by ring
    _ ≤ 2 * Real.pi * (d : ℝ) * unitGaussian d ((Real.sqrt 2)⁻¹ • z) +
          4 * Real.pi ^ 2 * ((2 / Real.pi) * unitGaussian d ((Real.sqrt 2)⁻¹ • z)) := by gcongr
    _ = (2 * Real.pi * (d : ℝ) + 8 * Real.pi) * unitGaussian d ((Real.sqrt 2)⁻¹ • z) := by
        field_simp [Real.pi_ne_zero]; ring

/-- Uniform domination of `|rescaledKernel d s (unitGaussianLaplacian d) z|` across
`s ∈ [s_lo, s_hi]` by a constant multiple of `rescaledKernel d (√2 * s_hi) (unitGaussian d) z`. -/
theorem abs_rescaledKernel_unitGaussianLaplacian_le_of_Icc {d : ℕ} {s_lo s s_hi : ℝ}
    (hs_lo : 0 < s_lo) (h1 : s_lo ≤ s) (h2 : s ≤ s_hi) (z : EuclideanSpace ℝ (Fin d)) :
    |rescaledKernel d s (unitGaussianLaplacian d) z| ≤
      (2 * Real.pi * (d : ℝ) + 8 * Real.pi) * (Real.sqrt 2 * s_hi / s_lo) ^ (d : ℝ) *
        rescaledKernel d (Real.sqrt 2 * s_hi) (unitGaussian d) z := by
  have hs : 0 < s := hs_lo.trans_le h1
  have hs_hi : 0 < s_hi := hs.trans_le h2
  have hrt : 0 < Real.sqrt 2 := Real.sqrt_pos.2 zero_lt_two
  rw [rescaledKernel_apply, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hs _)]
  have hbase := abs_unitGaussianLaplacian_le_rescaled d (s⁻¹ • z)
  have hsm : (Real.sqrt 2)⁻¹ • (s⁻¹ • z) = (Real.sqrt 2 * s)⁻¹ • z := by
    rw [smul_smul, mul_inv_rev, mul_comm s⁻¹]
  rw [hsm] at hbase
  have hscale := rescaledKernel_unitGaussian_le_of_Icc (d := d)
    (mul_pos hrt hs_lo) (mul_le_mul_of_nonneg_left h1 hrt.le)
    (mul_le_mul_of_nonneg_left h2 hrt.le) z
  have hratio : Real.sqrt 2 * s_hi / (Real.sqrt 2 * s_lo) = s_hi / s_lo := by
    field_simp [hrt.ne']
  rw [hratio] at hscale
  have hpow_rt : s ^ (-(d : ℝ)) = (Real.sqrt 2) ^ (d : ℝ) * (Real.sqrt 2 * s) ^ (-(d : ℝ)) := by
    rw [Real.rpow_neg (mul_pos hrt hs).le, Real.mul_rpow hrt.le hs.le,
      Real.rpow_neg hs.le, mul_inv, ← mul_assoc,
      mul_inv_cancel₀ (Real.rpow_pos_of_pos hrt _).ne', one_mul]
  have hpow_comb : (Real.sqrt 2) ^ (d : ℝ) * (s_hi / s_lo) ^ (d : ℝ) =
      (Real.sqrt 2 * s_hi / s_lo) ^ (d : ℝ) := by
    rw [← Real.mul_rpow hrt.le (div_pos hs_hi hs_lo).le, mul_div_assoc']
  calc s ^ (-(d : ℝ)) * |unitGaussianLaplacian d (s⁻¹ • z)|
      ≤ s ^ (-(d : ℝ)) * ((2 * Real.pi * (d : ℝ) + 8 * Real.pi) *
          unitGaussian d ((Real.sqrt 2 * s)⁻¹ • z)) :=
        mul_le_mul_of_nonneg_left hbase (Real.rpow_nonneg hs.le _)
    _ = (2 * Real.pi * (d : ℝ) + 8 * Real.pi) * (Real.sqrt 2) ^ (d : ℝ) *
          rescaledKernel d (Real.sqrt 2 * s) (unitGaussian d) z := by
        rw [rescaledKernel_apply, hpow_rt]; ring
    _ ≤ (2 * Real.pi * (d : ℝ) + 8 * Real.pi) * (Real.sqrt 2) ^ (d : ℝ) *
          ((s_hi / s_lo) ^ (d : ℝ) * rescaledKernel d (Real.sqrt 2 * s_hi) (unitGaussian d) z) := by
        gcongr
    _ = (2 * Real.pi * (d : ℝ) + 8 * Real.pi) *
          ((Real.sqrt 2) ^ (d : ℝ) * (s_hi / s_lo) ^ (d : ℝ)) *
          rescaledKernel d (Real.sqrt 2 * s_hi) (unitGaussian d) z := by ring
    _ = (2 * Real.pi * (d : ℝ) + 8 * Real.pi) * (Real.sqrt 2 * s_hi / s_lo) ^ (d : ℝ) *
          rescaledKernel d (Real.sqrt 2 * s_hi) (unitGaussian d) z := by
        rw [hpow_comb]

private lemma finset_prod_le_prod {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha0 := hf a (Finset.mem_insert_self a s)
    have hag := hfg a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    exact mul_le_mul hag
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      hs0 (ha0.trans hag)

private lemma one_le_sqrt_two : (1 : ℝ) ≤ Real.sqrt 2 := by
  rw [← Real.sqrt_one]
  exact Real.sqrt_le_sqrt one_le_two

private lemma prodRescaledGaussian_le_of_Icc (d l : ℕ) {s_lo s s_hi : ℝ}
    (hs_lo : 0 < s_lo) (h1 : s_lo ≤ s) (h2 : s ≤ s_hi)
    (z : Fin l → EuclideanSpace ℝ (Fin d)) :
    prodRescaledGaussian d l (fun _ ↦ 1) s z ≤
      ((Real.sqrt 2 * s_hi / s_lo) ^ (d : ℝ)) ^ l *
        prodRescaledGaussian d l (fun _ ↦ 1) (Real.sqrt 2 * s_hi) z := by
  have hs : 0 < s := hs_lo.trans_le h1
  have hs_hi : 0 < s_hi := hs.trans_le h2
  have hs_max : s ≤ Real.sqrt 2 * s_hi :=
    h2.trans (le_mul_of_one_le_left hs_hi.le one_le_sqrt_two)
  simp only [prodRescaledGaussian_apply, mul_one]
  calc ∏ r : Fin l, rescaledKernel d s (unitGaussian d) (z r)
      ≤ ∏ r : Fin l, ((Real.sqrt 2 * s_hi / s_lo) ^ (d : ℝ) *
          rescaledKernel d (Real.sqrt 2 * s_hi) (unitGaussian d) (z r)) := by
        refine finset_prod_le_prod Finset.univ _ _
          (fun r _ ↦ rescaledKernel_nonneg hs.le unitGaussian_nonneg _) fun r _ ↦ ?_
        exact rescaledKernel_unitGaussian_le_of_Icc hs_lo h1 hs_max (z r)
    _ = ((Real.sqrt 2 * s_hi / s_lo) ^ (d : ℝ)) ^ l *
          ∏ r : Fin l, rescaledKernel d (Real.sqrt 2 * s_hi) (unitGaussian d) (z r) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]

private lemma abs_prodRescaledGaussianLaplacian_le_of_Icc (d l : ℕ) {s_lo s s_hi : ℝ}
    (hs_lo : 0 < s_lo) (h1 : s_lo ≤ s) (h2 : s ≤ s_hi)
    (z : Fin l → EuclideanSpace ℝ (Fin d)) :
    |prodRescaledGaussianLaplacian d l (fun _ ↦ 1) s z| ≤
      (l : ℝ) * ((2 * Real.pi * (d : ℝ) + 8 * Real.pi) *
        ((Real.sqrt 2 * s_hi / s_lo) ^ (d : ℝ)) ^ l) *
        prodRescaledGaussian d l (fun _ ↦ 1) (Real.sqrt 2 * s_hi) z := by
  have hs : 0 < s := hs_lo.trans_le h1
  have hs_hi : 0 < s_hi := hs.trans_le h2
  have hs_max : s ≤ Real.sqrt 2 * s_hi :=
    h2.trans (le_mul_of_one_le_left hs_hi.le one_le_sqrt_two)
  have hrt : 0 < Real.sqrt 2 := Real.sqrt_pos.2 zero_lt_two
  have hrt_hi : 0 < Real.sqrt 2 * s_hi := mul_pos hrt hs_hi
  rw [prodRescaledGaussianLaplacian_apply]
  let c : ℝ := (Real.sqrt 2 * s_hi / s_lo) ^ (d : ℝ)
  have hc_pos : 0 < c := by positivity
  have hterm : ∀ w : Fin l,
      |rescaledKernel d (s * 1) (unitGaussianLaplacian d) (z w) *
          ∏ r ∈ Finset.univ.erase w, rescaledKernel d (s * 1) (unitGaussian d) (z r)| ≤
        (2 * Real.pi * (d : ℝ) + 8 * Real.pi) * c ^ l *
          prodRescaledGaussian d l (fun _ ↦ 1) (Real.sqrt 2 * s_hi) z := by
    intro w
    simp only [mul_one]
    rw [abs_mul, abs_of_nonneg (Finset.prod_nonneg fun r _ ↦
      rescaledKernel_nonneg hs.le unitGaussian_nonneg _)]
    have hlap := abs_rescaledKernel_unitGaussianLaplacian_le_of_Icc hs_lo h1 h2 (z w)
    have hrest : ∏ r ∈ Finset.univ.erase w, rescaledKernel d s (unitGaussian d) (z r) ≤
        c ^ (l - 1) * ∏ r ∈ Finset.univ.erase w,
          rescaledKernel d (Real.sqrt 2 * s_hi) (unitGaussian d) (z r) := by
      have hcard : (Finset.univ.erase w : Finset (Fin l)).card = l - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ w), Finset.card_fin]
      calc ∏ r ∈ Finset.univ.erase w, rescaledKernel d s (unitGaussian d) (z r)
          ≤ ∏ r ∈ Finset.univ.erase w,
              (c * rescaledKernel d (Real.sqrt 2 * s_hi) (unitGaussian d) (z r)) := by
            refine finset_prod_le_prod (Finset.univ.erase w) _ _
              (fun r _ ↦ rescaledKernel_nonneg hs.le unitGaussian_nonneg _) fun r _ ↦ ?_
            exact rescaledKernel_unitGaussian_le_of_Icc hs_lo h1 hs_max (z r)
        _ = c ^ (l - 1) * ∏ r ∈ Finset.univ.erase w,
              rescaledKernel d (Real.sqrt 2 * s_hi) (unitGaussian d) (z r) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, hcard]
    have hpow_l : c * c ^ (l - 1) = c ^ l := by
      have hl1 : 1 ≤ l := Nat.succ_le_of_lt w.pos
      calc c * c ^ (l - 1) = c ^ 1 * c ^ (l - 1) := by rw [pow_one]
        _ = c ^ (1 + (l - 1)) := (pow_add c 1 (l - 1)).symm
        _ = c ^ l := by congr 1; omega
    calc |rescaledKernel d s (unitGaussianLaplacian d) (z w)| *
            ∏ r ∈ Finset.univ.erase w, rescaledKernel d s (unitGaussian d) (z r)
        ≤ ((2 * Real.pi * (d : ℝ) + 8 * Real.pi) * c *
            rescaledKernel d (Real.sqrt 2 * s_hi) (unitGaussian d) (z w)) *
            (c ^ (l - 1) * ∏ r ∈ Finset.univ.erase w,
              rescaledKernel d (Real.sqrt 2 * s_hi) (unitGaussian d) (z r)) :=
          mul_le_mul hlap hrest
            (Finset.prod_nonneg fun _ _ ↦ rescaledKernel_nonneg hs.le unitGaussian_nonneg _)
            (mul_nonneg (by positivity) (rescaledKernel_nonneg hrt_hi.le unitGaussian_nonneg _))
      _ = (2 * Real.pi * (d : ℝ) + 8 * Real.pi) * (c * c ^ (l - 1)) *
            (rescaledKernel d (Real.sqrt 2 * s_hi) (unitGaussian d) (z w) *
              ∏ r ∈ Finset.univ.erase w,
                rescaledKernel d (Real.sqrt 2 * s_hi) (unitGaussian d) (z r)) := by ring
      _ = (2 * Real.pi * (d : ℝ) + 8 * Real.pi) * c ^ l *
            prodRescaledGaussian d l (fun _ ↦ 1) (Real.sqrt 2 * s_hi) z := by
          rw [hpow_l, prodRescaledGaussian_apply]
          congr 1
          have hfin := Finset.mul_prod_erase Finset.univ
            (fun r ↦ rescaledKernel d (Real.sqrt 2 * s_hi) (unitGaussian d) (z r))
            (Finset.mem_univ w)
          simpa only [mul_one] using hfin
  calc |∑ w : Fin l, rescaledKernel d (s * 1) (unitGaussianLaplacian d) (z w) *
          ∏ r ∈ Finset.univ.erase w, rescaledKernel d (s * 1) (unitGaussian d) (z r)|
      ≤ ∑ w : Fin l, |rescaledKernel d (s * 1) (unitGaussianLaplacian d) (z w) *
          ∏ r ∈ Finset.univ.erase w, rescaledKernel d (s * 1) (unitGaussian d) (z r)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin l, ((2 * Real.pi * (d : ℝ) + 8 * Real.pi) * c ^ l *
          prodRescaledGaussian d l (fun _ ↦ 1) (Real.sqrt 2 * s_hi) z) :=
        Finset.sum_le_sum fun w _ ↦ hterm w
    _ = (l : ℝ) * ((2 * Real.pi * (d : ℝ) + 8 * Real.pi) * c ^ l) *
          prodRescaledGaussian d l (fun _ ↦ 1) (Real.sqrt 2 * s_hi) z := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring

private lemma exists_bound_laplacianProd_of_Icc {n : ℕ} (k : Fin n → ℕ) {lam a b : ℝ}
    (hlam : 0 < lam) (ha : 0 < a) (hab : a ≤ b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (v : Fin n) {t : ℝ}, t ∈ Set.Icc a b →
      ∀ z : (i : Fin n) → Fin (k i) → EuclideanSpace ℝ (Fin (k i + 1)),
        |(2 * Real.pi * t)⁻¹ *
          (prodRescaledGaussianLaplacian (k v + 1) (k v) (fun _ ↦ 1) (t * lam) (z v) *
            ∏ i ∈ Finset.univ.erase v,
              prodRescaledGaussian (k i + 1) (k i) (fun _ ↦ 1) (t * lam) (z i))| ≤
          C * prodGaussianKernel k (Real.sqrt 2 * b * lam) z := by
  have hb : 0 < b := ha.trans_le hab
  have hrt : 0 < Real.sqrt 2 := Real.sqrt_pos.2 zero_lt_two
  let R : ℕ → ℕ → ℝ := fun d l ↦ ((Real.sqrt 2 * b / a) ^ (d : ℝ)) ^ l
  let C_i : Fin n → ℝ := fun i ↦
    max (R (k i + 1) (k i))
      ((k i : ℝ) * ((2 * Real.pi * ((k i + 1 : ℕ) : ℝ) + 8 * Real.pi) * R (k i + 1) (k i)))
  let C : ℝ := (2 * Real.pi * a)⁻¹ * ∏ i : Fin n, C_i i
  refine ⟨C, by positivity, fun v t ht z ↦ ?_⟩
  have ht_pos : 0 < t := ha.trans_le ht.1
  have hinv_le : (2 * Real.pi * t)⁻¹ ≤ (2 * Real.pi * a)⁻¹ :=
    inv_anti₀ (by positivity) (by gcongr; exact ht.1)
  have hratio : Real.sqrt 2 * (b * lam) / (a * lam) = Real.sqrt 2 * b / a := by
    field_simp [hlam.ne']
  have hsmul : Real.sqrt 2 * (b * lam) = Real.sqrt 2 * b * lam := by ring
  have h1 : |prodRescaledGaussianLaplacian (k v + 1) (k v) (fun _ ↦ 1) (t * lam) (z v)| ≤
      C_i v * prodRescaledGaussian (k v + 1) (k v) (fun _ ↦ 1)
        (Real.sqrt 2 * b * lam) (z v) := by
    have hbd := abs_prodRescaledGaussianLaplacian_le_of_Icc (k v + 1) (k v)
      (mul_pos ha hlam) (mul_le_mul_of_nonneg_right ht.1 hlam.le)
      (mul_le_mul_of_nonneg_right ht.2 hlam.le) (z v)
    rw [hratio, hsmul] at hbd
    refine hbd.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) ?_)
    exact prodRescaledGaussian_nonneg (fun _ ↦ zero_le_one) (by positivity) _
  have hrest : ∏ i ∈ Finset.univ.erase v,
        prodRescaledGaussian (k i + 1) (k i) (fun _ ↦ 1) (t * lam) (z i) ≤
      (∏ i ∈ Finset.univ.erase v, C_i i) *
        ∏ i ∈ Finset.univ.erase v,
          prodRescaledGaussian (k i + 1) (k i) (fun _ ↦ 1) (Real.sqrt 2 * b * lam) (z i) := by
    rw [← Finset.prod_mul_distrib]
    refine finset_prod_le_prod (Finset.univ.erase v) _ _
      (fun i _ ↦ prodRescaledGaussian_nonneg (fun _ ↦ zero_le_one) (mul_pos ht_pos hlam).le _)
      fun i _ ↦ ?_
    have hbd := prodRescaledGaussian_le_of_Icc (k i + 1) (k i)
      (mul_pos ha hlam) (mul_le_mul_of_nonneg_right ht.1 hlam.le)
      (mul_le_mul_of_nonneg_right ht.2 hlam.le) (z i)
    rw [hratio, hsmul] at hbd
    refine hbd.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) ?_)
    exact prodRescaledGaussian_nonneg (fun _ ↦ zero_le_one) (by positivity) _
  have hprod_C : C_i v * ∏ i ∈ Finset.univ.erase v, C_i i = ∏ i : Fin n, C_i i :=
    Finset.mul_prod_erase Finset.univ C_i (Finset.mem_univ v)
  have hprod_G : prodRescaledGaussian (k v + 1) (k v) (fun _ ↦ 1) (Real.sqrt 2 * b * lam) (z v) *
      ∏ i ∈ Finset.univ.erase v,
        prodRescaledGaussian (k i + 1) (k i) (fun _ ↦ 1) (Real.sqrt 2 * b * lam) (z i) =
      prodGaussianKernel k (Real.sqrt 2 * b * lam) z := by
    rw [prodGaussianKernel_apply]
    exact Finset.mul_prod_erase Finset.univ
      (fun i ↦ prodRescaledGaussian (k i + 1) (k i) (fun _ ↦ 1) (Real.sqrt 2 * b * lam) (z i))
      (Finset.mem_univ v)
  rw [abs_mul, abs_of_pos (inv_pos.2 (by positivity)), abs_mul,
    abs_of_nonneg (Finset.prod_nonneg fun i _ ↦
      prodRescaledGaussian_nonneg (fun _ ↦ zero_le_one) (mul_pos ht_pos hlam).le _)]
  have hnn_rhs1 : 0 ≤ C_i v * prodRescaledGaussian (k v + 1) (k v) (fun _ ↦ 1)
      (Real.sqrt 2 * b * lam) (z v) :=
    mul_nonneg ((le_refl (C_i v)).trans' (le_trans (by positivity) (le_max_left _ _)))
      (prodRescaledGaussian_nonneg (fun _ ↦ zero_le_one) (by positivity) _)
  calc (2 * Real.pi * t)⁻¹ *
        (|prodRescaledGaussianLaplacian (k v + 1) (k v) (fun _ ↦ 1) (t * lam) (z v)| *
          ∏ i ∈ Finset.univ.erase v,
            prodRescaledGaussian (k i + 1) (k i) (fun _ ↦ 1) (t * lam) (z i))
      ≤ (2 * Real.pi * a)⁻¹ *
          ((C_i v * prodRescaledGaussian (k v + 1) (k v) (fun _ ↦ 1)
              (Real.sqrt 2 * b * lam) (z v)) *
            ((∏ i ∈ Finset.univ.erase v, C_i i) *
              ∏ i ∈ Finset.univ.erase v,
                prodRescaledGaussian (k i + 1) (k i) (fun _ ↦ 1)
                  (Real.sqrt 2 * b * lam) (z i))) := by
        refine mul_le_mul hinv_le (mul_le_mul h1 hrest (Finset.prod_nonneg fun i _ ↦
          prodRescaledGaussian_nonneg (fun _ ↦ zero_le_one) (mul_pos ht_pos hlam).le _)
          hnn_rhs1) (mul_nonneg (abs_nonneg _) (Finset.prod_nonneg fun i _ ↦
          prodRescaledGaussian_nonneg (fun _ ↦ zero_le_one) (mul_pos ht_pos hlam).le _))
          (by positivity)
    _ = C * prodGaussianKernel k (Real.sqrt 2 * b * lam) z := by
        dsimp only [C]
        rw [← hprod_C, ← hprod_G]
        ring

end KernelBounds

/-! ### Heat-Equation Telescoping Identity -/

section Telescoping

private lemma continuous_prodRescaledGaussian_scale (d l : ℕ)
    (z : Fin l → EuclideanSpace ℝ (Fin d)) :
    ContinuousOn (fun t : ℝ ↦ prodRescaledGaussian d l (fun _ ↦ 1) t z) (Set.Ioi 0) := by
  simp_rw [prodRescaledGaussian_apply]
  refine continuousOn_finsetProd Finset.univ fun r _ ↦ ?_
  intro t (ht : 0 < t)
  simp_rw [rescaledKernel_apply]
  have ht1 : t * 1 ≠ 0 := (mul_pos ht zero_lt_one).ne'
  exact (((continuousAt_id.mul continuousAt_const).rpow_const (Or.inl ht1)).mul
    ((continuous_unitGaussian d).continuousAt.comp
      (((continuousAt_id.mul continuousAt_const).inv₀ ht1).smul
        continuousAt_const))).continuousWithinAt

private lemma continuous_prodRescaledGaussianLaplacian_scale (d l : ℕ)
    (z : Fin l → EuclideanSpace ℝ (Fin d)) :
    ContinuousOn (fun t : ℝ ↦ prodRescaledGaussianLaplacian d l (fun _ ↦ 1) t z) (Set.Ioi 0) := by
  simp_rw [prodRescaledGaussianLaplacian_apply]
  refine continuousOn_finsetSum Finset.univ fun w _ ↦ ?_
  refine ContinuousOn.mul ?_ (continuousOn_finsetProd (Finset.univ.erase w) fun r _ ↦ ?_)
  · intro t (ht : 0 < t)
    simp_rw [rescaledKernel_apply]
    have ht1 : t * 1 ≠ 0 := (mul_pos ht zero_lt_one).ne'
    exact (((continuousAt_id.mul continuousAt_const).rpow_const (Or.inl ht1)).mul
      ((continuous_unitGaussianLaplacian d).continuousAt.comp
        (((continuousAt_id.mul continuousAt_const).inv₀ ht1).smul
          continuousAt_const))).continuousWithinAt
  · intro t (ht : 0 < t)
    simp_rw [rescaledKernel_apply]
    have ht1 : t * 1 ≠ 0 := (mul_pos ht zero_lt_one).ne'
    exact (((continuousAt_id.mul continuousAt_const).rpow_const (Or.inl ht1)).mul
      ((continuous_unitGaussian d).continuousAt.comp
        (((continuousAt_id.mul continuousAt_const).inv₀ ht1).smul
          continuousAt_const))).continuousWithinAt

private lemma integrable_laplacianFactor_simplex {d : ℕ}
    (v : Fin d → EuclideanSpace ℝ (Fin d)) {lam t : ℝ} (ht : 0 < t)
    (z : Fin d → EuclideanSpace ℝ (Fin (d + 1))) :
    Integrable (fun p : Fin d → EuclideanSpace ℝ (Fin (d + 1)) ↦
      prodRescaledGaussianLaplacian (d + 1) d (fun _ ↦ 1) t (z - p))
      (simplexMeasure v lam) := by
  have hrt : 0 < Real.sqrt 2 := Real.sqrt_pos.2 zero_lt_two
  have hbd := abs_prodRescaledGaussianLaplacian_le_of_Icc (d + 1) d ht le_rfl le_rfl
  let M : ℝ := (d : ℝ) * ((2 * Real.pi * ((d + 1 : ℕ) : ℝ) + 8 * Real.pi) *
    ((Real.sqrt 2 * t / t) ^ ((d + 1 : ℕ) : ℝ)) ^ d) *
    (Real.sqrt 2 * t) ^ (-((d * (d + 1) : ℕ) : ℝ))
  have hmeas : Measurable (fun p : Fin d → EuclideanSpace ℝ (Fin (d + 1)) ↦
      prodRescaledGaussianLaplacian (d + 1) d (fun _ ↦ 1) t (z - p)) := by
    have hc : Continuous (prodRescaledGaussianLaplacian (d + 1) d (fun _ ↦ 1) t) := by
      rw [prodRescaledGaussianLaplacian_def]
      refine continuous_finsetSum Finset.univ fun w _ ↦ Continuous.mul ?_
        (continuous_finsetProd (Finset.univ.erase w) fun r _ ↦ ?_)
      · rw [rescaledKernel_def]
        exact (continuous_const.mul
          ((continuous_unitGaussianLaplacian (d + 1)).comp
            (continuous_const_smul _))).comp (continuous_apply w)
      · rw [rescaledKernel_def]
        exact (continuous_const.mul
          ((continuous_unitGaussian (d + 1)).comp
            (continuous_const_smul _))).comp (continuous_apply r)
    exact (hc.comp (continuous_const.sub continuous_id)).measurable
  refine (integrable_const M).mono' hmeas.aestronglyMeasurable
    (Filter.Eventually.of_forall fun p ↦ ?_)
  rw [Real.norm_eq_abs]
  refine (hbd (z - p)).trans ?_
  have hpg : prodRescaledGaussian (d + 1) d (fun _ ↦ 1) (Real.sqrt 2 * t) (z - p) ≤
      (Real.sqrt 2 * t) ^ (-((d * (d + 1) : ℕ) : ℝ)) := by
    simp only [prodRescaledGaussian_apply, rescaledKernel_apply, mul_one]
    calc ∏ r : Fin d, (Real.sqrt 2 * t) ^ (-((d + 1 : ℕ) : ℝ)) *
            unitGaussian (d + 1) ((Real.sqrt 2 * t)⁻¹ • (z r - p r))
        ≤ ∏ _ : Fin d, (Real.sqrt 2 * t) ^ (-((d + 1 : ℕ) : ℝ)) * 1 := by
          refine finset_prod_le_prod Finset.univ _ _
            (fun r _ ↦ mul_nonneg (Real.rpow_nonneg (by positivity) _) (unitGaussian_nonneg _))
            fun r _ ↦ ?_
          exact mul_le_mul_of_nonneg_left (unitGaussian_le_one _)
            (Real.rpow_nonneg (by positivity) _)
      _ = (Real.sqrt 2 * t) ^ (-((d * (d + 1) : ℕ) : ℝ)) := by
          simp only [mul_one, Finset.prod_const, Finset.card_fin]
          rw [← Real.rpow_natCast, ← Real.rpow_mul (mul_pos hrt ht).le]
          congr 1; push_cast; ring
  have hCnn : 0 ≤ (d : ℝ) * ((2 * Real.pi * ((d + 1 : ℕ) : ℝ) + 8 * Real.pi) *
      ((Real.sqrt 2 * t / t) ^ ((d + 1 : ℕ) : ℝ)) ^ d) := by positivity
  dsimp only [M]
  exact mul_le_mul_of_nonneg_left hpg hCnn

private lemma integrable_gaussianFactor_simplex {d : ℕ}
    (v : Fin d → EuclideanSpace ℝ (Fin d)) {lam t : ℝ} (ht : 0 < t)
    (z : Fin d → EuclideanSpace ℝ (Fin (d + 1))) :
    Integrable (fun p : Fin d → EuclideanSpace ℝ (Fin (d + 1)) ↦
      prodRescaledGaussian (d + 1) d (fun _ ↦ 1) t (z - p))
      (simplexMeasure v lam) := by
  have hmeas : Measurable (fun p : Fin d → EuclideanSpace ℝ (Fin (d + 1)) ↦
      prodRescaledGaussian (d + 1) d (fun _ ↦ 1) t (z - p)) := by
    have hc : Continuous (prodRescaledGaussian (d + 1) d (fun _ ↦ 1) t) := by
      rw [prodRescaledGaussian_def]
      refine continuous_finsetProd Finset.univ fun r _ ↦ ?_
      rw [rescaledKernel_def]
      exact (continuous_const.mul
        ((continuous_unitGaussian (d + 1)).comp
          (continuous_const_smul _))).comp (continuous_apply r)
    exact (hc.comp (continuous_const.sub continuous_id)).measurable
  refine (integrable_const (t ^ (-((d * (d + 1) : ℕ) : ℝ)))).mono' hmeas.aestronglyMeasurable
    (Filter.Eventually.of_forall fun p ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (prodRescaledGaussian_nonneg (fun _ ↦ zero_le_one) ht.le _)]
  simp only [prodRescaledGaussian_apply, rescaledKernel_apply, mul_one]
  calc ∏ r : Fin d, t ^ (-((d + 1 : ℕ) : ℝ)) * unitGaussian (d + 1) (t⁻¹ • (z r - p r))
      ≤ ∏ _ : Fin d, t ^ (-((d + 1 : ℕ) : ℝ)) * 1 := by
        refine finset_prod_le_prod Finset.univ _ _
          (fun r _ ↦ mul_nonneg (Real.rpow_nonneg ht.le _) (unitGaussian_nonneg _))
          fun r _ ↦ ?_
        exact mul_le_mul_of_nonneg_left (unitGaussian_le_one _)
          (Real.rpow_nonneg ht.le _)
    _ = t ^ (-((d * (d + 1) : ℕ) : ℝ)) := by
        simp only [mul_one, Finset.prod_const, Finset.card_fin]
        rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]
        congr 1; push_cast; ring

private lemma measurable_prodRescaledGaussian_slice {d l : ℕ} (s : ℝ) :
    Measurable (prodRescaledGaussian d l (fun _ ↦ 1) s) := by
  rw [prodRescaledGaussian_def]
  have hc : Continuous fun z : Fin l → EuclideanSpace ℝ (Fin d) ↦
      ∏ r : Fin l, rescaledKernel d (s * 1) (unitGaussian d) (z r) := by
    refine continuous_finsetProd Finset.univ fun r _ ↦ ?_
    rw [rescaledKernel_def]
    exact (continuous_const.mul ((continuous_unitGaussian d).comp
      (continuous_const_smul _))).comp (continuous_apply r)
  exact hc.measurable

private lemma measurable_prodRescaledGaussianLaplacian_slice {d l : ℕ} (s : ℝ) :
    Measurable (prodRescaledGaussianLaplacian d l (fun _ ↦ 1) s) := by
  rw [prodRescaledGaussianLaplacian_def]
  have hc : Continuous fun z : Fin l → EuclideanSpace ℝ (Fin d) ↦
      ∑ w : Fin l, rescaledKernel d (s * 1) (unitGaussianLaplacian d) (z w) *
        ∏ r ∈ Finset.univ.erase w, rescaledKernel d (s * 1) (unitGaussian d) (z r) := by
    refine continuous_finsetSum Finset.univ fun w _ ↦ Continuous.mul ?_
      (continuous_finsetProd (Finset.univ.erase w) fun r _ ↦ ?_)
    · rw [rescaledKernel_def]
      exact (continuous_const.mul ((continuous_unitGaussianLaplacian d).comp
        (continuous_const_smul _))).comp (continuous_apply w)
    · rw [rescaledKernel_def]
      exact (continuous_const.mul ((continuous_unitGaussian d).comp
        (continuous_const_smul _))).comp (continuous_apply r)
  exact hc.measurable

/-- Product-measure Fubini representation of `(2 * π)⁻¹ * errorIntegralForm V v lam a b A`. -/
theorem inv_two_pi_mul_errorIntegralForm_eq_prod {n : ℕ} {k : Fin n → ℕ}
    (V : (i : Fin n) → Fin (k i) → EuclideanSpace ℝ (Fin (k i))) (v : Fin n) {lam a b : ℝ}
    (hlam : 0 < lam) (ha : 0 < a) (hab : a ≤ b) {A : Set (TargetSpace k)}
    (hA : A ⊆ unitCubeProd k) (hAm : MeasurableSet A) :
    (2 * Real.pi)⁻¹ * errorIntegralForm V v lam a b A =
      ∫ t in a..b,
        ∫ q : (TargetSpace k × ((i : Fin n) → Fin (k i) → EuclideanSpace ℝ (Fin (k i + 1)))) ×
            ((i : Fin n) → Fin (k i) → EuclideanSpace ℝ (Fin (k i + 1))),
          hypergraphProdInd A (configOfOriginDiff q.1.1 q.1.2) *
            ((2 * Real.pi * t)⁻¹ *
              prodRescaledGaussianLaplacian (k v + 1) (k v) (fun _ ↦ 1) (t * lam)
                (q.1.2 v - q.2 v) *
              ∏ i ∈ Finset.univ.erase v,
                prodRescaledGaussian (k i + 1) (k i) (fun _ ↦ 1) (t * lam)
                  (q.1.2 i - q.2 i))
          ∂(volume.prod (simplexMeasureProd V lam)) := by
  let Y := (i : Fin n) → Fin (k i) → EuclideanSpace ℝ (Fin (k i + 1))
  rw [errorIntegralForm_def, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr_ae ?_
  rw [Set.uIoc_of_le hab]
  refine Filter.Eventually.of_forall fun t ht ↦ ?_
  have ht_pos : 0 < t := ha.trans ht.1
  have htlam : 0 < t * lam := mul_pos ht_pos hlam
  let K : Y → ℝ := fun z ↦
    (2 * Real.pi * t)⁻¹ *
      prodRescaledGaussianLaplacian (k v + 1) (k v) (fun _ ↦ 1) (t * lam) (z v) *
      ∏ i ∈ Finset.univ.erase v,
        prodRescaledGaussian (k i + 1) (k i) (fun _ ↦ 1) (t * lam) (z i)
  have hKm : Measurable K := by
    dsimp only [K]
    exact (measurable_const.mul ((measurable_prodRescaledGaussianLaplacian_slice (t * lam)).comp
      (measurable_pi_apply v))).mul
      (Finset.measurable_prod (Finset.univ.erase v) fun i _ ↦
        (measurable_prodRescaledGaussian_slice (t * lam)).comp (measurable_pi_apply i))
  obtain ⟨C_t, hC_t, hKbd⟩ := exists_bound_laplacianProd_of_Icc k hlam ht_pos le_rfl
  have hint_joint : Integrable (fun q : (TargetSpace k × Y) × Y ↦
      hypergraphProdInd A (configOfOriginDiff q.1.1 q.1.2) * K (q.1.2 - q.2))
      (volume.prod (simplexMeasureProd V lam)) := by
    have hdom := (integrable_hypergraphProdInd_mul_of_bound (v := V) (lam := lam) hA hAm
      (measurable_prodGaussianKernel k (Real.sqrt 2 * t * lam))
      (prodGaussianKernel_nonneg k (by positivity))
      (integrable_prodGaussianKernel k (Real.sqrt 2 * t * lam))).const_mul C_t
    refine hdom.mono' ?_ (Filter.Eventually.of_forall fun ⟨⟨x₀, y⟩, p⟩ ↦ ?_)
    · exact (((measurable_hypergraphProdInd hAm).comp
        ((measurable_configOfOriginDiff k k).comp measurable_fst)).mul
        (hKm.comp ((measurable_snd.comp measurable_fst).sub measurable_snd))).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hypergraphProdInd_nonneg A _)]
      have hbd := hKbd v (Set.left_mem_Icc.2 (le_rfl : t ≤ t)) (y - p)
      dsimp only [K]
      rw [mul_assoc (2 * Real.pi * t)⁻¹]
      calc hypergraphProdInd A (configOfOriginDiff x₀ y) *
            |(2 * Real.pi * t)⁻¹ *
              (prodRescaledGaussianLaplacian (k v + 1) (k v) (fun _ ↦ 1) (t * lam) ((y - p) v) *
                ∏ i ∈ Finset.univ.erase v,
                  prodRescaledGaussian (k i + 1) (k i) (fun _ ↦ 1) (t * lam) ((y - p) i))|
          ≤ hypergraphProdInd A (configOfOriginDiff x₀ y) *
              (C_t * prodGaussianKernel k (Real.sqrt 2 * t * lam) (y - p)) :=
            mul_le_mul_of_nonneg_left hbd (hypergraphProdInd_nonneg A _)
        _ = C_t * (hypergraphProdInd A (configOfOriginDiff x₀ y) *
              prodGaussianKernel k (Real.sqrt 2 * t * lam) (y - p)) := by ring
  change (2 * Real.pi)⁻¹ *
      (t⁻¹ * ∫ x : ConfigSpace k k, hypergraphProdInd A x *
        (simplexMeasureConvLaplacian (V v) lam (t * lam) (diffConfig x v) *
          ∏ i ∈ Finset.univ.erase v,
            simplexMeasureConvGaussian (V i) lam (t * lam) (diffConfig x i))) =
    ∫ q : (TargetSpace k × Y) × Y,
      hypergraphProdInd A (configOfOriginDiff q.1.1 q.1.2) * K (q.1.2 - q.2)
      ∂(volume.prod (simplexMeasureProd V lam))
  rw [integral_prod _ hint_joint, integral_configSpace_eq_integral_originDiff,
    ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ⟨x₀, y⟩ ↦ ?_)
  dsimp only [K]
  simp only [diffConfig_configOfOriginDiff]
  have hfactor :
      simplexMeasureConvLaplacian (V v) lam (t * lam) (y v) *
          ∏ i ∈ Finset.univ.erase v, simplexMeasureConvGaussian (V i) lam (t * lam) (y i) =
        ∫ p : Y,
          (prodRescaledGaussianLaplacian (k v + 1) (k v) (fun _ ↦ 1) (t * lam) (y v - p v) *
            ∏ i ∈ Finset.univ.erase v,
              prodRescaledGaussian (k i + 1) (k i) (fun _ ↦ 1) (t * lam) (y i - p i))
          ∂simplexMeasureProd V lam := by
    let fac : (i : Fin n) → (Fin (k i) → EuclideanSpace ℝ (Fin (k i + 1))) → ℝ := fun i p_i ↦
      if i = v then
        prodRescaledGaussianLaplacian (k i + 1) (k i) (fun _ ↦ 1) (t * lam) (y i - p_i)
      else prodRescaledGaussian (k i + 1) (k i) (fun _ ↦ 1) (t * lam) (y i - p_i)
    have hprod_eq : ∀ p : Y,
        prodRescaledGaussianLaplacian (k v + 1) (k v) (fun _ ↦ 1) (t * lam) (y v - p v) *
          ∏ i ∈ Finset.univ.erase v,
            prodRescaledGaussian (k i + 1) (k i) (fun _ ↦ 1) (t * lam) (y i - p i) =
        ∏ i : Fin n, fac i (p i) := by
      intro p
      rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ fac i (p i)) (Finset.mem_univ v)]
      simp only [fac, ↓reduceIte]
      congr 1
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      simp [Finset.ne_of_mem_erase hi]
    have hpi := integral_fintype_prod_eq_prod
      (μ := fun i ↦ simplexMeasure (V i) lam) fac
    have hpi_lhs : ∏ i : Fin n, ∫ p_i, fac i p_i ∂simplexMeasure (V i) lam =
        simplexMeasureConvLaplacian (V v) lam (t * lam) (y v) *
          ∏ i ∈ Finset.univ.erase v, simplexMeasureConvGaussian (V i) lam (t * lam) (y i) := by
      rw [← Finset.mul_prod_erase Finset.univ
        (fun i ↦ ∫ p_i, fac i p_i ∂simplexMeasure (V i) lam) (Finset.mem_univ v)]
      simp only [fac, ↓reduceIte, simplexMeasureConvLaplacian_def]
      congr 1
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      simp [Finset.ne_of_mem_erase hi, simplexMeasureConvGaussian_def]
    rw [← hpi_lhs, ← hpi, simplexMeasureProd_def]
    simp_rw [hprod_eq]
    rfl
  rw [← mul_assoc (2 * Real.pi)⁻¹ t⁻¹, ← mul_inv]
  rw [show (2 * Real.pi * t)⁻¹ * (hypergraphProdInd A (configOfOriginDiff x₀ y) *
        (simplexMeasureConvLaplacian (V v) lam (t * lam) (y v) *
          ∏ i ∈ Finset.univ.erase v, simplexMeasureConvGaussian (V i) lam (t * lam) (y i))) =
      hypergraphProdInd A (configOfOriginDiff x₀ y) *
        ((2 * Real.pi * t)⁻¹ * (simplexMeasureConvLaplacian (V v) lam (t * lam) (y v) *
          ∏ i ∈ Finset.univ.erase v, simplexMeasureConvGaussian (V i) lam (t * lam) (y i)))
    by ring]
  rw [hfactor, ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
  dsimp only
  ring_nf
  rfl

/-- **Heat-equation telescoping identity for smoothed counting forms.**
For `0 < lam`, `0 < a ≤ b`, and measurable `A ⊆ unitCubeProd k`,
`countingFormSmooth V b lam A - countingFormSmooth V a lam A =
  (2 * π)⁻¹ * ∑ v, errorIntegralForm V v lam a b A`. -/
theorem countingFormSmooth_sub_eq_sum_errorIntegralForm {n : ℕ} {k : Fin n → ℕ}
    (V : (i : Fin n) → Fin (k i) → EuclideanSpace ℝ (Fin (k i))) {lam a b : ℝ}
    (hlam : 0 < lam) (ha : 0 < a) (hab : a ≤ b) {A : Set (TargetSpace k)}
    (hA : A ⊆ unitCubeProd k) (hAm : MeasurableSet A) :
    countingFormSmooth V b lam A - countingFormSmooth V a lam A =
      (2 * Real.pi)⁻¹ * ∑ v : Fin n, errorIntegralForm V v lam a b A := by
  let Y := (i : Fin n) → Fin (k i) → EuclideanSpace ℝ (Fin (k i + 1))
  let Q := (TargetSpace k × Y) × Y
  have : IsProbabilityMeasure (simplexMeasureProd V lam) :=
    isProbabilityMeasure_simplexMeasureProd V lam
  have : SFinite (simplexMeasureProd V lam) := inferInstance
  have hb : 0 < b := ha.trans_le hab
  have hdiff_pt : ∀ (q : Q) (t : ℝ), t ∈ Set.uIcc a b →
      HasDerivAt
        (fun τ ↦ hypergraphProdInd A (configOfOriginDiff q.1.1 q.1.2) *
          prodGaussianKernel k (τ * lam) (q.1.2 - q.2))
        (∑ v : Fin n, hypergraphProdInd A (configOfOriginDiff q.1.1 q.1.2) *
          ((2 * Real.pi * t)⁻¹ *
            prodRescaledGaussianLaplacian (k v + 1) (k v) (fun _ ↦ 1) (t * lam)
              (q.1.2 v - q.2 v) *
            ∏ i ∈ Finset.univ.erase v,
              prodRescaledGaussian (k i + 1) (k i) (fun _ ↦ 1) (t * lam)
                (q.1.2 i - q.2 i))) t := by
    intro q t ht
    rw [Set.uIcc_of_le hab] at ht
    have ht_pos : 0 < t := ha.trans_le ht.1
    simp_rw [prodGaussianKernel_apply]
    have hfactor : ∀ i : Fin n,
        HasDerivAt
          (fun τ ↦ prodRescaledGaussian (k i + 1) (k i) (fun _ ↦ 1) (τ * lam) (q.1.2 i - q.2 i))
          ((2 * Real.pi * t)⁻¹ *
            prodRescaledGaussianLaplacian (k i + 1) (k i) (fun _ ↦ 1) (t * lam)
              (q.1.2 i - q.2 i)) t := by
      intro i
      have h1 := hasDerivAt_prodRescaledGaussian (d := k i + 1) (l := k i)
        (α := fun _ ↦ lam) (fun _ ↦ hlam) ht_pos (q.1.2 i - q.2 i)
      have heq1 : (fun τ ↦ prodRescaledGaussian (k i + 1) (k i) (fun _ ↦ lam) τ
            (q.1.2 i - q.2 i)) =
          fun τ ↦ prodRescaledGaussian (k i + 1) (k i) (fun _ ↦ 1) (τ * lam)
            (q.1.2 i - q.2 i) := by
        ext τ; simp [prodRescaledGaussian_apply, mul_one]
      have heq2 : prodRescaledGaussianLaplacian (k i + 1) (k i) (fun _ ↦ lam) t
            (q.1.2 i - q.2 i) =
          prodRescaledGaussianLaplacian (k i + 1) (k i) (fun _ ↦ 1) (t * lam)
            (q.1.2 i - q.2 i) := by
        simp [prodRescaledGaussianLaplacian_apply, mul_one]
      rw [heq1, heq2] at h1
      exact h1
    have hprod := (HasDerivAt.fun_finsetProd (u := Finset.univ)
      (fun i _ ↦ hfactor i)).const_mul (hypergraphProdInd A (configOfOriginDiff q.1.1 q.1.2))
    refine hprod.congr_deriv ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    simp only [smul_eq_mul]
    ring
  let F_v : Fin n → ℝ → Q → ℝ := fun v t q ↦
    hypergraphProdInd A (configOfOriginDiff q.1.1 q.1.2) *
      ((2 * Real.pi * t)⁻¹ *
        prodRescaledGaussianLaplacian (k v + 1) (k v) (fun _ ↦ 1) (t * lam)
          (q.1.2 v - q.2 v) *
        ∏ i ∈ Finset.univ.erase v,
          prodRescaledGaussian (k i + 1) (k i) (fun _ ↦ 1) (t * lam) (q.1.2 i - q.2 i))
  have hF_v_int_t : ∀ (v : Fin n) (q : Q), IntervalIntegrable (fun t ↦ F_v v t q) volume a b := by
    intro v q
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hab]
    have hIcc : Set.Icc a b ⊆ Set.Ioi (0 : ℝ) := fun t ht ↦ ha.trans_le ht.1
    have hinv : ContinuousOn (fun t : ℝ ↦ (2 * Real.pi * t)⁻¹) (Set.Icc a b) := by
      refine ContinuousOn.inv₀ (continuous_const.mul continuous_id).continuousOn fun t ht ↦ ?_
      have ht_pos : 0 < t := hIcc ht
      positivity
    have hlap : ContinuousOn (fun t : ℝ ↦
        prodRescaledGaussianLaplacian (k v + 1) (k v) (fun _ ↦ 1) (t * lam)
          (q.1.2 v - q.2 v)) (Set.Icc a b) :=
      (continuous_prodRescaledGaussianLaplacian_scale (k v + 1) (k v) (q.1.2 v - q.2 v)).comp
        (continuous_id.mul continuous_const).continuousOn
        fun t ht ↦ mul_pos (hIcc ht) hlam
    have hprod : ContinuousOn (fun t : ℝ ↦
        ∏ i ∈ Finset.univ.erase v,
          prodRescaledGaussian (k i + 1) (k i) (fun _ ↦ 1) (t * lam) (q.1.2 i - q.2 i))
        (Set.Icc a b) :=
      continuousOn_finsetProd (Finset.univ.erase v) fun i _ ↦
        (continuous_prodRescaledGaussian_scale (k i + 1) (k i) (q.1.2 i - q.2 i)).comp
          (continuous_id.mul continuous_const).continuousOn
          fun t ht ↦ mul_pos (hIcc ht) hlam
    exact continuousOn_const.mul ((hinv.mul hlap).mul hprod)
  have hF_v_joint : ∀ v : Fin n,
      Integrable (Function.uncurry (F_v v))
        ((volume.restrict (Set.uIoc a b)).prod (volume.prod (simplexMeasureProd V lam))) := by
    intro v
    obtain ⟨C, hC, hbd⟩ := exists_bound_laplacianProd_of_Icc k hlam ha hab
    have hdom_q : Integrable (fun q : Q ↦
        C * (hypergraphProdInd A (configOfOriginDiff q.1.1 q.1.2) *
          prodGaussianKernel k (Real.sqrt 2 * b * lam) (q.1.2 - q.2)))
        (volume.prod (simplexMeasureProd V lam)) :=
      (integrable_hypergraphProdInd_mul_of_bound (v := V) (lam := lam) hA hAm
        (measurable_prodGaussianKernel k (Real.sqrt 2 * b * lam))
        (prodGaussianKernel_nonneg k (by positivity))
        (integrable_prodGaussianKernel k (Real.sqrt 2 * b * lam))).const_mul C
    have hmeas_t : IsFiniteMeasure (volume.restrict (Set.uIoc a b)) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_uIoc]; exact ENNReal.ofReal_lt_top⟩
    have hdom : Integrable (fun r : ℝ × Q ↦
        C * (hypergraphProdInd A (configOfOriginDiff r.2.1.1 r.2.1.2) *
          prodGaussianKernel k (Real.sqrt 2 * b * lam) (r.2.1.2 - r.2.2)))
        ((volume.restrict (Set.uIoc a b)).prod (volume.prod (simplexMeasureProd V lam))) :=
      (integrable_const (1 : ℝ)).mul_prod hdom_q |>.congr
        (Filter.Eventually.of_forall fun r ↦ one_mul _)
    have hm_rk_g : ∀ d : ℕ, Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
        rescaledKernel d (p.1 * lam * 1) (unitGaussian d) p.2) :=
      fun d ↦ by
        simp_rw [rescaledKernel_apply]
        exact ((measurable_fst.mul measurable_const).mul measurable_const).pow_const _ |>.mul
          ((continuous_unitGaussian d).measurable.comp
            (((measurable_fst.mul measurable_const).mul measurable_const).inv.smul measurable_snd))
    have hm_rk_l : ∀ d : ℕ, Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
        rescaledKernel d (p.1 * lam * 1) (unitGaussianLaplacian d) p.2) :=
      fun d ↦ by
        simp_rw [rescaledKernel_apply]
        exact ((measurable_fst.mul measurable_const).mul measurable_const).pow_const _ |>.mul
          ((continuous_unitGaussianLaplacian d).measurable.comp
            (((measurable_fst.mul measurable_const).mul measurable_const).inv.smul measurable_snd))
    have hm_diff : ∀ (i : Fin n) (s : Fin (k i)), Measurable
        (fun r : ℝ × Q ↦ r.2.1.2 i s - r.2.2 i s) := fun i s ↦
      Measurable.sub
        ((measurable_pi_apply s).comp ((measurable_pi_apply i).comp
          (measurable_snd.comp (measurable_fst.comp measurable_snd))))
        ((measurable_pi_apply s).comp ((measurable_pi_apply i).comp
          (measurable_snd.comp measurable_snd)))
    have hm_fac : ∀ i : Fin n, Measurable (fun r : ℝ × Q ↦
        prodRescaledGaussian (k i + 1) (k i) (fun _ ↦ 1) (r.1 * lam)
          (r.2.1.2 i - r.2.2 i)) := fun i ↦ by
      simp_rw [prodRescaledGaussian_apply]
      exact Finset.measurable_prod Finset.univ fun s _ ↦
        (hm_rk_g (k i + 1)).comp (measurable_fst.prodMk (hm_diff i s))
    have hm_lap : Measurable (fun r : ℝ × Q ↦
        prodRescaledGaussianLaplacian (k v + 1) (k v) (fun _ ↦ 1) (r.1 * lam)
          (r.2.1.2 v - r.2.2 v)) := by
      simp_rw [prodRescaledGaussianLaplacian_apply]
      refine Finset.measurable_sum Finset.univ fun w _ ↦ ?_
      exact ((hm_rk_l (k v + 1)).comp (measurable_fst.prodMk (hm_diff v w))).mul
        (Finset.measurable_prod (Finset.univ.erase w) fun s _ ↦
          (hm_rk_g (k v + 1)).comp (measurable_fst.prodMk (hm_diff v s)))
    have hm_all : Measurable (Function.uncurry (F_v v)) := by
      have hm1 : Measurable fun r : ℝ × Q ↦
          hypergraphProdInd A (configOfOriginDiff r.2.1.1 r.2.1.2) :=
        (measurable_hypergraphProdInd hAm).comp
          ((measurable_configOfOriginDiff k k).comp (measurable_fst.comp measurable_snd))
      have hm_inv : Measurable fun r : ℝ × Q ↦ (2 * Real.pi * r.1)⁻¹ :=
        (measurable_const.mul measurable_fst).inv
      have hm_prod : Measurable fun r : ℝ × Q ↦
          ∏ i ∈ Finset.univ.erase v,
            prodRescaledGaussian (k i + 1) (k i) (fun _ ↦ 1) (r.1 * lam)
              (r.2.1.2 i - r.2.2 i) :=
        Finset.measurable_prod (Finset.univ.erase v) fun i _ ↦ hm_fac i
      exact hm1.mul ((hm_inv.mul hm_lap).mul hm_prod)
    refine hdom.mono' hm_all.aestronglyMeasurable ?_
    have hae_t : ∀ᵐ r ∂(volume.restrict (Set.uIoc a b)).prod
        ((volume : Measure (TargetSpace k × Y)).prod (simplexMeasureProd V lam)),
        r.1 ∈ Set.Icc a b := by
      have hu : ∀ᵐ t ∂volume.restrict (Set.uIoc a b), t ∈ Set.Icc a b := by
        rw [ae_iff, Measure.restrict_apply' (measurableSet_uIoc : MeasurableSet (Set.uIoc a b)),
          Set.uIoc_of_le hab]
        have hemp : {t | ¬t ∈ Set.Icc a b} ∩ Set.Ioc a b = ∅ := by
          ext t
          simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_Ioc,
            Set.mem_empty_iff_false, iff_false, not_and]
          intro h1 h2 h3
          exact h1 h2.le h3
        rw [hemp, measure_empty]
      exact Measure.quasiMeasurePreserving_fst.ae hu
    filter_upwards [hae_t] with ⟨t, ⟨⟨x₀, y⟩, p⟩⟩ ht
    dsimp only [Function.uncurry]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hypergraphProdInd_nonneg A _)]
    have hbd_t := hbd v ht (y - p)
    dsimp only at hbd_t
    calc hypergraphProdInd A (configOfOriginDiff x₀ y) *
          |(2 * Real.pi * t)⁻¹ *
            prodRescaledGaussianLaplacian (k v + 1) (k v) (fun _ ↦ 1) (t * lam) (y v - p v) *
            ∏ i ∈ Finset.univ.erase v,
              prodRescaledGaussian (k i + 1) (k i) (fun _ ↦ 1) (t * lam) (y i - p i)|
        = hypergraphProdInd A (configOfOriginDiff x₀ y) *
            |(2 * Real.pi * t)⁻¹ *
              (prodRescaledGaussianLaplacian (k v + 1) (k v) (fun _ ↦ 1) (t * lam) (y v - p v) *
                ∏ i ∈ Finset.univ.erase v,
                  prodRescaledGaussian (k i + 1) (k i) (fun _ ↦ 1) (t * lam) (y i - p i))| := by
          ring_nf
      _ ≤ hypergraphProdInd A (configOfOriginDiff x₀ y) *
            (C * prodGaussianKernel k (Real.sqrt 2 * b * lam) (y - p)) :=
          mul_le_mul_of_nonneg_left hbd_t (hypergraphProdInd_nonneg A _)
      _ = C * (hypergraphProdInd A (configOfOriginDiff x₀ y) *
            prodGaussianKernel k (Real.sqrt 2 * b * lam) (y - p)) := by ring
  have hint_diff : ∀ q : Q,
      (∫ t in a..b, ∑ v : Fin n, F_v v t q) =
        hypergraphProdInd A (configOfOriginDiff q.1.1 q.1.2) *
            prodGaussianKernel k (b * lam) (q.1.2 - q.2) -
          hypergraphProdInd A (configOfOriginDiff q.1.1 q.1.2) *
            prodGaussianKernel k (a * lam) (q.1.2 - q.2) := by
    intro q
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (hdiff_pt q) ?_
    convert IntervalIntegrable.sum Finset.univ fun v _ ↦ hF_v_int_t v q using 1
    ext t
    simp only [F_v, Finset.sum_apply]
  have hint_a : Integrable (fun q : Q ↦
      hypergraphProdInd A (configOfOriginDiff q.1.1 q.1.2) *
        prodGaussianKernel k (a * lam) (q.1.2 - q.2))
      (volume.prod (simplexMeasureProd V lam)) :=
    integrable_hypergraphProdInd_mul_of_bound hA hAm
      (measurable_prodGaussianKernel k (a * lam))
      (prodGaussianKernel_nonneg k (mul_pos ha hlam).le)
      (integrable_prodGaussianKernel k (a * lam))
  have hint_b : Integrable (fun q : Q ↦
      hypergraphProdInd A (configOfOriginDiff q.1.1 q.1.2) *
        prodGaussianKernel k (b * lam) (q.1.2 - q.2))
      (volume.prod (simplexMeasureProd V lam)) :=
    integrable_hypergraphProdInd_mul_of_bound hA hAm
      (measurable_prodGaussianKernel k (b * lam))
      (prodGaussianKernel_nonneg k (mul_pos hb hlam).le)
      (integrable_prodGaussianKernel k (b * lam))
  have hsum_int : ∀ q : Q,
      (∫ t in a..b, ∑ v : Fin n, F_v v t q) = ∑ v : Fin n, (∫ t in a..b, F_v v t q) :=
    fun q ↦ intervalIntegral.integral_finsetSum fun v _ ↦ hF_v_int_t v q
  have hswap : ∀ v : Fin n,
      (∫ q : Q, (∫ t in a..b, F_v v t q) ∂(volume.prod (simplexMeasureProd V lam))) =
        ∫ t in a..b, ∫ q : Q, F_v v t q ∂(volume.prod (simplexMeasureProd V lam)) :=
    fun v ↦ (intervalIntegral_integral_swap (hF_v_joint v)).symm
  have hint_q_intt : ∀ v : Fin n,
      Integrable (fun q : Q ↦ (∫ t in a..b, F_v v t q))
        (volume.prod (simplexMeasureProd V lam)) := fun v ↦ by
    have hnorm := (hF_v_joint v).norm.integral_prod_right
    have hle : ∀ q : Q,
        ‖(∫ t in a..b, F_v v t q)‖ ≤ ∫ t in Set.uIoc a b, ‖Function.uncurry (F_v v) (t, q)‖ := by
      intro q
      dsimp only [Function.uncurry]
      rw [intervalIntegral.integral_of_le hab, Set.uIoc_of_le hab]
      exact norm_integral_le_integral_norm _
    have hm : AEStronglyMeasurable (fun q : Q ↦ (∫ t in a..b, F_v v t q))
        (volume.prod (simplexMeasureProd V lam)) := by
      simp_rw [intervalIntegral.intervalIntegral_eq_integral_uIoc, smul_eq_mul]
      have haesm : AEStronglyMeasurable (Function.uncurry (F_v v))
          ((volume.restrict (Set.uIoc a b)).prod (volume.prod (simplexMeasureProd V lam))) :=
        (hF_v_joint v).aestronglyMeasurable
      exact haesm.prod_swap.integral_prod_right'.const_mul _
    exact hnorm.mono' hm (Filter.Eventually.of_forall hle)
  rw [countingFormSmooth_eq_fubini hb hlam hA hAm, countingFormSmooth_eq_fubini ha hlam hA hAm,
    ← integral_sub hint_b hint_a]
  calc ∫ q : Q, (hypergraphProdInd A (configOfOriginDiff q.1.1 q.1.2) *
          prodGaussianKernel k (b * lam) (q.1.2 - q.2) -
        hypergraphProdInd A (configOfOriginDiff q.1.1 q.1.2) *
          prodGaussianKernel k (a * lam) (q.1.2 - q.2))
        ∂(volume.prod (simplexMeasureProd V lam))
      = ∫ q : Q, (∑ v : Fin n, (∫ t in a..b, F_v v t q))
          ∂(volume.prod (simplexMeasureProd V lam)) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun q ↦ ?_)
        dsimp only
        rw [← hsum_int q, hint_diff q]
    _ = ∑ v : Fin n, ∫ q : Q, (∫ t in a..b, F_v v t q)
          ∂(volume.prod (simplexMeasureProd V lam)) :=
        integral_finsetSum Finset.univ fun v _ ↦ hint_q_intt v
    _ = ∑ v : Fin n, ∫ t in a..b, ∫ q : Q, F_v v t q
          ∂(volume.prod (simplexMeasureProd V lam)) := by
        refine Finset.sum_congr rfl fun v _ ↦ hswap v
    _ = ∑ v : Fin n, (2 * Real.pi)⁻¹ * errorIntegralForm V v lam a b A := by
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        exact (inv_two_pi_mul_errorIntegralForm_eq_prod V v hlam ha hab hA hAm).symm
    _ = (2 * Real.pi)⁻¹ * ∑ v : Fin n, errorIntegralForm V v lam a b A := by
        rw [Finset.mul_sum]

end Telescoping

end Papers.arxiv_2206_10004

end
end
