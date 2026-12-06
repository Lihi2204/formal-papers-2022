module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lawrence C. Washington, "Sums of Powers of
   Primes II", arXiv:2209.12845, https://arxiv.org/abs/2209.12845, DOI:
   https://doi.org/10.1007/s11139-024-00917-3. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Papers.arxiv_2209_12845.Defs

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.NumberTheory.LSeries.RiemannZetaLogDeriv
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Perron.Formula
import TauCeti.NumberTheory.SumPrimePow

/-!
# Riesz Sum Identity and Perron Formula for $\int_2^x \psi_k(t)\,dt$ (`arXiv:2209.12845`)

This module formalizes the Riesz sum identity (`Lemma \ref{Lemma4}`, first equality) and the
Perron vertical-line integral representation for $\int_2^x \psi_k(t)\,dt$ (`Lemma \ref{Lemma2}`)
from Lawrence C. Washington, *"Sums of Powers of Primes II"* (`arXiv:2209.12845`), using only
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2209_12845.integral_psiPow_eq_sum`: Riesz sum identity
  $\int_2^x \psi_k(t)\,dt = \sum_{1 \le n \le x} (x - n)\Lambda(n)n^k$ (`Lemma \ref{Lemma4}`).
- `Papers.arxiv_2209_12845.lemma2_perron_integral_psiPow_of_pos`: Perron vertical-line
  representation of $\int_2^x \psi_k(t)\,dt$ for all $k \in \mathbb{R}$ whenever $c > 0$,
  $c > k + 1$, and $x > 0$.
- `Papers.arxiv_2209_12845.lemma2_perron_integral_psiPow`: specialization to the standing
  section assumption $k > -1$ (`main.tex:127`), where $c > k + 1$ automatically implies $c > 0$.
- `Papers.arxiv_2209_12845.perron_integral_psiPow_of_neg_one_lt_neg`: exact evaluation of the
  Perron integral when $-1 < c < 0$ and $c > k + 1$, picking up the $s = 0$ residue term
  $x\,\frac{\zeta'(-k)}{\zeta(-k)}$.
- `Papers.arxiv_2209_12845.not_lemma2_perron_integral_psiPow_of_neg_one_lt_neg`: proof that
  the unshifted `Lemma \ref{Lemma2}` identity fails for every $x > 0$ whenever $-1 < c < 0$ and
  $k + 1 < c$.

## Source correspondence

- `main.tex` (lines 127, 179–185, `Lemma \ref{Lemma2}`):
  `lemma2_perron_integral_psiPow_of_pos`, `lemma2_perron_integral_psiPow`,
  `perron_integral_psiPow_of_neg_one_lt_neg`,
  `not_lemma2_perron_integral_psiPow_of_neg_one_lt_neg`.
- `main.tex` (lines 200–213, `Lemma \ref{Lemma4}`):
  `integral_psiPow_eq_sum`.

## Formalization notes

Although `Lemma \ref{Lemma2}` (`main.tex:179–183`) is stated for arbitrary $k \in \mathbb{R}$ and
$c > k + 1$, the vertical line $\mathrm{Re}(s) = c$ must also lie to the right of the pole at
$s = 0$ (i.e., $c > 0$, which is automatic under the section-wide convention $k > -1$ of
`main.tex:127`). When $-1 < c < 0$ and $k + 1 < c$ (so $k < -1$), shifting past $s = 0$ adds the
nonzero residue $x\,\zeta'(-k)/\zeta(-k)$ to the integral.
-/

open Asymptotics Complex Filter MeasureTheory Set Topology
open scoped BigOperators ArithmeticFunction ENNReal

namespace Papers.arxiv_2209_12845

@[expose] public section

/-! ### 1. Riesz Sum Identity (`Lemma \ref{Lemma4}` First Equality) -/

private lemma indicator_ge_nat_props {n : ℕ} (hn : 2 ≤ n) {x : ℝ} (hx : (n : ℝ) ≤ x) (c : ℝ) :
    IntervalIntegrable (fun t : ℝ ↦ if (n : ℝ) ≤ t then c else 0) volume 2 x ∧
      (∫ t in (2 : ℝ)..x, if (n : ℝ) ≤ t then c else 0) = (x - (n : ℝ)) * c := by
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hne : ∀ᵐ t ∂volume, t ≠ (n : ℝ) := by simp [ae_iff, measure_singleton]
  have h1 : ∀ᵐ t ∂volume, t ∈ Set.uIoc (2 : ℝ) n → (if (n : ℝ) ≤ t then c else 0) = 0 := by
    rw [Set.uIoc_of_le hn2]; filter_upwards [hne] with t ht hm
    simp [not_le.mpr (lt_of_le_of_ne hm.2 ht)]
  have h2 : ∀ᵐ t ∂volume, t ∈ Set.uIoc (n : ℝ) x → (if (n : ℝ) ≤ t then c else 0) = c := by
    rw [Set.uIoc_of_le hx]; exact Eventually.of_forall fun t hm ↦ by simp [hm.1.le]
  have hi1 : IntervalIntegrable (fun t : ℝ ↦ if (n : ℝ) ≤ t then c else 0) volume 2 n :=
    (intervalIntegrable_const (c := (0 : ℝ))).congr_ae
      (by rw [EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
          exact h1.mono fun _ ht h ↦ (ht h).symm)
  have hi2 : IntervalIntegrable (fun t : ℝ ↦ if (n : ℝ) ≤ t then c else 0) volume n x :=
    (intervalIntegrable_const (c := c)).congr_ae
      (by rw [EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
          exact h2.mono fun _ ht h ↦ (ht h).symm)
  refine ⟨hi1.trans hi2, ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2,
    intervalIntegral.integral_congr_ae h1, intervalIntegral.integral_congr_ae h2]
  simp [smul_eq_mul]

/-- **Riesz sum identity** (`Lemma \ref{Lemma4}` first equality, `main.tex:202, 208`):
for $k \in \mathbb{R}$ and $x \ge 2$,
$$\int_2^x \psi_k(t)\,dt = \sum_{1 \le n \le x} (x - n)\Lambda(n)n^k.$$ -/
theorem integral_psiPow_eq_sum (k : ℝ) {x : ℝ} (hx : 2 ≤ x) :
    (∫ t in (2 : ℝ)..x, psiPow k t) =
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
        (x - (n : ℝ)) * ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ k := by
  let S : Finset ℕ := Finset.Icc 1 ⌊x⌋₊
  let c : ℕ → ℝ := fun n ↦ ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ k
  have hp : ∀ n ∈ S,
      IntervalIntegrable (fun t : ℝ ↦ if (n : ℝ) ≤ t then c n else 0) volume 2 x ∧
        (∫ t in (2 : ℝ)..x, if (n : ℝ) ≤ t then c n else 0) = (x - (n : ℝ)) * c n := by
    intro n hn
    rcases eq_or_ne n 1 with rfl | hn1
    · simp [c]
    · have hn2 : 2 ≤ n := by have := (Finset.mem_Icc.mp hn).1; omega
      exact indicator_ge_nat_props hn2
        ((Nat.le_floor_iff (by linarith)).mp (Finset.mem_Icc.mp hn).2) (c n)
  have hcongr : (∫ t in (2 : ℝ)..x, psiPow k t) =
      ∫ t in (2 : ℝ)..x, ∑ n ∈ S, if (n : ℝ) ≤ t then c n else 0 := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hx] at ht
    have ht_nn : 0 ≤ t := by linarith [ht.1]
    rw [psiPow_def, ← Finset.sum_subset (Finset.Icc_subset_Icc_right (Nat.floor_mono ht.2))]
    · exact Finset.sum_congr rfl fun n hn ↦ by
        simp [c, (Nat.le_floor_iff ht_nn).mp (Finset.mem_Icc.mp hn).2]
    · intro n hnS hnot
      simp only [Finset.mem_Icc, not_and] at hnot
      have hgt : ⌊t⌋₊ < n := Nat.lt_of_not_ge (hnot (Finset.mem_Icc.mp hnS).1)
      simp [show ¬ ((n : ℝ) ≤ t) from fun hle ↦
        not_le.mpr hgt ((Nat.le_floor_iff ht_nn).mpr hle)]
  have hsum_int : (∫ t in (2 : ℝ)..x, ∑ n ∈ S, if (n : ℝ) ≤ t then c n else 0) =
      ∑ n ∈ S, ∫ t in (2 : ℝ)..x, if (n : ℝ) ≤ t then c n else 0 := by
    have hsub : ∀ T : Finset ℕ, T ⊆ S →
        (∫ t in (2 : ℝ)..x, ∑ n ∈ T, if (n : ℝ) ≤ t then c n else 0) =
          ∑ n ∈ T, ∫ t in (2 : ℝ)..x, if (n : ℝ) ≤ t then c n else 0 := by
      intro T
      induction T using Finset.induction_on with
      | empty => intro _; simp
      | @insert a T ha ih =>
        intro hTS
        simp_rw [Finset.sum_insert ha]
        have hiT : IntervalIntegrable (fun t : ℝ ↦ ∑ n ∈ T, if (n : ℝ) ≤ t then c n else 0)
            volume 2 x :=
          (IntervalIntegrable.sum T fun n hn ↦
            (hp n (hTS (Finset.mem_insert_of_mem hn))).1).congr fun t _ ↦ by simp
        rw [intervalIntegral.integral_add (hp a (hTS (Finset.mem_insert_self a T))).1 hiT,
          ih fun n hn ↦ hTS (Finset.mem_insert_of_mem hn)]
    exact hsub S Finset.Subset.rfl
  rw [hcongr, hsum_int]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  rw [(hp n hn).2]; dsimp only [c]; ring

private lemma integral_psiPow_eq_sum_of_pos (k : ℝ) {x : ℝ} :
    (∫ t in (2 : ℝ)..x, psiPow k t) =
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
        (x - (n : ℝ)) * ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ k := by
  rcases le_or_gt 2 x with hge | hlt
  · exact integral_psiPow_eq_sum k hge
  · have hfl : ⌊x⌋₊ ≤ 1 := Nat.lt_succ_iff.mp ((Nat.floor_lt' (by norm_num)).mpr hlt)
    have hrhs : ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
        (x - (n : ℝ)) * ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ k = 0 :=
      Finset.sum_eq_zero fun n hn ↦ by
        have : n = 1 := by have := Finset.mem_Icc.mp hn; omega
        subst this; simp
    have hlhs : (∫ t in (2 : ℝ)..x, psiPow k t) = 0 := by
      rw [intervalIntegral.integral_symm, ← neg_zero]; congr 1
      rw [← intervalIntegral.integral_zero (a := x) (b := (2 : ℝ))]
      refine intervalIntegral.integral_congr_ae ?_
      rw [Set.uIoc_of_le hlt.le]
      have hne2 : ∀ᵐ t ∂volume, t ≠ (2 : ℝ) := by simp [ae_iff, measure_singleton]
      filter_upwards [hne2] with t ht hm
      exact psiPow_of_lt_two (lt_of_le_of_ne hm.2 ht)
    rw [hlhs, hrhs]

/-! ### 2. Perron Integral Representation (`Lemma \ref{Lemma2}`) -/

private noncomputable def rieszKernel (y c T : ℝ) : ℂ :=
  ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t in (-T)..T,
    (y : ℂ) ^ ((c : ℂ) + (t : ℂ) * I + 1) /
      (((c : ℂ) + (t : ℂ) * I) * ((c : ℂ) + (t : ℂ) * I + 1))

private lemma rieszKernel_eq_sub {y c : ℝ} (hy : 0 < y) (hc0 : c ≠ 0) (hc1 : c + 1 ≠ 0) (T : ℝ) :
    rieszKernel y c T =
      (y : ℂ) * TauCeti.truncatedPerronKernel y c T -
        TauCeti.truncatedPerronKernel y (c + 1) T := by
  have h1 := (TauCeti.intervalIntegrable_perronIntegrand hy.ne' hc0 (-T) T).const_mul (y : ℂ)
  have h2 := TauCeti.intervalIntegrable_perronIntegrand hy.ne' hc1 (-T) T
  have hint :
      (∫ t in (-T)..T, (y : ℂ) ^ ((c : ℂ) + (t : ℂ) * I + 1) /
        (((c : ℂ) + (t : ℂ) * I) * ((c : ℂ) + (t : ℂ) * I + 1))) =
      (∫ t in (-T)..T, (y : ℂ) * TauCeti.perronIntegrand y c t) -
        ∫ t in (-T)..T, TauCeti.perronIntegrand y (c + 1) t := by
    rw [← intervalIntegral.integral_sub h1 h2]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have hs0 : (c : ℂ) + (t : ℂ) * I ≠ 0 := fun h ↦ hc0 (by simpa using congrArg Complex.re h)
    have hs1 : (c : ℂ) + (t : ℂ) * I + 1 ≠ 0 := fun h ↦ hc1 (by simpa using congrArg Complex.re h)
    have hp2 : ((c + 1 : ℝ) : ℂ) + (t : ℂ) * I = (c : ℂ) + (t : ℂ) * I + 1 := by
      push_cast; ring
    have hpow : (y : ℂ) ^ ((c : ℂ) + (t : ℂ) * I + 1) =
        (y : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) * (y : ℂ) := by
      rw [Complex.cpow_add _ _ (ofReal_ne_zero.mpr hy.ne'), Complex.cpow_one]
    simp only [TauCeti.perronIntegrand_def, hp2]; rw [hpow]; field_simp [hs0, hs1]; ring
  rw [rieszKernel, hint, TauCeti.truncatedPerronKernel_def, TauCeti.truncatedPerronKernel_def,
    intervalIntegral.integral_const_mul]
  ring

private lemma truncatedPerronKernel_neg {y c : ℝ} (hy : 0 < y) (T : ℝ) :
    TauCeti.truncatedPerronKernel y c T = -TauCeti.truncatedPerronKernel y⁻¹ (-c) T := by
  rw [TauCeti.truncatedPerronKernel_def, TauCeti.truncatedPerronKernel_def, ← mul_neg]
  congr 1
  have hneg := intervalIntegral.integral_comp_neg (a := -T) (b := T)
    (fun t : ℝ ↦ TauCeti.perronIntegrand y c t)
  rw [neg_neg] at hneg
  rw [← hneg, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [TauCeti.perronIntegrand_def, TauCeti.perronIntegrand_def]
  have hsub : (c : ℂ) + ((-t : ℝ) : ℂ) * I = -(((-c : ℝ) : ℂ) + (t : ℂ) * I) := by
    push_cast; ring
  have hpow : (y : ℂ) ^ (-(((-c : ℝ) : ℂ) + (t : ℂ) * I)) =
      ((y⁻¹ : ℝ) : ℂ) ^ (((-c : ℝ) : ℂ) + (t : ℂ) * I) := by
    rw [Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr hy.ne'),
      Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr (inv_pos.mpr hy).ne'),
      ← Complex.ofReal_log hy.le, ← Complex.ofReal_log (inv_pos.mpr hy).le,
      Real.log_inv]
    congr 1; push_cast; ring
  rw [hsub, hpow, div_neg]

private lemma tendsto_rieszKernel {y c : ℝ} (hy : 0 < y) (hc : 0 < c) :
    Tendsto (rieszKernel y c) atTop (𝓝 ((max (y - 1) 0 : ℝ) : ℂ)) := by
  have hlim := ((TauCeti.tendsto_truncatedPerronKernel hy hc).const_mul (y : ℂ)).sub
    (TauCeti.tendsto_truncatedPerronKernel hy (c := c + 1) (by linarith))
  have hval : (y : ℂ) * TauCeti.perronStep y - TauCeti.perronStep y =
      ((max (y - 1) 0 : ℝ) : ℂ) := by
    rcases lt_trichotomy y 1 with hlt | rfl | hgt
    · rw [TauCeti.perronStep_of_lt_one hlt, max_eq_right (by linarith)]; simp
    · rw [TauCeti.perronStep_one, sub_self, max_self]; push_cast; ring
    · rw [TauCeti.perronStep_of_one_lt hgt, max_eq_left (by linarith)]; push_cast; ring
  rw [hval] at hlim
  exact hlim.congr fun T ↦ (rieszKernel_eq_sub hy hc.ne' (by linarith) T).symm

private lemma tendsto_rieszKernel_of_neg_one_lt_neg {y c : ℝ} (hy : 0 < y)
    (hc₁ : -1 < c) (hc₀ : c < 0) :
    Tendsto (rieszKernel y c) atTop (𝓝 ((max (y - 1) 0 - y : ℝ) : ℂ)) := by
  have hlim1 : Tendsto (TauCeti.truncatedPerronKernel y c) atTop
      (𝓝 (-TauCeti.perronStep y⁻¹)) := by
    have h := (TauCeti.tendsto_truncatedPerronKernel (inv_pos.mpr hy) (by linarith : 0 < -c)).neg
    exact h.congr fun T ↦ (truncatedPerronKernel_neg hy T).symm
  have hlim := (hlim1.const_mul (y : ℂ)).sub
    (TauCeti.tendsto_truncatedPerronKernel hy (c := c + 1) (by linarith))
  have hval : (y : ℂ) * (-TauCeti.perronStep y⁻¹) - TauCeti.perronStep y =
      ((max (y - 1) 0 - y : ℝ) : ℂ) := by
    rcases lt_trichotomy y 1 with hlt | rfl | hgt
    · rw [TauCeti.perronStep_of_one_lt ((one_lt_inv₀ hy).mpr hlt),
        TauCeti.perronStep_of_lt_one hlt, max_eq_right (by linarith)]
      push_cast; ring
    · rw [inv_one, TauCeti.perronStep_one, sub_self, max_self]
      push_cast; ring
    · rw [TauCeti.perronStep_of_lt_one (inv_lt_one_of_one_lt₀ hgt),
        TauCeti.perronStep_of_one_lt hgt, max_eq_left (by linarith)]
      push_cast; ring
  rw [hval] at hlim
  exact hlim.congr fun T ↦ (rieszKernel_eq_sub hy hc₀.ne (by linarith) T).symm

private lemma norm_rieszKernel_le {y c T : ℝ} (hy : 0 < y) (hc0 : c ≠ 0) (hc1 : c + 1 ≠ 0)
    (hT : 0 ≤ T) :
    ‖rieszKernel y c T‖ ≤ y ^ (c + 1) / (2 * min |c| |c + 1|) := by
  let m : ℝ := min |c| |c + 1|
  have hm : 0 < m := lt_min (abs_pos.mpr hc0) (abs_pos.mpr hc1)
  have hm1 : m ^ 2 ≤ c ^ 2 := by
    rw [← sq_abs c]; exact pow_le_pow_left₀ hm.le (min_le_left _ _) 2
  have hm2 : m ^ 2 ≤ (c + 1) ^ 2 := by
    rw [← sq_abs (c + 1)]; exact pow_le_pow_left₀ hm.le (min_le_right _ _) 2
  rw [rieszKernel, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (mul_pos two_pos Real.pi_pos)]
  have hbd : ∀ t ∈ Set.uIoc (-T) T,
      ‖(y : ℂ) ^ ((c : ℂ) + (t : ℂ) * I + 1) /
        (((c : ℂ) + (t : ℂ) * I) * ((c : ℂ) + (t : ℂ) * I + 1))‖ ≤
        y ^ (c + 1) * (m ^ 2 + t ^ 2)⁻¹ := by
    intro t _
    let s : ℂ := (c : ℂ) + (t : ℂ) * I
    have hpow : ‖(y : ℂ) ^ (s + 1)‖ = y ^ (c + 1) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hy]; simp [s]
    have hns1 : Real.sqrt (m ^ 2 + t ^ 2) ≤ ‖s‖ := by
      rw [Complex.norm_def, Complex.normSq_apply]
      refine Real.sqrt_le_sqrt ?_
      have : s.re * s.re + s.im * s.im = c ^ 2 + t ^ 2 := by simp [s]; ring
      linarith
    have hns2 : Real.sqrt (m ^ 2 + t ^ 2) ≤ ‖s + 1‖ := by
      rw [Complex.norm_def, Complex.normSq_apply]
      refine Real.sqrt_le_sqrt ?_
      have : (s + 1).re * (s + 1).re + (s + 1).im * (s + 1).im = (c + 1) ^ 2 + t ^ 2 := by
        simp [s]; ring
      linarith
    have hden : m ^ 2 + t ^ 2 ≤ ‖s * (s + 1)‖ := by
      rw [norm_mul]
      calc m ^ 2 + t ^ 2 = Real.sqrt (m ^ 2 + t ^ 2) * Real.sqrt (m ^ 2 + t ^ 2) :=
            (Real.mul_self_sqrt (by positivity)).symm
        _ ≤ ‖s‖ * ‖s + 1‖ := mul_le_mul hns1 hns2 (by positivity) (norm_nonneg _)
    rw [norm_div, hpow, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hden) (by positivity)
  have hcont : Continuous (fun t : ℝ ↦ (m ^ 2 + t ^ 2)⁻¹) :=
    (continuous_const.add (continuous_id.pow 2)).inv₀ fun t ↦
      ne_of_gt (add_pos_of_pos_of_nonneg (sq_pos_of_pos hm) (sq_nonneg t))
  have hnorm_le := intervalIntegral.norm_integral_le_of_norm_le (by linarith : -T ≤ T)
    (Eventually.of_forall fun t ht ↦ hbd t (Set.Ioc_subset_uIoc ht))
    ((hcont.intervalIntegrable (μ := volume) (-T) T).const_mul (y ^ (c + 1)))
  rw [intervalIntegral.integral_const_mul] at hnorm_le
  have hpi_int : (∫ t in (-T)..T, (m ^ 2 + t ^ 2)⁻¹) ≤ Real.pi / m := by
    have hd : ∀ t ∈ Set.uIcc (-T) T,
        HasDerivAt (fun u : ℝ ↦ m⁻¹ * Real.arctan (u / m)) (m ^ 2 + t ^ 2)⁻¹ t := fun t _ ↦ by
      have h1 := (Real.hasDerivAt_arctan (t / m)).comp t ((hasDerivAt_id' t).div_const m)
      refine (h1.const_mul m⁻¹).congr_deriv ?_
      have hpos : m ^ 2 + t ^ 2 ≠ 0 := by positivity
      field_simp [hm.ne', hpos]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable _ _)]
    have h1 := Real.arctan_lt_pi_div_two (T / m)
    have h2 := Real.neg_pi_div_two_lt_arctan (-T / m)
    have hdiff : m⁻¹ * Real.arctan (T / m) - m⁻¹ * Real.arctan (-T / m) ≤ m⁻¹ * Real.pi := by
      have hsub : Real.arctan (T / m) - Real.arctan (-T / m) ≤ Real.pi := by linarith
      calc m⁻¹ * Real.arctan (T / m) - m⁻¹ * Real.arctan (-T / m)
          = m⁻¹ * (Real.arctan (T / m) - Real.arctan (-T / m)) := by ring
        _ ≤ m⁻¹ * Real.pi := mul_le_mul_of_nonneg_left hsub (inv_nonneg.mpr hm.le)
    linarith [show m⁻¹ * Real.pi = Real.pi / m by ring, hT]
  calc (2 * Real.pi)⁻¹ * ‖∫ t in (-T)..T, _‖
      ≤ (2 * Real.pi)⁻¹ * (y ^ (c + 1) * (Real.pi / m)) := by
        gcongr; exact hnorm_le.trans (mul_le_mul_of_nonneg_left hpi_int (by positivity))
    _ = y ^ (c + 1) / (2 * m) := by field_simp [Real.pi_ne_zero, hm.ne']

private lemma lseriesSummable_vonMangoldt_mul_cpow {k c : ℝ} (hc : k + 1 < c) :
    LSeriesSummable (fun n : ℕ ↦ (Λ n : ℂ) * (n : ℂ) ^ (k : ℂ)) (c : ℂ) := by
  have hΛ := ArithmeticFunction.LSeriesSummable_vonMangoldt (s := ((c - k : ℝ) : ℂ))
    (by simp; linarith)
  refine Summable.of_norm (hΛ.norm.congr fun n ↦ ?_)
  rcases eq_or_ne n 0 with rfl | hn
  · simp [LSeries.term]
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    rw [LSeries.norm_term_eq, LSeries.norm_term_eq]
    simp only [hn, ↓reduceIte, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, ← Complex.ofReal_natCast,
      Complex.norm_cpow_eq_rpow_re_of_pos hn_pos, ofReal_re, div_eq_mul_inv,
      ← Real.rpow_neg hn_pos.le]
    rw [mul_assoc, ← Real.rpow_add hn_pos]; congr 2; ring

private lemma perron_integral_eq_tsum_rieszKernel {k c x T : ℝ}
    (hc0 : c ≠ 0) (hc1 : c + 1 ≠ 0) (hc : k + 1 < c) (hx : 0 < x) (hT : 0 ≤ T) :
    -((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      ∫ t in (-T)..T,
        logDeriv riemannZeta ((c : ℂ) + (t : ℂ) * I - (k : ℂ)) *
          (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * I + 1) /
          (((c : ℂ) + (t : ℂ) * I) * ((c : ℂ) + (t : ℂ) * I + 1)) =
      ∑' n : ℕ, ((Λ n : ℂ) * (n : ℂ) ^ (k : ℂ) * (n : ℂ)) * rieszKernel (x / (n : ℝ)) c T := by
  let f : ℕ → ℂ := fun n ↦ (Λ n : ℂ) * (n : ℂ) ^ (k : ℂ)
  have hf_sum : LSeriesSummable f (c : ℂ) := lseriesSummable_vonMangoldt_mul_cpow hc
  have hlog_eq : ∀ t : ℝ,
      -logDeriv riemannZeta ((c : ℂ) + (t : ℂ) * I - (k : ℂ)) =
        ∑' n : ℕ, LSeries.term f ((c : ℂ) + (t : ℂ) * I) n := by
    intro t
    have hre : 1 < ((c : ℂ) + (t : ℂ) * I - (k : ℂ)).re := by simp; linarith
    have h1 := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hre
    rw [logDeriv_apply, ← neg_div, ← h1, LSeries]
    refine tsum_congr fun n ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term]
    · have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
      simp only [LSeries.term_of_ne_zero hn, f]
      rw [Complex.cpow_sub _ _ hn0]; field_simp [hn0]
  have hterm_id : ∀ (n : ℕ) (t : ℝ),
      LSeries.term f ((c : ℂ) + (t : ℂ) * I) n *
        ((x : ℂ) ^ ((c : ℂ) + (t : ℂ) * I + 1) /
          (((c : ℂ) + (t : ℂ) * I) * ((c : ℂ) + (t : ℂ) * I + 1))) =
      (f n * (n : ℂ)) *
        (((x / (n : ℝ) : ℝ) : ℂ) ^ ((c : ℂ) + (t : ℂ) * I + 1) /
          (((c : ℂ) + (t : ℂ) * I) * ((c : ℂ) + (t : ℂ) * I + 1))) := by
    intro n t
    rcases eq_or_ne n 0 with rfl | hn
    · simp [f, LSeries.term]
    · have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      simp only [LSeries.term_of_ne_zero hn]
      have hdiv_pow : ((x / (n : ℝ) : ℝ) : ℂ) ^ ((c : ℂ) + (t : ℂ) * I + 1) =
          (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * I + 1) / (n : ℂ) ^ ((c : ℂ) + (t : ℂ) * I + 1) := by
        rw [Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr (div_pos hx hn_pos).ne'),
          Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr hx.ne'),
          Complex.cpow_def_of_ne_zero hn0, ← Complex.exp_sub,
          ← Complex.ofReal_log (div_pos hx hn_pos).le, Real.log_div hx.ne' hn_pos.ne',
          Complex.ofReal_sub, Complex.ofReal_log hx.le]
        push_cast; ring_nf
      have hnpow : (n : ℂ) ^ ((c : ℂ) + (t : ℂ) * I + 1) =
          (n : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) * (n : ℂ) := by
        rw [Complex.cpow_add _ _ hn0, Complex.cpow_one]
      rw [hdiv_pow, hnpow]; field_simp [hn0]
  have hcongr1 :
      (∫ t in (-T)..T,
        logDeriv riemannZeta ((c : ℂ) + (t : ℂ) * I - (k : ℂ)) *
          (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * I + 1) /
          (((c : ℂ) + (t : ℂ) * I) * ((c : ℂ) + (t : ℂ) * I + 1))) =
      -(∫ t in (-T)..T,
        (∑' n : ℕ, LSeries.term f ((c : ℂ) + (t : ℂ) * I) n) *
          ((x : ℂ) ^ ((c : ℂ) + (t : ℂ) * I + 1) /
            (((c : ℂ) + (t : ℂ) * I) * ((c : ℂ) + (t : ℂ) * I + 1)))) := by
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun t _ ↦ by rw [← hlog_eq t]; ring
  rw [hcongr1, mul_neg, neg_mul, neg_neg, intervalIntegral.integral_of_le (by linarith)]
  have hlint : ∑' n : ℕ, ∫⁻ t in Set.Ioc (-T) T,
      ‖LSeries.term f ((c : ℂ) + (t : ℂ) * I) n *
        ((x : ℂ) ^ ((c : ℂ) + (t : ℂ) * I + 1) /
          (((c : ℂ) + (t : ℂ) * I) * ((c : ℂ) + (t : ℂ) * I + 1)))‖ₑ ≠ ∞ := by
    have hc_abs : 0 < |c| := abs_pos.mpr hc0
    have hc1_abs : 0 < |c + 1| := abs_pos.mpr hc1
    have hstep : ∀ n : ℕ, ∫⁻ t in Set.Ioc (-T) T,
        ‖LSeries.term f ((c : ℂ) + (t : ℂ) * I) n *
          ((x : ℂ) ^ ((c : ℂ) + (t : ℂ) * I + 1) /
            (((c : ℂ) + (t : ℂ) * I) * ((c : ℂ) + (t : ℂ) * I + 1)))‖ₑ ≤
        ENNReal.ofReal (‖LSeries.term f (c : ℂ) n‖ * (x ^ (c + 1) / (|c| * |c + 1|))) *
          ENNReal.ofReal (2 * T) := by
      intro n
      have hbd : ∀ t : ℝ, ‖LSeries.term f ((c : ℂ) + (t : ℂ) * I) n *
          ((x : ℂ) ^ ((c : ℂ) + (t : ℂ) * I + 1) /
            (((c : ℂ) + (t : ℂ) * I) * ((c : ℂ) + (t : ℂ) * I + 1)))‖ₑ ≤
          ENNReal.ofReal (‖LSeries.term f (c : ℂ) n‖ * (x ^ (c + 1) / (|c| * |c + 1|))) := by
        intro t; rw [← ofReal_norm]; refine ENNReal.ofReal_le_ofReal ?_; rw [norm_mul]
        refine mul_le_mul (LSeries.norm_term_le_of_re_le_re f (by simp) n) ?_
          (norm_nonneg _) (norm_nonneg _)
        let s : ℂ := (c : ℂ) + (t : ℂ) * I
        rw [norm_div, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx,
          show (s + 1).re = c + 1 by simp [s]]
        have h1 : |c| ≤ ‖s‖ := by simpa [s] using Complex.abs_re_le_norm s
        have h2 : |c + 1| ≤ ‖s + 1‖ := by simpa [s] using Complex.abs_re_le_norm (s + 1)
        exact div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul h1 h2 hc1_abs.le (norm_nonneg _))
      calc ∫⁻ t in Set.Ioc (-T) T, _
          ≤ ∫⁻ _ in Set.Ioc (-T) T,
              ENNReal.ofReal (‖LSeries.term f (c : ℂ) n‖ * (x ^ (c + 1) / (|c| * |c + 1|))) :=
            lintegral_mono hbd
        _ = ENNReal.ofReal (‖LSeries.term f (c : ℂ) n‖ * (x ^ (c + 1) / (|c| * |c + 1|))) *
              ENNReal.ofReal (2 * T) := by
            rw [setLIntegral_const, Real.volume_Ioc, show T - -T = 2 * T by ring]
    refine ne_of_lt (lt_of_le_of_lt (tsum_le_tsum hstep) ?_)
    rw [ENNReal.tsum_mul_right]; refine ENNReal.mul_lt_top ?_ ENNReal.ofReal_lt_top
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) (hf_sum.norm.mul_right _)]
    exact ENNReal.ofReal_lt_top
  have haesm : ∀ n : ℕ, AEStronglyMeasurable (fun t : ℝ ↦
      LSeries.term f ((c : ℂ) + (t : ℂ) * I) n *
        ((x : ℂ) ^ ((c : ℂ) + (t : ℂ) * I + 1) /
          (((c : ℂ) + (t : ℂ) * I) * ((c : ℂ) + (t : ℂ) * I + 1))))
      (volume.restrict (Set.Ioc (-T) T)) := by
    intro n
    have hline : Continuous (fun t : ℝ ↦ (c : ℂ) + (t : ℂ) * I) := by fun_prop
    have hc1_cont : Continuous (fun t : ℝ ↦
        (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * I + 1) /
          (((c : ℂ) + (t : ℂ) * I) * ((c : ℂ) + (t : ℂ) * I + 1))) :=
      (((continuous_iff_continuousAt.mpr fun _ ↦
        continuousAt_const_cpow (ofReal_ne_zero.mpr hx.ne')).comp
          (hline.add continuous_const)).div
        (hline.mul (hline.add continuous_const)) fun t ↦ mul_ne_zero
          (fun h ↦ hc0 (by simpa using congrArg Complex.re h))
          (fun h ↦ hc1 (by simpa using congrArg Complex.re h)))
    have hc2_cont : Continuous (fun t : ℝ ↦ LSeries.term f ((c : ℂ) + (t : ℂ) * I) n) := by
      rcases eq_or_ne n 0 with rfl | hn
      · simpa using continuous_const
      · simp only [LSeries.term_of_ne_zero hn]
        have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
        exact continuous_const.div (hline.const_cpow (Or.inl hn0)) fun t h ↦
          hn0 ((Complex.cpow_eq_zero_iff _ _).mp h).1
    exact (hc2_cont.mul hc1_cont).aestronglyMeasurable
  have htsum_int :
      (∫ t in Set.Ioc (-T) T,
        (∑' n : ℕ, LSeries.term f ((c : ℂ) + (t : ℂ) * I) n) *
          ((x : ℂ) ^ ((c : ℂ) + (t : ℂ) * I + 1) /
            (((c : ℂ) + (t : ℂ) * I) * ((c : ℂ) + (t : ℂ) * I + 1)))) =
      ∑' n : ℕ, ∫ t in Set.Ioc (-T) T,
        LSeries.term f ((c : ℂ) + (t : ℂ) * I) n *
          ((x : ℂ) ^ ((c : ℂ) + (t : ℂ) * I + 1) /
            (((c : ℂ) + (t : ℂ) * I) * ((c : ℂ) + (t : ℂ) * I + 1))) := by
    rw [← integral_tsum haesm hlint]
    exact integral_congr_ae (.of_forall fun t ↦ tsum_mul_right.symm)
  rw [htsum_int, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  simp_rw [hterm_id n]
  rw [MeasureTheory.integral_const_mul, rieszKernel,
    intervalIntegral.integral_of_le (by linarith)]
  dsimp only [f]; ring

private lemma tsum_riesz_pos_part (k : ℝ) {x : ℝ} (hx : 0 < x) :
    (∑' n : ℕ, ((Λ n : ℂ) * (n : ℂ) ^ (k : ℂ) * (n : ℂ)) *
        ((max (x / (n : ℝ) - 1) 0 : ℝ) : ℂ)) =
      ((∫ t in (2 : ℝ)..x, psiPow k t : ℝ) : ℂ) := by
  rw [integral_psiPow_eq_sum_of_pos k, Complex.ofReal_sum]
  have hzero : ∀ n ∉ Finset.Icc 1 ⌊x⌋₊,
      ((Λ n : ℂ) * (n : ℂ) ^ (k : ℂ) * (n : ℂ)) * ((max (x / (n : ℝ) - 1) 0 : ℝ) : ℂ) = 0 := by
    intro n hn
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
      simp only [Finset.mem_Icc, not_and] at hn
      have hxn : x < (n : ℝ) := (Nat.floor_lt hx.le).mp (Nat.lt_of_not_ge (hn hn1))
      simp [max_eq_right (sub_nonpos.mpr ((div_le_one (Nat.cast_pos.mpr hn1)).mpr hxn.le))]
  rw [tsum_eq_sum hzero]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Finset.mem_Icc.mp hn).1
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hn).1; omega)
  have hnx : (n : ℝ) ≤ x := (Nat.le_floor_iff hx.le).mp (Finset.mem_Icc.mp hn).2
  rw [max_eq_left (sub_nonneg.mpr ((one_le_div hn_pos).mpr hnx)),
    ← Complex.ofReal_natCast, ← Complex.ofReal_cpow hn_pos.le]
  push_cast; field_simp [hn0]

private lemma tendsto_perron_integral_of_rieszKernel {k c x : ℝ}
    (hc0 : c ≠ 0) (hc1 : c + 1 ≠ 0) (hc : k + 1 < c) (hx : 0 < x)
    (g : ℕ → ℂ) (hg : ∀ n : ℕ, n ≠ 0 → Tendsto (rieszKernel (x / (n : ℝ)) c) atTop (𝓝 (g n))) :
    Tendsto (fun T : ℝ ↦
        -((2 * Real.pi : ℝ) : ℂ)⁻¹ *
          ∫ t in (-T)..T,
            logDeriv riemannZeta ((c : ℂ) + (t : ℂ) * I - (k : ℂ)) *
              (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * I + 1) /
              (((c : ℂ) + (t : ℂ) * I) * ((c : ℂ) + (t : ℂ) * I + 1)))
      atTop (𝓝 (∑' n : ℕ, ((Λ n : ℂ) * (n : ℂ) ^ (k : ℂ) * (n : ℂ)) * g n)) := by
  let f : ℕ → ℂ := fun n ↦ (Λ n : ℂ) * (n : ℂ) ^ (k : ℂ)
  have hf_sum : LSeriesSummable f (c : ℂ) := lseriesSummable_vonMangoldt_mul_cpow hc
  let m : ℝ := min |c| |c + 1|
  let M : ℕ → ℝ := fun n ↦ ‖f n * (n : ℂ)‖ * (x ^ (c + 1) / (2 * m)) / (n : ℝ) ^ (c + 1)
  have hdom : Summable M := by
    refine (hf_sum.norm.mul_right (x ^ (c + 1) / (2 * m))).congr fun n ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp [M, f, LSeries.term]
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      rw [LSeries.norm_term_eq]
      simp only [M, hn, ↓reduceIte, ofReal_re, norm_mul, Complex.norm_natCast]
      rw [Real.rpow_add hn_pos, Real.rpow_one]; field_simp [hn_pos.ne']
  let a : ℝ → ℕ → ℂ := fun T n ↦ (f n * (n : ℂ)) * rieszKernel (x / (n : ℝ)) c T
  let b : ℕ → ℂ := fun n ↦ (f n * (n : ℂ)) * g n
  have ha_le : ∀ T : ℝ, 0 ≤ T → ∀ n : ℕ, ‖a T n‖ ≤ M n := by
    intro T hT n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [a, M, f]
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      dsimp only [a, M]; rw [norm_mul]
      calc ‖f n * (n : ℂ)‖ * ‖rieszKernel (x / (n : ℝ)) c T‖
          ≤ ‖f n * (n : ℂ)‖ * ((x / (n : ℝ)) ^ (c + 1) / (2 * m)) :=
            mul_le_mul_of_nonneg_left
              (norm_rieszKernel_le (div_pos hx hn_pos) hc0 hc1 hT) (norm_nonneg _)
        _ = ‖f n * (n : ℂ)‖ * (x ^ (c + 1) / (2 * m)) / (n : ℝ) ^ (c + 1) := by
            rw [Real.div_rpow hx.le hn_pos.le]; ring
  have ha_lim : ∀ n : ℕ, Tendsto (fun T : ℝ ↦ a T n) atTop (𝓝 (b n)) := fun n ↦ by
    rcases eq_or_ne n 0 with rfl | hn
    · simp [a, b, f]
    · exact (hg n hn).const_mul _
  have hlim_tsum : Tendsto (fun T : ℝ ↦ ∑' n : ℕ, a T n) atTop (𝓝 (∑' n : ℕ, b n)) :=
    tendsto_tsum_of_dominated_convergence hdom ha_lim
      (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT n; exact ha_le T hT n)
  exact hlim_tsum.congr' (by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    exact (perron_integral_eq_tsum_rieszKernel hc0 hc1 hc hx hT).symm)

/-- **Perron integral representation for $\int_2^x \psi_k(t)\,dt$ for arbitrary $k \in \mathbb{R}$**
(`Lemma \ref{Lemma2}`, `main.tex:127, 179–183`): for any $k \in \mathbb{R}$, $c > 0$ with
$c > k + 1$, and $x > 0$,
$$\int_2^x \psi_k(t)\,dt = \frac{-1}{2\pi i} \int_{c - i\infty}^{c + i\infty}
  \frac{\zeta'(s - k)}{\zeta(s - k)} \frac{x^{s + 1}\,ds}{s(s + 1)},$$
realized as the symmetric vertical-line limit $T \to \infty$. -/
theorem lemma2_perron_integral_psiPow_of_pos {k c x : ℝ} (hc₀ : 0 < c) (hc : k + 1 < c)
    (hx : 0 < x) :
    Tendsto (fun T : ℝ ↦
        -((2 * Real.pi : ℝ) : ℂ)⁻¹ *
          ∫ t in (-T)..T,
            logDeriv riemannZeta ((c : ℂ) + (t : ℂ) * I - (k : ℂ)) *
              (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * I + 1) /
              (((c : ℂ) + (t : ℂ) * I) * ((c : ℂ) + (t : ℂ) * I + 1)))
      atTop (𝓝 ((∫ t in (2 : ℝ)..x, psiPow k t : ℝ) : ℂ)) := by
  rw [← tsum_riesz_pos_part k hx]
  exact tendsto_perron_integral_of_rieszKernel hc₀.ne' (by linarith) hc hx
    (fun n : ℕ ↦ ((max (x / (n : ℝ) - 1) 0 : ℝ) : ℂ)) fun n hn ↦
      tendsto_rieszKernel (div_pos hx (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))) hc₀

/-- **Perron integral representation for $\int_2^x \psi_k(t)\,dt$**
(`Lemma \ref{Lemma2}`, `main.tex:127, 179–183`): for $k > -1$, $c > k + 1$, and $x > 0$,
$$\int_2^x \psi_k(t)\,dt = \frac{-1}{2\pi i} \int_{c - i\infty}^{c + i\infty}
  \frac{\zeta'(s - k)}{\zeta(s - k)} \frac{x^{s + 1}\,ds}{s(s + 1)},$$
realized as the symmetric vertical-line limit $T \to \infty$. -/
theorem lemma2_perron_integral_psiPow {k c x : ℝ} (hk : -1 < k) (hc : k + 1 < c)
    (hx : 0 < x) :
    Tendsto (fun T : ℝ ↦
        -((2 * Real.pi : ℝ) : ℂ)⁻¹ *
          ∫ t in (-T)..T,
            logDeriv riemannZeta ((c : ℂ) + (t : ℂ) * I - (k : ℂ)) *
              (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * I + 1) /
              (((c : ℂ) + (t : ℂ) * I) * ((c : ℂ) + (t : ℂ) * I + 1)))
      atTop (𝓝 ((∫ t in (2 : ℝ)..x, psiPow k t : ℝ) : ℂ)) :=
  lemma2_perron_integral_psiPow_of_pos (by linarith) hc hx

/-- **Exact Perron integral when $-1 < c < 0$ and $k + 1 < c$**: shifting the contour across
the simple pole at $s = 0$ adds the residue $x\,\frac{\zeta'(-k)}{\zeta(-k)}$ to
$\int_2^x \psi_k(t)\,dt$. -/
theorem perron_integral_psiPow_of_neg_one_lt_neg {k c x : ℝ} (hc₁ : -1 < c) (hc₀ : c < 0)
    (hc : k + 1 < c) (hx : 0 < x) :
    Tendsto (fun T : ℝ ↦
        -((2 * Real.pi : ℝ) : ℂ)⁻¹ *
          ∫ t in (-T)..T,
            logDeriv riemannZeta ((c : ℂ) + (t : ℂ) * I - (k : ℂ)) *
              (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * I + 1) /
              (((c : ℂ) + (t : ℂ) * I) * ((c : ℂ) + (t : ℂ) * I + 1)))
      atTop (𝓝 (((∫ t in (2 : ℝ)..x, psiPow k t : ℝ) : ℂ) +
        (x : ℂ) * logDeriv riemannZeta ((-k : ℝ) : ℂ))) := by
  let f : ℕ → ℂ := fun n ↦ (Λ n : ℂ) * (n : ℂ) ^ (k : ℂ)
  let b : ℕ → ℂ := fun n ↦ (f n * (n : ℂ)) * ((max (x / (n : ℝ) - 1) 0 - x / (n : ℝ) : ℝ) : ℂ)
  let bpos : ℕ → ℂ := fun n ↦ (f n * (n : ℂ)) * ((max (x / (n : ℝ) - 1) 0 : ℝ) : ℂ)
  have hre : 1 < ((-k : ℝ) : ℂ).re := by simp; linarith
  have hf_eq_term : ∀ n : ℕ, f n = LSeries.term (fun m : ℕ ↦ (Λ m : ℂ)) ((-k : ℝ) : ℂ) n := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [f, LSeries.term]
    · simp only [LSeries.term_of_ne_zero hn, f, ofReal_neg, Complex.cpow_neg, div_inv_eq_mul]
  have hf_summable : Summable f :=
    (ArithmeticFunction.LSeriesSummable_vonMangoldt hre).congr fun n ↦ (hf_eq_term n).symm
  have htsum_f : (∑' n : ℕ, f n) = -logDeriv riemannZeta ((-k : ℝ) : ℂ) := by
    rw [tsum_congr hf_eq_term]
    have h1 := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hre
    rw [logDeriv_apply, ← neg_div, ← h1, LSeries]
  have hbpos_summable : Summable bpos := by
    refine summable_of_ne_finset_zero (s := Finset.Icc 1 ⌊x⌋₊) fun n hn ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [bpos, f]
    · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
      simp only [Finset.mem_Icc, not_and] at hn
      have hxn : x < (n : ℝ) := (Nat.floor_lt hx.le).mp (Nat.lt_of_not_ge (hn hn1))
      simp [bpos, max_eq_right (sub_nonpos.mpr ((div_le_one (Nat.cast_pos.mpr hn1)).mpr hxn.le))]
  have hb_eq : ∀ n : ℕ, b n = bpos n - (x : ℂ) * f n := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [b, bpos, f]
    · have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
      dsimp only [b, bpos]
      push_cast; field_simp [hn0]
  have heval : (∑' n : ℕ, b n) =
      ((∫ t in (2 : ℝ)..x, psiPow k t : ℝ) : ℂ) +
        (x : ℂ) * logDeriv riemannZeta ((-k : ℝ) : ℂ) := by
    rw [tsum_congr hb_eq, hbpos_summable.tsum_sub (hf_summable.mul_left (x : ℂ)),
      tsum_mul_left, tsum_riesz_pos_part k hx, htsum_f]
    ring
  rw [← heval]
  exact tendsto_perron_integral_of_rieszKernel hc₀.ne (by linarith) hc hx
    (fun n : ℕ ↦ ((max (x / (n : ℝ) - 1) 0 - x / (n : ℝ) : ℝ) : ℂ)) fun n hn ↦
      tendsto_rieszKernel_of_neg_one_lt_neg
        (div_pos hx (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))) hc₁ hc₀

/-- **Failure of the unshifted `Lemma \ref{Lemma2}` identity for $-1 < c < 0$ and $k + 1 < c$**
(`main.tex:179–183`): because $\frac{\zeta'(-k)}{\zeta(-k)} < 0$ for $-k > 1$, the residue term
$x\,\frac{\zeta'(-k)}{\zeta(-k)}$ is strictly nonzero for every $x > 0$. -/
theorem not_lemma2_perron_integral_psiPow_of_neg_one_lt_neg {k c x : ℝ}
    (hc₁ : -1 < c) (hc₀ : c < 0) (hc : k + 1 < c) (hx : 0 < x) :
    ¬ Tendsto (fun T : ℝ ↦
        -((2 * Real.pi : ℝ) : ℂ)⁻¹ *
          ∫ t in (-T)..T,
            logDeriv riemannZeta ((c : ℂ) + (t : ℂ) * I - (k : ℂ)) *
              (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * I + 1) /
              (((c : ℂ) + (t : ℂ) * I) * ((c : ℂ) + (t : ℂ) * I + 1)))
      atTop (𝓝 ((∫ t in (2 : ℝ)..x, psiPow k t : ℝ) : ℂ)) := by
  intro hlim
  have heq := tendsto_nhds_unique hlim (perron_integral_psiPow_of_neg_one_lt_neg hc₁ hc₀ hc hx)
  have hmul : (x : ℂ) * logDeriv riemannZeta ((-k : ℝ) : ℂ) = 0 := by
    have := sub_eq_zero.mpr heq.symm
    simpa using this
  have hlog_zero : logDeriv riemannZeta ((-k : ℝ) : ℂ) = 0 :=
    (mul_eq_zero.mp hmul).resolve_left (ofReal_ne_zero.mpr hx.ne')
  have hre : 1 < ((-k : ℝ) : ℂ).re := by simp; linarith
  have hsum : Summable (fun n : ℕ ↦ LSeries.term (fun m : ℕ ↦ (Λ m : ℂ)) ((-k : ℝ) : ℂ) n) :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt hre
  have htsum : (∑' n : ℕ, LSeries.term (fun m : ℕ ↦ (Λ m : ℂ)) ((-k : ℝ) : ℂ) n) = 0 := by
    have h1 := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hre
    rw [show (∑' n : ℕ, LSeries.term (fun m : ℕ ↦ (Λ m : ℂ)) ((-k : ℝ) : ℂ) n) =
      -logDeriv riemannZeta ((-k : ℝ) : ℂ) by rw [logDeriv_apply, ← neg_div, ← h1, LSeries],
      hlog_zero, neg_zero]
  have hterm_re : ∀ n : ℕ,
      (LSeries.term (fun m : ℕ ↦ (Λ m : ℂ)) ((-k : ℝ) : ℂ) n).re =
        if n = 0 then 0 else Λ n / (n : ℝ) ^ (-k) := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term]
    · simp only [LSeries.term_of_ne_zero hn, hn, ↓reduceIte,
        ← Complex.ofReal_natCast, ← Complex.ofReal_cpow (Nat.cast_nonneg n),
        ← Complex.ofReal_div, Complex.ofReal_re]
  have hsum_re : Summable (fun n : ℕ ↦
      (LSeries.term (fun m : ℕ ↦ (Λ m : ℂ)) ((-k : ℝ) : ℂ) n).re) :=
    Complex.reCLM.summable hsum
  have hge : (LSeries.term (fun m : ℕ ↦ (Λ m : ℂ)) ((-k : ℝ) : ℂ) 2).re ≤
      ∑' n : ℕ, (LSeries.term (fun m : ℕ ↦ (Λ m : ℂ)) ((-k : ℝ) : ℂ) n).re :=
    hsum_re.le_tsum 2 fun j _ ↦ by
      rw [hterm_re]
      split_ifs
      · exact le_rfl
      · exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg
          (Real.rpow_nonneg (Nat.cast_nonneg j) _)
  have hzero_re : (∑' n : ℕ, (LSeries.term (fun m : ℕ ↦ (Λ m : ℂ)) ((-k : ℝ) : ℂ) n).re) = 0 := by
    rw [← Complex.re_tsum hsum, htsum, Complex.zero_re]
  have htwo_pos : 0 < (LSeries.term (fun m : ℕ ↦ (Λ m : ℂ)) ((-k : ℝ) : ℂ) 2).re := by
    rw [hterm_re]; simp only [OfNat.ofNat_ne_zero, ↓reduceIte, Nat.cast_ofNat,
      ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two]
    exact div_pos (Real.log_pos one_lt_two) (Real.rpow_pos_of_pos zero_lt_two (-k))
  linarith

end

end Papers.arxiv_2209_12845
