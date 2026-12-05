module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jack Noonan, Anatoly Zhigljavsky,
   "Improving exploration strategies in large dimensions and rate of convergence of global
   random search algorithms", arXiv:2208.11542 (v1), https://arxiv.org/abs/2208.11542. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_11542.BallCubeMoments
public import Papers.arxiv_2208_11542.Defs
public import Papers.arxiv_2208_11542.PetrovCramer
public import Papers.arxiv_2208_11542.PetrovSeries
public import Papers.arxiv_2208_11542.PetrovSmoothing

import PaperLib.Probability.CentralLimitTheorem.BerryEsseen.MethodOfMoments
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.RealDeriv
import TauCeti.Probability.Moments.Basic

/-!
# Cumulant Exponential Polynomials and Zone-1 Petrov Characteristic Expansion

This module develops the truncated cumulant exponential polynomial approximation to a
one-dimensional characteristic function via the moment-cumulant Bell recurrence, applies it to the
rescaled coordinate squared distances `stdCoordRV d δ U j`, and expands the resulting exponential
product into the `K`-term Fourier-side Petrov polynomial on the moderate-deviation zone
`|ξ| ≤ d ^ (1 / 6)` for Section 5 of Noonan and Zhigljavsky, *Improving exploration strategies in
large dimensions and rate of convergence of global random search algorithms*, `arXiv:2208.11542v1`,
under standard Lean axioms.

## Main declarations

* `cumulantExpPoly`, `exists_norm_charFun_sub_cexp_cumulantExpPoly_le`: `N`-term cumulant
  polynomial and `O(|s|^{N + 1})` characteristic-function remainder bound.
* `stdCoordRV`, `charFun_stdCoordRV_eq`, `sum_cumulantExpPoly_stdCoordRV`: rescaled centered
  coordinate squared distance and coordinate-sum cumulant polynomial identity.
* `petrovExpArg`, `exists_norm_prod_cexp_sub_petrovFourier_le`: exponential cumulant summands and
  `O(|ξ| e^{-ξ^2 / 4} d^{-(K + 1) / 2})` expansion remainder on `|ξ| ≤ d ^ (1 / 6)`.

## Source correspondence

Corresponds to `global_random_search.tex` (`arXiv:2208.11542v1`),
Section 5 (`\label{Petrov_section}`, lines 1208–1284): `\label{petrov_approx}` (lines 1211–1237).
-/

public section

namespace Papers.arxiv_2208_11542

open MeasureTheory ProbabilityTheory Set Real Filter
open scoped Topology NNReal

/-- Truncated cumulant polynomial `∑_{m=1}^N (κ_m / m!) (i s)^m` in the exponent of a
characteristic-function expansion. -/
noncomputable def cumulantExpPoly (N : ℕ) (κ : ℕ → ℝ) (s : ℝ) : ℂ :=
  ∑ m ∈ Finset.Icc 1 N, ((κ m / (m.factorial : ℝ) : ℝ) : ℂ) * (Complex.I * (s : ℂ)) ^ m

theorem cumulantExpPoly_def (N : ℕ) (κ : ℕ → ℝ) (s : ℝ) :
    cumulantExpPoly N κ s =
      ∑ m ∈ Finset.Icc 1 N, ((κ m / (m.factorial : ℝ) : ℝ) : ℂ) * (Complex.I * (s : ℂ)) ^ m := by
  rfl

private lemma iteratedDeriv_cumulantExpPoly (N : ℕ) (κ : ℕ → ℝ) (j : ℕ) (s : ℝ) :
    iteratedDeriv j (cumulantExpPoly N κ) s =
      ∑ m ∈ Finset.Icc 1 N, (((κ m / (m.factorial : ℝ) : ℝ) : ℂ) * Complex.I ^ m) *
        ((Nat.descFactorial m j : ℂ) * (s : ℂ) ^ (m - j)) := by
  induction j generalizing s with
  | zero =>
    rw [iteratedDeriv_zero, cumulantExpPoly_def]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Nat.descFactorial_zero, Nat.cast_one, Nat.sub_zero, one_mul, mul_pow, mul_assoc]
  | succ j ih =>
    rw [iteratedDeriv_succ, funext ih]
    refine (HasDerivAt.fun_sum (A' := fun m ↦
        (((κ m / (m.factorial : ℝ) : ℝ) : ℂ) * Complex.I ^ m) *
          ((Nat.descFactorial m (j + 1) : ℂ) * (s : ℂ) ^ (m - (j + 1))))
      fun m _ ↦ ?_).deriv
    let c : ℂ := ((κ m / (m.factorial : ℝ) : ℝ) : ℂ) * Complex.I ^ m
    change HasDerivAt (fun x : ℝ ↦ c * ((Nat.descFactorial m j : ℂ) * (x : ℂ) ^ (m - j)))
      (c * ((Nat.descFactorial m (j + 1) : ℂ) * (s : ℂ) ^ (m - (j + 1)))) s
    rcases lt_or_ge j m with hlt | hge
    · have hsub : m - j = m - (j + 1) + 1 := by omega
      have hsub' : m - (j + 1) + 1 - 1 = m - (j + 1) := by omega
      simp_rw [hsub]
      refine ((((hasDerivAt_id s).ofReal_comp.pow (m - (j + 1) + 1)).const_mul
        (Nat.descFactorial m j : ℂ)).const_mul c).congr_deriv ?_
      rw [Nat.descFactorial_succ, hsub', hsub]
      dsimp [id]; push_cast; ring
    · have h0 : m - j = 0 := Nat.sub_eq_zero_of_le hge
      have h0' : m - (j + 1) = 0 := by omega
      have hdf : Nat.descFactorial m (j + 1) = 0 :=
        Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.lt_succ_of_le hge)
      simp only [h0, h0', hdf, pow_zero, Nat.cast_zero, mul_zero, mul_one]
      exact hasDerivAt_const s _

private lemma contDiff_cumulantExpPoly (N : ℕ) (κ : ℕ → ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (cumulantExpPoly N κ) :=
  ContDiff.sum fun m _ ↦
    contDiff_const.mul ((contDiff_const.mul Complex.ofRealCLM.contDiff).pow m)

private lemma exists_norm_iteratedDeriv_cexp_cumulantExpPoly_le (N : ℕ) {B₀ : ℝ} (hB₀ : 0 ≤ B₀)
    (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ κ : ℕ → ℝ, (∀ r ∈ Finset.Icc 1 N, |κ r| ≤ B₀) →
      ∀ y ∈ Set.Icc (0 : ℝ) 1,
        ‖iteratedDeriv m (fun s ↦ Complex.exp (cumulantExpPoly N κ s)) y‖ ≤ C := by
  have hA_deriv_le (κ : ℕ → ℝ) (hκ : ∀ r ∈ Finset.Icc 1 N, |κ r| ≤ B₀) (j : ℕ)
      {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
      ‖iteratedDeriv j (cumulantExpPoly N κ) y‖ ≤ (N : ℝ) * B₀ := by
    rw [iteratedDeriv_cumulantExpPoly]
    refine (norm_sum_le _ _).trans
      ((Finset.sum_le_sum fun r hr ↦ (?_: _ ≤ B₀)).trans_eq ?_)
    · rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div,
        Nat.abs_cast, norm_pow, Complex.norm_I, one_pow, mul_one,
        norm_mul, Complex.norm_natCast, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg hy.1]
      have hdf : (Nat.descFactorial r j : ℝ) ≤ (r.factorial : ℝ) := by
        refine Nat.cast_le.mpr ?_
        rcases le_or_gt j r with hjr | hlt
        · exact (Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)).trans_eq
            (Nat.factorial_mul_descFactorial hjr)
        · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hlt]; exact Nat.zero_le _
      have hdiv : |κ r| / (r.factorial : ℝ) * (Nat.descFactorial r j : ℝ) ≤ B₀ :=
        ((mul_le_mul_of_nonneg_left hdf (div_nonneg (abs_nonneg _) (Nat.cast_nonneg _))).trans_eq
          (div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr r.factorial_ne_zero))).trans (hκ r hr)
      rw [← mul_assoc]
      exact (mul_le_mul hdiv (pow_le_one₀ hy.1 hy.2) (pow_nonneg hy.1 _) hB₀).trans_eq (mul_one B₀)
    · rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  induction m using Nat.strongRecOn with
  | ind m ih =>
    rcases m with _ | r
    · refine ⟨Real.exp ((N : ℝ) * B₀), Real.exp_nonneg _, fun κ hκ y hy ↦ ?_⟩
      rw [iteratedDeriv_zero, Complex.norm_exp]
      exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans
        (by simpa only [iteratedDeriv_zero] using hA_deriv_le κ hκ 0 hy))
    · choose C hC_nn hC using fun k : Fin (r + 1) ↦ ih (r - k.1) (by omega)
      refine ⟨∑ k : Fin (r + 1), (r.choose k.1 : ℝ) * ((N : ℝ) * B₀) * C k,
        Finset.sum_nonneg fun k _ ↦ by have := hC_nn k; positivity, fun κ hκ y hy ↦ ?_⟩
      let A := cumulantExpPoly N κ
      let E (s : ℝ) : ℂ := Complex.exp (A s)
      have hA_d : ContDiff ℝ r (deriv A) :=
        (contDiff_cumulantExpPoly N κ (n := (r : WithTop ℕ∞) + 1)).deriv'
      have hE_r : ContDiff ℝ r E := (contDiff_cumulantExpPoly N κ (n := r)).cexp
      have hdE : deriv E = fun s : ℝ ↦ deriv A s * E s := by
        ext s; exact ((((contDiff_cumulantExpPoly N κ (n := 1)).differentiable one_ne_zero
          ).differentiableAt.hasDerivAt).cexp |>.congr_deriv (mul_comm _ _)).deriv
      change ‖iteratedDeriv (r + 1) E y‖ ≤ _
      rw [iteratedDeriv_succ', hdE, iteratedDeriv_fun_mul hA_d.contDiffAt hE_r.contDiffAt]
      have hfin : ∑ k ∈ Finset.range (r + 1),
            (r.choose k : ℂ) * iteratedDeriv k (deriv A) y * iteratedDeriv (r - k) E y =
          ∑ k : Fin (r + 1),
            (r.choose k.1 : ℂ) * iteratedDeriv (k.1 + 1) A y * iteratedDeriv (r - k.1) E y :=
        Finset.sum_bij (fun k hk ↦ ⟨k, Finset.mem_range.mp hk⟩) (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ congrArg Fin.val h)
          (fun j _ ↦ ⟨j.1, Finset.mem_range.mpr j.2, rfl⟩)
          fun k _ ↦ by rw [← iteratedDeriv_succ']
      rw [hfin]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
      rw [norm_mul, norm_mul, Complex.norm_natCast]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hA_deriv_le κ hκ (k.1 + 1) hy)
        (Nat.cast_nonneg _)) (hC k κ hκ y hy) (norm_nonneg _) (by positivity)

/-- Uniform `O(|s|^{N + 1})` Taylor-cumulant remainder bound between `charFun (μ.map Y) s` and
`exp(cumulantExpPoly N (cumulant Y · μ) s)` on `|s| ≤ 1` for a.e.-bounded random variables with
bounded cumulants. -/
theorem exists_norm_charFun_sub_cexp_cumulantExpPoly_le (N : ℕ) {B₀ : ℝ} (hB₀ : 0 ≤ B₀) :
    ∃ C_tay : ℝ, 0 ≤ C_tay ∧
      ∀ {μ : Measure ℝ} [IsProbabilityMeasure μ] {Y : ℝ → ℝ},
        Measurable Y → 0 ∈ interior (integrableExpSet Y μ) →
        (∀ᵐ z ∂μ, |Y z| ≤ B₀) → (∀ r ∈ Finset.Icc 1 N, |cumulant Y r μ| ≤ B₀) →
        ∀ s : ℝ, |s| ≤ 1 →
          ‖charFun (μ.map Y) s -
              Complex.exp (cumulantExpPoly N (fun r ↦ cumulant Y r μ) s)‖ ≤
            C_tay * |s| ^ (N + 1) := by
  obtain ⟨C_E, hCE_nn, hCE⟩ :=
    exists_norm_iteratedDeriv_cexp_cumulantExpPoly_le N hB₀ (N + 1)
  refine ⟨C_E / (N.factorial : ℝ) + B₀ ^ (N + 1) / ((N + 1).factorial : ℝ),
    by positivity, fun {μ} _ {Y} hY_meas hY_int hY_ae hκ s hs ↦ ?_⟩
  have hpos_case {Z : ℝ → ℝ} (hZ_meas : Measurable Z)
      (hZ_int : 0 ∈ interior (integrableExpSet Z μ))
      (hZ_ae : ∀ᵐ z ∂μ, |Z z| ≤ B₀) (hκZ : ∀ r ∈ Finset.Icc 1 N, |cumulant Z r μ| ≤ B₀)
      {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      ‖charFun (μ.map Z) t -
          Complex.exp (cumulantExpPoly N (fun r ↦ cumulant Z r μ) t)‖ ≤
        (C_E / (N.factorial : ℝ) + B₀ ^ (N + 1) / ((N + 1).factorial : ℝ)) * t ^ (N + 1) := by
    let A := cumulantExpPoly N (fun r ↦ cumulant Z r μ)
    let E (x : ℝ) : ℂ := Complex.exp (A x)
    have hE_sm {n : WithTop ℕ∞} : ContDiff ℝ n E := (contDiff_cumulantExpPoly N _).cexp
    have hA_zero {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N) :
        iteratedDeriv k A 0 = Complex.I ^ k * (cumulant Z k μ : ℂ) := by
      rw [iteratedDeriv_cumulantExpPoly, Finset.sum_eq_single k]
      · rw [Nat.sub_self, pow_zero, mul_one, Nat.descFactorial_self]
        have hne : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
        push_cast; field_simp [hne]
      · intro m _ hmk
        rcases lt_or_gt_of_ne hmk with hlt | hgt
        · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hlt, Nat.cast_zero, zero_mul, mul_zero]
        · rw [Complex.ofReal_zero, zero_pow (by omega : m - k ≠ 0), mul_zero, mul_zero]
      · intro hk_not; exact absurd (Finset.mem_Icc.mpr ⟨hk1, hkN⟩) hk_not
    have hE_zero (r : ℕ) (hr : r ≤ N) :
        iteratedDeriv r E 0 = Complex.I ^ r * (moment Z r μ : ℂ) := by
      induction r using Nat.strongRecOn with
      | ind r ihr =>
        rcases r with _ | m
        · rw [iteratedDeriv_zero, pow_zero, one_mul]
          dsimp [E, A, cumulantExpPoly]
          have h0 : ∑ k ∈ Finset.Icc 1 N,
              ((cumulant Z k μ / (k.factorial : ℝ) : ℝ) : ℂ) * (Complex.I * (0 : ℂ)) ^ k = 0 :=
            Finset.sum_eq_zero fun k hk ↦ by
              rw [mul_zero, zero_pow (by have := (Finset.mem_Icc.mp hk).1; omega), mul_zero]
          rw [h0, Complex.exp_zero]
          simp [ProbabilityTheory.moment_def, probReal_univ]
        · have hdE : deriv E = fun x : ℝ ↦ deriv A x * E x := by
            ext x; exact ((((contDiff_cumulantExpPoly N _ (n := 1)).differentiable one_ne_zero
              ).differentiableAt.hasDerivAt).cexp |>.congr_deriv (mul_comm _ _)).deriv
          have hA_d : ContDiff ℝ m (deriv A) :=
            (contDiff_cumulantExpPoly N _ (n := (m : WithTop ℕ∞) + 1)).deriv'
          rw [iteratedDeriv_succ', hdE, iteratedDeriv_fun_mul hA_d.contDiffAt hE_sm.contDiffAt,
            moment_succ_eq_sum_moment_mul_cumulant hZ_int m,
            Complex.ofReal_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          rw [← iteratedDeriv_succ', hA_zero (Nat.succ_pos k) (by omega),
            ihr (m - k) (by omega) (by omega)]
          push_cast
          calc (m.choose k : ℂ) * (Complex.I ^ (k + 1) * (cumulant Z (k + 1) μ : ℂ)) *
                  (Complex.I ^ (m - k) * (moment Z (m - k) μ : ℂ))
              = (Complex.I ^ (m - k) * Complex.I ^ (k + 1)) *
                  ((m.choose k : ℂ) * (moment Z (m - k) μ : ℂ) *
                    (cumulant Z (k + 1) μ : ℂ)) := by ring
            _ = _ := by rw [← pow_add, show m - k + (k + 1) = m + 1 by omega]
    have hg_meas : Measurable (fun x : ℝ ↦ |x| ^ (N + 1)) := (continuous_abs.pow (N + 1)).measurable
    have hZ_comp_int : Integrable (fun z : ℝ ↦ |Z z| ^ (N + 1)) μ := by
      refine Integrable.of_bound (hg_meas.comp hZ_meas).aestronglyMeasurable (B₀ ^ (N + 1)) ?_
      filter_upwards [hZ_ae] with z hz
      rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) _)]
      exact pow_le_pow_left₀ (abs_nonneg _) hz (N + 1)
    have hZ_abs_int : Integrable (fun x : ℝ ↦ |x| ^ (N + 1)) (μ.map Z) :=
      (integrable_map_measure hg_meas.aestronglyMeasurable hZ_meas.aemeasurable).mpr hZ_comp_int
    have hZ_abs_le : ∫ x : ℝ, |x| ^ (N + 1) ∂(μ.map Z) ≤ B₀ ^ (N + 1) := by
      rw [integral_map hZ_meas.aemeasurable hg_meas.aestronglyMeasurable]
      refine (integral_mono_ae hZ_comp_int (integrable_const (B₀ ^ (N + 1))) ?_).trans_eq
        (by simp [probReal_univ])
      filter_upwards [hZ_ae] with z hz using pow_le_pow_left₀ (abs_nonneg _) hz (N + 1)
    have htay_eq : taylorWithinEval E N (Set.Icc 0 1) 0 t =
        charFunTaylorPoly (μ.map Z) N t := by
      rw [taylor_within_apply, charFunTaylorPoly_def]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
        hE_sm.contDiffAt ⟨le_rfl, zero_le_one⟩, hE_zero k hkN, sub_zero,
        Complex.real_smul, integral_map hZ_meas.aemeasurable
          (continuous_pow k).measurable.aestronglyMeasurable,
        ProbabilityTheory.moment_def]
      simp only [Pi.pow_apply]; rw [mul_pow]; push_cast; ring
    have hremE := taylor_mean_remainder_bound (n := N) (C := C_E)
      hE_sm.contDiffOn ht
      (fun y hy ↦ by
        rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
          hE_sm.contDiffAt hy]
        exact hCE _ hκZ y hy)
    rw [htay_eq, sub_zero] at hremE
    have hremCF := (norm_charFun_sub_charFunTaylorPoly_le hZ_abs_int t).trans
      (mul_le_mul_of_nonneg_left hZ_abs_le (by positivity))
    rw [abs_of_nonneg ht.1] at hremCF
    have htri : ‖charFun (μ.map Z) t - E t‖ ≤
        ‖charFun (μ.map Z) t - charFunTaylorPoly (μ.map Z) N t‖ +
          ‖E t - charFunTaylorPoly (μ.map Z) N t‖ := by
      rw [norm_sub_rev (E t), show charFun (μ.map Z) t - E t =
        (charFun (μ.map Z) t - charFunTaylorPoly (μ.map Z) N t) +
          (charFunTaylorPoly (μ.map Z) N t - E t) by ring]
      exact norm_add_le _ _
    exact htri.trans ((add_le_add hremCF hremE).trans_eq (by ring))
  rcases le_total 0 s with hs0 | hs0
  · rw [abs_of_nonneg hs0] at hs ⊢
    exact hpos_case hY_meas hY_int hY_ae hκ ⟨hs0, hs⟩
  · have hns : -s ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [abs_of_nonpos hs0]⟩
    have hnY_int : 0 ∈ interior (integrableExpSet (-Y) μ) := by
      rw [show (-Y) = fun ω ↦ (-1 : ℝ) * Y ω by ext; simp]
      exact zero_mem_interior_integrableExpSet_const_mul hY_int (-1)
    have hnY_ae : ∀ᵐ z ∂μ, |(-Y) z| ≤ B₀ := by
      filter_upwards [hY_ae] with z hz; simpa only [Pi.neg_apply, abs_neg] using hz
    have hκ_neg : ∀ r ∈ Finset.Icc 1 N, |cumulant (-Y) r μ| ≤ B₀ := fun r hr ↦ by
      rw [cumulant_neg hY_int r, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      exact hκ r hr
    have hcf_eq : charFun (μ.map (-Y)) (-s) = charFun (μ.map Y) s := by
      have hc (t : ℝ) : Continuous (fun x : ℝ ↦ Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)) :=
        by fun_prop
      rw [charFun_apply_real, charFun_apply_real,
        integral_map hY_meas.neg.aemeasurable (hc (-s)).aestronglyMeasurable,
        integral_map hY_meas.aemeasurable (hc s).aestronglyMeasurable]
      exact integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by
        simp only [Pi.neg_apply, Complex.ofReal_neg]
        rw [show -(s : ℂ) * -(Y z : ℂ) * Complex.I = (s : ℂ) * (Y z : ℂ) * Complex.I by ring])
    have hpoly_eq : cumulantExpPoly N (fun r ↦ cumulant (-Y) r μ) (-s) =
        cumulantExpPoly N (fun r ↦ cumulant Y r μ) s := by
      dsimp [cumulantExpPoly]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [cumulant_neg hY_int r]
      push_cast
      rw [show Complex.I * -(s : ℂ) = (-1 : ℂ) * (Complex.I * (s : ℂ)) by ring, mul_pow]
      have h1 : (-1 : ℂ) ^ r * (-1 : ℂ) ^ r = 1 := by rw [← mul_pow]; norm_num
      linear_combination ((cumulant Y r μ : ℂ) / (r.factorial : ℂ) * (Complex.I * (s : ℂ)) ^ r) * h1
    have hb := hpos_case hY_meas.neg hnY_int hnY_ae hκ_neg hns
    rwa [hcf_eq, hpoly_eq, show -s = |s| from (abs_of_nonpos hs0).symm] at hb

/-- Rescaled centered coordinate squared distance `(√d / ballSqStd d δ U) * (coordSqDist (U j) z -
coordMean δ (U j))`. -/
noncomputable def stdCoordRV (d : ℕ) (δ : ℝ) (U : EuclideanSpace ℝ (Fin d))
    (j : Fin d) (z : ℝ) : ℝ :=
  (√(d : ℝ) / ballSqStd d δ U) * (coordSqDist (U j) z - coordMean δ (U j))

theorem stdCoordRV_def (d : ℕ) (δ : ℝ) (U : EuclideanSpace ℝ (Fin d))
    (j : Fin d) (z : ℝ) :
    stdCoordRV d δ U j z =
      (√(d : ℝ) / ballSqStd d δ U) * (coordSqDist (U j) z - coordMean δ (U j)) := by
  rfl

/-- Characteristic function rescaling identity for `stdCoordRV d δ U j` (`1 ≤ d`). -/
theorem charFun_stdCoordRV_eq {d : ℕ} (hd : 1 ≤ d) (δ : ℝ) (U : EuclideanSpace ℝ (Fin d))
    (j : Fin d) (ξ : ℝ) :
    charFun ((coordUniformMeasure δ).map (stdCoordRV d δ U j)) (ξ / √(d : ℝ)) =
      charFun ((coordUniformMeasure δ).map fun z ↦ coordSqDist (U j) z - coordMean δ (U j))
        (ξ / ballSqStd d δ U) := by
  have hsq_ne : √(d : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)).ne'
  have hc (t : ℝ) : Continuous (fun y : ℝ ↦ Complex.exp ((t : ℂ) * (y : ℂ) * Complex.I)) :=
    by fun_prop
  have hm1 : Measurable (fun z : ℝ ↦ coordSqDist (U j) z - coordMean δ (U j)) :=
    (measurable_coordSqDist (U j)).sub measurable_const
  have hm2 : Measurable (stdCoordRV d δ U j) := by
    rw [funext (stdCoordRV_def d δ U j)]; exact hm1.const_mul _
  rw [charFun_apply_real, charFun_apply_real,
    integral_map hm2.aemeasurable (hc _).aestronglyMeasurable,
    integral_map hm1.aemeasurable (hc _).aestronglyMeasurable]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  dsimp only; rw [stdCoordRV_def]; congr 1
  have hreal : (ξ / √(d : ℝ)) * ((√(d : ℝ) / ballSqStd d δ U) *
      (coordSqDist (U j) z - coordMean δ (U j))) =
      (ξ / ballSqStd d δ U) * (coordSqDist (U j) z - coordMean δ (U j)) := by
    field_simp [hsq_ne]
  rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, hreal]

/-- `ℓ`-th cumulant summand `(√d)^{-(ℓ + 1)} * (λ_{ℓ + 3} / (ℓ + 3)!) * (i ξ)^{ℓ + 3}` in Petrov's
characteristic-function exponent. -/
noncomputable def petrovExpArg (d : ℕ) (δ : ℝ) (U : EuclideanSpace ℝ (Fin d))
    (ℓ : ℕ) (ξ : ℝ) : ℂ :=
  (((√(d : ℝ))⁻¹ ^ (ℓ + 1) : ℝ) : ℂ) *
    (((petrovStdCumulant d δ U (ℓ + 3) / ((ℓ + 3).factorial : ℝ) : ℝ) : ℂ) *
      (Complex.I * (ξ : ℂ)) ^ (ℓ + 3))

theorem petrovExpArg_def (d : ℕ) (δ : ℝ) (U : EuclideanSpace ℝ (Fin d))
    (ℓ : ℕ) (ξ : ℝ) :
    petrovExpArg d δ U ℓ ξ =
      (((√(d : ℝ))⁻¹ ^ (ℓ + 1) : ℝ) : ℂ) *
        (((petrovStdCumulant d δ U (ℓ + 3) / ((ℓ + 3).factorial : ℝ) : ℝ) : ℂ) *
          (Complex.I * (ξ : ℂ)) ^ (ℓ + 3)) := by
  rfl

/-- Sum of coordinate cumulant polynomials across `j : Fin d` expressed via `-ξ ^ 2 / 2` and
`petrovExpArg d δ U ℓ ξ` (`1 ≤ d`, `0 < δ`). -/
theorem sum_cumulantExpPoly_stdCoordRV {d : ℕ} (hd : 1 ≤ d) {δ : ℝ} (hδ : 0 < δ)
    (U : EuclideanSpace ℝ (Fin d)) (K : ℕ) (ξ : ℝ) :
    ∑ j : Fin d, cumulantExpPoly (K + 2)
        (fun r ↦ cumulant (stdCoordRV d δ U j) r (coordUniformMeasure δ)) (ξ / √(d : ℝ)) =
      -((ξ : ℂ) ^ 2 / 2) + ∑ ℓ : Fin K, petrovExpArg d δ U ℓ.1 ξ := by
  have := TauCeti.Probability.isProbabilityMeasure_uniformMeasure
    (by linarith : (1 / 2 - δ / 2 : ℝ) < 1 / 2 + δ / 2)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hsq_ne : √(d : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hd_pos).ne'
  have hsub_int (j : Fin d) :
      0 ∈ interior (integrableExpSet (fun z ↦ coordSqDist (U j) z - coordMean δ (U j))
        (coordUniformMeasure δ)) := by
    simpa only [sub_eq_add_neg] using zero_mem_interior_integrableExpSet_add_const
      (zero_mem_interior_integrableExpSet_coordSqDist δ (U j)) (-coordMean δ (U j))
  have hW_int (j : Fin d) :
      0 ∈ interior (integrableExpSet (stdCoordRV d δ U j) (coordUniformMeasure δ)) := by
    rw [funext (stdCoordRV_def d δ U j)]
    exact zero_mem_interior_integrableExpSet_const_mul (hsub_int j) _
  have hκ1 (j : Fin d) : cumulant (stdCoordRV d δ U j) 1 (coordUniformMeasure δ) = 0 := by
    rw [cumulant_one_eq_integral (hW_int j)]
    simp_rw [stdCoordRV_def]
    rw [integral_const_mul, integral_sub ((integrable_pow_of_zero_mem_interior_integrableExpSet
      (zero_mem_interior_integrableExpSet_coordSqDist δ (U j)) 1).congr
        (Filter.Eventually.of_forall fun _ ↦ pow_one _)) (integrable_const _),
      integral_const, probReal_univ, one_smul, ← coordMean_def, sub_self, mul_zero]
  have hκ_ge2 (j : Fin d) {m : ℕ} (hm : 2 ≤ m) :
      cumulant (stdCoordRV d δ U j) m (coordUniformMeasure δ) =
        (√(d : ℝ) / ballSqStd d δ U) ^ m * coordCumulant δ (U j) m := by
    rw [funext (stdCoordRV_def d δ U j), cumulant_const_mul (hsub_int j) _ m,
      cumulant_sub_const_of_two_le (zero_mem_interior_integrableExpSet_coordSqDist δ (U j)) _ hm,
      coordCumulant_def]
  simp_rw [cumulantExpPoly_def, petrovExpArg_def]
  rw [Finset.sum_comm]
  have hIcc : Finset.Icc 1 (K + 2) = insert 1 (insert 2 (Finset.Icc 3 (K + 2))) := by
    ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
  have hm1 : ∑ j : Fin d,
      ((cumulant (stdCoordRV d δ U j) 1 (coordUniformMeasure δ) /
          ((1 : ℕ).factorial : ℝ) : ℝ) : ℂ) *
        (Complex.I * ((ξ / √(d : ℝ) : ℝ) : ℂ)) ^ 1 = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by rw [hκ1 j, zero_div, Complex.ofReal_zero, zero_mul]
  have hm2 : ∑ j : Fin d,
      ((cumulant (stdCoordRV d δ U j) 2 (coordUniformMeasure δ) /
          ((2 : ℕ).factorial : ℝ) : ℝ) : ℂ) *
        (Complex.I * ((ξ / √(d : ℝ) : ℝ) : ℂ)) ^ 2 = -((ξ : ℂ) ^ 2 / 2) := by
    have hsum2 : ∑ j : Fin d, cumulant (stdCoordRV d δ U j) 2 (coordUniformMeasure δ) = d := by
      simp_rw [hκ_ge2 _ le_rfl, coordCumulant_two_eq hδ, ← Finset.mul_sum, ← ballSqVar_eq_sum d hδ,
        div_pow, Real.sq_sqrt hd_pos.le, ballSqStd_sq]
      exact div_mul_cancel₀ (d : ℝ) (ballSqVar_pos hd hδ U).ne'
    rw [← Finset.sum_mul, ← Complex.ofReal_sum, ← Finset.sum_div, hsum2, Nat.factorial_two]
    have hsq_c : ((√(d : ℝ) : ℂ)) ^ 2 = (d : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt hd_pos.le, Complex.ofReal_natCast]
    have hd_c : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast; rw [mul_pow, Complex.I_sq, div_pow, hsq_c]; field_simp [hd_c]
  rw [hm1, zero_add, hm2]
  congr 1
  refine Finset.sum_bij (fun m hm ↦ ⟨m - 3, by have := Finset.mem_Icc.mp hm; omega⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun m₁ hm₁ m₂ hm₂ h ↦ by
      have hv := congrArg Fin.val h; dsimp at hv
      have := Finset.mem_Icc.mp hm₁; have := Finset.mem_Icc.mp hm₂; omega)
    (fun ℓ _ ↦ ⟨ℓ.1 + 3, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by ext; dsimp; omega⟩)
    fun m hm ↦ ?_
  have hm3 : 3 ≤ m := (Finset.mem_Icc.mp hm).1
  have hsub3 : m - 3 + 3 = m := by omega
  have hsub1 : m - 3 + 1 = m - 2 := by omega
  dsimp only
  rw [hsub3, hsub1, ← Finset.sum_mul, ← Complex.ofReal_sum, ← Finset.sum_div]
  simp_rw [hκ_ge2 _ (by omega : 2 ≤ m), ← Finset.mul_sum]
  have hreal_id :
      ((√(d : ℝ) / ballSqStd d δ U) ^ m * ∑ j : Fin d, coordCumulant δ (U j) m) /
          (m.factorial : ℝ) * (1 / √(d : ℝ)) ^ m =
        (√(d : ℝ))⁻¹ ^ (m - 2) *
          (petrovStdCumulant d δ U m / (m.factorial : ℝ)) := by
    rw [petrovStdCumulant_def]
    have hrpow : (d : ℝ) ^ (((m : ℝ) - 2) / 2) = (√(d : ℝ)) ^ (m - 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hd_pos.le,
        Nat.cast_sub (by omega : 2 ≤ m)]
      congr 1; push_cast; ring
    rw [hrpow, div_pow, one_div, inv_pow]
    have cancel1 : (√(d : ℝ)) ^ m * ((√(d : ℝ)) ^ m)⁻¹ = 1 :=
      mul_inv_cancel₀ (pow_ne_zero m hsq_ne)
    have cancel2 : ((√(d : ℝ))⁻¹) ^ (m - 2) * (√(d : ℝ)) ^ (m - 2) = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ hsq_ne, one_pow]
    calc ((√(d : ℝ)) ^ m / (ballSqStd d δ U) ^ m * ∑ j : Fin d, coordCumulant δ (U j) m) /
            (m.factorial : ℝ) * ((√(d : ℝ)) ^ m)⁻¹
        = ((√(d : ℝ)) ^ m * ((√(d : ℝ)) ^ m)⁻¹) *
            ((∑ j : Fin d, coordCumulant δ (U j) m) /
              ((ballSqStd d δ U) ^ m * (m.factorial : ℝ))) := by ring
      _ = (((√(d : ℝ))⁻¹) ^ (m - 2) * (√(d : ℝ)) ^ (m - 2)) *
            ((∑ j : Fin d, coordCumulant δ (U j) m) /
              ((ballSqStd d δ U) ^ m * (m.factorial : ℝ))) := by rw [cancel1, cancel2]
      _ = _ := by ring
  have hpow_split : (Complex.I * ((ξ / √(d : ℝ) : ℝ) : ℂ)) ^ m =
      (((1 / √(d : ℝ)) ^ m : ℝ) : ℂ) * (Complex.I * (ξ : ℂ)) ^ m := by
    push_cast; rw [← mul_pow]; congr 1; ring
  rw [hpow_split, ← mul_assoc, ← Complex.ofReal_mul, hreal_id, Complex.ofReal_mul, mul_assoc]

/-- Zone-1 exponential-to-polynomial expansion remainder: on `|ξ| ≤ d ^ (1 / 6)`, expanding
`∏_{ℓ < K} exp(petrovExpArg d δ U ℓ ξ)` into `1 + ∑_{ν=1}^K d^{-ν/2} petrovFourierTerm d δ U ν ξ`
incurs uniform error `O(|ξ| e^{-ξ^2 / 4} d^{-(K + 1) / 2})`. -/
theorem exists_norm_prod_cexp_sub_petrovFourier_le (K : ℕ) {δ : ℝ} (hδ : 0 < δ)
    {M : ℝ} (hM : 0 ≤ M) :
    ∃ C_exp : ℝ, 0 ≤ C_exp ∧
      ∀ d : ℕ, 1 ≤ d → ∀ U : EuclideanSpace ℝ (Fin d),
        (∀ j : Fin d, |U j - 1 / 2| ≤ M) →
        ∀ ξ : ℝ, |ξ| ≤ (d : ℝ) ^ (1 / 6 : ℝ) →
          ‖Complex.exp (-((ξ : ℂ) ^ 2 / 2)) *
              (∏ ℓ : Fin K, Complex.exp (petrovExpArg d δ U ℓ.1 ξ)) -
            Complex.exp (-((ξ : ℂ) ^ 2 / 2)) *
              (1 + ∑ ν ∈ Finset.Icc 1 K,
                ((1 / (d : ℝ) ^ ((ν : ℝ) / 2) : ℝ) : ℂ) * petrovFourierTerm d δ U ν ξ)‖ ≤
            C_exp * |ξ| * Real.exp (-(ξ ^ 2 / 4)) /
              (d : ℝ) ^ (((K + 1 : ℕ) : ℝ) / 2) := by
  choose C_lam hC_lam_nn hC_lam using fun m : ℕ ↦ exists_petrovStdCumulant_uniform_bound hδ hM m
  let L : ℝ := 1 + ∑ ℓ : Fin K, C_lam (ℓ.1 + 3) / ((ℓ.1 + 3).factorial : ℝ)
  have hL_pos : 0 < L := add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun ℓ _ ↦ div_nonneg (hC_lam_nn _) (Nat.cast_nonneg _))
  let W (x : Fin K → Fin (K + 1)) : ℕ := ∑ ℓ : Fin K, (ℓ.1 + 1) * (x ℓ).1
  let Ndeg (x : Fin K → Fin (K + 1)) : ℕ := ∑ ℓ : Fin K, (ℓ.1 + 3) * (x ℓ).1
  let S_gt : Finset (Fin K → Fin (K + 1)) := Finset.univ.filter (fun x ↦ ¬ W x ≤ K)
  let C_trunc : ℝ := (K : ℝ) * (Real.exp L) ^ K * L ^ (K + 1) *
    max 1 (((3 * K + 2).factorial : ℝ) / (1 / 4 : ℝ) ^ (3 * K + 2))
  let C_high : ℝ := ∑ x ∈ S_gt, L ^ (∑ ℓ : Fin K, (x ℓ).1) *
    max 1 (((Ndeg x - 1).factorial : ℝ) / (1 / 4 : ℝ) ^ (Ndeg x - 1))
  refine ⟨C_trunc + C_high, add_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ ↦ by positivity), fun d hd U hU ξ hξ ↦ ?_⟩
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
  let u : ℝ := (√(d : ℝ))⁻¹
  have hu_pos : 0 < u := inv_pos.mpr (Real.sqrt_pos.mpr hd_pos)
  have hu_le1 : u ≤ 1 :=
    inv_le_one_of_one_le₀ (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hd1)
  have hu_pow (n : ℕ) : u ^ n = 1 / (d : ℝ) ^ ((n : ℝ) / 2) := by
    dsimp [u]
    rw [inv_pow, one_div, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hd_pos.le]
    congr 2; ring
  have hu_xi3 : u * |ξ| ^ 3 ≤ 1 := by
    have h3 : |ξ| ^ 3 ≤ √(d : ℝ) := by
      refine (pow_le_pow_left₀ (abs_nonneg ξ) hξ 3).trans_eq ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul hd_pos.le, Real.sqrt_eq_rpow]
      congr 1; norm_num
    exact (mul_le_mul_of_nonneg_left h3 hu_pos.le).trans_eq
      (inv_mul_cancel₀ (Real.sqrt_pos.mpr hd_pos).ne')
  have hu_xi : u * |ξ| ≤ 1 := by
    rcases le_or_gt |ξ| 1 with hle | hgt
    · exact (mul_le_mul hu_le1 hle (abs_nonneg ξ) zero_le_one).trans_eq (one_mul 1)
    · have h13 : |ξ| ≤ |ξ| ^ 3 := by nlinarith [sq_nonneg |ξ|]
      exact (mul_le_mul_of_nonneg_left h13 hu_pos.le).trans hu_xi3
  let z (ℓ : Fin K) : ℂ := petrovExpArg d δ U ℓ.1 ξ
  have hz_coeff (ℓ : Fin K) :
      |petrovStdCumulant d δ U (ℓ.1 + 3)| / ((ℓ.1 + 3).factorial : ℝ) ≤ L := by
    have hle : |petrovStdCumulant d δ U (ℓ.1 + 3)| / ((ℓ.1 + 3).factorial : ℝ) ≤
        C_lam (ℓ.1 + 3) / ((ℓ.1 + 3).factorial : ℝ) :=
      div_le_div_of_nonneg_right (hC_lam (ℓ.1 + 3) d hd U hU) (Nat.cast_nonneg _)
    have hsum_le := Finset.single_le_sum
      (f := fun j : Fin K ↦ C_lam (j.1 + 3) / ((j.1 + 3).factorial : ℝ))
      (fun j _ ↦ div_nonneg (hC_lam_nn _) (Nat.cast_nonneg _)) (Finset.mem_univ ℓ)
    exact hle.trans (hsum_le.trans (by dsimp [L]; linarith))
  have hz_norm_raw (ℓ : Fin K) : ‖z ℓ‖ ≤ L * u ^ (ℓ.1 + 1) * |ξ| ^ (ℓ.1 + 3) := by
    dsimp [z]; rw [petrovExpArg_def]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hu_pos.le _),
      Complex.norm_real, Real.norm_eq_abs, abs_div, Nat.abs_cast, norm_pow, norm_mul,
      Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, ← mul_assoc,
      mul_comm (u ^ (ℓ.1 + 1))]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hz_coeff ℓ) (pow_nonneg hu_pos.le _)) (by positivity)
  have hz_norm_u3 (ℓ : Fin K) : ‖z ℓ‖ ≤ L * u * |ξ| ^ 3 := by
    refine (hz_norm_raw ℓ).trans ?_
    have hpow : u ^ (ℓ.1 + 1) * |ξ| ^ (ℓ.1 + 3) = (u * |ξ| ^ 3) * (u * |ξ|) ^ ℓ.1 := by
      rw [pow_succ', show ℓ.1 + 3 = 3 + ℓ.1 by omega, pow_add, mul_pow]; ring
    rw [mul_assoc L, hpow, mul_assoc L]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_of_le_one_right (by positivity)
        (pow_le_one₀ (by positivity) hu_xi)).trans_eq (by ring)) hL_pos.le
  have hz_norm_L (ℓ : Fin K) : ‖z ℓ‖ ≤ L :=
    (hz_norm_u3 ℓ).trans ((by rw [mul_assoc]; exact mul_le_of_le_one_right hL_pos.le hu_xi3))
  let P (ℓ : Fin K) : ℂ := ∑ k ∈ Finset.range (K + 1), (z ℓ) ^ k / (k.factorial : ℂ)
  have hP_fin (ℓ : Fin K) : P ℓ = ∑ j : Fin (K + 1), (z ℓ) ^ j.1 / (j.1.factorial : ℂ) :=
    Finset.sum_bij (fun k hk ↦ ⟨k, Finset.mem_range.mp hk⟩) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ congrArg Fin.val h) (fun j _ ↦ ⟨j.1, Finset.mem_range.mpr j.2, rfl⟩)
      (fun _ _ ↦ rfl)
  have htrunc_prod :
      ‖(∏ ℓ : Fin K, Complex.exp (z ℓ)) - ∏ ℓ : Fin K, P ℓ‖ ≤
        (K : ℝ) * (Real.exp L) ^ K * L ^ (K + 1) * u ^ (K + 1) * |ξ| ^ (3 * (K + 1)) := by
    have hM_cexp (ℓ : Fin K) (_ : ℓ ∈ Finset.univ) : ‖Complex.exp (z ℓ)‖ ≤ Real.exp L := by
      rw [Complex.norm_exp]; exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans (hz_norm_L ℓ))
    have hM_P (ℓ : Fin K) (_ : ℓ ∈ Finset.univ) : ‖P ℓ‖ ≤ Real.exp L := by
      refine (norm_sum_le _ _).trans (((Finset.sum_le_sum fun k _ ↦ ?_).trans
        (Real.sum_le_exp_of_nonneg (norm_nonneg (z ℓ)) (K + 1))).trans
        (Real.exp_le_exp.mpr (hz_norm_L ℓ)))
      rw [norm_div, norm_pow, Complex.norm_natCast]
    have hterm_trunc (ℓ : Fin K) :
        (∏ j ∈ Finset.univ.erase ℓ, Real.exp L) * ‖Complex.exp (z ℓ) - P ℓ‖ ≤
          (Real.exp L) ^ K * L ^ (K + 1) * u ^ (K + 1) * |ξ| ^ (3 * (K + 1)) := by
      have herase : ∏ j ∈ Finset.univ.erase ℓ, Real.exp L ≤ (Real.exp L) ^ (K - 1) := by
        rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ ℓ), Finset.card_fin]
      have hdiff : ‖Complex.exp (z ℓ) - P ℓ‖ ≤
          L ^ (K + 1) * u ^ (K + 1) * |ξ| ^ (3 * (K + 1)) * Real.exp L := by
        refine (Complex.norm_exp_sub_sum_le_norm_mul_exp (z ℓ) (K + 1)).trans ?_
        have hp : ‖z ℓ‖ ^ (K + 1) ≤ (L * u * |ξ| ^ 3) ^ (K + 1) :=
          pow_le_pow_left₀ (norm_nonneg _) (hz_norm_u3 ℓ) (K + 1)
        exact (mul_le_mul hp (Real.exp_le_exp.mpr (hz_norm_L ℓ))
          (Real.exp_nonneg _) (by positivity)).trans_eq (by ring)
      refine (mul_le_mul herase hdiff (norm_nonneg _) (by positivity)).trans_eq ?_
      have hK1 : 1 ≤ K := by have := ℓ.2; omega
      calc (Real.exp L) ^ (K - 1) *
              (L ^ (K + 1) * u ^ (K + 1) * |ξ| ^ (3 * (K + 1)) * Real.exp L)
          = ((Real.exp L) ^ (K - 1) * Real.exp L) *
              L ^ (K + 1) * u ^ (K + 1) * |ξ| ^ (3 * (K + 1)) := by ring
        _ = (Real.exp L) ^ K * L ^ (K + 1) * u ^ (K + 1) * |ξ| ^ (3 * (K + 1)) := by
          rw [← pow_succ, Nat.sub_add_cancel hK1]
    refine (norm_prod_sub_prod_le_sum_erase Finset.univ hM_cexp hM_P).trans
      ((Finset.sum_le_sum fun ℓ _ ↦ hterm_trunc ℓ).trans_eq ?_)
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
  let term (x : Fin K → Fin (K + 1)) : ℂ :=
    ∏ ℓ : Fin K, (z ℓ) ^ (x ℓ).1 / ((x ℓ).1.factorial : ℂ)
  have hexpand : ∏ ℓ : Fin K, P ℓ =
      (1 + ∑ ν ∈ Finset.Icc 1 K,
        ((1 / (d : ℝ) ^ ((ν : ℝ) / 2) : ℝ) : ℂ) * petrovFourierTerm d δ U ν ξ) +
      ∑ x ∈ S_gt, term x := by
    simp_rw [hP_fin]
    rw [Fintype.prod_sum, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x ↦ W x ≤ K)]
    congr 1
    let S_le := Finset.univ.filter (fun x : Fin K → Fin (K + 1) ↦ W x ≤ K)
    have hmaps : ∀ x ∈ S_le, W x ∈ Finset.range (K + 1) := fun x hx ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hx).2)
    rw [← Finset.sum_fiberwise_of_maps_to hmaps term,
      show Finset.range (K + 1) = insert 0 (Finset.Icc 1 K) by
        ext ν; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega,
      Finset.sum_insert (by simp)]
    congr 1
    · have hzero_set : S_le.filter (fun x ↦ W x = 0) = {fun _ ↦ 0} := by
        ext x; simp only [S_le, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨_, hx0⟩
          ext ℓ
          have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Nat.zero_le _)).mp hx0 ℓ
            (Finset.mem_univ ℓ)
          change (ℓ.1 + 1) * (x ℓ).1 = 0 at h0
          rcases mul_eq_zero.mp h0 with hbad | hxℓ
          · omega
          · simpa using hxℓ
        · rintro rfl
          have hW0 : W (fun _ ↦ 0) = 0 := Finset.sum_eq_zero fun _ _ ↦ Nat.mul_zero _
          exact ⟨hW0.symm ▸ Nat.zero_le K, hW0⟩
      rw [hzero_set, Finset.sum_singleton]
      exact Finset.prod_eq_one fun ℓ _ ↦ by simp
    · refine Finset.sum_congr rfl fun ν hν ↦ ?_
      obtain ⟨hν1, hνK⟩ := Finset.mem_Icc.mp hν
      rw [petrovFourierTerm_def, Finset.mul_sum, ← hu_pow ν]
      symm
      have hk_lt {k : Fin ν → ℕ} (hk : k ∈ petrovPartitionSet ν) (m : Fin ν) : k m < K + 1 := by
        have hsum := mem_petrovPartitionSet.mp hk
        have hle := Finset.single_le_sum (f := fun j : Fin ν ↦ (j.1 + 1) * k j)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ m)
        have : 1 * k m ≤ (m.1 + 1) * k m := Nat.mul_le_mul_right (k m) (Nat.succ_pos m.1)
        omega
      let emb (k : Fin ν → ℕ) (hk : k ∈ petrovPartitionSet ν) : Fin K → Fin (K + 1) :=
        fun ℓ ↦ if h : ℓ.1 < ν then ⟨k ⟨ℓ.1, h⟩, hk_lt hk ⟨ℓ.1, h⟩⟩ else ⟨0, Nat.succ_pos K⟩
      have emb_val {k : Fin ν → ℕ} (hk : k ∈ petrovPartitionSet ν) (ℓ : Fin K) :
          (emb k hk ℓ).1 = if h : ℓ.1 < ν then k ⟨ℓ.1, h⟩ else 0 := by
        dsimp [emb]; split_ifs <;> rfl
      have hW_emb {k : Fin ν → ℕ} (hk : k ∈ petrovPartitionSet ν) : W (emb k hk) = ν := by
        dsimp [W]; simp_rw [emb_val hk]
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun ℓ : Fin K ↦ ℓ.1 < ν)]
        have h1 : ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin K ↦ ℓ.1 < ν),
            (ℓ.1 + 1) * (if h : ℓ.1 < ν then k ⟨ℓ.1, h⟩ else 0) =
            ∑ m : Fin ν, (m.1 + 1) * k m :=
          Finset.sum_bij (fun ℓ hℓ ↦ ⟨ℓ.1, (Finset.mem_filter.mp hℓ).2⟩)
            (fun _ _ ↦ Finset.mem_univ _)
            (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
            (fun m _ ↦ ⟨⟨m.1, m.2.trans_le hνK⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, m.2⟩, rfl⟩)
            fun ℓ hℓ ↦ by have hl := (Finset.mem_filter.mp hℓ).2; simp [hl]
        have h2 : ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin K ↦ ¬ ℓ.1 < ν),
            (ℓ.1 + 1) * (if h : ℓ.1 < ν then k ⟨ℓ.1, h⟩ else 0) = 0 :=
          Finset.sum_eq_zero fun ℓ hℓ ↦ by have hn := (Finset.mem_filter.mp hℓ).2; simp [hn]
        rw [h1, h2, add_zero, mem_petrovPartitionSet.mp hk]
      refine Finset.sum_bij emb
        (fun k hk ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hW_emb hk).trans_le hνK⟩, hW_emb hk⟩)
        (fun k₁ hk₁ k₂ hk₂ h ↦ funext fun m ↦ by
          have hm := congrArg (fun f ↦ (f ⟨m.1, m.2.trans_le hνK⟩).1) h
          simpa [emb_val hk₁, emb_val hk₂, m.2] using hm)
        (fun x hx ↦ ?_) (fun k hk ↦ ?_)
      · have hxW : W x = ν := (Finset.mem_filter.mp hx).2
        have hx_out (ℓ : Fin K) (hn : ¬ ℓ.1 < ν) : (x ℓ).1 = 0 := by
          by_contra hne
          have hge1 : 1 ≤ (x ℓ).1 := Nat.pos_of_ne_zero hne
          have hle := Finset.single_le_sum (f := fun j : Fin K ↦ (j.1 + 1) * (x j).1)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ ℓ)
          have hmul : ν + 1 ≤ (ℓ.1 + 1) * (x ℓ).1 :=
            (by omega : ν + 1 ≤ (ℓ.1 + 1) * 1).trans (Nat.mul_le_mul_left _ hge1)
          change _ ≤ W x at hle; omega
        let k : Fin ν → ℕ := fun m ↦ (x ⟨m.1, m.2.trans_le hνK⟩).1
        have hk_mem : k ∈ petrovPartitionSet ν := by
          rw [mem_petrovPartitionSet]
          refine (?_ : ∑ m : Fin ν, (m.1 + 1) * k m = W x).trans hxW
          dsimp [W]
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun ℓ : Fin K ↦ ℓ.1 < ν)]
          have h2 : ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin K ↦ ¬ ℓ.1 < ν),
              (ℓ.1 + 1) * (x ℓ).1 = 0 :=
            Finset.sum_eq_zero fun ℓ hℓ ↦ by rw [hx_out ℓ (Finset.mem_filter.mp hℓ).2, mul_zero]
          rw [h2, add_zero]
          exact Finset.sum_bij (fun m _ ↦ ⟨m.1, m.2.trans_le hνK⟩)
            (fun m _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, m.2⟩)
            (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
            (fun ℓ hℓ ↦ ⟨⟨ℓ.1, (Finset.mem_filter.mp hℓ).2⟩, Finset.mem_univ _, rfl⟩)
            (fun _ _ ↦ rfl)
        refine ⟨k, hk_mem, funext fun ℓ ↦ Fin.ext ?_⟩
        rw [emb_val hk_mem]
        split_ifs with h
        · rfl
        · exact (hx_out ℓ h).symm
      · dsimp only [term]
        simp_rw [emb_val hk]
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun ℓ : Fin K ↦ ℓ.1 < ν)]
        have hp2 : ∏ ℓ ∈ Finset.univ.filter (fun ℓ : Fin K ↦ ¬ ℓ.1 < ν),
            (z ℓ) ^ (if h : ℓ.1 < ν then k ⟨ℓ.1, h⟩ else 0) /
              ((if h : ℓ.1 < ν then k ⟨ℓ.1, h⟩ else 0).factorial : ℂ) = 1 :=
          Finset.prod_eq_one fun ℓ hℓ ↦ by have hn := (Finset.mem_filter.mp hℓ).2; simp [hn]
        have hp1 : ∏ ℓ ∈ Finset.univ.filter (fun ℓ : Fin K ↦ ℓ.1 < ν),
            (z ℓ) ^ (if h : ℓ.1 < ν then k ⟨ℓ.1, h⟩ else 0) /
              ((if h : ℓ.1 < ν then k ⟨ℓ.1, h⟩ else 0).factorial : ℂ) =
            ∏ m : Fin ν,
              ((u ^ ((m.1 + 1) * k m) : ℝ) : ℂ) *
                ((1 / ((k m).factorial : ℝ) : ℂ) *
                  ((petrovStdCumulant d δ U (m.1 + 3) / ((m.1 + 3).factorial : ℝ) : ℂ) *
                    (Complex.I * (ξ : ℂ)) ^ (m.1 + 3)) ^ k m) :=
          Finset.prod_bij (fun ℓ hℓ ↦ ⟨ℓ.1, (Finset.mem_filter.mp hℓ).2⟩)
            (fun _ _ ↦ Finset.mem_univ _)
            (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
            (fun m _ ↦ ⟨⟨m.1, m.2.trans_le hνK⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, m.2⟩, rfl⟩)
            fun ℓ hℓ ↦ by
              have hl := (Finset.mem_filter.mp hℓ).2
              simp only [hl, dite_true]
              dsimp only [z]
              rw [petrovExpArg_def]
              change (((u ^ (ℓ.1 + 1) : ℝ) : ℂ) *
                (((petrovStdCumulant d δ U (ℓ.1 + 3) / ((ℓ.1 + 3).factorial : ℝ) : ℝ) : ℂ) *
                  (Complex.I * (ξ : ℂ)) ^ (ℓ.1 + 3))) ^ k ⟨ℓ.1, hl⟩ /
                ((k ⟨ℓ.1, hl⟩).factorial : ℂ) = _
              rw [mul_pow, ← Complex.ofReal_pow, ← pow_mul, Complex.ofReal_div,
                Complex.ofReal_natCast, ← Complex.ofReal_natCast (k ⟨ℓ.1, hl⟩).factorial]
              ring
        have hprod_split :
            (∏ m : Fin ν,
              ((u ^ ((m.1 + 1) * k m) : ℝ) : ℂ) *
                ((1 / ((k m).factorial : ℝ) : ℂ) *
                  ((petrovStdCumulant d δ U (m.1 + 3) / ((m.1 + 3).factorial : ℝ) : ℂ) *
                    (Complex.I * (ξ : ℂ)) ^ (m.1 + 3)) ^ k m)) =
            ((u ^ ν : ℝ) : ℂ) *
              ∏ m : Fin ν,
                (1 / ((k m).factorial : ℝ) : ℂ) *
                  ((petrovStdCumulant d δ U (m.1 + 3) / ((m.1 + 3).factorial : ℝ) : ℂ) *
                    (Complex.I * (ξ : ℂ)) ^ (m.1 + 3)) ^ k m := by
          rw [Finset.prod_mul_distrib, ← Complex.ofReal_prod, Finset.prod_pow_eq_pow_sum,
            mem_petrovPartitionSet.mp hk]
        rw [hp2, mul_one, hp1, hprod_split]
  have hexp_split : Real.exp (-(ξ ^ 2 / 2)) =
      Real.exp (-(1 / 4 : ℝ) * ξ ^ 2) * Real.exp (-(ξ ^ 2 / 4)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hhigh_le :
      Real.exp (-(1 / 4 : ℝ) * ξ ^ 2) * ‖∑ x ∈ S_gt, term x‖ ≤
        C_high * |ξ| * u ^ (K + 1) := by
    dsimp only [C_high]
    rw [Finset.sum_mul, Finset.sum_mul]
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Real.exp_nonneg _)).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x hx ↦ ?_
    have hWx : K + 1 ≤ W x := Nat.lt_of_not_ge (Finset.mem_filter.mp hx).2
    have hNx1 : 1 ≤ Ndeg x := by
      have hWN : W x ≤ Ndeg x := Finset.sum_le_sum fun ℓ _ ↦
        Nat.mul_le_mul_right (x ℓ).1 (by omega : ℓ.1 + 1 ≤ ℓ.1 + 3)
      omega
    have hterm_le : ‖term x‖ ≤ L ^ (∑ ℓ : Fin K, (x ℓ).1) * u ^ (W x) * |ξ| ^ (Ndeg x) := by
      dsimp [term]
      rw [norm_prod]
      have hprod_le : (∏ ℓ : Fin K, ‖(z ℓ) ^ (x ℓ).1 / ((x ℓ).1.factorial : ℂ)‖) ≤
          ∏ ℓ : Fin K, (L * u ^ (ℓ.1 + 1) * |ξ| ^ (ℓ.1 + 3)) ^ (x ℓ).1 := by
        gcongr with ℓ _
        rw [norm_div, norm_pow, Complex.norm_natCast]
        exact (div_le_self (by positivity)
          (Nat.one_le_cast.mpr (Nat.factorial_pos _))).trans
          (pow_le_pow_left₀ (norm_nonneg _) (hz_norm_raw ℓ) _)
      refine hprod_le.trans_eq ?_
      simp_rw [mul_pow, ← pow_mul, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
      dsimp [W, Ndeg]
    have hu_W : u ^ (W x) ≤ u ^ (K + 1) := pow_le_pow_of_le_one hu_pos.le hu_le1 hWx
    have hxi_exp : |ξ| ^ (Ndeg x) * Real.exp (-(1 / 4 : ℝ) * ξ ^ 2) ≤
        |ξ| * max 1 (((Ndeg x - 1).factorial : ℝ) / (1 / 4 : ℝ) ^ (Ndeg x - 1)) := by
      rw [show |ξ| ^ (Ndeg x) = |ξ| * |ξ| ^ (Ndeg x - 1) by
        rw [← pow_succ', Nat.sub_add_cancel hNx1], mul_assoc]
      exact mul_le_mul_of_nonneg_left (abs_pow_mul_exp_neg_le (Ndeg x - 1) (by norm_num) ξ)
        (abs_nonneg ξ)
    calc Real.exp (-(1 / 4 : ℝ) * ξ ^ 2) * ‖term x‖
        ≤ Real.exp (-(1 / 4 : ℝ) * ξ ^ 2) *
            (L ^ (∑ ℓ : Fin K, (x ℓ).1) * u ^ (W x) * |ξ| ^ (Ndeg x)) :=
          mul_le_mul_of_nonneg_left hterm_le (Real.exp_nonneg _)
      _ = L ^ (∑ ℓ : Fin K, (x ℓ).1) * u ^ (W x) *
            (|ξ| ^ (Ndeg x) * Real.exp (-(1 / 4 : ℝ) * ξ ^ 2)) := by ring
      _ ≤ L ^ (∑ ℓ : Fin K, (x ℓ).1) * u ^ (K + 1) *
            (|ξ| * max 1 (((Ndeg x - 1).factorial : ℝ) / (1 / 4 : ℝ) ^ (Ndeg x - 1))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hu_W (by positivity)) hxi_exp
            (by positivity) (by positivity)
      _ = _ := by ring
  have htrunc_exp :
      Real.exp (-(1 / 4 : ℝ) * ξ ^ 2) *
          ‖(∏ ℓ : Fin K, Complex.exp (z ℓ)) - ∏ ℓ : Fin K, P ℓ‖ ≤
        C_trunc * |ξ| * u ^ (K + 1) := by
    have hxi_exp : |ξ| ^ (3 * (K + 1)) * Real.exp (-(1 / 4 : ℝ) * ξ ^ 2) ≤
        |ξ| * max 1 (((3 * K + 2).factorial : ℝ) / (1 / 4 : ℝ) ^ (3 * K + 2)) := by
      rw [show 3 * (K + 1) = 1 + (3 * K + 2) by omega, pow_add, pow_one, mul_assoc]
      exact mul_le_mul_of_nonneg_left (abs_pow_mul_exp_neg_le (3 * K + 2) (by norm_num) ξ)
        (abs_nonneg ξ)
    calc Real.exp (-(1 / 4 : ℝ) * ξ ^ 2) *
            ‖(∏ ℓ : Fin K, Complex.exp (z ℓ)) - ∏ ℓ : Fin K, P ℓ‖
        ≤ Real.exp (-(1 / 4 : ℝ) * ξ ^ 2) *
            ((K : ℝ) * (Real.exp L) ^ K * L ^ (K + 1) * u ^ (K + 1) * |ξ| ^ (3 * (K + 1))) :=
          mul_le_mul_of_nonneg_left htrunc_prod (Real.exp_nonneg _)
      _ = ((K : ℝ) * (Real.exp L) ^ K * L ^ (K + 1) * u ^ (K + 1)) *
            (|ξ| ^ (3 * (K + 1)) * Real.exp (-(1 / 4 : ℝ) * ξ ^ 2)) := by ring
      _ ≤ ((K : ℝ) * (Real.exp L) ^ K * L ^ (K + 1) * u ^ (K + 1)) *
            (|ξ| * max 1 (((3 * K + 2).factorial : ℝ) / (1 / 4 : ℝ) ^ (3 * K + 2))) :=
          mul_le_mul_of_nonneg_left hxi_exp (by positivity)
      _ = C_trunc * |ξ| * u ^ (K + 1) := by dsimp [C_trunc]; ring
  rw [← mul_sub, norm_mul, norm_cexp_neg_sq_div_two, hexp_split,
    show (∏ ℓ : Fin K, Complex.exp (z ℓ)) - (1 + ∑ ν ∈ Finset.Icc 1 K,
        ((1 / (d : ℝ) ^ ((ν : ℝ) / 2) : ℝ) : ℂ) * petrovFourierTerm d δ U ν ξ) =
      ((∏ ℓ : Fin K, Complex.exp (z ℓ)) - ∏ ℓ : Fin K, P ℓ) + ∑ x ∈ S_gt, term x by
      rw [hexpand]; ring]
  calc Real.exp (-(1 / 4 : ℝ) * ξ ^ 2) * Real.exp (-(ξ ^ 2 / 4)) *
          ‖((∏ ℓ : Fin K, Complex.exp (z ℓ)) - ∏ ℓ : Fin K, P ℓ) + ∑ x ∈ S_gt, term x‖
      = Real.exp (-(ξ ^ 2 / 4)) * (Real.exp (-(1 / 4 : ℝ) * ξ ^ 2) *
          ‖((∏ ℓ : Fin K, Complex.exp (z ℓ)) - ∏ ℓ : Fin K, P ℓ) + ∑ x ∈ S_gt, term x‖) := by
        ring
    _ ≤ Real.exp (-(ξ ^ 2 / 4)) *
          (Real.exp (-(1 / 4 : ℝ) * ξ ^ 2) *
              ‖(∏ ℓ : Fin K, Complex.exp (z ℓ)) - ∏ ℓ : Fin K, P ℓ‖ +
            Real.exp (-(1 / 4 : ℝ) * ξ ^ 2) * ‖∑ x ∈ S_gt, term x‖) := by
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.exp_nonneg _))
          (Real.exp_nonneg _)
    _ ≤ Real.exp (-(ξ ^ 2 / 4)) *
          (C_trunc * |ξ| * u ^ (K + 1) + C_high * |ξ| * u ^ (K + 1)) :=
        mul_le_mul_of_nonneg_left (add_le_add htrunc_exp hhigh_le) (Real.exp_nonneg _)
    _ = (C_trunc + C_high) * |ξ| * Real.exp (-(ξ ^ 2 / 4)) /
          (d : ℝ) ^ (((K + 1 : ℕ) : ℝ) / 2) := by
        rw [hu_pow (K + 1)]; ring

end Papers.arxiv_2208_11542
