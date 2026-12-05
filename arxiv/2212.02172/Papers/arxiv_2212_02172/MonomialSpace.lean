module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. Chalendar, J. R. Partington,
   "Boundedness and compactness of weighted composition operators and monomial operators",
   arXiv:2212.02172, https://arxiv.org/abs/2212.02172, DOI:
   https://doi.org/10.1007/s00013-023-01909-3. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Approximation.MuntzSzasz
public import PaperLib.Analysis.Complex.HalfPlaneCarleson.Smirnov
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Monomial Space Transfer, Müntz–Szász Completeness, and Symbol Pairs

Formalizes the Hilbert-space transfer from $L^2(0, 1)$ to $\mathcal{H}^2(\mathbb{C}_+)$, the
Müntz–Szász density and operator-uniqueness remark, and the weighted-composition symbol
characterization of bounded Agler–McCarthy monomial operators in Chalendar and Partington,
*Boundedness and compactness of weighted composition operators and monomial operators*
(`arXiv:2212.02172v1`), Sections 1–2 (`main.tex` lines 118–198, 294–307) under standard Lean
axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_02172

open Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real InnerProductSpace

/-! ### 1. Monomial Elements in $L^2(0, 1)$ -/

private lemma ae_pos_unitIntervalMeasure : ∀ᵐ x : ℝ ∂unitIntervalMeasure, 0 < x := by
  have h0 : ({0} : Set ℝ)ᶜ ∈ ae unitIntervalMeasure := by
    rw [compl_mem_ae_iff, Measure.restrict_apply (measurableSet_singleton 0)]
    exact measure_mono_null Set.inter_subset_left Real.volume_singleton
  filter_upwards [ae_restrict_mem measurableSet_Icc, h0] with x hx hx0
  exact lt_of_le_of_ne hx.1 (Ne.symm hx0)

/-- For $\mathrm{Re}(p) > -1/2$, $x \mapsto x^p$ (extended by $0$ on $(-\infty, 0]$) lies in
$L^2(0, 1)$. -/
theorem memLp_monomialFun {p : ℂ} (hp : -1 / 2 < p.re) :
    MemLp (fun x : ℝ ↦ if 0 < x then (x : ℂ) ^ p else 0) 2 unitIntervalMeasure := by
  have hmeas_exp : Measurable (fun x : ℝ ↦ Complex.exp ((Real.log x : ℂ) * p)) :=
    Complex.continuous_exp.measurable.comp
      ((Complex.continuous_ofReal.measurable.comp Real.measurable_log).mul_const p)
  have hmeas_fun : Measurable (fun x : ℝ ↦ if 0 < x then (x : ℂ) ^ p else 0) := by
    have heq : (fun x : ℝ ↦ if 0 < x then (x : ℂ) ^ p else 0) =
        (Ioi (0 : ℝ)).indicator (fun x : ℝ ↦ Complex.exp ((Real.log x : ℂ) * p)) := by
      ext x; by_cases hx : 0 < x
      · simp only [hx, ↓reduceIte, mem_Ioi, indicator_of_mem,
          Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),
          Complex.ofReal_log hx.le]
      · simp [hx, mem_Ioi]
    exact heq ▸ hmeas_exp.indicator measurableSet_Ioi
  rw [memLp_two_iff_integrable_sq_norm hmeas_fun.aestronglyMeasurable]
  change IntegrableOn (fun x : ℝ ↦ ‖if 0 < x then (x : ℂ) ^ p else 0‖ ^ 2) (Icc 0 1) volume
  rw [integrableOn_Icc_iff_integrableOn_Ioc]
  refine ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
    (intervalIntegral.intervalIntegrable_rpow' (r := 2 * p.re) (by linarith))).congr_fun
    (fun x hx ↦ ?_) measurableSet_Ioc
  dsimp only
  rw [ite_eq_left_iff.mpr (absurd hx.1), Complex.norm_cpow_eq_rpow_re_of_pos hx.1,
    ← Real.rpow_natCast (x ^ p.re) 2, ← Real.rpow_mul hx.1.le, mul_comm]; norm_num

/-- Complex power $x \mapsto x^p$ in $L^2(0, 1)$ for $\mathrm{Re}(p) > -1 / 2$. -/
def monomialLp (p : ℂ) (hp : -1 / 2 < p.re) : Lp ℂ 2 unitIntervalMeasure :=
  (memLp_monomialFun hp).toLp (fun x : ℝ ↦ if 0 < x then (x : ℂ) ^ p else 0)

/-- Definitional representation of `monomialLp` via `MemLp.toLp`. -/
theorem monomialLp_def (p : ℂ) (hp : -1 / 2 < p.re) :
    monomialLp p hp =
      (memLp_monomialFun hp).toLp (fun x : ℝ ↦ if 0 < x then (x : ℂ) ^ p else 0) := by rfl

/-- Almost-everywhere evaluation of `monomialLp p hp` on `[0, 1]`. -/
theorem coeFn_monomialLp_ae (p : ℂ) (hp : -1 / 2 < p.re) :
    (monomialLp p hp : ℝ → ℂ) =ᵐ[unitIntervalMeasure]
      fun x : ℝ ↦ if 0 < x then (x : ℂ) ^ p else 0 :=
  MemLp.coeFn_toLp (memLp_monomialFun hp)

/-- Almost-everywhere evaluation of `monomialLp p hp` as `x ↦ (x : ℂ) ^ p` on `[0, 1]`. -/
theorem coeFn_monomialLp_ae_cpow (p : ℂ) (hp : -1 / 2 < p.re) :
    (monomialLp p hp : ℝ → ℂ) =ᵐ[unitIntervalMeasure] fun x : ℝ ↦ (x : ℂ) ^ p := by
  filter_upwards [coeFn_monomialLp_ae p hp, ae_pos_unitIntervalMeasure] with x hx hpos
  rw [hx, ite_eq_left_iff.mpr (absurd hpos)]

private lemma star_ofReal_cpow_of_pos {x : ℝ} (hx : 0 < x) (p : ℂ) :
    star ((x : ℂ) ^ p) = (x : ℂ) ^ star p := by
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  rw [Complex.cpow_def_of_ne_zero hx0, Complex.cpow_def_of_ne_zero hx0,
    ← Complex.ofReal_log hx.le, Complex.star_def, ← Complex.exp_conj]
  congr 1; simp [Complex.conj_ofReal]

/-- Inner product $\langle x^p, x^q \rangle = (\overline{p} + q + 1)^{-1}$ in $L^2(0, 1)$. -/
@[simp]
theorem inner_monomialLp {p q : ℂ} (hp : -1 / 2 < p.re) (hq : -1 / 2 < q.re) :
    ⟪monomialLp p hp, monomialLp q hq⟫_ℂ = (star p + q + 1)⁻¹ := by
  rw [L2.inner_def]
  have hae : (fun x : ℝ ↦ ⟪monomialLp p hp x, monomialLp q hq x⟫_ℂ) =ᵐ[unitIntervalMeasure]
      fun x : ℝ ↦ (x : ℂ) ^ (star p + q) := by
    filter_upwards [coeFn_monomialLp_ae_cpow p hp, coeFn_monomialLp_ae_cpow q hq,
      ae_pos_unitIntervalMeasure] with x hxp hxq hx
    rw [hxp, hxq, RCLike.inner_apply, ← Complex.star_def, star_ofReal_cpow_of_pos hx p, mul_comm,
      ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hx.ne')]
  have hre : -1 < (star p + q).re := by simp only [add_re, star_def, conj_re]; linarith
  have hne : star p + q + 1 ≠ 0 := fun h0 ↦ by
    have := congrArg Complex.re h0
    simp only [add_re, one_re, star_def, conj_re, zero_re] at this; linarith
  rw [integral_congr_ae hae, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one, integral_cpow (Or.inl hre),
    ofReal_one, Complex.one_cpow, ofReal_zero, Complex.zero_cpow hne, sub_zero, one_div]

/-- Squared $L^2(0, 1)$ norm $\|x^p\|^2 = (2\,\mathrm{Re}(p) + 1)^{-1}$. -/
@[simp]
theorem norm_monomialLp_sq (p : ℂ) (hp : -1 / 2 < p.re) :
    ‖monomialLp p hp‖ ^ 2 = (2 * p.re + 1)⁻¹ := by
  have h := congrArg Complex.re (inner_monomialLp hp hp)
  rw [inner_self_eq_norm_sq_to_K] at h
  have hsum : star p + p + 1 = ((2 * p.re + 1 : ℝ) : ℂ) := by
    apply Complex.ext <;> simp; ring
  rw [hsum, ← Complex.ofReal_inv, Complex.ofReal_re] at h
  simpa [sq] using h

/-- $L^2(0, 1)$ norm $\|x^p\| = (2\,\mathrm{Re}(p) + 1)^{-1/2}$. -/
theorem norm_monomialLp (p : ℂ) (hp : -1 / 2 < p.re) :
    ‖monomialLp p hp‖ = (Real.sqrt (2 * p.re + 1))⁻¹ := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_monomialLp_sq p hp, Real.sqrt_inv]

/-- Natural-exponent monomial $x \mapsto x^n$ in $L^2(0, 1)$. -/
def natMonomialLp (n : ℕ) : Lp ℂ 2 unitIntervalMeasure :=
  monomialLp (n : ℂ) (by simp; linarith)

/-- Definitional unfolding of `natMonomialLp`. -/
theorem natMonomialLp_def (n : ℕ) :
    natMonomialLp n = monomialLp (n : ℂ) (by simp; linarith) := by rfl

/-- Almost-everywhere evaluation of `natMonomialLp n` on `[0, 1]` as `x ↦ (x : ℂ) ^ n`. -/
theorem coeFn_natMonomialLp_ae (n : ℕ) :
    (natMonomialLp n : ℝ → ℂ) =ᵐ[unitIntervalMeasure] fun x : ℝ ↦ (x : ℂ) ^ n := by
  filter_upwards [coeFn_monomialLp_ae_cpow (n : ℂ) (by simp; linarith)] with x hx
  rw [natMonomialLp_def, hx, Complex.cpow_natCast]

/-- Inner product $\langle x^m, x^n \rangle = (m + n + 1)^{-1}$. -/
@[simp]
theorem inner_natMonomialLp (m n : ℕ) :
    ⟪natMonomialLp m, natMonomialLp n⟫_ℂ = ((m : ℂ) + (n : ℂ) + 1)⁻¹ := by
  simp [natMonomialLp_def]

/-- Squared $L^2(0, 1)$ norm $\|x^n\|^2 = (2n + 1)^{-1}$. -/
@[simp]
theorem norm_natMonomialLp_sq (n : ℕ) : ‖natMonomialLp n‖ ^ 2 = (2 * (n : ℝ) + 1)⁻¹ := by
  simp [natMonomialLp_def]

/-- $L^2(0, 1)$ norm $\|x^n\| = (2n + 1)^{-1/2}$. -/
theorem norm_natMonomialLp (n : ℕ) : ‖natMonomialLp n‖ = (Real.sqrt (2 * (n : ℝ) + 1))⁻¹ := by
  simpa [natMonomialLp_def] using norm_monomialLp (n : ℂ) (by simp; linarith)

/-- Ratio formula $\|c x^p\| / \|x^n\| = |c| \sqrt{(2n + 1) / (2\,\mathrm{Re}(p) + 1)}$. -/
theorem norm_smul_monomialLp_div_norm_natMonomialLp (c : ℂ) {p : ℂ} (hp : -1 / 2 < p.re) (n : ℕ) :
    ‖c • monomialLp p hp‖ / ‖natMonomialLp n‖ =
      ‖c‖ * Real.sqrt ((2 * (n : ℝ) + 1) / (2 * p.re + 1)) := by
  have hn_pos : 0 < 2 * (n : ℝ) + 1 := by positivity
  rw [norm_smul, norm_monomialLp, norm_natMonomialLp, div_inv_eq_mul, mul_assoc,
    inv_mul_eq_div, ← Real.sqrt_div hn_pos.le]

/-- Normalized natural monomial $e_n(x) = \sqrt{2n + 1}\,x^n$ in $L^2(0, 1)$. -/
def normalizedNatMonomialLp (n : ℕ) : Lp ℂ 2 unitIntervalMeasure :=
  ((Real.sqrt (2 * (n : ℝ) + 1) : ℝ) : ℂ) • natMonomialLp n

/-- Definitional formula for `normalizedNatMonomialLp`. -/
theorem normalizedNatMonomialLp_def (n : ℕ) :
    normalizedNatMonomialLp n = ((Real.sqrt (2 * (n : ℝ) + 1) : ℝ) : ℂ) • natMonomialLp n := by rfl

/-- Each normalized monomial $e_n$ has unit norm in $L^2(0, 1)$. -/
@[simp]
theorem norm_normalizedNatMonomialLp (n : ℕ) : ‖normalizedNatMonomialLp n‖ = 1 := by
  have hn_pos : 0 < Real.sqrt (2 * (n : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  rw [normalizedNatMonomialLp_def, norm_smul, Complex.norm_real, Real.norm_of_nonneg hn_pos.le,
    norm_natMonomialLp, mul_inv_cancel₀ hn_pos.ne']

/-- Inner product $\langle e_m, e_n \rangle = \sqrt{2m + 1}\sqrt{2n + 1} / (m + n + 1)$. -/
theorem inner_normalizedNatMonomialLp (m n : ℕ) :
    ⟪normalizedNatMonomialLp m, normalizedNatMonomialLp n⟫_ℂ =
      (((Real.sqrt (2 * (m : ℝ) + 1) * Real.sqrt (2 * (n : ℝ) + 1) /
        ((m : ℝ) + (n : ℝ) + 1) : ℝ)) : ℂ) := by
  rw [normalizedNatMonomialLp_def, normalizedNatMonomialLp_def, inner_smul_left, inner_smul_right,
    inner_natMonomialLp, Complex.conj_ofReal]; push_cast; ring

/-! ### 2. Unitary Change of Variables $J : L^2(0, 1) \simeqₗᵢ[ℂ] L^2(0, \infty)$ -/

/-- Exponential change of variables $(Jf)(t) = e^{-t/2} f(e^{-t})$. -/
def expChangeFun (f : ℝ → ℂ) (t : ℝ) : ℂ :=
  ((Real.exp (-t / 2) : ℝ) : ℂ) * f (Real.exp (-t))

/-- Definitional equation for `expChangeFun`. -/
theorem expChangeFun_def (f : ℝ → ℂ) :
    expChangeFun f = fun t : ℝ ↦ ((Real.exp (-t / 2) : ℝ) : ℂ) * f (Real.exp (-t)) := by rfl

/-- Evaluation formula for `expChangeFun`. -/
@[simp]
theorem expChangeFun_apply (f : ℝ → ℂ) (t : ℝ) :
    expChangeFun f t = ((Real.exp (-t / 2) : ℝ) : ℂ) * f (Real.exp (-t)) := by rfl

/-- Inverse logarithmic change of variables $(J^{-1} g)(x) = x^{-1/2} g(-\log x)$ for $x > 0$. -/
def logChangeFun (g : ℝ → ℂ) (x : ℝ) : ℂ :=
  if 0 < x then ((x ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * g (-Real.log x) else 0

/-- Definitional equation for `logChangeFun`. -/
theorem logChangeFun_def (g : ℝ → ℂ) :
    logChangeFun g =
      fun x : ℝ ↦ if 0 < x then ((x ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * g (-Real.log x) else 0 := by rfl

/-- Evaluation formula for `logChangeFun`. -/
@[simp]
theorem logChangeFun_apply (g : ℝ → ℂ) (x : ℝ) :
    logChangeFun g x =
      if 0 < x then ((x ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * g (-Real.log x) else 0 := by rfl

private lemma expChangeFun_logChangeFun (g : ℝ → ℂ) (t : ℝ) :
    expChangeFun (logChangeFun g) t = g t := by
  have hexp : 0 < Real.exp (-t) := Real.exp_pos (-t)
  simp only [expChangeFun_apply, logChangeFun_apply, ite_eq_left_iff.mpr (absurd hexp),
    Real.log_exp, neg_neg, ← mul_assoc]
  have hmul : Real.exp (-t / 2) * (Real.exp (-t)) ^ (-(1 / 2 : ℝ)) = 1 := by
    rw [Real.rpow_def_of_pos hexp, Real.log_exp, ← Real.exp_add]; ring_nf; exact Real.exp_zero
  rw [← Complex.ofReal_mul, hmul, Complex.ofReal_one, one_mul]

private lemma logChangeFun_expChangeFun_of_pos (f : ℝ → ℂ) {x : ℝ} (hx : 0 < x) :
    logChangeFun (expChangeFun f) x = f x := by
  simp only [logChangeFun_apply, ite_eq_left_iff.mpr (absurd hx), expChangeFun_apply, neg_neg,
    Real.exp_log hx, ← mul_assoc]
  have hmul : x ^ (-(1 / 2 : ℝ)) * Real.exp (Real.log x / 2) = 1 := by
    rw [Real.rpow_def_of_pos hx, ← Real.exp_add]; ring_nf; exact Real.exp_zero
  rw [← Complex.ofReal_mul, hmul, Complex.ofReal_one, one_mul]

private lemma image_exp_neg_Ioi : (fun t : ℝ ↦ Real.exp (-t)) '' Ioi (0 : ℝ) = Ioo (0 : ℝ) 1 := by
  ext x; simp only [mem_image, mem_Ioi, mem_Ioo]
  exact ⟨fun ⟨t, ht, htx⟩ ↦ htx ▸ ⟨Real.exp_pos (-t), Real.exp_lt_one_iff.mpr (by linarith)⟩,
    fun ⟨hx0, hx1⟩ ↦ ⟨-Real.log x, neg_pos.mpr (Real.log_neg hx0 hx1),
      by rw [neg_neg, Real.exp_log hx0]⟩⟩

private lemma lintegral_Ioo_eq_lintegral_Ioi_exp (g : ℝ → ℝ≥0∞) :
    ∫⁻ x in Ioo (0 : ℝ) 1, g x =
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-t)) * g (Real.exp (-t)) := by
  have hderiv : ∀ t ∈ Ioi (0 : ℝ),
      HasDerivWithinAt (fun u : ℝ ↦ Real.exp (-u)) (-Real.exp (-t)) (Ioi 0) t := fun t _ ↦
    (((hasDerivAt_neg t).exp).congr_deriv (by ring)).hasDerivWithinAt
  rw [← image_exp_neg_Ioi, MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul
    measurableSet_Ioi hderiv (Real.exp_injective.comp neg_injective).injOn g]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  rw [abs_neg, abs_of_pos (Real.exp_pos (-t))]

/-- Exact $L^2$ change-of-variables identity on $(0, 1)$:
$\int_0^1 \|f(x)\|^2\,dx = \int_0^\infty \|(Jf)(t)\|^2\,dt$. -/
theorem integral_Ioo_norm_sq_eq_integral_Ioi_expChangeFun (f : ℝ → ℂ) :
    (∫ x in Ioo (0 : ℝ) 1, ‖f x‖ ^ 2) = ∫ t in Ioi (0 : ℝ), ‖expChangeFun f t‖ ^ 2 := by
  have hderiv : ∀ t ∈ Ioi (0 : ℝ),
      HasDerivWithinAt (fun u : ℝ ↦ Real.exp (-u)) (-Real.exp (-t)) (Ioi 0) t := fun t _ ↦
    (((hasDerivAt_neg t).exp).congr_deriv (by ring)).hasDerivWithinAt
  rw [← image_exp_neg_Ioi, MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    measurableSet_Ioi hderiv (Real.exp_injective.comp neg_injective).injOn (fun x : ℝ ↦ ‖f x‖ ^ 2)]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  simp only [expChangeFun_apply, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow, smul_eq_mul, abs_neg,
    abs_of_pos (Real.exp_pos (-t))]
  rw [← Real.exp_nat_mul]; congr 2; ring

/-- Exact $L^2$ change-of-variables identity with respect to `unitIntervalMeasure`. -/
theorem integral_unitInterval_norm_sq_eq_integral_Ioi_expChangeFun (f : ℝ → ℂ) :
    (∫ x : ℝ, ‖f x‖ ^ 2 ∂unitIntervalMeasure) = ∫ t in Ioi (0 : ℝ), ‖expChangeFun f t‖ ^ 2 := by
  rw [← integral_Ioo_norm_sq_eq_integral_Ioi_expChangeFun]
  exact MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Icc.symm

private lemma quasiMeasurePreserving_exp_neg :
    MeasureTheory.QuasiMeasurePreserving (fun t : ℝ ↦ Real.exp (-t))
      (volume.restrict (Ioi (0 : ℝ))) unitIntervalMeasure := by
  have hmeas : Measurable (fun t : ℝ ↦ Real.exp (-t)) :=
    (Real.continuous_exp.comp continuous_neg).measurable
  refine ⟨hmeas.aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs_meas hs ↦ ?_⟩
  rw [Measure.map_apply hmeas hs_meas]
  have hIoo : (volume.restrict (Ioo (0 : ℝ) 1)) s = 0 := by
    rw [Measure.restrict_apply hs_meas]
    rw [Measure.restrict_apply hs_meas] at hs
    exact measure_mono_null (Set.inter_subset_inter_right s Ioo_subset_Icc_self) hs
  have hlint : ∫⁻ t in Ioi (0 : ℝ),
      ENNReal.ofReal (Real.exp (-t)) * s.indicator 1 (Real.exp (-t)) = 0 := by
    rw [← lintegral_Ioo_eq_lintegral_Ioi_exp, lintegral_indicator_one hs_meas]; exact hIoo
  have hae0 := (lintegral_eq_zero_iff
    (hmeas.ennreal_ofReal.mul ((measurable_one.indicator hs_meas).comp hmeas))).mp hlint
  have hae_notMem : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), Real.exp (-t) ∉ s := by
    filter_upwards [hae0] with t ht hts
    dsimp only [Pi.mul_apply, Function.comp_def, Pi.zero_apply] at ht
    rw [Set.indicator_of_mem hts, Pi.one_apply, mul_one] at ht
    exact ENNReal.ofReal_ne_zero_iff.mpr (Real.exp_pos (-t)) ht
  have hzero := ae_iff.mp hae_notMem
  simp only [not_not] at hzero
  exact hzero

private lemma quasiMeasurePreserving_neg_log :
    MeasureTheory.QuasiMeasurePreserving (fun x : ℝ ↦ -Real.log x)
      unitIntervalMeasure (volume.restrict (Ioi (0 : ℝ))) := by
  have hmeas : Measurable (fun x : ℝ ↦ -Real.log x) := Real.measurable_log.neg
  refine ⟨hmeas.aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs_meas hs ↦ ?_⟩
  rw [Measure.map_apply hmeas hs_meas]
  let A : Set ℝ := (fun x : ℝ ↦ -Real.log x) ⁻¹' s ∩ Ioo (0 : ℝ) 1
  have hA_meas : MeasurableSet A := (hmeas hs_meas).inter measurableSet_Ioo
  have hA_lint : ∫⁻ x in Ioo (0 : ℝ) 1, A.indicator 1 x = 0 := by
    rw [lintegral_Ioo_eq_lintegral_Ioi_exp]
    have hcongr : ∀ t ∈ Ioi (0 : ℝ),
        ENNReal.ofReal (Real.exp (-t)) * A.indicator 1 (Real.exp (-t)) =
          s.indicator (fun u ↦ ENNReal.ofReal (Real.exp (-u))) t := by
      intro t ht
      have hmem : Real.exp (-t) ∈ A ↔ t ∈ s := by
        simp only [A, mem_inter_iff, mem_preimage, Real.log_exp, neg_neg, mem_Ioo,
          Real.exp_pos (-t), Real.exp_lt_one_iff, neg_lt_zero, true_and]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, ht⟩⟩
      by_cases hts : t ∈ s
      · rw [Set.indicator_of_mem (hmem.mpr hts), Set.indicator_of_mem hts, Pi.one_apply, mul_one]
      · rw [Set.indicator_of_notMem (mt hmem.mp hts), Set.indicator_of_notMem hts, mul_zero]
    rw [setLIntegral_congr_fun measurableSet_Ioi hcongr, lintegral_indicator hs_meas,
      Measure.restrict_restrict hs_meas]
    exact setLIntegral_measure_zero _ _ (by rwa [Measure.restrict_apply hs_meas] at hs)
  have hA_vol : volume A = 0 := by
    rwa [lintegral_indicator_one hA_meas, Measure.restrict_apply hA_meas,
      Set.inter_eq_left.mpr Set.inter_subset_right] at hA_lint
  rw [Measure.restrict_apply (hmeas hs_meas)]
  refine measure_mono_null (t := A ∪ {0, 1}) (fun x ⟨hxs, hxI⟩ ↦ ?_)
    (measure_union_null hA_vol (measure_union_null Real.volume_singleton Real.volume_singleton))
  rcases eq_or_lt_of_le hxI.1 with rfl | hx0
  · exact Or.inr (Or.inl rfl)
  · rcases eq_or_lt_of_le hxI.2 with rfl | hx1
    · exact Or.inr (Or.inr rfl)
    · exact Or.inl ⟨hxs, hx0, hx1⟩

private lemma eLpNorm'_expChangeFun (f : ℝ → ℂ) :
    eLpNorm' (expChangeFun f) 2 (volume.restrict (Ioi (0 : ℝ))) =
      eLpNorm' f 2 unitIntervalMeasure := by
  rw [eLpNorm'_eq_lintegral_eNorm, eLpNorm'_eq_lintegral_eNorm]
  congr 1
  rw [MeasureTheory.setLIntegral_congr Ioo_ae_eq_Icc.symm,
    lintegral_Ioo_eq_lintegral_Ioi_exp]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  have hexp_pos : 0 ≤ Real.exp (-t / 2) := (Real.exp_pos _).le
  rw [expChangeFun_apply, eNorm_mul, ← ofReal_norm, Complex.norm_real,
    Real.norm_of_nonneg hexp_pos, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ENNReal.ofReal_rpow_of_nonneg hexp_pos (by positivity), Real.rpow_two, ← Real.exp_nat_mul]
  congr 3; ring

/-- Preserves `L²` membership and `eLpNorm` under the exponential change of variables
`expChangeFun`. -/
theorem memLp_expChangeFun {f : ℝ → ℂ} (hf : MemLp f 2 unitIntervalMeasure) :
    MemLp (expChangeFun f) 2 (volume.restrict (Ioi (0 : ℝ))) ∧
      eLpNorm (expChangeFun f) 2 (volume.restrict (Ioi (0 : ℝ))) =
        eLpNorm f 2 unitIntervalMeasure := by
  have hmeas_exp : Continuous (fun t : ℝ ↦ ((Real.exp (-t / 2) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_neg.div_const 2))
  have hmeas : AEStronglyMeasurable (expChangeFun f) (volume.restrict (Ioi (0 : ℝ))) :=
    hmeas_exp.aestronglyMeasurable.mul
      (hf.aestronglyMeasurable.comp_quasiMeasurePreserving quasiMeasurePreserving_exp_neg)
  have heq : eLpNorm (expChangeFun f) 2 (volume.restrict (Ioi (0 : ℝ))) =
      eLpNorm f 2 unitIntervalMeasure := by
    rw [eLpNorm_eq_eLpNorm' (by norm_num) ENNReal.ofNat_ne_top hmeas,
      eLpNorm_eq_eLpNorm' (by norm_num) ENNReal.ofNat_ne_top hf.aestronglyMeasurable,
      ENNReal.toReal_ofNat, eLpNorm'_expChangeFun]
  exact ⟨by rw [MemLp, heq]; exact hf, heq⟩

private lemma memLp_logChangeFun {g : ℝ → ℂ} (hg : MemLp g 2 (volume.restrict (Ioi (0 : ℝ)))) :
    MemLp (logChangeFun g) 2 unitIntervalMeasure := by
  have hmeas_pow : Measurable (fun x : ℝ ↦
      if 0 < x then ((x ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) else 0) := by
    have heq : (fun x : ℝ ↦ if 0 < x then ((x ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) else 0) =
        (Ioi (0 : ℝ)).indicator (fun x : ℝ ↦ ((x ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) := by
      ext x; simp [Set.indicator, mem_Ioi]
    exact heq ▸ (Complex.continuous_ofReal.measurable.comp
      (measurable_id.pow_const _)).indicator measurableSet_Ioi
  have hmeas : AEStronglyMeasurable (logChangeFun g) unitIntervalMeasure := by
    have heq : logChangeFun g = fun x : ℝ ↦
        (if 0 < x then ((x ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) else 0) * g (-Real.log x) := by
      ext x; by_cases hx : 0 < x <;> simp [logChangeFun_apply, hx]
    exact heq ▸ hmeas_pow.aestronglyMeasurable.mul
      (hg.aestronglyMeasurable.comp_quasiMeasurePreserving quasiMeasurePreserving_neg_log)
  have heq : eLpNorm (logChangeFun g) 2 unitIntervalMeasure =
      eLpNorm g 2 (volume.restrict (Ioi (0 : ℝ))) := by
    rw [eLpNorm_eq_eLpNorm' (by norm_num) ENNReal.ofNat_ne_top hmeas,
      eLpNorm_eq_eLpNorm' (by norm_num) ENNReal.ofNat_ne_top hg.aestronglyMeasurable,
      ENNReal.toReal_ofNat, ← eLpNorm'_expChangeFun]
    congr 1; ext t; exact expChangeFun_logChangeFun g t
  rw [MemLp, heq]; exact hg

private lemma expChangeFun_congr_ae {f₁ f₂ : ℝ → ℂ} (h : f₁ =ᵐ[unitIntervalMeasure] f₂) :
    expChangeFun f₁ =ᵐ[volume.restrict (Ioi (0 : ℝ))] expChangeFun f₂ := by
  filter_upwards [quasiMeasurePreserving_exp_neg.ae_eq_comp h] with t ht
  dsimp only [Function.comp_def] at ht
  rw [expChangeFun_apply, expChangeFun_apply, ht]

private lemma logChangeFun_congr_ae {g₁ g₂ : ℝ → ℂ}
    (h : g₁ =ᵐ[volume.restrict (Ioi (0 : ℝ))] g₂) :
    logChangeFun g₁ =ᵐ[unitIntervalMeasure] logChangeFun g₂ := by
  filter_upwards [quasiMeasurePreserving_neg_log.ae_eq_comp h] with x hx
  dsimp only [Function.comp_def] at hx
  by_cases hpos : 0 < x <;> simp [logChangeFun_apply, hpos, hx]

private def expChangeLp (u : Lp ℂ 2 unitIntervalMeasure) :
    Lp ℂ 2 (volume.restrict (Ioi (0 : ℝ))) :=
  (memLp_expChangeFun (Lp.memLp u)).1.toLp (expChangeFun u)

private def logChangeLp (v : Lp ℂ 2 (volume.restrict (Ioi (0 : ℝ)))) :
    Lp ℂ 2 unitIntervalMeasure :=
  (memLp_logChangeFun (Lp.memLp v)).toLp (logChangeFun v)

/-- Unitary change-of-variables isometric isomorphism
$J : L^2(0, 1) \simeqₗᵢ[ℂ] L^2(0, \infty)$ defined by $(Jf)(t) = e^{-t/2} f(e^{-t})$. -/
def unitIntervalToHalfLineEquiv :
    Lp ℂ 2 unitIntervalMeasure ≃ₗᵢ[ℂ] Lp ℂ 2 (volume.restrict (Ioi (0 : ℝ))) where
  toFun := expChangeLp
  invFun := logChangeLp
  left_inv u := by
    rw [Lp.ext_iff]
    have h1 : (logChangeLp (expChangeLp u) : ℝ → ℂ) =ᵐ[unitIntervalMeasure]
        logChangeFun (expChangeFun u) :=
      (MemLp.coeFn_toLp _).trans (logChangeFun_congr_ae (MemLp.coeFn_toLp _))
    filter_upwards [h1, ae_pos_unitIntervalMeasure] with x hx hpos
    rw [hx, logChangeFun_expChangeFun_of_pos u hpos]
  right_inv v := by
    rw [Lp.ext_iff]
    have h1 : (expChangeLp (logChangeLp v) : ℝ → ℂ) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
        expChangeFun (logChangeFun v) :=
      (MemLp.coeFn_toLp _).trans (expChangeFun_congr_ae (MemLp.coeFn_toLp _))
    filter_upwards [h1] with t ht
    rw [ht, expChangeFun_logChangeFun]
  map_add' u₁ u₂ := by
    rw [Lp.ext_iff]
    filter_upwards [MemLp.coeFn_toLp (memLp_expChangeFun (Lp.memLp (u₁ + u₂))).1,
      Lp.coeFn_add (expChangeLp u₁) (expChangeLp u₂),
      MemLp.coeFn_toLp (memLp_expChangeFun (Lp.memLp u₁)).1,
      MemLp.coeFn_toLp (memLp_expChangeFun (Lp.memLp u₂)).1,
      expChangeFun_congr_ae (Lp.coeFn_add u₁ u₂)] with t hsum hadd h1 h2 hp
    rw [hadd, Pi.add_apply]
    dsimp only [expChangeLp]
    rw [hsum, hp, h1, h2, expChangeFun_apply, Pi.add_apply, mul_add,
      ← expChangeFun_apply, ← expChangeFun_apply]
  map_smul' c u := by
    rw [Lp.ext_iff]
    filter_upwards [MemLp.coeFn_toLp (memLp_expChangeFun (Lp.memLp (c • u))).1,
      Lp.coeFn_smul c (expChangeLp u),
      MemLp.coeFn_toLp (memLp_expChangeFun (Lp.memLp u)).1,
      expChangeFun_congr_ae (Lp.coeFn_smul c u)] with t hsmul1 hsmul2 h1 hp
    rw [RingHom.id_apply, hsmul2, Pi.smul_apply]
    dsimp only [expChangeLp]
    rw [hsmul1, hp, h1, expChangeFun_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      expChangeFun_apply]; ring
  norm_map' u := by
    change ‖expChangeLp u‖ = ‖u‖
    dsimp only [expChangeLp]
    rw [Lp.norm_def, Lp.norm_def,
      eLpNorm_congr_ae (MemLp.coeFn_toLp (memLp_expChangeFun (Lp.memLp u)).1),
      (memLp_expChangeFun (Lp.memLp u)).2]

/-- Definitional coercion formula for `unitIntervalToHalfLineEquiv`. -/
theorem unitIntervalToHalfLineEquiv_def :
    (unitIntervalToHalfLineEquiv :
        Lp ℂ 2 unitIntervalMeasure → Lp ℂ 2 (volume.restrict (Ioi (0 : ℝ)))) =
      fun u ↦ (memLp_expChangeFun (Lp.memLp u)).1.toLp (expChangeFun u) := by
  rw [unitIntervalToHalfLineEquiv]; rfl

/-- Almost-everywhere formula for `unitIntervalToHalfLineEquiv` on `(0, ∞)`. -/
theorem unitIntervalToHalfLineEquiv_coeFn_ae (u : Lp ℂ 2 unitIntervalMeasure) :
    (unitIntervalToHalfLineEquiv u : ℝ → ℂ) =ᵐ[volume.restrict (Ioi (0 : ℝ))] expChangeFun u :=
  MemLp.coeFn_toLp (memLp_expChangeFun (Lp.memLp u)).1

/-- Almost-everywhere formula for `unitIntervalToHalfLineEquiv.symm` on `[0, 1]`. -/
theorem unitIntervalToHalfLineEquiv_symm_coeFn_ae (v : Lp ℂ 2 (volume.restrict (Ioi (0 : ℝ)))) :
    (unitIntervalToHalfLineEquiv.symm v : ℝ → ℂ) =ᵐ[unitIntervalMeasure] logChangeFun v :=
  MemLp.coeFn_toLp (memLp_logChangeFun (Lp.memLp v))

/-- Under $J : L^2(0, 1) \to L^2(0, \infty)$, $x^p$ maps to $t \mapsto e^{-(p + 1/2) t}$ a.e. -/
theorem unitIntervalToHalfLineEquiv_monomialLp (p : ℂ) (hp : -1 / 2 < p.re) :
    (unitIntervalToHalfLineEquiv (monomialLp p hp) : ℝ → ℂ) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun t : ℝ ↦ Complex.exp (-(p + 1 / 2) * (t : ℂ)) := by
  filter_upwards [unitIntervalToHalfLineEquiv_coeFn_ae (monomialLp p hp),
    expChangeFun_congr_ae (coeFn_monomialLp_ae p hp)] with t ht hp_ae
  have hexp_pos : 0 < Real.exp (-t) := Real.exp_pos (-t)
  rw [ht, hp_ae, expChangeFun_apply, ite_eq_left_iff.mpr (absurd hexp_pos)]
  have h1 : ((Real.exp (-t / 2) : ℝ) : ℂ) = Complex.exp (-(t : ℂ) / 2) := by
    rw [Complex.ofReal_exp]; push_cast; ring_nf
  have h2 : ((Real.exp (-t) : ℝ) : ℂ) ^ p = Complex.exp (-p * (t : ℂ)) := by
    rw [Complex.ofReal_exp, Complex.ofReal_neg,
      Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _),
      Complex.log_exp (by simp [Real.pi_pos]) (by simp [Real.pi_pos.le])]
    congr 1; ring
  rw [h1, h2, ← Complex.exp_add]; congr 1; ring

/-! ### 3. Unitary Laplace Equivalence $U : L^2(0, 1) \simeqₗᵢ[ℂ] \mathcal{H}^2(\mathbb{C}_+)$ -/

/-- Unitary equivalence
$U = \mathcal{L} \circ J : L^2(0, 1) \simeqₗᵢ[ℂ] \mathcal{H}^2(\mathbb{C}_+)$. -/
def unitIntervalToHardyEquiv : Lp ℂ 2 unitIntervalMeasure ≃ₗᵢ[ℂ] HalfPlaneH2Space :=
  unitIntervalToHalfLineEquiv.trans laplaceToHardyEquiv

/-- Definitional decomposition of `unitIntervalToHardyEquiv`. -/
theorem unitIntervalToHardyEquiv_def :
    unitIntervalToHardyEquiv = unitIntervalToHalfLineEquiv.trans laplaceToHardyEquiv := by rfl

/-- Evaluation of `unitIntervalToHardyEquiv`. -/
theorem unitIntervalToHardyEquiv_apply (u : Lp ℂ 2 unitIntervalMeasure) :
    unitIntervalToHardyEquiv u = laplaceToHardyEquiv (unitIntervalToHalfLineEquiv u) := by rfl

/-- Evaluation of `unitIntervalToHardyEquiv.symm`. -/
theorem unitIntervalToHardyEquiv_symm_apply (F : HalfPlaneH2Space) :
    unitIntervalToHardyEquiv.symm F =
      unitIntervalToHalfLineEquiv.symm (laplaceToHardyEquiv.symm F) := by rfl

/-- Under $U : L^2(0, 1) \to \mathcal{H}^2(\mathbb{C}_+)$, $x^p$ maps to the Cauchy reproducing
kernel $k_{\overline{p} + 1/2}(s) = (s + p + 1/2)^{-1}$. -/
@[simp]
theorem unitIntervalToHardyEquiv_monomialLp (p : ℂ) (hp : -1 / 2 < p.re) :
    unitIntervalToHardyEquiv (monomialLp p hp) =
      HalfPlaneH2Space.reproducingKernel (star p + 1 / 2) := by
  have hw : star p + 1 / 2 ∈ openRightHalfPlane := by
    rw [mem_openRightHalfPlane_iff]
    simp only [add_re, star_def, conj_re, one_div, inv_re, re_ofNat, normSq_ofNat]; linarith
  apply HalfPlaneH2Space.ext_eval
  intro s hs
  have hs_re : 0 < s.re := mem_openRightHalfPlane_iff.mp hs
  rw [unitIntervalToHardyEquiv_apply, HalfPlaneH2Space.eval_laplaceToHardyEquiv,
    congrFun (halfPlaneLaplace_congr_ae (unitIntervalToHalfLineEquiv_monomialLp p hp)) s,
    halfPlaneLaplace_def, HalfPlaneH2Space.reproducingKernel_eval hw hs,
    show star (star p + 1 / 2) = p + 1 / 2 by simp]
  have heq : (fun t : ℝ ↦ Complex.exp (-(p + 1 / 2) * (t : ℂ)) * Complex.exp (-s * (t : ℂ))) =
      fun t : ℝ ↦ Complex.exp (-(s + (p + 1 / 2)) * (t : ℂ)) := by
    ext t; rw [← Complex.exp_add]; congr 1; ring
  have ha_re : (-(s + (p + 1 / 2))).re < 0 := by
    simp only [neg_re, add_re, one_div, inv_re, re_ofNat, normSq_ofNat]; linarith
  have hne : s + p + 1 / 2 ≠ 0 := fun h0 ↦ by
    have h := congrArg Complex.re h0
    simp only [add_re, zero_re, one_div, inv_re, re_ofNat, normSq_ofNat] at h; linarith
  rw [heq, integral_exp_mul_complex_Ioi ha_re 0]
  simp only [ofReal_zero, mul_zero, Complex.exp_zero, ← add_assoc]; field_simp [hne]

/-- Under $U : L^2(0, 1) \to \mathcal{H}^2(\mathbb{C}_+)$, $x^n$ maps to $k_{n + 1/2}$. -/
@[simp]
theorem unitIntervalToHardyEquiv_natMonomialLp (n : ℕ) :
    unitIntervalToHardyEquiv (natMonomialLp n) =
      HalfPlaneH2Space.reproducingKernel ((n : ℂ) + 1 / 2) := by
  rw [natMonomialLp_def, unitIntervalToHardyEquiv_monomialLp]; simp

/-- Unitary conjugation $T \mapsto T_0 = U T U^{-1}$ from $L^2(0, 1)$ to
$\mathcal{H}^2(\mathbb{C}_+)$. -/
def hardyConj (T : Lp ℂ 2 unitIntervalMeasure →L[ℂ] Lp ℂ 2 unitIntervalMeasure) :
    HalfPlaneH2Space →L[ℂ] HalfPlaneH2Space :=
  unitIntervalToHardyEquiv.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (T.comp unitIntervalToHardyEquiv.symm.toContinuousLinearEquiv.toContinuousLinearMap)

/-- Definitional formula for `hardyConj`. -/
theorem hardyConj_def (T : Lp ℂ 2 unitIntervalMeasure →L[ℂ] Lp ℂ 2 unitIntervalMeasure) :
    hardyConj T = unitIntervalToHardyEquiv.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (T.comp unitIntervalToHardyEquiv.symm.toContinuousLinearEquiv.toContinuousLinearMap) := by rfl

/-- Pointwise evaluation of `hardyConj T`. -/
@[simp]
theorem hardyConj_apply (T : Lp ℂ 2 unitIntervalMeasure →L[ℂ] Lp ℂ 2 unitIntervalMeasure)
    (F : HalfPlaneH2Space) :
    hardyConj T F = unitIntervalToHardyEquiv (T (unitIntervalToHardyEquiv.symm F)) := by rfl

/-- Inverse unitary conjugation $S \mapsto U^{-1} S U$ from $\mathcal{H}^2(\mathbb{C}_+)$ to
$L^2(0, 1)$. -/
def unitIntervalConj (S : HalfPlaneH2Space →L[ℂ] HalfPlaneH2Space) :
    Lp ℂ 2 unitIntervalMeasure →L[ℂ] Lp ℂ 2 unitIntervalMeasure :=
  unitIntervalToHardyEquiv.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (S.comp unitIntervalToHardyEquiv.toContinuousLinearEquiv.toContinuousLinearMap)

/-- Definitional formula for `unitIntervalConj`. -/
theorem unitIntervalConj_def (S : HalfPlaneH2Space →L[ℂ] HalfPlaneH2Space) :
    unitIntervalConj S =
      unitIntervalToHardyEquiv.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (S.comp unitIntervalToHardyEquiv.toContinuousLinearEquiv.toContinuousLinearMap) := by rfl

/-- Pointwise evaluation of `unitIntervalConj S`. -/
@[simp]
theorem unitIntervalConj_apply (S : HalfPlaneH2Space →L[ℂ] HalfPlaneH2Space)
    (u : Lp ℂ 2 unitIntervalMeasure) :
    unitIntervalConj S u = unitIntervalToHardyEquiv.symm (S (unitIntervalToHardyEquiv u)) := by rfl

/-- `unitIntervalConj` is left inverse to `hardyConj`. -/
@[simp]
theorem unitIntervalConj_hardyConj
    (T : Lp ℂ 2 unitIntervalMeasure →L[ℂ] Lp ℂ 2 unitIntervalMeasure) :
    unitIntervalConj (hardyConj T) = T := ContinuousLinearMap.ext fun _ ↦ by simp

/-- `hardyConj` is left inverse to `unitIntervalConj`. -/
@[simp]
theorem hardyConj_unitIntervalConj (S : HalfPlaneH2Space →L[ℂ] HalfPlaneH2Space) :
    hardyConj (unitIntervalConj S) = S := ContinuousLinearMap.ext fun _ ↦ by simp

/-- Unitary conjugation preserves operator norm: $\|T_0\| = \|T\|$. -/
@[simp]
theorem norm_hardyConj (T : Lp ℂ 2 unitIntervalMeasure →L[ℂ] Lp ℂ 2 unitIntervalMeasure) :
    ‖hardyConj T‖ = ‖T‖ := by
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun F ↦ ?_
    rw [hardyConj_apply, unitIntervalToHardyEquiv.norm_map]
    exact (T.le_opNorm _).trans_eq (by rw [unitIntervalToHardyEquiv.symm.norm_map])
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (hardyConj T)) fun u ↦ ?_
    rw [show T u = unitIntervalToHardyEquiv.symm (hardyConj T (unitIntervalToHardyEquiv u)) by simp,
      unitIntervalToHardyEquiv.symm.norm_map]
    exact ((hardyConj T).le_opNorm _).trans_eq (by rw [unitIntervalToHardyEquiv.norm_map])

/-- Unitary conjugation commutes with Hilbert-space adjoints: $(U T U^{-1})^* = U T^* U^{-1}$. -/
theorem hardyConj_adjoint (T : Lp ℂ 2 unitIntervalMeasure →L[ℂ] Lp ℂ 2 unitIntervalMeasure) :
    (hardyConj T).adjoint = hardyConj T.adjoint := by
  refine ContinuousLinearMap.ext fun F ↦ ext_inner_left ℂ fun G ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, hardyConj_apply, hardyConj_apply,
    ← unitIntervalToHardyEquiv.symm.inner_map_map, unitIntervalToHardyEquiv.symm_apply_apply,
    ← ContinuousLinearMap.adjoint_inner_right, ← unitIntervalToHardyEquiv.symm.inner_map_map,
    unitIntervalToHardyEquiv.symm_apply_apply]

/-- Unitary conjugation preserves compactness: $T_0$ is compact if and only if $T$ is compact. -/
theorem isCompactOperator_hardyConj_iff
    (T : Lp ℂ 2 unitIntervalMeasure →L[ℂ] Lp ℂ 2 unitIntervalMeasure) :
    IsCompactOperator (hardyConj T) ↔ IsCompactOperator T := by
  let U : Lp ℂ 2 unitIntervalMeasure →L[ℂ] HalfPlaneH2Space :=
    unitIntervalToHardyEquiv.toContinuousLinearEquiv.toContinuousLinearMap
  let Uinv : HalfPlaneH2Space →L[ℂ] Lp ℂ 2 unitIntervalMeasure :=
    unitIntervalToHardyEquiv.symm.toContinuousLinearEquiv.toContinuousLinearMap
  constructor
  · intro h
    rw [← unitIntervalConj_hardyConj T, unitIntervalConj_def]
    exact (h.comp_clm U).clm_comp Uinv
  · intro h
    rw [hardyConj_def]
    exact (h.comp_clm Uinv).clm_comp U

/-- If $T(x^n) = c\,x^p$, then $T_0(k_{n + 1/2}) = c\,k_{\overline{p} + 1/2}$. -/
theorem hardyConj_reproducingKernel_nat_add_half
    {T : Lp ℂ 2 unitIntervalMeasure →L[ℂ] Lp ℂ 2 unitIntervalMeasure}
    {n : ℕ} {c p : ℂ} {hp : -1 / 2 < p.re} (hT : T (natMonomialLp n) = c • monomialLp p hp) :
    hardyConj T (HalfPlaneH2Space.reproducingKernel ((n : ℂ) + 1 / 2)) =
      c • HalfPlaneH2Space.reproducingKernel (star p + 1 / 2) := by
  rw [← unitIntervalToHardyEquiv_natMonomialLp n, hardyConj_apply,
    unitIntervalToHardyEquiv.symm_apply_apply, hT, map_smul, unitIntervalToHardyEquiv_monomialLp]

/-- Adjoint formula: if $T(x^n) = c\,x^p$, then
$(T_0^* G)(n + 1/2) = \overline{c}\,G(\overline{p} + 1/2)$. -/
theorem hardyConj_adjoint_eval_nat_add_half
    {T : Lp ℂ 2 unitIntervalMeasure →L[ℂ] Lp ℂ 2 unitIntervalMeasure}
    {n : ℕ} {c p : ℂ} {hp : -1 / 2 < p.re} (hT : T (natMonomialLp n) = c • monomialLp p hp)
    (G : HalfPlaneH2Space) :
    HalfPlaneH2Space.eval ((hardyConj T).adjoint G) ((n : ℂ) + 1 / 2) =
      star c * HalfPlaneH2Space.eval G (star p + 1 / 2) := by
  have hn_mem : ((n : ℂ) + 1 / 2) ∈ openRightHalfPlane := by
    rw [mem_openRightHalfPlane_iff]
    simp only [add_re, natCast_re, one_div, inv_re, re_ofNat, normSq_ofNat]; positivity
  have hp_mem : star p + 1 / 2 ∈ openRightHalfPlane := by
    rw [mem_openRightHalfPlane_iff]
    simp only [add_re, star_def, conj_re, one_div, inv_re, re_ofNat, normSq_ofNat]; linarith
  rw [← HalfPlaneH2Space.inner_reproducingKernel_left hn_mem,
    ContinuousLinearMap.adjoint_inner_right, hardyConj_reproducingKernel_nat_add_half hT,
    inner_smul_left, ← Complex.star_def, HalfPlaneH2Space.inner_reproducingKernel_left hp_mem]

/-! ### 4. Müntz–Szász Completeness and Uniqueness on $L^2(0, 1)$ -/

private lemma nat_add_half_mem_openRightHalfPlane (n : ℕ) :
    ((n : ℂ) + 1 / 2) ∈ openRightHalfPlane := by
  rw [mem_openRightHalfPlane_iff]
  simp only [add_re, natCast_re, one_div, inv_re, re_ofNat, normSq_ofNat]; positivity

private lemma injective_nat_add_half_subtype (S : Set ℕ) :
    Function.Injective (fun n : S ↦ (((n : ℕ) : ℝ) + 1 / 2 : ℂ)) := by
  intro ⟨n₁, _⟩ ⟨n₂, _⟩ h
  have hre := congrArg Complex.re h
  simp only [add_re, ofReal_re, one_div, inv_re, re_ofNat, normSq_ofNat, add_left_inj,
    Nat.cast_inj] at hre
  exact Subtype.ext hre

private lemma isHalfPlaneBlaschkeSeq_of_summable_subset {S : Set ℕ}
    (hS : Summable (fun n : S ↦ (1 : ℝ) / ((n : ℝ) + 1))) :
    IsHalfPlaneBlaschkeSeq (fun n : S ↦ (((n : ℕ) : ℝ) + 1 / 2 : ℂ)) := by
  rw [isHalfPlaneBlaschkeSeq_iff]
  refine ⟨fun n ↦ by simpa using nat_add_half_mem_openRightHalfPlane n.1, ?_⟩
  refine Summable.of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_) (hS.mul_left 4)
  · have hre : 0 < ((((n : ℕ) : ℝ) + 1 / 2 : ℂ)).re := by
      simp only [add_re, ofReal_re, one_div, inv_re, re_ofNat, normSq_ofNat]; positivity
    exact div_nonneg hre.le (by positivity)
  · have hre : ((((n : ℕ) : ℝ) + 1 / 2 : ℂ)).re = (n : ℝ) + 1 / 2 := by simp [one_div]
    have hnorm : ((n : ℝ) + 1 / 2) ^ 2 ≤ 1 + ‖(((n : ℕ) : ℝ) + 1 / 2 : ℂ)‖ ^ 2 := by
      have hsq : ((n : ℝ) + 1 / 2) ^ 2 ≤ ‖(((n : ℕ) : ℝ) + 1 / 2 : ℂ)‖ ^ 2 :=
        sq_le_sq' (by linarith [norm_nonneg ((((n : ℕ) : ℝ) + 1 / 2 : ℂ))])
          (hre ▸ Complex.re_le_norm _)
      linarith
    rw [hre]
    have hpos0 : 0 < (n : ℝ) + 1 / 2 := by positivity
    have hpos2 : 0 < (n : ℝ) + 1 := by positivity
    calc
      ((n : ℝ) + 1 / 2) / (1 + ‖(((n : ℕ) : ℝ) + 1 / 2 : ℂ)‖ ^ 2)
          ≤ ((n : ℝ) + 1 / 2) / ((n : ℝ) + 1 / 2) ^ 2 :=
        div_le_div_of_nonneg_left hpos0.le (by positivity) hnorm
      _ = 1 / ((n : ℝ) + 1 / 2) := by rw [sq, div_mul_eq_div_div, div_self hpos0.ne']
      _ ≤ 4 * (1 / ((n : ℝ) + 1)) := by
        rw [div_le_iff₀ hpos0]
        have : (1 : ℝ) / ((n : ℝ) + 1) * ((n : ℝ) + 1) = 1 := one_div_mul_cancel hpos2.ne'
        nlinarith [Nat.cast_nonneg (α := ℝ) (n : ℕ)]

/-- **Müntz–Szász completeness for natural monomials in $L^2(0, 1)$**: for $S \subseteq \mathbb{N}$,
the complex linear span of $\{x^n : n \in S\}$ is dense in $L^2(0, 1)$ if and only if
$\sum_{n \in S} \frac{1}{n + 1} = \infty$. -/
theorem topologicalClosure_span_natMonomialLp_eq_top_iff (S : Set ℕ) :
    (Submodule.span ℂ (Set.range fun n : S ↦ natMonomialLp n.1)).topologicalClosure = ⊤ ↔
      ¬ Summable (fun n : S ↦ (1 : ℝ) / ((n : ℝ) + 1)) := by
  let M : Submodule ℂ (Lp ℂ 2 unitIntervalMeasure) :=
    (Submodule.span ℂ (Set.range fun n : S ↦ natMonomialLp n.1)).topologicalClosure
  have hM_closed : IsClosed (M : Set (Lp ℂ 2 unitIntervalMeasure)) :=
    Submodule.isClosed_topologicalClosure _
  have : CompleteSpace M := hM_closed.completeSpace_coe
  constructor
  · intro htop hsum
    obtain ⟨F, hF_ne, hF_zero⟩ :=
      exists_hardy_zeros_of_isHalfPlaneBlaschkeSeq (isHalfPlaneBlaschkeSeq_of_summable_subset hsum)
    let g : Lp ℂ 2 unitIntervalMeasure := unitIntervalToHardyEquiv.symm F
    have hg_orth : g ∈ Mᗮ := by
      rw [Submodule.mem_orthogonal]
      have hclosed : IsClosed {u : Lp ℂ 2 unitIntervalMeasure | ⟪u, g⟫_ℂ = 0} :=
        isClosed_eq (continuous_id.inner continuous_const) continuous_const
      refine fun u hu ↦ hclosed.closure_subset_iff.mpr (fun v hv ↦ ?_) hu
      refine Submodule.span_induction (p := fun v _ ↦ ⟪v, g⟫_ℂ = 0) ?_ (by simp)
        (fun x y _ _ hx hy ↦ by rw [inner_add_left, hx, hy, add_zero])
        (fun c x _ hx ↦ by rw [inner_smul_left, hx, mul_zero]) hv
      rintro _ ⟨n, rfl⟩
      have hn_mem : (((n.1 : ℕ) : ℝ) + 1 / 2 : ℂ) ∈ openRightHalfPlane := by
        simpa using nat_add_half_mem_openRightHalfPlane n.1
      rw [← unitIntervalToHardyEquiv.inner_map_map, unitIntervalToHardyEquiv_natMonomialLp,
        unitIntervalToHardyEquiv.apply_symm_apply,
        show ((n.1 : ℂ) + 1 / 2) = (((n.1 : ℕ) : ℝ) + 1 / 2 : ℂ) by simp,
        HalfPlaneH2Space.inner_reproducingKernel_left hn_mem]
      exact (hF_zero _ hn_mem).mpr ⟨n, rfl⟩
    rw [show M = ⊤ from htop, Submodule.top_orthogonal_eq_bot, Submodule.mem_bot] at hg_orth
    exact hF_ne (unitIntervalToHardyEquiv.symm.injective (hg_orth.trans (map_zero _).symm))
  · intro hdiv
    rw [← Submodule.orthogonal_eq_bot_iff, eq_bot_iff]
    intro g hg
    let F : HalfPlaneH2Space := unitIntervalToHardyEquiv g
    have hF_zero : ∀ n : S,
        HalfPlaneH2Space.eval F ((((n : ℕ) : ℝ) + 1 / 2 : ℂ)) = 0 := by
      intro n
      have hn_mem : (((n : ℕ) : ℝ) + 1 / 2 : ℂ) ∈ openRightHalfPlane := by
        simpa using nat_add_half_mem_openRightHalfPlane n.1
      rw [← HalfPlaneH2Space.inner_reproducingKernel_left hn_mem,
        show ((((n : ℕ) : ℝ) + 1 / 2 : ℂ)) = ((n.1 : ℂ) + 1 / 2) by simp,
        ← unitIntervalToHardyEquiv_natMonomialLp, unitIntervalToHardyEquiv.inner_map_map]
      exact (Submodule.mem_orthogonal M g).mp hg _
        (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨n, rfl⟩))
    have hF_eq : F = 0 :=
      HalfPlaneH2Space.eq_zero_of_not_isHalfPlaneBlaschkeSeq
        (injective_nat_add_half_subtype S) (not_isHalfPlaneBlaschkeSeq_of_subset hdiv)
        (fun n ↦ by simpa using nat_add_half_mem_openRightHalfPlane n.1) hF_zero
    exact (Submodule.mem_bot ℂ).mpr
      (unitIntervalToHardyEquiv.injective (hF_eq.trans (map_zero _).symm))

/-- Müntz–Szász density of $\{x^n : n \in S\}$ when $\sum_{n \in S} 1/(n+1) = \infty$. -/
theorem dense_span_natMonomialLp_subset {S : Set ℕ}
    (hS : ¬ Summable (fun n : S ↦ (1 : ℝ) / ((n : ℝ) + 1))) :
    (Submodule.span ℂ (Set.range fun n : S ↦ natMonomialLp n.1)).topologicalClosure = ⊤ :=
  (topologicalClosure_span_natMonomialLp_eq_top_iff S).mpr hS

private lemma not_summable_univ_one_div_add_one :
    ¬ Summable (fun n : (Set.univ : Set ℕ) ↦ (1 : ℝ) / ((n : ℝ) + 1)) := by
  intro hsum
  have h0 : Summable ((fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) ∘ Equiv.Set.univ ℕ) := hsum
  have h1 : Summable (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ))⁻¹) := by
    simpa [one_div] using (Equiv.Set.univ ℕ).summable_iff.mp h0
  exact Real.not_summable_natCast_inv ((summable_nat_add_iff (f := fun n : ℕ ↦ (n : ℝ)⁻¹) 1).mp h1)

/-- Full polynomial density: the span of $\{x^n : n \in \mathbb{N}\}$ is dense in $L^2(0, 1)$. -/
theorem dense_span_natMonomialLp :
    (Submodule.span ℂ (Set.range natMonomialLp)).topologicalClosure = ⊤ := by
  have h := dense_span_natMonomialLp_subset not_summable_univ_one_div_add_one
  rwa [show (Set.range fun n : (Set.univ : Set ℕ) ↦ natMonomialLp n.1) =
    Set.range natMonomialLp by ext; simp] at h

/-- **Müntz–Szász uniqueness**: two bounded linear operators on $L^2(0, 1)$ agreeing on
$\{x^n : n \in S\}$ with $\sum_{n \in S} \frac{1}{n + 1} = \infty$ are equal. -/
theorem eq_of_eqOn_natMonomialLp_of_not_summable {S : Set ℕ}
    (hS : ¬ Summable (fun n : S ↦ (1 : ℝ) / ((n : ℝ) + 1)))
    {T₁ T₂ : Lp ℂ 2 unitIntervalMeasure →L[ℂ] Lp ℂ 2 unitIntervalMeasure}
    (heq : ∀ n ∈ S, T₁ (natMonomialLp n) = T₂ (natMonomialLp n)) : T₁ = T₂ := by
  refine ContinuousLinearMap.ext fun u ↦ ?_
  have hu : u ∈
      (Submodule.span ℂ (Set.range fun n : S ↦ natMonomialLp n.1)).topologicalClosure := by
    rw [dense_span_natMonomialLp_subset hS]; trivial
  refine (isClosed_eq T₁.continuous T₂.continuous).closure_subset_iff.mpr (fun v hv ↦ ?_) hu
  refine Submodule.span_induction (p := fun v _ ↦ T₁ v = T₂ v) ?_ (by simp)
    (fun x y _ _ hx hy ↦ by rw [map_add, map_add, hx, hy])
    (fun c x _ hx ↦ by rw [map_smul, map_smul, hx]) hv
  rintro _ ⟨⟨n, hn⟩, rfl⟩; exact heq n hn

/-- Two bounded linear operators on $L^2(0, 1)$ agreeing on all $x^n$ ($n \in \mathbb{N}$) are
equal. -/
theorem eq_of_forall_natMonomialLp_eq
    {T₁ T₂ : Lp ℂ 2 unitIntervalMeasure →L[ℂ] Lp ℂ 2 unitIntervalMeasure}
    (heq : ∀ n : ℕ, T₁ (natMonomialLp n) = T₂ (natMonomialLp n)) : T₁ = T₂ :=
  eq_of_eqOn_natMonomialLp_of_not_summable not_summable_univ_one_div_add_one fun n _ ↦ heq n

/-- Weak convergence $e_n \rightharpoonup 0$ of normalized monomials in $L^2(0, 1)$. -/
theorem tendsto_inner_normalizedNatMonomialLp_zero (g : Lp ℂ 2 unitIntervalMeasure) :
    Tendsto (fun n : ℕ ↦ ⟪g, normalizedNatMonomialLp n⟫_ℂ) atTop (𝓝 0) := by
  have hspan : ∀ u ∈ Submodule.span ℂ (Set.range natMonomialLp),
      Tendsto (fun n : ℕ ↦ ⟪u, normalizedNatMonomialLp n⟫_ℂ) atTop (𝓝 0) := by
    intro u hu
    refine Submodule.span_induction ?_ (by simp)
      (fun x y _ _ hx hy ↦ by simpa [inner_add_left] using hx.add hy)
      (fun c x _ hx ↦ by simpa [inner_smul_left] using hx.const_mul (starRingEnd ℂ c)) hu
    rintro _ ⟨m, rfl⟩
    have hreal : Tendsto (fun n : ℕ ↦
        Real.sqrt (2 * (n : ℝ) + 1) / ((m : ℝ) + (n : ℝ) + 1)) atTop (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun n : ℕ ↦ 2 / Real.sqrt (2 * (n : ℝ) + 1)) ?_ ?_
      · refine Filter.Eventually.of_forall fun n ↦ ?_
        have hpos1 : 0 < Real.sqrt (2 * (n : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
        have hpos2 : 0 < (m : ℝ) + (n : ℝ) + 1 := by positivity
        rw [Real.norm_of_nonneg (div_nonneg hpos1.le hpos2.le),
          div_le_div_iff₀ hpos2 hpos1, Real.mul_self_sqrt (by positivity)]
        linarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) n]
      · have hsqrt : Tendsto (fun n : ℕ ↦ Real.sqrt (2 * (n : ℝ) + 1)) atTop atTop :=
          Real.tendsto_sqrt_atTop.comp
            ((tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)).atTop_add
              tendsto_const_nhds)
        simpa [div_eq_mul_inv] using
          (tendsto_const_nhds (x := (2 : ℝ))).mul (tendsto_inv_atTop_zero.comp hsqrt)
    have hfn : (fun n : ℕ ↦ ⟪natMonomialLp m, normalizedNatMonomialLp n⟫_ℂ) =
        fun n : ℕ ↦ ((Real.sqrt (2 * (n : ℝ) + 1) / ((m : ℝ) + (n : ℝ) + 1) : ℝ) : ℂ) := by
      ext n; rw [normalizedNatMonomialLp_def, inner_smul_right, inner_natMonomialLp,
        Complex.ofReal_div]; push_cast; ring
    rw [hfn]
    simpa [Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp hreal
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hg_mem : g ∈ (Submodule.span ℂ (Set.range natMonomialLp)).topologicalClosure := by
    rw [dense_span_natMonomialLp]; trivial
  obtain ⟨u, hu_span, hgu⟩ := Metric.mem_closure_iff.mp hg_mem (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp (hspan u hu_span)) (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [dist_zero_right, show ⟪g, normalizedNatMonomialLp n⟫_ℂ =
    ⟪g - u, normalizedNatMonomialLp n⟫_ℂ + ⟪u, normalizedNatMonomialLp n⟫_ℂ by
      rw [← inner_add_left, sub_add_cancel]]
  have h1 : ‖⟪g - u, normalizedNatMonomialLp n⟫_ℂ‖ < ε / 2 := by
    calc ‖⟪g - u, normalizedNatMonomialLp n⟫_ℂ‖
        ≤ ‖g - u‖ * ‖normalizedNatMonomialLp n‖ := norm_inner_le_norm _ _
      _ = dist g u := by rw [norm_normalizedNatMonomialLp, mul_one, dist_eq_norm]
      _ < ε / 2 := hgu
  have h2 : ‖⟪u, normalizedNatMonomialLp n⟫_ℂ‖ < ε / 2 := by simpa [dist_zero_right] using hN n hn
  exact (norm_add_le _ _).trans_lt (by linarith)

/-! ### 5. Monomial Operators and Weighted-Composition Symbol Pairs -/

/-- Agler–McCarthy monomial operator predicate: $T(x^n) = c_n x^{p_n}$ for all
$n \in \mathbb{N}$. -/
def IsMonomialOperator (T : Lp ℂ 2 unitIntervalMeasure →L[ℂ] Lp ℂ 2 unitIntervalMeasure)
    (c p : ℕ → ℂ) (hp : ∀ n : ℕ, -1 / 2 < (p n).re) : Prop :=
  ∀ n : ℕ, T (natMonomialLp n) = c n • monomialLp (p n) (hp n)

/-- Definitional formula for `IsMonomialOperator`. -/
theorem isMonomialOperator_def (T : Lp ℂ 2 unitIntervalMeasure →L[ℂ] Lp ℂ 2 unitIntervalMeasure)
    (c p : ℕ → ℂ) (hp : ∀ n : ℕ, -1 / 2 < (p n).re) :
    IsMonomialOperator T c p hp =
      (∀ n : ℕ, T (natMonomialLp n) = c n • monomialLp (p n) (hp n)) := by rfl

/-- Characterization of `IsMonomialOperator`. -/
@[simp, grind =]
theorem isMonomialOperator_iff {T : Lp ℂ 2 unitIntervalMeasure →L[ℂ] Lp ℂ 2 unitIntervalMeasure}
    {c p : ℕ → ℂ} {hp : ∀ n : ℕ, -1 / 2 < (p n).re} :
    IsMonomialOperator T c p hp ↔
      ∀ n : ℕ, T (natMonomialLp n) = c n • monomialLp (p n) (hp n) := by rfl

/-- Flat monomial operator predicate: $p_n = n + b$ with $\mathrm{Re}(b) > -1/2$. -/
def IsFlatMonomialOperator (T : Lp ℂ 2 unitIntervalMeasure →L[ℂ] Lp ℂ 2 unitIntervalMeasure)
    (c : ℕ → ℂ) (b : ℂ) (hb : -1 / 2 < b.re) : Prop :=
  IsMonomialOperator T c (fun n : ℕ ↦ (n : ℂ) + b)
    (fun n ↦ by simp only [add_re, natCast_re]; linarith [Nat.cast_nonneg (α := ℝ) n])

/-- Definitional formula for `IsFlatMonomialOperator`. -/
theorem isFlatMonomialOperator_def
    (T : Lp ℂ 2 unitIntervalMeasure →L[ℂ] Lp ℂ 2 unitIntervalMeasure)
    (c : ℕ → ℂ) (b : ℂ) (hb : -1 / 2 < b.re) :
    IsFlatMonomialOperator T c b hb = IsMonomialOperator T c (fun n : ℕ ↦ (n : ℂ) + b)
      (fun n ↦ by simp only [add_re, natCast_re]; linarith [Nat.cast_nonneg (α := ℝ) n]) := by rfl

/-- Characterization of `IsFlatMonomialOperator`. -/
@[simp, grind =]
theorem isFlatMonomialOperator_iff
    {T : Lp ℂ 2 unitIntervalMeasure →L[ℂ] Lp ℂ 2 unitIntervalMeasure}
    {c : ℕ → ℂ} {b : ℂ} {hb : -1 / 2 < b.re} :
    IsFlatMonomialOperator T c b hb ↔ ∀ n : ℕ, T (natMonomialLp n) =
      c n • monomialLp ((n : ℂ) + b)
        (by simp only [add_re, natCast_re]; linarith [Nat.cast_nonneg (α := ℝ) n]) := by
  rw [isFlatMonomialOperator_def, isMonomialOperator_iff]

/-- Affine-index monomial operator predicate: $p_n = a n + b$ with $a \ge 0$ and $b > -1/2$. -/
def IsAffineIndexMonomialOperator
    (T : Lp ℂ 2 unitIntervalMeasure →L[ℂ] Lp ℂ 2 unitIntervalMeasure)
    (c : ℕ → ℂ) (a b : ℝ) (ha : 0 ≤ a) (hb : -1 / 2 < b) : Prop :=
  IsMonomialOperator T c (fun n : ℕ ↦ ((a * (n : ℝ) + b : ℝ) : ℂ))
    (fun n ↦ by simp only [ofReal_re]; nlinarith [Nat.cast_nonneg (α := ℝ) n])

/-- Definitional formula for `IsAffineIndexMonomialOperator`. -/
theorem isAffineIndexMonomialOperator_def
    (T : Lp ℂ 2 unitIntervalMeasure →L[ℂ] Lp ℂ 2 unitIntervalMeasure)
    (c : ℕ → ℂ) (a b : ℝ) (ha : 0 ≤ a) (hb : -1 / 2 < b) :
    IsAffineIndexMonomialOperator T c a b ha hb =
      IsMonomialOperator T c (fun n : ℕ ↦ ((a * (n : ℝ) + b : ℝ) : ℂ))
        (fun n ↦ by simp only [ofReal_re]; nlinarith [Nat.cast_nonneg (α := ℝ) n]) := by rfl

/-- Characterization of `IsAffineIndexMonomialOperator`. -/
@[simp, grind =]
theorem isAffineIndexMonomialOperator_iff
    {T : Lp ℂ 2 unitIntervalMeasure →L[ℂ] Lp ℂ 2 unitIntervalMeasure}
    {c : ℕ → ℂ} {a b : ℝ} {ha : 0 ≤ a} {hb : -1 / 2 < b} :
    IsAffineIndexMonomialOperator T c a b ha hb ↔ ∀ n : ℕ, T (natMonomialLp n) =
      c n • monomialLp (((a * (n : ℝ) + b : ℝ) : ℂ))
        (by simp only [ofReal_re]; nlinarith [Nat.cast_nonneg (α := ℝ) n]) := by
  rw [isAffineIndexMonomialOperator_def, isMonomialOperator_iff]

/-- Holomorphic self-map symbol $\varphi : \mathbb{C}_+ \to \mathbb{C}_+$ equipped with a strongly
measurable boundary trace on $i\mathbb{R}$ and vertical subsequence boundary limits matching
`Complex.IsInHalfPlaneSmirnov`. -/
def IsHalfPlaneCompositionSymbol (φ : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ φ openRightHalfPlane ∧
    MapsTo φ openRightHalfPlane openRightHalfPlane ∧
    AEStronglyMeasurable (fun ω : ℝ ↦ φ (I * (ω : ℂ))) volume ∧
    ∀ u : ℕ → ℝ, (∀ k : ℕ, 0 < u k) → Tendsto u atTop (𝓝 0) →
      ∃ sub : ℕ → ℕ, StrictMono sub ∧
        ∀ᵐ ω : ℝ, Tendsto (fun k : ℕ ↦ φ ((u (sub k) : ℂ) + I * (ω : ℂ)))
          atTop (𝓝 (φ (I * (ω : ℂ))))

/-- Definitional formula for `IsHalfPlaneCompositionSymbol`. -/
theorem isHalfPlaneCompositionSymbol_def (φ : ℂ → ℂ) :
    IsHalfPlaneCompositionSymbol φ =
      (DifferentiableOn ℂ φ openRightHalfPlane ∧
        MapsTo φ openRightHalfPlane openRightHalfPlane ∧
        AEStronglyMeasurable (fun ω : ℝ ↦ φ (I * (ω : ℂ))) volume ∧
        ∀ u : ℕ → ℝ, (∀ k : ℕ, 0 < u k) → Tendsto u atTop (𝓝 0) →
          ∃ sub : ℕ → ℕ, StrictMono sub ∧
            ∀ᵐ ω : ℝ, Tendsto (fun k : ℕ ↦ φ ((u (sub k) : ℂ) + I * (ω : ℂ)))
              atTop (𝓝 (φ (I * (ω : ℂ))))) := by rfl

/-- Characterization of `IsHalfPlaneCompositionSymbol`. -/
@[simp, grind =]
theorem isHalfPlaneCompositionSymbol_iff {φ : ℂ → ℂ} :
    IsHalfPlaneCompositionSymbol φ ↔
      DifferentiableOn ℂ φ openRightHalfPlane ∧
        MapsTo φ openRightHalfPlane openRightHalfPlane ∧
        AEStronglyMeasurable (fun ω : ℝ ↦ φ (I * (ω : ℂ))) volume ∧
        ∀ u : ℕ → ℝ, (∀ k : ℕ, 0 < u k) → Tendsto u atTop (𝓝 0) →
          ∃ sub : ℕ → ℕ, StrictMono sub ∧
            ∀ᵐ ω : ℝ, Tendsto (fun k : ℕ ↦ φ ((u (sub k) : ℂ) + I * (ω : ℂ)))
              atTop (𝓝 (φ (I * (ω : ℂ)))) := by rfl

/-- Holomorphicity of `φ` on `openRightHalfPlane`. -/
theorem IsHalfPlaneCompositionSymbol.differentiableOn {φ : ℂ → ℂ}
    (hφ : IsHalfPlaneCompositionSymbol φ) : DifferentiableOn ℂ φ openRightHalfPlane := hφ.1

/-- Self-map property `MapsTo φ openRightHalfPlane openRightHalfPlane`. -/
theorem IsHalfPlaneCompositionSymbol.mapsTo {φ : ℂ → ℂ}
    (hφ : IsHalfPlaneCompositionSymbol φ) : MapsTo φ openRightHalfPlane openRightHalfPlane :=
  hφ.2.1

/-- Self-map into `closedRightHalfPlane`. -/
theorem IsHalfPlaneCompositionSymbol.mapsTo_closedRightHalfPlane {φ : ℂ → ℂ}
    (hφ : IsHalfPlaneCompositionSymbol φ) : MapsTo φ openRightHalfPlane closedRightHalfPlane :=
  hφ.2.1.mono_right openRightHalfPlane_subset_closedRightHalfPlane

/-- Boundary strong measurability of `ω ↦ φ (I * ω)`. -/
theorem IsHalfPlaneCompositionSymbol.aestronglyMeasurable_boundary {φ : ℂ → ℂ}
    (hφ : IsHalfPlaneCompositionSymbol φ) :
    AEStronglyMeasurable (fun ω : ℝ ↦ φ (I * (ω : ℂ))) volume := hφ.2.2.1

/-- Vertical subsequence boundary convergence of `φ` on `iℝ`. -/
theorem IsHalfPlaneCompositionSymbol.tendsto_boundary {φ : ℂ → ℂ}
    (hφ : IsHalfPlaneCompositionSymbol φ) {u : ℕ → ℝ} (hu_pos : ∀ k : ℕ, 0 < u k)
    (hu_lim : Tendsto u atTop (𝓝 0)) :
    ∃ sub : ℕ → ℕ, StrictMono sub ∧
      ∀ᵐ ω : ℝ, Tendsto (fun k : ℕ ↦ φ ((u (sub k) : ℂ) + I * (ω : ℂ)))
        atTop (𝓝 (φ (I * (ω : ℂ)))) := hφ.2.2.2 u hu_pos hu_lim

/-- Almost everywhere on `ℝ`, `φ (I * ω)` lies in `closedRightHalfPlane`. -/
theorem IsHalfPlaneCompositionSymbol.ae_mem_closedRightHalfPlane {φ : ℂ → ℂ}
    (hφ : IsHalfPlaneCompositionSymbol φ) : ∀ᵐ ω : ℝ, φ (I * (ω : ℂ)) ∈ closedRightHalfPlane := by
  let u : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹
  have hu_pos : ∀ k : ℕ, 0 < u k := fun k ↦ inv_pos.mpr (by positivity)
  have hu_lim : Tendsto u atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  obtain ⟨sub, _, hae⟩ := hφ.tendsto_boundary hu_pos hu_lim
  filter_upwards [hae] with ω hω
  refine isClosed_closedRightHalfPlane.mem_of_tendsto hω (Filter.Eventually.of_forall fun k ↦ ?_)
  refine hφ.mapsTo_closedRightHalfPlane ?_
  rw [mem_openRightHalfPlane_iff, add_re, ofReal_re, mul_re, I_re, zero_mul, I_im, one_mul,
    ofReal_im, sub_zero, add_zero]
  exact hu_pos (sub k)

/-- Weighted-composition symbol pair `(h, φ)` associated to monomial data `(c, p)`. -/
def IsMonomialSymbolPair (c p : ℕ → ℂ) (h φ : ℂ → ℂ) : Prop :=
  IsInHalfPlaneSmirnov h ∧ IsHalfPlaneCompositionSymbol φ ∧
    (∀ n : ℕ, h ((n : ℂ) + 1 / 2) = star (c n)) ∧
    (∀ n : ℕ, c n ≠ 0 → φ ((n : ℂ) + 1 / 2) = star (p n) + 1 / 2)

/-- Definitional formula for `IsMonomialSymbolPair`. -/
theorem isMonomialSymbolPair_def (c p : ℕ → ℂ) (h φ : ℂ → ℂ) :
    IsMonomialSymbolPair c p h φ =
      (IsInHalfPlaneSmirnov h ∧ IsHalfPlaneCompositionSymbol φ ∧
        (∀ n : ℕ, h ((n : ℂ) + 1 / 2) = star (c n)) ∧
        (∀ n : ℕ, c n ≠ 0 → φ ((n : ℂ) + 1 / 2) = star (p n) + 1 / 2)) := by rfl

/-- Characterization of `IsMonomialSymbolPair`. -/
@[simp, grind =]
theorem isMonomialSymbolPair_iff {c p : ℕ → ℂ} {h φ : ℂ → ℂ} :
    IsMonomialSymbolPair c p h φ ↔
      IsInHalfPlaneSmirnov h ∧ IsHalfPlaneCompositionSymbol φ ∧
        (∀ n : ℕ, h ((n : ℂ) + 1 / 2) = star (c n)) ∧
        (∀ n : ℕ, c n ≠ 0 → φ ((n : ℂ) + 1 / 2) = star (p n) + 1 / 2) := by rfl

private lemma injective_nat_add_half :
    Function.Injective (fun n : ℕ ↦ ((n : ℝ) + 1 / 2 : ℂ)) := by
  intro m n h
  have hre := congrArg Complex.re h
  simp only [add_re, ofReal_re, one_div, inv_re, re_ofNat, normSq_ofNat, add_left_inj,
    Nat.cast_inj] at hre
  exact hre

/-- **Smirnov uniqueness of $h$**: any two symbol pairs for $c$ agree on $\mathbb{C}_+$ and a.e.
on $i\mathbb{R}$. -/
theorem IsMonomialSymbolPair.eqOn_and_ae_eq_h {c p₁ p₂ : ℕ → ℂ} {h₁ φ₁ h₂ φ₂ : ℂ → ℂ}
    (hpair₁ : IsMonomialSymbolPair c p₁ h₁ φ₁) (hpair₂ : IsMonomialSymbolPair c p₂ h₂ φ₂) :
    EqOn h₁ h₂ openRightHalfPlane ∧ ∀ᵐ ω : ℝ, h₁ (I * (ω : ℂ)) = h₂ (I * (ω : ℂ)) := by
  have heq_open : EqOn h₁ h₂ openRightHalfPlane :=
    eqOn_of_isInHalfPlaneSmirnov_of_not_isHalfPlaneBlaschkeSeq hpair₁.1 hpair₂.1
      injective_nat_add_half not_isHalfPlaneBlaschkeSeq_nat_add_half
      (fun n ↦ by simpa using nat_add_half_mem_openRightHalfPlane n)
      (fun n ↦ by simp only [ofReal_natCast]; rw [hpair₁.2.2.1 n, hpair₂.2.2.1 n])
  exact ⟨heq_open, hpair₁.1.ae_eq_boundary_of_eqOn hpair₂.1 heq_open⟩

/-- **Smirnov uniqueness of $\varphi$** when $c$ is not identically zero. -/
theorem IsMonomialSymbolPair.eqOn_and_ae_eq_phi_of_exists_ne_zero
    {c p : ℕ → ℂ} {h₁ φ₁ h₂ φ₂ : ℂ → ℂ}
    (hpair₁ : IsMonomialSymbolPair c p h₁ φ₁) (hpair₂ : IsMonomialSymbolPair c p h₂ φ₂)
    (hne : ∃ n : ℕ, c n ≠ 0) :
    EqOn φ₁ φ₂ openRightHalfPlane ∧ ∀ᵐ ω : ℝ, φ₁ (I * (ω : ℂ)) = φ₂ (I * (ω : ℂ)) := by
  have hg₁ : IsInHalfPlaneSmirnov (fun s : ℂ ↦ h₁ s / (φ₁ s + 1)) :=
    hpair₁.1.div_add_one hpair₁.2.1.differentiableOn hpair₁.2.1.mapsTo_closedRightHalfPlane
      (fun _ hu hl ↦ hpair₁.2.1.tendsto_boundary hu hl)
  have hg₂ : IsInHalfPlaneSmirnov (fun s : ℂ ↦ h₁ s / (φ₂ s + 1)) :=
    hpair₁.1.div_add_one hpair₂.2.1.differentiableOn hpair₂.2.1.mapsTo_closedRightHalfPlane
      (fun _ hu hl ↦ hpair₂.2.1.tendsto_boundary hu hl)
  have hg_eq : EqOn (fun s : ℂ ↦ h₁ s / (φ₁ s + 1)) (fun s : ℂ ↦ h₁ s / (φ₂ s + 1))
      openRightHalfPlane :=
    eqOn_of_isInHalfPlaneSmirnov_of_not_isHalfPlaneBlaschkeSeq hg₁ hg₂
      injective_nat_add_half not_isHalfPlaneBlaschkeSeq_nat_add_half
      (fun n ↦ by simpa using nat_add_half_mem_openRightHalfPlane n)
      (fun n ↦ by
        simp only [ofReal_natCast]
        by_cases hcn : c n = 0
        · rw [hpair₁.2.2.1 n, hcn, star_zero, zero_div, zero_div]
        · rw [hpair₁.2.2.2 n hcn, hpair₂.2.2.2 n hcn])
  obtain ⟨n₀, hcn₀⟩ := hne
  let s₀ : ℂ := (n₀ : ℂ) + 1 / 2
  have hs₀_mem : s₀ ∈ openRightHalfPlane := nat_add_half_mem_openRightHalfPlane n₀
  have hs₀_ne : h₁ s₀ ≠ 0 := by rw [hpair₁.2.2.1 n₀]; exact star_ne_zero.mpr hcn₀
  have hcont_h₁ : ContinuousAt h₁ s₀ :=
    (hpair₁.1.differentiableOn.differentiableAt
      (isOpen_openRightHalfPlane.mem_nhds hs₀_mem)).continuousAt
  have hev_eq : φ₁ =ᶠ[𝓝 s₀] φ₂ := by
    filter_upwards [isOpen_openRightHalfPlane.mem_nhds hs₀_mem,
      hcont_h₁.eventually_ne hs₀_ne] with s hs h_ne
    have hφ₁_ne : φ₁ s + 1 ≠ 0 := fun h0 ↦ by
      have hre := mem_openRightHalfPlane_iff.mp (hpair₁.2.1.mapsTo hs)
      have := congrArg Complex.re h0; simp only [add_re, one_re, zero_re] at this; linarith
    have hφ₂_ne : φ₂ s + 1 ≠ 0 := fun h0 ↦ by
      have hre := mem_openRightHalfPlane_iff.mp (hpair₂.2.1.mapsTo hs)
      have := congrArg Complex.re h0; simp only [add_re, one_re, zero_re] at this; linarith
    have := (div_eq_div_iff hφ₁_ne hφ₂_ne).mp (hg_eq hs)
    exact add_right_cancel (mul_left_cancel₀ h_ne (by linear_combination this.symm))
  have hpre : IsPreconnected openRightHalfPlane := by
    rw [openRightHalfPlane_def]; exact (convex_halfSpace_gt Complex.reLm.isLinear 0).isPreconnected
  have ha₁ := hpair₁.2.1.differentiableOn.analyticOnNhd isOpen_openRightHalfPlane
  have ha₂ := hpair₂.2.1.differentiableOn.analyticOnNhd isOpen_openRightHalfPlane
  have heq_open : EqOn φ₁ φ₂ openRightHalfPlane :=
    ha₁.eqOn_of_preconnected_of_eventuallyEq ha₂ hpre hs₀_mem hev_eq
  refine ⟨heq_open, ?_⟩
  let u : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹
  have hu_pos : ∀ k : ℕ, 0 < u k := fun k ↦ inv_pos.mpr (by positivity)
  have hu_lim : Tendsto u atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  obtain ⟨sub₁, hsub₁, hae₁⟩ := hpair₁.2.1.tendsto_boundary hu_pos hu_lim
  obtain ⟨sub₂, hsub₂, hae₂⟩ := hpair₂.2.1.tendsto_boundary
    (fun k ↦ hu_pos (sub₁ k)) (hu_lim.comp hsub₁.tendsto_atTop)
  filter_upwards [hae₁, hae₂] with ω hω₁ hω₂
  have hseq_eq : (fun k : ℕ ↦ φ₁ ((u (sub₁ (sub₂ k)) : ℂ) + I * (ω : ℂ))) =
      fun k : ℕ ↦ φ₂ ((u (sub₁ (sub₂ k)) : ℂ) + I * (ω : ℂ)) := by
    ext k; apply heq_open
    rw [mem_openRightHalfPlane_iff, add_re, ofReal_re, mul_re, I_re, zero_mul, I_im, one_mul,
      ofReal_im, sub_zero, add_zero]
    exact hu_pos (sub₁ (sub₂ k))
  exact tendsto_nhds_unique (hω₁.comp hsub₂.tendsto_atTop)
    (by simpa [Function.comp_def, ← hseq_eq] using hω₂)

private lemma isInHalfPlaneSmirnov_mul_reproducingKernel_comp {h φ : ℂ → ℂ}
    (hh : IsInHalfPlaneSmirnov h) (hφ : IsHalfPlaneCompositionSymbol φ)
    {w : ℂ} (hw : w ∈ openRightHalfPlane) :
    IsInHalfPlaneSmirnov
      (fun s : ℂ ↦ h s * HalfPlaneH2Space.canonicalExt
        (HalfPlaneH2Space.reproducingKernel w) (φ s)) := by
  have hw_re : 0 < w.re := mem_openRightHalfPlane_iff.mp hw
  have hg : IsInHalfPlaneSmirnov (fun s : ℂ ↦ h s / (φ s + 1)) :=
    hh.div_add_one hφ.differentiableOn hφ.mapsTo_closedRightHalfPlane
      (fun _ hu hl ↦ hφ.tendsto_boundary hu hl)
  let m : ℂ → ℂ := fun s ↦ (φ s + 1) / (φ s + star w)
  have hden_ne : ∀ z ∈ closedRightHalfPlane, z + star w ≠ 0 := fun z hz h0 ↦ by
    have hre := mem_closedRightHalfPlane_iff.mp hz
    have := congrArg Complex.re h0
    simp only [add_re, star_def, conj_re, zero_re] at this; linarith
  have hm_diff : DifferentiableOn ℂ m openRightHalfPlane :=
    (hφ.differentiableOn.add (differentiableOn_const 1)).div
      (hφ.differentiableOn.add (differentiableOn_const (star w)))
      (fun s hs ↦ hden_ne (φ s) (hφ.mapsTo_closedRightHalfPlane hs))
  have hm_le : ∀ s ∈ openRightHalfPlane, ‖m s‖ ≤ 1 + ‖1 - star w‖ / w.re := by
    intro s hs
    have hφs : φ s ∈ closedRightHalfPlane := hφ.mapsTo_closedRightHalfPlane hs
    have hne : φ s + star w ≠ 0 := hden_ne (φ s) hφs
    have hsplit : m s = 1 + (1 - star w) / (φ s + star w) := by
      dsimp only [m]; rw [one_add_div hne]; congr 1; ring
    have hden_ge : w.re ≤ ‖φ s + star w‖ := by
      calc w.re ≤ (φ s).re + w.re := le_add_of_nonneg_left (mem_closedRightHalfPlane_iff.mp hφs)
        _ = (φ s + star w).re := by simp
        _ ≤ ‖φ s + star w‖ := Complex.re_le_norm _
    rw [hsplit]
    calc ‖1 + (1 - star w) / (φ s + star w)‖
        ≤ 1 + ‖1 - star w‖ / ‖φ s + star w‖ := by
          simpa [norm_one, norm_div] using norm_add_le (1 : ℂ) ((1 - star w) / (φ s + star w))
      _ ≤ 1 + ‖1 - star w‖ / w.re := by gcongr
  have hm_lim : ∀ u : ℕ → ℝ, (∀ k : ℕ, 0 < u k) → Tendsto u atTop (𝓝 0) →
      ∃ sub : ℕ → ℕ, StrictMono sub ∧
        ∀ᵐ ω : ℝ, Tendsto (fun k : ℕ ↦ m ((u (sub k) : ℂ) + I * (ω : ℂ)))
          atTop (𝓝 (m (I * (ω : ℂ)))) := by
    intro u hu_pos hu_lim
    obtain ⟨sub, hsub, hae⟩ := hφ.tendsto_boundary hu_pos hu_lim
    refine ⟨sub, hsub, ?_⟩
    filter_upwards [hae, hφ.ae_mem_closedRightHalfPlane] with ω hω hω_mem
    exact (hω.add tendsto_const_nhds).div (hω.add tendsto_const_nhds) (hden_ne _ hω_mem)
  refine (hg.mul_of_bounded_holomorphic hm_diff hm_le hm_lim).congr_ae ?_ ?_
  · intro s hs
    have hφs : φ s ∈ closedRightHalfPlane := hφ.mapsTo_closedRightHalfPlane hs
    have hφ1_ne : φ s + 1 ≠ 0 := fun h0 ↦ by
      have hre := mem_closedRightHalfPlane_iff.mp hφs
      have := congrArg Complex.re h0; simp only [add_re, one_re, zero_re] at this; linarith
    dsimp only [m]
    rw [HalfPlaneH2Space.reproducingKernel_canonicalExt hw hφs, inv_eq_one_div]
    have hne := hden_ne _ hφs
    field_simp [hφ1_ne, hne]
  · filter_upwards [hφ.ae_mem_closedRightHalfPlane] with ω hω_mem
    have hφ1_ne : φ (I * (ω : ℂ)) + 1 ≠ 0 := fun h0 ↦ by
      have hre := mem_closedRightHalfPlane_iff.mp hω_mem
      have := congrArg Complex.re h0; simp only [add_re, one_re, zero_re] at this; linarith
    dsimp only [m]
    rw [HalfPlaneH2Space.reproducingKernel_canonicalExt hw hω_mem, inv_eq_one_div]
    have hne := hden_ne _ hω_mem
    field_simp [hφ1_ne, hne]

/-- **Weighted-composition representation of $T_0^*$ on $\mathbb{C}_+$**:
$(T_0^* G)(s) = h(s)\,G(\varphi(s))$ for all $G \in \mathcal{H}^2(\mathbb{C}_+)$ and
$s \in \mathbb{C}_+$. -/
theorem hardyConj_adjoint_eval_eq_weightedComp
    {T : Lp ℂ 2 unitIntervalMeasure →L[ℂ] Lp ℂ 2 unitIntervalMeasure}
    {c p : ℕ → ℂ} {hp : ∀ n : ℕ, -1 / 2 < (p n).re} (hT : IsMonomialOperator T c p hp)
    {h φ : ℂ → ℂ} (hpair : IsMonomialSymbolPair c p h φ)
    (G : HalfPlaneH2Space) {s : ℂ} (hs : s ∈ openRightHalfPlane) :
    HalfPlaneH2Space.eval ((hardyConj T).adjoint G) s =
      h s * HalfPlaneH2Space.eval G (φ s) := by
  have hkernel : ∀ w ∈ openRightHalfPlane, ∀ z ∈ openRightHalfPlane,
      HalfPlaneH2Space.eval ((hardyConj T).adjoint
        (HalfPlaneH2Space.reproducingKernel w)) z =
        h z * HalfPlaneH2Space.eval (HalfPlaneH2Space.reproducingKernel w) (φ z) := by
    intro w hw z hz
    let K := HalfPlaneH2Space.reproducingKernel w
    have heq := eqOn_of_isInHalfPlaneSmirnov_of_not_isHalfPlaneBlaschkeSeq
      (HalfPlaneH2Space.isInHalfPlaneSmirnov_canonicalExt ((hardyConj T).adjoint K))
      (isInHalfPlaneSmirnov_mul_reproducingKernel_comp hpair.1 hpair.2.1 hw)
      injective_nat_add_half not_isHalfPlaneBlaschkeSeq_nat_add_half
      (fun n ↦ by simpa using nat_add_half_mem_openRightHalfPlane n)
      (fun n ↦ by
        have hn_mem := nat_add_half_mem_openRightHalfPlane n
        simp only [ofReal_natCast]
        rw [HalfPlaneH2Space.canonicalExt_of_mem_openRightHalfPlane _ hn_mem,
          hardyConj_adjoint_eval_nat_add_half (hT n) K,
          HalfPlaneH2Space.canonicalExt_of_mem_openRightHalfPlane K (hpair.2.1.mapsTo hn_mem)]
        by_cases hcn : c n = 0
        · rw [hpair.2.2.1 n, hcn, star_zero, zero_mul, zero_mul]
        · rw [hpair.2.2.1 n, hpair.2.2.2 n hcn]) hz
    dsimp only at heq
    rwa [HalfPlaneH2Space.canonicalExt_of_mem_openRightHalfPlane _ hz,
      HalfPlaneH2Space.canonicalExt_of_mem_openRightHalfPlane K (hpair.2.1.mapsTo hz)] at heq
  let L₁ : HalfPlaneH2Space →L[ℂ] ℂ :=
    (HalfPlaneH2Space.evalCLM s).comp (hardyConj T).adjoint
  let L₂ : HalfPlaneH2Space →L[ℂ] ℂ := h s • HalfPlaneH2Space.evalCLM (φ s)
  have hL_eq : L₁ G = L₂ G := by
    have hG_mem : G ∈ (Submodule.span ℂ
        (HalfPlaneH2Space.reproducingKernel '' openRightHalfPlane)).topologicalClosure := by
      rw [HalfPlaneH2Space.topologicalClosure_span_reproducingKernel]; trivial
    refine (isClosed_eq L₁.continuous L₂.continuous).closure_subset_iff.mpr (fun F hF ↦ ?_) hG_mem
    refine Submodule.span_induction (p := fun F _ ↦ L₁ F = L₂ F) ?_ (by simp)
      (fun x y _ _ hx hy ↦ by rw [map_add, map_add, hx, hy])
      (fun a x _ hx ↦ by rw [map_smul, map_smul, hx]) hF
    rintro _ ⟨w, hw, rfl⟩
    simp only [L₁, L₂, ContinuousLinearMap.comp_apply, smul_apply, smul_eq_mul,
      HalfPlaneH2Space.evalCLM_apply hs,
      HalfPlaneH2Space.evalCLM_apply (hpair.2.1.mapsTo hs)]
    exact hkernel w hw s hs
  simpa [L₁, L₂, HalfPlaneH2Space.evalCLM_apply hs,
    HalfPlaneH2Space.evalCLM_apply (hpair.2.1.mapsTo hs)] using hL_eq

/-- Boundary trace identity $(T_0^* k_w)(i\omega) = h(i\omega)\,k_w(\varphi(i\omega))$ a.e. on
$\mathbb{R}$. -/
theorem hardyConj_adjoint_canonicalExt_reproducingKernel_ae
    {T : Lp ℂ 2 unitIntervalMeasure →L[ℂ] Lp ℂ 2 unitIntervalMeasure}
    {c p : ℕ → ℂ} {hp : ∀ n : ℕ, -1 / 2 < (p n).re} (hT : IsMonomialOperator T c p hp)
    {h φ : ℂ → ℂ} (hpair : IsMonomialSymbolPair c p h φ) {w : ℂ} (hw : w ∈ openRightHalfPlane) :
    ∀ᵐ ω : ℝ,
      HalfPlaneH2Space.canonicalExt
        ((hardyConj T).adjoint (HalfPlaneH2Space.reproducingKernel w)) (I * (ω : ℂ)) =
        h (I * (ω : ℂ)) * HalfPlaneH2Space.canonicalExt
          (HalfPlaneH2Space.reproducingKernel w) (φ (I * (ω : ℂ))) := by
  let K := HalfPlaneH2Space.reproducingKernel w
  refine (HalfPlaneH2Space.isInHalfPlaneSmirnov_canonicalExt _).ae_eq_boundary_of_eqOn
    (isInHalfPlaneSmirnov_mul_reproducingKernel_comp hpair.1 hpair.2.1 hw) fun s hs ↦ ?_
  dsimp only
  rw [HalfPlaneH2Space.canonicalExt_of_mem_openRightHalfPlane _ hs,
    HalfPlaneH2Space.canonicalExt_of_mem_openRightHalfPlane K (hpair.2.1.mapsTo hs)]
  exact hardyConj_adjoint_eval_eq_weightedComp hT hpair K hs

/-- Converse transfer: if $(W G)(s) = h(s)\,G(\varphi(s))$ on $\mathbb{C}_+$ for a symbol pair
`(h, φ)` of `(c, p)`, then $U^{-1} W^* U$ is a bounded monomial operator with data `(c, p)`. -/
theorem isMonomialOperator_unitIntervalConj_adjoint
    {W : HalfPlaneH2Space →L[ℂ] HalfPlaneH2Space}
    {c p : ℕ → ℂ} (hp : ∀ n : ℕ, -1 / 2 < (p n).re)
    {h φ : ℂ → ℂ} (hpair : IsMonomialSymbolPair c p h φ)
    (hW : ∀ G : HalfPlaneH2Space, ∀ s ∈ openRightHalfPlane,
      HalfPlaneH2Space.eval (W G) s = h s * HalfPlaneH2Space.eval G (φ s)) :
    IsMonomialOperator (unitIntervalConj W.adjoint) c p hp := by
  intro n
  apply unitIntervalToHardyEquiv.injective
  rw [unitIntervalConj_apply, unitIntervalToHardyEquiv.apply_symm_apply,
    unitIntervalToHardyEquiv_natMonomialLp, map_smul, unitIntervalToHardyEquiv_monomialLp]
  refine ext_inner_right ℂ fun G ↦ ?_
  have hn_mem := nat_add_half_mem_openRightHalfPlane n
  have hp_mem : star (p n) + 1 / 2 ∈ openRightHalfPlane := by
    rw [mem_openRightHalfPlane_iff]
    simp only [add_re, star_def, conj_re, one_div, inv_re, re_ofNat, normSq_ofNat]
    linarith [hp n]
  rw [ContinuousLinearMap.adjoint_inner_left,
    HalfPlaneH2Space.inner_reproducingKernel_left hn_mem, hW G _ hn_mem, inner_smul_left,
    ← Complex.star_def, HalfPlaneH2Space.inner_reproducingKernel_left hp_mem]
  by_cases hcn : c n = 0
  · rw [hpair.2.2.1 n, hcn, star_zero, zero_mul, zero_mul]
  · rw [hpair.2.2.1 n, hpair.2.2.2 n hcn]

/-! ### 6. Constructive Symbol Pair for Affine-Index Monomial Operators -/

/-- Affine composition symbol $\varphi_{a, b}(s) = a s + \bigl(b + \frac{1 - a}{2}\bigr)$. -/
def affineMonomialSymbolPhi (a b : ℝ) (s : ℂ) : ℂ :=
  (a : ℂ) * s + ((b + (1 - a) / 2 : ℝ) : ℂ)

/-- Definitional formula for `affineMonomialSymbolPhi`. -/
theorem affineMonomialSymbolPhi_def (a b : ℝ) :
    affineMonomialSymbolPhi a b = fun s : ℂ ↦ (a : ℂ) * s + ((b + (1 - a) / 2 : ℝ) : ℂ) := by rfl

/-- Evaluation formula for `affineMonomialSymbolPhi`. -/
@[simp]
theorem affineMonomialSymbolPhi_apply (a b : ℝ) (s : ℂ) :
    affineMonomialSymbolPhi a b s = (a : ℂ) * s + ((b + (1 - a) / 2 : ℝ) : ℂ) := by rfl

/-- Interpolation identity $\varphi_{a, b}(n + 1/2) = a n + b + 1/2$. -/
theorem affineMonomialSymbolPhi_nat_add_half (a b : ℝ) (n : ℕ) :
    affineMonomialSymbolPhi a b ((n : ℂ) + 1 / 2) = ((a * (n : ℝ) + b : ℝ) : ℂ) + 1 / 2 := by
  rw [affineMonomialSymbolPhi_apply]; push_cast; ring

/-- `affineMonomialSymbolPhi a b` is a half-plane composition symbol iff $a \ge 0$,
$\beta = b + (1 - a)/2 \ge 0$, and $a > 0$ or $\beta > 0$. -/
theorem isHalfPlaneCompositionSymbol_affineMonomialSymbolPhi_iff (a b : ℝ) :
    IsHalfPlaneCompositionSymbol (affineMonomialSymbolPhi a b) ↔
      0 ≤ a ∧ 0 ≤ b + (1 - a) / 2 ∧ (0 < a ∨ 0 < b + (1 - a) / 2) := by
  let β : ℝ := b + (1 - a) / 2
  constructor
  · intro hφ
    have hpos_all : ∀ x : ℝ, 0 < x → 0 < a * x + β := fun x hx ↦ by
      have hx_mem : (x : ℂ) ∈ openRightHalfPlane := by rwa [mem_openRightHalfPlane_iff, ofReal_re]
      simpa [affineMonomialSymbolPhi_apply, β] using
        mem_openRightHalfPlane_iff.mp (hφ.mapsTo hx_mem)
    have ha : 0 ≤ a := by
      by_contra ha_neg; push Not at ha_neg
      have h := hpos_all ((|β| + 1) / (-a)) (div_pos (by positivity) (neg_pos.mpr ha_neg))
      have hmul : a * ((|β| + 1) / (-a)) = -(|β| + 1) := by field_simp [ha_neg.ne]
      linarith [le_abs_self β]
    have hβ : 0 ≤ β := by
      by_contra hβ_neg; push Not at hβ_neg
      by_cases ha0 : a = 0
      · linarith [hpos_all 1 one_pos]
      · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        have h := hpos_all ((-β) / (2 * a)) (div_pos (neg_pos.mpr hβ_neg) (by positivity))
        have hmul : a * ((-β) / (2 * a)) = -β / 2 := by field_simp [ha_pos.ne']
        linarith
    have hpos : 0 < a ∨ 0 < β := by
      by_contra h0; push Not at h0
      linarith [le_antisymm h0.1 ha, le_antisymm h0.2 hβ, hpos_all 1 one_pos]
    exact ⟨ha, hβ, hpos⟩
  · rintro ⟨ha, hβ, hpos⟩
    have hcont : Continuous (affineMonomialSymbolPhi a b) := by
      rw [affineMonomialSymbolPhi_def]
      exact (continuous_const.mul continuous_id).add continuous_const
    have hmeas : AEStronglyMeasurable
        (fun ω : ℝ ↦ affineMonomialSymbolPhi a b (I * (ω : ℂ))) volume :=
      (hcont.comp (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable
    refine ⟨?_, ?_, hmeas,
      fun u _ hu_lim ↦ ⟨id, strictMono_id, Filter.Eventually.of_forall fun ω ↦ ?_⟩⟩
    · rw [affineMonomialSymbolPhi_def]
      exact ((differentiableOn_const _).mul differentiableOn_id).add (differentiableOn_const _)
    · intro s hs
      have hs_re : 0 < s.re := mem_openRightHalfPlane_iff.mp hs
      rw [mem_openRightHalfPlane_iff, affineMonomialSymbolPhi_apply]
      simp only [add_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
      rcases hpos with ha_pos | hβ_pos <;> nlinarith
    · have hpt : Tendsto (fun k : ℕ ↦ (u k : ℂ) + I * (ω : ℂ)) atTop (𝓝 (I * (ω : ℂ))) := by
        simpa using (Complex.continuous_ofReal.continuousAt.tendsto.comp hu_lim).add
          tendsto_const_nhds
      exact hcont.continuousAt.tendsto.comp hpt

/-- Constructive Smirnov weight $h_{T, a, b}(s) = (T_0^* k_1)(s)\,(\varphi_{a, b}(s) + 1)$. -/
def affineMonomialSymbolH
    (T : Lp ℂ 2 unitIntervalMeasure →L[ℂ] Lp ℂ 2 unitIntervalMeasure) (a b : ℝ) (s : ℂ) : ℂ :=
  HalfPlaneH2Space.canonicalExt
    ((hardyConj T).adjoint (HalfPlaneH2Space.reproducingKernel 1)) s *
    (affineMonomialSymbolPhi a b s + 1)

/-- Definitional formula for `affineMonomialSymbolH`. -/
theorem affineMonomialSymbolH_def
    (T : Lp ℂ 2 unitIntervalMeasure →L[ℂ] Lp ℂ 2 unitIntervalMeasure) (a b : ℝ) :
    affineMonomialSymbolH T a b = fun s : ℂ ↦
      HalfPlaneH2Space.canonicalExt
        ((hardyConj T).adjoint (HalfPlaneH2Space.reproducingKernel 1)) s *
        (affineMonomialSymbolPhi a b s + 1) := by rfl

/-- Evaluation formula for `affineMonomialSymbolH`. -/
@[simp]
theorem affineMonomialSymbolH_apply
    (T : Lp ℂ 2 unitIntervalMeasure →L[ℂ] Lp ℂ 2 unitIntervalMeasure) (a b : ℝ) (s : ℂ) :
    affineMonomialSymbolH T a b s =
      HalfPlaneH2Space.canonicalExt
        ((hardyConj T).adjoint (HalfPlaneH2Space.reproducingKernel 1)) s *
        (affineMonomialSymbolPhi a b s + 1) := by rfl

/-- `affineMonomialSymbolH T a b` belongs to `Complex.IsInHalfPlaneSmirnov` for all
$a, b \in \mathbb{R}$. -/
theorem isInHalfPlaneSmirnov_affineMonomialSymbolH
    (T : Lp ℂ 2 unitIntervalMeasure →L[ℂ] Lp ℂ 2 unitIntervalMeasure) (a b : ℝ) :
    IsInHalfPlaneSmirnov (affineMonomialSymbolH T a b) := by
  let G₁ : HalfPlaneH2Space :=
    (hardyConj T).adjoint (HalfPlaneH2Space.reproducingKernel 1)
  let β : ℝ := b + (1 - a) / 2
  have hG₁_sm := HalfPlaneH2Space.isInHalfPlaneSmirnov_canonicalExt G₁
  have hcont_aff : Continuous (fun s : ℂ ↦ affineMonomialSymbolPhi a b s + 1) := by
    rw [affineMonomialSymbolPhi_def]
    exact ((continuous_const.mul continuous_id).add continuous_const).add continuous_const
  have hdiff_aff : DifferentiableOn ℂ (fun s : ℂ ↦ affineMonomialSymbolPhi a b s + 1)
      openRightHalfPlane := by
    rw [affineMonomialSymbolPhi_def]
    exact (((differentiableOn_const _).mul differentiableOn_id).add
      (differentiableOn_const _)).add (differentiableOn_const _)
  have hlim : ∀ u : ℕ → ℝ, (∀ k : ℕ, 0 < u k) → Tendsto u atTop (𝓝 0) →
      ∃ sub : ℕ → ℕ, StrictMono sub ∧ ∀ᵐ ω : ℝ, Tendsto
        (fun k : ℕ ↦ affineMonomialSymbolH T a b ((u (sub k) : ℂ) + I * (ω : ℂ)))
        atTop (𝓝 (affineMonomialSymbolH T a b (I * (ω : ℂ)))) := by
    intro u hu_pos hu_lim
    obtain ⟨sub, hsub, hae⟩ := hG₁_sm.tendsto_boundary hu_pos hu_lim
    refine ⟨sub, hsub, ?_⟩
    filter_upwards [hae] with ω hω
    have hpt : Tendsto (fun k : ℕ ↦ (u (sub k) : ℂ) + I * (ω : ℂ)) atTop (𝓝 (I * (ω : ℂ))) := by
      simpa using (Complex.continuous_ofReal.continuousAt.tendsto.comp
        (hu_lim.comp hsub.tendsto_atTop)).add tendsto_const_nhds
    exact hω.mul (hcont_aff.continuousAt.tendsto.comp hpt)
  let m : ℂ → ℂ := fun s ↦ (affineMonomialSymbolPhi a b s + 1) / (s + 1)
  have hs1_ne : ∀ s ∈ openRightHalfPlane, s + 1 ≠ 0 := fun s hs h0 ↦ by
    have := congrArg Complex.re h0
    simp only [add_re, one_re, zero_re] at this; linarith [mem_openRightHalfPlane_iff.mp hs]
  have hm_diff : DifferentiableOn ℂ m openRightHalfPlane :=
    hdiff_aff.div (differentiableOn_id.add (differentiableOn_const 1)) hs1_ne
  have hm_le : ∀ s ∈ openRightHalfPlane, ‖m s‖ ≤ |a| + |β + 1 - a| := fun s hs ↦ by
    have hne := hs1_ne s hs
    have hsplit : m s = (a : ℂ) + ((β + 1 - a : ℝ) : ℂ) / (s + 1) := by
      dsimp [m, β]; rw [affineMonomialSymbolPhi_apply]; field_simp [hne]; push_cast; ring
    have hden : 1 ≤ ‖s + 1‖ := by
      calc (1 : ℝ) ≤ (s + 1).re := by simp; linarith [mem_openRightHalfPlane_iff.mp hs]
        _ ≤ ‖s + 1‖ := Complex.re_le_norm _
    rw [hsplit]
    calc ‖(a : ℂ) + ((β + 1 - a : ℝ) : ℂ) / (s + 1)‖
        ≤ ‖(a : ℂ)‖ + ‖((β + 1 - a : ℝ) : ℂ) / (s + 1)‖ := norm_add_le _ _
      _ = |a| + |β + 1 - a| / ‖s + 1‖ := by
          rw [Complex.norm_real, Real.norm_eq_abs, norm_div, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ |a| + |β + 1 - a| / 1 := by gcongr
      _ = |a| + |β + 1 - a| := by ring
  have hrat : HasHalfPlaneVerticalL2Bound
      (fun s : ℂ ↦ s ^ 0 * affineMonomialSymbolH T a b s / (s + 1) ^ 1) := by
    refine ((HalfPlaneH2Space.hasHalfPlaneVerticalL2Bound_eval G₁).mul_of_norm_le
      hm_diff hm_le).congr fun s hs ↦ ?_
    rw [pow_zero, pow_one, one_mul, affineMonomialSymbolH_apply,
      HalfPlaneH2Space.canonicalExt_of_mem_openRightHalfPlane G₁ hs]; dsimp [m]; ring
  exact IsInHalfPlaneSmirnov.of_rational_hasHalfPlaneVerticalL2Bound
    (hG₁_sm.differentiableOn.mul hdiff_aff) hlim hrat

/-- Interpolation formula $h_{T, a, b}(n + 1/2) = \overline{c_n}$. -/
theorem affineMonomialSymbolH_nat_add_half
    {T : Lp ℂ 2 unitIntervalMeasure →L[ℂ] Lp ℂ 2 unitIntervalMeasure}
    {c : ℕ → ℂ} {a b : ℝ} {ha : 0 ≤ a} {hb : -1 / 2 < b}
    (hT : IsAffineIndexMonomialOperator T c a b ha hb) (n : ℕ) :
    affineMonomialSymbolH T a b ((n : ℂ) + 1 / 2) = star (c n) := by
  have hn_mem := nat_add_half_mem_openRightHalfPlane n
  have h1_mem : (1 : ℂ) ∈ openRightHalfPlane := by rw [mem_openRightHalfPlane_iff]; norm_num
  have hp_mem : star (((a * (n : ℝ) + b : ℝ) : ℂ)) + 1 / 2 ∈ openRightHalfPlane := by
    rw [mem_openRightHalfPlane_iff]
    simp only [add_re, star_def, conj_re, ofReal_re, one_div, inv_re, re_ofNat, normSq_ofNat]
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hden_ne : affineMonomialSymbolPhi a b ((n : ℂ) + 1 / 2) + 1 ≠ 0 := by
    rw [affineMonomialSymbolPhi_nat_add_half]; intro h0
    have hre := congrArg Complex.re h0
    simp only [add_re, ofReal_re, one_div, inv_re, re_ofNat, normSq_ofNat, one_re,
      zero_re] at hre
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  rw [affineMonomialSymbolH_apply,
    HalfPlaneH2Space.canonicalExt_of_mem_openRightHalfPlane _ hn_mem,
    hardyConj_adjoint_eval_nat_add_half (hT n),
    HalfPlaneH2Space.reproducingKernel_eval h1_mem hp_mem,
    show star (((a * (n : ℝ) + b : ℝ) : ℂ)) + 1 / 2 + star (1 : ℂ) =
      affineMonomialSymbolPhi a b ((n : ℂ) + 1 / 2) + 1 by
        rw [affineMonomialSymbolPhi_nat_add_half, star_one, Complex.star_def, Complex.conj_ofReal],
    mul_assoc, inv_mul_cancel₀ hden_ne, mul_one]

/-- **Constructive affine-index symbol theorem**: every bounded affine-index monomial operator
$T(x^n) = c_n x^{a n + b}$ with $a \ge 0$, $\beta = b + (1 - a)/2 \ge 0$, and $a > 0$ or
$\beta > 0$ admits the explicit monomial symbol pair
`(affineMonomialSymbolH T a b, affineMonomialSymbolPhi a b)`. -/
theorem isMonomialSymbolPair_affine
    {T : Lp ℂ 2 unitIntervalMeasure →L[ℂ] Lp ℂ 2 unitIntervalMeasure}
    {c : ℕ → ℂ} {a b : ℝ} (ha : 0 ≤ a) (hβ : 0 ≤ b + (1 - a) / 2)
    (hpos : 0 < a ∨ 0 < b + (1 - a) / 2) (hb : -1 / 2 < b)
    (hT : IsAffineIndexMonomialOperator T c a b ha hb) :
    IsMonomialSymbolPair c (fun n : ℕ ↦ ((a * (n : ℝ) + b : ℝ) : ℂ))
      (affineMonomialSymbolH T a b) (affineMonomialSymbolPhi a b) := by
  refine ⟨isInHalfPlaneSmirnov_affineMonomialSymbolH T a b,
    (isHalfPlaneCompositionSymbol_affineMonomialSymbolPhi_iff a b).mpr ⟨ha, hβ, hpos⟩,
    affineMonomialSymbolH_nat_add_half hT, fun n _ ↦ ?_⟩
  rw [affineMonomialSymbolPhi_nat_add_half, Complex.star_def, Complex.conj_ofReal]

end Papers.arxiv_2212_02172

end
