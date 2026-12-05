module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Grabchak, Piergiacomo Sabino,
   "Efficient Simulation of $p$-Tempered $\alpha$-Stable OU Processes", arXiv:2203.00635,
   https://arxiv.org/abs/2203.00635. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_00635.OUProcesses
public import Papers.arxiv_2203_00635.GGSM

import PaperLib.Probability.LevyProcess.ConvSemigroup
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Exponential
import TauCeti.Probability.Independence.InfinitePi

/-!
# OUTS Transition Law for $\alpha < 0$, $p$-RDTS Specialization, and Non-Degenerate Witnesses

Formalization under standard Lean axioms of Section 4 (L622–639, proof L1097–1110) of
`arXiv:2203.00635v1`:
- Theorem 4.3: compound Poisson transition decomposition of
  a $d$-dimensional OUTS process when $\alpha < 0$ using the difference generalized gamma
  distribution $\mathrm{DGGa}(|\alpha|, p, e^{\lambda t})$;
- Remark 2: almost-sure Dirac reduction $V = 1/\beta$ for $p$-RDTS
  Rosiński measures and classical tempered stable ($p = 1$) specialization;
- Unconditional non-degenerate intended-domain joint-hypothesis witnesses for `IsOUTSProcess` and
  `IsTSOUProcess` constructed from an explicit càdlàg compound Poisson Lévy process.
-/

public section
noncomputable section

namespace Papers.arxiv_2203_00635

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Real InnerProductSpace Topology ProbabilityTheory

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ### Section 1: Theorem 4.3 — OUTS Transition Decomposition for $\alpha < 0$ -/

/-- Jump distribution of the compound Poisson innovation in an OUTS process with $\alpha < 0$:
the law of $V \cdot W$ for independent $V \sim R^1$ and $W \sim \mathrm{DGGa}(|\alpha|, p,
e^{\lambda t})$. -/
def outsNegJumpMeasure {d : ℕ} (lam α p t : ℝ) (R : Measure (EuclideanSpace ℝ (Fin d))) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  ((normalizedMeasure R).prod (dggaMeasure |α| p (Real.exp (lam * t)))).map fun q ↦ q.2 • q.1

theorem outsNegJumpMeasure_def {d : ℕ} (lam α p t : ℝ) (R : Measure (EuclideanSpace ℝ (Fin d))) :
    outsNegJumpMeasure lam α p t R =
      ((normalizedMeasure R).prod (dggaMeasure |α| p (Real.exp (lam * t)))).map
        fun q ↦ q.2 • q.1 := by rfl

/-- For $\lambda, p, t > 0$, $\alpha < 0$, and nonzero finite $R$, `outsNegJumpMeasure` is a
probability measure. -/
theorem isProbabilityMeasure_outsNegJumpMeasure {d : ℕ} {lam α p t : ℝ} (hlam : 0 < lam)
    (hα : α < 0) (hp : 0 < p) (ht : 0 < t) {R : Measure (EuclideanSpace ℝ (Fin d))}
    [IsFiniteMeasure R] (hR0 : R ≠ 0) :
    IsProbabilityMeasure (outsNegJumpMeasure lam α p t R) := by
  have : IsProbabilityMeasure (normalizedMeasure R) := isProbabilityMeasure_normalizedMeasure R hR0
  have : IsProbabilityMeasure (dggaMeasure |α| p (Real.exp (lam * t))) :=
    isProbabilityMeasure_dggaMeasure (abs_pos.mpr hα.ne) hp
      (Real.one_lt_exp_iff.mpr (mul_pos hlam ht))
  rw [outsNegJumpMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff
    (continuous_snd.smul continuous_fst).measurable.aemeasurable).mpr inferInstance

/-- Poisson intensity $p^{-1} \lambda t \Gamma(|\alpha|/p) R(\mathbb{R}^d)$ of the OUTS
transition law when $\alpha < 0$. -/
def outsNegPoissonRate {d : ℕ} (lam α p t : ℝ) (R : Measure (EuclideanSpace ℝ (Fin d))) : ℝ :=
  p⁻¹ * lam * t * Real.Gamma (|α| / p) * R.real univ

theorem outsNegPoissonRate_def {d : ℕ} (lam α p t : ℝ) (R : Measure (EuclideanSpace ℝ (Fin d))) :
    outsNegPoissonRate lam α p t R = p⁻¹ * lam * t * Real.Gamma (|α| / p) * R.real univ := by rfl

/-- Transition decomposition law of Theorem 4.3: point mass at
$e^{-\lambda t} y + (1 - e^{-\lambda t}) b$ convolved with the compound Poisson law of intensity
`outsNegPoissonRate` and jump law `outsNegJumpMeasure`. -/
def outsNegTransitionDecompMeasure {d : ℕ} (lam α p : ℝ) (R : Measure (EuclideanSpace ℝ (Fin d)))
    (b : EuclideanSpace ℝ (Fin d)) (t : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  Measure.dirac (Real.exp (-lam * t) • y + (1 - Real.exp (-lam * t)) • b) ∗
    TauCeti.Probability.compoundPoissonMeasure
      (Real.toNNReal (outsNegPoissonRate lam α p t R))
      (outsNegJumpMeasure lam α p t R)

theorem outsNegTransitionDecompMeasure_def {d : ℕ} (lam α p : ℝ)
    (R : Measure (EuclideanSpace ℝ (Fin d))) (b : EuclideanSpace ℝ (Fin d))
    (t : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    outsNegTransitionDecompMeasure lam α p R b t y =
      Measure.dirac (Real.exp (-lam * t) • y + (1 - Real.exp (-lam * t)) • b) ∗
        TauCeti.Probability.compoundPoissonMeasure
          (Real.toNNReal (outsNegPoissonRate lam α p t R))
          (outsNegJumpMeasure lam α p t R) := by rfl

private lemma isRosinskiMeasure_of_ofReal_smul {d : ℕ} {α lam : ℝ} (hlam : 0 < lam)
    {R : Measure (Euc d)} (h : IsRosinskiMeasure α (ENNReal.ofReal lam • R)) :
    IsRosinskiMeasure α R := by
  have h' := h.ofReal_smul lam⁻¹
  rw [smul_smul, ← ENNReal.ofReal_mul (inv_nonneg.mpr hlam.le), inv_mul_cancel₀ hlam.ne',
    ENNReal.ofReal_one, one_smul] at h'
  exact h'

private lemma dggaPDF_mul_rate_eq_inv_integral {lam α p t v : ℝ} (hlam : 0 < lam) (hα : α < 0)
    (hp : 0 < p) (ht : 0 < t) (hv : 0 < v) :
    p⁻¹ * lam * t * Real.Gamma (|α| / p) * dggaPDF |α| p (Real.exp (lam * t)) v =
      v⁻¹ * ∫ u in Ioo v (v * Real.exp (lam * t)), u ^ (-1 - α) * Real.exp (-(u ^ p)) := by
  have hα_abs : |α| = -α := abs_of_neg hα
  have hα_pos : 0 < |α| := abs_pos.mpr hα.ne
  have hlt : 0 < lam * t := mul_pos hlam ht
  have hη : 1 < Real.exp (lam * t) := Real.one_lt_exp_iff.mpr hlt
  have hG : Real.Gamma (|α| / p) ≠ 0 := (Real.Gamma_pos_of_pos (div_pos hα_pos hp)).ne'
  rw [dggaPDF_apply, ite_eq_left_iff.mpr fun hn ↦ (hn ⟨hα_pos, hp, hη, hv⟩).elim,
    Real.log_exp]
  have hcongr : ∫ u in Ioo v (v * Real.exp (lam * t)), ggaPDF |α| p 1 u =
      (p / Real.Gamma (|α| / p)) *
        ∫ u in Ioo v (v * Real.exp (lam * t)), u ^ (-1 - α) * Real.exp (-(u ^ p)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    rw [ggaPDF_of_pos hα_pos hp one_pos (hv.trans hu.1), Real.one_rpow, mul_one, mul_one,
      hα_abs, show -α - 1 = -1 - α by ring, mul_assoc]
  rw [hcongr]
  field_simp [hp.ne', hlam.ne', ht.ne', hG, hv.ne']

private lemma norm_exp_inner_sub_one_le {d : ℕ} (z x : Euc d) :
    ‖Complex.exp ((⟪z, x⟫_ℝ : ℂ) * Complex.I) - 1‖ ≤ 2 := by
  calc ‖Complex.exp ((⟪z, x⟫_ℝ : ℂ) * Complex.I) - 1‖
      ≤ ‖Complex.exp ((⟪z, x⟫_ℝ : ℂ) * Complex.I)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = 1 + 1 := by rw [Complex.norm_exp_ofReal_mul_I, norm_one]
    _ = 2 := by norm_num

/-- Characteristic function of `outsNegTransitionDecompMeasure` in integral form matching the
proof of Theorem 4.3 (L1097–1110). -/
theorem charFun_outsNegTransitionDecompMeasure {d : ℕ} {lam α p : ℝ} (hlam : 0 < lam)
    (hα : α < 0) (hp : 0 < p) {R : Measure (EuclideanSpace ℝ (Fin d))}
    (hR : IsRosinskiMeasure α R) (hR0 : R ≠ 0) (b : EuclideanSpace ℝ (Fin d))
    {t : ℝ} (ht : 0 < t) (y z : EuclideanSpace ℝ (Fin d)) :
    charFun (outsNegTransitionDecompMeasure lam α p R b t y) z =
      Complex.exp ((⟪Real.exp (-lam * t) • y + (1 - Real.exp (-lam * t)) • b, z⟫_ℝ : ℂ) *
        Complex.I +
        ∫ x, (∫ v in Ioi (0 : ℝ),
          tsPsi α z (v • x) *
            ((v⁻¹ * ∫ u in Ioo v (v * Real.exp (lam * t)),
              u ^ (-1 - α) * Real.exp (-(u ^ p)) : ℝ) : ℂ)) ∂R) := by
  have := hR.isFiniteMeasure
  have hα_pos : 0 < |α| := abs_pos.mpr hα.ne
  have hη : 1 < Real.exp (lam * t) := Real.one_lt_exp_iff.mpr (mul_pos hlam ht)
  have : IsProbabilityMeasure (normalizedMeasure R) := isProbabilityMeasure_normalizedMeasure R hR0
  have : IsProbabilityMeasure (dggaMeasure |α| p (Real.exp (lam * t))) :=
    isProbabilityMeasure_dggaMeasure hα_pos hp hη
  have : IsProbabilityMeasure (outsNegJumpMeasure lam α p t R) :=
    isProbabilityMeasure_outsNegJumpMeasure hlam hα hp ht hR0
  have hR_pos : 0 < R.real univ :=
    ENNReal.toReal_pos (Measure.measure_univ_ne_zero.mpr hR0) (measure_ne_top R univ)
  have hrate_nn : 0 ≤ outsNegPoissonRate lam α p t R := by
    rw [outsNegPoissonRate_def]
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (inv_nonneg.mpr hp.le) hlam.le) ht.le)
      (Real.Gamma_pos_of_pos (div_pos hα_pos hp)).le) hR_pos.le
  rw [outsNegTransitionDecompMeasure_def, charFun_conv, charFun_dirac,
    TauCeti.Probability.charFun_compoundPoissonMeasure, ← Complex.exp_add]
  congr 1; congr 1
  rw [Real.coe_toNNReal _ hrate_nn, outsNegJumpMeasure_def]
  have hf_cont : Continuous fun u : Euc d ↦ Complex.exp ((⟪z, u⟫_ℝ : ℂ) * Complex.I) - 1 :=
    (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
      ((innerSL ℝ z).continuous)).mul continuous_const)).sub continuous_const
  have hmeas_smul : Measurable fun q : Euc d × ℝ ↦ q.2 • q.1 :=
    (continuous_snd.smul continuous_fst).measurable
  have hmap : ∫ u, (Complex.exp ((⟪u, z⟫_ℝ : ℂ) * Complex.I) - 1) ∂
      (((normalizedMeasure R).prod (dggaMeasure |α| p (Real.exp (lam * t)))).map
        fun q ↦ q.2 • q.1) =
      ∫ x, (∫ v, (Complex.exp ((⟪z, v • x⟫_ℝ : ℂ) * Complex.I) - 1) ∂
        (dggaMeasure |α| p (Real.exp (lam * t)))) ∂(normalizedMeasure R) := by
    have hcomm : (fun u : Euc d ↦ Complex.exp ((⟪u, z⟫_ℝ : ℂ) * Complex.I) - 1) =
        fun u ↦ Complex.exp ((⟪z, u⟫_ℝ : ℂ) * Complex.I) - 1 := by
      ext u; rw [real_inner_comm]
    rw [hcomm, integral_map hmeas_smul.aemeasurable hf_cont.aestronglyMeasurable]
    exact integral_prod _ (Integrable.of_bound
      (hf_cont.comp (continuous_snd.smul continuous_fst)).aestronglyMeasurable 2
      (ae_of_all _ fun q ↦ norm_exp_inner_sub_one_le z (q.2 • q.1)))
  have hchar_eq : charFun (((normalizedMeasure R).prod
        (dggaMeasure |α| p (Real.exp (lam * t)))).map fun q ↦ q.2 • q.1) z - 1 =
      ∫ u, (Complex.exp ((⟪u, z⟫_ℝ : ℂ) * Complex.I) - 1) ∂
        (((normalizedMeasure R).prod (dggaMeasure |α| p (Real.exp (lam * t)))).map
          fun q ↦ q.2 • q.1) := by
    have hν : IsProbabilityMeasure (((normalizedMeasure R).prod
        (dggaMeasure |α| p (Real.exp (lam * t)))).map fun q ↦ q.2 • q.1) := by
      rw [← outsNegJumpMeasure_def]; infer_instance
    have hint : Integrable (fun u : Euc d ↦ Complex.exp ((⟪u, z⟫_ℝ : ℂ) * Complex.I))
        (((normalizedMeasure R).prod (dggaMeasure |α| p (Real.exp (lam * t)))).map
          fun q ↦ q.2 • q.1) :=
      Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun u ↦ by
        rw [real_inner_comm, Complex.norm_exp_ofReal_mul_I])
    rw [charFun_apply, integral_sub hint (integrable_const 1)]
    simp
  rw [hchar_eq, hmap, normalizedMeasure_def, integral_smul_measure]
  simp only [ENNReal.toReal_inv, Complex.real_smul, outsNegPoissonRate_def]
  rw [← mul_assoc,
    show ((p⁻¹ * lam * t * Real.Gamma (|α| / p) * R.real univ : ℝ) : ℂ) *
        (((R univ).toReal⁻¹ : ℝ) : ℂ) =
        ((p⁻¹ * lam * t * Real.Gamma (|α| / p) : ℝ) : ℂ) by
      rw [← Complex.ofReal_mul]; congr 1
      have hRu : (R univ).toReal ≠ 0 := by
        simpa [measureReal_def] using hR_pos.ne'
      rw [measureReal_def]
      field_simp [hRu]]
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [dggaMeasure_def, integral_withDensity_eq_integral_toReal_smul
    ((measurable_dggaPDF _ _ _).ennreal_ofReal) (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have hsupp : ∫ v, (ENNReal.ofReal (dggaPDF |α| p (Real.exp (lam * t)) v)).toReal •
        (Complex.exp ((⟪z, v • x⟫_ℝ : ℂ) * Complex.I) - 1) =
      ∫ v in Ioi (0 : ℝ), (dggaPDF |α| p (Real.exp (lam * t)) v : ℂ) *
        (Complex.exp ((⟪z, v • x⟫_ℝ : ℂ) * Complex.I) - 1) := by
    rw [← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (dggaPDF_nonneg _ _ _ _), Complex.real_smul]
    by_cases hv : 0 < v
    · rw [indicator_of_mem hv]
    · rw [indicator_of_notMem hv, dggaPDF_apply,
        ite_eq_right_iff.mpr fun h ↦ (hv h.2.2.2).elim, Complex.ofReal_zero, zero_mul]
  rw [hsupp, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun v hv ↦ ?_
  have hpsi : tsPsi α z (v • x) = Complex.exp ((⟪z, v • x⟫_ℝ : ℂ) * Complex.I) - 1 := by
    rw [tsPsi_apply, ite_eq_right_iff.mpr fun h ↦ by linarith, sub_zero]
  rw [hpsi, ← mul_assoc, ← Complex.ofReal_mul, dggaPDF_mul_rate_eq_inv_integral hlam hα hp ht hv,
    mul_comm]

private lemma intervalIntegral_lam_mul_exp_neg {lam t : ℝ} (hlam : 0 < lam) :
    lam * ∫ s in (0 : ℝ)..t, Real.exp (-lam * s) = 1 - Real.exp (-lam * t) := by
  have hd : ∀ s ∈ uIcc (0 : ℝ) t,
      HasDerivAt (fun x : ℝ ↦ -Real.exp (-lam * x) / lam) (Real.exp (-lam * s)) s := fun s _ ↦ by
    have hd1 : HasDerivAt (fun x : ℝ ↦ -lam * x) (-lam) s := by
      simpa [mul_one] using (hasDerivAt_id s).const_mul (-lam)
    convert (hd1.exp.neg).div_const lam using 1; field_simp [hlam.ne']
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 t)]
  simp only [mul_zero, Real.exp_zero]; field_simp [hlam.ne']; ring

private lemma setIntegral_radial_exp_scale {lam α p t v : ℝ} (hlam : 0 < lam) (ht : 0 < t)
    (hv : 0 < v) :
    ∫ s in Ioo (0 : ℝ) t,
        lam * Real.exp (lam * s) *
          ((Real.exp (lam * s) * v) ^ (-1 - α) * Real.exp (-((Real.exp (lam * s) * v) ^ p))) =
      v⁻¹ * ∫ u in Ioo v (v * Real.exp (lam * t)), u ^ (-1 - α) * Real.exp (-(u ^ p)) := by
  have hle : v ≤ v * Real.exp (lam * t) :=
    le_mul_of_one_le_right hv.le (Real.one_le_exp (mul_pos hlam ht).le)
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.le,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hle]
  let g : ℝ → ℝ := fun u ↦ u ^ (-1 - α) * Real.exp (-(u ^ p))
  let φ : ℝ → ℝ := fun s ↦ v * Real.exp (lam * s)
  have hφ_deriv : ∀ s ∈ uIcc (0 : ℝ) t, HasDerivAt φ (v * lam * Real.exp (lam * s)) s :=
    fun s _ ↦ by
      have hd1 : HasDerivAt (fun x : ℝ ↦ lam * x) lam s := by
        simpa [mul_one] using (hasDerivAt_id s).const_mul lam
      convert (hd1.exp).const_mul v using 1; ring
  have hφ'_cont : ContinuousOn (fun s : ℝ ↦ v * lam * Real.exp (lam * s)) (uIcc 0 t) :=
    (continuous_const.mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousOn
  have hg_cont : ContinuousOn g (φ '' uIcc 0 t) := by
    refine ContinuousOn.mul ?_ ?_
    · exact ContinuousOn.rpow_const continuousOn_id fun u hu ↦ by
        rcases hu with ⟨s, _, rfl⟩; exact Or.inl (mul_pos hv (Real.exp_pos _)).ne'
    · exact Real.continuous_exp.comp_continuousOn
        ((ContinuousOn.rpow_const continuousOn_id fun u hu ↦ by
          rcases hu with ⟨s, _, rfl⟩; exact Or.inl (mul_pos hv (Real.exp_pos _)).ne').neg)
  have hsub := intervalIntegral.integral_comp_mul_deriv' hφ_deriv hφ'_cont hg_cont
  simp only [φ, mul_zero, Real.exp_zero, mul_one, Function.comp_def] at hsub
  have heq : (fun s : ℝ ↦ lam * Real.exp (lam * s) *
      ((Real.exp (lam * s) * v) ^ (-1 - α) * Real.exp (-((Real.exp (lam * s) * v) ^ p)))) =
      fun s ↦ v⁻¹ * (g (v * Real.exp (lam * s)) * (v * lam * Real.exp (lam * s))) := by
    ext s; dsimp only [g]; rw [mul_comm (Real.exp (lam * s)) v]; field_simp [hv.ne']
  rw [heq, intervalIntegral.integral_const_mul, hsub]

private lemma integrable_outsNeg_inner {d : ℕ} {lam α p t : ℝ} (hlam : 0 < lam) (hα : α < 0)
    (hp : 0 < p) (_ht : 0 < t) (z x : Euc d) :
    Integrable
      (Function.uncurry fun s v : ℝ ↦
        tsPsi α z (v • x) *
          ((lam * Real.exp (lam * s) *
            ((Real.exp (lam * s) * v) ^ (-1 - α) *
              Real.exp (-((Real.exp (lam * s) * v) ^ p))) : ℝ) : ℂ))
      ((volume.restrict (Ioo (0 : ℝ) t)).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  have hs_pos : 0 < -α := neg_pos.mpr hα
  have hI_val : ∫ u in Ioi (0 : ℝ), u ^ (-1 - α) * Real.exp (-(u ^ p)) =
      p⁻¹ * Real.Gamma ((-α) / p) := by
    simpa [show -1 - α = (-α) - 1 by ring] using
      integral_rpow_sub_one_mul_exp_neg_rpow hp hs_pos
  have hI_pos : 0 < p⁻¹ * Real.Gamma ((-α) / p) :=
    mul_pos (inv_pos.mpr hp) (Real.Gamma_pos_of_pos (div_pos hs_pos hp))
  have hI_int : IntegrableOn (fun u : ℝ ↦ u ^ (-1 - α) * Real.exp (-(u ^ p))) (Ioi 0) := by
    by_contra hni; exact hI_pos.ne' (hI_val ▸ MeasureTheory.integral_undef hni)
  have hmeas : Measurable (Function.uncurry fun s v : ℝ ↦
      tsPsi α z (v • x) *
        ((lam * Real.exp (lam * s) *
          ((Real.exp (lam * s) * v) ^ (-1 - α) *
            Real.exp (-((Real.exp (lam * s) * v) ^ p))) : ℝ) : ℂ)) := by
    have hpsi_m : Measurable fun q : ℝ × ℝ ↦ tsPsi α z (q.2 • x) := by
      have hc : Continuous fun q : ℝ × ℝ ↦
          Complex.exp ((⟪z, q.2 • x⟫_ℝ : ℂ) * Complex.I) - 1 :=
        (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
          ((innerSL ℝ z).continuous.comp (continuous_snd.smul continuous_const))).mul
          continuous_const)).sub continuous_const
      convert hc.measurable using 1
      ext q; rw [tsPsi_apply, ite_eq_right_iff.mpr fun h ↦ by linarith, sub_zero]
    refine hpsi_m.mul (Complex.continuous_ofReal.measurable.comp ?_)
    fun_prop
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm, lintegral_prod _ hmeas.norm.ennreal_ofReal.aemeasurable]
  have hbound : ∀ s ∈ Ioo (0 : ℝ) t,
      (∫⁻ v in Ioi (0 : ℝ),
        ENNReal.ofReal ‖tsPsi α z (v • x) *
          ((lam * Real.exp (lam * s) *
            ((Real.exp (lam * s) * v) ^ (-1 - α) *
              Real.exp (-((Real.exp (lam * s) * v) ^ p))) : ℝ) : ℂ)‖) ≤
      ENNReal.ofReal (2 * lam * (p⁻¹ * Real.Gamma ((-α) / p))) := by
    intro s _
    have hscale : ∫⁻ v in Ioi (0 : ℝ),
        ENNReal.ofReal (Real.exp (lam * s) *
          ((Real.exp (lam * s) * v) ^ (-1 - α) * Real.exp (-((Real.exp (lam * s) * v) ^ p)))) =
        ENNReal.ofReal (p⁻¹ * Real.Gamma ((-α) / p)) := by
      have hint_s : IntegrableOn (fun v : ℝ ↦ Real.exp (lam * s) *
          ((Real.exp (lam * s) * v) ^ (-1 - α) * Real.exp (-((Real.exp (lam * s) * v) ^ p))))
          (Ioi 0) := by
        have hcomp := (integrableOn_Ioi_comp_mul_left_iff
          (fun u : ℝ ↦ u ^ (-1 - α) * Real.exp (-(u ^ p))) 0 (Real.exp_pos (lam * s))).mpr
          (by simpa [mul_zero] using hI_int)
        exact hcomp.const_mul _
      have hval_s : ∫ v in Ioi (0 : ℝ), Real.exp (lam * s) *
          ((Real.exp (lam * s) * v) ^ (-1 - α) * Real.exp (-((Real.exp (lam * s) * v) ^ p))) =
          p⁻¹ * Real.Gamma ((-α) / p) := by
        rw [integral_const_mul]
        have hsub := integral_comp_mul_left_Ioi'
          (fun u : ℝ ↦ u ^ (-1 - α) * Real.exp (-(u ^ p))) 0 (Real.exp_pos (lam * s))
        rw [mul_zero, smul_eq_mul, hI_val] at hsub
        exact hsub
      rw [← ofReal_integral_eq_lintegral_ofReal hint_s ((ae_restrict_iff' measurableSet_Ioi).mpr
        (ae_of_all _ fun v hv ↦ mul_nonneg (Real.exp_nonneg _)
          (mul_nonneg (Real.rpow_nonneg (mul_pos (Real.exp_pos _) hv).le _) (Real.exp_nonneg _)))),
        hval_s]
    calc ∫⁻ v in Ioi (0 : ℝ), ENNReal.ofReal ‖tsPsi α z (v • x) * _‖
        ≤ ∫⁻ v in Ioi (0 : ℝ),
            ENNReal.ofReal (2 * lam) * ENNReal.ofReal (Real.exp (lam * s) *
              ((Real.exp (lam * s) * v) ^ (-1 - α) *
                Real.exp (-((Real.exp (lam * s) * v) ^ p)))) := by
          refine setLIntegral_mono' measurableSet_Ioi fun v hv ↦ ?_
          rw [← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg
            (mul_nonneg hlam.le (Real.exp_nonneg _))
            (mul_nonneg (Real.rpow_nonneg (mul_pos (Real.exp_pos _) hv).le _)
              (Real.exp_nonneg _)))]
          have hpsi : ‖tsPsi α z (v • x)‖ ≤ 2 := by
            rw [tsPsi_apply, ite_eq_right_iff.mpr fun h ↦ by linarith, sub_zero]
            exact norm_exp_inner_sub_one_le z (v • x)
          calc ‖tsPsi α z (v • x)‖ *
                (lam * Real.exp (lam * s) *
                  ((Real.exp (lam * s) * v) ^ (-1 - α) *
                    Real.exp (-((Real.exp (lam * s) * v) ^ p))))
              ≤ 2 * (lam * Real.exp (lam * s) *
                  ((Real.exp (lam * s) * v) ^ (-1 - α) *
                    Real.exp (-((Real.exp (lam * s) * v) ^ p)))) :=
                mul_le_mul_of_nonneg_right hpsi (mul_nonneg (mul_nonneg hlam.le (Real.exp_nonneg _))
                  (mul_nonneg (Real.rpow_nonneg (mul_pos (Real.exp_pos _) hv).le _)
                    (Real.exp_nonneg _)))
            _ = 2 * lam * (Real.exp (lam * s) *
                  ((Real.exp (lam * s) * v) ^ (-1 - α) *
                    Real.exp (-((Real.exp (lam * s) * v) ^ p)))) := by ring
      _ = ENNReal.ofReal (2 * lam) * ENNReal.ofReal (p⁻¹ * Real.Gamma ((-α) / p)) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_lt_top.ne, hscale]
      _ = ENNReal.ofReal (2 * lam * (p⁻¹ * Real.Gamma ((-α) / p))) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
  refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ioo hbound) ?_
  rw [setLIntegral_const]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by simp [Real.volume_Ioo])

private lemma continuous_tsPsi_neg_integral {d : ℕ} {lam α p : ℝ} (hα : α < 0) (z : Euc d)
    (hI_int : IntegrableOn (fun u : ℝ ↦ u ^ (-1 - α) * Real.exp (-(u ^ p))) (Ioi 0)) :
    Continuous fun q : ℝ × Euc d ↦
      (lam : ℂ) * ∫ u in Ioi (0 : ℝ),
        tsPsi α (Real.exp (-lam * q.1) • z) (u • q.2) *
          ((u ^ (-1 - α) * Real.exp (-(u ^ p)) : ℝ) : ℂ) := by
  refine continuous_const.mul ?_
  refine continuous_of_dominated (bound := fun u : ℝ ↦ 2 * (u ^ (-1 - α) * Real.exp (-(u ^ p))))
    ?_ ?_ (hI_int.const_mul 2) ?_
  · intro q
    have hpsi_c : Continuous fun u : ℝ ↦
        tsPsi α (Real.exp (-lam * q.1) • z) (u • q.2) := by
      have hc : Continuous fun u : ℝ ↦
          Complex.exp ((⟪Real.exp (-lam * q.1) • z, u • q.2⟫_ℝ : ℂ) * Complex.I) - 1 :=
        (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
          ((innerSL ℝ (Real.exp (-lam * q.1) • z)).continuous.comp
            (continuous_id.smul continuous_const))).mul continuous_const)).sub continuous_const
      convert hc using 1
      ext u; rw [tsPsi_apply, ite_eq_right_iff.mpr fun h ↦ by linarith, sub_zero]
    exact (hpsi_c.measurable.mul (Complex.continuous_ofReal.measurable.comp
      (by fun_prop))).aestronglyMeasurable
  · intro q
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg
      (Real.rpow_nonneg hu.le _) (Real.exp_nonneg _)),
      tsPsi_apply, ite_eq_right_iff.mpr fun h ↦ by linarith, sub_zero]
    exact mul_le_mul_of_nonneg_right (norm_exp_inner_sub_one_le _ _)
      (mul_nonneg (Real.rpow_nonneg hu.le _) (Real.exp_nonneg _))
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
    have hc : Continuous fun q : ℝ × Euc d ↦
        Complex.exp ((⟪Real.exp (-lam * q.1) • z, u • q.2⟫_ℝ : ℂ) * Complex.I) - 1 := by
      have hre : Continuous fun q : ℝ × Euc d ↦ Real.exp (-lam * q.1) * ⟪z, u • q.2⟫_ℝ :=
        (Real.continuous_exp.comp (continuous_const.mul continuous_fst)).mul
          ((innerSL ℝ z).continuous.comp
            ((continuous_const : Continuous fun _ : ℝ × Euc d ↦ u).smul continuous_snd))
      have him : Continuous fun q : ℝ × Euc d ↦
          ((Real.exp (-lam * q.1) * ⟪z, u • q.2⟫_ℝ : ℝ) : ℂ) * Complex.I :=
        (Complex.continuous_ofReal.comp hre).mul continuous_const
      have hce : Continuous fun q : ℝ × Euc d ↦
          Complex.exp (((Real.exp (-lam * q.1) * ⟪z, u • q.2⟫_ℝ : ℝ) : ℂ) * Complex.I) - 1 :=
        (Complex.continuous_exp.comp him).sub continuous_const
      simpa only [real_inner_smul_left] using hce
    refine Continuous.mul ?_ continuous_const
    convert hc using 1
    ext q; rw [tsPsi_apply, ite_eq_right_iff.mpr fun h ↦ by linarith, sub_zero]

private lemma integrable_tsPsi_neg_prod {d : ℕ} {lam α p t : ℝ} (hlam : 0 < lam) (hα : α < 0)
    (hp : 0 < p) {R : Measure (Euc d)} (hR : IsRosinskiMeasure α R) (z : Euc d) :
    Integrable
      (Function.uncurry fun (s : ℝ) (x : Euc d) ↦
        (lam : ℂ) * ∫ u in Ioi (0 : ℝ),
          tsPsi α (Real.exp (-lam * s) • z) (u • x) *
            ((u ^ (-1 - α) * Real.exp (-(u ^ p)) : ℝ) : ℂ))
      ((volume.restrict (Ioo (0 : ℝ) t)).prod R) := by
  have := hR.isFiniteMeasure
  have hs_pos : 0 < -α := neg_pos.mpr hα
  have hI_val : ∫ u in Ioi (0 : ℝ), u ^ (-1 - α) * Real.exp (-(u ^ p)) =
      p⁻¹ * Real.Gamma ((-α) / p) := by
    simpa [show -1 - α = (-α) - 1 by ring] using
      integral_rpow_sub_one_mul_exp_neg_rpow hp hs_pos
  have hI_pos : 0 < p⁻¹ * Real.Gamma ((-α) / p) :=
    mul_pos (inv_pos.mpr hp) (Real.Gamma_pos_of_pos (div_pos hs_pos hp))
  have hI_int : IntegrableOn (fun u : ℝ ↦ u ^ (-1 - α) * Real.exp (-(u ^ p))) (Ioi 0) := by
    by_contra hni; exact hI_pos.ne' (hI_val ▸ MeasureTheory.integral_undef hni)
  have hcont_F := continuous_tsPsi_neg_integral (lam := lam) hα z hI_int
  have hfin_Ioo : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) t)) :=
    ⟨by simp [Real.volume_Ioo]⟩
  refine Integrable.of_bound hcont_F.aestronglyMeasurable
    (lam * (2 * (p⁻¹ * Real.Gamma ((-α) / p)))) (ae_of_all _ fun q ↦ ?_)
  change ‖(lam : ℂ) * ∫ u in Ioi (0 : ℝ),
      tsPsi α (Real.exp (-lam * q.1) • z) (u • q.2) *
        ((u ^ (-1 - α) * Real.exp (-(u ^ p)) : ℝ) : ℂ)‖ ≤
    lam * (2 * (p⁻¹ * Real.Gamma ((-α) / p)))
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hlam.le]
  refine mul_le_mul_of_nonneg_left ?_ hlam.le
  calc ‖∫ u in Ioi (0 : ℝ),
          tsPsi α (Real.exp (-lam * q.1) • z) (u • q.2) *
            ((u ^ (-1 - α) * Real.exp (-(u ^ p)) : ℝ) : ℂ)‖
      ≤ ∫ u in Ioi (0 : ℝ),
          ‖tsPsi α (Real.exp (-lam * q.1) • z) (u • q.2) *
            ((u ^ (-1 - α) * Real.exp (-(u ^ p)) : ℝ) : ℂ)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ u in Ioi (0 : ℝ), 2 * (u ^ (-1 - α) * Real.exp (-(u ^ p))) := by
        refine setIntegral_mono_on ?_ (hI_int.const_mul 2) measurableSet_Ioi fun u hu ↦ ?_
        · refine Integrable.mono' (hI_int.const_mul 2) ?_ ?_
          · have hpsi_m : Measurable fun u : ℝ ↦
                tsPsi α (Real.exp (-lam * q.1) • z) (u • q.2) := by
              have hc : Continuous fun u : ℝ ↦
                  Complex.exp ((⟪Real.exp (-lam * q.1) • z, u • q.2⟫_ℝ : ℂ) * Complex.I) - 1 :=
                (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
                  ((innerSL ℝ (Real.exp (-lam * q.1) • z)).continuous.comp
                    (continuous_id.smul continuous_const))).mul continuous_const)).sub
                  continuous_const
              convert hc.measurable using 1
              ext u; rw [tsPsi_apply, ite_eq_right_iff.mpr fun h ↦ by linarith, sub_zero]
            exact (hpsi_m.mul (Complex.continuous_ofReal.measurable.comp
              (by fun_prop))).norm.aestronglyMeasurable
          · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
            rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hu.le _) (Real.exp_nonneg _)),
              tsPsi_apply, ite_eq_right_iff.mpr fun h ↦ by linarith, sub_zero]
            exact mul_le_mul_of_nonneg_right (norm_exp_inner_sub_one_le _ _)
              (mul_nonneg (Real.rpow_nonneg hu.le _) (Real.exp_nonneg _))
        · rw [norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hu.le _) (Real.exp_nonneg _)),
            tsPsi_apply, ite_eq_right_iff.mpr fun h ↦ by linarith, sub_zero]
          exact mul_le_mul_of_nonneg_right (norm_exp_inner_sub_one_le _ _)
            (mul_nonneg (Real.rpow_nonneg hu.le _) (Real.exp_nonneg _))
    _ = 2 * (p⁻¹ * Real.Gamma ((-α) / p)) := by rw [integral_const_mul, hI_val]

private lemma outsNeg_time_integral_eq {d : ℕ} {lam α p t : ℝ} (hlam : 0 < lam) (hα : α < 0)
    (hp : 0 < p) (ht : 0 < t) {R : Measure (Euc d)} (hR : IsRosinskiMeasure α R) (z : Euc d) :
    ∫ s in (0 : ℝ)..t,
        (lam : ℂ) * ∫ x, (∫ u in Ioi (0 : ℝ),
          tsPsi α (Real.exp (-lam * s) • z) (u • x) *
            ((u ^ (-1 - α) * Real.exp (-(u ^ p)) : ℝ) : ℂ)) ∂R =
      ∫ x, (∫ v in Ioi (0 : ℝ),
        tsPsi α z (v • x) *
          ((v⁻¹ * ∫ u in Ioo v (v * Real.exp (lam * t)),
            u ^ (-1 - α) * Real.exp (-(u ^ p)) : ℝ) : ℂ)) ∂R := by
  have := hR.isFiniteMeasure
  rw [intervalIntegral.integral_of_le ht.le, integral_Ioc_eq_integral_Ioo]
  have hinner_eq : ∀ s : ℝ, ∀ x : Euc d,
      (lam : ℂ) * (∫ u in Ioi (0 : ℝ),
        tsPsi α (Real.exp (-lam * s) • z) (u • x) *
          ((u ^ (-1 - α) * Real.exp (-(u ^ p)) : ℝ) : ℂ)) =
      ∫ v in Ioi (0 : ℝ),
        tsPsi α z (v • x) *
          ((lam * Real.exp (lam * s) *
            ((Real.exp (lam * s) * v) ^ (-1 - α) *
              Real.exp (-((Real.exp (lam * s) * v) ^ p))) : ℝ) : ℂ) := by
    intro s x
    set f : ℝ → ℂ := fun u ↦ tsPsi α (Real.exp (-lam * s) • z) (u • x) *
      ((u ^ (-1 - α) * Real.exp (-(u ^ p)) : ℝ) : ℂ)
    have hsub := integral_comp_mul_left_Ioi' f 0 (Real.exp_pos (lam * s))
    rw [mul_zero, Complex.real_smul] at hsub
    have h1 : (lam : ℂ) * ∫ u in Ioi (0 : ℝ), f u =
        ((lam * Real.exp (lam * s) : ℝ) : ℂ) * ∫ v in Ioi (0 : ℝ), f (Real.exp (lam * s) * v) := by
      rw [← hsub, Complex.ofReal_mul, mul_assoc]
    rw [h1, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun v _ ↦ ?_
    dsimp only [f]
    have hpsi : tsPsi α (Real.exp (-lam * s) • z) ((Real.exp (lam * s) * v) • x) =
        tsPsi α z (v • x) := by
      rw [tsPsi_smul, smul_smul, ← mul_assoc, ← Real.exp_add, show -lam * s + lam * s = 0 by ring,
        Real.exp_zero, one_mul]
    rw [hpsi]; push_cast; ring
  have hswap_sx :
      ∫ s in Ioo (0 : ℝ) t,
        (lam : ℂ) * ∫ x, (∫ u in Ioi (0 : ℝ),
          tsPsi α (Real.exp (-lam * s) • z) (u • x) *
            ((u ^ (-1 - α) * Real.exp (-(u ^ p)) : ℝ) : ℂ)) ∂R =
      ∫ x, (∫ s in Ioo (0 : ℝ) t,
        (lam : ℂ) * ∫ u in Ioi (0 : ℝ),
          tsPsi α (Real.exp (-lam * s) • z) (u • x) *
            ((u ^ (-1 - α) * Real.exp (-(u ^ p)) : ℝ) : ℂ)) ∂R := by
    have hpull : ∀ s : ℝ,
        (lam : ℂ) * ∫ x : Euc d, (∫ u : ℝ in Ioi (0 : ℝ),
          tsPsi α (Real.exp (-lam * s) • z) (u • x) *
            ((u ^ (-1 - α) * Real.exp (-(u ^ p)) : ℝ) : ℂ)) ∂R =
        ∫ x : Euc d, ((lam : ℂ) * ∫ u : ℝ in Ioi (0 : ℝ),
          tsPsi α (Real.exp (-lam * s) • z) (u • x) *
            ((u ^ (-1 - α) * Real.exp (-(u ^ p)) : ℝ) : ℂ)) ∂R :=
      fun _ ↦ (integral_const_mul _ _).symm
    simp_rw [hpull]
    exact integral_integral_swap (integrable_tsPsi_neg_prod hlam hα hp hR z)
  rw [hswap_sx]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp_rw [hinner_eq _ x]
  rw [integral_integral_swap (integrable_outsNeg_inner hlam hα hp ht z x)]
  refine setIntegral_congr_fun measurableSet_Ioi fun v hv ↦ ?_
  rw [integral_const_mul, integral_complex_ofReal, setIntegral_radial_exp_scale hlam ht hv]

/-- Pointwise transition-kernel equality for Theorem 4.3: for `α < 0`, the OUTS Markov transition
kernel `levyOUTransitionKernel lam (tsMeasure α p (lam • R) (lam • b)) t y` coincides with the
shifted compound Poisson measure `outsNegTransitionDecompMeasure lam α p R b t y` for all `t > 0`
and `y ∈ ℝ^d`. -/
theorem levyOUTransitionKernel_outsNeg_eq {d : ℕ} {lam α p : ℝ} (hlam : 0 < lam)
    (hα : α < 0) (hp : 0 < p) {R : Measure (EuclideanSpace ℝ (Fin d))}
    (hR : IsRosinskiMeasure α R) (hR0 : R ≠ 0) (b : EuclideanSpace ℝ (Fin d))
    {t : ℝ} (ht : 0 < t) (y : EuclideanSpace ℝ (Fin d)) :
    levyOUTransitionKernel lam (tsMeasure α p (ENNReal.ofReal lam • R) (lam • b)) t y =
      outsNegTransitionDecompMeasure lam α p R b t y := by
  have hα2 : α < 2 := by linarith
  have hR_lam : IsRosinskiMeasure α (ENNReal.ofReal lam • R) := hR.ofReal_smul lam
  have := hR.isFiniteMeasure
  have : IsProbabilityMeasure (outsNegJumpMeasure lam α p t R) :=
    isProbabilityMeasure_outsNegJumpMeasure hlam hα hp ht hR0
  have : IsProbabilityMeasure (outsNegTransitionDecompMeasure lam α p R b t y) := by
    rw [outsNegTransitionDecompMeasure_def]; infer_instance
  refine Measure.ext_of_charFun <| funext fun z ↦ ?_
  rw [charFun_levyOUTransitionKernel hlam
      (isInfinitelyDivisible_tsMeasure _ _ _ _) ht.le y z,
    logCharFun_tsMeasure hα2 hp hR_lam,
    charFun_outsNegTransitionDecompMeasure hlam hα hp hR hR0 b ht y z]
  congr 1
  simp_rw [tsCharExp_ofReal_smul _ _ _ _ _ hlam.le, tsCharExp_apply, mul_add]
  have hcont_drift : Continuous fun s : ℝ ↦
      (lam : ℂ) * ((⟪b, Real.exp (-lam * s) • z⟫_ℝ : ℂ) * Complex.I) :=
    continuous_const.mul ((Complex.continuous_ofReal.comp
      ((innerSL ℝ b).continuous.comp
        ((Real.continuous_exp.comp
          (continuous_const.mul continuous_id)).smul continuous_const))).mul
      continuous_const)
  have hcont_jump : Continuous fun s : ℝ ↦
      (lam : ℂ) * ∫ x, (∫ u in Ioi (0 : ℝ),
        tsPsi α (Real.exp (-lam * s) • z) (u • x) *
          ((u ^ (-1 - α) * Real.exp (-(u ^ p)) : ℝ) : ℂ)) ∂R := by
    have hcont_all : Continuous fun s : ℝ ↦
        (lam : ℂ) * tsCharExp α p R b (Real.exp (-lam * s) • z) :=
      continuous_const.mul ((continuous_tsCharExp hα2 hp hR b).comp
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul continuous_const))
    have heq : (fun s : ℝ ↦
        (lam : ℂ) * ∫ x, (∫ u in Ioi (0 : ℝ),
          tsPsi α (Real.exp (-lam * s) • z) (u • x) *
            ((u ^ (-1 - α) * Real.exp (-(u ^ p)) : ℝ) : ℂ)) ∂R) =
        fun s ↦ (lam : ℂ) * tsCharExp α p R b (Real.exp (-lam * s) • z) -
          (lam : ℂ) * ((⟪b, Real.exp (-lam * s) • z⟫_ℝ : ℂ) * Complex.I) := by
      ext s; rw [tsCharExp_apply, mul_add, add_sub_cancel_left]
    rw [heq]; exact hcont_all.sub hcont_drift
  rw [intervalIntegral.integral_add (hcont_drift.intervalIntegrable 0 t)
    (hcont_jump.intervalIntegrable 0 t), outsNeg_time_integral_eq hlam hα hp ht hR z]
  have hdrift : ∫ s in (0 : ℝ)..t,
      (lam : ℂ) * ((⟪b, Real.exp (-lam * s) • z⟫_ℝ : ℂ) * Complex.I) =
      (⟪(1 - Real.exp (-lam * t)) • b, z⟫_ℝ : ℂ) * Complex.I := by
    have hfactor : (fun s : ℝ ↦ (lam : ℂ) * ((⟪b, Real.exp (-lam * s) • z⟫_ℝ : ℂ) * Complex.I)) =
        fun s ↦ ((⟪b, z⟫_ℝ : ℂ) * Complex.I * (lam : ℂ)) * (Real.exp (-lam * s) : ℂ) := by
      ext s; rw [real_inner_smul_right]; push_cast; ring
    rw [hfactor, intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
      mul_assoc, ← Complex.ofReal_mul, intervalIntegral_lam_mul_exp_neg hlam,
      real_inner_smul_left]; push_cast; ring
  rw [hdrift, inner_add_left, Complex.ofReal_add, add_mul, add_assoc]

/-- **Theorem 4.3** (, L622–631): for a $d$-dimensional OUTS
process $Y$ with parameter $\lambda > 0$ and BDLP law $\mathrm{TS}^p_\alpha(\lambda R, \lambda b)$
with $p > 0$, $\alpha < 0$, and $R \ne 0$, for every $s \ge 0$ and $t > 0$:
1. the Markov transition kernel `levyOUTransitionKernel lam (P.map (L 1)) t y` coincides with
   `outsNegTransitionDecompMeasure lam α p R b t y` (the deterministic shift
   $e^{-\lambda t} y + (1 - e^{-\lambda t}) b$ convolved with the compound Poisson law of mean
   $p^{-1} \lambda t \Gamma(|\alpha|/p) R(\mathbb{R}^d)$ and jump distribution $V \cdot W$ for
   independent $V \sim R^1$ and $W \sim \mathrm{DGGa}(|\alpha|, p, e^{\lambda t})$) for every
   $y \in \mathbb{R}^d$;
2. the regular conditional distribution `condDistrib (Y (s + t)) (Y s) P` agrees with
   `outsNegTransitionDecompMeasure lam α p R b t` almost everywhere under $P \circ Y_s^{-1}$;
3. the marginal law satisfies
   $P \circ Y_{s+t}^{-1} = (P \circ Y_s^{-1}) \mathbin{>>=}
   \mathrm{outsNegTransitionDecompMeasure}(\lambda, \alpha, p, R, b, t)$. -/
theorem theorem_4_3 {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {P : Measure Ω}
    [IsProbabilityMeasure P] {lam α p : ℝ} {R : Measure (EuclideanSpace ℝ (Fin d))}
    {b : EuclideanSpace ℝ (Fin d)} {Y₀ : Ω → EuclideanSpace ℝ (Fin d)}
    {L Y : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    (hOU : IsOUTSProcess P lam α p (ENNReal.ofReal lam • R) (lam • b) Y₀ L Y)
    (hα : α < 0) (hR0 : R ≠ 0) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 < t) :
    (∀ y : EuclideanSpace ℝ (Fin d),
      levyOUTransitionKernel lam (P.map (L 1)) t y =
        outsNegTransitionDecompMeasure lam α p R b t y) ∧
    (∀ᵐ y ∂(P.map (Y s)),
      condDistrib (Y (s + t)) (Y s) P y =
        outsNegTransitionDecompMeasure lam α p R b t y) ∧
    P.map (Y (s + t)) =
      (P.map (Y s)).bind (outsNegTransitionDecompMeasure lam α p R b t) := by
  have hR : IsRosinskiMeasure α R := isRosinskiMeasure_of_ofReal_smul hOU.lam_pos hOU.rosinski
  have hker : ∀ y : EuclideanSpace ℝ (Fin d),
      levyOUTransitionKernel lam (P.map (L 1)) t y =
        outsNegTransitionDecompMeasure lam α p R b t y := fun y ↦ by
    rw [hOU.bdlp_law]
    exact levyOUTransitionKernel_outsNeg_eq hOU.lam_pos hα hOU.p_pos hR hR0 b ht y
  refine ⟨hker, ?_, ?_⟩
  · filter_upwards [hOU.condDistrib_add_ae_eq hs ht.le] with y hy
    rw [hy, hker y]
  · rw [hOU.map_add_eq_bind hs ht.le]
    congr 1
    exact funext hker

/-! ### Section 2: Remark 2 — Univariate $p$-RDTS and Classical Tempered Stable Specialization -/

/-- **Remark 2** (, L637–639), part 1: for the univariate $p$-RDTS
Rosiński measure $R(dx) = c \beta^\alpha \delta_{1/\beta}(dx)$ with $c, \beta > 0$, a random
variable $V \sim R^1$ satisfies $V = 1/\beta$ almost surely. -/
theorem remark_2_rdts_dirac {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {V : Ω → EuclideanSpace ℝ (Fin 1)} {α c β : ℝ} (hc : 0 < c) (hβ : 0 < β)
    (hV : HasLaw V (normalizedMeasure (rdtsRosinskiMeasure α c β)) P) :
    ∀ᵐ ω ∂P, V ω = EuclideanSpace.single 0 β⁻¹ := by
  have hmap : P.map V = Measure.dirac (EuclideanSpace.single 0 β⁻¹) := by
    rw [hV.map_eq, normalizedMeasure_rdtsRosinskiMeasure hc hβ, one_div]
  rw [ae_iff]
  have hset : {ω | ¬ V ω = EuclideanSpace.single 0 β⁻¹} =
      V ⁻¹' ({EuclideanSpace.single 0 β⁻¹}ᶜ) := rfl
  rw [hset, ← Measure.map_apply_of_aemeasurable hV.aemeasurable
    (measurableSet_singleton _).compl, hmap,
    Measure.dirac_apply' _ (measurableSet_singleton _).compl]
  simp

/-- **Remark 2** (, L637–639), part 2: when $p = 1$, the $p$-RDTS
distribution reduces to the classical tempered stable (`CTS`) distribution. -/
theorem remark_2_cts (α c β : ℝ) (b : EuclideanSpace ℝ (Fin 1)) :
    tsMeasure α 1 (rdtsRosinskiMeasure α c β) b =
      ctsMeasure α (rdtsRosinskiMeasure α c β) b :=
  (ctsMeasure_def α (rdtsRosinskiMeasure α c β) b).symm

/-! ### Section 3: Concrete Càdlàg Compound Poisson Lévy Process & Non-Degenerate Witnesses -/

private abbrev cpSpace := (ℕ → ℝ≥0) × (ℕ → Euc 1)

private def cpMeasure (jumpLaw : Measure (Euc 1)) : Measure cpSpace :=
  unitExpSeqLaw.prod (Measure.infinitePi fun _ : ℕ ↦ jumpLaw)

private def cpProcess (r : ℝ≥0) (t : ℝ) (ω : cpSpace) : Euc 1 :=
  if 0 ≤ t then ∑ k ∈ Finset.range (poissonCountingProcess r (Real.toNNReal t) ω.1), ω.2 k else 0

private lemma cpProcess_nonneg (r : ℝ≥0) {t : ℝ} (ht : 0 ≤ t) (ω : cpSpace) :
    cpProcess r t ω = ∑ k ∈ Finset.range (poissonCountingProcess r (Real.toNNReal t) ω.1), ω.2 k :=
  ite_eq_left_iff.mpr fun h ↦ (h ht).elim

private lemma cpProcess_nnreal (r : ℝ≥0) (t : ℝ≥0) (ω : cpSpace) :
    cpProcess r (t : ℝ) ω = ∑ k ∈ Finset.range (poissonCountingProcess r t ω.1), ω.2 k := by
  rw [cpProcess_nonneg r t.coe_nonneg, Real.toNNReal_coe]

private lemma cpProcess_zero (r : ℝ≥0) (ω : cpSpace) : cpProcess r 0 ω = 0 := by
  rw [cpProcess_nonneg r le_rfl, Real.toNNReal_zero, poissonCountingProcess_zero_time,
    Finset.range_zero, Finset.sum_empty]

private lemma cpProcess_sub_eq_sum_Ico (r : ℝ≥0) {s t : ℝ≥0} (hst : s ≤ t) (ω : cpSpace) :
    cpProcess r (t : ℝ) ω - cpProcess r (s : ℝ) ω =
      ∑ k ∈ Finset.Ico (poissonCountingProcess r s ω.1) (poissonCountingProcess r t ω.1),
        ω.2 k := by
  have hle : poissonCountingProcess r s ω.1 ≤ poissonCountingProcess r t ω.1 :=
    monotone_poissonCountingProcess r ω.1 hst
  rw [cpProcess_nnreal, cpProcess_nnreal, ← Finset.sum_range_add_sum_Ico ω.2 hle,
    add_sub_cancel_left]

private lemma measurable_cpProcess (r : ℝ≥0) {t : ℝ} (ht : 0 ≤ t) :
    Measurable (cpProcess r t) := by
  have h1 : Measurable fun p : ℕ × (ℕ → Euc 1) ↦ ∑ k ∈ Finset.range p.1, p.2 k :=
    measurable_from_prod_countable_right
      (f := fun p : ℕ × (ℕ → Euc 1) ↦ ∑ k ∈ Finset.range p.1, p.2 k)
      fun n ↦ Finset.measurable_sum (Finset.range n) fun k _ ↦ measurable_pi_apply k
  have h2 : Measurable fun ω : cpSpace ↦
      (poissonCountingProcess r (Real.toNNReal t) ω.1, ω.2) :=
    ((measurable_poissonCountingProcess r (Real.toNNReal t)).comp measurable_fst).prodMk
      measurable_snd
  rw [show cpProcess r t = (fun p : ℕ × (ℕ → Euc 1) ↦ ∑ k ∈ Finset.range p.1, p.2 k) ∘
      fun ω : cpSpace ↦ (poissonCountingProcess r (Real.toNNReal t) ω.1, ω.2) from
    funext fun ω ↦ cpProcess_nonneg r ht ω]
  exact h1.comp h2

private lemma isCadlag_cpProcess (r : ℝ≥0) (ω : cpSpace) :
    IsCadlag fun t : ℝ≥0 ↦ cpProcess r (t : ℝ) ω := by
  have hN := isCadlag_poissonCountingProcess r ω.1
  let F : ℕ → Euc 1 := fun n ↦ ∑ k ∈ Finset.range n, ω.2 k
  have hF : Continuous F := continuous_of_discreteTopology
  have heq : (fun t : ℝ≥0 ↦ cpProcess r (t : ℝ) ω) =
      F ∘ fun t : ℝ≥0 ↦ poissonCountingProcess r t ω.1 :=
    funext fun t ↦ cpProcess_nnreal r t ω
  rw [heq]
  exact hN.continuous_comp hF

private lemma map_sum_Ico_infinitePi (jumpLaw : Measure (Euc 1)) [IsProbabilityMeasure jumpLaw]
    (a b : ℕ) (hab : a ≤ b) :
    (Measure.infinitePi fun _ : ℕ ↦ jumpLaw).map (fun x : ℕ → Euc 1 ↦ ∑ k ∈ Finset.Ico a b, x k) =
      jumpLaw.convolutionPower (b - a) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  clear hab
  rw [Nat.add_sub_cancel_left]
  induction d with
  | zero =>
    simp only [add_zero, Finset.Ico_self, Finset.sum_empty, Measure.convolutionPower_zero]
    rw [Measure.map_const, measure_univ, one_smul]
  | succ d ih =>
    have hsplit : (fun x : ℕ → Euc 1 ↦ ∑ k ∈ Finset.Ico a (a + (d + 1)), x k) =
        fun x ↦ (∑ k ∈ Finset.Ico a (a + d), x k) + x (a + d) := by
      ext x; rw [show a + (d + 1) = (a + d) + 1 by omega,
        Finset.sum_Ico_succ_top (Nat.le_add_right a d)]
    rw [hsplit, Measure.convolutionPower_succ, ← ih]
    have hind : IndepFun (fun x : ℕ → Euc 1 ↦ ∑ k ∈ Finset.Ico a (a + d), x k)
        (fun x : ℕ → Euc 1 ↦ x (a + d)) (Measure.infinitePi fun _ : ℕ ↦ jumpLaw) := by
      have hdisj : Disjoint (↑(Finset.Ico a (a + d)) : Set ℕ) {a + d} := by
        simp [Set.disjoint_singleton_right]
      have hdom := TauCeti.Probability.indepFun_domRestrict_infinitePi
        (fun _ : ℕ ↦ jumpLaw) hdisj
      have hφ : Measurable fun f : (↑(Finset.Ico a (a + d)) : Set ℕ) → Euc 1 ↦
          ∑ k ∈ (Finset.Ico a (a + d)).attach, f ⟨k.1, k.2⟩ :=
        Finset.measurable_sum _ fun k _ ↦ measurable_pi_apply _
      have hψ : Measurable fun f : ({a + d} : Set ℕ) → Euc 1 ↦ f ⟨a + d, rfl⟩ :=
        measurable_pi_apply _
      refine (hdom.comp hφ hψ).congr (ae_of_all _ fun x ↦ ?_) (ae_of_all _ fun _ ↦ rfl)
      simp only [Set.domRestrict_apply, Function.comp_def]
      exact Finset.sum_attach (Finset.Ico a (a + d)) fun k ↦ x k
    have hX : Measurable (fun x : ℕ → Euc 1 ↦ ∑ k ∈ Finset.Ico a (a + d), x k) :=
      Finset.measurable_sum _ fun k _ ↦ measurable_pi_apply k
    have hY : Measurable (fun x : ℕ → Euc 1 ↦ x (a + d)) := measurable_pi_apply (a + d)
    have hmapY : (Measure.infinitePi fun _ : ℕ ↦ jumpLaw).map (fun x : ℕ → Euc 1 ↦ x (a + d)) =
        jumpLaw := Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ jumpLaw) (a + d)
    have hadd := hind.map_add_eq_map_conv_map hX hY
    rw [hmapY] at hadd
    exact hadd

private lemma infinitePi_inter_sum_Ico (jumpLaw : Measure (Euc 1)) [IsProbabilityMeasure jumpLaw]
    {N : ℕ → ℕ} (hN : Monotone N) (m : ℕ) {A : ℕ → Set (Euc 1)}
    (hA : ∀ i, MeasurableSet (A i)) :
    (Measure.infinitePi fun _ : ℕ ↦ jumpLaw)
        (⋂ i ∈ Finset.range m,
          (fun x : ℕ → Euc 1 ↦ ∑ k ∈ Finset.Ico (N i) (N (i + 1)), x k) ⁻¹' A i) =
      ∏ i ∈ Finset.range m, jumpLaw.convolutionPower (N (i + 1) - N i) (A i) := by
  set Q := Measure.infinitePi fun _ : ℕ ↦ jumpLaw
  have hi : iIndepFun (fun i (x : ℕ → Euc 1) ↦ ∑ k ∈ Finset.Ico (N i) (N (i + 1)), x k) Q := by
    have hdisj : Pairwise fun i j : ℕ ↦
        Disjoint (↑(Finset.Ico (N i) (N (i + 1))) : Set ℕ)
          (↑(Finset.Ico (N j) (N (j + 1))) : Set ℕ) := by
      intro i j hij
      rw [Finset.disjoint_coe]
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact Finset.disjoint_left.mpr fun k hki hkj ↦ by
          have h1 : N (i + 1) ≤ N j := hN (Nat.succ_le_of_lt hlt)
          have h2 : k < N (i + 1) := (Finset.mem_Ico.mp hki).2
          have h3 : N j ≤ k := (Finset.mem_Ico.mp hkj).1
          omega
      · exact Finset.disjoint_left.mpr fun k hki hkj ↦ by
          have h1 : N (j + 1) ≤ N i := hN (Nat.succ_le_of_lt hgt)
          have h2 : k < N (j + 1) := (Finset.mem_Ico.mp hkj).2
          have h3 : N i ≤ k := (Finset.mem_Ico.mp hki).1
          omega
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets hsets
    induction S using Finset.induction with
    | empty => simp
    | @insert i₀ S' hi₀ ih =>
      have hdisj_union : Disjoint (↑(Finset.Ico (N i₀) (N (i₀ + 1))) : Set ℕ)
          (⋃ j ∈ S', (↑(Finset.Ico (N j) (N (j + 1))) : Set ℕ)) := by
        rw [Set.disjoint_iUnion₂_right]
        exact fun j hj ↦ hdisj (fun h ↦ hi₀ (h ▸ hj))
      have hind_dom := TauCeti.Probability.indepFun_domRestrict_infinitePi
        (fun _ : ℕ ↦ jumpLaw) hdisj_union
      let φ : ((↑(Finset.Ico (N i₀) (N (i₀ + 1))) : Set ℕ) → Euc 1) → Euc 1 :=
        fun f ↦ ∑ k ∈ (Finset.Ico (N i₀) (N (i₀ + 1))).attach, f ⟨k.1, k.2⟩
      let ψ : ((⋃ j ∈ S', (↑(Finset.Ico (N j) (N (j + 1))) : Set ℕ)) → Euc 1) →
          ((j : S') → Euc 1) :=
        fun f j ↦ ∑ k ∈ (Finset.Ico (N j.1) (N (j.1 + 1))).attach,
          f ⟨k.1, Set.mem_biUnion j.2 (Finset.mem_coe.mpr k.2)⟩
      have hφ : Measurable φ := Finset.measurable_sum _ fun k _ ↦ measurable_pi_apply _
      have hψ : Measurable ψ := measurable_pi_iff.2 fun j ↦
        Finset.measurable_sum _ fun k _ ↦ measurable_pi_apply _
      have hind_comp : IndepFun
          (fun x : ℕ → Euc 1 ↦ ∑ k ∈ Finset.Ico (N i₀) (N (i₀ + 1)), x k)
          (fun x : ℕ → Euc 1 ↦ fun j : S' ↦ ∑ k ∈ Finset.Ico (N j.1) (N (j.1 + 1)), x k) Q := by
        refine (hind_dom.comp hφ hψ).congr (ae_of_all _ fun x ↦ ?_) (ae_of_all _ fun x ↦ ?_)
        · simp only [φ, Function.comp_def, Set.domRestrict_apply]
          exact Finset.sum_attach (Finset.Ico (N i₀) (N (i₀ + 1))) fun k ↦ x k
        · ext j i
          simp only [ψ, Function.comp_def, Set.domRestrict_apply]
          exact congrArg (fun v : Euc 1 ↦ v i)
            (Finset.sum_attach (Finset.Ico (N j.1) (N (j.1 + 1))) fun k ↦ x k)
      let E : Set ((j : S') → Euc 1) := Set.univ.pi fun j : S' ↦ sets j.1
      have hE : MeasurableSet E :=
        .univ_pi fun j ↦ hsets j.1 (Finset.mem_insert_of_mem j.2)
      have hmul := hind_comp.measure_inter_preimage_eq_mul
        (sets i₀) E (hsets i₀ (Finset.mem_insert_self i₀ S')) hE
      have hpreE : (fun x : ℕ → Euc 1 ↦ fun j : S' ↦
            ∑ k ∈ Finset.Ico (N j.1) (N (j.1 + 1)), x k) ⁻¹' E =
          ⋂ j ∈ S', (fun x : ℕ → Euc 1 ↦ ∑ k ∈ Finset.Ico (N j) (N (j + 1)), x k) ⁻¹'
            sets j := by
        ext x; simp [E]
      rw [hpreE] at hmul
      rw [Finset.set_biInter_insert, hmul, Finset.prod_insert hi₀,
        ih (fun j hj ↦ hsets j (Finset.mem_insert_of_mem hj))]
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul.mp hi (Finset.range m)
    (fun i _ ↦ hA i)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hmeas : Measurable (fun x : ℕ → Euc 1 ↦ ∑ k ∈ Finset.Ico (N i) (N (i + 1)), x k) :=
    Finset.measurable_sum _ fun k _ ↦ measurable_pi_apply k
  rw [← Measure.map_apply hmeas (hA i), map_sum_Ico_infinitePi jumpLaw (N i) (N (i + 1))
    (hN (Nat.le_succ i))]

private lemma lintegral_prod_poisson_increments (r : ℝ≥0) {t : ℕ → ℝ≥0} (ht : Monotone t)
    (f : ℕ → ℕ → ℝ≥0∞) :
    ∀ m : ℕ,
      (∫⁻ ω₁, (∏ i ∈ Finset.range m,
          f i (poissonCountingProcess r (t (i + 1)) ω₁ - poissonCountingProcess r (t i) ω₁))
        ∂unitExpSeqLaw) =
      ∏ i ∈ Finset.range m,
        ∫⁻ ω₁, f i (poissonCountingProcess r (t (i + 1)) ω₁ - poissonCountingProcess r (t i) ω₁)
          ∂unitExpSeqLaw
  | 0 => by simp
  | m + 1 => by
    simp_rw [Finset.prod_range_succ]
    have hind := indepFun_poissonCountingProcess_sub_history r (ht (Nat.le_succ m))
    let φ' : (Set.Iic (t m) → ℕ) → ℝ≥0∞ := fun h ↦
      ∏ i ∈ (Finset.range m).attach,
        f i.1 (h ⟨t (i.1 + 1), ht (Nat.succ_le_of_lt (Finset.mem_range.mp i.2))⟩ -
          h ⟨t i.1, ht (le_of_lt (Finset.mem_range.mp i.2))⟩)
    have hφ' : Measurable φ' := Finset.measurable_prod _ fun i _ ↦
      (measurable_of_countable (f i.1)).comp
        ((measurable_pi_apply _).sub (measurable_pi_apply _))
    have hψ : Measurable (f m) := measurable_of_countable _
    have hind2 : IndepFun
        (fun ω₁ ↦ ∏ i ∈ Finset.range m,
          f i (poissonCountingProcess r (t (i + 1)) ω₁ - poissonCountingProcess r (t i) ω₁))
        (fun ω₁ ↦ f m (poissonCountingProcess r (t (m + 1)) ω₁ - poissonCountingProcess r (t m) ω₁))
        unitExpSeqLaw := by
      refine (hind.symm.comp hφ' hψ).congr (ae_of_all _ fun ω₁ ↦ ?_) (ae_of_all _ fun _ ↦ rfl)
      simp only [φ', Function.comp_def]
      exact Finset.prod_attach (Finset.range m) fun i ↦
        f i (poissonCountingProcess r (t (i + 1)) ω₁ - poissonCountingProcess r (t i) ω₁)
    have hmeas1 : Measurable (fun ω₁ ↦ ∏ i ∈ Finset.range m,
        f i (poissonCountingProcess r (t (i + 1)) ω₁ - poissonCountingProcess r (t i) ω₁)) :=
      Finset.measurable_prod _ fun i _ ↦ (measurable_of_countable _).comp
        ((measurable_poissonCountingProcess r _).sub (measurable_poissonCountingProcess r _))
    have hmeas2 : Measurable (fun ω₁ ↦
        f m (poissonCountingProcess r (t (m + 1)) ω₁ - poissonCountingProcess r (t m) ω₁)) :=
      (measurable_of_countable _).comp
        ((measurable_poissonCountingProcess r _).sub (measurable_poissonCountingProcess r _))
    rw [ProbabilityTheory.lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun''
        hmeas1.aemeasurable hmeas2.aemeasurable hind2,
      lintegral_prod_poisson_increments r ht f m]

private lemma cpMeasure_map_sub (r : ℝ≥0) (jumpLaw : Measure (Euc 1))
    [IsProbabilityMeasure jumpLaw] {s t : ℝ≥0} (hst : s ≤ t) :
    (cpMeasure jumpLaw).map (fun ω ↦ cpProcess r (t : ℝ) ω - cpProcess r (s : ℝ) ω) =
      TauCeti.Probability.compoundPoissonMeasure (r * (t - s)) jumpLaw := by
  have hmeas : Measurable (fun ω : cpSpace ↦ cpProcess r (t : ℝ) ω - cpProcess r (s : ℝ) ω) :=
    (measurable_cpProcess r t.coe_nonneg).sub (measurable_cpProcess r s.coe_nonneg)
  ext A hA
  rw [Measure.map_apply hmeas hA, cpMeasure, Measure.prod_apply (hA.preimage hmeas),
    TauCeti.Probability.compoundPoissonMeasure_apply]
  have hslice : ∀ ω₁ : ℕ → ℝ≥0,
      (Measure.infinitePi fun _ : ℕ ↦ jumpLaw)
        (Prod.mk ω₁ ⁻¹' ((fun ω ↦ cpProcess r (t : ℝ) ω - cpProcess r (s : ℝ) ω) ⁻¹' A)) =
      jumpLaw.convolutionPower (poissonCountingProcess r t ω₁ -
        poissonCountingProcess r s ω₁) A := by
    intro ω₁
    have hpre : Prod.mk ω₁ ⁻¹' ((fun ω ↦ cpProcess r (t : ℝ) ω - cpProcess r (s : ℝ) ω) ⁻¹' A) =
        (fun x : ℕ → Euc 1 ↦ ∑ k ∈ Finset.Ico (poissonCountingProcess r s ω₁)
          (poissonCountingProcess r t ω₁), x k) ⁻¹' A := by
      ext x; simp [cpProcess_sub_eq_sum_Ico r hst]
    rw [hpre, ← Measure.map_apply (Finset.measurable_sum _ fun k _ ↦ measurable_pi_apply k) hA,
      map_sum_Ico_infinitePi jumpLaw _ _ (monotone_poissonCountingProcess r ω₁ hst)]
  simp_rw [hslice]
  have hlaw := hasLaw_poissonCountingProcess_sub r hst
  have hsub_meas : Measurable (fun ω₁ : ℕ → ℝ≥0 ↦
      poissonCountingProcess r t ω₁ - poissonCountingProcess r s ω₁) :=
    (measurable_poissonCountingProcess r t).sub (measurable_poissonCountingProcess r s)
  rw [← hlaw.map_eq, lintegral_map (measurable_of_countable _) hsub_meas]

private lemma hasIndepIncrements_cpProcess (r : ℝ≥0) (jumpLaw : Measure (Euc 1))
    [IsProbabilityMeasure jumpLaw] :
    HasIndepIncrements (fun t : ℝ≥0 ↦ cpProcess r (t : ℝ)) (cpMeasure jumpLaw) := by
  rw [hasIndepIncrements_iff_nat]
  intro t ht
  have : IsProbabilityMeasure (cpMeasure jumpLaw) := by unfold cpMeasure; infer_instance
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S A hA
  set m : ℕ := S.sup id + 1
  have hS_sub : S ⊆ Finset.range m := fun i hi ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))
  let B : ℕ → Set (Euc 1) := fun i ↦ if i ∈ S then A i else univ
  have hB : ∀ i, MeasurableSet (B i) := fun i ↦ by
    dsimp only [B]; split_ifs with hi
    · exact hA i hi
    · exact MeasurableSet.univ
  have hset_eq : (⋂ i ∈ S, (fun ω ↦ cpProcess r (t (i + 1)) ω - cpProcess r (t i) ω) ⁻¹' A i) =
      ⋂ i ∈ Finset.range m, (fun ω ↦ cpProcess r (t (i + 1)) ω - cpProcess r (t i) ω) ⁻¹' B i := by
    ext ω; simp only [mem_iInter, mem_preimage, B]
    refine ⟨fun h i _ ↦ ?_, fun h i hi ↦ ?_⟩
    · split_ifs with hi
      · exact h i hi
      · trivial
    · have := h i (hS_sub hi); rwa [ite_eq_left_iff.mpr fun hni ↦ (hni hi).elim] at this
  have hmeas_set : MeasurableSet (⋂ i ∈ Finset.range m,
      (fun ω ↦ cpProcess r (t (i + 1)) ω - cpProcess r (t i) ω) ⁻¹' B i) :=
    Finset.measurableSet_biInter (Finset.range m) fun i _ ↦
      (hB i).preimage ((measurable_cpProcess r (t (i + 1)).coe_nonneg).sub
        (measurable_cpProcess r (t i).coe_nonneg))
  rw [hset_eq, cpMeasure, Measure.prod_apply hmeas_set]
  have hslice : ∀ ω₁ : ℕ → ℝ≥0,
      (Measure.infinitePi fun _ : ℕ ↦ jumpLaw)
        (Prod.mk ω₁ ⁻¹' (⋂ i ∈ Finset.range m,
          (fun ω ↦ cpProcess r (t (i + 1)) ω - cpProcess r (t i) ω) ⁻¹' B i)) =
      ∏ i ∈ Finset.range m,
        jumpLaw.convolutionPower
          (poissonCountingProcess r (t (i + 1)) ω₁ - poissonCountingProcess r (t i) ω₁) (B i) := by
    intro ω₁
    have hpre : Prod.mk ω₁ ⁻¹' (⋂ i ∈ Finset.range m,
          (fun ω ↦ cpProcess r (t (i + 1)) ω - cpProcess r (t i) ω) ⁻¹' B i) =
        ⋂ i ∈ Finset.range m,
          (fun x : ℕ → Euc 1 ↦
            ∑ k ∈ Finset.Ico (poissonCountingProcess r (t i) ω₁)
              (poissonCountingProcess r (t (i + 1)) ω₁), x k) ⁻¹' B i := by
      ext x; simp [cpProcess_sub_eq_sum_Ico r (ht (Nat.le_succ _))]
    rw [hpre]
    exact infinitePi_inter_sum_Ico jumpLaw
      ((monotone_poissonCountingProcess r ω₁).comp ht) m hB
  simp_rw [hslice]
  rw [lintegral_prod_poisson_increments r ht (fun i n ↦ jumpLaw.convolutionPower n (B i)) m]
  have hfactor : ∀ i : ℕ,
      (∫⁻ ω₁, jumpLaw.convolutionPower
          (poissonCountingProcess r (t (i + 1)) ω₁ - poissonCountingProcess r (t i) ω₁) (B i)
        ∂unitExpSeqLaw) =
      cpMeasure jumpLaw ((fun ω ↦ cpProcess r (t (i + 1)) ω - cpProcess r (t i) ω) ⁻¹' B i) := by
    intro i
    have hlaw := hasLaw_poissonCountingProcess_sub r (ht (Nat.le_succ i))
    have hm_i : Measurable (fun ω : cpSpace ↦ cpProcess r (t (i + 1)) ω - cpProcess r (t i) ω) :=
      (measurable_cpProcess r (t (i + 1)).coe_nonneg).sub (measurable_cpProcess r (t i).coe_nonneg)
    have hsub_i : Measurable (fun ω₁ : ℕ → ℝ≥0 ↦
        poissonCountingProcess r (t (i + 1)) ω₁ - poissonCountingProcess r (t i) ω₁) :=
      (measurable_poissonCountingProcess r (t (i + 1))).sub
        (measurable_poissonCountingProcess r (t i))
    rw [← Measure.map_apply hm_i (hB i), cpMeasure_map_sub r jumpLaw (ht (Nat.le_succ i)),
      TauCeti.Probability.compoundPoissonMeasure_apply, ← hlaw.map_eq,
      lintegral_map (measurable_of_countable _) hsub_i]
  simp_rw [hfactor]
  rw [← Finset.prod_subset hS_sub]
  · refine Finset.prod_congr rfl fun i hi ↦ ?_
    simp only [B, ite_eq_left_iff.mpr fun hni ↦ (hni hi).elim, cpMeasure]
  · intro i _ hiS; simp [B, hiS]

private lemma isLevyProcess_cpProcess (r : ℝ≥0) (jumpLaw : Measure (Euc 1))
    [IsProbabilityMeasure jumpLaw] :
    IsLevyProcess (cpMeasure jumpLaw) (cpProcess r) := by
  have : IsProbabilityMeasure (cpMeasure jumpLaw) := by unfold cpMeasure; infer_instance
  rw [isLevyProcess_iff, isLevyProcessInProb_iff]
  refine ⟨⟨inferInstance, fun _ ht ↦ measurable_cpProcess r ht,
    ae_of_all _ (cpProcess_zero r), hasIndepIncrements_cpProcess r jumpLaw, ?_, ?_⟩,
    isCadlag_cpProcess r, cpProcess_zero r⟩
  · intro s t hs hst
    have hst' : s.toNNReal ≤ t.toNNReal := Real.toNNReal_le_toNNReal hst
    have hsub : (t - s).toNNReal = t.toNNReal - s.toNNReal := by
      ext; simp [Real.coe_toNNReal s hs, Real.coe_toNNReal t (hs.trans hst),
        Real.coe_toNNReal (t - s) (sub_nonneg.mpr hst), NNReal.coe_sub hst']
    have h1 : (cpMeasure jumpLaw).map (fun ω ↦ cpProcess r t ω - cpProcess r s ω) =
        TauCeti.Probability.compoundPoissonMeasure (r * (t.toNNReal - s.toNNReal)) jumpLaw := by
      simpa [Real.coe_toNNReal s hs, Real.coe_toNNReal t (hs.trans hst)] using
        cpMeasure_map_sub r jumpLaw hst'
    have h2 : (cpMeasure jumpLaw).map (cpProcess r (t - s)) =
        TauCeti.Probability.compoundPoissonMeasure (r * (t - s).toNNReal) jumpLaw := by
      have h0 : (cpMeasure jumpLaw).map (fun ω ↦ cpProcess r (t - s) ω - cpProcess r 0 ω) =
          TauCeti.Probability.compoundPoissonMeasure (r * ((t - s).toNNReal - 0)) jumpLaw := by
        simpa [Real.coe_toNNReal (t - s) (sub_nonneg.mpr hst)] using
          cpMeasure_map_sub r jumpLaw (bot_le : (0 : ℝ≥0) ≤ (t - s).toNNReal)
      simpa [cpProcess_zero] using h0
    rw [h1, h2, hsub]
  · intro t ht ε hε
    have hbound : ∀ s ∈ Ici (0 : ℝ),
        cpMeasure jumpLaw {ω | ε < ‖cpProcess r s ω - cpProcess r t ω‖} ≤
          1 - ENNReal.ofReal (Real.exp (-((r : ℝ) * |s - t|))) := by
      intro s hs
      have hsub_set : {ω : cpSpace | ε < ‖cpProcess r s ω - cpProcess r t ω‖} ⊆
          {ω : cpSpace | poissonCountingProcess r s.toNNReal ω.1 ≠
            poissonCountingProcess r t.toNNReal ω.1} := by
        intro ω hω heq
        have hEq : cpProcess r s ω = cpProcess r t ω := by
          rw [cpProcess_nonneg r hs, cpProcess_nonneg r ht, heq]
        change ε < ‖cpProcess r s ω - cpProcess r t ω‖ at hω
        rw [hEq, sub_self, norm_zero] at hω
        exact not_lt_of_ge hε.le hω
      refine (measure_mono hsub_set).trans ?_
      have hprod_eq : cpMeasure jumpLaw {ω : cpSpace | poissonCountingProcess r s.toNNReal ω.1 ≠
            poissonCountingProcess r t.toNNReal ω.1} =
          unitExpSeqLaw {ω₁ | poissonCountingProcess r s.toNNReal ω₁ ≠
            poissonCountingProcess r t.toNNReal ω₁} := by
        have hS : {ω : cpSpace | poissonCountingProcess r s.toNNReal ω.1 ≠
            poissonCountingProcess r t.toNNReal ω.1} =
            {ω₁ | poissonCountingProcess r s.toNNReal ω₁ ≠
              poissonCountingProcess r t.toNNReal ω₁} ×ˢ univ := by
          ext ω; simp
        rw [hS, cpMeasure, Measure.prod_prod, measure_univ, mul_one]
      rw [hprod_eq]
      have hprob_ne : ∀ {a b : ℝ≥0} (hab : a ≤ b),
          unitExpSeqLaw {ω₁ | poissonCountingProcess r a ω₁ ≠ poissonCountingProcess r b ω₁} =
            1 - ENNReal.ofReal (Real.exp (-((r : ℝ) * ((b : ℝ) - (a : ℝ))))) := by
        intro a b hab
        have hset : {ω₁ | poissonCountingProcess r a ω₁ ≠ poissonCountingProcess r b ω₁} =
            (fun ω₁ ↦ poissonCountingProcess r b ω₁ -
              poissonCountingProcess r a ω₁) ⁻¹' ({0}ᶜ) := by
          ext ω₁
          have hle : poissonCountingProcess r a ω₁ ≤ poissonCountingProcess r b ω₁ :=
            monotone_poissonCountingProcess r ω₁ hab
          simp only [mem_ofPred_eq, mem_preimage, mem_compl_iff, mem_singleton_iff]
          omega
        let g : (ℕ → ℝ≥0) → ℕ := fun ω₁ ↦
          poissonCountingProcess r b ω₁ - poissonCountingProcess r a ω₁
        have hm : Measurable g :=
          (measurable_poissonCountingProcess r b).sub (measurable_poissonCountingProcess r a)
        change unitExpSeqLaw {ω₁ | poissonCountingProcess r a ω₁ ≠ poissonCountingProcess r b ω₁} =
          _
        rw [hset]
        change unitExpSeqLaw (g ⁻¹' {0}ᶜ) = _
        rw [← Measure.map_apply hm (measurableSet_singleton 0).compl,
          (hasLaw_poissonCountingProcess_sub r hab).map_eq,
          prob_compl_eq_one_sub (measurableSet_singleton 0)]
        simp [poissonMeasure_singleton, NNReal.coe_sub hab]
      rcases le_total s t with hst | hts
      · rw [hprob_ne (Real.toNNReal_le_toNNReal hst),
          Real.coe_toNNReal s hs, Real.coe_toNNReal t ht, abs_of_nonpos (sub_nonpos.mpr hst),
          neg_sub]
      · have hsymm : {ω₁ | poissonCountingProcess r s.toNNReal ω₁ ≠
            poissonCountingProcess r t.toNNReal ω₁} =
            {ω₁ | poissonCountingProcess r t.toNNReal ω₁ ≠
              poissonCountingProcess r s.toNNReal ω₁} := by ext ω₁; exact ne_comm
        rw [hsymm, hprob_ne (Real.toNNReal_le_toNNReal hts),
          Real.coe_toNNReal s hs, Real.coe_toNNReal t ht, abs_of_nonneg (sub_nonneg.mpr hts)]
    have htend : Tendsto (fun s : ℝ ↦ 1 - ENNReal.ofReal (Real.exp (-((r : ℝ) * |s - t|))))
        (𝓝[Ici 0] t) (𝓝 0) := by
      have hc : Continuous fun s : ℝ ↦ Real.exp (-((r : ℝ) * |s - t|)) := by fun_prop
      have h0 : Tendsto (fun s : ℝ ↦ 1 - ENNReal.ofReal (Real.exp (-((r : ℝ) * |s - t|))))
          (𝓝 t) (𝓝 (1 - ENNReal.ofReal (Real.exp (-((r : ℝ) * |t - t|))))) :=
        ((ENNReal.continuous_sub_left ENNReal.one_ne_top).comp
          (ENNReal.continuous_ofReal.comp hc)).continuousAt
      simp only [sub_self, abs_zero, mul_zero, neg_zero, Real.exp_zero, ENNReal.ofReal_one,
        tsub_self] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend
      (Eventually.of_forall fun _ ↦ bot_le) (eventually_nhdsWithin_of_forall hbound)

private lemma cpMeasure_map_one (r : ℝ≥0) (jumpLaw : Measure (Euc 1))
    [IsProbabilityMeasure jumpLaw] :
    (cpMeasure jumpLaw).map (cpProcess r 1) =
      TauCeti.Probability.compoundPoissonMeasure r jumpLaw := by
  have h := cpMeasure_map_sub r jumpLaw (bot_le : (0 : ℝ≥0) ≤ 1)
  simpa [cpProcess_zero] using h

private def stdExpJumpLaw : Measure (Euc 1) :=
  (ProbabilityTheory.expMeasure 1).map (EuclideanSpace.single 0)

private lemma continuous_single_zero :
    Continuous (EuclideanSpace.single (0 : Fin 1) : ℝ → Euc 1) :=
  (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i ↦ by fin_cases i; simpa [Pi.single_apply] using continuous_id')

private instance : IsProbabilityMeasure stdExpJumpLaw := by
  have : IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure one_pos
  exact (Measure.isProbabilityMeasure_map_iff
    continuous_single_zero.measurable.aemeasurable).mpr inferInstance

private lemma tsMeasure_neg_one_eq_compoundPoisson_exp :
    tsMeasure (-1) 1 (rdtsRosinskiMeasure (-1) 1 1) 0 =
      TauCeti.Probability.compoundPoissonMeasure 1 stdExpJumpLaw := by
  have hR := isRosinskiMeasure_rdtsRosinskiMeasure (-1) 1 one_pos
  refine Measure.ext_of_charFun <| funext fun z ↦ ?_
  rw [charFun_tsMeasure (by norm_num) one_pos hR,
    TauCeti.Probability.charFun_compoundPoissonMeasure]
  congr 1
  have hz : z = EuclideanSpace.single 0 (z 0) := by
    ext i; fin_cases i; simp [EuclideanSpace.single]
  have h0 : (0 : Euc 1) = EuclideanSpace.single 0 0 := by
    ext i; fin_cases i; simp [EuclideanSpace.single]
  conv_lhs => rw [hz, h0]
  rw [tsCharExp_rdtsRosinskiMeasure (-1) 1 one_pos one_pos 0 (z 0)]
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_add, Complex.ofReal_one, one_mul,
    show ¬ (1 : ℝ) ≤ -1 by norm_num, ↓reduceIte, sub_zero,
    show (-1 : ℝ) - -1 = 0 by norm_num, Real.rpow_zero, Real.rpow_one]
  have hint_exp : Integrable (fun x : Euc 1 ↦ Complex.exp ((⟪x, z⟫_ℝ : ℂ) * Complex.I))
      stdExpJumpLaw :=
    Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun x ↦ by
      rw [real_inner_comm, Complex.norm_exp_ofReal_mul_I])
  rw [NNReal.coe_one, Complex.ofReal_one, one_mul, charFun_apply]
  have hsub1 : (∫ x, Complex.exp ((⟪x, z⟫_ℝ : ℂ) * Complex.I) ∂stdExpJumpLaw) - 1 =
      ∫ x, (Complex.exp ((⟪x, z⟫_ℝ : ℂ) * Complex.I) - 1) ∂stdExpJumpLaw := by
    rw [integral_sub hint_exp (integrable_const 1)]; simp
  rw [hsub1, stdExpJumpLaw,
    integral_map continuous_single_zero.measurable.aemeasurable (by fun_prop)]
  have hpdf : ProbabilityTheory.gammaPDF 1 1 =
      fun x ↦ ENNReal.ofReal (ProbabilityTheory.gammaPDFReal 1 1 x) := funext fun _ ↦ rfl
  rw [ProbabilityTheory.expMeasure, ProbabilityTheory.gammaMeasure, hpdf,
    integral_withDensity_eq_integral_toReal_smul
      (ProbabilityTheory.measurable_gammaPDFReal 1 1).ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have hne0 : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by simp [ae_iff]
  have hae : (fun t : ℝ ↦ (ENNReal.ofReal (ProbabilityTheory.gammaPDFReal 1 1 t)).toReal •
        (Complex.exp ((⟪EuclideanSpace.single 0 t, z⟫_ℝ : ℂ) * Complex.I) - 1)) =ᵐ[volume]
      (Ioi 0).indicator (fun t : ℝ ↦
        (Complex.exp (Complex.I * t * z 0) - 1) * (Real.exp (-t) : ℂ)) := by
    filter_upwards [hne0] with t ht0
    rw [ENNReal.toReal_ofReal (ProbabilityTheory.gammaPDFReal_nonneg zero_lt_one one_pos t),
      Complex.real_smul]
    by_cases ht : 0 < t
    · rw [indicator_of_mem ht, ProbabilityTheory.gammaPDFReal]
      simp only [ht.le, ↓reduceIte, Real.rpow_one, Real.Gamma_one, div_one, sub_self,
        Real.rpow_zero, one_mul]
      rw [mul_comm (Real.exp (-t) : ℂ), real_inner_comm, EuclideanSpace.inner_single_right]
      simp only [RCLike.conj_to_real]; push_cast; ring
    · have htneg : t < 0 := lt_of_le_of_ne (not_lt.mp ht) ht0
      rw [indicator_of_notMem ht, ProbabilityTheory.gammaPDFReal,
        ite_eq_right_iff.mpr fun h ↦ (not_le.mpr htneg h).elim, Complex.ofReal_zero, zero_mul]
  rw [integral_congr_ae hae, integral_indicator measurableSet_Ioi]

/-- Unconditional non-degenerate intended-domain witness for `IsOUTSProcess`, simultaneously
satisfying all hypotheses of Theorems 4.2 and 4.3 with $\lambda = 1$, $\alpha = -1$, $p = 1$,
$R = \delta_1 \ne 0$, $b = 0$, and $P \circ Y_0^{-1} = \delta_y$. -/
theorem exists_isOUTSProcess_nondegenerate (y : EuclideanSpace ℝ (Fin 1)) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (Y₀ : Ω → EuclideanSpace ℝ (Fin 1)) (L Y : ℝ → Ω → EuclideanSpace ℝ (Fin 1)),
      IsOUTSProcess P 1 (-1) 1
        (ENNReal.ofReal 1 • rdtsRosinskiMeasure (-1) 1 1)
        (1 • (0 : EuclideanSpace ℝ (Fin 1))) Y₀ L Y ∧
      rdtsRosinskiMeasure (-1) 1 1 ≠ 0 ∧
      P.map (Y 0) = Measure.dirac y := by
  let P := cpMeasure stdExpJumpLaw
  have : IsProbabilityMeasure P := by unfold P cpMeasure; infer_instance
  let L := cpProcess 1
  let Y₀ : cpSpace → Euc 1 := fun _ ↦ y
  let Y := levyOUProcess 1 Y₀ L
  refine ⟨cpSpace, inferInstance, P, Y₀, L, Y, ?_,
    rdtsRosinskiMeasure_ne_zero one_pos one_pos, ?_⟩
  · refine ⟨⟨one_pos, isLevyProcess_cpProcess 1 stdExpJumpLaw, measurable_const,
      ProbabilityTheory.indepFun_const_left y _, fun _ _ ↦ rfl⟩, one_pos, by norm_num,
      (isRosinskiMeasure_rdtsRosinskiMeasure (-1) 1 one_pos).ofReal_smul 1, ?_⟩
    rw [ENNReal.ofReal_one, one_smul, smul_zero]
    exact (cpMeasure_map_one 1 stdExpJumpLaw).trans tsMeasure_neg_one_eq_compoundPoisson_exp.symm
  · rw [show Y 0 = Y₀ from levyOUProcess_zero 1 Y₀ L, Measure.map_const, measure_univ, one_smul]

private lemma tsCharExp_zero_sub_exp_eq_integral_neg_one {t : ℝ} (ht : 0 < t) (z : Euc 1) :
    tsCharExp 0 1 (rdtsRosinskiMeasure 0 1 1) 0 z -
      tsCharExp 0 1 (rdtsRosinskiMeasure 0 1 1) 0 (Real.exp (-1 * t) • z) =
    ∫ s in (0 : ℝ)..t,
      tsCharExp (-1) 1 (rdtsRosinskiMeasure (-1) 1 1) 0 (Real.exp (-1 * s) • z) := by
  set u : ℝ := z 0
  have hz : z = EuclideanSpace.single 0 u := by ext i; fin_cases i; simp [u, EuclideanSpace.single]
  have h0 : (0 : Euc 1) = EuclideanSpace.single 0 0 := by
    ext i; fin_cases i; simp [EuclideanSpace.single]
  have hsmul : ∀ c : ℝ, c • z = EuclideanSpace.single 0 (c * u) := fun c ↦ by
    ext i; fin_cases i; simp [u, EuclideanSpace.single]
  have hpsi_bound : ∀ w : ℝ, 0 < w → ‖Complex.exp (Complex.I * w * u) - 1‖ ≤ 2 * |u| * w := by
    intro w hw
    have heq : Complex.I * (w : ℂ) * (u : ℂ) = ((u * w : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [heq]
    by_cases huw : |u * w| ≤ 1
    · have hb := Complex.norm_exp_sub_one_le (x := ((u * w : ℝ) : ℂ) * Complex.I)
        (by simpa [Real.norm_eq_abs] using huw)
      rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs, abs_mul,
        abs_of_pos hw] at hb
      linarith
    · have hb : ‖Complex.exp (((u * w : ℝ) : ℂ) * Complex.I) - 1‖ ≤ 2 := by
        calc ‖Complex.exp (((u * w : ℝ) : ℂ) * Complex.I) - 1‖
            ≤ ‖Complex.exp (((u * w : ℝ) : ℂ) * Complex.I)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
          _ = 2 := by rw [Complex.norm_exp_ofReal_mul_I, norm_one]; norm_num
      have h1 : 1 < |u| * w := by simpa [abs_mul, abs_of_pos hw] using not_le.mp huw
      linarith
  have hint_c : ∀ {c : ℝ}, 0 < c →
      IntegrableOn (fun w : ℝ ↦ (Complex.exp (Complex.I * w * u) - 1) *
        ((w⁻¹ * Real.exp (-(c * w)) : ℝ) : ℂ)) (Ioi 0) := by
    intro c hc
    have hexp_int : Integrable (fun w : ℝ ↦ (2 * |u|) * Real.exp (-(c * w)))
        (volume.restrict (Ioi 0)) := by
      have h0 : Integrable (fun w : ℝ ↦ Real.exp (-c * w)) (volume.restrict (Ioi 0)) :=
        integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) 0
      simpa only [neg_mul] using h0.const_mul (2 * |u|)
    refine Integrable.mono' hexp_int ?_ ?_
    · exact (((Complex.continuous_exp.comp
        ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)).sub
        continuous_const).measurable.mul (Complex.continuous_ofReal.measurable.comp
        (by fun_prop))).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
      have hw0 : 0 < w := hw
      rw [norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr hw0.le) (Real.exp_nonneg _))]
      calc ‖Complex.exp (Complex.I * w * u) - 1‖ * (w⁻¹ * Real.exp (-(c * w)))
          ≤ (2 * |u| * w) * (w⁻¹ * Real.exp (-(c * w))) :=
            mul_le_mul_of_nonneg_right (hpsi_bound w hw0)
              (mul_nonneg (inv_nonneg.mpr hw0.le) (Real.exp_nonneg _))
        _ = (2 * |u|) * Real.exp (-(c * w)) := by field_simp [hw0.ne']
  -- Evaluate LHS
  have hlhs1 : tsCharExp 0 1 (rdtsRosinskiMeasure 0 1 1) 0 z =
      ∫ w in Ioi (0 : ℝ),
        (Complex.exp (Complex.I * w * u) - 1) * ((w⁻¹ * Real.exp (-w) : ℝ) : ℂ) := by
    conv_lhs => rw [hz, h0]
    rw [tsCharExp_rdtsRosinskiMeasure 0 1 one_pos one_pos 0 u]
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_add, Complex.ofReal_one, one_mul,
      show ¬ (1 : ℝ) ≤ 0 by norm_num, ↓reduceIte, sub_zero, show (-1 : ℝ) - 0 = -1 by norm_num,
      Real.rpow_neg_one, Real.rpow_one]
  have hlhs2 : tsCharExp 0 1 (rdtsRosinskiMeasure 0 1 1) 0 (Real.exp (-1 * t) • z) =
      ∫ w in Ioi (0 : ℝ),
        (Complex.exp (Complex.I * w * u) - 1) *
          ((w⁻¹ * Real.exp (-(Real.exp t * w)) : ℝ) : ℂ) := by
    rw [hsmul, h0, tsCharExp_rdtsRosinskiMeasure 0 1 one_pos one_pos 0 (Real.exp (-1 * t) * u)]
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_add, Complex.ofReal_one, one_mul,
      show ¬ (1 : ℝ) ≤ 0 by norm_num, ↓reduceIte, sub_zero, show (-1 : ℝ) - 0 = -1 by norm_num,
      Real.rpow_neg_one, Real.rpow_one]
    set g : ℝ → ℂ := fun v ↦
      (Complex.exp (Complex.I * (v : ℂ) * ((Real.exp (-1 * t) * u : ℝ) : ℂ)) - 1) *
        ((v⁻¹ * Real.exp (-v) : ℝ) : ℂ)
    have hsub := integral_comp_mul_left_Ioi' g 0 (Real.exp_pos t)
    rw [mul_zero, Complex.real_smul] at hsub
    have hpull : ∫ v in Ioi (0 : ℝ), g v =
        (Real.exp t : ℂ) * ∫ w in Ioi (0 : ℝ), g (Real.exp t * w) := hsub.symm
    change ∫ v in Ioi (0 : ℝ), g v = _
    rw [hpull, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun w hw ↦ ?_
    change 0 < w at hw
    dsimp only [g]
    have hexp : ((Real.exp t * w : ℝ) : ℂ) * ((Real.exp (-1 * t) * u : ℝ) : ℂ) =
        (w : ℂ) * (u : ℂ) := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
      congr 1
      calc (Real.exp t * w) * (Real.exp (-1 * t) * u)
          = (Real.exp t * Real.exp (-1 * t)) * (w * u) := by ring
        _ = Real.exp (t + -1 * t) * (w * u) := by rw [← Real.exp_add]
        _ = w * u := by simp
    have h1 : Complex.I * ((Real.exp t * w : ℝ) : ℂ) * ((Real.exp (-1 * t) * u : ℝ) : ℂ) =
        Complex.I * (w : ℂ) * (u : ℂ) := by
      rw [mul_assoc, hexp, ← mul_assoc]
    rw [h1]
    have h2 : (Real.exp t : ℂ) * (((Real.exp t * w)⁻¹ * Real.exp (-(Real.exp t * w)) : ℝ) : ℂ) =
        ((w⁻¹ * Real.exp (-(Real.exp t * w)) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul]; congr 1; field_simp [(Real.exp_pos t).ne', hw.ne']
    linear_combination (Complex.exp (Complex.I * w * u) - 1) * h2
  -- Evaluate RHS
  have hrhs_s : ∀ s : ℝ,
      tsCharExp (-1) 1 (rdtsRosinskiMeasure (-1) 1 1) 0 (Real.exp (-1 * s) • z) =
        ∫ w in Ioi (0 : ℝ),
          (Complex.exp (Complex.I * w * u) - 1) *
            ((Real.exp s * Real.exp (-(Real.exp s * w)) : ℝ) : ℂ) := by
    intro s
    rw [hsmul, h0, tsCharExp_rdtsRosinskiMeasure (-1) 1 one_pos one_pos 0 (Real.exp (-1 * s) * u)]
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_add, Complex.ofReal_one, one_mul,
      show ¬ (1 : ℝ) ≤ -1 by norm_num, ↓reduceIte, sub_zero,
      show (-1 : ℝ) - -1 = 0 by norm_num, Real.rpow_zero, Real.rpow_one]
    set g : ℝ → ℂ := fun v ↦
      (Complex.exp (Complex.I * (v : ℂ) * ((Real.exp (-1 * s) * u : ℝ) : ℂ)) - 1) *
        ((Real.exp (-v) : ℝ) : ℂ)
    have hsub := integral_comp_mul_left_Ioi' g 0 (Real.exp_pos s)
    rw [mul_zero, Complex.real_smul] at hsub
    have hpull : ∫ v in Ioi (0 : ℝ), g v =
        (Real.exp s : ℂ) * ∫ w in Ioi (0 : ℝ), g (Real.exp s * w) := hsub.symm
    change ∫ v in Ioi (0 : ℝ), g v = _
    rw [hpull, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun w _ ↦ ?_
    dsimp only [g]
    have hexp : ((Real.exp s * w : ℝ) : ℂ) * ((Real.exp (-1 * s) * u : ℝ) : ℂ) =
        (w : ℂ) * (u : ℂ) := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
      congr 1
      calc (Real.exp s * w) * (Real.exp (-1 * s) * u)
          = (Real.exp s * Real.exp (-1 * s)) * (w * u) := by ring
        _ = Real.exp (s + -1 * s) * (w * u) := by rw [← Real.exp_add]
        _ = w * u := by simp
    have h1 : Complex.I * ((Real.exp s * w : ℝ) : ℂ) * ((Real.exp (-1 * s) * u : ℝ) : ℂ) =
        Complex.I * (w : ℂ) * (u : ℂ) := by
      rw [mul_assoc, hexp, ← mul_assoc]
    rw [h1]; push_cast; ring
  rw [hlhs1, hlhs2, intervalIntegral.integral_of_le ht.le, integral_Ioc_eq_integral_Ioo]
  simp_rw [hrhs_s]
  have hFubini : Integrable
      (Function.uncurry fun s w : ℝ ↦
        (Complex.exp (Complex.I * w * u) - 1) *
          ((Real.exp s * Real.exp (-(Real.exp s * w)) : ℝ) : ℂ))
      ((volume.restrict (Ioo (0 : ℝ) t)).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    have hmeas : Measurable (Function.uncurry fun s w : ℝ ↦
        (Complex.exp (Complex.I * w * u) - 1) *
          ((Real.exp s * Real.exp (-(Real.exp s * w)) : ℝ) : ℂ)) := by
      refine (((Complex.continuous_exp.comp
        ((continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)).mul
          continuous_const)).sub continuous_const).measurable).mul
        (Complex.continuous_ofReal.measurable.comp (by fun_prop))
    refine ⟨hmeas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm, lintegral_prod _ hmeas.norm.ennreal_ofReal.aemeasurable]
    have hb : ∀ s ∈ Ioo (0 : ℝ) t,
        (∫⁻ w in Ioi (0 : ℝ), ENNReal.ofReal ‖(Complex.exp (Complex.I * w * u) - 1) *
          ((Real.exp s * Real.exp (-(Real.exp s * w)) : ℝ) : ℂ)‖) ≤ ENNReal.ofReal 2 := by
      intro s _
      have hint_exp : Integrable (fun w : ℝ ↦ Real.exp s * Real.exp (-(Real.exp s * w)))
          (volume.restrict (Ioi 0)) := by
        have h0 : Integrable (fun w : ℝ ↦ Real.exp (-Real.exp s * w)) (volume.restrict (Ioi 0)) :=
          integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (Real.exp_pos s)) 0
        simpa only [neg_mul] using h0.const_mul (Real.exp s)
      have hval_exp : ∫ w in Ioi (0 : ℝ), Real.exp s * Real.exp (-(Real.exp s * w)) = 1 := by
        rw [integral_const_mul]
        have hI := integral_exp_mul_Ioi (neg_lt_zero.mpr (Real.exp_pos s)) 0
        simp only [mul_zero, Real.exp_zero, neg_div_neg_eq, neg_mul, one_div] at hI
        rw [hI]
        exact mul_inv_cancel₀ (Real.exp_pos s).ne'
      have hlin_exp : ∫⁻ w in Ioi (0 : ℝ),
          ENNReal.ofReal (Real.exp s * Real.exp (-(Real.exp s * w))) = 1 := by
        rw [← ofReal_integral_eq_lintegral_ofReal hint_exp ((ae_restrict_iff' measurableSet_Ioi).mpr
          (ae_of_all _ fun _ _ ↦ by positivity)), hval_exp, ENNReal.ofReal_one]
      calc ∫⁻ w in Ioi (0 : ℝ), ENNReal.ofReal ‖_‖
          ≤ ∫⁻ w in Ioi (0 : ℝ),
              ENNReal.ofReal 2 * ENNReal.ofReal (Real.exp s * Real.exp (-(Real.exp s * w))) := by
            refine setLIntegral_mono' measurableSet_Ioi fun w _ ↦ ?_
            rw [← ENNReal.ofReal_mul zero_le_two]
            refine ENNReal.ofReal_le_ofReal ?_
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
            have hle2 : ‖Complex.exp (Complex.I * w * u) - 1‖ ≤ 2 := by
              rw [show Complex.I * (w : ℂ) * (u : ℂ) = ((w * u : ℝ) : ℂ) * Complex.I by
                push_cast; ring]
              calc ‖Complex.exp (((w * u : ℝ) : ℂ) * Complex.I) - 1‖
                  ≤ ‖Complex.exp (((w * u : ℝ) : ℂ) * Complex.I)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
                _ = 2 := by rw [Complex.norm_exp_ofReal_mul_I, norm_one]; norm_num
            exact mul_le_mul_of_nonneg_right hle2 (by positivity)
        _ = ENNReal.ofReal 2 := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_lt_top.ne, hlin_exp, mul_one]
    refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ioo hb) ?_
    rw [setLIntegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by simp [Real.volume_Ioo])
  have hint_c1 : Integrable (fun w : ℝ ↦ (Complex.exp (Complex.I * w * u) - 1) *
      ((w⁻¹ * Real.exp (-w) : ℝ) : ℂ)) (volume.restrict (Ioi 0)) := by
    simpa only [one_mul] using (hint_c one_pos).integrable
  have hint_ce : Integrable (fun w : ℝ ↦ (Complex.exp (Complex.I * w * u) - 1) *
      ((w⁻¹ * Real.exp (-(Real.exp t * w)) : ℝ) : ℂ)) (volume.restrict (Ioi 0)) :=
    (hint_c (Real.exp_pos t)).integrable
  rw [integral_integral_swap hFubini, ← integral_sub hint_c1 hint_ce]
  refine setIntegral_congr_fun measurableSet_Ioi fun w hw ↦ ?_
  change 0 < w at hw
  rw [integral_const_mul, integral_complex_ofReal, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le ht.le]
  have hftc : ∫ s in (0 : ℝ)..t, Real.exp s * Real.exp (-(Real.exp s * w)) =
      w⁻¹ * Real.exp (-w) - w⁻¹ * Real.exp (-(Real.exp t * w)) := by
    have hd : ∀ s ∈ uIcc (0 : ℝ) t,
        HasDerivAt (fun x : ℝ ↦ -(w⁻¹ * Real.exp (-(Real.exp x * w))))
          (Real.exp s * Real.exp (-(Real.exp s * w))) s := fun s _ ↦ by
      have hd1 : HasDerivAt (fun x : ℝ ↦ -(Real.exp x * w)) (-(Real.exp s * w)) s :=
        ((Real.hasDerivAt_exp s).mul_const w).neg
      convert ((hd1.exp).const_mul w⁻¹).neg using 1
      field_simp [hw.ne']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((Real.continuous_exp.mul (Real.continuous_exp.comp
        ((Real.continuous_exp.mul continuous_const).neg))).intervalIntegrable 0 t)]
    simp only [Real.exp_zero, one_mul]; ring
  rw [hftc]; push_cast; ring

/-- Unconditional non-degenerate intended-domain witness for `IsTSOUProcess`, simultaneously
satisfying all hypotheses of Theorem 4.1 with $\lambda = 1$, $\alpha = 0$, $p = 1$,
$R = \delta_1 \ne 0$, $b = 0$, and $P \circ Y_0^{-1} = \delta_y$. -/
theorem exists_isTSOUProcess_nondegenerate (y : EuclideanSpace ℝ (Fin 1)) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (Y₀ : Ω → EuclideanSpace ℝ (Fin 1)) (L Y : ℝ → Ω → EuclideanSpace ℝ (Fin 1)),
      IsTSOUProcess P 1 0 1 (rdtsRosinskiMeasure 0 1 1) 0 Y₀ L Y ∧
      rdtsRosinskiMeasure 0 1 1 ≠ 0 ∧
      P.map (Y 0) = Measure.dirac y := by
  let P := cpMeasure stdExpJumpLaw
  have : IsProbabilityMeasure P := by unfold P cpMeasure; infer_instance
  let L := cpProcess 1
  let Y₀ : cpSpace → Euc 1 := fun _ ↦ y
  let Y := levyOUProcess 1 Y₀ L
  have hL : IsLevyProcess P L := isLevyProcess_cpProcess 1 stdExpJumpLaw
  have hL1 : P.map (L 1) = tsMeasure (-1) 1 (rdtsRosinskiMeasure (-1) 1 1) 0 :=
    (cpMeasure_map_one 1 stdExpJumpLaw).trans tsMeasure_neg_one_eq_compoundPoisson_exp.symm
  have hR0 := isRosinskiMeasure_rdtsRosinskiMeasure 0 1 one_pos
  have hRm1 := isRosinskiMeasure_rdtsRosinskiMeasure (-1) 1 one_pos
  refine ⟨cpSpace, inferInstance, P, Y₀, L, Y, ?_,
    rdtsRosinskiMeasure_ne_zero one_pos one_pos, ?_⟩
  · refine ⟨⟨one_pos, hL, measurable_const,
      ProbabilityTheory.indepFun_const_left y _, fun _ _ ↦ rfl⟩,
      one_pos, ⟨le_rfl, by norm_num⟩, hR0, ?_⟩
    rw [hL1, invariant_levyOUTransitionKernel_iff_charFun one_pos
      (isInfinitelyDivisible_tsMeasure (-1) 1 _ 0)]
    intro t ht z
    rw [charFun_tsMeasure (by norm_num) one_pos hR0,
      charFun_tsMeasure (by norm_num) one_pos hR0,
      logCharFun_tsMeasure (by norm_num) one_pos hRm1,
      ← Complex.exp_add, ← tsCharExp_zero_sub_exp_eq_integral_neg_one ht z, add_sub_cancel]
  · rw [show Y 0 = Y₀ from levyOUProcess_zero 1 Y₀ L, Measure.map_const, measure_univ, one_smul]

end Papers.arxiv_2203_00635
