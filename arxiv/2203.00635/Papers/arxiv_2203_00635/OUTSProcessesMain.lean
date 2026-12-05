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

public import Papers.arxiv_2203_00635.OUTSProcesses

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Density

/-!
# OUTS Process Transition Law: Lemma 6.1 and Theorem 4.2

Formalization under standard Lean axioms of Lemma 6.1 (, L1040–1095)
and Theorem 4.2 (, eq. (17), L581–608) of `arXiv:2203.00635v1`:
- `lemma_6_1_charFun` and `lemma_6_1`: temporally homogeneous transition characteristic function
  and Markov transition law for a $d$-dimensional OUTS process with BDLP
  $\mathrm{TS}^p_\alpha(\lambda R, \lambda b)$ ($\alpha \in (-\infty, 2)$, $p > 0$, $R \ne 0$);
- `isProbabilityMeasure_outsTransitionDecompMeasure` and `charFun_outsTransitionDecompMeasure`:
  probability and Fourier transform identification of `outsTransitionDecompMeasure`;
- `theorem_4_2`: exact finite-sum plus compound-Poisson transition law (17) of $Y_{s+t}$ given
  $Y_s = y$.
-/

public section
noncomputable section

namespace Papers.arxiv_2203_00635

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Real InnerProductSpace Topology ProbabilityTheory

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ### Section 1: Lemma 6.1 (, L1040–1095) -/

private lemma isRosinskiMeasure_of_ofReal_smul' {d : ℕ} {α lam : ℝ} (hlam : 0 < lam)
    {R : Measure (Euc d)} (h : IsRosinskiMeasure α (ENNReal.ofReal lam • R)) :
    IsRosinskiMeasure α R := by
  have h' := h.ofReal_smul lam⁻¹
  rw [smul_smul, ← ENNReal.ofReal_mul (inv_nonneg.mpr hlam.le), inv_mul_cancel₀ hlam.ne',
    ENNReal.ofReal_one, one_smul] at h'
  exact h'

private lemma integral_lam_mul_exp_neg_eq {lam t : ℝ} (hlam : 0 < lam) :
    lam * ∫ s in (0 : ℝ)..t, Real.exp (-lam * s) = 1 - Real.exp (-lam * t) := by
  have hd : ∀ s ∈ uIcc (0 : ℝ) t,
      HasDerivAt (fun x : ℝ ↦ -Real.exp (-lam * x) / lam) (Real.exp (-lam * s)) s := fun s _ ↦ by
    have hd1 : HasDerivAt (fun x : ℝ ↦ -lam * x) (-lam) s := by
      simpa [mul_one] using (hasDerivAt_id s).const_mul (-lam)
    convert (hd1.exp.neg).div_const lam using 1; field_simp [hlam.ne']
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 t)]
  simp only [mul_zero, Real.exp_zero]; field_simp [hlam.ne']; ring

private lemma norm_exp_inner_sub_one_le' {d : ℕ} (z x : Euc d) :
    ‖Complex.exp ((⟪z, x⟫_ℝ : ℂ) * Complex.I) - 1‖ ≤ 2 := by
  calc ‖Complex.exp ((⟪z, x⟫_ℝ : ℂ) * Complex.I) - 1‖
      ≤ ‖Complex.exp ((⟪z, x⟫_ℝ : ℂ) * Complex.I)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = 1 + 1 := by rw [Complex.norm_exp_ofReal_mul_I, norm_one]
    _ = 2 := by norm_num

private lemma integrableOn_ibgmPDF {lam α p t : ℝ} (hlam : 0 < lam) (hp : 0 < p) (ht : 0 < t) :
    IntegrableOn (ibgmPDF α (outsGamma α p : ℝ) p (Real.exp (lam * t))) (Ioi (0 : ℝ)) :=
  (integrable_of_integral_eq_one
    (integral_ibgmPDF_eq_one (Nat.cast_pos.mpr (one_le_outsGamma α p)) hp
      (Real.one_lt_exp_iff.mpr (mul_pos hlam ht)) (alpha_lt_mul_outsGamma hp))).integrableOn

private lemma measurable_exp_inner {d : ℕ} (z : Euc d) :
    Measurable (Function.uncurry fun (x : Euc d) (v : ℝ) ↦
      Complex.exp ((⟪z, v • x⟫_ℝ : ℂ) * Complex.I)) :=
  (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
    (continuous_const.inner (continuous_snd.smul continuous_fst))).mul
      continuous_const)).measurable

private lemma integrable_outsJump {d : ℕ} {lam α p t : ℝ} (hlam : 0 < lam) (_hα : α < 2)
    (hp : 0 < p) (ht : 0 < t) {R : Measure (Euc d)} (hR : IsRosinskiMeasure α R) (hR0 : R ≠ 0)
    (z : Euc d) :
    Integrable (fun x : Euc d ↦
      ((outsPoissonRate lam α p t R : ℝ) : ℂ) *
        ∫ v in Ioi (0 : ℝ), tsPsi 0 z (v • x) *
          ((ibgmPDF α (outsGamma α p : ℝ) p (Real.exp (lam * t)) v : ℝ) : ℂ))
      (normalizedMeasure R) ∧
    Integrable (fun x : Euc d ↦
      ((p * ibgmConstC α (outsGamma α p : ℝ) p (Real.exp (lam * t)) /
        (Nat.factorial (outsGamma α p - 1) : ℝ) : ℝ) : ℂ) *
        ∫ v in Ioi (0 : ℝ), tsPsi α z (v • x) *
          ((ibgmPDF α (outsGamma α p : ℝ) p (Real.exp (lam * t)) v : ℝ) : ℂ)) R := by
  have := hR.isFiniteMeasure
  set γ := outsGamma α p
  set η := Real.exp (lam * t)
  have hγ1 : 1 ≤ γ := one_le_outsGamma α p
  have hγpos : (0 : ℝ) < (γ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hη1 : 1 < η := Real.one_lt_exp_iff.mpr (mul_pos hlam ht)
  have hβ : α < p * (γ : ℝ) := alpha_lt_mul_outsGamma hp
  have : IsProbabilityMeasure (normalizedMeasure R) := isProbabilityMeasure_normalizedMeasure R hR0
  have hm_ibgm : Measurable (ibgmPDF α (γ : ℝ) p η) := measurable_ibgmPDF _ _ _ _
  have hi_pdf : IntegrableOn (ibgmPDF α (γ : ℝ) p η) (Ioi (0 : ℝ)) :=
    integrableOn_ibgmPDF hlam hp ht
  have hm_exp : Measurable (Function.uncurry fun (x : Euc d) (v : ℝ) ↦
      Complex.exp ((⟪z, v • x⟫_ℝ : ℂ) * Complex.I)) :=
    measurable_exp_inner z
  have hm_psi0 : Measurable (Function.uncurry fun (x : Euc d) (v : ℝ) ↦
      tsPsi 0 z (v • x) * ((ibgmPDF α (γ : ℝ) p η v : ℝ) : ℂ)) := by
    have hrew : (Function.uncurry fun (x : Euc d) (v : ℝ) ↦
        tsPsi 0 z (v • x) * ((ibgmPDF α (γ : ℝ) p η v : ℝ) : ℂ)) =
        Function.uncurry fun (x : Euc d) (v : ℝ) ↦
          (Complex.exp ((⟪z, v • x⟫_ℝ : ℂ) * Complex.I) - 1) *
            ((ibgmPDF α (γ : ℝ) p η v : ℝ) : ℂ) := by
      ext ⟨x, v⟩; simp [tsPsi_apply]
    rw [hrew]
    exact (hm_exp.sub measurable_const).mul
      ((Complex.continuous_ofReal.measurable.comp hm_ibgm).comp measurable_snd)
  have hint_psi0_norm : Integrable (fun x : Euc d ↦
      ∫ v in Ioi (0 : ℝ), tsPsi 0 z (v • x) * ((ibgmPDF α (γ : ℝ) p η v : ℝ) : ℂ))
      (normalizedMeasure R) := by
    refine Integrable.of_bound
      hm_psi0.stronglyMeasurable.integral_prod_right.aestronglyMeasurable
      2 (Eventually.of_forall fun x ↦ ?_)
    refine (norm_integral_le_of_norm_le (hi_pdf.const_mul 2)
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun v _ ↦ ?_))).trans ?_
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (ibgmPDF_nonneg _ _ _ _ v),
        tsPsi_apply, ite_eq_right_iff.mpr fun h ↦ by linarith, sub_zero]
      exact mul_le_mul_of_nonneg_right (norm_exp_inner_sub_one_le' _ _)
        (ibgmPDF_nonneg _ _ _ _ v)
    · rw [integral_const_mul,
        setIntegral_eq_integral_of_forall_compl_eq_zero fun v hv ↦ by
          rw [ibgmPDF_apply, ite_eq_right_iff.mpr fun hh ↦ (hv hh.2.2.2.2).elim],
        integral_ibgmPDF_eq_one hγpos hp hη1 hβ, mul_one]
  refine ⟨hint_psi0_norm.const_mul _, ?_⟩
  have hint1 : Integrable (fun x : Euc d ↦
      ∫ v in Ioi (0 : ℝ), tsPsi 0 z (v • x) * ((ibgmPDF α (γ : ℝ) p η v : ℝ) : ℂ)) R := by
    have hsm := hint_psi0_norm
    rw [normalizedMeasure_def, integrable_smul_measure] at hsm
    · exact hsm
    · exact ENNReal.inv_ne_zero.mpr (measure_ne_top R univ)
    · exact ENNReal.inv_ne_top.mpr (Measure.measure_univ_ne_zero.mpr hR0)
  by_cases h1 : 1 ≤ α
  · have h1_mom := integral_rpow_ibgmMeasure hγ1 hp hη1 hβ (ξ := 1) (by linarith)
    rw [ibgmMeasure_def, TauCeti.Probability.integral_withDensity_ofReal
      hm_ibgm.aemeasurable (ae_of_all _ (ibgmPDF_nonneg _ _ _ _)),
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi (0 : ℝ)) fun v hv ↦ by
        rw [ibgmPDF_apply, ite_eq_right_iff.mpr fun hh ↦ (hv hh.2.2.2.2).elim, zero_smul]]
      at h1_mom
    set M₁ : ℝ := ∫ v in Ioi (0 : ℝ), v * ibgmPDF α (γ : ℝ) p η v
    have hM₁_nn : 0 ≤ M₁ :=
      setIntegral_nonneg measurableSet_Ioi fun v hv ↦
        mul_nonneg (le_of_lt hv) (ibgmPDF_nonneg _ _ _ _ v)
    have hint2 : Integrable (fun x : Euc d ↦
        ∫ v in Ioi (0 : ℝ), ((⟪z, v • x⟫_ℝ : ℂ) * Complex.I) *
          ((ibgmPDF α (γ : ℝ) p η v : ℝ) : ℂ)) R := by
      have hdom := (((innerSL ℝ z).integrable_comp (hR.integrable_id h1)).norm).const_mul M₁
      have hm2 : Measurable (Function.uncurry fun (x : Euc d) (v : ℝ) ↦
          ((⟪z, v • x⟫_ℝ : ℂ) * Complex.I) * ((ibgmPDF α (γ : ℝ) p η v : ℝ) : ℂ)) :=
        (((Complex.continuous_ofReal.comp
            (continuous_const.inner (continuous_snd.smul continuous_fst))).mul
              continuous_const).measurable).mul
          ((Complex.continuous_ofReal.measurable.comp hm_ibgm).comp measurable_snd)
      refine hdom.mono'
        hm2.stronglyMeasurable.integral_prod_right.aestronglyMeasurable
        (Eventually.of_forall fun x ↦ ?_)
      have hrew : (fun v : ℝ ↦ ((⟪z, v • x⟫_ℝ : ℂ) * Complex.I) *
          ((ibgmPDF α (γ : ℝ) p η v : ℝ) : ℂ)) =
          fun v : ℝ ↦ ((v * ibgmPDF α (γ : ℝ) p η v : ℝ) : ℂ) *
            ((⟪z, x⟫_ℝ : ℂ) * Complex.I) := by
        ext v; rw [real_inner_smul_right]; push_cast; ring
      rw [hrew, integral_mul_const, integral_complex_ofReal, norm_mul, Complex.norm_real,
        norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs,
        abs_of_nonneg hM₁_nn]
      exact mul_le_mul_of_nonneg_left le_rfl hM₁_nn
    have hsub_v : ∀ x : Euc d,
        (∫ v in Ioi (0 : ℝ), tsPsi 0 z (v • x) * ((ibgmPDF α (γ : ℝ) p η v : ℝ) : ℂ)) -
        (∫ v in Ioi (0 : ℝ), ((⟪z, v • x⟫_ℝ : ℂ) * Complex.I) *
          ((ibgmPDF α (γ : ℝ) p η v : ℝ) : ℂ)) =
        ∫ v in Ioi (0 : ℝ), tsPsi α z (v • x) * ((ibgmPDF α (γ : ℝ) p η v : ℝ) : ℂ) := fun x ↦ by
      have hv1 : IntegrableOn (fun v : ℝ ↦ tsPsi 0 z (v • x) *
          ((ibgmPDF α (γ : ℝ) p η v : ℝ) : ℂ)) (Ioi 0) := by
        refine (hi_pdf.const_mul 2).mono'
          ((hm_psi0.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
          ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun v _ ↦ ?_))
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (ibgmPDF_nonneg _ _ _ _ v),
          tsPsi_apply, ite_eq_right_iff.mpr fun h ↦ by linarith, sub_zero]
        exact mul_le_mul_of_nonneg_right (norm_exp_inner_sub_one_le' _ _)
          (ibgmPDF_nonneg _ _ _ _ v)
      have hv2 : IntegrableOn (fun v : ℝ ↦ ((⟪z, v • x⟫_ℝ : ℂ) * Complex.I) *
          ((ibgmPDF α (γ : ℝ) p η v : ℝ) : ℂ)) (Ioi 0) := by
        have h1i := integrable_rpow_ibgmMeasure hγ1 hp hη1 hβ (ξ := 1) (by linarith)
        rw [ibgmMeasure_def, TauCeti.Probability.integrable_withDensity_ofReal_iff
          hm_ibgm.aemeasurable (ae_of_all _ (ibgmPDF_nonneg _ _ _ _))] at h1i
        have hrew : (fun v : ℝ ↦ ((⟪z, v • x⟫_ℝ : ℂ) * Complex.I) *
            ((ibgmPDF α (γ : ℝ) p η v : ℝ) : ℂ)) =
            fun v : ℝ ↦ ((ibgmPDF α (γ : ℝ) p η v * v ^ (1 : ℝ) : ℝ) : ℂ) *
              ((⟪z, x⟫_ℝ : ℂ) * Complex.I) := by
          ext v; rw [real_inner_smul_right, Real.rpow_one]; push_cast; ring
        rw [hrew]; exact (h1i.integrableOn.ofReal (𝕜 := ℂ)).mul_const _
      rw [← integral_sub hv1 hv2]
      refine setIntegral_congr_fun measurableSet_Ioi fun v _ ↦ ?_
      simp only [tsPsi_apply, show ¬ (1 : ℝ) ≤ 0 by norm_num, h1, ↓reduceIte, sub_zero]; ring
    exact ((hint1.sub hint2).const_mul _).congr (Eventually.of_forall fun x ↦ by
      dsimp only [Pi.sub_apply]; rw [hsub_v])
  · have hsub_v : ∀ x : Euc d,
        (∫ v in Ioi (0 : ℝ), tsPsi 0 z (v • x) * ((ibgmPDF α (γ : ℝ) p η v : ℝ) : ℂ)) =
        ∫ v in Ioi (0 : ℝ), tsPsi α z (v • x) * ((ibgmPDF α (γ : ℝ) p η v : ℝ) : ℂ) := fun x ↦
      setIntegral_congr_fun measurableSet_Ioi fun v _ ↦ by
        simp only [tsPsi_apply, show ¬ (1 : ℝ) ≤ 0 by norm_num, h1, ↓reduceIte, sub_zero]
    exact (hint1.const_mul
      ((p * ibgmConstC α (γ : ℝ) p η / (Nat.factorial (γ - 1) : ℝ) : ℝ) : ℂ)).congr
      (Eventually.of_forall fun x ↦ by dsimp only; rw [hsub_v])

/-- **Lemma 6.1** (, L1043–1048): characteristic function identity
$\int_{\mathbb{R}^d} e^{i\langle x, z\rangle}\,P_t(y, dx) = \exp(C_t(y, z))$ for the OUTS
transition kernel with BDLP $\mathrm{TS}^p_\alpha(\lambda R, \lambda b)$. -/
theorem lemma_6_1_charFun {d : ℕ} {lam α p : ℝ} (hlam : 0 < lam) (hα : α < 2) (hp : 0 < p)
    {R : Measure (EuclideanSpace ℝ (Fin d))} (hR : IsRosinskiMeasure α R) (hR0 : R ≠ 0)
    (b : EuclideanSpace ℝ (Fin d)) {t : ℝ} (ht : 0 < t) (y z : EuclideanSpace ℝ (Fin d)) :
    charFun (levyOUTransitionKernel lam (tsMeasure α p (ENNReal.ofReal lam • R) (lam • b)) t y)
        z =
      Complex.exp (outsCharExp lam α p R b t y z) := by
  have := hR.isFiniteMeasure
  set γ := outsGamma α p
  set η := Real.exp (lam * t)
  have hγ1 : 1 ≤ γ := one_le_outsGamma α p
  have hγpos : (0 : ℝ) < (γ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hη1 : 1 < η := Real.one_lt_exp_iff.mpr (mul_pos hlam ht)
  have hβ : α < p * (γ : ℝ) := alpha_lt_mul_outsGamma hp
  have hR_lam : IsRosinskiMeasure α (ENNReal.ofReal lam • R) := hR.ofReal_smul lam
  rw [charFun_levyOUTransitionKernel hlam (isInfinitelyDivisible_tsMeasure _ _ _ _) ht.le y z,
    logCharFun_tsMeasure hα hp hR_lam]
  congr 1
  simp_rw [tsCharExp_ofReal_smul _ _ _ _ _ hlam.le,
    tsCharExp_eq_integral_tsLevyMeasure hα hp hR b, mul_add]
  have hcont_drift : Continuous fun s : ℝ ↦
      (lam : ℂ) * ((⟪b, Real.exp (-lam * s) • z⟫_ℝ : ℂ) * Complex.I) :=
    continuous_const.mul ((Complex.continuous_ofReal.comp
      ((innerSL ℝ b).continuous.comp
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul
          continuous_const))).mul
      continuous_const)
  have hcont_jump : Continuous fun s : ℝ ↦
      (lam : ℂ) * ∫ y', tsPsi α (Real.exp (-lam * s) • z) y' ∂(tsLevyMeasure α p R) := by
    have hcont_all : Continuous fun s : ℝ ↦
        (lam : ℂ) * tsCharExp α p R b (Real.exp (-lam * s) • z) :=
      continuous_const.mul ((continuous_tsCharExp hα hp hR b).comp
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul continuous_const))
    have heq : (fun s : ℝ ↦
        (lam : ℂ) * ∫ y', tsPsi α (Real.exp (-lam * s) • z) y' ∂(tsLevyMeasure α p R)) =
        fun s ↦ (lam : ℂ) * tsCharExp α p R b (Real.exp (-lam * s) • z) -
          (lam : ℂ) * ((⟪b, Real.exp (-lam * s) • z⟫_ℝ : ℂ) * Complex.I) := by
      ext s; rw [tsCharExp_eq_integral_tsLevyMeasure hα hp hR, mul_add, add_sub_cancel_left]
    rw [heq]; exact hcont_all.sub hcont_drift
  have hjump_eq : (∫ s in (0 : ℝ)..t,
        (lam : ℂ) * ∫ y', tsPsi α (Real.exp (-lam * s) • z) y' ∂(tsLevyMeasure α p R)) =
      ∫ x, (∫ v in Ioi (0 : ℝ), tsPsi α z (v • x) *
        ((v⁻¹ * ∫ u in Ioo v (v * Real.exp (lam * t)),
          u ^ (-1 - α) * Real.exp (-(u ^ p)) : ℝ) : ℂ)) ∂R := by
    rw [intervalIntegral.integral_const_mul]
    exact integral_tsLevy_exp_smul_eq hlam hα hp ht hR z
  rw [intervalIntegral.integral_add (hcont_drift.intervalIntegrable 0 t)
    (hcont_jump.intervalIntegrable 0 t), hjump_eq]
  have hdrift : ∫ s in (0 : ℝ)..t,
      (lam : ℂ) * ((⟪b, Real.exp (-lam * s) • z⟫_ℝ : ℂ) * Complex.I) =
      (⟪(1 - Real.exp (-lam * t)) • b, z⟫_ℝ : ℂ) * Complex.I := by
    have hfactor : (fun s : ℝ ↦ (lam : ℂ) * ((⟪b, Real.exp (-lam * s) • z⟫_ℝ : ℂ) * Complex.I)) =
        fun s ↦ ((⟪b, z⟫_ℝ : ℂ) * Complex.I * (lam : ℂ)) * (Real.exp (-lam * s) : ℂ) := by
      ext s; rw [real_inner_smul_right]; push_cast; ring
    rw [hfactor, intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
      mul_assoc, ← Complex.ofReal_mul, integral_lam_mul_exp_neg_eq hlam,
      real_inner_smul_left]; push_cast; ring
  rw [hdrift, outsCharExp_apply]
  dsimp only
  have hterm0 := outs_term0_eq hlam hα hp ht hR z
  have htermN (n : ℕ) (hn : n ∈ Finset.Icc 1 (outsGamma α p - 1)) :=
    outs_termN_eq hlam hα hp ht hR z (n := n) hn
  obtain ⟨hjump_norm_int, hjump_int⟩ := integrable_outsJump hlam hα hp ht hR hR0 z
  have hRuniv : R.real univ ≠ 0 :=
    (ENNReal.toReal_pos (Measure.measure_univ_ne_zero.mpr hR0) (measure_ne_top R univ)).ne'
  have hb0_term : (⟪outsDriftShift0 lam α p t R, z⟫_ℝ : ℂ) * Complex.I =
      if 1 ≤ α then
        ((p * ibgmConstC α (γ : ℝ) p η / (Nat.factorial (γ - 1) : ℝ) : ℝ) : ℂ) *
          ∫ x, (∫ v in Ioi (0 : ℝ), ((⟪z, v • x⟫_ℝ : ℂ) * Complex.I) *
            ((ibgmPDF α (γ : ℝ) p η v : ℝ) : ℂ)) ∂R
      else 0 := by
    by_cases h1 : 1 ≤ α
    · simp only [outsDriftShift0_def, h1, ↓reduceIte, real_inner_smul_left]
      rw [normalizedMeasure_def, integral_smul_measure, ENNReal.toReal_inv,
        real_inner_smul_left]
      have hcomm : ⟪∫ x, x ∂R, z⟫_ℝ = ∫ x, ⟪z, x⟫_ℝ ∂R := by
        rw [real_inner_comm]; exact ((innerSL ℝ z).integral_comp_comm (hR.integrable_id h1)).symm
      rw [hcomm]
      have hm_ibgm : Measurable (ibgmPDF α (γ : ℝ) p η) := measurable_ibgmPDF _ _ _ _
      have h1_mom : ∫ w, w ∂ibgmMeasure α (γ : ℝ) p η =
          ∫ v in Ioi (0 : ℝ), v * ibgmPDF α (γ : ℝ) p η v := by
        rw [ibgmMeasure_def, TauCeti.Probability.integral_withDensity_ofReal
          hm_ibgm.aemeasurable (ae_of_all _ (ibgmPDF_nonneg _ _ _ _)),
          ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi (0 : ℝ)) fun v hv ↦ by
            rw [ibgmPDF_apply, ite_eq_right_iff.mpr fun hh ↦ (hv hh.2.2.2.2).elim, zero_smul]]
        exact setIntegral_congr_fun measurableSet_Ioi fun v _ ↦ by rw [smul_eq_mul, mul_comm]
      have hinner_v : ∀ x : Euc d, (∫ v in Ioi (0 : ℝ), ((⟪z, v • x⟫_ℝ : ℂ) * Complex.I) *
          ((ibgmPDF α (γ : ℝ) p η v : ℝ) : ℂ)) =
          ((∫ v in Ioi (0 : ℝ), v * ibgmPDF α (γ : ℝ) p η v : ℝ) : ℂ) *
            ((⟪z, x⟫_ℝ : ℂ) * Complex.I) := fun x ↦ by
        have hrew : (fun v : ℝ ↦ ((⟪z, v • x⟫_ℝ : ℂ) * Complex.I) *
            ((ibgmPDF α (γ : ℝ) p η v : ℝ) : ℂ)) =
            fun v : ℝ ↦ ((v * ibgmPDF α (γ : ℝ) p η v : ℝ) : ℂ) *
              ((⟪z, x⟫_ℝ : ℂ) * Complex.I) := by
          ext v; rw [real_inner_smul_right]; push_cast; ring
        rw [hrew, integral_mul_const, integral_complex_ofReal]
      have hRuniv' : (R univ).toReal ≠ 0 := hRuniv
      simp only [hinner_v, integral_const_mul, outsPoissonRate_def, Measure.real]
      rw [h1_mom, integral_mul_const, integral_complex_ofReal]
      push_cast; field_simp [hRuniv']; ring
    · rw [outsDriftShift0_def, ite_eq_right_iff.mpr fun h ↦ absurd h h1,
        ite_eq_right_iff.mpr fun h ↦ absurd h h1, inner_zero_left, Complex.ofReal_zero, zero_mul]
  have hcp_term : ((outsPoissonRate lam α p t R : ℝ) : ℂ) *
      (∫ x, (∫ v in Ioi (0 : ℝ), tsPsi 0 z (v • x) *
        ((ibgmPDF α (γ : ℝ) p η v : ℝ) : ℂ)) ∂(normalizedMeasure R)) -
      (⟪outsDriftShift0 lam α p t R, z⟫_ℝ : ℂ) * Complex.I =
      ∫ x, ((p * ibgmConstC α (γ : ℝ) p η / (Nat.factorial (γ - 1) : ℝ) : ℝ) : ℂ) *
        (∫ v in Ioi (0 : ℝ), tsPsi α z (v • x) *
          ((ibgmPDF α (γ : ℝ) p η v : ℝ) : ℂ)) ∂R := by
    have hnorm_rew : ((outsPoissonRate lam α p t R : ℝ) : ℂ) *
        (∫ x, (∫ v in Ioi (0 : ℝ), tsPsi 0 z (v • x) *
          ((ibgmPDF α (γ : ℝ) p η v : ℝ) : ℂ)) ∂(normalizedMeasure R)) =
        ∫ x, ((p * ibgmConstC α (γ : ℝ) p η / (Nat.factorial (γ - 1) : ℝ) : ℝ) : ℂ) *
          (∫ v in Ioi (0 : ℝ), tsPsi 0 z (v • x) *
            ((ibgmPDF α (γ : ℝ) p η v : ℝ) : ℂ)) ∂R := by
      have hRuniv' : (R univ).toReal ≠ 0 := hRuniv
      rw [normalizedMeasure_def, integral_smul_measure, ENNReal.toReal_inv,
        Complex.real_smul, ← mul_assoc, ← integral_const_mul (μ := R)]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      rw [outsPoissonRate_def, Measure.real]; dsimp only [γ, η]
      push_cast; field_simp [hRuniv']
    rw [hnorm_rew, hb0_term]
    have hm_ibgm : Measurable (ibgmPDF α (γ : ℝ) p η) := measurable_ibgmPDF _ _ _ _
    have hi_pdf : IntegrableOn (ibgmPDF α (γ : ℝ) p η) (Ioi (0 : ℝ)) :=
      (integrable_of_integral_eq_one (integral_ibgmPDF_eq_one hγpos hp hη1 hβ)).integrableOn
    have hm_exp : Measurable (Function.uncurry fun (x : Euc d) (v : ℝ) ↦
        Complex.exp ((⟪z, v • x⟫_ℝ : ℂ) * Complex.I)) :=
      (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
        (continuous_const.inner (continuous_snd.smul continuous_fst))).mul
          continuous_const)).measurable
    have hm_psi0 : Measurable (Function.uncurry fun (x : Euc d) (v : ℝ) ↦
        tsPsi 0 z (v • x) * ((ibgmPDF α (γ : ℝ) p η v : ℝ) : ℂ)) := by
      have hrew : (Function.uncurry fun (x : Euc d) (v : ℝ) ↦
          tsPsi 0 z (v • x) * ((ibgmPDF α (γ : ℝ) p η v : ℝ) : ℂ)) =
          Function.uncurry fun (x : Euc d) (v : ℝ) ↦
            (Complex.exp ((⟪z, v • x⟫_ℝ : ℂ) * Complex.I) - 1) *
              ((ibgmPDF α (γ : ℝ) p η v : ℝ) : ℂ) := by
        ext ⟨x, v⟩; simp [tsPsi_apply]
      rw [hrew]
      exact (hm_exp.sub measurable_const).mul
        ((Complex.continuous_ofReal.measurable.comp hm_ibgm).comp measurable_snd)
    have hint1 : Integrable (fun x : Euc d ↦
        ∫ v in Ioi (0 : ℝ), tsPsi 0 z (v • x) * ((ibgmPDF α (γ : ℝ) p η v : ℝ) : ℂ)) R := by
      have hsm := hjump_norm_int
      rw [normalizedMeasure_def, integrable_smul_measure] at hsm
      · exact (hsm.const_mul
          (((outsPoissonRate lam α p t R : ℝ) : ℂ)⁻¹)).congr
          (Eventually.of_forall fun x ↦ by
            dsimp only
            rw [inv_mul_cancel_left₀
              (Complex.ofReal_ne_zero.mpr (outsPoissonRate_pos hlam hp ht hR0).ne')])
      · exact ENNReal.inv_ne_zero.mpr (measure_ne_top R univ)
      · exact ENNReal.inv_ne_top.mpr (Measure.measure_univ_ne_zero.mpr hR0)
    by_cases h1 : 1 ≤ α
    · simp only [h1, ↓reduceIte]
      set M₁ : ℝ := ∫ v in Ioi (0 : ℝ), v * ibgmPDF α (γ : ℝ) p η v
      have hM₁_nn : 0 ≤ M₁ :=
        setIntegral_nonneg measurableSet_Ioi fun v hv ↦
          mul_nonneg (le_of_lt hv) (ibgmPDF_nonneg _ _ _ _ v)
      have hint2 : Integrable (fun x : Euc d ↦
          ∫ v in Ioi (0 : ℝ), ((⟪z, v • x⟫_ℝ : ℂ) * Complex.I) *
            ((ibgmPDF α (γ : ℝ) p η v : ℝ) : ℂ)) R := by
        have hdom := (((innerSL ℝ z).integrable_comp (hR.integrable_id h1)).norm).const_mul M₁
        have hm2 : Measurable (Function.uncurry fun (x : Euc d) (v : ℝ) ↦
            ((⟪z, v • x⟫_ℝ : ℂ) * Complex.I) * ((ibgmPDF α (γ : ℝ) p η v : ℝ) : ℂ)) :=
          (((Complex.continuous_ofReal.comp
              (continuous_const.inner (continuous_snd.smul continuous_fst))).mul
                continuous_const).measurable).mul
            ((Complex.continuous_ofReal.measurable.comp hm_ibgm).comp measurable_snd)
        refine hdom.mono'
          hm2.stronglyMeasurable.integral_prod_right.aestronglyMeasurable
          (Eventually.of_forall fun x ↦ ?_)
        have hrew : (fun v : ℝ ↦ ((⟪z, v • x⟫_ℝ : ℂ) * Complex.I) *
            ((ibgmPDF α (γ : ℝ) p η v : ℝ) : ℂ)) =
            fun v : ℝ ↦ ((v * ibgmPDF α (γ : ℝ) p η v : ℝ) : ℂ) *
              ((⟪z, x⟫_ℝ : ℂ) * Complex.I) := by
          ext v; rw [real_inner_smul_right]; push_cast; ring
        rw [hrew, integral_mul_const, integral_complex_ofReal, norm_mul, Complex.norm_real,
          norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs,
          abs_of_nonneg hM₁_nn]
        exact mul_le_mul_of_nonneg_left le_rfl hM₁_nn
      rw [← integral_const_mul (μ := R), ← integral_sub (hint1.const_mul _) (hint2.const_mul _)]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only [Pi.sub_apply]
      rw [← mul_sub]; congr 1
      have hv1 : IntegrableOn (fun v : ℝ ↦ tsPsi 0 z (v • x) *
          ((ibgmPDF α (γ : ℝ) p η v : ℝ) : ℂ)) (Ioi 0) := by
        have hdom1 : Integrable (fun v : ℝ ↦ ((2 * ibgmPDF α (γ : ℝ) p η v : ℝ) : ℂ))
            (volume.restrict (Ioi 0)) := (hi_pdf.const_mul 2).ofReal
        refine hdom1.mono
          ((hm_psi0.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
          ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun v _ ↦ ?_))
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (ibgmPDF_nonneg _ _ _ _ v),
          Complex.norm_real,
            Real.norm_of_nonneg (mul_nonneg (by norm_num) (ibgmPDF_nonneg _ _ _ _ v)),
          tsPsi_apply, ite_eq_right_iff.mpr fun h ↦ by linarith, sub_zero]
        exact mul_le_mul_of_nonneg_right (norm_exp_inner_sub_one_le' _ _)
          (ibgmPDF_nonneg _ _ _ _ v)
      have hv2 : IntegrableOn (fun v : ℝ ↦ ((⟪z, v • x⟫_ℝ : ℂ) * Complex.I) *
          ((ibgmPDF α (γ : ℝ) p η v : ℝ) : ℂ)) (Ioi 0) := by
        have h1i := integrable_rpow_ibgmMeasure hγ1 hp hη1 hβ (ξ := 1) (by linarith)
        rw [ibgmMeasure_def, TauCeti.Probability.integrable_withDensity_ofReal_iff
          hm_ibgm.aemeasurable (ae_of_all _ (ibgmPDF_nonneg _ _ _ _))] at h1i
        have hrew : (fun v : ℝ ↦ ((⟪z, v • x⟫_ℝ : ℂ) * Complex.I) *
            ((ibgmPDF α (γ : ℝ) p η v : ℝ) : ℂ)) =
            fun v : ℝ ↦ ((ibgmPDF α (γ : ℝ) p η v * v ^ (1 : ℝ) : ℝ) : ℂ) *
              ((⟪z, x⟫_ℝ : ℂ) * Complex.I) := by
          ext v; rw [real_inner_smul_right, Real.rpow_one]; push_cast; ring
        rw [hrew]; exact (h1i.integrableOn.ofReal (𝕜 := ℂ)).mul_const _
      rw [← integral_sub hv1 hv2]
      refine setIntegral_congr_fun measurableSet_Ioi fun v _ ↦ ?_
      simp only [tsPsi_apply, show ¬ (1 : ℝ) ≤ 0 by norm_num, h1, ↓reduceIte, sub_zero]; ring
    · simp only [h1, ↓reduceIte, sub_zero, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      refine setIntegral_congr_fun measurableSet_Ioi fun v _ ↦ ?_
      simp only [tsPsi_apply, show ¬ (1 : ℝ) ≤ 0 by norm_num, h1, ↓reduceIte, sub_zero]
  have hsum_Rn : (∑ n ∈ Finset.Icc 1 (γ - 1),
      ∫ x, (∫ w in Ioi (0 : ℝ), tsPsi (α - (n : ℝ) * p) (Real.exp (-lam * t) • z) (w • x) *
        ((w ^ ((n : ℝ) * p - 1 - α) * Real.exp (-(w ^ p)) : ℝ) : ℂ))
          ∂(outsRosinskiN lam α p t R n)) -
      ∑ n ∈ Finset.Icc 1 (γ - 1), (⟪outsDriftShiftN lam α p t R n, z⟫_ℝ : ℂ) * Complex.I =
      ∑ n ∈ Finset.Icc 1 (γ - 1),
        ∫ x, ((Real.exp (lam * t * ((n : ℝ) * p - α)) * outsKappa lam α p t n : ℝ) : ℂ) *
          (∫ v in Ioi (0 : ℝ), tsPsi α z (v • x) *
            ((v ^ ((n : ℝ) * p - 1 - α) * Real.exp (-(v ^ p * η ^ p)) : ℝ) : ℂ)) ∂R := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun n hn ↦ (htermN n hn).2
  have hts_sum : (∫ x, ((Real.exp (-α * lam * t) * expQuot (lam * t) α : ℝ) : ℂ) *
        (∫ v in Ioi (0 : ℝ), tsPsi α z (v • x) *
          ((v ^ (-1 - α) * Real.exp (-(v ^ p * η ^ p)) : ℝ) : ℂ)) ∂R) +
      (∑ n ∈ Finset.Icc 1 (γ - 1),
        ∫ x, ((Real.exp (lam * t * ((n : ℝ) * p - α)) * outsKappa lam α p t n : ℝ) : ℂ) *
          (∫ v in Ioi (0 : ℝ), tsPsi α z (v • x) *
            ((v ^ ((n : ℝ) * p - 1 - α) * Real.exp (-(v ^ p * η ^ p)) : ℝ) : ℂ)) ∂R) +
      (∫ x, ((p * ibgmConstC α (γ : ℝ) p η / (Nat.factorial (γ - 1) : ℝ) : ℝ) : ℂ) *
        (∫ v in Ioi (0 : ℝ), tsPsi α z (v • x) *
          ((ibgmPDF α (γ : ℝ) p η v : ℝ) : ℂ)) ∂R) =
      ∫ x, (∫ v in Ioi (0 : ℝ), tsPsi α z (v • x) *
        ((v⁻¹ * ∫ u in Ioo v (v * η),
          u ^ (-1 - α) * Real.exp (-(u ^ p)) : ℝ) : ℂ)) ∂R := by
    have hint12 : Integrable (fun x : Euc d ↦
        ((Real.exp (-α * lam * t) * expQuot (lam * t) α : ℝ) : ℂ) *
          (∫ v in Ioi (0 : ℝ), tsPsi α z (v • x) *
            ((v ^ (-1 - α) * Real.exp (-(v ^ p * η ^ p)) : ℝ) : ℂ)) +
        ∑ n ∈ Finset.Icc 1 (γ - 1),
          ((Real.exp (lam * t * ((n : ℝ) * p - α)) * outsKappa lam α p t n : ℝ) : ℂ) *
            (∫ v in Ioi (0 : ℝ), tsPsi α z (v • x) *
              ((v ^ ((n : ℝ) * p - 1 - α) * Real.exp (-(v ^ p * η ^ p)) : ℝ) : ℂ))) R :=
      hterm0.1.add (integrable_finsetSum _ fun n hn ↦ (htermN n hn).1)
    rw [← integral_finsetSum _ fun n hn ↦ (htermN n hn).1,
      ← integral_add hterm0.1 (integrable_finsetSum _ fun n hn ↦ (htermN n hn).1),
      ← integral_add hint12 hjump_int]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only [Pi.add_apply, Finset.sum_apply]
    have hv0 : IntegrableOn (fun v : ℝ ↦
        ((Real.exp (-α * lam * t) * expQuot (lam * t) α : ℝ) : ℂ) *
          (tsPsi α z (v • x) *
            ((v ^ (-1 - α) * Real.exp (-(v ^ p * η ^ p)) : ℝ) : ℂ))) (Ioi 0) := by
      have haes0 : AEStronglyMeasurable (fun v : ℝ ↦ tsPsi α z (v • x) *
          ((v ^ (-1 - α) * Real.exp (-(v ^ p * η ^ p)) : ℝ) : ℂ))
          (volume.restrict (Ioi 0)) :=
        ((by simp only [tsPsi_apply]; split_ifs <;> fun_prop :
            Continuous fun v : ℝ ↦ tsPsi α z (v • x)).measurable.mul
          (Complex.measurable_ofReal.comp (by fun_prop))).aestronglyMeasurable
      have hdom0 : Integrable (fun v : ℝ ↦ tsPsi α z (v • x) *
          ((v ^ (0 - 1 - α) * Real.exp (-(v ^ p)) : ℝ) : ℂ)) (volume.restrict (Ioi 0)) :=
        integrableOn_tsPsi_rpow_exp_shift hα hp le_rfl z x
      refine (hdom0.mono haes0
        ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun v (hv : 0 < v) ↦
          ?_))).const_mul _
      rw [norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hv.le _) (Real.exp_nonneg _)),
        norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hv.le _) (Real.exp_nonneg _)),
        zero_sub]
      have hηp : 1 ≤ η ^ p := Real.one_le_rpow hη1.le hp.le
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by nlinarith [Real.rpow_nonneg hv.le p]))
        (Real.rpow_nonneg hv.le _)) (norm_nonneg _)
    have hvn : ∀ n ∈ Finset.Icc 1 (γ - 1), IntegrableOn (fun v : ℝ ↦
        ((Real.exp (lam * t * ((n : ℝ) * p - α)) * outsKappa lam α p t n : ℝ) : ℂ) *
          (tsPsi α z (v • x) *
            ((v ^ ((n : ℝ) * p - 1 - α) * Real.exp (-(v ^ p * η ^ p)) : ℝ) : ℂ))) (Ioi 0) :=
      fun n hn ↦ by
        have hnp : 0 ≤ (n : ℝ) * p := by positivity
        have haes_n : AEStronglyMeasurable (fun v : ℝ ↦ tsPsi α z (v • x) *
            ((v ^ ((n : ℝ) * p - 1 - α) * Real.exp (-(v ^ p * η ^ p)) : ℝ) : ℂ))
            (volume.restrict (Ioi 0)) :=
          ((by simp only [tsPsi_apply]; split_ifs <;> fun_prop :
              Continuous fun v : ℝ ↦ tsPsi α z (v • x)).measurable.mul
            (Complex.measurable_ofReal.comp (by fun_prop))).aestronglyMeasurable
        have hdom_n : Integrable (fun v : ℝ ↦ tsPsi α z (v • x) *
            ((v ^ ((n : ℝ) * p - 1 - α) * Real.exp (-(v ^ p)) : ℝ) : ℂ))
            (volume.restrict (Ioi 0)) :=
          integrableOn_tsPsi_rpow_exp_shift hα hp hnp z x
        refine (hdom_n.mono haes_n
          ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun v (hv : 0 < v) ↦
            ?_))).const_mul _
        rw [norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hv.le _) (Real.exp_nonneg _)),
          norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hv.le _) (Real.exp_nonneg _))]
        have hηp : 1 ≤ η ^ p := Real.one_le_rpow hη1.le hp.le
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (by nlinarith [Real.rpow_nonneg hv.le p]))
          (Real.rpow_nonneg hv.le _)) (norm_nonneg _)
    have hvcp : IntegrableOn (fun v : ℝ ↦
        ((p * ibgmConstC α (γ : ℝ) p η / (Nat.factorial (γ - 1) : ℝ) : ℝ) : ℂ) *
          (tsPsi α z (v • x) * ((ibgmPDF α (γ : ℝ) p η v : ℝ) : ℂ))) (Ioi 0) := by
      have hm_ibgm : Measurable (ibgmPDF α (γ : ℝ) p η) := measurable_ibgmPDF _ _ _ _
      have hi_pdf : IntegrableOn (ibgmPDF α (γ : ℝ) p η) (Ioi (0 : ℝ)) :=
        (integrable_of_integral_eq_one (integral_ibgmPDF_eq_one hγpos hp hη1 hβ)).integrableOn
      have hm_exp : Measurable (Function.uncurry fun (x : Euc d) (v : ℝ) ↦
          Complex.exp ((⟪z, v • x⟫_ℝ : ℂ) * Complex.I)) :=
        (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
          (continuous_const.inner (continuous_snd.smul continuous_fst))).mul
            continuous_const)).measurable
      have hdom_v1 : IntegrableOn (fun v : ℝ ↦
          (Complex.exp ((⟪z, v • x⟫_ℝ : ℂ) * Complex.I) - 1) *
            ((ibgmPDF α (γ : ℝ) p η v : ℝ) : ℂ)) (Ioi 0) := by
        have hm1 : Measurable fun v : ℝ ↦
            (Complex.exp ((⟪z, v • x⟫_ℝ : ℂ) * Complex.I) - 1) *
              ((ibgmPDF α (γ : ℝ) p η v : ℝ) : ℂ) :=
          (((hm_exp.comp (measurable_const.prodMk measurable_id)).sub measurable_const).mul
            (Complex.continuous_ofReal.measurable.comp hm_ibgm))
        have hdom_c : Integrable (fun v : ℝ ↦ ((2 * ibgmPDF α (γ : ℝ) p η v : ℝ) : ℂ))
            (volume.restrict (Ioi 0)) := (hi_pdf.const_mul 2).ofReal
        refine hdom_c.mono hm1.aestronglyMeasurable
          ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun v _ ↦ ?_))
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (ibgmPDF_nonneg _ _ _ _ v),
          Complex.norm_real,
            Real.norm_of_nonneg (mul_nonneg (by norm_num) (ibgmPDF_nonneg _ _ _ _ v))]
        refine mul_le_mul_of_nonneg_right ?_ (ibgmPDF_nonneg _ _ _ _ v)
        calc ‖Complex.exp ((⟪z, v • x⟫_ℝ : ℂ) * Complex.I) - 1‖
            ≤ ‖Complex.exp ((⟪z, v • x⟫_ℝ : ℂ) * Complex.I)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
          _ = 2 := by rw [Complex.norm_exp_ofReal_mul_I, norm_one]; norm_num
      by_cases h1 : 1 ≤ α
      · have hdom_v2 : IntegrableOn (fun v : ℝ ↦
            ((⟪z, v • x⟫_ℝ : ℂ) * Complex.I) * ((ibgmPDF α (γ : ℝ) p η v : ℝ) : ℂ)) (Ioi 0) := by
          have h1i := integrable_rpow_ibgmMeasure hγ1 hp hη1 hβ (ξ := 1) (by linarith)
          rw [ibgmMeasure_def, TauCeti.Probability.integrable_withDensity_ofReal_iff
            hm_ibgm.aemeasurable (ae_of_all _ (ibgmPDF_nonneg _ _ _ _))] at h1i
          have hrew : (fun v : ℝ ↦ ((⟪z, v • x⟫_ℝ : ℂ) * Complex.I) *
              ((ibgmPDF α (γ : ℝ) p η v : ℝ) : ℂ)) =
              fun v : ℝ ↦ ((ibgmPDF α (γ : ℝ) p η v * v ^ (1 : ℝ) : ℝ) : ℂ) *
                ((⟪z, x⟫_ℝ : ℂ) * Complex.I) := by
            ext v; rw [real_inner_smul_right, Real.rpow_one]; push_cast; ring
          rw [hrew]; exact (h1i.integrableOn.ofReal (𝕜 := ℂ)).mul_const _
        refine IntegrableOn.congr_fun ((hdom_v1.sub hdom_v2).const_mul
            ((p * ibgmConstC α (γ : ℝ) p η / (Nat.factorial (γ - 1) : ℝ) : ℝ) : ℂ))
          (fun v _ ↦ ?_) measurableSet_Ioi
        dsimp only [Pi.sub_apply]
        simp only [tsPsi_apply, h1, ↓reduceIte]; ring
      · refine IntegrableOn.congr_fun (hdom_v1.const_mul
            ((p * ibgmConstC α (γ : ℝ) p η / (Nat.factorial (γ - 1) : ℝ) : ℝ) : ℂ))
          (fun v _ ↦ ?_) measurableSet_Ioi
        simp only [tsPsi_apply, h1, ↓reduceIte, sub_zero]
    rw [← integral_const_mul]
    have hsum_in : (∑ n ∈ Finset.Icc 1 (γ - 1),
        ((Real.exp (lam * t * ((n : ℝ) * p - α)) * outsKappa lam α p t n : ℝ) : ℂ) *
          ∫ v in Ioi (0 : ℝ), tsPsi α z (v • x) *
            ((v ^ ((n : ℝ) * p - 1 - α) * Real.exp (-(v ^ p * η ^ p)) : ℝ) : ℂ)) =
        ∑ n ∈ Finset.Icc 1 (γ - 1),
          ∫ v in Ioi (0 : ℝ),
            ((Real.exp (lam * t * ((n : ℝ) * p - α)) * outsKappa lam α p t n : ℝ) : ℂ) *
              (tsPsi α z (v • x) *
                ((v ^ ((n : ℝ) * p - 1 - α) * Real.exp (-(v ^ p * η ^ p)) : ℝ) : ℂ)) :=
      Finset.sum_congr rfl fun n _ ↦ (integral_const_mul _ _).symm
    rw [hsum_in, ← integral_finsetSum _ hvn, ← integral_add hv0 (integrable_finsetSum _ hvn),
      ← integral_const_mul]
    have hadd_all := integral_add (hv0.add (integrable_finsetSum _ hvn)) hvcp
    refine hadd_all.symm.trans (setIntegral_congr_fun measurableSet_Ioi fun v (hv : 0 < v) ↦ ?_)
    have hr := radial_outs_decomp (α := α) hlam hp ht hv
    dsimp only [γ, η]
    rw [hr]
    push_cast
    simp only [mul_add, Finset.mul_sum]
    have hsum_v : (∑ n ∈ Finset.Icc 1 (outsGamma α p - 1),
        tsPsi α z (v • x) *
          (Complex.exp (↑lam * ↑t * (↑n * ↑p - ↑α)) * ↑(outsKappa lam α p t n) *
            (↑(v ^ (↑n * p - 1 - α)) * Complex.exp (-(↑(v ^ p) * ↑(Real.exp (lam * t) ^ p)))))) =
        ∑ n ∈ Finset.Icc 1 (outsGamma α p - 1),
          Complex.exp (↑lam * ↑t * (↑n * ↑p - ↑α)) * ↑(outsKappa lam α p t n) *
            (tsPsi α z (v • x) *
              (↑(v ^ (↑n * p - 1 - α)) *
                Complex.exp (-(↑(v ^ p) * ↑(Real.exp (lam * t) ^ p))))) :=
      Finset.sum_congr rfl fun n _ ↦ by ring
    dsimp only [Pi.add_apply, Finset.sum_apply]
    rw [hsum_v]; ring
  have hrhs_reassoc : ∀ a1 a2 a3 a4 a5 a6 a7 : ℂ,
      a1 + a2 - a3 - a4 + a5 + a6 + a7 =
      a1 + a2 + (a5 + (a6 - a4) + (a7 - a3)) := fun _ _ _ _ _ _ _ ↦ by ring
  rw [hrhs_reassoc, ← hterm0.2, hsum_Rn, hcp_term, hts_sum, add_assoc]

/-- **Lemma 6.1**: for a $d$-dimensional OUTS process $Y$ with
parameter $\lambda > 0$ and BDLP $\mathrm{TS}^p_\alpha(\lambda R, \lambda b)$ ($p > 0$,
$\alpha \in (-\infty, 2)$, $R \ne 0$), $Y$ has temporally homogeneous Markov transition kernel
$P_t(y, \cdot)$ satisfying $P \circ Y_{s+t}^{-1} = (P \circ Y_s^{-1}) \mathbin{>>=} P_t$,
regular conditional distribution $\mathrm{condDistrib}(Y_{s+t} \mid Y_s) = P_t$
$(P \circ Y_s^{-1})$-a.e. for all $s, t \ge 0$, and characteristic function
$\int_{\mathbb{R}^d} e^{i\langle x, z\rangle}\,P_t(y, dx) = \exp(C_t(y, z))$ for all $t > 0$
and $y, z \in \mathbb{R}^d$. -/
theorem lemma_6_1 {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {P : Measure Ω}
    [IsProbabilityMeasure P] {lam α p : ℝ} {R : Measure (EuclideanSpace ℝ (Fin d))}
    {b : EuclideanSpace ℝ (Fin d)} {Y₀ : Ω → EuclideanSpace ℝ (Fin d)}
    {L Y : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    (hOU : IsOUTSProcess P lam α p (ENNReal.ofReal lam • R) (lam • b) Y₀ L Y)
    (hR0 : R ≠ 0) :
    (∀ {s t : ℝ}, 0 ≤ s → 0 ≤ t →
      P.map (Y (s + t)) =
        (P.map (Y s)).bind
          (levyOUTransitionKernel lam (tsMeasure α p (ENNReal.ofReal lam • R) (lam • b)) t) ∧
      condDistrib (Y (s + t)) (Y s) P =ᵐ[P.map (Y s)]
        levyOUTransitionKernel lam (tsMeasure α p (ENNReal.ofReal lam • R) (lam • b)) t) ∧
    (∀ {t : ℝ}, 0 < t → ∀ y z : EuclideanSpace ℝ (Fin d),
      charFun
          (levyOUTransitionKernel lam
            (tsMeasure α p (ENNReal.ofReal lam • R) (lam • b)) t y) z =
        Complex.exp (outsCharExp lam α p R b t y z)) := by
  have hR : IsRosinskiMeasure α R := isRosinskiMeasure_of_ofReal_smul' hOU.lam_pos hOU.rosinski
  refine ⟨fun {s t} hs ht ↦ ?_, fun {t} ht y z ↦
    lemma_6_1_charFun hOU.lam_pos hOU.alpha_lt_two hOU.p_pos hR hR0 b ht y z⟩
  have hbind := hOU.toIsOUProcess.map_add_eq_bind hs ht
  have hcond := hOU.toIsOUProcess.condDistrib_add_ae_eq hs ht
  rw [hOU.bdlp_law] at hbind hcond
  exact ⟨hbind, hcond⟩

/-! ### Section 2: Characteristic Function of `outsTransitionDecompMeasure` and Theorem 4.2 -/

private lemma isProbabilityMeasure_foldr_conv {d : ℕ}
    (ms : List (Measure (EuclideanSpace ℝ (Fin d))))
    (h : ∀ μ ∈ ms, IsProbabilityMeasure μ) :
    IsProbabilityMeasure (ms.foldr (· ∗ ·) (Measure.dirac 0)) := by
  induction ms with
  | nil => simp only [List.foldr_nil]; infer_instance
  | cons μ ms ih =>
    have := h μ List.mem_cons_self
    have := ih fun ν hν ↦ h ν (List.mem_cons_of_mem _ hν)
    simp only [List.foldr_cons]; infer_instance

private lemma charFun_foldr_conv {d : ℕ} (ms : List (Measure (EuclideanSpace ℝ (Fin d))))
    (h : ∀ μ ∈ ms, IsProbabilityMeasure μ) (z : EuclideanSpace ℝ (Fin d)) :
    charFun (ms.foldr (· ∗ ·) (Measure.dirac 0)) z = (ms.map (fun μ ↦ charFun μ z)).prod := by
  induction ms with
  | nil => simp [charFun_dirac]
  | cons μ ms ih =>
    have h1 := h μ List.mem_cons_self
    have h2 : ∀ ν ∈ ms, IsProbabilityMeasure ν := fun ν hν ↦ h ν (List.mem_cons_of_mem _ hν)
    have := isProbabilityMeasure_foldr_conv ms h2
    simp only [List.foldr_cons, List.map_cons, List.prod_cons, charFun_conv, ih h2]

/-- The OUTS jump law `outsJumpMeasure lam α p t R` is a probability measure. -/
theorem isProbabilityMeasure_outsJumpMeasure {d : ℕ} {lam α p t : ℝ} (hlam : 0 < lam)
    (_hα : α < 2) (hp : 0 < p) (ht : 0 < t) {R : Measure (EuclideanSpace ℝ (Fin d))}
    (hR : IsRosinskiMeasure α R) (hR0 : R ≠ 0) :
    IsProbabilityMeasure (outsJumpMeasure lam α p t R) := by
  have := hR.isFiniteMeasure
  have hγpos : (0 : ℝ) < (outsGamma α p : ℝ) := Nat.cast_pos.mpr (one_le_outsGamma α p)
  have hη1 : 1 < Real.exp (lam * t) := Real.one_lt_exp_iff.mpr (mul_pos hlam ht)
  have : IsProbabilityMeasure (normalizedMeasure R) := isProbabilityMeasure_normalizedMeasure R hR0
  have : IsProbabilityMeasure (ibgmMeasure α (outsGamma α p : ℝ) p (Real.exp (lam * t))) :=
    isProbabilityMeasure_ibgmMeasure hγpos hp hη1 (alpha_lt_mul_outsGamma hp)
  rw [outsJumpMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff
    (continuous_snd.smul continuous_fst).measurable.aemeasurable).mpr inferInstance

/-- The OUTS transition decomposition measure `outsTransitionDecompMeasure` is a probability
measure. -/
theorem isProbabilityMeasure_outsTransitionDecompMeasure {d : ℕ} {lam α p : ℝ} (hlam : 0 < lam)
    (hα : α < 2) (hp : 0 < p) {R : Measure (EuclideanSpace ℝ (Fin d))}
    (hR : IsRosinskiMeasure α R) (hR0 : R ≠ 0) (b : EuclideanSpace ℝ (Fin d))
    {t : ℝ} (ht : 0 < t) (y : EuclideanSpace ℝ (Fin d)) :
    IsProbabilityMeasure (outsTransitionDecompMeasure lam α p R b t y) := by
  have : IsProbabilityMeasure (outsJumpMeasure lam α p t R) :=
    isProbabilityMeasure_outsJumpMeasure hlam hα hp ht hR hR0
  have : IsProbabilityMeasure (((List.range (outsGamma α p - 1)).map fun i ↦
      (tsMeasure (α - ((i + 1 : ℕ) : ℝ) * p) p (outsRosinskiN lam α p t R (i + 1)) 0).map
        (fun x ↦ Real.exp (-lam * t) • x)).foldr (· ∗ ·) (Measure.dirac 0)) :=
    isProbabilityMeasure_foldr_conv _ fun μ hμ ↦ by
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hμ
      exact (Measure.isProbabilityMeasure_map_iff
        (continuous_const_smul _).measurable.aemeasurable).mpr inferInstance
  rw [outsTransitionDecompMeasure_def]; infer_instance

/-- Characteristic function of `outsTransitionDecompMeasure` equals
$\exp(C_t(y, z))$. -/
theorem charFun_outsTransitionDecompMeasure {d : ℕ} {lam α p : ℝ} (hlam : 0 < lam)
    (hα : α < 2) (hp : 0 < p) {R : Measure (EuclideanSpace ℝ (Fin d))}
    (hR : IsRosinskiMeasure α R) (hR0 : R ≠ 0) (b : EuclideanSpace ℝ (Fin d))
    {t : ℝ} (ht : 0 < t) (y z : EuclideanSpace ℝ (Fin d)) :
    charFun (outsTransitionDecompMeasure lam α p R b t y) z =
      Complex.exp (outsCharExp lam α p R b t y z) := by
  have := hR.isFiniteMeasure
  set γ := outsGamma α p
  set η := Real.exp (lam * t)
  have hγpos : (0 : ℝ) < (γ : ℝ) := Nat.cast_pos.mpr (one_le_outsGamma α p)
  have hη1 : 1 < η := Real.one_lt_exp_iff.mpr (mul_pos hlam ht)
  have hβ : α < p * (γ : ℝ) := alpha_lt_mul_outsGamma hp
  have : IsProbabilityMeasure (normalizedMeasure R) := isProbabilityMeasure_normalizedMeasure R hR0
  have : IsProbabilityMeasure (ibgmMeasure α (γ : ℝ) p η) :=
    isProbabilityMeasure_ibgmMeasure hγpos hp hη1 hβ
  have hmeas : Measurable (fun q : Euc d × ℝ ↦ q.2 • q.1) :=
    (continuous_snd.smul continuous_fst).measurable
  have : IsProbabilityMeasure (outsJumpMeasure lam α p t R) :=
    (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr inferInstance
  have hR₀_ros : IsRosinskiMeasure α (outsRosinski0 lam α t R) := hR.ofReal_smul _
  have hRₙ_ros : ∀ n ∈ Finset.Icc 1 (γ - 1),
      IsRosinskiMeasure (α - (n : ℝ) * p) (outsRosinskiN lam α p t R n) := fun n hn ↦ by
    have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
    have hnp : 0 ≤ (n : ℝ) * p := by positivity
    exact (hR.mono (by linarith)).ofReal_smul _
  have hRₙ_lt : ∀ n ∈ Finset.Icc 1 (γ - 1), α - (n : ℝ) * p < 2 := fun n hn ↦ by
    have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
    have hnp : 0 ≤ (n : ℝ) * p := by positivity
    linarith
  have hlist_prob : ∀ μ ∈ ((List.range (γ - 1)).map fun i ↦
      (tsMeasure (α - ((i + 1 : ℕ) : ℝ) * p) p (outsRosinskiN lam α p t R (i + 1)) 0).map
        (fun x ↦ Real.exp (-lam * t) • x)), IsProbabilityMeasure μ := by
    intro μ hμ; obtain ⟨i, _, rfl⟩ := List.mem_map.mp hμ
    exact (Measure.isProbabilityMeasure_map_iff
      (continuous_const_smul _).measurable.aemeasurable).mpr inferInstance
  have := isProbabilityMeasure_foldr_conv _ hlist_prob
  rw [outsTransitionDecompMeasure_def, charFun_conv, charFun_conv, charFun_conv, charFun_dirac,
    charFun_map_smul_tsMeasure hα hp hR₀_ros, charFun_foldr_conv _ hlist_prob,
    TauCeti.Probability.charFun_compoundPoissonMeasure, List.map_map]
  have hlist_cf : (((List.range (γ - 1)).map ((fun μ ↦ charFun μ z) ∘ fun i ↦
      (tsMeasure (α - ((i + 1 : ℕ) : ℝ) * p) p (outsRosinskiN lam α p t R (i + 1)) 0).map
        (fun x ↦ Real.exp (-lam * t) • x)))).prod =
      Complex.exp (∑ n ∈ Finset.Icc 1 (γ - 1),
        tsCharExp (α - (n : ℝ) * p) p (outsRosinskiN lam α p t R n) 0
          (Real.exp (-lam * t) • z)) := by
    have hrange_icc : ((List.range (γ - 1)).map fun i ↦
        tsCharExp (α - ((i + 1 : ℕ) : ℝ) * p) p (outsRosinskiN lam α p t R (i + 1)) 0
          (Real.exp (-lam * t) • z)).sum =
        ∑ n ∈ Finset.Icc 1 (γ - 1),
          tsCharExp (α - (n : ℝ) * p) p (outsRosinskiN lam α p t R n) 0
            (Real.exp (-lam * t) • z) := by
      rw [← List.sum_toFinset _ List.nodup_range]
      refine Finset.sum_bij (fun i _ ↦ i + 1)
        (fun i hi ↦ Finset.mem_Icc.mpr ⟨by omega, by
          have := List.mem_range.mp (List.mem_toFinset.mp hi); omega⟩)
        (fun _ _ _ _ h ↦ by omega)
        (fun n hn ↦ ⟨n - 1, List.mem_toFinset.mpr (List.mem_range.mpr (by
          have := Finset.mem_Icc.mp hn; omega)), by have := Finset.mem_Icc.mp hn; omega⟩)
        (fun _ _ ↦ rfl)
    rw [← hrange_icc, Complex.exp_list_sum, List.map_map]; congr 1
    refine List.map_congr_left fun i hi ↦ ?_
    have hn_icc : i + 1 ∈ Finset.Icc 1 (γ - 1) :=
      Finset.mem_Icc.mpr ⟨by omega, by have := List.mem_range.mp hi; omega⟩
    simp only [Function.comp_apply, charFun_map_smul,
      charFun_tsMeasure (hRₙ_lt (i + 1) hn_icc) hp (hRₙ_ros (i + 1) hn_icc) 0]
  rw [hlist_cf, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  simp only [tsCharExp_apply, inner_zero_left, Complex.ofReal_zero, zero_mul, zero_add]
  have hshift_inner : (⟪Real.exp (-lam * t) • y + (1 - Real.exp (-lam * t)) • b -
      outsDriftShift0 lam α p t R -
      ∑ n ∈ Finset.Icc 1 (γ - 1), outsDriftShiftN lam α p t R n, z⟫_ℝ : ℂ) * Complex.I =
      (⟪Real.exp (-lam * t) • y, z⟫_ℝ : ℂ) * Complex.I +
        (⟪(1 - Real.exp (-lam * t)) • b, z⟫_ℝ : ℂ) * Complex.I -
        (⟪outsDriftShift0 lam α p t R, z⟫_ℝ : ℂ) * Complex.I -
        ∑ n ∈ Finset.Icc 1 (γ - 1), (⟪outsDriftShiftN lam α p t R n, z⟫_ℝ : ℂ) * Complex.I := by
    simp only [inner_sub_left, inner_add_left, sum_inner]; push_cast
    rw [sub_mul, sub_mul, add_mul, Finset.sum_mul]
  have hrate_nn : 0 ≤ outsPoissonRate lam α p t R := (outsPoissonRate_pos hlam hp ht hR0).le
  have hm_ibgm : Measurable (ibgmPDF α (γ : ℝ) p η) := measurable_ibgmPDF _ _ _ _
  have hi_pdf : IntegrableOn (ibgmPDF α (γ : ℝ) p η) (Ioi (0 : ℝ)) :=
    (integrable_of_integral_eq_one (integral_ibgmPDF_eq_one hγpos hp hη1 hβ)).integrableOn
  have hi_pdf_c : IntegrableOn (fun v : ℝ ↦ ((ibgmPDF α (γ : ℝ) p η v : ℝ) : ℂ))
      (Ioi (0 : ℝ)) := hi_pdf.ofReal
  have h1_pdf_c : (∫ v in Ioi (0 : ℝ), ((ibgmPDF α (γ : ℝ) p η v : ℝ) : ℂ)) = 1 := by
    rw [integral_complex_ofReal,
      setIntegral_eq_integral_of_forall_compl_eq_zero fun v hv ↦ by
        rw [ibgmPDF_apply, ite_eq_right_iff.mpr fun hh ↦ (hv hh.2.2.2.2).elim],
      integral_ibgmPDF_eq_one hγpos hp hη1 hβ, Complex.ofReal_one]
  have hm_exp : Measurable (Function.uncurry fun (x : Euc d) (v : ℝ) ↦
      Complex.exp ((⟪z, v • x⟫_ℝ : ℂ) * Complex.I)) :=
    (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
      (continuous_const.inner (continuous_snd.smul continuous_fst))).mul
        continuous_const)).measurable
  have hcp_int : ((Real.toNNReal (outsPoissonRate lam α p t R) : ℝ) : ℂ) *
      (charFun (outsJumpMeasure lam α p t R) z - 1) =
      ((outsPoissonRate lam α p t R : ℝ) : ℂ) *
        ∫ x, (∫ v in Ioi (0 : ℝ),
          tsPsi 0 z (v • x) * ((ibgmPDF α (γ : ℝ) p η v : ℝ) : ℂ)) ∂(normalizedMeasure R) := by
    rw [Real.coe_toNNReal _ hrate_nn]; congr 1
    rw [charFun_apply, outsJumpMeasure_def,
      integral_map hmeas.aemeasurable
        (by fun_prop : Measurable fun y' : Euc d ↦
          Complex.exp ((⟪y', z⟫_ℝ : ℂ) * Complex.I)).aestronglyMeasurable,
      integral_prod _ (Integrable.of_bound (by fun_prop) 1
        (Eventually.of_forall fun _ ↦ (Complex.norm_exp_ofReal_mul_I _).le))]
    have hinner_w : ∀ x : Euc d,
        (∫ w, Complex.exp ((⟪w • x, z⟫_ℝ : ℂ) * Complex.I) ∂ibgmMeasure α (γ : ℝ) p η) - 1 =
        ∫ v in Ioi (0 : ℝ), tsPsi 0 z (v • x) *
          ((ibgmPDF α (γ : ℝ) p η v : ℝ) : ℂ) := fun x ↦ by
      have hint1 : Integrable (fun v : ℝ ↦
          Complex.exp ((⟪z, v • x⟫_ℝ : ℂ) * Complex.I) * ((ibgmPDF α (γ : ℝ) p η v : ℝ) : ℂ))
          (volume.restrict (Ioi 0)) := by
        have hm1 : Measurable fun v : ℝ ↦
            Complex.exp ((⟪z, v • x⟫_ℝ : ℂ) * Complex.I) *
              ((ibgmPDF α (γ : ℝ) p η v : ℝ) : ℂ) :=
          (hm_exp.comp (measurable_const.prodMk measurable_id)).mul
            (Complex.continuous_ofReal.measurable.comp hm_ibgm)
        have hdom_c : Integrable (fun v : ℝ ↦ ((ibgmPDF α (γ : ℝ) p η v : ℝ) : ℂ))
            (volume.restrict (Ioi 0)) := hi_pdf_c
        exact hdom_c.mono hm1.aestronglyMeasurable
          (Eventually.of_forall fun v ↦ by
            rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul])
      have hsub1 : (∫ v : ℝ, (ibgmPDF α (γ : ℝ) p η v : ℝ) •
            Complex.exp ((⟪v • x, z⟫_ℝ : ℂ) * Complex.I)) =
          ∫ v in Ioi (0 : ℝ), Complex.exp ((⟪z, v • x⟫_ℝ : ℂ) * Complex.I) *
            ((ibgmPDF α (γ : ℝ) p η v : ℝ) : ℂ) := by
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi (0 : ℝ)) fun v hv ↦ by
          rw [ibgmPDF_apply, ite_eq_right_iff.mpr fun hh ↦ (hv hh.2.2.2.2).elim, zero_smul]]
        refine setIntegral_congr_fun measurableSet_Ioi fun v _ ↦ ?_
        rw [Complex.real_smul, real_inner_comm, mul_comm]
      rw [ibgmMeasure_def, TauCeti.Probability.integral_withDensity_ofReal
        hm_ibgm.aemeasurable (ae_of_all _ (ibgmPDF_nonneg _ _ _ _))]
      rw [hsub1, ← h1_pdf_c, ← integral_sub hint1 hi_pdf_c]
      refine setIntegral_congr_fun measurableSet_Ioi fun v _ ↦ ?_
      simp only [tsPsi_apply, show ¬ (1 : ℝ) ≤ 0 by norm_num, ↓reduceIte, sub_zero]; ring
    have hint_f : Integrable (fun x : Euc d ↦
        ∫ w, Complex.exp ((⟪w • x, z⟫_ℝ : ℂ) * Complex.I) ∂ibgmMeasure α (γ : ℝ) p η)
        (normalizedMeasure R) := by
      have hm_int : StronglyMeasurable (fun x : Euc d ↦
          ∫ w : ℝ, Complex.exp ((⟪w • x, z⟫_ℝ : ℂ) * Complex.I) ∂ibgmMeasure α (γ : ℝ) p η) := by
        have hm_prod : Measurable (Function.uncurry fun (x : Euc d) (w : ℝ) ↦
            Complex.exp ((⟪w • x, z⟫_ℝ : ℂ) * Complex.I)) :=
          (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
            ((continuous_snd.smul continuous_fst).inner continuous_const)).mul
              continuous_const)).measurable
        exact hm_prod.stronglyMeasurable.integral_prod_right
      refine Integrable.of_bound hm_int.aestronglyMeasurable 1 (Eventually.of_forall fun _ ↦
        (norm_integral_le_of_norm_le_const (Eventually.of_forall fun _ ↦
          (Complex.norm_exp_ofReal_mul_I _).le)).trans (by simp))
    rw [← show ∫ x, (1 : ℂ) ∂normalizedMeasure R = 1 by simp,
      ← integral_sub hint_f (integrable_const 1)]
    exact integral_congr_ae (Eventually.of_forall hinner_w)
  rw [hshift_inner, hcp_int, outsCharExp_apply]
  dsimp only
  have hsum_eq : (∑ n ∈ Finset.Icc 1 (γ - 1),
      ∫ x, (∫ w in Ioi (0 : ℝ), tsPsi (α - (n : ℝ) * p) (Real.exp (-lam * t) • z) (w • x) *
        ((w ^ (-1 - (α - (n : ℝ) * p)) * Real.exp (-(w ^ p)) : ℝ) : ℂ))
          ∂(outsRosinskiN lam α p t R n)) =
      ∑ n ∈ Finset.Icc 1 (γ - 1),
        ∫ x, (∫ v in Ioi (0 : ℝ), tsPsi (α - (n : ℝ) * p) (Real.exp (-lam * t) • z) (v • x) *
          ((v ^ ((n : ℝ) * p - 1 - α) * Real.exp (-(v ^ p)) : ℝ) : ℂ))
            ∂(outsRosinskiN lam α p t R n) := by
    refine Finset.sum_congr rfl fun n _ ↦ integral_congr_ae (Eventually.of_forall fun x ↦
      setIntegral_congr_fun measurableSet_Ioi fun v _ ↦ by
        rw [show -1 - (α - (n : ℝ) * p) = (n : ℝ) * p - 1 - α by ring])
  rw [hsum_eq]; ring

/-- Pointwise transition-kernel equality for Theorem 4.2: the OUTS Markov transition kernel
`levyOUTransitionKernel lam (tsMeasure α p (lam • R) (lam • b)) t y` coincides with
`outsTransitionDecompMeasure lam α p R b t y` for all `t > 0` and `y ∈ ℝ^d`. -/
theorem levyOUTransitionKernel_outs_eq {d : ℕ} {lam α p : ℝ} (hlam : 0 < lam)
    (hα : α < 2) (hp : 0 < p) {R : Measure (EuclideanSpace ℝ (Fin d))}
    (hR : IsRosinskiMeasure α R) (hR0 : R ≠ 0) (b : EuclideanSpace ℝ (Fin d))
    {t : ℝ} (ht : 0 < t) (y : EuclideanSpace ℝ (Fin d)) :
    levyOUTransitionKernel lam (tsMeasure α p (ENNReal.ofReal lam • R) (lam • b)) t y =
      outsTransitionDecompMeasure lam α p R b t y := by
  have : IsProbabilityMeasure (outsTransitionDecompMeasure lam α p R b t y) :=
    isProbabilityMeasure_outsTransitionDecompMeasure hlam hα hp hR hR0 b ht y
  refine Measure.ext_of_charFun <| funext fun z ↦ ?_
  rw [lemma_6_1_charFun hlam hα hp hR hR0 b ht y z,
    charFun_outsTransitionDecompMeasure hlam hα hp hR hR0 b ht y z]

/-- **Theorem 4.2**: for a $d$-dimensional OUTS process $Y$ with
parameter $\lambda > 0$ and BDLP law $\mathrm{TS}^p_\alpha(\lambda R, \lambda b)$ with $p > 0$,
$\alpha \in (-\infty, 2)$, and $R \ne 0$, for all $s \ge 0$ and $t > 0$, the Markov transition
kernel `levyOUTransitionKernel lam (P.map (L 1)) t y` equals
`outsTransitionDecompMeasure lam α p R b t y` for every $y \in \mathbb{R}^d$, the regular
conditional distribution `condDistrib (Y (s + t)) (Y s) P y` equals
`outsTransitionDecompMeasure lam α p R b t y` for $(P \circ Y_s^{-1})$-a.e. $y$, and
$P \circ Y_{s+t}^{-1} = (P \circ Y_s^{-1}) \mathbin{>>=} \mathrm{outsTransitionDecompMeasure}$. -/
theorem theorem_4_2 {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {P : Measure Ω}
    [IsProbabilityMeasure P] {lam α p : ℝ} {R : Measure (EuclideanSpace ℝ (Fin d))}
    {b : EuclideanSpace ℝ (Fin d)} {Y₀ : Ω → EuclideanSpace ℝ (Fin d)}
    {L Y : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    (hOU : IsOUTSProcess P lam α p (ENNReal.ofReal lam • R) (lam • b) Y₀ L Y)
    (hR0 : R ≠ 0) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 < t) :
    (∀ y : EuclideanSpace ℝ (Fin d),
      levyOUTransitionKernel lam (P.map (L 1)) t y =
        outsTransitionDecompMeasure lam α p R b t y) ∧
    (∀ᵐ y ∂(P.map (Y s)),
      condDistrib (Y (s + t)) (Y s) P y =
        outsTransitionDecompMeasure lam α p R b t y) ∧
    P.map (Y (s + t)) =
      (P.map (Y s)).bind (outsTransitionDecompMeasure lam α p R b t) := by
  have hR : IsRosinskiMeasure α R := isRosinskiMeasure_of_ofReal_smul' hOU.lam_pos hOU.rosinski
  have hker : ∀ y : EuclideanSpace ℝ (Fin d),
      levyOUTransitionKernel lam (P.map (L 1)) t y =
        outsTransitionDecompMeasure lam α p R b t y := fun y ↦ by
    rw [hOU.bdlp_law]
    exact levyOUTransitionKernel_outs_eq hOU.lam_pos hOU.alpha_lt_two hOU.p_pos hR hR0 b ht y
  have hcond : ∀ᵐ y ∂(P.map (Y s)),
      condDistrib (Y (s + t)) (Y s) P y =
        outsTransitionDecompMeasure lam α p R b t y := by
    filter_upwards [hOU.toIsOUProcess.condDistrib_add_ae_eq hs ht.le] with y hy
    exact hy.trans (hker y)
  have hbind : P.map (Y (s + t)) =
      (P.map (Y s)).bind (outsTransitionDecompMeasure lam α p R b t) := by
    rw [hOU.toIsOUProcess.map_add_eq_bind hs ht.le]
    congr 1
    exact funext hker
  exact ⟨hker, hcond, hbind⟩

end Papers.arxiv_2203_00635
