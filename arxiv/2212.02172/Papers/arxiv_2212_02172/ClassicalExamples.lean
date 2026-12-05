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

public import Papers.arxiv_2212_02172.AffineIndex

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Classical Examples: The Volterra and Hardy Operators

Formalizes the Volterra operator $V f(x) = \int_0^x f(t)\,dt$ and the Hardy (continuous Cesàro)
operator $H f(x) = \frac{1}{x} \int_0^x f(t)\,dt$ on $L^2(0, 1)$, proving $L^2(0, 1)$ boundedness
($\|V\| \le 1$, $\|H\| \le 2$), monomial actions, symbol pairs, compactness of $V$ via Corollary
2.5, and Carleson boundedness yet non-vanishing and non-compactness of $H$ in Chalendar and
Partington, *Boundedness and compactness of weighted composition operators and monomial operators*
(`arXiv:2212.02172v1`), Sections 1 and 3 (`main.tex` lines 127–135, 389–404) under standard Lean
axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_02172

open Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real InnerProductSpace

/-! ### 0. Shared Measure-Theoretic Helpers on $(0, 1)$ -/

private lemma integral_norm_sq_Lp_eq {α : Type*} {m : MeasurableSpace α} {μ : Measure α}
    (f : Lp ℂ 2 μ) : ∫ a : α, ‖f a‖ ^ 2 ∂μ = ‖f‖ ^ 2 := by
  have h := L2.inner_def (𝕜 := ℂ) f f
  rw [inner_self_eq_norm_sq_to_K, show (fun a : α ↦ ⟪f a, f a⟫_ℂ) =
      fun a : α ↦ ((‖f a‖ ^ 2 : ℝ) : ℂ) by ext a; simp [inner_self_eq_norm_sq_to_K],
    integral_complex_ofReal] at h
  simpa [← Complex.ofReal_pow] using congrArg Complex.re h.symm

private lemma integrableOn_of_memLp_unitInterval {f : ℝ → ℂ} (hf : MemLp f 2 unitIntervalMeasure) :
    IntegrableOn f (Icc (0 : ℝ) 1) volume :=
  memLp_one_iff_integrable.mp (hf.mono_exponent (by norm_num))

private lemma integrableOn_norm_sq_of_memLp_unitInterval {f : ℝ → ℂ}
    (hf : MemLp f 2 unitIntervalMeasure) :
    IntegrableOn (fun t : ℝ ↦ ‖f t‖ ^ 2) (Icc (0 : ℝ) 1) volume :=
  (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf

private lemma ae_mem_Ioc_unitIntervalMeasure :
    ∀ᵐ x : ℝ ∂unitIntervalMeasure, x ∈ Ioc (0 : ℝ) 1 := by
  have h0 : ({0} : Set ℝ)ᶜ ∈ ae unitIntervalMeasure := by
    rw [compl_mem_ae_iff, Measure.restrict_apply (measurableSet_singleton 0)]
    exact measure_mono_null Set.inter_subset_left Real.volume_singleton
  filter_upwards [ae_restrict_mem measurableSet_Icc, h0] with x hx hx0
  exact ⟨lt_of_le_of_ne hx.1 (Ne.symm hx0), hx.2⟩

private lemma monomialLp_congr {p q : ℂ} (hp : -1 / 2 < p.re) (hq : -1 / 2 < q.re)
    (hpq : p = q) : monomialLp p hp = monomialLp q hq := by
  rw [Lp.ext_iff]
  filter_upwards [coeFn_monomialLp_ae_cpow p hp, coeFn_monomialLp_ae_cpow q hq] with x hpx hqx
  rw [hpx, hqx, hpq]

private lemma integral_Ioc_nat_cpow {n : ℕ} {x : ℝ} (hx : 0 ≤ x) :
    ∫ t in Ioc (0 : ℝ) x, (t : ℂ) ^ n = ((n : ℂ) + 1)⁻¹ * (x : ℂ) ^ (n + 1) := by
  rw [← intervalIntegral.integral_of_le hx]
  have heq : (fun t : ℝ ↦ (t : ℂ) ^ n) = fun t : ℝ ↦ ((t ^ n : ℝ) : ℂ) := by ext t; simp
  rw [heq, intervalIntegral.integral_ofReal, integral_pow, zero_pow (Nat.succ_ne_zero n),
    sub_zero, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_add, Complex.ofReal_natCast,
    Complex.ofReal_one, div_eq_inv_mul]

private lemma integral_Ioc_coe_add (f g : Lp ℂ 2 unitIntervalMeasure) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) :
    ∫ t in Ioc (0 : ℝ) x, (⇑(f + g) : ℝ → ℂ) t =
      (∫ t in Ioc (0 : ℝ) x, (f : ℝ → ℂ) t) + ∫ t in Ioc (0 : ℝ) x, (g : ℝ → ℂ) t := by
  have hsub : Ioc (0 : ℝ) x ⊆ Icc (0 : ℝ) 1 := fun _ ht ↦ ⟨ht.1.le, ht.2.trans hx.2⟩
  have hadd : (⇑(f + g) : ℝ → ℂ) =ᵐ[volume.restrict (Ioc 0 x)]
      fun t : ℝ ↦ (f : ℝ → ℂ) t + (g : ℝ → ℂ) t :=
    (Lp.coeFn_add f g).filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl))
  rw [integral_congr_ae hadd,
    integral_add (IntegrableOn.mono_set (integrableOn_of_memLp_unitInterval (Lp.memLp f)) hsub)
      (IntegrableOn.mono_set (integrableOn_of_memLp_unitInterval (Lp.memLp g)) hsub)]

private lemma integral_Ioc_coe_smul (c : ℂ) (f : Lp ℂ 2 unitIntervalMeasure) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) :
    ∫ t in Ioc (0 : ℝ) x, (⇑(c • f) : ℝ → ℂ) t = c * ∫ t in Ioc (0 : ℝ) x, (f : ℝ → ℂ) t := by
  have hsub : Ioc (0 : ℝ) x ⊆ Icc (0 : ℝ) 1 := fun _ ht ↦ ⟨ht.1.le, ht.2.trans hx.2⟩
  have hsmul : (⇑(c • f) : ℝ → ℂ) =ᵐ[volume.restrict (Ioc 0 x)]
      fun t : ℝ ↦ c * (f : ℝ → ℂ) t :=
    (Lp.coeFn_smul c f).filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl))
  rw [integral_congr_ae hsmul, integral_const_mul]

private lemma sq_integral_mul_le_integral_mul_sq {w φ : ℝ → ℝ} {s : Set ℝ}
    (hw0 : ∀ t : ℝ, 0 ≤ w t) (hw : IntegrableOn w s volume)
    (hwφ : IntegrableOn (fun t : ℝ ↦ w t * φ t) s volume)
    (hwφ2 : IntegrableOn (fun t : ℝ ↦ w t * φ t ^ 2) s volume) :
    (∫ t in s, w t * φ t) ^ 2 ≤ (∫ t in s, w t) * ∫ t in s, w t * φ t ^ 2 := by
  let W : ℝ := ∫ t in s, w t
  let A : ℝ := ∫ t in s, w t * φ t
  let B : ℝ := ∫ t in s, w t * φ t ^ 2
  have hW0 : 0 ≤ W := integral_nonneg hw0
  rcases eq_or_lt_of_le hW0 with hW_eq | hW_pos
  · have h_ae : w =ᵐ[volume.restrict s] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall hw0) hw).mp hW_eq.symm
    have hA_ae : (fun t : ℝ ↦ w t * φ t) =ᵐ[volume.restrict s] fun _ : ℝ ↦ (0 : ℝ) :=
      h_ae.mono fun t ht ↦ by simp [ht]
    have hA0 : A = 0 := by dsimp [A]; rw [integral_congr_ae hA_ae]; simp
    simp [W, A, ← hW_eq, hA0]
  · have hquad : 0 ≤ ∫ t in s, w t * (W * φ t - A) ^ 2 :=
      integral_nonneg fun t ↦ mul_nonneg (hw0 t) (sq_nonneg _)
    have hexp : (fun t : ℝ ↦ w t * (W * φ t - A) ^ 2) =
        fun t : ℝ ↦ (W ^ 2 * (w t * φ t ^ 2) - 2 * W * A * (w t * φ t)) + A ^ 2 * w t := by
      ext t; ring
    have h1 := hwφ2.const_mul (W ^ 2)
    have h2 := hwφ.const_mul (2 * W * A)
    have h3 := hw.const_mul (A ^ 2)
    have h12 : Integrable (fun t : ℝ ↦ W ^ 2 * (w t * φ t ^ 2) - 2 * W * A * (w t * φ t))
        (volume.restrict s) := h1.sub h2
    rw [hexp, integral_add h12 h3, integral_sub h1 h2, integral_const_mul,
      integral_const_mul, integral_const_mul] at hquad
    have hfac : 0 ≤ W * (W * B - A ^ 2) := by dsimp only [W, A, B] at *; linarith
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hfac hW_pos)

private lemma lintegral_unitInterval_norm_sq_eq_lintegral_Ioi_expChangeFun (h : ℝ → ℂ) :
    ∫⁻ x : ℝ, ENNReal.ofReal (‖h x‖ ^ 2) ∂unitIntervalMeasure =
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (‖expChangeFun h t‖ ^ 2) := by
  have him : (fun t : ℝ ↦ Real.exp (-t)) '' Ioi (0 : ℝ) = Ioo (0 : ℝ) 1 := by
    ext x; simp only [mem_image, mem_Ioi, mem_Ioo]
    exact ⟨fun ⟨t, ht, htx⟩ ↦ htx ▸ ⟨Real.exp_pos (-t), Real.exp_lt_one_iff.mpr (by linarith)⟩,
      fun ⟨hx0, hx1⟩ ↦ ⟨-Real.log x, neg_pos.mpr (Real.log_neg hx0 hx1),
        by rw [neg_neg, Real.exp_log hx0]⟩⟩
  have hderiv : ∀ t ∈ Ioi (0 : ℝ),
      HasDerivWithinAt (fun u : ℝ ↦ Real.exp (-u)) (-Real.exp (-t)) (Ioi 0) t := fun t _ ↦
    (((hasDerivAt_neg t).exp).congr_deriv (by ring)).hasDerivWithinAt
  have hcongr : unitIntervalMeasure = volume.restrict (Ioo (0 : ℝ) 1) :=
    Measure.restrict_congr_set Ioo_ae_eq_Icc.symm
  rw [hcongr, ← him, MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi
    hderiv (Real.exp_injective.comp neg_injective).injOn]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  rw [abs_neg, abs_of_pos (Real.exp_pos (-t)), expChangeFun_apply, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← Real.exp_nat_mul]
  congr 3; push_cast; ring

/-! ### 1. The Volterra Operator $V$ (`main.tex:127-131, 389-395`) -/

/-- The Volterra integral action $(Vf)(x) = \int_0^x f(t)\,dt$. -/
def volterraFun (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∫ t in Ioc 0 x, f t

/-- Definitional formula for `volterraFun`. -/
theorem volterraFun_def (f : ℝ → ℂ) :
    volterraFun f = fun x : ℝ ↦ ∫ t in Ioc 0 x, f t := by rfl

/-- Evaluation formula for `volterraFun`. -/
@[simp]
theorem volterraFun_apply (f : ℝ → ℂ) (x : ℝ) :
    volterraFun f x = ∫ t in Ioc 0 x, f t := by rfl

/-- For $f \in L^2(0, 1)$, $Vf$ is continuous on $[0, 1]$. -/
theorem continuousOn_volterraFun {f : ℝ → ℂ} (hf : MemLp f 2 unitIntervalMeasure) :
    ContinuousOn (volterraFun f) (Icc (0 : ℝ) 1) := by
  have hcont := intervalIntegral.continuousOn_primitive_Icc
    (integrableOn_of_memLp_unitInterval hf)
  refine hcont.congr fun x _ ↦ ?_
  rw [volterraFun_apply]
  dsimp only
  exact integral_Icc_eq_integral_Ioc.symm

/-- For $f \in L^2(0, 1)$, `volterraFun f` is strongly a.e.-measurable on $[0, 1]$. -/
theorem aestronglyMeasurable_volterraFun {f : ℝ → ℂ} (hf : MemLp f 2 unitIntervalMeasure) :
    AEStronglyMeasurable (volterraFun f) unitIntervalMeasure :=
  (continuousOn_volterraFun hf).aestronglyMeasurable measurableSet_Icc

/-- Pointwise Cauchy–Schwarz bound $\|Vf(x)\|^2 \le x \int_0^x \|f(t)\|^2\,dt$ for
$x \in [0, 1]$. -/
theorem norm_volterraFun_sq_le {f : ℝ → ℂ} (hf : MemLp f 2 unitIntervalMeasure)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ‖volterraFun f x‖ ^ 2 ≤ x * ∫ t in Ioc (0 : ℝ) x, ‖f t‖ ^ 2 := by
  have hsub : Ioc (0 : ℝ) x ⊆ Icc (0 : ℝ) 1 := fun _ ht ↦ ⟨ht.1.le, ht.2.trans hx.2⟩
  have hf1 : IntegrableOn (fun t : ℝ ↦ (1 : ℝ) * ‖f t‖) (Ioc (0 : ℝ) x) volume := by
    simpa only [one_mul] using
      IntegrableOn.mono_set (integrableOn_of_memLp_unitInterval hf).norm hsub
  have hf2 : IntegrableOn (fun t : ℝ ↦ (1 : ℝ) * ‖f t‖ ^ 2) (Ioc (0 : ℝ) x) volume := by
    simpa only [one_mul] using
      IntegrableOn.mono_set (integrableOn_norm_sq_of_memLp_unitInterval hf) hsub
  have hw : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ioc (0 : ℝ) x) volume :=
    integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  have hCS := sq_integral_mul_le_integral_mul_sq (fun _ ↦ zero_le_one) hw hf1 hf2
  simp only [one_mul, setIntegral_const, Real.volume_real_Ioc_of_le hx.1, sub_zero, smul_eq_mul,
    mul_one] at hCS
  have hnorm : ‖volterraFun f x‖ ≤ ∫ t in Ioc (0 : ℝ) x, ‖f t‖ := norm_integral_le_integral_norm _
  exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans hCS

private lemma norm_volterraFun_sq_le_unitInterval {f : ℝ → ℂ} (hf : MemLp f 2 unitIntervalMeasure)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ‖volterraFun f x‖ ^ 2 ≤ ∫ t : ℝ, ‖f t‖ ^ 2 ∂unitIntervalMeasure := by
  have hsub : Ioc (0 : ℝ) x ⊆ Icc (0 : ℝ) 1 := fun _ ht ↦ ⟨ht.1.le, ht.2.trans hx.2⟩
  have h2 : ∫ t in Ioc (0 : ℝ) x, ‖f t‖ ^ 2 ≤ ∫ t : ℝ, ‖f t‖ ^ 2 ∂unitIntervalMeasure :=
    setIntegral_mono_set (integrableOn_norm_sq_of_memLp_unitInterval hf)
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _) hsub.eventuallySubset
  have h3 : 0 ≤ ∫ t in Ioc (0 : ℝ) x, ‖f t‖ ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
  nlinarith [norm_volterraFun_sq_le hf hx, hx.2]

/-- $Vf \in L^2(0, 1)$ for every $f \in L^2(0, 1)$. -/
theorem memLp_volterraFun {f : ℝ → ℂ} (hf : MemLp f 2 unitIntervalMeasure) :
    MemLp (volterraFun f) 2 unitIntervalMeasure := by
  have hmeas := aestronglyMeasurable_volterraFun hf
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  refine (integrable_const (∫ t : ℝ, ‖f t‖ ^ 2 ∂unitIntervalMeasure)).mono'
    (hmeas.norm.pow 2) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact norm_volterraFun_sq_le_unitInterval hf hx

/-- $L^2(0, 1)$ norm bound $\|Vf\|_{L^2(0, 1)} \le \|f\|_{L^2(0, 1)}$. -/
theorem norm_toLp_volterraFun_le (f : Lp ℂ 2 unitIntervalMeasure) :
    ‖(memLp_volterraFun (Lp.memLp f)).toLp (volterraFun f)‖ ≤ ‖f‖ := by
  have hsq : ‖(memLp_volterraFun (Lp.memLp f)).toLp (volterraFun f)‖ ^ 2 ≤ ‖f‖ ^ 2 := by
    have hae : (fun x : ℝ ↦ ‖((memLp_volterraFun (Lp.memLp f)).toLp (volterraFun f)) x‖ ^ 2) =ᵐ[
        unitIntervalMeasure] fun x : ℝ ↦ ‖volterraFun f x‖ ^ 2 :=
      (memLp_volterraFun (Lp.memLp f)).coeFn_toLp.mono
        fun _ h ↦ congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) h
    have hint_V := (memLp_two_iff_integrable_sq_norm
      (aestronglyMeasurable_volterraFun (Lp.memLp f))).mp (memLp_volterraFun (Lp.memLp f))
    have hmono : ∀ᵐ x : ℝ ∂unitIntervalMeasure, ‖volterraFun f x‖ ^ 2 ≤ ‖f‖ ^ 2 := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      exact (norm_volterraFun_sq_le_unitInterval (Lp.memLp f) hx).trans_eq
        (integral_norm_sq_Lp_eq f)
    rw [← integral_norm_sq_Lp_eq, integral_congr_ae hae]
    calc ∫ x : ℝ, ‖volterraFun f x‖ ^ 2 ∂unitIntervalMeasure
        ≤ ∫ _ : ℝ, ‖f‖ ^ 2 ∂unitIntervalMeasure :=
          integral_mono_ae hint_V (integrable_const _) hmono
      _ = ‖f‖ ^ 2 := by
          rw [setIntegral_const, Real.volume_real_Icc_of_le zero_le_one, sub_zero, smul_eq_mul,
            one_mul]
  exact (Real.le_sqrt_of_sq_le hsq).trans_eq (Real.sqrt_sq (norm_nonneg f))

/-- The Volterra operator $V : L^2(0, 1) \to L^2(0, 1)$, $(Vf)(x) = \int_0^x f(t)\,dt$. -/
def volterraOp : Lp ℂ 2 unitIntervalMeasure →L[ℂ] Lp ℂ 2 unitIntervalMeasure :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (memLp_volterraFun (Lp.memLp f)).toLp (volterraFun f)
      map_add' := fun f g ↦ by
        rw [Lp.ext_iff]
        filter_upwards [(memLp_volterraFun (Lp.memLp (f + g))).coeFn_toLp,
          Lp.coeFn_add ((memLp_volterraFun (Lp.memLp f)).toLp (volterraFun f))
            ((memLp_volterraFun (Lp.memLp g)).toLp (volterraFun g)),
          (memLp_volterraFun (Lp.memLp f)).coeFn_toLp,
          (memLp_volterraFun (Lp.memLp g)).coeFn_toLp,
          ae_restrict_mem measurableSet_Icc] with x h1 h2 h3 h4 hx
        rw [h1, h2, Pi.add_apply, h3, h4, volterraFun_apply, volterraFun_apply, volterraFun_apply,
          integral_Ioc_coe_add f g hx]
      map_smul' := fun c f ↦ by
        rw [Lp.ext_iff, RingHom.id_apply]
        filter_upwards [(memLp_volterraFun (Lp.memLp (c • f))).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_volterraFun (Lp.memLp f)).toLp (volterraFun f)),
          (memLp_volterraFun (Lp.memLp f)).coeFn_toLp,
          ae_restrict_mem measurableSet_Icc] with x h1 h2 h3 hx
        rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3, volterraFun_apply, volterraFun_apply,
          integral_Ioc_coe_smul c f hx] }
    1 fun f ↦ by rw [one_mul]; exact norm_toLp_volterraFun_le f

/-- Definitional formula for `volterraOp`. -/
theorem volterraOp_def :
    (volterraOp : Lp ℂ 2 unitIntervalMeasure → Lp ℂ 2 unitIntervalMeasure) =
      fun f ↦ (memLp_volterraFun (Lp.memLp f)).toLp (volterraFun f) := by rfl

/-- Evaluation formula for `volterraOp`. -/
@[simp]
theorem volterraOp_apply (f : Lp ℂ 2 unitIntervalMeasure) :
    volterraOp f = (memLp_volterraFun (Lp.memLp f)).toLp (volterraFun f) := by rfl

/-- Almost-everywhere evaluation formula $(Vf)(x) = \int_0^x f(t)\,dt$ on $[0, 1]$. -/
theorem volterraOp_apply_ae (f : Lp ℂ 2 unitIntervalMeasure) :
    (volterraOp f : ℝ → ℂ) =ᵐ[unitIntervalMeasure] fun x : ℝ ↦ ∫ t in Ioc 0 x, (f : ℝ → ℂ) t := by
  rw [volterraOp_apply]
  exact (memLp_volterraFun (Lp.memLp f)).coeFn_toLp

/-- Operator norm bound $\|V\| \le 1$. -/
theorem norm_volterraOp_le : ‖volterraOp‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Monomial action $V(x^n) = \frac{x^{n + 1}}{n + 1}$ in $L^2(0, 1)$. -/
theorem volterraOp_natMonomialLp (n : ℕ) :
    volterraOp (natMonomialLp n) =
      ((n : ℂ) + 1)⁻¹ • monomialLp ((n : ℂ) + 1)
        (by simp only [add_re, natCast_re, one_re]; linarith [Nat.cast_nonneg (α := ℝ) n]) := by
  have hp : -1 / 2 < ((n : ℂ) + 1).re := by
    simp only [add_re, natCast_re, one_re]; linarith [Nat.cast_nonneg (α := ℝ) n]
  rw [Lp.ext_iff]
  filter_upwards [volterraOp_apply_ae (natMonomialLp n),
    Lp.coeFn_smul (((n : ℂ) + 1)⁻¹) (monomialLp ((n : ℂ) + 1) hp),
    coeFn_monomialLp_ae_cpow ((n : ℂ) + 1) hp,
    ae_restrict_mem measurableSet_Icc] with x hVx hsmul hmon hx
  have hsub : Ioc (0 : ℝ) x ⊆ Icc (0 : ℝ) 1 := fun _ ht ↦ ⟨ht.1.le, ht.2.trans hx.2⟩
  have hfn_ae : (natMonomialLp n : ℝ → ℂ) =ᵐ[volume.restrict (Ioc 0 x)] fun t : ℝ ↦ (t : ℂ) ^ n :=
    (coeFn_natMonomialLp_ae n).filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl))
  rw [hVx, hsmul, Pi.smul_apply, smul_eq_mul, hmon, integral_congr_ae hfn_ae,
    integral_Ioc_nat_cpow hx.1, ← Complex.cpow_natCast (x : ℂ) (n + 1), Nat.cast_add, Nat.cast_one]

/-- The Volterra operator is nonzero (`V(1) ≠ 0`). -/
theorem volterraOp_ne_zero : volterraOp ≠ 0 := by
  intro h0
  have h := congrArg (‖·‖ ^ 2) (volterraOp_natMonomialLp 0)
  rw [h0, zero_apply, norm_zero, zero_pow two_ne_zero, norm_smul, mul_pow, norm_monomialLp_sq] at h
  norm_num at h

/-- The Volterra operator is a flat monomial operator with $p_n = n + 1$ and
$c_n = (n + 1)^{-1}$. -/
theorem isFlatMonomialOperator_volterraOp :
    IsFlatMonomialOperator volterraOp (fun n : ℕ ↦ ((n : ℂ) + 1)⁻¹) 1 (by norm_num) := by
  rw [isFlatMonomialOperator_iff]
  exact volterraOp_natMonomialLp

/-- The Volterra operator is an affine-index monomial operator with $a = 1$, $b = 1$, and
$c_n = (n + 1)^{-1}$. -/
theorem isAffineIndexMonomialOperator_volterraOp :
    IsAffineIndexMonomialOperator volterraOp (fun n : ℕ ↦ ((n : ℂ) + 1)⁻¹) 1 1
      (by norm_num) (by norm_num) := by
  rw [isAffineIndexMonomialOperator_iff]
  intro n
  rw [volterraOp_natMonomialLp n]
  congr 1
  exact monomialLp_congr _ _ (by push_cast; ring)

/-- Smirnov weight $h_V(s) = (s + 1/2)^{-1}$ for the Volterra operator. -/
def volterraSymbolH (s : ℂ) : ℂ :=
  (s + 1 / 2)⁻¹

/-- Definitional formula for `volterraSymbolH`. -/
theorem volterraSymbolH_def : volterraSymbolH = fun s : ℂ ↦ (s + 1 / 2)⁻¹ := by rfl

/-- Evaluation formula for `volterraSymbolH`. -/
@[simp]
theorem volterraSymbolH_apply (s : ℂ) : volterraSymbolH s = (s + 1 / 2)⁻¹ := by rfl

/-- Composition symbol $\varphi_V(s) = s + 1$ for the Volterra operator. -/
def volterraSymbolPhi (s : ℂ) : ℂ :=
  s + 1

/-- Definitional formula for `volterraSymbolPhi`. -/
theorem volterraSymbolPhi_def : volterraSymbolPhi = fun s : ℂ ↦ s + 1 := by rfl

/-- Evaluation formula for `volterraSymbolPhi`. -/
@[simp]
theorem volterraSymbolPhi_apply (s : ℂ) : volterraSymbolPhi s = s + 1 := by rfl

/-- `volterraSymbolH` belongs to `Complex.IsInHalfPlaneSmirnov`. -/
theorem isInHalfPlaneSmirnov_volterraSymbolH : IsInHalfPlaneSmirnov volterraSymbolH := by
  have hw : (1 / 2 : ℂ) ∈ openRightHalfPlane := by rw [mem_openRightHalfPlane_iff]; norm_num
  refine (HalfPlaneH2Space.isInHalfPlaneSmirnov_canonicalExt
    (HalfPlaneH2Space.reproducingKernel (1 / 2 : ℂ))).congr fun s hs ↦ ?_
  rw [HalfPlaneH2Space.reproducingKernel_canonicalExt hw hs, volterraSymbolH_apply]
  simp

/-- `volterraSymbolPhi` is a half-plane composition symbol. -/
theorem isHalfPlaneCompositionSymbol_volterraSymbolPhi :
    IsHalfPlaneCompositionSymbol volterraSymbolPhi := by
  rw [volterraSymbolPhi_def]
  exact isHalfPlaneCompositionSymbol_add_one

/-- `(volterraSymbolH, volterraSymbolPhi)` is a monomial symbol pair for the Volterra operator. -/
theorem isMonomialSymbolPair_volterraOp :
    IsMonomialSymbolPair (fun n : ℕ ↦ ((n : ℂ) + 1)⁻¹) (fun n : ℕ ↦ (n : ℂ) + 1)
      volterraSymbolH volterraSymbolPhi := by
  rw [isMonomialSymbolPair_iff]
  refine ⟨isInHalfPlaneSmirnov_volterraSymbolH, isHalfPlaneCompositionSymbol_volterraSymbolPhi,
    fun n ↦ ?_, fun n _ ↦ ?_⟩
  · rw [volterraSymbolH_apply]
    have hreal : ((n : ℂ) + 1)⁻¹ = ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) := by push_cast; ring
    rw [hreal, Complex.star_def, Complex.conj_ofReal, ← hreal]
    congr 1; ring
  · rw [volterraSymbolPhi_apply, star_add, star_natCast, star_one]; ring

private lemma norm_sq_inv_add_half_I_mul (ω : ℝ) :
    ‖(I * (ω : ℂ) + 1 / 2)⁻¹‖ ^ 2 = (1 / 4 + ω ^ 2)⁻¹ := by
  rw [norm_inv, inv_pow, Complex.sq_norm, Complex.normSq_apply]
  simp only [add_re, mul_re, I_re, zero_mul, I_im, one_mul, ofReal_im, sub_zero, one_div, inv_re,
    re_ofNat, normSq_ofNat, add_im, mul_im, ofReal_re, inv_im, im_ofNat, neg_zero]
  ring_nf

/-- $h_V \in L^2(i\mathbb{R})$, i.e.
$\int_{-\infty}^\infty |1/2 + i\omega|^{-2}\,d\omega < \infty$. -/
theorem integrable_norm_sq_volterraSymbolH :
    Integrable (fun ω : ℝ ↦ ‖volterraSymbolH (I * (ω : ℂ))‖ ^ 2) volume := by
  have heq : (fun ω : ℝ ↦ ‖volterraSymbolH (I * (ω : ℂ))‖ ^ 2) =
      fun ω : ℝ ↦ 4 * (1 + (2 * ω) ^ 2)⁻¹ := by
    ext ω
    rw [volterraSymbolH_apply, norm_sq_inv_add_half_I_mul]
    have hpos : (1 : ℝ) + (2 * ω) ^ 2 ≠ 0 := by positivity
    field_simp [hpos]; ring
  rw [heq]
  exact (integrable_inv_one_add_sq.comp_mul_left' (by norm_num : (2 : ℝ) ≠ 0)).const_mul 4

/-- **Volterra compactness**: the Volterra operator $V$ is compact on $L^2(0, 1)$, deduced from
$h_V \in L^2(i\mathbb{R})$. -/
theorem isCompactOperator_volterraOp : IsCompactOperator volterraOp :=
  isCompactOperator_affineIndexMonomialOperator_of_isInHalfPlaneSmirnov_integrable
    isAffineIndexMonomialOperator_volterraOp zero_lt_one (by norm_num)
    isInHalfPlaneSmirnov_volterraSymbolH
    (isMonomialSymbolPair_iff.mp isMonomialSymbolPair_volterraOp).2.2.1
    integrable_norm_sq_volterraSymbolH

/-! ### 2. The Hardy / Continuous Cesàro Operator $H$ (`main.tex:132-135, 397-404`) -/

/-- The Hardy (continuous Cesàro) action $(Hf)(x) = \frac{1}{x} \int_0^x f(t)\,dt$ for $x > 0$
(extended by $0$ on $(-\infty, 0]$). -/
def hardyFun (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  if 0 < x then (x : ℂ)⁻¹ * ∫ t in Ioc 0 x, f t else 0

/-- Definitional formula for `hardyFun`. -/
theorem hardyFun_def (f : ℝ → ℂ) :
    hardyFun f = fun x : ℝ ↦ if 0 < x then (x : ℂ)⁻¹ * ∫ t in Ioc 0 x, f t else 0 := by rfl

/-- Evaluation formula for `hardyFun`. -/
@[simp]
theorem hardyFun_apply (f : ℝ → ℂ) (x : ℝ) :
    hardyFun f x = if 0 < x then (x : ℂ)⁻¹ * ∫ t in Ioc 0 x, f t else 0 := by rfl

/-- For $f \in L^2(0, 1)$, $Hf$ is continuous on $(0, 1]$. -/
theorem continuousOn_hardyFun {f : ℝ → ℂ} (hf : MemLp f 2 unitIntervalMeasure) :
    ContinuousOn (hardyFun f) (Ioc (0 : ℝ) 1) := by
  have hinv : ContinuousOn (fun x : ℝ ↦ (x : ℂ)⁻¹) (Ioc (0 : ℝ) 1) :=
    (Complex.continuous_ofReal.continuousOn).inv₀ fun x hx ↦ Complex.ofReal_ne_zero.mpr hx.1.ne'
  refine (hinv.mul ((continuousOn_volterraFun hf).mono Ioc_subset_Icc_self)).congr fun x hx ↦ ?_
  simp only [Pi.mul_apply, hardyFun_apply, ite_eq_left_iff.mpr (absurd hx.1), volterraFun_apply]

/-- For $f \in L^2(0, 1)$, `hardyFun f` is strongly a.e.-measurable on $[0, 1]$. -/
theorem aestronglyMeasurable_hardyFun {f : ℝ → ℂ} (hf : MemLp f 2 unitIntervalMeasure) :
    AEStronglyMeasurable (hardyFun f) unitIntervalMeasure := by
  change AEStronglyMeasurable (hardyFun f) (volume.restrict (Icc (0 : ℝ) 1))
  rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
  exact (continuousOn_hardyFun hf).aestronglyMeasurable measurableSet_Ioc

/-- Exponential change-of-variables formula for the Hardy operator:
$(J(Hf))(u) = \int_0^\infty e^{-s/2} (Jf)(u + s)\,ds$. -/
theorem expChangeFun_hardyFun (f : ℝ → ℂ) (u : ℝ) :
    expChangeFun (hardyFun f) u =
      ∫ s in Ioi (0 : ℝ), ((Real.exp (-s / 2) : ℝ) : ℂ) * expChangeFun f (u + s) := by
  have him : (fun s : ℝ ↦ Real.exp (-(u + s))) '' Ioi (0 : ℝ) = Ioo (0 : ℝ) (Real.exp (-u)) := by
    ext t; simp only [mem_image, mem_Ioi, mem_Ioo]
    refine ⟨fun ⟨s, hs, hst⟩ ↦ hst ▸ ⟨Real.exp_pos _, Real.exp_lt_exp.mpr (by linarith)⟩,
      fun ⟨ht0, htu⟩ ↦ ⟨-Real.log t - u, ?_, ?_⟩⟩
    · have hlog : Real.log t < -u := by simpa [Real.log_exp] using Real.log_lt_log ht0 htu
      linarith
    · rw [show -(u + (-Real.log t - u)) = Real.log t by ring, Real.exp_log ht0]
  have hderiv : ∀ s ∈ Ioi (0 : ℝ),
      HasDerivWithinAt (fun v : ℝ ↦ Real.exp (-(u + v))) (-Real.exp (-(u + s))) (Ioi 0) s :=
    fun s _ ↦ ((((hasDerivAt_id s).const_add u).neg).exp.congr_deriv
      (by simp only [Pi.neg_apply, id_eq]; ring)).hasDerivWithinAt
  have hinj : InjOn (fun s : ℝ ↦ Real.exp (-(u + s))) (Ioi (0 : ℝ)) := fun _ _ _ _ h ↦ by
    linarith [Real.exp_injective h]
  rw [expChangeFun_apply, hardyFun_apply, ite_eq_left_iff.mpr (absurd (Real.exp_pos (-u))),
    MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc.symm, ← him,
    MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj,
    ← mul_assoc, ← Complex.ofReal_inv, ← Complex.ofReal_mul, ← Complex.real_smul, ← integral_smul]
  refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
  rw [abs_neg, abs_of_pos (Real.exp_pos _), expChangeFun_apply, Complex.real_smul,
    Complex.real_smul, ← mul_assoc, ← mul_assoc, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  congr 2
  rw [← Real.exp_neg, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  congr 1; ring

private lemma lintegral_add_right_Ioi (g : ℝ → ℝ≥0∞) {s : ℝ} (hs : 0 ≤ s) :
    ∫⁻ u in Ioi (0 : ℝ), g (u + s) ≤ ∫⁻ v in Ioi (0 : ℝ), g v := by
  have him : (fun u : ℝ ↦ u + s) '' Ioi (0 : ℝ) = Ioi s := by
    ext v; simp only [mem_image, mem_Ioi]
    exact ⟨fun ⟨u, hu, huv⟩ ↦ huv ▸ by linarith, fun hv ↦ ⟨v - s, by linarith, by ring⟩⟩
  have hderiv : ∀ u ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun t : ℝ ↦ t + s) 1 (Ioi 0) u := fun u _ ↦
    ((hasDerivAt_id u).add_const s).hasDerivWithinAt
  have heq : ∫⁻ u in Ioi (0 : ℝ), g (u + s) = ∫⁻ v in Ioi s, g v := by
    rw [← him, MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hderiv
      (add_left_injective s).injOn]
    exact setLIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by simp
  rw [heq]
  exact lintegral_mono_set fun _ hv ↦ hs.trans_lt hv

private lemma lintegral_expChangeFun_hardyFun_sq_le_Lp (f : Lp ℂ 2 unitIntervalMeasure) :
    ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (‖expChangeFun (hardyFun f) u‖ ^ 2) ≤
      4 * ∫⁻ v in Ioi (0 : ℝ), ENNReal.ofReal (‖expChangeFun f v‖ ^ 2) := by
  let g : ℝ → ℂ := expChangeFun (f : ℝ → ℂ)
  have hg_meas : Measurable g := by
    dsimp [g]; rw [expChangeFun_def]
    exact (Complex.continuous_ofReal.measurable.comp
      (Real.continuous_exp.measurable.comp (measurable_neg.div_const 2))).mul
      ((Lp.stronglyMeasurable f).measurable.comp
        (Real.continuous_exp.measurable.comp measurable_neg))
  have hg_L2 : ∫⁻ v in Ioi (0 : ℝ), ENNReal.ofReal (‖g v‖ ^ 2) = ENNReal.ofReal (‖f‖ ^ 2) := by
    rw [← lintegral_unitInterval_norm_sq_eq_lintegral_Ioi_expChangeFun (f : ℝ → ℂ),
      ← ofReal_integral_eq_lintegral_ofReal
        (integrableOn_norm_sq_of_memLp_unitInterval (Lp.memLp f))
        (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _), integral_norm_sq_Lp_eq f]
  have hexp_int : IntegrableOn (fun s : ℝ ↦ Real.exp (-s / 2)) (Ioi (0 : ℝ)) volume := by
    simpa [div_eq_mul_inv, mul_comm, mul_neg] using
      integrableOn_exp_mul_Ioi (by norm_num : (-1 / 2 : ℝ) < 0) 0
  have hexp_val : ∫ s in Ioi (0 : ℝ), Real.exp (-s / 2) = 2 := by
    have h := integral_exp_mul_Ioi (by norm_num : (-1 / 2 : ℝ) < 0) 0
    have heq : (fun s : ℝ ↦ Real.exp ((-1 / 2 : ℝ) * s)) = fun s : ℝ ↦ Real.exp (-s / 2) := by
      ext s; ring_nf
    rw [heq] at h; rw [h]; norm_num
  have hexp_lint : ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-s / 2)) = 2 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hexp_int
      (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le), hexp_val]; norm_num
  let W : ℝ → ℝ → ℝ≥0∞ :=
    fun u s ↦ ENNReal.ofReal (Real.exp (-s / 2)) * ENNReal.ofReal (‖g (u + s)‖ ^ 2)
  have hW_meas : Measurable (Function.uncurry W) :=
    (Real.continuous_exp.measurable.comp (measurable_snd.neg.div_const 2)).ennreal_ofReal.mul
      (((hg_meas.comp (measurable_fst.add measurable_snd)).norm.pow_const 2).ennreal_ofReal)
  have htonelli : ∫⁻ u in Ioi (0 : ℝ), ∫⁻ s in Ioi (0 : ℝ), W u s ≤
      2 * ∫⁻ v in Ioi (0 : ℝ), ENNReal.ofReal (‖g v‖ ^ 2) := by
    rw [MeasureTheory.lintegral_lintegral_swap hW_meas.aemeasurable]
    calc ∫⁻ s in Ioi (0 : ℝ), ∫⁻ u in Ioi (0 : ℝ), W u s
        = ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-s / 2)) *
            ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (‖g (u + s)‖ ^ 2) :=
          setLIntegral_congr_fun measurableSet_Ioi fun s _ ↦ lintegral_const_mul _
            ((hg_meas.comp (measurable_id.add_const s)).norm.pow_const 2).ennreal_ofReal
      _ ≤ ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-s / 2)) *
            ∫⁻ v in Ioi (0 : ℝ), ENNReal.ofReal (‖g v‖ ^ 2) :=
          setLIntegral_mono_ae' measurableSet_Ioi (Filter.Eventually.of_forall fun s hs ↦
            mul_le_mul_right
              (lintegral_add_right_Ioi (fun v ↦ ENNReal.ofReal (‖g v‖ ^ 2)) hs.le) _)
      _ = (∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-s / 2))) *
            ∫⁻ v in Ioi (0 : ℝ), ENNReal.ofReal (‖g v‖ ^ 2) :=
          lintegral_mul_const' _ _ (hg_L2 ▸ ENNReal.ofReal_lt_top.ne)
      _ = 2 * ∫⁻ v in Ioi (0 : ℝ), ENNReal.ofReal (‖g v‖ ^ 2) := by rw [hexp_lint]
  have hmeas_inner : Measurable (fun u : ℝ ↦ ∫⁻ s in Ioi (0 : ℝ), W u s) :=
    hW_meas.lintegral_prod_right'
  have hae_lt : ∀ᵐ u ∂volume.restrict (Ioi (0 : ℝ)), ∫⁻ s in Ioi (0 : ℝ), W u s < ⊤ :=
    ae_lt_top hmeas_inner (htonelli.trans_lt (by
      rw [hg_L2]; exact ENNReal.mul_lt_top (by norm_num) ENNReal.ofReal_lt_top)).ne
  have hpt : ∀ᵐ u ∂volume.restrict (Ioi (0 : ℝ)),
      ENNReal.ofReal (‖expChangeFun (hardyFun f) u‖ ^ 2) ≤ 2 * ∫⁻ s in Ioi (0 : ℝ), W u s := by
    filter_upwards [hae_lt] with u hfin
    have hexp_m : Measurable (fun s : ℝ ↦ Real.exp (-s / 2)) :=
      Real.continuous_exp.measurable.comp (measurable_neg.div_const 2)
    have hB_int : IntegrableOn (fun s : ℝ ↦ Real.exp (-s / 2) * ‖g (u + s)‖ ^ 2)
        (Ioi (0 : ℝ)) volume := by
      refine ⟨(hexp_m.mul ((hg_meas.comp (measurable_const.add measurable_id)).norm.pow_const
        2)).aestronglyMeasurable.restrict, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun _ ↦ by positivity)]
      simpa only [ENNReal.ofReal_mul (Real.exp_pos _).le] using hfin
    have hA_int : IntegrableOn (fun s : ℝ ↦ Real.exp (-s / 2) * ‖g (u + s)‖)
        (Ioi (0 : ℝ)) volume := by
      refine (hexp_int.add hB_int).mono' ((hexp_m.mul
        ((hg_meas.comp (measurable_const.add measurable_id)).norm)).aestronglyMeasurable.restrict)
        (Filter.Eventually.of_forall fun s ↦ ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      dsimp only [Pi.add_apply]
      nlinarith [sq_nonneg (‖g (u + s)‖ - 1), Real.exp_pos (-s / 2)]
    have hCS := sq_integral_mul_le_integral_mul_sq (fun s ↦ (Real.exp_pos (-s / 2)).le)
      hexp_int hA_int hB_int
    rw [hexp_val] at hCS
    have hnorm_le : ‖expChangeFun (hardyFun f) u‖ ≤
        ∫ s in Ioi (0 : ℝ), Real.exp (-s / 2) * ‖g (u + s)‖ := by
      rw [expChangeFun_hardyFun]
      exact (norm_integral_le_integral_norm _).trans_eq (setIntegral_congr_fun measurableSet_Ioi
        fun s _ ↦ by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le])
    calc ENNReal.ofReal (‖expChangeFun (hardyFun f) u‖ ^ 2)
        ≤ ENNReal.ofReal (2 * ∫ s in Ioi (0 : ℝ), Real.exp (-s / 2) * ‖g (u + s)‖ ^ 2) :=
          ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2).trans hCS)
      _ = 2 * ENNReal.ofReal (∫ s in Ioi (0 : ℝ), Real.exp (-s / 2) * ‖g (u + s)‖ ^ 2) := by
          rw [ENNReal.ofReal_mul (by norm_num)]; norm_num
      _ = 2 * ∫⁻ s in Ioi (0 : ℝ), W u s := by
          rw [ofReal_integral_eq_lintegral_ofReal hB_int
            (Filter.Eventually.of_forall fun _ ↦ by positivity)]
          congr 1; exact setLIntegral_congr_fun measurableSet_Ioi fun _ _ ↦
            ENNReal.ofReal_mul (Real.exp_pos _).le
  calc ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (‖expChangeFun (hardyFun f) u‖ ^ 2)
      ≤ ∫⁻ u in Ioi (0 : ℝ), 2 * ∫⁻ s in Ioi (0 : ℝ), W u s := lintegral_mono_ae hpt
    _ = 2 * ∫⁻ u in Ioi (0 : ℝ), ∫⁻ s in Ioi (0 : ℝ), W u s := lintegral_const_mul 2 hmeas_inner
    _ ≤ 2 * (2 * ∫⁻ v in Ioi (0 : ℝ), ENNReal.ofReal (‖g v‖ ^ 2)) := mul_le_mul_right htonelli 2
    _ = 4 * ∫⁻ v in Ioi (0 : ℝ), ENNReal.ofReal (‖expChangeFun f v‖ ^ 2) := by
        rw [← mul_assoc, show (2 : ℝ≥0∞) * 2 = 4 by norm_num]

/-- Exponential-coordinate Hardy $L^2$ inequality:
$\int_0^\infty |(J(Hf))(u)|^2\,du \le 4 \int_0^\infty |(Jf)(v)|^2\,dv$. -/
theorem lintegral_expChangeFun_hardyFun_sq_le {f : ℝ → ℂ} (hf : MemLp f 2 unitIntervalMeasure) :
    ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (‖expChangeFun (hardyFun f) u‖ ^ 2) ≤
      4 * ∫⁻ v in Ioi (0 : ℝ), ENNReal.ofReal (‖expChangeFun f v‖ ^ 2) := by
  let fLp : Lp ℂ 2 unitIntervalMeasure := hf.toLp f
  have h1 : ∀ u ∈ Ioi (0 : ℝ), expChangeFun (hardyFun f) u = expChangeFun (hardyFun fLp) u := by
    intro u hu
    have hsub : Ioc (0 : ℝ) (Real.exp (-u)) ⊆ Icc (0 : ℝ) 1 := fun t ht ↦
      ⟨ht.1.le, ht.2.trans (Real.exp_le_one_iff.mpr (by linarith [hu.le]))⟩
    have hae : f =ᵐ[volume.restrict (Ioc 0 (Real.exp (-u)))] (fLp : ℝ → ℂ) :=
      hf.coeFn_toLp.symm.filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl))
    simp only [expChangeFun_apply, hardyFun_apply, ite_eq_left_iff.mpr (absurd (Real.exp_pos (-u)))]
    rw [integral_congr_ae hae]
  have h2 : (fun x : ℝ ↦ ENNReal.ofReal (‖f x‖ ^ 2)) =ᵐ[unitIntervalMeasure]
      fun x : ℝ ↦ ENNReal.ofReal (‖fLp x‖ ^ 2) :=
    hf.coeFn_toLp.mono fun _ h ↦ by dsimp only; rw [h]
  calc ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (‖expChangeFun (hardyFun f) u‖ ^ 2)
      = ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (‖expChangeFun (hardyFun fLp) u‖ ^ 2) :=
        setLIntegral_congr_fun measurableSet_Ioi fun u hu ↦ by rw [h1 u hu]
    _ ≤ 4 * ∫⁻ v in Ioi (0 : ℝ), ENNReal.ofReal (‖expChangeFun fLp v‖ ^ 2) :=
        lintegral_expChangeFun_hardyFun_sq_le_Lp fLp
    _ = 4 * ∫⁻ x : ℝ, ENNReal.ofReal (‖fLp x‖ ^ 2) ∂unitIntervalMeasure := by
        rw [lintegral_unitInterval_norm_sq_eq_lintegral_Ioi_expChangeFun]
    _ = 4 * ∫⁻ x : ℝ, ENNReal.ofReal (‖f x‖ ^ 2) ∂unitIntervalMeasure := by
        rw [lintegral_congr_ae h2.symm]
    _ = 4 * ∫⁻ v in Ioi (0 : ℝ), ENNReal.ofReal (‖expChangeFun f v‖ ^ 2) := by
        rw [lintegral_unitInterval_norm_sq_eq_lintegral_Ioi_expChangeFun]

/-- $Hf \in L^2(0, 1)$ for every $f \in L^2(0, 1)$. -/
theorem memLp_hardyFun {f : ℝ → ℂ} (hf : MemLp f 2 unitIntervalMeasure) :
    MemLp (hardyFun f) 2 unitIntervalMeasure := by
  have hmeas := aestronglyMeasurable_hardyFun hf
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  refine ⟨hmeas.norm.pow 2, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _),
    lintegral_unitInterval_norm_sq_eq_lintegral_Ioi_expChangeFun]
  have hf_fin : (∫⁻ x : ℝ, ENNReal.ofReal (‖f x‖ ^ 2) ∂unitIntervalMeasure) < ⊤ :=
    (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)).mp
      (integrableOn_norm_sq_of_memLp_unitInterval hf).2
  rw [lintegral_unitInterval_norm_sq_eq_lintegral_Ioi_expChangeFun] at hf_fin
  exact (lintegral_expChangeFun_hardyFun_sq_le hf).trans_lt
    (ENNReal.mul_lt_top (by norm_num) hf_fin)

/-- **Hardy's $L^2(0, 1)$ inequality**: $\|Hf\|_{L^2(0, 1)} \le 2 \|f\|_{L^2(0, 1)}$. -/
theorem norm_toLp_hardyFun_le (f : Lp ℂ 2 unitIntervalMeasure) :
    ‖(memLp_hardyFun (Lp.memLp f)).toLp (hardyFun f)‖ ≤ 2 * ‖f‖ := by
  have hsq : ‖(memLp_hardyFun (Lp.memLp f)).toLp (hardyFun f)‖ ^ 2 ≤ (2 * ‖f‖) ^ 2 := by
    have hae : (fun x : ℝ ↦ ‖((memLp_hardyFun (Lp.memLp f)).toLp (hardyFun f)) x‖ ^ 2) =ᵐ[
        unitIntervalMeasure] fun x : ℝ ↦ ‖hardyFun f x‖ ^ 2 :=
      (memLp_hardyFun (Lp.memLp f)).coeFn_toLp.mono
        fun _ h ↦ congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) h
    have hint_H := (memLp_two_iff_integrable_sq_norm
      (aestronglyMeasurable_hardyFun (Lp.memLp f))).mp (memLp_hardyFun (Lp.memLp f))
    rw [← integral_norm_sq_Lp_eq, integral_congr_ae hae, integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _) hint_H.1,
      lintegral_unitInterval_norm_sq_eq_lintegral_Ioi_expChangeFun]
    have hle := lintegral_expChangeFun_hardyFun_sq_le (Lp.memLp f)
    rw [← lintegral_unitInterval_norm_sq_eq_lintegral_Ioi_expChangeFun (f : ℝ → ℂ),
      ← ofReal_integral_eq_lintegral_ofReal
        (integrableOn_norm_sq_of_memLp_unitInterval (Lp.memLp f))
        (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _),
      integral_norm_sq_Lp_eq f, show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num)] at hle
    exact (ENNReal.toReal_le_of_le_ofReal (by positivity) hle).trans_eq (by ring)
  exact (Real.le_sqrt_of_sq_le hsq).trans_eq (Real.sqrt_sq (by positivity))

/-- The Hardy (continuous Cesàro) operator $H : L^2(0, 1) \to L^2(0, 1)$,
$(Hf)(x) = \frac{1}{x} \int_0^x f(t)\,dt$. -/
def hardyOp : Lp ℂ 2 unitIntervalMeasure →L[ℂ] Lp ℂ 2 unitIntervalMeasure :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (memLp_hardyFun (Lp.memLp f)).toLp (hardyFun f)
      map_add' := fun f g ↦ by
        rw [Lp.ext_iff]
        filter_upwards [(memLp_hardyFun (Lp.memLp (f + g))).coeFn_toLp,
          Lp.coeFn_add ((memLp_hardyFun (Lp.memLp f)).toLp (hardyFun f))
            ((memLp_hardyFun (Lp.memLp g)).toLp (hardyFun g)),
          (memLp_hardyFun (Lp.memLp f)).coeFn_toLp,
          (memLp_hardyFun (Lp.memLp g)).coeFn_toLp, ae_mem_Ioc_unitIntervalMeasure] with
          x h1 h2 h3 h4 hx
        rw [h1, h2, Pi.add_apply, h3, h4]
        simp only [hardyFun_apply, ite_eq_left_iff.mpr (absurd hx.1)]
        rw [integral_Ioc_coe_add f g ⟨hx.1.le, hx.2⟩, mul_add]
      map_smul' := fun c f ↦ by
        rw [Lp.ext_iff, RingHom.id_apply]
        filter_upwards [(memLp_hardyFun (Lp.memLp (c • f))).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_hardyFun (Lp.memLp f)).toLp (hardyFun f)),
          (memLp_hardyFun (Lp.memLp f)).coeFn_toLp, ae_mem_Ioc_unitIntervalMeasure] with
          x h1 h2 h3 hx
        rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3]
        simp only [hardyFun_apply, ite_eq_left_iff.mpr (absurd hx.1)]
        rw [integral_Ioc_coe_smul c f ⟨hx.1.le, hx.2⟩]; ring }
    2 norm_toLp_hardyFun_le

/-- Definitional formula for `hardyOp`. -/
theorem hardyOp_def :
    (hardyOp : Lp ℂ 2 unitIntervalMeasure → Lp ℂ 2 unitIntervalMeasure) =
      fun f ↦ (memLp_hardyFun (Lp.memLp f)).toLp (hardyFun f) := by rfl

/-- Evaluation formula for `hardyOp`. -/
@[simp]
theorem hardyOp_apply (f : Lp ℂ 2 unitIntervalMeasure) :
    hardyOp f = (memLp_hardyFun (Lp.memLp f)).toLp (hardyFun f) := by rfl

/-- Almost-everywhere evaluation formula $(Hf)(x) = \frac{1}{x} \int_0^x f(t)\,dt$ on $[0, 1]$. -/
theorem hardyOp_apply_ae (f : Lp ℂ 2 unitIntervalMeasure) :
    (hardyOp f : ℝ → ℂ) =ᵐ[unitIntervalMeasure]
      fun x : ℝ ↦ if 0 < x then (x : ℂ)⁻¹ * ∫ t in Ioc 0 x, (f : ℝ → ℂ) t else 0 := by
  rw [hardyOp_apply]
  exact (memLp_hardyFun (Lp.memLp f)).coeFn_toLp

/-- Operator norm bound $\|H\| \le 2$. -/
theorem norm_hardyOp_le : ‖hardyOp‖ ≤ 2 :=
  LinearMap.mkContinuous_norm_le _ (by norm_num) _

/-- Monomial action $H(x^n) = \frac{x^n}{n + 1}$ in $L^2(0, 1)$. -/
theorem hardyOp_natMonomialLp (n : ℕ) :
    hardyOp (natMonomialLp n) = ((n : ℂ) + 1)⁻¹ • natMonomialLp n := by
  rw [Lp.ext_iff]
  filter_upwards [hardyOp_apply_ae (natMonomialLp n),
    Lp.coeFn_smul (((n : ℂ) + 1)⁻¹) (natMonomialLp n),
    coeFn_natMonomialLp_ae n, ae_mem_Ioc_unitIntervalMeasure] with x hHx hsmul hmon hx
  have hsub : Ioc (0 : ℝ) x ⊆ Icc (0 : ℝ) 1 := fun _ ht ↦ ⟨ht.1.le, ht.2.trans hx.2⟩
  have hfn_ae : (natMonomialLp n : ℝ → ℂ) =ᵐ[volume.restrict (Ioc 0 x)] fun t : ℝ ↦ (t : ℂ) ^ n :=
    (coeFn_natMonomialLp_ae n).filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl))
  rw [hHx, ite_eq_left_iff.mpr (absurd hx.1), integral_congr_ae hfn_ae,
    integral_Ioc_nat_cpow hx.1.le, hsmul, Pi.smul_apply, smul_eq_mul, hmon, pow_succ']
  field_simp [Complex.ofReal_ne_zero.mpr hx.1.ne']

/-- The Hardy operator is nonzero (`H(1) = 1 ≠ 0`). -/
theorem hardyOp_ne_zero : hardyOp ≠ 0 := by
  intro h0
  have h := hardyOp_natMonomialLp 0
  rw [h0, zero_apply, Nat.cast_zero, zero_add, inv_one, one_smul] at h
  have h1 : ‖natMonomialLp 0‖ ^ 2 = 0 := by rw [← h, norm_zero, sq, mul_zero]
  rw [norm_natMonomialLp_sq] at h1
  norm_num at h1

private theorem isMonomialOperator_hardyOp :
    IsMonomialOperator hardyOp (fun n : ℕ ↦ ((n : ℂ) + 1)⁻¹) (fun n : ℕ ↦ (n : ℂ))
      (fun n ↦ by simp only [natCast_re]; linarith [Nat.cast_nonneg (α := ℝ) n]) := by
  rw [isMonomialOperator_iff]
  intro n
  rw [hardyOp_natMonomialLp n, natMonomialLp_def]

/-- The Hardy operator is a flat monomial operator with $b = 0$ and $c_n = (n + 1)^{-1}$. -/
theorem isFlatMonomialOperator_hardyOp :
    IsFlatMonomialOperator hardyOp (fun n : ℕ ↦ ((n : ℂ) + 1)⁻¹) 0 (by norm_num) := by
  rw [isFlatMonomialOperator_iff]
  intro n
  rw [hardyOp_natMonomialLp n, natMonomialLp_def]
  exact congrArg _ (monomialLp_congr _ _ (by simp))

/-- The Hardy operator is an affine-index monomial operator with $a = 1$, $b = 0$ ($\beta = 0$),
and $c_n = (n + 1)^{-1}$. -/
theorem isAffineIndexMonomialOperator_hardyOp :
    IsAffineIndexMonomialOperator hardyOp (fun n : ℕ ↦ ((n : ℂ) + 1)⁻¹) 1 0
      (by norm_num) (by norm_num) := by
  rw [isAffineIndexMonomialOperator_iff]
  intro n
  rw [hardyOp_natMonomialLp n, natMonomialLp_def]
  exact congrArg _ (monomialLp_congr _ _ (by push_cast; ring))

/-- Smirnov weight $h_H(s) = (s + 1/2)^{-1}$ for the Hardy operator. -/
def hardySymbolH (s : ℂ) : ℂ :=
  (s + 1 / 2)⁻¹

/-- Definitional formula for `hardySymbolH`. -/
theorem hardySymbolH_def : hardySymbolH = fun s : ℂ ↦ (s + 1 / 2)⁻¹ := by rfl

/-- Evaluation formula for `hardySymbolH`. -/
@[simp]
theorem hardySymbolH_apply (s : ℂ) : hardySymbolH s = (s + 1 / 2)⁻¹ := by rfl

/-- Composition symbol $\varphi_H(s) = s$ for the Hardy operator. -/
def hardySymbolPhi (s : ℂ) : ℂ :=
  s

/-- Definitional formula for `hardySymbolPhi`. -/
theorem hardySymbolPhi_def : hardySymbolPhi = fun s : ℂ ↦ s := by rfl

/-- Evaluation formula for `hardySymbolPhi`. -/
@[simp]
theorem hardySymbolPhi_apply (s : ℂ) : hardySymbolPhi s = s := by rfl

/-- `hardySymbolH` belongs to `Complex.IsInHalfPlaneSmirnov`. -/
theorem isInHalfPlaneSmirnov_hardySymbolH : IsInHalfPlaneSmirnov hardySymbolH := by
  have heq : hardySymbolH = volterraSymbolH := by ext s; simp
  rw [heq]; exact isInHalfPlaneSmirnov_volterraSymbolH

/-- `hardySymbolPhi` is a half-plane composition symbol. -/
theorem isHalfPlaneCompositionSymbol_hardySymbolPhi :
    IsHalfPlaneCompositionSymbol hardySymbolPhi := by
  have heq : hardySymbolPhi = affineMonomialSymbolPhi 1 0 := by
    ext s; rw [hardySymbolPhi_apply, affineMonomialSymbolPhi_apply]; norm_num
  rw [heq, isHalfPlaneCompositionSymbol_affineMonomialSymbolPhi_iff]
  exact ⟨by norm_num, by norm_num, Or.inl zero_lt_one⟩

/-- `(hardySymbolH, hardySymbolPhi)` is a monomial symbol pair for the Hardy operator. -/
theorem isMonomialSymbolPair_hardyOp :
    IsMonomialSymbolPair (fun n : ℕ ↦ ((n : ℂ) + 1)⁻¹) (fun n : ℕ ↦ (n : ℂ))
      hardySymbolH hardySymbolPhi := by
  rw [isMonomialSymbolPair_iff]
  refine ⟨isInHalfPlaneSmirnov_hardySymbolH, isHalfPlaneCompositionSymbol_hardySymbolPhi,
    fun n ↦ ?_, fun n _ ↦ by rw [hardySymbolPhi_apply, star_natCast]⟩
  have heq : hardySymbolH = volterraSymbolH := by ext s; simp
  rw [heq]
  exact (isMonomialSymbolPair_iff.mp isMonomialSymbolPair_volterraOp).2.2.1 n

/-- The Hardy weighted composition measure $\mu_H = \mu_{h_H, \varphi_H}$ is supported on the
imaginary axis $i\mathbb{R}$. -/
theorem weightedCompMeasure_hardy_compl_imagAxisSet :
    weightedCompMeasure hardySymbolH hardySymbolPhi imagAxisSetᶜ = 0 := by
  rw [weightedCompMeasure_apply hardySymbolH isHalfPlaneCompositionSymbol_hardySymbolPhi
    isClosed_imagAxisSet.measurableSet.compl]
  have hempty : {ω : ℝ | hardySymbolPhi (I * (ω : ℂ)) ∈ imagAxisSetᶜ} = ∅ := by
    ext ω; simp [hardySymbolPhi_apply, mem_imagAxisSet_iff]
  rw [hempty, setLIntegral_empty]

private lemma preimage_hardySymbolPhi_carlesonSquare (t : ℝ) {L : ℝ} (hL : 0 ≤ L) :
    {ω : ℝ | hardySymbolPhi (I * (ω : ℂ)) ∈ halfPlaneCarlesonSquare t L} =
      Icc (t - L) (t + L) := by
  ext ω
  simp only [hardySymbolPhi_apply, mem_ofPred_eq, mem_halfPlaneCarlesonSquare_iff, mem_Icc,
    mul_re, I_re, zero_mul, I_im, one_mul, ofReal_im, sub_zero, mul_im, ofReal_re, zero_add]
  exact ⟨fun hm ↦ ⟨hm.2.2.1, hm.2.2.2⟩, fun hm ↦ ⟨le_rfl, by linarith, hm.1, hm.2⟩⟩

private lemma integrableOn_norm_sq_hardySymbolH (s : Set ℝ) (hs : MeasurableSet s) :
    IntegrableOn (fun ω : ℝ ↦ ‖hardySymbolH (I * (ω : ℂ))‖ ^ 2) s volume :=
  integrable_norm_sq_volterraSymbolH.integrableOn.congr_fun
    (fun _ _ ↦ by simp [hardySymbolH_apply, volterraSymbolH_apply]) hs

/-- Boundary Carleson bound $\mu_H(Q_{t, L}) \le 4 \cdot (2L)$ for all Carleson squares. -/
theorem isHalfPlaneCarlesonMeasureWith_hardyMeasure :
    IsHalfPlaneCarlesonMeasureWith 4 (weightedCompMeasure hardySymbolH hardySymbolPhi) := by
  rw [isHalfPlaneCarlesonMeasureWith_iff]
  refine ⟨weightedCompMeasure_compl_closedRightHalfPlane hardySymbolH
    isHalfPlaneCompositionSymbol_hardySymbolPhi, fun t L hL ↦ ?_⟩
  rw [weightedCompMeasure_apply hardySymbolH isHalfPlaneCompositionSymbol_hardySymbolPhi
    (measurableSet_halfPlaneCarlesonSquare t L), preimage_hardySymbolPhi_carlesonSquare t hL.le]
  have hle4 : ∀ ω : ℝ, ENNReal.ofReal (‖hardySymbolH (I * (ω : ℂ))‖ ^ 2) ≤ (4 : ℝ≥0) := fun ω ↦ by
    rw [hardySymbolH_apply, norm_sq_inv_add_half_I_mul,
      show ((4 : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num]
    exact ENNReal.ofReal_le_ofReal (by
      rw [show (4 : ℝ) = (1 / 4 : ℝ)⁻¹ by norm_num]
      exact inv_anti₀ (by norm_num) (by linarith [sq_nonneg ω]))
  calc ∫⁻ ω in Icc (t - L) (t + L), ENNReal.ofReal (‖hardySymbolH (I * (ω : ℂ))‖ ^ 2)
      ≤ ∫⁻ _ in Icc (t - L) (t + L), ((4 : ℝ≥0) : ℝ≥0∞) :=
        setLIntegral_mono_ae' measurableSet_Icc (Filter.Eventually.of_forall fun ω _ ↦ hle4 ω)
    _ = ((4 : ℝ≥0) : ℝ≥0∞) * volume (Icc (t - L) (t + L)) := by rw [setLIntegral_const]
    _ = ((4 : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal (2 * L) := by rw [Real.volume_Icc]; ring_nf

/-- $\mu_H$ is a half-plane Carleson measure ($O(v - u)$ bound). -/
theorem isHalfPlaneCarlesonMeasure_hardyMeasure :
    IsHalfPlaneCarlesonMeasure (weightedCompMeasure hardySymbolH hardySymbolPhi) :=
  isHalfPlaneCarlesonMeasureWith_hardyMeasure.isHalfPlaneCarlesonMeasure

/-- Explicit $O(v - u)$ bound $\int_u^v |h_H(i\omega)|^2\,d\omega \le 4(v - u)$ for
$u \le v$. -/
theorem integral_hardySymbolH_boundary_sq_le {u v : ℝ} (huv : u ≤ v) :
    ∫ ω in Icc u v, ‖hardySymbolH (I * (ω : ℂ))‖ ^ 2 ≤ 4 * (v - u) := by
  have hconst : IntegrableOn (fun _ : ℝ ↦ (4 : ℝ)) (Icc u v) volume :=
    integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  have hmono : ∀ ω ∈ Icc u v, ‖hardySymbolH (I * (ω : ℂ))‖ ^ 2 ≤ 4 := fun ω _ ↦ by
    rw [hardySymbolH_apply, norm_sq_inv_add_half_I_mul, show (4 : ℝ) = (1 / 4 : ℝ)⁻¹ by norm_num]
    exact inv_anti₀ (by norm_num) (by linarith [sq_nonneg ω])
  calc ∫ ω in Icc u v, ‖hardySymbolH (I * (ω : ℂ))‖ ^ 2
      ≤ ∫ _ in Icc u v, (4 : ℝ) :=
        setIntegral_mono_on (integrableOn_norm_sq_hardySymbolH _ measurableSet_Icc)
          hconst measurableSet_Icc hmono
    _ = 4 * (v - u) := by
        rw [setIntegral_const, Real.volume_real_Icc_of_le huv, smul_eq_mul, mul_comm]

/-- On small centered intervals $[-L, L]$ ($0 < L \le 1/2$), $\mu_H(Q_{0, L}) \ge 2 \cdot (2L)$ and
$\int_{-L}^L |h_H(i\omega)|^2\,d\omega \ge 2 \cdot (2L)$, so $\mu_H$ is not $o(v - u)$ as
$v - u \to 0$. -/
theorem not_vanishing_hardySymbol_small_intervals {L : ℝ} (hL0 : 0 < L) (hL1 : L ≤ 1 / 2) :
    ENNReal.ofReal (2 * (2 * L)) ≤
      weightedCompMeasure hardySymbolH hardySymbolPhi (halfPlaneCarlesonSquare 0 L) ∧
      2 * (2 * L) ≤ ∫ ω in Icc (-L) L, ‖hardySymbolH (I * (ω : ℂ))‖ ^ 2 := by
  have hlow_pt : ∀ ω ∈ Icc (-L) L, (2 : ℝ) ≤ ‖hardySymbolH (I * (ω : ℂ))‖ ^ 2 := fun ω hω ↦ by
    rw [hardySymbolH_apply, norm_sq_inv_add_half_I_mul, show (2 : ℝ) = (1 / 2 : ℝ)⁻¹ by norm_num]
    refine inv_anti₀ (by positivity) ?_
    have : |ω| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hω.1], by linarith [hω.2]⟩
    nlinarith [abs_le.mp this]
  have hconst : IntegrableOn (fun _ : ℝ ↦ (2 : ℝ)) (Icc (-L) L) volume :=
    integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  refine ⟨?_, ?_⟩
  · rw [weightedCompMeasure_apply hardySymbolH isHalfPlaneCompositionSymbol_hardySymbolPhi
      (measurableSet_halfPlaneCarlesonSquare 0 L),
      preimage_hardySymbolPhi_carlesonSquare 0 hL0.le, zero_sub, zero_add]
    calc ENNReal.ofReal (2 * (2 * L))
        = ENNReal.ofReal 2 * volume (Icc (-L) L) := by
          rw [Real.volume_Icc, ← ENNReal.ofReal_mul (by norm_num)]; congr 2; ring
      _ = ∫⁻ _ in Icc (-L) L, ENNReal.ofReal 2 := by rw [setLIntegral_const]
      _ ≤ ∫⁻ ω in Icc (-L) L, ENNReal.ofReal (‖hardySymbolH (I * (ω : ℂ))‖ ^ 2) :=
          setLIntegral_mono_ae' measurableSet_Icc (Filter.Eventually.of_forall
            fun ω hω ↦ ENNReal.ofReal_le_ofReal (hlow_pt ω hω))
  · calc 2 * (2 * L)
        = ∫ _ in Icc (-L) L, (2 : ℝ) := by
          rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]; ring
      _ ≤ ∫ ω in Icc (-L) L, ‖hardySymbolH (I * (ω : ℂ))‖ ^ 2 :=
          setIntegral_mono_on hconst (integrableOn_norm_sq_hardySymbolH _ measurableSet_Icc)
            measurableSet_Icc hlow_pt

/-- $\mu_H$ is not a vanishing half-plane Carleson measure. -/
theorem not_isVanishingHalfPlaneCarlesonMeasure_hardyMeasure :
    ¬ IsVanishingHalfPlaneCarlesonMeasure (weightedCompMeasure hardySymbolH hardySymbolPhi) := by
  intro hvan
  obtain ⟨r, ⟨hr0, _⟩, hbound⟩ := (isVanishingHalfPlaneCarlesonMeasure_iff.mp hvan).2 1 one_pos
  let L : ℝ := min (r / 2) (1 / 2)
  have hL0 : 0 < L := by positivity
  have hLr : L < r := (min_le_left _ _).trans_lt (by linarith)
  have hL1 : L ≤ 1 / 2 := min_le_right _ _
  have hreg : (L : ℂ) + I * ((0 : ℝ) : ℂ) ∈ vanishingCarlesonRegion r := by
    rw [mem_vanishingCarlesonRegion_iff]
    exact ⟨by simp [mem_openRightHalfPlane_iff, hL0], Or.inl (by simp [hLr])⟩
  have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
    ((not_vanishing_hardySymbol_small_intervals hL0 hL1).1.trans (hbound 0 hL0 hreg))
  linarith

/-- **Hardy non-compactness**: the Hardy operator $H$ is bounded yet not compact on $L^2(0, 1)$,
via the non-vanishing Carleson measure $\mu_H$. -/
theorem not_isCompactOperator_hardyOp : ¬ IsCompactOperator hardyOp := by
  rw [isCompactOperator_monomialOperator_iff
    isMonomialOperator_hardyOp isMonomialSymbolPair_hardyOp]
  exact not_isVanishingHalfPlaneCarlesonMeasure_hardyMeasure

/-- Consistency with Agler–McCarthy diagonal non-compactness
(`IsMonomialOperator.eq_zero_of_id_of_isCompactOperator`): $H$ cannot be compact because $H$ is a
nonzero diagonal monomial operator. -/
theorem not_isCompactOperator_hardyOp_of_diagonal : ¬ IsCompactOperator hardyOp := fun hcomp ↦
  hardyOp_ne_zero (isMonomialOperator_hardyOp.eq_zero_of_id_of_isCompactOperator hcomp)

end Papers.arxiv_2212_02172

end
