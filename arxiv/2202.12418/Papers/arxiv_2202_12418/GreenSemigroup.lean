module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Natalia Zorii, "On the role of the point at
   infinity in Deny's principle of positivity of mass for Riesz potentials",
   arXiv:2202.12418 (v1), https://arxiv.org/abs/2202.12418. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.JumpDirichletHeatKernel.IsotropicStableKernel
public import Papers.arxiv_2202_12418.RieszMeasures

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Isotropic Stable Semigroup and Green-Kernel Potential Theory

This module develops the Green-kernel and semigroup potential theory for the $\alpha$-Riesz kernel
$\kappa_\alpha(x, y) = \|x - y\|^{\alpha - n}$ ($0 < \alpha \le 2$, $\alpha < n$) on
$\mathbb{R}^n$ (`EuclideanSpace ℝ (Fin n)`) in Lean with standard axioms:
1. **Green-kernel integral identity**: exact time integration of the whole-space isotropic
   $\alpha$-stable transition density `ProbabilityTheory.isotropicStableKernel` over $(0, \infty)$,
   yielding `rieszGreenConst n α` times `rieszKernel n α x y` both on and off the diagonal.
2. **Stable semigroup operator $P_t$ (`stableSemigroupOp`)**: conservativeness, monotonicity,
   additivity, Chapman–Kolmogorov semigroup composition, tail-integral representation of
   $P_t(\kappa_\alpha \mu)$, finiteness and decay as $t \to \infty$ for $\mu \in \mathfrak{M}^+$,
   and recovery $\sup_{t > 0} P_t w = w$ for lower semicontinuous excessive functions.

## Main declarations
* `Papers.arxiv_2202_12418.rieszGreenConst`,
  `Papers.arxiv_2202_12418.rieszGreenConst_pos`,
  `Papers.arxiv_2202_12418.lintegral_isotropicStableKernel_Ioi_eq`
* `Papers.arxiv_2202_12418.stableSemigroupOp`,
  `Papers.arxiv_2202_12418.stableSemigroupOp_rieszPotential_eq_tail`,
  `Papers.arxiv_2202_12418.tendsto_stableSemigroupOp_rieszPotential_atTop`,
  `Papers.arxiv_2202_12418.iSup_stableSemigroupOp_of_lowerSemicontinuous`

## Source correspondence
* Section 2, Theorem `\label{3.9}`: Green-kernel and semigroup infrastructure supporting
  Hunt's representation and monotone net convergence of Riesz potentials.

## Formalization Notes
None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2202_12418

open Filter Function MeasureTheory Metric ProbabilityTheory Set Topology
  CompactlySupportedContinuousMap
open scoped ENNReal NNReal CompactlySupported

/-! ### 1. Green-kernel integral identity for the isotropic stable transition density -/

/-- Normalization constant $c_{n, \alpha} > 0$ relating the time integral of
`ProbabilityTheory.isotropicStableKernel n α` on $(0, \infty)$ to the unnormalized Riesz kernel
$\kappa_\alpha(x, y) = \|x - y\|^{\alpha - n}$. -/
def rieszGreenConst (n : ℕ) (α : ℝ) : ℝ :=
  if α = 2 then
    2⁻¹ * Real.pi ^ (-(n : ℝ) / 2) * Real.Gamma (((n : ℝ) - 2) / 2)
  else
    (∫ s in Ioi (0 : ℝ), s ^ (-α / 2) * stableSubDensity α 1 s) *
      (α / 2) * 4 ^ (-α / 2) * Real.pi ^ (-(n : ℝ) / 2) * Real.Gamma (((n : ℝ) - α) / 2)

theorem rieszGreenConst_def (n : ℕ) (α : ℝ) :
    rieszGreenConst n α =
      if α = 2 then
        2⁻¹ * Real.pi ^ (-(n : ℝ) / 2) * Real.Gamma (((n : ℝ) - 2) / 2)
      else
        (∫ s in Ioi (0 : ℝ), s ^ (-α / 2) * stableSubDensity α 1 s) *
          (α / 2) * 4 ^ (-α / 2) * Real.pi ^ (-(n : ℝ) / 2) *
          Real.Gamma (((n : ℝ) - α) / 2) := rfl

private theorem integrableOn_rpow_neg_half_mul_stableSubDensity {α : ℝ}
    (hα0 : 0 < α) (hα2 : α < 2) :
    IntegrableOn (fun s : ℝ ↦ s ^ (-α / 2) * stableSubDensity α 1 s) (Ioi 0) volume := by
  simpa [neg_div] using integrableOn_rpow_neg_mul_stableSubDensity hα0 hα2 one_pos (half_pos hα0)

private theorem integral_rpow_neg_half_mul_stableSubDensity_pos {α : ℝ}
    (hα0 : 0 < α) (hα2 : α < 2) :
    0 < ∫ s in Ioi (0 : ℝ), s ^ (-α / 2) * stableSubDensity α 1 s := by
  rw [integral_pos_iff_support_of_nonneg_ae
    (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs ↦
      mul_nonneg (Real.rpow_nonneg hs.le _) (stableSubDensity_nonneg α 1 s))
    (integrableOn_rpow_neg_half_mul_stableSubDensity hα0 hα2)]
  have hvol : (0 : ℝ≥0∞) < volume.restrict (Ioi (0 : ℝ)) (Ioi 0) := by
    rw [Measure.restrict_apply_self]; simp
  exact hvol.trans_le (measure_mono fun s hs ↦ (mul_pos (Real.rpow_pos_of_pos hs _)
    ((stableSubDensity_pos_iff hα0 hα2 one_pos).mpr hs)).ne')

/-- Positivity of the Green normalization constant $c_{n, \alpha}$ for $0 < \alpha \le 2$ and
$\alpha < n$. -/
theorem rieszGreenConst_pos {n : ℕ} {α : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2) (hαn : α < (n : ℝ)) :
    0 < rieszGreenConst n α := by
  rcases hα2.eq_or_lt with rfl | hαlt
  · simp only [rieszGreenConst, ↓reduceIte]
    have := Real.Gamma_pos_of_pos (show 0 < ((n : ℝ) - 2) / 2 by linarith); positivity
  · simp only [rieszGreenConst, hαlt.ne, ↓reduceIte]
    have := integral_rpow_neg_half_mul_stableSubDensity_pos hα0 hαlt
    have := Real.Gamma_pos_of_pos (show 0 < ((n : ℝ) - α) / 2 by linarith); positivity

theorem measurable_gaussianWholeSpaceKernel_time {n : ℕ}
    (x y : EuclideanSpace ℝ (Fin n)) :
    Measurable (fun u : ℝ ↦ gaussianWholeSpaceKernel u x y) := by
  refine Measurable.ite measurableSet_Ioi ?_ measurable_const
  simp_rw [TauCeti.heatKernel_apply]
  exact ((measurable_const.mul (measurable_id.div_const 2)).pow_const _).mul
    (Real.measurable_exp.comp (measurable_const.div
      (measurable_const.mul (measurable_id.div_const 2))))

private theorem lintegral_rpow_Ioi_eq_top (q : ℝ) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ q) = ⊤ := by
  by_contra hne
  refine not_integrableOn_Ioi_rpow q ⟨(measurable_id.pow_const q).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  refine (lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_)
    ).trans_lt (lt_top_iff_ne_top.mpr hne)
  rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg ht.le q)]

private theorem integrableOn_rpow_mul_exp_neg_div_rpow {p β A : ℝ}
    (hp : 0 < p) (hβ : β + 1 < 0) (hA : 0 < A) :
    IntegrableOn (fun t : ℝ ↦ t ^ β * Real.exp (-A * t ^ (-p))) (Ioi 0) volume := by
  have hq : -1 < -(β + 1) / p - 1 := by
    have := div_pos (show 0 < -(β + 1) by linarith) hp; linarith
  have h1 := (integrableOn_Ioi_comp_mul_left_iff
    (fun w : ℝ ↦ w ^ (-(β + 1) / p - 1) * Real.exp (-w ^ (1 : ℝ))) 0 hA).mpr
    (by simpa using integrableOn_rpow_mul_exp_neg_rpow (p := 1) (s := -(β + 1) / p - 1) hq one_pos)
  have hbase : IntegrableOn
      (fun u : ℝ ↦ u ^ (-(β + 1) / p - 1) * Real.exp (-A * u ^ (1 : ℝ))) (Ioi 0) volume := by
    refine IntegrableOn.congr_fun (h1.const_mul ((A ^ (-(β + 1) / p - 1))⁻¹))
      (fun u (hu : 0 < u) ↦ ?_) measurableSet_Ioi
    have hAne : A ^ (-(β + 1) / p - 1) ≠ 0 := (Real.rpow_pos_of_pos hA _).ne'
    rw [Real.mul_rpow hA.le hu.le, show -(A * u) ^ (1 : ℝ) = -A * u ^ (1 : ℝ) by
      simp [Real.rpow_one, neg_mul]]
    field_simp [hAne]
  refine ((integrableOn_Ioi_comp_rpow_iff' _ (neg_ne_zero.mpr hp.ne')).mpr hbase).congr_fun
    (fun t (ht : 0 < t) ↦ ?_) measurableSet_Ioi
  dsimp only [smul_eq_mul]
  rw [Real.rpow_one, ← mul_assoc, ← Real.rpow_mul ht.le, ← Real.rpow_add ht]
  congr 2; field_simp [hp.ne']; ring

private theorem integral_rpow_mul_exp_neg_div_rpow {p β A : ℝ}
    (hp : 0 < p) (hβ : β + 1 < 0) (hA : 0 < A) :
    ∫ t in Ioi (0 : ℝ), t ^ β * Real.exp (-A * t ^ (-p)) =
      p⁻¹ * A ^ ((β + 1) / p) * Real.Gamma (-(β + 1) / p) := by
  let q : ℝ := -(β + 1) / p - 1
  have hq : -1 < q := by
    dsimp only [q]; have := div_pos (show 0 < -(β + 1) by linarith) hp; linarith
  have hsub := integral_comp_rpow_Ioi
    (fun u : ℝ ↦ u ^ q * Real.exp (-A * u ^ (1 : ℝ))) (neg_ne_zero.mpr hp.ne')
  simp only [abs_neg, abs_of_pos hp, smul_eq_mul] at hsub
  have hlhs : ∫ t in Ioi (0 : ℝ),
      (p * t ^ (-p - 1)) * ((t ^ (-p)) ^ q * Real.exp (-A * (t ^ (-p)) ^ (1 : ℝ))) =
      p * ∫ t in Ioi (0 : ℝ), t ^ β * Real.exp (-A * t ^ (-p)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    dsimp only [q]
    rw [Real.rpow_one, mul_assoc p, ← mul_assoc (t ^ (-p - 1)), ← Real.rpow_mul ht.le,
      ← Real.rpow_add ht]
    congr 2; field_simp [hp.ne']; ring_nf
  rw [hlhs, integral_rpow_mul_exp_neg_mul_rpow one_pos hq hA,
    show (q + 1) / 1 = -(β + 1) / p by dsimp only [q]; ring,
    show -(q + 1) / 1 = (β + 1) / p by dsimp only [q]; ring, div_one, mul_one] at hsub
  calc ∫ t in Ioi (0 : ℝ), t ^ β * Real.exp (-A * t ^ (-p))
      = p⁻¹ * (p * ∫ t in Ioi (0 : ℝ), t ^ β * Real.exp (-A * t ^ (-p))) := by field_simp [hp.ne']
    _ = p⁻¹ * A ^ ((β + 1) / p) * Real.Gamma (-(β + 1) / p) := by rw [hsub]; ring

private theorem ofReal_isotropicStableKernel_eq_lintegral_scaled {n : ℕ} {α t : ℝ}
    (hα0 : 0 < α) (hαlt : α < 2) (hαn : α < (n : ℝ)) (ht : 0 < t)
    (x y : EuclideanSpace ℝ (Fin n)) :
    ENNReal.ofReal (isotropicStableKernel n α t x y) =
      ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal
        (gaussianWholeSpaceKernel (2 * t ^ (2 / α) * s) x y * stableSubDensity α 1 s) := by
  rw [isotropicStableKernel_eq_scaled_integral hα0 hαlt ht x y]
  have hm : Measurable (fun s : ℝ ↦
      gaussianWholeSpaceKernel (d := n) (2 * t ^ (2 / α) * s) x y * stableSubDensity α 1 s) :=
    ((measurable_gaussianWholeSpaceKernel_time x y).comp
      (measurable_const.mul measurable_id)).mul (measurable_stableSubDensity α 1)
  have hint : IntegrableOn (fun s : ℝ ↦
      gaussianWholeSpaceKernel (d := n) (2 * t ^ (2 / α) * s) x y * stableSubDensity α 1 s)
      (Ioi 0) volume := by
    refine ((integrableOn_rpow_neg_mul_stableSubDensity hα0 hαlt one_pos
        (show (0 : ℝ) < (n : ℝ) / 2 by linarith)).const_mul
        ((4 * Real.pi * t ^ (2 / α)) ^ (-(n : ℝ) / 2))).mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
    have hscale : 0 < t ^ (2 / α) := Real.rpow_pos_of_pos ht _
    rw [Real.norm_of_nonneg (mul_nonneg (gaussianWholeSpaceKernel_nonneg _ _ _)
      (stableSubDensity_nonneg α 1 s)), ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ((gaussianWholeSpaceKernel_le_onDiag _ x y).trans_eq ?_)
      (stableSubDensity_nonneg α 1 s)
    rw [gaussianWholeSpaceKernel_of_pos (by positivity), sub_self, TauCeti.heatKernel_apply,
      finrank_euclideanSpace_fin]
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      neg_zero, zero_div, Real.exp_zero, mul_one]
    rw [show 4 * Real.pi * (2 * t ^ (2 / α) * s / 2) = (4 * Real.pi * t ^ (2 / α)) * s by ring,
      Real.mul_rpow (by positivity) hs.le, neg_div]
  exact ofReal_integral_eq_lintegral_ofReal hint
    (ae_restrict_of_forall_mem measurableSet_Ioi fun s _ ↦
      mul_nonneg (gaussianWholeSpaceKernel_nonneg _ _ _) (stableSubDensity_nonneg α 1 s))

/-- **Green-kernel integral identity**: for $0 < \alpha \le 2$ and $\alpha < n$, the time integral
of `ProbabilityTheory.isotropicStableKernel n α t x y` over $t \in (0, \infty)$ equals
$c_{n, \alpha}\,\kappa_\alpha(x, y)$ for all $x, y \in \mathbb{R}^n$ (including $x = y$, where both
sides equal $\infty$). -/
theorem lintegral_isotropicStableKernel_Ioi_eq {n : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) (hαn : α < (n : ℝ))
    (x y : EuclideanSpace ℝ (Fin n)) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (isotropicStableKernel n α t x y) =
      ENNReal.ofReal (rieszGreenConst n α) * rieszKernel n α x y := by
  have hcpos : 0 < rieszGreenConst n α := rieszGreenConst_pos hα0 hα2 hαn
  have hmeas_sub : ∀ a b : EuclideanSpace ℝ (Fin n), Measurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal
      (gaussianWholeSpaceKernel (d := n) (2 * p.1 ^ (2 / α) * p.2) a b *
        stableSubDensity α 1 p.2)) := fun a b ↦
    (((measurable_gaussianWholeSpaceKernel_time a b).comp
      ((measurable_const.mul (measurable_fst.pow_const (2 / α))).mul measurable_snd)).mul
      ((measurable_stableSubDensity α 1).comp measurable_snd)).ennreal_ofReal
  rcases eq_or_ne x y with rfl | hxy
  · rw [rieszKernel_diag_eq_top hαn, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hcpos).ne']
    rcases hα2.eq_or_lt with rfl | hαlt
    · simp only [isotropicStableKernel_two]
      have hcongr : ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (gaussianWholeSpaceKernel t x x) =
          ENNReal.ofReal ((2 * Real.pi) ^ (-(n : ℝ) / 2)) *
            ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (-(n : ℝ) / 2)) := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
        rw [gaussianWholeSpaceKernel_of_pos ht, sub_self, TauCeti.heatKernel_apply,
          finrank_euclideanSpace_fin]
        simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero,
          zero_div, Real.exp_zero, mul_one]
        rw [show 4 * Real.pi * (t / 2) = (2 * Real.pi) * t by ring,
          Real.mul_rpow (by positivity) ht.le, ENNReal.ofReal_mul (by positivity)]
      rw [hcongr, lintegral_rpow_Ioi_eq_top,
        ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne']
    · rw [setLIntegral_congr_fun measurableSet_Ioi
          (fun t ht ↦ ofReal_isotropicStableKernel_eq_lintegral_scaled hα0 hαlt hαn ht x x),
        lintegral_lintegral_swap (hmeas_sub x x).aemeasurable]
      have hinner_top : ∀ s ∈ Ioi (0 : ℝ),
          ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal
            (gaussianWholeSpaceKernel (d := n) (2 * t ^ (2 / α) * s) x x *
              stableSubDensity α 1 s) = ⊤ := fun s (hs : 0 < s) ↦ by
        have hs_pos : 0 < stableSubDensity α 1 s :=
          (stableSubDensity_pos_iff hα0 hαlt one_pos).mpr hs
        have hfac : ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal
              (gaussianWholeSpaceKernel (d := n) (2 * t ^ (2 / α) * s) x x *
                stableSubDensity α 1 s) =
            ENNReal.ofReal ((4 * Real.pi * s) ^ (-(n : ℝ) / 2) * stableSubDensity α 1 s) *
              ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (-(n : ℝ) / α)) := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
          have hscale : 0 < t ^ (2 / α) := Real.rpow_pos_of_pos ht _
          rw [gaussianWholeSpaceKernel_of_pos (by positivity), sub_self,
            TauCeti.heatKernel_apply, finrank_euclideanSpace_fin]
          simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero,
            zero_div, Real.exp_zero, mul_one]
          rw [show 4 * Real.pi * (2 * t ^ (2 / α) * s / 2) =
              (4 * Real.pi * s) * t ^ (2 / α) by ring,
            Real.mul_rpow (by positivity) hscale.le, ← Real.rpow_mul ht.le,
            show (2 / α) * (-(n : ℝ) / 2) = -(n : ℝ) / α by field_simp [hα0.ne'],
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
        rw [hfac, lintegral_rpow_Ioi_eq_top,
          ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne']
      rw [setLIntegral_congr_fun measurableSet_Ioi hinner_top, lintegral_const,
        Measure.restrict_apply_univ]; simp
  · have hR : 0 < ‖x - y‖ := norm_sub_pos_iff.mpr hxy
    rw [rieszKernel_of_ne hxy, ← ENNReal.ofReal_mul hcpos.le]
    rcases hα2.eq_or_lt with rfl | hαlt
    · simp only [isotropicStableKernel_two, rieszGreenConst, ↓reduceIte]
      set A : ℝ := ‖x - y‖ ^ 2 / 2
      have hA : 0 < A := by positivity
      have hβ : -(n : ℝ) / 2 + 1 < 0 := by linarith
      have hpt : ∀ t : ℝ, 0 < t → gaussianWholeSpaceKernel t x y =
          (2 * Real.pi) ^ (-(n : ℝ) / 2) * (t ^ (-(n : ℝ) / 2) * Real.exp (-A * t ^ (-(1 : ℝ)))) :=
        fun t ht ↦ by
          rw [gaussianWholeSpaceKernel_of_pos ht, TauCeti.heatKernel_apply,
            finrank_euclideanSpace_fin, show 4 * Real.pi * (t / 2) = (2 * Real.pi) * t by ring,
            show 4 * (t / 2) = 2 * t by ring, Real.mul_rpow (by positivity) ht.le, mul_assoc]
          congr 2; rw [Real.rpow_neg_one]; dsimp only [A]; field_simp [ht.ne']
      have hint : IntegrableOn (fun t : ℝ ↦ gaussianWholeSpaceKernel t x y) (Ioi 0) volume :=
        IntegrableOn.congr_fun ((integrableOn_rpow_mul_exp_neg_div_rpow one_pos hβ hA).const_mul _)
          (fun t ht ↦ (hpt t ht).symm) measurableSet_Ioi
      rw [← ofReal_integral_eq_lintegral_ofReal hint
        (ae_restrict_of_forall_mem measurableSet_Ioi fun t _ ↦
          gaussianWholeSpaceKernel_nonneg t x y)]
      congr 1
      rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_const_mul,
        integral_rpow_mul_exp_neg_div_rpow one_pos hβ hA]
      have hexpA : A ^ ((-(n : ℝ) / 2 + 1) / 1) =
          2 ^ ((n : ℝ) / 2 - 1) * ‖x - y‖ ^ (2 - (n : ℝ)) := by
        dsimp only [A]
        rw [div_one, div_eq_mul_inv, Real.mul_rpow (by positivity) (by norm_num),
          ← Real.rpow_natCast ‖x - y‖ 2, ← Real.rpow_mul hR.le, Real.inv_rpow (by norm_num),
          ← Real.rpow_neg (by norm_num)]; push_cast; ring_nf
      have h2pow : (2 : ℝ) ^ (-(n : ℝ) / 2) * (2 : ℝ) ^ ((n : ℝ) / 2 - 1) = 2⁻¹ := by
        rw [← Real.rpow_add two_pos, show -(n : ℝ) / 2 + ((n : ℝ) / 2 - 1) = -1 by ring,
          Real.rpow_neg_one]
      rw [hexpA, Real.mul_rpow two_pos.le Real.pi_pos.le,
        show -(-(n : ℝ) / 2 + 1) / 1 = ((n : ℝ) - 2) / 2 by ring, inv_one, one_mul]
      calc 2 ^ (-(n : ℝ) / 2) * Real.pi ^ (-(n : ℝ) / 2) *
              (2 ^ ((n : ℝ) / 2 - 1) * ‖x - y‖ ^ (2 - (n : ℝ)) *
                Real.Gamma (((n : ℝ) - 2) / 2))
          = (2 ^ (-(n : ℝ) / 2) * 2 ^ ((n : ℝ) / 2 - 1)) * Real.pi ^ (-(n : ℝ) / 2) *
              Real.Gamma (((n : ℝ) - 2) / 2) * ‖x - y‖ ^ (2 - (n : ℝ)) := by ring
        _ = 2⁻¹ * Real.pi ^ (-(n : ℝ) / 2) * Real.Gamma (((n : ℝ) - 2) / 2) *
              ‖x - y‖ ^ (2 - (n : ℝ)) := by rw [h2pow]
    · simp only [rieszGreenConst, hαlt.ne, ↓reduceIte]
      rw [setLIntegral_congr_fun measurableSet_Ioi
          (fun t ht ↦ ofReal_isotropicStableKernel_eq_lintegral_scaled hα0 hαlt hαn ht x y),
        lintegral_lintegral_swap (hmeas_sub x y).aemeasurable]
      have hinner : ∀ s ∈ Ioi (0 : ℝ),
          ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal
            (gaussianWholeSpaceKernel (d := n) (2 * t ^ (2 / α) * s) x y *
              stableSubDensity α 1 s) =
          ENNReal.ofReal ((s ^ (-α / 2) * stableSubDensity α 1 s) *
            ((α / 2) * 4 ^ (-α / 2) * Real.pi ^ (-(n : ℝ) / 2) *
              Real.Gamma (((n : ℝ) - α) / 2) * ‖x - y‖ ^ (α - (n : ℝ)))) := by
        intro s (hs : 0 < s)
        set A : ℝ := ‖x - y‖ ^ 2 / (4 * s)
        have hA : 0 < A := by positivity
        have hp : 0 < 2 / α := by positivity
        have hβ : -(n : ℝ) / α + 1 < 0 := by
          have := (div_lt_iff₀ hα0).mpr (show -(n : ℝ) < -1 * α by linarith); linarith
        have hpt : ∀ t : ℝ, 0 < t →
            gaussianWholeSpaceKernel (d := n) (2 * t ^ (2 / α) * s) x y *
              stableSubDensity α 1 s =
            ((4 * Real.pi * s) ^ (-(n : ℝ) / 2) * stableSubDensity α 1 s) *
              (t ^ (-(n : ℝ) / α) * Real.exp (-A * t ^ (-(2 / α)))) := fun t ht ↦ by
          have hscale : 0 < t ^ (2 / α) := Real.rpow_pos_of_pos ht _
          rw [gaussianWholeSpaceKernel_of_pos (by positivity), TauCeti.heatKernel_apply,
            finrank_euclideanSpace_fin,
            show 4 * Real.pi * (2 * t ^ (2 / α) * s / 2) = (4 * Real.pi * s) * t ^ (2 / α) by ring,
            Real.mul_rpow (by positivity) hscale.le, ← Real.rpow_mul ht.le,
            show (2 / α) * (-(n : ℝ) / 2) = -(n : ℝ) / α by field_simp [hα0.ne']]
          have hexp_eq : -‖x - y‖ ^ 2 / (4 * (2 * t ^ (2 / α) * s / 2)) =
              -A * t ^ (-(2 / α)) := by
            have hpow2 : (t ^ (2 / α))⁻¹ = t ^ (-(2 / α)) := (Real.rpow_neg ht.le (2 / α)).symm
            rw [← hpow2]; dsimp only [A]; field_simp [hs.ne', hscale.ne']
          rw [hexp_eq]; ring
        have hint_t : IntegrableOn (fun t : ℝ ↦
            gaussianWholeSpaceKernel (d := n) (2 * t ^ (2 / α) * s) x y *
              stableSubDensity α 1 s) (Ioi 0) volume :=
          IntegrableOn.congr_fun ((integrableOn_rpow_mul_exp_neg_div_rpow hp hβ hA).const_mul _)
            (fun t ht ↦ (hpt t ht).symm) measurableSet_Ioi
        rw [← ofReal_integral_eq_lintegral_ofReal hint_t
          (ae_restrict_of_forall_mem measurableSet_Ioi fun t _ ↦
            mul_nonneg (gaussianWholeSpaceKernel_nonneg _ _ _) (stableSubDensity_nonneg α 1 s))]
        congr 1
        rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_const_mul,
          integral_rpow_mul_exp_neg_div_rpow hp hβ hA,
          show (-(n : ℝ) / α + 1) / (2 / α) = (α - (n : ℝ)) / 2 by field_simp [hα0.ne']; ring,
          show -(-(n : ℝ) / α + 1) / (2 / α) = ((n : ℝ) - α) / 2 by field_simp [hα0.ne']; ring,
          inv_div 2 α]
        have hexpA : A ^ ((α - (n : ℝ)) / 2) =
            (4 * s) ^ (((n : ℝ) - α) / 2) * ‖x - y‖ ^ (α - (n : ℝ)) := by
          dsimp only [A]
          rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity),
            ← Real.rpow_natCast ‖x - y‖ 2, ← Real.rpow_mul hR.le,
            Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)]; push_cast
          rw [show (2 : ℝ) * ((α - (n : ℝ)) / 2) = α - (n : ℝ) by ring,
            show -((α - (n : ℝ)) / 2) = ((n : ℝ) - α) / 2 by ring, mul_comm]
        have h4pis : (4 * Real.pi * s) ^ (-(n : ℝ) / 2) * (4 * s) ^ (((n : ℝ) - α) / 2) =
            Real.pi ^ (-(n : ℝ) / 2) * 4 ^ (-α / 2) * s ^ (-α / 2) := by
          rw [show 4 * Real.pi * s = Real.pi * (4 * s) by ring,
            Real.mul_rpow Real.pi_pos.le (by positivity), mul_assoc,
            ← Real.rpow_add (by positivity),
            show -(n : ℝ) / 2 + ((n : ℝ) - α) / 2 = -α / 2 by ring,
            Real.mul_rpow (by norm_num) hs.le, mul_assoc]
        rw [hexpA]
        calc (4 * Real.pi * s) ^ (-(n : ℝ) / 2) * stableSubDensity α 1 s *
                (α / 2 * ((4 * s) ^ (((n : ℝ) - α) / 2) * ‖x - y‖ ^ (α - (n : ℝ))) *
                  Real.Gamma (((n : ℝ) - α) / 2))
            = ((4 * Real.pi * s) ^ (-(n : ℝ) / 2) * (4 * s) ^ (((n : ℝ) - α) / 2)) *
                stableSubDensity α 1 s * (α / 2) * Real.Gamma (((n : ℝ) - α) / 2) *
                ‖x - y‖ ^ (α - (n : ℝ)) := by ring
          _ = (s ^ (-α / 2) * stableSubDensity α 1 s) *
                ((α / 2) * 4 ^ (-α / 2) * Real.pi ^ (-(n : ℝ) / 2) *
                  Real.Gamma (((n : ℝ) - α) / 2) * ‖x - y‖ ^ (α - (n : ℝ))) := by rw [h4pis]; ring
      rw [setLIntegral_congr_fun measurableSet_Ioi hinner]
      have hint_s := (integrableOn_rpow_neg_half_mul_stableSubDensity hα0 hαlt).mul_const
        ((α / 2) * 4 ^ (-α / 2) * Real.pi ^ (-(n : ℝ) / 2) *
          Real.Gamma (((n : ℝ) - α) / 2) * ‖x - y‖ ^ (α - (n : ℝ)))
      rw [← ofReal_integral_eq_lintegral_ofReal hint_s
        (ae_restrict_of_forall_mem measurableSet_Ioi fun s (hs : 0 < s) ↦
          mul_nonneg (mul_nonneg (Real.rpow_nonneg hs.le _) (stableSubDensity_nonneg α 1 s))
            (by positivity)),
        integral_mul_const]
      congr 1; ring

/-! ### 2. Stable semigroup operator `stableSemigroupOp` and excessive properties -/

theorem isotropicStableKernel_scale {n : ℕ} {α t : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) (ht : 0 < t) (x y : EuclideanSpace ℝ (Fin n)) :
    isotropicStableKernel n α t x y =
      t ^ (-(n : ℝ) / α) *
        isotropicStableKernel n α 1 (t ^ (-1 / α) • x) (t ^ (-1 / α) • y) := by
  rcases hα2.eq_or_lt with rfl | hαlt
  · simp only [isotropicStableKernel_two]
    rw [gaussianWholeSpaceKernel_of_pos ht, gaussianWholeSpaceKernel_of_pos one_pos,
      TauCeti.heatKernel_apply, TauCeti.heatKernel_apply, finrank_euclideanSpace_fin,
      ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos ht _),
      mul_pow, ← Real.rpow_natCast (t ^ (-1 / 2)) 2, ← Real.rpow_mul ht.le,
      show (-1 / (2 : ℝ)) * (2 : ℕ) = -1 by push_cast; ring, Real.rpow_neg_one,
      show 4 * Real.pi * (t / 2) = t * (4 * Real.pi * (1 / 2)) by ring,
      Real.mul_rpow ht.le (by positivity),
      show -(t⁻¹ * ‖x - y‖ ^ 2) / (4 * (1 / 2)) = -‖x - y‖ ^ 2 / (4 * (t / 2)) by
        field_simp [ht.ne']]
    ring
  · rw [isotropicStableKernel_eq_scaled_integral hα0 hαlt ht x y,
      isotropicStableKernel_of_lt_two hαlt one_pos, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
    have hscale : 0 < t ^ (2 / α) := Real.rpow_pos_of_pos ht _
    have hnorm : ‖t ^ (-1 / α) • x - t ^ (-1 / α) • y‖ ^ 2 = (t ^ (2 / α))⁻¹ * ‖x - y‖ ^ 2 := by
      rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos ht _),
        mul_pow, ← Real.rpow_natCast (t ^ (-1 / α)) 2, ← Real.rpow_mul ht.le, ← Real.rpow_neg ht.le]
      congr 2; push_cast; ring
    rw [gaussianWholeSpaceKernel_of_pos (by positivity),
      gaussianWholeSpaceKernel_of_pos (by positivity),
      TauCeti.heatKernel_apply, TauCeti.heatKernel_apply, finrank_euclideanSpace_fin,
      show 4 * Real.pi * (2 * t ^ (2 / α) * s / 2) = t ^ (2 / α) * (4 * Real.pi * (2 * s / 2))
        by ring,
      Real.mul_rpow hscale.le (by positivity), ← Real.rpow_mul ht.le,
      show (2 / α) * (-(n : ℝ) / 2) = -(n : ℝ) / α by field_simp [hα0.ne'], hnorm,
      show -((t ^ (2 / α))⁻¹ * ‖x - y‖ ^ 2) / (4 * (2 * s / 2)) =
        -‖x - y‖ ^ 2 / (4 * (2 * t ^ (2 / α) * s / 2)) by field_simp [hs.ne', hscale.ne']]
    ring

private theorem isotropicStableKernel_le_const_mul_rpow {n : ℕ} {α r : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) (hr : 0 < r) (x y : EuclideanSpace ℝ (Fin n)) :
    isotropicStableKernel n α r x y ≤ isotropicStableKernel n α 1 0 0 * r ^ (-(n : ℝ) / α) :=
  (isotropicStableKernel_le_onDiag hα0 hα2 r x y).trans_eq <| by
    rw [isotropicStableKernel_scale hα0 hα2 hr 0 0, smul_zero, mul_comm]

theorem measurable_isotropicStableKernel_right {n : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    Measurable (fun z ↦ isotropicStableKernel n α t x z) :=
  (measurable_isotropicStableKernel hα0 hα2).comp
    (measurable_const.prodMk (measurable_const.prodMk measurable_id))

private theorem measurable_isotropicStableKernel_left {n : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) (t : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    Measurable (fun x ↦ isotropicStableKernel n α t x y) :=
  (measurable_isotropicStableKernel hα0 hα2).comp
    (measurable_const.prodMk (measurable_id.prodMk measurable_const))

/-- The isotropic $\alpha$-stable Markov semigroup operator
$P_t u(x) = \int_{\mathbb{R}^n} p_\alpha(t, x, z)\,u(z)\,dz$ acting on nonnegative extended-real
functions $u : \mathbb{R}^n \to [0, \infty]$. -/
def stableSemigroupOp (n : ℕ) (α t : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ≥0∞ :=
  ∫⁻ z, ENNReal.ofReal (isotropicStableKernel n α t x z) * u z ∂volume

theorem stableSemigroupOp_def (n : ℕ) (α t : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (x : EuclideanSpace ℝ (Fin n)) :
    stableSemigroupOp n α t u x =
      ∫⁻ z, ENNReal.ofReal (isotropicStableKernel n α t x z) * u z ∂volume := rfl

@[simp, grind =]
theorem stableSemigroupOp_zero (n : ℕ) (α t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    stableSemigroupOp n α t 0 x = 0 := by simp [stableSemigroupOp_def]

theorem measurable_stableSemigroupOp {n : ℕ} {α : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2)
    (t : ℝ) {u : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hu : Measurable u) :
    Measurable (stableSemigroupOp n α t u) :=
  ((((measurable_isotropicStableKernel hα0 hα2).comp
    (measurable_const.prodMk measurable_id)).ennreal_ofReal).mul
    (hu.comp measurable_snd)).lintegral_prod_right'

/-- Conservativeness of $P_t$: $P_t c = c$ for every constant $c \in [0, \infty]$ and $t > 0$. -/
theorem stableSemigroupOp_const {n : ℕ} {α t : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2) (ht : 0 < t)
    (c : ℝ≥0∞) (x : EuclideanSpace ℝ (Fin n)) :
    stableSemigroupOp n α t (fun _ ↦ c) x = c := by
  rw [stableSemigroupOp_def,
    lintegral_mul_const c (measurable_isotropicStableKernel_right hα0 hα2 t x).ennreal_ofReal,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_isotropicStableKernel hα0 hα2 ht x)
      (ae_of_all _ fun z ↦ isotropicStableKernel_nonneg α t x z),
    integral_isotropicStableKernel_eq_one hα0 hα2 ht x, ENNReal.ofReal_one, one_mul]

/-- Monotonicity of $P_t$: $u \le v$ pointwise implies $P_t u \le P_t v$. -/
theorem stableSemigroupOp_mono {n : ℕ} {α t : ℝ}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (huv : u ≤ v) (x : EuclideanSpace ℝ (Fin n)) :
    stableSemigroupOp n α t u x ≤ stableSemigroupOp n α t v x :=
  lintegral_mono fun z ↦ mul_le_mul_right (huv z) _

/-- Additivity of $P_t$ on measurable `[0, ∞]`-valued functions. -/
theorem stableSemigroupOp_add {n : ℕ} {α : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2) (t : ℝ)
    {u v : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hu : Measurable u) (x : EuclideanSpace ℝ (Fin n)) :
    stableSemigroupOp n α t (u + v) x =
      stableSemigroupOp n α t u x + stableSemigroupOp n α t v x := by
  simp_rw [stableSemigroupOp_def, Pi.add_apply, mul_add]
  exact lintegral_add_left
    (((measurable_isotropicStableKernel_right hα0 hα2 t x).ennreal_ofReal).mul hu) _

/-- Chapman–Kolmogorov semigroup property $P_s(P_t u) = P_{s + t} u$ for $s, t > 0$ and Borel
measurable $u : \mathbb{R}^n \to [0, \infty]$. -/
theorem stableSemigroupOp_comp {n : ℕ} {α s t : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2)
    (hs : 0 < s) (ht : 0 < t) {u : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hu : Measurable u)
    (x : EuclideanSpace ℝ (Fin n)) :
    stableSemigroupOp n α s (stableSemigroupOp n α t u) x =
      stableSemigroupOp n α (s + t) u x := by
  let E := EuclideanSpace ℝ (Fin n)
  simp_rw [stableSemigroupOp_def]
  have hpull : ∀ z : E, ENNReal.ofReal (isotropicStableKernel n α s x z) *
        (∫⁻ w, ENNReal.ofReal (isotropicStableKernel n α t z w) * u w ∂volume) =
      ∫⁻ w, ENNReal.ofReal
        (isotropicStableKernel n α s x z * isotropicStableKernel n α t z w) * u w ∂volume :=
    fun z ↦ by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact lintegral_congr fun w ↦ by
        rw [← mul_assoc, ENNReal.ofReal_mul (isotropicStableKernel_nonneg α s x z)]
  simp_rw [hpull]
  have hmeas_zw : Measurable (fun p : E × E ↦ ENNReal.ofReal
      (isotropicStableKernel n α s x p.1 * isotropicStableKernel n α t p.1 p.2) * u p.2) :=
    ((((measurable_isotropicStableKernel_right hα0 hα2 s x).comp measurable_fst).mul
      ((measurable_isotropicStableKernel hα0 hα2).comp
        (measurable_const.prodMk measurable_id))).ennreal_ofReal).mul (hu.comp measurable_snd)
  rw [lintegral_lintegral_swap hmeas_zw.aemeasurable]
  refine lintegral_congr fun w ↦ ?_
  have hm_z : Measurable (fun z : E ↦
      isotropicStableKernel n α s x z * isotropicStableKernel n α t z w) :=
    (measurable_isotropicStableKernel_right hα0 hα2 s x).mul
      (measurable_isotropicStableKernel_left hα0 hα2 t w)
  rw [lintegral_mul_const (u w) hm_z.ennreal_ofReal]
  congr 1
  have hck := chapmanKolmogorov_isotropicStableKernel hα0 hα2 hs ht x w
  have hint_prod : Integrable (fun z : E ↦
      isotropicStableKernel n α s x z * isotropicStableKernel n α t z w) :=
    Integrable.of_integral_ne_zero
      (by rw [← hck]; exact (isotropicStableKernel_pos hα0 hα2 (add_pos hs ht) x w).ne')
  rw [← ofReal_integral_eq_lintegral_ofReal hint_prod (ae_of_all _ fun z ↦
      mul_nonneg (isotropicStableKernel_nonneg α s x z) (isotropicStableKernel_nonneg α t z w)),
    ← hck]

private theorem setLIntegral_Ioi_shift (g : ℝ → ℝ≥0∞) {t : ℝ} :
    ∫⁻ s in Ioi (0 : ℝ), g (t + s) = ∫⁻ r in Ioi t, g r := by
  rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi,
    ← lintegral_add_left_eq_self (μ := volume) (fun r ↦ (Ioi t).indicator g r) t]
  refine lintegral_congr fun s ↦ ?_
  by_cases hs : 0 < s
  · simp [hs, show t < t + s by linarith]
  · simp [hs, show ¬ t < t + s by linarith]

/-- Tail-integral representation of $P_t(\kappa_\alpha \mu)$: for $t > 0$ and any s-finite Borel
measure $\mu$, $P_t(\kappa_\alpha \mu)(x) = c_{n, \alpha}^{-1} \int_{\mathbb{R}^n}
(\int_t^\infty p_\alpha(r, x, y)\,dr)\,d\mu(y)$. -/
theorem stableSemigroupOp_rieszPotential_eq_tail {n : ℕ} {α t : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) (hαn : α < (n : ℝ)) (ht : 0 < t)
    (μ : Measure (EuclideanSpace ℝ (Fin n))) [SFinite μ] (x : EuclideanSpace ℝ (Fin n)) :
    stableSemigroupOp n α t (rieszPotential n α μ) x =
      (ENNReal.ofReal (rieszGreenConst n α))⁻¹ *
        ∫⁻ y, (∫⁻ r in Ioi t, ENNReal.ofReal (isotropicStableKernel n α r x y)) ∂μ := by
  let E := EuclideanSpace ℝ (Fin n)
  let c : ℝ≥0∞ := ENNReal.ofReal (rieszGreenConst n α)
  have hc0 : c ≠ 0 := (ENNReal.ofReal_pos.mpr (rieszGreenConst_pos hα0 hα2 hαn)).ne'
  have hctop : c ≠ ⊤ := ENNReal.ofReal_ne_top
  suffices hmul : c * stableSemigroupOp n α t (rieszPotential n α μ) x =
      ∫⁻ y, (∫⁻ r in Ioi t, ENNReal.ofReal (isotropicStableKernel n α r x y)) ∂μ by
    rw [← hmul, ← mul_assoc, ENNReal.inv_mul_cancel hc0 hctop, one_mul]
  rw [stableSemigroupOp_def, ← lintegral_const_mul' _ _ hctop]
  have hstep_z : ∀ z : E,
      c * (ENNReal.ofReal (isotropicStableKernel n α t x z) * rieszPotential n α μ z) =
        ∫⁻ y, ENNReal.ofReal (isotropicStableKernel n α t x z) * (c * rieszKernel n α z y) ∂μ :=
    fun z ↦ by rw [rieszPotential_def, ← mul_assoc, mul_comm c, mul_assoc,
      ← lintegral_const_mul' _ _ hctop, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  simp_rw [hstep_z]
  have hmeas_zy : Measurable (fun p : E × E ↦
      ENNReal.ofReal (isotropicStableKernel n α t x p.1) * (c * rieszKernel n α p.1 p.2)) :=
    (((measurable_isotropicStableKernel_right hα0 hα2 t x).comp measurable_fst).ennreal_ofReal).mul
      ((measurable_rieszKernel n α).const_mul c)
  rw [lintegral_lintegral_swap hmeas_zy.aemeasurable]
  refine lintegral_congr fun y ↦ ?_
  dsimp only [c]; simp_rw [← lintegral_isotropicStableKernel_Ioi_eq hα0 hα2 hαn _ y]
  have hpull_z : ∀ z : E, ENNReal.ofReal (isotropicStableKernel n α t x z) *
        (∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (isotropicStableKernel n α s z y)) =
      ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal
        (isotropicStableKernel n α t x z * isotropicStableKernel n α s z y) := fun z ↦ by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact setLIntegral_congr_fun measurableSet_Ioi fun s _ ↦
      (ENNReal.ofReal_mul (isotropicStableKernel_nonneg α t x z)).symm
  simp_rw [hpull_z]
  have hmeas_zs : Measurable (fun p : E × ℝ ↦ ENNReal.ofReal
      (isotropicStableKernel n α t x p.1 * isotropicStableKernel n α p.2 p.1 y)) :=
    (((measurable_isotropicStableKernel_right hα0 hα2 t x).comp measurable_fst).mul
      ((measurable_isotropicStableKernel hα0 hα2).comp
        (measurable_snd.prodMk (measurable_fst.prodMk measurable_const)))).ennreal_ofReal
  rw [lintegral_lintegral_swap hmeas_zs.aemeasurable]
  have hinner_s : ∀ s ∈ Ioi (0 : ℝ),
      (∫⁻ z : E, ENNReal.ofReal
        (isotropicStableKernel n α t x z * isotropicStableKernel n α s z y)) =
      ENNReal.ofReal (isotropicStableKernel n α (t + s) x y) := fun s (hs : 0 < s) ↦ by
    have hck := chapmanKolmogorov_isotropicStableKernel hα0 hα2 ht hs x y
    have hint_prod : Integrable (fun z : E ↦
        isotropicStableKernel n α t x z * isotropicStableKernel n α s z y) :=
      Integrable.of_integral_ne_zero
        (by rw [← hck]; exact (isotropicStableKernel_pos hα0 hα2 (add_pos ht hs) x y).ne')
    rw [← ofReal_integral_eq_lintegral_ofReal hint_prod (ae_of_all _ fun z ↦
        mul_nonneg (isotropicStableKernel_nonneg α t x z) (isotropicStableKernel_nonneg α s z y)),
      ← hck]
  rw [setLIntegral_congr_fun measurableSet_Ioi hinner_s]
  exact setLIntegral_Ioi_shift (fun r ↦ ENNReal.ofReal (isotropicStableKernel n α r x y))

/-- Every Riesz potential $\kappa_\alpha \mu$ of an s-finite Borel measure is $P_t$-excessive:
$P_t(\kappa_\alpha \mu)(x) \le \kappa_\alpha \mu(x)$ for all $t \in \mathbb{R}$ and
$x \in \mathbb{R}^n$. -/
theorem stableSemigroupOp_rieszPotential_le {n : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) (hαn : α < (n : ℝ)) (t : ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin n))) [SFinite μ] (x : EuclideanSpace ℝ (Fin n)) :
    stableSemigroupOp n α t (rieszPotential n α μ) x ≤ rieszPotential n α μ x := by
  by_cases ht : 0 < t
  · rw [stableSemigroupOp_rieszPotential_eq_tail hα0 hα2 hαn ht μ x]
    let c : ℝ≥0∞ := ENNReal.ofReal (rieszGreenConst n α)
    have hc0 : c ≠ 0 := (ENNReal.ofReal_pos.mpr (rieszGreenConst_pos hα0 hα2 hαn)).ne'
    have hctop : c ≠ ⊤ := ENNReal.ofReal_ne_top
    refine (mul_le_mul_right (lintegral_mono fun y ↦ lintegral_mono_set (Ioi_subset_Ioi ht.le))
      _).trans_eq ?_
    simp_rw [lintegral_isotropicStableKernel_Ioi_eq hα0 hα2 hαn x]
    change c⁻¹ * ∫⁻ y, c * rieszKernel n α x y ∂μ = rieszPotential n α μ x
    rw [lintegral_const_mul' c _ hctop, ← mul_assoc, ENNReal.inv_mul_cancel hc0 hctop, one_mul,
      rieszPotential_def]
  · simp [stableSemigroupOp_def, isotropicStableKernel_of_nonpos α (not_lt.mp ht)]

private theorem lintegral_isotropicStableKernel_Ioi_le_const_mul_rpow {n : ℕ} {α t : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) (hαn : α < (n : ℝ)) (ht : 0 < t)
    (x y : EuclideanSpace ℝ (Fin n)) :
    ∫⁻ r in Ioi t, ENNReal.ofReal (isotropicStableKernel n α r x y) ≤
      ENNReal.ofReal (isotropicStableKernel n α 1 0 0 *
        (-t ^ (-(n : ℝ) / α + 1) / (-(n : ℝ) / α + 1))) := by
  have hexp_lt : -(n : ℝ) / α < -1 := (div_lt_iff₀ hα0).mpr (by linarith)
  refine (setLIntegral_mono' measurableSet_Ioi fun r (hr : t < r) ↦ ENNReal.ofReal_le_ofReal
    (isotropicStableKernel_le_const_mul_rpow hα0 hα2 (ht.trans hr) x y)).trans_eq ?_
  rw [← ofReal_integral_eq_lintegral_ofReal ((integrableOn_Ioi_rpow_of_lt hexp_lt ht).const_mul _)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun r (hr : t < r) ↦
      mul_nonneg (isotropicStableKernel_nonneg α 1 0 0) (Real.rpow_nonneg (ht.trans hr).le _)),
    integral_const_mul, integral_Ioi_rpow_of_lt hexp_lt ht]

/-- Pointwise finiteness of $P_t(\kappa_\alpha \mu)(x)$ at every $x \in \mathbb{R}^n$ and every
$t > 0$ for any admissible measure $\mu \in \mathfrak{M}^+$. -/
theorem stableSemigroupOp_rieszPotential_lt_top {n : ℕ} {α t : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) (hαn : α < (n : ℝ))
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hμ : IsRieszAdmissible n α μ) (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin n)) :
    stableSemigroupOp n α t (rieszPotential n α μ) x < ⊤ := by
  let E := EuclideanSpace ℝ (Fin n)
  have := hμ.isLocallyFiniteMeasure
  have hfar := (isRieszAdmissible_iff_farField_lintegral_lt_top hα0 hαn μ).mp hμ
  rw [stableSemigroupOp_rieszPotential_eq_tail hα0 hα2 hαn ht μ x]
  refine ENNReal.mul_lt_top
    (ENNReal.inv_lt_top.mpr (ENNReal.ofReal_pos.mpr (rieszGreenConst_pos hα0 hα2 hαn))) ?_
  let R : ℝ := max 1 (2 * ‖x‖)
  have hR1 : 1 ≤ R := le_max_left _ _
  have hR2 : 2 * ‖x‖ ≤ R := le_max_right _ _
  rw [← lintegral_add_compl _ (measurableSet_closedBall (x := (0 : E)) (ε := R))]
  refine ENNReal.add_lt_top.mpr ⟨?_, ?_⟩
  · refine ((lintegral_mono fun y ↦
      lintegral_isotropicStableKernel_Ioi_le_const_mul_rpow hα0 hα2 hαn ht x y).trans_eq
      (setLIntegral_const (closedBall 0 R) _)).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (isCompact_closedBall (0 : E) R).measure_lt_top)
  · let c : ℝ≥0∞ := ENNReal.ofReal (rieszGreenConst n α)
    let Cfar : ℝ≥0∞ := c * ENNReal.ofReal (2 ^ ((n : ℝ) - α))
    have hsub : (closedBall (0 : E) R)ᶜ ⊆ {y : E | 1 < ‖y‖} := fun y hy ↦
      hR1.trans_lt (by simpa [mem_closedBall_zero_iff] using hy)
    refine ((setLIntegral_mono' measurableSet_closedBall.compl fun y hy ↦ ?_).trans_eq
      (lintegral_const_mul' Cfar (fun y : E ↦ ‖y‖ₑ ^ (α - (n : ℝ)))
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top))).trans_lt
      ((mul_le_mul_right (lintegral_mono_set hsub) _).trans_lt
        (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top) hfar))
    have hyR : R < ‖y‖ := by simpa [mem_closedBall_zero_iff] using hy
    have hy_pos : 0 < ‖y‖ := (zero_lt_one.trans_le hR1).trans hyR
    have hxy_half : ‖y‖ / 2 ≤ ‖x - y‖ := by
      have := norm_sub_rev x y ▸ norm_sub_norm_le y x; linarith
    have hxy_ne : x ≠ y := fun heq ↦ by rw [heq, sub_self, norm_zero] at hxy_half; linarith
    refine (lintegral_mono_set (Ioi_subset_Ioi ht.le)).trans ?_
    rw [lintegral_isotropicStableKernel_Ioi_eq hα0 hα2 hαn x y, rieszKernel_of_ne hxy_ne]
    dsimp only [Cfar]; rw [mul_assoc]; refine mul_le_mul_right ?_ _
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_pos hy_pos, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ((Real.rpow_le_rpow_of_nonpos (half_pos hy_pos) hxy_half
      (sub_nonpos.mpr hαn.le)).trans_eq ?_)
    rw [div_eq_mul_inv, Real.mul_rpow hy_pos.le (by norm_num), Real.inv_rpow (by norm_num),
      ← Real.rpow_neg (by norm_num), neg_sub, mul_comm]

/-- Pure-potential decay at large time: for every $\mu \in \mathfrak{M}^+$ and every point
$x \in \mathbb{R}^n$, $P_t(\kappa_\alpha \mu)(x) \to 0$ as $t \to \infty$. -/
theorem tendsto_stableSemigroupOp_rieszPotential_atTop {n : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) (hαn : α < (n : ℝ))
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hμ : IsRieszAdmissible n α μ)
    (x : EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun t ↦ stableSemigroupOp n α t (rieszPotential n α μ) x) atTop (𝓝 0) := by
  let E := EuclideanSpace ℝ (Fin n)
  have := hμ.isLocallyFiniteMeasure
  let c : ℝ≥0∞ := ENNReal.ofReal (rieszGreenConst n α)
  have hc0 : c ≠ 0 := (ENNReal.ofReal_pos.mpr (rieszGreenConst_pos hα0 hα2 hαn)).ne'
  have hctop : c ≠ ⊤ := ENNReal.ofReal_ne_top
  let g : ℝ → E → ℝ≥0∞ := fun t y ↦
    ∫⁻ r in Ioi t, ENNReal.ofReal (isotropicStableKernel n α r x y)
  have hg_meas : ∀ t : ℝ, Measurable (g t) := fun t ↦
    (((measurable_isotropicStableKernel hα0 hα2).comp
      (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))).ennreal_ofReal)
      |>.lintegral_prod_left'
  have hg1_int : ∫⁻ y, g 1 y ∂μ ≠ ⊤ := by
    have hfin := stableSemigroupOp_rieszPotential_lt_top hα0 hα2 hαn hμ one_pos x
    rw [stableSemigroupOp_rieszPotential_eq_tail hα0 hα2 hαn one_pos μ x] at hfin
    intro htop; rw [htop, ENNReal.mul_top (ENNReal.inv_ne_zero.mpr hctop)] at hfin
    exact lt_irrefl ⊤ hfin
  have hg_zero : ∀ y : E, Tendsto (fun t ↦ g t y) atTop (𝓝 0) := fun y ↦ by
    have hexp_neg : 0 < -(-(n : ℝ) / α + 1) := by
      have := (div_lt_iff₀ hα0).mpr (show -(n : ℝ) < -1 * α by linarith); linarith
    have hreal : Tendsto (fun t : ℝ ↦ isotropicStableKernel n α 1 0 0 *
        (-t ^ (-(n : ℝ) / α + 1) / (-(n : ℝ) / α + 1))) atTop (𝓝 0) := by
      simpa using ((by simpa only [neg_neg] using tendsto_rpow_neg_atTop hexp_neg :
        Tendsto (fun t : ℝ ↦ t ^ (-(n : ℝ) / α + 1)) atTop (𝓝 0)).neg.div_const
          (-(n : ℝ) / α + 1)).const_mul (isotropicStableKernel n α 1 0 0)
    have henn : Tendsto (fun t : ℝ ↦ ENNReal.ofReal (isotropicStableKernel n α 1 0 0 *
        (-t ^ (-(n : ℝ) / α + 1) / (-(n : ℝ) / α + 1)))) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      exact ((ENNReal.continuous_ofReal.tendsto 0).comp hreal).congr fun _ ↦ rfl
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds henn
      (Eventually.of_forall fun _ ↦ zero_le) ?_
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with t ht
    exact lintegral_isotropicStableKernel_Ioi_le_const_mul_rpow hα0 hα2 hαn ht x y
  have hdct : Tendsto (fun t ↦ ∫⁻ y, g t y ∂μ) atTop (𝓝 (∫⁻ _y, (0 : ℝ≥0∞) ∂μ)) :=
    tendsto_lintegral_filter_of_dominated_convergence (g 1) (Eventually.of_forall hg_meas)
      (by filter_upwards [Ici_mem_atTop (1 : ℝ)] with t ht
          exact ae_of_all _ fun y ↦ lintegral_mono_set (Ioi_subset_Ioi ht))
      hg1_int (ae_of_all _ hg_zero)
  simp only [lintegral_zero] at hdct
  refine (show Tendsto (fun t ↦ c⁻¹ * ∫⁻ y, g t y ∂μ) atTop (𝓝 0) by
      simpa using ENNReal.Tendsto.const_mul hdct (Or.inr (ENNReal.inv_ne_top.mpr hc0))).congr' ?_
  filter_upwards [Ioi_mem_atTop (0 : ℝ)] with t ht
  exact (stableSemigroupOp_rieszPotential_eq_tail hα0 hα2 hαn ht μ x).symm

theorem stableSemigroupOp_eq_lintegral_scale {n : ℕ} {α t : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) (ht : 0 < t)
    {u : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hu : Measurable u) (x : EuclideanSpace ℝ (Fin n)) :
    stableSemigroupOp n α t u x =
      ∫⁻ v, ENNReal.ofReal (isotropicStableKernel n α 1 0 v) *
        u (x + t ^ (1 / α) • v) ∂volume := by
  let E := EuclideanSpace ℝ (Fin n)
  by_cases hn0 : n = 0
  · subst hn0
    have huniq : ∀ z : EuclideanSpace ℝ (Fin 0), z = 0 := fun z ↦ Subsingleton.elim z 0
    rw [stableSemigroupOp_def, huniq x]
    have h1 : (fun z : EuclideanSpace ℝ (Fin 0) ↦
        ENNReal.ofReal (isotropicStableKernel 0 α t 0 z) * u z) =
        fun _ ↦ ENNReal.ofReal (isotropicStableKernel 0 α t 0 0) * u 0 := by ext z; rw [huniq z]
    have h2 : (fun v : EuclideanSpace ℝ (Fin 0) ↦
        ENNReal.ofReal (isotropicStableKernel 0 α 1 0 v) * u (0 + t ^ (1 / α) • v)) =
        fun _ ↦ ENNReal.ofReal (isotropicStableKernel 0 α 1 0 0) * u 0 := by
      ext v; rw [huniq v, smul_zero, add_zero]
    rw [h1, h2, isotropicStableKernel_scale hα0 hα2 ht 0 0, Nat.cast_zero, neg_zero, zero_div,
      Real.rpow_zero, one_mul, smul_zero]
  · have hc_pos : 0 < t ^ (-1 / α) := Real.rpow_pos_of_pos ht _
    have hinv : (t ^ (-1 / α))⁻¹ = t ^ (1 / α) := by rw [← Real.rpow_neg ht.le, neg_div, neg_neg]
    let g : E → ℝ≥0∞ := fun v ↦
      ENNReal.ofReal (isotropicStableKernel n α 1 0 v) * u (x + t ^ (1 / α) • v)
    have hg_meas : Measurable g :=
      ((measurable_isotropicStableKernel_right hα0 hα2 1 0).ennreal_ofReal).mul
        (hu.comp (measurable_const.add (measurable_const_smul _)))
    have hmap := Measure.map_addHaar_smul (μ := (volume : Measure E)) hc_pos.ne'
    rw [finrank_euclideanSpace_fin, abs_of_pos (inv_pos.mpr (pow_pos hc_pos n)),
      ← inv_pow, hinv, ← Real.rpow_natCast (t ^ (1 / α)) n, ← Real.rpow_mul ht.le,
      show (1 / α) * (n : ℝ) = (n : ℝ) / α by ring] at hmap
    have hcongr : ∀ z : E, ENNReal.ofReal (isotropicStableKernel n α t x z) * u z =
        ENNReal.ofReal (t ^ (-(n : ℝ) / α)) * g (t ^ (-1 / α) • (z - x)) := fun z ↦ by
      dsimp only [g]
      have hker : isotropicStableKernel n α t x z =
          t ^ (-(n : ℝ) / α) * isotropicStableKernel n α 1 0 (t ^ (-1 / α) • (z - x)) := by
        rw [isotropicStableKernel_scale hα0 hα2 ht x z]; congr 1
        simpa [← smul_sub, sub_eq_add_neg, add_comm] using (isotropicStableKernel_translate
          (d := n) α 1 (t ^ (-1 / α) • x) (t ^ (-1 / α) • z) (-(t ^ (-1 / α) • x))).symm
      rw [hker, ENNReal.ofReal_mul (by positivity), mul_assoc, smul_smul, ← hinv,
        inv_mul_cancel₀ hc_pos.ne', one_smul, add_sub_cancel]
    rw [stableSemigroupOp_def]; simp_rw [hcongr]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_sub_right_eq_self (μ := volume) (fun w : E ↦ g (t ^ (-1 / α) • w)) x,
      ← lintegral_map hg_meas (measurable_const_smul _), hmap, lintegral_smul_measure, smul_eq_mul,
      ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add ht,
      show -(n : ℝ) / α + (n : ℝ) / α = 0 by ring, Real.rpow_zero, ENNReal.ofReal_one, one_mul]

/-- If $w : \mathbb{R}^n \to [0, \infty]$ is Borel measurable and $P_t$-excessive ($P_t w \le w$
for all $t > 0$), then $t \mapsto P_t w(x)$ is antitone on $(0, \infty)$ for every
$x \in \mathbb{R}^n$. -/
theorem antitoneOn_stableSemigroupOp_of_excessive {n : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) {w : EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hw_meas : Measurable w) (hex : ∀ t > 0, ∀ x, stableSemigroupOp n α t w x ≤ w x)
    (x : EuclideanSpace ℝ (Fin n)) :
    AntitoneOn (fun t ↦ stableSemigroupOp n α t w x) (Ioi 0) := by
  intro s (hs : 0 < s) t _ hst
  rcases hst.eq_or_lt with rfl | hlt
  · exact le_rfl
  · dsimp only
    rw [show t = s + (t - s) by ring,
      ← stableSemigroupOp_comp hα0 hα2 hs (sub_pos.mpr hlt) hw_meas x]
    exact stableSemigroupOp_mono (hex (t - s) (sub_pos.mpr hlt)) x

/-- For any lower semicontinuous $P_t$-excessive function $w : \mathbb{R}^n \to [0, \infty]$,
$t \mapsto P_t w(x)$ is antitone on $(0, \infty)$ and increases to $w(x)$ as $t \downarrow 0$:
$\sup_{t > 0} P_t w(x) = w(x)$ for all $x \in \mathbb{R}^n$. -/
theorem iSup_stableSemigroupOp_of_lowerSemicontinuous {n : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) {w : EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hw_lsc : LowerSemicontinuous w) (hex : ∀ t > 0, ∀ x, stableSemigroupOp n α t w x ≤ w x) :
    (∀ x, AntitoneOn (fun t ↦ stableSemigroupOp n α t w x) (Ioi 0)) ∧
      ∀ x, (⨆ t : Ioi (0 : ℝ), stableSemigroupOp n α t w x) = w x := by
  refine ⟨fun x ↦ antitoneOn_stableSemigroupOp_of_excessive hα0 hα2 hw_lsc.measurable hex x,
    fun x ↦ le_antisymm (iSup_le fun t ↦ hex t.1 t.2 x) ?_⟩
  let tseq : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹
  have htseq_pos : ∀ k : ℕ, 0 < tseq k := fun _ ↦ by dsimp only [tseq]; positivity
  have htseq_lim : Tendsto (fun k : ℕ ↦ (tseq k) ^ (1 / α)) atTop (𝓝 0) := by
    rw [← Real.zero_rpow (show (1 / α) ≠ 0 by positivity)]
    exact ((Real.continuous_rpow_const (by positivity)).tendsto 0).comp
      (tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop))
  calc w x = stableSemigroupOp n α 1 (fun _ ↦ w x) 0 :=
        (stableSemigroupOp_const hα0 hα2 one_pos (w x) 0).symm
    _ ≤ ∫⁻ v, liminf (fun k : ℕ ↦ ENNReal.ofReal (isotropicStableKernel n α 1 0 v) *
          w (x + (tseq k) ^ (1 / α) • v)) atTop ∂volume := by
        rw [stableSemigroupOp_def]; refine lintegral_mono fun v ↦ ?_
        let c : ℝ≥0∞ := ENNReal.ofReal (isotropicStableKernel n α 1 0 v)
        have hx_lim : Tendsto (fun k : ℕ ↦ x + (tseq k) ^ (1 / α) • v) atTop (𝓝 x) := by
          simpa using tendsto_const_nhds.add (htseq_lim.smul_const v)
        refine (mul_le_mul_right ((hw_lsc.le_liminf x).trans (liminf_le_liminf_of_le hx_lim))
          c).trans ?_
        rw [liminf_eq, liminf_eq, ENNReal.mul_sSup]
        exact iSup₂_le fun a ha ↦ le_sSup (ha.mono fun k hk ↦ mul_le_mul_right hk c)
    _ ≤ liminf (fun k : ℕ ↦ ∫⁻ v, ENNReal.ofReal (isotropicStableKernel n α 1 0 v) *
          w (x + (tseq k) ^ (1 / α) • v) ∂volume) atTop :=
        lintegral_liminf_le fun _ ↦
          ((measurable_isotropicStableKernel_right hα0 hα2 1 0).ennreal_ofReal).mul
            (hw_lsc.measurable.comp (measurable_const.add (measurable_const_smul _)))
    _ = liminf (fun k : ℕ ↦ stableSemigroupOp n α (tseq k) w x) atTop := by
        congr 1; ext k
        exact (stableSemigroupOp_eq_lintegral_scale hα0 hα2 (htseq_pos k) hw_lsc.measurable x).symm
    _ ≤ ⨆ t : Ioi (0 : ℝ), stableSemigroupOp n α t.1 w x :=
        liminf_le_of_frequently_le' (Frequently.of_forall fun k ↦
          le_iSup (fun t : Ioi (0 : ℝ) ↦ stableSemigroupOp n α t.1 w x) ⟨tseq k, htseq_pos k⟩)

end Papers.arxiv_2202_12418

