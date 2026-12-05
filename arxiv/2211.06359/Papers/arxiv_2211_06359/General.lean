module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guillermo Flores, Gustavo Garrigós,
   Teresa Signes, Beatriz Viviani, "Pointwise convergence of fractional powers of Hermite type
   operators", arXiv:2211.06359 (v1), https://arxiv.org/abs/2211.06359. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_06359.Defs

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup

/-!
# General Heat-Semigroup and Fractional-Power Framework

Operator-independent framework for fractional powers `L^σ` (`σ ∈ (0, 1)`) of heat semigroups
`e^{-t L} f(x) = ∫ h_t(x, y) f(y) dy` on `ℝ^d` (`EuclideanSpace ℝ (Fin d)`): subordinated Poisson
kernel differentiation, domination, and cancellation; Stinga–Torrea boundary derivative and limit;
and tail integrability reduction.

## Main declarations

* `Papers.«arxiv-2211.06359».integrableOn_poissonKernel_integrand`,
  `Papers.«arxiv-2211.06359».hasDerivAt_poissonKernel`,
  `Papers.«arxiv-2211.06359».abs_mul_deriv_poissonKernel_le`,
  `Papers.«arxiv-2211.06359».integral_poissonDerivFactor_eq_zero`: Poisson kernel differentiation,
  domination, and cancellation.
* `Papers.«arxiv-2211.06359».hasDerivAt_poissonSemigroup`,
  `Papers.«arxiv-2211.06359».tendsto_stingaTorrea_poissonSemigroup`: time differentiation of the
  subordinated Poisson semigroup and Stinga–Torrea boundary limit.
* `Papers.«arxiv-2211.06359».exists_integral_Ioi_heatKernel_le`,
  `Papers.«arxiv-2211.06359».integrableOn_Ioi_heatSemigroup_sub`,
  `Papers.«arxiv-2211.06359».isFractionalAdmissible_of_integrableOn_Ioo`: tail integrability
  reduction
  to `(0, A)`.

## Source correspondence

* `main.tex` (`arXiv:2211.06359v1`):
  `\eqref{pt1}`/`\eqref{tpt}` (`hasDerivAt_poissonKernel`, `abs_mul_deriv_poissonKernel_le`),
  Proposition 2.2 / `\label{mainPr}` (`hasDerivAt_poissonSemigroup`,
  `tendsto_stingaTorrea_poissonSemigroup`),
  Lemma 2.3 / `\label{L_Ainfty}` (`exists_integral_Ioi_heatKernel_le`,
  `integrableOn_Ioi_heatSemigroup_sub`, `isFractionalAdmissible_of_integrableOn_Ioo`).
-/

public section

noncomputable section

namespace Papers.arxiv_2211_06359

open MeasureTheory Real Set Filter Topology

/-! ### Subordinated Poisson kernel properties and cancellation identity -/

section PoissonKernel

private lemma integrableOn_exp_neg_div_rpow {a p : ℝ} (ha : 0 < a) (hp : 0 < p) :
    IntegrableOn (fun s : ℝ ↦ Real.exp (-(a / s)) / s ^ (1 + p)) (Set.Ioi 0) volume ∧
      ∫ s in Set.Ioi (0 : ℝ), Real.exp (-(a / s)) / s ^ (1 + p) = a ^ (-p) * Real.Gamma p := by
  let f : ℝ → ℝ := fun s ↦ Real.exp (-(a / s)) / s ^ (1 + p)
  let g : ℝ → ℝ := fun u ↦ Real.exp (-u) * u ^ (p - 1)
  have hderiv : ∀ u ∈ Set.Ioi (0 : ℝ),
      HasDerivWithinAt (fun u : ℝ ↦ a / u) (-(a / u ^ 2)) (Set.Ioi 0) u := fun u (hu : 0 < u) ↦
    ((((hasDerivAt_inv hu.ne').const_mul a).hasDerivWithinAt (s := Set.Ioi 0)).congr
      (fun v _ ↦ by simp [div_eq_mul_inv]) (by simp [div_eq_mul_inv])).congr_deriv (by ring)
  have hinj : Set.InjOn (fun u : ℝ ↦ a / u) (Set.Ioi 0) := fun u₁ hu₁ u₂ hu₂ heq ↦
    (mul_left_cancel₀ ha.ne' ((div_eq_div_iff (Set.mem_Ioi.mp hu₁).ne'
      (Set.mem_Ioi.mp hu₂).ne').mp heq)).symm
  have himg : (fun u : ℝ ↦ a / u) '' Set.Ioi 0 = Set.Ioi 0 := by
    ext s; simp only [Set.mem_image, Set.mem_Ioi]
    exact ⟨fun ⟨_, hu, hs⟩ ↦ hs ▸ div_pos ha hu,
      fun hs ↦ ⟨a / s, div_pos ha hs, div_div_cancel₀ ha.ne'⟩⟩
  have hpoint : ∀ u ∈ Set.Ioi (0 : ℝ), |-(a / u ^ 2)| * f (a / u) = a ^ (-p) * g u := by
    intro u (hu : 0 < u)
    rw [abs_neg, abs_of_pos (div_pos ha (pow_pos hu 2))]
    dsimp only [f, g]
    have ha_pow : a / a ^ (1 + p) = a ^ (-p) := by
      rw [Real.rpow_add ha, Real.rpow_one, div_mul_eq_div_div, div_self ha.ne', one_div,
        ← Real.rpow_neg ha.le]
    have hu_pow : u ^ (1 + p) / u ^ 2 = u ^ (p - 1) := by
      rw [← Real.rpow_natCast u 2, ← Real.rpow_sub hu]; congr 1; push_cast; ring
    rw [show -(a / (a / u)) = -u by field_simp [ha.ne', hu.ne'], Real.div_rpow ha.le hu.le _]
    calc a / u ^ 2 * (Real.exp (-u) / (a ^ (1 + p) / u ^ (1 + p)))
        = (a / a ^ (1 + p)) * (u ^ (1 + p) / u ^ 2) * Real.exp (-u) := by
            field_simp [ha.ne', hu.ne', (Real.rpow_pos_of_pos ha _).ne',
              (Real.rpow_pos_of_pos hu _).ne']
      _ = a ^ (-p) * (Real.exp (-u) * u ^ (p - 1)) := by rw [ha_pow, hu_pow]; ring
  refine ⟨?_, ?_⟩
  · rw [← himg, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hderiv hinj]
    exact IntegrableOn.congr_fun ((Real.GammaIntegral_convergent hp).const_mul (a ^ (-p)))
      (fun u hu ↦ by simpa [smul_eq_mul] using (hpoint u hu).symm) measurableSet_Ioi
  · rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj,
      Real.Gamma_eq_integral hp, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ by
      simpa [smul_eq_mul] using hpoint u hu

private lemma rpow_one_add_succ {s σ : ℝ} (hs : 0 < s) :
    s ^ (1 + (σ + 1)) = s ^ (1 + σ) * s := by
  calc s ^ (1 + (σ + 1)) = s ^ ((1 + σ) + 1) := by ring_nf
    _ = s ^ (1 + σ) * s ^ (1 : ℝ) := Real.rpow_add hs (1 + σ) 1
    _ = s ^ (1 + σ) * s := by rw [Real.rpow_one]

/-- Integrability of the integrand defining `poissonKernel h σ t x y` on `(0, ∞)`. -/
theorem integrableOn_poissonKernel_integrand {d : ℕ}
    {h : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {σ t : ℝ} (hσ0 : 0 < σ) (ht : 0 < t)
    {x : EuclideanSpace ℝ (Fin d)} (y : EuclideanSpace ℝ (Fin d))
    (h_meas : Measurable (Function.uncurry fun s z ↦ h s x z))
    (h_nonneg : ∀ s > 0, ∀ z, 0 ≤ h s x z)
    (h_crude : ∃ C > 0, ∀ s > 0, ∀ z, h s x z ≤ C * (1 + s ^ (-(d : ℝ) / 2))) :
    IntegrableOn
      (fun s : ℝ ↦ Real.exp (-(t ^ 2 / (4 * s))) * h s x y / s ^ (1 + σ))
      (Set.Ioi 0) volume := by
  obtain ⟨C, _, hC⟩ := h_crude
  have ha : 0 < t ^ 2 / 4 := by positivity
  have hdom : IntegrableOn
      (fun s : ℝ ↦ C * (Real.exp (-(t ^ 2 / (4 * s))) * (1 + s ^ (-((d : ℝ) / 2))) / s ^ (1 + σ)))
      (Set.Ioi 0) volume := by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · refine IntegrableOn.congr_fun ((integrableOn_exp_neg_div_rpow ha hσ0).1.const_mul (2 * C))
        (fun s _ ↦ ?_) measurableSet_Ioi
      simp only [Nat.cast_zero, neg_zero, zero_div, Real.rpow_zero]
      rw [show t ^ 2 / 4 / s = t ^ 2 / (4 * s) by ring]; ring
    · have hsum := ((integrableOn_exp_neg_div_rpow ha hσ0).1.add
        (integrableOn_exp_neg_div_rpow ha
          (add_pos hσ0 (by positivity : 0 < (d : ℝ) / 2))).1).const_mul C
      refine IntegrableOn.congr_fun hsum (fun s (hs : 0 < s) ↦ ?_) measurableSet_Ioi
      have hpow : s ^ (1 + (σ + (d : ℝ) / 2)) = s ^ (1 + σ) * s ^ ((d : ℝ) / 2) := by
        rw [← Real.rpow_add hs]; congr 1; ring
      change C * (Real.exp (-(t ^ 2 / 4 / s)) / s ^ (1 + σ) +
          Real.exp (-(t ^ 2 / 4 / s)) / s ^ (1 + (σ + (d : ℝ) / 2))) = _
      rw [hpow, Real.rpow_neg hs.le, show t ^ 2 / 4 / s = t ^ 2 / (4 * s) by ring]
      field_simp [(Real.rpow_pos_of_pos hs _).ne', (Real.rpow_pos_of_pos hs _).ne']
  refine hdom.mono' ?_ ?_
  · exact (((by fun_prop : Measurable (fun s : ℝ ↦ Real.exp (-(t ^ 2 / (4 * s))))).mul
      (h_meas.comp (measurable_id.prodMk measurable_const))).div
      (measurable_id.pow_const _)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
    have h1 : 0 ≤ h s x y := h_nonneg s hs y
    have h2 := hC s hs y
    rw [Real.norm_of_nonneg (by positivity), show -((d : ℝ) / 2) = -(d : ℝ) / 2 by ring]
    calc Real.exp (-(t ^ 2 / (4 * s))) * h s x y / s ^ (1 + σ)
        ≤ Real.exp (-(t ^ 2 / (4 * s))) * (C * (1 + s ^ (-(d : ℝ) / 2))) / s ^ (1 + σ) := by
            gcongr
      _ = _ := by ring

private lemma integrableOn_poissonDeriv_integrand {d : ℕ}
    {h : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {σ t : ℝ} (hσ0 : 0 < σ) (ht : 0 < t)
    {x : EuclideanSpace ℝ (Fin d)} (y : EuclideanSpace ℝ (Fin d))
    (h_meas : Measurable (Function.uncurry fun s z ↦ h s x z))
    (h_nonneg : ∀ s > 0, ∀ z, 0 ≤ h s x z)
    (h_crude : ∃ C > 0, ∀ s > 0, ∀ z, h s x z ≤ C * (1 + s ^ (-(d : ℝ) / 2))) :
    IntegrableOn (fun s : ℝ ↦ (2 * σ - t ^ 2 / (2 * s)) * Real.exp (-(t ^ 2 / (4 * s))) *
      h s x y / s ^ (1 + σ)) (Set.Ioi 0) volume := by
  have h1 := integrableOn_poissonKernel_integrand hσ0 ht y h_meas h_nonneg h_crude
  have h2 := integrableOn_poissonKernel_integrand (add_pos hσ0 zero_lt_one) ht y
    h_meas h_nonneg h_crude
  refine IntegrableOn.congr_fun ((h1.const_mul (2 * σ)).sub (h2.const_mul (t ^ 2 / 2)))
    (fun s (hs : 0 < s) ↦ ?_) measurableSet_Ioi
  change 2 * σ * (Real.exp (-(t ^ 2 / (4 * s))) * h s x y / s ^ (1 + σ)) -
      t ^ 2 / 2 * (Real.exp (-(t ^ 2 / (4 * s))) * h s x y / s ^ (1 + (σ + 1))) = _
  rw [rpow_one_add_succ hs]
  field_simp [hs.ne', (Real.rpow_pos_of_pos hs (1 + σ)).ne']

/-- Time derivative of the subordinated Poisson kernel `t ↦ poissonKernel h σ t x y`
for `σ > 0` and `t > 0`. -/
theorem hasDerivAt_poissonKernel {d : ℕ}
    {h : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {σ t : ℝ} (hσ0 : 0 < σ) (ht : 0 < t)
    {x : EuclideanSpace ℝ (Fin d)} (y : EuclideanSpace ℝ (Fin d))
    (h_meas : Measurable (Function.uncurry fun s z ↦ h s x z))
    (h_nonneg : ∀ s > 0, ∀ z, 0 ≤ h s x z)
    (h_crude : ∃ C > 0, ∀ s > 0, ∀ z, h s x z ≤ C * (1 + s ^ (-(d : ℝ) / 2))) :
    HasDerivAt (fun τ ↦ poissonKernel h σ τ x y)
      (poissonDerivConst σ * t ^ (2 * σ - 1) * ∫ s in Set.Ioi (0 : ℝ),
        (2 * σ - t ^ 2 / (2 * s)) * Real.exp (-(t ^ 2 / (4 * s))) * h s x y / s ^ (1 + σ)) t := by
  let F : ℝ → ℝ → ℝ := fun τ s ↦ Real.exp (-(τ ^ 2 / (4 * s))) * h s x y / s ^ (1 + σ)
  let F' : ℝ → ℝ → ℝ := fun τ s ↦
    (-(τ / (2 * s)) * Real.exp (-(τ ^ 2 / (4 * s))) * h s x y) / s ^ (1 + σ)
  let B : ℝ → ℝ := fun s ↦
    (2 * t) * (Real.exp (-((t / 2) ^ 2 / (4 * s))) * h s x y / s ^ (1 + (σ + 1)))
  have hm_h : Measurable (fun s : ℝ ↦ h s x y) :=
    h_meas.comp (measurable_id.prodMk measurable_const)
  have hs_mem : Set.Ioo (t / 2) (2 * t) ∈ 𝓝 t := Ioo_mem_nhds (half_lt_self ht) (by linarith)
  have hF_meas : ∀ᶠ τ in 𝓝 t, AEStronglyMeasurable (F τ) (volume.restrict (Set.Ioi 0)) :=
    Filter.Eventually.of_forall fun τ ↦ (((by fun_prop :
      Measurable (fun s : ℝ ↦ Real.exp (-(τ ^ 2 / (4 * s))))).mul hm_h).div
        (measurable_id.pow_const _)).aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable (F' t) (volume.restrict (Set.Ioi 0)) :=
    ((((by fun_prop : Measurable (fun s : ℝ ↦ -(t / (2 * s)))).mul
      (by fun_prop : Measurable (fun s : ℝ ↦ Real.exp (-(t ^ 2 / (4 * s)))))).mul hm_h).div
      (measurable_id.pow_const _)).aestronglyMeasurable
  have h_bound : ∀ᵐ s ∂(volume.restrict (Set.Ioi 0)),
      ∀ τ ∈ Set.Ioo (t / 2) (2 * t), ‖F' τ s‖ ≤ B s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s) τ hτ
    have hτ_pos : 0 < τ := lt_trans (half_pos ht) hτ.1
    have hsq : (t / 2) ^ 2 ≤ τ ^ 2 := by nlinarith [hτ.1]
    have hexp : Real.exp (-(τ ^ 2 / (4 * s))) ≤ Real.exp (-((t / 2) ^ 2 / (4 * s))) :=
      Real.exp_le_exp.mpr (by gcongr)
    have hh : 0 ≤ h s x y := h_nonneg s hs y
    have hsp : 0 < s ^ (1 + σ) := Real.rpow_pos_of_pos hs _
    dsimp only [F', B]
    rw [norm_div, norm_mul, norm_mul, norm_neg, Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg hh,
      Real.norm_of_nonneg hsp.le, rpow_one_add_succ hs]
    calc τ / (2 * s) * Real.exp (-(τ ^ 2 / (4 * s))) * h s x y / s ^ (1 + σ)
        ≤ (2 * t) / (2 * s) * Real.exp (-((t / 2) ^ 2 / (4 * s))) * h s x y / s ^ (1 + σ) := by
            have := hτ.2; gcongr
      _ = 2 * t * (Real.exp (-((t / 2) ^ 2 / (4 * s))) * h s x y / (s ^ (1 + σ) * s)) / 2 := by
            field_simp [hs.ne', hsp.ne']
      _ ≤ 2 * t * (Real.exp (-((t / 2) ^ 2 / (4 * s))) * h s x y / (s ^ (1 + σ) * s)) := by
            linarith [show 0 ≤ 2 * t * (Real.exp (-((t / 2) ^ 2 / (4 * s))) * h s x y /
              (s ^ (1 + σ) * s)) by positivity]
  have h_diff : ∀ᵐ s ∂(volume.restrict (Set.Ioi 0)), ∀ τ ∈ Set.Ioo (t / 2) (2 * t),
      HasDerivAt (fun z ↦ F z s) (F' τ s) τ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s) τ _
    have hd_arg : HasDerivAt (fun z ↦ -(z ^ 2 / (4 * s))) (-(τ / (2 * s))) τ :=
      (((hasDerivAt_pow 2 τ).div_const (4 * s)).neg).congr_deriv (by field_simp [hs.ne']; ring)
    exact ((hd_arg.exp.mul_const (h s x y)).div_const (s ^ (1 + σ))).congr_deriv (by
      dsimp only [F']; ring)
  obtain ⟨_, hI_deriv⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le hs_mem hF_meas
    (integrableOn_poissonKernel_integrand hσ0 ht y h_meas h_nonneg h_crude) hF'_meas h_bound
    ((integrableOn_poissonKernel_integrand (add_pos hσ0 zero_lt_one) (half_pos ht) y
      h_meas h_nonneg h_crude).const_mul (2 * t)) h_diff
  have hd_pref : HasDerivAt (fun τ : ℝ ↦ (τ / 2) ^ (2 * σ) / Real.Gamma σ)
      ((2 * σ * (t / 2) ^ (2 * σ - 1) * (1 / 2)) / Real.Gamma σ) t :=
    ((((by simpa using (hasDerivAt_id t).div_const (2 : ℝ) :
      HasDerivAt (fun τ : ℝ ↦ τ / 2) (1 / 2) t).rpow_const (p := 2 * σ)
        (Or.inl (by positivity))).div_const (Real.Gamma σ))).congr_deriv (by ring)
  have hprod := hd_pref.mul hI_deriv
  rw [show (fun τ ↦ (τ / 2) ^ (2 * σ) / Real.Gamma σ) * (fun n ↦ ∫ a in Set.Ioi 0, F n a) =
      fun τ ↦ poissonKernel h σ τ x y from funext fun τ ↦ by
        simp only [Pi.mul_apply, poissonKernel_def, F]] at hprod
  refine hprod.congr_deriv ?_
  have hI1 := integrableOn_poissonKernel_integrand hσ0 ht y h_meas h_nonneg h_crude
  have hI2 : IntegrableOn (fun s ↦ F' t s) (Set.Ioi 0) volume := by
    refine IntegrableOn.congr_fun
      ((integrableOn_poissonKernel_integrand (add_pos hσ0 zero_lt_one) ht y
        h_meas h_nonneg h_crude).const_mul (-(t / 2)))
      (fun s (hs : 0 < s) ↦ ?_) measurableSet_Ioi
    dsimp only [F']; rw [rpow_one_add_succ hs]; field_simp [hs.ne', (Real.rpow_pos_of_pos hs _).ne']
  have hcomb_int : 2 * σ * (∫ s in Set.Ioi (0 : ℝ), F t s) + t * (∫ s in Set.Ioi (0 : ℝ), F' t s) =
      ∫ s in Set.Ioi (0 : ℝ), (2 * σ - t ^ 2 / (2 * s)) * Real.exp (-(t ^ 2 / (4 * s))) *
        h s x y / s ^ (1 + σ) := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (hI1.const_mul _) (hI2.const_mul _)]
    refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
    dsimp only [F, F']; field_simp [hs.ne', (Real.rpow_pos_of_pos hs (1 + σ)).ne']; ring
  have h4eq : (2 : ℝ) ^ (2 * σ) = 4 ^ σ := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by positivity), mul_comm]
  have h2pow : (t / 2) ^ (2 * σ) = t ^ (2 * σ) / 4 ^ σ := by
    rw [Real.div_rpow ht.le (by positivity), h4eq]
  have h2pow1 : (t / 2) ^ (2 * σ - 1) = t ^ (2 * σ - 1) / (4 ^ σ / 2) := by
    rw [Real.div_rpow ht.le (by positivity), Real.rpow_sub (by positivity : (0 : ℝ) < 2),
      Real.rpow_one, h4eq]
  have htpow : t ^ (2 * σ) = t ^ (2 * σ - 1) * t := by
    conv_lhs => rw [show 2 * σ = (2 * σ - 1) + 1 by ring]
    rw [Real.rpow_add ht, Real.rpow_one]
  rw [← hcomb_int, poissonDerivConst_def, h2pow, h2pow1, htpow]
  field_simp [(Real.Gamma_pos_of_pos hσ0).ne', (by positivity : (4 : ℝ) ^ σ ≠ 0)]

private lemma abs_poissonDerivFactor_le {σ t s : ℝ} (hσ0 : 0 < σ) (hs : 0 < s) :
    |(2 * σ - t ^ 2 / (2 * s)) * Real.exp (-(t ^ 2 / (4 * s)))| ≤
      2 * σ * Real.exp (-(t ^ 2 / (4 * s))) +
        4 * Real.exp (-1) * Real.exp (-((t / Real.sqrt 2) ^ 2 / (4 * s))) := by
  have hve : t ^ 2 / (8 * s) * Real.exp (-(t ^ 2 / (8 * s))) ≤ Real.exp (-1) := by
    have hle : t ^ 2 / (8 * s) ≤ Real.exp (t ^ 2 / (8 * s) - 1) := by
      linarith [Real.add_one_le_exp (t ^ 2 / (8 * s) - 1)]
    calc t ^ 2 / (8 * s) * Real.exp (-(t ^ 2 / (8 * s)))
        ≤ Real.exp (t ^ 2 / (8 * s) - 1) * Real.exp (-(t ^ 2 / (8 * s))) := by gcongr
      _ = Real.exp (-1) := by rw [← Real.exp_add]; congr 1; ring
  have hexp_split : Real.exp (-(t ^ 2 / (4 * s))) =
      Real.exp (-(t ^ 2 / (8 * s))) * Real.exp (-((t / Real.sqrt 2) ^ 2 / (4 * s))) := by
    rw [← Real.exp_add, div_pow, Real.sq_sqrt zero_le_two]; congr 1; ring
  have htri : |2 * σ - t ^ 2 / (2 * s)| ≤ 2 * σ + t ^ 2 / (2 * s) :=
    (abs_sub _ _).trans_eq (by rw [abs_of_pos (by positivity), abs_of_nonneg (by positivity)])
  rw [abs_mul, abs_of_nonneg (Real.exp_pos _).le]
  calc |2 * σ - t ^ 2 / (2 * s)| * Real.exp (-(t ^ 2 / (4 * s)))
      ≤ (2 * σ + t ^ 2 / (2 * s)) * Real.exp (-(t ^ 2 / (4 * s))) := by gcongr
    _ = 2 * σ * Real.exp (-(t ^ 2 / (4 * s))) +
          4 * (t ^ 2 / (8 * s) * Real.exp (-(t ^ 2 / (8 * s)))) *
            Real.exp (-((t / Real.sqrt 2) ^ 2 / (4 * s))) := by rw [hexp_split]; ring
    _ ≤ 2 * σ * Real.exp (-(t ^ 2 / (4 * s))) +
          4 * Real.exp (-1) * Real.exp (-((t / Real.sqrt 2) ^ 2 / (4 * s))) := by gcongr

private lemma poissonKernel_mul_deriv_pref {σ t : ℝ} (hσ0 : 0 < σ) (ht : 0 < t) :
    t * (poissonDerivConst σ * t ^ (2 * σ - 1)) = (t / 2) ^ (2 * σ) / Real.Gamma σ ∧
      t * (poissonDerivConst σ * t ^ (2 * σ - 1)) * (4 * Real.exp (-1)) =
        2 ^ (2 + σ) * Real.exp (-1) * ((t / Real.sqrt 2 / 2) ^ (2 * σ) / Real.Gamma σ) := by
  have hconst1 :
      t * (poissonDerivConst σ * t ^ (2 * σ - 1)) = (t / 2) ^ (2 * σ) / Real.Gamma σ := by
    rw [poissonDerivConst_def, Real.div_rpow ht.le (by positivity),
      show (4 : ℝ) ^ σ = (2 : ℝ) ^ (2 * σ) by
        rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by positivity), mul_comm]]
    have htpow : t * t ^ (2 * σ - 1) = t ^ (2 * σ) := by
      conv_rhs => rw [show 2 * σ = 1 + (2 * σ - 1) by ring]
      rw [Real.rpow_add ht, Real.rpow_one]
    calc t * ((2 ^ (2 * σ) * Real.Gamma σ)⁻¹ * t ^ (2 * σ - 1))
        = (t * t ^ (2 * σ - 1)) / (2 ^ (2 * σ) * Real.Gamma σ) := by ring
      _ = t ^ (2 * σ) / (2 ^ (2 * σ) * Real.Gamma σ) := by rw [htpow]
      _ = t ^ (2 * σ) / 2 ^ (2 * σ) / Real.Gamma σ := by
            field_simp [(Real.Gamma_pos_of_pos hσ0).ne', (by positivity : (2 : ℝ) ^ (2 * σ) ≠ 0)]
  refine ⟨hconst1, ?_⟩
  have hdiv : (t / Real.sqrt 2 / 2) ^ (2 * σ) = (t / 2) ^ (2 * σ) / (2 : ℝ) ^ σ := by
    rw [show t / Real.sqrt 2 / 2 = (t / 2) / Real.sqrt 2 by ring,
      Real.div_rpow (by positivity) (by positivity)]
    congr 1; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]; congr 1; ring
  have hpow2 : (2 : ℝ) ^ (2 + σ) = 4 * (2 : ℝ) ^ σ := by
    rw [Real.rpow_add (by positivity : (0 : ℝ) < 2)]; norm_num
  rw [hconst1, hdiv, hpow2]
  field_simp [(by positivity : (2 : ℝ) ^ σ ≠ 0), (Real.Gamma_pos_of_pos hσ0).ne']

/-- Pointwise domination of `t * |∂_t p^σ_t(x, y)|` by a linear combination of `p^σ_t(x, y)`
and `p^σ_{t / √2}(x, y)` for `σ > 0` and `t > 0`. -/
theorem abs_mul_deriv_poissonKernel_le {d : ℕ}
    {h : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {σ t : ℝ} (hσ0 : 0 < σ) (ht : 0 < t)
    {x : EuclideanSpace ℝ (Fin d)} (y : EuclideanSpace ℝ (Fin d))
    (h_meas : Measurable (Function.uncurry fun s z ↦ h s x z))
    (h_nonneg : ∀ s > 0, ∀ z, 0 ≤ h s x z)
    (h_crude : ∃ C > 0, ∀ s > 0, ∀ z, h s x z ≤ C * (1 + s ^ (-(d : ℝ) / 2))) :
    t * |deriv (fun τ ↦ poissonKernel h σ τ x y) t| ≤
      2 * σ * poissonKernel h σ t x y +
        2 ^ (2 + σ) * Real.exp (-1) * poissonKernel h σ (t / Real.sqrt 2) x y := by
  rw [(hasDerivAt_poissonKernel hσ0 ht y h_meas h_nonneg h_crude).deriv]
  have hI1 := integrableOn_poissonKernel_integrand hσ0 ht y h_meas h_nonneg h_crude
  have hI2 := integrableOn_poissonKernel_integrand hσ0
    (div_pos ht (Real.sqrt_pos.mpr zero_lt_two)) y h_meas h_nonneg h_crude
  have hId := integrableOn_poissonDeriv_integrand hσ0 ht y h_meas h_nonneg h_crude
  have ha_pos : 0 < poissonDerivConst σ := by
    rw [poissonDerivConst_def]
    exact inv_pos.mpr (mul_pos (by positivity) (Real.Gamma_pos_of_pos hσ0))
  have htpow_pos : 0 < t ^ (2 * σ - 1) := Real.rpow_pos_of_pos ht _
  let J1 := ∫ s in Set.Ioi (0 : ℝ), Real.exp (-(t ^ 2 / (4 * s))) * h s x y / s ^ (1 + σ)
  let J2 := ∫ s in Set.Ioi (0 : ℝ),
    Real.exp (-((t / Real.sqrt 2) ^ 2 / (4 * s))) * h s x y / s ^ (1 + σ)
  have hnorm_int : ‖∫ s in Set.Ioi (0 : ℝ), (2 * σ - t ^ 2 / (2 * s)) *
      Real.exp (-(t ^ 2 / (4 * s))) * h s x y / s ^ (1 + σ)‖ ≤
      2 * σ * J1 + 4 * Real.exp (-1) * J2 := by
    dsimp only [J1, J2]
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (hI1.const_mul _) (hI2.const_mul _)]
    refine (norm_integral_le_integral_norm _).trans (setIntegral_mono_on hId.norm
      ((hI1.const_mul (2 * σ)).add (hI2.const_mul (4 * Real.exp (-1)))) measurableSet_Ioi
      fun s (hs : 0 < s) ↦ ?_)
    have hnn := h_nonneg s hs y
    have hsp := Real.rpow_pos_of_pos hs (1 + σ)
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hsp, abs_mul, abs_of_nonneg hnn]
    calc |(2 * σ - t ^ 2 / (2 * s)) * Real.exp (-(t ^ 2 / (4 * s)))| * h s x y / s ^ (1 + σ)
        ≤ (2 * σ * Real.exp (-(t ^ 2 / (4 * s))) +
            4 * Real.exp (-1) * Real.exp (-((t / Real.sqrt 2) ^ 2 / (4 * s)))) *
              h s x y / s ^ (1 + σ) := by gcongr; exact abs_poissonDerivFactor_le hσ0 hs
      _ = _ := by ring
  obtain ⟨hc1, hc2⟩ := poissonKernel_mul_deriv_pref hσ0 ht
  calc t * |poissonDerivConst σ * t ^ (2 * σ - 1) * ∫ s in Set.Ioi (0 : ℝ), _|
      = (t * (poissonDerivConst σ * t ^ (2 * σ - 1))) *
          ‖∫ s in Set.Ioi (0 : ℝ), (2 * σ - t ^ 2 / (2 * s)) * Real.exp (-(t ^ 2 / (4 * s))) *
            h s x y / s ^ (1 + σ)‖ := by
          rw [abs_mul, abs_of_pos (mul_pos ha_pos htpow_pos), Real.norm_eq_abs]; ring
    _ ≤ (t * (poissonDerivConst σ * t ^ (2 * σ - 1))) * (2 * σ * J1 + 4 * Real.exp (-1) * J2) :=
          mul_le_mul_of_nonneg_left hnorm_int (by positivity)
    _ = 2 * σ * ((t * (poissonDerivConst σ * t ^ (2 * σ - 1))) * J1) +
          (t * (poissonDerivConst σ * t ^ (2 * σ - 1)) * (4 * Real.exp (-1))) * J2 := by ring
    _ = 2 * σ * poissonKernel h σ t x y +
          2 ^ (2 + σ) * Real.exp (-1) * poissonKernel h σ (t / Real.sqrt 2) x y := by
          rw [hc2, hc1, poissonKernel_def, poissonKernel_def]; dsimp only [J1, J2]; ring

/-- Zero-integral cancellation identity for the kernel derivative factor on `(0, ∞)`
for `σ > 0` and `t > 0`. -/
theorem integral_poissonDerivFactor_eq_zero {σ t : ℝ} (hσ0 : 0 < σ) (ht : 0 < t) :
    IntegrableOn (fun s : ℝ ↦
        (2 * σ - t ^ 2 / (2 * s)) * Real.exp (-(t ^ 2 / (4 * s))) / s ^ (1 + σ))
        (Set.Ioi 0) volume ∧
      ∫ s in Set.Ioi (0 : ℝ),
        (2 * σ - t ^ 2 / (2 * s)) * Real.exp (-(t ^ 2 / (4 * s))) / s ^ (1 + σ) = 0 := by
  have ha : 0 < t ^ 2 / 4 := by positivity
  have h1 := integrableOn_exp_neg_div_rpow ha hσ0
  have h2 := integrableOn_exp_neg_div_rpow ha (add_pos hσ0 zero_lt_one)
  have hfun_eq : ∀ s ∈ Set.Ioi (0 : ℝ),
      (2 * σ) * (Real.exp (-(t ^ 2 / 4 / s)) / s ^ (1 + σ)) -
        (t ^ 2 / 2) * (Real.exp (-(t ^ 2 / 4 / s)) / s ^ (1 + (σ + 1))) =
        (2 * σ - t ^ 2 / (2 * s)) * Real.exp (-(t ^ 2 / (4 * s))) / s ^ (1 + σ) := by
    intro s (hs : 0 < s)
    rw [rpow_one_add_succ hs, show t ^ 2 / 4 / s = t ^ 2 / (4 * s) by ring]
    field_simp [hs.ne', (Real.rpow_pos_of_pos hs (1 + σ)).ne']
  refine ⟨IntegrableOn.congr_fun ((h1.1.const_mul (2 * σ)).sub (h2.1.const_mul (t ^ 2 / 2)))
    hfun_eq measurableSet_Ioi, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioi hfun_eq,
    integral_sub (h1.1.const_mul _) (h2.1.const_mul _), integral_const_mul, integral_const_mul,
    h1.2, h2.2, Real.Gamma_add_one hσ0.ne',
    show (t ^ 2 / 4) ^ (-(σ + 1)) = (t ^ 2 / 4) ^ (-σ) * (4 / t ^ 2) by
      rw [show -(σ + 1) = -σ + (-1) by ring, Real.rpow_add ha, Real.rpow_neg_one, inv_div]]
  field_simp [ht.ne']; norm_num

end PoissonKernel

/-! ### Differentiation of `P^σ_t f` and the Stinga–Torrea boundary limit -/

section StingaTorrea

private lemma poissonKernel_mono_dom {d : ℕ}
    {h : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {σ t τ : ℝ} (hσ0 : 0 < σ) (ht : 0 < t) (hτ1 : t / 2 ≤ τ) (hτ2 : τ ≤ 2 * t)
    {x : EuclideanSpace ℝ (Fin d)} (y : EuclideanSpace ℝ (Fin d))
    (h_meas : Measurable (Function.uncurry fun s z ↦ h s x z))
    (h_nonneg : ∀ s > 0, ∀ z, 0 ≤ h s x z)
    (h_crude : ∃ C > 0, ∀ s > 0, ∀ z, h s x z ≤ C * (1 + s ^ (-(d : ℝ) / 2))) :
    poissonKernel h σ τ x y ≤ 4 ^ (2 * σ) * poissonKernel h σ (t / 2) x y := by
  have hτ_pos : 0 < τ := lt_of_lt_of_le (half_pos ht) hτ1
  have hint_le : ∫ s in Set.Ioi (0 : ℝ), Real.exp (-(τ ^ 2 / (4 * s))) * h s x y / s ^ (1 + σ) ≤
      ∫ s in Set.Ioi (0 : ℝ), Real.exp (-((t / 2) ^ 2 / (4 * s))) * h s x y / s ^ (1 + σ) := by
    refine setIntegral_mono_on
      (integrableOn_poissonKernel_integrand hσ0 hτ_pos y h_meas h_nonneg h_crude)
      (integrableOn_poissonKernel_integrand hσ0 (half_pos ht) y h_meas h_nonneg h_crude)
      measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
    have hsq : (t / 2) ^ 2 ≤ τ ^ 2 := by nlinarith
    have hexp : Real.exp (-(τ ^ 2 / (4 * s))) ≤ Real.exp (-((t / 2) ^ 2 / (4 * s))) :=
      Real.exp_le_exp.mpr (by gcongr)
    have hnn := h_nonneg s hs y
    have hsp := (Real.rpow_pos_of_pos hs (1 + σ)).le
    gcongr
  have hint_nn : 0 ≤ ∫ s in Set.Ioi (0 : ℝ),
      Real.exp (-((t / 2) ^ 2 / (4 * s))) * h s x y / s ^ (1 + σ) :=
    setIntegral_nonneg measurableSet_Ioi fun s hs ↦ div_nonneg
      (mul_nonneg (Real.exp_pos _).le (h_nonneg s hs y)) (Real.rpow_pos_of_pos hs _).le
  have hpref_le : (τ / 2) ^ (2 * σ) / Real.Gamma σ ≤
      4 ^ (2 * σ) * ((t / 2 / 2) ^ (2 * σ) / Real.Gamma σ) := by
    have hΓ := Real.Gamma_pos_of_pos hσ0
    have hpow : (τ / 2) ^ (2 * σ) ≤ 4 ^ (2 * σ) * (t / 2 / 2) ^ (2 * σ) := by
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      exact Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
    calc (τ / 2) ^ (2 * σ) / Real.Gamma σ
        ≤ (4 ^ (2 * σ) * (t / 2 / 2) ^ (2 * σ)) / Real.Gamma σ := by gcongr
      _ = _ := by ring
  rw [poissonKernel_def, poissonKernel_def]
  have hpref_nn : 0 ≤ (τ / 2) ^ (2 * σ) / Real.Gamma σ :=
    div_nonneg (Real.rpow_nonneg (by positivity) _) (Real.Gamma_pos_of_pos hσ0).le
  calc (τ / 2) ^ (2 * σ) / Real.Gamma σ * ∫ s in Set.Ioi (0 : ℝ), _
      ≤ (τ / 2) ^ (2 * σ) / Real.Gamma σ * ∫ s in Set.Ioi (0 : ℝ), _ :=
          mul_le_mul_of_nonneg_left hint_le hpref_nn
    _ ≤ (4 ^ (2 * σ) * ((t / 2 / 2) ^ (2 * σ) / Real.Gamma σ)) * ∫ s in Set.Ioi (0 : ℝ), _ :=
          mul_le_mul_of_nonneg_right hpref_le hint_nn
    _ = _ := by ring

private lemma aestronglyMeasurable_of_mul_pos {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f Φ : α → ℝ} (hf : AEStronglyMeasurable (fun y ↦ f y * Φ y) μ)
    (hΦ_meas : Measurable Φ) (hΦ_pos : ∀ y, 0 < Φ y) : AEStronglyMeasurable f μ :=
  (hf.mul hΦ_meas.inv.aestronglyMeasurable).congr
    (Filter.Eventually.of_forall fun y ↦ mul_inv_cancel_right₀ (hΦ_pos y).ne' (f y))

private lemma measurable_poissonKernel_right {d : ℕ}
    {h : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (σ τ : ℝ) (x : EuclideanSpace ℝ (Fin d))
    (h_meas : Measurable (Function.uncurry fun s z ↦ h s x z)) :
    Measurable (fun y ↦ poissonKernel h σ τ x y) := by
  have hm_prod : Measurable (Function.uncurry fun y s ↦
      Real.exp (-(τ ^ 2 / (4 * s))) * h s x y / s ^ (1 + σ)) :=
    ((by fun_prop : Measurable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
        Real.exp (-(τ ^ 2 / (4 * p.2))))).mul (h_meas.comp measurable_swap)).div
      (measurable_snd.pow_const _)
  rw [show (fun y ↦ poissonKernel h σ τ x y) = fun y ↦ ((τ / 2) ^ (2 * σ) / Real.Gamma σ) *
      ∫ s in Set.Ioi (0 : ℝ), Real.exp (-(τ ^ 2 / (4 * s))) * h s x y / s ^ (1 + σ) from
    funext fun y ↦ poissonKernel_def h σ τ x y]
  exact measurable_const.mul hm_prod.stronglyMeasurable.integral_prod_right.measurable

private lemma integrable_poissonKernel_mul {d : ℕ}
    {h : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {σ t : ℝ} (hσ0 : 0 < σ) (ht : 0 < t)
    {x : EuclideanSpace ℝ (Fin d)} {Φ f : EuclideanSpace ℝ (Fin d) → ℝ}
    (h_meas : Measurable (Function.uncurry fun s z ↦ h s x z))
    (h_nonneg : ∀ s > 0, ∀ z, 0 ≤ h s x z)
    (hΦ_meas : Measurable Φ) (hΦ_pos : ∀ y, 0 < Φ y)
    (h_pk : ∀ τ > 0, ∃ c₂ > 0, ∀ y, poissonKernel h σ τ x y ≤ c₂ * Φ y)
    (hf : weightedL1 Φ f) : Integrable (fun y ↦ poissonKernel h σ t x y * f y) := by
  have hf_int := (weightedL1_def Φ f).mp hf
  obtain ⟨c₂, _, hpk⟩ := h_pk t ht
  refine (hf_int.norm.const_mul c₂).mono'
    ((measurable_poissonKernel_right σ t x h_meas).aestronglyMeasurable.mul
      (aestronglyMeasurable_of_mul_pos hf_int.aestronglyMeasurable hΦ_meas hΦ_pos)) ?_
  filter_upwards with y
  have hpk_nn : 0 ≤ poissonKernel h σ t x y := by
    rw [poissonKernel_def]
    exact mul_nonneg (div_nonneg (Real.rpow_nonneg (by positivity) _)
      (Real.Gamma_pos_of_pos hσ0).le) (setIntegral_nonneg measurableSet_Ioi fun s hs ↦
      div_nonneg (mul_nonneg (Real.exp_pos _).le (h_nonneg s hs y))
        (Real.rpow_pos_of_pos hs _).le)
  rw [norm_mul, Real.norm_of_nonneg hpk_nn, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
    abs_of_pos (hΦ_pos y)]
  calc poissonKernel h σ t x y * |f y| ≤ (c₂ * Φ y) * |f y| := by gcongr; exact hpk y
    _ = c₂ * (|f y| * Φ y) := by ring

private lemma integrable_poissonDeriv_prod {d : ℕ}
    {h : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {σ t : ℝ} (hσ0 : 0 < σ) (ht : 0 < t)
    {x : EuclideanSpace ℝ (Fin d)} {Φ f : EuclideanSpace ℝ (Fin d) → ℝ}
    (h_meas : Measurable (Function.uncurry fun s z ↦ h s x z))
    (h_nonneg : ∀ s > 0, ∀ z, 0 ≤ h s x z)
    (h_crude : ∃ C > 0, ∀ s > 0, ∀ z, h s x z ≤ C * (1 + s ^ (-(d : ℝ) / 2)))
    (hΦ_meas : Measurable Φ) (hΦ_pos : ∀ y, 0 < Φ y)
    (h_pk : ∀ τ > 0, ∃ c₂ > 0, ∀ y, poissonKernel h σ τ x y ≤ c₂ * Φ y)
    (hf : weightedL1 Φ f) :
    Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ (2 * σ - t ^ 2 / (2 * p.1)) *
      Real.exp (-(t ^ 2 / (4 * p.1))) * h p.1 x p.2 * f p.2 / p.1 ^ (1 + σ))
      ((volume.restrict (Set.Ioi 0)).prod volume) := by
  have hf_int := (weightedL1_def Φ f).mp hf
  let G : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun p ↦ (2 * σ - t ^ 2 / (2 * p.1)) *
    Real.exp (-(t ^ 2 / (4 * p.1))) * h p.1 x p.2 * f p.2 / p.1 ^ (1 + σ)
  have hG_meas : AEStronglyMeasurable G ((volume.restrict (Set.Ioi 0)).prod volume) :=
    ((((by fun_prop : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
        (2 * σ - t ^ 2 / (2 * p.1)) * Real.exp (-(t ^ 2 / (4 * p.1))))).aestronglyMeasurable.mul
      h_meas.aestronglyMeasurable).mul
      (aestronglyMeasurable_of_mul_pos hf_int.aestronglyMeasurable hΦ_meas hΦ_pos).comp_snd).mul
      (measurable_fst.pow_const _).inv.aestronglyMeasurable).congr
      (Filter.Eventually.of_forall fun p ↦ (div_eq_mul_inv _ _).symm)
  obtain ⟨c_t, _, hc_t⟩ := h_pk t ht
  obtain ⟨c_t2, _, hc_t2⟩ := h_pk (t / Real.sqrt 2) (div_pos ht (Real.sqrt_pos.mpr zero_lt_two))
  let C_G : ℝ := 2 * σ * (Real.Gamma σ / (t / 2) ^ (2 * σ)) * c_t +
    4 * Real.exp (-1) * (Real.Gamma σ / (t / Real.sqrt 2 / 2) ^ (2 * σ)) * c_t2
  rw [integrable_prod_iff' hG_meas]
  have h_inner : ∀ y, Integrable (fun s ↦ G (s, y)) (volume.restrict (Set.Ioi 0)) ∧
      (∫ s in Set.Ioi (0 : ℝ), ‖G (s, y)‖) ≤ C_G * |f y * Φ y| := by
    intro y
    have hId_eq : Integrable (fun s ↦ G (s, y)) (volume.restrict (Set.Ioi 0)) :=
      ((integrableOn_poissonDeriv_integrand hσ0 ht y h_meas h_nonneg h_crude).mul_const
        (f y)).congr (Filter.Eventually.of_forall fun s ↦ by dsimp only [G]; ring)
    refine ⟨hId_eq, ?_⟩
    have hI1 := integrableOn_poissonKernel_integrand hσ0 ht y h_meas h_nonneg h_crude
    have ht2_pos : 0 < t / Real.sqrt 2 := div_pos ht (Real.sqrt_pos.mpr zero_lt_two)
    have hI2 := integrableOn_poissonKernel_integrand hσ0 ht2_pos y h_meas h_nonneg h_crude
    have hmono : (∫ s in Set.Ioi (0 : ℝ), ‖G (s, y)‖) ≤ ∫ s in Set.Ioi (0 : ℝ),
        (2 * σ * (Real.exp (-(t ^ 2 / (4 * s))) * h s x y / s ^ (1 + σ)) +
          4 * Real.exp (-1) * (Real.exp (-((t / Real.sqrt 2) ^ 2 / (4 * s))) *
            h s x y / s ^ (1 + σ))) * |f y| := by
      refine setIntegral_mono_on hId_eq.norm
        (((hI1.const_mul (2 * σ)).add (hI2.const_mul (4 * Real.exp (-1)))).mul_const |f y|)
        measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
      have hnn := h_nonneg s hs y
      have hsp := Real.rpow_pos_of_pos hs (1 + σ)
      dsimp only [G]
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hsp, abs_mul, abs_mul, abs_of_nonneg hnn]
      calc |(2 * σ - t ^ 2 / (2 * s)) * Real.exp (-(t ^ 2 / (4 * s)))| * h s x y * |f y| /
              s ^ (1 + σ)
          ≤ (2 * σ * Real.exp (-(t ^ 2 / (4 * s))) +
              4 * Real.exp (-1) * Real.exp (-((t / Real.sqrt 2) ^ 2 / (4 * s)))) *
                h s x y * |f y| / s ^ (1 + σ) := by gcongr; exact abs_poissonDerivFactor_le hσ0 hs
        _ = _ := by ring
    have hJ1 : (∫ s in Set.Ioi (0 : ℝ), Real.exp (-(t ^ 2 / (4 * s))) * h s x y / s ^ (1 + σ)) =
        (Real.Gamma σ / (t / 2) ^ (2 * σ)) * poissonKernel h σ t x y := by
      rw [poissonKernel_def]
      field_simp [(Real.Gamma_pos_of_pos hσ0).ne', (Real.rpow_pos_of_pos (half_pos ht) _).ne']
    have hJ2 : (∫ s in Set.Ioi (0 : ℝ),
          Real.exp (-((t / Real.sqrt 2) ^ 2 / (4 * s))) * h s x y / s ^ (1 + σ)) =
        (Real.Gamma σ / (t / Real.sqrt 2 / 2) ^ (2 * σ)) *
          poissonKernel h σ (t / Real.sqrt 2) x y := by
      rw [poissonKernel_def]
      field_simp [(Real.Gamma_pos_of_pos hσ0).ne', (Real.rpow_pos_of_pos (half_pos ht2_pos) _).ne']
    have hrhs_eq : (∫ s in Set.Ioi (0 : ℝ),
          (2 * σ * (Real.exp (-(t ^ 2 / (4 * s))) * h s x y / s ^ (1 + σ)) +
            4 * Real.exp (-1) * (Real.exp (-((t / Real.sqrt 2) ^ 2 / (4 * s))) *
              h s x y / s ^ (1 + σ))) * |f y|) =
        (2 * σ * ((Real.Gamma σ / (t / 2) ^ (2 * σ)) * poissonKernel h σ t x y) +
          4 * Real.exp (-1) * ((Real.Gamma σ / (t / Real.sqrt 2 / 2) ^ (2 * σ)) *
            poissonKernel h σ (t / Real.sqrt 2) x y)) * |f y| := by
      rw [integral_mul_const, integral_add (hI1.const_mul _) (hI2.const_mul _),
        integral_const_mul, integral_const_mul, hJ1, hJ2]
    have hΓ_nn := (Real.Gamma_pos_of_pos hσ0).le
    have h_pk_bound :
        2 * σ * ((Real.Gamma σ / (t / 2) ^ (2 * σ)) * poissonKernel h σ t x y) +
          4 * Real.exp (-1) * ((Real.Gamma σ / (t / Real.sqrt 2 / 2) ^ (2 * σ)) *
            poissonKernel h σ (t / Real.sqrt 2) x y) ≤
          2 * σ * ((Real.Gamma σ / (t / 2) ^ (2 * σ)) * (c_t * Φ y)) +
            4 * Real.exp (-1) * ((Real.Gamma σ / (t / Real.sqrt 2 / 2) ^ (2 * σ)) *
              (c_t2 * Φ y)) := by gcongr; exacts [hc_t y, hc_t2 y]
    calc (∫ s in Set.Ioi (0 : ℝ), ‖G (s, y)‖)
        ≤ _ := (hmono.trans_eq hrhs_eq).trans
            (mul_le_mul_of_nonneg_right h_pk_bound (abs_nonneg _))
      _ = C_G * |f y * Φ y| := by rw [abs_mul, abs_of_pos (hΦ_pos y)]; dsimp only [C_G]; ring
  refine ⟨Filter.Eventually.of_forall fun y ↦ (h_inner y).1, ?_⟩
  refine (hf_int.norm.const_mul C_G).mono' hG_meas.norm.prod_swap.integral_prod_right' ?_
  filter_upwards with y
  rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ norm_nonneg _)]
  exact (h_inner y).2

/-- Time differentiability of `τ ↦ poissonSemigroup h σ τ f x` and Fubini representation of
`t ^ (1 - 2 * σ) * ∂_t P^σ_t f(x)` for `σ > 0` and `t > 0`. -/
theorem hasDerivAt_poissonSemigroup {d : ℕ}
    {h : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {σ t : ℝ} (hσ0 : 0 < σ) (ht : 0 < t)
    {x : EuclideanSpace ℝ (Fin d)} {Φ f : EuclideanSpace ℝ (Fin d) → ℝ}
    (h_meas : Measurable (Function.uncurry fun s z ↦ h s x z))
    (h_nonneg : ∀ s > 0, ∀ z, 0 ≤ h s x z)
    (h_crude : ∃ C > 0, ∀ s > 0, ∀ z, h s x z ≤ C * (1 + s ^ (-(d : ℝ) / 2)))
    (hΦ_meas : Measurable Φ) (hΦ_pos : ∀ y, 0 < Φ y)
    (h_pk : ∀ τ > 0, ∃ c₂ > 0, ∀ y, poissonKernel h σ τ x y ≤ c₂ * Φ y)
    (hf : weightedL1 Φ f) :
    HasDerivAt (fun τ ↦ poissonSemigroup h σ τ f x)
        (∫ y, deriv (fun τ ↦ poissonKernel h σ τ x y) t * f y) t ∧
      t ^ (1 - 2 * σ) * deriv (fun τ ↦ poissonSemigroup h σ τ f x) t =
        poissonDerivConst σ * ∫ s in Set.Ioi (0 : ℝ), (2 * σ - t ^ 2 / (2 * s)) *
          Real.exp (-(t ^ 2 / (4 * s))) * (heatSemigroup h s f x - f x) / s ^ (1 + σ) := by
  have hf_int := (weightedL1_def Φ f).mp hf
  have hf_meas := aestronglyMeasurable_of_mul_pos hf_int.aestronglyMeasurable hΦ_meas hΦ_pos
  obtain ⟨cA, _, hcA⟩ := h_pk (t / 2) (half_pos ht)
  obtain ⟨cB, _, hcB⟩ :=
    h_pk (t / 2 / Real.sqrt 2) (div_pos (half_pos ht) (Real.sqrt_pos.mpr zero_lt_two))
  let C_dom : ℝ := (2 / t) *
    (2 * σ * (4 ^ (2 * σ) * cA) + 2 ^ (2 + σ) * Real.exp (-1) * (4 ^ (2 * σ) * cB))
  have hs_mem : Set.Ioo (t / 2) (2 * t) ∈ 𝓝 t := Ioo_mem_nhds (half_lt_self ht) (by linarith)
  have hF'_meas : AEStronglyMeasurable
      (fun y ↦ deriv (fun z ↦ poissonKernel h σ z x y) t * f y) volume := by
    have hm_prod : Measurable (Function.uncurry fun y s ↦
        (2 * σ - t ^ 2 / (2 * s)) * Real.exp (-(t ^ 2 / (4 * s))) * h s x y / s ^ (1 + σ)) :=
      ((by fun_prop : Measurable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
          (2 * σ - t ^ 2 / (2 * p.2)) * Real.exp (-(t ^ 2 / (4 * p.2))))).mul
        (h_meas.comp measurable_swap)).div (measurable_snd.pow_const _)
    have hm_deriv : Measurable (fun y ↦ deriv (fun z ↦ poissonKernel h σ z x y) t) := by
      rw [show (fun y ↦ deriv (fun z ↦ poissonKernel h σ z x y) t) =
          fun y ↦ poissonDerivConst σ * t ^ (2 * σ - 1) * ∫ s in Set.Ioi (0 : ℝ),
            (2 * σ - t ^ 2 / (2 * s)) * Real.exp (-(t ^ 2 / (4 * s))) * h s x y / s ^ (1 + σ) from
        funext fun y ↦ (hasDerivAt_poissonKernel hσ0 ht y h_meas h_nonneg h_crude).deriv]
      exact measurable_const.mul hm_prod.stronglyMeasurable.integral_prod_right.measurable
    exact hm_deriv.aestronglyMeasurable.mul hf_meas
  have h_bound : ∀ᵐ y ∂volume, ∀ τ ∈ Set.Ioo (t / 2) (2 * t),
      ‖deriv (fun z ↦ poissonKernel h σ z x y) τ * f y‖ ≤ C_dom * |f y * Φ y| := by
    filter_upwards with y τ hτ
    have hτ_pos : 0 < τ := lt_trans (half_pos ht) hτ.1
    have hp1 : poissonKernel h σ τ x y ≤ 4 ^ (2 * σ) * (cA * Φ y) :=
      (poissonKernel_mono_dom hσ0 ht hτ.1.le hτ.2.le y h_meas h_nonneg h_crude).trans
        (mul_le_mul_of_nonneg_left (hcA y) (by positivity))
    have hp2 : poissonKernel h σ (τ / Real.sqrt 2) x y ≤ 4 ^ (2 * σ) * (cB * Φ y) := by
      have ht2_pos : 0 < t / Real.sqrt 2 := div_pos ht (Real.sqrt_pos.mpr zero_lt_two)
      have hτ_sq1 : (t / Real.sqrt 2) / 2 ≤ τ / Real.sqrt 2 := by
        rw [show (t / Real.sqrt 2) / 2 = (t / 2) / Real.sqrt 2 by ring]
        exact div_le_div_of_nonneg_right hτ.1.le (Real.sqrt_nonneg 2)
      have hτ_sq2 : τ / Real.sqrt 2 ≤ 2 * (t / Real.sqrt 2) := by
        rw [show 2 * (t / Real.sqrt 2) = (2 * t) / Real.sqrt 2 by ring]
        exact div_le_div_of_nonneg_right hτ.2.le (Real.sqrt_nonneg 2)
      have h1 := poissonKernel_mono_dom hσ0 ht2_pos hτ_sq1 hτ_sq2 y h_meas h_nonneg h_crude
      rw [show t / Real.sqrt 2 / 2 = t / 2 / Real.sqrt 2 by ring] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left (hcB y) (by positivity))
    have hτ_inv : τ⁻¹ ≤ 2 / t := by
      rw [inv_le_iff_one_le_mul₀ hτ_pos]
      have h1 : t ≤ 2 * τ := by linarith [hτ.1]
      calc 1 = t * (1 / t) := by field_simp [ht.ne']
        _ ≤ (2 * τ) * (1 / t) := by gcongr
        _ = (2 / t) * τ := by ring
    have h1 : τ * |deriv (fun z ↦ poissonKernel h σ z x y) τ| ≤
        (2 * σ * (4 ^ (2 * σ) * cA) +
          2 ^ (2 + σ) * Real.exp (-1) * (4 ^ (2 * σ) * cB)) * Φ y := by
      calc τ * |deriv (fun z ↦ poissonKernel h σ z x y) τ|
          ≤ 2 * σ * poissonKernel h σ τ x y +
              2 ^ (2 + σ) * Real.exp (-1) * poissonKernel h σ (τ / Real.sqrt 2) x y :=
            abs_mul_deriv_poissonKernel_le hσ0 hτ_pos y h_meas h_nonneg h_crude
        _ ≤ 2 * σ * (4 ^ (2 * σ) * (cA * Φ y)) +
              2 ^ (2 + σ) * Real.exp (-1) * (4 ^ (2 * σ) * (cB * Φ y)) := by gcongr
        _ = _ := by ring
    rw [mul_comm] at h1
    have hnn_rhs : 0 ≤ (2 * σ * (4 ^ (2 * σ) * cA) +
        2 ^ (2 + σ) * Real.exp (-1) * (4 ^ (2 * σ) * cB)) * Φ y := by
      have := (hΦ_pos y).le; positivity
    have hderiv_abs : |deriv (fun z ↦ poissonKernel h σ z x y) τ| ≤ C_dom * Φ y :=
      ((le_mul_inv_iff₀ hτ_pos).mpr h1).trans
        ((mul_le_mul_of_nonneg_left hτ_inv hnn_rhs).trans_eq (by dsimp only [C_dom]; ring))
    rw [norm_mul, Real.norm_eq_abs]
    calc |deriv (fun z ↦ poissonKernel h σ z x y) τ| * ‖f y‖
        ≤ (C_dom * Φ y) * ‖f y‖ := mul_le_mul_of_nonneg_right hderiv_abs (norm_nonneg _)
      _ = C_dom * |f y * Φ y| := by rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hΦ_pos y)]; ring
  have h_diff : ∀ᵐ y ∂volume, ∀ τ ∈ Set.Ioo (t / 2) (2 * t),
      HasDerivAt (fun z ↦ poissonKernel h σ z x y * f y)
        (deriv (fun z ↦ poissonKernel h σ z x y) τ * f y) τ := by
    filter_upwards with y τ hτ
    have hd := hasDerivAt_poissonKernel hσ0 (lt_trans (half_pos ht) hτ.1) y h_meas h_nonneg h_crude
    exact ((by rw [hd.deriv]; exact hd : HasDerivAt (fun z ↦ poissonKernel h σ z x y)
      (deriv (fun z ↦ poissonKernel h σ z x y) τ) τ)).mul_const (f y)
  obtain ⟨_, hP_deriv⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le hs_mem
    (Filter.Eventually.of_forall fun τ ↦
      (measurable_poissonKernel_right σ τ x h_meas).aestronglyMeasurable.mul hf_meas)
    (integrable_poissonKernel_mul hσ0 ht h_meas h_nonneg hΦ_meas hΦ_pos h_pk hf)
    hF'_meas h_bound (hf_int.norm.const_mul C_dom) h_diff
  have hP_deriv' : HasDerivAt (fun τ ↦ poissonSemigroup h σ τ f x)
      (∫ y, deriv (fun τ ↦ poissonKernel h σ τ x y) t * f y) t :=
    hP_deriv.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun τ ↦ poissonSemigroup_def _ _ _ _ _)
  refine ⟨hP_deriv', ?_⟩
  rw [hP_deriv'.deriv]
  have h_eq_y : ∀ y, deriv (fun τ ↦ poissonKernel h σ τ x y) t * f y =
      poissonDerivConst σ * t ^ (2 * σ - 1) * ∫ s in Set.Ioi (0 : ℝ),
        (2 * σ - t ^ 2 / (2 * s)) * Real.exp (-(t ^ 2 / (4 * s))) *
          h s x y * f y / s ^ (1 + σ) := by
    intro y
    rw [(hasDerivAt_poissonKernel hσ0 ht y h_meas h_nonneg h_crude).deriv, mul_assoc]
    congr 2
    rw [← integral_mul_const (f y) (fun s : ℝ ↦
        (2 * σ - t ^ 2 / (2 * s)) * Real.exp (-(t ^ 2 / (4 * s))) * h s x y / s ^ (1 + σ))]
    exact setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by ring
  simp_rw [h_eq_y, integral_const_mul]
  have hG_int := integrable_poissonDeriv_prod hσ0 ht h_meas h_nonneg h_crude hΦ_meas hΦ_pos h_pk hf
  have h_fx_zero : (∫ s in Set.Ioi (0 : ℝ), (2 * σ - t ^ 2 / (2 * s)) *
      Real.exp (-(t ^ 2 / (4 * s))) * f x / s ^ (1 + σ)) = 0 := by
    rw [show (fun s : ℝ ↦ (2 * σ - t ^ 2 / (2 * s)) * Real.exp (-(t ^ 2 / (4 * s))) * f x /
        s ^ (1 + σ)) = fun s ↦ f x * ((2 * σ - t ^ 2 / (2 * s)) *
        Real.exp (-(t ^ 2 / (4 * s))) / s ^ (1 + σ)) by ext s; ring,
      integral_const_mul, (integral_poissonDerivFactor_eq_zero hσ0 ht).2, mul_zero]
  have h_int2 : IntegrableOn (fun s : ℝ ↦ (2 * σ - t ^ 2 / (2 * s)) *
      Real.exp (-(t ^ 2 / (4 * s))) * f x / s ^ (1 + σ)) (Set.Ioi 0) volume :=
    IntegrableOn.congr_fun ((integral_poissonDerivFactor_eq_zero hσ0 ht).1.const_mul (f x))
      (fun s _ ↦ by ring) measurableSet_Ioi
  have htpow_cancel : t ^ (1 - 2 * σ) * t ^ (2 * σ - 1) = 1 := by
    rw [← Real.rpow_add ht]; norm_num
  calc t ^ (1 - 2 * σ) * (poissonDerivConst σ * t ^ (2 * σ - 1) * ∫ y, ∫ s in Set.Ioi (0 : ℝ), _)
      = poissonDerivConst σ * (t ^ (1 - 2 * σ) * t ^ (2 * σ - 1)) *
          ∫ s in Set.Ioi (0 : ℝ), ∫ y, (2 * σ - t ^ 2 / (2 * s)) *
            Real.exp (-(t ^ 2 / (4 * s))) * h s x y * f y / s ^ (1 + σ) := by
          rw [(integral_integral_swap hG_int).symm]; ring
    _ = poissonDerivConst σ * ((∫ s in Set.Ioi (0 : ℝ), ∫ y, _) -
          ∫ s in Set.Ioi (0 : ℝ), (2 * σ - t ^ 2 / (2 * s)) * Real.exp (-(t ^ 2 / (4 * s))) *
            f x / s ^ (1 + σ)) := by rw [htpow_cancel, mul_one, h_fx_zero, sub_zero]
    _ = poissonDerivConst σ * ∫ s in Set.Ioi (0 : ℝ),
          ((∫ y, _) -
            (2 * σ - t ^ 2 / (2 * s)) * Real.exp (-(t ^ 2 / (4 * s))) * f x / s ^ (1 + σ)) := by
          rw [integral_sub hG_int.integral_prod_left h_int2]
    _ = poissonDerivConst σ * ∫ s in Set.Ioi (0 : ℝ),
          (2 * σ - t ^ 2 / (2 * s)) * Real.exp (-(t ^ 2 / (4 * s))) *
            (heatSemigroup h s f x - f x) / s ^ (1 + σ) := by
          congr 1; refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
          rw [show (fun y ↦ (2 * σ - t ^ 2 / (2 * s)) * Real.exp (-(t ^ 2 / (4 * s))) *
              h s x y * f y / s ^ (1 + σ)) = fun y ↦
              ((2 * σ - t ^ 2 / (2 * s)) * Real.exp (-(t ^ 2 / (4 * s))) / s ^ (1 + σ)) *
                (h s x y * f y) by ext y; ring, integral_const_mul, heatSemigroup_def]; ring

/-- Convergence of the Stinga–Torrea boundary derivative `-c_σ t^{1 - 2 σ} ∂_t P^σ_t f(x)`
to `L^σ f(x)` as `t → 0⁺` for `σ ∈ (0, 1)` and any `L^σ`-admissible weighted `L¹` function `f`. -/
theorem tendsto_stingaTorrea_poissonSemigroup {d : ℕ}
    {h : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1)
    {x : EuclideanSpace ℝ (Fin d)} {Φ f : EuclideanSpace ℝ (Fin d) → ℝ}
    (h_meas : Measurable (Function.uncurry fun s z ↦ h s x z))
    (h_nonneg : ∀ s > 0, ∀ z, 0 ≤ h s x z)
    (h_crude : ∃ C > 0, ∀ s > 0, ∀ z, h s x z ≤ C * (1 + s ^ (-(d : ℝ) / 2)))
    (hΦ_meas : Measurable Φ) (hΦ_pos : ∀ y, 0 < Φ y)
    (h_pk : ∀ τ > 0, ∃ c₂ > 0, ∀ y, poissonKernel h σ τ x y ≤ c₂ * Φ y)
    (hf : weightedL1 Φ f) (hadm : IsFractionalAdmissible h σ f x) :
    Tendsto (fun t : ℝ ↦ -stingaTorreaConst σ * t ^ (1 - 2 * σ) *
        deriv (fun τ ↦ poissonSemigroup h σ τ f x) t)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (fractionalPower h σ f x)) := by
  have hadm' := (isFractionalAdmissible_def _ _ _ _).mp hadm
  let F : ℝ → ℝ → ℝ := fun t s ↦ (2 * σ - t ^ 2 / (2 * s)) * Real.exp (-(t ^ 2 / (4 * s))) *
    (heatSemigroup h s f x - f x) / s ^ (1 + σ)
  let bound : ℝ → ℝ := fun s ↦
    (2 * σ + 2 * Real.exp (-1)) * |(heatSemigroup h s f x - f x) / s ^ (1 + σ)|
  have hF_meas : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      AEStronglyMeasurable (F t) (volume.restrict (Set.Ioi 0)) := by
    filter_upwards with t
    have hm1 : Measurable (fun s : ℝ ↦
        (2 * σ - t ^ 2 / (2 * s)) * Real.exp (-(t ^ 2 / (4 * s)))) := by fun_prop
    refine (hm1.aestronglyMeasurable.mul hadm'.aestronglyMeasurable).congr
      (Filter.Eventually.of_forall fun s ↦ ?_)
    change (2 * σ - t ^ 2 / (2 * s)) * Real.exp (-(t ^ 2 / (4 * s))) *
        ((heatSemigroup h s f x - f x) / s ^ (1 + σ)) = F t s
    dsimp only [F]; ring
  have h_bound : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      ∀ᵐ s ∂(volume.restrict (Set.Ioi 0)), ‖F t s‖ ≤ bound s := by
    filter_upwards with t
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
    have hve : (t ^ 2 / (4 * s)) * Real.exp (-(t ^ 2 / (4 * s))) ≤ Real.exp (-1) := by
      have hle : t ^ 2 / (4 * s) ≤ Real.exp (t ^ 2 / (4 * s) - 1) := by
        linarith [Real.add_one_le_exp (t ^ 2 / (4 * s) - 1)]
      calc t ^ 2 / (4 * s) * Real.exp (-(t ^ 2 / (4 * s)))
          ≤ Real.exp (t ^ 2 / (4 * s) - 1) * Real.exp (-(t ^ 2 / (4 * s))) := by gcongr
        _ = Real.exp (-1) := by rw [← Real.exp_add]; congr 1; ring
    have htri : |2 * σ - t ^ 2 / (2 * s)| ≤ 2 * σ + t ^ 2 / (2 * s) :=
      (abs_sub _ _).trans_eq (by rw [abs_of_pos (by positivity), abs_of_nonneg (by positivity)])
    have hexp1 : Real.exp (-(t ^ 2 / (4 * s))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    have hfac : |(2 * σ - t ^ 2 / (2 * s)) * Real.exp (-(t ^ 2 / (4 * s)))| ≤
        2 * σ + 2 * Real.exp (-1) := by
      rw [abs_mul, abs_of_nonneg (Real.exp_pos _).le]
      calc |2 * σ - t ^ 2 / (2 * s)| * Real.exp (-(t ^ 2 / (4 * s)))
          ≤ (2 * σ + t ^ 2 / (2 * s)) * Real.exp (-(t ^ 2 / (4 * s))) := by gcongr
        _ = 2 * σ * Real.exp (-(t ^ 2 / (4 * s))) +
              2 * ((t ^ 2 / (4 * s)) * Real.exp (-(t ^ 2 / (4 * s)))) := by ring
        _ ≤ 2 * σ * 1 + 2 * Real.exp (-1) := by gcongr
        _ = 2 * σ + 2 * Real.exp (-1) := by ring
    dsimp only [F, bound]
    rw [show (2 * σ - t ^ 2 / (2 * s)) * Real.exp (-(t ^ 2 / (4 * s))) *
        (heatSemigroup h s f x - f x) / s ^ (1 + σ) =
        ((2 * σ - t ^ 2 / (2 * s)) * Real.exp (-(t ^ 2 / (4 * s)))) *
          ((heatSemigroup h s f x - f x) / s ^ (1 + σ)) by ring, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right hfac (abs_nonneg _)
  have h_lim : ∀ᵐ s ∂(volume.restrict (Set.Ioi 0)),
      Tendsto (fun t ↦ F t s) (nhdsWithin (0 : ℝ) (Set.Ioi 0))
        (nhds (2 * σ * ((heatSemigroup h s f x - f x) / s ^ (1 + σ)))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s _
    have ht1 : Tendsto (fun t : ℝ ↦ 2 * σ - t ^ 2 / (2 * s)) (nhdsWithin 0 (Set.Ioi 0))
        (nhds (2 * σ)) := by
      have hc : Continuous (fun t : ℝ ↦ 2 * σ - t ^ 2 / (2 * s)) := by fun_prop
      simpa using hc.continuousWithinAt.tendsto (x := (0 : ℝ)) (s := Set.Ioi 0)
    have ht2 : Tendsto (fun t : ℝ ↦ Real.exp (-(t ^ 2 / (4 * s)))) (nhdsWithin 0 (Set.Ioi 0))
        (nhds 1) := by
      have hc : Continuous (fun t : ℝ ↦ Real.exp (-(t ^ 2 / (4 * s)))) := by fun_prop
      simpa using hc.continuousWithinAt.tendsto (x := (0 : ℝ)) (s := Set.Ioi 0)
    have hmul := (ht1.mul ht2).mul_const ((heatSemigroup h s f x - f x) / s ^ (1 + σ))
    simp only [mul_one] at hmul
    exact hmul.congr fun t ↦ by dsimp only [F]; ring
  have h_tend_scaled := (tendsto_integral_filter_of_dominated_convergence bound hF_meas h_bound
    (hadm'.norm.const_mul (2 * σ + 2 * Real.exp (-1))) h_lim).const_mul
    (-stingaTorreaConst σ * poissonDerivConst σ)
  rw [show -stingaTorreaConst σ * poissonDerivConst σ *
      ∫ s in Set.Ioi (0 : ℝ), 2 * σ * ((heatSemigroup h s f x - f x) / s ^ (1 + σ)) =
        fractionalPower h σ f x by
    rw [integral_const_mul, fractionalPower_def,
      ← neg_stingaTorreaConst_mul_two_mul_poissonDerivConst hσ0 hσ1]; ring] at h_tend_scaled
  refine h_tend_scaled.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have hderiv := (hasDerivAt_poissonSemigroup hσ0 ht h_meas h_nonneg h_crude hΦ_meas
    hΦ_pos h_pk hf).2
  calc -stingaTorreaConst σ * poissonDerivConst σ * ∫ s in Set.Ioi (0 : ℝ), F t s
      = -stingaTorreaConst σ * (poissonDerivConst σ * ∫ s in Set.Ioi (0 : ℝ), F t s) := by ring
    _ = -stingaTorreaConst σ *
          (t ^ (1 - 2 * σ) * deriv (fun τ ↦ poissonSemigroup h σ τ f x) t) := by rw [← hderiv]
    _ = -stingaTorreaConst σ * t ^ (1 - 2 * σ) *
          deriv (fun τ ↦ poissonSemigroup h σ τ f x) t := by ring

end StingaTorrea

/-! ### Tail integrability reduction -/

section TailReduction

/-- Uniform weighted bound on the tail integral `∫_{A}^{∞} h_s(x, y) / s^{1 + σ} ds` by `c * Φ y`
for `σ > 0` and `A > 0`. -/
theorem exists_integral_Ioi_heatKernel_le {d : ℕ}
    {h : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {σ A : ℝ} (hσ0 : 0 < σ) (hA : 0 < A)
    {x : EuclideanSpace ℝ (Fin d)} {Φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (h_meas : Measurable (Function.uncurry fun s z ↦ h s x z))
    (h_nonneg : ∀ s > 0, ∀ z, 0 ≤ h s x z)
    (h_crude : ∃ C > 0, ∀ s > 0, ∀ z, h s x z ≤ C * (1 + s ^ (-(d : ℝ) / 2)))
    (h_pk1 : ∃ c₂ > 0, ∀ y, poissonKernel h σ 1 x y ≤ c₂ * Φ y) :
    ∃ c > 0, ∀ y : EuclideanSpace ℝ (Fin d),
      IntegrableOn (fun s : ℝ ↦ h s x y / s ^ (1 + σ)) (Set.Ioi A) volume ∧
        (∫ s in Set.Ioi A, h s x y / s ^ (1 + σ)) ≤ c * Φ y := by
  obtain ⟨c₂, _, hpk1⟩ := h_pk1
  let K : ℝ := Real.exp (1 / (4 * A)) * (Real.Gamma σ * 2 ^ (2 * σ))
  refine ⟨K * c₂, by positivity, fun y ↦ ?_⟩
  have hI1 := integrableOn_poissonKernel_integrand hσ0 zero_lt_one y h_meas h_nonneg h_crude
  have hI1_A := hI1.mono_set (Set.Ioi_subset_Ioi hA.le)
  have hpt : ∀ s ∈ Set.Ioi A, h s x y / s ^ (1 + σ) ≤ Real.exp (1 / (4 * A)) *
      (Real.exp (-(1 ^ 2 / (4 * s))) * h s x y / s ^ (1 + σ)) := by
    intro s (hsA : A < s)
    have hs := lt_trans hA hsA
    have hexp : 1 ≤ Real.exp (1 / (4 * A)) * Real.exp (-(1 ^ 2 / (4 * s))) := by
      rw [← Real.exp_add, Real.one_le_exp_iff]
      have hle : 1 / (4 * s) ≤ 1 / (4 * A) := by gcongr
      linarith
    have hnn := h_nonneg s hs y
    have hsp := (Real.rpow_pos_of_pos hs (1 + σ)).le
    calc h s x y / s ^ (1 + σ) = 1 * (h s x y / s ^ (1 + σ)) := (one_mul _).symm
      _ ≤ (Real.exp (1 / (4 * A)) * Real.exp (-(1 ^ 2 / (4 * s)))) *
            (h s x y / s ^ (1 + σ)) := by gcongr
      _ = _ := by ring
  have hint_A : IntegrableOn (fun s : ℝ ↦ h s x y / s ^ (1 + σ)) (Set.Ioi A) volume := by
    refine (hI1_A.const_mul (Real.exp (1 / (4 * A)))).mono'
      ((h_meas.comp (measurable_id.prodMk measurable_const)).div
        (measurable_id.pow_const _)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hsA : A < s)
    rw [Real.norm_of_nonneg (div_nonneg (h_nonneg s (lt_trans hA hsA) y)
      (Real.rpow_pos_of_pos (lt_trans hA hsA) _).le)]
    exact hpt s hsA
  refine ⟨hint_A, ?_⟩
  have hmono : ∫ s in Set.Ioi A, h s x y / s ^ (1 + σ) ≤ Real.exp (1 / (4 * A)) *
      ∫ s in Set.Ioi A, Real.exp (-(1 ^ 2 / (4 * s))) * h s x y / s ^ (1 + σ) := by
    rw [← integral_const_mul]
    exact setIntegral_mono_on hint_A (hI1_A.const_mul _) measurableSet_Ioi hpt
  have hsub : ∫ s in Set.Ioi A, Real.exp (-(1 ^ 2 / (4 * s))) * h s x y / s ^ (1 + σ) ≤
      ∫ s in Set.Ioi (0 : ℝ), Real.exp (-(1 ^ 2 / (4 * s))) * h s x y / s ^ (1 + σ) := by
    refine setIntegral_mono_set hI1 ?_ (Set.Ioi_subset_Ioi hA.le).eventuallySubset
    rw [EventuallyLE, ae_restrict_iff' measurableSet_Ioi]
    filter_upwards with s (hs : 0 < s)
    exact div_nonneg (mul_nonneg (Real.exp_pos _).le (h_nonneg s hs y))
      (Real.rpow_pos_of_pos hs _).le
  have hpk_eq : ∫ s in Set.Ioi (0 : ℝ), Real.exp (-(1 ^ 2 / (4 * s))) * h s x y / s ^ (1 + σ) =
      Real.Gamma σ * 2 ^ (2 * σ) * poissonKernel h σ 1 x y := by
    rw [poissonKernel_def, show (1 / 2 : ℝ) ^ (2 * σ) = (2 ^ (2 * σ))⁻¹ by
      rw [one_div, Real.inv_rpow (by positivity)]]
    field_simp [(Real.Gamma_pos_of_pos hσ0).ne', (by positivity : (2 : ℝ) ^ (2 * σ) ≠ 0)]
  calc ∫ s in Set.Ioi A, h s x y / s ^ (1 + σ)
      ≤ Real.exp (1 / (4 * A)) *
          ∫ s in Set.Ioi (0 : ℝ), Real.exp (-(1 ^ 2 / (4 * s))) * h s x y / s ^ (1 + σ) :=
          hmono.trans (mul_le_mul_of_nonneg_left hsub (Real.exp_pos _).le)
    _ = K * poissonKernel h σ 1 x y := by rw [hpk_eq]; dsimp only [K]; ring
    _ ≤ K * (c₂ * Φ y) := by gcongr; exact hpk1 y
    _ = (K * c₂) * Φ y := by ring

/-- Tail integrability of `s ↦ (heatSemigroup h s f x - f x) / s ^ (1 + σ)` on `(A, ∞)`
for `σ > 0`, `A > 0`, and any weighted `L¹` function `f`. -/
theorem integrableOn_Ioi_heatSemigroup_sub {d : ℕ}
    {h : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {σ A : ℝ} (hσ0 : 0 < σ) (hA : 0 < A)
    {x : EuclideanSpace ℝ (Fin d)} {Φ f : EuclideanSpace ℝ (Fin d) → ℝ}
    (h_meas : Measurable (Function.uncurry fun s z ↦ h s x z))
    (h_nonneg : ∀ s > 0, ∀ z, 0 ≤ h s x z)
    (h_crude : ∃ C > 0, ∀ s > 0, ∀ z, h s x z ≤ C * (1 + s ^ (-(d : ℝ) / 2)))
    (hΦ_meas : Measurable Φ) (hΦ_pos : ∀ y, 0 < Φ y)
    (h_pk1 : ∃ c₂ > 0, ∀ y, poissonKernel h σ 1 x y ≤ c₂ * Φ y)
    (hf : weightedL1 Φ f) :
    IntegrableOn (fun s : ℝ ↦ (heatSemigroup h s f x - f x) / s ^ (1 + σ))
      (Set.Ioi A) volume := by
  have hf_int := (weightedL1_def Φ f).mp hf
  obtain ⟨c, _, hc⟩ :=
    exists_integral_Ioi_heatKernel_le hσ0 hA h_meas h_nonneg h_crude h_pk1
  let G : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun p ↦ h p.1 x p.2 * f p.2 / p.1 ^ (1 + σ)
  have hG_meas : AEStronglyMeasurable G ((volume.restrict (Set.Ioi A)).prod volume) :=
    ((h_meas.aestronglyMeasurable.mul
      (aestronglyMeasurable_of_mul_pos hf_int.aestronglyMeasurable hΦ_meas hΦ_pos).comp_snd).mul
      (measurable_fst.pow_const _).inv.aestronglyMeasurable).congr
      (Filter.Eventually.of_forall fun p ↦ (div_eq_mul_inv _ _).symm)
  have hG_int : Integrable G ((volume.restrict (Set.Ioi A)).prod volume) := by
    rw [integrable_prod_iff' hG_meas]
    have h_inner : ∀ y, Integrable (fun s ↦ G (s, y)) (volume.restrict (Set.Ioi A)) ∧
        (∫ s in Set.Ioi A, ‖G (s, y)‖) ≤ c * |f y * Φ y| := by
      intro y
      have hy := hc y
      refine ⟨(hy.1.const_mul (f y)).congr (Filter.Eventually.of_forall fun s ↦ by
          dsimp only [G]; ring), ?_⟩
      have heq_norm : (∫ s in Set.Ioi A, ‖G (s, y)‖) =
          |f y| * ∫ s in Set.Ioi A, h s x y / s ^ (1 + σ) := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun s (hsA : A < s) ↦ ?_
        have hs := lt_trans hA hsA
        dsimp only [G]
        rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.rpow_pos_of_pos hs _), abs_mul,
          abs_of_nonneg (h_nonneg s hs y)]
        ring
      rw [heq_norm]
      calc |f y| * ∫ s in Set.Ioi A, h s x y / s ^ (1 + σ)
          ≤ |f y| * (c * Φ y) := mul_le_mul_of_nonneg_left hy.2 (abs_nonneg _)
        _ = c * |f y * Φ y| := by rw [abs_mul, abs_of_pos (hΦ_pos y)]; ring
    refine ⟨Filter.Eventually.of_forall fun y ↦ (h_inner y).1, ?_⟩
    refine (hf_int.norm.const_mul c).mono' hG_meas.norm.prod_swap.integral_prod_right' ?_
    filter_upwards with y
    rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ norm_nonneg _)]
    exact (h_inner y).2
  have h1 : IntegrableOn (fun s : ℝ ↦ heatSemigroup h s f x / s ^ (1 + σ)) (Set.Ioi A) volume := by
    refine IntegrableOn.congr_fun hG_int.integral_prod_left (fun s _ ↦ ?_) measurableSet_Ioi
    rw [show (fun y ↦ G (s, y)) = fun y ↦ (s ^ (1 + σ))⁻¹ * (h s x y * f y) by
        ext y; dsimp only [G]; ring, integral_const_mul, heatSemigroup_def, div_eq_inv_mul]
  have h2 : IntegrableOn (fun s : ℝ ↦ f x / s ^ (1 + σ)) (Set.Ioi A) volume :=
    IntegrableOn.congr_fun
      ((integrableOn_Ioi_rpow_of_lt (a := -(1 + σ)) (by linarith) hA).const_mul (f x))
      (fun s (hsA : A < s) ↦ by rw [Real.rpow_neg (lt_trans hA hsA).le, div_eq_mul_inv])
      measurableSet_Ioi
  refine IntegrableOn.congr_fun (h1.sub h2) (fun s _ ↦ ?_) measurableSet_Ioi
  change heatSemigroup h s f x / s ^ (1 + σ) - f x / s ^ (1 + σ) = _
  ring

/-- Combining `(0, A)` and `(A, ∞)` integrability yields global `L^σ`-admissibility. -/
theorem isFractionalAdmissible_of_integrableOn_Ioo {d : ℕ}
    {h : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {σ A : ℝ} (hA : 0 < A) {f : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hIoo : IntegrableOn (fun s : ℝ ↦ (heatSemigroup h s f x - f x) / s ^ (1 + σ))
      (Set.Ioo 0 A) volume)
    (hIoi : IntegrableOn (fun s : ℝ ↦ (heatSemigroup h s f x - f x) / s ^ (1 + σ))
      (Set.Ioi A) volume) : IsFractionalAdmissible h σ f x := by
  rw [isFractionalAdmissible_def, show Set.Ioi (0 : ℝ) = Set.Ioo 0 A ∪ Set.Ici A by
    ext s; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioo, Set.mem_Ici]
    exact ⟨fun hs ↦ by by_cases h : s < A <;> [exact Or.inl ⟨hs, h⟩; exact Or.inr (le_of_not_gt h)],
      fun h ↦ h.elim And.left (lt_of_lt_of_le hA)⟩]
  exact hIoo.union ((integrableOn_Ici_iff_integrableOn_Ioi (hb := by finiteness)).mpr hIoi)

end TailReduction

end Papers.arxiv_2211_06359

end
